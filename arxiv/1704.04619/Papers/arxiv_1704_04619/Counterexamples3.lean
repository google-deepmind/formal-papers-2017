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

public import Papers.arxiv_1704_04619.OrderFour

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample for Unamended Theorem 3.6 in `arXiv:1704.04619`

Explicit linear-trajectory helper and compiling counterexample on a genuine explicit zero-stable
`TSRKMethod` and polynomial `IsRFDESolution` object demonstrating the necessity of the two-step
confluent amendment to Theorem 3.6 of Anton Tuzov, *Two-step General Linear Methods for Retarded
Functional Differential Equations* (`arXiv:1704.04619v1`).

## Main declarations

- `explicitLinearSeq`, `explicitLinearSeq_isTSRKStepMatrix`, `linearRFDE_lipschitz`,
  `linearRFDE_diff`, `not_hasUniformConvergence_of_not_hasDiscreteConvergence`: explicit step
  trajectory and regularity helpers for scalar affine RFDEs $y'(t) = y(t) + g(t)$.
- `unamendedThm36Method`, `unamendedThm36Method_satisfies_unamended_thm36`,
  `unamended_theorem_3_6_counterexample`: concrete $2$-stage explicit zero-stable TSRK method
  satisfying uniform stage order $1$, $\Gamma_2 = \Gamma_3 = 0$ on $[0, 1]$, and
  $\sum_{c_i = c_m^*} b_i(\alpha) \Gamma_{i,2}(\beta) = 0$, while
  $\sum_{c_i = c_m^*} \widetilde{b}_i(\alpha) \Gamma_{i,2}(\beta) \ne 0$, failing both discrete
  and uniform convergence of order $3$ on $y(t) = t^2$ with exact starting values
  $z^{[0]} = Z^{[0]}$.
-/

@[expose] public section

namespace Papers.arxiv_1704_04619

open Polynomial Asymptotics Filter

section LinearExplicitTrajectory

private lemma continuous_sum_finset_ce {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {ι : Type*} (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Scalar stage recurrence computing the $k$-th explicit TSRK stage value for the affine RFDE
$f(t, \varphi) = \varphi(0) + g(t)$. -/
noncomputable def explicitStageScalar {s : ℕ} (M : TSRKMethod s) {r : ℝ} (hr : 0 ≤ r)
    (g : ℝ → ℝ) (tPrev h : ℝ) (zPrev : StageHistorySpace s r ℝ) (k : ℕ) : ℝ :=
  if hk : k < s then
    let i : Fin s := ⟨k, hk⟩
    let h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
    let phiPrev : Fin (s + 2) → ℝ :=
      M.stageRHS (fun t φ ↦ φ ⟨0, h0r⟩ + g t) tPrev h (stageComponent zPrev)
    (1 - (M.u i).eval (M.c i)) * zPrev ⟨0, h0r⟩ (Fin.last (s + 1)) +
      (M.u i).eval (M.c i) * zPrev ⟨0, h0r⟩ (Fin.last s).castSucc +
      h * ∑ j : Fin s, (M.aTilde i j).eval (M.c i) * phiPrev j.castSucc.castSucc +
      h * ∑ j : Fin s, (M.a i j).eval (M.c i) *
        if hj : j.1 < k then
          explicitStageScalar M hr g tPrev h zPrev j.1 + g (tPrev + h + (M.c j - 1) * h)
        else 0
  else 0
termination_by k

/-- One explicit TSRK step on the scalar affine RFDE $f(t, \varphi) = \varphi(0) + g(t)$. -/
noncomputable def explicitLinearStep {s : ℕ} (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) (tPrev h : ℝ) (hh : 0 < h)
    (zPrev : StageHistorySpace s r ℝ) : StageHistorySpace s r ℝ :=
  let h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
  let f : ℝ → HistorySpace r ℝ → ℝ := fun t φ ↦ φ ⟨0, h0r⟩ + g t
  let phiPrev : Fin (s + 2) → ℝ := M.stageRHS f tPrev h (stageComponent zPrev)
  let phiCurr : Fin (s + 2) → ℝ :=
    Fin.lastCases 0 (Fin.lastCases 0 fun j : Fin s ↦
      explicitStageScalar M hr.le g tPrev h zPrev j.1 + g (tPrev + h + (M.c j - 1) * h))
  { toFun := fun ω ↦
      Fin.lastCases (zPrev ⟨0, h0r⟩ (Fin.last s).castSucc)
        (fun i ↦
          if -M.cExt i * h ≤ ω.1 then
            (matVecMul (M.matM h ω.1) (zPrev ⟨0, h0r⟩) +
              h • matVecMul (M.matATilde h ω.1) phiPrev +
              h • matVecMul (M.matA h ω.1) phiCurr) i.castSucc
          else
            zPrev ⟨min 0 (max (-r) (ω.1 + M.cExt i * h)),
              ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩⟩
              (Fin.last s).castSucc)
    continuous_toFun := by
      rw [continuous_pi_iff]
      intro idx
      refine Fin.lastCases ?_ (fun i ↦ ?_) idx
      · simp only [Fin.lastCases_last]
        exact continuous_const
      · simp only [Fin.lastCases_castSucc]
        refine Continuous.if_le ?_ ?_ continuous_const continuous_subtype_val fun ω hω ↦ ?_
        · have hEq : (fun ω : Set.Icc (-r) 0 ↦
              (matVecMul (M.matM h ω.1) (zPrev ⟨0, h0r⟩) +
                h • matVecMul (M.matATilde h ω.1) phiPrev +
                h • matVecMul (M.matA h ω.1) phiCurr) i.castSucc) =
              fun ω : Set.Icc (-r) 0 ↦
                ((1 - M.uShiftedExt h i ω.1) * zPrev ⟨0, h0r⟩ (Fin.last (s + 1)) +
                  M.uShiftedExt h i ω.1 * zPrev ⟨0, h0r⟩ (Fin.last s).castSucc) +
                h * ∑ k : Fin s, M.aTildeShiftedExt h i k ω.1 * phiPrev k.castSucc.castSucc +
                h * ∑ k : Fin s, M.aShiftedExt h i k ω.1 * phiCurr k.castSucc.castSucc := by
            funext ω
            simp only [Pi.add_apply, Pi.smul_apply, TSRKMethod.matVecMul_matM_castSucc,
              TSRKMethod.matVecMul_matATilde_castSucc, TSRKMethod.matVecMul_matA_castSucc,
              smul_eq_mul]
          rw [hEq]
          have hu : Continuous (fun ω : Set.Icc (-r) 0 ↦ M.uShiftedExt h i ω.1) :=
            (M.continuous_uShiftedExt hM hh.ne' i).comp continuous_subtype_val
          have haT : Continuous (fun ω : Set.Icc (-r) 0 ↦
              ∑ k : Fin s, M.aTildeShiftedExt h i k ω.1 * phiPrev k.castSucc.castSucc) :=
            continuous_sum_finset_ce _ fun k _ ↦
              ((M.continuous_aTildeShiftedExt hM hh.ne' i k).comp
                continuous_subtype_val).mul continuous_const
          have ha : Continuous (fun ω : Set.Icc (-r) 0 ↦
              ∑ k : Fin s, M.aShiftedExt h i k ω.1 * phiCurr k.castSucc.castSucc) :=
            continuous_sum_finset_ce _ fun k _ ↦
              ((M.continuous_aShiftedExt hM hh.ne' i k).comp
                continuous_subtype_val).mul continuous_const
          exact ((((continuous_const.sub hu).mul continuous_const).add
            (hu.mul continuous_const)).add (continuous_const.mul haT)).add
              (continuous_const.mul ha)
        · refine ((continuous_apply (Fin.last s).castSucc).comp zPrev.continuous).comp ?_
          refine Continuous.subtype_mk ?_ _
          exact continuous_const.min
            (continuous_const.max (continuous_subtype_val.add continuous_const))
        · have harg : ω.1 / h + M.cExt i = 0 := by
            rw [← hω, neg_mul, neg_div, mul_div_cancel_right₀ _ hh.ne', neg_add_cancel]
          have hu1 : M.uShiftedExt h i ω.1 = 1 := by
            rw [M.uShiftedExt_of_ge h i hω.le, harg, M.uExt_eval_zero hM i]
          have haT0 : ∀ k : Fin s, M.aTildeShiftedExt h i k ω.1 = 0 := fun k ↦ by
            rw [M.aTildeShiftedExt_of_ge h i k hω.le, harg, M.aTildeExt_eval_zero hM i k]
          have ha0 : ∀ k : Fin s, M.aShiftedExt h i k ω.1 = 0 := fun k ↦ by
            rw [M.aShiftedExt_of_ge h i k hω.le, harg, M.aExt_eval_zero hM i k]
          have hpt : (⟨min 0 (max (-r) (ω.1 + M.cExt i * h)),
              ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩⟩ :
              Set.Icc (-r) 0) = ⟨0, h0r⟩ := by
            refine Subtype.ext ?_
            dsimp only
            have hsum : ω.1 + M.cExt i * h = 0 := by linarith
            rw [hsum, max_eq_right (by linarith), min_self]
          simp only [Pi.add_apply, Pi.smul_apply, TSRKMethod.matVecMul_matM_castSucc,
            TSRKMethod.matVecMul_matATilde_castSucc, TSRKMethod.matVecMul_matA_castSucc,
            hu1, haT0, ha0, hpt, sub_self, zero_smul, one_smul, zero_add,
            Finset.sum_const_zero, smul_zero, add_zero] }

private lemma explicitLinearStep_stage_zero {s : ℕ} (M : TSRKMethod s) (hM : M.IsBasicValid)
    (hExp : M.IsExplicit) {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) (tPrev h : ℝ) (hh : 0 < h)
    (zPrev : StageHistorySpace s r ℝ) (j : Fin s) :
    explicitLinearStep M hM hr g tPrev h hh zPrev
        ⟨0, ⟨by linarith, le_rfl⟩⟩ j.castSucc.castSucc =
      explicitStageScalar M hr.le g tPrev h zPrev j.1 := by
  have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
  have hω : -M.cExt j.castSucc * h ≤ (0 : ℝ) := by
    rw [TSRKMethod.cExt_castSucc]
    nlinarith [hM.1 j, hh]
  dsimp only [explicitLinearStep]
  rw [ContinuousMap.coe_mk, Fin.lastCases_castSucc, ite_eq_left_iff.mpr fun hn ↦ absurd hω hn]
  simp only [Pi.add_apply, Pi.smul_apply,
    TSRKMethod.matVecMul_matM_castSucc, TSRKMethod.matVecMul_matATilde_castSucc,
    TSRKMethod.matVecMul_matA_castSucc, M.uShiftedExt_of_ge h j.castSucc hω,
    M.aTildeShiftedExt_of_ge h j.castSucc _ hω, M.aShiftedExt_of_ge h j.castSucc _ hω,
    TSRKMethod.cExt_castSucc, TSRKMethod.uExt_castSucc, TSRKMethod.aTildeExt_castSucc,
    TSRKMethod.aExt_castSucc, zero_div, zero_add, smul_eq_mul]
  rw [explicitStageScalar]
  simp only [j.isLt, ↓reduceDIte, Fin.lastCases_castSucc, Fin.eta]
  refine congrArg (_ + h * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  by_cases hk : k.1 < j.1
  · simp only [hk, ↓reduceDIte]
  · have hjk : j ≤ k := Fin.not_lt.mp hk
    have ha0 : M.a j k = 0 := hExp j k hjk
    simp [hk, ha0]

private lemma explicitLinearStep_isTSRKStepMatrix {s : ℕ} (M : TSRKMethod s)
    (hM : M.IsBasicValid) (hExp : M.IsExplicit) {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ)
    (tPrev h : ℝ) (hh : 0 < h) (zPrev : StageHistorySpace s r ℝ) :
    M.IsTSRKStepMatrix hM (fun t (φ : HistorySpace r ℝ) ↦ φ ⟨0, ⟨by linarith, le_rfl⟩⟩ + g t)
      tPrev h hh.le zPrev (explicitLinearStep M hM hr g tPrev h hh zPrev) := by
  let h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
  let f : ℝ → HistorySpace r ℝ → ℝ := fun t φ ↦ φ ⟨0, h0r⟩ + g t
  let zCurr := explicitLinearStep M hM hr g tPrev h hh zPrev
  let phiCurrExp : Fin (s + 2) → ℝ :=
    Fin.lastCases 0 (Fin.lastCases 0 fun j : Fin s ↦
      explicitStageScalar M hr.le g tPrev h zPrev j.1 + g (tPrev + h + (M.c j - 1) * h))
  have hPhiCurr : M.stageRHS f (tPrev + h) h (stageComponent zCurr) = phiCurrExp := by
    ext idx
    refine Fin.lastCases ?_ (fun i ↦ ?_) idx
    · simp [phiCurrExp]
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [phiCurrExp]
      · rw [TSRKMethod.stageRHS_castSucc_castSucc]
        simp only [phiCurrExp, Fin.lastCases_castSucc, f, stageComponent_apply]
        rw [explicitLinearStep_stage_zero M hM hExp hr g tPrev h hh zPrev j]
  refine ⟨?_, ?_, ?_⟩
  · intro i ω hω
    change zCurr ω i.castSucc = _
    rw [hPhiCurr]
    simp only [zCurr, explicitLinearStep, ContinuousMap.coe_mk, Fin.lastCases_castSucc,
      hω, ↓reduceIte]
    rfl
  · intro i ω hω
    change zCurr ω i.castSucc = _
    simp only [zCurr, explicitLinearStep, ContinuousMap.coe_mk, Fin.lastCases_castSucc]
    by_cases hge : -M.cExt i * h ≤ ω.1
    · have heq : ω.1 = -M.cExt i * h := le_antisymm hω hge
      have harg : ω.1 / h + M.cExt i = 0 := by
        rw [heq, neg_mul, neg_div, mul_div_cancel_right₀ _ hh.ne', neg_add_cancel]
      have hsum : ω.1 + M.cExt i * h = 0 := by linarith
      have hu1 : M.uShiftedExt h i ω.1 = 1 := by
        rw [M.uShiftedExt_of_ge h i hge, harg, M.uExt_eval_zero hM i]
      have haT0 : ∀ k : Fin s, M.aTildeShiftedExt h i k ω.1 = 0 := fun k ↦ by
        rw [M.aTildeShiftedExt_of_ge h i k hge, harg, M.aTildeExt_eval_zero hM i k]
      have ha0 : ∀ k : Fin s, M.aShiftedExt h i k ω.1 = 0 := fun k ↦ by
        rw [M.aShiftedExt_of_ge h i k hge, harg, M.aExt_eval_zero hM i k]
      have hpt : (⟨ω.1 + M.cExt i * h,
          ⟨by have := mul_nonneg (M.cExt_nonneg hM i) hh.le; linarith [ω.2.1],
           by linarith [hω]⟩⟩ : Set.Icc (-r) 0) = ⟨0, h0r⟩ := Subtype.ext hsum
      simp only [hge, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
        TSRKMethod.matVecMul_matM_castSucc, TSRKMethod.matVecMul_matATilde_castSucc,
        TSRKMethod.matVecMul_matA_castSucc, hu1, haT0, ha0, hpt, sub_self, zero_smul,
        one_smul, zero_add, Finset.sum_const_zero, smul_zero, add_zero]
    · have hmin : min 0 (max (-r) (ω.1 + M.cExt i * h)) = ω.1 + M.cExt i * h := by
        have hlo : -r ≤ ω.1 + M.cExt i * h := by
          have := mul_nonneg (M.cExt_nonneg hM i) hh.le
          linarith [ω.2.1]
        have hhi : ω.1 + M.cExt i * h ≤ 0 := by linarith
        rw [max_eq_right hlo, min_eq_right hhi]
      have hpt : (⟨min 0 (max (-r) (ω.1 + M.cExt i * h)),
          ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩⟩ : Set.Icc (-r) 0) =
          ⟨ω.1 + M.cExt i * h,
            ⟨by have := mul_nonneg (M.cExt_nonneg hM i) hh.le; linarith [ω.2.1],
             by linarith [hω]⟩⟩ := Subtype.ext hmin
      simp only [hge, ↓reduceIte, hpt]
  · intro ω
    simp only [explicitLinearStep, ContinuousMap.coe_mk, Fin.lastCases_last]

/-- Iterated explicit TSRK trajectory on the scalar affine RFDE $f(t, \varphi) = \varphi(0) + g(t)$
starting from $z_0$ at $t_0$. -/
noncomputable def explicitLinearSeq {s : ℕ} (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) (t0 h : ℝ) (hh : 0 < h)
    (z0 : StageHistorySpace s r ℝ) : ℕ → StageHistorySpace s r ℝ
  | 0 => z0
  | n + 1 =>
    explicitLinearStep M hM hr g (t0 + (n : ℝ) * h) h hh
      (explicitLinearSeq M hM hr g t0 h hh z0 n)

@[simp] lemma explicitLinearSeq_zero {s : ℕ} (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) (t0 h : ℝ) (hh : 0 < h)
    (z0 : StageHistorySpace s r ℝ) :
    explicitLinearSeq M hM hr g t0 h hh z0 0 = z0 := rfl

/-- Each transition of `explicitLinearSeq` satisfies `IsTSRKStepMatrix` for an explicit method. -/
lemma explicitLinearSeq_isTSRKStepMatrix {s : ℕ} (M : TSRKMethod s)
    (hM : M.IsBasicValid) (hExp : M.IsExplicit) {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ)
    (t0 h : ℝ) (hh : 0 < h) (z0 : StageHistorySpace s r ℝ) (n : ℕ) :
    M.IsTSRKStepMatrix hM (fun t (φ : HistorySpace r ℝ) ↦ φ ⟨0, ⟨by linarith, le_rfl⟩⟩ + g t)
      (t0 + (n : ℝ) * h) h hh.le
      (explicitLinearSeq M hM hr g t0 h hh z0 n)
      (explicitLinearSeq M hM hr g t0 h hh z0 (n + 1)) :=
  explicitLinearStep_isTSRKStepMatrix M hM hExp hr g (t0 + (n : ℝ) * h) h hh _

/-- Global Lipschitz bound $L = 1$ for $f(t, \varphi) = \varphi(0) + g(t)$. -/
lemma linearRFDE_lipschitz {r : ℝ} (hr : 0 ≤ r) (g : ℝ → ℝ) :
    IsRFDELipschitz (fun t (φ : HistorySpace r ℝ) ↦ φ ⟨0, ⟨by linarith, le_rfl⟩⟩ + g t) 1 := by
  refine ⟨zero_le_one, fun t φ ψ ↦ ?_⟩
  have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
  have hsub : (φ ⟨0, h0r⟩ + g t) - (ψ ⟨0, h0r⟩ + g t) = (φ - ψ) ⟨0, h0r⟩ := by
    simp only [ContinuousMap.sub_apply]; ring
  rw [Real.norm_eq_abs, ← Real.norm_eq_abs, hsub, one_mul]
  exact norm_apply_le_historySpace (φ - ψ) ⟨0, h0r⟩

/-- Fréchet differentiability and constant-derivative bound $0$ for
$f(t, \varphi) = \varphi(0) + g(t)$. -/
lemma linearRFDE_diff {r : ℝ} (hr : 0 ≤ r) (g : ℝ → ℝ) :
    (∀ (t : ℝ) (φ : HistorySpace r ℝ),
      DifferentiableAt ℝ (fun ψ : HistorySpace r ℝ ↦ ψ ⟨0, ⟨by linarith, le_rfl⟩⟩ + g t) φ) ∧
    (∀ (t : ℝ) (φ ψ : HistorySpace r ℝ),
      ‖fderiv ℝ (fun ξ : HistorySpace r ℝ ↦ ξ ⟨0, ⟨by linarith, le_rfl⟩⟩ + g t) φ -
        fderiv ℝ (fun ξ : HistorySpace r ℝ ↦ ξ ⟨0, ⟨by linarith, le_rfl⟩⟩ + g t) ψ‖ ≤
          0 * ‖φ - ψ‖) := by
  have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
  let L0 : HistorySpace r ℝ →L[ℝ] ℝ :=
    { toFun := fun φ ↦ φ ⟨0, h0r⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_eval_const (⟨0, h0r⟩ : Set.Icc (-r) 0) }
  have hHas : ∀ (t : ℝ) (φ : HistorySpace r ℝ),
      HasFDerivAt (fun ψ : HistorySpace r ℝ ↦ ψ ⟨0, h0r⟩ + g t) L0 φ := fun t φ ↦ by
    simpa [L0] using (L0.hasFDerivAt (x := φ)).add_const (g t)
  refine ⟨fun t φ ↦ (hHas t φ).differentiableAt, fun t φ ψ ↦ ?_⟩
  rw [(hHas t φ).fderiv, (hHas t ψ).fderiv]
  simp

/-- Failure of discrete convergence implies failure of uniform convergence. -/
lemma not_hasUniformConvergence_of_not_hasDiscreteConvergence {s : ℕ} {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] (hr : 0 ≤ r)
    (qErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h) (q : ℕ)
    (hNotDisc : ¬ HasDiscreteConvergence hr qErr N hN q) :
    ¬ HasUniformConvergence qErr N hN q := by
  intro hUnif
  apply hNotDisc
  rw [hasUniformConvergence_def] at hUnif
  rw [hasDiscreteConvergence_def]
  have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
  refine Asymptotics.IsBigO.trans ?_ hUnif
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ ?_)
  have hsup1 : 0 ≤ Finset.sup' (Finset.Icc 1 (N h)) (Finset.nonempty_Icc.mpr (hN h))
      (fun n ↦ ‖qErr h n ⟨0, h0r⟩ (Fin.last s).castSucc‖) :=
    (norm_nonneg _).trans (Finset.le_sup'
      (fun n ↦ ‖qErr h n ⟨0, h0r⟩ (Fin.last s).castSucc‖) (Finset.left_mem_Icc.mpr (hN h)))
  have hsup2 : 0 ≤ Finset.sup' (Finset.Icc 1 (N h)) (Finset.nonempty_Icc.mpr (hN h))
      (fun n ↦ ‖stageComponent (qErr h n) (Fin.last s).castSucc‖) :=
    (norm_nonneg _).trans (Finset.le_sup'
      (fun n ↦ ‖stageComponent (qErr h n) (Fin.last s).castSucc‖)
      (Finset.left_mem_Icc.mpr (hN h)))
  rw [Real.norm_eq_abs, abs_of_nonneg hsup1, Real.norm_eq_abs, abs_of_nonneg hsup2, one_mul]
  refine Finset.sup'_le _ _ fun n hn ↦ ?_
  refine le_trans ?_
    (Finset.le_sup' (fun m ↦ ‖stageComponent (qErr h m) (Fin.last s).castSucc‖) hn)
  simpa only [stageComponent_apply] using
    norm_apply_le_historySpace (stageComponent (qErr h n) (Fin.last s).castSucc) ⟨0, h0r⟩

end LinearExplicitTrajectory

section Theorem36Counterexample

/-- Two-stage explicit zero-stable TSRK method ($c = [1, 1]$,
$v(\alpha) = 1 - \frac{3}{5}\alpha^2 + \frac{2}{5}\alpha^3$,
$b_1(\alpha) = b_2(\alpha) = \frac{1}{10}\alpha^2(\alpha + 1)$,
$\widetilde{b}_1(\alpha) = \alpha + \frac{2}{5}\alpha^2 - \frac{3}{5}\alpha^3$,
$\widetilde{b}_2 = 0$, $u = [1, 1]$, $a_{21}(\alpha) = \alpha^2$,
$\widetilde{a}_{11}(\alpha) = \alpha$, $\widetilde{a}_{21}(\alpha) = \alpha - \alpha^2$,
all other stage entries $0$) demonstrating the necessity of the confluent $\widetilde{b}$
condition in Theorem 3.6. -/
noncomputable def unamendedThm36Method : TSRKMethod 2 where
  c := ![1, 1]
  a := ![![0, 0], ![X ^ 2, 0]]
  aTilde := ![![X, 0], ![X - X ^ 2, 0]]
  u := ![1, 1]
  b := ![C (1 / 10) * X ^ 2 * (X + 1), C (1 / 10) * X ^ 2 * (X + 1)]
  bTilde := ![X + C (2 / 5) * X ^ 2 - C (3 / 5) * X ^ 3, 0]
  v := 1 - C (3 / 5) * X ^ 2 + C (2 / 5) * X ^ 3

lemma unamendedThm36Method_isBasicValid : unamendedThm36Method.IsBasicValid := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases i <;> simp [unamendedThm36Method]
  · fin_cases i <;> fin_cases j <;> simp [unamendedThm36Method]
  · fin_cases i <;> fin_cases j <;> simp [unamendedThm36Method]
  · fin_cases i <;> simp [unamendedThm36Method]
  · fin_cases j <;> simp [unamendedThm36Method]
  · fin_cases j <;> simp [unamendedThm36Method]
  · simp [unamendedThm36Method]

lemma unamendedThm36Method_isExplicit : unamendedThm36Method.IsExplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [unamendedThm36Method]

lemma unamendedThm36Method_isZeroStable : unamendedThm36Method.IsZeroStable := by
  rw [TSRKMethod.isZeroStable_iff]
  have hv : unamendedThm36Method.uShiftedExt 0 (Fin.last 2) 0 = 4 / 5 := by
    rw [TSRKMethod.uShiftedExt_of_ge _ 0 (Fin.last 2) (by simp),
      TSRKMethod.uExt_last, TSRKMethod.cExt_last, zero_div, zero_add]
    simp [unamendedThm36Method]
    norm_num
  rw [hv]
  norm_num

lemma unamendedThm36Method_stageOrderOne :
    unamendedThm36Method.HasUniformStageOrderCond 1 := by
  intro k hk
  have hk1 : k = 1 := by have := Finset.mem_Icc.mp hk; omega
  subst hk1
  refine ⟨fun α _ ↦ ?_, fun i α _ ↦ ?_⟩
  · rw [TSRKMethod.gammaPoly_eval _ le_rfl α, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [unamendedThm36Method]
    ring
  · rw [TSRKMethod.gammaStagePoly_eval _ i.castSucc le_rfl α,
      Fin.sum_univ_two, Fin.sum_univ_two, TSRKMethod.uExt_castSucc]
    simp only [TSRKMethod.aTildeExt_castSucc, TSRKMethod.aExt_castSucc]
    fin_cases i <;> simp [unamendedThm36Method]

lemma unamendedThm36Method_gammaPoly_two (α : ℝ) :
    (unamendedThm36Method.gammaPoly 2).eval α = 0 := by
  rw [TSRKMethod.gammaPoly_eval _ (by omega : 1 ≤ 2) α, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [unamendedThm36Method]
  ring

lemma unamendedThm36Method_gammaPoly_three (α : ℝ) :
    (unamendedThm36Method.gammaPoly 3).eval α = 0 := by
  rw [TSRKMethod.gammaPoly_eval _ (by omega : 1 ≤ 3) α, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [unamendedThm36Method]
  ring

lemma unamendedThm36Method_gammaStage2_zero (β : ℝ) :
    (unamendedThm36Method.gammaStagePoly (0 : Fin 2).castSucc 2).eval β = -(β ^ 2) / 2 := by
  rw [TSRKMethod.gammaStagePoly_eval _ _ (by omega : 1 ≤ 2) β,
    Fin.sum_univ_two, Fin.sum_univ_two, TSRKMethod.uExt_castSucc]
  simp only [TSRKMethod.aTildeExt_castSucc, TSRKMethod.aExt_castSucc]
  simp [unamendedThm36Method]
  ring

lemma unamendedThm36Method_gammaStage2_one (β : ℝ) :
    (unamendedThm36Method.gammaStagePoly (1 : Fin 2).castSucc 2).eval β = β ^ 2 / 2 := by
  rw [TSRKMethod.gammaStagePoly_eval _ _ (by omega : 1 ≤ 2) β,
    Fin.sum_univ_two, Fin.sum_univ_two, TSRKMethod.uExt_castSucc]
  simp only [TSRKMethod.aTildeExt_castSucc, TSRKMethod.aExt_castSucc]
  simp [unamendedThm36Method]
  ring

lemma unamendedThm36Method_b_confluentSum1 (m : Fin 2) (α β : ℝ) :
    unamendedThm36Method.confluentSum1 unamendedThm36Method.b
      (fun i ↦ unamendedThm36Method.gammaStagePoly i.castSucc 2) m α β = 0 := by
  rw [TSRKMethod.confluentSum1_eq, Fin.sum_univ_two]
  have h01 : unamendedThm36Method.c 0 = 1 := rfl
  have h11 : unamendedThm36Method.c 1 = 1 := rfl
  have hm1 : unamendedThm36Method.c m = 1 := by fin_cases m <;> rfl
  simp only [h01, h11, hm1, ↓reduceIte, unamendedThm36Method_gammaStage2_zero,
    unamendedThm36Method_gammaStage2_one]
  simp [unamendedThm36Method]
  ring

lemma unamendedThm36Method_bTilde_confluentSum1_ne_zero :
    unamendedThm36Method.confluentSum1 unamendedThm36Method.bTilde
      (fun i ↦ unamendedThm36Method.gammaStagePoly i.castSucc 2) 0 1 1 = -2 / 5 := by
  rw [TSRKMethod.confluentSum1_eq, Fin.sum_univ_two]
  have h01 : unamendedThm36Method.c 0 = 1 := rfl
  have h11 : unamendedThm36Method.c 1 = 1 := rfl
  simp only [h01, h11, ↓reduceIte, unamendedThm36Method_gammaStage2_zero,
    unamendedThm36Method_gammaStage2_one]
  simp [unamendedThm36Method]
  norm_num

/-- All conditions required by the unamended Theorem 3.6 in `arXiv:1704.04619v1` hold for
`unamendedThm36Method`, yet the amended confluent condition on $\widetilde{b}$ fails. -/
theorem unamendedThm36Method_satisfies_unamended_thm36 :
    unamendedThm36Method.IsBasicValid ∧
    unamendedThm36Method.IsExplicit ∧
    unamendedThm36Method.IsZeroStable ∧
    unamendedThm36Method.HasUniformStageOrderCond 1 ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, (unamendedThm36Method.gammaPoly 2).eval α = 0) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, (unamendedThm36Method.gammaPoly 3).eval α = 0) ∧
    (∀ (m : Fin 2), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (unamendedThm36Method.c m),
      unamendedThm36Method.confluentSum1 unamendedThm36Method.b
        (fun i ↦ unamendedThm36Method.gammaStagePoly i.castSucc 2) m α β = 0) ∧
    ¬ unamendedThm36Method.HasOrderThreeCond := by
  refine ⟨unamendedThm36Method_isBasicValid, unamendedThm36Method_isExplicit,
    unamendedThm36Method_isZeroStable, unamendedThm36Method_stageOrderOne,
    fun α _ ↦ unamendedThm36Method_gammaPoly_two α,
    fun α _ ↦ unamendedThm36Method_gammaPoly_three α,
    fun m α _ β _ ↦ unamendedThm36Method_b_confluentSum1 m α β, fun hOrd ↦ ?_⟩
  have h := hOrd.2.2.2.2 0 1 ⟨zero_le_one, le_rfl⟩ 1
    (by simp [unamendedThm36Method])
  rw [unamendedThm36Method_bTilde_confluentSum1_ne_zero] at h
  norm_num at h

private lemma order3_recurrence_lower_bound {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 4 ≤ N)
    (hNh_ge : 1 / 2 ≤ ((N : ℝ) - 1) * h) (e : ℕ → ℝ) (qS : ℕ → Fin 2 → ℝ)
    (hInit : e 0 = 0 ∧ qS 0 0 = 0)
    (hRec : ∀ n, n < N →
      qS (n + 1) 0 = e n + h * qS n 0 + h ^ 2 ∧
      qS (n + 1) 1 = e n + h * qS (n + 1) 0 - h ^ 2 ∧
      e (n + 1) = (1 / 5 : ℝ) * (if n = 0 then 0 else e (n - 1)) + (4 / 5 : ℝ) * e n +
        (4 / 5 : ℝ) * h * qS n 0 + (1 / 5 : ℝ) * h * (qS (n + 1) 0 + qS (n + 1) 1)) :
    (1 / 3 : ℝ) * h ^ 2 ≤ max (e N) (e (N - 1)) := by
  have hInv : ∀ n, n ≤ N → 0 ≤ e n ∧ (n = 0 ∨ h ^ 2 ≤ qS n 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnN
      rcases n with _ | n
      · exact ⟨by linarith only [hInit.1], Or.inl rfl⟩
      · obtain ⟨he_nn, hq_pos⟩ := ih n (Nat.lt_succ_self n) (Nat.le_of_succ_le hnN)
        obtain ⟨hq0, hq1, he⟩ := hRec n hnN
        have hqSn0_nn : 0 ≤ qS n 0 := by
          rcases hq_pos with rfl | hle
          · linarith only [hInit.2]
          · linarith only [hle, sq_nonneg h]
        have hq0_ge : h ^ 2 ≤ qS (n + 1) 0 := by
          nlinarith only [hq0, he_nn, hqSn0_nn, hh]
        have hSum_nn : 0 ≤ qS (n + 1) 0 + qS (n + 1) 1 := by
          have hq0_nn : 0 ≤ qS (n + 1) 0 := (sq_nonneg h).trans hq0_ge
          have hSum_eq : qS (n + 1) 0 + qS (n + 1) 1 =
              2 * e n + h * qS n 0 + h * qS (n + 1) 0 := by linarith only [hq0, hq1]
          rw [hSum_eq]
          nlinarith only [he_nn, hqSn0_nn, hq0_nn, hh]
        have hePrev_nn : 0 ≤ if n = 0 then (0 : ℝ) else e (n - 1) := by
          cases n with
          | zero => simp
          | succ m =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            exact (ih m (by omega) (by omega)).1
        have he1_nn : 0 ≤ e (n + 1) := by
          nlinarith only [he, hePrev_nn, he_nn, hqSn0_nn, hSum_nn, hh]
        exact ⟨he1_nn, Or.inr hq0_ge⟩
  have hGrowth : ∀ n, 1 ≤ n → n ≤ N →
      (4 / 5 : ℝ) * ((n : ℝ) - 1) * h ^ 3 ≤ e n + (1 / 5 : ℝ) * e (n - 1) := by
    intro n hn1 hnN
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp only [Nat.zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul, Nat.sub_self,
          hInit.1]
        linarith only [(hInv 1 hnN).1]
      | succ m' =>
        have ih' := ih (by omega) (Nat.le_of_succ_le hnN)
        obtain ⟨hq0, hq1, he⟩ := hRec (m' + 1) hnN
        have hq_ge : h ^ 2 ≤ qS (m' + 1) 0 := by
          rcases (hInv (m' + 1) (Nat.le_of_succ_le hnN)).2 with h0 | hle
          · omega
          · exact hle
        have hqSum_nn : 0 ≤ qS (m' + 2) 0 + qS (m' + 2) 1 := by
          have he_nn := (hInv (m' + 1) (Nat.le_of_succ_le hnN)).1
          have hq_nn : 0 ≤ qS (m' + 1) 0 := (sq_nonneg h).trans hq_ge
          have hq2_nn : 0 ≤ qS (m' + 2) 0 := by
            nlinarith only [hq0, he_nn, hq_nn, hh]
          have hSum_eq : qS (m' + 2) 0 + qS (m' + 2) 1 =
              2 * e (m' + 1) + h * qS (m' + 1) 0 + h * qS (m' + 2) 0 := by
            linarith only [hq0, hq1]
          rw [hSum_eq]
          nlinarith only [he_nn, hq_nn, hq2_nn, hh]
        have hStep : (4 / 5 : ℝ) * h ^ 3 ≤
            (e (m' + 2) + (1 / 5 : ℝ) * e (m' + 1)) -
            (e (m' + 1) + (1 / 5 : ℝ) * e m') := by
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel] at he
          nlinarith only [he, hq_ge, hqSum_nn, hh]
        simp only [Nat.add_sub_cancel] at ih' ⊢
        push_cast at ih' ⊢
        linarith only [ih', hStep]
  have hG := hGrowth N (by omega) le_rfl
  have hComb : e N + (1 / 5 : ℝ) * e (N - 1) ≤ (6 / 5 : ℝ) * max (e N) (e (N - 1)) := by
    linarith only [le_max_left (e N) (e (N - 1)), le_max_right (e N) (e (N - 1))]
  have hGe2 : (4 / 5 : ℝ) * ((N : ℝ) - 1) * h ^ 3 ≥ (2 / 5 : ℝ) * h ^ 2 := by
    calc
      (4 / 5 : ℝ) * ((N : ℝ) - 1) * h ^ 3 =
          (4 / 5 : ℝ) * (((N : ℝ) - 1) * h) * h ^ 2 := by ring
      _ ≥ (4 / 5 : ℝ) * (1 / 2) * h ^ 2 := by
        have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
        nlinarith only [hNh_ge, hh2]
      _ = (2 / 5 : ℝ) * h ^ 2 := by ring
  linarith only [hG, hComb, hGe2]

/-- Counterexample showing that Theorem 3.6 of `arXiv:1704.04619v1` fails without the confluent
condition $\sum_{c_i = c_m^*} \widetilde{b}_i(\alpha) \Gamma_{i,2}(\beta) = 0$:
`unamendedThm36Method` satisfies all hypotheses of unamended Theorem 3.6, yet with exact starting
history $z^{[0]} = Z^{[0]}$ on $y(t) = t^2$ ($f(t, \varphi) = \varphi(0) + 2t - t^2$), it fails
both discrete and uniform convergence of order $3$. -/
theorem unamended_theorem_3_6_counterexample :
    ∃ (f : ℝ → HistorySpace 1 ℝ → ℝ) (y : ℝ → ℝ) (φInit : HistorySpace 1 ℝ)
      (N : ℝ → ℕ) (hN : ∀ h, 2 ≤ N h)
      (hy : ∀ (h : ℝ) (_hh : 0 < h) (k : ℕ), k ≤ N h →
        ContinuousOn y (Set.Icc (0 - 1 - h) (0 + ((k : ℝ) + unamendedThm36Method.maxAbsNode) * h)))
      (z qErr : ℝ → ℕ → StageHistorySpace 2 1 ℝ),
      IsRFDELipschitz f 1 ∧
      (∀ (t : ℝ) (φ : HistorySpace 1 ℝ), DifferentiableAt ℝ (f t) φ) ∧
      (∀ (t : ℝ) (φ ψ : HistorySpace 1 ℝ), ‖fderiv ℝ (f t) φ - fderiv ℝ (f t) ψ‖ ≤ 0 * ‖φ - ψ‖) ∧
      IsRFDESolution f (-2) 3 φInit y ∧
      ContDiffOn ℝ 4 y (Set.Icc (-2) 3) ∧
      (∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (N h : ℝ) * h ≤ 1 - 0) ∧
      (∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
        (-2 : ℝ) ≤ 0 - h ∧ 0 - 1 - h ∈ Set.Icc (-2 : ℝ) 3 ∧
          unamendedThm36Method.maxAbsNode * h ≤ 1 ∧
          0 + ((N h : ℝ) + unamendedThm36Method.maxAbsNode) * h ≤ 3) ∧
      (∀ (h : ℝ) (hh : 0 < h) (k : ℕ), k < N h →
        unamendedThm36Method.IsTSRKStepMatrix unamendedThm36Method_isBasicValid f
          (0 + (k : ℝ) * h) h hh.le (z h k) (z h (k + 1))) ∧
      (∀ (h : ℝ) (hh : 0 < h) (k : ℕ) (hk : k ≤ N h),
        qErr h k = globalError (exactStageSeq unamendedThm36Method unamendedThm36Method_isBasicValid
          y 0 h hh.le k (hy h hh k hk)) (z h k)) ∧
      ((fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ 3)) ∧
      ¬ HasDiscreteConvergence (by norm_num : (0 : ℝ) ≤ 1) qErr N
          (fun h ↦ by have := hN h; omega) 3 ∧
      ¬ HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) 3 := by
  let h0r : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  let g : ℝ → ℝ := fun t ↦ 2 * t - t ^ 2
  let f : ℝ → HistorySpace 1 ℝ → ℝ := fun t φ ↦ φ ⟨0, h0r⟩ + g t
  let y : ℝ → ℝ := fun t ↦ t ^ 2
  let φInit : HistorySpace 1 ℝ := ⟨fun θ ↦ (-2 + θ.1) ^ 2, by fun_prop⟩
  let N : ℝ → ℕ := fun h ↦ max 2 (Nat.floor (1 / h))
  have hN : ∀ h, 2 ≤ N h := fun _ ↦ le_max_left _ _
  have hy : ∀ (h : ℝ) (_hh : 0 < h) (k : ℕ), k ≤ N h →
      ContinuousOn y (Set.Icc (0 - 1 - h) (0 + ((k : ℝ) + unamendedThm36Method.maxAbsNode) * h)) :=
    fun _ _ _ _ ↦ Continuous.continuousOn (by fun_prop)
  have hySmoothTop : ContDiff ℝ ⊤ y := ContDiff.pow contDiff_id 2
  have hSol : IsRFDESolution f (-2) 3 φInit y := by
    refine ⟨Continuous.continuousOn (by fun_prop), fun θ ↦ rfl, fun t _ ↦ ?_⟩
    convert ((hasDerivAt_id' t).pow 2).hasDerivWithinAt using 1
    simp only [f, g, historyShift_apply, add_zero, y]
    ring
  have hySmooth4 : ContDiffOn ℝ 4 y (Set.Icc (-2) 3) :=
    (hySmoothTop.of_le le_top).contDiffOn
  have hMaxNode : unamendedThm36Method.maxAbsNode = 4 := by
    change 1 + ∑ i : Fin 3, |unamendedThm36Method.cExt i| = 4
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_two, TSRKMethod.cExt_castSucc,
      TSRKMethod.cExt_castSucc, TSRKMethod.cExt_last]
    have h0 : unamendedThm36Method.c 0 = 1 := rfl
    have h1 : unamendedThm36Method.c 1 = 1 := rfl
    rw [h0, h1]
    norm_num
  let z : ℝ → ℕ → StageHistorySpace 2 1 ℝ := fun h k ↦
    if hh : 0 < h then
      explicitLinearSeq unamendedThm36Method unamendedThm36Method_isBasicValid zero_lt_one g 0 h hh
        (exactStageSeq unamendedThm36Method unamendedThm36Method_isBasicValid y 0 h hh.le 0
          (hy h hh 0 (Nat.zero_le _))) k
    else 0
  let qErr : ℝ → ℕ → StageHistorySpace 2 1 ℝ := fun h k ↦
    if hk : 0 < h ∧ k ≤ N h then
      globalError (exactStageSeq unamendedThm36Method unamendedThm36Method_isBasicValid y 0 h
        hk.1.le k (hy h hk.1 k hk.2)) (z h k)
    else 0
  have hSteps : ∀ (h : ℝ) (hh : 0 < h) (k : ℕ), k < N h →
      unamendedThm36Method.IsTSRKStepMatrix unamendedThm36Method_isBasicValid f (0 + (k : ℝ) * h) h
        hh.le (z h k) (z h (k + 1)) := by
    intro h hh k _
    simp only [z, hh, ↓reduceDIte]
    exact explicitLinearSeq_isTSRKStepMatrix unamendedThm36Method unamendedThm36Method_isBasicValid
      unamendedThm36Method_isExplicit zero_lt_one g 0 h hh _ k
  have hqErr : ∀ (h : ℝ) (hh : 0 < h) (k : ℕ) (hk : k ≤ N h),
      qErr h k = globalError (exactStageSeq unamendedThm36Method unamendedThm36Method_isBasicValid
        y 0 h hh.le k (hy h hh k hk)) (z h k) := by
    intro h hh k hk; simp [qErr, hh, hk]
  have hNotDisc : ¬ HasDiscreteConvergence (by norm_num : (0 : ℝ) ≤ 1) qErr N
      (fun h ↦ by have := hN h; omega) 3 := by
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
    have hN_ge4 : 4 ≤ N h := by omega
    have hNh_le : (N h : ℝ) * h ≤ 1 := by
      rw [hN_eq]
      calc
        (Nat.floor (1 / h) : ℝ) * h ≤ (1 / h) * h :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hh.le
        _ = 1 := div_mul_cancel₀ 1 hh.ne'
    have hNh_ge : 1 / 2 ≤ ((N h : ℝ) - 1) * h := by
      have hgt : 1 / h - 1 < (Nat.floor (1 / h) : ℝ) := Nat.sub_one_lt_floor (1 / h)
      have h1 : (1 / h - 2) * h = 1 - 2 * h := by field_simp [hh.ne']
      rw [hN_eq]
      nlinarith
    have hMeshAt : (-2 : ℝ) ≤ 0 - h ∧ 0 - 1 - h ∈ Set.Icc (-2 : ℝ) 3 ∧
        unamendedThm36Method.maxAbsNode * h ≤ 1 ∧
        0 + ((N h : ℝ) + unamendedThm36Method.maxAbsNode) * h ≤ 3 := by
      have h4 : (4 : ℝ) * h ≤ 1 := by linarith
      have hsum : 0 + ((N h : ℝ) + 4) * h = (N h : ℝ) * h + 4 * h := by ring
      rw [hMaxNode]
      exact ⟨by linarith, ⟨by linarith, by linarith⟩, h4, by rw [hsum]; linarith⟩
    let q0 : ℕ → Fin 4 → ℝ := fun n ↦
      if hn : n ≤ N h then qErr h n ⟨0, h0r⟩ else 0
    let e : ℕ → ℝ := fun n ↦ q0 n (Fin.last 2).castSucc
    let qS : ℕ → Fin 2 → ℝ := fun n j ↦ q0 n j.castSucc.castSucc
    have hRec : ∀ n, n < N h →
        qS (n + 1) 0 = e n + h * qS n 0 + h ^ 2 ∧
        qS (n + 1) 1 = e n + h * qS (n + 1) 0 - h ^ 2 ∧
        e (n + 1) = (1 / 5 : ℝ) * (if n = 0 then 0 else e (n - 1)) + (4 / 5 : ℝ) * e n +
          (4 / 5 : ℝ) * h * qS n 0 + (1 / 5 : ℝ) * h * (qS (n + 1) 0 + qS (n + 1) 1) := by
      intro n hn
      have hStepN := hSteps h hh n hn
      have hGE := unamendedThm36Method.globalError_step_zero_eq unamendedThm36Method_isBasicValid
        (y := y) (t0 := 0) (by norm_num : (0 : ℝ) ≤ 1) hh n
        (hyPrev := hy h hh n hn.le) (hyCurr := hy h hh (n + 1) hn) hStepN
      dsimp only at hGE
      have hqPrev :
          globalError (exactStageSeq unamendedThm36Method unamendedThm36Method_isBasicValid
            y 0 h hh.le n (hy h hh n hn.le)) (z h n) ⟨0, h0r⟩ = q0 n := by
        simp [q0, hn.le, qErr, hh]
      have hqCurr :
          globalError (exactStageSeq unamendedThm36Method unamendedThm36Method_isBasicValid
            y 0 h hh.le (n + 1) (hy h hh (n + 1) hn)) (z h (n + 1)) ⟨0, h0r⟩ = q0 (n + 1) := by
        simp [q0, hn, qErr, hh]
      rw [hqPrev, hqCurr] at hGE
      have hdPhiPrev : ∀ j : Fin 2,
          (unamendedThm36Method.stageRHS f (0 + (n : ℝ) * h) h
              (stageComponent (exactStageSeq unamendedThm36Method unamendedThm36Method_isBasicValid
                y 0 h hh.le n (hy h hh n hn.le))) -
            unamendedThm36Method.stageRHS f (0 + (n : ℝ) * h) h
              (stageComponent (z h n))) j.castSucc.castSucc = qS n j := fun j ↦ by
        simp only [Pi.sub_apply, TSRKMethod.stageRHS_castSucc_castSucc, f, stageComponent_apply]
        have hEq : qS n j =
            exactStageSeq unamendedThm36Method unamendedThm36Method_isBasicValid
              y 0 h hh.le n (hy h hh n hn.le) ⟨0, h0r⟩ j.castSucc.castSucc -
            z h n ⟨0, h0r⟩ j.castSucc.castSucc := by
          simp [qS, q0, hn.le, qErr, hh, globalError_apply]
        linarith only [hEq]
      have hdPhiCurr : ∀ j : Fin 2,
          (unamendedThm36Method.stageRHS f (0 + (n : ℝ) * h + h) h
              (stageComponent (exactStageSeq unamendedThm36Method unamendedThm36Method_isBasicValid
                y 0 h hh.le (n + 1) (hy h hh (n + 1) hn))) -
            unamendedThm36Method.stageRHS f (0 + (n : ℝ) * h + h) h
              (stageComponent (z h (n + 1)))) j.castSucc.castSucc = qS (n + 1) j := fun j ↦ by
        simp only [Pi.sub_apply, TSRKMethod.stageRHS_castSucc_castSucc, f, stageComponent_apply]
        have hEq : qS (n + 1) j =
            exactStageSeq unamendedThm36Method unamendedThm36Method_isBasicValid
              y 0 h hh.le (n + 1) (hy h hh (n + 1) hn) ⟨0, h0r⟩ j.castSucc.castSucc -
            z h (n + 1) ⟨0, h0r⟩ j.castSucc.castSucc := by
          simp [qS, q0, hn, qErr, hh, globalError_apply]
        linarith only [hEq]
      have hStepBound : ∀ i : Fin 3, unamendedThm36Method.cExt i * h ≤ 1 := fun i ↦ by
        have := (abs_le.mp (unamendedThm36Method.abs_cExt_le_maxAbsNode i)).2
        have hmul := mul_le_mul_of_nonneg_right this hh.le
        linarith only [hmul, hMeshAt.2.2.1]
      have hZero3 : ∀ w ∈ Set.Icc (-2 : ℝ) 3, iteratedDerivWithin 3 y (Set.Icc (-2) 3) w = 0 := by
        intro w hw
        have hU := uniqueDiffOn_Icc (by norm_num : (-2 : ℝ) < 3)
        rw [iteratedDerivWithin_eq_iteratedDeriv hU (hySmoothTop.of_le le_top).contDiffAt hw]
        have h23 : (2 : ℕ).descFactorial 3 = 0 := by decide
        have hp : iteratedDeriv 3 (fun t : ℝ ↦ t ^ 2) w = 0 := by
          rw [iteratedDeriv_pow 2 3, h23]
          simp
        exact hp
      have hy2 : ∀ w ∈ Set.Icc (-2 : ℝ) 3, iteratedDerivWithin 2 y (Set.Icc (-2) 3) w = 2 := by
        intro w hw
        have hU := uniqueDiffOn_Icc (by norm_num : (-2 : ℝ) < 3)
        rw [iteratedDerivWithin_eq_iteratedDeriv hU (hySmoothTop.of_le le_top).contDiffAt hw]
        have h22 : (2 : ℕ).descFactorial 2 = 2 := by decide
        have hp : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) w = 2 := by
          rw [iteratedDeriv_pow 2 2, h22]
          simp
        exact hp
      have hDef : ∀ (i : Fin 3) (ω : Set.Icc (-1 : ℝ) 0), ω.1 = 0 →
          h • localDefect unamendedThm36Method unamendedThm36Method_isBasicValid f y 0 h hh.le n
              (hy h hh n hn.le) (hy h hh (n + 1) hn) ω i.castSucc =
            -((unamendedThm36Method.gammaStagePoly i 2).eval (unamendedThm36Method.cExt i) *
              2 * h ^ 2) := fun i ω hω0 ↦ by
        have hcNn : 0 ≤ unamendedThm36Method.cExt i :=
          unamendedThm36Method.cExt_nonneg unamendedThm36Method_isBasicValid i
        have hα : unamendedThm36Method.cExt i ∈ Set.Icc (0 : ℝ) (unamendedThm36Method.cExt i) :=
          ⟨hcNn, le_rfl⟩
        have hωEq : (unamendedThm36Method.cExt i - unamendedThm36Method.cExt i) * h = 0 := by
          ring
        have hωMem : (unamendedThm36Method.cExt i - unamendedThm36Method.cExt i) * h ∈
            Set.Icc (-1 : ℝ) 0 := by rw [hωEq]; exact h0r
        have hnLo : (-2 : ℝ) ≤ 0 + (n : ℝ) * h - h := by
          have : (0 : ℝ) ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.le
          linarith only [this, hMeshAt.1]
        have hnHi : 0 + (((n + 1 : ℕ) : ℝ) + unamendedThm36Method.maxAbsNode) * h ≤ 3 := by
          have hle : ((n + 1 : ℕ) : ℝ) ≤ (N h : ℝ) := by exact_mod_cast hn
          have hmul := mul_le_mul_of_nonneg_right hle hh.le
          have h1 : (((n + 1 : ℕ) : ℝ) + unamendedThm36Method.maxAbsNode) * h =
              ((n + 1 : ℕ) : ℝ) * h + unamendedThm36Method.maxAbsNode * h := add_mul _ _ _
          have h2 : ((N h : ℝ) + unamendedThm36Method.maxAbsNode) * h =
              (N h : ℝ) * h + unamendedThm36Method.maxAbsNode * h := add_mul _ _ _
          linarith only [hmul, h1, h2, hMeshAt.2.2.2]
        have hQ := localDefect_apply_eq_quadDefect unamendedThm36Method
          unamendedThm36Method_isBasicValid hSol (by norm_num : (-2 : ℝ) < 3) hh hStepBound n
          hnLo hnHi (hy h hh n hn.le) (hy h hh (n + 1) hn) i hα hωMem
        have hSub0 : (⟨(unamendedThm36Method.cExt i - unamendedThm36Method.cExt i) * h,
            hωMem⟩ : Set.Icc (-1 : ℝ) 0) = ω := Subtype.ext (hωEq.trans hω0.symm)
        rw [hSub0] at hQ
        have h1M : 1 ≤ unamendedThm36Method.maxAbsNode := unamendedThm36Method.one_le_maxAbsNode
        have hMemT : 0 + (n : ℝ) * h ∈ Set.Icc (-2 : ℝ) 3 := by
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          refine ⟨by nlinarith only [hn_nn, hh.le], ?_⟩
          have hle : (n : ℝ) ≤ (N h : ℝ) := by exact_mod_cast hn.le
          have hmul := mul_le_mul_of_nonneg_right hle hh.le
          have h2 : ((N h : ℝ) + unamendedThm36Method.maxAbsNode) * h =
              (N h : ℝ) * h + unamendedThm36Method.maxAbsNode * h := add_mul _ _ _
          linarith only [hmul, h2, hMeshAt.2.2.2, mul_nonneg (zero_le_one.trans h1M) hh.le]
        have hMemSub : 0 + (n : ℝ) * h - h ∈ Set.Icc (-2 : ℝ) 3 :=
          ⟨hnLo, by linarith only [hMemT.2, hh.le]⟩
        have hMemStg : ∀ j : Fin 2, 0 + (n : ℝ) * h - (1 - unamendedThm36Method.c j) * h ∈
            Set.Icc (-2 : ℝ) 3 := fun j ↦ by
          have hc0 : unamendedThm36Method.c j = 1 := by fin_cases j <;> rfl
          simpa [hc0] using hMemT
        have hMemCurr : ∀ j : Fin 2, 0 + (n : ℝ) * h + unamendedThm36Method.c j * h ∈
            Set.Icc (-2 : ℝ) 3 := fun j ↦ by
          have hc0 : unamendedThm36Method.c j = 1 := by fin_cases j <;> rfl
          rw [hc0, one_mul]
          have h1 : (((n + 1 : ℕ) : ℝ) + unamendedThm36Method.maxAbsNode) * h =
              ((n + 1 : ℕ) : ℝ) * h + unamendedThm36Method.maxAbsNode * h := add_mul _ _ _
          push_cast at hnHi h1
          refine ⟨by linarith only [hMemT.1, hh.le], ?_⟩
          linarith only [hnHi, h1, hh.le, mul_nonneg (zero_le_one.trans h1M) hh.le]
        have hMemA : 0 + (n : ℝ) * h + unamendedThm36Method.cExt i * h ∈ Set.Icc (-2 : ℝ) 3 := by
          have hci := (abs_le.mp (unamendedThm36Method.abs_cExt_le_maxAbsNode i)).2
          have hmul := mul_le_mul_of_nonneg_right hci hh.le
          have hcm := mul_nonneg hcNn hh.le
          have h1 : (((n + 1 : ℕ) : ℝ) + unamendedThm36Method.maxAbsNode) * h =
              ((n + 1 : ℕ) : ℝ) * h + unamendedThm36Method.maxAbsNode * h := add_mul _ _ _
          push_cast at hnHi h1
          refine ⟨by linarith only [hMemT.1, hcm], by linarith only [hnHi, h1, hmul, hh.le]⟩
        have hQD := unamendedThm36Method.quadDefect_eq_neg_sum_of_iteratedDeriv_eq_zero
          (by omega : 1 ≤ 3) hh.le (hySmooth4.of_le (by exact_mod_cast (by omega : 3 ≤ 4)))
          hMemT hMemSub hMemStg hMemCurr i hMemA hZero3
        rw [hQ, hQD]
        have h12 : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
        have hg1 : (unamendedThm36Method.gammaStagePoly i 1).eval (unamendedThm36Method.cExt i) =
            0 := (unamendedThm36Method.hasUniformStageOrderCond_iff_ext 1).mp
              unamendedThm36Method_stageOrderOne 1 (by simp) i (unamendedThm36Method.cExt i) hα
        rw [h12, Finset.sum_pair (by omega : 1 ≠ 2), hy2 _ hMemT]
        simp only [hg1, zero_mul, zero_add, smul_eq_mul]
        ring
      have hLast : q0 n (Fin.last 3) = if n = 0 then 0 else e (n - 1) := by
        cases n with
        | zero =>
          simp [q0, qErr, hh, z, explicitLinearSeq_zero, globalError_apply]
        | succ m =>
          have hmN : m < N h := by omega
          have hS := (hSteps h hh m hmN).2.2 ⟨0, h0r⟩
          have hZ : exactStageSeq unamendedThm36Method unamendedThm36Method_isBasicValid y 0 h hh.le
              (m + 1) (hy h hh (m + 1) hn.le) ⟨0, h0r⟩ (Fin.last 3) =
              exactStageSeq unamendedThm36Method unamendedThm36Method_isBasicValid y 0 h hh.le
                m (hy h hh m hmN.le) ⟨0, h0r⟩ (Fin.last 2).castSucc := by
            simp only [exactStageSeq_apply_last, exactStageSeq_apply_last_castSucc,
              Nat.cast_add, Nat.cast_one, add_zero]
            congr 1; ring
          have hEq : q0 (m + 1) (Fin.last 3) = e m := by
            dsimp only [e, q0]
            simp only [hn.le, hmN.le, ↓reduceDIte]
            rw [hqErr h hh (m + 1) hn.le, hqErr h hh m hmN.le,
              globalError_apply, globalError_apply, Pi.sub_apply, Pi.sub_apply, hZ, hS]
          simpa using hEq
      have hce0 : ∀ i : Fin 3, -unamendedThm36Method.cExt i * h ≤ 0 := fun i ↦ by
        have := mul_nonneg (unamendedThm36Method.cExt_nonneg unamendedThm36Method_isBasicValid i)
          hh.le
        linarith only [this]
      have huS : ∀ i : Fin 3,
          unamendedThm36Method.uShiftedExt 0 i 0 =
            (unamendedThm36Method.uExt i).eval (unamendedThm36Method.cExt i) := fun i ↦ by
        rw [unamendedThm36Method.uShiftedExt_of_ge 0 i (by simp)]
        simp
      have hRow0 := congr_fun hGE (0 : Fin 2).castSucc.castSucc
      have hRow1 := congr_fun hGE (1 : Fin 2).castSucc.castSucc
      have hRow2 := congr_fun hGE (Fin.last 2).castSucc
      simp only [Pi.add_apply, Pi.smul_apply, TSRKMethod.matVecMul_matM_castSucc,
        TSRKMethod.matVecMul_matATilde_castSucc, TSRKMethod.matVecMul_matA_castSucc,
        Fin.sum_univ_two, hdPhiPrev, hdPhiCurr] at hRow0 hRow1 hRow2
      simp only [huS, unamendedThm36Method.aTildeShiftedExt_of_ge h _ _ (hce0 _),
        unamendedThm36Method.aShiftedExt_of_ge h _ _ (hce0 _),
        zero_div, zero_add, TSRKMethod.cExt_castSucc, TSRKMethod.cExt_last,
        TSRKMethod.uExt_castSucc, TSRKMethod.uExt_last,
        TSRKMethod.aTildeExt_castSucc, TSRKMethod.aTildeExt_last,
        TSRKMethod.aExt_castSucc, TSRKMethod.aExt_last] at hRow0 hRow1 hRow2
      have hD0 : ∀ (ω : Set.Icc (-1 : ℝ) 0), ω.1 = 0 →
          h • localDefect unamendedThm36Method unamendedThm36Method_isBasicValid f y 0 h hh.le n
              (hy h hh n hn.le) (hy h hh (n + 1) hn) ω
              (0 : Fin 2).castSucc.castSucc = h ^ 2 := fun ω hω0 ↦ by
        have h := hDef (0 : Fin 2).castSucc ω hω0
        have hc0 : unamendedThm36Method.c 0 = 1 := rfl
        simp only [TSRKMethod.cExt_castSucc, hc0, unamendedThm36Method_gammaStage2_zero] at h
        linarith only [h]
      have hD1 : ∀ (ω : Set.Icc (-1 : ℝ) 0), ω.1 = 0 →
          h • localDefect unamendedThm36Method unamendedThm36Method_isBasicValid f y 0 h hh.le n
              (hy h hh n hn.le) (hy h hh (n + 1) hn) ω
              (1 : Fin 2).castSucc.castSucc = -(h ^ 2) := fun ω hω0 ↦ by
        have h := hDef (1 : Fin 2).castSucc ω hω0
        have hc1 : unamendedThm36Method.c 1 = 1 := rfl
        simp only [TSRKMethod.cExt_castSucc, hc1, unamendedThm36Method_gammaStage2_one] at h
        linarith only [h]
      have hD2 : ∀ (ω : Set.Icc (-1 : ℝ) 0), ω.1 = 0 →
          h • localDefect unamendedThm36Method unamendedThm36Method_isBasicValid f y 0 h hh.le n
              (hy h hh n hn.le) (hy h hh (n + 1) hn) ω (Fin.last 2).castSucc = 0 :=
        fun ω hω0 ↦ by
          have h := hDef (Fin.last 2) ω hω0
          have hgLast2 : (unamendedThm36Method.gammaStagePoly (Fin.last 2) 2).eval 1 = 0 := by
            rw [TSRKMethod.gammaStagePoly_eval _ (Fin.last 2) (by omega : 1 ≤ 2) 1,
              TSRKMethod.uExt_last, Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [TSRKMethod.aTildeExt_last, TSRKMethod.aExt_last]
            simp [unamendedThm36Method]
            norm_num
          simp only [TSRKMethod.cExt_last, hgLast2, zero_mul, neg_zero] at h
          exact h
      have hc0 : unamendedThm36Method.c 0 = 1 := rfl
      have hc1 : unamendedThm36Method.c 1 = 1 := rfl
      have hu0 : (unamendedThm36Method.u 0).eval 1 = 1 := by simp [unamendedThm36Method]
      have hu1 : (unamendedThm36Method.u 1).eval 1 = 1 := by simp [unamendedThm36Method]
      have hv1 : unamendedThm36Method.v.eval 1 = 4 / 5 := by simp [unamendedThm36Method]; norm_num
      have ha00 : (unamendedThm36Method.a 0 0).eval 1 = 0 := by simp [unamendedThm36Method]
      have ha01 : (unamendedThm36Method.a 0 1).eval 1 = 0 := by simp [unamendedThm36Method]
      have ha10 : (unamendedThm36Method.a 1 0).eval 1 = 1 := by simp [unamendedThm36Method]
      have ha11 : (unamendedThm36Method.a 1 1).eval 1 = 0 := by simp [unamendedThm36Method]
      have haT00 : (unamendedThm36Method.aTilde 0 0).eval 1 = 1 := by simp [unamendedThm36Method]
      have haT01 : (unamendedThm36Method.aTilde 0 1).eval 1 = 0 := by simp [unamendedThm36Method]
      have haT10 : (unamendedThm36Method.aTilde 1 0).eval 1 = 0 := by simp [unamendedThm36Method]
      have haT11 : (unamendedThm36Method.aTilde 1 1).eval 1 = 0 := by simp [unamendedThm36Method]
      have hb0 : (unamendedThm36Method.b 0).eval 1 = 1 / 5 := by
        simp [unamendedThm36Method]; norm_num
      have hb1 : (unamendedThm36Method.b 1).eval 1 = 1 / 5 := by
        simp [unamendedThm36Method]; norm_num
      have hbT0 : (unamendedThm36Method.bTilde 0).eval 1 = 4 / 5 := by
        simp [unamendedThm36Method]; norm_num
      have hbT1 : (unamendedThm36Method.bTilde 1).eval 1 = 0 := by simp [unamendedThm36Method]
      have hqS0 : q0 (n + 1) (0 : Fin 2).castSucc.castSucc = qS (n + 1) 0 := rfl
      have hqS1 : q0 (n + 1) (1 : Fin 2).castSucc.castSucc = qS (n + 1) 1 := rfl
      have he1 : q0 (n + 1) (Fin.last 2).castSucc = e (n + 1) := rfl
      have he0 : q0 n (Fin.last 2).castSucc = e n := rfl
      rw [hqS0, he0, hc0, hu0, ha00, ha01, haT00, haT01, hD0 _ rfl] at hRow0
      rw [hqS1, he0, hc1, hu1, ha10, ha11, haT10, haT11, hD1 _ rfl] at hRow1
      rw [he1, he0, hLast, hv1, hb0, hb1, hbT0, hbT1, hD2 _ rfl] at hRow2
      simp only [smul_eq_mul] at hRow0 hRow1 hRow2
      refine ⟨?_, ?_, ?_⟩
      · linarith only [hRow0]
      · linarith only [hRow1]
      · linarith only [hRow2]
    have hInit : e 0 = 0 ∧ qS 0 0 = 0 := by
      simp [e, qS, q0, qErr, hh, z, globalError_apply]
    have hMax : (1 / 3 : ℝ) * h ^ 2 ≤ max (e (N h)) (e (N h - 1)) :=
      order3_recurrence_lower_bound hh hN_ge4 hNh_ge e qS hInit hRec
    have hev := hδ h hh hh_δ
    have hsup_nn : 0 ≤ Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr (by have := hN h; omega))
        (fun n ↦ ‖qErr h n ⟨0, h0r⟩ (Fin.last 2).castSucc‖) :=
      (norm_nonneg _).trans (Finset.le_sup'
        (fun n ↦ ‖qErr h n ⟨0, h0r⟩ (Fin.last 2).castSucc‖)
        (Finset.left_mem_Icc.mpr (by have := hN h; omega)))
    rw [Real.norm_eq_abs, abs_of_nonneg hsup_nn, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hh.le 3)] at hev
    have hMemN : N h ∈ Finset.Icc 1 (N h) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hMemN1 : N h - 1 ∈ Finset.Icc 1 (N h) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hLeN : e (N h) ≤ Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr (by have := hN h; omega))
        (fun n ↦ ‖qErr h n ⟨0, h0r⟩ (Fin.last 2).castSucc‖) := by
      have heq : e (N h) ≤ ‖qErr h (N h) ⟨0, h0r⟩ (Fin.last 2).castSucc‖ := by
        simp only [e, q0, le_rfl, ↓reduceDIte, Real.norm_eq_abs]
        exact le_abs_self _
      exact heq.trans (Finset.le_sup'
        (fun n ↦ ‖qErr h n ⟨0, h0r⟩ (Fin.last 2).castSucc‖) hMemN)
    have hLeN1 : e (N h - 1) ≤ Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr (by have := hN h; omega))
        (fun n ↦ ‖qErr h n ⟨0, h0r⟩ (Fin.last 2).castSucc‖) := by
      have heq : e (N h - 1) ≤ ‖qErr h (N h - 1) ⟨0, h0r⟩ (Fin.last 2).castSucc‖ := by
        simp only [e, q0, show N h - 1 ≤ N h by omega, ↓reduceDIte, Real.norm_eq_abs]
        exact le_abs_self _
      exact heq.trans (Finset.le_sup'
        (fun n ↦ ‖qErr h n ⟨0, h0r⟩ (Fin.last 2).castSucc‖) hMemN1)
    have hUpper : max (e (N h)) (e (N h - 1)) ≤ C * h ^ 3 := (max_le hLeN hLeN1).trans hev
    have hC_le : C * h ^ 3 ≤ |C| * h ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hh.le 3)
    have hAbsUpper : (1 / 3 : ℝ) * h ^ 2 ≤ |C| * h ^ 3 := by
      linarith only [hMax, hUpper, hC_le]
    have h1_le : 1 / 3 ≤ |C| * h := by
      have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
      have hmul : h ^ 2 * (1 / 3 : ℝ) ≤ h ^ 2 * (|C| * h) := by nlinarith only [hAbsUpper]
      exact le_of_mul_le_mul_left hmul hh2
    have hCh_lt : |C| * h < 1 / 3 := by
      have hprod : (3 * |C| + 1) * h ≤ 1 :=
        (le_div_iff₀' (by positivity : 0 < 3 * |C| + 1)).mp hh_C
      nlinarith only [hprod, hh]
    linarith only [h1_le, hCh_lt]
  refine ⟨f, y, φInit, N, hN, hy, z, qErr,
    linearRFDE_lipschitz (by norm_num) g,
    (linearRFDE_diff (by norm_num) g).1, (linearRFDE_diff (by norm_num) g).2,
    hSol, hySmooth4, ?_, ?_, hSteps, hqErr, ?_, hNotDisc,
    not_hasUniformConvergence_of_not_hasDiscreteConvergence (by norm_num) qErr N
      (fun h ↦ by have := hN h; omega) 3 hNotDisc⟩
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

end Theorem36Counterexample

end Papers.arxiv_1704_04619
