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

public import Papers.arxiv_1704_04619.ConfluentOrderFour

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Order Four Convergence Conditions (Theorem 3.7, Corollary 3.10)

Formalization of repaired Theorem 3.7 and Corollary 3.10 of Anton Tuzov, *Two-step General Linear
Methods for Retarded Functional Differential Equations* (`arXiv:1704.04619v1`), proved under
standard Lean axioms.

## Main declarations

- `TSRKMethod.uniformOrderFour_of_hasOrderFourCond`: repaired Theorem 3.7 establishing uniform
  convergence of order $4$ under zero-stability, exact order-$4$ starting values
  $\vvvert q^{[0]} \vvvert = O(h^4)$, and `HasOrderFourCond` (combining `HasOrderThreeCond`,
  $\Gamma_4 = 0$, first-order confluent conditions for $\Gamma_{i,3}$ with both $b_i$ and
  $\widetilde{b}_i$, and all four second-order confluent double-sum conditions for
  $(b_i, \widetilde{b}_i) \times (a_{ij}, \widetilde{a}_{ij})$ with $\Gamma_{j,2}$).
- `TSRKMethod.hasOrderFourCond_of_stageOrderThree`,
  `TSRKMethod.uniformOrderFour_of_stageOrderThree`: Corollary 3.10 (uniform stage order $3$ and
  $\Gamma_4 = 0$ on $[0, 1]$ imply uniform convergence of order $4$).
-/

@[expose] public section

namespace Papers.arxiv_1704_04619

open Polynomial Asymptotics Filter

section Theorem37

variable {s : ℕ}

private lemma continuous_sum_finset4 {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {ι : Type*} (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma doubleCutoffHist_smul_vec {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (hc : 0 ≤ c) (h : ℝ) (hh : 0 < h) (A : Fin s → Polynomial ℝ)
    (hA0 : ∀ l, (A l).eval 0 = 0) (α : ℝ) (v : Fin s → E) :
    TSRKMethod.doubleCutoffHist (r := r) c hc h hh A hA0 (fun l ↦ α • v l) =
      α • TSRKMethod.doubleCutoffHist (r := r) c hc h hh A hA0 v := by
  ext θ
  simp only [TSRKMethod.doubleCutoffHist_apply, ContinuousMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_comm]

private lemma orderFourXi_apply_castSucc_of_le (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) {h : ℝ} (hh : 0 < h) (n : ℕ)
    (i : Fin (s + 1)) (ω : Set.Icc (-r) 0) (hω : ω.1 ≤ -M.cExt i * h) :
    orderFourXi M hM f y a b t0 hab hyCont h (n + 1) ω i.castSucc = 0 := by
  revert hω
  refine Fin.lastCases ?_ ?_ i
  · intro _; exact orderFourXi_out M hM f y a b t0 hab hyCont h (n + 1) ω
  · intro j hω
    have hComp := orderFourXi_stageComponent_castSucc (r := r) M hM f y a b t0 hab hyCont hh n j
    have hPt := congrArg (fun φ : HistorySpace r E ↦ φ ω) hComp
    have hXi2 : orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) j ω =
        (-h ^ 2) • (TSRKMethod.stageCutoffPoly (r := r) (M.c j) h (M.gammaStagePoly j.castSucc 2)
          (hM.1 j) hh (M.gammaStagePoly_eval_zero hM j.castSucc (by omega)) ω •
          iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (n : ℝ) * h)) := rfl
    rw [← stageComponent_apply, hPt]
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, hXi2, TSRKMethod.cutoffVec_apply,
      TSRKMethod.doubleCutoffHist_apply]
    rw [TSRKMethod.cExt_castSucc] at hω
    have hg2 : TSRKMethod.stageCutoffPoly (r := r) (M.c j) h (M.gammaStagePoly j.castSucc 2)
        (hM.1 j) hh (M.gammaStagePoly_eval_zero hM j.castSucc (by omega)) ω = 0 :=
      TSRKMethod.stageCutoffPoly_of_le _ h _ _ hh _ hω
    have hg3 : TSRKMethod.stageCutoffPoly (r := r) (M.c j) h (M.gammaStagePoly j.castSucc 3)
        (hM.1 j) hh (M.gammaStagePoly_eval_zero hM j.castSucc (by omega)) ω = 0 :=
      TSRKMethod.stageCutoffPoly_of_le _ h _ _ hh _ hω
    have haT : ∀ l : Fin s, TSRKMethod.stageCutoffPoly (r := r) (M.c j) h (M.aTilde j l)
        (hM.1 j) hh (hM.2.2.1 j l) ω = 0 := fun l ↦
      TSRKMethod.stageCutoffPoly_of_le _ h _ _ hh _ hω
    have ha : ∀ l : Fin s, TSRKMethod.stageCutoffPoly (r := r) (M.c j) h (M.a j l)
        (hM.1 j) hh (hM.2.1 j l) ω = 0 := fun l ↦
      TSRKMethod.stageCutoffPoly_of_le _ h _ _ hh _ hω
    simp [hg2, hg3, haT, ha]

private lemma orderFour_hy_mono {E : Type*} [TopologicalSpace E] {y : ℝ → E}
    {a b t0 r maxNode h N : ℝ}
    (hyCont : ContinuousOn y (Set.Icc a b)) (hh : 0 ≤ h)
    (ht0rh : a ≤ t0 - r - h) (hbHi : t0 + (N + maxNode) * h ≤ b)
    {k : ℕ} (hk : (k : ℝ) ≤ N) :
    ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + maxNode) * h)) :=
  hyCont.mono fun _ hx ↦ ⟨ht0rh.trans hx.1, hx.2.trans (by nlinarith)⟩

private lemma orderFour_memStep (M : TSRKMethod s) {a b t0 h : ℝ} {Nh : ℕ}
    (hh : 0 ≤ h) (haLo : a ≤ t0 - h) (hbHi : t0 + ((Nh : ℝ) + M.maxAbsNode) * h ≤ b)
    (m : ℕ) (hm : m < Nh) :
    (m = 0 ∨ a ≤ t0 + ((m - 1 : ℕ) : ℝ) * h) ∧ t0 + (m : ℝ) * h ∈ Set.Icc a b := by
  refine ⟨?_, ?_, ?_⟩
  · rcases m with _ | m'
    · exact Or.inl rfl
    · right; simp only [Nat.add_sub_cancel]; nlinarith [mul_nonneg (Nat.cast_nonneg m') hh]
  · nlinarith [mul_nonneg (Nat.cast_nonneg m) hh]
  · have hmN : (m : ℝ) ≤ (Nh : ℝ) := Nat.cast_le.mpr hm.le
    nlinarith [M.one_le_maxAbsNode]

private noncomputable def orderFourRem (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) (N : ℝ → ℕ)
    (h : ℝ) (k : ℕ) : StageHistorySpace s r E :=
  let ξ := orderFourXi (r := r) M hM f y a b t0 hab hyCont
  if hh : 0 < h then
    match k with
    | 0 => 0
    | n + 1 =>
      if hOk : n < N h ∧ a ≤ t0 - r - h ∧ t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b then
        let hyPrev : ContinuousOn y
            (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h)) :=
          orderFour_hy_mono hyCont hh.le hOk.2.1 hOk.2.2 (Nat.cast_le.mpr hOk.1.le)
        let hyCurr : ContinuousOn y
            (Set.Icc (t0 - r - h) (t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h)) :=
          orderFour_hy_mono hyCont hh.le hOk.2.1 hOk.2.2 (by exact_mod_cast hOk.1)
        let ZPrev := exactStageSeq M hM y t0 h hh.le n hyPrev
        let ZCurr := exactStageSeq M hM y t0 h hh.le (n + 1) hyCurr
        let dCurr := localDefect M hM f y t0 h hh.le n hyPrev hyCurr
        let corrPrev := M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent ZPrev) -
          M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (ZPrev - ξ h n))
        let corrCurr := M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent ZCurr) -
          M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (ZCurr - ξ h (n + 1)))
        { toFun := fun ω ↦
            Fin.lastCases 0
              (fun i ↦
                if -M.cExt i * h ≤ ω.1 then
                  h⁻¹ • (h • matVecMul (M.matATilde h ω.1) corrPrev +
                    h • matVecMul (M.matA h ω.1) corrCurr +
                    h • dCurr ω - ξ h (n + 1) ω) i.castSucc
                else 0)
          continuous_toFun := by
            rw [continuous_pi_iff]
            intro idx
            obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last idx
            · simp only [Fin.lastCases_castSucc]
              refine Continuous.if_le ?_ continuous_const continuous_const continuous_subtype_val
                fun ω hω ↦ ?_
              · refine continuous_const.smul (Continuous.sub ?_ ?_)
                · have hc1 : Continuous (fun ω : Set.Icc (-r) 0 ↦
                      (h • matVecMul (M.matATilde h ω.1) corrPrev) i.castSucc) := by
                    simp only [Pi.smul_apply, TSRKMethod.matVecMul_matATilde_castSucc]
                    refine continuous_const.smul (continuous_sum_finset4 _ fun j _ ↦ ?_)
                    exact ((M.continuous_aTildeShiftedExt hM hh.ne' i j).comp
                      continuous_subtype_val).smul continuous_const
                  have hc2 : Continuous (fun ω : Set.Icc (-r) 0 ↦
                      (h • matVecMul (M.matA h ω.1) corrCurr) i.castSucc) := by
                    simp only [Pi.smul_apply, TSRKMethod.matVecMul_matA_castSucc]
                    refine continuous_const.smul (continuous_sum_finset4 _ fun j _ ↦ ?_)
                    exact ((M.continuous_aShiftedExt hM hh.ne' i j).comp
                      continuous_subtype_val).smul continuous_const
                  have hc3 : Continuous (fun ω : Set.Icc (-r) 0 ↦
                      (h • dCurr ω) i.castSucc) := by
                    simp only [Pi.smul_apply]
                    exact continuous_const.smul
                      ((continuous_apply i.castSucc).comp dCurr.continuous)
                  exact (hc1.add hc2).add hc3
                · exact (continuous_apply i.castSucc).comp (ξ h (n + 1)).continuous
              · have harg : ω.1 / h + M.cExt i = 0 := by
                  rw [← hω, neg_mul, neg_div, mul_div_cancel_right₀ _ hh.ne', neg_add_cancel]
                have hAT0 : matVecMul (M.matATilde h ω.1) corrPrev i.castSucc = 0 := by
                  rw [TSRKMethod.matVecMul_matATilde_castSucc]
                  refine Finset.sum_eq_zero fun j _ ↦ ?_
                  rw [M.aTildeShiftedExt_of_ge h i j hω.le, harg, M.aTildeExt_eval_zero hM i j,
                    zero_smul]
                have hA0 : matVecMul (M.matA h ω.1) corrCurr i.castSucc = 0 := by
                  rw [TSRKMethod.matVecMul_matA_castSucc]
                  refine Finset.sum_eq_zero fun j _ ↦ ?_
                  rw [M.aShiftedExt_of_ge h i j hω.le, harg, M.aExt_eval_zero hM i j, zero_smul]
                have hd0 : dCurr ω i.castSucc = 0 := by
                  dsimp only [dCurr]
                  rw [localDefect_apply, localDefectFun_apply_castSucc_of_ge M f _ h hh.ne' _ _
                    ω i hω.le]
                  have hZPrev0 :
                      exactStageSeq M hM y t0 h hh.le n hyPrev
                        ⟨0, ⟨by linarith [ω.2.1, ω.2.2], le_rfl⟩⟩ (Fin.last s).castSucc =
                        y (t0 + (n : ℝ) * h) := by simp
                  have hZCurrVal :
                      exactStageSeq M hM y t0 h hh.le (n + 1) hyCurr ω
                        i.castSucc = y (t0 + (n : ℝ) * h) := by
                    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
                    · simp only [TSRKMethod.cExt_castSucc] at hω
                      simp only [exactStageSeq_apply_castSucc_castSucc, ← hω, Nat.cast_add,
                        Nat.cast_one]
                      congr 1; ring
                    · simp only [TSRKMethod.cExt_last] at hω
                      simp only [exactStageSeq_apply_last_castSucc, ← hω, Nat.cast_add,
                        Nat.cast_one]
                      congr 1; ring
                  have hAT0' : matVecMul (M.matATilde h ω.1)
                      (M.stageRHS f (t0 + (n : ℝ) * h) h
                        (stageComponent ZPrev)) i.castSucc = 0 := by
                    rw [TSRKMethod.matVecMul_matATilde_castSucc]
                    refine Finset.sum_eq_zero fun j _ ↦ ?_
                    rw [M.aTildeShiftedExt_of_ge h i j hω.le, harg, M.aTildeExt_eval_zero hM i j,
                      zero_smul]
                  have hA0' : matVecMul (M.matA h ω.1)
                      (M.stageRHS f (t0 + (n : ℝ) * h + h) h
                        (stageComponent ZCurr)) i.castSucc = 0 := by
                    rw [TSRKMethod.matVecMul_matA_castSucc]
                    refine Finset.sum_eq_zero fun j _ ↦ ?_
                    rw [M.aShiftedExt_of_ge h i j hω.le, harg, M.aExt_eval_zero hM i j, zero_smul]
                  simp only [Pi.add_apply, Pi.smul_apply, TSRKMethod.matVecMul_matM_castSucc,
                    M.uShiftedExt_of_ge h i hω.le, harg, M.uExt_eval_zero hM i,
                    exactStageSeq_apply_last, hZPrev0, hZCurrVal]
                  dsimp only [ZPrev, ZCurr] at hAT0' hA0'
                  rw [hAT0', hA0']
                  simp
                have hξ0 : ξ h (n + 1) ω i.castSucc = 0 :=
                  orderFourXi_apply_castSucc_of_le M hM f y a b t0 hab hyCont hh n i ω hω.ge
                rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
                  Pi.smul_apply, hAT0, hA0, hd0, hξ0, smul_zero, add_zero, add_zero, sub_zero,
                  smul_zero]
            · simp only [Fin.lastCases_last]
              exact continuous_const }
      else 0
  else 0

private lemma orderFourRem_apply_ge (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) (N : ℝ → ℕ)
    {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : n < N h)
    (hBox : a ≤ t0 - r - h ∧ t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b)
    (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h)))
    (hyCurr : ContinuousOn y
      (Set.Icc (t0 - r - h) (t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h)))
    (i : Fin (s + 1)) (ω : Set.Icc (-r) 0) (hω : -M.cExt i * h ≤ ω.1) :
    let ξ := orderFourXi (r := r) M hM f y a b t0 hab hyCont
    let ZPrev := exactStageSeq M hM y t0 h hh.le n hyPrev
    let ZCurr := exactStageSeq M hM y t0 h hh.le (n + 1) hyCurr
    let dCurr := localDefect M hM f y t0 h hh.le n hyPrev hyCurr
    let corrPrev := M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent ZPrev) -
      M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (ZPrev - ξ h n))
    let corrCurr := M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent ZCurr) -
      M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (ZCurr - ξ h (n + 1)))
    (h • matVecMul (M.matATilde h ω.1) corrPrev +
      h • matVecMul (M.matA h ω.1) corrCurr +
      h • dCurr ω - ξ h (n + 1) ω) i.castSucc =
    (h • orderFourRem M hM f y a b t0 hab hyCont N h (n + 1) ω) i.castSucc := by
  have hOk : n < N h ∧ a ≤ t0 - r - h ∧ t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b := ⟨hn, hBox⟩
  simp only [orderFourRem, hh, ↓reduceDIte, hOk, and_self, Fin.lastCases_castSucc, hω, ↓reduceIte,
    ContinuousMap.coe_mk, Pi.smul_apply]
  rw [smul_inv_smul₀ hh.ne']

private lemma orderFourRem_apply_last (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) (N : ℝ → ℕ)
    {h : ℝ} (hh : 0 < h) (n : ℕ) (ω : Set.Icc (-r) 0) :
    orderFourRem M hM f y a b t0 hab hyCont N h (n + 1) ω (Fin.last (s + 1)) = 0 := by
  by_cases hOk : n < N h ∧ a ≤ t0 - r - h ∧ t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b <;>
    simp [orderFourRem, hh, hOk]

private lemma orderFourXi_eval_ge (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) {h : ℝ} (hh : 0 < h) (n : ℕ) (j : Fin s)
    {ω : Set.Icc (-r) 0} (hω : -M.c j * h ≤ ω.1) :
    orderFourXi M hM f y a b t0 hab hyCont h (n + 1) ω j.castSucc.castSucc =
      -(((M.gammaStagePoly j.castSucc 2).eval (ω.1 / h + M.c j) * h ^ 2) •
          iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (n : ℝ) * h)) -
        (((M.gammaStagePoly j.castSucc 3).eval (ω.1 / h + M.c j) * h ^ 3) •
          iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (n : ℝ) * h)) +
      h • TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.aTilde j)
        (hM.2.2.1 j) (fun l ↦ exactFDeriv f y a b hab hyCont t0 h n (M.c l)
          (orderFourXi2 (r := r) M hM y a b t0 hh n l)) ω +
      h • TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.a j) (hM.2.1 j)
        (fun l ↦ exactFDeriv f y a b hab hyCont t0 h (n + 1) (M.c l)
          (orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) l)) ω := by
  have hComp := orderFourXi_stageComponent_castSucc (r := r) M hM f y a b t0 hab hyCont hh n j
  have hPt := congrArg (fun φ : HistorySpace r E ↦ φ ω) hComp
  have hXi2 : orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) j ω =
      (-h ^ 2) • (TSRKMethod.stageCutoffPoly (r := r) (M.c j) h
        (M.gammaStagePoly j.castSucc 2) (hM.1 j) hh
        (M.gammaStagePoly_eval_zero hM j.castSucc (by omega)) ω •
        iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (n : ℝ) * h)) := rfl
  have hs2 : (-h ^ 2 * (M.gammaStagePoly j.castSucc 2).eval (ω.1 / h + M.c j)) •
      iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (n : ℝ) * h) =
      -(((M.gammaStagePoly j.castSucc 2).eval (ω.1 / h + M.c j) * h ^ 2) •
        iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (n : ℝ) * h)) := by
    rw [← neg_smul]
    exact congrArg (· • iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (n : ℝ) * h)) (by ring)
  have hs3 : (-h ^ 3 * (M.gammaStagePoly j.castSucc 3).eval (ω.1 / h + M.c j)) •
      iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (n : ℝ) * h) =
      -(((M.gammaStagePoly j.castSucc 3).eval (ω.1 / h + M.c j) * h ^ 3) •
        iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (n : ℝ) * h)) := by
    rw [← neg_smul]
    exact congrArg (· • iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (n : ℝ) * h)) (by ring)
  rw [← stageComponent_apply, hPt]
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, hXi2, TSRKMethod.cutoffVec_apply]
  rw [TSRKMethod.stageCutoffPoly_of_ge _ h _ _ hh _ hω,
    TSRKMethod.stageCutoffPoly_of_ge _ h _ _ hh _ hω, smul_smul, smul_smul, hs2, hs3,
    ← sub_eq_add_neg]

private lemma orderFour_vDiff_norm_le (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L L2 : ℝ} (hf : IsRFDELipschitz f L)
    (hL2 : 0 ≤ L2) (hfDiff : ∀ (t : ℝ) (φ : HistorySpace r E), DifferentiableAt ℝ (f t) φ)
    (hfLip2 : ∀ (t : ℝ) (φ ψ : HistorySpace r E),
      ‖fderiv ℝ (f t) φ - fderiv ℝ (f t) ψ‖ ≤ L2 * ‖φ - ψ‖)
    {y : ℝ → E} {a b t0 : ℝ} (hab : a ≤ b) (hyCont : ContinuousOn y (Set.Icc a b))
    {N : ℝ → ℕ} {Bg2 Bg3 Ba BaT K2 K3 : ℝ}
    (hBg2_0 : 0 ≤ Bg2) (hBg3_0 : 0 ≤ Bg3) (hBa_0 : 0 ≤ Ba) (hBaT_0 : 0 ≤ BaT)
    (hK2_0 : 0 ≤ K2) (hK3_0 : 0 ≤ K3)
    (hBg2 : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c l),
      |(M.gammaStagePoly l.castSucc 2).eval α| ≤ Bg2)
    (hBg3 : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c l),
      |(M.gammaStagePoly l.castSucc 3).eval α| ≤ Bg3)
    (hBa : ∀ i l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c i), |(M.a i l).eval α| ≤ Ba)
    (hBaT : ∀ i l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c i), |(M.aTilde i l).eval α| ≤ BaT)
    (hK2 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 2 y (Set.Icc a b) z‖ ≤ K2)
    (hK3 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 3 y (Set.Icc a b) z‖ ≤ K3)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (ht0rh : a ≤ t0 - r - h) (hbHi : t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b)
    (hMemStep : ∀ m : ℕ, m < N h →
      (m = 0 ∨ a ≤ t0 + ((m - 1 : ℕ) : ℝ) * h) ∧ t0 + (m : ℝ) * h ∈ Set.Icc a b)
    (k : ℕ) (hk : k ≤ N h)
    (hyk : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h))) :
    ‖(Fin.lastCases 0 (Fin.lastCases 0 fun l : Fin s ↦
        (M.stageRHS f (t0 + (k : ℝ) * h) h
            (stageComponent (exactStageSeq M hM y t0 h hh.le k hyk)) -
          M.stageRHS f (t0 + (k : ℝ) * h) h
            (stageComponent (exactStageSeq M hM y t0 h hh.le k hyk -
              orderFourXi (r := r) M hM f y a b t0 hab hyCont h k))) l.castSucc.castSucc -
        exactFDeriv f y a b hab hyCont t0 h k (M.c l)
          (orderFourXi2 (r := r) M hM y a b t0 hh k l)) : Fin (s + 2) → E)‖ ≤
      (L2 * (Bg2 * K2 + (Bg3 * K3 + (BaT + Ba) * (s : ℝ) * L * (Bg2 * K2))) ^ 2 +
        L * (Bg3 * K3 + (BaT + Ba) * (s : ℝ) * L * (Bg2 * K2))) * h ^ 3 := by
  let ξ := orderFourXi (r := r) M hM f y a b t0 hab hyCont
  let Z := exactStageSeq M hM y t0 h hh.le k hyk
  let corr := M.stageRHS f (t0 + (k : ℝ) * h) h (stageComponent Z) -
    M.stageRHS f (t0 + (k : ℝ) * h) h (stageComponent (Z - ξ h k))
  let B3 : ℝ := Bg3 * K3 + (BaT + Ba) * (s : ℝ) * L * (Bg2 * K2)
  let B23 : ℝ := Bg2 * K2 + B3
  have hB3_0 : 0 ≤ B3 :=
    add_nonneg (mul_nonneg hBg3_0 hK3_0)
      (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hBaT_0 hBa_0) (Nat.cast_nonneg s)) hf.1)
        (mul_nonneg hBg2_0 hK2_0))
  have hB23_0 : 0 ≤ B23 := add_nonneg (mul_nonneg hBg2_0 hK2_0) hB3_0
  have hBndNn : 0 ≤ (L2 * B23 ^ 2 + L * B3) * h ^ 3 :=
    mul_nonneg (add_nonneg (mul_nonneg hL2 (sq_nonneg _)) (mul_nonneg hf.1 hB3_0))
      (pow_nonneg hh.le 3)
  refine (pi_norm_le_iff_of_nonneg hBndNn).mpr fun rIdx ↦ ?_
  refine Fin.lastCases (by simp [hBndNn])
    (Fin.lastCases (by simp [hBndNn]) fun l ↦ ?_) rIdx
  simp only [Fin.lastCases_castSucc]
  cases k with
  | zero =>
    have hxi0 : orderFourXi2 (r := r) M hM y a b t0 hh 0 l = 0 := rfl
    rw [orderFourXi_zero M hM f y a b t0 hab hyCont h, sub_zero, sub_self, Pi.zero_apply,
      hxi0, map_zero, sub_zero, norm_zero]
    exact hBndNn
  | succ m =>
    have hmN : m < N h := hk
    obtain ⟨hmLo, hnLo⟩ := hMemStep m hmN
    have hClamp : clampedHist (r := r) y a b hab hyCont
        (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c l - 1) * h) =
        stageComponent Z l.castSucc.castSucc :=
      clampedHist_eq_exactStageSeq M hM y a b t0 h hab hyCont hh.le (m + 1) (N h) hk
        ht0rh hbHi hyk l
    have hD_eq : exactFDeriv f y a b hab hyCont t0 h (m + 1) (M.c l) =
        fderiv ℝ (f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c l - 1) * h))
          (stageComponent Z l.castSucc.castSucc) := by
      change fderiv ℝ (f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c l - 1) * h))
          (clampedHist (r := r) y a b hab hyCont
            (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c l - 1) * h)) = _
      rw [hClamp]
    have hDecomp :
        (corr l.castSucc.castSucc -
          exactFDeriv f y a b hab hyCont t0 h (m + 1) (M.c l)
            (orderFourXi2 (r := r) M hM y a b t0 hh (m + 1) l)) =
        (f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c l - 1) * h)
            (stageComponent Z l.castSucc.castSucc) -
          f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c l - 1) * h)
            (stageComponent Z l.castSucc.castSucc -
              stageComponent (ξ h (m + 1)) l.castSucc.castSucc) -
          fderiv ℝ (f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c l - 1) * h))
            (stageComponent Z l.castSucc.castSucc)
            (stageComponent (ξ h (m + 1)) l.castSucc.castSucc)) +
        exactFDeriv f y a b hab hyCont t0 h (m + 1) (M.c l)
          (stageComponent (ξ h (m + 1)) l.castSucc.castSucc -
            orderFourXi2 (r := r) M hM y a b t0 hh (m + 1) l) := by
      have hSubEq : stageComponent (Z - ξ h (m + 1)) l.castSucc.castSucc =
          stageComponent Z l.castSucc.castSucc -
            stageComponent (ξ h (m + 1)) l.castSucc.castSucc := by
        ext θ; simp
      dsimp only [corr]
      rw [Pi.sub_apply, TSRKMethod.stageRHS_castSucc_castSucc,
        TSRKMethod.stageRHS_castSucc_castSucc, hSubEq, hD_eq, map_sub]
      abel
    change ‖corr l.castSucc.castSucc -
        exactFDeriv f y a b hab hyCont t0 h (m + 1) (M.c l)
          (orderFourXi2 (r := r) M hM y a b t0 hh (m + 1) l)‖ ≤ _
    rw [hDecomp]
    have hEst := norm_fderiv_le_and_quad_rem hf hL2 hfDiff hfLip2
      (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c l - 1) * h)
      (stageComponent Z l.castSucc.castSucc)
      (stageComponent (ξ h (m + 1)) l.castSucc.castSucc)
    have hξTot := norm_orderFourXi_total_le (r := r) M hM hf hfDiff y a b t0 hab hyCont
      hh hh1 (m + 1) hBg2_0 hBg3_0 hBa_0 hBaT_0 hK2_0 hK3_0 hBg2 hBg3 hBa hBaT
      (Or.inr ⟨m, rfl, hmLo, hnLo⟩) hK2 hK3
    have hξComp : ‖stageComponent (ξ h (m + 1)) l.castSucc.castSucc‖ ≤ B23 * h ^ 2 := by
      refine norm_historySpace_le _ (mul_nonneg hB23_0 (pow_nonneg hh.le 2)) fun θ ↦ ?_
      rw [stageComponent_apply]
      exact (norm_apply_le_stageHistorySpace (ξ h (m + 1)) θ l.castSucc.castSucc).trans hξTot
    have hQuad : ‖f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c l - 1) * h)
          (stageComponent Z l.castSucc.castSucc) -
        f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c l - 1) * h)
          (stageComponent Z l.castSucc.castSucc -
            stageComponent (ξ h (m + 1)) l.castSucc.castSucc) -
        fderiv ℝ (f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c l - 1) * h))
          (stageComponent Z l.castSucc.castSucc)
          (stageComponent (ξ h (m + 1)) l.castSucc.castSucc)‖ ≤
        L2 * B23 ^ 2 * h ^ 3 := by
      have hSq : ‖stageComponent (ξ h (m + 1)) l.castSucc.castSucc‖ ^ 2 ≤
          (B23 * h ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξComp 2
      have h43 : h ^ 4 ≤ h ^ 3 := by nlinarith [pow_nonneg hh.le 3]
      calc
        _ ≤ L2 * ‖stageComponent (ξ h (m + 1)) l.castSucc.castSucc‖ ^ 2 := hEst.2
        _ ≤ L2 * (B23 * h ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hSq hL2
        _ = (L2 * B23 ^ 2) * h ^ 4 := by ring
        _ ≤ (L2 * B23 ^ 2) * h ^ 3 :=
          mul_le_mul_of_nonneg_left h43 (mul_nonneg hL2 (sq_nonneg _))
        _ = L2 * B23 ^ 2 * h ^ 3 := by ring
    have hLin : ‖exactFDeriv f y a b hab hyCont t0 h (m + 1) (M.c l)
          (stageComponent (ξ h (m + 1)) l.castSucc.castSucc -
            orderFourXi2 (r := r) M hM y a b t0 hh (m + 1) l)‖ ≤ L * B3 * h ^ 3 := by
      rw [hD_eq]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have hDiff3 := norm_orderFourXi_sub_xi2_le (r := r) M hM hf hfDiff y a b t0 hab hyCont
        hh m l hBg2_0 hBg3_0 hBa_0 hBaT_0 hK2_0 hK3_0 hBg2 (hBg3 l) (hBa l) (hBaT l) hmLo hnLo
        hK2 hK3
      exact (mul_le_mul hEst.1 hDiff3 (norm_nonneg _) hf.1).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add hQuad hLin).trans_eq (by ring))

private lemma orderFour_sum_weight_exactFDeriv_xi2_zero (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) {h : ℝ} (hh : 0 < h) (k : ℕ) (w : Fin s → ℝ)
    (hw : ∀ p : Fin s, ∀ β ∈ Set.Icc (0 : ℝ) (M.c p),
      (∑ l : Fin s, if M.c l = M.c p then
        w l * (M.gammaStagePoly l.castSucc 2).eval β else 0) = 0) :
    ∑ l : Fin s, w l •
      exactFDeriv f y a b hab hyCont t0 h k (M.c l)
        (orderFourXi2 (r := r) M hM y a b t0 hh k l) = 0 := by
  cases k with
  | zero =>
    have h0 : ∀ l : Fin s, orderFourXi2 (r := r) M hM y a b t0 hh 0 l = 0 := fun _ ↦ rfl
    simp only [h0, map_zero, smul_zero, Finset.sum_const_zero]
  | succ m =>
    have hVec : ∀ l : Fin s,
        orderFourXi2 (r := r) M hM y a b t0 hh (m + 1) l =
          (-h ^ 2) • TSRKMethod.cutoffVec (M.c l) h (M.gammaStagePoly l.castSucc 2)
            (hM.1 l) hh (M.gammaStagePoly_eval_zero hM l.castSucc (by omega))
            (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h)) := fun _ ↦ rfl
    have hSumEq :
        ∑ l : Fin s, w l • exactFDeriv f y a b hab hyCont t0 h (m + 1) (M.c l)
            (orderFourXi2 (r := r) M hM y a b t0 hh (m + 1) l) =
        (-h ^ 2) •
          ∑ l : Fin s, w l • exactFDeriv f y a b hab hyCont t0 h (m + 1) (M.c l)
            (TSRKMethod.cutoffVec (M.c l) h (M.gammaStagePoly l.castSucc 2) (hM.1 l) hh
              (M.gammaStagePoly_eval_zero hM l.castSucc (by omega))
              (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h))) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hVec l, map_smul, smul_comm]
    rw [hSumEq]
    have h0 := M.sum_weight_smul_op_cutoffVec_eq_zero hM
      (fun cVal ↦ exactFDeriv f y a b hab hyCont t0 h (m + 1) cVal) h hh
      (fun l ↦ M.gammaStagePoly l.castSucc 2)
      (fun l ↦ M.gammaStagePoly_eval_zero hM l.castSucc (by omega))
      (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h)) w hw
    rw [h0, smul_zero]

private lemma orderFourRem_unif_consistency (M : TSRKMethod s) (hM : M.IsBasicValid)
    (hOrd4 : M.HasOrderFourCond)
    {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L L2 : ℝ} (hf : IsRFDELipschitz f L)
    (hL2 : 0 ≤ L2) (hfDiff : ∀ (t : ℝ) (φ : HistorySpace r E), DifferentiableAt ℝ (f t) φ)
    (hfLip2 : ∀ (t : ℝ) (φ ψ : HistorySpace r E),
      ‖fderiv ℝ (f t) φ - fderiv ℝ (f t) ψ‖ ≤ L2 * ‖φ - ψ‖)
    {a b t0 : ℝ} {φInit : HistorySpace r E} {y : ℝ → E}
    (hSol : IsRFDESolution f a b φInit y) (hab : a < b)
    (hy4 : ContDiffOn ℝ 4 y (Set.Icc a b)) (hyCont : ContinuousOn y (Set.Icc a b))
    {K4 : ℝ} (hK4 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 4 y (Set.Icc a b) z‖ ≤ K4)
    {Bg2 Bg3 Ba BaT K2 K3 : ℝ}
    (hBg2_0 : 0 ≤ Bg2) (hBg3_0 : 0 ≤ Bg3) (hBa_0 : 0 ≤ Ba) (hBaT_0 : 0 ≤ BaT)
    (hK2_0 : 0 ≤ K2) (hK3_0 : 0 ≤ K3)
    (hBg2 : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c l),
      |(M.gammaStagePoly l.castSucc 2).eval α| ≤ Bg2)
    (hBg3 : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c l),
      |(M.gammaStagePoly l.castSucc 3).eval α| ≤ Bg3)
    (hBa : ∀ i l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c i), |(M.a i l).eval α| ≤ Ba)
    (hBaT : ∀ i l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c i), |(M.aTilde i l).eval α| ≤ BaT)
    (hK2 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 2 y (Set.Icc a b) z‖ ≤ K2)
    (hK3 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 3 y (Set.Icc a b) z‖ ≤ K3)
    {N : ℝ → ℕ} (hN : ∀ h, 2 ≤ N h)
    (hMesh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      a ≤ t0 - h ∧ t0 - r - h ∈ Set.Icc a b ∧ M.maxAbsNode * h ≤ r ∧
        t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b) :
    HasUniformStageConsistency
      (orderFourRem M hM f y a b t0 hab.le hyCont N)
      N (fun h ↦ by have := hN h; omega) (4 - 1) := by
  obtain ⟨⟨hOrd1, hG2, hG3, hbConf2, hbTConf2⟩, _⟩ := hOrd4
  obtain ⟨C4, hC4_0, hTay4⟩ := localDefect_taylor_expansion M hM hSol hab
    (t0 := t0) (by omega : 1 ≤ 4) hy4 hK4
  obtain ⟨CAT, hCAT0, hCAT⟩ := M.exists_norm_matATilde_le
  obtain ⟨CA, hCA0, hCA⟩ := M.exists_norm_matA_le
  let B3 : ℝ := Bg3 * K3 + (BaT + Ba) * (s : ℝ) * L * (Bg2 * K2)
  have hB3_0 : 0 ≤ B3 :=
    add_nonneg (mul_nonneg hBg3_0 hK3_0)
      (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hBaT_0 hBa_0) (Nat.cast_nonneg s)) hf.1)
        (mul_nonneg hBg2_0 hK2_0))
  let B23 : ℝ := Bg2 * K2 + B3
  let Cu : ℝ := (CAT + CA) * (L2 * B23 ^ 2 + L * B3) + C4
  have hCuNn' : 0 ≤ Cu :=
    add_nonneg (mul_nonneg (add_nonneg hCAT0 hCA0)
      (add_nonneg (mul_nonneg hL2 (sq_nonneg _)) (mul_nonneg hf.1 hB3_0))) hC4_0
  rw [hasUniformStageConsistency_def, Asymptotics.isBigO_iff]
  refine ⟨Cu, ?_⟩
  have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
  have hEv1 : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), h ≤ 1 :=
    (continuous_id.continuousAt.eventually
      (Iic_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  refine (hSelf.and (hEv1.and hMesh)).mono fun h ⟨hh, hh1, haLo, ht0rh, hMaxR, hbHi⟩ ↦ ?_
  have hStepBound : ∀ i : Fin (s + 1), M.cExt i * h ≤ r := fun i ↦ by
    have hci : M.cExt i ≤ M.maxAbsNode := (abs_le.mp (M.abs_cExt_le_maxAbsNode i)).2
    nlinarith
  have hy_h : ∀ (k : ℕ), k ≤ N h →
      ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)) :=
    fun k hk ↦ orderFour_hy_mono hyCont hh.le ht0rh.1 hbHi (Nat.cast_le.mpr hk)
  have hMemStep : ∀ m : ℕ, m < N h →
      (m = 0 ∨ a ≤ t0 + ((m - 1 : ℕ) : ℝ) * h) ∧ t0 + (m : ℝ) * h ∈ Set.Icc a b :=
    orderFour_memStep M hh.le haLo hbHi
  have hSupNn : 0 ≤ Finset.sup' (Finset.Icc 1 (N h))
      (Finset.nonempty_Icc.mpr (by have := hN h; omega))
      (fun n ↦ ‖orderFourRem M hM f y a b t0 hab.le hyCont N h n‖) :=
    (norm_nonneg _).trans
      (Finset.le_sup' (fun n ↦ ‖orderFourRem M hM f y a b t0 hab.le hyCont N h n‖)
        (Finset.left_mem_Icc.mpr (by have := hN h; omega)))
  rw [Real.norm_eq_abs, abs_of_nonneg hSupNn, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hh.le (4 - 1))]
  rw [Finset.sup'_le_iff]
  intro k hk
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hn : n < N h := by omega
  have hOk : n < N h ∧ a ≤ t0 - r - h ∧ t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b :=
    ⟨hn, ht0rh.1, hbHi⟩
  have hCuNn : 0 ≤ Cu * h ^ (4 - 1) := mul_nonneg hCuNn' (pow_nonneg hh.le _)
  refine norm_stageHistorySpace_le _ hCuNn fun ω idx ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) idx
  · rw [orderFourRem_apply_last M hM f y a b t0 hab.le hyCont N hh n ω, norm_zero]
    exact hCuNn
  · by_cases hω : -M.cExt i * h ≤ ω.1
    · simp only [orderFourRem, hh, ↓reduceDIte, hOk, and_self, ContinuousMap.coe_mk,
        Fin.lastCases_castSucc, hω, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hh]
      let ξ := orderFourXi (r := r) M hM f y a b t0 hab.le hyCont
      let ZPrev := exactStageSeq M hM y t0 h hh.le n (hy_h n hn.le)
      let ZCurr := exactStageSeq M hM y t0 h hh.le (n + 1) (hy_h (n + 1) hn)
      let dCurr := localDefect M hM f y t0 h hh.le n (hy_h n hn.le) (hy_h (n + 1) hn)
      let corrPrev := M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent ZPrev) -
        M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (ZPrev - ξ h n))
      let corrCurr := M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent ZCurr) -
        M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (ZCurr - ξ h (n + 1)))
      set α : ℝ := ω.1 / h + M.cExt i
      have hα : α ∈ Set.Icc (0 : ℝ) (M.cExt i) := by
        refine ⟨?_, ?_⟩
        · have : -M.cExt i ≤ ω.1 / h := (le_div_iff₀ hh).mpr (by linarith)
          linarith
        · have : ω.1 / h ≤ 0 := (div_le_iff₀ hh).mpr (by linarith [ω.2.2])
          linarith
      have hωEq : (α - M.cExt i) * h = ω.1 := by dsimp only [α]; field_simp [hh.ne']; ring
      have hωMem : (α - M.cExt i) * h ∈ Set.Icc (-r) 0 := by rw [hωEq]; exact ω.2
      have hnLo' : a ≤ t0 + (n : ℝ) * h - h := by
        have : (0 : ℝ) ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.le
        linarith
      have hnHi' : t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h ≤ b := by
        have : ((n + 1 : ℕ) : ℝ) ≤ (N h : ℝ) := by exact_mod_cast hn
        nlinarith
      have hT := hTay4 h hh hStepBound n hnLo' hnHi' (hy_h n hn.le) (hy_h (n + 1) hn) i
        α hα hωMem
      have hSub : (⟨(α - M.cExt i) * h, hωMem⟩ : Set.Icc (-r) 0) = ω := Subtype.ext hωEq
      rw [hSub] at hT
      have h123 : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
      have hk1_zero : (M.gammaStagePoly i 1).eval α = 0 :=
        (M.hasUniformStageOrderCond_iff_ext 1).mp hOrd1 1 (by simp) i α hα
      have hSumSplit :
          ∑ m ∈ Finset.Icc 1 (4 - 1),
            ((M.gammaStagePoly i m).eval α * h ^ m) •
              iteratedDerivWithin m y (Set.Icc a b) (t0 + (n : ℝ) * h) =
          ((M.gammaStagePoly i 2).eval α * h ^ 2) •
            iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (n : ℝ) * h) +
          ((M.gammaStagePoly i 3).eval α * h ^ 3) •
            iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (n : ℝ) * h) := by
        rw [h123, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
          Finset.sum_pair (by omega : 2 ≠ 3)]
        simp [hk1_zero]
      rw [hSumSplit] at hT
      have hTotal :
          ‖(h • matVecMul (M.matATilde h ω.1) corrPrev +
              h • matVecMul (M.matA h ω.1) corrCurr +
              h • dCurr ω - ξ h (n + 1) ω) i.castSucc‖ ≤
            (CAT * ((L2 * B23 ^ 2 + L * B3) * h ^ 3) +
              CA * ((L2 * B23 ^ 2 + L * B3) * h ^ 3)) * h + C4 * h ^ 4 := by
        obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
        · have hωj : -M.c j * h ≤ ω.1 := by simpa only [TSRKMethod.cExt_castSucc] using hω
          have hATDiff :
              (matVecMul (M.matATilde h ω.1) corrPrev) j.castSucc.castSucc -
                TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.aTilde j)
                  (hM.2.2.1 j) (fun l ↦ exactFDeriv f y a b hab.le hyCont t0 h n (M.c l)
                    (orderFourXi2 (r := r) M hM y a b t0 hh n l)) ω =
              ∑ l : Fin s, TSRKMethod.stageCutoffPoly (r := r) (M.c j) h (M.aTilde j l)
                  (hM.1 j) hh (hM.2.2.1 j l) ω •
                (corrPrev l.castSucc.castSucc -
                  exactFDeriv f y a b hab.le hyCont t0 h n (M.c l)
                    (orderFourXi2 (r := r) M hM y a b t0 hh n l)) := by
            rw [TSRKMethod.matVecMul_matATilde_castSucc, TSRKMethod.doubleCutoffHist_apply,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [M.aTildeShiftedExt_of_ge h j.castSucc l hω,
              TSRKMethod.stageCutoffPoly_of_ge _ h _ _ hh _ hωj, TSRKMethod.aTildeExt_castSucc,
              TSRKMethod.cExt_castSucc, smul_sub]
          have hADiff :
              (matVecMul (M.matA h ω.1) corrCurr) j.castSucc.castSucc -
                TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.a j) (hM.2.1 j)
                  (fun l ↦ exactFDeriv f y a b hab.le hyCont t0 h (n + 1) (M.c l)
                    (orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) l)) ω =
              ∑ l : Fin s, TSRKMethod.stageCutoffPoly (r := r) (M.c j) h (M.a j l) (hM.1 j) hh
                  (hM.2.1 j l) ω •
                (corrCurr l.castSucc.castSucc -
                  exactFDeriv f y a b hab.le hyCont t0 h (n + 1) (M.c l)
                    (orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) l)) := by
            rw [TSRKMethod.matVecMul_matA_castSucc, TSRKMethod.doubleCutoffHist_apply,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [M.aShiftedExt_of_ge h j.castSucc l hω,
              TSRKMethod.stageCutoffPoly_of_ge _ h _ _ hh _ hωj, TSRKMethod.aExt_castSucc,
              TSRKMethod.cExt_castSucc, smul_sub]
          have hξEval :
              ξ h (n + 1) ω j.castSucc.castSucc =
                -(((M.gammaStagePoly j.castSucc 2).eval α * h ^ 2) •
                    iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (n : ℝ) * h)) -
                  (((M.gammaStagePoly j.castSucc 3).eval α * h ^ 3) •
                    iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (n : ℝ) * h)) +
                h • TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.aTilde j)
                  (hM.2.2.1 j) (fun l ↦ exactFDeriv f y a b hab.le hyCont t0 h n (M.c l)
                    (orderFourXi2 (r := r) M hM y a b t0 hh n l)) ω +
                h • TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.a j) (hM.2.1 j)
                  (fun l ↦ exactFDeriv f y a b hab.le hyCont t0 h (n + 1) (M.c l)
                    (orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) l)) ω := by
            have hE := orderFourXi_eval_ge M hM f y a b t0 hab.le hyCont hh n j hωj
            simpa only [ξ, α, TSRKMethod.cExt_castSucc] using hE
          have hRearr :
              (h • matVecMul (M.matATilde h ω.1) corrPrev +
                h • matVecMul (M.matA h ω.1) corrCurr +
                h • dCurr ω - ξ h (n + 1) ω) j.castSucc.castSucc =
              h • ((matVecMul (M.matATilde h ω.1) corrPrev) j.castSucc.castSucc -
                  TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.aTilde j)
                    (hM.2.2.1 j) (fun l ↦ exactFDeriv f y a b hab.le hyCont t0 h n (M.c l)
                      (orderFourXi2 (r := r) M hM y a b t0 hh n l)) ω) +
                h • ((matVecMul (M.matA h ω.1) corrCurr) j.castSucc.castSucc -
                  TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.a j) (hM.2.1 j)
                    (fun l ↦ exactFDeriv f y a b hab.le hyCont t0 h (n + 1) (M.c l)
                      (orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) l)) ω) +
                (h • dCurr ω j.castSucc.castSucc +
                  (((M.gammaStagePoly j.castSucc 2).eval α * h ^ 2) •
                    iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (n : ℝ) * h) +
                  ((M.gammaStagePoly j.castSucc 3).eval α * h ^ 3) •
                    iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (n : ℝ) * h))) := by
            have h1 : (h • matVecMul (M.matATilde h ω.1) corrPrev +
                h • matVecMul (M.matA h ω.1) corrCurr +
                h • dCurr ω - ξ h (n + 1) ω) j.castSucc.castSucc =
                h • (matVecMul (M.matATilde h ω.1) corrPrev) j.castSucc.castSucc +
                  h • (matVecMul (M.matA h ω.1) corrCurr) j.castSucc.castSucc +
                  h • dCurr ω j.castSucc.castSucc - ξ h (n + 1) ω j.castSucc.castSucc := rfl
            rw [h1, hξEval, smul_sub, smul_sub]
            abel
          have hATBnd :
              ‖h • ((matVecMul (M.matATilde h ω.1) corrPrev) j.castSucc.castSucc -
                  TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.aTilde j)
                    (hM.2.2.1 j) (fun l ↦ exactFDeriv f y a b hab.le hyCont t0 h n (M.c l)
                      (orderFourXi2 (r := r) M hM y a b t0 hh n l)) ω)‖ ≤
                CAT * ((L2 * B23 ^ 2 + L * B3) * h ^ 3) * h := by
            let vDiff : Fin (s + 2) → E := Fin.lastCases 0 (Fin.lastCases 0 fun l ↦
              corrPrev l.castSucc.castSucc - exactFDeriv f y a b hab.le hyCont t0 h n (M.c l)
                (orderFourXi2 (r := r) M hM y a b t0 hh n l))
            have hvNorm : ‖vDiff‖ ≤ (L2 * B23 ^ 2 + L * B3) * h ^ 3 :=
              orderFour_vDiff_norm_le M hM hf hL2 hfDiff hfLip2 hab.le hyCont
                hBg2_0 hBg3_0 hBa_0 hBaT_0 hK2_0 hK3_0 hBg2 hBg3 hBa hBaT hK2 hK3
                hh hh1 ht0rh.1 hbHi hMemStep n hn.le (hy_h n hn.le)
            have hMatEq :
                (matVecMul (M.matATilde h ω.1) corrPrev) j.castSucc.castSucc -
                  TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.aTilde j)
                    (hM.2.2.1 j) (fun l ↦ exactFDeriv f y a b hab.le hyCont t0 h n (M.c l)
                      (orderFourXi2 (r := r) M hM y a b t0 hh n l)) ω =
                matVecMul (M.matATilde h ω.1) vDiff j.castSucc.castSucc := by
              rw [hATDiff, TSRKMethod.matVecMul_matATilde_castSucc]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [M.aTildeShiftedExt_of_ge h j.castSucc l hω,
                TSRKMethod.stageCutoffPoly_of_ge _ h _ _ hh _ hωj, TSRKMethod.aTildeExt_castSucc,
                TSRKMethod.cExt_castSucc]
              simp [vDiff]
            rw [hMatEq, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
            have hMle := (norm_le_pi_norm (matVecMul (M.matATilde h ω.1) vDiff)
              j.castSucc.castSucc).trans ((norm_matVecMul_le _ _).trans
                (mul_le_mul (hCAT hh ω.2.2) hvNorm (norm_nonneg _) hCAT0))
            exact (mul_le_mul_of_nonneg_left hMle hh.le).trans_eq (by ring)
          have hABnd :
              ‖h • ((matVecMul (M.matA h ω.1) corrCurr) j.castSucc.castSucc -
                  TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.a j) (hM.2.1 j)
                    (fun l ↦ exactFDeriv f y a b hab.le hyCont t0 h (n + 1) (M.c l)
                      (orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) l)) ω)‖ ≤
                CA * ((L2 * B23 ^ 2 + L * B3) * h ^ 3) * h := by
            let vDiff : Fin (s + 2) → E := Fin.lastCases 0 (Fin.lastCases 0 fun l ↦
              corrCurr l.castSucc.castSucc - exactFDeriv f y a b hab.le hyCont t0 h (n + 1)
                (M.c l) (orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) l))
            have hvNorm : ‖vDiff‖ ≤ (L2 * B23 ^ 2 + L * B3) * h ^ 3 := by
              have hmt : t0 + (n : ℝ) * h + h = t0 + ((n + 1 : ℕ) : ℝ) * h := by push_cast; ring
              have hU := orderFour_vDiff_norm_le M hM hf hL2 hfDiff hfLip2 hab.le hyCont
                hBg2_0 hBg3_0 hBa_0 hBaT_0 hK2_0 hK3_0 hBg2 hBg3 hBa hBaT hK2 hK3
                hh hh1 ht0rh.1 hbHi hMemStep (n + 1) hn (hy_h (n + 1) hn)
              dsimp only [vDiff, corrCurr, ZCurr, ξ]
              rwa [← hmt] at hU
            have hMatEq :
                (matVecMul (M.matA h ω.1) corrCurr) j.castSucc.castSucc -
                  TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.a j) (hM.2.1 j)
                    (fun l ↦ exactFDeriv f y a b hab.le hyCont t0 h (n + 1) (M.c l)
                      (orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) l)) ω =
                matVecMul (M.matA h ω.1) vDiff j.castSucc.castSucc := by
              rw [hADiff, TSRKMethod.matVecMul_matA_castSucc]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [M.aShiftedExt_of_ge h j.castSucc l hω,
                TSRKMethod.stageCutoffPoly_of_ge _ h _ _ hh _ hωj, TSRKMethod.aExt_castSucc,
                TSRKMethod.cExt_castSucc]
              simp [vDiff]
            rw [hMatEq, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
            have hMle := (norm_le_pi_norm (matVecMul (M.matA h ω.1) vDiff)
              j.castSucc.castSucc).trans ((norm_matVecMul_le _ _).trans
                (mul_le_mul (hCA hh ω.2.2) hvNorm (norm_nonneg _) hCA0))
            exact (mul_le_mul_of_nonneg_left hMle hh.le).trans_eq (by ring)
          have hDBnd : ‖h • dCurr ω j.castSucc.castSucc +
              (((M.gammaStagePoly j.castSucc 2).eval α * h ^ 2) •
                iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (n : ℝ) * h) +
              ((M.gammaStagePoly j.castSucc 3).eval α * h ^ 3) •
                iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (n : ℝ) * h))‖ ≤ C4 * h ^ 4 := by
            simpa only [Pi.add_apply, Pi.smul_apply] using hT
          rw [hRearr]
          refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
          exact (add_le_add (add_le_add hATBnd hABnd) hDBnd).trans_eq (by ring)
        · have hα1 : α ∈ Set.Icc (0 : ℝ) 1 := by simpa using hα
          have hG20 : (M.gammaStagePoly (Fin.last s) 2).eval α = 0 := hG2 α hα1
          have hG30 : (M.gammaStagePoly (Fin.last s) 3).eval α = 0 := hG3 α hα1
          simp only [hG20, hG30, zero_mul, zero_smul, add_zero] at hT
          have hDBnd : ‖h • dCurr ω (Fin.last s).castSucc‖ ≤ C4 * h ^ 4 := by
            simpa only [Pi.smul_apply] using hT
          have hξOut : ξ h (n + 1) ω (Fin.last s).castSucc = 0 :=
            orderFourXi_out M hM f y a b t0 hab.le hyCont h (n + 1) ω
          have hATVan := orderFour_sum_weight_exactFDeriv_xi2_zero M hM f y a b t0 hab.le hyCont hh
            n (fun l ↦ (M.bTilde l).eval α)
            (fun p β hβ ↦ by rw [← M.confluentSum1_eq]; exact hbTConf2 p α hα1 β hβ)
          have hAVan := orderFour_sum_weight_exactFDeriv_xi2_zero M hM f y a b t0 hab.le hyCont hh
            (n + 1) (fun l ↦ (M.b l).eval α)
            (fun p β hβ ↦ by rw [← M.confluentSum1_eq]; exact hbConf2 p α hα1 β hβ)
          have hATBnd : ‖h • (matVecMul (M.matATilde h ω.1) corrPrev) (Fin.last s).castSucc‖ ≤
              CAT * ((L2 * B23 ^ 2 + L * B3) * h ^ 3) * h := by
            let vDiff : Fin (s + 2) → E := Fin.lastCases 0 (Fin.lastCases 0 fun l ↦
              corrPrev l.castSucc.castSucc - exactFDeriv f y a b hab.le hyCont t0 h n (M.c l)
                (orderFourXi2 (r := r) M hM y a b t0 hh n l))
            have hvNorm : ‖vDiff‖ ≤ (L2 * B23 ^ 2 + L * B3) * h ^ 3 :=
              orderFour_vDiff_norm_le M hM hf hL2 hfDiff hfLip2 hab.le hyCont
                hBg2_0 hBg3_0 hBa_0 hBaT_0 hK2_0 hK3_0 hBg2 hBg3 hBa hBaT hK2 hK3
                hh hh1 ht0rh.1 hbHi hMemStep n hn.le (hy_h n hn.le)
            have hEqVec : (matVecMul (M.matATilde h ω.1) corrPrev) (Fin.last s).castSucc =
                matVecMul (M.matATilde h ω.1) vDiff (Fin.last s).castSucc := by
              rw [TSRKMethod.matVecMul_matATilde_castSucc, TSRKMethod.matVecMul_matATilde_castSucc]
              have hSub : ∀ l : Fin s,
                  M.aTildeShiftedExt h (Fin.last s) l ω.1 = (M.bTilde l).eval α := fun l ↦ by
                rw [M.aTildeShiftedExt_of_ge h (Fin.last s) l hω]
                simp [α]
              have hSumSub :
                  ∑ l : Fin s, M.aTildeShiftedExt h (Fin.last s) l ω.1 •
                    (corrPrev l.castSucc.castSucc - exactFDeriv f y a b hab.le hyCont t0 h n
                      (M.c l) (orderFourXi2 (r := r) M hM y a b t0 hh n l)) =
                  ∑ l : Fin s, M.aTildeShiftedExt h (Fin.last s) l ω.1 •
                    corrPrev l.castSucc.castSucc := by
                simp_rw [hSub, smul_sub, Finset.sum_sub_distrib, hATVan, sub_zero]
              rw [← hSumSub]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              simp [vDiff]
            rw [hEqVec, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
            have hMle := (norm_le_pi_norm (matVecMul (M.matATilde h ω.1) vDiff)
              (Fin.last s).castSucc).trans ((norm_matVecMul_le _ _).trans
                (mul_le_mul (hCAT hh ω.2.2) hvNorm (norm_nonneg _) hCAT0))
            exact (mul_le_mul_of_nonneg_left hMle hh.le).trans_eq (by ring)
          have hABnd : ‖h • (matVecMul (M.matA h ω.1) corrCurr) (Fin.last s).castSucc‖ ≤
              CA * ((L2 * B23 ^ 2 + L * B3) * h ^ 3) * h := by
            let vDiff : Fin (s + 2) → E := Fin.lastCases 0 (Fin.lastCases 0 fun l ↦
              corrCurr l.castSucc.castSucc - exactFDeriv f y a b hab.le hyCont t0 h (n + 1)
                (M.c l) (orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) l))
            have hvNorm : ‖vDiff‖ ≤ (L2 * B23 ^ 2 + L * B3) * h ^ 3 := by
              have hmt : t0 + (n : ℝ) * h + h = t0 + ((n + 1 : ℕ) : ℝ) * h := by push_cast; ring
              have hU := orderFour_vDiff_norm_le M hM hf hL2 hfDiff hfLip2 hab.le hyCont
                hBg2_0 hBg3_0 hBa_0 hBaT_0 hK2_0 hK3_0 hBg2 hBg3 hBa hBaT hK2 hK3
                hh hh1 ht0rh.1 hbHi hMemStep (n + 1) hn (hy_h (n + 1) hn)
              dsimp only [vDiff, corrCurr, ZCurr, ξ]
              rwa [← hmt] at hU
            have hEqVec : (matVecMul (M.matA h ω.1) corrCurr) (Fin.last s).castSucc =
                matVecMul (M.matA h ω.1) vDiff (Fin.last s).castSucc := by
              rw [TSRKMethod.matVecMul_matA_castSucc, TSRKMethod.matVecMul_matA_castSucc]
              have hSub : ∀ l : Fin s,
                  M.aShiftedExt h (Fin.last s) l ω.1 = (M.b l).eval α := fun l ↦ by
                rw [M.aShiftedExt_of_ge h (Fin.last s) l hω]
                simp [α]
              have hSumSub :
                  ∑ l : Fin s, M.aShiftedExt h (Fin.last s) l ω.1 •
                    (corrCurr l.castSucc.castSucc - exactFDeriv f y a b hab.le hyCont t0 h
                      (n + 1) (M.c l) (orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) l)) =
                  ∑ l : Fin s, M.aShiftedExt h (Fin.last s) l ω.1 •
                    corrCurr l.castSucc.castSucc := by
                simp_rw [hSub, smul_sub, Finset.sum_sub_distrib, hAVan, sub_zero]
              rw [← hSumSub]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              simp [vDiff]
            rw [hEqVec, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
            have hMle := (norm_le_pi_norm (matVecMul (M.matA h ω.1) vDiff)
              (Fin.last s).castSucc).trans ((norm_matVecMul_le _ _).trans
                (mul_le_mul (hCA hh ω.2.2) hvNorm (norm_nonneg _) hCA0))
            exact (mul_le_mul_of_nonneg_left hMle hh.le).trans_eq (by ring)
          simp only [Pi.sub_apply, hξOut, sub_zero, Pi.add_apply, Pi.smul_apply]
          refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
          exact (add_le_add (add_le_add hATBnd hABnd) hDBnd).trans_eq (by ring)
      have hPow : h⁻¹ * ((CAT * ((L2 * B23 ^ 2 + L * B3) * h ^ 3) +
          CA * ((L2 * B23 ^ 2 + L * B3) * h ^ 3)) * h + C4 * h ^ 4) = Cu * h ^ (4 - 1) := by
        dsimp only [Cu]
        field_simp [hh.ne']
        ring
      exact (mul_le_mul_of_nonneg_left hTotal (inv_nonneg.mpr hh.le)).trans_eq hPow
    · simp only [orderFourRem, hh, ↓reduceDIte, hOk, and_self, ContinuousMap.coe_mk,
        Fin.lastCases_castSucc, hω, ↓reduceIte, norm_zero]
      exact hCuNn

private lemma orderFour_disc_stage_bound (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L L2 : ℝ} (hf : IsRFDELipschitz f L)
    (hL2 : 0 ≤ L2) (hfDiff : ∀ (t : ℝ) (φ : HistorySpace r E), DifferentiableAt ℝ (f t) φ)
    (hfLip2 : ∀ (t : ℝ) (φ ψ : HistorySpace r E),
      ‖fderiv ℝ (f t) φ - fderiv ℝ (f t) ψ‖ ≤ L2 * ‖φ - ψ‖)
    {y : ℝ → E} {a b t0 : ℝ} (hab : a ≤ b) (hyCont : ContinuousOn y (Set.Icc a b))
    {N : ℝ → ℕ} {Bg2 Bg3 Ba BaT K2 K3 : ℝ}
    (hBg2_0 : 0 ≤ Bg2) (hBg3_0 : 0 ≤ Bg3) (hBa_0 : 0 ≤ Ba) (hBaT_0 : 0 ≤ BaT)
    (hK2_0 : 0 ≤ K2) (hK3_0 : 0 ≤ K3)
    (hBg2 : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c l),
      |(M.gammaStagePoly l.castSucc 2).eval α| ≤ Bg2)
    (hBg3 : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c l),
      |(M.gammaStagePoly l.castSucc 3).eval α| ≤ Bg3)
    (hBa : ∀ i l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c i), |(M.a i l).eval α| ≤ Ba)
    (hBaT : ∀ i l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c i), |(M.aTilde i l).eval α| ≤ BaT)
    (hK2 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 2 y (Set.Icc a b) z‖ ≤ K2)
    (hK3 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 3 y (Set.Icc a b) z‖ ≤ K3)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (ht0rh : a ≤ t0 - r - h) (hbHi : t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b)
    (hMemStep : ∀ m : ℕ, m < N h →
      (m = 0 ∨ a ≤ t0 + ((m - 1 : ℕ) : ℝ) * h) ∧ t0 + (m : ℝ) * h ∈ Set.Icc a b)
    (m : ℕ) (hm1 : m + 1 ≤ N h)
    (hyCurr : ContinuousOn y
      (Set.Icc (t0 - r - h) (t0 + (((m + 1 : ℕ) : ℝ) + M.maxAbsNode) * h)))
    (w : Fin s → ℝ)
    (hVan2 : ∀ p : Fin s, ∀ β ∈ Set.Icc (0 : ℝ) (M.c p),
      (∑ j : Fin s, if M.c j = M.c p then
        w j * (M.gammaStagePoly j.castSucc 2).eval β else 0) = 0)
    (hVan3 : ∀ p : Fin s, ∀ β ∈ Set.Icc (0 : ℝ) (M.c p),
      (∑ j : Fin s, if M.c j = M.c p then
        w j * (M.gammaStagePoly j.castSucc 3).eval β else 0) = 0)
    (hVanAT2 : ∀ (p q : Fin s), ∀ β ∈ Set.Icc (0 : ℝ) (M.c p), ∀ γ ∈ Set.Icc (0 : ℝ) (M.c q),
      (∑ j : Fin s, ∑ l : Fin s, if M.c j = M.c p ∧ M.c l = M.c q then
        w j * (M.aTilde j l).eval β * (M.gammaStagePoly l.castSucc 2).eval γ else 0) = 0)
    (hVanA2 : ∀ (p q : Fin s), ∀ β ∈ Set.Icc (0 : ℝ) (M.c p), ∀ γ ∈ Set.Icc (0 : ℝ) (M.c q),
      (∑ j : Fin s, ∑ l : Fin s, if M.c j = M.c p ∧ M.c l = M.c q then
        w j * (M.a j l).eval β * (M.gammaStagePoly l.castSucc 2).eval γ else 0) = 0) :
    let ξ := orderFourXi (r := r) M hM f y a b t0 hab hyCont
    let Z := exactStageSeq M hM y t0 h hh.le (m + 1) hyCurr
    let corr := M.stageRHS f (t0 + ((m + 1 : ℕ) : ℝ) * h) h (stageComponent Z) -
      M.stageRHS f (t0 + ((m + 1 : ℕ) : ℝ) * h) h (stageComponent (Z - ξ h (m + 1)))
    let B3 : ℝ := Bg3 * K3 + (BaT + Ba) * (s : ℝ) * L * (Bg2 * K2)
    let B23 : ℝ := Bg2 * K2 + B3
    ‖∑ j : Fin s, w j • corr j.castSucc.castSucc‖ ≤
      (∑ j : Fin s, |w j|) * (L2 * B23 ^ 2) * h ^ 4 := by
  intro ξ Z corr B3 B23
  have hB3_0 : 0 ≤ B3 :=
    add_nonneg (mul_nonneg hBg3_0 hK3_0)
      (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hBaT_0 hBa_0) (Nat.cast_nonneg s)) hf.1)
        (mul_nonneg hBg2_0 hK2_0))
  have hB23_0 : 0 ≤ B23 := add_nonneg (mul_nonneg hBg2_0 hK2_0) hB3_0
  obtain ⟨hmLo, hnLo⟩ := hMemStep m hm1
  have hClamp : ∀ j : Fin s, clampedHist (r := r) y a b hab hyCont
      (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h) =
      stageComponent Z j.castSucc.castSucc := fun j ↦
    clampedHist_eq_exactStageSeq M hM y a b t0 h hab hyCont hh.le (m + 1) (N h) hm1
      ht0rh hbHi hyCurr j
  let D : ℝ → HistorySpace r E →L[ℝ] E := fun cVal ↦
    exactFDeriv f y a b hab hyCont t0 h (m + 1) cVal
  have hD_eq : ∀ j : Fin s, D (M.c j) =
      fderiv ℝ (f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h))
        (stageComponent Z j.castSucc.castSucc) := fun j ↦ by
    change fderiv ℝ (f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h))
        (clampedHist (r := r) y a b hab hyCont
          (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h)) = _
    rw [hClamp j]
  have hLin2 : ∑ j : Fin s, w j • D (M.c j) (TSRKMethod.cutoffVec (M.c j) h
      (M.gammaStagePoly j.castSucc 2) (hM.1 j) hh
      (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
      (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h))) = 0 :=
    M.sum_weight_smul_op_cutoffVec_eq_zero hM D h hh _ _ _ w hVan2
  have hLin3 : ∑ j : Fin s, w j • D (M.c j) (TSRKMethod.cutoffVec (M.c j) h
      (M.gammaStagePoly j.castSucc 3) (hM.1 j) hh
      (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
      (iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (m : ℝ) * h))) = 0 :=
    M.sum_weight_smul_op_cutoffVec_eq_zero hM D h hh _ _ _ w hVan3
  have hLinAT2 : ∑ j : Fin s, w j • D (M.c j) (TSRKMethod.doubleCutoffHist (M.c j) (hM.1 j) h hh
      (M.aTilde j) (hM.2.2.1 j) (fun l ↦
        exactFDeriv f y a b hab hyCont t0 h m (M.c l)
          (orderFourXi2 (r := r) M hM y a b t0 hh m l))) = 0 := by
    cases m with
    | zero =>
      have h0 : ∀ l : Fin s, orderFourXi2 (r := r) M hM y a b t0 hh 0 l = 0 := fun _ ↦ rfl
      simp only [h0, map_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hd0 : TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.aTilde j)
          (hM.2.2.1 j) (fun _ ↦ (0 : E)) = 0 := by
        ext θ; simp [TSRKMethod.doubleCutoffHist_apply]
      rw [hd0, map_zero, smul_zero]
    | succ m' =>
      have hPull :
          ∑ j : Fin s, w j • D (M.c j) (TSRKMethod.doubleCutoffHist (M.c j) (hM.1 j) h hh
            (M.aTilde j) (hM.2.2.1 j) (fun l ↦ exactFDeriv f y a b hab hyCont t0 h (m' + 1)
              (M.c l) (orderFourXi2 (r := r) M hM y a b t0 hh (m' + 1) l))) =
          (-h ^ 2) • ∑ j : Fin s, w j • D (M.c j) (TSRKMethod.doubleCutoffHist (M.c j) (hM.1 j)
            h hh (M.aTilde j) (hM.2.2.1 j) (fun l ↦
              exactFDeriv f y a b hab hyCont t0 h (m' + 1) (M.c l)
                (TSRKMethod.cutoffVec (M.c l) h (M.gammaStagePoly l.castSucc 2) (hM.1 l) hh
                  (M.gammaStagePoly_eval_zero hM l.castSucc (by omega))
                  (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m' : ℝ) * h))))) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hArg : TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.aTilde j)
            (hM.2.2.1 j) (fun l ↦ exactFDeriv f y a b hab hyCont t0 h (m' + 1) (M.c l)
              (orderFourXi2 (r := r) M hM y a b t0 hh (m' + 1) l)) =
            (-h ^ 2) • TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.aTilde j)
              (hM.2.2.1 j) (fun l ↦ exactFDeriv f y a b hab hyCont t0 h (m' + 1) (M.c l)
                (TSRKMethod.cutoffVec (M.c l) h (M.gammaStagePoly l.castSucc 2) (hM.1 l) hh
                  (M.gammaStagePoly_eval_zero hM l.castSucc (by omega))
                  (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m' : ℝ) * h)))) := by
          rw [← doubleCutoffHist_smul_vec]
          congr 1; funext l
          change exactFDeriv f y a b hab hyCont t0 h (m' + 1) (M.c l) ((-h ^ 2) • _) = _
          rw [map_smul]
        rw [hArg, map_smul, smul_comm]
      rw [hPull]
      have hZero2 := M.sum_weight_smul_op_double_cutoffVec_eq_zero hM D
        (fun cVal ↦ exactFDeriv f y a b hab hyCont t0 h (m' + 1) cVal) h hh w M.aTilde
        (fun i l ↦ hM.2.2.1 i l) (fun l ↦ M.gammaStagePoly l.castSucc 2)
        (fun l ↦ M.gammaStagePoly_eval_zero hM l.castSucc (by omega))
        (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m' : ℝ) * h)) hVanAT2
      rw [hZero2, smul_zero]
  have hLinA2 : ∑ j : Fin s, w j • D (M.c j) (TSRKMethod.doubleCutoffHist (M.c j) (hM.1 j) h hh
      (M.a j) (hM.2.1 j) (fun l ↦ exactFDeriv f y a b hab hyCont t0 h (m + 1) (M.c l)
        (orderFourXi2 (r := r) M hM y a b t0 hh (m + 1) l))) = 0 := by
    have hPull :
        ∑ j : Fin s, w j • D (M.c j) (TSRKMethod.doubleCutoffHist (M.c j) (hM.1 j) h hh (M.a j)
          (hM.2.1 j) (fun l ↦ exactFDeriv f y a b hab hyCont t0 h (m + 1) (M.c l)
            (orderFourXi2 (r := r) M hM y a b t0 hh (m + 1) l))) =
        (-h ^ 2) • ∑ j : Fin s, w j • D (M.c j) (TSRKMethod.doubleCutoffHist (M.c j) (hM.1 j) h hh
          (M.a j) (hM.2.1 j) (fun l ↦ D (M.c l) (TSRKMethod.cutoffVec (M.c l) h
            (M.gammaStagePoly l.castSucc 2) (hM.1 l) hh
            (M.gammaStagePoly_eval_zero hM l.castSucc (by omega))
            (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h))))) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hArg : TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.a j) (hM.2.1 j)
          (fun l ↦ exactFDeriv f y a b hab hyCont t0 h (m + 1) (M.c l)
            (orderFourXi2 (r := r) M hM y a b t0 hh (m + 1) l)) =
          (-h ^ 2) • TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.a j) (hM.2.1 j)
            (fun l ↦ D (M.c l) (TSRKMethod.cutoffVec (M.c l) h (M.gammaStagePoly l.castSucc 2)
              (hM.1 l) hh (M.gammaStagePoly_eval_zero hM l.castSucc (by omega))
              (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h)))) := by
        rw [← doubleCutoffHist_smul_vec]
        congr 1; funext l
        change exactFDeriv f y a b hab hyCont t0 h (m + 1) (M.c l) ((-h ^ 2) • _) = _
        rw [map_smul]
      rw [hArg, map_smul, smul_comm]
    rw [hPull]
    have hZero2 := M.sum_weight_smul_op_double_cutoffVec_eq_zero hM D D h hh w M.a
      (fun i l ↦ hM.2.1 i l) (fun l ↦ M.gammaStagePoly l.castSucc 2)
      (fun l ↦ M.gammaStagePoly_eval_zero hM l.castSucc (by omega))
      (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h)) hVanA2
    rw [hZero2, smul_zero]
  have hDecomp : ∀ j : Fin s,
      corr j.castSucc.castSucc =
        (f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h)
            (stageComponent Z j.castSucc.castSucc) -
          f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h)
            (stageComponent Z j.castSucc.castSucc -
              stageComponent (ξ h (m + 1)) j.castSucc.castSucc) -
          D (M.c j) (stageComponent (ξ h (m + 1)) j.castSucc.castSucc)) +
        (-h ^ 2) • D (M.c j) (TSRKMethod.cutoffVec (M.c j) h (M.gammaStagePoly j.castSucc 2)
          (hM.1 j) hh (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
          (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h))) +
        (-h ^ 3) • D (M.c j) (TSRKMethod.cutoffVec (M.c j) h (M.gammaStagePoly j.castSucc 3)
          (hM.1 j) hh (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
          (iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (m : ℝ) * h))) +
        h • D (M.c j) (TSRKMethod.doubleCutoffHist (M.c j) (hM.1 j) h hh (M.aTilde j) (hM.2.2.1 j)
          (fun l ↦ exactFDeriv f y a b hab hyCont t0 h m (M.c l)
            (orderFourXi2 (r := r) M hM y a b t0 hh m l))) +
        h • D (M.c j) (TSRKMethod.doubleCutoffHist (M.c j) (hM.1 j) h hh (M.a j) (hM.2.1 j)
          (fun l ↦ exactFDeriv f y a b hab hyCont t0 h (m + 1) (M.c l)
            (orderFourXi2 (r := r) M hM y a b t0 hh (m + 1) l))) := by
    intro j
    have hξj := orderFourXi_stageComponent_castSucc (r := r) M hM f y a b t0 hab hyCont hh m j
    have hDξ : D (M.c j) (stageComponent (ξ h (m + 1)) j.castSucc.castSucc) =
        (-h ^ 2) • D (M.c j) (TSRKMethod.cutoffVec (M.c j) h (M.gammaStagePoly j.castSucc 2)
          (hM.1 j) hh (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
          (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h))) +
        (-h ^ 3) • D (M.c j) (TSRKMethod.cutoffVec (M.c j) h (M.gammaStagePoly j.castSucc 3)
          (hM.1 j) hh (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
          (iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (m : ℝ) * h))) +
        h • D (M.c j) (TSRKMethod.doubleCutoffHist (M.c j) (hM.1 j) h hh (M.aTilde j) (hM.2.2.1 j)
          (fun l ↦ exactFDeriv f y a b hab hyCont t0 h m (M.c l)
            (orderFourXi2 (r := r) M hM y a b t0 hh m l))) +
        h • D (M.c j) (TSRKMethod.doubleCutoffHist (M.c j) (hM.1 j) h hh (M.a j) (hM.2.1 j)
          (fun l ↦ exactFDeriv f y a b hab hyCont t0 h (m + 1) (M.c l)
            (orderFourXi2 (r := r) M hM y a b t0 hh (m + 1) l))) := by
      change D (M.c j) (stageComponent (orderFourXi (r := r) M hM f y a b t0 hab hyCont h
          (m + 1)) j.castSucc.castSucc) = _
      have hXi2 : orderFourXi2 (r := r) M hM y a b t0 hh (m + 1) j =
          (-h ^ 2) • TSRKMethod.cutoffVec (M.c j) h (M.gammaStagePoly j.castSucc 2) (hM.1 j) hh
            (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
            (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h)) := rfl
      rw [hξj, hXi2, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    have hSubEq : stageComponent (Z - ξ h (m + 1)) j.castSucc.castSucc =
        stageComponent Z j.castSucc.castSucc -
          stageComponent (ξ h (m + 1)) j.castSucc.castSucc := by
      ext θ; simp
    dsimp only [corr]
    rw [Pi.sub_apply, TSRKMethod.stageRHS_castSucc_castSucc, TSRKMethod.stageRHS_castSucc_castSucc,
      hSubEq, hDξ]
    abel
  have hSumEq : ∑ j : Fin s, w j • corr j.castSucc.castSucc =
      ∑ j : Fin s, w j •
        (f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h)
            (stageComponent Z j.castSucc.castSucc) -
          f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h)
            (stageComponent Z j.castSucc.castSucc -
              stageComponent (ξ h (m + 1)) j.castSucc.castSucc) -
          D (M.c j) (stageComponent (ξ h (m + 1)) j.castSucc.castSucc)) := by
    simp_rw [hDecomp, smul_add, Finset.sum_add_distrib, smul_comm _ (-h ^ 2),
      smul_comm _ (-h ^ 3), smul_comm _ h]
    rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum,
      hLin2, hLin3, hLinAT2, hLinA2]
    simp
  rw [hSumEq]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j : Fin s,
      ‖w j •
        (f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h)
            (stageComponent Z j.castSucc.castSucc) -
          f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h)
            (stageComponent Z j.castSucc.castSucc -
              stageComponent (ξ h (m + 1)) j.castSucc.castSucc) -
          D (M.c j) (stageComponent (ξ h (m + 1)) j.castSucc.castSucc))‖ ≤
        |w j| * (L2 * B23 ^ 2 * h ^ 4) := fun j ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hQuad := (norm_fderiv_le_and_quad_rem hf hL2 hfDiff hfLip2
      (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h) (stageComponent Z j.castSucc.castSucc)
      (stageComponent (ξ h (m + 1)) j.castSucc.castSucc)).2
    rw [← hD_eq j] at hQuad
    have hξTot := norm_orderFourXi_total_le (r := r) M hM hf hfDiff y a b t0 hab hyCont
      hh hh1 (m + 1) hBg2_0 hBg3_0 hBa_0 hBaT_0 hK2_0 hK3_0 hBg2 hBg3 hBa hBaT
      (Or.inr ⟨m, rfl, hmLo, hnLo⟩) hK2 hK3
    have hComp : ‖stageComponent (ξ h (m + 1)) j.castSucc.castSucc‖ ≤ B23 * h ^ 2 := by
      refine norm_historySpace_le _ (mul_nonneg hB23_0 (pow_nonneg hh.le 2)) fun θ ↦ ?_
      rw [stageComponent_apply]
      exact (norm_apply_le_stageHistorySpace (ξ h (m + 1)) θ j.castSucc.castSucc).trans hξTot
    have hSq : ‖stageComponent (ξ h (m + 1)) j.castSucc.castSucc‖ ^ 2 ≤ (B23 * h ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hComp 2
    exact hQuad.trans ((mul_le_mul_of_nonneg_left hSq hL2).trans_eq (by ring))
  calc
    ∑ j : Fin s, ‖w j • _‖ ≤ ∑ j : Fin s, |w j| * (L2 * B23 ^ 2 * h ^ 4) :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (∑ j : Fin s, |w j|) * (L2 * B23 ^ 2) * h ^ 4 := by rw [← Finset.sum_mul]; ring

private lemma orderFourRem_disc_consistency (M : TSRKMethod s) (hM : M.IsBasicValid)
    (hOrd4 : M.HasOrderFourCond)
    {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L L2 : ℝ} (hf : IsRFDELipschitz f L)
    (hL2 : 0 ≤ L2) (hfDiff : ∀ (t : ℝ) (φ : HistorySpace r E), DifferentiableAt ℝ (f t) φ)
    (hfLip2 : ∀ (t : ℝ) (φ ψ : HistorySpace r E),
      ‖fderiv ℝ (f t) φ - fderiv ℝ (f t) ψ‖ ≤ L2 * ‖φ - ψ‖)
    {a b t0 : ℝ} {φInit : HistorySpace r E} {y : ℝ → E}
    (hSol : IsRFDESolution f a b φInit y) (hab : a < b)
    (hySmooth : ContDiffOn ℝ 5 y (Set.Icc a b)) (hyCont : ContinuousOn y (Set.Icc a b))
    {K5 : ℝ} (hK5 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 5 y (Set.Icc a b) z‖ ≤ K5)
    {Bg2 Bg3 Ba BaT K2 K3 : ℝ}
    (hBg2_0 : 0 ≤ Bg2) (hBg3_0 : 0 ≤ Bg3) (hBa_0 : 0 ≤ Ba) (hBaT_0 : 0 ≤ BaT)
    (hK2_0 : 0 ≤ K2) (hK3_0 : 0 ≤ K3)
    (hBg2 : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c l),
      |(M.gammaStagePoly l.castSucc 2).eval α| ≤ Bg2)
    (hBg3 : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c l),
      |(M.gammaStagePoly l.castSucc 3).eval α| ≤ Bg3)
    (hBa : ∀ i l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c i), |(M.a i l).eval α| ≤ Ba)
    (hBaT : ∀ i l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c i), |(M.aTilde i l).eval α| ≤ BaT)
    (hK2 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 2 y (Set.Icc a b) z‖ ≤ K2)
    (hK3 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 3 y (Set.Icc a b) z‖ ≤ K3)
    {N : ℝ → ℕ} (hN : ∀ h, 2 ≤ N h)
    (hMesh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      a ≤ t0 - h ∧ t0 - r - h ∈ Set.Icc a b ∧ M.maxAbsNode * h ≤ r ∧
        t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b) :
    HasDiscreteConsistency hr.le
      (orderFourRem M hM f y a b t0 hab.le hyCont N) N hN 4 := by
  obtain ⟨⟨hOrd1, hG2, hG3, hbConf2, hbTConf2⟩, hG4, hbConf3, hbTConf3,
    hba2, hbaT2, hbTa2, hbTaT2⟩ := hOrd4
  obtain ⟨C5, hC5_0, hTay5⟩ := localDefect_taylor_expansion M hM hSol hab
    (t0 := t0) (by omega : 1 ≤ 5) hySmooth hK5
  let B3 : ℝ := Bg3 * K3 + (BaT + Ba) * (s : ℝ) * L * (Bg2 * K2)
  let B23 : ℝ := Bg2 * K2 + B3
  let Cd : ℝ := (∑ j : Fin s, |(M.bTilde j).eval 1| + ∑ j : Fin s, |(M.b j).eval 1|) *
    (L2 * B23 ^ 2) + C5
  have hCd_nn : 0 ≤ Cd :=
    add_nonneg (mul_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (mul_nonneg hL2 (sq_nonneg _))) hC5_0
  rw [hasDiscreteConsistency_def, Asymptotics.isBigO_iff]
  refine ⟨Cd, ?_⟩
  have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
  have hEv1 : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), h ≤ 1 :=
    (continuous_id.continuousAt.eventually
      (Iic_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  refine (hSelf.and (hEv1.and hMesh)).mono fun h ⟨hh, hh1, haLo, ht0rh, hMaxR, hbHi⟩ ↦ ?_
  have hStepBound : ∀ i : Fin (s + 1), M.cExt i * h ≤ r := fun i ↦ by
    have hci : M.cExt i ≤ M.maxAbsNode := (abs_le.mp (M.abs_cExt_le_maxAbsNode i)).2
    nlinarith
  have hy_h : ∀ (k : ℕ), k ≤ N h →
      ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)) :=
    fun k hk ↦ orderFour_hy_mono hyCont hh.le ht0rh.1 hbHi (Nat.cast_le.mpr hk)
  have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
  have hMemStep : ∀ m : ℕ, m < N h →
      (m = 0 ∨ a ≤ t0 + ((m - 1 : ℕ) : ℝ) * h) ∧ t0 + (m : ℝ) * h ∈ Set.Icc a b :=
    orderFour_memStep M hh.le haLo hbHi
  have hSupNn : 0 ≤ Finset.sup' (Finset.Icc 1 (N h - 1))
      (Finset.nonempty_Icc.mpr (by have := hN h; omega))
      (fun n ↦ ‖orderFourRem M hM f y a b t0 hab.le hyCont N h n
        ⟨0, h0r⟩ (Fin.last s).castSucc‖) :=
    (norm_nonneg _).trans (Finset.le_sup'
      (fun n ↦ ‖orderFourRem M hM f y a b t0 hab.le hyCont N h n
        ⟨0, h0r⟩ (Fin.last s).castSucc‖)
      (Finset.left_mem_Icc.mpr (by have := hN h; omega)))
  rw [Real.norm_eq_abs, abs_of_nonneg hSupNn,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.le 4)]
  rw [Finset.sup'_le_iff]
  intro k hk
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hn : n < N h := by omega
  have hOk : n < N h ∧ a ≤ t0 - r - h ∧ t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b :=
    ⟨hn, ht0rh.1, hbHi⟩
  have hGe0 : -M.cExt (Fin.last s) * h ≤ 0 := by simp [hh.le]
  let ξ := orderFourXi (r := r) M hM f y a b t0 hab.le hyCont
  have hRemEq :
      orderFourRem M hM f y a b t0 hab.le hyCont N h (n + 1) ⟨0, h0r⟩ (Fin.last s).castSucc =
        matVecMul (M.matATilde h 0)
          (M.stageRHS f (t0 + (n : ℝ) * h) h
              (stageComponent (exactStageSeq M hM y t0 h hh.le n (hy_h n hn.le))) -
            M.stageRHS f (t0 + (n : ℝ) * h) h
              (stageComponent (exactStageSeq M hM y t0 h hh.le n (hy_h n hn.le) -
                ξ h n))) (Fin.last s).castSucc +
        matVecMul (M.matA h 0)
          (M.stageRHS f (t0 + (n : ℝ) * h + h) h
              (stageComponent (exactStageSeq M hM y t0 h hh.le (n + 1) (hy_h (n + 1) hn))) -
            M.stageRHS f (t0 + (n : ℝ) * h + h) h
              (stageComponent (exactStageSeq M hM y t0 h hh.le (n + 1) (hy_h (n + 1) hn) -
                ξ h (n + 1)))) (Fin.last s).castSucc +
        localDefect M hM f y t0 h hh.le n (hy_h n hn.le) (hy_h (n + 1) hn)
          ⟨0, h0r⟩ (Fin.last s).castSucc := by
    simp only [orderFourRem, hh, ↓reduceDIte, hOk, and_self, ContinuousMap.coe_mk,
      Fin.lastCases_castSucc, hGe0, ↓reduceIte]
    have hξ0 : orderFourXi M hM f y a b t0 hab.le hyCont h (n + 1) ⟨0, h0r⟩ (Fin.last s).castSucc =
        0 := orderFourXi_out M hM f y a b t0 hab.le hyCont h (n + 1) ⟨0, h0r⟩
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    rw [hξ0, sub_zero, ← smul_add, ← smul_add, inv_smul_smul₀ hh.ne']
  rw [hRemEq]
  have hPrevBound :
      ‖matVecMul (M.matATilde h 0)
        (M.stageRHS f (t0 + (n : ℝ) * h) h
            (stageComponent (exactStageSeq M hM y t0 h hh.le n (hy_h n hn.le))) -
          M.stageRHS f (t0 + (n : ℝ) * h) h
            (stageComponent (exactStageSeq M hM y t0 h hh.le n (hy_h n hn.le) -
              ξ h n))) (Fin.last s).castSucc‖ ≤
        (∑ j : Fin s, |(M.bTilde j).eval 1|) * (L2 * B23 ^ 2) * h ^ 4 := by
    rw [TSRKMethod.matVecMul_matATilde_castSucc]
    have hAT : ∀ j : Fin s, M.aTildeShiftedExt h (Fin.last s) j 0 = (M.bTilde j).eval 1 :=
      fun j ↦ by rw [M.aTildeShiftedExt_of_ge h (Fin.last s) j hGe0]; simp
    simp_rw [hAT]
    cases n with
    | zero =>
      have hξ0 : ξ h 0 = 0 := orderFourXi_zero M hM f y a b t0 hab.le hyCont h
      simp only [hξ0, sub_zero, sub_self, Pi.zero_apply, smul_zero,
        Finset.sum_const_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (mul_nonneg hL2 (sq_nonneg _))) (pow_nonneg hh.le 4)
    | succ m =>
      exact orderFour_disc_stage_bound M hM hf hL2 hfDiff hfLip2 hab.le hyCont
        hBg2_0 hBg3_0 hBa_0 hBaT_0 hK2_0 hK3_0 hBg2 hBg3 hBa hBaT hK2 hK3
        hh hh1 ht0rh.1 hbHi hMemStep m hn.le (hy_h (m + 1) hn.le) (fun j ↦ (M.bTilde j).eval 1)
        (fun p β hβ ↦ by rw [← M.confluentSum1_eq]; exact hbTConf2 p 1 ⟨zero_le_one, le_rfl⟩ β hβ)
        (fun p β hβ ↦ by rw [← M.confluentSum1_eq]; exact hbTConf3 p 1 ⟨zero_le_one, le_rfl⟩ β hβ)
        (fun p q β hβ γ hγ ↦ by
          rw [← M.confluentSum2_eq]; exact hbTaT2 p q 1 ⟨zero_le_one, le_rfl⟩ β hβ γ hγ)
        (fun p q β hβ γ hγ ↦ by
          rw [← M.confluentSum2_eq]; exact hbTa2 p q 1 ⟨zero_le_one, le_rfl⟩ β hβ γ hγ)
  have hCurrBound :
      ‖matVecMul (M.matA h 0)
        (M.stageRHS f (t0 + (n : ℝ) * h + h) h
            (stageComponent (exactStageSeq M hM y t0 h hh.le (n + 1) (hy_h (n + 1) hn))) -
          M.stageRHS f (t0 + (n : ℝ) * h + h) h
            (stageComponent (exactStageSeq M hM y t0 h hh.le (n + 1) (hy_h (n + 1) hn) -
              ξ h (n + 1)))) (Fin.last s).castSucc‖ ≤
        (∑ j : Fin s, |(M.b j).eval 1|) * (L2 * B23 ^ 2) * h ^ 4 := by
    rw [TSRKMethod.matVecMul_matA_castSucc]
    have hA : ∀ j : Fin s, M.aShiftedExt h (Fin.last s) j 0 = (M.b j).eval 1 :=
      fun j ↦ by rw [M.aShiftedExt_of_ge h (Fin.last s) j hGe0]; simp
    simp_rw [hA]
    have hmt : t0 + (n : ℝ) * h + h = t0 + ((n + 1 : ℕ) : ℝ) * h := by push_cast; ring
    have hB := orderFour_disc_stage_bound M hM hf hL2 hfDiff hfLip2 hab.le hyCont
      hBg2_0 hBg3_0 hBa_0 hBaT_0 hK2_0 hK3_0 hBg2 hBg3 hBa hBaT hK2 hK3
      hh hh1 ht0rh.1 hbHi hMemStep n hn (hy_h (n + 1) hn) (fun j ↦ (M.b j).eval 1)
      (fun p β hβ ↦ by rw [← M.confluentSum1_eq]; exact hbConf2 p 1 ⟨zero_le_one, le_rfl⟩ β hβ)
      (fun p β hβ ↦ by rw [← M.confluentSum1_eq]; exact hbConf3 p 1 ⟨zero_le_one, le_rfl⟩ β hβ)
      (fun p q β hβ γ hγ ↦ by
        rw [← M.confluentSum2_eq]; exact hbaT2 p q 1 ⟨zero_le_one, le_rfl⟩ β hβ γ hγ)
      (fun p q β hβ γ hγ ↦ by
        rw [← M.confluentSum2_eq]; exact hba2 p q 1 ⟨zero_le_one, le_rfl⟩ β hβ γ hγ)
    dsimp only at hB
    rwa [← hmt] at hB
  have hDefectBound :
      ‖localDefect M hM f y t0 h hh.le n (hy_h n hn.le) (hy_h (n + 1) hn)
        ⟨0, h0r⟩ (Fin.last s).castSucc‖ ≤ C5 * h ^ 4 := by
    have hnLo : a ≤ t0 + (n : ℝ) * h - h := by
      have : (0 : ℝ) ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.le
      linarith
    have hnHi : t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h ≤ b := by
      have : ((n + 1 : ℕ) : ℝ) ≤ (N h : ℝ) := by exact_mod_cast hn
      nlinarith
    have hα : (1 : ℝ) ∈ Set.Icc (0 : ℝ) (M.cExt (Fin.last s)) := by simp
    have hωEq : (1 - M.cExt (Fin.last s)) * h = 0 := by simp
    have hωMem : (1 - M.cExt (Fin.last s)) * h ∈ Set.Icc (-r) 0 := by rw [hωEq]; exact h0r
    have hT := hTay5 h hh hStepBound n hnLo hnHi (hy_h n hn.le) (hy_h (n + 1) hn)
      (Fin.last s) 1 hα hωMem
    have hSum0 :
        ∑ j ∈ Finset.Icc 1 (5 - 1),
          ((M.gammaStagePoly (Fin.last s) j).eval 1 * h ^ j) •
            iteratedDerivWithin j y (Set.Icc a b) (t0 + (n : ℝ) * h) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj4 : j ≤ 4 := by have := (Finset.mem_Icc.mp hj).2; omega
      have hg0 : (M.gammaStagePoly (Fin.last s) j).eval 1 = 0 := by
        interval_cases j
        · exact (M.hasUniformStageOrderCond_iff_ext 1).mp hOrd1 1 (by simp) (Fin.last s) 1 hα
        · exact hG2 1 ⟨zero_le_one, le_rfl⟩
        · exact hG3 1 ⟨zero_le_one, le_rfl⟩
        · exact hG4 1 ⟨zero_le_one, le_rfl⟩
      simp [hg0]
    have hSub0 : (⟨(1 - M.cExt (Fin.last s)) * h, hωMem⟩ : Set.Icc (-r) 0) = ⟨0, h0r⟩ :=
      Subtype.ext hωEq
    rw [hSum0, add_zero, hSub0, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hT
    have hPow : C5 * h ^ 5 = h * (C5 * h ^ 4) := by ring
    rw [hPow] at hT
    exact le_of_mul_le_mul_left hT hh
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  calc
    _ ≤ (∑ j : Fin s, |(M.bTilde j).eval 1|) * (L2 * B23 ^ 2) * h ^ 4 +
        (∑ j : Fin s, |(M.b j).eval 1|) * (L2 * B23 ^ 2) * h ^ 4 + C5 * h ^ 4 :=
      add_le_add (add_le_add hPrevBound hCurrBound) hDefectBound
    _ = Cd * h ^ 4 := by dsimp only [Cd]; ring

namespace TSRKMethod

/-- **Theorem 3.7 (repaired)**: Under zero-stability, exact order-$4$ starting values
$\vvvert q^{[0]} \vvvert = O(h^4)$, and `HasOrderFourCond` (uniform stage order $1$,
$\Gamma_2 = \Gamma_3 = \Gamma_4 = 0$ on $[0, 1]$, first-order confluent cancellation for
$(b_i, \Gamma_{i,2})$, $(\widetilde{b}_i, \Gamma_{i,2})$, $(b_i, \Gamma_{i,3})$, and
$(\widetilde{b}_i, \Gamma_{i,3})$, and all four second-order confluent double-sum conditions for
$(b_i, a_{ij})$, $(b_i, \widetilde{a}_{ij})$, $(\widetilde{b}_i, a_{ij})$, and
$(\widetilde{b}_i, \widetilde{a}_{ij})$ with $\Gamma_{j,2}$), a valid TSRK method attains uniform
convergence of order $4$ for every smooth RFDE solution whose right-hand side $f(t, \cdot)$ is
Fréchet-differentiable with globally Lipschitz derivative. -/
theorem uniformOrderFour_of_hasOrderFourCond (M : TSRKMethod s) (hM : M.IsBasicValid)
    (hOrd4 : M.HasOrderFourCond)
    {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L L2 : ℝ} (hf : IsRFDELipschitz f L)
    (hL2 : 0 ≤ L2) (hfDiff : ∀ (t : ℝ) (φ : HistorySpace r E), DifferentiableAt ℝ (f t) φ)
    (hfLip2 : ∀ (t : ℝ) (φ ψ : HistorySpace r E),
      ‖fderiv ℝ (f t) φ - fderiv ℝ (f t) ψ‖ ≤ L2 * ‖φ - ψ‖)
    (hZero : M.IsZeroStable) {a b t0 T : ℝ} (ht0T : t0 ≤ T) {φInit : HistorySpace r E}
    {y : ℝ → E} (hSol : IsRFDESolution f a b φInit y) (hab : a < b)
    (hySmooth : ContDiffOn ℝ 5 y (Set.Icc a b))
    {K5 : ℝ} (hK5 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 5 y (Set.Icc a b) z‖ ≤ K5)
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
    (hStart : (fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ 4)) :
    HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) 4 := by
  have hy4 : ContDiffOn ℝ 4 y (Set.Icc a b) :=
    hySmooth.of_le (by exact_mod_cast (by omega : 4 ≤ 5))
  have hyCont : ContinuousOn y (Set.Icc a b) :=
    hySmooth.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : 0 ≤ 5))
      (uniqueDiffOn_Icc hab) |>.congr fun z hz ↦ by simp
  obtain ⟨K4, hK4⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hySmooth.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : 4 ≤ 5))
      (uniqueDiffOn_Icc hab))
  obtain ⟨K3, hK3⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hySmooth.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : 3 ≤ 5))
      (uniqueDiffOn_Icc hab))
  obtain ⟨K2, hK2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hySmooth.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : 2 ≤ 5))
      (uniqueDiffOn_Icc hab))
  have hK2_nn : 0 ≤ K2 := le_trans (norm_nonneg _) (hK2 a (Set.left_mem_Icc.mpr hab.le))
  have hK3_nn : 0 ≤ K3 := le_trans (norm_nonneg _) (hK3 a (Set.left_mem_Icc.mpr hab.le))
  have hg2B : ∀ l : Fin s, ∃ B : ℝ, 0 ≤ B ∧
      ∀ β ∈ Set.Icc (0 : ℝ) (M.c l), |(M.gammaStagePoly l.castSucc 2).eval β| ≤ B :=
    fun l ↦ exists_poly_bound_Icc (M.gammaStagePoly l.castSucc 2) (hM.1 l)
  choose Bg2Vec hBg2Vec0 hBg2Vec using hg2B
  let Bg2 : ℝ := ∑ l : Fin s, Bg2Vec l
  have hBg2_0 : 0 ≤ Bg2 := Finset.sum_nonneg fun l _ ↦ hBg2Vec0 l
  have hBg2 : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c l),
      |(M.gammaStagePoly l.castSucc 2).eval α| ≤ Bg2 := fun l α hα ↦
    (hBg2Vec l α hα).trans (Finset.single_le_sum (fun i _ ↦ hBg2Vec0 i) (Finset.mem_univ l))
  have hg3B : ∀ l : Fin s, ∃ B : ℝ, 0 ≤ B ∧
      ∀ β ∈ Set.Icc (0 : ℝ) (M.c l), |(M.gammaStagePoly l.castSucc 3).eval β| ≤ B :=
    fun l ↦ exists_poly_bound_Icc (M.gammaStagePoly l.castSucc 3) (hM.1 l)
  choose Bg3Vec hBg3Vec0 hBg3Vec using hg3B
  let Bg3 : ℝ := ∑ l : Fin s, Bg3Vec l
  have hBg3_0 : 0 ≤ Bg3 := Finset.sum_nonneg fun l _ ↦ hBg3Vec0 l
  have hBg3 : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c l),
      |(M.gammaStagePoly l.castSucc 3).eval α| ≤ Bg3 := fun l α hα ↦
    (hBg3Vec l α hα).trans (Finset.single_le_sum (fun i _ ↦ hBg3Vec0 i) (Finset.mem_univ l))
  have haB : ∀ p : Fin s × Fin s, ∃ B : ℝ, 0 ≤ B ∧
      ∀ α ∈ Set.Icc (0 : ℝ) (M.c p.1), |(M.a p.1 p.2).eval α| ≤ B :=
    fun p ↦ exists_poly_bound_Icc (M.a p.1 p.2) (hM.1 p.1)
  choose BaMat hBaMat0 hBaMat using haB
  let Ba : ℝ := ∑ p : Fin s × Fin s, BaMat p
  have hBa_0 : 0 ≤ Ba := Finset.sum_nonneg fun p _ ↦ hBaMat0 p
  have hBa : ∀ i l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c i), |(M.a i l).eval α| ≤ Ba :=
    fun i l α hα ↦
      (hBaMat (i, l) α hα).trans
        (Finset.single_le_sum (fun q _ ↦ hBaMat0 q) (Finset.mem_univ (i, l)))
  have haTB : ∀ p : Fin s × Fin s, ∃ B : ℝ, 0 ≤ B ∧
      ∀ α ∈ Set.Icc (0 : ℝ) (M.c p.1), |(M.aTilde p.1 p.2).eval α| ≤ B :=
    fun p ↦ exists_poly_bound_Icc (M.aTilde p.1 p.2) (hM.1 p.1)
  choose BaTMat hBaTMat0 hBaTMat using haTB
  let BaT : ℝ := ∑ p : Fin s × Fin s, BaTMat p
  have hBaT_0 : 0 ≤ BaT := Finset.sum_nonneg fun p _ ↦ hBaTMat0 p
  have hBaT : ∀ i l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c i), |(M.aTilde i l).eval α| ≤ BaT :=
    fun i l α hα ↦
      (hBaTMat (i, l) α hα).trans
        (Finset.single_le_sum (fun q _ ↦ hBaTMat0 q) (Finset.mem_univ (i, l)))
  have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
  have hyEv : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (k : ℕ), k ≤ N h →
      ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)) :=
    (hSelf.and hMesh).mono fun h ⟨hh, _, ht0rh, _, hbHi⟩ k hk ↦
      orderFour_hy_mono hyCont hh.le ht0rh.1 hbHi (Nat.cast_le.mpr hk)
  let ξ := orderFourXi (r := r) M hM f y a b t0 hab.le hyCont
  let rem := orderFourRem M hM f y a b t0 hab.le hyCont N
  have hPert := M.perturbation_gronwall_bound hM hr.le hf hZero ht0T hN hNh hyEv z hSteps
    (p := 4) (by omega) qErr hqErr ξ rem
    (Filter.Eventually.of_forall fun h k _ ω ↦ orderFourXi_out M hM f y a b t0 hab.le hyCont h k ω)
    (Filter.Eventually.of_forall fun h k _ ω ↦ orderFourXi_pt M hM f y a b t0 hab.le hyCont h k ω)
    (hMesh.mono fun h ⟨_, ht0rh, _, hbHi⟩ hh n hn hyPrev hyCurr i ω hω ↦
      orderFourRem_apply_ge M hM f y a b t0 hab.le hyCont N hh hn ⟨ht0rh.1, hbHi⟩
        hyPrev hyCurr i ω hω)
    (Filter.Eventually.of_forall fun h hh n _ i ω hω ↦
      orderFourXi_apply_castSucc_of_le M hM f y a b t0 hab.le hyCont hh n i ω hω)
    (Filter.Eventually.of_forall fun h hh n _ ω ↦
      orderFourRem_apply_last M hM f y a b t0 hab.le hyCont N hh n ω)
    (by simpa only [ξ, orderFourXi_zero, sub_zero] using hStart)
    (orderFourRem_unif_consistency M hM hOrd4 hf hL2 hfDiff hfLip2 hSol hab hy4 hyCont hK4
      hBg2_0 hBg3_0 hBa_0 hBaT_0 hK2_nn hK3_nn hBg2 hBg3 hBa hBaT hK2 hK3 hN hMesh)
    (orderFourRem_disc_consistency M hM hOrd4 hr hf hL2 hfDiff hfLip2 hSol hab hySmooth hyCont
      hK5 hBg2_0 hBg3_0 hBa_0 hBaT_0 hK2_nn hK3_nn hBg2 hBg3 hBa hBaT hK2 hK3 hN hMesh)
  exact hPert.2

/-- Under uniform stage order $3$ and $\Gamma_4 = 0$ on $[0, 1]$, a TSRK method automatically
satisfies all hypotheses of `HasOrderFourCond`. -/
theorem hasOrderFourCond_of_stageOrderThree (M : TSRKMethod s)
    (hOrd3 : M.HasUniformStageOrderCond 3)
    (hG4 : ∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly 4).eval α = 0) :
    M.HasOrderFourCond := by
  have hOrd2 : M.HasUniformStageOrderCond 2 :=
    M.hasUniformStageOrderCond_mono (by omega : 2 ≤ 3) hOrd3
  have hG3 : ∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly 3).eval α = 0 := (hOrd3 3 (by simp)).1
  have hS3 : ∀ i : Fin s, ∀ β ∈ Set.Icc (0 : ℝ) (M.c i),
      (M.gammaStagePoly i.castSucc 3).eval β = 0 := (hOrd3 3 (by simp)).2
  have hS2 : ∀ i : Fin s, ∀ β ∈ Set.Icc (0 : ℝ) (M.c i),
      (M.gammaStagePoly i.castSucc 2).eval β = 0 := (hOrd2 2 (by simp)).2
  refine ⟨M.hasOrderThreeCond_of_stageOrderTwo hOrd2 hG3, hG4, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · first
    | (intro m α _ β hβ; rw [M.confluentSum1_eq]; refine Finset.sum_eq_zero fun i _ ↦ ?_
       split_ifs with hcm <;> first | rfl | simp [hS3 i β (by rwa [hcm])])
    | (intro m l α _ β _ γ hγ; rw [M.confluentSum2_eq]
       refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
       split_ifs with hij <;> first | rfl | simp [hS2 j γ (by rwa [hij.2])])

/-- **Corollary 3.10**: A zero-stable valid TSRK method with uniform stage order $3$ and
$\Gamma_4(\alpha) = 0$ on $[0, 1]$ achieves uniform convergence of order $4$ for smooth RFDE
solutions with Fréchet-differentiable right-hand side having globally Lipschitz derivative. -/
theorem uniformOrderFour_of_stageOrderThree (M : TSRKMethod s) (hM : M.IsBasicValid)
    (hOrd3 : M.HasUniformStageOrderCond 3)
    (hG4 : ∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly 4).eval α = 0)
    {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L L2 : ℝ} (hf : IsRFDELipschitz f L)
    (hL2 : 0 ≤ L2) (hfDiff : ∀ (t : ℝ) (φ : HistorySpace r E), DifferentiableAt ℝ (f t) φ)
    (hfLip2 : ∀ (t : ℝ) (φ ψ : HistorySpace r E),
      ‖fderiv ℝ (f t) φ - fderiv ℝ (f t) ψ‖ ≤ L2 * ‖φ - ψ‖)
    (hZero : M.IsZeroStable) {a b t0 T : ℝ} (ht0T : t0 ≤ T) {φInit : HistorySpace r E}
    {y : ℝ → E} (hSol : IsRFDESolution f a b φInit y) (hab : a < b)
    (hySmooth : ContDiffOn ℝ 5 y (Set.Icc a b))
    {K5 : ℝ} (hK5 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 5 y (Set.Icc a b) z‖ ≤ K5)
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
    (hStart : (fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ 4)) :
    HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) 4 :=
  M.uniformOrderFour_of_hasOrderFourCond hM (M.hasOrderFourCond_of_stageOrderThree hOrd3 hG4) hr
    hf hL2 hfDiff hfLip2 hZero ht0T hSol hab hySmooth hK5 hN hNh hMesh z hSteps qErr hqErr hStart

end TSRKMethod

end Theorem37

end Papers.arxiv_1704_04619
