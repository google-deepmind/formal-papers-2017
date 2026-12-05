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

public import Papers.arxiv_1704_04619.Convergence
public import Papers.arxiv_1704_04619.OrderConditions

/-!
# Stage-Perturbation Gronwall Stability for Higher-Order TSRK Analysis

Perturbation Gronwall theorem used to establish higher-order output convergence (Theorems 3.6 and
3.7) in Anton Tuzov, *Two-step General Linear Methods for Retarded Functional Differential
Equations* (`arXiv:1704.04619`), proved under standard Lean axioms.

Given a stage-perturbation sequence $\xi^{[n]} \in \overline{\mathcal{C}}$ whose output component
$\xi^{[n], s+1} = 0$ and $(s+2)$-nd component $\xi^{[n], s+2} = 0$ vanish identically, setting
$w^{[n]} := q^{[n]} - \xi^{[n]}$ leaves the output error unchanged ($w^{[n], s+1} = q^{[n], s+1}$).
If the modified residual $\mathrm{rem}^{[n]}$ satisfies $\max_{1 \le n \le N} \vvvert
\mathrm{rem}^{[n]} \vvvert = O(h^{p-1})$ and $\max_{1 \le n \le N-1} \|\mathrm{rem}^{[n], s+1}(0)\|
= O(h^p)$, and $\vvvert w^{[0]} \vvvert = O(h^p)$, discrete Gronwall stability yields uniform
convergence $\max_{1 \le n \le N} \|q^{[n], s+1}\|_{\mathcal{C}} = O(h^p)$ even when stage errors
$q^{[n], i}$ ($i \le s$) only converge at lower order.

## Main declarations

- `TSRKMethod.perturbation_gronwall_bound`: discrete Gronwall output convergence theorem for
  stage-perturbed errors $w^{[n]} = q^{[n]} - \xi^{[n]}$ with vanishing $(s+1)$-st and $(s+2)$-nd
  components.
-/

@[expose] public section

namespace Papers.arxiv_1704_04619

open Asymptotics Filter
open scoped Matrix.Norms.Operator NNReal

section PerturbationGronwall

variable {s : ℕ}

private lemma exists_one_le_power_bound_pert {M : TSRKMethod s} (hZero : M.IsZeroStable) :
    ∃ C1 : ℝ, 1 ≤ C1 ∧ ∀ k : ℕ, 1 ≤ k → ‖(M.matM 0 0) ^ k‖ ≤ C1 := by
  obtain ⟨C, _, hPow⟩ := hZero
  exact ⟨max C 1, le_max_right _ _, fun k hk ↦ (hPow k hk).trans (le_max_left _ _)⟩

private lemma sum_range_shift_le_Icc_pert {k m : ℕ} (hkm : k ≤ m) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) :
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

private lemma stage_perturbation_step_rec (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E}
    {y : ℝ → E} {t0 h : ℝ} (hr : 0 ≤ r) (hh : 0 < h)
    {N : ℕ}
    (hy : ∀ k ≤ N, ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
    (z : ℕ → StageHistorySpace s r E)
    (hSteps : ∀ k < N, M.IsTSRKStepMatrix hM f (t0 + (k : ℝ) * h) h hh.le (z k) (z (k + 1)))
    (ξ : ℕ → StageHistorySpace s r E)
    (hξ_out : ∀ k ≤ N, ∀ ω : Set.Icc (-r) 0, ξ k ω (Fin.last s).castSucc = 0)
    (hξ_pt : ∀ k ≤ N, ∀ ω : Set.Icc (-r) 0, ξ k ω (Fin.last (s + 1)) = 0)
    (rem : ℕ → StageHistorySpace s r E)
    (hRem_ge : ∀ (n : ℕ) (hn : n < N) (i : Fin (s + 1)) (ω : Set.Icc (-r) 0),
      -M.cExt i * h ≤ ω.1 →
      let ZPrev := exactStageSeq M hM y t0 h hh.le n (hy n hn.le)
      let ZCurr := exactStageSeq M hM y t0 h hh.le (n + 1) (hy (n + 1) hn)
      let dCurr := localDefect M hM f y t0 h hh.le n (hy n hn.le) (hy (n + 1) hn)
      let corrPrev := M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent ZPrev) -
        M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (ZPrev - ξ n))
      let corrCurr := M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent ZCurr) -
        M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (ZCurr - ξ (n + 1)))
      (h • matVecMul (M.matATilde h ω.1) corrPrev +
        h • matVecMul (M.matA h ω.1) corrCurr +
        h • dCurr ω - ξ (n + 1) ω) i.castSucc = (h • rem (n + 1) ω) i.castSucc)
    (hRem_lt : ∀ (n : ℕ) (_hn : n < N) (i : Fin (s + 1)) (ω : Set.Icc (-r) 0),
      ω.1 ≤ -M.cExt i * h →
      ξ (n + 1) ω i.castSucc = 0)
    (hRem_last : ∀ (n : ℕ) (_hn : n < N) (ω : Set.Icc (-r) 0),
      rem (n + 1) ω (Fin.last (s + 1)) = 0) :
    let h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
    let Z : ∀ k ≤ N, StageHistorySpace s r E :=
      fun k hk ↦ exactStageSeq M hM y t0 h hh.le k (hy k hk)
    let w : ∀ k ≤ N, StageHistorySpace s r E := fun k hk ↦ globalError (Z k hk) (z k) - ξ k
    (∀ (n : ℕ) (hn : n < N) (ω : Set.Icc (-r) 0),
      let dPhiTildePrev :=
        M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (Z n hn.le - ξ n)) -
        M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (z n))
      let dPhiTildeCurr :=
        M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (Z (n + 1) hn - ξ (n + 1))) -
        M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (z (n + 1)))
      let rhs := matVecMul (M.matM h ω.1) (w n hn.le ⟨0, h0r⟩) +
        h • matVecMul (M.matATilde h ω.1) dPhiTildePrev +
        h • matVecMul (M.matA h ω.1) dPhiTildeCurr +
        h • rem (n + 1) ω
      (∀ i : Fin (s + 1), -M.cExt i * h ≤ ω.1 → w (n + 1) hn ω i.castSucc = rhs i.castSucc) ∧
        w (n + 1) hn ω (Fin.last (s + 1)) = rhs (Fin.last (s + 1))) ∧
    (∀ (n : ℕ) (hn : n < N) (i : Fin (s + 1)) (ω : Set.Icc (-r) 0)
      (hω : ω.1 ≤ -M.cExt i * h),
      w (n + 1) hn ω i.castSucc =
        w n hn.le ⟨ω.1 + M.cExt i * h,
          ⟨by have := mul_nonneg (M.cExt_nonneg hM i) hh.le; linarith [ω.2.1],
           by linarith [hω]⟩⟩ (Fin.last s).castSucc) := by
  intro h0r Z w
  refine ⟨?_, ?_⟩
  · intro n hn ω dPhiTildePrev dPhiTildeCurr rhs
    have hStep := M.globalError_step_eq hM hh n (hyPrev := hy n hn.le)
      (hyCurr := hy (n + 1) hn) (hSteps n hn) ω
    have hw0_eq : w n hn.le ⟨0, h0r⟩ = globalError (Z n hn.le) (z n) ⟨0, h0r⟩ - ξ n ⟨0, h0r⟩ :=
      rfl
    have hMξ : matVecMul (M.matM h ω.1) (ξ n ⟨0, h0r⟩) = 0 := by
      ext idx
      refine Fin.lastCases ?_ (fun i ↦ ?_) idx
      · rw [M.matVecMul_matM_last, hξ_out n hn.le ⟨0, h0r⟩, Pi.zero_apply]
      · rw [M.matVecMul_matM_castSucc, hξ_pt n hn.le ⟨0, h0r⟩,
          hξ_out n hn.le ⟨0, h0r⟩, smul_zero, smul_zero, add_zero, Pi.zero_apply]
    have hMsub : matVecMul (M.matM h ω.1) (w n hn.le ⟨0, h0r⟩) =
        matVecMul (M.matM h ω.1) (globalError (Z n hn.le) (z n) ⟨0, h0r⟩) := by
      rw [hw0_eq]
      have hlin : matVecMul (M.matM h ω.1)
          (globalError (Z n hn.le) (z n) ⟨0, h0r⟩ - ξ n ⟨0, h0r⟩) =
          matVecMul (M.matM h ω.1) (globalError (Z n hn.le) (z n) ⟨0, h0r⟩) -
            matVecMul (M.matM h ω.1) (ξ n ⟨0, h0r⟩) := by
        ext idx; simp [matVecMul_apply, smul_sub, Finset.sum_sub_distrib]
      rw [hlin, hMξ, sub_zero]
    have hsplitPrev :
        (M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (Z n hn.le)) -
          M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (z n))) =
        (M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (Z n hn.le)) -
          M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (Z n hn.le - ξ n))) +
          dPhiTildePrev := by
      dsimp only [dPhiTildePrev]; abel
    have hsplitCurr :
        (M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (Z (n + 1) hn)) -
          M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (z (n + 1)))) =
        (M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (Z (n + 1) hn)) -
          M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (Z (n + 1) hn - ξ (n + 1)))) +
          dPhiTildeCurr := by
      dsimp only [dPhiTildeCurr]; abel
    constructor
    · intro i hω
      have hq := hStep.1 i hω
      have hrem := hRem_ge n hn i ω hω
      dsimp only at hq hrem
      have hq_sub :
          (globalError (Z (n + 1) hn) (z (n + 1)) ω) i.castSucc =
            (matVecMul (M.matM h ω.1) (globalError (Z n hn.le) (z n) ⟨0, h0r⟩) +
              h • matVecMul (M.matATilde h ω.1)
                (M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (Z n hn.le)) -
                  M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (z n))) +
              h • matVecMul (M.matA h ω.1)
                (M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (Z (n + 1) hn)) -
                  M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (z (n + 1)))) +
              h • localDefect M hM f y t0 h hh.le n (hy n hn.le) (hy (n + 1) hn) ω)
              i.castSucc := by
        convert hq using 3
      change (globalError (Z (n + 1) hn) (z (n + 1)) ω - ξ (n + 1) ω) i.castSucc = rhs i.castSucc
      rw [Pi.sub_apply, hq_sub]
      dsimp only [rhs]
      rw [hMsub, hsplitPrev, hsplitCurr, matVecMul_add, matVecMul_add, smul_add, smul_add]
      have hrem_rw :
          (h • matVecMul (M.matATilde h ω.1)
              (M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (Z n hn.le)) -
                M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (Z n hn.le - ξ n))) +
            h • matVecMul (M.matA h ω.1)
              (M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (Z (n + 1) hn)) -
                M.stageRHS f (t0 + (n : ℝ) * h + h) h
                  (stageComponent (Z (n + 1) hn - ξ (n + 1)))) +
            h • localDefect M hM f y t0 h hh.le n (hy n hn.le) (hy (n + 1) hn) ω) i.castSucc -
            ξ (n + 1) ω i.castSucc =
          (h • rem (n + 1) ω) i.castSucc := by
        simpa only [Pi.add_apply, Pi.sub_apply] using hrem
      simp only [Pi.add_apply]
      rw [← hrem_rw]
      simp only [Pi.add_apply]
      abel
    · have hq := hStep.2
      change (globalError (Z (n + 1) hn) (z (n + 1)) ω - ξ (n + 1) ω) (Fin.last (s + 1)) =
        rhs (Fin.last (s + 1))
      rw [Pi.sub_apply, hq, hξ_pt (n + 1) hn ω, sub_zero]
      dsimp only [rhs]
      simp only [Pi.add_apply, Pi.smul_apply, M.matVecMul_matM_last,
        M.matVecMul_matATilde_last, M.matVecMul_matA_last, localDefect_apply,
        localDefectFun_apply_last, hRem_last n hn ω, smul_zero, add_zero]
      rw [hw0_eq, Pi.sub_apply, hξ_out n hn.le ⟨0, h0r⟩, sub_zero]
  · intro n hn i ω hω
    have hext := M.globalError_step_extended_eq hM hh.le n (hyPrev := hy n hn.le)
      (hyCurr := hy (n + 1) hn) (hSteps n hn) i ω hω
    dsimp only at hext
    have hmem : ω.1 + M.cExt i * h ∈ Set.Icc (-r) 0 :=
      ⟨by have := mul_nonneg (M.cExt_nonneg hM i) hh.le; linarith [ω.2.1], by linarith [hω]⟩
    have hext_sub :
        (globalError (Z (n + 1) hn) (z (n + 1)) ω) i.castSucc =
          (globalError (Z n hn.le) (z n) ⟨ω.1 + M.cExt i * h, hmem⟩) (Fin.last s).castSucc := by
      convert hext using 2
    change (globalError (Z (n + 1) hn) (z (n + 1)) ω - ξ (n + 1) ω) i.castSucc =
      (globalError (Z n hn.le) (z n) ⟨ω.1 + M.cExt i * h, hmem⟩ -
        ξ n ⟨ω.1 + M.cExt i * h, hmem⟩) (Fin.last s).castSucc
    rw [Pi.sub_apply, Pi.sub_apply, hext_sub, hRem_lt n hn i ω hω,
      hξ_out n hn.le ⟨ω.1 + M.cExt i * h, hmem⟩, sub_zero]

private lemma stage_perturbation_zero_unrolled (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E}
    {y : ℝ → E} {t0 h : ℝ} (hr : 0 ≤ r) (hh : 0 < h)
    {N : ℕ}
    (hy : ∀ k ≤ N, ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
    (z : ℕ → StageHistorySpace s r E)
    (hSteps : ∀ k < N, M.IsTSRKStepMatrix hM f (t0 + (k : ℝ) * h) h hh.le (z k) (z (k + 1)))
    (ξ : ℕ → StageHistorySpace s r E)
    (hξ_out : ∀ k ≤ N, ∀ ω : Set.Icc (-r) 0, ξ k ω (Fin.last s).castSucc = 0)
    (hξ_pt : ∀ k ≤ N, ∀ ω : Set.Icc (-r) 0, ξ k ω (Fin.last (s + 1)) = 0)
    (rem : ℕ → StageHistorySpace s r E)
    (hRem_ge : ∀ (n : ℕ) (hn : n < N) (i : Fin (s + 1)) (ω : Set.Icc (-r) 0),
      -M.cExt i * h ≤ ω.1 →
      let ZPrev := exactStageSeq M hM y t0 h hh.le n (hy n hn.le)
      let ZCurr := exactStageSeq M hM y t0 h hh.le (n + 1) (hy (n + 1) hn)
      let dCurr := localDefect M hM f y t0 h hh.le n (hy n hn.le) (hy (n + 1) hn)
      let corrPrev := M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent ZPrev) -
        M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (ZPrev - ξ n))
      let corrCurr := M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent ZCurr) -
        M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (ZCurr - ξ (n + 1)))
      (h • matVecMul (M.matATilde h ω.1) corrPrev +
        h • matVecMul (M.matA h ω.1) corrCurr +
        h • dCurr ω - ξ (n + 1) ω) i.castSucc = (h • rem (n + 1) ω) i.castSucc)
    (hRem_lt : ∀ (n : ℕ) (_hn : n < N) (i : Fin (s + 1)) (ω : Set.Icc (-r) 0),
      ω.1 ≤ -M.cExt i * h →
      ξ (n + 1) ω i.castSucc = 0)
    (hRem_last : ∀ (n : ℕ) (_hn : n < N) (ω : Set.Icc (-r) 0),
      rem (n + 1) ω (Fin.last (s + 1)) = 0)
    (m : ℕ) (hm : m ≤ N) :
    let h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
    let Z : ∀ k ≤ N, StageHistorySpace s r E :=
      fun k hk ↦ exactStageSeq M hM y t0 h hh.le k (hy k hk)
    let w : ∀ k ≤ N, StageHistorySpace s r E := fun k hk ↦ globalError (Z k hk) (z k) - ξ k
    let dPhiTilde : ∀ k ≤ N, Fin (s + 2) → E := fun k hk ↦
      M.stageRHS f (t0 + (k : ℝ) * h) h (stageComponent (Z k hk - ξ k)) -
      M.stageRHS f (t0 + (k : ℝ) * h) h (stageComponent (z k))
    let M0 := M.matM 0 0
    w m hm ⟨0, h0r⟩ =
      matVecMul (M0 ^ m) (w 0 (Nat.zero_le N) ⟨0, h0r⟩) +
        h • ∑ l ∈ Finset.range m,
          (if hl : l < m then
            matVecMul (M0 ^ (m - 1 - l) * M.matATilde h 0) (dPhiTilde l (hl.le.trans hm)) +
            matVecMul (M0 ^ (m - 1 - l) * M.matA h 0) (dPhiTilde (l + 1) (hl.trans_le hm)) +
            matVecMul (M0 ^ (m - 1 - l)) (rem (l + 1) ⟨0, h0r⟩)
          else 0) := by
  intro h0r Z w dPhiTilde M0
  have hrec := (stage_perturbation_step_rec M hM hr hh hy z hSteps ξ hξ_out hξ_pt rem
    hRem_ge hRem_lt hRem_last).1
  have hmatVecMul_sum : ∀ (A : Matrix (Fin (s + 2)) (Fin (s + 2)) ℝ)
      (g : ℕ → Fin (s + 2) → E) (S : Finset ℕ),
      matVecMul A (∑ l ∈ S, g l) = ∑ l ∈ S, matVecMul A (g l) := by
    intro A g S
    induction S using Finset.induction with
    | empty => simp only [Finset.sum_empty]; ext idx; simp [matVecMul_apply]
    | insert a s ha ih => simp [Finset.sum_insert ha, matVecMul_add, ih]
  induction m with
  | zero => simp [matVecMul_one]
  | succ m ih =>
    have hmN : m ≤ N := by omega
    have hmLt : m < N := by omega
    have hpt0 := hrec m hmLt ⟨0, h0r⟩
    have hstep_m : w (m + 1) hm ⟨0, h0r⟩ =
        matVecMul M0 (w m hmN ⟨0, h0r⟩) +
          h • matVecMul (M.matATilde h 0) (dPhiTilde m hmN) +
          h • matVecMul (M.matA h 0) (dPhiTilde (m + 1) hm) +
          h • rem (m + 1) ⟨0, h0r⟩ := by
      ext idx
      have hmt : t0 + ((m + 1 : ℕ) : ℝ) * h = t0 + (m : ℝ) * h + h := by push_cast; ring
      refine Fin.lastCases ?_ (fun i ↦ ?_) idx
      · simpa only [M0, M.matM_zero_independent hM hh.le, dPhiTilde, hmt] using hpt0.2
      · have hge : -M.cExt i * h ≤ 0 := by
          have := mul_nonneg (M.cExt_nonneg hM i) hh.le
          linarith
        simpa only [M0, M.matM_zero_independent hM hh.le, dPhiTilde, hmt] using hpt0.1 i hge
    have hih := ih hmN
    rw [hstep_m, hih, matVecMul_add, matVecMul_smul, ← matVecMul_mul, ← pow_succ',
      Finset.sum_range_succ, hmatVecMul_sum]
    simp only [Nat.lt_succ_self, ↓reduceDIte, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mul, matVecMul_one]
    have hsum : (∑ l ∈ Finset.range m,
        matVecMul M0
          (if hl : l < m then
            matVecMul (M0 ^ (m - 1 - l) * M.matATilde h 0) (dPhiTilde l (hl.le.trans hmN)) +
            matVecMul (M0 ^ (m - 1 - l) * M.matA h 0) (dPhiTilde (l + 1) (hl.trans_le hmN)) +
            matVecMul (M0 ^ (m - 1 - l)) (rem (l + 1) ⟨0, h0r⟩)
          else 0)) =
        ∑ l ∈ Finset.range m,
          (if hl : l < m + 1 then
            matVecMul (M0 ^ (m - l) * M.matATilde h 0) (dPhiTilde l (hl.le.trans hm)) +
            matVecMul (M0 ^ (m - l) * M.matA h 0) (dPhiTilde (l + 1) (hl.trans_le hm)) +
            matVecMul (M0 ^ (m - l)) (rem (l + 1) ⟨0, h0r⟩)
          else 0) := by
      refine Finset.sum_congr rfl fun l hl_mem ↦ ?_
      have hlm : l < m := Finset.mem_range.mp hl_mem
      have hlm1 : l < m + 1 := Nat.lt_succ_of_lt hlm
      simp only [hlm, hlm1, ↓reduceDIte]
      have hexp : m - l = (m - 1 - l) + 1 := by omega
      rw [hexp, pow_succ']
      simp only [matVecMul_add, matVecMul_mul]
    rw [hsum]
    simp only [smul_add]
    abel

private lemma norm_stage_perturbation_zero_output_le (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E}
    {L : ℝ} (hf : IsRFDELipschitz f L) {C : ℝ} (hC1 : 1 ≤ C)
    (hPow : ∀ k : ℕ, 1 ≤ k → ‖(M.matM 0 0) ^ k‖ ≤ C)
    {y : ℝ → E} {t0 h : ℝ} (hr : 0 ≤ r) (hh : 0 < h)
    {N : ℕ}
    (hy : ∀ k ≤ N, ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
    (z : ℕ → StageHistorySpace s r E)
    (hSteps : ∀ k < N, M.IsTSRKStepMatrix hM f (t0 + (k : ℝ) * h) h hh.le (z k) (z (k + 1)))
    (ξ : ℕ → StageHistorySpace s r E)
    (hξ_out : ∀ k ≤ N, ∀ ω : Set.Icc (-r) 0, ξ k ω (Fin.last s).castSucc = 0)
    (hξ_pt : ∀ k ≤ N, ∀ ω : Set.Icc (-r) 0, ξ k ω (Fin.last (s + 1)) = 0)
    (rem : ℕ → StageHistorySpace s r E)
    (hRem_ge : ∀ (n : ℕ) (hn : n < N) (i : Fin (s + 1)) (ω : Set.Icc (-r) 0),
      -M.cExt i * h ≤ ω.1 →
      let ZPrev := exactStageSeq M hM y t0 h hh.le n (hy n hn.le)
      let ZCurr := exactStageSeq M hM y t0 h hh.le (n + 1) (hy (n + 1) hn)
      let dCurr := localDefect M hM f y t0 h hh.le n (hy n hn.le) (hy (n + 1) hn)
      let corrPrev := M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent ZPrev) -
        M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (ZPrev - ξ n))
      let corrCurr := M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent ZCurr) -
        M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (ZCurr - ξ (n + 1)))
      (h • matVecMul (M.matATilde h ω.1) corrPrev +
        h • matVecMul (M.matA h ω.1) corrCurr +
        h • dCurr ω - ξ (n + 1) ω) i.castSucc = (h • rem (n + 1) ω) i.castSucc)
    (hRem_lt : ∀ (n : ℕ) (_hn : n < N) (i : Fin (s + 1)) (ω : Set.Icc (-r) 0),
      ω.1 ≤ -M.cExt i * h →
      ξ (n + 1) ω i.castSucc = 0)
    (hRem_last : ∀ (n : ℕ) (_hn : n < N) (ω : Set.Icc (-r) 0),
      rem (n + 1) ω (Fin.last (s + 1)) = 0)
    (m : ℕ) (hm : m ≤ N) :
    let h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
    let Z : ∀ k ≤ N, StageHistorySpace s r E :=
      fun k hk ↦ exactStageSeq M hM y t0 h hh.le k (hy k hk)
    let w : ∀ k ≤ N, StageHistorySpace s r E := fun k hk ↦ globalError (Z k hk) (z k) - ξ k
    ‖w m hm ⟨0, h0r⟩‖ ≤
      C * ‖w 0 (Nat.zero_le N) ⟨0, h0r⟩‖ +
        h * (C * L) * ‖M.matATilde h 0‖ * ∑ l ∈ Finset.range m,
          (if hl : l < m then ‖w l (hl.le.trans hm)‖ else 0) +
        h * (C * L) * ‖M.matA h 0‖ * ∑ l ∈ Finset.range m,
          (if hl : l < m then ‖w (l + 1) (hl.trans_le hm)‖ else 0) +
        h * C * ∑ l ∈ Finset.range (m - 1),
          (if _hl : l < m then ‖rem (l + 1) ⟨0, h0r⟩ (Fin.last s).castSucc‖ else 0) +
        (if _hm0 : 0 < m then h * ‖rem m ⟨0, h0r⟩‖ else 0) := by
  intro h0r Z w
  have hPowAll : ∀ k : ℕ, ‖(M.matM 0 0) ^ k‖ ≤ C := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero]
      exact (le_trans (by simp) hC1)
    · exact hPow k hk
  have hunroll := stage_perturbation_zero_unrolled M hM hr hh hy z hSteps ξ hξ_out hξ_pt rem
    hRem_ge hRem_lt hRem_last m hm
  dsimp only at hunroll
  rw [hunroll]
  have hterm0 : ‖matVecMul ((M.matM 0 0) ^ m) (w 0 (Nat.zero_le N) ⟨0, h0r⟩)‖ ≤
      C * ‖w 0 (Nat.zero_le N) ⟨0, h0r⟩‖ :=
    (norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right (hPowAll m) (norm_nonneg _))
  have hLipW : ∀ (k : ℕ) (hk : k ≤ N),
      ‖M.stageRHS f (t0 + (k : ℝ) * h) h (stageComponent (Z k hk - ξ k)) -
        M.stageRHS f (t0 + (k : ℝ) * h) h (stageComponent (z k))‖ ≤ L * ‖w k hk‖ := by
    intro k hk
    have hweq : (Z k hk - ξ k) - z k = w k hk := by
      dsimp only [w, globalError_def]
      abel
    simpa only [hweq] using M.norm_stageRHS_sub_le hf (t0 + (k : ℝ) * h) h (Z k hk - ξ k) (z k)
  have hsum_le : ‖∑ l ∈ Finset.range m,
      (if hl : l < m then
        matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
          (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l (hl.le.trans hm) - ξ l)) -
            M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l))) +
        matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
          (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h
            (stageComponent (Z (l + 1) (hl.trans_le hm) - ξ (l + 1))) -
            M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))) +
        matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (rem (l + 1) ⟨0, h0r⟩)
      else 0)‖ ≤
      (C * L) * ‖M.matATilde h 0‖ * ∑ l ∈ Finset.range m,
        (if hl : l < m then ‖w l (hl.le.trans hm)‖ else 0) +
      (C * L) * ‖M.matA h 0‖ * ∑ l ∈ Finset.range m,
        (if hl : l < m then ‖w (l + 1) (hl.trans_le hm)‖ else 0) +
      C * ∑ l ∈ Finset.range (m - 1),
        (if hl : l < m then ‖rem (l + 1) ⟨0, h0r⟩ (Fin.last s).castSucc‖ else 0) +
      (if hm0 : 0 < m then ‖rem m ⟨0, h0r⟩‖ else 0) := by
    have hD_split : (∑ l ∈ Finset.range m,
        (if hl : l < m then ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (rem (l + 1) ⟨0, h0r⟩)‖
          else 0)) ≤
        C * ∑ l ∈ Finset.range (m - 1),
          (if hl : l < m then ‖rem (l + 1) ⟨0, h0r⟩ (Fin.last s).castSucc‖ else 0) +
        (if hm0 : 0 < m then ‖rem m ⟨0, h0r⟩‖ else 0) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
        rw [Finset.sum_range_succ]
        have hksub : k + 1 - 1 = k := by omega
        simp only [hksub, Nat.lt_succ_self, ↓reduceDIte, Nat.sub_self, pow_zero, matVecMul_one,
          Nat.succ_pos]
        refine add_le_add ?_ le_rfl
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l hl_mem ↦ ?_
        have hlk : l < k := Finset.mem_range.mp hl_mem
        have hlk1 : l < k + 1 := Nat.lt_succ_of_lt hlk
        simp only [hlk1, ↓reduceDIte]
        have hpow_pos : 1 ≤ k - l := by omega
        have hlN : l < N := by omega
        have hbound := M.norm_matVecMul_matM_zero_pow_le hpow_pos (hRem_last l hlN ⟨0, h0r⟩)
        exact hbound.trans (mul_le_mul_of_nonneg_right (hPow (k - l) hpow_pos) (norm_nonneg _))
    have hsplit : (∑ l ∈ Finset.range m,
        ‖if hl : l < m then
          matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
            (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l (hl.le.trans hm) - ξ l)) -
              M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l))) +
          matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
            (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h
              (stageComponent (Z (l + 1) (hl.trans_le hm) - ξ (l + 1))) -
              M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))) +
          matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (rem (l + 1) ⟨0, h0r⟩)
        else 0‖) =
        ∑ l ∈ Finset.range m,
          (if hl : l < m then
            ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
              (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l (hl.le.trans hm) - ξ l)) -
                M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l))) +
            matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
              (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h
                (stageComponent (Z (l + 1) (hl.trans_le hm) - ξ (l + 1))) -
                M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))) +
            matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (rem (l + 1) ⟨0, h0r⟩)‖
          else 0) := by
      refine Finset.sum_congr rfl fun l hl_mem ↦ ?_
      have hlm : l < m := Finset.mem_range.mp hl_mem
      simp [hlm]
    have hAB_sum : (∑ l ∈ Finset.range m,
        (if hl : l < m then
          ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
            (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l (hl.le.trans hm) - ξ l)) -
              M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l))) +
          matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
            (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h
              (stageComponent (Z (l + 1) (hl.trans_le hm) - ξ (l + 1))) -
              M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))) +
          matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (rem (l + 1) ⟨0, h0r⟩)‖
        else 0)) ≤
        (C * L) * ‖M.matATilde h 0‖ * ∑ l ∈ Finset.range m,
          (if hl : l < m then ‖w l (hl.le.trans hm)‖ else 0) +
        (C * L) * ‖M.matA h 0‖ * ∑ l ∈ Finset.range m,
          (if hl : l < m then ‖w (l + 1) (hl.trans_le hm)‖ else 0) +
        ∑ l ∈ Finset.range m,
          (if hl : l < m then ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (rem (l + 1) ⟨0, h0r⟩)‖
            else 0) := by
      have hterm : ∀ l ∈ Finset.range m,
          (if hl : l < m then
            ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
              (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l (hl.le.trans hm) - ξ l)) -
                M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l))) +
            matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
              (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h
                (stageComponent (Z (l + 1) (hl.trans_le hm) - ξ (l + 1))) -
                M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))) +
            matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (rem (l + 1) ⟨0, h0r⟩)‖
          else 0) ≤
          ((C * L) * ‖M.matATilde h 0‖ * (if hl : l < m then ‖w l (hl.le.trans hm)‖ else 0) +
           (C * L) * ‖M.matA h 0‖ * (if hl : l < m then ‖w (l + 1) (hl.trans_le hm)‖ else 0) +
           (if hl : l < m then ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (rem (l + 1) ⟨0, h0r⟩)‖
              else 0)) := by
        intro l hl_mem
        have hlm : l < m := Finset.mem_range.mp hl_mem
        simp only [hlm, ↓reduceDIte]
        have ha : ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
            (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l (hlm.le.trans hm) - ξ l)) -
              M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l)))‖ ≤
            (C * L) * ‖M.matATilde h 0‖ * ‖w l (hlm.le.trans hm)‖ := by
          refine (norm_matVecMul_le _ _).trans ?_
          have hnorm := (Matrix.linfty_opNorm_mul ((M.matM 0 0) ^ (m - 1 - l))
            (M.matATilde h 0)).trans (mul_le_mul_of_nonneg_right (hPowAll _) (norm_nonneg _))
          have hlip := hLipW l (hlm.le.trans hm)
          calc
            _ ≤ (C * ‖M.matATilde h 0‖) * (L * ‖w l (hlm.le.trans hm)‖) :=
                  mul_le_mul hnorm hlip (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))
            _ = (C * L) * ‖M.matATilde h 0‖ * ‖w l (hlm.le.trans hm)‖ := by ring
        have hb : ‖matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
            (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h
              (stageComponent (Z (l + 1) (hlm.trans_le hm) - ξ (l + 1))) -
              M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1))))‖ ≤
            (C * L) * ‖M.matA h 0‖ * ‖w (l + 1) (hlm.trans_le hm)‖ := by
          refine (norm_matVecMul_le _ _).trans ?_
          have hnorm := (Matrix.linfty_opNorm_mul ((M.matM 0 0) ^ (m - 1 - l))
            (M.matA h 0)).trans (mul_le_mul_of_nonneg_right (hPowAll _) (norm_nonneg _))
          have hlip :
              ‖M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h
                  (stageComponent (Z (l + 1) (hlm.trans_le hm) - ξ (l + 1))) -
                M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))‖ ≤
                L * ‖w (l + 1) (hlm.trans_le hm)‖ := by
            have hmt : t0 + ((l + 1 : ℕ) : ℝ) * h = t0 + ((l + 1 : ℕ) : ℝ) * h := rfl
            exact hLipW (l + 1) (hlm.trans_le hm)
          calc
            _ ≤ (C * ‖M.matA h 0‖) * (L * ‖w (l + 1) (hlm.trans_le hm)‖) :=
                  mul_le_mul hnorm hlip (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))
            _ = (C * L) * ‖M.matA h 0‖ * ‖w (l + 1) (hlm.trans_le hm)‖ := by ring
        have htri := norm_add_le
          (matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
            (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l (hlm.le.trans hm) - ξ l)) -
              M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l))) +
           matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
            (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h
              (stageComponent (Z (l + 1) (hlm.trans_le hm) - ξ (l + 1))) -
              M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))))
          (matVecMul ((M.matM 0 0) ^ (m - 1 - l)) (rem (l + 1) ⟨0, h0r⟩))
        have htri2 := norm_add_le
          (matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matATilde h 0)
            (M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (Z l (hlm.le.trans hm) - ξ l)) -
              M.stageRHS f (t0 + (l : ℝ) * h) h (stageComponent (z l))))
          (matVecMul ((M.matM 0 0) ^ (m - 1 - l) * M.matA h 0)
            (M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h
              (stageComponent (Z (l + 1) (hlm.trans_le hm) - ξ (l + 1))) -
              M.stageRHS f (t0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z (l + 1)))))
        linarith
      calc
        _ ≤ ∑ l ∈ Finset.range m, _ := Finset.sum_le_sum hterm
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (by rw [hsplit]; linarith [hAB_sum, hD_split])
  calc
    ‖matVecMul ((M.matM 0 0) ^ m) (w 0 (Nat.zero_le N) ⟨0, h0r⟩) + h • ∑ l ∈ Finset.range m, _‖
        ≤ ‖matVecMul ((M.matM 0 0) ^ m) (w 0 (Nat.zero_le N) ⟨0, h0r⟩)‖ +
          ‖h • ∑ l ∈ Finset.range m, _‖ := norm_add_le _ _
    _ = ‖matVecMul ((M.matM 0 0) ^ m) (w 0 (Nat.zero_le N) ⟨0, h0r⟩)‖ +
          h * ‖∑ l ∈ Finset.range m, _‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le]
    _ ≤ C * ‖w 0 (Nat.zero_le N) ⟨0, h0r⟩‖ +
        h * ((C * L) * ‖M.matATilde h 0‖ *
            ∑ l ∈ Finset.range m, (if hl : l < m then ‖w l (hl.le.trans hm)‖ else 0) +
          (C * L) * ‖M.matA h 0‖ *
            ∑ l ∈ Finset.range m, (if hl : l < m then ‖w (l + 1) (hl.trans_le hm)‖ else 0) +
          C * ∑ l ∈ Finset.range (m - 1),
            (if hl : l < m then ‖rem (l + 1) ⟨0, h0r⟩ (Fin.last s).castSucc‖ else 0) +
          (if hm0 : 0 < m then ‖rem m ⟨0, h0r⟩‖ else 0)) :=
      add_le_add hterm0 (mul_le_mul_of_nonneg_left hsum_le hh.le)
    _ = _ := by
      split_ifs <;> ring

private lemma norm_stage_perturbation_apply_le (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E}
    {L : ℝ} (hf : IsRFDELipschitz f L) {y : ℝ → E} {t0 h : ℝ} (hr : 0 ≤ r) (hh : 0 < h)
    {N : ℕ}
    (hy : ∀ k ≤ N, ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
    (z : ℕ → StageHistorySpace s r E)
    (hSteps : ∀ k < N, M.IsTSRKStepMatrix hM f (t0 + (k : ℝ) * h) h hh.le (z k) (z (k + 1)))
    (ξ : ℕ → StageHistorySpace s r E)
    (hξ_out : ∀ k ≤ N, ∀ ω : Set.Icc (-r) 0, ξ k ω (Fin.last s).castSucc = 0)
    (hξ_pt : ∀ k ≤ N, ∀ ω : Set.Icc (-r) 0, ξ k ω (Fin.last (s + 1)) = 0)
    (rem : ℕ → StageHistorySpace s r E)
    (hRem_ge : ∀ (n : ℕ) (hn : n < N) (i : Fin (s + 1)) (ω : Set.Icc (-r) 0),
      -M.cExt i * h ≤ ω.1 →
      let ZPrev := exactStageSeq M hM y t0 h hh.le n (hy n hn.le)
      let ZCurr := exactStageSeq M hM y t0 h hh.le (n + 1) (hy (n + 1) hn)
      let dCurr := localDefect M hM f y t0 h hh.le n (hy n hn.le) (hy (n + 1) hn)
      let corrPrev := M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent ZPrev) -
        M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (ZPrev - ξ n))
      let corrCurr := M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent ZCurr) -
        M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (ZCurr - ξ (n + 1)))
      (h • matVecMul (M.matATilde h ω.1) corrPrev +
        h • matVecMul (M.matA h ω.1) corrCurr +
        h • dCurr ω - ξ (n + 1) ω) i.castSucc = (h • rem (n + 1) ω) i.castSucc)
    (hRem_lt : ∀ (n : ℕ) (_hn : n < N) (i : Fin (s + 1)) (ω : Set.Icc (-r) 0),
      ω.1 ≤ -M.cExt i * h →
      ξ (n + 1) ω i.castSucc = 0)
    (hRem_last : ∀ (n : ℕ) (_hn : n < N) (ω : Set.Icc (-r) 0),
      rem (n + 1) ω (Fin.last (s + 1)) = 0)
    (n : ℕ) (hn : n < N) (ω : Set.Icc (-r) 0) :
    let h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
    let Z : ∀ k ≤ N, StageHistorySpace s r E :=
      fun k hk ↦ exactStageSeq M hM y t0 h hh.le k (hy k hk)
    let w : ∀ k ≤ N, StageHistorySpace s r E := fun k hk ↦ globalError (Z k hk) (z k) - ξ k
    ‖w (n + 1) hn ω‖ ≤
      max ‖w n hn.le‖
        (‖M.matM h ω.1‖ * ‖w n hn.le ⟨0, h0r⟩‖ +
          h * ‖M.matATilde h ω.1‖ * (L * ‖w n hn.le‖) +
          h * ‖M.matA h ω.1‖ * (L * ‖w (n + 1) hn‖) +
          h * ‖rem (n + 1) ω‖) := by
  intro h0r Z w
  have hrecs := stage_perturbation_step_rec M hM hr hh hy z hSteps ξ hξ_out hξ_pt rem
    hRem_ge hRem_lt hRem_last
  have heq := hrecs.1 n hn ω
  set dPhiTildePrev :=
    M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (Z n hn.le - ξ n)) -
    M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (z n))
  set dPhiTildeCurr :=
    M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (Z (n + 1) hn - ξ (n + 1))) -
    M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (z (n + 1)))
  set rhs := matVecMul (M.matM h ω.1) (w n hn.le ⟨0, h0r⟩) +
    h • matVecMul (M.matATilde h ω.1) dPhiTildePrev +
    h • matVecMul (M.matA h ω.1) dPhiTildeCurr +
    h • rem (n + 1) ω
  have hLipPrev : ‖dPhiTildePrev‖ ≤ L * ‖w n hn.le‖ := by
    have hweq : (Z n hn.le - ξ n) - z n = w n hn.le := by dsimp only [w, globalError_def]; abel
    simpa only [dPhiTildePrev, hweq] using
      M.norm_stageRHS_sub_le hf (t0 + (n : ℝ) * h) h (Z n hn.le - ξ n) (z n)
  have hLipCurr : ‖dPhiTildeCurr‖ ≤ L * ‖w (n + 1) hn‖ := by
    have hweq : (Z (n + 1) hn - ξ (n + 1)) - z (n + 1) = w (n + 1) hn := by
      dsimp only [w, globalError_def]; abel
    simpa only [dPhiTildeCurr, hweq] using
      M.norm_stageRHS_sub_le hf (t0 + (n : ℝ) * h + h) h (Z (n + 1) hn - ξ (n + 1)) (z (n + 1))
  have hrhs_bound : ‖rhs‖ ≤
      ‖M.matM h ω.1‖ * ‖w n hn.le ⟨0, h0r⟩‖ +
        h * ‖M.matATilde h ω.1‖ * (L * ‖w n hn.le‖) +
        h * ‖M.matA h ω.1‖ * (L * ‖w (n + 1) hn‖) +
        h * ‖rem (n + 1) ω‖ := by
    have h1 := norm_matVecMul_le (M.matM h ω.1) (w n hn.le ⟨0, h0r⟩)
    have h2 : ‖h • matVecMul (M.matATilde h ω.1) dPhiTildePrev‖ ≤
        h * ‖M.matATilde h ω.1‖ * (L * ‖w n hn.le‖) := by
      rw [norm_smul, Real.norm_of_nonneg hh.le]
      have hsub := (norm_matVecMul_le (M.matATilde h ω.1) dPhiTildePrev).trans
        (mul_le_mul_of_nonneg_left hLipPrev (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left hsub hh.le).trans_eq (mul_assoc _ _ _).symm
    have h3 : ‖h • matVecMul (M.matA h ω.1) dPhiTildeCurr‖ ≤
        h * ‖M.matA h ω.1‖ * (L * ‖w (n + 1) hn‖) := by
      rw [norm_smul, Real.norm_of_nonneg hh.le]
      have hsub := (norm_matVecMul_le (M.matA h ω.1) dPhiTildeCurr).trans
        (mul_le_mul_of_nonneg_left hLipCurr (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left hsub hh.le).trans_eq (mul_assoc _ _ _).symm
    have h4 : ‖h • rem (n + 1) ω‖ ≤ h * ‖rem (n + 1) ω‖ := by
      rw [norm_smul, Real.norm_of_nonneg hh.le]
    have htri := norm_add_le
      (matVecMul (M.matM h ω.1) (w n hn.le ⟨0, h0r⟩) +
        h • matVecMul (M.matATilde h ω.1) dPhiTildePrev +
        h • matVecMul (M.matA h ω.1) dPhiTildeCurr)
      (h • rem (n + 1) ω)
    have htri2 := norm_add_le
      (matVecMul (M.matM h ω.1) (w n hn.le ⟨0, h0r⟩) +
        h • matVecMul (M.matATilde h ω.1) dPhiTildePrev)
      (h • matVecMul (M.matA h ω.1) dPhiTildeCurr)
    have htri3 := norm_add_le
      (matVecMul (M.matM h ω.1) (w n hn.le ⟨0, h0r⟩))
      (h • matVecMul (M.matATilde h ω.1) dPhiTildePrev)
    dsimp only [rhs]
    linarith
  rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))]
  intro idx
  refine Fin.lastCases ?_ (fun i ↦ ?_) idx
  · rw [heq.2]
    exact (norm_le_pi_norm rhs _).trans (hrhs_bound.trans (le_max_right _ _))
  · by_cases hge : -M.cExt i * h ≤ ω.1
    · rw [heq.1 i hge]
      exact (norm_le_pi_norm rhs _).trans (hrhs_bound.trans (le_max_right _ _))
    · push Not at hge
      rw [hrecs.2 n hn i ω hge.le]
      exact (norm_apply_le_stageHistorySpace (w n hn.le) _ _).trans (le_max_left _ _)

/-- **Perturbation Gronwall stability**: Under zero-stability of `M` and Lipschitz continuity of
`f`, suppose $\xi^{[n]} \in \overline{\mathcal{C}}$ is a stage-perturbation sequence vanishing in
components $s+1$ (output) and $s+2$, and `rem h n` is a modified defect sequence matching the
shifted stage equation for $w^{[n]} := q^{[n]} - \xi^{[n]}$ on $[-c_i h, 0]$. If
$\vvvert w^{[0]} \vvvert = O(h^p)$,
$\max_{1 \le n \le N} \vvvert \mathrm{rem}^{[n]} \vvvert = O(h^{p-1})$, and
$\max_{1 \le n \le N-1} \|\mathrm{rem}^{[n], s+1}(0)\| = O(h^p)$ ($p \ge 1$), then
$\max_{1 \le n \le N} \vvvert w^{[n]} \vvvert = O(h^p)$, and in particular the TSRK method attains
uniform output convergence `HasUniformConvergence qErr N _ p` of order $p$. -/
theorem TSRKMethod.perturbation_gronwall_bound (M : TSRKMethod s) (hM : M.IsBasicValid)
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
    (ξ rem : ℝ → ℕ → StageHistorySpace s r E)
    (hξ_out : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (k : ℕ), k ≤ N h →
      ∀ (ω : Set.Icc (-r) 0), ξ h k ω (Fin.last s).castSucc = 0)
    (hξ_pt : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (k : ℕ), k ≤ N h →
      ∀ (ω : Set.Icc (-r) 0), ξ h k ω (Fin.last (s + 1)) = 0)
    (hRem_ge : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (n : ℕ), n < N h → ∀
      (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h)))
      (hyCurr : ContinuousOn y
        (Set.Icc (t0 - r - h) (t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h)))
      (i : Fin (s + 1)) (ω : Set.Icc (-r) 0), -M.cExt i * h ≤ ω.1 →
      let ZPrev := exactStageSeq M hM y t0 h hh.le n hyPrev
      let ZCurr := exactStageSeq M hM y t0 h hh.le (n + 1) hyCurr
      let dCurr := localDefect M hM f y t0 h hh.le n hyPrev hyCurr
      let corrPrev := M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent ZPrev) -
        M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (ZPrev - ξ h n))
      let corrCurr := M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent ZCurr) -
        M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (ZCurr - ξ h (n + 1)))
      (h • matVecMul (M.matATilde h ω.1) corrPrev +
        h • matVecMul (M.matA h ω.1) corrCurr +
        h • dCurr ω - ξ h (n + 1) ω) i.castSucc = (h • rem h (n + 1) ω) i.castSucc)
    (hRem_lt : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (_hh : 0 < h) (n : ℕ) (_hn : n < N h)
      (i : Fin (s + 1)) (ω : Set.Icc (-r) 0), ω.1 ≤ -M.cExt i * h →
      ξ h (n + 1) ω i.castSucc = 0)
    (hRem_last : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (_hh : 0 < h) (n : ℕ) (_hn : n < N h)
      (ω : Set.Icc (-r) 0), rem h (n + 1) ω (Fin.last (s + 1)) = 0)
    (hStartW : (fun h ↦ ‖qErr h 0 - ξ h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ p))
    (hUnifRem : HasUniformStageConsistency rem N (fun h ↦ by have := hN h; omega) (p - 1))
    (hDiscRem : HasDiscreteConsistency hr rem N hN p) :
    HasUniformStageConvergence (fun h k ↦ qErr h k - ξ h k) N
        (fun h ↦ by have := hN h; omega) p ∧
      HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) p := by
  have hWConv : HasUniformStageConvergence (fun h k ↦ qErr h k - ξ h k) N
      (fun h ↦ by have := hN h; omega) p := by
    obtain ⟨C1, hC1, hPow1⟩ := exists_one_le_power_bound_pert hZero
    obtain ⟨CM, hCM1, hCM⟩ := M.exists_norm_matM_le
    obtain ⟨CAT, hCAT0, hCAT⟩ := M.exists_norm_matATilde_le
    obtain ⟨CA, hCA0, hCA⟩ := M.exists_norm_matA_le
    rw [hasUniformStageConvergence_def, Asymptotics.isBigO_iff]
    obtain ⟨Cs0, hCs0⟩ := Asymptotics.isBigO_iff.mp hStartW
    obtain ⟨δs, _, hδs⟩ := eventually_nhdsWithin_Ioi_zero_iff.mp hCs0
    let Cs := max |Cs0| 1
    obtain ⟨Cu, δu, hCu, _, hu_le⟩ :=
      isBigO_sup'_Icc_extract (fun h ↦ by have := hN h; omega) hUnifRem
    obtain ⟨Cd, δd, hCd, _, hd_le⟩ :=
      isBigO_sup'_Icc_extract (fun h ↦ by have := hN h; omega) hDiscRem
    obtain ⟨δn, _, hδn⟩ := eventually_nhdsWithin_Ioi_zero_iff.mp
      (hNh.and (hy.and (hSteps.and (hqErr.and (hξ_out.and hξ_pt)))))
    obtain ⟨δrg, hδrg_pos, hδrg⟩ := eventually_nhdsWithin_Ioi_zero_iff.mp hRem_ge
    obtain ⟨δrl, hδrl_pos, hδrl⟩ := eventually_nhdsWithin_Ioi_zero_iff.mp hRem_lt
    obtain ⟨δrm, hδrm_pos, hδrm⟩ := eventually_nhdsWithin_Ioi_zero_iff.mp hRem_last
    have hTt0 : 0 ≤ T - t0 := sub_nonneg.mpr ht0T
    have hCM0 : 0 ≤ CM := zero_le_one.trans hCM1
    have hC1_0 : 0 ≤ C1 := zero_le_one.trans hC1
    let K := C1 * L
    have hK0 : 0 ≤ K := mul_nonneg hC1_0 hf.1
    let Ainit := CM * C1 + 1 + (CM * K * CAT + L * CAT)
    let D := CM * K * (CAT + CA) + L * (CAT + CA) + 1
    let C0 := CM * C1
    have hAinit_pos : 0 < Ainit := by
      have h1 : 0 ≤ CM * C1 := mul_nonneg hCM0 hC1_0
      have h2 : 0 ≤ CM * K * CAT + L * CAT :=
        add_nonneg (mul_nonneg (mul_nonneg hCM0 hK0) hCAT0) (mul_nonneg hf.1 hCAT0)
      exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos h1 zero_lt_one) h2
    have hD_pos : 0 < D := by
      have h1 : 0 ≤ CM * K * (CAT + CA) + L * (CAT + CA) :=
        add_nonneg (mul_nonneg (mul_nonneg hCM0 hK0) (add_nonneg hCAT0 hCA0))
          (mul_nonneg hf.1 (add_nonneg hCAT0 hCA0))
      exact add_pos_of_nonneg_of_pos h1 zero_lt_one
    have hC0_pos : 0 < C0 := mul_pos (zero_lt_one.trans_le hCM1) (zero_lt_one.trans_le hC1)
    let Bconst := max Cs (2 * Ainit * Cs + C0 * (T - t0) * Cd + (CM + 1) * Cu)
    have hBconst : 0 < Bconst := by dsimp only [Bconst, Cs]; positivity
    refine ⟨Bconst * Real.exp (2 * D * (T - t0)), ?_⟩
    rw [eventually_nhdsWithin_Ioi_zero_iff]
    refine ⟨min (min (min δs δu) (min δd δn)) (min (min δrg δrl) (min δrm (min 1 (1 / (2 * D))))),
      by positivity, fun h hh hh_dist ↦ ?_⟩
    have hh_s : h < δs :=
      lt_of_lt_of_le hh_dist (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have hh_u : h < δu :=
      lt_of_lt_of_le hh_dist (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hh_d : h < δd :=
      lt_of_lt_of_le hh_dist (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have hh_n : h < δn :=
      lt_of_lt_of_le hh_dist (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have hh_rg : h < δrg :=
      lt_of_lt_of_le hh_dist (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have hh_rl : h < δrl :=
      lt_of_lt_of_le hh_dist (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hh_rm : h < δrm :=
      lt_of_lt_of_le hh_dist (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have hh_1 : h < 1 := lt_of_lt_of_le hh_dist
      ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_left _ _))
    have hh_D : h < 1 / (2 * D) := lt_of_lt_of_le hh_dist
      ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_right _ _))
    obtain ⟨hNh_pt, hy_h, hSteps_h, hqErr_h, hξ_out_h, hξ_pt_h⟩ := hδn h hh hh_n
    have hDh : D * h ≤ 1 / 2 := by
      have := (lt_div_iff₀' (by positivity : 0 < 2 * D)).mp hh_D
      linarith
    have hs_ev := hδs h hh hh_s
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (pow_nonneg hh.le _)] at hs_ev
    have hs_le : ‖qErr h 0 - ξ h 0‖ ≤ Cs * h ^ p :=
      hs_ev.trans (mul_le_mul_of_nonneg_right ((le_abs_self Cs0).trans (le_max_left _ _))
        (pow_nonneg hh.le _))
    have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
    have hpow_p : h * h ^ (p - 1) = h ^ p := by
      conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    have hRem_ge_h : ∀ (n : ℕ) (hn : n < N h) (i : Fin (s + 1)) (ω : Set.Icc (-r) 0),
        -M.cExt i * h ≤ ω.1 →
        let ZPrev := exactStageSeq M hM y t0 h hh.le n (hy_h n hn.le)
        let ZCurr := exactStageSeq M hM y t0 h hh.le (n + 1) (hy_h (n + 1) hn)
        let dCurr := localDefect M hM f y t0 h hh.le n (hy_h n hn.le) (hy_h (n + 1) hn)
        let corrPrev := M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent ZPrev) -
          M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent (ZPrev - ξ h n))
        let corrCurr := M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent ZCurr) -
          M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent (ZCurr - ξ h (n + 1)))
        (h • matVecMul (M.matATilde h ω.1) corrPrev +
          h • matVecMul (M.matA h ω.1) corrCurr +
          h • dCurr ω - ξ h (n + 1) ω) i.castSucc = (h • rem h (n + 1) ω) i.castSucc :=
      fun n hn i ω hω ↦ hδrg h hh hh_rg hh n hn (hy_h n hn.le) (hy_h (n + 1) hn) i ω hω
    have hRem_lt_h := hδrl h hh hh_rl hh
    have hRem_last_h := hδrm h hh hh_rm hh
    have hStepBound : ∀ n ≤ N h,
        ‖qErr h n - ξ h n‖ ≤
          Ainit * (‖(qErr h 0 - ξ h 0) ⟨0, h0r⟩‖ + ‖qErr h 0 - ξ h 0‖) +
            D * h * ∑ l ∈ Finset.Icc 1 n, ‖qErr h l - ξ h l‖ +
            C0 * (T - t0) * Cd * h ^ p +
            (CM + 1) * Cu * h ^ p := by
      intro n hnN
      have hp_pow_nn : 0 ≤ h ^ p := pow_nonneg hh.le p
      have hCu0 : 0 ≤ Cu := hCu.le
      have hCd0 : 0 ≤ Cd := hCd.le
      have hC0_nn : 0 ≤ C0 * (T - t0) * Cd * h ^ p :=
        mul_nonneg (mul_nonneg (mul_nonneg hC0_pos.le hTt0) hCd0) hp_pow_nn
      have hCu_nn : 0 ≤ (CM + 1) * Cu * h ^ p :=
        mul_nonneg (mul_nonneg (add_nonneg hCM0 zero_le_one) hCu0) hp_pow_nn
      induction n with
      | zero =>
        have h1 : ‖qErr h 0 - ξ h 0‖ ≤
            Ainit * (‖(qErr h 0 - ξ h 0) ⟨0, h0r⟩‖ + ‖qErr h 0 - ξ h 0‖) := by
          have hAinit1 : 1 ≤ Ainit := by
            have hKCAT : 0 ≤ CM * K * CAT + L * CAT :=
              add_nonneg (mul_nonneg (mul_nonneg hCM0 hK0) hCAT0) (mul_nonneg hf.1 hCAT0)
            have hCMC1 : 1 ≤ CM * C1 := one_le_mul_of_one_le_of_one_le hCM1 hC1
            exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hCMC1 zero_le_one) hKCAT
          have hadd : ‖qErr h 0 - ξ h 0‖ ≤ ‖(qErr h 0 - ξ h 0) ⟨0, h0r⟩‖ + ‖qErr h 0 - ξ h 0‖ :=
            le_add_of_nonneg_left (norm_nonneg _)
          exact hadd.trans
            (le_mul_of_one_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _)) hAinit1)
        simp only [Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty, mul_zero,
          add_zero]
        exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg h1 hC0_nn) hCu_nn
      | succ m ih =>
        have hmN : m ≤ N h := by omega
        have hmLt : m < N h := by omega
        have hprev : ‖qErr h m - ξ h m‖ ≤
            Ainit * (‖(qErr h 0 - ξ h 0) ⟨0, h0r⟩‖ + ‖qErr h 0 - ξ h 0‖) +
              D * h * ∑ l ∈ Finset.Icc 1 (m + 1), ‖qErr h l - ξ h l‖ +
              C0 * (T - t0) * Cd * h ^ p + (CM + 1) * Cu * h ^ p := by
          refine (ih hmN).trans ?_
          have hsub : ∑ l ∈ Finset.Icc 1 m, ‖qErr h l - ξ h l‖ ≤
              ∑ l ∈ Finset.Icc 1 (m + 1), ‖qErr h l - ξ h l‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ m))
              fun _ _ _ ↦ norm_nonneg _
          have hDnn : 0 ≤ D * h := mul_nonneg hD_pos.le hh.le
          have hsub_mul : D * h * ∑ l ∈ Finset.Icc 1 m, ‖qErr h l - ξ h l‖ ≤
              D * h * ∑ l ∈ Finset.Icc 1 (m + 1), ‖qErr h l - ξ h l‖ :=
            mul_le_mul_of_nonneg_left hsub hDnn
          exact add_le_add (add_le_add (add_le_add le_rfl hsub_mul) le_rfl) le_rfl
        let S : ℝ := ∑ l ∈ Finset.Icc 1 (m + 1), ‖qErr h l - ξ h l‖
        have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hrhs_nn : 0 ≤
            Ainit * (‖(qErr h 0 - ξ h 0) ⟨0, h0r⟩‖ + ‖qErr h 0 - ξ h 0‖) + D * h * S +
              C0 * (T - t0) * Cd * h ^ p + (CM + 1) * Cu * h ^ p := by
          have ha : 0 ≤ Ainit * (‖(qErr h 0 - ξ h 0) ⟨0, h0r⟩‖ + ‖qErr h 0 - ξ h 0‖) :=
            mul_nonneg hAinit_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))
          have hb : 0 ≤ D * h * S := mul_nonneg (mul_nonneg hD_pos.le hh.le) hS_nn
          exact add_nonneg (add_nonneg (add_nonneg ha hb) hC0_nn) hCu_nn
        refine norm_stageHistorySpace_le _ hrhs_nn fun ω j ↦ ?_
        let wFn : ℕ → StageHistorySpace s r E := fun k ↦ qErr h k - ξ h k
        have hw_eq : ∀ k (hk : k ≤ N h),
            globalError (exactStageSeq M hM y t0 h hh.le k (hy_h k hk)) (z h k) - ξ h k =
              wFn k := fun k hk ↦ by
          dsimp only [wFn]
          obtain ⟨_, hqk⟩ := hqErr_h hh k hk
          rw [hqk]
        have hpt := norm_stage_perturbation_apply_le M hM hf hr hh hy_h (z h) (hSteps_h hh)
          (ξ h) hξ_out_h hξ_pt_h (rem h) hRem_ge_h hRem_lt_h hRem_last_h m hmLt ω
        dsimp only at hpt
        rw [hw_eq (m + 1) hnN, hw_eq m hmN] at hpt
        have hCMω : ‖M.matM h ω.1‖ ≤ CM := hCM hh ω.2.2
        have hCATω : ‖M.matATilde h ω.1‖ ≤ CAT := hCAT hh ω.2.2
        have hCAω : ‖M.matA h ω.1‖ ≤ CA := hCA hh ω.2.2
        have hrem_m : ‖rem h (m + 1) ω‖ ≤ Cu * h ^ (p - 1) :=
          (ContinuousMap.norm_coe_le_norm _ ω).trans
            (hu_le h hh hh_u (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hnN⟩))
        have hw0_out := norm_stage_perturbation_zero_output_le M hM hf hC1 hPow1 hr hh hy_h
          (z h) (hSteps_h hh) (ξ h) hξ_out_h hξ_pt_h (rem h) hRem_ge_h hRem_lt_h
          hRem_last_h m hmN
        have hCAT0_le : ‖M.matATilde h 0‖ ≤ CAT := hCAT hh le_rfl
        have hCA0_le : ‖M.matA h 0‖ ≤ CA := hCA hh le_rfl
        dsimp only at hw0_out
        have hw0_out' : ‖wFn m ⟨0, h0r⟩‖ ≤
            C1 * ‖wFn 0 ⟨0, h0r⟩‖ +
              h * (C1 * L) * ‖M.matATilde h 0‖ * ∑ l ∈ Finset.range m,
                (if _ : l < m then ‖wFn l‖ else 0) +
              h * (C1 * L) * ‖M.matA h 0‖ * ∑ l ∈ Finset.range m,
                (if _ : l < m then ‖wFn (l + 1)‖ else 0) +
              h * C1 * ∑ l ∈ Finset.range (m - 1),
                (if _ : l < m then ‖rem h (l + 1) ⟨0, h0r⟩ (Fin.last s).castSucc‖ else 0) +
              (if _ : 0 < m then h * ‖rem h m ⟨0, h0r⟩‖ else 0) := by
          have hsA : ∑ l ∈ Finset.range m, (if hl : l < m then
              ‖globalError (exactStageSeq M hM y t0 h hh.le l (hy_h l (hl.le.trans hmN)))
                (z h l) - ξ h l‖ else 0) =
              ∑ l ∈ Finset.range m, (if _ : l < m then ‖wFn l‖ else 0) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            split_ifs with hl
            · rw [hw_eq l (hl.le.trans hmN)]
            · rfl
          have hsB : ∑ l ∈ Finset.range m, (if hl : l < m then
              ‖globalError (exactStageSeq M hM y t0 h hh.le (l + 1)
                (hy_h (l + 1) (hl.trans_le hmN))) (z h (l + 1)) - ξ h (l + 1)‖ else 0) =
              ∑ l ∈ Finset.range m, (if _ : l < m then ‖wFn (l + 1)‖ else 0) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            split_ifs with hl
            · rw [hw_eq (l + 1) (hl.trans_le hmN)]
            · rfl
          rw [hw_eq m hmN, hw_eq 0 (Nat.zero_le (N h)), hsA, hsB] at hw0_out
          exact hw0_out
        let wExt : ℕ → ℝ := fun k ↦ if k ≤ N h then ‖wFn k‖ else 0
        have hwExt_nn : ∀ k, 0 ≤ wExt k :=
          fun k ↦ by dsimp only [wExt]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
        have hwExt_eq : ∀ k ≤ N h, wExt k = ‖wFn k‖ :=
          fun k hk ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot
        have hIcc_wExt : ∑ l ∈ Finset.Icc 1 (m + 1), wExt l = S :=
          Finset.sum_congr rfl fun l hl ↦ hwExt_eq l ((Finset.mem_Icc.mp hl).2.trans hnN)
        have hsum2 : (∑ l ∈ Finset.range m, if _ : l < m then ‖wFn (l + 1)‖ else 0) ≤ S := by
          have h1 : (∑ l ∈ Finset.range m, if _ : l < m then ‖wFn (l + 1)‖ else 0) =
              ∑ l ∈ Finset.range m, wExt (l + 1) := by
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hlm : l < m := Finset.mem_range.mp hl
            simp only [hlm, ↓reduceDIte, hwExt_eq (l + 1) (by omega)]
          exact (h1.le.trans (sum_range_shift_le_Icc_pert (Nat.le_succ m) wExt hwExt_nn)).trans_eq
            hIcc_wExt
        have hsum1 : (∑ l ∈ Finset.range m, if _ : l < m then ‖wFn l‖ else 0) ≤ ‖wFn 0‖ + S := by
          rcases Nat.eq_zero_or_pos m with rfl | hm1
          · simp only [Finset.range_zero, Finset.sum_empty]
            exact add_nonneg (norm_nonneg _) hS_nn
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm1.ne'
            rw [Finset.sum_range_succ']
            simp only [hm1, ↓reduceDIte, add_comm]
            refine add_le_add le_rfl ?_
            have h1 : (∑ l ∈ Finset.range k, if _ : l + 1 < k + 1 then ‖wFn (l + 1)‖ else 0) =
                ∑ l ∈ Finset.range k, wExt (l + 1) := by
              refine Finset.sum_congr rfl fun l hl ↦ ?_
              have hlk : l < k := Finset.mem_range.mp hl
              simp only [Nat.succ_lt_succ hlk, ↓reduceDIte, hwExt_eq (l + 1) (by omega)]
            exact (h1.le.trans (sum_range_shift_le_Icc_pert (by omega) wExt hwExt_nn)).trans_eq
              hIcc_wExt
        have hrem_out_sum : h * C1 * (∑ l ∈ Finset.range (m - 1), if _ : l < m then
            ‖rem h (l + 1) ⟨0, h0r⟩ (Fin.last s).castSucc‖ else 0) ≤
            C1 * (T - t0) * Cd * h ^ p := by
          have hsub : (∑ l ∈ Finset.range (m - 1), if _ : l < m then
              ‖rem h (l + 1) ⟨0, h0r⟩ (Fin.last s).castSucc‖ else 0) ≤
              ((m - 1 : ℕ) : ℝ) * (Cd * h ^ p) := by
            calc
              _ ≤ ∑ l ∈ Finset.range (m - 1), Cd * h ^ p := by
                refine Finset.sum_le_sum fun l hl ↦ ?_
                have hln : l < m - 1 := Finset.mem_range.mp hl
                have hlm : l < m := lt_of_lt_of_le hln (Nat.sub_le m 1)
                simp only [hlm, ↓reduceDIte]
                exact hd_le h hh hh_d (l + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos l, by omega⟩)
              _ = ((m - 1 : ℕ) : ℝ) * (Cd * h ^ p) := by simp
          have hmh : h * ((m - 1 : ℕ) : ℝ) ≤ T - t0 := by
            have hm_cast : ((m - 1 : ℕ) : ℝ) ≤ (N h : ℝ) :=
              by exact_mod_cast (by omega : m - 1 ≤ N h)
            calc
              h * ((m - 1 : ℕ) : ℝ) ≤ (N h : ℝ) * h := by
                rw [mul_comm h]; exact mul_le_mul_of_nonneg_right hm_cast hh.le
              _ ≤ T - t0 := hNh_pt
          have hpos : 0 ≤ Cd * h ^ p := mul_nonneg hCd0 hp_pow_nn
          have hpos1 : 0 ≤ h * C1 := mul_nonneg hh.le hC1_0
          calc
            h * C1 * _ ≤ h * C1 * (((m - 1 : ℕ) : ℝ) * (Cd * h ^ p)) :=
              mul_le_mul_of_nonneg_left hsub hpos1
            _ = C1 * (h * ((m - 1 : ℕ) : ℝ)) * (Cd * h ^ p) := by ring
            _ ≤ C1 * (T - t0) * (Cd * h ^ p) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmh hC1_0) hpos
            _ = C1 * (T - t0) * Cd * h ^ p := by ring
        have hrem_edge : (if _ : 0 < m then h * ‖rem h m ⟨0, h0r⟩‖ else 0) ≤ Cu * h ^ p := by
          by_cases hm0 : 0 < m
          · simp only [hm0, ↓reduceDIte]
            have hpt_r : ‖rem h m ⟨0, h0r⟩‖ ≤ Cu * h ^ (p - 1) :=
              (ContinuousMap.norm_coe_le_norm _ ⟨0, h0r⟩).trans
                (hu_le h hh hh_u m (Finset.mem_Icc.mpr ⟨hm0, hmN⟩))
            calc
              h * _ ≤ h * (Cu * h ^ (p - 1)) := mul_le_mul_of_nonneg_left hpt_r hh.le
              _ = Cu * (h * h ^ (p - 1)) := by ring
              _ = Cu * h ^ p := by rw [hpow_p]
          · simp only [hm0, ↓reduceDIte]
            exact mul_nonneg hCu0 hp_pow_nn
        have hsum1_nn : 0 ≤ ∑ l ∈ Finset.range m, if _ : l < m then ‖wFn l‖ else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
        have hsum2_nn : 0 ≤ ∑ l ∈ Finset.range m, if _ : l < m then ‖wFn (l + 1)‖ else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
        have hAT0_mul : h * (C1 * L) * ‖M.matATilde h 0‖ * ∑ l ∈ Finset.range m,
            (if _ : l < m then ‖wFn l‖ else 0) ≤
            h * K * CAT * (‖wFn 0‖ + S) := by
          have h1 : h * (C1 * L) * ‖M.matATilde h 0‖ ≤ h * K * CAT := by
            dsimp only [K]
            exact mul_le_mul_of_nonneg_left hCAT0_le (mul_nonneg hh.le hK0)
          exact mul_le_mul h1 hsum1 hsum1_nn (mul_nonneg (mul_nonneg hh.le hK0) hCAT0)
        have hA0_mul : h * (C1 * L) * ‖M.matA h 0‖ * ∑ l ∈ Finset.range m,
            (if _ : l < m then ‖wFn (l + 1)‖ else 0) ≤
            h * K * CA * S := by
          have h1 : h * (C1 * L) * ‖M.matA h 0‖ ≤ h * K * CA := by
            dsimp only [K]
            exact mul_le_mul_of_nonneg_left hCA0_le (mul_nonneg hh.le hK0)
          exact mul_le_mul h1 hsum2 hsum2_nn (mul_nonneg (mul_nonneg hh.le hK0) hCA0)
        have hw0_le : ‖wFn m ⟨0, h0r⟩‖ ≤
            C1 * ‖wFn 0 ⟨0, h0r⟩‖ + h * K * CAT * (‖wFn 0‖ + S) +
              h * K * CA * S + C1 * (T - t0) * Cd * h ^ p + Cu * h ^ p :=
          hw0_out'.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hAT0_mul) hA0_mul)
            hrem_out_sum) hrem_edge)
        have hwm_in : ‖wFn m‖ ≤ ‖wFn 0‖ + S := by
          rcases Nat.eq_zero_or_pos m with rfl | hm1
          · exact le_add_of_nonneg_right hS_nn
          · have hle : ‖wFn m‖ ≤ S :=
              Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
                (Finset.mem_Icc.mpr ⟨hm1, Nat.le_succ m⟩)
            exact le_add_of_nonneg_of_le (norm_nonneg (wFn 0)) hle
        have hwm1_in : ‖wFn (m + 1)‖ ≤ S :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩)
        have hrhs :
            ‖M.matM h ω.1‖ * ‖wFn m ⟨0, h0r⟩‖ +
              h * ‖M.matATilde h ω.1‖ * (L * ‖wFn m‖) +
              h * ‖M.matA h ω.1‖ * (L * ‖wFn (m + 1)‖) +
              h * ‖rem h (m + 1) ω‖ ≤
            Ainit * (‖wFn 0 ⟨0, h0r⟩‖ + ‖wFn 0‖) + D * h * S +
              C0 * (T - t0) * Cd * h ^ p + (CM + 1) * Cu * h ^ p := by
          have h1 : ‖M.matM h ω.1‖ * ‖wFn m ⟨0, h0r⟩‖ ≤
              CM * (C1 * ‖wFn 0 ⟨0, h0r⟩‖ + h * K * CAT * (‖wFn 0‖ + S) +
                h * K * CA * S + C1 * (T - t0) * Cd * h ^ p + Cu * h ^ p) :=
            mul_le_mul hCMω hw0_le (norm_nonneg _) hCM0
          have h2 : h * ‖M.matATilde h ω.1‖ * (L * ‖wFn m‖) ≤
              h * CAT * (L * (‖wFn 0‖ + S)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hCATω hh.le)
              (mul_le_mul_of_nonneg_left hwm_in hf.1) (mul_nonneg hf.1 (norm_nonneg _))
              (mul_nonneg hh.le hCAT0)
          have h3 : h * ‖M.matA h ω.1‖ * (L * ‖wFn (m + 1)‖) ≤
              h * CA * (L * S) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hCAω hh.le)
              (mul_le_mul_of_nonneg_left hwm1_in hf.1) (mul_nonneg hf.1 (norm_nonneg _))
              (mul_nonneg hh.le hCA0)
          have h4 : h * ‖rem h (m + 1) ω‖ ≤ Cu * h ^ p := by
            calc
              h * _ ≤ h * (Cu * h ^ (p - 1)) := mul_le_mul_of_nonneg_left hrem_m hh.le
              _ = Cu * (h * h ^ (p - 1)) := by ring
              _ = Cu * h ^ p := by rw [hpow_p]
          have hcomb := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
          have hS_bnd : (CM * K * (CAT + CA) + L * (CAT + CA)) * h * S ≤ D * h * S := by
            have hhS : 0 ≤ h * S := mul_nonneg hh.le hS_nn
            have hDle : CM * K * (CAT + CA) + L * (CAT + CA) ≤ D :=
              le_add_of_nonneg_right zero_le_one
            rw [mul_assoc _ h S, mul_assoc D h S]
            exact mul_le_mul_of_nonneg_right hDle hhS
          have hw0pt_bnd : CM * C1 * ‖wFn 0 ⟨0, h0r⟩‖ ≤ Ainit * ‖wFn 0 ⟨0, h0r⟩‖ := by
            have hKCAT : 0 ≤ CM * K * CAT + L * CAT :=
              add_nonneg (mul_nonneg (mul_nonneg hCM0 hK0) hCAT0) (mul_nonneg hf.1 hCAT0)
            have hc : CM * C1 ≤ Ainit :=
              le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl zero_le_one) hKCAT
            exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
          have hw0n_bnd : (CM * K * CAT + L * CAT) * h * ‖wFn 0‖ ≤ Ainit * ‖wFn 0‖ := by
            have hc0 : 0 ≤ CM * K * CAT + L * CAT :=
              add_nonneg (mul_nonneg (mul_nonneg hCM0 hK0) hCAT0) (mul_nonneg hf.1 hCAT0)
            have hstep : (CM * K * CAT + L * CAT) * h ≤ CM * K * CAT + L * CAT :=
              mul_le_of_le_one_right hc0 hh_1.le
            have hc : CM * K * CAT + L * CAT ≤ Ainit :=
              le_add_of_nonneg_left (add_nonneg (mul_nonneg hCM0 hC1_0) zero_le_one)
            exact mul_le_mul_of_nonneg_right (hstep.trans hc) (norm_nonneg _)
          have hadd_sum :
              CM * C1 * ‖wFn 0 ⟨0, h0r⟩‖ +
                (CM * K * CAT + L * CAT) * h * ‖wFn 0‖ +
                (CM * K * (CAT + CA) + L * (CAT + CA)) * h * S +
                C0 * (T - t0) * Cd * h ^ p + (CM + 1) * Cu * h ^ p ≤
              Ainit * (‖wFn 0 ⟨0, h0r⟩‖ + ‖wFn 0‖) + D * h * S +
                C0 * (T - t0) * Cd * h ^ p + (CM + 1) * Cu * h ^ p := by
            rw [mul_add Ainit]
            exact add_le_add
              (add_le_add (add_le_add (add_le_add hw0pt_bnd hw0n_bnd) hS_bnd) le_rfl) le_rfl
          have hexpand :
              CM * (C1 * ‖wFn 0 ⟨0, h0r⟩‖ + h * K * CAT * (‖wFn 0‖ + S) +
                  h * K * CA * S + C1 * (T - t0) * Cd * h ^ p + Cu * h ^ p) +
                h * CAT * (L * (‖wFn 0‖ + S)) + h * CA * (L * S) + Cu * h ^ p =
              CM * C1 * ‖wFn 0 ⟨0, h0r⟩‖ +
                (CM * K * CAT + L * CAT) * h * ‖wFn 0‖ +
                (CM * K * (CAT + CA) + L * (CAT + CA)) * h * S +
                C0 * (T - t0) * Cd * h ^ p + (CM + 1) * Cu * h ^ p := by
            dsimp only [C0]; ring
          exact hcomb.trans (hexpand.symm ▸ hadd_sum)
        exact (norm_le_pi_norm (wFn (m + 1) ω) j).trans (hpt.trans (max_le hprev hrhs))
    let aFn : ℕ → ℝ := fun n ↦ ‖qErr h n - ξ h n‖
    have ha0 : aFn 0 ≤ Bconst * h ^ p :=
      hs_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh.le p))
    have haStep : ∀ n, 1 ≤ n → n ≤ N h →
        aFn n ≤ Bconst * h ^ p + D * h * ∑ l ∈ Finset.Icc 1 n, aFn l := by
      intro n _ hnN
      have hsb := hStepBound n hnN
      have hw0_pt : ‖(qErr h 0 - ξ h 0) ⟨0, h0r⟩‖ ≤ ‖qErr h 0 - ξ h 0‖ :=
        ContinuousMap.norm_coe_le_norm (qErr h 0 - ξ h 0) ⟨0, h0r⟩
      have h1 : Ainit * (‖(qErr h 0 - ξ h 0) ⟨0, h0r⟩‖ + ‖qErr h 0 - ξ h 0‖) ≤
          2 * Ainit * Cs * h ^ p := by
        have hsum_le : ‖(qErr h 0 - ξ h 0) ⟨0, h0r⟩‖ + ‖qErr h 0 - ξ h 0‖ ≤ 2 * (Cs * h ^ p) :=
          (add_le_add hw0_pt hs_le).trans (add_le_add hs_le le_rfl) |>.trans_eq (two_mul _).symm
        calc
          Ainit * (‖(qErr h 0 - ξ h 0) ⟨0, h0r⟩‖ + ‖qErr h 0 - ξ h 0‖)
              ≤ Ainit * (2 * (Cs * h ^ p)) :=
            mul_le_mul_of_nonneg_left hsum_le hAinit_pos.le
          _ = 2 * Ainit * Cs * h ^ p := by ring
      have hB_le : 2 * Ainit * Cs + C0 * (T - t0) * Cd + (CM + 1) * Cu ≤ Bconst :=
        le_max_right _ _
      have hB_mul : (2 * Ainit * Cs + C0 * (T - t0) * Cd + (CM + 1) * Cu) * h ^ p ≤
          Bconst * h ^ p :=
        mul_le_mul_of_nonneg_right hB_le (pow_nonneg hh.le p)
      have hsum_bnd : Ainit * (‖(qErr h 0 - ξ h 0) ⟨0, h0r⟩‖ + ‖qErr h 0 - ξ h 0‖) +
          D * h * ∑ l ∈ Finset.Icc 1 n, aFn l +
          C0 * (T - t0) * Cd * h ^ p + (CM + 1) * Cu * h ^ p ≤
          Bconst * h ^ p + D * h * ∑ l ∈ Finset.Icc 1 n, aFn l := by
        calc
          Ainit * (‖(qErr h 0 - ξ h 0) ⟨0, h0r⟩‖ + ‖qErr h 0 - ξ h 0‖) +
              D * h * ∑ l ∈ Finset.Icc 1 n, aFn l +
              C0 * (T - t0) * Cd * h ^ p + (CM + 1) * Cu * h ^ p
              ≤ 2 * Ainit * Cs * h ^ p + D * h * ∑ l ∈ Finset.Icc 1 n, aFn l +
                C0 * (T - t0) * Cd * h ^ p + (CM + 1) * Cu * h ^ p :=
            add_le_add (add_le_add (add_le_add h1 le_rfl) le_rfl) le_rfl
          _ = (2 * Ainit * Cs + C0 * (T - t0) * Cd + (CM + 1) * Cu) * h ^ p +
                D * h * ∑ l ∈ Finset.Icc 1 n, aFn l := by ring
          _ ≤ Bconst * h ^ p + D * h * ∑ l ∈ Finset.Icc 1 n, aFn l :=
            add_le_add hB_mul le_rfl
      exact hsb.trans hsum_bnd
    have hgron := discrete_gronwall_implicit (a := aFn)
      (B := Bconst * h ^ p) (D := D) (h := h) (N := N h)
      (mul_nonneg hBconst.le (pow_nonneg hh.le p)) hD_pos.le hh hDh ha0 haStep
    have hsup_nonneg : 0 ≤ Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr (by have := hN h; omega)) (fun n ↦ ‖qErr h n - ξ h n‖) :=
      (norm_nonneg (qErr h 1 - ξ h 1)).trans
        (Finset.le_sup' (fun n ↦ ‖qErr h n - ξ h n‖)
          (Finset.mem_Icc.mpr ⟨le_rfl, by have := hN h; omega⟩))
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
  refine ⟨hWConv, ?_⟩
  rw [hasUniformConvergence_def]
  rw [hasUniformStageConvergence_def, Asymptotics.isBigO_iff] at hWConv
  obtain ⟨Cw, hCw⟩ := hWConv
  rw [Asymptotics.isBigO_iff]
  refine ⟨max Cw 0, ?_⟩
  have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
  refine (hSelf.and (hCw.and hξ_out)).mono fun h ⟨hh, hBnd, hξo⟩ ↦ ?_
  have hsup_nn : 0 ≤ Finset.sup' (Finset.Icc 1 (N h))
      (Finset.nonempty_Icc.mpr (by have := hN h; omega))
      (fun n ↦ ‖stageComponent (qErr h n) (Fin.last s).castSucc‖) :=
    (norm_nonneg _).trans
      (Finset.le_sup' (fun n ↦ ‖stageComponent (qErr h n) (Fin.last s).castSucc‖)
        (Finset.mem_Icc.mpr ⟨le_rfl, by have := hN h; omega⟩))
  have hw_nn : 0 ≤ Finset.sup' (Finset.Icc 1 (N h))
      (Finset.nonempty_Icc.mpr (by have := hN h; omega))
      (fun n ↦ ‖qErr h n - ξ h n‖) :=
    (norm_nonneg _).trans
      (Finset.le_sup' (fun n ↦ ‖qErr h n - ξ h n‖)
        (Finset.mem_Icc.mpr ⟨le_rfl, by have := hN h; omega⟩))
  rw [Real.norm_eq_abs, abs_of_nonneg hsup_nn, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.le p)]
  rw [Real.norm_eq_abs, abs_of_nonneg hw_nn, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hh.le p)] at hBnd
  have hsup_le : Finset.sup' (Finset.Icc 1 (N h))
      (Finset.nonempty_Icc.mpr (by have := hN h; omega))
      (fun n ↦ ‖stageComponent (qErr h n) (Fin.last s).castSucc‖) ≤
      Finset.sup' (Finset.Icc 1 (N h))
      (Finset.nonempty_Icc.mpr (by have := hN h; omega))
      (fun n ↦ ‖qErr h n - ξ h n‖) := by
    refine Finset.sup'_le _ _ fun n hn ↦ ?_
    have hnN : n ≤ N h := (Finset.mem_Icc.mp hn).2
    have hcomp_eq : stageComponent (qErr h n) (Fin.last s).castSucc =
        stageComponent (qErr h n - ξ h n) (Fin.last s).castSucc := by
      ext ω
      simp [stageComponent_apply, hξo n hnN ω]
    have hpt : ‖stageComponent (qErr h n) (Fin.last s).castSucc‖ ≤ ‖qErr h n - ξ h n‖ := by
      rw [hcomp_eq]
      exact norm_historySpace_le _ (norm_nonneg _) fun θ ↦
        norm_apply_le_stageHistorySpace (qErr h n - ξ h n) θ (Fin.last s).castSucc
    exact hpt.trans (Finset.le_sup' (fun k ↦ ‖qErr h k - ξ h k‖) hn)
  exact hsup_le.trans (hBnd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg hh.le p)))

end PerturbationGronwall

end Papers.arxiv_1704_04619
