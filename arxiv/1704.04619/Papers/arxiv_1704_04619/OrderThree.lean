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

public import Papers.arxiv_1704_04619.HigherOrderConditions
public import Papers.arxiv_1704_04619.PerturbationStability

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Order Two and Order Three Convergence Conditions (Theorems 3.5, 3.6, Corollary 3.9)

Formalization of Theorems 3.5 and 3.6 (with the two-step confluent amendment) and Corollary 3.9
of Anton Tuzov, *Two-step General Linear Methods for Retarded Functional Differential Equations*
(`arXiv:1704.04619v1`), proved under standard Lean axioms.

## Main declarations

- `TSRKMethod.uniformOrderTwo_consistency_iff`, `TSRKMethod.uniformOrderTwo_convergence_iff`,
  `TSRKMethod.uniformOrderTwo_of_gamma_two`: Theorem 3.5 (characterization of uniform order $2$
  consistency via $\Gamma_2 = 0$ on $[0, 1]$, and uniform/discrete order $2$ convergence via
  $\Gamma_2(1) = 0$).
- `TSRKMethod.stageCutoffPoly`, `TSRKMethod.confluentSum1`, `TSRKMethod.confluentSum2`:
  continuous cutoff stage-perturbation basis functions on $[-r, 0]$ and confluent abscissa sums.
- `TSRKMethod.HasOrderThreeCond`, `TSRKMethod.uniformOrderThree_of_hasOrderThreeCond`: repaired
  Theorem 3.6 establishing uniform convergence of order $3$ under `HasUniformStageOrderCond 1`,
  $\Gamma_2 = 0$, $\Gamma_3 = 0$, and both confluent conditions
  $\sum_{c_i = c_m^*} b_i(\alpha) \Gamma_{i, 2}(\beta) = 0$ and
  $\sum_{c_i = c_m^*} \widetilde{b}_i(\alpha) \Gamma_{i, 2}(\beta) = 0$.
- `TSRKMethod.uniformOrderThree_of_stageOrderTwo`: Corollary 3.9 (uniform stage order $2$ and
  $\Gamma_3 = 0$ imply uniform convergence of order $3$).
-/

@[expose] public section

namespace Papers.arxiv_1704_04619

open Polynomial Asymptotics Filter

private lemma continuous_sum_finset {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {ι : Type*} (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section ConfluentHelpers

variable {s : ℕ}

namespace TSRKMethod

/-- First-order confluent sum $\sum_{c_i = c_m^*} w_i(\alpha)\, g_i(\beta)$ over stages sharing
abscissa $c_m^* = c_m$. -/
noncomputable def confluentSum1 (M : TSRKMethod s) (w g : Fin s → Polynomial ℝ)
    (m : Fin s) (α β : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ M.c i = M.c m), (w i).eval α * (g i).eval β

lemma confluentSum1_eq (M : TSRKMethod s) (w g : Fin s → Polynomial ℝ) (m : Fin s) (α β : ℝ) :
    M.confluentSum1 w g m α β =
      ∑ i : Fin s, if M.c i = M.c m then (w i).eval α * (g i).eval β else 0 := by
  classical
  unfold confluentSum1
  rw [Finset.sum_filter]

/-- Second-order confluent double sum
$\sum_{c_i = c_m^*} \sum_{c_j = c_l^*} w_i(\alpha)\, a_{ij}(\beta)\, g_j(\gamma)$
over pairs of stages sharing abscissae $c_m^* = c_m$ and $c_l^* = c_l$. -/
noncomputable def confluentSum2 (M : TSRKMethod s) (w : Fin s → Polynomial ℝ)
    (A : Fin s → Fin s → Polynomial ℝ) (g : Fin s → Polynomial ℝ)
    (m l : Fin s) (α β γ : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ M.c i = M.c m),
    ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ M.c j = M.c l),
      (w i).eval α * (A i j).eval β * (g j).eval γ

lemma confluentSum2_eq (M : TSRKMethod s) (w : Fin s → Polynomial ℝ)
    (A : Fin s → Fin s → Polynomial ℝ) (g : Fin s → Polynomial ℝ)
    (m l : Fin s) (α β γ : ℝ) :
    M.confluentSum2 w A g m l α β γ =
      ∑ i : Fin s, ∑ j : Fin s,
        if M.c i = M.c m ∧ M.c j = M.c l then
          (w i).eval α * (A i j).eval β * (g j).eval γ
        else 0 := by
  classical
  unfold confluentSum2
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : M.c i = M.c m
  · simp only [hi, ↓reduceIte, true_and]
  · simp only [hi, ↓reduceIte, false_and]
    exact (Finset.sum_const_zero).symm

/-- Equivalence showing that quantifying `confluentSum1` over `m : Fin s` is identical to
quantifying over distinct abscissae `cVal ∈ Finset.image M.c Finset.univ`. -/
lemma confluentSum1_forall_mem_image_iff (M : TSRKMethod s) (w g : Fin s → Polynomial ℝ) :
    (∀ (m : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
      M.confluentSum1 w g m α β = 0) ↔
      (∀ cVal ∈ Finset.image M.c Finset.univ,
        ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) cVal,
          (∑ i : Fin s, if M.c i = cVal then (w i).eval α * (g i).eval β else 0) = 0) := by
  constructor
  · intro h cVal hc α hα β hβ
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hc
    rw [← M.confluentSum1_eq]
    exact h m α hα β hβ
  · intro h m α hα β hβ
    rw [M.confluentSum1_eq]
    exact h (M.c m) (Finset.mem_image_of_mem M.c (Finset.mem_univ m)) α hα β hβ

/-- Equivalence showing that quantifying `confluentSum2` over `m l : Fin s` is identical to
quantifying over pairs of distinct abscissae in `Finset.image M.c Finset.univ`. -/
lemma confluentSum2_forall_mem_image_iff (M : TSRKMethod s) (w : Fin s → Polynomial ℝ)
    (A : Fin s → Fin s → Polynomial ℝ) (g : Fin s → Polynomial ℝ) :
    (∀ (m l : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
      ∀ γ ∈ Set.Icc (0 : ℝ) (M.c l),
        M.confluentSum2 w A g m l α β γ = 0) ↔
      (∀ cM ∈ Finset.image M.c Finset.univ, ∀ cL ∈ Finset.image M.c Finset.univ,
        ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) cM, ∀ γ ∈ Set.Icc (0 : ℝ) cL,
          (∑ i : Fin s, ∑ j : Fin s,
            if M.c i = cM ∧ M.c j = cL then
              (w i).eval α * (A i j).eval β * (g j).eval γ
            else 0) = 0) := by
  constructor
  · intro h cM hcM cL hcL α hα β hβ γ hγ
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hcM
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hcL
    rw [← M.confluentSum2_eq]
    exact h m l α hα β hβ γ hγ
  · intro h m l α hα β hβ γ hγ
    rw [M.confluentSum2_eq]
    exact h (M.c m) (Finset.mem_image_of_mem M.c (Finset.mem_univ m))
      (M.c l) (Finset.mem_image_of_mem M.c (Finset.mem_univ l)) α hα β hβ γ hγ

/-- Continuous cutoff polynomial history function on $[-r, 0]$: for $c \ge 0$, $h > 0$,
and a polynomial $P$ satisfying $P(0) = 0$, maps $\omega \in [-r, 0]$ to $P(\omega/h + c)$ when
$-c h \le \omega$ and $0$ otherwise. -/
noncomputable def stageCutoffPoly {r : ℝ} (c h : ℝ) (P : Polynomial ℝ) (_hc : 0 ≤ c)
    (hh : 0 < h) (hP0 : P.eval 0 = 0) : C(Set.Icc (-r) 0, ℝ) where
  toFun ω := if -c * h ≤ ω.1 then P.eval (ω.1 / h + c) else 0
  continuous_toFun := by
    refine Continuous.if_le ?_ continuous_const continuous_const continuous_subtype_val ?_
    · exact P.continuous.comp ((continuous_subtype_val.div_const h).add continuous_const)
    · intro ω hω
      have harg : ω.1 / h + c = 0 := by
        rw [← hω, neg_mul, neg_div, mul_div_cancel_right₀ _ hh.ne', neg_add_cancel]
      rw [harg, hP0]

@[simp, grind =] lemma stageCutoffPoly_apply {r : ℝ} (c h : ℝ) (P : Polynomial ℝ) (hc : 0 ≤ c)
    (hh : 0 < h) (hP0 : P.eval 0 = 0) (ω : Set.Icc (-r) 0) :
    stageCutoffPoly c h P hc hh hP0 ω = if -c * h ≤ ω.1 then P.eval (ω.1 / h + c) else 0 :=
  rfl

lemma stageCutoffPoly_of_ge {r : ℝ} (c h : ℝ) (P : Polynomial ℝ) (hc : 0 ≤ c) (hh : 0 < h)
    (hP0 : P.eval 0 = 0) {ω : Set.Icc (-r) 0} (hω : -c * h ≤ ω.1) :
    stageCutoffPoly c h P hc hh hP0 ω = P.eval (ω.1 / h + c) := by
  have hω' : -(c * h) ≤ ω.1 := by linarith
  simp [stageCutoffPoly, hω']

lemma stageCutoffPoly_of_le {r : ℝ} (c h : ℝ) (P : Polynomial ℝ) (hc : 0 ≤ c) (hh : 0 < h)
    (hP0 : P.eval 0 = 0) {ω : Set.Icc (-r) 0} (hω : ω.1 ≤ -c * h) :
    stageCutoffPoly c h P hc hh hP0 ω = 0 := by
  by_cases hge : -(c * h) ≤ ω.1
  · have heq : ω.1 = -c * h := le_antisymm hω (by linarith)
    have harg : ω.1 / h + c = 0 := by
      rw [heq, neg_mul, neg_div, mul_div_cancel_right₀ _ hh.ne', neg_add_cancel]
    simp [stageCutoffPoly, harg, hP0]
  · simp [stageCutoffPoly, hge]

lemma norm_stageCutoffPoly_le {r c h : ℝ} (P : Polynomial ℝ) (hc : 0 ≤ c) (hh : 0 < h)
    (hP0 : P.eval 0 = 0) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ α ∈ Set.Icc (0 : ℝ) c, |P.eval α| ≤ B) :
    ‖(stageCutoffPoly (r := r) c h P hc hh hP0)‖ ≤ B := by
  refine (ContinuousMap.norm_le _ hB0).mpr fun ω ↦ ?_
  rw [stageCutoffPoly_apply]
  split_ifs with hω
  · have hα : ω.1 / h + c ∈ Set.Icc (0 : ℝ) c := by
      refine ⟨?_, ?_⟩
      · have : -c ≤ ω.1 / h := (le_div_iff₀ hh).mpr (by linarith)
        linarith
      · have : ω.1 / h ≤ 0 := (div_le_iff₀ hh).mpr (by linarith [ω.2.2])
        linarith
    simpa [Real.norm_eq_abs] using hB (ω.1 / h + c) hα
  · simp [hB0]

end TSRKMethod

end ConfluentHelpers

section Theorem35

variable {s : ℕ}

namespace TSRKMethod

/-- **Theorem 3.5 (consistency equivalence)**: Under uniform stage order $1$
(`HasUniformStageOrderCond 1`), a valid TSRK method has uniform order of consistency $2$ on
polynomial test equations if and only if $\Gamma_2(\alpha) = 0$ for all $\alpha \in [0, 1]$. -/
theorem uniformOrderTwo_consistency_iff (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} (hr : 0 < r) (hOrder1 : M.HasUniformStageOrderCond 1) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly 2).eval α = 0) ↔
      (let y : ℝ → ℝ := fun t ↦ t ^ 2
      let f : ℝ → HistorySpace r ℝ → ℝ := fun t _ ↦ 2 * t
      let N : ℝ → ℕ := fun _ ↦ 1
      let dErr : ℝ → ℕ → StageHistorySpace s r ℝ := fun h _ ↦
        if hh : 0 ≤ h then
          localDefect M hM f y 0 h hh 0
            (Continuous.continuousOn (by fun_prop))
            (Continuous.continuousOn (by fun_prop))
        else 0
      HasUniformConsistency dErr N (fun _ ↦ le_rfl) 2) := by
  simpa using M.uniformOrder_succ_consistency_iff hM hr 1 hOrder1

/-- **Theorem 3.5 (convergence equivalence)**: Under uniform stage order $1$ and zero-stability,
a valid TSRK method achieves uniform convergence of order $2$ for every smooth RFDE (with exact
order-2 starting history) if and only if $\Gamma_2(1) = 0$. (In contrast, $\Gamma_2(\alpha) = 0$
off $\alpha = 1$ is required for uniform consistency of order $2$ and for order-$3$ convergence,
but not for uniform convergence of order $2$.) -/
theorem uniformOrderTwo_convergence_iff (M : TSRKMethod s) (hM : M.IsBasicValid)
    (hZero : M.IsZeroStable) {r : ℝ} (hr : 0 < r) (hOrder1 : M.HasUniformStageOrderCond 1) :
    (M.gammaPoly 2).eval 1 = 0 ↔
      (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (f : ℝ → HistorySpace r E → E) (L : ℝ), IsRFDELipschitz f L →
        ∀ (a b t0 T : ℝ), t0 ≤ T → a < b →
        ∀ (φInit : HistorySpace r E) (y : ℝ → E),
          IsRFDESolution f a b φInit y →
          ContDiffOn ℝ 3 y (Set.Icc a b) →
          ∀ (K : ℝ), (∀ z ∈ Set.Icc a b,
            ‖iteratedDerivWithin 3 y (Set.Icc a b) z‖ ≤ K) →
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
                  ∃ hyk : ContinuousOn y
                      (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)),
                    qErr h k = globalError (exactStageSeq M hM y t0 h hh.le k hyk) (z h k)) →
                ((fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ 2)) →
                HasUniformStageConvergence qErr N (fun h ↦ by have := hN h; omega) 2 ∧
                  HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) 2) := by
  have h := M.uniformOrder_succ_convergence_iff hM hZero hr 1 hOrder1
  simpa only [show ((1 + 1 : ℕ) : ℕ) = 2 from rfl,
    show ((1 : ℕ) + 2 : WithTop ℕ∞) = 3 from by norm_num,
    show (1 + 2 : ℕ) = 3 from rfl] using h

/-- **Theorem 3.5 (sufficiency)**: If `M` satisfies `HasUniformStageOrderCond 1` and
$\Gamma_2(\alpha) = 0$ on $[0, 1]$, then `M` has uniform consistency of order $2$ and (under
zero-stability) uniform stage convergence and uniform convergence of order $2$. -/
theorem uniformOrderTwo_of_gamma_two (M : TSRKMethod s) (hM : M.IsBasicValid)
    (hOrder1 : M.HasUniformStageOrderCond 1)
    (hGamma2 : ∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly 2).eval α = 0)
    {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L : ℝ} (hf : IsRFDELipschitz f L) (hZero : M.IsZeroStable)
    {a b t0 T : ℝ} (ht0T : t0 ≤ T) {φInit : HistorySpace r E} {y : ℝ → E}
    (hSol : IsRFDESolution f a b φInit y) (hab : a < b)
    (hySmooth : ContDiffOn ℝ 3 y (Set.Icc a b))
    {K : ℝ} (hK : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 3 y (Set.Icc a b) z‖ ≤ K)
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
    (hStart : (fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ 2)) :
    HasUniformConsistency dErr (fun h ↦ N h) (fun h ↦ by have := hN h; omega) 2 ∧
      HasUniformStageConvergence qErr N (fun h ↦ by have := hN h; omega) 2 ∧
      HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) 2 := by
  have hGamma2_one : (M.gammaPoly 2).eval 1 = 0 := hGamma2 1 ⟨zero_le_one, le_rfl⟩
  have hy3 : ContDiffOn ℝ ((1 : ℕ) + 2 : WithTop ℕ∞) y (Set.Icc a b) := by
    simpa only [show ((1 : ℕ) + 2 : WithTop ℕ∞) = 3 from by norm_num] using hySmooth
  have hK3 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin (1 + 2) y (Set.Icc a b) z‖ ≤ K := by
    intro z hz; simpa using hK z hz
  have hUnifCons : HasUniformConsistency dErr N (fun h ↦ by have := hN h; omega) 2 := by
    refine M.uniformConsistency_of_hasUniformStageOrderCond_and_gamma hM hOrder1 hGamma2 hr hSol
      hab hy3 hK3 N _ hMesh dErr ?_
    have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
    exact (hSelf.and hdErr).mono fun h ⟨hh, hd⟩ n hn ↦ by
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
      have hnSub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
      have hlt : n - 1 < N h := by omega
      obtain ⟨hyPrev, hyCurr, hdEq⟩ := hd hh (n - 1) hlt
      exact ⟨hh, hyPrev, by simpa only [hnSub] using hyCurr, by simpa only [hnSub] using hdEq⟩
  have hConv := M.uniformOrder_succ_of_gamma_zero hM hOrder1 hGamma2_one hr hf hZero ht0T hSol hab
    hy3 hK3 hN hNh hMesh z hSteps qErr hqErr dErr hdErr hStart
  exact ⟨hUnifCons, hConv.1, hConv.2⟩

end TSRKMethod

end Theorem35

section Theorem36

variable {s : ℕ}

/-- Analytic second-order linearization estimate for an RFDE right-hand side $f(t, \varphi)$ whose
Fréchet derivative with respect to $\varphi$ exists everywhere and is globally $L_2$-Lipschitz in
$\varphi$: $\|f_\varphi(t, \varphi)\| \le L$ and
$\|f(t, \varphi) - f(t, \varphi - \xi) - f_\varphi(t, \varphi)\, \xi\| \le L_2 \|\xi\|^2$. -/
lemma norm_fderiv_le_and_quad_rem {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L L2 : ℝ} (hf : IsRFDELipschitz f L)
    (hL2 : 0 ≤ L2) (hfDiff : ∀ (t : ℝ) (φ : HistorySpace r E), DifferentiableAt ℝ (f t) φ)
    (hfLip2 : ∀ (t : ℝ) (φ ψ : HistorySpace r E),
      ‖fderiv ℝ (f t) φ - fderiv ℝ (f t) ψ‖ ≤ L2 * ‖φ - ψ‖)
    (t : ℝ) (φ ξ : HistorySpace r E) :
    ‖fderiv ℝ (f t) φ‖ ≤ L ∧
      ‖f t φ - f t (φ - ξ) - (fderiv ℝ (f t) φ) ξ‖ ≤ L2 * ‖ξ‖ ^ 2 := by
  constructor
  · let Lnn : NNReal := ⟨L, hf.1⟩
    have hLnn : (Lnn : ℝ) = L := rfl
    have hLipW : LipschitzWith Lnn (f t) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simpa only [hLnn, dist_eq_norm] using hf.2 t x y
    simpa only [hLnn] using norm_fderiv_le_of_lipschitz ℝ hLipW
  · let D := fderiv ℝ (f t) φ
    let γ : ℝ → HistorySpace r E := fun τ ↦ φ - τ • ξ
    let g : ℝ → E := fun τ ↦ f t (γ τ) - D (γ τ)
    have hγ : ∀ τ : ℝ, HasFDerivAt γ (0 - (ContinuousLinearMap.id ℝ ℝ).smulRight ξ) τ :=
      fun τ ↦ (hasFDerivAt_const φ τ).sub ((hasFDerivAt_id τ).smul_const ξ)
    have hA : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g ((fderiv ℝ (f t) (γ τ) - D) (-ξ)) (Set.Icc (0 : ℝ) 1) τ := by
      intro τ _
      have hDerivγ : ∀ (M0 : HistorySpace r E →L[ℝ] E),
          (M0.comp (0 - (ContinuousLinearMap.id ℝ ℝ).smulRight ξ)) 1 = M0 (-ξ) := fun M0 ↦ by
        simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
      have hfγ : HasDerivAt (fun x ↦ f t (γ x)) ((fderiv ℝ (f t) (γ τ)) (-ξ)) τ := by
        rw [← hDerivγ (fderiv ℝ (f t) (γ τ))]
        exact ((hfDiff t (γ τ)).hasFDerivAt.comp τ (hγ τ)).hasDerivAt
      have hDγ : HasDerivAt (fun x ↦ D (γ x)) (D (-ξ)) τ := by
        rw [← hDerivγ D]
        exact (D.hasFDerivAt.comp τ (hγ τ)).hasDerivAt
      exact (hfγ.sub hDγ).hasDerivWithinAt
    have hB : ∀ τ ∈ Set.Ico (0 : ℝ) 1,
        ‖(fderiv ℝ (f t) (γ τ) - D) (-ξ)‖ ≤ L2 * ‖ξ‖ ^ 2 := by
      intro τ hτ
      have hdiff : ‖γ τ - φ‖ ≤ ‖ξ‖ := by
        have hEq : γ τ - φ = -(τ • ξ) := by dsimp only [γ]; abel
        rw [hEq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
        exact mul_le_of_le_one_left (norm_nonneg ξ) hτ.2.le
      calc
        ‖(fderiv ℝ (f t) (γ τ) - D) (-ξ)‖
            ≤ ‖fderiv ℝ (f t) (γ τ) - D‖ * ‖-ξ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L2 * ‖γ τ - φ‖) * ‖ξ‖ := by
            rw [norm_neg]
            exact mul_le_mul_of_nonneg_right (hfLip2 t (γ τ) φ) (norm_nonneg ξ)
        _ ≤ (L2 * ‖ξ‖) * ‖ξ‖ := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hL2) (norm_nonneg ξ)
        _ = L2 * ‖ξ‖ ^ 2 := by ring
    have hMVT := norm_image_sub_le_of_norm_deriv_le_segment' hA hB 1
      (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩)
    rw [norm_sub_rev] at hMVT
    have heq : g 0 - g 1 = f t φ - f t (φ - ξ) - D ξ := by
      dsimp only [g, γ]
      simp only [zero_smul, sub_zero, one_smul, map_sub]
      abel
    rw [heq, sub_zero, mul_one] at hMVT
    exact hMVT

namespace TSRKMethod

/-- Repaired algebraic conditions for uniform order $3$ (Theorem 3.6):
1. Uniform stage order $1$ (`HasUniformStageOrderCond 1`);
2. $\Gamma_2(\alpha) = 0$ and $\Gamma_3(\alpha) = 0$ for all $\alpha \in [0, 1]$;
3. Both confluent sums vanish for every distinct node $c_m^* = c_m$, $\alpha \in [0, 1]$, and
   $\beta \in [0, c_m]$:
   $\sum_{c_i = c_m} b_i(\alpha)\, \Gamma_{i, 2}(\beta) = 0$ and
   $\sum_{c_i = c_m} \widetilde{b}_i(\alpha)\, \Gamma_{i, 2}(\beta) = 0$. -/
def HasOrderThreeCond (M : TSRKMethod s) : Prop :=
  M.HasUniformStageOrderCond 1 ∧
  (∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly 2).eval α = 0) ∧
  (∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly 3).eval α = 0) ∧
  (∀ (m : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
    M.confluentSum1 M.b (fun i ↦ M.gammaStagePoly i.castSucc 2) m α β = 0) ∧
  (∀ (m : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
    M.confluentSum1 M.bTilde (fun i ↦ M.gammaStagePoly i.castSucc 2) m α β = 0)

lemma hasOrderThreeCond_def (M : TSRKMethod s) :
    M.HasOrderThreeCond ↔
      M.HasUniformStageOrderCond 1 ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly 2).eval α = 0) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly 3).eval α = 0) ∧
      (∀ (m : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
        M.confluentSum1 M.b (fun i ↦ M.gammaStagePoly i.castSucc 2) m α β = 0) ∧
      (∀ (m : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
        M.confluentSum1 M.bTilde (fun i ↦ M.gammaStagePoly i.castSucc 2) m α β = 0) :=
  Iff.rfl

/-- Continuous cutoff vector-valued history function
$\theta \mapsto \mathrm{cutoff}(c, h, P)(\theta) \cdot v$ in `HistorySpace r E`. -/
noncomputable def cutoffVec {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c h : ℝ) (P : Polynomial ℝ) (hc : 0 ≤ c) (hh : 0 < h) (hP0 : P.eval 0 = 0) (v : E) :
    HistorySpace r E where
  toFun ω := stageCutoffPoly c h P hc hh hP0 ω • v
  continuous_toFun := ((stageCutoffPoly c h P hc hh hP0).continuous).smul continuous_const

@[simp, grind =] lemma cutoffVec_apply {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c h : ℝ) (P : Polynomial ℝ) (hc : 0 ≤ c) (hh : 0 < h) (hP0 : P.eval 0 = 0) (v : E)
    (ω : Set.Icc (-r) 0) :
    cutoffVec c h P hc hh hP0 v ω = stageCutoffPoly c h P hc hh hP0 ω • v := rfl

lemma norm_cutoffVec_le {r c h : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Polynomial ℝ) (hc : 0 ≤ c) (hh : 0 < h) (hP0 : P.eval 0 = 0) (v : E) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ α ∈ Set.Icc (0 : ℝ) c, |P.eval α| ≤ B) :
    ‖(cutoffVec (r := r) c h P hc hh hP0 v)‖ ≤ B * ‖v‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg hB0 (norm_nonneg v))).mpr fun ω ↦ ?_
  rw [cutoffVec_apply, norm_smul]
  have h1 : ‖stageCutoffPoly (r := r) c h P hc hh hP0 ω‖ ≤ B := by
    refine (ContinuousMap.norm_coe_le_norm _ ω).trans ?_
    exact norm_stageCutoffPoly_le P hc hh hP0 hB0 hB
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg v)

/-- Collapses any weighted sum $\sum_{j=1}^s w_j \, D_j(\mathrm{cutoffVec}(c_j, h, P_j, v))$ to $0$
when the operator $D_j = F(c_j)$ depends on $j$ only through $c_j$ and the weights annihilate each
abscissa fiber $\sum_{c_j = c_m} w_j P_j(\beta) = 0$ for $\beta \in [0, c_m]$. -/
lemma sum_weight_smul_op_cutoffVec_eq_zero (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ℝ → HistorySpace r E →L[ℝ] E) (h : ℝ) (hh : 0 < h)
    (P : Fin s → Polynomial ℝ) (hP0 : ∀ j, (P j).eval 0 = 0) (v : E) (w : Fin s → ℝ)
    (hVan : ∀ (m : Fin s), ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
      (∑ j : Fin s, if M.c j = M.c m then w j * (P j).eval β else 0) = 0) :
    ∑ j : Fin s, w j • D (M.c j) (cutoffVec (M.c j) h (P j) (hM.1 j) hh (hP0 j) v) = 0 := by
  classical
  have hFib := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin s)))
    (t := Finset.univ.image M.c) (g := M.c)
    (fun j _ ↦ Finset.mem_image_of_mem M.c (Finset.mem_univ j))
    (fun j ↦ w j • D (M.c j) (cutoffVec (M.c j) h (P j) (hM.1 j) hh (hP0 j) v))).symm
  rw [hFib]
  refine Finset.sum_eq_zero fun cVal hcVal ↦ ?_
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hcVal
  have hSame : ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ M.c j = M.c m),
      w j • D (M.c j) (cutoffVec (r := r) (M.c j) h (P j) (hM.1 j) hh (hP0 j) v) =
      D (M.c m) (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ M.c j = M.c m),
        w j • cutoffVec (r := r) (M.c m) h (P j) (hM.1 m) hh (hP0 j) v) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hcm : M.c j = M.c m := (Finset.mem_filter.mp hj).2
    rw [← ContinuousLinearMap.map_smul]
    congr 2
    ext ω
    simp [cutoffVec_apply, stageCutoffPoly_apply, hcm]
  rw [hSame]
  have hArg0 : (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ M.c j = M.c m),
      w j • cutoffVec (r := r) (M.c m) h (P j) (hM.1 m) hh (hP0 j) v) = 0 := by
    ext ω
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    change (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ M.c j = M.c m),
      w j • (cutoffVec (r := r) (M.c m) h (P j) (hM.1 m) hh (hP0 j) v ω)) = 0
    by_cases hω : -M.c m * h ≤ ω.1
    · have hβ : ω.1 / h + M.c m ∈ Set.Icc (0 : ℝ) (M.c m) := by
        refine ⟨?_, ?_⟩
        · have : -M.c m ≤ ω.1 / h := (le_div_iff₀ hh).mpr (by linarith)
          linarith
        · have : ω.1 / h ≤ 0 := (div_le_iff₀ hh).mpr (by linarith [ω.2.2])
          linarith
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin s ↦ M.c j = M.c m),
          w j • cutoffVec (r := r) (M.c m) h (P j) (hM.1 m) hh (hP0 j) v ω =
            (w j * (P j).eval (ω.1 / h + M.c m)) • v := fun j _ ↦ by
        rw [cutoffVec_apply, stageCutoffPoly_of_ge _ h _ _ hh _ hω, smul_smul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
      have hSumEq : ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ M.c j = M.c m),
          w j * (P j).eval (ω.1 / h + M.c m) =
          ∑ j : Fin s, if M.c j = M.c m then w j * (P j).eval (ω.1 / h + M.c m) else 0 := by
        rw [Finset.sum_filter]
      rw [hSumEq, hVan m (ω.1 / h + M.c m) hβ, zero_smul]
    · push Not at hω
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [cutoffVec_apply, stageCutoffPoly_of_le _ h _ _ hh _ hω.le, zero_smul, smul_zero]
  rw [hArg0, map_zero]

/-- Uniform polynomial evaluation bound on a compact interval $[0, c]$. -/
lemma exists_poly_bound_Icc (P : Polynomial ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α ∈ Set.Icc (0 : ℝ) c, |P.eval α| ≤ B := by
  have hne : (Set.Icc (0 : ℝ) c).Nonempty := ⟨0, ⟨le_rfl, hc⟩⟩
  obtain ⟨α0, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne P.continuous.abs.continuousOn
  exact ⟨|P.eval α0|, abs_nonneg _, fun α hα ↦ hmax hα⟩

/-- Auxiliary stage-perturbation sequence $\xi^{[n]}$ for Theorem 3.6: $\xi^{[0]} = 0$, and for
$k = n + 1$ ($n \ge 0$), $\xi^{[n+1], j} = -\Gamma_{j,2}(\cdot)\, h^2\, y''(t_n)$ on
$[-c_j h, 0]$ for $j = 1, \dots, s$ and $0$ in slots $s+1, s+2$. -/
private noncomputable def orderThreeStageVec (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ → E) (a b t0 : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) (ω : Set.Icc (-r) 0)
    (idx : Fin (s + 2)) : E :=
  if hi : idx.val < s then
    -(stageCutoffPoly (r := r) (M.c ⟨idx.val, hi⟩) h
      (M.gammaStagePoly (⟨idx.val, hi⟩ : Fin s).castSucc 2)
      (hM.1 ⟨idx.val, hi⟩) hh
      (M.gammaStagePoly_eval_zero hM (⟨idx.val, hi⟩ : Fin s).castSucc (by omega)) ω * h ^ 2) •
      iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (n : ℝ) * h)
  else 0

private noncomputable def orderThreeXi (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ → E) (a b t0 : ℝ) (h : ℝ) (k : ℕ) : StageHistorySpace s r E :=
  if hh : 0 < h then
    match k with
    | 0 => 0
    | n + 1 =>
      { toFun := orderThreeStageVec M hM y a b t0 hh n
        continuous_toFun := by
          rw [continuous_pi_iff]
          intro idx
          dsimp only [orderThreeStageVec]
          split_ifs with hi
          · refine Continuous.smul ?_ continuous_const
            refine Continuous.neg ?_
            exact (stageCutoffPoly (r := r) (M.c ⟨idx.val, hi⟩) h
              (M.gammaStagePoly (⟨idx.val, hi⟩ : Fin s).castSucc 2) (hM.1 ⟨idx.val, hi⟩) hh
              (M.gammaStagePoly_eval_zero hM (⟨idx.val, hi⟩ : Fin s).castSucc
                (by omega))).continuous.mul continuous_const
          · exact continuous_const }
  else 0

private lemma orderThreeXi_apply_castSucc_castSucc (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ → E) (a b t0 : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) (ω : Set.Icc (-r) 0) (j : Fin s) :
    orderThreeXi M hM y a b t0 h (n + 1) ω j.castSucc.castSucc =
      -(stageCutoffPoly (M.c j) h (M.gammaStagePoly j.castSucc 2) (hM.1 j) hh
        (M.gammaStagePoly_eval_zero hM j.castSucc (by omega)) ω * h ^ 2) •
        iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (n : ℝ) * h) := by
  simp only [orderThreeXi, hh, ↓reduceDIte, ContinuousMap.coe_mk, orderThreeStageVec,
    Fin.val_castSucc, Fin.is_lt, Fin.eta]

private lemma orderThreeXi_stageComponent_castSucc (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ → E) (a b t0 : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) (j : Fin s) :
    stageComponent (orderThreeXi (r := r) M hM y a b t0 h (n + 1)) j.castSucc.castSucc =
      (-h ^ 2) • cutoffVec (M.c j) h (M.gammaStagePoly j.castSucc 2) (hM.1 j) hh
        (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
        (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (n : ℝ) * h)) := by
  ext ω
  rw [stageComponent_apply, orderThreeXi_apply_castSucc_castSucc M hM y a b t0 hh,
    ContinuousMap.smul_apply, cutoffVec_apply, smul_smul]
  congr 1
  ring

private lemma orderThreeXi_zero (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ → E) (a b t0 h : ℝ) :
    orderThreeXi (r := r) M hM y a b t0 h 0 = 0 := by
  by_cases hh : 0 < h <;> simp [orderThreeXi, hh]

private lemma orderThreeXi_out (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ → E) (a b t0 h : ℝ) (k : ℕ) (ω : Set.Icc (-r) 0) :
    orderThreeXi M hM y a b t0 h k ω (Fin.last s).castSucc = 0 := by
  by_cases hh : 0 < h
  · cases k
    · simp [orderThreeXi, hh]
    · simp only [orderThreeXi, hh, ↓reduceDIte, ContinuousMap.coe_mk, orderThreeStageVec,
        Fin.val_castSucc, Fin.val_last]
      split_ifs <;> [omega; rfl]
  · simp [orderThreeXi, hh]

private lemma orderThreeXi_pt (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ → E) (a b t0 h : ℝ) (k : ℕ) (ω : Set.Icc (-r) 0) :
    orderThreeXi M hM y a b t0 h k ω (Fin.last (s + 1)) = 0 := by
  by_cases hh : 0 < h
  · cases k
    · simp [orderThreeXi, hh]
    · simp only [orderThreeXi, hh, ↓reduceDIte, ContinuousMap.coe_mk, orderThreeStageVec,
        Fin.val_last]
      split_ifs <;> [omega; rfl]
  · simp [orderThreeXi, hh]

private lemma orderThree_hy_mono {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {φInit : HistorySpace r E} {y : ℝ → E} {a b t0 maxNode h N : ℝ}
    (hSol : IsRFDESolution f a b φInit y) (hr : 0 < r) (hh : 0 ≤ h)
    (ht0rh : a ≤ t0 - r - h) (hbHi : t0 + (N + maxNode) * h ≤ b)
    {k : ℕ} (hk : (k : ℝ) ≤ N) :
    ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + maxNode) * h)) :=
  hSol.1.mono fun _ hx ↦ ⟨by linarith [hr.le, ht0rh, hx.1], hx.2.trans (by nlinarith)⟩

private noncomputable def orderThreeRem (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ)
    {φInit : HistorySpace r E} (hSol : IsRFDESolution f a b φInit y) (N : ℝ → ℕ)
    (h : ℝ) (k : ℕ) : StageHistorySpace s r E :=
  let ξ := orderThreeXi M hM y a b t0
  if hh : 0 < h then
    match k with
    | 0 => 0
    | n + 1 =>
      if hOk : n < N h ∧ a ≤ t0 - r - h ∧ t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b then
        let hyPrev : ContinuousOn y
            (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h)) :=
          orderThree_hy_mono hSol hr hh.le hOk.2.1 hOk.2.2 (Nat.cast_le.mpr hOk.1.le)
        let hyCurr : ContinuousOn y
            (Set.Icc (t0 - r - h) (t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h)) :=
          orderThree_hy_mono hSol hr hh.le hOk.2.1 hOk.2.2 (by exact_mod_cast hOk.1)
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
                    simp only [Pi.smul_apply, matVecMul_matATilde_castSucc]
                    refine continuous_const.smul (continuous_sum_finset _ fun j _ ↦ ?_)
                    exact ((M.continuous_aTildeShiftedExt hM hh.ne' i j).comp
                      continuous_subtype_val).smul continuous_const
                  have hc2 : Continuous (fun ω : Set.Icc (-r) 0 ↦
                      (h • matVecMul (M.matA h ω.1) corrCurr) i.castSucc) := by
                    simp only [Pi.smul_apply, matVecMul_matA_castSucc]
                    refine continuous_const.smul (continuous_sum_finset _ fun j _ ↦ ?_)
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
                  rw [matVecMul_matATilde_castSucc]
                  refine Finset.sum_eq_zero fun j _ ↦ ?_
                  rw [M.aTildeShiftedExt_of_ge h i j hω.le, harg, M.aTildeExt_eval_zero hM i j,
                    zero_smul]
                have hA0 : matVecMul (M.matA h ω.1) corrCurr i.castSucc = 0 := by
                  rw [matVecMul_matA_castSucc]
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
                    · simp only [cExt_castSucc] at hω
                      simp only [exactStageSeq_apply_castSucc_castSucc, ← hω, Nat.cast_add,
                        Nat.cast_one]
                      congr 1; ring
                    · simp only [cExt_last] at hω
                      simp only [exactStageSeq_apply_last_castSucc, ← hω, Nat.cast_add,
                        Nat.cast_one]
                      congr 1; ring
                  have hAT0' : matVecMul (M.matATilde h ω.1)
                      (M.stageRHS f (t0 + (n : ℝ) * h) h
                        (stageComponent ZPrev)) i.castSucc = 0 := by
                    rw [matVecMul_matATilde_castSucc]
                    refine Finset.sum_eq_zero fun j _ ↦ ?_
                    rw [M.aTildeShiftedExt_of_ge h i j hω.le, harg, M.aTildeExt_eval_zero hM i j,
                      zero_smul]
                  have hA0' : matVecMul (M.matA h ω.1)
                      (M.stageRHS f (t0 + (n : ℝ) * h + h) h
                        (stageComponent ZCurr)) i.castSucc = 0 := by
                    rw [matVecMul_matA_castSucc]
                    refine Finset.sum_eq_zero fun j _ ↦ ?_
                    rw [M.aShiftedExt_of_ge h i j hω.le, harg, M.aExt_eval_zero hM i j, zero_smul]
                  simp only [Pi.add_apply, Pi.smul_apply, matVecMul_matM_castSucc,
                    M.uShiftedExt_of_ge h i hω.le, harg, M.uExt_eval_zero hM i,
                    exactStageSeq_apply_last, hZPrev0, hZCurrVal]
                  dsimp only [ZPrev, ZCurr] at hAT0' hA0'
                  rw [hAT0', hA0']
                  simp
                have hξ0 : ξ h (n + 1) ω i.castSucc = 0 := by
                  dsimp only [ξ]
                  obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
                  · rw [orderThreeXi_apply_castSucc_castSucc M hM y a b t0 hh n ω j]
                    rw [cExt_castSucc] at hω
                    rw [stageCutoffPoly_of_le _ h _ _ hh _ hω.ge]
                    simp
                  · exact orderThreeXi_out M hM y a b t0 h (n + 1) ω
                rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
                  Pi.smul_apply, hAT0, hA0, hd0, hξ0, smul_zero, add_zero, add_zero, sub_zero,
                  smul_zero]
            · simp only [Fin.lastCases_last]
              exact continuous_const }
      else 0
  else 0

private lemma orderThreeRem_apply_ge (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ)
    {φInit : HistorySpace r E} (hSol : IsRFDESolution f a b φInit y) (N : ℝ → ℕ)
    {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : n < N h)
    (hBox : a ≤ t0 - r - h ∧ t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b)
    (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h)))
    (hyCurr : ContinuousOn y
      (Set.Icc (t0 - r - h) (t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h)))
    (i : Fin (s + 1)) (ω : Set.Icc (-r) 0) (hω : -M.cExt i * h ≤ ω.1) :
    let ξ := orderThreeXi M hM y a b t0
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
    (h • orderThreeRem M hM hr f y a b t0 hSol N h (n + 1) ω) i.castSucc := by
  have hOk : n < N h ∧ a ≤ t0 - r - h ∧ t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b := ⟨hn, hBox⟩
  simp only [orderThreeRem, hh, ↓reduceDIte, hOk, and_self, Fin.lastCases_castSucc, hω, ↓reduceIte,
    ContinuousMap.coe_mk, Pi.smul_apply]
  rw [smul_inv_smul₀ hh.ne']

private lemma orderThreeRem_apply_last (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ)
    {φInit : HistorySpace r E} (hSol : IsRFDESolution f a b φInit y) (N : ℝ → ℕ)
    {h : ℝ} (hh : 0 < h) (n : ℕ) (ω : Set.Icc (-r) 0) :
    orderThreeRem M hM hr f y a b t0 hSol N h (n + 1) ω (Fin.last (s + 1)) = 0 := by
  by_cases hOk : n < N h ∧ a ≤ t0 - r - h ∧ t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b <;>
    simp [orderThreeRem, hh, hOk]

/-- **Theorem 3.6 (repaired)**: Under zero-stability, exact order-$3$ starting values
$\vvvert q^{[0]} \vvvert = O(h^3)$, and `HasOrderThreeCond` (uniform stage order $1$,
$\Gamma_2 = 0$, $\Gamma_3 = 0$, and both confluent conditions
$\sum_{c_i = c_m^*} b_i(\alpha)\, \Gamma_{i,2}(\beta) = 0$ and
$\sum_{c_i = c_m^*} \widetilde{b}_i(\alpha)\, \Gamma_{i,2}(\beta) = 0$), a valid TSRK method
attains uniform convergence of order $3$ for every smooth RFDE solution whose right-hand side
$f(t, \cdot)$ is Fréchet-differentiable with globally Lipschitz derivative. -/
theorem uniformOrderThree_of_hasOrderThreeCond (M : TSRKMethod s) (hM : M.IsBasicValid)
    (hOrd3 : M.HasOrderThreeCond)
    {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L L2 : ℝ} (hf : IsRFDELipschitz f L)
    (hL2 : 0 ≤ L2) (hfDiff : ∀ (t : ℝ) (φ : HistorySpace r E), DifferentiableAt ℝ (f t) φ)
    (hfLip2 : ∀ (t : ℝ) (φ ψ : HistorySpace r E),
      ‖fderiv ℝ (f t) φ - fderiv ℝ (f t) ψ‖ ≤ L2 * ‖φ - ψ‖)
    (hZero : M.IsZeroStable) {a b t0 T : ℝ} (ht0T : t0 ≤ T) {φInit : HistorySpace r E}
    {y : ℝ → E} (hSol : IsRFDESolution f a b φInit y) (hab : a < b)
    (hySmooth : ContDiffOn ℝ 4 y (Set.Icc a b))
    {K4 : ℝ} (hK4 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 4 y (Set.Icc a b) z‖ ≤ K4)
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
    (hStart : (fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ 3)) :
    HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) 3 := by
  obtain ⟨hOrd1, hG2, hG3, hbConf, hbTConf⟩ := hOrd3
  have hy3 : ContDiffOn ℝ 3 y (Set.Icc a b) :=
    hySmooth.of_le (by exact_mod_cast (by omega : 3 ≤ 4))
  obtain ⟨K3, hK3⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hySmooth.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : 3 ≤ 4))
      (uniqueDiffOn_Icc hab))
  obtain ⟨K2, hK2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hySmooth.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : 2 ≤ 4))
      (uniqueDiffOn_Icc hab))
  have hK2_nn : 0 ≤ K2 := le_trans (norm_nonneg _) (hK2 a (Set.left_mem_Icc.mpr hab.le))
  obtain ⟨C3, hC3_0, hTay3⟩ := localDefect_taylor_expansion M hM hSol hab
    (t0 := t0) (by omega : 1 ≤ 3) hy3 hK3
  obtain ⟨C4, hC4_0, hTay4⟩ := localDefect_taylor_expansion M hM hSol hab
    (t0 := t0) (by omega : 1 ≤ 4) hySmooth hK4
  have hGammB : ∀ j : Fin s, ∃ Bj : ℝ, 0 ≤ Bj ∧
      ∀ β ∈ Set.Icc (0 : ℝ) (M.c j), |(M.gammaStagePoly j.castSucc 2).eval β| ≤ Bj :=
    fun j ↦ exists_poly_bound_Icc (M.gammaStagePoly j.castSucc 2) (hM.1 j)
  choose Bg hBg0 hBg using hGammB
  let Bmax : ℝ := ∑ j : Fin s, Bg j
  have hBmax0 : 0 ≤ Bmax := Finset.sum_nonneg fun j _ ↦ hBg0 j
  have hBgLe : ∀ j : Fin s, Bg j ≤ Bmax := fun j ↦
    Finset.single_le_sum (fun i _ ↦ hBg0 i) (Finset.mem_univ j)
  obtain ⟨CAT, hCAT0, hCAT⟩ := M.exists_norm_matATilde_le
  obtain ⟨CA, hCA0, hCA⟩ := M.exists_norm_matA_le
  let ξ : ℝ → ℕ → StageHistorySpace s r E := fun h k ↦ orderThreeXi M hM y a b t0 h k
  let rem := orderThreeRem M hM hr f y a b t0 hSol N
  have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
  have hyEv : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (k : ℕ), k ≤ N h →
      ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)) :=
    (hSelf.and hMesh).mono fun h ⟨hh, _, ht0rh, _, hbHi⟩ k hk ↦
      orderThree_hy_mono hSol hr hh.le ht0rh.1 hbHi (Nat.cast_le.mpr hk)
  have hPert := M.perturbation_gronwall_bound hM hr.le hf hZero ht0T hN hNh hyEv z hSteps
    (p := 3) (by omega) qErr hqErr ξ rem
    (Filter.Eventually.of_forall fun h k _ ω ↦ orderThreeXi_out M hM y a b t0 h k ω)
    (Filter.Eventually.of_forall fun h k _ ω ↦ orderThreeXi_pt M hM y a b t0 h k ω)
    ?hRemGe ?hRemLt ?hRemLast ?hStartW ?hUnifRem ?hDiscRem
  · exact hPert.2
  case hRemGe =>
    exact hMesh.mono fun h ⟨_, ht0rh, _, hbHi⟩ hh n hn hyPrev hyCurr i ω hω ↦
      orderThreeRem_apply_ge M hM hr f y a b t0 hSol N hh hn ⟨ht0rh.1, hbHi⟩
        hyPrev hyCurr i ω hω
  case hRemLt =>
    refine Filter.Eventually.of_forall fun h hh n hn i ω hω ↦ ?_
    dsimp only [ξ]
    revert hω
    refine Fin.lastCases ?_ ?_ i
    · intro _; exact orderThreeXi_out M hM y a b t0 h (n + 1) ω
    · intro j hω
      rw [orderThreeXi_apply_castSucc_castSucc M hM y a b t0 hh n ω j]
      rw [cExt_castSucc] at hω
      rw [stageCutoffPoly_of_le _ h _ _ hh _ hω]
      simp
  case hRemLast =>
    exact Filter.Eventually.of_forall fun h hh n _ ω ↦
      orderThreeRem_apply_last M hM hr f y a b t0 hSol N hh n ω
  case hStartW =>
    simpa only [ξ, orderThreeXi_zero, sub_zero] using hStart
  case hUnifRem =>
    rw [hasUniformStageConsistency_def, Asymptotics.isBigO_iff]
    let Cu : ℝ := (CAT + CA) * L * (Bmax * K2) + C3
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
      fun k hk ↦ hSol.1.mono fun x hx ↦ ⟨by linarith [hr.le, ht0rh.1, hx.1], hx.2.trans (by
        have hkn : (k : ℝ) ≤ (N h : ℝ) := Nat.cast_le.mpr hk
        nlinarith [hh.le])⟩
    have hξNorm : ∀ k : ℕ, k ≤ N h → ‖ξ h k‖ ≤ Bmax * K2 * h ^ 2 := by
      intro k hk
      refine norm_stageHistorySpace_le _
        (mul_nonneg (mul_nonneg hBmax0 hK2_nn) (pow_nonneg hh.le 2)) fun ω idx ↦ ?_
      cases k with
      | zero =>
        rw [show ξ h 0 = 0 from orderThreeXi_zero M hM y a b t0 h, ContinuousMap.zero_apply,
          Pi.zero_apply, norm_zero]
        exact mul_nonneg (mul_nonneg hBmax0 hK2_nn) (pow_nonneg hh.le 2)
      | succ m =>
        refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) idx
        · rw [orderThreeXi_pt, norm_zero]
          exact mul_nonneg (mul_nonneg hBmax0 hK2_nn) (pow_nonneg hh.le 2)
        · rw [orderThreeXi_out, norm_zero]
          exact mul_nonneg (mul_nonneg hBmax0 hK2_nn) (pow_nonneg hh.le 2)
        · dsimp only [ξ]
          rw [orderThreeXi_apply_castSucc_castSucc M hM y a b t0 hh m ω j, norm_smul,
            Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hh.le 2)]
          have hPoly : |stageCutoffPoly (M.c j) h (M.gammaStagePoly j.castSucc 2) (hM.1 j) hh
              (M.gammaStagePoly_eval_zero hM j.castSucc (by omega)) ω| ≤ Bmax :=
            ((ContinuousMap.norm_coe_le_norm _ ω).trans
              (norm_stageCutoffPoly_le _ _ hh _ (hBg0 j) (hBg j))).trans (hBgLe j)
          have hmLo : a ≤ t0 + (m : ℝ) * h := by
            have : (0 : ℝ) ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh.le
            linarith
          have hmHi : t0 + (m : ℝ) * h ≤ b := by
            have : (m : ℝ) ≤ (N h : ℝ) := by exact_mod_cast (by omega : m ≤ N h)
            have h1 : 1 ≤ M.maxAbsNode := M.one_le_maxAbsNode
            nlinarith
          have hY2 := hK2 (t0 + (m : ℝ) * h) ⟨hmLo, hmHi⟩
          calc
            _ ≤ Bmax * h ^ 2 * K2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hPoly (pow_nonneg hh.le 2)) hY2
                (norm_nonneg _) (mul_nonneg hBmax0 (pow_nonneg hh.le 2))
            _ = Bmax * K2 * h ^ 2 := by ring
    have hSupNn : 0 ≤ Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr (by have := hN h; omega)) (fun n ↦ ‖rem h n‖) :=
      (norm_nonneg _).trans
        (Finset.le_sup' (fun n ↦ ‖rem h n‖) (Finset.left_mem_Icc.mpr (by have := hN h; omega)))
    rw [Real.norm_eq_abs, abs_of_nonneg hSupNn, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hh.le (3 - 1))]
    rw [Finset.sup'_le_iff]
    intro k hk
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hn : n < N h := by omega
    have hOk : n < N h ∧ a ≤ t0 - r - h ∧ t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b :=
      ⟨hn, ht0rh.1, hbHi⟩
    have hCuNn : 0 ≤ Cu * h ^ (3 - 1) :=
      mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (add_nonneg hCAT0 hCA0) hf.1)
        (mul_nonneg hBmax0 hK2_nn)) hC3_0) (pow_nonneg hh.le _)
    refine norm_stageHistorySpace_le _ hCuNn fun ω idx ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) idx
    · simp only [rem, orderThreeRem, hh, ↓reduceDIte, hOk, and_self, ContinuousMap.coe_mk,
        Fin.lastCases_last, norm_zero]
      exact hCuNn
    · by_cases hω : -M.cExt i * h ≤ ω.1
      · simp only [rem, orderThreeRem, hh, ↓reduceDIte, hOk, and_self, ContinuousMap.coe_mk,
          Fin.lastCases_castSucc, hω, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hh]
        have h1 : ‖(h • matVecMul (M.matATilde h ω.1)
            (M.stageRHS f (t0 + (n : ℝ) * h) h
              (stageComponent (exactStageSeq M hM y t0 h hh.le n (hy_h n hn.le))) -
            M.stageRHS f (t0 + (n : ℝ) * h) h
              (stageComponent (exactStageSeq M hM y t0 h hh.le n (hy_h n hn.le) - ξ h n))))
            i.castSucc‖ ≤
            h * (CAT * (L * (Bmax * K2 * h ^ 2))) := by
          rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
          refine mul_le_mul_of_nonneg_left ?_ hh.le
          refine (norm_le_pi_norm _ i.castSucc).trans ((norm_matVecMul_le _ _).trans ?_)
          have hATω := hCAT hh ω.2.2
          have hLip := M.norm_stageRHS_sub_le hf (t0 + (n : ℝ) * h) h
            (exactStageSeq M hM y t0 h hh.le n (hy_h n hn.le))
            (exactStageSeq M hM y t0 h hh.le n (hy_h n hn.le) - ξ h n)
          rw [sub_sub_cancel] at hLip
          exact mul_le_mul hATω (hLip.trans (mul_le_mul_of_nonneg_left (hξNorm n hn.le) hf.1))
            (norm_nonneg _) hCAT0
        have h2 : ‖(h • matVecMul (M.matA h ω.1)
            (M.stageRHS f (t0 + (n : ℝ) * h + h) h
              (stageComponent (exactStageSeq M hM y t0 h hh.le (n + 1) (hy_h (n + 1) hn))) -
            M.stageRHS f (t0 + (n : ℝ) * h + h) h
              (stageComponent (exactStageSeq M hM y t0 h hh.le (n + 1) (hy_h (n + 1) hn) -
                ξ h (n + 1))))) i.castSucc‖ ≤
            h * (CA * (L * (Bmax * K2 * h ^ 2))) := by
          rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
          refine mul_le_mul_of_nonneg_left ?_ hh.le
          refine (norm_le_pi_norm _ i.castSucc).trans ((norm_matVecMul_le _ _).trans ?_)
          have hAω := hCA hh ω.2.2
          have hLip := M.norm_stageRHS_sub_le hf (t0 + (n : ℝ) * h + h) h
            (exactStageSeq M hM y t0 h hh.le (n + 1) (hy_h (n + 1) hn))
            (exactStageSeq M hM y t0 h hh.le (n + 1) (hy_h (n + 1) hn) - ξ h (n + 1))
          rw [sub_sub_cancel] at hLip
          exact mul_le_mul hAω (hLip.trans (mul_le_mul_of_nonneg_left (hξNorm (n + 1) hn) hf.1))
            (norm_nonneg _) hCA0
        set α : ℝ := ω.1 / h + M.cExt i
        have hα : α ∈ Set.Icc (0 : ℝ) (M.cExt i) := by
          refine ⟨?_, ?_⟩
          · have : -M.cExt i ≤ ω.1 / h := (le_div_iff₀ hh).mpr (by linarith)
            linarith
          · have : ω.1 / h ≤ 0 := (div_le_iff₀ hh).mpr (by linarith [ω.2.2])
            linarith
        have hωEq : (α - M.cExt i) * h = ω.1 := by dsimp only [α]; field_simp [hh.ne']; ring
        have hωMem : (α - M.cExt i) * h ∈ Set.Icc (-r) 0 := by rw [hωEq]; exact ω.2
        have hnLo : a ≤ t0 + (n : ℝ) * h - h := by
          have : (0 : ℝ) ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.le
          linarith
        have hnHi : t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h ≤ b := by
          have : ((n + 1 : ℕ) : ℝ) ≤ (N h : ℝ) := by exact_mod_cast hn
          nlinarith
        have hT := hTay3 h hh hStepBound n hnLo hnHi (hy_h n hn.le) (hy_h (n + 1) hn) i
          α hα hωMem
        have hSub : (⟨(α - M.cExt i) * h, hωMem⟩ : Set.Icc (-r) 0) = ω := Subtype.ext hωEq
        rw [hSub] at hT
        have hSplit :
            ∑ k ∈ Finset.Icc 1 (3 - 1),
              ((M.gammaStagePoly i k).eval α * h ^ k) •
                iteratedDerivWithin k y (Set.Icc a b) (t0 + (n : ℝ) * h) =
            -((ξ h (n + 1) ω) i.castSucc) := by
          have h12 : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
          rw [h12, Finset.sum_pair (by omega : 1 ≠ 2)]
          have hk1_zero : (M.gammaStagePoly i 1).eval α = 0 :=
            (M.hasUniformStageOrderCond_iff_ext 1).mp hOrd1 1 (by simp) i α hα
          simp only [hk1_zero, zero_mul, zero_smul, zero_add]
          obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
          · dsimp only [ξ]
            rw [orderThreeXi_apply_castSucc_castSucc M hM y a b t0 hh n ω j]
            rw [cExt_castSucc] at hω
            rw [stageCutoffPoly_of_ge _ h _ _ hh _ hω]
            simp only [α, cExt_castSucc]
            rw [neg_smul, neg_neg]
          · have hα' : α ∈ Set.Icc (0 : ℝ) 1 := by simpa using hα
            have hG2α : (M.gammaStagePoly (Fin.last s) 2).eval α = 0 := hG2 α hα'
            dsimp only [ξ]
            rw [hG2α, zero_mul, zero_smul, orderThreeXi_out, neg_zero]
        rw [hSplit, ← sub_eq_add_neg] at hT
        have h3 : ‖(h • localDefect M hM f y t0 h hh.le n (hy_h n hn.le)
            (hy_h (n + 1) hn) ω - ξ h (n + 1) ω) i.castSucc‖ ≤ C3 * h ^ 3 := by
          simpa only [Pi.sub_apply, Pi.smul_apply] using hT
        let corrPrev' := M.stageRHS f (t0 + (n : ℝ) * h) h
            (stageComponent (exactStageSeq M hM y t0 h hh.le n (hy_h n hn.le))) -
          M.stageRHS f (t0 + (n : ℝ) * h) h
            (stageComponent (exactStageSeq M hM y t0 h hh.le n (hy_h n hn.le) - ξ h n))
        let corrCurr' := M.stageRHS f (t0 + (n : ℝ) * h + h) h
            (stageComponent (exactStageSeq M hM y t0 h hh.le (n + 1) (hy_h (n + 1) hn))) -
          M.stageRHS f (t0 + (n : ℝ) * h + h) h
            (stageComponent (exactStageSeq M hM y t0 h hh.le (n + 1) (hy_h (n + 1) hn) -
              ξ h (n + 1)))
        have hTri : ‖((h • matVecMul (M.matATilde h ω.1) corrPrev' +
            h • matVecMul (M.matA h ω.1) corrCurr' +
            h • localDefect M hM f y t0 h hh.le n (hy_h n hn.le) (hy_h (n + 1) hn) ω -
              ξ h (n + 1) ω) i.castSucc)‖ ≤
            h * (CAT * (L * (Bmax * K2 * h ^ 2))) + h * (CA * (L * (Bmax * K2 * h ^ 2))) +
              C3 * h ^ 3 := by
          have hRearr : (h • matVecMul (M.matATilde h ω.1) corrPrev' +
              h • matVecMul (M.matA h ω.1) corrCurr' +
              h • localDefect M hM f y t0 h hh.le n (hy_h n hn.le) (hy_h (n + 1) hn) ω -
                ξ h (n + 1) ω) i.castSucc =
              (h • matVecMul (M.matATilde h ω.1) corrPrev') i.castSucc +
                (h • matVecMul (M.matA h ω.1) corrCurr') i.castSucc +
                (h • localDefect M hM f y t0 h hh.le n (hy_h n hn.le) (hy_h (n + 1) hn) ω -
                  ξ h (n + 1) ω) i.castSucc := by
            simp only [Pi.add_apply, Pi.sub_apply]; abel
          rw [hRearr]
          have t1 := norm_add_le
            ((h • matVecMul (M.matATilde h ω.1) corrPrev') i.castSucc +
              (h • matVecMul (M.matA h ω.1) corrCurr') i.castSucc)
            ((h • localDefect M hM f y t0 h hh.le n (hy_h n hn.le) (hy_h (n + 1) hn) ω -
              ξ h (n + 1) ω) i.castSucc)
          have t2 := norm_add_le
            ((h • matVecMul (M.matATilde h ω.1) corrPrev') i.castSucc)
            ((h • matVecMul (M.matA h ω.1) corrCurr') i.castSucc)
          exact t1.trans (add_le_add (t2.trans (add_le_add h1 h2)) h3)
        have hPow : h⁻¹ * (h * (CAT * (L * (Bmax * K2 * h ^ 2))) +
            h * (CA * (L * (Bmax * K2 * h ^ 2))) + C3 * h ^ 3) =
            Cu * h ^ (3 - 1) := by
          dsimp only [Cu]
          field_simp [hh.ne']
          ring
        exact (mul_le_mul_of_nonneg_left hTri (inv_nonneg.mpr hh.le)).trans_eq hPow
      · simp only [rem, orderThreeRem, hh, ↓reduceDIte, hOk, and_self, ContinuousMap.coe_mk,
          Fin.lastCases_castSucc, hω, ↓reduceIte, norm_zero]
        exact hCuNn
  case hDiscRem =>
    rw [hasDiscreteConsistency_def, Asymptotics.isBigO_iff]
    let Cd : ℝ := (∑ j : Fin s, |(M.bTilde j).eval 1| + ∑ j : Fin s, |(M.b j).eval 1|) *
      (L2 * (Bmax * K2) ^ 2) + C4
    have hCd_nn : 0 ≤ Cd :=
      add_nonneg (mul_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        (mul_nonneg hL2 (sq_nonneg _))) hC4_0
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
      fun k hk ↦ hSol.1.mono fun x hx ↦ ⟨by linarith [hr.le, ht0rh.1, hx.1], hx.2.trans (by
        have hkn : (k : ℝ) ≤ (N h : ℝ) := Nat.cast_le.mpr hk
        nlinarith [hh.le])⟩
    have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
    have hξNorm : ∀ k : ℕ, k ≤ N h → ‖ξ h k‖ ≤ Bmax * K2 * h ^ 2 := by
      intro k hk
      refine norm_stageHistorySpace_le _
        (mul_nonneg (mul_nonneg hBmax0 hK2_nn) (pow_nonneg hh.le 2)) fun ω idx ↦ ?_
      cases k with
      | zero =>
        rw [show ξ h 0 = 0 from orderThreeXi_zero M hM y a b t0 h, ContinuousMap.zero_apply,
          Pi.zero_apply, norm_zero]
        exact mul_nonneg (mul_nonneg hBmax0 hK2_nn) (pow_nonneg hh.le 2)
      | succ m =>
        refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) idx
        · rw [orderThreeXi_pt, norm_zero]
          exact mul_nonneg (mul_nonneg hBmax0 hK2_nn) (pow_nonneg hh.le 2)
        · rw [orderThreeXi_out, norm_zero]
          exact mul_nonneg (mul_nonneg hBmax0 hK2_nn) (pow_nonneg hh.le 2)
        · dsimp only [ξ]
          rw [orderThreeXi_apply_castSucc_castSucc M hM y a b t0 hh m ω j, norm_smul,
            Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hh.le 2)]
          have hPoly : |stageCutoffPoly (M.c j) h (M.gammaStagePoly j.castSucc 2) (hM.1 j) hh
              (M.gammaStagePoly_eval_zero hM j.castSucc (by omega)) ω| ≤ Bmax :=
            ((ContinuousMap.norm_coe_le_norm _ ω).trans
              (norm_stageCutoffPoly_le _ _ hh _ (hBg0 j) (hBg j))).trans (hBgLe j)
          have hmLo : a ≤ t0 + (m : ℝ) * h := by
            have : (0 : ℝ) ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh.le
            linarith
          have hmHi : t0 + (m : ℝ) * h ≤ b := by
            have : (m : ℝ) ≤ (N h : ℝ) := by exact_mod_cast (by omega : m ≤ N h)
            have h1 : 1 ≤ M.maxAbsNode := M.one_le_maxAbsNode
            nlinarith
          have hY2 := hK2 (t0 + (m : ℝ) * h) ⟨hmLo, hmHi⟩
          calc
            _ ≤ Bmax * h ^ 2 * K2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hPoly (pow_nonneg hh.le 2)) hY2
                (norm_nonneg _) (mul_nonneg hBmax0 (pow_nonneg hh.le 2))
            _ = Bmax * K2 * h ^ 2 := by ring
    let cClamp : ℝ → ℝ := fun cVal ↦ max 0 (min cVal M.maxAbsNode)
    have hcClamp_eq : ∀ j : Fin s, cClamp (M.c j) = M.c j := fun j ↦ by
      have hcj0 : 0 ≤ M.c j := hM.1 j
      have hcjM : M.c j ≤ M.maxAbsNode := by
        simpa using (abs_le.mp (M.abs_cExt_le_maxAbsNode j.castSucc)).2
      dsimp only [cClamp]
      rw [min_eq_left hcjM, max_eq_right hcj0]
    have hStageLinBound : ∀ (m : ℕ) (hm1 : m + 1 ≤ N h) (w : Fin s → ℝ),
        (∀ p : Fin s, ∀ β ∈ Set.Icc (0 : ℝ) (M.c p),
          (∑ j : Fin s, if M.c j = M.c p then
            w j * (M.gammaStagePoly j.castSucc 2).eval β else 0) = 0) →
        let Z := exactStageSeq M hM y t0 h hh.le (m + 1) (hy_h (m + 1) hm1)
        let corr := M.stageRHS f (t0 + ((m + 1 : ℕ) : ℝ) * h) h (stageComponent Z) -
          M.stageRHS f (t0 + ((m + 1 : ℕ) : ℝ) * h) h (stageComponent (Z - ξ h (m + 1)))
        ‖∑ j : Fin s, w j • corr j.castSucc.castSucc‖ ≤
          (∑ j : Fin s, |w j|) * (L2 * (Bmax * K2) ^ 2) * h ^ 4 := by
      intro m hm1 w hVan Z corr
      let ZHist : ℝ → HistorySpace r E := fun cVal ↦
        { toFun := fun θ ↦ y (t0 + (((m + 1 : ℕ) : ℝ) + cClamp cVal - 1) * h + θ.1)
          continuous_toFun := by
            refine (hy_h (m + 1) hm1).comp_continuous
              (continuous_const.add continuous_subtype_val) fun θ ↦ ?_
            have h1 : 1 ≤ M.maxAbsNode := M.one_le_maxAbsNode
            have hc0 : 0 ≤ cClamp cVal := le_max_left _ _
            have hcM : cClamp cVal ≤ M.maxAbsNode :=
              max_le (by linarith) (min_le_right _ _)
            refine ⟨?_, ?_⟩
            · nlinarith [θ.2.1, hh.le]
            · nlinarith [θ.2.2, hh.le] }
      have hZHist_eq : ∀ j : Fin s,
          ZHist (M.c j) = stageComponent Z j.castSucc.castSucc := fun j ↦ by
        ext θ
        simp only [ZHist, ContinuousMap.coe_mk, hcClamp_eq j, stageComponent_apply, Z,
          exactStageSeq_apply_castSucc_castSucc]
      let D : ℝ → HistorySpace r E →L[ℝ] E := fun cVal ↦
        fderiv ℝ (f (t0 + ((m + 1 : ℕ) : ℝ) * h + (cVal - 1) * h)) (ZHist cVal)
      have hLin0 : ∑ j : Fin s, w j • D (M.c j) (cutoffVec (M.c j) h
          (M.gammaStagePoly j.castSucc 2) (hM.1 j) hh
          (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
          (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h))) = 0 :=
        M.sum_weight_smul_op_cutoffVec_eq_zero hM D h hh _ _ _ w hVan
      have hDecomp : ∀ j : Fin s,
          corr j.castSucc.castSucc =
            (f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h) (ZHist (M.c j)) -
              f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h)
                (ZHist (M.c j) - stageComponent (ξ h (m + 1)) j.castSucc.castSucc) -
              D (M.c j) (stageComponent (ξ h (m + 1)) j.castSucc.castSucc)) +
            (-h ^ 2) • D (M.c j) (cutoffVec (M.c j) h (M.gammaStagePoly j.castSucc 2) (hM.1 j)
              hh (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
              (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h))) := by
        intro j
        have hξj : stageComponent (ξ h (m + 1)) j.castSucc.castSucc =
            (-h ^ 2) • cutoffVec (M.c j) h (M.gammaStagePoly j.castSucc 2) (hM.1 j) hh
              (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
              (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h)) :=
          orderThreeXi_stageComponent_castSucc M hM y a b t0 hh m j
        have hDξ :
            D (M.c j) (stageComponent (ξ h (m + 1)) j.castSucc.castSucc) =
              (-h ^ 2) • D (M.c j) (cutoffVec (M.c j) h (M.gammaStagePoly j.castSucc 2) (hM.1 j)
                hh (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
                (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h))) := by
          rw [hξj, map_smul]
        have hSubEq : stageComponent (Z - ξ h (m + 1)) j.castSucc.castSucc =
            ZHist (M.c j) - stageComponent (ξ h (m + 1)) j.castSucc.castSucc := by
          ext θ
          simp [hZHist_eq j]
        dsimp only [corr]
        rw [Pi.sub_apply, stageRHS_castSucc_castSucc, stageRHS_castSucc_castSucc, ← hZHist_eq j,
          hSubEq, hDξ]
        abel
      have hSumEq : ∑ j : Fin s, w j • corr j.castSucc.castSucc =
          ∑ j : Fin s, w j •
            (f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h) (ZHist (M.c j)) -
              f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h)
                (ZHist (M.c j) - stageComponent (ξ h (m + 1)) j.castSucc.castSucc) -
              D (M.c j) (stageComponent (ξ h (m + 1)) j.castSucc.castSucc)) := by
        simp_rw [hDecomp, smul_add, Finset.sum_add_distrib, smul_comm _ (-h ^ 2)]
        rw [← Finset.smul_sum, hLin0, smul_zero, add_zero]
      rw [hSumEq]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j : Fin s,
          ‖w j •
            (f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h) (ZHist (M.c j)) -
              f (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h)
                (ZHist (M.c j) - stageComponent (ξ h (m + 1)) j.castSucc.castSucc) -
              D (M.c j) (stageComponent (ξ h (m + 1)) j.castSucc.castSucc))‖ ≤
            |w j| * (L2 * (Bmax * K2) ^ 2 * h ^ 4) := by
        intro j
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hQuad := (norm_fderiv_le_and_quad_rem hf hL2 hfDiff hfLip2
          (t0 + ((m + 1 : ℕ) : ℝ) * h + (M.c j - 1) * h) (ZHist (M.c j))
          (stageComponent (ξ h (m + 1)) j.castSucc.castSucc)).2
        have hComp : ‖stageComponent (ξ h (m + 1)) j.castSucc.castSucc‖ ≤ Bmax * K2 * h ^ 2 := by
          refine norm_historySpace_le _ (mul_nonneg (mul_nonneg hBmax0 hK2_nn)
            (pow_nonneg hh.le 2)) fun θ ↦ ?_
          rw [stageComponent_apply]
          exact (norm_apply_le_stageHistorySpace (ξ h (m + 1)) θ j.castSucc.castSucc).trans
            (hξNorm (m + 1) hm1)
        refine hQuad.trans ?_
        have hSq : ‖stageComponent (ξ h (m + 1)) j.castSucc.castSucc‖ ^ 2 ≤
            (Bmax * K2 * h ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hComp 2
        exact (mul_le_mul_of_nonneg_left hSq hL2).trans_eq (by ring)
      calc
        ∑ j : Fin s, ‖w j • _‖ ≤ ∑ j : Fin s, |w j| * (L2 * (Bmax * K2) ^ 2 * h ^ 4) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (∑ j : Fin s, |w j|) * (L2 * (Bmax * K2) ^ 2) * h ^ 4 := by
          rw [← Finset.sum_mul]; ring
    have hSupNn : 0 ≤ Finset.sup' (Finset.Icc 1 (N h - 1))
        (Finset.nonempty_Icc.mpr (by have := hN h; omega))
        (fun n ↦ ‖rem h n ⟨0, h0r⟩ (Fin.last s).castSucc‖) :=
      (norm_nonneg _).trans (Finset.le_sup'
        (fun n ↦ ‖rem h n ⟨0, h0r⟩ (Fin.last s).castSucc‖)
        (Finset.left_mem_Icc.mpr (by have := hN h; omega)))
    rw [Real.norm_eq_abs, abs_of_nonneg hSupNn,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.le 3)]
    rw [Finset.sup'_le_iff]
    intro k hk
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hn : n < N h := by omega
    have hOk : n < N h ∧ a ≤ t0 - r - h ∧ t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b :=
      ⟨hn, ht0rh.1, hbHi⟩
    have hGe0 : -M.cExt (Fin.last s) * h ≤ 0 := by simp [hh.le]
    have hRemEq :
        rem h (n + 1) ⟨0, h0r⟩ (Fin.last s).castSucc =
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
      simp only [rem, orderThreeRem, hh, ↓reduceDIte, hOk, and_self, ContinuousMap.coe_mk,
        Fin.lastCases_castSucc, hGe0, ↓reduceIte]
      have hξ0 : ξ h (n + 1) ⟨0, h0r⟩ (Fin.last s).castSucc = 0 :=
        orderThreeXi_out M hM y a b t0 h (n + 1) ⟨0, h0r⟩
      dsimp only [ξ] at hξ0
      simp only [Pi.sub_apply, hξ0, sub_zero, Pi.add_apply, Pi.smul_apply]
      rw [← smul_add, ← smul_add, inv_smul_smul₀ hh.ne']
    rw [hRemEq]
    have h4le3 : h ^ 4 ≤ h ^ 3 := by
      calc
        h ^ 4 = h * h ^ 3 := by ring
        _ ≤ 1 * h ^ 3 := mul_le_mul_of_nonneg_right hh1 (pow_nonneg hh.le 3)
        _ = h ^ 3 := one_mul _
    have hPrevBound :
        ‖matVecMul (M.matATilde h 0)
          (M.stageRHS f (t0 + (n : ℝ) * h) h
              (stageComponent (exactStageSeq M hM y t0 h hh.le n (hy_h n hn.le))) -
            M.stageRHS f (t0 + (n : ℝ) * h) h
              (stageComponent (exactStageSeq M hM y t0 h hh.le n (hy_h n hn.le) -
                ξ h n))) (Fin.last s).castSucc‖ ≤
          (∑ j : Fin s, |(M.bTilde j).eval 1|) * (L2 * (Bmax * K2) ^ 2) * h ^ 3 := by
      rw [matVecMul_matATilde_castSucc]
      have hAT : ∀ j : Fin s, M.aTildeShiftedExt h (Fin.last s) j 0 = (M.bTilde j).eval 1 := by
        intro j
        rw [M.aTildeShiftedExt_of_ge h (Fin.last s) j hGe0]
        simp
      simp_rw [hAT]
      cases n with
      | zero =>
        have hξ0 : ξ h 0 = 0 := orderThreeXi_zero M hM y a b t0 h
        simp only [hξ0, sub_zero, sub_self, Pi.zero_apply, smul_zero,
          Finset.sum_const_zero, norm_zero]
        exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (mul_nonneg hL2 (sq_nonneg _))) (pow_nonneg hh.le 3)
      | succ m =>
        have hm1 : m + 1 ≤ N h := hn.le
        have hVan : ∀ p : Fin s, ∀ β ∈ Set.Icc (0 : ℝ) (M.c p),
            (∑ j : Fin s, if M.c j = M.c p then
              (M.bTilde j).eval 1 * (M.gammaStagePoly j.castSucc 2).eval β else 0) = 0 := by
          intro p β hβ
          rw [← M.confluentSum1_eq]
          exact hbTConf p 1 ⟨zero_le_one, le_rfl⟩ β hβ
        have hB := hStageLinBound m hm1 (fun j ↦ (M.bTilde j).eval 1) hVan
        refine hB.trans ?_
        have hCnn : 0 ≤ (∑ j : Fin s, |(M.bTilde j).eval 1|) * (L2 * (Bmax * K2) ^ 2) :=
          mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg hL2 (sq_nonneg _))
        exact mul_le_mul_of_nonneg_left h4le3 hCnn
    have hCurrBound :
        ‖matVecMul (M.matA h 0)
          (M.stageRHS f (t0 + (n : ℝ) * h + h) h
              (stageComponent (exactStageSeq M hM y t0 h hh.le (n + 1) (hy_h (n + 1) hn))) -
            M.stageRHS f (t0 + (n : ℝ) * h + h) h
              (stageComponent (exactStageSeq M hM y t0 h hh.le (n + 1) (hy_h (n + 1) hn) -
                ξ h (n + 1)))) (Fin.last s).castSucc‖ ≤
          (∑ j : Fin s, |(M.b j).eval 1|) * (L2 * (Bmax * K2) ^ 2) * h ^ 3 := by
      rw [matVecMul_matA_castSucc]
      have hA : ∀ j : Fin s, M.aShiftedExt h (Fin.last s) j 0 = (M.b j).eval 1 := by
        intro j
        rw [M.aShiftedExt_of_ge h (Fin.last s) j hGe0]
        simp
      simp_rw [hA]
      have hVan : ∀ p : Fin s, ∀ β ∈ Set.Icc (0 : ℝ) (M.c p),
          (∑ j : Fin s, if M.c j = M.c p then
            (M.b j).eval 1 * (M.gammaStagePoly j.castSucc 2).eval β else 0) = 0 := by
        intro p β hβ
        rw [← M.confluentSum1_eq]
        exact hbConf p 1 ⟨zero_le_one, le_rfl⟩ β hβ
      have hmt : t0 + (n : ℝ) * h + h = t0 + ((n + 1 : ℕ) : ℝ) * h := by push_cast; ring
      have hB := hStageLinBound n hn (fun j ↦ (M.b j).eval 1) hVan
      dsimp only at hB
      rw [← hmt] at hB
      refine hB.trans ?_
      have hCnn : 0 ≤ (∑ j : Fin s, |(M.b j).eval 1|) * (L2 * (Bmax * K2) ^ 2) :=
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg hL2 (sq_nonneg _))
      exact mul_le_mul_of_nonneg_left h4le3 hCnn
    have hDefectBound :
        ‖localDefect M hM f y t0 h hh.le n (hy_h n hn.le) (hy_h (n + 1) hn)
          ⟨0, h0r⟩ (Fin.last s).castSucc‖ ≤ C4 * h ^ 3 := by
      have hnLo : a ≤ t0 + (n : ℝ) * h - h := by
        have : (0 : ℝ) ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.le
        linarith
      have hnHi : t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h ≤ b := by
        have : ((n + 1 : ℕ) : ℝ) ≤ (N h : ℝ) := by exact_mod_cast hn
        nlinarith
      have hα : (1 : ℝ) ∈ Set.Icc (0 : ℝ) (M.cExt (Fin.last s)) := by simp
      have hωEq : (1 - M.cExt (Fin.last s)) * h = 0 := by simp
      have hωMem : (1 - M.cExt (Fin.last s)) * h ∈ Set.Icc (-r) 0 := by rw [hωEq]; exact h0r
      have hT := hTay4 h hh hStepBound n hnLo hnHi (hy_h n hn.le) (hy_h (n + 1) hn)
        (Fin.last s) 1 hα hωMem
      have hSum0 :
          ∑ j ∈ Finset.Icc 1 (4 - 1),
            ((M.gammaStagePoly (Fin.last s) j).eval 1 * h ^ j) •
              iteratedDerivWithin j y (Set.Icc a b) (t0 + (n : ℝ) * h) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj3 : j ≤ 3 := by have := (Finset.mem_Icc.mp hj).2; omega
        have hg0 : (M.gammaStagePoly (Fin.last s) j).eval 1 = 0 := by
          interval_cases j
          · exact (M.hasUniformStageOrderCond_iff_ext 1).mp hOrd1 1 (by simp) (Fin.last s) 1 hα
          · exact hG2 1 ⟨zero_le_one, le_rfl⟩
          · exact hG3 1 ⟨zero_le_one, le_rfl⟩
        simp [hg0]
      have hSub0 : (⟨(1 - M.cExt (Fin.last s)) * h, hωMem⟩ : Set.Icc (-r) 0) = ⟨0, h0r⟩ :=
        Subtype.ext hωEq
      rw [hSum0, add_zero, hSub0, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hT
      have hPow : C4 * h ^ 4 = h * (C4 * h ^ 3) := by ring
      rw [hPow] at hT
      exact le_of_mul_le_mul_left hT hh
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    calc
      _ ≤ (∑ j : Fin s, |(M.bTilde j).eval 1|) * (L2 * (Bmax * K2) ^ 2) * h ^ 3 +
          (∑ j : Fin s, |(M.b j).eval 1|) * (L2 * (Bmax * K2) ^ 2) * h ^ 3 + C4 * h ^ 3 :=
        add_le_add (add_le_add hPrevBound hCurrBound) hDefectBound
      _ = Cd * h ^ 3 := by dsimp only [Cd]; ring

/-- Under uniform stage order $2$ and $\Gamma_3 = 0$ on $[0, 1]$, a TSRK method automatically
satisfies all hypotheses of `HasOrderThreeCond`. -/
theorem hasOrderThreeCond_of_stageOrderTwo (M : TSRKMethod s)
    (hOrd2 : M.HasUniformStageOrderCond 2)
    (hG3 : ∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly 3).eval α = 0) :
    M.HasOrderThreeCond := by
  refine ⟨M.hasUniformStageOrderCond_mono (by omega : 1 ≤ 2) hOrd2,
    (hOrd2 2 (by simp)).1, hG3, ?_, ?_⟩
  · intro m α _ β hβ
    rw [M.confluentSum1_eq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hcm
    · have hg : (M.gammaStagePoly i.castSucc 2).eval β = 0 :=
        (hOrd2 2 (by simp)).2 i β (by rwa [hcm])
      simp [hg]
    · rfl
  · intro m α _ β hβ
    rw [M.confluentSum1_eq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hcm
    · have hg : (M.gammaStagePoly i.castSucc 2).eval β = 0 :=
        (hOrd2 2 (by simp)).2 i β (by rwa [hcm])
      simp [hg]
    · rfl

/-- **Corollary 3.9**: A zero-stable valid TSRK method with uniform stage order $2$ and
$\Gamma_3(\alpha) = 0$ on $[0, 1]$ achieves uniform convergence of order $3$ for smooth RFDE
solutions with Fréchet-differentiable right-hand side having globally Lipschitz derivative. -/
theorem uniformOrderThree_of_stageOrderTwo (M : TSRKMethod s) (hM : M.IsBasicValid)
    (hOrd2 : M.HasUniformStageOrderCond 2)
    (hG3 : ∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly 3).eval α = 0)
    {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L L2 : ℝ} (hf : IsRFDELipschitz f L)
    (hL2 : 0 ≤ L2) (hfDiff : ∀ (t : ℝ) (φ : HistorySpace r E), DifferentiableAt ℝ (f t) φ)
    (hfLip2 : ∀ (t : ℝ) (φ ψ : HistorySpace r E),
      ‖fderiv ℝ (f t) φ - fderiv ℝ (f t) ψ‖ ≤ L2 * ‖φ - ψ‖)
    (hZero : M.IsZeroStable) {a b t0 T : ℝ} (ht0T : t0 ≤ T) {φInit : HistorySpace r E}
    {y : ℝ → E} (hSol : IsRFDESolution f a b φInit y) (hab : a < b)
    (hySmooth : ContDiffOn ℝ 4 y (Set.Icc a b))
    {K4 : ℝ} (hK4 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 4 y (Set.Icc a b) z‖ ≤ K4)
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
    (hStart : (fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ 3)) :
    HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) 3 :=
  M.uniformOrderThree_of_hasOrderThreeCond hM (M.hasOrderThreeCond_of_stageOrderTwo hOrd2 hG3) hr
    hf hL2 hfDiff hfLip2 hZero ht0T hSol hab hySmooth hK4 hN hNh hMesh z hSteps qErr hqErr hStart

end TSRKMethod

end Theorem36

end Papers.arxiv_1704_04619
