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

public import Papers.arxiv_1704_04619.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Order Conditions and Defect Polynomials for Two-Step Runge–Kutta Methods

Formalization of Section 3 of Anton Tuzov, *Two-step General Linear Methods for Retarded
Functional Differential Equations* (`arXiv:1704.04619`), together with the two-step confluent
amendments to Theorems 3.6–3.7 and an explicit counterexample to the unamended statements.

## Main declarations

- `TSRKMethod.gammaStagePoly`, `TSRKMethod.gammaPoly`: defect polynomials $\Gamma_{ik}(\alpha)$
  and $\Gamma_k(\alpha) = \Gamma_{s+1,k}(\alpha)$.
- `TSRKMethod.gammaStagePoly_of_isOneStep`, `TSRKMethod.gammaPoly_of_isOneStep`: one-step
  Runge–Kutta specialization (Remark 3.4).
- `TSRKMethod.gamma_one_iff`: equivalence between $\Gamma_{i1} = 0, \Gamma_1 = 0$ and the
  uniform stage order 1 row-sum conditions.
- `TSRKMethod.quadDefect`, `localDefect_taylor_expansion`: Taylor expansion of the local
  discretization defect $h d^{[n],i}((\alpha - c_i) h)$ around $t_{n-1}$ (Lemma 3.3).
- `TSRKMethod.HasUniformStageOrderCond`, `TSRKMethod.uniformStageOrder_iff`: characterization of
  uniform stage order $\widetilde{q}$ via vanishing of $\Gamma_{ik}$ and $\Gamma_k$ for
  $1 \le k \le \widetilde{q}$ (Theorem 3.8).
-/

@[expose] public section

namespace Papers.arxiv_1704_04619

open Polynomial Asymptotics Filter

section DefectPolynomials

variable {s : ℕ}

namespace TSRKMethod

/-- Stage defect polynomial $\Gamma_{ik}(\alpha)$ for $i \in \{1, \dots, s+1\}$ and $k \ge 1$,
returning `0` for $k = 0$:
$$\Gamma_{ik}(\alpha) = \frac{1}{(k-1)!}\left[\frac{(1-u_i(\alpha))(-1)^k}{k} +
\sum_{j=1}^s \widetilde{a}_{ij}(\alpha)(-(1-c_j))^{k-1} +
\sum_{j=1}^s a_{ij}(\alpha) c_j^{k-1} - \frac{\alpha^k}{k}\right].$$ -/
noncomputable def gammaStagePoly (M : TSRKMethod s) (i : Fin (s + 1)) (k : ℕ) : Polynomial ℝ :=
  if k = 0 then 0
  else
    Polynomial.C (((Nat.factorial (k - 1) : ℝ))⁻¹) *
      (Polynomial.C ((-1 : ℝ) ^ k / (k : ℝ)) * (1 - M.uExt i) +
        ∑ j : Fin s, Polynomial.C ((-(1 - M.c j)) ^ (k - 1)) * M.aTildeExt i j +
        ∑ j : Fin s, Polynomial.C ((M.c j) ^ (k - 1)) * M.aExt i j -
        Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X ^ k)

@[simp] lemma gammaStagePoly_zero (M : TSRKMethod s) (i : Fin (s + 1)) :
    M.gammaStagePoly i 0 = 0 := by
  simp [gammaStagePoly]

/-- Pointwise evaluation formula for $\Gamma_{ik}(\alpha)$ when $k \ge 1$. -/
lemma gammaStagePoly_eval (M : TSRKMethod s) (i : Fin (s + 1)) {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    (M.gammaStagePoly i k).eval α =
      ((Nat.factorial (k - 1) : ℝ))⁻¹ *
        ((1 - (M.uExt i).eval α) * (-1 : ℝ) ^ k / (k : ℝ) +
          ∑ j : Fin s, (M.aTildeExt i j).eval α * (-(1 - M.c j)) ^ (k - 1) +
          ∑ j : Fin s, (M.aExt i j).eval α * (M.c j) ^ (k - 1) -
          α ^ k / (k : ℝ)) := by
  have hk0 : k ≠ 0 := by omega
  simp only [gammaStagePoly, hk0, ↓reduceIte, eval_mul, eval_C, eval_sub, eval_add, eval_one,
    eval_pow, eval_X]
  congr 1
  have hs1 : (∑ j : Fin s, Polynomial.C ((-(1 - M.c j)) ^ (k - 1)) * M.aTildeExt i j).eval α =
      ∑ j : Fin s, (M.aTildeExt i j).eval α * (-(1 - M.c j)) ^ (k - 1) := by
    let S := (Finset.univ : Finset (Fin s))
    change (∑ j ∈ S, Polynomial.C ((-(1 - M.c j)) ^ (k - 1)) * M.aTildeExt i j).eval α =
      ∑ j ∈ S, (M.aTildeExt i j).eval α * (-(1 - M.c j)) ^ (k - 1)
    induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih, eval_mul, eval_C, mul_comm]
  have hs2 : (∑ j : Fin s, Polynomial.C ((M.c j) ^ (k - 1)) * M.aExt i j).eval α =
      ∑ j : Fin s, (M.aExt i j).eval α * (M.c j) ^ (k - 1) := by
    let S := (Finset.univ : Finset (Fin s))
    change (∑ j ∈ S, Polynomial.C ((M.c j) ^ (k - 1)) * M.aExt i j).eval α =
      ∑ j ∈ S, (M.aExt i j).eval α * (M.c j) ^ (k - 1)
    induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih, eval_mul, eval_C, mul_comm]
  rw [hs1, hs2]
  ring

/-- Under `IsBasicValid`, $\Gamma_{ik}(0) = 0$ for every $k \ge 1$. -/
lemma gammaStagePoly_eval_zero (M : TSRKMethod s) (hM : M.IsBasicValid) (i : Fin (s + 1))
    {k : ℕ} (hk : 1 ≤ k) : (M.gammaStagePoly i k).eval 0 = 0 := by
  have hk0 : k ≠ 0 := by omega
  rw [M.gammaStagePoly_eval i hk 0]
  simp [M.uExt_eval_zero hM i, M.aTildeExt_eval_zero hM i, M.aExt_eval_zero hM i, hk0]

/-- Output defect polynomial $\Gamma_k := \Gamma_{s+1, k}$. -/
noncomputable def gammaPoly (M : TSRKMethod s) (k : ℕ) : Polynomial ℝ :=
  M.gammaStagePoly (Fin.last s) k

@[simp] lemma gammaPoly_zero (M : TSRKMethod s) : M.gammaPoly 0 = 0 :=
  M.gammaStagePoly_zero (Fin.last s)

/-- Pointwise evaluation formula for $\Gamma_k(\alpha)$ when $k \ge 1$. -/
lemma gammaPoly_eval (M : TSRKMethod s) {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    (M.gammaPoly k).eval α =
      ((Nat.factorial (k - 1) : ℝ))⁻¹ *
        ((1 - M.v.eval α) * (-1 : ℝ) ^ k / (k : ℝ) +
          ∑ j : Fin s, (M.bTilde j).eval α * (-(1 - M.c j)) ^ (k - 1) +
          ∑ j : Fin s, (M.b j).eval α * (M.c j) ^ (k - 1) -
          α ^ k / (k : ℝ)) := by
  simp [gammaPoly, M.gammaStagePoly_eval (Fin.last s) hk α]

/-- Under one-step Runge–Kutta conditions (`M.IsOneStep`), $\Gamma_{ik}$ reduces to the
classical one-step RK defect polynomial (Remark 3.4). -/
theorem gammaStagePoly_of_isOneStep (M : TSRKMethod s) (hOne : M.IsOneStep)
    (i : Fin (s + 1)) {k : ℕ} (hk : 1 ≤ k) :
    M.gammaStagePoly i k =
      Polynomial.C (((Nat.factorial (k - 1) : ℝ))⁻¹) *
        (∑ j : Fin s, Polynomial.C ((M.c j) ^ (k - 1)) * M.aExt i j -
          Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X ^ k) := by
  have hk0 : k ≠ 0 := by omega
  have hu : M.uExt i = 1 := by
    refine Fin.lastCases ?_ ?_ i
    · simp [hOne.2.2.1]
    · intro j; simp [hOne.1 j]
  have haTilde : ∀ j : Fin s, M.aTildeExt i j = 0 := by
    intro j
    refine Fin.lastCases ?_ ?_ i
    · simp [hOne.2.2.2 j]
    · intro l; simp [hOne.2.1 l j]
  simp [gammaStagePoly, hk0, hu, haTilde]

/-- Under one-step Runge–Kutta conditions (`M.IsOneStep`), $\Gamma_k$ reduces to the classical
one-step RK output defect polynomial (Remark 3.4). -/
theorem gammaPoly_of_isOneStep (M : TSRKMethod s) (hOne : M.IsOneStep) {k : ℕ} (hk : 1 ≤ k) :
    M.gammaPoly k =
      Polynomial.C (((Nat.factorial (k - 1) : ℝ))⁻¹) *
        (∑ j : Fin s, Polynomial.C ((M.c j) ^ (k - 1)) * M.b j -
          Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X ^ k) := by
  simpa [gammaPoly] using M.gammaStagePoly_of_isOneStep hOne (Fin.last s) hk

/-- Simplified evaluation of $\Gamma_{i, 1}(\alpha)$. -/
lemma gammaStagePoly_one_eval (M : TSRKMethod s) (i : Fin (s + 1)) (α : ℝ) :
    (M.gammaStagePoly i 1).eval α =
      ((M.uExt i).eval α - 1 +
        ∑ j : Fin s, (M.aTildeExt i j).eval α +
        ∑ j : Fin s, (M.aExt i j).eval α) - α := by
  rw [M.gammaStagePoly_eval i le_rfl α]
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_one,
    pow_zero, mul_one, div_one]
  ring

/-- Uniform stage order 1 equivalence: $\Gamma_1 = 0$ on $[0, 1]$ and
$\Gamma_{i, 1} = 0$ on $[0, c_i]$ ($i = 1, \dots, s$) hold iff the row-sum consistency identities
hold. -/
theorem gamma_one_iff (M : TSRKMethod s) :
    ((∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly 1).eval α = 0) ∧
      (∀ (i : Fin s) (α : ℝ), α ∈ Set.Icc (0 : ℝ) (M.c i) →
        (M.gammaStagePoly i.castSucc 1).eval α = 0)) ↔
    ((∀ α ∈ Set.Icc (0 : ℝ) 1,
        M.v.eval α - 1 + ∑ j : Fin s, (M.bTilde j).eval α + ∑ j : Fin s, (M.b j).eval α = α) ∧
      (∀ (i : Fin s) (α : ℝ), α ∈ Set.Icc (0 : ℝ) (M.c i) →
        (M.u i).eval α - 1 +
          ∑ j : Fin s, (M.aTilde i j).eval α + ∑ j : Fin s, (M.a i j).eval α = α)) := by
  simp only [gammaPoly, M.gammaStagePoly_one_eval, uExt_last, aTildeExt_last, aExt_last,
    uExt_castSucc, aTildeExt_castSucc, aExt_castSucc, sub_eq_zero]

end TSRKMethod

end DefectPolynomials

section TaylorExpansion

variable {s : ℕ}

namespace TSRKMethod

/-- Quadrature residual functional corresponding to $h d^{[n], i}((\alpha - c_i) h)$ evaluated on
a function $y$ and its derivative $dy$ around $t_{\mathrm{prev}} = t_{n-1}$. -/
noncomputable def quadDefect (M : TSRKMethod s) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (y dy : ℝ → E) (tPrev h : ℝ) (i : Fin (s + 1)) (α : ℝ) : E :=
  y (tPrev + α * h) -
    ((1 - (M.uExt i).eval α) • y (tPrev - h) +
      (M.uExt i).eval α • y tPrev +
      h • ∑ j : Fin s, (M.aTildeExt i j).eval α • dy (tPrev - (1 - M.c j) * h) +
      h • ∑ j : Fin s, (M.aExt i j).eval α • dy (tPrev + M.c j * h))

/-- Remainder constant for the $p$-th order Taylor expansion of `quadDefect`. -/
noncomputable def quadDefectRemConst (M : TSRKMethod s) (i : Fin (s + 1)) (p : ℕ) (α : ℝ) : ℝ :=
  (|α| ^ p + |1 - (M.uExt i).eval α|) / (((p - 1).factorial) : ℝ) +
    (∑ j : Fin s, |(M.aTildeExt i j).eval α| * |1 - M.c j| ^ (p - 1)) /
      (((p - 2).factorial) : ℝ) +
    (∑ j : Fin s, |(M.aExt i j).eval α| * |M.c j| ^ (p - 1)) / (((p - 2).factorial) : ℝ)

lemma quadDefectRemConst_nonneg (M : TSRKMethod s) (i : Fin (s + 1)) (p : ℕ) (α : ℝ) :
    0 ≤ M.quadDefectRemConst i p α := by
  dsimp only [quadDefectRemConst]
  positivity

private lemma taylor_point_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {a b K t0 t : ℝ} {m : ℕ} (hab : a ≤ b)
    (hg : ContDiffOn ℝ (m + 1) g (Set.Icc a b))
    (ht0 : t0 ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hK : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin (m + 1) g (Set.Icc a b) z‖ ≤ K) :
    ‖g t - ∑ k ∈ Finset.range (m + 1),
        ((((k).factorial) : ℝ)⁻¹ * (t - t0) ^ k) • iteratedDerivWithin k g (Set.Icc a b) t0‖ ≤
      K * |t - t0| ^ (m + 1) / (((m).factorial) : ℝ) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have ht1 : t = a := le_antisymm ht.2 ht.1
    have ht2 : t0 = a := le_antisymm ht0.2 ht0.1
    subst ht1 ht2
    rw [← taylor_within_apply, taylorWithinEval_self]
    simp
  · have hf' : DifferentiableOn ℝ (iteratedDerivWithin m g (Set.Icc a b)) (Set.Icc a b) :=
      hg.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr m.lt_succ_self)
        (uniqueDiffOn_Icc hlt)
    have hA : ∀ z ∈ Set.uIcc t0 t,
        HasDerivWithinAt (fun w ↦ taylorWithinEval g m (Set.Icc a b) w t)
          (((((m).factorial) : ℝ)⁻¹ * (t - z) ^ m) • iteratedDerivWithin (m + 1) g (Set.Icc a b) z)
          (Set.uIcc t0 t) z := by
      intro z hz
      have hsub : Set.uIcc t0 t ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht0 ht
      exact (hasDerivWithinAt_taylorWithinEval_at_Icc t hlt (hsub hz) hg.of_succ hf').mono hsub
    have hB : ∀ x ∈ Set.Ico (min t0 t) (max t0 t),
        ‖((((m).factorial) : ℝ)⁻¹ * (t - x) ^ m) • iteratedDerivWithin (m + 1) g (Set.Icc a b) x‖ ≤
          (((m).factorial) : ℝ)⁻¹ * |t - t0| ^ m * K := by
      intro z hz
      have hsub : Set.uIcc t0 t ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht0 ht
      have hzu : z ∈ Set.uIcc t0 t := Set.mem_uIcc.mpr (by
        rcases le_total t0 t with hle | hle
        · exact Or.inl
            ⟨by simpa [min_eq_left hle] using hz.1, by simpa [max_eq_right hle] using hz.2.le⟩
        · exact Or.inr
            ⟨by simpa [min_eq_right hle] using hz.1, by simpa [max_eq_left hle] using hz.2.le⟩)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, abs_pow]
      have hdist : |t - z| ≤ |t - t0| := by
        rw [Set.mem_uIcc] at hzu
        rcases hzu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
          linarith
      gcongr
      exact hK z (hsub hzu)
    rcases le_total t0 t with hle | hle
    · have hMVT := norm_image_sub_le_of_norm_deriv_le_segment' hA hB t
        (Set.mem_uIcc.mpr (Or.inl ⟨hle, le_rfl⟩))
      have hmin : min t0 t = t0 := min_eq_left hle
      rw [hmin] at hMVT
      simp only [taylorWithinEval_self, taylor_within_apply] at hMVT
      refine hMVT.trans_eq ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
    · have hA' : ∀ z ∈ Set.Icc t t0,
          HasDerivWithinAt (fun w ↦ taylorWithinEval g m (Set.Icc a b) w t)
            (((((m).factorial) : ℝ)⁻¹ * (t - z) ^ m) •
              iteratedDerivWithin (m + 1) g (Set.Icc a b) z)
            (Set.Icc t t0) z := fun z hz ↦ (hA z (Set.mem_uIcc.mpr (Or.inr hz))).mono
          fun x hx ↦ Set.mem_uIcc.mpr (Or.inr hx)
      have hB' : ∀ x ∈ Set.Ico t t0,
          ‖((((m).factorial) : ℝ)⁻¹ * (t - x) ^ m) •
            iteratedDerivWithin (m + 1) g (Set.Icc a b) x‖ ≤
            (((m).factorial) : ℝ)⁻¹ * |t - t0| ^ m * K :=
        fun x hx ↦ hB x
          ⟨by simpa [min_eq_right hle] using hx.1, by simpa [max_eq_left hle] using hx.2⟩
      have hMVT := norm_image_sub_le_of_norm_deriv_le_segment' hA' hB' t0
        (Set.right_mem_Icc.mpr hle)
      simp only [taylorWithinEval_self, taylor_within_apply] at hMVT
      rw [norm_sub_rev] at hMVT
      refine hMVT.trans_eq ?_
      have habs : |t - t0| = t0 - t := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [habs]
      ring

private lemma iteratedDerivWithin_derivWithin_eq_succ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (y : ℝ → E) (a b t0 : ℝ) (k : ℕ) :
    iteratedDerivWithin k (derivWithin y (Set.Icc a b)) (Set.Icc a b) t0 =
      iteratedDerivWithin (k + 1) y (Set.Icc a b) t0 := by
  rw [iteratedDerivWithin_succ']

/-- Taylor expansion of `quadDefect` around $t_{\mathrm{prev}}$ with explicit $O(h^p)$ remainder
bound (core analytic estimate for Lemma 3.3). -/
theorem quadDefect_taylor_bound (M : TSRKMethod s) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {y : ℝ → E} {a b K tPrev h : ℝ} {p : ℕ} (hp : 1 ≤ p) (hh : 0 ≤ h)
    (hy : ContDiffOn ℝ p y (Set.Icc a b))
    (htPrev : tPrev ∈ Set.Icc a b)
    (htPrevSub : tPrev - h ∈ Set.Icc a b)
    (htStage : ∀ j : Fin s, tPrev - (1 - M.c j) * h ∈ Set.Icc a b)
    (htStageCurr : ∀ j : Fin s, tPrev + M.c j * h ∈ Set.Icc a b)
    (i : Fin (s + 1)) {α : ℝ} (htAlpha : tPrev + α * h ∈ Set.Icc a b)
    (hK : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin p y (Set.Icc a b) z‖ ≤ K) :
    ‖M.quadDefect y (derivWithin y (Set.Icc a b)) tPrev h i α +
        ∑ k ∈ Finset.Icc 1 (p - 1),
          ((M.gammaStagePoly i k).eval α * h ^ k) •
            iteratedDerivWithin k y (Set.Icc a b) tPrev‖ ≤
      M.quadDefectRemConst i p α * K * h ^ p := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK tPrev htPrev)
  have hR0 :=
    taylor_point_bound (a := a) (b := b) (htPrevSub.1.trans htPrevSub.2) hy htPrev htAlpha hK
  have hRm1 :=
    taylor_point_bound (a := a) (b := b) (htPrevSub.1.trans htPrevSub.2) hy htPrev htPrevSub hK
  have hIcc_eq : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := rfl
  have hAlg :
      (∑ k ∈ Finset.range (m + 1),
        ((((k).factorial) : ℝ)⁻¹ * ((tPrev + α * h) - tPrev) ^ k) •
          iteratedDerivWithin k y (Set.Icc a b) tPrev) -
      ((1 - (M.uExt i).eval α) •
          (∑ k ∈ Finset.range (m + 1),
            ((((k).factorial) : ℝ)⁻¹ * ((tPrev - h) - tPrev) ^ k) •
              iteratedDerivWithin k y (Set.Icc a b) tPrev) +
        (M.uExt i).eval α • y tPrev +
        h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
          (∑ k ∈ Finset.range m,
            ((((k).factorial) : ℝ)⁻¹ * ((tPrev - (1 - M.c j) * h) - tPrev) ^ k) •
              iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev) +
        h • ∑ j : Fin s, (M.aExt i j).eval α •
          (∑ k ∈ Finset.range m,
            ((((k).factorial) : ℝ)⁻¹ * ((tPrev + M.c j * h) - tPrev) ^ k) •
              iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev)) +
      ∑ k ∈ Finset.Icc 1 m,
        ((M.gammaStagePoly i k).eval α * h ^ k) •
          iteratedDerivWithin k y (Set.Icc a b) tPrev = 0 := by
    rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ' _ m]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_smul,
      add_sub_cancel_left]
    rw [hIcc_eq, Finset.sum_Ico_eq_sum_range]
    simp only [add_comm 1 _, Nat.add_sub_cancel, Finset.smul_sum, iteratedDerivWithin_zero]
    have h0term :
        (y tPrev - ((1 - (M.uExt i).eval α) • y tPrev + (M.uExt i).eval α • y tPrev)) = 0 := by
      rw [← add_smul]
      simp
    have hSubCancel : ∀ r1 : ℝ, tPrev - r1 - tPrev = -r1 := fun r1 ↦ by ring
    simp only [hSubCancel]
    have hNegSub : ∀ x : Fin s, -((1 - M.c x) * h) = -(1 - M.c x) * h := fun x ↦ by ring
    simp only [hNegSub]
    have hS1 : (∑ x : Fin s, ∑ y_1 ∈ Finset.range m,
        h • (M.aTildeExt i x).eval α •
          ((((y_1).factorial) : ℝ)⁻¹ * (-(1 - M.c x) * h) ^ y_1) •
            iteratedDerivWithin (y_1 + 1) y (Set.Icc a b) tPrev) =
      ∑ y_1 ∈ Finset.range m, ∑ x : Fin s,
        h • (M.aTildeExt i x).eval α •
          ((((y_1).factorial) : ℝ)⁻¹ * (-(1 - M.c x) * h) ^ y_1) •
            iteratedDerivWithin (y_1 + 1) y (Set.Icc a b) tPrev :=
      Finset.sum_comm
    have hS2 : (∑ x : Fin s, ∑ y_1 ∈ Finset.range m,
        h • (M.aExt i x).eval α •
          ((((y_1).factorial) : ℝ)⁻¹ * (M.c x * h) ^ y_1) •
            iteratedDerivWithin (y_1 + 1) y (Set.Icc a b) tPrev) =
      ∑ y_1 ∈ Finset.range m, ∑ x : Fin s,
        h • (M.aExt i x).eval α •
          ((((y_1).factorial) : ℝ)⁻¹ * (M.c x * h) ^ y_1) •
            iteratedDerivWithin (y_1 + 1) y (Set.Icc a b) tPrev :=
      Finset.sum_comm
    rw [hS1, hS2, smul_add, Finset.smul_sum]
    calc
      (∑ x ∈ Finset.range m,
          ((((x + 1).factorial) : ℝ)⁻¹ * (α * h) ^ (x + 1)) •
            iteratedDerivWithin (x + 1) y (Set.Icc a b) tPrev) +
        y tPrev -
        ((∑ x ∈ Finset.range m,
            (1 - (M.uExt i).eval α) •
              ((((x + 1).factorial) : ℝ)⁻¹ * (-h) ^ (x + 1)) •
                iteratedDerivWithin (x + 1) y (Set.Icc a b) tPrev) +
          (1 - (M.uExt i).eval α) • y tPrev +
          (M.uExt i).eval α • y tPrev +
          (∑ x ∈ Finset.range m, ∑ x_1 : Fin s,
            h • (M.aTildeExt i x_1).eval α •
              ((((x).factorial) : ℝ)⁻¹ * (-(1 - M.c x_1) * h) ^ x) •
                iteratedDerivWithin (x + 1) y (Set.Icc a b) tPrev) +
          (∑ x ∈ Finset.range m, ∑ x_1 : Fin s,
            h • (M.aExt i x_1).eval α •
              ((((x).factorial) : ℝ)⁻¹ * (M.c x_1 * h) ^ x) •
                iteratedDerivWithin (x + 1) y (Set.Icc a b) tPrev)) +
        ∑ k ∈ Finset.range m,
          ((M.gammaStagePoly i (k + 1)).eval α * h ^ (k + 1)) •
            iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev
      _ = (y tPrev - ((1 - (M.uExt i).eval α) • y tPrev + (M.uExt i).eval α • y tPrev)) +
          ∑ k ∈ Finset.range m,
            (((((k + 1).factorial) : ℝ)⁻¹ * (α * h) ^ (k + 1)) •
                iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev -
              ((1 - (M.uExt i).eval α) • ((((k + 1).factorial) : ℝ)⁻¹ * (-h) ^ (k + 1)) •
                  iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev +
                (∑ j : Fin s, h • (M.aTildeExt i j).eval α •
                  ((((k).factorial) : ℝ)⁻¹ * (-(1 - M.c j) * h) ^ k) •
                    iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev) +
                (∑ j : Fin s, h • (M.aExt i j).eval α •
                  ((((k).factorial) : ℝ)⁻¹ * (M.c j * h) ^ k) •
                    iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev)) +
              ((M.gammaStagePoly i (k + 1)).eval α * h ^ (k + 1)) •
                iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          abel
      _ = 0 := by
          rw [h0term, zero_add]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [M.gammaStagePoly_eval i (by omega) α]
          simp only [Nat.add_sub_cancel, smul_smul, ← Finset.sum_smul, ← add_smul, ← sub_smul]
          convert zero_smul ℝ (iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev)
          have hfac : (((k + 1).factorial) : ℝ) = ((k + 1 : ℕ) : ℝ) * (((k).factorial) : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hk1 : (((k + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          have hkf : (((k).factorial) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hT1 : (∑ j : Fin s,
              h * ((M.aTildeExt i j).eval α *
                ((((k).factorial) : ℝ)⁻¹ * (-(1 - M.c j) * h) ^ k))) =
              (((k).factorial) : ℝ)⁻¹ * h ^ (k + 1) *
                ∑ j : Fin s, (M.aTildeExt i j).eval α * (-(1 - M.c j)) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_pow, pow_succ]
            ring
          have hT2 : (∑ j : Fin s,
              h * ((M.aExt i j).eval α * ((((k).factorial) : ℝ)⁻¹ * (M.c j * h) ^ k))) =
              (((k).factorial) : ℝ)⁻¹ * h ^ (k + 1) *
                ∑ j : Fin s, (M.aExt i j).eval α * (M.c j) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_pow, pow_succ]
            ring
          rw [hT1, hT2, hfac, mul_inv_rev]
          have hNegPow : (-h) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * h ^ (k + 1) := by
            rw [← neg_one_mul h, mul_pow]
          have hMulPow : (α * h) ^ (k + 1) = α ^ (k + 1) * h ^ (k + 1) := mul_pow α h (k + 1)
          rw [hNegPow, hMulPow]
          push_cast
          field_simp [hk1, hkf]
          ring
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · have hDiffEq :
        M.quadDefect y (derivWithin y (Set.Icc a b)) tPrev h i α +
          ∑ k ∈ Finset.Icc 1 0,
            ((M.gammaStagePoly i k).eval α * h ^ k) •
              iteratedDerivWithin k y (Set.Icc a b) tPrev =
        (y (tPrev + α * h) - ∑ k ∈ Finset.range 1,
          ((((k).factorial) : ℝ)⁻¹ * ((tPrev + α * h) - tPrev) ^ k) •
            iteratedDerivWithin k y (Set.Icc a b) tPrev) -
        (1 - (M.uExt i).eval α) • (y (tPrev - h) - ∑ k ∈ Finset.range 1,
          ((((k).factorial) : ℝ)⁻¹ * ((tPrev - h) - tPrev) ^ k) •
            iteratedDerivWithin k y (Set.Icc a b) tPrev) -
        h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
          derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h) -
        h • ∑ j : Fin s, (M.aExt i j).eval α •
          derivWithin y (Set.Icc a b) (tPrev + M.c j * h) := by
      have hAlg0 := hAlg
      simp only [Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty, add_zero,
        Finset.range_zero, smul_zero, Finset.sum_const_zero] at hAlg0 ⊢
      dsimp only [quadDefect]
      calc
        y (tPrev + α * h) -
            ((1 - (M.uExt i).eval α) • y (tPrev - h) + (M.uExt i).eval α • y tPrev +
              h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
                derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h) +
              h • ∑ j : Fin s, (M.aExt i j).eval α •
                derivWithin y (Set.Icc a b) (tPrev + M.c j * h))
        _ = (y (tPrev + α * h) -
              ((1 - (M.uExt i).eval α) • y (tPrev - h) + (M.uExt i).eval α • y tPrev +
                h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
                  derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h) +
                h • ∑ j : Fin s, (M.aExt i j).eval α •
                  derivWithin y (Set.Icc a b) (tPrev + M.c j * h))) -
            (∑ k ∈ Finset.range 1,
                ((((k).factorial) : ℝ)⁻¹ * ((tPrev + α * h) - tPrev) ^ k) •
                  iteratedDerivWithin k y (Set.Icc a b) tPrev -
              ((1 - (M.uExt i).eval α) • ∑ k ∈ Finset.range 1,
                  ((((k).factorial) : ℝ)⁻¹ * ((tPrev - h) - tPrev) ^ k) •
                    iteratedDerivWithin k y (Set.Icc a b) tPrev +
                (M.uExt i).eval α • y tPrev)) := by rw [hAlg0, sub_zero]
        _ = _ := by
          rw [smul_sub]
          abel
    rw [hDiffEq]
    have hDerivBound : ∀ z ∈ Set.Icc a b, ‖derivWithin y (Set.Icc a b) z‖ ≤ K := by
      intro z hz
      rw [← iteratedDerivWithin_one]
      exact hK z hz
    have h1 : ‖y (tPrev + α * h) - ∑ k ∈ Finset.range 1,
        ((((k).factorial) : ℝ)⁻¹ * ((tPrev + α * h) - tPrev) ^ k) •
          iteratedDerivWithin k y (Set.Icc a b) tPrev‖ ≤ K * |α| * h := by
      refine hR0.trans_eq ?_
      simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg hh, Nat.factorial_zero, Nat.cast_one,
        div_one]
      ring
    have h2 : ‖(1 - (M.uExt i).eval α) • (y (tPrev - h) - ∑ k ∈ Finset.range 1,
        ((((k).factorial) : ℝ)⁻¹ * ((tPrev - h) - tPrev) ^ k) •
          iteratedDerivWithin k y (Set.Icc a b) tPrev)‖ ≤ |1 - (M.uExt i).eval α| * K * h := by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left hRm1 (abs_nonneg _)).trans_eq ?_
      simp only [sub_sub_cancel_left, abs_neg, abs_of_nonneg hh, Nat.factorial_zero, Nat.cast_one,
        div_one]
      ring
    have h3 : ‖h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
        derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h)‖ ≤
        (∑ j : Fin s, |(M.aTildeExt i j).eval α|) * K * h := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      calc
        h * ‖∑ j : Fin s, (M.aTildeExt i j).eval α •
            derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h)‖
        _ ≤ h * ∑ j : Fin s, |(M.aTildeExt i j).eval α| *
            ‖derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h)‖ := by
            gcongr
            refine (norm_sum_le _ _).trans_eq ?_
            simp [norm_smul]
        _ ≤ h * ∑ j : Fin s, |(M.aTildeExt i j).eval α| * K := by
            gcongr with j _
            exact hDerivBound _ (htStage j)
        _ = (∑ j : Fin s, |(M.aTildeExt i j).eval α|) * K * h := by
            rw [← Finset.sum_mul]; ring
    have h4 : ‖h • ∑ j : Fin s, (M.aExt i j).eval α •
        derivWithin y (Set.Icc a b) (tPrev + M.c j * h)‖ ≤
        (∑ j : Fin s, |(M.aExt i j).eval α|) * K * h := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      calc
        h * ‖∑ j : Fin s, (M.aExt i j).eval α •
            derivWithin y (Set.Icc a b) (tPrev + M.c j * h)‖
        _ ≤ h * ∑ j : Fin s, |(M.aExt i j).eval α| *
            ‖derivWithin y (Set.Icc a b) (tPrev + M.c j * h)‖ := by
            gcongr
            refine (norm_sum_le _ _).trans_eq ?_
            simp [norm_smul]
        _ ≤ h * ∑ j : Fin s, |(M.aExt i j).eval α| * K := by
            gcongr with j _
            exact hDerivBound _ (htStageCurr j)
        _ = (∑ j : Fin s, |(M.aExt i j).eval α|) * K * h := by
            rw [← Finset.sum_mul]; ring
    calc
      ‖(y (tPrev + α * h) - ∑ k ∈ Finset.range 1,
          ((((k).factorial) : ℝ)⁻¹ * ((tPrev + α * h) - tPrev) ^ k) •
            iteratedDerivWithin k y (Set.Icc a b) tPrev) -
        (1 - (M.uExt i).eval α) • (y (tPrev - h) - ∑ k ∈ Finset.range 1,
          ((((k).factorial) : ℝ)⁻¹ * ((tPrev - h) - tPrev) ^ k) •
            iteratedDerivWithin k y (Set.Icc a b) tPrev) -
        h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
          derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h) -
        h • ∑ j : Fin s, (M.aExt i j).eval α •
          derivWithin y (Set.Icc a b) (tPrev + M.c j * h)‖
      _ ≤ K * |α| * h + |1 - (M.uExt i).eval α| * K * h +
          (∑ j : Fin s, |(M.aTildeExt i j).eval α|) * K * h +
          (∑ j : Fin s, |(M.aExt i j).eval α|) * K * h := by
          have t1 := norm_sub_le
            ((y (tPrev + α * h) - ∑ k ∈ Finset.range 1,
                ((((k).factorial) : ℝ)⁻¹ * ((tPrev + α * h) - tPrev) ^ k) •
                  iteratedDerivWithin k y (Set.Icc a b) tPrev) -
              (1 - (M.uExt i).eval α) • (y (tPrev - h) - ∑ k ∈ Finset.range 1,
                ((((k).factorial) : ℝ)⁻¹ * ((tPrev - h) - tPrev) ^ k) •
                  iteratedDerivWithin k y (Set.Icc a b) tPrev) -
              h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
                derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h))
            (h • ∑ j : Fin s, (M.aExt i j).eval α •
              derivWithin y (Set.Icc a b) (tPrev + M.c j * h))
          have t2 := norm_sub_le
            ((y (tPrev + α * h) - ∑ k ∈ Finset.range 1,
                ((((k).factorial) : ℝ)⁻¹ * ((tPrev + α * h) - tPrev) ^ k) •
                  iteratedDerivWithin k y (Set.Icc a b) tPrev) -
              (1 - (M.uExt i).eval α) • (y (tPrev - h) - ∑ k ∈ Finset.range 1,
                ((((k).factorial) : ℝ)⁻¹ * ((tPrev - h) - tPrev) ^ k) •
                  iteratedDerivWithin k y (Set.Icc a b) tPrev))
            (h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
              derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h))
          have t3 := norm_sub_le
            (y (tPrev + α * h) - ∑ k ∈ Finset.range 1,
              ((((k).factorial) : ℝ)⁻¹ * ((tPrev + α * h) - tPrev) ^ k) •
                iteratedDerivWithin k y (Set.Icc a b) tPrev)
            ((1 - (M.uExt i).eval α) • (y (tPrev - h) - ∑ k ∈ Finset.range 1,
              ((((k).factorial) : ℝ)⁻¹ * ((tPrev - h) - tPrev) ^ k) •
                iteratedDerivWithin k y (Set.Icc a b) tPrev))
          linarith
      _ = M.quadDefectRemConst i 1 α * K * h ^ 1 := by
          simp only [quadDefectRemConst, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one,
            pow_one, pow_zero, mul_one]
          ring
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rcases eq_or_lt_of_le hh with rfl | hpos
    · simp only [quadDefect, mul_zero, add_zero, sub_zero, zero_smul]
      have h0 :
          y tPrev - ((1 - (M.uExt i).eval α) • y tPrev + (M.uExt i).eval α • y tPrev) = 0 := by
        rw [← add_smul]
        simp
      rw [h0, zero_add]
      have hsum0 : ∑ k ∈ Finset.Icc 1 (n + 1),
          ((M.gammaStagePoly i k).eval α * (0 : ℝ) ^ k) •
            iteratedDerivWithin k y (Set.Icc a b) tPrev = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
        simp [zero_pow hk0]
      simp only [Nat.add_sub_cancel]
      rw [hsum0, norm_zero, zero_pow (by omega), mul_zero]
    · have hlt : a < b := by
        have : tPrev - h < tPrev := by linarith
        linarith [htPrevSub.1, htPrev.2]
      have hyDeriv : ContDiffOn ℝ (n + 1) (derivWithin y (Set.Icc a b)) (Set.Icc a b) := by
        have hCont : ContDiffOn ℝ ((n + 1 + 1 : ℕ) : WithTop ℕ∞) y (Set.Icc a b) := hy
        push_cast at hCont
        exact hCont.derivWithin (uniqueDiffOn_Icc hlt) le_rfl
      have hKDeriv : ∀ z ∈ Set.Icc a b,
          ‖iteratedDerivWithin (n + 1) (derivWithin y (Set.Icc a b)) (Set.Icc a b) z‖ ≤ K := by
        intro z hz
        rw [iteratedDerivWithin_derivWithin_eq_succ]
        exact hK z hz
      have hDiffEq :
          M.quadDefect y (derivWithin y (Set.Icc a b)) tPrev h i α +
            ∑ k ∈ Finset.Icc 1 (n + 1),
              ((M.gammaStagePoly i k).eval α * h ^ k) •
                iteratedDerivWithin k y (Set.Icc a b) tPrev =
          (y (tPrev + α * h) - ∑ k ∈ Finset.range (n + 2),
            ((((k).factorial) : ℝ)⁻¹ * ((tPrev + α * h) - tPrev) ^ k) •
              iteratedDerivWithin k y (Set.Icc a b) tPrev) -
          (1 - (M.uExt i).eval α) • (y (tPrev - h) - ∑ k ∈ Finset.range (n + 2),
            ((((k).factorial) : ℝ)⁻¹ * ((tPrev - h) - tPrev) ^ k) •
              iteratedDerivWithin k y (Set.Icc a b) tPrev) -
          h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
            (derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h) - ∑ k ∈ Finset.range (n + 1),
              ((((k).factorial) : ℝ)⁻¹ * ((tPrev - (1 - M.c j) * h) - tPrev) ^ k) •
                iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev) -
          h • ∑ j : Fin s, (M.aExt i j).eval α •
            (derivWithin y (Set.Icc a b) (tPrev + M.c j * h) - ∑ k ∈ Finset.range (n + 1),
              ((((k).factorial) : ℝ)⁻¹ * ((tPrev + M.c j * h) - tPrev) ^ k) •
                iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev) := by
        have hAlg' := hAlg
        dsimp only [quadDefect]
        calc
          y (tPrev + α * h) -
              ((1 - (M.uExt i).eval α) • y (tPrev - h) + (M.uExt i).eval α • y tPrev +
                h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
                  derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h) +
                h • ∑ j : Fin s, (M.aExt i j).eval α •
                  derivWithin y (Set.Icc a b) (tPrev + M.c j * h)) +
              ∑ k ∈ Finset.Icc 1 (n + 1),
                ((M.gammaStagePoly i k).eval α * h ^ k) •
                  iteratedDerivWithin k y (Set.Icc a b) tPrev
          _ = (y (tPrev + α * h) -
                ((1 - (M.uExt i).eval α) • y (tPrev - h) + (M.uExt i).eval α • y tPrev +
                  h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
                    derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h) +
                  h • ∑ j : Fin s, (M.aExt i j).eval α •
                    derivWithin y (Set.Icc a b) (tPrev + M.c j * h)) +
                ∑ k ∈ Finset.Icc 1 (n + 1),
                  ((M.gammaStagePoly i k).eval α * h ^ k) •
                    iteratedDerivWithin k y (Set.Icc a b) tPrev) -
              ((∑ k ∈ Finset.range (n + 2),
                  ((((k).factorial) : ℝ)⁻¹ * ((tPrev + α * h) - tPrev) ^ k) •
                    iteratedDerivWithin k y (Set.Icc a b) tPrev) -
                ((1 - (M.uExt i).eval α) •
                    (∑ k ∈ Finset.range (n + 2),
                      ((((k).factorial) : ℝ)⁻¹ * ((tPrev - h) - tPrev) ^ k) •
                        iteratedDerivWithin k y (Set.Icc a b) tPrev) +
                  (M.uExt i).eval α • y tPrev +
                  h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
                    (∑ k ∈ Finset.range (n + 1),
                      ((((k).factorial) : ℝ)⁻¹ * ((tPrev - (1 - M.c j) * h) - tPrev) ^ k) •
                        iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev) +
                  h • ∑ j : Fin s, (M.aExt i j).eval α •
                    (∑ k ∈ Finset.range (n + 1),
                      ((((k).factorial) : ℝ)⁻¹ * ((tPrev + M.c j * h) - tPrev) ^ k) •
                        iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev)) +
                ∑ k ∈ Finset.Icc 1 (n + 1),
                  ((M.gammaStagePoly i k).eval α * h ^ k) •
                    iteratedDerivWithin k y (Set.Icc a b) tPrev) := by rw [hAlg', sub_zero]
          _ = _ := by
              simp only [Finset.sum_sub_distrib, smul_sub]
              abel
      simp only [Nat.add_sub_cancel]
      rw [hDiffEq]
      have hb1 : ‖y (tPrev + α * h) - ∑ k ∈ Finset.range (n + 2),
          ((((k).factorial) : ℝ)⁻¹ * ((tPrev + α * h) - tPrev) ^ k) •
            iteratedDerivWithin k y (Set.Icc a b) tPrev‖ ≤
          K * |α| ^ (n + 2) / (((n + 1).factorial) : ℝ) * h ^ (n + 2) := by
        refine hR0.trans_eq ?_
        simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg hh, mul_pow]
        ring
      have hb2 : ‖(1 - (M.uExt i).eval α) • (y (tPrev - h) - ∑ k ∈ Finset.range (n + 2),
          ((((k).factorial) : ℝ)⁻¹ * ((tPrev - h) - tPrev) ^ k) •
            iteratedDerivWithin k y (Set.Icc a b) tPrev)‖ ≤
          |1 - (M.uExt i).eval α| * K / (((n + 1).factorial) : ℝ) * h ^ (n + 2) := by
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left hRm1 (abs_nonneg _)).trans_eq ?_
        simp only [sub_sub_cancel_left, abs_neg, abs_of_nonneg hh]
        ring
      have hb3 : ‖h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
          (derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h) - ∑ k ∈ Finset.range (n + 1),
            ((((k).factorial) : ℝ)⁻¹ * ((tPrev - (1 - M.c j) * h) - tPrev) ^ k) •
              iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev)‖ ≤
          (∑ j : Fin s, |(M.aTildeExt i j).eval α| * |1 - M.c j| ^ (n + 1)) * K /
            (((n).factorial) : ℝ) * h ^ (n + 2) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
        have hTerm : ∀ j : Fin s,
            ‖derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h) - ∑ k ∈ Finset.range (n + 1),
              ((((k).factorial) : ℝ)⁻¹ * ((tPrev - (1 - M.c j) * h) - tPrev) ^ k) •
                iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev‖ ≤
            K * |1 - M.c j| ^ (n + 1) * h ^ (n + 1) / (((n).factorial) : ℝ) := by
          intro j
          have hT := taylor_point_bound (a := a) (b := b) hlt.le hyDeriv htPrev (htStage j) hKDeriv
          simp only [iteratedDerivWithin_derivWithin_eq_succ] at hT
          refine hT.trans_eq ?_
          simp only [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg hh, mul_pow]
          ring
        calc
          h * ‖∑ j : Fin s, (M.aTildeExt i j).eval α •
              (derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h) - ∑ k ∈ Finset.range (n + 1),
                ((((k).factorial) : ℝ)⁻¹ * ((tPrev - (1 - M.c j) * h) - tPrev) ^ k) •
                  iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev)‖
          _ ≤ h * ∑ j : Fin s, |(M.aTildeExt i j).eval α| *
              (K * |1 - M.c j| ^ (n + 1) * h ^ (n + 1) / (((n).factorial) : ℝ)) := by
              gcongr
              refine (norm_sum_le _ _).trans ?_
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hTerm j) (abs_nonneg _)
          _ = (∑ j : Fin s, |(M.aTildeExt i j).eval α| * |1 - M.c j| ^ (n + 1)) * K /
                (((n).factorial) : ℝ) * h ^ (n + 2) := by
              have hEqj : ∀ j : Fin s,
                  |(M.aTildeExt i j).eval α| *
                    (K * |1 - M.c j| ^ (n + 1) * h ^ (n + 1) / (((n).factorial) : ℝ)) =
                  (|(M.aTildeExt i j).eval α| * |1 - M.c j| ^ (n + 1)) *
                    (K * h ^ (n + 1) / (((n).factorial) : ℝ)) := fun j ↦ by ring
              simp only [hEqj, ← Finset.sum_mul]
              have hp : h ^ (n + 2) = h * h ^ (n + 1) := by ring
              rw [hp]; ring
      have hb4 : ‖h • ∑ j : Fin s, (M.aExt i j).eval α •
          (derivWithin y (Set.Icc a b) (tPrev + M.c j * h) - ∑ k ∈ Finset.range (n + 1),
            ((((k).factorial) : ℝ)⁻¹ * ((tPrev + M.c j * h) - tPrev) ^ k) •
              iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev)‖ ≤
          (∑ j : Fin s, |(M.aExt i j).eval α| * |M.c j| ^ (n + 1)) * K /
            (((n).factorial) : ℝ) * h ^ (n + 2) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
        have hTerm : ∀ j : Fin s,
            ‖derivWithin y (Set.Icc a b) (tPrev + M.c j * h) - ∑ k ∈ Finset.range (n + 1),
              ((((k).factorial) : ℝ)⁻¹ * ((tPrev + M.c j * h) - tPrev) ^ k) •
                iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev‖ ≤
            K * |M.c j| ^ (n + 1) * h ^ (n + 1) / (((n).factorial) : ℝ) := by
          intro j
          have hT :=
            taylor_point_bound (a := a) (b := b) hlt.le hyDeriv htPrev (htStageCurr j) hKDeriv
          simp only [iteratedDerivWithin_derivWithin_eq_succ] at hT
          refine hT.trans_eq ?_
          simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg hh, mul_pow]
          ring
        calc
          h * ‖∑ j : Fin s, (M.aExt i j).eval α •
              (derivWithin y (Set.Icc a b) (tPrev + M.c j * h) - ∑ k ∈ Finset.range (n + 1),
                ((((k).factorial) : ℝ)⁻¹ * ((tPrev + M.c j * h) - tPrev) ^ k) •
                  iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev)‖
          _ ≤ h * ∑ j : Fin s, |(M.aExt i j).eval α| *
              (K * |M.c j| ^ (n + 1) * h ^ (n + 1) / (((n).factorial) : ℝ)) := by
              gcongr
              refine (norm_sum_le _ _).trans ?_
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hTerm j) (abs_nonneg _)
          _ = (∑ j : Fin s, |(M.aExt i j).eval α| * |M.c j| ^ (n + 1)) * K /
                (((n).factorial) : ℝ) * h ^ (n + 2) := by
              have hEqj : ∀ j : Fin s,
                  |(M.aExt i j).eval α| *
                    (K * |M.c j| ^ (n + 1) * h ^ (n + 1) / (((n).factorial) : ℝ)) =
                  (|(M.aExt i j).eval α| * |M.c j| ^ (n + 1)) *
                    (K * h ^ (n + 1) / (((n).factorial) : ℝ)) := fun j ↦ by ring
              simp only [hEqj, ← Finset.sum_mul]
              have hp : h ^ (n + 2) = h * h ^ (n + 1) := by ring
              rw [hp]; ring
      calc
        ‖(y (tPrev + α * h) - ∑ k ∈ Finset.range (n + 2),
            ((((k).factorial) : ℝ)⁻¹ * ((tPrev + α * h) - tPrev) ^ k) •
              iteratedDerivWithin k y (Set.Icc a b) tPrev) -
          (1 - (M.uExt i).eval α) • (y (tPrev - h) - ∑ k ∈ Finset.range (n + 2),
            ((((k).factorial) : ℝ)⁻¹ * ((tPrev - h) - tPrev) ^ k) •
              iteratedDerivWithin k y (Set.Icc a b) tPrev) -
          h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
            (derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h) - ∑ k ∈ Finset.range (n + 1),
              ((((k).factorial) : ℝ)⁻¹ * ((tPrev - (1 - M.c j) * h) - tPrev) ^ k) •
                iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev) -
          h • ∑ j : Fin s, (M.aExt i j).eval α •
            (derivWithin y (Set.Icc a b) (tPrev + M.c j * h) - ∑ k ∈ Finset.range (n + 1),
              ((((k).factorial) : ℝ)⁻¹ * ((tPrev + M.c j * h) - tPrev) ^ k) •
                iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev)‖
        _ ≤ K * |α| ^ (n + 2) / (((n + 1).factorial) : ℝ) * h ^ (n + 2) +
            |1 - (M.uExt i).eval α| * K / (((n + 1).factorial) : ℝ) * h ^ (n + 2) +
            (∑ j : Fin s, |(M.aTildeExt i j).eval α| * |1 - M.c j| ^ (n + 1)) * K /
              (((n).factorial) : ℝ) * h ^ (n + 2) +
            (∑ j : Fin s, |(M.aExt i j).eval α| * |M.c j| ^ (n + 1)) * K /
              (((n).factorial) : ℝ) * h ^ (n + 2) := by
            have t1 := norm_sub_le
              ((y (tPrev + α * h) - ∑ k ∈ Finset.range (n + 2),
                  ((((k).factorial) : ℝ)⁻¹ * ((tPrev + α * h) - tPrev) ^ k) •
                    iteratedDerivWithin k y (Set.Icc a b) tPrev) -
                (1 - (M.uExt i).eval α) • (y (tPrev - h) - ∑ k ∈ Finset.range (n + 2),
                  ((((k).factorial) : ℝ)⁻¹ * ((tPrev - h) - tPrev) ^ k) •
                    iteratedDerivWithin k y (Set.Icc a b) tPrev) -
                h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
                  (derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h) -
                    ∑ k ∈ Finset.range (n + 1),
                      ((((k).factorial) : ℝ)⁻¹ * ((tPrev - (1 - M.c j) * h) - tPrev) ^ k) •
                        iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev))
              (h • ∑ j : Fin s, (M.aExt i j).eval α •
                (derivWithin y (Set.Icc a b) (tPrev + M.c j * h) - ∑ k ∈ Finset.range (n + 1),
                  ((((k).factorial) : ℝ)⁻¹ * ((tPrev + M.c j * h) - tPrev) ^ k) •
                    iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev))
            have t2 := norm_sub_le
              ((y (tPrev + α * h) - ∑ k ∈ Finset.range (n + 2),
                  ((((k).factorial) : ℝ)⁻¹ * ((tPrev + α * h) - tPrev) ^ k) •
                    iteratedDerivWithin k y (Set.Icc a b) tPrev) -
                (1 - (M.uExt i).eval α) • (y (tPrev - h) - ∑ k ∈ Finset.range (n + 2),
                  ((((k).factorial) : ℝ)⁻¹ * ((tPrev - h) - tPrev) ^ k) •
                    iteratedDerivWithin k y (Set.Icc a b) tPrev))
              (h • ∑ j : Fin s, (M.aTildeExt i j).eval α •
                (derivWithin y (Set.Icc a b) (tPrev - (1 - M.c j) * h) - ∑ k ∈ Finset.range (n + 1),
                  ((((k).factorial) : ℝ)⁻¹ * ((tPrev - (1 - M.c j) * h) - tPrev) ^ k) •
                    iteratedDerivWithin (k + 1) y (Set.Icc a b) tPrev))
            have t3 := norm_sub_le
              (y (tPrev + α * h) - ∑ k ∈ Finset.range (n + 2),
                ((((k).factorial) : ℝ)⁻¹ * ((tPrev + α * h) - tPrev) ^ k) •
                  iteratedDerivWithin k y (Set.Icc a b) tPrev)
              ((1 - (M.uExt i).eval α) • (y (tPrev - h) - ∑ k ∈ Finset.range (n + 2),
                ((((k).factorial) : ℝ)⁻¹ * ((tPrev - h) - tPrev) ^ k) •
                  iteratedDerivWithin k y (Set.Icc a b) tPrev))
            linarith
        _ = M.quadDefectRemConst i (n + 2) α * K * h ^ (n + 2) := by
            simp only [quadDefectRemConst, Nat.add_sub_cancel]
            have h2n : n + 2 - 1 = n + 1 := by omega
            rw [h2n]
            ring

/-- When $y^{(p)} = 0$ on $[a, b]$ (for example, $y$ is a polynomial of degree $< p$),
`quadDefect` equals $-\sum_{k=1}^{p-1} \Gamma_{ik}(\alpha) h^k y^{(k)}(t_{\mathrm{prev}})$
identically. -/
theorem quadDefect_eq_neg_sum_of_iteratedDeriv_eq_zero (M : TSRKMethod s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : ℝ → E} {a b tPrev h : ℝ}
    {p : ℕ} (hp : 1 ≤ p) (hh : 0 ≤ h)
    (hy : ContDiffOn ℝ p y (Set.Icc a b))
    (htPrev : tPrev ∈ Set.Icc a b)
    (htPrevSub : tPrev - h ∈ Set.Icc a b)
    (htStage : ∀ j : Fin s, tPrev - (1 - M.c j) * h ∈ Set.Icc a b)
    (htStageCurr : ∀ j : Fin s, tPrev + M.c j * h ∈ Set.Icc a b)
    (i : Fin (s + 1)) {α : ℝ} (htAlpha : tPrev + α * h ∈ Set.Icc a b)
    (hZero : ∀ z ∈ Set.Icc a b, iteratedDerivWithin p y (Set.Icc a b) z = 0) :
    M.quadDefect y (derivWithin y (Set.Icc a b)) tPrev h i α =
      -∑ k ∈ Finset.Icc 1 (p - 1),
        ((M.gammaStagePoly i k).eval α * h ^ k) •
          iteratedDerivWithin k y (Set.Icc a b) tPrev := by
  have hB := M.quadDefect_taylor_bound (K := 0) hp hh hy htPrev htPrevSub htStage htStageCurr
    i htAlpha fun z hz ↦ by simp [hZero z hz]
  simp only [mul_zero, zero_mul, norm_le_zero_iff, add_eq_zero_iff_eq_neg] at hB
  exact hB

end TSRKMethod

/-- Along an `IsRFDESolution` $y$ on $[a, b]$ with $0 < h$ and $c_i h \le r$,
$h \, d^{[n], i}((\alpha - c_i) h)$ equals
`M.quadDefect y (derivWithin y (Set.Icc a b)) (t0 + n * h) h i α`. -/
theorem localDefect_apply_eq_quadDefect (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E}
    {a b t0 : ℝ} {φInit : HistorySpace r E} {y : ℝ → E} (hSol : IsRFDESolution f a b φInit y)
    (hab : a < b) {h : ℝ} (hh : 0 < h) (hStepBound : ∀ i : Fin (s + 1), M.cExt i * h ≤ r)
    (n : ℕ) (hnLo : a ≤ t0 + (n : ℝ) * h - h)
    (hnHi : t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h ≤ b)
    (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h)))
    (hyCurr : ContinuousOn y
      (Set.Icc (t0 - r - h) (t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h)))
    (i : Fin (s + 1)) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (M.cExt i))
    (hωMem : (α - M.cExt i) * h ∈ Set.Icc (-r) 0) :
    h • localDefect M hM f y t0 h hh.le n hyPrev hyCurr ⟨(α - M.cExt i) * h, hωMem⟩ i.castSucc =
      M.quadDefect y (derivWithin y (Set.Icc a b)) (t0 + (n : ℝ) * h) h i α := by
  have hr : 0 ≤ r := by
    have := hStepBound (Fin.last s)
    simp only [TSRKMethod.cExt_last, one_mul] at this
    linarith
  have hωGe : -M.cExt i * h ≤ (α - M.cExt i) * h := by nlinarith [hα.1]
  have harg : (α - M.cExt i) * h / h + M.cExt i = α := by field_simp [hh.ne']; ring
  have h1 : 1 ≤ M.maxAbsNode := M.one_le_maxAbsNode
  have hDerivAt : ∀ t ∈ Set.Icc a b,
      ∀ (htCont : ContinuousOn y (Set.Icc (t - r) t)),
        f t (historyShift y t htCont) = derivWithin y (Set.Icc a b) t := by
    intro t ht htCont
    have hd := hSol.hasDerivWithinAt t ht
    have heq : historyShift y t htCont = historyShift y t (hSol.continuousOn.mono (by
        intro x hx
        exact ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩)) := by
      ext θ; rfl
    rw [heq, hd.derivWithin ((uniqueDiffOn_Icc hab) t ht)]
  have hStagePrev : ∀ j : Fin s,
      M.stageRHS f (t0 + (n : ℝ) * h) h
          (stageComponent (exactStageSeq M hM y t0 h hh.le n hyPrev)) j.castSucc.castSucc =
        derivWithin y (Set.Icc a b) (t0 + (n : ℝ) * h - (1 - M.c j) * h) := by
    intro j
    rw [TSRKMethod.stageRHS_castSucc_castSucc]
    have htEq : t0 + (n : ℝ) * h + (M.c j - 1) * h =
        t0 + (n : ℝ) * h - (1 - M.c j) * h := by ring
    have hcj0 : 0 ≤ M.c j := hM.1 j
    have hcj1 : M.c j ≤ M.maxAbsNode := by
      have := abs_le.mp (M.abs_cExt_le_maxAbsNode j.castSucc)
      simpa using this.2
    have htMem : t0 + (n : ℝ) * h - (1 - M.c j) * h ∈ Set.Icc a b := by
      refine ⟨by nlinarith, ?_⟩
      have : t0 + (n : ℝ) * h - (1 - M.c j) * h ≤
          t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h := by
        push_cast; nlinarith
      linarith
    have hShift :
        stageComponent (exactStageSeq M hM y t0 h hh.le n hyPrev) j.castSucc.castSucc =
          historyShift y (t0 + (n : ℝ) * h - (1 - M.c j) * h)
            (hSol.continuousOn.mono (by
              intro x hx
              exact ⟨by linarith [hx.1, htMem.1], by linarith [hx.2, htMem.2]⟩)) := by
      ext θ
      simp only [stageComponent_apply, exactStageSeq_apply_castSucc_castSucc, historyShift_apply]
      congr 1; ring
    rw [htEq, hShift]
    exact hDerivAt _ htMem _
  have hStageCurr : ∀ j : Fin s,
      M.stageRHS f (t0 + (n : ℝ) * h + h) h
          (stageComponent (exactStageSeq M hM y t0 h hh.le (n + 1) hyCurr)) j.castSucc.castSucc =
        derivWithin y (Set.Icc a b) (t0 + (n : ℝ) * h + M.c j * h) := by
    intro j
    rw [TSRKMethod.stageRHS_castSucc_castSucc]
    have htEq : t0 + (n : ℝ) * h + h + (M.c j - 1) * h =
        t0 + (n : ℝ) * h + M.c j * h := by ring
    have hcj0 : 0 ≤ M.c j := hM.1 j
    have hcj1 : M.c j ≤ M.maxAbsNode := by
      have := abs_le.mp (M.abs_cExt_le_maxAbsNode j.castSucc)
      simpa using this.2
    have htMem : t0 + (n : ℝ) * h + M.c j * h ∈ Set.Icc a b := by
      refine ⟨by nlinarith, ?_⟩
      have : t0 + (n : ℝ) * h + M.c j * h ≤
          t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h := by
        push_cast; nlinarith
      linarith
    have hShift :
        stageComponent (exactStageSeq M hM y t0 h hh.le (n + 1) hyCurr) j.castSucc.castSucc =
          historyShift y (t0 + (n : ℝ) * h + M.c j * h)
            (hSol.continuousOn.mono (by
              intro x hx
              exact ⟨by linarith [hx.1, htMem.1], by linarith [hx.2, htMem.2]⟩)) := by
      ext θ
      simp only [stageComponent_apply, exactStageSeq_apply_castSucc_castSucc, historyShift_apply]
      congr 1; push_cast; ring
    rw [htEq, hShift]
    exact hDerivAt _ htMem _
  rw [localDefect_apply,
    localDefectFun_apply_castSucc_of_ge M f (t0 + (n : ℝ) * h) h hh.ne' _ _
      ⟨(α - M.cExt i) * h, hωMem⟩ i hωGe]
  simp only [smul_inv_smul₀ hh.ne', Pi.add_apply, Pi.smul_apply,
    TSRKMethod.matVecMul_matM_castSucc, TSRKMethod.matVecMul_matATilde_castSucc,
    TSRKMethod.matVecMul_matA_castSucc, M.uShiftedExt_of_ge h i hωGe,
    M.aTildeShiftedExt_of_ge h i _ hωGe, M.aShiftedExt_of_ge h i _ hωGe, harg,
    exactStageSeq_apply_last, exactStageSeq_apply_last_castSucc, hStagePrev, hStageCurr,
    TSRKMethod.quadDefect]
  have hPrevLast : t0 + ((n : ℝ) - 1) * h = t0 + (n : ℝ) * h - h := by ring
  have hPrevStage : t0 + (n : ℝ) * h + 0 = t0 + (n : ℝ) * h := by ring
  rw [hPrevLast, hPrevStage]
  congr 1
  revert hωMem
  refine Fin.lastCases ?_ ?_ i
  · intro hωMem
    simp only [TSRKMethod.cExt_last, exactStageSeq_apply_last_castSucc, Nat.cast_add, Nat.cast_one]
    congr 1; ring
  · intro k hωMem
    simp only [TSRKMethod.cExt_castSucc, exactStageSeq_apply_castSucc_castSucc,
      Nat.cast_add, Nat.cast_one]
    congr 1; ring

/-- **Lemma 3.3**: For a $C^p$ solution $y$ ($p \ge 1$) of the RFDE,
$h d^{[n], i}((\alpha - c_i) h) = -\sum_{k=1}^{p-1} \Gamma_{ik}(\alpha) h^k
y^{(k)}(t_{\mathrm{prev}}) + O(h^p)$ uniformly in $\alpha \in [0, c_i]$ and $n$. -/
theorem localDefect_taylor_expansion (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E}
    {a b t0 K : ℝ} {φInit : HistorySpace r E} {y : ℝ → E}
    (hSol : IsRFDESolution f a b φInit y) (hab : a < b)
    {p : ℕ} (hp : 1 ≤ p) (hy : ContDiffOn ℝ p y (Set.Icc a b))
    (hK : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin p y (Set.Icc a b) z‖ ≤ K) :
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
            ∑ k ∈ Finset.Icc 1 (p - 1),
              ((M.gammaStagePoly i k).eval α * h ^ k) •
                iteratedDerivWithin k y (Set.Icc a b) (t0 + (n : ℝ) * h)‖ ≤
          C * h ^ p := by
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK a (Set.left_mem_Icc.mpr hab.le))
  have hContRem : ∀ i : Fin (s + 1), Continuous (M.quadDefectRemConst i p) := by
    intro i
    change Continuous (fun α : ℝ ↦ M.quadDefectRemConst i p α)
    simp only [TSRKMethod.quadDefectRemConst]
    fun_prop
  have hBdd : ∀ i : Fin (s + 1), ∃ Ci : ℝ, 0 ≤ Ci ∧
      ∀ α ∈ Set.Icc (0 : ℝ) (M.cExt i), M.quadDefectRemConst i p α ≤ Ci := by
    intro i
    have hne : (Set.Icc (0 : ℝ) (M.cExt i)).Nonempty :=
      ⟨0, ⟨le_rfl, M.cExt_nonneg hM i⟩⟩
    obtain ⟨α0, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (hContRem i).continuousOn
    exact ⟨M.quadDefectRemConst i p α0, M.quadDefectRemConst_nonneg i p α0, fun α hα ↦ hmax hα⟩
  choose Ci hCi0 hCi using hBdd
  refine ⟨(∑ i : Fin (s + 1), Ci i) * K,
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ hCi0 i) hK0, ?_⟩
  intro h hh hStepBound n hnLo hnHi hyPrev hyCurr i α hα hωMem
  rw [localDefect_apply_eq_quadDefect M hM hSol hab hh hStepBound n hnLo hnHi hyPrev hyCurr
    i hα hωMem]
  have h1 : 1 ≤ M.maxAbsNode := M.one_le_maxAbsNode
  have hci0 : 0 ≤ M.cExt i := M.cExt_nonneg hM i
  have hciMax : M.cExt i ≤ M.maxAbsNode := (abs_le.mp (M.abs_cExt_le_maxAbsNode i)).2
  have htPrev : t0 + (n : ℝ) * h ∈ Set.Icc a b := by
    refine ⟨by linarith, ?_⟩
    have : t0 + (n : ℝ) * h ≤ t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h := by
      push_cast; nlinarith
    linarith
  have htPrevSub : t0 + (n : ℝ) * h - h ∈ Set.Icc a b :=
    ⟨hnLo, by linarith [htPrev.2]⟩
  have htStage : ∀ j : Fin s, t0 + (n : ℝ) * h - (1 - M.c j) * h ∈ Set.Icc a b := by
    intro j
    have hcj0 : 0 ≤ M.c j := hM.1 j
    have hcjMax : M.c j ≤ M.maxAbsNode := by
      simpa using (abs_le.mp (M.abs_cExt_le_maxAbsNode j.castSucc)).2
    refine ⟨by nlinarith, ?_⟩
    have : t0 + (n : ℝ) * h - (1 - M.c j) * h ≤
        t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h := by
      push_cast; nlinarith
    linarith
  have htStageCurr : ∀ j : Fin s, t0 + (n : ℝ) * h + M.c j * h ∈ Set.Icc a b := by
    intro j
    have hcj0 : 0 ≤ M.c j := hM.1 j
    have hcjMax : M.c j ≤ M.maxAbsNode := by
      simpa using (abs_le.mp (M.abs_cExt_le_maxAbsNode j.castSucc)).2
    refine ⟨by nlinarith, ?_⟩
    have : t0 + (n : ℝ) * h + M.c j * h ≤
        t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h := by
      push_cast; nlinarith
    linarith
  have htAlpha : t0 + (n : ℝ) * h + α * h ∈ Set.Icc a b := by
    refine ⟨by nlinarith [hα.1], ?_⟩
    have : t0 + (n : ℝ) * h + α * h ≤
        t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h := by
      push_cast; nlinarith [hα.2]
    linarith
  have hQ := M.quadDefect_taylor_bound hp hh.le hy htPrev htPrevSub htStage htStageCurr
    i htAlpha hK
  refine hQ.trans ?_
  have hCiLe : Ci i ≤ ∑ j : Fin (s + 1), Ci j :=
    Finset.single_le_sum (fun j _ ↦ hCi0 j) (Finset.mem_univ i)
  have hRemLe : M.quadDefectRemConst i p α ≤ ∑ j : Fin (s + 1), Ci j :=
    (hCi i α hα).trans hCiLe
  gcongr

end TaylorExpansion

section UniformStageOrderAndTheorem311

variable {s : ℕ}

namespace TSRKMethod

/-- Algebraic condition for uniform stage order $q$ (Theorem 3.8): $\Gamma_k(\alpha) = 0$ on
$[0, 1]$ and $\Gamma_{ik}(\alpha) = 0$ on $[0, c_i]$ for all $1 \le k \le q$ and
$i = 1, \dots, s$. -/
def HasUniformStageOrderCond (M : TSRKMethod s) (q : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 1 q,
    (∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly k).eval α = 0) ∧
    (∀ (i : Fin s) (α : ℝ), α ∈ Set.Icc (0 : ℝ) (M.c i) →
      (M.gammaStagePoly i.castSucc k).eval α = 0)

/-- Equivalent formulation of `HasUniformStageOrderCond` indexed over `Fin (s + 1)`. -/
lemma hasUniformStageOrderCond_iff_ext (M : TSRKMethod s) (q : ℕ) :
    M.HasUniformStageOrderCond q ↔
      ∀ k ∈ Finset.Icc 1 q, ∀ (i : Fin (s + 1)) (α : ℝ),
        α ∈ Set.Icc (0 : ℝ) (M.cExt i) → (M.gammaStagePoly i k).eval α = 0 := by
  constructor
  · intro h k hk i α hα
    revert hα
    refine Fin.lastCases ?_ ?_ i
    · intro hα
      rw [cExt_last] at hα
      exact (h k hk).1 α hα
    · intro j hα
      rw [cExt_castSucc] at hα
      exact (h k hk).2 j α hα
  · intro h k hk
    exact ⟨fun α hα ↦ h k hk (Fin.last s) α (by simpa using hα),
      fun j α hα ↦ h k hk j.castSucc α (by simpa using hα)⟩

lemma hasUniformStageOrderCond_mono (M : TSRKMethod s) {q1 q2 : ℕ} (hq : q1 ≤ q2)
    (h : M.HasUniformStageOrderCond q2) : M.HasUniformStageOrderCond q1 :=
  fun k hk ↦ h k (Finset.Icc_subset_Icc_right hq hk)

/-- **Theorem 3.8 (sufficiency)**: If `M` satisfies `HasUniformStageOrderCond q`, then for every
$C^{q+1}$ RFDE solution $y$, the local discretization defect satisfies uniform stage consistency
of order $q$, i.e. $\max_{n=1,\dots,N} \vvvert d^{[n]} \vvvert = O(h^q)$ as $h \to 0^+$. -/
theorem uniformStageConsistency_of_hasUniformStageOrderCond (M : TSRKMethod s)
    (hM : M.IsBasicValid) {q : ℕ} (hOrder : M.HasUniformStageOrderCond q)
    {r : ℝ} (_hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {a b t0 : ℝ} {φInit : HistorySpace r E} {y : ℝ → E}
    (hSol : IsRFDESolution f a b φInit y) (hab : a < b)
    (hy : ContDiffOn ℝ (q + 1) y (Set.Icc a b))
    {K : ℝ} (hK : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin (q + 1) y (Set.Icc a b) z‖ ≤ K)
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
    HasUniformStageConsistency dErr N hN q := by
  obtain ⟨C, hC0, hTaylor⟩ := localDefect_taylor_expansion M hM hSol hab (Nat.succ_pos q) hy hK
  rw [hasUniformStageConsistency_def, Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
  have hEv := hSelf.and (hMesh.and hdErr)
  refine hEv.mono fun h ⟨hh, ⟨haLo, _, hMaxR, hbHi⟩, hdAt⟩ ↦ ?_
  have hStepBound : ∀ i : Fin (s + 1), M.cExt i * h ≤ r := by
    intro i
    have hci : M.cExt i ≤ M.maxAbsNode := (abs_le.mp (M.abs_cExt_le_maxAbsNode i)).2
    nlinarith
  have hSupLe : Finset.sup' (Finset.Icc 1 (N h)) (Finset.nonempty_Icc.mpr (hN h))
      (fun n ↦ ‖dErr h n‖) ≤ C * h ^ q := by
    rw [Finset.sup'_le_iff]
    intro n hn
    obtain ⟨hh', hyPrev, hyCurr, hdEq⟩ := hdAt n hn
    rw [hdEq]
    refine norm_stageHistorySpace_le _ (mul_nonneg hC0 (pow_nonneg hh.le q)) fun ω j ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [localDefect_apply, localDefectFun_apply_last, norm_zero]
      exact mul_nonneg hC0 (pow_nonneg hh.le q)
    · by_cases hωGe : -M.cExt i * h ≤ ω.1
      · set α : ℝ := ω.1 / h + M.cExt i
        have hα : α ∈ Set.Icc (0 : ℝ) (M.cExt i) := by
          refine ⟨?_, ?_⟩
          · have h1 : -M.cExt i ≤ ω.1 / h := (le_div_iff₀ hh).mpr (by linarith)
            linarith
          · have h2 : ω.1 / h ≤ 0 := (div_le_iff₀ hh).mpr (by linarith [ω.2.2])
            linarith
        have hωEq : (α - M.cExt i) * h = ω.1 := by dsimp only [α]; field_simp [hh.ne']; ring
        have hωMem : (α - M.cExt i) * h ∈ Set.Icc (-r) 0 := by rw [hωEq]; exact ω.2
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N h := (Finset.mem_Icc.mp hn).2
        have hnSub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
        have hnCast : (((n - 1 : ℕ) + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hnSub
        have hnLo : a ≤ t0 + ((n - 1 : ℕ) : ℝ) * h - h := by
          have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hnHi : t0 + ((((n - 1 : ℕ) + 1 : ℕ) : ℝ) + M.maxAbsNode) * h ≤ b := by
          rw [hnCast]
          have : (n : ℝ) ≤ (N h : ℝ) := Nat.cast_le.mpr hnN
          nlinarith
        have hT := hTaylor h hh hStepBound (n - 1) hnLo hnHi hyPrev hyCurr i α hα hωMem
        have hVanish :
            ∑ k ∈ Finset.Icc 1 (q + 1 - 1),
              ((M.gammaStagePoly i k).eval α * h ^ k) •
                iteratedDerivWithin k y (Set.Icc a b) (t0 + ((n - 1 : ℕ) : ℝ) * h) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Nat.add_sub_cancel] at hk
          have hk0 := (M.hasUniformStageOrderCond_iff_ext q).mp hOrder k hk i α hα
          simp [hk0]
        have hωSub : (⟨(α - M.cExt i) * h, hωMem⟩ : Set.Icc (-r) 0) = ω := Subtype.ext hωEq
        rw [hVanish, add_zero, hωSub, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hT
        have hPow : C * h ^ (q + 1) = h * (C * h ^ q) := by ring
        rw [hPow] at hT
        exact le_of_mul_le_mul_left hT hh
      · push Not at hωGe
        rw [localDefect_apply, localDefectFun_apply_castSucc_of_lt M f _ h _ _ ω i hωGe, norm_zero]
        exact mul_nonneg hC0 (pow_nonneg hh.le q)
  have hSupNonneg : 0 ≤ Finset.sup' (Finset.Icc 1 (N h)) (Finset.nonempty_Icc.mpr (hN h))
      (fun n ↦ ‖dErr h n‖) :=
    le_trans (norm_nonneg (dErr h 1))
      (Finset.le_sup' (fun n ↦ ‖dErr h n‖) (Finset.left_mem_Icc.mpr (hN h)))
  rw [Real.norm_eq_abs, abs_of_nonneg hSupNonneg,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.le q)]
  exact hSupLe

/-- **Theorem 3.8 (necessity)**: Testing uniform stage consistency on scalar monomial RFDEs
$y(t) = t^m$ ($1 \le m \le q$) forces $\Gamma_{ik}(\alpha) = 0$ on $[0, c_i]$ and
$\Gamma_k(\alpha) = 0$ on $[0, 1]$ for all $1 \le k \le q$. -/
theorem hasUniformStageOrderCond_of_uniformStageConsistency (M : TSRKMethod s)
    (hM : M.IsBasicValid) {r : ℝ} (hr : 0 < r) {q : ℕ}
    (hTest : ∀ m ∈ Finset.Icc 1 q,
      let y : ℝ → ℝ := fun t ↦ t ^ m
      let f : ℝ → HistorySpace r ℝ → ℝ := fun t _ ↦ (m : ℝ) * t ^ (m - 1)
      let N : ℝ → ℕ := fun _ ↦ 1
      let dErr : ℝ → ℕ → StageHistorySpace s r ℝ := fun h _ ↦
        if hh : 0 ≤ h then
          localDefect M hM f y 0 h hh 0
            (Continuous.continuousOn (by fun_prop))
            (Continuous.continuousOn (by fun_prop))
        else 0
      HasUniformStageConsistency dErr N (fun _ ↦ le_rfl) q) :
    M.HasUniformStageOrderCond q := by
  rw [M.hasUniformStageOrderCond_iff_ext]
  intro m hm
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmq : m ≤ q := (Finset.mem_Icc.mp hm).2
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i α hα
    let y : ℝ → ℝ := fun t ↦ t ^ m
    let f : ℝ → HistorySpace r ℝ → ℝ := fun t _ ↦ (m : ℝ) * t ^ (m - 1)
    let φ0 : HistorySpace r ℝ := ⟨fun θ ↦ (-r + θ.1) ^ m, by fun_prop⟩
    have hySmooth : ContDiff ℝ ⊤ (fun t : ℝ ↦ t ^ m) := contDiff_id.pow m
    have hSol : IsRFDESolution f (-r) (M.maxAbsNode + 1) φ0 y := by
      refine ⟨Continuous.continuousOn (by fun_prop), fun θ ↦ rfl, fun t _ ↦ ?_⟩
      convert ((hasDerivAt_id' t).pow m).hasDerivWithinAt using 1
      simp only [f, mul_one]
    have hyCont : ContDiffOn ℝ (m + 1) y (Set.Icc (-r) (M.maxAbsNode + 1)) :=
      (hySmooth.of_le le_top).contDiffOn
    have hZero : ∀ z ∈ Set.Icc (-r) (M.maxAbsNode + 1),
        iteratedDerivWithin (m + 1) y (Set.Icc (-r) (M.maxAbsNode + 1)) z = 0 := by
      intro z hz
      have hU := uniqueDiffOn_Icc (by linarith [M.one_le_maxAbsNode] : (-r : ℝ) < M.maxAbsNode + 1)
      dsimp only [y]
      rw [iteratedDerivWithin_eq_iteratedDeriv hU (hySmooth.of_le le_top).contDiffAt hz,
        iteratedDeriv_eq_iterate]
      have hPoly : (deriv^[m + 1]) (fun t : ℝ ↦ t ^ m) = 0 := by
        ext x
        have hp : (deriv^[m + 1]) (fun t : ℝ ↦ t ^ m) x =
            (m.descFactorial (m + 1) : ℝ) * x ^ (m - (m + 1)) := by
          rw [← iteratedDeriv_eq_iterate, iteratedDeriv_pow]
        simp at hp
        simpa using hp
      simp [hPoly]
    have hCons := hTest m hm
    rw [hasUniformStageConsistency_def, Asymptotics.isBigO_iff] at hCons
    obtain ⟨C, hC⟩ := hCons
    by_contra hNe
    set gVal : ℝ := |(M.gammaStagePoly i m).eval α| * (((m).factorial) : ℝ)
    have hgPos : 0 < gVal := by
      dsimp only [gVal]
      exact mul_pos (abs_pos.mpr hNe) (Nat.cast_pos.mpr (Nat.factorial_pos m))
    have hSmall : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
        0 < h ∧ h ≤ r ∧ M.maxAbsNode * h ≤ r ∧ (1 + M.maxAbsNode) * h ≤ M.maxAbsNode + 1 ∧
          C * h ^ (q - (m - 1)) < gVal := by
      have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
      refine hSelf.and ?_
      refine ((continuous_id.continuousAt.eventually
        (Iic_mem_nhds hr)).filter_mono nhdsWithin_le_nhds).and ?_
      have hEvMax : ∀ᶠ h : ℝ in nhds 0, (1 + M.maxAbsNode) * h ≤ M.maxAbsNode + 1 :=
        (continuous_const.mul continuous_id).continuousAt.eventually
          (Iic_mem_nhds
            (by linarith [M.one_le_maxAbsNode] : (1 + M.maxAbsNode) * 0 < M.maxAbsNode + 1))
      refine ((continuous_const.mul continuous_id).continuousAt.eventually
        (Iic_mem_nhds (by linarith : M.maxAbsNode * 0 < r))).filter_mono
        nhdsWithin_le_nhds |>.and ?_
      refine (hEvMax.filter_mono nhdsWithin_le_nhds).and ?_
      have hpos : 0 < q - (m - 1) := by omega
      have hTend : Tendsto (fun h : ℝ ↦ C * h ^ (q - (m - 1))) (nhds 0) (nhds 0) := by
        simpa [zero_pow hpos.ne'] using
          (tendsto_const_nhds (x := C)).mul
            ((tendsto_id : Tendsto (fun h : ℝ ↦ h) (nhds (0 : ℝ)) (nhds 0)).pow (q - (m - 1)))
      exact (hTend.eventually (Iio_mem_nhds hgPos)).filter_mono nhdsWithin_le_nhds
    obtain ⟨h, ⟨hh0, hhR, hMaxR, hHiB, hCmp⟩, hBnd⟩ := (hSmall.and hC).exists
    have hStepBound : ∀ j : Fin (s + 1), M.cExt j * h ≤ r := by
      intro j
      have hcj : M.cExt j ≤ M.maxAbsNode := (abs_le.mp (M.abs_cExt_le_maxAbsNode j)).2
      nlinarith
    have hωEq : (α - M.cExt i) * h ∈ Set.Icc (-r) 0 := by
      have hci : M.cExt i ≤ M.maxAbsNode := (abs_le.mp (M.abs_cExt_le_maxAbsNode i)).2
      exact ⟨by nlinarith [hα.1], by nlinarith [hα.2]⟩
    have hQuad := localDefect_apply_eq_quadDefect M hM (a := -r) (b := M.maxAbsNode + 1)
      (t0 := 0) hSol
      (by linarith [M.one_le_maxAbsNode] : (-r : ℝ) < M.maxAbsNode + 1) hh0 hStepBound 0
      (by simp [hhR]) (by simpa using hHiB)
      (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) i hα hωEq
    simp only [Nat.cast_zero, zero_mul, add_zero] at hQuad
    have hαMax : α ≤ M.maxAbsNode := hα.2.trans (abs_le.mp (M.abs_cExt_le_maxAbsNode i)).2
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
      i ⟨by nlinarith [hα.1], by nlinarith⟩ hZero
    rw [hExact, Nat.succ_sub_one] at hQuad
    have hSumEq :
        -∑ k ∈ Finset.Icc 1 m,
          ((M.gammaStagePoly i k).eval α * h ^ k) •
            iteratedDerivWithin k y (Set.Icc (-r) (M.maxAbsNode + 1)) 0 =
        -((M.gammaStagePoly i m).eval α * h ^ m * (((m).factorial) : ℝ)) := by
      have hSplit : Finset.Icc 1 m = Finset.Icc 1 (m - 1) ∪ {m} := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      rw [hSplit, Finset.sum_union (by simp; omega), Finset.sum_singleton]
      have hLower : ∑ k ∈ Finset.Icc 1 (m - 1),
          ((M.gammaStagePoly i k).eval α * h ^ k) •
            iteratedDerivWithin k y (Set.Icc (-r) (M.maxAbsNode + 1)) 0 = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkm : k < m := by rw [Finset.mem_Icc] at hk; omega
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkq : k ≤ q := le_trans hkm.le hmq
        rw [ih k hkm (Finset.mem_Icc.mpr ⟨hk1, hkq⟩) hk1 hkq i α hα]
        simp
      rw [hLower, zero_add]
      have hU := uniqueDiffOn_Icc (by linarith [M.one_le_maxAbsNode] : (-r : ℝ) < M.maxAbsNode + 1)
      have hDerivM :
          iteratedDerivWithin m y (Set.Icc (-r) (M.maxAbsNode + 1)) 0 = (((m).factorial) : ℝ) := by
        dsimp only [y]
        rw [iteratedDerivWithin_eq_iteratedDeriv hU (hySmooth.of_le le_top).contDiffAt
          ⟨by linarith, by linarith [M.one_le_maxAbsNode]⟩, iteratedDeriv_pow]
        simp [Nat.descFactorial_self]
      simp [hDerivM, smul_eq_mul]
    rw [hSumEq] at hQuad
    have hNormEq : ‖localDefect M hM f y 0 h hh0.le 0
        (Continuous.continuousOn (by fun_prop))
        (Continuous.continuousOn (by fun_prop)) ⟨(α - M.cExt i) * h, hωEq⟩ i.castSucc‖ =
        gVal * h ^ (m - 1) := by
      have hStep : h * ‖localDefect M hM f y 0 h hh0.le 0
          (Continuous.continuousOn (by fun_prop))
          (Continuous.continuousOn (by fun_prop)) ⟨(α - M.cExt i) * h, hωEq⟩ i.castSucc‖ =
          h * (gVal * h ^ (m - 1)) := by
        have hN1 := congrArg norm hQuad
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0, Real.norm_eq_abs, norm_neg,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos hh0, Nat.abs_cast] at hN1
        refine hN1.trans ?_
        have hmPow : h ^ m = h * h ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
        dsimp only [gVal]; rw [hmPow]; ring
      exact mul_left_cancel₀ hh0.ne' hStep
    have hBound1 := hBnd
    simp only [Finset.Icc_self, Finset.sup'_singleton, hh0.le, ↓reduceDIte, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), abs_of_pos (pow_pos hh0 q)] at hBound1
    have hLeSup := norm_apply_le_stageHistorySpace
      (localDefect M hM f y 0 h hh0.le 0
        (Continuous.continuousOn (by fun_prop))
        (Continuous.continuousOn (by fun_prop))) ⟨(α - M.cExt i) * h, hωEq⟩ i.castSucc
    rw [hNormEq] at hLeSup
    have hQPow : h ^ q = h ^ (q - (m - 1)) * h ^ (m - 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hQPow] at hBound1
    have hFinal : gVal * h ^ (m - 1) ≤ (C * h ^ (q - (m - 1))) * h ^ (m - 1) := by
      nlinarith [hLeSup, hBound1]
    have hCancel := le_of_mul_le_mul_right hFinal (pow_pos hh0 (m - 1))
    linarith

/-- **Theorem 3.8**: A valid TSRK method has uniform stage order $\widetilde{q}$ iff
$\Gamma_{ik}(\alpha) = 0$ on $[0, c_i]$ and $\Gamma_k(\alpha) = 0$ on $[0, 1]$ for all
$i = 1, \dots, s$ and $k = 1, \dots, \widetilde{q}$. -/
theorem uniformStageOrder_iff (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ} (hr : 0 < r)
    (qTilde : ℕ) :
    M.HasUniformStageOrderCond qTilde ↔
      (∀ m ∈ Finset.Icc 1 qTilde,
        let y : ℝ → ℝ := fun t ↦ t ^ m
        let f : ℝ → HistorySpace r ℝ → ℝ := fun t _ ↦ (m : ℝ) * t ^ (m - 1)
        let N : ℝ → ℕ := fun _ ↦ 1
        let dErr : ℝ → ℕ → StageHistorySpace s r ℝ := fun h _ ↦
          if hh : 0 ≤ h then
            localDefect M hM f y 0 h hh 0
              (Continuous.continuousOn (by fun_prop))
              (Continuous.continuousOn (by fun_prop))
          else 0
        HasUniformStageConsistency dErr N (fun _ ↦ le_rfl) qTilde) := by
  constructor
  · intro hOrder m hm
    dsimp only
    let y : ℝ → ℝ := fun t ↦ t ^ m
    let f : ℝ → HistorySpace r ℝ → ℝ := fun t _ ↦ (m : ℝ) * t ^ (m - 1)
    let φ0 : HistorySpace r ℝ := ⟨fun θ ↦ (-2 * r + θ.1) ^ m, by fun_prop⟩
    have hySmooth : ContDiff ℝ ⊤ (fun t : ℝ ↦ t ^ m) := contDiff_id.pow m
    have hSol : IsRFDESolution f (-2 * r) (M.maxAbsNode + 1) φ0 y := by
      refine ⟨Continuous.continuousOn (by fun_prop), fun θ ↦ rfl, fun t _ ↦ ?_⟩
      convert ((hasDerivAt_id' t).pow m).hasDerivWithinAt using 1
      simp only [f, mul_one]
    have hy : ContDiffOn ℝ (qTilde + 1) y (Set.Icc (-2 * r) (M.maxAbsNode + 1)) :=
      (hySmooth.of_le le_top).contDiffOn
    have hK : ∀ z ∈ Set.Icc (-2 * r) (M.maxAbsNode + 1),
        ‖iteratedDerivWithin (qTilde + 1) y (Set.Icc (-2 * r) (M.maxAbsNode + 1)) z‖ ≤ 1 := by
      intro z hz
      have hU :=
        uniqueDiffOn_Icc (by linarith [M.one_le_maxAbsNode] : (-2 * r : ℝ) < M.maxAbsNode + 1)
      dsimp only [y]
      rw [iteratedDerivWithin_eq_iteratedDeriv hU (hySmooth.of_le le_top).contDiffAt hz,
        iteratedDeriv_eq_iterate]
      have hmq : m < qTilde + 1 := by have := (Finset.mem_Icc.mp hm).2; omega
      have hPoly : (deriv^[qTilde + 1]) (fun t : ℝ ↦ t ^ m) z = 0 := by
        rw [← iteratedDeriv_eq_iterate, iteratedDeriv_pow,
          Nat.descFactorial_eq_zero_iff_lt.mpr hmq]
        simp
      simp [hPoly]
    refine M.uniformStageConsistency_of_hasUniformStageOrderCond hM hOrder hr hSol
      (t0 := 0) (by linarith [M.one_le_maxAbsNode]) hy hK (fun _ ↦ 1) (fun _ ↦ le_rfl) ?_ _ ?_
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
      have hn1 : n = 1 := by
        have := Finset.mem_Icc.mp hn; omega
      subst hn1
      refine ⟨hh, Continuous.continuousOn (by fun_prop), Continuous.continuousOn (by fun_prop), ?_⟩
      dsimp only [y, f]
      simp [hh.le]
  · exact M.hasUniformStageOrderCond_of_uniformStageConsistency hM hr

end TSRKMethod

end UniformStageOrderAndTheorem311

end Papers.arxiv_1704_04619
