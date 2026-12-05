module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Hu, Laurent Lessard, "Dissipativity
   Theory for Nesterov's Accelerated Method", arXiv:1706.04381v1,
   https://arxiv.org/abs/1706.04381. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import Papers.arxiv_1706_04381.ClassicalDissipativity

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Dissipativity Theory for Sublinear $O(1/k)$ and $O(1/k^2)$ Convergence Rates

This module formalizes the dissipative sublinear rate analysis of first-order optimization
methods under standard Lean axioms:
1. Sublinear $O(1/k)$ ergodic, running-minimum, and monotone-iterate convergence rates for
   linear time-invariant (LTI) dissipative systems, specialized to constant-stepsize gradient
   descent on smooth convex functions via exact $2 \times 2$ LMI feasibility characterizations.
2. Linear time-varying (LTV) quadratic dissipativity theory, Nesterov's time-varying accelerated
   gradient method and $\zeta_k$ momentum recurrence, time-varying quadratic supply rates, general
   LTV telescoping rate bounds, the exact zero-matrix LMI certificate yielding Nesterov's
   $O(1/k^2)$ convergence rate, and the exponential-scaling collapse of the LTV LMI family to the
   time-invariant linear-rate LMI.

## Main declarations

* **Sublinear $O(1/k)$ LTI dissipativity and gradient descent**:
  `sublinear_sum_le`, `sublinear_min_le`, `sublinear_min_nonneg_and_le`,
  `sublinear_last_le_of_antitone`, `sublinear_rate_of_isDissipative`,
  `gdSublinearSupplyTilde`, `gdSublinearSupplyMatrix`, `gdSublinearSupply_le`,
  `gdSublinearLMIMatrix`, `discreteLMIBlock_gdSublinear_le_zero`,
  `gdSublinearLMIMatrix_nonpos_iff`, `gdSublinearLMIMatrix_feasible_iff`,
  `gdSublinearLMIMatrix_inv_L_eq_zero`, `isDissipative_gradientDescent_sublinear`,
  `gradientDescent_f_succ_le`, `gradientDescent_sublinear_min_le`,
  `gradientDescent_sublinear_rate`.
* **LTV dissipativity, time-varying Nesterov dynamics, and $\zeta_k$ weights**:
  `IsLTVTrajectory`, `ltvTrajectory`, `isLTVTrajectory_ltvTrajectory`, `ltvLMIBlock`,
  `dissipation_ineq_of_ltv_lmi`, `reducedLtvLMI3`, `ltvLMIBlock_kronecker_one_eq_submatrix`,
  `ltvLMIBlock_kronecker_one_le_zero_of_reduced`, `tvNagExtrapolation`,
  `IsTimeVaryingNesterovTrajectory`, `timeVaryingNesterovTrajectory`, `tvNagATilde`,
  `tvNagBTilde`, `isLTVTrajectory_timeVaryingNesterov`, `nesterovZeta`, `nesterovZeta_neg_one`,
  `nesterovZeta_succ`, `nesterovZeta_sq_sub`, `half_le_nesterovZeta_sub_one`, `nesterovBeta`.
* **Time-varying Nesterov supply rates, $O(1/k^2)$ certificate, and exponential LMI collapse**:
  `tvNagMTilde`, `tvNagNTilde`, `tvNag_supply_bound_M`, `tvNag_supply_bound_N`,
  `tvNag_supply_rate_le`, `ltv_nag_weighted_sub_le`, `ltv_nag_sub_le_div`,
  `tvNag_sublinear_rate_of_lmi`, `tvNagMu`, `tvNagPTilde`, `tvNag_reducedLtvLMI3_eq_zero`,
  `nesterov_sublinear_rate_inv_sq`, `ltvLMIBlock_collapse_exponential`,
  `ltvLMIBlock_collapse_nonpos_iff`, `degenerateQuad`, `sublinear_rates_planar_witness`.

## Source correspondence

From `diss_PaperwithSupplementary.tex`:

* Section 4.1 (Dissipativity for $O(1/k)$ rates):
  - Theorem 7 (`\label{thm6}`, `\label{eq:supplySub1}`, `\label{eq:sub1}`, `\label{eq:subR1}`):
    `sublinear_sum_le`, `sublinear_min_le`, `sublinear_min_nonneg_and_le`,
    `sublinear_last_le_of_antitone`, `sublinear_rate_of_isDissipative`.
  - Gradient descent $O(1/k)$ LMI analysis (`\label{eq:GD1}`):
    `gdSublinearSupplyTilde`, `gdSublinearSupplyMatrix`, `gdSublinearSupply_le`,
    `gdSublinearLMIMatrix`, `gdSublinearLMIMatrix_nonpos_iff`,
    `gdSublinearLMIMatrix_feasible_iff`, `gradientDescent_f_succ_le`,
    `gradientDescent_sublinear_min_le`, `gradientDescent_sublinear_rate`.
* Section 4.2 (Dissipativity for $O(1/k^2)$ rates) and Supplementary Material Section C:
  - LTV state-space and LMI (`\label{eq:sys2}`, `\label{eq:supplysub}`, `\label{eq:lmiLTV}`):
    `IsLTVTrajectory`, `ltvTrajectory`, `ltvLMIBlock`, `dissipation_ineq_of_ltv_lmi`,
    `reducedLtvLMI3`, `ltvLMIBlock_kronecker_one_le_zero_of_reduced`.
  - Time-varying Nesterov method and $\zeta_k$ sequence (`\label{eq:NAGsub}`,
    `\label{eq:fdNAGsub}`): `tvNagExtrapolation`, `IsTimeVaryingNesterovTrajectory`,
    `timeVaryingNesterovTrajectory`, `tvNagATilde`, `tvNagBTilde`,
    `isLTVTrajectory_timeVaryingNesterov`, `nesterovZeta`, `nesterovZeta_neg_one`,
    `nesterovZeta_succ`, `nesterovZeta_sq_sub`, `half_le_nesterovZeta_sub_one`, `nesterovBeta`.
  - Lemma 8 (`\label{lem:SupplyNAGsub}`, `\label{eq:NAGsubM}`, `\label{eq:NAGsubN}`,
    `\label{eq:NAGSupplysub}`): `tvNagMTilde`, `tvNagNTilde`, `tvNag_supply_bound_M`,
    `tvNag_supply_bound_N`, `tvNag_supply_rate_le`.
  - Theorem 9 (`\label{thm:DINAGsub}`, `\label{eq:lmiNAGsub}`, `\label{eq:subNAGfinal}`):
    `ltv_nag_weighted_sub_le`, `ltv_nag_sub_le_div`, `tvNag_sublinear_rate_of_lmi`.
  - Analytic $O(1/k^2)$ certificate: `tvNagMu`, `tvNagPTilde`, `tvNag_reducedLtvLMI3_eq_zero`,
    `nesterov_sublinear_rate_inv_sq`.
  - Remark 10 (`\label{rem:unify}`): `ltvLMIBlock_collapse_exponential`,
    `ltvLMIBlock_collapse_nonpos_iff`.
-/

@[expose] public section

open Set Matrix
open scoped InnerProductSpace MatrixOrder Kronecker

namespace Papers.arxiv_1706_04381

/-! ### Dissipativity for $O(1/k)$ Convergence Rates -/

section SublinearOInvK

/-- Telescoping ergodic suboptimality bound `∑_{k=0}^T (f(z_k) - fStar) ≤ V(ξ_0)` along any
trajectory satisfying the dissipation inequality `V(ξ_{k+1}) - V(ξ_k) ≤ S(ξ_k, w_k)` with
nonnegative storage `V` and supply bound `S(ξ_k, w_k) ≤ -(f(z_k) - fStar)`. -/
theorem sublinear_sum_le {state input α : Type*}
    {V : state → ℝ} {S : state → input → ℝ} {f : α → ℝ} {fStar : ℝ}
    {ξ : ℕ → state} {w : ℕ → input} {z : ℕ → α}
    (hV_nn : ∀ q : state, 0 ≤ V q)
    (hdiss : ∀ k : ℕ, V (ξ (k + 1)) - V (ξ k) ≤ S (ξ k) (w k))
    (hS : ∀ k : ℕ, S (ξ k) (w k) ≤ -(f (z k) - fStar)) (T : ℕ) :
    ∑ k ∈ Finset.range (T + 1), (f (z k) - fStar) ≤ V (ξ 0) := by
  have htel : ∀ n : ℕ, V (ξ n) + ∑ k ∈ Finset.range n, (f (z k) - fStar) ≤ V (ξ 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [hdiss n, hS n]
  linarith [htel (T + 1), hV_nn (ξ (T + 1))]

/-- Running-minimum $O(1/T)$ convergence bound
`min_{0 ≤ k ≤ T} (f(z_k) - fStar) ≤ V(ξ_0) / (T + 1)` derived from `sublinear_sum_le`. -/
theorem sublinear_min_le {state input α : Type*}
    {V : state → ℝ} {S : state → input → ℝ} {f : α → ℝ} {fStar : ℝ}
    {ξ : ℕ → state} {w : ℕ → input} {z : ℕ → α}
    (hV_nn : ∀ q : state, 0 ≤ V q)
    (hdiss : ∀ k : ℕ, V (ξ (k + 1)) - V (ξ k) ≤ S (ξ k) (w k))
    (hS : ∀ k : ℕ, S (ξ k) (w k) ≤ -(f (z k) - fStar)) (T : ℕ) :
    (Finset.range (T + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ f (z k) - fStar) ≤
      V (ξ 0) / ((T : ℝ) + 1) := by
  let m := (Finset.range (T + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ f (z k) - fStar)
  have hsum := sublinear_sum_le hV_nn hdiss hS T
  have hle_sum : ((T : ℝ) + 1) * m ≤ ∑ k ∈ Finset.range (T + 1), (f (z k) - fStar) := by
    have hcard : ((T : ℝ) + 1) * m = ∑ _k ∈ Finset.range (T + 1), m := by
      simp [Finset.sum_const, Nat.cast_add, Nat.cast_one]
    rw [hcard]
    exact Finset.sum_le_sum fun k hk ↦ Finset.inf'_le (fun j ↦ f (z j) - fStar) hk
  have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  exact (le_div_iff₀ hTpos).mpr (by linarith)

/-- Two-sided running-minimum suboptimality bound `0 ≤ min_{k ≤ T} (f(z_k) - fStar) ≤ V(ξ_0)/(T+1)`
when `fStar` is a global lower bound of `f`. -/
theorem sublinear_min_nonneg_and_le {state input α : Type*}
    {V : state → ℝ} {S : state → input → ℝ} {f : α → ℝ} {fStar : ℝ}
    {ξ : ℕ → state} {w : ℕ → input} {z : ℕ → α}
    (hfStar : ∀ x : α, fStar ≤ f x)
    (hV_nn : ∀ q : state, 0 ≤ V q)
    (hdiss : ∀ k : ℕ, V (ξ (k + 1)) - V (ξ k) ≤ S (ξ k) (w k))
    (hS : ∀ k : ℕ, S (ξ k) (w k) ≤ -(f (z k) - fStar)) (T : ℕ) :
    0 ≤ (Finset.range (T + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ f (z k) - fStar) ∧
      (Finset.range (T + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ f (z k) - fStar) ≤
        V (ξ 0) / ((T : ℝ) + 1) := by
  refine ⟨(Finset.le_inf'_iff _ _).mpr fun k _ ↦ sub_nonneg.mpr (hfStar (z k)),
    sublinear_min_le hV_nn hdiss hS T⟩

/-- Last-iterate $O(1/k)$ convergence bound `f(z_k) - fStar ≤ V(ξ_0) / (k + 1)` when the sequence
`k ↦ f(z_k)` is nonincreasing (`∀ k, f(z_{k+1}) ≤ f(z_k)`). -/
theorem sublinear_last_le_of_antitone {state input α : Type*}
    {V : state → ℝ} {S : state → input → ℝ} {f : α → ℝ} {fStar : ℝ}
    {ξ : ℕ → state} {w : ℕ → input} {z : ℕ → α}
    (hV_nn : ∀ q : state, 0 ≤ V q)
    (hdiss : ∀ k : ℕ, V (ξ (k + 1)) - V (ξ k) ≤ S (ξ k) (w k))
    (hS : ∀ k : ℕ, S (ξ k) (w k) ≤ -(f (z k) - fStar))
    (hmono : ∀ k : ℕ, f (z (k + 1)) ≤ f (z k)) (k : ℕ) :
    f (z k) - fStar ≤ V (ξ 0) / ((k : ℝ) + 1) := by
  have hant : Antitone (fun j ↦ f (z j)) := antitone_nat_of_succ_le hmono
  have hle_inf : f (z k) - fStar ≤
      (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ f (z j) - fStar) := by
    rw [Finset.le_inf'_iff]
    intro j hj
    exact sub_le_sub_right (hant (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) fStar
  exact hle_inf.trans (sublinear_min_le hV_nn hdiss hS k)

/-- Full LTI dissipative $O(1/k)$ rate theorem: if `(A, B)` is dissipative with respect to `S` and
`f` has global lower bound `fStar`, then every trajectory `(ξ, w)` satisfying
`S(ξ_k, w_k) ≤ -(f(z_k) - fStar)` enjoys cumulative, running-minimum, and monotone last-iterate
$O(1/k)$ suboptimality bounds with respect to a nonnegative storage function `V`. -/
theorem sublinear_rate_of_isDissipative {nξ nw : Type*} [Fintype nξ] [Fintype nw] {α : Type*}
    {A : Matrix nξ nξ ℝ} {B : Matrix nξ nw ℝ} {S : (nξ → ℝ) → (nw → ℝ) → ℝ}
    {f : α → ℝ} {fStar : ℝ}
    (hfStar : ∀ x : α, fStar ≤ f x) (hdiss : IsDissipative A B S) :
    ∃ V : (nξ → ℝ) → ℝ, (∀ q : nξ → ℝ, 0 ≤ V q) ∧
      ∀ (ξ : ℕ → nξ → ℝ) (w : ℕ → nw → ℝ) (z : ℕ → α),
        IsLTITrajectory A B ξ w →
        (∀ k : ℕ, S (ξ k) (w k) ≤ -(f (z k) - fStar)) →
        (∀ T : ℕ, ∑ k ∈ Finset.range (T + 1), (f (z k) - fStar) ≤ V (ξ 0)) ∧
        (∀ T : ℕ,
          0 ≤ (Finset.range (T + 1)).inf' Finset.nonempty_range_add_one
              (fun k ↦ f (z k) - fStar) ∧
            (Finset.range (T + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ f (z k) - fStar) ≤
              V (ξ 0) / ((T : ℝ) + 1)) ∧
        ((∀ k : ℕ, f (z (k + 1)) ≤ f (z k)) →
          ∀ k : ℕ, f (z k) - fStar ≤ V (ξ 0) / ((k : ℝ) + 1)) := by
  obtain ⟨V, hV_nn, hV_step⟩ := hdiss
  refine ⟨V, hV_nn, fun ξ w z htraj hS ↦ ?_⟩
  have hstep := hV_step ξ w htraj
  exact ⟨sublinear_sum_le hV_nn hstep hS,
    sublinear_min_nonneg_and_le hfStar hV_nn hstep hS,
    fun hmono ↦ sublinear_last_le_of_antitone hV_nn hstep hS hmono⟩

/-! #### Gradient Descent $O(1/k)$ Supply Rate and Exact LMI Characterization -/

/-- Reduced `2 × 2` cocoercive sublinear supply matrix `[0, -1/2; -1/2, 1/(2 L)]` for smooth convex
gradient descent. -/
noncomputable def gdSublinearSupplyTilde (L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -(1 / 2)], ![-(1 / 2), 1 / (2 * L)]]

theorem gdSublinearSupplyTilde_def (L : ℝ) :
    gdSublinearSupplyTilde L = Matrix.of ![![0, -(1 / 2)], ![-(1 / 2), 1 / (2 * L)]] := rfl

@[simp, grind =]
theorem gdSublinearSupplyTilde_zero_zero (L : ℝ) : gdSublinearSupplyTilde L 0 0 = 0 := rfl

@[simp, grind =]
theorem gdSublinearSupplyTilde_zero_one (L : ℝ) : gdSublinearSupplyTilde L 0 1 = -(1 / 2) := rfl

@[simp, grind =]
theorem gdSublinearSupplyTilde_one_zero (L : ℝ) : gdSublinearSupplyTilde L 1 0 = -(1 / 2) := rfl

@[simp, grind =]
theorem gdSublinearSupplyTilde_one_one (L : ℝ) :
    gdSublinearSupplyTilde L 1 1 = 1 / (2 * L) := rfl

/-- Symmetry of `gdSublinearSupplyTilde L`. -/
theorem isSymm_gdSublinearSupplyTilde (L : ℝ) : (gdSublinearSupplyTilde L).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Lifted `(Fin p ⊕ Fin p)` sublinear supply matrix obtained from
`gdSublinearSupplyTilde L ⊗ₖ 1`. -/
noncomputable def gdSublinearSupplyMatrix (p : ℕ) (L : ℝ) :
    Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ :=
  (gdSublinearSupplyTilde L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
    (finSumSelfEquivTwoProd p) (finSumSelfEquivTwoProd p)

theorem gdSublinearSupplyMatrix_def (p : ℕ) (L : ℝ) :
    gdSublinearSupplyMatrix p L =
      (gdSublinearSupplyTilde L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (finSumSelfEquivTwoProd p) (finSumSelfEquivTwoProd p) := rfl

/-- Symmetry of `gdSublinearSupplyMatrix p L`. -/
theorem isSymm_gdSublinearSupplyMatrix (p : ℕ) (L : ℝ) :
    (gdSublinearSupplyMatrix p L).IsSymm := by
  have hsym : (gdSublinearSupplyTilde L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
      (isSymm_gdSublinearSupplyTilde L).eq]
  exact hsym.submatrix _

private lemma sublinear_dotProduct_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix β β ℝ) (e : α ≃ β) (z : α → ℝ) :
    dotProduct z (M.submatrix e e *ᵥ z) = dotProduct (z ∘ e.symm) (M *ᵥ (z ∘ e.symm)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [e.symm_apply_apply, ← e.sum_comp]
  refine congr_arg (z i * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [e.symm_apply_apply]

/-- Explicit quadratic-form expansion of `quadraticSupplyRate (gdSublinearSupplyMatrix p L)`. -/
theorem quadraticSupplyRate_gdSublinearSupplyMatrix {p : ℕ} (L : ℝ)
    (ξ w : EuclideanSpace ℝ (Fin p)) :
    quadraticSupplyRate (gdSublinearSupplyMatrix p L) ξ.ofLp w.ofLp =
      -⟪ξ, w⟫_ℝ + 1 / (2 * L) * ‖w‖ ^ 2 := by
  rw [quadraticSupplyRate_def, gdSublinearSupplyMatrix_def, sublinear_dotProduct_submatrix_equiv,
    sumElim_ofLp_comp_finSumSelfEquivTwoProd_symm, dotProduct_stackTwo_kronecker_one]
  simp only [gdSublinearSupplyTilde_zero_zero, gdSublinearSupplyTilde_zero_one,
    gdSublinearSupplyTilde_one_zero, gdSublinearSupplyTilde_one_one]
  ring

/-- Bregman cocoercivity supply inequality `S(x - xStar, ∇f(x)) ≤ f(xStar) - f(x)` for any convex
`L`-smooth function (`0 < L`) at a stationary point `gradient f xStar = 0`. -/
theorem gdSublinearSupply_le {p : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hxStar : gradient f xStar = 0) (x : EuclideanSpace ℝ (Fin p)) :
    quadraticSupplyRate (gdSublinearSupplyMatrix p L) (x - xStar).ofLp (gradient f x).ofLp ≤
      f xStar - f x := by
  rw [quadraticSupplyRate_gdSublinearSupplyMatrix]
  have hbreg := bregman_cocoercive_lower_bound hL hf_conv hf_sm x xStar
  rw [hxStar, zero_sub, norm_neg, show xStar - x = -(x - xStar) by abel, inner_neg_right,
    real_inner_comm (x - xStar) (gradient f x)] at hbreg
  linarith

/-- Reduced `2 × 2` LMI matrix `[0, -α pScal + 1/2; -α pScal + 1/2, α² pScal - 1/(2 L)]` for
sublinear $O(1/k)$ gradient descent analysis (`ρ = 1`). -/
noncomputable def gdSublinearLMIMatrix (α pScal L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -α * pScal + 1 / 2], ![-α * pScal + 1 / 2, α ^ 2 * pScal - 1 / (2 * L)]]

theorem gdSublinearLMIMatrix_def (α pScal L : ℝ) :
    gdSublinearLMIMatrix α pScal L =
      Matrix.of ![![0, -α * pScal + 1 / 2],
                  ![-α * pScal + 1 / 2, α ^ 2 * pScal - 1 / (2 * L)]] := rfl

/-- Exact Kronecker block-reindexing identity between the `(Fin p ⊕ Fin p)` sublinear
gradient-descent LMI at `ρ = 1` and `gdSublinearLMIMatrix α pScal L ⊗ₖ 1`. -/
theorem discreteLMIBlock_gdSublinear_eq_submatrix (p : ℕ) (α pScal L : ℝ) :
    discreteLMIBlock (1 : Matrix (Fin p) (Fin p) ℝ) ((-α) • (1 : Matrix (Fin p) (Fin p) ℝ))
        (pScal • (1 : Matrix (Fin p) (Fin p) ℝ)) 1 - gdSublinearSupplyMatrix p L =
      (gdSublinearLMIMatrix α pScal L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (finSumSelfEquivTwoProd p) (finSumSelfEquivTwoProd p) := by
  rw [discreteLMIBlock_def]
  ext x y
  rcases x with r | r <;> rcases y with s | s <;>
    simp [gdSublinearSupplyMatrix, gdSublinearLMIMatrix, Matrix.one_apply, smul_eq_mul]
  all_goals split_ifs <;> ring

/-- Feasibility of the reduced `2 × 2` sublinear LMI `gdSublinearLMIMatrix α pScal L ≤ 0` implies
feasibility of the lifted `(Fin p ⊕ Fin p)` LMI at `ρ = 1`. -/
theorem discreteLMIBlock_gdSublinear_le_zero (p : ℕ) {α pScal L : ℝ}
    (hlmi : gdSublinearLMIMatrix α pScal L ≤ 0) :
    discreteLMIBlock (1 : Matrix (Fin p) (Fin p) ℝ) ((-α) • (1 : Matrix (Fin p) (Fin p) ℝ))
        (pScal • (1 : Matrix (Fin p) (Fin p) ℝ)) 1 - gdSublinearSupplyMatrix p L ≤ 0 := by
  rw [Matrix.le_iff, discreteLMIBlock_gdSublinear_eq_submatrix]
  have hpsd : (0 - gdSublinearLMIMatrix α pScal L).PosSemidef := Matrix.le_iff.mp hlmi
  have hneg : 0 -
      (gdSublinearLMIMatrix α pScal L ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (finSumSelfEquivTwoProd p) (finSumSelfEquivTwoProd p) =
      ((0 - gdSublinearLMIMatrix α pScal L) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (finSumSelfEquivTwoProd p) (finSumSelfEquivTwoProd p) := by
    ext x y; simp
  rw [hneg]
  exact (hpsd.kronecker Matrix.PosSemidef.one).submatrix _

/-- Exact algebraic characterization of negative semidefiniteness of `gdSublinearLMIMatrix`:
because the `(0, 0)` entry vanishes, `gdSublinearLMIMatrix α pScal L ≤ 0` holds if and only if
`-α * pScal + 1 / 2 = 0` and `α ^ 2 * pScal - 1 / (2 * L) ≤ 0`. -/
theorem gdSublinearLMIMatrix_nonpos_iff {α pScal L : ℝ} :
    gdSublinearLMIMatrix α pScal L ≤ 0 ↔
      -α * pScal + 1 / 2 = 0 ∧ α ^ 2 * pScal - 1 / (2 * L) ≤ 0 := by
  rw [Matrix.le_iff]
  set b : ℝ := -α * pScal + 1 / 2
  set c : ℝ := α ^ 2 * pScal - 1 / (2 * L)
  have hquad : ∀ z : Fin 2 → ℝ,
      dotProduct z ((0 - gdSublinearLMIMatrix α pScal L) *ᵥ z) =
        -(2 * b) * z 0 * z 1 - c * z 1 ^ 2 := by
    intro z
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.zero_apply,
      gdSublinearLMIMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, b, c]
    ring
  constructor
  · intro hpsd
    have hc : c ≤ 0 := by
      have h01 := hpsd.dotProduct_mulVec_nonneg ![0, 1]
      simp only [star_trivial] at h01
      rw [hquad ![0, 1]] at h01
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
      linarith
    refine ⟨?_, hc⟩
    by_contra hb
    let t : ℝ := (1 - c) / (2 * b)
    have ht := hpsd.dotProduct_mulVec_nonneg ![t, 1]
    simp only [star_trivial] at ht
    rw [hquad ![t, 1]] at ht
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at ht
    have hval : -(2 * b) * t * 1 - c * 1 ^ 2 = -1 := by
      dsimp only [t]
      have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
      field_simp
      ring
    linarith
  · rintro ⟨hb, hc⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext i j; fin_cases i <;> fin_cases j <;> simp [gdSublinearLMIMatrix]
    · simp only [star_trivial]
      rw [hquad z, hb]
      nlinarith [sq_nonneg (z 1)]

/-- Complete storage-and-stepsize feasibility characterization:
`0 ≤ pScal ∧ gdSublinearLMIMatrix α pScal L ≤ 0` holds if and only if `0 < α`, `α ≤ 1 / L`, and
`pScal = 1 / (2 * α)`. -/
theorem gdSublinearLMIMatrix_feasible_iff {α pScal L : ℝ} :
    (0 ≤ pScal ∧ gdSublinearLMIMatrix α pScal L ≤ 0) ↔
      0 < α ∧ α ≤ 1 / L ∧ pScal = 1 / (2 * α) := by
  rw [gdSublinearLMIMatrix_nonpos_iff]
  constructor
  · rintro ⟨hp, hb, hc⟩
    have hprod : α * pScal = 1 / 2 := by linarith
    have hp_pos : 0 < pScal := by
      rcases hp.eq_or_lt with rfl | hlt
      · norm_num at hprod
      · exact hlt
    have hα_pos : 0 < α := by nlinarith
    have hp_eq : pScal = 1 / (2 * α) := by
      have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα_pos.ne'
      rw [eq_div_iff h2α]
      linarith
    have hα_le : α ≤ 1 / L := by
      have h1 : α ^ 2 * pScal = α / 2 := by linear_combination α * hprod
      have h2 : 1 / (2 * L) = (1 / L) / 2 := by ring
      linarith
    exact ⟨hα_pos, hα_le, hp_eq⟩
  · rintro ⟨hα_pos, hα_le, rfl⟩
    have hα0 : α ≠ 0 := hα_pos.ne'
    refine ⟨by positivity, by field_simp; ring, ?_⟩
    have hid : α ^ 2 * (1 / (2 * α)) - 1 / (2 * L) = (α - 1 / L) / 2 := by field_simp
    linarith [hid]

/-- At the canonical stepsize `α = 1 / L` and storage scalar `pScal = L / 2` (`L ≠ 0`),
`gdSublinearLMIMatrix (1 / L) (L / 2) L` vanishes identically. -/
theorem gdSublinearLMIMatrix_inv_L_eq_zero {L : ℝ} (hL : L ≠ 0) :
    gdSublinearLMIMatrix (1 / L) (L / 2) L = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gdSublinearLMIMatrix] <;> field_simp <;> ring

/-- Dissipativity (`ρ = 1`) of gradient-descent error dynamics with respect to
`gdSublinearSupplyMatrix p L` for any feasible stepsize `0 < α ≤ 1 / L`. -/
theorem isDissipative_gradientDescent_sublinear (p : ℕ) {α L : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / L) :
    IsDissipative (1 : Matrix (Fin p) (Fin p) ℝ) ((-α) • (1 : Matrix (Fin p) (Fin p) ℝ))
      (quadraticSupplyRate (gdSublinearSupplyMatrix p L)) := by
  rw [← isExpDissipative_one_iff]
  have hfeas := gdSublinearLMIMatrix_feasible_iff.mpr ⟨hα_pos, hα_le, rfl⟩
  exact isExpDissipative_of_discrete_lmi (Matrix.PosSemidef.one.smul hfeas.1).nonneg
    (discreteLMIBlock_gdSublinear_le_zero p hfeas.2)

/-- Monotone objective descent `f(x_{k+1}) ≤ f(x_k)` along any gradient-descent trajectory on an
`L`-smooth function whenever `0 ≤ α` and `L * α ≤ 2`. -/
theorem gradientDescent_f_succ_le {p : ℕ} {α L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin p)}
    (hα0 : 0 ≤ α) (hα2 : L * α ≤ 2)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hgd : IsGradientDescentTrajectory α (gradient f) x) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) := by
  have hstep := smoothness_grad_step_lower_bound hf_sm α (x k)
  rw [← hgd k] at hstep
  have hnn : 0 ≤ α / 2 * (2 - L * α) * ‖gradient f (x k)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  linarith

/-- Running-minimum $O(1/T)$ convergence bound
`min_{k ≤ T} (f(x_k) - f(xStar)) ≤ L * ‖x_0 - xStar‖^2 / (2 * (T + 1))` for gradient descent with
stepsize `α = 1 / L` on a convex `L`-smooth function (`0 < L`). -/
theorem gradientDescent_sublinear_min_le {p : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {x : ℕ → EuclideanSpace ℝ (Fin p)}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hxStar : gradient f xStar = 0)
    (hgd : IsGradientDescentTrajectory (1 / L) (gradient f) x) (T : ℕ) :
    0 ≤ (Finset.range (T + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ f (x k) - f xStar) ∧
      (Finset.range (T + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ f (x k) - f xStar) ≤
        L * ‖x 0 - xStar‖ ^ 2 / (2 * ((T : ℝ) + 1)) := by
  have hmin : IsMinOn f Set.univ xStar :=
    (gradient_eq_zero_iff_isMinOn hf_conv (differentiable_of_hasLipschitzGrad hf_sm) xStar).mp
      hxStar
  have hfStar : ∀ z : EuclideanSpace ℝ (Fin p), f xStar ≤ f z := fun z ↦ hmin (mem_univ z)
  have hlmi0 : gdSublinearLMIMatrix (1 / L) (L / 2) L ≤ 0 := by
    rw [gdSublinearLMIMatrix_inv_L_eq_zero hL.ne']
  have htraj := isLTITrajectory_gradientDescent hgd xStar
  have hdiss := dissipation_ineq_of_discrete_lmi
    (Matrix.PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ L / 2)).nonneg
    (discreteLMIBlock_gdSublinear_le_zero p hlmi0) htraj
  have hstep : ∀ k : ℕ,
      quadraticStorage ((L / 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) (x (k + 1) - xStar).ofLp -
        quadraticStorage ((L / 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) (x k - xStar).ofLp ≤
        quadraticSupplyRate (gdSublinearSupplyMatrix p L) (x k - xStar).ofLp
          (gradient f (x k)).ofLp := by
    intro k; simpa [one_pow, one_mul] using hdiss.2 k
  have hS : ∀ k : ℕ,
      quadraticSupplyRate (gdSublinearSupplyMatrix p L) (x k - xStar).ofLp
        (gradient f (x k)).ofLp ≤ -(f (x k) - f xStar) := by
    intro k; linarith [gdSublinearSupply_le hL hf_conv hf_sm hxStar (x k)]
  have hres := sublinear_min_nonneg_and_le hfStar hdiss.1 hstep hS T
  have hdiv : L / 2 * ‖x 0 - xStar‖ ^ 2 / ((T : ℝ) + 1) =
      L * ‖x 0 - xStar‖ ^ 2 / (2 * ((T : ℝ) + 1)) := by
    have hTne : ((T : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [quadraticStorage_smul_one, hdiv] at hres
  exact hres

/-- Last-iterate $O(1/k)$ convergence bound
`0 ≤ f(x_k) - f(xStar) ≤ L * ‖x_0 - xStar‖^2 / (2 * (k + 1))` for gradient descent with stepsize
`α = 1 / L` on a convex `L`-smooth function (`0 < L`), combining dissipative telescoping with
monotone iterate descent. -/
theorem gradientDescent_sublinear_rate {p : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {x : ℕ → EuclideanSpace ℝ (Fin p)}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hxStar : gradient f xStar = 0)
    (hgd : IsGradientDescentTrajectory (1 / L) (gradient f) x) (k : ℕ) :
    0 ≤ f (x k) - f xStar ∧
      f (x k) - f xStar ≤ L * ‖x 0 - xStar‖ ^ 2 / (2 * ((k : ℝ) + 1)) := by
  have hmin : IsMinOn f Set.univ xStar :=
    (gradient_eq_zero_iff_isMinOn hf_conv (differentiable_of_hasLipschitzGrad hf_sm) xStar).mp
      hxStar
  have hant : Antitone (fun j ↦ f (x j)) := antitone_nat_of_succ_le <|
    gradientDescent_f_succ_le (by positivity)
      (by rw [mul_one_div_cancel hL.ne']; norm_num) hf_sm hgd
  have hle_inf : f (x k) - f xStar ≤
      (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ f (x j) - f xStar) := by
    rw [Finset.le_inf'_iff]
    exact fun j hj ↦ sub_le_sub_right (hant (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) _
  exact ⟨sub_nonneg.mpr (hmin (mem_univ (x k))),
    hle_inf.trans (gradientDescent_sublinear_min_le hL hf_conv hf_sm hxStar hgd k).2⟩

end SublinearOInvK

/-! ### LTV Dissipativity and $O(1/k^2)$ Nesterov Acceleration -/

section SublinearOInvKSq

/-- Predicate asserting that `ξ : ℕ → nξ → ℝ` and `w : ℕ → nw → ℝ` satisfy the linear time-varying
(LTV) state-space recursion `ξ (k + 1) = A k *ᵥ ξ k + B k *ᵥ w k` for every `k : ℕ`. -/
def IsLTVTrajectory {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : ℕ → Matrix nξ nξ ℝ) (B : ℕ → Matrix nξ nw ℝ)
    (ξ : ℕ → nξ → ℝ) (w : ℕ → nw → ℝ) : Prop :=
  ∀ k : ℕ, ξ (k + 1) = A k *ᵥ ξ k + B k *ᵥ w k

theorem isLTVTrajectory_def {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : ℕ → Matrix nξ nξ ℝ) (B : ℕ → Matrix nξ nw ℝ)
    (ξ : ℕ → nξ → ℝ) (w : ℕ → nw → ℝ) :
    IsLTVTrajectory A B ξ w = (∀ k : ℕ, ξ (k + 1) = A k *ᵥ ξ k + B k *ᵥ w k) := rfl

@[simp, grind =]
theorem isLTVTrajectory_iff {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    {A : ℕ → Matrix nξ nξ ℝ} {B : ℕ → Matrix nξ nw ℝ}
    {ξ : ℕ → nξ → ℝ} {w : ℕ → nw → ℝ} :
    IsLTVTrajectory A B ξ w ↔ ∀ k : ℕ, ξ (k + 1) = A k *ᵥ ξ k + B k *ᵥ w k := Iff.rfl

/-- Canonical LTV state trajectory generated from initial state `ξ₀` and input sequence `w`. -/
def ltvTrajectory {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : ℕ → Matrix nξ nξ ℝ) (B : ℕ → Matrix nξ nw ℝ)
    (ξ₀ : nξ → ℝ) (w : ℕ → nw → ℝ) : ℕ → nξ → ℝ
  | 0 => ξ₀
  | k + 1 => A k *ᵥ ltvTrajectory A B ξ₀ w k + B k *ᵥ w k

@[simp, grind =]
theorem ltvTrajectory_zero {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : ℕ → Matrix nξ nξ ℝ) (B : ℕ → Matrix nξ nw ℝ) (ξ₀ : nξ → ℝ) (w : ℕ → nw → ℝ) :
    ltvTrajectory A B ξ₀ w 0 = ξ₀ := rfl

@[simp, grind =]
theorem ltvTrajectory_succ {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : ℕ → Matrix nξ nξ ℝ) (B : ℕ → Matrix nξ nw ℝ)
    (ξ₀ : nξ → ℝ) (w : ℕ → nw → ℝ) (k : ℕ) :
    ltvTrajectory A B ξ₀ w (k + 1) = A k *ᵥ ltvTrajectory A B ξ₀ w k + B k *ᵥ w k := rfl

/-- `ltvTrajectory A B ξ₀ w` satisfies `IsLTVTrajectory A B`. -/
theorem isLTVTrajectory_ltvTrajectory {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : ℕ → Matrix nξ nξ ℝ) (B : ℕ → Matrix nξ nw ℝ) (ξ₀ : nξ → ℝ) (w : ℕ → nw → ℝ) :
    IsLTVTrajectory A B (ltvTrajectory A B ξ₀ w) w := fun _ ↦ rfl

/-- Time-varying discrete dissipation block matrix
`[Aᵀ P_next A - P_curr, Aᵀ P_next B; Bᵀ P_next A, Bᵀ P_next B]`. -/
def ltvLMIBlock {nξ nw : Type*} [Fintype nξ]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ)
    (P_curr P_next : Matrix nξ nξ ℝ) : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ :=
  Matrix.fromBlocks (Aᵀ * P_next * A - P_curr) (Aᵀ * P_next * B)
    (Bᵀ * P_next * A) (Bᵀ * P_next * B)

theorem ltvLMIBlock_def {nξ nw : Type*} [Fintype nξ]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (P_curr P_next : Matrix nξ nξ ℝ) :
    ltvLMIBlock A B P_curr P_next =
      Matrix.fromBlocks (Aᵀ * P_next * A - P_curr) (Aᵀ * P_next * B)
        (Bᵀ * P_next * A) (Bᵀ * P_next * B) := rfl

/-- When `P_curr = P_next = P`, `ltvLMIBlock` coincides with `discreteLMIBlock` at `ρ = 1`. -/
theorem ltvLMIBlock_self_eq_discreteLMIBlock_one {nξ nw : Type*} [Fintype nξ]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (P : Matrix nξ nξ ℝ) :
    ltvLMIBlock A B P P = discreteLMIBlock A B P 1 := by
  simp [ltvLMIBlock_def, discreteLMIBlock_def]

private lemma ltv_dotProduct_mul_transpose_mulVec {nξ k₁ k₂ : Type*}
    [Fintype nξ] [Fintype k₁] [Fintype k₂]
    (P : Matrix nξ nξ ℝ) (M₁ : Matrix nξ k₁ ℝ) (M₂ : Matrix nξ k₂ ℝ)
    (x : k₁ → ℝ) (y : k₂ → ℝ) :
    dotProduct x ((M₁ᵀ * P * M₂) *ᵥ y) = dotProduct (M₁ *ᵥ x) (P *ᵥ (M₂ *ᵥ y)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma ltv_dotProduct_sumElim {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (u₁ u₂ : nξ → ℝ) (v₁ v₂ : nw → ℝ) :
    dotProduct (Sum.elim u₁ v₁) (Sum.elim u₂ v₂) = dotProduct u₁ u₂ + dotProduct v₁ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma dotProduct_ltvLMIBlock_mulVec {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (P_curr P_next : Matrix nξ nξ ℝ)
    (u : nξ → ℝ) (v : nw → ℝ) :
    dotProduct (Sum.elim u v) (ltvLMIBlock A B P_curr P_next *ᵥ Sum.elim u v) =
      quadraticStorage P_next (A *ᵥ u + B *ᵥ v) - quadraticStorage P_curr u := by
  rw [ltvLMIBlock_def, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, ltv_dotProduct_sumElim, dotProduct_add,
    sub_mulVec, dotProduct_sub, ltv_dotProduct_mul_transpose_mulVec, quadraticStorage_def,
    mulVec_add, add_dotProduct]
  ring

/-- Time-varying quadratic dissipation step inequality
`V_{k+1}(ξ_{k+1}) - V_k(ξ_k) ≤ S_k(ξ_k, w_k)` along any LTV trajectory satisfying
`ltvLMIBlock (A k) (B k) (P k) (P (k + 1)) - X k ≤ 0`. -/
theorem dissipation_ineq_of_ltv_lmi {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    {A : ℕ → Matrix nξ nξ ℝ} {B : ℕ → Matrix nξ nw ℝ}
    {P : ℕ → Matrix nξ nξ ℝ} {X : ℕ → Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ}
    {ξ : ℕ → nξ → ℝ} {w : ℕ → nw → ℝ}
    (hlmi : ∀ k : ℕ, ltvLMIBlock (A k) (B k) (P k) (P (k + 1)) - X k ≤ 0)
    (htraj : IsLTVTrajectory A B ξ w) (k : ℕ) :
    quadraticStorage (P (k + 1)) (ξ (k + 1)) - quadraticStorage (P k) (ξ k) ≤
      quadraticSupplyRate (X k) (ξ k) (w k) := by
  have hpsd : (X k - ltvLMIBlock (A k) (B k) (P k) (P (k + 1))).PosSemidef :=
    Matrix.le_iff.mp (sub_nonpos.mp (hlmi k))
  let z : nξ ⊕ nw → ℝ := Sum.elim (ξ k) (w k)
  have hnn : 0 ≤ dotProduct z ((X k - ltvLMIBlock (A k) (B k) (P k) (P (k + 1))) *ᵥ z) := by
    simpa using hpsd.dotProduct_mulVec_nonneg z
  rw [sub_mulVec, dotProduct_sub] at hnn
  have hident := dotProduct_ltvLMIBlock_mulVec (A k) (B k) (P k) (P (k + 1)) (ξ k) (w k)
  rw [← htraj k] at hident
  dsimp only [z] at hnn
  rw [hident, ← quadraticSupplyRate_def] at hnn
  linarith

/-- Reduced `3 × 3` LTV dissipation matrix obtained by reindexing `ltvLMIBlock` along
`finTwoOneEquiv` for `2 × 2` state and `2 × 1` input dimension templates. -/
def reducedLtvLMI3 (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
    (P_curr P_next : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (ltvLMIBlock A B P_curr P_next).submatrix finTwoOneEquiv.symm finTwoOneEquiv.symm

theorem reducedLtvLMI3_def (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
    (P_curr P_next : Matrix (Fin 2) (Fin 2) ℝ) :
    reducedLtvLMI3 A B P_curr P_next =
      (ltvLMIBlock A B P_curr P_next).submatrix finTwoOneEquiv.symm finTwoOneEquiv.symm := rfl

private lemma ltv_triple_mul_kronecker_one {k₁ k₂ m p : ℕ}
    (M₁ : Matrix (Fin m) (Fin k₁) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (M₂ : Matrix (Fin m) (Fin k₂) ℝ) :
    (M₁ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))ᵀ * (P ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *
        (M₂ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) =
      (M₁ᵀ * P * M₂) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

/-- Exact Kronecker block-reindexing identity identifying `ltvLMIBlock` of `⊗ₖ 1` lifts with the
`blockTwoOneProdEquiv p` submatrix of `reducedLtvLMI3 ⊗ₖ 1`. -/
theorem ltvLMIBlock_kronecker_one_eq_submatrix (p : ℕ)
    (A_tilde : Matrix (Fin 2) (Fin 2) ℝ) (B_tilde : Matrix (Fin 2) (Fin 1) ℝ)
    (P_curr P_next : Matrix (Fin 2) (Fin 2) ℝ) :
    ltvLMIBlock (A_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (B_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (P_curr ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (P_next ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) =
      (reducedLtvLMI3 A_tilde B_tilde P_curr P_next ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p) := by
  have h11 : (A_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))ᵀ *
        (P_next ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *
        (A_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) -
        (P_curr ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) =
      (A_tildeᵀ * P_next * A_tilde - P_curr) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [ltv_triple_mul_kronecker_one]
    ext ⟨i, r⟩ ⟨j, s⟩
    simp [sub_mul]
  rw [ltvLMIBlock_def, h11, ltv_triple_mul_kronecker_one, ltv_triple_mul_kronecker_one,
    ltv_triple_mul_kronecker_one]
  ext x y
  rcases x with ⟨i, r⟩ | ⟨i, r⟩ <;> rcases y with ⟨j, s⟩ | ⟨j, s⟩ <;>
    simp [reducedLtvLMI3, ltvLMIBlock]

/-- Lifting a `3 × 3` reduced LTV LMI `reducedLtvLMI3 A_tilde B_tilde P_curr P_next - X_tilde ≤ 0`
via Kronecker products with `1 : Matrix (Fin p) (Fin p) ℝ` preserves storage nonnegativity, LTV LMI
feasibility, and quadratic supply-rate evaluation on stacked vectors. -/
theorem ltvLMIBlock_kronecker_one_le_zero_of_reduced (p : ℕ)
    {A_tilde : Matrix (Fin 2) (Fin 2) ℝ} {B_tilde : Matrix (Fin 2) (Fin 1) ℝ}
    {P_curr P_next : Matrix (Fin 2) (Fin 2) ℝ} {X_tilde : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_curr : 0 ≤ P_curr)
    (hlmi : reducedLtvLMI3 A_tilde B_tilde P_curr P_next - X_tilde ≤ 0) :
    let A := A_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
    let B := B_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
    let Pc := P_curr ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
    let Pn := P_next ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
    let X := (X_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
      (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p)
    0 ≤ Pc ∧ ltvLMIBlock A B Pc Pn - X ≤ 0 ∧
      ∀ v₀ v₁ w₀ : EuclideanSpace ℝ (Fin p),
        quadraticSupplyRate X (stackTwo v₀ v₁) (stackOne w₀) =
          dotProduct (stackThree v₀ v₁ w₀)
            ((X_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackThree v₀ v₁ w₀) := by
  dsimp only
  refine ⟨(hP_curr.posSemidef.kronecker Matrix.PosSemidef.one).nonneg, ?_, ?_⟩
  · rw [Matrix.le_iff, ltvLMIBlock_kronecker_one_eq_submatrix]
    have hpsd : (0 - (reducedLtvLMI3 A_tilde B_tilde P_curr P_next - X_tilde)).PosSemidef :=
      Matrix.le_iff.mp hlmi
    have hsub : 0 -
        ((reducedLtvLMI3 A_tilde B_tilde P_curr P_next ⊗ₖ
          (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
          (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p) -
        (X_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
          (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p)) =
        ((0 - (reducedLtvLMI3 A_tilde B_tilde P_curr P_next - X_tilde)) ⊗ₖ
          (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
          (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p) := by
      ext x y; simp [sub_mul]
    rw [hsub]
    exact (hpsd.kronecker Matrix.PosSemidef.one).submatrix _
  · intro v₀ v₁ w₀
    rw [quadraticSupplyRate_def, sublinear_dotProduct_submatrix_equiv,
      sumElim_stackTwo_stackOne_comp_symm]

/-! #### Time-Varying Nesterov Accelerated Method and Nesterov $\zeta_k$ Weights -/

/-- Extrapolated Nesterov momentum point `y_k = (1 + β_k) • x_k - β_k • x_{k-1}` for a `ℤ`-indexed
iterate sequence `x : ℤ → EuclideanSpace ℝ (Fin p)`. -/
def tvNagExtrapolation {p : ℕ} (β : ℕ → ℝ) (x : ℤ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    EuclideanSpace ℝ (Fin p) :=
  (1 + β k) • x k - β k • x ((k : ℤ) - 1)

theorem tvNagExtrapolation_def {p : ℕ} (β : ℕ → ℝ) (x : ℤ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    tvNagExtrapolation β x k = (1 + β k) • x k - β k • x ((k : ℤ) - 1) := rfl

@[simp, grind =]
theorem tvNagExtrapolation_apply {p : ℕ} (β : ℕ → ℝ) (x : ℤ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    tvNagExtrapolation β x k = (1 + β k) • x k - β k • x ((k : ℤ) - 1) := rfl

/-- Predicate asserting that `x : ℤ → EuclideanSpace ℝ (Fin p)` evolves according to Nesterov's
time-varying accelerated gradient recursion `x_{k+1} = y_k - α_k • g(y_k)` with
`y_k = (1 + β_k) • x_k - β_k • x_{k-1}` for all `k : ℕ`. -/
def IsTimeVaryingNesterovTrajectory {p : ℕ} (α β : ℕ → ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : ℤ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ k : ℕ, x ((k : ℤ) + 1) = tvNagExtrapolation β x k - α k • g (tvNagExtrapolation β x k)

theorem isTimeVaryingNesterovTrajectory_def {p : ℕ} (α β : ℕ → ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : ℤ → EuclideanSpace ℝ (Fin p)) :
    IsTimeVaryingNesterovTrajectory α β g x =
      (∀ k : ℕ,
        x ((k : ℤ) + 1) = tvNagExtrapolation β x k - α k • g (tvNagExtrapolation β x k)) := rfl

@[simp, grind =]
theorem isTimeVaryingNesterovTrajectory_iff {p : ℕ} {α β : ℕ → ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x : ℤ → EuclideanSpace ℝ (Fin p)} :
    IsTimeVaryingNesterovTrajectory α β g x ↔
      ∀ k : ℕ,
        x ((k : ℤ) + 1) = tvNagExtrapolation β x k - α k • g (tvNagExtrapolation β x k) :=
  Iff.rfl

/-- Two-step state pair `(x_k, x_{k-1})` recursion for time-varying Nesterov acceleration. -/
def tvNagState {p : ℕ} (α β : ℕ → ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x₀ xNegOne : EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)
  | 0 => (x₀, xNegOne)
  | k + 1 =>
    let cur := tvNagState α β g x₀ xNegOne k
    let yk := (1 + β k) • cur.1 - β k • cur.2
    (yk - α k • g yk, cur.1)

/-- Canonical `ℤ`-indexed time-varying Nesterov trajectory generated from initial iterates `x₀`
(at `0`) and `xNegOne` (at `-1` and negative indices). -/
def timeVaryingNesterovTrajectory {p : ℕ} (α β : ℕ → ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x₀ xNegOne : EuclideanSpace ℝ (Fin p)) (k : ℤ) : EuclideanSpace ℝ (Fin p) :=
  if k < 0 then xNegOne else (tvNagState α β g x₀ xNegOne k.toNat).1

@[simp, grind =]
theorem timeVaryingNesterovTrajectory_zero {p : ℕ} (α β : ℕ → ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x₀ xNegOne : EuclideanSpace ℝ (Fin p)) :
    timeVaryingNesterovTrajectory α β g x₀ xNegOne 0 = x₀ := rfl

@[simp, grind =]
theorem timeVaryingNesterovTrajectory_neg_one {p : ℕ} (α β : ℕ → ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x₀ xNegOne : EuclideanSpace ℝ (Fin p)) :
    timeVaryingNesterovTrajectory α β g x₀ xNegOne (-1) = xNegOne := rfl

/-- `timeVaryingNesterovTrajectory α β g x₀ xNegOne` satisfies
`IsTimeVaryingNesterovTrajectory α β g`. -/
theorem isTimeVaryingNesterovTrajectory_timeVaryingNesterov {p : ℕ} (α β : ℕ → ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x₀ xNegOne : EuclideanSpace ℝ (Fin p)) :
    IsTimeVaryingNesterovTrajectory α β g (timeVaryingNesterovTrajectory α β g x₀ xNegOne) := by
  intro k
  have hcur : timeVaryingNesterovTrajectory α β g x₀ xNegOne k =
      (tvNagState α β g x₀ xNegOne k).1 := by
    simp [timeVaryingNesterovTrajectory]
  have hprev : timeVaryingNesterovTrajectory α β g x₀ xNegOne ((k : ℤ) - 1) =
      (tvNagState α β g x₀ xNegOne k).2 := by
    cases k with
    | zero => rfl
    | succ m =>
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega]
      simp [timeVaryingNesterovTrajectory, tvNagState]
  have hnext : timeVaryingNesterovTrajectory α β g x₀ xNegOne ((k : ℤ) + 1) =
      (tvNagState α β g x₀ xNegOne (k + 1)).1 := by
    unfold timeVaryingNesterovTrajectory
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    congr 1
  rw [hnext, tvNagExtrapolation_def, hcur, hprev]
  rfl

/-- Reduced `2 × 2` state-transition matrix `[1 + βk, -βk; 1, 0]` for time-varying Nesterov
dynamics. -/
def tvNagATilde (βk : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 + βk, -βk], ![1, 0]]

theorem tvNagATilde_def (βk : ℝ) : tvNagATilde βk = Matrix.of ![![1 + βk, -βk], ![1, 0]] := rfl

/-- Reduced `2 × 1` input matrix `[-αk; 0]` for time-varying Nesterov dynamics. -/
def tvNagBTilde (αk : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![-αk], ![0]]

theorem tvNagBTilde_def (αk : ℝ) : tvNagBTilde αk = Matrix.of ![![-αk], ![0]] := rfl

/-- LTV state-space realization of time-varying Nesterov acceleration with state
`ξ_k = [x_k - xStar; x_{k-1} - xStar]` and input `w_k = g(y_k)`. -/
theorem isLTVTrajectory_timeVaryingNesterov {p : ℕ} {α β : ℕ → ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (htraj : IsTimeVaryingNesterovTrajectory α β g x) (xStar : EuclideanSpace ℝ (Fin p)) :
    IsLTVTrajectory
      (fun k ↦ tvNagATilde (β k) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
      (fun k ↦ tvNagBTilde (α k) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
      (fun k ↦ stackTwo (x k - xStar) (x ((k : ℤ) - 1) - xStar))
      (fun k ↦ stackOne (g (tvNagExtrapolation β x k))) := by
  intro k; dsimp only
  have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
  rw [hk1, add_sub_cancel_right, stackTwo_def, stackTwo_def, stackOne_def,
    kronecker_one_mulVec_stackVec, kronecker_one_mulVec_stackVec, ← stackVec_add,
    stackVec_ext_iff]
  ext i r; fin_cases i
  · simp only [Pi.add_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, tvNagATilde, tvNagBTilde, Matrix.of_apply,
      htraj k, tvNagExtrapolation_def]
    simp [smul_eq_mul]; ring
  · simp only [Pi.add_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, tvNagATilde, tvNagBTilde, Matrix.of_apply]
    simp

/-- Paper-indexed Nesterov momentum sequence `ζ : ℤ → ℝ` satisfying `ζ_{-1} = 0` and
`ζ_k = TauCeti.nesterovWeight k` for `k : ℕ` (`ζ_0 = 1`, `ζ_{k+1} = (1 + √(1 + 4 ζ_k²)) / 2`). -/
noncomputable def nesterovZeta (k : ℤ) : ℝ :=
  if 0 ≤ k then TauCeti.nesterovWeight k.toNat else 0

theorem nesterovZeta_def (k : ℤ) :
    nesterovZeta k = if 0 ≤ k then TauCeti.nesterovWeight k.toNat else 0 := rfl

@[simp, grind =]
theorem nesterovZeta_neg_one : nesterovZeta (-1) = 0 := by simp [nesterovZeta]

@[simp, grind =]
theorem nesterovZeta_natCast (k : ℕ) : nesterovZeta k = TauCeti.nesterovWeight k := by
  simp [nesterovZeta]

@[simp, grind =]
theorem nesterovZeta_zero : nesterovZeta 0 = 1 := by simp [nesterovZeta]

/-- Nonnegativity `0 ≤ nesterovZeta k` for all `k : ℤ`. -/
theorem nesterovZeta_nonneg (k : ℤ) : 0 ≤ nesterovZeta k := by
  rw [nesterovZeta_def]
  split_ifs
  · exact (TauCeti.nesterovWeight_pos k.toNat).le
  · exact le_rfl

/-- Strict positivity `0 < nesterovZeta k` for all `k : ℕ`. -/
theorem nesterovZeta_natCast_pos (k : ℕ) : 0 < nesterovZeta k := by
  rw [nesterovZeta_natCast]; exact TauCeti.nesterovWeight_pos k

/-- Defining recurrence `nesterovZeta (k + 1) = (1 + √(1 + 4 * nesterovZeta k ^ 2)) / 2` for every
integer index `k ≥ -1`. -/
theorem nesterovZeta_succ (k : ℤ) (hk : -1 ≤ k) :
    nesterovZeta (k + 1) = (1 + Real.sqrt (1 + 4 * nesterovZeta k ^ 2)) / 2 := by
  by_cases hk0 : k = -1
  · subst hk0; simp
  · have hnn : 0 ≤ k := by omega
    lift k to ℕ using hnn
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
      nesterovZeta_natCast, nesterovZeta_natCast, TauCeti.nesterovWeight_succ]

/-- Exact quadratic identity `nesterovZeta k ^ 2 - nesterovZeta k = nesterovZeta (k - 1) ^ 2` for
every `k : ℕ`. -/
theorem nesterovZeta_sq_sub (k : ℕ) :
    nesterovZeta k ^ 2 - nesterovZeta k = nesterovZeta ((k : ℤ) - 1) ^ 2 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, nesterovZeta_natCast, nesterovZeta_natCast]
    exact TauCeti.nesterovWeight_sq_sub m

/-- Linear growth lower bound `(k : ℝ) / 2 ≤ nesterovZeta (k - 1)` for every `k : ℕ`. -/
theorem half_le_nesterovZeta_sub_one (k : ℕ) :
    (k : ℝ) / 2 ≤ nesterovZeta ((k : ℤ) - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, nesterovZeta_natCast, Nat.cast_add,
      Nat.cast_one]
    linarith [TauCeti.half_add_two_le_nesterovWeight m]

/-- Nesterov momentum extrapolation coefficient `β_k = (ζ_{k-1} - 1) / ζ_k`. -/
noncomputable def nesterovBeta (k : ℕ) : ℝ :=
  (nesterovZeta ((k : ℤ) - 1) - 1) / nesterovZeta k

theorem nesterovBeta_def (k : ℕ) :
    nesterovBeta k = (nesterovZeta ((k : ℤ) - 1) - 1) / nesterovZeta k := rfl

/-! #### Time-Varying Quadratic Supply Rate for Nesterov's Method -/

/-- Reduced `3 × 3` one-step descent supply matrix `M̃_k` (`[0, 0, -βk/2; 0, 0, βk/2; -βk/2, βk/2,
1/(2L)]`) for time-varying Nesterov acceleration. -/
noncomputable def tvNagMTilde (L βk : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, -(1 / 2) * βk],
              ![0, 0, (1 / 2) * βk],
              ![-(1 / 2) * βk, (1 / 2) * βk, 1 / (2 * L)]]

theorem tvNagMTilde_def (L βk : ℝ) :
    tvNagMTilde L βk =
      Matrix.of ![![0, 0, -(1 / 2) * βk], ![0, 0, (1 / 2) * βk],
                  ![-(1 / 2) * βk, (1 / 2) * βk, 1 / (2 * L)]] := rfl

/-- Reduced `3 × 3` suboptimality supply matrix `Ñ_k` (`[0, 0, -(1+βk)/2; 0, 0, βk/2; -(1+βk)/2,
βk/2, 1/(2L)]`) for time-varying Nesterov acceleration. -/
noncomputable def tvNagNTilde (L βk : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, -(1 / 2) * (1 + βk)],
              ![0, 0, (1 / 2) * βk],
              ![-(1 / 2) * (1 + βk), (1 / 2) * βk, 1 / (2 * L)]]

theorem tvNagNTilde_def (L βk : ℝ) :
    tvNagNTilde L βk =
      Matrix.of ![![0, 0, -(1 / 2) * (1 + βk)], ![0, 0, (1 / 2) * βk],
                  ![-(1 / 2) * (1 + βk), (1 / 2) * βk, 1 / (2 * L)]] := rfl

/-- First quadratic supply inequality `[x_k - xStar; x_{k-1} - xStar; ∇f(y_k)]ᵀ (M̃_k ⊗ₖ I_p) [...]
≤ f(x_k) - f(x_{k+1})` along any time-varying Nesterov trajectory with stepsize `α_k = 1 / L` on a
convex `L`-smooth function (`0 < L`). -/
theorem tvNag_supply_bound_M {p : ℕ} {L : ℝ} {β : ℕ → ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (htraj : IsTimeVaryingNesterovTrajectory (fun _ ↦ 1 / L) β (gradient f) x)
    (xStar : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    dotProduct
        (stackThree (x k - xStar) (x ((k : ℤ) - 1) - xStar)
          (gradient f (tvNagExtrapolation β x k)))
        ((tvNagMTilde L (β k) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ
          stackThree (x k - xStar) (x ((k : ℤ) - 1) - xStar)
            (gradient f (tvNagExtrapolation β x k))) ≤
      f (x k) - f (x ((k : ℤ) + 1)) := by
  let yk := tvNagExtrapolation β x k
  let gk := gradient f yk
  rw [dotProduct_stackThree_kronecker_one]
  simp only [tvNagMTilde, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hconv : f yk + ⟪gk, x k - yk⟫_ℝ ≤ f (x k) :=
    hf_conv.add_inner_le_of_hasFDerivAt (hf_sm.hasFDerivAt yk) (x k)
  have hdesc := smoothness_grad_step_lower_bound hf_sm (1 / L) yk
  rw [show yk - (1 / L) • gk = x ((k : ℤ) + 1) from (htraj k).symm] at hdesc
  have hstep_coeff : (1 / L) / 2 * (2 - L * (1 / L)) = 1 / (2 * L) := by
    have hLne : L ≠ 0 := hL.ne'
    field_simp
    ring
  rw [hstep_coeff] at hdesc
  have hxkyk : x k - yk =
      (-β k) • (x k - xStar) + β k • (x ((k : ℤ) - 1) - xStar) := by
    dsimp only [yk, tvNagExtrapolation]; ext r; simp [smul_eq_mul]; ring
  have hin : ⟪gk, x k - yk⟫_ℝ =
      -β k * ⟪x k - xStar, gk⟫_ℝ + β k * ⟪x ((k : ℤ) - 1) - xStar, gk⟫_ℝ := by
    rw [hxkyk, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm gk (x k - xStar), real_inner_comm gk (x ((k : ℤ) - 1) - xStar)]
  linarith

/-- Second quadratic supply inequality
`[x_k - xStar; x_{k-1} - xStar; ∇f(y_k)]ᵀ (Ñ_k ⊗ₖ I_p) [...] ≤ f(xStar) - f(x_{k+1})` along any
time-varying Nesterov trajectory with stepsize `α_k = 1 / L` on a convex `L`-smooth function
(`0 < L`). -/
theorem tvNag_supply_bound_N {p : ℕ} {L : ℝ} {β : ℕ → ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (htraj : IsTimeVaryingNesterovTrajectory (fun _ ↦ 1 / L) β (gradient f) x)
    (xStar : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    dotProduct
        (stackThree (x k - xStar) (x ((k : ℤ) - 1) - xStar)
          (gradient f (tvNagExtrapolation β x k)))
        ((tvNagNTilde L (β k) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ
          stackThree (x k - xStar) (x ((k : ℤ) - 1) - xStar)
            (gradient f (tvNagExtrapolation β x k))) ≤
      f xStar - f (x ((k : ℤ) + 1)) := by
  let yk := tvNagExtrapolation β x k
  let gk := gradient f yk
  rw [dotProduct_stackThree_kronecker_one]
  simp only [tvNagNTilde, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hconv : f yk + ⟪gk, xStar - yk⟫_ℝ ≤ f xStar :=
    hf_conv.add_inner_le_of_hasFDerivAt (hf_sm.hasFDerivAt yk) xStar
  have hdesc := smoothness_grad_step_lower_bound hf_sm (1 / L) yk
  rw [show yk - (1 / L) • gk = x ((k : ℤ) + 1) from (htraj k).symm] at hdesc
  have hstep_coeff : (1 / L) / 2 * (2 - L * (1 / L)) = 1 / (2 * L) := by
    have hLne : L ≠ 0 := hL.ne'
    field_simp
    ring
  rw [hstep_coeff] at hdesc
  have hxsyk : xStar - yk =
      (-(1 + β k)) • (x k - xStar) + β k • (x ((k : ℤ) - 1) - xStar) := by
    dsimp only [yk, tvNagExtrapolation]; ext r; simp [smul_eq_mul]; ring
  have hin : ⟪gk, xStar - yk⟫_ℝ =
      -(1 + β k) * ⟪x k - xStar, gk⟫_ℝ + β k * ⟪x ((k : ℤ) - 1) - xStar, gk⟫_ℝ := by
    rw [hxsyk, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm gk (x k - xStar), real_inner_comm gk (x ((k : ℤ) - 1) - xStar)]
  linarith

/-- Weighted time-varying quadratic supply inequality (`X_k = μ_k M_k + (μ_{k+1} - μ_k) N_k`):
for any nondecreasing nonnegative weight sequence `μ : ℕ → ℝ`,
`S_k(ξ_k, w_k) ≤ μ_k (f(x_k) - f(xStar)) - μ_{k+1} (f(x_{k+1}) - f(xStar))`. -/
theorem tvNag_supply_rate_le {p : ℕ} {L : ℝ} {β μ : ℕ → ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (htraj : IsTimeVaryingNesterovTrajectory (fun _ ↦ 1 / L) β (gradient f) x)
    (hμ_nn : ∀ k : ℕ, 0 ≤ μ k) (hμ_mono : Monotone μ)
    (xStar : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let X_tilde := μ k • tvNagMTilde L (β k) + (μ (k + 1) - μ k) • tvNagNTilde L (β k)
    let X := (X_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
      (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p)
    quadraticSupplyRate X (stackTwo (x k - xStar) (x ((k : ℤ) - 1) - xStar))
        (stackOne (gradient f (tvNagExtrapolation β x k))) ≤
      μ k * (f (x k) - f xStar) - μ (k + 1) * (f (x ((k : ℤ) + 1)) - f xStar) := by
  dsimp only
  rw [quadraticSupplyRate_def, sublinear_dotProduct_submatrix_equiv,
    sumElim_stackTwo_stackOne_comp_symm]
  let z := stackThree (x k - xStar) (x ((k : ℤ) - 1) - xStar)
    (gradient f (tvNagExtrapolation β x k))
  have hlin :
      ((μ k • tvNagMTilde L (β k) + (μ (k + 1) - μ k) • tvNagNTilde L (β k)) ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ)) =
      μ k • (tvNagMTilde L (β k) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
        (μ (k + 1) - μ k) • (tvNagNTilde L (β k) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) := by
    ext ⟨i, r⟩ ⟨j, s⟩; simp [add_mul, mul_assoc]
  change dotProduct z (((μ k • tvNagMTilde L (β k) + (μ (k + 1) - μ k) • tvNagNTilde L (β k)) ⊗ₖ
    (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ z) ≤ _
  rw [hlin, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  have hM := mul_le_mul_of_nonneg_left
    (tvNag_supply_bound_M hL hf_conv hf_sm htraj xStar k) (hμ_nn k)
  have hN := mul_le_mul_of_nonneg_left
    (tvNag_supply_bound_N hL hf_conv hf_sm htraj xStar k)
    (sub_nonneg.mpr (hμ_mono (Nat.le_succ k)))
  dsimp only [z] at *; linarith

/-! #### General LTV Telescoping Sublinear Rate Bounds -/

/-- Division-free LTV weighted suboptimality bound: if `0 ≤ P k` for all `k`, the LTV LMI holds
with `X k = μ k • M k + (μ (k + 1) - μ k) • N k`, and the supply rate satisfies
`S_k(ξ_k, w_k) ≤ μ_k (f(z_k) - fStar) - μ_{k+1} (f(z_{k+1}) - fStar)`, then both the step-wise
dissipation inequality and `μ_k (f(z_k) - fStar) ≤ μ_0 (f(z_0) - fStar) + V_0(ξ_0)` hold for all
`k : ℕ` (including when `μ 0 = 0`). -/
theorem ltv_nag_weighted_sub_le {nξ nw : Type*} [Fintype nξ] [Fintype nw] {α : Type*}
    {A : ℕ → Matrix nξ nξ ℝ} {B : ℕ → Matrix nξ nw ℝ}
    {P : ℕ → Matrix nξ nξ ℝ} {M N : ℕ → Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ}
    {μ : ℕ → ℝ} {f : α → ℝ} {fStar : ℝ}
    {ξ : ℕ → nξ → ℝ} {w : ℕ → nw → ℝ} {z : ℕ → α}
    (hP : ∀ k : ℕ, 0 ≤ P k)
    (hlmi : ∀ k : ℕ,
      ltvLMIBlock (A k) (B k) (P k) (P (k + 1)) -
        (μ k • M k + (μ (k + 1) - μ k) • N k) ≤ 0)
    (htraj : IsLTVTrajectory A B ξ w)
    (hS : ∀ k : ℕ,
      quadraticSupplyRate (μ k • M k + (μ (k + 1) - μ k) • N k) (ξ k) (w k) ≤
        μ k * (f (z k) - fStar) - μ (k + 1) * (f (z (k + 1)) - fStar)) :
    (∀ k : ℕ,
      quadraticStorage (P (k + 1)) (ξ (k + 1)) - quadraticStorage (P k) (ξ k) ≤
        quadraticSupplyRate (μ k • M k + (μ (k + 1) - μ k) • N k) (ξ k) (w k)) ∧
      ∀ k : ℕ,
        μ k * (f (z k) - fStar) ≤
          μ 0 * (f (z 0) - fStar) + quadraticStorage (P 0) (ξ 0) := by
  have hdiss := dissipation_ineq_of_ltv_lmi hlmi htraj
  refine ⟨hdiss, fun k ↦ ?_⟩
  have hlyap : ∀ j : ℕ,
      quadraticStorage (P j) (ξ j) + μ j * (f (z j) - fStar) ≤
        quadraticStorage (P 0) (ξ 0) + μ 0 * (f (z 0) - fStar) := by
    intro j; induction j with
    | zero => linarith
    | succ j ih => linarith [hdiss j, hS j]
  linarith [hlyap k, quadraticStorage_nonneg (hP k) (ξ k)]

/-- Divided LTV suboptimality bound
`f(z_k) - fStar ≤ (μ_0 (f(z_0) - fStar) + V_0(ξ_0)) / μ_k` whenever `0 < μ k`. -/
theorem ltv_nag_sub_le_div {nξ nw : Type*} [Fintype nξ] [Fintype nw] {α : Type*}
    {A : ℕ → Matrix nξ nξ ℝ} {B : ℕ → Matrix nξ nw ℝ}
    {P : ℕ → Matrix nξ nξ ℝ} {M N : ℕ → Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ}
    {μ : ℕ → ℝ} {f : α → ℝ} {fStar : ℝ}
    {ξ : ℕ → nξ → ℝ} {w : ℕ → nw → ℝ} {z : ℕ → α}
    (hP : ∀ j : ℕ, 0 ≤ P j)
    (hlmi : ∀ j : ℕ,
      ltvLMIBlock (A j) (B j) (P j) (P (j + 1)) -
        (μ j • M j + (μ (j + 1) - μ j) • N j) ≤ 0)
    (htraj : IsLTVTrajectory A B ξ w)
    (hS : ∀ j : ℕ,
      quadraticSupplyRate (μ j • M j + (μ (j + 1) - μ j) • N j) (ξ j) (w j) ≤
        μ j * (f (z j) - fStar) - μ (j + 1) * (f (z (j + 1)) - fStar))
    {k : ℕ} (hμk : 0 < μ k) :
    f (z k) - fStar ≤
      (μ 0 * (f (z 0) - fStar) + quadraticStorage (P 0) (ξ 0)) / μ k :=
  (le_div_iff₀ hμk).mpr (by linarith [(ltv_nag_weighted_sub_le hP hlmi htraj hS).2 k])

/-- Specialization of LTV dissipativity synthesis to time-varying Nesterov acceleration with
stepsize `α_k = 1 / L` certified by a reduced `2 × 2` storage sequence `P_tilde` and nondecreasing
nonnegative weights `μ`. -/
theorem tvNag_sublinear_rate_of_lmi {p : ℕ} {L : ℝ} {β μ : ℕ → ℝ}
    {P_tilde : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hxStar : gradient f xStar = 0)
    (htraj : IsTimeVaryingNesterovTrajectory (fun _ ↦ 1 / L) β (gradient f) x)
    (hP : ∀ k : ℕ, 0 ≤ P_tilde k) (hμ_nn : ∀ k : ℕ, 0 ≤ μ k) (hμ_mono : Monotone μ)
    (hlmi : ∀ k : ℕ,
      reducedLtvLMI3 (tvNagATilde (β k)) (tvNagBTilde (1 / L)) (P_tilde k) (P_tilde (k + 1)) -
        (μ k • tvNagMTilde L (β k) + (μ (k + 1) - μ k) • tvNagNTilde L (β k)) ≤ 0) (k : ℕ) :
    0 ≤ f (x k) - f xStar ∧
      μ k * (f (x k) - f xStar) ≤
        μ 0 * (f (x 0) - f xStar) +
          quadraticStorage (P_tilde 0 ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
            (stackTwo (x 0 - xStar) (x (-1) - xStar)) ∧
      (0 < μ k →
        f (x k) - f xStar ≤
          (μ 0 * (f (x 0) - f xStar) +
            quadraticStorage (P_tilde 0 ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
              (stackTwo (x 0 - xStar) (x (-1) - xStar))) / μ k) := by
  have hmin : IsMinOn f Set.univ xStar :=
    (gradient_eq_zero_iff_isMinOn hf_conv (differentiable_of_hasLipschitzGrad hf_sm) xStar).mp
      hxStar
  let M_lift := fun j ↦ (tvNagMTilde L (β j) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
    (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p)
  let N_lift := fun j ↦ (tvNagNTilde L (β j) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
    (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p)
  have hX_eq : ∀ j : ℕ,
      μ j • M_lift j + (μ (j + 1) - μ j) • N_lift j =
        (((μ j • tvNagMTilde L (β j) + (μ (j + 1) - μ j) • tvNagNTilde L (β j)) ⊗ₖ
          (1 : Matrix (Fin p) (Fin p) ℝ))).submatrix
          (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p) := by
    intro j; ext u v; simp [M_lift, N_lift, add_mul, mul_assoc]
  have hP_lift : ∀ j : ℕ, 0 ≤ P_tilde j ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) :=
    fun j ↦ (ltvLMIBlock_kronecker_one_le_zero_of_reduced p (hP j) (hlmi j)).1
  have hlmi_lift : ∀ j : ℕ,
      ltvLMIBlock (tvNagATilde (β j) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (tvNagBTilde (1 / L) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (P_tilde j ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (P_tilde (j + 1) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) -
        (μ j • M_lift j + (μ (j + 1) - μ j) • N_lift j) ≤ 0 := by
    intro j; rw [hX_eq j]
    exact (ltvLMIBlock_kronecker_one_le_zero_of_reduced p (hP j) (hlmi j)).2.1
  have hS : ∀ j : ℕ,
      quadraticSupplyRate (μ j • M_lift j + (μ (j + 1) - μ j) • N_lift j)
        (stackTwo (x j - xStar) (x ((j : ℤ) - 1) - xStar))
        (stackOne (gradient f (tvNagExtrapolation β x j))) ≤
        μ j * (f (x (j : ℤ)) - f xStar) -
          μ (j + 1) * (f (x ((j + 1 : ℕ) : ℤ)) - f xStar) := by
    intro j; rw [hX_eq j, show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; rfl]
    exact tvNag_supply_rate_le hL hf_conv hf_sm htraj hμ_nn hμ_mono xStar j
  have hw := (ltv_nag_weighted_sub_le hP_lift hlmi_lift
    (isLTVTrajectory_timeVaryingNesterov htraj xStar) (z := fun j : ℕ ↦ x (j : ℤ)) hS).2 k
  simp only [Nat.cast_zero, zero_sub] at hw
  exact ⟨sub_nonneg.mpr (hmin (mem_univ (x k))), hw,
    fun hμk ↦ (le_div_iff₀ hμk).mpr (by linarith)⟩

/-! #### Analytic $O(1/k^2)$ Zero-LMI Certificate for Nesterov's Method -/

/-- Analytic quadratic weight sequence `μ_k = ζ_{k-1}²` for Nesterov's $O(1/k^2)$ certificate. -/
noncomputable def tvNagMu (k : ℕ) : ℝ := nesterovZeta ((k : ℤ) - 1) ^ 2

theorem tvNagMu_def (k : ℕ) : tvNagMu k = nesterovZeta ((k : ℤ) - 1) ^ 2 := rfl

@[simp, grind =]
theorem tvNagMu_zero : tvNagMu 0 = 0 := by simp [tvNagMu]

/-- Nonnegativity `0 ≤ tvNagMu k` for every `k : ℕ`. -/
theorem tvNagMu_nonneg (k : ℕ) : 0 ≤ tvNagMu k := sq_nonneg _

/-- Exact increment identity `tvNagMu (k + 1) - tvNagMu k = nesterovZeta k`. -/
theorem tvNagMu_succ_sub (k : ℕ) : tvNagMu (k + 1) - tvNagMu k = nesterovZeta k := by
  rw [tvNagMu_def, tvNagMu_def, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
  linarith [nesterovZeta_sq_sub k]

/-- Monotonicity of `tvNagMu`. -/
theorem monotone_tvNagMu : Monotone tvNagMu :=
  monotone_nat_of_le_succ fun k ↦ by linarith [tvNagMu_succ_sub k, nesterovZeta_natCast_pos k]

/-- Quadratic growth lower bound `(k : ℝ) ^ 2 / 4 ≤ tvNagMu k` for all `k : ℕ`. -/
theorem div_four_mul_sq_le_tvNagMu (k : ℕ) : (k : ℝ) ^ 2 / 4 ≤ tvNagMu k := by
  rw [tvNagMu_def, show (k : ℝ) ^ 2 / 4 = ((k : ℝ) / 2) ^ 2 by ring]
  exact pow_le_pow_left₀ (by positivity) (half_le_nesterovZeta_sub_one k) 2

/-- Rank-one reduced `2 × 2` storage matrix
`P̃_k = (L / 2) [ζ_{k-1}; 1 - ζ_{k-1}] [ζ_{k-1}, 1 - ζ_{k-1}]` for Nesterov's $O(1/k^2)$
dissipativity certificate. -/
noncomputable def tvNagPTilde (L : ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ζ := nesterovZeta ((k : ℤ) - 1)
  Matrix.of ![![L / 2 * ζ ^ 2, L / 2 * ζ * (1 - ζ)],
              ![L / 2 * (1 - ζ) * ζ, L / 2 * (1 - ζ) ^ 2]]

theorem tvNagPTilde_def (L : ℝ) (k : ℕ) :
    tvNagPTilde L k =
      let ζ := nesterovZeta ((k : ℤ) - 1)
      Matrix.of ![![L / 2 * ζ ^ 2, L / 2 * ζ * (1 - ζ)],
                  ![L / 2 * (1 - ζ) * ζ, L / 2 * (1 - ζ) ^ 2]] := rfl

/-- Positive semidefiniteness `0 ≤ tvNagPTilde L k` whenever `0 ≤ L`. -/
theorem tvNagPTilde_nonneg {L : ℝ} (hL : 0 ≤ L) (k : ℕ) : 0 ≤ tvNagPTilde L k := by
  rw [Matrix.nonneg_iff_posSemidef]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [tvNagPTilde] <;> ring
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, tvNagPTilde,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    set ζ := nesterovZeta ((k : ℤ) - 1)
    rw [show z 0 * (L / 2 * ζ ^ 2 * z 0 + L / 2 * ζ * (1 - ζ) * z 1) +
        z 1 * (L / 2 * (1 - ζ) * ζ * z 0 + L / 2 * (1 - ζ) ^ 2 * z 1) =
        L / 2 * (ζ * z 0 + (1 - ζ) * z 1) ^ 2 by ring]
    exact mul_nonneg (by positivity) (sq_nonneg _)

/-- Exact evaluation `V_0(ξ_0) = (L / 2) ‖x_{-1} - xStar‖²` at `k = 0`. -/
theorem quadraticStorage_tvNagPTilde_zero {p : ℕ} (L : ℝ)
    (v₀ v₁ : EuclideanSpace ℝ (Fin p)) :
    quadraticStorage (tvNagPTilde L 0 ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) (stackTwo v₀ v₁) =
      L / 2 * ‖v₁‖ ^ 2 := by
  rw [quadraticStorage_kronecker_one_stackTwo]; simp [tvNagPTilde]

/-- Exact zero-matrix identity for the reduced `3 × 3` LTV LMI of Nesterov's accelerated method at
`(P̃_k, μ_k)` for all `k : ℕ` whenever `L ≠ 0`. -/
theorem tvNag_reducedLtvLMI3_eq_zero {L : ℝ} (hL : L ≠ 0) (k : ℕ) :
    reducedLtvLMI3 (tvNagATilde (nesterovBeta k)) (tvNagBTilde (1 / L))
        (tvNagPTilde L k) (tvNagPTilde L (k + 1)) -
      (tvNagMu k • tvNagMTilde L (nesterovBeta k) +
        (tvNagMu (k + 1) - tvNagMu k) • tvNagNTilde L (nesterovBeta k)) = 0 := by
  have hζc : TauCeti.nesterovWeight k ≠ 0 := (TauCeti.nesterovWeight_pos k).ne'
  have hsq : nesterovZeta ((k : ℤ) - 1) ^ 2 =
      TauCeti.nesterovWeight k ^ 2 - TauCeti.nesterovWeight k := by
    rw [← nesterovZeta_natCast]; exact (nesterovZeta_sq_sub k).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reducedLtvLMI3, ltvLMIBlock, tvNagATilde, tvNagBTilde, tvNagPTilde, tvNagMu,
      tvNagMTilde, tvNagNTilde, nesterovBeta, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals
    field_simp
    first | linear_combination | linear_combination -TauCeti.nesterovWeight k * hsq

/-- End-to-end $O(1/k^2)$ convergence theorem for Nesterov's accelerated gradient method on convex
`L`-smooth functions (`0 < L`): for all `k ≥ 1`,
`0 ≤ f(x_k) - f(xStar) ≤ V_0(ξ_0) / μ_k ≤ 4 V_0(ξ_0) / k² = 2 L ‖x_{-1} - xStar‖² / k²`. -/
theorem nesterov_sublinear_rate_inv_sq {p : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hxStar : gradient f xStar = 0)
    (htraj : IsTimeVaryingNesterovTrajectory (fun _ ↦ 1 / L) nesterovBeta (gradient f) x)
    {k : ℕ} (hk : 1 ≤ k) :
    let V₀ := quadraticStorage (tvNagPTilde L 0 ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
      (stackTwo (x 0 - xStar) (x (-1) - xStar))
    0 ≤ f (x k) - f xStar ∧
      f (x k) - f xStar ≤ V₀ / tvNagMu k ∧
      f (x k) - f xStar ≤ 4 * V₀ / (k : ℝ) ^ 2 ∧
      f (x k) - f xStar ≤ 2 * L * ‖x (-1) - xStar‖ ^ 2 / (k : ℝ) ^ 2 := by
  dsimp only
  have hlmi : ∀ j : ℕ,
      reducedLtvLMI3 (tvNagATilde (nesterovBeta j)) (tvNagBTilde (1 / L))
        (tvNagPTilde L j) (tvNagPTilde L (j + 1)) -
        (tvNagMu j • tvNagMTilde L (nesterovBeta j) +
          (tvNagMu (j + 1) - tvNagMu j) • tvNagNTilde L (nesterovBeta j)) ≤ 0 := by
    intro j; rw [tvNag_reducedLtvLMI3_eq_zero hL.ne' j]
  have hgen := tvNag_sublinear_rate_of_lmi hL hf_conv hf_sm hxStar htraj
    (tvNagPTilde_nonneg hL.le) tvNagMu_nonneg monotone_tvNagMu hlmi k
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk))
  have hk_sq_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
  have hμ_lb : (k : ℝ) ^ 2 / 4 ≤ tvNagMu k := div_four_mul_sq_le_tvNagMu k
  have hμ_pos : 0 < tvNagMu k := lt_of_lt_of_le (by positivity) hμ_lb
  have hV₀_nn : 0 ≤ quadraticStorage (tvNagPTilde L 0 ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
      (stackTwo (x 0 - xStar) (x (-1) - xStar)) :=
    quadraticStorage_nonneg
      ((tvNagPTilde_nonneg hL.le 0).posSemidef.kronecker Matrix.PosSemidef.one).nonneg _
  have hb1 : f (x k) - f xStar ≤
      quadraticStorage (tvNagPTilde L 0 ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (stackTwo (x 0 - xStar) (x (-1) - xStar)) / tvNagMu k := by
    have h := hgen.2.2 hμ_pos
    rwa [tvNagMu_zero, zero_mul, zero_add] at h
  have hb2 : quadraticStorage (tvNagPTilde L 0 ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
      (stackTwo (x 0 - xStar) (x (-1) - xStar)) / tvNagMu k ≤
      4 * quadraticStorage (tvNagPTilde L 0 ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (stackTwo (x 0 - xStar) (x (-1) - xStar)) / (k : ℝ) ^ 2 := by
    have hdiv := div_le_div_of_nonneg_left hV₀_nn (by positivity : 0 < (k : ℝ) ^ 2 / 4) hμ_lb
    have heq : quadraticStorage (tvNagPTilde L 0 ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (stackTwo (x 0 - xStar) (x (-1) - xStar)) / ((k : ℝ) ^ 2 / 4) =
        4 * quadraticStorage (tvNagPTilde L 0 ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
          (stackTwo (x 0 - xStar) (x (-1) - xStar)) / (k : ℝ) ^ 2 := by
      have hkne : (k : ℝ) ^ 2 ≠ 0 := hk_sq_pos.ne'
      field_simp
    rwa [heq] at hdiv
  have hb3 : 4 * quadraticStorage (tvNagPTilde L 0 ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
      (stackTwo (x 0 - xStar) (x (-1) - xStar)) / (k : ℝ) ^ 2 =
      2 * L * ‖x (-1) - xStar‖ ^ 2 / (k : ℝ) ^ 2 := by
    rw [quadraticStorage_tvNagPTilde_zero]; ring
  exact ⟨hgen.1, hb1, hb1.trans hb2, (hb1.trans hb2).trans_eq hb3⟩

/-! #### Exponential Scaling Collapse of LTV LMIs to LTI LMIs -/

/-- Exponential LTV weight sequence `μ_k = (ρ²)⁻ᵏ = ρ^{-2k}` unifying LTV and LTI LMIs. -/
noncomputable def expLtvMu (ρ : ℝ) (k : ℕ) : ℝ := (ρ ^ 2)⁻¹ ^ k

theorem expLtvMu_def (ρ : ℝ) (k : ℕ) : expLtvMu ρ k = (ρ ^ 2)⁻¹ ^ k := rfl

/-- When `0 < ρ ≤ 1`, `expLtvMu ρ` is nonnegative and nondecreasing (`Monotone (expLtvMu ρ)`). -/
theorem monotone_expLtvMu {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) :
    (∀ k : ℕ, 0 ≤ expLtvMu ρ k) ∧ Monotone (expLtvMu ρ) := by
  have h1 : 1 ≤ (ρ ^ 2)⁻¹ := one_le_inv₀ (sq_pos_of_pos hρ_pos) |>.mpr (by nlinarith)
  exact ⟨fun k ↦ by rw [expLtvMu_def]; positivity, pow_right_mono₀ h1⟩

/-- Exact algebraic collapse of the LTV LMI family under `μ_k = (ρ²)⁻ᵏ` and `P_k = (ρ²)⁻ᵏ • P`
(`ρ ≠ 0`) to a positive scalar multiple of the single LTI LMI
`discreteLMIBlock A B P ρ - (ρ² • M + (1 - ρ²) • N)`. -/
theorem ltvLMIBlock_collapse_exponential {nξ nw : Type*} [Fintype nξ]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (P : Matrix nξ nξ ℝ)
    (M N : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (k : ℕ) :
    ltvLMIBlock A B (expLtvMu ρ k • P) (expLtvMu ρ (k + 1) • P) -
        (expLtvMu ρ k • M + (expLtvMu ρ (k + 1) - expLtvMu ρ k) • N) =
      expLtvMu ρ (k + 1) •
        (discreteLMIBlock A B P ρ - (ρ ^ 2 • M + (1 - ρ ^ 2) • N)) := by
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  have hrel : expLtvMu ρ k = expLtvMu ρ (k + 1) * ρ ^ 2 := by
    rw [expLtvMu_def, expLtvMu_def, pow_succ ((ρ ^ 2)⁻¹) k, mul_assoc, inv_mul_cancel₀ hρ2,
      mul_one]
  have hblk : ltvLMIBlock A B (expLtvMu ρ k • P) (expLtvMu ρ (k + 1) • P) =
      expLtvMu ρ (k + 1) • discreteLMIBlock A B P ρ := by
    rw [ltvLMIBlock_def, discreteLMIBlock_def, hrel, mul_smul, fromBlocks_smul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  have hsup : expLtvMu ρ k • M + (expLtvMu ρ (k + 1) - expLtvMu ρ k) • N =
      expLtvMu ρ (k + 1) • (ρ ^ 2 • M + (1 - ρ ^ 2) • N) := by
    rw [hrel]; ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hblk, hsup, ← smul_sub]

/-- Equivalence between simultaneous feasibility of the infinite LTV LMI family under exponential
scaling (`ρ ≠ 0`) and feasibility of the single time-invariant LMI. -/
theorem ltvLMIBlock_collapse_nonpos_iff {nξ nw : Type*} [Fintype nξ]
    (A : Matrix nξ nξ ℝ) (B : Matrix nξ nw ℝ) (P : Matrix nξ nξ ℝ)
    (M N : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (∀ k : ℕ,
      ltvLMIBlock A B (expLtvMu ρ k • P) (expLtvMu ρ (k + 1) • P) -
        (expLtvMu ρ k • M + (expLtvMu ρ (k + 1) - expLtvMu ρ k) • N) ≤ 0) ↔
      discreteLMIBlock A B P ρ - (ρ ^ 2 • M + (1 - ρ ^ 2) • N) ≤ 0 := by
  let D := discreteLMIBlock A B P ρ - (ρ ^ 2 • M + (1 - ρ ^ 2) • N)
  have hpos : ∀ k : ℕ, 0 < expLtvMu ρ (k + 1) := fun k ↦
    pow_pos (inv_pos.mpr (sq_pos_of_ne_zero hρ)) (k + 1)
  constructor
  · intro h
    have h0 := h 0
    rw [ltvLMIBlock_collapse_exponential A B P M N hρ 0, Matrix.le_iff] at h0
    rw [Matrix.le_iff]
    have heq : 0 - D = (expLtvMu ρ 1)⁻¹ • (0 - expLtvMu ρ 1 • D) := by
      ext x y; simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
      have hne : expLtvMu ρ 1 ≠ 0 := (hpos 0).ne'
      field_simp; ring
    rw [heq]; exact h0.smul (inv_nonneg.mpr (hpos 0).le)
  · intro h k
    rw [ltvLMIBlock_collapse_exponential A B P M N hρ k, Matrix.le_iff]
    have hD : (0 - D).PosSemidef := Matrix.le_iff.mp h
    have heq : 0 - expLtvMu ρ (k + 1) • D = expLtvMu ρ (k + 1) • (0 - D) := by ext x y; simp
    rw [heq]; exact hD.smul (hpos k).le

/-! #### Multidimensional Non-Strongly-Convex Smooth Benchmark (`p = 2`, `m = 0`, `L = 4`) -/

/-- Planar degenerate convex quadratic `f(x₀, x₁) = 2 x₁²` on `EuclideanSpace ℝ (Fin 2)` with flat
valley along `x₀` (convex and `4`-smooth, but not strongly convex for any `m > 0`). -/
noncomputable def degenerateQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 * (x 1) ^ 2

/-- Analytic gradient `[0, 4 x₁]` of `degenerateQuad` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def degenerateQuadGrad (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 4 * x 1]

private lemma hasFDerivAt_degenerateQuad (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt degenerateQuad (innerSL ℝ (degenerateQuadGrad x)) x := by
  let π₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 1
  refine (((π₁.hasFDerivAt (x := x)).pow 2).const_mul (2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Real.inner_apply, degenerateQuadGrad, π₁, EuclideanSpace.coe_proj,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `degenerateQuad` has `4`-Lipschitz gradient `degenerateQuadGrad` on `ℝ²`. -/
theorem hasLipschitzGrad_degenerateQuad :
    TauCeti.HasLipschitzGrad 4 degenerateQuad degenerateQuadGrad := by
  refine ⟨by norm_num, hasFDerivAt_degenerateQuad, fun x y ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [degenerateQuadGrad, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- Identification `gradient degenerateQuad = degenerateQuadGrad`. -/
theorem gradient_degenerateQuad_eq : gradient degenerateQuad = degenerateQuadGrad :=
  gradient_eq_of_hasLipschitzGrad hasLipschitzGrad_degenerateQuad

/-- Global convexity of `degenerateQuad` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_degenerateQuad : ConvexOn ℝ Set.univ degenerateQuad := by
  rw [← strongConvexOn_zero,
    strongConvexOn_univ_iff_gradient_lower_bound
      (differentiable_of_hasLipschitzGrad hasLipschitzGrad_degenerateQuad),
    gradient_degenerateQuad_eq]
  intro x y
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [degenerateQuad, degenerateQuadGrad, Real.inner_apply, PiLp.sub_apply,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, zero_mul, add_zero]
  nlinarith [sq_nonneg (x 1 - y 1)]

/-- `degenerateQuad` is not `m`-strongly convex for any `m > 0` (witnessed along `(1, 0)`). -/
theorem not_strongConvexOn_pos_degenerateQuad :
    ¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn Set.univ m degenerateQuad := by
  rintro ⟨m, hm, hsc⟩
  have hbound := (strongConvexOn_univ_iff_gradient_lower_bound
    (differentiable_of_hasLipschitzGrad hasLipschitzGrad_degenerateQuad)).mp hsc
    (WithLp.toLp 2 ![1, 0]) 0
  rw [gradient_degenerateQuad_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    PiLp.inner_apply, Fin.sum_univ_two] at hbound
  simp only [degenerateQuad, degenerateQuadGrad, Real.inner_apply, PiLp.sub_apply,
    PiLp.zero_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at hbound
  linarith

/-- The origin `0 : EuclideanSpace ℝ (Fin 2)` is a stationary point of `degenerateQuad`. -/
@[simp]
theorem gradient_degenerateQuad_zero : gradient degenerateQuad 0 = 0 := by
  rw [gradient_degenerateQuad_eq]; apply WithLp.ofLp_injective 2
  ext i; fin_cases i <;> simp [degenerateQuadGrad]

/-- Non-vacuous planar (`p = 2`) instantiation of both $O(1/k)$ gradient-descent and $O(1/k^2)$
time-varying Nesterov sublinear convergence bounds on both the non-strongly-convex smooth objective
`degenerateQuad` and `anisotropicQuad` from initial iterate `x₀ = (3, 1)`. -/
theorem sublinear_rates_planar_witness :
    ConvexOn ℝ Set.univ degenerateQuad ∧
      (¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn Set.univ m degenerateQuad) ∧
      TauCeti.HasLipschitzGrad 4 degenerateQuad (gradient degenerateQuad) ∧
      ∃ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 ∧
        (∀ k : ℕ,
          degenerateQuad (gradientDescentTrajectory (1 / 4) (gradient degenerateQuad) x₀ k) ≤
            4 * ‖x₀‖ ^ 2 / (2 * ((k : ℝ) + 1)) ∧
          anisotropicQuad (gradientDescentTrajectory (1 / 4) (gradient anisotropicQuad) x₀ k) -
              anisotropicQuad 0 ≤
            4 * ‖x₀‖ ^ 2 / (2 * ((k : ℝ) + 1))) ∧
        (∀ k : ℕ, 1 ≤ k →
          degenerateQuad
            (timeVaryingNesterovTrajectory (fun _ ↦ 1 / 4) nesterovBeta
              (gradient degenerateQuad) x₀ x₀ k) ≤
            8 * ‖x₀‖ ^ 2 / (k : ℝ) ^ 2 ∧
          anisotropicQuad
            (timeVaryingNesterovTrajectory (fun _ ↦ 1 / 4) nesterovBeta
              (gradient anisotropicQuad) x₀ x₀ k) - anisotropicQuad 0 ≤
            8 * ‖x₀‖ ^ 2 / (k : ℝ) ^ 2) := by
  have hsm_deg : TauCeti.HasLipschitzGrad 4 degenerateQuad (gradient degenerateQuad) := by
    rw [gradient_degenerateQuad_eq]; exact hasLipschitzGrad_degenerateQuad
  have hsm_ani : TauCeti.HasLipschitzGrad 4 anisotropicQuad (gradient anisotropicQuad) := by
    rw [gradient_anisotropicQuad_eq]; exact hasLipschitzGrad_anisotropicQuad
  have hconv_ani : ConvexOn ℝ Set.univ anisotropicQuad :=
    strongConvexOn_zero.mp (strongConvexOn_anisotropicQuad.mono (by norm_num))
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
  have hx₀ : x₀ ≠ 0 := by
    intro h; have h0 : x₀ 0 = 0 := by rw [h]; rfl
    change (3 : ℝ) = 0 at h0; norm_num at h0
  have hd0 : degenerateQuad 0 = 0 := by simp [degenerateQuad]
  refine ⟨convexOn_degenerateQuad, not_strongConvexOn_pos_degenerateQuad, hsm_deg, x₀, hx₀,
    fun k ↦ ⟨?_, ?_⟩, fun k hk ↦ ⟨?_, ?_⟩⟩
  · simpa only [hd0, sub_zero, gradientDescentTrajectory_zero] using
      (gradientDescent_sublinear_rate (L := 4) (xStar := 0) (by norm_num)
        convexOn_degenerateQuad hsm_deg gradient_degenerateQuad_zero
        (isGradientDescentTrajectory_gradientDescentTrajectory (1 / 4) _ x₀) k).2
  · simpa only [sub_zero, gradientDescentTrajectory_zero] using
      (gradientDescent_sublinear_rate (L := 4) (xStar := 0) (by norm_num)
        hconv_ani hsm_ani gradient_anisotropicQuad_zero
        (isGradientDescentTrajectory_gradientDescentTrajectory (1 / 4) _ x₀) k).2
  · have h := (nesterov_sublinear_rate_inv_sq (L := 4) (xStar := 0) (by norm_num)
      convexOn_degenerateQuad hsm_deg gradient_degenerateQuad_zero
      (isTimeVaryingNesterovTrajectory_timeVaryingNesterov (fun _ ↦ 1 / 4) nesterovBeta _ x₀ x₀)
      hk).2.2.2
    rwa [hd0, sub_zero, timeVaryingNesterovTrajectory_neg_one, sub_zero,
      show (2 : ℝ) * 4 * ‖x₀‖ ^ 2 = 8 * ‖x₀‖ ^ 2 by ring] at h
  · have h := (nesterov_sublinear_rate_inv_sq (L := 4) (xStar := 0) (by norm_num)
      hconv_ani hsm_ani gradient_anisotropicQuad_zero
      (isTimeVaryingNesterovTrajectory_timeVaryingNesterov (fun _ ↦ 1 / 4) nesterovBeta _ x₀ x₀)
      hk).2.2.2
    rwa [timeVaryingNesterovTrajectory_neg_one, sub_zero,
      show (2 : ℝ) * 4 * ‖x₀‖ ^ 2 = 8 * ‖x₀‖ ^ 2 by ring] at h

end SublinearOInvKSq

end Papers.arxiv_1706_04381
