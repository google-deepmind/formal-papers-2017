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

public import Papers.arxiv_1706_04381.ClassicalDissipativity

/-!
# Dissipativity for Accelerated Linear Convergence Rates

This module formalizes the discrete-time dissipativity theory, energy-coupled supply rates,
linear matrix inequality (LMI) Lyapunov synthesis, analytic Wilson–Recht–Jordan convergence
certificate, general two-parameter momentum family, and conic supply-rate combinations for
accelerated first-order optimization methods under standard Lean axioms.

## Main declarations

* **Two-step Nesterov dynamics and LTI state-space realization**:
  `nagExtrapolation`, `IsNesterovTrajectory`, `nesterovTrajectory`,
  `isNesterovTrajectory_nesterovTrajectory`, `nagATilde`, `nagBTilde`, `isLTITrajectory_nesterov`.
* **Energy-coupled supply rates for Nesterov's accelerated method**:
  `nagX1Tilde`, `nagX2Tilde`, `nagXTilde`, `nagXTilde_eq_explicit`, `nagSupplyMatrix`,
  `nag_step_energy_lower_bound`, `nag_supply_bound_one`, `nag_supply_bound_two`,
  `nag_supply_rate_le`.
* **LMI Lyapunov theorem and analytic Wilson–Recht–Jordan certificate**:
  `nagLyapunov`, `nagLyapunov_nonneg`, `nag_lyapunov_convergence`,
  `nag_lyapunov_convergence_unique_minimizer`, `nagWilsonVec`, `nagWilsonPTilde`,
  `nagWilsonPTilde_nonneg`, `nagWilsonNullTemplate`, `nagWilson_lmi_eq`, `nagWilson_lmi_nonpos`,
  `nesterov_accelerated_linear_rate`, `nesterov_accelerated_linear_rate_of_nontrivial`.
* **General accelerated method, Heavy-Ball specialization, and conic supply combinations**:
  `gamExtrapolation`, `IsGeneralAcceleratedTrajectory`, `generalAcceleratedTrajectory`,
  `isGeneralAcceleratedTrajectory_generalAcceleratedTrajectory`,
  `isGeneralAcceleratedTrajectory_iff_isNesterovTrajectory`, `IsHeavyBallTrajectory`,
  `isLTITrajectory_gam`, `gamX1Tilde`, `gamX2Tilde`, `gamX3Tilde`, `gamXTilde`,
  `gamSupplyMatrix`, `gam_supply_bound_one`, `gam_supply_bound_two`, `gam_supply_rate_le`,
  `gam_lyapunov_convergence`, `conicSupplyRate_eq`, `dissipation_ineq_of_conic_supply_lmi`,
  `anisotropicQuad_nag_witness`.

## Source correspondence

From `diss_PaperwithSupplementary.tex`:

* Section 3.1 (Dissipativity for Nesterov's Method) and Supplementary Material Section A:
  - `\label{eq:NAG}`, `\label{eq:fdNAG}`, `\label{eq:NAGAB}`: `nagExtrapolation`,
    `IsNesterovTrajectory`, `nesterovTrajectory`, `nagATilde`, `nagBTilde`,
    `isLTITrajectory_nesterov`.
  - Lemma 3 (`\label{lem:SupplyNAG}`, `\label{eq:NAGX1}`, `\label{eq:NAGX2}`,
    `\label{eq:NAGSupply}`) and Supplementary equations `\label{e3}`, `\label{e4}`:
    `nagX1Tilde`, `nagX2Tilde`, `nagXTilde`, `nagXTilde_eq_explicit`, `nagSupplyMatrix`,
    `nag_step_energy_lower_bound`, `nag_supply_bound_one`, `nag_supply_bound_two`,
    `nag_supply_rate_le`.
  - Theorem 4 (`\label{thm:theNAG}`, `\label{eq:lmi2}`, `\label{eq:LyaFun}`):
    `nagLyapunov`, `nagLyapunov_nonneg`, `nag_lyapunov_convergence`,
    `nag_lyapunov_convergence_unique_minimizer`.
  - Analytic Wilson–Recht–Jordan certificate (`\label{eq:PNAG}`):
    `nagWilsonVec`, `nagWilsonPTilde`, `nagWilsonPTilde_nonneg`, `nagWilson_lmi_eq`,
    `nagWilson_lmi_nonpos`, `nesterov_accelerated_linear_rate`,
    `nesterov_accelerated_linear_rate_of_nontrivial`.
* Section 3.2 (Dissipativity Theory for More General Methods) and Supplementary Material Section B:
  - `\label{eq:GAM}`, Heavy-Ball (`\eta = 0`), and Nesterov (`\beta = \eta`) specializations:
    `gamExtrapolation`, `IsGeneralAcceleratedTrajectory`, `generalAcceleratedTrajectory`,
    `isGeneralAcceleratedTrajectory_iff_isNesterovTrajectory`, `IsHeavyBallTrajectory`,
    `isLTITrajectory_gam`.
  - Lemma 5 (`\label{lem:SupplyGAM}`, `\label{eq:GAMSupply1}`, `\label{eq:GAMSupply2}`,
    `\label{supp}`) and Supplementary equations `\label{S5}`, `\label{S6}`, `\label{S7}`:
    `gamX1Tilde`, `gamX2Tilde`, `gamX3Tilde`, `gamXTilde`, `gamSupplyMatrix`,
    `gam_supply_bound_one`, `gam_supply_bound_two`, `gam_supply_rate_le`.
  - General accelerated Lyapunov convergence and Remark 6 (conic supply combinations):
    `gam_lyapunov_convergence`, `conicSupplyRate_eq`, `dissipation_ineq_of_conic_supply_lmi`,
    `anisotropicQuad_nag_witness`.
-/

@[expose] public section

open Set Matrix
open scoped InnerProductSpace MatrixOrder Kronecker

namespace Papers.arxiv_1706_04381

/-! ### Two-Step Nesterov Accelerated Dynamics and LTI State-Space Realization -/

section NesterovDynamics

/-- Extrapolated momentum point `y_k = (1 + β) • x_k - β • x_{k - 1}` for a two-step sequence
`x : ℤ → EuclideanSpace ℝ (Fin p)` indexed at `k : ℕ`. -/
def nagExtrapolation {p : ℕ} (β : ℝ) (x : ℤ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    EuclideanSpace ℝ (Fin p) :=
  (1 + β) • x k - β • x ((k : ℤ) - 1)

theorem nagExtrapolation_def {p : ℕ} (β : ℝ) (x : ℤ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    nagExtrapolation β x k = (1 + β) • x k - β • x ((k : ℤ) - 1) := rfl

@[simp, grind =]
theorem nagExtrapolation_apply {p : ℕ} (β : ℝ) (x : ℤ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    nagExtrapolation β x k = (1 + β) • x k - β • x ((k : ℤ) - 1) := rfl

/-- Predicate asserting that `x : ℤ → EuclideanSpace ℝ (Fin p)` satisfies Nesterov's constant-step
accelerated recursion `x_{k + 1} = y_k - α • g(y_k)` with `y_k = (1 + β) x_k - β x_{k - 1}` for
every `k : ℕ`. -/
def IsNesterovTrajectory {p : ℕ} (α β : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : ℤ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ k : ℕ, x ((k : ℤ) + 1) = nagExtrapolation β x k - α • g (nagExtrapolation β x k)

theorem isNesterovTrajectory_def {p : ℕ} (α β : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : ℤ → EuclideanSpace ℝ (Fin p)) :
    IsNesterovTrajectory α β g x =
      (∀ k : ℕ, x ((k : ℤ) + 1) = nagExtrapolation β x k - α • g (nagExtrapolation β x k)) := rfl

@[simp, grind =]
theorem isNesterovTrajectory_iff {p : ℕ} {α β : ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x : ℤ → EuclideanSpace ℝ (Fin p)} :
    IsNesterovTrajectory α β g x ↔
      ∀ k : ℕ, x ((k : ℤ) + 1) = nagExtrapolation β x k - α • g (nagExtrapolation β x k) := Iff.rfl

/-- Auxiliary coupled state-pair recursion `(x_{k - 1}, x_k)` for two-step Nesterov dynamics. -/
def nagStepPair {p : ℕ} (α β : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xNegOne xZero : EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)
  | 0 => (xNegOne, xZero)
  | k + 1 =>
    let prev := nagStepPair α β g xNegOne xZero k
    let y := (1 + β) • prev.2 - β • prev.1
    (prev.2, y - α • g y)

/-- Canonical two-step Nesterov trajectory on `ℤ` generated from arbitrary initial states
`x_{-1} = xNegOne` and `x_0 = xZero` (constant at `xNegOne` on indices `≤ -1`). -/
def nesterovTrajectory {p : ℕ} (α β : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xNegOne xZero : EuclideanSpace ℝ (Fin p)) : ℤ → EuclideanSpace ℝ (Fin p)
  | Int.ofNat k => (nagStepPair α β g xNegOne xZero k).2
  | Int.negSucc _ => xNegOne

@[simp, grind =]
theorem nesterovTrajectory_neg_one {p : ℕ} (α β : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xNegOne xZero : EuclideanSpace ℝ (Fin p)) :
    nesterovTrajectory α β g xNegOne xZero (-1) = xNegOne := rfl

@[simp, grind =]
theorem nesterovTrajectory_zero {p : ℕ} (α β : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xNegOne xZero : EuclideanSpace ℝ (Fin p)) :
    nesterovTrajectory α β g xNegOne xZero 0 = xZero := by
  change (nagStepPair α β g xNegOne xZero 0).2 = xZero
  rfl

private lemma nesterovTrajectory_ofNat {p : ℕ} (α β : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xNegOne xZero : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    nesterovTrajectory α β g xNegOne xZero (k : ℤ) = (nagStepPair α β g xNegOne xZero k).2 := rfl

private lemma nesterovTrajectory_sub_one {p : ℕ} (α β : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xNegOne xZero : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    nesterovTrajectory α β g xNegOne xZero ((k : ℤ) - 1) =
      (nagStepPair α β g xNegOne xZero k).1 := by
  cases k with
  | zero => rfl
  | succ n =>
    have hidx : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
    rw [hidx, nesterovTrajectory_ofNat]
    rfl

/-- `nesterovTrajectory α β g xNegOne xZero` satisfies `IsNesterovTrajectory α β g` for every
initial pair `(xNegOne, xZero)`. -/
theorem isNesterovTrajectory_nesterovTrajectory {p : ℕ} (α β : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xNegOne xZero : EuclideanSpace ℝ (Fin p)) :
    IsNesterovTrajectory α β g (nesterovTrajectory α β g xNegOne xZero) := by
  intro k
  have hsucc : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by omega
  rw [hsucc, nagExtrapolation_def, nesterovTrajectory_ofNat _ _ _ _ _ (k + 1),
    nesterovTrajectory_ofNat _ _ _ _ _ k, nesterovTrajectory_sub_one]
  rfl

/-- Reduced `2 × 2` companion state-transition matrix `[[1 + β, -β], [1, 0]]` for two-step
momentum methods. -/
def nagATilde (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 + β, -β], ![1, 0]]

theorem nagATilde_def (β : ℝ) :
    nagATilde β = Matrix.of ![![1 + β, -β], ![1, 0]] := rfl

@[simp, grind =] theorem nagATilde_zero_zero (β : ℝ) : nagATilde β 0 0 = 1 + β := rfl
@[simp, grind =] theorem nagATilde_zero_one (β : ℝ) : nagATilde β 0 1 = -β := rfl
@[simp, grind =] theorem nagATilde_one_zero (β : ℝ) : nagATilde β 1 0 = 1 := rfl
@[simp, grind =] theorem nagATilde_one_one (β : ℝ) : nagATilde β 1 1 = 0 := rfl

/-- Reduced `2 × 1` input-injection matrix `[[-α], [0]]` for two-step momentum methods. -/
def nagBTilde (α : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![-α], ![0]]

theorem nagBTilde_def (α : ℝ) :
    nagBTilde α = Matrix.of ![![-α], ![0]] := rfl

@[simp, grind =] theorem nagBTilde_zero_zero (α : ℝ) : nagBTilde α 0 0 = -α := rfl
@[simp, grind =] theorem nagBTilde_one_zero (α : ℝ) : nagBTilde α 1 0 = 0 := rfl

/-- State-space realization of Nesterov's accelerated method as a discrete-time LTI trajectory
with `A = nagATilde β ⊗ₖ 1`, `B = nagBTilde α ⊗ₖ 1`, stacked error state
`ξ_k = [x_k - xStar; x_{k - 1} - xStar]`, and gradient input `w_k = [g(y_k)]`. -/
theorem isLTITrajectory_nesterov {p : ℕ} {α β : ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hnag : IsNesterovTrajectory α β g x) (xStar : EuclideanSpace ℝ (Fin p)) :
    IsLTITrajectory (nagATilde β ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
      (nagBTilde α ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
      (fun k ↦ stackTwo (x k - xStar) (x ((k : ℤ) - 1) - xStar))
      (fun k ↦ stackOne (g (nagExtrapolation β x k))) := by
  intro k
  dsimp only
  have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
  rw [hcast1, add_sub_cancel_right, hnag k, nagExtrapolation_def, stackTwo_def, stackTwo_def,
    stackOne_def, kronecker_one_mulVec_stackVec, kronecker_one_mulVec_stackVec, ← stackVec_add]
  refine stackVec_ext_iff.mpr ?_
  ext i r
  fin_cases i
  · simp [nagATilde, nagBTilde, Fin.sum_univ_two, smul_eq_mul]
    ring
  · simp [nagATilde, nagBTilde, Fin.sum_univ_two]
end NesterovDynamics

/-! ### Energy-Coupled Supply Rates for Nesterov's Method (Lemma 3 & Supplement A) -/

section NesterovSupply

/-- First reduced `3 × 3` energy-coupling supply matrix `X̃₁` bounding `f(x_k) - f(x_{k + 1})`. -/
noncomputable def nagX1Tilde (m L α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • Matrix.of
    ![![β ^ 2 * m, -(β ^ 2 * m), -β],
      ![-(β ^ 2 * m), β ^ 2 * m, β],
      ![-β, β, α * (2 - L * α)]]

theorem nagX1Tilde_def (m L α β : ℝ) :
    nagX1Tilde m L α β =
      (1 / 2 : ℝ) • Matrix.of
        ![![β ^ 2 * m, -(β ^ 2 * m), -β],
          ![-(β ^ 2 * m), β ^ 2 * m, β],
          ![-β, β, α * (2 - L * α)]] := rfl

/-- Symmetry of `nagX1Tilde m L α β`. -/
theorem isSymm_nagX1Tilde (m L α β : ℝ) : (nagX1Tilde m L α β).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nagX1Tilde]

/-- Second reduced `3 × 3` energy-coupling supply matrix `X̃₂` bounding `f(x_⋆) - f(x_{k + 1})`. -/
noncomputable def nagX2Tilde (m L α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • Matrix.of
    ![![(1 + β) ^ 2 * m, -β * (1 + β) * m, -(1 + β)],
      ![-β * (1 + β) * m, β ^ 2 * m, β],
      ![-(1 + β), β, α * (2 - L * α)]]

theorem nagX2Tilde_def (m L α β : ℝ) :
    nagX2Tilde m L α β =
      (1 / 2 : ℝ) • Matrix.of
        ![![(1 + β) ^ 2 * m, -β * (1 + β) * m, -(1 + β)],
          ![-β * (1 + β) * m, β ^ 2 * m, β],
          ![-(1 + β), β, α * (2 - L * α)]] := rfl

/-- Symmetry of `nagX2Tilde m L α β`. -/
theorem isSymm_nagX2Tilde (m L α β : ℝ) : (nagX2Tilde m L α β).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nagX2Tilde]

/-- Weighted reduced `3 × 3` supply matrix `X̃ = ρ² X̃₁ + (1 - ρ²) X̃₂` for Nesterov's method. -/
noncomputable def nagXTilde (m L α β ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (ρ ^ 2) • nagX1Tilde m L α β + (1 - ρ ^ 2) • nagX2Tilde m L α β

theorem nagXTilde_def (m L α β ρ : ℝ) :
    nagXTilde m L α β ρ =
      (ρ ^ 2) • nagX1Tilde m L α β + (1 - ρ ^ 2) • nagX2Tilde m L α β := rfl

/-- Symmetry of `nagXTilde m L α β ρ`. -/
theorem isSymm_nagXTilde (m L α β ρ : ℝ) : (nagXTilde m L α β ρ).IsSymm :=
  ((isSymm_nagX1Tilde m L α β).smul (ρ ^ 2)).add ((isSymm_nagX2Tilde m L α β).smul (1 - ρ ^ 2))

/-- Explicit closed-form `3 × 3` entry representation of `nagXTilde m L α β ρ`. -/
theorem nagXTilde_eq_explicit (m L α β ρ : ℝ) :
    nagXTilde m L α β ρ =
      (1 / 2 : ℝ) • Matrix.of
        ![![(1 + β) ^ 2 * m - (1 + 2 * β) * m * ρ ^ 2, (ρ ^ 2 - 1 - β) * β * m, ρ ^ 2 - 1 - β],
          ![(ρ ^ 2 - 1 - β) * β * m, β ^ 2 * m, β],
          ![ρ ^ 2 - 1 - β, β, α * (2 - L * α)]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nagXTilde, nagX1Tilde, nagX2Tilde] <;> ring

/-- Lifted block supply matrix `(nagXTilde m L α β ρ ⊗ₖ 1)` reindexed onto
`(Fin 2 × Fin p) ⊕ (Fin 1 × Fin p)` via `blockTwoOneProdEquiv p`. -/
noncomputable def nagSupplyMatrix (p : ℕ) (m L α β ρ : ℝ) :
    Matrix ((Fin 2 × Fin p) ⊕ (Fin 1 × Fin p)) ((Fin 2 × Fin p) ⊕ (Fin 1 × Fin p)) ℝ :=
  (nagXTilde m L α β ρ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
    (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p)

theorem nagSupplyMatrix_def (p : ℕ) (m L α β ρ : ℝ) :
    nagSupplyMatrix p m L α β ρ =
      (nagXTilde m L α β ρ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p) := rfl

private lemma quadraticSupplyRate_submatrix_blockTwoOne {p : ℕ}
    (M : Matrix (Fin 3) (Fin 3) ℝ) (u₀ u₁ g : EuclideanSpace ℝ (Fin p)) :
    quadraticSupplyRate
      ((M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p))
      (stackTwo u₀ u₁) (stackOne g) =
      dotProduct (stackThree u₀ u₁ g)
        ((M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackThree u₀ u₁ g) := by
  rw [quadraticSupplyRate_def]
  have hcomp := sumElim_stackTwo_stackOne_comp_symm u₀ u₁ g
  rw [← hcomp]
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
  rw [← (blockTwoOneProdEquiv p).sum_comp]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [(blockTwoOneProdEquiv p).symm_apply_apply, ← (blockTwoOneProdEquiv p).sum_comp]
  refine congr_arg (_ * ·) (Finset.sum_congr rfl fun rs _ ↦ ?_)
  rw [(blockTwoOneProdEquiv p).symm_apply_apply]

private lemma norm_sq_linear_comb {p : ℕ} (a b : ℝ) (u v : EuclideanSpace ℝ (Fin p)) :
    ‖a • u + b • v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Composite strong-convexity and gradient-step descent inequality comparing any reference point
`z` with the post-gradient iterate `y - α • gradient f y`. -/
theorem nag_step_energy_lower_bound {p : ℕ} {m L : ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_sc : StrongConvexOn Set.univ m f) (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (α : ℝ) (z y : EuclideanSpace ℝ (Fin p)) :
    ⟪gradient f y, z - y⟫_ℝ + m / 2 * ‖z - y‖ ^ 2 +
      α / 2 * (2 - L * α) * ‖gradient f y‖ ^ 2 ≤ f z - f (y - α • gradient f y) := by
  linarith [strong_convexity_lower_bound_of_hasLipschitzGrad hf_sc hf_sm z y,
    smoothness_grad_step_lower_bound hf_sm α y]

/-- First Nesterov quadratic supply bound: the `nagX1Tilde` form on
`[x_k - xStar; x_{k - 1} - xStar; ∇f(y_k)]` is at most `f(x_k) - f(x_{k + 1})`. -/
theorem nag_supply_bound_one {p : ℕ} {m L α β : ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hf_sc : StrongConvexOn Set.univ m f) (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hnag : IsNesterovTrajectory α β (gradient f) x)
    (xStar : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let z := stackThree (x k - xStar) (x ((k : ℤ) - 1) - xStar)
      (gradient f (nagExtrapolation β x k))
    dotProduct z ((nagX1Tilde m L α β ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ z) ≤
      f (x k) - f (x ((k : ℤ) + 1)) := by
  dsimp only
  set u₀ := x k - xStar
  set u₁ := x ((k : ℤ) - 1) - xStar
  set y := nagExtrapolation β x k
  set g := gradient f y
  have hstep := nag_step_energy_lower_bound hf_sc hf_sm α (x k) y
  rw [← hnag k] at hstep
  have hdiff : x k - y = (-β) • u₀ + β • u₁ := by
    dsimp only [y, u₀, u₁]
    rw [nagExtrapolation_def]
    module
  have hin : ⟪g, x k - y⟫_ℝ = -β * ⟪u₀, g⟫_ℝ + β * ⟪u₁, g⟫_ℝ := by
    rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm g u₀, real_inner_comm g u₁]
  have hnsq : ‖x k - y‖ ^ 2 = β ^ 2 * ‖u₀‖ ^ 2 - 2 * β ^ 2 * ⟪u₀, u₁⟫_ℝ + β ^ 2 * ‖u₁‖ ^ 2 := by
    rw [hdiff, norm_sq_linear_comb]
    ring
  rw [dotProduct_stackThree_kronecker_one]
  simp only [nagX1Tilde, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  rw [hin, hnsq] at hstep
  linarith

/-- Second Nesterov quadratic supply bound: the `nagX2Tilde` form on
`[x_k - xStar; x_{k - 1} - xStar; ∇f(y_k)]` is at most `f(xStar) - f(x_{k + 1})`. -/
theorem nag_supply_bound_two {p : ℕ} {m L α β : ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hf_sc : StrongConvexOn Set.univ m f) (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hnag : IsNesterovTrajectory α β (gradient f) x)
    (xStar : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let z := stackThree (x k - xStar) (x ((k : ℤ) - 1) - xStar)
      (gradient f (nagExtrapolation β x k))
    dotProduct z ((nagX2Tilde m L α β ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ z) ≤
      f xStar - f (x ((k : ℤ) + 1)) := by
  dsimp only
  set u₀ := x k - xStar
  set u₁ := x ((k : ℤ) - 1) - xStar
  set y := nagExtrapolation β x k
  set g := gradient f y
  have hstep := nag_step_energy_lower_bound hf_sc hf_sm α xStar y
  rw [← hnag k] at hstep
  have hdiff : xStar - y = (-(1 + β)) • u₀ + β • u₁ := by
    dsimp only [y, u₀, u₁]
    rw [nagExtrapolation_def]
    module
  have hin : ⟪g, xStar - y⟫_ℝ = -(1 + β) * ⟪u₀, g⟫_ℝ + β * ⟪u₁, g⟫_ℝ := by
    rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm g u₀, real_inner_comm g u₁]
  have hnsq : ‖xStar - y‖ ^ 2 =
      (1 + β) ^ 2 * ‖u₀‖ ^ 2 - 2 * β * (1 + β) * ⟪u₀, u₁⟫_ℝ + β ^ 2 * ‖u₁‖ ^ 2 := by
    rw [hdiff, norm_sq_linear_comb]
    ring
  rw [dotProduct_stackThree_kronecker_one]
  simp only [nagX2Tilde, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  rw [hin, hnsq] at hstep
  linarith

/-- Weighted energy-coupled supply-rate bound for Nesterov's accelerated method: whenever
`ρ ^ 2 ≤ 1`, the quadratic supply rate `S(ξ_k, w_k)` with `nagSupplyMatrix p m L α β ρ` is bounded
above by `ρ ^ 2 * (f (x k) - f xStar) - (f (x ((k : ℤ) + 1)) - f xStar)`. -/
theorem nag_supply_rate_le {p : ℕ} {m L α β ρ : ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hf_sc : StrongConvexOn Set.univ m f) (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hnag : IsNesterovTrajectory α β (gradient f) x) (hρ : ρ ^ 2 ≤ 1)
    (xStar : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    quadraticSupplyRate (nagSupplyMatrix p m L α β ρ)
      (stackTwo (x k - xStar) (x ((k : ℤ) - 1) - xStar))
      (stackOne (gradient f (nagExtrapolation β x k))) ≤
      ρ ^ 2 * (f (x k) - f xStar) - (f (x ((k : ℤ) + 1)) - f xStar) := by
  set u₀ := x k - xStar
  set u₁ := x ((k : ℤ) - 1) - xStar
  set g := gradient f (nagExtrapolation β x k)
  set z := stackThree u₀ u₁ g
  have h1 := nag_supply_bound_one hf_sc hf_sm hnag xStar k
  have h2 := nag_supply_bound_two hf_sc hf_sm hnag xStar k
  have hquad : quadraticSupplyRate (nagSupplyMatrix p m L α β ρ) (stackTwo u₀ u₁) (stackOne g) =
      ρ ^ 2 * dotProduct z ((nagX1Tilde m L α β ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ z) +
        (1 - ρ ^ 2) *
          dotProduct z ((nagX2Tilde m L α β ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ z) := by
    rw [nagSupplyMatrix_def, quadraticSupplyRate_submatrix_blockTwoOne, nagXTilde_def]
    have hlin : ((ρ ^ 2 • nagX1Tilde m L α β + (1 - ρ ^ 2) • nagX2Tilde m L α β) ⊗ₖ
          (1 : Matrix (Fin p) (Fin p) ℝ)) =
        ρ ^ 2 • (nagX1Tilde m L α β ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
          (1 - ρ ^ 2) • (nagX2Tilde m L α β ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) := by
      ext ⟨i, r⟩ ⟨j, s⟩; simp [add_mul, mul_assoc]
    rw [hlin, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hquad]
  have hm1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ)
  have hm2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hρ)
  linarith

end NesterovSupply

/-! ### LMI Lyapunov Theorem (Theorem 4) and Analytic Wilson–Recht–Jordan Certificate -/

section NesterovLyapunovAndCertificate

/-- Coupled state-plus-potential Lyapunov function
`𝒱_k = [x_k - xStar; x_{k - 1} - xStar]ᵀ (P̃ ⊗ I_p) [x_k - xStar; x_{k - 1} - xStar]`
`+ f(x_k) - f(xStar)` for two-step accelerated methods. -/
def nagLyapunov {p : ℕ} (P_tilde : Matrix (Fin 2) (Fin 2) ℝ)
    (f : EuclideanSpace ℝ (Fin p) → ℝ) (xStar : EuclideanSpace ℝ (Fin p))
    (x : ℤ → EuclideanSpace ℝ (Fin p)) (k : ℕ) : ℝ :=
  quadraticStorage (P_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
    (stackTwo (x k - xStar) (x ((k : ℤ) - 1) - xStar)) + f (x k) - f xStar

theorem nagLyapunov_def {p : ℕ} (P_tilde : Matrix (Fin 2) (Fin 2) ℝ)
    (f : EuclideanSpace ℝ (Fin p) → ℝ) (xStar : EuclideanSpace ℝ (Fin p))
    (x : ℤ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    nagLyapunov P_tilde f xStar x k =
      quadraticStorage (P_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (stackTwo (x k - xStar) (x ((k : ℤ) - 1) - xStar)) + f (x k) - f xStar := rfl

@[simp, grind =]
theorem nagLyapunov_apply {p : ℕ} (P_tilde : Matrix (Fin 2) (Fin 2) ℝ)
    (f : EuclideanSpace ℝ (Fin p) → ℝ) (xStar : EuclideanSpace ℝ (Fin p))
    (x : ℤ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    nagLyapunov P_tilde f xStar x k =
      quadraticStorage (P_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (stackTwo (x k - xStar) (x ((k : ℤ) - 1) - xStar)) + f (x k) - f xStar := rfl

private lemma sub_xStar_nonneg_of_stationary {p : ℕ} {m L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    (hm : 0 ≤ m) (hf_sc : StrongConvexOn Set.univ m f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hxStar : gradient f xStar = 0) (y : EuclideanSpace ℝ (Fin p)) :
    0 ≤ f y - f xStar := by
  have hlow := strong_convexity_lower_bound_of_hasLipschitzGrad hf_sc hf_sm y xStar
  rw [hxStar, inner_zero_left, zero_add] at hlow
  have hsq : 0 ≤ m / 2 * ‖y - xStar‖ ^ 2 := by positivity
  linarith

/-- Nonnegativity `0 ≤ nagLyapunov P_tilde f xStar x k` whenever `0 ≤ P_tilde`, `f` is convex and
differentiable, and `gradient f xStar = 0`. -/
theorem nagLyapunov_nonneg {p : ℕ} {P_tilde : Matrix (Fin 2) (Fin 2) ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    (hP : 0 ≤ P_tilde) (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hxStar : gradient f xStar = 0) (x : ℤ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    0 ≤ nagLyapunov P_tilde f xStar x k := by
  have hPK : 0 ≤ P_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) :=
    (hP.posSemidef.kronecker Matrix.PosSemidef.one).nonneg
  have hQ := quadraticStorage_nonneg hPK (stackTwo (x k - xStar) (x ((k : ℤ) - 1) - xStar))
  have hmin : IsMinOn f Set.univ xStar :=
    (gradient_eq_zero_iff_isMinOn hf_conv hf_diff xStar).mp hxStar
  have hf_ge : f xStar ≤ f (x k) := hmin (mem_univ (x k))
  rw [nagLyapunov_def]
  linarith

/-- Reference-point LMI contraction and function-gap bound for Nesterov's method: for any
`xStar`, `0 ≤ P_tilde`, `ρ ^ 2 ≤ 1`, and feasible `3 × 3` reduced LMI
`reducedDiscreteLMI3 (nagATilde β) (nagBTilde α) P_tilde ρ - nagXTilde m L α β ρ ≤ 0`, the
potential `nagLyapunov` contracts by `ρ ^ 2` at each step and bounds `f (x k) - f xStar`. -/
theorem nag_lyapunov_step_and_gap_le {p : ℕ} {m L α β ρ : ℝ}
    {P_tilde : Matrix (Fin 2) (Fin 2) ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hf_sc : StrongConvexOn Set.univ m f) (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hnag : IsNesterovTrajectory α β (gradient f) x) (hρ : ρ ^ 2 ≤ 1)
    (hP : 0 ≤ P_tilde)
    (hlmi : reducedDiscreteLMI3 (nagATilde β) (nagBTilde α) P_tilde ρ - nagXTilde m L α β ρ ≤ 0)
    (xStar : EuclideanSpace ℝ (Fin p)) :
    (∀ k : ℕ, nagLyapunov P_tilde f xStar x (k + 1) ≤
      ρ ^ 2 * nagLyapunov P_tilde f xStar x k) ∧
    (∀ k : ℕ, f (x k) - f xStar ≤ ρ ^ (2 * k) * nagLyapunov P_tilde f xStar x 0) := by
  have hlift := discreteLMIBlock_kronecker_one_le_zero_of_reduced p
    (isSymm_nagXTilde m L α β ρ) hP hlmi
  rcases hlift with ⟨hPK, _, hlmi_full, _⟩
  have htraj := isLTITrajectory_nesterov hnag xStar
  have hdiss := (dissipation_ineq_of_discrete_lmi hPK hlmi_full htraj).2
  have hstep : ∀ k : ℕ, nagLyapunov P_tilde f xStar x (k + 1) ≤
      ρ ^ 2 * nagLyapunov P_tilde f xStar x k := by
    intro k
    have hd := hdiss k
    have hs := nag_supply_rate_le hf_sc hf_sm hnag hρ xStar k
    rw [nagSupplyMatrix_def] at hs
    have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    rw [hcast] at hd
    rw [nagLyapunov_def, nagLyapunov_def, hcast]
    linarith
  refine ⟨hstep, fun k ↦ ?_⟩
  have hpow : nagLyapunov P_tilde f xStar x k ≤
      (ρ ^ 2) ^ k * nagLyapunov P_tilde f xStar x 0 := by
    induction k with
    | zero => simp
    | succ j ih =>
      have hj := hstep j
      have hm := mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
      rw [← mul_assoc, ← pow_succ'] at hm
      exact hj.trans hm
  rw [pow_mul]
  have hQ := quadraticStorage_nonneg hPK (stackTwo (x k - xStar) (x ((k : ℤ) - 1) - xStar))
  rw [nagLyapunov_def] at hpow
  linarith

/-- LMI Lyapunov convergence theorem for Nesterov's accelerated method at a stationary point
`gradient f xStar = 0`: if `0 ≤ m`, `0 ≤ ρ`, `ρ ≤ 1`, `0 ≤ P_tilde`, and the `3 × 3` reduced LMI
`reducedDiscreteLMI3 (nagATilde β) (nagBTilde α) P_tilde ρ - nagXTilde m L α β ρ ≤ 0` holds, then
`nagLyapunov` is nonnegative, contracts by `ρ ^ 2` per step, and certifies
`0 ≤ f (x k) - f xStar ≤ ρ ^ (2 * k) * nagLyapunov P_tilde f xStar x 0`. -/
theorem nag_lyapunov_convergence {p : ℕ} {m L α β ρ : ℝ}
    {P_tilde : Matrix (Fin 2) (Fin 2) ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hm : 0 ≤ m) (hf_sc : StrongConvexOn Set.univ m f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hxStar : gradient f xStar = 0)
    (hnag : IsNesterovTrajectory α β (gradient f) x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hP : 0 ≤ P_tilde)
    (hlmi : reducedDiscreteLMI3 (nagATilde β) (nagBTilde α) P_tilde ρ - nagXTilde m L α β ρ ≤ 0) :
    (∀ k : ℕ, 0 ≤ nagLyapunov P_tilde f xStar x k) ∧
    (∀ k : ℕ, nagLyapunov P_tilde f xStar x (k + 1) ≤
      ρ ^ 2 * nagLyapunov P_tilde f xStar x k) ∧
    (∀ k : ℕ, 0 ≤ f (x k) - f xStar ∧
      f (x k) - f xStar ≤ ρ ^ (2 * k) * nagLyapunov P_tilde f xStar x 0) := by
  have hρsq : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hcore := nag_lyapunov_step_and_gap_le hf_sc hf_sm hnag hρsq hP hlmi xStar
  have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_zero.mp (hf_sc.mono hm)
  have hf_diff : Differentiable ℝ f := differentiable_of_hasLipschitzGrad hf_sm
  exact ⟨nagLyapunov_nonneg hP hf_conv hf_diff hxStar x, hcore.1,
    fun k ↦ ⟨sub_xStar_nonneg_of_stationary hm hf_sc hf_sm hxStar (x k), hcore.2 k⟩⟩

/-- Unique-minimizer formulation of Nesterov's LMI Lyapunov theorem for `0 < m` and `0 ≤ ρ < 1`:
there exists a unique critical point `xStar` with `gradient f xStar = 0`, along which `ρ ^ 2 < 1`
and `nagLyapunov` decays geometrically at rate `ρ ^ 2`. -/
theorem nag_lyapunov_convergence_unique_minimizer {p : ℕ} {m L α β ρ : ℝ}
    {P_tilde : Matrix (Fin 2) (Fin 2) ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hm : 0 < m) (hf_sc : StrongConvexOn Set.univ m f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hnag : IsNesterovTrajectory α β (gradient f) x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hP : 0 ≤ P_tilde)
    (hlmi : reducedDiscreteLMI3 (nagATilde β) (nagBTilde α) P_tilde ρ - nagXTilde m L α β ρ ≤ 0) :
    ρ ^ 2 < 1 ∧ ∃! xStar : EuclideanSpace ℝ (Fin p), gradient f xStar = 0 ∧
      (∀ k : ℕ, 0 ≤ nagLyapunov P_tilde f xStar x k) ∧
      (∀ k : ℕ, nagLyapunov P_tilde f xStar x (k + 1) ≤
        ρ ^ 2 * nagLyapunov P_tilde f xStar x k) ∧
      (∀ k : ℕ, f (x k) - f xStar ≤ ρ ^ (2 * k) * nagLyapunov P_tilde f xStar x 0) := by
  have hρsq_lt : ρ ^ 2 < 1 := pow_lt_one₀ hρ0 hρ1 (by norm_num)
  obtain ⟨xStar, hxStar, huniq⟩ :=
    existsUnique_gradient_eq_zero hm hf_sc (differentiable_of_hasLipschitzGrad hf_sm)
  have hconv := nag_lyapunov_convergence hm.le hf_sc hf_sm hxStar hnag hρ0 hρ1.le hP hlmi
  refine ⟨hρsq_lt, xStar, ⟨hxStar, hconv.1, hconv.2.1, fun k ↦ (hconv.2.2 k).2⟩, ?_⟩
  rintro y ⟨hy, _, _, _⟩
  exact huniq y hy

/-- Factor vector `![√(L / 2), √(m / 2) - √(L / 2)]` generating the rank-one Wilson–Recht–Jordan
storage matrix `nagWilsonPTilde m L`. -/
noncomputable def nagWilsonVec (m L : ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt (L / 2), Real.sqrt (m / 2) - Real.sqrt (L / 2)]

theorem nagWilsonVec_def (m L : ℝ) :
    nagWilsonVec m L = ![Real.sqrt (L / 2), Real.sqrt (m / 2) - Real.sqrt (L / 2)] := rfl

@[simp, grind =]
theorem nagWilsonVec_zero (m L : ℝ) : nagWilsonVec m L 0 = Real.sqrt (L / 2) := rfl

@[simp, grind =]
theorem nagWilsonVec_one (m L : ℝ) :
    nagWilsonVec m L 1 = Real.sqrt (m / 2) - Real.sqrt (L / 2) := rfl

/-- Analytic rank-one `2 × 2` storage certificate `P̃ = u uᵀ` with
`u = ![√(L / 2), √(m / 2) - √(L / 2)]` recovering the Wilson–Recht–Jordan Lyapunov function. -/
noncomputable def nagWilsonPTilde (m L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.vecMulVec (nagWilsonVec m L) (nagWilsonVec m L)

theorem nagWilsonPTilde_def (m L : ℝ) :
    nagWilsonPTilde m L = Matrix.vecMulVec (nagWilsonVec m L) (nagWilsonVec m L) := rfl

/-- Symmetry of `nagWilsonPTilde m L`. -/
theorem isSymm_nagWilsonPTilde (m L : ℝ) : (nagWilsonPTilde m L).IsSymm := by
  ext i j; simp [nagWilsonPTilde, Matrix.vecMulVec_apply, mul_comm]

/-- Global positive semidefiniteness `0 ≤ nagWilsonPTilde m L` in `MatrixOrder`. -/
theorem nagWilsonPTilde_nonneg (m L : ℝ) : 0 ≤ nagWilsonPTilde m L := by
  rw [Matrix.nonneg_iff_posSemidef]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · exact Matrix.isHermitian_iff_isSymm.mpr (isSymm_nagWilsonPTilde m L)
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, nagWilsonPTilde,
      Matrix.vecMulVec_apply]
    rw [show z 0 * (nagWilsonVec m L 0 * nagWilsonVec m L 0 * z 0 +
          nagWilsonVec m L 0 * nagWilsonVec m L 1 * z 1) +
        z 1 * (nagWilsonVec m L 1 * nagWilsonVec m L 0 * z 0 +
          nagWilsonVec m L 1 * nagWilsonVec m L 1 * z 1) =
        (nagWilsonVec m L 0 * z 0 + nagWilsonVec m L 1 * z 1) ^ 2 by ring]
    exact sq_nonneg _

/-- Rank-one `3 × 3` symmetric template `[[-1, 1, 0], [1, -1, 0], [0, 0, 0]]` appearing on the
left-hand side of the reduced LMI under the Wilson–Recht–Jordan parameters. -/
def nagWilsonNullTemplate : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-1, 1, 0], ![1, -1, 0], ![0, 0, 0]]

theorem nagWilsonNullTemplate_def :
    nagWilsonNullTemplate = Matrix.of ![![-1, 1, 0], ![1, -1, 0], ![0, 0, 0]] := rfl

/-- Negative semidefiniteness `nagWilsonNullTemplate ≤ 0` in `MatrixOrder`. -/
theorem nagWilsonNullTemplate_nonpos : nagWilsonNullTemplate ≤ 0 := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [nagWilsonNullTemplate]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, nagWilsonNullTemplate,
      Matrix.sub_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [show z 0 * ((0 - -1) * z 0 + (0 - 1) * z 1 + (0 - 0) * z 2) +
        z 1 * ((0 - 1) * z 0 + (0 - -1) * z 1 + (0 - 0) * z 2) +
        z 2 * ((0 - 0) * z 0 + (0 - 0) * z 1 + (0 - 0) * z 2) =
        (z 0 - z 1) ^ 2 by ring]
    exact sq_nonneg _

private lemma nagWilsonPTilde_eq_of_sqrt_ratio {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    let s := Real.sqrt (L / m)
    nagWilsonPTilde m L =
      (m / 2 : ℝ) • Matrix.of ![![s ^ 2, s * (1 - s)], ![s * (1 - s), (1 - s) ^ 2]] := by
  dsimp only
  set s := Real.sqrt (L / m)
  have hL : 0 < L := hm.trans_le hmL
  have hs_sq : s ^ 2 = L / m := Real.sq_sqrt (div_nonneg hL.le hm.le)
  have hL_eq : L = m * s ^ 2 := by rw [hs_sq]; field_simp [hm.ne']
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hsqrtL2 : Real.sqrt (L / 2) = s * Real.sqrt (m / 2) := by
    rw [hL_eq, show m * s ^ 2 / 2 = s ^ 2 * (m / 2) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_nonneg]
  have hsqrtm2_sq : Real.sqrt (m / 2) * Real.sqrt (m / 2) = m / 2 :=
    Real.mul_self_sqrt (by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, nagWilsonPTilde_def, Matrix.vecMulVec_apply,
      nagWilsonVec_zero, nagWilsonVec_one, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, hsqrtL2]
  · calc (s * Real.sqrt (m / 2)) * (s * Real.sqrt (m / 2))
        = s ^ 2 * (Real.sqrt (m / 2) * Real.sqrt (m / 2)) := by ring
      _ = m / 2 * s ^ 2 := by rw [hsqrtm2_sq]; ring
  · calc (s * Real.sqrt (m / 2)) * (Real.sqrt (m / 2) - s * Real.sqrt (m / 2))
        = s * (1 - s) * (Real.sqrt (m / 2) * Real.sqrt (m / 2)) := by ring
      _ = m / 2 * (s * (1 - s)) := by rw [hsqrtm2_sq]; ring
  · calc (Real.sqrt (m / 2) - s * Real.sqrt (m / 2)) * (s * Real.sqrt (m / 2))
        = s * (1 - s) * (Real.sqrt (m / 2) * Real.sqrt (m / 2)) := by ring
      _ = m / 2 * (s * (1 - s)) := by rw [hsqrtm2_sq]; ring
  · calc (Real.sqrt (m / 2) - s * Real.sqrt (m / 2)) *
          (Real.sqrt (m / 2) - s * Real.sqrt (m / 2))
        = (1 - s) ^ 2 * (Real.sqrt (m / 2) * Real.sqrt (m / 2)) := by ring
      _ = m / 2 * (1 - s) ^ 2 := by rw [hsqrtm2_sq]; ring

private lemma reducedDiscreteLMI3_nagATilde_nagBTilde (α β : ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ) :
    reducedDiscreteLMI3 (nagATilde β) (nagBTilde α) P ρ =
      Matrix.of
        ![![(1 + β) ^ 2 * P 0 0 + (1 + β) * (P 0 1 + P 1 0) + P 1 1 - ρ ^ 2 * P 0 0,
            -β * (1 + β) * P 0 0 - β * P 1 0 - ρ ^ 2 * P 0 1,
            -α * ((1 + β) * P 0 0 + P 1 0)],
          ![-β * (1 + β) * P 0 0 - β * P 0 1 - ρ ^ 2 * P 1 0,
            β ^ 2 * P 0 0 - ρ ^ 2 * P 1 1,
            α * β * P 0 0],
          ![-α * ((1 + β) * P 0 0 + P 0 1),
            α * β * P 0 0,
            α ^ 2 * P 0 0]] := by
  rw [reducedDiscreteLMI3_def, discreteLMIBlock_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nagATilde, nagBTilde, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Exact `3 × 3` algebraic LMI identity for Nesterov's accelerated method under `α = 1 / L`,
`β = (√κ - 1) / (√κ + 1)`, `ρ = √(1 - √(m / L))`, and `nagWilsonPTilde m L` (`κ = L / m`). -/
theorem nagWilson_lmi_eq {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    let κ := L / m
    let α := 1 / L
    let β := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    let ρ := Real.sqrt (1 - Real.sqrt (m / L))
    reducedDiscreteLMI3 (nagATilde β) (nagBTilde α) (nagWilsonPTilde m L) ρ -
        nagXTilde m L α β ρ =
      (m * (Real.sqrt κ - 1) ^ 3 / (2 * (κ + Real.sqrt κ))) • nagWilsonNullTemplate := by
  dsimp only
  set s := Real.sqrt (L / m) with hs_def
  have hL : 0 < L := hm.trans_le hmL
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr ((one_le_div hm).mpr hmL)
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  have hs_add_pos : 0 < s + 1 := by linarith
  have hs_sq : L / m = s ^ 2 := (Real.sq_sqrt (div_nonneg hL.le hm.le)).symm
  have hL_eq : L = m * s ^ 2 := by rw [← hs_sq]; field_simp [hm.ne']
  have hsqrt_inv : Real.sqrt (m / L) = 1 / s := by
    rw [show m / L = (L / m)⁻¹ by rw [inv_div], Real.sqrt_inv, ← hs_def, one_div]
  have hρ_nonneg : 0 ≤ 1 - Real.sqrt (m / L) := by
    rw [hsqrt_inv, sub_nonneg, div_le_one hs_pos]
    exact hs1
  have hρ_sq : Real.sqrt (1 - Real.sqrt (m / L)) ^ 2 = 1 - 1 / s := by
    rw [Real.sq_sqrt hρ_nonneg, hsqrt_inv]
  have hP := nagWilsonPTilde_eq_of_sqrt_ratio hm hmL
  dsimp only at hP
  rw [← hs_def] at hP
  rw [reducedDiscreteLMI3_nagATilde_nagBTilde, nagXTilde_eq_explicit, hP, hρ_sq, hs_sq, hL_eq]
  clear_value s
  clear hs_def hs_sq hL_eq hsqrt_inv hρ_nonneg hρ_sq hP
  have hm_ne : m ≠ 0 := hm.ne'
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs1_ne : s + 1 ≠ 0 := hs_add_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nagWilsonNullTemplate, smul_eq_mul] <;>
    field_simp <;>
    ring

/-- Negative semidefiniteness of the `3 × 3` Nesterov LMI under the Wilson–Recht–Jordan parameters
for any `0 < m ≤ L`. -/
theorem nagWilson_lmi_nonpos {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    let κ := L / m
    let α := 1 / L
    let β := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    let ρ := Real.sqrt (1 - Real.sqrt (m / L))
    reducedDiscreteLMI3 (nagATilde β) (nagBTilde α) (nagWilsonPTilde m L) ρ -
      nagXTilde m L α β ρ ≤ 0 := by
  dsimp only
  rw [nagWilson_lmi_eq hm hmL]
  set κ := L / m
  have hκ1 : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr ((one_le_div hm).mpr hmL)
  have hκ0 : 0 < κ := div_pos (hm.trans_le hmL) hm
  have hcoeff : 0 ≤ m * (Real.sqrt κ - 1) ^ 3 / (2 * (κ + Real.sqrt κ)) := by
    have hsub : 0 ≤ Real.sqrt κ - 1 := sub_nonneg.mpr hκ1
    have hden : 0 < 2 * (κ + Real.sqrt κ) := by linarith
    exact div_nonneg (mul_nonneg hm.le (pow_nonneg hsub 3)) hden.le
  rw [Matrix.le_iff]
  have hpsd : (0 - nagWilsonNullTemplate).PosSemidef :=
    Matrix.le_iff.mp nagWilsonNullTemplate_nonpos
  have hsmul : 0 - (m * (Real.sqrt κ - 1) ^ 3 / (2 * (κ + Real.sqrt κ))) • nagWilsonNullTemplate =
      (m * (Real.sqrt κ - 1) ^ 3 / (2 * (κ + Real.sqrt κ))) • (0 - nagWilsonNullTemplate) := by
    ext i j; simp
  rw [hsmul]
  exact hpsd.smul hcoeff

/-- End-to-end accelerated linear convergence rate `1 - √(m / L)` for Nesterov's constant-step
method (`α = 1 / L`, `β = (√(L / m) - 1) / (√(L / m) + 1)`) on any `m`-strongly convex,
`L`-smooth function (`0 < m ≤ L`) at its stationary point `gradient f xStar = 0`. -/
theorem nesterov_accelerated_linear_rate {p : ℕ} {m L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hm : 0 < m) (hmL : m ≤ L) (hf_sc : StrongConvexOn Set.univ m f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hxStar : gradient f xStar = 0)
    (hnag : IsNesterovTrajectory (1 / L)
      ((Real.sqrt (L / m) - 1) / (Real.sqrt (L / m) + 1)) (gradient f) x) :
    ∀ k : ℕ, 0 ≤ f (x k) - f xStar ∧
      f (x k) - f xStar ≤
        (1 - Real.sqrt (m / L)) ^ k * nagLyapunov (nagWilsonPTilde m L) f xStar x 0 := by
  have hL : 0 < L := hm.trans_le hmL
  have hratio_le : Real.sqrt (m / L) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hL).mpr hmL)
  have hsub_nn : 0 ≤ 1 - Real.sqrt (m / L) := sub_nonneg.mpr hratio_le
  set ρ := Real.sqrt (1 - Real.sqrt (m / L))
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self 1 (Real.sqrt_nonneg _))
  have hconv := nag_lyapunov_convergence hm.le hf_sc hf_sm hxStar hnag hρ0 hρ1
    (nagWilsonPTilde_nonneg m L) (nagWilson_lmi_nonpos hm hmL)
  intro k
  obtain ⟨hnn, hub⟩ := hconv.2.2 k
  refine ⟨hnn, ?_⟩
  rwa [pow_mul, Real.sq_sqrt hsub_nn] at hub

/-- Variant of `nesterov_accelerated_linear_rate` on a nontrivial Euclidean space (`0 < p`),
deducing `m ≤ L` automatically from `StrongConvexOn` and `HasLipschitzGrad`. -/
theorem nesterov_accelerated_linear_rate_of_nontrivial {p : ℕ}
    [Nontrivial (EuclideanSpace ℝ (Fin p))] {m L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hm : 0 < m) (hf_sc : StrongConvexOn Set.univ m f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hxStar : gradient f xStar = 0)
    (hnag : IsNesterovTrajectory (1 / L)
      ((Real.sqrt (L / m) - 1) / (Real.sqrt (L / m) + 1)) (gradient f) x) :
    ∀ k : ℕ, 0 ≤ f (x k) - f xStar ∧
      f (x k) - f xStar ≤
        (1 - Real.sqrt (m / L)) ^ k * nagLyapunov (nagWilsonPTilde m L) f xStar x 0 :=
  nesterov_accelerated_linear_rate hm (hf_sc.le_of_hasLipschitzGrad hf_sm) hf_sc hf_sm hxStar hnag

end NesterovLyapunovAndCertificate

/-! ### General Accelerated Momentum Method, Heavy-Ball Specialization, and Lemma 5 -/

section GeneralAcceleratedMethod

/-- General gradient-extrapolation point `y_k = (1 + η) • x_k - η • x_{k - 1}` for a two-step
sequence `x : ℤ → EuclideanSpace ℝ (Fin p)` indexed at `k : ℕ`. -/
def gamExtrapolation {p : ℕ} (η : ℝ) (x : ℤ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    EuclideanSpace ℝ (Fin p) :=
  (1 + η) • x k - η • x ((k : ℤ) - 1)

theorem gamExtrapolation_def {p : ℕ} (η : ℝ) (x : ℤ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    gamExtrapolation η x k = (1 + η) • x k - η • x ((k : ℤ) - 1) := rfl

@[simp, grind =]
theorem gamExtrapolation_eq_nagExtrapolation {p : ℕ} (η : ℝ)
    (x : ℤ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    gamExtrapolation η x k = nagExtrapolation η x k := rfl

/-- Zero extrapolation parameter `η = 0` yields `gamExtrapolation 0 x k = x k`. -/
@[grind =]
theorem gamExtrapolation_zero {p : ℕ} (x : ℤ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    gamExtrapolation 0 x k = x k := by
  rw [gamExtrapolation_def]
  simp

/-- Predicate asserting that `x : ℤ → EuclideanSpace ℝ (Fin p)` satisfies the general
three-parameter accelerated recursion `x_{k + 1} = (1 + β) x_k - β x_{k - 1} - α • g(y_k)` with
`y_k = (1 + η) x_k - η x_{k - 1}` for every `k : ℕ`. -/
def IsGeneralAcceleratedTrajectory {p : ℕ} (α β η : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : ℤ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ k : ℕ, x ((k : ℤ) + 1) =
    (1 + β) • x k - β • x ((k : ℤ) - 1) - α • g (gamExtrapolation η x k)

theorem isGeneralAcceleratedTrajectory_def {p : ℕ} (α β η : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : ℤ → EuclideanSpace ℝ (Fin p)) :
    IsGeneralAcceleratedTrajectory α β η g x =
      (∀ k : ℕ, x ((k : ℤ) + 1) =
        (1 + β) • x k - β • x ((k : ℤ) - 1) - α • g (gamExtrapolation η x k)) := rfl

@[simp, grind =]
theorem isGeneralAcceleratedTrajectory_iff {p : ℕ} {α β η : ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x : ℤ → EuclideanSpace ℝ (Fin p)} :
    IsGeneralAcceleratedTrajectory α β η g x ↔
      ∀ k : ℕ, x ((k : ℤ) + 1) =
        (1 + β) • x k - β • x ((k : ℤ) - 1) - α • g (gamExtrapolation η x k) := Iff.rfl

/-- Auxiliary coupled state-pair recursion `(x_{k - 1}, x_k)` for the general accelerated method. -/
def gamStepPair {p : ℕ} (α β η : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xNegOne xZero : EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)
  | 0 => (xNegOne, xZero)
  | k + 1 =>
    let prev := gamStepPair α β η g xNegOne xZero k
    let y := (1 + η) • prev.2 - η • prev.1
    (prev.2, (1 + β) • prev.2 - β • prev.1 - α • g y)

/-- Canonical two-step general accelerated trajectory on `ℤ` generated from arbitrary initial
states `x_{-1} = xNegOne` and `x_0 = xZero`. -/
def generalAcceleratedTrajectory {p : ℕ} (α β η : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xNegOne xZero : EuclideanSpace ℝ (Fin p)) : ℤ → EuclideanSpace ℝ (Fin p)
  | Int.ofNat k => (gamStepPair α β η g xNegOne xZero k).2
  | Int.negSucc _ => xNegOne

@[simp, grind =]
theorem generalAcceleratedTrajectory_neg_one {p : ℕ} (α β η : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xNegOne xZero : EuclideanSpace ℝ (Fin p)) :
    generalAcceleratedTrajectory α β η g xNegOne xZero (-1) = xNegOne := rfl

@[simp, grind =]
theorem generalAcceleratedTrajectory_zero {p : ℕ} (α β η : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xNegOne xZero : EuclideanSpace ℝ (Fin p)) :
    generalAcceleratedTrajectory α β η g xNegOne xZero 0 = xZero := by
  change (gamStepPair α β η g xNegOne xZero 0).2 = xZero
  rfl

private lemma generalAcceleratedTrajectory_ofNat {p : ℕ} (α β η : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xNegOne xZero : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    generalAcceleratedTrajectory α β η g xNegOne xZero (k : ℤ) =
      (gamStepPair α β η g xNegOne xZero k).2 := rfl

private lemma generalAcceleratedTrajectory_sub_one {p : ℕ} (α β η : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xNegOne xZero : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    generalAcceleratedTrajectory α β η g xNegOne xZero ((k : ℤ) - 1) =
      (gamStepPair α β η g xNegOne xZero k).1 := by
  cases k with
  | zero => rfl
  | succ n =>
    have hidx : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
    rw [hidx, generalAcceleratedTrajectory_ofNat]
    rfl

/-- `generalAcceleratedTrajectory α β η g xNegOne xZero` satisfies
`IsGeneralAcceleratedTrajectory α β η g` for every initial pair `(xNegOne, xZero)`. -/
theorem isGeneralAcceleratedTrajectory_generalAcceleratedTrajectory {p : ℕ} (α β η : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xNegOne xZero : EuclideanSpace ℝ (Fin p)) :
    IsGeneralAcceleratedTrajectory α β η g
      (generalAcceleratedTrajectory α β η g xNegOne xZero) := by
  intro k
  have hsucc : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by omega
  rw [hsucc, gamExtrapolation_def, generalAcceleratedTrajectory_ofNat _ _ _ _ _ _ (k + 1),
    generalAcceleratedTrajectory_ofNat _ _ _ _ _ _ k, generalAcceleratedTrajectory_sub_one]
  rfl

/-- Setting `η = β` in `IsGeneralAcceleratedTrajectory` recovers `IsNesterovTrajectory`. -/
@[grind =]
theorem isGeneralAcceleratedTrajectory_iff_isNesterovTrajectory {p : ℕ} (α β : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : ℤ → EuclideanSpace ℝ (Fin p)) :
    IsGeneralAcceleratedTrajectory α β β g x ↔ IsNesterovTrajectory α β g x := by
  rfl

/-- Polyak's Heavy-Ball method obtained as the `η = 0` specialization (`y_k = x_k`) of
`IsGeneralAcceleratedTrajectory`. -/
def IsHeavyBallTrajectory {p : ℕ} (α β : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : ℤ → EuclideanSpace ℝ (Fin p)) : Prop :=
  IsGeneralAcceleratedTrajectory α β 0 g x

theorem isHeavyBallTrajectory_def {p : ℕ} (α β : ℝ)
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : ℤ → EuclideanSpace ℝ (Fin p)) :
    IsHeavyBallTrajectory α β g x = IsGeneralAcceleratedTrajectory α β 0 g x := rfl

/-- Explicit recursion characterization `x_{k + 1} = (1 + β) x_k - β x_{k - 1} - α • g(x_k)` for
Polyak's Heavy-Ball method (`η = 0`). -/
@[simp, grind =]
theorem isHeavyBallTrajectory_iff {p : ℕ} {α β : ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x : ℤ → EuclideanSpace ℝ (Fin p)} :
    IsHeavyBallTrajectory α β g x ↔
      ∀ k : ℕ, x ((k : ℤ) + 1) = (1 + β) • x k - β • x ((k : ℤ) - 1) - α • g (x k) := by
  simp [IsHeavyBallTrajectory, IsGeneralAcceleratedTrajectory]

/-- LTI state-space realization of the general accelerated method with `A = nagATilde β ⊗ₖ 1`,
`B = nagBTilde α ⊗ₖ 1`, state `ξ_k = [x_k - xStar; x_{k - 1} - xStar]`, and input
`w_k = [g(y_k)]` where `y_k = gamExtrapolation η x k`. -/
theorem isLTITrajectory_gam {p : ℕ} {α β η : ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hgam : IsGeneralAcceleratedTrajectory α β η g x) (xStar : EuclideanSpace ℝ (Fin p)) :
    IsLTITrajectory (nagATilde β ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
      (nagBTilde α ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
      (fun k ↦ stackTwo (x k - xStar) (x ((k : ℤ) - 1) - xStar))
      (fun k ↦ stackOne (g (gamExtrapolation η x k))) := by
  intro k
  dsimp only
  have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
  rw [hcast1, add_sub_cancel_right, hgam k, stackTwo_def, stackTwo_def, stackOne_def,
    kronecker_one_mulVec_stackVec, kronecker_one_mulVec_stackVec, ← stackVec_add]
  refine stackVec_ext_iff.mpr ?_
  ext i r
  fin_cases i
  · simp [nagATilde, nagBTilde, Fin.sum_univ_two, smul_eq_mul]
    ring
  · simp [nagATilde, nagBTilde, Fin.sum_univ_two]

/-- Smoothness-coupling `3 × 3` matrix `X̃₁` with `δ = β - η` bounding `f(y_k) - f(x_{k + 1})`. -/
noncomputable def gamX1Tilde (L α β η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let δ := β - η
  (1 / 2 : ℝ) • Matrix.of
    ![![-L * δ ^ 2, L * δ ^ 2, -(1 - L * α) * δ],
      ![L * δ ^ 2, -L * δ ^ 2, (1 - L * α) * δ],
      ![-(1 - L * α) * δ, (1 - L * α) * δ, α * (2 - L * α)]]

theorem gamX1Tilde_def (L α β η : ℝ) :
    gamX1Tilde L α β η =
      (1 / 2 : ℝ) • Matrix.of
        ![![-L * (β - η) ^ 2, L * (β - η) ^ 2, -(1 - L * α) * (β - η)],
          ![L * (β - η) ^ 2, -L * (β - η) ^ 2, (1 - L * α) * (β - η)],
          ![-(1 - L * α) * (β - η), (1 - L * α) * (β - η), α * (2 - L * α)]] := rfl

/-- Symmetry of `gamX1Tilde L α β η`. -/
theorem isSymm_gamX1Tilde (L α β η : ℝ) : (gamX1Tilde L α β η).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamX1Tilde]

/-- Strong-convexity `3 × 3` matrix `X̃₂` bounding `f(x_k) - f(y_k)`. -/
noncomputable def gamX2Tilde (m η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • Matrix.of
    ![![η ^ 2 * m, -(η ^ 2 * m), -η],
      ![-(η ^ 2 * m), η ^ 2 * m, η],
      ![-η, η, 0]]

theorem gamX2Tilde_def (m η : ℝ) :
    gamX2Tilde m η =
      (1 / 2 : ℝ) • Matrix.of
        ![![η ^ 2 * m, -(η ^ 2 * m), -η],
          ![-(η ^ 2 * m), η ^ 2 * m, η],
          ![-η, η, 0]] := rfl

/-- Symmetry of `gamX2Tilde m η`. -/
theorem isSymm_gamX2Tilde (m η : ℝ) : (gamX2Tilde m η).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamX2Tilde]

/-- Minimizer-anchored strong-convexity `3 × 3` matrix `X̃₃` bounding `f(xStar) - f(y_k)`. -/
noncomputable def gamX3Tilde (m η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • Matrix.of
    ![![(1 + η) ^ 2 * m, -η * (1 + η) * m, -(1 + η)],
      ![-η * (1 + η) * m, η ^ 2 * m, η],
      ![-(1 + η), η, 0]]

theorem gamX3Tilde_def (m η : ℝ) :
    gamX3Tilde m η =
      (1 / 2 : ℝ) • Matrix.of
        ![![(1 + η) ^ 2 * m, -η * (1 + η) * m, -(1 + η)],
          ![-η * (1 + η) * m, η ^ 2 * m, η],
          ![-(1 + η), η, 0]] := rfl

/-- Symmetry of `gamX3Tilde m η`. -/
theorem isSymm_gamX3Tilde (m η : ℝ) : (gamX3Tilde m η).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamX3Tilde]

/-- Weighted `3 × 3` supply matrix `X̃ = X̃₁ + ρ² X̃₂ + (1 - ρ²) X̃₃` for the general accelerated
method. -/
noncomputable def gamXTilde (m L α β η ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  gamX1Tilde L α β η + (ρ ^ 2) • gamX2Tilde m η + (1 - ρ ^ 2) • gamX3Tilde m η

theorem gamXTilde_def (m L α β η ρ : ℝ) :
    gamXTilde m L α β η ρ =
      gamX1Tilde L α β η + (ρ ^ 2) • gamX2Tilde m η + (1 - ρ ^ 2) • gamX3Tilde m η := rfl

/-- Symmetry of `gamXTilde m L α β η ρ`. -/
theorem isSymm_gamXTilde (m L α β η ρ : ℝ) : (gamXTilde m L α β η ρ).IsSymm :=
  ((isSymm_gamX1Tilde L α β η).add ((isSymm_gamX2Tilde m η).smul (ρ ^ 2))).add
    ((isSymm_gamX3Tilde m η).smul (1 - ρ ^ 2))

/-- Consistency of `gamX1Tilde + gamX2Tilde` with `nagX1Tilde` at `η = β`. -/
@[simp]
theorem gamX1Tilde_add_gamX2Tilde_self (m L α β : ℝ) :
    gamX1Tilde L α β β + gamX2Tilde m β = nagX1Tilde m L α β := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamX1Tilde, gamX2Tilde, nagX1Tilde]

/-- Consistency of `gamX1Tilde + gamX3Tilde` with `nagX2Tilde` at `η = β`. -/
@[simp]
theorem gamX1Tilde_add_gamX3Tilde_self (m L α β : ℝ) :
    gamX1Tilde L α β β + gamX3Tilde m β = nagX2Tilde m L α β := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamX1Tilde, gamX3Tilde, nagX2Tilde]

/-- Consistency of `gamXTilde` with `nagXTilde` at `η = β`. -/
@[simp]
theorem gamXTilde_self_eq_nagXTilde (m L α β ρ : ℝ) :
    gamXTilde m L α β β ρ = nagXTilde m L α β ρ := by
  ext i j
  simp only [gamXTilde_def, nagXTilde_def, ← gamX1Tilde_add_gamX2Tilde_self m L α β,
    ← gamX1Tilde_add_gamX3Tilde_self m L α β, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Lifted block supply matrix `(gamXTilde m L α β η ρ ⊗ₖ 1)` reindexed onto
`(Fin 2 × Fin p) ⊕ (Fin 1 × Fin p)` via `blockTwoOneProdEquiv p`. -/
noncomputable def gamSupplyMatrix (p : ℕ) (m L α β η ρ : ℝ) :
    Matrix ((Fin 2 × Fin p) ⊕ (Fin 1 × Fin p)) ((Fin 2 × Fin p) ⊕ (Fin 1 × Fin p)) ℝ :=
  (gamXTilde m L α β η ρ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
    (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p)

theorem gamSupplyMatrix_def (p : ℕ) (m L α β η ρ : ℝ) :
    gamSupplyMatrix p m L α β η ρ =
      (gamXTilde m L α β η ρ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p) := rfl

private lemma gam_smoothness_step_bound {p : ℕ} {L α β η : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hgam : IsGeneralAcceleratedTrajectory α β η (gradient f) x)
    (xStar : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let z := stackThree (x k - xStar) (x ((k : ℤ) - 1) - xStar)
      (gradient f (gamExtrapolation η x k))
    dotProduct z ((gamX1Tilde L α β η ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ z) ≤
      f (gamExtrapolation η x k) - f (x ((k : ℤ) + 1)) := by
  dsimp only
  set u₀ := x k - xStar
  set u₁ := x ((k : ℤ) - 1) - xStar
  set y := gamExtrapolation η x k
  set g := gradient f y
  set δ := β - η
  have hsm := smoothness_lower_bound hf_sm (x ((k : ℤ) + 1)) y
  have hdiff : y - x ((k : ℤ) + 1) = ((-δ) • u₀ + δ • u₁) + α • g := by
    rw [hgam k]
    dsimp only [y, u₀, u₁, δ, g]
    rw [gamExtrapolation_def]
    module
  have hin : ⟪g, y - x ((k : ℤ) + 1)⟫_ℝ = -δ * ⟪u₀, g⟫_ℝ + δ * ⟪u₁, g⟫_ℝ + α * ‖g‖ ^ 2 := by
    rw [hdiff, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm g u₀,
      real_inner_comm g u₁]
  have hnsq_u : ‖(-δ) • u₀ + δ • u₁‖ ^ 2 =
      δ ^ 2 * ‖u₀‖ ^ 2 - 2 * δ ^ 2 * ⟪u₀, u₁⟫_ℝ + δ ^ 2 * ‖u₁‖ ^ 2 := by
    rw [norm_sq_linear_comb]
    ring
  have hnsq : ‖y - x ((k : ℤ) + 1)‖ ^ 2 =
      δ ^ 2 * ‖u₀‖ ^ 2 - 2 * δ ^ 2 * ⟪u₀, u₁⟫_ℝ + δ ^ 2 * ‖u₁‖ ^ 2 +
        2 * α * (-δ * ⟪u₀, g⟫_ℝ + δ * ⟪u₁, g⟫_ℝ) + α ^ 2 * ‖g‖ ^ 2 := by
    rw [hdiff, norm_add_sq_real, hnsq_u, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right]
    ring
  rw [dotProduct_stackThree_kronecker_one]
  simp only [gamX1Tilde, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  change (1 / 2 * (-L * δ ^ 2)) * ‖u₀‖ ^ 2 + (1 / 2 * (-L * δ ^ 2)) * ‖u₁‖ ^ 2 +
      (1 / 2 * (α * (2 - L * α))) * ‖g‖ ^ 2 +
      (1 / 2 * (L * δ ^ 2) + 1 / 2 * (L * δ ^ 2)) * ⟪u₀, u₁⟫_ℝ +
      (1 / 2 * (-(1 - L * α) * δ) + 1 / 2 * (-(1 - L * α) * δ)) * ⟪u₀, g⟫_ℝ +
      (1 / 2 * ((1 - L * α) * δ) + 1 / 2 * ((1 - L * α) * δ)) * ⟪u₁, g⟫_ℝ ≤
    f y - f (x ((k : ℤ) + 1))
  rw [hin, hnsq] at hsm
  linarith

private lemma gam_strong_convexity_xk_bound {p : ℕ} {m L η : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hf_sc : StrongConvexOn Set.univ m f) (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (xStar : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let z := stackThree (x k - xStar) (x ((k : ℤ) - 1) - xStar)
      (gradient f (gamExtrapolation η x k))
    dotProduct z ((gamX2Tilde m η ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ z) ≤
      f (x k) - f (gamExtrapolation η x k) := by
  dsimp only
  set u₀ := x k - xStar
  set u₁ := x ((k : ℤ) - 1) - xStar
  set y := gamExtrapolation η x k
  set g := gradient f y
  have hsc := strong_convexity_lower_bound_of_hasLipschitzGrad hf_sc hf_sm (x k) y
  have hdiff : x k - y = (-η) • u₀ + η • u₁ := by
    dsimp only [y, u₀, u₁]
    rw [gamExtrapolation_def]
    module
  have hin : ⟪g, x k - y⟫_ℝ = -η * ⟪u₀, g⟫_ℝ + η * ⟪u₁, g⟫_ℝ := by
    rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm g u₀, real_inner_comm g u₁]
  have hnsq : ‖x k - y‖ ^ 2 = η ^ 2 * ‖u₀‖ ^ 2 - 2 * η ^ 2 * ⟪u₀, u₁⟫_ℝ + η ^ 2 * ‖u₁‖ ^ 2 := by
    rw [hdiff, norm_sq_linear_comb]
    ring
  rw [dotProduct_stackThree_kronecker_one]
  simp only [gamX2Tilde, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  rw [hin, hnsq] at hsc
  linarith

private lemma gam_strong_convexity_xStar_bound {p : ℕ} {m L η : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hf_sc : StrongConvexOn Set.univ m f) (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (xStar : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let z := stackThree (x k - xStar) (x ((k : ℤ) - 1) - xStar)
      (gradient f (gamExtrapolation η x k))
    dotProduct z ((gamX3Tilde m η ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ z) ≤
      f xStar - f (gamExtrapolation η x k) := by
  dsimp only
  set u₀ := x k - xStar
  set u₁ := x ((k : ℤ) - 1) - xStar
  set y := gamExtrapolation η x k
  set g := gradient f y
  have hsc := strong_convexity_lower_bound_of_hasLipschitzGrad hf_sc hf_sm xStar y
  have hdiff : xStar - y = (-(1 + η)) • u₀ + η • u₁ := by
    dsimp only [y, u₀, u₁]
    rw [gamExtrapolation_def]
    module
  have hin : ⟪g, xStar - y⟫_ℝ = -(1 + η) * ⟪u₀, g⟫_ℝ + η * ⟪u₁, g⟫_ℝ := by
    rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm g u₀, real_inner_comm g u₁]
  have hnsq : ‖xStar - y‖ ^ 2 =
      (1 + η) ^ 2 * ‖u₀‖ ^ 2 - 2 * η * (1 + η) * ⟪u₀, u₁⟫_ℝ + η ^ 2 * ‖u₁‖ ^ 2 := by
    rw [hdiff, norm_sq_linear_comb]
    ring
  rw [dotProduct_stackThree_kronecker_one]
  simp only [gamX3Tilde, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  rw [hin, hnsq] at hsc
  linarith

/-- First quadratic supply bound for the general accelerated method: the
`(gamX1Tilde L α β η + gamX2Tilde m η)` form is at most `f(x_k) - f(x_{k + 1})`. -/
theorem gam_supply_bound_one {p : ℕ} {m L α β η : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hf_sc : StrongConvexOn Set.univ m f) (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hgam : IsGeneralAcceleratedTrajectory α β η (gradient f) x)
    (xStar : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let z := stackThree (x k - xStar) (x ((k : ℤ) - 1) - xStar)
      (gradient f (gamExtrapolation η x k))
    dotProduct z (((gamX1Tilde L α β η + gamX2Tilde m η) ⊗ₖ
      (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ z) ≤ f (x k) - f (x ((k : ℤ) + 1)) := by
  dsimp only
  have h1 := gam_smoothness_step_bound hf_sm hgam xStar k
  have h2 := gam_strong_convexity_xk_bound hf_sc hf_sm (x := x) (η := η) xStar k
  have hadd : ((gamX1Tilde L α β η + gamX2Tilde m η) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) =
      (gamX1Tilde L α β η ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
        (gamX2Tilde m η ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) := by
    ext ⟨i, r⟩ ⟨j, s⟩; simp [add_mul]
  rw [hadd, add_mulVec, dotProduct_add]
  linarith

/-- Second quadratic supply bound for the general accelerated method: the
`(gamX1Tilde L α β η + gamX3Tilde m η)` form is at most `f(xStar) - f(x_{k + 1})`. -/
theorem gam_supply_bound_two {p : ℕ} {m L α β η : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hf_sc : StrongConvexOn Set.univ m f) (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hgam : IsGeneralAcceleratedTrajectory α β η (gradient f) x)
    (xStar : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let z := stackThree (x k - xStar) (x ((k : ℤ) - 1) - xStar)
      (gradient f (gamExtrapolation η x k))
    dotProduct z (((gamX1Tilde L α β η + gamX3Tilde m η) ⊗ₖ
      (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ z) ≤ f xStar - f (x ((k : ℤ) + 1)) := by
  dsimp only
  have h1 := gam_smoothness_step_bound hf_sm hgam xStar k
  have h3 := gam_strong_convexity_xStar_bound hf_sc hf_sm (x := x) (η := η) xStar k
  have hadd : ((gamX1Tilde L α β η + gamX3Tilde m η) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) =
      (gamX1Tilde L α β η ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
        (gamX3Tilde m η ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) := by
    ext ⟨i, r⟩ ⟨j, s⟩; simp [add_mul]
  rw [hadd, add_mulVec, dotProduct_add]
  linarith

/-- Weighted energy-coupled supply-rate bound for the general accelerated method: whenever
`ρ ^ 2 ≤ 1`, `quadraticSupplyRate (gamSupplyMatrix p m L α β η ρ) ξ_k w_k` is at most
`ρ ^ 2 * (f (x k) - f xStar) - (f (x ((k : ℤ) + 1)) - f xStar)`. -/
theorem gam_supply_rate_le {p : ℕ} {m L α β η ρ : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hf_sc : StrongConvexOn Set.univ m f) (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hgam : IsGeneralAcceleratedTrajectory α β η (gradient f) x) (hρ : ρ ^ 2 ≤ 1)
    (xStar : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    quadraticSupplyRate (gamSupplyMatrix p m L α β η ρ)
      (stackTwo (x k - xStar) (x ((k : ℤ) - 1) - xStar))
      (stackOne (gradient f (gamExtrapolation η x k))) ≤
      ρ ^ 2 * (f (x k) - f xStar) - (f (x ((k : ℤ) + 1)) - f xStar) := by
  set u₀ := x k - xStar
  set u₁ := x ((k : ℤ) - 1) - xStar
  set g := gradient f (gamExtrapolation η x k)
  set z := stackThree u₀ u₁ g
  have hb1 := gam_supply_bound_one hf_sc hf_sm hgam xStar k
  have hb2 := gam_supply_bound_two hf_sc hf_sm hgam xStar k
  have hdecomp : gamXTilde m L α β η ρ =
      (ρ ^ 2) • (gamX1Tilde L α β η + gamX2Tilde m η) +
        (1 - ρ ^ 2) • (gamX1Tilde L α β η + gamX3Tilde m η) := by
    ext i j; simp [gamXTilde, smul_eq_mul]; ring
  have hquad : quadraticSupplyRate (gamSupplyMatrix p m L α β η ρ) (stackTwo u₀ u₁) (stackOne g) =
      ρ ^ 2 * dotProduct z (((gamX1Tilde L α β η + gamX2Tilde m η) ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ z) +
      (1 - ρ ^ 2) * dotProduct z (((gamX1Tilde L α β η + gamX3Tilde m η) ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ z) := by
    rw [gamSupplyMatrix_def, quadraticSupplyRate_submatrix_blockTwoOne, hdecomp]
    have hlin : (((ρ ^ 2) • (gamX1Tilde L α β η + gamX2Tilde m η) +
          (1 - ρ ^ 2) • (gamX1Tilde L α β η + gamX3Tilde m η)) ⊗ₖ
          (1 : Matrix (Fin p) (Fin p) ℝ)) =
        (ρ ^ 2) • ((gamX1Tilde L α β η + gamX2Tilde m η) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
          (1 - ρ ^ 2) •
            ((gamX1Tilde L α β η + gamX3Tilde m η) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) := by
      ext ⟨i, r⟩ ⟨j, s⟩; simp [smul_eq_mul]; ring
    rw [hlin, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hquad]
  have hm1 := mul_le_mul_of_nonneg_left hb1 (sq_nonneg ρ)
  have hm2 := mul_le_mul_of_nonneg_left hb2 (sub_nonneg.mpr hρ)
  linarith

/-- LMI Lyapunov convergence theorem for the general accelerated method (`x_{k + 1}` with momentum
`β` and gradient extrapolation `η`): if `0 ≤ m`, `0 ≤ ρ ≤ 1`, `0 ≤ P_tilde`, and
`reducedDiscreteLMI3 (nagATilde β) (nagBTilde α) P_tilde ρ - gamXTilde m L α β η ρ ≤ 0`, then
`nagLyapunov` contracts by `ρ ^ 2` per step and bounds `f (x k) - f xStar`. -/
theorem gam_lyapunov_convergence {p : ℕ} {m L α β η ρ : ℝ}
    {P_tilde : Matrix (Fin 2) (Fin 2) ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {x : ℤ → EuclideanSpace ℝ (Fin p)}
    (hm : 0 ≤ m) (hf_sc : StrongConvexOn Set.univ m f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hxStar : gradient f xStar = 0)
    (hgam : IsGeneralAcceleratedTrajectory α β η (gradient f) x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hP : 0 ≤ P_tilde)
    (hlmi : reducedDiscreteLMI3 (nagATilde β) (nagBTilde α) P_tilde ρ -
      gamXTilde m L α β η ρ ≤ 0) :
    (∀ k : ℕ, 0 ≤ nagLyapunov P_tilde f xStar x k) ∧
    (∀ k : ℕ, nagLyapunov P_tilde f xStar x (k + 1) ≤
      ρ ^ 2 * nagLyapunov P_tilde f xStar x k) ∧
    (∀ k : ℕ, 0 ≤ f (x k) - f xStar ∧
      f (x k) - f xStar ≤ ρ ^ (2 * k) * nagLyapunov P_tilde f xStar x 0) := by
  have hρsq : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hlift := discreteLMIBlock_kronecker_one_le_zero_of_reduced p
    (isSymm_gamXTilde m L α β η ρ) hP hlmi
  rcases hlift with ⟨hPK, _, hlmi_full, _⟩
  have htraj := isLTITrajectory_gam hgam xStar
  have hdiss := (dissipation_ineq_of_discrete_lmi hPK hlmi_full htraj).2
  have hstep : ∀ k : ℕ, nagLyapunov P_tilde f xStar x (k + 1) ≤
      ρ ^ 2 * nagLyapunov P_tilde f xStar x k := by
    intro k
    have hd := hdiss k
    have hs := gam_supply_rate_le hf_sc hf_sm hgam hρsq xStar k
    rw [gamSupplyMatrix_def] at hs
    have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    rw [hcast] at hd
    rw [nagLyapunov_def, nagLyapunov_def, hcast]
    linarith
  have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_zero.mp (hf_sc.mono hm)
  have hf_diff : Differentiable ℝ f := differentiable_of_hasLipschitzGrad hf_sm
  refine ⟨nagLyapunov_nonneg hP hf_conv hf_diff hxStar x, hstep, fun k ↦ ?_⟩
  have hpow : nagLyapunov P_tilde f xStar x k ≤
      (ρ ^ 2) ^ k * nagLyapunov P_tilde f xStar x 0 := by
    induction k with
    | zero => simp
    | succ j ih =>
      have hj := hstep j
      have hm_step := mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
      rw [← mul_assoc, ← pow_succ'] at hm_step
      exact hj.trans hm_step
  have hQ := quadraticStorage_nonneg hPK (stackTwo (x k - xStar) (x ((k : ℤ) - 1) - xStar))
  rw [nagLyapunov_def] at hpow
  refine ⟨sub_xStar_nonneg_of_stationary hm hf_sc hf_sm hxStar (x k), ?_⟩
  rw [pow_mul]
  linarith

end GeneralAcceleratedMethod

/-! ### Conic Combinations of Supply Rates (Remark 6) and Multidimensional Benchmark -/

section ConicSupplyAndBenchmark

/-- Linearity of `quadraticSupplyRate` under conic combinations `c₁ • X₁ + c₂ • X₂`. -/
theorem conicSupplyRate_eq {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    (c₁ c₂ : ℝ) (X₁ X₂ : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ) (ξ : nξ → ℝ) (w : nw → ℝ) :
    quadraticSupplyRate (c₁ • X₁ + c₂ • X₂) ξ w =
      c₁ * quadraticSupplyRate X₁ ξ w + c₂ * quadraticSupplyRate X₂ ξ w := by
  simp only [quadraticSupplyRate_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]

/-- Conic combination of quadratic supply upper bounds: if `S_{X₁} ≤ U₁` and `S_{X₂} ≤ U₂` with
nonnegative multipliers `0 ≤ c₁` and `0 ≤ c₂`, then `S_{c₁ X₁ + c₂ X₂} ≤ c₁ U₁ + c₂ U₂`. -/
theorem conicSupplyRate_upper_bound {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    {c₁ c₂ U₁ U₂ : ℝ} {X₁ X₂ : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ} {ξ : nξ → ℝ} {w : nw → ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hS₁ : quadraticSupplyRate X₁ ξ w ≤ U₁) (hS₂ : quadraticSupplyRate X₂ ξ w ≤ U₂) :
    quadraticSupplyRate (c₁ • X₁ + c₂ • X₂) ξ w ≤ c₁ * U₁ + c₂ * U₂ := by
  rw [conicSupplyRate_eq]
  linarith [mul_le_mul_of_nonneg_left hS₁ hc₁, mul_le_mul_of_nonneg_left hS₂ hc₂]

/-- Dissipation inequality synthesis with conic decision multipliers `0 ≤ c₁, c₂` combining two
quadratic supply matrices `X₁` and `X₂`: if `0 ≤ P` and
`discreteLMIBlock A B P ρ - (c₁ • X₁ + c₂ • X₂) ≤ 0`, then `quadraticStorage P` is nonnegative,
`(A, B)` is exponentially dissipative with respect to `c₁ • S₁ + c₂ • S₂`, and every trajectory
satisfies the combined weighted supply bound. -/
theorem dissipation_ineq_of_conic_supply_lmi {nξ nw : Type*} [Fintype nξ] [Fintype nw]
    {A : Matrix nξ nξ ℝ} {B : Matrix nξ nw ℝ} {P : Matrix nξ nξ ℝ}
    {X₁ X₂ : Matrix (nξ ⊕ nw) (nξ ⊕ nw) ℝ} {c₁ c₂ ρ : ℝ}
    {ξ : ℕ → nξ → ℝ} {w : ℕ → nw → ℝ} {U₁ U₂ : ℕ → ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hP : 0 ≤ P)
    (hlmi : discreteLMIBlock A B P ρ - (c₁ • X₁ + c₂ • X₂) ≤ 0)
    (htraj : IsLTITrajectory A B ξ w)
    (hU₁ : ∀ k : ℕ, quadraticSupplyRate X₁ (ξ k) (w k) ≤ U₁ k)
    (hU₂ : ∀ k : ℕ, quadraticSupplyRate X₂ (ξ k) (w k) ≤ U₂ k) :
    IsExpDissipative A B ρ (quadraticSupplyRate (c₁ • X₁ + c₂ • X₂)) ∧
      (∀ z : nξ → ℝ, 0 ≤ quadraticStorage P z) ∧
      ∀ k : ℕ, quadraticStorage P (ξ (k + 1)) - ρ ^ 2 * quadraticStorage P (ξ k) ≤
        c₁ * U₁ k + c₂ * U₂ k := by
  refine ⟨isExpDissipative_of_discrete_lmi hP hlmi, quadraticStorage_nonneg hP, fun k ↦ ?_⟩
  have hd := dissipation_ineq_of_lmi_nonpos hlmi htraj k
  exact hd.trans (conicSupplyRate_upper_bound hc₁ hc₂ (hU₁ k) (hU₂ k))

/-- Non-vacuous `ℝ²` benchmark instantiation of Nesterov's accelerated linear convergence theorem
on `anisotropicQuad` (`p = 2`, `m = 1`, `L = 4`, condition number `κ = 4`, stepsize `α = 1 / 4`,
momentum `β = 1 / 3`, and accelerated contraction factor `1 - √(1 / 4) = 1 / 2` improving strictly
upon the Polyak gradient-descent rates `3 / 4` and `3 / 5`) from distinct non-equilibrium initial
states `x_{-1} = (2, -1)` and `x_0 = (1, 3)`. -/
theorem anisotropicQuad_nag_witness :
    StrongConvexOn Set.univ 1 anisotropicQuad ∧
      TauCeti.HasLipschitzGrad 4 anisotropicQuad (gradient anisotropicQuad) ∧
      ∃ xNegOne xZero : EuclideanSpace ℝ (Fin 2),
        xNegOne ≠ 0 ∧ xZero ≠ 0 ∧ xNegOne ≠ xZero ∧
        let x := nesterovTrajectory (1 / 4) (1 / 3) (gradient anisotropicQuad) xNegOne xZero
        x (-1) = xNegOne ∧ x 0 = xZero ∧
        0 < nagLyapunov (nagWilsonPTilde 1 4) anisotropicQuad 0 x 0 ∧
        ∀ k : ℕ, 0 ≤ anisotropicQuad (x k) ∧
          anisotropicQuad (x k) ≤
            (1 / 2 : ℝ) ^ k * nagLyapunov (nagWilsonPTilde 1 4) anisotropicQuad 0 x 0 := by
  have hsm : TauCeti.HasLipschitzGrad 4 anisotropicQuad (gradient anisotropicQuad) := by
    rw [gradient_anisotropicQuad_eq]; exact hasLipschitzGrad_anisotropicQuad
  let xNegOne : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
  let xZero : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 3]
  have hxNegOne : xNegOne ≠ 0 := by
    intro h
    have h0 : xNegOne 0 = 0 := by rw [h]; rfl
    change (2 : ℝ) = 0 at h0
    norm_num at h0
  have hxZero : xZero ≠ 0 := by
    intro h
    have h0 : xZero 0 = 0 := by rw [h]; rfl
    change (1 : ℝ) = 0 at h0
    norm_num at h0
  have hne : xNegOne ≠ xZero := by
    intro h
    have h0 : xNegOne 0 = xZero 0 := by rw [h]
    change (2 : ℝ) = 1 at h0
    norm_num at h0
  refine ⟨strongConvexOn_anisotropicQuad, hsm, xNegOne, xZero, hxNegOne, hxZero, hne, ?_⟩
  dsimp only
  set x := nesterovTrajectory (1 / 4) (1 / 3) (gradient anisotropicQuad) xNegOne xZero
  have hbeta : (Real.sqrt ((4 : ℝ) / 1) - 1) / (Real.sqrt ((4 : ℝ) / 1) + 1) = 1 / 3 := by
    rw [div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hrate : 1 - Real.sqrt ((1 : ℝ) / 4) = 1 / 2 := by
    rw [show (1 : ℝ) / 4 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hnag : IsNesterovTrajectory (1 / 4)
      ((Real.sqrt ((4 : ℝ) / 1) - 1) / (Real.sqrt ((4 : ℝ) / 1) + 1))
      (gradient anisotropicQuad) x := by
    rw [hbeta]
    exact isNesterovTrajectory_nesterovTrajectory (1 / 4) (1 / 3)
      (gradient anisotropicQuad) xNegOne xZero
  have hf0 : anisotropicQuad 0 = 0 := by
    change (1 / 2 : ℝ) * ((0 : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
      2 * ((0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 0
    simp
  have hfxZero : anisotropicQuad xZero = 37 / 2 := by
    change (1 / 2 : ℝ) * (1 : ℝ) ^ 2 + 2 * (3 : ℝ) ^ 2 = 37 / 2
    norm_num
  have hV0_pos : 0 < nagLyapunov (nagWilsonPTilde 1 4) anisotropicQuad 0 x 0 := by
    have hPK : 0 ≤ nagWilsonPTilde 1 4 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      ((nagWilsonPTilde_nonneg 1 4).posSemidef.kronecker Matrix.PosSemidef.one).nonneg
    have hQ := quadraticStorage_nonneg hPK (stackTwo (x ((0 : ℕ) : ℤ) - 0)
      (x (((0 : ℕ) : ℤ) - 1) - 0))
    have hpos : 0 < anisotropicQuad (x ((0 : ℕ) : ℤ)) - anisotropicQuad 0 := by
      dsimp only [x]
      rw [Int.ofNat_zero, nesterovTrajectory_zero, hfxZero, hf0]
      norm_num
    rw [nagLyapunov_def, add_sub_assoc]
    exact add_pos_of_nonneg_of_pos hQ hpos
  refine ⟨nesterovTrajectory_neg_one _ _ _ _ _, nesterovTrajectory_zero _ _ _ _ _, hV0_pos,
    fun k ↦ ?_⟩
  have hk := nesterov_accelerated_linear_rate (m := 1) (L := 4) (xStar := 0)
    (by norm_num) (by norm_num) strongConvexOn_anisotropicQuad hsm
    gradient_anisotropicQuad_zero hnag k
  rw [hf0, sub_zero, hrate] at hk
  exact hk

end ConicSupplyAndBenchmark

end Papers.arxiv_1706_04381
