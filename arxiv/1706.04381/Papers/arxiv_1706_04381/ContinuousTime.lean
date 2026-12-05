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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_1706_04381.ClassicalDissipativity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous-Time Dissipation Inequality and Su–Boyd–Candès Accelerated ODE

This module formalizes continuous-time linear time-varying (LTV) state-space dissipativity theory,
differential linear matrix inequality (LMI) storage synthesis, exponential-scaling LMI collapse for
autonomous ODEs, and the dissipative Lyapunov recovery and $O(1 / t^2)$ convergence rate for the
Su–Boyd–Candès continuous-time limit of Nesterov's accelerated method under standard Lean axioms.

## Main declarations

* **Continuous-time LTV state-space dynamics and dissipativity**:
  `IsContLTVTrajectoryOn`, `IsContLTVTrajectory`, `IsContDissipativeOn`, `IsContDissipative`,
  `cont_lyapunov_antitoneOn_of_deriv_nonpos`.
* **Differential LMI block, product rule, and quadratic dissipation synthesis**:
  `contLMIBlock`, `contLMIBlock_linear_AB`, `isSymm_contLMIBlock`,
  `isSymm_of_contLMIBlock_sub_nonpos`, `convex_contLMIFeasibleSet`,
  `hasDerivAt_contQuadraticStorage`, `hasDerivAt_contQuadraticStorage_traj`,
  `cont_dissipation_ineq_of_lmi_nonpos_at`, `cont_dissipation_ineq_of_lmi_at`,
  `isContDissipativeOn_of_cont_lmi`, `isContDissipative_of_cont_lmi`,
  `reducedContLMI3`, `contLMIBlock_kronecker_one_eq_submatrix`,
  `contLMIBlock_kronecker_one_le_zero_of_reduced`, `hasDerivAt_kronecker_one_apply`.
* **Su–Boyd–Candès second-order ODE and LMI Lyapunov recovery**:
  `IsSuBoydCandesTrajectoryOn`, `IsSuBoydCandesTrajectory`, `sbcATilde`, `sbcBTilde`,
  `sbcAMatrix`, `sbcBMatrix`, `sbcState`, `sbcInput`, `isContLTVTrajectoryOn_sbc`,
  `sbcXTilde`, `sbcXMatrix`, `quadraticSupplyRate_sbcXMatrix`,
  `sbcHiddenEnergy`, `sbcHiddenEnergy_nonneg`, `hasDerivAt_sbcHiddenEnergy`,
  `sbc_convexity_two_mul_le`, `sbc_supply_le_neg_hiddenEnergy_deriv`,
  `sbcFactorRow`, `sbcPTilde`, `sbcPdotTilde`, `sbcPMatrix`, `sbcPdotMatrix`,
  `sbcPTilde_eq_two_smul_mul`, `sbcPTilde_nonneg`, `sbcPMatrix_nonneg`,
  `hasDerivAt_sbcPTilde`, `hasDerivAt_sbcPMatrix`,
  `quadraticStorage_sbcPMatrix_stackTwo`, `quadraticStorage_sbcPMatrix_sbcState`,
  `sbc_reducedContLMI3_eq_zero`, `sbc_contLMIBlock_eq_zero`, `isContDissipativeOn_sbc`,
  `sbcLyapunov`, `sbcLyapunov_eq_storage_add_hiddenEnergy`, `sbcLyapunov_deriv_nonpos`,
  `sbcLyapunov_antitoneOn`, `sbc_sublinear_rate_inv_sq`.
* **Exponential scaling LMI collapse and non-quadratic `ℝ²` trajectory witness**:
  `hasDerivAt_exp_smul_matrix`, `contLMIBlock_collapse_exponential`,
  `contLMIBlock_exponential_le_zero_iff`, `cont_exp_decay_of_autonomous_lmi`,
  `quarticPotential`, `hasGradientAt_quarticPotential`, `differentiable_quarticPotential`,
  `gradient_quarticPotential`, `convexOn_quarticPotential`,
  `quarticUnitVec`, `quarticTrajectory`, `quarticVel`, `quarticAcc`,
  `isSuBoydCandesTrajectory_quartic`, `sbc_quartic_witness`.

## Source correspondence

From `diss_PaperwithSupplementary.tex`:

* Section 5 (Continuous-time Dissipation Inequality):
  - `\label{eq:sys3}` (lines 571–576): `IsContLTVTrajectoryOn`, `IsContLTVTrajectory`.
  - Definition 11 (`\label{eq:DIcon}`, lines 578–585): `IsContDissipativeOn`, `IsContDissipative`.
  - Theorem 12 (`\label{thm:DIcon}`, `\label{eq:supplycon}`, `\label{eq:lmicon}`, lines 587–615):
    `contLMIBlock`, `contLMIBlock_linear_AB`, `convex_contLMIFeasibleSet`,
    `hasDerivAt_contQuadraticStorage`, `hasDerivAt_contQuadraticStorage_traj`,
    `cont_dissipation_ineq_of_lmi_at`, `isContDissipativeOn_of_cont_lmi`,
    `isContDissipative_of_cont_lmi`, `reducedContLMI3`,
    `contLMIBlock_kronecker_one_le_zero_of_reduced`.
  - Su–Boyd–Candès continuous-time limit of Nesterov's method (`\label{ode}`, lines 616–648):
    `IsSuBoydCandesTrajectoryOn`, `IsSuBoydCandesTrajectory`, `isContLTVTrajectoryOn_sbc`,
    `sbcHiddenEnergy`, `hasDerivAt_sbcHiddenEnergy`, `sbc_convexity_two_mul_le`,
    `sbc_supply_le_neg_hiddenEnergy_deriv`, `sbcPTilde_eq_two_smul_mul`,
    `quadraticStorage_sbcPMatrix_sbcState`, `sbc_reducedContLMI3_eq_zero`,
    `sbc_contLMIBlock_eq_zero`, `sbcLyapunov`, `sbcLyapunov_eq_storage_add_hiddenEnergy`,
    `sbcLyapunov_deriv_nonpos`, `sbcLyapunov_antitoneOn`, `sbc_sublinear_rate_inv_sq`.
  - Remark 13 (lines 649–651): `contLMIBlock_collapse_exponential`,
    `contLMIBlock_exponential_le_zero_iff`, `cont_exp_decay_of_autonomous_lmi`.
-/

@[expose] public section

open Set Matrix
open scoped InnerProductSpace MatrixOrder Kronecker

namespace Papers.arxiv_1706_04381

/-! ### Continuous-Time LTV Dynamics, Dissipativity, and Differential LMIs -/

section ContDissipativity

/-- Predicate asserting that state trajectory `Λ : ℝ → nΛ → ℝ` and input signal `W : ℝ → nW → ℝ`
satisfy the continuous-time linear time-varying (LTV) differential equation
`d/dt Λ(t) = A(t) Λ(t) + B(t) W(t)` at every `t ∈ s`. -/
def IsContLTVTrajectoryOn {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    (A : ℝ → Matrix nΛ nΛ ℝ) (B : ℝ → Matrix nΛ nW ℝ)
    (Λ : ℝ → nΛ → ℝ) (W : ℝ → nW → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt Λ (A t *ᵥ Λ t + B t *ᵥ W t) t

theorem isContLTVTrajectoryOn_def {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    (A : ℝ → Matrix nΛ nΛ ℝ) (B : ℝ → Matrix nΛ nW ℝ)
    (Λ : ℝ → nΛ → ℝ) (W : ℝ → nW → ℝ) (s : Set ℝ) :
    IsContLTVTrajectoryOn A B Λ W s =
      (∀ t ∈ s, HasDerivAt Λ (A t *ᵥ Λ t + B t *ᵥ W t) t) := rfl

@[simp, grind =]
theorem isContLTVTrajectoryOn_iff {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    {A : ℝ → Matrix nΛ nΛ ℝ} {B : ℝ → Matrix nΛ nW ℝ}
    {Λ : ℝ → nΛ → ℝ} {W : ℝ → nW → ℝ} {s : Set ℝ} :
    IsContLTVTrajectoryOn A B Λ W s ↔
      ∀ t ∈ s, HasDerivAt Λ (A t *ᵥ Λ t + B t *ᵥ W t) t := Iff.rfl

/-- Domain monotonicity of `IsContLTVTrajectoryOn`. -/
theorem IsContLTVTrajectoryOn.mono {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    {A : ℝ → Matrix nΛ nΛ ℝ} {B : ℝ → Matrix nΛ nW ℝ}
    {Λ : ℝ → nΛ → ℝ} {W : ℝ → nW → ℝ} {s₁ s₂ : Set ℝ}
    (h : IsContLTVTrajectoryOn A B Λ W s₂) (hsub : s₁ ⊆ s₂) :
    IsContLTVTrajectoryOn A B Λ W s₁ :=
  fun t ht ↦ h t (hsub ht)

/-- Continuous-time LTV trajectory predicate on the nonnegative half-line `Set.Ici 0` (`ℝ₊`). -/
def IsContLTVTrajectory {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    (A : ℝ → Matrix nΛ nΛ ℝ) (B : ℝ → Matrix nΛ nW ℝ)
    (Λ : ℝ → nΛ → ℝ) (W : ℝ → nW → ℝ) : Prop :=
  IsContLTVTrajectoryOn A B Λ W (Set.Ici 0)

theorem isContLTVTrajectory_def {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    (A : ℝ → Matrix nΛ nΛ ℝ) (B : ℝ → Matrix nΛ nW ℝ)
    (Λ : ℝ → nΛ → ℝ) (W : ℝ → nW → ℝ) :
    IsContLTVTrajectory A B Λ W = IsContLTVTrajectoryOn A B Λ W (Set.Ici 0) := rfl

@[simp, grind =]
theorem isContLTVTrajectory_iff {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    {A : ℝ → Matrix nΛ nΛ ℝ} {B : ℝ → Matrix nΛ nW ℝ}
    {Λ : ℝ → nΛ → ℝ} {W : ℝ → nW → ℝ} :
    IsContLTVTrajectory A B Λ W ↔
      ∀ t : ℝ, 0 ≤ t → HasDerivAt Λ (A t *ᵥ Λ t + B t *ᵥ W t) t := Iff.rfl

/-- Continuous-time dissipativity of `(A, B)` on a time domain `s : Set ℝ` with respect to supply
rate `S`: existence of a time-dependent storage function `V(Λ, t) ≥ 0` on `s` whose total time
derivative along every trajectory of `d/dt Λ(t) = A(t) Λ(t) + B(t) W(t)` is bounded above by
`S(Λ(t), W(t), t)`. -/
def IsContDissipativeOn {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    (A : ℝ → Matrix nΛ nΛ ℝ) (B : ℝ → Matrix nΛ nW ℝ)
    (S : (nΛ → ℝ) → (nW → ℝ) → ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∃ V : (nΛ → ℝ) → ℝ → ℝ,
    (∀ x, ∀ t ∈ s, 0 ≤ V x t) ∧
    ∀ (Λ : ℝ → nΛ → ℝ) (W : ℝ → nW → ℝ),
      IsContLTVTrajectoryOn A B Λ W s →
        ∀ t ∈ s, ∃ dV : ℝ, HasDerivAt (fun τ ↦ V (Λ τ) τ) dV t ∧ dV ≤ S (Λ t) (W t) t

theorem isContDissipativeOn_def {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    (A : ℝ → Matrix nΛ nΛ ℝ) (B : ℝ → Matrix nΛ nW ℝ)
    (S : (nΛ → ℝ) → (nW → ℝ) → ℝ → ℝ) (s : Set ℝ) :
    IsContDissipativeOn A B S s =
      (∃ V : (nΛ → ℝ) → ℝ → ℝ,
        (∀ x, ∀ t ∈ s, 0 ≤ V x t) ∧
        ∀ (Λ : ℝ → nΛ → ℝ) (W : ℝ → nW → ℝ),
          IsContLTVTrajectoryOn A B Λ W s →
            ∀ t ∈ s, ∃ dV : ℝ, HasDerivAt (fun τ ↦ V (Λ τ) τ) dV t ∧
              dV ≤ S (Λ t) (W t) t) := rfl

@[grind =]
theorem isContDissipativeOn_iff {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    {A : ℝ → Matrix nΛ nΛ ℝ} {B : ℝ → Matrix nΛ nW ℝ}
    {S : (nΛ → ℝ) → (nW → ℝ) → ℝ → ℝ} {s : Set ℝ} :
    IsContDissipativeOn A B S s ↔
      ∃ V : (nΛ → ℝ) → ℝ → ℝ,
        (∀ x, ∀ t ∈ s, 0 ≤ V x t) ∧
        ∀ (Λ : ℝ → nΛ → ℝ) (W : ℝ → nW → ℝ),
          IsContLTVTrajectoryOn A B Λ W s →
            ∀ t ∈ s, ∃ dV : ℝ, HasDerivAt (fun τ ↦ V (Λ τ) τ) dV t ∧
              dV ≤ S (Λ t) (W t) t := Iff.rfl

/-- Continuous-time dissipativity of `(A, B)` on `Set.Ici 0` (`ℝ₊`) with respect to supply rate
`S`. -/
def IsContDissipative {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    (A : ℝ → Matrix nΛ nΛ ℝ) (B : ℝ → Matrix nΛ nW ℝ)
    (S : (nΛ → ℝ) → (nW → ℝ) → ℝ → ℝ) : Prop :=
  IsContDissipativeOn A B S (Set.Ici 0)

theorem isContDissipative_def {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    (A : ℝ → Matrix nΛ nΛ ℝ) (B : ℝ → Matrix nΛ nW ℝ)
    (S : (nΛ → ℝ) → (nW → ℝ) → ℝ → ℝ) :
    IsContDissipative A B S = IsContDissipativeOn A B S (Set.Ici 0) := rfl

@[simp, grind =]
theorem isContDissipative_iff_on {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    {A : ℝ → Matrix nΛ nΛ ℝ} {B : ℝ → Matrix nΛ nW ℝ}
    {S : (nΛ → ℝ) → (nW → ℝ) → ℝ → ℝ} :
    IsContDissipative A B S ↔ IsContDissipativeOn A B S (Set.Ici 0) := Iff.rfl

/-- Any scalar trajectory `φ : ℝ → ℝ` that is continuous on a convex domain `s` and admits a
nonpositive derivative `HasDerivAt φ dφ τ` (`dφ ≤ 0`) at every interior point `τ ∈ interior s` is
antitone on `s`. -/
theorem cont_lyapunov_antitoneOn_of_deriv_nonpos {s : Set ℝ} {φ : ℝ → ℝ}
    (hs : Convex ℝ s) (hcont : ContinuousOn φ s)
    (hdφ : ∀ τ ∈ interior s, ∃ dφ : ℝ, HasDerivAt φ dφ τ ∧ dφ ≤ 0) :
    AntitoneOn φ s := by
  refine antitoneOn_of_deriv_nonpos hs hcont (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
  · rcases hdφ τ hτ with ⟨_, h1, _⟩
    exact h1.differentiableAt.differentiableWithinAt
  · rcases hdφ τ hτ with ⟨d, h1, h2⟩
    exact h1.deriv.trans_le h2

/-- Continuous-time differential dissipation block matrix
`[Aᵀ P + P A + Pdot, P B; Bᵀ P, 0] : Matrix (nΛ ⊕ nW) (nΛ ⊕ nW) ℝ`. -/
def contLMIBlock {nΛ nW : Type*} [Fintype nΛ]
    (A P Pdot : Matrix nΛ nΛ ℝ) (B : Matrix nΛ nW ℝ) :
    Matrix (nΛ ⊕ nW) (nΛ ⊕ nW) ℝ :=
  Matrix.fromBlocks (Aᵀ * P + P * A + Pdot) (P * B) (Bᵀ * P) 0

theorem contLMIBlock_def {nΛ nW : Type*} [Fintype nΛ]
    (A P Pdot : Matrix nΛ nΛ ℝ) (B : Matrix nΛ nW ℝ) :
    contLMIBlock A P Pdot B =
      Matrix.fromBlocks (Aᵀ * P + P * A + Pdot) (P * B) (Bᵀ * P) 0 := rfl

/-- Joint additivity of `contLMIBlock` in `(P, Pdot)`. -/
theorem contLMIBlock_add {nΛ nW : Type*} [Fintype nΛ]
    (A P₁ P₂ Pdot₁ Pdot₂ : Matrix nΛ nΛ ℝ) (B : Matrix nΛ nW ℝ) :
    contLMIBlock A (P₁ + P₂) (Pdot₁ + Pdot₂) B =
      contLMIBlock A P₁ Pdot₁ B + contLMIBlock A P₂ Pdot₂ B := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [contLMIBlock_def, Matrix.mul_add, Matrix.add_mul]; ring

/-- Joint real scalar homogeneity of `contLMIBlock` in `(P, Pdot)`. -/
theorem contLMIBlock_smul {nΛ nW : Type*} [Fintype nΛ]
    (c : ℝ) (A P Pdot : Matrix nΛ nΛ ℝ) (B : Matrix nΛ nW ℝ) :
    contLMIBlock A (c • P) (c • Pdot) B = c • contLMIBlock A P Pdot B := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [contLMIBlock_def, Matrix.mul_smul, Matrix.smul_mul]; ring

/-- For fixed `P` with `Pdot = 0`, `contLMIBlock` is jointly linear in `(A, B)` (in contrast to the
quadratic dependence on `(A, B)` of the discrete-time dissipation block). -/
theorem contLMIBlock_linear_AB {nΛ nW : Type*} [Fintype nΛ]
    (c₁ c₂ : ℝ) (A₁ A₂ P : Matrix nΛ nΛ ℝ) (B₁ B₂ : Matrix nΛ nW ℝ) :
    contLMIBlock (c₁ • A₁ + c₂ • A₂) P 0 (c₁ • B₁ + c₂ • B₂) =
      c₁ • contLMIBlock A₁ P 0 B₁ + c₂ • contLMIBlock A₂ P 0 B₂ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [contLMIBlock_def, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  ring

/-- Symmetry of `contLMIBlock A P Pdot B` whenever `P` and `Pdot` are symmetric. -/
theorem isSymm_contLMIBlock {nΛ nW : Type*} [Fintype nΛ]
    {A P Pdot : Matrix nΛ nΛ ℝ} (hP : P.IsSymm) (hPdot : Pdot.IsSymm)
    (B : Matrix nΛ nW ℝ) :
    (contLMIBlock A P Pdot B).IsSymm := by
  rw [Matrix.IsSymm, contLMIBlock_def, Matrix.fromBlocks_transpose]
  have h11 : (Aᵀ * P + P * A + Pdot)ᵀ = Aᵀ * P + P * A + Pdot := by
    rw [transpose_add, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      hP.eq, hPdot.eq, add_comm (P * A) (Aᵀ * P)]
  have h12 : (P * B)ᵀ = Bᵀ * P := by rw [transpose_mul, hP.eq]
  have h21 : (Bᵀ * P)ᵀ = P * B := by rw [transpose_mul, transpose_transpose, hP.eq]
  rw [h11, h12, h21, transpose_zero]

/-- In `MatrixOrder`, `0 ≤ P`, `Pdot.IsSymm`, and `contLMIBlock A P Pdot B - X ≤ 0` imply
`X.IsSymm`. -/
theorem isSymm_of_contLMIBlock_sub_nonpos {nΛ nW : Type*} [Fintype nΛ]
    {A P Pdot : Matrix nΛ nΛ ℝ} {B : Matrix nΛ nW ℝ}
    {X : Matrix (nΛ ⊕ nW) (nΛ ⊕ nW) ℝ}
    (hP : 0 ≤ P) (hPdot : Pdot.IsSymm) (hlmi : contLMIBlock A P Pdot B - X ≤ 0) :
    X.IsSymm := by
  have hPsym : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.posSemidef.isHermitian
  have hMsym : (contLMIBlock A P Pdot B).IsSymm := isSymm_contLMIBlock hPsym hPdot B
  have hpos : (X - contLMIBlock A P Pdot B).PosSemidef := Matrix.le_iff.mp (sub_nonpos.mp hlmi)
  have hDiffSym : (X - contLMIBlock A P Pdot B).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hpos.isHermitian
  rw [show X = (X - contLMIBlock A P Pdot B) + contLMIBlock A P Pdot B from
    (sub_add_cancel X _).symm]
  exact hDiffSym.add hMsym

/-- Entrywise derivative of a symmetric matrix family `P : ℝ → Matrix nΛ nΛ ℝ` is symmetric. -/
theorem isSymm_of_hasDerivAt_isSymm {nΛ : Type*}
    {P : ℝ → Matrix nΛ nΛ ℝ} {Pdot : Matrix nΛ nΛ ℝ} {t : ℝ}
    (hPsym : ∀ τ : ℝ, (P τ).IsSymm)
    (hPdot : ∀ i j : nΛ, HasDerivAt (fun τ ↦ P τ i j) (Pdot i j) t) :
    Pdot.IsSymm := by
  ext i j
  have hij : (fun τ ↦ P τ j i) = (fun τ ↦ P τ i j) := funext fun τ ↦ (hPsym τ).apply i j
  exact (hPdot j i).unique (hij ▸ hPdot i j)

/-- Product rule for a time-varying quadratic form `τ ↦ Λ(τ)ᵀ P(τ) Λ(τ)`: its derivative at `t`
equals `Λdotᵀ P(t) Λ(t) + Λ(t)ᵀ P(t) Λdot + Λ(t)ᵀ Pdot Λ(t)`. -/
theorem hasDerivAt_contQuadraticStorage {nΛ : Type*} [Fintype nΛ]
    {P : ℝ → Matrix nΛ nΛ ℝ} {Pdot : Matrix nΛ nΛ ℝ}
    {Λ : ℝ → nΛ → ℝ} {Λdot : nΛ → ℝ} {t : ℝ}
    (hP : ∀ i j : nΛ, HasDerivAt (fun τ ↦ P τ i j) (Pdot i j) t)
    (hΛ : HasDerivAt Λ Λdot t) :
    HasDerivAt (fun τ ↦ quadraticStorage (P τ) (Λ τ))
      (dotProduct Λdot (P t *ᵥ Λ t) + dotProduct (Λ t) (P t *ᵥ Λdot) +
        dotProduct (Λ t) (Pdot *ᵥ Λ t)) t := by
  have hΛc : ∀ i : nΛ, HasDerivAt (fun τ ↦ Λ τ i) (Λdot i) t := hasDerivAt_pi.mp hΛ
  have hexp : (fun τ ↦ quadraticStorage (P τ) (Λ τ)) =
      fun τ ↦ ∑ i : nΛ, ∑ j : nΛ, Λ τ i * (P τ i j * Λ τ j) := by
    funext τ
    simp only [quadraticStorage_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hexp]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hΛc i).fun_mul ((hP i j).fun_mul (hΛc j))
  refine hsum.congr_deriv ?_
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma dotProduct_sumElim_cont {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    (u₁ u₂ : nΛ → ℝ) (v₁ v₂ : nW → ℝ) :
    dotProduct (Sum.elim u₁ v₁) (Sum.elim u₂ v₂) = dotProduct u₁ u₂ + dotProduct v₁ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma dotProduct_contLMIBlock_mulVec {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    (A P Pdot : Matrix nΛ nΛ ℝ) (B : Matrix nΛ nW ℝ) (u : nΛ → ℝ) (w : nW → ℝ) :
    dotProduct (Sum.elim u w) (contLMIBlock A P Pdot B *ᵥ Sum.elim u w) =
      dotProduct (A *ᵥ u + B *ᵥ w) (P *ᵥ u) +
        dotProduct u (P *ᵥ (A *ᵥ u + B *ᵥ w)) +
        dotProduct u (Pdot *ᵥ u) := by
  have hAT : dotProduct u ((Aᵀ * P) *ᵥ u) = dotProduct (A *ᵥ u) (P *ᵥ u) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hPA : dotProduct u ((P * A) *ᵥ u) = dotProduct u (P *ᵥ (A *ᵥ u)) := by
    rw [← mulVec_mulVec]
  have hPB : dotProduct u ((P * B) *ᵥ w) = dotProduct u (P *ᵥ (B *ᵥ w)) := by
    rw [← mulVec_mulVec]
  have hBT : dotProduct w ((Bᵀ * P) *ᵥ u) = dotProduct (B *ᵥ w) (P *ᵥ u) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [contLMIBlock_def, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_sumElim_cont,
    add_mulVec, zero_mulVec, add_zero, dotProduct_add, add_dotProduct, mulVec_add,
    hAT, hPA, hPB, hBT]
  ring

/-- Along any solution of `d/dt Λ(t) = A Λ(t) + B W` at time `t`, the total time derivative of
`τ ↦ Λ(τ)ᵀ P(τ) Λ(τ)` equals `[Λ(t); W]ᵀ contLMIBlock A (P t) Pdot B [Λ(t); W]`. -/
theorem hasDerivAt_contQuadraticStorage_traj {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    {A : Matrix nΛ nΛ ℝ} {B : Matrix nΛ nW ℝ}
    {P : ℝ → Matrix nΛ nΛ ℝ} {Pdot : Matrix nΛ nΛ ℝ}
    {Λ : ℝ → nΛ → ℝ} {W : nW → ℝ} {t : ℝ}
    (hP : ∀ i j : nΛ, HasDerivAt (fun τ ↦ P τ i j) (Pdot i j) t)
    (hΛ : HasDerivAt Λ (A *ᵥ Λ t + B *ᵥ W) t) :
    HasDerivAt (fun τ ↦ quadraticStorage (P τ) (Λ τ))
      (dotProduct (Sum.elim (Λ t) W)
        (contLMIBlock A (P t) Pdot B *ᵥ Sum.elim (Λ t) W)) t := by
  rw [dotProduct_contLMIBlock_mulVec]
  exact hasDerivAt_contQuadraticStorage hP hΛ

/-- Pointwise continuous-time quadratic dissipation inequality from `contLMIBlock - X ≤ 0`
(requiring no definiteness sign on `P t`). -/
theorem cont_dissipation_ineq_of_lmi_nonpos_at {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    {A : Matrix nΛ nΛ ℝ} {B : Matrix nΛ nW ℝ}
    {P : ℝ → Matrix nΛ nΛ ℝ} {Pdot : Matrix nΛ nΛ ℝ}
    {X : Matrix (nΛ ⊕ nW) (nΛ ⊕ nW) ℝ}
    {Λ : ℝ → nΛ → ℝ} {W : nW → ℝ} {t : ℝ}
    (hPdot : ∀ i j : nΛ, HasDerivAt (fun τ ↦ P τ i j) (Pdot i j) t)
    (hΛ : HasDerivAt Λ (A *ᵥ Λ t + B *ᵥ W) t)
    (hlmi : contLMIBlock A (P t) Pdot B - X ≤ 0) :
    HasDerivAt (fun τ ↦ quadraticStorage (P τ) (Λ τ))
      (dotProduct (Sum.elim (Λ t) W)
        (contLMIBlock A (P t) Pdot B *ᵥ Sum.elim (Λ t) W)) t ∧
      dotProduct (Sum.elim (Λ t) W)
        (contLMIBlock A (P t) Pdot B *ᵥ Sum.elim (Λ t) W) ≤
        quadraticSupplyRate X (Λ t) W := by
  refine ⟨hasDerivAt_contQuadraticStorage_traj hPdot hΛ, ?_⟩
  have hpsd : (X - contLMIBlock A (P t) Pdot B).PosSemidef :=
    Matrix.le_iff.mp (sub_nonpos.mp hlmi)
  let z : nΛ ⊕ nW → ℝ := Sum.elim (Λ t) W
  have hnn : 0 ≤ dotProduct z ((X - contLMIBlock A (P t) Pdot B) *ᵥ z) := by
    simpa using hpsd.dotProduct_mulVec_nonneg z
  rw [sub_mulVec, dotProduct_sub] at hnn
  dsimp only [z] at hnn
  rw [← quadraticSupplyRate_def] at hnn
  linarith

/-- Pointwise continuous-time quadratic dissipation synthesis: if `0 ≤ P t`, `P` has entrywise
derivative `Pdot` at `t`, `Λ` satisfies `d/dt Λ(t) = A Λ(t) + B W` at `t`, and
`contLMIBlock A (P t) Pdot B - X ≤ 0`, then `quadraticStorage (P t)` is globally nonnegative and
the total derivative of `τ ↦ quadraticStorage (P τ) (Λ τ)` at `t` is bounded above by
`quadraticSupplyRate X (Λ t) W`. -/
theorem cont_dissipation_ineq_of_lmi_at {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    {A : Matrix nΛ nΛ ℝ} {B : Matrix nΛ nW ℝ}
    {P : ℝ → Matrix nΛ nΛ ℝ} {Pdot : Matrix nΛ nΛ ℝ}
    {X : Matrix (nΛ ⊕ nW) (nΛ ⊕ nW) ℝ}
    {Λ : ℝ → nΛ → ℝ} {W : nW → ℝ} {t : ℝ}
    (hP : 0 ≤ P t)
    (hPdot : ∀ i j : nΛ, HasDerivAt (fun τ ↦ P τ i j) (Pdot i j) t)
    (hΛ : HasDerivAt Λ (A *ᵥ Λ t + B *ᵥ W) t)
    (hlmi : contLMIBlock A (P t) Pdot B - X ≤ 0) :
    (∀ x : nΛ → ℝ, 0 ≤ quadraticStorage (P t) x) ∧
      HasDerivAt (fun τ ↦ quadraticStorage (P τ) (Λ τ))
        (dotProduct (Sum.elim (Λ t) W)
          (contLMIBlock A (P t) Pdot B *ᵥ Sum.elim (Λ t) W)) t ∧
      dotProduct (Sum.elim (Λ t) W)
        (contLMIBlock A (P t) Pdot B *ᵥ Sum.elim (Λ t) W) ≤
        quadraticSupplyRate X (Λ t) W :=
  ⟨quadraticStorage_nonneg hP, cont_dissipation_ineq_of_lmi_nonpos_at hPdot hΛ hlmi⟩

/-- Continuous-time dissipativity on `s : Set ℝ` certified by a positive semidefinite differentiable
matrix family `P(t) ≥ 0` satisfying the differential LMI
`contLMIBlock (A t) (P t) (Pdot t) (B t) - X t ≤ 0` for all `t ∈ s`. -/
theorem isContDissipativeOn_of_cont_lmi {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    {A : ℝ → Matrix nΛ nΛ ℝ} {B : ℝ → Matrix nΛ nW ℝ}
    {P Pdot : ℝ → Matrix nΛ nΛ ℝ}
    {X : ℝ → Matrix (nΛ ⊕ nW) (nΛ ⊕ nW) ℝ} {s : Set ℝ}
    (hP : ∀ t ∈ s, 0 ≤ P t)
    (hPdot : ∀ t ∈ s, ∀ i j : nΛ, HasDerivAt (fun τ ↦ P τ i j) (Pdot t i j) t)
    (hlmi : ∀ t ∈ s, contLMIBlock (A t) (P t) (Pdot t) (B t) - X t ≤ 0) :
    IsContDissipativeOn A B (fun x w t ↦ quadraticSupplyRate (X t) x w) s := by
  refine ⟨fun x t ↦ quadraticStorage (P t) x, fun x t ht ↦ quadraticStorage_nonneg (hP t ht) x,
    fun Λ W htraj t ht ↦ ?_⟩
  have hstep := cont_dissipation_ineq_of_lmi_nonpos_at (hPdot t ht) (htraj t ht) (hlmi t ht)
  exact ⟨_, hstep.1, hstep.2⟩

/-- Continuous-time dissipativity on `Set.Ici 0` (`ℝ₊`) certified by a positive semidefinite
differentiable matrix family `P(t) ≥ 0` satisfying the differential LMI for all `t ≥ 0`. -/
theorem isContDissipative_of_cont_lmi {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    {A : ℝ → Matrix nΛ nΛ ℝ} {B : ℝ → Matrix nΛ nW ℝ}
    {P Pdot : ℝ → Matrix nΛ nΛ ℝ}
    {X : ℝ → Matrix (nΛ ⊕ nW) (nΛ ⊕ nW) ℝ}
    (hP : ∀ t : ℝ, 0 ≤ t → 0 ≤ P t)
    (hPdot : ∀ t : ℝ, 0 ≤ t → ∀ i j : nΛ, HasDerivAt (fun τ ↦ P τ i j) (Pdot t i j) t)
    (hlmi : ∀ t : ℝ, 0 ≤ t → contLMIBlock (A t) (P t) (Pdot t) (B t) - X t ≤ 0) :
    IsContDissipative A B (fun x w t ↦ quadraticSupplyRate (X t) x w) :=
  isContDissipativeOn_of_cont_lmi hP hPdot hlmi

/-- Convexity of the continuous-time semidefinite LMI feasible set
`{Q : Matrix nΛ nΛ ℝ × Matrix nΛ nΛ ℝ | 0 ≤ Q.1 ∧ contLMIBlock A Q.1 Q.2 B - X ≤ 0}`. -/
theorem convex_contLMIFeasibleSet {nΛ nW : Type*} [Fintype nΛ]
    (A : Matrix nΛ nΛ ℝ) (B : Matrix nΛ nW ℝ) (X : Matrix (nΛ ⊕ nW) (nΛ ⊕ nW) ℝ) :
    Convex ℝ
      {Q : Matrix nΛ nΛ ℝ × Matrix nΛ nΛ ℝ |
        0 ≤ Q.1 ∧ contLMIBlock A Q.1 Q.2 B - X ≤ 0} := by
  intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
  rw [Set.mem_ofPred_eq] at hQ₁ hQ₂ ⊢
  refine ⟨((hQ₁.1.posSemidef.smul ha).add (hQ₂.1.posSemidef.smul hb)).nonneg, ?_⟩
  rw [Matrix.le_iff]
  have h₁ : (X - contLMIBlock A Q₁.1 Q₁.2 B).PosSemidef :=
    Matrix.le_iff.mp (sub_nonpos.mp hQ₁.2)
  have h₂ : (X - contLMIBlock A Q₂.1 Q₂.2 B).PosSemidef :=
    Matrix.le_iff.mp (sub_nonpos.mp hQ₂.2)
  have hlin : 0 - (contLMIBlock A (a • Q₁.1 + b • Q₂.1) (a • Q₁.2 + b • Q₂.2) B - X) =
      a • (X - contLMIBlock A Q₁.1 Q₁.2 B) + b • (X - contLMIBlock A Q₂.1 Q₂.2 B) := by
    rw [contLMIBlock_add, contLMIBlock_smul, contLMIBlock_smul]
    ext i j
    simp only [Matrix.zero_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hXab : X i j = a * X i j + b * X i j := by rw [← add_mul, hab, one_mul]
    linarith
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  rw [hlin]
  exact (h₁.smul ha).add (h₂.smul hb)

/-- Reduced `3 × 3` continuous-time dissipation matrix obtained by reindexing
`contLMIBlock A P Pdot B` along `finTwoOneEquiv` for `2 × 2` state and `2 × 1` input dimension
templates. -/
def reducedContLMI3 (A P Pdot : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (contLMIBlock A P Pdot B).submatrix finTwoOneEquiv.symm finTwoOneEquiv.symm

theorem reducedContLMI3_def (A P Pdot : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin 1) ℝ) :
    reducedContLMI3 A P Pdot B =
      (contLMIBlock A P Pdot B).submatrix finTwoOneEquiv.symm finTwoOneEquiv.symm := rfl

private lemma cont_transpose_kronecker_one {m n p : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))ᵀ = Mᵀ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

private lemma cont_mul_kronecker_one {k₁ k₂ k₃ p : ℕ}
    (M₁ : Matrix (Fin k₁) (Fin k₂) ℝ) (M₂ : Matrix (Fin k₂) (Fin k₃) ℝ) :
    (M₁ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) * (M₂ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) =
      (M₁ * M₂) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

private lemma dotProduct_submatrix_equiv_mulVec_cont {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix β β ℝ) (e : α ≃ β) (z : α → ℝ) :
    dotProduct z (M.submatrix e e *ᵥ z) = dotProduct (z ∘ e.symm) (M *ᵥ (z ∘ e.symm)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [e.symm_apply_apply, ← e.sum_comp]
  refine congr_arg (z i * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [e.symm_apply_apply]

/-- Exact Kronecker block-reindexing identity identifying `contLMIBlock` of `⊗ₖ 1` lifts with the
`blockTwoOneProdEquiv p` submatrix of `reducedContLMI3 ⊗ₖ 1`. -/
theorem contLMIBlock_kronecker_one_eq_submatrix (p : ℕ)
    (A_tilde P_tilde Pdot_tilde : Matrix (Fin 2) (Fin 2) ℝ)
    (B_tilde : Matrix (Fin 2) (Fin 1) ℝ) :
    contLMIBlock
        (A_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (P_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (Pdot_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
        (B_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) =
      (reducedContLMI3 A_tilde P_tilde Pdot_tilde B_tilde ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p) := by
  have h11 :
      (A_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))ᵀ *
          (P_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
        (P_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *
          (A_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
        (Pdot_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) =
      (A_tildeᵀ * P_tilde + P_tilde * A_tilde + Pdot_tilde) ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [cont_transpose_kronecker_one, cont_mul_kronecker_one, cont_mul_kronecker_one]
    ext ⟨i, r⟩ ⟨j, s⟩
    simp [add_mul]
  have h12 :
      (P_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *
          (B_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) =
        (P_tilde * B_tilde) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) :=
    cont_mul_kronecker_one P_tilde B_tilde
  have h21 :
      (B_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))ᵀ *
          (P_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) =
        (B_tildeᵀ * P_tilde) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [cont_transpose_kronecker_one, cont_mul_kronecker_one]
  rw [contLMIBlock_def, h11, h12, h21]
  ext x y
  rcases x with ⟨i, r⟩ | ⟨i, r⟩ <;> rcases y with ⟨j, s⟩ | ⟨j, s⟩ <;>
    simp [reducedContLMI3, contLMIBlock]

/-- Lifting a `3 × 3` reduced continuous-time LMI
`reducedContLMI3 A_tilde P_tilde Pdot_tilde B_tilde - X_tilde ≤ 0` via Kronecker products with
`1 : Matrix (Fin p) (Fin p) ℝ` preserves positive semidefiniteness, symmetry, LMI feasibility, and
quadratic supply-rate evaluation on stacked vectors. -/
theorem contLMIBlock_kronecker_one_le_zero_of_reduced (p : ℕ)
    {A_tilde P_tilde Pdot_tilde : Matrix (Fin 2) (Fin 2) ℝ}
    {B_tilde : Matrix (Fin 2) (Fin 1) ℝ} {X_tilde : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X_tilde.IsSymm) (hP : 0 ≤ P_tilde)
    (hlmi : reducedContLMI3 A_tilde P_tilde Pdot_tilde B_tilde - X_tilde ≤ 0) :
    let A := A_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
    let P := P_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
    let Pdot := Pdot_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
    let B := B_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
    let X := (X_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
      (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p)
    0 ≤ P ∧ X.IsSymm ∧ contLMIBlock A P Pdot B - X ≤ 0 ∧
      ∀ v₀ v₁ w₀ : EuclideanSpace ℝ (Fin p),
        quadraticSupplyRate X (stackTwo v₀ v₁) (stackOne w₀) =
          dotProduct (stackThree v₀ v₁ w₀)
            ((X_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackThree v₀ v₁ w₀) := by
  dsimp only
  refine ⟨(hP.posSemidef.kronecker Matrix.PosSemidef.one).nonneg, ?_, ?_, ?_⟩
  · have hXk : (X_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).IsSymm := by
      rw [Matrix.IsSymm, cont_transpose_kronecker_one, hX.eq]
    exact hXk.submatrix _
  · rw [Matrix.le_iff, contLMIBlock_kronecker_one_eq_submatrix]
    have hpsd :
        (0 - (reducedContLMI3 A_tilde P_tilde Pdot_tilde B_tilde - X_tilde)).PosSemidef :=
      Matrix.le_iff.mp hlmi
    have hsub : 0 -
        ((reducedContLMI3 A_tilde P_tilde Pdot_tilde B_tilde ⊗ₖ
            (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
          (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p) -
        (X_tilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
          (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p)) =
        ((0 - (reducedContLMI3 A_tilde P_tilde Pdot_tilde B_tilde - X_tilde)) ⊗ₖ
          (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
          (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p) := by
      ext x y
      simp [sub_mul]
    rw [hsub]
    exact (hpsd.kronecker Matrix.PosSemidef.one).submatrix _
  · intro v₀ v₁ w₀
    rw [quadraticSupplyRate_def, dotProduct_submatrix_equiv_mulVec_cont,
      sumElim_stackTwo_stackOne_comp_symm]

/-- Entrywise derivative of a Kronecker-lifted matrix family `τ ↦ M(τ) ⊗ₖ 1`. -/
theorem hasDerivAt_kronecker_one_apply {m n p : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin n) ℝ} {Mdot : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun τ ↦ M τ i j) (Mdot i j) t)
    (ij : Fin m × Fin p) (kl : Fin n × Fin p) :
    HasDerivAt (fun τ ↦ (M τ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) ij kl)
      ((Mdot ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) ij kl) t := by
  simpa only [Matrix.kroneckerMap_apply] using
    (hM ij.1 kl.1).mul_const ((1 : Matrix (Fin p) (Fin p) ℝ) ij.2 kl.2)

end ContDissipativity

/-! ### Su–Boyd–Candès Accelerated ODE, Zero LMI Identity, and $O(1 / t^2)$ Rate -/

section SuBoydCandesODE

/-- Predicate asserting that `(Y, Ydot, Yddot)` satisfies the Su–Boyd–Candès second-order
differential equation `Yddot(t) + (3 / t) • Ydot(t) + gradient f (Y(t)) = 0` on `s : Set ℝ`. -/
def IsSuBoydCandesTrajectoryOn {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (Y Ydot Yddot : ℝ → EuclideanSpace ℝ (Fin p)) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt Y (Ydot t) t ∧ HasDerivAt Ydot (Yddot t) t ∧
    Yddot t + (3 / t) • Ydot t + gradient f (Y t) = 0

theorem isSuBoydCandesTrajectoryOn_def {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (Y Ydot Yddot : ℝ → EuclideanSpace ℝ (Fin p)) (s : Set ℝ) :
    IsSuBoydCandesTrajectoryOn f Y Ydot Yddot s =
      (∀ t ∈ s, HasDerivAt Y (Ydot t) t ∧ HasDerivAt Ydot (Yddot t) t ∧
        Yddot t + (3 / t) • Ydot t + gradient f (Y t) = 0) := rfl

@[simp, grind =]
theorem isSuBoydCandesTrajectoryOn_iff {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y Ydot Yddot : ℝ → EuclideanSpace ℝ (Fin p)} {s : Set ℝ} :
    IsSuBoydCandesTrajectoryOn f Y Ydot Yddot s ↔
      ∀ t ∈ s, HasDerivAt Y (Ydot t) t ∧ HasDerivAt Ydot (Yddot t) t ∧
        Yddot t + (3 / t) • Ydot t + gradient f (Y t) = 0 := Iff.rfl

/-- Su–Boyd–Candès second-order ODE trajectory predicate on the positive half-line `Set.Ioi 0`
(`(0, ∞)`). -/
def IsSuBoydCandesTrajectory {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (Y Ydot Yddot : ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  IsSuBoydCandesTrajectoryOn f Y Ydot Yddot (Set.Ioi 0)

theorem isSuBoydCandesTrajectory_def {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (Y Ydot Yddot : ℝ → EuclideanSpace ℝ (Fin p)) :
    IsSuBoydCandesTrajectory f Y Ydot Yddot =
      IsSuBoydCandesTrajectoryOn f Y Ydot Yddot (Set.Ioi 0) := rfl

@[simp, grind =]
theorem isSuBoydCandesTrajectory_iff_on {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y Ydot Yddot : ℝ → EuclideanSpace ℝ (Fin p)} :
    IsSuBoydCandesTrajectory f Y Ydot Yddot ↔
      IsSuBoydCandesTrajectoryOn f Y Ydot Yddot (Set.Ioi 0) := Iff.rfl

/-- Reduced `2 × 2` state-transition template `[-3 / t, 0; 1, 0]` for the Su–Boyd–Candès ODE. -/
noncomputable def sbcATilde (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-3 / t, 0], ![1, 0]]

theorem sbcATilde_def (t : ℝ) :
    sbcATilde t = Matrix.of ![![-3 / t, 0], ![1, 0]] := rfl

@[simp, grind =] theorem sbcATilde_zero_zero (t : ℝ) : sbcATilde t 0 0 = -3 / t := rfl
@[simp, grind =] theorem sbcATilde_zero_one (t : ℝ) : sbcATilde t 0 1 = 0 := rfl
@[simp, grind =] theorem sbcATilde_one_zero (t : ℝ) : sbcATilde t 1 0 = 1 := rfl
@[simp, grind =] theorem sbcATilde_one_one (t : ℝ) : sbcATilde t 1 1 = 0 := rfl

/-- Reduced `2 × 1` input template `[-1; 0]` for the Su–Boyd–Candès ODE. -/
def sbcBTilde : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![-1], ![0]]

theorem sbcBTilde_def : sbcBTilde = Matrix.of ![![-1], ![0]] := rfl

@[simp, grind =] theorem sbcBTilde_zero_zero : sbcBTilde 0 0 = -1 := rfl
@[simp, grind =] theorem sbcBTilde_one_zero : sbcBTilde 1 0 = 0 := rfl

/-- Kronecker-lifted state matrix `A(t) = sbcATilde t ⊗ₖ I_p` on `Fin 2 × Fin p`. -/
noncomputable def sbcAMatrix (p : ℕ) (t : ℝ) : Matrix (Fin 2 × Fin p) (Fin 2 × Fin p) ℝ :=
  sbcATilde t ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)

theorem sbcAMatrix_def (p : ℕ) (t : ℝ) :
    sbcAMatrix p t = sbcATilde t ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := rfl

/-- Kronecker-lifted input matrix `B = sbcBTilde ⊗ₖ I_p` from `Fin 1 × Fin p` to `Fin 2 × Fin p`. -/
def sbcBMatrix (p : ℕ) : Matrix (Fin 2 × Fin p) (Fin 1 × Fin p) ℝ :=
  sbcBTilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)

theorem sbcBMatrix_def (p : ℕ) :
    sbcBMatrix p = sbcBTilde ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := rfl

/-- Stacked state vector `Λ(t) = [Ydot(t); Y(t) - xStar]` of the Su–Boyd–Candès ODE. -/
def sbcState {p : ℕ} (xStar : EuclideanSpace ℝ (Fin p))
    (Y Ydot : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) : Fin 2 × Fin p → ℝ :=
  stackTwo (Ydot t) (Y t - xStar)

theorem sbcState_def {p : ℕ} (xStar : EuclideanSpace ℝ (Fin p))
    (Y Ydot : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    sbcState xStar Y Ydot t = stackTwo (Ydot t) (Y t - xStar) := rfl

/-- Stacked gradient input signal `W(t) = [gradient f (Y(t))]` of the Su–Boyd–Candès ODE. -/
noncomputable def sbcInput {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (Y : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) : Fin 1 × Fin p → ℝ :=
  stackOne (gradient f (Y t))

theorem sbcInput_def {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (Y : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    sbcInput f Y t = stackOne (gradient f (Y t)) := rfl

private lemma hasDerivAt_stackTwo {p : ℕ} {u v : ℝ → EuclideanSpace ℝ (Fin p)}
    {u' v' : EuclideanSpace ℝ (Fin p)} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ stackTwo (u τ) (v τ)) (stackTwo u' v') t := by
  rw [hasDerivAt_pi]
  rintro ⟨i, r⟩
  fin_cases i
  · exact (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      hu
  · exact (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      hv

/-- LTV state-space realization of the Su–Boyd–Candès second-order ODE: for
`Λ(t) = [Ydot(t); Y(t) - xStar]` and `W(t) = [gradient f (Y(t))]`, any trajectory of
`IsSuBoydCandesTrajectoryOn f Y Ydot Yddot s` satisfies
`IsContLTVTrajectoryOn (sbcAMatrix p) (fun _ ↦ sbcBMatrix p) Λ W s`. -/
theorem isContLTVTrajectoryOn_sbc {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y Ydot Yddot : ℝ → EuclideanSpace ℝ (Fin p)} {s : Set ℝ}
    (kode : IsSuBoydCandesTrajectoryOn f Y Ydot Yddot s)
    (xStar : EuclideanSpace ℝ (Fin p)) :
    IsContLTVTrajectoryOn (sbcAMatrix p) (fun _ ↦ sbcBMatrix p)
      (sbcState xStar Y Ydot) (sbcInput f Y) s := by
  intro t ht
  obtain ⟨hY, hYdot, heq⟩ := kode t ht
  have hd : HasDerivAt (sbcState xStar Y Ydot) (stackTwo (Yddot t) (Ydot t)) t :=
    hasDerivAt_stackTwo hYdot (hY.sub_const xStar)
  refine hd.congr_deriv ?_
  simp only [sbcAMatrix_def, sbcBMatrix_def, sbcState_def, sbcInput_def, stackTwo_def, stackOne_def,
    kronecker_one_mulVec_stackVec, ← stackVec_add, stackVec_ext_iff]
  ext i r
  have hYddot : Yddot t = -((3 / t) • Ydot t) - gradient f (Y t) := by
    calc Yddot t = (Yddot t + (3 / t) • Ydot t + gradient f (Y t)) -
          (3 / t) • Ydot t - gradient f (Y t) := by abel
      _ = -((3 / t) • Ydot t) - gradient f (Y t) := by rw [heq, zero_sub]
  fin_cases i
  · simp [Fin.sum_univ_two, sbcATilde, sbcBTilde, hYddot]
    ring
  · simp [Fin.sum_univ_two]

/-- Reduced `3 × 3` quadratic supply-rate template
`-[0, 0, t² / 2; 0, 0, t; t² / 2, t, 0]` for the Su–Boyd–Candès ODE. -/
noncomputable def sbcXTilde (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -Matrix.of ![![0, 0, t ^ 2 / 2], ![0, 0, t], ![t ^ 2 / 2, t, 0]]

theorem sbcXTilde_def (t : ℝ) :
    sbcXTilde t = -Matrix.of ![![0, 0, t ^ 2 / 2], ![0, 0, t], ![t ^ 2 / 2, t, 0]] := rfl

/-- Symmetry of `sbcXTilde t`. -/
theorem isSymm_sbcXTilde (t : ℝ) : (sbcXTilde t).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sbcXTilde]

/-- Lifted block supply-rate matrix `X(t)` on `(Fin 2 × Fin p) ⊕ (Fin 1 × Fin p)` for the
Su–Boyd–Candès ODE. -/
noncomputable def sbcXMatrix (p : ℕ) (t : ℝ) :
    Matrix ((Fin 2 × Fin p) ⊕ (Fin 1 × Fin p)) ((Fin 2 × Fin p) ⊕ (Fin 1 × Fin p)) ℝ :=
  (sbcXTilde t ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
    (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p)

theorem sbcXMatrix_def (p : ℕ) (t : ℝ) :
    sbcXMatrix p t =
      (sbcXTilde t ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (blockTwoOneProdEquiv p) (blockTwoOneProdEquiv p) := rfl

/-- Symmetry of `sbcXMatrix p t`. -/
theorem isSymm_sbcXMatrix (p : ℕ) (t : ℝ) : (sbcXMatrix p t).IsSymm := by
  have hsym : (sbcXTilde t ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).IsSymm := by
    rw [Matrix.IsSymm, cont_transpose_kronecker_one, (isSymm_sbcXTilde t).eq]
  exact hsym.submatrix _

/-- Explicit evaluation of `quadraticSupplyRate (sbcXMatrix p t)` on stacked vectors
`stackTwo v u` and `stackOne w`. -/
theorem quadraticSupplyRate_sbcXMatrix {p : ℕ} (t : ℝ)
    (v u w : EuclideanSpace ℝ (Fin p)) :
    quadraticSupplyRate (sbcXMatrix p t) (stackTwo v u) (stackOne w) =
      -(t ^ 2 * ⟪v, w⟫_ℝ + 2 * t * ⟪u, w⟫_ℝ) := by
  rw [quadraticSupplyRate_def, sbcXMatrix_def, dotProduct_submatrix_equiv_mulVec_cont,
    sumElim_stackTwo_stackOne_comp_symm, dotProduct_stackThree_kronecker_one]
  simp only [sbcXTilde, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Time-scaled potential energy `G(Y, t) = t² (f(Y(t)) - f(xStar))` for the Su–Boyd–Candès ODE. -/
def sbcHiddenEnergy {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin p)) (Y : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) : ℝ :=
  t ^ 2 * (f (Y t) - f xStar)

theorem sbcHiddenEnergy_def {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin p)) (Y : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    sbcHiddenEnergy f xStar Y t = t ^ 2 * (f (Y t) - f xStar) := rfl

@[simp, grind =]
theorem sbcHiddenEnergy_apply {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin p)) (Y : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    sbcHiddenEnergy f xStar Y t = t ^ 2 * (f (Y t) - f xStar) := rfl

/-- Nonnegativity `0 ≤ f x - f xStar` and `0 ≤ sbcHiddenEnergy f xStar Y t` for a differentiable
convex function `f` at a stationary point `gradient f xStar = 0`. -/
theorem sbcHiddenEnergy_nonneg {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hxStar : gradient f xStar = 0) (Y : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    0 ≤ f (Y t) - f xStar ∧ 0 ≤ sbcHiddenEnergy f xStar Y t := by
  have hmin : IsMinOn f Set.univ xStar :=
    (gradient_eq_zero_iff_isMinOn hf_conv hf_diff xStar).mp hxStar
  have hfgap : 0 ≤ f (Y t) - f xStar := sub_nonneg.mpr (hmin (mem_univ (Y t)))
  exact ⟨hfgap, mul_nonneg (sq_nonneg t) hfgap⟩

/-- Total time derivative of `sbcHiddenEnergy f xStar Y` along a differentiable curve `Y` at `t`. -/
theorem hasDerivAt_sbcHiddenEnergy {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y : ℝ → EuclideanSpace ℝ (Fin p)} {Ydot : EuclideanSpace ℝ (Fin p)}
    (hf_diff : Differentiable ℝ f) (xStar : EuclideanSpace ℝ (Fin p)) {t : ℝ}
    (hY : HasDerivAt Y Ydot t) :
    HasDerivAt (sbcHiddenEnergy f xStar Y)
      (2 * t * (f (Y t) - f xStar) + t ^ 2 * ⟪gradient f (Y t), Ydot⟫_ℝ) t := by
  have ht2 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t :=
    (hasDerivAt_pow 2 t).congr_deriv (by ring)
  have hf_fderiv : HasFDerivAt f (innerSL ℝ (gradient f (Y t))) (Y t) := by
    have h := (hasGradientAt_iff_hasFDerivAt).mp (hf_diff (Y t)).hasGradientAt
    exact h.congr_fderiv (by ext u; rfl)
  have hfY : HasDerivAt (fun τ ↦ f (Y τ)) ⟪gradient f (Y t), Ydot⟫_ℝ t := by
    simpa [Function.comp_def] using hf_fderiv.comp_hasDerivAt t hY
  have hfsub : HasDerivAt (fun τ ↦ f (Y τ) - f xStar) ⟪gradient f (Y t), Ydot⟫_ℝ t :=
    hfY.sub_const (f xStar)
  exact ht2.fun_mul hfsub

/-- First-order convexity inequality `2 t (f(y) - f(xStar)) ≤ 2 t ⟪y - xStar, gradient f y⟫_ℝ` for
`0 ≤ t` and any differentiable convex function `f`. -/
theorem sbc_convexity_two_mul_le {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {t : ℝ} (ht : 0 ≤ t) (xStar y : EuclideanSpace ℝ (Fin p)) :
    2 * t * (f y - f xStar) ≤ 2 * t * ⟪y - xStar, gradient f y⟫_ℝ := by
  have hfd : HasFDerivAt f (innerSL ℝ (gradient f y)) y := by
    have h := (hasGradientAt_iff_hasFDerivAt).mp (hf_diff y).hasGradientAt
    exact h.congr_fderiv (by ext u; rfl)
  have htan := hf_conv.add_inner_le_of_hasFDerivAt hfd xStar
  have hgap : f y - f xStar ≤ ⟪y - xStar, gradient f y⟫_ℝ := by
    have hin : ⟪gradient f y, xStar - y⟫_ℝ = -⟪y - xStar, gradient f y⟫_ℝ := by
      rw [show xStar - y = -(y - xStar) by abel, inner_neg_right, real_inner_comm]
    linarith
  exact mul_le_mul_of_nonneg_left hgap (by positivity)

/-- Supply-rate upper bound `S(Λ(t), W(t), t) ≤ -d/dt G(Y(t), t)` for `0 ≤ t` and any
differentiable convex function `f`. -/
theorem sbc_supply_le_neg_hiddenEnergy_deriv {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y Ydot : ℝ → EuclideanSpace ℝ (Fin p)} {t : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (ht : 0 ≤ t)
    (xStar : EuclideanSpace ℝ (Fin p)) :
    quadraticSupplyRate (sbcXMatrix p t) (sbcState xStar Y Ydot t) (sbcInput f Y t) ≤
      -(2 * t * (f (Y t) - f xStar) + t ^ 2 * ⟪gradient f (Y t), Ydot t⟫_ℝ) := by
  rw [sbcState_def, sbcInput_def, quadraticSupplyRate_sbcXMatrix,
    real_inner_comm (Ydot t) (gradient f (Y t))]
  linarith [sbc_convexity_two_mul_le hf_conv hf_diff ht xStar (Y t)]

/-- Rank-one factor row `[t / 2, 1]` generating the Su–Boyd–Candès storage matrix `sbcPTilde t`. -/
noncomputable def sbcFactorRow (t : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![t / 2, 1]]

theorem sbcFactorRow_def (t : ℝ) :
    sbcFactorRow t = Matrix.of ![![t / 2, 1]] := rfl

/-- Reduced `2 × 2` storage matrix `[t² / 2, t; t, 2]` for the Su–Boyd–Candès ODE. -/
noncomputable def sbcPTilde (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![t ^ 2 / 2, t], ![t, 2]]

theorem sbcPTilde_def (t : ℝ) :
    sbcPTilde t = Matrix.of ![![t ^ 2 / 2, t], ![t, 2]] := rfl

@[simp, grind =] theorem sbcPTilde_zero_zero (t : ℝ) : sbcPTilde t 0 0 = t ^ 2 / 2 := rfl
@[simp, grind =] theorem sbcPTilde_zero_one (t : ℝ) : sbcPTilde t 0 1 = t := rfl
@[simp, grind =] theorem sbcPTilde_one_zero (t : ℝ) : sbcPTilde t 1 0 = t := rfl
@[simp, grind =] theorem sbcPTilde_one_one (t : ℝ) : sbcPTilde t 1 1 = 2 := rfl

/-- Reduced `2 × 2` derivative matrix `[t, 1; 1, 0]` of `sbcPTilde`. -/
def sbcPdotTilde (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![t, 1], ![1, 0]]

theorem sbcPdotTilde_def (t : ℝ) :
    sbcPdotTilde t = Matrix.of ![![t, 1], ![1, 0]] := rfl

/-- Rank-one outer-product factorization `sbcPTilde t = 2 • ([t / 2, 1]ᵀ * [t / 2, 1])`. -/
theorem sbcPTilde_eq_two_smul_mul (t : ℝ) :
    sbcPTilde t = (2 : ℝ) • ((sbcFactorRow t)ᵀ * sbcFactorRow t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sbcPTilde, sbcFactorRow, Matrix.mul_apply] <;> ring

/-- Symmetry of `sbcPTilde t`. -/
theorem isSymm_sbcPTilde (t : ℝ) : (sbcPTilde t).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Positive semidefiniteness `0 ≤ sbcPTilde t` for all `t : ℝ`. -/
theorem sbcPTilde_nonneg (t : ℝ) : 0 ≤ sbcPTilde t := by
  rw [Matrix.le_iff, sub_zero]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; exact isSymm_sbcPTilde t
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, sbcPTilde_zero_zero,
      sbcPTilde_zero_one, sbcPTilde_one_zero, sbcPTilde_one_one]
    rw [show z 0 * (t ^ 2 / 2 * z 0 + t * z 1) + z 1 * (t * z 0 + 2 * z 1) =
      2 * (t / 2 * z 0 + z 1) ^ 2 by ring]
    positivity

/-- Entrywise time derivative `HasDerivAt (fun τ ↦ sbcPTilde τ i j) (sbcPdotTilde t i j) t`. -/
theorem hasDerivAt_sbcPTilde (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun τ ↦ sbcPTilde τ i j) (sbcPdotTilde t i j) t := by
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) t t
    exact ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv (by ring)
  · change HasDerivAt (fun τ : ℝ ↦ τ) 1 t
    exact hasDerivAt_id' t
  · change HasDerivAt (fun τ : ℝ ↦ τ) 1 t
    exact hasDerivAt_id' t
  · change HasDerivAt (fun _ : ℝ ↦ (2 : ℝ)) 0 t
    exact hasDerivAt_const t (2 : ℝ)

/-- Kronecker-lifted storage matrix `P(t) = sbcPTilde t ⊗ₖ I_p` on `Fin 2 × Fin p`. -/
noncomputable def sbcPMatrix (p : ℕ) (t : ℝ) : Matrix (Fin 2 × Fin p) (Fin 2 × Fin p) ℝ :=
  sbcPTilde t ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)

theorem sbcPMatrix_def (p : ℕ) (t : ℝ) :
    sbcPMatrix p t = sbcPTilde t ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := rfl

/-- Kronecker-lifted storage derivative matrix `Pdot(t) = sbcPdotTilde t ⊗ₖ I_p`. -/
def sbcPdotMatrix (p : ℕ) (t : ℝ) : Matrix (Fin 2 × Fin p) (Fin 2 × Fin p) ℝ :=
  sbcPdotTilde t ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)

theorem sbcPdotMatrix_def (p : ℕ) (t : ℝ) :
    sbcPdotMatrix p t = sbcPdotTilde t ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := rfl

/-- Positive semidefiniteness `0 ≤ sbcPMatrix p t` for all `t : ℝ`. -/
theorem sbcPMatrix_nonneg (p : ℕ) (t : ℝ) : 0 ≤ sbcPMatrix p t :=
  ((sbcPTilde_nonneg t).posSemidef.kronecker Matrix.PosSemidef.one).nonneg

/-- Entrywise time derivative of `sbcPMatrix p`. -/
theorem hasDerivAt_sbcPMatrix (p : ℕ) (t : ℝ) (ij kl : Fin 2 × Fin p) :
    HasDerivAt (fun τ ↦ sbcPMatrix p τ ij kl) (sbcPdotMatrix p t ij kl) t :=
  hasDerivAt_kronecker_one_apply (hasDerivAt_sbcPTilde t) ij kl

/-- Exact squared-norm identity `quadraticStorage (sbcPMatrix p t) (stackTwo v u) =
2 * ‖u + (t / 2) • v‖ ^ 2`. -/
theorem quadraticStorage_sbcPMatrix_stackTwo {p : ℕ} (t : ℝ)
    (v u : EuclideanSpace ℝ (Fin p)) :
    quadraticStorage (sbcPMatrix p t) (stackTwo v u) = 2 * ‖u + (t / 2) • v‖ ^ 2 := by
  rw [sbcPMatrix_def, quadraticStorage_kronecker_one_stackTwo,
    sbcPTilde_zero_zero, sbcPTilde_zero_one, sbcPTilde_one_zero, sbcPTilde_one_one,
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm u v]
  ring

/-- Evaluation of `quadraticStorage (sbcPMatrix p t)` on `sbcState xStar Y Ydot t` recovers the
squared norm `2 * ‖Y t + (t / 2) • Ydot t - xStar‖ ^ 2`. -/
theorem quadraticStorage_sbcPMatrix_sbcState {p : ℕ} (xStar : EuclideanSpace ℝ (Fin p))
    (Y Ydot : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    quadraticStorage (sbcPMatrix p t) (sbcState xStar Y Ydot t) =
      2 * ‖Y t + (t / 2) • Ydot t - xStar‖ ^ 2 := by
  rw [sbcState_def, quadraticStorage_sbcPMatrix_stackTwo,
    show Y t - xStar + (t / 2) • Ydot t = Y t + (t / 2) • Ydot t - xStar by abel]

/-- Exact vanishing `reducedContLMI3 (sbcATilde t) (sbcPTilde t) (sbcPdotTilde t) sbcBTilde -
sbcXTilde t = 0` of the reduced `3 × 3` differential LMI for every `t ≠ 0`. -/
theorem sbc_reducedContLMI3_eq_zero {t : ℝ} (ht : t ≠ 0) :
    reducedContLMI3 (sbcATilde t) (sbcPTilde t) (sbcPdotTilde t) sbcBTilde - sbcXTilde t = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reducedContLMI3, contLMIBlock, sbcATilde, sbcPTilde, sbcPdotTilde, sbcBTilde, sbcXTilde,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- Exact vanishing of the lifted continuous-time differential LMI matrix for the Su–Boyd–Candès
ODE at every `t ≠ 0`. -/
theorem sbc_contLMIBlock_eq_zero (p : ℕ) {t : ℝ} (ht : t ≠ 0) :
    contLMIBlock (sbcAMatrix p t) (sbcPMatrix p t) (sbcPdotMatrix p t) (sbcBMatrix p) -
      sbcXMatrix p t = 0 := by
  rw [sbcAMatrix_def, sbcPMatrix_def, sbcPdotMatrix_def, sbcBMatrix_def, sbcXMatrix_def,
    contLMIBlock_kronecker_one_eq_submatrix]
  have hred := sub_eq_zero.mp (sbc_reducedContLMI3_eq_zero ht)
  rw [hred, sub_self]

/-- Continuous-time dissipativity of the Su–Boyd–Candès LTV state-space dynamics on `Set.Ioi 0`
with respect to `sbcXMatrix p`. -/
theorem isContDissipativeOn_sbc (p : ℕ) :
    IsContDissipativeOn (sbcAMatrix p) (fun _ ↦ sbcBMatrix p)
      (fun x w t ↦ quadraticSupplyRate (sbcXMatrix p t) x w) (Set.Ioi 0) :=
  isContDissipativeOn_of_cont_lmi
    (fun t _ ↦ sbcPMatrix_nonneg p t)
    (fun t _ ↦ hasDerivAt_sbcPMatrix p t)
    (fun t ht ↦ by rw [sbc_contLMIBlock_eq_zero p (mem_Ioi.mp ht).ne'])

/-- Su–Boyd–Candès Lyapunov function
`𝒱(Y, t) = t² (f(Y(t)) - f(xStar)) + 2 ‖Y(t) + (t / 2) • Ydot(t) - xStar‖²`. -/
noncomputable def sbcLyapunov {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin p))
    (Y Ydot : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) : ℝ :=
  t ^ 2 * (f (Y t) - f xStar) + 2 * ‖Y t + (t / 2) • Ydot t - xStar‖ ^ 2

theorem sbcLyapunov_def {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin p))
    (Y Ydot : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    sbcLyapunov f xStar Y Ydot t =
      t ^ 2 * (f (Y t) - f xStar) + 2 * ‖Y t + (t / 2) • Ydot t - xStar‖ ^ 2 := rfl

@[simp, grind =]
theorem sbcLyapunov_apply {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin p))
    (Y Ydot : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    sbcLyapunov f xStar Y Ydot t =
      t ^ 2 * (f (Y t) - f xStar) + 2 * ‖Y t + (t / 2) • Ydot t - xStar‖ ^ 2 := rfl

/-- Decomposition `sbcLyapunov f xStar Y Ydot t = V(Λ(t), t) + G(Y(t), t)` recovering the
Su–Boyd–Candès Lyapunov function as the sum of the LMI quadratic storage and `sbcHiddenEnergy`. -/
theorem sbcLyapunov_eq_storage_add_hiddenEnergy {p : ℕ}
    (f : EuclideanSpace ℝ (Fin p) → ℝ) (xStar : EuclideanSpace ℝ (Fin p))
    (Y Ydot : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    sbcLyapunov f xStar Y Ydot t =
      quadraticStorage (sbcPMatrix p t) (sbcState xStar Y Ydot t) +
        sbcHiddenEnergy f xStar Y t := by
  rw [sbcLyapunov_def, quadraticStorage_sbcPMatrix_sbcState, sbcHiddenEnergy_def, add_comm]

/-- Nonpositivity of the total time derivative of `sbcLyapunov f xStar Y Ydot` along any
Su–Boyd–Candès trajectory at `t ∈ s` (`0 < t`), proved via the continuous-time dissipation
inequality (`cont_dissipation_ineq_of_lmi_at`) and the hidden-energy supply bound. -/
theorem sbcLyapunov_deriv_nonpos {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y Ydot Yddot : ℝ → EuclideanSpace ℝ (Fin p)} {s : Set ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (kode : IsSuBoydCandesTrajectoryOn f Y Ydot Yddot s)
    (xStar : EuclideanSpace ℝ (Fin p)) {t : ℝ} (ht : t ∈ s) (ht_pos : 0 < t) :
    ∃ dVcal : ℝ, HasDerivAt (sbcLyapunov f xStar Y Ydot) dVcal t ∧ dVcal ≤ 0 := by
  have hltv := isContLTVTrajectoryOn_sbc kode xStar t ht
  have hlmi : contLMIBlock (sbcAMatrix p t) (sbcPMatrix p t) (sbcPdotMatrix p t) (sbcBMatrix p) -
      sbcXMatrix p t ≤ 0 := by
    rw [sbc_contLMIBlock_eq_zero p ht_pos.ne']
  obtain ⟨_, hdV, hdV_le⟩ := cont_dissipation_ineq_of_lmi_at
    (sbcPMatrix_nonneg p t) (hasDerivAt_sbcPMatrix p t) hltv hlmi
  have hdG := hasDerivAt_sbcHiddenEnergy hf_diff xStar (kode t ht).1
  have hsup := sbc_supply_le_neg_hiddenEnergy_deriv (Y := Y) (Ydot := Ydot)
    hf_conv hf_diff ht_pos.le xStar
  have hsum := hdV.fun_add hdG
  have hfun : (fun τ ↦ quadraticStorage (sbcPMatrix p τ) (sbcState xStar Y Ydot τ) +
      sbcHiddenEnergy f xStar Y τ) = sbcLyapunov f xStar Y Ydot :=
    funext fun τ ↦ (sbcLyapunov_eq_storage_add_hiddenEnergy f xStar Y Ydot τ).symm
  rw [hfun] at hsum
  exact ⟨_, hsum, by linarith⟩

/-- Antitonicity of `sbcLyapunov f xStar Y Ydot` on `(0, ∞)` along any Su–Boyd–Candès trajectory
for a differentiable convex objective `f`. -/
theorem sbcLyapunov_antitoneOn {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y Ydot Yddot : ℝ → EuclideanSpace ℝ (Fin p)}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (kode : IsSuBoydCandesTrajectory f Y Ydot Yddot)
    (xStar : EuclideanSpace ℝ (Fin p)) :
    AntitoneOn (sbcLyapunov f xStar Y Ydot) (Set.Ioi 0) := by
  have hd : ∀ τ ∈ Set.Ioi (0 : ℝ),
      ∃ dVcal : ℝ, HasDerivAt (sbcLyapunov f xStar Y Ydot) dVcal τ ∧ dVcal ≤ 0 :=
    fun τ hτ ↦ sbcLyapunov_deriv_nonpos hf_conv hf_diff kode xStar hτ hτ
  have hcont : ContinuousOn (sbcLyapunov f xStar Y Ydot) (Set.Ioi 0) := by
    intro τ hτ
    rcases hd τ hτ with ⟨_, h1, _⟩
    exact h1.continuousAt.continuousWithinAt
  refine cont_lyapunov_antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont ?_
  rwa [isOpen_Ioi.interior_eq]

/-- Integrated $O(1 / t^2)$ convergence rate `f (Y t) - f xStar ≤ sbcLyapunov ... t₀ / t ^ 2` for
`0 < t₀ ≤ t` along any Su–Boyd–Candès trajectory on `(0, ∞)` for a differentiable convex function
`f` with critical point `gradient f xStar = 0`. -/
theorem sbc_sublinear_rate_inv_sq {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y Ydot Yddot : ℝ → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin p)}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hxStar : gradient f xStar = 0)
    (kode : IsSuBoydCandesTrajectory f Y Ydot Yddot)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    0 ≤ sbcLyapunov f xStar Y Ydot t ∧
      sbcLyapunov f xStar Y Ydot t ≤ sbcLyapunov f xStar Y Ydot t₀ ∧
      0 ≤ f (Y t) - f xStar ∧
      f (Y t) - f xStar ≤ sbcLyapunov f xStar Y Ydot t₀ / t ^ 2 := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have ⟨hfgap, hG_nn⟩ := sbcHiddenEnergy_nonneg hf_conv hf_diff hxStar Y t
  rw [sbcHiddenEnergy_def] at hG_nn
  have hnorm_nn : 0 ≤ 2 * ‖Y t + (t / 2) • Ydot t - xStar‖ ^ 2 := by positivity
  have hV_nn : 0 ≤ sbcLyapunov f xStar Y Ydot t := by
    rw [sbcLyapunov_def]; linarith
  have hV_le : sbcLyapunov f xStar Y Ydot t ≤ sbcLyapunov f xStar Y Ydot t₀ :=
    sbcLyapunov_antitoneOn hf_conv hf_diff kode xStar ht₀ ht_pos ht
  have ht2f : t ^ 2 * (f (Y t) - f xStar) ≤ sbcLyapunov f xStar Y Ydot t₀ := by
    rw [sbcLyapunov_def] at hV_le; linarith
  refine ⟨hV_nn, hV_le, hfgap, (le_div_iff₀' (sq_pos_of_pos ht_pos)).mpr ht2f⟩

end SuBoydCandesODE

/-! ### Autonomous Exponential-Scaling LMI Collapse and Quartic `ℝ²` Witness -/

section ExponentialCollapseAndWitness

/-- Entrywise derivative of an exponentially scaled constant matrix `τ ↦ exp(2 α τ) • P₀`. -/
theorem hasDerivAt_exp_smul_matrix {nΛ : Type*} (α : ℝ) (P₀ : Matrix nΛ nΛ ℝ)
    (t : ℝ) (i j : nΛ) :
    HasDerivAt (fun τ ↦ (Real.exp (2 * α * τ) • P₀) i j)
      (((2 * α * Real.exp (2 * α * t)) • P₀) i j) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * α * τ) (2 * α) t :=
    ((hasDerivAt_id' t).const_mul (2 * α)).congr_deriv (mul_one _)
  have hexp : HasDerivAt (fun τ ↦ Real.exp (2 * α * τ)) (2 * α * Real.exp (2 * α * t)) t :=
    hlin.exp.congr_deriv (mul_comm _ _)
  exact hexp.mul_const (P₀ i j)

/-- Exponential scaling identity factoring `exp(2 α t)` out of the continuous-time differential LMI
for autonomous `(A, B)` under `P(t) = exp(2 α t) • P₀` and `X(t) = exp(2 α t) • X₀`. -/
theorem contLMIBlock_collapse_exponential {nΛ nW : Type*} [Fintype nΛ]
    (A P₀ : Matrix nΛ nΛ ℝ) (B : Matrix nΛ nW ℝ)
    (X₀ : Matrix (nΛ ⊕ nW) (nΛ ⊕ nW) ℝ) (α t : ℝ) :
    contLMIBlock A (Real.exp (2 * α * t) • P₀)
        ((2 * α * Real.exp (2 * α * t)) • P₀) B - Real.exp (2 * α * t) • X₀ =
      Real.exp (2 * α * t) • (contLMIBlock A P₀ ((2 * α) • P₀) B - X₀) := by
  have hPdot : (2 * α * Real.exp (2 * α * t)) • P₀ =
      Real.exp (2 * α * t) • ((2 * α) • P₀) := by
    rw [smul_smul, mul_comm]
  rw [hPdot, contLMIBlock_smul, smul_sub]

/-- For any nonempty time set `s : Set ℝ`, the infinite family of exponentially scaled continuous
LMIs on `s` is equivalent to the single time-invariant LMI
`contLMIBlock A P₀ ((2 * α) • P₀) B - X₀ ≤ 0`. -/
theorem contLMIBlock_exponential_le_zero_iff {nΛ nW : Type*} [Fintype nΛ]
    {A P₀ : Matrix nΛ nΛ ℝ} {B : Matrix nΛ nW ℝ}
    {X₀ : Matrix (nΛ ⊕ nW) (nΛ ⊕ nW) ℝ} {α : ℝ} {s : Set ℝ} (hs : s.Nonempty) :
    (∀ t ∈ s,
        contLMIBlock A (Real.exp (2 * α * t) • P₀)
          ((2 * α * Real.exp (2 * α * t)) • P₀) B - Real.exp (2 * α * t) • X₀ ≤ 0) ↔
      contLMIBlock A P₀ ((2 * α) • P₀) B - X₀ ≤ 0 := by
  let M := contLMIBlock A P₀ ((2 * α) • P₀) B - X₀
  constructor
  · intro hall
    obtain ⟨t₀, ht₀⟩ := hs
    have h0 := hall t₀ ht₀
    rw [contLMIBlock_collapse_exponential, Matrix.le_iff] at h0
    have hneg : 0 - Real.exp (2 * α * t₀) • M = Real.exp (2 * α * t₀) • (0 - M) := by
      simp
    rw [hneg] at h0
    have hpsd : (0 - M).PosSemidef := by
      simpa [inv_smul_smul₀ (Real.exp_pos (2 * α * t₀)).ne'] using
        h0.smul (inv_nonneg.mpr (Real.exp_pos (2 * α * t₀)).le)
    exact Matrix.le_iff.mpr hpsd
  · intro hM t _
    rw [contLMIBlock_collapse_exponential, Matrix.le_iff]
    have hpsd : (0 - M).PosSemidef := Matrix.le_iff.mp hM
    have hneg : 0 - Real.exp (2 * α * t) • M = Real.exp (2 * α * t) • (0 - M) := by
      simp
    rw [hneg]
    exact hpsd.smul (Real.exp_pos (2 * α * t)).le

/-- Continuous-time exponential Lyapunov decay `quadraticStorage P₀ (Λ t) ≤
exp(-2 α t) * quadraticStorage P₀ (Λ 0)` for `t ≥ 0` from the single autonomous LMI
`contLMIBlock A P₀ ((2 * α) • P₀) B - X₀ ≤ 0` when `quadraticSupplyRate X₀ (Λ t) (W t) ≤ 0`. -/
theorem cont_exp_decay_of_autonomous_lmi {nΛ nW : Type*} [Fintype nΛ] [Fintype nW]
    {A P₀ : Matrix nΛ nΛ ℝ} {B : Matrix nΛ nW ℝ}
    {X₀ : Matrix (nΛ ⊕ nW) (nΛ ⊕ nW) ℝ} {α : ℝ}
    {Λ : ℝ → nΛ → ℝ} {W : ℝ → nW → ℝ}
    (hlmi : contLMIBlock A P₀ ((2 * α) • P₀) B - X₀ ≤ 0)
    (htraj : IsContLTVTrajectory (fun _ ↦ A) (fun _ ↦ B) Λ W)
    (hS : ∀ t : ℝ, 0 ≤ t → quadraticSupplyRate X₀ (Λ t) (W t) ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    quadraticStorage P₀ (Λ t) ≤ Real.exp (-2 * α * t) * quadraticStorage P₀ (Λ 0) := by
  have hlmi_t : ∀ τ ∈ Set.Ici (0 : ℝ),
      contLMIBlock A (Real.exp (2 * α * τ) • P₀)
        ((2 * α * Real.exp (2 * α * τ)) • P₀) B - Real.exp (2 * α * τ) • X₀ ≤ 0 :=
    (contLMIBlock_exponential_le_zero_iff ⟨0, le_rfl⟩).mpr hlmi
  have hd : ∀ τ ∈ Set.Ici (0 : ℝ),
      ∃ dV : ℝ,
        HasDerivAt (fun s ↦ quadraticStorage (Real.exp (2 * α * s) • P₀) (Λ s)) dV τ ∧ dV ≤ 0 := by
    intro τ hτ
    obtain ⟨hdV, hdV_le⟩ := cont_dissipation_ineq_of_lmi_nonpos_at
      (P := fun s ↦ Real.exp (2 * α * s) • P₀)
      (hasDerivAt_exp_smul_matrix α P₀ τ) (htraj τ hτ) (hlmi_t τ hτ)
    have hXτ : quadraticSupplyRate (Real.exp (2 * α * τ) • X₀) (Λ τ) (W τ) ≤ 0 := by
      rw [quadraticSupplyRate_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        ← quadraticSupplyRate_def]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hS τ hτ)
    exact ⟨_, hdV, hdV_le.trans hXτ⟩
  have hcont : ContinuousOn
      (fun s ↦ quadraticStorage (Real.exp (2 * α * s) • P₀) (Λ s)) (Set.Ici 0) := by
    intro τ hτ
    rcases hd τ hτ with ⟨_, h1, _⟩
    exact h1.continuousAt.continuousWithinAt
  have hanti : AntitoneOn
      (fun s ↦ quadraticStorage (Real.exp (2 * α * s) • P₀) (Λ s)) (Set.Ici 0) :=
    cont_lyapunov_antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
      (fun τ hτ ↦ hd τ (interior_subset hτ))
  have hle0 := hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  dsimp only at hle0
  have hscale : ∀ τ : ℝ,
      quadraticStorage (Real.exp (2 * α * τ) • P₀) (Λ τ) =
        Real.exp (2 * α * τ) * quadraticStorage P₀ (Λ τ) := by
    intro τ
    rw [quadraticStorage_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← quadraticStorage_def]
  rw [hscale t, hscale 0, mul_zero, Real.exp_zero, one_mul] at hle0
  have hmul := mul_le_mul_of_nonneg_left hle0 (Real.exp_pos (-2 * α * t)).le
  rwa [← mul_assoc, ← Real.exp_add, show -2 * α * t + 2 * α * t = 0 by ring,
    Real.exp_zero, one_mul] at hmul

/-- Non-quadratic convex quartic potential `f(x) = (1 / 4) ‖x‖ ^ 4` on `EuclideanSpace ℝ (Fin 2)`
whose Hessian vanishes at the origin (`m = 0`) and whose gradient grows cubically. -/
noncomputable def quarticPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * ‖x‖ ^ 4

theorem quarticPotential_def (x : EuclideanSpace ℝ (Fin 2)) :
    quarticPotential x = (1 / 4 : ℝ) * ‖x‖ ^ 4 := rfl

@[simp]
theorem quarticPotential_zero : quarticPotential 0 = 0 := by
  simp [quarticPotential]

/-- Pointwise gradient formula `HasGradientAt quarticPotential (‖x‖ ^ 2 • x) x` on `ℝ²`. -/
theorem hasGradientAt_quarticPotential (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt quarticPotential (‖x‖ ^ 2 • x) x := by
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hpow := (hsq.pow 2).const_mul (1 / 4 : ℝ)
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * (‖y‖ ^ 2) ^ 2) =
      quarticPotential := by
    funext y; simp only [quarticPotential]; ring
  rw [hfun] at hpow
  refine (hasGradientAt_iff_hasFDerivAt).mpr (hpow.congr_fderiv ?_)
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply, inner_smul_left,
    RCLike.conj_to_real, nsmul_eq_mul, smul_eq_mul]
  ring

/-- Global Fréchet differentiability of `quarticPotential` on `ℝ²`. -/
theorem differentiable_quarticPotential : Differentiable ℝ quarticPotential :=
  fun x ↦ (hasGradientAt_quarticPotential x).differentiableAt

/-- Explicit gradient identity `gradient quarticPotential x = ‖x‖ ^ 2 • x`. -/
@[simp]
theorem gradient_quarticPotential (x : EuclideanSpace ℝ (Fin 2)) :
    gradient quarticPotential x = ‖x‖ ^ 2 • x :=
  (hasGradientAt_quarticPotential x).gradient

/-- The origin `0 : EuclideanSpace ℝ (Fin 2)` is a critical point of `quarticPotential`. -/
theorem gradient_quarticPotential_zero : gradient quarticPotential 0 = 0 := by
  simp

/-- Global convexity of `quarticPotential` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_quarticPotential : ConvexOn ℝ Set.univ quarticPotential := by
  refine strongConvexOn_zero.mp
    ((strongConvexOn_univ_iff_gradient_lower_bound differentiable_quarticPotential).mpr ?_)
  intro x y
  simp only [quarticPotential_def, gradient_quarticPotential, zero_div, zero_mul, add_zero,
    inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hcs : ⟪y, x⟫_ℝ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
  have hyn : 0 ≤ ‖y‖ := norm_nonneg y
  have hxn : 0 ≤ ‖x‖ := norm_nonneg x
  have hprod : ‖y‖ ^ 2 * ⟪y, x⟫_ℝ ≤ ‖y‖ ^ 3 * ‖x‖ := by nlinarith [sq_nonneg ‖y‖]
  have hpoly : 0 ≤ (1 / 4 : ℝ) * (‖x‖ - ‖y‖) ^ 2 * (‖x‖ ^ 2 + 2 * ‖x‖ * ‖y‖ + 3 * ‖y‖ ^ 2) := by
    positivity
  linarith

/-- Unit vector `(3 / 5, 4 / 5) ∈ ℝ²` with both coordinates nonzero. -/
noncomputable def quarticUnitVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 / 5, 4 / 5]

theorem quarticUnitVec_def :
    quarticUnitVec = WithLp.toLp 2 ![3 / 5, 4 / 5] := rfl

private lemma norm_sq_quarticUnitVec : ‖quarticUnitVec‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [quarticUnitVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Closed-form trajectory `Y(t) = t⁻¹ • (3 / 5, 4 / 5)` solving the nonlinear Su–Boyd–Candès ODE
for `quarticPotential` on `(0, ∞)`. -/
noncomputable def quarticTrajectory (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  t⁻¹ • quarticUnitVec

theorem quarticTrajectory_def (t : ℝ) :
    quarticTrajectory t = t⁻¹ • quarticUnitVec := rfl

/-- Velocity `Ydot(t) = -(t ^ 2)⁻¹ • (3 / 5, 4 / 5)` of `quarticTrajectory`. -/
noncomputable def quarticVel (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (-(t ^ 2)⁻¹) • quarticUnitVec

theorem quarticVel_def (t : ℝ) :
    quarticVel t = (-(t ^ 2)⁻¹) • quarticUnitVec := rfl

/-- Acceleration `Yddot(t) = (2 / t ^ 3) • (3 / 5, 4 / 5)` of `quarticTrajectory`. -/
noncomputable def quarticAcc (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (2 / t ^ 3) • quarticUnitVec

theorem quarticAcc_def (t : ℝ) :
    quarticAcc t = (2 / t ^ 3) • quarticUnitVec := rfl

/-- Exact satisfaction of the nonlinear Su–Boyd–Candès ODE
`Yddot(t) + (3 / t) • Ydot(t) + gradient quarticPotential (Y(t)) = 0` on `(0, ∞)` by
`quarticTrajectory`. -/
theorem isSuBoydCandesTrajectory_quartic :
    IsSuBoydCandesTrajectory quarticPotential quarticTrajectory quarticVel quarticAcc := by
  intro t ht
  have ht_ne : t ≠ 0 := (mem_Ioi.mp ht).ne'
  have hY : HasDerivAt quarticTrajectory (quarticVel t) t :=
    (hasDerivAt_inv ht_ne).smul_const quarticUnitVec
  have hYdot : HasDerivAt quarticVel (quarticAcc t) t := by
    have hsc : HasDerivAt (fun τ : ℝ ↦ -(τ ^ 2)⁻¹) (2 / t ^ 3) t := by
      have hp := ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht_ne)).neg
      refine hp.congr_deriv ?_
      field_simp
      ring
    exact hsc.smul_const quarticUnitVec
  refine ⟨hY, hYdot, ?_⟩
  have hnorm : ‖quarticTrajectory t‖ ^ 2 = (t ^ 2)⁻¹ := by
    rw [quarticTrajectory, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_quarticUnitVec,
      mul_one, inv_pow]
  rw [gradient_quarticPotential, hnorm, quarticTrajectory, quarticVel, quarticAcc, smul_smul,
    smul_smul, ← add_smul, ← add_smul]
  have hzero : 2 / t ^ 3 + 3 / t * -(t ^ 2)⁻¹ + (t ^ 2)⁻¹ * t⁻¹ = 0 := by
    field_simp
    ring
  rw [hzero, zero_smul]

/-- Non-vacuous `ℝ²` instantiation of the Su–Boyd–Candès dissipative Lyapunov analysis and
$O(1 / t^2)$ sublinear convergence bound on the non-quadratic, non-strongly-convex potential
`quarticPotential`. -/
theorem sbc_quartic_witness :
    ConvexOn ℝ Set.univ quarticPotential ∧
      Differentiable ℝ quarticPotential ∧
      gradient quarticPotential 0 = 0 ∧
      quarticTrajectory 1 ≠ 0 ∧
      IsSuBoydCandesTrajectory quarticPotential quarticTrajectory quarticVel quarticAcc ∧
      ∀ t : ℝ, 1 ≤ t →
        quarticPotential (quarticTrajectory t) ≤
          sbcLyapunov quarticPotential 0 quarticTrajectory quarticVel 1 / t ^ 2 := by
  have hne : quarticTrajectory 1 ≠ 0 := by
    intro h0
    have hc : (quarticTrajectory 1).ofLp 0 = 0 := by rw [h0]; rfl
    simp only [quarticTrajectory, inv_one, one_smul, quarticUnitVec, WithLp.ofLp_toLp,
      Matrix.cons_val_zero] at hc
    norm_num at hc
  refine ⟨convexOn_quarticPotential, differentiable_quarticPotential,
    gradient_quarticPotential_zero, hne, isSuBoydCandesTrajectory_quartic, fun t ht ↦ ?_⟩
  have hrate := (sbc_sublinear_rate_inv_sq convexOn_quarticPotential differentiable_quarticPotential
    gradient_quarticPotential_zero isSuBoydCandesTrajectory_quartic zero_lt_one ht).2.2.2
  rwa [quarticPotential_zero, sub_zero] at hrate

end ExponentialCollapseAndWitness

end Papers.arxiv_1706_04381
