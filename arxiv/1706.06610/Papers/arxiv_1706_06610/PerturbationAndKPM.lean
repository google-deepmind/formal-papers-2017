module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanzhe Xi, Ruipeng Li, Yousef Saad, "Fast
   computation of spectral densities for generalized eigenvalue problems", arXiv:1706.06610 (v1),
   https://arxiv.org/abs/1706.06610. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1706_06610.ShiftedInverseBounds
public import Papers.arxiv_1706_06610.PencilFoundations
public import PaperLib.Probability.Concentration.HansonWright.Hutchinson

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import Mathlib.Probability.Independence.Integration

/-!
# Matrix Chebyshev Perturbation Analysis and the Kernel Polynomial Method

This module formalizes under standard Lean axioms the matrix Chebyshev approximations to
$B^{-1}$ and $B^{-1/2}$, the eigenvalue perturbation analysis of the modified problem
$g_{k_1}(B) A \tilde{x} = \tilde{\lambda} \tilde{x}$ (including a concrete $2 \times 2$
counterexample to the unamended hypothesis in Theorem 2.6 and sharp repaired perturbation bounds),
and both the standard and generalized Kernel Polynomial Method (KPM) from Section 2.3 and Section 3
of `arXiv:1706.06610v1`.

## Main declarations

* `Papers.arxiv_1706_06610.rescaledMatrix`, `Papers.arxiv_1706_06610.chebyshevInvApprox`,
  `Papers.arxiv_1706_06610.chebyshevInvSqrtApprox`,
  `Papers.arxiv_1706_06610.norm_inv_sub_chebyshevInvApprox_le`,
  `Papers.arxiv_1706_06610.norm_inv_cfcSqrt_sub_chebyshevInvSqrtApprox_le`,
  `Papers.arxiv_1706_06610.norm_inv_sub_chebyshevInvApprox_le_bernstein`,
  `Papers.arxiv_1706_06610.norm_inv_cfcSqrt_sub_chebyshevInvSqrtApprox_le_bernstein`: affine
  spectral rescaling $(M - c I) / h$, matrix Chebyshev approximations to $B^{-1}$ and $B^{-1/2}$,
  and $\ell^2$ operator-norm error bounds.
* `Papers.arxiv_1706_06610.perturb_unamended_counterexample`,
  `Papers.arxiv_1706_06610.posDef_of_norm_inv_sub_le`,
  `Papers.arxiv_1706_06610.norm_inv_sub_le_of_norm_inv_sub_le`,
  `Papers.arxiv_1706_06610.abs_pencilEigenvalues_chebyshevInvApprox_sub_le`,
  `Papers.arxiv_1706_06610.abs_pencilEigenvalues_chebyshevInvApprox_sub_le_of_tau_lt`,
  `Papers.arxiv_1706_06610.abs_pencilEigenvalues_chebyshevInvApprox_sub_le_bernstein`:
  $2 \times 2$ counterexample to unamended Theorem 2.6, positive definiteness of $g_{k_1}(B)$,
  inverse perturbation bound $\|g_{k_1}(B)^{-1} - B\|_2 \le \|B\|_2^2 \tau / (1 - \|B\|_2 \tau)$,
  and sharp repaired eigenvalue perturbation bounds for $g_{k_1}(B) A$.
* `Papers.arxiv_1706_06610.kpmMoment`, `Papers.arxiv_1706_06610.kpmMoment_eq_re_trace`,
  `Papers.arxiv_1706_06610.kpmSampleTraceEst`, `Papers.arxiv_1706_06610.kpmSampleMomentEst`,
  `Papers.arxiv_1706_06610.integral_kpmSampleMomentEst_eq_kpmMoment`,
  `Papers.arxiv_1706_06610.chebyshevVecIter`, `Papers.arxiv_1706_06610.kpmApproxDOS`,
  `Papers.arxiv_1706_06610.integral_kpmApproxDOS_mul_eval_eq`,
  `Papers.arxiv_1706_06610.abs_integral_kpmApproxDOS_sub_pencilDOSPairing_le`,
  `Papers.arxiv_1706_06610.exists_abs_eigenvaluesInc_sub_le_norm_residual`: standard KPM
  moments, stochastic Hutchinson estimators, three-term recurrence, polynomial moment exactness,
  $O(\rho^{-m})$ Bernstein-ellipse weak convergence, and Ritz residual eigenvalue inclusion.
* `Papers.arxiv_1706_06610.chebyshevVecIter_rescaledMatrix_inv_mul_eq`,
  `Papers.arxiv_1706_06610.dotProduct_chebyshevVecIter_pencilSymmetrized_eq_bInner`,
  `Papers.arxiv_1706_06610.chebyshevVecIter_rescaledMatrix_cholesky_eq`,
  `Papers.arxiv_1706_06610.dotProduct_chebyshevVecIter_choleskySymmetrized_eq_bInner`,
  `Papers.arxiv_1706_06610.genKpmMoment`, `Papers.arxiv_1706_06610.genKpmMoment_eq_re_trace`:
  generalized KPM single-$B^{-1}$ transformed recurrences and moment trace formulas.

## Source correspondence

`gdos.tex` (`arXiv:1706.06610v1`, Section 2.3 and Section 3, lines 723--1028):
* Equations (2.21)--(2.23) and (3.7)--(3.8): `rescaledMatrix`,
  `chebyshevInvApprox`, `chebyshevInvSqrtApprox`, `norm_inv_sub_chebyshevInvApprox_le`,
  `norm_inv_cfcSqrt_sub_chebyshevInvSqrtApprox_le`.
* Theorem 2.6, equations (2.25) and (2.27): `perturb_unamended_counterexample`,
  `norm_inv_sub_le_of_norm_inv_sub_le`, `abs_pencilEigenvalues_chebyshevInvApprox_sub_le`,
  `abs_pencilEigenvalues_chebyshevInvApprox_sub_le_of_tau_lt`,
  `abs_pencilEigenvalues_chebyshevInvApprox_sub_le_bernstein`.
* Section 3.1, equations (3.1)--(3.6) and the unnumbered display following (3.2):
  `kpmMoment`, `kpmSampleTraceEst`, `kpmSampleMomentEst`, `chebyshevVecIter`, `kpmApproxDOS`,
  `integral_kpmApproxDOS_mul_eval_eq`, `abs_integral_kpmApproxDOS_sub_pencilDOSPairing_le`,
  `exists_abs_eigenvaluesInc_sub_le_norm_residual`.
* Section 3.2, equations (3.9)--(3.11):
  `chebyshevVecIter_rescaledMatrix_inv_mul_eq`,
  `dotProduct_chebyshevVecIter_pencilSymmetrized_eq_bInner`,
  `chebyshevVecIter_rescaledMatrix_cholesky_eq`,
  `dotProduct_chebyshevVecIter_choleskySymmetrized_eq_bInner`, `genKpmMoment`,
  `genKpmMoment_eq_re_trace`.

## Formalization notes

* **Theorem 2.6**: In `arXiv:1706.06610v1` (lines 763--770), Theorem 2.6 states the eigenvalue
  bound (2.25), $|\lambda_i - \hat{\lambda}_i| \le \frac{|\lambda_i|}{\lambda_{\min}(B) -
  \|\Delta B\|_2} \|\Delta B\|_2$ with $\Delta B = g_{k_1}(B)^{-1} - B$, under
  $\|g - g_{k_1}\|_\infty \le \tau$ and $\|B\|_2 \le 1 / \tau$. At equality $\|B\|_2 \tau = 1$,
  $1 - \|B\|_2 \tau = 0$ and $g_{k_1}(B)$ need not be invertible; moreover, even under
  $\|B\|_2 < 1 / \tau$, $\Delta B$ need not satisfy $\|\Delta B\|_2 < \lambda_{\min}(B)$ required to
  invoke Theorem 2.5. In `perturb_unamended_counterexample`, taking $A = I_2$,
  $B = \mathrm{diag}(1, 4)$ on $[a, b] = [1, 4]$ with $k_1 = 1$ and $\tau = 1 / 6$ satisfies
  $\|g - g_1\|_\infty = 1 / 6 \le \tau$ and $\|B\|_2 = 4 < 6 = 1 / \tau$, while
  $\|\Delta B\|_2 = 2 > 1 = \lambda_{\min}(B)$, making the right-hand side of (2.25) negative for
  both eigenvalues. Requiring $\|B\|_2 \tau < 1$ and $\|\Delta B\|_2 < \lambda_{\min}(B)$ (for
  example via the sufficient condition $\|B\|_2 (\|B\|_2 + \lambda_{\min}(B)) \tau <
  \lambda_{\min}(B)$) restores the theorem.
* **Section 3.1 stochastic Hutchinson probes**: Section 3.1 (`gdos.tex`, lines 850--864) mentions
  unit-normalized Gaussian vectors ($\|v_0^{(l)}\|_2 = 1$) immediately before trace/moment
  equations (3.3)--(3.4), which would scale expectations by $1 / n$. In
  `integral_kpmSampleTraceEst_eq_trace` and `integral_kpmSampleMomentEst_eq_kpmMoment`,
  unnormalized probes with independent, centered, unit-variance coordinates are used so that
  (3.3)--(3.4) are unbiased.
-/

public section
noncomputable section

open MeasureTheory Polynomial
open scoped BigOperators ComplexOrder ENNReal Finset InnerProductSpace Matrix
  Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_1706_06610

/-! ### 1. Affine Matrix Rescaling and Matrix Chebyshev Approximations -/

section RescaledMatrixBasic
variable {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]

/-- Affine spectral rescaling `(M - c I) / h` mapping `[a, b]` onto `[-1, 1]`, where
`c = intervalCenter a b` and `h = intervalHalfWidth a b`. -/
def rescaledMatrix (a b : ℝ) (M : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  ((intervalHalfWidth a b)⁻¹ : ℝ) • (M - (intervalCenter a b : 𝕜) • (1 : Matrix n n 𝕜))

/-- Explicit formula for `rescaledMatrix`. -/
theorem rescaledMatrix_def (a b : ℝ) (M : Matrix n n 𝕜) :
    rescaledMatrix a b M =
      ((intervalHalfWidth a b)⁻¹ : ℝ) • (M - (intervalCenter a b : 𝕜) • (1 : Matrix n n 𝕜)) := by
  rfl

/-- Rewriting `rescaledMatrix a b M` as `(-c / h) • 1 + h⁻¹ • M`. -/
theorem rescaledMatrix_eq_smul_one_add (a b : ℝ) (M : Matrix n n 𝕜) :
    rescaledMatrix a b M =
      ((-intervalCenter a b / intervalHalfWidth a b : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) +
        (((intervalHalfWidth a b)⁻¹ : ℝ) : 𝕜) • M := by
  rw [rescaledMatrix_def, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_sub, smul_smul]
  have hscalar : (((intervalHalfWidth a b)⁻¹ : ℝ) : 𝕜) * (intervalCenter a b : 𝕜) =
      ((intervalCenter a b / intervalHalfWidth a b : ℝ) : 𝕜) := by push_cast; ring
  rw [hscalar, sub_eq_add_neg, add_comm]; congr 1; rw [neg_div, RCLike.ofReal_neg, neg_smul]

/-- Action of `rescaledMatrix a b` on a real-entry diagonal matrix. -/
theorem rescaledMatrix_diagonal (a b : ℝ) (d : n → ℝ) :
    rescaledMatrix a b (Matrix.diagonal fun i ↦ (d i : 𝕜)) =
      Matrix.diagonal fun i ↦ RCLike.ofReal (K := 𝕜) (toUnitInterval a b (d i)) := by
  rw [rescaledMatrix_def, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  ext i j; by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      smul_eq_mul, toUnitInterval_def]; push_cast; ring
  · simp [hij]

/-- Affine spectral rescaling preserves Hermiticity. -/
theorem isHermitian_rescaledMatrix (a b : ℝ) {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    (rescaledMatrix a b M).IsHermitian := by
  rw [rescaledMatrix_def, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact (hM.sub (Matrix.IsHermitian.real_smul_one (intervalCenter a b))).real_smul
    (intervalHalfWidth a b)⁻¹

end RescaledMatrixBasic

section MatrixChebyshevApprox
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma rescaledMatrix_eq_aeval (a b : ℝ) (M : Matrix n n 𝕜) :
    rescaledMatrix a b M =
      Polynomial.aeval M
        (Polynomial.C (-intervalCenter a b / intervalHalfWidth a b) +
          Polynomial.C ((intervalHalfWidth a b)⁻¹) * Polynomial.X) := by
  rw [map_add, Polynomial.aeval_C, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
    Matrix.one_mul, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
    rescaledMatrix_eq_smul_one_add]

/-- Intertwining of `rescaledMatrix a b` under `P * M₁ = M₂ * P`. -/
theorem mul_rescaledMatrix_of_comm (a b : ℝ) {P M₁ M₂ : Matrix n n 𝕜} (hcomm : P * M₁ = M₂ * P) :
    P * rescaledMatrix a b M₁ = rescaledMatrix a b M₂ * P := by
  rw [rescaledMatrix_def, rescaledMatrix_def, RCLike.real_smul_eq_coe_smul (K := 𝕜),
    RCLike.real_smul_eq_coe_smul (K := 𝕜), Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul, hcomm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- For `a < b`, the ascending eigenvalues of `rescaledMatrix a b M` are the images of
`hM.eigenvaluesInc` under `toUnitInterval a b`. -/
theorem eigenvaluesInc_rescaledMatrix {a b : ℝ} (hab : a < b) {M : Matrix n n 𝕜}
    (hM : M.IsHermitian) (i : Fin (Fintype.card n)) :
    (isHermitian_rescaledMatrix a b hM).eigenvaluesInc i =
      toUnitInterval a b (hM.eigenvaluesInc i) := by
  have hh_nn : 0 ≤ (intervalHalfWidth a b)⁻¹ := inv_nonneg.mpr (intervalHalfWidth_pos hab).le
  have hAff := hM.real_smul_one_add_real_smul (-intervalCenter a b / intervalHalfWidth a b)
    (intervalHalfWidth a b)⁻¹
  rw [Matrix.IsHermitian.eigenvaluesInc_congr (rescaledMatrix_eq_smul_one_add a b M)
      (isHermitian_rescaledMatrix a b hM) hAff,
    hM.eigenvaluesInc_smul_one_add_of_nonneg _ hh_nn hAff i, toUnitInterval_def]
  ring

/-- When `a < b` and all ascending eigenvalues of `M` lie in `[a, b]`, all ascending eigenvalues of
`rescaledMatrix a b M` lie in `[-1, 1]`. -/
theorem eigenvaluesInc_rescaledMatrix_mem_Icc {a b : ℝ} (hab : a < b) {M : Matrix n n 𝕜}
    (hM : M.IsHermitian) (hspec : ∀ i, hM.eigenvaluesInc i ∈ Set.Icc a b)
    (i : Fin (Fintype.card n)) :
    (isHermitian_rescaledMatrix a b hM).eigenvaluesInc i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [eigenvaluesInc_rescaledMatrix hab hM i, toUnitInterval_mem_Icc_iff hab]
  exact hspec i

private lemma eigenvalues_eq_eigenvaluesInc_symm {M : Matrix n n 𝕜} (hM : M.IsHermitian) (j : n) :
    hM.eigenvalues j =
      hM.eigenvaluesInc ((Fin.revPerm.trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))).symm j) := by
  let σ := Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
  have hrev : ∀ k : Fin (Fintype.card n), hM.eigenvalues (σ k) = hM.eigenvaluesInc k := fun k ↦ by
    simp [σ, Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvaluesInc_def]
  simpa only [σ.apply_symm_apply] using hrev (σ.symm j)

/-- When `a < b` and all ascending eigenvalues of `M` lie in `[a, b]`, every matrix-indexed
eigenvalue `(isHermitian_rescaledMatrix a b hM).eigenvalues j` lies in `[-1, 1]`. -/
theorem eigenvalues_rescaledMatrix_mem_Icc {a b : ℝ} (hab : a < b) {M : Matrix n n 𝕜}
    (hM : M.IsHermitian) (hspec : ∀ i, hM.eigenvaluesInc i ∈ Set.Icc a b) (j : n) :
    (isHermitian_rescaledMatrix a b hM).eigenvalues j ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [eigenvalues_eq_eigenvaluesInc_symm (isHermitian_rescaledMatrix a b hM) j]
  exact eigenvaluesInc_rescaledMatrix_mem_Icc hab hM hspec _

/-- Degree-`k₁` matrix Chebyshev approximation `g_{k₁}(B)` to `B⁻¹` on `[a, b]`, formed by
evaluating `chebyshevTruncated (shiftedInv a b) k₁` at `rescaledMatrix a b B`. -/
def chebyshevInvApprox (a b : ℝ) (k₁ : ℕ) (B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  Polynomial.aeval (rescaledMatrix a b B) (chebyshevTruncated (shiftedInv a b) k₁)

/-- Explicit formula for `chebyshevInvApprox`. -/
theorem chebyshevInvApprox_def (a b : ℝ) (k₁ : ℕ) (B : Matrix n n 𝕜) :
    chebyshevInvApprox a b k₁ B =
      Polynomial.aeval (rescaledMatrix a b B) (chebyshevTruncated (shiftedInv a b) k₁) := by rfl

/-- Degree-`k₂` matrix Chebyshev approximation `q_{k₂}(B)` to `(CFC.sqrt B)⁻¹` on `[a, b]`, formed
by evaluating `chebyshevTruncated (shiftedInvSqrt a b) k₂` at `rescaledMatrix a b B`. -/
def chebyshevInvSqrtApprox (a b : ℝ) (k₂ : ℕ) (B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  Polynomial.aeval (rescaledMatrix a b B) (chebyshevTruncated (shiftedInvSqrt a b) k₂)

/-- Explicit formula for `chebyshevInvSqrtApprox`. -/
theorem chebyshevInvSqrtApprox_def (a b : ℝ) (k₂ : ℕ) (B : Matrix n n 𝕜) :
    chebyshevInvSqrtApprox a b k₂ B =
      Polynomial.aeval (rescaledMatrix a b B) (chebyshevTruncated (shiftedInvSqrt a b) k₂) := by
  rfl

/-- `chebyshevInvApprox a b k₁ B` is Hermitian whenever `B` is Hermitian. -/
theorem isHermitian_chebyshevInvApprox (a b : ℝ) (k₁ : ℕ) {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) : (chebyshevInvApprox a b k₁ B).IsHermitian := by
  rw [chebyshevInvApprox_def]; exact (isHermitian_rescaledMatrix a b hB).aeval _

/-- `chebyshevInvSqrtApprox a b k₂ B` is Hermitian whenever `B` is Hermitian. -/
theorem isHermitian_chebyshevInvSqrtApprox (a b : ℝ) (k₂ : ℕ) {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) : (chebyshevInvSqrtApprox a b k₂ B).IsHermitian := by
  rw [chebyshevInvSqrtApprox_def]; exact (isHermitian_rescaledMatrix a b hB).aeval _

private lemma aeval_diagonal_real (d : n → ℝ) (p : ℝ[X]) :
    Polynomial.aeval (Matrix.diagonal fun i ↦ (d i : 𝕜)) p =
      Matrix.diagonal fun i ↦ RCLike.ofReal (K := 𝕜) (p.eval (d i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]; ext i j; by_cases hij : i = j <;> simp [hij]
  | monomial k r =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.diagonal_pow]
    ext i j; by_cases hij : i = j
    · subst hij; simp [Algebra.smul_def, RCLike.algebraMap_eq_ofReal]
    · simp [hij]

private lemma aeval_rescaledMatrix_eq_conj_diagonal (a b : ℝ) {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) (p : ℝ[X]) :
    let U := hB.eigenvectorUnitary
    Polynomial.aeval (rescaledMatrix a b B) p =
      (U : Matrix n n 𝕜) *
        Matrix.diagonal (fun i : n ↦
          RCLike.ofReal (K := 𝕜) (p.eval (toUnitInterval a b (hB.eigenvalues i)))) *
        ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) := by
  intro U
  let φ : Matrix n n 𝕜 →ₐ[ℝ] Matrix n n 𝕜 :=
    ((Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U).toAlgEquiv.restrictScalars ℝ).toAlgHom
  have hB_spec : B = φ (Matrix.diagonal fun i ↦ (hB.eigenvalues i : 𝕜)) := by
    simpa [φ, U, Function.comp_def] using hB.spectral_theorem
  have hres_spec : rescaledMatrix a b B =
      φ (Matrix.diagonal fun i ↦
        RCLike.ofReal (K := 𝕜) (toUnitInterval a b (hB.eigenvalues i))) := by
    conv_lhs => rw [rescaledMatrix_eq_smul_one_add, hB_spec]
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜), ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
      ← map_one φ, ← map_smul φ, ← map_smul φ, ← map_add φ]
    congr 1
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
      ← rescaledMatrix_eq_smul_one_add, rescaledMatrix_diagonal]
  rw [hres_spec, Polynomial.aeval_algHom_apply φ, aeval_diagonal_real]
  simp [φ, Unitary.conjStarAlgAut_apply]

private lemma inv_conj_diagonal (U : unitary (Matrix n n 𝕜)) {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    ((U : Matrix n n 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
        ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜))⁻¹ =
      (U : Matrix n n 𝕜) * Matrix.diagonal (fun i ↦ RCLike.ofReal (K := 𝕜) ((d i)⁻¹)) *
        ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) := by
  let Dinv : Matrix n n 𝕜 := Matrix.diagonal fun i ↦ RCLike.ofReal (K := 𝕜) ((d i)⁻¹)
  have hdiag : Dinv * Matrix.diagonal (fun i ↦ (d i : 𝕜)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← RCLike.ofReal_mul,
        inv_mul_cancel₀ (hd i).ne', RCLike.ofReal_one]
    · simp [hij]
  have h1 : ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) * (U : Matrix n n 𝕜) = 1 :=
    Unitary.coe_star_mul_self U
  have h2 : (U : Matrix n n 𝕜) * ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) = 1 :=
    Unitary.coe_mul_star_self U
  refine Matrix.inv_eq_left_inv ?_
  calc ((U : Matrix n n 𝕜) * Dinv * ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜)) *
        ((U : Matrix n n 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
          ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜))
      = (U : Matrix n n 𝕜) * (Dinv * (((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) *
          (U : Matrix n n 𝕜)) * Matrix.diagonal (fun i ↦ (d i : 𝕜))) *
        ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.mul_one, hdiag, Matrix.mul_one, h2]

private lemma inv_eq_conj_diagonal {B : Matrix n n 𝕜} (hB : B.PosDef) :
    let U := hB.isHermitian.eigenvectorUnitary
    B⁻¹ = (U : Matrix n n 𝕜) *
      Matrix.diagonal (fun i : n ↦ RCLike.ofReal (K := 𝕜) ((hB.isHermitian.eigenvalues i)⁻¹)) *
      ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) := by
  intro U
  conv_lhs => rw [show B = (U : Matrix n n 𝕜) *
      Matrix.diagonal (fun i ↦ (hB.isHermitian.eigenvalues i : 𝕜)) *
      ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) by
    simpa only [U, Function.comp_def, Unitary.conjStarAlgAut_apply, Unitary.coe_star] using
      hB.isHermitian.spectral_theorem]
  exact inv_conj_diagonal U hB.eigenvalues_pos

private lemma inv_cfcSqrt_eq_conj_diagonal {B : Matrix n n 𝕜} (hB : B.PosDef) :
    let U := hB.isHermitian.eigenvectorUnitary
    (CFC.sqrt B)⁻¹ = (U : Matrix n n 𝕜) *
      Matrix.diagonal (fun i : n ↦
        RCLike.ofReal (K := 𝕜) (1 / Real.sqrt (hB.isHermitian.eigenvalues i))) *
      ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) := by
  intro U
  let d := hB.isHermitian.eigenvalues
  let Ds : Matrix n n 𝕜 := Matrix.diagonal fun i : n ↦ (Real.sqrt (d i) : 𝕜)
  let S : Matrix n n 𝕜 :=
    (U : Matrix n n 𝕜) * Ds * ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜)
  have hDs_psd : Ds.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg (d i))
  have hS_psd : S.PosSemidef := by
    have hU : (U : Matrix n n 𝕜) = (((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜))ᴴ := by
      simp [Unitary.coe_star, Matrix.star_eq_conjTranspose]
    dsimp [S]; nth_rw 1 [hU]; exact hDs_psd.conjTranspose_mul_mul_same _
  have h1 : ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) * (U : Matrix n n 𝕜) = 1 :=
    Unitary.coe_star_mul_self U
  have hSS : S * S = B := by
    have hDs_sq : Ds * Ds = Matrix.diagonal (RCLike.ofReal ∘ d) := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; dsimp [d]
        simp only [Matrix.diagonal_apply_eq, Function.comp_apply, ← RCLike.ofReal_mul,
          Real.mul_self_sqrt (hB.eigenvalues_pos i).le]
      · simp [hij]
    have hBeq : B = (U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ d) *
        ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) := by
      simpa only [U, d, Unitary.conjStarAlgAut_apply, Unitary.coe_star] using
        hB.isHermitian.spectral_theorem
    calc S * S
        = (U : Matrix n n 𝕜) * (Ds * (((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) *
            (U : Matrix n n 𝕜)) * Ds) *
          ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) := by
          dsimp [S]; simp only [Matrix.mul_assoc]
      _ = B := by rw [h1, Matrix.mul_one, hDs_sq, ← hBeq]
  rw [(CFC.sqrt_eq_iff B S hB.posSemidef.nonneg hS_psd.nonneg).mpr hSS]
  simpa only [one_div] using inv_conj_diagonal U fun i ↦ Real.sqrt_pos.mpr (hB.eigenvalues_pos i)

private lemma posDef_eigenvalues_mem_Icc [Nonempty n] {a b : ℝ} {B : Matrix n n 𝕜} (hB : B.PosDef)
    (ha_le : a ≤ posDefMinEig hB) (hb_ge : posDefMaxEig hB ≤ b) (i : n) :
    hB.isHermitian.eigenvalues i ∈ Set.Icc a b := by
  rw [eigenvalues_eq_eigenvaluesInc_symm hB.isHermitian i]
  let k := (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))).symm i
  refine ⟨ha_le.trans ?_, ?_⟩
  · rw [posDefMinEig_def]; exact hB.isHermitian.eigenvaluesInc_mono (Fin.zero_le k)
  · rw [posDefMaxEig_def] at hb_ge
    exact (hB.isHermitian.eigenvaluesInc_mono (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.2))).trans
      hb_ge

private lemma norm_sub_aeval_rescaledMatrix_le [Nonempty n] {a b τ : ℝ} (hab : a < b)
    {B T : Matrix n n 𝕜} (hB : B.PosDef) (ha_le : a ≤ posDefMinEig hB)
    (hb_ge : posDefMaxEig hB ≤ b) (f : ℝ → ℝ) (p : ℝ[X])
    (hT : T = (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
      Matrix.diagonal (fun i : n ↦
        RCLike.ofReal (K := 𝕜) (f (toUnitInterval a b (hB.isHermitian.eigenvalues i)))) *
      ((star hB.isHermitian.eigenvectorUnitary : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜))
    (hτ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t - p.eval t| ≤ τ) :
    ‖T - Polynomial.aeval (rescaledMatrix a b B) p‖ ≤ τ := by
  have hτ_nn : 0 ≤ τ := (abs_nonneg _).trans (hτ 0 (by norm_num))
  let U := hB.isHermitian.eigenvectorUnitary
  let err : n → ℝ := fun i ↦
    f (toUnitInterval a b (hB.isHermitian.eigenvalues i)) -
      p.eval (toUnitInterval a b (hB.isHermitian.eigenvalues i))
  have hdiff : T - Polynomial.aeval (rescaledMatrix a b B) p =
      (U : Matrix n n 𝕜) * Matrix.diagonal (fun i ↦ RCLike.ofReal (K := 𝕜) (err i)) *
        ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) := by
    rw [hT, aeval_rescaledMatrix_eq_conj_diagonal a b hB.isHermitian p,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp [err, RCLike.ofReal_sub]
    · simp [hij]
  rw [hdiff, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  have hpi : ‖fun i : n ↦ RCLike.ofReal (K := 𝕜) (err i)‖ = ‖err‖ := by
    simp only [Pi.norm_def]; congr 2; ext i; simp
  rw [hpi]
  refine (pi_norm_le_iff_of_nonneg hτ_nn).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  exact hτ _ ((toUnitInterval_mem_Icc_iff hab).mpr (posDef_eigenvalues_mem_Icc hB ha_le hb_ge i))

/-- **Operator-norm error bound for `chebyshevInvApprox`**: if the spectrum of `B` lies in `[a, b]`
(`a < b`) and `|shiftedInv a b t - g_{k₁}(t)| ≤ τ` for all `t ∈ [-1, 1]`, then
`‖B⁻¹ - chebyshevInvApprox a b k₁ B‖ ≤ τ`. -/
theorem norm_inv_sub_chebyshevInvApprox_le [Nonempty n] {a b τ : ℝ} (hab : a < b) (k₁ : ℕ)
    {B : Matrix n n 𝕜} (hB : B.PosDef) (ha_le : a ≤ posDefMinEig hB)
    (hb_ge : posDefMaxEig hB ≤ b)
    (hτ : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |shiftedInv a b t - (chebyshevTruncated (shiftedInv a b) k₁).eval t| ≤ τ) :
    ‖B⁻¹ - chebyshevInvApprox a b k₁ B‖ ≤ τ := by
  rw [chebyshevInvApprox_def]
  refine norm_sub_aeval_rescaledMatrix_le hab hB ha_le hb_ge (shiftedInv a b) _ ?_ hτ
  rw [inv_eq_conj_diagonal hB]
  congr 2; ext i j; by_cases hij : i = j <;>
    simp [hij, shiftedInv_def, fromUnitInterval_toUnitInterval hab]

/-- **Operator-norm error bound for `chebyshevInvSqrtApprox`**: if the spectrum of `B` lies in
`[a, b]` (`a < b`) and `|shiftedInvSqrt a b t - q_{k₂}(t)| ≤ τ` for all `t ∈ [-1, 1]`, then
`‖(CFC.sqrt B)⁻¹ - chebyshevInvSqrtApprox a b k₂ B‖ ≤ τ`. -/
theorem norm_inv_cfcSqrt_sub_chebyshevInvSqrtApprox_le [Nonempty n] {a b τ : ℝ} (hab : a < b)
    (k₂ : ℕ) {B : Matrix n n 𝕜} (hB : B.PosDef) (ha_le : a ≤ posDefMinEig hB)
    (hb_ge : posDefMaxEig hB ≤ b)
    (hτ : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |shiftedInvSqrt a b t - (chebyshevTruncated (shiftedInvSqrt a b) k₂).eval t| ≤ τ) :
    ‖(CFC.sqrt B)⁻¹ - chebyshevInvSqrtApprox a b k₂ B‖ ≤ τ := by
  rw [chebyshevInvSqrtApprox_def]
  refine norm_sub_aeval_rescaledMatrix_le hab hB ha_le hb_ge (shiftedInvSqrt a b) _ ?_ hτ
  rw [inv_cfcSqrt_eq_conj_diagonal hB]
  congr 2; ext i j; by_cases hij : i = j <;>
    simp [hij, shiftedInvSqrt_def, fromUnitInterval_toUnitInterval hab]

/-- **Bernstein-ellipse geometric `O(ρ^{-k₁})` operator-norm bound for `chebyshevInvApprox`**:
for `0 < a < b` containing the spectrum of `B` and admissible Bernstein parameter `ρ`,
`‖B⁻¹ - chebyshevInvApprox a b k₁ B‖ ≤ 2 ρ^{-k₁} / ((ρ - 1)(c - h(ρ + ρ⁻¹) / 2))`. -/
theorem norm_inv_sub_chebyshevInvApprox_le_bernstein [Nonempty n] {a b ρ : ℝ} (ha : 0 < a)
    (hab : a < b) (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1))
    (k₁ : ℕ) {B : Matrix n n 𝕜} (hB : B.PosDef) (ha_le : a ≤ posDefMinEig hB)
    (hb_ge : posDefMaxEig hB ≤ b) :
    ‖B⁻¹ - chebyshevInvApprox a b k₁ B‖ ≤
      2 * ρ ^ (-(k₁ : ℤ)) /
        ((ρ - 1) * (intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2))) :=
  norm_inv_sub_chebyshevInvApprox_le hab k₁ hB ha_le hb_ge fun _ ht ↦
    abs_shiftedInv_sub_chebyshevTruncated_le ha hab hρ hρ_ub k₁ ht

/-- **Bernstein-ellipse geometric `O(ρ^{-k₂})` operator-norm bound for `chebyshevInvSqrtApprox`**:
for `0 < a < b` containing the spectrum of `B` and admissible Bernstein parameter `ρ`,
`‖(CFC.sqrt B)⁻¹ - chebyshevInvSqrtApprox a b k₂ B‖ ≤
  2 ρ^{-k₂} / ((ρ - 1) √(c - h(ρ + ρ⁻¹) / 2))`. -/
theorem norm_inv_cfcSqrt_sub_chebyshevInvSqrtApprox_le_bernstein [Nonempty n] {a b ρ : ℝ}
    (ha : 0 < a) (hab : a < b) (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1))
    (k₂ : ℕ) {B : Matrix n n 𝕜} (hB : B.PosDef) (ha_le : a ≤ posDefMinEig hB)
    (hb_ge : posDefMaxEig hB ≤ b) :
    ‖(CFC.sqrt B)⁻¹ - chebyshevInvSqrtApprox a b k₂ B‖ ≤
      2 * ρ ^ (-(k₂ : ℤ)) /
        ((ρ - 1) * Real.sqrt (intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2))) :=
  norm_inv_cfcSqrt_sub_chebyshevInvSqrtApprox_le hab k₂ hB ha_le hb_ge fun _ ht ↦
    abs_shiftedInvSqrt_sub_chebyshevTruncated_le ha hab hρ hρ_ub k₂ ht

end MatrixChebyshevApprox

/-! ### 2. Counterexample to Unamended Theorem 2.6 and Sharp Repaired Perturbation Bounds -/

section PerturbationCounterexample

/-- **Counterexample to the unamended Chebyshev inverse perturbation bound**: on `Fin 2` over `ℝ`
with `A = 1`, `B = \mathrm{diag}(1, 4)`, `[a, b] = [1, 4]`, `k₁ = 1`, and `τ = 1 / 6`:
1. `A` is Hermitian and `B` is positive definite with `posDefMinEig hB = 1` and
   `posDefMaxEig hB = 4`;
2. `sup_{t ∈ [-1, 1]} |shiftedInv 1 4 t - g_1(t)| = 1 / 6 ≤ τ` and `‖B‖ = 4 < 6 = 1 / τ`;
3. `G := chebyshevInvApprox 1 4 1 B = \mathrm{diag}(5 / 6, 1 / 6)` is positive definite,
   `ΔB := G⁻¹ - B = \mathrm{diag}(1 / 5, 2)`, and `‖ΔB‖ = 2 > 1 = posDefMinEig hB`;
4. `B⁻¹ * A` and `G * A` have ordered real eigenvalues `![1 / 4, 1]` and `![1 / 6, 5 / 6]`, yet
   for every `i : Fin (Fintype.card (Fin 2))`, the unamended bound
   `|λ_i - λ̂_i| ≤ |λ_i| / (posDefMinEig hB - ‖ΔB‖) * ‖ΔB‖` fails. -/
theorem perturb_unamended_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let τ : ℝ := 1 / 6
    let G : Matrix (Fin 2) (Fin 2) ℝ := chebyshevInvApprox 1 4 1 B
    let ΔB : Matrix (Fin 2) (Fin 2) ℝ := G⁻¹ - B
    ∃ (hA : A.IsHermitian) (hB : B.PosDef) (hG : G.PosDef),
      posDefMinEig hB = 1 ∧ posDefMaxEig hB = 4 ∧
      sSup ((fun t ↦ |shiftedInv 1 4 t - (chebyshevTruncated (shiftedInv 1 4) 1).eval t|) ''
          Set.Icc (-1 : ℝ) 1) = 1 / 6 ∧
      ‖B‖ = 4 ∧ ‖B‖ < 1 / τ ∧
      G = Matrix.diagonal ![5 / 6, 1 / 6] ∧
      ΔB = Matrix.diagonal ![1 / 5, 2] ∧ ‖ΔB‖ = 2 ∧ posDefMinEig hB < ‖ΔB‖ ∧
      pencilEigenvalues hA hB ⟨0, by decide⟩ = 1 / 4 ∧
      pencilEigenvalues hA hB ⟨1, by decide⟩ = 1 ∧
      pencilEigenvalues hA hG.inv ⟨0, by decide⟩ = 1 / 6 ∧
      pencilEigenvalues hA hG.inv ⟨1, by decide⟩ = 5 / 6 ∧
      ∀ i : Fin (Fintype.card (Fin 2)),
        ¬ (|pencilEigenvalues hA hB i - pencilEigenvalues hA hG.inv i| ≤
            |pencilEigenvalues hA hB i| / (posDefMinEig hB - ‖ΔB‖) * ‖ΔB‖) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let G : Matrix (Fin 2) (Fin 2) ℝ := chebyshevInvApprox 1 4 1 B
  let ΔB : Matrix (Fin 2) (Fin 2) ℝ := G⁻¹ - B
  have hA : A.IsHermitian := Matrix.isHermitian_one
  have hb_pos : ∀ i : Fin 2, 0 < (![1, 4] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := Matrix.posDef_diagonal_iff.mpr hb_pos
  have hb_mono : Monotone (![1, 4] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hminB : posDefMinEig hB = 1 := by
    simpa [posDefMinEig_def, B] using Matrix.IsHermitian.eigenvaluesInc_diagonal hb_mono
      hB.isHermitian (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2)))
  have hmaxB : posDefMaxEig hB = 4 := by
    simpa [posDefMaxEig_def, B] using Matrix.IsHermitian.eigenvaluesInc_diagonal hb_mono
      hB.isHermitian (⟨1, by decide⟩ : Fin (Fintype.card (Fin 2)))
  have hnormB : ‖B‖ = 4 := (posDefMaxEig_eq_norm hB).symm.trans hmaxB
  have htrunc : chebyshevTruncated (shiftedInv 1 4) 1 =
      Polynomial.C (1 / 2 : ℝ) - Polynomial.C (1 / 3 : ℝ) * Polynomial.X := by
    rw [funext (shiftedInv_def 1 4)]; exact chebyshevTruncated_shiftedInv_one_four
  have hsup : sSup ((fun t ↦ |shiftedInv 1 4 t -
      (chebyshevTruncated (shiftedInv 1 4) 1).eval t|) '' Set.Icc (-1 : ℝ) 1) = 1 / 6 := by
    have hle : ∀ y ∈ (fun t ↦ |shiftedInv 1 4 t -
        (chebyshevTruncated (shiftedInv 1 4) 1).eval t|) '' Set.Icc (-1 : ℝ) 1, y ≤ 1 / 6 := by
      rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩; dsimp only
      rw [htrunc, shiftedInv_def, fromUnitInterval_def, intervalCenter_def, intervalHalfWidth_def]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hden : 0 < 5 + 3 * t := by linarith
      have hlin : (1 + 4 : ℝ) / 2 + (4 - 1) / 2 * t = (5 + 3 * t) / 2 := by ring
      have hfrac : ((5 + 3 * t) / 2)⁻¹ - (1 / 2 - 1 / 3 * t) =
          (6 * t ^ 2 + t - 3) / (6 * (5 + 3 * t)) := by
        have hne : 5 + 3 * t ≠ 0 := hden.ne'; field_simp; ring
      rw [hlin, hfrac, abs_div, abs_of_pos (by positivity : 0 < 6 * (5 + 3 * t)),
        div_le_iff₀ (by positivity : 0 < 6 * (5 + 3 * t))]
      have habs : |6 * t ^ 2 + t - 3| ≤ 5 + 3 * t := abs_le.mpr
        ⟨by nlinarith [sq_nonneg (3 * t + 1)],
          by nlinarith [mul_nonneg (sub_nonneg.mpr ht2) (by linarith : 0 ≤ 3 * t + 4)]⟩
      linarith
    apply le_antisymm (csSup_le (Set.Nonempty.image _ ⟨-1, by norm_num⟩) hle)
    have hval : |shiftedInv 1 4 (-1) - (chebyshevTruncated (shiftedInv 1 4) 1).eval (-1)| =
        1 / 6 := by
      rw [htrunc, shiftedInv_def, fromUnitInterval_neg_one]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      norm_num
    rw [← hval]; exact le_csSup ⟨1 / 6, hle⟩ ⟨-1, by norm_num, rfl⟩
  have hresB : rescaledMatrix 1 4 B = Matrix.diagonal ![-1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rescaledMatrix_def, intervalCenter_def, intervalHalfWidth_def, B] <;> norm_num
  have hG_eq : G = Matrix.diagonal ![5 / 6, 1 / 6] := by
    change chebyshevInvApprox 1 4 1 B = _
    rw [chebyshevInvApprox_def, htrunc, hresB, map_sub, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hg_pos : ∀ i : Fin 2, 0 < (![5 / 6, 1 / 6] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hG : G.PosDef := by rw [hG_eq]; exact Matrix.posDef_diagonal_iff.mpr hg_pos
  have hGinv : G⁻¹ = Matrix.diagonal ![6 / 5, 6] := by
    rw [hG_eq]; refine Matrix.inv_eq_left_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hΔB_eq : ΔB = Matrix.diagonal ![1 / 5, 2] := by
    change G⁻¹ - B = _; rw [hGinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B] <;> norm_num
  have hnormΔB : ‖ΔB‖ = 2 := by
    rw [hΔB_eq, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp; norm_num
    · simpa using norm_le_pi_norm (![1 / 5, 2] : Fin 2 → ℝ) 1
  let i0 : Fin (Fintype.card (Fin 2)) := ⟨0, by decide⟩
  let i1 : Fin (Fintype.card (Fin 2)) := ⟨1, by decide⟩
  have hrev0 : Fin.cast (Fintype.card_fin 2) i0.rev = (1 : Fin 2) := by decide
  have hrev1 : Fin.cast (Fintype.card_fin 2) i1.rev = (0 : Fin 2) := by decide
  have hA_neg_eq : (-A : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![-1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_neg_herm : (Matrix.diagonal (![-1, -1] : Fin 2 → ℝ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  have hmono_negB :
      Monotone (fun i : Fin 2 ↦ (![-1, -1] : Fin 2 → ℝ) i / (![1, 4] : Fin 2 → ℝ) i) :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  have heigB : ∀ k : Fin (Fintype.card (Fin 2)),
      pencilEigenvalues hA hB k = -pencilEigenvalues hA_neg_herm hB k.rev := fun k ↦ by
    have hc := pencilEigenvalues_congr hA_neg_eq rfl hA.neg hA_neg_herm hB hB
    have hn := pencilEigenvalues_neg_rev hA hB k
    rw [congrFun hc k.rev] at hn; linarith
  have heigB0 : pencilEigenvalues hA hB i0 = 1 / 4 := by
    rw [heigB i0, pencilEigenvalues_diagonal hb_pos hmono_negB hA_neg_herm hB i0.rev, hrev0]
    norm_num
  have heigB1 : pencilEigenvalues hA hB i1 = 1 := by
    rw [heigB i1, pencilEigenvalues_diagonal hb_pos hmono_negB hA_neg_herm hB i1.rev, hrev1]
    norm_num
  have hginv_pos : ∀ i : Fin 2, 0 < (![6 / 5, 6] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hGinv_pd : (Matrix.diagonal (![6 / 5, 6] : Fin 2 → ℝ)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr hginv_pos
  have hmono_negG :
      Monotone (fun i : Fin 2 ↦ (![-1, -1] : Fin 2 → ℝ) i / (![6 / 5, 6] : Fin 2 → ℝ) i) :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  have heigG : ∀ k : Fin (Fintype.card (Fin 2)),
      pencilEigenvalues hA hG.inv k = -pencilEigenvalues hA_neg_herm hGinv_pd k.rev := fun k ↦ by
    have hc := pencilEigenvalues_congr hA_neg_eq hGinv hA.neg hA_neg_herm hG.inv hGinv_pd
    have hn := pencilEigenvalues_neg_rev hA hG.inv k
    rw [congrFun hc k.rev] at hn; linarith
  have heigG0 : pencilEigenvalues hA hG.inv i0 = 1 / 6 := by
    rw [heigG i0, pencilEigenvalues_diagonal hginv_pos hmono_negG hA_neg_herm hGinv_pd i0.rev,
      hrev0]; norm_num
  have heigG1 : pencilEigenvalues hA hG.inv i1 = 5 / 6 := by
    rw [heigG i1, pencilEigenvalues_diagonal hginv_pos hmono_negG hA_neg_herm hGinv_pd i1.rev,
      hrev1]; norm_num
  refine ⟨hA, hB, hG, hminB, hmaxB, hsup, hnormB, by rw [hnormB]; norm_num, hG_eq, hΔB_eq,
    hnormΔB, by rw [hminB, hnormΔB]; norm_num, heigB0, heigB1, heigG0, heigG1, fun i ↦ ?_⟩
  have hi : i = i0 ∨ i = i1 := by
    rcases i with ⟨v, hv⟩
    simp only [Fintype.card_fin] at hv
    interval_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hi with rfl | rfl
  · rw [heigB0, heigG0, hminB, hnormΔB]; norm_num
  · rw [heigB1, heigG1, hminB, hnormΔB]; norm_num

end PerturbationCounterexample

section RepairedPerturbation

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma norm_pos_of_posDef [Nonempty n] {B : Matrix n n 𝕜} (hB : B.PosDef) : 0 < ‖B‖ := by
  rw [← posDefMaxEig_eq_norm hB]
  exact (posDefMinEig_pos hB).trans_le (posDefMinEig_le_posDefMaxEig hB)

private lemma posDefMinEig_inv_eq_inv_norm [Nonempty n] {B : Matrix n n 𝕜} (hB : B.PosDef) :
    posDefMinEig hB.inv = ‖B‖⁻¹ := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have h := norm_inv_eq_inv_posDefMinEig hB.inv
  rw [Matrix.nonsing_inv_nonsing_inv B hBdet] at h
  simpa using congrArg Inv.inv h.symm

/-- **Positive-definiteness of approximate inverses**: if `B` is positive definite, `G` is
Hermitian, `‖B⁻¹ - G‖ ≤ τ`, and `‖B‖ * τ < 1`, then `G` is positive definite. -/
theorem posDef_of_norm_inv_sub_le [Nonempty n] {B G : Matrix n n 𝕜} {τ : ℝ} (hB : B.PosDef)
    (hG_herm : G.IsHermitian) (hτ_le : ‖B⁻¹ - G‖ ≤ τ) (hBτ : ‖B‖ * τ < 1) : G.PosDef := by
  have hB_pos : 0 < ‖B‖ := norm_pos_of_posDef hB
  have hnorm_lt : ‖G - B⁻¹‖ < posDefMinEig hB.inv := by
    rw [norm_sub_rev, posDefMinEig_inv_eq_inv_norm hB]
    exact hτ_le.trans_lt (((lt_div_iff₀ hB_pos).mpr (by linarith)).trans_eq (one_div ‖B‖))
  have hpd := posDef_add_of_norm_lt_posDefMinEig hB.inv (hG_herm.sub hB.inv.isHermitian) hnorm_lt
  rwa [add_sub_cancel] at hpd

/-- When `G` is a Hermitian approximation to `B⁻¹` with `‖B⁻¹ - G‖ ≤ τ` and `‖B‖ * τ < 1`,
`G * A` has the same characteristic polynomial as `pencilSymmetrized A G⁻¹`. -/
theorem charpoly_mul_eq_pencilSymmetrized_inv [Nonempty n] (A : Matrix n n 𝕜) {B G : Matrix n n 𝕜}
    {τ : ℝ} (hB : B.PosDef) (hG_herm : G.IsHermitian) (hτ_le : ‖B⁻¹ - G‖ ≤ τ)
    (hBτ : ‖B‖ * τ < 1) :
    (G * A).charpoly = (pencilSymmetrized A G⁻¹).charpoly := by
  have hG : G.PosDef := posDef_of_norm_inv_sub_le hB hG_herm hτ_le hBτ
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have h := charpoly_inv_mul_eq_pencilSymmetrized A hG.inv
  rwa [Matrix.nonsing_inv_nonsing_inv G hGdet] at h

/-- **Inverse perturbation bound**: if `B` is positive definite, `G` is Hermitian, `‖B⁻¹ - G‖ ≤ τ`,
and `‖B‖ * τ < 1`, then `G⁻¹ - B` is Hermitian and
`‖G⁻¹ - B‖ ≤ ‖B‖ ^ 2 / (1 - ‖B‖ * τ) * τ`. -/
theorem norm_inv_sub_le_of_norm_inv_sub_le [Nonempty n] {B G : Matrix n n 𝕜} {τ : ℝ}
    (hB : B.PosDef) (hG_herm : G.IsHermitian) (hτ_le : ‖B⁻¹ - G‖ ≤ τ) (hBτ : ‖B‖ * τ < 1) :
    (G⁻¹ - B).IsHermitian ∧ ‖G⁻¹ - B‖ ≤ ‖B‖ ^ 2 / (1 - ‖B‖ * τ) * τ := by
  have hG : G.PosDef := posDef_of_norm_inv_sub_le hB hG_herm hτ_le hBτ
  refine ⟨hG.inv.isHermitian.sub hB.isHermitian, ?_⟩
  have hB_pos : 0 < ‖B‖ := norm_pos_of_posDef hB
  have h1_pos : 0 < 1 - ‖B‖ * τ := sub_pos.mpr hBτ
  have hnorm_lt : ‖G - B⁻¹‖ < posDefMinEig hB.inv := by
    rw [norm_sub_rev, posDefMinEig_inv_eq_inv_norm hB]
    exact hτ_le.trans_lt (((lt_div_iff₀ hB_pos).mpr (by linarith)).trans_eq (one_div ‖B‖))
  have hlow0 := sub_norm_le_posDefMinEig_add hB.inv (hG_herm.sub hB.inv.isHermitian) hnorm_lt
  have hG_add : B⁻¹ + (G - B⁻¹) = G := add_sub_cancel B⁻¹ G
  have hmin_eq : posDefMinEig (posDef_add_of_norm_lt_posDefMinEig hB.inv
      (hG_herm.sub hB.inv.isHermitian) hnorm_lt) = posDefMinEig hG := by
    simp only [posDefMinEig_def]
    exact congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hG_add _ hG.isHermitian) _
  rw [hmin_eq, posDefMinEig_inv_eq_inv_norm hB, norm_sub_rev] at hlow0
  have hmargin_pos : 0 < ‖B‖⁻¹ - τ := by
    have : ‖B‖⁻¹ - τ = (1 - ‖B‖ * τ) / ‖B‖ := by have hne : ‖B‖ ≠ 0 := hB_pos.ne'; field_simp
    rw [this]; positivity
  have hlow : ‖B‖⁻¹ - τ ≤ posDefMinEig hG := by linarith
  have hGinv_le : ‖G⁻¹‖ ≤ ‖B‖ / (1 - ‖B‖ * τ) := by
    rw [norm_inv_eq_inv_posDefMinEig hG]
    calc (posDefMinEig hG)⁻¹
        ≤ (‖B‖⁻¹ - τ)⁻¹ := inv_anti₀ hmargin_pos hlow
      _ = ‖B‖ / (1 - ‖B‖ * τ) := by
          have hne : ‖B‖ ≠ 0 := hB_pos.ne'
          have h1ne : 1 - ‖B‖ * τ ≠ 0 := h1_pos.ne'
          field_simp
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hfac : G⁻¹ - B = G⁻¹ * (B⁻¹ - G) * B := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc G⁻¹ B⁻¹ B, Matrix.nonsing_inv_mul B hBdet,
      Matrix.mul_one, Matrix.nonsing_inv_mul G hGdet, Matrix.one_mul]
  calc ‖G⁻¹ - B‖
      = ‖G⁻¹ * (B⁻¹ - G) * B‖ := by rw [hfac]
    _ ≤ ‖G⁻¹ * (B⁻¹ - G)‖ * ‖B‖ := norm_mul_le _ _
    _ ≤ (‖G⁻¹‖ * ‖B⁻¹ - G‖) * ‖B‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg B)
    _ ≤ (‖B‖ / (1 - ‖B‖ * τ) * τ) * ‖B‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hGinv_le hτ_le (norm_nonneg _) (div_nonneg hB_pos.le h1_pos.le))
          (norm_nonneg B)
    _ = ‖B‖ ^ 2 / (1 - ‖B‖ * τ) * τ := by ring

/-- Positive definiteness of `chebyshevInvApprox a b k₁ B` when the uniform scalar Chebyshev error
is at most `τ` and `‖B‖ * τ < 1`. -/
theorem posDef_chebyshevInvApprox [Nonempty n] {a b τ : ℝ} (hab : a < b) (k₁ : ℕ)
    {B : Matrix n n 𝕜} (hB : B.PosDef) (ha_le : a ≤ posDefMinEig hB)
    (hb_ge : posDefMaxEig hB ≤ b)
    (hτ : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |shiftedInv a b t - (chebyshevTruncated (shiftedInv a b) k₁).eval t| ≤ τ)
    (hBτ : ‖B‖ * τ < 1) :
    (chebyshevInvApprox a b k₁ B).PosDef :=
  posDef_of_norm_inv_sub_le hB (isHermitian_chebyshevInvApprox a b k₁ hB.isHermitian)
    (norm_inv_sub_chebyshevInvApprox_le hab k₁ hB ha_le hb_ge hτ) hBτ

/-- **Repaired eigenvalue perturbation bound for `chebyshevInvApprox` (explicit `ΔB` threshold)**:
when `σ(B) ⊆ [a, b]`, `|shiftedInv a b t - g_{k₁}(t)| ≤ τ` on `[-1, 1]`, `‖B‖ * τ < 1`, and
`‖(chebyshevInvApprox a b k₁ B)⁻¹ - B‖ < posDefMinEig hB`, both
`‖ΔB‖ ≤ ‖B‖ ^ 2 / (1 - ‖B‖ * τ) * τ` and
`|λ_i - λ̂_i| ≤ |λ_i| / (posDefMinEig hB - ‖ΔB‖) * ‖ΔB‖` hold for every index `i`. -/
theorem abs_pencilEigenvalues_chebyshevInvApprox_sub_le [Nonempty n] {a b τ : ℝ} (hab : a < b)
    (k₁ : ℕ) {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    (ha_le : a ≤ posDefMinEig hB) (hb_ge : posDefMaxEig hB ≤ b)
    (hτ : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |shiftedInv a b t - (chebyshevTruncated (shiftedInv a b) k₁).eval t| ≤ τ)
    (hBτ : ‖B‖ * τ < 1)
    (hΔB : ‖(chebyshevInvApprox a b k₁ B)⁻¹ - B‖ < posDefMinEig hB) :
    let hG := posDef_chebyshevInvApprox hab k₁ hB ha_le hb_ge hτ hBτ
    let ΔB := (chebyshevInvApprox a b k₁ B)⁻¹ - B
    ‖ΔB‖ ≤ ‖B‖ ^ 2 / (1 - ‖B‖ * τ) * τ ∧
      ∀ i : Fin (Fintype.card n),
        |pencilEigenvalues hA hB i - pencilEigenvalues hA hG.inv i| ≤
          |pencilEigenvalues hA hB i| / (posDefMinEig hB - ‖ΔB‖) * ‖ΔB‖ := by
  intro hG ΔB
  have hnorm_G := norm_inv_sub_chebyshevInvApprox_le hab k₁ hB ha_le hb_ge hτ
  obtain ⟨hΔB_herm, hΔB_bound⟩ := norm_inv_sub_le_of_norm_inv_sub_le hB
    (isHermitian_chebyshevInvApprox a b k₁ hB.isHermitian) hnorm_G hBτ
  refine ⟨hΔB_bound, fun i ↦ ?_⟩
  have hpert := abs_pencilEigenvalues_sub_le hA hB Matrix.isHermitian_zero hΔB_herm hΔB i
  dsimp only at hpert
  have hcongr := pencilEigenvalues_congr (add_zero A) (add_sub_cancel B _)
    (hA.add Matrix.isHermitian_zero) hA
    (posDef_add_of_norm_lt_posDefMinEig hB hΔB_herm hΔB) hG.inv
  rw [congrFun hcongr i, norm_zero, add_zero, mul_div_right_comm] at hpert
  exact hpert

/-- **Repaired eigenvalue perturbation bound under a single sufficient `τ` condition**:
if `‖B‖ * (‖B‖ + posDefMinEig hB) * τ < posDefMinEig hB`, then automatically `‖B‖ * τ < 1` and
`‖ΔB‖ ≤ ‖B‖ ^ 2 / (1 - ‖B‖ * τ) * τ < posDefMinEig hB`, yielding both the `ΔB` Weyl bound and
the closed-form `τ` bound
`|λ_i - λ̂_i| ≤ |λ_i| * ‖B‖ ^ 2 * τ / (posDefMinEig hB * (1 - ‖B‖ * τ) - ‖B‖ ^ 2 * τ)`. -/
theorem abs_pencilEigenvalues_chebyshevInvApprox_sub_le_of_tau_lt [Nonempty n] {a b τ : ℝ}
    (hab : a < b) (k₁ : ℕ) {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    (ha_le : a ≤ posDefMinEig hB) (hb_ge : posDefMaxEig hB ≤ b)
    (hτ : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |shiftedInv a b t - (chebyshevTruncated (shiftedInv a b) k₁).eval t| ≤ τ)
    (hτ_small : ‖B‖ * (‖B‖ + posDefMinEig hB) * τ < posDefMinEig hB) :
    ∃ hG : (chebyshevInvApprox a b k₁ B).PosDef,
      let ΔB := (chebyshevInvApprox a b k₁ B)⁻¹ - B
      ‖B‖ * τ < 1 ∧ ‖ΔB‖ ≤ ‖B‖ ^ 2 / (1 - ‖B‖ * τ) * τ ∧ ‖ΔB‖ < posDefMinEig hB ∧
      ∀ i : Fin (Fintype.card n),
        |pencilEigenvalues hA hB i - pencilEigenvalues hA hG.inv i| ≤
          |pencilEigenvalues hA hB i| / (posDefMinEig hB - ‖ΔB‖) * ‖ΔB‖ ∧
        |pencilEigenvalues hA hB i - pencilEigenvalues hA hG.inv i| ≤
          |pencilEigenvalues hA hB i| * ‖B‖ ^ 2 * τ /
            (posDefMinEig hB * (1 - ‖B‖ * τ) - ‖B‖ ^ 2 * τ) := by
  have hτ_nn : 0 ≤ τ := (abs_nonneg _).trans (hτ 0 (by norm_num))
  have hm_pos : 0 < posDefMinEig hB := posDefMinEig_pos hB
  have hB2_nn : 0 ≤ ‖B‖ ^ 2 * τ := mul_nonneg (sq_nonneg ‖B‖) hτ_nn
  have hBτ : ‖B‖ * τ < 1 :=
    lt_of_mul_lt_mul_left (by nlinarith : posDefMinEig hB * (‖B‖ * τ) < posDefMinEig hB * 1)
      hm_pos.le
  have h1_pos : 0 < 1 - ‖B‖ * τ := sub_pos.mpr hBτ
  have hG : (chebyshevInvApprox a b k₁ B).PosDef :=
    posDef_chebyshevInvApprox hab k₁ hB ha_le hb_ge hτ hBτ
  have hnorm_G := norm_inv_sub_chebyshevInvApprox_le hab k₁ hB ha_le hb_ge hτ
  obtain ⟨-, hΔB_bound⟩ := norm_inv_sub_le_of_norm_inv_sub_le hB
    (isHermitian_chebyshevInvApprox a b k₁ hB.isHermitian) hnorm_G hBτ
  have hbound_lt : ‖B‖ ^ 2 / (1 - ‖B‖ * τ) * τ < posDefMinEig hB := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ h1_pos]; nlinarith
  have hΔB_lt : ‖(chebyshevInvApprox a b k₁ B)⁻¹ - B‖ < posDefMinEig hB :=
    hΔB_bound.trans_lt hbound_lt
  obtain ⟨_, hweyl⟩ := abs_pencilEigenvalues_chebyshevInvApprox_sub_le hab k₁ hA hB ha_le hb_ge hτ
    hBτ hΔB_lt
  refine ⟨hG, hBτ, hΔB_bound, hΔB_lt, fun i ↦ ⟨hweyl i, (hweyl i).trans ?_⟩⟩
  let d₁ := ‖(chebyshevInvApprox a b k₁ B)⁻¹ - B‖
  let d₂ := ‖B‖ ^ 2 / (1 - ‖B‖ * τ) * τ
  let m := posDefMinEig hB
  have hd1_pos : 0 < m - d₁ := sub_pos.mpr hΔB_lt
  have hd2_pos : 0 < m - d₂ := sub_pos.mpr hbound_lt
  have _hden_pos : 0 < m * (1 - ‖B‖ * τ) - ‖B‖ ^ 2 * τ := by dsimp [m]; nlinarith
  have hmono_d : d₁ / (m - d₁) ≤ d₂ / (m - d₂) := by
    rw [div_le_div_iff₀ hd1_pos hd2_pos]; nlinarith [hΔB_bound]
  have hd2_eq : d₂ / (m - d₂) = ‖B‖ ^ 2 * τ / (m * (1 - ‖B‖ * τ) - ‖B‖ ^ 2 * τ) := by
    dsimp [d₂]
    have h1_ne : 1 - ‖B‖ * τ ≠ 0 := h1_pos.ne'
    field_simp
  calc |pencilEigenvalues hA hB i| / (m - d₁) * d₁
      = |pencilEigenvalues hA hB i| * (d₁ / (m - d₁)) := by ring
    _ ≤ |pencilEigenvalues hA hB i| * (d₂ / (m - d₂)) :=
        mul_le_mul_of_nonneg_left hmono_d (abs_nonneg _)
    _ = |pencilEigenvalues hA hB i| * ‖B‖ ^ 2 * τ /
          (m * (1 - ‖B‖ * τ) - ‖B‖ ^ 2 * τ) := by rw [hd2_eq]; ring

/-- **End-to-end degree-`k₁` Bernstein-ellipse eigenvalue perturbation bound**: combining the
shifted-reciprocal Chebyshev truncation bound with the repaired perturbation theorem yields a
direct `O(ρ^{-k₁})` bound on all generalized eigenvalues of `chebyshevInvApprox a b k₁ B * A`. -/
theorem abs_pencilEigenvalues_chebyshevInvApprox_sub_le_bernstein [Nonempty n] {a b ρ : ℝ}
    (ha : 0 < a) (hab : a < b) (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1))
    (k₁ : ℕ) {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    (ha_le : a ≤ posDefMinEig hB) (hb_ge : posDefMaxEig hB ≤ b)
    (hdeg : ‖B‖ * (‖B‖ + posDefMinEig hB) *
      (2 * ρ ^ (-(k₁ : ℤ)) /
        ((ρ - 1) * (intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2)))) <
      posDefMinEig hB) :
    let τ_k := 2 * ρ ^ (-(k₁ : ℤ)) /
      ((ρ - 1) * (intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2)))
    ∃ hG : (chebyshevInvApprox a b k₁ B).PosDef,
      ∀ i : Fin (Fintype.card n),
        |pencilEigenvalues hA hB i - pencilEigenvalues hA hG.inv i| ≤
          |pencilEigenvalues hA hB i| * ‖B‖ ^ 2 * τ_k /
            (posDefMinEig hB * (1 - ‖B‖ * τ_k) - ‖B‖ ^ 2 * τ_k) := by
  intro τ_k
  obtain ⟨hG, -, -, -, hbounds⟩ :=
    abs_pencilEigenvalues_chebyshevInvApprox_sub_le_of_tau_lt hab k₁ hA hB ha_le hb_ge
      (fun _ ht ↦ abs_shiftedInv_sub_chebyshevTruncated_le ha hab hρ hρ_ub k₁ ht) hdeg
  exact ⟨hG, fun i ↦ (hbounds i).2⟩

end RepairedPerturbation

/-! ### 3. The Kernel Polynomial Method for Standard Eigenvalue Problems -/

section ChebyshevVecIterBasic

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- Three-term Chebyshev matrix-vector recurrence `v_0 = v₀`, `v_1 = M *ᵥ v₀`,
`v_{k+2} = 2 • (M *ᵥ v_{k+1}) - v_k`. -/
def chebyshevVecIter (M : Matrix n n 𝕜) (v₀ : n → 𝕜) : ℕ → n → 𝕜
  | 0 => v₀
  | 1 => M *ᵥ v₀
  | k + 2 => (2 : 𝕜) • (M *ᵥ chebyshevVecIter M v₀ (k + 1)) - chebyshevVecIter M v₀ k

/-- Explicit definition of `chebyshevVecIter` at `0`. -/
@[simp, grind =] theorem chebyshevVecIter_zero (M : Matrix n n 𝕜) (v₀ : n → 𝕜) :
    chebyshevVecIter M v₀ 0 = v₀ := by rfl

/-- Explicit definition of `chebyshevVecIter` at `1`. -/
@[simp, grind =] theorem chebyshevVecIter_one (M : Matrix n n 𝕜) (v₀ : n → 𝕜) :
    chebyshevVecIter M v₀ 1 = M *ᵥ v₀ := by rfl

/-- Explicit three-term recurrence step of `chebyshevVecIter` at `k + 2`. -/
@[simp, grind =] theorem chebyshevVecIter_add_two (M : Matrix n n 𝕜) (v₀ : n → 𝕜) (k : ℕ) :
    chebyshevVecIter M v₀ (k + 2) =
      (2 : 𝕜) • (M *ᵥ chebyshevVecIter M v₀ (k + 1)) - chebyshevVecIter M v₀ k := by rfl

/-- Intertwining property of `chebyshevVecIter`: whenever `P * M₁ = M₂ * P`,
`chebyshevVecIter M₂ (P *ᵥ v₀) k = P *ᵥ chebyshevVecIter M₁ v₀ k` for all `k : ℕ`. -/
theorem chebyshevVecIter_intertwine {P M₁ M₂ : Matrix n n 𝕜} (hcomm : P * M₁ = M₂ * P)
    (v₀ : n → 𝕜) :
    ∀ k : ℕ, chebyshevVecIter M₂ (P *ᵥ v₀) k = P *ᵥ chebyshevVecIter M₁ v₀ k
  | 0 => rfl
  | 1 => by simp only [chebyshevVecIter_one, Matrix.mulVec_mulVec, hcomm]
  | k + 2 => by
    have ih1 := chebyshevVecIter_intertwine hcomm v₀ (k + 1)
    have ih0 := chebyshevVecIter_intertwine hcomm v₀ k
    rw [chebyshevVecIter_add_two, chebyshevVecIter_add_two, ih1, ih0, Matrix.mulVec_mulVec,
      ← hcomm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]

end ChebyshevVecIterBasic

section StandardKPM
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Exactness of the three-term Chebyshev vector recurrence**: for every `k : ℕ`,
`chebyshevVecIter M v₀ k = (aeval M (T_k)) *ᵥ v₀`. -/
theorem chebyshevVecIter_eq_aeval_mulVec (M : Matrix n n 𝕜) (v₀ : n → 𝕜) :
    ∀ k : ℕ, chebyshevVecIter M v₀ k = (Polynomial.aeval M (Polynomial.Chebyshev.T ℝ k)) *ᵥ v₀
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have ih1 := chebyshevVecIter_eq_aeval_mulVec M v₀ (k + 1)
    have ih0 := chebyshevVecIter_eq_aeval_mulVec M v₀ k
    have hcast2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; rfl
    have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
    have htwo : (2 : Matrix n n 𝕜) * M = (2 : 𝕜) • M := by
      rw [show (2 : Matrix n n 𝕜) = 1 + 1 by norm_num, Matrix.add_mul, Matrix.one_mul, two_smul]
    rw [chebyshevVecIter_add_two, ih1, ih0, hcast2, Polynomial.Chebyshev.T_add_two, ← hcast1,
      map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X, Matrix.sub_mulVec,
      Matrix.mulVec_mulVec, htwo, Matrix.smul_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]

/-- Exact `k`-th KPM Chebyshev moment `(2 - δ_{k,0}) / (|n| π) * ∑ j, T_k(λ_j(A))` of a Hermitian
matrix `A`. -/
def kpmMoment {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : ℕ) : ℝ :=
  (chebyshevFactor k / ((Fintype.card n : ℝ) * Real.pi)) *
    ∑ j : Fin (Fintype.card n), (Polynomial.Chebyshev.T ℝ k).eval (hA.eigenvaluesInc j)

/-- Explicit formula for `kpmMoment`. -/
theorem kpmMoment_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : ℕ) :
    kpmMoment hA k = (chebyshevFactor k / ((Fintype.card n : ℝ) * Real.pi)) *
      ∑ j : Fin (Fintype.card n), (Polynomial.Chebyshev.T ℝ k).eval (hA.eigenvaluesInc j) := by rfl

/-- Real trace of `aeval A p` equals `∑ j, p.eval (hA.eigenvaluesInc j)` for any `p : ℝ[X]`. -/
theorem re_trace_aeval_eq_sum_eigenvaluesInc {A : Matrix n n 𝕜} (hA : A.IsHermitian) (p : ℝ[X]) :
    RCLike.re (Matrix.trace (Polynomial.aeval A p)) =
      ∑ j : Fin (Fintype.card n), p.eval (hA.eigenvaluesInc j) := by
  have htr := trace_aeval_inv_mul_eq_sum_pencilEigenvalues hA Matrix.PosDef.one p
  rw [inv_one, Matrix.one_mul, pencilEigenvalues_one_right hA Matrix.PosDef.one] at htr
  rw [htr, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _

/-- **KPM moment trace identity**: `kpmMoment hA k` equals
`(chebyshevFactor k / (|n| * π)) * Re (trace (aeval A (T_k)))`. -/
theorem kpmMoment_eq_re_trace {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : ℕ) :
    kpmMoment hA k = (chebyshevFactor k / ((Fintype.card n : ℝ) * Real.pi)) *
      RCLike.re (Matrix.trace (Polynomial.aeval A (Polynomial.Chebyshev.T ℝ k))) := by
  rw [kpmMoment_def, re_trace_aeval_eq_sum_eigenvaluesInc]

/-- Multi-sample stochastic trace estimator `s⁻¹ * ∑ l, Re (v_lᴴ T_k(A) v_l)` for
`trace (T_k(A))`. -/
def kpmSampleTraceEst (A : Matrix n n 𝕜) (k : ℕ) {s : ℕ} (v : Fin s → n → 𝕜) : ℝ :=
  (s : ℝ)⁻¹ * ∑ l : Fin s,
    RCLike.re (star (v l) ⬝ᵥ ((Polynomial.aeval A (Polynomial.Chebyshev.T ℝ k)) *ᵥ v l))

/-- Explicit formula for `kpmSampleTraceEst`. -/
theorem kpmSampleTraceEst_def (A : Matrix n n 𝕜) (k : ℕ) {s : ℕ} (v : Fin s → n → 𝕜) :
    kpmSampleTraceEst A k v = (s : ℝ)⁻¹ * ∑ l : Fin s,
      RCLike.re (star (v l) ⬝ᵥ ((Polynomial.aeval A (Polynomial.Chebyshev.T ℝ k)) *ᵥ v l)) := by
  rfl

/-- With `s = 0` probing vectors, `kpmSampleTraceEst` vanishes. -/
@[simp, grind =] theorem kpmSampleTraceEst_zero (A : Matrix n n 𝕜) (k : ℕ) (v : Fin 0 → n → 𝕜) :
    kpmSampleTraceEst A k v = 0 := by simp [kpmSampleTraceEst_def]

/-- Multi-sample stochastic KPM moment estimator
`((2 - δ_{k,0}) / (|n| π)) * kpmSampleTraceEst A k v`. -/
def kpmSampleMomentEst (A : Matrix n n 𝕜) (k : ℕ) {s : ℕ} (v : Fin s → n → 𝕜) : ℝ :=
  (chebyshevFactor k / ((Fintype.card n : ℝ) * Real.pi)) * kpmSampleTraceEst A k v

/-- Explicit formula for `kpmSampleMomentEst`. -/
theorem kpmSampleMomentEst_def (A : Matrix n n 𝕜) (k : ℕ) {s : ℕ} (v : Fin s → n → 𝕜) :
    kpmSampleMomentEst A k v =
      (chebyshevFactor k / ((Fintype.card n : ℝ) * Real.pi)) * kpmSampleTraceEst A k v := by rfl

/-- Expanded sum expression `(2 - δ_{k,0}) / (|n| π s) * ∑ l, Re (v_lᴴ T_k(A) v_l)` for
`kpmSampleMomentEst`. -/
theorem kpmSampleMomentEst_eq_sum (A : Matrix n n 𝕜) (k : ℕ) {s : ℕ} (v : Fin s → n → 𝕜) :
    kpmSampleMomentEst A k v = (chebyshevFactor k / ((Fintype.card n : ℝ) * Real.pi * (s : ℝ))) *
      ∑ l : Fin s,
        RCLike.re (star (v l) ⬝ᵥ ((Polynomial.aeval A (Polynomial.Chebyshev.T ℝ k)) *ᵥ v l)) := by
  rw [kpmSampleMomentEst_def, kpmSampleTraceEst_def, div_mul_eq_div_mul_one_div, inv_eq_one_div]
  ring

/-- Over `ℝ`, `kpmSampleTraceEst` coincides with `ProbabilityTheory.hutchinsonSampleEst` applied to
`aeval A (T_k)`. -/
theorem kpmSampleTraceEst_real_eq_hutchinsonSampleEst {Ω : Type*} (A : Matrix n n ℝ) (k s : ℕ)
    (X : Fin s → n → Ω → ℝ) (ω : Ω) :
    kpmSampleTraceEst A k (fun l i ↦ X l i ω) =
      ProbabilityTheory.hutchinsonSampleEst
        (Polynomial.aeval A (Polynomial.Chebyshev.T ℝ k)) s X ω := by
  rw [kpmSampleTraceEst_def, ProbabilityTheory.hutchinsonSampleEst_def]; congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def, RCLike.re_to_real,
    star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

omit [DecidableEq n] in
private lemma integrable_hutchinsonEst_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} (M : Matrix n n ℝ) {X : n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hint : ∀ i, MeasureTheory.Integrable (X i) P)
    (hsq : ∀ i, MeasureTheory.Integrable (fun ω ↦ X i ω ^ 2) P) :
    MeasureTheory.Integrable (fun ω ↦ ProbabilityTheory.hutchinsonEst M X ω) P := by
  classical
  simp_rw [ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def]
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simpa [mul_assoc, sq] using (hsq i).const_mul (M i i)
  · simpa [mul_assoc] using
      (ProbabilityTheory.IndepFun.integrable_mul (hindep.indepFun hij)
        (hint i) (hint j)).const_mul (M i j)

/-- **Unbiasedness of `kpmSampleTraceEst` over `ℝ`**: for `s ≥ 1` probing vectors with independent,
centered, unit-variance coordinates, the expectation of `kpmSampleTraceEst A k` equals
`(aeval A (T_k)).trace`. -/
theorem integral_kpmSampleTraceEst_eq_trace {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} (A : Matrix n n ℝ) (k : ℕ) {s : ℕ} (hs : 1 ≤ s)
    {X : Fin s → n → Ω → ℝ}
    (hindep : ∀ l, ProbabilityTheory.iIndepFun (X l) P)
    (hint : ∀ l i, MeasureTheory.Integrable (X l i) P)
    (hsq : ∀ l i, MeasureTheory.Integrable (fun ω ↦ X l i ω ^ 2) P)
    (hmean : ∀ l i, ∫ ω, X l i ω ∂P = 0)
    (hvar : ∀ l i, ∫ ω, X l i ω ^ 2 ∂P = 1) :
    ∫ ω, kpmSampleTraceEst A k (fun l i ↦ X l i ω) ∂P =
      (Polynomial.aeval A (Polynomial.Chebyshev.T ℝ k)).trace := by
  let M := Polynomial.aeval A (Polynomial.Chebyshev.T ℝ k)
  simp_rw [kpmSampleTraceEst_real_eq_hutchinsonSampleEst, ProbabilityTheory.hutchinsonSampleEst_def]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦
      integrable_hutchinsonEst_of_iIndepFun M (hindep l) (hint l) (hsq l)]
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin s)),
      ∫ ω, ProbabilityTheory.hutchinsonEst M (X l) ω ∂P = M.trace := fun l _ ↦
    ProbabilityTheory.integral_hutchinsonEst_eq_trace M (hindep l) (hint l) (hsq l) (hmean l)
      (hvar l)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hs)), one_mul]

/-- **Unbiasedness of `kpmSampleMomentEst` over `ℝ`**: for symmetric `A` and `s ≥ 1` probing
vectors with independent, centered, unit-variance coordinates, the expectation of
`kpmSampleMomentEst A k` equals `kpmMoment hA k`. -/
theorem integral_kpmSampleMomentEst_eq_kpmMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : ℕ) {s : ℕ}
    (hs : 1 ≤ s) {X : Fin s → n → Ω → ℝ}
    (hindep : ∀ l, ProbabilityTheory.iIndepFun (X l) P)
    (hint : ∀ l i, MeasureTheory.Integrable (X l i) P)
    (hsq : ∀ l i, MeasureTheory.Integrable (fun ω ↦ X l i ω ^ 2) P)
    (hmean : ∀ l i, ∫ ω, X l i ω ∂P = 0)
    (hvar : ∀ l i, ∫ ω, X l i ω ^ 2 ∂P = 1) :
    ∫ ω, kpmSampleMomentEst A k (fun l i ↦ X l i ω) ∂P = kpmMoment hA k := by
  simp_rw [kpmSampleMomentEst_def]
  rw [MeasureTheory.integral_const_mul,
    integral_kpmSampleTraceEst_eq_trace A k hs hindep hint hsq hmean hvar, kpmMoment_eq_re_trace,
    RCLike.re_to_real]

/-- **Gaussian concentration bound for `kpmSampleTraceEst`**: for i.i.d. standard Gaussian probing
entries `Z l i ~ N(0, 1)` (`s > 0`, `t ≥ 0`), `kpmSampleTraceEst A k` concentrates exponentially
around `(aeval A (T_k)).trace`. -/
theorem measureReal_abs_kpmSampleTraceEst_sub_trace_ge_le_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} (A : Matrix n n ℝ) (k : ℕ) {s : ℕ} (hs : 0 < s)
    {Z : Fin s → n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin s × n ↦ Z p.1 p.2) P)
    (hZ : ∀ l i, ProbabilityTheory.HasLaw (Z l i) (ProbabilityTheory.gaussianReal 0 1) P)
    {t : ℝ} (ht : 0 ≤ t) :
    let M := Polynomial.aeval A (Polynomial.Chebyshev.T ℝ k)
    P.real {ω | t ≤ |kpmSampleTraceEst A k (fun l i ↦ Z l i ω) - M.trace|} ≤
      2 * Real.exp (-((s : ℝ) * t ^ 2) /
        (2 * (32 * (∑ i : n, ∑ j : n, M i j ^ 2) + 8 * ‖M‖ * t))) := by
  intro M; simp_rw [kpmSampleTraceEst_real_eq_hutchinsonSampleEst]
  exact ProbabilityTheory.measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_gaussian M hs hindep
    hZ ht

/-- Truncated degree-`m` KPM approximate density of states
`(√(1 - t^2))⁻¹ * ∑ k ∈ range (m + 1), μ k * T_k(t)` on `(-1, 1)`. -/
def kpmApproxDOS (μ : ℕ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt (1 - t ^ 2))⁻¹ *
    ∑ k ∈ Finset.range (m + 1), μ k * (Polynomial.Chebyshev.T ℝ k).eval t

/-- Explicit formula for `kpmApproxDOS`. -/
theorem kpmApproxDOS_def (μ : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    kpmApproxDOS μ m t = (Real.sqrt (1 - t ^ 2))⁻¹ *
      ∑ k ∈ Finset.range (m + 1), μ k * (Polynomial.Chebyshev.T ℝ k).eval t := by rfl

/-- Master KPM duality identity: for any continuous test function `f` on `[-1, 1]`, integrating
`kpmApproxDOS (kpmMoment hA) m * f` over `[-1, 1]` evaluates the normalized spectral average of
`chebyshevTruncated f m`. -/
theorem integral_kpmApproxDOS_mul_eq {A : Matrix n n 𝕜} (hA : A.IsHermitian) (m : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    (∫ t in (-1 : ℝ)..1, kpmApproxDOS (kpmMoment hA) m t * f t) =
      (Fintype.card n : ℝ)⁻¹ *
        ∑ j : Fin (Fintype.card n), (chebyshevTruncated f m).eval (hA.eigenvaluesInc j) := by
  have hint_congr :
      (∫ t in (-1 : ℝ)..1, kpmApproxDOS (kpmMoment hA) m t * f t) =
        chebyshevInner
          (fun t ↦ ∑ k ∈ Finset.range (m + 1),
            kpmMoment hA k * (Polynomial.Chebyshev.T ℝ k).eval t) f := by
    rw [chebyshevInner_eq_intervalIntegral]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [kpmApproxDOS_def, div_eq_mul_inv]; ring
  rw [hint_congr, chebyshevInner_def]
  have hdist : ∀ s : ℝ,
      (∑ k ∈ Finset.range (m + 1), kpmMoment hA k * (Polynomial.Chebyshev.T ℝ k).eval s) * f s =
        ∑ k ∈ Finset.range (m + 1),
          kpmMoment hA k * (f s * (Polynomial.Chebyshev.T ℝ k).eval s) := fun s ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hdist]
  have hint_k : ∀ k ∈ Finset.range (m + 1),
      MeasureTheory.Integrable
        (fun s ↦ kpmMoment hA k * (f s * (Polynomial.Chebyshev.T ℝ k).eval s))
        Polynomial.Chebyshev.measureT := fun k _ ↦ by
    have hc : ContinuousOn (fun s ↦ (Polynomial.Chebyshev.T ℝ k).eval s) (Set.Icc (-1) 1) := by
      fun_prop
    exact (Polynomial.Chebyshev.integrable_measureT (hf.mul hc)).const_mul _
  rw [MeasureTheory.integral_finsetSum (Finset.range (m + 1)) hint_k]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ∫ s, kpmMoment hA k * (f s * (Polynomial.Chebyshev.T ℝ k).eval s)
          ∂Polynomial.Chebyshev.measureT =
        (Fintype.card n : ℝ)⁻¹ *
          ∑ j : Fin (Fintype.card n),
            chebyshevCoeff f k * (Polynomial.Chebyshev.T ℝ k).eval (hA.eigenvaluesInc j) := by
    intro k _
    rw [MeasureTheory.integral_const_mul, kpmMoment_def, Finset.mul_sum, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [chebyshevCoeff_def, div_mul_eq_div_mul_one_div, one_div]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [eval_chebyshevTruncated]

private lemma chebyshevTruncated_orthonormalChebyshev {j m : ℕ} (hjm : j ≤ m) :
    chebyshevTruncated (fun t ↦ (orthonormalChebyshev j).eval t) m = orthonormalChebyshev j := by
  have hj_mem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)
  rw [chebyshevTruncated_eq_sum_orthonormalChebyshev]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      chebyshevInner (fun t ↦ (orthonormalChebyshev j).eval t)
          (fun s ↦ (orthonormalChebyshev i).eval s) • orthonormalChebyshev i =
        if i = j then orthonormalChebyshev j else 0 := fun i _ ↦ by
    rw [chebyshevInner_orthonormalChebyshev]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ _ (fun _ ↦ _)]; simp [hj_mem]

private lemma chebyshevTruncated_add_cont {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (m : ℕ) :
    chebyshevTruncated (fun t ↦ f t + g t) m =
      chebyshevTruncated f m + chebyshevTruncated g m := by
  rw [chebyshevTruncated_eq_sum_orthonormalChebyshev,
    chebyshevTruncated_eq_sum_orthonormalChebyshev,
    chebyshevTruncated_eq_sum_orthonormalChebyshev, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadd : chebyshevInner (fun t ↦ f t + g t) (fun s ↦ (orthonormalChebyshev i).eval s) =
      chebyshevInner f (fun s ↦ (orthonormalChebyshev i).eval s) +
        chebyshevInner g (fun s ↦ (orthonormalChebyshev i).eval s) := by
    rw [chebyshevInner_def, chebyshevInner_def, chebyshevInner_def]; simp_rw [add_mul]
    exact MeasureTheory.integral_add
      (Polynomial.Chebyshev.integrable_measureT (hf.mul (by fun_prop)))
      (Polynomial.Chebyshev.integrable_measureT (hg.mul (by fun_prop)))
  rw [hadd, add_smul]

private lemma chebyshevTruncated_smul_fun (c : ℝ) (f : ℝ → ℝ) (m : ℕ) :
    chebyshevTruncated (fun t ↦ c * f t) m = c • chebyshevTruncated f m := by
  rw [chebyshevTruncated_eq_sum_orthonormalChebyshev,
    chebyshevTruncated_eq_sum_orthonormalChebyshev, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [chebyshevInner_smul_left, smul_smul]

/-- Truncating the Chebyshev expansion of any real polynomial `p` of degree at most `m` at order
`m` recovers `p` identically. -/
theorem chebyshevTruncated_eval_eq_self {p : ℝ[X]} {m : ℕ} (hp : p.natDegree ≤ m) :
    chebyshevTruncated (fun t ↦ p.eval t) m = p := by
  have haux : ∀ d : ℕ, d ≤ m → ∀ q : ℝ[X], q.natDegree ≤ d →
      chebyshevTruncated (fun t ↦ q.eval t) m = q := by
    intro d; induction d with
    | zero =>
      intro hm0 q hq0
      have hq_eq : q = (q.coeff 0 / (orthonormalChebyshev 0).coeff 0) • orthonormalChebyshev 0 := by
        have h0_deg : (orthonormalChebyshev 0).natDegree = 0 := natDegree_orthonormalChebyshev 0
        have h0_ne : (orthonormalChebyshev 0).coeff 0 ≠ 0 := by
          rw [orthonormalChebyshev_def, Nat.cast_zero, Polynomial.Chebyshev.T_zero,
            Polynomial.smul_eq_C_mul, mul_one, Polynomial.coeff_C_zero]
          exact (Real.sqrt_pos.mpr (div_pos (chebyshevFactor_pos 0) Real.pi_pos)).ne'
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq0)]
        conv_rhs => arg 2; rw [Polynomial.eq_C_of_natDegree_eq_zero h0_deg]
        rw [Polynomial.smul_C, smul_eq_mul, div_mul_cancel₀ _ h0_ne]
      rw [hq_eq]; simp_rw [Polynomial.eval_smul, smul_eq_mul]
      rw [chebyshevTruncated_smul_fun, chebyshevTruncated_orthonormalChebyshev hm0]
    | succ d ih =>
      intro hdm q hqd
      let ψ := orthonormalChebyshev (d + 1)
      have hψ_deg : ψ.natDegree = d + 1 := natDegree_orthonormalChebyshev (d + 1)
      have hψ_lc : ψ.coeff (d + 1) ≠ 0 := by
        rw [← hψ_deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_ne_zero]
        intro h0; have := congrArg Polynomial.natDegree h0
        rw [hψ_deg, Polynomial.natDegree_zero] at this; omega
      let c : ℝ := q.coeff (d + 1) / ψ.coeff (d + 1)
      let r : ℝ[X] := q - c • ψ
      have hr_deg : r.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        have hrc : r.coeff k = q.coeff k - c * ψ.coeff k := by
          simp only [r, Polynomial.smul_eq_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rw [hrc]
        rcases eq_or_ne k (d + 1) with rfl | hne
        · dsimp only [c]; rw [div_mul_cancel₀ _ hψ_lc, sub_self]
        · have hqk : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hψk : ψ.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hqk, hψk, mul_zero, sub_zero]
      have hq_decomp : q = r + c • ψ := by dsimp [r]; abel
      have heval_decomp : (fun t ↦ q.eval t) = fun t ↦ r.eval t + c * ψ.eval t := by
        ext t; rw [hq_decomp, Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul]
      rw [heval_decomp, chebyshevTruncated_add_cont (by fun_prop) (by fun_prop) m,
        ih (Nat.le_of_succ_le hdm) r hr_deg, chebyshevTruncated_smul_fun,
        chebyshevTruncated_orthonormalChebyshev hdm, ← hq_decomp]
  exact haux m le_rfl p hp

/-- **Exact KPM polynomial moment matching up to degree `m`**: for every `p : ℝ[X]` with
`p.natDegree ≤ m`, integrating `kpmApproxDOS (kpmMoment hA) m * p` over `[-1, 1]` equals the exact
spectral average `|n|⁻¹ * ∑ j, p.eval (hA.eigenvaluesInc j)`. -/
theorem integral_kpmApproxDOS_mul_eval_eq {A : Matrix n n 𝕜} (hA : A.IsHermitian) {m : ℕ}
    {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    (∫ t in (-1 : ℝ)..1, kpmApproxDOS (kpmMoment hA) m t * p.eval t) =
      (Fintype.card n : ℝ)⁻¹ * ∑ j : Fin (Fintype.card n), p.eval (hA.eigenvaluesInc j) := by
  rw [integral_kpmApproxDOS_mul_eq hA m (by fun_prop), chebyshevTruncated_eval_eq_self hp]

/-- Pairing reformulation of KPM polynomial moment exactness via `pencilDOSPairing`. -/
theorem integral_kpmApproxDOS_mul_eval_eq_pencilDOSPairing {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    (∫ t in (-1 : ℝ)..1, kpmApproxDOS (kpmMoment hA) m t * p.eval t) =
      pencilDOSPairing hA Matrix.PosDef.one (fun t ↦ p.eval t) := by
  rw [integral_kpmApproxDOS_mul_eval_eq hA hp, pencilDOSPairing_eq_sum,
    pencilEigenvalues_one_right hA Matrix.PosDef.one]

/-- **Geometric `O(ρ^{-m})` weak KPM convergence on Bernstein ellipses**: when `[Nonempty n]`,
all eigenvalues of `A` lie in `[-1, 1]`, and `g : ℝ → ℝ` extends holomorphically to `G` bounded by
`M` on `Complex.bernsteinEllipse ρ` (`1 < ρ`),
`|(∫ t in (-1)..1, kpmApproxDOS (kpmMoment hA) m t * g t) -
  pencilDOSPairing hA Matrix.PosDef.one g| ≤ 2 * M * ρ ^ (-m) / (ρ - 1)`. -/
theorem abs_integral_kpmApproxDOS_sub_pencilDOSPairing_le [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hspec : ∀ j, hA.eigenvaluesInc j ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ)
    {ρ M : ℝ} (hρ : 1 < ρ) {g : ℝ → ℝ} {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G (Complex.bernsteinEllipse ρ))
    (hG_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, G (t : ℂ) = (g t : ℂ))
    (hG_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖G w‖ ≤ M) :
    |(∫ t in (-1 : ℝ)..1, kpmApproxDOS (kpmMoment hA) m t * g t) -
        pencilDOSPairing hA Matrix.PosDef.one g| ≤
      2 * M * ρ ^ (-(m : ℤ)) / (ρ - 1) := by
  obtain ⟨gC, hg_eq, -⟩ := continuousMap_of_differentiableOn_bernsteinEllipse hρ hG_diff hG_ext
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr (gC.continuous.congr fun x ↦ (hg_eq x.1 x.2).symm)
  rw [integral_kpmApproxDOS_mul_eq hA m hg_cont, pencilDOSPairing_eq_sum,
    pencilEigenvalues_one_right hA Matrix.PosDef.one, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_inv, abs_of_pos (Nat.cast_pos.mpr Fintype.card_pos)]
  have hsum_le :
      |∑ j : Fin (Fintype.card n),
          ((chebyshevTruncated g m).eval (hA.eigenvaluesInc j) - g (hA.eigenvaluesInc j))| ≤
        (Fintype.card n : ℝ) * (2 * M * ρ ^ (-(m : ℤ)) / (ρ - 1)) := by
    calc |∑ j : Fin (Fintype.card n),
            ((chebyshevTruncated g m).eval (hA.eigenvaluesInc j) - g (hA.eigenvaluesInc j))|
        ≤ ∑ j : Fin (Fintype.card n),
            |(chebyshevTruncated g m).eval (hA.eigenvaluesInc j) - g (hA.eigenvaluesInc j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (Fintype.card n), (2 * M * ρ ^ (-(m : ℤ)) / (ρ - 1)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_sub_comm]
          exact abs_sub_chebyshevTruncated_le hρ hG_diff hG_ext hG_bound m (hspec j)
      _ = (Fintype.card n : ℝ) * (2 * M * ρ ^ (-(m : ℤ)) / (ρ - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (Fintype.card n : ℝ)⁻¹ *
        |∑ j : Fin (Fintype.card n),
          ((chebyshevTruncated g m).eval (hA.eigenvaluesInc j) - g (hA.eigenvaluesInc j))|
      ≤ (Fintype.card n : ℝ)⁻¹ * ((Fintype.card n : ℝ) * (2 * M * ρ ^ (-(m : ℤ)) / (ρ - 1))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * M * ρ ^ (-(m : ℤ)) / (ρ - 1) :=
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') _

/-- **Ritz residual eigenvalue inclusion bound**: for `[Nonempty n]`, Hermitian `A`, shift `μ : ℝ`,
and unit vector `u : EuclideanSpace 𝕜 n` (`‖u‖ = 1`), `A` possesses an eigenvalue within Euclidean
residual norm `‖(A - μ I) u‖` of `μ`. -/
theorem exists_abs_eigenvaluesInc_sub_le_norm_residual [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (μ : ℝ) {u : EuclideanSpace 𝕜 n} (hu : ‖u‖ = 1) :
    ∃ j : Fin (Fintype.card n),
      |hA.eigenvaluesInc j - μ| ≤ ‖(A - (μ : 𝕜) • (1 : Matrix n n 𝕜)).toEuclideanLin u‖ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let r := (A - (μ : 𝕜) • (1 : Matrix n n 𝕜)).toEuclideanLin u
  have hu_sum : ∑ i : Fin (Fintype.card n), ‖b.repr u i‖ ^ 2 = 1 := by
    have hsq := b.sum_sq_norm_inner_right u
    simp_rw [← b.repr_apply_apply] at hsq; rw [hsq, hu, one_pow]
  have hr_sum : ∑ i : Fin (Fintype.card n), ‖b.repr r i‖ ^ 2 = ‖r‖ ^ 2 := by
    have hsq := b.sum_sq_norm_inner_right r
    simp_rw [← b.repr_apply_apply] at hsq; exact hsq
  have hr_coord : ∀ i : Fin (Fintype.card n),
      ‖b.repr r i‖ ^ 2 = |hA.eigenvalues₀ i - μ| ^ 2 * ‖b.repr u i‖ ^ 2 := fun i ↦ by
    have hAb : A.toEuclideanLin (b i) = (hA.eigenvalues₀ i : 𝕜) • b i :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace i
    have h1b : (1 : Matrix n n 𝕜).toEuclideanLin (b i) = b i := by simp [Matrix.toEuclideanLin]
    have hsymm_sub : ((A - (μ : 𝕜) • (1 : Matrix n n 𝕜)).toEuclideanLin).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.sub (Matrix.IsHermitian.real_smul_one μ))
    have hinner : ⟪b i, r⟫_𝕜 = ((hA.eigenvalues₀ i - μ : ℝ) : 𝕜) * ⟪b i, u⟫_𝕜 := by
      dsimp [r]
      rw [← hsymm_sub (b i) u, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        hAb, h1b, ← sub_smul, inner_smul_left]; simp
    rw [b.repr_apply_apply, b.repr_apply_apply, hinner, norm_mul, RCLike.norm_ofReal, mul_pow]
  have huniv_ne : (Finset.univ : Finset (Fin (Fintype.card n))).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp Fintype.card_pos)
  obtain ⟨j₀, -, hj₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun j ↦ |hA.eigenvaluesInc j - μ|) huniv_ne
  refine ⟨j₀, le_of_sq_le_sq ?_ (norm_nonneg r)⟩
  calc |hA.eigenvaluesInc j₀ - μ| ^ 2
      = |hA.eigenvaluesInc j₀ - μ| ^ 2 * ∑ i : Fin (Fintype.card n), ‖b.repr u i‖ ^ 2 := by
        rw [hu_sum, mul_one]
    _ = ∑ i : Fin (Fintype.card n), |hA.eigenvaluesInc j₀ - μ| ^ 2 * ‖b.repr u i‖ ^ 2 :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin (Fintype.card n), |hA.eigenvalues₀ i - μ| ^ 2 * ‖b.repr u i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [show hA.eigenvalues₀ i = hA.eigenvaluesInc i.rev by
          rw [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev]]
        exact pow_le_pow_left₀ (abs_nonneg _) (hj₀_min i.rev (Finset.mem_univ _)) 2
    _ = ‖r‖ ^ 2 := by simp_rw [← hr_coord, hr_sum]

/-- Interval-inclusion form of the Ritz residual bound: for `‖u‖ = 1` and
`η = ‖(A - μ I).toEuclideanLin u‖`, some eigenvalue of `A` lies in `[μ - η, μ + η]`. -/
theorem exists_eigenvaluesInc_mem_Icc_residual [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (μ : ℝ) {u : EuclideanSpace 𝕜 n} (hu : ‖u‖ = 1) :
    let η := ‖(A - (μ : 𝕜) • (1 : Matrix n n 𝕜)).toEuclideanLin u‖
    ∃ j : Fin (Fintype.card n), hA.eigenvaluesInc j ∈ Set.Icc (μ - η) (μ + η) := by
  intro η; obtain ⟨j, hj⟩ := exists_abs_eigenvaluesInc_sub_le_norm_residual hA μ hu
  exact ⟨j, by linarith [(abs_sub_le_iff.mp hj).2], by linarith [(abs_sub_le_iff.mp hj).1]⟩

end StandardKPM

/-! ### 4. The Kernel Polynomial Method for Generalized Eigenvalue Problems -/

section GeneralizedKPM
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma inv_cfcSqrt_mul_self_eq_inv {B : Matrix n n 𝕜} (hB : B.PosDef) :
    (CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ = B⁻¹ := by
  have hdet : IsUnit (CFC.sqrt B).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt hB)
  refine (Matrix.inv_eq_left_inv ?_).symm
  conv_lhs => rhs; rw [← CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  calc ((CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹) * (CFC.sqrt B * CFC.sqrt B)
      = (CFC.sqrt B)⁻¹ * ((CFC.sqrt B)⁻¹ * CFC.sqrt B) * CFC.sqrt B := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet]

/-- **Generalized KPM square-root recurrence transformation**: the single-`B⁻¹` recurrence
`w_k = chebyshevVecIter (rescaledMatrix a b (B⁻¹ * A)) ((CFC.sqrt B)⁻¹ *ᵥ v₀) k` satisfies
`w_k = (CFC.sqrt B)⁻¹ *ᵥ v_k`, where
`v_k = chebyshevVecIter (rescaledMatrix a b (pencilSymmetrized A B)) v₀ k`. -/
theorem chebyshevVecIter_rescaledMatrix_inv_mul_eq (a b : ℝ) (A : Matrix n n 𝕜)
    {B : Matrix n n 𝕜} (hB : B.PosDef) (v₀ : n → 𝕜) (k : ℕ) :
    chebyshevVecIter (rescaledMatrix a b (B⁻¹ * A)) ((CFC.sqrt B)⁻¹ *ᵥ v₀) k =
      (CFC.sqrt B)⁻¹ *ᵥ chebyshevVecIter (rescaledMatrix a b (pencilSymmetrized A B)) v₀ k :=
  chebyshevVecIter_intertwine (mul_rescaledMatrix_of_comm a b (by
    simp only [pencilSymmetrized_def, ← Matrix.mul_assoc, inv_cfcSqrt_mul_self_eq_inv hB])) v₀ k

/-- **Generalized KPM square-root quadratic-form identity**:
`star v₀ ⬝ᵥ v_k = bInner B w_0 w_k` where `w_0 = (CFC.sqrt B)⁻¹ *ᵥ v₀`. -/
theorem dotProduct_chebyshevVecIter_pencilSymmetrized_eq_bInner (a b : ℝ) (A : Matrix n n 𝕜)
    {B : Matrix n n 𝕜} (hB : B.PosDef) (v₀ : n → 𝕜) (k : ℕ) :
    star v₀ ⬝ᵥ chebyshevVecIter (rescaledMatrix a b (pencilSymmetrized A B)) v₀ k =
      bInner B ((CFC.sqrt B)⁻¹ *ᵥ v₀)
        (chebyshevVecIter (rescaledMatrix a b (B⁻¹ * A)) ((CFC.sqrt B)⁻¹ *ᵥ v₀) k) := by
  rw [chebyshevVecIter_rescaledMatrix_inv_mul_eq a b A hB v₀ k, bInner_def, Matrix.star_mulVec,
    Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    (posDef_inv_cfcSqrt hB).isHermitian.eq, ← Matrix.mul_assoc, ← pencilSymmetrized_def,
    pencilSymmetrized_self hB, Matrix.vecMul_one]

/-- **Generalized KPM Cholesky recurrence transformation**: for any invertible factor `L`
(`IsUnit L`) with `B = L * Lᴴ`, the single-`B⁻¹` recurrence with `w_0 = (Lᴴ)⁻¹ *ᵥ v₀` satisfies
`w_k = (Lᴴ)⁻¹ *ᵥ chebyshevVecIter (rescaledMatrix a b (choleskySymmetrized A L)) v₀ k`. -/
theorem chebyshevVecIter_rescaledMatrix_cholesky_eq (a b : ℝ) (A : Matrix n n 𝕜)
    {B L : Matrix n n 𝕜} (hL : IsUnit L) (hBL : B = L * Lᴴ) (v₀ : n → 𝕜) (k : ℕ) :
    chebyshevVecIter (rescaledMatrix a b (B⁻¹ * A)) ((Lᴴ)⁻¹ *ᵥ v₀) k =
      (Lᴴ)⁻¹ *ᵥ chebyshevVecIter (rescaledMatrix a b (choleskySymmetrized A L)) v₀ k := by
  have hL_det : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hLH_det : IsUnit Lᴴ.det := by rw [Matrix.det_conjTranspose]; exact hL_det.star
  have hBinv : B⁻¹ = (Lᴴ)⁻¹ * L⁻¹ := by
    rw [hBL]; refine Matrix.inv_eq_left_inv ?_
    calc ((Lᴴ)⁻¹ * L⁻¹) * (L * Lᴴ) = (Lᴴ)⁻¹ * (L⁻¹ * L) * Lᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul L hL_det, Matrix.mul_one, Matrix.nonsing_inv_mul Lᴴ hLH_det]
  refine chebyshevVecIter_intertwine (mul_rescaledMatrix_of_comm a b ?_) v₀ k
  simp only [choleskySymmetrized_def, ← Matrix.mul_assoc, ← hBinv]

/-- **Generalized KPM Cholesky quadratic-form identity**: for any invertible factor `L` with
`B = L * Lᴴ`, `star v₀ ⬝ᵥ vL_k = bInner B ((Lᴴ)⁻¹ *ᵥ v₀) wL_k`. -/
theorem dotProduct_chebyshevVecIter_choleskySymmetrized_eq_bInner (a b : ℝ) (A : Matrix n n 𝕜)
    {B L : Matrix n n 𝕜} (hL : IsUnit L) (hBL : B = L * Lᴴ) (v₀ : n → 𝕜) (k : ℕ) :
    star v₀ ⬝ᵥ chebyshevVecIter (rescaledMatrix a b (choleskySymmetrized A L)) v₀ k =
      bInner B ((Lᴴ)⁻¹ *ᵥ v₀)
        (chebyshevVecIter (rescaledMatrix a b (B⁻¹ * A)) ((Lᴴ)⁻¹ *ᵥ v₀) k) := by
  have hL_det : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hLH_det : IsUnit Lᴴ.det := by rw [Matrix.det_conjTranspose]; exact hL_det.star
  have hL_conj : ((Lᴴ)⁻¹)ᴴ = L⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose]
  rw [chebyshevVecIter_rescaledMatrix_cholesky_eq a b A hL hBL v₀ k, bInner_def,
    Matrix.star_mulVec, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    hL_conj, hBL]
  have hprod : L⁻¹ * ((L * Lᴴ) * (Lᴴ)⁻¹) = 1 := by
    calc L⁻¹ * ((L * Lᴴ) * (Lᴴ)⁻¹) = (L⁻¹ * L) * (Lᴴ * (Lᴴ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul L hL_det, Matrix.mul_nonsing_inv Lᴴ hLH_det, Matrix.mul_one]
  rw [hprod, Matrix.vecMul_one]

/-- Trace of `aeval (rescaledMatrix a b (B⁻¹ * A)) p` equals
`∑ j, RCLike.ofReal (p.eval (toUnitInterval a b (pencilEigenvalues hA hB j)))`. -/
theorem trace_aeval_rescaledMatrix_inv_mul (a b : ℝ) {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) (p : ℝ[X]) :
    Matrix.trace (Polynomial.aeval (rescaledMatrix a b (B⁻¹ * A)) p) =
      ∑ j : Fin (Fintype.card n),
        RCLike.ofReal (p.eval (toUnitInterval a b (pencilEigenvalues hA hB j))) := by
  let q : ℝ[X] := Polynomial.C (-intervalCenter a b / intervalHalfWidth a b) +
    Polynomial.C ((intervalHalfWidth a b)⁻¹) * Polynomial.X
  rw [rescaledMatrix_eq_aeval a b (B⁻¹ * A), ← Polynomial.aeval_comp,
    trace_aeval_inv_mul_eq_sum_pencilEigenvalues hA hB (p.comp q)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; rw [Polynomial.eval_comp]; congr 1
  simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    toUnitInterval_def]; ring

/-- Generalized `k`-th KPM Chebyshev moment of a Hermitian definite pencil `(A, B)` rescaled from
`[a, b]` to `[-1, 1]`. -/
def genKpmMoment (a b : ℝ) {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) (k : ℕ) : ℝ :=
  (chebyshevFactor k / ((Fintype.card n : ℝ) * Real.pi)) *
    ∑ j : Fin (Fintype.card n),
      (Polynomial.Chebyshev.T ℝ k).eval (toUnitInterval a b (pencilEigenvalues hA hB j))

/-- Explicit formula for `genKpmMoment`. -/
theorem genKpmMoment_def (a b : ℝ) {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    (k : ℕ) :
    genKpmMoment a b hA hB k = (chebyshevFactor k / ((Fintype.card n : ℝ) * Real.pi)) *
      ∑ j : Fin (Fintype.card n),
        (Polynomial.Chebyshev.T ℝ k).eval (toUnitInterval a b (pencilEigenvalues hA hB j)) := by rfl

/-- **Generalized KPM moment trace identity**: the scaled real trace of
`aeval (rescaledMatrix a b (B⁻¹ * A)) (T_k)` equals `genKpmMoment a b hA hB k`. -/
theorem genKpmMoment_eq_re_trace (a b : ℝ) {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) (k : ℕ) :
    (chebyshevFactor k / ((Fintype.card n : ℝ) * Real.pi)) *
        RCLike.re (Matrix.trace
          (Polynomial.aeval (rescaledMatrix a b (B⁻¹ * A)) (Polynomial.Chebyshev.T ℝ k))) =
      (chebyshevFactor k / ((Fintype.card n : ℝ) * Real.pi)) *
        ∑ j : Fin (Fintype.card n),
          (Polynomial.Chebyshev.T ℝ k).eval (toUnitInterval a b (pencilEigenvalues hA hB j)) := by
  rw [trace_aeval_rescaledMatrix_inv_mul a b hA hB, map_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _

/-- For `a < b`, `genKpmMoment a b hA hB` coincides with `kpmMoment` of the rescaled symmetrized
matrix `rescaledMatrix a b (pencilSymmetrized A B)`. -/
theorem genKpmMoment_eq_kpmMoment_pencilSymmetrized {a b : ℝ} (hab : a < b) {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (k : ℕ) :
    genKpmMoment a b hA hB k =
      kpmMoment (isHermitian_rescaledMatrix a b (isHermitian_pencilSymmetrized hA hB)) k := by
  rw [genKpmMoment_def, kpmMoment_def]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eigenvaluesInc_rescaledMatrix hab (isHermitian_pencilSymmetrized hA hB) j,
    pencilEigenvalues_def]

/-- For `a < b` and any factorization `B = L * Lᴴ`, `genKpmMoment a b hA hB` coincides with
`kpmMoment` of `rescaledMatrix a b (choleskySymmetrized A L)`. -/
theorem genKpmMoment_eq_kpmMoment_choleskySymmetrized {a b : ℝ} (hab : a < b)
    {A B L : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) (hBL : B = L * Lᴴ) (k : ℕ) :
    genKpmMoment a b hA hB k =
      kpmMoment (isHermitian_rescaledMatrix a b (isHermitian_choleskySymmetrized hA L)) k := by
  rw [genKpmMoment_def, kpmMoment_def]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eigenvaluesInc_rescaledMatrix hab (isHermitian_choleskySymmetrized hA L) j,
    congrFun (eigenvaluesInc_choleskySymmetrized hA hB hBL) j]

end GeneralizedKPM
end Papers.arxiv_1706_06610
