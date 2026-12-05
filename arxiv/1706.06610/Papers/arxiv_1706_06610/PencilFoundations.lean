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

public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.Analysis.Matrix.PencilInertia
public import PaperLib.Analysis.Matrix.Perturbation
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Foundations of Hermitian Definite Matrix Pencils, Spectral Densities, and Perturbation Bounds

For finite matrices over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), this module establishes under
standard Lean axioms the foundational spectral, measure-theoretic, congruence, and perturbation
theory of Hermitian definite matrix pencils `(A, B)` (`A.IsHermitian` and `B.PosDef`) underlying
fast factorization-free estimation of the density of states (DOS):

1. **Square-root symmetrization, ordered spectrum, simultaneous diagonalization, and inertia**:
   `pencilSymmetrized A B = B^{-1/2} A B^{-1/2}`, ascending generalized eigenvalues
   `pencilEigenvalues hA hB`, `B`-orthonormal simultaneous diagonalization
   (`pencilEigenvectorMatrix`, `pencilEigenvectorMatrixFin`), columnwise generalized eigenpairs, and
   Sylvester negative inertia of `A - μ B`.
2. **Formal DOS measure and interval counting**: `pencilDOS hA hB = n⁻¹ ∑_j δ_{λ_j}`, pairing
   `pencilDOSPairing`, coincidence with `Matrix.spectralMeasure` on `[Nonempty n]`, and exact
   interval counting `pencilEigenvalueCount hA hB a b` via integration against `pencilDOS`.
3. **Standard reductions, congruence invariance, and diagonal scaling**: `bInner`, `bNorm`,
   equivalence of `A x = λ B x` with `B⁻¹ A x = λ x` plus `B`-self-adjointness, charpoly equality,
   and polynomial trace formulas; Cholesky/factor symmetrization `L⁻¹ A L⁻ᴴ` and square-root
   symmetrization; invertible `*`-congruence invariance; and diagonal scaling by `diagPart B`.
4. **Extremal eigenvalues, condition number, and Nakatsukasa's Weyl-type perturbation**:
   `posDefMinEig`, `posDefMaxEig`, `‖B‖`, `‖B⁻¹‖`, `Matrix.l2CondNumber B`, Euclidean quadratic-form
   coercivity, and generalized eigenvalue perturbation bounds when `‖ΔB‖ < λ_{\min}(B)`.

## Main declarations

- `Papers.arxiv_1706_06610.posDef_inv_cfcSqrt`, `Papers.arxiv_1706_06610.isUnit_cfcSqrt`,
  `Papers.arxiv_1706_06610.pencilSymmetrized`, `Papers.arxiv_1706_06610.pencilEigenvalues`,
  `Papers.arxiv_1706_06610.pencilEigenvectorMatrix`,
  `Papers.arxiv_1706_06610.pencilEigenvectorMatrixFin`,
  `Papers.arxiv_1706_06610.exists_pencil_sorted_eigendecomp`,
  `Papers.arxiv_1706_06610.exists_pencil_sorted_eigendecomp_fin`,
  `Papers.arxiv_1706_06610.negInertia_sub_real_smul_eq_card_lt`.
- `Papers.arxiv_1706_06610.pencilDOS`, `Papers.arxiv_1706_06610.pencilDOSPairing`,
  `Papers.arxiv_1706_06610.pencilDOS_eq_spectralMeasure`,
  `Papers.arxiv_1706_06610.pencilEigenvalueCount`,
  `Papers.arxiv_1706_06610.pencilEigenvalueCount_eq_card_mul_real`,
  `Papers.arxiv_1706_06610.pencilEigenvalueCount_eq_setIntegral`.
- `Papers.arxiv_1706_06610.bInner`, `Papers.arxiv_1706_06610.bNorm`,
  `Papers.arxiv_1706_06610.isPencilEigenpair_iff_inv_mul_mulVec`,
  `Papers.arxiv_1706_06610.bInner_inv_mul_left`,
  `Papers.arxiv_1706_06610.trace_aeval_inv_mul_eq_sum_pencilEigenvalues`,
  `Papers.arxiv_1706_06610.choleskySymmetrized`,
  `Papers.arxiv_1706_06610.exists_isLowerTriangular_isUnit_mul_conjTranspose_self`,
  `Papers.arxiv_1706_06610.isPencilEigenpair_iff_choleskySymmetrized`,
  `Papers.arxiv_1706_06610.eigenvaluesInc_choleskySymmetrized`,
  `Papers.arxiv_1706_06610.isPencilEigenpair_iff_pencilSymmetrized`,
  `Papers.arxiv_1706_06610.pencilEigenvalues_conjTranspose_mul_mul`,
  `Papers.arxiv_1706_06610.diagPart`, `Papers.arxiv_1706_06610.diagScaledMatrix`,
  `Papers.arxiv_1706_06610.pencilEigenvalues_diagScaledMatrix`,
  `Papers.arxiv_1706_06610.isPencilEigenpair_iff_diagScaledMatrix`.
- `Papers.arxiv_1706_06610.posDefMinEig`, `Papers.arxiv_1706_06610.posDefMaxEig`,
  `Papers.arxiv_1706_06610.posDefMaxEig_eq_norm`,
  `Papers.arxiv_1706_06610.norm_inv_eq_inv_posDefMinEig`,
  `Papers.arxiv_1706_06610.l2CondNumber_eq_div`,
  `Papers.arxiv_1706_06610.posDefMinEig_mul_norm_sq_le_re_inner`,
  `Papers.arxiv_1706_06610.posDef_add_of_norm_lt_posDefMinEig`,
  `Papers.arxiv_1706_06610.abs_pencilEigenvalues_sub_le`,
  `Papers.arxiv_1706_06610.abs_pencilEigenvalues_sub_le_weyl`.

## Source correspondence

- `gdos.tex` (`arXiv:1706.06610v1`), Section 1, equations (1.1)--(1.5) (lines 87--245): DOS
  distribution, interval eigenvalue count, generalized eigenvalue problem `A x = λ B x`, and
  simultaneous diagonalization.
- `gdos.tex` (`arXiv:1706.06610v1`), Section 2, equations (2.1)--(2.3) (lines 254--296): standard
  reductions via `B⁻¹ A`, `L⁻¹ A L⁻ᴴ`, and `B^{-1/2} A B^{-1/2}`.
- `gdos.tex` (`arXiv:1706.06610v1`), Subsection 2.3, equation (2.20), Theorem 2.5, and equation
  (2.24) (lines 702--754): congruence invariance, diagonal scaling, condition number of `B`, and
  Nakatsukasa's perturbation bound for Hermitian definite pencils.
-/

public section
noncomputable section

open MeasureTheory Polynomial
open scoped BigOperators ComplexOrder ENNReal Finset InnerProductSpace Matrix
  Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_1706_06610

/-! ### 1. Hermitian Definite Pencils, Ordered Eigenvalues, Simultaneous Diagonalization, Inertia -/

section PencilHelpers

/-- For positive-definite `B` over `𝕜`, `(CFC.sqrt B)⁻¹` is positive definite. -/
theorem posDef_inv_cfcSqrt {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {B : Matrix n n 𝕜}
    (hB : B.PosDef) : ((CFC.sqrt B)⁻¹).PosDef :=
  (Matrix.posDef_iff_posSemidef_and_mulVec_injective.mpr
    ⟨Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B),
      Matrix.mulVec_injective_of_isUnit (hB.isStrictlyPositive.isUnit_cfcSqrt B)⟩).inv

/-- For positive-definite `B` over `𝕜`, `CFC.sqrt B` is invertible (`IsUnit`). -/
theorem isUnit_cfcSqrt {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {B : Matrix n n 𝕜} (hB : B.PosDef) : IsUnit (CFC.sqrt B) :=
  hB.isStrictlyPositive.isUnit_cfcSqrt B
private lemma isUnit_det_cfcSqrt {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {B : Matrix n n 𝕜} (hB : B.PosDef) : IsUnit (CFC.sqrt B).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt hB)

private lemma isHermitian_inv_cfcSqrt {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {B : Matrix n n 𝕜} (hB : B.PosDef) : ((CFC.sqrt B)⁻¹).IsHermitian :=
  (posDef_inv_cfcSqrt hB).isHermitian
private lemma inv_diagonal {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : n → K}
    (hd : ∀ i, d i ≠ 0) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i ↦ (d i)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, hd, Matrix.one_apply]
private lemma cfcSqrt_diagonal_of_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal fun i ↦ (d i : 𝕜)) =
      Matrix.diagonal fun i ↦ (Real.sqrt (d i) : 𝕜) := by
  have hD : (Matrix.diagonal fun i ↦ (d i : 𝕜)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ RCLike.ofReal_nonneg.mpr (hd i)
  have hS : (Matrix.diagonal fun i ↦ (Real.sqrt (d i) : 𝕜)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg (d i))
  refine (CFC.sqrt_eq_iff _ _ hD.nonneg hS.nonneg).mpr ?_; rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext i; rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hd i)]
end PencilHelpers

section PencilSpectrumAndDecomp

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- Square-root symmetrized matrix `(CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹` of a pencil `(A, B)`. -/
def pencilSymmetrized (A B : Matrix n n 𝕜) : Matrix n n 𝕜 := (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹
theorem pencilSymmetrized_def (A B : Matrix n n 𝕜) :
    pencilSymmetrized A B = (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹ := by rfl
@[simp, grind =] theorem pencilSymmetrized_zero_left (B : Matrix n n 𝕜) :
    pencilSymmetrized (0 : Matrix n n 𝕜) B = 0 := by simp [pencilSymmetrized_def]
@[simp, grind =] theorem pencilSymmetrized_neg_left (A B : Matrix n n 𝕜) :
    pencilSymmetrized (-A) B = -pencilSymmetrized A B := by simp [pencilSymmetrized_def]

/-- Left additivity of `pencilSymmetrized`. -/
theorem pencilSymmetrized_add_left (A₁ A₂ B : Matrix n n 𝕜) :
    pencilSymmetrized (A₁ + A₂) B = pencilSymmetrized A₁ B + pencilSymmetrized A₂ B := by
  simp [pencilSymmetrized_def, Matrix.mul_add, Matrix.add_mul]

/-- Left scalar linearity of `pencilSymmetrized`. -/
theorem pencilSymmetrized_smul_left (c : 𝕜) (A B : Matrix n n 𝕜) :
    pencilSymmetrized (c • A) B = c • pencilSymmetrized A B := by simp [pencilSymmetrized_def]
@[simp, grind =] theorem pencilSymmetrized_one_right (A : Matrix n n 𝕜) :
    pencilSymmetrized A (1 : Matrix n n 𝕜) = A := by simp [pencilSymmetrized_def, CFC.sqrt_one]

/-- For positive-definite `B`, `pencilSymmetrized B B = 1`. -/
@[simp, grind =] theorem pencilSymmetrized_self {B : Matrix n n 𝕜} (hB : B.PosDef) :
    pencilSymmetrized B B = 1 := by
  have hdet := isUnit_det_cfcSqrt hB
  rw [pencilSymmetrized_def]
  conv_lhs => arg 1; arg 2; rw [← CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  calc ((CFC.sqrt B)⁻¹ * (CFC.sqrt B * CFC.sqrt B)) * (CFC.sqrt B)⁻¹
      = ((CFC.sqrt B)⁻¹ * CFC.sqrt B) * (CFC.sqrt B * (CFC.sqrt B)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- For diagonal `A = \mathrm{diag}(a)` and positive diagonal `B = \mathrm{diag}(b)`,
`pencilSymmetrized A B = \mathrm{diag}(a / b)`. -/
theorem pencilSymmetrized_diagonal {a b : n → ℝ} (hb : ∀ i, 0 < b i) :
    pencilSymmetrized (Matrix.diagonal fun i ↦ (a i : 𝕜)) (Matrix.diagonal fun i ↦ (b i : 𝕜)) =
      Matrix.diagonal fun i ↦ ((a i / b i : ℝ) : 𝕜) := by
  have hne : ∀ i, (Real.sqrt (b i) : 𝕜) ≠ 0 := fun i ↦
    RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hb i)).ne'
  rw [pencilSymmetrized_def, cfcSqrt_diagonal_of_nonneg fun i ↦ (hb i).le, inv_diagonal hne,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  have hreal : (Real.sqrt (b i))⁻¹ * a i * (Real.sqrt (b i))⁻¹ = a i / b i := by
    rw [show (Real.sqrt (b i))⁻¹ * a i * (Real.sqrt (b i))⁻¹ =
        a i * (Real.sqrt (b i) * Real.sqrt (b i))⁻¹ by rw [mul_inv]; ring,
      Real.mul_self_sqrt (hb i).le, div_eq_mul_inv]
  simpa [RCLike.ofReal_mul, RCLike.ofReal_inv] using congrArg (RCLike.ofReal (K := 𝕜)) hreal

/-- When `A` is Hermitian and `B` is positive definite, `pencilSymmetrized A B` is Hermitian. -/
theorem isHermitian_pencilSymmetrized {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) : (pencilSymmetrized A B).IsHermitian := by
  have hS : ((CFC.sqrt B)⁻¹)ᴴ = (CFC.sqrt B)⁻¹ := (isHermitian_inv_cfcSqrt hB).eq
  rw [pencilSymmetrized_def]; nth_rw 1 [← hS]
  exact Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt B)⁻¹ hA

/-- Ascending generalized eigenvalues `λ₁ ≤ ⋯ ≤ λ_n` of a Hermitian definite pencil `(A, B)`. -/
def pencilEigenvalues {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    Fin (Fintype.card n) → ℝ := (isHermitian_pencilSymmetrized hA hB).eigenvaluesInc
theorem pencilEigenvalues_def {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    pencilEigenvalues hA hB = (isHermitian_pencilSymmetrized hA hB).eigenvaluesInc := by rfl

/-- Proof-irrelevance congruence for `pencilEigenvalues`. -/
theorem pencilEigenvalues_congr {A A' B B' : Matrix n n 𝕜} (hAA : A = A') (hBB : B = B')
    (hA : A.IsHermitian) (hA' : A'.IsHermitian) (hB : B.PosDef) (hB' : B'.PosDef) :
    pencilEigenvalues hA hB = pencilEigenvalues hA' hB' := by subst hAA; subst hBB; rfl

/-- The generalized eigenvalues `pencilEigenvalues hA hB` are nondecreasing (`Monotone`). -/
theorem pencilEigenvalues_mono {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    Monotone (pencilEigenvalues hA hB) :=
  (isHermitian_pencilSymmetrized hA hB).eigenvaluesInc_mono

/-- Negating `A` negates and reverses `pencilEigenvalues`. -/
theorem pencilEigenvalues_neg {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    (i : Fin (Fintype.card n)) :
    pencilEigenvalues hA.neg hB i = -pencilEigenvalues hA hB i.rev := by
  rw [pencilEigenvalues_def, pencilEigenvalues_def,
    Matrix.IsHermitian.eigenvaluesInc_congr (pencilSymmetrized_neg_left A B)
      (isHermitian_pencilSymmetrized hA.neg hB) (isHermitian_pencilSymmetrized hA hB).neg,
    Matrix.IsHermitian.eigenvaluesInc_neg]
@[simp, grind =] theorem pencilEigenvalues_neg_rev {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (i : Fin (Fintype.card n)) :
    pencilEigenvalues hA.neg hB i.rev = -pencilEigenvalues hA hB i := by
  rw [pencilEigenvalues_neg, Fin.rev_rev]
/-- Shifting `A` by `(c : 𝕜) • B` shifts every ordered generalized eigenvalue by `+ c`. -/
@[grind =] theorem pencilEigenvalues_add_real_smul {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (c : ℝ) (i : Fin (Fintype.card n)) :
    pencilEigenvalues (hA.add (hB.isHermitian.real_smul c)) hB i =
      pencilEigenvalues hA hB i + c := by
  have heq : pencilSymmetrized (A + (c : 𝕜) • B) B =
      (c : 𝕜) • (1 : Matrix n n 𝕜) + ((1 : ℝ) : 𝕜) • pencilSymmetrized A B := by
    rw [pencilSymmetrized_add_left, pencilSymmetrized_smul_left, pencilSymmetrized_self hB,
      RCLike.ofReal_one, one_smul, add_comm]
  have hH := isHermitian_pencilSymmetrized hA hB
  have hAff := hH.real_smul_one_add_real_smul c 1
  rw [pencilEigenvalues_def, pencilEigenvalues_def,
    Matrix.IsHermitian.eigenvaluesInc_congr heq _ hAff,
    hH.eigenvaluesInc_smul_one_add_of_nonneg c zero_le_one hAff i]; ring

/-- Subtracting `(c : 𝕜) • B` from `A` shifts every ordered generalized eigenvalue by `- c`. -/
@[grind =] theorem pencilEigenvalues_sub_real_smul {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (c : ℝ) (i : Fin (Fintype.card n)) :
    pencilEigenvalues (hA.sub (hB.isHermitian.real_smul c)) hB i =
      pencilEigenvalues hA hB i - c := by
  have heq : A - (c : 𝕜) • B = A + ((-c : ℝ) : 𝕜) • B := by simp [sub_eq_add_neg, neg_smul]
  have hcongr := pencilEigenvalues_congr heq rfl
    (hA.sub (hB.isHermitian.real_smul c)) (hA.add (hB.isHermitian.real_smul (-c))) hB hB
  rw [congrFun hcongr i, pencilEigenvalues_add_real_smul hA hB (-c) i]; ring

@[simp, grind =] theorem pencilEigenvalues_one_right {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (h1 : (1 : Matrix n n 𝕜).PosDef) : pencilEigenvalues hA h1 = hA.eigenvaluesInc :=
  Matrix.IsHermitian.eigenvaluesInc_congr (pencilSymmetrized_one_right A)
    (isHermitian_pencilSymmetrized hA h1) hA

/-- On `Fin m` with `0 < b i` and `Monotone (fun i ↦ a i / b i)`, `pencilEigenvalues` recovers the
sorted diagonal ratios `a i / b i`. -/
theorem pencilEigenvalues_diagonal {m : ℕ} {a b : Fin m → ℝ}
    (hb : ∀ i, 0 < b i) (hmono : Monotone fun i ↦ a i / b i)
    (hA : (Matrix.diagonal fun i ↦ (a i : 𝕜)).IsHermitian)
    (hB : (Matrix.diagonal fun i ↦ (b i : 𝕜)).PosDef)
    (i : Fin (Fintype.card (Fin m))) :
    pencilEigenvalues hA hB i =
      a (Fin.cast (Fintype.card_fin m) i) / b (Fin.cast (Fintype.card_fin m) i) := by
  have hD : (Matrix.diagonal fun j : Fin m ↦ ((a j / b j : ℝ) : 𝕜)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext j; simp)
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr (pencilSymmetrized_diagonal hb)
    (isHermitian_pencilSymmetrized hA hB) hD
  rw [pencilEigenvalues_def, congrFun hcongr i,
    Matrix.IsHermitian.eigenvaluesInc_diagonal hmono hD i]

/-! #### Simultaneous Sorted Eigen-Decomposition -/
private lemma eigenvalues_rev_equiv {S : Matrix n n 𝕜} (hS : S.IsHermitian)
    (j : Fin (Fintype.card n)) :
    hS.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j.rev) =
      hS.eigenvaluesInc j := by
  simp [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvaluesInc_def]

/-- Canonical `n × |n|` matrix `U = [u₁, …, u_{|n|}]` of `B`-orthonormal generalized eigenvectors
ordered by `pencilEigenvalues hA hB`. -/
def pencilEigenvectorMatrix {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    Matrix n (Fin (Fintype.card n)) 𝕜 :=
  (CFC.sqrt B)⁻¹ *
    ((isHermitian_pencilSymmetrized hA hB).eigenvectorUnitary : Matrix n n 𝕜).submatrix id
      (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))))
theorem pencilEigenvectorMatrix_def {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    pencilEigenvectorMatrix hA hB =
      (CFC.sqrt B)⁻¹ *
        ((isHermitian_pencilSymmetrized hA hB).eigenvectorUnitary : Matrix n n 𝕜).submatrix id
          (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))) := by
  rfl
private lemma sortedUnitary_props {S : Matrix n n 𝕜} (hS : S.IsHermitian) :
    let σ := Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
    let Q := (hS.eigenvectorUnitary : Matrix n n 𝕜).submatrix id σ
    Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧ Qᴴ * S * Q = Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvaluesInc) := by
  intro σ Q; let V : Matrix n n 𝕜 := (hS.eigenvectorUnitary : Matrix n n 𝕜)
  have hVH_V : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hV_VH : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have hdiag : Vᴴ * S * V = Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) := by
    simpa only [V, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
      hS.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨?_, ?_, ?_⟩
  · exact (Matrix.submatrix_mul_equiv Vᴴ V σ (Equiv.refl n) σ).trans
      (hVH_V.symm ▸ Matrix.submatrix_one_equiv σ)
  · exact (Matrix.submatrix_mul_equiv V Vᴴ (Equiv.refl n) σ (Equiv.refl n)).trans
      (hV_VH.symm ▸ Matrix.submatrix_one_equiv (Equiv.refl n))
  · have h1 : Qᴴ * S = (Vᴴ * S).submatrix σ (Equiv.refl n) := by
      ext i j
      simp only [Q, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Equiv.refl_apply, V]
    have h2 : (Vᴴ * S).submatrix σ (Equiv.refl n) * V.submatrix (Equiv.refl n) σ =
        (Vᴴ * S * V).submatrix σ σ :=
      Matrix.submatrix_mul_equiv (Vᴴ * S) V σ (Equiv.refl n) σ
    change Qᴴ * S * Q = _
    rw [h1, show Q = V.submatrix (Equiv.refl n) σ from rfl, h2, hdiag]; ext i j
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Function.comp_apply, σ,
      Equiv.trans_apply, Fin.revPerm_apply, eigenvalues_rev_equiv]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (Fin.revPerm.injective
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).injective h1))).elim
    · exact (h1 (congrArg (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
        (congrArg Fin.rev h2))).elim
    · rfl
@[simp, grind =] theorem conjTranspose_pencilEigenvectorMatrix_mul_right {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) :
    (pencilEigenvectorMatrix hA hB)ᴴ * B * pencilEigenvectorMatrix hA hB = 1 := by
  let hS := isHermitian_pencilSymmetrized hA hB
  let Q := (hS.eigenvectorUnitary : Matrix n n 𝕜).submatrix id
    (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))))
  have hU : pencilEigenvectorMatrix hA hB = (CFC.sqrt B)⁻¹ * Q := rfl
  calc (pencilEigenvectorMatrix hA hB)ᴴ * B * pencilEigenvectorMatrix hA hB
      = Qᴴ * pencilSymmetrized B B * Q := by
        rw [hU, Matrix.conjTranspose_mul, (isHermitian_inv_cfcSqrt hB).eq, pencilSymmetrized_def]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [pencilSymmetrized_self hB, Matrix.mul_one, (sortedUnitary_props hS).1]
@[simp, grind =] theorem conjTranspose_pencilEigenvectorMatrix_mul_left {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) :
    (pencilEigenvectorMatrix hA hB)ᴴ * A * pencilEigenvectorMatrix hA hB =
      Matrix.diagonal (RCLike.ofReal ∘ pencilEigenvalues hA hB) := by
  let hS := isHermitian_pencilSymmetrized hA hB
  let Q := (hS.eigenvectorUnitary : Matrix n n 𝕜).submatrix id
    (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))))
  have hU : pencilEigenvectorMatrix hA hB = (CFC.sqrt B)⁻¹ * Q := rfl
  calc (pencilEigenvectorMatrix hA hB)ᴴ * A * pencilEigenvectorMatrix hA hB
      = Qᴴ * pencilSymmetrized A B * Q := by
        rw [hU, Matrix.conjTranspose_mul, (isHermitian_inv_cfcSqrt hB).eq, pencilSymmetrized_def]
        simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (RCLike.ofReal ∘ pencilEigenvalues hA hB) := (sortedUnitary_props hS).2.2
private lemma inv_cfcSqrt_mul_self {B : Matrix n n 𝕜} (hB : B.PosDef) :
    (CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ = B⁻¹ := by
  have hdet := isUnit_det_cfcSqrt hB
  refine (Matrix.inv_eq_left_inv ?_).symm
  conv_lhs => rhs; rw [← CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  calc ((CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹) * (CFC.sqrt B * CFC.sqrt B)
      = (CFC.sqrt B)⁻¹ * ((CFC.sqrt B)⁻¹ * CFC.sqrt B) * CFC.sqrt B := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet]

/-- Outer-product inverse identity `U * Uᴴ = B⁻¹` for `U = pencilEigenvectorMatrix hA hB`. -/
theorem pencilEigenvectorMatrix_mul_conjTranspose {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) :
    pencilEigenvectorMatrix hA hB * (pencilEigenvectorMatrix hA hB)ᴴ = B⁻¹ := by
  let hS := isHermitian_pencilSymmetrized hA hB
  let Q := (hS.eigenvectorUnitary : Matrix n n 𝕜).submatrix id
    (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))))
  have hU : pencilEigenvectorMatrix hA hB = (CFC.sqrt B)⁻¹ * Q := rfl
  calc pencilEigenvectorMatrix hA hB * (pencilEigenvectorMatrix hA hB)ᴴ
      = (CFC.sqrt B)⁻¹ * (Q * Qᴴ) * (CFC.sqrt B)⁻¹ := by
        rw [hU, Matrix.conjTranspose_mul, (isHermitian_inv_cfcSqrt hB).eq]; simp [Matrix.mul_assoc]
    _ = B⁻¹ := by rw [(sortedUnitary_props hS).2.1, Matrix.mul_one, inv_cfcSqrt_mul_self hB]

/-- Matrix generalized eigenvalue identity `A * U = B * U * diagonal (pencilEigenvalues hA hB)`. -/
theorem mul_pencilEigenvectorMatrix {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    A * pencilEigenvectorMatrix hA hB =
      B * pencilEigenvectorMatrix hA hB *
        Matrix.diagonal (RCLike.ofReal ∘ pencilEigenvalues hA hB) := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hBUU : B * (pencilEigenvectorMatrix hA hB * (pencilEigenvectorMatrix hA hB)ᴴ) = 1 := by
    rw [pencilEigenvectorMatrix_mul_conjTranspose hA hB, Matrix.mul_nonsing_inv B hBdet]
  calc A * pencilEigenvectorMatrix hA hB
      = (B * (pencilEigenvectorMatrix hA hB * (pencilEigenvectorMatrix hA hB)ᴴ)) *
          (A * pencilEigenvectorMatrix hA hB) := by rw [hBUU, Matrix.one_mul]
    _ = B * pencilEigenvectorMatrix hA hB *
          ((pencilEigenvectorMatrix hA hB)ᴴ * A * pencilEigenvectorMatrix hA hB) := by
        simp only [Matrix.mul_assoc]
    _ = B * pencilEigenvectorMatrix hA hB *
          Matrix.diagonal (RCLike.ofReal ∘ pencilEigenvalues hA hB) := by
        rw [conjTranspose_pencilEigenvectorMatrix_mul_left hA hB]

/-- Every column `u_j` of `pencilEigenvectorMatrix hA hB` forms a generalized eigenpair of
`(A, B)` associated with `pencilEigenvalues hA hB j`. -/
theorem isPencilEigenpair_pencilEigenvectorMatrix_col {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (j : Fin (Fintype.card n)) :
    Matrix.IsPencilEigenpair A B (pencilEigenvalues hA hB j : 𝕜)
      (fun i ↦ pencilEigenvectorMatrix hA hB i j) := by
  let U := pencilEigenvectorMatrix hA hB
  rw [Matrix.isPencilEigenpair_iff]; refine ⟨fun hzero ↦ ?_, ?_⟩
  · have h1 : ((Uᴴ * B * U) j j : 𝕜) = 1 := by
      rw [conjTranspose_pencilEigenvectorMatrix_mul_right hA hB, Matrix.one_apply_eq]
    have hj : ∀ i, U i j = 0 := congrFun hzero
    exact one_ne_zero (h1.symm.trans (by simp [Matrix.mul_apply, hj]))
  · ext i; have hentry := congr_fun₂ (mul_pencilEigenvectorMatrix hA hB) i j
    rw [Matrix.mul_diagonal] at hentry
    simpa only [U, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, mul_comm (pencilEigenvalues hA hB j : 𝕜)] using hentry

/-- Simultaneous sorted generalized eigen-decomposition on an arbitrary finite index type `n`. -/
theorem exists_pencil_sorted_eigendecomp {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) :
    ∃ U : Matrix n (Fin (Fintype.card n)) 𝕜,
      Uᴴ * B * U = 1 ∧
      Uᴴ * A * U = Matrix.diagonal (RCLike.ofReal ∘ pencilEigenvalues hA hB) ∧
      U * Uᴴ = B⁻¹ ∧
      ∀ j : Fin (Fintype.card n),
        Matrix.IsPencilEigenpair A B (pencilEigenvalues hA hB j : 𝕜) (fun i ↦ U i j) :=
  ⟨pencilEigenvectorMatrix hA hB, conjTranspose_pencilEigenvectorMatrix_mul_right hA hB,
    conjTranspose_pencilEigenvectorMatrix_mul_left hA hB,
    pencilEigenvectorMatrix_mul_conjTranspose hA hB,
    isPencilEigenpair_pencilEigenvectorMatrix_col hA hB⟩

/-- Square `m × m` sorted generalized eigenvector matrix when `n = Fin m`. -/
def pencilEigenvectorMatrixFin {m : ℕ} {A B : Matrix (Fin m) (Fin m) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) : Matrix (Fin m) (Fin m) 𝕜 :=
  (pencilEigenvectorMatrix hA hB).submatrix id (finCongr (Fintype.card_fin m)).symm
theorem pencilEigenvectorMatrixFin_def {m : ℕ} {A B : Matrix (Fin m) (Fin m) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) :
    pencilEigenvectorMatrixFin hA hB =
      (pencilEigenvectorMatrix hA hB).submatrix id (finCongr (Fintype.card_fin m)).symm := by rfl
@[simp, grind =] theorem conjTranspose_pencilEigenvectorMatrixFin_mul_right {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    (pencilEigenvectorMatrixFin hA hB)ᴴ * B * pencilEigenvectorMatrixFin hA hB = 1 := by
  let e := (finCongr (Fintype.card_fin m)).symm; let U := pencilEigenvectorMatrix hA hB
  have h1 : (pencilEigenvectorMatrixFin hA hB)ᴴ * B = (Uᴴ * B).submatrix e (Equiv.refl _) :=
    Matrix.submatrix_mul_equiv Uᴴ (B.submatrix (Equiv.refl _) (Equiv.refl _))
      e (Equiv.refl _) (Equiv.refl _)
  have h2 : (Uᴴ * B).submatrix e (Equiv.refl _) * U.submatrix (Equiv.refl _) e =
      (Uᴴ * B * U).submatrix e e :=
    Matrix.submatrix_mul_equiv (Uᴴ * B) U e (Equiv.refl _) e
  rw [h1, show pencilEigenvectorMatrixFin hA hB = U.submatrix (Equiv.refl _) e from rfl, h2,
    conjTranspose_pencilEigenvectorMatrix_mul_right hA hB]
  exact Matrix.submatrix_one_equiv e

@[simp, grind =] theorem conjTranspose_pencilEigenvectorMatrixFin_mul_left {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    (pencilEigenvectorMatrixFin hA hB)ᴴ * A * pencilEigenvectorMatrixFin hA hB =
      Matrix.diagonal (fun j : Fin m ↦
        (pencilEigenvalues hA hB (Fin.cast (Fintype.card_fin m).symm j) : 𝕜)) := by
  let e := (finCongr (Fintype.card_fin m)).symm; let U := pencilEigenvectorMatrix hA hB
  have h1 : (pencilEigenvectorMatrixFin hA hB)ᴴ * A = (Uᴴ * A).submatrix e (Equiv.refl _) :=
    Matrix.submatrix_mul_equiv Uᴴ (A.submatrix (Equiv.refl _) (Equiv.refl _))
      e (Equiv.refl _) (Equiv.refl _)
  have h2 : (Uᴴ * A).submatrix e (Equiv.refl _) * U.submatrix (Equiv.refl _) e =
      (Uᴴ * A * U).submatrix e e :=
    Matrix.submatrix_mul_equiv (Uᴴ * A) U e (Equiv.refl _) e
  rw [h1, show pencilEigenvectorMatrixFin hA hB = U.submatrix (Equiv.refl _) e from rfl, h2,
    conjTranspose_pencilEigenvectorMatrix_mul_left hA hB]
  ext i j; simp [e, Matrix.diagonal_apply]

/-- The square generalized eigenvector matrix `pencilEigenvectorMatrixFin hA hB` is invertible. -/
theorem isUnit_pencilEigenvectorMatrixFin {m : ℕ} {A B : Matrix (Fin m) (Fin m) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) : IsUnit (pencilEigenvectorMatrixFin hA hB) := by
  let U := pencilEigenvectorMatrixFin hA hB
  have hdet := congrArg Matrix.det (conjTranspose_pencilEigenvectorMatrixFin_mul_right hA hB)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at hdet
  exact (Matrix.isUnit_iff_isUnit_det U).mpr
    (IsUnit.of_mul_eq_one (Uᴴ.det * B.det) (by linear_combination hdet))

/-- Every column of `pencilEigenvectorMatrixFin hA hB` is a generalized eigenpair of `(A, B)`. -/
theorem isPencilEigenpair_pencilEigenvectorMatrixFin_col {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) (j : Fin m) :
    Matrix.IsPencilEigenpair A B
      (pencilEigenvalues hA hB (Fin.cast (Fintype.card_fin m).symm j) : 𝕜)
      (fun i ↦ pencilEigenvectorMatrixFin hA hB i j) :=
  isPencilEigenpair_pencilEigenvectorMatrix_col hA hB (Fin.cast (Fintype.card_fin m).symm j)

/-- Over `ℝ`, `pencilEigenvectorMatrixFin hA hB` forms a `Matrix.IsPencilEigenbasis`. -/
theorem isPencilEigenbasis_pencilEigenvectorMatrixFin {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (hB : B.PosDef) :
    Matrix.IsPencilEigenbasis A B (pencilEigenvectorMatrixFin hA hB)
      (fun j ↦ pencilEigenvalues hA hB (Fin.cast (Fintype.card_fin m).symm j)) := by
  rw [Matrix.isPencilEigenbasis_iff]
  exact ⟨by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      conjTranspose_pencilEigenvectorMatrixFin_mul_right hA hB,
    by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      id_eq] using conjTranspose_pencilEigenvectorMatrixFin_mul_left hA hB⟩

/-- Simultaneous sorted generalized eigen-decomposition on `Fin m` with invertible `U`. -/
theorem exists_pencil_sorted_eigendecomp_fin {m : ℕ} {A B : Matrix (Fin m) (Fin m) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) :
    ∃ U : Matrix (Fin m) (Fin m) 𝕜, IsUnit U ∧ Uᴴ * B * U = 1 ∧
      Uᴴ * A * U = Matrix.diagonal (fun j : Fin m ↦
        (pencilEigenvalues hA hB (Fin.cast (Fintype.card_fin m).symm j) : 𝕜)) ∧
      ∀ j : Fin m, Matrix.IsPencilEigenpair A B
        (pencilEigenvalues hA hB (Fin.cast (Fintype.card_fin m).symm j) : 𝕜) (fun i ↦ U i j) :=
  ⟨pencilEigenvectorMatrixFin hA hB, isUnit_pencilEigenvectorMatrixFin hA hB,
    conjTranspose_pencilEigenvectorMatrixFin_mul_right hA hB,
    conjTranspose_pencilEigenvectorMatrixFin_mul_left hA hB,
    isPencilEigenpair_pencilEigenvectorMatrixFin_col hA hB⟩

/-! #### Inertia Characterization of Generalized Eigenvalues -/

/-- **Sylvester inertia characterization**: for any `μ : ℝ`, the negative inertia of
`A - (μ : 𝕜) • B` equals `#{i | pencilEigenvalues hA hB i < μ}`. -/
theorem negInertia_sub_real_smul_eq_card_lt {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (μ : ℝ) :
    (hA.sub (hB.isHermitian.real_smul μ)).negInertia =
      #{i : Fin (Fintype.card n) | pencilEigenvalues hA hB i < μ} := by
  let hAB := hA.sub (hB.isHermitian.real_smul μ); let R := (CFC.sqrt B)⁻¹
  have hR_det : IsUnit R.det := Matrix.isUnit_nonsing_inv_det _ (isUnit_det_cfcSqrt hB)
  have hR_eq : Rᴴ * (A - (μ : 𝕜) • B) * R = pencilSymmetrized (A - (μ : 𝕜) • B) B := by
    simp only [R, (isHermitian_inv_cfcSqrt hB).eq, pencilSymmetrized_def]
  rw [← hAB.negInertia_conjTranspose_mul_mul hR_det,
    Matrix.IsHermitian.negInertia_congr_eq hR_eq
      (Matrix.isHermitian_conjTranspose_mul_mul R hAB) (isHermitian_pencilSymmetrized hAB hB),
    (isHermitian_pencilSymmetrized hAB hB).negInertia_eq_card_eigenvaluesInc]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  change pencilEigenvalues hAB hB i < 0 ↔ pencilEigenvalues hA hB i < μ
  rw [pencilEigenvalues_sub_real_smul, sub_lt_zero]
end PencilSpectrumAndDecomp

/-! ### 2. Formal Density of States (DOS) Measure and Exact Interval Counting -/

section PencilDOS

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- Empirical density of states (DOS) measure `n⁻¹ • ∑ j, δ_{λ_j}` of `(A, B)` on `ℝ`. -/
def pencilDOS {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    MeasureTheory.Measure ℝ :=
  (Fintype.card n : ENNReal)⁻¹ •
    ∑ j : Fin (Fintype.card n), MeasureTheory.Measure.dirac (pencilEigenvalues hA hB j)
theorem pencilDOS_def {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    pencilDOS hA hB =
      (Fintype.card n : ENNReal)⁻¹ •
        ∑ j : Fin (Fintype.card n), MeasureTheory.Measure.dirac (pencilEigenvalues hA hB j) := by
  rfl

/-- `pencilDOS` agrees with `TauCeti.Probability.empiricalFiniteMeasure` of `pencilEigenvalues`. -/
theorem pencilDOS_eq_empiricalFiniteMeasure {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) :
    pencilDOS hA hB =
      (TauCeti.Probability.empiricalFiniteMeasure (pencilEigenvalues hA hB) :
        MeasureTheory.Measure ℝ) := by
  rw [pencilDOS_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure, Fintype.card_fin,
    Finset.smul_sum]
@[simp, grind =] theorem pencilDOS_of_isEmpty [IsEmpty n] {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) : pencilDOS hA hB = 0 := by
  simp [pencilDOS_def, Fintype.card_eq_zero]

/-- On `[Nonempty n]`, `pencilDOS hA hB` coincides with `Matrix.spectralMeasure` of
`pencilSymmetrized A B`. -/
theorem pencilDOS_eq_spectralMeasure [Nonempty n] {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) :
    pencilDOS hA hB =
      ((pencilSymmetrized A B).spectralMeasure (isHermitian_pencilSymmetrized hA hB) :
        MeasureTheory.Measure ℝ) := by
  let hS := isHermitian_pencilSymmetrized hA hB
  have : Nonempty (Fin (Fintype.card n)) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  have hcomp : pencilEigenvalues hA hB = hS.eigenvalues₀ ∘ Fin.revPerm := funext fun _ ↦ rfl
  rw [pencilDOS_eq_empiricalFiniteMeasure, hcomp,
    TauCeti.Probability.empiricalFiniteMeasure_comp_equiv,
    Matrix.spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    TauCeti.Probability.empiricalFiniteMeasure_toMeasure]

/-- On `[Nonempty n]`, `pencilDOS hA hB` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_pencilDOS [Nonempty n] {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) :
    MeasureTheory.IsProbabilityMeasure (pencilDOS hA hB) := by
  have : Nonempty (Fin (Fintype.card n)) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  rw [pencilDOS_eq_empiricalFiniteMeasure]; infer_instance

/-- Evaluation of `pencilDOS` on any measurable set `s ⊆ ℝ` with decidable membership. -/
theorem pencilDOS_apply {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    {s : Set ℝ} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    pencilDOS hA hB s =
      (Fintype.card n : ENNReal)⁻¹ *
        (#{j : Fin (Fintype.card n) | pencilEigenvalues hA hB j ∈ s} : ENNReal) := by
  have hsum : ∑ j : Fin (Fintype.card n),
      s.indicator (1 : ℝ → ENNReal) (pencilEigenvalues hA hB j) =
      (#{j : Fin (Fintype.card n) | pencilEigenvalues hA hB j ∈ s} : ENNReal) := by
    simp [Set.indicator_apply]
  rw [pencilDOS_eq_empiricalFiniteMeasure, TauCeti.Probability.empiricalFiniteMeasure_apply hs,
    Fintype.card_fin, hsum]

/-- Real-valued evaluation `(pencilDOS hA hB).real s` on a measurable set `s ⊆ ℝ`. -/
theorem pencilDOS_real_apply {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    {s : Set ℝ} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    (pencilDOS hA hB).real s =
      (Fintype.card n : ℝ)⁻¹ *
        (#{j : Fin (Fintype.card n) | pencilEigenvalues hA hB j ∈ s} : ℝ) := by
  rw [Measure.real, pencilDOS_apply hA hB hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Pairing `∫ t, f t ∂(pencilDOS hA hB)` of `f : ℝ → ℝ` against `pencilDOS hA hB`. -/
def pencilDOSPairing {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    (f : ℝ → ℝ) : ℝ := ∫ t, f t ∂(pencilDOS hA hB)
theorem pencilDOSPairing_def {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    (f : ℝ → ℝ) : pencilDOSPairing hA hB f = ∫ t, f t ∂(pencilDOS hA hB) := by rfl
@[simp, grind =] theorem pencilDOSPairing_eq_sum {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (f : ℝ → ℝ) :
    pencilDOSPairing hA hB f =
      (Fintype.card n : ℝ)⁻¹ * ∑ j : Fin (Fintype.card n), f (pencilEigenvalues hA hB j) := by
  rw [pencilDOSPairing_def, pencilDOS_eq_empiricalFiniteMeasure,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    Fintype.card_fin, smul_eq_mul]

/-- Number `η_{[a, b]}` of generalized eigenvalues of `(A, B)` in `Set.Icc a b`. -/
def pencilEigenvalueCount {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    (a b : ℝ) : ℕ := #{j : Fin (Fintype.card n) | pencilEigenvalues hA hB j ∈ Set.Icc a b}
theorem pencilEigenvalueCount_def {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    (a b : ℝ) :
    pencilEigenvalueCount hA hB a b =
      #{j : Fin (Fintype.card n) | pencilEigenvalues hA hB j ∈ Set.Icc a b} := by rfl
@[simp, grind =] theorem pencilEigenvalueCount_eq_zero_of_lt {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) {a b : ℝ} (hab : b < a) :
    pencilEigenvalueCount hA hB a b = 0 := by
  simp [pencilEigenvalueCount_def, Set.Icc_eq_empty_of_lt hab]

/-- **Exact interval eigenvalue counting**:
`(pencilEigenvalueCount hA hB a b : ℝ) = |n| * (pencilDOS hA hB).real (Set.Icc a b)`. -/
theorem pencilEigenvalueCount_eq_card_mul_real {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (a b : ℝ) :
    (pencilEigenvalueCount hA hB a b : ℝ) =
      (Fintype.card n : ℝ) * (pencilDOS hA hB).real (Set.Icc a b) := by
  classical
  have hreal := pencilDOS_real_apply hA hB (s := Set.Icc a b) measurableSet_Icc
  rw [show #{j : Fin (Fintype.card n) | pencilEigenvalues hA hB j ∈ Set.Icc a b} =
      pencilEigenvalueCount hA hB a b from rfl] at hreal
  rw [hreal]
  rcases eq_or_ne (Fintype.card n) 0 with h0 | hne
  · have : IsEmpty (Fin (Fintype.card n)) := by rw [h0]; infer_instance
    simp [h0, pencilEigenvalueCount_def]
  · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hne), one_mul]

/-- **Integral form of interval eigenvalue counting**:
`(pencilEigenvalueCount hA hB a b : ℝ) = ∫ _ in Set.Icc a b, |n| ∂(pencilDOS hA hB)`. -/
theorem pencilEigenvalueCount_eq_setIntegral {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (a b : ℝ) :
    (pencilEigenvalueCount hA hB a b : ℝ) =
      ∫ _ in Set.Icc a b, (Fintype.card n : ℝ) ∂(pencilDOS hA hB) := by
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm,
    ← pencilEigenvalueCount_eq_card_mul_real hA hB a b]
end PencilDOS

/-! ### 3. Standard Eigenvalue Reductions, Congruence Invariance, and Diagonal Scaling -/

section BInnerAndNorm

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

/-- Sesquilinear `B`-inner product `⟨x, y⟩_B = star x ⬝ᵥ (B *ᵥ y)` on `n → 𝕜`. -/
def bInner (B : Matrix n n 𝕜) (x y : n → 𝕜) : 𝕜 := star x ⬝ᵥ (B *ᵥ y)
theorem bInner_def (B : Matrix n n 𝕜) (x y : n → 𝕜) : bInner B x y = star x ⬝ᵥ (B *ᵥ y) := by rfl
@[simp, grind =] theorem bInner_zero_left (B : Matrix n n 𝕜) (y : n → 𝕜) : bInner B 0 y = 0 := by
  simp [bInner_def]
@[simp, grind =] theorem bInner_zero_right (B : Matrix n n 𝕜) (x : n → 𝕜) : bInner B x 0 = 0 := by
  simp [bInner_def]
@[simp, grind =] theorem bInner_one [DecidableEq n] (x y : n → 𝕜) :
    bInner (1 : Matrix n n 𝕜) x y = star x ⬝ᵥ y := by simp [bInner_def]

/-- Conjugate symmetry `star (bInner B x y) = bInner B y x` for Hermitian `B`. -/
theorem bInner_conj_symm {B : Matrix n n 𝕜} (hB : B.IsHermitian) (x y : n → 𝕜) :
    star (bInner B x y) = bInner B y x := by
  rw [bInner_def, bInner_def, Matrix.star_dotProduct, star_star, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, hB.eq]

/-- Associated `B`-norm `√(Re ⟨x, x⟩_B)` on `n → 𝕜`. -/
def bNorm (B : Matrix n n 𝕜) (x : n → 𝕜) : ℝ := Real.sqrt (RCLike.re (bInner B x x))
theorem bNorm_def (B : Matrix n n 𝕜) (x : n → 𝕜) :
    bNorm B x = Real.sqrt (RCLike.re (bInner B x x)) := by rfl
@[simp, grind =] theorem bNorm_zero (B : Matrix n n 𝕜) : bNorm B 0 = 0 := by simp [bNorm_def]

/-- Nonnegativity of `bNorm`. -/
theorem bNorm_nonneg (B : Matrix n n 𝕜) (x : n → 𝕜) : 0 ≤ bNorm B x := Real.sqrt_nonneg _

@[simp, grind =] theorem bNorm_sq {B : Matrix n n 𝕜} (hB : B.PosSemidef) (x : n → 𝕜) :
    bNorm B x ^ 2 = RCLike.re (bInner B x x) := Real.sq_sqrt (hB.re_dotProduct_nonneg x)

@[simp, grind =] theorem bNorm_eq_zero_iff {B : Matrix n n 𝕜} (hB : B.PosDef) {x : n → 𝕜} :
    bNorm B x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ hx ▸ bNorm_zero B⟩
  by_contra hx; exact (Real.sqrt_pos.mpr (hB.re_dotProduct_pos hx)).ne' h0

end BInnerAndNorm

section DiagPartBasic

/-- Diagonal part `\mathrm{diag}(B) = Matrix.diagonal (fun i ↦ B i i)` of a square matrix `B`. -/
def diagPart {R n : Type*} [Zero R] [DecidableEq n] (B : Matrix n n R) : Matrix n n R :=
  Matrix.diagonal fun i ↦ B i i
theorem diagPart_def {R n : Type*} [Zero R] [DecidableEq n] (B : Matrix n n R) :
    diagPart B = Matrix.diagonal fun i ↦ B i i := by rfl
@[simp, grind =] theorem diagPart_apply_same {R n : Type*} [Zero R] [DecidableEq n]
    (B : Matrix n n R) (i : n) : diagPart B i i = B i i := by simp [diagPart_def]
@[simp, grind =] theorem diagPart_diagonal {R n : Type*} [Zero R] [DecidableEq n] (d : n → R) :
    diagPart (Matrix.diagonal d) = Matrix.diagonal d := by
  ext i j; by_cases hij : i = j <;> simp [diagPart_def, hij]
private lemma isHermitian_diag_eq_ofReal_re {𝕜 n : Type*} [RCLike 𝕜] {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) (i : n) : B i i = (RCLike.re (B i i) : 𝕜) :=
  (RCLike.conj_eq_iff_re.mp (by simpa [Matrix.conjTranspose_apply] using congr_fun₂ hB.eq i i)).symm
private lemma posDef_diag_re_pos {𝕜 n : Type*} [RCLike 𝕜] [Finite n] {B : Matrix n n 𝕜}
    (hB : B.PosDef) (i : n) : 0 < RCLike.re (B i i) := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  let e : n → 𝕜 := Pi.single i (1 : 𝕜)
  have he : e ≠ 0 := fun h0 ↦ by
    have h1 : e i = 0 := congrFun h0 i
    rw [show e i = 1 from Pi.single_eq_same (M := fun _ : n ↦ 𝕜) i (1 : 𝕜)] at h1
    exact one_ne_zero h1
  have hpos := hB.re_dotProduct_pos he
  have hstar : star e = e := by
    ext j; by_cases hji : j = i <;> simp [e, hji]
  have hval : star e ⬝ᵥ (B *ᵥ e) = B i i := by
    rw [hstar]; simp [e, Matrix.mulVec_single]
  rwa [hval] at hpos

/-- For positive-definite `B`, `diagPart B` is positive definite. -/
theorem posDef_diagPart {𝕜 n : Type*} [RCLike 𝕜] [Finite n] [DecidableEq n] {B : Matrix n n 𝕜}
    (hB : B.PosDef) : (diagPart B).PosDef := by
  let _ : Fintype n := Fintype.ofFinite n
  have hdiag : diagPart B = Matrix.diagonal fun i ↦ (RCLike.re (B i i) : 𝕜) := by
    rw [diagPart_def]; congr 1; ext i; exact isHermitian_diag_eq_ofReal_re hB.isHermitian i
  rw [hdiag, Matrix.posDef_diagonal_iff]
  exact fun i ↦ RCLike.ofReal_pos.mpr (posDef_diag_re_pos hB i)

end DiagPartBasic

section SymmetrizationsAndScaling

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- **First standard reduction (`B⁻¹ * A`)**: for `B.PosDef`,
`IsPencilEigenpair A B d x ↔ x ≠ 0 ∧ (B⁻¹ * A) *ᵥ x = d • x`. -/
theorem isPencilEigenpair_iff_inv_mul_mulVec {A B : Matrix n n 𝕜} (hB : B.PosDef)
    {d : 𝕜} {x : n → 𝕜} :
    Matrix.IsPencilEigenpair A B d x ↔ x ≠ 0 ∧ (B⁻¹ * A) *ᵥ x = d • x := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  rw [Matrix.isPencilEigenpair_iff]
  refine and_congr_right fun _ ↦ ⟨fun hAx ↦ ?_, fun hBAx ↦ ?_⟩
  · rw [← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul B hBdet, Matrix.one_mulVec]
  · calc A *ᵥ x = (B * (B⁻¹ * A)) *ᵥ x := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hBdet, Matrix.one_mul]
      _ = d • (B *ᵥ x) := by rw [← Matrix.mulVec_mulVec, hBAx, Matrix.mulVec_smul]

/-- **Self-adjointness of `B⁻¹ * A` in `bInner B`**: when `A.IsHermitian` and `B.PosDef`,
`bInner B ((B⁻¹ * A) *ᵥ x) y = bInner B x ((B⁻¹ * A) *ᵥ y)`. -/
theorem bInner_inv_mul_left {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    (x y : n → 𝕜) :
    bInner B ((B⁻¹ * A) *ᵥ x) y = bInner B x ((B⁻¹ * A) *ᵥ y) := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hlhs : bInner B ((B⁻¹ * A) *ᵥ x) y = star x ⬝ᵥ (A *ᵥ y) := by
    rw [bInner_def, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.conjTranspose_mul, hA.eq, hB.isHermitian.inv.eq, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul B hBdet, Matrix.mul_one, ← Matrix.dotProduct_mulVec]
  have hrhs : bInner B x ((B⁻¹ * A) *ᵥ y) = star x ⬝ᵥ (A *ᵥ y) := by
    rw [bInner_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hBdet,
      Matrix.one_mul]
  exact hlhs.trans hrhs.symm

private lemma inv_mul_eq_conj_pencilSymmetrized {A B : Matrix n n 𝕜} (hB : B.PosDef) :
    B⁻¹ * A = (CFC.sqrt B)⁻¹ * pencilSymmetrized A B * CFC.sqrt B := by
  have hdet := isUnit_det_cfcSqrt hB
  rw [pencilSymmetrized_def, ← inv_cfcSqrt_mul_self hB]
  simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- `B⁻¹ * A` and `pencilSymmetrized A B` have the same characteristic polynomial. -/
theorem charpoly_inv_mul_eq_pencilSymmetrized (A : Matrix n n 𝕜) {B : Matrix n n 𝕜}
    (hB : B.PosDef) : (B⁻¹ * A).charpoly = (pencilSymmetrized A B).charpoly := by
  have hdet := isUnit_det_cfcSqrt hB
  rw [inv_mul_eq_conj_pencilSymmetrized hB, Matrix.charpoly_mul_comm]
  simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- **Polynomial trace formula for `B⁻¹ * A`**: for any `p : ℝ[X]`,
`(aeval (B⁻¹ * A) p).trace = ∑ j, RCLike.ofReal (p.eval (pencilEigenvalues hA hB j))`. -/
theorem trace_aeval_inv_mul_eq_sum_pencilEigenvalues {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (p : ℝ[X]) :
    (Polynomial.aeval (B⁻¹ * A) p).trace =
      ∑ j : Fin (Fintype.card n), RCLike.ofReal (p.eval (pencilEigenvalues hA hB j)) := by
  let S := CFC.sqrt B; have hS_det : IsUnit S.det := isUnit_det_cfcSqrt hB
  let φ : Matrix n n 𝕜 →ₐ[ℝ] Matrix n n 𝕜 :=
    { toFun := fun X ↦ S⁻¹ * X * S
      map_one' := by rw [Matrix.mul_one, Matrix.nonsing_inv_mul S hS_det]
      map_mul' := fun X Y ↦ by
        calc S⁻¹ * (X * Y) * S = S⁻¹ * X * (S * S⁻¹) * Y * S := by
              rw [Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (S⁻¹ * X * S) * (S⁻¹ * Y * S) := by simp only [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by
        simp [Algebra.algebraMap_eq_smul_one, Matrix.nonsing_inv_mul S hS_det] }
  have haeval : Polynomial.aeval (B⁻¹ * A) p =
      S⁻¹ * Polynomial.aeval (pencilSymmetrized A B) p * S := by
    rw [inv_mul_eq_conj_pencilSymmetrized hB]
    exact Polynomial.aeval_algHom_apply φ (pencilSymmetrized A B) p
  let hH := isHermitian_pencilSymmetrized hA hB
  have htr : (Polynomial.aeval (B⁻¹ * A) p).trace =
      (Polynomial.aeval (pencilSymmetrized A B) p).trace := by
    rw [haeval, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv S hS_det, Matrix.one_mul]
  have hunit : (hH.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *
      (hH.eigenvectorUnitary : Matrix n n 𝕜) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let σ := Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
  rw [htr, hH.aeval_eq_conj_diagonal p, Matrix.trace_mul_cycle, hunit, Matrix.one_mul,
    Matrix.trace_diagonal]
  exact (σ.sum_comp (fun i ↦ RCLike.ofReal (K := 𝕜) (p.eval (hH.eigenvalues i)))).symm.trans
    (Finset.sum_congr rfl fun j _ ↦ by
      simp only [σ, Equiv.trans_apply, Fin.revPerm_apply,
        eigenvalues_rev_equiv hH j, pencilEigenvalues_def])

/-- Factor-symmetrized matrix `L⁻¹ * A * (Lᴴ)⁻¹` associated with `B = L * Lᴴ`. -/
def choleskySymmetrized (A L : Matrix n n 𝕜) : Matrix n n 𝕜 := L⁻¹ * A * (Lᴴ)⁻¹
theorem choleskySymmetrized_def (A L : Matrix n n 𝕜) :
    choleskySymmetrized A L = L⁻¹ * A * (Lᴴ)⁻¹ := by rfl

/-- `choleskySymmetrized A L` is Hermitian whenever `A` is Hermitian. -/
theorem isHermitian_choleskySymmetrized {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (L : Matrix n n 𝕜) : (choleskySymmetrized A L).IsHermitian := by
  have hLH : ((Lᴴ)⁻¹)ᴴ = L⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose]
  rw [choleskySymmetrized_def]; nth_rw 1 [← hLH]
  exact Matrix.isHermitian_conjTranspose_mul_mul (Lᴴ)⁻¹ hA

private lemma isUnit_of_eq_mul_conjTranspose_self {B L : Matrix n n 𝕜} (hB : B.PosDef)
    (hBL : B = L * Lᴴ) : IsUnit L := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  rw [hBL, Matrix.det_mul] at hBdet
  exact (Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_of_mul_isUnit_left hBdet)

/-- **Invertible lower-triangular Cholesky factorization of `B.PosDef`**: on `[LinearOrder n]`,
`B = L * Lᴴ` for a lower-triangular unit `L` with strictly positive diagonal entries. -/
theorem exists_isLowerTriangular_isUnit_mul_conjTranspose_self [LinearOrder n]
    {B : Matrix n n 𝕜} (hB : B.PosDef) :
    ∃ L : Matrix n n 𝕜, L.IsLowerTriangular ∧ IsUnit L ∧ (∀ i, 0 < L i i) ∧ B = L * Lᴴ := by
  obtain ⟨L, hL_tri, hL_nonneg, hBL⟩ :=
    hB.posSemidef.exists_isLowerTriangular_mul_conjTranspose_self
  have hL_unit : IsUnit L := isUnit_of_eq_mul_conjTranspose_self hB hBL
  have hL_det : L.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det L).mp hL_unit).ne_zero
  rw [Matrix.det_of_isLowerTriangular L hL_tri] at hL_det
  refine ⟨L, hL_tri, hL_unit, fun i ↦ lt_of_le_of_ne (hL_nonneg i) fun h0 ↦ ?_, hBL⟩
  exact hL_det (Finset.prod_eq_zero (Finset.mem_univ i) h0.symm)

/-- **Second standard reduction (`L⁻¹ * A * L⁻ᴴ`)**: for any factor `L` with `B = L * Lᴴ`
(`B.PosDef`), `(d, x)` is a generalized eigenpair of `(A, B)` iff `(d, Lᴴ *ᵥ x)` is a standard
eigenpair of `(choleskySymmetrized A L, 1)`. -/
theorem isPencilEigenpair_iff_choleskySymmetrized {A B L : Matrix n n 𝕜}
    (hB : B.PosDef) (hBL : B = L * Lᴴ) {d : 𝕜} {x : n → 𝕜} :
    Matrix.IsPencilEigenpair A B d x ↔
      Matrix.IsPencilEigenpair (choleskySymmetrized A L) 1 d (Lᴴ *ᵥ x) := by
  have hL_det : IsUnit L.det :=
    (Matrix.isUnit_iff_isUnit_det L).mp (isUnit_of_eq_mul_conjTranspose_self hB hBL)
  have hLH_det : IsUnit Lᴴ.det := by rw [Matrix.det_conjTranspose]; exact hL_det.star
  have hLH_inj : Function.Injective Lᴴ.mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det Lᴴ).mpr hLH_det)
  rw [Matrix.isPencilEigenpair_iff, Matrix.isPencilEigenpair_iff, Matrix.one_mulVec]
  refine and_congr ⟨fun hx h0 ↦ hx (hLH_inj (h0.trans (Matrix.mulVec_zero Lᴴ).symm)),
    fun hy hx ↦ hy (by rw [hx, Matrix.mulVec_zero])⟩ ?_
  rw [choleskySymmetrized_def, Matrix.mulVec_mulVec, Matrix.mul_assoc (L⁻¹ * A) (Lᴴ)⁻¹ Lᴴ,
    Matrix.nonsing_inv_mul Lᴴ hLH_det, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  refine ⟨fun hAx ↦ ?_, fun hLAx ↦ ?_⟩
  · calc L⁻¹ *ᵥ (A *ᵥ x) = L⁻¹ *ᵥ (d • (B *ᵥ x)) := by rw [hAx]
      _ = d • (L⁻¹ *ᵥ ((L * Lᴴ) *ᵥ x)) := by rw [Matrix.mulVec_smul, hBL]
      _ = d • ((L⁻¹ * L) *ᵥ (Lᴴ *ᵥ x)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = d • (Lᴴ *ᵥ x) := by rw [Matrix.nonsing_inv_mul L hL_det, Matrix.one_mulVec]
  · calc A *ᵥ x = (L * L⁻¹) *ᵥ (A *ᵥ x) := by
          rw [Matrix.mul_nonsing_inv L hL_det, Matrix.one_mulVec]
      _ = d • (B *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, hLAx, Matrix.mulVec_smul, hBL, Matrix.mulVec_mulVec]

/-- For any `L` with `B = L * Lᴴ` (`B.PosDef`), `eigenvaluesInc` of `choleskySymmetrized A L`
equals `pencilEigenvalues hA hB`. -/
theorem eigenvaluesInc_choleskySymmetrized {A B L : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (hBL : B = L * Lᴴ) :
    (isHermitian_choleskySymmetrized hA L).eigenvaluesInc = pencilEigenvalues hA hB := by
  have hL_det : IsUnit L.det :=
    (Matrix.isUnit_iff_isUnit_det L).mp (isUnit_of_eq_mul_conjTranspose_self hB hBL)
  have hLH_det : IsUnit Lᴴ.det := by rw [Matrix.det_conjTranspose]; exact hL_det.star
  have hSB_det : IsUnit (CFC.sqrt B).det := isUnit_det_cfcSqrt hB
  let W : Matrix n n 𝕜 := CFC.sqrt B * (Lᴴ)⁻¹
  have hWH : Wᴴ = L⁻¹ * CFC.sqrt B := by
    have hS : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
    rw [show W = CFC.sqrt B * (Lᴴ)⁻¹ from rfl, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose, hS]
  have hWHW : Wᴴ * W = 1 := by
    calc Wᴴ * W = L⁻¹ * (CFC.sqrt B * CFC.sqrt B) * (Lᴴ)⁻¹ := by
          rw [hWH]; simp only [W, Matrix.mul_assoc]
      _ = (L⁻¹ * L) * (Lᴴ * (Lᴴ)⁻¹) := by
          rw [CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg, hBL]; simp [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul L hL_det, Matrix.mul_nonsing_inv Lᴴ hLH_det, Matrix.mul_one]
  have hconj : Wᴴ * pencilSymmetrized A B * W = choleskySymmetrized A L := by
    calc Wᴴ * pencilSymmetrized A B * W
        = L⁻¹ * (CFC.sqrt B * (CFC.sqrt B)⁻¹) * A * ((CFC.sqrt B)⁻¹ * CFC.sqrt B) * (Lᴴ)⁻¹ := by
          rw [hWH, pencilSymmetrized_def]; simp only [W, Matrix.mul_assoc]
      _ = choleskySymmetrized A L := by
          rw [Matrix.mul_nonsing_inv _ hSB_det, Matrix.nonsing_inv_mul _ hSB_det,
            Matrix.mul_one, Matrix.mul_one, choleskySymmetrized_def]
  ext i
  rw [pencilEigenvalues_def,
    ← (isHermitian_pencilSymmetrized hA hB).eigenvaluesInc_conjTranspose_mul_mul_of_unitary hWHW i,
    Matrix.IsHermitian.eigenvaluesInc_congr hconj
      (Matrix.isHermitian_conjTranspose_mul_mul W (isHermitian_pencilSymmetrized hA hB))
      (isHermitian_choleskySymmetrized hA L)]

/-- **Third standard reduction (`B^{-1/2} * A * B^{-1/2}`)**: for `B.PosDef`, `(d, x)` is a
generalized eigenpair of `(A, B)` iff `(d, CFC.sqrt B *ᵥ x)` is an eigenpair of
`(pencilSymmetrized A B, 1)`. -/
theorem isPencilEigenpair_iff_pencilSymmetrized {A B : Matrix n n 𝕜} (hB : B.PosDef)
    {d : 𝕜} {x : n → 𝕜} :
    Matrix.IsPencilEigenpair A B d x ↔
      Matrix.IsPencilEigenpair (pencilSymmetrized A B) 1 d (CFC.sqrt B *ᵥ x) := by
  have hS : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hB_sq : B = CFC.sqrt B * (CFC.sqrt B)ᴴ := by
    rw [hS, CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  have hchol : choleskySymmetrized A (CFC.sqrt B) = pencilSymmetrized A B := by
    rw [choleskySymmetrized_def, hS, pencilSymmetrized_def]
  simpa only [hchol, hS] using
    isPencilEigenpair_iff_choleskySymmetrized (A := A) (d := d) (x := x) hB hB_sq

/-! #### General Invertible Congruence Invariance and Diagonal Scaling -/

private lemma card_filter_lt_lt_card_filter_le {m : ℕ} (k : Fin m) :
    #{i : Fin m | i < k} < #{i : Fin m | i ≤ k} :=
  Finset.card_lt_card ⟨fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.le,
    fun hsub ↦ by have hk := hsub (by simp : k ∈ Finset.univ.filter (· ≤ k)); simp at hk⟩
private lemma eq_of_monotone_of_card_lt_eq {m : ℕ} {f g : Fin m → ℝ}
    (hf : Monotone f) (hg : Monotone g)
    (hcard : ∀ μ : ℝ, #{i : Fin m | f i < μ} = #{i : Fin m | g i < μ}) : f = g := by
  have hle : ∀ {u v : Fin m → ℝ}, Monotone u → Monotone v →
      (∀ μ : ℝ, #{i : Fin m | u i < μ} = #{i : Fin m | v i < μ}) → ∀ k : Fin m, v k ≤ u k := by
    intro u v hu hv hc k; by_contra hlt; push Not at hlt
    have h1 : #{i : Fin m | v i < v k} ≤ #{i : Fin m | i < k} :=
      Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hik; push Not at hik; exact (hv hik).not_gt hi
    have h3 : #{i : Fin m | i ≤ k} ≤ #{i : Fin m | u i < v k} :=
      Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (hu hi).trans_lt hlt
    exact ((h1.trans_lt (card_filter_lt_lt_card_filter_le k)).trans_le h3).ne' (hc (v k))
  ext k; exact le_antisymm (hle hg hf (fun μ ↦ (hcard μ).symm) k) (hle hf hg hcard k)

/-- **Invertible `*`-congruence invariance**: for any `IsUnit C`,
`pencilEigenvalues` of `(Cᴴ * A * C, Cᴴ * B * C)` equals `pencilEigenvalues hA hB`. -/
theorem pencilEigenvalues_conjTranspose_mul_mul {A B C : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (hC : IsUnit C) :
    pencilEigenvalues (Matrix.isHermitian_conjTranspose_mul_mul C hA)
      (hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hC)) =
      pencilEigenvalues hA hB := by
  have hC_det : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  refine eq_of_monotone_of_card_lt_eq
    (pencilEigenvalues_mono (Matrix.isHermitian_conjTranspose_mul_mul C hA)
      (hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hC)))
    (pencilEigenvalues_mono hA hB) fun μ ↦ ?_
  rw [← negInertia_sub_real_smul_eq_card_lt, ← negInertia_sub_real_smul_eq_card_lt]
  have hsub : Cᴴ * A * C - (μ : 𝕜) • (Cᴴ * B * C) = Cᴴ * (A - (μ : 𝕜) • B) * C := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  let hAB := hA.sub (hB.isHermitian.real_smul μ)
  rw [Matrix.IsHermitian.negInertia_congr_eq hsub _
      (Matrix.isHermitian_conjTranspose_mul_mul C hAB),
    hAB.negInertia_conjTranspose_mul_mul hC_det]

/-- Generalized eigenpair equivalence under invertible `*`-congruence `(Cᴴ * A * C, Cᴴ * B * C)`. -/
theorem isPencilEigenpair_iff_conjTranspose_mul_mul {A B C : Matrix n n 𝕜}
    (hC : IsUnit C) {d : 𝕜} {x : n → 𝕜} :
    Matrix.IsPencilEigenpair A B d x ↔
      Matrix.IsPencilEigenpair (Cᴴ * A * C) (Cᴴ * B * C) d (C⁻¹ *ᵥ x) := by
  have hC_det : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hCH_det : IsUnit Cᴴ.det := by rw [Matrix.det_conjTranspose]; exact hC_det.star
  have hCH_inj : Function.Injective Cᴴ.mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det Cᴴ).mpr hCH_det)
  have hCinv_inj : Function.Injective C⁻¹.mulVec :=
    Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hC)
  rw [Matrix.isPencilEigenpair_iff, Matrix.isPencilEigenpair_iff]
  refine and_congr ⟨fun hx h0 ↦ hx (hCinv_inj (h0.trans (Matrix.mulVec_zero C⁻¹).symm)),
    fun hy hx ↦ hy (by rw [hx, Matrix.mulVec_zero])⟩ ?_
  have hL : (Cᴴ * A * C) *ᵥ (C⁻¹ *ᵥ x) = Cᴴ *ᵥ (A *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Cᴴ * A) C C⁻¹, Matrix.mul_nonsing_inv C hC_det,
      Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hR : (Cᴴ * B * C) *ᵥ (C⁻¹ *ᵥ x) = Cᴴ *ᵥ (B *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Cᴴ * B) C C⁻¹, Matrix.mul_nonsing_inv C hC_det,
      Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [hL, hR]
  refine ⟨fun h ↦ by rw [h, Matrix.mulVec_smul], fun h ↦ hCH_inj (by rwa [Matrix.mulVec_smul])⟩

/-- Explicit diagonal formula for `CFC.sqrt (diagPart B)` when `B.PosDef`. -/
theorem cfcSqrt_diagPart {B : Matrix n n 𝕜} (hB : B.PosDef) :
    CFC.sqrt (diagPart B) = Matrix.diagonal fun i ↦ (Real.sqrt (RCLike.re (B i i)) : 𝕜) := by
  have hdiag : diagPart B = Matrix.diagonal fun i ↦ (RCLike.re (B i i) : 𝕜) := by
    rw [diagPart_def]; congr 1; ext i; exact isHermitian_diag_eq_ofReal_re hB.isHermitian i
  rw [hdiag, cfcSqrt_diagonal_of_nonneg fun i ↦ (posDef_diag_re_pos hB i).le]

/-- Explicit diagonal formula for `(CFC.sqrt (diagPart B))⁻¹` when `B.PosDef`. -/
theorem inv_cfcSqrt_diagPart {B : Matrix n n 𝕜} (hB : B.PosDef) :
    (CFC.sqrt (diagPart B))⁻¹ =
      Matrix.diagonal fun i ↦ ((Real.sqrt (RCLike.re (B i i)))⁻¹ : 𝕜) := by
  have hne : ∀ i, (Real.sqrt (RCLike.re (B i i)) : 𝕜) ≠ 0 := fun i ↦
    RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (posDef_diag_re_pos hB i)).ne'
  rw [cfcSqrt_diagPart hB, inv_diagonal hne]

/-- Diagonally scaled matrix `D^{-1/2} M D^{-1/2}` with `D = diagPart B`. -/
def diagScaledMatrix (B M : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (CFC.sqrt (diagPart B))⁻¹ * M * (CFC.sqrt (diagPart B))⁻¹
theorem diagScaledMatrix_def (B M : Matrix n n 𝕜) :
    diagScaledMatrix B M = (CFC.sqrt (diagPart B))⁻¹ * M * (CFC.sqrt (diagPart B))⁻¹ := by rfl
@[simp, grind =] theorem diagScaledMatrix_self_apply_same {B : Matrix n n 𝕜}
    (hB : B.PosDef) (i : n) : diagScaledMatrix B B i i = 1 := by
  have hpos := posDef_diag_re_pos hB i
  rw [diagScaledMatrix_def, inv_cfcSqrt_diagPart hB, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [isHermitian_diag_eq_ofReal_re hB.isHermitian i]
  have hreal : (Real.sqrt (RCLike.re (B i i)))⁻¹ *
      (RCLike.re (B i i) * (Real.sqrt (RCLike.re (B i i)))⁻¹) = 1 := by
    rw [show (Real.sqrt (RCLike.re (B i i)))⁻¹ *
          (RCLike.re (B i i) * (Real.sqrt (RCLike.re (B i i)))⁻¹) =
        RCLike.re (B i i) * (Real.sqrt (RCLike.re (B i i)) * Real.sqrt (RCLike.re (B i i)))⁻¹ by
      rw [mul_inv]; ring, Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']
  have hcast := congrArg (RCLike.ofReal (K := 𝕜)) hreal
  simp only [RCLike.ofReal_mul, RCLike.ofReal_inv, RCLike.ofReal_one] at hcast
  rw [mul_assoc, RCLike.ofReal_re]; exact hcast

/-- Diagonal scaling preserves Hermiticity (`(diagScaledMatrix B A).IsHermitian`). -/
theorem isHermitian_diagScaledMatrix {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) : (diagScaledMatrix B A).IsHermitian := by
  have hS : ((CFC.sqrt (diagPart B))⁻¹)ᴴ = (CFC.sqrt (diagPart B))⁻¹ :=
    (isHermitian_inv_cfcSqrt (posDef_diagPart hB)).eq
  rw [diagScaledMatrix_def]; nth_rw 1 [← hS]
  exact Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt (diagPart B))⁻¹ hA

/-- Diagonal scaling preserves positive definiteness (`(diagScaledMatrix B B).PosDef`). -/
theorem posDef_diagScaledMatrix {B : Matrix n n 𝕜} (hB : B.PosDef) :
    (diagScaledMatrix B B).PosDef := by
  have hD : (diagPart B).PosDef := posDef_diagPart hB
  have hS_unit : IsUnit (CFC.sqrt (diagPart B))⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_cfcSqrt hD)
  have hS : ((CFC.sqrt (diagPart B))⁻¹)ᴴ = (CFC.sqrt (diagPart B))⁻¹ :=
    (isHermitian_inv_cfcSqrt hD).eq
  rw [diagScaledMatrix_def]; nth_rw 1 [← hS]
  exact hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hS_unit)

/-- **Diagonal scaling preserves all ordered generalized eigenvalues**. -/
@[simp, grind =] theorem pencilEigenvalues_diagScaledMatrix {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) :
    pencilEigenvalues (isHermitian_diagScaledMatrix hA hB) (posDef_diagScaledMatrix hB) =
      pencilEigenvalues hA hB := by
  let C := (CFC.sqrt (diagPart B))⁻¹; have hD : (diagPart B).PosDef := posDef_diagPart hB
  have hC_unit : IsUnit C := Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_cfcSqrt hD)
  have hC_herm : Cᴴ = C := (isHermitian_inv_cfcSqrt hD).eq
  rw [pencilEigenvalues_congr (by rw [diagScaledMatrix_def, hC_herm])
      (by rw [diagScaledMatrix_def, hC_herm]) (isHermitian_diagScaledMatrix hA hB)
      (Matrix.isHermitian_conjTranspose_mul_mul C hA) (posDef_diagScaledMatrix hB)
      (hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hC_unit)),
    pencilEigenvalues_conjTranspose_mul_mul hA hB hC_unit]

/-- **Diagonal scaling eigenpair equivalence**: `(d, x)` is a generalized eigenpair of `(A, B)` iff
`(d, CFC.sqrt (diagPart B) *ᵥ x)` is a generalized eigenpair of
`(diagScaledMatrix B A, diagScaledMatrix B B)`. -/
theorem isPencilEigenpair_iff_diagScaledMatrix {A B : Matrix n n 𝕜} (hB : B.PosDef)
    {d : 𝕜} {x : n → 𝕜} :
    Matrix.IsPencilEigenpair A B d x ↔
      Matrix.IsPencilEigenpair (diagScaledMatrix B A) (diagScaledMatrix B B) d
        (CFC.sqrt (diagPart B) *ᵥ x) := by
  let S := CFC.sqrt (diagPart B); have hD : (diagPart B).PosDef := posDef_diagPart hB
  have hC_unit : IsUnit S⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_cfcSqrt hD)
  have hC_herm : S⁻¹ᴴ = S⁻¹ := (isHermitian_inv_cfcSqrt hD).eq
  have hinv_inv : (S⁻¹)⁻¹ = S := Matrix.nonsing_inv_nonsing_inv S (isUnit_det_cfcSqrt hD)
  simpa only [diagScaledMatrix_def, S, hC_herm, hinv_inv] using
    isPencilEigenpair_iff_conjTranspose_mul_mul hC_unit (A := A) (B := B) (d := d) (x := x)

end SymmetrizationsAndScaling

/-! ### 4. Extremal Eigenvalues, Condition Number, and Nakatsukasa's Weyl Perturbation Bound -/

section PerturbationTheory

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- Smallest eigenvalue `λ_{\min}(B)` of `B.PosDef` on `[Nonempty n]`. -/
def posDefMinEig [Nonempty n] {B : Matrix n n 𝕜} (hB : B.PosDef) : ℝ :=
  hB.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩

/-- Largest eigenvalue `λ_{\max}(B)` of `B.PosDef` on `[Nonempty n]`. -/
def posDefMaxEig [Nonempty n] {B : Matrix n n 𝕜} (hB : B.PosDef) : ℝ :=
  hB.isHermitian.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
theorem posDefMinEig_def [Nonempty n] {B : Matrix n n 𝕜} (hB : B.PosDef) :
    posDefMinEig hB = hB.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by rfl
theorem posDefMaxEig_def [Nonempty n] {B : Matrix n n 𝕜} (hB : B.PosDef) :
    posDefMaxEig hB =
      hB.isHermitian.eigenvaluesInc
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ := by rfl
private lemma posDef_eigenvaluesInc_pos {B : Matrix n n 𝕜} (hB : B.PosDef)
    (j : Fin (Fintype.card n)) : 0 < hB.isHermitian.eigenvaluesInc j := by
  rw [← eigenvalues_rev_equiv hB.isHermitian j]; exact hB.eigenvalues_pos _

/-- On `[Nonempty n]`, `0 < posDefMinEig hB`. -/
theorem posDefMinEig_pos [Nonempty n] {B : Matrix n n 𝕜} (hB : B.PosDef) :
    0 < posDefMinEig hB := posDef_eigenvaluesInc_pos hB ⟨0, Fintype.card_pos⟩

/-- On `[Nonempty n]`, `posDefMinEig hB ≤ posDefMaxEig hB`. -/
theorem posDefMinEig_le_posDefMaxEig [Nonempty n] {B : Matrix n n 𝕜} (hB : B.PosDef) :
    posDefMinEig hB ≤ posDefMaxEig hB :=
  hB.isHermitian.eigenvaluesInc_mono (Fin.zero_le _)

/-- On `[Nonempty n]`, `posDefMaxEig hB = ‖B‖`. -/
theorem posDefMaxEig_eq_norm [Nonempty n] {B : Matrix n n 𝕜} (hB : B.PosDef) :
    posDefMaxEig hB = ‖B‖ := by
  rw [posDefMaxEig_def, hB.posSemidef.l2_opNorm_eq_eigenvalues₀_zero,
    Matrix.IsHermitian.eigenvaluesInc_def]
  exact congrArg hB.isHermitian.eigenvalues₀ (Fin.ext (by simp; omega))

/-- On `[Nonempty n]`, `‖B⁻¹‖ = (posDefMinEig hB)⁻¹`. -/
theorem norm_inv_eq_inv_posDefMinEig [Nonempty n] {B : Matrix n n 𝕜} (hB : B.PosDef) :
    ‖B⁻¹‖ = (posDefMinEig hB)⁻¹ := by
  let hH := hB.isHermitian; let U := hH.eigenvectorUnitary
  let Dinv : Matrix n n 𝕜 := Matrix.diagonal fun i : n ↦ ((hH.eigenvalues i : 𝕜))⁻¹
  have hspec_inv : B⁻¹ = (U : Matrix n n 𝕜) * Dinv * ((star U : unitary (Matrix n n 𝕜)) :
      Matrix n n 𝕜) := by
    have hdiag : Dinv * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij
        have hne : (hH.eigenvalues i : 𝕜) ≠ 0 :=
          RCLike.ofReal_ne_zero.mpr (hB.eigenvalues_pos i).ne'
        simp [inv_mul_cancel₀ hne]
      · simp [hij]
    have hBeq : B = (U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
        ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) := by
      simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star] using hH.spectral_theorem
    refine Matrix.inv_eq_left_inv ?_
    calc ((U : Matrix n n 𝕜) * Dinv * ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜)) * B
        = ((U : Matrix n n 𝕜) * Dinv * ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜)) *
            ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
              ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜)) := by
          conv_lhs => rhs; rw [hBeq]
      _ = (U : Matrix n n 𝕜) * (Dinv * (((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) *
            (U : Matrix n n 𝕜)) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) *
          ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          have h1 : ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) * (U : Matrix n n 𝕜) = 1 :=
            Unitary.coe_star_mul_self U
          have h2 : (U : Matrix n n 𝕜) * ((star U : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) = 1 :=
            Unitary.coe_mul_star_self U
          rw [h1, Matrix.mul_one, hdiag, Matrix.mul_one, h2]
  have hnorm_eq : ‖B⁻¹‖ = ‖fun i : n ↦ (hH.eigenvalues i)⁻¹‖ := by
    rw [hspec_inv, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
    simp only [Pi.norm_def]; congr 2; ext i; simp
  rw [hnorm_eq]
  let σ := Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
  have hmin_pos : 0 < posDefMinEig hB := posDefMinEig_pos hB
  have hmin_le : ∀ i : n, posDefMinEig hB ≤ hH.eigenvalues i := fun i ↦ by
    have hj : hH.eigenvalues i = hH.eigenvaluesInc (σ.symm i) := by
      conv_lhs => rw [← σ.apply_symm_apply i]
      exact eigenvalues_rev_equiv hH (σ.symm i)
    rw [hj, posDefMinEig_def]; exact hH.eigenvaluesInc_mono (Fin.zero_le _)
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hmin_pos.le)).mpr fun i ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hB.eigenvalues_pos i).le)]
      exact inv_anti₀ hmin_pos (hmin_le i)) ?_
  let i₀ : n := σ ⟨0, Fintype.card_pos⟩
  have hi₀ : hH.eigenvalues i₀ = posDefMinEig hB :=
    (eigenvalues_rev_equiv hH ⟨0, Fintype.card_pos⟩).trans (posDefMinEig_def hB).symm
  simpa only [hi₀, Real.norm_of_nonneg (inv_nonneg.mpr hmin_pos.le)] using
    norm_le_pi_norm (fun i : n ↦ (hH.eigenvalues i)⁻¹) i₀

/-- On `[Nonempty n]`, `B.l2CondNumber = posDefMaxEig hB / posDefMinEig hB`. -/
theorem l2CondNumber_eq_div [Nonempty n] {B : Matrix n n 𝕜} (hB : B.PosDef) :
    B.l2CondNumber = posDefMaxEig hB / posDefMinEig hB := by
  rw [Matrix.l2CondNumber_def, ← posDefMaxEig_eq_norm hB, norm_inv_eq_inv_posDefMinEig hB,
    div_eq_mul_inv]
private lemma eigenvaluesInc_zero_mul_norm_sq_le_re_inner [Nonempty n] {H : Matrix n n 𝕜}
    (hH : H.IsHermitian) (x : EuclideanSpace 𝕜 n) :
    hH.eigenvaluesInc ⟨0, Fintype.card_pos⟩ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H.toEuclideanLin x⟫_𝕜 := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hsum : ∑ i : Fin (Fintype.card n), ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    have hsq := b.sum_sq_norm_inner_right x; simp_rw [← b.repr_apply_apply] at hsq; exact hsq
  rw [inner_re_symm, hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x,
    ← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [Matrix.IsHermitian.eigenvaluesInc_def]
  exact hH.eigenvalues₀_antitone (by rw [Fin.le_def, Fin.val_rev]; have := i.2; dsimp; omega)

/-- **Euclidean quadratic-form coercivity of `B`**:
`posDefMinEig hB * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜`. -/
theorem posDefMinEig_mul_norm_sq_le_re_inner [Nonempty n] {B : Matrix n n 𝕜} (hB : B.PosDef)
    (x : EuclideanSpace 𝕜 n) :
    posDefMinEig hB * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜 :=
  eigenvaluesInc_zero_mul_norm_sq_le_re_inner hB.isHermitian x

/-! #### Nakatsukasa's Perturbation Bound for Hermitian Definite Pencils -/

private lemma abs_re_inner_toEuclideanLin_le (M : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    |RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜| ≤ ‖M‖ * ‖x‖ ^ 2 :=
  (RCLike.abs_re_le_norm _).trans <| (norm_inner_le_norm x _).trans <|
    (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le M x) (norm_nonneg x)).trans_eq
      (by ring)
private lemma neg_norm_mul_norm_sq_le_re_inner (M : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    -‖M‖ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜 := by
  linarith [(abs_le.mp (abs_re_inner_toEuclideanLin_le M x)).1]
private lemma inner_withLp_toEuclideanLin_eq_dotProduct (M : Matrix n n 𝕜) (v : n → 𝕜) :
    ⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫_𝕜 = star v ⬝ᵥ (M *ᵥ v) := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
    dotProduct, Pi.star_apply, mul_comm]
private lemma sub_norm_mul_norm_sq_le_re_inner_add [Nonempty n] {B ΔB : Matrix n n 𝕜}
    (hB : B.PosDef) (x : EuclideanSpace 𝕜 n) :
    (posDefMinEig hB - ‖ΔB‖) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (B + ΔB).toEuclideanLin x⟫_𝕜 := by
  have h1 := posDefMinEig_mul_norm_sq_le_re_inner hB x
  have h2 := neg_norm_mul_norm_sq_le_re_inner ΔB x
  rw [map_add, LinearMap.add_apply, inner_add_right, map_add]; linarith

/-- **Positive-definiteness stability**: if `B.PosDef`, `ΔB.IsHermitian`, and
`‖ΔB‖ < posDefMinEig hB`, then `(B + ΔB).PosDef`. -/
theorem posDef_add_of_norm_lt_posDefMinEig [Nonempty n] {B ΔB : Matrix n n 𝕜}
    (hB : B.PosDef) (hΔB : ΔB.IsHermitian) (hnorm : ‖ΔB‖ < posDefMinEig hB) :
    (B + ΔB).PosDef := by
  have hH : (B + ΔB).IsHermitian := hB.isHermitian.add hΔB
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h0 ↦ hv (congrArg (WithLp.ofLp (p := 2)) h0)
  have hre_pos : 0 < RCLike.re (star v ⬝ᵥ ((B + ΔB) *ᵥ v)) := by
    rw [← inner_withLp_toEuclideanLin_eq_dotProduct]
    exact (mul_pos (sub_pos.mpr hnorm) (sq_pos_of_pos (norm_pos_iff.mpr hx_ne))).trans_le
      (sub_norm_mul_norm_sq_le_re_inner_add hB x)
  exact RCLike.pos_iff.mpr ⟨hre_pos, hH.im_star_dotProduct_mulVec_self v⟩

/-- Lower bound `posDefMinEig hB - ‖ΔB‖ ≤ posDefMinEig hB_pert` on `B + ΔB`. -/
theorem sub_norm_le_posDefMinEig_add [Nonempty n] {B ΔB : Matrix n n 𝕜}
    (hB : B.PosDef) (hΔB : ΔB.IsHermitian) (hnorm : ‖ΔB‖ < posDefMinEig hB) :
    posDefMinEig hB - ‖ΔB‖ ≤
      posDefMinEig (posDef_add_of_norm_lt_posDefMinEig hB hΔB hnorm) := by
  let hB_pert := posDef_add_of_norm_lt_posDefMinEig hB hΔB hnorm
  have hadd := hB.isHermitian.add_eigenvaluesInc_zero_le hΔB hB_pert.isHermitian Fintype.card_pos
  let i₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)).rev
  have hi₀ : hΔB.eigenvalues i₀ = hΔB.eigenvaluesInc ⟨0, Fintype.card_pos⟩ :=
    eigenvalues_rev_equiv hΔB ⟨0, Fintype.card_pos⟩
  have habs : |hΔB.eigenvalues i₀| ≤ ‖ΔB‖ := by
    rw [hΔB.l2_opNorm_eq_norm_eigenvalues, ← Real.norm_eq_abs]
    exact norm_le_pi_norm hΔB.eigenvalues i₀
  have hΔB_low : -‖ΔB‖ ≤ hΔB.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := hi₀ ▸ neg_le_of_abs_le habs
  rw [posDefMinEig_def hB, posDefMinEig_def hB_pert]; linarith
private lemma pencilEigenvalues_sub_le_pert [Nonempty n] {A B ΔA ΔB : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (hΔA : ΔA.IsHermitian) (hΔB : ΔB.IsHermitian)
    (hnorm : ‖ΔB‖ < posDefMinEig hB) (i : Fin (Fintype.card n)) :
    let hB_pert := posDef_add_of_norm_lt_posDefMinEig hB hΔB hnorm
    let lam := pencilEigenvalues hA hB i
    let δ := (|lam| * ‖ΔB‖ + ‖ΔA‖) / (posDefMinEig hB - ‖ΔB‖)
    lam - δ ≤ pencilEigenvalues (hA.add hΔA) hB_pert i := by
  intro hB_pert lam δ
  have hd_pos : 0 < posDefMinEig hB - ‖ΔB‖ := sub_pos.mpr hnorm
  have hδ_nonneg : 0 ≤ δ :=
    div_nonneg (add_nonneg (mul_nonneg (abs_nonneg lam) (norm_nonneg ΔB)) (norm_nonneg ΔA))
      hd_pos.le
  have hδ_mul : δ * (posDefMinEig hB - ‖ΔB‖) = |lam| * ‖ΔB‖ + ‖ΔA‖ :=
    div_mul_cancel₀ _ hd_pos.ne'
  let μ : ℝ := lam - δ
  let M₁ : Matrix n n 𝕜 := A - (lam : 𝕜) • B
  let M₂ : Matrix n n 𝕜 := (A + ΔA) - (μ : 𝕜) • (B + ΔB)
  have hM₁ : M₁.IsHermitian := hA.sub (hB.isHermitian.real_smul lam)
  have hM₂ : M₂.IsHermitian := (hA.add hΔA).sub (hB_pert.isHermitian.real_smul μ)
  have hdiff_eq : M₂ - M₁ = ΔA - (lam : 𝕜) • ΔB + (δ : 𝕜) • (B + ΔB) := by
    have hμ : (μ : 𝕜) = (lam : 𝕜) - (δ : 𝕜) := by simp [μ]
    simp only [M₁, M₂, hμ, sub_smul, smul_add]; abel
  have hdiff_psd : (M₂ - M₁).PosSemidef := by
    have hH : (M₂ - M₁).IsHermitian := hM₂.sub hM₁
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨hH, fun v ↦ ?_⟩
    let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
    have hre_nonneg : 0 ≤ RCLike.re (star v ⬝ᵥ ((M₂ - M₁) *ᵥ v)) := by
      rw [← inner_withLp_toEuclideanLin_eq_dotProduct, hdiff_eq]
      have hre_smul (r : ℝ) (N : Matrix n n 𝕜) :
          RCLike.re ⟪x, ((r : 𝕜) • N).toEuclideanLin x⟫_𝕜 =
            r * RCLike.re ⟪x, N.toEuclideanLin x⟫_𝕜 := by
        rw [map_smul, LinearMap.smul_apply, inner_smul_right, RCLike.re_ofReal_mul]
      have hexp : RCLike.re ⟪x, (ΔA - (lam : 𝕜) • ΔB + (δ : 𝕜) • (B + ΔB)).toEuclideanLin x⟫_𝕜 =
          RCLike.re ⟪x, ΔA.toEuclideanLin x⟫_𝕜 - lam * RCLike.re ⟪x, ΔB.toEuclideanLin x⟫_𝕜 +
            δ * RCLike.re ⟪x, (B + ΔB).toEuclideanLin x⟫_𝕜 := by
        simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, inner_add_right,
          inner_sub_right, hre_smul]
      have h1 := neg_norm_mul_norm_sq_le_re_inner ΔA x
      have h2 : |lam * RCLike.re ⟪x, ΔB.toEuclideanLin x⟫_𝕜| ≤ |lam| * (‖ΔB‖ * ‖x‖ ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_re_inner_toEuclideanLin_le ΔB x) (abs_nonneg lam)
      have h2' : -(|lam| * ‖ΔB‖ * ‖x‖ ^ 2) ≤ -lam * RCLike.re ⟪x, ΔB.toEuclideanLin x⟫_𝕜 := by
        linarith [(abs_le.mp h2).2]
      have h3 := mul_le_mul_of_nonneg_left (sub_norm_mul_norm_sq_le_re_inner_add (ΔB := ΔB) hB x)
        hδ_nonneg
      rw [← mul_assoc, hδ_mul] at h3; rw [hexp]; linarith
    exact RCLike.nonneg_iff.mpr ⟨hre_nonneg, hH.im_star_dotProduct_mulVec_self v⟩
  have hinertia := hM₁.negInertia_le_of_sub_posSemidef hM₂ hdiff_psd
  rw [negInertia_sub_real_smul_eq_card_lt (hA.add hΔA) hB_pert μ,
    negInertia_sub_real_smul_eq_card_lt hA hB lam] at hinertia
  by_contra hlt; push Not at hlt
  have h1 : #{j : Fin (Fintype.card n) | j ≤ i} ≤
      #{j : Fin (Fintype.card n) | pencilEigenvalues (hA.add hΔA) hB_pert j < μ} :=
    Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (pencilEigenvalues_mono (hA.add hΔA) hB_pert hj).trans_lt hlt
  have h2 : #{j : Fin (Fintype.card n) | pencilEigenvalues hA hB j < lam} ≤
      #{j : Fin (Fintype.card n) | j < i} :=
    Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hji; push Not at hji; exact (pencilEigenvalues_mono hA hB hji).not_gt hj
  exact ((h1.trans hinertia).trans h2).not_gt (card_filter_lt_lt_card_filter_le i)

/-- **Simplified Weyl-type perturbation bound for Hermitian definite pencils**:
`|λ_i - λ̂_i| ≤ (|λ_i| * ‖ΔB‖ + ‖ΔA‖) / (posDefMinEig hB - ‖ΔB‖)`. -/
theorem abs_pencilEigenvalues_sub_le [Nonempty n] {A B ΔA ΔB : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (hΔA : ΔA.IsHermitian) (hΔB : ΔB.IsHermitian)
    (hnorm : ‖ΔB‖ < posDefMinEig hB) (i : Fin (Fintype.card n)) :
    let hB_pert := posDef_add_of_norm_lt_posDefMinEig hB hΔB hnorm
    |pencilEigenvalues hA hB i - pencilEigenvalues (hA.add hΔA) hB_pert i| ≤
      (|pencilEigenvalues hA hB i| * ‖ΔB‖ + ‖ΔA‖) / (posDefMinEig hB - ‖ΔB‖) := by
  intro hB_pert
  let lam := pencilEigenvalues hA hB i
  let lam_hat := pencilEigenvalues (hA.add hΔA) hB_pert i
  let δ := (|lam| * ‖ΔB‖ + ‖ΔA‖) / (posDefMinEig hB - ‖ΔB‖)
  have hlow : lam - δ ≤ lam_hat := pencilEigenvalues_sub_le_pert hA hB hΔA hΔB hnorm i
  have hup_raw := pencilEigenvalues_sub_le_pert hA.neg hB hΔA.neg hΔB hnorm i.rev
  dsimp only at hup_raw
  have heig_neg : pencilEigenvalues hA.neg hB i.rev = -lam := pencilEigenvalues_neg_rev hA hB i
  have hpert_neg : pencilEigenvalues (hA.neg.add hΔA.neg) hB_pert i.rev = -lam_hat := by
    have hcongr := pencilEigenvalues_congr (neg_add A ΔA).symm rfl
      (hA.neg.add hΔA.neg) (hA.add hΔA).neg hB_pert hB_pert
    rw [congrFun hcongr i.rev, pencilEigenvalues_neg_rev]
  have hδ_neg : (|pencilEigenvalues hA.neg hB i.rev| * ‖ΔB‖ + ‖-ΔA‖) /
      (posDefMinEig hB - ‖ΔB‖) = δ := by rw [heig_neg, abs_neg, norm_neg]
  have hup : -lam - δ ≤ -lam_hat := by
    calc -lam - δ
        = pencilEigenvalues hA.neg hB i.rev -
            (|pencilEigenvalues hA.neg hB i.rev| * ‖ΔB‖ + ‖-ΔA‖) / (posDefMinEig hB - ‖ΔB‖) := by
          rw [hδ_neg, heig_neg]
      _ ≤ pencilEigenvalues (hA.neg.add hΔA.neg) hB_pert i.rev := hup_raw
      _ = -lam_hat := hpert_neg
  exact abs_sub_le_iff.mpr ⟨by linarith [hup], by linarith [hlow]⟩

/-- **Nakatsukasa's Weyl-type perturbation theorem for Hermitian definite pencils**: if `(A, B)` is
a Hermitian definite pencil on `[Nonempty n]`, `ΔA` and `ΔB` are Hermitian, and
`‖ΔB‖ < posDefMinEig hB`, then `(A + ΔA, B + ΔB)` is a Hermitian definite pencil whose ordered
generalized eigenvalues `λ̂_i` satisfy
`|λ_i - λ̂_i| ≤ ‖ΔA‖ / λ_{\min}(B) + (|λ_i| λ_{\min}(B) + ‖ΔA‖) / (λ_{\min}(B) (λ_{\min}(B) -
‖ΔB‖)) * ‖ΔB‖`. -/
theorem abs_pencilEigenvalues_sub_le_weyl [Nonempty n] {A B ΔA ΔB : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (hΔA : ΔA.IsHermitian) (hΔB : ΔB.IsHermitian)
    (hnorm : ‖ΔB‖ < posDefMinEig hB) (i : Fin (Fintype.card n)) :
    let hB_pert := posDef_add_of_norm_lt_posDefMinEig hB hΔB hnorm
    |pencilEigenvalues hA hB i - pencilEigenvalues (hA.add hΔA) hB_pert i| ≤
      ‖ΔA‖ / posDefMinEig hB +
        (|pencilEigenvalues hA hB i| * posDefMinEig hB + ‖ΔA‖) /
          (posDefMinEig hB * (posDefMinEig hB - ‖ΔB‖)) * ‖ΔB‖ := by
  intro hB_pert
  have hm_ne : posDefMinEig hB ≠ 0 := (posDefMinEig_pos hB).ne'
  have hd_ne : posDefMinEig hB - ‖ΔB‖ ≠ 0 := (sub_pos.mpr hnorm).ne'
  have hrhs_eq : (|pencilEigenvalues hA hB i| * ‖ΔB‖ + ‖ΔA‖) / (posDefMinEig hB - ‖ΔB‖) =
      ‖ΔA‖ / posDefMinEig hB +
        (|pencilEigenvalues hA hB i| * posDefMinEig hB + ‖ΔA‖) /
          (posDefMinEig hB * (posDefMinEig hB - ‖ΔB‖)) * ‖ΔB‖ := by field_simp [hm_ne, hd_ne]; ring
  rw [← hrhs_eq]; exact abs_pencilEigenvalues_sub_le hA hB hΔA hΔB hnorm i

end PerturbationTheory

/-! ### 5. Concrete `2 × 2` Non-Vacuity and Sharpness Witness -/

section FinTwoWitnesses

/-- Concrete `2 × 2` real Hermitian definite pencil `A = \mathrm{diag}(2, 12)`,
`B = \mathrm{diag}(1, 2)` witnessing ordered generalized eigenvalues `(2, 6)`, interval counting,
condition number `2`, and exact attainment (`= 3`) of Nakatsukasa's perturbation bound. -/
theorem pencilFoundations_finTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 12]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let ΔA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 0]
    let ΔB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1 / 2, 0]
    ∃ (hA : A.IsHermitian) (hB : B.PosDef) (hΔA : ΔA.IsHermitian) (hΔB : ΔB.IsHermitian)
      (hnorm : ‖ΔB‖ < posDefMinEig hB),
      let i0 : Fin (Fintype.card (Fin 2)) := ⟨0, by decide⟩
      let i1 : Fin (Fintype.card (Fin 2)) := ⟨1, by decide⟩
      pencilEigenvalues hA hB i0 = 2 ∧ pencilEigenvalues hA hB i1 = 6 ∧
      pencilEigenvalueCount hA hB 2 6 = 2 ∧ pencilEigenvalueCount hA hB 0 4 = 1 ∧
      posDefMinEig hB = 1 ∧ posDefMaxEig hB = 2 ∧ B.l2CondNumber = 2 ∧
      |pencilEigenvalues hA hB i0 -
          pencilEigenvalues (hA.add hΔA) (posDef_add_of_norm_lt_posDefMinEig hB hΔB hnorm) i0| =
        (|pencilEigenvalues hA hB i0| * ‖ΔB‖ + ‖ΔA‖) / (posDefMinEig hB - ‖ΔB‖) := by
  dsimp only
  have hb_pos : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hA : (Matrix.diagonal (![2, 12] : Fin 2 → ℝ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  have hB : (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr hb_pos
  have hΔA : (Matrix.diagonal (![1 / 2, 0] : Fin 2 → ℝ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  have hΔB : (Matrix.diagonal (![-1 / 2, 0] : Fin 2 → ℝ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  have hb_mono : Monotone (![1, 2] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hminB : posDefMinEig hB = 1 := by
    simpa [posDefMinEig_def] using Matrix.IsHermitian.eigenvaluesInc_diagonal hb_mono
      hB.isHermitian (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2)))
  have hmaxB : posDefMaxEig hB = 2 := by
    simpa [posDefMaxEig_def] using Matrix.IsHermitian.eigenvaluesInc_diagonal hb_mono
      hB.isHermitian (⟨1, by decide⟩ : Fin (Fintype.card (Fin 2)))
  have hnormΔB : ‖Matrix.diagonal (![-1 / 2, 0] : Fin 2 → ℝ)‖ = 1 / 2 := by
    rw [Matrix.l2_opNorm_diagonal]; exact le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      fun i ↦ by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm (![-1 / 2, 0] : Fin 2 → ℝ) 0)
  have hnormΔA : ‖Matrix.diagonal (![1 / 2, 0] : Fin 2 → ℝ)‖ = 1 / 2 := by
    rw [Matrix.l2_opNorm_diagonal]; exact le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      fun i ↦ by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm (![1 / 2, 0] : Fin 2 → ℝ) 0)
  have hnorm : ‖Matrix.diagonal (![-1 / 2, 0] : Fin 2 → ℝ)‖ < posDefMinEig hB := by
    rw [hnormΔB, hminB]; norm_num
  refine ⟨hA, hB, hΔA, hΔB, hnorm, ?_⟩
  let i0 : Fin (Fintype.card (Fin 2)) := ⟨0, by decide⟩
  let i1 : Fin (Fintype.card (Fin 2)) := ⟨1, by decide⟩
  have hmono_ab : Monotone (fun i : Fin 2 ↦ (![2, 12] : Fin 2 → ℝ) i / (![1, 2] : Fin 2 → ℝ) i) :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  have heig0 : pencilEigenvalues hA hB i0 = 2 := by
    have h := pencilEigenvalues_diagonal hb_pos hmono_ab hA hB i0
    simp only [i0] at h; norm_num at h; exact h
  have heig1 : pencilEigenvalues hA hB i1 = 6 := by
    have h := pencilEigenvalues_diagonal hb_pos hmono_ab hA hB i1
    simp only [i1] at h; norm_num at h; exact h
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) = {i0, i1} := by
    ext j; have hj := j.2; simp only [Fintype.card_fin] at hj
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff,
      i0, i1]; omega
  have hcnt1 : pencilEigenvalueCount hA hB 2 6 = 2 := by
    rw [pencilEigenvalueCount_def, huniv, Finset.filter_insert, Finset.filter_singleton,
      heig0, heig1]
    simp [(by constructor <;> norm_num : (2 : ℝ) ∈ Set.Icc (2 : ℝ) 6),
      Finset.card_pair (by decide : i0 ≠ i1)]
  have hcnt2 : pencilEigenvalueCount hA hB 0 4 = 1 := by
    rw [pencilEigenvalueCount_def, huniv, Finset.filter_insert, Finset.filter_singleton,
      heig0, heig1]
    simp [(by constructor <;> norm_num : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 4),
      (by simp [Set.mem_Icc]; norm_num : (6 : ℝ) ∉ Set.Icc (0 : ℝ) 4)]
  have hcond : (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)).l2CondNumber = 2 := by
    rw [l2CondNumber_eq_div hB, hmaxB, hminB]; norm_num
  let a' : Fin 2 → ℝ := ![5 / 2, 12]; let b' : Fin 2 → ℝ := ![1 / 2, 2]
  have hb'_pos : ∀ i : Fin 2, 0 < b' i := fun i ↦ by fin_cases i <;> simp [b']
  have hmono_ab' : Monotone (fun i : Fin 2 ↦ a' i / b' i) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [a', b'] at hij ⊢; norm_num
  have hA'_eq : Matrix.diagonal (![2, 12] : Fin 2 → ℝ) +
      Matrix.diagonal (![1 / 2, 0] : Fin 2 → ℝ) = Matrix.diagonal a' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a']; norm_num
  have hB'_eq : Matrix.diagonal (![1, 2] : Fin 2 → ℝ) +
      Matrix.diagonal (![-1 / 2, 0] : Fin 2 → ℝ) = Matrix.diagonal b' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b']; norm_num
  have hA' : (Matrix.diagonal a').IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp [a'])
  have hB' : (Matrix.diagonal b').PosDef := Matrix.posDef_diagonal_iff.mpr hb'_pos
  have heig0' : pencilEigenvalues (hA.add hΔA)
      (posDef_add_of_norm_lt_posDefMinEig hB hΔB hnorm) i0 = 5 := by
    rw [congrFun (pencilEigenvalues_congr hA'_eq hB'_eq
      (hA.add hΔA) hA' (posDef_add_of_norm_lt_posDefMinEig hB hΔB hnorm) hB') i0]
    have h := pencilEigenvalues_diagonal hb'_pos hmono_ab' hA' hB' i0
    simp only [a', b', i0] at h; norm_num at h; exact h
  refine ⟨heig0, heig1, hcnt1, hcnt2, hminB, hmaxB, hcond, ?_⟩
  have h8 : |pencilEigenvalues hA hB i0 -
        pencilEigenvalues (hA.add hΔA) (posDef_add_of_norm_lt_posDefMinEig hB hΔB hnorm) i0| =
      (|pencilEigenvalues hA hB i0| * ‖Matrix.diagonal (![-1 / 2, 0] : Fin 2 → ℝ)‖ +
          ‖Matrix.diagonal (![1 / 2, 0] : Fin 2 → ℝ)‖) /
        (posDefMinEig hB - ‖Matrix.diagonal (![-1 / 2, 0] : Fin 2 → ℝ)‖) := by
    rw [heig0, heig0', hnormΔB, hnormΔA, hminB]; norm_num
  exact h8

end FinTwoWitnesses

end Papers.arxiv_1706_06610
