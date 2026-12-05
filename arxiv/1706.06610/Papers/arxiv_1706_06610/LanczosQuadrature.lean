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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import Papers.arxiv_1706_06610.PencilFoundations
public import Papers.arxiv_1706_06610.ShiftedInverseBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lanczos Gaussian Quadrature and Stieltjes Spectral Measures for Hermitian DOS

For finite matrices over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), this module formalizes under
standard Lean axioms the standard Hermitian Lanczos tridiagonalization, discrete Stieltjes
spectral measures, Golub--Welsch quadrature exactness, and Bernstein-ellipse convergence of the
Lanczos density-of-states (DOS) estimator from Subsection 4.1 of `arXiv:1706.06610v1`:

1. **Hermitian Lanczos tridiagonalization and three-term recurrence**: Hermiticity, tridiagonal
   sparsity, off-diagonal symmetry, and the three-term recurrence of the constructive
   Arnoldi/Lanczos process `(Matrix.arnoldiVec, Matrix.arnoldiQ, Matrix.arnoldiH)` when
   `A.IsHermitian`.
2. **Vector spectral (Stieltjes) measure**: existence of an ascending orthonormal eigenbasis of `A`,
   the discrete Stieltjes measure `stieltjesMeasure hA u v₁`, polynomial inner-product and integral
   identities, piecewise-constant cumulative distribution function, and specialization to
   `pencilDOS hA Matrix.PosDef.one` under equal eigenbasis weights.
3. **Golub--Welsch quadrature exactness and $O(\rho^{-2m})$ DOS convergence**: compressed polynomial
   exactness up to degree `2 * r - 1` (and arbitrary degree upon invariant breakdown) for any
   Hermitian `Matrix.IsArnoldiDecomp`, Poincaré/Rayleigh Ritz enclosure in
   `[λ_{\min}(A), λ_{\max}(A)]`, constructive `m`-step Lanczos quadrature (`lanczosEffSteps`,
   `lanczosRitzValue`, `lanczosQuadWeight`, `lanczosApproxDOS`, `lanczosSampledDOS`), and the
   Bernstein-ellipse DOS quadrature error bound over `[RCLike 𝕜]` and `ℂ`.

## Main declarations

- `Papers.arxiv_1706_06610.isHermitian_arnoldiH`,
  `Papers.arxiv_1706_06610.arnoldiH_eq_zero_of_tridiag`,
  `Papers.arxiv_1706_06610.arnoldiH_subdiag_symm`,
  `Papers.arxiv_1706_06610.lanczos_three_term_recurrence`.
- `Papers.arxiv_1706_06610.ascendingEigenbasis`,
  `Papers.arxiv_1706_06610.exists_orthonormal_eigenbasis_eigenvaluesInc`,
  `Papers.arxiv_1706_06610.stieltjesMeasure`,
  `Papers.arxiv_1706_06610.re_inner_aeval_mul_eq_integral_stieltjesMeasure`,
  `Papers.arxiv_1706_06610.integral_stieltjesMeasure`,
  `Papers.arxiv_1706_06610.re_inner_aeval_eq_integral_stieltjesMeasure`,
  `Papers.arxiv_1706_06610.stieltjesMeasure_real_Iic_of_lt_min`,
  `Papers.arxiv_1706_06610.stieltjesMeasure_real_Iic_of_mem_interval`,
  `Papers.arxiv_1706_06610.stieltjesMeasure_real_Iic_of_max_le`,
  `Papers.arxiv_1706_06610.stieltjesMeasure_eq_pencilDOS_of_equal_weights`.
- `Papers.arxiv_1706_06610.golubWelschNode`, `Papers.arxiv_1706_06610.golubWelschUnitary`,
  `Papers.arxiv_1706_06610.golubWelschWeight`,
  `Papers.arxiv_1706_06610.isArnoldiDecomp_aeval_quadForm_eq_of_natDegree_le`,
  `Papers.arxiv_1706_06610.isArnoldiDecomp_golubWelsch_exact`,
  `Papers.arxiv_1706_06610.lanczosEffSteps`, `Papers.arxiv_1706_06610.lanczosRitzValue`,
  `Papers.arxiv_1706_06610.lanczosQuadWeight`, `Papers.arxiv_1706_06610.lanczosApproxDOS`,
  `Papers.arxiv_1706_06610.lanczosApproxDOSPairing`,
  `Papers.arxiv_1706_06610.lanczosSampledDOS`,
  `Papers.arxiv_1706_06610.lanczosApproxDOSPairing_eval_poly_eq`,
  `Papers.arxiv_1706_06610.abs_pencilDOSPairing_sub_lanczosApproxDOSPairing_le`,
  `Papers.arxiv_1706_06610.abs_pencilDOSPairing_sub_lanczosApproxDOSPairing_complex_le`.

## Source correspondence

- `gdos.tex` (`arXiv:1706.06610v1`), Subsection 4.1 (Algorithm 2, equations (4.1), (4.3)--(4.7),
  Theorem 4.1, and equation (4.10), lines 1038--1256).
-/

public section
noncomputable section

open MeasureTheory Polynomial
open scoped BigOperators ComplexOrder ENNReal Finset InnerProductSpace Matrix

namespace Papers.arxiv_1706_06610

/-! ### 1. Hermitian Lanczos Tridiagonalization and Three-Term Recurrence -/

section HermitianLanczos

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma krylovSubspace_succ_le_sup {A : Matrix n n 𝕜} (v₁ : EuclideanSpace 𝕜 n) (k : ℕ) :
    Module.End.krylovSubspace A.toEuclideanLin v₁ (k + 1) ≤
      Module.End.krylovSubspace A.toEuclideanLin v₁ k ⊔ (𝕜 ∙ (A.toEuclideanLin ^ k) v₁) := by
  rw [Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact Submodule.mem_sup_left (Module.End.pow_apply_mem_krylovSubspace _ _ hlt)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

private lemma finrank_krylovSubspace_add_le (A : Matrix n n 𝕜) (v₁ : EuclideanSpace 𝕜 n)
    (r m : ℕ) :
    Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v₁ (r + m)) ≤
      Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v₁ r) + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v₁ (r + m + 1)) ≤
        Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v₁ (r + m)) + 1 := by
      refine (Submodule.finrank_mono (krylovSubspace_succ_le_sup v₁ (r + m))).trans ?_
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (Module.End.krylovSubspace A.toEuclideanLin v₁ (r + m))
        (𝕜 ∙ (A.toEuclideanLin ^ (r + m)) v₁)
      have hsing : Module.finrank 𝕜 (𝕜 ∙ (A.toEuclideanLin ^ (r + m)) v₁) ≤ 1 := by
        by_cases h0 : (A.toEuclideanLin ^ (r + m)) v₁ = 0
        · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
        · rw [finrank_span_singleton h0]
      omega
    rw [show r + (m + 1) = r + m + 1 by omega]
    omega

/-- Prior to invariant breakdown (`r ≤ finrank (krylovSubmodule A.toEuclideanLin v₁)`), the
order-`r` Krylov subspace has exact dimension `r`. -/
theorem finrank_krylovSubspace_eq_of_le_finrank_krylovSubmodule (A : Matrix n n 𝕜)
    (v₁ : EuclideanSpace 𝕜 n) {r : ℕ}
    (hr : r ≤ Module.finrank 𝕜 (Module.End.krylovSubmodule A.toEuclideanLin v₁)) :
    Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v₁ r) = r := by
  set d := Module.finrank 𝕜 (Module.End.krylovSubmodule A.toEuclideanLin v₁)
  have hd_eq : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v₁ d) = d := by
    rw [Module.End.krylovSubspace_finrank_eq_krylovSubmodule]
  have hge : r ≤ Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v₁ r) := by
    have hadd := finrank_krylovSubspace_add_le A v₁ r (d - r)
    rw [Nat.add_sub_of_le hr, hd_eq] at hadd
    omega
  have hspan : Module.End.krylovSubspace A.toEuclideanLin v₁ r =
      Submodule.span 𝕜 (Set.range fun i : Fin r ↦ (A.toEuclideanLin ^ (i : ℕ)) v₁) := by
    rw [Module.End.krylovSubspace_def]; congr 1; ext x; simp [Fin.exists_iff]
  have hle : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v₁ r) ≤ r := by
    rw [hspan]; exact (finrank_range_le_card _).trans_eq (Fintype.card_fin r)
  exact le_antisymm hle hge

/-- For Hermitian `A` and `r ≤ finrank (krylovSubmodule A.toEuclideanLin v₁)`, the compressed
Arnoldi/Lanczos matrix `Matrix.arnoldiH A v₁ r` is Hermitian. -/
theorem isHermitian_arnoldiH {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v₁ : EuclideanSpace 𝕜 n} {r : ℕ}
    (hr : r ≤ Module.finrank 𝕜 (Module.End.krylovSubmodule A.toEuclideanLin v₁)) :
    (Matrix.arnoldiH A v₁ r).IsHermitian := by
  rcases eq_or_ne r 0 with rfl | hr0
  · ext i j; exact i.elim0
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    have hdim := finrank_krylovSubspace_eq_of_le_finrank_krylovSubmodule A v₁ hr
    rw [← Matrix.conjTranspose_arnoldiQ_mul_mul hr1 hdim]
    exact Matrix.isHermitian_conjTranspose_mul_mul (Matrix.arnoldiQ A v₁ r) hA

/-- **Hermitian Lanczos tridiagonality**: for Hermitian `A` and
`r ≤ finrank (krylovSubmodule A.toEuclideanLin v₁)`, `(Matrix.arnoldiH A v₁ r) i j = 0` outside the
main, sub-, and super-diagonals. -/
theorem arnoldiH_eq_zero_of_tridiag {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v₁ : EuclideanSpace 𝕜 n} {r : ℕ}
    (hr : r ≤ Module.finrank 𝕜 (Module.End.krylovSubmodule A.toEuclideanLin v₁))
    {i j : Fin r} (hij : (j : ℕ) + 1 < (i : ℕ) ∨ (i : ℕ) + 1 < (j : ℕ)) :
    Matrix.arnoldiH A v₁ r i j = 0 := by
  rcases hij with hsub | hsup
  · exact Matrix.arnoldiH_apply_of_gt_succ A v₁ hsub
  · have hH := isHermitian_arnoldiH hA hr
    have hji : Matrix.arnoldiH A v₁ r j i = 0 := Matrix.arnoldiH_apply_of_gt_succ A v₁ hsup
    have hsym := congr_fun₂ hH.eq i j
    rw [Matrix.conjTranspose_apply, hji, star_zero] at hsym
    exact hsym.symm

/-- **Lanczos off-diagonal symmetry**: prior to breakdown, both the `(i + 1, i)` subdiagonal entry
and the `(i, i + 1)` superdiagonal entry of `Matrix.arnoldiH A v₁ r` equal
`(Matrix.arnoldiSubdiag A v₁ i : 𝕜)`. -/
theorem arnoldiH_subdiag_symm {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v₁ : EuclideanSpace 𝕜 n} {r : ℕ}
    (hr : r ≤ Module.finrank 𝕜 (Module.End.krylovSubmodule A.toEuclideanLin v₁))
    {i : ℕ} (hi : i + 1 < r) :
    Matrix.arnoldiH A v₁ r ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩ =
      (Matrix.arnoldiSubdiag A v₁ i : 𝕜) ∧
    Matrix.arnoldiH A v₁ r ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ =
      (Matrix.arnoldiSubdiag A v₁ i : 𝕜) := by
  have hsub : Matrix.arnoldiH A v₁ r ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩ =
      (Matrix.arnoldiSubdiag A v₁ i : 𝕜) :=
    Matrix.arnoldiH_apply_subdiag A v₁ rfl
  refine ⟨hsub, ?_⟩
  have hH := isHermitian_arnoldiH hA hr
  have hsym := congr_fun₂ hH.eq ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩
  rw [Matrix.conjTranspose_apply, hsub, RCLike.star_def, RCLike.conj_ofReal] at hsym
  exact hsym.symm

/-- **Three-term Hermitian Lanczos recurrence**: for `j < r` and
`r ≤ finrank (krylovSubmodule A.toEuclideanLin v₁)`, `A q_j` reduces to the three-term relation
`β_{j+1} q_{j+1} = A q_j - α_j q_j - β_j q_{j-1}`. -/
theorem lanczos_three_term_recurrence {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v₁ : EuclideanSpace 𝕜 n} {r j : ℕ}
    (hr : r ≤ Module.finrank 𝕜 (Module.End.krylovSubmodule A.toEuclideanLin v₁)) (hj : j < r) :
    (Matrix.arnoldiSubdiag A v₁ j : 𝕜) • Matrix.arnoldiVec A v₁ (j + 1) =
      A.toEuclideanLin (Matrix.arnoldiVec A v₁ j) -
        (Matrix.arnoldiH A v₁ r ⟨j, hj⟩ ⟨j, hj⟩) • Matrix.arnoldiVec A v₁ j -
        (if j = 0 then 0
          else (Matrix.arnoldiSubdiag A v₁ (j - 1) : 𝕜) • Matrix.arnoldiVec A v₁ (j - 1)) := by
  have hstep := Matrix.toEuclideanLin_arnoldiVec_eq A v₁ j
  have hcol : ∀ s : Fin (j + 1), Matrix.arnoldiColCoeff A v₁ j s =
      Matrix.arnoldiH A v₁ r ⟨s, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp s.2) hj⟩ ⟨j, hj⟩ := by
    intro s
    exact (Matrix.arnoldiH_apply_of_le A v₁
      (s := ⟨s, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp s.2) hj⟩)
      (c := ⟨j, hj⟩) (Nat.lt_succ_iff.mp s.2)).symm
  have hsum : ∑ s : Fin (j + 1), Matrix.arnoldiColCoeff A v₁ j s • Matrix.arnoldiVec A v₁ s =
      (if j = 0 then 0
        else (Matrix.arnoldiSubdiag A v₁ (j - 1) : 𝕜) • Matrix.arnoldiVec A v₁ (j - 1)) +
        (Matrix.arnoldiH A v₁ r ⟨j, hj⟩ ⟨j, hj⟩) • Matrix.arnoldiVec A v₁ j := by
    simp_rw [hcol]
    rw [Fin.sum_univ_castSucc]
    congr 1
    rcases j with _ | k
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_eq_single (Fin.last k)]
      · simp only [Fin.val_castSucc, Fin.val_last]
        rw [(arnoldiH_subdiag_symm hA hr hj).2]
      · intro s _ hne
        have hslt : (s : ℕ) < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp s.2)
          (fun heq ↦ hne (Fin.ext heq))
        have hzero : Matrix.arnoldiH A v₁ r
            ⟨(s.castSucc : ℕ), Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp s.castSucc.2) hj⟩
            ⟨k + 1, hj⟩ = 0 :=
          arnoldiH_eq_zero_of_tridiag hA hr (Or.inr (by simp only [Fin.val_castSucc]; omega))
        rw [hzero, zero_smul]
      · intro hk; exact absurd (Finset.mem_univ _) hk
  rw [hsum] at hstep
  rw [hstep, sub_sub]
  abel

end HermitianLanczos

/-! ### 2. Vector Spectral (Stieltjes) Measure and Equal-Weights Specialization -/

section StieltjesMeasure

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Canonical orthonormal eigenbasis of `EuclideanSpace 𝕜 n` ordered by ascending eigenvalues
`hA.eigenvaluesInc`. -/
def ascendingEigenbasis {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace).reindex
    Fin.revPerm

/-- Definitional expansion of `ascendingEigenbasis`. -/
theorem ascendingEigenbasis_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ascendingEigenbasis hA =
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
        finrank_euclideanSpace).reindex Fin.revPerm := by rfl

/-- Each vector of `ascendingEigenbasis hA` is an eigenvector of `A.toEuclideanLin` with eigenvalue
`hA.eigenvaluesInc i`. -/
theorem toEuclideanLin_ascendingEigenbasis {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) :
    A.toEuclideanLin (ascendingEigenbasis hA i) =
      (hA.eigenvaluesInc i : 𝕜) • ascendingEigenbasis hA i := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  simpa only [ascendingEigenbasis_def, OrthonormalBasis.reindex_apply, Fin.revPerm_symm,
    Fin.revPerm_apply, Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀] using
    hT.apply_eigenvectorBasis finrank_euclideanSpace i.rev

/-- Existence of an orthonormal eigenbasis of `EuclideanSpace 𝕜 n` associated with the ascending
eigenvalues `hA.eigenvaluesInc`. -/
theorem exists_orthonormal_eigenbasis_eigenvaluesInc {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ∃ u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n,
      Orthonormal 𝕜 u ∧ ∀ i, A.toEuclideanLin (u i) = (hA.eigenvaluesInc i : 𝕜) • u i :=
  ⟨⇑(ascendingEigenbasis hA), (ascendingEigenbasis hA).orthonormal,
    toEuclideanLin_ascendingEigenbasis hA⟩

/-- Discrete vector spectral (Stieltjes) measure `∑ᵢ ‖⟪uᵢ, v₁⟫‖² δ_{λᵢ}` on `ℝ` associated with a
Hermitian matrix `A`, eigenbasis `u`, and starting vector `v₁`. -/
def stieltjesMeasure {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n) (v₁ : EuclideanSpace 𝕜 n) :
    MeasureTheory.Measure ℝ :=
  ∑ i : Fin (Fintype.card n),
    ENNReal.ofReal (‖⟪u i, v₁⟫_𝕜‖ ^ 2) • MeasureTheory.Measure.dirac (hA.eigenvaluesInc i)

/-- Definitional expansion of `stieltjesMeasure`. -/
theorem stieltjesMeasure_def {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n) (v₁ : EuclideanSpace 𝕜 n) :
    stieltjesMeasure hA u v₁ =
      ∑ i : Fin (Fintype.card n),
        ENNReal.ofReal (‖⟪u i, v₁⟫_𝕜‖ ^ 2) • MeasureTheory.Measure.dirac (hA.eigenvaluesInc i) := by
  rfl

/-- `stieltjesMeasure hA u v₁` is a finite measure on `ℝ`. -/
instance isFiniteMeasure_stieltjesMeasure {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n) (v₁ : EuclideanSpace 𝕜 n) :
    MeasureTheory.IsFiniteMeasure (stieltjesMeasure hA u v₁) := by
  rw [stieltjesMeasure_def]
  refine ⟨?_⟩
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- **Stieltjes integral formula**: integrating any function `f : ℝ → ℝ` against
`stieltjesMeasure hA u v₁` evaluates the weighted spectral sum `∑ᵢ ‖⟪uᵢ, v₁⟫‖² f(λᵢ)`. -/
@[simp, grind =] theorem integral_stieltjesMeasure {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n) (v₁ : EuclideanSpace 𝕜 n) (f : ℝ → ℝ) :
    ∫ t, f t ∂(stieltjesMeasure hA u v₁) =
      ∑ i : Fin (Fintype.card n), ‖⟪u i, v₁⟫_𝕜‖ ^ 2 * f (hA.eigenvaluesInc i) := by
  rw [stieltjesMeasure_def, MeasureTheory.integral_finsetSum_measure
    (fun i _ ↦ (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)]

private def orthonormalBasisOfCard {u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n}
    (hu : Orthonormal 𝕜 u) : OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) :=
  (basisOfLinearIndependentOfCardEqFinrank' u hu.linearIndependent
    (by rw [Fintype.card_fin, finrank_euclideanSpace])).toOrthonormalBasis
    (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank'] using hu)

section
omit [DecidableEq n]

private lemma coe_orthonormalBasisOfCard' {u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n}
    (hu : Orthonormal 𝕜 u) : ⇑(orthonormalBasisOfCard hu) = u := by
  classical
  rw [orthonormalBasisOfCard, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfLinearIndependentOfCardEqFinrank']

end

private lemma aeval_toEuclideanLin_eigenvec {A : Matrix n n 𝕜} {x : EuclideanSpace 𝕜 n} {μ : ℝ}
    (hx : A.toEuclideanLin x = (μ : 𝕜) • x) (p : ℝ[X]) :
    (Polynomial.aeval A p).toEuclideanLin x = ((p.eval μ : ℝ) : 𝕜) • x := by
  have hpow : ∀ k : ℕ, (A ^ k).toEuclideanLin x = ((μ : 𝕜) ^ k) • x := fun k ↦ by
    induction k with
    | zero => simp [Matrix.toEuclideanLin]
    | succ k ih =>
      have hmul : (A ^ (k + 1)).toEuclideanLin x = A.toEuclideanLin ((A ^ k).toEuclideanLin x) := by
        rw [pow_succ', Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]; rfl
      rw [hmul, ih, map_smul, hx, smul_smul, pow_succ', mul_comm (μ : 𝕜) ((μ : 𝕜) ^ k)]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, hp, hq, eval_add, RCLike.ofReal_add, add_smul]
  | monomial k c =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, LinearMap.smul_apply, hpow k, smul_smul,
      eval_monomial, RCLike.ofReal_mul, RCLike.ofReal_pow, mul_comm (c : 𝕜)]

private lemma aeval_toEuclideanLin_repr {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n} (hu : Orthonormal 𝕜 u)
    (heig : ∀ i, A.toEuclideanLin (u i) = (hA.eigenvaluesInc i : 𝕜) • u i)
    (v₁ : EuclideanSpace 𝕜 n) (p : ℝ[X]) (i : Fin (Fintype.card n)) :
    (orthonormalBasisOfCard hu).repr ((Polynomial.aeval A p).toEuclideanLin v₁) i =
      ((p.eval (hA.eigenvaluesInc i) : ℝ) : 𝕜) * ⟪u i, v₁⟫_𝕜 := by
  let b := orthonormalBasisOfCard hu
  have hb : ⇑b = u := coe_orthonormalBasisOfCard' hu
  rw [b.repr_apply_apply, hb]
  conv_lhs => rw [← b.sum_repr' v₁]
  rw [map_sum, inner_sum]
  simp_rw [hb, map_smul, aeval_toEuclideanLin_eigenvec (heig _) p, smul_smul, inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [orthonormal_iff_ite.mp hu i i, ite_eq_left rfl, mul_one, mul_comm]
  · intro j _ hji
    rw [orthonormal_iff_ite.mp hu i j, ite_eq_right hji.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Stieltjes polynomial inner-product identity**: for any real polynomials `f, q ∈ ℝ[X]`,
`Re ⟪q(A) v₁, f(A) v₁⟫ = ∫ t, f(t) q(t) dμ_{v₁}(t)`. -/
theorem re_inner_aeval_mul_eq_integral_stieltjesMeasure {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n} (hu : Orthonormal 𝕜 u)
    (heig : ∀ i, A.toEuclideanLin (u i) = (hA.eigenvaluesInc i : 𝕜) • u i)
    (v₁ : EuclideanSpace 𝕜 n) (f q : ℝ[X]) :
    RCLike.re ⟪(Polynomial.aeval A q).toEuclideanLin v₁,
        (Polynomial.aeval A f).toEuclideanLin v₁⟫_𝕜 =
      ∫ t, f.eval t * q.eval t ∂(stieltjesMeasure hA u v₁) := by
  let b := orthonormalBasisOfCard hu
  rw [← b.repr.inner_map_map, PiLp.inner_apply, map_sum, integral_stieltjesMeasure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change RCLike.re (inner 𝕜 (b.repr ((Polynomial.aeval A q).toEuclideanLin v₁) i)
      (b.repr ((Polynomial.aeval A f).toEuclideanLin v₁) i)) = _
  rw [aeval_toEuclideanLin_repr hA hu heig v₁ q i, aeval_toEuclideanLin_repr hA hu heig v₁ f i,
    RCLike.inner_apply, map_mul (starRingEnd 𝕜), RCLike.conj_ofReal]
  have hnorm : RCLike.re (⟪u i, v₁⟫_𝕜 * (starRingEnd 𝕜) ⟪u i, v₁⟫_𝕜) = ‖⟪u i, v₁⟫_𝕜‖ ^ 2 := by
    rw [RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  calc RCLike.re (((f.eval (hA.eigenvaluesInc i) : ℝ) : 𝕜) * ⟪u i, v₁⟫_𝕜 *
          (((q.eval (hA.eigenvaluesInc i) : ℝ) : 𝕜) * (starRingEnd 𝕜) ⟪u i, v₁⟫_𝕜))
      = RCLike.re (((f.eval (hA.eigenvaluesInc i) * q.eval (hA.eigenvaluesInc i) : ℝ) : 𝕜) *
          (⟪u i, v₁⟫_𝕜 * (starRingEnd 𝕜) ⟪u i, v₁⟫_𝕜)) := by push_cast; ring_nf
    _ = (f.eval (hA.eigenvaluesInc i) * q.eval (hA.eigenvaluesInc i)) *
          RCLike.re (⟪u i, v₁⟫_𝕜 * (starRingEnd 𝕜) ⟪u i, v₁⟫_𝕜) := RCLike.re_ofReal_mul _ _
    _ = ‖⟪u i, v₁⟫_𝕜‖ ^ 2 * (f.eval (hA.eigenvaluesInc i) * q.eval (hA.eigenvaluesInc i)) := by
        rw [hnorm]; ring

/-- **Stieltjes polynomial quadratic-form identity**: for any `p ∈ ℝ[X]`,
`Re ⟪v₁, p(A) v₁⟫ = ∫ t, p(t) dμ_{v₁}(t)`. -/
theorem re_inner_aeval_eq_integral_stieltjesMeasure {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n} (hu : Orthonormal 𝕜 u)
    (heig : ∀ i, A.toEuclideanLin (u i) = (hA.eigenvaluesInc i : 𝕜) • u i)
    (v₁ : EuclideanSpace 𝕜 n) (p : ℝ[X]) :
    RCLike.re ⟪v₁, (Polynomial.aeval A p).toEuclideanLin v₁⟫_𝕜 =
      ∫ t, p.eval t ∂(stieltjesMeasure hA u v₁) := by
  have h1 := re_inner_aeval_mul_eq_integral_stieltjesMeasure hA hu heig v₁ p 1
  simpa [Matrix.toEuclideanLin] using h1

private lemma stieltjesMeasure_real_apply {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n) (v₁ : EuclideanSpace 𝕜 n)
    {s : Set ℝ} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    (stieltjesMeasure hA u v₁).real s =
      ∑ j : Fin (Fintype.card n), if hA.eigenvaluesInc j ∈ s then ‖⟪u j, v₁⟫_𝕜‖ ^ 2 else 0 := by
  have hne : ∀ j ∈ Finset.univ,
      (ENNReal.ofReal (‖⟪u j, v₁⟫_𝕜‖ ^ 2) • Measure.dirac (hA.eigenvaluesInc j)) s ≠ ∞ :=
    fun j _ ↦ by
      rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt (lt_of_le_of_lt
        (Set.indicator_le_self _ _ _ |>.trans (by simp)) ENNReal.one_lt_top))
  rw [Measure.real, stieltjesMeasure_def, FunLike.coe_sum, Finset.sum_apply,
    ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, Set.indicator_apply, Pi.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Cumulative distribution of `stieltjesMeasure` below the minimum eigenvalue vanishes. -/
theorem stieltjesMeasure_real_Iic_of_lt_min [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n) (v₁ : EuclideanSpace 𝕜 n) {t : ℝ}
    (ht : t < hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩) :
    (stieltjesMeasure hA u v₁).real (Set.Iic t) = 0 := by
  classical
  rw [stieltjesMeasure_real_apply hA u v₁ measurableSet_Iic]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hle : hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤ hA.eigenvaluesInc j :=
    hA.eigenvaluesInc_mono (Fin.zero_le j)
  exact ite_eq_right (Set.mem_Iic.not.mpr (not_le_of_gt (ht.trans_le hle)))

/-- Cumulative distribution of `stieltjesMeasure` on `[λ_{i-1}, λ_i)` equals the partial weight sum
`∑_{j < i} ‖⟪u_j, v₁⟫‖²`. -/
theorem stieltjesMeasure_real_Iic_of_mem_interval {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n) (v₁ : EuclideanSpace 𝕜 n)
    {i : Fin (Fintype.card n)} (hi : 1 ≤ (i : ℕ)) {t : ℝ}
    (ht : hA.eigenvaluesInc ⟨(i : ℕ) - 1, Nat.sub_lt_of_pos_le zero_lt_one hi |>.trans i.2⟩ ≤ t ∧
      t < hA.eigenvaluesInc i) :
    (stieltjesMeasure hA u v₁).real (Set.Iic t) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < (i : ℕ)),
        ‖⟪u j, v₁⟫_𝕜‖ ^ 2 := by
  classical
  rw [stieltjesMeasure_real_apply hA u v₁ measurableSet_Iic, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : hA.eigenvaluesInc j ∈ Set.Iic t ↔ (j : ℕ) < (i : ℕ) := by
    rw [Set.mem_Iic]
    refine ⟨fun hjt ↦ ?_, fun hjlt ↦ ?_⟩
    · by_contra hge
      push Not at hge
      exact (ht.2.trans_le (hA.eigenvaluesInc_mono (Fin.le_def.mpr hge))).not_ge hjt
    · have hjle : j ≤ ⟨(i : ℕ) - 1, (Nat.sub_lt_of_pos_le zero_lt_one hi).trans i.2⟩ := by
        rw [Fin.le_def]; dsimp only; omega
      exact (hA.eigenvaluesInc_mono hjle).trans ht.1
  by_cases hji : (j : ℕ) < (i : ℕ)
  · rw [ite_eq_left (hiff.mpr hji), ite_eq_left hji]
  · rw [ite_eq_right (mt hiff.mp hji), ite_eq_right hji]

/-- Cumulative distribution of `stieltjesMeasure` at or above the maximum eigenvalue equals the
total weight `∑_j ‖⟪u_j, v₁⟫‖²` (and equals `‖v₁‖²` when `Orthonormal 𝕜 u`). -/
theorem stieltjesMeasure_real_Iic_of_max_le [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n) (v₁ : EuclideanSpace 𝕜 n) {t : ℝ}
    (ht : hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ ≤ t) :
    (stieltjesMeasure hA u v₁).real (Set.Iic t) =
      ∑ j : Fin (Fintype.card n), ‖⟪u j, v₁⟫_𝕜‖ ^ 2 := by
  classical
  rw [stieltjesMeasure_real_apply hA u v₁ measurableSet_Iic]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjle : j ≤ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ := by
    rw [Fin.le_def]; dsimp only; have := j.2; omega
  exact ite_eq_left (Set.mem_Iic.mpr ((hA.eigenvaluesInc_mono hjle).trans ht))

section
omit [DecidableEq n]

/-- Parseval identity `∑_j ‖⟪u_j, v₁⟫‖² = ‖v₁‖²` for any orthonormal family `u` of size `|n|` in
`EuclideanSpace 𝕜 n`. -/
theorem sum_norm_inner_sq_eq_norm_sq {u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n}
    (hu : Orthonormal 𝕜 u) (v₁ : EuclideanSpace 𝕜 n) :
    (∑ j : Fin (Fintype.card n), ‖⟪u j, v₁⟫_𝕜‖ ^ 2) = ‖v₁‖ ^ 2 := by
  classical
  simpa [coe_orthonormalBasisOfCard' hu] using
    (orthonormalBasisOfCard hu).sum_sq_norm_inner_right v₁

end

/-- **Equal-weights specialization**: when `‖⟪u_i, v₁⟫‖² = |n|⁻¹` for every `i`, the vector
spectral measure `stieltjesMeasure hA u v₁` equals the exact empirical density of states
`pencilDOS hA Matrix.PosDef.one`. -/
theorem stieltjesMeasure_eq_pencilDOS_of_equal_weights {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n} {v₁ : EuclideanSpace 𝕜 n}
    (hw : ∀ i : Fin (Fintype.card n), ‖⟪u i, v₁⟫_𝕜‖ ^ 2 = (Fintype.card n : ℝ)⁻¹) :
    stieltjesMeasure hA u v₁ = pencilDOS hA Matrix.PosDef.one := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · rw [pencilDOS_of_isEmpty, stieltjesMeasure_def]
    simp [Fintype.card_eq_zero]
  · have hpos : 0 < Fintype.card n := Fintype.card_pos
    have hcast : ENNReal.ofReal ((Fintype.card n : ℝ)⁻¹) = (Fintype.card n : ENNReal)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hpos), ENNReal.ofReal_natCast]
    rw [stieltjesMeasure_def, pencilDOS_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hw i, hcast, pencilEigenvalues_one_right hA Matrix.PosDef.one]

end StieltjesMeasure

/-! ### 3. Golub--Welsch Quadrature Exactness and Theorem 4.1 DOS Error Bound -/

section GolubWelschAndError

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Ascending eigenvalues `θ_j` of a Hermitian `r × r` compression matrix `T`, indexed by
`Fin r`. -/
def golubWelschNode {r : ℕ} {T : Matrix (Fin r) (Fin r) 𝕜} (hT : T.IsHermitian) (j : Fin r) : ℝ :=
  hT.eigenvaluesInc (Fin.cast (Fintype.card_fin r).symm j)

/-- Definitional expansion of `golubWelschNode`. -/
theorem golubWelschNode_def {r : ℕ} {T : Matrix (Fin r) (Fin r) 𝕜} (hT : T.IsHermitian)
    (j : Fin r) :
    golubWelschNode hT j = hT.eigenvaluesInc (Fin.cast (Fintype.card_fin r).symm j) := by rfl

/-- Monotonicity of the Ritz / Golub--Welsch nodes `golubWelschNode hT`. -/
theorem golubWelschNode_mono {r : ℕ} {T : Matrix (Fin r) (Fin r) 𝕜} (hT : T.IsHermitian) :
    Monotone (golubWelschNode hT) :=
  fun _ _ hij ↦ hT.eigenvaluesInc_mono (Fin.le_def.mpr hij)

/-- Sorted unitary eigenvector matrix `U_T` of a Hermitian `r × r` matrix `T` ordered by
`golubWelschNode hT`. -/
def golubWelschUnitary {r : ℕ} {T : Matrix (Fin r) (Fin r) 𝕜} (hT : T.IsHermitian) :
    Matrix (Fin r) (Fin r) 𝕜 :=
  (hT.eigenvectorUnitary : Matrix (Fin r) (Fin r) 𝕜).submatrix id
    ((finCongr (Fintype.card_fin r)).symm.trans
      (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r))))))

/-- Definitional expansion of `golubWelschUnitary`. -/
theorem golubWelschUnitary_def {r : ℕ} {T : Matrix (Fin r) (Fin r) 𝕜} (hT : T.IsHermitian) :
    golubWelschUnitary hT =
      (hT.eigenvectorUnitary : Matrix (Fin r) (Fin r) 𝕜).submatrix id
        ((finCongr (Fintype.card_fin r)).symm.trans
          (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))))) :=
  by rfl

private lemma golubWelschUnitary_props {r : ℕ} {T : Matrix (Fin r) (Fin r) 𝕜}
    (hT : T.IsHermitian) :
    let U := golubWelschUnitary hT
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * T * U = Matrix.diagonal (fun j : Fin r ↦ (golubWelschNode hT j : 𝕜)) := by
  intro U
  let σ := (finCongr (Fintype.card_fin r)).symm.trans
    (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))))
  let V : Matrix (Fin r) (Fin r) 𝕜 := (hT.eigenvectorUnitary : Matrix (Fin r) (Fin r) 𝕜)
  have hVH_V : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hT.eigenvectorUnitary
  have hV_VH : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hT.eigenvectorUnitary
  have hdiag : Vᴴ * T * V = Matrix.diagonal (RCLike.ofReal ∘ hT.eigenvalues) := by
    simpa only [V, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
      hT.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨(Matrix.submatrix_mul_equiv Vᴴ V σ (Equiv.refl _) σ).trans
      (hVH_V.symm ▸ Matrix.submatrix_one_equiv σ),
    (Matrix.submatrix_mul_equiv V Vᴴ (Equiv.refl _) σ (Equiv.refl _)).trans
      (hV_VH.symm ▸ Matrix.submatrix_one_equiv (Equiv.refl _)), ?_⟩
  have h1 : Uᴴ * T = (Vᴴ * T).submatrix σ (Equiv.refl _) := by
    ext i j; simp [U, golubWelschUnitary_def, σ, V, Matrix.mul_apply]
  have h2 : (Vᴴ * T).submatrix σ (Equiv.refl _) * V.submatrix (Equiv.refl _) σ =
      (Vᴴ * T * V).submatrix σ σ :=
    Matrix.submatrix_mul_equiv (Vᴴ * T) V σ (Equiv.refl _) σ
  change Uᴴ * T * U = _
  rw [h1, show U = V.submatrix (Equiv.refl _) σ from rfl, h2, hdiag]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Function.comp_apply, σ,
    Equiv.trans_apply, Fin.revPerm_apply, Matrix.IsHermitian.eigenvalues,
    Equiv.symm_apply_apply, golubWelschNode_def, Matrix.IsHermitian.eigenvaluesInc_def,
    finCongr_symm_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (σ.injective h1)).elim
  · exact (h1 (congrArg σ h2)).elim
  · rfl

/-- Golub--Welsch quadrature weights `a_j = ‖(U_T^* e₀)_j‖²` (`r ≥ 1`), equal to the squared
magnitudes of the first components of the normalized eigenvectors of `T`. -/
def golubWelschWeight {r : ℕ} {T : Matrix (Fin r) (Fin r) 𝕜} (hT : T.IsHermitian) (hr : 1 ≤ r)
    (j : Fin r) : ℝ :=
  ‖((golubWelschUnitary hT)ᴴ *ᵥ Pi.single ⟨0, hr⟩ 1) j‖ ^ 2

/-- Definitional expansion of `golubWelschWeight`. -/
theorem golubWelschWeight_def {r : ℕ} {T : Matrix (Fin r) (Fin r) 𝕜} (hT : T.IsHermitian)
    (hr : 1 ≤ r) (j : Fin r) :
    golubWelschWeight hT hr j = ‖((golubWelschUnitary hT)ᴴ *ᵥ Pi.single ⟨0, hr⟩ 1) j‖ ^ 2 := by rfl

/-- First-row eigenvector characterization `golubWelschWeight hT hr j = ‖U_T 0 j‖²`. -/
theorem golubWelschWeight_eq_norm_entry_sq {r : ℕ} {T : Matrix (Fin r) (Fin r) 𝕜}
    (hT : T.IsHermitian) (hr : 1 ≤ r) (j : Fin r) :
    golubWelschWeight hT hr j = ‖golubWelschUnitary hT ⟨0, hr⟩ j‖ ^ 2 := by
  rw [golubWelschWeight_def, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.conjTranspose_apply,
    norm_star]

/-- Every Golub--Welsch quadrature weight is nonnegative. -/
theorem golubWelschWeight_nonneg {r : ℕ} {T : Matrix (Fin r) (Fin r) 𝕜} (hT : T.IsHermitian)
    (hr : 1 ≤ r) (j : Fin r) : 0 ≤ golubWelschWeight hT hr j := sq_nonneg _

/-- The Golub--Welsch quadrature weights sum to `1`. -/
@[simp, grind =] theorem sum_golubWelschWeight {r : ℕ} {T : Matrix (Fin r) (Fin r) 𝕜}
    (hT : T.IsHermitian) (hr : 1 ≤ r) :
    ∑ j : Fin r, golubWelschWeight hT hr j = 1 := by
  have hUU := congr_fun₂ (golubWelschUnitary_props hT).2.1 ⟨0, hr⟩ ⟨0, hr⟩
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hUU
  have hre := congrArg RCLike.re hUU
  rw [map_sum, RCLike.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [golubWelschWeight_eq_norm_entry_sq, Matrix.conjTranspose_apply, RCLike.star_def,
    RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Spectral evaluation of `e₀^* p(T) e₀` via Golub--Welsch nodes and weights for any `p ∈ ℝ[X]`. -/
theorem golubWelsch_quadForm_aeval_eq_sum {r : ℕ} {T : Matrix (Fin r) (Fin r) 𝕜}
    (hT : T.IsHermitian) (hr : 1 ≤ r) (p : ℝ[X]) :
    star (Pi.single ⟨0, hr⟩ (1 : 𝕜)) ⬝ᵥ ((Polynomial.aeval T p) *ᵥ Pi.single ⟨0, hr⟩ (1 : 𝕜)) =
      ∑ j : Fin r, ((golubWelschWeight hT hr j * p.eval (golubWelschNode hT j) : ℝ) : 𝕜) := by
  let U := golubWelschUnitary hT
  obtain ⟨hUHU, hUUH, hdiag⟩ := golubWelschUnitary_props hT
  have hU_unit : IsUnit U := by
    have hdet := congrArg Matrix.det hUHU
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact (Matrix.isUnit_iff_isUnit_det U).mpr (IsUnit.of_mul_eq_one_right _ hdet)
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hUHU
  have hT_eq : T = U * Matrix.diagonal (fun j : Fin r ↦ (golubWelschNode hT j : 𝕜)) * U⁻¹ := by
    calc T = (U * Uᴴ) * T * (U * Uᴴ) := by rw [hUUH, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * T * U) * U⁻¹ := by rw [hU_inv]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j : Fin r ↦ (golubWelschNode hT j : 𝕜)) * U⁻¹ := by rw [hdiag]
  have haeval : Polynomial.aeval T p =
      U * Matrix.diagonal (fun j : Fin r ↦ ((p.eval (golubWelschNode hT j) : ℝ) : 𝕜)) * Uᴴ := by
    have hT_eq' : T = U * Matrix.diagonal (fun j : Fin r ↦ algebraMap ℝ 𝕜 (golubWelschNode hT j)) *
        U⁻¹ := by simpa only [RCLike.algebraMap_eq_ofReal] using hT_eq
    have h1 := Matrix.aeval_conj_diagonal hU_unit _ hT_eq' (p.map (algebraMap ℝ 𝕜))
    rw [← Polynomial.aeval_map_algebraMap 𝕜 T p, h1, hU_inv]
    congr 1; congr 1; congr 1; ext j
    exact (Polynomial.eval_map_apply _ _).trans (congrFun (RCLike.algebraMap_eq_ofReal (K := 𝕜)) _)
  have he₀ : star (Pi.single (M := fun _ : Fin r ↦ 𝕜) ⟨0, hr⟩ 1) =
      Pi.single (M := fun _ : Fin r ↦ 𝕜) ⟨0, hr⟩ 1 := by
    ext i; by_cases hi : i = ⟨0, hr⟩ <;> simp [hi]
  rw [he₀, single_dotProduct, one_mul, Matrix.mulVec_single_one, Matrix.col_apply, haeval,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, golubWelschWeight_eq_norm_entry_sq, Matrix.conjTranspose_apply,
    RCLike.star_def]
  have hnorm : U ⟨0, hr⟩ j * (starRingEnd 𝕜) (U ⟨0, hr⟩ j) = ((‖U ⟨0, hr⟩ j‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.mul_conj, RCLike.ofReal_pow]
  calc U ⟨0, hr⟩ j * ((p.eval (golubWelschNode hT j) : ℝ) : 𝕜) * (starRingEnd 𝕜) (U ⟨0, hr⟩ j)
      = (U ⟨0, hr⟩ j * (starRingEnd 𝕜) (U ⟨0, hr⟩ j)) *
          ((p.eval (golubWelschNode hT j) : ℝ) : 𝕜) := by ring
    _ = ((‖U ⟨0, hr⟩ j‖ ^ 2 * p.eval (golubWelschNode hT j) : ℝ) : 𝕜) := by
        rw [hnorm, RCLike.ofReal_mul]

/-- In any Arnoldi decomposition of a Hermitian matrix `A`, the compressed matrix `T` is
Hermitian. -/
theorem isHermitian_of_isArnoldiDecomp {A : Matrix n n 𝕜} (hA : A.IsHermitian) {r : ℕ}
    {Q : Matrix n (Fin r) 𝕜} {T : Matrix (Fin r) (Fin r) 𝕜} {h_sub : 𝕜}
    {q_next : EuclideanSpace 𝕜 n} (hArn : A.IsArnoldiDecomp Q T h_sub q_next) :
    T.IsHermitian := by
  rw [← hArn.conjTranspose_mul_mul]
  exact Matrix.isHermitian_conjTranspose_mul_mul Q hA

private lemma star_pow_mulVec_dotProduct {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m 𝕜} (hM : M.IsHermitian) (k : ℕ) (x y : m → 𝕜) :
    star ((M ^ k) *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ ((M ^ k) *ᵥ y) := by
  have hMk : (M ^ k)ᴴ = M ^ k := by
    rw [Matrix.conjTranspose_pow, hM.eq]
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, hMk]

omit [DecidableEq n] in
private lemma star_isometry_dotProduct {r : ℕ}
    {Q : Matrix n (Fin r) 𝕜} (hQ : Qᴴ * Q = 1) (u w : Fin r → 𝕜) :
    star (Q *ᵥ u) ⬝ᵥ (Q *ᵥ w) = star u ⬝ᵥ w := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hQ, Matrix.vecMul_one]

/-- **Compressed polynomial exactness up to degree `2 * r - 1`** for any Hermitian `r`-step
Arnoldi/Lanczos decomposition (`r ≥ 1`). -/
theorem isArnoldiDecomp_aeval_quadForm_eq_of_natDegree_le {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {r : ℕ} (hr : 1 ≤ r) {Q : Matrix n (Fin r) 𝕜} {T : Matrix (Fin r) (Fin r) 𝕜} {h_sub : 𝕜}
    {q_next : EuclideanSpace 𝕜 n} (hArn : A.IsArnoldiDecomp Q T h_sub q_next)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2 * r - 1) :
    let e₀ : Fin r → 𝕜 := Pi.single ⟨0, hr⟩ 1
    star (Q *ᵥ e₀) ⬝ᵥ ((Polynomial.aeval A p) *ᵥ (Q *ᵥ e₀)) =
      star e₀ ⬝ᵥ ((Polynomial.aeval T p) *ᵥ e₀) := by
  intro e₀
  let _ : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have hQ : Qᴴ * Q = 1 := (Matrix.isArnoldiDecomp_iff.mp hArn).1
  have hT : T.IsHermitian := isHermitian_of_isArnoldiDecomp hA hArn
  have hmon : ∀ d : ℕ, d ≤ 2 * r - 1 →
      star (Q *ᵥ e₀) ⬝ᵥ ((A ^ d) *ᵥ (Q *ᵥ e₀)) = star e₀ ⬝ᵥ ((T ^ d) *ᵥ e₀) := by
    intro d hd
    by_cases hd2 : d ≤ 2 * r - 2
    · let d₁ := d / 2
      let d₂ := d - d / 2
      have hd_eq : d₁ + d₂ = d := by omega
      have hd₁ : d₁ < r := by omega
      have hd₂ : d₂ < r := by omega
      calc star (Q *ᵥ e₀) ⬝ᵥ ((A ^ d) *ᵥ (Q *ᵥ e₀))
          = star ((A ^ d₁) *ᵥ (Q *ᵥ e₀)) ⬝ᵥ ((A ^ d₂) *ᵥ (Q *ᵥ e₀)) := by
            rw [← hd_eq, pow_add, ← Matrix.mulVec_mulVec, star_pow_mulVec_dotProduct hA]
        _ = star (Q *ᵥ ((T ^ d₁) *ᵥ e₀)) ⬝ᵥ (Q *ᵥ ((T ^ d₂) *ᵥ e₀)) := by
            rw [hArn.pow_mulVec_single_zero hd₁, hArn.pow_mulVec_single_zero hd₂]
        _ = star ((T ^ d₁) *ᵥ e₀) ⬝ᵥ ((T ^ d₂) *ᵥ e₀) := star_isometry_dotProduct hQ _ _
        _ = star e₀ ⬝ᵥ ((T ^ d) *ᵥ e₀) := by
            rw [← hd_eq, pow_add, ← Matrix.mulVec_mulVec, star_pow_mulVec_dotProduct hT]
    · let k := r - 1
      have hd_eq : k + 1 + k = d := by omega
      have hk : k < r := by omega
      calc star (Q *ᵥ e₀) ⬝ᵥ ((A ^ d) *ᵥ (Q *ᵥ e₀))
          = star ((A ^ k) *ᵥ (Q *ᵥ e₀)) ⬝ᵥ (A *ᵥ ((A ^ k) *ᵥ (Q *ᵥ e₀))) := by
            rw [← hd_eq, pow_add, pow_add, pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              star_pow_mulVec_dotProduct hA]
        _ = star (Q *ᵥ ((T ^ k) *ᵥ e₀)) ⬝ᵥ (A *ᵥ (Q *ᵥ ((T ^ k) *ᵥ e₀))) := by
            rw [hArn.pow_mulVec_single_zero hk]
        _ = star ((T ^ k) *ᵥ e₀) ⬝ᵥ (T *ᵥ ((T ^ k) *ᵥ e₀)) := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
              Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
              hArn.conjTranspose_mul_mul, ← Matrix.dotProduct_mulVec]
        _ = star e₀ ⬝ᵥ ((T ^ d) *ᵥ e₀) := by
            rw [← hd_eq, pow_add, pow_add, pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              star_pow_mulVec_dotProduct hT]
  rw [← Polynomial.aeval_map_algebraMap 𝕜 A p, ← Polynomial.aeval_map_algebraMap 𝕜 T p]
  have hp_map : (p.map (algebraMap ℝ 𝕜)).natDegree ≤ 2 * r - 1 :=
    Polynomial.natDegree_map_le.trans hp
  rw [(p.map (algebraMap ℝ 𝕜)).as_sum_support_C_mul_X_pow]
  simp only [map_sum, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_le : d ≤ 2 * r - 1 := (Polynomial.le_natDegree_of_mem_supp d hd).trans hp_map
  simp only [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, Matrix.smul_mulVec, dotProduct_smul, hmon d hd_le]

/-- **Invariant-breakdown exactness for arbitrary degree**: when `h_sub = 0`, compressed polynomial
evaluation matches `A` on `Q e₀` for every `p ∈ ℝ[X]` of arbitrary degree. -/
theorem isArnoldiDecomp_aeval_quadForm_eq_of_eq_zero {A : Matrix n n 𝕜} {r : ℕ} (hr : 1 ≤ r)
    {Q : Matrix n (Fin r) 𝕜} {T : Matrix (Fin r) (Fin r) 𝕜} {h_sub : 𝕜}
    {q_next : EuclideanSpace 𝕜 n} (hArn : A.IsArnoldiDecomp Q T h_sub q_next) (hh : h_sub = 0)
    (p : ℝ[X]) :
    let e₀ : Fin r → 𝕜 := Pi.single ⟨0, hr⟩ 1
    star (Q *ᵥ e₀) ⬝ᵥ ((Polynomial.aeval A p) *ᵥ (Q *ᵥ e₀)) =
      star e₀ ⬝ᵥ ((Polynomial.aeval T p) *ᵥ e₀) := by
  intro e₀
  have hQ : Qᴴ * Q = 1 := (Matrix.isArnoldiDecomp_iff.mp hArn).1
  have hmul := congrArg (fun M ↦ M *ᵥ e₀)
    (hArn.aeval_mul_of_eq_zero hh (p.map (algebraMap ℝ 𝕜)))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hmul
  rw [← Polynomial.aeval_map_algebraMap 𝕜 A p, ← Polynomial.aeval_map_algebraMap 𝕜 T p, hmul,
    star_isometry_dotProduct hQ]

/-- **Ritz value enclosure** (`[λ_{\min}(A), λ_{\max}(A)]`) via Poincaré separation for any
Hermitian `r`-step Arnoldi/Lanczos decomposition (`r ≥ 1`). -/
theorem isArnoldiDecomp_golubWelschNode_enclosure {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {r : ℕ} (hr : 1 ≤ r) {Q : Matrix n (Fin r) 𝕜} {T : Matrix (Fin r) (Fin r) 𝕜} {h_sub : 𝕜}
    {q_next : EuclideanSpace 𝕜 n} (hArn : A.IsArnoldiDecomp Q T h_sub q_next) (j : Fin r) :
    have hcard : 0 < Fintype.card n := by
      have hQ : Qᴴ * Q = 1 := (Matrix.isArnoldiDecomp_iff.mp hArn).1
      have hInt := Matrix.Interlaces.conjTranspose_mul_mul hA hQ
      have := hInt.card_le; rw [Fintype.card_fin] at this; omega
    hA.eigenvaluesInc ⟨0, hcard⟩ ≤ golubWelschNode (isHermitian_of_isArnoldiDecomp hA hArn) j ∧
      golubWelschNode (isHermitian_of_isArnoldiDecomp hA hArn) j ≤
        hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt hcard zero_lt_one⟩ := by
  have hQ : Qᴴ * Q = 1 := (Matrix.isArnoldiDecomp_iff.mp hArn).1
  have hInt := Matrix.Interlaces.conjTranspose_mul_mul hA hQ
  have hcard : 0 < Fintype.card n := by
    have := hInt.card_le; rw [Fintype.card_fin] at this; omega
  have _ : NeZero (Fintype.card n) := ⟨Nat.ne_of_gt hcard⟩
  have hT_congr := Matrix.IsHermitian.eigenvaluesInc_congr hArn.conjTranspose_mul_mul
    (Matrix.isHermitian_conjTranspose_mul_mul Q hA) (isHermitian_of_isArnoldiDecomp hA hArn)
  let j' : Fin (Fintype.card (Fin r)) := Fin.cast (Fintype.card_fin r).symm j
  rw [golubWelschNode_def, ← congrFun hT_congr j']
  refine ⟨(hA.eigenvaluesInc_mono (Fin.zero_le _)).trans (hInt.le_eigenvaluesInc j'),
    (hInt.eigenvaluesInc_le j').trans (hA.eigenvaluesInc_mono ?_)⟩
  rw [Fin.le_def]; dsimp only
  have := j'.2; have := hInt.card_le; omega

/-- **General Hermitian Golub--Welsch quadrature theorem**: for any `r`-step (`r ≥ 1`) Arnoldi
decomposition of Hermitian `A` and `p ∈ ℝ[X]` with `deg(p) ≤ 2 * r - 1` (or arbitrary `p` when
`h_sub = 0`), `Re ((Q e₀)^* p(A) (Q e₀)) = ∑_{j < r} a_j p(θ_j)`. -/
theorem isArnoldiDecomp_golubWelsch_exact {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {r : ℕ} (hr : 1 ≤ r) {Q : Matrix n (Fin r) 𝕜} {T : Matrix (Fin r) (Fin r) 𝕜} {h_sub : 𝕜}
    {q_next : EuclideanSpace 𝕜 n} (hArn : A.IsArnoldiDecomp Q T h_sub q_next) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * r - 1 ∨ h_sub = 0) :
    let hT := isHermitian_of_isArnoldiDecomp hA hArn
    let v₁_vec := Q *ᵥ Pi.single ⟨0, hr⟩ 1
    RCLike.re (star v₁_vec ⬝ᵥ ((Polynomial.aeval A p) *ᵥ v₁_vec)) =
      ∑ j : Fin r, golubWelschWeight hT hr j * p.eval (golubWelschNode hT j) := by
  intro hT v₁_vec
  have heq : star v₁_vec ⬝ᵥ ((Polynomial.aeval A p) *ᵥ v₁_vec) =
      star (Pi.single ⟨0, hr⟩ 1) ⬝ᵥ ((Polynomial.aeval T p) *ᵥ Pi.single ⟨0, hr⟩ 1) :=
    hp.elim (isArnoldiDecomp_aeval_quadForm_eq_of_natDegree_le hA hr hArn)
      (fun hh ↦ isArnoldiDecomp_aeval_quadForm_eq_of_eq_zero hr hArn hh p)
  rw [heq, golubWelsch_quadForm_aeval_eq_sum hT hr p, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _

/-! #### Constructive `m`-Step Lanczos Quadrature and Sampled DOS -/

/-- Effective step count `min m (finrank (krylovSubmodule A.toEuclideanLin v₁))` of constructive
`m`-step Lanczos iteration, capturing invariant-subspace termination when `β = 0`. -/
def lanczosEffSteps (A : Matrix n n 𝕜) (v₁ : EuclideanSpace 𝕜 n) (m : ℕ) : ℕ :=
  min m (Module.finrank 𝕜 (Module.End.krylovSubmodule A.toEuclideanLin v₁))

/-- Definitional expansion of `lanczosEffSteps`. -/
theorem lanczosEffSteps_def (A : Matrix n n 𝕜) (v₁ : EuclideanSpace 𝕜 n) (m : ℕ) :
    lanczosEffSteps A v₁ m =
      min m (Module.finrank 𝕜 (Module.End.krylovSubmodule A.toEuclideanLin v₁)) := by rfl

/-- `lanczosEffSteps A v₁ m ≤ m`. -/
theorem lanczosEffSteps_le_steps (A : Matrix n n 𝕜) (v₁ : EuclideanSpace 𝕜 n) (m : ℕ) :
    lanczosEffSteps A v₁ m ≤ m := Nat.min_le_left _ _

/-- `lanczosEffSteps A v₁ m ≤ finrank (krylovSubmodule A.toEuclideanLin v₁)`. -/
theorem lanczosEffSteps_le_finrank (A : Matrix n n 𝕜) (v₁ : EuclideanSpace 𝕜 n) (m : ℕ) :
    lanczosEffSteps A v₁ m ≤
      Module.finrank 𝕜 (Module.End.krylovSubmodule A.toEuclideanLin v₁) := Nat.min_le_right _ _

/-- For any nonzero starting vector (`‖v₁‖ = 1`) and `m ≥ 1`, `1 ≤ lanczosEffSteps A v₁ m`. -/
theorem one_le_lanczosEffSteps {A : Matrix n n 𝕜} {v₁ : EuclideanSpace 𝕜 n} (hv₁ : ‖v₁‖ = 1)
    {m : ℕ} (hm : 1 ≤ m) : 1 ≤ lanczosEffSteps A v₁ m := by
  have hv_ne : v₁ ≠ 0 := fun h0 ↦ by simp [h0] at hv₁
  have hmem : v₁ ∈ Module.End.krylovSubmodule A.toEuclideanLin v₁ :=
    Module.End.mem_krylovSubmodule_self _ _
  have hnt : Nontrivial (Module.End.krylovSubmodule A.toEuclideanLin v₁) :=
    ⟨⟨v₁, hmem⟩, 0, fun h ↦ hv_ne (congrArg Subtype.val h)⟩
  exact le_min hm (Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos.ne'))

/-- Constructive `m`-step Lanczos Ritz values `θ_j` of `(A, v₁)`. -/
def lanczosRitzValue {A : Matrix n n 𝕜} (hA : A.IsHermitian) (v₁ : EuclideanSpace 𝕜 n) (m : ℕ) :
    Fin (lanczosEffSteps A v₁ m) → ℝ :=
  golubWelschNode (isHermitian_arnoldiH hA (lanczosEffSteps_le_finrank A v₁ m))

/-- Definitional expansion of `lanczosRitzValue`. -/
theorem lanczosRitzValue_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) (v₁ : EuclideanSpace 𝕜 n)
    (m : ℕ) :
    lanczosRitzValue hA v₁ m =
      golubWelschNode (isHermitian_arnoldiH hA (lanczosEffSteps_le_finrank A v₁ m)) := by rfl

/-- Constructive `m`-step Lanczos Golub--Welsch quadrature weights `a_j` of `(A, v₁)` (`‖v₁‖ = 1`,
`m ≥ 1`). -/
def lanczosQuadWeight {A : Matrix n n 𝕜} (hA : A.IsHermitian) {v₁ : EuclideanSpace 𝕜 n}
    (hv₁ : ‖v₁‖ = 1) {m : ℕ} (hm : 1 ≤ m) : Fin (lanczosEffSteps A v₁ m) → ℝ :=
  golubWelschWeight (isHermitian_arnoldiH hA (lanczosEffSteps_le_finrank A v₁ m))
    (one_le_lanczosEffSteps hv₁ hm)

/-- Definitional expansion of `lanczosQuadWeight`. -/
theorem lanczosQuadWeight_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) {v₁ : EuclideanSpace 𝕜 n}
    (hv₁ : ‖v₁‖ = 1) {m : ℕ} (hm : 1 ≤ m) :
    lanczosQuadWeight hA hv₁ hm =
      golubWelschWeight (isHermitian_arnoldiH hA (lanczosEffSteps_le_finrank A v₁ m))
        (one_le_lanczosEffSteps hv₁ hm) := by rfl

/-- Nonnegativity of `lanczosQuadWeight`. -/
theorem lanczosQuadWeight_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian) {v₁ : EuclideanSpace 𝕜 n}
    (hv₁ : ‖v₁‖ = 1) {m : ℕ} (hm : 1 ≤ m) (j : Fin (lanczosEffSteps A v₁ m)) :
    0 ≤ lanczosQuadWeight hA hv₁ hm j :=
  golubWelschWeight_nonneg _ _ j

/-- Unit normalization `∑_j lanczosQuadWeight hA hv₁ hm j = 1`. -/
@[simp, grind =] theorem sum_lanczosQuadWeight {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v₁ : EuclideanSpace 𝕜 n} (hv₁ : ‖v₁‖ = 1) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j : Fin (lanczosEffSteps A v₁ m), lanczosQuadWeight hA hv₁ hm j = 1 :=
  sum_golubWelschWeight _ _

/-- Every constructive Lanczos Ritz value lies in `[λ_{\min}(A), λ_{\max}(A)]`. -/
theorem lanczosRitzValue_enclosure [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v₁ : EuclideanSpace 𝕜 n} (hv₁ : ‖v₁‖ = 1) {m : ℕ} (hm : 1 ≤ m)
    (j : Fin (lanczosEffSteps A v₁ m)) :
    hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤ lanczosRitzValue hA v₁ m j ∧
      lanczosRitzValue hA v₁ m j ≤
        hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ := by
  have hr := one_le_lanczosEffSteps (A := A) hv₁ hm
  have hdim := finrank_krylovSubspace_eq_of_le_finrank_krylovSubmodule A v₁
    (lanczosEffSteps_le_finrank A v₁ m)
  have hArn := Matrix.isArnoldiDecomp_arnoldi hr hdim
  exact isArnoldiDecomp_golubWelschNode_enclosure hA hr hArn j

/-- Constructive `m`-step Lanczos approximate DOS measure `∑_j a_j δ_{θ_j}` on `ℝ`. -/
def lanczosApproxDOS {A : Matrix n n 𝕜} (hA : A.IsHermitian) {v₁ : EuclideanSpace 𝕜 n}
    (hv₁ : ‖v₁‖ = 1) {m : ℕ} (hm : 1 ≤ m) : MeasureTheory.Measure ℝ :=
  ∑ j : Fin (lanczosEffSteps A v₁ m),
    ENNReal.ofReal (lanczosQuadWeight hA hv₁ hm j) •
      MeasureTheory.Measure.dirac (lanczosRitzValue hA v₁ m j)

/-- Definitional expansion of `lanczosApproxDOS`. -/
theorem lanczosApproxDOS_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) {v₁ : EuclideanSpace 𝕜 n}
    (hv₁ : ‖v₁‖ = 1) {m : ℕ} (hm : 1 ≤ m) :
    lanczosApproxDOS hA hv₁ hm =
      ∑ j : Fin (lanczosEffSteps A v₁ m),
        ENNReal.ofReal (lanczosQuadWeight hA hv₁ hm j) •
          MeasureTheory.Measure.dirac (lanczosRitzValue hA v₁ m j) := by rfl

/-- `lanczosApproxDOS hA hv₁ hm` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_lanczosApproxDOS {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v₁ : EuclideanSpace 𝕜 n} (hv₁ : ‖v₁‖ = 1) {m : ℕ} (hm : 1 ≤ m) :
    MeasureTheory.IsProbabilityMeasure (lanczosApproxDOS hA hv₁ hm) := by
  refine ⟨?_⟩
  rw [lanczosApproxDOS_def, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ lanczosQuadWeight_nonneg hA hv₁ hm j),
    sum_lanczosQuadWeight, ENNReal.ofReal_one]

/-- Pairing `∫ t, g t ∂(lanczosApproxDOS hA hv₁ hm)` of `g : ℝ → ℝ` against the `m`-step Lanczos
approximate DOS measure. -/
def lanczosApproxDOSPairing {A : Matrix n n 𝕜} (hA : A.IsHermitian) {v₁ : EuclideanSpace 𝕜 n}
    (hv₁ : ‖v₁‖ = 1) {m : ℕ} (hm : 1 ≤ m) (g : ℝ → ℝ) : ℝ :=
  ∫ t, g t ∂(lanczosApproxDOS hA hv₁ hm)

/-- Definitional expansion of `lanczosApproxDOSPairing`. -/
theorem lanczosApproxDOSPairing_def {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v₁ : EuclideanSpace 𝕜 n} (hv₁ : ‖v₁‖ = 1) {m : ℕ} (hm : 1 ≤ m) (g : ℝ → ℝ) :
    lanczosApproxDOSPairing hA hv₁ hm g = ∫ t, g t ∂(lanczosApproxDOS hA hv₁ hm) := by rfl

/-- Finite quadrature sum formula `∑_j a_j g(θ_j)` for `lanczosApproxDOSPairing`. -/
@[simp, grind =] theorem lanczosApproxDOSPairing_eq_sum {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v₁ : EuclideanSpace 𝕜 n} (hv₁ : ‖v₁‖ = 1) {m : ℕ} (hm : 1 ≤ m) (g : ℝ → ℝ) :
    lanczosApproxDOSPairing hA hv₁ hm g =
      ∑ j : Fin (lanczosEffSteps A v₁ m),
        lanczosQuadWeight hA hv₁ hm j * g (lanczosRitzValue hA v₁ m j) := by
  rw [lanczosApproxDOSPairing_def, lanczosApproxDOS_def, MeasureTheory.integral_finsetSum_measure
    (fun j _ ↦ (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (lanczosQuadWeight_nonneg hA hv₁ hm j)]

/-- Multi-sample averaged Lanczos approximate DOS measure `s⁻¹ • ∑_k lanczosApproxDOS` over `s`
unit probe vectors. -/
def lanczosSampledDOS {A : Matrix n n 𝕜} (hA : A.IsHermitian) {s : ℕ}
    {v : Fin s → EuclideanSpace 𝕜 n} (hv : ∀ k, ‖v k‖ = 1) {m : ℕ} (hm : 1 ≤ m) :
    MeasureTheory.Measure ℝ :=
  (s : ENNReal)⁻¹ • ∑ k : Fin s, lanczosApproxDOS hA (hv k) hm

/-- Definitional expansion of `lanczosSampledDOS`. -/
theorem lanczosSampledDOS_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) {s : ℕ}
    {v : Fin s → EuclideanSpace 𝕜 n} (hv : ∀ k, ‖v k‖ = 1) {m : ℕ} (hm : 1 ≤ m) :
    lanczosSampledDOS hA hv hm =
      (s : ENNReal)⁻¹ • ∑ k : Fin s, lanczosApproxDOS hA (hv k) hm := by rfl

/-- Integral of any `g : ℝ → ℝ` against `lanczosSampledDOS` equals the sample average of
`lanczosApproxDOSPairing`. -/
theorem integral_lanczosSampledDOS {A : Matrix n n 𝕜} (hA : A.IsHermitian) {s : ℕ}
    {v : Fin s → EuclideanSpace 𝕜 n} (hv : ∀ k, ‖v k‖ = 1) {m : ℕ} (hm : 1 ≤ m) (g : ℝ → ℝ) :
    ∫ t, g t ∂(lanczosSampledDOS hA hv hm) =
      (s : ℝ)⁻¹ * ∑ k : Fin s, lanczosApproxDOSPairing hA (hv k) hm g := by
  have hint_single : ∀ k : Fin s, Integrable g (lanczosApproxDOS hA (hv k) hm) := fun k ↦ by
    rw [lanczosApproxDOS_def]
    exact integrable_finsetSum_measure.mpr fun j _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [lanczosSampledDOS_def, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_finsetSum_measure (fun k _ ↦ hint_single k), ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  rfl

/-- **Constructive `m`-step Lanczos polynomial exactness**: for every `m ≥ 1` and every real
polynomial `p ∈ ℝ[X]` with `deg(p) ≤ 2 * m - 1` (covering both continuation `r = m` and early
invariant-subspace termination `r < m`), `lanczosApproxDOSPairing` evaluates `Re ⟪v₁, p(A) v₁⟫`
exactly. -/
theorem lanczosApproxDOSPairing_eval_poly_eq {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v₁ : EuclideanSpace 𝕜 n} (hv₁ : ‖v₁‖ = 1) {m : ℕ} (hm : 1 ≤ m) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * m - 1) :
    lanczosApproxDOSPairing hA hv₁ hm (fun t ↦ p.eval t) =
      RCLike.re ⟪v₁, (Polynomial.aeval A p).toEuclideanLin v₁⟫_𝕜 := by
  let d := Module.finrank 𝕜 (Module.End.krylovSubmodule A.toEuclideanLin v₁)
  let r := lanczosEffSteps A v₁ m
  have hr : 1 ≤ r := one_le_lanczosEffSteps hv₁ hm
  have hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v₁ r) = r :=
    finrank_krylovSubspace_eq_of_le_finrank_krylovSubmodule A v₁
      (lanczosEffSteps_le_finrank A v₁ m)
  have hArn := Matrix.isArnoldiDecomp_arnoldi hr hdim
  have hQe₀ : Matrix.arnoldiQ A v₁ r *ᵥ Pi.single ⟨0, hr⟩ (1 : 𝕜) = v₁.ofLp := by
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.arnoldiQ_apply, Fin.val_mk,
      Matrix.arnoldiVec_zero, hv₁, RCLike.ofReal_one, inv_one, one_smul]
  have hinner : RCLike.re ⟪v₁, (Polynomial.aeval A p).toEuclideanLin v₁⟫_𝕜 =
      RCLike.re (star (Matrix.arnoldiQ A v₁ r *ᵥ Pi.single ⟨0, hr⟩ 1) ⬝ᵥ
        ((Polynomial.aeval A p) *ᵥ (Matrix.arnoldiQ A v₁ r *ᵥ Pi.single ⟨0, hr⟩ 1))) := by
    rw [hQe₀]
    congr 1
    simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
      ← RCLike.star_def, dotProduct, Pi.star_apply, mul_comm]
  have hor : p.natDegree ≤ 2 * r - 1 ∨ (Matrix.arnoldiSubdiag A v₁ (r - 1) : 𝕜) = 0 := by
    by_cases hmd : m ≤ d
    · left
      have hrm : r = m := Nat.min_eq_left hmd
      omega
    · right
      have hrd : r = d := Nat.min_eq_right (Nat.le_of_not_ge hmd)
      have hKd : Module.End.krylovSubspace A.toEuclideanLin v₁ d =
          Module.End.krylovSubmodule A.toEuclideanLin v₁ :=
        Module.End.krylovSubspace_finrank_eq_krylovSubmodule _ _
      have hstab : Module.End.krylovSubspace A.toEuclideanLin v₁ (r + 1) =
          Module.End.krylovSubspace A.toEuclideanLin v₁ r := by
        rw [hrd]
        refine le_antisymm ?_
          (Module.End.krylovSubspace_mono A.toEuclideanLin v₁ (Nat.le_succ d))
        rw [hKd, Module.End.krylovSubspace_def, Submodule.span_le]
        rintro _ ⟨j, -, rfl⟩
        exact Module.End.pow_apply_mem_krylovSubmodule _ _ j
      have hsub0 := (Matrix.krylovSubspace_succ_eq_self_iff_arnoldiSubdiag_eq_zero hr hdim).mp hstab
      simp [hsub0]
  rw [hinner, isArnoldiDecomp_golubWelsch_exact hA hr hArn hor, lanczosApproxDOSPairing_eq_sum]
  rfl

/-! #### Pointwise $\ell^1$ Chebyshev Tail Inequality and Theorem 4.1 Error Bound -/

private lemma abs_sub_chebyshevTruncated_le_tsum_tail {ρ M : ℝ} (hρ : 1 < ρ) {g : ℝ → ℝ}
    {G : ℂ → ℂ} (hG_diff : DifferentiableOn ℂ G (Complex.bernsteinEllipse ρ))
    (hG_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, G (t : ℂ) = (g t : ℂ))
    (hG_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖G w‖ ≤ M) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |g t - (chebyshevTruncated g (N - 1)).eval t| ≤
      2 * ρ ^ 2 * M / ((ρ ^ 2 - 1) * ρ ^ N) := by
  obtain ⟨gc, hgc, hGgc⟩ := continuousMap_of_differentiableOn_bernsteinEllipse hρ hG_diff hG_ext
  have hcoeff_eq : ∀ i : ℕ,
      chebyshevCoeff (fun s ↦ gc (Set.projIcc (-1) 1 (by norm_num) s)) i = chebyshevCoeff g i :=
    fun i ↦ chebyshevCoeff_congr_Icc
      (fun s hs ↦ by rw [Set.projIcc_of_mem (by norm_num) hs, hgc s hs]) i
  have hsum_map := (hasSum_chebyshevCoeff hρ gc hG_diff hGgc).map
    (ContinuousMap.evalCLM ℝ (⟨t, ht⟩ : Set.Icc (-1 : ℝ) 1))
    (ContinuousMap.evalCLM ℝ (⟨t, ht⟩ : Set.Icc (-1 : ℝ) 1)).continuous
  have hsum_pt : HasSum (fun i : ℕ ↦ chebyshevCoeff g i * (Polynomial.Chebyshev.T ℝ i).eval t)
      (g t) := by
    rw [hgc t ht]
    refine hsum_map.congr_fun fun i ↦ ?_
    rw [Function.comp_apply, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, hcoeff_eq i]
  have htail := (hasSum_nat_add_iff' N).mpr hsum_pt
  have hpart : ∑ i ∈ Finset.range N, chebyshevCoeff g i * (Polynomial.Chebyshev.T ℝ i).eval t =
      (chebyshevTruncated g (N - 1)).eval t := by
    rw [eval_chebyshevTruncated, Nat.sub_add_cancel hN]
  rw [hpart] at htail
  have hmaj : Summable (fun k : ℕ ↦ |chebyshevCoeff g (k + N)|) :=
    summable_abs_chebyshevCoeff_add hρ hG_diff hG_ext hG_bound N
  have hterm_le : ∀ k : ℕ,
      |chebyshevCoeff g (k + N) * (Polynomial.Chebyshev.T ℝ (k + N)).eval t| ≤
        |chebyshevCoeff g (k + N)| := fun k ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Polynomial.Chebyshev.abs_eval_T_real_le_one (k + N) (abs_le.mpr ht))
  have hsumm_abs : Summable (fun k : ℕ ↦
      |chebyshevCoeff g (k + N) * (Polynomial.Chebyshev.T ℝ (k + N)).eval t|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hmaj
  have hsumm_signed : Summable (fun k : ℕ ↦
      chebyshevCoeff g (k + N) * (Polynomial.Chebyshev.T ℝ (k + N)).eval t) :=
    htail.summable
  rw [← htail.tsum_eq]
  have hnorm_le := norm_tsum_le_tsum_norm hsumm_signed.norm
  simp only [Real.norm_eq_abs] at hnorm_le
  exact hnorm_le.trans ((hsumm_abs.tsum_le_tsum hterm_le hmaj).trans
    (tsum_abs_chebyshevCoeff_add_le hρ hG_diff hG_ext hG_bound hN))

/-- **Stieltjes--Lanczos quadrature Bernstein-ellipse error bound**: for any Hermitian `A` on
`[Nonempty n]` with spectrum in `[-1, 1]` and unit vector `v₁`, the `m`-step Lanczos quadrature
approximates the Stieltjes integral `∫ g dμ_{v₁}` within `4 ρ² M / ((ρ² - 1) ρ^{2m})`. -/
theorem abs_integral_stieltjesMeasure_sub_lanczosApproxDOSPairing_le [Nonempty n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hspec : ∀ i : Fin (Fintype.card n), hA.eigenvaluesInc i ∈ Set.Icc (-1 : ℝ) 1)
    {u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n} (hu : Orthonormal 𝕜 u)
    (heig : ∀ i, A.toEuclideanLin (u i) = (hA.eigenvaluesInc i : 𝕜) • u i)
    {v₁ : EuclideanSpace 𝕜 n} (hv₁ : ‖v₁‖ = 1) {m : ℕ} (hm : 1 ≤ m)
    {ρ M : ℝ} (hρ : 1 < ρ) {g : ℝ → ℝ} {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G (Complex.bernsteinEllipse ρ))
    (hG_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, G (t : ℂ) = (g t : ℂ))
    (hG_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖G w‖ ≤ M) :
    |(∫ t, g t ∂(stieltjesMeasure hA u v₁)) - lanczosApproxDOSPairing hA hv₁ hm g| ≤
      4 * ρ ^ 2 * M / ((ρ ^ 2 - 1) * ρ ^ (2 * m)) := by
  let p : ℝ[X] := chebyshevTruncated g (2 * m - 1)
  let E : ℝ := 2 * ρ ^ 2 * M / ((ρ ^ 2 - 1) * ρ ^ (2 * m))
  have hpt : ∀ {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 → |g t - p.eval t| ≤ E := fun ht ↦
    abs_sub_chebyshevTruncated_le_tsum_tail hρ hG_diff hG_ext hG_bound (by omega : 1 ≤ 2 * m) ht
  have hexact : ∫ t, p.eval t ∂(stieltjesMeasure hA u v₁) =
      lanczosApproxDOSPairing hA hv₁ hm (fun t ↦ p.eval t) := by
    rw [← re_inner_aeval_eq_integral_stieltjesMeasure hA hu heig v₁ p,
      lanczosApproxDOSPairing_eval_poly_eq hA hv₁ hm (natDegree_chebyshevTruncated_le g _)]
  have hbd1 : |(∫ t, g t ∂(stieltjesMeasure hA u v₁)) -
      ∫ t, p.eval t ∂(stieltjesMeasure hA u v₁)| ≤ E := by
    rw [integral_stieltjesMeasure, integral_stieltjesMeasure, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin (Fintype.card n),
            (‖⟪u i, v₁⟫_𝕜‖ ^ 2 * g (hA.eigenvaluesInc i) -
              ‖⟪u i, v₁⟫_𝕜‖ ^ 2 * p.eval (hA.eigenvaluesInc i))|
        ≤ ∑ i : Fin (Fintype.card n),
            |‖⟪u i, v₁⟫_𝕜‖ ^ 2 * (g (hA.eigenvaluesInc i) - p.eval (hA.eigenvaluesInc i))| := by
          simpa only [← mul_sub] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (Fintype.card n), ‖⟪u i, v₁⟫_𝕜‖ ^ 2 * E := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hpt (hspec i)) (sq_nonneg _)
      _ = E := by
          rw [← Finset.sum_mul, sum_norm_inner_sq_eq_norm_sq hu v₁, hv₁, one_pow, one_mul]
  have hbd2 : |lanczosApproxDOSPairing hA hv₁ hm (fun t ↦ p.eval t) -
      lanczosApproxDOSPairing hA hv₁ hm g| ≤ E := by
    rw [lanczosApproxDOSPairing_eq_sum, lanczosApproxDOSPairing_eq_sum, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin (lanczosEffSteps A v₁ m),
            (lanczosQuadWeight hA hv₁ hm j * p.eval (lanczosRitzValue hA v₁ m j) -
              lanczosQuadWeight hA hv₁ hm j * g (lanczosRitzValue hA v₁ m j))|
        ≤ ∑ j : Fin (lanczosEffSteps A v₁ m),
            |lanczosQuadWeight hA hv₁ hm j *
              (p.eval (lanczosRitzValue hA v₁ m j) - g (lanczosRitzValue hA v₁ m j))| := by
          simpa only [← mul_sub] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (lanczosEffSteps A v₁ m), lanczosQuadWeight hA hv₁ hm j * E := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          obtain ⟨hlo, hhi⟩ := lanczosRitzValue_enclosure hA hv₁ hm j
          have hmem : lanczosRitzValue hA v₁ m j ∈ Set.Icc (-1 : ℝ) 1 :=
            ⟨(hspec ⟨0, Fintype.card_pos⟩).1.trans hlo,
              hhi.trans (hspec ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩).2⟩
          rw [abs_mul, abs_of_nonneg (lanczosQuadWeight_nonneg hA hv₁ hm j), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hpt hmem) (lanczosQuadWeight_nonneg hA hv₁ hm j)
      _ = E := by rw [← Finset.sum_mul, sum_lanczosQuadWeight, one_mul]
  calc |(∫ t, g t ∂(stieltjesMeasure hA u v₁)) - lanczosApproxDOSPairing hA hv₁ hm g|
      ≤ |(∫ t, g t ∂(stieltjesMeasure hA u v₁)) - ∫ t, p.eval t ∂(stieltjesMeasure hA u v₁)| +
          |lanczosApproxDOSPairing hA hv₁ hm (fun t ↦ p.eval t) -
            lanczosApproxDOSPairing hA hv₁ hm g| := by
        rw [← hexact]; exact abs_sub_le _ _ _
    _ ≤ E + E := add_le_add hbd1 hbd2
    _ = 4 * ρ ^ 2 * M / ((ρ ^ 2 - 1) * ρ ^ (2 * m)) := by dsimp only [E]; ring

/-- **Lanczos DOS approximation error bound over `[RCLike 𝕜]`**: for Hermitian `A` with spectrum in
`[-1, 1]` and an equal-weight unit starting vector `v₁`, the `m`-step Lanczos DOS pairing error on
any function extending boundedly to `Complex.bernsteinEllipse ρ` (`ρ > 1`) is at most
`4 ρ² M / ((ρ² - 1) ρ^{2m})`. -/
theorem abs_pencilDOSPairing_sub_lanczosApproxDOSPairing_le [Nonempty n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hspec : ∀ i : Fin (Fintype.card n), hA.eigenvaluesInc i ∈ Set.Icc (-1 : ℝ) 1)
    {u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n} (hu : Orthonormal 𝕜 u)
    (heig : ∀ i, A.toEuclideanLin (u i) = (hA.eigenvaluesInc i : 𝕜) • u i)
    {v₁ : EuclideanSpace 𝕜 n} (hv₁ : ‖v₁‖ = 1)
    (hw : ∀ i : Fin (Fintype.card n), ‖⟪u i, v₁⟫_𝕜‖ ^ 2 = (Fintype.card n : ℝ)⁻¹)
    {m : ℕ} (hm : 1 ≤ m) {ρ M : ℝ} (hρ : 1 < ρ) {g : ℝ → ℝ} {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G (Complex.bernsteinEllipse ρ))
    (hG_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, G (t : ℂ) = (g t : ℂ))
    (hG_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖G w‖ ≤ M) :
    |pencilDOSPairing hA Matrix.PosDef.one g - lanczosApproxDOSPairing hA hv₁ hm g| ≤
      4 * ρ ^ 2 * M / ((ρ ^ 2 - 1) * ρ ^ (2 * m)) := by
  rw [pencilDOSPairing_def, ← stieltjesMeasure_eq_pencilDOS_of_equal_weights hA hw]
  exact abs_integral_stieltjesMeasure_sub_lanczosApproxDOSPairing_le hA hspec hu heig hv₁ hm hρ
    hG_diff hG_ext hG_bound

/-- **Complex-matrix specialization (`A : Matrix n n ℂ`)** of the Lanczos DOS $O(\rho^{-2m})$
Bernstein-ellipse error bound. -/
theorem abs_pencilDOSPairing_sub_lanczosApproxDOSPairing_complex_le [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hspec : ∀ i : Fin (Fintype.card n), hA.eigenvaluesInc i ∈ Set.Icc (-1 : ℝ) 1)
    {u : Fin (Fintype.card n) → EuclideanSpace ℂ n} (hu : Orthonormal ℂ u)
    (heig : ∀ i, A.toEuclideanLin (u i) = (hA.eigenvaluesInc i : ℂ) • u i)
    {v₁ : EuclideanSpace ℂ n} (hv₁ : ‖v₁‖ = 1)
    (hw : ∀ i : Fin (Fintype.card n), ‖⟪u i, v₁⟫_ℂ‖ ^ 2 = (Fintype.card n : ℝ)⁻¹)
    {m : ℕ} (hm : 1 ≤ m) {ρ M : ℝ} (hρ : 1 < ρ) {g : ℝ → ℝ} {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G (Complex.bernsteinEllipse ρ))
    (hG_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, G (t : ℂ) = (g t : ℂ))
    (hG_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖G w‖ ≤ M) :
    |pencilDOSPairing hA Matrix.PosDef.one g - lanczosApproxDOSPairing hA hv₁ hm g| ≤
      4 * ρ ^ 2 * M / ((ρ ^ 2 - 1) * ρ ^ (2 * m)) :=
  abs_pencilDOSPairing_sub_lanczosApproxDOSPairing_le hA hspec hu heig hv₁ hw hm hρ hG_diff
    hG_ext hG_bound

end GolubWelschAndError

end Papers.arxiv_1706_06610
