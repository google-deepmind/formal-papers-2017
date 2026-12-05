module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramakrishna Tipireddy, Panos Stinis,
   Alexandre Tartakovsky, "Stochastic basis adaptation and spatial domain decomposition for PDEs
   with random coefficients", arXiv:1709.02488v1, https://arxiv.org/abs/1709.02488. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Karhunen–Loève Random Fields, Hermite Polynomial Chaos, and Quadrature Collocation

This module formalizes under standard Lean axioms the stochastic discretization foundations and
spatial domain decomposition geometry from Section 2 and the opening of Section 3 of Tipireddy,
Stinis, and Tartakovsky, *Stochastic basis adaptation and spatial domain decomposition for PDEs
with random coefficients* (`arXiv:1709.02488v1`):

1. **Standard multivariate Gaussian measure (`stdGaussianPi`)**: the product measure
   $\gamma^d = \bigotimes_{i=1}^d \mathcal{N}(0, 1)$ on $\mathbb{R}^d$, coordinate moments
   $\mathbb{E}[\xi_i] = 0$, $\mathbb{E}[\xi_i \xi_j] = \delta_{ij}$, and integrability of all
   multivariate polynomials and coordinatewise polynomial products.
2. **Fredholm covariance eigenpairs and Karhunen–Loève / log-normal fields
   (`IsCovarianceEigenpair`, `IsL2OrthonormalOn`, `truncatedKLField`, `logNormalKLField`)**:
   strict positivity of eigenvalues of positive-definite kernels, orthogonality of eigenfunctions
   with distinct eigenvalues, exact mean, two-point covariance, and integrated
   $L^2(D \times \Omega)$ energy $\sum_{i=1}^d \lambda_i$ of the truncated KL expansion, and strict
   positivity and exact expectation
   $\exp\bigl(g_0(x) + \frac{1}{2}\sum_{i=1}^d \lambda_i g_i(x)^2\bigr)$
   of the log-normal coefficient field.
3. **Multivariate orthonormal Hermite polynomial chaos (`hermiteChaosPoly`, `hermiteChaosMvPoly`,
   `pcMultiIndexSet`, `pcNonconstIndexSet`, `pcExpansion`)**: identification with
   `TauCeti.gaussianHermitePiBasis`, $L^2(\gamma^d)$ orthonormality, binomial term count
   $N_\xi = \binom{d+p}{p} - 1 = \frac{(d+p)!}{d!\,p!} - 1$, exact mean, Galerkin projection, and
   Parseval variance, linear independence, and equality of the degree-$p$ Hermite span with
   `MvPolynomial.restrictTotalDegree (Fin d) ℝ p`.
4. **Non-intrusive Gaussian quadrature collocation (`IsGaussianExactQuad`, `collocationPCCoeff`,
   `gaussHermite3PiNodes`, `gaussHermite3PiWeights`)**: exact recovery of mean and nonconstant PC
   coefficients under degree-$2p$ exact quadrature, instantiated for every $d \in \mathbb{N}$ by
   the $3^d$-point tensor-product Gauss–Hermite rule of algebraic exactness degree $5$.
5. **Non-overlapping spatial domain decomposition (`IsNonOverlappingDecomp`)**: pairwise disjoint
   partitions $D = \bigcup_{s=1}^{N_D} D_s$, indicator partition of unity, and set-integral
   additivity.

## Main declarations

* `Papers.arxiv_1709_02488.stdGaussianPi`,
  `Papers.arxiv_1709_02488.integral_eval_stdGaussianPi`,
  `Papers.arxiv_1709_02488.integral_eval_mul_eval_stdGaussianPi`,
  `Papers.arxiv_1709_02488.integrable_aeval_mvPolynomial_stdGaussianPi`.
* `Papers.arxiv_1709_02488.IsCovarianceEigenpair`, `Papers.arxiv_1709_02488.IsL2OrthonormalOn`,
  `Papers.arxiv_1709_02488.IsCovarianceEigenpair.pos_of_pos_quadForm`,
  `Papers.arxiv_1709_02488.IsCovarianceEigenpair.orthogonal_of_ne`,
  `Papers.arxiv_1709_02488.truncatedKLField`, `Papers.arxiv_1709_02488.logNormalKLField`,
  `Papers.arxiv_1709_02488.covariance_truncatedKLField`,
  `Papers.arxiv_1709_02488.l2Energy_truncatedKLField`,
  `Papers.arxiv_1709_02488.integral_logNormalKLField`.
* `Papers.arxiv_1709_02488.hermiteChaosPoly`, `Papers.arxiv_1709_02488.hermiteChaosMvPoly`,
  `Papers.arxiv_1709_02488.integral_hermiteChaosPoly_mul`,
  `Papers.arxiv_1709_02488.pcMultiIndexSet`, `Papers.arxiv_1709_02488.pcNonconstIndexSet`,
  `Papers.arxiv_1709_02488.pcNonconstCount`, `Papers.arxiv_1709_02488.one_le_choose_add`,
  `Papers.arxiv_1709_02488.factorial_mul_card_pcNonconstIndexSet_succ`,
  `Papers.arxiv_1709_02488.pcExpansion`, `Papers.arxiv_1709_02488.variance_pcExpansion`,
  `Papers.arxiv_1709_02488.linearIndependent_hermiteChaosPoly`,
  `Papers.arxiv_1709_02488.span_hermiteChaosMvPoly_pcMultiIndexSet`.
* `Papers.arxiv_1709_02488.IsGaussianExactQuad`, `Papers.arxiv_1709_02488.collocationPCCoeff`,
  `Papers.arxiv_1709_02488.collocationPCCoeff_pcExpansion_zero`,
  `Papers.arxiv_1709_02488.collocationPCCoeff_pcExpansion_of_mem`,
  `Papers.arxiv_1709_02488.gaussHermite3PiNodes`,
  `Papers.arxiv_1709_02488.gaussHermite3PiWeights`,
  `Papers.arxiv_1709_02488.isGaussianExactQuad_gaussHermite3Pi`.
* `Papers.arxiv_1709_02488.IsNonOverlappingDecomp`,
  `Papers.arxiv_1709_02488.IsNonOverlappingDecomp.sum_indicator_one`,
  `Papers.arxiv_1709_02488.IsNonOverlappingDecomp.setIntegral_eq_sum`.

## Source correspondence

Corresponds to `JUQ_StochDD_revision_final.tex` (`arXiv:1709.02488v1`), lines 91–147:
* Section 2: Eqs. (1)–(9) (Karhunen–Loève expansion Eqs. (2)–(4), Hermite PC expansion Eqs. (5)–(6),
  and non-intrusive collocation Eqs. (8)–(9)).
* Section 3: Eq. (10) (non-overlapping spatial domain decomposition).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial

namespace Papers.arxiv_1709_02488

/-! ### 1. Standard Multivariate Gaussian Measure and Polynomial Moments -/

/-- The standard multivariate Gaussian probability measure
$\gamma^d = \mathcal{N}(0, 1)^{\otimes d}$ on `Fin d → ℝ`. -/
def stdGaussianPi (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1

/-- Definitional expansion of `stdGaussianPi`. -/
theorem stdGaussianPi_def (d : ℕ) :
    stdGaussianPi d = Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1 := by rfl

/-- `stdGaussianPi d` is a probability measure on `Fin d → ℝ` for every dimension `d : ℕ`. -/
instance instIsProbabilityMeasureStdGaussianPi (d : ℕ) :
    IsProbabilityMeasure (stdGaussianPi d) := by
  rw [stdGaussianPi_def]; infer_instance

/-- Fubini factorization of finite coordinatewise products under `stdGaussianPi d`. -/
theorem integral_fintype_prod_stdGaussianPi {d : ℕ} (f : Fin d → ℝ → ℝ) :
    ∫ ξ, (∏ i : Fin d, f i (ξ i)) ∂stdGaussianPi d =
      ∏ i : Fin d, ∫ t, f i t ∂ProbabilityTheory.gaussianReal 0 1 := by
  rw [stdGaussianPi_def]; exact integral_fintype_prod_eq_prod f

/-- Pointwise coordinate products of univariate Gaussian-integrable functions are integrable under
`stdGaussianPi d`. -/
theorem integrable_fintype_prod_stdGaussianPi {d : ℕ} {f : Fin d → ℝ → ℝ}
    (hf : ∀ i : Fin d, Integrable (f i) (ProbabilityTheory.gaussianReal 0 1)) :
    Integrable (fun ξ : Fin d → ℝ ↦ ∏ i : Fin d, f i (ξ i)) (stdGaussianPi d) := by
  rw [stdGaussianPi_def]; exact Integrable.fintype_prod hf

/-- Every multivariate coordinate monomial `ξ ↦ ∏ i, ξ i ^ α i` is integrable under
`stdGaussianPi d`. -/
theorem integrable_prod_pow_stdGaussianPi {d : ℕ} (α : Fin d → ℕ) :
    Integrable (fun ξ : Fin d → ℝ ↦ ∏ i : Fin d, ξ i ^ α i) (stdGaussianPi d) :=
  integrable_fintype_prod_stdGaussianPi fun i ↦ TauCeti.integrable_pow_gaussianReal 0 1 (α i)

private lemma aeval_mvPolynomial_eq_sum_support {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (ξ : Fin d → ℝ) :
    MvPolynomial.aeval ξ P = ∑ α ∈ P.support, P.coeff α * ∏ i : Fin d, ξ i ^ α i := by
  conv_lhs => rw [← P.support_sum_monomial_coeff]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]

/-- Every real multivariate polynomial `P : MvPolynomial (Fin d) ℝ` is integrable with respect to
`stdGaussianPi d`. -/
theorem integrable_aeval_mvPolynomial_stdGaussianPi {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Integrable (fun ξ : Fin d → ℝ ↦ MvPolynomial.aeval ξ P) (stdGaussianPi d) := by
  simp_rw [aeval_mvPolynomial_eq_sum_support P]
  exact integrable_finsetSum P.support fun α _ ↦
    (integrable_prod_pow_stdGaussianPi (fun i ↦ α i)).const_mul (P.coeff α)

/-- Every real multivariate polynomial belongs to `L²(stdGaussianPi d)`. -/
theorem memLp_two_aeval_mvPolynomial_stdGaussianPi {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    MemLp (fun ξ : Fin d → ℝ ↦ MvPolynomial.aeval ξ P) 2 (stdGaussianPi d) := by
  rw [memLp_two_iff_integrable_sq
    (integrable_aeval_mvPolynomial_stdGaussianPi P).aestronglyMeasurable]
  simpa only [← map_pow] using integrable_aeval_mvPolynomial_stdGaussianPi (P ^ 2)

/-- Every finite coordinatewise product of real univariate polynomials is integrable with respect to
`stdGaussianPi d`. -/
theorem integrable_prod_aeval_polynomial_stdGaussianPi {d : ℕ} (q : Fin d → Polynomial ℝ) :
    Integrable (fun ξ : Fin d → ℝ ↦ ∏ i : Fin d, Polynomial.aeval (ξ i) (q i))
      (stdGaussianPi d) := by
  refine integrable_fintype_prod_stdGaussianPi (f := fun i t ↦ Polynomial.aeval t (q i)) fun i ↦ ?_
  simpa using (TauCeti.memLp_two_eval_gaussianReal 0 1 (q i)).integrable one_le_two

/-- Every coordinate projection `ξ ↦ ξ i` is integrable under `stdGaussianPi d`. -/
theorem integrable_eval_stdGaussianPi {d : ℕ} (i : Fin d) :
    Integrable (fun ξ : Fin d → ℝ ↦ ξ i) (stdGaussianPi d) := by
  simpa using integrable_aeval_mvPolynomial_stdGaussianPi (MvPolynomial.X i)

/-- Every pairwise product of coordinates `ξ ↦ ξ i * ξ j` is integrable under `stdGaussianPi d`. -/
theorem integrable_eval_mul_eval_stdGaussianPi {d : ℕ} (i j : Fin d) :
    Integrable (fun ξ : Fin d → ℝ ↦ ξ i * ξ j) (stdGaussianPi d) :=
  (integrable_aeval_mvPolynomial_stdGaussianPi
    (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin d) ℝ)).congr
    (ae_of_all _ fun ξ ↦ by dsimp only; rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X])

/-- Every coordinate `ξ i` has zero mean under `stdGaussianPi d`. -/
@[simp]
theorem integral_eval_stdGaussianPi {d : ℕ} (i : Fin d) :
    ∫ ξ, ξ i ∂stdGaussianPi d = 0 := by
  have heq : (fun ξ : Fin d → ℝ ↦ ξ i) =
      fun ξ ↦ ∏ j : Fin d, (fun t ↦ if j = i then t else 1) (ξ j) := by
    ext ξ
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [heq, integral_fintype_prod_stdGaussianPi (fun j t ↦ if j = i then t else 1)]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp [ProbabilityTheory.integral_id_gaussianReal])

/-- Coordinates of `stdGaussianPi d` are uncorrelated with unit variance:
`∫ ξ, ξ i * ξ j ∂stdGaussianPi d = if i = j then 1 else 0`. -/
theorem integral_eval_mul_eval_stdGaussianPi {d : ℕ} (i j : Fin d) :
    ∫ ξ, ξ i * ξ j ∂stdGaussianPi d = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have heq : (fun ξ : Fin d → ℝ ↦ ξ i * ξ i) =
        fun ξ ↦ ∏ k : Fin d, (fun t ↦ if k = i then t ^ 2 else 1) (ξ k) := by
      ext ξ
      rw [Finset.prod_eq_single i]
      · simp [sq]
      · intro k _ hki; simp [hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [heq, integral_fintype_prod_stdGaussianPi (fun k t ↦ if k = i then t ^ 2 else 1)]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    split_ifs with hki
    · simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    · simp
  · rw [ite_eq_right hij]
    have heq : (fun ξ : Fin d → ℝ ↦ ξ i * ξ j) =
        fun ξ ↦ ∏ k : Fin d, (fun t ↦ if k = i ∨ k = j then t else 1) (ξ k) := by
      ext ξ
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
          (if k = i ∨ k = j then ξ k else 1) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hki, hkj]
      rw [hrest, mul_one]; simp
    rw [heq, integral_fintype_prod_stdGaussianPi (fun k t ↦ if k = i ∨ k = j then t else 1)]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [ProbabilityTheory.integral_id_gaussianReal])

/-! ### 2. Fredholm Covariance Eigenproblem and Truncated KL / Log-Normal Fields -/

/-- `(lam, g)` is a Fredholm covariance eigenpair of kernel `C_g` on domain `D` with respect to `μ`
if `∫ x₂ in D, C_g x₁ x₂ * g x₂ ∂μ = lam * g x₁` for every `x₁ ∈ D`. -/
def IsCovarianceEigenpair {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : Set X)
    (C_g : X → X → ℝ) (lam : ℝ) (g : X → ℝ) : Prop :=
  ∀ x₁ ∈ D, ∫ x₂ in D, C_g x₁ x₂ * g x₂ ∂μ = lam * g x₁

/-- Definitional expansion of `IsCovarianceEigenpair`. -/
theorem isCovarianceEigenpair_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : Set X)
    (C_g : X → X → ℝ) (lam : ℝ) (g : X → ℝ) :
    IsCovarianceEigenpair μ D C_g lam g =
      (∀ x₁ ∈ D, ∫ x₂ in D, C_g x₁ x₂ * g x₂ ∂μ = lam * g x₁) := by rfl

/-- Characterization of `IsCovarianceEigenpair`. -/
@[simp, grind =]
theorem isCovarianceEigenpair_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {D : Set X}
    {C_g : X → X → ℝ} {lam : ℝ} {g : X → ℝ} :
    IsCovarianceEigenpair μ D C_g lam g ↔
      ∀ x₁ ∈ D, ∫ x₂ in D, C_g x₁ x₂ * g x₂ ∂μ = lam * g x₁ := by rfl

/-- An indexed family `g : ι → X → ℝ` is `L²`-orthonormal on `D` with respect to `μ` if every mode
belongs to `L²(μ.restrict D)`, has unit squared `L²(D)` integral, and distinct modes have zero
`L²(D)` inner product. -/
def IsL2OrthonormalOn {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : Set X)
    {ι : Type*} (g : ι → X → ℝ) : Prop :=
  (∀ i, MemLp (g i) 2 (μ.restrict D)) ∧
    (∀ i, ∫ x in D, g i x * g i x ∂μ = 1) ∧
    (∀ ⦃i j⦄, i ≠ j → ∫ x in D, g i x * g j x ∂μ = 0)

/-- Definitional expansion of `IsL2OrthonormalOn`. -/
theorem isL2OrthonormalOn_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : Set X)
    {ι : Type*} (g : ι → X → ℝ) :
    IsL2OrthonormalOn μ D g =
      ((∀ i, MemLp (g i) 2 (μ.restrict D)) ∧
        (∀ i, ∫ x in D, g i x * g i x ∂μ = 1) ∧
        (∀ ⦃i j⦄, i ≠ j → ∫ x in D, g i x * g j x ∂μ = 0)) := by rfl

/-- Characterization of `IsL2OrthonormalOn`. -/
@[simp, grind =]
theorem isL2OrthonormalOn_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {D : Set X}
    {ι : Type*} {g : ι → X → ℝ} :
    IsL2OrthonormalOn μ D g ↔
      (∀ i, MemLp (g i) 2 (μ.restrict D)) ∧
        (∀ i, ∫ x in D, g i x * g i x ∂μ = 1) ∧
        (∀ ⦃i j⦄, i ≠ j → ∫ x in D, g i x * g j x ∂μ = 0) := by rfl

/-- Kronecker-delta characterization of `IsL2OrthonormalOn` when `ι` has decidable equality. -/
theorem isL2OrthonormalOn_iff_ite {X : Type*} [MeasurableSpace X] {μ : Measure X} {D : Set X}
    {ι : Type*} [DecidableEq ι] {g : ι → X → ℝ} :
    IsL2OrthonormalOn μ D g ↔
      (∀ i, MemLp (g i) 2 (μ.restrict D)) ∧
        ∀ i j, ∫ x in D, g i x * g j x ∂μ = if i = j then 1 else 0 := by
  rw [isL2OrthonormalOn_iff]
  refine ⟨fun ⟨h1, hd, ho⟩ ↦ ⟨h1, fun i j ↦ ?_⟩, fun ⟨h1, hij⟩ ↦ ⟨h1, fun i ↦ ?_, fun i j hne ↦ ?_⟩⟩
  · split_ifs with h <;> [exact h ▸ hd i; exact ho h]
  · simpa using hij i i
  · simpa [hne] using hij i j

/-- Every mode of an `IsL2OrthonormalOn` family belongs to `L²(μ.restrict D)`. -/
theorem IsL2OrthonormalOn.memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {D : Set X}
    {ι : Type*} {g : ι → X → ℝ} (h : IsL2OrthonormalOn μ D g) (i : ι) :
    MemLp (g i) 2 (μ.restrict D) := h.1 i

/-- Pairwise `L²(D)` inner product of distinct modes in an `IsL2OrthonormalOn` family vanishes. -/
theorem IsL2OrthonormalOn.integral_mul_of_ne {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : Set X} {ι : Type*} {g : ι → X → ℝ} (h : IsL2OrthonormalOn μ D g) {i j : ι}
    (hne : i ≠ j) : ∫ x in D, g i x * g j x ∂μ = 0 := h.2.2 hne

/-- Pairwise Kronecker-delta `L²(D)` inner product of modes in an `IsL2OrthonormalOn` family. -/
theorem IsL2OrthonormalOn.integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {D : Set X}
    {ι : Type*} [DecidableEq ι] {g : ι → X → ℝ} (h : IsL2OrthonormalOn μ D g) (i j : ι) :
    ∫ x in D, g i x * g j x ∂μ = if i = j then 1 else 0 :=
  (isL2OrthonormalOn_iff_ite.mp h).2 i j

/-- Unit `L²(D)` norm squared of each mode in an `IsL2OrthonormalOn` family. -/
theorem IsL2OrthonormalOn.integral_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {D : Set X}
    {ι : Type*} {g : ι → X → ℝ} (h : IsL2OrthonormalOn μ D g) (i : ι) :
    ∫ x in D, (g i x) ^ 2 ∂μ = 1 := by simpa [sq] using h.2.1 i

/-- Pairwise products of modes in an `IsL2OrthonormalOn` family are integrable on `D`. -/
theorem IsL2OrthonormalOn.integrableOn_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : Set X} {ι : Type*} {g : ι → X → ℝ}
    (h : IsL2OrthonormalOn μ D g) (i j : ι) :
    IntegrableOn (fun x ↦ g i x * g j x) D μ := (h.memLp i).integrable_mul (h.memLp j)

/-- Squared modes in an `IsL2OrthonormalOn` family are integrable on `D`. -/
theorem IsL2OrthonormalOn.integrableOn_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : Set X} {ι : Type*} {g : ι → X → ℝ}
    (h : IsL2OrthonormalOn μ D g) (i : ι) :
    IntegrableOn (fun x ↦ (g i x) ^ 2) D μ := (h.memLp i).integrable_sq

/-- Quadratic-form identity for a covariance eigenpair on `D`. -/
theorem IsCovarianceEigenpair.double_integral_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : Set X} {C_g : X → X → ℝ} {lam : ℝ} {g : X → ℝ} (hD : MeasurableSet D)
    (heig : IsCovarianceEigenpair μ D C_g lam g) :
    ∫ x₁ in D, (∫ x₂ in D, C_g x₁ x₂ * g x₁ * g x₂ ∂μ) ∂μ =
      lam * ∫ x in D, (g x) ^ 2 ∂μ := by
  have hinner : ∀ x₁ ∈ D, (∫ x₂ in D, C_g x₁ x₂ * g x₁ * g x₂ ∂μ) = lam * (g x₁) ^ 2 := by
    intro x₁ hx₁
    have hrew : (fun x₂ ↦ C_g x₁ x₂ * g x₁ * g x₂) = fun x₂ ↦ g x₁ * (C_g x₁ x₂ * g x₂) := by
      ext x₂; ring
    rw [hrew, integral_const_mul, heig x₁ hx₁]; ring
  rw [setIntegral_congr_fun hD hinner, integral_const_mul]

/-- Any normalized covariance eigenpair `(lam, g)` of a kernel whose quadratic form is strictly
positive on `g` has strictly positive eigenvalue `0 < lam`. -/
theorem IsCovarianceEigenpair.pos_of_pos_quadForm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : Set X} {C_g : X → X → ℝ} {lam : ℝ} {g : X → ℝ} (hD : MeasurableSet D)
    (heig : IsCovarianceEigenpair μ D C_g lam g) (hnorm : ∫ x in D, (g x) ^ 2 ∂μ = 1)
    (hpos : 0 < ∫ x₁ in D, (∫ x₂ in D, C_g x₁ x₂ * g x₁ * g x₂ ∂μ) ∂μ) :
    0 < lam := by
  rwa [heig.double_integral_eq hD, hnorm, mul_one] at hpos

/-- Product-measure form of `IsCovarianceEigenpair.pos_of_pos_quadForm` on `(μ.restrict D)^2`. -/
theorem IsCovarianceEigenpair.pos_of_pos_prodIntegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {D : Set X} {C_g : X → X → ℝ} {lam : ℝ} {g : X → ℝ}
    (hD : MeasurableSet D) (heig : IsCovarianceEigenpair μ D C_g lam g)
    (hnorm : ∫ x in D, (g x) ^ 2 ∂μ = 1)
    (hint : Integrable (fun p : X × X ↦ C_g p.1 p.2 * g p.1 * g p.2)
      ((μ.restrict D).prod (μ.restrict D)))
    (hpos : 0 < ∫ p, C_g p.1 p.2 * g p.1 * g p.2 ∂((μ.restrict D).prod (μ.restrict D))) :
    0 < lam := by
  rw [integral_prod _ hint] at hpos
  exact heig.pos_of_pos_quadForm hD hnorm hpos

/-- Eigenfunctions of a symmetric covariance kernel on `D` corresponding to distinct eigenvalues
`lam₁ ≠ lam₂` are orthogonal in `L²(D)`. -/
theorem IsCovarianceEigenpair.orthogonal_of_ne {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {D : Set X} {C_g : X → X → ℝ} {lam₁ lam₂ : ℝ} {g₁ g₂ : X → ℝ}
    (hD : MeasurableSet D) (hsym : ∀ x₁ ∈ D, ∀ x₂ ∈ D, C_g x₁ x₂ = C_g x₂ x₁)
    (heig₁ : IsCovarianceEigenpair μ D C_g lam₁ g₁)
    (heig₂ : IsCovarianceEigenpair μ D C_g lam₂ g₂)
    (hint : Integrable (fun p : X × X ↦ C_g p.1 p.2 * g₁ p.1 * g₂ p.2)
      ((μ.restrict D).prod (μ.restrict D)))
    (hne : lam₁ ≠ lam₂) :
    ∫ x in D, g₁ x * g₂ x ∂μ = 0 := by
  have h1 : ∫ p, C_g p.1 p.2 * g₁ p.1 * g₂ p.2 ∂((μ.restrict D).prod (μ.restrict D)) =
      lam₂ * ∫ x in D, g₁ x * g₂ x ∂μ := by
    rw [integral_prod _ hint]
    have hinner : ∀ x₁ ∈ D,
        (∫ x₂ in D, C_g x₁ x₂ * g₁ x₁ * g₂ x₂ ∂μ) = lam₂ * (g₁ x₁ * g₂ x₁) := by
      intro x₁ hx₁
      have hrew : (fun x₂ ↦ C_g x₁ x₂ * g₁ x₁ * g₂ x₂) =
          fun x₂ ↦ g₁ x₁ * (C_g x₁ x₂ * g₂ x₂) := by ext x₂; ring
      rw [hrew, integral_const_mul, heig₂ x₁ hx₁]; ring
    rw [setIntegral_congr_fun hD hinner, integral_const_mul]
  have h2 : ∫ p, C_g p.1 p.2 * g₁ p.1 * g₂ p.2 ∂((μ.restrict D).prod (μ.restrict D)) =
      lam₁ * ∫ x in D, g₁ x * g₂ x ∂μ := by
    rw [integral_prod_symm _ hint]
    have hinner : ∀ x₂ ∈ D,
        (∫ x₁ in D, C_g x₁ x₂ * g₁ x₁ * g₂ x₂ ∂μ) = lam₁ * (g₁ x₂ * g₂ x₂) := by
      intro x₂ hx₂
      have hswap : ∀ x₁ ∈ D, C_g x₁ x₂ * g₁ x₁ * g₂ x₂ = g₂ x₂ * (C_g x₂ x₁ * g₁ x₁) := by
        intro x₁ hx₁; rw [hsym x₁ hx₁ x₂ hx₂]; ring
      rw [setIntegral_congr_fun hD hswap, integral_const_mul, heig₁ x₂ hx₂]; ring
    rw [setIntegral_congr_fun hD hinner, integral_const_mul]
  have hdiff : (lam₁ - lam₂) * ∫ x in D, g₁ x * g₂ x ∂μ = 0 := by linarith [h1.symm.trans h2]
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-- Any finite-rank Mercer kernel `C_g x₁ x₂ = ∑ k : Fin r, lam k * g k x₁ * g k x₂` built from an
`L²(D)`-orthonormal family `g` has `(lam i, g i)` as a Fredholm covariance eigenpair on `D`. -/
theorem IsL2OrthonormalOn.isCovarianceEigenpair_mercerKernel {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {D : Set X} {r : ℕ} {g : Fin r → X → ℝ} (hortho : IsL2OrthonormalOn μ D g)
    (lam : Fin r → ℝ) (i : Fin r) :
    IsCovarianceEigenpair μ D (fun x₁ x₂ ↦ ∑ k : Fin r, lam k * g k x₁ * g k x₂)
      (lam i) (g i) := by
  intro x₁ _
  have hrew : (fun x₂ ↦ (∑ k : Fin r, lam k * g k x₁ * g k x₂) * g i x₂) =
      fun x₂ ↦ ∑ k : Fin r, (lam k * g k x₁) * (g k x₂ * g i x₂) := by
    ext x₂; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, integral_finsetSum _ fun k _ ↦ (hortho.integrableOn_mul k i).const_mul _]
  have hterm : ∀ k : Fin r,
      (∫ x₂ in D, (lam k * g k x₁) * (g k x₂ * g i x₂) ∂μ) =
        if k = i then lam i * g i x₁ else 0 := by
    intro k
    rw [integral_const_mul, hortho.integral_mul k i]
    split_ifs with hki
    · subst hki; ring
    · ring
  simp_rw [hterm]; simp

/-- Truncated Karhunen–Loève expansion
`g(x, ξ) = g0 x + ∑ i : Fin d, √(lam i) * g i x * ξ i` of a Gaussian random field. -/
def truncatedKLField {X : Type*} {d : ℕ} (g0 : X → ℝ) (lam : Fin d → ℝ)
    (g : Fin d → X → ℝ) (x : X) (ξ : Fin d → ℝ) : ℝ :=
  g0 x + ∑ i : Fin d, Real.sqrt (lam i) * g i x * ξ i

/-- Definitional expansion of `truncatedKLField`. -/
theorem truncatedKLField_def {X : Type*} {d : ℕ} (g0 : X → ℝ) (lam : Fin d → ℝ)
    (g : Fin d → X → ℝ) (x : X) (ξ : Fin d → ℝ) :
    truncatedKLField g0 lam g x ξ = g0 x + ∑ i : Fin d, Real.sqrt (lam i) * g i x * ξ i := by rfl

/-- Centered fluctuation `truncatedKLField g0 lam g x ξ - g0 x` of the truncated KL field. -/
@[simp]
theorem truncatedKLField_sub_mean {X : Type*} {d : ℕ} (g0 : X → ℝ) (lam : Fin d → ℝ)
    (g : Fin d → X → ℝ) (x : X) (ξ : Fin d → ℝ) :
    truncatedKLField g0 lam g x ξ - g0 x = ∑ i : Fin d, Real.sqrt (lam i) * g i x * ξ i :=
  add_sub_cancel_left _ _

/-- Log-normal random coefficient field `a(x, ξ) = exp (truncatedKLField g0 lam g x ξ)`. -/
def logNormalKLField {X : Type*} {d : ℕ} (g0 : X → ℝ) (lam : Fin d → ℝ)
    (g : Fin d → X → ℝ) (x : X) (ξ : Fin d → ℝ) : ℝ :=
  Real.exp (truncatedKLField g0 lam g x ξ)

/-- Definitional expansion of `logNormalKLField`. -/
theorem logNormalKLField_def {X : Type*} {d : ℕ} (g0 : X → ℝ) (lam : Fin d → ℝ)
    (g : Fin d → X → ℝ) (x : X) (ξ : Fin d → ℝ) :
    logNormalKLField g0 lam g x ξ = Real.exp (truncatedKLField g0 lam g x ξ) := by rfl

/-- Exact pointwise expectation of the truncated KL field:
`∫ ξ, truncatedKLField g0 lam g x ξ ∂stdGaussianPi d = g0 x`. -/
@[simp]
theorem integral_truncatedKLField {X : Type*} {d : ℕ} (g0 : X → ℝ) (lam : Fin d → ℝ)
    (g : Fin d → X → ℝ) (x : X) :
    ∫ ξ, truncatedKLField g0 lam g x ξ ∂stdGaussianPi d = g0 x := by
  simp_rw [truncatedKLField_def]
  have hint : Integrable (fun ξ : Fin d → ℝ ↦ ∑ i : Fin d, Real.sqrt (lam i) * g i x * ξ i)
      (stdGaussianPi d) :=
    integrable_finsetSum _ fun i _ ↦ (integrable_eval_stdGaussianPi i).const_mul _
  rw [integral_add (integrable_const (g0 x)) hint, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun i _ ↦ (integrable_eval_stdGaussianPi i).const_mul _]
  have hzero : ∑ i : Fin d, ∫ ξ, Real.sqrt (lam i) * g i x * ξ i ∂stdGaussianPi d = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, integral_eval_stdGaussianPi, mul_zero]
  rw [hzero, add_zero]

/-- Exact two-point covariance of the truncated KL field when `∀ i, 0 ≤ lam i`:
`∫ ξ, (g(x₁, ξ) - g0 x₁) * (g(x₂, ξ) - g0 x₂) ∂stdGaussianPi d = ∑ i, lam i * g i x₁ * g i x₂`. -/
theorem covariance_truncatedKLField {X : Type*} {d : ℕ} (g0 : X → ℝ) {lam : Fin d → ℝ}
    (hlam : ∀ i : Fin d, 0 ≤ lam i) (g : Fin d → X → ℝ) (x₁ x₂ : X) :
    ∫ ξ, (truncatedKLField g0 lam g x₁ ξ - g0 x₁) *
        (truncatedKLField g0 lam g x₂ ξ - g0 x₂) ∂stdGaussianPi d =
      ∑ i : Fin d, lam i * g i x₁ * g i x₂ := by
  simp only [truncatedKLField_sub_mean]
  have hexpand :
      (fun ξ : Fin d → ℝ ↦
        (∑ i : Fin d, Real.sqrt (lam i) * g i x₁ * ξ i) *
          (∑ j : Fin d, Real.sqrt (lam j) * g j x₂ * ξ j)) =
      fun ξ ↦ ∑ i : Fin d, ∑ j : Fin d,
        (Real.sqrt (lam i) * Real.sqrt (lam j) * g i x₁ * g j x₂) * (ξ i * ξ j) := by
    ext ξ; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexpand, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (integrable_eval_mul_eval_stdGaussianPi i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (integrable_eval_mul_eval_stdGaussianPi i j).const_mul _]
  have hinner : ∀ j : Fin d,
      (∫ ξ, (Real.sqrt (lam i) * Real.sqrt (lam j) * g i x₁ * g j x₂) * (ξ i * ξ j)
        ∂stdGaussianPi d) =
      if i = j then lam i * g i x₁ * g i x₂ else 0 := by
    intro j
    rw [integral_const_mul, integral_eval_mul_eval_stdGaussianPi]
    split_ifs with hij
    · subst hij; rw [Real.mul_self_sqrt (hlam i), mul_one]
    · rw [mul_zero]
  simp_rw [hinner]; simp

/-- Pointwise variance of the truncated KL field when `∀ i, 0 ≤ lam i`. -/
theorem variance_truncatedKLField {X : Type*} {d : ℕ} (g0 : X → ℝ) {lam : Fin d → ℝ}
    (hlam : ∀ i : Fin d, 0 ≤ lam i) (g : Fin d → X → ℝ) (x : X) :
    ∫ ξ, (truncatedKLField g0 lam g x ξ - g0 x) ^ 2 ∂stdGaussianPi d =
      ∑ i : Fin d, lam i * (g i x) ^ 2 := by
  simpa [sq, mul_assoc] using covariance_truncatedKLField g0 hlam g x x

/-- Total integrated `L²(D × Ω)` fluctuation energy of the truncated KL expansion with orthonormal
spatial modes `g` and nonnegative eigenvalues `lam`:
`∫ x in D, (∫ ξ, (truncatedKLField g0 lam g x ξ - g0 x) ^ 2 ∂stdGaussianPi d) ∂μ = ∑ i, lam i`. -/
theorem l2Energy_truncatedKLField {X : Type*} [MeasurableSpace X] {μ : Measure X} {D : Set X}
    {d : ℕ} (g0 : X → ℝ) {lam : Fin d → ℝ} (hlam : ∀ i : Fin d, 0 ≤ lam i)
    {g : Fin d → X → ℝ} (hortho : IsL2OrthonormalOn μ D g) :
    ∫ x in D, (∫ ξ, (truncatedKLField g0 lam g x ξ - g0 x) ^ 2 ∂stdGaussianPi d) ∂μ =
      ∑ i : Fin d, lam i := by
  simp_rw [variance_truncatedKLField g0 hlam g]
  rw [integral_finsetSum _ fun i _ ↦ (hortho.integrableOn_sq i).const_mul (lam i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, hortho.integral_sq i, mul_one]

/-- The log-normal random coefficient field `logNormalKLField` is strictly positive everywhere. -/
theorem logNormalKLField_pos {X : Type*} {d : ℕ} (g0 : X → ℝ) (lam : Fin d → ℝ)
    (g : Fin d → X → ℝ) (x : X) (ξ : Fin d → ℝ) :
    0 < logNormalKLField g0 lam g x ξ := Real.exp_pos _

/-- Closed-form expectation of the log-normal KL coefficient field when `∀ i, 0 ≤ lam i`:
`∫ ξ, logNormalKLField g0 lam g x ξ ∂stdGaussianPi d = exp (g0 x + (1/2) * ∑ i, lam i * g i x ^ 2)`.
-/
theorem integral_logNormalKLField {X : Type*} {d : ℕ} (g0 : X → ℝ) {lam : Fin d → ℝ}
    (hlam : ∀ i : Fin d, 0 ≤ lam i) (g : Fin d → X → ℝ) (x : X) :
    ∫ ξ, logNormalKLField g0 lam g x ξ ∂stdGaussianPi d =
      Real.exp (g0 x + (1 / 2 : ℝ) * ∑ i : Fin d, lam i * (g i x) ^ 2) := by
  have hprod : (fun ξ : Fin d → ℝ ↦ logNormalKLField g0 lam g x ξ) =
      fun ξ ↦ Real.exp (g0 x) * ∏ i : Fin d, Real.exp ((Real.sqrt (lam i) * g i x) * ξ i) := by
    ext ξ; rw [logNormalKLField_def, truncatedKLField_def, Real.exp_add, Real.exp_sum]
  rw [hprod, integral_const_mul,
    integral_fintype_prod_stdGaussianPi (fun i t ↦ Real.exp ((Real.sqrt (lam i) * g i x) * t))]
  have h1d : ∀ i : Fin d,
      (∫ t : ℝ, Real.exp ((Real.sqrt (lam i) * g i x) * t) ∂ProbabilityTheory.gaussianReal 0 1) =
        Real.exp ((1 / 2 : ℝ) * (lam i * (g i x) ^ 2)) := by
    intro i
    rw [TauCeti.Probability.gaussian_exp_integral, mul_pow, Real.sq_sqrt (hlam i)]; ring_nf
  simp_rw [h1d]
  rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]

/-! ### 3. Multivariate Orthonormal Hermite Polynomial Chaos Expansion -/

/-- Pointwise normalized multivariate probabilists' Hermite basis polynomial
`ψ_α(ξ) = ∏ i : Fin d, H_{α_i}(ξ_i) / √(α_i!)`. -/
def hermiteChaosPoly {d : ℕ} (α : Fin d → ℕ) (ξ : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d,
    Polynomial.aeval (ξ i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)

/-- Definitional expansion of `hermiteChaosPoly`. -/
theorem hermiteChaosPoly_def {d : ℕ} (α : Fin d → ℕ) (ξ : Fin d → ℝ) :
    hermiteChaosPoly α ξ =
      ∏ i : Fin d,
        Polynomial.aeval (ξ i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ) := by
  rfl

/-- At the zero multi-index `α = 0`, `hermiteChaosPoly 0 ξ = 1`. -/
@[simp]
theorem hermiteChaosPoly_zero {d : ℕ} (ξ : Fin d → ℝ) :
    hermiteChaosPoly (0 : Fin d → ℕ) ξ = 1 := by simp [hermiteChaosPoly_def]

/-- At a unit coordinate multi-index `Pi.single i 1`, `hermiteChaosPoly (Pi.single i 1) ξ = ξ i`. -/
@[simp]
theorem hermiteChaosPoly_single_one {d : ℕ} (i : Fin d) (ξ : Fin d → ℝ) :
    hermiteChaosPoly (Pi.single i 1) ξ = ξ i := by
  rw [hermiteChaosPoly_def, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same, Polynomial.hermite_one]; simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- At `Pi.single i 2`, `hermiteChaosPoly (Pi.single i 2) ξ = (ξ i ^ 2 - 1) / √2`. -/
theorem hermiteChaosPoly_single_two {d : ℕ} (i : Fin d) (ξ : Fin d → ℝ) :
    hermiteChaosPoly (Pi.single i 2) ξ = (ξ i ^ 2 - 1) / Real.sqrt 2 := by
  rw [hermiteChaosPoly_def, Finset.prod_eq_single i]
  · have hh2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ, Polynomial.hermite_one,
        Polynomial.derivative_X, sq]
    have hf2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [Pi.single_eq_same, hh2, hf2]; simp [sq]
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Algebraic lift of `hermiteChaosPoly α` to `MvPolynomial (Fin d) ℝ`. -/
def hermiteChaosMvPoly {d : ℕ} (α : Fin d → ℕ) : MvPolynomial (Fin d) ℝ :=
  ∏ i : Fin d,
    Polynomial.aeval (MvPolynomial.X i) (Polynomial.hermite (α i)) *
      MvPolynomial.C (Real.sqrt ((α i).factorial : ℝ))⁻¹

/-- Definitional expansion of `hermiteChaosMvPoly`. -/
theorem hermiteChaosMvPoly_def {d : ℕ} (α : Fin d → ℕ) :
    hermiteChaosMvPoly α =
      ∏ i : Fin d,
        Polynomial.aeval (MvPolynomial.X i) (Polynomial.hermite (α i)) *
          MvPolynomial.C (Real.sqrt ((α i).factorial : ℝ))⁻¹ := by rfl

/-- Evaluating `hermiteChaosMvPoly α` at `ξ : Fin d → ℝ` recovers `hermiteChaosPoly α ξ`. -/
@[simp]
theorem aeval_hermiteChaosMvPoly {d : ℕ} (α : Fin d → ℕ) (ξ : Fin d → ℝ) :
    MvPolynomial.aeval ξ (hermiteChaosMvPoly α) = hermiteChaosPoly α ξ := by
  rw [hermiteChaosMvPoly_def, hermiteChaosPoly_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv]
  congr 1
  simpa using (Polynomial.aeval_algHom_apply ((MvPolynomial.aeval (R := ℝ) ξ).restrictScalars ℤ)
    (MvPolynomial.X i) (Polynomial.hermite (α i))).symm

/-- `MvPolynomial.eval` evaluation of `hermiteChaosMvPoly α` at `ξ`. -/
@[simp]
theorem eval_hermiteChaosMvPoly {d : ℕ} (α : Fin d → ℕ) (ξ : Fin d → ℝ) :
    MvPolynomial.eval ξ (hermiteChaosMvPoly α) = hermiteChaosPoly α ξ := by
  have heq : MvPolynomial.eval ξ (hermiteChaosMvPoly α) =
      MvPolynomial.aeval ξ (hermiteChaosMvPoly α) := by
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]; rfl
  rw [heq, aeval_hermiteChaosMvPoly]

private lemma totalDegree_aeval_X_int_le {d : ℕ} (i : Fin d) (P : Polynomial ℤ) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) P).totalDegree ≤ P.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro k hk
  have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsmul : (P.coeff k • (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ k) =
      MvPolynomial.C (P.coeff k : ℝ) * MvPolynomial.X i ^ k := by
    rw [zsmul_eq_mul, ← map_intCast (MvPolynomial.C (R := ℝ) (σ := Fin d)) (P.coeff k)]
  rw [hsmul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa [MvPolynomial.totalDegree_X] using hk_le)

/-- The total degree of `hermiteChaosMvPoly α` is bounded by `∑ i, α i`. -/
theorem totalDegree_hermiteChaosMvPoly_le {d : ℕ} (α : Fin d → ℕ) :
    (hermiteChaosMvPoly α).totalDegree ≤ ∑ i : Fin d, α i := by
  rw [hermiteChaosMvPoly_def]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact (totalDegree_aeval_X_int_le i (Polynomial.hermite (α i))).trans
    (le_of_eq Polynomial.natDegree_hermite)

/-- `hermiteChaosPoly α` represents the `α`-th basis vector of `TauCeti.gaussianHermitePiBasis`
almost everywhere under `stdGaussianPi d`. -/
theorem coeFn_gaussianHermitePiBasis_eq_hermiteChaosPoly {d : ℕ} (α : Fin d → ℕ) :
    ⇑(TauCeti.gaussianHermitePiBasis ℝ (Fin d) α) =ᵐ[stdGaussianPi d] hermiteChaosPoly α := by
  rw [stdGaussianPi_def]
  filter_upwards [TauCeti.coeFn_gaussianHermitePiBasis ℝ (Fin d) α] with ξ hξ
  rw [hξ, hermiteChaosPoly_def]
  simp [Algebra.algebraMap_self]

/-- Every `hermiteChaosPoly α` belongs to `L²(stdGaussianPi d)`. -/
theorem memLp_two_hermiteChaosPoly {d : ℕ} (α : Fin d → ℕ) :
    MemLp (hermiteChaosPoly α) 2 (stdGaussianPi d) := by
  simpa [aeval_hermiteChaosMvPoly] using
    memLp_two_aeval_mvPolynomial_stdGaussianPi (hermiteChaosMvPoly α)

/-- Every `hermiteChaosPoly α` is integrable under `stdGaussianPi d`. -/
theorem integrable_hermiteChaosPoly {d : ℕ} (α : Fin d → ℕ) :
    Integrable (hermiteChaosPoly α) (stdGaussianPi d) :=
  (memLp_two_hermiteChaosPoly α).integrable one_le_two

/-- Every pairwise product `hermiteChaosPoly α * hermiteChaosPoly β` is integrable under
`stdGaussianPi d`. -/
theorem integrable_hermiteChaosPoly_mul {d : ℕ} (α β : Fin d → ℕ) :
    Integrable (fun ξ : Fin d → ℝ ↦ hermiteChaosPoly α ξ * hermiteChaosPoly β ξ)
      (stdGaussianPi d) :=
  (memLp_two_hermiteChaosPoly α).integrable_mul (memLp_two_hermiteChaosPoly β)

/-- Exact `L²(stdGaussianPi d)` orthonormality of the multivariate Hermite chaos basis:
`∫ ξ, hermiteChaosPoly α ξ * hermiteChaosPoly β ξ ∂stdGaussianPi d = if α = β then 1 else 0`. -/
theorem integral_hermiteChaosPoly_mul {d : ℕ} (α β : Fin d → ℕ) :
    ∫ ξ, hermiteChaosPoly α ξ * hermiteChaosPoly β ξ ∂stdGaussianPi d =
      if α = β then 1 else 0 := by
  have hortho := orthonormal_iff_ite.mp (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).orthonormal α β
  rw [MeasureTheory.L2.inner_def] at hortho
  rw [stdGaussianPi_def, ← hortho]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.coeFn_gaussianHermitePiBasis ℝ (Fin d) α,
    TauCeti.coeFn_gaussianHermitePiBasis ℝ (Fin d) β] with ξ hα hβ
  rw [hermiteChaosPoly_def, hermiteChaosPoly_def, hα, hβ, RCLike.inner_apply, conj_trivial,
    mul_comm]
  simp [Algebra.algebraMap_self]

/-- Gaussian expectation of `hermiteChaosPoly α`: equal to `1` if `α = 0` and `0` otherwise. -/
theorem integral_hermiteChaosPoly {d : ℕ} (α : Fin d → ℕ) :
    ∫ ξ, hermiteChaosPoly α ξ ∂stdGaussianPi d = if α = 0 then 1 else 0 := by
  have h1 : (fun ξ : Fin d → ℝ ↦ hermiteChaosPoly α ξ) =
      fun ξ ↦ hermiteChaosPoly α ξ * hermiteChaosPoly 0 ξ := by ext ξ; simp
  rw [h1, integral_hermiteChaosPoly_mul]

/-- Every nonconstant Hermite chaos polynomial (`α ≠ 0`) has zero mean under `stdGaussianPi d`. -/
theorem integral_hermiteChaosPoly_of_ne_zero {d : ℕ} {α : Fin d → ℕ} (hα : α ≠ 0) :
    ∫ ξ, hermiteChaosPoly α ξ ∂stdGaussianPi d = 0 := by
  rw [integral_hermiteChaosPoly, ite_eq_right hα]

/-- Finite set of all `d`-variate multi-indices `α : Fin d → ℕ` of total degree `∑ i, α i ≤ p`. -/
def pcMultiIndexSet (d p : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (p + 1)).filter fun α ↦ ∑ i : Fin d, α i ≤ p

/-- Definitional expansion of `pcMultiIndexSet`. -/
theorem pcMultiIndexSet_def (d p : ℕ) :
    pcMultiIndexSet d p =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (p + 1)).filter
        fun α ↦ ∑ i : Fin d, α i ≤ p := by rfl

/-- Membership characterization for `pcMultiIndexSet d p`. -/
@[simp, grind =]
theorem mem_pcMultiIndexSet_iff {d p : ℕ} {α : Fin d → ℕ} :
    α ∈ pcMultiIndexSet d p ↔ ∑ i : Fin d, α i ≤ p := by
  simp only [pcMultiIndexSet_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  exact fun hsum i ↦ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum

/-- The zero multi-index belongs to `pcMultiIndexSet d p` for all `d, p : ℕ`. -/
theorem zero_mem_pcMultiIndexSet (d p : ℕ) : (0 : Fin d → ℕ) ∈ pcMultiIndexSet d p := by simp

/-- Finite set of nonconstant multi-indices `{α : Fin d → ℕ | α ≠ 0 ∧ ∑ i, α i ≤ p}`. -/
def pcNonconstIndexSet (d p : ℕ) : Finset (Fin d → ℕ) := (pcMultiIndexSet d p).erase 0

/-- Definitional expansion of `pcNonconstIndexSet`. -/
theorem pcNonconstIndexSet_def (d p : ℕ) :
    pcNonconstIndexSet d p = (pcMultiIndexSet d p).erase 0 := by rfl

/-- Membership characterization for `pcNonconstIndexSet d p`. -/
@[simp, grind =]
theorem mem_pcNonconstIndexSet_iff {d p : ℕ} {α : Fin d → ℕ} :
    α ∈ pcNonconstIndexSet d p ↔ α ≠ 0 ∧ ∑ i : Fin d, α i ≤ p := by
  simp [pcNonconstIndexSet_def]

/-- Binomial count `N_ξ = (d + p).choose p - 1` of nonconstant PC basis functions. -/
def pcNonconstCount (d p : ℕ) : ℕ := Nat.choose (d + p) p - 1

/-- Definitional expansion of `pcNonconstCount`. -/
theorem pcNonconstCount_def (d p : ℕ) : pcNonconstCount d p = Nat.choose (d + p) p - 1 := by rfl

/-- `Nat.choose (d + p) p` is at least `1`, guarding natural subtraction in `pcNonconstCount`. -/
theorem one_le_choose_add (d p : ℕ) : 1 ≤ Nat.choose (d + p) p :=
  Nat.choose_pos (Nat.le_add_left p d)

private lemma sum_range_add_choose (d p : ℕ) :
    ∑ j ∈ Finset.range (p + 1), Nat.choose (d + j) j = Nat.choose (d + 1 + p) p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih, show d + 1 + p = d + p + 1 by omega,
      show d + (p + 1) = d + p + 1 by omega, ← Nat.choose_succ_succ (d + p + 1) p,
      show d + 1 + (p + 1) = d + p + 1 + 1 by omega]

/-- Exact binomial cardinality `(pcMultiIndexSet d p).card = Nat.choose (d + p) p`. -/
theorem card_pcMultiIndexSet (d p : ℕ) :
    (pcMultiIndexSet d p).card = Nat.choose (d + p) p := by
  induction d generalizing p with
  | zero =>
    have h0 : pcMultiIndexSet 0 p = {0} := by
      ext α
      simp only [mem_pcMultiIndexSet_iff, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le,
        Finset.mem_singleton, true_iff]
      exact Subsingleton.elim α 0
    rw [h0, Finset.card_singleton, Nat.zero_add, Nat.choose_self]
  | succ d ih =>
    have hcard : (pcMultiIndexSet (d + 1) p).card =
        ((Finset.range (p + 1)).sigma fun k ↦ pcMultiIndexSet d (p - k)).card := by
      refine (Finset.card_bij (fun (x : Σ _ : ℕ, Fin d → ℕ) _ ↦ Fin.cons x.1 x.2) ?_ ?_ ?_).symm
      · intro ⟨k, β⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range, mem_pcMultiIndexSet_iff] at hx ⊢
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · intro ⟨k₁, β₁⟩ _ ⟨k₂, β₂⟩ _ h
        have hk : k₁ = k₂ := by simpa using congrFun h 0
        have hβ : β₁ = β₂ := funext fun j ↦ by simpa using congrFun h j.succ
        subst hk; subst hβ; rfl
      · intro α hα
        rw [mem_pcMultiIndexSet_iff, Fin.sum_univ_succ] at hα
        refine ⟨⟨α 0, fun j ↦ α j.succ⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range, mem_pcMultiIndexSet_iff]
          exact ⟨by omega, by omega⟩
        · ext i; cases i using Fin.cases <;> rfl
    rw [hcard, Finset.card_sigma]
    simp_rw [ih]
    have href : ∑ k ∈ Finset.range (p + 1), Nat.choose (d + (p - k)) (p - k) =
        ∑ j ∈ Finset.range (p + 1), Nat.choose (d + j) j := by
      simpa using Finset.sum_range_reflect (fun j ↦ Nat.choose (d + j) j) (p + 1)
    rw [href, sum_range_add_choose, show d + 1 + p = d + p + 1 by omega]

/-- Exact cardinality `(pcNonconstIndexSet d p).card = pcNonconstCount d p`. -/
theorem card_pcNonconstIndexSet (d p : ℕ) :
    (pcNonconstIndexSet d p).card = pcNonconstCount d p := by
  rw [pcNonconstIndexSet_def, Finset.card_erase_of_mem (zero_mem_pcMultiIndexSet d p),
    card_pcMultiIndexSet, pcNonconstCount_def]

/-- Exact factorial identity `d! * p! * (N_ξ + 1) = (d + p)!` for the nonconstant PC term count. -/
theorem factorial_mul_card_pcNonconstIndexSet_succ (d p : ℕ) :
    d.factorial * p.factorial * ((pcNonconstIndexSet d p).card + 1) = (d + p).factorial := by
  rw [card_pcNonconstIndexSet, pcNonconstCount_def, Nat.sub_add_cancel (one_le_choose_add d p)]
  linarith [Nat.add_choose_mul_factorial_mul_factorial d p]

/-- Real-valued factorial quotient formula `N_ξ = (d + p)! / (d! * p!) - 1`. -/
theorem card_pcNonconstIndexSet_cast_real (d p : ℕ) :
    ((pcNonconstIndexSet d p).card : ℝ) =
      ((d + p).factorial : ℝ) / ((d.factorial : ℝ) * (p.factorial : ℝ)) - 1 := by
  have hfac : ((d.factorial : ℝ) * (p.factorial : ℝ)) *
      (((pcNonconstIndexSet d p).card : ℝ) + 1) = ((d + p).factorial : ℝ) := by
    exact_mod_cast factorial_mul_card_pcNonconstIndexSet_succ d p
  have hne : (d.factorial : ℝ) * (p.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr d.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr p.factorial_ne_zero)
  rw [eq_sub_iff_add_eq, eq_div_iff hne]; linarith

/-- Truncated polynomial chaos expansion
`u(x, ξ) = u0 x + ∑ α ∈ pcNonconstIndexSet d p, uCoeff α x * hermiteChaosPoly α ξ`. -/
def pcExpansion {X : Type*} {d : ℕ} (p : ℕ) (u0 : X → ℝ)
    (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) (ξ : Fin d → ℝ) : ℝ :=
  u0 x + ∑ α ∈ pcNonconstIndexSet d p, uCoeff α x * hermiteChaosPoly α ξ

/-- Definitional expansion of `pcExpansion`. -/
theorem pcExpansion_def {X : Type*} {d : ℕ} (p : ℕ) (u0 : X → ℝ)
    (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) (ξ : Fin d → ℝ) :
    pcExpansion p u0 uCoeff x ξ =
      u0 x + ∑ α ∈ pcNonconstIndexSet d p, uCoeff α x * hermiteChaosPoly α ξ := by rfl

/-- Exact mean of a truncated polynomial chaos expansion:
`∫ ξ, pcExpansion p u0 uCoeff x ξ ∂stdGaussianPi d = u0 x`. -/
@[simp]
theorem integral_pcExpansion {X : Type*} {d : ℕ} (p : ℕ) (u0 : X → ℝ)
    (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) :
    ∫ ξ, pcExpansion p u0 uCoeff x ξ ∂stdGaussianPi d = u0 x := by
  simp_rw [pcExpansion_def]
  rw [integral_add (integrable_const (u0 x))
    (integrable_finsetSum _ fun α _ ↦ (integrable_hermiteChaosPoly α).const_mul _),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun α _ ↦ (integrable_hermiteChaosPoly α).const_mul _]
  have hsum : ∑ α ∈ pcNonconstIndexSet d p,
      (∫ ξ, uCoeff α x * hermiteChaosPoly α ξ ∂stdGaussianPi d) = 0 := by
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [integral_const_mul,
      integral_hermiteChaosPoly_of_ne_zero (mem_pcNonconstIndexSet_iff.mp hα).1, mul_zero]
  rw [hsum, add_zero]

/-- Galerkin projection of `pcExpansion p u0 uCoeff x` onto `hermiteChaosPoly 0` recovers `u0 x`. -/
theorem integral_pcExpansion_mul_hermiteChaosPoly_zero {X : Type*} {d : ℕ} (p : ℕ) (u0 : X → ℝ)
    (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) :
    ∫ ξ, pcExpansion p u0 uCoeff x ξ * hermiteChaosPoly 0 ξ ∂stdGaussianPi d = u0 x := by simp

/-- Exact Galerkin projection of `pcExpansion p u0 uCoeff x` onto `hermiteChaosPoly α` for
`α ∈ pcNonconstIndexSet d p` recovers `uCoeff α x`. -/
theorem integral_pcExpansion_mul_hermiteChaosPoly {X : Type*} {d : ℕ} {p : ℕ} (u0 : X → ℝ)
    (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) {α : Fin d → ℕ} (hα : α ∈ pcNonconstIndexSet d p) :
    ∫ ξ, pcExpansion p u0 uCoeff x ξ * hermiteChaosPoly α ξ ∂stdGaussianPi d = uCoeff α x := by
  have hα_ne : α ≠ 0 := (mem_pcNonconstIndexSet_iff.mp hα).1
  have hexpand : (fun ξ : Fin d → ℝ ↦ pcExpansion p u0 uCoeff x ξ * hermiteChaosPoly α ξ) =
      fun ξ ↦ u0 x * hermiteChaosPoly α ξ +
        ∑ β ∈ pcNonconstIndexSet d p,
          uCoeff β x * (hermiteChaosPoly β ξ * hermiteChaosPoly α ξ) := by
    ext ξ; rw [pcExpansion_def, add_mul, Finset.sum_mul]; simp_rw [mul_assoc]
  rw [hexpand, integral_add ((integrable_hermiteChaosPoly α).const_mul _)
    (integrable_finsetSum _ fun β _ ↦ (integrable_hermiteChaosPoly_mul β α).const_mul _),
    integral_const_mul, integral_hermiteChaosPoly_of_ne_zero hα_ne, mul_zero, zero_add,
    integral_finsetSum _ fun β _ ↦ (integrable_hermiteChaosPoly_mul β α).const_mul _]
  have hterm : ∀ β ∈ pcNonconstIndexSet d p,
      (∫ ξ, uCoeff β x * (hermiteChaosPoly β ξ * hermiteChaosPoly α ξ) ∂stdGaussianPi d) =
        if β = α then uCoeff α x else 0 := by
    intro β _
    rw [integral_const_mul, integral_hermiteChaosPoly_mul]
    split_ifs with hβα
    · subst hβα; ring
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (pcNonconstIndexSet d p) α]; simp [hα]

/-- Exact Parseval variance identity for a truncated polynomial chaos expansion:
`∫ ξ, (pcExpansion p u0 uCoeff x ξ - u0 x) ^ 2 ∂stdGaussianPi d = ∑ α, (uCoeff α x) ^ 2`. -/
theorem variance_pcExpansion {X : Type*} {d : ℕ} (p : ℕ) (u0 : X → ℝ)
    (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) :
    ∫ ξ, (pcExpansion p u0 uCoeff x ξ - u0 x) ^ 2 ∂stdGaussianPi d =
      ∑ α ∈ pcNonconstIndexSet d p, (uCoeff α x) ^ 2 := by
  have hexpand : (fun ξ : Fin d → ℝ ↦ (pcExpansion p u0 uCoeff x ξ - u0 x) ^ 2) =
      fun ξ ↦ ∑ α ∈ pcNonconstIndexSet d p, ∑ β ∈ pcNonconstIndexSet d p,
        (uCoeff α x * uCoeff β x) * (hermiteChaosPoly α ξ * hermiteChaosPoly β ξ) := by
    ext ξ; rw [pcExpansion_def, add_sub_cancel_left, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexpand, integral_finsetSum _ fun α _ ↦
    integrable_finsetSum _ fun β _ ↦ (integrable_hermiteChaosPoly_mul α β).const_mul _]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [integral_finsetSum _ fun β _ ↦ (integrable_hermiteChaosPoly_mul α β).const_mul _]
  have hterm : ∀ β ∈ pcNonconstIndexSet d p,
      (∫ ξ, (uCoeff α x * uCoeff β x) * (hermiteChaosPoly α ξ * hermiteChaosPoly β ξ)
        ∂stdGaussianPi d) = if α = β then (uCoeff α x) ^ 2 else 0 := by
    intro β _
    rw [integral_const_mul, integral_hermiteChaosPoly_mul]
    split_ifs with hαβ
    · subst hαβ; ring
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (pcNonconstIndexSet d p) α]; simp [hα]

/-- The family `hermiteChaosPoly : (Fin d → ℕ) → (Fin d → ℝ) → ℝ` is linearly independent over
`ℝ`. -/
theorem linearIndependent_hermiteChaosPoly (d : ℕ) :
    LinearIndependent ℝ (hermiteChaosPoly (d := d)) := by
  refine linearIndependent_iff'.mpr fun s c hsum α hα ↦ ?_
  have hpt : ∀ ξ : Fin d → ℝ,
      (∑ β ∈ s, c β * (hermiteChaosPoly β ξ * hermiteChaosPoly α ξ)) = 0 := by
    intro ξ
    have h0 := congrFun hsum ξ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    simpa [Finset.sum_mul, mul_assoc] using congrArg (· * hermiteChaosPoly α ξ) h0
  have hint : ∫ ξ, (∑ β ∈ s, c β * (hermiteChaosPoly β ξ * hermiteChaosPoly α ξ))
      ∂stdGaussianPi d = 0 := by simp [hpt]
  rw [integral_finsetSum _ fun β _ ↦ (integrable_hermiteChaosPoly_mul β α).const_mul _] at hint
  have hterm : ∀ β ∈ s,
      (∫ ξ, c β * (hermiteChaosPoly β ξ * hermiteChaosPoly α ξ) ∂stdGaussianPi d) =
        if β = α then c α else 0 := by
    intro β _
    rw [integral_const_mul, integral_hermiteChaosPoly_mul]
    split_ifs with hβα
    · subst hβα; ring
    · ring
  rwa [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s α, ite_eq_left hα] at hint

/-- The algebraic Hermite polynomials `hermiteChaosMvPoly : (Fin d → ℕ) → MvPolynomial (Fin d) ℝ`
are linearly independent over `ℝ`. -/
theorem linearIndependent_hermiteChaosMvPoly (d : ℕ) :
    LinearIndependent ℝ (hermiteChaosMvPoly (d := d)) := by
  refine linearIndependent_iff'.mpr fun s c hsum α hα ↦ ?_
  have hf : ∑ β ∈ s, c β • hermiteChaosPoly β = 0 := by
    ext ξ; simpa [map_sum, smul_eq_mul] using congrArg (MvPolynomial.aeval ξ) hsum
  exact linearIndependent_iff'.mp (linearIndependent_hermiteChaosPoly d) s c hf α hα

/-- The `ℝ`-span of `{hermiteChaosMvPoly α | α ∈ pcMultiIndexSet d p}` equals the total-degree-`≤ p`
polynomial subspace `MvPolynomial.restrictTotalDegree (Fin d) ℝ p`. -/
theorem span_hermiteChaosMvPoly_pcMultiIndexSet (d p : ℕ) :
    Submodule.span ℝ (hermiteChaosMvPoly '' (pcMultiIndexSet d p : Set (Fin d → ℕ))) =
      MvPolynomial.restrictTotalDegree (Fin d) ℝ p := by
  classical
  have hle : Submodule.span ℝ (hermiteChaosMvPoly '' (pcMultiIndexSet d p : Set (Fin d → ℕ))) ≤
      MvPolynomial.restrictTotalDegree (Fin d) ℝ p := by
    rw [Submodule.span_le]
    rintro P ⟨α, hα, rfl⟩
    rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
    exact (totalDegree_hermiteChaosMvPoly_le α).trans (mem_pcMultiIndexSet_iff.mp hα)
  let degLeFinset : Finset (Fin d →₀ ℕ) :=
    (pcMultiIndexSet d p).map Finsupp.equivFunOnFinite.symm.toEmbedding
  have hmem_degLe : ∀ α : Fin d →₀ ℕ,
      α ∈ degLeFinset ↔ α.sum (fun _ e ↦ e) ≤ p := fun α ↦ by
    simp only [degLeFinset, Finset.mem_map, Equiv.coe_toEmbedding, mem_pcMultiIndexSet_iff]
    constructor
    · rintro ⟨β, hβ, rfl⟩
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simpa using hβ
    · intro hα
      refine ⟨Finsupp.equivFunOnFinite α, ?_, Finsupp.equivFunOnFinite.symm_apply_apply α⟩
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hα
      exact hα
  have htot_eq : MvPolynomial.restrictTotalDegree (Fin d) ℝ p =
      Submodule.span ℝ
        ((fun α : Fin d →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℝ)) ''
          (degLeFinset : Set (Fin d →₀ ℕ))) := by
    apply le_antisymm
    · intro P hP
      rw [MvPolynomial.mem_restrictTotalDegree] at hP
      rw [← P.support_sum_monomial_coeff]
      refine Submodule.sum_mem _ fun α hα ↦ ?_
      have hsmul : P.coeff α • MvPolynomial.monomial α (1 : ℝ) =
          MvPolynomial.monomial α (P.coeff α) := by
        ext β
        simp [MvPolynomial.coeff_monomial]
      rw [← hsmul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, ?_, rfl⟩)
      rw [SetLike.mem_coe, hmem_degLe]
      exact (MvPolynomial.le_totalDegree hα).trans hP
    · rw [Submodule.span_le]
      rintro P ⟨α, hα, rfl⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
      rw [SetLike.mem_coe, hmem_degLe] at hα
      refine (Finset.sup_le fun β hβ ↦ ?_).trans hα
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hβ)]
  have hli_herm := linearIndependent_hermiteChaosMvPoly d
  have hrank_lhs : Module.finrank ℝ
      (Submodule.span ℝ (hermiteChaosMvPoly '' (pcMultiIndexSet d p : Set (Fin d → ℕ)))) =
      Nat.choose (d + p) p := by
    rw [← Finset.coe_image, finrank_span_finset_eq_card,
      Finset.card_image_of_injective _ hli_herm.injective, card_pcMultiIndexSet]
    rw [Finset.coe_image]
    exact (hli_herm.linearIndepOn _).id_image
  have hli_mon : LinearIndependent ℝ (fun α : Fin d →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℝ)) := by
    rw [linearIndependent_iff']
    intro s c hc α hα
    have hcoeff := congrArg (fun q : MvPolynomial (Fin d) ℝ ↦ q.coeff α) hc
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single α] at hcoeff
    · simpa [MvPolynomial.coeff_monomial] using hcoeff
    · intro β _ hβα
      simp [MvPolynomial.coeff_monomial, hβα]
    · intro hnot
      exact False.elim (hnot hα)
  have hrank_rhs : Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p) =
      Nat.choose (d + p) p := by
    rw [htot_eq, ← Finset.coe_image,
      finrank_span_finset_eq_card, Finset.card_image_of_injective _ hli_mon.injective,
      Finset.card_map, card_pcMultiIndexSet]
    rw [Finset.coe_image]
    exact (hli_mon.linearIndepOn _).id_image
  exact Submodule.eq_of_le_of_finrank_eq hle (hrank_lhs.trans hrank_rhs.symm)

/-- Every polynomial `P : MvPolynomial (Fin d) ℝ` of total degree at most `p` admits an exact
pointwise Hermite polynomial chaos expansion of order `p`. -/
theorem exists_hermiteChaos_expansion_of_totalDegree_le {d p : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (hP : P.totalDegree ≤ p) :
    ∃ (c0 : ℝ) (c : (Fin d → ℕ) → ℝ),
      ∀ ξ : Fin d → ℝ,
        MvPolynomial.aeval ξ P =
          c0 + ∑ α ∈ pcNonconstIndexSet d p, c α * hermiteChaosPoly α ξ := by
  have hmem : P ∈ Submodule.span ℝ
      (hermiteChaosMvPoly '' (pcMultiIndexSet d p : Set (Fin d → ℕ))) := by
    rw [span_hermiteChaosMvPoly_pcMultiIndexSet, MvPolynomial.mem_restrictTotalDegree]; exact hP
  rw [← Finset.coe_image, Submodule.mem_span_finset] at hmem
  rcases hmem with ⟨f, _, hf⟩
  refine ⟨f (hermiteChaosMvPoly 0), fun α ↦ f (hermiteChaosMvPoly α), fun ξ ↦ ?_⟩
  have h0 := congrArg (MvPolynomial.aeval ξ) hf.symm
  rw [map_sum] at h0
  rw [h0, Finset.sum_image (fun α _ β _ hαβ ↦
    (linearIndependent_hermiteChaosMvPoly d).injective hαβ)]
  simp only [map_smul, smul_eq_mul, aeval_hermiteChaosMvPoly]
  rw [← Finset.add_sum_erase _ _ (zero_mem_pcMultiIndexSet d p), hermiteChaosPoly_zero, mul_one,
    pcNonconstIndexSet_def]

/-! ### 4. Non-Intrusive Gaussian Quadrature Collocation and 3-Point Gauss–Hermite Rule -/

/-- A quadrature rule `(pts, wts)` with `Q` nodes in `Fin d → ℝ` is exact of algebraic degree `deg`
for `stdGaussianPi d` if it integrates every `P : MvPolynomial (Fin d) ℝ` of `totalDegree ≤ deg`
exactly. -/
def IsGaussianExactQuad {d Q : ℕ} (pts : Fin Q → Fin d → ℝ) (wts : Fin Q → ℝ)
    (deg : ℕ) : Prop :=
  ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ deg →
    ∑ q : Fin Q, MvPolynomial.aeval (pts q) P * wts q =
      ∫ ξ, MvPolynomial.aeval ξ P ∂stdGaussianPi d

/-- Definitional expansion of `IsGaussianExactQuad`. -/
theorem isGaussianExactQuad_def {d Q : ℕ} (pts : Fin Q → Fin d → ℝ) (wts : Fin Q → ℝ) (deg : ℕ) :
    IsGaussianExactQuad pts wts deg =
      (∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ deg →
        ∑ q : Fin Q, MvPolynomial.aeval (pts q) P * wts q =
          ∫ ξ, MvPolynomial.aeval ξ P ∂stdGaussianPi d) := by rfl

/-- Characterization of `IsGaussianExactQuad`. -/
@[simp, grind =]
theorem isGaussianExactQuad_iff {d Q : ℕ} {pts : Fin Q → Fin d → ℝ} {wts : Fin Q → ℝ} {deg : ℕ} :
    IsGaussianExactQuad pts wts deg ↔
      ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ deg →
        ∑ q : Fin Q, MvPolynomial.aeval (pts q) P * wts q =
          ∫ ξ, MvPolynomial.aeval ξ P ∂stdGaussianPi d := by rfl

/-- Monotonicity of `IsGaussianExactQuad` with respect to the exactness degree bound. -/
theorem IsGaussianExactQuad.mono {d Q : ℕ} {pts : Fin Q → Fin d → ℝ} {wts : Fin Q → ℝ}
    {deg₁ deg₂ : ℕ} (h : IsGaussianExactQuad pts wts deg₂) (hle : deg₁ ≤ deg₂) :
    IsGaussianExactQuad pts wts deg₁ := fun P hP ↦ h P (hP.trans hle)

/-- Non-intrusive quadrature collocation projection formula
`u_α(x) = ∑ q : Fin Q, u x (pts q) * hermiteChaosPoly α (pts q) * wts q`. -/
def collocationPCCoeff {X : Type*} {d Q : ℕ} (pts : Fin Q → Fin d → ℝ) (wts : Fin Q → ℝ)
    (u : X → (Fin d → ℝ) → ℝ) (α : Fin d → ℕ) (x : X) : ℝ :=
  ∑ q : Fin Q, u x (pts q) * hermiteChaosPoly α (pts q) * wts q

/-- Definitional expansion of `collocationPCCoeff`. -/
theorem collocationPCCoeff_def {X : Type*} {d Q : ℕ} (pts : Fin Q → Fin d → ℝ) (wts : Fin Q → ℝ)
    (u : X → (Fin d → ℝ) → ℝ) (α : Fin d → ℕ) (x : X) :
    collocationPCCoeff pts wts u α x =
      ∑ q : Fin Q, u x (pts q) * hermiteChaosPoly α (pts q) * wts q := by rfl

private def pcExpansionMvPoly {X : Type*} {d : ℕ} (p : ℕ) (u0 : X → ℝ)
    (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (u0 x) +
    ∑ α ∈ pcNonconstIndexSet d p, MvPolynomial.C (uCoeff α x) * hermiteChaosMvPoly α

private lemma aeval_pcExpansionMvPoly {X : Type*} {d : ℕ} (p : ℕ) (u0 : X → ℝ)
    (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) (ξ : Fin d → ℝ) :
    MvPolynomial.aeval ξ (pcExpansionMvPoly p u0 uCoeff x) = pcExpansion p u0 uCoeff x ξ := by
  rw [pcExpansionMvPoly, pcExpansion_def, map_add, MvPolynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    aeval_hermiteChaosMvPoly]

private lemma totalDegree_pcExpansionMvPoly_le {X : Type*} {d : ℕ} (p : ℕ) (u0 : X → ℝ)
    (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) :
    (pcExpansionMvPoly p u0 uCoeff x).totalDegree ≤ p := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (totalDegree_hermiteChaosMvPoly_le α).trans (mem_pcNonconstIndexSet_iff.mp hα).2

/-- If `(pts, wts)` is exact of degree `2 * p`, collocation projection at `α = 0` recovers `u0 x`.
-/
theorem collocationPCCoeff_pcExpansion_zero {X : Type*} {d Q : ℕ} {pts : Fin Q → Fin d → ℝ}
    {wts : Fin Q → ℝ} {p : ℕ} (hquad : IsGaussianExactQuad pts wts (2 * p))
    (u0 : X → ℝ) (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) :
    collocationPCCoeff pts wts (pcExpansion p u0 uCoeff) 0 x = u0 x := by
  let P := pcExpansionMvPoly p u0 uCoeff x * hermiteChaosMvPoly 0
  have hdeg : P.totalDegree ≤ 2 * p := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_pcExpansionMvPoly_le p u0 uCoeff x
    have h2 := totalDegree_hermiteChaosMvPoly_le (0 : Fin d → ℕ)
    simp only [Pi.zero_apply, Finset.sum_const_zero] at h2; omega
  have hq := hquad P hdeg
  have hlhs : (∑ q : Fin Q, MvPolynomial.aeval (pts q) P * wts q) =
      collocationPCCoeff pts wts (pcExpansion p u0 uCoeff) 0 x := by
    rw [collocationPCCoeff_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_mul, aeval_pcExpansionMvPoly, aeval_hermiteChaosMvPoly]
  have hrhs : (∫ ξ, MvPolynomial.aeval ξ P ∂stdGaussianPi d) = u0 x := by
    have heq : (fun ξ : Fin d → ℝ ↦ MvPolynomial.aeval ξ P) =
        fun ξ ↦ pcExpansion p u0 uCoeff x ξ * hermiteChaosPoly 0 ξ := by
      ext ξ; rw [map_mul, aeval_pcExpansionMvPoly, aeval_hermiteChaosMvPoly]
    rw [heq, integral_pcExpansion_mul_hermiteChaosPoly_zero]
  exact hlhs.symm.trans (hq.trans hrhs)

/-- If `(pts, wts)` is exact of degree `2 * p`, collocation projection at every
`α ∈ pcNonconstIndexSet d p` recovers `uCoeff α x`. -/
theorem collocationPCCoeff_pcExpansion_of_mem {X : Type*} {d Q : ℕ} {pts : Fin Q → Fin d → ℝ}
    {wts : Fin Q → ℝ} {p : ℕ} (hquad : IsGaussianExactQuad pts wts (2 * p))
    (u0 : X → ℝ) (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X)
    {α : Fin d → ℕ} (hα : α ∈ pcNonconstIndexSet d p) :
    collocationPCCoeff pts wts (pcExpansion p u0 uCoeff) α x = uCoeff α x := by
  let P := pcExpansionMvPoly p u0 uCoeff x * hermiteChaosMvPoly α
  have hdeg : P.totalDegree ≤ 2 * p := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_pcExpansionMvPoly_le p u0 uCoeff x
    have h2 := (totalDegree_hermiteChaosMvPoly_le α).trans (mem_pcNonconstIndexSet_iff.mp hα).2
    omega
  have hq := hquad P hdeg
  have hlhs : (∑ q : Fin Q, MvPolynomial.aeval (pts q) P * wts q) =
      collocationPCCoeff pts wts (pcExpansion p u0 uCoeff) α x := by
    rw [collocationPCCoeff_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_mul, aeval_pcExpansionMvPoly, aeval_hermiteChaosMvPoly]
  have hrhs : (∫ ξ, MvPolynomial.aeval ξ P ∂stdGaussianPi d) = uCoeff α x := by
    have heq : (fun ξ : Fin d → ℝ ↦ MvPolynomial.aeval ξ P) =
        fun ξ ↦ pcExpansion p u0 uCoeff x ξ * hermiteChaosPoly α ξ := by
      ext ξ; rw [map_mul, aeval_pcExpansionMvPoly, aeval_hermiteChaosMvPoly]
    rw [heq, integral_pcExpansion_mul_hermiteChaosPoly u0 uCoeff x hα]
  exact hlhs.symm.trans (hq.trans hrhs)

/-- One-dimensional 3-point probabilists' Gauss–Hermite nodes `(-√3, 0, √3)`. -/
def gaussHermite3Node1D : Fin 3 → ℝ
  | 0 => -Real.sqrt 3
  | 1 => 0
  | 2 => Real.sqrt 3

/-- One-dimensional 3-point probabilists' Gauss–Hermite weights `(1/6, 2/3, 1/6)`. -/
def gaussHermite3Weight1D : Fin 3 → ℝ
  | 0 => 1 / 6
  | 1 => 2 / 3
  | 2 => 1 / 6

/-- Tensor-product `3 ^ d`-point Gauss–Hermite quadrature nodes on `Fin d → ℝ`. -/
def gaussHermite3PiNodes (d : ℕ) (q : Fin (3 ^ d)) (i : Fin d) : ℝ :=
  gaussHermite3Node1D (finFunctionFinEquiv.symm q i)

/-- Definitional expansion of `gaussHermite3PiNodes`. -/
theorem gaussHermite3PiNodes_def (d : ℕ) (q : Fin (3 ^ d)) (i : Fin d) :
    gaussHermite3PiNodes d q i = gaussHermite3Node1D (finFunctionFinEquiv.symm q i) := by rfl

/-- Tensor-product `3 ^ d`-point Gauss–Hermite quadrature weights on `Fin d → ℝ`. -/
def gaussHermite3PiWeights (d : ℕ) (q : Fin (3 ^ d)) : ℝ :=
  ∏ i : Fin d, gaussHermite3Weight1D (finFunctionFinEquiv.symm q i)

/-- Definitional expansion of `gaussHermite3PiWeights`. -/
theorem gaussHermite3PiWeights_def (d : ℕ) (q : Fin (3 ^ d)) :
    gaussHermite3PiWeights d q =
      ∏ i : Fin d, gaussHermite3Weight1D (finFunctionFinEquiv.symm q i) := by rfl

/-- Every weight of the `3 ^ d`-point tensor Gauss–Hermite quadrature rule is strictly positive. -/
theorem gaussHermite3PiWeights_pos (d : ℕ) (q : Fin (3 ^ d)) :
    0 < gaussHermite3PiWeights d q := by
  rw [gaussHermite3PiWeights_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  rcases finFunctionFinEquiv.symm q i with ⟨_ | _ | _ | k, hk⟩
  · norm_num [gaussHermite3Weight1D]
  · norm_num [gaussHermite3Weight1D]
  · norm_num [gaussHermite3Weight1D]
  · omega

private lemma gaussHermite3_1D_moment_eq {m : ℕ} (hm : m ≤ 5) :
    (∑ k : Fin 3, gaussHermite3Node1D k ^ m * gaussHermite3Weight1D k) =
      ∫ t : ℝ, t ^ m ∂ProbabilityTheory.gaussianReal 0 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpow4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq3]; norm_num
  interval_cases m
  · simp [Fin.sum_univ_three, gaussHermite3Node1D, gaussHermite3Weight1D]; norm_num
  · simp [Fin.sum_univ_three, gaussHermite3Node1D, gaussHermite3Weight1D,
      ProbabilityTheory.integral_id_gaussianReal]
  · rw [Fin.sum_univ_three, TauCeti.Probability.integral_sq_gaussianReal 0 1]
    simp only [gaussHermite3Node1D, gaussHermite3Weight1D, neg_sq, hsq3]; norm_num
  · rw [Fin.sum_univ_three]
    have h3 : ∫ t : ℝ, t ^ 3 ∂ProbabilityTheory.gaussianReal 0 1 = 0 := by
      simpa [ProbabilityTheory.centralMoment, ProbabilityTheory.integral_id_gaussianReal] using
        TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
    rw [h3]; simp only [gaussHermite3Node1D, gaussHermite3Weight1D]; ring
  · rw [Fin.sum_univ_three]
    have h4 : ∫ t : ℝ, t ^ 4 ∂ProbabilityTheory.gaussianReal 0 1 = 3 := by
      simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    have hn4 : (-Real.sqrt 3) ^ 4 = Real.sqrt 3 ^ 4 := by ring
    rw [h4]; simp only [gaussHermite3Node1D, gaussHermite3Weight1D, hn4, hpow4]; norm_num
  · rw [Fin.sum_univ_three]
    have h5 : ∫ t : ℝ, t ^ 5 ∂ProbabilityTheory.gaussianReal 0 1 = 0 := by
      simpa [ProbabilityTheory.centralMoment, ProbabilityTheory.integral_id_gaussianReal] using
        TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 2
    rw [h5]; simp only [gaussHermite3Node1D, gaussHermite3Weight1D]; ring

/-- For every dimension `d : ℕ`, the `3 ^ d`-point tensor-product Gauss–Hermite rule integrates all
multivariate polynomials of total degree at most `5` exactly against `stdGaussianPi d`. -/
theorem isGaussianExactQuad_gaussHermite3Pi (d : ℕ) :
    IsGaussianExactQuad (gaussHermite3PiNodes d) (gaussHermite3PiWeights d) 5 := by
  intro P hP
  have hsupp : ∀ α ∈ P.support, ∀ i : Fin d, α i ≤ 5 := by
    intro α hα i
    have hdeg_α : α.sum (fun _ e ↦ e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hα
    have hi_le : α i ≤ α.sum (fun _ e ↦ e) := by
      by_cases h0 : α i = 0
      · omega
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
    exact hi_le.trans (hdeg_α.trans hP)
  have hmon : ∀ α ∈ P.support,
      (∑ q : Fin (3 ^ d), (∏ i : Fin d, gaussHermite3PiNodes d q i ^ α i) *
        gaussHermite3PiWeights d q) =
      ∫ ξ, (∏ i : Fin d, ξ i ^ α i) ∂stdGaussianPi d := by
    intro α hα
    rw [← finFunctionFinEquiv.sum_comp]
    have hrew : (fun idx : Fin d → Fin 3 ↦
        (∏ i : Fin d, gaussHermite3PiNodes d (finFunctionFinEquiv idx) i ^ α i) *
          gaussHermite3PiWeights d (finFunctionFinEquiv idx)) =
        fun idx ↦ ∏ i : Fin d, (gaussHermite3Node1D (idx i) ^ α i *
          gaussHermite3Weight1D (idx i)) := by
      ext idx
      simp only [gaussHermite3PiNodes_def, gaussHermite3PiWeights_def, Equiv.symm_apply_apply,
        ← Finset.prod_mul_distrib]
    rw [hrew, ← Fintype.prod_sum (fun i (k : Fin 3) ↦
      gaussHermite3Node1D k ^ α i * gaussHermite3Weight1D k),
      integral_fintype_prod_stdGaussianPi (fun i t ↦ t ^ α i)]
    exact Finset.prod_congr rfl fun i _ ↦ gaussHermite3_1D_moment_eq (hsupp α hα i)
  simp_rw [aeval_mvPolynomial_eq_sum_support P]
  rw [integral_finsetSum P.support fun α _ ↦
    (integrable_prod_pow_stdGaussianPi (fun i ↦ α i)).const_mul (P.coeff α)]
  have hsum_swap :
      (∑ q : Fin (3 ^ d), (∑ α ∈ P.support, P.coeff α *
        ∏ i : Fin d, gaussHermite3PiNodes d q i ^ α i) * gaussHermite3PiWeights d q) =
      ∑ α ∈ P.support, P.coeff α *
        (∑ q : Fin (3 ^ d), (∏ i : Fin d, gaussHermite3PiNodes d q i ^ α i) *
          gaussHermite3PiWeights d q) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_swap]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [integral_const_mul, hmon α hα]

/-- The weights of the `3 ^ d`-point tensor Gauss–Hermite rule sum to `1`. -/
@[simp]
theorem sum_gaussHermite3PiWeights (d : ℕ) :
    ∑ q : Fin (3 ^ d), gaussHermite3PiWeights d q = 1 := by
  simpa using isGaussianExactQuad_gaussHermite3Pi d 1 (by simp)

/-! ### 5. Non-Overlapping Spatial Domain Decomposition -/

/-- `Ds : Fin N_D → Set E` is a non-overlapping spatial domain decomposition of `D : Set E` if
`D = ⋃ s, Ds s` and distinct subdomains `Ds s`, `Ds s'` are disjoint. -/
def IsNonOverlappingDecomp {E : Type*} {N_D : ℕ} (D : Set E) (Ds : Fin N_D → Set E) : Prop :=
  D = ⋃ s : Fin N_D, Ds s ∧ Pairwise (fun s s' ↦ Disjoint (Ds s) (Ds s'))

/-- Definitional expansion of `IsNonOverlappingDecomp`. -/
theorem isNonOverlappingDecomp_def {E : Type*} {N_D : ℕ} (D : Set E) (Ds : Fin N_D → Set E) :
    IsNonOverlappingDecomp D Ds =
      (D = ⋃ s : Fin N_D, Ds s ∧ Pairwise (fun s s' ↦ Disjoint (Ds s) (Ds s'))) := by rfl

/-- Characterization of `IsNonOverlappingDecomp`. -/
@[simp, grind =]
theorem isNonOverlappingDecomp_iff {E : Type*} {N_D : ℕ} {D : Set E} {Ds : Fin N_D → Set E} :
    IsNonOverlappingDecomp D Ds ↔
      D = ⋃ s : Fin N_D, Ds s ∧ Pairwise (fun s s' ↦ Disjoint (Ds s) (Ds s')) := by rfl

/-- Every subdomain `Ds s` in a non-overlapping decomposition of `D` is a subset of `D`. -/
theorem IsNonOverlappingDecomp.subset {E : Type*} {N_D : ℕ} {D : Set E} {Ds : Fin N_D → Set E}
    (hD : IsNonOverlappingDecomp D Ds) (s : Fin N_D) : Ds s ⊆ D :=
  hD.1 ▸ Set.subset_iUnion Ds s

/-- Pointwise indicator decomposition `∑ s, (Ds s).indicator f x = D.indicator f x` for any
non-overlapping partition `IsNonOverlappingDecomp D Ds`. -/
theorem IsNonOverlappingDecomp.sum_indicator {E : Type*} {N_D : ℕ} {D : Set E}
    {Ds : Fin N_D → Set E} (hD : IsNonOverlappingDecomp D Ds) (f : E → ℝ) (x : E) :
    ∑ s : Fin N_D, (Ds s).indicator f x = D.indicator f x := by
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx]
    rcases Set.mem_iUnion.mp (hD.1 ▸ hx) with ⟨s₀, hs₀⟩
    rw [Finset.sum_eq_single s₀]
    · exact Set.indicator_of_mem hs₀ f
    · intro s _ hss₀
      exact Set.indicator_of_notMem (Set.disjoint_right.mp (hD.2 hss₀) hs₀) f
    · intro hs₀_mem; exact False.elim (hs₀_mem (Finset.mem_univ s₀))
  · rw [Set.indicator_of_notMem hx]
    exact Finset.sum_eq_zero fun s _ ↦
      Set.indicator_of_notMem (fun hxs ↦ hx (hD.subset s hxs)) f

/-- Indicator partition of unity `∑ s, 𝕀_{D_s}(x) = 𝕀_D(x)` for a non-overlapping domain
decomposition. -/
theorem IsNonOverlappingDecomp.sum_indicator_one {E : Type*} {N_D : ℕ} {D : Set E}
    {Ds : Fin N_D → Set E} (hD : IsNonOverlappingDecomp D Ds) (x : E) :
    ∑ s : Fin N_D, (Ds s).indicator (fun _ ↦ (1 : ℝ)) x = D.indicator (fun _ ↦ (1 : ℝ)) x :=
  hD.sum_indicator (fun _ ↦ (1 : ℝ)) x

/-- Spatial set-integral additivity across a measurable non-overlapping domain decomposition:
`∫ x in D, f x ∂μ = ∑ s : Fin N_D, ∫ x in Ds s, f x ∂μ`. -/
theorem IsNonOverlappingDecomp.setIntegral_eq_sum {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {N_D : ℕ} {D : Set E} {Ds : Fin N_D → Set E} (hD : IsNonOverlappingDecomp D Ds)
    (hmeas : ∀ s : Fin N_D, MeasurableSet (Ds s)) {f : E → ℝ} (hint : IntegrableOn f D μ) :
    ∫ x in D, f x ∂μ = ∑ s : Fin N_D, ∫ x in Ds s, f x ∂μ := by
  rw [hD.1]
  exact integral_iUnion_fintype hmeas hD.2 fun s ↦ hint.mono_set (hD.subset s)

/-- Concrete non-overlapping uniform partition of `[0, N_D)` into `N_D` unit subintervals
`[s, s + 1)` on `ℝ`. -/
theorem isNonOverlappingDecomp_Ico_unitIntervals (N_D : ℕ) :
    IsNonOverlappingDecomp (Set.Ico (0 : ℝ) (N_D : ℝ))
      (fun s : Fin N_D ↦ Set.Ico (s.1 : ℝ) ((s.1 : ℝ) + 1)) := by
  refine ⟨?_, ?_⟩
  · ext x; simp only [Set.mem_Ico, Set.mem_iUnion]
    constructor
    · rintro ⟨hx0, hxN⟩
      have hk_le : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0
      have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      exact ⟨⟨⌊x⌋₊, by exact_mod_cast lt_of_le_of_lt hk_le hxN⟩, hk_le, hx_lt⟩
    · rintro ⟨s, hs1, hs2⟩
      exact ⟨le_trans (Nat.cast_nonneg s.1) hs1, lt_of_lt_of_le hs2 (by exact_mod_cast s.2)⟩
  · intro s₁ s₂ hne
    rw [Set.disjoint_iff]
    rintro x ⟨⟨h1l, h1r⟩, ⟨h2l, h2r⟩⟩
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hle : (s₁.1 : ℝ) + 1 ≤ (s₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have hle : (s₂.1 : ℝ) + 1 ≤ (s₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith

end Papers.arxiv_1709_02488
