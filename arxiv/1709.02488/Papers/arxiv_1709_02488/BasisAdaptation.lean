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

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_1709_02488.ChaosExpansion

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Restrict
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Local Stochastic Basis Adaptation, Hilbert–Karhunen–Loève Expansion, and Chaos Truncation Error

This module formalizes under standard Lean axioms Section 3 (Subsections 3.1–3.4) of Tipireddy,
Stinis, and Tartakovsky, *Stochastic basis adaptation and spatial domain decomposition for PDEs
with random coefficients* (`arXiv:1709.02488v1`):

1. **Subdomain Gaussian solution and Sirovich Hilbert–KL spectral theory**: `gaussianPartSol`,
   `subdomainGaussianSol`, `subdomainGaussianCov`, `subdomainGramMatrix`, `PosDef` characterization,
   and Sirovich eigenbasis existence (`exists_hilbertKL_eigenbasis`).
2. **Basis adaptation isometry, Hilbert–KL reconstruction, and Gaussian law invariance**:
   `basisAdaptMatrix`, `adaptedGaussianVec`, `A_s * A_sᵀ = 1`, `A_s⁻¹ = A_sᵀ`, subdomain Hilbert–KL
   reconstruction, and invariance of `stdGaussianPi`.
3. **Rotated full chaos and non-intrusive reduced collocation**: `rotatedPCMean`, `rotatedPCCoeff`,
   `pcExpansion_eq_rotatedPC`, `firstColsInv`, `liftedCollocNode`, `zeroPadVec`,
   `reducedCollocPCCoeff`.
4. **Multi-index error decomposition and zero-padding aliasing**: `pureReducedIndices`,
   `mixedIndices`, `pureTailIndices`, `pureReducedIndicesEquiv`, `orthReducedPC`, and
   `collocReducedPC` (`r = d` and `p = 1` exactness, plus closed-form `p ≥ 2` aliasing).

## Main declarations

* `gaussianPartSol`, `subdomainGaussianSol`, `subdomainGaussianCov`, `subdomainGramMatrix`,
  `posDef_subdomainGramMatrix_iff`, `exists_hilbertKL_eigenbasis`, `basisAdaptMatrix`,
  `adaptedGaussianVec`, `basisAdaptMatrix_mul_transpose`, `subdomainGaussianSol_eq_hilbertKL`,
  `map_adaptedGaussianVec_stdGaussianPi`, `rotatedPCMean`, `rotatedPCCoeff`,
  `pcExpansion_eq_rotatedPC`, `firstColsInv`, `liftedCollocNode`, `reducedCollocPCCoeff`,
  `pureReducedIndices`, `mixedIndices`, `pureTailIndices`, `pureReducedIndicesEquiv`,
  `orthReducedPC`, `pcExpansion_sub_orthReducedPC`, `l2Error_pcExpansion_sub_orthReducedPC`,
  `collocReducedPC`, `collocReducedPC_eq_orthReducedPC_add_aliasing`,
  `collocReducedPC_quadraticTail_ne_zero`, `collocReducedPC_quadraticTail_error_ne_sum`.

## Source correspondence

Corresponds to `JUQ_StochDD_revision_final.tex` (`arXiv:1709.02488v1`), lines 148–271:
Subsections 3.1 (Eqs. (11)–(17)), 3.2 (Eqs. (18)–(23)), 3.3 (Eqs. (24)–(26)), and 3.4
(Eqs. (27)–(28)).

## Formalization Notes

In Subsection 3.4 (Eq. (28), lines 263–270 of `arXiv:1709.02488v1`), the error decomposition into
$\mathcal{I}_{12}$ and $\mathcal{I}_2$ holds identically for the exact orthogonal $L^2(\gamma^d)$
projection (`orthReducedPC`), and for `collocReducedPC` (Subsection 3.3, Eqs. (24) and (26)) when
$r = d$ (Eq. (27)) or $p = 1$. Throughout the reduced-order nonlinear regime $r < d$ and $p \ge 2$,
lifting reduced nodes via
$[A_s^{-1}]_r \tilde{\boldsymbol{\eta}}_q^s = A_s^T (\tilde{\boldsymbol{\eta}}_q^s, \mathbf{0})$
evaluates $\hat{\boldsymbol{\eta}}^s$ at $\mathbf{0}$; since $H_{2m}(0) \ne 0$ (e.g.
$H_2(0)/\sqrt{2} = -1/\sqrt{2}$), discarded modes with even tail exponents alias into lower-order
collocation coefficients (`collocReducedPC_eq_orthReducedPC_add_aliasing`,
`collocReducedPC_quadraticTail_error_ne_sum`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial Matrix

namespace Papers.arxiv_1709_02488

/-! ### 1. Subdomain Gaussian Solution and Sirovich Hilbert–Karhunen–Loève Spectral Theory -/

section SubdomainHilbertKL

variable {X : Type*}

/-- First-order Gaussian part `u_g(x, ξ) = u0 x + ∑ i : Fin d, uLin i x * ξ i`. -/
def gaussianPartSol {d : ℕ} (u0 : X → ℝ) (uLin : Fin d → X → ℝ) (x : X) (ξ : Fin d → ℝ) : ℝ :=
  u0 x + ∑ i : Fin d, uLin i x * ξ i

/-- Definitional expansion of `gaussianPartSol`. -/
theorem gaussianPartSol_def {d : ℕ} (u0 : X → ℝ) (uLin : Fin d → X → ℝ) (x : X) (ξ : Fin d → ℝ) :
    gaussianPartSol u0 uLin x ξ = u0 x + ∑ i : Fin d, uLin i x * ξ i := by rfl

/-- Centered fluctuation `gaussianPartSol u0 uLin x ξ - u0 x`. -/
@[simp]
theorem gaussianPartSol_sub_mean {d : ℕ} (u0 : X → ℝ) (uLin : Fin d → X → ℝ) (x : X)
    (ξ : Fin d → ℝ) : gaussianPartSol u0 uLin x ξ - u0 x = ∑ i : Fin d, uLin i x * ξ i :=
  add_sub_cancel_left _ _

/-- Restriction of the Gaussian part of the solution to a spatial subdomain `D_s`. -/
def subdomainGaussianSol {d : ℕ} (D_s : Set X) (u0 : X → ℝ) (uLin : Fin d → X → ℝ) (x : X)
    (ξ : Fin d → ℝ) : ℝ := D_s.indicator (fun y ↦ gaussianPartSol u0 uLin y ξ) x

/-- Definitional expansion of `subdomainGaussianSol`. -/
theorem subdomainGaussianSol_def {d : ℕ} (D_s : Set X) (u0 : X → ℝ) (uLin : Fin d → X → ℝ) (x : X)
    (ξ : Fin d → ℝ) :
    subdomainGaussianSol D_s u0 uLin x ξ = D_s.indicator (fun y ↦ gaussianPartSol u0 uLin y ξ) x :=
  by rfl

/-- On `x ∈ D_s`, `subdomainGaussianSol D_s u0 uLin x ξ` coincides with `gaussianPartSol`. -/
theorem subdomainGaussianSol_of_mem {d : ℕ} {D_s : Set X} (u0 : X → ℝ) (uLin : Fin d → X → ℝ)
    {x : X} (hx : x ∈ D_s) (ξ : Fin d → ℝ) :
    subdomainGaussianSol D_s u0 uLin x ξ = gaussianPartSol u0 uLin x ξ := Set.indicator_of_mem hx _

/-- Across `IsNonOverlappingDecomp D Ds`, subdomain Gaussian solutions sum to `D`. -/
theorem IsNonOverlappingDecomp.sum_subdomainGaussianSol {N_D d : ℕ} {D : Set X}
    {Ds : Fin N_D → Set X} (hD : IsNonOverlappingDecomp D Ds) (u0 : X → ℝ) (uLin : Fin d → X → ℝ)
    (x : X) (ξ : Fin d → ℝ) :
    ∑ s : Fin N_D, subdomainGaussianSol (Ds s) u0 uLin x ξ = subdomainGaussianSol D u0 uLin x ξ :=
  hD.sum_indicator (fun y ↦ gaussianPartSol u0 uLin y ξ) x

/-- Two-point covariance kernel `C_{u_g}^s(x₁, x₂) = ∑ i : Fin d, uLin i x₁ * uLin i x₂`. -/
def subdomainGaussianCov {d : ℕ} (uLin : Fin d → X → ℝ) (x₁ x₂ : X) : ℝ :=
  ∑ i : Fin d, uLin i x₁ * uLin i x₂

/-- Definitional expansion of `subdomainGaussianCov`. -/
theorem subdomainGaussianCov_def {d : ℕ} (uLin : Fin d → X → ℝ) (x₁ x₂ : X) :
    subdomainGaussianCov uLin x₁ x₂ = ∑ i : Fin d, uLin i x₁ * uLin i x₂ := by rfl

/-- Symmetry of `subdomainGaussianCov`. -/
theorem subdomainGaussianCov_symm {d : ℕ} (uLin : Fin d → X → ℝ) (x₁ x₂ : X) :
    subdomainGaussianCov uLin x₁ x₂ = subdomainGaussianCov uLin x₂ x₁ := by
  simp only [subdomainGaussianCov_def, mul_comm]

/-- Exact Gaussian expectation `∫ ξ, gaussianPartSol u0 uLin x ξ ∂stdGaussianPi d = u0 x`. -/
@[simp]
theorem integral_gaussianPartSol {d : ℕ} (u0 : X → ℝ) (uLin : Fin d → X → ℝ) (x : X) :
    ∫ ξ, gaussianPartSol u0 uLin x ξ ∂stdGaussianPi d = u0 x := by
  have heq : ∀ ξ, gaussianPartSol u0 uLin x ξ = truncatedKLField u0 (fun _ ↦ 1) uLin x ξ :=
    fun _ ↦ by simp [gaussianPartSol_def, truncatedKLField_def]
  simp_rw [heq]; exact integral_truncatedKLField u0 (fun _ ↦ 1) uLin x

/-- For `x ∈ D_s`, `∫ ξ, subdomainGaussianSol D_s u0 uLin x ξ ∂stdGaussianPi d = u0 x`. -/
theorem integral_subdomainGaussianSol_of_mem {d : ℕ} {D_s : Set X} (u0 : X → ℝ)
    (uLin : Fin d → X → ℝ) {x : X} (hx : x ∈ D_s) :
    ∫ ξ, subdomainGaussianSol D_s u0 uLin x ξ ∂stdGaussianPi d = u0 x := by
  simp_rw [subdomainGaussianSol_of_mem u0 uLin hx]; exact integral_gaussianPartSol u0 uLin x

/-- Exact two-point covariance of `gaussianPartSol` under `stdGaussianPi d`. -/
theorem covariance_gaussianPartSol {d : ℕ} (u0 : X → ℝ) (uLin : Fin d → X → ℝ) (x₁ x₂ : X) :
    ∫ ξ, (gaussianPartSol u0 uLin x₁ ξ - u0 x₁) *
        (gaussianPartSol u0 uLin x₂ ξ - u0 x₂) ∂stdGaussianPi d =
      subdomainGaussianCov uLin x₁ x₂ := by
  have heq : ∀ x ξ, gaussianPartSol u0 uLin x ξ = truncatedKLField u0 (fun _ ↦ 1) uLin x ξ :=
    fun _ _ ↦ by simp [gaussianPartSol_def, truncatedKLField_def]
  simp_rw [heq]; simpa [subdomainGaussianCov_def] using
    covariance_truncatedKLField u0 (fun _ : Fin d ↦ zero_le_one) uLin x₁ x₂

/-- Exact two-point covariance of `subdomainGaussianSol` for `x₁ ∈ D_s` and `x₂ ∈ D_s`. -/
theorem covariance_subdomainGaussianSol_of_mem {d : ℕ} {D_s : Set X} (u0 : X → ℝ)
    (uLin : Fin d → X → ℝ) {x₁ x₂ : X} (hx₁ : x₁ ∈ D_s) (hx₂ : x₂ ∈ D_s) :
    ∫ ξ, (subdomainGaussianSol D_s u0 uLin x₁ ξ - u0 x₁) *
        (subdomainGaussianSol D_s u0 uLin x₂ ξ - u0 x₂) ∂stdGaussianPi d =
      subdomainGaussianCov uLin x₁ x₂ := by
  simp_rw [subdomainGaussianSol_of_mem u0 uLin hx₁, subdomainGaussianSol_of_mem u0 uLin hx₂]
  exact covariance_gaussianPartSol u0 uLin x₁ x₂

variable [MeasurableSpace X]

/-- Subdomain `d × d` Sirovich Gram matrix `G_{ij} = ∫ x in D_s, uLin i x * uLin j x ∂μ`. -/
def subdomainGramMatrix (μ : Measure X) (D_s : Set X) {d : ℕ} (uLin : Fin d → X → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ ∫ x in D_s, uLin i x * uLin j x ∂μ

/-- Definitional expansion of `subdomainGramMatrix`. -/
theorem subdomainGramMatrix_def (μ : Measure X) (D_s : Set X) {d : ℕ} (uLin : Fin d → X → ℝ) :
    subdomainGramMatrix μ D_s uLin = Matrix.of fun i j ↦ ∫ x in D_s, uLin i x * uLin j x ∂μ := by
  rfl

/-- Entrywise evaluation of `subdomainGramMatrix`. -/
@[simp, grind =]
theorem subdomainGramMatrix_apply (μ : Measure X) (D_s : Set X) {d : ℕ} (uLin : Fin d → X → ℝ)
    (i j : Fin d) : subdomainGramMatrix μ D_s uLin i j = ∫ x in D_s, uLin i x * uLin j x ∂μ := by
  rfl

/-- Symmetry `(subdomainGramMatrix μ D_s uLin).IsSymm`. -/
theorem isSymm_subdomainGramMatrix (μ : Measure X) (D_s : Set X) {d : ℕ} (uLin : Fin d → X → ℝ) :
    (subdomainGramMatrix μ D_s uLin).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, subdomainGramMatrix_apply, mul_comm]

/-- Hermitian property `(subdomainGramMatrix μ D_s uLin).IsHermitian`. -/
theorem isHermitian_subdomainGramMatrix (μ : Measure X) (D_s : Set X) {d : ℕ}
    (uLin : Fin d → X → ℝ) : (subdomainGramMatrix μ D_s uLin).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_subdomainGramMatrix μ D_s uLin

/-- Quadratic-form identity `v ⬝ᵥ (G *ᵥ v) = ∫ x in D_s, (∑ i, v i * uLin i x) ^ 2 ∂μ`. -/
theorem dotProduct_subdomainGramMatrix_mulVec {μ : Measure X} {D_s : Set X} {d : ℕ}
    {uLin : Fin d → X → ℝ} (hLp : ∀ i : Fin d, MemLp (uLin i) 2 (μ.restrict D_s)) (v : Fin d → ℝ) :
    v ⬝ᵥ (subdomainGramMatrix μ D_s uLin *ᵥ v) =
      ∫ x in D_s, (∑ i : Fin d, v i * uLin i x) ^ 2 ∂μ := by
  have hint : ∀ i j : Fin d, IntegrableOn (fun x ↦ uLin i x * uLin j x) D_s μ :=
    fun i j ↦ (hLp i).integrable_mul (hLp j)
  have hexp : ∀ x : X, (∑ i : Fin d, v i * uLin i x) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, (v i * v j) * (uLin i x * uLin j x) := fun x ↦ by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
  simp only [dotProduct, Matrix.mulVec, subdomainGramMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, integral_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring

/-- When `∀ i, MemLp (uLin i) 2 (μ.restrict D_s)`, `subdomainGramMatrix` is `PosSemidef`. -/
theorem posSemidef_subdomainGramMatrix {μ : Measure X} {D_s : Set X} {d : ℕ} {uLin : Fin d → X → ℝ}
    (hLp : ∀ i : Fin d, MemLp (uLin i) 2 (μ.restrict D_s)) :
    (subdomainGramMatrix μ D_s uLin).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_subdomainGramMatrix μ D_s uLin) fun v ↦ ?_
  rw [star_trivial, dotProduct_subdomainGramMatrix_mulVec hLp v]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Under `∀ i, MemLp (uLin i) 2 (μ.restrict D_s)`, `(subdomainGramMatrix μ D_s uLin).PosDef` holds
if and only if `LinearIndependent ℝ (fun i : Fin d ↦ (hLp i).toLp (uLin i))`. -/
theorem posDef_subdomainGramMatrix_iff {μ : Measure X} {D_s : Set X} {d : ℕ} {uLin : Fin d → X → ℝ}
    (hLp : ∀ i : Fin d, MemLp (uLin i) 2 (μ.restrict D_s)) :
    (subdomainGramMatrix μ D_s uLin).PosDef ↔
      LinearIndependent ℝ (fun i : Fin d ↦ (hLp i).toLp (uLin i)) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec,
    and_iff_right (isHermitian_subdomainGramMatrix μ D_s uLin), Fintype.linearIndependent_iff]
  have hzero_iff : ∀ v : Fin d → ℝ, (∫ x in D_s, (∑ i : Fin d, v i * uLin i x) ^ 2 ∂μ = 0) ↔
      ∑ i : Fin d, v i • (hLp i).toLp (uLin i) = 0 := fun v ↦ by
    have hfLp : MemLp (fun x ↦ ∑ i : Fin d, v i * uLin i x) 2 (μ.restrict D_s) :=
      memLp_finsetSum Finset.univ fun i _ ↦ (hLp i).const_mul (v i)
    rw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hfLp.integrable_sq,
      Lp.ext_iff]
    have hsum_ae : ⇑(∑ i : Fin d, v i • (hLp i).toLp (uLin i)) =ᵐ[μ.restrict D_s]
        fun x ↦ ∑ i : Fin d, v i * uLin i x :=
      (Lp.coeFn_finsetSum Finset.univ _).trans <|
        (Filter.eventually_all.mpr fun i ↦
          (Lp.coeFn_smul (v i) _).trans ((hLp i).coeFn_toLp.const_smul (v i))).mono
          fun x hx ↦ by rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ hx i
    refine ⟨fun hsq ↦ ?_, fun hlp ↦ ?_⟩
    · filter_upwards [hsum_ae, Lp.coeFn_zero ℝ 2 (μ.restrict D_s), hsq] with x hx1 hx0 hxsq
      rw [hx1, hx0]; exact sq_eq_zero_iff.mp hxsq
    · filter_upwards [hsum_ae, Lp.coeFn_zero ℝ 2 (μ.restrict D_s), hlp] with x hx1 hx0 hxlp
      have hfx : (∑ i : Fin d, v i * uLin i x) = 0 := by rw [← hx1, hxlp, hx0]; rfl
      simp [hfx]
  refine ⟨fun hpos v hv ↦ ?_, fun hli v hv_ne ↦ ?_⟩
  · by_contra hv_all
    have hgt := hpos (x := v) (fun h0 ↦ hv_all fun i ↦ by simp [h0])
    rw [star_trivial, dotProduct_subdomainGramMatrix_mulVec hLp v, (hzero_iff v).mpr hv] at hgt
    exact lt_irrefl 0 hgt
  · rw [star_trivial, dotProduct_subdomainGramMatrix_mulVec hLp v]
    exact lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun heq ↦
      hv_ne (funext (hli v ((hzero_iff v).mp heq.symm)))

/-- Sirovich eigenvalues of `subdomainGramMatrix μ D_s uLin`. -/
def hilbertKLEigenvalues (μ : Measure X) (D_s : Set X) {d : ℕ} (uLin : Fin d → X → ℝ) : Fin d → ℝ :=
  (isHermitian_subdomainGramMatrix μ D_s uLin).eigenvalues

/-- Sirovich spatial eigenfunctions `φ_i(x) = (1 / √μ_i) * ∑ j, w_{ij} * uLin j x`. -/
def hilbertKLEigenfuncs (μ : Measure X) (D_s : Set X) {d : ℕ} (uLin : Fin d → X → ℝ) (i : Fin d)
    (x : X) : ℝ := (1 / Real.sqrt (hilbertKLEigenvalues μ D_s uLin i)) *
  ∑ j : Fin d, ((isHermitian_subdomainGramMatrix μ D_s uLin).eigenvectorBasis i) j * uLin j x

private lemma memLp_hilbertKLEigenfuncs {μ : Measure X} {D_s : Set X} {d : ℕ} {uLin : Fin d → X → ℝ}
    (hLp : ∀ i : Fin d, MemLp (uLin i) 2 (μ.restrict D_s)) (k : Fin d) :
    MemLp (hilbertKLEigenfuncs μ D_s uLin k) 2 (μ.restrict D_s) :=
  (memLp_finsetSum Finset.univ fun j _ ↦ (hLp j).const_mul _).const_mul _
private lemma integral_uLin_mul_hilbertKLEigenfuncs {μ : Measure X} {D_s : Set X} {d : ℕ}
    {uLin : Fin d → X → ℝ} (hLp : ∀ i : Fin d, MemLp (uLin i) 2 (μ.restrict D_s)) (i l : Fin d) :
    ∫ x in D_s, uLin i x * hilbertKLEigenfuncs μ D_s uLin l x ∂μ =
      (1 / Real.sqrt (hilbertKLEigenvalues μ D_s uLin l)) * hilbertKLEigenvalues μ D_s uLin l *
        ((isHermitian_subdomainGramMatrix μ D_s uLin).eigenvectorBasis l) i := by
  let hH := isHermitian_subdomainGramMatrix μ D_s uLin
  have hint : ∀ j : Fin d, IntegrableOn (fun x ↦ uLin i x * uLin j x) D_s μ :=
    fun j ↦ (hLp i).integrable_mul (hLp j)
  have hrew : (fun x : X ↦ uLin i x * hilbertKLEigenfuncs μ D_s uLin l x) =
      fun x ↦ (1 / Real.sqrt (hilbertKLEigenvalues μ D_s uLin l)) *
        ∑ j : Fin d, (hH.eigenvectorBasis l) j * (uLin i x * uLin j x) := by
    ext x; rw [hilbertKLEigenfuncs, ← mul_assoc, mul_comm (uLin i x), mul_assoc, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, integral_const_mul, integral_finsetSum _ fun j _ ↦ (hint j).const_mul _]
  have hmv : (∑ j : Fin d, ∫ x in D_s, (hH.eigenvectorBasis l) j * (uLin i x * uLin j x) ∂μ) =
      (subdomainGramMatrix μ D_s uLin *ᵥ ⇑(hH.eigenvectorBasis l)) i := by
    simp only [Matrix.mulVec, dotProduct, subdomainGramMatrix_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
  rw [hmv, hH.mulVec_eigenvectorBasis l, Pi.smul_apply, smul_eq_mul, hilbertKLEigenvalues]; ring
private lemma isL2OrthonormalOn_hilbertKLEigenfuncs {μ : Measure X} {D_s : Set X} {d : ℕ}
    {uLin : Fin d → X → ℝ} (hLp : ∀ i : Fin d, MemLp (uLin i) 2 (μ.restrict D_s))
    (hpos : (subdomainGramMatrix μ D_s uLin).PosDef) :
    IsL2OrthonormalOn μ D_s (hilbertKLEigenfuncs μ D_s uLin) := by
  let hH := isHermitian_subdomainGramMatrix μ D_s uLin
  rw [isL2OrthonormalOn_iff_ite]; refine ⟨memLp_hilbertKLEigenfuncs hLp, fun k l ↦ ?_⟩
  have hint : ∀ i : Fin d,
      IntegrableOn (fun x ↦ uLin i x * hilbertKLEigenfuncs μ D_s uLin l x) D_s μ :=
    fun i ↦ (hLp i).integrable_mul (memLp_hilbertKLEigenfuncs hLp l)
  have hrew : (fun x : X ↦
        hilbertKLEigenfuncs μ D_s uLin k x * hilbertKLEigenfuncs μ D_s uLin l x) =
      fun x ↦ (1 / Real.sqrt (hilbertKLEigenvalues μ D_s uLin k)) *
        ∑ i : Fin d, (hH.eigenvectorBasis k) i *
          (uLin i x * hilbertKLEigenfuncs μ D_s uLin l x) := by
    ext x; rw [hilbertKLEigenfuncs, mul_assoc, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, integral_const_mul, integral_finsetSum _ fun i _ ↦ (hint i).const_mul _]
  have hsum : (∑ i : Fin d, ∫ x in D_s, (hH.eigenvectorBasis k) i *
        (uLin i x * hilbertKLEigenfuncs μ D_s uLin l x) ∂μ) =
      ((1 / Real.sqrt (hilbertKLEigenvalues μ D_s uLin l)) * hilbertKLEigenvalues μ D_s uLin l) *
        ∑ i : Fin d, (hH.eigenvectorBasis k) i * (hH.eigenvectorBasis l) i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_uLin_mul_hilbertKLEigenfuncs hLp i l]; ring
  have horth_vec : ∑ i : Fin d, (hH.eigenvectorBasis k) i * (hH.eigenvectorBasis l) i =
      if k = l then 1 else 0 := by
    have hi := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal k l
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hi
    simpa only [mul_comm] using hi
  rw [hsum, horth_vec]; split_ifs with hkl
  · subst hkl; have hpk : 0 < hilbertKLEigenvalues μ D_s uLin k := hpos.eigenvalues_pos k
    calc (1 / Real.sqrt (hilbertKLEigenvalues μ D_s uLin k)) *
          ((1 / Real.sqrt (hilbertKLEigenvalues μ D_s uLin k) *
            hilbertKLEigenvalues μ D_s uLin k) * 1)
        = hilbertKLEigenvalues μ D_s uLin k /
            (Real.sqrt (hilbertKLEigenvalues μ D_s uLin k) *
              Real.sqrt (hilbertKLEigenvalues μ D_s uLin k)) := by ring
      _ = 1 := by rw [Real.mul_self_sqrt hpk.le, div_self hpk.ne']
  · ring

private lemma isCovarianceEigenpair_hilbertKLEigenfuncs {μ : Measure X} {D_s : Set X} {d : ℕ}
    {uLin : Fin d → X → ℝ} (hLp : ∀ i : Fin d, MemLp (uLin i) 2 (μ.restrict D_s)) (k : Fin d) :
    IsCovarianceEigenpair μ D_s (subdomainGaussianCov uLin)
      (hilbertKLEigenvalues μ D_s uLin k) (hilbertKLEigenfuncs μ D_s uLin k) := by
  have hint : ∀ i : Fin d,
      IntegrableOn (fun x ↦ uLin i x * hilbertKLEigenfuncs μ D_s uLin k x) D_s μ :=
    fun i ↦ (hLp i).integrable_mul (memLp_hilbertKLEigenfuncs hLp k)
  rw [isCovarianceEigenpair_iff]; intro x₁ _
  have hrew : (fun x₂ : X ↦
        subdomainGaussianCov uLin x₁ x₂ * hilbertKLEigenfuncs μ D_s uLin k x₂) =
      fun x₂ ↦ ∑ i : Fin d, uLin i x₁ * (uLin i x₂ * hilbertKLEigenfuncs μ D_s uLin k x₂) := by
    ext x₂; rw [subdomainGaussianCov_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, integral_finsetSum _ fun i _ ↦ (hint i).const_mul _, hilbertKLEigenfuncs,
    ← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_const_mul, integral_uLin_mul_hilbertKLEigenfuncs hLp i k]; ring

/-- **Unconditional Subdomain Hilbert–Karhunen–Loève Eigenbasis Theorem**: given `uLin` in
`L²(D_s)` with positive-definite Gram matrix, there exist strictly positive eigenvalues `mu` and
`L²(D_s)`-orthonormal covariance eigenfunctions `phi` satisfying the trace energy identity. -/
theorem exists_hilbertKL_eigenbasis {μ : Measure X} {D_s : Set X} {d : ℕ} {uLin : Fin d → X → ℝ}
    (hLp : ∀ i : Fin d, MemLp (uLin i) 2 (μ.restrict D_s))
    (hpos : (subdomainGramMatrix μ D_s uLin).PosDef) :
    ∃ (mu : Fin d → ℝ) (phi : Fin d → X → ℝ),
      (∀ i : Fin d, 0 < mu i) ∧ IsL2OrthonormalOn μ D_s phi ∧
      (∀ i : Fin d, IsCovarianceEigenpair μ D_s (subdomainGaussianCov uLin) (mu i) (phi i)) ∧
      (∀ i : Fin d, ∀ x₂ ∈ D_s,
        ∫ x₁ in D_s, subdomainGaussianCov uLin x₁ x₂ * phi i x₁ ∂μ = mu i * phi i x₂) ∧
      (∑ i : Fin d, mu i = ∫ x in D_s, (∑ i : Fin d, (uLin i x) ^ 2) ∂μ) := by
  refine ⟨hilbertKLEigenvalues μ D_s uLin, hilbertKLEigenfuncs μ D_s uLin, hpos.eigenvalues_pos,
    isL2OrthonormalOn_hilbertKLEigenfuncs hLp hpos, isCovarianceEigenpair_hilbertKLEigenfuncs hLp,
    fun i x₂ hx₂ ↦ ?_, ?_⟩
  · simp_rw [subdomainGaussianCov_symm uLin _ x₂]
    exact isCovarianceEigenpair_iff.mp (isCovarianceEigenpair_hilbertKLEigenfuncs hLp i) x₂ hx₂
  · let hH := isHermitian_subdomainGramMatrix μ D_s uLin
    have htr : (subdomainGramMatrix μ D_s uLin).trace = ∑ i : Fin d, hH.eigenvalues i := by
      simpa using hH.trace_eq_sum_eigenvalues
    have hint : ∀ i : Fin d, IntegrableOn (fun x ↦ (uLin i x) ^ 2) D_s μ :=
      fun i ↦ (hLp i).integrable_sq
    rw [hilbertKLEigenvalues, ← htr, Matrix.trace]
    simp only [Matrix.diag_apply, subdomainGramMatrix_apply, ← sq]
    exact (integral_finsetSum Finset.univ fun i _ ↦ hint i).symm

end SubdomainHilbertKL

/-- Non-vacuity benchmark in every dimension `d : ℕ` on `stdGaussianPi 1`. -/
theorem posDef_subdomainGramMatrix_hermiteBenchmark (d : ℕ) :
    (∀ i : Fin d, MemLp (hermiteChaosPoly (fun _ : Fin 1 ↦ i.1 + 1)) 2
      ((stdGaussianPi 1).restrict Set.univ)) ∧
    (subdomainGramMatrix (stdGaussianPi 1) Set.univ
      (fun i : Fin d ↦ hermiteChaosPoly (fun _ : Fin 1 ↦ i.1 + 1))).PosDef := by
  refine ⟨fun i ↦ by simpa using memLp_two_hermiteChaosPoly (fun _ : Fin 1 ↦ i.1 + 1), ?_⟩
  have hdiag : subdomainGramMatrix (stdGaussianPi 1) Set.univ
      (fun i : Fin d ↦ hermiteChaosPoly (fun _ : Fin 1 ↦ i.1 + 1)) = 1 := by
    ext i j; simp only [subdomainGramMatrix_apply, Measure.restrict_univ, Matrix.one_apply]
    rw [integral_hermiteChaosPoly_mul]
    have heq : ((fun _ : Fin 1 ↦ i.1 + 1) = fun _ : Fin 1 ↦ j.1 + 1) ↔ i = j :=
      ⟨fun h ↦ Fin.ext (Nat.add_right_cancel (congrFun h 0)), fun h ↦ h ▸ rfl⟩
    simp [heq]
  rw [hdiag]; exact Matrix.PosDef.one

/-! ### 2. Basis Adaptation Isometry, Hilbert–KL Reconstruction, and Gaussian Law Invariance -/

section BasisAdaptationIsometry

variable {X : Type*} [MeasurableSpace X]

/-- Subdomain basis adaptation matrix `(A_s)_{ij} = (1 / √(mu i)) * ∫ x in D_s, uLin j * phi i`. -/
def basisAdaptMatrix (μ : Measure X) (D_s : Set X) {d : ℕ} (uLin : Fin d → X → ℝ) (mu : Fin d → ℝ)
    (phi : Fin d → X → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (1 / Real.sqrt (mu i)) * ∫ x in D_s, uLin j x * phi i x ∂μ

/-- Definitional expansion of `basisAdaptMatrix`. -/
theorem basisAdaptMatrix_def (μ : Measure X) (D_s : Set X) {d : ℕ} (uLin : Fin d → X → ℝ)
    (mu : Fin d → ℝ) (phi : Fin d → X → ℝ) : basisAdaptMatrix μ D_s uLin mu phi =
      Matrix.of fun i j ↦ (1 / Real.sqrt (mu i)) * ∫ x in D_s, uLin j x * phi i x ∂μ := by rfl

/-- Entrywise evaluation of `basisAdaptMatrix`. -/
@[simp, grind =]
theorem basisAdaptMatrix_apply (μ : Measure X) (D_s : Set X) {d : ℕ} (uLin : Fin d → X → ℝ)
    (mu : Fin d → ℝ) (phi : Fin d → X → ℝ) (i j : Fin d) :
    basisAdaptMatrix μ D_s uLin mu phi i j =
      (1 / Real.sqrt (mu i)) * ∫ x in D_s, uLin j x * phi i x ∂μ := by rfl

end BasisAdaptationIsometry

/-- Subdomain-adapted Gaussian coordinate vector `η^s = A_s *ᵥ ξ`. -/
def adaptedGaussianVec {d : ℕ} (A_s : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) : Fin d → ℝ :=
  A_s.mulVec ξ

/-- Definitional expansion of `adaptedGaussianVec`. -/
theorem adaptedGaussianVec_def {d : ℕ} (A_s : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) :
    adaptedGaussianVec A_s ξ = A_s.mulVec ξ := by rfl

/-- Coordinatewise evaluation of `adaptedGaussianVec`. -/
@[simp, grind =]
theorem adaptedGaussianVec_apply {d : ℕ} (A_s : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ)
    (i : Fin d) : adaptedGaussianVec A_s ξ i = ∑ j : Fin d, A_s i j * ξ j := by rfl

section BasisAdaptationProperties

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {D_s : Set X} {d : ℕ}

/-- **Integral Projection Identity**: projecting `subdomainGaussianSol D_s u0 uLin · ξ - u0_s`
against `(1 / √(mu i)) * phi i` over measurable `D_s` yields `adaptedGaussianVec A_s ξ i`. -/
theorem integral_subdomainGaussianSol_mul_phi_eq_adaptedGaussianVec (hDs : MeasurableSet D_s)
    {u0 u0_s : X → ℝ} (hu0 : ∀ x ∈ D_s, u0_s x = u0 x) (uLin : Fin d → X → ℝ) (mu : Fin d → ℝ)
    (phi : Fin d → X → ℝ) {i : Fin d}
    (hint : ∀ j : Fin d, IntegrableOn (fun x ↦ uLin j x * phi i x) D_s μ) (ξ : Fin d → ℝ) :
    (1 / Real.sqrt (mu i)) *
        ∫ x in D_s, (subdomainGaussianSol D_s u0 uLin x ξ - u0_s x) * phi i x ∂μ =
      adaptedGaussianVec (basisAdaptMatrix μ D_s uLin mu phi) ξ i := by
  have hcongr : Set.EqOn (fun x : X ↦ (subdomainGaussianSol D_s u0 uLin x ξ - u0_s x) * phi i x)
      (fun x : X ↦ ∑ j : Fin d, ξ j * (uLin j x * phi i x)) D_s := fun x hx ↦ by
    dsimp only; rw [subdomainGaussianSol_of_mem u0 uLin hx, hu0 x hx, gaussianPartSol_sub_mean,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [setIntegral_congr_fun hDs hcongr, integral_finsetSum _ fun j _ ↦ (hint j).const_mul (ξ j),
    Finset.mul_sum, adaptedGaussianVec_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, basisAdaptMatrix_apply]; ring

private lemma ae_eq_restrict_of_aeStronglyMeasurable_of_eqOn {f g : X → ℝ}
    (hf : AEStronglyMeasurable f (μ.restrict D_s)) (hg : AEStronglyMeasurable g (μ.restrict D_s))
    (hfg : ∀ x ∈ D_s, f x = g x) : f =ᵐ[μ.restrict D_s] g := by
  have hnull : NullMeasurableSet {x : X | f x = g x} (μ.restrict D_s) := by
    rw [show {x : X | f x = g x} = (f - g) ⁻¹' {(0 : ℝ)} by ext x; simp [sub_eq_zero]]
    exact (hf.sub hg).aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 0)
  exact (ae_restrict_iff₀ hnull).mpr (ae_of_all μ hfg)

/-- **Basis Adaptation Orthogonality (`A_s * A_sᵀ = 1`)** for `basisAdaptMatrix`. -/
theorem basisAdaptMatrix_mul_transpose {uLin : Fin d → X → ℝ} {mu : Fin d → ℝ} {phi : Fin d → X → ℝ}
    (hLp : ∀ k : Fin d, MemLp (uLin k) 2 (μ.restrict D_s)) (hmu : ∀ i : Fin d, 0 < mu i)
    (hortho : IsL2OrthonormalOn μ D_s phi)
    (heig : ∀ i : Fin d, IsCovarianceEigenpair μ D_s (subdomainGaussianCov uLin) (mu i) (phi i)) :
    basisAdaptMatrix μ D_s uLin mu phi * (basisAdaptMatrix μ D_s uLin mu phi).transpose = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, basisAdaptMatrix_apply]
  have hint_up : ∀ k m : Fin d, IntegrableOn (fun x ↦ uLin k x * phi m x) D_s μ :=
    fun k m ↦ (hLp k).integrable_mul (hortho.memLp m)
  have hpull1 : (∑ k : Fin d,
        ((1 / Real.sqrt (mu i)) * ∫ x in D_s, uLin k x * phi i x ∂μ) *
          ((1 / Real.sqrt (mu j)) * ∫ y in D_s, uLin k y * phi j y ∂μ)) =
      ((1 / Real.sqrt (mu i)) * (1 / Real.sqrt (mu j))) * ∫ y in D_s,
        (∑ k : Fin d, (∫ x in D_s, uLin k x * phi i x ∂μ) * (uLin k y * phi j y)) ∂μ := by
    rw [integral_finsetSum _ fun k _ ↦ (hint_up k j).const_mul _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring
  have hae : (fun y : X ↦ ∑ k : Fin d, (∫ x in D_s, uLin k x * phi i x ∂μ) * (uLin k y * phi j y))
      =ᵐ[μ.restrict D_s] (fun y : X ↦ mu i * (phi i y * phi j y)) := by
    have hint_ij : IntegrableOn (fun y ↦ phi i y * phi j y) D_s μ := hortho.integrableOn_mul i j
    refine ae_eq_restrict_of_aeStronglyMeasurable_of_eqOn
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        (hint_up k j).aestronglyMeasurable.const_mul _)
      (hint_ij.aestronglyMeasurable.const_mul (mu i)) fun y hy ↦ ?_
    have hcov_y : (∑ k : Fin d, (∫ x in D_s, uLin k x * phi i x ∂μ) * (uLin k y * phi j y)) =
        phi j y * ∫ x in D_s, subdomainGaussianCov uLin y x * phi i x ∂μ := by
      have hrew : (fun x : X ↦ subdomainGaussianCov uLin y x * phi i x) =
          fun x ↦ ∑ k : Fin d, uLin k y * (uLin k x * phi i x) := by
        ext x; rw [subdomainGaussianCov_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew, integral_finsetSum _ fun k _ ↦ (hint_up k i).const_mul (uLin k y), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring
    rw [hcov_y, isCovarianceEigenpair_iff.mp (heig i) y hy]; ring
  rw [hpull1, integral_congr_ae hae, integral_const_mul, hortho.integral_mul i j]
  split_ifs with hij
  · subst hij
    calc ((1 / Real.sqrt (mu i)) * (1 / Real.sqrt (mu i))) * (mu i * 1)
        = mu i / (Real.sqrt (mu i) * Real.sqrt (mu i)) := by ring
      _ = 1 := by rw [Real.mul_self_sqrt (hmu i).le, div_self (hmu i).ne']
  · ring

/-- **Transpose Orthogonality (`A_sᵀ * A_s = 1`)** of `basisAdaptMatrix`. -/
theorem transpose_mul_basisAdaptMatrix {uLin : Fin d → X → ℝ} {mu : Fin d → ℝ} {phi : Fin d → X → ℝ}
    (hLp : ∀ k : Fin d, MemLp (uLin k) 2 (μ.restrict D_s)) (hmu : ∀ i : Fin d, 0 < mu i)
    (hortho : IsL2OrthonormalOn μ D_s phi)
    (heig : ∀ i : Fin d, IsCovarianceEigenpair μ D_s (subdomainGaussianCov uLin) (mu i) (phi i)) :
    (basisAdaptMatrix μ D_s uLin mu phi).transpose * basisAdaptMatrix μ D_s uLin mu phi = 1 :=
  mul_eq_one_comm.mp (basisAdaptMatrix_mul_transpose hLp hmu hortho heig)

/-- **Orthogonal Inverse Formula (`A_s⁻¹ = A_sᵀ`)** for `basisAdaptMatrix`. -/
theorem basisAdaptMatrix_inv {uLin : Fin d → X → ℝ} {mu : Fin d → ℝ} {phi : Fin d → X → ℝ}
    (hLp : ∀ k : Fin d, MemLp (uLin k) 2 (μ.restrict D_s)) (hmu : ∀ i : Fin d, 0 < mu i)
    (hortho : IsL2OrthonormalOn μ D_s phi)
    (heig : ∀ i : Fin d, IsCovarianceEigenpair μ D_s (subdomainGaussianCov uLin) (mu i) (phi i)) :
    (basisAdaptMatrix μ D_s uLin mu phi)⁻¹ = (basisAdaptMatrix μ D_s uLin mu phi).transpose :=
  Matrix.inv_eq_right_inv (basisAdaptMatrix_mul_transpose hLp hmu hortho heig)

/-- Pointwise Fredholm representation `√(mu i) * phi i x = ∑ k, A_s i k * uLin k x` on `D_s`. -/
theorem sqrt_mul_phi_eq_sum_basisAdaptMatrix {uLin : Fin d → X → ℝ} {mu : Fin d → ℝ}
    {phi : Fin d → X → ℝ} (hLp : ∀ k : Fin d, MemLp (uLin k) 2 (μ.restrict D_s))
    (hmu : ∀ i : Fin d, 0 < mu i) (hortho : IsL2OrthonormalOn μ D_s phi)
    (heig : ∀ i : Fin d, IsCovarianceEigenpair μ D_s (subdomainGaussianCov uLin) (mu i) (phi i))
    (i : Fin d) {x : X} (hx : x ∈ D_s) :
    Real.sqrt (mu i) * phi i x =
      ∑ k : Fin d, basisAdaptMatrix μ D_s uLin mu phi i k * uLin k x := by
  have hne_sqrt : Real.sqrt (mu i) ≠ 0 := Real.sqrt_ne_zero'.mpr (hmu i)
  have hint : ∀ k : Fin d, IntegrableOn (fun x₂ ↦ uLin k x₂ * phi i x₂) D_s μ :=
    fun k ↦ (hLp k).integrable_mul (hortho.memLp i)
  have heq_eig := isCovarianceEigenpair_iff.mp (heig i) x hx
  have hrew : (fun x₂ : X ↦ subdomainGaussianCov uLin x x₂ * phi i x₂) =
      fun x₂ ↦ ∑ k : Fin d, uLin k x * (uLin k x₂ * phi i x₂) := by
    ext x₂; rw [subdomainGaussianCov_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, integral_finsetSum _ fun k _ ↦ (hint k).const_mul _] at heq_eig
  have hsum : (∑ k : Fin d, ∫ x₂ in D_s, uLin k x * (uLin k x₂ * phi i x₂) ∂μ) =
      Real.sqrt (mu i) * ∑ k : Fin d, basisAdaptMatrix μ D_s uLin mu phi i k * uLin k x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, basisAdaptMatrix_apply]; field_simp [hne_sqrt]
  have hmu_sq : mu i * phi i x = Real.sqrt (mu i) * (Real.sqrt (mu i) * phi i x) := by
    rw [← mul_assoc, Real.mul_self_sqrt (hmu i).le]
  rw [hsum, hmu_sq] at heq_eig; exact (mul_right_inj' hne_sqrt).mp heq_eig.symm

/-- **Exact Pointwise Subdomain Hilbert–KL Reconstruction** on `x ∈ D_s`. -/
theorem subdomainGaussianSol_eq_hilbertKL {u0 u0_s : X → ℝ} (hu0 : ∀ x ∈ D_s, u0_s x = u0 x)
    {uLin : Fin d → X → ℝ} {mu : Fin d → ℝ} {phi : Fin d → X → ℝ}
    (hLp : ∀ k : Fin d, MemLp (uLin k) 2 (μ.restrict D_s)) (hmu : ∀ i : Fin d, 0 < mu i)
    (hortho : IsL2OrthonormalOn μ D_s phi)
    (heig : ∀ i : Fin d, IsCovarianceEigenpair μ D_s (subdomainGaussianCov uLin) (mu i) (phi i))
    {x : X} (hx : x ∈ D_s) (ξ : Fin d → ℝ) :
    subdomainGaussianSol D_s u0 uLin x ξ = u0_s x + ∑ i : Fin d,
      Real.sqrt (mu i) * phi i x *
        adaptedGaussianVec (basisAdaptMatrix μ D_s uLin mu phi) ξ i := by
  have hAtA := transpose_mul_basisAdaptMatrix hLp hmu hortho heig
  have hcol : ∀ j : Fin d,
      ∑ i : Fin d, Real.sqrt (mu i) * phi i x * basisAdaptMatrix μ D_s uLin mu phi i j =
        uLin j x := fun j ↦ by
    simp_rw [sqrt_mul_phi_eq_sum_basisAdaptMatrix hLp hmu hortho heig _ hx, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ k : Fin d,
        (∑ i : Fin d, basisAdaptMatrix μ D_s uLin mu phi i k * uLin k x *
            basisAdaptMatrix μ D_s uLin mu phi i j) =
          ((basisAdaptMatrix μ D_s uLin mu phi).transpose *
            basisAdaptMatrix μ D_s uLin mu phi) j k * uLin k x := fun k ↦ by
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply]; ring
    simp_rw [h1, hAtA, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ j, ite_eq_left (Finset.mem_univ j)]
  rw [subdomainGaussianSol_of_mem u0 uLin hx, gaussianPartSol_def, hu0 x hx]; congr 1
  simp_rw [adaptedGaussianVec_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm
  rw [← hcol j, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

end BasisAdaptationProperties

/-- Euclidean norm preservation `∑ i, (adaptedGaussianVec A_s ξ i) ^ 2 = ∑ i, ξ i ^ 2`. -/
theorem sum_sq_adaptedGaussianVec {d : ℕ} {A_s : Matrix (Fin d) (Fin d) ℝ}
    (hA : A_s * A_s.transpose = 1) (ξ : Fin d → ℝ) :
    ∑ i : Fin d, (adaptedGaussianVec A_s ξ i) ^ 2 = ∑ i : Fin d, (ξ i) ^ 2 := by
  have hAtA : A_s.transpose * A_s = 1 := mul_eq_one_comm.mp hA
  have hexp : (∑ i : Fin d, (adaptedGaussianVec A_s ξ i) ^ 2) =
      ∑ j : Fin d, ∑ k : Fin d, (A_s.transpose * A_s) j k * (ξ j * ξ k) := by
    simp_rw [adaptedGaussianVec_apply, sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply]; ring
  rw [hexp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [hAtA, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ j, ite_eq_left (Finset.mem_univ j), sq]

private def adaptedGaussianMeasurableEquiv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A * A.transpose = 1) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) where
  toFun := adaptedGaussianVec A
  invFun := adaptedGaussianVec A.transpose
  left_inv ξ := by
    rw [adaptedGaussianVec_def, adaptedGaussianVec_def, Matrix.mulVec_mulVec,
      mul_eq_one_comm.mp hA, Matrix.one_mulVec]
  right_inv η := by
    rw [adaptedGaussianVec_def, adaptedGaussianVec_def, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  measurable_toFun := by
    rw [measurable_pi_iff]; intro i
    change Measurable fun ξ : Fin d → ℝ ↦ ∑ j : Fin d, A i j * ξ j; fun_prop
  measurable_invFun := by
    rw [measurable_pi_iff]; intro i
    change Measurable fun ξ : Fin d → ℝ ↦ ∑ j : Fin d, A.transpose i j * ξ j; fun_prop

/-- **Standard Multivariate Gaussian Invariance**: `(stdGaussianPi d).map (adaptedGaussianVec A) =
stdGaussianPi d` for any `A` satisfying `A * Aᵀ = 1`. -/
theorem map_adaptedGaussianVec_stdGaussianPi {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * A.transpose = 1) : (stdGaussianPi d).map (adaptedGaussianVec A) = stdGaussianPi d :=
  by
  have hpi : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) =
      (stdGaussianPi d).map (WithLp.toLp 2) := by
    simpa [stdGaussianPi_def] using
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin d))
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one A 0
  simp only [map_zero, add_zero, Matrix.mul_one, hA] at haff; rw [hpi] at haff
  have hmap := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦ ν.map WithLp.ofLp) haff
  dsimp only at hmap
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at hmap
  have hlhs : ((WithLp.ofLp ∘ fun x ↦ A.toEuclideanLin x) ∘ WithLp.toLp 2) = adaptedGaussianVec A :=
    by ext ξ i; simp [Matrix.mulVec, dotProduct]
  have hrhs : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin d → ℝ) → (Fin d → ℝ)) = id := rfl
  rwa [hlhs, hrhs, Measure.map_id] at hmap

/-- Expectation invariance under `adaptedGaussianVec A` when `A * Aᵀ = 1`. -/
theorem integral_adaptedGaussianVec_stdGaussianPi {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * A.transpose = 1) (f : (Fin d → ℝ) → ℝ) :
    ∫ ξ, f (adaptedGaussianVec A ξ) ∂stdGaussianPi d = ∫ η, f η ∂stdGaussianPi d := by
  let e := adaptedGaussianMeasurableEquiv A hA
  have h1 := integral_map_equiv (μ := stdGaussianPi d) e f
  have hmap : (stdGaussianPi d).map e = stdGaussianPi d := map_adaptedGaussianVec_stdGaussianPi hA
  rw [hmap] at h1; exact h1.symm

/-- Expectation invariance under `Aᵀ *ᵥ η` whenever `A * Aᵀ = 1`. -/
theorem integral_transpose_mulVec_stdGaussianPi {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * A.transpose = 1) (f : (Fin d → ℝ) → ℝ) :
    ∫ η, f (A.transpose.mulVec η) ∂stdGaussianPi d = ∫ ξ, f ξ ∂stdGaussianPi d :=
  integral_adaptedGaussianVec_stdGaussianPi (by
    rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hA) f

/-! ### 3. Rotated Full Chaos Representation and Non-Intrusive Reduced Collocation -/

section RotatedChaosAndCollocation

variable {X : Type*}

/-- Rotated polynomial chaos mean `u_0^A(x) = ∫ η, u x (Aᵀ η) ∂stdGaussianPi d`. -/
def rotatedPCMean {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : X → (Fin d → ℝ) → ℝ) (x : X) : ℝ :=
  ∫ η, u x (A.transpose.mulVec η) ∂stdGaussianPi d

/-- Definitional expansion of `rotatedPCMean`. -/
theorem rotatedPCMean_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : X → (Fin d → ℝ) → ℝ)
    (x : X) : rotatedPCMean A u x = ∫ η, u x (A.transpose.mulVec η) ∂stdGaussianPi d := by rfl

/-- Rotated polynomial chaos Galerkin coefficient `u_α^A(x)`. -/
def rotatedPCCoeff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : X → (Fin d → ℝ) → ℝ)
    (α : Fin d → ℕ) (x : X) : ℝ :=
  ∫ η, u x (A.transpose.mulVec η) * hermiteChaosPoly α η ∂stdGaussianPi d

/-- Definitional expansion of `rotatedPCCoeff`. -/
theorem rotatedPCCoeff_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : X → (Fin d → ℝ) → ℝ)
    (α : Fin d → ℕ) (x : X) : rotatedPCCoeff A u α x =
      ∫ η, u x (A.transpose.mulVec η) * hermiteChaosPoly α η ∂stdGaussianPi d := by rfl

/-- When `A * Aᵀ = 1`, `rotatedPCMean A u x = ∫ ξ, u x ξ ∂stdGaussianPi d`. -/
theorem rotatedPCMean_eq_integral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * A.transpose = 1)
    (u : X → (Fin d → ℝ) → ℝ) (x : X) : rotatedPCMean A u x = ∫ ξ, u x ξ ∂stdGaussianPi d :=
  integral_transpose_mulVec_stdGaussianPi hA (u x)

/-- Mean invariance `rotatedPCMean A (pcExpansion p u0 uCoeff) x = u0 x` when `A * Aᵀ = 1`. -/
theorem rotatedPCMean_pcExpansion {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * A.transpose = 1)
    (p : ℕ) (u0 : X → ℝ) (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) :
    rotatedPCMean A (pcExpansion p u0 uCoeff) x = u0 x := by
  rw [rotatedPCMean_eq_integral hA, integral_pcExpansion]

private def mvPolyLinearSubst {d r : ℕ} (M : Matrix (Fin d) (Fin r) ℝ)
    (P : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin r) ℝ :=
  MvPolynomial.aeval (fun i : Fin d ↦ ∑ j : Fin r, MvPolynomial.C (M i j) * MvPolynomial.X j) P
private lemma aeval_mvPolyLinearSubst {d r : ℕ} (M : Matrix (Fin d) (Fin r) ℝ)
    (P : MvPolynomial (Fin d) ℝ) (η : Fin r → ℝ) :
    MvPolynomial.aeval η (mvPolyLinearSubst M P) = MvPolynomial.aeval (M.mulVec η) P := by
  have hhom : (MvPolynomial.aeval η).comp (MvPolynomial.aeval
      (fun i : Fin d ↦ ∑ j : Fin r, MvPolynomial.C (M i j) * MvPolynomial.X j)) =
      MvPolynomial.aeval (M.mulVec η) := by
    apply MvPolynomial.algHom_ext; intro i; simp [Matrix.mulVec, dotProduct]
  exact AlgHom.congr_fun hhom P
private lemma totalDegree_mvPolyLinearSubst_le {d r : ℕ} (M : Matrix (Fin d) (Fin r) ℝ)
    (P : MvPolynomial (Fin d) ℝ) : (mvPolyLinearSubst M P).totalDegree ≤ P.totalDegree := by
  let f : Fin d → MvPolynomial (Fin r) ℝ :=
    fun i ↦ ∑ j : Fin r, MvPolynomial.C (M i j) * MvPolynomial.X j
  have hf_pow : ∀ (i : Fin d) (k : ℕ), ((f i) ^ k).totalDegree ≤ k := fun i k ↦ by
    have hf1 : (f i).totalDegree ≤ 1 := (MvPolynomial.totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun _ _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
        (by simp [MvPolynomial.totalDegree_C]))
    induction k with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hexp : mvPolyLinearSubst M P =
      ∑ α ∈ P.support, MvPolynomial.C (P.coeff α) * ∏ i : Fin d, (f i) ^ (α i) := by
    change MvPolynomial.aeval f P = _; conv_lhs => rw [← P.support_sum_monomial_coeff]
    rw [map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      ← MvPolynomial.C_eq_smul_one]
  rw [hexp]; refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
  have hsupp_eq : (∑ i : Fin d, α i) = α.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum, ← Finset.sum_subset (Finset.subset_univ α.support)
      (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ ↦
    hf_pow i (α i)).trans (hsupp_eq.trans_le (MvPolynomial.le_totalDegree hα)))
private def pcExpansionLiftMvPoly {d : ℕ} (p : ℕ) (u0 : X → ℝ) (uCoeff : (Fin d → ℕ) → X → ℝ)
    (x : X) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (u0 x) +
    ∑ α ∈ pcNonconstIndexSet d p, MvPolynomial.C (uCoeff α x) * hermiteChaosMvPoly α
private lemma aeval_pcExpansionLiftMvPoly {d : ℕ} (p : ℕ) (u0 : X → ℝ)
    (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) (ξ : Fin d → ℝ) :
    MvPolynomial.aeval ξ (pcExpansionLiftMvPoly p u0 uCoeff x) = pcExpansion p u0 uCoeff x ξ := by
  rw [pcExpansionLiftMvPoly, pcExpansion_def, map_add, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, map_sum]; congr 1
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      aeval_hermiteChaosMvPoly]
private lemma totalDegree_pcExpansionLiftMvPoly_le {d : ℕ} (p : ℕ) (u0 : X → ℝ)
    (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) :
    (pcExpansionLiftMvPoly p u0 uCoeff x).totalDegree ≤ p :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) <|
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (totalDegree_hermiteChaosMvPoly_le α).trans (mem_pcNonconstIndexSet_iff.mp hα).2)))

/-- Pointwise Hermite expansion of `η ↦ pcExpansion p u0 uCoeff x (Aᵀ *ᵥ η)`. -/
theorem pcExpansion_transpose_mulVec_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : ℕ)
    (u0 : X → ℝ) (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) (η : Fin d → ℝ) :
    pcExpansion p u0 uCoeff x (A.transpose.mulVec η) =
      pcExpansion p (rotatedPCMean A (pcExpansion p u0 uCoeff))
        (rotatedPCCoeff A (pcExpansion p u0 uCoeff)) x η := by
  let Q := mvPolyLinearSubst A.transpose (pcExpansionLiftMvPoly p u0 uCoeff x)
  have hQ_deg : Q.totalDegree ≤ p := (totalDegree_mvPolyLinearSubst_le A.transpose _).trans
    (totalDegree_pcExpansionLiftMvPoly_le p u0 uCoeff x)
  rcases exists_hermiteChaos_expansion_of_totalDegree_le Q hQ_deg with ⟨c0, c, hc⟩
  have hpt : ∀ ζ : Fin d → ℝ, pcExpansion p u0 uCoeff x (A.transpose.mulVec ζ) =
      pcExpansion p (fun _ ↦ c0) (fun α _ ↦ c α) x ζ := fun ζ ↦ by
    have h1 := hc ζ; rw [aeval_mvPolyLinearSubst, aeval_pcExpansionLiftMvPoly] at h1
    conv_rhs => rw [pcExpansion_def]
    exact h1
  have hc0 : rotatedPCMean A (pcExpansion p u0 uCoeff) x = c0 := by
    rw [rotatedPCMean_def]; simp_rw [hpt]; exact integral_pcExpansion p (fun _ ↦ c0) _ x
  have hcα : ∀ α ∈ pcNonconstIndexSet d p,
      rotatedPCCoeff A (pcExpansion p u0 uCoeff) α x = c α := fun α hα ↦ by
    rw [rotatedPCCoeff_def]; simp_rw [hpt]
    exact integral_pcExpansion_mul_hermiteChaosPoly (fun _ ↦ c0) (fun β _ ↦ c β) x hα
  rw [hpt η, pcExpansion_def, pcExpansion_def, hc0]; congr 1
  exact Finset.sum_congr rfl fun α hα ↦ by rw [hcα α hα]

/-- **Exact Rotated Polynomial Chaos Identity** under `A * Aᵀ = 1`. -/
theorem pcExpansion_eq_rotatedPC {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * A.transpose = 1)
    (p : ℕ) (u0 : X → ℝ) (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) (ξ : Fin d → ℝ) :
    pcExpansion p u0 uCoeff x ξ = pcExpansion p (rotatedPCMean A (pcExpansion p u0 uCoeff))
      (rotatedPCCoeff A (pcExpansion p u0 uCoeff)) x (adaptedGaussianVec A ξ) := by
  have hinv : A.transpose.mulVec (adaptedGaussianVec A ξ) = ξ := by
    rw [adaptedGaussianVec_def, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hA, Matrix.one_mulVec]
  conv_lhs => rw [← hinv]
  exact pcExpansion_transpose_mulVec_eq A p u0 uCoeff x (adaptedGaussianVec A ξ)

/-- **Parseval Variance Invariance** under orthogonal basis rotation `A * Aᵀ = 1`. -/
theorem sum_sq_rotatedPCCoeff_pcExpansion {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * A.transpose = 1) (p : ℕ) (u0 : X → ℝ) (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) :
    ∑ α ∈ pcNonconstIndexSet d p, (rotatedPCCoeff A (pcExpansion p u0 uCoeff) α x) ^ 2 =
      ∑ α ∈ pcNonconstIndexSet d p, (uCoeff α x) ^ 2 := by
  rw [← variance_pcExpansion p (rotatedPCMean A (pcExpansion p u0 uCoeff))
    (rotatedPCCoeff A (pcExpansion p u0 uCoeff)) x]
  have hpt : ∀ η : Fin d → ℝ,
      (pcExpansion p (rotatedPCMean A (pcExpansion p u0 uCoeff))
          (rotatedPCCoeff A (pcExpansion p u0 uCoeff)) x η -
        rotatedPCMean A (pcExpansion p u0 uCoeff) x) ^ 2 =
      (pcExpansion p u0 uCoeff x (A.transpose.mulVec η) - u0 x) ^ 2 := fun η ↦ by
    rw [← pcExpansion_transpose_mulVec_eq A p u0 uCoeff x η, rotatedPCMean_pcExpansion hA]
  simp_rw [hpt]
  rw [integral_transpose_mulVec_stdGaussianPi hA (fun ξ ↦ (pcExpansion p u0 uCoeff x ξ - u0 x) ^ 2),
    variance_pcExpansion p u0 uCoeff x]

end RotatedChaosAndCollocation

/-- The `d × r` submatrix `[A⁻¹]_r` consisting of the first `r` columns of `A⁻¹` (`r ≤ d`). -/
def firstColsInv {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hr : r ≤ d) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun i j ↦ (A⁻¹) i (Fin.castLE hr j)

/-- Definitional expansion of `firstColsInv`. -/
theorem firstColsInv_def {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hr : r ≤ d) :
    firstColsInv A hr = Matrix.of fun i j ↦ (A⁻¹) i (Fin.castLE hr j) := by rfl

/-- Entrywise evaluation of `firstColsInv`. -/
@[simp, grind =]
theorem firstColsInv_apply {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hr : r ≤ d) (i : Fin d)
    (j : Fin r) : firstColsInv A hr i j = (A⁻¹) i (Fin.castLE hr j) := by rfl

/-- When `A * Aᵀ = 1`, `firstColsInv A hr` consists of the first `r` columns of `Aᵀ`. -/
theorem firstColsInv_eq_of_mul_transpose_eq_one {d r : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * A.transpose = 1) (hr : r ≤ d) :
    firstColsInv A hr = Matrix.of fun i j ↦ A.transpose i (Fin.castLE hr j) := by
  rw [firstColsInv_def, Matrix.inv_eq_right_inv hA]

/-- Lifted `d`-dimensional collocation node `ξ_q^s = [A_s⁻¹]_r *ᵥ η_tilde_q^s`. -/
def liftedCollocNode {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hr : r ≤ d) (η_tilde : Fin r → ℝ) :
    Fin d → ℝ := (firstColsInv A hr).mulVec η_tilde

/-- Definitional expansion of `liftedCollocNode`. -/
theorem liftedCollocNode_def {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hr : r ≤ d)
    (η_tilde : Fin r → ℝ) : liftedCollocNode A hr η_tilde = (firstColsInv A hr).mulVec η_tilde :=
  by rfl

/-- Coordinatewise evaluation of `liftedCollocNode`. -/
@[simp, grind =]
theorem liftedCollocNode_apply {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hr : r ≤ d)
    (η_tilde : Fin r → ℝ) (i : Fin d) :
    liftedCollocNode A hr η_tilde i = ∑ j : Fin r, (A⁻¹) i (Fin.castLE hr j) * η_tilde j := by rfl

/-- Zero-padding of `η_tilde : Fin r → ℝ` into `Fin d → ℝ` (`r ≤ d`). -/
def zeroPadVec {r d : ℕ} (_hr : r ≤ d) (η_tilde : Fin r → ℝ) : Fin d → ℝ :=
  fun i ↦ if h : i.1 < r then η_tilde ⟨i.1, h⟩ else 0

/-- Definitional expansion of `zeroPadVec`. -/
theorem zeroPadVec_def {r d : ℕ} (hr : r ≤ d) (η_tilde : Fin r → ℝ) :
    zeroPadVec hr η_tilde = fun i ↦ if h : i.1 < r then η_tilde ⟨i.1, h⟩ else 0 := by rfl

/-- On `Fin.castLE hr j`, `zeroPadVec hr η_tilde` equals `η_tilde j`. -/
@[simp]
theorem zeroPadVec_castLE {r d : ℕ} (hr : r ≤ d) (η_tilde : Fin r → ℝ) (j : Fin r) :
    zeroPadVec hr η_tilde (Fin.castLE hr j) = η_tilde j := by simp [zeroPadVec_def, j.isLt]

/-- On tail coordinates `r ≤ i.1`, `zeroPadVec hr η_tilde i = 0`. -/
theorem zeroPadVec_of_ge {r d : ℕ} (hr : r ≤ d) (η_tilde : Fin r → ℝ) {i : Fin d} (hi : r ≤ i.1) :
    zeroPadVec hr η_tilde i = 0 := by rw [zeroPadVec_def]; exact dite_eq_right (Nat.not_lt.mpr hi)

private lemma filter_lt_eq_map_castLEEmb {r d : ℕ} (hr : r ≤ d) :
    (Finset.univ.filter fun i : Fin d ↦ i.1 < r) = Finset.univ.map (Fin.castLEEmb hr) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
  exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩

/-- When `A * Aᵀ = 1`, `liftedCollocNode A hr η_tilde = Aᵀ *ᵥ zeroPadVec hr η_tilde`. -/
theorem liftedCollocNode_eq_transpose_mulVec_zeroPadVec {d r : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * A.transpose = 1) (hr : r ≤ d) (η_tilde : Fin r → ℝ) :
    liftedCollocNode A hr η_tilde = A.transpose.mulVec (zeroPadVec hr η_tilde) := by
  ext i
  rw [liftedCollocNode_def, firstColsInv_eq_of_mul_transpose_eq_one hA hr, Matrix.mulVec,
    Matrix.mulVec, dotProduct, dotProduct,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d ↦ k.1 < r)]
  have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ ¬k.1 < r),
      A.transpose i k * zeroPadVec hr η_tilde k = 0 := Finset.sum_eq_zero fun k hk ↦ by
    rw [zeroPadVec_of_ge hr η_tilde (Nat.not_lt.mp (Finset.mem_filter.mp hk).2), mul_zero]
  rw [htail, add_zero, filter_lt_eq_map_castLEEmb hr, Finset.sum_map]; simp

/-- Non-intrusive reduced collocation projection formula. -/
def reducedCollocPCCoeff {X : Type*} {d r Q : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hr : r ≤ d)
    (pts : Fin Q → Fin r → ℝ) (wts : Fin Q → ℝ) (u : X → (Fin d → ℝ) → ℝ) (α : Fin r → ℕ)
    (x : X) : ℝ := ∑ q : Fin Q, u x (liftedCollocNode A hr (pts q)) * hermiteChaosPoly α (pts q) *
  wts q

/-- Definitional expansion of `reducedCollocPCCoeff`. -/
theorem reducedCollocPCCoeff_def {X : Type*} {d r Q : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hr : r ≤ d) (pts : Fin Q → Fin r → ℝ) (wts : Fin Q → ℝ) (u : X → (Fin d → ℝ) → ℝ)
    (α : Fin r → ℕ) (x : X) : reducedCollocPCCoeff A hr pts wts u α x =
      ∑ q : Fin Q, u x (liftedCollocNode A hr (pts q)) * hermiteChaosPoly α (pts q) * wts q := by
  rfl

/-- Under `IsGaussianExactQuad pts wts (2 * p)`, `reducedCollocPCCoeff` on `pcExpansion p u0 uCoeff`
equals the exact `r`-dimensional Gaussian integral of the lifted evaluation. -/
theorem reducedCollocPCCoeff_pcExpansion_eq_integral {X : Type*} {d r Q : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hr : r ≤ d) {pts : Fin Q → Fin r → ℝ} {wts : Fin Q → ℝ}
    {p : ℕ} (hquad : IsGaussianExactQuad pts wts (2 * p)) (u0 : X → ℝ)
    (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) {α : Fin r → ℕ} (hα : α ∈ pcMultiIndexSet r p) :
    reducedCollocPCCoeff A hr pts wts (pcExpansion p u0 uCoeff) α x =
      ∫ η_tilde, pcExpansion p u0 uCoeff x (liftedCollocNode A hr η_tilde) *
        hermiteChaosPoly α η_tilde ∂stdGaussianPi r := by
  let P := mvPolyLinearSubst (firstColsInv A hr) (pcExpansionLiftMvPoly p u0 uCoeff x) *
    hermiteChaosMvPoly α
  have hdeg : P.totalDegree ≤ 2 * p := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_mvPolyLinearSubst_le (firstColsInv A hr) _).trans
      (totalDegree_pcExpansionLiftMvPoly_le p u0 uCoeff x)
    have h2 := (totalDegree_hermiteChaosMvPoly_le α).trans (mem_pcMultiIndexSet_iff.mp hα)
    omega
  have hq := isGaussianExactQuad_iff.mp hquad P hdeg
  have hpt : ∀ η_tilde : Fin r → ℝ, MvPolynomial.aeval η_tilde P =
      pcExpansion p u0 uCoeff x (liftedCollocNode A hr η_tilde) * hermiteChaosPoly α η_tilde :=
    fun _ ↦ by
      rw [map_mul, aeval_mvPolyLinearSubst, aeval_pcExpansionLiftMvPoly, aeval_hermiteChaosMvPoly,
        liftedCollocNode_def]
  simp_rw [hpt] at hq; rwa [← reducedCollocPCCoeff_def] at hq

/-! ### 4. Multi-Index Error Decomposition and Zero-Padding Collocation Aliasing Analysis -/

/-- Subset $\mathcal{I}_1$ of nonconstant multi-indices supported in `{i : Fin d | i.1 < r}`. -/
def pureReducedIndices (d p r : ℕ) : Finset (Fin d → ℕ) :=
  (pcNonconstIndexSet d p).filter fun α ↦ ∀ i : Fin d, r ≤ i.1 → α i = 0

/-- Definitional expansion of `pureReducedIndices`. -/
theorem pureReducedIndices_def (d p r : ℕ) : pureReducedIndices d p r =
    (pcNonconstIndexSet d p).filter fun α ↦ ∀ i : Fin d, r ≤ i.1 → α i = 0 := by rfl

/-- Membership characterization for `pureReducedIndices`. -/
@[simp, grind =]
theorem mem_pureReducedIndices_iff {d p r : ℕ} {α : Fin d → ℕ} :
    α ∈ pureReducedIndices d p r ↔
      α ∈ pcNonconstIndexSet d p ∧ ∀ i : Fin d, r ≤ i.1 → α i = 0 := by
  simp [pureReducedIndices_def]

/-- Subset $\mathcal{I}_2$ of nonconstant multi-indices supported in `{i : Fin d | r ≤ i.1}`. -/
def pureTailIndices (d p r : ℕ) : Finset (Fin d → ℕ) :=
  (pcNonconstIndexSet d p).filter fun α ↦ ∀ i : Fin d, i.1 < r → α i = 0

/-- Definitional expansion of `pureTailIndices`. -/
theorem pureTailIndices_def (d p r : ℕ) : pureTailIndices d p r =
    (pcNonconstIndexSet d p).filter fun α ↦ ∀ i : Fin d, i.1 < r → α i = 0 := by rfl

/-- Membership characterization for `pureTailIndices`. -/
@[simp, grind =]
theorem mem_pureTailIndices_iff {d p r : ℕ} {α : Fin d → ℕ} :
    α ∈ pureTailIndices d p r ↔
      α ∈ pcNonconstIndexSet d p ∧ ∀ i : Fin d, i.1 < r → α i = 0 := by
  simp [pureTailIndices_def]

/-- Subset $\mathcal{I}_{12}$ of mixed multi-indices active on both `< r` and `≥ r`. -/
def mixedIndices (d p r : ℕ) : Finset (Fin d → ℕ) :=
  (pcNonconstIndexSet d p).filter fun α ↦
    (∃ i : Fin d, i.1 < r ∧ α i ≠ 0) ∧ (∃ j : Fin d, r ≤ j.1 ∧ α j ≠ 0)

/-- Definitional expansion of `mixedIndices`. -/
theorem mixedIndices_def (d p r : ℕ) : mixedIndices d p r = (pcNonconstIndexSet d p).filter
    fun α ↦ (∃ i : Fin d, i.1 < r ∧ α i ≠ 0) ∧ (∃ j : Fin d, r ≤ j.1 ∧ α j ≠ 0) := by rfl

/-- Membership characterization for `mixedIndices`. -/
@[simp, grind =]
theorem mem_mixedIndices_iff {d p r : ℕ} {α : Fin d → ℕ} :
    α ∈ mixedIndices d p r ↔ α ∈ pcNonconstIndexSet d p ∧
      (∃ i : Fin d, i.1 < r ∧ α i ≠ 0) ∧ (∃ j : Fin d, r ≤ j.1 ∧ α j ≠ 0) := by
  simp [mixedIndices_def]

/-- Disjointness of `pureReducedIndices` and `mixedIndices`. -/
theorem disjoint_pureReducedIndices_mixedIndices (d p r : ℕ) :
    Disjoint (pureReducedIndices d p r) (mixedIndices d p r) := by
  rw [Finset.disjoint_left]; intro α h1 h12
  rcases (mem_mixedIndices_iff.mp h12).2.2 with ⟨j, hj, hαj⟩
  exact hαj ((mem_pureReducedIndices_iff.mp h1).2 j hj)

/-- Disjointness of `pureReducedIndices` and `pureTailIndices`. -/
theorem disjoint_pureReducedIndices_pureTailIndices (d p r : ℕ) :
    Disjoint (pureReducedIndices d p r) (pureTailIndices d p r) := by
  rw [Finset.disjoint_left]; intro α h1 h2
  refine (mem_pcNonconstIndexSet_iff.mp (mem_pureReducedIndices_iff.mp h1).1).1 (funext fun i ↦ ?_)
  by_cases hi : i.1 < r
  · exact (mem_pureTailIndices_iff.mp h2).2 i hi
  · exact (mem_pureReducedIndices_iff.mp h1).2 i (Nat.not_lt.mp hi)

/-- Disjointness of `mixedIndices` and `pureTailIndices`. -/
theorem disjoint_mixedIndices_pureTailIndices (d p r : ℕ) :
    Disjoint (mixedIndices d p r) (pureTailIndices d p r) := by
  rw [Finset.disjoint_left]; intro α h12 h2
  rcases (mem_mixedIndices_iff.mp h12).2.1 with ⟨i, hi, hαi⟩
  exact hαi ((mem_pureTailIndices_iff.mp h2).2 i hi)

/-- Exhaustive decomposition `pureReducedIndices ∪ mixedIndices ∪ pureTailIndices =
pcNonconstIndexSet d p`. -/
theorem pureReduced_union_mixed_union_pureTail (d p r : ℕ) :
    pureReducedIndices d p r ∪ mixedIndices d p r ∪ pureTailIndices d p r =
      pcNonconstIndexSet d p := by
  ext α
  simp only [Finset.mem_union, mem_pureReducedIndices_iff, mem_mixedIndices_iff,
    mem_pureTailIndices_iff]
  refine ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun h ↦ ?_⟩
  by_cases htail : ∃ j : Fin d, r ≤ j.1 ∧ α j ≠ 0
  · by_cases hred : ∃ i : Fin d, i.1 < r ∧ α i ≠ 0
    · exact Or.inl (Or.inr ⟨h, hred, htail⟩)
    · push Not at hred; exact Or.inr ⟨h, hred⟩
  · push Not at htail; exact Or.inl (Or.inl ⟨h, htail⟩)

private lemma sum_pcNonconst_eq_add_three {M : Type*} [AddCommMonoid M] (d p r : ℕ)
    (g : (Fin d → ℕ) → M) :
    ∑ α ∈ pcNonconstIndexSet d p, g α = (∑ α ∈ pureReducedIndices d p r, g α) +
      (∑ α ∈ mixedIndices d p r, g α) + (∑ α ∈ pureTailIndices d p r, g α) := by
  have hd : Disjoint (pureReducedIndices d p r ∪ mixedIndices d p r) (pureTailIndices d p r) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_pureReducedIndices_pureTailIndices d p r,
        disjoint_mixedIndices_pureTailIndices d p r⟩
  rw [← pureReduced_union_mixed_union_pureTail d p r, Finset.sum_union hd,
    Finset.sum_union (disjoint_pureReducedIndices_mixedIndices d p r)]

/-- When `r = d`, `pureReducedIndices d p d = pcNonconstIndexSet d p`. -/
@[simp]
theorem pureReducedIndices_self (d p : ℕ) : pureReducedIndices d p d = pcNonconstIndexSet d p := by
  ext α; simp only [mem_pureReducedIndices_iff, and_iff_left_iff_imp]; intro _ i hi; omega

/-- When `r = d`, `mixedIndices d p d = ∅`. -/
@[simp]
theorem mixedIndices_self (d p : ℕ) : mixedIndices d p d = ∅ := by
  ext α; simp only [mem_mixedIndices_iff, Finset.notMem_empty, iff_false]
  rintro ⟨_, _, ⟨j, hj, _⟩⟩; omega

/-- When `r = d`, `pureTailIndices d p d = ∅`. -/
@[simp]
theorem pureTailIndices_self (d p : ℕ) : pureTailIndices d p d = ∅ := by
  ext α; simp only [mem_pureTailIndices_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hα, h0⟩; exact (mem_pcNonconstIndexSet_iff.mp hα).1 (funext fun i ↦ h0 i i.isLt)

/-- At polynomial order `p = 1`, `mixedIndices d 1 r = ∅`. -/
@[simp]
theorem mixedIndices_one (d r : ℕ) : mixedIndices d 1 r = ∅ := by
  ext α; simp only [mem_mixedIndices_iff, mem_pcNonconstIndexSet_iff, Finset.notMem_empty,
    iff_false]
  rintro ⟨⟨_, hsum⟩, ⟨i, hi, hαi⟩, ⟨j, hj, hαj⟩⟩
  have hij : i ≠ j := fun h ↦ by subst h; omega
  have hpair : α i + α j ≤ ∑ k : Fin d, α k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]; omega
  omega

/-- Zero-extension of `α_tilde : Fin r → ℕ` to `Fin d → ℕ` (`r ≤ d`). -/
def zeroExtendMultiIndex {r d : ℕ} (_hr : r ≤ d) (α_tilde : Fin r → ℕ) : Fin d → ℕ :=
  fun i ↦ if h : i.1 < r then α_tilde ⟨i.1, h⟩ else 0

/-- Restriction of `α : Fin d → ℕ` to its first `r` coordinates. -/
def restrictMultiIndex {r d : ℕ} (hr : r ≤ d) (α : Fin d → ℕ) : Fin r → ℕ :=
  fun j ↦ α (Fin.castLE hr j)

private lemma zeroExtendMultiIndex_castLE {r d : ℕ} (hr : r ≤ d) (α_tilde : Fin r → ℕ)
    (j : Fin r) : zeroExtendMultiIndex hr α_tilde (Fin.castLE hr j) = α_tilde j := by
  simp [zeroExtendMultiIndex, j.isLt]
private lemma zeroExtendMultiIndex_of_ge {r d : ℕ} (hr : r ≤ d) (α_tilde : Fin r → ℕ) {i : Fin d}
    (hi : r ≤ i.1) : zeroExtendMultiIndex hr α_tilde i = 0 := dite_eq_right (Nat.not_lt.mpr hi)
private lemma restrictMultiIndex_zeroExtendMultiIndex {r d : ℕ} (hr : r ≤ d) (α_tilde : Fin r → ℕ) :
    restrictMultiIndex hr (zeroExtendMultiIndex hr α_tilde) = α_tilde := by
  ext j; simp [restrictMultiIndex, zeroExtendMultiIndex_castLE]
private lemma sum_zeroExtendMultiIndex {r d : ℕ} (hr : r ≤ d) (α_tilde : Fin r → ℕ) :
    ∑ i : Fin d, zeroExtendMultiIndex hr α_tilde i = ∑ j : Fin r, α_tilde j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.1 < r)]
  have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬i.1 < r),
      zeroExtendMultiIndex hr α_tilde i = 0 := Finset.sum_eq_zero fun i hi ↦
    zeroExtendMultiIndex_of_ge hr α_tilde (Nat.not_lt.mp (Finset.mem_filter.mp hi).2)
  rw [htail, add_zero, filter_lt_eq_map_castLEEmb hr, Finset.sum_map]
  simp [Fin.castLEEmb_apply, zeroExtendMultiIndex_castLE]
private lemma zeroExtendMultiIndex_eq_zero_iff {r d : ℕ} (hr : r ≤ d) (α_tilde : Fin r → ℕ) :
    zeroExtendMultiIndex hr α_tilde = 0 ↔ α_tilde = 0 :=
  ⟨fun h ↦ funext fun j ↦ by
      simpa [restrictMultiIndex, zeroExtendMultiIndex_castLE] using
        congrFun (congrArg (restrictMultiIndex hr) h) j,
    fun h ↦ by subst h; ext i; simp [zeroExtendMultiIndex]⟩
private lemma zeroExtendMultiIndex_restrictMultiIndex_of_mem {r d p : ℕ} (hr : r ≤ d)
    {α : Fin d → ℕ} (hα : α ∈ pureReducedIndices d p r) :
    zeroExtendMultiIndex hr (restrictMultiIndex hr α) = α := by
  ext i; by_cases hi : i.1 < r
  · change zeroExtendMultiIndex hr (restrictMultiIndex hr α) (Fin.castLE hr ⟨i.1, hi⟩) = _
    rw [zeroExtendMultiIndex_castLE, restrictMultiIndex]; rfl
  · rw [zeroExtendMultiIndex_of_ge hr _ (Nat.not_lt.mp hi),
      (mem_pureReducedIndices_iff.mp hα).2 i (Nat.not_lt.mp hi)]
private lemma restrictMultiIndex_mem_of_mem_pureReducedIndices {r d p : ℕ} (hr : r ≤ d)
    {α : Fin d → ℕ} (hα : α ∈ pureReducedIndices d p r) :
    restrictMultiIndex hr α ∈ pcNonconstIndexSet r p := by
  rcases mem_pcNonconstIndexSet_iff.mp (mem_pureReducedIndices_iff.mp hα).1 with ⟨hne, hsum⟩
  rw [mem_pcNonconstIndexSet_iff]; refine ⟨fun h0 ↦ hne ?_, ?_⟩
  · rw [← zeroExtendMultiIndex_restrictMultiIndex_of_mem hr hα, h0,
      (zeroExtendMultiIndex_eq_zero_iff hr 0).mpr rfl]
  · rwa [← zeroExtendMultiIndex_restrictMultiIndex_of_mem hr hα, sum_zeroExtendMultiIndex] at hsum

/-- Explicit equivalence `pcNonconstIndexSet r p ≃ pureReducedIndices d p r` for `r ≤ d`. -/
def pureReducedIndicesEquiv {r d : ℕ} (hr : r ≤ d) (p : ℕ) :
    pcNonconstIndexSet r p ≃ pureReducedIndices d p r where
  toFun α_tilde := ⟨zeroExtendMultiIndex hr α_tilde.1, by
    rcases mem_pcNonconstIndexSet_iff.mp α_tilde.2 with ⟨hne, hsum⟩
    exact mem_pureReducedIndices_iff.mpr ⟨mem_pcNonconstIndexSet_iff.mpr
      ⟨(zeroExtendMultiIndex_eq_zero_iff hr α_tilde.1).not.mpr hne,
        by rwa [sum_zeroExtendMultiIndex]⟩,
      fun i hi ↦ zeroExtendMultiIndex_of_ge hr α_tilde.1 hi⟩⟩
  invFun α := ⟨restrictMultiIndex hr α.1, restrictMultiIndex_mem_of_mem_pureReducedIndices hr α.2⟩
  left_inv α_tilde := Subtype.ext (restrictMultiIndex_zeroExtendMultiIndex hr α_tilde.1)
  right_inv α := Subtype.ext (zeroExtendMultiIndex_restrictMultiIndex_of_mem hr α.2)

/-- Evaluating `hermiteChaosPoly` at a zero-extended multi-index depends only on `< r`. -/
theorem hermiteChaosPoly_zeroExtendMultiIndex {r d : ℕ} (hr : r ≤ d) (α_tilde : Fin r → ℕ)
    (η : Fin d → ℝ) : hermiteChaosPoly (zeroExtendMultiIndex hr α_tilde) η =
      hermiteChaosPoly α_tilde (fun j : Fin r ↦ η (Fin.castLE hr j)) := by
  rw [hermiteChaosPoly_def,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d ↦ i.1 < r)]
  have htail : ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬i.1 < r),
      Polynomial.aeval (η i) (Polynomial.hermite (zeroExtendMultiIndex hr α_tilde i)) /
        Real.sqrt ((zeroExtendMultiIndex hr α_tilde i).factorial : ℝ) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      rw [zeroExtendMultiIndex_of_ge hr α_tilde (Nat.not_lt.mp (Finset.mem_filter.mp hi).2)]; simp
  rw [htail, mul_one, filter_lt_eq_map_castLEEmb hr, Finset.prod_map]
  simp [hermiteChaosPoly_def, zeroExtendMultiIndex_castLE]

/-- For `α ∈ pureReducedIndices d p r`, `hermiteChaosPoly α η` depends only on `< r`. -/
theorem hermiteChaosPoly_eq_restrict_of_mem_pureReducedIndices {r d p : ℕ} (hr : r ≤ d)
    {α : Fin d → ℕ} (hα : α ∈ pureReducedIndices d p r) (η : Fin d → ℝ) :
    hermiteChaosPoly α η =
      hermiteChaosPoly (restrictMultiIndex hr α) (fun j : Fin r ↦ η (Fin.castLE hr j)) := by
  conv_lhs => rw [← zeroExtendMultiIndex_restrictMultiIndex_of_mem hr hα]
  exact hermiteChaosPoly_zeroExtendMultiIndex hr (restrictMultiIndex hr α) η

section ErrorDecompositionAndAliasing

variable {X : Type*}

/-- Orthogonal reduced polynomial chaos approximation retaining the mean and `pureReducedIndices`.
-/
def orthReducedPC {d : ℕ} (p r : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (u : X → (Fin d → ℝ) → ℝ)
    (x : X) (η : Fin d → ℝ) : ℝ :=
  rotatedPCMean A u x +
    ∑ α ∈ pureReducedIndices d p r, rotatedPCCoeff A u α x * hermiteChaosPoly α η

/-- Definitional expansion of `orthReducedPC`. -/
theorem orthReducedPC_def {d : ℕ} (p r : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    (u : X → (Fin d → ℝ) → ℝ) (x : X) (η : Fin d → ℝ) : orthReducedPC p r A u x η =
      rotatedPCMean A u x +
        ∑ α ∈ pureReducedIndices d p r, rotatedPCCoeff A u α x * hermiteChaosPoly α η := by rfl

/-- When `r = d` and `A * Aᵀ = 1`, `orthReducedPC` has zero error everywhere. -/
theorem orthReducedPC_sub_eq_zero_of_eq {d : ℕ} {p r : ℕ} (hr : r = d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * A.transpose = 1) (u0 : X → ℝ)
    (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) (ξ : Fin d → ℝ) :
    pcExpansion p u0 uCoeff x ξ -
      orthReducedPC p r A (pcExpansion p u0 uCoeff) x (adaptedGaussianVec A ξ) = 0 := by
  subst hr; rw [orthReducedPC_def, pureReducedIndices_self, ← pcExpansion_def,
    ← pcExpansion_eq_rotatedPC hA p u0 uCoeff x ξ, sub_self]

/-- **Exact Orthogonal Truncation Error Decomposition** into `mixedIndices` and `pureTailIndices`.
-/
theorem pcExpansion_sub_orthReducedPC {d : ℕ} (p r : ℕ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * A.transpose = 1) (u0 : X → ℝ) (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X)
    (ξ : Fin d → ℝ) :
    let u := pcExpansion p u0 uCoeff
    u x ξ - orthReducedPC p r A u x (adaptedGaussianVec A ξ) =
      (∑ α ∈ mixedIndices d p r,
          rotatedPCCoeff A u α x * hermiteChaosPoly α (adaptedGaussianVec A ξ)) +
        (∑ α ∈ pureTailIndices d p r,
          rotatedPCCoeff A u α x * hermiteChaosPoly α (adaptedGaussianVec A ξ)) := by
  intro u
  have hfull := pcExpansion_eq_rotatedPC hA p u0 uCoeff x ξ
  conv_rhs at hfull => rw [pcExpansion_def, sum_pcNonconst_eq_add_three d p r]
  change pcExpansion p u0 uCoeff x ξ -
    orthReducedPC p r A (pcExpansion p u0 uCoeff) x (adaptedGaussianVec A ξ) = _
  rw [hfull, orthReducedPC_def]; ring

/-- Zero expectation of the truncation error `u x ξ - orthReducedPC`. -/
theorem integral_pcExpansion_sub_orthReducedPC {d : ℕ} (p r : ℕ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * A.transpose = 1) (u0 : X → ℝ) (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) :
    ∫ ξ, (pcExpansion p u0 uCoeff x ξ -
      orthReducedPC p r A (pcExpansion p u0 uCoeff) x (adaptedGaussianVec A ξ))
      ∂stdGaussianPi d = 0 := by
  let u := pcExpansion p u0 uCoeff
  simp_rw [pcExpansion_sub_orthReducedPC p r hA u0 uCoeff x]
  rw [integral_adaptedGaussianVec_stdGaussianPi hA
    (fun η ↦ (∑ α ∈ mixedIndices d p r, rotatedPCCoeff A u α x * hermiteChaosPoly α η) +
      (∑ α ∈ pureTailIndices d p r, rotatedPCCoeff A u α x * hermiteChaosPoly α η)),
    integral_add (integrable_finsetSum _ fun α _ ↦ (integrable_hermiteChaosPoly α).const_mul _)
      (integrable_finsetSum _ fun α _ ↦ (integrable_hermiteChaosPoly α).const_mul _),
    integral_finsetSum _ fun α _ ↦ (integrable_hermiteChaosPoly α).const_mul _,
    integral_finsetSum _ fun α _ ↦ (integrable_hermiteChaosPoly α).const_mul _]
  have hz1 : ∑ α ∈ mixedIndices d p r,
      ∫ η, rotatedPCCoeff A u α x * hermiteChaosPoly α η ∂stdGaussianPi d = 0 :=
    Finset.sum_eq_zero fun α hα ↦ by
      rw [integral_const_mul, integral_hermiteChaosPoly_of_ne_zero
        (mem_pcNonconstIndexSet_iff.mp (mem_mixedIndices_iff.mp hα).1).1, mul_zero]
  have hz2 : ∑ α ∈ pureTailIndices d p r,
      ∫ η, rotatedPCCoeff A u α x * hermiteChaosPoly α η ∂stdGaussianPi d = 0 :=
    Finset.sum_eq_zero fun α hα ↦ by
      rw [integral_const_mul, integral_hermiteChaosPoly_of_ne_zero
        (mem_pcNonconstIndexSet_iff.mp (mem_pureTailIndices_iff.mp hα).1).1, mul_zero]
  rw [hz1, hz2, add_zero]

/-- **Exact Parseval `L²(stdGaussianPi d)` Error Identity** for `orthReducedPC`. -/
theorem l2Error_pcExpansion_sub_orthReducedPC {d : ℕ} (p r : ℕ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * A.transpose = 1) (u0 : X → ℝ) (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) :
    let u := pcExpansion p u0 uCoeff
    ∫ ξ, (u x ξ - orthReducedPC p r A u x (adaptedGaussianVec A ξ)) ^ 2 ∂stdGaussianPi d =
      (∑ α ∈ mixedIndices d p r, (rotatedPCCoeff A u α x) ^ 2) +
        (∑ α ∈ pureTailIndices d p r, (rotatedPCCoeff A u α x) ^ 2) := by
  intro u
  let S := mixedIndices d p r ∪ pureTailIndices d p r
  have hdisj := disjoint_mixedIndices_pureTailIndices d p r
  have hrew : ∀ ξ : Fin d → ℝ,
      (u x ξ - orthReducedPC p r A u x (adaptedGaussianVec A ξ)) ^ 2 =
        (∑ α ∈ S, rotatedPCCoeff A u α x * hermiteChaosPoly α (adaptedGaussianVec A ξ)) ^ 2 :=
    fun ξ ↦ by rw [pcExpansion_sub_orthReducedPC p r hA u0 uCoeff x ξ, Finset.sum_union hdisj]
  simp_rw [hrew]; rw [integral_adaptedGaussianVec_stdGaussianPi hA
    (fun η ↦ (∑ α ∈ S, rotatedPCCoeff A u α x * hermiteChaosPoly α η) ^ 2)]
  have hexp : ∀ η : Fin d → ℝ, (∑ α ∈ S, rotatedPCCoeff A u α x * hermiteChaosPoly α η) ^ 2 =
      ∑ α ∈ S, ∑ β ∈ S, (rotatedPCCoeff A u α x * rotatedPCCoeff A u β x) *
        (hermiteChaosPoly α η * hermiteChaosPoly β η) := fun η ↦ by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]; rw [integral_finsetSum _ fun α _ ↦
    integrable_finsetSum _ fun β _ ↦ (integrable_hermiteChaosPoly_mul α β).const_mul _,
    ← Finset.sum_union hdisj]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [integral_finsetSum _ fun β _ ↦ (integrable_hermiteChaosPoly_mul α β).const_mul _]
  have hterm : ∀ β ∈ S, (∫ η, (rotatedPCCoeff A u α x * rotatedPCCoeff A u β x) *
      (hermiteChaosPoly α η * hermiteChaosPoly β η) ∂stdGaussianPi d) =
      if α = β then (rotatedPCCoeff A u α x) ^ 2 else 0 := fun β _ ↦ by
    rw [integral_const_mul, integral_hermiteChaosPoly_mul]
    split_ifs with hαβ <;> [subst hαβ; skip] <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq S α, ite_eq_left hα]

/-- Non-intrusive reduced collocation polynomial chaos approximation `ũ^{A_s}(x, η_tilde)`. -/
def collocReducedPC {d r Q : ℕ} (p : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (hr : r ≤ d)
    (pts : Fin Q → Fin r → ℝ) (wts : Fin Q → ℝ) (u : X → (Fin d → ℝ) → ℝ) (x : X)
    (η_tilde : Fin r → ℝ) : ℝ :=
  reducedCollocPCCoeff A hr pts wts u 0 x +
    ∑ α ∈ pcNonconstIndexSet r p,
      reducedCollocPCCoeff A hr pts wts u α x * hermiteChaosPoly α η_tilde

/-- Definitional expansion of `collocReducedPC`. -/
theorem collocReducedPC_def {d r Q : ℕ} (p : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (hr : r ≤ d)
    (pts : Fin Q → Fin r → ℝ) (wts : Fin Q → ℝ) (u : X → (Fin d → ℝ) → ℝ) (x : X)
    (η_tilde : Fin r → ℝ) : collocReducedPC p A hr pts wts u x η_tilde =
      reducedCollocPCCoeff A hr pts wts u 0 x + ∑ α ∈ pcNonconstIndexSet r p,
        reducedCollocPCCoeff A hr pts wts u α x * hermiteChaosPoly α η_tilde := by rfl

end ErrorDecompositionAndAliasing

/-- Tail Hermite factor `∏_{i ≥ r} H_{β_i}(0) / √(β_i!)` governing zero-padding aliasing. -/
def tailHermiteAtZero {r d : ℕ} (_hr : r ≤ d) (β : Fin d → ℕ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1),
    Polynomial.aeval (0 : ℝ) (Polynomial.hermite (β i)) / Real.sqrt ((β i).factorial : ℝ)

/-- Factorization of `hermiteChaosPoly β (zeroPadVec hr η_tilde)` into reduced and tail factors. -/
theorem hermiteChaosPoly_zeroPadVec {r d : ℕ} (hr : r ≤ d) (β : Fin d → ℕ) (η_tilde : Fin r → ℝ) :
    hermiteChaosPoly β (zeroPadVec hr η_tilde) =
      hermiteChaosPoly (restrictMultiIndex hr β) η_tilde * tailHermiteAtZero hr β := by
  rw [hermiteChaosPoly_def,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d ↦ i.1 < r)]; congr 1
  · rw [filter_lt_eq_map_castLEEmb hr, Finset.prod_map]
    simp [hermiteChaosPoly_def, restrictMultiIndex]
  · rw [show (Finset.univ.filter fun i : Fin d ↦ ¬i.1 < r) =
        Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1) by ext i; simp, tailHermiteAtZero]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [zeroPadVec_of_ge hr η_tilde (Finset.mem_filter.mp hi).2]

private lemma restrictMultiIndex_mem_of_mem_mixedIndices {r d p : ℕ} (hr : r ≤ d) {β : Fin d → ℕ}
    (hβ : β ∈ mixedIndices d p r) : restrictMultiIndex hr β ∈ pcNonconstIndexSet r p := by
  rcases mem_mixedIndices_iff.mp hβ with ⟨hβ_mem, ⟨i, hi, hβi⟩, _⟩
  rw [mem_pcNonconstIndexSet_iff]
  refine ⟨fun h0 ↦ hβi (by simpa [restrictMultiIndex] using congrFun h0 ⟨i.1, hi⟩), ?_⟩
  have hle : ∑ j : Fin r, β (Fin.castLE hr j) ≤ ∑ k : Fin d, β k := by
    change ∑ j ∈ Finset.univ, β (Fin.castLEEmb hr j) ≤ _
    rw [← Finset.sum_map Finset.univ (Fin.castLEEmb hr)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
  exact hle.trans (mem_pcNonconstIndexSet_iff.mp hβ_mem).2

/-- **Exact Closed-Form Aliasing Formula**: under `r ≤ d`, `A * Aᵀ = 1`, and degree-`2p` exact
quadrature, `collocReducedPC` equals `orthReducedPC` plus the explicit zero-padding aliasing sums
over `mixedIndices` and `pureTailIndices`. -/
theorem collocReducedPC_eq_orthReducedPC_add_aliasing {X : Type*} {d r Q : ℕ} {p : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * A.transpose = 1) (hr : r ≤ d)
    {pts : Fin Q → Fin r → ℝ} {wts : Fin Q → ℝ} (hquad : IsGaussianExactQuad pts wts (2 * p))
    (u0 : X → ℝ) (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) (η : Fin d → ℝ) :
    let u := pcExpansion p u0 uCoeff
    let η_tilde : Fin r → ℝ := fun j ↦ η (Fin.castLE hr j)
    collocReducedPC p A hr pts wts u x η_tilde = orthReducedPC p r A u x η +
      (∑ β ∈ mixedIndices d p r, rotatedPCCoeff A u β x * tailHermiteAtZero hr β *
        hermiteChaosPoly (restrictMultiIndex hr β) η_tilde) +
      (∑ β ∈ pureTailIndices d p r, rotatedPCCoeff A u β x * tailHermiteAtZero hr β) := by
  intro u η_tilde
  have htail_r0 : ∀ {β : Fin d → ℕ}, β ∈ pureTailIndices d p r → restrictMultiIndex hr β = 0 :=
    fun hβ ↦ funext fun j ↦ (mem_pureTailIndices_iff.mp hβ).2 (Fin.castLE hr j) j.isLt
  have hred_t1 : ∀ {β : Fin d → ℕ}, β ∈ pureReducedIndices d p r → tailHermiteAtZero hr β = 1 :=
    fun hβ ↦ Finset.prod_eq_one fun i hi ↦ by
      rw [(mem_pureReducedIndices_iff.mp hβ).2 i (Finset.mem_filter.mp hi).2]; simp
  have hcoeff : ∀ α ∈ pcMultiIndexSet r p, reducedCollocPCCoeff A hr pts wts u α x =
      (if α = 0 then rotatedPCMean A u x else 0) + ∑ β ∈ pcNonconstIndexSet d p,
        if restrictMultiIndex hr β = α then rotatedPCCoeff A u β x * tailHermiteAtZero hr β
        else 0 := by
    intro α hα; rw [reducedCollocPCCoeff_pcExpansion_eq_integral A hr hquad u0 uCoeff x hα]
    have hrew : (fun ζ : Fin r → ℝ ↦
          pcExpansion p u0 uCoeff x (liftedCollocNode A hr ζ) * hermiteChaosPoly α ζ) =
        fun ζ ↦ rotatedPCMean A u x * hermiteChaosPoly α ζ + ∑ β ∈ pcNonconstIndexSet d p,
          (rotatedPCCoeff A u β x * tailHermiteAtZero hr β) *
            (hermiteChaosPoly (restrictMultiIndex hr β) ζ * hermiteChaosPoly α ζ) := by
      ext ζ; rw [liftedCollocNode_eq_transpose_mulVec_zeroPadVec hA hr ζ,
        pcExpansion_transpose_mulVec_eq A p u0 uCoeff x (zeroPadVec hr ζ), pcExpansion_def,
        add_mul, Finset.sum_mul]; congr 1
      exact Finset.sum_congr rfl fun β _ ↦ by rw [hermiteChaosPoly_zeroPadVec hr β ζ]; ring
    rw [hrew, integral_add ((integrable_hermiteChaosPoly α).const_mul _)
      (integrable_finsetSum _ fun β _ ↦ (integrable_hermiteChaosPoly_mul _ α).const_mul _),
      integral_const_mul, integral_hermiteChaosPoly α, mul_ite, mul_one, mul_zero,
      integral_finsetSum _ fun β _ ↦ (integrable_hermiteChaosPoly_mul _ α).const_mul _]; congr 1
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [integral_const_mul, integral_hermiteChaosPoly_mul]; split_ifs <;> ring
  have h0 : reducedCollocPCCoeff A hr pts wts u 0 x = rotatedPCMean A u x +
      ∑ β ∈ pureTailIndices d p r, rotatedPCCoeff A u β x * tailHermiteAtZero hr β := by
    rw [hcoeff 0 (zero_mem_pcMultiIndexSet r p), ite_eq_left rfl, sum_pcNonconst_eq_add_three d p r]
    have hs1 : ∑ β ∈ pureReducedIndices d p r,
        (if restrictMultiIndex hr β = 0 then
          rotatedPCCoeff A u β x * tailHermiteAtZero hr β else 0) = 0 :=
      Finset.sum_eq_zero fun β hβ ↦ ite_eq_right
        (mem_pcNonconstIndexSet_iff.mp (restrictMultiIndex_mem_of_mem_pureReducedIndices hr hβ)).1
    have hs12 : ∑ β ∈ mixedIndices d p r,
        (if restrictMultiIndex hr β = 0 then
          rotatedPCCoeff A u β x * tailHermiteAtZero hr β else 0) = 0 :=
      Finset.sum_eq_zero fun β hβ ↦ ite_eq_right
        (mem_pcNonconstIndexSet_iff.mp (restrictMultiIndex_mem_of_mem_mixedIndices hr hβ)).1
    have hs2 : ∑ β ∈ pureTailIndices d p r,
        (if restrictMultiIndex hr β = 0 then
          rotatedPCCoeff A u β x * tailHermiteAtZero hr β else 0) =
        ∑ β ∈ pureTailIndices d p r, rotatedPCCoeff A u β x * tailHermiteAtZero hr β :=
      Finset.sum_congr rfl fun β hβ ↦ ite_eq_left (htail_r0 hβ)
    rw [hs1, hs12, hs2, zero_add, zero_add]
  have hnonconst : ∑ α ∈ pcNonconstIndexSet r p,
        reducedCollocPCCoeff A hr pts wts u α x * hermiteChaosPoly α η_tilde =
      (∑ β ∈ pureReducedIndices d p r, rotatedPCCoeff A u β x * hermiteChaosPoly β η) +
        (∑ β ∈ mixedIndices d p r, rotatedPCCoeff A u β x * tailHermiteAtZero hr β *
          hermiteChaosPoly (restrictMultiIndex hr β) η_tilde) := by
    have hstep : ∀ α ∈ pcNonconstIndexSet r p,
        reducedCollocPCCoeff A hr pts wts u α x * hermiteChaosPoly α η_tilde =
          ∑ β ∈ pcNonconstIndexSet d p, if restrictMultiIndex hr β = α then
            rotatedPCCoeff A u β x * tailHermiteAtZero hr β * hermiteChaosPoly α η_tilde else 0 :=
      fun α hα ↦ by
        rw [hcoeff α (mem_pcMultiIndexSet_iff.mpr (mem_pcNonconstIndexSet_iff.mp hα).2),
          ite_eq_right (mem_pcNonconstIndexSet_iff.mp hα).1, zero_add, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm, sum_pcNonconst_eq_add_three d p r]
    have ht1 : ∑ β ∈ pureReducedIndices d p r, ∑ α ∈ pcNonconstIndexSet r p,
        (if restrictMultiIndex hr β = α then
          rotatedPCCoeff A u β x * tailHermiteAtZero hr β * hermiteChaosPoly α η_tilde else 0) =
        ∑ β ∈ pureReducedIndices d p r, rotatedPCCoeff A u β x * hermiteChaosPoly β η :=
      Finset.sum_congr rfl fun β hβ ↦ by
        rw [Finset.sum_ite_eq (pcNonconstIndexSet r p) (restrictMultiIndex hr β),
          ite_eq_left (restrictMultiIndex_mem_of_mem_pureReducedIndices hr hβ), hred_t1 hβ,
          mul_one, ← hermiteChaosPoly_eq_restrict_of_mem_pureReducedIndices hr hβ η]
    have ht12 : ∑ β ∈ mixedIndices d p r, ∑ α ∈ pcNonconstIndexSet r p,
        (if restrictMultiIndex hr β = α then
          rotatedPCCoeff A u β x * tailHermiteAtZero hr β * hermiteChaosPoly α η_tilde else 0) =
        ∑ β ∈ mixedIndices d p r, rotatedPCCoeff A u β x * tailHermiteAtZero hr β *
          hermiteChaosPoly (restrictMultiIndex hr β) η_tilde :=
      Finset.sum_congr rfl fun β hβ ↦ by
        rw [Finset.sum_ite_eq (pcNonconstIndexSet r p) (restrictMultiIndex hr β),
          ite_eq_left (restrictMultiIndex_mem_of_mem_mixedIndices hr hβ)]
    have ht2 : ∑ β ∈ pureTailIndices d p r, ∑ α ∈ pcNonconstIndexSet r p,
          (if restrictMultiIndex hr β = α then
            rotatedPCCoeff A u β x * tailHermiteAtZero hr β * hermiteChaosPoly α η_tilde else 0) =
          0 := Finset.sum_eq_zero fun β hβ ↦ Finset.sum_eq_zero fun α hα ↦ by
        rw [htail_r0 hβ, ite_eq_right (Ne.symm (mem_pcNonconstIndexSet_iff.mp hα).1)]
    rw [ht1, ht12, ht2, add_zero]
  rw [collocReducedPC_def, h0, hnonconst, orthReducedPC_def]; ring

/-- **Full-Dimension Collocation Exactness (`r = d`)** under `IsGaussianExactQuad pts wts (2 * p)`.
-/
theorem pcExpansion_sub_collocReducedPC_self {X : Type*} {d Q : ℕ} {p : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * A.transpose = 1) (hr : d ≤ d)
    {pts : Fin Q → Fin d → ℝ} {wts : Fin Q → ℝ} (hquad : IsGaussianExactQuad pts wts (2 * p))
    (u0 : X → ℝ) (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) (ξ : Fin d → ℝ) :
    let u := pcExpansion p u0 uCoeff
    u x ξ - collocReducedPC p A hr pts wts u x (adaptedGaussianVec A ξ) = 0 := by
  intro u
  have hid : (fun j : Fin d ↦ adaptedGaussianVec A ξ (Fin.castLE hr j)) = adaptedGaussianVec A ξ :=
    by ext j; rfl
  rw [← hid, collocReducedPC_eq_orthReducedPC_add_aliasing hA hr hquad u0 uCoeff x
    (adaptedGaussianVec A ξ)]
  simp only [mixedIndices_self, pureTailIndices_self, Finset.sum_empty, add_zero]
  exact orthReducedPC_sub_eq_zero_of_eq rfl hA u0 uCoeff x ξ

/-- **First-Order Collocation Exactness (`p = 1`)**: `collocReducedPC 1` coincides identically with
`orthReducedPC 1 r` without zero-padding aliasing. -/
theorem collocReducedPC_one_eq_orthReducedPC {X : Type*} {d r Q : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * A.transpose = 1) (hr : r ≤ d)
    {pts : Fin Q → Fin r → ℝ} {wts : Fin Q → ℝ} (hquad : IsGaussianExactQuad pts wts 2)
    (u0 : X → ℝ) (uCoeff : (Fin d → ℕ) → X → ℝ) (x : X) (ξ : Fin d → ℝ) :
    let u := pcExpansion 1 u0 uCoeff
    collocReducedPC 1 A hr pts wts u x (fun j : Fin r ↦ adaptedGaussianVec A ξ (Fin.castLE hr j)) =
      orthReducedPC 1 r A u x (adaptedGaussianVec A ξ) := by
  intro u
  have hquad' : IsGaussianExactQuad pts wts (2 * 1) := hquad
  rw [collocReducedPC_eq_orthReducedPC_add_aliasing hA hr hquad' u0 uCoeff x
    (adaptedGaussianVec A ξ)]
  simp only [mixedIndices_one, Finset.sum_empty, add_zero]
  have htail_zero : ∑ β ∈ pureTailIndices d 1 r,
      rotatedPCCoeff A u β x * tailHermiteAtZero hr β = 0 := Finset.sum_eq_zero fun β hβ ↦ by
    rcases mem_pureTailIndices_iff.mp hβ with ⟨hβ_mem, hβ_lt⟩
    rcases mem_pcNonconstIndexSet_iff.mp hβ_mem with ⟨hne, hsum⟩
    rcases Function.ne_iff.mp hne with ⟨i₀, hi₀_ne⟩
    rw [Pi.zero_apply] at hi₀_ne
    have hi₀_ge : r ≤ i₀.1 := by by_contra hlt; exact hi₀_ne (hβ_lt i₀ (Nat.lt_of_not_le hlt))
    have hi₀_le : β i₀ ≤ 1 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)).trans hsum
    have hβ1 : β i₀ = 1 := by omega
    have hzero_fac : tailHermiteAtZero hr β = 0 :=
      Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_ge⟩) (by
        rw [hβ1, Polynomial.hermite_one]; simp)
    rw [hzero_fac, mul_zero]
  rw [htail_zero, add_zero]

/-- Pure quadratic tail mode `u _ ξ = hermiteChaosPoly ![0, 2] ξ = (ξ 1 ^ 2 - 1) / √2`. -/
def quadraticTailMode : Unit → (Fin 2 → ℝ) → ℝ :=
  pcExpansion 2 (fun _ ↦ 0) (fun α _ ↦ if α = ![0, 2] then 1 else 0)

/-- Evaluation `quadraticTailMode () ξ = hermiteChaosPoly ![0, 2] ξ = (ξ 1 ^ 2 - 1) / √2`. -/
theorem quadraticTailMode_apply (ξ : Fin 2 → ℝ) :
    quadraticTailMode () ξ = hermiteChaosPoly ![0, 2] ξ ∧
      hermiteChaosPoly ![0, 2] ξ = (ξ 1 ^ 2 - 1) / Real.sqrt 2 := by
  have hmem : (![0, 2] : Fin 2 → ℕ) ∈ pcNonconstIndexSet 2 2 :=
    mem_pcNonconstIndexSet_iff.mpr ⟨fun h ↦ by simpa using congrFun h 1, by simp [Fin.sum_univ_two]⟩
  have hsingle : (![0, 2] : Fin 2 → ℕ) = Pi.single (1 : Fin 2) 2 := by ext i; fin_cases i <;> rfl
  refine ⟨?_, by rw [hsingle, hermiteChaosPoly_single_two]⟩
  rw [quadraticTailMode, pcExpansion_def, zero_add]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq' (pcNonconstIndexSet 2 2) ![0, 2],
    ite_eq_left hmem]

/-- **Higher-Order Zero-Padding Aliasing Witness (`p = 2, d = 2, r = 1`)**: under `A = 1` and the
3-point Gauss–Hermite rule, `orthReducedPC = 0` while `collocReducedPC = -1 / √2 ≠ 0`. -/
theorem collocReducedPC_quadraticTail_ne_zero (η_tilde : Fin 1 → ℝ) (η : Fin 2 → ℝ) :
    orthReducedPC 2 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) quadraticTailMode () η = 0 ∧
      collocReducedPC 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) (by decide : 1 ≤ 2)
          (gaussHermite3PiNodes 1) (gaussHermite3PiWeights 1) quadraticTailMode () η_tilde =
        -1 / Real.sqrt 2 ∧ (-1 / Real.sqrt 2 : ℝ) ≠ 0 := by
  let hr12 : 1 ≤ 2 := by decide
  have hA : (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose = 1 := by simp
  have hquad : IsGaussianExactQuad (gaussHermite3PiNodes 1) (gaussHermite3PiWeights 1) (2 * 2) :=
    (isGaussianExactQuad_gaussHermite3Pi 1).mono (by decide)
  have horth : orthReducedPC 2 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) quadraticTailMode () η = 0 := by
    rw [orthReducedPC_def, show rotatedPCMean 1 quadraticTailMode () = 0 from
      rotatedPCMean_pcExpansion hA 2 _ _ (), zero_add]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rcases mem_pureReducedIndices_iff.mp hα with ⟨hα_mem, hα_tail⟩
    have hne : α ≠ ![0, 2] := fun heq ↦ by
      have h1 := hα_tail 1 (by decide); rw [heq] at h1; norm_num at h1
    rw [rotatedPCCoeff_def, quadraticTailMode]; simp only [Matrix.transpose_one, Matrix.one_mulVec]
    rw [integral_pcExpansion_mul_hermiteChaosPoly _ _ () hα_mem, ite_eq_right hne, zero_mul]
  have hconst : ∀ ζ : Fin 1 → ℝ,
      quadraticTailMode () (liftedCollocNode (1 : Matrix (Fin 2) (Fin 2) ℝ) hr12 ζ) =
        pcExpansion 2 (fun _ : Unit ↦ -1 / Real.sqrt 2) (fun _ _ ↦ 0) () ζ := fun ζ ↦ by
    have hl1 : liftedCollocNode (1 : Matrix (Fin 2) (Fin 2) ℝ) hr12 ζ 1 = 0 := by
      rw [liftedCollocNode_eq_transpose_mulVec_zeroPadVec hA hr12 ζ, Matrix.transpose_one,
        Matrix.one_mulVec, zeroPadVec_of_ge hr12 ζ (by decide)]
    rw [(quadraticTailMode_apply _).1, (quadraticTailMode_apply _).2, hl1, pcExpansion_def]
    simp
  have hcol : ∀ α : Fin 1 → ℕ, reducedCollocPCCoeff (1 : Matrix (Fin 2) (Fin 2) ℝ) hr12
      (gaussHermite3PiNodes 1) (gaussHermite3PiWeights 1) quadraticTailMode α () =
      collocationPCCoeff (gaussHermite3PiNodes 1) (gaussHermite3PiWeights 1)
        (pcExpansion 2 (fun _ : Unit ↦ -1 / Real.sqrt 2) (fun _ _ ↦ 0)) α () := fun α ↦ by
    simp only [reducedCollocPCCoeff_def, collocationPCCoeff_def, hconst]
  have hcolloc : collocReducedPC 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) hr12 (gaussHermite3PiNodes 1)
      (gaussHermite3PiWeights 1) quadraticTailMode () η_tilde = -1 / Real.sqrt 2 := by
    rw [collocReducedPC_def, hcol 0, collocationPCCoeff_pcExpansion_zero hquad]
    have hsum0 : ∑ α ∈ pcNonconstIndexSet 1 2,
        reducedCollocPCCoeff 1 hr12 (gaussHermite3PiNodes 1) (gaussHermite3PiWeights 1)
          quadraticTailMode α () * hermiteChaosPoly α η_tilde = 0 :=
      Finset.sum_eq_zero fun α hα ↦ by
        rw [hcol α, collocationPCCoeff_pcExpansion_of_mem hquad _ _ () hα, zero_mul]
    rw [hsum0, add_zero]
  exact ⟨horth, hcolloc, div_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))⟩

/-- For `d = 2, r = 1, p = 2`, `A = 1`, and 3-point Gauss–Hermite quadrature, the collocation
residual `quadraticTailMode () ξ - collocReducedPC ...` differs everywhere from the unaliased
`mixedIndices ∪ pureTailIndices` Hermite chaos tail sum. -/
theorem collocReducedPC_quadraticTail_error_ne_sum (ξ : Fin 2 → ℝ) :
    quadraticTailMode () ξ -
        collocReducedPC 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) (by decide : 1 ≤ 2)
          (gaussHermite3PiNodes 1) (gaussHermite3PiWeights 1) quadraticTailMode ()
          (fun j : Fin 1 ↦
            adaptedGaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ) ξ (Fin.castLE (by decide : 1 ≤ 2) j))
      ≠
    (∑ α ∈ mixedIndices 2 2 1,
        rotatedPCCoeff (1 : Matrix (Fin 2) (Fin 2) ℝ) quadraticTailMode α () *
          hermiteChaosPoly α (adaptedGaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ) ξ)) +
      (∑ α ∈ pureTailIndices 2 2 1,
        rotatedPCCoeff (1 : Matrix (Fin 2) (Fin 2) ℝ) quadraticTailMode α () *
          hermiteChaosPoly α (adaptedGaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ) ξ)) := by
  have hA : (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose = 1 := by simp
  rcases collocReducedPC_quadraticTail_ne_zero
    (fun j : Fin 1 ↦
      adaptedGaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ) ξ (Fin.castLE (by decide : 1 ≤ 2) j))
    (adaptedGaussianVec (1 : Matrix (Fin 2) (Fin 2) ℝ) ξ) with ⟨horth, hcolloc, hne⟩
  have hrhs := pcExpansion_sub_orthReducedPC 2 1 hA (fun _ : Unit ↦ 0)
    (fun α _ ↦ if α = ![0, 2] then 1 else 0) () ξ
  dsimp only at hrhs; rw [← quadraticTailMode, horth, sub_zero] at hrhs
  rw [← hrhs, hcolloc]; intro heq; exact hne (by linarith)

end Papers.arxiv_1709_02488
