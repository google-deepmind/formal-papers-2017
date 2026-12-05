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

public import PaperLib.Analysis.PDE.RectangleSpectrum
public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Galerkin
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1709_02488.NeumannNeumann
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Two-Dimensional Steady-State Diffusion with Random Coefficients

This module formalizes under standard Lean axioms Subsection 5.3 of Tipireddy, Stinis, and
Tartakovsky, *Stochastic basis adaptation and spatial domain decomposition for PDEs with random
coefficients* (`arXiv:1709.02488v1`):

1. **Rectangular domain, point sink, and squared-exponential covariance**: `rectDomain Lx Ly =
   (0, Lx) × (0, Ly)` (benchmark `Lx = 240`, `Ly = 60`), the centered point-sink forcing
   `centerSinkFn`, the anisotropic squared-exponential covariance kernel `rectGaussCov`, and
   Bochner positive-semidefiniteness of its Gram matrices (`rectGaussCov_posSemidef`) via product
   Gaussian characteristic functions.
2. **Log-normal Karhunen–Loève uniform ellipticity**: pointwise and domain-wide uniform ellipticity
   bounds (`exp_ellipticity_bounds`, `uniformlyEllipticOn_logNormalKLField`) for
   `a(x, ξ) = logNormalKLField g0 lam g x ξ • I`.
3. **Mixed Dirichlet–Neumann Sobolev space `V_mix(D)` and Lax–Milgram well-posedness**: the closed
   mixed-boundary subspace `rectMixedDirichletSubmodule` (Dirichlet on `x₀ = 0, Lx`, homogeneous
   Neumann on `x₁ = 0, Ly`), slice-wise Fubini Poincaré inequality
   (`norm_value_le_mul_norm_gradient_rectMixed`), Lax–Milgram existence and uniqueness
   (`existsUnique_rectMixedSol`), a priori estimate (`norm_le_of_rectMixedSol`), Lipschitz
   dependence (`norm_sub_rectMixedSol_le`), explicit affine Dirichlet lift
   (`exists_rectMixedBoundaryLift`, `rectMixedBoundaryLift`), lifted mixed BVP
   (`existsUnique_rectMixedSol_lifted`), and instantiation on the benchmark problem
   (`Lx = 240, Ly = 60, u_L = 50, u_R = 25`, `existsUnique_benchmark2DDiffusionSol`).
4. **Subdomain `Q₁` stiffness SPD, end-to-end Neumann–Neumann coupling, and error norms**: strict
   positive definiteness of variable-coefficient `Q₁` stiffness matrices for log-normal
   diffusivities (`posDef_q1VarStiffness2D_exp`), end-to-end Schur-complement SPD and subdomain
   flux-balance solvability for `Q₁` subdomains at lifted adapted collocation nodes
   (`q1LogNormal_nnNonIterative_solves_all_subdomains`), the max-normalized `L²(D)` error norm
   `relL2MaxError` (`μ_e`, `σ_e`), and the integrated space-stochastic Parseval truncation error
   identity (`spatialStochasticL2Error_orthReducedPC`).
5. **Log-normal parameter formula erratum and repair**: exact moment verification showing that the
   printed formulas `σ_g = √(ln(1 + σ_a / a₀²))` and `g₀ = ln(a₀ / √(1 + σ_a / a₀²))` yield
   `Var(exp g) = σ_a` rather than `σ_a²` (`logNormal_printed_formula_erratum`), while replacing
   `σ_a / a₀²` with `σ_a² / a₀²` recovers both `𝔼[exp g] = a₀` and `Var(exp g) = σ_a²`
   (`logNormal_corrected_moments`).

## Main declarations

* `rectDomain`, `rectDomain_def`, `mem_rectDomain_iff`, `centerSinkFn`, `centerSinkFn_def`,
  `centerSinkFn_apply_center`, `centerSinkFn_apply_of_ne`.
* `rectGaussCov`, `rectGaussCov_def`, `rectGaussCov_diag`, `rectGaussCov_pos`,
  `rectGaussCov_symm`, `rectGaussCov_posSemidef`.
* `exp_ellipticity_bounds`, `uniformlyEllipticOn_logNormalKLField`.
* `rectMixedSmoothSubmodule`, `rectMixedDirichletSubmodule`,
  `isClosed_rectMixedDirichletSubmodule`, `w1p0Submodule_le_rectMixedDirichletSubmodule`,
  `norm_value_le_mul_norm_gradient_rectMixed`, `existsUnique_rectMixedSol`,
  `norm_le_of_rectMixedSol`, `norm_sub_rectMixedSol_le`, `exists_rectMixedBoundaryLift`,
  `rectMixedBoundaryLift`, `value_rectMixedBoundaryLift_ae`, `gradient_rectMixedBoundaryLift_ae`,
  `existsUnique_rectMixedSol_lifted`, `existsUnique_benchmark2DDiffusionSol`.
* `posDef_q1VarStiffness2D_exp`, `q1LogNormal_nnNonIterative_solves_all_subdomains`,
  `relL2MaxError`, `relL2MaxError_def`, `relL2MaxError_nonneg`, `relL2MaxError_self`,
  `relL2MaxError_eq_div_sqrt`, `spatialStochasticL2Error_orthReducedPC`.
* `logNormalPrintedSigmaG`, `logNormalPrintedMeanG`, `logNormalCorrectedSigmaG`,
  `logNormalCorrectedMeanG`, `logNormal_printed_formula_erratum`, `logNormal_corrected_moments`.

## Source correspondence

Corresponds to `JUQ_StochDD_revision_final.tex` (`arXiv:1709.02488v1`), lines 555–619:
Subsection 5.3, Eqs. (52)–(58).

## Formalization Notes

In Subsection 5.3 (line 583 of `arXiv:1709.02488v1`, immediately following Eq. (55)), the
Gaussian-field parameters associated with a log-normal field `a = exp g` of stated mean
`a₀(x) = 5.0` and standard deviation `σ_a = 2.5` are printed as
`σ_g = √(ln(1 + σ_a / a₀(x)²))` and `g₀(x) = ln(a₀(x) / √(1 + σ_a / a₀(x)²))`, omitting the
square on `σ_a`. While `𝔼[exp g] = a₀` holds, the printed formula yields
`Var(exp g) = σ_a = 2.5 ≠ σ_a² = 6.25` (`logNormal_printed_formula_erratum`). Replacing
`σ_a / a₀(x)²` with `σ_a² / a₀(x)²` restores both `𝔼[exp g] = a₀` and `Var(exp g) = σ_a²`
(`logNormal_corrected_moments`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TopologicalSpace intervalIntegral Filter
open scoped ContDiff Gradient InnerProductSpace NNReal

namespace Papers.arxiv_1709_02488

section TwoDimDiffusion

attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-! ### 1. Rectangular Domain, Point Sink, and Squared-Exponential Covariance -/

/-- Open rectangular spatial domain `D = (0, Lx) × (0, Ly)` in `EuclideanSpace ℝ (Fin 2)` with
Dirichlet boundary conditions on `x₀ = 0, Lx` and homogeneous Neumann boundary conditions on
`x₁ = 0, Ly`. -/
def rectDomain (Lx Ly : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.PDE.openBox ![0, 0] ![Lx, Ly]

/-- Definitional expansion of `rectDomain`. -/
theorem rectDomain_def (Lx Ly : ℝ) :
    rectDomain Lx Ly = TauCeti.PDE.openBox ![0, 0] ![Lx, Ly] := by rfl

/-- Membership characterization for `rectDomain Lx Ly`: `x ∈ rectDomain Lx Ly` iff
`0 < x 0 ∧ x 0 < Lx` and `0 < x 1 ∧ x 1 < Ly`. -/
theorem mem_rectDomain_iff (Lx Ly : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rectDomain Lx Ly ↔ (0 < x 0 ∧ x 0 < Lx) ∧ (0 < x 1 ∧ x 1 < Ly) := by
  rw [rectDomain_def, TauCeti.PDE.mem_openBox_iff, Fin.forall_fin_two]
  rfl

attribute [irreducible] rectDomain

/-- Point sink forcing function taking value `-1` at the domain center `(Lx / 2, Ly / 2)` and `0`
elsewhere. -/
def centerSinkFn (Lx Ly : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 = Lx / 2 ∧ x 1 = Ly / 2 then -1 else 0

/-- Definitional expansion of `centerSinkFn`. -/
theorem centerSinkFn_def (Lx Ly : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    centerSinkFn Lx Ly x = if x 0 = Lx / 2 ∧ x 1 = Ly / 2 then -1 else 0 := by rfl

/-- At the domain center `(Lx / 2, Ly / 2)`, `centerSinkFn Lx Ly` evaluates to `-1`. -/
@[simp]
theorem centerSinkFn_apply_center (Lx Ly : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (hx0 : x 0 = Lx / 2) (hx1 : x 1 = Ly / 2) :
    centerSinkFn Lx Ly x = -1 := by
  simp [centerSinkFn_def, hx0, hx1]

/-- Away from the domain center `(Lx / 2, Ly / 2)`, `centerSinkFn Lx Ly` vanishes. -/
theorem centerSinkFn_apply_of_ne (Lx Ly : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (hne : ¬ (x 0 = Lx / 2 ∧ x 1 = Ly / 2)) :
    centerSinkFn Lx Ly x = 0 := by
  simp [centerSinkFn_def, hne]

/-- Lebesgue `L²` membership of `centerSinkFn Lx Ly` on `rectDomain Lx Ly` (as a bounded
singleton-supported indicator). -/
theorem memLp_centerSinkFn (Lx Ly : ℝ) :
    MemLp (centerSinkFn Lx Ly) 2
      (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hb : Bornology.IsBounded (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [rectDomain_def]; exact TauCeti.PDE.isBounded_openBox ![0, 0] ![Lx, Ly]
  have _ : IsFiniteMeasure (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt <|
      (measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top⟩
  have hmeas : Measurable (centerSinkFn Lx Ly) := by
    have heq : centerSinkFn Lx Ly =
        ({WithLp.toLp 2 ![Lx / 2, Ly / 2]} : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (fun _ ↦ (-1 : ℝ)) := by
      ext x; rw [centerSinkFn_def, Set.indicator_apply]
      have hiff : (x 0 = Lx / 2 ∧ x 1 = Ly / 2) ↔ x = WithLp.toLp 2 ![Lx / 2, Ly / 2] :=
        ⟨fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> [exact h0; exact h1],
          fun hx ↦ by subst hx; exact ⟨rfl, rfl⟩⟩
      simp only [Set.mem_singleton_iff, hiff]
    rw [heq]; exact measurable_const.indicator (measurableSet_singleton _)
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [centerSinkFn_def]; split_ifs <;> norm_num

/-- Anisotropic squared-exponential covariance kernel
`C_g(x, y) = σ_g² exp(-((x₀ - y₀)² / l₁² + (x₁ - y₁)² / l₂²))` on `ℝ²`. -/
def rectGaussCov (sig_g l1 l2 : ℝ) (x y : Fin 2 → ℝ) : ℝ :=
  sig_g ^ 2 * Real.exp (-((x 0 - y 0) ^ 2 / l1 ^ 2 + (x 1 - y 1) ^ 2 / l2 ^ 2))

/-- Definitional expansion of `rectGaussCov`. -/
theorem rectGaussCov_def (sig_g l1 l2 : ℝ) (x y : Fin 2 → ℝ) :
    rectGaussCov sig_g l1 l2 x y =
      sig_g ^ 2 * Real.exp (-((x 0 - y 0) ^ 2 / l1 ^ 2 + (x 1 - y 1) ^ 2 / l2 ^ 2)) := by rfl

/-- Diagonal evaluation `rectGaussCov sig_g l1 l2 x x = sig_g ^ 2`. -/
@[simp]
theorem rectGaussCov_diag (sig_g l1 l2 : ℝ) (x : Fin 2 → ℝ) :
    rectGaussCov sig_g l1 l2 x x = sig_g ^ 2 := by
  simp [rectGaussCov_def]

/-- Strict positivity of `rectGaussCov` whenever `sig_g ≠ 0`. -/
theorem rectGaussCov_pos {sig_g : ℝ} (hsig : sig_g ≠ 0) (l1 l2 : ℝ) (x y : Fin 2 → ℝ) :
    0 < rectGaussCov sig_g l1 l2 x y := by
  rw [rectGaussCov_def]
  exact mul_pos (sq_pos_of_ne_zero hsig) (Real.exp_pos _)

/-- Symmetry of the squared-exponential covariance kernel `rectGaussCov`. -/
theorem rectGaussCov_symm (sig_g l1 l2 : ℝ) (x y : Fin 2 → ℝ) :
    rectGaussCov sig_g l1 l2 x y = rectGaussCov sig_g l1 l2 y x := by
  simp only [rectGaussCov_def]; congr 2; ring

/-- Bochner positive-semidefiniteness of `rectGaussCov`: for any finite point cloud
`pts : Fin m → Fin 2 → ℝ` and nonzero correlation lengths `l₁, l₂`, the Gram matrix
`(C(pts i, pts j))` is positive semidefinite, proved via characteristic functions of independent
real Gaussian variables. -/
theorem rectGaussCov_posSemidef {m : ℕ} {sig_g l1 l2 : ℝ} (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (pts : Fin m → Fin 2 → ℝ) :
    Matrix.PosSemidef (Matrix.of fun i j : Fin m ↦ rectGaussCov sig_g l1 l2 (pts i) (pts j)) := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact rectGaussCov_symm sig_g l1 l2 (pts j) (pts i)
  · intro c
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum,
      rectGaussCov_def]
    let v1 : ℝ≥0 := ⟨2 / l1 ^ 2, by positivity⟩
    let v2 : ℝ≥0 := ⟨2 / l2 ^ 2, by positivity⟩
    let μ1 : Measure ℝ := gaussianReal 0 v1
    let μ2 : Measure ℝ := gaussianReal 0 v2
    let μ : Measure (ℝ × ℝ) := μ1.prod μ2
    let e : Fin m → ℝ × ℝ → ℂ := fun i z ↦
      Complex.exp ((pts i 0 * z.1 + pts i 1 * z.2 : ℝ) * Complex.I)
    have hnorm1 : ∀ i (z : ℝ × ℝ), ‖e i z‖ = 1 := fun i z ↦ by
      simpa [e] using Complex.norm_exp_ofReal_mul_I (pts i 0 * z.1 + pts i 1 * z.2)
    have he_int : ∀ i j, Integrable (fun z : ℝ × ℝ ↦ e i z * star (e j z)) μ := fun i j ↦ by
      refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul, norm_star, hnorm1, hnorm1, mul_one]
    have hker : ∀ i j,
        (∫ z : ℝ × ℝ, e i z * star (e j z) ∂μ).re =
          Real.exp (-((pts i 0 - pts j 0) ^ 2 / l1 ^ 2 + (pts i 1 - pts j 1) ^ 2 / l2 ^ 2)) := by
      intro i j
      let f1 : ℝ → ℂ := fun z1 ↦ Complex.exp ((pts i 0 - pts j 0 : ℝ) * (z1 : ℂ) * Complex.I)
      let f2 : ℝ → ℂ := fun z2 ↦ Complex.exp ((pts i 1 - pts j 1 : ℝ) * (z2 : ℂ) * Complex.I)
      have hprod : (fun z : ℝ × ℝ ↦ e i z * star (e j z)) = fun z ↦ f1 z.1 * f2 z.2 := by
        ext z
        simp only [e, f1, f2, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; push_cast; ring
      have h1d : ∀ {l : ℝ} (_ : l ≠ 0) {v : ℝ≥0} (_ : (v : ℝ) = 2 / l ^ 2) (δ : ℝ),
          ∫ x : ℝ, Complex.exp ((δ : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 v =
            (Real.exp (-(δ ^ 2 / l ^ 2)) : ℂ) := by
        intro l hl v hv δ
        have hc := charFun_gaussianReal (μ := 0) (v := v) δ
        rw [charFun_apply_real] at hc
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub] at hc
        rw [hc, Complex.ofReal_exp]
        congr 1
        have hvc : (v : ℂ) = (2 : ℂ) / (l : ℂ) ^ 2 := by
          rw [← Complex.ofReal_inj] at hv; simpa using hv
        have hlc : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
        rw [hvc]; push_cast; field_simp [hlc]
      rw [hprod, integral_prod_mul (μ := μ1) (ν := μ2) f1 f2,
        h1d hl1 rfl (pts i 0 - pts j 0), h1d hl2 rfl (pts i 1 - pts j 1),
        ← Complex.ofReal_mul, Complex.ofReal_re, ← Real.exp_add]
      congr 1; ring
    have hsum_eq : (∑ i, ∑ j, c i * (sig_g ^ 2 *
        Real.exp (-((pts i 0 - pts j 0) ^ 2 / l1 ^ 2 + (pts i 1 - pts j 1) ^ 2 / l2 ^ 2)) *
          c j)) =
        sig_g ^ 2 * ∫ z : ℝ × ℝ, ‖∑ i : Fin m, (c i : ℂ) * e i z‖ ^ 2 ∂μ := by
      have hid : ∀ z : ℝ × ℝ, (‖∑ i : Fin m, (c i : ℂ) * e i z‖ ^ 2 : ℝ) =
          ∑ i : Fin m, ∑ j : Fin m, (c i * c j) * (e i z * star (e j z)).re := by
        intro z
        have hnormSq : ((‖∑ i : Fin m, (c i : ℂ) * e i z‖ ^ 2 : ℝ) : ℂ) =
            (∑ i : Fin m, (c i : ℂ) * e i z) * star (∑ j : Fin m, (c j : ℂ) * e j z) := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          rfl
        have hre := congrArg Complex.re hnormSq
        rw [Complex.ofReal_re] at hre
        rw [hre, Finset.sum_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_sum, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
        have hm : ((c i : ℂ) * e i z) * ((c j : ℂ) * (starRingEnd ℂ) (e j z)) =
            ((c i * c j : ℝ) : ℂ) * (e i z * (starRingEnd ℂ) (e j z)) := by push_cast; ring
        rw [hm, Complex.re_ofReal_mul]
      have hfin : ∀ (s : Finset (Fin m)) (f : Fin m → ℝ × ℝ → ℝ),
          (∀ i ∈ s, Integrable (f i) μ) →
          Integrable (fun z ↦ ∑ i ∈ s, f i z) μ ∧
            ∫ z, (∑ i ∈ s, f i z) ∂μ = ∑ i ∈ s, ∫ z, f i z ∂μ := by
        intro s f hf
        classical
        revert hf; refine Finset.induction_on s (fun _ ↦ by simp) fun i t hit ih hf ↦ ?_
        obtain ⟨hi1, hi2⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
        have hfi := hf i (Finset.mem_insert_self i t)
        simp_rw [Finset.sum_insert hit]
        exact ⟨hfi.add hi1, by rw [integral_add hfi hi1, hi2]⟩
      simp_rw [hid]
      have hint1 : ∀ i : Fin m, Integrable
          (fun z : ℝ × ℝ ↦ ∑ j : Fin m, (c i * c j) * (e i z * star (e j z)).re) μ ∧
          ∫ z : ℝ × ℝ, (∑ j : Fin m, (c i * c j) * (e i z * star (e j z)).re) ∂μ =
            ∑ j : Fin m, ∫ z : ℝ × ℝ, (c i * c j) * (e i z * star (e j z)).re ∂μ := fun i ↦
        hfin Finset.univ (fun j z ↦ (c i * c j) * (e i z * star (e j z)).re)
          fun j _ ↦ ((he_int i j).re.const_mul _)
      rw [(hfin Finset.univ
        (fun i z ↦ ∑ j : Fin m, (c i * c j) * (e i z * star (e j z)).re)
        fun i _ ↦ (hint1 i).1).2]
      simp_rw [fun i ↦ (hint1 i).2, MeasureTheory.integral_const_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hre_int : ∫ a : ℝ × ℝ, (e i a * star (e j a)).re ∂μ =
          (∫ a : ℝ × ℝ, e i a * star (e j a) ∂μ).re := integral_re (he_int i j)
      rw [hre_int, hker i j]; ring
    rw [hsum_eq]
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun z ↦ sq_nonneg _)

/-! ### 2. Log-Normal Karhunen–Loève Uniform Ellipticity -/

/-- Pointwise exponential ellipticity bounds `exp (g0 - M) ≤ exp (g0 + g x) ≤ exp (g0 + M)`
whenever `|g x| ≤ M`. -/
theorem exp_ellipticity_bounds {g0 M : ℝ} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ∀ x, |g x| ≤ M) (x : EuclideanSpace ℝ (Fin 2)) :
    Real.exp (g0 - M) ≤ Real.exp (g0 + g x) ∧ Real.exp (g0 + g x) ≤ Real.exp (g0 + M) := by
  have habs := abs_le.mp (hg x)
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

/-- Uniform ellipticity of the isotropic log-normal Karhunen–Loève diffusivity
`a(x, ξ) = logNormalKLField g0 lam g x ξ • I` on `rectDomain Lx Ly` with lower bound `exp m > 0`
and upper bound `exp M` whenever `m ≤ M` and `m ≤ truncatedKLField g0 lam g x ξ ≤ M` holds on
`rectDomain Lx Ly`. -/
theorem uniformlyEllipticOn_logNormalKLField {d : ℕ} (Lx Ly m M : ℝ)
    (g0 : EuclideanSpace ℝ (Fin 2) → ℝ) (lam : Fin d → ℝ)
    (g : Fin d → EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : Fin d → ℝ) (hmM : m ≤ M)
    (hbound : ∀ x ∈ (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))),
      m ≤ truncatedKLField g0 lam g x ξ ∧ truncatedKLField g0 lam g x ξ ≤ M) :
    TauCeti.PDE.UniformlyEllipticOn (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ logNormalKLField g0 lam g x ξ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (Real.exp m) (Real.exp M) := by
  refine TauCeti.PDE.uniformlyEllipticOn_smul_one _ _ (Real.exp_pos m)
    (Real.exp_le_exp.mpr hmM) fun {x} hx ↦ ?_
  rw [logNormalKLField_def]
  exact ⟨Real.exp_le_exp.mpr (hbound x hx).1, Real.exp_le_exp.mpr (hbound x hx).2⟩

/-! ### 3. Mixed Dirichlet–Neumann Sobolev Space, Poincaré Inequality, and Lax–Milgram -/

private def pairToLp (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1, p.2]

private lemma continuous_pairToLp : Continuous pairToLp := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp h1

private def pairToLpEquiv : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.funUnique (Fin 1) ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm).trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma pairToLpEquiv_apply (p : ℝ × ℝ) : pairToLpEquiv p = pairToLp p := by
  ext i; fin_cases i <;> rfl

private lemma mp_pairToLpEquiv : MeasurePreserving pairToLpEquiv (volume.prod volume) volume := by
  have h0 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have h1 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.funUnique (Fin 1) ℝ)).symm (volume.prod volume) (volume.prod volume) :=
    ((MeasurePreserving.id volume).prod h0).symm
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm
      (volume.prod volume) volume := by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ (volume : Measure ℝ)) 0).symm
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  exact h3.comp (h2.comp h1)

private lemma rectDomain_setIntegral_eq (Lx Ly : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    ∫ x in (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))), f x =
      ∫ y in Ioo 0 Ly, ∫ t in Ioo 0 Lx, f (pairToLp (t, y)) := by
  have hpre : pairToLpEquiv ⁻¹' (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))) =
      Ioo 0 Lx ×ˢ Ioo 0 Ly := by
    ext ⟨t, y⟩
    rw [mem_preimage, pairToLpEquiv_apply, SetLike.mem_coe, mem_rectDomain_iff]
    simp [pairToLp, and_assoc]
  rw [← mp_pairToLpEquiv.setIntegral_preimage_emb pairToLpEquiv.measurableEmbedding f
    (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))), hpre]
  simp_rw [pairToLpEquiv_apply]
  have hcomp : Continuous (fun p : ℝ × ℝ ↦ f (pairToLp p)) := hf.comp continuous_pairToLp
  have hint : Integrable (fun p : ℝ × ℝ ↦ f (pairToLp p))
      ((volume.restrict (Ioo 0 Lx)).prod (volume.restrict (Ioo 0 Ly))) := by
    rw [Measure.prod_restrict]
    exact ((hcomp.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).integrable
  rw [← Measure.prod_restrict]
  exact integral_prod_symm (fun p : ℝ × ℝ ↦ f (pairToLp p)) hint

private lemma sq_intervalIntegral_le {b : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 b)) :
    (∫ t in (0 : ℝ)..b, f t) ^ 2 ≤ b * ∫ t in (0 : ℝ)..b, (f t) ^ 2 := by
  have hint1 : IntervalIntegrable f volume 0 b := hf.intervalIntegrable_of_Icc hb
  have hint2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume 0 b :=
    (hf.pow 2).intervalIntegrable_of_Icc hb
  have hnonneg : ∀ c : ℝ, 0 ≤ ∫ t in (0 : ℝ)..b, (f t - c) ^ 2 := fun c ↦
    integral_nonneg hb fun t _ ↦ sq_nonneg _
  have hquad : ∀ c : ℝ, 0 ≤ (∫ t in (0 : ℝ)..b, (f t) ^ 2) - 2 * c * (∫ t in (0 : ℝ)..b, f t) +
      c ^ 2 * b := fun c ↦ by
    have heq : (fun t ↦ (f t - c) ^ 2) = fun t ↦ (f t) ^ 2 - (2 * c) * f t + c ^ 2 := by
      ext t; ring
    have h := hnonneg c
    rw [heq, integral_add (hint2.sub (hint1.const_mul (2 * c))) intervalIntegrable_const,
      integral_sub hint2 (hint1.const_mul (2 * c)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm b (c ^ 2)] at h
    exact h
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  · have h := hquad ((∫ t in (0 : ℝ)..b, f t) / b)
    have hmul := mul_nonneg hb_pos.le h
    field_simp [hb_pos.ne'] at hmul
    linarith

private lemma slice_poincare {Lx : ℝ} (hLx : 0 < Lx) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (h0 : h 0 = 0) :
    ∫ t in (0 : ℝ)..Lx, (h t) ^ 2 ≤ Lx ^ 2 * ∫ s in (0 : ℝ)..Lx, (deriv h s) ^ 2 := by
  have hcont : Continuous (deriv h) := hh.continuous_deriv le_rfl
  have hpt : ∀ t ∈ Icc 0 Lx, (h t) ^ 2 ≤ Lx * ∫ s in (0 : ℝ)..Lx, (deriv h s) ^ 2 := fun t ht ↦ by
    have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt h (deriv h s) s := fun s _ ↦
      (hh.differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hftc : h t = ∫ s in (0 : ℝ)..t, deriv h s := by
      rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t), h0, sub_zero]
    have hcs := sq_intervalIntegral_le ht.1 hcont.continuousOn
    rw [← hftc] at hcs
    have hmono : ∫ s in (0 : ℝ)..t, (deriv h s) ^ 2 ≤ ∫ s in (0 : ℝ)..Lx, (deriv h s) ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((hcont.pow 2).intervalIntegrable 0 Lx)
    calc (h t) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, (deriv h s) ^ 2 := hcs
      _ ≤ Lx * ∫ s in (0 : ℝ)..t, (deriv h s) ^ 2 :=
          mul_le_mul_of_nonneg_right ht.2
            (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
      _ ≤ Lx * ∫ s in (0 : ℝ)..Lx, (deriv h s) ^ 2 := mul_le_mul_of_nonneg_left hmono hLx.le
  calc ∫ t in (0 : ℝ)..Lx, (h t) ^ 2
      ≤ ∫ _ in (0 : ℝ)..Lx, Lx * ∫ s in (0 : ℝ)..Lx, (deriv h s) ^ 2 := by
        refine intervalIntegral.integral_mono_on hLx.le
          ((hh.continuous.pow 2).intervalIntegrable 0 Lx)
          intervalIntegrable_const fun t ht ↦ hpt t ht
    _ = Lx ^ 2 * ∫ s in (0 : ℝ)..Lx, (deriv h s) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

/-- Pre-Hilbert submodule of `C¹` functions on `(0, Lx) × (0, Ly)` vanishing on the vertical
Dirichlet sides `x₀ ≤ 0` and `Lx ≤ x₀` and unconstrained on the horizontal Neumann sides. -/
def rectMixedSmoothSubmodule (Lx Ly : ℝ) :
    Submodule ℝ (TauCeti.W1p volume (rectDomain Lx Ly) 2) where
  carrier := {u | ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 φ ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), x 0 ≤ 0 ∨ Lx ≤ x 0 → φ x = 0) ∧
    TauCeti.W1p.value u =ᵐ[volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))] φ ∧
    TauCeti.W1p.gradient u =ᵐ[volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))]
      ∇ φ}
  zero_mem' := by
    refine ⟨0, contDiff_const, fun _ _ ↦ rfl, ?_, ?_⟩
    · have hv0 : TauCeti.W1p.value (0 : TauCeti.W1p volume (rectDomain Lx Ly) 2) = 0 := by
        rw [← TauCeti.W1p.valueL_apply, map_zero]
      rw [hv0]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))))
    · have hg0 : TauCeti.W1p.gradient (0 : TauCeti.W1p volume (rectDomain Lx Ly) 2) = 0 := by
        rw [← TauCeti.W1p.gradientL_apply, map_zero]
      rw [hg0]
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))))] with x hx
      rw [hx, Pi.zero_apply]
      exact (gradient_const (c := (0 : ℝ)) (x := x)).symm
  add_mem' := by
    rintro u v ⟨φ, hφ, hφ_bc, hφ_v, hφ_g⟩ ⟨ψ, hψ, hψ_bc, hψ_v, hψ_g⟩
    refine ⟨φ + ψ, hφ.add hψ, fun x hx ↦ by simp [hφ_bc x hx, hψ_bc x hx], ?_, ?_⟩
    · filter_upwards [TauCeti.W1p.value_add_ae u v, hφ_v, hψ_v] with x hx1 hx2 hx3
      rw [hx1, Pi.add_apply, hx2, hx3, Pi.add_apply]
    · filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v),
        hφ_g, hψ_g] with x hx1 hx2 hx3
      have hd : ∇ (φ + ψ) x = ∇ φ x + ∇ ψ x := TauCeti.gradient_add
        (hφ.differentiable one_ne_zero).differentiableAt
        (hψ.differentiable one_ne_zero).differentiableAt
      change (TauCeti.W1p.gradient (u + v) : EuclideanSpace ℝ (Fin 2) → _) x = (∇ (φ + ψ)) x
      rw [TauCeti.W1p.gradient_add, hx1, Pi.add_apply, hx2, hx3, hd]
  smul_mem' := by
    rintro c u ⟨φ, hφ, hφ_bc, hφ_v, hφ_g⟩
    refine ⟨c • φ, hφ.const_smul c, fun x hx ↦ by simp [hφ_bc x hx], ?_, ?_⟩
    · filter_upwards [TauCeti.W1p.value_smul_ae c u, hφ_v] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, Pi.smul_apply]
    · filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient u), hφ_g] with x hx1 hx2
      have hd : ∇ (c • φ) x = c • ∇ φ x := by
        simpa using TauCeti.gradient_const_smul (f := φ) (x := x) c
      change (TauCeti.W1p.gradient (c • u) : EuclideanSpace ℝ (Fin 2) → _) x = ∇ (c • φ) x
      rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply, hx1,
        Pi.smul_apply, hx2, hd]

/-- Mixed Dirichlet–Neumann Sobolev space `V_mix(D)`: closure in `H¹(D)` of `C¹` functions
vanishing on the vertical Dirichlet sides `x₀ = 0, Lx` while remaining unconstrained on the
horizontal Neumann sides `x₁ = 0, Ly`. -/
def rectMixedDirichletSubmodule (Lx Ly : ℝ) :
    Submodule ℝ (TauCeti.W1p volume (rectDomain Lx Ly) 2) :=
  (rectMixedSmoothSubmodule Lx Ly).topologicalClosure

/-- `rectMixedDirichletSubmodule` is topologically closed in `H¹(D)`. -/
theorem isClosed_rectMixedDirichletSubmodule (Lx Ly : ℝ) :
    IsClosed (rectMixedDirichletSubmodule Lx Ly :
      Set (TauCeti.W1p volume (rectDomain Lx Ly) 2)) :=
  (rectMixedSmoothSubmodule Lx Ly).isClosed_topologicalClosure

/-- Every `H¹₀(D)` test function (`w1p0Submodule`) belongs to the mixed-boundary subspace
`rectMixedDirichletSubmodule Lx Ly`. -/
theorem w1p0Submodule_le_rectMixedDirichletSubmodule (Lx Ly : ℝ) :
    TauCeti.w1p0Submodule volume (rectDomain Lx Ly) 2 ≤ rectMixedDirichletSubmodule Lx Ly := by
  refine TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_rectMixedDirichletSubmodule Lx Ly)
    fun φ ↦ ?_
  refine (rectMixedSmoothSubmodule Lx Ly).le_topologicalClosure ?_
  refine ⟨(φ : EuclideanSpace ℝ (Fin 2) → ℝ), φ.contDiff.of_le (by simp), fun x hx ↦ ?_,
    TauCeti.W1p.value_ofTestFunctionₗ_ae φ, ?_⟩
  · by_contra hne
    have hmem := φ.tsupport_subset (subset_tsupport _ hne)
    rw [rectDomain_def, SetLike.mem_coe, TauCeti.PDE.mem_openBox_iff] at hmem
    have h0 := hmem 0
    simp only [Matrix.cons_val_zero] at h0
    rcases hx with hx | hx <;> linarith [h0.1, h0.2]
  · rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ

/-- Mixed-BC Poincaré inequality on `V_mix(D)`: every `u ∈ rectMixedDirichletSubmodule Lx Ly`
(with `Lx > 0`) satisfies `‖W1p.value u‖ ≤ Lx * ‖W1p.gradient u‖`, proved via slice-wise 1D
Poincaré and Fubini without requiring vanishing on `x₁ = 0, Ly`. -/
theorem norm_value_le_mul_norm_gradient_rectMixed {Lx Ly : ℝ} (hLx : 0 < Lx)
    {u : TauCeti.W1p volume (rectDomain Lx Ly) 2} (hu : u ∈ rectMixedDirichletSubmodule Lx Ly) :
    ‖TauCeti.W1p.value u‖ ≤ Lx * ‖TauCeti.W1p.gradient u‖ := by
  have hclosedL : IsClosed {v : TauCeti.W1p volume (rectDomain Lx Ly) 2 |
      ‖TauCeti.W1p.valueL v‖ ≤ Lx * ‖TauCeti.W1p.gradientL v‖} :=
    isClosed_le
      (TauCeti.W1p.valueL (mu := volume) (Omega := rectDomain Lx Ly) (p := 2)).continuous.norm
      ((TauCeti.W1p.gradientL (mu := volume) (Omega := rectDomain Lx Ly)
        (p := 2)).continuous.norm.const_mul _)
  have hclosed : IsClosed {v : TauCeti.W1p volume (rectDomain Lx Ly) 2 |
      ‖TauCeti.W1p.value v‖ ≤ Lx * ‖TauCeti.W1p.gradient v‖} := by
    simpa only [TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply] using hclosedL
  refine closure_minimal (fun v hv ↦ ?_) hclosed hu
  obtain ⟨φ, hφ, hφ_bc, hφ_v, hφ_g⟩ := hv
  have hsq : ‖TauCeti.W1p.value v‖ ^ 2 ≤ Lx ^ 2 * ‖TauCeti.W1p.gradient v‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hv_eq : ∫ x in (rectDomain Lx Ly : Set _), (TauCeti.W1p.value v x) ^ 2 =
        ∫ x in (rectDomain Lx Ly : Set _), (φ x) ^ 2 :=
      setIntegral_congr_ae (rectDomain Lx Ly).isOpen.measurableSet
        (ae_imp_of_ae_restrict (hφ_v.mono fun x hx ↦ by rw [hx]))
    have hg_eq : ∫ x in (rectDomain Lx Ly : Set _), ‖TauCeti.W1p.gradient v x‖ ^ 2 =
        ∫ x in (rectDomain Lx Ly : Set _), ‖∇ φ x‖ ^ 2 :=
      setIntegral_congr_ae (rectDomain Lx Ly).isOpen.measurableSet
        (ae_imp_of_ae_restrict (hφ_g.mono fun x hx ↦ by rw [hx]))
    rw [hv_eq, hg_eq]
    have hφ_sq : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ x ^ 2) :=
      hφ.continuous.pow 2
    have hgrad_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖∇ φ x‖ ^ 2) :=
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
        (hφ.continuous_fderiv one_ne_zero)).norm.pow 2)
    rw [rectDomain_setIntegral_eq Lx Ly hφ_sq,
      rectDomain_setIntegral_eq Lx Ly hgrad_cont]
    have hint_fubini : ∀ {g : EuclideanSpace ℝ (Fin 2) → ℝ}, Continuous g →
        IntegrableOn (fun y ↦ ∫ t in Ioo 0 Lx, g (pairToLp (t, y))) (Ioo 0 Ly) := by
      intro g hg
      have hcomp : Continuous (fun p : ℝ × ℝ ↦ g (pairToLp p)) := hg.comp continuous_pairToLp
      have hint : Integrable (fun p : ℝ × ℝ ↦ g (pairToLp p))
          ((volume.restrict (Ioo 0 Lx)).prod (volume.restrict (Ioo 0 Ly))) := by
        rw [Measure.prod_restrict]
        exact ((hcomp.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).integrable
      exact hint.integral_prod_right
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on (hint_fubini hφ_sq)
      ((hint_fubini hgrad_cont).const_mul _) measurableSet_Ioo fun y _ ↦ ?_
    let h : ℝ → ℝ := fun t ↦ φ (pairToLp (t, y))
    have hh_line : ContDiff ℝ 1 (fun t : ℝ ↦ pairToLp (t, y)) := by
      have hlin : (fun t : ℝ ↦ pairToLp (t, y)) =
          fun t ↦ pairToLp (0, y) + t • EuclideanSpace.single 0 (1 : ℝ) := by
        ext t i; fin_cases i <;> simp [pairToLp]
      rw [hlin]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have hh : ContDiff ℝ 1 h := hφ.comp hh_line
    have h0 : h 0 = 0 := hφ_bc (pairToLp (0, y)) (Or.inl (by simp [pairToLp]))
    have hsp := slice_poincare hLx hh h0
    have hderiv_le : ∀ t : ℝ, (deriv h t) ^ 2 ≤ ‖∇ φ (pairToLp (t, y))‖ ^ 2 := fun t ↦ by
      have hline_deriv : HasDerivAt (fun s : ℝ ↦ pairToLp (s, y))
          (EuclideanSpace.single 0 (1 : ℝ)) t := by
        have hlin : (fun s : ℝ ↦ pairToLp (s, y)) =
            fun s ↦ pairToLp (0, y) + s • EuclideanSpace.single 0 (1 : ℝ) := by
          ext s i; fin_cases i <;> simp [pairToLp]
        have hd : HasDerivAt (fun s : ℝ ↦ pairToLp (0, y) + s • EuclideanSpace.single 0 (1 : ℝ))
            (0 + (1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) t :=
          (hasDerivAt_const t (pairToLp (0, y))).add
            ((hasDerivAt_id t).smul_const (EuclideanSpace.single 0 (1 : ℝ)))
        rw [zero_add, one_smul] at hd
        simpa only [← hlin] using hd
      have hhd : HasDerivAt h (⟪∇ φ (pairToLp (t, y)), EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ) t := by
        have hgrad : HasGradientAt φ (∇ φ (pairToLp (t, y))) (pairToLp (t, y)) :=
          (hφ.differentiable one_ne_zero).differentiableAt.hasGradientAt
        simpa [h, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          hgrad.hasFDerivAt.comp_hasDerivAt t hline_deriv
      rw [hhd.deriv]
      have hcs := abs_real_inner_le_norm (∇ φ (pairToLp (t, y))) (EuclideanSpace.single 0 (1 : ℝ))
      have hnorm_e : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
      rw [hnorm_e, mul_one] at hcs
      have hsq_le : |⟪∇ φ (pairToLp (t, y)), EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ| ^ 2 ≤
          ‖∇ φ (pairToLp (t, y))‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rwa [sq_abs] at hsq_le
    have h1 : ∫ t in Ioo 0 Lx, (φ (pairToLp (t, y))) ^ 2 = ∫ t in (0 : ℝ)..Lx, (h t) ^ 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hLx.le]
    have h2 : ∫ t in (0 : ℝ)..Lx, (deriv h t) ^ 2 ≤
        ∫ t in Ioo 0 Lx, ‖∇ φ (pairToLp (t, y))‖ ^ 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hLx.le]
      exact intervalIntegral.integral_mono_on hLx.le
        (((hh.continuous_deriv le_rfl).pow 2).intervalIntegrable 0 Lx)
        ((hgrad_cont.comp hh_line.continuous).intervalIntegrable 0 Lx) fun t _ ↦ hderiv_le t
    calc ∫ t in Ioo 0 Lx, (φ (pairToLp (t, y))) ^ 2
        = ∫ t in (0 : ℝ)..Lx, (h t) ^ 2 := h1
      _ ≤ Lx ^ 2 * ∫ t in (0 : ℝ)..Lx, (deriv h t) ^ 2 := hsp
      _ ≤ Lx ^ 2 * ∫ t in Ioo 0 Lx, ‖∇ φ (pairToLp (t, y))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hnonneg : 0 ≤ Lx * ‖TauCeti.W1p.gradient v‖ := mul_nonneg hLx.le (norm_nonneg _)
  have hsq' : ‖TauCeti.W1p.value v‖ ^ 2 ≤ (Lx * ‖TauCeti.W1p.gradient v‖) ^ 2 := by
    calc ‖TauCeti.W1p.value v‖ ^ 2 ≤ Lx ^ 2 * ‖TauCeti.W1p.gradient v‖ ^ 2 := hsq
      _ = (Lx * ‖TauCeti.W1p.gradient v‖) ^ 2 := by ring
  rcases le_or_gt ‖TauCeti.W1p.value v‖ (Lx * ‖TauCeti.W1p.gradient v‖) with h | h
  · exact h
  · nlinarith

private lemma memLp_energyIntegrand_rectDomain {Lx Ly a_l a_u : ℝ}
    {a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (h_ell : TauCeti.PDE.UniformlyEllipticOn
      (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))) a a_l a_u)
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))))) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rcases TauCeti.PDE.uniformlyEllipticOn_iff.mp h_ell with ⟨hal, hlu, hell⟩
  exact TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0)
    (hal.le.trans hlu) ha_meas aestronglyMeasurable_const
    aestronglyMeasurable_const (fun x hx η ξ ↦ (hell hx).2 η ξ)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private def rectMixedEnergyFormL {Lx Ly : ℝ}
    {a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))))) :
    (rectMixedDirichletSubmodule Lx Ly) →L[ℝ] (rectMixedDirichletSubmodule Lx Ly) →L[ℝ] ℝ :=
  (TauCeti.PDE.energyFormH1L hcoeff).bilinearComp
    (rectMixedDirichletSubmodule Lx Ly).subtypeL
    (rectMixedDirichletSubmodule Lx Ly).subtypeL

private lemma rectMixedEnergyFormL_apply {Lx Ly : ℝ}
    {a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))))
    (u v : rectMixedDirichletSubmodule Lx Ly) :
    rectMixedEnergyFormL hcoeff u v =
      TauCeti.PDE.energyFormH1 a 0 0
        (u : TauCeti.W1p volume (rectDomain Lx Ly) 2)
        (v : TauCeti.W1p volume (rectDomain Lx Ly) 2) := by
  simp only [rectMixedEnergyFormL, ContinuousLinearMap.bilinearComp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, TauCeti.PDE.energyFormH1L_apply]
  rfl

private lemma energyFormH1_add_left_rect {Lx Ly : ℝ}
    {a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))))
    (u₁ u₂ v : TauCeti.W1p volume (rectDomain Lx Ly) 2) :
    TauCeti.PDE.energyFormH1 a 0 0 (u₁ + u₂) v =
      TauCeti.PDE.energyFormH1 a 0 0 u₁ v + TauCeti.PDE.energyFormH1 a 0 0 u₂ v := by
  have h1 : (TauCeti.PDE.energyFormH1L hcoeff) (u₁ + u₂) v =
      (TauCeti.PDE.energyFormH1L hcoeff) u₁ v + (TauCeti.PDE.energyFormH1L hcoeff) u₂ v := by
    rw [map_add, add_apply]
  simp only [TauCeti.PDE.energyFormH1L_apply] at h1
  exact h1

private lemma energyFormH1_sub_left_rect {Lx Ly : ℝ}
    {a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))))
    (u₁ u₂ v : TauCeti.W1p volume (rectDomain Lx Ly) 2) :
    TauCeti.PDE.energyFormH1 a 0 0 (u₁ - u₂) v =
      TauCeti.PDE.energyFormH1 a 0 0 u₁ v - TauCeti.PDE.energyFormH1 a 0 0 u₂ v := by
  have h1 : (TauCeti.PDE.energyFormH1L hcoeff) (u₁ - u₂) v =
      (TauCeti.PDE.energyFormH1L hcoeff) u₁ v - (TauCeti.PDE.energyFormH1L hcoeff) u₂ v := by
    rw [map_sub, sub_apply]
  simp only [TauCeti.PDE.energyFormH1L_apply] at h1
  exact h1

private lemma isCoercive_rectMixedEnergyForm {Lx Ly a_l a_u : ℝ} (hLx : 0 < Lx)
    {a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (h_ell : TauCeti.PDE.UniformlyEllipticOn
      (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))) a a_l a_u)
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))))
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))))) :
    IsCoercive (rectMixedEnergyFormL hcoeff) := by
  rcases TauCeti.PDE.uniformlyEllipticOn_iff.mp h_ell with ⟨hal, -, -⟩
  refine ⟨a_l / (Lx ^ 2 + 1), div_pos hal (by positivity), fun u ↦ ?_⟩
  have hlow := h_ell.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (gamma := 0) ha_meas
    aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    (norm_value_le_mul_norm_gradient_rectMixed hLx u.2)
  change a_l / (Lx ^ 2 + 1) * ‖(u : TauCeti.W1p volume (rectDomain Lx Ly) 2)‖ ^ 2 ≤
    TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p volume (rectDomain Lx Ly) 2)
      (u : TauCeti.W1p volume (rectDomain Lx Ly) 2) at hlow
  rw [rectMixedEnergyFormL_apply, ← Submodule.norm_coe]
  calc a_l / (Lx ^ 2 + 1) * ‖(u : TauCeti.W1p volume (rectDomain Lx Ly) 2)‖ *
        ‖(u : TauCeti.W1p volume (rectDomain Lx Ly) 2)‖
      = a_l / (Lx ^ 2 + 1) * ‖(u : TauCeti.W1p volume (rectDomain Lx Ly) 2)‖ ^ 2 := by ring
    _ ≤ TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p volume (rectDomain Lx Ly) 2)
          (u : TauCeti.W1p volume (rectDomain Lx Ly) 2) := hlow

/-- Lax–Milgram existence and uniqueness on `(0, Lx) × (0, Ly)` with mixed Dirichlet–Neumann
boundary conditions: for any uniformly elliptic diffusivity `a` on `rectDomain Lx Ly` and forcing
`f ∈ L²(D)`, there exists a unique `u ∈ V_mix(D)` satisfying `∫_D a(x) ∇u · ∇v = ∫_D f v` for
all `v ∈ V_mix(D)`. -/
theorem existsUnique_rectMixedSol {Lx Ly a_l a_u : ℝ} (hLx : 0 < Lx)
    {a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (h_ell : TauCeti.PDE.UniformlyEllipticOn
      (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))) a a_l a_u)
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))))
    (f : Lp ℝ 2 (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃! u : rectMixedDirichletSubmodule Lx Ly, ∀ v : rectMixedDirichletSubmodule Lx Ly,
      TauCeti.PDE.energyFormH1 a 0 0
          (u : TauCeti.W1p volume (rectDomain Lx Ly) 2)
          (v : TauCeti.W1p volume (rectDomain Lx Ly) 2) =
        ⟪f, TauCeti.W1p.value (v : TauCeti.W1p volume (rectDomain Lx Ly) 2)⟫_ℝ := by
  let _ : CompleteSpace (rectMixedDirichletSubmodule Lx Ly) :=
    (isClosed_rectMixedDirichletSubmodule Lx Ly).completeSpace_coe
  have hcoeff := memLp_energyIntegrand_rectDomain h_ell ha_meas
  have hcoer : IsCoercive (rectMixedEnergyFormL hcoeff) :=
    isCoercive_rectMixedEnergyForm hLx h_ell ha_meas hcoeff
  let ℓ : StrongDual ℝ (rectMixedDirichletSubmodule Lx Ly) :=
    ((innerSL ℝ f).comp TauCeti.W1p.valueL).comp (rectMixedDirichletSubmodule Lx Ly).subtypeL
  obtain ⟨u, hu, huniq⟩ := hcoer.existsUnique_forall_eq ℓ
  have hL : ∀ v : rectMixedDirichletSubmodule Lx Ly,
      ℓ v = ⟪f, TauCeti.W1p.value (v : TauCeti.W1p volume (rectDomain Lx Ly) 2)⟫_ℝ := fun v ↦ by
    simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply, TauCeti.W1p.valueL_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype]
  refine ⟨u, fun v ↦ (rectMixedEnergyFormL_apply hcoeff u v).symm.trans ((hu v).trans (hL v)),
    fun w hw ↦ huniq w fun v ↦
      (rectMixedEnergyFormL_apply hcoeff w v).trans ((hw v).trans (hL v).symm)⟩

/-- A priori energy estimate on `V_mix(D)`: any mixed-BC weak solution `u ∈ V_mix(D)` satisfies
`‖u‖_{H¹(D)} ≤ ((Lx² + 1) / a_l) ‖f‖_{L²(D)}`. -/
theorem norm_le_of_rectMixedSol {Lx Ly a_l a_u : ℝ} (hLx : 0 < Lx)
    {a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (h_ell : TauCeti.PDE.UniformlyEllipticOn
      (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))) a a_l a_u)
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))))
    {f : Lp ℝ 2 (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))))}
    {u : rectMixedDirichletSubmodule Lx Ly}
    (hu : ∀ v : rectMixedDirichletSubmodule Lx Ly,
      TauCeti.PDE.energyFormH1 a 0 0
          (u : TauCeti.W1p volume (rectDomain Lx Ly) 2)
          (v : TauCeti.W1p volume (rectDomain Lx Ly) 2) =
        ⟪f, TauCeti.W1p.value (v : TauCeti.W1p volume (rectDomain Lx Ly) 2)⟫_ℝ) :
    ‖(u : TauCeti.W1p volume (rectDomain Lx Ly) 2)‖ ≤ (Lx ^ 2 + 1) / a_l * ‖f‖ := by
  rcases TauCeti.PDE.uniformlyEllipticOn_iff.mp h_ell with ⟨hal, -, -⟩
  have hlow := h_ell.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (gamma := 0) ha_meas
    aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    (norm_value_le_mul_norm_gradient_rectMixed hLx u.2)
  change a_l / (Lx ^ 2 + 1) * ‖(u : TauCeti.W1p volume (rectDomain Lx Ly) 2)‖ ^ 2 ≤
    TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p volume (rectDomain Lx Ly) 2)
      (u : TauCeti.W1p volume (rectDomain Lx Ly) 2) at hlow
  rw [hu u] at hlow
  have hrhs : ⟪f, TauCeti.W1p.value (u : TauCeti.W1p volume (rectDomain Lx Ly) 2)⟫_ℝ ≤
      ‖f‖ * ‖(u : TauCeti.W1p volume (rectDomain Lx Ly) 2)‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le _) (norm_nonneg _)))
  have hc : 0 < a_l / (Lx ^ 2 + 1) := div_pos hal (by positivity)
  rcases (norm_nonneg (u : TauCeti.W1p volume (rectDomain Lx Ly) 2)).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hmul : a_l / (Lx ^ 2 + 1) * ‖(u : TauCeti.W1p volume (rectDomain Lx Ly) 2)‖ ≤ ‖f‖ := by
      nlinarith
    calc ‖(u : TauCeti.W1p volume (rectDomain Lx Ly) 2)‖
        = (Lx ^ 2 + 1) / a_l * (a_l / (Lx ^ 2 + 1) *
            ‖(u : TauCeti.W1p volume (rectDomain Lx Ly) 2)‖) := by
          field_simp [hal.ne', (by positivity : Lx ^ 2 + 1 ≠ 0)]
      _ ≤ (Lx ^ 2 + 1) / a_l * ‖f‖ := mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Lipschitz continuous dependence of mixed-BC weak solutions on the forcing term: if `u₁` and
`u₂` solve the mixed BVP with forcings `f₁` and `f₂` respectively, then
`‖u₁ - u₂‖_{H¹(D)} ≤ ((Lx² + 1) / a_l) ‖f₁ - f₂‖_{L²(D)}`. -/
theorem norm_sub_rectMixedSol_le {Lx Ly a_l a_u : ℝ} (hLx : 0 < Lx)
    {a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (h_ell : TauCeti.PDE.UniformlyEllipticOn
      (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))) a a_l a_u)
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))))
    {f₁ f₂ : Lp ℝ 2 (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))))}
    {u₁ u₂ : rectMixedDirichletSubmodule Lx Ly}
    (hu₁ : ∀ v : rectMixedDirichletSubmodule Lx Ly,
      TauCeti.PDE.energyFormH1 a 0 0
          (u₁ : TauCeti.W1p volume (rectDomain Lx Ly) 2)
          (v : TauCeti.W1p volume (rectDomain Lx Ly) 2) =
        ⟪f₁, TauCeti.W1p.value (v : TauCeti.W1p volume (rectDomain Lx Ly) 2)⟫_ℝ)
    (hu₂ : ∀ v : rectMixedDirichletSubmodule Lx Ly,
      TauCeti.PDE.energyFormH1 a 0 0
          (u₂ : TauCeti.W1p volume (rectDomain Lx Ly) 2)
          (v : TauCeti.W1p volume (rectDomain Lx Ly) 2) =
        ⟪f₂, TauCeti.W1p.value (v : TauCeti.W1p volume (rectDomain Lx Ly) 2)⟫_ℝ) :
    ‖(u₁ : TauCeti.W1p volume (rectDomain Lx Ly) 2) -
        (u₂ : TauCeti.W1p volume (rectDomain Lx Ly) 2)‖ ≤
      (Lx ^ 2 + 1) / a_l * ‖f₁ - f₂‖ := by
  have hcoeff := memLp_energyIntegrand_rectDomain h_ell ha_meas
  have hdiff : ∀ v : rectMixedDirichletSubmodule Lx Ly,
      TauCeti.PDE.energyFormH1 a 0 0
          (((u₁ - u₂ : rectMixedDirichletSubmodule Lx Ly) :
            TauCeti.W1p volume (rectDomain Lx Ly) 2))
          (v : TauCeti.W1p volume (rectDomain Lx Ly) 2) =
        ⟪f₁ - f₂, TauCeti.W1p.value (v : TauCeti.W1p volume (rectDomain Lx Ly) 2)⟫_ℝ := by
    intro v
    rw [Submodule.coe_sub, energyFormH1_sub_left_rect hcoeff, hu₁ v, hu₂ v, inner_sub_left]
  rw [← Submodule.coe_sub]
  exact norm_le_of_rectMixedSol hLx h_ell ha_meas hdiff

/-- Existence of a Sobolev boundary lift `g ∈ H¹((0, Lx) × (0, Ly))` (`0 < Lx`) equal almost
everywhere to the affine profile `x ↦ u_L + ((u_R - u_L) / Lx) * x 0` (attaining `u_L` at `x₀ = 0`
and `u_R` at `x₀ = Lx`) with constant horizontal weak gradient
`EuclideanSpace.single 0 ((u_R - u_L) / Lx)` (having zero vertical normal derivative on
`x₁ = 0, Ly`). -/
theorem exists_rectMixedBoundaryLift {Lx : ℝ} (Ly u_L u_R : ℝ) (hLx : 0 < Lx) :
    let profile : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u_L + ((u_R - u_L) / Lx) * x 0
    (∀ x : EuclideanSpace ℝ (Fin 2), x 0 = 0 → profile x = u_L) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), x 0 = Lx → profile x = u_R) ∧
    ∃ g : TauCeti.W1p volume (rectDomain Lx Ly) 2,
      TauCeti.W1p.value g =ᵐ[volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))]
        profile ∧
      TauCeti.W1p.gradient g =ᵐ[volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))]
        (fun _ ↦ EuclideanSpace.single 0 ((u_R - u_L) / Lx)) := by
  intro profile
  have hleft : ∀ x : EuclideanSpace ℝ (Fin 2), x 0 = 0 → profile x = u_L := fun x hx ↦ by
    simp [profile, hx]
  have hright : ∀ x : EuclideanSpace ℝ (Fin 2), x 0 = Lx → profile x = u_R := fun x hx ↦ by
    dsimp only [profile]; rw [hx, div_mul_cancel₀ _ hLx.ne', add_sub_cancel]
  refine ⟨hleft, hright, ?_⟩
  have hb : Bornology.IsBounded (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [rectDomain_def]
    exact TauCeti.PDE.isBounded_openBox ![0, 0] ![Lx, Ly]
  have hfin : IsFiniteMeasure
      (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top
  let _ : IsFiniteMeasure
      (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))) := hfin
  obtain ⟨v₀, hv₀, hg₀⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (p := 2) hb (EuclideanSpace.proj (0 : Fin 2))
  let slope : ℝ := (u_R - u_L) / Lx
  refine ⟨slope • v₀ + TauCeti.W1p.const u_L, ?_, ?_⟩
  · filter_upwards [TauCeti.W1p.value_add_const_ae (slope • v₀) u_L,
      TauCeti.W1p.value_smul_ae slope v₀, hv₀] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, add_comm]
    rfl
  · have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        (EuclideanSpace.proj (0 : Fin 2)) = EuclideanSpace.single 0 (1 : ℝ) := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
      ext y
      simp [EuclideanSpace.inner_single_left]
    rw [TauCeti.W1p.gradient_add_const, ← TauCeti.W1p.gradientL_apply, map_smul,
      TauCeti.W1p.gradientL_apply]
    filter_upwards [Lp.coeFn_smul slope (TauCeti.W1p.gradient v₀), hg₀] with x h1 h2
    rw [h1, Pi.smul_apply, h2, hdual]
    ext i; fin_cases i <;> simp [slope]

/-- Chosen affine Dirichlet boundary lift `g(x) = u_L + ((u_R - u_L) / Lx) * x 0` (`0 < Lx`) in
`H¹(D)` taking values `u_L` at `x₀ = 0` and `u_R` at `x₀ = Lx`, with zero vertical normal
derivative on `x₁ = 0, Ly`. -/
def rectMixedBoundaryLift {Lx : ℝ} (Ly u_L u_R : ℝ) (hLx : 0 < Lx) :
    TauCeti.W1p volume (rectDomain Lx Ly) 2 :=
  (exists_rectMixedBoundaryLift Ly u_L u_R hLx).2.2.choose

/-- Almost-everywhere value characterization of `rectMixedBoundaryLift`. -/
theorem value_rectMixedBoundaryLift_ae {Lx : ℝ} (Ly u_L u_R : ℝ) (hLx : 0 < Lx) :
    TauCeti.W1p.value (rectMixedBoundaryLift Ly u_L u_R hLx)
      =ᵐ[volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))]
        (fun x ↦ u_L + ((u_R - u_L) / Lx) * x 0) :=
  (exists_rectMixedBoundaryLift Ly u_L u_R hLx).2.2.choose_spec.1

/-- Almost-everywhere weak-gradient characterization of `rectMixedBoundaryLift`. -/
theorem gradient_rectMixedBoundaryLift_ae {Lx : ℝ} (Ly u_L u_R : ℝ) (hLx : 0 < Lx) :
    TauCeti.W1p.gradient (rectMixedBoundaryLift Ly u_L u_R hLx)
      =ᵐ[volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))]
        (fun _ ↦ EuclideanSpace.single 0 ((u_R - u_L) / Lx)) :=
  (exists_rectMixedBoundaryLift Ly u_L u_R hLx).2.2.choose_spec.2

/-- Existence and uniqueness for the inhomogeneous mixed Dirichlet–Neumann BVP via boundary
lifting: for any boundary lift `g ∈ H¹(D)` and forcing `f ∈ L²(D)`, there exists a unique
`u ∈ H¹(D)` with `u - g ∈ V_mix(D)` solving the weak mixed BVP against all `v ∈ V_mix(D)`. -/
theorem existsUnique_rectMixedSol_lifted {Lx Ly a_l a_u : ℝ} (hLx : 0 < Lx)
    {a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (h_ell : TauCeti.PDE.UniformlyEllipticOn
      (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))) a a_l a_u)
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2)))))
    (g : TauCeti.W1p volume (rectDomain Lx Ly) 2)
    (f : Lp ℝ 2 (volume.restrict (rectDomain Lx Ly : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃! u : TauCeti.W1p volume (rectDomain Lx Ly) 2,
      u - g ∈ rectMixedDirichletSubmodule Lx Ly ∧
      ∀ v : rectMixedDirichletSubmodule Lx Ly,
        TauCeti.PDE.energyFormH1 a 0 0 u (v : TauCeti.W1p volume (rectDomain Lx Ly) 2) =
          ⟪f, TauCeti.W1p.value (v : TauCeti.W1p volume (rectDomain Lx Ly) 2)⟫_ℝ := by
  let _ : CompleteSpace (rectMixedDirichletSubmodule Lx Ly) :=
    (isClosed_rectMixedDirichletSubmodule Lx Ly).completeSpace_coe
  have hcoeff := memLp_energyIntegrand_rectDomain h_ell ha_meas
  have hcoer : IsCoercive (rectMixedEnergyFormL hcoeff) :=
    isCoercive_rectMixedEnergyForm hLx h_ell ha_meas hcoeff
  let ℓ : StrongDual ℝ (rectMixedDirichletSubmodule Lx Ly) :=
    (((innerSL ℝ f).comp TauCeti.W1p.valueL) - TauCeti.PDE.energyFormH1L hcoeff g).comp
      (rectMixedDirichletSubmodule Lx Ly).subtypeL
  obtain ⟨w, hw, huniq⟩ := hcoer.existsUnique_forall_eq ℓ
  have hleq : ∀ v : rectMixedDirichletSubmodule Lx Ly,
      ℓ v = ⟪f, TauCeti.W1p.value (v : TauCeti.W1p volume (rectDomain Lx Ly) 2)⟫_ℝ -
        TauCeti.PDE.energyFormH1 a 0 0 g (v : TauCeti.W1p volume (rectDomain Lx Ly) 2) := fun v ↦ by
    simp only [ℓ, ContinuousLinearMap.comp_apply, sub_apply,
      innerSL_apply_apply, TauCeti.W1p.valueL_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, TauCeti.PDE.energyFormH1L_apply]
    rfl
  refine ⟨g + (w : TauCeti.W1p volume (rectDomain Lx Ly) 2), ⟨by simp, fun v ↦ ?_⟩, ?_⟩
  · have hwv : TauCeti.PDE.energyFormH1 a 0 0
        (w : TauCeti.W1p volume (rectDomain Lx Ly) 2)
        (v : TauCeti.W1p volume (rectDomain Lx Ly) 2) = ℓ v :=
      (rectMixedEnergyFormL_apply hcoeff w v).symm.trans (hw v)
    rw [energyFormH1_add_left_rect hcoeff, hwv, hleq v]
    ring
  · rintro u' ⟨hu'_mem, hu'⟩
    let w' : rectMixedDirichletSubmodule Lx Ly := ⟨u' - g, hu'_mem⟩
    have hw'_eq : w' = w := huniq w' fun v ↦ by
      have h1 : TauCeti.PDE.energyFormH1 a 0 0
          (g + (w' : TauCeti.W1p volume (rectDomain Lx Ly) 2))
          (v : TauCeti.W1p volume (rectDomain Lx Ly) 2) =
        ⟪f, TauCeti.W1p.value (v : TauCeti.W1p volume (rectDomain Lx Ly) 2)⟫_ℝ := by
        simpa [w', add_sub_cancel] using hu' v
      have h1' := (energyFormH1_add_left_rect hcoeff g
        (w' : TauCeti.W1p volume (rectDomain Lx Ly) 2)
        (v : TauCeti.W1p volume (rectDomain Lx Ly) 2)).symm.trans h1
      have h2 : TauCeti.PDE.energyFormH1 a 0 0
          (w' : TauCeti.W1p volume (rectDomain Lx Ly) 2)
          (v : TauCeti.W1p volume (rectDomain Lx Ly) 2) = ℓ v := by
        rw [hleq v, eq_sub_iff_add_eq']
        exact h1'
      exact (rectMixedEnergyFormL_apply hcoeff w' v).trans h2
    have hcoe : (w' : TauCeti.W1p volume (rectDomain Lx Ly) 2) =
        (w : TauCeti.W1p volume (rectDomain Lx Ly) 2) := congrArg Subtype.val hw'_eq
    simpa [w', add_sub_cancel] using congrArg (g + ·) hcoe

/-- Well-posedness of the benchmark two-dimensional steady-state diffusion problem on
`D = (0, 240) × (0, 60)` with inhomogeneous Dirichlet boundary conditions `u = 50` on `x₀ = 0` and
`u = 25` on `x₀ = 240` (lifted via `rectMixedBoundaryLift 60 50 25 (by norm_num)`) and homogeneous
Neumann boundary conditions on `x₁ = 0, 60`. -/
theorem existsUnique_benchmark2DDiffusionSol {a_l a_u : ℝ}
    {a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (h_ell : TauCeti.PDE.UniformlyEllipticOn
      (rectDomain 240 60 : Set (EuclideanSpace ℝ (Fin 2))) a a_l a_u)
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (rectDomain 240 60 : Set (EuclideanSpace ℝ (Fin 2)))))
    (f : Lp ℝ 2 (volume.restrict (rectDomain 240 60 : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃! u : TauCeti.W1p volume (rectDomain 240 60) 2,
      u - rectMixedBoundaryLift 60 50 25 (by norm_num : (0 : ℝ) < 240) ∈
        rectMixedDirichletSubmodule 240 60 ∧
      ∀ v : rectMixedDirichletSubmodule 240 60,
        TauCeti.PDE.energyFormH1 a 0 0 u (v : TauCeti.W1p volume (rectDomain 240 60) 2) =
          ⟪f, TauCeti.W1p.value (v : TauCeti.W1p volume (rectDomain 240 60) 2)⟫_ℝ :=
  existsUnique_rectMixedSol_lifted (by norm_num) h_ell ha_meas
    (rectMixedBoundaryLift 60 50 25 (by norm_num)) f

/-- Specialization of `existsUnique_benchmark2DDiffusionSol` to the `L²` equivalence class of the
point-sink function `centerSinkFn 240 60` (Eq. (54); note that in Lebesgue `L²` a
singleton-supported function represents the zero class, whereas nodal collocation/mesh evaluation
below preserves the `-1` sink load at `(Lx / 2, Ly / 2)`). -/
theorem existsUnique_benchmark2DDiffusionSol_centerSink {a_l a_u : ℝ}
    {a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (h_ell : TauCeti.PDE.UniformlyEllipticOn
      (rectDomain 240 60 : Set (EuclideanSpace ℝ (Fin 2))) a a_l a_u)
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (rectDomain 240 60 : Set (EuclideanSpace ℝ (Fin 2))))) :
    let f := (memLp_centerSinkFn 240 60).toLp (centerSinkFn 240 60)
    ∃! u : TauCeti.W1p volume (rectDomain 240 60) 2,
      u - rectMixedBoundaryLift 60 50 25 (by norm_num : (0 : ℝ) < 240) ∈
        rectMixedDirichletSubmodule 240 60 ∧
      ∀ v : rectMixedDirichletSubmodule 240 60,
        TauCeti.PDE.energyFormH1 a 0 0 u (v : TauCeti.W1p volume (rectDomain 240 60) 2) =
          ⟪f, TauCeti.W1p.value (v : TauCeti.W1p volume (rectDomain 240 60) 2)⟫_ℝ :=
  existsUnique_benchmark2DDiffusionSol h_ell ha_meas _

/-! ### 4. Subdomain `Q₁` Finite-Element Stiffness SPD and Relative Error Norms -/

/-- Strict positive definiteness of the assembled variable-coefficient `Q₁` bilinear finite-element
stiffness matrix on `[x₀, x₀ + (m + 1) h]²` (`h > 0`) for any continuous log-normal permeability
`a(x) = exp(g(x))`. -/
theorem posDef_q1VarStiffness2D_exp (m : ℕ) (x₀ h : ℝ) (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContinuousOn g (Matrix.q1ClosedSquare m x₀ h)) :
    (Matrix.q1VarStiffness2D m x₀ h (fun x ↦ Real.exp (g x))).PosDef :=
  Matrix.posDef_q1VarStiffness2D hh (Real.continuous_exp.comp_continuousOn hg)
    fun _ _ ↦ Real.exp_pos _

section Q1Coupling

open Matrix

/-- End-to-end `Q₁` log-normal Neumann–Neumann subdomain coupling at lifted adapted collocation
nodes: for `N_D` square `Q₁` meshes with continuous Karhunen–Loève spatial modes, interior/interface
DOF bijections `e s : ιI_s s ⊕ ιΓ_s s ≃ Fin (m s) × Fin (m s)`, and covering interface restriction
matrices `R`, the assembled global Schur complement is symmetric positive definite and the
non-iterative Neumann–Neumann interface and interior formulas solve every subdomain interior
equation and global interface flux-balance system. -/
theorem q1LogNormal_nnNonIterative_solves_all_subdomains {N_D d r : ℕ} (hr : r ≤ d)
    {ιΓ : Type*} [Fintype ιΓ] [DecidableEq ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] {m : Fin N_D → ℕ} {x₀ h : Fin N_D → ℝ} (hh : ∀ s, 0 < h s)
    {g0 : EuclideanSpace ℝ (Fin 2) → ℝ} {lam : Fin d → ℝ}
    {g : Fin d → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg0 : ∀ s, ContinuousOn g0 (Matrix.q1ClosedSquare (m s) (x₀ s) (h s)))
    (hg : ∀ s i, ContinuousOn (g i) (Matrix.q1ClosedSquare (m s) (x₀ s) (h s)))
    (A : Fin N_D → Matrix (Fin d) (Fin d) ℝ) (η_tilde : Fin N_D → Fin r → ℝ)
    (e : ∀ s, (ιI_s s ⊕ ιΓ_s s) ≃ Fin (m s) × Fin (m s))
    (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (hcov : ∀ v : ιΓ → ℝ, (∀ s, R s *ᵥ v = 0) → v = 0) :
    let K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ := fun s ↦
      (Matrix.q1VarStiffness2D (m s) (x₀ s) (h s)
        (fun x ↦ logNormalKLField g0 lam g x (liftedCollocNode (A s) hr (η_tilde s)))).submatrix
        (e s) (e s)
    let u_Γ := nnGlobalInterfaceSol K f_I f_Γ R
    let u_I := fun s ↦ nnSubdomainInteriorSol (K s) (f_I s) (R s) u_Γ
    (globalSchurMatrix K R).PosDef ∧
      globalSchurMatrix K R *ᵥ u_Γ = globalSchurRhs K f_I f_Γ R ∧
      (∀ s, (K s).toBlocks₁₁ *ᵥ u_I s + (K s).toBlocks₁₂ *ᵥ (R s *ᵥ u_Γ) = f_I s) ∧
      (∑ s : Fin N_D, (R s)ᵀ *ᵥ
          ((K s).toBlocks₂₁ *ᵥ u_I s + (K s).toBlocks₂₂ *ᵥ (R s *ᵥ u_Γ)) =
        ∑ s : Fin N_D, (R s)ᵀ *ᵥ f_Γ s) := by
  intro K u_Γ u_I
  have hK_pos : ∀ s, (K s).PosDef := fun s ↦ by
    let ξ_s := liftedCollocNode (A s) hr (η_tilde s)
    let S := Matrix.q1ClosedSquare (m s) (x₀ s) (h s)
    have hsum_cont : ∀ (t : Finset (Fin d)),
        ContinuousOn (fun x ↦ ∑ i ∈ t, Real.sqrt (lam i) * g i x * ξ_s i) S := fun t ↦ by
      refine Finset.induction_on t continuousOn_const fun i u hi ih ↦ ?_
      simp_rw [Finset.sum_insert hi]
      exact ((continuousOn_const.mul (hg s i)).mul continuousOn_const).add ih
    have hkl_cont : ContinuousOn (fun x ↦ truncatedKLField g0 lam g x ξ_s) S := by
      simp_rw [truncatedKLField_def]
      exact (hg0 s).add (hsum_cont Finset.univ)
    change ((Matrix.q1VarStiffness2D (m s) (x₀ s) (h s)
      (fun x ↦ logNormalKLField g0 lam g x ξ_s)).submatrix (e s) (e s)).PosDef
    simp_rw [logNormalKLField_def]
    exact (posDef_q1VarStiffness2D_exp (m s) (x₀ s) (h s) (hh s) hkl_cont).submatrix (e s).injective
  exact ⟨posDef_globalSchurMatrix hK_pos R hcov,
    nnNonIterative_solves_all_subdomains hK_pos f_I f_Γ R hcov⟩

/-- Nodal point-sink instantiation of `q1LogNormal_nnNonIterative_solves_all_subdomains` with
right-hand side sampled from `centerSinkFn Lx Ly`: when mesh node `(s₀, Sum.inl i₀)` lies at the
domain center `(Lx / 2, Ly / 2)`, the nodal load attains `-1` at `(s₀, i₀)` and the coupled
`Q₁` Neumann–Neumann system is uniquely solved across all subdomains. -/
theorem q1LogNormal_centerSink_nnNonIterative_solves {N_D d r : ℕ} (hr : r ≤ d)
    (Lx Ly : ℝ) {ιΓ : Type*} [Fintype ιΓ] [DecidableEq ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] {m : Fin N_D → ℕ} {x₀ h : Fin N_D → ℝ} (hh : ∀ s, 0 < h s)
    {g0 : EuclideanSpace ℝ (Fin 2) → ℝ} {lam : Fin d → ℝ}
    {g : Fin d → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg0 : ∀ s, ContinuousOn g0 (Matrix.q1ClosedSquare (m s) (x₀ s) (h s)))
    (hg : ∀ s i, ContinuousOn (g i) (Matrix.q1ClosedSquare (m s) (x₀ s) (h s)))
    (A : Fin N_D → Matrix (Fin d) (Fin d) ℝ) (η_tilde : Fin N_D → Fin r → ℝ)
    (e : ∀ s, (ιI_s s ⊕ ιΓ_s s) ≃ Fin (m s) × Fin (m s))
    (nodePos : ∀ s, (ιI_s s ⊕ ιΓ_s s) → EuclideanSpace ℝ (Fin 2))
    {s₀ : Fin N_D} {i₀ : ιI_s s₀}
    (hc0 : (nodePos s₀ (Sum.inl i₀)) 0 = Lx / 2)
    (hc1 : (nodePos s₀ (Sum.inl i₀)) 1 = Ly / 2)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (hcov : ∀ v : ιΓ → ℝ, (∀ s, R s *ᵥ v = 0) → v = 0) :
    let f_I : ∀ s, ιI_s s → ℝ := fun s i ↦ centerSinkFn Lx Ly (nodePos s (Sum.inl i))
    let f_Γ : ∀ s, ιΓ_s s → ℝ := fun s j ↦ centerSinkFn Lx Ly (nodePos s (Sum.inr j))
    let K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ := fun s ↦
      (Matrix.q1VarStiffness2D (m s) (x₀ s) (h s)
        (fun x ↦ logNormalKLField g0 lam g x (liftedCollocNode (A s) hr (η_tilde s)))).submatrix
        (e s) (e s)
    let u_Γ := nnGlobalInterfaceSol K f_I f_Γ R
    let u_I := fun s ↦ nnSubdomainInteriorSol (K s) (f_I s) (R s) u_Γ
    f_I s₀ i₀ = -1 ∧ (globalSchurMatrix K R).PosDef ∧
      globalSchurMatrix K R *ᵥ u_Γ = globalSchurRhs K f_I f_Γ R ∧
      (∀ s, (K s).toBlocks₁₁ *ᵥ u_I s + (K s).toBlocks₁₂ *ᵥ (R s *ᵥ u_Γ) = f_I s) ∧
      (∑ s : Fin N_D, (R s)ᵀ *ᵥ
          ((K s).toBlocks₂₁ *ᵥ u_I s + (K s).toBlocks₂₂ *ᵥ (R s *ᵥ u_Γ)) =
        ∑ s : Fin N_D, (R s)ᵀ *ᵥ f_Γ s) :=
  ⟨centerSinkFn_apply_center Lx Ly _ hc0 hc1,
    q1LogNormal_nnNonIterative_solves_all_subdomains hr hh hg0 hg A η_tilde e _ _ R hcov⟩

end Q1Coupling

/-- Supremum-normalized relative `L²(D)` error norm
`√(∫_{x ∈ D} ((f x - f_approx x) / sSup (f '' D))² dμ)` measuring the relative discrepancy in mean
(`μ_e`) or standard deviation (`σ_e`) normalized by `sup_{x ∈ D} f(x)` (Eqs. (56)–(57)). -/
def relL2MaxError {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : Set X)
    (f f_approx : X → ℝ) : ℝ :=
  Real.sqrt (∫ x in D, ((f x - f_approx x) / sSup (f '' D)) ^ 2 ∂μ)

/-- Definitional expansion of `relL2MaxError`. -/
theorem relL2MaxError_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : Set X)
    (f f_approx : X → ℝ) :
    relL2MaxError μ D f f_approx =
      Real.sqrt (∫ x in D, ((f x - f_approx x) / sSup (f '' D)) ^ 2 ∂μ) := by rfl

/-- Nonnegativity of `relL2MaxError`. -/
theorem relL2MaxError_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : Set X)
    (f f_approx : X → ℝ) :
    0 ≤ relL2MaxError μ D f f_approx :=
  Real.sqrt_nonneg _

/-- Zero relative `L²` error when the approximation matches the reference function everywhere. -/
@[simp]
theorem relL2MaxError_self {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : Set X)
    (f : X → ℝ) :
    relL2MaxError μ D f f = 0 := by
  simp [relL2MaxError_def]

/-- Strict positivity `0 < sSup (f '' D)` whenever `f '' D` is bounded above and `f` takes a
strictly positive value on `D`. -/
theorem sSup_image_pos_of_exists_pos {X : Type*} {D : Set X} {f : X → ℝ}
    (hbdd : BddAbove (f '' D)) (hex : ∃ x ∈ D, 0 < f x) :
    0 < sSup (f '' D) := by
  rcases hex with ⟨x, hx, hfx⟩
  exact lt_csSup_of_lt hbdd ⟨x, hx, rfl⟩ hfx

/-- Guarded factorization
`relL2MaxError μ D f f_approx = √(∫_{x ∈ D} (f x - f_approx x)² dμ) / sSup (f '' D)` whenever
`f '' D` is bounded above and `∃ x ∈ D, 0 < f x`. -/
theorem relL2MaxError_eq_div_sqrt {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : Set X)
    (f f_approx : X → ℝ) (hbdd : BddAbove (f '' D)) (hex : ∃ x ∈ D, 0 < f x) :
    0 < sSup (f '' D) ∧
      relL2MaxError μ D f f_approx =
        Real.sqrt (∫ x in D, (f x - f_approx x) ^ 2 ∂μ) / sSup (f '' D) := by
  have hf_max : 0 < sSup (f '' D) := sSup_image_pos_of_exists_pos hbdd hex
  refine ⟨hf_max, ?_⟩
  rw [relL2MaxError_def]
  have hrew : (fun x ↦ ((f x - f_approx x) / sSup (f '' D)) ^ 2) =
      fun x ↦ ((sSup (f '' D)) ^ 2)⁻¹ * (f x - f_approx x) ^ 2 := by
    ext x; ring
  rw [hrew, MeasureTheory.integral_const_mul,
    Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)), Real.sqrt_inv,
    Real.sqrt_sq hf_max.le, inv_mul_eq_div]

/-- Integrated space-stochastic `L²(D × Ω)` Parseval truncation error identity for orthogonal
reduced polynomial chaos: integrating the pointwise `L²(stdGaussianPi d)` squared error over `D`
decomposes into the spatial `L²(D)` energy of the discarded `mixedIndices` and `pureTailIndices`
rotated chaos modes. -/
theorem spatialStochasticL2Error_orthReducedPC {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (D : Set X) (d p r : ℕ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * A.transpose = 1) (u0 : X → ℝ) (uCoeff : (Fin d → ℕ) → X → ℝ)
    (hint_mixed : ∀ α ∈ mixedIndices d p r,
      IntegrableOn (fun x ↦ (rotatedPCCoeff A (pcExpansion p u0 uCoeff) α x) ^ 2) D μ)
    (hint_tail : ∀ α ∈ pureTailIndices d p r,
      IntegrableOn (fun x ↦ (rotatedPCCoeff A (pcExpansion p u0 uCoeff) α x) ^ 2) D μ) :
    ∫ x in D,
        (∫ ξ, (pcExpansion p u0 uCoeff x ξ -
          orthReducedPC p r A (pcExpansion p u0 uCoeff) x (adaptedGaussianVec A ξ)) ^ 2
          ∂stdGaussianPi d) ∂μ =
      (∑ α ∈ mixedIndices d p r,
        ∫ x in D, (rotatedPCCoeff A (pcExpansion p u0 uCoeff) α x) ^ 2 ∂μ) +
      (∑ α ∈ pureTailIndices d p r,
        ∫ x in D, (rotatedPCCoeff A (pcExpansion p u0 uCoeff) α x) ^ 2 ∂μ) := by
  have hfin : ∀ (s : Finset (Fin d → ℕ)) (f : (Fin d → ℕ) → X → ℝ),
      (∀ α ∈ s, IntegrableOn (f α) D μ) →
      IntegrableOn (fun x ↦ ∑ α ∈ s, f α x) D μ ∧
        ∫ x in D, (∑ α ∈ s, f α x) ∂μ = ∑ α ∈ s, ∫ x in D, f α x ∂μ := by
    intro s f hf
    classical
    revert hf; refine Finset.induction_on s (fun _ ↦ by simp) fun α t hαt ih hf ↦ ?_
    obtain ⟨hi1, hi2⟩ := ih fun β hβ ↦ hf β (Finset.mem_insert_of_mem hβ)
    have hfα := hf α (Finset.mem_insert_self α t)
    simp_rw [Finset.sum_insert hαt]
    exact ⟨hfα.add hi1, by rw [integral_add hfα hi1, hi2]⟩
  simp_rw [l2Error_pcExpansion_sub_orthReducedPC p r hA u0 uCoeff]
  rw [integral_add (hfin _ _ hint_mixed).1 (hfin _ _ hint_tail).1,
    (hfin _ _ hint_mixed).2, (hfin _ _ hint_tail).2]

/-! ### 5. Log-Normal Parameter Formula Erratum and Corrected Moments -/

/-- Printed Gaussian standard deviation parameter `σ_g = √(ln(1 + σ_a / a₀²))` for a log-normal
random variable `a = exp g` of stated mean `a₀` and standard deviation `σ_a`. -/
def logNormalPrintedSigmaG (a0 sigma_a : ℝ) : ℝ :=
  Real.sqrt (Real.log (1 + sigma_a / a0 ^ 2))

/-- Printed Gaussian mean parameter `g₀ = ln(a₀ / √(1 + σ_a / a₀²))` for a log-normal random
variable `a = exp g` of stated mean `a₀` and standard deviation `σ_a`. -/
def logNormalPrintedMeanG (a0 sigma_a : ℝ) : ℝ :=
  Real.log (a0 / Real.sqrt (1 + sigma_a / a0 ^ 2))

/-- Corrected Gaussian standard deviation parameter `σ_g = √(ln(1 + σ_a² / a₀²))` for a
log-normal random variable `a = exp g` of mean `a₀` and standard deviation `σ_a`. -/
def logNormalCorrectedSigmaG (a0 sigma_a : ℝ) : ℝ :=
  Real.sqrt (Real.log (1 + sigma_a ^ 2 / a0 ^ 2))

/-- Corrected Gaussian mean parameter `g₀ = ln(a₀ / √(1 + σ_a² / a₀²))` for a log-normal random
variable `a = exp g` of mean `a₀` and standard deviation `σ_a`. -/
def logNormalCorrectedMeanG (a0 sigma_a : ℝ) : ℝ :=
  Real.log (a0 / Real.sqrt (1 + sigma_a ^ 2 / a0 ^ 2))

private lemma logNormal_moments_of_relVar {a0 delta : ℝ} (ha0 : 0 < a0) (hdelta : 0 ≤ delta) :
    let v : ℝ≥0 := ⟨Real.log (1 + delta), Real.log_nonneg (by linarith)⟩
    let g0 : ℝ := Real.log (a0 / Real.sqrt (1 + delta))
    (Real.sqrt (Real.log (1 + delta))) ^ 2 = (v : ℝ) ∧
    ∫ x : ℝ, Real.exp x ∂gaussianReal g0 v = a0 ∧
    Var[Real.exp; gaussianReal g0 v] = a0 ^ 2 * delta := by
  intro v g0
  have h1d : 0 < 1 + delta := by linarith
  have hv_nonneg : 0 ≤ Real.log (1 + delta) := Real.log_nonneg (by linarith)
  have hsq : (Real.sqrt (Real.log (1 + delta))) ^ 2 = (v : ℝ) := Real.sq_sqrt hv_nonneg
  have hg0 : g0 = Real.log a0 - Real.log (1 + delta) / 2 := by
    simp only [g0]
    rw [Real.log_div ha0.ne' (Real.sqrt_pos.mpr h1d).ne', Real.log_sqrt h1d.le]
  have h1 : ∫ x : ℝ, Real.exp x ∂gaussianReal g0 v = a0 := by
    have hmgf := congrFun (mgf_id_gaussianReal (μ := g0) (v := v)) 1
    simp only [mgf, id_eq, one_mul, one_pow, mul_one] at hmgf
    have harg : g0 + (v : ℝ) / 2 = Real.log a0 := by
      change g0 + Real.log (1 + delta) / 2 = Real.log a0
      linarith
    rw [hmgf, harg, Real.exp_log ha0]
  have h2 : ∫ x : ℝ, (Real.exp x) ^ 2 ∂gaussianReal g0 v = a0 ^ 2 * (1 + delta) := by
    have hmgf := congrFun (mgf_id_gaussianReal (μ := g0) (v := v)) 2
    change ∫ x : ℝ, Real.exp (2 * x) ∂gaussianReal g0 v =
      Real.exp (g0 * 2 + (v : ℝ) * 2 ^ 2 / 2) at hmgf
    have heq : (fun x : ℝ ↦ (Real.exp x) ^ 2) = fun x ↦ Real.exp (2 * x) := by
      ext x; rw [← Real.exp_nat_mul]; simp
    have harg : g0 * 2 + (v : ℝ) * 2 ^ 2 / 2 =
        Real.log a0 + Real.log a0 + Real.log (1 + delta) := by
      change g0 * 2 + Real.log (1 + delta) * 2 ^ 2 / 2 =
        Real.log a0 + Real.log a0 + Real.log (1 + delta)
      linarith
    rw [heq, hmgf, harg, Real.exp_add, Real.exp_add, Real.exp_log ha0, Real.exp_log h1d]
    ring
  have hmem : MemLp Real.exp 2 (gaussianReal g0 v) := by
    rw [memLp_two_iff_integrable_sq (Real.continuous_exp.aestronglyMeasurable)]
    have heq : (fun x : ℝ ↦ (Real.exp x) ^ 2) = fun x ↦ Real.exp (2 * x) := by
      ext x; rw [← Real.exp_nat_mul]; simp
    rw [heq]
    exact integrable_exp_mul_gaussianReal 2
  have hvar : Var[Real.exp; gaussianReal g0 v] = a0 ^ 2 * delta := by
    rw [variance_eq_sub hmem]
    change (∫ x : ℝ, (Real.exp x) ^ 2 ∂gaussianReal g0 v) -
      (∫ x : ℝ, Real.exp x ∂gaussianReal g0 v) ^ 2 = _
    rw [h2, h1]
    ring
  exact ⟨hsq, h1, hvar⟩

/-- Verification of the printed log-normal parameter formulas: for any `a₀ > 0` and `σ_a ≥ 0`,
under `g ~ N(logNormalPrintedMeanG a0 sigma_a, (logNormalPrintedSigmaG a0 sigma_a)²)`, the
exponential `exp g` has mean `a₀` but variance `σ_a` rather than `σ_a²`. In particular, for
`a₀ = 5` and `σ_a = 5 / 2`, the resulting variance is `5 / 2 ≠ (5 / 2)²`. -/
theorem logNormal_printed_formula_erratum {a0 sigma_a : ℝ} (ha0 : 0 < a0) (hsig : 0 ≤ sigma_a) :
    let v : ℝ≥0 := ⟨Real.log (1 + sigma_a / a0 ^ 2),
      Real.log_nonneg (by have : 0 ≤ sigma_a / a0 ^ 2 := div_nonneg hsig (sq_nonneg a0); linarith)⟩
    (logNormalPrintedSigmaG a0 sigma_a) ^ 2 = (v : ℝ) ∧
    ∫ x : ℝ, Real.exp x ∂gaussianReal (logNormalPrintedMeanG a0 sigma_a) v = a0 ∧
    Var[Real.exp; gaussianReal (logNormalPrintedMeanG a0 sigma_a) v] = sigma_a ∧
    (a0 = 5 → sigma_a = 5 / 2 →
      Var[Real.exp; gaussianReal (logNormalPrintedMeanG a0 sigma_a) v] = 5 / 2 ∧
      Var[Real.exp; gaussianReal (logNormalPrintedMeanG a0 sigma_a) v] ≠ (5 / 2) ^ 2) := by
  intro v
  obtain ⟨hsq, h1, hvar⟩ := logNormal_moments_of_relVar ha0 (div_nonneg hsig (sq_nonneg a0))
  have hvar' : Var[Real.exp; gaussianReal (logNormalPrintedMeanG a0 sigma_a) v] = sigma_a := by
    rw [logNormalPrintedMeanG, hvar]
    field_simp [ha0.ne']
  refine ⟨hsq, h1, hvar', fun _ hsig_val ↦ ?_⟩
  rw [hvar', hsig_val]
  exact ⟨rfl, by norm_num⟩

/-- Exact moments under the corrected log-normal parameter formulas: for any `a₀ > 0` and
`σ_a : ℝ`, under
`g ~ N(logNormalCorrectedMeanG a0 sigma_a, (logNormalCorrectedSigmaG a0 sigma_a)²)`, the
log-normal variable `exp g` attains both mean `a₀` and variance `σ_a²`. -/
theorem logNormal_corrected_moments {a0 sigma_a : ℝ} (ha0 : 0 < a0) :
    let v : ℝ≥0 := ⟨Real.log (1 + sigma_a ^ 2 / a0 ^ 2),
      Real.log_nonneg (by
        have : 0 ≤ sigma_a ^ 2 / a0 ^ 2 := div_nonneg (sq_nonneg sigma_a) (sq_nonneg a0)
        linarith)⟩
    (logNormalCorrectedSigmaG a0 sigma_a) ^ 2 = (v : ℝ) ∧
    ∫ x : ℝ, Real.exp x ∂gaussianReal (logNormalCorrectedMeanG a0 sigma_a) v = a0 ∧
    Var[Real.exp; gaussianReal (logNormalCorrectedMeanG a0 sigma_a) v] = sigma_a ^ 2 := by
  intro v
  obtain ⟨hsq, h1, hvar⟩ :=
    logNormal_moments_of_relVar ha0 (div_nonneg (sq_nonneg sigma_a) (sq_nonneg a0))
  refine ⟨hsq, h1, ?_⟩
  rw [logNormalCorrectedMeanG, hvar]
  field_simp [ha0.ne']

end TwoDimDiffusion

end Papers.arxiv_1709_02488
