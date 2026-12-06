module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Chen, Jie Shen, Li-Lian Wang,
   "Laguerre Functions and Their Applications to Tempered Fractional Differential Equations on
   Infinite Intervals", arXiv:1703.04942 (v1), https://arxiv.org/abs/1703.04942. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1703_04942.WholeLineTFDE.Operators
public import Papers.arxiv_1703_04942.WholeLineTFDE.TwoDomainBasis

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Two-Domain Laguerre Spectral-Galerkin System and Energy Dissipation

Formalizes the semi-discrete two-domain generalized Laguerre spectral-Galerkin scheme on
$\mathbb{R}$ from Section 5.2 (`L3570–L3575`, `L3726–L3789`) of Chen–Shen–Wang
(`arXiv:1703.04942v1`): mass matrix $\mathbf{M}$, stiffness matrix $\mathbf{A}$, load vector
$\overrightarrow{\mathbf{F}}(t)$, positive definiteness of $\mathbf{M}$ and
$\frac{1}{2}(\mathbf{A} + \mathbf{A}^\ast)$, strict accretivity of $\mathbf{A}$, equivalence
with the matrix ODE $\mathbf{M}\overrightarrow{\mathbf{C}}'(t) + \mathbf{A}\overrightarrow{
\mathbf{C}}(t) = \overrightarrow{\mathbf{F}}(t)$, unique global solvability, and $L^2$ energy
dissipation.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Section 5.2 (`L3570–L3575`, `L3726–L3789`, `\label{Galerkinscheme}`, `\label{MatrixSystem}`,
  `\label{Matrixsys}`): `twoDomainCombo`, `existsUnique_twoDomainCombo`, `twoDomainMassMatrix`,
  `twoDomainStiffMatrix`, `twoDomainLoadVec`, `twoDomainMassMatrix_isHermitian`,
  `twoDomainMassMatrix_posDef`, `twoDomainStiffMatrix_re_pos`,
  `twoDomainStiffMatrix_hermitianPart_posDef`, `TwoDomainGalerkinSol`,
  `twoDomainGalerkinSol_iff_matrixODE`, `existsUnique_twoDomainGalerkinSol`,
  `norm_twoDomainGalerkinSol_antitone`.
-/

public section

noncomputable section

open Complex Filter Finset Matrix MeasureTheory Set
open scoped ComplexOrder InnerProductSpace Real Topology

namespace Papers.arxiv_1703_04942

/-! ### 4. Semi-Discrete Galerkin System, Matrix Positivity, and Energy Dissipation -/

/-- Linear combination $\sum_i c_i \psi_i$ in $V_{\mathbf{N}}^\lambda(\mathbb{R}) \subset L^2$. -/
def twoDomainCombo {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) (c : Fin (1 + N₁ + N₂) → ℂ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  ∑ i : Fin (1 + N₁ + N₂), c i • twoDomainBasisLp hlam N₁ N₂ i

/-- Unapplied definitional expansion of `twoDomainCombo`. -/
theorem twoDomainCombo_def {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) :
    twoDomainCombo hlam N₁ N₂ =
      fun c ↦ ∑ i : Fin (1 + N₁ + N₂), c i • twoDomainBasisLp hlam N₁ N₂ i := by rfl

/-- Pointwise evaluation of `twoDomainCombo`. -/
@[simp, grind =]
theorem twoDomainCombo_apply {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ)
    (c : Fin (1 + N₁ + N₂) → ℂ) :
    twoDomainCombo hlam N₁ N₂ c = ∑ i : Fin (1 + N₁ + N₂), c i • twoDomainBasisLp hlam N₁ N₂ i := by
  rfl

/-- Membership of `twoDomainCombo` in `twoDomainSubspace`. -/
theorem twoDomainCombo_mem_subspace {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ)
    (c : Fin (1 + N₁ + N₂) → ℂ) :
    twoDomainCombo hlam N₁ N₂ c ∈ twoDomainSubspace hlam N₁ N₂ := by
  rw [twoDomainSubspace_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i)
    (Submodule.subset_span ⟨i, rfl⟩)

/-- Every element of `twoDomainSubspace` has a unique coordinate vector `c` in
`twoDomainCombo`. -/
theorem existsUnique_twoDomainCombo {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ)
    {v : Lp ℂ 2 (volume : Measure ℝ)} (hv : v ∈ twoDomainSubspace hlam N₁ N₂) :
    ∃! c : Fin (1 + N₁ + N₂) → ℂ, twoDomainCombo hlam N₁ N₂ c = v := by
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp ((mem_twoDomainSubspace_iff hlam N₁ N₂).mp hv)
  change twoDomainCombo hlam N₁ N₂ c = v at hc
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  have hsub : ∑ i : Fin (1 + N₁ + N₂), (c' i - c i) • twoDomainBasisLp hlam N₁ N₂ i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← twoDomainCombo_apply, ← twoDomainCombo_apply, hc', hc, sub_self]
  have h0 := (Fintype.linearIndependent_iff.mp (linearIndependent_twoDomainBasisLp hlam N₁ N₂))
    _ hsub
  ext i; exact sub_eq_zero.mp (h0 i)

/-- Mass matrix $\mathbf{M}_{i j} = \int_{\mathbb{R}} \psi_j(x)\,\overline{\psi_i(x)}\,\mathrm{d}x$
of the two-domain basis. -/
def twoDomainMassMatrix {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) :
    Matrix (Fin (1 + N₁ + N₂)) (Fin (1 + N₁ + N₂)) ℂ :=
  Matrix.of fun i j ↦ ∫ x : ℝ, twoDomainBasisLp hlam N₁ N₂ j x *
    star (twoDomainBasisLp hlam N₁ N₂ i x)

/-- Definitional evaluation of `twoDomainMassMatrix` entries. -/
@[simp, grind =]
theorem twoDomainMassMatrix_apply {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ)
    (i j : Fin (1 + N₁ + N₂)) :
    twoDomainMassMatrix hlam N₁ N₂ i j =
      ∫ x : ℝ, twoDomainBasisLp hlam N₁ N₂ j x * star (twoDomainBasisLp hlam N₁ N₂ i x) := by
  rfl

/-- Unapplied definitional expansion of `twoDomainMassMatrix`. -/
theorem twoDomainMassMatrix_def {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) :
    twoDomainMassMatrix hlam N₁ N₂ = Matrix.of fun i j ↦
      ∫ x : ℝ, twoDomainBasisLp hlam N₁ N₂ j x * star (twoDomainBasisLp hlam N₁ N₂ i x) := by rfl

/-- Stiffness matrix $\mathbf{A}_{i j} = a_{pq}^\mu(\psi_j, \psi_i)$ of the two-domain
spectral-Galerkin scheme. -/
def twoDomainStiffMatrix (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) (p q : ℝ) (N₁ N₂ : ℕ) :
    Matrix (Fin (1 + N₁ + N₂)) (Fin (1 + N₁ + N₂)) ℂ :=
  Matrix.of fun i j ↦
    wholeLineBilinearForm μ lam p q (twoDomainBasisLp hlam N₁ N₂ j) (twoDomainBasisLp hlam N₁ N₂ i)

/-- Definitional evaluation of `twoDomainStiffMatrix` entries. -/
@[simp, grind =]
theorem twoDomainStiffMatrix_apply (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) (p q : ℝ) (N₁ N₂ : ℕ)
    (i j : Fin (1 + N₁ + N₂)) :
    twoDomainStiffMatrix μ hlam p q N₁ N₂ i j =
      wholeLineBilinearForm μ lam p q (twoDomainBasisLp hlam N₁ N₂ j)
        (twoDomainBasisLp hlam N₁ N₂ i) := by rfl

/-- Unapplied definitional expansion of `twoDomainStiffMatrix`. -/
theorem twoDomainStiffMatrix_def (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) (p q : ℝ) (N₁ N₂ : ℕ) :
    twoDomainStiffMatrix μ hlam p q N₁ N₂ = Matrix.of fun i j ↦
      wholeLineBilinearForm μ lam p q (twoDomainBasisLp hlam N₁ N₂ j)
        (twoDomainBasisLp hlam N₁ N₂ i) := by rfl

/-- Load vector $\overrightarrow{\mathbf{F}}_i(t) = (f(t), \psi_i)_{L^2(\mathbb{R})}$. -/
def twoDomainLoadVec {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ)
    (f : ℝ → Lp ℂ 2 (volume : Measure ℝ)) (t : ℝ) (i : Fin (1 + N₁ + N₂)) : ℂ :=
  ∫ x : ℝ, f t x * star (twoDomainBasisLp hlam N₁ N₂ i x)

/-- Definitional evaluation of `twoDomainLoadVec`. -/
@[simp, grind =]
theorem twoDomainLoadVec_apply {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ)
    (f : ℝ → Lp ℂ 2 (volume : Measure ℝ)) (t : ℝ) (i : Fin (1 + N₁ + N₂)) :
    twoDomainLoadVec hlam N₁ N₂ f t i =
      ∫ x : ℝ, f t x * star (twoDomainBasisLp hlam N₁ N₂ i x) := by rfl

/-- Unapplied definitional expansion of `twoDomainLoadVec`. -/
theorem twoDomainLoadVec_def {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) :
    twoDomainLoadVec hlam N₁ N₂ = fun f t i ↦
      ∫ x : ℝ, f t x * star (twoDomainBasisLp hlam N₁ N₂ i x) := by rfl

private lemma lp_inner_eq_integral (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪v, u⟫_ℂ = ∫ x : ℝ, u x * star (v x) := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, RCLike.star_def, mul_comm])

private lemma dotProduct_massMatrix_eq_inner {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ)
    (x y : Fin (1 + N₁ + N₂) → ℂ) :
    star x ⬝ᵥ (twoDomainMassMatrix hlam N₁ N₂ *ᵥ y) =
      ⟪twoDomainCombo hlam N₁ N₂ x, twoDomainCombo hlam N₁ N₂ y⟫_ℂ := by
  simp only [dotProduct, Matrix.mulVec, twoDomainMassMatrix_apply, twoDomainCombo_apply,
    inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.star_def, Pi.star_apply,
    lp_inner_eq_integral, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The two-domain mass matrix $\mathbf{M}$ is Hermitian. -/
theorem twoDomainMassMatrix_isHermitian {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) :
    (twoDomainMassMatrix hlam N₁ N₂).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, twoDomainMassMatrix_apply,
    RCLike.star_def, ← integral_conj]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm])

/-- The two-domain mass matrix $\mathbf{M}$ is strictly positive definite for $\lambda > 0$. -/
theorem twoDomainMassMatrix_posDef {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) :
    (twoDomainMassMatrix hlam N₁ N₂).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (twoDomainMassMatrix_isHermitian hlam N₁ N₂)
    fun x hx ↦ ?_
  rw [dotProduct_massMatrix_eq_inner hlam N₁ N₂ x x, inner_self_eq_norm_sq_to_K]
  have hne : twoDomainCombo hlam N₁ N₂ x ≠ 0 := fun h0 ↦ hx <| by
    ext i
    exact (Fintype.linearIndependent_iff.mp (linearIndependent_twoDomainBasisLp hlam N₁ N₂)) x h0 i
  have hnorm_pos : 0 < ‖twoDomainCombo hlam N₁ N₂ x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  norm_cast

private lemma temperedDerivLeftInfLp_zero_fun (r lam : ℝ) :
    temperedDerivLeftInfLp r lam 0 = 0 := by
  have h0 : MemTemperedSobolev r lam (0 : Lp ℂ 2 (volume : Measure ℝ)) :=
    (temperedSobolevSubmodule r lam).zero_mem
  apply angularFourierLp.injective; apply Lp.ext; rw [map_zero]
  filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp h0,
    Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with ω h1 h2
  rw [h1, map_zero, h2, Pi.zero_apply, mul_zero]

private lemma temperedDerivLeftInfLp_add {r lam : ℝ} {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev r lam u) (hv : MemTemperedSobolev r lam v) :
    temperedDerivLeftInfLp r lam (u + v) =
      temperedDerivLeftInfLp r lam u + temperedDerivLeftInfLp r lam v := by
  have huv : MemTemperedSobolev r lam (u + v) := (temperedSobolevSubmodule r lam).add_mem hu hv
  apply angularFourierLp.injective; apply Lp.ext; rw [map_add]
  filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp huv,
    Lp.coeFn_add (angularFourierLp (temperedDerivLeftInfLp r lam u))
      (angularFourierLp (temperedDerivLeftInfLp r lam v)),
    coeFn_angularFourierLp_temperedDerivLeftInfLp hu,
    coeFn_angularFourierLp_temperedDerivLeftInfLp hv,
    Lp.coeFn_add (angularFourierLp u) (angularFourierLp v)] with ω h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, map_add, h5, Pi.add_apply, mul_add]

private lemma temperedDerivLeftInfLp_smul {r lam : ℝ} (c : ℂ)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev r lam u) :
    temperedDerivLeftInfLp r lam (c • u) = c • temperedDerivLeftInfLp r lam u := by
  have hcu : MemTemperedSobolev r lam (c • u) := (temperedSobolevSubmodule r lam).smul_mem c hu
  apply angularFourierLp.injective; apply Lp.ext; rw [map_smul]
  filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp hcu,
    Lp.coeFn_smul c (angularFourierLp (temperedDerivLeftInfLp r lam u)),
    coeFn_angularFourierLp_temperedDerivLeftInfLp hu,
    Lp.coeFn_smul c (angularFourierLp u)] with ω h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, map_smul, h4, Pi.smul_apply, smul_eq_mul]
  ring

private lemma temperedDerivRightInfLp_zero_fun {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    temperedDerivRightInfLp r lam 0 = 0 := by
  have h0 : MemTemperedSobolev r lam (0 : Lp ℂ 2 (volume : Measure ℝ)) :=
    (temperedSobolevSubmodule r lam).zero_mem
  apply angularFourierLp.injective; apply Lp.ext; rw [map_zero]
  filter_upwards [coeFn_angularFourierLp_temperedDerivRightInfLp hlam h0,
    Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with ω h1 h2
  rw [h1, map_zero, h2, Pi.zero_apply, mul_zero]

private lemma temperedDerivRightInfLp_add {r lam : ℝ} (hlam : 0 < lam)
    {u v : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev r lam u)
    (hv : MemTemperedSobolev r lam v) :
    temperedDerivRightInfLp r lam (u + v) =
      temperedDerivRightInfLp r lam u + temperedDerivRightInfLp r lam v := by
  have huv : MemTemperedSobolev r lam (u + v) := (temperedSobolevSubmodule r lam).add_mem hu hv
  apply angularFourierLp.injective; apply Lp.ext; rw [map_add]
  filter_upwards [coeFn_angularFourierLp_temperedDerivRightInfLp hlam huv,
    Lp.coeFn_add (angularFourierLp (temperedDerivRightInfLp r lam u))
      (angularFourierLp (temperedDerivRightInfLp r lam v)),
    coeFn_angularFourierLp_temperedDerivRightInfLp hlam hu,
    coeFn_angularFourierLp_temperedDerivRightInfLp hlam hv,
    Lp.coeFn_add (angularFourierLp u) (angularFourierLp v)] with ω h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, map_add, h5, Pi.add_apply, mul_add]

private lemma temperedDerivRightInfLp_smul {r lam : ℝ} (hlam : 0 < lam) (c : ℂ)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev r lam u) :
    temperedDerivRightInfLp r lam (c • u) = c • temperedDerivRightInfLp r lam u := by
  have hcu : MemTemperedSobolev r lam (c • u) := (temperedSobolevSubmodule r lam).smul_mem c hu
  apply angularFourierLp.injective; apply Lp.ext; rw [map_smul]
  filter_upwards [coeFn_angularFourierLp_temperedDerivRightInfLp hlam hcu,
    Lp.coeFn_smul c (angularFourierLp (temperedDerivRightInfLp r lam u)),
    coeFn_angularFourierLp_temperedDerivRightInfLp hlam hu,
    Lp.coeFn_smul c (angularFourierLp u)] with ω h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, map_smul, h4, Pi.smul_apply, smul_eq_mul]
  ring

private lemma derivLp_zero_fun (lam : ℝ) : derivLp lam 0 = 0 := by
  simp [derivLp_apply, temperedDerivLeftInfLp_zero_fun]

private lemma derivLp_add {lam : ℝ} {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev 1 lam u) (hv : MemTemperedSobolev 1 lam v) :
    derivLp lam (u + v) = derivLp lam u + derivLp lam v := by
  simp only [derivLp_apply, temperedDerivLeftInfLp_add hu hv, smul_add]
  abel

private lemma derivLp_smul {lam : ℝ} (c : ℂ) {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev 1 lam u) :
    derivLp lam (c • u) = c • derivLp lam u := by
  simp only [derivLp_apply, temperedDerivLeftInfLp_smul c hu, smul_sub, smul_comm c (lam : ℂ)]

private lemma integrable_lp_mul_star (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ f x * star (g x)) volume :=
  (Lp.memLp f).integrable_mul <| (Lp.memLp g).congr_norm
    (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
    (.of_forall fun x ↦ by simp [RCLike.star_def])

private lemma integral_add_lp_mul_star_left (u₁ u₂ v : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, (u₁ + u₂) x * star (v x) =
      (∫ x : ℝ, u₁ x * star (v x)) + ∫ x : ℝ, u₂ x * star (v x) := by
  have hcongr : (fun x : ℝ ↦ (u₁ + u₂) x * star (v x)) =ᵐ[volume]
      fun x : ℝ ↦ u₁ x * star (v x) + u₂ x * star (v x) := by
    filter_upwards [Lp.coeFn_add u₁ u₂] with x hx; rw [hx, Pi.add_apply, add_mul]
  rw [integral_congr_ae hcongr,
    integral_add (integrable_lp_mul_star u₁ v) (integrable_lp_mul_star u₂ v)]

private lemma integral_smul_lp_mul_star_left (c : ℂ) (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, (c • u) x * star (v x) = c * ∫ x : ℝ, u x * star (v x) := by
  have hcongr : (fun x : ℝ ↦ (c • u) x * star (v x)) =ᵐ[volume]
      fun x : ℝ ↦ c * (u x * star (v x)) := by
    filter_upwards [Lp.coeFn_smul c u] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_congr_ae hcongr, integral_const_mul]

private lemma integral_add_lp_mul_star_right (u v₁ v₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, u x * star ((v₁ + v₂) x) =
      (∫ x : ℝ, u x * star (v₁ x)) + ∫ x : ℝ, u x * star (v₂ x) := by
  have hcongr : (fun x : ℝ ↦ u x * star ((v₁ + v₂) x)) =ᵐ[volume]
      fun x : ℝ ↦ u x * star (v₁ x) + u x * star (v₂ x) := by
    filter_upwards [Lp.coeFn_add v₁ v₂] with x hx
    rw [hx, Pi.add_apply, star_add, mul_add]
  rw [integral_congr_ae hcongr,
    integral_add (integrable_lp_mul_star u v₁) (integrable_lp_mul_star u v₂)]

private lemma integral_smul_lp_mul_star_right (c : ℂ) (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, u x * star ((c • v) x) = star c * ∫ x : ℝ, u x * star (v x) := by
  have hcongr : (fun x : ℝ ↦ u x * star ((c • v) x)) =ᵐ[volume]
      fun x : ℝ ↦ star c * (u x * star (v x)) := by
    filter_upwards [Lp.coeFn_smul c v] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, star_mul']; ring
  rw [integral_congr_ae hcongr, integral_const_mul]

private lemma integral_zero_lp_mul_star_left (v : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, (0 : Lp ℂ 2 (volume : Measure ℝ)) x * star (v x) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with x hx
  rw [hx, Pi.zero_apply, zero_mul]

private lemma integral_zero_lp_mul_star_right (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, u x * star ((0 : Lp ℂ 2 (volume : Measure ℝ)) x) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with x hx
  rw [hx, Pi.zero_apply, star_zero, mul_zero]

private lemma wholeLineBilinearForm_zero_left (μ lam p q : ℝ) (hlam : 0 < lam)
    (v : Lp ℂ 2 (volume : Measure ℝ)) :
    wholeLineBilinearForm μ lam p q 0 v = 0 := by
  by_cases hμ : μ ≤ 1
  · simp [wholeLineBilinearForm_of_le_one hμ, temperedDerivLeftInfLp_zero_fun]
  · simp [wholeLineBilinearForm_eq_of_one_lt (not_le.mp hμ), temperedDerivLeftInfLp_zero_fun,
      temperedDerivRightInfLp_zero_fun hlam]

private lemma wholeLineBilinearForm_zero_right (μ lam p q : ℝ) (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    wholeLineBilinearForm μ lam p q u 0 = 0 := by
  by_cases hμ : μ ≤ 1
  · simp [wholeLineBilinearForm_of_le_one hμ, temperedDerivLeftInfLp_zero_fun]
  · simp [wholeLineBilinearForm_eq_of_one_lt (not_le.mp hμ), temperedDerivLeftInfLp_zero_fun,
      temperedDerivRightInfLp_zero_fun hlam]

private lemma wholeLineBilinearForm_add_left {μ lam p q : ℝ} (hμ : μ < 2) (hlam : 0 < lam)
    {u₁ u₂ v : Lp ℂ 2 (volume : Measure ℝ)}
    (hu₁ : MemTemperedSobolev 1 lam u₁) (hu₂ : MemTemperedSobolev 1 lam u₂) :
    wholeLineBilinearForm μ lam p q (u₁ + u₂) v =
      wholeLineBilinearForm μ lam p q u₁ v + wholeLineBilinearForm μ lam p q u₂ v := by
  by_cases hle : μ ≤ 1
  · have hm1 := hu₁.mono hle hlam
    have hm2 := hu₂.mono hle hlam
    simp only [wholeLineBilinearForm_of_le_one hle, temperedDerivLeftInfLp_add hm1 hm2,
      integral_add_lp_mul_star_left]
    ring
  · have hgt : 1 < μ := not_le.mp hle
    have hm1 := hu₁.mono (by linarith : μ - 1 ≤ 1) hlam
    have hm2 := hu₂.mono (by linarith : μ - 1 ≤ 1) hlam
    simp only [wholeLineBilinearForm_eq_of_one_lt hgt, temperedDerivLeftInfLp_add hm1 hm2,
      temperedDerivRightInfLp_add hlam hu₁ hu₂, derivLp_add hu₁ hu₂,
      integral_add_lp_mul_star_left]
    ring

private lemma wholeLineBilinearForm_smul_left {μ lam p q : ℝ} (hμ : μ < 2) (hlam : 0 < lam)
    (c : ℂ) {u v : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev 1 lam u) :
    wholeLineBilinearForm μ lam p q (c • u) v = c * wholeLineBilinearForm μ lam p q u v := by
  by_cases hle : μ ≤ 1
  · have hm := hu.mono hle hlam
    simp only [wholeLineBilinearForm_of_le_one hle, temperedDerivLeftInfLp_smul c hm,
      integral_smul_lp_mul_star_left]
    ring
  · have hgt : 1 < μ := not_le.mp hle
    have hm := hu.mono (by linarith : μ - 1 ≤ 1) hlam
    simp only [wholeLineBilinearForm_eq_of_one_lt hgt, temperedDerivLeftInfLp_smul c hm,
      temperedDerivRightInfLp_smul hlam c hu, derivLp_smul c hu,
      integral_smul_lp_mul_star_left]
    ring

private lemma wholeLineBilinearForm_add_right {μ lam p q : ℝ} (hμ : μ < 2) (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) {v₁ v₂ : Lp ℂ 2 (volume : Measure ℝ)}
    (hv₁ : MemTemperedSobolev 1 lam v₁) (hv₂ : MemTemperedSobolev 1 lam v₂) :
    wholeLineBilinearForm μ lam p q u (v₁ + v₂) =
      wholeLineBilinearForm μ lam p q u v₁ + wholeLineBilinearForm μ lam p q u v₂ := by
  by_cases hle : μ ≤ 1
  · have hm1 := hv₁.mono hle hlam
    have hm2 := hv₂.mono hle hlam
    simp only [wholeLineBilinearForm_of_le_one hle, temperedDerivLeftInfLp_add hm1 hm2,
      integral_add_lp_mul_star_right]
    ring
  · have hgt : 1 < μ := not_le.mp hle
    have hm1 := hv₁.mono (by linarith : μ - 1 ≤ 1) hlam
    have hm2 := hv₂.mono (by linarith : μ - 1 ≤ 1) hlam
    simp only [wholeLineBilinearForm_eq_of_one_lt hgt, temperedDerivLeftInfLp_add hm1 hm2,
      temperedDerivRightInfLp_add hlam hv₁ hv₂, integral_add_lp_mul_star_right]
    ring

private lemma wholeLineBilinearForm_smul_right {μ lam p q : ℝ} (hμ : μ < 2) (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) (c : ℂ) {v : Lp ℂ 2 (volume : Measure ℝ)}
    (hv : MemTemperedSobolev 1 lam v) :
    wholeLineBilinearForm μ lam p q u (c • v) =
      star c * wholeLineBilinearForm μ lam p q u v := by
  by_cases hle : μ ≤ 1
  · have hm := hv.mono hle hlam
    simp only [wholeLineBilinearForm_of_le_one hle, temperedDerivLeftInfLp_smul c hm,
      integral_smul_lp_mul_star_right]
    ring
  · have hgt : 1 < μ := not_le.mp hle
    have hm := hv.mono (by linarith : μ - 1 ≤ 1) hlam
    simp only [wholeLineBilinearForm_eq_of_one_lt hgt, temperedDerivLeftInfLp_smul c hm,
      temperedDerivRightInfLp_smul hlam c hv, integral_smul_lp_mul_star_right]
    ring

private lemma wholeLineBilinearForm_sum_left {ι : Type*} {μ lam p q : ℝ} (hμ : μ < 2)
    (hlam : 0 < lam) (s : Finset ι) (f : ι → Lp ℂ 2 (volume : Measure ℝ))
    (hf : ∀ i ∈ s, MemTemperedSobolev 1 lam (f i)) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    wholeLineBilinearForm μ lam p q (∑ i ∈ s, f i) v =
      ∑ i ∈ s, wholeLineBilinearForm μ lam p q (f i) v := by
  classical
  induction s using Finset.induction with
  | empty => simp [wholeLineBilinearForm_zero_left _ _ _ _ hlam]
  | insert a t ha ih =>
    have ha_mem := hf a (Finset.mem_insert_self a t)
    have ht_mem : (∑ i ∈ t, f i) ∈ temperedSobolevSubmodule 1 lam :=
      (temperedSobolevSubmodule 1 lam).sum_mem fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      wholeLineBilinearForm_add_left hμ hlam ha_mem ht_mem,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma wholeLineBilinearForm_sum_right {ι : Type*} {μ lam p q : ℝ} (hμ : μ < 2)
    (hlam : 0 < lam) (u : Lp ℂ 2 (volume : Measure ℝ)) (s : Finset ι)
    (g : ι → Lp ℂ 2 (volume : Measure ℝ))
    (hg : ∀ i ∈ s, MemTemperedSobolev 1 lam (g i)) :
    wholeLineBilinearForm μ lam p q u (∑ i ∈ s, g i) =
      ∑ i ∈ s, wholeLineBilinearForm μ lam p q u (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [wholeLineBilinearForm_zero_right _ _ _ _ hlam]
  | insert a t ha ih =>
    have ha_mem := hg a (Finset.mem_insert_self a t)
    have ht_mem : (∑ i ∈ t, g i) ∈ temperedSobolevSubmodule 1 lam :=
      (temperedSobolevSubmodule 1 lam).sum_mem fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      wholeLineBilinearForm_add_right hμ hlam u ha_mem ht_mem,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma wholeLineBilinearForm_combo {μ lam p q : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ)
    (hμ : μ < 2) (x y : Fin (1 + N₁ + N₂) → ℂ) :
    star x ⬝ᵥ (twoDomainStiffMatrix μ hlam p q N₁ N₂ *ᵥ y) =
      wholeLineBilinearForm μ lam p q (twoDomainCombo hlam N₁ N₂ y)
        (twoDomainCombo hlam N₁ N₂ x) := by
  have hy_mem : ∀ j ∈ (Finset.univ : Finset (Fin (1 + N₁ + N₂))),
      MemTemperedSobolev 1 lam (y j • twoDomainBasisLp hlam N₁ N₂ j) := fun j _ ↦
    (temperedSobolevSubmodule 1 lam).smul_mem (y j)
      (memTemperedSobolev_twoDomainBasisLp (by norm_num) hlam N₁ N₂ j)
  have hx_mem : ∀ i ∈ (Finset.univ : Finset (Fin (1 + N₁ + N₂))),
      MemTemperedSobolev 1 lam (x i • twoDomainBasisLp hlam N₁ N₂ i) := fun i _ ↦
    (temperedSobolevSubmodule 1 lam).smul_mem (x i)
      (memTemperedSobolev_twoDomainBasisLp (by norm_num) hlam N₁ N₂ i)
  rw [twoDomainCombo_apply, twoDomainCombo_apply,
    wholeLineBilinearForm_sum_left hμ hlam _ _ hy_mem]
  simp only [wholeLineBilinearForm_sum_right hμ hlam _ _ _ hx_mem,
    wholeLineBilinearForm_smul_left hμ hlam _
      (memTemperedSobolev_twoDomainBasisLp (by norm_num) hlam N₁ N₂ _),
    wholeLineBilinearForm_smul_right hμ hlam _ _
      (memTemperedSobolev_twoDomainBasisLp (by norm_num) hlam N₁ N₂ _)]
  simp only [dotProduct, Matrix.mulVec, twoDomainStiffMatrix_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Strict accretivity $\mathrm{Re}(x^\ast \mathbf{A} x) > 0$ of the two-domain stiffness matrix
$\mathbf{A}$ for $x \ne 0$, $\lambda > 0$, $p, q \ge 0$, $p + q = 1$, and
$\mu \in (0, 1) \cup (1, 2)$. -/
theorem twoDomainStiffMatrix_re_pos {μ lam p q : ℝ} (hlam : 0 < lam)
    (hμ : (0 < μ ∧ μ < 1) ∨ (1 < μ ∧ μ < 2)) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (N₁ N₂ : ℕ) {x : Fin (1 + N₁ + N₂) → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ (twoDomainStiffMatrix μ hlam p q N₁ N₂ *ᵥ x)).re := by
  have hμ2 : μ < 2 := by rcases hμ with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  rw [wholeLineBilinearForm_combo hlam N₁ N₂ hμ2 x x]
  have hne : twoDomainCombo hlam N₁ N₂ x ≠ 0 := fun h0 ↦ hx <| by
    ext i
    exact (Fintype.linearIndependent_iff.mp (linearIndependent_twoDomainBasisLp hlam N₁ N₂)) x h0 i
  obtain ⟨hnn, hiff⟩ : 0 ≤ (wholeLineBilinearForm μ lam p q (twoDomainCombo hlam N₁ N₂ x)
      (twoDomainCombo hlam N₁ N₂ x)).re ∧
      ((wholeLineBilinearForm μ lam p q (twoDomainCombo hlam N₁ N₂ x)
        (twoDomainCombo hlam N₁ N₂ x)).re = 0 ↔ twoDomainCombo hlam N₁ N₂ x = 0) := by
    rcases hμ with ⟨hμ0, hμ1⟩ | ⟨hμ1, hμ2'⟩
    · exact wholeLineBilinearForm_accretive hlam hp hq hpq (Or.inl ⟨hμ0, hμ1,
        memTemperedSobolev_of_mem_twoDomainSubspace (by linarith) hlam
          (twoDomainCombo_mem_subspace hlam N₁ N₂ x)⟩)
    · exact wholeLineBilinearForm_accretive hlam hp hq hpq (Or.inr ⟨hμ1, hμ2',
        memTemperedSobolev_of_mem_twoDomainSubspace (by norm_num) hlam
          (twoDomainCombo_mem_subspace hlam N₁ N₂ x)⟩)
  exact lt_of_le_of_ne hnn fun h0 ↦ hne (hiff.mp h0.symm)

/-- Strict positive definiteness of the Hermitian part
$\frac{1}{2}(\mathbf{A} + \mathbf{A}^\ast)$ of the two-domain stiffness matrix. -/
theorem twoDomainStiffMatrix_hermitianPart_posDef {μ lam p q : ℝ} (hlam : 0 < lam)
    (hμ : (0 < μ ∧ μ < 1) ∨ (1 < μ ∧ μ < 2)) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (N₁ N₂ : ℕ) :
    (((1 / 2 : ℂ) • (twoDomainStiffMatrix μ hlam p q N₁ N₂ +
      (twoDomainStiffMatrix μ hlam p q N₁ N₂)ᴴ))).PosDef := by
  let A := twoDomainStiffMatrix μ hlam p q N₁ N₂
  have hH : ((1 / 2 : ℂ) • (A + Aᴴ)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      star_mul', RCLike.star_def, map_add, starRingEnd_self_apply]
    have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    rw [hhalf]; ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have hre : 0 < (star x ⬝ᵥ (A *ᵥ x)).re :=
    twoDomainStiffMatrix_re_pos hlam hμ hp hq hpq N₁ N₂ hx
  have hherm_val : star x ⬝ᵥ (((1 / 2 : ℂ) • (A + Aᴴ)) *ᵥ x) =
      (((star x ⬝ᵥ (A *ᵥ x)).re : ℝ) : ℂ) := by
    have hconj : star x ⬝ᵥ (Aᴴ *ᵥ x) = star (star x ⬝ᵥ (A *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul',
        Pi.star_apply, star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, hconj,
      RCLike.star_def, Complex.add_conj]
    simp only [smul_eq_mul]; push_cast; ring
  rw [hherm_val, Complex.lt_def]
  exact ⟨by simpa using hre, by simp⟩

/-- Semi-discrete two-domain spectral-Galerkin solution on $[0, \infty)$:
$u_{\mathbf{N}}(t) = \sum_j C_j(t)\psi_j$ solving
$(\partial_t u_{\mathbf{N}}(t), v) + a_{pq}^\mu(u_{\mathbf{N}}(t), v) = (f(t), v)$ for all
$v \in V_{\mathbf{N}}^\lambda(\mathbb{R})$. -/
def TwoDomainGalerkinSol (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) (p q : ℝ) (N₁ N₂ : ℕ)
    (f : ℝ → Lp ℂ 2 (volume : Measure ℝ))
    (C : ℝ → (Fin (1 + N₁ + N₂) → ℂ)) : Prop :=
  ContDiffOn ℝ 1 C (Ici 0) ∧
    ∀ t ∈ Ici (0 : ℝ), ∀ v ∈ twoDomainSubspace hlam N₁ N₂,
      ⟪v, twoDomainCombo hlam N₁ N₂ (derivWithin C (Ici t) t)⟫_ℂ +
        wholeLineBilinearForm μ lam p q (twoDomainCombo hlam N₁ N₂ (C t)) v =
        ⟪v, f t⟫_ℂ

/-- Definitional expansion of `TwoDomainGalerkinSol`. -/
theorem twoDomainGalerkinSol_def (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) (p q : ℝ) (N₁ N₂ : ℕ) :
    TwoDomainGalerkinSol μ hlam p q N₁ N₂ = fun f C ↦
      ContDiffOn ℝ 1 C (Ici 0) ∧
        ∀ t ∈ Ici (0 : ℝ), ∀ v ∈ twoDomainSubspace hlam N₁ N₂,
          ⟪v, twoDomainCombo hlam N₁ N₂ (derivWithin C (Ici t) t)⟫_ℂ +
            wholeLineBilinearForm μ lam p q (twoDomainCombo hlam N₁ N₂ (C t)) v =
            ⟪v, f t⟫_ℂ := by rfl

/-- Equivalence unfolding `TwoDomainGalerkinSol`. -/
@[simp, grind =]
theorem twoDomainGalerkinSol_iff (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) (p q : ℝ) (N₁ N₂ : ℕ)
    {f : ℝ → Lp ℂ 2 (volume : Measure ℝ)} {C : ℝ → (Fin (1 + N₁ + N₂) → ℂ)} :
    TwoDomainGalerkinSol μ hlam p q N₁ N₂ f C ↔
      ContDiffOn ℝ 1 C (Ici 0) ∧
        ∀ t ∈ Ici (0 : ℝ), ∀ v ∈ twoDomainSubspace hlam N₁ N₂,
          ⟪v, twoDomainCombo hlam N₁ N₂ (derivWithin C (Ici t) t)⟫_ℂ +
            wholeLineBilinearForm μ lam p q (twoDomainCombo hlam N₁ N₂ (C t)) v =
            ⟪v, f t⟫_ℂ := by rfl

/-- Exact equivalence between the semi-discrete Galerkin formulation and the matrix ODE
$\mathbf{M}\frac{d}{dt}\overrightarrow{\mathbf{C}}(t) +
\mathbf{A}\overrightarrow{\mathbf{C}}(t) = \overrightarrow{\mathbf{F}}(t)$. -/
theorem twoDomainGalerkinSol_iff_matrixODE {μ lam p q : ℝ} (hlam : 0 < lam)
    (hμ : μ ≤ 1 ∨ (1 < μ ∧ μ < 2)) (N₁ N₂ : ℕ)
    (f : ℝ → Lp ℂ 2 (volume : Measure ℝ)) (C : ℝ → (Fin (1 + N₁ + N₂) → ℂ)) :
    TwoDomainGalerkinSol μ hlam p q N₁ N₂ f C ↔
      ContDiffOn ℝ 1 C (Ici 0) ∧
        ∀ t ∈ Ici (0 : ℝ),
          twoDomainMassMatrix hlam N₁ N₂ *ᵥ derivWithin C (Ici t) t +
            twoDomainStiffMatrix μ hlam p q N₁ N₂ *ᵥ C t =
          twoDomainLoadVec hlam N₁ N₂ f t := by
  have hμ2 : μ < 2 := by rcases hμ with h | ⟨_, h⟩ <;> linarith
  rw [twoDomainGalerkinSol_iff]
  refine and_congr_right fun _ ↦ ?_
  have hlhs_eq : ∀ t : ℝ, ∀ m : Fin (1 + N₁ + N₂),
      ⟪twoDomainBasisLp hlam N₁ N₂ m, twoDomainCombo hlam N₁ N₂ (derivWithin C (Ici t) t)⟫_ℂ +
        wholeLineBilinearForm μ lam p q (twoDomainCombo hlam N₁ N₂ (C t))
          (twoDomainBasisLp hlam N₁ N₂ m) =
      (twoDomainMassMatrix hlam N₁ N₂ *ᵥ derivWithin C (Ici t) t +
        twoDomainStiffMatrix μ hlam p q N₁ N₂ *ᵥ C t) m := fun t m ↦ by
    rw [twoDomainCombo_apply, inner_sum, twoDomainCombo_apply,
      wholeLineBilinearForm_sum_left hμ2 hlam _ _ fun j _ ↦
        (temperedSobolevSubmodule 1 lam).smul_mem (C t j)
          (memTemperedSobolev_twoDomainBasisLp (by norm_num) hlam N₁ N₂ j)]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, twoDomainMassMatrix_apply,
      twoDomainStiffMatrix_apply, inner_smul_right, lp_inner_eq_integral,
      wholeLineBilinearForm_smul_left hμ2 hlam _
        (memTemperedSobolev_twoDomainBasisLp (by norm_num) hlam N₁ N₂ _)]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨fun h t ht ↦ funext fun m ↦ ?_, fun hode t ht v hv ↦ ?_⟩
  · rw [← hlhs_eq t m, twoDomainLoadVec_apply, ← lp_inner_eq_integral]
    exact h t ht (twoDomainBasisLp hlam N₁ N₂ m)
      ((mem_twoDomainSubspace_iff hlam N₁ N₂).mpr (Submodule.subset_span ⟨m, rfl⟩))
  · rw [twoDomainSubspace_def] at hv
    refine Submodule.span_induction ?_ ?_ (fun v₁ v₂ hv₁_m hv₂_m hv₁ hv₂ ↦ ?_)
      (fun a v₁ hv₁_m hv₁ ↦ ?_) hv
    · rintro _ ⟨m, rfl⟩
      rw [hlhs_eq t m, lp_inner_eq_integral, ← twoDomainLoadVec_apply]
      exact congrFun (hode t ht) m
    · simp [wholeLineBilinearForm_zero_right _ _ _ _ hlam]
    · have hv₁' : MemTemperedSobolev 1 lam v₁ :=
        memTemperedSobolev_of_mem_twoDomainSubspace (by norm_num) hlam
          ((mem_twoDomainSubspace_iff hlam N₁ N₂).mpr hv₁_m)
      have hv₂' : MemTemperedSobolev 1 lam v₂ :=
        memTemperedSobolev_of_mem_twoDomainSubspace (by norm_num) hlam
          ((mem_twoDomainSubspace_iff hlam N₁ N₂).mpr hv₂_m)
      rw [inner_add_left, inner_add_left,
        wholeLineBilinearForm_add_right hμ2 hlam _ hv₁' hv₂']
      linear_combination hv₁ + hv₂
    · have hv₁' : MemTemperedSobolev 1 lam v₁ :=
        memTemperedSobolev_of_mem_twoDomainSubspace (by norm_num) hlam
          ((mem_twoDomainSubspace_iff hlam N₁ N₂).mpr hv₁_m)
      rw [inner_smul_left, inner_smul_left, wholeLineBilinearForm_smul_right hμ2 hlam _ a hv₁',
        RCLike.star_def, ← mul_add, hv₁]

/-- Unique global solvability of the homogeneous semi-discrete matrix ODE
$\mathbf{M}\overrightarrow{\mathbf{C}}'(t) + \mathbf{A}\overrightarrow{\mathbf{C}}(t) = 0$ on
$[0, \infty)$ for every initial coefficient vector $\overrightarrow{\mathbf{C}}_0$. -/
theorem existsUnique_twoDomainGalerkinSol {μ lam p q : ℝ} (hlam : 0 < lam)
    (hμ : μ ≤ 1 ∨ (1 < μ ∧ μ < 2)) (N₁ N₂ : ℕ) (c₀ : Fin (1 + N₁ + N₂) → ℂ) :
    let M := twoDomainMassMatrix hlam N₁ N₂
    let A := twoDomainStiffMatrix μ hlam p q N₁ N₂
    let K : (Fin (1 + N₁ + N₂) → ℂ) →L[ℝ] (Fin (1 + N₁ + N₂) → ℂ) :=
      (Matrix.toLin' (-M⁻¹ * A)).toContinuousLinearMap.restrictScalars ℝ
    let cSol : ℝ → Fin (1 + N₁ + N₂) → ℂ := fun t ↦ NormedSpace.exp (t • K) c₀
    cSol 0 = c₀ ∧ TwoDomainGalerkinSol μ hlam p q N₁ N₂ (fun _ ↦ 0) cSol ∧
      ∀ C, C 0 = c₀ → TwoDomainGalerkinSol μ hlam p q N₁ N₂ (fun _ ↦ 0) C →
        ∀ t ∈ Ici (0 : ℝ), C t = cSol t := by
  intro M A K cSol
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
    (twoDomainMassMatrix_posDef hlam N₁ N₂).isUnit
  have hK_eq : ∀ v : Fin (1 + N₁ + N₂) → ℂ, K v = (-M⁻¹ * A) *ᵥ v := fun v ↦ by
    change (Matrix.toLin' (-M⁻¹ * A)) v = _; rw [Matrix.toLin'_apply]
  have hcSol_deriv : ∀ t : ℝ, HasDerivAt cSol (K (cSol t)) t := fun t ↦ by
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
      (hasDerivAt_exp_smul_const' K t).clm_apply (hasDerivAt_const t c₀)
  have hcSol_c1 : ContDiffOn ℝ 1 cSol (Ici 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t _ ↦ (hcSol_deriv t).differentiableAt.differentiableWithinAt,
      ContinuousOn.congr (K.continuous.comp
        (continuous_iff_continuousAt.mpr fun t ↦ (hcSol_deriv t).continuousAt)).continuousOn
        fun t ht ↦ (hcSol_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)⟩
  have hload_zero : ∀ t : ℝ, twoDomainLoadVec hlam N₁ N₂ (fun _ ↦ 0) t = 0 := fun t ↦ by
    ext i
    simp only [twoDomainLoadVec_apply, Pi.zero_apply]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  have hcSol_sol : TwoDomainGalerkinSol μ hlam p q N₁ N₂ (fun _ ↦ 0) cSol := by
    rw [twoDomainGalerkinSol_iff_matrixODE hlam hμ]
    refine ⟨hcSol_c1, fun t _ ↦ ?_⟩
    rw [(hcSol_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici t t le_rfl),
      hK_eq, Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_nonsing_inv_cancel_left M A hM_det, Matrix.neg_mulVec, neg_add_cancel,
      hload_zero t]
  have hc0 : cSol 0 = c₀ := by
    dsimp only [cSol]
    rw [zero_smul ℝ K, NormedSpace.exp_zero, one_apply_eq_self]
  refine ⟨hc0, hcSol_sol, fun C hC0 hC t (ht : 0 ≤ t) ↦ ?_⟩
  rw [twoDomainGalerkinSol_iff_matrixODE hlam hμ] at hC
  obtain ⟨hC_c1, hode⟩ := hC
  have hdiff_C : DifferentiableOn ℝ C (Ici 0) := hC_c1.differentiableOn (by decide)
  have hderiv_C : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt C (K (C τ)) (Ici τ) τ := fun τ hτ ↦ by
    have h1 := congrArg (fun v ↦ M⁻¹ *ᵥ v) (hode τ hτ)
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M hM_det, Matrix.one_mulVec, hload_zero τ, Matrix.mulVec_zero] at h1
    have h_eq : derivWithin C (Ici τ) τ = K (C τ) := by
      rw [eq_neg_of_add_eq_zero_left h1, hK_eq, Matrix.neg_mul, Matrix.neg_mulVec]
    rw [← h_eq]
    exact ((hdiff_C τ hτ).mono (Ici_subset_Ici.mpr hτ)).hasDerivWithinAt
  have hflow := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hC_c1.continuousOn
    hderiv_C ht
  rwa [hC0] at hflow

/-- Monotonicity ($L^2$ energy dissipation) of any homogeneous two-domain spectral-Galerkin
solution: $t \mapsto \|u_{\mathbf{N}}(t)\|_{L^2(\mathbb{R})}$ is antitone on $[0, \infty)$ when
$p, q \ge 0$, $p + q = 1$, and $\mu \in (0, 1) \cup (1, 2)$. -/
theorem norm_twoDomainGalerkinSol_antitone {μ lam p q : ℝ} (hlam : 0 < lam)
    (hμ : (0 < μ ∧ μ < 1) ∨ (1 < μ ∧ μ < 2)) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    {N₁ N₂ : ℕ} {C : ℝ → (Fin (1 + N₁ + N₂) → ℂ)}
    (hC : TwoDomainGalerkinSol μ hlam p q N₁ N₂ (fun _ ↦ 0) C) :
    AntitoneOn (fun t ↦ ‖twoDomainCombo hlam N₁ N₂ (C t)‖) (Ici (0 : ℝ)) := by
  obtain ⟨hc_c1, hweak⟩ := (twoDomainGalerkinSol_iff μ hlam p q N₁ N₂).mp hC
  let u : ℝ → Lp ℂ 2 (volume : Measure ℝ) := fun τ ↦ twoDomainCombo hlam N₁ N₂ (C τ)
  have hdiff : DifferentiableOn ℝ C (Ici 0) := hc_c1.differentiableOn (by decide)
  have hu_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt u (twoDomainCombo hlam N₁ N₂ (derivWithin C (Ici 0) t)) (Ici 0) t :=
    fun t ht ↦ by
      have hsum : HasDerivWithinAt (fun τ ↦ ∑ i : Fin (1 + N₁ + N₂),
            C τ i • twoDomainBasisLp hlam N₁ N₂ i)
          (∑ i : Fin (1 + N₁ + N₂),
            derivWithin C (Ici 0) t i • twoDomainBasisLp hlam N₁ N₂ i) (Ici 0) t := by
        refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
        let pᵢ : (Fin (1 + N₁ + N₂) → ℂ) →L[ℝ] ℂ :=
          ContinuousLinearMap.proj (R := ℝ) i
        let sᵢ : ℂ →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
          (ContinuousLinearMap.toSpanSingleton ℂ (twoDomainBasisLp hlam N₁ N₂ i)).restrictScalars ℝ
        exact (sᵢ.comp pᵢ).hasFDerivAt.comp_hasDerivWithinAt t (hdiff t ht).hasDerivWithinAt
      exact hsum
  have hinner_real : ∀ w z : Lp ℂ 2 (volume : Measure ℝ), ⟪w, z⟫_ℝ = (⟪w, z⟫_ℂ).re := fun w z ↦ by
    rw [@L2.inner_def (E := ℂ) (𝕜 := ℝ), @L2.inner_def (E := ℂ) (𝕜 := ℂ),
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm]
    · refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [Complex.inner, RCLike.inner_apply]
    · exact L2.integrable_inner w z
  have hsq_anti : AntitoneOn (fun t ↦ ‖u t‖ ^ 2) (Ici (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (f' := fun t ↦ 2 * (⟪u t, twoDomainCombo hlam N₁ N₂ (derivWithin C (Ici 0) t)⟫_ℂ).re)
      (fun t ht ↦ ((hu_deriv t ht).norm_sq).continuousWithinAt)
      (fun t (ht : t ∈ interior (Ici (0 : ℝ))) ↦ by
        rw [interior_Ici] at ht
        have hsq := ((hu_deriv t ht.le).mono
          (interior_subset : interior (Ici (0 : ℝ)) ⊆ Ici 0)).norm_sq
        rwa [hinner_real] at hsq)
      (fun t (ht : t ∈ interior (Ici (0 : ℝ))) ↦ by
        rw [interior_Ici] at ht
        have hC_diff_at : DifferentiableAt ℝ C t :=
          (hdiff t ht.le).differentiableAt (Ici_mem_nhds ht)
        have hd_eq : derivWithin C (Ici 0) t = derivWithin C (Ici t) t := by
          rw [hC_diff_at.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.le),
            hC_diff_at.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici t t le_rfl)]
        have hw := hweak t ht.le (u t) (twoDomainCombo_mem_subspace hlam N₁ N₂ (C t))
        simp only [inner_zero_right] at hw
        rw [hd_eq, eq_neg_of_add_eq_zero_left hw, Complex.neg_re]
        have hnn : 0 ≤ (wholeLineBilinearForm μ lam p q (u t) (u t)).re := by
          rcases hμ with ⟨hμ0, hμ1⟩ | ⟨hμ1, hμ2⟩
          · exact (wholeLineBilinearForm_accretive hlam hp hq hpq (Or.inl ⟨hμ0, hμ1,
              memTemperedSobolev_of_mem_twoDomainSubspace (by linarith) hlam
                (twoDomainCombo_mem_subspace hlam N₁ N₂ (C t))⟩)).1
          · exact (wholeLineBilinearForm_accretive hlam hp hq hpq (Or.inr ⟨hμ1, hμ2,
              memTemperedSobolev_of_mem_twoDomainSubspace (by norm_num) hlam
                (twoDomainCombo_mem_subspace hlam N₁ N₂ (C t))⟩)).1
        linarith)
  intro s hs t ht hst
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq_anti hs ht hst)

end Papers.arxiv_1703_04942
