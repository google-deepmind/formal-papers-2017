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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1703_04942.HalfLineTFDE.SpacesAndForm

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Half-Line Galerkin Scheme, ODE System, and Benchmark §4.3(i) (`arXiv:1703.04942`, §4.2–4.3)

Formalizes the semi-discrete spectral-Galerkin scheme, linear ODE equivalence, global
well-posedness, $L^2$ energy dissipation, and analytical benchmark from Sections 4.2–4.3
(`L3306–L3392`) of Chen–Shen–Wang (`arXiv:1703.04942v1`):

* Galerkin linear combinations `halfLineGalerkinCombo`, weak Galerkin formulation
  `HalfLineGalerkinSol`, symmetric positive-definite mass matrix `halfLineMassMatrix`,
  positive-symmetric-part stiffness matrix `halfLineStiffMatrix`, and load vector `halfLineLoadVec`.
* Galerkin–ODE equivalence `halfLineGalerkinSol_iff_matrixODE`, unique global Duhamel solution
  `existsUnique_halfLineGalerkinSol`, $L^2$ energy identity
  `hasDerivWithinAt_norm_sq_halfLineGalerkinSol`, and decay `norm_halfLineGalerkinSol_antitone`.
* Analytical benchmark §4.3(i) `benchmarkHalfLineU`, `benchmarkHalfLineF`, and exact PDE +
  homogeneous boundary verification `benchmarkHalfLineU_solves_halfLineTFDE`.

## Main declarations

* `halfLineGalerkinCombo`, `HalfLineGalerkinSol`, `halfLineMassMatrix`,
  `halfLineMassMatrix_isSymm`, `halfLineMassMatrix_posDef`, `halfLineStiffMatrix`,
  `halfLineStiffMatrix_dotProduct_pos`, `halfLineLoadVec`.
* `halfLineGalerkinSol_iff_matrixODE`, `existsUnique_halfLineGalerkinSol`,
  `hasDerivWithinAt_norm_sq_halfLineGalerkinSol`, `norm_halfLineGalerkinSol_antitone`.
* `benchmarkHalfLineU`, `benchmarkHalfLineF`, `benchmarkHalfLineU_solves_halfLineTFDE`.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* §4.2 (`L3306–L3364`, `\label{Galerkinscheme_half}`, `\label{MatrixSystem}`):
  `HalfLineGalerkinSol`, `halfLineMassMatrix`, `halfLineMassMatrix_posDef`, `halfLineStiffMatrix`,
  `halfLineStiffMatrix_dotProduct_pos`, `halfLineGalerkinSol_iff_matrixODE`,
  `existsUnique_halfLineGalerkinSol`, `hasDerivWithinAt_norm_sq_halfLineGalerkinSol`,
  `norm_halfLineGalerkinSol_antitone`.
* §4.3(i) (`L3390–L3392`): `benchmarkHalfLineU`, `benchmarkHalfLineF`,
  `benchmarkHalfLineU_solves_halfLineTFDE`.
-/

public section

noncomputable section

open Complex Filter Finset FourierTransform MeasureTheory Matrix Polynomial Set
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_1703_04942

section GalerkinSchemeAndODE

/-- Linear combination $u_N(\cdot, t) = \sum_{n=0}^N c_n \varphi_n$ in $L^2(\mathbb{R}^+)$. -/
def halfLineGalerkinCombo {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ)
    (c : Fin (N + 1) → ℝ) : Lp ℝ 2 (laguerreWeight 0) :=
  ∑ n : Fin (N + 1), c n • halfLineBasisLp hν hlam n.1

/-- Unapplied definitional expansion of `halfLineGalerkinCombo`. -/
theorem halfLineGalerkinCombo_def {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ) :
    halfLineGalerkinCombo hν hlam N =
      fun c ↦ ∑ n : Fin (N + 1), c n • halfLineBasisLp hν hlam n.1 := by rfl

/-- Pointwise evaluation of `halfLineGalerkinCombo`. -/
@[simp]
theorem halfLineGalerkinCombo_apply {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ)
    (c : Fin (N + 1) → ℝ) :
    halfLineGalerkinCombo hν hlam N c =
      ∑ n : Fin (N + 1), c n • halfLineBasisLp hν hlam n.1 := by rfl

/-- Every Galerkin expansion belongs to `halfLineBasisSubspace`. -/
theorem halfLineGalerkinCombo_mem {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ)
    (c : Fin (N + 1) → ℝ) :
    halfLineGalerkinCombo hν hlam N c ∈ halfLineBasisSubspace hν hlam N := by
  exact Submodule.sum_mem _ fun n _ ↦
    Submodule.smul_mem _ _ (halfLineBasisLp_mem_subspace hν hlam (Nat.lt_succ_iff.mp n.2))

private lemma halfLineGalerkinCombo_eq_zero_iff {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ)
    (c : Fin (N + 1) → ℝ) : halfLineGalerkinCombo hν hlam N c = 0 ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hli := (linearIndependent_halfLineBasisLp hν hlam).comp (fun n : Fin (N + 1) ↦ n.1)
    Fin.val_injective
  ext n; exact Fintype.linearIndependent_iff.mp hli c (by simpa using h) n

/-- Semi-discrete spectral-Galerkin solution $c \in C^1([0, \infty); \mathbb{R}^{N+1})$ with
$c(0) = c_0$ satisfying the weak Galerkin equation on $\mathcal{F}_N^{\nu, \lambda}(\mathbb{R}^+)$.
-/
def HalfLineGalerkinSol (μ : ℝ) {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ)
    (c₀ : Fin (N + 1) → ℝ) (f : ℝ → Lp ℝ 2 (laguerreWeight 0))
    (c : ℝ → Fin (N + 1) → ℝ) : Prop :=
  ContDiffOn ℝ 1 c (Ici 0) ∧ c 0 = c₀ ∧
    ∀ t ≥ 0, ∀ v ∈ halfLineBasisSubspace hν hlam N,
      ⟪derivWithin (fun τ ↦ halfLineGalerkinCombo hν hlam N (c τ)) (Ici 0) t, v⟫_ℝ +
        halfLineBilinearForm μ lam (halfLineGalerkinCombo hν hlam N (c t)) v = ⟪f t, v⟫_ℝ

/-- Unapplied definitional expansion of `HalfLineGalerkinSol`. -/
theorem halfLineGalerkinSol_def (μ : ℝ) {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ)
    (c₀ : Fin (N + 1) → ℝ) (f : ℝ → Lp ℝ 2 (laguerreWeight 0)) :
    HalfLineGalerkinSol μ hν hlam N c₀ f = fun c ↦
      ContDiffOn ℝ 1 c (Ici 0) ∧ c 0 = c₀ ∧
        ∀ t ≥ 0, ∀ v ∈ halfLineBasisSubspace hν hlam N,
          ⟪derivWithin (fun τ ↦ halfLineGalerkinCombo hν hlam N (c τ)) (Ici 0) t, v⟫_ℝ +
            halfLineBilinearForm μ lam (halfLineGalerkinCombo hν hlam N (c t)) v = ⟪f t, v⟫_ℝ := by
  rfl

/-- Equivalence unfolding `HalfLineGalerkinSol`. -/
@[simp]
theorem halfLineGalerkinSol_iff (μ : ℝ) {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ)
    (c₀ : Fin (N + 1) → ℝ) (f : ℝ → Lp ℝ 2 (laguerreWeight 0)) (c : ℝ → Fin (N + 1) → ℝ) :
    HalfLineGalerkinSol μ hν hlam N c₀ f c ↔
      ContDiffOn ℝ 1 c (Ici 0) ∧ c 0 = c₀ ∧
        ∀ t ≥ 0, ∀ v ∈ halfLineBasisSubspace hν hlam N,
          ⟪derivWithin (fun τ ↦ halfLineGalerkinCombo hν hlam N (c τ)) (Ici 0) t, v⟫_ℝ +
            halfLineBilinearForm μ lam (halfLineGalerkinCombo hν hlam N (c t)) v = ⟪f t, v⟫_ℝ := by
  rfl

/-- Galerkin mass matrix $\mathbf{M}_{mn} = (\varphi_n, \varphi_m)_{L^2(\mathbb{R}^+)}$. -/
def halfLineMassMatrix {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun m n ↦ ⟪halfLineBasisLp hν hlam n.1, halfLineBasisLp hν hlam m.1⟫_ℝ

/-- Unapplied definitional expansion of `halfLineMassMatrix`. -/
theorem halfLineMassMatrix_def {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ) :
    halfLineMassMatrix hν hlam N =
      Matrix.of fun m n ↦ ⟪halfLineBasisLp hν hlam n.1, halfLineBasisLp hν hlam m.1⟫_ℝ := by rfl

/-- Entrywise evaluation of `halfLineMassMatrix`. -/
@[simp]
theorem halfLineMassMatrix_apply {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ)
    (m n : Fin (N + 1)) :
    halfLineMassMatrix hν hlam N m n =
      ⟪halfLineBasisLp hν hlam n.1, halfLineBasisLp hν hlam m.1⟫_ℝ := by rfl

/-- Symmetry of the Galerkin mass matrix $\mathbf{M}$. -/
theorem halfLineMassMatrix_isSymm {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ) :
    (halfLineMassMatrix hν hlam N).IsSymm := by
  exact Matrix.IsSymm.ext_iff.mpr fun m n ↦ by simp [real_inner_comm]

/-- Strict positive definiteness of the Galerkin mass matrix $\mathbf{M}$ for $\nu, \lambda > 0$. -/
theorem halfLineMassMatrix_posDef {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ) :
    (halfLineMassMatrix hν hlam N).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (halfLineMassMatrix_isSymm hν hlam N), fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ halfLineMassMatrix hν hlam N *ᵥ x =
      ‖halfLineGalerkinCombo hν hlam N x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, halfLineGalerkinCombo_apply, inner_sum]
    simp only [star_trivial, dotProduct, Matrix.mulVec, halfLineMassMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [sum_inner]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, real_inner_comm]; ring
  rw [hquad]
  exact sq_pos_of_pos (norm_pos_iff.mpr fun hz ↦
    hx ((halfLineGalerkinCombo_eq_zero_iff hν hlam N x).mp hz))

/-- Galerkin stiffness matrix $\mathbf{A}_{mn} = a_\mu(\varphi_n, \varphi_m)$. -/
def halfLineStiffMatrix (μ : ℝ) {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun m n ↦
    halfLineBilinearForm μ lam (halfLineBasisLp hν hlam n.1) (halfLineBasisLp hν hlam m.1)

/-- Unapplied definitional expansion of `halfLineStiffMatrix`. -/
theorem halfLineStiffMatrix_def (μ : ℝ) {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ) :
    halfLineStiffMatrix μ hν hlam N = Matrix.of fun m n ↦
      halfLineBilinearForm μ lam
        (halfLineBasisLp hν hlam n.1) (halfLineBasisLp hν hlam m.1) := by rfl

/-- Entrywise evaluation of `halfLineStiffMatrix`. -/
@[simp]
theorem halfLineStiffMatrix_apply (μ : ℝ) {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ)
    (m n : Fin (N + 1)) :
    halfLineStiffMatrix μ hν hlam N m n =
      halfLineBilinearForm μ lam
        (halfLineBasisLp hν hlam n.1) (halfLineBasisLp hν hlam m.1) := by rfl

private lemma temperedDerivLeftInfLp_finset_sum {ι : Type*} {μ lam : ℝ} (s : Finset ι)
    (f : ι → Lp ℂ 2 (volume : Measure ℝ)) (hf : ∀ i ∈ s, MemTemperedSobolev μ lam (f i)) :
    temperedDerivLeftInfLp μ lam (∑ i ∈ s, f i) =
      ∑ i ∈ s, temperedDerivLeftInfLp μ lam (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [temperedDerivLeftInfLp_zero_fun]
  | insert a u ha ih =>
    have ha_mem := hf a (Finset.mem_insert_self a u)
    have hu_mem : (∑ i ∈ u, f i) ∈ temperedSobolevSubmodule μ lam :=
      (temperedSobolevSubmodule μ lam).sum_mem fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, temperedDerivLeftInfLp_add ha_mem hu_mem,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma halfLineBilinearForm_combo_left {μ ν lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hν : max 0 (μ - 1 / 2) < ν) (N : ℕ) (c : Fin (N + 1) → ℝ)
    (v : Lp ℝ 2 (laguerreWeight 0)) :
    halfLineBilinearForm μ lam
        (halfLineGalerkinCombo (lt_of_le_of_lt (le_max_left 0 _) hν) hlam N c) v =
      ∑ n : Fin (N + 1), c n *
        halfLineBilinearForm μ lam
          (halfLineBasisLp (lt_of_le_of_lt (le_max_left 0 _) hν) hlam n.1) v := by
  have hν0 : 0 < ν := lt_of_le_of_lt (le_max_left 0 _) hν
  have hu_eq : halfLineZeroExtLp (halfLineGalerkinCombo hν0 hlam N c) =
      ∑ n : Fin (N + 1), (c n : ℂ) • halfLineZeroExtLp (halfLineBasisLp hν0 hlam n.1) := by
    rw [halfLineGalerkinCombo_apply, map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ halfLineZeroExtLp_smul_real_eq (c n) _
  have hD_eq : temperedDerivLeftInfLp μ lam
        (halfLineZeroExtLp (halfLineGalerkinCombo hν0 hlam N c)) =
      ∑ n : Fin (N + 1), (c n : ℂ) •
        temperedDerivLeftInfLp μ lam (halfLineZeroExtLp (halfLineBasisLp hν0 hlam n.1)) := by
    have hmem_fn : ∀ n ∈ Finset.univ, MemTemperedSobolev μ lam
        ((c n : ℂ) • halfLineZeroExtLp (halfLineBasisLp hν0 hlam n.1)) := fun n _ ↦ by
      rw [← genLaguerreFunHalfZeroExtLp_apply hν0 hlam n.1]
      exact (temperedSobolevSubmodule μ lam).smul_mem _
        (memTemperedSobolev_genLaguerreFunHalfZeroExtLp hμ0 hμ1 hlam hν n.1)
    rw [hu_eq, temperedDerivLeftInfLp_finset_sum Finset.univ _ hmem_fn]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [← genLaguerreFunHalfZeroExtLp_apply hν0 hlam n.1]
      exact temperedDerivLeftInfLp_smul (c n : ℂ)
        (memTemperedSobolev_genLaguerreFunHalfZeroExtLp hμ0 hμ1 hlam hν n.1)
  rw [halfLineBilinearForm_apply, hD_eq, halfLineGalerkinCombo_apply, sum_inner, sum_inner,
    ← Complex.reCLM_apply, map_sum]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.reCLM_apply,
    Complex.re_ofReal_mul, starRingEnd_apply, star_trivial, halfLineBilinearForm_apply]; ring

private lemma halfLineBilinearForm_combo_right {μ ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (N : ℕ) (u : Lp ℝ 2 (laguerreWeight 0)) (d : Fin (N + 1) → ℝ) :
    halfLineBilinearForm μ lam u (halfLineGalerkinCombo hν hlam N d) =
      ∑ m : Fin (N + 1), d m * halfLineBilinearForm μ lam u (halfLineBasisLp hν hlam m.1) := by
  have hv_eq : halfLineZeroExtLp (halfLineGalerkinCombo hν hlam N d) =
      ∑ m : Fin (N + 1), (d m : ℂ) • halfLineZeroExtLp (halfLineBasisLp hν hlam m.1) := by
    rw [halfLineGalerkinCombo_apply, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ halfLineZeroExtLp_smul_real_eq (d m) _
  rw [halfLineBilinearForm_apply, hv_eq, halfLineGalerkinCombo_apply, inner_sum, inner_sum,
    ← Complex.reCLM_apply, map_sum]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_smul_right, inner_smul_right, Complex.reCLM_apply, Complex.re_ofReal_mul,
    halfLineBilinearForm_apply]; ring

/-- Strictly positive symmetric part of the stiffness matrix $\mathbf{A}$:
$0 < \mathbf{x}^T \mathbf{A} \mathbf{x}$ for all $\mathbf{x} \ne 0$. -/
theorem halfLineStiffMatrix_dotProduct_pos {μ ν lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hν : max 0 (μ - 1 / 2) < ν) (N : ℕ) {x : Fin (N + 1) → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ halfLineStiffMatrix μ (lt_of_le_of_lt (le_max_left 0 _) hν) hlam N *ᵥ x := by
  have hν0 : 0 < ν := lt_of_le_of_lt (le_max_left 0 _) hν
  have hquad : x ⬝ᵥ halfLineStiffMatrix μ hν0 hlam N *ᵥ x =
      halfLineBilinearForm μ lam (halfLineGalerkinCombo hν0 hlam N x)
        (halfLineGalerkinCombo hν0 hlam N x) := by
    rw [halfLineBilinearForm_combo_left hμ0 hμ1 hlam hν]
    simp only [dotProduct, Matrix.mulVec, halfLineStiffMatrix_apply,
      halfLineBilinearForm_combo_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hquad]
  obtain ⟨hnn, hiff⟩ := halfLineBilinearForm_accretive hμ0 hμ1 hlam
    ((mem_halfLineTemperedHSubmodule_iff μ lam _).mp
      (halfLineBasisSubspace_le_H hμ0 hμ1 hlam hν N (halfLineGalerkinCombo_mem hν0 hlam N x)))
  exact lt_of_le_of_ne hnn fun heq ↦
    hx ((halfLineGalerkinCombo_eq_zero_iff hν0 hlam N x).mp (hiff.mp heq.symm))

/-- Galerkin load vector $\mathbf{f}(t)_n = (f(\cdot, t), \varphi_n)_{L^2(\mathbb{R}^+)}$. -/
def halfLineLoadVec {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ)
    (f : ℝ → Lp ℝ 2 (laguerreWeight 0)) (t : ℝ) : Fin (N + 1) → ℝ :=
  fun n ↦ ⟪f t, halfLineBasisLp hν hlam n.1⟫_ℝ

/-- Unapplied definitional expansion of `halfLineLoadVec`. -/
theorem halfLineLoadVec_def {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ)
    (f : ℝ → Lp ℝ 2 (laguerreWeight 0)) :
    halfLineLoadVec hν hlam N f = fun t n ↦ ⟪f t, halfLineBasisLp hν hlam n.1⟫_ℝ := by rfl

/-- Entrywise evaluation of `halfLineLoadVec`. -/
@[simp]
theorem halfLineLoadVec_apply {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ)
    (f : ℝ → Lp ℝ 2 (laguerreWeight 0)) (t : ℝ) (n : Fin (N + 1)) :
    halfLineLoadVec hν hlam N f t n = ⟪f t, halfLineBasisLp hν hlam n.1⟫_ℝ := by rfl

private lemma derivWithin_halfLineGalerkinCombo {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (N : ℕ) {c : ℝ → Fin (N + 1) → ℝ} (hc : ContDiffOn ℝ 1 c (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun τ ↦ halfLineGalerkinCombo hν hlam N (c τ)) (Ici 0) t =
      ∑ n : Fin (N + 1), derivWithin (fun τ ↦ c τ n) (Ici 0) t • halfLineBasisLp hν hlam n.1 := by
  have hdiff : DifferentiableOn ℝ c (Ici 0) := hc.differentiableOn (by decide)
  have hcoord : ∀ n : Fin (N + 1),
      HasDerivWithinAt (fun τ ↦ c τ n) (derivWithin (fun τ ↦ c τ n) (Ici 0) t) (Ici 0) t :=
    fun n ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ ℝ) n).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hdiff t ht).hasDerivWithinAt
      |>.differentiableWithinAt.hasDerivWithinAt)
  exact (HasDerivWithinAt.fun_sum fun n _ ↦
    (hcoord n).smul_const (halfLineBasisLp hν hlam n.1)).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- **Galerkin–ODE equivalence**: a $C^1([0, \infty); \mathbb{R}^{N+1})$ curve $c$ solves the weak
Galerkin scheme if and only if $\mathbf{M} c'(t) + \mathbf{A} c(t) = \mathbf{f}(t)$ on $[0, \infty)$
with $c(0) = c_0$. -/
theorem halfLineGalerkinSol_iff_matrixODE {μ ν lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hν : max 0 (μ - 1 / 2) < ν) (N : ℕ) (c₀ : Fin (N + 1) → ℝ)
    (f : ℝ → Lp ℝ 2 (laguerreWeight 0)) (c : ℝ → Fin (N + 1) → ℝ) :
    HalfLineGalerkinSol μ (lt_of_le_of_lt (le_max_left 0 _) hν) hlam N c₀ f c ↔
      ContDiffOn ℝ 1 c (Ici 0) ∧ c 0 = c₀ ∧ ∀ t ≥ 0,
        halfLineMassMatrix (lt_of_le_of_lt (le_max_left 0 _) hν) hlam N *ᵥ
            derivWithin c (Ici 0) t +
          halfLineStiffMatrix μ (lt_of_le_of_lt (le_max_left 0 _) hν) hlam N *ᵥ c t =
            halfLineLoadVec (lt_of_le_of_lt (le_max_left 0 _) hν) hlam N f t := by
  have hν0 : 0 < ν := lt_of_le_of_lt (le_max_left 0 _) hν
  rw [halfLineGalerkinSol_iff]; refine and_congr_right fun hc ↦ and_congr_right fun _ ↦ ?_
  have hdiff : DifferentiableOn ℝ c (Ici 0) := hc.differentiableOn (by decide)
  have hcoord : ∀ (t : ℝ), 0 ≤ t → ∀ n : Fin (N + 1),
      derivWithin (fun τ ↦ c τ n) (Ici 0) t = derivWithin c (Ici 0) t n := fun t ht n ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ ℝ)
      n).hasFDerivAt.comp_hasDerivWithinAt t (hdiff t ht).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ici 0 t ht)
  have hlhs_eq : ∀ t ≥ 0, ∀ m : Fin (N + 1),
      ⟪derivWithin (fun τ ↦ halfLineGalerkinCombo hν0 hlam N (c τ)) (Ici 0) t,
          halfLineBasisLp hν0 hlam m.1⟫_ℝ +
        halfLineBilinearForm μ lam (halfLineGalerkinCombo hν0 hlam N (c t))
          (halfLineBasisLp hν0 hlam m.1) =
      (halfLineMassMatrix hν0 hlam N *ᵥ derivWithin c (Ici 0) t +
        halfLineStiffMatrix μ hν0 hlam N *ᵥ c t) m := fun t ht m ↦ by
    rw [derivWithin_halfLineGalerkinCombo hν0 hlam N hc ht, sum_inner,
      halfLineBilinearForm_combo_left hμ0 hμ1 hlam hν]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, halfLineMassMatrix_apply,
      halfLineStiffMatrix_apply]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [inner_smul_left, starRingEnd_apply, star_trivial, hcoord t ht n, mul_comm]
    · exact Finset.sum_congr rfl fun n _ ↦ by ring
  refine ⟨fun h t ht ↦ funext fun m ↦ ?_, fun hode t ht v hv ↦ ?_⟩
  · rw [← hlhs_eq t ht m, halfLineLoadVec_apply]
    exact h t ht (halfLineBasisLp hν0 hlam m.1)
      (halfLineBasisLp_mem_subspace hν0 hlam (Nat.lt_succ_iff.mp m.2))
  · rw [halfLineBasisSubspace_def] at hv
    refine Submodule.span_induction ?_ (by simp) (fun v₁ v₂ _ _ hv₁ hv₂ ↦ ?_)
      (fun a v₁ _ hv₁ ↦ ?_) hv
    · rintro _ ⟨m, rfl⟩; rw [hlhs_eq t ht m]; exact congrFun (hode t ht) m
    · have hbl : halfLineBilinearForm μ lam (halfLineGalerkinCombo hν0 hlam N (c t)) (v₁ + v₂) =
          halfLineBilinearForm μ lam (halfLineGalerkinCombo hν0 hlam N (c t)) v₁ +
            halfLineBilinearForm μ lam (halfLineGalerkinCombo hν0 hlam N (c t)) v₂ := by
        simp only [halfLineBilinearForm_apply, map_add, inner_add_right, Complex.add_re]; ring
      rw [inner_add_right, inner_add_right, hbl]; linarith
    · have hbl : halfLineBilinearForm μ lam (halfLineGalerkinCombo hν0 hlam N (c t)) (a • v₁) =
          a * halfLineBilinearForm μ lam (halfLineGalerkinCombo hν0 hlam N (c t)) v₁ := by
        simp only [halfLineBilinearForm_apply, halfLineZeroExtLp_smul_real_eq, inner_smul_right,
          Complex.re_ofReal_mul]; ring
      rw [real_inner_smul_right, real_inner_smul_right, hbl, ← mul_add, hv₁]

private lemma exp_smul_add_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (K : E →L[ℝ] E) (t s : ℝ) :
    NormedSpace.exp (t • K) * NormedSpace.exp (s • K) = NormedSpace.exp ((t + s) • K) := by
  rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.exp_add_smul K t s]

/-- **Global well-posedness of the semi-discrete Galerkin ODE**: for $0 < \mu < 1$, $\lambda > 0$,
$\max(0, \mu - 1/2) < \nu$, $c_0 \in \mathbb{R}^{N+1}$, and continuous forcing
$f : [0, \infty) \to L^2(\mathbb{R}^+)$, there exists a unique global solution on $[0, \infty)$
given by the Duhamel matrix-exponential formula with $K = \mathbf{M}^{-1}\mathbf{A}$. -/
theorem existsUnique_halfLineGalerkinSol {μ ν lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hν : max 0 (μ - 1 / 2) < ν) (N : ℕ) (c₀ : Fin (N + 1) → ℝ)
    {f : ℝ → Lp ℝ 2 (laguerreWeight 0)} (hf : ContinuousOn f (Ici 0)) :
    let hν0 : 0 < ν := lt_of_le_of_lt (le_max_left 0 _) hν
    let M := halfLineMassMatrix hν0 hlam N
    let A := halfLineStiffMatrix μ hν0 hlam N
    let K : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
      (Matrix.toLin' (M⁻¹ * A)).toContinuousLinearMap
    let cSol : ℝ → Fin (N + 1) → ℝ := fun t ↦
      NormedSpace.exp ((-t) • K) c₀ +
        NormedSpace.exp ((-t) • K)
          (∫ s in (0 : ℝ)..t, NormedSpace.exp (s • K) (M⁻¹ *ᵥ halfLineLoadVec hν0 hlam N f s))
    HalfLineGalerkinSol μ hν0 hlam N c₀ f cSol ∧
      ∀ c, HalfLineGalerkinSol μ hν0 hlam N c₀ f c → ∀ t ≥ 0, c t = cSol t := by
  intro hν0 M A K cSol
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
    (halfLineMassMatrix_posDef hν0 hlam N).isUnit
  let rhs : ℝ → Fin (N + 1) → ℝ := fun s ↦ M⁻¹ *ᵥ halfLineLoadVec hν0 hlam N f s
  have hrhs_cont : ContinuousOn rhs (Ici 0) := continuousOn_pi.mpr fun i ↦ by
    change ContinuousOn (fun s ↦ ∑ j : Fin (N + 1),
      M⁻¹ i j * ⟪f s, halfLineBasisLp hν0 hlam j.1⟫_ℝ) (Ici 0)
    have hsum_on : ∀ t : Finset (Fin (N + 1)), ContinuousOn (fun s ↦
        ∑ j ∈ t, M⁻¹ i j * ⟪f s, halfLineBasisLp hν0 hlam j.1⟫_ℝ) (Ici 0) := fun t ↦ by
      induction t using Finset.induction with
      | empty => simpa only [Finset.sum_empty] using continuousOn_const
      | insert a u ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuousOn_const.mul (hf.inner continuousOn_const)).add ih
    exact hsum_on Finset.univ
  have hexp_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • K)) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const K s).continuousAt
  let I : ℝ → Fin (N + 1) → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • K) (rhs s)
  have hI_cont_g : ContinuousOn (fun s ↦ NormedSpace.exp (s • K) (rhs s)) (Ici 0) :=
    hexp_cont.continuousOn.clm_apply hrhs_cont
  have hI_deriv_within : ∀ t ≥ 0,
      HasDerivWithinAt I (NormedSpace.exp (t • K) (rhs t)) (Ici 0) t := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := 0) (s := Ici 0)
        (t := Ioi 0) (by simp)
        ((hI_cont_g.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioi 0)
        ((hI_cont_g 0 (le_refl 0)).mono Ioi_subset_Ici_self)
    · exact (intervalIntegral.integral_hasDerivAt_right
        ((hI_cont_g.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht_pos.le)
        ((hI_cont_g.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos)
        (hI_cont_g.continuousAt (Ici_mem_nhds ht_pos))).hasDerivWithinAt
  have hexp_neg_deriv : ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • K))
        (-(NormedSpace.exp ((-t) • K) * K)) t := fun t ↦ by
    rw [show (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • K)) =
      fun τ : ℝ ↦ NormedSpace.exp (τ • (-K)) by ext τ; rw [neg_smul, smul_neg]]
    simpa [neg_smul, smul_neg, mul_neg] using hasDerivAt_exp_smul_const (-K) t
  have hcSol_deriv : ∀ t ≥ 0, HasDerivWithinAt cSol (-K (cSol t) + rhs t) (Ici 0) t := fun t ht ↦ by
    have h1 : HasDerivWithinAt (fun τ ↦ NormedSpace.exp ((-τ) • K) c₀)
        (-(NormedSpace.exp ((-t) • K) (K c₀))) (Ici 0) t := by
      simpa [mul_apply_eq_comp, neg_apply] using
        ((hexp_neg_deriv t).hasDerivWithinAt (s := Ici 0)).clm_apply
          (hasDerivWithinAt_const t (Ici 0) c₀)
    have h2 : HasDerivWithinAt (fun τ ↦ NormedSpace.exp ((-τ) • K) (I τ))
        (-(NormedSpace.exp ((-t) • K) (K (I t))) +
          NormedSpace.exp ((-t) • K) (NormedSpace.exp (t • K) (rhs t))) (Ici 0) t := by
      simpa [mul_apply_eq_comp, neg_apply] using
        (hexp_neg_deriv t).hasDerivWithinAt.clm_apply (hI_deriv_within t ht)
    have hid : NormedSpace.exp ((-t) • K) (NormedSpace.exp (t • K) (rhs t)) = rhs t := by
      rw [← mul_apply_eq_comp, exp_smul_add_neg K (-t) t, neg_add_cancel, zero_smul,
        NormedSpace.exp_zero, one_apply_eq_self]
    refine (h1.add h2).congr_deriv ?_
    have hKcomm : K (NormedSpace.exp ((-t) • K) (c₀ + I t)) =
        NormedSpace.exp ((-t) • K) (K (c₀ + I t)) :=
      congrArg (fun T : _ →L[ℝ] _ ↦ T (c₀ + I t))
        ((Commute.refl K).smul_right (-t)).exp_right.eq
    rw [hid]; change -NormedSpace.exp ((-t) • K) (K c₀) +
        (-NormedSpace.exp ((-t) • K) (K (I t)) + rhs t) =
      -K (NormedSpace.exp ((-t) • K) c₀ + NormedSpace.exp ((-t) • K) (I t)) + rhs t
    rw [← map_add (NormedSpace.exp ((-t) • K)), hKcomm, map_add K, map_add (NormedSpace.exp _)]
    abel
  have hcSol_c1 : ContDiffOn ℝ 1 cSol (Ici 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht ↦ (hcSol_deriv t ht).differentiableWithinAt, ContinuousOn.congr
      ((K.continuous.comp_continuousOn fun t ht ↦ (hcSol_deriv t ht).continuousWithinAt).neg.add
        hrhs_cont) fun t ht ↦ (hcSol_deriv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)⟩
  have hK_eq : ∀ v : Fin (N + 1) → ℝ, K v = (M⁻¹ * A) *ᵥ v := fun v ↦ by
    simp [K, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  have hcSol_sol : HalfLineGalerkinSol μ hν0 hlam N c₀ f cSol := by
    rw [halfLineGalerkinSol_iff_matrixODE hμ0 hμ1 hlam hν]
    refine ⟨hcSol_c1, by simp [cSol, NormedSpace.exp_zero], fun t ht ↦ ?_⟩
    rw [(hcSol_deriv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht), Matrix.mulVec_add,
      Matrix.mulVec_neg, hK_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left M A hM_det,
      show M *ᵥ rhs t = halfLineLoadVec hν0 hlam N f t by
        simp only [rhs, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_det, Matrix.one_mulVec]]
    abel
  refine ⟨hcSol_sol, fun c hc t ht ↦ ?_⟩
  rw [halfLineGalerkinSol_iff_matrixODE hμ0 hμ1 hlam hν] at hc
  obtain ⟨hc_c1, hc0, hode⟩ := hc
  have hdiff_c : DifferentiableOn ℝ c (Ici 0) := hc_c1.differentiableOn (by decide)
  have hderiv_c : ∀ τ ≥ 0, HasDerivWithinAt c (-K (c τ) + rhs τ) (Ici 0) τ := fun τ hτ ↦ by
    have h1 := congrArg (fun v ↦ M⁻¹ *ᵥ v) (hode τ hτ)
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M hM_det, Matrix.one_mulVec] at h1
    have h_eq : derivWithin c (Ici 0) τ = -K (c τ) + rhs τ := by
      rw [eq_sub_of_add_eq h1, hK_eq, ← Matrix.mulVec_mulVec]; simp only [rhs]; abel
    rw [← h_eq]; exact (hdiff_c τ hτ).hasDerivWithinAt
  let φ : ℝ → Fin (N + 1) → ℝ := fun τ ↦ NormedSpace.exp (τ • K) (c τ - cSol τ)
  have hconst := constant_of_has_deriv_right_zero (f := φ)
    ((hexp_cont.continuousOn.clm_apply (hdiff_c.continuousOn.sub hcSol_c1.continuousOn)).mono
      Icc_subset_Ici_self)
    (fun τ ⟨hτ0, _⟩ ↦ by
      refine ((hasDerivAt_exp_smul_const K τ).hasDerivWithinAt.clm_apply
        (((hderiv_c τ hτ0).sub (hcSol_deriv τ hτ0)).mono (Ici_subset_Ici.mpr hτ0))).congr_deriv ?_
      change (NormedSpace.exp (τ • K) * K) (c τ - cSol τ) +
        NormedSpace.exp (τ • K) ((-K (c τ) + rhs τ) - (-K (cSol τ) + rhs τ)) = 0
      rw [mul_apply_eq_comp,
        show (-K (c τ) + rhs τ) - (-K (cSol τ) + rhs τ) = -K (c τ - cSol τ) by
          rw [map_sub]; abel,
        map_neg, add_neg_cancel])
    t ⟨ht, le_refl t⟩
  have hinv : NormedSpace.exp ((-t) • K) (φ t) = 0 := by
    rw [hconst, show φ 0 = 0 by simp [φ, hc0, cSol, NormedSpace.exp_zero],
      ContinuousLinearMap.map_zero]
  rw [show NormedSpace.exp ((-t) • K) (φ t) =
      (NormedSpace.exp ((-t) • K) * NormedSpace.exp (t • K)) (c t - cSol t) by
    simp [φ, mul_apply_eq_comp], exp_smul_add_neg K (-t) t, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero, one_apply_eq_self] at hinv
  exact sub_eq_zero.mp hinv

/-- **$L^2$ energy identity for the homogeneous semi-discrete Galerkin solution (`f = 0`)**:
$\frac{d}{dt}\|u_N(t)\|_{L^2(\mathbb{R}^+)}^2 = -2 a_\mu(u_N(t), u_N(t))$ for all $t \ge 0$. -/
theorem hasDerivWithinAt_norm_sq_halfLineGalerkinSol {μ ν lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hν : max 0 (μ - 1 / 2) < ν) (N : ℕ) (c₀ : Fin (N + 1) → ℝ)
    {c : ℝ → Fin (N + 1) → ℝ}
    (hc : HalfLineGalerkinSol μ (lt_of_le_of_lt (le_max_left 0 _) hν) hlam N c₀ 0 c)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ‖halfLineGalerkinCombo (lt_of_le_of_lt (le_max_left 0 _) hν)
        hlam N (c τ)‖ ^ 2)
      (-2 * halfLineBilinearForm μ lam
        (halfLineGalerkinCombo (lt_of_le_of_lt (le_max_left 0 _) hν) hlam N (c t))
        (halfLineGalerkinCombo (lt_of_le_of_lt (le_max_left 0 _) hν) hlam N (c t)))
      (Ici 0) t := by
  have _ := hμ0; have _ := hμ1; have _ := hν
  have hν0 : 0 < ν := lt_of_le_of_lt (le_max_left 0 _) hν
  obtain ⟨hc_c1, _, hweak⟩ := (halfLineGalerkinSol_iff μ hν0 hlam N c₀ 0 c).mp hc
  let u : ℝ → Lp ℝ 2 (laguerreWeight 0) := fun τ ↦ halfLineGalerkinCombo hν0 hlam N (c τ)
  have hdiff : DifferentiableOn ℝ c (Ici 0) := hc_c1.differentiableOn (by decide)
  have hu_deriv : HasDerivWithinAt u (derivWithin u (Ici 0) t) (Ici 0) t := by
    have hsum := HasDerivWithinAt.fun_sum (fun (n : Fin (N + 1)) (_ : n ∈ Finset.univ) ↦
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ ℝ)
        n).hasFDerivAt.comp_hasDerivWithinAt t
        (hdiff t ht).hasDerivWithinAt).differentiableWithinAt.hasDerivWithinAt).smul_const
        (halfLineBasisLp hν0 hlam n.1)))
    have hsum' : HasDerivWithinAt u
        (∑ n : Fin (N + 1), derivWithin (fun τ ↦ c τ n) (Ici 0) t • halfLineBasisLp hν0 hlam n.1)
        (Ici 0) t := hsum
    rwa [← derivWithin_halfLineGalerkinCombo hν0 hlam N hc_c1 ht] at hsum'
  have hw := hweak t ht (u t) (halfLineGalerkinCombo_mem hν0 hlam N (c t))
  simp only [Pi.zero_apply, inner_zero_left] at hw
  have hinner : ⟪u t, derivWithin u (Ici 0) t⟫_ℝ = -halfLineBilinearForm μ lam (u t) (u t) := by
    rw [real_inner_comm]; linarith
  simpa only [hinner, mul_neg, neg_mul] using hu_deriv.norm_sq

/-- **$L^2$ energy dissipation**: for the homogeneous semi-discrete Galerkin problem ($f = 0$),
the $L^2(\mathbb{R}^+)$ energy $t \mapsto \|u_N(t)\|_{L^2}^2$ is antitone on $[0, \infty)$. -/
theorem norm_halfLineGalerkinSol_antitone {μ ν lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hν : max 0 (μ - 1 / 2) < ν) (N : ℕ) (c₀ : Fin (N + 1) → ℝ)
    {c : ℝ → Fin (N + 1) → ℝ}
    (hc : HalfLineGalerkinSol μ (lt_of_le_of_lt (le_max_left 0 _) hν) hlam N c₀ 0 c) :
    AntitoneOn (fun t ↦ ‖halfLineGalerkinCombo (lt_of_le_of_lt (le_max_left 0 _) hν)
      hlam N (c t)‖ ^ 2) (Ici 0) := by
  have hν0 : 0 < ν := lt_of_le_of_lt (le_max_left 0 _) hν
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (f' := fun t ↦ -2 * halfLineBilinearForm μ lam
      (halfLineGalerkinCombo hν0 hlam N (c t)) (halfLineGalerkinCombo hν0 hlam N (c t)))
    (fun t ht ↦ (hasDerivWithinAt_norm_sq_halfLineGalerkinSol hμ0 hμ1 hlam hν N c₀ hc
      ht).continuousWithinAt)
    (fun t (ht : t ∈ interior (Ici 0)) ↦ by
      rw [interior_Ici] at ht
      exact (hasDerivWithinAt_norm_sq_halfLineGalerkinSol hμ0 hμ1 hlam hν N c₀ hc ht.le).mono
        (by rw [interior_Ici]; exact Ioi_subset_Ici_self))
    fun t _ ↦ by
      have hnn := (halfLineBilinearForm_accretive hμ0 hμ1 hlam
        ((mem_halfLineTemperedHSubmodule_iff μ lam _).mp
          (halfLineBasisSubspace_le_H hμ0 hμ1 hlam hν N
            (halfLineGalerkinCombo_mem hν0 hlam N (c t))))).1
      linarith

end GalerkinSchemeAndODE

section Benchmark43i

/-- Analytical benchmark solution $u(x, t) = x e^{-\lambda x} \cos t$. -/
def benchmarkHalfLineU (lam t x : ℝ) : ℝ :=
  x * Real.exp (-lam * x) * Real.cos t

/-- Unapplied definitional expansion of `benchmarkHalfLineU`. -/
theorem benchmarkHalfLineU_def (lam t : ℝ) :
    benchmarkHalfLineU lam t = fun x ↦ x * Real.exp (-lam * x) * Real.cos t := by rfl

/-- Pointwise evaluation of `benchmarkHalfLineU`. -/
@[simp]
theorem benchmarkHalfLineU_apply (lam t x : ℝ) :
    benchmarkHalfLineU lam t x = x * Real.exp (-lam * x) * Real.cos t := by rfl

/-- Analytical benchmark source term
$f(x, t) = -x e^{-\lambda x} \sin t + (\frac{\Gamma(2)}{\Gamma(2-\mu)} x^{1-\mu} - \lambda^\mu x)
e^{-\lambda x} \cos t$. -/
def benchmarkHalfLineF (μ lam t x : ℝ) : ℝ :=
  -x * Real.exp (-lam * x) * Real.sin t +
    (Real.Gamma 2 / Real.Gamma (2 - μ) * x ^ (1 - μ) - lam ^ μ * x) *
      Real.exp (-lam * x) * Real.cos t

/-- Unapplied definitional expansion of `benchmarkHalfLineF`. -/
theorem benchmarkHalfLineF_def (μ lam t : ℝ) :
    benchmarkHalfLineF μ lam t = fun x ↦
      -x * Real.exp (-lam * x) * Real.sin t +
        (Real.Gamma 2 / Real.Gamma (2 - μ) * x ^ (1 - μ) - lam ^ μ * x) *
          Real.exp (-lam * x) * Real.cos t := by rfl

/-- Pointwise evaluation of `benchmarkHalfLineF`. -/
@[simp]
theorem benchmarkHalfLineF_apply (μ lam t x : ℝ) :
    benchmarkHalfLineF μ lam t x =
      -x * Real.exp (-lam * x) * Real.sin t +
        (Real.Gamma 2 / Real.Gamma (2 - μ) * x ^ (1 - μ) - lam ^ μ * x) *
          Real.exp (-lam * x) * Real.cos t := by rfl

/-- Exact analytical verification of the half-line benchmark: for $0 < \mu < 1$, $\lambda > 0$,
$t \in \mathbb{R}$, and $x > 0$, $u(x, t) = x e^{-\lambda x} \cos t$ solves the half-line TFDE
with source `benchmarkHalfLineF μ lam` and satisfies homogeneous boundary conditions at $0$ and
$\infty$. -/
theorem benchmarkHalfLineU_solves_halfLineTFDE {μ lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (t : ℝ) :
    (∀ x > 0,
      deriv (fun τ ↦ benchmarkHalfLineU lam τ x) t +
        temperedDerivLeft 1 μ lam 0 (benchmarkHalfLineU lam t) x -
        lam ^ μ * benchmarkHalfLineU lam t x =
      benchmarkHalfLineF μ lam t x) ∧
      benchmarkHalfLineU lam t 0 = 0 ∧
      Tendsto (benchmarkHalfLineU lam t) atTop (𝓝 0) := by
  have _ := hμ0
  have hu_eq : benchmarkHalfLineU lam t = (Real.cos t) • genLaguerreFun (-1) lam 0 := by
    ext x
    rw [benchmarkHalfLineU_apply, Pi.smul_apply, smul_eq_mul,
      genLaguerreFun_neg_eq_rpow_mul zero_le_one, genLaguerreFun_of_nonneg zero_le_one,
      Real.rpow_one, Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one]; ring
  refine ⟨fun x hx ↦ ?_, by simp, ?_⟩
  · have hdt : deriv (fun τ ↦ benchmarkHalfLineU lam τ x) t =
        -x * Real.exp (-lam * x) * Real.sin t := by
      rw [show (fun τ ↦ benchmarkHalfLineU lam τ x) =
          fun τ ↦ (x * Real.exp (-lam * x)) * Real.cos τ by ext τ; simp,
        ((Real.hasDerivAt_cos t).const_mul _).deriv]; ring
    have hdl : temperedDerivLeft 1 μ lam 0 (benchmarkHalfLineU lam t) x =
        Real.cos t * (Real.Gamma 2 / Real.Gamma (2 - μ) * x ^ (1 - μ) * Real.exp (-lam * x)) := by
      rw [hu_eq, temperedDerivLeft_smul, smul_eq_mul,
        temperedDerivLeft_genLaguerreFun_rpow 1 (by exact_mod_cast hμ1) zero_le_one (by linarith)
          hlam 0 hx,
        hnab_def, Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one]; norm_num
    rw [hdt, hdl, benchmarkHalfLineU_apply, benchmarkHalfLineF_apply]; ring
  · simpa [zero_mul] using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 lam hlam).mul_const
      (Real.cos t)).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; simp [Real.rpow_one])

end Benchmark43i

end Papers.arxiv_1703_04942
