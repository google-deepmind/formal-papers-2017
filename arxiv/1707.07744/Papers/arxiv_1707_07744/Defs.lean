module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Zhang, "Quantitative unique
   continuation for the heat equation with Coulomb potentials", arXiv:1707.07744v1,
   https://arxiv.org/abs/1707.07744. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PDE.DirichletInhomogeneousHeat
public import PaperLib.Analysis.PDE.PerturbedDirichletHeat
public import PaperLib.Analysis.PDE.PerturbedHeatSmoothing
public import PaperLib.Analysis.Sobolev.ImprovedHardy
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Definitions, Coulomb Heat Solutions, Backward Caloric Weights, and Frequency Functional

Core problem setup for Can Zhang's *Quantitative unique continuation for the heat equation with
Coulomb potentials* (`arXiv:1707.07744v1`) on canonical `TauCeti.W1p0` and `Lp` carriers in
`EuclideanSpace ℝ (Fin n)` (`3 ≤ n`):

* **Coulomb potential operator and Hardy constant** (`hardyMuStar`, `coulombPotentialOp`,
  `coulombAlpha`): the critical Hardy constant $\mu^* = (n - 2)^2 / 4$, the bounded symmetric
  operator $u \mapsto \frac{k}{|x|} u : W_0^{1,2}(\Omega) \to L^2(\Omega)$ with KLMN relative form
  bounds, and Theorem 1's Hölder exponent $\alpha(r)$.
* **Solution predicates** (`IsInhomogeneousHeatSolution`, `IsCoulombHeatSolutionOn`,
  `IsCoulombHeatSolution`): variational weak solutions to (1.1) and (2.1), existence, uniqueness,
  exponential growth bounds, instantaneous $C^1((0, T]; W_0^{1,2}(\Omega))$ smoothing, and
  backward uniqueness.
* **Backward caloric weight and frequency functionals** (`backwardCaloric`, `backwardCaloricAt`,
  `weightedEnergy`, `weightedDirichlet`, `weightedFrequency`): heat equation
  $(\partial_t + \Delta) G_{\lambda, x_0} = 0$, uniform time Taylor bounds on bounded domains, and
  positivity/continuity of $H_\lambda$, $I_\lambda$, $N_\lambda$.
* **Intended-domain witness** (`exists_nontrivial_coulombHeatSolution_ball3`): explicit nonzero
  Coulomb heat solution on $B_2(0) \subset \mathbb{R}^3$.
-/

public section

noncomputable section

namespace Papers.arxiv_1707_07744

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Hardy Constant, Coulomb Potential Operator, and Exponent `α(r)` -/

section CoulombOperator

/-- The critical Hardy constant `μ* = (n - 2)^2 / 4` in dimension `n ≥ 3`. -/
def hardyMuStar (n : ℕ) : ℝ :=
  MeasureTheory.hardyConstant n

/-- Definitional unfolding of `hardyMuStar`. -/
theorem hardyMuStar_def (n : ℕ) : hardyMuStar n = ((n : ℝ) - 2) ^ 2 / 4 := by
  rw [hardyMuStar, MeasureTheory.hardyConstant_apply]

/-- Closed-form formula for `hardyMuStar`. -/
@[simp]
theorem hardyMuStar_apply (n : ℕ) : hardyMuStar n = ((n : ℝ) - 2) ^ 2 / 4 :=
  hardyMuStar_def n

/-- Positivity of `hardyMuStar` for `3 ≤ n`. -/
theorem hardyMuStar_pos {n : ℕ} (hn : 3 ≤ n) : 0 < hardyMuStar n :=
  MeasureTheory.hardyConstant_pos hn

private lemma finrank_ge_three {n : ℕ} (hn : 3 ≤ n) :
    3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
  simpa [finrank_euclideanSpace_fin] using hn

/-- The bounded linear Coulomb multiplication operator `u ↦ (k / ‖x‖) u` from `W^{1,2}_0(Ω)`
to `L²(Ω)` for `n ≥ 3`. -/
def coulombPotentialOp {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℝ) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  k • MeasureTheory.inverseRadiusMulL (finrank_ge_three hn) Ω 0

/-- Definitional unfolding of `coulombPotentialOp`. -/
theorem coulombPotentialOp_def {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℝ)
    (hdim : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :
    coulombPotentialOp hn Ω k =
      k • MeasureTheory.inverseRadiusMulL hdim Ω 0 := by
  rw [coulombPotentialOp]

/-- Pointwise evaluation of `coulombPotentialOp` on `w : W^{1,2}_0(Ω)`. -/
@[simp]
theorem coulombPotentialOp_apply {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℝ)
    (hdim : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) (w : TauCeti.W1p0 volume Ω 2) :
    coulombPotentialOp hn Ω k w =
      k • MeasureTheory.inverseRadiusMulL hdim Ω 0 w := by
  rw [coulombPotentialOp_def hn Ω k hdim, smul_apply]

/-- Almost-everywhere evaluation of `coulombPotentialOp hn Ω k w`. -/
theorem coeFn_coulombPotentialOp_ae {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℝ) (w : TauCeti.W1p0 volume Ω 2) :
    coulombPotentialOp hn Ω k w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ k / ‖x‖ * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x := by
  have hdim := finrank_ge_three hn
  filter_upwards [Lp.coeFn_smul k (MeasureTheory.inverseRadiusMulL hdim Ω 0 w),
    MeasureTheory.coeFn_inverseRadiusMulL hdim Ω 0 w] with x hsmul hinv
  change (k • MeasureTheory.inverseRadiusMulL hdim Ω 0 w) x = _
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hinv, sub_zero]
  ring

/-- `L²`-symmetry of `coulombPotentialOp hn Ω k`. -/
theorem inner_coulombPotentialOp_symm {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℝ) (v w : TauCeti.W1p0 volume Ω 2) :
    ⟪coulombPotentialOp hn Ω k v, TauCeti.W1p0.valueL w⟫_ℝ =
      ⟪TauCeti.W1p0.valueL v, coulombPotentialOp hn Ω k w⟫_ℝ := by
  have hdim := finrank_ge_three hn
  simp only [coulombPotentialOp_apply hn Ω k hdim, real_inner_smul_left,
    real_inner_smul_right, MeasureTheory.inner_inverseRadiusMulL_symm]

/-- KLMN relative form bound for `coulombPotentialOp hn Ω k` at any relative weight `θ > 0`. -/
theorem inner_coulombPotentialOp_le {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (w : TauCeti.W1p0 volume Ω 2) :
    |⟪coulombPotentialOp hn Ω k w, TauCeti.W1p0.valueL w⟫_ℝ| ≤
      θ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
        (k ^ 2 / (4 * θ * hardyMuStar n)) * ‖TauCeti.W1p0.valueL w‖ ^ 2 := by
  have hdim := finrank_ge_three hn
  have h := MeasureTheory.inner_smul_inverseRadiusMulL_le hdim Ω 0 (k := k) hθ w
  simpa only [coulombPotentialOp_apply hn Ω k hdim, real_inner_smul_left,
    finrank_euclideanSpace_fin, hardyMuStar] using h

/-- `L²` norm bound `‖(k / ‖x‖) w‖² ≤ (k² / μ*) ‖∇w‖²`. -/
theorem norm_coulombPotentialOp_sq_le {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℝ) (w : TauCeti.W1p0 volume Ω 2) :
    ‖coulombPotentialOp hn Ω k w‖ ^ 2 ≤
      (k ^ 2 / hardyMuStar n) *
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
  have hdim := finrank_ge_three hn
  have hnorm : ‖coulombPotentialOp hn Ω k w‖ ^ 2 =
      k ^ 2 * ‖MeasureTheory.inverseRadiusMulL hdim Ω 0 w‖ ^ 2 := by
    rw [coulombPotentialOp_apply hn Ω k hdim, norm_smul]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  have h := MeasureTheory.norm_inverseRadiusMulL_sq_le hdim Ω 0 w
  have hhc : MeasureTheory.hardyConstant (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) =
      hardyMuStar n := by
    rw [hardyMuStar, finrank_euclideanSpace_fin]
  rw [hhc] at h
  rw [hnorm]
  calc k ^ 2 * ‖MeasureTheory.inverseRadiusMulL hdim Ω 0 w‖ ^ 2
      ≤ k ^ 2 * ((hardyMuStar n)⁻¹ *
          ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg k)
    _ = (k ^ 2 / hardyMuStar n) *
          ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
        rw [div_eq_mul_inv]; ring

/-- Explicit Hölder interpolation exponent `α(r)` from Theorem 1. -/
def coulombAlpha (n : ℕ) (RΩ k r : ℝ) : ℝ :=
  1 / (1 + (32 * RΩ ^ 2 / r ^ 2) * Real.exp (k ^ 2 / hardyMuStar n))

/-- Definitional unfolding of `coulombAlpha`. -/
@[simp]
theorem coulombAlpha_apply (n : ℕ) (RΩ k r : ℝ) :
    coulombAlpha n RΩ k r =
      1 / (1 + (32 * RΩ ^ 2 / r ^ 2) * Real.exp (k ^ 2 / hardyMuStar n)) := by
  rw [coulombAlpha]

/-- For `0 < RΩ` and `0 < r`, `coulombAlpha n RΩ k r ∈ (0, 1)`. -/
theorem coulombAlpha_mem_Ioo (n : ℕ) {RΩ r : ℝ} (hRΩ : 0 < RΩ) (hr : 0 < r)
    (k : ℝ) :
    coulombAlpha n RΩ k r ∈ Ioo (0 : ℝ) 1 := by
  have hpos : 0 < (32 * RΩ ^ 2 / r ^ 2) * Real.exp (k ^ 2 / hardyMuStar n) := by positivity
  rw [coulombAlpha_apply]
  exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

end CoulombOperator

/-! ### Weak Solutions to Equations (2.1) and (1.1) -/

section Solutions

/-- Variational weak solution predicate for the inhomogeneous Dirichlet heat equation (2.1)
`\partial_t u - \Delta u = f` on `Ω × (0, T)`. -/
def IsInhomogeneousHeatSolution {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) : Prop :=
  MeasureTheory.IsWeakDirichletHeatEvolution Ω T f u

/-- Definitional equality for `IsInhomogeneousHeatSolution`. -/
theorem isInhomogeneousHeatSolution_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    IsInhomogeneousHeatSolution Ω T f u = MeasureTheory.IsWeakDirichletHeatEvolution Ω T f u := by
  rw [IsInhomogeneousHeatSolution]

/-- Characterization of `IsInhomogeneousHeatSolution`. -/
@[simp]
theorem isInhomogeneousHeatSolution_iff {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    IsInhomogeneousHeatSolution Ω T f u ↔ MeasureTheory.IsWeakDirichletHeatEvolution Ω T f u := by
  rw [IsInhomogeneousHeatSolution]

/-- Finite-horizon variational weak solution predicate for the Coulomb heat equation (1.1)
`\partial_t u - \Delta u - (k / |x|) u = 0` on `Ω × (0, T)`. -/
def IsCoulombHeatSolutionOn {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k T : ℝ)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) : Prop :=
  MeasureTheory.IsPerturbedDirichletHeatOn Ω (coulombPotentialOp hn Ω k) T u

/-- Definitional equality for `IsCoulombHeatSolutionOn`. -/
theorem isCoulombHeatSolutionOn_def {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k T : ℝ)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    IsCoulombHeatSolutionOn hn Ω k T u =
      MeasureTheory.IsPerturbedDirichletHeatOn Ω (coulombPotentialOp hn Ω k) T u := by
  rw [IsCoulombHeatSolutionOn]

/-- Characterization of `IsCoulombHeatSolutionOn`. -/
@[simp]
theorem isCoulombHeatSolutionOn_iff {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k T : ℝ)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    IsCoulombHeatSolutionOn hn Ω k T u ↔
      MeasureTheory.IsPerturbedDirichletHeatOn Ω (coulombPotentialOp hn Ω k) T u := by
  rw [IsCoulombHeatSolutionOn]

/-- Global variational weak solution predicate for the Coulomb heat equation (1.1)
`\partial_t u - \Delta u - (k / |x|) u = 0` on `Ω × (0, ∞)`. -/
def IsCoulombHeatSolution {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℝ)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) : Prop :=
  MeasureTheory.IsPerturbedDirichletHeat Ω (coulombPotentialOp hn Ω k) u

/-- Definitional equality for `IsCoulombHeatSolution`. -/
theorem isCoulombHeatSolution_def {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℝ)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    IsCoulombHeatSolution hn Ω k u =
      MeasureTheory.IsPerturbedDirichletHeat Ω (coulombPotentialOp hn Ω k) u := by
  rw [IsCoulombHeatSolution]

/-- Characterization of `IsCoulombHeatSolution`. -/
@[simp]
theorem isCoulombHeatSolution_iff {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℝ)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    IsCoulombHeatSolution hn Ω k u ↔
      MeasureTheory.IsPerturbedDirichletHeat Ω (coulombPotentialOp hn Ω k) u := by
  rw [IsCoulombHeatSolution]

/-- Restriction of a global Coulomb heat solution to `(0, T)`. -/
theorem IsCoulombHeatSolution.on {n : ℕ} {hn : 3 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {k : ℝ}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolution hn Ω k u) {T : ℝ} (hT : 0 < T) :
    IsCoulombHeatSolutionOn hn Ω k T u :=
  (isCoulombHeatSolutionOn_iff hn Ω k T u).2
    (MeasureTheory.IsPerturbedDirichletHeat.on ((isCoulombHeatSolution_iff hn Ω k u).1 hu) hT)

/-- Time translation of a finite-horizon Coulomb heat solution. -/
theorem IsCoulombHeatSolutionOn.shift_time {n : ℕ} {hn : 3 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {k T t₀ : ℝ}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) (ht₀0 : 0 ≤ t₀) (ht₀T : t₀ < T) :
    IsCoulombHeatSolutionOn hn Ω k (T - t₀) (fun s ↦ u (t₀ + s)) :=
  (isCoulombHeatSolutionOn_iff hn Ω k (T - t₀) (fun s ↦ u (t₀ + s))).2
    (MeasureTheory.IsPerturbedDirichletHeatOn.shift_time
      ((isCoulombHeatSolutionOn_iff hn Ω k T u).1 hu) ht₀0 ht₀T)

/-- Time translation of a global Coulomb heat solution. -/
theorem IsCoulombHeatSolution.shift_time {n : ℕ} {hn : 3 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {k t₀ : ℝ}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolution hn Ω k u) (ht₀ : 0 ≤ t₀) :
    IsCoulombHeatSolution hn Ω k (fun s ↦ u (t₀ + s)) :=
  (isCoulombHeatSolution_iff hn Ω k (fun s ↦ u (t₀ + s))).2
    (MeasureTheory.IsPerturbedDirichletHeat.shift_time
      ((isCoulombHeatSolution_iff hn Ω k u).1 hu) ht₀)

/-- Global existence for the Coulomb heat equation (1.1) on any bounded open set `Ω ⊂ ℝⁿ`
(`n ≥ 3`) for every initial value `u₀ ∈ L²(Ω)`. -/
theorem exists_isCoulombHeatSolution {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℝ) (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      IsCoulombHeatSolution hn Ω k u ∧ u 0 = u₀ := by
  have hμ : 0 < hardyMuStar n := hardyMuStar_pos hn
  have hret := MeasureTheory.exists_isPerturbedDirichletHeat hΩ
    (inner_coulombPotentialOp_symm hn Ω k) (θ := 1 / 2)
    (C₀ := k ^ 2 / (2 * hardyMuStar n)) (by norm_num) (by positivity)
    (fun w ↦ by
      have h := inner_coulombPotentialOp_le hn Ω k (θ := 1 / 2) (by norm_num) w
      rwa [show 4 * (1 / 2 : ℝ) * hardyMuStar n = 2 * hardyMuStar n by ring] at h)
    u₀
  rcases hret with ⟨u, hu, hu0⟩
  exact ⟨u, (isCoulombHeatSolution_iff hn Ω k u).2 hu, hu0⟩

/-- Uniqueness on `[0, T]` for Equation (1.1) from initial data. -/
theorem eqOn_of_isCoulombHeatSolutionOn {n : ℕ} {hn : 3 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {k T : ℝ}
    {u₁ u₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (h₁ : IsCoulombHeatSolutionOn hn Ω k T u₁)
    (h₂ : IsCoulombHeatSolutionOn hn Ω k T u₂) (h₀ : u₁ 0 = u₂ 0) :
    EqOn u₁ u₂ (Icc 0 T) := by
  have hμ : 0 < hardyMuStar n := hardyMuStar_pos hn
  exact MeasureTheory.eqOn_of_isPerturbedDirichletHeatOn
    ((isCoulombHeatSolutionOn_iff hn Ω k T u₁).1 h₁)
    ((isCoulombHeatSolutionOn_iff hn Ω k T u₂).1 h₂) (θ := 1 / 2)
    (C₀ := k ^ 2 / (2 * hardyMuStar n)) (by norm_num) (by positivity)
    (fun w ↦ by
      have h := inner_coulombPotentialOp_le hn Ω k (θ := 1 / 2) (by norm_num) w
      rwa [show 4 * (1 / 2 : ℝ) * hardyMuStar n = 2 * hardyMuStar n by ring] at h)
    h₀

/-- Global uniqueness for Equation (1.1) from initial data. -/
theorem eqOn_of_isCoulombHeatSolution {n : ℕ} {hn : 3 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {k : ℝ}
    {u₁ u₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (h₁ : IsCoulombHeatSolution hn Ω k u₁) (h₂ : IsCoulombHeatSolution hn Ω k u₂)
    (h₀ : u₁ 0 = u₂ 0) :
    ∀ t : ℝ, 0 ≤ t → u₁ t = u₂ t :=
  fun t ht ↦ eqOn_of_isCoulombHeatSolutionOn (h₁.on (by positivity : 0 < max t 1))
    (h₂.on (by positivity : 0 < max t 1)) h₀ ⟨ht, le_max_left t 1⟩

/-- Standard forward `L²` energy estimate `‖u(t)‖² ≤ exp((k² / μ*) (t - s)) ‖u(s)‖²` for
`0 ≤ s ≤ t ≤ T`. -/
theorem norm_sq_le_exp_mul_of_isCoulombHeatSolutionOn {n : ℕ} {hn : 3 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {k T : ℝ}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖u t‖ ^ 2 ≤ Real.exp (k ^ 2 / hardyMuStar n * (t - s)) * ‖u s‖ ^ 2 := by
  have hμ : 0 < hardyMuStar n := hardyMuStar_pos hn
  have h := MeasureTheory.norm_sq_le_exp_mul_of_isPerturbedDirichletHeatOn
    ((isCoulombHeatSolutionOn_iff hn Ω k T u).1 hu) (θ := 1 / 2)
    (C₀ := k ^ 2 / (2 * hardyMuStar n)) (by norm_num) (by positivity)
    (fun w ↦ by
      have hb := inner_coulombPotentialOp_le hn Ω k (θ := 1 / 2) (by norm_num) w
      rwa [show 4 * (1 / 2 : ℝ) * hardyMuStar n = 2 * hardyMuStar n by ring] at hb)
    hs hst ht
  rwa [show 2 * (k ^ 2 / (2 * hardyMuStar n)) = k ^ 2 / hardyMuStar n by ring] at h

/-- Instantaneous `C¹((0, T]; W^{1,2}_0(Ω))` smoothing, pointwise weak PDE, energy and gradient
bounds, and backward uniqueness for any solution of Equation (1.1) on bounded `Ω`. -/
theorem isCoulombHeatSolutionOn_smoothing_and_bounds {n : ℕ} {hn : 3 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {k T : ℝ}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) :
    ∃ uV' : ℝ → TauCeti.W1p0 volume Ω 2,
      (∀ t ∈ Ioc 0 T, TauCeti.W1p0.valueL (MeasureTheory.dirichletHeatLift Ω u t) = u t) ∧
      ContinuousOn (MeasureTheory.dirichletHeatLift Ω u) (Ioc 0 T) ∧
      ContinuousOn uV' (Ioc 0 T) ∧
      (∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (MeasureTheory.dirichletHeatLift Ω u) (uV' t) (Ioc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt (MeasureTheory.dirichletHeatLift Ω u) (uV' t) t) ∧
      (∀ t ∈ Ioc 0 T, ∀ v : TauCeti.W1p0 volume Ω 2,
        ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
          ⟪TauCeti.W1p.gradient (MeasureTheory.dirichletHeatLift Ω u t : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
          ⟪coulombPotentialOp hn Ω k (MeasureTheory.dirichletHeatLift Ω u t),
            TauCeti.W1p0.valueL v⟫_ℝ) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        ‖u t‖ ^ 2 ≤ Real.exp (k ^ 2 / hardyMuStar n * (t - s)) * ‖u s‖ ^ 2) ∧
      (∀ t ∈ Ioc 0 T,
        ‖TauCeti.W1p.gradient
            (MeasureTheory.dirichletHeatLift Ω u t : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
          2 * (1 + t⁻¹) * Real.exp (k ^ 2 / hardyMuStar n * t) * ‖u 0‖ ^ 2) ∧
      (u T = 0 → ∀ t ∈ Icc 0 T, u t = 0) := by
  have hμ : 0 < hardyMuStar n := hardyMuStar_pos hn
  have hC1 : 4 * (1 / 2 : ℝ) * hardyMuStar n = 2 * hardyMuStar n := by ring
  have hC2 : 2 * (k ^ 2 / (2 * hardyMuStar n)) = k ^ 2 / hardyMuStar n := by ring
  have hth : (1 : ℝ) / (1 - (1 / 2 : ℝ)) = 2 := by norm_num
  have hbound : ∀ w : TauCeti.W1p0 volume Ω 2,
      |⟪coulombPotentialOp hn Ω k w, TauCeti.W1p0.valueL w⟫_ℝ| ≤
        (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          (k ^ 2 / (2 * hardyMuStar n)) * ‖TauCeti.W1p0.valueL w‖ ^ 2 := fun w ↦ by
    have h := inner_coulombPotentialOp_le hn Ω k (θ := 1 / 2) (by norm_num) w
    rw [hC1] at h
    exact h
  have h_all := MeasureTheory.isPerturbedDirichletHeatOn_smoothing_and_bounds hΩ
    (inner_coulombPotentialOp_symm hn Ω k) (θ := 1 / 2)
    (C₀ := k ^ 2 / (2 * hardyMuStar n)) (by norm_num) (by positivity) hbound
    ((isCoulombHeatSolutionOn_iff hn Ω k T u).1 hu)
  rcases h_all with ⟨uV', hval, hcont, hcont', hdw, hd, hpde, he, hg, hb⟩
  refine ⟨uV', hval, hcont, hcont', hdw, hd, hpde, ?_, ?_, hb⟩
  · intro s t hs hst ht
    have hes := he s t hs hst ht
    rw [hC2] at hes
    exact hes
  · intro t ht
    have hgt := hg t ht
    rw [div_eq_mul_inv, show (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) by norm_num, hC2] at hgt
    simpa only [mul_comm, mul_assoc, mul_left_comm] using hgt

/-- Backward uniqueness for Equation (1.1): if `u 0 ≠ 0`, then `u t ≠ 0` for every `t ∈ [0, T]`. -/
theorem ne_zero_of_isCoulombHeatSolutionOn_initial_ne_zero {n : ℕ} {hn : 3 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {k T : ℝ}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) (hu0 : u 0 ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t ≠ 0 := by
  intro hut
  have hT : 0 < T := ((MeasureTheory.isWeakDirichletHeatEvolution_iff Ω T _ u).1
    ((MeasureTheory.isPerturbedDirichletHeatOn_iff Ω _ T u).1
      ((isCoulombHeatSolutionOn_iff hn Ω k T u).1 hu))).1
  have hle := norm_sq_le_exp_mul_of_isCoulombHeatSolutionOn hu ht.1 ht.2 le_rfl
  rw [hut, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
  have huT : u T = 0 := by
    have hz : ‖u T‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    simpa [sq_eq_zero_iff, norm_eq_zero] using hz
  obtain ⟨_, _, _, _, _, _, _, _, _, hback⟩ := isCoulombHeatSolutionOn_smoothing_and_bounds hΩ hu
  exact hu0 (hback huT 0 ⟨le_rfl, hT.le⟩)

end Solutions

/-! ### Backward Caloric Weight and Weighted Frequency Functionals -/

section BackwardCaloric

/-- The backward caloric kernel `G_λ(x, t) = (T - t + λ)^{-n/2} exp(-‖x‖² / (4 (T - t + λ)))`. -/
def backwardCaloric (n : ℕ) (T lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (T - t + lam) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * (T - t + lam)))

/-- Shifted backward caloric kernel `G_{λ, x₀}(x, t) = G_λ(x - x₀, t)`. -/
def backwardCaloricAt (n : ℕ) (T lam : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  backwardCaloric n T lam (x - x₀) t

/-- Closed-form unfolding of `backwardCaloricAt`. -/
@[simp]
theorem backwardCaloricAt_apply (n : ℕ) (T lam : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    backwardCaloricAt n T lam x₀ x t =
      (T - t + lam) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T - t + lam))) := by
  rw [backwardCaloricAt, backwardCaloric]

/-- Strict positivity of `backwardCaloricAt` whenever `0 < T - t + lam`. -/
theorem backwardCaloricAt_pos {n : ℕ} {T lam t : ℝ} (hs : 0 < T - t + lam)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    0 < backwardCaloricAt n T lam x₀ x t := by
  rw [backwardCaloricAt_apply]
  exact mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _)

/-- Upper bound `backwardCaloricAt ≤ (T - t + lam)^{-n/2}`. -/
theorem backwardCaloricAt_le {n : ℕ} {T lam t : ℝ} (hs : 0 < T - t + lam)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    backwardCaloricAt n T lam x₀ x t ≤ (T - t + lam) ^ (-(n : ℝ) / 2) := by
  rw [backwardCaloricAt_apply]
  have hexp : Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T - t + lam))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  exact mul_le_of_le_one_right (Real.rpow_nonneg hs.le _) hexp

/-- Time derivative of `backwardCaloricAt n T lam x₀ x`. -/
theorem hasDerivAt_backwardCaloricAt {n : ℕ} {T lam t : ℝ} (hs : 0 < T - t + lam)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun τ ↦ backwardCaloricAt n T lam x₀ x τ)
      (((n : ℝ) / (2 * (T - t + lam)) - ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)) *
        backwardCaloricAt n T lam x₀ x t) t := by
  have hs_ne : T - t + lam ≠ 0 := hs.ne'
  have hs_deriv : HasDerivAt (fun τ : ℝ ↦ T - τ + lam) (-1) t := by
    simpa using ((hasDerivAt_id t).const_sub T).add_const lam
  have hpow : HasDerivAt (fun τ ↦ (T - τ + lam) ^ (-(n : ℝ) / 2))
      ((-(n : ℝ) / 2) * (T - t + lam) ^ (-(n : ℝ) / 2 - 1) * (-1)) t :=
    (hs_deriv.rpow_const (p := -(n : ℝ) / 2) (Or.inl hs_ne)).congr_deriv (by ring)
  have harg : HasDerivAt (fun τ ↦ -‖x - x₀‖ ^ 2 / (4 * (T - τ + lam)))
      (-‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)) t := by
    have hinv : HasDerivAt (fun τ ↦ (T - τ + lam)⁻¹) (-(-1) / (T - t + lam) ^ 2) t :=
      hs_deriv.inv hs_ne
    have hm := hinv.const_mul (-‖x - x₀‖ ^ 2 / 4)
    refine (hm.congr_of_eventuallyEq (.of_forall fun τ ↦ by
      dsimp only; rw [div_eq_mul_inv, mul_inv]; ring)).congr_deriv ?_
    field_simp [hs_ne]
  have hexp := harg.exp
  have hmul := hpow.mul hexp
  have hpow_eq : (T - t + lam) ^ (-(n : ℝ) / 2 - 1) =
      (T - t + lam) ^ (-(n : ℝ) / 2) / (T - t + lam) := by
    rw [Real.rpow_sub hs, Real.rpow_one]
  refine hmul.congr_of_eventuallyEq (.of_forall fun τ ↦ by
    rw [Pi.mul_apply, ← backwardCaloricAt_apply]) |>.congr_deriv ?_
  rw [hpow_eq, backwardCaloricAt_apply]
  field_simp [hs_ne]
  ring

/-- Spatial gradient of `backwardCaloricAt n T lam x₀ · t`. -/
theorem hasGradientAt_backwardCaloricAt {n : ℕ} {T lam t : ℝ} (hs : 0 < T - t + lam)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ backwardCaloricAt n T lam x₀ y t)
      ((-(1 / (2 * (T - t + lam))) * backwardCaloricAt n T lam x₀ x t) • (x - x₀)) x := by
  let q : ℝ → ℝ := fun r ↦ (T - t + lam) ^ (-(n : ℝ) / 2) * Real.exp (-r / (4 * (T - t + lam)))
  have hq : HasDerivAt q (-(1 / (4 * (T - t + lam))) *
      ((T - t + lam) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T - t + lam)))))
      (‖x - x₀‖ ^ 2) := by
    have h1 : HasDerivAt (fun r ↦ -r / (4 * (T - t + lam))) (-(1 / (4 * (T - t + lam))))
        (‖x - x₀‖ ^ 2) := by
      have hm := (hasDerivAt_id (‖x - x₀‖ ^ 2)).neg.div_const (4 * (T - t + lam))
      exact (hm.congr_of_eventuallyEq (.of_forall fun r ↦ by
        simp only [Pi.neg_apply, id_eq, neg_div])).congr_deriv (by ring)
    have hm := h1.exp.const_mul ((T - t + lam) ^ (-(n : ℝ) / 2))
    exact hm.congr_deriv (by ring)
  have hcomp : HasGradientAt (fun y ↦ backwardCaloricAt n T lam x₀ y t)
      ((-(1 / (4 * (T - t + lam))) *
        ((T - t + lam) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T - t + lam))))) •
        ((2 : ℝ) • (x - x₀))) x := by
    refine (HasDerivAt.comp_hasGradientAt (g := fun y ↦ ‖y - x₀‖ ^ 2) hq
      (TauCeti.hasGradientAt_norm_sq_sub x₀ x)).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_def, q]
    rw [backwardCaloricAt_apply]
  rw [show (-(1 / (2 * (T - t + lam))) * backwardCaloricAt n T lam x₀ x t) • (x - x₀) =
      (-(1 / (4 * (T - t + lam))) *
        ((T - t + lam) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T - t + lam))))) •
        ((2 : ℝ) • (x - x₀)) by
    rw [backwardCaloricAt_apply, smul_smul]
    congr 1
    field_simp [hs.ne']
    ring]
  exact hcomp

/-- Spatial Laplacian of `backwardCaloricAt n T lam x₀ · t`. -/
theorem laplacian_backwardCaloricAt {n : ℕ} {T lam t : ℝ} (hs : 0 < T - t + lam)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ backwardCaloricAt n T lam x₀ y t) x =
      (‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2) - (n : ℝ) / (2 * (T - t + lam))) *
        backwardCaloricAt n T lam x₀ x t := by
  have hs_ne : T - t + lam ≠ 0 := hs.ne'
  set s : ℝ := T - t + lam
  set c : ℝ := s ^ (-(n : ℝ) / 2)
  let ρ : ℝ → ℝ := fun r ↦ c * Real.exp (-r / (4 * s))
  have hρ : ContDiff ℝ 2 ρ :=
    contDiff_const.mul ((contDiff_id.neg.div_const (4 * s)).exp)
  have hρ1 : ∀ r, deriv ρ r = -(1 / (4 * s)) * ρ r := fun r ↦ by
    have h1 : HasDerivAt (fun u ↦ -u / (4 * s)) (-(1 / (4 * s))) r := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id r).neg.mul_const (4 * s)⁻¹
    have hd := h1.exp.const_mul c
    simpa [ρ, mul_assoc, mul_comm, mul_left_comm] using hd.deriv
  have hρ2 : ∀ r, deriv (deriv ρ) r = (1 / (16 * s ^ 2)) * ρ r := fun r ↦ by
    have heq : deriv ρ = fun u ↦ -(1 / (4 * s)) * ρ u := funext hρ1
    rw [heq]
    have h1 : HasDerivAt ρ (-(1 / (4 * s)) * ρ r) r :=
      ((hρ.differentiable (by norm_num) r).hasDerivAt).congr_deriv (hρ1 r)
    have hd := h1.const_mul (-(1 / (4 * s)))
    convert hd.deriv using 1
    ring
  have hshift : (fun y ↦ backwardCaloricAt n T lam x₀ y t) =
      fun y ↦ (fun z : EuclideanSpace ℝ (Fin n) ↦ ρ (‖z‖ ^ 2)) (y + (-x₀)) := by
    ext y; simp [ρ, c, s, sub_eq_add_neg]
  rw [hshift, TauCeti.laplacian_comp_add_right (fun z : EuclideanSpace ℝ (Fin n) ↦ ρ (‖z‖ ^ 2))
    (-x₀)]
  dsimp only
  have hlap := hρ.laplacian_comp_norm_sq (x + (-x₀))
  rw [hρ1, hρ2, finrank_euclideanSpace_fin] at hlap
  have hsub : x + (-x₀) = x - x₀ := (sub_eq_add_neg x x₀).symm
  rw [hlap, hsub]
  dsimp only [ρ, c, s]
  rw [← backwardCaloricAt_apply]
  field_simp [hs_ne]
  ring

/-- The backward caloric kernel satisfies `(\partial_t + \Delta) G_{λ, x₀} = 0` for `t < T + λ`. -/
theorem hasDerivAt_add_laplacian_backwardCaloricAt_eq_zero {n : ℕ} {T lam t : ℝ}
    (hs : 0 < T - t + lam) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun τ ↦ backwardCaloricAt n T lam x₀ x τ) t +
        Δ (fun y ↦ backwardCaloricAt n T lam x₀ y t) x = 0 := by
  rw [(hasDerivAt_backwardCaloricAt hs x₀ x).deriv, laplacian_backwardCaloricAt hs x₀ x]
  ring

/-- Uniform smoothness, boundedness, and uniform quadratic Taylor remainder bound for
`t ↦ backwardCaloricAt n T lam x₀ x t` on bounded domains `Ω` and intervals `[a, b]` with
`0 < T - b + lam`. -/
theorem exists_uniform_taylor_backwardCaloricAt {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {T lam a b : ℝ} (hsb : 0 < T - b + lam) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ t ∈ Icc a b, ∀ x ∈ (Ω : Set _), |backwardCaloricAt n T lam x₀ x t| ≤ M) ∧
      (∀ t ∈ Icc a b, ∀ x ∈ (Ω : Set _),
        |deriv (fun τ ↦ backwardCaloricAt n T lam x₀ x τ) t| ≤ M) ∧
      (∀ t₀ ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x ∈ (Ω : Set _),
        |backwardCaloricAt n T lam x₀ x t - backwardCaloricAt n T lam x₀ x t₀ -
            (t - t₀) * deriv (fun τ ↦ backwardCaloricAt n T lam x₀ x τ) t₀| ≤
          M * (t - t₀) ^ 2) := by
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall x₀
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hΩR : ∀ x ∈ (Ω : Set _), ‖x - x₀‖ ≤ R := fun x hx ↦
    (dist_eq_norm x x₀ ▸ mem_closedBall.mp (hR₀ hx)).trans (le_max_left R₀ 1)
  set s₀ : ℝ := T - b + lam
  have hs₀ : 0 < s₀ := hsb
  let B₀ : ℝ := s₀ ^ (-(n : ℝ) / 2)
  let B₁ : ℝ := (n : ℝ) / (2 * s₀) + R ^ 2 / (4 * s₀ ^ 2)
  let B₂ : ℝ := (n : ℝ) / (2 * s₀ ^ 2) + R ^ 2 / (2 * s₀ ^ 3)
  let M : ℝ := max B₀ (max (B₁ * B₀) ((B₁ ^ 2 + B₂) * B₀))
  have hM : 0 ≤ M := le_max_of_le_left (by positivity)
  have hs_ge : ∀ t ∈ Icc a b, s₀ ≤ T - t + lam := fun t ht ↦ by dsimp [s₀]; linarith [ht.2]
  have hG_le : ∀ t ∈ Icc a b, ∀ x ∈ (Ω : Set _), |backwardCaloricAt n T lam x₀ x t| ≤ B₀ :=
    fun t ht x hx ↦ by
      have hst : 0 < T - t + lam := lt_of_lt_of_le hs₀ (hs_ge t ht)
      rw [abs_of_pos (backwardCaloricAt_pos hst x₀ x)]
      refine (backwardCaloricAt_le hst x₀ x).trans ?_
      exact Real.rpow_le_rpow_of_nonpos hs₀ (hs_ge t ht)
        (by linarith [show (0 : ℝ) ≤ n by positivity])
  have hdt : ∀ t ∈ Icc a b, ∀ x ∈ (Ω : Set _),
      deriv (fun τ ↦ backwardCaloricAt n T lam x₀ x τ) t =
        ((n : ℝ) / (2 * (T - t + lam)) - ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)) *
          backwardCaloricAt n T lam x₀ x t := fun t ht x _ ↦
    (hasDerivAt_backwardCaloricAt (lt_of_lt_of_le hs₀ (hs_ge t ht)) x₀ x).deriv
  have hd1_le : ∀ t ∈ Icc a b, ∀ x ∈ (Ω : Set _),
      |deriv (fun τ ↦ backwardCaloricAt n T lam x₀ x τ) t| ≤ B₁ * B₀ := fun t ht x hx ↦ by
    have hst : 0 < T - t + lam := lt_of_lt_of_le hs₀ (hs_ge t ht)
    have hsg := hs_ge t ht
    have hr := hΩR x hx
    rw [hdt t ht x hx, abs_mul]
    refine mul_le_mul ?_ (hG_le t ht x hx) (abs_nonneg _) (by positivity)
    calc |(n : ℝ) / (2 * (T - t + lam)) - ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)|
        ≤ |(n : ℝ) / (2 * (T - t + lam))| + |‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)| :=
          abs_sub _ _
      _ = (n : ℝ) / (2 * (T - t + lam)) + ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ (n : ℝ) / (2 * s₀) + R ^ 2 / (4 * s₀ ^ 2) := by gcongr
  have hd2_bound : ∀ t ∈ Icc a b, ∀ x ∈ (Ω : Set _),
      HasDerivAt (fun τ ↦ deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) τ)
        ((((n : ℝ) / (2 * (T - t + lam) ^ 2) - ‖x - x₀‖ ^ 2 / (2 * (T - t + lam) ^ 3)) +
          ((n : ℝ) / (2 * (T - t + lam)) - ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)) ^ 2) *
          backwardCaloricAt n T lam x₀ x t) t ∧
      |((((n : ℝ) / (2 * (T - t + lam) ^ 2) - ‖x - x₀‖ ^ 2 / (2 * (T - t + lam) ^ 3)) +
          ((n : ℝ) / (2 * (T - t + lam)) - ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)) ^ 2) *
          backwardCaloricAt n T lam x₀ x t)| ≤ M := by
    intro t ht x hx
    have hst : 0 < T - t + lam := lt_of_lt_of_le hs₀ (hs_ge t ht)
    have hsg := hs_ge t ht
    have hr := hΩR x hx
    have hnhd : Iio (T + lam) ∈ 𝓝 t := isOpen_Iio.mem_nhds (show t < T + lam by linarith)
    have hderiv_ev : (fun τ ↦ deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) τ) =ᶠ[𝓝 t]
        fun τ ↦ ((n : ℝ) / (2 * (T - τ + lam)) - ‖x - x₀‖ ^ 2 / (4 * (T - τ + lam) ^ 2)) *
          backwardCaloricAt n T lam x₀ x τ :=
      Filter.mem_of_superset hnhd fun τ hτ ↦
        (hasDerivAt_backwardCaloricAt (by linarith [mem_Iio.mp hτ]) x₀ x).deriv
    have hs_d : HasDerivAt (fun τ : ℝ ↦ T - τ + lam) (-1) t :=
      (((hasDerivAt_const t T).sub (hasDerivAt_id t)).add_const lam).congr_deriv (by ring)
    have h1 : HasDerivAt (fun τ ↦ (n : ℝ) / (2 * (T - τ + lam)))
        ((n : ℝ) / (2 * (T - t + lam) ^ 2)) t := by
      have hdiv := (hasDerivAt_const t (n : ℝ)).div (hs_d.const_mul 2)
        (mul_ne_zero two_ne_zero hst.ne')
      refine hdiv.congr_deriv ?_
      field_simp [hst.ne']
      ring
    have h2 : HasDerivAt (fun τ ↦ ‖x - x₀‖ ^ 2 / (4 * (T - τ + lam) ^ 2))
        (‖x - x₀‖ ^ 2 / (2 * (T - t + lam) ^ 3)) t := by
      have hdiv := (hasDerivAt_const t (‖x - x₀‖ ^ 2)).div ((hs_d.pow 2).const_mul 4)
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hst.ne'))
      refine hdiv.congr_deriv ?_
      dsimp only [Pi.pow_apply]
      field_simp [hst.ne']
      ring
    have hcoeff := h1.sub h2
    have hmul := hcoeff.mul (hasDerivAt_backwardCaloricAt hst x₀ x)
    refine ⟨(hmul.congr_of_eventuallyEq hderiv_ev).congr_deriv (by
      simp only [Pi.sub_apply]; field_simp [hst.ne']), ?_⟩
    rw [abs_mul]
    have hc_le : |((n : ℝ) / (2 * (T - t + lam) ^ 2) - ‖x - x₀‖ ^ 2 / (2 * (T - t + lam) ^ 3)) +
        ((n : ℝ) / (2 * (T - t + lam)) - ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)) ^ 2| ≤
        B₁ ^ 2 + B₂ := by
      have hA : |(n : ℝ) / (2 * (T - t + lam) ^ 2) - ‖x - x₀‖ ^ 2 / (2 * (T - t + lam) ^ 3)| ≤
          B₂ := by
        calc |(n : ℝ) / (2 * (T - t + lam) ^ 2) - ‖x - x₀‖ ^ 2 / (2 * (T - t + lam) ^ 3)|
            ≤ |(n : ℝ) / (2 * (T - t + lam) ^ 2)| +
                |‖x - x₀‖ ^ 2 / (2 * (T - t + lam) ^ 3)| := abs_sub _ _
          _ = (n : ℝ) / (2 * (T - t + lam) ^ 2) + ‖x - x₀‖ ^ 2 / (2 * (T - t + lam) ^ 3) := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          _ ≤ B₂ := by dsimp [B₂]; gcongr
      have hB : |(n : ℝ) / (2 * (T - t + lam)) - ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)| ≤ B₁ := by
        calc |(n : ℝ) / (2 * (T - t + lam)) - ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)|
            ≤ |(n : ℝ) / (2 * (T - t + lam))| + |‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)| :=
              abs_sub _ _
          _ = (n : ℝ) / (2 * (T - t + lam)) + ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2) := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          _ ≤ B₁ := by dsimp [B₁]; gcongr
      calc _ ≤ |(n : ℝ) / (2 * (T - t + lam) ^ 2) - ‖x - x₀‖ ^ 2 / (2 * (T - t + lam) ^ 3)| +
              |((n : ℝ) / (2 * (T - t + lam)) - ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)) ^ 2| :=
            abs_add_le _ _
        _ = |(n : ℝ) / (2 * (T - t + lam) ^ 2) - ‖x - x₀‖ ^ 2 / (2 * (T - t + lam) ^ 3)| +
              |(n : ℝ) / (2 * (T - t + lam)) - ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)| ^ 2 := by
            rw [abs_pow]
        _ ≤ B₂ + B₁ ^ 2 := add_le_add hA (pow_le_pow_left₀ (abs_nonneg _) hB 2)
        _ = B₁ ^ 2 + B₂ := add_comm _ _
    exact (mul_le_mul hc_le (hG_le t ht x hx) (abs_nonneg _) (by positivity)).trans
      (le_max_of_le_right (le_max_right _ _))
  refine ⟨M, hM, fun t ht x hx ↦ (hG_le t ht x hx).trans (le_max_left _ _),
    fun t ht x hx ↦ (hd1_le t ht x hx).trans (le_max_of_le_right (le_max_left _ _)), ?_⟩
  intro t₀ ht₀ t ht x hx
  let φ : ℝ → ℝ := fun τ ↦ backwardCaloricAt n T lam x₀ x τ -
    backwardCaloricAt n T lam x₀ x t₀ -
    (τ - t₀) * deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) t₀
  have hφ0 : φ t₀ = 0 := by simp [φ]
  have hφ_deriv : ∀ τ ∈ Icc a b,
      HasDerivAt φ (deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) τ -
        deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) t₀) τ := by
    intro τ hτ
    have hst : 0 < T - τ + lam := lt_of_lt_of_le hs₀ (hs_ge τ hτ)
    have hsub := ((hasDerivAt_backwardCaloricAt hst x₀ x).sub
        (hasDerivAt_const τ (backwardCaloricAt n T lam x₀ x t₀))).sub
      (((hasDerivAt_id τ).sub (hasDerivAt_const τ t₀)).mul_const
        (deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) t₀))
    refine hsub.congr_deriv ?_
    rw [(hasDerivAt_backwardCaloricAt hst x₀ x).deriv]
    ring
  have hderiv_diff : ∀ τ ∈ Icc a b,
      |deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) τ -
        deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) t₀| ≤ M * |τ - t₀| := by
    intro τ hτ
    rcases le_total t₀ τ with hle | hle
    · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hd2_bound s (Icc_subset_Icc ht₀.1 hτ.2 hs) x hx).1.hasDerivWithinAt)
        (fun s hs ↦ by
          simpa only [Real.norm_eq_abs] using
            (hd2_bound s (Icc_subset_Icc ht₀.1 hτ.2 hs) x hx).2)
        (convex_Icc t₀ τ) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      exact hmv
    · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hd2_bound s (Icc_subset_Icc hτ.1 ht₀.2 hs) x hx).1.hasDerivWithinAt)
        (fun s hs ↦ by
          simpa only [Real.norm_eq_abs] using
            (hd2_bound s (Icc_subset_Icc hτ.1 ht₀.2 hs) x hx).2)
        (convex_Icc τ t₀) (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      exact hmv
  rcases le_total t₀ t with hle | hle
  · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hφ_deriv s (Icc_subset_Icc ht₀.1 ht.2 hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs]
        have hs1 := hderiv_diff s (Icc_subset_Icc ht₀.1 ht.2 hs)
        have hlen : |s - t₀| ≤ |t - t₀| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hs.2]
        exact hs1.trans (mul_le_mul_of_nonneg_left hlen hM))
      (convex_Icc t₀ t) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
    rw [hφ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at hmv
    simpa [φ] using hmv
  · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hφ_deriv s (Icc_subset_Icc ht.1 ht₀.2 hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs]
        have hs1 := hderiv_diff s (Icc_subset_Icc ht.1 ht₀.2 hs)
        have hlen : |s - t₀| ≤ |t - t₀| := by
          rw [abs_sub_comm, abs_sub_comm t t₀,
            abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hs.1]
        exact hs1.trans (mul_le_mul_of_nonneg_left hlen hM))
      (convex_Icc t t₀) (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle)
    rw [hφ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at hmv
    simpa [φ] using hmv

/-- Gaussian-weighted `L²` energy `H_λ(t) = ∫_Ω |u(x, t)|² G_{λ, x₀}(x, t) dx`. -/
def weightedEnergy {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (T lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (t : ℝ) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    (u t x) ^ 2 * backwardCaloricAt n T lam x₀ x t

/-- Gaussian-weighted Dirichlet energy `I_λ(t) = ∫_Ω ‖∇u(x, t)‖² G_{λ, x₀}(x, t) dx`. -/
def weightedDirichlet {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (T lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (t : ℝ) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    ‖TauCeti.W1p.gradient
      (MeasureTheory.dirichletHeatLift Ω u t : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
      backwardCaloricAt n T lam x₀ x t

/-- Gaussian-weighted Almgren frequency function `N_λ(t) = I_λ(t) / H_λ(t)`. -/
def weightedFrequency {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (T lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (t : ℝ) : ℝ :=
  weightedDirichlet Ω T lam x₀ u t / weightedEnergy Ω T lam x₀ u t

/-- Definitional unfolding of `weightedEnergy`. -/
theorem weightedEnergy_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (T lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (t : ℝ) :
    weightedEnergy Ω T lam x₀ u t =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (u t x) ^ 2 * backwardCaloricAt n T lam x₀ x t := by
  rw [weightedEnergy]

/-- Definitional unfolding of `weightedDirichlet`. -/
theorem weightedDirichlet_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (T lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (t : ℝ) :
    weightedDirichlet Ω T lam x₀ u t =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖TauCeti.W1p.gradient
          (MeasureTheory.dirichletHeatLift Ω u t : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          backwardCaloricAt n T lam x₀ x t := by
  rw [weightedDirichlet]

/-- Definitional unfolding of `weightedFrequency`. -/
theorem weightedFrequency_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (T lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (t : ℝ) :
    weightedFrequency Ω T lam x₀ u t =
      weightedDirichlet Ω T lam x₀ u t / weightedEnergy Ω T lam x₀ u t := by
  rw [weightedFrequency]

/-- Nonnegativity of `weightedEnergy` whenever `0 < T - t + lam`. -/
theorem weightedEnergy_nonneg {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) {T lam t : ℝ}
    (hs : 0 < T - t + lam) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    0 ≤ weightedEnergy Ω T lam x₀ u t :=
  integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (backwardCaloricAt_pos hs x₀ x).le

/-- Nonnegativity of `weightedDirichlet` whenever `0 < T - t + lam`. -/
theorem weightedDirichlet_nonneg {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) {T lam t : ℝ}
    (hs : 0 < T - t + lam) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    0 ≤ weightedDirichlet Ω T lam x₀ u t :=
  integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (backwardCaloricAt_pos hs x₀ x).le

/-- Nonnegativity of `weightedFrequency` whenever `0 < T - t + lam`. -/
theorem weightedFrequency_nonneg {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) {T lam t : ℝ}
    (hs : 0 < T - t + lam) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    0 ≤ weightedFrequency Ω T lam x₀ u t :=
  div_nonneg (weightedDirichlet_nonneg Ω hs x₀ u) (weightedEnergy_nonneg Ω hs x₀ u)

/-- Strict positivity of `weightedEnergy` whenever `0 < T - t + lam` and `u t ≠ 0`. -/
theorem weightedEnergy_pos_of_ne_zero {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    {T lam t : ℝ} (hs : 0 < T - t + lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} (hut : u t ≠ 0) :
    0 < weightedEnergy Ω T lam x₀ u t := by
  by_contra! hle
  have hzero : weightedEnergy Ω T lam x₀ u t = 0 :=
    le_antisymm hle (weightedEnergy_nonneg Ω hs x₀ u)
  have hint : Integrable (fun x ↦ (u t x) ^ 2 * backwardCaloricAt n T lam x₀ x t)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u t))).mp
      (Lp.memLp (u t))).const_mul ((T - t + lam) ^ (-(n : ℝ) / 2)) |>.mono'
      (((Lp.aestronglyMeasurable (u t)).pow 2).mul
        (continuous_const.mul (Real.continuous_exp.comp
          (((continuous_id.sub continuous_const).norm.pow 2).neg.div_const
            (4 * (T - t + lam))))).aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (backwardCaloricAt_pos hs x₀ x).le)]
    simpa [Real.norm_eq_abs, sq_abs, mul_comm] using
      mul_le_mul_of_nonneg_left (backwardCaloricAt_le hs x₀ x) (sq_nonneg (u t x))
  have hae : (fun x ↦ (u t x) ^ 2 * backwardCaloricAt n T lam x₀ x t) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (sq_nonneg _)
      (backwardCaloricAt_pos hs x₀ x).le) hint).1 hzero
  apply hut
  apply Lp.ext
  filter_upwards [hae, Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    with x hx h0
  rw [h0, Pi.zero_apply]
  have hp : (u t x) ^ 2 * backwardCaloricAt n T lam x₀ x t = 0 := hx
  rcases mul_eq_zero.mp hp with hsq | hG
  · exact sq_eq_zero_iff.mp hsq
  · exact absurd hG (backwardCaloricAt_pos hs x₀ x).ne'

end BackwardCaloric

/-! ### Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Intended-domain witness on `Ω = ball 0 2 ⊂ ℝ³`: `Ω` is bounded, convex, `C²`-smooth,
connected, and contains `0`, and Equation (1.1) with `k = 1` admits a nonzero global Coulomb heat
solution `u` satisfying `u T ≠ 0` at `T = 1`. -/
theorem exists_nontrivial_coulombHeatSolution_ball3 :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 2, isOpen_ball⟩
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∧
      Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∧
      TauCeti.PDE.IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∧
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ∃ u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))),
        IsCoulombHeatSolution (by decide : 3 ≤ 3) Ω 1 u ∧ u 0 ≠ 0 ∧ u 1 ≠ 0 := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 2, isOpen_ball⟩
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))) := isBounded_ball
  have hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 3))) := convex_ball 0 2
  have hck : TauCeti.PDE.IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by decide) (by decide) le_rfl zero_le_one
      (by norm_num) 0
  have hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 2).isConnected ⟨0, mem_ball_self (by norm_num)⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
    mem_ball_self (by norm_num)
  obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω) (p := 2) ⟨0, h0⟩
  obtain ⟨u, hu, hu0⟩ := exists_isCoulombHeatSolution (by decide : 3 ≤ 3) hbdd 1
    (TauCeti.W1p0.valueL w)
  have hw0 : u 0 ≠ 0 := by
    rw [hu0, TauCeti.W1p0.valueL_apply]
    exact hw
  exact ⟨hbdd, hconv, hck, hconn, h0, u, hu, hw0,
    ne_zero_of_isCoulombHeatSolutionOn_initial_ne_zero hbdd (hu.on zero_lt_one) hw0
      ⟨zero_le_one, le_rfl⟩⟩

end Witness

end Papers.arxiv_1707_07744

end
