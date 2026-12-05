module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Yuan, Nan Wu, Qinghua Guo, Yonghui
   Li, Chengwen Xing, Jingming Kuang, "Iterative Receivers for Downlink MIMO-SCMA: Message
   Passing and Distributed Cooperative Detection", arXiv:1710.08590 (v1),
   https://arxiv.org/abs/1710.08590. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NaturalGradient.FenchelMirror
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Papers.arxiv_1710_08590.BeliefConsensus
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Bregman–KL Duality, Augmented Lagrangians, and Link Constraints

Formalizes the foundational Section V.B constructions of `arXiv:1710.08590v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Gaussian log-partition Bregman–KL duality
   (`bregmanDivergence_gaussianLogPartition_eq_klDiv_gaussianReal`).
2. Decoupled inter-user link constraints, standard and Bregman augmented Lagrangians, closed
   neighborhoods, neighborhood averages, primal/dual consensus residuals, and adaptive penalty
   positivity.
3. Nonlinearity and strict convexity of the Gaussian log-partition Bregman penalty, scalar KL
   second-derivative positivity, connected-graph link-constraint consensus equivalence, and global
   message recovery from $K$-th root consensus beliefs.
4. See `Papers.arxiv_1710_08590.BregmanAdmm` for the Section V.B Case-2 refutations and
   `Papers.arxiv_1710_08590.ConsensusAdmmRepair` for the sign-corrected Euclidean ADMM repair.
   Helper norm identity `euclideanSpace_fin2_norm_sq` is shared across `BregmanAdmm` and
   `ConsensusAdmmRepair`.
-/

public section

open Filter Matrix Set SimpleGraph
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_1710_08590

/-- Squared Euclidean norm of a vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclideanSpace_fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Inner product of two vectors in `EuclideanSpace ℝ (Fin 2)`. -/
private theorem euclideanSpace_fin2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring

/-! ### Section V.B: Bregman Divergence and Gaussian Log-Partition KL Equivalence -/

/-- Bregman divergence $B_\varepsilon(x, y) = \varepsilon(x) - \varepsilon(y) -
D\varepsilon(y)(x - y)$ instantiated from `Optimization.bregmanDiv` with
`Optimization.strongDualPairing`. -/
noncomputable def bregmanDivergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : E → ℝ) (x y : E) : ℝ :=
  Optimization.bregmanDiv (Optimization.strongDualPairing E) ε (fderiv ℝ ε) x y

/-- Definitional unfolding of `bregmanDivergence`. -/
theorem bregmanDivergence_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : E → ℝ) (x y : E) :
    bregmanDivergence ε x y = ε x - ε y - fderiv ℝ ε y (x - y) := by
  rw [bregmanDivergence, Optimization.bregmanDiv_def]; rfl

/-- `bregmanDivergence` vanishes on the diagonal. -/
@[simp, grind =]
theorem bregmanDivergence_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : E → ℝ) (x : E) :
    bregmanDivergence ε x x = 0 :=
  Optimization.bregmanDiv_self (Optimization.strongDualPairing E) ε (fderiv ℝ ε) x

/-- Explicit Fréchet-derivative formula for `bregmanDivergence`. -/
theorem bregmanDivergence_eq_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ε : E → ℝ} {ε' : E →L[ℝ] ℝ} {y : E}
    (hε : HasFDerivAt ε ε' y) (x : E) :
    bregmanDivergence ε x y = ε x - ε y - ε' (x - y) := by
  rw [bregmanDivergence_def, hε.fderiv]

/-- Inner-product representation of `bregmanDivergence` when `ε` has gradient `grad_y` at `y`. -/
theorem bregmanDivergence_eq_inner_of_hasFDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ε : H → ℝ} {grad_y : H} {y : H}
    (hε : HasFDerivAt ε (innerSL ℝ grad_y) y) (x : H) :
    bregmanDivergence ε x y = ε x - ε y - ⟪x - y, grad_y⟫_ℝ := by
  rw [bregmanDivergence_eq_of_hasFDerivAt hε, innerSL_apply_apply, real_inner_comm]

/-- Bregman divergence of `(1 / 2 : ℝ) * ‖z‖ ^ 2` on a real inner product space equals
`(1 / 2 : ℝ) * ‖x - y‖ ^ 2`. -/
@[grind =]
theorem bregmanDivergence_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    bregmanDivergence (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y =
      (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  have hderiv : HasFDerivAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ y) y := by
    convert (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_smul (1 / 2 : ℝ) using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rw [bregmanDivergence_eq_inner_of_hasFDerivAt hderiv]
  simp only [inner_sub_left, real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real]
  ring

/-- Nonnegativity of `bregmanDivergence` for a convex potential differentiable at `y`. -/
theorem bregmanDivergence_nonneg_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ε : E → ℝ} (hconv : ConvexOn ℝ univ ε) {y : E}
    (hy : DifferentiableAt ℝ ε y) (x : E) :
    0 ≤ bregmanDivergence ε x y :=
  Optimization.bregmanDiv_nonneg hconv (hy.hasFDerivAt.congr_fderiv (by ext v; rfl)) x

/-- Strict off-diagonal positivity of `bregmanDivergence` for a strictly convex potential
differentiable at `y`. -/
theorem bregmanDivergence_pos_of_strictConvexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ε : E → ℝ} (hstrict : StrictConvexOn ℝ univ ε) {y : E}
    (hy : DifferentiableAt ℝ ε y) {x : E} (hxy : x ≠ y) :
    0 < bregmanDivergence ε x y := by
  set z : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hlt := hstrict.2 (mem_univ x) (mem_univ y) hxy
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hnn := bregmanDivergence_nonneg_of_convexOn hstrict.convexOn hy z
  have hzy : z - y = (1 / 2 : ℝ) • (x - y) := by dsimp only [z]; module
  rw [bregmanDivergence_def, hzy, map_smul, smul_eq_mul] at hnn
  rw [bregmanDivergence_def]
  simp only [smul_eq_mul] at hlt
  linarith

/-- Univariate Gaussian log-partition Bregman generator on natural parameters. -/
noncomputable def gaussianLogPartition (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (θ 0) ^ 2 / (2 * θ 1) - (1 / 2 : ℝ) * Real.log (θ 1)

/-- Definitional unfolding of `gaussianLogPartition`. -/
theorem gaussianLogPartition_def (θ : EuclideanSpace ℝ (Fin 2)) :
    gaussianLogPartition θ = (θ 0) ^ 2 / (2 * θ 1) - (1 / 2 : ℝ) * Real.log (θ 1) := by rfl

/-- Gradient vector of `gaussianLogPartition` on natural parameters. -/
noncomputable def gaussianLogPartitionGrad (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[θ 0 / θ 1, -(θ 0) ^ 2 / (2 * (θ 1) ^ 2) - 1 / (2 * θ 1)]

/-- Definitional unfolding of `gaussianLogPartitionGrad`. -/
theorem gaussianLogPartitionGrad_def (θ : EuclideanSpace ℝ (Fin 2)) :
    gaussianLogPartitionGrad θ =
      !₂[θ 0 / θ 1, -(θ 0) ^ 2 / (2 * (θ 1) ^ 2) - 1 / (2 * θ 1)] := by rfl

/-- Evaluation of `gaussianLogPartitionGrad` on `gaussianNaturalParam m v` when `v ≠ 0`. -/
theorem gaussianLogPartitionGrad_gaussianNaturalParam (m : ℝ) {v : ℝ} (hv : v ≠ 0) :
    gaussianLogPartitionGrad (gaussianNaturalParam m v) = !₂[m, -(m ^ 2 + v) / 2] := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, gaussianLogPartitionGrad_def, Matrix.cons_val_zero,
      gaussianNaturalParam_zero, gaussianNaturalParam_one]
    rw [div_div_div_cancel_right₀ hv, div_one]
  · simp only [Fin.mk_one, gaussianLogPartitionGrad_def, Matrix.cons_val_one,
      Matrix.cons_val_zero, gaussianNaturalParam_zero, gaussianNaturalParam_one]
    field_simp; ring

/-- Fréchet derivative of `gaussianLogPartition` at every `θ` with `θ 1 ≠ 0`. -/
theorem hasFDerivAt_gaussianLogPartition {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ 1 ≠ 0) :
    HasFDerivAt gaussianLogPartition (innerSL ℝ (gaussianLogPartitionGrad θ)) θ := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))
  have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) L0 θ := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) = L0 from funext fun x ↦ by
      simp [L0, innerSL_apply_apply, euclideanSpace_fin2_inner]]
    exact L0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) L1 θ := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) = L1 from funext fun x ↦ by
      simp [L1, innerSL_apply_apply, euclideanSpace_fin2_inner]]
    exact L1.hasFDerivAt
  have hquot := ((hp0.mul hp0).mul ((hasDerivAt_inv hθ).comp_hasFDerivAt θ hp1)).const_mul (1 / 2)
  have hlog := ((Real.hasDerivAt_log hθ).comp_hasFDerivAt θ hp1).const_mul (1 / 2 : ℝ)
  convert hquot.sub hlog using 1
  · ext x; simp only [gaussianLogPartition_def, Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
    ring
  · ext v; dsimp only [L0, L1]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Function.comp_apply, Pi.mul_apply,
      innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Fin.isValue, gaussianLogPartitionGrad_def, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp; ring

/-- Bregman–Kullback–Leibler duality between `bregmanDivergence gaussianLogPartition` on natural
parameters and `InformationTheory.klDiv` on univariate Gaussians. -/
theorem bregmanDivergence_gaussianLogPartition_eq_klDiv_gaussianReal
    (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    bregmanDivergence gaussianLogPartition
        (gaussianNaturalParam m₂ v₂) (gaussianNaturalParam m₁ v₁) =
      (InformationTheory.klDiv (ProbabilityTheory.gaussianReal m₁ v₁)
        (ProbabilityTheory.gaussianReal m₂ v₂)).toReal := by
  have hv₁' : (v₁ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv₁
  have hv₂' : (v₂ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv₂
  have hθ₁ : gaussianNaturalParam m₁ v₁ 1 ≠ 0 := by rw [gaussianNaturalParam_one]; simp [hv₁']
  rw [bregmanDivergence_eq_inner_of_hasFDerivAt (hasFDerivAt_gaussianLogPartition hθ₁),
    gaussianLogPartitionGrad_gaussianNaturalParam m₁ hv₁',
    InformationTheory.toReal_klDiv_gaussianReal m₁ m₂ hv₁ hv₂]
  simp only [gaussianLogPartition_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, gaussianNaturalParam_zero,
    gaussianNaturalParam_one, Matrix.cons_val_zero, Matrix.cons_val_one, one_div, Real.log_inv]
  rw [Real.log_div hv₂' hv₁']; field_simp; ring

/-! ### Section V.B: Link Constraints, Lagrangians, Closed Neighborhoods, and Residuals -/

/-- Decoupled inter-user ADMM link consensus constraint. -/
def admmLinkConstraint {K : ℕ} {E : Type*} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (θ pi_var : Fin K → E) : Prop :=
  ∀ k : Fin K, ∀ i ∈ G.neighborFinset k, θ k = pi_var k ∧ θ i = pi_var k

/-- Definitional unfolding of `admmLinkConstraint`. -/
theorem admmLinkConstraint_def {K : ℕ} {E : Type*} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (θ pi_var : Fin K → E) :
    admmLinkConstraint G θ pi_var ↔
      ∀ k : Fin K, ∀ i ∈ G.neighborFinset k, θ k = pi_var k ∧ θ i = pi_var k := by rfl

/-- Standard quadratic ADMM augmented Lagrangian. -/
noncomputable def standardAdmmLagrangian {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (D_kl : (Fin K → EuclideanSpace ℝ (Fin 2)) → ℝ) (c : ℝ)
    (θ pi_var : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  D_kl θ + ∑ k : Fin K, ∑ i ∈ G.neighborFinset k,
    (⟪lam k k, θ k - pi_var k⟫_ℝ + ⟪lam k i, θ i - pi_var k⟫_ℝ) +
  (c / 2) * ∑ k : Fin K, ∑ i ∈ G.neighborFinset k, (‖θ k - pi_var k‖ ^ 2 + ‖θ i - pi_var k‖ ^ 2)

/-- Definitional unfolding of `standardAdmmLagrangian`. -/
theorem standardAdmmLagrangian_def {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (D_kl : (Fin K → EuclideanSpace ℝ (Fin 2)) → ℝ) (c : ℝ)
    (θ pi_var : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) :
    standardAdmmLagrangian G D_kl c θ pi_var lam =
      D_kl θ + ∑ k : Fin K, ∑ i ∈ G.neighborFinset k,
        (⟪lam k k, θ k - pi_var k⟫_ℝ + ⟪lam k i, θ i - pi_var k⟫_ℝ) +
      (c / 2) * ∑ k : Fin K, ∑ i ∈ G.neighborFinset k,
        (‖θ k - pi_var k‖ ^ 2 + ‖θ i - pi_var k‖ ^ 2) := by rfl

/-- Bregman ADMM augmented Lagrangian with Bregman generator `ε`. -/
noncomputable def bregmanAdmmLagrangian {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (D_kl : (Fin K → EuclideanSpace ℝ (Fin 2)) → ℝ)
    (ε : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ)
    (θ pi_var : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  D_kl θ + ∑ k : Fin K, ∑ i ∈ G.neighborFinset k,
    (⟪lam k i, θ k - pi_var k⟫_ℝ + ⟪lam i k, pi_var k - θ i⟫_ℝ) +
  c * ∑ k : Fin K, ∑ i ∈ G.neighborFinset k, bregmanDivergence ε (θ i) (pi_var k)

/-- Definitional unfolding of `bregmanAdmmLagrangian`. -/
theorem bregmanAdmmLagrangian_def {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (D_kl : (Fin K → EuclideanSpace ℝ (Fin 2)) → ℝ)
    (ε : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ)
    (θ pi_var : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) :
    bregmanAdmmLagrangian G D_kl ε c θ pi_var lam =
      D_kl θ + ∑ k : Fin K, ∑ i ∈ G.neighborFinset k,
        (⟪lam k i, θ k - pi_var k⟫_ℝ + ⟪lam i k, pi_var k - θ i⟫_ℝ) +
      c * ∑ k : Fin K, ∑ i ∈ G.neighborFinset k, bregmanDivergence ε (θ i) (pi_var k) := by rfl

/-- On the feasible link-constraint manifold, both augmented Lagrangians equal `D_kl θ`. -/
theorem lagrangians_eq_of_admmLinkConstraint {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (D_kl : (Fin K → EuclideanSpace ℝ (Fin 2)) → ℝ)
    (ε : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ)
    {θ pi_var : Fin K → EuclideanSpace ℝ (Fin 2)}
    (hlink : admmLinkConstraint G θ pi_var)
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) :
    standardAdmmLagrangian G D_kl c θ pi_var lam = D_kl θ ∧
      bregmanAdmmLagrangian G D_kl ε c θ pi_var lam = D_kl θ := by
  have hz : ∀ (f : Fin K → Fin K → ℝ),
      (∀ k : Fin K, ∀ i ∈ G.neighborFinset k, θ k = pi_var k → θ i = pi_var k → f k i = 0) →
      (∑ k : Fin K, ∑ i ∈ G.neighborFinset k, f k i) = 0 := fun f hf ↦
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i hi ↦
      hf k i hi (hlink k i hi).1 (hlink k i hi).2
  refine ⟨?_, ?_⟩
  · rw [standardAdmmLagrangian_def, hz _ fun k i _ hk hi ↦ ?_, hz _ fun k i _ hk hi ↦ ?_]
    · ring
    all_goals simp [hk, hi]
  · rw [bregmanAdmmLagrangian_def, hz _ fun k i _ hk hi ↦ ?_, hz _ fun k i _ _ hi ↦ ?_]
    · ring
    · simp [hi, bregmanDivergence_self]
    · simp [hk, hi]

/-- Quadratic-potential specialization of `bregmanAdmmLagrangian`. -/
theorem bregmanAdmmLagrangian_half_norm_sq {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (D_kl : (Fin K → EuclideanSpace ℝ (Fin 2)) → ℝ) (c : ℝ)
    (θ pi_var : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) :
    bregmanAdmmLagrangian G D_kl (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) c θ pi_var lam =
      D_kl θ + ∑ k : Fin K, ∑ i ∈ G.neighborFinset k,
        (⟪lam k i, θ k - pi_var k⟫_ℝ + ⟪lam i k, pi_var k - θ i⟫_ℝ) +
      (c / 2) * ∑ k : Fin K, ∑ i ∈ G.neighborFinset k, ‖θ i - pi_var k‖ ^ 2 := by
  simp only [bregmanAdmmLagrangian_def, bregmanDivergence_half_norm_sq, ← Finset.mul_sum]; ring

/-- Closed neighborhood `insert k (G.neighborFinset k)` of vertex `k`. -/
def closedNeighborFinset {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (k : Fin K) :
    Finset (Fin K) := insert k (G.neighborFinset k)

/-- Definitional unfolding of `closedNeighborFinset`. -/
theorem closedNeighborFinset_def {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k : Fin K) : closedNeighborFinset G k = insert k (G.neighborFinset k) := by rfl

/-- Membership characterization for `closedNeighborFinset`. -/
@[simp, grind =]
theorem mem_closedNeighborFinset {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k i : Fin K) : i ∈ closedNeighborFinset G k ↔ i = k ∨ G.Adj k i := by
  rw [closedNeighborFinset_def, Finset.mem_insert, G.mem_neighborFinset]

/-- Symmetry of `closedNeighborFinset` membership. -/
theorem mem_closedNeighborFinset_comm {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k i : Fin K) : i ∈ closedNeighborFinset G k ↔ k ∈ closedNeighborFinset G i := by
  rw [mem_closedNeighborFinset, mem_closedNeighborFinset, eq_comm, G.adj_comm]

/-- Cardinality of `closedNeighborFinset G k`. -/
@[simp, grind =]
theorem card_closedNeighborFinset {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k : Fin K) : (closedNeighborFinset G k).card = G.degree k + 1 := by
  rw [closedNeighborFinset_def, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self k),
    G.card_neighborFinset_eq_degree]

/-- Sum of a constant scalar multiple over `closedNeighborFinset G k`. -/
theorem sum_closedNeighbor_smul_const {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (k : Fin K) (v : E) :
    ∑ _i ∈ closedNeighborFinset G k, c • v = (c * ((G.degree k : ℝ) + 1)) • v := by
  rw [Finset.sum_const, card_closedNeighborFinset, ← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_add, Nat.cast_one, smul_smul, mul_comm]

/-- Neighborhood average parameter at vertex `k`. -/
noncomputable def neighborAvgParam {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (θ : Fin K → E) (k : Fin K) : E :=
  (G.degree k : ℝ)⁻¹ • ∑ i ∈ G.neighborFinset k, θ i

/-- Definitional unfolding of `neighborAvgParam`. -/
theorem neighborAvgParam_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (θ : Fin K → E) (k : Fin K) :
    neighborAvgParam G θ k = (G.degree k : ℝ)⁻¹ • ∑ i ∈ G.neighborFinset k, θ i := by rfl

/-- Primal consensus residual norm at vertex `k`. -/
noncomputable def admmPrimalResidualNorm {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (θ : Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K) : ℝ :=
  ‖θ k - neighborAvgParam G θ k‖

/-- Definitional unfolding of `admmPrimalResidualNorm`. -/
theorem admmPrimalResidualNorm_def {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (θ : Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K) :
    admmPrimalResidualNorm G θ k = ‖θ k - neighborAvgParam G θ k‖ := by rfl

/-- Dual consensus residual norm between nodes `k` and `i`. Follows the literal source notation
`‖θ̄_k^p - θ̄_i^{p-1}‖₂` (`MIMO-SCMA_wu.tex:630`), which has a minor subscript typo writing
`\bar{\bm{\theta}}_i^{p-1}` instead of `\bar{\bm{\theta}}_k^{p-1}` (taking `i = k` recovers the
standard same-node dual residual). -/
noncomputable def admmDualResidualNorm {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (θ_curr θ_prev : Fin K → EuclideanSpace ℝ (Fin 2)) (k i : Fin K) : ℝ :=
  ‖neighborAvgParam G θ_curr k - neighborAvgParam G θ_prev i‖

/-- Definitional unfolding of `admmDualResidualNorm`. -/
theorem admmDualResidualNorm_def {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (θ_curr θ_prev : Fin K → EuclideanSpace ℝ (Fin 2)) (k i : Fin K) :
    admmDualResidualNorm G θ_curr θ_prev k i =
      ‖neighborAvgParam G θ_curr k - neighborAvgParam G θ_prev i‖ := by rfl

/-- Residual-driven adaptive penalty parameter update. -/
noncomputable def adaptivePenaltyUpdate (τ κ eps_norm iota_norm c_prev : ℝ) : ℝ :=
  if κ * iota_norm < eps_norm then c_prev * (1 + τ)
  else if κ * eps_norm < iota_norm then c_prev * (1 + τ)⁻¹
  else c_prev

/-- Definitional unfolding of `adaptivePenaltyUpdate`. -/
theorem adaptivePenaltyUpdate_def (τ κ eps_norm iota_norm c_prev : ℝ) :
    adaptivePenaltyUpdate τ κ eps_norm iota_norm c_prev =
      if κ * iota_norm < eps_norm then c_prev * (1 + τ)
      else if κ * eps_norm < iota_norm then c_prev * (1 + τ)⁻¹
      else c_prev := by rfl

/-- Positivity of `adaptivePenaltyUpdate` when `0 < c_prev` and `-1 < τ`. -/
theorem adaptivePenaltyUpdate_pos {τ κ eps_norm iota_norm c_prev : ℝ}
    (hc : 0 < c_prev) (hτ : -1 < τ) :
    0 < adaptivePenaltyUpdate τ κ eps_norm iota_norm c_prev := by
  have h1 : 0 < 1 + τ := by linarith
  rw [adaptivePenaltyUpdate_def]; split_ifs <;> positivity

/-! ### Section V.B: Nonlinearity of the Gaussian Log-Partition Bregman Penalty -/

private lemma hasFDerivAt_bregmanDivergence_gaussianLogPartition_left
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≠ 0) (hy : y 1 ≠ 0) :
    HasFDerivAt (fun z ↦ bregmanDivergence gaussianLogPartition z y)
      (innerSL ℝ (gaussianLogPartitionGrad x - gaussianLogPartitionGrad y)) x := by
  have hfun : (fun z ↦ bregmanDivergence gaussianLogPartition z y) = fun z ↦
      gaussianLogPartition z - (innerSL ℝ (gaussianLogPartitionGrad y) z +
        (gaussianLogPartition y - ⟪y, gaussianLogPartitionGrad y⟫_ℝ)) := by
    ext z; rw [bregmanDivergence_eq_inner_of_hasFDerivAt (hasFDerivAt_gaussianLogPartition hy),
      innerSL_apply_apply, inner_sub_left, real_inner_comm z (gaussianLogPartitionGrad y)]; ring
  have hlin : HasFDerivAt (fun z ↦ innerSL ℝ (gaussianLogPartitionGrad y) z +
      (gaussianLogPartition y - ⟪y, gaussianLogPartitionGrad y⟫_ℝ))
      (innerSL ℝ (gaussianLogPartitionGrad y)) x :=
    (innerSL ℝ (gaussianLogPartitionGrad y)).hasFDerivAt.add_const _
  rw [hfun]; convert (hasFDerivAt_gaussianLogPartition hx).sub hlin using 1; ext v; simp

private lemma sum_neighbor_ite_right {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (r : Fin K) (f : Fin K → ℝ) :
    (∑ k : Fin K, ∑ i ∈ G.neighborFinset k, if i = r then f k else 0) =
      ∑ k ∈ G.neighborFinset r, f k := by
  have h : ∀ k : Fin K, (∑ i ∈ G.neighborFinset k, if i = r then f k else 0) =
      if k ∈ G.neighborFinset r then f k else 0 := fun k ↦ by
    by_cases hk : k ∈ G.neighborFinset r
    · simp [hk, (G.mem_neighborFinset k r).mpr ((G.mem_neighborFinset r k).mp hk).symm]
    · have hr : r ∉ G.neighborFinset k := fun hm ↦
        hk ((G.mem_neighborFinset r k).mpr ((G.mem_neighborFinset k r).mp hm).symm)
      simp [hk, hr]
  simp_rw [h, Finset.sum_ite_mem, Finset.univ_inter]

private lemma gaussianLogPartition_lagrangian_slice_eq {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (c : ℝ) (θ θ₀ pi_var : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) (r : Fin K) :
    let D_quad : (Fin K → EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun z ↦ (1 / 2 : ℝ) * ∑ k : Fin K, ‖z k - θ₀ k‖ ^ 2
    ∃ C₀ κ : ℝ, ∀ t : ℝ, 0 < t →
      bregmanAdmmLagrangian G D_quad gaussianLogPartition c
          (Function.update θ r !₂[0, t]) pi_var lam =
        C₀ + (1 / 2 : ℝ) * t ^ 2 + κ * t - (c * (G.degree r : ℝ) / 2) * Real.log t := by
  classical
  let D_quad : (Fin K → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * ∑ k : Fin K, ‖z k - θ₀ k‖ ^ 2
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  let θ₀r : Fin K → EuclideanSpace ℝ (Fin 2) := Function.update θ r 0
  let cGrad : ℝ := ∑ k ∈ G.neighborFinset r, fderiv ℝ gaussianLogPartition (pi_var k) e1
  let restQuad : ℝ := (1 / 2 : ℝ) * (θ₀ r 0) ^ 2 + (1 / 2 : ℝ) * (θ₀ r 1) ^ 2 +
    (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase r, ‖θ k - θ₀ k‖ ^ 2
  let restDual : ℝ := ∑ k : Fin K, ∑ i ∈ G.neighborFinset k,
    (⟪lam k i, θ₀r k - pi_var k⟫_ℝ + ⟪lam i k, pi_var k - θ₀r i⟫_ℝ)
  let restBreg : ℝ := (∑ k : Fin K, ∑ i ∈ G.neighborFinset k,
      if i = r then 0 else bregmanDivergence gaussianLogPartition (θ i) (pi_var k)) +
    ∑ k ∈ G.neighborFinset r,
      (-gaussianLogPartition (pi_var k) + fderiv ℝ gaussianLogPartition (pi_var k) (pi_var k))
  refine ⟨restQuad + restDual + c * restBreg, -θ₀ r 1 - c * cGrad, fun t _ ↦ ?_⟩
  set θt := Function.update θ r (!₂[(0 : ℝ), t])
  have hθt_split : ∀ k : Fin K, θt k = θ₀r k + if k = r then t • e1 else 0 := fun k ↦ by
    by_cases hk : k = r
    · subst hk; ext i; fin_cases i <;> simp [θt, θ₀r, e1]
    · simp [θt, θ₀r, hk]
  have hD : D_quad θt = restQuad + (1 / 2 : ℝ) * t ^ 2 - θ₀ r 1 * t := by
    dsimp only [D_quad, restQuad]
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ ‖θt k - θ₀ k‖ ^ 2) (Finset.mem_univ r),
      show ‖θt r - θ₀ r‖ ^ 2 = (θ₀ r 0) ^ 2 + (t - θ₀ r 1) ^ 2 from by
        rw [show θt r = !₂[(0 : ℝ), t] from Function.update_self r _ θ, euclideanSpace_fin2_norm_sq]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring,
      Finset.sum_congr rfl fun k hk ↦ show ‖θt k - θ₀ k‖ ^ 2 = ‖θ k - θ₀ k‖ ^ 2 by
        dsimp only [θt]; rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]]; ring
  have hdual_sum : ∑ k : Fin K, ∑ i ∈ G.neighborFinset k,
      (⟪lam k i, θt k - pi_var k⟫_ℝ + ⟪lam i k, pi_var k - θt i⟫_ℝ) = restDual := by
    have he1 : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪v, t • e1⟫_ℝ = t * v 1 := fun v ↦ by
      rw [real_inner_smul_right, euclideanSpace_fin2_inner, show e1 0 = 0 from rfl,
        show e1 1 = 1 from rfl]; ring
    have hterm : ∀ k i : Fin K, (⟪lam k i, θt k - pi_var k⟫_ℝ + ⟪lam i k, pi_var k - θt i⟫_ℝ) =
        (⟪lam k i, θ₀r k - pi_var k⟫_ℝ + ⟪lam i k, pi_var k - θ₀r i⟫_ℝ) +
          ((if k = r then t * lam k i 1 else 0) - (if i = r then t * lam r k 1 else 0)) := by
      intro k i; rw [hθt_split k, hθt_split i]
      by_cases hk : k = r <;> by_cases hi : i = r <;> simp only [hk, hi, ↓reduceIte, add_zero,
        sub_zero, add_sub_assoc, inner_add_right, inner_sub_right, he1] <;>
        (try subst hk) <;> (try subst hi) <;> ring
    have hL : ∑ k : Fin K, ∑ i ∈ G.neighborFinset k, (if k = r then t * lam k i 1 else 0) =
        ∑ i ∈ G.neighborFinset r, t * lam r i 1 := by
      rw [Finset.sum_eq_single r (fun k _ hk ↦ by simp [hk]) fun h ↦ (h (Finset.mem_univ r)).elim]
      simp
    rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ hterm k i]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hL, sum_neighbor_ite_right]
    dsimp only [restDual]; simp only [Finset.sum_add_distrib]; ring
  have hbreg_r : ∀ k : Fin K, bregmanDivergence gaussianLogPartition (θt r) (pi_var k) =
      -(1 / 2 : ℝ) * Real.log t - t * fderiv ℝ gaussianLogPartition (pi_var k) e1 +
        (-gaussianLogPartition (pi_var k) +
          fderiv ℝ gaussianLogPartition (pi_var k) (pi_var k)) := fun k ↦ by
    rw [bregmanDivergence_def, show θt r = !₂[(0 : ℝ), t] from Function.update_self r _ θ,
      gaussianLogPartition_def, show (!₂[(0 : ℝ), t] : EuclideanSpace ℝ (Fin 2)) 0 = 0 from rfl,
      show (!₂[(0 : ℝ), t] : EuclideanSpace ℝ (Fin 2)) 1 = t from rfl, map_sub,
      show (!₂[(0 : ℝ), t] : EuclideanSpace ℝ (Fin 2)) = t • e1 from by
        ext i; fin_cases i <;> simp [e1], map_smul, smul_eq_mul]; ring
  have hbreg_sum : ∑ k : Fin K, ∑ i ∈ G.neighborFinset k,
      bregmanDivergence gaussianLogPartition (θt i) (pi_var k) =
      restBreg - t * cGrad - ((G.degree r : ℝ) / 2) * Real.log t := by
    rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        show bregmanDivergence gaussianLogPartition (θt i) (pi_var k) =
          (if i = r then 0 else bregmanDivergence gaussianLogPartition (θ i) (pi_var k)) +
            (if i = r then bregmanDivergence gaussianLogPartition (θt r) (pi_var k) else 0) by
          by_cases hi : i = r
          · subst hi; simp
          · simp [hi, θt]]
    simp only [Finset.sum_add_distrib]; rw [sum_neighbor_ite_right]
    simp only [hbreg_r, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul, ← Finset.mul_sum]
    dsimp only [restBreg, cGrad]; simp only [Finset.sum_add_distrib]; ring
  dsimp only [D_quad] at hD; rw [bregmanAdmmLagrangian_def, hD, hdual_sum, hbreg_sum]; ring

/-- **Nonlinearity of the Gaussian Log-Partition Bregman Penalty**: the left gradient is
non-affine, and along `θ r = !₂[0, t]` (`0 < t`) the stationarity derivative has
`-(c * G.degree r) / (2 * t)`, so when `0 < c` and `0 < G.degree r` it is non-affine in `t`. -/
theorem gaussianLogPartition_bregman_nonlinear {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] {c : ℝ} (hc : 0 < c) (r : Fin K) (hr : 0 < G.degree r)
    (θ θ₀ pi_var : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) :
    (∀ x y : EuclideanSpace ℝ (Fin 2), x 1 ≠ 0 → y 1 ≠ 0 →
      HasFDerivAt (fun z ↦ bregmanDivergence gaussianLogPartition z y)
        (innerSL ℝ (gaussianLogPartitionGrad x - gaussianLogPartitionGrad y)) x) ∧
    (∀ y : EuclideanSpace ℝ (Fin 2),
      let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun x ↦ gaussianLogPartitionGrad x - gaussianLogPartitionGrad y
      (1 / 2 : ℝ) • g !₂[0, 1] + (1 / 2 : ℝ) • g !₂[0, 3] ≠
        g ((1 / 2 : ℝ) • !₂[0, 1] + (1 / 2 : ℝ) • !₂[0, 3])) ∧
    (let D_quad : (Fin K → EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun z ↦ (1 / 2 : ℝ) * ∑ k : Fin K, ‖z k - θ₀ k‖ ^ 2
     let ϕ : ℝ → ℝ := fun t ↦ bregmanAdmmLagrangian G D_quad gaussianLogPartition c
       (Function.update θ r !₂[0, t]) pi_var lam
     ¬ ∃ a b : ℝ, ∀ t : ℝ, 0 < t → deriv ϕ t = a * t + b) := by
  refine ⟨fun x y hx hy ↦ hasFDerivAt_bregmanDivergence_gaussianLogPartition_left hx hy, ?_, ?_⟩
  · intro y g hEq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hEq
    rw [show ((1 / 2 : ℝ) • (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) +
        (1 / 2 : ℝ) • !₂[(0 : ℝ), 3]) = !₂[(0 : ℝ), 2] from by
      ext i; fin_cases i <;> norm_num] at h1
    simp only [g, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      gaussianLogPartitionGrad_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h1; linarith
  · dsimp only
    obtain ⟨C₀, κ, hslice⟩ := gaussianLogPartition_lagrangian_slice_eq G c θ θ₀ pi_var lam r
    set ϕ : ℝ → ℝ := fun τ ↦ bregmanAdmmLagrangian G
      (fun z ↦ (1 / 2 : ℝ) * ∑ k : Fin K, ‖z k - θ₀ k‖ ^ 2) gaussianLogPartition c
      (Function.update θ r !₂[0, τ]) pi_var lam
    have hderiv : ∀ t : ℝ, 0 < t → deriv ϕ t = t + κ - (c * (G.degree r : ℝ) / 2) * t⁻¹ := by
      intro t ht
      have hev : ϕ =ᶠ[nhds t] fun τ ↦
          C₀ + (1 / 2 : ℝ) * τ ^ 2 + κ * τ - (c * (G.degree r : ℝ) / 2) * Real.log τ := by
        filter_upwards [lt_mem_nhds ht] with τ hτ; exact hslice τ hτ
      have hpoly : HasDerivAt (fun τ : ℝ ↦ C₀ + (1 / 2 : ℝ) * τ ^ 2 + κ * τ)
          (0 + (1 / 2 : ℝ) * (2 * t) + κ) t := by
        convert ((hasDerivAt_const t C₀).add
          ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add ((hasDerivAt_id t).const_mul κ) using 1
        · ext τ; simp
        · norm_num
      rw [hev.deriv_eq]
      exact ((hpoly.sub ((Real.hasDerivAt_log ht.ne').const_mul
        (c * (G.degree r : ℝ) / 2))).deriv).trans (by ring)
    rintro ⟨a, b, hab⟩
    have h1 := (hab 1 one_pos).symm.trans (hderiv 1 one_pos)
    have h2 := (hab 2 (by norm_num)).symm.trans (hderiv 2 (by norm_num))
    have h3 := (hab 3 (by norm_num)).symm.trans (hderiv 3 (by norm_num))
    linarith [mul_pos hc (Nat.cast_pos.mpr hr)]

/-- Left-argument convexity of `bregmanDivergence` when `ε` is convex on `Set.univ`. -/
theorem convexOn_bregmanDivergence_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : E → ℝ} (hconv : ConvexOn ℝ univ ε) (y : E) :
    ConvexOn ℝ univ (fun x : E ↦ bregmanDivergence ε x y) := by
  rw [show (fun x : E ↦ bregmanDivergence ε x y) = fun x : E ↦
      ε x + ((-(fderiv ℝ ε y).toLinearMap) x + -(ε y - (fderiv ℝ ε y) y)) from
    funext fun x ↦ by rw [bregmanDivergence_def, map_sub]; simp; ring]
  exact hconv.add (((-(fderiv ℝ ε y).toLinearMap).convexOn convex_univ).add
    (convexOn_const _ convex_univ))

/-- Left-argument strict convexity of `bregmanDivergence` when `ε` is strictly convex. -/
theorem strictConvexOn_bregmanDivergence_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : E → ℝ} (hstrict : StrictConvexOn ℝ univ ε) (y : E) :
    StrictConvexOn ℝ univ (fun x : E ↦ bregmanDivergence ε x y) := by
  rw [show (fun x : E ↦ bregmanDivergence ε x y) = fun x : E ↦
      ε x + ((-(fderiv ℝ ε y).toLinearMap) x + -(ε y - (fderiv ℝ ε y) y)) from
    funext fun x ↦ by rw [bregmanDivergence_def, map_sub]; simp; ring]
  exact hstrict.add_convexOn (((-(fderiv ℝ ε y).toLinearMap).convexOn convex_univ).add
    (convexOn_const _ convex_univ))

private lemma convexOn_finset_sum {α E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (I : Finset α) {f : α → E → ℝ}
    (hf : ∀ a ∈ I, ConvexOn ℝ s (f a)) : ConvexOn ℝ s (fun x ↦ ∑ a ∈ I, f a x) := by
  classical
  induction I using Finset.cons_induction with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | cons a I _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a I)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- Convexity, nonnegativity, and zero characterization of the Bregman penalty term. -/
theorem prop2_bregmanPenalty_convex_and_pos {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] {ε : EuclideanSpace ℝ (Fin 2) → ℝ} (hdiff : Differentiable ℝ ε)
    (hstrict : StrictConvexOn ℝ univ ε) {c : ℝ} (hc : 0 < c)
    (pi_var : Fin K → EuclideanSpace ℝ (Fin 2)) :
    (∀ k : Fin K, StrictConvexOn ℝ univ (fun x ↦ bregmanDivergence ε x (pi_var k))) ∧
      ConvexOn ℝ univ (fun θ : Fin K → EuclideanSpace ℝ (Fin 2) ↦
        c * ∑ k : Fin K, ∑ i ∈ G.neighborFinset k, bregmanDivergence ε (θ i) (pi_var k)) ∧
      (∀ θ : Fin K → EuclideanSpace ℝ (Fin 2),
        0 ≤ c * ∑ k : Fin K, ∑ i ∈ G.neighborFinset k, bregmanDivergence ε (θ i) (pi_var k)) ∧
      (∀ θ : Fin K → EuclideanSpace ℝ (Fin 2),
        c * ∑ k : Fin K, ∑ i ∈ G.neighborFinset k, bregmanDivergence ε (θ i) (pi_var k) = 0 ↔
          ∀ k : Fin K, ∀ i ∈ G.neighborFinset k, θ i = pi_var k) := by
  have hbreg_pos : ∀ x y : EuclideanSpace ℝ (Fin 2), x ≠ y → 0 < bregmanDivergence ε x y :=
    fun x y hxy ↦ bregmanDivergence_pos_of_strictConvexOn hstrict (hdiff y) hxy
  have hbreg_nn : ∀ x y : EuclideanSpace ℝ (Fin 2), 0 ≤ bregmanDivergence ε x y :=
    fun x y ↦ bregmanDivergence_nonneg_of_convexOn hstrict.convexOn (hdiff y) x
  have hcomp (k i : Fin K) : ConvexOn ℝ univ
      (fun θ : Fin K → EuclideanSpace ℝ (Fin 2) ↦ bregmanDivergence ε (θ i) (pi_var k)) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦
      (convexOn_bregmanDivergence_left hstrict.convexOn (pi_var k)).2
        (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab⟩
  refine ⟨fun k ↦ strictConvexOn_bregmanDivergence_left hstrict (pi_var k),
    (convexOn_finset_sum convex_univ Finset.univ fun k _ ↦
      convexOn_finset_sum convex_univ (G.neighborFinset k) fun i _ ↦ hcomp k i).smul hc.le,
    fun θ ↦ mul_nonneg hc.le (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
      hbreg_nn (θ i) (pi_var k)), fun θ ↦ ?_⟩
  rw [mul_eq_zero, or_iff_right hc.ne', Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
    Finset.sum_nonneg fun i _ ↦ hbreg_nn (θ i) (pi_var k))]
  simp only [Finset.mem_univ, forall_const]
  refine forall_congr' fun k ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hbreg_nn (θ i) (pi_var k))]
  exact forall₂_congr fun i _ ↦
    ⟨fun hz ↦ by by_contra hne; linarith [hbreg_pos (θ i) (pi_var k) hne],
      fun heq ↦ by rw [heq, bregmanDivergence_self]⟩

/-- Second-derivative positivity of `x ↦ x * log x` and `x ↦ m * log (m / x)` on `Ioi 0`. -/
theorem prop2_kl_second_deriv_pos {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    deriv (deriv (fun x : ℝ ↦ x * Real.log x)) r = 1 / r ∧
      0 < deriv (deriv (fun x : ℝ ↦ x * Real.log x)) r ∧
      deriv (deriv (fun x : ℝ ↦ m * Real.log (m / x))) r = m / r ^ 2 ∧
      0 < deriv (deriv (fun x : ℝ ↦ m * Real.log (m / x))) r ∧
      StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ -Real.log x) := by
  have h_ev1 : deriv (fun x : ℝ ↦ x * Real.log x) =ᶠ[nhds r] fun x : ℝ ↦ Real.log x + 1 := by
    filter_upwards [lt_mem_nhds hr] with x hx; exact (Real.hasDerivAt_mul_log hx.ne').deriv
  have hd1 : deriv (deriv (fun x : ℝ ↦ x * Real.log x)) r = 1 / r := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log x + 1) (r⁻¹ + 0) r :=
      (Real.hasDerivAt_log hr.ne').add (hasDerivAt_const r 1)
    rw [h_ev1.deriv_eq, hd.deriv]; ring
  have h_ev2 : deriv (fun x : ℝ ↦ m * Real.log (m / x)) =ᶠ[nhds r] fun x : ℝ ↦ -(m * x⁻¹) := by
    filter_upwards [lt_mem_nhds hr] with x hx
    have hfun : (fun y : ℝ ↦ m * Real.log (m / y)) =ᶠ[nhds x]
        fun y : ℝ ↦ m * Real.log m - m * Real.log y := by
      filter_upwards [lt_mem_nhds hx] with y hy; rw [Real.log_div hm.ne' hy.ne', mul_sub]
    have hd : HasDerivAt (fun y : ℝ ↦ m * Real.log m - m * Real.log y) (0 - m * x⁻¹) x :=
      (hasDerivAt_const x (m * Real.log m)).sub ((Real.hasDerivAt_log hx.ne').const_mul m)
    rw [hfun.deriv_eq, hd.deriv, zero_sub]
  have hd2 : deriv (deriv (fun x : ℝ ↦ m * Real.log (m / x))) r = m / r ^ 2 := by
    have hd : HasDerivAt (fun x : ℝ ↦ -(m * x⁻¹)) (-(m * -(r ^ 2)⁻¹)) r :=
      ((hasDerivAt_inv hr.ne').const_mul m).neg
    rw [h_ev2.deriv_eq, hd.deriv]; ring
  refine ⟨hd1, hd1 ▸ div_pos one_pos hr, hd2, hd2 ▸ div_pos hm (sq_pos_of_pos hr),
    strictConcaveOn_log_Ioi.neg⟩

/-- Global consensus equivalence of `admmLinkConstraint` on a connected network without
isolated vertices. -/
theorem prop2_admmLinkConstraint_iff_consensus {K : ℕ} {E : Type*} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (hG : G.Connected)
    (hdeg : ∀ k : Fin K, (G.neighborFinset k).Nonempty) (θ pi_var : Fin K → E) :
    admmLinkConstraint G θ pi_var ↔ ∀ k i : Fin K, θ k = θ i ∧ pi_var k = θ i := by
  constructor
  · intro hlink
    have hadj_eq : ∀ u v : Fin K, G.Adj u v → θ u = θ v := fun u v huv ↦ by
      obtain ⟨hu_eq, hv_eq⟩ := hlink u v ((G.mem_neighborFinset u v).mpr huv)
      exact hu_eq.trans hv_eq.symm
    have hwalk_eq : ∀ {u v : Fin K}, G.Walk u v → θ u = θ v := by
      intro u v w; induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih
    intro k i; obtain ⟨w⟩ := hG.preconnected k i; obtain ⟨j, hj⟩ := hdeg k
    exact ⟨hwalk_eq w, (hlink k j hj).1.symm.trans (hwalk_eq w)⟩
  · intro hcons k i _; exact ⟨(hcons k k).2.symm, (hcons k i).1.symm.trans (hcons k k).2.symm⟩

/-- Global message recovery from `K`-th root consensus beliefs. -/
theorem prop2_consensus_global_message_recovery {K : ℕ} [NeZero K]
    {μ_user : Fin K → ℝ → ℝ} {s : ℝ} (hpos : ∀ k : Fin K, 0 < μ_user k s) :
    (∏ _k : Fin K, (cooperativeGlobalMessage μ_user s) ^ ((K : ℝ)⁻¹)) =
      cooperativeGlobalMessage μ_user s := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hg_pos : 0 < cooperativeGlobalMessage μ_user s := cooperativeGlobalMessage_pos hpos
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le, inv_mul_cancel₀ hK, Real.rpow_one]

end Papers.arxiv_1710_08590
