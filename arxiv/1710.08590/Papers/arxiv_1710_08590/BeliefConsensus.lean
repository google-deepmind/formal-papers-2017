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

public import PaperLib.Combinatorics.SpectralGraph.MetropolisWalk
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Distributed Belief Consensus and Linear Consensus Spectral Theory

Formalizes the Section V preamble and Section V.A linear consensus spectral theory of
`arXiv:1710.08590v1` under standard Lean axioms: cooperative messages and 2D Gaussian natural
parameters (`gaussianNaturalParam`), `euclideanSpace_sum_apply`, standard and Metropolis belief
consensus steps, exact identification of `metropolisWeight` with `SimpleGraph.metropolisMatrix`,
fixed-point consensus characterization, single-step MSE contraction, spectral exponential
convergence for symmetric doubly stochastic matrices
(`exists_rate_consensusMSE_linearConsensusStep`, `tendsto_consensusMSE_linearConsensusStep`,
`tendsto_linearConsensusStep`), and existence of positive diagonal Metropolis weights on connected
non-regular graphs. See `Papers.arxiv_1710_08590.BeliefConsensusRepair` for Metropolis
convergence, $K_2$/$C_6$ oscillation disproofs, Xiao–Boyd–Lall's `+1` repair, noisy-link
consensus, cached link-failure recovery, and the 6-user cooperative witness.
-/

public section

open Filter Matrix Set SimpleGraph
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_1710_08590

/-! ### Section V Preamble: Cooperative Messages and Gaussian Natural Parameters -/

/-- Coordinate-wise evaluation of a finite sum in `EuclideanSpace ℝ (Fin n)`. -/
theorem euclideanSpace_sum_apply {α : Type*} {n : ℕ} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin n)) (i : Fin n) : (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by simp

/-- Local user message obtained by multiplying $L$ channel-tap factor messages. -/
noncomputable def userLocalMessage {L : ℕ} (μ_psi : Fin L → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∏ l : Fin L, μ_psi l s

/-- Definitional unfolding of `userLocalMessage`. -/
theorem userLocalMessage_def {L : ℕ} (μ_psi : Fin L → ℝ → ℝ) (s : ℝ) :
    userLocalMessage μ_psi s = ∏ l : Fin L, μ_psi l s := by rfl

/-- Positivity of `userLocalMessage` when every tap factor message is positive. -/
theorem userLocalMessage_pos {L : ℕ} {μ_psi : Fin L → ℝ → ℝ} {s : ℝ}
    (hpos : ∀ l : Fin L, 0 < μ_psi l s) : 0 < userLocalMessage μ_psi s :=
  Finset.prod_pos fun l _ ↦ hpos l

/-- Centralized global cooperative message multiplying all $K$ users' messages. -/
noncomputable def cooperativeGlobalMessage {K : ℕ} (μ_user : Fin K → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∏ k : Fin K, μ_user k s

/-- Definitional unfolding of `cooperativeGlobalMessage`. -/
theorem cooperativeGlobalMessage_def {K : ℕ} (μ_user : Fin K → ℝ → ℝ) (s : ℝ) :
    cooperativeGlobalMessage μ_user s = ∏ k : Fin K, μ_user k s := by rfl

/-- Positivity of `cooperativeGlobalMessage` when every local message is positive. -/
theorem cooperativeGlobalMessage_pos {K : ℕ} {μ_user : Fin K → ℝ → ℝ} {s : ℝ}
    (hpos : ∀ k : Fin K, 0 < μ_user k s) : 0 < cooperativeGlobalMessage μ_user s :=
  Finset.prod_pos fun k _ ↦ hpos k

/-- Factorization of the centralized global cooperative message across $K$ users and $L$ taps. -/
theorem cooperativeGlobalMessage_userLocalMessage {K L : ℕ}
    (μ_psi : Fin K → Fin L → ℝ → ℝ) (s : ℝ) :
    cooperativeGlobalMessage (fun k ↦ userLocalMessage (μ_psi k)) s =
      ∏ k : Fin K, ∏ l : Fin L, μ_psi k l s := by rfl

/-- 2D Gaussian natural parameter vector `[m / v, 1 / v]`. -/
noncomputable def gaussianNaturalParam (m v : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[m / v, 1 / v]

/-- Definitional unfolding of `gaussianNaturalParam`. -/
theorem gaussianNaturalParam_def (m v : ℝ) : gaussianNaturalParam m v = !₂[m / v, 1 / v] := by rfl

/-- First natural parameter coordinate `m / v`. -/
@[simp, grind =]
theorem gaussianNaturalParam_zero (m v : ℝ) : gaussianNaturalParam m v 0 = m / v := by rfl

/-- Second natural parameter coordinate `1 / v` (precision). -/
@[simp, grind =]
theorem gaussianNaturalParam_one (m v : ℝ) : gaussianNaturalParam m v 1 = 1 / v := by rfl

/-- Mean recovery `θ 0 / θ 1` from a Gaussian natural parameter vector. -/
noncomputable def gaussianMeanOfParam (θ : EuclideanSpace ℝ (Fin 2)) : ℝ := θ 0 / θ 1

/-- Definitional unfolding of `gaussianMeanOfParam`. -/
theorem gaussianMeanOfParam_def (θ : EuclideanSpace ℝ (Fin 2)) :
    gaussianMeanOfParam θ = θ 0 / θ 1 := by rfl

/-- Variance recovery `1 / θ 1` from a Gaussian natural parameter vector. -/
noncomputable def gaussianVarOfParam (θ : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 / θ 1

/-- Definitional unfolding of `gaussianVarOfParam`. -/
theorem gaussianVarOfParam_def (θ : EuclideanSpace ℝ (Fin 2)) :
    gaussianVarOfParam θ = 1 / θ 1 := by rfl

/-- Recovering the mean from `gaussianNaturalParam m v` when `v ≠ 0`. -/
@[simp, grind =]
theorem gaussianMeanOfParam_gaussianNaturalParam (m : ℝ) {v : ℝ} (hv : v ≠ 0) :
    gaussianMeanOfParam (gaussianNaturalParam m v) = m := by
  simp only [gaussianMeanOfParam, gaussianNaturalParam_zero, gaussianNaturalParam_one]
  rw [div_div_div_cancel_right₀ hv, div_one]

/-- Recovering the variance from `gaussianNaturalParam m v`. -/
@[simp, grind =]
theorem gaussianVarOfParam_gaussianNaturalParam (m v : ℝ) :
    gaussianVarOfParam (gaussianNaturalParam m v) = v := by simp [gaussianVarOfParam]

/-- Reconstructing a natural parameter vector from its recovered mean and variance. -/
theorem gaussianNaturalParam_recovery {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ 1 ≠ 0) :
    gaussianNaturalParam (gaussianMeanOfParam θ) (gaussianVarOfParam θ) = θ := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, gaussianNaturalParam_zero, gaussianMeanOfParam, gaussianVarOfParam]
    field_simp
  · simp [Fin.mk_one, gaussianNaturalParam_one, gaussianVarOfParam]

/-- Unnormalized exponential-family Gaussian kernel `exp (θ 0 * s - (1 / 2) * θ 1 * s ^ 2)`. -/
noncomputable def gaussianNatKernel (θ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  Real.exp (θ 0 * s - (1 / 2 : ℝ) * θ 1 * s ^ 2)

/-- Definitional unfolding of `gaussianNatKernel`. -/
theorem gaussianNatKernel_def (θ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    gaussianNatKernel θ s = Real.exp (θ 0 * s - (1 / 2 : ℝ) * θ 1 * s ^ 2) := by rfl

/-- Every Gaussian natural-parameter kernel takes strictly positive values. -/
theorem gaussianNatKernel_pos (θ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    0 < gaussianNatKernel θ s := Real.exp_pos _

/-- Continuity of `gaussianNatKernel · s` in the natural parameter vector. -/
theorem continuous_gaussianNatKernel (s : ℝ) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ gaussianNatKernel θ s) :=
  Real.continuous_exp.comp
    (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).mul continuous_const).sub
      ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).mul continuous_const))

/-- Relation between `gaussianNatKernel (gaussianNaturalParam m v) s` and quadratic Gaussians. -/
theorem gaussianNatKernel_gaussianNaturalParam_mul_exp (m : ℝ) {v : ℝ} (hv : v ≠ 0) (s : ℝ) :
    gaussianNatKernel (gaussianNaturalParam m v) s * Real.exp (-m ^ 2 / (2 * v)) =
      Real.exp (-(s - m) ^ 2 / (2 * v)) := by
  rw [gaussianNatKernel_def, gaussianNaturalParam_zero, gaussianNaturalParam_one, ← Real.exp_add]
  congr 1; field_simp; ring

/-- Multiplying $K$ Gaussian natural-parameter kernels adds their natural parameter vectors. -/
theorem prod_gaussianNatKernel {K : ℕ} (θ : Fin K → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    (∏ k : Fin K, gaussianNatKernel (θ k) s) = gaussianNatKernel (∑ k : Fin K, θ k) s := by
  simp only [gaussianNatKernel_def, ← Real.exp_sum, euclideanSpace_sum_apply]
  congr 1; simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Raising a Gaussian natural-parameter kernel to `r` scales its parameter by `r`. -/
theorem rpow_gaussianNatKernel (θ : EuclideanSpace ℝ (Fin 2)) (r s : ℝ) :
    (gaussianNatKernel θ s) ^ r = gaussianNatKernel (r • θ) s := by
  rw [gaussianNatKernel_def, ← Real.exp_mul, gaussianNatKernel_def]
  congr 1; simp only [PiLp.smul_apply, smul_eq_mul]; ring

/-- The $K$-th root of the product of $K$ Gaussian kernels has parameter equal to their mean. -/
theorem rpow_inv_card_prod_gaussianNatKernel {K : ℕ}
    (θ : Fin K → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    (∏ k : Fin K, gaussianNatKernel (θ k) s) ^ ((K : ℝ)⁻¹) =
      gaussianNatKernel ((K : ℝ)⁻¹ • ∑ k : Fin K, θ k) s := by
  rw [prod_gaussianNatKernel, rpow_gaussianNatKernel]

/-- Weighted multiplicative product of Gaussian natural-parameter kernels adds scaled vectors. -/
theorem mul_prod_rpow_gaussianNatKernel {ι : Type*} (S : Finset ι) (s wk : ℝ)
    (θk : EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ) (θ : ι → EuclideanSpace ℝ (Fin 2)) :
    gaussianNatKernel θk s ^ wk * ∏ i ∈ S, gaussianNatKernel (θ i) s ^ w i =
      gaussianNatKernel (wk • θk + ∑ i ∈ S, w i • θ i) s := by
  rw [rpow_gaussianNatKernel, Finset.prod_congr rfl fun i _ ↦ rpow_gaussianNatKernel (θ i) (w i) s]
  simp only [gaussianNatKernel_def, ← Real.exp_sum, ← Real.exp_add]; congr 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclideanSpace_sum_apply,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring

/-! ### Section V.A: Metropolis Weights, `MetropolisWalk` Bridge, and Linear Consensus -/

/-- Rewrites a diagonal-plus-neighbors sum as a full vertex sum when off-edge weights vanish. -/
theorem sum_neighborFinset_smul_eq_sum_univ {K : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (w : Fin K → Fin K → ℝ)
    (hw_zero : ∀ k i, i ≠ k → ¬ G.Adj k i → w k i = 0) (θ : Fin K → E) (k : Fin K) :
    w k k • θ k + ∑ i ∈ G.neighborFinset k, w k i • θ i = ∑ i : Fin K, w k i • θ i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; congr 1
  have hsub : G.neighborFinset k ⊆ Finset.univ.erase k := fun i hi ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset k i).mp hi).ne', Finset.mem_univ i⟩
  rw [← Finset.sum_subset hsub fun i hi hn ↦ ?_]
  rw [G.mem_neighborFinset] at hn; rw [hw_zero k i (Finset.mem_erase.mp hi).1 hn, zero_smul]

/-- Standard constant-rate multiplicative belief consensus recursion. -/
noncomputable def standardBeliefConsensusStep {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (η : ℝ) (ρ : Fin K → ℝ) (k : Fin K) : ℝ :=
  ρ k * ∏ i ∈ G.neighborFinset k, (ρ i / ρ k) ^ η

/-- Definitional unfolding of `standardBeliefConsensusStep`. -/
theorem standardBeliefConsensusStep_def {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (η : ℝ) (ρ : Fin K → ℝ) (k : Fin K) :
    standardBeliefConsensusStep G η ρ k = ρ k * ∏ i ∈ G.neighborFinset k, (ρ i / ρ k) ^ η := by
  rfl

/-- Any nonzero constant belief profile is a fixed point of `standardBeliefConsensusStep`. -/
theorem standardBeliefConsensusStep_const {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (η : ℝ) {c : ℝ} (hc : c ≠ 0) (k : Fin K) :
    standardBeliefConsensusStep G η (fun _ ↦ c) k = c := by
  simp [standardBeliefConsensusStep, div_self hc]

/-- Literal Metropolis weight matrix using `1 / max (G.degree k) (G.degree i)` on edges. -/
noncomputable def metropolisWeight {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k i : Fin K) : ℝ :=
  if i = k then 1 - ∑ i' ∈ G.neighborFinset k, (1 : ℝ) / (max (G.degree k) (G.degree i') : ℝ)
  else if G.Adj k i then (1 : ℝ) / (max (G.degree k) (G.degree i) : ℝ)
  else 0

/-- Definitional unfolding of `metropolisWeight`. -/
theorem metropolisWeight_def {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k i : Fin K) :
    metropolisWeight G k i =
      if i = k then 1 - ∑ i' ∈ G.neighborFinset k, (1 : ℝ) / (max (G.degree k) (G.degree i') : ℝ)
      else if G.Adj k i then (1 : ℝ) / (max (G.degree k) (G.degree i) : ℝ)
      else 0 := by rfl

/-- Diagonal entry of `metropolisWeight`. -/
@[simp, grind =]
theorem metropolisWeight_self {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (k : Fin K) :
    metropolisWeight G k k =
      1 - ∑ i' ∈ G.neighborFinset k, (1 : ℝ) / (max (G.degree k) (G.degree i') : ℝ) := by
  simp [metropolisWeight]

/-- Off-diagonal entry of `metropolisWeight` along an edge. -/
theorem metropolisWeight_of_adj {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    {k i : Fin K} (h : G.Adj k i) :
    metropolisWeight G k i = (1 : ℝ) / (max (G.degree k) (G.degree i) : ℝ) := by
  simp [metropolisWeight, h.ne', h]

/-- Vanishing of `metropolisWeight` between distinct non-adjacent vertices. -/
theorem metropolisWeight_of_not_adj {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    {k i : Fin K} (hne : i ≠ k) (h : ¬G.Adj k i) : metropolisWeight G k i = 0 := by
  simp [metropolisWeight, hne, h]

/-- Exact identification of `metropolisWeight G` with `SimpleGraph.metropolisMatrix`. -/
theorem metropolisWeight_eq_metropolisMatrix {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (k i : Fin K) : metropolisWeight G k i = G.metropolisMatrix k i := by
  by_cases hik : i = k
  · subst hik; rw [metropolisWeight_self, G.metropolisMatrix_apply_self]
    have hsub : G.neighborFinset i ⊆ Finset.univ.erase i := fun j hj ↦
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset i j).mp hj).ne', Finset.mem_univ j⟩
    rw [← Finset.sum_subset hsub fun j _ hn ↦ by
      rw [G.mem_neighborFinset] at hn; simp [adjMatrix_apply, hn]]
    exact congrArg (1 - ·) (Finset.sum_congr rfl fun j hj ↦ by
      simp [adjMatrix_apply, (G.mem_neighborFinset i j).mp hj])
  · rw [G.metropolisMatrix_apply_of_ne (Ne.symm hik)]
    by_cases hadj : G.Adj k i <;> simp [metropolisWeight, hik, hadj, adjMatrix_apply]

/-- Symmetry of `metropolisWeight`, inherited from `G.isSymm_metropolisMatrix`. -/
theorem metropolisWeight_symm {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k i : Fin K) : metropolisWeight G k i = metropolisWeight G i k := by
  simp_rw [metropolisWeight_eq_metropolisMatrix]; exact G.isSymm_metropolisMatrix.apply i k

/-- Nonnegativity of `metropolisWeight`, from `G.metropolisMatrix_mem_doublyStochastic`. -/
theorem metropolisWeight_nonneg {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k i : Fin K) : 0 ≤ metropolisWeight G k i := by
  rw [metropolisWeight_eq_metropolisMatrix]
  exact _root_.nonneg_of_mem_doublyStochastic G.metropolisMatrix_mem_doublyStochastic

/-- Row stochasticity of `metropolisWeight`. -/
@[simp, grind =]
theorem sum_metropolisWeight_right {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k : Fin K) : ∑ i : Fin K, metropolisWeight G k i = 1 := by
  simp_rw [metropolisWeight_eq_metropolisMatrix]
  exact _root_.sum_row_of_mem_doublyStochastic G.metropolisMatrix_mem_doublyStochastic k

/-- Column stochasticity of `metropolisWeight`. -/
@[simp]
theorem sum_metropolisWeight_left {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (i : Fin K) : ∑ k : Fin K, metropolisWeight G k i = 1 := by
  simp_rw [metropolisWeight_eq_metropolisMatrix]
  exact _root_.sum_col_of_mem_doublyStochastic G.metropolisMatrix_mem_doublyStochastic i

/-- Strict positivity of `metropolisWeight` on every edge. -/
theorem metropolisWeight_pos_of_adj {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    {k i : Fin K} (h : G.Adj k i) : 0 < metropolisWeight G k i := by
  rw [metropolisWeight_of_adj G h]
  have hdeg : 0 < G.degree k := Finset.card_pos.mpr ⟨i, (G.mem_neighborFinset k i).mpr h⟩
  exact div_pos one_pos (by exact_mod_cast lt_of_lt_of_le hdeg (le_max_left _ _))

/-- Diagonal weight plus neighbor weights sum to `1`. -/
theorem metropolisWeight_self_add_sum_neighborFinset {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (k : Fin K) :
    metropolisWeight G k k + ∑ i ∈ G.neighborFinset k, metropolisWeight G k i = 1 := by
  rw [metropolisWeight_self, Finset.sum_congr rfl fun i hi ↦
    metropolisWeight_of_adj G ((G.mem_neighborFinset k i).mp hi)]; ring

/-- Metropolis multiplicative belief consensus update. -/
noncomputable def metropolisBeliefConsensusStep {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (ρ : Fin K → ℝ) (k : Fin K) : ℝ :=
  (ρ k) ^ (metropolisWeight G k k) * ∏ i ∈ G.neighborFinset k, (ρ i) ^ (metropolisWeight G k i)

/-- Definitional unfolding of `metropolisBeliefConsensusStep`. -/
theorem metropolisBeliefConsensusStep_def {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (ρ : Fin K → ℝ) (k : Fin K) :
    metropolisBeliefConsensusStep G ρ k =
      (ρ k) ^ (metropolisWeight G k k) *
        ∏ i ∈ G.neighborFinset k, (ρ i) ^ (metropolisWeight G k i) := by rfl

/-- Linear matrix-weighted consensus step for any weight matrix `Q`. -/
noncomputable def linearConsensusStep {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : Matrix (Fin K) (Fin K) ℝ) (θ : Fin K → E) (k : Fin K) : E :=
  ∑ i : Fin K, Q k i • θ i

/-- Pointwise evaluation of `linearConsensusStep`. -/
@[simp, grind =]
theorem linearConsensusStep_apply {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : Matrix (Fin K) (Fin K) ℝ) (θ : Fin K → E) (k : Fin K) :
    linearConsensusStep Q θ k = ∑ i : Fin K, Q k i • θ i := by rfl

/-- Sum conservation under `linearConsensusStep` for doubly stochastic `Q`. -/
theorem sum_linearConsensusStep {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : Q ∈ doublyStochastic ℝ (Fin K)) (θ : Fin K → E) :
    ∑ k : Fin K, linearConsensusStep Q θ k = ∑ k : Fin K, θ k := by
  simp only [linearConsensusStep_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_smul, _root_.sum_col_of_mem_doublyStochastic hQ i, one_smul]

/-- Gaussian natural-parameter linear consensus update. -/
noncomputable def metropolisParamConsensusStep {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (θ : Fin K → E) (k : Fin K) : E :=
  metropolisWeight G k k • θ k + ∑ i ∈ G.neighborFinset k, metropolisWeight G k i • θ i

/-- Definitional unfolding of `metropolisParamConsensusStep`. -/
theorem metropolisParamConsensusStep_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (θ : Fin K → E) (k : Fin K) :
    metropolisParamConsensusStep G θ k =
      metropolisWeight G k k • θ k +
        ∑ i ∈ G.neighborFinset k, metropolisWeight G k i • θ i := by rfl

/-- Full-sum representation of `metropolisParamConsensusStep`. -/
theorem metropolisParamConsensusStep_eq_sum_univ {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (θ : Fin K → E) (k : Fin K) :
    metropolisParamConsensusStep G θ k = ∑ i : Fin K, metropolisWeight G k i • θ i :=
  sum_neighborFinset_smul_eq_sum_univ G (metropolisWeight G)
    (fun _ _ hne hn ↦ metropolisWeight_of_not_adj G hne hn) θ k

/-- Function equality `metropolisParamConsensusStep G = linearConsensusStep G.metropolisMatrix`. -/
theorem metropolisParamConsensusStep_eq_linearConsensusStep {K : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] :
    (metropolisParamConsensusStep G : (Fin K → E) → Fin K → E) =
      linearConsensusStep G.metropolisMatrix := by
  ext θ k; rw [metropolisParamConsensusStep_eq_sum_univ, linearConsensusStep_apply]
  simp_rw [metropolisWeight_eq_metropolisMatrix]

/-- One step of `metropolisBeliefConsensusStep` on Gaussian kernels matches parameter update. -/
theorem metropolisBeliefConsensusStep_gaussianNatKernel {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (θ : Fin K → EuclideanSpace ℝ (Fin 2)) (s : ℝ) (k : Fin K) :
    metropolisBeliefConsensusStep G (fun i ↦ gaussianNatKernel (θ i) s) k =
      gaussianNatKernel (metropolisParamConsensusStep G θ k) s :=
  mul_prod_rpow_gaussianNatKernel _ s _ _ _ _

/-- Multi-step correspondence between `metropolisBeliefConsensusStep` and parameter updates. -/
theorem iterate_metropolisBeliefConsensusStep_gaussianNatKernel {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) (s : ℝ) (p : ℕ) :
    (metropolisBeliefConsensusStep G)^[p] (fun i ↦ gaussianNatKernel (θ₀ i) s) =
      fun k ↦ gaussianNatKernel ((metropolisParamConsensusStep G)^[p] θ₀ k) s := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext k; exact metropolisBeliefConsensusStep_gaussianNatKernel G _ s k

/-- Exact sum conservation under one step of `metropolisParamConsensusStep`. -/
@[simp, grind =]
theorem sum_metropolisParamConsensusStep {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (θ : Fin K → E) :
    ∑ k : Fin K, metropolisParamConsensusStep G θ k = ∑ k : Fin K, θ k := by
  rw [metropolisParamConsensusStep_eq_linearConsensusStep]
  exact sum_linearConsensusStep G.metropolisMatrix_mem_doublyStochastic θ

/-- Exact sum conservation across `p` iterations of `metropolisParamConsensusStep`. -/
@[simp, grind =]
theorem sum_iterate_metropolisParamConsensusStep {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (p : ℕ) (θ₀ : Fin K → E) :
    ∑ k : Fin K, (metropolisParamConsensusStep G)^[p] θ₀ k = ∑ k : Fin K, θ₀ k := by
  induction p generalizing θ₀ with
  | zero => rfl
  | succ p ih => rw [Function.iterate_succ_apply, ih, sum_metropolisParamConsensusStep]

/-- Product invariance of `metropolisBeliefConsensusStep` on positive belief profiles. -/
theorem prod_metropolisBeliefConsensusStep {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] {ρ : Fin K → ℝ} (hρ : ∀ k : Fin K, 0 < ρ k) :
    ∏ k : Fin K, metropolisBeliefConsensusStep G ρ k = ∏ k : Fin K, ρ k := by
  have hpos : ∀ k, 0 < metropolisBeliefConsensusStep G ρ k := fun k ↦
    mul_pos (Real.rpow_pos_of_pos (hρ k) _)
      (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hρ i) _)
  rw [← Real.exp_log (Finset.prod_pos fun k _ ↦ hpos k),
    ← Real.exp_log (Finset.prod_pos fun k _ ↦ hρ k)]; congr 1
  rw [Real.log_prod fun k _ ↦ (hpos k).ne', Real.log_prod fun k _ ↦ (hρ k).ne']
  have hlog : ∀ k : Fin K, Real.log (metropolisBeliefConsensusStep G ρ k) =
      metropolisParamConsensusStep G (fun i ↦ Real.log (ρ i)) k := fun k ↦ by
    rw [metropolisBeliefConsensusStep, Real.log_mul (Real.rpow_pos_of_pos (hρ k) _).ne'
        (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hρ i) _).ne',
      Real.log_rpow (hρ k), Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (hρ i) _).ne',
      metropolisParamConsensusStep]
    simp [Real.log_rpow (hρ _), smul_eq_mul]
  simp_rw [hlog]; exact sum_metropolisParamConsensusStep G (fun i ↦ Real.log (ρ i))

private lemma mulVec_eq_one_const_of_symm_doublyStochastic {K : ℕ} (G : SimpleGraph (Fin K))
    (hG : G.Connected) {Q : Matrix (Fin K) (Fin K) ℝ} (hQ_ds : Q ∈ doublyStochastic ℝ (Fin K))
    (hQ_symm : Q.IsSymm) (hQ_adj : ∀ i j, G.Adj i j → 0 < Q i j) {v : Fin K → ℝ}
    (hv : Q *ᵥ v = (1 : ℝ) • v) (i j : Fin K) : v i = v j := by
  have hzero : ∑ a : Fin K, ∑ b : Fin K, Q a b * (v a - v b) ^ 2 = 0 := by
    have hq := dotProduct_self_sub_mulVec_of_symm_doublyStochastic hQ_ds hQ_symm v
    rw [hv, one_smul, sub_self] at hq; linarith
  have hnn : ∀ a b, 0 ≤ Q a b * (v a - v b) ^ 2 := fun a b ↦
    mul_nonneg (nonneg_of_mem_doublyStochastic hQ_ds) (sq_nonneg _)
  have hadj : ∀ a b, G.Adj a b → v a = v b := fun a b hab ↦ by
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun w _ ↦ hnn u w).mp hzero a (Finset.mem_univ a)
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hnn a w).mp ha b
      (Finset.mem_univ b)) with hq | hsq
    · linarith [hQ_adj a b hab]
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  obtain ⟨w⟩ := hG.preconnected i j
  induction w with
  | nil => rfl
  | @cons a b c hab _ ih => exact (hadj a b hab).trans ih

/-- Connected-graph fixed-point consensus characterization for 2D natural parameters. -/
theorem metropolisParamConsensusStep_fixedPoint_iff_consensus {K : ℕ}
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hG : G.Connected)
    (θ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    metropolisParamConsensusStep G θ = θ ↔ ∀ k i : Fin K, θ k = θ i := by
  refine ⟨fun hfix k i ↦ ?_, fun hcons ↦ funext fun k ↦ ?_⟩
  · ext d
    have hv : G.metropolisMatrix *ᵥ (fun u ↦ θ u d) = (1 : ℝ) • (fun u ↦ θ u d) := by
      ext u; simpa [metropolisParamConsensusStep_eq_linearConsensusStep, linearConsensusStep_apply,
        euclideanSpace_sum_apply, Matrix.mulVec, dotProduct, smul_eq_mul] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v d) (congr_fun hfix u)
    exact mulVec_eq_one_const_of_symm_doublyStochastic G hG G.metropolisMatrix_mem_doublyStochastic
      G.isSymm_metropolisMatrix (fun a b hab ↦
        (metropolisWeight_eq_metropolisMatrix G a b) ▸ metropolisWeight_pos_of_adj G hab) hv k i
  · rw [metropolisParamConsensusStep_eq_sum_univ,
      Finset.sum_congr rfl fun i _ ↦ by rw [hcons i k], ← Finset.sum_smul,
      sum_metropolisWeight_right, one_smul]

/-- Global arithmetic-mean parameter and `K`-th root global message recovery at consensus. -/
theorem consensus_eq_avg_and_global_message_rpow {K : ℕ} [NeZero K]
    {θ θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)} (hcons : ∀ k i : Fin K, θ k = θ i)
    (hsum : ∑ k : Fin K, θ k = ∑ k : Fin K, θ₀ k) (k : Fin K) (s : ℝ) :
    θ k = (K : ℝ)⁻¹ • ∑ i : Fin K, θ₀ i ∧
      gaussianNatKernel (θ k) s =
        (cooperativeGlobalMessage (fun i ↦ gaussianNatKernel (θ₀ i)) s) ^ ((K : ℝ)⁻¹) := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hsum_eq : ∑ i : Fin K, θ i = (K : ℝ) • θ k := by
    rw [Finset.sum_congr rfl fun i _ ↦ hcons i k]; simp [Nat.cast_smul_eq_nsmul]
  have hθk : θ k = (K : ℝ)⁻¹ • ∑ i : Fin K, θ₀ i := by rw [← hsum, hsum_eq, inv_smul_smul₀ hK]
  exact ⟨hθk, by rw [hθk, cooperativeGlobalMessage_def, rpow_inv_card_prod_gaussianNatKernel]⟩

/-- Consensus mean squared error (MSE) of local natural parameters. -/
noncomputable def consensusMSE {K : ℕ} (θ : Fin K → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k : Fin K, ‖θ k - (K : ℝ)⁻¹ • ∑ i : Fin K, θ i‖ ^ 2

/-- Definitional unfolding of `consensusMSE`. -/
theorem consensusMSE_def {K : ℕ} (θ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    consensusMSE θ = ∑ k : Fin K, ‖θ k - (K : ℝ)⁻¹ • ∑ i : Fin K, θ i‖ ^ 2 := by rfl

/-- Nonnegativity of `consensusMSE`. -/
theorem consensusMSE_nonneg {K : ℕ} (θ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ consensusMSE θ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `consensusMSE θ = 0` iff all users have reached exact parameter consensus. -/
theorem consensusMSE_eq_zero_iff {K : ℕ} [NeZero K]
    (θ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    consensusMSE θ = 0 ↔ ∀ k i : Fin K, θ k = θ i := by
  rw [consensusMSE_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, forall_const]
  refine ⟨fun h k i ↦ (h k).trans (h i).symm, fun hcons k ↦ ?_⟩
  have hsum : ∑ i : Fin K, θ i = (K : ℝ) • θ k := by
    rw [Finset.sum_congr rfl fun i _ ↦ hcons i k]; simp [Nat.cast_smul_eq_nsmul]
  rw [hsum, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne K))]

private lemma consensusMSE_eq_sum_dotProduct {K : ℕ} (θ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    consensusMSE θ = ∑ d : Fin 2, (fun k ↦ (θ k - (K : ℝ)⁻¹ • ∑ i : Fin K, θ i) d) ⬝ᵥ
      (fun k ↦ (θ k - (K : ℝ)⁻¹ • ∑ i : Fin K, θ i) d) := by
  rw [consensusMSE_def]; simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ ↦ by simp [dotProduct, sq]

private lemma linearConsensusStep_centered_coord {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q ∈ doublyStochastic ℝ (Fin K)) (θ : Fin K → EuclideanSpace ℝ (Fin 2))
    (d : Fin 2) (k : Fin K) :
    (linearConsensusStep Q θ k - (K : ℝ)⁻¹ • ∑ i : Fin K, linearConsensusStep Q θ i) d =
      (Q *ᵥ fun i ↦ (θ i - (K : ℝ)⁻¹ • ∑ j : Fin K, θ j) d) k := by
  rw [sum_linearConsensusStep hQ, linearConsensusStep_apply, PiLp.sub_apply,
    euclideanSpace_sum_apply]
  let m : ℝ := ((K : ℝ)⁻¹ • ∑ i : Fin K, θ i) d
  have hbar : m = ∑ i : Fin K, Q k i * m := by
    rw [← Finset.sum_mul, _root_.sum_row_of_mem_doublyStochastic hQ k, one_mul]
  change (∑ i : Fin K, (Q k i • θ i) d) - m = _
  rw [hbar, ← Finset.sum_sub_distrib]
  simp only [Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp [m]; ring

/-- Single-step consensus MSE contraction for any symmetric doubly stochastic matrix `Q`. -/
theorem consensusMSE_linearConsensusStep_le {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ_ds : Q ∈ doublyStochastic ℝ (Fin K)) (hQ_symm : Q.IsSymm)
    (θ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    consensusMSE (linearConsensusStep Q θ) ≤ consensusMSE θ := by
  let e : Fin 2 → Fin K → ℝ := fun d k ↦ (θ k - (K : ℝ)⁻¹ • ∑ i : Fin K, θ i) d
  rw [consensusMSE_eq_sum_dotProduct (linearConsensusStep Q θ), consensusMSE_eq_sum_dotProduct θ]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hcol : (fun k ↦ (linearConsensusStep Q θ k -
      (K : ℝ)⁻¹ • ∑ i : Fin K, linearConsensusStep Q θ i) d) = e d ᵥ* Q := by
    rw [← Matrix.mulVec_transpose, hQ_symm.eq]
    exact funext fun k ↦ linearConsensusStep_centered_coord hQ_ds θ d k
  change (fun k ↦ (linearConsensusStep Q θ k -
      (K : ℝ)⁻¹ • ∑ i : Fin K, linearConsensusStep Q θ i) d) ⬝ᵥ _ ≤ e d ⬝ᵥ e d
  rw [hcol]; exact vecMul_dotProduct_self_le_of_mem_doublyStochastic hQ_ds (e d)

/-- Single-step consensus MSE non-expansiveness for `metropolisParamConsensusStep`. -/
theorem consensusMSE_metropolisParamConsensusStep_le {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (θ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    consensusMSE (metropolisParamConsensusStep G θ) ≤ consensusMSE θ := by
  rw [metropolisParamConsensusStep_eq_linearConsensusStep]
  exact consensusMSE_linearConsensusStep_le G.metropolisMatrix_mem_doublyStochastic
    G.isSymm_metropolisMatrix θ

/-! ### Spectral Exponential Convergence (`Tendsto ... atTop (nhds 0)`) -/

/-- No `-1` eigenvectors exist for connected, aperiodic, symmetric doubly stochastic `Q`. -/
theorem mulVec_eq_neg_one_eq_zero_of_symm_doublyStochastic {K : ℕ} (G : SimpleGraph (Fin K))
    (hG : G.Connected) {Q : Matrix (Fin K) (Fin K) ℝ} (hQ_ds : Q ∈ doublyStochastic ℝ (Fin K))
    (hQ_symm : Q.IsSymm) (hQ_adj : ∀ i j, G.Adj i j → 0 < Q i j)
    (hQ_aper : ¬ G.IsBipartite ∨ ∃ k, 0 < Q k k) {v : Fin K → ℝ}
    (hv : Q *ᵥ v = (-1 : ℝ) • v) : v = 0 := by
  have hzero : ∑ a : Fin K, ∑ b : Fin K, Q a b * (v a + v b) ^ 2 = 0 := by
    have hq := dotProduct_self_add_mulVec_of_symm_doublyStochastic hQ_ds hQ_symm v
    rw [hv, neg_smul, one_smul, dotProduct_neg, add_neg_cancel] at hq; linarith
  have hnn : ∀ a b, 0 ≤ Q a b * (v a + v b) ^ 2 := fun a b ↦
    mul_nonneg (nonneg_of_mem_doublyStochastic hQ_ds) (sq_nonneg _)
  have hpos_neg : ∀ a b, 0 < Q a b → v b = -v a := fun a b hq_pos ↦ by
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun w _ ↦ hnn u w).mp hzero a (Finset.mem_univ a)
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hnn a w).mp ha b
      (Finset.mem_univ b)) with hq | hsq
    · linarith
    · linarith [sq_eq_zero_iff.mp hsq]
  have habs_eq : ∀ u w : Fin K, |v w| = |v u| := fun u w ↦ by
    obtain ⟨p⟩ := hG.preconnected u w; induction p with
    | nil => rfl
    | @cons a b c hab _ ih => rw [ih, hpos_neg a b (hQ_adj a b hab), abs_neg]
  rcases hQ_aper with hNBip | ⟨k, hk_pos⟩
  · by_contra hv_ne; obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hv_ne
    have hv_ne_all : ∀ u : Fin K, v u ≠ 0 := fun u ↦
      abs_ne_zero.mp ((habs_eq u₀ u).symm ▸ abs_ne_zero.mpr hu₀)
    refine hNBip ⟨Coloring.mk (fun u ↦ if 0 < v u then (0 : Fin 2) else 1) fun {u w} hadj ↦ ?_⟩
    have hvw : v w = -v u := hpos_neg u w (hQ_adj u w hadj)
    rcases lt_or_gt_of_ne (hv_ne_all u) with hlt | hgt
    · simp [not_lt.mpr hlt.le, show 0 < v w by linarith]
    · simp [hgt, not_lt.mpr (show v w < 0 by linarith).le]
  · have hvk : v k = 0 := by linarith [hpos_neg k k hk_pos]
    ext u; exact abs_eq_zero.mp ((habs_eq k u).trans (by simp [hvk]))

/-- Eigenvalue bounds and orthogonality data for a connected symmetric doubly stochastic `Q`. -/
theorem spectral_data_of_symm_doublyStochastic {K : ℕ} (G : SimpleGraph (Fin K))
    (hG : G.Connected) {Q : Matrix (Fin K) (Fin K) ℝ} (hQ_ds : Q ∈ doublyStochastic ℝ (Fin K))
    (hQ_symm : Q.IsSymm) (hQ_adj : ∀ i j, G.Adj i j → 0 < Q i j) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hQ_symm; let b := hH.eigenvectorBasis
    let μ := hH.eigenvalues
    (∀ j : Fin K, μ j ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ j : Fin K, ∑ i : Fin K, b j i = 0 → μ j < 1) ∧
    (∀ j : Fin K, ∑ i : Fin K, b j i ≠ 0 → ∀ x : Fin K → ℝ, ∑ i : Fin K, x i = 0 →
      ⟪b j, WithLp.toLp 2 x⟫_ℝ = 0) := by
  intro hH b μ; have : Nonempty (Fin K) := hG.nonempty
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have hIcc : ∀ j : Fin K, μ j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
    have hre : μ j = dotProduct (⇑(b j)) (Q *ᵥ ⇑(b j)) := by
      simpa only [RCLike.re_to_real, star_trivial] using hH.eigenvalues_eq j
    have hnorm : dotProduct (⇑(b j)) (⇑(b j)) = 1 := by
      rw [← show ⟪b j, b j⟫_ℝ = dotProduct (⇑(b j)) (⇑(b j)) by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm],
        real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
    exact ⟨by linarith [neg_dotProduct_le_mulVec_of_symm_doublyStochastic hQ_ds hQ_symm (⇑(b j))],
      by linarith [dotProduct_mulVec_le_of_symm_doublyStochastic hQ_ds hQ_symm (⇑(b j))]⟩
  refine ⟨hIcc, fun j hj_sum ↦ lt_of_le_of_ne (hIcc j).2 fun hμ1 ↦ ?_, fun j hj_ne x hx_sum ↦ ?_⟩
  · have heig1 : Q *ᵥ ⇑(b j) = (1 : ℝ) • ⇑(b j) := by
      have he := hH.mulVec_eigenvectorBasis j
      change Q *ᵥ ⇑(b j) = μ j • ⇑(b j) at he; rwa [hμ1] at he
    have hconst := mulVec_eq_one_const_of_symm_doublyStochastic G hG hQ_ds hQ_symm hQ_adj heig1
    let i₀ : Fin K := Classical.arbitrary (Fin K)
    have hsum_c : ∑ i : Fin K, b j i = (K : ℝ) * b j i₀ := by
      rw [Finset.sum_congr rfl fun i _ ↦ hconst i i₀]; simp [nsmul_eq_mul]
    exact b.orthonormal.ne_zero j (PiLp.ext fun i ↦
      (hconst i i₀).trans ((mul_eq_zero.mp (hj_sum ▸ hsum_c).symm).resolve_left hK))
  · have heig : Q *ᵥ ⇑(b j) = μ j • ⇑(b j) := hH.mulVec_eigenvectorBasis j
    have hsum_eig : μ j * ∑ i : Fin K, b j i = ∑ i : Fin K, b j i := by
      calc μ j * ∑ i : Fin K, b j i = ∑ i : Fin K, (Q *ᵥ ⇑(b j)) i := by
            simp_rw [heig]; simp [Finset.mul_sum, smul_eq_mul]
        _ = ∑ i : Fin K, b j i := _root_.sum_mulVec_of_mem_doublyStochastic hQ_ds
    have hμ1 : μ j = 1 := mul_right_cancel₀ hj_ne (by simpa only [one_mul] using hsum_eig)
    have heig1 : Q *ᵥ ⇑(b j) = (1 : ℝ) • ⇑(b j) := by rwa [hμ1] at heig
    have hconst := mulVec_eq_one_const_of_symm_doublyStochastic G hG hQ_ds hQ_symm hQ_adj heig1
    let i₀ : Fin K := Classical.arbitrary (Fin K)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    calc ∑ i : Fin K, b j i * x i = ∑ i : Fin K, b j i₀ * x i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hconst i i₀]
      _ = 0 := by rw [← Finset.mul_sum, hx_sum, mul_zero]

/-- Spectral consensus MSE contraction for affine damped steps `(1 - α) • 1 + α • Q`. -/
theorem consensusMSE_affine_linearConsensusStep_le {K : ℕ} [NeZero K]
    {Q : Matrix (Fin K) (Fin K) ℝ} (hQ_symm : Q.IsSymm) {α c : ℝ}
    (hQα_ds : ((1 - α) • 1 + α • Q) ∈ doublyStochastic ℝ (Fin K))
    (horth : let b := (Matrix.isHermitian_iff_isSymm.mpr hQ_symm).eigenvectorBasis
      ∀ j : Fin K, ∑ i : Fin K, b j i ≠ 0 → ∀ x : Fin K → ℝ, ∑ i : Fin K, x i = 0 →
        ⟪b j, WithLp.toLp 2 x⟫_ℝ = 0)
    (hbound : let hH := Matrix.isHermitian_iff_isSymm.mpr hQ_symm
      ∀ j : Fin K, ∑ i : Fin K, hH.eigenvectorBasis j i = 0 → |1 - α + α * hH.eigenvalues j| ≤ c)
    (θ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    consensusMSE (linearConsensusStep ((1 - α) • 1 + α • Q) θ) ≤ c ^ 2 * consensusMSE θ := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hQ_symm
  let b := hH.eigenvectorBasis; let μ := hH.eigenvalues
  let Qα : Matrix (Fin K) (Fin K) ℝ := (1 - α) • 1 + α • Q
  have hvec : ∀ x : Fin K → ℝ, ∑ i : Fin K, x i = 0 →
      (Qα *ᵥ x) ⬝ᵥ (Qα *ᵥ x) ≤ c ^ 2 * (x ⬝ᵥ x) := fun x hx_sum ↦ by
    have hL : (Qα *ᵥ x) ⬝ᵥ (Qα *ᵥ x) = ‖WithLp.toLp 2 (Qα *ᵥ x)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    have hR : x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    rw [hL, hR, ← b.sum_sq_inner_right, ← b.sum_sq_inner_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have htoLp : WithLp.toLp 2 (Qα *ᵥ x) =
        (1 - α) • WithLp.toLp 2 x + α • WithLp.toLp 2 (Q *ᵥ x) := by
      ext i; simp [Qα, Matrix.add_mulVec, Matrix.smul_mulVec]
    have heig : ⟪b j, WithLp.toLp 2 (Q *ᵥ x)⟫_ℝ = μ j * ⟪b j, WithLp.toLp 2 x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      change (⇑(b j)) ⬝ᵥ (Q *ᵥ x) = μ j * (x ⬝ᵥ ⇑(b j))
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_symm.eq, hH.mulVec_eigenvectorBasis j,
        smul_dotProduct, smul_eq_mul, dotProduct_comm]
    have hinner : ⟪b j, WithLp.toLp 2 (Qα *ᵥ x)⟫_ℝ =
        (1 - α + α * μ j) * ⟪b j, WithLp.toLp 2 x⟫_ℝ := by
      rw [htoLp, inner_add_right, inner_smul_right, inner_smul_right, heig]; ring
    rw [hinner, mul_pow]
    by_cases hj : ∑ i : Fin K, b j i = 0
    · exact mul_le_mul_of_nonneg_right
        ((sq_abs (1 - α + α * μ j)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (hbound j hj) 2)
        (sq_nonneg _)
    · rw [horth j hj x hx_sum]; simp
  let e : Fin 2 → Fin K → ℝ := fun d k ↦ (θ k - (K : ℝ)⁻¹ • ∑ i : Fin K, θ i) d
  rw [consensusMSE_eq_sum_dotProduct (linearConsensusStep Qα θ), consensusMSE_eq_sum_dotProduct θ,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hcol : (fun k ↦ (linearConsensusStep Qα θ k -
      (K : ℝ)⁻¹ • ∑ i : Fin K, linearConsensusStep Qα θ i) d) = Qα *ᵥ e d :=
    funext fun k ↦ linearConsensusStep_centered_coord hQα_ds θ d k
  change (fun k ↦ (linearConsensusStep Qα θ k -
      (K : ℝ)⁻¹ • ∑ i : Fin K, linearConsensusStep Qα θ i) d) ⬝ᵥ _ ≤ c ^ 2 * (e d ⬝ᵥ e d)
  rw [hcol]; refine hvec (e d) ?_
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  simp only [e, PiLp.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, PiLp.smul_apply, smul_eq_mul, euclideanSpace_sum_apply]
  rw [← mul_assoc, mul_inv_cancel₀ hK, one_mul, sub_self]

/-- Exponential consensus MSE contraction for connected symmetric doubly stochastic `Q`. -/
theorem exists_rate_consensusMSE_linearConsensusStep {K : ℕ} (G : SimpleGraph (Fin K))
    (hG : G.Connected) {Q : Matrix (Fin K) (Fin K) ℝ} (hQ_ds : Q ∈ doublyStochastic ℝ (Fin K))
    (hQ_symm : Q.IsSymm) (hQ_adj : ∀ i j, G.Adj i j → 0 < Q i j)
    (hQ_aper : ¬ G.IsBipartite ∨ ∃ k, 0 < Q k k) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) (p : ℕ),
      consensusMSE ((linearConsensusStep Q)^[p] θ₀) ≤ ρ ^ (2 * p) * consensusMSE θ₀ := by
  have : Nonempty (Fin K) := hG.nonempty
  have : NeZero K := ⟨(Fin.pos_iff_nonempty.mpr ‹_›).ne'⟩
  let hH := Matrix.isHermitian_iff_isSymm.mpr hQ_symm
  let b := hH.eigenvectorBasis; let μ := hH.eigenvalues
  obtain ⟨hIcc, hlt1, horth⟩ := spectral_data_of_symm_doublyStochastic G hG hQ_ds hQ_symm hQ_adj
  let S : Finset (Fin K) := Finset.univ.filter fun j ↦ ∑ i : Fin K, b j i = 0
  have habs_lt : ∀ j ∈ S, |μ j| < 1 := fun j hj ↦ abs_lt.mpr
    ⟨lt_of_le_of_ne (hIcc j).1 fun hneg ↦ b.orthonormal.ne_zero j (PiLp.ext fun i ↦ congrFun
      (mulVec_eq_neg_one_eq_zero_of_symm_doublyStochastic G hG hQ_ds hQ_symm hQ_adj hQ_aper
        (hneg ▸ hH.mulVec_eigenvectorBasis j)) i), hlt1 j (Finset.mem_filter.mp hj).2⟩
  let ρ : ℝ := if hS : S.Nonempty then S.sup' hS (fun j ↦ |μ j|) else 0
  have hρ_mem : ρ ∈ Set.Ico (0 : ℝ) 1 := by
    by_cases hS : S.Nonempty
    · dsimp only [ρ]; rw [dite_eq_left hS]; obtain ⟨j₀, hj₀⟩ := hS
      exact ⟨(abs_nonneg (μ j₀)).trans (Finset.le_sup' (fun j ↦ |μ j|) hj₀),
        (Finset.sup'_lt_iff ⟨j₀, hj₀⟩).mpr habs_lt⟩
    · dsimp only [ρ]; rw [dite_eq_right hS]; simp
  have hρ_le : ∀ j ∈ S, |μ j| ≤ ρ := fun j hj ↦ by
    have hS : S.Nonempty := ⟨j, hj⟩
    dsimp only [ρ]; rw [dite_eq_left hS]; exact Finset.le_sup' (fun k ↦ |μ k|) hj
  have hQ1 : ((1 - (1 : ℝ)) • (1 : Matrix (Fin K) (Fin K) ℝ) + (1 : ℝ) • Q) = Q := by simp
  have hstep : ∀ θ, consensusMSE (linearConsensusStep Q θ) ≤ ρ ^ 2 * consensusMSE θ := fun θ ↦ by
    have hbound := consensusMSE_affine_linearConsensusStep_le hQ_symm (hQ1.symm ▸ hQ_ds) horth
      (fun j hj ↦ by
        simp only [sub_self, zero_add, one_mul]
        exact hρ_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)) θ
    rwa [hQ1] at hbound
  refine ⟨ρ, hρ_mem, fun θ₀ p ↦ ?_⟩
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    calc consensusMSE (linearConsensusStep Q ((linearConsensusStep Q)^[p] θ₀))
        ≤ ρ ^ 2 * consensusMSE ((linearConsensusStep Q)^[p] θ₀) := hstep _
      _ ≤ ρ ^ 2 * (ρ ^ (2 * p) * consensusMSE θ₀) := mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
      _ = ρ ^ (2 * (p + 1)) * consensusMSE θ₀ := by rw [← mul_assoc, ← pow_add]; ring_nf

/-- Asymptotic convergence `Tendsto ... atTop (nhds 0)` of MSE under `linearConsensusStep Q`. -/
theorem tendsto_consensusMSE_linearConsensusStep {K : ℕ} (G : SimpleGraph (Fin K))
    (hG : G.Connected) {Q : Matrix (Fin K) (Fin K) ℝ} (hQ_ds : Q ∈ doublyStochastic ℝ (Fin K))
    (hQ_symm : Q.IsSymm) (hQ_adj : ∀ i j, G.Adj i j → 0 < Q i j)
    (hQ_aper : ¬ G.IsBipartite ∨ ∃ k, 0 < Q k k) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun p ↦ consensusMSE ((linearConsensusStep Q)^[p] θ₀)) atTop (nhds 0) := by
  obtain ⟨ρ, hρ, hbound⟩ :=
    exists_rate_consensusMSE_linearConsensusStep G hG hQ_ds hQ_symm hQ_adj hQ_aper
  have hρ2_lt : ρ ^ 2 < 1 := by rw [sq_lt_one_iff_abs_lt_one, abs_of_nonneg hρ.1]; exact hρ.2
  have hlim : Tendsto (fun p : ℕ ↦ (ρ ^ 2) ^ p * consensusMSE θ₀) atTop (nhds 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) hρ2_lt).mul_const
      (consensusMSE θ₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ consensusMSE_nonneg _) fun p ↦ by rw [← pow_mul]; exact hbound θ₀ p

/-- Userwise convergence of iterates under `linearConsensusStep Q` to the global average. -/
theorem tendsto_linearConsensusStep {K : ℕ} (G : SimpleGraph (Fin K)) (hG : G.Connected)
    {Q : Matrix (Fin K) (Fin K) ℝ} (hQ_ds : Q ∈ doublyStochastic ℝ (Fin K)) (hQ_symm : Q.IsSymm)
    (hQ_adj : ∀ i j, G.Adj i j → 0 < Q i j) (hQ_aper : ¬ G.IsBipartite ∨ ∃ k, 0 < Q k k)
    (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K) :
    Tendsto (fun p ↦ (linearConsensusStep Q)^[p] θ₀ k) atTop
      (nhds ((K : ℝ)⁻¹ • ∑ i : Fin K, θ₀ i)) := by
  have hmse := tendsto_consensusMSE_linearConsensusStep G hG hQ_ds hQ_symm hQ_adj hQ_aper θ₀
  have hsum : ∀ p : ℕ, ∑ i : Fin K, (linearConsensusStep Q)^[p] θ₀ i = ∑ i : Fin K, θ₀ i := by
    intro p; induction p with
    | zero => rfl
    | succ p ih => rw [Function.iterate_succ_apply', sum_linearConsensusStep hQ_ds, ih]
  have hsq_le : ∀ p : ℕ, ‖(linearConsensusStep Q)^[p] θ₀ k - (K : ℝ)⁻¹ • ∑ i : Fin K, θ₀ i‖ ^ 2 ≤
      consensusMSE ((linearConsensusStep Q)^[p] θ₀) := fun p ↦ by
    rw [← hsum p, consensusMSE_def]
    exact Finset.single_le_sum (f := fun j ↦ ‖(linearConsensusStep Q)^[p] θ₀ j -
      (K : ℝ)⁻¹ • ∑ i : Fin K, (linearConsensusStep Q)^[p] θ₀ i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hsqrt := (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmse
    (fun _ ↦ sq_nonneg _) hsq_le).sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hsqrt

/-- Every connected non-regular graph has at least one positive diagonal Metropolis weight. -/
theorem exists_pos_diag_metropolisWeight_of_not_isRegular {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (hG : G.Connected) (hNReg : ∀ d : ℕ, ¬ G.IsRegularOfDegree d) :
    ∃ k : Fin K, 0 < metropolisWeight G k k := by
  have : Nonempty (Fin K) := hG.nonempty
  have hex_adj : ∃ u v : Fin K, G.Adj u v ∧ G.degree u ≠ G.degree v := by
    by_contra hno; push Not at hno
    have hdeg_eq : ∀ u v : Fin K, G.degree u = G.degree v := fun u v ↦ by
      obtain ⟨w⟩ := hG.preconnected u v; induction w with
      | nil => rfl
      | @cons a b c hab _ ih => exact (hno a b hab).trans ih
    exact hNReg (G.degree (Classical.arbitrary (Fin K))) fun u ↦ hdeg_eq u _
  obtain ⟨u, v, huv, hne⟩ := hex_adj
  obtain ⟨k, i, hki, hdeg_lt⟩ : ∃ k i : Fin K, G.Adj k i ∧ G.degree k < G.degree i := by
    rcases lt_or_gt_of_ne hne with h | h; exacts [⟨u, v, huv, h⟩, ⟨v, u, huv.symm, h⟩]
  have hdk_pos : 0 < G.degree k := Finset.card_pos.mpr ⟨i, (G.mem_neighborFinset k i).mpr hki⟩
  have hdk_real : (0 : ℝ) < (G.degree k : ℝ) := Nat.cast_pos.mpr hdk_pos
  have hsum_lt : ∑ j ∈ G.neighborFinset k, (1 : ℝ) / (max (G.degree k) (G.degree j) : ℝ) < 1 := by
    calc ∑ j ∈ G.neighborFinset k, (1 : ℝ) / (max (G.degree k) (G.degree j) : ℝ)
        < ∑ _j ∈ G.neighborFinset k, (1 : ℝ) / (G.degree k : ℝ) :=
          Finset.sum_lt_sum (fun j _ ↦ one_div_le_one_div_of_le hdk_real
            (by exact_mod_cast le_max_left (G.degree k) (G.degree j)))
            ⟨i, (G.mem_neighborFinset k i).mpr hki, (one_div_lt_one_div
              (by exact_mod_cast lt_of_lt_of_le hdk_pos (le_max_left _ _)) hdk_real).mpr
              (by exact_mod_cast lt_max_of_lt_right hdeg_lt)⟩
      _ = 1 := by rw [Finset.sum_const, G.card_neighborFinset_eq_degree k, nsmul_eq_mul,
          mul_one_div_cancel hdk_real.ne']
  exact ⟨k, by rw [metropolisWeight_self]; linarith⟩

end Papers.arxiv_1710_08590
