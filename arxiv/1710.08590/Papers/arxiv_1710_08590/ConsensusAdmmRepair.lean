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

public import PaperLib.Optimization.PrimalDual.ConsensusADMM.Operator
public import Papers.arxiv_1710_08590.BregmanDuality

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Sign-Corrected Euclidean Consensus ADMM Repair (`arXiv:1710.08590v1`)

Formalizes the sign-corrected Euclidean consensus ADMM repair for Section V.B of
`arXiv:1710.08590v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Sign-corrected primal, auxiliary, and dual updates (`repairedAdmmThetaUpdate`,
   `repairedAdmmPiUpdate`, `repairedAdmmLambdaUpdate`, `repairedAdmmStep`).
2. Unique-minimizer completion-of-squares optimality (`localThetaObjective_sub_min`,
   `repairedAdmmThetaUpdate_isUniqueMin`, `localPiObjective_sub_min`,
   `repairedAdmmPiUpdate_isUniqueMin`).
3. Connected-graph fixed-point characterization and existence
   (`repairedAdmm_fixedPoint_iff_consensus_average`, `exists_fixedPoint_repairedAdmmStep`,
   `repairedAdmm_fixedPoint_global_message_recovery`), global exponential convergence on $K_2$
   (`repairedAdmm_converges_twoUser`), and the exact local subproblem bridge
   (`euclideanLocalSubproblem_bridge`) to `Optimization.admmLocalSubproblemObj`.
4. See `CooperativeAlgorithm3` for Section V.C Algorithm 3, adaptive penalty benchmark, and
communication overhead theorems.
-/

public section

open Filter Matrix PaperLib Set SimpleGraph
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_1710_08590

private lemma sum_closedNeighbor_comm {K : ℕ} {E : Type*} [AddCommGroup E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (f : Fin K → Fin K → E) :
    ∑ k : Fin K, ∑ i ∈ closedNeighborFinset G k, f k i =
      ∑ i : Fin K, ∑ k ∈ closedNeighborFinset G i, f k i := by
  simp_rw [fun k ↦ show ∑ i ∈ closedNeighborFinset G k, f k i =
      ∑ i : Fin K, if i ∈ closedNeighborFinset G k then f k i else 0 by
    rw [Finset.sum_ite_mem, Finset.univ_inter]]
  simp_rw [fun i ↦ show ∑ k ∈ closedNeighborFinset G i, f k i =
      ∑ k : Fin K, if i ∈ closedNeighborFinset G k then f k i else 0 by
    simp_rw [mem_closedNeighborFinset_comm, Finset.sum_ite_mem, Finset.univ_inter]]
  exact Finset.sum_comm

private lemma topFinTwo_closedNeighborFinset (k : Fin 2) :
    closedNeighborFinset (⊤ : SimpleGraph (Fin 2)) k = Finset.univ := by
  ext i; fin_cases k <;> fin_cases i <;> simp [mem_closedNeighborFinset]

private lemma topFinTwo_degree (k : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree k = 1 := by
  fin_cases k <;> simp [complete_graph_degree]

private def diffLamRow {E : Type*} [AddCommGroup E] (lam : Fin 2 → Fin 2 → E) : E :=
  (lam 0 0 + lam 0 1) - (lam 1 0 + lam 1 1)

/-! ### Section V.B Errata Repair: Sign-Corrected Euclidean Consensus ADMM -/

/-- Sign-corrected Euclidean consensus ADMM primal update using `- λ_{ki}` in the numerator. -/
noncomputable def repairedAdmmThetaUpdate {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ₀ pi_var : Fin K → E)
    (lam : Fin K → Fin K → E) (k : Fin K) : E :=
  (1 + c * ((G.degree k : ℝ) + 1))⁻¹ •
    (θ₀ k + ∑ i ∈ closedNeighborFinset G k, (c • pi_var i - lam k i))

/-- Definitional unfolding of `repairedAdmmThetaUpdate`. -/
theorem repairedAdmmThetaUpdate_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ₀ pi_var : Fin K → E)
    (lam : Fin K → Fin K → E) (k : Fin K) :
    repairedAdmmThetaUpdate G c θ₀ pi_var lam k = (1 + c * ((G.degree k : ℝ) + 1))⁻¹ •
      (θ₀ k + ∑ i ∈ closedNeighborFinset G k, (c • pi_var i - lam k i)) := by rfl

/-- Sign-corrected Euclidean consensus ADMM auxiliary update using `+ λ_{ik}` in the numerator. -/
noncomputable def repairedAdmmPiUpdate {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ_next : Fin K → E)
    (lam : Fin K → Fin K → E) (k : Fin K) : E :=
  (c * ((G.degree k : ℝ) + 1))⁻¹ • ∑ i ∈ closedNeighborFinset G k, (c • θ_next i + lam i k)

/-- Definitional unfolding of `repairedAdmmPiUpdate`. -/
theorem repairedAdmmPiUpdate_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ_next : Fin K → E)
    (lam : Fin K → Fin K → E) (k : Fin K) :
    repairedAdmmPiUpdate G c θ_next lam k = (c * ((G.degree k : ℝ) + 1))⁻¹ •
      ∑ i ∈ closedNeighborFinset G k, (c • θ_next i + lam i k) := by rfl

/-- Sign-corrected Euclidean consensus ADMM dual update `λ_{ki} + c • (θ_next k - pi_next i)`. -/
noncomputable def repairedAdmmLambdaUpdate {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (θ_next pi_next : Fin K → E) (lam : Fin K → Fin K → E) (k i : Fin K) : E :=
  lam k i + c • (θ_next k - pi_next i)

/-- Definitional unfolding of `repairedAdmmLambdaUpdate`. -/
theorem repairedAdmmLambdaUpdate_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (θ_next pi_next : Fin K → E) (lam : Fin K → Fin K → E) (k i : Fin K) :
    repairedAdmmLambdaUpdate c θ_next pi_next lam k i = lam k i + c • (θ_next k - pi_next i) := by
  rfl

/-- One full iteration of the sign-corrected Euclidean consensus ADMM updates. -/
noncomputable def repairedAdmmStep {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ₀ : Fin K → E)
    (state : (Fin K → E) × (Fin K → E) × (Fin K → Fin K → E)) :
    (Fin K → E) × (Fin K → E) × (Fin K → Fin K → E) :=
  let θ_next := repairedAdmmThetaUpdate G c θ₀ state.2.1 state.2.2
  let pi_next := repairedAdmmPiUpdate G c θ_next state.2.2
  (θ_next, pi_next, repairedAdmmLambdaUpdate c θ_next pi_next state.2.2)

/-- Definitional unfolding of `repairedAdmmStep`. -/
theorem repairedAdmmStep_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ₀ : Fin K → E)
    (state : (Fin K → E) × (Fin K → E) × (Fin K → Fin K → E)) :
    repairedAdmmStep G c θ₀ state =
      let θ_next := repairedAdmmThetaUpdate G c θ₀ state.2.1 state.2.2
      let pi_next := repairedAdmmPiUpdate G c θ_next state.2.2
      (θ_next, pi_next, repairedAdmmLambdaUpdate c θ_next pi_next state.2.2) := by rfl

/-- Local augmented quadratic subproblem objective for the sign-corrected primal update. -/
noncomputable def localThetaObjective {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (c : ℝ) (θ₀ pi_var : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K)
    (θ_k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖θ_k - θ₀ k‖ ^ 2 +
    ∑ i ∈ closedNeighborFinset G k, (⟪lam k i, θ_k - pi_var i⟫_ℝ + (c / 2) * ‖θ_k - pi_var i‖ ^ 2)

/-- Definitional unfolding of `localThetaObjective`. -/
theorem localThetaObjective_def {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (c : ℝ) (θ₀ pi_var : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K)
    (θ_k : EuclideanSpace ℝ (Fin 2)) :
    localThetaObjective G c θ₀ pi_var lam k θ_k = (1 / 2 : ℝ) * ‖θ_k - θ₀ k‖ ^ 2 +
      ∑ i ∈ closedNeighborFinset G k,
        (⟪lam k i, θ_k - pi_var i⟫_ℝ + (c / 2) * ‖θ_k - pi_var i‖ ^ 2) := by rfl

/-- Exact completion-of-squares optimality identity for `localThetaObjective`. -/
theorem localThetaObjective_sub_min {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    {c : ℝ} (θ₀ pi_var : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K)
    (hc : 1 + c * ((G.degree k : ℝ) + 1) ≠ 0) (θ_k : EuclideanSpace ℝ (Fin 2)) :
    localThetaObjective G c θ₀ pi_var lam k θ_k -
        localThetaObjective G c θ₀ pi_var lam k (repairedAdmmThetaUpdate G c θ₀ pi_var lam k) =
      ((1 + c * ((G.degree k : ℝ) + 1)) / 2) *
        ‖θ_k - repairedAdmmThetaUpdate G c θ₀ pi_var lam k‖ ^ 2 := by
  set a : ℝ := 1 + c * ((G.degree k : ℝ) + 1)
  set θ_star := repairedAdmmThetaUpdate G c θ₀ pi_var lam k
  set b := θ₀ k + ∑ i ∈ closedNeighborFinset G k, (c • pi_var i - lam k i)
  have hstar : a • θ_star = b := smul_inv_smul₀ hc b
  set δ := θ_k - θ_star
  have h1 : (1 / 2 : ℝ) * ‖θ_k - θ₀ k‖ ^ 2 - (1 / 2 : ℝ) * ‖θ_star - θ₀ k‖ ^ 2 =
      ⟪θ_star - θ₀ k, δ⟫_ℝ + (1 / 2 : ℝ) * ‖δ‖ ^ 2 := by
    rw [show θ_k - θ₀ k = (θ_star - θ₀ k) + δ by simp [δ], norm_add_sq_real]; ring
  have h2 : ∀ i ∈ closedNeighborFinset G k,
      (⟪lam k i, θ_k - pi_var i⟫_ℝ + (c / 2) * ‖θ_k - pi_var i‖ ^ 2) -
        (⟪lam k i, θ_star - pi_var i⟫_ℝ + (c / 2) * ‖θ_star - pi_var i‖ ^ 2) =
      ⟪lam k i + c • (θ_star - pi_var i), δ⟫_ℝ + (c / 2) * ‖δ‖ ^ 2 := fun i _ ↦ by
    rw [show θ_k - pi_var i = (θ_star - pi_var i) + δ by simp [δ], norm_add_sq_real,
      inner_add_right, inner_add_left, real_inner_smul_left]; ring
  rw [localThetaObjective_def, localThetaObjective_def, add_sub_add_comm, ← Finset.sum_sub_distrib,
    h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← sum_inner, Finset.sum_const,
    card_closedNeighborFinset, nsmul_eq_mul]
  have hlin_zero : ⟪θ_star - θ₀ k, δ⟫_ℝ +
      ⟪∑ i ∈ closedNeighborFinset G k, (lam k i + c • (θ_star - pi_var i)), δ⟫_ℝ = 0 := by
    rw [← inner_add_left, show (θ_star - θ₀ k) +
        ∑ i ∈ closedNeighborFinset G k, (lam k i + c • (θ_star - pi_var i)) =
          a • θ_star - b from by
        simp only [smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, b, a]
        rw [sum_closedNeighbor_smul_const, add_smul, one_smul]; abel, hstar, sub_self,
      inner_zero_left]
  push_cast; linarith

/-- Unique global optimality of `repairedAdmmThetaUpdate` for `localThetaObjective` when `0 < c`. -/
theorem repairedAdmmThetaUpdate_isUniqueMin {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] {c : ℝ} (hc : 0 < c) (θ₀ pi_var : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K)
    (θ_k : EuclideanSpace ℝ (Fin 2)) :
    localThetaObjective G c θ₀ pi_var lam k (repairedAdmmThetaUpdate G c θ₀ pi_var lam k) ≤
      localThetaObjective G c θ₀ pi_var lam k θ_k ∧
      (localThetaObjective G c θ₀ pi_var lam k θ_k =
        localThetaObjective G c θ₀ pi_var lam k (repairedAdmmThetaUpdate G c θ₀ pi_var lam k) ↔
        θ_k = repairedAdmmThetaUpdate G c θ₀ pi_var lam k) := by
  have ha : (0 : ℝ) < 1 + c * ((G.degree k : ℝ) + 1) := by positivity
  have hsub := localThetaObjective_sub_min G θ₀ pi_var lam k ha.ne' θ_k
  exact ⟨by linarith [show 0 ≤ ((1 + c * ((G.degree k : ℝ) + 1)) / 2) *
      ‖θ_k - repairedAdmmThetaUpdate G c θ₀ pi_var lam k‖ ^ 2 by positivity], by
    rw [← sub_eq_zero, hsub, mul_eq_zero, or_iff_right (by positivity),
      sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]⟩

/-- Local augmented quadratic subproblem objective for the sign-corrected auxiliary update. -/
noncomputable def localPiObjective {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (c : ℝ) (θ_next : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K)
    (pi_k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i ∈ closedNeighborFinset G k, (-⟪lam i k, pi_k⟫_ℝ + (c / 2) * ‖θ_next i - pi_k‖ ^ 2)

/-- Definitional unfolding of `localPiObjective`. -/
theorem localPiObjective_def {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (c : ℝ) (θ_next : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K)
    (pi_k : EuclideanSpace ℝ (Fin 2)) :
    localPiObjective G c θ_next lam k pi_k =
      ∑ i ∈ closedNeighborFinset G k, (-⟪lam i k, pi_k⟫_ℝ + (c / 2) * ‖θ_next i - pi_k‖ ^ 2) := by
  rfl

/-- Exact completion-of-squares optimality identity for `localPiObjective`. -/
theorem localPiObjective_sub_min {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    {c : ℝ} (hc : c ≠ 0) (θ_next : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K)
    (pi_k : EuclideanSpace ℝ (Fin 2)) :
    localPiObjective G c θ_next lam k pi_k -
        localPiObjective G c θ_next lam k (repairedAdmmPiUpdate G c θ_next lam k) =
      ((c * ((G.degree k : ℝ) + 1)) / 2) * ‖pi_k - repairedAdmmPiUpdate G c θ_next lam k‖ ^ 2 := by
  have ha_ne : c * ((G.degree k : ℝ) + 1) ≠ 0 := mul_ne_zero hc (by positivity)
  set a : ℝ := c * ((G.degree k : ℝ) + 1)
  set pi_star := repairedAdmmPiUpdate G c θ_next lam k
  set b := ∑ i ∈ closedNeighborFinset G k, (c • θ_next i + lam i k)
  have hstar : a • pi_star = b := smul_inv_smul₀ ha_ne b
  set δ := pi_k - pi_star
  have hterm : ∀ i ∈ closedNeighborFinset G k,
      (-⟪lam i k, pi_k⟫_ℝ + (c / 2) * ‖θ_next i - pi_k‖ ^ 2) -
        (-⟪lam i k, pi_star⟫_ℝ + (c / 2) * ‖θ_next i - pi_star‖ ^ 2) =
      ⟪c • pi_star - (c • θ_next i + lam i k), δ⟫_ℝ + (c / 2) * ‖δ‖ ^ 2 := fun i _ ↦ by
    rw [show θ_next i - pi_k = (θ_next i - pi_star) - δ by simp [δ], norm_sub_sq_real]
    nth_rw 1 [(add_sub_cancel pi_star pi_k).symm]
    simp only [inner_add_right, inner_sub_left, inner_add_left, real_inner_smul_left]; ring
  rw [localPiObjective_def, localPiObjective_def, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← sum_inner, Finset.sum_const,
    card_closedNeighborFinset, nsmul_eq_mul]
  have hlin_zero :
      ⟪∑ i ∈ closedNeighborFinset G k, (c • pi_star - (c • θ_next i + lam i k)), δ⟫_ℝ = 0 := by
    rw [Finset.sum_sub_distrib, sum_closedNeighbor_smul_const, hstar, sub_self, inner_zero_left]
  push_cast; linarith

/-- Unique global optimality of `repairedAdmmPiUpdate` for `localPiObjective` when `0 < c`. -/
theorem repairedAdmmPiUpdate_isUniqueMin {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    {c : ℝ} (hc : 0 < c) (θ_next : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K)
    (pi_k : EuclideanSpace ℝ (Fin 2)) :
    localPiObjective G c θ_next lam k (repairedAdmmPiUpdate G c θ_next lam k) ≤
      localPiObjective G c θ_next lam k pi_k ∧
      (localPiObjective G c θ_next lam k pi_k =
        localPiObjective G c θ_next lam k (repairedAdmmPiUpdate G c θ_next lam k) ↔
        pi_k = repairedAdmmPiUpdate G c θ_next lam k) := by
  have hsub := localPiObjective_sub_min G hc.ne' θ_next lam k pi_k
  exact ⟨by linarith [show 0 ≤ ((c * ((G.degree k : ℝ) + 1)) / 2) *
      ‖pi_k - repairedAdmmPiUpdate G c θ_next lam k‖ ^ 2 by positivity], by
    rw [← sub_eq_zero, hsub, mul_eq_zero, or_iff_right (by positivity),
      sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]⟩

/-- **Repaired Fixed-Point Characterization**: `(θ_star, pi_star, lam_star)` is a fixed point of
`repairedAdmmStep G c θ₀` iff all components equal `(K : ℝ)⁻¹ • ∑ i, θ₀ i` and `lam_star`
satisfies exact row/column flow balance. -/
theorem repairedAdmm_fixedPoint_iff_consensus_average {K : ℕ} [NeZero K] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    {c : ℝ} (hc : 0 < c) (θ₀ θ_star pi_star : Fin K → E) (lam_star : Fin K → Fin K → E) :
    repairedAdmmStep G c θ₀ (θ_star, pi_star, lam_star) = (θ_star, pi_star, lam_star) ↔
      (∀ k : Fin K, θ_star k = (K : ℝ)⁻¹ • ∑ i : Fin K, θ₀ i) ∧
      (∀ k : Fin K, pi_star k = (K : ℝ)⁻¹ • ∑ i : Fin K, θ₀ i) ∧
      (∀ k : Fin K, ∑ i ∈ closedNeighborFinset G k, lam_star k i = θ₀ k - θ_star k) ∧
      (∀ k : Fin K, ∑ i ∈ closedNeighborFinset G k, lam_star i k = 0) := by
  constructor
  · intro hfix
    have hθ : repairedAdmmThetaUpdate G c θ₀ pi_star lam_star = θ_star := congrArg Prod.fst hfix
    have hpi : repairedAdmmPiUpdate G c θ_star lam_star = pi_star := by
      have h1 := congrArg (fun s ↦ s.2.1) hfix; dsimp [repairedAdmmStep] at h1; rwa [hθ] at h1
    have hlam : repairedAdmmLambdaUpdate c θ_star pi_star lam_star = lam_star := by
      have h1 := congrArg (fun s ↦ s.2.2) hfix; dsimp [repairedAdmmStep] at h1; rwa [hθ, hpi] at h1
    have hθ_pi : ∀ k i : Fin K, θ_star k = pi_star i := fun k i ↦ sub_eq_zero.mp
      ((smul_eq_zero.mp (add_eq_left.mp
        ((repairedAdmmLambdaUpdate_def c θ_star pi_star lam_star k i).symm.trans
          (congr_fun (congr_fun hlam k) i)))).resolve_left hc.ne')
    have hcons : ∀ k i : Fin K, θ_star k = θ_star i ∧ pi_star k = θ_star i := fun k i ↦
      ⟨(hθ_pi k i).trans (hθ_pi i i).symm, (hθ_pi i k).symm⟩
    have hrow : ∀ k : Fin K, ∑ i ∈ closedNeighborFinset G k, lam_star k i = θ₀ k - θ_star k :=
      fun k ↦ by
        have ha : (0 : ℝ) < 1 + c * ((G.degree k : ℝ) + 1) := by positivity
        have hmul := congrArg ((1 + c * ((G.degree k : ℝ) + 1)) • ·) (congr_fun hθ k)
        rw [repairedAdmmThetaUpdate_def, smul_inv_smul₀ ha.ne', Finset.sum_sub_distrib,
          Finset.sum_congr rfl (fun i _ ↦ by rw [← hθ_pi k i]),
          sum_closedNeighbor_smul_const, add_smul, one_smul] at hmul
        exact eq_sub_of_add_eq' <| add_right_cancel (b := (c * ((G.degree k : ℝ) + 1)) • θ_star k)
          (by rw [add_right_comm, hmul.symm]; module)
    have hcol : ∀ k : Fin K, ∑ i ∈ closedNeighborFinset G k, lam_star i k = 0 := fun k ↦ by
      have ha : (0 : ℝ) < c * ((G.degree k : ℝ) + 1) := by positivity
      have hmul := congrArg ((c * ((G.degree k : ℝ) + 1)) • ·) (congr_fun hpi k)
      rw [repairedAdmmPiUpdate_def, smul_inv_smul₀ ha.ne', Finset.sum_add_distrib,
        Finset.sum_congr rfl (fun i _ ↦ by rw [hθ_pi i k]), sum_closedNeighbor_smul_const] at hmul
      exact add_eq_left.mp hmul
    have hsum_eq : ∑ k : Fin K, θ_star k = ∑ k : Fin K, θ₀ k := by
      have hdouble : ∑ k : Fin K, ∑ i ∈ closedNeighborFinset G k, lam_star k i = 0 := by
        rw [sum_closedNeighbor_comm]; exact Finset.sum_eq_zero fun i _ ↦ hcol i
      rw [Finset.sum_congr rfl (fun k _ ↦ show θ_star k = θ₀ k -
        ∑ i ∈ closedNeighborFinset G k, lam_star k i from by rw [hrow k]; abel),
        Finset.sum_sub_distrib, hdouble, sub_zero]
    have havg : ∀ k : Fin K, θ_star k = (K : ℝ)⁻¹ • ∑ i : Fin K, θ₀ i := fun k ↦ by
      have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
      rw [← hsum_eq, Finset.sum_congr rfl (fun i _ ↦ (hcons i k).1), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hK]
    exact ⟨havg, fun k ↦ (hcons k k).2.trans (havg k), hrow, hcol⟩
  · rintro ⟨hθ, hpi, hrow, hcol⟩
    have hθ_step : repairedAdmmThetaUpdate G c θ₀ pi_star lam_star = θ_star := by
      ext k; have ha : (0 : ℝ) < 1 + c * ((G.degree k : ℝ) + 1) := by positivity
      rw [repairedAdmmThetaUpdate_def, Finset.sum_sub_distrib, hrow k,
        Finset.sum_congr rfl (fun i _ ↦ show c • pi_star i = c • θ_star k by rw [hpi i, hθ k]),
        sum_closedNeighbor_smul_const, show θ₀ k + ((c * ((G.degree k : ℝ) + 1)) • θ_star k -
          (θ₀ k - θ_star k)) = (1 + c * ((G.degree k : ℝ) + 1)) • θ_star k from by
            rw [add_smul, one_smul]; abel, inv_smul_smul₀ ha.ne']
    have hpi_step : repairedAdmmPiUpdate G c θ_star lam_star = pi_star := by
      ext k; have ha : (0 : ℝ) < c * ((G.degree k : ℝ) + 1) := by positivity
      rw [repairedAdmmPiUpdate_def, Finset.sum_add_distrib, hcol k, add_zero,
        Finset.sum_congr rfl (fun i _ ↦ show c • θ_star i = c • pi_star k by rw [hθ i, hpi k]),
        sum_closedNeighbor_smul_const, inv_smul_smul₀ ha.ne']
    have hlam_step : repairedAdmmLambdaUpdate c θ_star pi_star lam_star = lam_star := by
      ext k i; simp [repairedAdmmLambdaUpdate_def, hθ k, hpi i]
    simp only [repairedAdmmStep_def, hθ_step, hpi_step, hlam_step]

private noncomputable def walkFlow {K : ℕ} {E : Type*} [AddCommGroup E]
    (G : SimpleGraph (Fin K)) (y : E) : ∀ {u v : Fin K}, G.Walk u v → Fin K → Fin K → E
  | _, _, .nil => 0
  | _, _, @SimpleGraph.Walk.cons _ _ a b _ _ w' => fun x z ↦
      (if x = a ∧ z = b then y else if x = b ∧ z = a then -y else 0) + walkFlow G y w' x z

private lemma walkFlow_skew {K : ℕ} {E : Type*} [AddCommGroup E] (G : SimpleGraph (Fin K))
    (y : E) : ∀ {u v : Fin K} (w : G.Walk u v) (x z : Fin K),
      walkFlow G y w z x = -walkFlow G y w x z
  | _, _, .nil, _, _ => by simp [walkFlow]
  | _, _, @SimpleGraph.Walk.cons _ _ a b _ hadj w', x, z => by
    dsimp only [walkFlow]; rw [walkFlow_skew G y w' x z]; have hne : a ≠ b := hadj.ne
    by_cases h1 : x = a ∧ z = b
    · rcases h1 with ⟨rfl, rfl⟩; simp [hne, hne.symm]; abel
    · by_cases h2 : x = b ∧ z = a
      · rcases h2 with ⟨rfl, rfl⟩; simp [hne, hne.symm]; abel
      · have h1' : ¬(z = a ∧ x = b) := fun h ↦ h2 ⟨h.2, h.1⟩
        have h2' : ¬(z = b ∧ x = a) := fun h ↦ h1 ⟨h.2, h.1⟩
        simp [h1, h2, h1', h2']

private lemma sum_neighborFinset_walkFlow {K : ℕ} {E : Type*} [AddCommGroup E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (y : E) :
    ∀ {u v : Fin K} (w : G.Walk u v) (k : Fin K),
      ∑ i ∈ G.neighborFinset k, walkFlow G y w k i =
        (if k = u then y else 0) - (if k = v then y else 0)
  | _, _, .nil, k => by simp [walkFlow]
  | _, _, @SimpleGraph.Walk.cons _ _ a b _ hadj w', k => by
    dsimp only [walkFlow]; rw [Finset.sum_add_distrib, sum_neighborFinset_walkFlow G y w' k]
    have hstep : ∑ i ∈ G.neighborFinset k,
        (if k = a ∧ i = b then y else if k = b ∧ i = a then -y else 0) =
        (if k = a then y else 0) - (if k = b then y else 0) := by
      have hne : a ≠ b := hadj.ne
      by_cases hka : k = a
      · subst hka; rw [Finset.sum_eq_single_of_mem b ((G.mem_neighborFinset k b).mpr hadj)]
        · simp [hne]
        · intro i _ hib; simp [hne, hib]
      · by_cases hkb : k = b
        · subst hkb; rw [Finset.sum_eq_single_of_mem a ((G.mem_neighborFinset k a).mpr hadj.symm)]
          · simp [hne.symm]
          · intro i _ hia; simp [hne.symm, hia]
        · simp [hka, hkb]
    rw [hstep]; abel

/-- **Existence of Repaired Fixed Points**: on any connected network `G` with `0 < c`, the
consensus-average state admits dual multipliers forming a fixed point of `repairedAdmmStep`. -/
theorem exists_fixedPoint_repairedAdmmStep {K : ℕ} [NeZero K] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hG : G.Connected)
    {c : ℝ} (hc : 0 < c) (θ₀ : Fin K → E) :
    let μ : E := (K : ℝ)⁻¹ • ∑ i : Fin K, θ₀ i
    ∃ lam_star : Fin K → Fin K → E,
      repairedAdmmStep G c θ₀ (fun _ ↦ μ, fun _ ↦ μ, lam_star) =
        (fun _ ↦ μ, fun _ ↦ μ, lam_star) := by
  classical
  intro μ
  let b : Fin K → E := fun k ↦ θ₀ k - μ
  have hb_sum : ∑ j : Fin K, b j = 0 := by
    have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
    simp only [b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, μ, smul_smul, mul_inv_cancel₀ hK, one_smul, sub_self]
  let w : ∀ j : Fin K, G.Walk j 0 := fun j ↦ Classical.choice (hG.preconnected j 0)
  let offDiag : Fin K → Fin K → E := fun k i ↦ ∑ j : Fin K, walkFlow G ((2 : ℝ)⁻¹ • b j) (w j) k i
  let lam_star : Fin K → Fin K → E := fun k i ↦ if k = i then (2 : ℝ)⁻¹ • b k else offDiag k i
  have hoff_sum : ∀ k : Fin K, ∑ i ∈ G.neighborFinset k, offDiag k i = (2 : ℝ)⁻¹ • b k := fun k ↦ by
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun j _ ↦ sum_neighborFinset_walkFlow G _ (w j) k),
      Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin K, if k = j then (2 : ℝ)⁻¹ • b j else 0) = (2 : ℝ)⁻¹ • b k := by simp
    have h2 : (∑ j : Fin K, if k = 0 then (2 : ℝ)⁻¹ • b j else 0) = 0 := by
      split_ifs <;> simp [← Finset.smul_sum, hb_sum]
    rw [h1, h2, sub_zero]
  refine ⟨lam_star, (repairedAdmm_fixedPoint_iff_consensus_average G hc θ₀ _ _ lam_star).mpr
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · rw [closedNeighborFinset_def, Finset.sum_insert (G.notMem_neighborFinset_self k),
      show lam_star k k = (2 : ℝ)⁻¹ • b k by simp [lam_star],
      Finset.sum_congr rfl (fun i hi ↦ show lam_star k i = offDiag k i by
        simp [lam_star, ((G.mem_neighborFinset k i).mp hi).ne]), hoff_sum k, ← add_smul]
    norm_num; rfl
  · rw [closedNeighborFinset_def, Finset.sum_insert (G.notMem_neighborFinset_self k),
      show lam_star k k = (2 : ℝ)⁻¹ • b k by simp [lam_star],
      Finset.sum_congr rfl (fun i hi ↦ show lam_star i k = -offDiag k i by
        simp only [lam_star, ((G.mem_neighborFinset k i).mp hi).ne.symm, ↓reduceIte, offDiag,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ walkFlow_skew G _ (w j) k i),
      Finset.sum_neg_distrib, hoff_sum k, add_neg_cancel]

/-- Global cooperative message recovery at any fixed point of `repairedAdmmStep`. -/
theorem repairedAdmm_fixedPoint_global_message_recovery {K : ℕ} [NeZero K]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] {c : ℝ} (hc : 0 < c)
    (θ₀ θ_star pi_star : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam_star : Fin K → Fin K → EuclideanSpace ℝ (Fin 2))
    (hfix : repairedAdmmStep G c θ₀ (θ_star, pi_star, lam_star) = (θ_star, pi_star, lam_star))
    (k : Fin K) (s : ℝ) :
    gaussianNatKernel (θ_star k) s =
        (cooperativeGlobalMessage (fun i ↦ gaussianNatKernel (θ₀ i)) s) ^ ((K : ℝ)⁻¹) ∧
      (∏ j : Fin K, gaussianNatKernel (θ_star j) s) =
        cooperativeGlobalMessage (fun i ↦ gaussianNatKernel (θ₀ i)) s := by
  obtain ⟨hθ, _, _, _⟩ :=
    (repairedAdmm_fixedPoint_iff_consensus_average G hc θ₀ θ_star pi_star lam_star).mp hfix
  have h1 : ∀ j : Fin K, gaussianNatKernel (θ_star j) s =
      (cooperativeGlobalMessage (fun i ↦ gaussianNatKernel (θ₀ i)) s) ^ ((K : ℝ)⁻¹) := fun j ↦ by
    rw [hθ j, cooperativeGlobalMessage_def, rpow_inv_card_prod_gaussianNatKernel]
  refine ⟨h1 k, ?_⟩
  rw [Finset.prod_congr rfl (fun j _ ↦ h1 j)]
  exact prop2_consensus_global_message_recovery fun i ↦ by
    rw [gaussianNatKernel_def]; exact Real.exp_pos _

private def sumLamRow {E : Type*} [AddCommGroup E] (lam : Fin 2 → Fin 2 → E) : E :=
  (lam 0 0 + lam 0 1) + (lam 1 0 + lam 1 1)

private def diffLamCol {E : Type*} [AddCommGroup E] (lam : Fin 2 → Fin 2 → E) : E :=
  (lam 0 0 + lam 1 0) - (lam 0 1 + lam 1 1)

private lemma repairedTheta_topFinTwo_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (θ₀ pi_var : Fin 2 → E) (lam : Fin 2 → Fin 2 → E) :
    repairedAdmmThetaUpdate (⊤ : SimpleGraph (Fin 2)) c θ₀ pi_var lam 0 +
        repairedAdmmThetaUpdate (⊤ : SimpleGraph (Fin 2)) c θ₀ pi_var lam 1 =
      (1 + 2 * c)⁻¹ • ((θ₀ 0 + θ₀ 1) + (2 * c) • (pi_var 0 + pi_var 1) - sumLamRow lam) := by
  simp only [repairedAdmmThetaUpdate_def, topFinTwo_degree, topFinTwo_closedNeighborFinset,
    Fin.sum_univ_two, Nat.cast_one, sumLamRow]
  rw [show 1 + c * ((1 : ℝ) + 1) = 1 + 2 * c by ring, ← smul_add]; congr 1
  rw [two_mul c, add_smul]; module

private lemma repairedTheta_topFinTwo_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (θ₀ pi_var : Fin 2 → E) (lam : Fin 2 → Fin 2 → E) :
    repairedAdmmThetaUpdate (⊤ : SimpleGraph (Fin 2)) c θ₀ pi_var lam 0 -
        repairedAdmmThetaUpdate (⊤ : SimpleGraph (Fin 2)) c θ₀ pi_var lam 1 =
      (1 + 2 * c)⁻¹ • ((θ₀ 0 - θ₀ 1) - diffLamRow lam) := by
  simp only [repairedAdmmThetaUpdate_def, topFinTwo_degree, topFinTwo_closedNeighborFinset,
    Fin.sum_univ_two, Nat.cast_one, diffLamRow]
  rw [show 1 + c * ((1 : ℝ) + 1) = 1 + 2 * c by ring, ← smul_sub]; congr 1; module

private lemma repairedPi_topFinTwo_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : ℝ} (hc : c ≠ 0) (θ_next : Fin 2 → E) (lam : Fin 2 → Fin 2 → E) :
    repairedAdmmPiUpdate (⊤ : SimpleGraph (Fin 2)) c θ_next lam 0 +
        repairedAdmmPiUpdate (⊤ : SimpleGraph (Fin 2)) c θ_next lam 1 =
      (θ_next 0 + θ_next 1) + (2 * c)⁻¹ • sumLamRow lam := by
  have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
  simp only [repairedAdmmPiUpdate_def, topFinTwo_degree, topFinTwo_closedNeighborFinset,
    Fin.sum_univ_two, Nat.cast_one, sumLamRow]
  rw [show c * ((1 : ℝ) + 1) = 2 * c by ring, ← smul_add,
    show (c • θ_next 0 + lam 0 0 + (c • θ_next 1 + lam 1 0)) +
        (c • θ_next 0 + lam 0 1 + (c • θ_next 1 + lam 1 1)) =
      (2 * c) • (θ_next 0 + θ_next 1) + ((lam 0 0 + lam 0 1) + (lam 1 0 + lam 1 1)) from by
      rw [two_mul c, add_smul]; module,
    smul_add, inv_smul_smul₀ h2c]

private lemma repairedPi_topFinTwo_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (θ_next : Fin 2 → E) (lam : Fin 2 → Fin 2 → E) :
    repairedAdmmPiUpdate (⊤ : SimpleGraph (Fin 2)) c θ_next lam 0 -
        repairedAdmmPiUpdate (⊤ : SimpleGraph (Fin 2)) c θ_next lam 1 =
      (2 * c)⁻¹ • diffLamCol lam := by
  simp only [repairedAdmmPiUpdate_def, topFinTwo_degree, topFinTwo_closedNeighborFinset,
    Fin.sum_univ_two, Nat.cast_one, diffLamCol]
  rw [show c * ((1 : ℝ) + 1) = 2 * c by ring, ← smul_sub]; congr 1; module

private lemma sumLamRow_repairedStep_topFinTwo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : ℝ} (hc : c ≠ 0) (θ₀ : Fin 2 → E)
    (st : (Fin 2 → E) × (Fin 2 → E) × (Fin 2 → Fin 2 → E)) :
    sumLamRow (repairedAdmmStep (⊤ : SimpleGraph (Fin 2)) c θ₀ st).2.2 = 0 := by
  have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
  dsimp only [repairedAdmmStep, sumLamRow, repairedAdmmLambdaUpdate]
  set θ' := repairedAdmmThetaUpdate (⊤ : SimpleGraph (Fin 2)) c θ₀ st.2.1 st.2.2
  set π' := repairedAdmmPiUpdate (⊤ : SimpleGraph (Fin 2)) c θ' st.2.2
  have hsum : (st.2.2 0 0 + c • (θ' 0 - π' 0) + (st.2.2 0 1 + c • (θ' 0 - π' 1))) +
      (st.2.2 1 0 + c • (θ' 1 - π' 0) + (st.2.2 1 1 + c • (θ' 1 - π' 1))) =
      sumLamRow st.2.2 + (2 * c) • (θ' 0 + θ' 1) - (2 * c) • (π' 0 + π' 1) := by
    dsimp only [sumLamRow]; rw [two_mul c, add_smul, add_smul]; module
  rw [hsum, show π' 0 + π' 1 = (θ' 0 + θ' 1) + (2 * c)⁻¹ • sumLamRow st.2.2 from
    repairedPi_topFinTwo_add hc θ' st.2.2]
  simp only [smul_add, smul_inv_smul₀ h2c]; module

private lemma diffLamCol_repairedStep_topFinTwo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : ℝ} (hc : c ≠ 0) (θ₀ : Fin 2 → E)
    (st : (Fin 2 → E) × (Fin 2 → E) × (Fin 2 → Fin 2 → E)) :
    diffLamCol (repairedAdmmStep (⊤ : SimpleGraph (Fin 2)) c θ₀ st).2.2 = 0 := by
  have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
  dsimp only [repairedAdmmStep, diffLamCol, repairedAdmmLambdaUpdate]
  set θ' := repairedAdmmThetaUpdate (⊤ : SimpleGraph (Fin 2)) c θ₀ st.2.1 st.2.2
  set π' := repairedAdmmPiUpdate (⊤ : SimpleGraph (Fin 2)) c θ' st.2.2
  have hdiff : (st.2.2 0 0 + c • (θ' 0 - π' 0) + (st.2.2 1 0 + c • (θ' 1 - π' 0))) -
      (st.2.2 0 1 + c • (θ' 0 - π' 1) + (st.2.2 1 1 + c • (θ' 1 - π' 1))) =
      diffLamCol st.2.2 - (2 * c) • (π' 0 - π' 1) := by
    dsimp only [diffLamCol]; rw [two_mul c, add_smul]; module
  rw [hdiff, show π' 0 - π' 1 = (2 * c)⁻¹ • diffLamCol st.2.2 from
    repairedPi_topFinTwo_sub c θ' st.2.2, smul_inv_smul₀ h2c, sub_self]

private lemma iter_smul_sub_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : ℕ → E} {L : E} {r : ℝ} (hf : ∀ p, f (p + 1) - L = r • (f p - L)) (p : ℕ) :
    f p - L = r ^ p • (f 0 - L) := by
  induction p with
  | zero => simp
  | succ p ih => rw [hf p, ih, smul_smul, pow_succ']

/-- **Global Exponential Convergence of Sign-Corrected Euclidean Consensus ADMM on `K₂`**:
for every `c > 0`, `θ₀`, and `init`, `θ` and `π` converge to `(2 : ℝ)⁻¹ • (θ₀ 0 + θ₀ 1)`. -/
theorem repairedAdmm_converges_twoUser {c : ℝ} (hc : 0 < c)
    (θ₀ : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (init : (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) ×
      (Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2))) (k : Fin 2) :
    Tendsto (fun p ↦ ((repairedAdmmStep (⊤ : SimpleGraph (Fin 2)) c θ₀)^[p] init).1 k)
        atTop (nhds ((2 : ℝ)⁻¹ • (θ₀ 0 + θ₀ 1))) ∧
      Tendsto (fun p ↦ ((repairedAdmmStep (⊤ : SimpleGraph (Fin 2)) c θ₀)^[p] init).2.1 k)
        atTop (nhds ((2 : ℝ)⁻¹ • (θ₀ 0 + θ₀ 1))) := by
  let step := repairedAdmmStep (⊤ : SimpleGraph (Fin 2)) c θ₀
  let D := θ₀ 0 - θ₀ 1
  let S := θ₀ 0 + θ₀ 1
  have h12c : 0 < 1 + 2 * c := by positivity
  have hinv_lt : (1 + 2 * c)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hr_lt : (2 * c) * (1 + 2 * c)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one h12c]; linarith
  have hdiff_rec : ∀ p : ℕ, diffLamRow (step^[p] init).2.2 - D =
      ((1 + 2 * c)⁻¹) ^ p • (diffLamRow init.2.2 - D) := iter_smul_sub_eq fun p ↦ by
    rw [Function.iterate_succ_apply']; set st := step^[p] init
    have hlam : diffLamRow (step st).2.2 =
        diffLamRow st.2.2 + (2 * c) • ((step st).1 0 - (step st).1 1) := by
      simp only [step, repairedAdmmStep_def, diffLamRow, repairedAdmmLambdaUpdate_def]
      rw [two_mul c, add_smul]; module
    have hθ : (step st).1 0 - (step st).1 1 = (1 + 2 * c)⁻¹ • (D - diffLamRow st.2.2) :=
      repairedTheta_topFinTwo_sub c θ₀ st.2.1 st.2.2
    have hcoef : (1 : ℝ) - (2 * c) * (1 + 2 * c)⁻¹ = (1 + 2 * c)⁻¹ := by field_simp; ring
    have h1 : (diffLamRow st.2.2 + (2 * c * (1 + 2 * c)⁻¹) • (D - diffLamRow st.2.2)) - D =
        (1 - (2 * c) * (1 + 2 * c)⁻¹) • (diffLamRow st.2.2 - D) := by
      rw [sub_smul, one_smul, smul_sub]; module
    rw [hlam, hθ, smul_smul, h1, hcoef]
  have hDθ : Tendsto (fun p ↦ (step^[p] init).1 0 - (step^[p] init).1 1) atTop (nhds 0) := by
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    rw [show (fun p ↦ (step^[p + 1] init).1 0 - (step^[p + 1] init).1 1) = fun p ↦
        (-(1 + 2 * c)⁻¹) • (((1 + 2 * c)⁻¹) ^ p • (diffLamRow init.2.2 - D)) from
      funext fun p ↦ by
        rw [Function.iterate_succ_apply']; dsimp only [step, repairedAdmmStep]
        rw [repairedTheta_topFinTwo_sub, show D - diffLamRow (step^[p] init).2.2 =
          -(diffLamRow (step^[p] init).2.2 - D) from by module, hdiff_rec p, smul_neg, neg_smul]]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt).smul_const
      (diffLamRow init.2.2 - D)).const_smul (-(1 + 2 * c)⁻¹)
  have hDπ : Tendsto (fun p ↦ (step^[p] init).2.1 0 - (step^[p] init).2.1 1) atTop (nhds 0) := by
    refine (tendsto_add_atTop_iff_nat 2).mp ?_
    rw [show (fun p ↦ (step^[p + 2] init).2.1 0 - (step^[p + 2] init).2.1 1) = 0 from
      funext fun p ↦ by
        rw [show p + 2 = (p + 1) + 1 from rfl, Function.iterate_succ_apply']
        have hcol : diffLamCol (step^[p + 1] init).2.2 = 0 := by
          rw [Function.iterate_succ_apply']; exact diffLamCol_repairedStep_topFinTwo hc.ne' θ₀ _
        dsimp only [step, repairedAdmmStep]; rw [repairedPi_topFinTwo_sub, hcol, smul_zero]; rfl]
    exact tendsto_const_nhds
  have hSπ_eq : ∀ p : ℕ, (step^[p + 2] init).2.1 0 + (step^[p + 2] init).2.1 1 =
      (step^[p + 2] init).1 0 + (step^[p + 2] init).1 1 := fun p ↦ by
    rw [show p + 2 = (p + 1) + 1 from rfl, Function.iterate_succ_apply']
    have hrow : sumLamRow (step^[p + 1] init).2.2 = 0 := by
      rw [Function.iterate_succ_apply']; exact sumLamRow_repairedStep_topFinTwo hc.ne' θ₀ _
    dsimp only [step, repairedAdmmStep]
    rw [repairedPi_topFinTwo_add hc.ne', hrow, smul_zero, add_zero]
  have hSθ_rec : ∀ p : ℕ, (step^[p + 2] init).1 0 + (step^[p + 2] init).1 1 - S =
      ((2 * c) * (1 + 2 * c)⁻¹) ^ p • ((step^[2] init).1 0 + (step^[2] init).1 1 - S) :=
    iter_smul_sub_eq fun p ↦ by
      rw [show p + 1 + 2 = (p + 2) + 1 from rfl, Function.iterate_succ_apply']
      set st := step^[p + 2] init
      have hw : sumLamRow st.2.2 = 0 := by
        dsimp only [st]; rw [show p + 2 = (p + 1) + 1 from rfl, Function.iterate_succ_apply']
        exact sumLamRow_repairedStep_topFinTwo hc.ne' θ₀ _
      have hstep_add : (step st).1 0 + (step st).1 1 =
          (1 + 2 * c)⁻¹ • (S + (2 * c) • (st.1 0 + st.1 1)) := by
        dsimp only [step, repairedAdmmStep]
        rw [repairedTheta_topFinTwo_add, hw, sub_zero, hSπ_eq p]
      have hcoef : (1 + 2 * c)⁻¹ - 1 = -((2 * c) * (1 + 2 * c)⁻¹) := by field_simp; ring
      have hsub : (1 + 2 * c)⁻¹ • S + ((2 * c) * (1 + 2 * c)⁻¹) • (st.1 0 + st.1 1) - S =
          ((2 * c) * (1 + 2 * c)⁻¹) • (st.1 0 + st.1 1 - S) := by
        rw [smul_sub, sub_eq_add_neg, add_assoc, add_left_comm, ← sub_eq_add_neg,
          show (1 + 2 * c)⁻¹ • S - S = -(((2 * c) * (1 + 2 * c)⁻¹) • S) by
            rw [← neg_smul, ← hcoef, sub_smul, one_smul]]
        abel
      rw [hstep_add, smul_add, smul_smul, mul_comm (1 + 2 * c)⁻¹ (2 * c), hsub]
  have hSθ_shift :
      Tendsto (fun p ↦ (step^[p + 2] init).1 0 + (step^[p + 2] init).1 1) atTop (nhds S) := by
    have hdiff : Tendsto (fun p ↦ (step^[p + 2] init).1 0 + (step^[p + 2] init).1 1 - S)
        atTop (nhds 0) := by
      rw [funext hSθ_rec]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt).smul_const
        ((step^[2] init).1 0 + (step^[2] init).1 1 - S)
    simpa using hdiff.add_const S
  have hSθ : Tendsto (fun p ↦ (step^[p] init).1 0 + (step^[p] init).1 1) atTop (nhds S) :=
    (tendsto_add_atTop_iff_nat 2).mp hSθ_shift
  have hSπ : Tendsto (fun p ↦ (step^[p] init).2.1 0 + (step^[p] init).2.1 1) atTop (nhds S) :=
    (tendsto_add_atTop_iff_nat 2).mp (by rw [funext hSπ_eq]; exact hSθ_shift)
  have hpair (f : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (hS : Tendsto (fun p ↦ f p 0 + f p 1) atTop (nhds S))
      (hD : Tendsto (fun p ↦ f p 0 - f p 1) atTop (nhds 0)) (j : Fin 2) :
      Tendsto (fun p ↦ f p j) atTop (nhds ((2 : ℝ)⁻¹ • S)) := by
    have h0 : Tendsto (fun p ↦ f p 0) atTop (nhds ((2 : ℝ)⁻¹ • S)) := by
      rw [show (fun p ↦ f p 0) = fun p ↦ (2 : ℝ)⁻¹ • ((f p 0 + f p 1) + (f p 0 - f p 1)) from
        funext fun p ↦ by rw [show (f p 0 + f p 1) + (f p 0 - f p 1) = (2 : ℝ) • f p 0 from by
          rw [two_smul ℝ]; module, inv_smul_smul₀ two_ne_zero]]
      simpa using (hS.add hD).const_smul (2 : ℝ)⁻¹
    have h1 : Tendsto (fun p ↦ f p 1) atTop (nhds ((2 : ℝ)⁻¹ • S)) := by
      rw [show (fun p ↦ f p 1) = fun p ↦ (2 : ℝ)⁻¹ • ((f p 0 + f p 1) - (f p 0 - f p 1)) from
        funext fun p ↦ by rw [show (f p 0 + f p 1) - (f p 0 - f p 1) = (2 : ℝ) • f p 1 from by
          rw [two_smul ℝ]; module, inv_smul_smul₀ two_ne_zero]]
      simpa using (hS.sub hD).const_smul (2 : ℝ)⁻¹
    fin_cases j <;> [exact h0; exact h1]
  exact ⟨hpair _ hSθ hDθ k, hpair _ hSπ hDπ k⟩

private lemma sum_dart_fst_eq_sum_neighborFinset {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (k : Fin K) (f : Fin K → ℝ) :
    (∑ d : G.Dart with d.fst = k, f d.snd) = ∑ i ∈ G.neighborFinset k, f i := by
  refine Finset.sum_bij (fun d _ ↦ d.snd) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro d hd; rw [Finset.mem_filter] at hd
    exact (G.mem_neighborFinset k d.snd).mpr (hd.2 ▸ d.adj)
  · intro d₁ hd₁ d₂ hd₂ heq; rw [Finset.mem_filter] at hd₁ hd₂
    exact Dart.ext _ _ (Prod.ext (hd₁.2.trans hd₂.2.symm) heq)
  · intro i hi; refine ⟨⟨(k, i), (G.mem_neighborFinset k i).mp hi⟩, ?_, rfl⟩; simp

/-- **Exact Local Subproblem Bridge to `PaperLib.Optimization.ConsensusADMM.Operator`**:
for `ρ = c / (1 + c)`, `u (k, r) = (1 + c)⁻¹ * (θ₀ k r + c * pi_var k r - lam k k r)`, and
`z (d, r) = (1 + c)⁻¹ * (c * pi_var d.snd r - lam d.fst d.snd r)` with `0 ≤ c`,
`localThetaObjective` agrees with `(1 + c) * Optimization.admmLocalSubproblemObj` up to a
constant, `admmLocalProxy` recovers `repairedAdmmThetaUpdate`, and `0 < c` yields `IsMinOn`. -/
theorem euclideanLocalSubproblem_bridge {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    {c : ℝ} (hc : 0 ≤ c) (θ₀ pi_var : Fin K → EuclideanSpace ℝ (Fin 2))
    (lam : Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K) :
    let ρ : ℝ := c / (1 + c)
    let u : Fin K × Fin 2 → ℝ := fun p ↦
      (1 + c)⁻¹ * (θ₀ p.1 p.2 + c * pi_var p.1 p.2 - lam p.1 p.1 p.2)
    let z : G.Dart × Fin 2 → ℝ := fun q ↦
      (1 + c)⁻¹ * (c * pi_var q.1.snd q.2 - lam q.1.fst q.1.snd q.2)
    (∀ θ_k : EuclideanSpace ℝ (Fin 2),
      localThetaObjective G c θ₀ pi_var lam k θ_k - localThetaObjective G c θ₀ pi_var lam k 0 =
        (1 + c) * (Optimization.admmLocalSubproblemObj G (Fin 2) ρ u z k (fun r ↦ θ_k r) -
          Optimization.admmLocalSubproblemObj G (Fin 2) ρ u z k 0)) ∧
    (∀ r : Fin 2,
      Optimization.admmLocalProxy G (Fin 2) ρ u z (k, r) =
        repairedAdmmThetaUpdate G c θ₀ pi_var lam k r) ∧
    (0 < c → IsMinOn (Optimization.admmLocalSubproblemObj G (Fin 2) ρ u z k) Set.univ
      (fun r ↦ repairedAdmmThetaUpdate G c θ₀ pi_var lam k r)) := by
  intro ρ u z
  have h1c : 0 < 1 + c := by linarith
  have hρ_nn : 0 ≤ ρ := div_nonneg hc h1c.le
  have ha_ne : 1 + c * ((G.degree k : ℝ) + 1) ≠ 0 :=
    (by positivity : 0 < 1 + c * ((G.degree k : ℝ) + 1)).ne'
  have hz_sum : ∀ r : Fin 2, (∑ d : G.Dart with d.fst = k, z (d, r)) =
      (1 + c)⁻¹ * ∑ i ∈ G.neighborFinset k, (c * pi_var i r - lam k i r) := fun r ↦ by
    rw [show (∑ d : G.Dart with d.fst = k, z (d, r)) =
        ∑ d : G.Dart with d.fst = k, (1 + c)⁻¹ * (c * pi_var d.snd r - lam k d.snd r) from
          Finset.sum_congr rfl fun d hd ↦ by rw [Finset.mem_filter] at hd; simp [z, hd.2],
      ← Finset.mul_sum]
    exact congrArg ((1 + c)⁻¹ * ·)
      (sum_dart_fst_eq_sum_neighborFinset G k fun i ↦ c * pi_var i r - lam k i r)
  have hproxy : ∀ r : Fin 2, Optimization.admmLocalProxy G (Fin 2) ρ u z (k, r) =
      repairedAdmmThetaUpdate G c θ₀ pi_var lam k r := fun r ↦ by
    rw [Optimization.admmLocalProxy_apply, hz_sum r, repairedAdmmThetaUpdate_def]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, euclideanSpace_sum_apply,
      closedNeighborFinset_def, Finset.sum_insert (G.notMem_neighborFinset_self k), PiLp.sub_apply]
    rw [show (1 + ρ * (G.degree k : ℝ))⁻¹ = (1 + c) * (1 + c * ((G.degree k : ℝ) + 1))⁻¹ by
        dsimp only [ρ]; field_simp; ring,
      show u (k, r) + (1 + c)⁻¹ * ∑ i ∈ G.neighborFinset k, (c * pi_var i r - lam k i r) =
        (1 + c)⁻¹ * (θ₀ k r + ((c * pi_var k r - lam k k r) +
          ∑ i ∈ G.neighborFinset k, (c * pi_var i r - lam k i r))) by dsimp only [u]; ring]
    field_simp
  have hobj : ∀ θ_k : EuclideanSpace ℝ (Fin 2),
      localThetaObjective G c θ₀ pi_var lam k θ_k - localThetaObjective G c θ₀ pi_var lam k 0 =
        (1 + c) * (Optimization.admmLocalSubproblemObj G (Fin 2) ρ u z k (fun r ↦ θ_k r) -
          Optimization.admmLocalSubproblemObj G (Fin 2) ρ u z k 0) := fun θ_k ↦ by
    set θ_star := repairedAdmmThetaUpdate G c θ₀ pi_var lam k
    have hL : localThetaObjective G c θ₀ pi_var lam k θ_k -
          localThetaObjective G c θ₀ pi_var lam k 0 =
        ((1 + c * ((G.degree k : ℝ) + 1)) / 2) * (‖θ_k - θ_star‖ ^ 2 - ‖0 - θ_star‖ ^ 2) := by
      linarith [localThetaObjective_sub_min G θ₀ pi_var lam k ha_ne θ_k,
        localThetaObjective_sub_min G θ₀ pi_var lam k ha_ne 0]
    have hR1 := Optimization.admmLocalSubproblemObj_eq_add G (Fin 2) hρ_nn u z k (fun r ↦ θ_k r)
    have hR0 := Optimization.admmLocalSubproblemObj_eq_add G (Fin 2) hρ_nn u z k 0
    simp_rw [hproxy] at hR1 hR0
    have hR : Optimization.admmLocalSubproblemObj G (Fin 2) ρ u z k (fun r ↦ θ_k r) -
          Optimization.admmLocalSubproblemObj G (Fin 2) ρ u z k 0 =
        ((1 + ρ * (G.degree k : ℝ)) / 2) *
          ∑ r : Fin 2, ((θ_k r - θ_star r) ^ 2 - (0 - θ_star r) ^ 2) := by
      rw [hR1, hR0, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]; rfl
    have hnorm : ‖θ_k - θ_star‖ ^ 2 - ‖(0 : EuclideanSpace ℝ (Fin 2)) - θ_star‖ ^ 2 =
        ∑ r : Fin 2, ((θ_k r - θ_star r) ^ 2 - (0 - θ_star r) ^ 2) := by
      simp only [euclideanSpace_fin2_norm_sq, PiLp.sub_apply, PiLp.zero_apply, Fin.sum_univ_two]
      ring
    rw [hL, hR, hnorm, ← mul_assoc, show (1 + c) * ((1 + ρ * (G.degree k : ℝ)) / 2) =
      (1 + c * ((G.degree k : ℝ) + 1)) / 2 by dsimp only [ρ]; field_simp; ring]
  refine ⟨hobj, hproxy, fun hc_pos ↦ ?_⟩
  rw [← funext hproxy]; exact (Optimization.isMinOn_admmLocalProxy_subproblem G (Fin 2)
    (div_pos hc_pos h1c) u z k).1

end Papers.arxiv_1710_08590
