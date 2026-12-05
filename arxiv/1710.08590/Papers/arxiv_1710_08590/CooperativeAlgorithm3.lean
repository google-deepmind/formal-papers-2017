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

public import Papers.arxiv_1710_08590.BeliefConsensusRepair
public import Papers.arxiv_1710_08590.BregmanAdmm
public import Papers.arxiv_1710_08590.ConsensusAdmmRepair

/-!
# Algorithm 3 Cooperative Detection Pipeline and Overhead Analysis (`arXiv:1710.08590v1`)

Formalizes Section V.C Algorithm 3 and the Section V.B–V.C communication overhead
and complexity comparison of `arXiv:1710.08590v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. Adaptive penalty benchmark witness (`adaptivePenaltyUpdate_benchmark_witness`) at typical
   parameters $\tau = 1$, $\kappa = 10$.
2. Algorithm 3 iteration wrappers for literal Metropolis belief consensus, Xiao–Boyd–Lall `+1`
   belief consensus, literal Bregman ADMM divergence on $K_2$, and sign-corrected Euclidean
   consensus ADMM convergence on $K_2$.
3. End-to-end cooperative detection pipeline (`algorithm3LocalNaturalParam`,
   `algorithm3GlobalParamEstimate`, `algorithm3CooperativePipeline`) combining local $L$-tap
   Gaussian message aggregation, $N_p$ Xiao–Boyd–Lall belief consensus iterations, and $K$-fold
   rescaling to recover `cooperativeGlobalMessage` on every connected graph.
4. Broadcast communication overhead doubling (`beliefConsensusBroadcastScalars`,
   `bregmanAdmmBroadcastScalars`, `bregmanAdmmBroadcastScalars_eq_two_mul`,
   `beliefConsensusBroadcastScalars_lt_bregmanAdmm`) and linear scaling in the user count $K$.
-/

public section

open Filter Matrix Set SimpleGraph
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_1710_08590

/-! ### Section V.C: Adaptive Penalty Benchmark and Algorithm 3 Iteration Wrappers -/

/-- Benchmark evaluation of `adaptivePenaltyUpdate` at typical parameters `τ = 1`, `κ = 10`
across all three residual regimes (primal-dominated doubling, dual-dominated halving, and
unchanged). -/
theorem adaptivePenaltyUpdate_benchmark_witness (c_prev : ℝ) :
    adaptivePenaltyUpdate 1 10 11 1 c_prev = c_prev * 2 ∧
      adaptivePenaltyUpdate 1 10 1 11 c_prev = c_prev * (1 / 2 : ℝ) ∧
      adaptivePenaltyUpdate 1 10 5 1 c_prev = c_prev := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [adaptivePenaltyUpdate_def]; split_ifs <;> norm_num <;> linarith

/-- `N_p` iterations of the literal Metropolis belief consensus branch in Algorithm 3. -/
noncomputable def algorithm3BeliefConsensusRun {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (N_p : ℕ) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    Fin K → EuclideanSpace ℝ (Fin 2) :=
  (metropolisParamConsensusStep G)^[N_p] θ₀

/-- Definitional unfolding of `algorithm3BeliefConsensusRun`. -/
theorem algorithm3BeliefConsensusRun_def {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (N_p : ℕ) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    algorithm3BeliefConsensusRun G N_p θ₀ = (metropolisParamConsensusStep G)^[N_p] θ₀ := by
  rfl

/-- `N_p` iterations of the Xiao–Boyd–Lall `+1` belief consensus branch in Algorithm 3. -/
noncomputable def algorithm3XiaoBeliefConsensusRun {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (N_p : ℕ) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    Fin K → EuclideanSpace ℝ (Fin 2) :=
  (xiaoMetropolisParamConsensusStep G)^[N_p] θ₀

/-- Definitional unfolding of `algorithm3XiaoBeliefConsensusRun`. -/
theorem algorithm3XiaoBeliefConsensusRun_def {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (N_p : ℕ) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    algorithm3XiaoBeliefConsensusRun G N_p θ₀ =
      (xiaoMetropolisParamConsensusStep G)^[N_p] θ₀ := by
  rfl

/-- `N_p` iterations of the literal Bregman ADMM branch in Algorithm 3, initialized at
`(θ₀, θ₀, 0)`. -/
noncomputable def algorithm3PaperBregmanAdmmRun {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (c : ℝ) (N_p : ℕ) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    (Fin K → EuclideanSpace ℝ (Fin 2)) × (Fin K → EuclideanSpace ℝ (Fin 2)) ×
      (Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) :=
  (paperBregmanAdmmStep G c θ₀)^[N_p] (θ₀, θ₀, 0)

/-- Definitional unfolding of `algorithm3PaperBregmanAdmmRun`. -/
theorem algorithm3PaperBregmanAdmmRun_def {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (c : ℝ) (N_p : ℕ) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    algorithm3PaperBregmanAdmmRun G c N_p θ₀ =
      (paperBregmanAdmmStep G c θ₀)^[N_p] (θ₀, θ₀, 0) := by
  rfl

/-- `N_p` iterations of the sign-corrected Euclidean consensus ADMM branch in Algorithm 3,
initialized at `(θ₀, θ₀, 0)`. -/
noncomputable def algorithm3RepairedAdmmRun {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (c : ℝ) (N_p : ℕ) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    (Fin K → EuclideanSpace ℝ (Fin 2)) × (Fin K → EuclideanSpace ℝ (Fin 2)) ×
      (Fin K → Fin K → EuclideanSpace ℝ (Fin 2)) :=
  (repairedAdmmStep G c θ₀)^[N_p] (θ₀, θ₀, 0)

/-- Definitional unfolding of `algorithm3RepairedAdmmRun`. -/
theorem algorithm3RepairedAdmmRun_def {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (c : ℝ) (N_p : ℕ) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    algorithm3RepairedAdmmRun G c N_p θ₀ =
      (repairedAdmmStep G c θ₀)^[N_p] (θ₀, θ₀, 0) := by
  rfl

/-- Natural-parameter sum conservation along the literal Metropolis branch of Algorithm 3. -/
theorem sum_algorithm3BeliefConsensusRun {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (N_p : ℕ) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    ∑ k : Fin K, algorithm3BeliefConsensusRun G N_p θ₀ k = ∑ k : Fin K, θ₀ k := by
  rw [algorithm3BeliefConsensusRun_def]
  exact sum_iterate_metropolisParamConsensusStep G N_p θ₀

/-- Userwise parameter convergence of the literal Metropolis branch of Algorithm 3 on every
connected non-bipartite network. -/
theorem tendsto_algorithm3BeliefConsensusRun_of_not_isBipartite {K : ℕ}
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hG : G.Connected)
    (hNBip : ¬ G.IsBipartite) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K) :
    Tendsto (fun N_p ↦ algorithm3BeliefConsensusRun G N_p θ₀ k) atTop
      (nhds ((K : ℝ)⁻¹ • ∑ i : Fin K, θ₀ i)) := by
  simp_rw [algorithm3BeliefConsensusRun_def]
  exact tendsto_metropolisParamConsensusStep G hG (Or.inl hNBip) θ₀ k

/-- Convergence of the literal Metropolis branch of Algorithm 3 on `cooperativeSixUserGraph`
(both consensus MSE decay and userwise average parameter convergence). -/
theorem algorithm3BeliefConsensusRun_sixUser_converges
    (θ₀ : Fin 6 → EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun N_p ↦ consensusMSE
        (algorithm3BeliefConsensusRun cooperativeSixUserGraph N_p θ₀)) atTop (nhds 0) ∧
      ∀ k : Fin 6, Tendsto
        (fun N_p ↦ algorithm3BeliefConsensusRun cooperativeSixUserGraph N_p θ₀ k)
        atTop (nhds ((6 : ℝ)⁻¹ • ∑ i : Fin 6, θ₀ i)) := by
  simp_rw [algorithm3BeliefConsensusRun_def]
  exact ⟨cooperativeSixUser_consensus_converges θ₀, fun k ↦
    tendsto_metropolisParamConsensusStep cooperativeSixUserGraph cooperativeSixUserGraph_connected
      (Or.inl not_isBipartite_cooperativeSixUserGraph) θ₀ k⟩

/-- Userwise parameter convergence of the Xiao–Boyd–Lall `+1` consensus branch of Algorithm 3 on
every connected graph `G`. -/
theorem tendsto_algorithm3XiaoBeliefConsensusRun {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (hG : G.Connected) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2))
    (k : Fin K) :
    Tendsto (fun N_p ↦ algorithm3XiaoBeliefConsensusRun G N_p θ₀ k) atTop
      (nhds ((K : ℝ)⁻¹ • ∑ i : Fin K, θ₀ i)) := by
  simp_rw [algorithm3XiaoBeliefConsensusRun_def]
  exact tendsto_xiaoMetropolisParamConsensusStep G hG θ₀ k

/-- **Case-2 Geometric Divergence of Literal Algorithm 3 ADMM Branch**: on `K₂` with `c = 1` and
`θ₀ = fun k ↦ if k = 0 then !₂[1, 1] else !₂[3, 1]`, the literal Bregman ADMM branch diverges
geometrically at rate `(5 / 3) ^ p`. -/
theorem algorithm3PaperBregmanAdmmRun_diverges_twoUser :
    let G : SimpleGraph (Fin 2) := ⊤
    let θ₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then !₂[1, 1] else !₂[3, 1]
    (∀ p : ℕ, ‖(algorithm3PaperBregmanAdmmRun G 1 (p + 1) θ₀).1 0 -
        (algorithm3PaperBregmanAdmmRun G 1 (p + 1) θ₀).1 1‖ = (2 / 3 : ℝ) * (5 / 3 : ℝ) ^ p) ∧
      (∀ B : ℝ, ∃ p : ℕ, B < ‖(algorithm3PaperBregmanAdmmRun G 1 p θ₀).1 0 -
        (algorithm3PaperBregmanAdmmRun G 1 p θ₀).1 1‖) := by
  simp_rw [algorithm3PaperBregmanAdmmRun_def]
  exact literalBregmanAdmm_diverges_twoUser

/-- **Global Exponential Convergence of Repaired Algorithm 3 ADMM Branch**: on `K₂` for every
`c > 0`, both `.1 k` and `.2.1 k` of `algorithm3RepairedAdmmRun` converge to
`(2 : ℝ)⁻¹ • (θ₀ 0 + θ₀ 1)`. -/
theorem algorithm3RepairedAdmmRun_converges_twoUser {c : ℝ} (hc : 0 < c)
    (θ₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    Tendsto (fun p ↦ (algorithm3RepairedAdmmRun (⊤ : SimpleGraph (Fin 2)) c p θ₀).1 k)
        atTop (nhds ((2 : ℝ)⁻¹ • (θ₀ 0 + θ₀ 1))) ∧
      Tendsto (fun p ↦ (algorithm3RepairedAdmmRun (⊤ : SimpleGraph (Fin 2)) c p θ₀).2.1 k)
        atTop (nhds ((2 : ℝ)⁻¹ • (θ₀ 0 + θ₀ 1))) := by
  simp_rw [algorithm3RepairedAdmmRun_def]
  exact repairedAdmm_converges_twoUser hc θ₀ (θ₀, θ₀, 0) k

/-! ### Full Algorithm 3 Cooperative Pipeline: Local Aggregation, Consensus, and Global Recovery -/

/-- Local natural parameter of user `k` obtained by summing the `L` channel-tap Gaussian natural
parameter vectors `gaussianNaturalParam (m_psi k l) (v_psi k l)`. -/
noncomputable def algorithm3LocalNaturalParam {K L : ℕ} (m_psi v_psi : Fin K → Fin L → ℝ)
    (k : Fin K) : EuclideanSpace ℝ (Fin 2) :=
  ∑ l : Fin L, gaussianNaturalParam (m_psi k l) (v_psi k l)

/-- Definitional unfolding of `algorithm3LocalNaturalParam`. -/
theorem algorithm3LocalNaturalParam_def {K L : ℕ} (m_psi v_psi : Fin K → Fin L → ℝ) (k : Fin K) :
    algorithm3LocalNaturalParam m_psi v_psi k =
      ∑ l : Fin L, gaussianNaturalParam (m_psi k l) (v_psi k l) := by rfl

/-- The Gaussian kernel of `algorithm3LocalNaturalParam` equals the product `userLocalMessage`
across all `L` channel taps. -/
theorem gaussianNatKernel_algorithm3LocalNaturalParam {K L : ℕ}
    (m_psi v_psi : Fin K → Fin L → ℝ) (k : Fin K) (s : ℝ) :
    gaussianNatKernel (algorithm3LocalNaturalParam m_psi v_psi k) s =
      userLocalMessage
        (fun l ↦ gaussianNatKernel (gaussianNaturalParam (m_psi k l) (v_psi k l))) s := by
  rw [algorithm3LocalNaturalParam_def, userLocalMessage_def, prod_gaussianNatKernel]

/-- Cooperative global natural parameter estimate at user `k` after `N_p` Xiao–Boyd–Lall belief
consensus iterations and `K`-fold rescaling `K • θ_k^{N_p}`. -/
noncomputable def algorithm3GlobalParamEstimate {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (N_p : ℕ) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K) :
    EuclideanSpace ℝ (Fin 2) :=
  (K : ℝ) • algorithm3XiaoBeliefConsensusRun G N_p θ₀ k

/-- Definitional unfolding of `algorithm3GlobalParamEstimate`. -/
theorem algorithm3GlobalParamEstimate_def {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (N_p : ℕ) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K) :
    algorithm3GlobalParamEstimate G N_p θ₀ k =
      (K : ℝ) • algorithm3XiaoBeliefConsensusRun G N_p θ₀ k := by rfl

/-- End-to-end Algorithm 3 cooperative pipeline: aggregate local tap Gaussian parameters, run `N_p`
Xiao–Boyd–Lall belief consensus iterations, and rescale by `K` to recover the global message
natural parameter at user `k`. -/
noncomputable def algorithm3CooperativePipeline {K L : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (N_p : ℕ) (m_psi v_psi : Fin K → Fin L → ℝ) (k : Fin K) :
    EuclideanSpace ℝ (Fin 2) :=
  algorithm3GlobalParamEstimate G N_p (algorithm3LocalNaturalParam m_psi v_psi) k

/-- Definitional unfolding of `algorithm3CooperativePipeline`. -/
theorem algorithm3CooperativePipeline_def {K L : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (N_p : ℕ) (m_psi v_psi : Fin K → Fin L → ℝ) (k : Fin K) :
    algorithm3CooperativePipeline G N_p m_psi v_psi k =
      (K : ℝ) • algorithm3XiaoBeliefConsensusRun G N_p
        (algorithm3LocalNaturalParam m_psi v_psi) k := by rfl

/-- **Global Natural-Parameter Recovery via Scaled Belief Consensus**: on every connected graph `G`,
rescaling the Xiao–Boyd–Lall consensus iterate by `K` converges at every user `k` to the exact
cooperative global natural parameter `∑ i : Fin K, θ₀ i`. -/
theorem tendsto_algorithm3GlobalParamEstimate {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (hG : G.Connected) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2))
    (k : Fin K) :
    Tendsto (fun N_p ↦ (K : ℝ) • algorithm3XiaoBeliefConsensusRun G N_p θ₀ k) atTop
      (nhds (∑ i : Fin K, θ₀ i)) := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr hG.nonempty).ne'
  have ht := (tendsto_algorithm3XiaoBeliefConsensusRun G hG θ₀ k).const_smul (K : ℝ)
  rwa [smul_inv_smul₀ hK] at ht

/-- **End-to-End Algorithm 3 Cooperative Message Convergence**: on every connected graph `G`,
combining local `L`-tap Gaussian aggregation, `N_p` Xiao–Boyd–Lall belief consensus iterations,
and `K`-fold rescaling converges at every user `k` to the global natural parameter sum and its
Gaussian kernel converges pointwise to `cooperativeGlobalMessage`. -/
theorem tendsto_algorithm3CooperativePipeline {K L : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (hG : G.Connected) (m_psi v_psi : Fin K → Fin L → ℝ)
    (k : Fin K) (s : ℝ) :
    Tendsto (fun N_p ↦ algorithm3CooperativePipeline G N_p m_psi v_psi k) atTop
        (nhds (∑ i : Fin K, ∑ l : Fin L, gaussianNaturalParam (m_psi i l) (v_psi i l))) ∧
      Tendsto (fun N_p ↦ gaussianNatKernel (algorithm3CooperativePipeline G N_p m_psi v_psi k) s)
        atTop (nhds (cooperativeGlobalMessage
          (fun i ↦ userLocalMessage
            (fun l ↦ gaussianNatKernel (gaussianNaturalParam (m_psi i l) (v_psi i l)))) s)) := by
  have hparam : Tendsto (fun N_p ↦ algorithm3CooperativePipeline G N_p m_psi v_psi k) atTop
      (nhds (∑ i : Fin K, ∑ l : Fin L, gaussianNaturalParam (m_psi i l) (v_psi i l))) := by
    simp_rw [algorithm3CooperativePipeline_def]
    simpa [algorithm3LocalNaturalParam_def] using
      tendsto_algorithm3GlobalParamEstimate G hG (algorithm3LocalNaturalParam m_psi v_psi) k
  refine ⟨hparam, ?_⟩
  have hglob : cooperativeGlobalMessage
      (fun i ↦ userLocalMessage
        (fun l ↦ gaussianNatKernel (gaussianNaturalParam (m_psi i l) (v_psi i l)))) s =
      gaussianNatKernel
        (∑ i : Fin K, ∑ l : Fin L, gaussianNaturalParam (m_psi i l) (v_psi i l)) s := by
    rw [cooperativeGlobalMessage_def,
      Finset.prod_congr rfl (fun i _ ↦ (gaussianNatKernel_algorithm3LocalNaturalParam
        m_psi v_psi i s).symm), prod_gaussianNatKernel]
    simp_rw [algorithm3LocalNaturalParam_def]
  rw [hglob]
  exact (continuous_gaussianNatKernel s).continuousAt.tendsto.comp hparam

/-! ### Communication Overhead Doubling and Linear Complexity in User Count -/

/-- Real scalars broadcast per cooperative iteration in the belief consensus scheme: each of the
`K` users broadcasts its 2D Gaussian natural parameter `θ_k^p ∈ ℝ²`, totaling `2 * K`. -/
def beliefConsensusBroadcastScalars (K : ℕ) : ℕ := 2 * K

/-- Definitional unfolding of `beliefConsensusBroadcastScalars`. -/
theorem beliefConsensusBroadcastScalars_def (K : ℕ) :
    beliefConsensusBroadcastScalars K = 2 * K := by rfl

/-- Real scalars broadcast per cooperative iteration in the Bregman ADMM scheme: each of the `K`
users broadcasts both `θ_k^p ∈ ℝ²` and `π_k^p ∈ ℝ²`, totaling `4 * K`. -/
def bregmanAdmmBroadcastScalars (K : ℕ) : ℕ := 4 * K

/-- Definitional unfolding of `bregmanAdmmBroadcastScalars`. -/
theorem bregmanAdmmBroadcastScalars_def (K : ℕ) :
    bregmanAdmmBroadcastScalars K = 4 * K := by rfl

/-- Exact communication overhead doubling: Bregman ADMM broadcasts twice as many scalars per
iteration as belief consensus (`4 * K = 2 * (2 * K)`), with both scaling linearly in `K`. -/
theorem bregmanAdmmBroadcastScalars_eq_two_mul (K : ℕ) :
    bregmanAdmmBroadcastScalars K = 2 * beliefConsensusBroadcastScalars K := by
  rw [bregmanAdmmBroadcastScalars_def, beliefConsensusBroadcastScalars_def]; ring

/-- Strict communication overhead increase: for every nonempty cooperative network (`0 < K`),
Bregman ADMM broadcasts strictly more scalars per iteration than belief consensus. -/
theorem beliefConsensusBroadcastScalars_lt_bregmanAdmm {K : ℕ} (hK : 0 < K) :
    beliefConsensusBroadcastScalars K < bregmanAdmmBroadcastScalars K := by
  rw [bregmanAdmmBroadcastScalars_eq_two_mul, beliefConsensusBroadcastScalars_def]; omega

/-- Over `N_p` cooperative iterations, the total broadcast scalar count of Bregman ADMM is
exactly double that of belief consensus and linear in `K`. -/
theorem totalBroadcastScalars_eq_two_mul (N_p K : ℕ) :
    N_p * bregmanAdmmBroadcastScalars K = 2 * (N_p * beliefConsensusBroadcastScalars K) := by
  rw [bregmanAdmmBroadcastScalars_eq_two_mul]; ring

end Papers.arxiv_1710_08590
