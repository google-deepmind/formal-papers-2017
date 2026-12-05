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

public import Papers.arxiv_1710_08590.BeliefConsensus
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Metropolis Convergence, Oscillation Disproofs, and Link-Failure Repair

Formalizes Section V.A and Section VI consensus convergence and repairs of `arXiv:1710.08590v1`
under standard Lean axioms: Metropolis convergence on connected aperiodic graphs, regular-bipartite
oscillation disproofs ($K_2$, $C_6$), Xiao–Boyd–Lall `+1` repair (`xiaoMetropolisWeight`),
noisy-link consensus, cached link-failure recovery, and `cooperativeSixUserGraph`.
-/

public section

open Filter Matrix Set SimpleGraph
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_1710_08590

/-! ### Metropolis Convergence on Connected Aperiodic Graphs -/

/-- Exponential convergence rate for `metropolisParamConsensusStep`. -/
theorem exists_rate_consensusMSE_metropolisParamConsensusStep {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (hG : G.Connected)
    (hAper : ¬ G.IsBipartite ∨ ∃ k : Fin K, 0 < metropolisWeight G k k) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) (p : ℕ),
      consensusMSE ((metropolisParamConsensusStep G)^[p] θ₀) ≤ ρ ^ (2 * p) * consensusMSE θ₀ := by
  rw [metropolisParamConsensusStep_eq_linearConsensusStep]
  exact exists_rate_consensusMSE_linearConsensusStep G hG G.metropolisMatrix_mem_doublyStochastic
    G.isSymm_metropolisMatrix
    (fun a b hab ↦ (metropolisWeight_eq_metropolisMatrix G a b) ▸ metropolisWeight_pos_of_adj G hab)
    (hAper.imp id fun ⟨k, hk⟩ ↦ ⟨k, (metropolisWeight_eq_metropolisMatrix G k k) ▸ hk⟩)

/-- Asymptotic MSE convergence `Tendsto ... atTop (nhds 0)` for `metropolisParamConsensusStep`. -/
theorem tendsto_consensusMSE_metropolisParamConsensusStep {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (hG : G.Connected)
    (hAper : ¬ G.IsBipartite ∨ ∃ k : Fin K, 0 < metropolisWeight G k k)
    (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun p ↦ consensusMSE ((metropolisParamConsensusStep G)^[p] θ₀)) atTop (nhds 0) := by
  rw [metropolisParamConsensusStep_eq_linearConsensusStep]
  exact tendsto_consensusMSE_linearConsensusStep G hG G.metropolisMatrix_mem_doublyStochastic
    G.isSymm_metropolisMatrix
    (fun a b hab ↦ (metropolisWeight_eq_metropolisMatrix G a b) ▸ metropolisWeight_pos_of_adj G hab)
    (hAper.imp id fun ⟨k, hk⟩ ↦ ⟨k, (metropolisWeight_eq_metropolisMatrix G k k) ▸ hk⟩) θ₀

/-- Asymptotic consensus MSE convergence for every connected non-bipartite graph. -/
theorem tendsto_consensusMSE_metropolisParamConsensusStep_of_not_isBipartite {K : ℕ}
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hG : G.Connected) (hNBip : ¬ G.IsBipartite)
    (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun p ↦ consensusMSE ((metropolisParamConsensusStep G)^[p] θ₀)) atTop (nhds 0) :=
  tendsto_consensusMSE_metropolisParamConsensusStep G hG (Or.inl hNBip) θ₀

/-- Asymptotic consensus MSE convergence for every connected non-regular graph. -/
theorem tendsto_consensusMSE_metropolisParamConsensusStep_of_not_isRegular {K : ℕ}
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hG : G.Connected)
    (hNReg : ∀ d : ℕ, ¬ G.IsRegularOfDegree d) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun p ↦ consensusMSE ((metropolisParamConsensusStep G)^[p] θ₀)) atTop (nhds 0) :=
  tendsto_consensusMSE_metropolisParamConsensusStep G hG
    (Or.inr (exists_pos_diag_metropolisWeight_of_not_isRegular G hG hNReg)) θ₀

/-- Userwise convergence of natural parameters under `metropolisParamConsensusStep`. -/
theorem tendsto_metropolisParamConsensusStep {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (hG : G.Connected)
    (hAper : ¬ G.IsBipartite ∨ ∃ k : Fin K, 0 < metropolisWeight G k k)
    (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K) :
    Tendsto (fun p ↦ (metropolisParamConsensusStep G)^[p] θ₀ k) atTop
      (nhds ((K : ℝ)⁻¹ • ∑ i : Fin K, θ₀ i)) := by
  rw [metropolisParamConsensusStep_eq_linearConsensusStep]
  exact tendsto_linearConsensusStep G hG G.metropolisMatrix_mem_doublyStochastic
    G.isSymm_metropolisMatrix
    (fun a b hab ↦ (metropolisWeight_eq_metropolisMatrix G a b) ▸ metropolisWeight_pos_of_adj G hab)
    (hAper.imp id fun ⟨k, hk⟩ ↦ ⟨k, (metropolisWeight_eq_metropolisMatrix G k k) ▸ hk⟩) θ₀ k

/-- Userwise convergence of Gaussian beliefs under `metropolisBeliefConsensusStep`. -/
theorem tendsto_metropolisBeliefConsensusStep_gaussianNatKernel {K : ℕ}
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hG : G.Connected)
    (hAper : ¬ G.IsBipartite ∨ ∃ k : Fin K, 0 < metropolisWeight G k k)
    (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K) (s : ℝ) :
    Tendsto (fun p ↦ (metropolisBeliefConsensusStep G)^[p]
        (fun i ↦ gaussianNatKernel (θ₀ i) s) k) atTop
      (nhds ((cooperativeGlobalMessage (fun i ↦ gaussianNatKernel (θ₀ i)) s) ^ ((K : ℝ)⁻¹))) := by
  simp_rw [iterate_metropolisBeliefConsensusStep_gaussianNatKernel]
  rw [cooperativeGlobalMessage_def, rpow_inv_card_prod_gaussianNatKernel]
  exact (continuous_gaussianNatKernel s).continuousAt.tendsto.comp
    (tendsto_metropolisParamConsensusStep G hG hAper θ₀ k)

/-! ### Erratum Disproof for Literal Metropolis Weights on Regular Bipartite Graphs -/

private lemma reg_bipartite_core {K d : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) (P : Fin K → Prop) [DecidablePred P]
    (hP : ∀ {u v}, G.Adj u v → (P u ↔ ¬ P v)) :
    let θ₀ : Fin K → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if P k then gaussianNaturalParam 1 1 else gaussianNaturalParam (-1) 1
    let θ₁ : Fin K → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if P k then gaussianNaturalParam (-1) 1 else gaussianNaturalParam 1 1
    (∀ k : Fin K, metropolisWeight G k k = 0) ∧
    (∀ p : ℕ, (metropolisParamConsensusStep G)^[p] θ₀ = if Even p then θ₀ else θ₁) ∧
    consensusMSE θ₁ = consensusMSE θ₀ := by
  intro θ₀ θ₁
  have hself : ∀ k : Fin K, metropolisWeight G k k = 0 := fun k ↦ by
    rw [metropolisWeight_eq_metropolisMatrix, hreg.metropolisMatrix_eq hd]; simp [Matrix.smul_apply]
  have hsum_nb : ∀ k : Fin K, ∑ i ∈ G.neighborFinset k, metropolisWeight G k i = 1 := fun k ↦ by
    linarith [metropolisWeight_self_add_sum_neighborFinset G k, hself k]
  have hadj : ∀ {k i : Fin K}, i ∈ G.neighborFinset k → θ₀ i = θ₁ k ∧ θ₁ i = θ₀ k :=
    fun {k i} hi ↦ by
      have hne := hP ((G.mem_neighborFinset k i).mp hi)
      by_cases hk : P k <;> by_cases hi' : P i <;> simp_all [θ₀, θ₁]
  have h01 : metropolisParamConsensusStep G θ₀ = θ₁ := funext fun k ↦ by
    rw [metropolisParamConsensusStep_def, hself k, zero_smul, zero_add, Finset.sum_congr rfl
      fun i hi ↦ by rw [(hadj hi).1], ← Finset.sum_smul, hsum_nb k, one_smul]
  have h10 : metropolisParamConsensusStep G θ₁ = θ₀ := funext fun k ↦ by
    rw [metropolisParamConsensusStep_def, hself k, zero_smul, zero_add, Finset.sum_congr rfl
      fun i hi ↦ by rw [(hadj hi).2], ← Finset.sum_smul, hsum_nb k, one_smul]
  have hiter : ∀ p : ℕ, (metropolisParamConsensusStep G)^[p] θ₀ = if Even p then θ₀ else θ₁ := by
    intro p; induction p with
    | zero => simp
    | succ p ih =>
      rw [Function.iterate_succ_apply', ih]; by_cases hp : Even p
      · simp [hp, Nat.even_add_one, h01]
      · simp [hp, Nat.even_add_one, h10]
  have hneg_sum : ∑ i : Fin K, θ₁ i = !₂[-(∑ i : Fin K, θ₀ i 0), ∑ i : Fin K, θ₀ i 1] := by
    ext m; fin_cases m
    · simp only [Fin.zero_eta, euclideanSpace_sum_apply, Matrix.cons_val_zero, θ₀, θ₁]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : P i <;> simp [hi]
    · simp only [Fin.mk_one, euclideanSpace_sum_apply, Matrix.cons_val_one, θ₀, θ₁]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : P i <;> simp [hi]
  refine ⟨hself, hiter, ?_⟩
  rw [consensusMSE_def, consensusMSE_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, hneg_sum, euclideanSpace_sum_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : θ₁ k 0 = -(θ₀ k 0) := by dsimp [θ₀, θ₁]; by_cases hk : P k <;> simp [hk]
  have h1 : θ₁ k 1 = θ₀ k 1 := by dsimp [θ₀, θ₁]; by_cases hk : P k <;> simp [hk]
  rw [h0, h1]; ring

/-- On any connected `d`-regular bipartite graph (`d > 0`), literal Eq. (62) oscillates forever. -/
theorem exists_oscillating_metropolisParamConsensusStep_of_isRegular_isBipartite {K d : ℕ}
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) (hBip : G.IsBipartite) :
    ∃ θ₀ : Fin K → EuclideanSpace ℝ (Fin 2), (∀ k : Fin K, 0 < θ₀ k 1) ∧ 0 < consensusMSE θ₀ ∧
      (∀ p : ℕ, consensusMSE ((metropolisParamConsensusStep G)^[p] θ₀) = consensusMSE θ₀) ∧
      ¬ Tendsto (fun p ↦ consensusMSE ((metropolisParamConsensusStep G)^[p] θ₀))
        atTop (nhds 0) := by
  classical
  obtain ⟨col⟩ := hBip
  let P : Fin K → Prop := fun k ↦ col k = 0
  have hP : ∀ {u v}, G.Adj u v → (P u ↔ ¬ P v) := fun hadj ↦ by
    have := col.valid hadj; dsimp [P]; omega
  let θ₀ : Fin K → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ if P k then gaussianNaturalParam 1 1 else gaussianNaturalParam (-1) 1
  obtain ⟨_, hiter, hmse1⟩ := reg_bipartite_core G hreg hd P hP
  have : Nonempty (Fin K) := hG.nonempty
  have : NeZero K := ⟨(Fin.pos_iff_nonempty.mpr ‹_›).ne'⟩
  have hpos_mse : 0 < consensusMSE θ₀ := by
    refine lt_of_le_of_ne (consensusMSE_nonneg θ₀) (Ne.symm fun hz ↦ ?_)
    let k₀ : Fin K := Classical.arbitrary (Fin K)
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp ((hreg.degree_eq k₀).symm ▸ hd)
    have hne := hP ((G.mem_neighborFinset k₀ i₀).mp hi₀)
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      ((consensusMSE_eq_zero_iff θ₀).mp hz k₀ i₀)
    by_cases hk : P k₀ <;> by_cases hi : P i₀
    · exact absurd hi (hne.mp hk)
    · simp only [θ₀, hk, hi, ↓reduceIte, gaussianNaturalParam_zero] at h0; norm_num at h0
    · simp only [θ₀, hk, hi, ↓reduceIte, gaussianNaturalParam_zero] at h0; norm_num at h0
    · exact absurd (hne.mpr hi) hk
  have hconst : ∀ p : ℕ, consensusMSE ((metropolisParamConsensusStep G)^[p] θ₀) =
      consensusMSE θ₀ := fun p ↦ by rw [hiter p]; split_ifs <;> [rfl; exact hmse1]
  exact ⟨θ₀, fun k ↦ by dsimp [θ₀]; split_ifs <;> simp, hpos_mse, hconst,
    fun ht ↦ hpos_mse.ne (tendsto_nhds_unique (ht.congr hconst) tendsto_const_nhds)⟩

private lemma reg_bipartite_balanced_oscillates {K d : ℕ} [NeZero K]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    (P : Fin K → Prop) [DecidablePred P] (hP : ∀ {u v}, G.Adj u v → (P u ↔ ¬ P v))
    (hP0 : P 0) (hbal : ∑ k : Fin K, (if P k then (1 : ℝ) else -1) = 0) :
    let θ₀ : Fin K → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if P k then gaussianNaturalParam 1 1 else gaussianNaturalParam (-1) 1
    let θ₁ : Fin K → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if P k then gaussianNaturalParam (-1) 1 else gaussianNaturalParam 1 1
    (∀ k : Fin K, 0 < G.degree k) ∧ (∀ k : Fin K, metropolisWeight G k k = 0) ∧
    (∀ p : ℕ, (metropolisParamConsensusStep G)^[p] θ₀ = if Even p then θ₀ else θ₁) ∧
    (∀ p : ℕ, consensusMSE ((metropolisParamConsensusStep G)^[p] θ₀) = (K : ℝ)) ∧
    ¬ Tendsto (fun p ↦ consensusMSE ((metropolisParamConsensusStep G)^[p] θ₀)) atTop (nhds 0) ∧
    (∀ p : ℕ, (metropolisBeliefConsensusStep G)^[p] (fun i ↦ gaussianNatKernel (θ₀ i) 1) 0 ≠
      (cooperativeGlobalMessage (fun i ↦ gaussianNatKernel (θ₀ i)) 1) ^ ((K : ℝ)⁻¹)) := by
  intro θ₀ θ₁; have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  obtain ⟨hself, hiter, hmse1⟩ := reg_bipartite_core G hreg hd P hP
  have havg0 : (K : ℝ)⁻¹ • ∑ i : Fin K, θ₀ i = !₂[0, 1] := by
    ext m; fin_cases m
    · have h0 : ∑ i : Fin K, θ₀ i 0 = 0 := by
        rw [Finset.sum_congr rfl fun i _ ↦
          show θ₀ i 0 = if P i then (1 : ℝ) else -1 by dsimp [θ₀]; split_ifs <;> simp, hbal]
      simp [euclideanSpace_sum_apply, h0]
    · have h1 : ∑ i : Fin K, θ₀ i 1 = (K : ℝ) := by
        rw [Finset.sum_congr rfl fun i _ ↦ show θ₀ i 1 = 1 by dsimp [θ₀]; split_ifs <;> simp]; simp
      simp [euclideanSpace_sum_apply, h1, inv_mul_cancel₀ hK]
  have hmse0 : consensusMSE θ₀ = (K : ℝ) := by
    rw [consensusMSE_def, havg0]
    simp [fun k : Fin K ↦ show ‖θ₀ k - (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp [θ₀]; split_ifs <;> simp]
  have hmse_all : ∀ p : ℕ, consensusMSE ((metropolisParamConsensusStep G)^[p] θ₀) = (K : ℝ) :=
    fun p ↦ by rw [hiter p]; split_ifs <;> [exact hmse0; exact hmse1.trans hmse0]
  refine ⟨fun k ↦ (hreg.degree_eq k).symm ▸ hd, hself, hiter, hmse_all, fun ht ↦ hK
    (tendsto_nhds_unique (ht.congr hmse_all) tendsto_const_nhds).symm, fun p ↦ ?_⟩
  rw [iterate_metropolisBeliefConsensusStep_gaussianNatKernel, hiter p,
    cooperativeGlobalMessage_def, rpow_inv_card_prod_gaussianNatKernel, havg0]
  split_ifs <;> simp [hP0, gaussianNatKernel_def, Real.exp_eq_exp]

/-- Erratum disproof on `K_2`: literal Metropolis consensus oscillates with constant `MSE = 2`. -/
theorem metropolisParamConsensusStep_oscillates_fin2 :
    let G : SimpleGraph (Fin 2) := ⊤
    let θ₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if k = 0 then gaussianNaturalParam 1 1 else gaussianNaturalParam (-1) 1
    G.Connected ∧ (∀ k : Fin 2, 0 < G.degree k) ∧ (∀ k : Fin 2, metropolisWeight G k k = 0) ∧
      (∀ p : ℕ, (metropolisParamConsensusStep G)^[p] θ₀ =
        if Even p then θ₀ else fun k ↦ if k = 0 then
          gaussianNaturalParam (-1) 1 else gaussianNaturalParam 1 1) ∧
      (∀ p : ℕ, consensusMSE ((metropolisParamConsensusStep G)^[p] θ₀) = 2) ∧
      ¬ Tendsto (fun p ↦ consensusMSE ((metropolisParamConsensusStep G)^[p] θ₀)) atTop (nhds 0) ∧
      (∀ p : ℕ, (metropolisBeliefConsensusStep G)^[p] (fun i ↦ gaussianNatKernel (θ₀ i) 1) 0 ≠
        (cooperativeGlobalMessage (fun i ↦ gaussianNatKernel (θ₀ i)) 1) ^ ((2 : ℝ)⁻¹)) :=
  ⟨SimpleGraph.connected_top, reg_bipartite_balanced_oscillates (⊤ : SimpleGraph (Fin 2))
    IsRegularOfDegree.top one_pos (fun k ↦ k = 0) (fun {u v} h ↦ by revert u v h; decide) rfl
    (by rw [Fin.sum_univ_two]; norm_num)⟩

/-- The 6-cycle communication graph `C_6` on `Fin 6`. -/
def cycleSixGraph : SimpleGraph (Fin 6) := cycleGraph 6

/-- Adjacency characterization of `cycleSixGraph`. -/
theorem cycleSixGraph_adj_iff (u v : Fin 6) : cycleSixGraph.Adj u v ↔ u - v = 1 ∨ v - u = 1 := by
  rw [cycleSixGraph, SimpleGraph.cycleGraph_adj]

/-- Decidable adjacency instance for `cycleSixGraph`. -/
instance instDecidableRelCycleSixGraphAdj : DecidableRel cycleSixGraph.Adj := fun u v ↦
  decidable_of_iff (u - v = 1 ∨ v - u = 1) (cycleSixGraph_adj_iff u v).symm

/-- `cycleSixGraph` is connected. -/
theorem cycleSixGraph_connected : cycleSixGraph.Connected :=
  SimpleGraph.connected_cycleGraph_add_one

/-- `cycleSixGraph` is 2-regular. -/
theorem cycleSixGraph_isRegular : cycleSixGraph.IsRegularOfDegree 2 := fun v ↦ by
  have hnb : cycleSixGraph.neighborFinset v = (cycleGraph 6).neighborFinset v :=
    Finset.ext fun w ↦ by rw [mem_neighborFinset, mem_neighborFinset]; rfl
  rw [← card_neighborFinset_eq_degree, hnb, card_neighborFinset_eq_degree]
  exact SimpleGraph.cycleGraph_degree_three_le

/-- `cycleSixGraph` is bipartite. -/
theorem cycleSixGraph_isBipartite : cycleSixGraph.IsBipartite :=
  SimpleGraph.IsBipartite.cycleGraph_of_even (by decide)

/-- Erratum disproof on `C_6`: literal Metropolis consensus oscillates with constant `MSE = 6`. -/
theorem metropolisParamConsensusStep_oscillates_cycle6 :
    let θ₀ : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if k.val % 2 = 0 then gaussianNaturalParam 1 1 else gaussianNaturalParam (-1) 1
    cycleSixGraph.Connected ∧ (∀ k : Fin 6, 0 < cycleSixGraph.degree k) ∧
      (∀ k : Fin 6, metropolisWeight cycleSixGraph k k = 0) ∧
      (∀ p : ℕ, (metropolisParamConsensusStep cycleSixGraph)^[p] θ₀ =
        if Even p then θ₀ else fun k ↦ if k.val % 2 = 0 then
          gaussianNaturalParam (-1) 1 else gaussianNaturalParam 1 1) ∧
      (∀ p : ℕ, consensusMSE ((metropolisParamConsensusStep cycleSixGraph)^[p] θ₀) = 6) ∧
      ¬ Tendsto (fun p ↦ consensusMSE ((metropolisParamConsensusStep cycleSixGraph)^[p] θ₀))
        atTop (nhds 0) ∧
      (∀ p : ℕ, (metropolisBeliefConsensusStep cycleSixGraph)^[p]
          (fun i ↦ gaussianNatKernel (θ₀ i) 1) 0 ≠
        (cooperativeGlobalMessage (fun i ↦ gaussianNatKernel (θ₀ i)) 1) ^ ((6 : ℝ)⁻¹)) :=
  ⟨cycleSixGraph_connected, reg_bipartite_balanced_oscillates cycleSixGraph cycleSixGraph_isRegular
    (by norm_num) (fun k ↦ k.val % 2 = 0)
    (fun {u v} h ↦ by rw [cycleSixGraph_adj_iff] at h; revert u v h; decide)
    rfl (by rw [Fin.sum_univ_six]; norm_num)⟩

/-! ### Xiao–Boyd–Lall Sharp `+1` Repair (`xiaoMetropolisWeight`) -/

/-- Xiao–Boyd–Lall `+1` Metropolis weights with strictly positive self-weights. -/
noncomputable def xiaoMetropolisWeight {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k i : Fin K) : ℝ := if i = k then
    1 - ∑ i' ∈ G.neighborFinset k, (1 : ℝ) / (1 + (max (G.degree k) (G.degree i') : ℝ))
  else if G.Adj k i then (1 : ℝ) / (1 + (max (G.degree k) (G.degree i) : ℝ)) else 0

/-- Definitional unfolding of `xiaoMetropolisWeight`. -/
theorem xiaoMetropolisWeight_def {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k i : Fin K) : xiaoMetropolisWeight G k i = if i = k then
      1 - ∑ i' ∈ G.neighborFinset k, (1 : ℝ) / (1 + (max (G.degree k) (G.degree i') : ℝ))
    else if G.Adj k i then (1 : ℝ) / (1 + (max (G.degree k) (G.degree i) : ℝ)) else 0 := by rfl

/-- Matrix form of `xiaoMetropolisWeight`. -/
noncomputable def xiaoMetropolisMatrix {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] :
    Matrix (Fin K) (Fin K) ℝ := Matrix.of (xiaoMetropolisWeight G)

/-- Entry evaluation of `xiaoMetropolisMatrix`. -/
@[simp, grind =]
theorem xiaoMetropolisMatrix_apply {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k i : Fin K) : xiaoMetropolisMatrix G k i = xiaoMetropolisWeight G k i := by rfl

/-- Strict positivity of every diagonal entry `xiaoMetropolisWeight G k k > 0`. -/
theorem xiaoMetropolisWeight_self_pos {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k : Fin K) : 0 < xiaoMetropolisWeight G k k := by
  have h1d : (0 : ℝ) < 1 + (G.degree k : ℝ) := by positivity
  have hle : ∑ i' ∈ G.neighborFinset k, (1 : ℝ) / (1 + (max (G.degree k) (G.degree i') : ℝ)) ≤
      (G.degree k : ℝ) / (1 + (G.degree k : ℝ)) := by
    refine (Finset.sum_le_sum fun i' _ ↦ one_div_le_one_div_of_le h1d
      (by exact_mod_cast Nat.add_le_add_left (le_max_left (G.degree k) (G.degree i')) 1)).trans_eq
      ?_
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree k, nsmul_eq_mul, mul_one_div]
  simp only [xiaoMetropolisWeight, ↓reduceIte]
  linarith [(div_lt_one h1d).mpr (by linarith : (G.degree k : ℝ) < 1 + G.degree k)]

/-- Symmetry of `xiaoMetropolisMatrix G`. -/
theorem xiaoMetropolisMatrix_isSymm {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] :
    (xiaoMetropolisMatrix G).IsSymm := Matrix.IsSymm.ext fun k i ↦ by
  by_cases hik : i = k; · subst hik; rfl
  · by_cases hadj : G.Adj k i <;> simp [xiaoMetropolisMatrix, xiaoMetropolisWeight, hik,
      Ne.symm hik, hadj, G.adj_comm, max_comm]

/-- Double stochasticity of `xiaoMetropolisMatrix G`. -/
theorem xiaoMetropolisMatrix_mem_doublyStochastic {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] : xiaoMetropolisMatrix G ∈ doublyStochastic ℝ (Fin K) := by
  rw [_root_.mem_doublyStochastic_iff_sum]
  have hrow : ∀ k : Fin K, ∑ i : Fin K, xiaoMetropolisWeight G k i = 1 := fun k ↦ by
    have hsum := sum_neighborFinset_smul_eq_sum_univ G (xiaoMetropolisWeight G)
      (fun k i hne hn ↦ by simp [xiaoMetropolisWeight, hne, hn]) (fun _ ↦ (1 : ℝ)) k
    simp only [smul_eq_mul, mul_one] at hsum; rw [← hsum]
    have hnb : ∀ i ∈ G.neighborFinset k, xiaoMetropolisWeight G k i =
        (1 : ℝ) / (1 + (max (G.degree k) (G.degree i) : ℝ)) := fun i hi ↦ by
      have hadj := (G.mem_neighborFinset k i).mp hi
      simp only [xiaoMetropolisWeight, hadj.ne', hadj, ↓reduceIte]
    rw [Finset.sum_congr rfl hnb]; simp only [xiaoMetropolisWeight, ↓reduceIte]; ring
  refine ⟨fun k i ↦ ?_, hrow, fun i ↦ ?_⟩
  · by_cases hik : i = k; · subst hik; exact (xiaoMetropolisWeight_self_pos G i).le
    · by_cases hadj : G.Adj k i <;> simp only [xiaoMetropolisMatrix, Matrix.of_apply,
        xiaoMetropolisWeight, hik, hadj, ↓reduceIte] <;> positivity
  · simp_rw [show ∀ k, xiaoMetropolisMatrix G k i = xiaoMetropolisMatrix G i k from
      fun k ↦ (xiaoMetropolisMatrix_isSymm G).apply i k]; exact hrow i

/-- Natural-parameter consensus step using Xiao–Boyd–Lall `+1` Metropolis weights. -/
noncomputable def xiaoMetropolisParamConsensusStep {K : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (θ : Fin K → E) (k : Fin K) : E :=
  xiaoMetropolisWeight G k k • θ k + ∑ i ∈ G.neighborFinset k, xiaoMetropolisWeight G k i • θ i

/-- Definitional unfolding of `xiaoMetropolisParamConsensusStep`. -/
theorem xiaoMetropolisParamConsensusStep_def {K : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (θ : Fin K → E) (k : Fin K) :
    xiaoMetropolisParamConsensusStep G θ k = xiaoMetropolisWeight G k k • θ k +
      ∑ i ∈ G.neighborFinset k, xiaoMetropolisWeight G k i • θ i := by rfl

/-- Function equality `xiaoMetropolisParamConsensusStep G = linearConsensusStep ...`. -/
theorem xiaoMetropolisParamConsensusStep_eq_linearConsensusStep {K : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] :
    (xiaoMetropolisParamConsensusStep G : (Fin K → E) → Fin K → E) =
      linearConsensusStep (xiaoMetropolisMatrix G) := by
  ext θ k; rw [xiaoMetropolisParamConsensusStep_def, linearConsensusStep_apply]
  simp_rw [xiaoMetropolisMatrix_apply]
  exact sum_neighborFinset_smul_eq_sum_univ G (xiaoMetropolisWeight G)
    (fun k i hne hn ↦ by simp [xiaoMetropolisWeight, hne, hn]) θ k

/-- Multiplicative belief consensus step using Xiao–Boyd–Lall `+1` Metropolis weights. -/
noncomputable def xiaoMetropolisBeliefConsensusStep {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (ρ : Fin K → ℝ) (k : Fin K) : ℝ :=
  (ρ k) ^ (xiaoMetropolisWeight G k k) *
    ∏ i ∈ G.neighborFinset k, (ρ i) ^ (xiaoMetropolisWeight G k i)

/-- Definitional unfolding of `xiaoMetropolisBeliefConsensusStep`. -/
theorem xiaoMetropolisBeliefConsensusStep_def {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (ρ : Fin K → ℝ) (k : Fin K) :
    xiaoMetropolisBeliefConsensusStep G ρ k = (ρ k) ^ (xiaoMetropolisWeight G k k) *
      ∏ i ∈ G.neighborFinset k, (ρ i) ^ (xiaoMetropolisWeight G k i) := by rfl

/-- Multi-step Gaussian kernel correspondence for `xiaoMetropolisBeliefConsensusStep`. -/
theorem xiaoMetropolisBeliefConsensusStep_gaussianNatKernel {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) (s : ℝ) (p : ℕ) :
    (xiaoMetropolisBeliefConsensusStep G)^[p] (fun i ↦ gaussianNatKernel (θ₀ i) s) =
      fun k ↦ gaussianNatKernel ((xiaoMetropolisParamConsensusStep G)^[p] θ₀ k) s := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext k; exact mul_prod_rpow_gaussianNatKernel _ s _ _ _ _

private lemma xiaoMetropolisMatrix_pos_of_adj {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] {i j : Fin K} (h : G.Adj i j) : 0 < xiaoMetropolisMatrix G i j := by
  simp only [xiaoMetropolisMatrix, Matrix.of_apply, xiaoMetropolisWeight, h.ne', h, ↓reduceIte]
  positivity

/-- Xiao–Boyd–Lall exponential convergence rate on every connected graph `G`. -/
theorem exists_rate_consensusMSE_xiaoMetropolisParamConsensusStep {K : ℕ}
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) (p : ℕ),
      consensusMSE ((xiaoMetropolisParamConsensusStep G)^[p] θ₀) ≤
        ρ ^ (2 * p) * consensusMSE θ₀ := by
  rw [xiaoMetropolisParamConsensusStep_eq_linearConsensusStep]
  exact exists_rate_consensusMSE_linearConsensusStep G hG
    (xiaoMetropolisMatrix_mem_doublyStochastic G) (xiaoMetropolisMatrix_isSymm G)
    (fun _ _ h ↦ xiaoMetropolisMatrix_pos_of_adj G h)
    (Or.inr ⟨hG.nonempty.some, xiaoMetropolisWeight_self_pos G hG.nonempty.some⟩)

/-- Xiao–Boyd–Lall asymptotic consensus MSE convergence on every connected graph `G`. -/
theorem tendsto_consensusMSE_xiaoMetropolisParamConsensusStep {K : ℕ}
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hG : G.Connected)
    (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun p ↦ consensusMSE ((xiaoMetropolisParamConsensusStep G)^[p] θ₀))
      atTop (nhds 0) := by
  rw [xiaoMetropolisParamConsensusStep_eq_linearConsensusStep]
  exact tendsto_consensusMSE_linearConsensusStep G hG
    (xiaoMetropolisMatrix_mem_doublyStochastic G) (xiaoMetropolisMatrix_isSymm G)
    (fun _ _ h ↦ xiaoMetropolisMatrix_pos_of_adj G h)
    (Or.inr ⟨hG.nonempty.some, xiaoMetropolisWeight_self_pos G hG.nonempty.some⟩) θ₀

/-- Userwise parameter convergence of `xiaoMetropolisParamConsensusStep` on any connected graph. -/
theorem tendsto_xiaoMetropolisParamConsensusStep {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] (hG : G.Connected) (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K) :
    Tendsto (fun p ↦ (xiaoMetropolisParamConsensusStep G)^[p] θ₀ k) atTop
      (nhds ((K : ℝ)⁻¹ • ∑ i : Fin K, θ₀ i)) := by
  rw [xiaoMetropolisParamConsensusStep_eq_linearConsensusStep]
  exact tendsto_linearConsensusStep G hG (xiaoMetropolisMatrix_mem_doublyStochastic G)
    (xiaoMetropolisMatrix_isSymm G) (fun _ _ h ↦ xiaoMetropolisMatrix_pos_of_adj G h)
    (Or.inr ⟨hG.nonempty.some, xiaoMetropolisWeight_self_pos G hG.nonempty.some⟩) θ₀ k

/-- Userwise Gaussian belief convergence under `xiaoMetropolisBeliefConsensusStep`. -/
theorem tendsto_xiaoMetropolisBeliefConsensusStep_gaussianNatKernel {K : ℕ}
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hG : G.Connected)
    (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) (k : Fin K) (s : ℝ) :
    Tendsto (fun p ↦ (xiaoMetropolisBeliefConsensusStep G)^[p]
        (fun i ↦ gaussianNatKernel (θ₀ i) s) k) atTop
      (nhds ((cooperativeGlobalMessage (fun i ↦ gaussianNatKernel (θ₀ i)) s) ^ ((K : ℝ)⁻¹))) := by
  simp_rw [xiaoMetropolisBeliefConsensusStep_gaussianNatKernel]
  rw [cooperativeGlobalMessage_def, rpow_inv_card_prod_gaussianNatKernel]
  exact (continuous_gaussianNatKernel s).continuousAt.tendsto.comp
    (tendsto_xiaoMetropolisParamConsensusStep G hG θ₀ k)

/-! ### Section V.A Eq. (64): Noisy-Link Vanishing-Step Consensus -/

/-- Noisy-link belief consensus natural-parameter update with vanishing step size `α`. -/
noncomputable def noisyParamConsensusStep {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (α : ℝ) (ω : Fin K → Fin K → E)
    (θ : Fin K → E) (k : Fin K) : E :=
  θ k + α • ∑ i ∈ G.neighborFinset k, metropolisWeight G k i • (θ i + ω k i - θ k)

/-- Definitional unfolding of `noisyParamConsensusStep`. -/
theorem noisyParamConsensusStep_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (α : ℝ) (ω : Fin K → Fin K → E)
    (θ : Fin K → E) (k : Fin K) : noisyParamConsensusStep G α ω θ k =
      θ k + α • ∑ i ∈ G.neighborFinset k, metropolisWeight G k i • (θ i + ω k i - θ k) := by rfl

/-- Algebraic decomposition into a convex-damped Metropolis step plus weighted link noise. -/
theorem noisyParamConsensusStep_eq_convex_add_noise {K : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (α : ℝ)
    (ω : Fin K → Fin K → E) (θ : Fin K → E) (k : Fin K) :
    noisyParamConsensusStep G α ω θ k =
      ((1 - α) • θ k + α • metropolisParamConsensusStep G θ k) +
        α • ∑ i ∈ G.neighborFinset k, metropolisWeight G k i • ω k i := by
  rw [noisyParamConsensusStep_def, metropolisParamConsensusStep_def]
  have hself : metropolisWeight G k k = 1 - ∑ i ∈ G.neighborFinset k, metropolisWeight G k i := by
    linarith [metropolisWeight_self_add_sum_neighborFinset G k]
  have hsplit : ∑ i ∈ G.neighborFinset k, metropolisWeight G k i • (θ i + ω k i - θ k) =
      ((∑ i ∈ G.neighborFinset k, metropolisWeight G k i • θ i) -
        (∑ i ∈ G.neighborFinset k, metropolisWeight G k i) • θ k) +
        ∑ i ∈ G.neighborFinset k, metropolisWeight G k i • ω k i := by
    simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_smul]; abel
  rw [hsplit, hself]; module

/-- When `α = 1` and `ω = 0`, `noisyParamConsensusStep` equals `metropolisParamConsensusStep`. -/
@[simp, grind =]
theorem noisyParamConsensusStep_one_zero {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (θ : Fin K → E) :
    noisyParamConsensusStep G 1 0 θ = metropolisParamConsensusStep G θ := by
  ext k; simp [noisyParamConsensusStep_eq_convex_add_noise]

/-- Exact total-sum balance under one step of `noisyParamConsensusStep`. -/
theorem sum_noisyParamConsensusStep {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (α : ℝ) (ω : Fin K → Fin K → E)
    (θ : Fin K → E) :
    ∑ k : Fin K, noisyParamConsensusStep G α ω θ k = ∑ k : Fin K, θ k +
      α • ∑ k : Fin K, ∑ i ∈ G.neighborFinset k, metropolisWeight G k i • ω k i := by
  simp_rw [noisyParamConsensusStep_eq_convex_add_noise, Finset.sum_add_distrib, ← Finset.smul_sum,
    sum_metropolisParamConsensusStep]; module

/-- Weighted link-noise perturbation bound at user `k` when `‖ω k i‖ ≤ B`. -/
theorem norm_noisyParamConsensusStep_noiseTerm_le {K : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (α : ℝ)
    {ω : Fin K → Fin K → H} {B : ℝ} (hB : 0 ≤ B) (hω : ∀ k i : Fin K, ‖ω k i‖ ≤ B)
    (k : Fin K) :
    ‖α • ∑ i ∈ G.neighborFinset k, metropolisWeight G k i • ω k i‖ ≤ |α| * B := by
  rw [norm_smul, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
  calc ‖∑ i ∈ G.neighborFinset k, metropolisWeight G k i • ω k i‖
      ≤ ∑ i ∈ G.neighborFinset k, ‖metropolisWeight G k i • ω k i‖ := norm_sum_le _ _
    _ = ∑ i ∈ G.neighborFinset k, metropolisWeight G k i * ‖ω k i‖ := Finset.sum_congr rfl fun i _ ↦
        by rw [norm_smul, Real.norm_of_nonneg (metropolisWeight_nonneg G k i)]
    _ ≤ ∑ i ∈ G.neighborFinset k, metropolisWeight G k i * B := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hω k i) (metropolisWeight_nonneg G k i)
    _ ≤ 1 * B := by
      rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ hB
      linarith [metropolisWeight_self_add_sum_neighborFinset G k, metropolisWeight_nonneg G k k]
    _ = B := one_mul B

/-- With `α^p = 1/p` and bounded noise, per-step noise deviation vanishes as `p → ∞`. -/
theorem tendsto_norm_noisyParamConsensusStep_inv_noise_zero {K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    {ω : ℕ → Fin K → Fin K → H} {B : ℝ} (hB : 0 ≤ B)
    (hω : ∀ (p : ℕ) (k i : Fin K), ‖ω p k i‖ ≤ B) (θ : Fin K → H) (k : Fin K) :
    Tendsto (fun p : ℕ ↦ ‖noisyParamConsensusStep G (p : ℝ)⁻¹ (ω p) θ k -
      ((1 - (p : ℝ)⁻¹) • θ k + (p : ℝ)⁻¹ • metropolisParamConsensusStep G θ k)‖)
      atTop (nhds 0) := by
  have hlim : Tendsto (fun p : ℕ ↦ |(p : ℝ)⁻¹| * B) atTop (nhds 0) := by
    simpa [abs_zero, zero_mul] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).abs.mul_const B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [noisyParamConsensusStep_eq_convex_add_noise, add_sub_cancel_left]
  exact norm_noisyParamConsensusStep_noiseTerm_le G (p : ℝ)⁻¹ hB (hω p) k

/-- Non-autonomous noisy-link recursion driven by step-size schedule `α` and noise `ω`. -/
noncomputable def noisyParamConsensusRun {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (α : ℕ → ℝ) (ω : ℕ → Fin K → Fin K → E)
    (θ₀ : Fin K → E) : ℕ → Fin K → E
  | 0 => θ₀
  | p + 1 => noisyParamConsensusStep G (α p) (ω p) (noisyParamConsensusRun G α ω θ₀ p)

/-- Initial iterate of `noisyParamConsensusRun`. -/
@[simp, grind =]
theorem noisyParamConsensusRun_zero {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (α : ℕ → ℝ) (ω : ℕ → Fin K → Fin K → E)
    (θ₀ : Fin K → E) : noisyParamConsensusRun G α ω θ₀ 0 = θ₀ := by rfl

/-- Inductive step of `noisyParamConsensusRun`. -/
@[simp, grind =]
theorem noisyParamConsensusRun_succ {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (α : ℕ → ℝ) (ω : ℕ → Fin K → Fin K → E)
    (θ₀ : Fin K → E) (p : ℕ) : noisyParamConsensusRun G α ω θ₀ (p + 1) =
      noisyParamConsensusStep G (α p) (ω p) (noisyParamConsensusRun G α ω θ₀ p) := by rfl

/-- Noiseless vanishing-step convergence on every connected graph (including `K_2` and `C_6`). -/
theorem tendsto_consensusMSE_noisyParamConsensusRun_zero_noise {K : ℕ}
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hG : G.Connected)
    (θ₀ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun p ↦ consensusMSE
      (noisyParamConsensusRun G (fun n ↦ (n + 1 : ℝ)⁻¹) 0 θ₀ p)) atTop (nhds 0) := by
  have : Nonempty (Fin K) := hG.nonempty
  have : NeZero K := ⟨(Fin.pos_iff_nonempty.mpr ‹_›).ne'⟩
  let hH := G.isHermitian_metropolisMatrix; let b := hH.eigenvectorBasis; let μ := hH.eigenvalues
  obtain ⟨hIcc, hlt1, horth⟩ := spectral_data_of_symm_doublyStochastic G hG
    G.metropolisMatrix_mem_doublyStochastic G.isSymm_metropolisMatrix
    (fun a b hab ↦ (metropolisWeight_eq_metropolisMatrix G a b) ▸ metropolisWeight_pos_of_adj G hab)
  let S : Finset (Fin K) := Finset.univ.filter fun j ↦ ∑ i : Fin K, b j i = 0
  let ρ₀ : ℝ := if hS : S.Nonempty then S.sup' hS μ else -1
  have hρ₀_lt : ρ₀ < 1 := by
    dsimp only [ρ₀]; split_ifs with hS
    · exact (Finset.sup'_lt_iff hS).mpr fun j hj ↦ hlt1 j (Finset.mem_filter.mp hj).2
    · norm_num
  have hρ₀_le : ∀ j ∈ S, μ j ≤ ρ₀ := fun j hj ↦ by
    have hS : S.Nonempty := ⟨j, hj⟩; dsimp only [ρ₀]; rw [dite_eq_left hS]
    exact Finset.le_sup' μ hj
  let δ : ℝ := 1 - ρ₀
  have hdamp : ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 / 2 → ∀ θ : Fin K → EuclideanSpace ℝ (Fin 2),
      consensusMSE (noisyParamConsensusStep G α 0 θ) ≤
        Real.exp (-(2 * δ * α)) * consensusMSE θ := fun {α} hα0 hα_half θ ↦ by
    let Qα : Matrix (Fin K) (Fin K) ℝ := (1 - α) • 1 + α • G.metropolisMatrix
    have hstep_eq : noisyParamConsensusStep G α 0 θ = linearConsensusStep Qα θ := by
      ext k; rw [noisyParamConsensusStep_eq_convex_add_noise]
      simp [metropolisParamConsensusStep_eq_linearConsensusStep, linearConsensusStep_apply, Qα,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum]
    have hbound_eig : ∀ j : Fin K, ∑ i : Fin K, b j i = 0 →
        |1 - α + α * μ j| ≤ Real.exp (-(δ * α)) := fun j hj ↦ by
      have hj_le := hρ₀_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      have hj_ge := (hIcc j).1; have hlo : 0 ≤ 1 - α + α * μ j := by nlinarith
      have hhi : 1 - α + α * μ j ≤ 1 - δ * α := by
        have := mul_le_mul_of_nonneg_left hj_le hα0; dsimp [δ]; linarith
      rw [abs_of_nonneg hlo]; exact hhi.trans (by linarith [Real.add_one_le_exp (-(δ * α))])
    have hmse_le := consensusMSE_affine_linearConsensusStep_le G.isSymm_metropolisMatrix
      (convex_doublyStochastic (Submonoid.one_mem _) G.metropolisMatrix_mem_doublyStochastic
        (by linarith) hα0 (by ring)) horth hbound_eig θ
    have hexp2 : (Real.exp (-(δ * α))) ^ 2 = Real.exp (-(2 * δ * α)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rwa [← hstep_eq, hexp2] at hmse_le
  let run := noisyParamConsensusRun G (fun n ↦ (n + 1 : ℝ)⁻¹) 0 θ₀
  have hbound : ∀ m : ℕ, consensusMSE (run (m + 1)) ≤
      Real.exp (-(2 * δ * ∑ k ∈ Finset.range m, ((k + 2 : ℕ) : ℝ)⁻¹)) * consensusMSE θ₀ := by
    intro m; induction m with
    | zero =>
      simpa [run, noisyParamConsensusRun] using consensusMSE_metropolisParamConsensusStep_le G θ₀
    | succ m ih =>
      have hα_half : ((m + 1 : ℕ) + 1 : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 ≤ m + 2))
      refine (hdamp (by positivity) hα_half (run (m + 1))).trans ((mul_le_mul_of_nonneg_left ih
        (Real.exp_pos _).le).trans_eq ?_)
      rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ]; congr 2; push_cast; ring
  have hharm : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, ((k + 2 : ℕ) : ℝ)⁻¹) atTop atTop := by
    have hshift : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((k + 2 : ℕ) : ℝ)⁻¹ =
        (∑ k ∈ Finset.range (m + 1), (1 / (k + 1 : ℝ))) - 1 := fun m ↦ by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, div_one, add_sub_cancel_right]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [one_div]; push_cast; ring
    simp_rw [hshift]; exact (Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
      (tendsto_add_atTop_nat 1)).atTop_add tendsto_const_nhds
  have h2δ : 0 < 2 * δ := by dsimp [δ]; linarith [sub_pos.mpr hρ₀_lt]
  have hexp_lim : Tendsto (fun m : ℕ ↦
      Real.exp (-(2 * δ * ∑ k ∈ Finset.range m, ((k + 2 : ℕ) : ℝ)⁻¹)) * consensusMSE θ₀)
      atTop (nhds 0) := by
    simpa [zero_mul] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hharm.const_mul_atTop h2δ))).mul_const (consensusMSE θ₀)
  exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hexp_lim (fun _ ↦ consensusMSE_nonneg _) hbound)

/-! ### Section V.A Cached Parameter Variable for Link Failures -/

/-- Cached neighbor parameter: uses `θ i` when link `(k, i)` is active and `cached k i` else. -/
def linkFailureCachedParam {K : ℕ} {E : Type*} (active : Fin K → Fin K → Bool)
    (θ : Fin K → E) (cached : Fin K → Fin K → E) (k i : Fin K) : E :=
  if active k i then θ i else cached k i

/-- Definitional unfolding of `linkFailureCachedParam`. -/
theorem linkFailureCachedParam_def {K : ℕ} {E : Type*} (active : Fin K → Fin K → Bool)
    (θ : Fin K → E) (cached : Fin K → Fin K → E) : linkFailureCachedParam active θ cached =
      fun k i ↦ if active k i then θ i else cached k i := by rfl

/-- Pointwise evaluation of `linkFailureCachedParam`. -/
@[simp, grind =]
theorem linkFailureCachedParam_apply {K : ℕ} {E : Type*} (active : Fin K → Fin K → Bool)
    (θ : Fin K → E) (cached : Fin K → Fin K → E) (k i : Fin K) :
    linkFailureCachedParam active θ cached k i = if active k i then θ i else cached k i := by rfl

/-- One cached link-failure Metropolis consensus update on `(θ, cached)`. -/
noncomputable def linkFailureCachedStep {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (active : Fin K → Fin K → Bool)
    (st : (Fin K → E) × (Fin K → Fin K → E)) : (Fin K → E) × (Fin K → Fin K → E) :=
  (fun k ↦ metropolisWeight G k k • st.1 k + ∑ i ∈ G.neighborFinset k,
    metropolisWeight G k i • linkFailureCachedParam active st.1 st.2 k i,
   linkFailureCachedParam active st.1 st.2)

/-- Definitional unfolding of `linkFailureCachedStep`. -/
theorem linkFailureCachedStep_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (active : Fin K → Fin K → Bool)
    (st : (Fin K → E) × (Fin K → Fin K → E)) : linkFailureCachedStep G active st =
      (fun k ↦ metropolisWeight G k k • st.1 k + ∑ i ∈ G.neighborFinset k,
        metropolisWeight G k i • linkFailureCachedParam active st.1 st.2 k i,
       linkFailureCachedParam active st.1 st.2) := by rfl

/-- First component of `linkFailureCachedStep`. -/
@[simp, grind =]
theorem linkFailureCachedStep_fst {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (active : Fin K → Fin K → Bool)
    (st : (Fin K → E) × (Fin K → Fin K → E)) (k : Fin K) :
    (linkFailureCachedStep G active st).1 k = metropolisWeight G k k • st.1 k + ∑ i ∈
      G.neighborFinset k, metropolisWeight G k i •
      linkFailureCachedParam active st.1 st.2 k i := by rfl

/-- Second component (updated cache) of `linkFailureCachedStep`. -/
@[simp, grind =]
theorem linkFailureCachedStep_snd {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (active : Fin K → Fin K → Bool)
    (st : (Fin K → E) × (Fin K → Fin K → E)) :
    (linkFailureCachedStep G active st).2 = linkFailureCachedParam active st.1 st.2 := by rfl

/-- When all links are active, `linkFailureCachedStep` reduces to `metropolisParamConsensusStep`. -/
theorem linkFailureCachedStep_all_active {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (active : Fin K → Fin K → Bool)
    (hact : ∀ k i : Fin K, active k i = true) (st : (Fin K → E) × (Fin K → Fin K → E)) :
    (linkFailureCachedStep G active st).1 = metropolisParamConsensusStep G st.1 := by
  ext k; simp [metropolisParamConsensusStep_def, hact]

/-- Constant consensus across local and cached parameters is preserved under any link failures. -/
theorem linkFailureCachedStep_preserves_consensus {K : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (active : Fin K → Fin K → Bool)
    {st : (Fin K → E) × (Fin K → Fin K → E)} {c : E}
    (h1 : ∀ k : Fin K, st.1 k = c) (h2 : ∀ k i : Fin K, st.2 k i = c) :
    (∀ k : Fin K, (linkFailureCachedStep G active st).1 k = c) ∧
      (∀ k i : Fin K, (linkFailureCachedStep G active st).2 k i = c) := by
  have hc : ∀ k i : Fin K, linkFailureCachedParam active st.1 st.2 k i = c := fun k i ↦ by
    rw [linkFailureCachedParam_apply]; split_ifs <;> [exact h1 i; exact h2 k i]
  refine ⟨fun k ↦ ?_, hc⟩
  rw [linkFailureCachedStep_fst, h1 k, Finset.sum_congr rfl fun i _ ↦ by rw [hc k i],
    ← Finset.sum_smul, ← add_smul, metropolisWeight_self_add_sum_neighborFinset, one_smul]

/-- Non-autonomous cached link-failure consensus recursion driven by failure schedule `active`. -/
noncomputable def linkFailureCachedRun {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (active : ℕ → Fin K → Fin K → Bool)
    (st₀ : (Fin K → E) × (Fin K → Fin K → E)) : ℕ → (Fin K → E) × (Fin K → Fin K → E)
  | 0 => st₀
  | p + 1 => linkFailureCachedStep G (active p) (linkFailureCachedRun G active st₀ p)

/-- Initial state of `linkFailureCachedRun`. -/
@[simp, grind =]
theorem linkFailureCachedRun_zero {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (active : ℕ → Fin K → Fin K → Bool)
    (st₀ : (Fin K → E) × (Fin K → Fin K → E)) :
    linkFailureCachedRun G active st₀ 0 = st₀ := by rfl

/-- Inductive step of `linkFailureCachedRun`. -/
@[simp, grind =]
theorem linkFailureCachedRun_succ {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (active : ℕ → Fin K → Fin K → Bool)
    (st₀ : (Fin K → E) × (Fin K → Fin K → E)) (p : ℕ) : linkFailureCachedRun G active st₀
      (p + 1) = linkFailureCachedStep G (active p) (linkFailureCachedRun G active st₀ p) := by rfl

/-- When all links are restored from time `T`, `linkFailureCachedRun` converges in consensus MSE. -/
theorem linkFailureCachedStep_recovers {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (hG : G.Connected) (hAper : ¬ G.IsBipartite ∨ ∃ k : Fin K, 0 < metropolisWeight G k k)
    (active : ℕ → Fin K → Fin K → Bool) {T : ℕ}
    (hrest : ∀ t ≥ T, ∀ k i : Fin K, active t k i = true)
    (st₀ : (Fin K → EuclideanSpace ℝ (Fin 2)) ×
      (Fin K → Fin K → EuclideanSpace ℝ (Fin 2))) :
    Tendsto (fun p ↦ consensusMSE (linkFailureCachedRun G active st₀ (T + p)).1)
      atTop (nhds 0) := by
  have hrun : ∀ p : ℕ, (linkFailureCachedRun G active st₀ (T + p)).1 =
      (metropolisParamConsensusStep G)^[p] (linkFailureCachedRun G active st₀ T).1 := by
    intro p; induction p with
    | zero => simp
    | succ p ih =>
      rw [← Nat.add_assoc, linkFailureCachedRun_succ, linkFailureCachedStep_all_active G
        (active (T + p)) (hrest (T + p) (Nat.le_add_right T p)), ih, Function.iterate_succ_apply']
  simp_rw [hrun]; exact tendsto_consensusMSE_metropolisParamConsensusStep G hG hAper
    (linkFailureCachedRun G active st₀ T).1

/-! ### Section VI: 6-User Cooperative Network Witness -/

/-- The 6-user connected non-bipartite cooperative network (`C_6` with chord `0 ~ 2`). -/
def cooperativeSixUserGraph : SimpleGraph (Fin 6) where
  Adj u v := cycleSixGraph.Adj u v ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  loopless := ⟨fun u h ↦ by rcases h with h | ⟨rfl, h2⟩ | ⟨rfl, h0⟩ <;>
    [exact cycleSixGraph.loopless.irrefl u h; cases h2; cases h0]⟩

/-- Adjacency characterization of `cooperativeSixUserGraph`. -/
@[simp, grind =]
theorem cooperativeSixUserGraph_adj_iff (u v : Fin 6) : cooperativeSixUserGraph.Adj u v ↔
    cycleSixGraph.Adj u v ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by rfl

/-- Decidable adjacency instance for `cooperativeSixUserGraph`. -/
instance instDecidableRelCooperativeSixUserGraphAdj : DecidableRel cooperativeSixUserGraph.Adj :=
  fun u v ↦ decidable_of_iff (cycleSixGraph.Adj u v ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0))
    (cooperativeSixUserGraph_adj_iff u v).symm

/-- `cooperativeSixUserGraph` is connected. -/
theorem cooperativeSixUserGraph_connected : cooperativeSixUserGraph.Connected :=
  cycleSixGraph_connected.mono fun _ _ h ↦ (cooperativeSixUserGraph_adj_iff _ _).mpr (Or.inl h)

/-- Every user in `cooperativeSixUserGraph` has a nonempty neighbor set. -/
theorem cooperativeSixUserGraph_neighborFinset_nonempty (k : Fin 6) :
    (cooperativeSixUserGraph.neighborFinset k).Nonempty :=
  ⟨k + 1, (cooperativeSixUserGraph.mem_neighborFinset k (k + 1)).mpr
    ((cooperativeSixUserGraph_adj_iff k (k + 1)).mpr
      (Or.inl ((cycleSixGraph_adj_iff k (k + 1)).mpr (Or.inr (by simp)))))⟩

/-- `cooperativeSixUserGraph` is non-bipartite (triangle `0 - 1 - 2 - 0`). -/
theorem not_isBipartite_cooperativeSixUserGraph : ¬ cooperativeSixUserGraph.IsBipartite := by
  rintro ⟨col⟩
  have h01 : col 0 ≠ col 1 := col.valid (by rw [cooperativeSixUserGraph_adj_iff]; decide)
  have h12 : col 1 ≠ col 2 := col.valid (by rw [cooperativeSixUserGraph_adj_iff]; decide)
  have h02 : col 0 ≠ col 2 := col.valid (by rw [cooperativeSixUserGraph_adj_iff]; decide); omega

/-- Exponential consensus convergence on `cooperativeSixUserGraph`. -/
theorem cooperativeSixUser_consensus_converges (θ₀ : Fin 6 → EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun p ↦ consensusMSE ((metropolisParamConsensusStep cooperativeSixUserGraph)^[p] θ₀))
      atTop (nhds 0) :=
  tendsto_consensusMSE_metropolisParamConsensusStep_of_not_isBipartite
    cooperativeSixUserGraph cooperativeSixUserGraph_connected
    not_isBipartite_cooperativeSixUserGraph θ₀

/-- Intended-domain 6-user cooperative consensus witness. -/
theorem cooperativeSixUser_consensus_witness :
    cooperativeSixUserGraph.Connected ∧
      (∀ k : Fin 6, (cooperativeSixUserGraph.neighborFinset k).Nonempty) ∧
      ¬ cooperativeSixUserGraph.IsBipartite ∧
      (∀ k : Fin 6, ∑ i : Fin 6, metropolisWeight cooperativeSixUserGraph k i = 1) ∧
      ∃ θ₀ : Fin 6 → EuclideanSpace ℝ (Fin 2), (∀ k : Fin 6, 0 < θ₀ k 1) ∧
        0 < consensusMSE θ₀ ∧ Tendsto (fun p ↦ consensusMSE
          ((metropolisParamConsensusStep cooperativeSixUserGraph)^[p] θ₀)) atTop (nhds 0) := by
  let θ₀ : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ if k.val % 2 = 0 then gaussianNaturalParam 1 1 else gaussianNaturalParam (-1) 1
  have hmse_pos : 0 < consensusMSE θ₀ := by
    refine lt_of_le_of_ne (consensusMSE_nonneg θ₀) (Ne.symm fun hz ↦ ?_)
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      ((consensusMSE_eq_zero_iff θ₀).mp hz 0 1)
    simp [θ₀] at h0; norm_num at h0
  exact ⟨cooperativeSixUserGraph_connected, cooperativeSixUserGraph_neighborFinset_nonempty,
    not_isBipartite_cooperativeSixUserGraph, sum_metropolisWeight_right cooperativeSixUserGraph,
    θ₀, fun k ↦ by dsimp [θ₀]; split_ifs <;> simp, hmse_pos,
    cooperativeSixUser_consensus_converges θ₀⟩

end Papers.arxiv_1710_08590
