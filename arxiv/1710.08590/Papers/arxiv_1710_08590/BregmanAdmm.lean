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

public import Papers.arxiv_1710_08590.BregmanDuality
public import Papers.arxiv_1710_08590.BeliefConsensusRepair

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Bregman ADMM Updates and Section V.B Case-2 Refutations

Formalizes the Section V.B Bregman ADMM updates and Case-2 refutations of `arXiv:1710.08590v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Literal paper primal, auxiliary, and dual updates (`paperBregmanAdmmStep`), symmetric-dual-index
   variant (`piSymmBregmanAdmmStep`), and node-dependent adaptive-penalty variant
   (`adaptivePaperBregmanAdmmStep`).
2. Standard-axiom Case-2 refutations of fixed-point existence on connected networks with
   heterogeneous inputs (for both uniform `c > 0` and node-dependent `c_k > 0`) and geometric
   divergence on $K_2$ at rate $(5/3)^p$.
3. Exact second-derivative formulas for both the single-variable and product-integrand KL
   objectives refuting the claimed $1 / \rho_k$ expression, and the missing $1/K$ exponent
   refutation for consensus product minimizers when $K \ge 2$.
4. See `Papers.arxiv_1710_08590.BregmanDuality` for Bregman–KL duality and Lagrangians, and
   `Papers.arxiv_1710_08590.ConsensusAdmmRepair` for the sign-corrected Euclidean ADMM repair.
-/

public section

open Filter Matrix Set SimpleGraph
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_1710_08590

/-! ### Section V.B Case-2 Refutations: Literal Updates and Adaptive-Penalty Variant -/

/-- Literal paper primal update using `+ λ_{ki}` in the numerator. -/
noncomputable def paperBregmanAdmmThetaUpdate {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ₀ pi_var : Fin K → E)
    (lam : Fin K → Fin K → E) (k : Fin K) : E :=
  (1 + c * ((G.degree k : ℝ) + 1))⁻¹ •
    (θ₀ k + ∑ i ∈ closedNeighborFinset G k, (lam k i + c • pi_var i))

/-- Definitional unfolding of `paperBregmanAdmmThetaUpdate`. -/
theorem paperBregmanAdmmThetaUpdate_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ₀ pi_var : Fin K → E)
    (lam : Fin K → Fin K → E) (k : Fin K) :
    paperBregmanAdmmThetaUpdate G c θ₀ pi_var lam k = (1 + c * ((G.degree k : ℝ) + 1))⁻¹ •
      (θ₀ k + ∑ i ∈ closedNeighborFinset G k, (lam k i + c • pi_var i)) := by rfl

/-- Literal paper auxiliary update using `- λ_{ki}` in the numerator. -/
noncomputable def paperBregmanAdmmPiUpdate {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ_next : Fin K → E)
    (lam : Fin K → Fin K → E) (k : Fin K) : E :=
  (c * ((G.degree k : ℝ) + 1))⁻¹ • ∑ i ∈ closedNeighborFinset G k, (c • θ_next i - lam k i)

/-- Definitional unfolding of `paperBregmanAdmmPiUpdate`. -/
theorem paperBregmanAdmmPiUpdate_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ_next : Fin K → E)
    (lam : Fin K → Fin K → E) (k : Fin K) :
    paperBregmanAdmmPiUpdate G c θ_next lam k = (c * ((G.degree k : ℝ) + 1))⁻¹ •
      ∑ i ∈ closedNeighborFinset G k, (c • θ_next i - lam k i) := by rfl

/-- Symmetric-dual-index auxiliary update variant using `- λ_{ik}` in the numerator. -/
noncomputable def paperBregmanAdmmPiSymmUpdate {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ_next : Fin K → E)
    (lam : Fin K → Fin K → E) (k : Fin K) : E :=
  (c * ((G.degree k : ℝ) + 1))⁻¹ • ∑ i ∈ closedNeighborFinset G k, (c • θ_next i - lam i k)

/-- Definitional unfolding of `paperBregmanAdmmPiSymmUpdate`. -/
theorem paperBregmanAdmmPiSymmUpdate_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ_next : Fin K → E)
    (lam : Fin K → Fin K → E) (k : Fin K) :
    paperBregmanAdmmPiSymmUpdate G c θ_next lam k = (c * ((G.degree k : ℝ) + 1))⁻¹ •
      ∑ i ∈ closedNeighborFinset G k, (c • θ_next i - lam i k) := by rfl

/-- Literal paper dual update `λ_{ki} + c • (θ_next k - pi_next i)`. -/
noncomputable def paperBregmanAdmmLambdaUpdate {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (θ_next pi_next : Fin K → E) (lam : Fin K → Fin K → E) (k i : Fin K) : E :=
  lam k i + c • (θ_next k - pi_next i)

/-- Definitional unfolding of `paperBregmanAdmmLambdaUpdate`. -/
theorem paperBregmanAdmmLambdaUpdate_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (θ_next pi_next : Fin K → E) (lam : Fin K → Fin K → E) (k i : Fin K) :
    paperBregmanAdmmLambdaUpdate c θ_next pi_next lam k i =
      lam k i + c • (θ_next k - pi_next i) := by rfl

/-- One full iteration of the literal paper updates. -/
noncomputable def paperBregmanAdmmStep {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ₀ : Fin K → E)
    (state : (Fin K → E) × (Fin K → E) × (Fin K → Fin K → E)) :
    (Fin K → E) × (Fin K → E) × (Fin K → Fin K → E) :=
  let θ_next := paperBregmanAdmmThetaUpdate G c θ₀ state.2.1 state.2.2
  let pi_next := paperBregmanAdmmPiUpdate G c θ_next state.2.2
  (θ_next, pi_next, paperBregmanAdmmLambdaUpdate c θ_next pi_next state.2.2)

/-- Definitional unfolding of `paperBregmanAdmmStep`. -/
theorem paperBregmanAdmmStep_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ₀ : Fin K → E)
    (state : (Fin K → E) × (Fin K → E) × (Fin K → Fin K → E)) :
    paperBregmanAdmmStep G c θ₀ state =
      let θ_next := paperBregmanAdmmThetaUpdate G c θ₀ state.2.1 state.2.2
      let pi_next := paperBregmanAdmmPiUpdate G c θ_next state.2.2
      (θ_next, pi_next, paperBregmanAdmmLambdaUpdate c θ_next pi_next state.2.2) := by rfl

/-- One full iteration using `paperBregmanAdmmPiSymmUpdate` (`- λ_{ik}`). -/
noncomputable def piSymmBregmanAdmmStep {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ₀ : Fin K → E)
    (state : (Fin K → E) × (Fin K → E) × (Fin K → Fin K → E)) :
    (Fin K → E) × (Fin K → E) × (Fin K → Fin K → E) :=
  let θ_next := paperBregmanAdmmThetaUpdate G c θ₀ state.2.1 state.2.2
  let pi_next := paperBregmanAdmmPiSymmUpdate G c θ_next state.2.2
  (θ_next, pi_next, paperBregmanAdmmLambdaUpdate c θ_next pi_next state.2.2)

/-- Definitional unfolding of `piSymmBregmanAdmmStep`. -/
theorem piSymmBregmanAdmmStep_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : ℝ) (θ₀ : Fin K → E)
    (state : (Fin K → E) × (Fin K → E) × (Fin K → Fin K → E)) :
    piSymmBregmanAdmmStep G c θ₀ state =
      let θ_next := paperBregmanAdmmThetaUpdate G c θ₀ state.2.1 state.2.2
      let pi_next := paperBregmanAdmmPiSymmUpdate G c θ_next state.2.2
      (θ_next, pi_next, paperBregmanAdmmLambdaUpdate c θ_next pi_next state.2.2) := by rfl

/-- Node-dependent adaptive-penalty primal update with per-user penalty `c k`. -/
noncomputable def adaptivePaperBregmanAdmmThetaUpdate {K : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : Fin K → ℝ)
    (θ₀ pi_var : Fin K → E) (lam : Fin K → Fin K → E) (k : Fin K) : E :=
  (1 + c k * ((G.degree k : ℝ) + 1))⁻¹ •
    (θ₀ k + ∑ i ∈ closedNeighborFinset G k, (lam k i + c k • pi_var i))

/-- Definitional unfolding of `adaptivePaperBregmanAdmmThetaUpdate`. -/
theorem adaptivePaperBregmanAdmmThetaUpdate_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : Fin K → ℝ) (θ₀ pi_var : Fin K → E)
    (lam : Fin K → Fin K → E) (k : Fin K) :
    adaptivePaperBregmanAdmmThetaUpdate G c θ₀ pi_var lam k =
      (1 + c k * ((G.degree k : ℝ) + 1))⁻¹ •
        (θ₀ k + ∑ i ∈ closedNeighborFinset G k, (lam k i + c k • pi_var i)) := by rfl

/-- Node-dependent adaptive-penalty auxiliary update with per-user penalty `c k`. -/
noncomputable def adaptivePaperBregmanAdmmPiUpdate {K : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : Fin K → ℝ)
    (θ_next : Fin K → E) (lam : Fin K → Fin K → E) (k : Fin K) : E :=
  (c k * ((G.degree k : ℝ) + 1))⁻¹ • ∑ i ∈ closedNeighborFinset G k, (c k • θ_next i - lam k i)

/-- Definitional unfolding of `adaptivePaperBregmanAdmmPiUpdate`. -/
theorem adaptivePaperBregmanAdmmPiUpdate_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : Fin K → ℝ) (θ_next : Fin K → E)
    (lam : Fin K → Fin K → E) (k : Fin K) :
    adaptivePaperBregmanAdmmPiUpdate G c θ_next lam k =
      (c k * ((G.degree k : ℝ) + 1))⁻¹ •
        ∑ i ∈ closedNeighborFinset G k, (c k • θ_next i - lam k i) := by rfl

/-- Node-dependent adaptive-penalty dual update `λ_{ki} + c k • (θ_next k - pi_next i)`. -/
noncomputable def adaptivePaperBregmanAdmmLambdaUpdate {K : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (c : Fin K → ℝ) (θ_next pi_next : Fin K → E) (lam : Fin K → Fin K → E)
    (k i : Fin K) : E :=
  lam k i + c k • (θ_next k - pi_next i)

/-- Definitional unfolding of `adaptivePaperBregmanAdmmLambdaUpdate`. -/
theorem adaptivePaperBregmanAdmmLambdaUpdate_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : Fin K → ℝ) (θ_next pi_next : Fin K → E) (lam : Fin K → Fin K → E) (k i : Fin K) :
    adaptivePaperBregmanAdmmLambdaUpdate c θ_next pi_next lam k i =
      lam k i + c k • (θ_next k - pi_next i) := by rfl

/-- One full iteration of the node-dependent adaptive-penalty literal Bregman ADMM updates. -/
noncomputable def adaptivePaperBregmanAdmmStep {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : Fin K → ℝ) (θ₀ : Fin K → E)
    (state : (Fin K → E) × (Fin K → E) × (Fin K → Fin K → E)) :
    (Fin K → E) × (Fin K → E) × (Fin K → Fin K → E) :=
  let θ_next := adaptivePaperBregmanAdmmThetaUpdate G c θ₀ state.2.1 state.2.2
  let pi_next := adaptivePaperBregmanAdmmPiUpdate G c θ_next state.2.2
  (θ_next, pi_next, adaptivePaperBregmanAdmmLambdaUpdate c θ_next pi_next state.2.2)

/-- Definitional unfolding of `adaptivePaperBregmanAdmmStep`. -/
theorem adaptivePaperBregmanAdmmStep_def {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (c : Fin K → ℝ) (θ₀ : Fin K → E)
    (state : (Fin K → E) × (Fin K → E) × (Fin K → Fin K → E)) :
    adaptivePaperBregmanAdmmStep G c θ₀ state =
      let θ_next := adaptivePaperBregmanAdmmThetaUpdate G c θ₀ state.2.1 state.2.2
      let pi_next := adaptivePaperBregmanAdmmPiUpdate G c θ_next state.2.2
      (θ_next, pi_next, adaptivePaperBregmanAdmmLambdaUpdate c θ_next pi_next state.2.2) := by rfl

/-- **Case-2 Refutation (Adaptive Local Fixed-Point Impossibility)**: on any connected network with
positive per-user penalties `c : Fin K → ℝ` and non-constant `θ₀`, no state satisfies local
fixed-point stationarity. -/
theorem adaptiveLiteralBregmanAdmm_no_local_fixedPoint {K : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hG : G.Connected)
    {c : Fin K → ℝ} (hc : ∀ k : Fin K, 0 < c k) {θ₀ : Fin K → E}
    (hnonconst : ∃ k₁ k₂ : Fin K, θ₀ k₁ ≠ θ₀ k₂) (θ pi_var : Fin K → E)
    (lam : Fin K → Fin K → E)
    (hθ : adaptivePaperBregmanAdmmThetaUpdate G c θ₀ pi_var lam = θ)
    (hpi : adaptivePaperBregmanAdmmPiUpdate G c θ lam = pi_var)
    (hlam : ∀ k : Fin K, ∀ i ∈ closedNeighborFinset G k,
      adaptivePaperBregmanAdmmLambdaUpdate c θ pi_var lam k i = lam k i) : False := by
  have hθ_eq_pi : ∀ k : Fin K, ∀ i ∈ closedNeighborFinset G k, θ k = pi_var i := fun k i hi ↦
    sub_eq_zero.mp ((smul_eq_zero.mp (add_eq_left.mp
      ((adaptivePaperBregmanAdmmLambdaUpdate_def c θ pi_var lam k i).symm.trans
        (hlam k i hi)))).resolve_left (hc k).ne')
  have hadj : ∀ {u v : Fin K}, G.Adj u v → θ u = θ v := fun {u v} huv ↦
    (hθ_eq_pi u v ((mem_closedNeighborFinset G u v).mpr (Or.inr huv))).trans
      (hθ_eq_pi v v ((mem_closedNeighborFinset G v v).mpr (Or.inl rfl))).symm
  have hwalk : ∀ {u v : Fin K}, G.Walk u v → θ u = θ v := by
    intro u v w; induction w with | nil => rfl | cons h _ ih => exact (hadj h).trans ih
  have hθ_const : ∀ u v : Fin K, θ u = θ v := fun u v ↦
    hwalk (Classical.choice (hG.preconnected u v))
  have hθ_pi : ∀ k i : Fin K, θ k = pi_var i := fun k i ↦
    (hθ_const k i).trans (hθ_eq_pi i i ((mem_closedNeighborFinset G i i).mpr (Or.inl rfl)))
  have hlam_zero : ∀ k : Fin K, ∑ i ∈ closedNeighborFinset G k, lam k i = 0 := fun k ↦ by
    have hck := hc k
    have ha : (0 : ℝ) < c k * ((G.degree k : ℝ) + 1) := by positivity
    have hmul := congrArg ((c k * ((G.degree k : ℝ) + 1)) • ·) (congr_fun hpi k)
    rw [adaptivePaperBregmanAdmmPiUpdate_def, smul_inv_smul₀ ha.ne', Finset.sum_sub_distrib,
      Finset.sum_congr rfl (fun i _ ↦ by rw [hθ_pi i k]), sum_closedNeighbor_smul_const] at hmul
    exact sub_eq_self.mp hmul
  have hθ_eq_θ₀ : ∀ k : Fin K, θ k = θ₀ k := fun k ↦ by
    have hck := hc k
    have ha : (0 : ℝ) < 1 + c k * ((G.degree k : ℝ) + 1) := by positivity
    have hmul := congrArg ((1 + c k * ((G.degree k : ℝ) + 1)) • ·) (congr_fun hθ k)
    rw [adaptivePaperBregmanAdmmThetaUpdate_def, smul_inv_smul₀ ha.ne', Finset.sum_add_distrib,
      hlam_zero k, zero_add, Finset.sum_congr rfl (fun i _ ↦ by rw [← hθ_pi k i]),
      sum_closedNeighbor_smul_const, add_smul, one_smul] at hmul
    exact add_right_cancel hmul.symm
  obtain ⟨k₁, k₂, hne⟩ := hnonconst
  exact hne ((hθ_eq_θ₀ k₁).symm.trans ((hθ_const k₁ k₂).trans (hθ_eq_θ₀ k₂)))

/-- **Case-2 Refutation (Local Fixed-Point Impossibility)**: on any connected network with
`0 < c` and non-constant `θ₀`, no state satisfies local fixed-point stationarity. -/
theorem literalBregmanAdmm_no_local_fixedPoint {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hG : G.Connected)
    {c : ℝ} (hc : 0 < c) {θ₀ : Fin K → E} (hnonconst : ∃ k₁ k₂ : Fin K, θ₀ k₁ ≠ θ₀ k₂)
    (θ pi_var : Fin K → E) (lam : Fin K → Fin K → E)
    (hθ : paperBregmanAdmmThetaUpdate G c θ₀ pi_var lam = θ)
    (hpi : paperBregmanAdmmPiUpdate G c θ lam = pi_var)
    (hlam : ∀ k : Fin K, ∀ i ∈ closedNeighborFinset G k,
      paperBregmanAdmmLambdaUpdate c θ pi_var lam k i = lam k i) : False :=
  adaptiveLiteralBregmanAdmm_no_local_fixedPoint G hG (fun _ ↦ hc) hnonconst θ pi_var lam hθ hpi
    hlam

/-- **Case-2 Refutation (Fixed-Point Impossibility of Literal Updates)**: for any connected
network `G`, penalty `0 < c`, and non-constant `θ₀`, `paperBregmanAdmmStep G c θ₀` has NO fixed
point. -/
theorem literalBregmanAdmm_no_fixedPoint {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hG : G.Connected)
    {c : ℝ} (hc : 0 < c) {θ₀ : Fin K → E} (hnonconst : ∃ k₁ k₂ : Fin K, θ₀ k₁ ≠ θ₀ k₂)
    (state : (Fin K → E) × (Fin K → E) × (Fin K → Fin K → E)) :
    paperBregmanAdmmStep G c θ₀ state ≠ state := by
  intro hfix; rcases state with ⟨θ, pi_var, lam⟩
  have hθ : paperBregmanAdmmThetaUpdate G c θ₀ pi_var lam = θ := congrArg Prod.fst hfix
  have hpi : paperBregmanAdmmPiUpdate G c θ lam = pi_var := by
    have h1 := congrArg (fun s ↦ s.2.1) hfix; dsimp [paperBregmanAdmmStep] at h1; rwa [hθ] at h1
  exact literalBregmanAdmm_no_local_fixedPoint G hG hc hnonconst θ pi_var lam hθ hpi fun k i _ ↦ by
    have h1 := congrArg (fun s ↦ s.2.2 k i) hfix
    dsimp [paperBregmanAdmmStep] at h1; rwa [hθ, hpi] at h1

/-- **Case-2 Refutation (Adaptive Node-Dependent Fixed-Point Impossibility)**: allowing positive
per-user penalties `c : Fin K → ℝ` (`∀ k, 0 < c k`) does not restore fixed points; on any
connected network `G` with non-constant `θ₀`, `adaptivePaperBregmanAdmmStep G c θ₀` still has NO
fixed point. -/
theorem adaptiveLiteralBregmanAdmm_no_fixedPoint {K : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (hG : G.Connected)
    {c : Fin K → ℝ} (hc : ∀ k : Fin K, 0 < c k) {θ₀ : Fin K → E}
    (hnonconst : ∃ k₁ k₂ : Fin K, θ₀ k₁ ≠ θ₀ k₂)
    (state : (Fin K → E) × (Fin K → E) × (Fin K → Fin K → E)) :
    adaptivePaperBregmanAdmmStep G c θ₀ state ≠ state := by
  intro hfix; rcases state with ⟨θ, pi_var, lam⟩
  have hθ : adaptivePaperBregmanAdmmThetaUpdate G c θ₀ pi_var lam = θ := congrArg Prod.fst hfix
  have hpi : adaptivePaperBregmanAdmmPiUpdate G c θ lam = pi_var := by
    have h1 := congrArg (fun s ↦ s.2.1) hfix
    dsimp [adaptivePaperBregmanAdmmStep] at h1; rwa [hθ] at h1
  exact adaptiveLiteralBregmanAdmm_no_local_fixedPoint G hG hc hnonconst θ pi_var lam hθ hpi
    fun k i _ ↦ by
      have h1 := congrArg (fun s ↦ s.2.2 k i) hfix
      dsimp [adaptivePaperBregmanAdmmStep] at h1; rwa [hθ, hpi] at h1

private lemma topFinTwo_closedNeighborFinset (k : Fin 2) :
    closedNeighborFinset (⊤ : SimpleGraph (Fin 2)) k = Finset.univ := by
  ext i; fin_cases k <;> fin_cases i <;> simp [mem_closedNeighborFinset]

private lemma topFinTwo_degree (k : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree k = 1 := by
  fin_cases k <;> simp [complete_graph_degree]

private def diffLamRow {E : Type*} [AddCommGroup E] (lam : Fin 2 → Fin 2 → E) : E :=
  (lam 0 0 + lam 0 1) - (lam 1 0 + lam 1 1)

private lemma paperTheta_topFinTwo_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ₀ pi_var : Fin 2 → E) (lam : Fin 2 → Fin 2 → E) :
    paperBregmanAdmmThetaUpdate (⊤ : SimpleGraph (Fin 2)) 1 θ₀ pi_var lam 0 -
        paperBregmanAdmmThetaUpdate (⊤ : SimpleGraph (Fin 2)) 1 θ₀ pi_var lam 1 =
      (1 / 3 : ℝ) • ((θ₀ 0 - θ₀ 1) + diffLamRow lam) := by
  simp only [paperBregmanAdmmThetaUpdate_def, topFinTwo_degree, topFinTwo_closedNeighborFinset,
    Fin.sum_univ_two, one_smul, Nat.cast_one, diffLamRow]
  rw [show (1 + (1 : ℝ) * (1 + 1))⁻¹ = (1 / 3 : ℝ) by norm_num, ← smul_sub]; congr 1; module

private lemma paperLambda_topFinTwo_diffLamRow {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ_next pi_next : Fin 2 → E) (lam : Fin 2 → Fin 2 → E) :
    diffLamRow (paperBregmanAdmmLambdaUpdate 1 θ_next pi_next lam) =
      diffLamRow lam + (2 : ℝ) • (θ_next 0 - θ_next 1) := by
  simp only [diffLamRow, paperBregmanAdmmLambdaUpdate_def, one_smul]; rw [two_smul ℝ]; module

private lemma topFinTwo_divergentStep_geom {E : Type*} [AddCommGroup E] [Module ℝ E]
    (piFn : (Fin 2 → E) → (Fin 2 → Fin 2 → E) → Fin 2 → E)
    (θ₀ : Fin 2 → E) (init : (Fin 2 → E) × (Fin 2 → E) × (Fin 2 → Fin 2 → E))
    (hlam0 : diffLamRow init.2.2 = 0) (p : ℕ) :
    let step : (Fin 2 → E) × (Fin 2 → E) × (Fin 2 → Fin 2 → E) →
        (Fin 2 → E) × (Fin 2 → E) × (Fin 2 → Fin 2 → E) := fun st ↦
      let θ_next := paperBregmanAdmmThetaUpdate (⊤ : SimpleGraph (Fin 2)) 1 θ₀ st.2.1 st.2.2
      let pi_next := piFn θ_next st.2.2
      (θ_next, pi_next, paperBregmanAdmmLambdaUpdate 1 θ_next pi_next st.2.2)
    (step^[p + 1] init).1 0 - (step^[p + 1] init).1 1 =
      ((1 / 3 : ℝ) * (5 / 3 : ℝ) ^ p) • (θ₀ 0 - θ₀ 1) := by
  intro step
  have hrec : ∀ q : ℕ,
      diffLamRow (step^[q] init).2.2 + (θ₀ 0 - θ₀ 1) = (5 / 3 : ℝ) ^ q • (θ₀ 0 - θ₀ 1) := by
    intro q; induction q with
    | zero => simp [hlam0]
    | succ q ih =>
      rw [Function.iterate_succ_apply']; set st := step^[q] init
      have hdiff : (step st).1 0 - (step st).1 1 =
          (1 / 3 : ℝ) • (diffLamRow st.2.2 + (θ₀ 0 - θ₀ 1)) := by
        dsimp only [step]; rw [paperTheta_topFinTwo_sub, add_comm]
      rw [show diffLamRow (step st).2.2 + (θ₀ 0 - θ₀ 1) = (1 + 2 * (1 / 3 : ℝ)) •
          (diffLamRow st.2.2 + (θ₀ 0 - θ₀ 1)) from by
        rw [paperLambda_topFinTwo_diffLamRow, hdiff, add_smul, one_smul, smul_smul]; module,
        ih, smul_smul, show (1 + 2 * (1 / 3 : ℝ)) * (5 / 3 : ℝ) ^ q = (5 / 3 : ℝ) ^ (q + 1) by
          ring]
  rw [Function.iterate_succ_apply']; dsimp only [step]
  rw [paperTheta_topFinTwo_sub, add_comm (θ₀ 0 - θ₀ 1), hrec p, smul_smul]

private lemma topFinTwo_diverges_of_piFn
    (piFn : (Fin 2 → EuclideanSpace ℝ (Fin 2)) →
      (Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    let θ₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then !₂[1, 1] else !₂[3, 1]
    let init := (θ₀, θ₀, (0 : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)))
    let step := fun st : (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) ×
        (Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)) ↦
      let θ_next := paperBregmanAdmmThetaUpdate (⊤ : SimpleGraph (Fin 2)) 1 θ₀ st.2.1 st.2.2
      let pi_next := piFn θ_next st.2.2
      (θ_next, pi_next, paperBregmanAdmmLambdaUpdate 1 θ_next pi_next st.2.2)
    (∀ p : ℕ, ‖(step^[p + 1] init).1 0 - (step^[p + 1] init).1 1‖ =
        (2 / 3 : ℝ) * (5 / 3 : ℝ) ^ p) ∧
      (∀ B : ℝ, ∃ p : ℕ, B < ‖(step^[p] init).1 0 - (step^[p] init).1 1‖) := by
  intro θ₀ init step
  have hnorm0 : ‖θ₀ 0 - θ₀ 1‖ = 2 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
    rw [euclideanSpace_fin2_norm_sq]; simp [θ₀]; norm_num
  have hclosed : ∀ p : ℕ, ‖(step^[p + 1] init).1 0 - (step^[p + 1] init).1 1‖ =
      (2 / 3 : ℝ) * (5 / 3 : ℝ) ^ p := fun p ↦ by
    rw [topFinTwo_divergentStep_geom piFn θ₀ init (by simp [init, diffLamRow]) p,
      norm_smul, Real.norm_of_nonneg (by positivity), hnorm0]; ring
  refine ⟨hclosed, fun B ↦ ?_⟩
  obtain ⟨p, hp⟩ := (((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 5 / 3)).const_mul_atTop
    (by norm_num : (0 : ℝ) < 2 / 3)).eventually_gt_atTop B).exists
  exact ⟨p + 1, (hclosed p).symm ▸ hp⟩

/-- **Case-2 Refutation (Geometric Divergence of Literal Updates on `K₂`)**: on `K₂` with `c = 1`
and `θ₀ = fun k ↦ if k = 0 then !₂[1, 1] else !₂[3, 1]`, the inter-user primal gap diverges
geometrically at rate `(5 / 3) ^ p`, exceeding every bound `B : ℝ`. -/
theorem literalBregmanAdmm_diverges_twoUser :
    let G : SimpleGraph (Fin 2) := ⊤
    let θ₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then !₂[1, 1] else !₂[3, 1]
    let init : (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) ×
        (Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)) := (θ₀, θ₀, 0)
    (∀ p : ℕ, ‖((paperBregmanAdmmStep G 1 θ₀)^[p + 1] init).1 0 -
        ((paperBregmanAdmmStep G 1 θ₀)^[p + 1] init).1 1‖ = (2 / 3 : ℝ) * (5 / 3 : ℝ) ^ p) ∧
      (∀ B : ℝ, ∃ p : ℕ, B < ‖((paperBregmanAdmmStep G 1 θ₀)^[p] init).1 0 -
        ((paperBregmanAdmmStep G 1 θ₀)^[p] init).1 1‖) :=
  topFinTwo_diverges_of_piFn (paperBregmanAdmmPiUpdate ⊤ 1)

/-- **Case-2 Refutation (Geometric Divergence of the `- λ_{ik}` Variant on `K₂`)**: on `K₂` with
`c = 1` and `θ₀ = fun k ↦ if k = 0 then !₂[1, 1] else !₂[3, 1]`, `piSymmBregmanAdmmStep` also
diverges geometrically at rate `(5 / 3) ^ p`. -/
theorem piSymmBregmanAdmm_diverges_twoUser :
    let G : SimpleGraph (Fin 2) := ⊤
    let θ₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then !₂[1, 1] else !₂[3, 1]
    let init : (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) ×
        (Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)) := (θ₀, θ₀, 0)
    (∀ p : ℕ, ‖((piSymmBregmanAdmmStep G 1 θ₀)^[p + 1] init).1 0 -
        ((piSymmBregmanAdmmStep G 1 θ₀)^[p + 1] init).1 1‖ = (2 / 3 : ℝ) * (5 / 3 : ℝ) ^ p) ∧
      (∀ B : ℝ, ∃ p : ℕ, B < ‖((piSymmBregmanAdmmStep G 1 θ₀)^[p] init).1 0 -
        ((piSymmBregmanAdmmStep G 1 θ₀)^[p] init).1 1‖) :=
  topFinTwo_diverges_of_piFn (paperBregmanAdmmPiSymmUpdate ⊤ 1)

/-! ### KL Second-Derivative and Consensus-Exponent Case-2 Refutations -/

/-- Exact second derivative of `r ↦ μ * Real.log (μ / r)` on `Ioi 0` when `0 < μ`. -/
theorem prop2_kl_second_deriv_exact {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    deriv (deriv (fun x : ℝ ↦ μ * Real.log (μ / x))) r = μ / r ^ 2 :=
  (prop2_kl_second_deriv_pos hr hμ).2.2.1

/-- **Case-2 Refutation (KL Second-Derivative Formula Erratum)**: the second derivative of
`r ↦ μ * Real.log (μ / r)` equals `μ / r ^ 2`, which differs from `1 / r` at `μ = 2, r = 1`. -/
theorem kl_second_deriv_erratum :
    (∀ {μ r : ℝ}, 0 < μ → 0 < r →
      deriv (deriv (fun x : ℝ ↦ μ * Real.log (μ / x))) r = μ / r ^ 2) ∧
      deriv (deriv (fun x : ℝ ↦ (2 : ℝ) * Real.log ((2 : ℝ) / x))) 1 ≠ 1 / 1 := by
  refine ⟨fun hμ hr ↦ prop2_kl_second_deriv_exact hμ hr, ?_⟩
  rw [prop2_kl_second_deriv_exact (by norm_num) one_pos]; norm_num

/-- Exact second derivative of the product-integrand KL objective
`r ↦ μ * Real.log (μ / (r * ρ_rest))` on `Ioi 0` when `0 < μ` and `0 < ρ_rest`: it equals
`μ / r ^ 2`, independent of `ρ_rest`. -/
theorem prop2_kl_prod_second_deriv_exact {μ r ρ_rest : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hρ : 0 < ρ_rest) :
    deriv (deriv (fun x : ℝ ↦ μ * Real.log (μ / (x * ρ_rest)))) r = μ / r ^ 2 := by
  have h_ev1 : deriv (fun x : ℝ ↦ μ * Real.log (μ / (x * ρ_rest))) =ᶠ[nhds r]
      fun x : ℝ ↦ -(μ * x⁻¹) := by
    filter_upwards [lt_mem_nhds hr] with x hx
    have hfun : (fun y : ℝ ↦ μ * Real.log (μ / (y * ρ_rest))) =ᶠ[nhds x]
        fun y : ℝ ↦ μ * (Real.log μ - Real.log ρ_rest) - μ * Real.log y := by
      filter_upwards [lt_mem_nhds hx] with y hy
      rw [Real.log_div hμ.ne' (mul_pos hy hρ).ne', Real.log_mul hy.ne' hρ.ne']; ring
    have hd : HasDerivAt (fun y : ℝ ↦ μ * (Real.log μ - Real.log ρ_rest) - μ * Real.log y)
        (0 - μ * x⁻¹) x :=
      (hasDerivAt_const x _).sub ((Real.hasDerivAt_log hx.ne').const_mul μ)
    rw [hfun.deriv_eq, hd.deriv, zero_sub]
  have hd2 : HasDerivAt (fun x : ℝ ↦ -(μ * x⁻¹)) (-(μ * -(r ^ 2)⁻¹)) r :=
    ((hasDerivAt_inv hr.ne').const_mul μ).neg
  rw [h_ev1.deriv_eq, hd2.deriv]; ring

/-- **Case-2 Refutation (Product-Integrand KL Second-Derivative Erratum)**: the second derivative
of `r ↦ μ * Real.log (μ / (r * ρ_rest))` equals `μ / r ^ 2` (independent of `ρ_rest`), which
differs from `1 / r` at `μ = 2, r = 1, ρ_rest = 1`. -/
theorem kl_prod_second_deriv_erratum :
    (∀ {μ r ρ_rest : ℝ}, 0 < μ → 0 < r → 0 < ρ_rest →
      deriv (deriv (fun x : ℝ ↦ μ * Real.log (μ / (x * ρ_rest)))) r = μ / r ^ 2) ∧
      deriv (deriv (fun x : ℝ ↦ (2 : ℝ) * Real.log ((2 : ℝ) / (x * 1)))) 1 ≠ 1 / 1 := by
  refine ⟨fun hμ hr hρ ↦ prop2_kl_prod_second_deriv_exact hμ hr hρ, ?_⟩
  rw [prop2_kl_prod_second_deriv_exact (by norm_num) one_pos one_pos]; norm_num

/-- **Case-2 Refutation (Missing `1 / K` Exponent at Consensus)**: if `K ≥ 2`, `0 < μ`, `μ ≠ 1`,
and all `K` users agree on a common positive belief `ρ k = r` whose product equals `μ`, then the
consensus belief is `r = μ ^ ((K : ℝ)⁻¹)` and strictly differs from `μ` (`r ^ K = μ ≠ μ ^ K`). -/
theorem prop2_l644_missing_invK_exponent_erratum {K : ℕ} (hK : 2 ≤ K) {μ r : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≠ 1) (hr : 0 < r) {ρ : Fin K → ℝ}
    (hcons : ∀ k : Fin K, ρ k = r) (hprod : ∏ k : Fin K, ρ k = μ) :
    r = μ ^ ((K : ℝ)⁻¹) ∧ r ^ K = μ ∧ μ ≠ μ ^ K ∧ r ≠ μ := by
  have hrK : r ^ K = μ := by
    rw [Finset.prod_congr rfl (fun k _ ↦ hcons k), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hprod
    exact hprod
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_rpow : r = μ ^ ((K : ℝ)⁻¹) := by
    rw [← hrK, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_inv_cancel₀ hK0, Real.rpow_one]
  have hμ_ne : μ ≠ μ ^ K := by
    rcases lt_or_gt_of_ne hμ1 with hlt | hgt
    · exact ne_of_gt (by simpa using pow_lt_pow_right_of_lt_one₀ hμ hlt (by omega : 1 < K))
    · exact ne_of_lt (by simpa using pow_lt_pow_right₀ hgt (by omega : 1 < K))
  refine ⟨hr_rpow, hrK, hμ_ne, fun hrm ↦ hμ_ne (hrK.symm.trans (by rw [hrm]))⟩

/-- **Standing-Hypothesis Non-Vacuity Witness for Bregman ADMM Refutations**: both the 2-user
graph `K₂` and `cooperativeSixUserGraph` jointly satisfy connectedness, `0 < c`, heterogeneous
valid Gaussian natural parameters (`0 < θ₀ k 1`), and absence of literal fixed points. -/
theorem bregmanAdmm_refutation_nonvacuity :
    (let G2 : SimpleGraph (Fin 2) := ⊤
     let θ₂ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       fun k ↦ if k = 0 then gaussianNaturalParam 1 1 else gaussianNaturalParam 3 1
     G2.Connected ∧ (0 : ℝ) < 1 ∧ (∃ k₁ k₂ : Fin 2, θ₂ k₁ ≠ θ₂ k₂) ∧
       (∀ k : Fin 2, θ₂ k 1 ≠ 0) ∧
       ∀ state, paperBregmanAdmmStep G2 1 θ₂ state ≠ state) ∧
    (let θ₆ : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
       fun k ↦ if k.val % 2 = 0 then gaussianNaturalParam 1 1 else gaussianNaturalParam (-1) 1
     cooperativeSixUserGraph.Connected ∧ (0 : ℝ) < 1 ∧ (∃ k₁ k₂ : Fin 6, θ₆ k₁ ≠ θ₆ k₂) ∧
       (∀ k : Fin 6, θ₆ k 1 ≠ 0) ∧
       ∀ state, paperBregmanAdmmStep cooperativeSixUserGraph 1 θ₆ state ≠ state) := by
  have hconn2 : (⊤ : SimpleGraph (Fin 2)).Connected := ⟨fun u v ↦ by
    fin_cases u <;> fin_cases v <;>
      first | exact Reachable.refl _ | exact Adj.reachable (by decide)⟩
  have hhet2 : ∃ k₁ k₂ : Fin 2,
      (if k₁ = 0 then gaussianNaturalParam 1 1 else gaussianNaturalParam 3 1) ≠
        (if k₂ = 0 then gaussianNaturalParam 1 1 else gaussianNaturalParam 3 1) :=
    ⟨0, 1, fun h ↦ by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h⟩
  have hhet6 : ∃ k₁ k₂ : Fin 6,
      (if k₁.val % 2 = 0 then gaussianNaturalParam 1 1 else gaussianNaturalParam (-1) 1) ≠
        (if k₂.val % 2 = 0 then gaussianNaturalParam 1 1 else gaussianNaturalParam (-1) 1) :=
    ⟨0, 1, fun h ↦ by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0; norm_num at h0⟩
  exact ⟨⟨hconn2, one_pos, hhet2, fun k ↦ by dsimp only; split_ifs <;> simp,
      literalBregmanAdmm_no_fixedPoint _ hconn2 one_pos hhet2⟩,
    ⟨cooperativeSixUserGraph_connected, one_pos, hhet6, fun k ↦ by dsimp only; split_ifs <;> simp,
      literalBregmanAdmm_no_fixedPoint _ cooperativeSixUserGraph_connected one_pos hhet6⟩⟩

end Papers.arxiv_1710_08590
