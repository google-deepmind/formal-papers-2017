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

public import Papers.arxiv_1710_08590.ConvexBetheProp1
public import Papers.arxiv_1710_08590.GaussianBeliefPropagation

/-!
# Convergence-Guaranteed `Conv-BP-EP` Algorithm (`arXiv:1710.08590v1`)

This module formalizes Section IV.B Algorithm 2 (`\label{converBP}`,
`MIMO-SCMA_wu.tex:463–481`) of `arXiv:1710.08590v1` over `ProbabilityTheory.FactorGraph`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `RealGaussianMsg`, `convGaussianVar`, `convGaussianMean`, `convMsgFactorToVar_gaussianKernel`,
  `convMsgVarToFactor_gaussianKernel`, `convGaussian_reduces_to_standardBP`: real Gaussian
  power-scaling rules (`MIMO-SCMA_wu.tex:463`), exact kernel closure, and reduction to standard
  Gaussian BP at $c_a = 1$, $c_i = 1 - |\mathcal{N}(i)|$.
* `ConvBpEpMessages`, `initConvBpEpMessages`, `convBpEpStep`, `convBpEpRun`,
  `convBpEpStep_var_pos`, `convBpEpStep_reduces_to_standardBP`: iterative real Gaussian
  `Conv-BP-EP` step and $N_{\mathrm{iter}}$-step iterate on `ProbabilityTheory.FactorGraph`.
* `convComplexGaussianMean`, `convComplexGaussianFactorToVarMsg`,
  `convComplexGaussianVarToFactorMsg`, `convMsgFactorToVar_complexGaussianKernel`,
  `convMsgVarToFactor_complexGaussianKernel`, `convComplexGaussian_reduces_to_standardBP`:
  circular complex Gaussian `Conv-BP-EP` updates (`GaussianMsg`) and exact kernel closure via
  `complexGaussianKernel_rpow_mul`.
* `ConvComplexBpEpMessages`, `initConvComplexBpEpMessages`, `convComplexBpEpStep`,
  `convComplexBpEpRun`, `convComplexBpEpStep_reduces_to_standardBP`, `epBeliefVar_pos_of_ne`,
  `epBeliefVar_le_of_norm_sq_le`: full Algorithm 2 (`Conv-BP-EP`) combining counting
  numbers (`gammaAI`, `gammaIA`), modified factor/variable rules (Eqs. (45)–(48)), and complex
  constellation EP moment matching (`epBeliefMean`, `epBeliefVar`, `epExtrinsicMean`,
  `epExtrinsicVar`, Eqs. (15)–(16)).
* `fourCycle_convBpEp_witness`, `fourCycle_convBpEp_stdBP_witness`,
  `fourCycle_complexConvBpEp_qpsk_witness`: non-degenerate real and complex QPSK 4-cycle
  witnesses on `ProbabilityTheory.fourCycleFactorGraph`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1710_08590

open ProbabilityTheory (FactorGraph)

/-! ### Real Gaussian `Conv-BP-EP` Power-Scaling Rules and Kernel Closure -/

/-- Parameterized scalar real Gaussian message with real mean and real variance. -/
@[ext] structure RealGaussianMsg where
  /-- Mean of the real Gaussian message. -/ mean : ℝ
  /-- Variance of the real Gaussian message. -/ var : ℝ

/-- Embed a `RealGaussianMsg` into a complex `GaussianMsg`. -/
def RealGaussianMsg.toGaussianMsg (m : RealGaussianMsg) : GaussianMsg :=
  GaussianMsg.ofReal m.mean m.var

@[simp, grind =] theorem RealGaussianMsg.toGaussianMsg_mean (m : RealGaussianMsg) :
    m.toGaussianMsg.mean = (m.mean : ℂ) :=
  GaussianMsg.ofReal_mean m.mean m.var

@[simp, grind =] theorem RealGaussianMsg.toGaussianMsg_var (m : RealGaussianMsg) :
    m.toGaussianMsg.var = m.var :=
  GaussianMsg.ofReal_var m.mean m.var

/-- Updated Gaussian variance for a weighted power product of two Gaussian kernels with
exponent pair `(γ₁, γ₂)`: $(\gamma_1 / v_1 + \gamma_2 / v_2)^{-1}$.
Used with `(γ_ai, γ_ia - 1)` for factor-to-variable updates (Eq. (45)) and `(γ_ai - 1, γ_ia)`
for variable-to-factor updates (Eq. (46)). -/
noncomputable def convGaussianVar (v₁ v₂ γ₁ γ₂ : ℝ) : ℝ :=
  (γ₁ / v₁ + γ₂ / v₂)⁻¹

theorem convGaussianVar_def (v₁ v₂ : ℝ) :
    convGaussianVar v₁ v₂ = fun γ₁ γ₂ ↦ (γ₁ / v₁ + γ₂ / v₂)⁻¹ := by rfl

@[simp, grind =] theorem convGaussianVar_apply (v₁ v₂ γ₁ γ₂ : ℝ) :
    convGaussianVar v₁ v₂ γ₁ γ₂ = (γ₁ / v₁ + γ₂ / v₂)⁻¹ := by rfl

/-- Updated real Gaussian mean for a weighted power product of two Gaussian kernels with
exponent pair `(γ₁, γ₂)`: $v' (\gamma_1 m_1 / v_1 + \gamma_2 m_2 / v_2)$. -/
noncomputable def convGaussianMean (m₁ v₁ m₂ v₂ γ₁ γ₂ : ℝ) : ℝ :=
  convGaussianVar v₁ v₂ γ₁ γ₂ * (γ₁ * m₁ / v₁ + γ₂ * m₂ / v₂)

theorem convGaussianMean_def (m₁ v₁ m₂ v₂ : ℝ) :
    convGaussianMean m₁ v₁ m₂ v₂ =
      fun γ₁ γ₂ ↦ convGaussianVar v₁ v₂ γ₁ γ₂ * (γ₁ * m₁ / v₁ + γ₂ * m₂ / v₂) := by rfl

@[simp, grind =] theorem convGaussianMean_apply (m₁ v₁ m₂ v₂ γ₁ γ₂ : ℝ) :
    convGaussianMean m₁ v₁ m₂ v₂ γ₁ γ₂ =
      convGaussianVar v₁ v₂ γ₁ γ₂ * (γ₁ * m₁ / v₁ + γ₂ * m₂ / v₂) := by rfl

theorem convGaussianVar_pos {v₁ v₂ γ₁ γ₂ : ℝ} (hp : 0 < γ₁ / v₁ + γ₂ / v₂) :
    0 < convGaussianVar v₁ v₂ γ₁ γ₂ := by
  rw [convGaussianVar_apply]; exact inv_pos.mpr hp

theorem convGaussianVar_factorToVar_pos {v_f v_x γ_ai γ_ia : ℝ}
    (hv_f : 0 < v_f) (hv_x : 0 < v_x) (hγ_ai : 0 < γ_ai) (hγ_ia : 1 ≤ γ_ia) :
    0 < convGaussianVar v_f v_x γ_ai (γ_ia - 1) :=
  convGaussianVar_pos (add_pos_of_pos_of_nonneg (div_pos hγ_ai hv_f)
    (div_nonneg (sub_nonneg.mpr hγ_ia) hv_x.le))

theorem convGaussianVar_varToFactor_pos {v_f v_x γ_ai γ_ia : ℝ}
    (hv_f : 0 < v_f) (hv_x : 0 < v_x) (hγ_ai : 1 ≤ γ_ai) (hγ_ia : 0 < γ_ia) :
    0 < convGaussianVar v_f v_x (γ_ai - 1) γ_ia :=
  convGaussianVar_pos (add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr hγ_ai) hv_f.le)
    (div_pos hγ_ia hv_x))

theorem convGaussianVar_zero_right (v₁ v₂ γ₁ : ℝ) :
    convGaussianVar v₁ v₂ γ₁ 0 = v₁ / γ₁ := by
  rw [convGaussianVar_apply, zero_div, add_zero, inv_div]

theorem convGaussianVar_zero_left (v₁ v₂ γ₂ : ℝ) :
    convGaussianVar v₁ v₂ 0 γ₂ = v₂ / γ₂ := by
  rw [convGaussianVar_apply, zero_div, zero_add, inv_div]

theorem convGaussianMean_zero_right (m₁ : ℝ) {v₁ : ℝ} (m₂ v₂ : ℝ) {γ₁ : ℝ}
    (hv₁ : v₁ ≠ 0) (hγ₁ : γ₁ ≠ 0) :
    convGaussianMean m₁ v₁ m₂ v₂ γ₁ 0 = m₁ := by
  rw [convGaussianMean_apply, convGaussianVar_zero_right]
  simp only [zero_mul, zero_div, add_zero]
  field_simp [hv₁, hγ₁]

theorem convGaussianMean_zero_left (m₁ v₁ m₂ : ℝ) {v₂ γ₂ : ℝ}
    (hv₂ : v₂ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    convGaussianMean m₁ v₁ m₂ v₂ 0 γ₂ = m₂ := by
  rw [convGaussianMean_apply, convGaussianVar_zero_left]
  simp only [zero_mul, zero_div, zero_add]
  field_simp [hv₂, hγ₂]

private lemma gaussianKernel_rpow_mul_general (m₁ : ℝ) {v₁ γ₁ : ℝ} (m₂ : ℝ) {v₂ γ₂ : ℝ}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hp : γ₁ / v₁ + γ₂ / v₂ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      (gaussianKernel m₁ v₁ x) ^ γ₁ * (gaussianKernel m₂ v₂ x) ^ γ₂ =
        C * gaussianKernel (convGaussianMean m₁ v₁ m₂ v₂ γ₁ γ₂)
          (convGaussianVar v₁ v₂ γ₁ γ₂) x := by
  by_cases hγ₁ : γ₁ = 0
  · have hγ₂ : γ₂ ≠ 0 := fun h0 ↦ hp (by simp [hγ₁, h0])
    refine ⟨1, one_pos, fun x ↦ ?_⟩
    rw [hγ₁, Real.rpow_zero, one_mul, one_mul, gaussianKernel_rpow m₂ v₂ hγ₂ x,
      convGaussianMean_zero_left m₁ v₁ m₂ hv₂ hγ₂, convGaussianVar_zero_left v₁ v₂ γ₂]
  · by_cases hγ₂ : γ₂ = 0
    · refine ⟨1, one_pos, fun x ↦ ?_⟩
      rw [hγ₂, Real.rpow_zero, mul_one, one_mul, gaussianKernel_rpow m₁ v₁ hγ₁ x,
        convGaussianMean_zero_right m₁ m₂ v₂ hv₁ hγ₁, convGaussianVar_zero_right v₁ v₂ γ₁]
    · refine ⟨gaussianKernel m₁ (v₁ / γ₁ + v₂ / γ₂) m₂, gaussianKernel_pos _ _ _, fun x ↦ ?_⟩
      rw [convGaussianMean_apply, convGaussianVar_apply]
      exact gaussianKernel_rpow_mul m₁ m₂ x hv₁ hv₂ hγ₁ hγ₂ hp

/-- Exact real Gaussian kernel closure for `convMsgFactorToVar` (Eq. (45)). -/
theorem convMsgFactorToVar_gaussianKernel (m_f : ℝ) {v_f : ℝ} (m_x : ℝ) {v_x γ_ai γ_ia : ℝ}
    (hv_f : v_f ≠ 0) (hv_x : v_x ≠ 0) (hp : γ_ai / v_f + (γ_ia - 1) / v_x ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      convMsgFactorToVar (gaussianKernel m_f v_f x) (gaussianKernel m_x v_x x) γ_ai γ_ia =
        C * gaussianKernel (convGaussianMean m_f v_f m_x v_x γ_ai (γ_ia - 1))
          (convGaussianVar v_f v_x γ_ai (γ_ia - 1)) x := by
  simpa only [convMsgFactorToVar_apply] using
    gaussianKernel_rpow_mul_general m_f m_x hv_f hv_x hp

/-- Explicit constant form of `convMsgFactorToVar_gaussianKernel` when both exponents are
nonzero. -/
theorem convMsgFactorToVar_gaussianKernel_eq (m_f : ℝ) {v_f : ℝ} (m_x : ℝ) {v_x γ_ai γ_ia : ℝ}
    (x : ℝ) (hv_f : v_f ≠ 0) (hv_x : v_x ≠ 0) (hγ_ai : γ_ai ≠ 0) (hγ_ia : γ_ia - 1 ≠ 0)
    (hp : γ_ai / v_f + (γ_ia - 1) / v_x ≠ 0) :
    convMsgFactorToVar (gaussianKernel m_f v_f x) (gaussianKernel m_x v_x x) γ_ai γ_ia =
      gaussianKernel m_f (v_f / γ_ai + v_x / (γ_ia - 1)) m_x *
        gaussianKernel (convGaussianMean m_f v_f m_x v_x γ_ai (γ_ia - 1))
          (convGaussianVar v_f v_x γ_ai (γ_ia - 1)) x := by
  rw [convMsgFactorToVar_apply, convGaussianMean_apply, convGaussianVar_apply]
  exact gaussianKernel_rpow_mul m_f m_x x hv_f hv_x hγ_ai hγ_ia hp

/-- Exact real Gaussian kernel closure for `convMsgVarToFactor` (Eq. (46)). -/
theorem convMsgVarToFactor_gaussianKernel (m_f : ℝ) {v_f : ℝ} (m_x : ℝ) {v_x γ_ai γ_ia : ℝ}
    (hv_f : v_f ≠ 0) (hv_x : v_x ≠ 0) (hp : (γ_ai - 1) / v_f + γ_ia / v_x ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      convMsgVarToFactor (gaussianKernel m_f v_f x) (gaussianKernel m_x v_x x) γ_ai γ_ia =
        C * gaussianKernel (convGaussianMean m_f v_f m_x v_x (γ_ai - 1) γ_ia)
          (convGaussianVar v_f v_x (γ_ai - 1) γ_ia) x := by
  simpa only [convMsgVarToFactor_apply] using
    gaussianKernel_rpow_mul_general m_f m_x hv_f hv_x hp

/-- Explicit constant form of `convMsgVarToFactor_gaussianKernel` when both exponents are
nonzero. -/
theorem convMsgVarToFactor_gaussianKernel_eq (m_f : ℝ) {v_f : ℝ} (m_x : ℝ) {v_x γ_ai γ_ia : ℝ}
    (x : ℝ) (hv_f : v_f ≠ 0) (hv_x : v_x ≠ 0) (hγ_ai : γ_ai - 1 ≠ 0) (hγ_ia : γ_ia ≠ 0)
    (hp : (γ_ai - 1) / v_f + γ_ia / v_x ≠ 0) :
    convMsgVarToFactor (gaussianKernel m_f v_f x) (gaussianKernel m_x v_x x) γ_ai γ_ia =
      gaussianKernel m_f (v_f / (γ_ai - 1) + v_x / γ_ia) m_x *
        gaussianKernel (convGaussianMean m_f v_f m_x v_x (γ_ai - 1) γ_ia)
          (convGaussianVar v_f v_x (γ_ai - 1) γ_ia) x := by
  rw [convMsgVarToFactor_apply, convGaussianMean_apply, convGaussianVar_apply]
  exact gaussianKernel_rpow_mul m_f m_x x hv_f hv_x hγ_ai hγ_ia hp

/-- Reduction of real Gaussian `Conv-BP-EP` mean and variance updates to standard Gaussian BP
when $c_a = 1$ and $c_i = 1 - |\mathcal{N}(i)|$ (so $\gamma_{ai} = 1$ and $\gamma_{ia} = 1$). -/
theorem convGaussian_reduces_to_standardBP {deg_i m_f v_f m_x v_x : ℝ}
    (hdeg : deg_i ≠ 0) (hv_f : v_f ≠ 0) (hv_x : v_x ≠ 0) :
    let γ_ai := gammaAI deg_i 1 (1 - deg_i)
    let γ_ia := gammaIA deg_i 1 (1 - deg_i)
    γ_ai = 1 ∧ γ_ia = 1 ∧
      convGaussianVar v_f v_x γ_ai (γ_ia - 1) = v_f ∧
      convGaussianMean m_f v_f m_x v_x γ_ai (γ_ia - 1) = m_f ∧
      convGaussianVar v_f v_x (γ_ai - 1) γ_ia = v_x ∧
      convGaussianMean m_f v_f m_x v_x (γ_ai - 1) γ_ia = m_x := by
  have hstd := convMsg_reduces_to_standardBP (tilde_f := 1) (tilde_x := 1) hdeg
  refine ⟨hstd.1, hstd.2.1, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hstd.1, hstd.2.1, sub_self]
  · rw [convGaussianVar_zero_right, div_one]
  · exact convGaussianMean_zero_right m_f m_x v_x hv_f one_ne_zero
  · rw [convGaussianVar_zero_left, div_one]
  · exact convGaussianMean_zero_left m_f v_f m_x hv_x one_ne_zero

/-! ### Iterative Real Gaussian `Conv-BP-EP` on `FactorGraph` -/

/-- Message state of real Gaussian `Conv-BP-EP` on a `FactorGraph V F`. -/
structure ConvBpEpMessages (V F : Type*) where
  /-- Auxiliary factor-to-variable messages $\tilde{\mu}_{f_a \to x_i}$. -/
  auxFToV : F → V → RealGaussianMsg
  /-- Auxiliary variable-to-factor messages $\tilde{\mu}_{x_i \to f_a}$. -/
  auxVToF : V → F → RealGaussianMsg
  /-- Modified factor-to-variable messages $\mu_{f_a \to x_i}$. -/
  fToV : F → V → RealGaussianMsg
  /-- Modified variable-to-factor messages $\mu_{x_i \to f_a}$. -/
  vToF : V → F → RealGaussianMsg

/-- Zero-mean initialization with initial variance `v_init`. -/
def initConvBpEpMessages (V F : Type*) (v_init : ℝ) : ConvBpEpMessages V F :=
  { auxFToV := fun _ _ ↦ ⟨0, v_init⟩, auxVToF := fun _ _ ↦ ⟨0, v_init⟩
    fToV := fun _ _ ↦ ⟨0, v_init⟩, vToF := fun _ _ ↦ ⟨0, v_init⟩ }

@[simp, grind =] theorem initConvBpEpMessages_auxFToV (V F : Type*) (v_init : ℝ) (a : F) (i : V) :
    (initConvBpEpMessages V F v_init).auxFToV a i = ⟨0, v_init⟩ := by rfl
@[simp, grind =] theorem initConvBpEpMessages_auxVToF (V F : Type*) (v_init : ℝ) (i : V) (a : F) :
    (initConvBpEpMessages V F v_init).auxVToF i a = ⟨0, v_init⟩ := by rfl
@[simp, grind =] theorem initConvBpEpMessages_fToV (V F : Type*) (v_init : ℝ) (a : F) (i : V) :
    (initConvBpEpMessages V F v_init).fToV a i = ⟨0, v_init⟩ := by rfl
@[simp, grind =] theorem initConvBpEpMessages_vToF (V F : Type*) (v_init : ℝ) (i : V) (a : F) :
    (initConvBpEpMessages V F v_init).vToF i a = ⟨0, v_init⟩ := by rfl

/-- One iteration of real Gaussian `Conv-BP-EP` on `G : FactorGraph V F` with counting numbers
`cF`, `cV`, linear factor weights `h`, observations `y`, and factor noise variances `σSq`. -/
noncomputable def convBpEpStep {V F : Type*} [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (cF : F → ℝ) (cV : V → ℝ) (h : F → V → ℝ) (y : F → ℝ) (σSq : F → ℝ)
    (msg : ConvBpEpMessages V F) : ConvBpEpMessages V F :=
  let auxFToV' a i : RealGaussianMsg :=
    ⟨(h a i)⁻¹ * (y a - ∑ i' ∈ (G.factorNbrs a).erase i, h a i' * (msg.vToF i' a).mean),
      (cF a * σSq a + ∑ i' ∈ (G.factorNbrs a).erase i, h a i' ^ 2 * (msg.vToF i' a).var) /
        h a i ^ 2⟩
  let auxVToF' i a : RealGaussianMsg :=
    let prec := ∑ a' ∈ (G.varNbrs i).erase a, (msg.fToV a' i).var⁻¹
    ⟨prec⁻¹ * ∑ a' ∈ (G.varNbrs i).erase a, (msg.fToV a' i).mean / (msg.fToV a' i).var, prec⁻¹⟩
  let fToV' a i : RealGaussianMsg :=
    let γ_ai := gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i)
    let γ_ia := gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i)
    ⟨convGaussianMean (auxFToV' a i).mean (auxFToV' a i).var
        (auxVToF' i a).mean (auxVToF' i a).var γ_ai (γ_ia - 1),
      convGaussianVar (auxFToV' a i).var (auxVToF' i a).var γ_ai (γ_ia - 1)⟩
  let vToF' i a : RealGaussianMsg :=
    let γ_ai := gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i)
    let γ_ia := gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i)
    ⟨convGaussianMean (auxFToV' a i).mean (auxFToV' a i).var
        (auxVToF' i a).mean (auxVToF' i a).var (γ_ai - 1) γ_ia,
      convGaussianVar (auxFToV' a i).var (auxVToF' i a).var (γ_ai - 1) γ_ia⟩
  { auxFToV := auxFToV', auxVToF := auxVToF', fToV := fToV', vToF := vToF' }

theorem convBpEpStep_def {V F : Type*} [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (cF : F → ℝ) (cV : V → ℝ) (h : F → V → ℝ) (y : F → ℝ) (σSq : F → ℝ)
    (msg : ConvBpEpMessages V F) :
    convBpEpStep G cF cV h y σSq msg =
      let auxFToV' a i : RealGaussianMsg :=
        ⟨(h a i)⁻¹ * (y a - ∑ i' ∈ (G.factorNbrs a).erase i, h a i' * (msg.vToF i' a).mean),
          (cF a * σSq a + ∑ i' ∈ (G.factorNbrs a).erase i, h a i' ^ 2 * (msg.vToF i' a).var) /
            h a i ^ 2⟩
      let auxVToF' i a : RealGaussianMsg :=
        let prec := ∑ a' ∈ (G.varNbrs i).erase a, (msg.fToV a' i).var⁻¹
        ⟨prec⁻¹ * ∑ a' ∈ (G.varNbrs i).erase a, (msg.fToV a' i).mean / (msg.fToV a' i).var,
          prec⁻¹⟩
      { auxFToV := auxFToV'
        auxVToF := auxVToF'
        fToV := fun a i ↦
          let γ_ai := gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i)
          let γ_ia := gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i)
          ⟨convGaussianMean (auxFToV' a i).mean (auxFToV' a i).var
              (auxVToF' i a).mean (auxVToF' i a).var γ_ai (γ_ia - 1),
            convGaussianVar (auxFToV' a i).var (auxVToF' i a).var γ_ai (γ_ia - 1)⟩
        vToF := fun i a ↦
          let γ_ai := gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i)
          let γ_ia := gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i)
          ⟨convGaussianMean (auxFToV' a i).mean (auxFToV' a i).var
              (auxVToF' i a).mean (auxVToF' i a).var (γ_ai - 1) γ_ia,
            convGaussianVar (auxFToV' a i).var (auxVToF' i a).var (γ_ai - 1) γ_ia⟩ } := by rfl

/-- Multi-step execution of real Gaussian `Conv-BP-EP` for `N_iter` iterations. -/
noncomputable def convBpEpRun {V F : Type*} [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (cF : F → ℝ) (cV : V → ℝ) (h : F → V → ℝ) (y : F → ℝ) (σSq : F → ℝ)
    (v_init : ℝ) (N_iter : ℕ) : ConvBpEpMessages V F :=
  (convBpEpStep G cF cV h y σSq)^[N_iter] (initConvBpEpMessages V F v_init)

theorem convBpEpRun_def {V F : Type*} [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (cF : F → ℝ) (cV : V → ℝ) (h : F → V → ℝ) (y : F → ℝ) (σSq : F → ℝ)
    (v_init : ℝ) (N_iter : ℕ) :
    convBpEpRun G cF cV h y σSq v_init N_iter =
      (convBpEpStep G cF cV h y σSq)^[N_iter] (initConvBpEpMessages V F v_init) := by rfl

@[simp, grind =] theorem convBpEpRun_zero {V F : Type*} [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (cF : F → ℝ) (cV : V → ℝ) (h : F → V → ℝ) (y : F → ℝ) (σSq : F → ℝ)
    (v_init : ℝ) :
    convBpEpRun G cF cV h y σSq v_init 0 = initConvBpEpMessages V F v_init := by rfl

@[simp, grind =] theorem convBpEpRun_succ {V F : Type*} [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (cF : F → ℝ) (cV : V → ℝ) (h : F → V → ℝ) (y : F → ℝ) (σSq : F → ℝ)
    (v_init : ℝ) (n : ℕ) :
    convBpEpRun G cF cV h y σSq v_init (n + 1) =
      convBpEpStep G cF cV h y σSq (convBpEpRun G cF cV h y σSq v_init n) :=
  Function.iterate_succ_apply' _ n _

@[grind =] theorem convBpEpRun_one {V F : Type*} [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (cF : F → ℝ) (cV : V → ℝ) (h : F → V → ℝ) (y : F → ℝ) (σSq : F → ℝ)
    (v_init : ℝ) :
    convBpEpRun G cF cV h y σSq v_init 1 =
      convBpEpStep G cF cV h y σSq (initConvBpEpMessages V F v_init) := by rfl

/-- Positivity of all auxiliary and modified variances produced by `convBpEpStep` on edges of
`G : FactorGraph V F`. -/
theorem convBpEpStep_var_pos {V F : Type*} [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (cF : F → ℝ) (cV : V → ℝ) (h : F → V → ℝ) (y : F → ℝ) (σSq : F → ℝ)
    (msg : ConvBpEpMessages V F) {a : F} {i : V}
    (hcF : 0 < cF a) (hσ : 0 < σSq a) (hh : h a i ≠ 0)
    (hvToF : ∀ i' ∈ (G.factorNbrs a).erase i, 0 ≤ (msg.vToF i' a).var)
    (hneV : ((G.varNbrs i).erase a).Nonempty)
    (hfToV : ∀ a' ∈ (G.varNbrs i).erase a, 0 < (msg.fToV a' i).var)
    (hpf : let next := convBpEpStep G cF cV h y σSq msg
      0 < gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i) / (next.auxFToV a i).var +
        (gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i) - 1) / (next.auxVToF i a).var)
    (hpv : let next := convBpEpStep G cF cV h y σSq msg
      0 < (gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i) - 1) / (next.auxFToV a i).var +
        gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i) / (next.auxVToF i a).var) :
    let next := convBpEpStep G cF cV h y σSq msg
    0 < (next.auxFToV a i).var ∧ 0 < (next.auxVToF i a).var ∧
      0 < (next.fToV a i).var ∧ 0 < (next.vToF i a).var := by
  dsimp only
  have hauxF : 0 < ((convBpEpStep G cF cV h y σSq msg).auxFToV a i).var := by
    rw [convBpEpStep_def]; dsimp only
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos hcF hσ)
      (Finset.sum_nonneg fun i' hi' ↦ mul_nonneg (sq_nonneg _) (hvToF i' hi')))
      (sq_pos_of_ne_zero hh)
  have hauxV : 0 < ((convBpEpStep G cF cV h y σSq msg).auxVToF i a).var := by
    rw [convBpEpStep_def]; dsimp only
    exact inv_pos.mpr (Finset.sum_pos (fun a' ha' ↦ inv_pos.mpr (hfToV a' ha')) hneV)
  exact ⟨hauxF, hauxV, convGaussianVar_pos hpf, convGaussianVar_pos hpv⟩

/-- At standard Bethe counting numbers $c_a = 1$, $c_i = 1 - |\mathcal{N}(i)|$, `convBpEpStep`
reduces identically to the auxiliary standard Gaussian BP messages. -/
theorem convBpEpStep_reduces_to_standardBP {V F : Type*} [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (h : F → V → ℝ) (y : F → ℝ) (σSq : F → ℝ)
    (msg : ConvBpEpMessages V F) {a : F} {i : V} (ha : a ∈ G.varNbrs i)
    (hσ : 0 < σSq a) (hh : h a i ≠ 0)
    (hvToF : ∀ i' ∈ (G.factorNbrs a).erase i, 0 ≤ (msg.vToF i' a).var)
    (hneV : ((G.varNbrs i).erase a).Nonempty)
    (hfToV : ∀ a' ∈ (G.varNbrs i).erase a, 0 < (msg.fToV a' i).var) :
    let next := convBpEpStep G (fun _ ↦ 1) (fun j ↦ 1 - ((G.varNbrs j).card : ℝ)) h y σSq msg
    next.fToV a i = next.auxFToV a i ∧ next.vToF i a = next.auxVToF i a := by
  dsimp only
  have hdeg : ((G.varNbrs i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a, ha⟩).ne'
  have hposF : 0 < ((convBpEpStep G (fun _ ↦ 1) (fun j ↦ 1 - ((G.varNbrs j).card : ℝ))
      h y σSq msg).auxFToV a i).var := by
    rw [convBpEpStep_def]; dsimp only
    exact div_pos (add_pos_of_pos_of_nonneg (by linarith)
      (Finset.sum_nonneg fun i' hi' ↦ mul_nonneg (sq_nonneg _) (hvToF i' hi')))
      (sq_pos_of_ne_zero hh)
  have hposV : 0 < ((convBpEpStep G (fun _ ↦ 1) (fun j ↦ 1 - ((G.varNbrs j).card : ℝ))
      h y σSq msg).auxVToF i a).var := by
    rw [convBpEpStep_def]; dsimp only
    exact inv_pos.mpr (Finset.sum_pos (fun a' ha' ↦ inv_pos.mpr (hfToV a' ha')) hneV)
  have hred := convGaussian_reduces_to_standardBP (m_f := ((convBpEpStep G (fun _ ↦ 1)
    (fun j ↦ 1 - ((G.varNbrs j).card : ℝ)) h y σSq msg).auxFToV a i).mean)
    (m_x := ((convBpEpStep G (fun _ ↦ 1)
      (fun j ↦ 1 - ((G.varNbrs j).card : ℝ)) h y σSq msg).auxVToF i a).mean)
    hdeg hposF.ne' hposV.ne'
  dsimp only at hred
  constructor <;> ext <;> [exact hred.2.2.2.1; exact hred.2.2.1;
    exact hred.2.2.2.2.2; exact hred.2.2.2.2.1]

/-! ### Circular Complex Gaussian `Conv-BP-EP` and Algorithm 2 -/

/-- Updated circular complex Gaussian mean for a weighted power product of two circular complex
Gaussian kernels with exponent pair `(γ₁, γ₂)`:
$v' (\frac{\gamma_1}{v_1} m_1 + \frac{\gamma_2}{v_2} m_2)$. -/
noncomputable def convComplexGaussianMean (m₁ : ℂ) (v₁ : ℝ) (m₂ : ℂ) (v₂ : ℝ)
    (γ₁ γ₂ : ℝ) : ℂ :=
  ((convGaussianVar v₁ v₂ γ₁ γ₂ : ℝ) : ℂ) *
    (((γ₁ / v₁ : ℝ) : ℂ) * m₁ + ((γ₂ / v₂ : ℝ) : ℂ) * m₂)

theorem convComplexGaussianMean_def (m₁ : ℂ) (v₁ : ℝ) (m₂ : ℂ) (v₂ : ℝ) :
    convComplexGaussianMean m₁ v₁ m₂ v₂ =
      fun γ₁ γ₂ ↦ ((convGaussianVar v₁ v₂ γ₁ γ₂ : ℝ) : ℂ) *
        (((γ₁ / v₁ : ℝ) : ℂ) * m₁ + ((γ₂ / v₂ : ℝ) : ℂ) * m₂) := by rfl

@[simp, grind =] theorem convComplexGaussianMean_apply (m₁ : ℂ) (v₁ : ℝ) (m₂ : ℂ) (v₂ : ℝ)
    (γ₁ γ₂ : ℝ) :
    convComplexGaussianMean m₁ v₁ m₂ v₂ γ₁ γ₂ =
      ((convGaussianVar v₁ v₂ γ₁ γ₂ : ℝ) : ℂ) *
        (((γ₁ / v₁ : ℝ) : ℂ) * m₁ + ((γ₂ / v₂ : ℝ) : ℂ) * m₂) := by rfl

theorem convComplexGaussianMean_ofReal (m₁ v₁ m₂ v₂ γ₁ γ₂ : ℝ) :
    convComplexGaussianMean (m₁ : ℂ) v₁ (m₂ : ℂ) v₂ γ₁ γ₂ =
      (convGaussianMean m₁ v₁ m₂ v₂ γ₁ γ₂ : ℂ) := by
  rw [convComplexGaussianMean_apply, convGaussianMean_apply]
  push_cast
  ring

theorem convComplexGaussianMean_zero_right (m₁ : ℂ) {v₁ : ℝ} (m₂ : ℂ) (v₂ : ℝ) {γ₁ : ℝ}
    (hv₁ : v₁ ≠ 0) (hγ₁ : γ₁ ≠ 0) :
    convComplexGaussianMean m₁ v₁ m₂ v₂ γ₁ 0 = m₁ := by
  rw [convComplexGaussianMean_apply, convGaussianVar_zero_right, zero_div, Complex.ofReal_zero,
    zero_mul, add_zero, ← mul_assoc, ← Complex.ofReal_mul,
    show (v₁ / γ₁) * (γ₁ / v₁) = 1 by field_simp [hv₁, hγ₁], Complex.ofReal_one, one_mul]

theorem convComplexGaussianMean_zero_left (m₁ : ℂ) (v₁ : ℝ) (m₂ : ℂ) {v₂ γ₂ : ℝ}
    (hv₂ : v₂ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    convComplexGaussianMean m₁ v₁ m₂ v₂ 0 γ₂ = m₂ := by
  rw [convComplexGaussianMean_apply, convGaussianVar_zero_left, zero_div, Complex.ofReal_zero,
    zero_mul, zero_add, ← mul_assoc, ← Complex.ofReal_mul,
    show (v₂ / γ₂) * (γ₂ / v₂) = 1 by field_simp [hv₂, hγ₂], Complex.ofReal_one, one_mul]

/-- Circular complex Gaussian factor-to-variable message update (Eq. (45)) returning a
`GaussianMsg` with complex mean and real variance. -/
noncomputable def convComplexGaussianFactorToVarMsg
    (tilde_f_to_x tilde_x_to_f : GaussianMsg) (γ_ai γ_ia : ℝ) : GaussianMsg :=
  ⟨convComplexGaussianMean tilde_f_to_x.mean tilde_f_to_x.var
      tilde_x_to_f.mean tilde_x_to_f.var γ_ai (γ_ia - 1),
    convGaussianVar tilde_f_to_x.var tilde_x_to_f.var γ_ai (γ_ia - 1)⟩

theorem convComplexGaussianFactorToVarMsg_def
    (tilde_f_to_x tilde_x_to_f : GaussianMsg) (γ_ai γ_ia : ℝ) :
    convComplexGaussianFactorToVarMsg tilde_f_to_x tilde_x_to_f γ_ai γ_ia =
      ⟨convComplexGaussianMean tilde_f_to_x.mean tilde_f_to_x.var
          tilde_x_to_f.mean tilde_x_to_f.var γ_ai (γ_ia - 1),
        convGaussianVar tilde_f_to_x.var tilde_x_to_f.var γ_ai (γ_ia - 1)⟩ := by rfl

@[simp, grind =] theorem convComplexGaussianFactorToVarMsg_mean
    (tilde_f_to_x tilde_x_to_f : GaussianMsg) (γ_ai γ_ia : ℝ) :
    (convComplexGaussianFactorToVarMsg tilde_f_to_x tilde_x_to_f γ_ai γ_ia).mean =
      convComplexGaussianMean tilde_f_to_x.mean tilde_f_to_x.var
        tilde_x_to_f.mean tilde_x_to_f.var γ_ai (γ_ia - 1) := by rfl

@[simp, grind =] theorem convComplexGaussianFactorToVarMsg_var
    (tilde_f_to_x tilde_x_to_f : GaussianMsg) (γ_ai γ_ia : ℝ) :
    (convComplexGaussianFactorToVarMsg tilde_f_to_x tilde_x_to_f γ_ai γ_ia).var =
      convGaussianVar tilde_f_to_x.var tilde_x_to_f.var γ_ai (γ_ia - 1) := by rfl

/-- Circular complex Gaussian variable-to-factor message update (Eq. (46)) returning a
`GaussianMsg` with complex mean and real variance. -/
noncomputable def convComplexGaussianVarToFactorMsg
    (tilde_f_to_x tilde_x_to_f : GaussianMsg) (γ_ai γ_ia : ℝ) : GaussianMsg :=
  ⟨convComplexGaussianMean tilde_f_to_x.mean tilde_f_to_x.var
      tilde_x_to_f.mean tilde_x_to_f.var (γ_ai - 1) γ_ia,
    convGaussianVar tilde_f_to_x.var tilde_x_to_f.var (γ_ai - 1) γ_ia⟩

theorem convComplexGaussianVarToFactorMsg_def
    (tilde_f_to_x tilde_x_to_f : GaussianMsg) (γ_ai γ_ia : ℝ) :
    convComplexGaussianVarToFactorMsg tilde_f_to_x tilde_x_to_f γ_ai γ_ia =
      ⟨convComplexGaussianMean tilde_f_to_x.mean tilde_f_to_x.var
          tilde_x_to_f.mean tilde_x_to_f.var (γ_ai - 1) γ_ia,
        convGaussianVar tilde_f_to_x.var tilde_x_to_f.var (γ_ai - 1) γ_ia⟩ := by rfl

@[simp, grind =] theorem convComplexGaussianVarToFactorMsg_mean
    (tilde_f_to_x tilde_x_to_f : GaussianMsg) (γ_ai γ_ia : ℝ) :
    (convComplexGaussianVarToFactorMsg tilde_f_to_x tilde_x_to_f γ_ai γ_ia).mean =
      convComplexGaussianMean tilde_f_to_x.mean tilde_f_to_x.var
        tilde_x_to_f.mean tilde_x_to_f.var (γ_ai - 1) γ_ia := by rfl

@[simp, grind =] theorem convComplexGaussianVarToFactorMsg_var
    (tilde_f_to_x tilde_x_to_f : GaussianMsg) (γ_ai γ_ia : ℝ) :
    (convComplexGaussianVarToFactorMsg tilde_f_to_x tilde_x_to_f γ_ai γ_ia).var =
      convGaussianVar tilde_f_to_x.var tilde_x_to_f.var (γ_ai - 1) γ_ia := by rfl

private lemma complexGaussianKernel_rpow_mul_general (m₁ : ℂ) {v₁ γ₁ : ℝ} (m₂ : ℂ) {v₂ γ₂ : ℝ}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hp : γ₁ / v₁ + γ₂ / v₂ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ,
      (complexGaussianKernel m₁ v₁ x) ^ γ₁ * (complexGaussianKernel m₂ v₂ x) ^ γ₂ =
        C * complexGaussianKernel (convComplexGaussianMean m₁ v₁ m₂ v₂ γ₁ γ₂)
          (convGaussianVar v₁ v₂ γ₁ γ₂) x := by
  by_cases hγ₁ : γ₁ = 0
  · have hγ₂ : γ₂ ≠ 0 := fun h0 ↦ hp (by simp [hγ₁, h0])
    refine ⟨1, one_pos, fun x ↦ ?_⟩
    rw [hγ₁, Real.rpow_zero, one_mul, one_mul, complexGaussianKernel_rpow m₂ v₂ hγ₂ x,
      convComplexGaussianMean_zero_left m₁ v₁ m₂ hv₂ hγ₂, convGaussianVar_zero_left v₁ v₂ γ₂]
  · by_cases hγ₂ : γ₂ = 0
    · refine ⟨1, one_pos, fun x ↦ ?_⟩
      rw [hγ₂, Real.rpow_zero, mul_one, one_mul, complexGaussianKernel_rpow m₁ v₁ hγ₁ x,
        convComplexGaussianMean_zero_right m₁ m₂ v₂ hv₁ hγ₁, convGaussianVar_zero_right v₁ v₂ γ₁]
    · refine ⟨complexGaussianKernel m₁ (v₁ / γ₁ + v₂ / γ₂) m₂,
        complexGaussianKernel_pos _ _ _, fun x ↦ ?_⟩
      rw [convComplexGaussianMean_apply, convGaussianVar_apply]
      exact complexGaussianKernel_rpow_mul m₁ m₂ x hv₁ hv₂ hγ₁ hγ₂ hp

/-- Exact circular complex Gaussian kernel identity for `convMsgFactorToVar` (Eq. (45)) using
`complexGaussianKernel_rpow_mul`. -/
theorem convMsgFactorToVar_complexGaussianKernel
    (tilde_f_to_x tilde_x_to_f : GaussianMsg) (γ_ai γ_ia : ℝ)
    (hv_f : tilde_f_to_x.var ≠ 0) (hv_x : tilde_x_to_f.var ≠ 0)
    (hp : γ_ai / tilde_f_to_x.var + (γ_ia - 1) / tilde_x_to_f.var ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ,
      convMsgFactorToVar (complexGaussianKernel tilde_f_to_x.mean tilde_f_to_x.var x)
          (complexGaussianKernel tilde_x_to_f.mean tilde_x_to_f.var x) γ_ai γ_ia =
        C * complexGaussianKernel
          (convComplexGaussianFactorToVarMsg tilde_f_to_x tilde_x_to_f γ_ai γ_ia).mean
          (convComplexGaussianFactorToVarMsg tilde_f_to_x tilde_x_to_f γ_ai γ_ia).var x := by
  simpa only [convMsgFactorToVar_apply, convComplexGaussianFactorToVarMsg_mean,
    convComplexGaussianFactorToVarMsg_var] using
    complexGaussianKernel_rpow_mul_general tilde_f_to_x.mean tilde_x_to_f.mean hv_f hv_x hp

/-- Exact circular complex Gaussian kernel identity for `convMsgVarToFactor` (Eq. (46)) using
`complexGaussianKernel_rpow_mul`. -/
theorem convMsgVarToFactor_complexGaussianKernel
    (tilde_f_to_x tilde_x_to_f : GaussianMsg) (γ_ai γ_ia : ℝ)
    (hv_f : tilde_f_to_x.var ≠ 0) (hv_x : tilde_x_to_f.var ≠ 0)
    (hp : (γ_ai - 1) / tilde_f_to_x.var + γ_ia / tilde_x_to_f.var ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ,
      convMsgVarToFactor (complexGaussianKernel tilde_f_to_x.mean tilde_f_to_x.var x)
          (complexGaussianKernel tilde_x_to_f.mean tilde_x_to_f.var x) γ_ai γ_ia =
        C * complexGaussianKernel
          (convComplexGaussianVarToFactorMsg tilde_f_to_x tilde_x_to_f γ_ai γ_ia).mean
          (convComplexGaussianVarToFactorMsg tilde_f_to_x tilde_x_to_f γ_ai γ_ia).var x := by
  simpa only [convMsgVarToFactor_apply, convComplexGaussianVarToFactorMsg_mean,
    convComplexGaussianVarToFactorMsg_var] using
    complexGaussianKernel_rpow_mul_general tilde_f_to_x.mean tilde_x_to_f.mean hv_f hv_x hp

/-- Reduction of circular complex Gaussian `Conv-BP-EP` message updates to standard complex
Gaussian BP when $\gamma_{ai} = 1$ and $\gamma_{ia} = 1$. -/
theorem convComplexGaussian_reduces_to_standardBP
    (tilde_f_to_x tilde_x_to_f : GaussianMsg)
    (hv_f : tilde_f_to_x.var ≠ 0) (hv_x : tilde_x_to_f.var ≠ 0) :
    convComplexGaussianFactorToVarMsg tilde_f_to_x tilde_x_to_f 1 1 = tilde_f_to_x ∧
      convComplexGaussianVarToFactorMsg tilde_f_to_x tilde_x_to_f 1 1 = tilde_x_to_f := by
  constructor <;> ext <;> simp only [convComplexGaussianFactorToVarMsg_mean,
    convComplexGaussianFactorToVarMsg_var, convComplexGaussianVarToFactorMsg_mean,
    convComplexGaussianVarToFactorMsg_var, sub_self]
  · exact convComplexGaussianMean_zero_right _ _ _ hv_f one_ne_zero
  · rw [convGaussianVar_zero_right, div_one]
  · exact convComplexGaussianMean_zero_left _ _ _ hv_x one_ne_zero
  · rw [convGaussianVar_zero_left, div_one]

/-- State of all circular complex Gaussian and EP messages in Algorithm 2 (`Conv-BP-EP`). -/
structure ConvComplexBpEpMessages (V F : Type*) where
  /-- Auxiliary factor-to-variable messages $\tilde{\mu}_{f_a \to x_i}$. -/
  auxFToV : F → V → GaussianMsg
  /-- Auxiliary variable-to-factor messages $\tilde{\mu}_{x_i \to f_a}$. -/
  auxVToF : V → F → GaussianMsg
  /-- Modified factor-to-variable messages $\mu_{f_a \to x_i}$. -/
  fToV : F → V → GaussianMsg
  /-- Modified variable-to-factor messages $\mu_{x_i \to f_a}$. -/
  vToF : V → F → GaussianMsg
  /-- Combined incoming factor-graph Gaussian message entering EP at variable $i$. -/
  varIn : V → GaussianMsg
  /-- EP discrete posterior belief moments $(m_{x_i}, v_{x_i})$. -/
  xBelief : V → GaussianMsg
  /-- Extrinsic EP Gaussian prior message feeding back into variable nodes. -/
  epExt : V → GaussianMsg

/-- Zero-mean initialization with initial variance `v_init` for Algorithm 2. -/
def initConvComplexBpEpMessages (V F : Type*) (v_init : ℝ) : ConvComplexBpEpMessages V F :=
  { auxFToV := fun _ _ ↦ ⟨0, v_init⟩, auxVToF := fun _ _ ↦ ⟨0, v_init⟩
    fToV := fun _ _ ↦ ⟨0, v_init⟩, vToF := fun _ _ ↦ ⟨0, v_init⟩
    varIn := fun _ ↦ ⟨0, v_init⟩, xBelief := fun _ ↦ ⟨0, v_init⟩
    epExt := fun _ ↦ ⟨0, v_init⟩ }

@[simp, grind =] theorem initConvComplexBpEpMessages_auxFToV (V F : Type*) (v_init : ℝ)
    (a : F) (i : V) : (initConvComplexBpEpMessages V F v_init).auxFToV a i = ⟨0, v_init⟩ := by rfl
@[simp, grind =] theorem initConvComplexBpEpMessages_auxVToF (V F : Type*) (v_init : ℝ)
    (i : V) (a : F) : (initConvComplexBpEpMessages V F v_init).auxVToF i a = ⟨0, v_init⟩ := by rfl
@[simp, grind =] theorem initConvComplexBpEpMessages_fToV (V F : Type*) (v_init : ℝ)
    (a : F) (i : V) : (initConvComplexBpEpMessages V F v_init).fToV a i = ⟨0, v_init⟩ := by rfl
@[simp, grind =] theorem initConvComplexBpEpMessages_vToF (V F : Type*) (v_init : ℝ)
    (i : V) (a : F) : (initConvComplexBpEpMessages V F v_init).vToF i a = ⟨0, v_init⟩ := by rfl
@[simp, grind =] theorem initConvComplexBpEpMessages_varIn (V F : Type*) (v_init : ℝ) (i : V) :
    (initConvComplexBpEpMessages V F v_init).varIn i = ⟨0, v_init⟩ := by rfl
@[simp, grind =] theorem initConvComplexBpEpMessages_xBelief (V F : Type*) (v_init : ℝ) (i : V) :
    (initConvComplexBpEpMessages V F v_init).xBelief i = ⟨0, v_init⟩ := by rfl
@[simp, grind =] theorem initConvComplexBpEpMessages_epExt (V F : Type*) (v_init : ℝ) (i : V) :
    (initConvComplexBpEpMessages V F v_init).epExt i = ⟨0, v_init⟩ := by rfl

/-- One iteration of Algorithm 2 (`Conv-BP-EP`, `MIMO-SCMA_wu.tex:463–481`) on
`G : FactorGraph V F`, combining counting-number exponents (`gammaAI`, `gammaIA`), modified
complex Gaussian factor/variable message updates (Eqs. (45)–(48)), and complex constellation EP
moment matching (`epBeliefMean`, `epBeliefVar`, `epExtrinsicMean`, `epExtrinsicVar`,
Eqs. (15)–(16)). -/
noncomputable def convComplexBpEpStep {V F : Type*} [DecidableEq V] [DecidableEq F] {M : ℕ}
    (G : FactorGraph V F) (cF : F → ℝ) (cV : V → ℝ) (h : F → V → ℂ) (y : F → ℂ) (σSq : F → ℝ)
    (χ : Fin M → ℂ) (p : V → Fin M → ℝ) (msg : ConvComplexBpEpMessages V F) :
    ConvComplexBpEpMessages V F :=
  let auxFToV' a i : GaussianMsg :=
    ⟨(h a i)⁻¹ * (y a - ∑ i' ∈ (G.factorNbrs a).erase i, h a i' * (msg.vToF i' a).mean),
      (cF a * σSq a + ∑ i' ∈ (G.factorNbrs a).erase i, ‖h a i'‖ ^ 2 * (msg.vToF i' a).var) /
        ‖h a i‖ ^ 2⟩
  let auxVToF' i a : GaussianMsg :=
    let prec := (msg.epExt i).var⁻¹ + ∑ a' ∈ (G.varNbrs i).erase a, (msg.fToV a' i).var⁻¹
    ⟨((prec⁻¹ : ℝ) : ℂ) * ((msg.epExt i).mean / ((msg.epExt i).var : ℂ) +
        ∑ a' ∈ (G.varNbrs i).erase a, (msg.fToV a' i).mean / ((msg.fToV a' i).var : ℂ)),
      prec⁻¹⟩
  let fToV' a i : GaussianMsg :=
    convComplexGaussianFactorToVarMsg (auxFToV' a i) (auxVToF' i a)
      (gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i))
      (gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i))
  let vToF' i a : GaussianMsg :=
    convComplexGaussianVarToFactorMsg (auxFToV' a i) (auxVToF' i a)
      (gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i))
      (gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i))
  let varIn' i : GaussianMsg :=
    let prec := ∑ a ∈ G.varNbrs i, (fToV' a i).var⁻¹
    ⟨((prec⁻¹ : ℝ) : ℂ) * ∑ a ∈ G.varNbrs i, (fToV' a i).mean / ((fToV' a i).var : ℂ), prec⁻¹⟩
  let xBelief' i : GaussianMsg :=
    ⟨epBeliefMean χ (p i) (varIn' i).mean (varIn' i).var,
      epBeliefVar χ (p i) (varIn' i).mean (varIn' i).var⟩
  let epExt' i : GaussianMsg :=
    ⟨epExtrinsicMean (xBelief' i).mean (xBelief' i).var (varIn' i).mean (varIn' i).var,
      epExtrinsicVar (xBelief' i).var (varIn' i).var⟩
  { auxFToV := auxFToV', auxVToF := auxVToF', fToV := fToV', vToF := vToF',
    varIn := varIn', xBelief := xBelief', epExt := epExt' }

theorem convComplexBpEpStep_def {V F : Type*} [DecidableEq V] [DecidableEq F] {M : ℕ}
    (G : FactorGraph V F) (cF : F → ℝ) (cV : V → ℝ) (h : F → V → ℂ) (y : F → ℂ) (σSq : F → ℝ)
    (χ : Fin M → ℂ) (p : V → Fin M → ℝ) (msg : ConvComplexBpEpMessages V F) :
    convComplexBpEpStep G cF cV h y σSq χ p msg =
      let auxFToV' a i : GaussianMsg :=
        ⟨(h a i)⁻¹ * (y a - ∑ i' ∈ (G.factorNbrs a).erase i, h a i' * (msg.vToF i' a).mean),
          (cF a * σSq a + ∑ i' ∈ (G.factorNbrs a).erase i, ‖h a i'‖ ^ 2 * (msg.vToF i' a).var) /
            ‖h a i‖ ^ 2⟩
      let auxVToF' i a : GaussianMsg :=
        let prec := (msg.epExt i).var⁻¹ + ∑ a' ∈ (G.varNbrs i).erase a, (msg.fToV a' i).var⁻¹
        ⟨((prec⁻¹ : ℝ) : ℂ) * ((msg.epExt i).mean / ((msg.epExt i).var : ℂ) +
            ∑ a' ∈ (G.varNbrs i).erase a, (msg.fToV a' i).mean / ((msg.fToV a' i).var : ℂ)),
          prec⁻¹⟩
      let fToV' a i : GaussianMsg :=
        convComplexGaussianFactorToVarMsg (auxFToV' a i) (auxVToF' i a)
          (gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i))
          (gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i))
      let vToF' i a : GaussianMsg :=
        convComplexGaussianVarToFactorMsg (auxFToV' a i) (auxVToF' i a)
          (gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i))
          (gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i))
      let varIn' i : GaussianMsg :=
        let prec := ∑ a ∈ G.varNbrs i, (fToV' a i).var⁻¹
        ⟨((prec⁻¹ : ℝ) : ℂ) * ∑ a ∈ G.varNbrs i, (fToV' a i).mean / ((fToV' a i).var : ℂ),
          prec⁻¹⟩
      let xBelief' i : GaussianMsg :=
        ⟨epBeliefMean χ (p i) (varIn' i).mean (varIn' i).var,
          epBeliefVar χ (p i) (varIn' i).mean (varIn' i).var⟩
      let epExt' i : GaussianMsg :=
        ⟨epExtrinsicMean (xBelief' i).mean (xBelief' i).var (varIn' i).mean (varIn' i).var,
          epExtrinsicVar (xBelief' i).var (varIn' i).var⟩
      { auxFToV := auxFToV', auxVToF := auxVToF', fToV := fToV', vToF := vToF',
        varIn := varIn', xBelief := xBelief', epExt := epExt' } := by rfl

/-- Multi-step execution of Algorithm 2 (`Conv-BP-EP`) for `N_iter` iterations. -/
noncomputable def convComplexBpEpRun {V F : Type*} [DecidableEq V] [DecidableEq F] {M : ℕ}
    (G : FactorGraph V F) (cF : F → ℝ) (cV : V → ℝ) (h : F → V → ℂ) (y : F → ℂ) (σSq : F → ℝ)
    (χ : Fin M → ℂ) (p : V → Fin M → ℝ) (v_init : ℝ) (N_iter : ℕ) :
    ConvComplexBpEpMessages V F :=
  (convComplexBpEpStep G cF cV h y σSq χ p)^[N_iter] (initConvComplexBpEpMessages V F v_init)

theorem convComplexBpEpRun_def {V F : Type*} [DecidableEq V] [DecidableEq F] {M : ℕ}
    (G : FactorGraph V F) (cF : F → ℝ) (cV : V → ℝ) (h : F → V → ℂ) (y : F → ℂ) (σSq : F → ℝ)
    (χ : Fin M → ℂ) (p : V → Fin M → ℝ) (v_init : ℝ) (N_iter : ℕ) :
    convComplexBpEpRun G cF cV h y σSq χ p v_init N_iter =
      (convComplexBpEpStep G cF cV h y σSq χ p)^[N_iter]
        (initConvComplexBpEpMessages V F v_init) := by rfl

@[simp, grind =] theorem convComplexBpEpRun_zero {V F : Type*} [DecidableEq V] [DecidableEq F]
    {M : ℕ} (G : FactorGraph V F) (cF : F → ℝ) (cV : V → ℝ) (h : F → V → ℂ) (y : F → ℂ)
    (σSq : F → ℝ) (χ : Fin M → ℂ) (p : V → Fin M → ℝ) (v_init : ℝ) :
    convComplexBpEpRun G cF cV h y σSq χ p v_init 0 =
      initConvComplexBpEpMessages V F v_init := by rfl

@[simp, grind =] theorem convComplexBpEpRun_succ {V F : Type*} [DecidableEq V] [DecidableEq F]
    {M : ℕ} (G : FactorGraph V F) (cF : F → ℝ) (cV : V → ℝ) (h : F → V → ℂ) (y : F → ℂ)
    (σSq : F → ℝ) (χ : Fin M → ℂ) (p : V → Fin M → ℝ) (v_init : ℝ) (n : ℕ) :
    convComplexBpEpRun G cF cV h y σSq χ p v_init (n + 1) =
      convComplexBpEpStep G cF cV h y σSq χ p
        (convComplexBpEpRun G cF cV h y σSq χ p v_init n) :=
  Function.iterate_succ_apply' _ n _

@[grind =] theorem convComplexBpEpRun_one {V F : Type*} [DecidableEq V] [DecidableEq F]
    {M : ℕ} (G : FactorGraph V F) (cF : F → ℝ) (cV : V → ℝ) (h : F → V → ℂ) (y : F → ℂ)
    (σSq : F → ℝ) (χ : Fin M → ℂ) (p : V → Fin M → ℝ) (v_init : ℝ) :
    convComplexBpEpRun G cF cV h y σSq χ p v_init 1 =
      convComplexBpEpStep G cF cV h y σSq χ p (initConvComplexBpEpMessages V F v_init) := by rfl

/-- Reduction of `convComplexBpEpStep` to standard complex Gaussian BP messages at $c_a = 1$,
$c_i = 1 - |\mathcal{N}(i)|$. -/
theorem convComplexBpEpStep_reduces_to_standardBP {V F : Type*} [DecidableEq V] [DecidableEq F]
    {M : ℕ} (G : FactorGraph V F) (h : F → V → ℂ) (y : F → ℂ) (σSq : F → ℝ)
    (χ : Fin M → ℂ) (p : V → Fin M → ℝ) (msg : ConvComplexBpEpMessages V F)
    {a : F} {i : V} (ha : a ∈ G.varNbrs i) (hσ : 0 < σSq a) (hh : h a i ≠ 0)
    (hvToF : ∀ i' ∈ (G.factorNbrs a).erase i, 0 ≤ (msg.vToF i' a).var)
    (hep : 0 < (msg.epExt i).var)
    (hfToV : ∀ a' ∈ (G.varNbrs i).erase a, 0 < (msg.fToV a' i).var) :
    let next := convComplexBpEpStep G (fun _ ↦ 1) (fun j ↦ 1 - ((G.varNbrs j).card : ℝ))
      h y σSq χ p msg
    next.fToV a i = next.auxFToV a i ∧ next.vToF i a = next.auxVToF i a := by
  dsimp only
  have hdeg : ((G.varNbrs i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a, ha⟩).ne'
  have hstd := convMsg_reduces_to_standardBP (tilde_f := 1) (tilde_x := 1) hdeg
  have hposF : 0 < ((convComplexBpEpStep G (fun _ ↦ 1)
      (fun j ↦ 1 - ((G.varNbrs j).card : ℝ)) h y σSq χ p msg).auxFToV a i).var := by
    rw [convComplexBpEpStep_def]; dsimp only
    exact div_pos (add_pos_of_pos_of_nonneg (by linarith)
      (Finset.sum_nonneg fun i' hi' ↦ mul_nonneg (sq_nonneg _) (hvToF i' hi')))
      (sq_pos_of_pos (norm_pos_iff.mpr hh))
  have hposV : 0 < ((convComplexBpEpStep G (fun _ ↦ 1)
      (fun j ↦ 1 - ((G.varNbrs j).card : ℝ)) h y σSq χ p msg).auxVToF i a).var := by
    rw [convComplexBpEpStep_def]; dsimp only
    exact inv_pos.mpr (add_pos_of_pos_of_nonneg (inv_pos.mpr hep)
      (Finset.sum_nonneg fun a' ha' ↦ (inv_pos.mpr (hfToV a' ha')).le))
  rw [convComplexBpEpStep_def]
  dsimp only
  rw [hstd.1, hstd.2.1]
  exact convComplexGaussian_reduces_to_standardBP _ _ hposF.ne' hposV.ne'

/-- General strict positivity of `epBeliefVar` whenever two distinct constellation points carry
strictly positive prior weights. -/
theorem epBeliefVar_pos_of_ne {M : ℕ} {χ : Fin M → ℂ} {p : Fin M → ℝ}
    (hp : ∀ k, 0 ≤ p k) {k₁ k₂ : Fin M} (hχ : χ k₁ ≠ χ k₂)
    (hp₁ : 0 < p k₁) (hp₂ : 0 < p k₂) (m : ℂ) (v : ℝ) :
    0 < epBeliefVar χ p m v := by
  have hZ : 0 < epPosteriorPartition χ p m v := epPosteriorPartition_pos hp ⟨k₁, hp₁⟩ χ m v
  rw [epBeliefVar_eq_centered_sum χ p m v hZ.ne']
  refine div_pos ?_ hZ
  set μ := epBeliefMean χ p m v
  set w := epPosteriorWeight χ p m v
  have hne : k₁ ≠ k₂ := fun h ↦ hχ (congrArg χ h)
  have hw₁ : 0 < w k₁ := by
    rw [show w k₁ = p k₁ * complexGaussianKernel m v (χ k₁) from epPosteriorWeight_def ..]
    exact mul_pos hp₁ (complexGaussianKernel_pos _ _ _)
  have hw₂ : 0 < w k₂ := by
    rw [show w k₂ = p k₂ * complexGaussianKernel m v (χ k₂) from epPosteriorWeight_def ..]
    exact mul_pos hp₂ (complexGaussianKernel_pos _ _ _)
  have hdist : 0 < ‖χ k₁ - χ k₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hχ)
  have htri : ‖χ k₁ - χ k₂‖ ≤ ‖χ k₁ - μ‖ + ‖χ k₂ - μ‖ := by
    calc ‖χ k₁ - χ k₂‖ = ‖(χ k₁ - μ) + (μ - χ k₂)‖ := by ring_nf
      _ ≤ ‖χ k₁ - μ‖ + ‖μ - χ k₂‖ := norm_add_le _ _
      _ = ‖χ k₁ - μ‖ + ‖χ k₂ - μ‖ := by rw [norm_sub_rev μ (χ k₂)]
  have hterm : 0 < w k₁ * ‖χ k₁ - μ‖ ^ 2 + w k₂ * ‖χ k₂ - μ‖ ^ 2 := by
    rcases le_total (‖χ k₁ - χ k₂‖ / 2) ‖χ k₁ - μ‖ with h1 | h1
    · have hsq : 0 < ‖χ k₁ - μ‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (half_pos hdist) h1)
      nlinarith [mul_nonneg hw₂.le (sq_nonneg ‖χ k₂ - μ‖)]
    · have h2 : ‖χ k₁ - χ k₂‖ / 2 ≤ ‖χ k₂ - μ‖ := by linarith
      have hsq : 0 < ‖χ k₂ - μ‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (half_pos hdist) h2)
      nlinarith [mul_nonneg hw₁.le (sq_nonneg ‖χ k₁ - μ‖)]
  have hsum_ge : w k₁ * ‖χ k₁ - μ‖ ^ 2 + w k₂ * ‖χ k₂ - μ‖ ^ 2 ≤
      ∑ k : Fin M, w k * ‖χ k - μ‖ ^ 2 := by
    rw [← Finset.sum_pair hne (f := fun k ↦ w k * ‖χ k - μ‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {k₁, k₂})
      fun k _ _ ↦ mul_nonneg (epPosteriorWeight_nonneg hp χ m v k) (sq_nonneg _)
  linarith

/-- Upper bound `epBeliefVar ≤ R` whenever `∀ k, ‖χ k‖ ^ 2 ≤ R` on a nontrivial nonnegative
prior. -/
theorem epBeliefVar_le_of_norm_sq_le {M : ℕ} {χ : Fin M → ℂ} {p : Fin M → ℝ} {R : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hp_pos : ∃ k, 0 < p k) (hR : ∀ k, ‖χ k‖ ^ 2 ≤ R) (m : ℂ) (v : ℝ) :
    epBeliefVar χ p m v ≤ R := by
  have hZ : 0 < epPosteriorPartition χ p m v := epPosteriorPartition_pos hp hp_pos χ m v
  rw [epBeliefVar_def]
  have hnum : ∑ k : Fin M, epPosteriorWeight χ p m v k * ‖χ k‖ ^ 2 ≤
      epPosteriorPartition χ p m v * R := by
    rw [epPosteriorPartition_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hR k) (epPosteriorWeight_nonneg hp χ m v k)
  have hdiv : (∑ k : Fin M, epPosteriorWeight χ p m v k * ‖χ k‖ ^ 2) /
      epPosteriorPartition χ p m v ≤ R :=
    (div_le_iff₀ hZ).mpr (by linarith)
  linarith [sq_nonneg ‖epBeliefMean χ p m v‖]

/-! ### Non-Degenerate 4-Cycle Witnesses on `ProbabilityTheory.fourCycleFactorGraph` -/

/-- Non-degenerate real 4-cycle `Conv-BP-EP` witness on `ProbabilityTheory.fourCycleFactorGraph`
using the feasible Proposition 1 counting numbers $c_a = 1/2$, $c_i = 0$
(`fourCycle_qp_countingNumbers_witness`, $\gamma_{ai} = 1/2$, $\gamma_{ia} = 1$): proves strictly
positive updated auxiliary and modified variances and exact Gaussian kernel closure on every edge.
-/
theorem fourCycle_convBpEp_witness :
    let G := ProbabilityTheory.fourCycleFactorGraph
    let cF : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let cV : Fin 2 → ℝ := fun _ ↦ 0
    let h : Fin 2 → Fin 2 → ℝ := fun a i ↦ if a = i then 1 else 1 / 2
    let y : Fin 2 → ℝ := fun a ↦ if a = 0 then 1 else -1
    let σSq : Fin 2 → ℝ := fun _ ↦ 1
    let next := convBpEpRun G cF cV h y σSq 1 1
    (∀ a i, 0 < (next.auxFToV a i).var) ∧ (∀ i a, 0 < (next.auxVToF i a).var) ∧
      (∀ a i, 0 < (next.fToV a i).var) ∧ (∀ i a, 0 < (next.vToF i a).var) ∧
      (∀ a i, ∃ C_f > 0, ∀ x : ℝ,
        convMsgFactorToVar (gaussianKernel (next.auxFToV a i).mean (next.auxFToV a i).var x)
          (gaussianKernel (next.auxVToF i a).mean (next.auxVToF i a).var x)
          (gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i))
          (gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i)) =
          C_f * gaussianKernel (next.fToV a i).mean (next.fToV a i).var x) ∧
      (∀ i a, ∃ C_v > 0, ∀ x : ℝ,
        convMsgVarToFactor (gaussianKernel (next.auxFToV a i).mean (next.auxFToV a i).var x)
          (gaussianKernel (next.auxVToF i a).mean (next.auxVToF i a).var x)
          (gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i))
          (gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i)) =
          C_v * gaussianKernel (next.vToF i a).mean (next.vToF i a).var x) := by
  dsimp only
  set G := ProbabilityTheory.fourCycleFactorGraph
  set cF : Fin 2 → ℝ := fun _ ↦ 1 / 2
  set cV : Fin 2 → ℝ := fun _ ↦ 0
  set h : Fin 2 → Fin 2 → ℝ := fun a i ↦ if a = i then 1 else 1 / 2
  set y : Fin 2 → ℝ := fun a ↦ if a = 0 then 1 else -1
  set σSq : Fin 2 → ℝ := fun _ ↦ 1
  set next := convBpEpRun G cF cV h y σSq 1 1
  have hdeg : ∀ i : Fin 2, ((G.varNbrs i).card : ℝ) = 2 := fun i ↦ by
    simp [G, ProbabilityTheory.fourCycleFactorGraph_varNbrs]
  have hγAI : ∀ a i : Fin 2, gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i) = 1 / 2 :=
    fun a i ↦ by rw [hdeg i]; exact fourCycle_qp_countingNumbers_witness.2.2.2.2.2.2.2.2.1
  have hγIA : ∀ a i : Fin 2, gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i) = 1 :=
    fun a i ↦ by rw [hdeg i]; exact fourCycle_qp_countingNumbers_witness.2.2.2.2.2.2.2.2.2.1
  have hauxF_var : ∀ a i : Fin 2, (next.auxFToV a i).var = if a = i then 3 / 4 else 6 := by
    intro a i; fin_cases a <;> fin_cases i <;>
      simp [next, convBpEpStep_def, G, cF, h, σSq,
        ProbabilityTheory.fourCycleFactorGraph_factorNbrs] <;> norm_num
  have hauxV_var : ∀ i a : Fin 2, (next.auxVToF i a).var = 1 := fun i a ↦ by
    fin_cases i <;> fin_cases a <;>
      simp [next, convBpEpStep_def, G,
        ProbabilityTheory.fourCycleFactorGraph_varNbrs]
  have hposF : ∀ a i, 0 < (next.auxFToV a i).var := fun a i ↦ by
    rw [hauxF_var a i]; split_ifs <;> norm_num
  have hposV : ∀ i a, 0 < (next.auxVToF i a).var := fun i a ↦ by
    rw [hauxV_var i a]; norm_num
  have hpf : ∀ a i, 0 < gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i) / (next.auxFToV a i).var +
      (gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i) - 1) / (next.auxVToF i a).var :=
    fun a i ↦ by rw [hγAI a i, hγIA a i, hauxF_var a i, hauxV_var i a]; split_ifs <;> norm_num
  have hpv : ∀ a i, 0 < (gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i) - 1) /
      (next.auxFToV a i).var +
      gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i) / (next.auxVToF i a).var :=
    fun a i ↦ by
      rw [hγAI a i, hγIA a i, hauxF_var a i, hauxV_var i a]
      split_ifs <;> norm_num
  have hfToV_pos : ∀ a i, 0 < (next.fToV a i).var := fun a i ↦ by
    rw [show (next.fToV a i).var = convGaussianVar (next.auxFToV a i).var (next.auxVToF i a).var
      (gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i))
      (gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i) - 1) from rfl]
    exact convGaussianVar_pos (hpf a i)
  have hvToF_pos : ∀ i a, 0 < (next.vToF i a).var := fun i a ↦ by
    rw [show (next.vToF i a).var = convGaussianVar (next.auxFToV a i).var (next.auxVToF i a).var
      (gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i) - 1)
      (gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i)) from rfl]
    exact convGaussianVar_pos (hpv a i)
  refine ⟨hposF, hposV, hfToV_pos, hvToF_pos, fun a i ↦ ?_, fun i a ↦ ?_⟩
  · exact convMsgFactorToVar_gaussianKernel _ _ (hposF a i).ne' (hposV i a).ne' (hpf a i).ne'
  · exact convMsgVarToFactor_gaussianKernel _ _ (hposF a i).ne' (hposV i a).ne' (hpv a i).ne'

/-- Companion real 4-cycle witness at the zero-QP Proposition 1 solution $c_a = 1$, $c_i = -1$
(`fourCycle_qp_zero_witness`), verifying exact reduction to standard Gaussian BP. -/
theorem fourCycle_convBpEp_stdBP_witness :
    let G := ProbabilityTheory.fourCycleFactorGraph
    let cF : Fin 2 → ℝ := fun _ ↦ 1
    let cV : Fin 2 → ℝ := fun _ ↦ -1
    let h : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let y : Fin 2 → ℝ := fun a ↦ if a = 0 then 1 else -1
    let σSq : Fin 2 → ℝ := fun _ ↦ 1
    let next := convBpEpRun G cF cV h y σSq 1 1
    (∀ a i, next.fToV a i = next.auxFToV a i) ∧
      (∀ i a, next.vToF i a = next.auxVToF i a) ∧
      (∀ a i, 0 < (next.fToV a i).var) ∧ (∀ i a, 0 < (next.vToF i a).var) := by
  dsimp only
  have hcV_eq : (fun j : Fin 2 ↦ (1 : ℝ) -
      ((ProbabilityTheory.fourCycleFactorGraph.varNbrs j).card : ℝ)) = fun _ ↦ -1 := by
    ext j; simp [ProbabilityTheory.fourCycleFactorGraph_varNbrs]; norm_num
  have hred : ∀ a i : Fin 2,
      (convBpEpRun ProbabilityTheory.fourCycleFactorGraph (fun _ ↦ 1) (fun _ ↦ -1)
        (fun _ _ ↦ 1) (fun a ↦ if a = 0 then 1 else -1) (fun _ ↦ 1) 1 1).fToV a i =
        (convBpEpRun ProbabilityTheory.fourCycleFactorGraph (fun _ ↦ 1) (fun _ ↦ -1)
          (fun _ _ ↦ 1) (fun a ↦ if a = 0 then 1 else -1) (fun _ ↦ 1) 1 1).auxFToV a i ∧
      (convBpEpRun ProbabilityTheory.fourCycleFactorGraph (fun _ ↦ 1) (fun _ ↦ -1)
        (fun _ _ ↦ 1) (fun a ↦ if a = 0 then 1 else -1) (fun _ ↦ 1) 1 1).vToF i a =
        (convBpEpRun ProbabilityTheory.fourCycleFactorGraph (fun _ ↦ 1) (fun _ ↦ -1)
          (fun _ _ ↦ 1) (fun a ↦ if a = 0 then 1 else -1) (fun _ ↦ 1) 1 1).auxVToF i a := by
    intro a i
    rw [convBpEpRun_one, ← hcV_eq]
    exact convBpEpStep_reduces_to_standardBP ProbabilityTheory.fourCycleFactorGraph
      (fun _ _ ↦ 1) _ _ _ (by simp) zero_lt_one one_ne_zero (fun _ _ ↦ zero_le_one)
      ⟨if a = 0 then 1 else 0, by fin_cases a <;> simp⟩ (fun _ _ ↦ zero_lt_one)
  refine ⟨fun a i ↦ (hred a i).1, fun i a ↦ (hred a i).2, fun a i ↦ ?_, fun i a ↦ ?_⟩
  · rw [(hred a i).1]
    fin_cases a <;> fin_cases i <;>
      simp [convBpEpStep_def, ProbabilityTheory.fourCycleFactorGraph_factorNbrs]
  · rw [(hred a i).2]
    fin_cases i <;> fin_cases a <;>
      simp [convBpEpStep_def, ProbabilityTheory.fourCycleFactorGraph_varNbrs]

/-- Non-degenerate complex 4-cycle QPSK witness for Algorithm 2 (`Conv-BP-EP`) on
`ProbabilityTheory.fourCycleFactorGraph` using feasible Proposition 1 counting numbers
$c_a = 1/2$, $c_i = 0$ ($\gamma_{ai} = 1/2$, $\gamma_{ia} = 1$), QPSK constellation
$\chi = [1, \mathrm{i}, -1, -\mathrm{i}]$, and uniform prior $1/4$: proves strictly positive
updated `Conv-BP-EP` message variances, strictly positive EP belief and extrinsic variances,
strictly positive discrete posterior weights, and exact circular complex Gaussian kernel closure. -/
theorem fourCycle_complexConvBpEp_qpsk_witness :
    let G := ProbabilityTheory.fourCycleFactorGraph
    let cF : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let cV : Fin 2 → ℝ := fun _ ↦ 0
    let h : Fin 2 → Fin 2 → ℂ := fun a i ↦ if a = i then 1 else Complex.I
    let y : Fin 2 → ℂ := fun a ↦ if a = 0 then 1 else 1 + Complex.I
    let σSq : Fin 2 → ℝ := fun _ ↦ 1
    let χ : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
    let p : Fin 2 → Fin 4 → ℝ := fun _ _ ↦ 1 / 4
    let next := convComplexBpEpRun G cF cV h y σSq χ p 1 1
    (∀ i k, 0 < p i k) ∧ (∀ i, ∑ k, p i k = 1) ∧ (∀ k, ‖χ k‖ = 1) ∧ (∀ a i, h a i ≠ 0) ∧
      (∀ a i, 0 < (next.auxFToV a i).var) ∧ (∀ i a, 0 < (next.auxVToF i a).var) ∧
      (∀ a i, 0 < (next.fToV a i).var) ∧ (∀ i a, 0 < (next.vToF i a).var) ∧
      (∀ i, 0 < (next.varIn i).var) ∧ (∀ i, 0 < (next.xBelief i).var) ∧
      (∀ i, 0 < (next.epExt i).var) ∧
      (∀ i k, 0 < epPosteriorWeight χ (p i) (next.varIn i).mean (next.varIn i).var k) ∧
      (∀ a i, ∃ C_f > 0, ∀ x : ℂ,
        convMsgFactorToVar (complexGaussianKernel (next.auxFToV a i).mean
            (next.auxFToV a i).var x)
          (complexGaussianKernel (next.auxVToF i a).mean (next.auxVToF i a).var x)
          (gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i))
          (gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i)) =
          C_f * complexGaussianKernel (next.fToV a i).mean (next.fToV a i).var x) := by
  dsimp only
  set G := ProbabilityTheory.fourCycleFactorGraph
  set cF : Fin 2 → ℝ := fun _ ↦ 1 / 2
  set cV : Fin 2 → ℝ := fun _ ↦ 0
  set h : Fin 2 → Fin 2 → ℂ := fun a i ↦ if a = i then 1 else Complex.I
  set y : Fin 2 → ℂ := fun a ↦ if a = 0 then 1 else 1 + Complex.I
  set σSq : Fin 2 → ℝ := fun _ ↦ 1
  set χ : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
  set p : Fin 2 → Fin 4 → ℝ := fun _ _ ↦ 1 / 4
  set next := convComplexBpEpRun G cF cV h y σSq χ p 1 1
  have hp_pos : ∀ i k, 0 < p i k := fun _ _ ↦ by norm_num [p]
  have hp_sum : ∀ i, ∑ k, p i k = 1 := fun _ ↦ by norm_num [p]
  have hchi_norm : ∀ k : Fin 4, ‖χ k‖ = 1 := fun k ↦ by fin_cases k <;> simp [χ]
  have hh_ne : ∀ a i, h a i ≠ 0 := fun a i ↦ by
    fin_cases a <;> fin_cases i <;> simp [h, Complex.I_ne_zero]
  have hdeg : ∀ i : Fin 2, ((G.varNbrs i).card : ℝ) = 2 := fun i ↦ by
    simp [G, ProbabilityTheory.fourCycleFactorGraph_varNbrs]
  have hγAI : ∀ a i : Fin 2, gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i) = 1 / 2 :=
    fun a i ↦ by rw [hdeg i]; exact fourCycle_qp_countingNumbers_witness.2.2.2.2.2.2.2.2.1
  have hγIA : ∀ a i : Fin 2, gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i) = 1 :=
    fun a i ↦ by rw [hdeg i]; exact fourCycle_qp_countingNumbers_witness.2.2.2.2.2.2.2.2.2.1
  have hauxF_var : ∀ a i : Fin 2, (next.auxFToV a i).var = 3 / 2 := fun a i ↦ by
    fin_cases a <;> fin_cases i <;>
      simp [next, convComplexBpEpStep_def, G, cF, h, σSq,
        ProbabilityTheory.fourCycleFactorGraph_factorNbrs] <;> norm_num
  have hauxV_var : ∀ i a : Fin 2, (next.auxVToF i a).var = 1 / 2 := fun i a ↦ by
    fin_cases i <;> fin_cases a <;>
      simp [next, convComplexBpEpStep_def, G,
        ProbabilityTheory.fourCycleFactorGraph_varNbrs] <;> norm_num
  have hfToV_var : ∀ a i : Fin 2, (next.fToV a i).var = 3 := fun a i ↦ by
    rw [show (next.fToV a i).var = convGaussianVar (next.auxFToV a i).var (next.auxVToF i a).var
      (gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i))
      (gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i) - 1) from rfl,
      hγAI a i, hγIA a i, hauxF_var a i, hauxV_var i a, convGaussianVar_apply]
    norm_num
  have hvToF_var : ∀ i a : Fin 2, (next.vToF i a).var = 3 / 5 := fun i a ↦ by
    rw [show (next.vToF i a).var = convGaussianVar (next.auxFToV a i).var (next.auxVToF i a).var
      (gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i) - 1)
      (gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i)) from rfl,
      hγAI a i, hγIA a i, hauxF_var a i, hauxV_var i a, convGaussianVar_apply]
    norm_num
  have hvarIn_var : ∀ i : Fin 2, (next.varIn i).var = 3 / 2 := fun i ↦ by
    have hinv : ∑ a ∈ G.varNbrs i, (next.fToV a i).var⁻¹ = 2 / 3 := by
      simp only [G, ProbabilityTheory.fourCycleFactorGraph_varNbrs, Fin.sum_univ_two, hfToV_var]
      norm_num
    change (∑ a ∈ G.varNbrs i, ((convComplexBpEpStep G cF cV h y σSq χ p
      (initConvComplexBpEpMessages (Fin 2) (Fin 2) 1)).fToV a i).var⁻¹)⁻¹ = 3 / 2
    rw [show (convComplexBpEpStep G cF cV h y σSq χ p
      (initConvComplexBpEpMessages (Fin 2) (Fin 2) 1)).fToV = next.fToV from rfl, hinv]
    norm_num
  have hxBelief_pos : ∀ i : Fin 2, 0 < (next.xBelief i).var := fun i ↦
    epBeliefVar_pos_of_ne (fun k ↦ (hp_pos i k).le)
      (by norm_num [χ] : χ 0 ≠ χ 2) (hp_pos i 0) (hp_pos i 2) _ _
  have hxBelief_le_one : ∀ i : Fin 2, (next.xBelief i).var ≤ 1 := fun i ↦
    epBeliefVar_le_of_norm_sq_le (fun k ↦ (hp_pos i k).le) ⟨0, hp_pos i 0⟩
      (fun k ↦ by rw [hchi_norm k, one_pow]) _ _
  have hepExt_pos : ∀ i : Fin 2, 0 < (next.epExt i).var := fun i ↦
    epExtrinsicVar_pos (hxBelief_pos i) (lt_of_le_of_lt (hxBelief_le_one i)
      (show 1 < (next.varIn i).var by rw [hvarIn_var i]; norm_num))
  refine ⟨hp_pos, hp_sum, hchi_norm, hh_ne,
    fun a i ↦ by rw [hauxF_var a i]; norm_num,
    fun i a ↦ by rw [hauxV_var i a]; norm_num,
    fun a i ↦ by rw [hfToV_var a i]; norm_num,
    fun i a ↦ by rw [hvToF_var i a]; norm_num,
    fun i ↦ by rw [hvarIn_var i]; norm_num,
    hxBelief_pos, hepExt_pos,
    (fun i k ↦ by
      rw [epPosteriorWeight_def]
      exact mul_pos (hp_pos i k) (complexGaussianKernel_pos _ _ _)),
    fun a i ↦ ?_⟩
  exact convMsgFactorToVar_complexGaussianKernel (next.auxFToV a i) (next.auxVToF i a)
    (gammaAI ((G.varNbrs i).card : ℝ) (cF a) (cV i))
    (gammaIA ((G.varNbrs i).card : ℝ) (cF a) (cV i))
    (by rw [hauxF_var a i]; norm_num) (by rw [hauxV_var i a]; norm_num)
    (by rw [hγAI a i, hγIA a i, hauxF_var a i, hauxV_var i a]; norm_num)

end Papers.arxiv_1710_08590
