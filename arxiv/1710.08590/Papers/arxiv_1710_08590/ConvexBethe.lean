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

public import PaperLib.Probability.GraphicalModel.FactorGraph.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1710_08590.VariationalBethe

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Generalized Bethe Free Energy, `Conv-BP-EP`, and Appendix Derivation (`arXiv:1710.08590v1`)

This module formalizes Section IV.B (Eqs. (43)–(48)) and the Appendix derivation (Eqs. (78)–(90))
of `arXiv:1710.08590v1` over `ProbabilityTheory.FactorGraph`, building on `VariationalBethe` under
standard Lean axioms.

## Main declarations

* `generalizedBetheEntropy`, `generalizedBetheEntropy_eq_bethe`, `modifiedBetheFreeEnergy`,
  `modifiedBetheFreeEnergy_eq_betheFreeEnergy`: generalized Bethe entropy $\tilde{H}(b)$, modified
  Bethe free energy $\tilde{F}_B$, and reduction to standard Bethe quantities at $c_a = 1$,
  $c_i = 1 - |\mathcal{N}(i)|$.
* `gammaAI`, `gammaIA`, `tauI`, `convMsgFactorToVar`, `convMsgVarToFactor`, `auxMsgFactorToVar`,
  `auxMsgVarToFactor`, `convMsg_reduces_to_standardBP`, `auxMsgFactorToVar_one`: `Conv-BP-EP`
  exponents, modified and auxiliary message updates, and reduction to standard BP.
* `modifiedBetheLagrangian`, `hasDerivAt_modifiedBetheLagrangian_factor`,
  `hasDerivAt_modifiedBetheLagrangian_var`, `stationary_modifiedBetheLagrangian_factor_iff`,
  `stationary_modifiedBetheLagrangian_factor_rpow`, `stationary_modifiedBetheLagrangian_var_rpow`:
  partial derivatives via `Function.update` and multiplier-cleared stationarity ($c_i = 0$ safe).
* `appendix_eq79_zeroCi_remark`, `appendix_eq82_missingExp_erratum`, `appendix_exponent_identities`,
  `appendix_modified_bp_derivation`, `modifiedBethe_stationary_to_convMsg`: Appendix $c_i = 0$
  resolution, Eq. (82) erratum, power-law solver, and end-to-end derivation of `Conv-BP-EP`.

## Source correspondence

* Section IV.B, Eqs. (43)–(48) (`\label{general}`–`\label{auxxtof}`): `generalizedBetheEntropy`,
  `generalizedBetheEntropy_eq_bethe`, `modifiedBetheFreeEnergy`,
  `modifiedBetheFreeEnergy_eq_betheFreeEnergy`, `gammaAI`, `gammaIA`, `convMsgFactorToVar`,
  `convMsgVarToFactor`, `auxMsgFactorToVar`, `auxMsgVarToFactor`, `convMsg_reduces_to_standardBP`,
  `auxMsgFactorToVar_one`.
* Appendix, Eqs. (78)–(90) (`\label{baaaa}`–`\label{message8}`): `modifiedBetheLagrangian`,
  `hasDerivAt_modifiedBetheLagrangian_factor`, `hasDerivAt_modifiedBetheLagrangian_var`,
  `stationary_modifiedBetheLagrangian_factor_rpow`, `stationary_modifiedBetheLagrangian_var_rpow`,
  `appendix_eq79_zeroCi_remark`, `appendix_eq82_missingExp_erratum`, `tauI`,
  `appendix_exponent_identities`, `appendix_modified_bp_derivation`,
  `modifiedBethe_stationary_to_convMsg`.

## Formalization Notes

* Section IV.B (`MIMO-SCMA_wu.tex:375`): prints `1 - \mathcal{N}(i)` without cardinality bars
  `|\mathcal{N}(i)|` in the Bethe entropy formula, whereas `MIMO-SCMA_wu.tex:396` prints
  `1 - |\mathcal{N}(i)|`; formalized with `((G.varNbrs i).card : ℝ)` in
  `generalizedBetheEntropy_eq_bethe` and `modifiedBetheFreeEnergy_eq_betheFreeEnergy`.
* Appendix Eq. (79) (`\label{biiii}`, `MIMO-SCMA_wu.tex:798`): divides by `c_i`, undefined when
  `c_i = 0`; resolved without division in `stationary_modifiedBetheLagrangian_var_rpow` and
  `appendix_eq79_zeroCi_remark`.
* Appendix Eq. (82) (`\label{baaa1}`, `MIMO-SCMA_wu.tex:807`): omits exponent `1/c_a` on
  `f_a(\mathbf{x}_a)`; refuted up to proportionality in `appendix_eq82_missingExp_erratum`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1710_08590

open ProbabilityTheory (FactorGraph)

/-! ### Section IV.B: Generalized Bethe Free Energy & Modified BP Rules (Eqs. (43)–(48)) -/

/-- Generalized Bethe entropy $\tilde{H}(b) = \sum_{i \in I} c_i H_i(b_i) +
\sum_{a \in A} c_a H_a(b_a)$. -/
noncomputable def generalizedBetheEntropy {V F : Type*} [Fintype V] [Fintype F]
    {ΩF : F → Type*} {ΩV : V → Type*} [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)]
    (cF : F → ℝ) (cV : V → ℝ) (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ) : ℝ :=
  (∑ i : V, cV i * varEntropy (b_v i)) + (∑ a : F, cF a * factorEntropy (b_a a))

theorem generalizedBetheEntropy_def {V F : Type*} [Fintype V] [Fintype F]
    {ΩF : F → Type*} {ΩV : V → Type*} [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)]
    (cF : F → ℝ) (cV : V → ℝ) (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ) :
    generalizedBetheEntropy cF cV b_a b_v =
      (∑ i : V, cV i * varEntropy (b_v i)) + (∑ a : F, cF a * factorEntropy (b_a a)) := by rfl

/-- When $c_a = 1$ and $c_i = 1 - |\mathcal{N}(i)|$, `generalizedBetheEntropy` reduces to the
Bethe entropy $\sum_a H_a(b_a) + \sum_i (1 - |\mathcal{N}(i)|) H_i(b_i)$. -/
theorem generalizedBetheEntropy_eq_bethe {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)]
    (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ) :
    generalizedBetheEntropy (fun _ ↦ 1) (fun i ↦ 1 - ((G.varNbrs i).card : ℝ)) b_a b_v =
      (∑ a : F, factorEntropy (b_a a)) +
        ∑ i : V, (1 - ((G.varNbrs i).card : ℝ)) * varEntropy (b_v i) := by
  rw [generalizedBetheEntropy_def]
  simp [add_comm]

/-- Modified Bethe free energy $\tilde{F}_B$ with counting numbers $c_a, c_i$. -/
noncomputable def modifiedBetheFreeEnergy {V F : Type*} [Fintype V] [Fintype F]
    {ΩF : F → Type*} {ΩV : V → Type*} [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)]
    (f : (a : F) → ΩF a → ℝ) (cF : F → ℝ) (cV : V → ℝ)
    (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ) : ℝ :=
  - (∑ a : F, ∑ x_a : ΩF a, b_a a x_a * Real.log (f a x_a)) -
    (∑ a : F, cF a * factorEntropy (b_a a)) - (∑ i : V, cV i * varEntropy (b_v i))

theorem modifiedBetheFreeEnergy_def {V F : Type*} [Fintype V] [Fintype F]
    {ΩF : F → Type*} {ΩV : V → Type*} [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)]
    (f : (a : F) → ΩF a → ℝ) (cF : F → ℝ) (cV : V → ℝ)
    (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ) :
    modifiedBetheFreeEnergy f cF cV b_a b_v =
      - (∑ a : F, ∑ x_a : ΩF a, b_a a x_a * Real.log (f a x_a)) -
        (∑ a : F, cF a * factorEntropy (b_a a)) - (∑ i : V, cV i * varEntropy (b_v i)) := by rfl

/-- When $c_a = 1$ and $c_i = 1 - |\mathcal{N}(i)|$, $\tilde{F}_B$ reduces to $F_B$. -/
theorem modifiedBetheFreeEnergy_eq_betheFreeEnergy {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)]
    (f : (a : F) → ΩF a → ℝ) (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ) :
    modifiedBetheFreeEnergy f (fun _ ↦ 1) (fun i ↦ 1 - ((G.varNbrs i).card : ℝ)) b_a b_v =
      betheFreeEnergy G f b_a b_v := by
  rw [betheFreeEnergy_eq_sub_entropies, modifiedBetheFreeEnergy_def]; simp

/-- Modified BP exponent $\gamma_{ai} = \frac{|\mathcal{N}(i)| c_a}
{|\mathcal{N}(i)| c_a + c_i + |\mathcal{N}(i)| - 1}$. -/
noncomputable def gammaAI (deg_i c_a c_i : ℝ) : ℝ :=
  (deg_i * c_a) / (deg_i * c_a + c_i + deg_i - 1)

/-- Modified BP exponent $\gamma_{ia} = \frac{|\mathcal{N}(i)|}
{|\mathcal{N}(i)| c_a + c_i + |\mathcal{N}(i)| - 1}$. -/
noncomputable def gammaIA (deg_i c_a c_i : ℝ) : ℝ :=
  deg_i / (deg_i * c_a + c_i + deg_i - 1)

/-- Appendix auxiliary parameter $\tau_i = (1 - c_i) / |\mathcal{N}(i)|$. -/
noncomputable def tauI (deg_i c_i : ℝ) : ℝ := (1 - c_i) / deg_i

theorem gammaAI_def (deg_i c_a : ℝ) :
    gammaAI deg_i c_a = fun c_i ↦ (deg_i * c_a) / (deg_i * c_a + c_i + deg_i - 1) := by rfl

@[simp, grind =] theorem gammaAI_apply (deg_i c_a c_i : ℝ) :
    gammaAI deg_i c_a c_i = (deg_i * c_a) / (deg_i * c_a + c_i + deg_i - 1) := by rfl

theorem gammaIA_def (deg_i c_a : ℝ) :
    gammaIA deg_i c_a = fun c_i ↦ deg_i / (deg_i * c_a + c_i + deg_i - 1) := by rfl

@[simp, grind =] theorem gammaIA_apply (deg_i c_a c_i : ℝ) :
    gammaIA deg_i c_a c_i = deg_i / (deg_i * c_a + c_i + deg_i - 1) := by rfl

theorem tauI_def (deg_i : ℝ) : tauI deg_i = fun c_i ↦ (1 - c_i) / deg_i := by rfl

@[simp, grind =] theorem tauI_apply (deg_i c_i : ℝ) :
    tauI deg_i c_i = (1 - c_i) / deg_i := by rfl

/-- Modified factor-to-variable message update rule (Eq. (45)). -/
noncomputable def convMsgFactorToVar (tilde_f_to_x tilde_x_to_f gamma_ai gamma_ia : ℝ) : ℝ :=
  tilde_f_to_x ^ gamma_ai * tilde_x_to_f ^ (gamma_ia - 1)

/-- Modified variable-to-factor message update rule (Eq. (46)). -/
noncomputable def convMsgVarToFactor (tilde_f_to_x tilde_x_to_f gamma_ai gamma_ia : ℝ) : ℝ :=
  tilde_f_to_x ^ (gamma_ai - 1) * tilde_x_to_f ^ gamma_ia

theorem convMsgFactorToVar_def (tilde_f_to_x tilde_x_to_f gamma_ai : ℝ) :
    convMsgFactorToVar tilde_f_to_x tilde_x_to_f gamma_ai =
      fun gamma_ia ↦ tilde_f_to_x ^ gamma_ai * tilde_x_to_f ^ (gamma_ia - 1) := by rfl

@[simp, grind =]
theorem convMsgFactorToVar_apply (tilde_f_to_x tilde_x_to_f gamma_ai gamma_ia : ℝ) :
    convMsgFactorToVar tilde_f_to_x tilde_x_to_f gamma_ai gamma_ia =
      tilde_f_to_x ^ gamma_ai * tilde_x_to_f ^ (gamma_ia - 1) := by rfl

theorem convMsgVarToFactor_def (tilde_f_to_x tilde_x_to_f gamma_ai : ℝ) :
    convMsgVarToFactor tilde_f_to_x tilde_x_to_f gamma_ai =
      fun gamma_ia ↦ tilde_f_to_x ^ (gamma_ai - 1) * tilde_x_to_f ^ gamma_ia := by rfl

@[simp, grind =]
theorem convMsgVarToFactor_apply (tilde_f_to_x tilde_x_to_f gamma_ai gamma_ia : ℝ) :
    convMsgVarToFactor tilde_f_to_x tilde_x_to_f gamma_ai gamma_ia =
      tilde_f_to_x ^ (gamma_ai - 1) * tilde_x_to_f ^ gamma_ia := by rfl

/-- Auxiliary factor-to-variable message (Eq. (47)). -/
noncomputable def auxMsgFactorToVar {V : Type*} [DecidableEq V] {ΩF_a : Type*} [Fintype ΩF_a]
    {ΩV : V → Type*} [∀ i, DecidableEq (ΩV i)] (N_a : Finset V) (i : V) (c_a : ℝ)
    (π_a : (i' : V) → ΩF_a → ΩV i') (f_a : ΩF_a → ℝ) (mu_x_to_f : (i' : V) → ΩV i' → ℝ)
    (x_i : ΩV i) : ℝ :=
  ∑ x_a : ΩF_a with π_a i x_a = x_i, (f_a x_a) ^ (1 / c_a) *
    ∏ i' ∈ N_a.erase i, mu_x_to_f i' (π_a i' x_a)

theorem auxMsgFactorToVar_def {V : Type*} [DecidableEq V] {ΩF_a : Type*} [Fintype ΩF_a]
    {ΩV : V → Type*} [∀ i, DecidableEq (ΩV i)] (N_a : Finset V) (i : V) (c_a : ℝ)
    (π_a : (i' : V) → ΩF_a → ΩV i') (f_a : ΩF_a → ℝ) (mu_x_to_f : (i' : V) → ΩV i' → ℝ)
    (x_i : ΩV i) :
    auxMsgFactorToVar N_a i c_a π_a f_a mu_x_to_f x_i =
      ∑ x_a : ΩF_a with π_a i x_a = x_i, (f_a x_a) ^ (1 / c_a) *
        ∏ i' ∈ N_a.erase i, mu_x_to_f i' (π_a i' x_a) := by rfl

/-- Auxiliary variable-to-factor message (Eq. (48)). -/
def auxMsgVarToFactor {F Ω_i : Type*} [DecidableEq F]
    (N_i : Finset F) (a : F) (mu_f_to_x : F → Ω_i → ℝ) (x_i : Ω_i) : ℝ :=
  ∏ a' ∈ N_i.erase a, mu_f_to_x a' x_i

theorem auxMsgVarToFactor_def {F Ω_i : Type*} [DecidableEq F]
    (N_i : Finset F) (a : F) (mu_f_to_x : F → Ω_i → ℝ) (x_i : Ω_i) :
    auxMsgVarToFactor N_i a mu_f_to_x x_i = ∏ a' ∈ N_i.erase a, mu_f_to_x a' x_i := by rfl

/-! ### Appendix: Modified Bethe Lagrangian, Multiplier-Cleared Stationarity, and `Conv-BP-EP` -/

section ModifiedLagrangianSection

variable {V F : Type*} [Fintype V] [Fintype F]
  (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
  [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)] [∀ i, DecidableEq (ΩV i)]
  (π : (a : F) → (i : V) → ΩF a → ΩV i) (f : (a : F) → ΩF a → ℝ)
  (cF : F → ℝ) (cV : V → ℝ) (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ)
  (βV : V → ℝ) (βF : F → ℝ) (βFV : (a : F) → (i : V) → ΩV i → ℝ)

/-- Modified Bethe Lagrangian $\tilde{\mathcal{L}}_B$ for Eq. (44). -/
noncomputable def modifiedBetheLagrangian : ℝ :=
  modifiedBetheFreeEnergy f cF cV b_a b_v +
    (∑ i : V, βV i * ((∑ x_i : ΩV i, b_v i x_i) - 1)) +
    (∑ a : F, βF a * ((∑ x_a : ΩF a, b_a a x_a) - 1)) +
    (∑ i : V, ∑ a ∈ G.varNbrs i, ∑ x_i : ΩV i,
      βFV a i x_i * (b_v i x_i - ∑ x_a : ΩF a with π a i x_a = x_i, b_a a x_a))

theorem modifiedBetheLagrangian_def :
    modifiedBetheLagrangian G π f cF cV b_a b_v βV βF βFV =
      modifiedBetheFreeEnergy f cF cV b_a b_v +
        (∑ i : V, βV i * ((∑ x_i : ΩV i, b_v i x_i) - 1)) +
        (∑ a : F, βF a * ((∑ x_a : ΩF a, b_a a x_a) - 1)) +
        (∑ i : V, ∑ a ∈ G.varNbrs i, ∑ x_i : ΩV i,
          βFV a i x_i * (b_v i x_i - ∑ x_a : ΩF a with π a i x_a = x_i, b_a a x_a)) := by rfl

private theorem modifiedBetheLagrangian_eq_genLagrangian :
    modifiedBetheLagrangian G π f cF cV b_a b_v βV βF βFV =
      genLagrangian G π f cF cV b_a b_v βV βF βFV := by
  rw [modifiedBetheLagrangian_def, modifiedBetheFreeEnergy_def, genLagrangian_def]
  simp only [factorEntropy_def, varEntropy_def, Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add]

/-- Genuine partial derivative of `modifiedBetheLagrangian` with respect to $b_a(\mathbf{x}_a)$.
-/
theorem hasDerivAt_modifiedBetheLagrangian_factor [DecidableEq F] [∀ a, DecidableEq (ΩF a)]
    (a₀ : F) (y₀ : ΩF a₀) (hb : b_a a₀ y₀ ≠ 0) :
    HasDerivAt
      (fun u ↦ modifiedBetheLagrangian G π f cF cV
        (Function.update b_a a₀ (Function.update (b_a a₀) y₀ u)) b_v βV βF βFV)
      (- Real.log (f a₀ y₀) + cF a₀ * (Real.log (b_a a₀ y₀) + 1) + βF a₀ -
        ∑ i ∈ G.factorNbrs a₀, βFV a₀ i (π a₀ i y₀))
      (b_a a₀ y₀) := by
  have heq :
      (fun u ↦ modifiedBetheLagrangian G π f cF cV
        (Function.update b_a a₀ (Function.update (b_a a₀) y₀ u)) b_v βV βF βFV) =
        fun u ↦ genLagrangian G π f cF cV
          (Function.update b_a a₀ (Function.update (b_a a₀) y₀ u)) b_v βV βF βFV :=
    funext fun u ↦ modifiedBetheLagrangian_eq_genLagrangian G π f cF cV _ b_v βV βF βFV
  rw [heq]
  exact hasDerivAt_genLagrangian_factor G π f cF cV b_a b_v βV βF βFV a₀ y₀ hb

/-- Genuine partial derivative of `modifiedBetheLagrangian` with respect to $b_i(x_i)$. -/
theorem hasDerivAt_modifiedBetheLagrangian_var [DecidableEq V]
    (i₀ : V) (x₀ : ΩV i₀) (hb : b_v i₀ x₀ ≠ 0) :
    HasDerivAt
      (fun v ↦ modifiedBetheLagrangian G π f cF cV b_a
        (Function.update b_v i₀ (Function.update (b_v i₀) x₀ v)) βV βF βFV)
      (cV i₀ * (Real.log (b_v i₀ x₀) + 1) + βV i₀ + ∑ a ∈ G.varNbrs i₀, βFV a i₀ x₀)
      (b_v i₀ x₀) := by
  have heq :
      (fun v ↦ modifiedBetheLagrangian G π f cF cV b_a
        (Function.update b_v i₀ (Function.update (b_v i₀) x₀ v)) βV βF βFV) =
        fun v ↦ genLagrangian G π f cF cV b_a
          (Function.update b_v i₀ (Function.update (b_v i₀) x₀ v)) βV βF βFV :=
    funext fun v ↦ modifiedBetheLagrangian_eq_genLagrangian G π f cF cV b_a _ βV βF βFV
  rw [heq]
  exact hasDerivAt_genLagrangian_var G π f cF cV b_a b_v βV βF βFV i₀ x₀ hb

/-- Stationary equation for factor belief $b_a(\mathbf{x}_a)$ in `modifiedBetheLagrangian`. -/
theorem stationary_modifiedBetheLagrangian_factor_iff [DecidableEq F] [∀ a, DecidableEq (ΩF a)]
    (a₀ : F) (y₀ : ΩF a₀) (hb : b_a a₀ y₀ ≠ 0) :
    deriv (fun u ↦ modifiedBetheLagrangian G π f cF cV
      (Function.update b_a a₀ (Function.update (b_a a₀) y₀ u)) b_v βV βF βFV) (b_a a₀ y₀) = 0 ↔
      cF a₀ * Real.log (b_a a₀ y₀) =
        Real.log (f a₀ y₀) - cF a₀ - βF a₀ + ∑ i ∈ G.factorNbrs a₀, βFV a₀ i (π a₀ i y₀) := by
  rw [(hasDerivAt_modifiedBetheLagrangian_factor G π f cF cV b_a b_v βV βF βFV a₀ y₀ hb).deriv]
  constructor <;> intro h <;> linarith

/-- Eq. (78): factor stationarity when $c_a \neq 0$. -/
theorem stationary_modifiedBetheLagrangian_factor_rpow [DecidableEq F] [∀ a, DecidableEq (ΩF a)]
    (a₀ : F) (y₀ : ΩF a₀) (hb : 0 < b_a a₀ y₀) (hf : 0 < f a₀ y₀) (hcF : cF a₀ ≠ 0)
    (hstat : deriv (fun u ↦ modifiedBetheLagrangian G π f cF cV
      (Function.update b_a a₀ (Function.update (b_a a₀) y₀ u)) b_v βV βF βFV) (b_a a₀ y₀) = 0) :
    b_a a₀ y₀ = Real.exp (- 1 - βF a₀ / cF a₀) * (f a₀ y₀) ^ (1 / cF a₀) *
      ∏ i ∈ G.factorNbrs a₀, Real.exp (βFV a₀ i (π a₀ i y₀) / cF a₀) := by
  have hlog := (stationary_modifiedBetheLagrangian_factor_iff G π f cF cV b_a b_v βV βF βFV
    a₀ y₀ hb.ne').mp hstat
  have hdiv : Real.log (b_a a₀ y₀) = (- 1 - βF a₀ / cF a₀) + Real.log (f a₀ y₀) * (1 / cF a₀) +
      ∑ i ∈ G.factorNbrs a₀, βFV a₀ i (π a₀ i y₀) / cF a₀ := by
    apply mul_left_cancel₀ hcF
    rw [hlog, mul_add, mul_add, Finset.mul_sum]
    simp_rw [mul_div_cancel₀ _ hcF]
    have h1 : cF a₀ * (- 1 - βF a₀ / cF a₀) = - cF a₀ - βF a₀ := by
      rw [mul_sub, mul_neg_one, mul_div_cancel₀ _ hcF]
    have h2 : cF a₀ * (Real.log (f a₀ y₀) * (1 / cF a₀)) = Real.log (f a₀ y₀) := by
      rw [← mul_assoc, mul_one_div, mul_div_cancel_left₀ _ hcF]
    rw [h1, h2]; ring
  have hexp := congrArg Real.exp hdiv
  rwa [Real.exp_log hb, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hf, Real.exp_sum]
    at hexp

/-- Multiplier-cleared variable stationary equation for `modifiedBetheLagrangian`, valid for all
$c_i \in \mathbb{R}$ including $c_i = 0$. -/
theorem stationary_modifiedBetheLagrangian_var_rpow [DecidableEq V]
    (i₀ : V) (x₀ : ΩV i₀) (hb : 0 < b_v i₀ x₀)
    (hstat : deriv (fun v ↦ modifiedBetheLagrangian G π f cF cV b_a
      (Function.update b_v i₀ (Function.update (b_v i₀) x₀ v)) βV βF βFV) (b_v i₀ x₀) = 0) :
    (b_v i₀ x₀) ^ (cV i₀) = Real.exp (- cV i₀ - βV i₀) *
      ∏ a ∈ G.varNbrs i₀, Real.exp (- βFV a i₀ x₀) := by
  rw [(hasDerivAt_modifiedBetheLagrangian_var G π f cF cV b_a b_v βV βF βFV i₀ x₀ hb.ne').deriv]
    at hstat
  have hlog : Real.log (b_v i₀ x₀) * cV i₀ =
      (- cV i₀ - βV i₀) + ∑ a ∈ G.varNbrs i₀, (- βFV a i₀ x₀) := by
    rw [Finset.sum_neg_distrib]; linarith
  have hexp := congrArg Real.exp hlog
  rwa [← Real.rpow_def_of_pos hb, Real.exp_add, Real.exp_sum] at hexp

end ModifiedLagrangianSection

/-- Remark on Eq. (79): when $c_i = 0$ on the 4-cycle with $c_a = 1/2$, dividing
by $c_i$ collapses the product to $1$ regardless of $\beta_{ai}$, whereas the multiplier-cleared
stationarity condition remains valid. -/
theorem appendix_eq79_zeroCi_remark :
    let G := ProbabilityTheory.fourCycleFactorGraph
    let π : Fin 2 → Fin 2 → (Fin 2 × Fin 2) → Fin 2 :=
      fun _ i x_a ↦ if i = 0 then x_a.1 else x_a.2
    let f : Fin 2 → (Fin 2 × Fin 2) → ℝ := fun _ _ ↦ 1
    let cF : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let cV : Fin 2 → ℝ := fun i ↦ 1 - ∑ _ ∈ G.varNbrs i, cF 0
    let b_a : Fin 2 → (Fin 2 × Fin 2) → ℝ := fun _ _ ↦ 1 / 4
    let b_v : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let βV : Fin 2 → ℝ := fun _ ↦ 0
    let βF : Fin 2 → ℝ := fun _ ↦ 0
    let βFV : Fin 2 → Fin 2 → Fin 2 → ℝ := fun a _ _ ↦ if a = 0 then 1 else -1
    (∀ i, cV i = 0) ∧
      deriv (fun v ↦ modifiedBetheLagrangian G π f cF cV b_a
        (Function.update b_v 0 (Function.update (b_v 0) 0 v)) βV βF βFV) (1 / 2) = 0 ∧
      (b_v 0 0) ^ (cV 0) = Real.exp (- cV 0 - βV 0) * ∏ a ∈ G.varNbrs 0, Real.exp (- βFV a 0 0) ∧
      (∏ a ∈ G.varNbrs 0, Real.exp (- βFV a 0 0 / cV 0)) = 1 ∧ βFV 0 0 0 ≠ 0 := by
  dsimp only
  have hcV : ∀ i : Fin 2, (1 : ℝ) - ∑ _ ∈ ProbabilityTheory.fourCycleFactorGraph.varNbrs i,
      (1 / 2 : ℝ) = 0 := fun i ↦ by
    simp [ProbabilityTheory.fourCycleFactorGraph_varNbrs]
  refine ⟨hcV, ?_, ?_, ?_, by norm_num⟩
  · rw [(hasDerivAt_modifiedBetheLagrangian_var ProbabilityTheory.fourCycleFactorGraph
      (fun _ i (x_a : Fin 2 × Fin 2) ↦ if i = 0 then x_a.1 else x_a.2)
      (fun _ (_ : Fin 2 × Fin 2) ↦ (1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
      (fun i ↦ 1 - ∑ _ ∈ ProbabilityTheory.fourCycleFactorGraph.varNbrs i, (1 / 2 : ℝ))
      (fun _ (_ : Fin 2 × Fin 2) ↦ (1 / 4 : ℝ)) (fun _ (_ : Fin 2) ↦ (1 / 2 : ℝ))
      (fun _ ↦ 0) (fun _ ↦ 0) (fun a _ _ ↦ if a = 0 then (1 : ℝ) else -1)
      0 0 (by norm_num)).deriv, hcV 0]
    simp [ProbabilityTheory.fourCycleFactorGraph_varNbrs, Fin.sum_univ_two]
  · rw [hcV 0, ProbabilityTheory.fourCycleFactorGraph_varNbrs, Fin.prod_univ_two]
    norm_num
    rw [← Real.exp_add]
    norm_num
  · rw [hcV 0]
    simp [ProbabilityTheory.fourCycleFactorGraph_varNbrs]

/-- Erratum on Eq. (82): substituting $\exp(\beta_{ai}) = \mu_{x_i \to f_a}^{c_a}$
into Eq. (78) retains $f_a(\mathbf{x}_a)^{1/c_a}$, whereas Eq. (82) omits the $1/c_a$ exponent,
yielding the wrong ratio even up to proportionality when $c_a = 1/2$. -/
theorem appendix_eq82_missingExp_erratum :
    (∀ {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
      (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
      [∀ a, Fintype (ΩF a)] [∀ a, DecidableEq (ΩF a)]
      [∀ i, Fintype (ΩV i)] [∀ i, DecidableEq (ΩV i)]
      (π : (a : F) → (i : V) → ΩF a → ΩV i) (f : (a : F) → ΩF a → ℝ) (cF : F → ℝ) (cV : V → ℝ)
      (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ)
      (βV : V → ℝ) (βF : F → ℝ) (βFV : (a : F) → (i : V) → ΩV i → ℝ)
      (μVtoF : (i : V) → (a : F) → ΩV i → ℝ) (a₀ : F) (y₀ : ΩF a₀),
      0 < b_a a₀ y₀ → 0 < f a₀ y₀ → cF a₀ ≠ 0 →
      (∀ i ∈ G.factorNbrs a₀, 0 < μVtoF i a₀ (π a₀ i y₀)) →
      (∀ i ∈ G.factorNbrs a₀,
        Real.exp (βFV a₀ i (π a₀ i y₀)) = (μVtoF i a₀ (π a₀ i y₀)) ^ (cF a₀)) →
      deriv (fun u ↦ modifiedBetheLagrangian G π f cF cV
        (Function.update b_a a₀ (Function.update (b_a a₀) y₀ u)) b_v βV βF βFV)
        (b_a a₀ y₀) = 0 →
      b_a a₀ y₀ = Real.exp (- 1 - βF a₀ / cF a₀) * (f a₀ y₀) ^ (1 / cF a₀) *
        ∏ i ∈ G.factorNbrs a₀, μVtoF i a₀ (π a₀ i y₀)) ∧
    ((2 : ℝ) ^ (1 / (1 / 2 : ℝ)) * 1 / ((1 : ℝ) ^ (1 / (1 / 2 : ℝ)) * 1) ≠ 2 * 1 / (1 * 1)) := by
  refine ⟨?_, by norm_num⟩
  intro V F _ _ _ G ΩF ΩV _ _ _ _ π f cF cV b_a b_v βV βF βFV μVtoF a₀ y₀
    hb hf hcF hμ hparam hstat
  rw [stationary_modifiedBetheLagrangian_factor_rpow G π f cF cV b_a b_v βV βF βFV
    a₀ y₀ hb hf hcF hstat]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hlog := congrArg Real.log (hparam i hi)
  rw [Real.log_exp, Real.log_rpow (hμ i hi)] at hlog
  rw [← Real.exp_log (hμ i hi)]
  congr 1
  field_simp [hcF]
  linarith

/-- Appendix exponent identity: $c_i + \tau_i |\mathcal{N}(i)| = 1$ for $|\mathcal{N}(i)| \neq 0$.
-/
theorem ci_add_tauI_mul_deg_eq_one {deg_i c_i : ℝ} (hdeg : deg_i ≠ 0) :
    c_i + tauI deg_i c_i * deg_i = 1 := by
  rw [tauI_apply, div_mul_cancel₀ _ hdeg]; ring

/-- First Appendix exponent equivalence: $\frac{c_a}{c_a - \tau_i + 1} = \gamma_{ai}$. -/
theorem gammaAI_eq_appendix {deg_i c_a c_i : ℝ} (hdeg : deg_i ≠ 0) :
    c_a / (c_a - tauI deg_i c_i + 1) = gammaAI deg_i c_a c_i := by
  rw [tauI_apply, gammaAI_apply]; field_simp; ring

/-- Second Appendix exponent equivalence: $\frac{\tau_i - c_a}{c_a - \tau_i + 1} =
\gamma_{ia} - 1$. -/
theorem gammaIA_sub_one_eq_appendix {deg_i c_a c_i : ℝ} (hdeg : deg_i ≠ 0)
    (hden : deg_i * c_a + c_i + deg_i - 1 ≠ 0) :
    (tauI deg_i c_i - c_a) / (c_a - tauI deg_i c_i + 1) = gammaIA deg_i c_a c_i - 1 := by
  rw [tauI_apply, gammaIA_apply]
  have hnum : (1 - c_i) / deg_i - c_a = (1 - c_i - deg_i * c_a) / deg_i := by field_simp
  have hdenom : c_a - (1 - c_i) / deg_i + 1 = (deg_i * c_a + c_i + deg_i - 1) / deg_i := by
    field_simp; ring
  rw [hnum, hdenom, div_div_div_cancel_right₀ hdeg, div_sub_one hden]; congr 1; ring

/-- Third Appendix exponent equivalence: $\frac{\tau_i - 1}{c_a - \tau_i + 1} = \gamma_{ai} - 1$.
-/
theorem gammaAI_sub_one_eq_appendix {deg_i c_a c_i : ℝ} (hdeg : deg_i ≠ 0)
    (hden : deg_i * c_a + c_i + deg_i - 1 ≠ 0) :
    (tauI deg_i c_i - 1) / (c_a - tauI deg_i c_i + 1) = gammaAI deg_i c_a c_i - 1 := by
  rw [tauI_apply, gammaAI_apply]
  have hnum : (1 - c_i) / deg_i - 1 = (1 - c_i - deg_i) / deg_i := by field_simp
  have hdenom : c_a - (1 - c_i) / deg_i + 1 = (deg_i * c_a + c_i + deg_i - 1) / deg_i := by
    field_simp; ring
  rw [hnum, hdenom, div_div_div_cancel_right₀ hdeg, div_sub_one hden]; congr 1; ring

/-- Fourth Appendix exponent equivalence: $\frac{1}{c_a - \tau_i + 1} = \gamma_{ia}$. -/
theorem gammaIA_eq_appendix {deg_i c_a c_i : ℝ} (hdeg : deg_i ≠ 0) :
    1 / (c_a - tauI deg_i c_i + 1) = gammaIA deg_i c_a c_i := by
  rw [tauI_apply, gammaIA_apply]; field_simp; ring

/-- Combined Appendix exponent identities. -/
theorem appendix_exponent_identities {deg_i c_a c_i : ℝ} (hdeg : deg_i ≠ 0)
    (hden : deg_i * c_a + c_i + deg_i - 1 ≠ 0) :
    c_i + tauI deg_i c_i * deg_i = 1 ∧
      c_a / (c_a - tauI deg_i c_i + 1) = gammaAI deg_i c_a c_i ∧
      (tauI deg_i c_i - c_a) / (c_a - tauI deg_i c_i + 1) = gammaIA deg_i c_a c_i - 1 ∧
      (tauI deg_i c_i - 1) / (c_a - tauI deg_i c_i + 1) = gammaAI deg_i c_a c_i - 1 ∧
      1 / (c_a - tauI deg_i c_i + 1) = gammaIA deg_i c_a c_i :=
  ⟨ci_add_tauI_mul_deg_eq_one hdeg, gammaAI_eq_appendix hdeg,
    gammaIA_sub_one_eq_appendix hdeg hden, gammaAI_sub_one_eq_appendix hdeg hden,
    gammaIA_eq_appendix hdeg⟩

/-- Appendix power-law solver (Eqs. (86)–(90)). -/
theorem appendix_modified_bp_derivation
    {mu_f_to_x mu_x_to_f tilde_f_to_x tilde_x_to_f b_i deg_i c_a c_i : ℝ}
    (h_mu_f : 0 < mu_f_to_x) (h_mu_x : 0 < mu_x_to_f)
    (h_tf : 0 < tilde_f_to_x) (h_tx : 0 < tilde_x_to_f)
    (hdeg : deg_i ≠ 0) (hden : deg_i * c_a + c_i + deg_i - 1 ≠ 0)
    (hb1 : b_i = tilde_x_to_f * mu_f_to_x) (hb2 : b_i = tilde_f_to_x * mu_x_to_f)
    (hmult : mu_x_to_f ^ c_a * mu_f_to_x = b_i ^ (tauI deg_i c_i)) :
    mu_f_to_x = convMsgFactorToVar tilde_f_to_x tilde_x_to_f
        (gammaAI deg_i c_a c_i) (gammaIA deg_i c_a c_i) ∧
      mu_x_to_f = convMsgVarToFactor tilde_f_to_x tilde_x_to_f
        (gammaAI deg_i c_a c_i) (gammaIA deg_i c_a c_i) := by
  set τ := tauI deg_i c_i
  have hden_tau : c_a - τ + 1 ≠ 0 := fun h0 ↦ by
    have h1 : deg_i * (c_a - τ + 1) = deg_i * c_a + c_i + deg_i - 1 := by
      dsimp [τ]; rw [tauI_apply]; field_simp; ring
    rw [h0, mul_zero] at h1; exact hden h1.symm
  have hlog1 : Real.log tilde_x_to_f + Real.log mu_f_to_x =
      Real.log tilde_f_to_x + Real.log mu_x_to_f := by
    have h_eq := congrArg Real.log (hb1.symm.trans hb2)
    rwa [Real.log_mul h_tx.ne' h_mu_f.ne', Real.log_mul h_tf.ne' h_mu_x.ne'] at h_eq
  have hlog2 : c_a * Real.log mu_x_to_f + Real.log mu_f_to_x =
      τ * (Real.log tilde_x_to_f + Real.log mu_f_to_x) := by
    have hmult' : mu_x_to_f ^ c_a * mu_f_to_x = (tilde_x_to_f * mu_f_to_x) ^ τ := by rwa [← hb1]
    have h_eq := congrArg Real.log hmult'
    rwa [Real.log_mul (Real.rpow_pos_of_pos h_mu_x c_a).ne' h_mu_f.ne', Real.log_rpow h_mu_x,
      Real.log_rpow (mul_pos h_tx h_mu_f), Real.log_mul h_tx.ne' h_mu_f.ne'] at h_eq
  have hlog1_ca := congrArg (c_a * ·) hlog1
  have hlog1_tau := congrArg (τ * ·) hlog1
  have hlog2' : c_a * Real.log mu_x_to_f + Real.log mu_f_to_x =
      τ * Real.log tilde_f_to_x + τ * Real.log mu_x_to_f := by
    rw [hlog1, mul_add] at hlog2; exact hlog2
  have hlog_mu_f_div : Real.log mu_f_to_x =
      (c_a / (c_a - τ + 1)) * Real.log tilde_f_to_x +
        ((τ - c_a) / (c_a - τ + 1)) * Real.log tilde_x_to_f := by
    have h_mul : (c_a - τ + 1) * Real.log mu_f_to_x =
        c_a * Real.log tilde_f_to_x + (τ - c_a) * Real.log tilde_x_to_f := by
      simp only [mul_add] at hlog1_ca hlog1_tau; linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← h_mul, mul_div_cancel_left₀ _ hden_tau]
  have hlog_mu_x_div : Real.log mu_x_to_f =
      ((τ - 1) / (c_a - τ + 1)) * Real.log tilde_f_to_x +
        (1 / (c_a - τ + 1)) * Real.log tilde_x_to_f := by
    have h_mul : (c_a - τ + 1) * Real.log mu_x_to_f =
        (τ - 1) * Real.log tilde_f_to_x + 1 * Real.log tilde_x_to_f := by linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← h_mul, mul_div_cancel_left₀ _ hden_tau]
  rw [gammaAI_eq_appendix hdeg, gammaIA_sub_one_eq_appendix hdeg hden] at hlog_mu_f_div
  rw [gammaAI_sub_one_eq_appendix hdeg hden, gammaIA_eq_appendix hdeg] at hlog_mu_x_div
  constructor
  · have hpos : 0 < tilde_f_to_x ^ gammaAI deg_i c_a c_i *
        tilde_x_to_f ^ (gammaIA deg_i c_a c_i - 1) :=
      mul_pos (Real.rpow_pos_of_pos h_tf _) (Real.rpow_pos_of_pos h_tx _)
    rw [convMsgFactorToVar_apply, ← Real.exp_log h_mu_f, ← Real.exp_log hpos, hlog_mu_f_div,
      Real.log_mul (Real.rpow_pos_of_pos h_tf _).ne' (Real.rpow_pos_of_pos h_tx _).ne',
      Real.log_rpow h_tf, Real.log_rpow h_tx]
  · have hpos : 0 < tilde_f_to_x ^ (gammaAI deg_i c_a c_i - 1) *
        tilde_x_to_f ^ gammaIA deg_i c_a c_i :=
      mul_pos (Real.rpow_pos_of_pos h_tf _) (Real.rpow_pos_of_pos h_tx _)
    rw [convMsgVarToFactor_apply, ← Real.exp_log h_mu_x, ← Real.exp_log hpos, hlog_mu_x_div,
      Real.log_mul (Real.rpow_pos_of_pos h_tf _).ne' (Real.rpow_pos_of_pos h_tx _).ne',
      Real.log_rpow h_tf, Real.log_rpow h_tx]

/-- End-to-end Appendix derivation from stationary points of `modifiedBetheLagrangian`
(supporting $c_i = 0$) to `Conv-BP-EP` updates `convMsgFactorToVar` and `convMsgVarToFactor`. -/
theorem modifiedBethe_stationary_to_convMsg
    {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ a, DecidableEq (ΩF a)] [∀ i, Fintype (ΩV i)] [∀ i, DecidableEq (ΩV i)]
    (π : (a : F) → (i : V) → ΩF a → ΩV i) (f : (a : F) → ΩF a → ℝ) (cF : F → ℝ) (cV : V → ℝ)
    (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ)
    (βV : V → ℝ) (βF : F → ℝ) (βFV : (a : F) → (i : V) → ΩV i → ℝ)
    (μFtoV : (a : F) → (i : V) → ΩV i → ℝ) (μVtoF : (i : V) → (a : F) → ΩV i → ℝ)
    (a₀ : F) (i₀ : V) (x₀ : ΩV i₀) (ha₀ : a₀ ∈ G.varNbrs i₀) (hcF : cF a₀ ≠ 0)
    (hden : ((G.varNbrs i₀).card : ℝ) * cF a₀ + cV i₀ + ((G.varNbrs i₀).card : ℝ) - 1 ≠ 0)
    (hf : ∀ x_a : ΩF a₀, 0 < f a₀ x_a) (hbF : ∀ x_a : ΩF a₀, 0 < b_a a₀ x_a) (hbV : 0 < b_v i₀ x₀)
    (hμF : ∀ a' ∈ G.varNbrs i₀, 0 < μFtoV a' i₀ x₀)
    (hμV : ∀ i' ∈ G.factorNbrs a₀, ∀ x_a : ΩF a₀, 0 < μVtoF i' a₀ (π a₀ i' x_a))
    (hμVx₀ : 0 < μVtoF i₀ a₀ x₀)
    (hstatF : ∀ y₀ : ΩF a₀, deriv (fun u ↦ modifiedBetheLagrangian G π f cF cV
      (Function.update b_a a₀ (Function.update (b_a a₀) y₀ u)) b_v βV βF βFV) (b_a a₀ y₀) = 0)
    (hstatV : deriv (fun v ↦ modifiedBetheLagrangian G π f cF cV b_a
      (Function.update b_v i₀ (Function.update (b_v i₀) x₀ v)) βV βF βFV) (b_v i₀ x₀) = 0)
    (hmarg : b_v i₀ x₀ = ∑ x_a : ΩF a₀ with π a₀ i₀ x_a = x₀, b_a a₀ x_a)
    (hparam1 : ∀ i' ∈ G.factorNbrs a₀, ∀ x_a : ΩF a₀,
      Real.exp (βFV a₀ i' (π a₀ i' x_a)) = (μVtoF i' a₀ (π a₀ i' x_a)) ^ (cF a₀))
    (hparam2 : ∀ a' ∈ G.varNbrs i₀, μFtoV a' i₀ x₀ =
      (b_v i₀ x₀) ^ (tauI ((G.varNbrs i₀).card : ℝ) (cV i₀)) * Real.exp (- βFV a' i₀ x₀)) :
    let deg_i : ℝ := ((G.varNbrs i₀).card : ℝ)
    let γAI := gammaAI deg_i (cF a₀) (cV i₀)
    let γIA := gammaIA deg_i (cF a₀) (cV i₀)
    let tilde_f := auxMsgFactorToVar (G.factorNbrs a₀) i₀ (cF a₀) (π a₀) (f a₀)
      (fun i' x' ↦ μVtoF i' a₀ x') x₀
    let tilde_x := auxMsgVarToFactor (G.varNbrs i₀) a₀ (fun a' x' ↦ μFtoV a' i₀ x') x₀
    let C_a := Real.exp (- 1 - βF a₀ / cF a₀)
    let C_i := Real.exp (- cV i₀ - βV i₀)
    μFtoV a₀ i₀ x₀ = (C_a ^ γAI * C_i ^ (γIA - 1)) * convMsgFactorToVar tilde_f tilde_x γAI γIA ∧
      μVtoF i₀ a₀ x₀ =
        (C_a ^ (γAI - 1) * C_i ^ γIA) * convMsgVarToFactor tilde_f tilde_x γAI γIA := by
  dsimp only
  set deg_i : ℝ := ((G.varNbrs i₀).card : ℝ)
  set γAI := gammaAI deg_i (cF a₀) (cV i₀)
  set γIA := gammaIA deg_i (cF a₀) (cV i₀)
  set tilde_f := auxMsgFactorToVar (G.factorNbrs a₀) i₀ (cF a₀) (π a₀) (f a₀)
    (fun i' x' ↦ μVtoF i' a₀ x') x₀
  set tilde_x := auxMsgVarToFactor (G.varNbrs i₀) a₀ (fun a' x' ↦ μFtoV a' i₀ x') x₀
  set C_a := Real.exp (- 1 - βF a₀ / cF a₀)
  set C_i := Real.exp (- cV i₀ - βV i₀)
  have hdeg_ne : deg_i ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a₀, ha₀⟩).ne'
  have hi₀ : i₀ ∈ G.factorNbrs a₀ := (G.mem_factorNbrs_iff i₀ a₀).mpr ha₀
  have hba_eq : ∀ x_a : ΩF a₀, b_a a₀ x_a =
      C_a * (f a₀ x_a) ^ (1 / cF a₀) * ∏ i' ∈ G.factorNbrs a₀, μVtoF i' a₀ (π a₀ i' x_a) :=
    fun x_a ↦ appendix_eq82_missingExp_erratum.1 G π f cF cV b_a b_v βV βF βFV μVtoF a₀ x_a
      (hbF x_a) (hf x_a) hcF (fun i' hi' ↦ hμV i' hi' x_a) (fun i' hi' ↦ hparam1 i' hi' x_a)
      (hstatF x_a)
  have hb1_raw : b_v i₀ x₀ = C_a * tilde_f * μVtoF i₀ a₀ x₀ := by
    have hsum : (∑ x_a : ΩF a₀ with π a₀ i₀ x_a = x₀, b_a a₀ x_a) =
        C_a * μVtoF i₀ a₀ x₀ * tilde_f := by
      dsimp only [tilde_f]
      rw [auxMsgFactorToVar_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x_a hx_a ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx_a
      rw [hba_eq x_a, ← Finset.mul_prod_erase (G.factorNbrs a₀)
        (fun i' ↦ μVtoF i' a₀ (π a₀ i' x_a)) hi₀, hx_a]
      ring
    rw [hmarg, hsum]; ring
  have hvar_rpow := stationary_modifiedBetheLagrangian_var_rpow G π f cF cV b_a b_v βV βF βFV
    i₀ x₀ hbV hstatV
  have hb_exp : (∏ a' ∈ G.varNbrs i₀, Real.exp (- βFV a' i₀ x₀)) =
      (b_v i₀ x₀) ^ (- tauI deg_i (cV i₀) * deg_i) * ∏ a' ∈ G.varNbrs i₀, μFtoV a' i₀ x₀ := by
    have hterm : ∀ a' ∈ G.varNbrs i₀, Real.exp (- βFV a' i₀ x₀) =
        (b_v i₀ x₀) ^ (- tauI deg_i (cV i₀)) * μFtoV a' i₀ x₀ := fun a' ha' ↦ by
      rw [hparam2 a' ha', ← mul_assoc, ← Real.rpow_add hbV, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      ← Real.rpow_natCast, ← Real.rpow_mul hbV.le]
  have hbv_pow_one : (b_v i₀ x₀) ^ (cV i₀ + tauI deg_i (cV i₀) * deg_i) =
      C_i * ∏ a' ∈ G.varNbrs i₀, μFtoV a' i₀ x₀ := by
    dsimp only [deg_i] at hb_exp ⊢
    rw [Real.rpow_add hbV, hvar_rpow, hb_exp]
    have hinv : (b_v i₀ x₀) ^ (- tauI ((G.varNbrs i₀).card : ℝ) (cV i₀) * (G.varNbrs i₀).card) *
        (b_v i₀ x₀) ^ (tauI ((G.varNbrs i₀).card : ℝ) (cV i₀) * (G.varNbrs i₀).card) = 1 := by
      rw [← Real.rpow_add hbV, neg_mul, neg_add_cancel, Real.rpow_zero]
    calc (C_i * ((b_v i₀ x₀) ^ (- tauI _ (cV i₀) * _) * ∏ a' ∈ G.varNbrs i₀, μFtoV a' i₀ x₀)) *
          (b_v i₀ x₀) ^ (tauI _ (cV i₀) * _)
        = C_i * (((b_v i₀ x₀) ^ (- tauI _ (cV i₀) * _) * (b_v i₀ x₀) ^ (tauI _ (cV i₀) * _)) *
            ∏ a' ∈ G.varNbrs i₀, μFtoV a' i₀ x₀) := by ring
      _ = C_i * ∏ a' ∈ G.varNbrs i₀, μFtoV a' i₀ x₀ := by rw [hinv, one_mul]
  rw [ci_add_tauI_mul_deg_eq_one hdeg_ne, Real.rpow_one] at hbv_pow_one
  have hb2_raw : b_v i₀ x₀ = C_i * tilde_x * μFtoV a₀ i₀ x₀ := by
    dsimp only [tilde_x]
    rw [hbv_pow_one, auxMsgVarToFactor_def,
      ← Finset.mul_prod_erase (G.varNbrs i₀) (fun a' ↦ μFtoV a' i₀ x₀) ha₀]; ring
  have hCa_pos : 0 < C_a := Real.exp_pos _
  have hCi_pos : 0 < C_i := Real.exp_pos _
  have htf_pos : 0 < tilde_f := pos_of_mul_pos_right
    (pos_of_mul_pos_left (hb1_raw ▸ hbV) hμVx₀.le) hCa_pos.le
  have htx_pos : 0 < tilde_x :=
    Finset.prod_pos fun a' ha' ↦ hμF a' (Finset.mem_of_mem_erase ha')
  have hmult : (μVtoF i₀ a₀ x₀) ^ (cF a₀) * μFtoV a₀ i₀ x₀ =
      (b_v i₀ x₀) ^ (tauI deg_i (cV i₀)) := by
    have ⟨x_a0, hx_a0⟩ : ∃ x_a : ΩF a₀, π a₀ i₀ x_a = x₀ := by
      by_contra hnone
      have hemp : (Finset.univ.filter fun x_a : ΩF a₀ ↦ π a₀ i₀ x_a = x₀) = ∅ := by
        ext x_a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; exact fun hx ↦ hnone ⟨x_a, hx⟩
      rw [hmarg, hemp, Finset.sum_empty] at hbV; exact lt_irrefl _ hbV
    have hexp1 : Real.exp (βFV a₀ i₀ x₀) = (μVtoF i₀ a₀ x₀) ^ (cF a₀) := by
      simpa [hx_a0] using hparam1 i₀ hi₀ x_a0
    rw [← hexp1, hparam2 a₀ ha₀]
    calc Real.exp (βFV a₀ i₀ x₀) * ((b_v i₀ x₀) ^ (tauI deg_i (cV i₀)) * Real.exp (- βFV a₀ i₀ x₀))
        = (b_v i₀ x₀) ^ (tauI deg_i (cV i₀)) *
            (Real.exp (βFV a₀ i₀ x₀) * Real.exp (- βFV a₀ i₀ x₀)) := by ring
      _ = (b_v i₀ x₀) ^ (tauI deg_i (cV i₀)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hderiv := appendix_modified_bp_derivation (hμF a₀ ha₀) hμVx₀
    (mul_pos hCa_pos htf_pos) (mul_pos hCi_pos htx_pos) hdeg_ne hden hb2_raw hb1_raw hmult
  dsimp only [γAI, γIA]
  rw [convMsgFactorToVar_apply, convMsgVarToFactor_apply] at hderiv
  simp_rw [Real.mul_rpow hCa_pos.le htf_pos.le, Real.mul_rpow hCi_pos.le htx_pos.le] at hderiv
  refine ⟨?_, ?_⟩
  · rw [hderiv.1, convMsgFactorToVar_apply]; ring
  · rw [hderiv.2, convMsgVarToFactor_apply]; ring

/-- Reduction of `Conv-BP-EP` message rules to standard BP when $c_a = 1$ and
$c_i = 1 - |\mathcal{N}(i)|$. -/
theorem convMsg_reduces_to_standardBP {deg_i tilde_f tilde_x : ℝ} (hdeg : deg_i ≠ 0) :
    gammaAI deg_i 1 (1 - deg_i) = 1 ∧ gammaIA deg_i 1 (1 - deg_i) = 1 ∧
      convMsgFactorToVar tilde_f tilde_x (gammaAI deg_i 1 (1 - deg_i))
        (gammaIA deg_i 1 (1 - deg_i)) = tilde_f ∧
      convMsgVarToFactor tilde_f tilde_x (gammaAI deg_i 1 (1 - deg_i))
        (gammaIA deg_i 1 (1 - deg_i)) = tilde_x := by
  have hgAI : gammaAI deg_i 1 (1 - deg_i) = 1 := by
    rw [gammaAI_apply]; have : deg_i * 1 + (1 - deg_i) + deg_i - 1 = deg_i := by ring
    rw [this, mul_one, div_self hdeg]
  have hgIA : gammaIA deg_i 1 (1 - deg_i) = 1 := by
    rw [gammaIA_apply]; have : deg_i * 1 + (1 - deg_i) + deg_i - 1 = deg_i := by ring
    rw [this, div_self hdeg]
  refine ⟨hgAI, hgIA, ?_, ?_⟩
  · rw [hgAI, hgIA, convMsgFactorToVar_apply, sub_self, Real.rpow_one, Real.rpow_zero, mul_one]
  · rw [hgAI, hgIA, convMsgVarToFactor_apply, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]

/-- At $c_a = 1$, `auxMsgFactorToVar` reduces to the standard BP factor-to-variable sum. -/
theorem auxMsgFactorToVar_one {V : Type*} [DecidableEq V] {ΩF_a : Type*} [Fintype ΩF_a]
    {ΩV : V → Type*} [∀ i, DecidableEq (ΩV i)] (N_a : Finset V) (i : V)
    (π_a : (i' : V) → ΩF_a → ΩV i') (f_a : ΩF_a → ℝ)
    (mu_x_to_f : (i' : V) → ΩV i' → ℝ) (x_i : ΩV i) :
    auxMsgFactorToVar N_a i 1 π_a f_a mu_x_to_f x_i =
      ∑ x_a : ΩF_a with π_a i x_a = x_i, f_a x_a *
        ∏ i' ∈ N_a.erase i, mu_x_to_f i' (π_a i' x_a) := by
  rw [auxMsgFactorToVar_def]
  exact Finset.sum_congr rfl fun x_a _ ↦ by rw [div_one, Real.rpow_one]

end Papers.arxiv_1710_08590
