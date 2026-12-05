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

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.GraphicalModel.FactorGraph.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Variational Free Energy, Bethe Approximation, and Standard BP (`arXiv:1710.08590v1`)

This module formalizes Section IV.A (Eqs. (31)–(42)) of `arXiv:1710.08590v1` over
`ProbabilityTheory.FactorGraph`, together with reusable generalized Lagrangian calculus helpers,
under standard Lean axioms.

## Main declarations

* `varDegree`, `factorDegree`, `sum_varDegree_eq_sum_factorDegree`, `sum_factorNbrs_eq_sum_varNbrs`:
  node degrees and bipartite edge-sum reindexing over `ProbabilityTheory.FactorGraph`.
* `factorizedDist`, `variationalFreeEnergy`, `variationalFreeEnergy_eq_discreteKLDiv`,
  `gibbsEntropy`, `variationalFreeEnergy_nonneg`: factorized joint distribution, Kullback-Leibler
  variational free energy bridged to `InformationTheory.discreteKLDiv`, and Gibbs' inequality.
* `factorEntropy`, `varEntropy`, `betheApproxDist`, `betheFreeEnergy`,
  `variationalFreeEnergy_eq_betheFreeEnergy`: local entropies, Bethe approximation, and $F_B$.
* `sum_pi_update`, `sum_marg_eq_sum_factor`, `genLagrangian`, `genLagrangian_def`,
  `hasDerivAt_genLagrangian_factor`, `hasDerivAt_genLagrangian_var`: generalized Lagrangian calculus
  reused for both standard and modified Bethe Lagrangians.
* `betheLagrangian`, `hasDerivAt_betheLagrangian_factor`, `hasDerivAt_betheLagrangian_var`,
  `paper_eq36_counterexample`, `paper_eq37_counterexample`, `standardBP_belief_and_message_updates`:
  partial derivatives via `Function.update`, sign-corrected stationary equations, counterexamples
  to Eqs. (36) and (37), and derivation of standard BP rules.

## Source correspondence

* Section IV.A, Eqs. (31)–(34) (`\label{fact}`–`\label{Fbethe}`): `factorizedDist`,
  `variationalFreeEnergy`, `variationalFreeEnergy_eq_discreteKLDiv`, `gibbsEntropy`,
  `betheApproxDist`, `betheFreeEnergy`, `variationalFreeEnergy_eq_betheFreeEnergy`.
* Section IV.A, Eqs. (35)–(42) (`\label{lagran}`–`\label{bixi}`): `betheLagrangian`,
  `hasDerivAt_betheLagrangian_factor`, `hasDerivAt_betheLagrangian_var`,
  `stationary_betheLagrangian_factor_iff`, `stationary_betheLagrangian_var_iff`,
  `paper_eq36_counterexample`, `paper_eq37_counterexample`, `standardBP_belief_and_message_updates`.

## Formalization Notes

* Eq. (36): prints `+\beta_a` instead of `-\beta_a`; disproved in
  `paper_eq36_counterexample`.
* Eq. (37): prints `(|\mathcal{N}(i)|-1)\ln b_i = 1 - \beta_i + \sum \beta_{ai}`,
  omitting `-|\mathcal{N}(i)|` and flipping the sign of `\beta_i`; disproved in
  `paper_eq37_counterexample`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1710_08590

open ProbabilityTheory (FactorGraph)

/-! ### Canonical Factor Graph Helpers -/

/-- Variable degree $|\mathcal{N}(i)|$ of variable node $i$ in a `FactorGraph`. -/
def varDegree {V F : Type*} (G : FactorGraph V F) (i : V) : ℕ := (G.varNbrs i).card

/-- Factor degree $|\mathcal{N}(a)|$ of factor node $a$ in a `FactorGraph`. -/
def factorDegree {V F : Type*} (G : FactorGraph V F) (a : F) : ℕ := (G.factorNbrs a).card

theorem varDegree_def {V F : Type*} (G : FactorGraph V F) :
    varDegree G = fun i ↦ (G.varNbrs i).card := by rfl

@[simp, grind =]
theorem varDegree_apply {V F : Type*} (G : FactorGraph V F) (i : V) :
    varDegree G i = (G.varNbrs i).card := by rfl

theorem factorDegree_def {V F : Type*} (G : FactorGraph V F) :
    factorDegree G = fun a ↦ (G.factorNbrs a).card := by rfl

@[simp, grind =]
theorem factorDegree_apply {V F : Type*} (G : FactorGraph V F) (a : F) :
    factorDegree G a = (G.factorNbrs a).card := by rfl

/-- Total variable-node incidence count equals total factor-node incidence count. -/
theorem sum_varDegree_eq_sum_factorDegree {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) : (∑ i : V, varDegree G i) = ∑ a : F, factorDegree G a :=
  G.sum_card_varNbrs_eq_sum_card_factorNbrs

/-- Double-sum reindexing along edges of a `FactorGraph`. -/
theorem sum_factorNbrs_eq_sum_varNbrs {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) (ϕ : F → V → ℝ) :
    (∑ a : F, ∑ i ∈ G.factorNbrs a, ϕ a i) = ∑ i : V, ∑ a ∈ G.varNbrs i, ϕ a i := by
  classical
  have h1 : ∀ a : F, (∑ i ∈ G.factorNbrs a, ϕ a i) =
      ∑ i : V, if i ∈ G.factorNbrs a then ϕ a i else 0 := fun a ↦ by
    rw [← Finset.sum_filter]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 : ∀ i : V, (∑ a ∈ G.varNbrs i, ϕ a i) =
      ∑ a : F, if i ∈ G.factorNbrs a then ϕ a i else 0 := fun i ↦ by
    rw [← Finset.sum_filter]; congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.mem_varNbrs_iff]
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-! ### Section IV.A: Variational Free Energy and Bethe Free Energy (Eqs. (31)–(34)) -/

/-- Factorized joint distribution $p(\mathbf{x}) = \prod_{a \in A} f_a(\mathbf{x}_a)$. -/
def factorizedDist {F Ω : Type*} [Fintype F] {ΩF : F → Type*}
    (projF : (a : F) → Ω → ΩF a) (f : (a : F) → ΩF a → ℝ) (x : Ω) : ℝ :=
  ∏ a : F, f a (projF a x)

theorem factorizedDist_def {F Ω : Type*} [Fintype F] {ΩF : F → Type*}
    (projF : (a : F) → Ω → ΩF a) (f : (a : F) → ΩF a → ℝ) :
    factorizedDist projF f = fun x ↦ ∏ a : F, f a (projF a x) := by rfl

@[simp, grind =]
theorem factorizedDist_apply {F Ω : Type*} [Fintype F] {ΩF : F → Type*}
    (projF : (a : F) → Ω → ΩF a) (f : (a : F) → ΩF a → ℝ) (x : Ω) :
    factorizedDist projF f x = ∏ a : F, f a (projF a x) := by rfl

theorem factorizedDist_pos {F Ω : Type*} [Fintype F] {ΩF : F → Type*}
    (projF : (a : F) → Ω → ΩF a) (f : (a : F) → ΩF a → ℝ)
    (hf : ∀ a x_a, 0 < f a x_a) (x : Ω) : 0 < factorizedDist projF f x :=
  Finset.prod_pos fun a _ ↦ hf a (projF a x)

/-- Variational free energy $F = \mathbb{D}[b \| p] = \sum_{\mathbf{x}} b(\mathbf{x})
\ln \frac{b(\mathbf{x})}{p(\mathbf{x})}$. -/
noncomputable def variationalFreeEnergy {Ω : Type*} [Fintype Ω] (b p : Ω → ℝ) : ℝ :=
  ∑ x : Ω, b x * Real.log (b x / p x)

theorem variationalFreeEnergy_def {Ω : Type*} [Fintype Ω] (b p : Ω → ℝ) :
    variationalFreeEnergy b p = ∑ x : Ω, b x * Real.log (b x / p x) := by rfl

/-- Variational free energy coincides with `InformationTheory.discreteKLDiv`. -/
theorem variationalFreeEnergy_eq_discreteKLDiv {Ω : Type*} [Fintype Ω] (b p : Ω → ℝ) :
    variationalFreeEnergy b p = InformationTheory.discreteKLDiv b p := by
  rw [variationalFreeEnergy_def, InformationTheory.discreteKLDiv_eq_sum]

/-- Shannon-Gibbs entropy $H(b) = -\sum_{\mathbf{x}} b(\mathbf{x}) \ln b(\mathbf{x})$. -/
noncomputable def gibbsEntropy {Ω : Type*} [Fintype Ω] (b : Ω → ℝ) : ℝ :=
  - ∑ x : Ω, b x * Real.log (b x)

theorem gibbsEntropy_def {Ω : Type*} [Fintype Ω] (b : Ω → ℝ) :
    gibbsEntropy b = - ∑ x : Ω, b x * Real.log (b x) := by rfl

/-- Decomposition $F = -H(b) - \sum_{\mathbf{x}} b(\mathbf{x}) \ln p(\mathbf{x})$. -/
theorem variationalFreeEnergy_eq_neg_gibbsEntropy_sub {Ω : Type*} [Fintype Ω]
    (b p : Ω → ℝ) (hb : ∀ x, 0 < b x) (hp : ∀ x, 0 < p x) :
    variationalFreeEnergy b p = - gibbsEntropy b - ∑ x : Ω, b x * Real.log (p x) := by
  rw [variationalFreeEnergy_def, gibbsEntropy_def, neg_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.log_div (hb x).ne' (hp x).ne', mul_sub]

/-- Gibbs' inequality: $F \ge 0$ for positive distributions with equal total mass. -/
theorem variationalFreeEnergy_nonneg {Ω : Type*} [Fintype Ω] (b p : Ω → ℝ)
    (hb : ∀ x, 0 < b x) (hp : ∀ x, 0 < p x) (hsum : ∑ x : Ω, b x = ∑ x : Ω, p x) :
    0 ≤ variationalFreeEnergy b p := by
  rw [variationalFreeEnergy_eq_discreteKLDiv]
  exact InformationTheory.discreteKLDiv_nonneg_of_sum_le
    (fun x ↦ (hb x).le) (fun x ↦ (hp x).le) hsum.ge (fun x hpx ↦ absurd hpx (hp x).ne')

/-- Local factor entropy $H_a(b_a) = -\sum_{\mathbf{x}_a} b_a(\mathbf{x}_a) \ln b_a(\mathbf{x}_a)$.
-/
noncomputable def factorEntropy {Ω_a : Type*} [Fintype Ω_a] (b_a : Ω_a → ℝ) : ℝ :=
  - ∑ x_a : Ω_a, b_a x_a * Real.log (b_a x_a)

theorem factorEntropy_def {Ω_a : Type*} [Fintype Ω_a] (b_a : Ω_a → ℝ) :
    factorEntropy b_a = - ∑ x_a : Ω_a, b_a x_a * Real.log (b_a x_a) := by rfl

/-- Local variable entropy $H_i(b_i) = -\sum_{x_i} b_i(x_i) \ln b_i(x_i)$. -/
noncomputable def varEntropy {Ω_i : Type*} [Fintype Ω_i] (b_i : Ω_i → ℝ) : ℝ :=
  - ∑ x_i : Ω_i, b_i x_i * Real.log (b_i x_i)

theorem varEntropy_def {Ω_i : Type*} [Fintype Ω_i] (b_i : Ω_i → ℝ) :
    varEntropy b_i = - ∑ x_i : Ω_i, b_i x_i * Real.log (b_i x_i) := by rfl

/-- Bethe approximation $b(\mathbf{x}) = \frac{\prod_{a \in A} b_a(\mathbf{x}_a)}
{\prod_{i \in I} b_i(x_i)^{|\mathcal{N}(i)| - 1}}$. -/
noncomputable def betheApproxDist {V F Ω : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    (projF : (a : F) → Ω → ΩF a) (projV : (i : V) → Ω → ΩV i)
    (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ) (x : Ω) : ℝ :=
  (∏ a : F, b_a a (projF a x)) /
    (∏ i : V, (b_v i (projV i x)) ^ (((G.varNbrs i).card : ℝ) - 1))

theorem betheApproxDist_def {V F Ω : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    (projF : (a : F) → Ω → ΩF a) (projV : (i : V) → Ω → ΩV i)
    (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ) (x : Ω) :
    betheApproxDist G projF projV b_a b_v x =
      (∏ a : F, b_a a (projF a x)) /
        (∏ i : V, (b_v i (projV i x)) ^ (((G.varNbrs i).card : ℝ) - 1)) := by rfl

/-- Bethe free energy functional $F_B$. -/
noncomputable def betheFreeEnergy {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)]
    (f : (a : F) → ΩF a → ℝ) (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ) : ℝ :=
  - (∑ a : F, ∑ x_a : ΩF a, b_a a x_a * Real.log (f a x_a)) +
    (∑ a : F, ∑ x_a : ΩF a, b_a a x_a * Real.log (b_a a x_a)) +
    (∑ i : V, (1 - ((G.varNbrs i).card : ℝ)) *
      ∑ x_i : ΩV i, b_v i x_i * Real.log (b_v i x_i))

theorem betheFreeEnergy_def {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)]
    (f : (a : F) → ΩF a → ℝ) (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ) :
    betheFreeEnergy G f b_a b_v =
      - (∑ a : F, ∑ x_a : ΩF a, b_a a x_a * Real.log (f a x_a)) +
        (∑ a : F, ∑ x_a : ΩF a, b_a a x_a * Real.log (b_a a x_a)) +
        (∑ i : V, (1 - ((G.varNbrs i).card : ℝ)) *
          ∑ x_i : ΩV i, b_v i x_i * Real.log (b_v i x_i)) := by rfl

/-- Expression of $F_B$ in terms of local entropies $H_a(b_a)$ and $H_i(b_i)$. -/
theorem betheFreeEnergy_eq_sub_entropies {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)]
    (f : (a : F) → ΩF a → ℝ) (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ) :
    betheFreeEnergy G f b_a b_v =
      - (∑ a : F, ∑ x_a : ΩF a, b_a a x_a * Real.log (f a x_a)) -
        (∑ a : F, factorEntropy (b_a a)) -
        (∑ i : V, (1 - ((G.varNbrs i).card : ℝ)) * varEntropy (b_v i)) := by
  rw [betheFreeEnergy_def]
  simp only [factorEntropy_def, varEntropy_def, Finset.sum_neg_distrib, mul_neg]
  ring

/-- Under Bethe factorization and marginal consistency, $F = F_B$. -/
theorem variationalFreeEnergy_eq_betheFreeEnergy {V F Ω : Type*} [Fintype V] [Fintype F]
    [Fintype Ω] (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)]
    (projF : (a : F) → Ω → ΩF a) (projV : (i : V) → Ω → ΩV i)
    (f : (a : F) → ΩF a → ℝ) (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ) (b : Ω → ℝ)
    (hf : ∀ a x_a, 0 < f a x_a) (hbF : ∀ a x_a, 0 < b_a a x_a) (hbV : ∀ i x_i, 0 < b_v i x_i)
    (hmargF : ∀ a (g : ΩF a → ℝ), (∑ x : Ω, b x * g (projF a x)) = ∑ x_a : ΩF a, b_a a x_a * g x_a)
    (hmargV : ∀ i (h : ΩV i → ℝ), (∑ x : Ω, b x * h (projV i x)) = ∑ x_i : ΩV i, b_v i x_i * h x_i)
    (hbethe : ∀ x : Ω, b x = betheApproxDist G projF projV b_a b_v x) :
    variationalFreeEnergy b (factorizedDist projF f) = betheFreeEnergy G f b_a b_v := by
  rw [variationalFreeEnergy_def, betheFreeEnergy_def]
  have hlog : ∀ x : Ω, b x * Real.log (b x / factorizedDist projF f x) =
      (∑ a : F, b x * Real.log (b_a a (projF a x))) -
        (∑ a : F, b x * Real.log (f a (projF a x))) +
        (∑ i : V, (1 - ((G.varNbrs i).card : ℝ)) * (b x * Real.log (b_v i (projV i x)))) := by
    intro x
    have hprodF : 0 < ∏ a : F, b_a a (projF a x) := Finset.prod_pos fun a _ ↦ hbF a (projF a x)
    have hprodV : 0 < ∏ i : V, (b_v i (projV i x)) ^ (((G.varNbrs i).card : ℝ) - 1) :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hbV i (projV i x)) _
    have hbx : 0 < b x := by rw [hbethe x, betheApproxDist_def]; exact div_pos hprodF hprodV
    have hlog_b : Real.log (b x) = (∑ a : F, Real.log (b_a a (projF a x))) -
        ∑ i : V, (((G.varNbrs i).card : ℝ) - 1) * Real.log (b_v i (projV i x)) := by
      rw [hbethe x, betheApproxDist_def, Real.log_div hprodF.ne' hprodV.ne',
        Real.log_prod fun a _ ↦ (hbF a (projF a x)).ne',
        Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (hbV i (projV i x)) _).ne']
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Real.log_rpow (hbV i (projV i x)) _
    have hlog_f : Real.log (factorizedDist projF f x) = ∑ a : F, Real.log (f a (projF a x)) := by
      rw [factorizedDist_apply]; exact Real.log_prod fun a _ ↦ (hf a (projF a x)).ne'
    rw [Real.log_div hbx.ne' (factorizedDist_pos projF f hf x).ne', hlog_b, hlog_f]
    simp only [mul_sub, Finset.mul_sum]
    have hneg :
        - (∑ i : V, b x * ((((G.varNbrs i).card : ℝ) - 1) * Real.log (b_v i (projV i x)))) =
          ∑ i : V, (1 - ((G.varNbrs i).card : ℝ)) * (b x * Real.log (b_v i (projV i x))) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  simp_rw [hlog, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ x : Ω, ∑ a : F, b x * Real.log (b_a a (projF a x))) =
      ∑ a : F, ∑ x_a : ΩF a, b_a a x_a * Real.log (b_a a x_a) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ hmargF a fun x_a ↦ Real.log (b_a a x_a)
  have h2 : (∑ x : Ω, ∑ a : F, b x * Real.log (f a (projF a x))) =
      ∑ a : F, ∑ x_a : ΩF a, b_a a x_a * Real.log (f a x_a) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ hmargF a fun x_a ↦ Real.log (f a x_a)
  have h3 : (∑ x : Ω, ∑ i : V, (1 - ((G.varNbrs i).card : ℝ)) *
      (b x * Real.log (b_v i (projV i x)))) =
      ∑ i : V, (1 - ((G.varNbrs i).card : ℝ)) *
        ∑ x_i : ΩV i, b_v i x_i * Real.log (b_v i x_i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.mul_sum, hmargV i fun x_i ↦ Real.log (b_v i x_i)]
  rw [h1, h2, h3]; ring

/-! ### Lagrangian Update-Splitting & Generalized Calculus Helpers -/

/-- Split a double sum over `Function.update` at a single coordinate `(a₀, y₀)`. -/
theorem sum_pi_update {A : Type*} [Fintype A] [DecidableEq A]
    {ΩA : A → Type*} [∀ a, Fintype (ΩA a)] [∀ a, DecidableEq (ΩA a)]
    (φ : (a : A) → ΩA a → ℝ → ℝ) (b : (a : A) → ΩA a → ℝ) (a₀ : A) (y₀ : ΩA a₀) (u : ℝ) :
    (∑ a : A, ∑ x_a : ΩA a,
      φ a x_a (Function.update b a₀ (Function.update (b a₀) y₀ u) a x_a)) =
      φ a₀ y₀ u + ((∑ x_a ∈ Finset.univ.erase y₀, φ a₀ x_a (b a₀ x_a)) +
        ∑ a ∈ Finset.univ.erase a₀, ∑ x_a : ΩA a, φ a x_a (b a x_a)) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀), Function.update_self,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₀), Function.update_self]
  have h1 : (∑ x_a ∈ Finset.univ.erase y₀,
      φ a₀ x_a (Function.update (b a₀) y₀ u x_a)) =
      ∑ x_a ∈ Finset.univ.erase y₀, φ a₀ x_a (b a₀ x_a) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  have h2 : (∑ a ∈ Finset.univ.erase a₀, ∑ x_a : ΩA a,
      φ a x_a (Function.update b a₀ (Function.update (b a₀) y₀ u) a x_a)) =
      ∑ a ∈ Finset.univ.erase a₀, ∑ x_a : ΩA a, φ a x_a (b a x_a) :=
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun x _ ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  rw [h1, h2, add_assoc]

section LagrangianCore

variable {V F : Type*} [Fintype V] [Fintype F]
  (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
  [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)] [∀ i, DecidableEq (ΩV i)]
  (π : (a : F) → (i : V) → ΩF a → ΩV i) (f : (a : F) → ΩF a → ℝ)
  (cF : F → ℝ) (cV : V → ℝ) (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ)
  (βV : V → ℝ) (βF : F → ℝ) (βFV : (a : F) → (i : V) → ΩV i → ℝ)

/-- Reindex marginal-consistency Lagrange multiplier terms into variable and factor sums. -/
theorem sum_marg_eq_sum_factor :
    (∑ i : V, ∑ a ∈ G.varNbrs i, ∑ x_i : ΩV i,
      βFV a i x_i * (b_v i x_i - ∑ x_a : ΩF a with π a i x_a = x_i, b_a a x_a)) =
      (∑ i : V, ∑ x_i : ΩV i, (∑ a ∈ G.varNbrs i, βFV a i x_i) * b_v i x_i) -
        ∑ a : F, ∑ x_a : ΩF a, (∑ i ∈ G.factorNbrs a, βFV a i (π a i x_a)) * b_a a x_a := by
  have hsub : ∀ i : V, ∀ a ∈ G.varNbrs i, ∀ x_i : ΩV i,
      βFV a i x_i * (b_v i x_i - ∑ x_a : ΩF a with π a i x_a = x_i, b_a a x_a) =
        βFV a i x_i * b_v i x_i -
          ∑ x_a : ΩF a with π a i x_a = x_i, βFV a i (π a i x_a) * b_a a x_a := fun i a _ x_i ↦ by
    rw [mul_sub, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun x_a hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; rw [hx]
  have hsplit :
      (∑ i : V, ∑ a ∈ G.varNbrs i, ∑ x_i : ΩV i,
        βFV a i x_i * (b_v i x_i - ∑ x_a : ΩF a with π a i x_a = x_i, b_a a x_a)) =
        (∑ i : V, ∑ a ∈ G.varNbrs i, ∑ x_i : ΩV i, βFV a i x_i * b_v i x_i) -
          ∑ i : V, ∑ a ∈ G.varNbrs i, ∑ x_i : ΩV i,
            ∑ x_a : ΩF a with π a i x_a = x_i, βFV a i (π a i x_a) * b_a a x_a := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a ha ↦
      Finset.sum_congr rfl fun x_i _ ↦ hsub i a ha x_i
  have hL : (∑ i : V, ∑ a ∈ G.varNbrs i, ∑ x_i : ΩV i, βFV a i x_i * b_v i x_i) =
      ∑ i : V, ∑ x_i : ΩV i, (∑ a ∈ G.varNbrs i, βFV a i x_i) * b_v i x_i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hR : (∑ i : V, ∑ a ∈ G.varNbrs i, ∑ x_i : ΩV i,
        ∑ x_a : ΩF a with π a i x_a = x_i, βFV a i (π a i x_a) * b_a a x_a) =
      ∑ a : F, ∑ x_a : ΩF a, (∑ i ∈ G.factorNbrs a, βFV a i (π a i x_a)) * b_a a x_a := by
    have hfib : (∑ i : V, ∑ a ∈ G.varNbrs i, ∑ x_i : ΩV i,
          ∑ x_a : ΩF a with π a i x_a = x_i, βFV a i (π a i x_a) * b_a a x_a) =
        ∑ i : V, ∑ a ∈ G.varNbrs i, ∑ x_a : ΩF a, βFV a i (π a i x_a) * b_a a x_a :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_fiberwise Finset.univ (π a i) _
    rw [hfib, ← sum_factorNbrs_eq_sum_varNbrs G]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hsplit, hL, hR]

/-- Generalized constrained Bethe Lagrangian parameterized by counting numbers `cF` and `cV`. -/
noncomputable def genLagrangian : ℝ :=
  - (∑ a : F, ∑ x_a : ΩF a, b_a a x_a * Real.log (f a x_a)) +
    (∑ a : F, cF a * ∑ x_a : ΩF a, b_a a x_a * Real.log (b_a a x_a)) +
    (∑ i : V, cV i * ∑ x_i : ΩV i, b_v i x_i * Real.log (b_v i x_i)) +
    (∑ i : V, βV i * ((∑ x_i : ΩV i, b_v i x_i) - 1)) +
    (∑ a : F, βF a * ((∑ x_a : ΩF a, b_a a x_a) - 1)) +
    (∑ i : V, ∑ a ∈ G.varNbrs i, ∑ x_i : ΩV i,
      βFV a i x_i * (b_v i x_i - ∑ x_a : ΩF a with π a i x_a = x_i, b_a a x_a))

theorem genLagrangian_def :
    genLagrangian G π f cF cV b_a b_v βV βF βFV =
      - (∑ a : F, ∑ x_a : ΩF a, b_a a x_a * Real.log (f a x_a)) +
        (∑ a : F, cF a * ∑ x_a : ΩF a, b_a a x_a * Real.log (b_a a x_a)) +
        (∑ i : V, cV i * ∑ x_i : ΩV i, b_v i x_i * Real.log (b_v i x_i)) +
        (∑ i : V, βV i * ((∑ x_i : ΩV i, b_v i x_i) - 1)) +
        (∑ a : F, βF a * ((∑ x_a : ΩF a, b_a a x_a) - 1)) +
        (∑ i : V, ∑ a ∈ G.varNbrs i, ∑ x_i : ΩV i,
          βFV a i x_i * (b_v i x_i - ∑ x_a : ΩF a with π a i x_a = x_i, b_a a x_a)) := by rfl

/-- Partial derivative of `genLagrangian` with respect to $b_a(\mathbf{x}_a)$. -/
theorem hasDerivAt_genLagrangian_factor [DecidableEq F] [∀ a, DecidableEq (ΩF a)]
    (a₀ : F) (y₀ : ΩF a₀) (hb : b_a a₀ y₀ ≠ 0) :
    HasDerivAt
      (fun u ↦ genLagrangian G π f cF cV
        (Function.update b_a a₀ (Function.update (b_a a₀) y₀ u)) b_v βV βF βFV)
      (- Real.log (f a₀ y₀) + cF a₀ * (Real.log (b_a a₀ y₀) + 1) + βF a₀ -
        ∑ i ∈ G.factorNbrs a₀, βFV a₀ i (π a₀ i y₀))
      (b_a a₀ y₀) := by
  let S := ∑ i ∈ G.factorNbrs a₀, βFV a₀ i (π a₀ i y₀)
  let φ : (a : F) → ΩF a → ℝ → ℝ := fun a x_a v ↦
    - v * Real.log (f a x_a) + cF a * (v * Real.log v) + βF a * v -
      (∑ i ∈ G.factorNbrs a, βFV a i (π a i x_a)) * v
  let C_v : ℝ :=
    (∑ i : V, cV i * ∑ x_i : ΩV i, b_v i x_i * Real.log (b_v i x_i)) +
      (∑ i : V, βV i * ((∑ x_i : ΩV i, b_v i x_i) - 1)) - (∑ a : F, βF a) +
      (∑ i : V, ∑ x_i : ΩV i, (∑ a ∈ G.varNbrs i, βFV a i x_i) * b_v i x_i)
  let R : ℝ := (∑ x_a ∈ Finset.univ.erase y₀, φ a₀ x_a (b_a a₀ x_a)) +
    ∑ a ∈ Finset.univ.erase a₀, ∑ x_a : ΩF a, φ a x_a (b_a a x_a)
  have heq :
      (fun u ↦ genLagrangian G π f cF cV
        (Function.update b_a a₀ (Function.update (b_a a₀) y₀ u)) b_v βV βF βFV) =
        fun u ↦ (- u * Real.log (f a₀ y₀) + cF a₀ * (u * Real.log u) + βF a₀ * u -
          S * u) + (R + C_v) := by
    funext u
    have hgrp : ∀ b' : (a : F) → ΩF a → ℝ,
        genLagrangian G π f cF cV b' b_v βV βF βFV =
          (∑ a : F, ∑ x_a : ΩF a, φ a x_a (b' a x_a)) + C_v := by
      intro b'; dsimp [genLagrangian, φ, C_v]
      rw [sum_marg_eq_sum_factor G π b' b_v βFV]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.mul_sum, mul_sub, mul_one, neg_mul]
      ring
    rw [hgrp, sum_pi_update φ b_a a₀ y₀ u]
    dsimp [S, φ, R]; ring
  rw [heq]
  have h1 : HasDerivAt (fun u : ℝ ↦ - u * Real.log (f a₀ y₀))
      (- Real.log (f a₀ y₀)) (b_a a₀ y₀) := by
    simpa [neg_mul] using (hasDerivAt_id (b_a a₀ y₀)).neg.mul_const (Real.log (f a₀ y₀))
  have h2 : HasDerivAt (fun u : ℝ ↦ cF a₀ * (u * Real.log u))
      (cF a₀ * (Real.log (b_a a₀ y₀) + 1)) (b_a a₀ y₀) :=
    (Real.hasDerivAt_mul_log hb).const_mul (cF a₀)
  have h3 : HasDerivAt (fun u : ℝ ↦ βF a₀ * u) (βF a₀) (b_a a₀ y₀) := by
    simpa using (hasDerivAt_id (b_a a₀ y₀)).const_mul (βF a₀)
  have h4 : HasDerivAt (fun u : ℝ ↦ S * u) S (b_a a₀ y₀) := by
    simpa using (hasDerivAt_id (b_a a₀ y₀)).const_mul S
  exact (((h1.add h2).add h3).sub h4).add_const (R + C_v)

/-- Partial derivative of `genLagrangian` with respect to $b_i(x_i)$. -/
theorem hasDerivAt_genLagrangian_var [DecidableEq V]
    (i₀ : V) (x₀ : ΩV i₀) (hb : b_v i₀ x₀ ≠ 0) :
    HasDerivAt
      (fun v ↦ genLagrangian G π f cF cV b_a
        (Function.update b_v i₀ (Function.update (b_v i₀) x₀ v)) βV βF βFV)
      (cV i₀ * (Real.log (b_v i₀ x₀) + 1) + βV i₀ + ∑ a ∈ G.varNbrs i₀, βFV a i₀ x₀)
      (b_v i₀ x₀) := by
  let S := ∑ a ∈ G.varNbrs i₀, βFV a i₀ x₀
  let ψ : (i : V) → ΩV i → ℝ → ℝ := fun i x_i w ↦
    cV i * (w * Real.log w) + βV i * w + (∑ a ∈ G.varNbrs i, βFV a i x_i) * w
  let C_f : ℝ :=
    - (∑ a : F, ∑ x_a : ΩF a, b_a a x_a * Real.log (f a x_a)) +
      (∑ a : F, cF a * ∑ x_a : ΩF a, b_a a x_a * Real.log (b_a a x_a)) +
      (∑ a : F, βF a * ((∑ x_a : ΩF a, b_a a x_a) - 1)) - (∑ i : V, βV i) -
      ∑ a : F, ∑ x_a : ΩF a, (∑ i ∈ G.factorNbrs a, βFV a i (π a i x_a)) * b_a a x_a
  let R : ℝ := (∑ x_i ∈ Finset.univ.erase x₀, ψ i₀ x_i (b_v i₀ x_i)) +
    ∑ i ∈ Finset.univ.erase i₀, ∑ x_i : ΩV i, ψ i x_i (b_v i x_i)
  have heq :
      (fun v ↦ genLagrangian G π f cF cV b_a
        (Function.update b_v i₀ (Function.update (b_v i₀) x₀ v)) βV βF βFV) =
        fun v ↦ (cV i₀ * (v * Real.log v) + βV i₀ * v + S * v) + (R + C_f) := by
    funext v
    have hgrp : ∀ b' : (i : V) → ΩV i → ℝ,
        genLagrangian G π f cF cV b_a b' βV βF βFV =
          (∑ i : V, ∑ x_i : ΩV i, ψ i x_i (b' i x_i)) + C_f := by
      intro b'; dsimp [genLagrangian, ψ, C_f]
      rw [sum_marg_eq_sum_factor G π b_a b' βFV]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_sub, mul_one]
      ring
    rw [hgrp, sum_pi_update ψ b_v i₀ x₀ v]
    dsimp [S, ψ, R]; ring
  rw [heq]
  have h1 : HasDerivAt (fun v : ℝ ↦ cV i₀ * (v * Real.log v))
      (cV i₀ * (Real.log (b_v i₀ x₀) + 1)) (b_v i₀ x₀) :=
    (Real.hasDerivAt_mul_log hb).const_mul (cV i₀)
  have h2 : HasDerivAt (fun v : ℝ ↦ βV i₀ * v) (βV i₀) (b_v i₀ x₀) := by
    simpa using (hasDerivAt_id (b_v i₀ x₀)).const_mul (βV i₀)
  have h3 : HasDerivAt (fun v : ℝ ↦ S * v) S (b_v i₀ x₀) := by
    simpa using (hasDerivAt_id (b_v i₀ x₀)).const_mul S
  exact ((h1.add h2).add h3).add_const (R + C_f)

/-! ### Section IV.A: Bethe Lagrangian, Stationary Points, Errata, and Standard BP -/

/-- Constrained Bethe Lagrangian $\mathcal{L}_B$ (Eq. (35)). -/
noncomputable def betheLagrangian : ℝ :=
  betheFreeEnergy G f b_a b_v +
    (∑ i : V, βV i * ((∑ x_i : ΩV i, b_v i x_i) - 1)) +
    (∑ a : F, βF a * ((∑ x_a : ΩF a, b_a a x_a) - 1)) +
    (∑ i : V, ∑ a ∈ G.varNbrs i, ∑ x_i : ΩV i,
      βFV a i x_i * (b_v i x_i - ∑ x_a : ΩF a with π a i x_a = x_i, b_a a x_a))

theorem betheLagrangian_def :
    betheLagrangian G π f b_a b_v βV βF βFV =
      betheFreeEnergy G f b_a b_v +
        (∑ i : V, βV i * ((∑ x_i : ΩV i, b_v i x_i) - 1)) +
        (∑ a : F, βF a * ((∑ x_a : ΩF a, b_a a x_a) - 1)) +
        (∑ i : V, ∑ a ∈ G.varNbrs i, ∑ x_i : ΩV i,
          βFV a i x_i * (b_v i x_i - ∑ x_a : ΩF a with π a i x_a = x_i, b_a a x_a)) := by rfl

private theorem betheLagrangian_eq_genLagrangian :
    betheLagrangian G π f b_a b_v βV βF βFV =
      genLagrangian G π f (fun _ ↦ 1) (fun i ↦ 1 - ((G.varNbrs i).card : ℝ))
        b_a b_v βV βF βFV := by
  rw [betheLagrangian_def, betheFreeEnergy_def, genLagrangian_def]; simp only [one_mul]

/-- Genuine partial derivative of `betheLagrangian` with respect to $b_a(\mathbf{x}_a)$. -/
theorem hasDerivAt_betheLagrangian_factor [DecidableEq F] [∀ a, DecidableEq (ΩF a)]
    (a₀ : F) (y₀ : ΩF a₀) (hb : b_a a₀ y₀ ≠ 0) :
    HasDerivAt
      (fun u ↦ betheLagrangian G π f
        (Function.update b_a a₀ (Function.update (b_a a₀) y₀ u)) b_v βV βF βFV)
      (- Real.log (f a₀ y₀) + (Real.log (b_a a₀ y₀) + 1) + βF a₀ -
        ∑ i ∈ G.factorNbrs a₀, βFV a₀ i (π a₀ i y₀))
      (b_a a₀ y₀) := by
  have heq :
      (fun u ↦ betheLagrangian G π f
        (Function.update b_a a₀ (Function.update (b_a a₀) y₀ u)) b_v βV βF βFV) =
        fun u ↦ genLagrangian G π f (fun _ ↦ 1) (fun i ↦ 1 - ((G.varNbrs i).card : ℝ))
          (Function.update b_a a₀ (Function.update (b_a a₀) y₀ u)) b_v βV βF βFV :=
    funext fun u ↦ betheLagrangian_eq_genLagrangian G π f _ b_v βV βF βFV
  rw [heq]
  simpa using hasDerivAt_genLagrangian_factor G π f (fun _ ↦ 1)
    (fun i ↦ 1 - ((G.varNbrs i).card : ℝ)) b_a b_v βV βF βFV a₀ y₀ hb

/-- Genuine partial derivative of `betheLagrangian` with respect to $b_i(x_i)$. -/
theorem hasDerivAt_betheLagrangian_var [DecidableEq V]
    (i₀ : V) (x₀ : ΩV i₀) (hb : b_v i₀ x₀ ≠ 0) :
    HasDerivAt
      (fun v ↦ betheLagrangian G π f b_a
        (Function.update b_v i₀ (Function.update (b_v i₀) x₀ v)) βV βF βFV)
      ((1 - ((G.varNbrs i₀).card : ℝ)) * (Real.log (b_v i₀ x₀) + 1) + βV i₀ +
        ∑ a ∈ G.varNbrs i₀, βFV a i₀ x₀)
      (b_v i₀ x₀) := by
  have heq :
      (fun v ↦ betheLagrangian G π f b_a
        (Function.update b_v i₀ (Function.update (b_v i₀) x₀ v)) βV βF βFV) =
        fun v ↦ genLagrangian G π f (fun _ ↦ 1) (fun i ↦ 1 - ((G.varNbrs i).card : ℝ))
          b_a (Function.update b_v i₀ (Function.update (b_v i₀) x₀ v)) βV βF βFV :=
    funext fun v ↦ betheLagrangian_eq_genLagrangian G π f b_a _ βV βF βFV
  rw [heq]
  exact hasDerivAt_genLagrangian_var G π f (fun _ ↦ 1)
    (fun i ↦ 1 - ((G.varNbrs i).card : ℝ)) b_a b_v βV βF βFV i₀ x₀ hb

/-- Sharp sign-corrected stationary equation for $b_a(\mathbf{x}_a)$. -/
theorem stationary_betheLagrangian_factor_iff [DecidableEq F] [∀ a, DecidableEq (ΩF a)]
    (a₀ : F) (y₀ : ΩF a₀) (hb : b_a a₀ y₀ ≠ 0) :
    deriv (fun u ↦ betheLagrangian G π f
      (Function.update b_a a₀ (Function.update (b_a a₀) y₀ u)) b_v βV βF βFV) (b_a a₀ y₀) = 0 ↔
      Real.log (b_a a₀ y₀) =
        Real.log (f a₀ y₀) - 1 - βF a₀ + ∑ i ∈ G.factorNbrs a₀, βFV a₀ i (π a₀ i y₀) := by
  rw [(hasDerivAt_betheLagrangian_factor G π f b_a b_v βV βF βFV a₀ y₀ hb).deriv]
  constructor <;> intro h <;> linarith

/-- Exponentiated factor stationary equation from `betheLagrangian`. -/
theorem stationary_betheLagrangian_factor_exp [DecidableEq F] [∀ a, DecidableEq (ΩF a)]
    (a₀ : F) (y₀ : ΩF a₀) (hb : 0 < b_a a₀ y₀) (hf : 0 < f a₀ y₀)
    (hstat : deriv (fun u ↦ betheLagrangian G π f
      (Function.update b_a a₀ (Function.update (b_a a₀) y₀ u)) b_v βV βF βFV) (b_a a₀ y₀) = 0) :
    b_a a₀ y₀ = Real.exp (- 1 - βF a₀) * f a₀ y₀ *
      ∏ i ∈ G.factorNbrs a₀, Real.exp (βFV a₀ i (π a₀ i y₀)) := by
  have hlog := (stationary_betheLagrangian_factor_iff G π f b_a b_v βV βF βFV a₀ y₀ hb.ne').mp hstat
  have hexp := congrArg Real.exp hlog
  rw [Real.exp_log hb] at hexp
  have hsplit : Real.log (f a₀ y₀) - 1 - βF a₀ + ∑ i ∈ G.factorNbrs a₀, βFV a₀ i (π a₀ i y₀) =
      (- 1 - βF a₀) + Real.log (f a₀ y₀) + ∑ i ∈ G.factorNbrs a₀, βFV a₀ i (π a₀ i y₀) := by ring
  rw [hsplit, Real.exp_add, Real.exp_add, Real.exp_log hf, Real.exp_sum] at hexp
  exact hexp

/-- Sharp sign-corrected stationary equation for $b_i(x_i)$. -/
theorem stationary_betheLagrangian_var_iff [DecidableEq V]
    (i₀ : V) (x₀ : ΩV i₀) (hb : b_v i₀ x₀ ≠ 0) :
    deriv (fun v ↦ betheLagrangian G π f b_a
      (Function.update b_v i₀ (Function.update (b_v i₀) x₀ v)) βV βF βFV) (b_v i₀ x₀) = 0 ↔
      (1 - ((G.varNbrs i₀).card : ℝ)) * Real.log (b_v i₀ x₀) =
        ((G.varNbrs i₀).card : ℝ) - 1 - βV i₀ - ∑ a ∈ G.varNbrs i₀, βFV a i₀ x₀ := by
  rw [(hasDerivAt_betheLagrangian_var G π f b_a b_v βV βF βFV i₀ x₀ hb).deriv]
  constructor <;> intro h <;> linarith

end LagrangianCore

/-- Counterexample showing Eq. (36) has the wrong sign on $\beta_a$ at a genuine
stationary point of `betheLagrangian` on the 4-cycle factor graph. -/
theorem paper_eq36_counterexample :
    let G := ProbabilityTheory.fourCycleFactorGraph
    let π : Fin 2 → Fin 2 → (Fin 2 × Fin 2) → Fin 2 :=
      fun _ i x_a ↦ if i = 0 then x_a.1 else x_a.2
    let f : Fin 2 → (Fin 2 × Fin 2) → ℝ := fun _ _ ↦ 1
    let b_a : Fin 2 → (Fin 2 × Fin 2) → ℝ := fun _ _ ↦ 1 / 4
    let b_v : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let βV : Fin 2 → ℝ := fun _ ↦ 1 - Real.log 2
    let βF : Fin 2 → ℝ := fun _ ↦ Real.log 4 - 1
    let βFV : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 0
    (∀ a, ∑ x_a : Fin 2 × Fin 2, b_a a x_a = 1) ∧ (∀ i, ∑ x_i : Fin 2, b_v i x_i = 1) ∧
      deriv (fun u ↦ betheLagrangian G π f
        (Function.update b_a 0 (Function.update (b_a 0) (0, 0) u)) b_v βV βF βFV)
        (b_a 0 (0, 0)) = 0 ∧
      Real.log (b_a 0 (0, 0)) ≠
        Real.log (f 0 (0, 0)) + (∑ i ∈ G.factorNbrs 0, βFV 0 i (π 0 i (0, 0))) + βF 0 - 1 := by
  dsimp only
  have hlog4 : Real.log (1 / 4 : ℝ) = - Real.log 4 := by rw [one_div, Real.log_inv]
  refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_, ?_⟩
  · rw [stationary_betheLagrangian_factor_iff ProbabilityTheory.fourCycleFactorGraph
      (fun _ i (x_a : Fin 2 × Fin 2) ↦ if i = 0 then x_a.1 else x_a.2)
      (fun _ (_ : Fin 2 × Fin 2) ↦ (1 : ℝ)) (fun _ (_ : Fin 2 × Fin 2) ↦ (1 / 4 : ℝ))
      (fun _ (_ : Fin 2) ↦ (1 / 2 : ℝ)) (fun _ ↦ 1 - Real.log 2) (fun _ ↦ Real.log 4 - 1)
      (fun _ _ _ ↦ 0) 0 (0, 0) (by norm_num)]
    simp only [Real.log_one, Finset.sum_const_zero, hlog4]
    ring
  · have hlt : Real.exp 1 < 4 := by
      have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
      norm_num at hb
      linarith [(abs_le.mp hb).2]
    have hlog4_gt : (1 : ℝ) < Real.log 4 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact hlt
    simp only [Real.log_one, Finset.sum_const_zero, hlog4]
    linarith

/-- Counterexample showing Eq. (37) fails to match the stationary derivative of
Eq. (35) and fails at a genuine stationary point on the 4-cycle factor graph. -/
theorem paper_eq37_counterexample :
    let G := ProbabilityTheory.fourCycleFactorGraph
    let π : Fin 2 → Fin 2 → (Fin 2 × Fin 2) → Fin 2 :=
      fun _ i x_a ↦ if i = 0 then x_a.1 else x_a.2
    let f : Fin 2 → (Fin 2 × Fin 2) → ℝ := fun _ _ ↦ 1
    let b_a : Fin 2 → (Fin 2 × Fin 2) → ℝ := fun _ _ ↦ 1 / 4
    let b_v : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let βF : Fin 2 → ℝ := fun _ ↦ 0
    let βFV : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 0
    (G.varNbrs 0).card = 2 ∧ (∀ i, ∑ x_i : Fin 2, b_v i x_i = 1) ∧
      HasDerivAt (fun v ↦ betheLagrangian G π f b_a
        (Function.update b_v 0 (Function.update (b_v 0) 0 v)) (fun _ ↦ 0) βF βFV)
        (Real.log 2 - 1) (1 / 2) ∧
      (((G.varNbrs 0).card : ℝ) - 1) * Real.log (b_v 0 0) -
          (1 - (0 : ℝ) + ∑ a ∈ G.varNbrs 0, βFV a 0 0) = - Real.log 2 - 1 ∧
      (deriv (fun v ↦ betheLagrangian G π f b_a
        (Function.update b_v 0 (Function.update (b_v 0) 0 v))
        (fun _ ↦ 1 - Real.log 2) βF βFV) (1 / 2) = 0 ∧
        (((G.varNbrs 0).card : ℝ) - 1) * Real.log (b_v 0 0) ≠
          1 - (1 - Real.log 2) + ∑ a ∈ G.varNbrs 0, βFV a 0 0) := by
  dsimp only
  have hcard : (ProbabilityTheory.fourCycleFactorGraph.varNbrs 0).card = 2 := by
    simp [ProbabilityTheory.fourCycleFactorGraph_varNbrs]
  have hlog2 : Real.log (1 / 2 : ℝ) = - Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hcard, fun _ ↦ by norm_num, ?_, ?_, ?_, ?_⟩
  · have hd := hasDerivAt_betheLagrangian_var ProbabilityTheory.fourCycleFactorGraph
      (fun _ i (x_a : Fin 2 × Fin 2) ↦ if i = 0 then x_a.1 else x_a.2)
      (fun _ (_ : Fin 2 × Fin 2) ↦ (1 : ℝ)) (fun _ (_ : Fin 2 × Fin 2) ↦ (1 / 4 : ℝ))
      (fun _ (_ : Fin 2) ↦ (1 / 2 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ _ ↦ 0) 0 0 (by norm_num)
    convert hd using 1
    simp only [hcard, hlog2, Finset.sum_const_zero]
    ring
  · simp only [hcard, hlog2, Finset.sum_const_zero]; ring
  · rw [stationary_betheLagrangian_var_iff ProbabilityTheory.fourCycleFactorGraph
      (fun _ i (x_a : Fin 2 × Fin 2) ↦ if i = 0 then x_a.1 else x_a.2)
      (fun _ (_ : Fin 2 × Fin 2) ↦ (1 : ℝ)) (fun _ (_ : Fin 2 × Fin 2) ↦ (1 / 4 : ℝ))
      (fun _ (_ : Fin 2) ↦ (1 / 2 : ℝ)) (fun _ ↦ 1 - Real.log 2) (fun _ ↦ 0)
      (fun _ _ _ ↦ 0) 0 0 (by norm_num)]
    simp only [hcard, hlog2, Finset.sum_const_zero]; ring
  · simp only [hcard, hlog2, Finset.sum_const_zero]; norm_num; linarith

/-- Leave-one-out double product identity:
$\prod_{a \in s} \prod_{a' \in s \setminus \{a\}} \mu(a') =
  \left(\prod_{a \in s} \mu(a)\right)^{|s| - 1}$. -/
theorem prod_prod_erase_eq_pow_card_sub_one {A : Type*} [DecidableEq A]
    (s : Finset A) (μ : A → ℝ) :
    (∏ a ∈ s, ∏ a' ∈ s.erase a, μ a') = (∏ a ∈ s, μ a) ^ (s.card - 1) := by
  have h1 : ∀ a ∈ s, (∏ a' ∈ s.erase a, μ a') = ∏ a' ∈ s, if a' ≠ a then μ a' else 1 :=
    fun a _ ↦ by rw [← Finset.prod_filter]; congr 1; ext a'; simp [Finset.mem_erase, and_comm]
  rw [Finset.prod_congr rfl h1, Finset.prod_comm]
  have h2 : ∀ a' ∈ s, (∏ a ∈ s, if a' ≠ a then μ a' else 1) = (μ a') ^ (s.card - 1) :=
    fun a' ha' ↦ by
      have hfilt : (∏ a ∈ s, if a' ≠ a then μ a' else 1) = ∏ a ∈ s.erase a', μ a' := by
        rw [← Finset.prod_filter]; congr 1; ext a; simp [Finset.mem_erase, ne_comm, and_comm]
      rw [hfilt, Finset.prod_const, Finset.card_erase_of_mem ha']
  rw [Finset.prod_congr rfl h2, Finset.prod_pow]

/-- Derivation of standard BP belief equations (Eqs. (38)–(39)) and message update rules
(Eqs. (40)–(42)) from vanishing partial derivatives of `betheLagrangian`. -/
theorem standardBP_belief_and_message_updates
    {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ a, DecidableEq (ΩF a)]
    [∀ i, Fintype (ΩV i)] [∀ i, DecidableEq (ΩV i)]
    (π : (a : F) → (i : V) → ΩF a → ΩV i) (f : (a : F) → ΩF a → ℝ)
    (b_a : (a : F) → ΩF a → ℝ) (b_v : (i : V) → ΩV i → ℝ)
    (βV : V → ℝ) (βF : F → ℝ) (βFV : (a : F) → (i : V) → ΩV i → ℝ)
    (μFtoV : (a : F) → (i : V) → ΩV i → ℝ)
    (hf : ∀ a x_a, 0 < f a x_a) (hbF : ∀ a x_a, 0 < b_a a x_a)
    (hbV : ∀ i x_i, 0 < b_v i x_i) (hμ : ∀ a i x_i, 0 < μFtoV a i x_i)
    (hstatF : ∀ a y₀, deriv (fun u ↦ betheLagrangian G π f
      (Function.update b_a a (Function.update (b_a a) y₀ u)) b_v βV βF βFV) (b_a a y₀) = 0)
    (hstatV : ∀ i x₀, deriv (fun v ↦ betheLagrangian G π f b_a
      (Function.update b_v i (Function.update (b_v i) x₀ v)) βV βF βFV) (b_v i x₀) = 0)
    (hmarg : ∀ a, ∀ i ∈ G.factorNbrs a, ∀ x_i : ΩV i,
      b_v i x_i = ∑ x_a : ΩF a with π a i x_a = x_i, b_a a x_a)
    (hparam : ∀ i, ∀ a ∈ G.varNbrs i, ∀ x_i : ΩV i,
      Real.exp (βFV a i x_i) = ∏ a' ∈ (G.varNbrs i).erase a, μFtoV a' i x_i)
    (hdeg : ∀ i : V, 2 ≤ (G.varNbrs i).card) :
    (∀ a y₀, b_a a y₀ = Real.exp (- 1 - βF a) * f a y₀ *
      ∏ i' ∈ G.factorNbrs a, ∏ a' ∈ (G.varNbrs i').erase a, μFtoV a' i' (π a i' y₀)) ∧
    (∀ i x₀, b_v i x₀ = Real.exp ((1 - ((G.varNbrs i).card : ℝ) + βV i) /
      (((G.varNbrs i).card : ℝ) - 1)) * ∏ a' ∈ G.varNbrs i, μFtoV a' i x₀) ∧
    (∀ i, ∀ a ∈ G.varNbrs i, ∀ x₀ : ΩV i,
      μFtoV a i x₀ =
        (Real.exp (- 1 - βF a) / Real.exp ((1 - ((G.varNbrs i).card : ℝ) + βV i) /
          (((G.varNbrs i).card : ℝ) - 1))) *
          ∑ x_a : ΩF a with π a i x_a = x₀, f a x_a *
            ∏ i' ∈ (G.factorNbrs a).erase i,
              ∏ a' ∈ (G.varNbrs i').erase a, μFtoV a' i' (π a i' x_a)) ∧
    (∀ i, ∀ a ∈ G.varNbrs i, ∀ x₀ : ΩV i,
      b_v i x₀ / μFtoV a i x₀ = Real.exp ((1 - ((G.varNbrs i).card : ℝ) + βV i) /
        (((G.varNbrs i).card : ℝ) - 1)) * ∏ a' ∈ (G.varNbrs i).erase a, μFtoV a' i x₀) := by
  have hbeliefF : ∀ a y₀, b_a a y₀ = Real.exp (- 1 - βF a) * f a y₀ *
      ∏ i' ∈ G.factorNbrs a, ∏ a' ∈ (G.varNbrs i').erase a, μFtoV a' i' (π a i' y₀) := by
    intro a y₀
    rw [stationary_betheLagrangian_factor_exp G π f b_a b_v βV βF βFV a y₀
      (hbF a y₀) (hf a y₀) (hstatF a y₀)]
    congr 1
    exact Finset.prod_congr rfl fun i' hi' ↦ hparam i' a ((G.mem_factorNbrs_iff i' a).mp hi') _
  have hbeliefV : ∀ i x₀, b_v i x₀ =
      Real.exp ((1 - ((G.varNbrs i).card : ℝ) + βV i) / (((G.varNbrs i).card : ℝ) - 1)) *
        ∏ a' ∈ G.varNbrs i, μFtoV a' i x₀ := by
    intro i x₀
    have hd2 := hdeg i
    have hd1 : 1 ≤ (G.varNbrs i).card := le_trans (by omega) hd2
    have hdm1_ne : (G.varNbrs i).card - 1 ≠ 0 := by omega
    have hcast : (((G.varNbrs i).card - 1 : ℕ) : ℝ) = ((G.varNbrs i).card : ℝ) - 1 := by
      rw [Nat.cast_sub hd1, Nat.cast_one]
    have hlog := (stationary_betheLagrangian_var_iff G π f b_a b_v βV βF βFV i x₀
      (hbV i x₀).ne').mp (hstatV i x₀)
    have hlog_pow : Real.log ((b_v i x₀) ^ ((G.varNbrs i).card - 1)) =
        (1 - ((G.varNbrs i).card : ℝ) + βV i) + ∑ a ∈ G.varNbrs i, βFV a i x₀ := by
      rw [Real.log_pow, hcast]; linarith
    have hexp := congrArg Real.exp hlog_pow
    rw [Real.exp_log (pow_pos (hbV i x₀) _), Real.exp_add, Real.exp_sum] at hexp
    have hprod_eq : (∏ a ∈ G.varNbrs i, Real.exp (βFV a i x₀)) =
        (∏ a' ∈ G.varNbrs i, μFtoV a' i x₀) ^ ((G.varNbrs i).card - 1) := by
      rw [Finset.prod_congr rfl fun a ha ↦ hparam i a ha x₀,
        prod_prod_erase_eq_pow_card_sub_one (G.varNbrs i) (fun a' ↦ μFtoV a' i x₀)]
    let C := Real.exp ((1 - ((G.varNbrs i).card : ℝ) + βV i) / (((G.varNbrs i).card : ℝ) - 1))
    have hC_pow : C ^ ((G.varNbrs i).card - 1) =
        Real.exp (1 - ((G.varNbrs i).card : ℝ) + βV i) := by
      dsimp [C]; rw [← Real.exp_nat_mul, hcast, mul_div_cancel₀ _ (by rw [← hcast]; positivity)]
    have hpow : (b_v i x₀) ^ ((G.varNbrs i).card - 1) =
        (C * ∏ a' ∈ G.varNbrs i, μFtoV a' i x₀) ^ ((G.varNbrs i).card - 1) := by
      rw [mul_pow, hC_pow, hexp, hprod_eq]
    have hprod_pos : 0 < C * ∏ a' ∈ G.varNbrs i, μFtoV a' i x₀ :=
      mul_pos (Real.exp_pos _) (Finset.prod_pos fun a' _ ↦ hμ a' i x₀)
    exact (pow_left_inj₀ (hbV i x₀).le hprod_pos.le hdm1_ne).mp hpow
  refine ⟨hbeliefF, hbeliefV, ?_, ?_⟩
  · intro i a ha x₀
    let C := Real.exp ((1 - ((G.varNbrs i).card : ℝ) + βV i) / (((G.varNbrs i).card : ℝ) - 1))
    have hi : i ∈ G.factorNbrs a := (G.mem_factorNbrs_iff i a).mpr ha
    let P_i : ℝ := ∏ a' ∈ (G.varNbrs i).erase a, μFtoV a' i x₀
    have hP_pos : 0 < P_i := Finset.prod_pos fun a' _ ↦ hμ a' i x₀
    have hbv_eq : b_v i x₀ = C * μFtoV a i x₀ * P_i := by
      rw [hbeliefV i x₀, ← Finset.mul_prod_erase (G.varNbrs i) (fun a' ↦ μFtoV a' i x₀) ha]
      dsimp [C, P_i]; ring
    have hsum_eq : (∑ x_a : ΩF a with π a i x_a = x₀, b_a a x_a) =
        Real.exp (- 1 - βF a) * P_i * ∑ x_a : ΩF a with π a i x_a = x₀, f a x_a *
          ∏ i' ∈ (G.factorNbrs a).erase i,
            ∏ a' ∈ (G.varNbrs i').erase a, μFtoV a' i' (π a i' x_a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x_a hx_a ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx_a
      rw [hbeliefF a x_a, ← Finset.mul_prod_erase (G.factorNbrs a)
        (fun i' ↦ ∏ a' ∈ (G.varNbrs i').erase a, μFtoV a' i' (π a i' x_a)) hi, hx_a]
      dsimp [P_i]; ring
    have hbal := (hmarg a i hi x₀).trans hsum_eq
    rw [hbv_eq] at hbal
    have hcancel : C * μFtoV a i x₀ = Real.exp (- 1 - βF a) *
        ∑ x_a : ΩF a with π a i x_a = x₀, f a x_a *
          ∏ i' ∈ (G.factorNbrs a).erase i,
            ∏ a' ∈ (G.varNbrs i').erase a, μFtoV a' i' (π a i' x_a) :=
      mul_right_cancel₀ hP_pos.ne' (by linarith)
    have hdiv := congrArg (· / C) hcancel
    rwa [mul_div_cancel_left₀ _ (Real.exp_pos _).ne', mul_div_right_comm] at hdiv
  · intro i a ha x₀
    rw [hbeliefV i x₀, ← Finset.mul_prod_erase (G.varNbrs i) (fun a' ↦ μFtoV a' i x₀) ha]
    have hμ_ne : μFtoV a i x₀ ≠ 0 := (hμ a i x₀).ne'
    field_simp [hμ_ne]

end Papers.arxiv_1710_08590
