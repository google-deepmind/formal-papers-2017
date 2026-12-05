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
public import Papers.arxiv_1710_08590.ConvexBethe

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Pairwise Entropy Decomposition and Hessian Analysis (`arXiv:1710.08590v1`)

This module formalizes the entropy decomposition, relative-entropy
(`InformationTheory.discreteKLDiv`) bridge, second partial derivatives, directional second
derivatives, and positive semidefinite Hessian sum-of-squares identity used in the proof of
Proposition 1 (Section IV.B, Eqs. (51)–(57)) of `arXiv:1710.08590v1` over
`ProbabilityTheory.FactorGraph` under standard Lean axioms.

## Main declarations

* `pairwiseEntropyDiff`, `marginalPairwiseEntropyDiff`, `convexEntropyPart`,
  `modifiedBetheFreeEnergy_eq_linear_add_convexEntropyPart`, `pairwiseEntropyDiff_eq_marginal_sum`,
  `pairwiseEntropyDiff_eq_marginalPairwiseEntropyDiff`:
  entropy decomposition for Proposition 1 over `ProbabilityTheory.FactorGraph`.
* `marginalPairwiseEntropyDiff_eq_discreteKLDiv`, `pairwiseEntropyDiff_eq_discreteKLDiv`:
  exact bridge identifying `marginalPairwiseEntropyDiff` and `pairwiseEntropyDiff` with
  `InformationTheory.discreteKLDiv`.
* `deriv2_relEntropy_ba`, `deriv2_relEntropy_bi`, `deriv_mixed_relEntropy`,
  `deriv2_pairwiseEntropyDiff_ba`, `deriv2_marginalPairwiseEntropyDiff_ba`,
  `deriv2_marginalPairwiseEntropyDiff_bi`, `deriv_mixed_marginalPairwiseEntropyDiff`,
  `deriv2_marginalPairwiseEntropyDiff_dir`, `deriv2_pairwiseEntropyDiff_dir`,
  `pairwiseEntropyDiff_hessian_sos`, `deriv2_pairwiseEntropyDiff_prod_eq_hessian_sos`:
  genuine second partial derivatives, directional second derivatives, and PSD Hessian form.

## Source notes and printed typos

* `MIMO-SCMA_wu.tex:411` (Eq. (51)): prints $H_a(b) - H_b(b)$ in place of $H_a(b) - H_i(b)$ (the
  index is written $H_i(b)$ four lines later in the same proof, `MIMO-SCMA_wu.tex:415`); formalized
  with `varEntropy (bI i) - factorEntropy (bA a)` in `convexEntropyPart` and
  `modifiedBetheFreeEnergy_eq_linear_add_convexEntropyPart`.
* `MIMO-SCMA_wu.tex:426` (Eq. (55)): prints $-b_a(x_i) / b_i(x_i)^2$ instead of
  $+b_a(x_i) / b_i(x_i)^2$; the true derivative is proved in `deriv2_relEntropy_bi` and
  `deriv2_marginalPairwiseEntropyDiff_bi` (and the wrong sign is refuted in `ConvexBetheProp1`).
* `MIMO-SCMA_wu.tex:437–438` (Eq. (57)): prints $\tilde{b}_i(x_i)$ in the denominator of the cross
  term instead of $b_i(x_i)$, and $\tilde{b}_a$ instead of $b_a$ in the third term and outside the
  square; our exact Hessian identities `pairwiseEntropyDiff_hessian_sos` and
  `deriv2_pairwiseEntropyDiff_prod_eq_hessian_sos` prove the corrected formula.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1710_08590

open ProbabilityTheory (FactorGraph)

/-! ### Section IV.B: Entropy Decomposition and `discreteKLDiv` Bridge -/

/-- Pairwise entropy difference functional
$F_{ai}(b_a, b_i) = H_i(b_i) - H_a(b_a) =
  \sum_{\mathbf{x}_a} b_a(\mathbf{x}_a) \ln b_a(\mathbf{x}_a) -
  \sum_{x_i} b_i(x_i) \ln b_i(x_i)$. -/
noncomputable def pairwiseEntropyDiff {Ω_a Ω_i : Type*} [Fintype Ω_a] [Fintype Ω_i]
    (b_a : Ω_a → ℝ) (b_i : Ω_i → ℝ) : ℝ :=
  varEntropy b_i - factorEntropy b_a

theorem pairwiseEntropyDiff_def {Ω_a Ω_i : Type*} [Fintype Ω_a] [Fintype Ω_i]
    (b_a : Ω_a → ℝ) (b_i : Ω_i → ℝ) :
    pairwiseEntropyDiff b_a b_i = varEntropy b_i - factorEntropy b_a := by rfl

theorem pairwiseEntropyDiff_eq_sum_sub_sum {Ω_a Ω_i : Type*} [Fintype Ω_a] [Fintype Ω_i]
    (b_a : Ω_a → ℝ) (b_i : Ω_i → ℝ) :
    pairwiseEntropyDiff b_a b_i =
      (∑ x_a : Ω_a, b_a x_a * Real.log (b_a x_a)) -
        (∑ x_i : Ω_i, b_i x_i * Real.log (b_i x_i)) := by
  rw [pairwiseEntropyDiff_def, varEntropy_def, factorEntropy_def]
  ring

/-- Marginal-coupled relative-entropy form of $F_{ai}$ (Eq. (53)):
$\sum_{\mathbf{x}_a} (b_a(\mathbf{x}_a) \ln b_a(\mathbf{x}_a) -
  b_a(\mathbf{x}_a) \ln b_i(\pi(\mathbf{x}_a)))$. -/
noncomputable def marginalPairwiseEntropyDiff {Ω_a Ω_i : Type*} [Fintype Ω_a]
    (π : Ω_a → Ω_i) (b_a : Ω_a → ℝ) (b_i : Ω_i → ℝ) : ℝ :=
  ∑ x_a : Ω_a, (b_a x_a * Real.log (b_a x_a) - b_a x_a * Real.log (b_i (π x_a)))

theorem marginalPairwiseEntropyDiff_def {Ω_a Ω_i : Type*} [Fintype Ω_a]
    (π : Ω_a → Ω_i) (b_a : Ω_a → ℝ) (b_i : Ω_i → ℝ) :
    marginalPairwiseEntropyDiff π b_a b_i =
      ∑ x_a : Ω_a, (b_a x_a * Real.log (b_a x_a) - b_a x_a * Real.log (b_i (π x_a))) := by
  rfl

/-- The entropy part $F_{\mathrm{conv}}(b)$ of the decomposed modified Bethe free energy:
$$F_{\mathrm{conv}}(b) = -\sum_a c_{aa} H_a(b_a) - \sum_i c_{ii} H_i(b_i)
  + \sum_a \sum_{i \in \mathcal{N}(a)} c_{ia} F_{ai}(b_a, b_i).$$
This matches `MIMO-SCMA_wu.tex:415` (and fixes the printed typo $H_a(b) - H_b(b)$ for
$H_a(b) - H_i(b)$ in `MIMO-SCMA_wu.tex:411`). -/
noncomputable def convexEntropyPart {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)]
    (cAA : F → ℝ) (cII : V → ℝ) (cIA : V → F → ℝ)
    (bA : (a : F) → ΩF a → ℝ) (bI : (i : V) → ΩV i → ℝ) : ℝ :=
  - (∑ a : F, cAA a * factorEntropy (bA a)) -
    (∑ i : V, cII i * varEntropy (bI i)) +
    (∑ a : F, ∑ i ∈ G.factorNbrs a, cIA i a * pairwiseEntropyDiff (bA a) (bI i))

theorem convexEntropyPart_def {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)]
    (cAA : F → ℝ) (cII : V → ℝ) (cIA : V → F → ℝ)
    (bA : (a : F) → ΩF a → ℝ) (bI : (i : V) → ΩV i → ℝ) :
    convexEntropyPart G cAA cII cIA bA bI =
      - (∑ a : F, cAA a * factorEntropy (bA a)) -
        (∑ i : V, cII i * varEntropy (bI i)) +
        (∑ a : F, ∑ i ∈ G.factorNbrs a, cIA i a * pairwiseEntropyDiff (bA a) (bI i)) := by
  rfl

/-- Decomposition of the modified Bethe free energy (Eq. (51)) when the counting numbers satisfy
$c_a = c_{aa} + \sum_{i \in \mathcal{N}(a)} c_{ia}$ and
$c_i = c_{ii} - \sum_{a \in \mathcal{N}(i)} c_{ia}$ (correcting the printed typo $H_b(b)$ for
$H_i(b)$ at `MIMO-SCMA_wu.tex:411`). -/
theorem modifiedBetheFreeEnergy_eq_linear_add_convexEntropyPart
    {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)]
    (f : (a : F) → ΩF a → ℝ)
    (cF : F → ℝ) (cV : V → ℝ)
    (cAA : F → ℝ) (cII : V → ℝ) (cIA : V → F → ℝ)
    (hcF : ∀ a : F, cF a = cAA a + ∑ i ∈ G.factorNbrs a, cIA i a)
    (hcV : ∀ i : V, cV i = cII i - ∑ a ∈ G.varNbrs i, cIA i a)
    (bA : (a : F) → ΩF a → ℝ) (bI : (i : V) → ΩV i → ℝ) :
    modifiedBetheFreeEnergy f cF cV bA bI =
      - (∑ a : F, ∑ x_a : ΩF a, bA a x_a * Real.log (f a x_a)) +
        convexEntropyPart G cAA cII cIA bA bI := by
  rw [modifiedBetheFreeEnergy_def, convexEntropyPart_def]
  simp_rw [pairwiseEntropyDiff_def]
  have hsumF :
      (∑ a : F, cF a * factorEntropy (bA a)) =
        (∑ a : F, cAA a * factorEntropy (bA a)) +
          ∑ a : F, ∑ i ∈ G.factorNbrs a, cIA i a * factorEntropy (bA a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hcF a, add_mul, Finset.sum_mul]
  have hsumV :
      (∑ i : V, cV i * varEntropy (bI i)) =
        (∑ i : V, cII i * varEntropy (bI i)) -
          ∑ a : F, ∑ i ∈ G.factorNbrs a, cIA i a * varEntropy (bI i) := by
    have hswap := sum_factorNbrs_eq_sum_varNbrs G (fun a i ↦ cIA i a * varEntropy (bI i))
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcV i, sub_mul, Finset.sum_mul]
  have hpair :
      (∑ a : F, ∑ i ∈ G.factorNbrs a, cIA i a * (varEntropy (bI i) - factorEntropy (bA a))) =
        (∑ a : F, ∑ i ∈ G.factorNbrs a, cIA i a * varEntropy (bI i)) -
          ∑ a : F, ∑ i ∈ G.factorNbrs a, cIA i a * factorEntropy (bA a) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsumF, hsumV, hpair]
  ring

/-- Under the marginalization constraint $b_i(x_i) = \sum_{\mathbf{x}_a : \pi(\mathbf{x}_a) = x_i}
b_a(\mathbf{x}_a)$, `pairwiseEntropyDiff` equals the relative-entropy sum
`marginalPairwiseEntropyDiff`. -/
theorem pairwiseEntropyDiff_eq_marginal_sum {Ω_a Ω_i : Type*} [Fintype Ω_a] [Fintype Ω_i]
    [DecidableEq Ω_i] (π : Ω_a → Ω_i) (b_a : Ω_a → ℝ) (b_i : Ω_i → ℝ)
    (hmarg : ∀ x_i : Ω_i, b_i x_i = ∑ x_a : Ω_a with π x_a = x_i, b_a x_a) :
    pairwiseEntropyDiff b_a b_i =
      ∑ x_a : Ω_a, (b_a x_a * Real.log (b_a x_a) - b_a x_a * Real.log (b_i (π x_a))) := by
  rw [pairwiseEntropyDiff_eq_sum_sub_sum, Finset.sum_sub_distrib]
  congr 1
  have h1 : (∑ x_i : Ω_i, b_i x_i * Real.log (b_i x_i)) =
      ∑ x_i : Ω_i, ∑ x_a : Ω_a with π x_a = x_i, b_a x_a * Real.log (b_i (π x_a)) := by
    refine Finset.sum_congr rfl fun x_i _ ↦ ?_
    nth_rw 1 [hmarg x_i]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x_a hx_a ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx_a
    rw [hx_a]
  rw [h1]
  exact Finset.sum_fiberwise Finset.univ π (fun x_a ↦ b_a x_a * Real.log (b_i (π x_a)))

theorem pairwiseEntropyDiff_eq_marginalPairwiseEntropyDiff {Ω_a Ω_i : Type*}
    [Fintype Ω_a] [Fintype Ω_i] [DecidableEq Ω_i]
    (π : Ω_a → Ω_i) (b_a : Ω_a → ℝ) (b_i : Ω_i → ℝ)
    (hmarg : ∀ x_i : Ω_i, b_i x_i = ∑ x_a : Ω_a with π x_a = x_i, b_a x_a) :
    pairwiseEntropyDiff b_a b_i = marginalPairwiseEntropyDiff π b_a b_i :=
  pairwiseEntropyDiff_eq_marginal_sum π b_a b_i hmarg

/-- Exact bridge between `marginalPairwiseEntropyDiff` and `InformationTheory.discreteKLDiv`:
for nonzero marginal beliefs $b_i(x_i) \neq 0$,
$F_{ai}(b_a, b_i) = D_{\mathrm{KL}}(b_a \,\|\, b_i \circ \pi)$. -/
theorem marginalPairwiseEntropyDiff_eq_discreteKLDiv {Ω_a Ω_i : Type*} [Fintype Ω_a]
    (π : Ω_a → Ω_i) (b_a : Ω_a → ℝ) (b_i : Ω_i → ℝ)
    (hbi : ∀ x_i, b_i x_i ≠ 0) :
    marginalPairwiseEntropyDiff π b_a b_i =
      InformationTheory.discreteKLDiv b_a (fun x_a ↦ b_i (π x_a)) := by
  rw [marginalPairwiseEntropyDiff_def, InformationTheory.discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun x_a _ ↦ ?_
  by_cases h0 : b_a x_a = 0
  · simp [h0]
  · rw [Real.log_div h0 (hbi (π x_a)), mul_sub]

/-- Under marginal consistency and $b_i(x_i) \neq 0$, `pairwiseEntropyDiff` equals
`InformationTheory.discreteKLDiv b_a (fun x_a ↦ b_i (π x_a))`. -/
theorem pairwiseEntropyDiff_eq_discreteKLDiv {Ω_a Ω_i : Type*} [Fintype Ω_a] [Fintype Ω_i]
    [DecidableEq Ω_i] (π : Ω_a → Ω_i) (b_a : Ω_a → ℝ) (b_i : Ω_i → ℝ)
    (hbi : ∀ x_i, b_i x_i ≠ 0)
    (hmarg : ∀ x_i : Ω_i, b_i x_i = ∑ x_a : Ω_a with π x_a = x_i, b_a x_a) :
    pairwiseEntropyDiff b_a b_i =
      InformationTheory.discreteKLDiv b_a (fun x_a ↦ b_i (π x_a)) := by
  rw [pairwiseEntropyDiff_eq_marginalPairwiseEntropyDiff π b_a b_i hmarg,
    marginalPairwiseEntropyDiff_eq_discreteKLDiv π b_a b_i hbi]

/-! ### Second Partial Derivatives, Directional Hessian, and SOS Identity -/

/-- Second partial derivative of $b_a \ln b_a - b_a \ln b_i$ w.r.t. $b_a$ at $b_a \neq 0$:
$\frac{\partial^2 F_{ai}}{\partial b_a(\mathbf{x}_a)^2} = \frac{1}{b_a(\mathbf{x}_a)}$
(Eq. (54)). -/
theorem deriv2_relEntropy_ba {u b_i : ℝ} (hu : u ≠ 0) :
    deriv^[2] (fun b_a : ℝ ↦ b_a * Real.log b_a - b_a * Real.log b_i) u = 1 / u := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  have h1 : deriv (fun b_a : ℝ ↦ b_a * Real.log b_a - b_a * Real.log b_i) =ᶠ[nhds u]
      fun b_a : ℝ ↦ Real.log b_a + 1 - Real.log b_i := by
    filter_upwards [eventually_ne_nhds hu] with y hy
    have hd1 : HasDerivAt (fun b_a : ℝ ↦ b_a * Real.log b_a) (Real.log y + 1) y :=
      Real.hasDerivAt_mul_log hy
    have hd2 : HasDerivAt (fun b_a : ℝ ↦ b_a * Real.log b_i) (Real.log b_i) y := by
      simpa using (hasDerivAt_id y).mul_const (Real.log b_i)
    exact (hd1.sub hd2).deriv
  rw [h1.deriv_eq, one_div]
  have hd : HasDerivAt (fun y : ℝ ↦ Real.log y + 1 - Real.log b_i) u⁻¹ u := by
    simpa using ((Real.hasDerivAt_log hu).add_const 1).sub_const (Real.log b_i)
  exact hd.deriv

/-- Sign-corrected second partial derivative of $-b_a(x_i) \ln b_i(x_i)$ with respect to
$b_i(x_i)$ at $b_i(x_i) \neq 0$:
$\frac{\partial^2}{\partial b_i(x_i)^2} (-b_a(x_i) \ln b_i(x_i)) =
  +\frac{b_a(x_i)}{b_i(x_i)^2}$ (correcting the minus sign in Eq. (55)). -/
theorem deriv2_relEntropy_bi {b_a_marg v : ℝ} (hv : v ≠ 0) :
    deriv^[2] (fun b_i : ℝ ↦ - b_a_marg * Real.log b_i) v = b_a_marg / v ^ 2 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  have h1 : deriv (fun b_i : ℝ ↦ - b_a_marg * Real.log b_i) =ᶠ[nhds v]
      fun b_i : ℝ ↦ - b_a_marg * b_i⁻¹ := by
    filter_upwards [eventually_ne_nhds hv] with y hy
    exact ((Real.hasDerivAt_log hy).const_mul (- b_a_marg)).deriv
  rw [h1.deriv_eq]
  have hd : HasDerivAt (fun y : ℝ ↦ - b_a_marg * y⁻¹) (- b_a_marg * (- (v ^ 2)⁻¹)) v :=
    (hasDerivAt_inv hv).const_mul (- b_a_marg)
  rw [hd.deriv]
  ring

/-- Mixed second partial derivative of $b_a \ln b_a - b_a \ln b_i$ with respect to $b_a$ and $b_i$:
$\frac{\partial^2 F_{ai}}{\partial b_i(x_i) \partial b_a(\mathbf{x}_a)} = -\frac{1}{b_i(x_i)}$
(Eq. (56)). -/
theorem deriv_mixed_relEntropy {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    deriv (fun b_i : ℝ ↦
      deriv (fun b_a : ℝ ↦ b_a * Real.log b_a - b_a * Real.log b_i) u) v = - 1 / v := by
  have hinner : ∀ b_i : ℝ,
      deriv (fun b_a : ℝ ↦ b_a * Real.log b_a - b_a * Real.log b_i) u =
        Real.log u + 1 - Real.log b_i := by
    intro b_i
    have hd1 : HasDerivAt (fun b_a : ℝ ↦ b_a * Real.log b_a) (Real.log u + 1) u :=
      Real.hasDerivAt_mul_log hu
    have hd2 : HasDerivAt (fun b_a : ℝ ↦ b_a * Real.log b_i) (Real.log b_i) u := by
      simpa using (hasDerivAt_id u).mul_const (Real.log b_i)
    exact (hd1.sub hd2).deriv
  simp_rw [hinner]
  have hd : HasDerivAt (fun b_i : ℝ ↦ (Real.log u + 1) - Real.log b_i) (- v⁻¹) v := by
    simpa using (Real.hasDerivAt_log hv).const_sub (Real.log u + 1)
  rw [hd.deriv, neg_div, one_div]

private lemma update_sum_split {α : Type*} [Fintype α] [DecidableEq α]
    (φ : α → ℝ → ℝ) (b : α → ℝ) (x₀ : α) (u : ℝ) :
    (∑ x : α, φ x (Function.update b x₀ u x)) =
      φ x₀ u + ∑ x ∈ Finset.univ.erase x₀, φ x (b x) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

private lemma deriv2_add_const_left {f : ℝ → ℝ} {c x : ℝ} :
    deriv^[2] (fun u ↦ f u + c) x = deriv^[2] f x := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  have heq : deriv (fun u ↦ f u + c) = deriv f := by
    ext u; exact deriv_add_const c
  rw [heq]

/-- Genuine second partial derivative of `pairwiseEntropyDiff` itself with respect to
$b_a(\mathbf{x}_a)$. -/
theorem deriv2_pairwiseEntropyDiff_ba {Ω_a Ω_i : Type*} [Fintype Ω_a] [DecidableEq Ω_a]
    [Fintype Ω_i] (b_a : Ω_a → ℝ) (b_i : Ω_i → ℝ) (y₀ : Ω_a) (hb : b_a y₀ ≠ 0) :
    deriv^[2] (fun u ↦ pairwiseEntropyDiff (Function.update b_a y₀ u) b_i) (b_a y₀) =
      1 / b_a y₀ := by
  let C : ℝ := (∑ x_a ∈ Finset.univ.erase y₀, b_a x_a * Real.log (b_a x_a)) -
    ∑ x_i : Ω_i, b_i x_i * Real.log (b_i x_i)
  have heq : (fun u ↦ pairwiseEntropyDiff (Function.update b_a y₀ u) b_i) =
      fun u ↦ (u * Real.log u - u * Real.log (1 : ℝ)) + C := by
    funext u
    rw [pairwiseEntropyDiff_eq_sum_sub_sum, update_sum_split (fun _ r ↦ r * Real.log r) b_a y₀ u]
    simp only [Real.log_one, mul_zero, sub_zero, C]
    ring
  rw [heq, deriv2_add_const_left]
  exact deriv2_relEntropy_ba hb

/-- Genuine second partial derivative of `marginalPairwiseEntropyDiff` with respect to
$b_a(\mathbf{x}_a)$ (Eq. (54)). -/
theorem deriv2_marginalPairwiseEntropyDiff_ba {Ω_a Ω_i : Type*} [Fintype Ω_a] [DecidableEq Ω_a]
    (π : Ω_a → Ω_i) (b_a : Ω_a → ℝ) (b_i : Ω_i → ℝ) (y₀ : Ω_a) (hb : b_a y₀ ≠ 0) :
    deriv^[2] (fun u ↦ marginalPairwiseEntropyDiff π (Function.update b_a y₀ u) b_i) (b_a y₀) =
      1 / b_a y₀ := by
  let C : ℝ := ∑ x_a ∈ Finset.univ.erase y₀,
    (b_a x_a * Real.log (b_a x_a) - b_a x_a * Real.log (b_i (π x_a)))
  have heq : (fun u ↦ marginalPairwiseEntropyDiff π (Function.update b_a y₀ u) b_i) =
      fun u ↦ (u * Real.log u - u * Real.log (b_i (π y₀))) + C := by
    funext u
    rw [marginalPairwiseEntropyDiff_def]
    exact update_sum_split (fun x_a r ↦ r * Real.log r - r * Real.log (b_i (π x_a))) b_a y₀ u
  rw [heq, deriv2_add_const_left]
  exact deriv2_relEntropy_ba hb

/-- Genuine second partial derivative of `marginalPairwiseEntropyDiff` with respect to
$b_i(x_i)$ (sign-corrected Eq. (55)): $+\frac{\sum_{\pi(\mathbf{x}_a) = x_0} b_a(\mathbf{x}_a)}
{b_i(x_0)^2}$. -/
theorem deriv2_marginalPairwiseEntropyDiff_bi {Ω_a Ω_i : Type*} [Fintype Ω_a] [DecidableEq Ω_i]
    (π : Ω_a → Ω_i) (b_a : Ω_a → ℝ) (b_i : Ω_i → ℝ) (x₀ : Ω_i) (hb : b_i x₀ ≠ 0) :
    deriv^[2] (fun v ↦ marginalPairwiseEntropyDiff π b_a (Function.update b_i x₀ v)) (b_i x₀) =
      (∑ x_a : Ω_a with π x_a = x₀, b_a x_a) / b_i x₀ ^ 2 := by
  let M := ∑ x_a : Ω_a with π x_a = x₀, b_a x_a
  let C : ℝ := (∑ x_a : Ω_a, b_a x_a * Real.log (b_a x_a)) -
    ∑ x_a : Ω_a with π x_a ≠ x₀, b_a x_a * Real.log (b_i (π x_a))
  have heq : (fun v ↦ marginalPairwiseEntropyDiff π b_a (Function.update b_i x₀ v)) =
      fun v ↦ (- M * Real.log v) + C := by
    funext v
    rw [marginalPairwiseEntropyDiff_def, Finset.sum_sub_distrib]
    nth_rw 2 [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x_a : Ω_a ↦ π x_a = x₀)]
    have hhit : (∑ x_a : Ω_a with π x_a = x₀,
        b_a x_a * Real.log (Function.update b_i x₀ v (π x_a))) = M * Real.log v := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x_a hx_a ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx_a
      rw [hx_a, Function.update_self]
    have hmiss : (∑ x_a : Ω_a with ¬ π x_a = x₀,
        b_a x_a * Real.log (Function.update b_i x₀ v (π x_a))) =
        ∑ x_a : Ω_a with π x_a ≠ x₀, b_a x_a * Real.log (b_i (π x_a)) := by
      refine Finset.sum_congr rfl fun x_a hx_a ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx_a
      rw [Function.update_of_ne hx_a]
    rw [hhit, hmiss]
    dsimp only [C]
    ring
  rw [heq, deriv2_add_const_left]
  exact deriv2_relEntropy_bi hb

/-- Genuine mixed second partial derivative of `marginalPairwiseEntropyDiff` with respect to
$b_a(\mathbf{x}_a)$ and $b_i(x_i)$ (Eq. (56)). -/
theorem deriv_mixed_marginalPairwiseEntropyDiff {Ω_a Ω_i : Type*} [Fintype Ω_a]
    [DecidableEq Ω_a] [DecidableEq Ω_i]
    (π : Ω_a → Ω_i) (b_a : Ω_a → ℝ) (b_i : Ω_i → ℝ) (y₀ : Ω_a) (x₀ : Ω_i)
    (hba : b_a y₀ ≠ 0) (hbi : b_i x₀ ≠ 0) :
    deriv (fun v ↦ deriv (fun u ↦ marginalPairwiseEntropyDiff π
      (Function.update b_a y₀ u) (Function.update b_i x₀ v)) (b_a y₀)) (b_i x₀) =
      if π y₀ = x₀ then - 1 / b_i x₀ else 0 := by
  have heq : ∀ v : ℝ,
      (fun u ↦ marginalPairwiseEntropyDiff π (Function.update b_a y₀ u) (Function.update b_i x₀ v))
        = fun u ↦ (u * Real.log u - u * Real.log (Function.update b_i x₀ v (π y₀))) +
          ∑ x_a ∈ Finset.univ.erase y₀, (b_a x_a * Real.log (b_a x_a) -
            b_a x_a * Real.log (Function.update b_i x₀ v (π x_a))) := fun v ↦ by
    funext u
    rw [marginalPairwiseEntropyDiff_def]
    exact update_sum_split
      (fun x_a r ↦ r * Real.log r - r * Real.log (Function.update b_i x₀ v (π x_a))) b_a y₀ u
  by_cases hpi : π y₀ = x₀
  · simp only [hpi, ↓reduceIte]
    have hinner : (fun v ↦ deriv (fun u ↦ marginalPairwiseEntropyDiff π
        (Function.update b_a y₀ u) (Function.update b_i x₀ v)) (b_a y₀)) =
        fun v ↦ deriv (fun u ↦ u * Real.log u - u * Real.log v) (b_a y₀) := by
      funext v
      rw [heq v, deriv_add_const, hpi, Function.update_self]
    rw [hinner]
    exact deriv_mixed_relEntropy hba hbi
  · simp only [hpi, ↓reduceIte]
    have hinner : (fun v ↦ deriv (fun u ↦ marginalPairwiseEntropyDiff π
        (Function.update b_a y₀ u) (Function.update b_i x₀ v)) (b_a y₀)) =
        fun _ ↦ deriv (fun u ↦ u * Real.log u - u * Real.log (b_i (π y₀))) (b_a y₀) := by
      funext v
      rw [heq v, deriv_add_const, Function.update_of_ne hpi]
    rw [hinner, deriv_const']

private lemma eventually_hasDerivAt_mul_log {b tb : ℝ} (hb : b ≠ 0) :
    ∀ᶠ t in nhds (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ (b + s * tb) * Real.log (b + s * tb))
        (tb * (Real.log (b + t * tb) + 1)) t := by
  have hcont : ContinuousAt (fun t : ℝ ↦ b + t * tb) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hne : ∀ᶠ t in nhds (0 : ℝ), b + t * tb ≠ 0 :=
    hcont.eventually_ne (by simpa using hb)
  filter_upwards [hne] with t ht
  have hlin : HasDerivAt (fun s : ℝ ↦ b + s * tb) tb t := by
    simpa using (hasDerivAt_id t |>.mul_const tb).const_add b
  have hmul := hlin.mul (hlin.log ht)
  convert hmul using 1
  rw [mul_div_cancel₀ _ ht]
  ring

private lemma hasDerivAt_mul_log_deriv_at_zero {b tb : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ tb * (Real.log (b + s * tb) + 1)) (tb ^ 2 / b) 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ b + s * tb) tb 0 := by
    simpa using (hasDerivAt_id (0 : ℝ) |>.mul_const tb).const_add b
  have hlog := (hlin.log (by simpa using hb)).add_const 1
  convert hlog.const_mul tb using 1
  simp only [zero_mul, add_zero]
  ring

private lemma eventually_hasDerivAt_cross_log {b_a tb_a b_i tb_i : ℝ} (hbi : b_i ≠ 0) :
    ∀ᶠ t in nhds (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ (b_a + s * tb_a) * Real.log (b_i + s * tb_i))
        (tb_a * Real.log (b_i + t * tb_i) + (b_a + t * tb_a) * tb_i / (b_i + t * tb_i)) t := by
  have hcont : ContinuousAt (fun t : ℝ ↦ b_i + t * tb_i) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hne : ∀ᶠ t in nhds (0 : ℝ), b_i + t * tb_i ≠ 0 :=
    hcont.eventually_ne (by simpa using hbi)
  filter_upwards [hne] with t ht
  have ha : HasDerivAt (fun s : ℝ ↦ b_a + s * tb_a) tb_a t := by
    simpa using (hasDerivAt_id t |>.mul_const tb_a).const_add b_a
  have hi : HasDerivAt (fun s : ℝ ↦ b_i + s * tb_i) tb_i t := by
    simpa using (hasDerivAt_id t |>.mul_const tb_i).const_add b_i
  convert ha.mul (hi.log ht) using 1
  ring

private lemma hasDerivAt_cross_log_deriv_at_zero {b_a tb_a b_i tb_i : ℝ} (hbi : b_i ≠ 0) :
    HasDerivAt
      (fun s : ℝ ↦
        tb_a * Real.log (b_i + s * tb_i) + (b_a + s * tb_a) * tb_i / (b_i + s * tb_i))
      (2 * tb_a * tb_i / b_i - b_a * tb_i ^ 2 / b_i ^ 2) 0 := by
  have ha : HasDerivAt (fun s : ℝ ↦ (b_a + s * tb_a) * tb_i) (tb_a * tb_i) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ b_a + s * tb_a) tb_a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ) |>.mul_const tb_a).const_add b_a
    exact h1.mul_const tb_i
  have hi : HasDerivAt (fun s : ℝ ↦ b_i + s * tb_i) tb_i 0 := by
    simpa using (hasDerivAt_id (0 : ℝ) |>.mul_const tb_i).const_add b_i
  have h1 : HasDerivAt (fun s : ℝ ↦ tb_a * Real.log (b_i + s * tb_i))
      (tb_a * (tb_i / b_i)) 0 := by
    simpa using (hi.log (by simpa using hbi)).const_mul tb_a
  have h2 := ha.div hi (by simpa using hbi)
  convert h1.add h2 using 1
  simp only [zero_mul, add_zero]
  field_simp [hbi]
  ring

/-- Genuine second directional derivative of `marginalPairwiseEntropyDiff` along any perturbation
$(\tilde{b}_a, \tilde{b}_i)$, giving the Hessian quadratic form of Eq. (57). -/
theorem deriv2_marginalPairwiseEntropyDiff_dir {Ω_a Ω_i : Type*} [Fintype Ω_a]
    (π : Ω_a → Ω_i) (b_a tb_a : Ω_a → ℝ) (b_i tb_i : Ω_i → ℝ)
    (hba : ∀ x_a, b_a x_a ≠ 0) (hbi : ∀ x_i, b_i x_i ≠ 0) :
    deriv^[2] (fun t : ℝ ↦ marginalPairwiseEntropyDiff π
      (fun x_a ↦ b_a x_a + t * tb_a x_a) (fun x_i ↦ b_i x_i + t * tb_i x_i)) 0 =
      ∑ x_a : Ω_a, (tb_a x_a ^ 2 / b_a x_a -
        2 * tb_a x_a * tb_i (π x_a) / b_i (π x_a) +
        b_a x_a * tb_i (π x_a) ^ 2 / b_i (π x_a) ^ 2) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  let g' : Ω_a → ℝ → ℝ := fun x_a t ↦
    tb_a x_a * (Real.log (b_a x_a + t * tb_a x_a) + 1) -
      (tb_a x_a * Real.log (b_i (π x_a) + t * tb_i (π x_a)) +
        (b_a x_a + t * tb_a x_a) * tb_i (π x_a) / (b_i (π x_a) + t * tb_i (π x_a)))
  have hev : ∀ x_a ∈ (Finset.univ : Finset Ω_a), ∀ᶠ t in nhds (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ (b_a x_a + s * tb_a x_a) * Real.log (b_a x_a + s * tb_a x_a) -
        (b_a x_a + s * tb_a x_a) * Real.log (b_i (π x_a) + s * tb_i (π x_a))) (g' x_a t) t := by
    intro x_a _
    filter_upwards [eventually_hasDerivAt_mul_log (hba x_a),
      eventually_hasDerivAt_cross_log (hbi (π x_a))] with t ht1 ht2
    exact ht1.sub ht2
  have hsum_ev : ∀ᶠ t in nhds (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ marginalPairwiseEntropyDiff π
        (fun x_a ↦ b_a x_a + s * tb_a x_a) (fun x_i ↦ b_i x_i + s * tb_i x_i))
        (∑ x_a : Ω_a, g' x_a t) t := by
    filter_upwards [(Finset.eventually_all Finset.univ).mpr hev] with t ht
    simpa only [marginalPairwiseEntropyDiff_def] using HasDerivAt.fun_sum ht
  have hderiv_ev : deriv (fun s : ℝ ↦ marginalPairwiseEntropyDiff π
      (fun x_a ↦ b_a x_a + s * tb_a x_a) (fun x_i ↦ b_i x_i + s * tb_i x_i)) =ᶠ[nhds 0]
      fun t ↦ ∑ x_a : Ω_a, g' x_a t := by
    filter_upwards [hsum_ev] with t ht
    exact ht.deriv
  rw [hderiv_ev.deriv_eq]
  have hd2 : HasDerivAt (fun t ↦ ∑ x_a : Ω_a, g' x_a t)
      (∑ x_a : Ω_a, (tb_a x_a ^ 2 / b_a x_a -
        2 * tb_a x_a * tb_i (π x_a) / b_i (π x_a) +
        b_a x_a * tb_i (π x_a) ^ 2 / b_i (π x_a) ^ 2)) 0 := by
    refine HasDerivAt.fun_sum fun x_a _ ↦ ?_
    have hsub := (hasDerivAt_mul_log_deriv_at_zero (tb := tb_a x_a) (hba x_a)).sub
      (hasDerivAt_cross_log_deriv_at_zero (b_a := b_a x_a) (tb_a := tb_a x_a)
        (tb_i := tb_i (π x_a)) (hbi (π x_a)))
    convert hsub using 1
    ring
  exact hd2.deriv

/-- Genuine second directional derivative of `pairwiseEntropyDiff` itself along any
marginal-consistent perturbation $(\tilde{b}_a, \tilde{b}_i)$ at positive marginal-consistent
beliefs $(b_a, b_i)$, showing equality with both `deriv2_marginalPairwiseEntropyDiff_dir` and
the positive semidefinite sum of squares (Eq. (57)). -/
theorem deriv2_pairwiseEntropyDiff_dir {Ω_a Ω_i : Type*} [Fintype Ω_a] [Fintype Ω_i]
    [DecidableEq Ω_i] (π : Ω_a → Ω_i) (b_a tb_a : Ω_a → ℝ) (b_i tb_i : Ω_i → ℝ)
    (hba : ∀ x_a, 0 < b_a x_a) (hbi : ∀ x_i, 0 < b_i x_i)
    (hmarg : ∀ x_i, b_i x_i = ∑ x_a : Ω_a with π x_a = x_i, b_a x_a)
    (htmarg : ∀ x_i, tb_i x_i = ∑ x_a : Ω_a with π x_a = x_i, tb_a x_a) :
    deriv^[2] (fun t : ℝ ↦ pairwiseEntropyDiff
        (fun x_a ↦ b_a x_a + t * tb_a x_a) (fun x_i ↦ b_i x_i + t * tb_i x_i)) 0 =
      ∑ x_a : Ω_a, (tb_a x_a ^ 2 / b_a x_a -
        2 * tb_a x_a * tb_i (π x_a) / b_i (π x_a) +
        b_a x_a * tb_i (π x_a) ^ 2 / b_i (π x_a) ^ 2) ∧
    deriv^[2] (fun t : ℝ ↦ pairwiseEntropyDiff
        (fun x_a ↦ b_a x_a + t * tb_a x_a) (fun x_i ↦ b_i x_i + t * tb_i x_i)) 0 =
      ∑ x_a : Ω_a, b_a x_a * (tb_a x_a / b_a x_a - tb_i (π x_a) / b_i (π x_a)) ^ 2 ∧
    0 ≤ deriv^[2] (fun t : ℝ ↦ pairwiseEntropyDiff
      (fun x_a ↦ b_a x_a + t * tb_a x_a) (fun x_i ↦ b_i x_i + t * tb_i x_i)) 0 := by
  have heq : (fun t : ℝ ↦ pairwiseEntropyDiff
      (fun x_a ↦ b_a x_a + t * tb_a x_a) (fun x_i ↦ b_i x_i + t * tb_i x_i)) =
      fun t : ℝ ↦ marginalPairwiseEntropyDiff π
        (fun x_a ↦ b_a x_a + t * tb_a x_a) (fun x_i ↦ b_i x_i + t * tb_i x_i) := by
    funext t
    refine pairwiseEntropyDiff_eq_marginalPairwiseEntropyDiff π _ _ fun x_i ↦ ?_
    rw [hmarg x_i, htmarg x_i, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hd := heq ▸ deriv2_marginalPairwiseEntropyDiff_dir π b_a tb_a b_i tb_i
    (fun x_a ↦ (hba x_a).ne') (fun x_i ↦ (hbi x_i).ne')
  have hsos :
      (∑ x_a : Ω_a, (tb_a x_a ^ 2 / b_a x_a -
        2 * tb_a x_a * tb_i (π x_a) / b_i (π x_a) +
        b_a x_a * tb_i (π x_a) ^ 2 / b_i (π x_a) ^ 2)) =
      ∑ x_a : Ω_a, b_a x_a * (tb_a x_a / b_a x_a - tb_i (π x_a) / b_i (π x_a)) ^ 2 := by
    refine Finset.sum_congr rfl fun x_a _ ↦ ?_
    have h1 : b_a x_a ≠ 0 := (hba x_a).ne'
    have h2 : b_i (π x_a) ≠ 0 := (hbi (π x_a)).ne'
    field_simp
    ring
  have hnonneg : 0 ≤ ∑ x_a : Ω_a,
      b_a x_a * (tb_a x_a / b_a x_a - tb_i (π x_a) / b_i (π x_a)) ^ 2 :=
    Finset.sum_nonneg fun x_a _ ↦ mul_nonneg (hba x_a).le (sq_nonneg _)
  exact ⟨hd, hd.trans hsos, (hd.trans hsos) ▸ hnonneg⟩

/-- Hessian quadratic-form sum-of-squares identity and nonnegativity from Eq. (57):
for positive factor belief $b_a(y, x_i) > 0$, positive marginal $b_i(x_i) > 0$, and any
perturbation $(\tilde{b}_a, \tilde{b}_i)$,
$$\sum_{x_i} \sum_y \left(\frac{\tilde{b}_a(y, x_i)^2}{b_a(y, x_i)}
  - \frac{2 \tilde{b}_a(y, x_i) \tilde{b}_i(x_i)}{b_i(x_i)}
  + \frac{b_a(y, x_i) \tilde{b}_i(x_i)^2}{b_i(x_i)^2}\right)
  = \sum_{x_i} \sum_y b_a(y, x_i)
    \left(\frac{\tilde{b}_a(y, x_i)}{b_a(y, x_i)} - \frac{\tilde{b}_i(x_i)}{b_i(x_i)}\right)^2
  \ge 0.$$
This corrects the printed typos at `MIMO-SCMA_wu.tex:437–438` (which print $\tilde{b}_i(x_i)$ in the
cross-term denominator instead of $b_i(x_i)$, and $\tilde{b}_a$ instead of $b_a$ in the third term
and outside the square). -/
theorem pairwiseEntropyDiff_hessian_sos {Ω_rest Ω_i : Type*} [Fintype Ω_rest] [Fintype Ω_i]
    (b_a tilde_b_a : Ω_rest → Ω_i → ℝ) (b_i tilde_b_i : Ω_i → ℝ)
    (hb_a : ∀ y x_i, 0 < b_a y x_i) (hb_i : ∀ x_i, 0 < b_i x_i) :
    (∑ x_i : Ω_i, ∑ y : Ω_rest,
      (tilde_b_a y x_i ^ 2 / b_a y x_i -
        2 * tilde_b_a y x_i * tilde_b_i x_i / b_i x_i +
        b_a y x_i * tilde_b_i x_i ^ 2 / b_i x_i ^ 2)) =
      (∑ x_i : Ω_i, ∑ y : Ω_rest,
        b_a y x_i * (tilde_b_a y x_i / b_a y x_i - tilde_b_i x_i / b_i x_i) ^ 2) ∧
    0 ≤ ∑ x_i : Ω_i, ∑ y : Ω_rest,
      b_a y x_i * (tilde_b_a y x_i / b_a y x_i - tilde_b_i x_i / b_i x_i) ^ 2 := by
  constructor
  · refine Finset.sum_congr rfl fun x_i _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hba_ne : b_a y x_i ≠ 0 := (hb_a y x_i).ne'
    have hbi_ne : b_i x_i ≠ 0 := (hb_i x_i).ne'
    field_simp
    ring
  · refine Finset.sum_nonneg fun x_i _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
    exact mul_nonneg (hb_a y x_i).le (sq_nonneg _)

/-- Exact link between the genuine directional 2nd derivative of `pairwiseEntropyDiff` on
$\Omega_{\mathrm{rest}} \times \Omega_i$ (with projection `Prod.snd`) and
`pairwiseEntropyDiff_hessian_sos`, confirming the corrected Eq. (57) form (fixing the printed
$\tilde{b}_i$ and $\tilde{b}_a$ typos at `MIMO-SCMA_wu.tex:437–438`). -/
theorem deriv2_pairwiseEntropyDiff_prod_eq_hessian_sos {Ω_rest Ω_i : Type*}
    [Fintype Ω_rest] [Fintype Ω_i]
    (b_a tilde_b_a : Ω_rest → Ω_i → ℝ) (b_i tilde_b_i : Ω_i → ℝ)
    (hb_a : ∀ y x_i, 0 < b_a y x_i) (hb_i : ∀ x_i, 0 < b_i x_i)
    (hmarg : ∀ x_i, b_i x_i = ∑ y : Ω_rest, b_a y x_i)
    (htmarg : ∀ x_i, tilde_b_i x_i = ∑ y : Ω_rest, tilde_b_a y x_i) :
    deriv^[2] (fun t : ℝ ↦ pairwiseEntropyDiff
        (fun p : Ω_rest × Ω_i ↦ b_a p.1 p.2 + t * tilde_b_a p.1 p.2)
        (fun x_i ↦ b_i x_i + t * tilde_b_i x_i)) 0 =
      ∑ x_i : Ω_i, ∑ y : Ω_rest,
        b_a y x_i * (tilde_b_a y x_i / b_a y x_i - tilde_b_i x_i / b_i x_i) ^ 2 := by
  classical
  have hmarg' : ∀ x_i, b_i x_i =
      ∑ p : Ω_rest × Ω_i with p.2 = x_i, b_a p.1 p.2 := fun x_i ↦ by
    rw [hmarg x_i, Finset.sum_filter, Fintype.sum_prod_type]
    simp
  have htmarg' : ∀ x_i, tilde_b_i x_i =
      ∑ p : Ω_rest × Ω_i with p.2 = x_i, tilde_b_a p.1 p.2 := fun x_i ↦ by
    rw [htmarg x_i, Finset.sum_filter, Fintype.sum_prod_type]
    simp
  have hd := (deriv2_pairwiseEntropyDiff_dir Prod.snd (fun p ↦ b_a p.1 p.2)
    (fun p ↦ tilde_b_a p.1 p.2) b_i tilde_b_i (fun p ↦ hb_a p.1 p.2) hb_i hmarg' htmarg').1
  rw [hd, Fintype.sum_prod_type_right]
  exact (pairwiseEntropyDiff_hessian_sos b_a tilde_b_a b_i tilde_b_i hb_a hb_i).1

end Papers.arxiv_1710_08590
