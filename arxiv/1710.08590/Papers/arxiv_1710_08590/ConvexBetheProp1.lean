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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_1710_08590.ConvexBetheHessian

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Proposition 1 Convexity, Errata, and Counting-Number QP (`arXiv:1710.08590v1`)

This module formalizes global convexity of the modified Bethe free energy (Proposition 1,
Section IV.B, Eqs. (49)–(57)), two Section IV.B errata, and the counting-number quadratic program
(Eq. (58)) of `arXiv:1710.08590v1` over `ProbabilityTheory.FactorGraph` under standard Lean axioms.

## Main declarations

* `convexOn_relEntropy_pair`, `marginalConsistentBeliefs`, `convex_marginalConsistentBeliefs`,
  `convexOn_neg_factorEntropy`, `convexOn_neg_varEntropy`, `convexOn_pairwiseEntropyDiff`,
  `convexOn_convexEntropyPart`, `convexOn_modifiedBetheFreeEnergy`:
  Proposition 1 convexity of $F_{\mathrm{conv}}$ and $\tilde{F}_B$.
* `prop1_onlyIf_counterexample`, `wrongSign_hessian_neg_witness`:
  Section IV.B errata refuting the "only if" necessity claim and the printed sign in Eq. (55).
* `betheFactorCountingNumber`, `betheVarCountingNumber`, `countingNumberQPObjective`,
  `countingNumberQPObjective_eq_sum_sq_sub_one`, `countingNumberQP_full_norm_sq_eq`,
  `countingNumberQP_regular_uniform_eq`, `fourCycle_qp_countingNumbers_witness`,
  `fourCycle_qp_zero_witness`:
  counting-number QP (Eq. (58)), relation to $\|\mathbf{c} - \mathbf{d}\|_2^2$, and 4-cycle
  witnesses (including exact zero QP minimum).

## Formalization Notes

* Section IV.B (`MIMO-SCMA_wu.tex:417`): claims $F_{\mathrm{conv}}$ is convex *"if and only if"*
  $c_{aa} \ge 0, c_{ii} \ge 0$ and the pairwise part is convex. Disproved in
  `prop1_onlyIf_counterexample` on a 1-factor, 1-variable binary graph with $c_{aa} = 2$,
  $c_{ii} = -1 < 0$, $c_{ia} = 0$, where $F_{\mathrm{conv}} = -H_a$ is convex on
  `marginalConsistentBeliefs`.
* Section IV.B, Eq. (55) (`MIMO-SCMA_wu.tex:426`): prints $-b_a(x_i) / b_i(x_i)^2$ instead of
  $+b_a(x_i) / b_i(x_i)^2$. Disproved in `wrongSign_hessian_neg_witness`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1710_08590

open ProbabilityTheory (FactorGraph)

/-! ### Global Convexity on Marginalization-Consistent Positive Beliefs -/

/-- Convexity of the two-variable relative-entropy perspective function
$(u_1, u_2) \mapsto u_1 \ln u_1 - u_1 \ln u_2$ on the positive quadrant. -/
theorem convexOn_relEntropy_pair :
    ConvexOn ℝ {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2}
      (fun u : ℝ × ℝ ↦ u.1 * Real.log u.1 - u.1 * Real.log u.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u₁, u₂⟩ ⟨hu₁, hu₂⟩ ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩ a b ha hb hab
    change 0 < a * u₁ + b * v₁ ∧ 0 < a * u₂ + b * v₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hv₁, hv₂]
    · exact ⟨by linarith [mul_pos ha_pos hu₁, mul_nonneg hb hv₁.le],
        by linarith [mul_pos ha_pos hu₂, mul_nonneg hb hv₂.le]⟩
  · rintro ⟨u₁, u₂⟩ ⟨hu₁, hu₂⟩ ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    have hden_pos : 0 < a * u₂ + b * v₂ := add_pos (mul_pos ha_pos hu₂) (mul_pos hb_pos hv₂)
    have hnum_pos : 0 < a * u₁ + b * v₁ := add_pos (mul_pos ha_pos hu₁) (mul_pos hb_pos hv₁)
    set α := (a * u₂) / (a * u₂ + b * v₂)
    set β := (b * v₂) / (a * u₂ + b * v₂)
    have hαβ : α + β = 1 := by dsimp [α, β]; rw [← add_div, div_self hden_pos.ne']
    have hconv := Real.convexOn_mul_log.2 (div_pos hu₁ hu₂).le (div_pos hv₁ hv₂).le
      (div_nonneg (mul_pos ha_pos hu₂).le hden_pos.le)
      (div_nonneg (mul_pos hb_pos hv₂).le hden_pos.le) hαβ
    simp only [smul_eq_mul] at hconv
    have hcomb : α * (u₁ / u₂) + β * (v₁ / v₂) = (a * u₁ + b * v₁) / (a * u₂ + b * v₂) := by
      dsimp [α, β]
      have hu2 := hu₂.ne'; have hv2 := hv₂.ne'; have hden := hden_pos.ne'
      field_simp
    rw [hcomb] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hden_pos.le
    have hlhs :
        (a * u₂ + b * v₂) *
          ((a * u₁ + b * v₁) / (a * u₂ + b * v₂) *
            Real.log ((a * u₁ + b * v₁) / (a * u₂ + b * v₂))) =
        (a * u₁ + b * v₁) * Real.log (a * u₁ + b * v₁) -
          (a * u₁ + b * v₁) * Real.log (a * u₂ + b * v₂) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hden_pos.ne',
        Real.log_div hnum_pos.ne' hden_pos.ne', mul_sub]
    have hrhs :
        (a * u₂ + b * v₂) *
            (α * (u₁ / u₂ * Real.log (u₁ / u₂)) + β * (v₁ / v₂ * Real.log (v₁ / v₂))) =
          a * (u₁ * Real.log u₁ - u₁ * Real.log u₂) +
            b * (v₁ * Real.log v₁ - v₁ * Real.log v₂) := by
      dsimp [α, β]
      rw [Real.log_div hu₁.ne' hu₂.ne', Real.log_div hv₁.ne' hv₂.ne']
      have hu2 := hu₂.ne'; have hv2 := hv₂.ne'; have hden := hden_pos.ne'
      field_simp
    rw [hlhs, hrhs] at hmul
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hmul

/-- Set of marginalization-consistent positive belief pairs $(b_A, b_I)$ on a `FactorGraph`. -/
def marginalConsistentBeliefs {V F : Type*}
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, DecidableEq (ΩV i)]
    (π : (a : F) → (i : V) → ΩF a → ΩV i) :
    Set (((a : F) → ΩF a → ℝ) × ((i : V) → ΩV i → ℝ)) :=
  {b | (∀ a x_a, 0 < b.1 a x_a) ∧ (∀ i x_i, 0 < b.2 i x_i) ∧
    ∀ a, ∀ i ∈ G.factorNbrs a, ∀ x_i : ΩV i,
      b.2 i x_i = ∑ x_a : ΩF a with π a i x_a = x_i, b.1 a x_a}

theorem marginalConsistentBeliefs_def {V F : Type*}
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, DecidableEq (ΩV i)]
    (π : (a : F) → (i : V) → ΩF a → ΩV i) :
    marginalConsistentBeliefs G π =
      {b | (∀ a x_a, 0 < b.1 a x_a) ∧ (∀ i x_i, 0 < b.2 i x_i) ∧
        ∀ a, ∀ i ∈ G.factorNbrs a, ∀ x_i : ΩV i,
          b.2 i x_i = ∑ x_a : ΩF a with π a i x_a = x_i, b.1 a x_a} := by rfl

/-- The set of marginalization-consistent positive beliefs is a convex set. -/
theorem convex_marginalConsistentBeliefs {V F : Type*}
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, DecidableEq (ΩV i)]
    (π : (a : F) → (i : V) → ΩF a → ΩV i) :
    Convex ℝ (marginalConsistentBeliefs G π) := by
  intro b1 hb1 b2 hb2 α β hα hβ hαβ
  rcases hb1 with ⟨hb1A, hb1I, hmarg1⟩
  rcases hb2 with ⟨hb2A, hb2I, hmarg2⟩
  have hpos : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < α * u + β * v := fun hu hv ↦ by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      subst hβ1; linarith
    · linarith [mul_pos hα_pos hu, mul_nonneg hβ hv.le]
  refine ⟨fun a x_a ↦ hpos (hb1A a x_a) (hb2A a x_a),
    fun i x_i ↦ hpos (hb1I i x_i) (hb2I i x_i), fun a i hi x_i ↦ ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [hmarg1 a i hi x_i, hmarg2 a i hi x_i, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]

/-- For each factor $a$, $-H_a(b_a)$ is convex on `marginalConsistentBeliefs`. -/
theorem convexOn_neg_factorEntropy {V F : Type*}
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, DecidableEq (ΩV i)]
    (π : (a : F) → (i : V) → ΩF a → ΩV i) (a : F) :
    ConvexOn ℝ (marginalConsistentBeliefs G π) (fun b ↦ - factorEntropy (b.1 a)) := by
  refine ⟨convex_marginalConsistentBeliefs G π, fun b1 hb1 b2 hb2 α β hα hβ hαβ ↦ ?_⟩
  simp only [factorEntropy_def, neg_neg, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x_a _ ↦ ?_
  simpa [smul_eq_mul] using
    Real.convexOn_mul_log.2 (hb1.1 a x_a).le (hb2.1 a x_a).le hα hβ hαβ

/-- For each variable $i$, $-H_i(b_i)$ is convex on `marginalConsistentBeliefs`. -/
theorem convexOn_neg_varEntropy {V F : Type*}
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)] [∀ i, DecidableEq (ΩV i)]
    (π : (a : F) → (i : V) → ΩF a → ΩV i) (i : V) :
    ConvexOn ℝ (marginalConsistentBeliefs G π) (fun b ↦ - varEntropy (b.2 i)) := by
  refine ⟨convex_marginalConsistentBeliefs G π, fun b1 hb1 b2 hb2 α β hα hβ hαβ ↦ ?_⟩
  simp only [varEntropy_def, neg_neg, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x_i _ ↦ ?_
  simpa [smul_eq_mul] using
    Real.convexOn_mul_log.2 (hb1.2.1 i x_i).le (hb2.2.1 i x_i).le hα hβ hαβ

/-- For every edge $(a, i)$ with $i \in \mathcal{N}(a)$, $F_{ai}(b_a, b_i) = H_i(b_i) - H_a(b_a)$
is convex on `marginalConsistentBeliefs`. -/
theorem convexOn_pairwiseEntropyDiff {V F : Type*}
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)] [∀ i, DecidableEq (ΩV i)]
    (π : (a : F) → (i : V) → ΩF a → ΩV i) (a : F) (i : V) (hi : i ∈ G.factorNbrs a) :
    ConvexOn ℝ (marginalConsistentBeliefs G π)
      (fun b ↦ pairwiseEntropyDiff (b.1 a) (b.2 i)) := by
  have hconv_set := convex_marginalConsistentBeliefs G π
  refine ⟨hconv_set, fun b1 hb1 b2 hb2 α β hα hβ hαβ ↦ ?_⟩
  dsimp only
  have hbcomb := hconv_set hb1 hb2 hα hβ hαβ
  rw [pairwiseEntropyDiff_eq_marginal_sum (π a i) _ _ (hbcomb.2.2 a i hi),
    pairwiseEntropyDiff_eq_marginal_sum (π a i) _ _ (hb1.2.2 a i hi),
    pairwiseEntropyDiff_eq_marginal_sum (π a i) _ _ (hb2.2.2 a i hi)]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x_a _ ↦ ?_
  have hu : (b1.1 a x_a, b1.2 i (π a i x_a)) ∈ {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2} :=
    ⟨hb1.1 a x_a, hb1.2.1 i (π a i x_a)⟩
  have hv : (b2.1 a x_a, b2.2 i (π a i x_a)) ∈ {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2} :=
    ⟨hb2.1 a x_a, hb2.2.1 i (π a i x_a)⟩
  simpa [smul_eq_mul] using convexOn_relEntropy_pair.2 hu hv hα hβ hαβ

/-- **Proposition 1 (Entropy Part)**: whenever $c_{aa} \ge 0$, $c_{ii} \ge 0$, and $c_{ia} \ge 0$,
$F_{\mathrm{conv}}(b)$ is convex on `marginalConsistentBeliefs`. -/
theorem convexOn_convexEntropyPart {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)] [∀ i, DecidableEq (ΩV i)]
    (π : (a : F) → (i : V) → ΩF a → ΩV i)
    (cAA : F → ℝ) (cII : V → ℝ) (cIA : V → F → ℝ)
    (hcAA : ∀ a, 0 ≤ cAA a) (hcII : ∀ i, 0 ≤ cII i)
    (hcIA : ∀ a, ∀ i ∈ G.factorNbrs a, 0 ≤ cIA i a) :
    ConvexOn ℝ (marginalConsistentBeliefs G π)
      (fun b ↦ convexEntropyPart G cAA cII cIA b.1 b.2) := by
  refine ⟨convex_marginalConsistentBeliefs G π, fun b1 hb1 b2 hb2 α β hα hβ hαβ ↦ ?_⟩
  have hA :
      - (∑ a : F, cAA a * factorEntropy ((α • b1 + β • b2).1 a)) ≤
        α * (- ∑ a : F, cAA a * factorEntropy (b1.1 a)) +
          β * (- ∑ a : F, cAA a * factorEntropy (b2.1 a)) := by
    simp only [← Finset.sum_neg_distrib, ← mul_neg, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hstep := (convexOn_neg_factorEntropy G π a).2 hb1 hb2 hα hβ hαβ
    simp only [smul_eq_mul] at hstep
    linarith [mul_le_mul_of_nonneg_left hstep (hcAA a)]
  have hI :
      - (∑ i : V, cII i * varEntropy ((α • b1 + β • b2).2 i)) ≤
        α * (- ∑ i : V, cII i * varEntropy (b1.2 i)) +
          β * (- ∑ i : V, cII i * varEntropy (b2.2 i)) := by
    simp only [← Finset.sum_neg_distrib, ← mul_neg, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hstep := (convexOn_neg_varEntropy G π i).2 hb1 hb2 hα hβ hαβ
    simp only [smul_eq_mul] at hstep
    linarith [mul_le_mul_of_nonneg_left hstep (hcII i)]
  have hIA :
      (∑ a : F, ∑ i ∈ G.factorNbrs a,
        cIA i a * pairwiseEntropyDiff ((α • b1 + β • b2).1 a) ((α • b1 + β • b2).2 i)) ≤
        α * (∑ a : F, ∑ i ∈ G.factorNbrs a, cIA i a * pairwiseEntropyDiff (b1.1 a) (b1.2 i)) +
          β * (∑ a : F, ∑ i ∈ G.factorNbrs a, cIA i a * pairwiseEntropyDiff (b2.1 a) (b2.2 i)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun i hi ↦ ?_
    have hstep := (convexOn_pairwiseEntropyDiff G π a i hi).2 hb1 hb2 hα hβ hαβ
    simp only [smul_eq_mul] at hstep
    linarith [mul_le_mul_of_nonneg_left hstep (hcIA a i hi)]
  dsimp only
  rw [convexEntropyPart_def, convexEntropyPart_def, convexEntropyPart_def]
  simp only [smul_eq_mul]
  linarith

/-- **Proposition 1 (Full Statement)**: if there exist non-negative counting numbers
$c_{ia} \ge 0$, $c_{ii} \ge 0$, and $c_{aa} \ge 0$ satisfying Eqs. (49)–(50), then the modified
Bethe free energy $\tilde{F}_B$ is convex on `marginalConsistentBeliefs`. -/
theorem convexOn_modifiedBetheFreeEnergy {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) {ΩF : F → Type*} {ΩV : V → Type*}
    [∀ a, Fintype (ΩF a)] [∀ i, Fintype (ΩV i)] [∀ i, DecidableEq (ΩV i)]
    (π : (a : F) → (i : V) → ΩF a → ΩV i)
    (f : (a : F) → ΩF a → ℝ)
    (cF : F → ℝ) (cV : V → ℝ)
    (cAA : F → ℝ) (cII : V → ℝ) (cIA : V → F → ℝ)
    (hcAA : ∀ a, 0 ≤ cAA a) (hcII : ∀ i, 0 ≤ cII i)
    (hcIA : ∀ a, ∀ i ∈ G.factorNbrs a, 0 ≤ cIA i a)
    (hcF : ∀ a : F, cF a = cAA a + ∑ i ∈ G.factorNbrs a, cIA i a)
    (hcV : ∀ i : V, cV i = cII i - ∑ a ∈ G.varNbrs i, cIA i a) :
    ConvexOn ℝ (marginalConsistentBeliefs G π)
      (fun b ↦ modifiedBetheFreeEnergy f cF cV b.1 b.2) := by
  have hconv_ent := convexOn_convexEntropyPart G π cAA cII cIA hcAA hcII hcIA
  refine ⟨hconv_ent.1, fun b1 hb1 b2 hb2 α β hα hβ hαβ ↦ ?_⟩
  dsimp only
  rw [modifiedBetheFreeEnergy_eq_linear_add_convexEntropyPart G f cF cV cAA cII cIA hcF hcV,
    modifiedBetheFreeEnergy_eq_linear_add_convexEntropyPart G f cF cV cAA cII cIA hcF hcV,
    modifiedBetheFreeEnergy_eq_linear_add_convexEntropyPart G f cF cV cAA cII cIA hcF hcV]
  have hent := hconv_ent.2 hb1 hb2 hα hβ hαβ
  simp only [smul_eq_mul] at hent ⊢
  have hlin :
      - (∑ a : F, ∑ x_a : ΩF a, (α * b1.1 a x_a + β * b2.1 a x_a) * Real.log (f a x_a)) =
        α * (- ∑ a : F, ∑ x_a : ΩF a, b1.1 a x_a * Real.log (f a x_a)) +
          β * (- ∑ a : F, ∑ x_a : ΩF a, b2.1 a x_a * Real.log (f a x_a)) := by
    simp only [mul_neg, Finset.mul_sum, ← Finset.sum_add_distrib, ← neg_add]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x_a _ ↦ ?_
    ring
  change - (∑ a : F, ∑ x_a : ΩF a, (α * b1.1 a x_a + β * b2.1 a x_a) * Real.log (f a x_a)) +
      convexEntropyPart G cAA cII cIA (α • b1 + β • b2).1 (α • b1 + β • b2).2 ≤
    α * (- (∑ a : F, ∑ x_a : ΩF a, b1.1 a x_a * Real.log (f a x_a)) +
        convexEntropyPart G cAA cII cIA b1.1 b1.2) +
      β * (- (∑ a : F, ∑ x_a : ΩF a, b2.1 a x_a * Real.log (f a x_a)) +
        convexEntropyPart G cAA cII cIA b2.1 b2.2)
  linarith

/-! ### Section IV.B Proposition 1 Proof Errata -/

/-- Erratum 1 (`MIMO-SCMA_wu.tex:417`): disproves the paper's claim that $F_{\mathrm{conv}}$
is convex *"if and only if"* $c_{aa} \ge 0, c_{ii} \ge 0$. On the 1-factor, 1-variable binary
factor graph with $c_{aa} = 2$, $c_{ii} = -1 < 0$, and $c_{ia} = 0$ (which even satisfies
$c_i = 1 - \sum_{a \in \mathcal{N}(i)} c_a = -1$), marginal consistency forces $b_i = b_a$, so
$F_{\mathrm{conv}}(b) = -H_a(b_a)$ is still convex on `marginalConsistentBeliefs`. -/
theorem prop1_onlyIf_counterexample :
    let G : FactorGraph (Fin 1) (Fin 1) :=
      { varNbrs := fun _ ↦ {0}
        factorNbrs := fun _ ↦ {0}
        mem_varNbrs_iff := fun v a ↦ by fin_cases v; fin_cases a; simp }
    let π : Fin 1 → Fin 1 → Fin 2 → Fin 2 := fun _ _ x ↦ x
    let cAA : Fin 1 → ℝ := fun _ ↦ 2
    let cII : Fin 1 → ℝ := fun _ ↦ -1
    let cIA : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    (∃ b, b ∈ marginalConsistentBeliefs G π) ∧
      cII 0 < 0 ∧
      (∀ i, cII i - ∑ a ∈ G.varNbrs i, cIA i a =
        1 - ∑ a ∈ G.varNbrs i, (cAA a + ∑ i' ∈ G.factorNbrs a, cIA i' a)) ∧
      (∀ b ∈ marginalConsistentBeliefs G π,
        convexEntropyPart G cAA cII cIA b.1 b.2 = - factorEntropy (b.1 0)) ∧
      ConvexOn ℝ (marginalConsistentBeliefs G π)
        (fun b ↦ convexEntropyPart G cAA cII cIA b.1 b.2) ∧
      ¬ (∀ (G' : FactorGraph (Fin 1) (Fin 1)) (π' : Fin 1 → Fin 1 → Fin 2 → Fin 2)
          (cAA' : Fin 1 → ℝ) (cII' : Fin 1 → ℝ) (cIA' : Fin 1 → Fin 1 → ℝ),
          ConvexOn ℝ (marginalConsistentBeliefs G' π')
            (fun b ↦ convexEntropyPart G' cAA' cII' cIA' b.1 b.2) →
          (∀ a, 0 ≤ cAA' a) ∧ (∀ i, 0 ≤ cII' i)) := by
  intro G π cAA cII cIA
  have hnonvac : ∃ b, b ∈ marginalConsistentBeliefs G π := by
    refine ⟨(fun _ _ ↦ 1 / 2, fun _ _ ↦ 1 / 2), fun _ _ ↦ by norm_num,
      fun _ _ ↦ by norm_num, fun a i _ x_i ↦ ?_⟩
    rw [Finset.sum_filter]; simp only [π, Fin.sum_univ_two]; fin_cases x_i <;> simp
  have heq : ∀ b ∈ marginalConsistentBeliefs G π,
      convexEntropyPart G cAA cII cIA b.1 b.2 = - factorEntropy (b.1 0) := by
    intro b hb
    have hbi : b.2 0 = b.1 0 := by
      ext x
      have hmarg := hb.2.2 0 0 (by simp [G]) x
      rw [Finset.sum_filter] at hmarg
      fin_cases x <;> simpa [π, Fin.sum_univ_two] using hmarg
    have hvar : varEntropy (b.2 0) = factorEntropy (b.1 0) := by
      rw [varEntropy_def, factorEntropy_def, hbi]
    rw [convexEntropyPart_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, cAA, cII, cIA,
      zero_mul, Finset.sum_const_zero, add_zero, hvar]
    ring
  have hconv : ConvexOn ℝ (marginalConsistentBeliefs G π)
      (fun b ↦ convexEntropyPart G cAA cII cIA b.1 b.2) := by
    refine ⟨convex_marginalConsistentBeliefs G π, fun b1 hb1 b2 hb2 α β hα hβ hαβ ↦ ?_⟩
    have hbcomb := convex_marginalConsistentBeliefs G π hb1 hb2 hα hβ hαβ
    dsimp only; rw [heq _ hbcomb, heq _ hb1, heq _ hb2]
    exact (convexOn_neg_factorEntropy G π 0).2 hb1 hb2 hα hβ hαβ
  refine ⟨hnonvac, by norm_num, fun i ↦ ?_, heq, hconv, fun hall ↦ ?_⟩
  · fin_cases i; norm_num [G, cAA, cII, cIA]
  · have hge := (hall G π cAA cII cIA hconv).2 0; norm_num [cII] at hge

/-- Erratum 2 (Eq. (55), `MIMO-SCMA_wu.tex:426`): the paper's literal formula
$\partial^2 F_{ai} / \partial b_i(x_i)^2 = -b_a(x_i) / b_i(x_i)^2$ has the wrong sign and
produces a strictly negative Hessian quadratic form both pointwise (`-3 < 0`) and summed over a
normalized positive marginal-consistent belief (`∑ b_a = 1`, `∑ b_i = 1`) and zero-sum
marginal-consistent perturbation (`∑ \tilde{b}_a = 0`, `\tilde{b}_i = \sum_y \tilde{b}_a`),
whereas the true sign `+b_a(x_i) / b_i(x_i)^2` yields a strictly positive sum of squares. -/
theorem wrongSign_hessian_neg_witness :
    let b_a : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
    let b_i : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let tb_a : Fin 2 → Fin 2 → ℝ := fun y x_i ↦
      if x_i = 0 then (if y = 0 then 3 / 4 else 1 / 4)
      else (if y = 0 then - 3 / 4 else - 1 / 4)
    let tb_i : Fin 2 → ℝ := fun x_i ↦ if x_i = 0 then 1 else -1
    (∀ y x_i, 0 < b_a y x_i) ∧ (∀ x_i, 0 < b_i x_i) ∧
      (∑ x_i : Fin 2, ∑ y : Fin 2, b_a y x_i = 1) ∧
      (∀ x_i, b_i x_i = ∑ y : Fin 2, b_a y x_i) ∧
      (∑ x_i : Fin 2, ∑ y : Fin 2, tb_a y x_i = 0) ∧
      (∀ x_i, tb_i x_i = ∑ y : Fin 2, tb_a y x_i) ∧
      (∑ x_i : Fin 2, ∑ y : Fin 2,
        (tb_a y x_i ^ 2 / b_a y x_i - 2 * tb_a y x_i * tb_i x_i / b_i x_i -
          b_a y x_i * tb_i x_i ^ 2 / b_i x_i ^ 2) = -7) ∧
      ((1 / 2 : ℝ) ^ 2 / (1 / 4 : ℝ) - 2 * (1 / 2) * 1 / (1 / 2) -
          (1 / 2) * 1 ^ 2 / (1 / 2 : ℝ) ^ 2 = -3) ∧
      (∑ x_i : Fin 2, ∑ y : Fin 2,
        (tb_a y x_i ^ 2 / b_a y x_i - 2 * tb_a y x_i * tb_i x_i / b_i x_i +
          b_a y x_i * tb_i x_i ^ 2 / b_i x_i ^ 2) = 1) := by
  refine ⟨fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two]; norm_num
  · intro x_i; fin_cases x_i <;> simp only [Fin.sum_univ_two] <;> norm_num
  · simp only [Fin.sum_univ_two]; norm_num
  · intro x_i; fin_cases x_i <;> simp only [Fin.sum_univ_two] <;> norm_num
  · simp only [Fin.sum_univ_two]; norm_num
  · norm_num
  · simp only [Fin.sum_univ_two]; norm_num

/-! ### Counting-Number Quadratic Program (Eq. (58)) and 4-Cycle Witnesses -/

/-- Bethe factor counting number $d_a = 1$. -/
def betheFactorCountingNumber : ℝ := 1

theorem betheFactorCountingNumber_def : betheFactorCountingNumber = 1 := by rfl

/-- Bethe variable counting number $d_i = 1 - |\mathcal{N}(i)|$. -/
def betheVarCountingNumber {V F : Type*} (G : FactorGraph V F) (i : V) : ℝ :=
  1 - ((G.varNbrs i).card : ℝ)

theorem betheVarCountingNumber_def {V F : Type*} (G : FactorGraph V F) (i : V) :
    betheVarCountingNumber G i = 1 - ((G.varNbrs i).card : ℝ) := by rfl

/-- Quadratic programming objective (Eq. (58)):
$\sum_{a \in A} \left(c_{aa} + \sum_{i \in \mathcal{N}(a)} c_{ia} - 1\right)^2$. -/
def countingNumberQPObjective {V F : Type*} [Fintype F]
    (G : FactorGraph V F) (cAA : F → ℝ) (cIA : V → F → ℝ) : ℝ :=
  ∑ a : F, (cAA a + (∑ i ∈ G.factorNbrs a, cIA i a) - 1) ^ 2

theorem countingNumberQPObjective_def {V F : Type*} [Fintype F]
    (G : FactorGraph V F) (cAA : F → ℝ) (cIA : V → F → ℝ) :
    countingNumberQPObjective G cAA cIA =
      ∑ a : F, (cAA a + (∑ i ∈ G.factorNbrs a, cIA i a) - 1) ^ 2 := by rfl

/-- Under Eq. (49), the QP objective equals $\sum_a (c_a - d_a)^2 \ge 0$. -/
theorem countingNumberQPObjective_eq_sum_sq_sub_one {V F : Type*} [Fintype F]
    (G : FactorGraph V F) (cF cAA : F → ℝ) (cIA : V → F → ℝ)
    (hcF : ∀ a : F, cF a = cAA a + ∑ i ∈ G.factorNbrs a, cIA i a) :
    countingNumberQPObjective G cAA cIA =
      (∑ a : F, (cF a - betheFactorCountingNumber) ^ 2) ∧
    0 ≤ countingNumberQPObjective G cAA cIA := by
  constructor
  · rw [countingNumberQPObjective_def, betheFactorCountingNumber_def]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hcF a]
  · rw [countingNumberQPObjective_def]
    exact Finset.sum_nonneg fun a _ ↦ sq_nonneg _

/-- Exact relation between the factor-only QP objective (Eq. (58)) and the full squared $l_2$
norm $\|\mathbf{c} - \mathbf{d}\|_2^2 = \sum_a (c_a - d_a)^2 + \sum_i (c_i - d_i)^2$ under
Eq. (49) and $c_i = 1 - \sum_{a \in \mathcal{N}(i)} c_a$:
the two differ by $\sum_i (\sum_{a \in \mathcal{N}(i)} (c_a - 1))^2 \ge 0$, so both vanish iff
$\forall a, c_a = 1$ (same unconstrained global minimizer). -/
theorem countingNumberQP_full_norm_sq_eq {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) (cF cAA : F → ℝ) (cV : V → ℝ) (cIA : V → F → ℝ)
    (hcF : ∀ a : F, cF a = cAA a + ∑ i ∈ G.factorNbrs a, cIA i a)
    (hcV_norm : ∀ i : V, cV i = 1 - ∑ a ∈ G.varNbrs i, cF a) :
    ((∑ a : F, (cF a - betheFactorCountingNumber) ^ 2) +
        ∑ i : V, (cV i - betheVarCountingNumber G i) ^ 2 =
      countingNumberQPObjective G cAA cIA +
        ∑ i : V, (∑ a ∈ G.varNbrs i, (cF a - 1)) ^ 2) ∧
    countingNumberQPObjective G cAA cIA ≤
      (∑ a : F, (cF a - betheFactorCountingNumber) ^ 2) +
        ∑ i : V, (cV i - betheVarCountingNumber G i) ^ 2 ∧
    (((∑ a : F, (cF a - betheFactorCountingNumber) ^ 2) +
        ∑ i : V, (cV i - betheVarCountingNumber G i) ^ 2 = 0) ↔
      countingNumberQPObjective G cAA cIA = 0) ∧
    (countingNumberQPObjective G cAA cIA = 0 ↔ ∀ a : F, cF a = 1) := by
  have hobj := (countingNumberQPObjective_eq_sum_sq_sub_one G cF cAA cIA hcF).1
  have hvar : ∀ i : V,
      (cV i - betheVarCountingNumber G i) ^ 2 = (∑ a ∈ G.varNbrs i, (cF a - 1)) ^ 2 := fun i ↦ by
    rw [betheVarCountingNumber_def, hcV_norm i]
    have hsum1 : (∑ a ∈ G.varNbrs i, (cF a - 1)) =
        (∑ a ∈ G.varNbrs i, cF a) - ((G.varNbrs i).card : ℝ) := by
      simp [Finset.sum_sub_distrib]
    rw [hsum1]; ring
  have hfull :
      (∑ a : F, (cF a - betheFactorCountingNumber) ^ 2) +
          ∑ i : V, (cV i - betheVarCountingNumber G i) ^ 2 =
        countingNumberQPObjective G cAA cIA +
          ∑ i : V, (∑ a ∈ G.varNbrs i, (cF a - 1)) ^ 2 := by
    rw [← hobj]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ hvar i
  have hnonneg_extra : 0 ≤ ∑ i : V, (∑ a ∈ G.varNbrs i, (cF a - 1)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hzero_qp : countingNumberQPObjective G cAA cIA = 0 ↔ ∀ a : F, cF a = 1 := by
    rw [hobj]; simp only [betheFactorCountingNumber_def]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sq_nonneg _]
    exact ⟨fun h a ↦ by linarith [sq_eq_zero_iff.mp (h a (Finset.mem_univ a))],
      fun h a _ ↦ by rw [h a, sub_self, sq_eq_zero_iff]⟩
  refine ⟨hfull, by linarith, ⟨fun h0 ↦ ?_, fun hqp0 ↦ ?_⟩, hzero_qp⟩
  · linarith [(countingNumberQPObjective_eq_sum_sq_sub_one G cF cAA cIA hcF).2]
  · have hall := hzero_qp.mp hqp0
    rw [hfull, hqp0, zero_add]
    exact Finset.sum_eq_zero fun i _ ↦ by
      simp [Finset.sum_congr rfl fun a _ ↦ show cF a - 1 = 0 by rw [hall a, sub_self]]

/-- On any $k$-variable-regular `FactorGraph` with uniform factor counting number $c_a = c$,
both objectives are positive scalar multiples of $(c - 1)^2$ and therefore share the exact same
minimizers over any feasible range of $c$. -/
theorem countingNumberQP_regular_uniform_eq {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) (k : ℕ) (hreg : ∀ i : V, (G.varNbrs i).card = k)
    (c : ℝ) (cAA : F → ℝ) (cV : V → ℝ) (cIA : V → F → ℝ)
    (hcF : ∀ a : F, c = cAA a + ∑ i ∈ G.factorNbrs a, cIA i a)
    (hcV_norm : ∀ i : V, cV i = 1 - ∑ _a ∈ G.varNbrs i, c) :
    countingNumberQPObjective G cAA cIA = (Fintype.card F : ℝ) * (c - 1) ^ 2 ∧
      (∑ _a : F, (c - betheFactorCountingNumber) ^ 2) +
          ∑ i : V, (cV i - betheVarCountingNumber G i) ^ 2 =
        ((Fintype.card F : ℝ) + (Fintype.card V : ℝ) * (k : ℝ) ^ 2) * (c - 1) ^ 2 := by
  have h1 : countingNumberQPObjective G cAA cIA = (Fintype.card F : ℝ) * (c - 1) ^ 2 := by
    rw [(countingNumberQPObjective_eq_sum_sq_sub_one G (fun _ ↦ c) cAA cIA hcF).1]
    simp [betheFactorCountingNumber_def]
  have hfull := (countingNumberQP_full_norm_sq_eq G (fun _ ↦ c) cAA cV cIA hcF hcV_norm).1
  rw [h1] at hfull
  have h2 : (∑ i : V, (∑ _a ∈ G.varNbrs i, (c - 1)) ^ 2) =
      (Fintype.card V : ℝ) * (k : ℝ) ^ 2 * (c - 1) ^ 2 := by
    have hterm : ∀ i : V, (∑ _a ∈ G.varNbrs i, (c - 1)) ^ 2 = (k : ℝ) ^ 2 * (c - 1) ^ 2 := fun i ↦
      by rw [Finset.sum_const, nsmul_eq_mul, hreg i]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [h2] at hfull
  exact ⟨h1, by rw [hfull]; ring⟩

/-- Feasibility and QP values on `ProbabilityTheory.fourCycleFactorGraph`:
setting $c_{aa} = 0$, $c_{ii} = 1/2$, $c_{ia} = 1/4$ yields $c_a = 1/2$ and $c_i = 0$ satisfying
Eqs. (49)–(50), $c_i = 1 - \sum_{a \in \mathcal{N}(i)} c_a$, and exponents
$\gamma_{ai} = 1/2, \gamma_{ia} = 1$. (Setting $c_{ii} = 0, c_{ia} = 1/4$ would instead give
$c_i = -1/2 \neq 0$ in Eq. (50).) -/
theorem fourCycle_qp_countingNumbers_witness :
    let G := ProbabilityTheory.fourCycleFactorGraph
    let cAA : Fin 2 → ℝ := fun _ ↦ 0
    let cII : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let cIA : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
    let cF : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let cV : Fin 2 → ℝ := fun _ ↦ 0
    (∀ a, 0 ≤ cAA a) ∧ (∀ i, 0 ≤ cII i) ∧ (∀ i a, 0 ≤ cIA i a) ∧
      (∀ a, cF a = cAA a + ∑ i ∈ G.factorNbrs a, cIA i a) ∧
      (∀ i, cV i = cII i - ∑ a ∈ G.varNbrs i, cIA i a) ∧
      (∀ i, cV i = 1 - ∑ a ∈ G.varNbrs i, cF a) ∧
      countingNumberQPObjective G cAA cIA = 1 / 2 ∧
      ((∑ a : Fin 2, (cF a - betheFactorCountingNumber) ^ 2) +
        ∑ i : Fin 2, (cV i - betheVarCountingNumber G i) ^ 2 = 5 / 2) ∧
      gammaAI 2 (1 / 2) 0 = 1 / 2 ∧
      gammaIA 2 (1 / 2) 0 = 1 ∧
      ((0 : ℝ) - ∑ _a ∈ G.varNbrs 0, (1 / 4 : ℝ) = - 1 / 2) := by
  dsimp only
  refine ⟨fun _ ↦ le_refl 0, fun _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun a ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ProbabilityTheory.fourCycleFactorGraph_factorNbrs, Fin.sum_univ_two]; norm_num
  · simp only [ProbabilityTheory.fourCycleFactorGraph_varNbrs, Fin.sum_univ_two]; norm_num
  · simp only [ProbabilityTheory.fourCycleFactorGraph_varNbrs, Fin.sum_univ_two]; norm_num
  · rw [countingNumberQPObjective_def]
    simp only [ProbabilityTheory.fourCycleFactorGraph_factorNbrs, Fin.sum_univ_two]; norm_num
  · simp only [betheFactorCountingNumber_def, betheVarCountingNumber_def,
      ProbabilityTheory.fourCycleFactorGraph_varNbrs, Finset.card_univ, Fintype.card_fin,
      Fin.sum_univ_two]
    norm_num
  · rw [gammaAI_apply]; norm_num
  · rw [gammaIA_apply]; norm_num
  · simp only [ProbabilityTheory.fourCycleFactorGraph_varNbrs, Fin.sum_univ_two]; norm_num

/-- Global zero-objective QP witness on `ProbabilityTheory.fourCycleFactorGraph`:
choosing $c_{aa} = 0$, $c_{ii} = 0$, $c_{ia} = 1/2$ satisfies all non-negativity and
Proposition 1 decomposition constraints ($c_a = 1$, $c_i = -1 = 1 - \sum_{a \in \mathcal{N}(i)}
c_a$)
while achieving exact zero QP objective `countingNumberQPObjective G cAA cIA = 0` and zero full
squared norm $\|\mathbf{c} - \mathbf{d}\|_2^2 = 0$. -/
theorem fourCycle_qp_zero_witness :
    let G := ProbabilityTheory.fourCycleFactorGraph
    let cAA : Fin 2 → ℝ := fun _ ↦ 0
    let cII : Fin 2 → ℝ := fun _ ↦ 0
    let cIA : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let cF : Fin 2 → ℝ := fun _ ↦ 1
    let cV : Fin 2 → ℝ := fun _ ↦ -1
    (∀ a, 0 ≤ cAA a) ∧ (∀ i, 0 ≤ cII i) ∧ (∀ i a, 0 ≤ cIA i a) ∧
      (∀ a, cF a = cAA a + ∑ i ∈ G.factorNbrs a, cIA i a) ∧
      (∀ i, cV i = cII i - ∑ a ∈ G.varNbrs i, cIA i a) ∧
      (∀ i, cV i = 1 - ∑ a ∈ G.varNbrs i, cF a) ∧
      countingNumberQPObjective G cAA cIA = 0 ∧
      ((∑ a : Fin 2, (cF a - betheFactorCountingNumber) ^ 2) +
        ∑ i : Fin 2, (cV i - betheVarCountingNumber G i) ^ 2 = 0) := by
  dsimp only
  refine ⟨fun _ ↦ le_refl 0, fun _ ↦ le_refl 0, fun _ _ ↦ by norm_num,
    fun a ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · simp only [ProbabilityTheory.fourCycleFactorGraph_factorNbrs, Fin.sum_univ_two]; norm_num
  · simp only [ProbabilityTheory.fourCycleFactorGraph_varNbrs, Fin.sum_univ_two]; norm_num
  · simp only [ProbabilityTheory.fourCycleFactorGraph_varNbrs, Fin.sum_univ_two]; norm_num
  · rw [countingNumberQPObjective_def]
    simp only [ProbabilityTheory.fourCycleFactorGraph_factorNbrs, Fin.sum_univ_two]; norm_num
  · simp only [betheFactorCountingNumber_def, betheVarCountingNumber_def,
      ProbabilityTheory.fourCycleFactorGraph_varNbrs, Finset.card_univ, Fintype.card_fin,
      Fin.sum_univ_two]
    norm_num

end Papers.arxiv_1710_08590
