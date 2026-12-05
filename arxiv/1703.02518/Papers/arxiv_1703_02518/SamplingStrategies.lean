module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Perekrestenko, Volkan Cevher, Martin
   Jaggi, "Faster Coordinate Descent via Adaptive Importance Sampling", arXiv:1703.02518 (v1),
   https://arxiv.org/abs/1703.02518. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_02518.Defs
public import Papers.arxiv_1703_02518.BoundedSupportAndDescent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Adaptive Sampling Strategies: Gap-Wise and Adaptive–Uniform Mixture

This module formalizes Sections 3.2.1, 3.3, and 3.4 (together with the Appendix proof of
Theorem 3.7) of Perekrestenko, Cevher, and Jaggi (`arXiv:1703.02518v1`):

- **Definition 3.5 (`nonuniformity`) & Lemma 3.6**: the nonuniformity
  measure $\chi(x) := \sqrt{1 + n^2 \mathrm{Var}[p]}$, the bounds
  $1 \le \chi(x) \le \sqrt{n}$ for $x \in \mathbb{R}^n_+$, and the norm identity
  $\|x\|_2 = \frac{\chi(x)}{\sqrt{n}} \|x\|_1$.
- **Strategy I — Gap-wise sampling (Theorem 3.7, `theorem_gapwise`)**: sampling coordinates
  proportionally to $G_i(\alpha^{(t)})$ (`gapwiseProb`), the one-step recursion
  (Appendix A, eq. `(33)`), the $O(1/t)$ suboptimality bound `theorem_gapwise` (eq. `(12)`), and
  the best-case / worst-case $\chi(\vec{G}) \ge n^{1/6}$ comparisons against uniform sampling.
- **Strategy II — Adaptive & Uniform mixture (eqs. `(15)`–`(19)`)**:
  support-set uniform sampling (`supportSetUniformProb`), adaptive residual sampling
  (`adaptiveResidualProb`), their $\sigma$-mixture (`mixedAdaptiveUniformProb`), coherence,
  the bounds $F^{(t)}_{\mathrm{mix}} \le F^{(t)}_{\mathrm{ada}} / (1 - \sigma)$,
  $1 / p_{\min} \le m / \sigma$, the iteration-complexity bound `mixed_iteration_complexity`,
  and static importance sampling `importanceSamplingProb` bounded via Lemma 2.7.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_1703_02518

/-! ### Private `EReal` finiteness helpers -/

private lemma sum_ereal_ne_top {κ : Type*} (s : Finset κ) {a : κ → EReal}
    (ha : ∀ i ∈ s, a i ≠ ⊤) : ∑ i ∈ s, a i ≠ ⊤ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s _ ih =>
    rw [Finset.sum_cons]
    exact EReal.add_ne_top (ha x (Finset.mem_cons_self _ _))
      (ih fun i hi ↦ ha i (Finset.mem_cons_of_mem hi))

private lemma sum_ereal_ne_bot {κ : Type*} (s : Finset κ) {a : κ → EReal}
    (ha : ∀ i ∈ s, a i ≠ ⊥) : ∑ i ∈ s, a i ≠ ⊥ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s _ ih =>
    rw [Finset.sum_cons]
    exact EReal.add_ne_bot_iff.2 ⟨ha x (Finset.mem_cons_self _ _),
      ih fun i hi ↦ ha i (Finset.mem_cons_of_mem hi)⟩

/-! ### Nonuniformity measure (Definition 3.5) and norm relation (Lemma 3.6) -/

section Nonuniformity

variable {ι : Type*} [Fintype ι]

/-- **Definition 3.5**: the nonuniformity measure $\chi(x) := \sqrt{1 + n^2
\mathrm{Var}[p]}$ of $x \in \mathbb{R}^\iota$, where $p = x / \|x\|_1$ (and $\chi(0) := 1$).
-/
noncomputable def nonuniformity (x : ι → ℝ) : ℝ :=
  if ∑ i, |x i| = 0 then 1
  else
    let n : ℝ := Fintype.card ι
    let s1 : ℝ := ∑ i, |x i|
    Real.sqrt (1 + n ^ 2 * ((1 / n) * ∑ i, (x i / s1) ^ 2 - 1 / n ^ 2))

theorem nonuniformity_def (x : ι → ℝ) :
    nonuniformity x =
      if ∑ i, |x i| = 0 then 1
      else
        let n : ℝ := Fintype.card ι
        let s1 : ℝ := ∑ i, |x i|
        Real.sqrt (1 + n ^ 2 * ((1 / n) * ∑ i, (x i / s1) ^ 2 - 1 / n ^ 2)) := by
  unfold nonuniformity; rfl

@[simp]
theorem nonuniformity_of_sum_abs_eq_zero {x : ι → ℝ} (hx : ∑ i, |x i| = 0) :
    nonuniformity x = 1 := by
  rw [nonuniformity_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

private lemma card_pos_of_sum_abs_ne_zero {x : ι → ℝ} (hx : ∑ i, |x i| ≠ 0) :
    (0 : ℝ) < Fintype.card ι := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hx (by simp [hemp])
  exact Nat.cast_pos.mpr hne.card_pos

private lemma nonuniformity_eq_sqrt_ratio {x : ι → ℝ} (hx : ∑ i, |x i| ≠ 0) :
    nonuniformity x =
      Real.sqrt (((Fintype.card ι : ℝ) * ∑ i, x i ^ 2) / (∑ j, |x j|) ^ 2) := by
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := (card_pos_of_sum_abs_ne_zero hx).ne'
  rw [nonuniformity_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  dsimp only; congr 1
  set s1 : ℝ := ∑ j, |x j|
  have hsum : ∑ i, (x i / s1) ^ 2 = (∑ i, x i ^ 2) / s1 ^ 2 := by
    simp_rw [div_pow]; rw [← Finset.sum_div]
  rw [hsum]; field_simp [hn_ne, hx]; ring

/-- Lower bound $\chi(x) \ge 1$ for every $x \in \mathbb{R}^\iota$. -/
theorem one_le_nonuniformity (x : ι → ℝ) : 1 ≤ nonuniformity x := by
  by_cases hx : ∑ i, |x i| = 0
  · rw [nonuniformity_of_sum_abs_eq_zero hx]
  · rw [nonuniformity_eq_sqrt_ratio hx, ← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ (sq_pos_of_ne_zero hx), one_mul]
    simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i|)

/-- Positivity $\chi(x) > 0$ for every $x \in \mathbb{R}^\iota$. -/
theorem nonuniformity_pos (x : ι → ℝ) : 0 < nonuniformity x :=
  lt_of_lt_of_le zero_lt_one (one_le_nonuniformity x)

/-- Upper bound $\chi(x) \le \sqrt{n}$ for every nonnegative vector $x \in \mathbb{R}^\iota_+$. -/
theorem nonuniformity_le_sqrt_card [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    nonuniformity x ≤ Real.sqrt (Fintype.card ι) := by
  have hn_ge_one : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  by_cases hs : ∑ i, |x i| = 0
  · rw [nonuniformity_of_sum_abs_eq_zero hs, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn_ge_one
  · rw [nonuniformity_eq_sqrt_ratio hs]
    refine Real.sqrt_le_sqrt ?_
    have hs1_eq : ∑ j, |x j| = ∑ j, x j := Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hx j)
    rw [div_le_iff₀ (sq_pos_of_ne_zero hs), hs1_eq]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hx i) (zero_le_one.trans hn_ge_one)

/-- **Lemma 3.6**: for every $x \in \mathbb{R}^\iota_+$,
$\|x\|_2 = \frac{\chi(x)}{\sqrt{n}} \|x\|_1$. -/
theorem norm_two_eq_nonuniformity_mul_norm_one {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Real.sqrt (∑ i, x i ^ 2) = (nonuniformity x / Real.sqrt (Fintype.card ι)) * ∑ i, x i := by
  have hs1_eq : ∑ j, |x j| = ∑ j, x j := Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hx j)
  by_cases hs : ∑ i, |x i| = 0
  · have hsum0 : ∑ i, x i = 0 := hs1_eq.symm.trans hs
    have hxi0 : ∀ i, x i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hx j).mp hsum0 i (Finset.mem_univ i)
    simp [hxi0]
  · have hn_pos : (0 : ℝ) < Fintype.card ι := card_pos_of_sum_abs_ne_zero hs
    have hsqrt_n_pos : 0 < Real.sqrt (Fintype.card ι) := Real.sqrt_pos.mpr hn_pos
    have hsum_pos : 0 < ∑ i, x i := by
      rw [← hs1_eq]
      exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) (Ne.symm hs)
    rw [nonuniformity_eq_sqrt_ratio hs, hs1_eq,
      Real.sqrt_div (mul_nonneg hn_pos.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)),
      Real.sqrt_mul hn_pos.le, Real.sqrt_sq hsum_pos.le]
    field_simp [hsqrt_n_pos.ne', hsum_pos.ne']

end Nonuniformity

/-! ### Strategy I: Gap-wise sampling and Theorem 3.7 (`theorem_gapwise`) -/

section GapwiseSampling

variable {ι : Type*} {H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma coordDualityGap_ne_top_of_g_ne_top (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι)
    (hgi : P.g i (α i) ≠ ⊤) : coordDualityGap P α i ≠ ⊤ := by
  obtain ⟨u, hu⟩ := nonempty_dualResidualSet P α i
  rw [mem_dualResidualSet_iff] at hu
  have hconj_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hu
  rw [coordDualityGap_apply, VariationalAnalysis.fenchelYoungGap_apply, sub_eq_add_neg,
    ← EReal.coe_neg]
  exact EReal.add_ne_top (EReal.add_ne_top hgi hconj_top) (EReal.coe_ne_top _)

private lemma coordDualityGap_ne_bot (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) :
    coordDualityGap P α i ≠ ⊥ := by
  intro hbot
  have h0 := coordDualityGap_nonneg P α i
  rw [hbot] at h0
  exact not_le_of_gt (EReal.bot_lt_coe 0) h0

private lemma primalDualityGap_ne_top_of_g_ne_top (P : PrimalDualSetup ι H) (α : ι → ℝ)
    (hα : ∀ i, P.g i (α i) ≠ ⊤) : primalDualityGap P α ≠ ⊤ := by
  rw [primalDualityGap_eq_sum_coordDualityGap]
  exact sum_ereal_ne_top Finset.univ fun i _ ↦ coordDualityGap_ne_top_of_g_ne_top P α i (hα i)

private lemma primalDualityGap_toReal_eq_sum (P : PrimalDualSetup ι H) (α : ι → ℝ)
    (hα : ∀ i, P.g i (α i) ≠ ⊤) :
    (primalDualityGap P α).toReal = ∑ i, (coordDualityGap P α i).toReal := by
  rw [primalDualityGap_eq_sum_coordDualityGap]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons,
      EReal.toReal_add (coordDualityGap_ne_top_of_g_ne_top P α a (hα a))
        (coordDualityGap_ne_bot P α a)
        (sum_ereal_ne_top s fun i _ ↦ coordDualityGap_ne_top_of_g_ne_top P α i (hα i))
        (sum_ereal_ne_bot s fun i _ ↦ coordDualityGap_ne_bot P α i), ih]

private lemma dualResidual_eq_zero_of_coordDualityGap_toReal_eq_zero (P : PrimalDualSetup ι H)
    (α : ι → ℝ) (i : ι) (hgi : P.g i (α i) ≠ ⊤)
    (h0 : (coordDualityGap P α i).toReal = 0) : dualResidual P α i = 0 := by
  have hgap0 : coordDualityGap P α i = 0 := by
    rcases EReal.toReal_eq_zero_iff.mp h0 with h | h | h
    · exact h
    · exact absurd h (coordDualityGap_ne_top_of_g_ne_top P α i hgi)
    · exact absurd h (coordDualityGap_ne_bot P α i)
  rw [coordDualityGap_apply] at hgap0
  have hsub := (VariationalAnalysis.fenchelYoungGap_eq_zero_iff_mem_subdifferential
    (innerₗ ℝ) (P.g i) (α i) (-⟪P.a i, dualMap P α⟫_ℝ)).mp hgap0
  have hsub_conj := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
    (innerₗ ℝ) hsub
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by ext; simp [innerₗ_apply_apply]
  rw [hflip] at hsub_conj
  exact (dualResidual_eq_zero_iff P α i).mpr ((mem_dualResidualSet_iff P α i (α i)).mpr hsub_conj)

/-- **Gap-wise sampling distribution (Section 3.2.1)**:
$p_i(\alpha) := G_i(\alpha) / G(\alpha)$ when $G(\alpha) > 0$, and $1/n$ when $G(\alpha) = 0$. -/
noncomputable def gapwiseProb (P : PrimalDualSetup ι H) (α : ι → ℝ) : ι → ℝ :=
  if (primalDualityGap P α).toReal = 0 then
    fun _ ↦ 1 / (Fintype.card ι : ℝ)
  else
    fun i ↦ (coordDualityGap P α i).toReal / (primalDualityGap P α).toReal

theorem gapwiseProb_def (P : PrimalDualSetup ι H) (α : ι → ℝ) :
    gapwiseProb P α =
      if (primalDualityGap P α).toReal = 0 then
        fun _ ↦ 1 / (Fintype.card ι : ℝ)
      else
        fun i ↦ (coordDualityGap P α i).toReal / (primalDualityGap P α).toReal := by
  unfold gapwiseProb; rfl

theorem gapwiseProb_of_primalDualityGap_toReal_eq_zero (P : PrimalDualSetup ι H) (α : ι → ℝ)
    (h0 : (primalDualityGap P α).toReal = 0) :
    gapwiseProb P α = fun _ ↦ 1 / (Fintype.card ι : ℝ) := by
  rw [gapwiseProb_def, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]

theorem gapwiseProb_of_primalDualityGap_toReal_ne_zero (P : PrimalDualSetup ι H) (α : ι → ℝ)
    (hne : (primalDualityGap P α).toReal ≠ 0) :
    gapwiseProb P α =
      fun i ↦ (coordDualityGap P α i).toReal / (primalDualityGap P α).toReal := by
  rw [gapwiseProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- The gap-wise sampling vector `gapwiseProb P α` is a probability vector. -/
theorem gapwiseProb_isProbVec [Nonempty ι] (P : PrimalDualSetup ι H) (α : ι → ℝ)
    (hα : ∀ i, P.g i (α i) ≠ ⊤) : IsProbVec (gapwiseProb P α) := by
  rw [isProbVec_iff]
  by_cases h0 : (primalDualityGap P α).toReal = 0
  · rw [gapwiseProb_of_primalDualityGap_toReal_eq_zero P α h0]
    have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact ⟨fun _ ↦ by positivity, by simp [hn_ne]⟩
  · rw [gapwiseProb_of_primalDualityGap_toReal_ne_zero P α h0]
    have hG_nonneg : 0 ≤ (primalDualityGap P α).toReal := by
      rw [primalDualityGap_toReal_eq_sum P α hα]
      exact Finset.sum_nonneg fun i _ ↦ EReal.toReal_nonneg (coordDualityGap_nonneg P α i)
    refine ⟨fun i ↦ div_nonneg (EReal.toReal_nonneg (coordDualityGap_nonneg P α i)) hG_nonneg, ?_⟩
    rw [← Finset.sum_div, ← primalDualityGap_toReal_eq_sum P α hα, div_self h0]

/-- Gap-wise sampling is coherent with the dual residual vector $\kappa(\alpha)$. -/
theorem gapwiseProb_isCoherent [Nonempty ι] (P : PrimalDualSetup ι H) (α : ι → ℝ)
    (hα : ∀ i, P.g i (α i) ≠ ⊤) : IsCoherent P α (gapwiseProb P α) := by
  rw [isCoherent_iff]
  refine ⟨gapwiseProb_isProbVec P α hα, fun i hκ ↦ ?_⟩
  by_cases h0 : (primalDualityGap P α).toReal = 0
  · rw [gapwiseProb_of_primalDualityGap_toReal_eq_zero P α h0]
    have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  · rw [gapwiseProb_of_primalDualityGap_toReal_ne_zero P α h0]
    have hGi_pos : 0 < (coordDualityGap P α i).toReal :=
      lt_of_le_of_ne (EReal.toReal_nonneg (coordDualityGap_nonneg P α i)) fun heq ↦
        hκ (dualResidual_eq_zero_of_coordDualityGap_toReal_eq_zero P α i (hα i) heq.symm)
    have hG_pos : 0 < (primalDualityGap P α).toReal := by
      rw [primalDualityGap_toReal_eq_sum P α hα]
      exact lt_of_lt_of_le hGi_pos (Finset.single_le_sum
        (fun j _ ↦ EReal.toReal_nonneg (coordDualityGap_nonneg P α j)) (Finset.mem_univ i))
    exact div_pos hGi_pos hG_pos

/-- The coordinate-wise duality gap vector $\vec{G}(\alpha) := (G_i(\alpha))_{i \in \iota}$. -/
noncomputable def gapVec (P : PrimalDualSetup ι H) (α : ι → ℝ) : ι → ℝ :=
  fun i ↦ (coordDualityGap P α i).toReal

@[simp]
theorem gapVec_apply (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) :
    gapVec P α i = (coordDualityGap P α i).toReal := by
  unfold gapVec; rfl

/-- The weighted squared residual vector
$\vec{F}(\alpha) := (\|a_i\|^2 |\kappa_i(\alpha)|^2)_{i \in \iota}$. -/
noncomputable def residualNormSqVec (P : PrimalDualSetup ι H) (α : ι → ℝ) : ι → ℝ :=
  fun i ↦ ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2

@[simp]
theorem residualNormSqVec_apply (P : PrimalDualSetup ι H) (α : ι → ℝ) (i : ι) :
    residualNormSqVec P α i = ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2 := by
  unfold residualNormSqVec; rfl

/-- **Equation `(13)` (Theorem 3.7)**: the gap-wise sampling rate coefficient
$F^{(t)}_g := \frac{\chi(\vec{F})}{n \beta (\chi(\vec{G}))^3} \sum_i \|a_i\|^2 |\kappa_i^{(t)}|^2$.
-/
noncomputable def F_gap (P : PrimalDualSetup ι H) (α : ι → ℝ) : ℝ :=
  (nonuniformity (residualNormSqVec P α) /
    ((Fintype.card ι : ℝ) * P.β * (nonuniformity (gapVec P α)) ^ 3)) *
    ∑ i, ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2

theorem F_gap_def (P : PrimalDualSetup ι H) (α : ι → ℝ) :
    F_gap P α =
      (nonuniformity (residualNormSqVec P α) /
        ((Fintype.card ι : ℝ) * P.β * (nonuniformity (gapVec P α)) ^ 3)) *
        ∑ i, ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2 := by
  unfold F_gap; rfl

/-- Nonnegativity $F^{(t)}_g \ge 0$. -/
theorem F_gap_nonneg (P : PrimalDualSetup ι H) (α : ι → ℝ) : 0 ≤ F_gap P α := by
  rw [F_gap_def]
  have hχF : 0 < nonuniformity (residualNormSqVec P α) := nonuniformity_pos _
  have hχG : 0 < nonuniformity (gapVec P α) := nonuniformity_pos _
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hβ : 0 < P.β := P.hβ
  have hsum : 0 ≤ ∑ i, ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  positivity

/-- **Appendix A one-step gap-wise bound (proof of Theorem 3.7, preceding eq. `(32)` and first
line of eq. `(33)`)**: for any $s \in [0, 1]$ and $\mu_i \ge 0$, one exact coordinate
step under `gapwiseProb` satisfies
$\mathbb{E}[\varepsilon_A(\alpha') \mid \alpha] \le
\bigl(1 - \frac{\chi(\vec{G})^2 s}{n}\bigr) \varepsilon_A(\alpha) +
\frac{s^2 \chi(\vec{G}) \chi(\vec{F}) \sum_i \|a_i\|^2 \kappa_i(\alpha)^2}{2 n \beta}$. -/
theorem gapwise_oneStep_subopt_bound [DecidableEq ι] [Nonempty ι] (P : PrimalDualSetup ι H)
    (αStar : ι → ℝ) (hStar : primalObj P αStar ≠ ⊤) (α : ι → ℝ) (hα : ∀ i, P.g i (α i) ≠ ⊤)
    (αNext : ι → ι → ℝ) (hstep : ∀ i, IsExactCoordStep P α (αNext i) i)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    oneStepExpectation (gapwiseProb P α) αNext
        (fun x ↦ (primalObj P x).toReal - (primalObj P αStar).toReal) ≤
      (1 - (nonuniformity (gapVec P α)) ^ 2 * s / (Fintype.card ι : ℝ)) *
        ((primalObj P α).toReal - (primalObj P αStar).toReal) +
      (s ^ 2 * nonuniformity (gapVec P α) * nonuniformity (residualNormSqVec P α) *
        ∑ i, ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2) /
        (2 * (Fintype.card ι : ℝ) * P.β) := by
  have hp_prob := gapwiseProb_isProbVec P α hα
  obtain ⟨hp1, hp2⟩ := (isProbVec_iff (gapwiseProb P α)).mp hp_prob
  have hkey := key_descent_lemma P α hα (gapwiseProb P α) hp_prob αNext hstep
    (fun _ ↦ s) (fun _ ↦ hs)
  have hexp_sub :
      oneStepExpectation (gapwiseProb P α) αNext
        (fun x ↦ (primalObj P x).toReal - (primalObj P αStar).toReal) =
      oneStepExpectation (gapwiseProb P α) αNext (fun x ↦ (primalObj P x).toReal) -
        (primalObj P αStar).toReal := by
    simp_rw [oneStepExpectation_apply, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp2, one_mul]
  have hμ_drop :
      -∑ i, gapwiseProb P α i *
          ((P.μ i * (s - s ^ 2)) / 2 - (s ^ 2 * ‖P.a i‖ ^ 2) / (2 * P.β)) *
          (dualResidual P α i) ^ 2 ≤
        ∑ i, gapwiseProb P α i * ((s ^ 2 * ‖P.a i‖ ^ 2) / (2 * P.β)) *
          (dualResidual P α i) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpi : 0 ≤ gapwiseProb P α i := hp1 i
    have hμi : 0 ≤ P.μ i := P.hμ i
    have hs1 : 0 ≤ s - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hκ : 0 ≤ (dualResidual P α i) ^ 2 := sq_nonneg _
    have hnonneg : 0 ≤ gapwiseProb P α i * (P.μ i * (s - s ^ 2) / 2) *
        (dualResidual P α i) ^ 2 := by positivity
    linarith [show -(gapwiseProb P α i *
        ((P.μ i * (s - s ^ 2)) / 2 - (s ^ 2 * ‖P.a i‖ ^ 2) / (2 * P.β)) *
        (dualResidual P α i) ^ 2) =
      gapwiseProb P α i * ((s ^ 2 * ‖P.a i‖ ^ 2) / (2 * P.β)) * (dualResidual P α i) ^ 2 -
        gapwiseProb P α i * (P.μ i * (s - s ^ 2) / 2) * (dualResidual P α i) ^ 2 by ring]
  have hweak : (primalObj P α).toReal - (primalObj P αStar).toReal ≤
      (primalDualityGap P α).toReal := by
    rw [primalDualityGap_apply]
    exact suboptimality_le_dualityGap P α αStar (dualMap P α) hStar
      (by rw [← primalDualityGap_apply]; exact primalDualityGap_ne_top_of_g_ne_top P α hα)
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
  have hβ_ne : P.β ≠ 0 := P.hβ.ne'
  have hχG_pos : 0 < nonuniformity (gapVec P α) := nonuniformity_pos _
  have hs_nonneg : 0 ≤ s := hs.1
  by_cases hG0 : (primalDualityGap P α).toReal = 0
  · have hsumG0 : ∑ i, (coordDualityGap P α i).toReal = 0 :=
      (primalDualityGap_toReal_eq_sum P α hα).symm.trans hG0
    have hGi0 : ∀ i, (coordDualityGap P α i).toReal = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        EReal.toReal_nonneg (coordDualityGap_nonneg P α j)).mp hsumG0 i (Finset.mem_univ i)
    have hκ0 : ∀ i, dualResidual P α i = 0 := fun i ↦
      dualResidual_eq_zero_of_coordDualityGap_toReal_eq_zero P α i (hα i) (hGi0 i)
    have hε_le : (primalObj P α).toReal - (primalObj P αStar).toReal ≤ 0 := hG0 ▸ hweak
    have h1 : ∑ i, s * gapwiseProb P α i * (coordDualityGap P α i).toReal = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hGi0 i]; ring
    have h2 : ∑ i, gapwiseProb P α i * ((s ^ 2 * ‖P.a i‖ ^ 2) / (2 * P.β)) *
        (dualResidual P α i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hκ0 i]; ring
    have h3 : ∑ i, ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hκ0 i]; ring
    have hnonneg_term : 0 ≤ ((nonuniformity (gapVec P α)) ^ 2 * s / (Fintype.card ι : ℝ)) *
        (-((primalObj P α).toReal - (primalObj P αStar).toReal)) :=
      mul_nonneg (by positivity) (neg_nonneg.mpr hε_le)
    rw [hexp_sub, h3, mul_zero, zero_div, add_zero]
    linarith
  · set G : ℝ := (primalDualityGap P α).toReal
    have hG_sum : G = ∑ i, gapVec P α i := primalDualityGap_toReal_eq_sum P α hα
    have hG_nonneg : 0 ≤ G := by
      rw [hG_sum]
      exact Finset.sum_nonneg fun i _ ↦ EReal.toReal_nonneg (coordDualityGap_nonneg P α i)
    have hG_pos : 0 < G := lt_of_le_of_ne hG_nonneg (Ne.symm hG0)
    have hp_eq : gapwiseProb P α = fun i ↦ gapVec P α i / G :=
      gapwiseProb_of_primalDualityGap_toReal_ne_zero P α hG0
    have hG_norm2 : Real.sqrt (∑ i, gapVec P α i ^ 2) =
        (nonuniformity (gapVec P α) / Real.sqrt (Fintype.card ι)) * G := by
      rw [hG_sum]
      exact norm_two_eq_nonuniformity_mul_norm_one fun i ↦
        EReal.toReal_nonneg (coordDualityGap_nonneg P α i)
    have hG_sq : ∑ i, gapVec P α i ^ 2 =
        ((nonuniformity (gapVec P α)) ^ 2 / (Fintype.card ι : ℝ)) * G ^ 2 := by
      have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hG_norm2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), mul_pow, div_pow,
        Real.sq_sqrt hn_pos.le] at hsq
      exact hsq
    have hterm1 : ∑ i, s * gapwiseProb P α i * (coordDualityGap P α i).toReal =
        ((nonuniformity (gapVec P α)) ^ 2 * s / (Fintype.card ι : ℝ)) * G := by
      rw [hp_eq]; dsimp only
      have hrew : ∑ i, s * (gapVec P α i / G) * (coordDualityGap P α i).toReal =
          (s / G) * ∑ i, gapVec P α i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [gapVec_apply]; ring
      rw [hrew, hG_sq]; field_simp [hG0, hn_ne]
    have hterm1_ge : ((nonuniformity (gapVec P α)) ^ 2 * s / (Fintype.card ι : ℝ)) *
        ((primalObj P α).toReal - (primalObj P αStar).toReal) ≤
        ∑ i, s * gapwiseProb P α i * (coordDualityGap P α i).toReal := by
      rw [hterm1]; exact mul_le_mul_of_nonneg_left hweak (by positivity)
    have hF_norm2 : Real.sqrt (∑ i, residualNormSqVec P α i ^ 2) =
        (nonuniformity (residualNormSqVec P α) / Real.sqrt (Fintype.card ι)) *
          ∑ i, residualNormSqVec P α i :=
      norm_two_eq_nonuniformity_mul_norm_one fun i ↦ by
        rw [residualNormSqVec_apply]; positivity
    have hcs : ∑ i, gapVec P α i * residualNormSqVec P α i ≤
        Real.sqrt (∑ i, gapVec P α i ^ 2) * Real.sqrt (∑ i, residualNormSqVec P α i ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (gapVec P α) (residualNormSqVec P α)
    have hcs_prod :
        Real.sqrt (∑ i, gapVec P α i ^ 2) * Real.sqrt (∑ i, residualNormSqVec P α i ^ 2) =
        (nonuniformity (gapVec P α) * nonuniformity (residualNormSqVec P α) * G *
          ∑ i, residualNormSqVec P α i) / (Fintype.card ι : ℝ) := by
      rw [hG_norm2, hF_norm2]
      have hsqrt_sq : Real.sqrt (Fintype.card ι) * Real.sqrt (Fintype.card ι) =
          (Fintype.card ι : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc ((nonuniformity (gapVec P α) / Real.sqrt (Fintype.card ι)) * G) *
            ((nonuniformity (residualNormSqVec P α) / Real.sqrt (Fintype.card ι)) *
              ∑ i, residualNormSqVec P α i)
          = (nonuniformity (gapVec P α) * nonuniformity (residualNormSqVec P α) * G *
              ∑ i, residualNormSqVec P α i) /
              (Real.sqrt (Fintype.card ι) * Real.sqrt (Fintype.card ι)) := by ring
        _ = _ := by rw [hsqrt_sq]
    have hterm2 : ∑ i, gapwiseProb P α i * ((s ^ 2 * ‖P.a i‖ ^ 2) / (2 * P.β)) *
        (dualResidual P α i) ^ 2 ≤
        (s ^ 2 * nonuniformity (gapVec P α) * nonuniformity (residualNormSqVec P α) *
          ∑ i, ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2) /
          (2 * (Fintype.card ι : ℝ) * P.β) := by
      rw [hp_eq]; dsimp only
      have hrew : ∑ i, (gapVec P α i / G) * ((s ^ 2 * ‖P.a i‖ ^ 2) / (2 * P.β)) *
          (dualResidual P α i) ^ 2 =
          (s ^ 2 / (2 * P.β * G)) * ∑ i, gapVec P α i * residualNormSqVec P α i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [residualNormSqVec_apply]; ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left (hcs.trans_eq hcs_prod)
        (div_nonneg (sq_nonneg s) (mul_nonneg (mul_nonneg zero_le_two P.hβ.le) hG_pos.le))
      refine hmul.trans_eq ?_
      simp_rw [residualNormSqVec_apply]
      field_simp [hG0, hβ_ne, hn_ne]
    rw [hexp_sub]
    linarith

/-- **Appendix A, eq. `(33)` (proof of Theorem 3.7)**: specializing
$s := \frac{2n}{(t + 2n) \chi(\vec{G})^2} \in [0, 1]$ gives
$\mathbb{E}[\varepsilon_A(\alpha') \mid \alpha] \le
\bigl(1 - \frac{2}{t + 2n}\bigr) \varepsilon_A(\alpha) + \frac{2 n^2}{(t + 2n)^2} F^{(t)}_g$. -/
theorem gapwise_oneStep_bound [DecidableEq ι] [Nonempty ι] (P : PrimalDualSetup ι H)
    (αStar : ι → ℝ) (hStar : primalObj P αStar ≠ ⊤) (α : ι → ℝ) (hα : ∀ i, P.g i (α i) ≠ ⊤)
    (αNext : ι → ι → ℝ) (hstep : ∀ i, IsExactCoordStep P α (αNext i) i) (t : ℕ) :
    oneStepExpectation (gapwiseProb P α) αNext
        (fun x ↦ (primalObj P x).toReal - (primalObj P αStar).toReal) ≤
      (1 - 2 / ((t : ℝ) + 2 * (Fintype.card ι : ℝ))) *
        ((primalObj P α).toReal - (primalObj P αStar).toReal) +
      (2 * (Fintype.card ι : ℝ) ^ 2 / ((t : ℝ) + 2 * (Fintype.card ι : ℝ)) ^ 2) *
        F_gap P α := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set χG : ℝ := nonuniformity (gapVec P α)
  set χF : ℝ := nonuniformity (residualNormSqVec P α)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hχG_ge : 1 ≤ χG := one_le_nonuniformity _
  have hχG_pos : 0 < χG := lt_of_lt_of_le zero_lt_one hχG_ge
  have hdenom_pos : 0 < ((t : ℝ) + 2 * n) * χG ^ 2 := by positivity
  set s : ℝ := (2 * n) / (((t : ℝ) + 2 * n) * χG ^ 2)
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one hdenom_pos).mpr ?_⟩
    have h1 : 2 * n ≤ (t : ℝ) + 2 * n := le_add_of_nonneg_left (Nat.cast_nonneg t)
    have h2 : 1 ≤ χG ^ 2 := by nlinarith
    nlinarith
  have hsub := gapwise_oneStep_subopt_bound P αStar hStar α hα αNext hstep hs_mem
  refine hsub.trans_eq ?_
  dsimp only [s, χG, χF, n]
  rw [F_gap_def]
  have ht2n_ne : (t : ℝ) + 2 * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hχG_ne : nonuniformity (gapVec P α) ≠ 0 := hχG_pos.ne'
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
  have hβ_ne : P.β ≠ 0 := P.hβ.ne'
  field_simp [ht2n_ne, hχG_ne, hn_ne, hβ_ne]

private lemma iterate_g_ne_top [DecidableEq ι] (P : PrimalDualSetup ι H) (pol : CDPolicy P)
    (α₀ : ι → ℝ) (hα₀ : ∀ i, P.g i (α₀ i) ≠ ⊤)
    (hstep : ∀ α i, IsExactCoordStep P α (pol.step α i) i) :
    ∀ (t : ℕ) (ω : Fin t → ι) (i : ι), P.g i (pol.iterate α₀ ω i) ≠ ⊤
  | 0, _, i => by rw [CDPolicy.iterate_zero]; exact hα₀ i
  | t + 1, ω, i => by
    have hprev := iterate_g_ne_top P pol α₀ hα₀ hstep t (Fin.init ω)
    have hobj_prev : primalObj P (pol.iterate α₀ (Fin.init ω)) ≠ ⊤ := by
      rw [primalObj_apply]
      exact EReal.add_ne_top (EReal.coe_ne_top _)
        (sum_ereal_ne_top Finset.univ fun j _ ↦ hprev j)
    have hobj_next : primalObj P (pol.iterate α₀ ω) ≠ ⊤ := by
      rw [CDPolicy.iterate_succ]
      exact (oneCoord_descent_bound P (pol.iterate α₀ (Fin.init ω))
        (pol.step (pol.iterate α₀ (Fin.init ω)) (ω (Fin.last t))) (ω (Fin.last t))
        hobj_prev (hstep _ _) (s := 0) ⟨le_rfl, zero_le_one⟩).1
    intro htop
    apply hobj_next
    rw [primalObj_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), htop,
      EReal.top_add_of_ne_bot (sum_ereal_ne_bot _ fun k _ ↦
        ((isProperFun_iff (P.g k)).mp (P.hg_proper k)).1 _),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

private lemma expectation_mono_of_iterate (P : PrimalDualSetup ι H) (pol : CDPolicy P)
    (α₀ : ι → ℝ) :
    ∀ (t : ℕ) {Φ Ψ : (ι → ℝ) → ℝ},
      (∀ ω : Fin t → ι, Φ (pol.iterate α₀ ω) ≤ Ψ (pol.iterate α₀ ω)) →
      pol.expectation α₀ t Φ ≤ pol.expectation α₀ t Ψ
  | 0, _, _, h => by
    rw [CDPolicy.expectation_zero, CDPolicy.expectation_zero]
    simpa only [CDPolicy.iterate_zero] using h ![]
  | t + 1, Φ, Ψ, h => by
    rw [CDPolicy.expectation_succ, CDPolicy.expectation_succ]
    refine expectation_mono_of_iterate P pol α₀ t fun ω ↦ ?_
    simp only [oneStepExpectation_apply]
    refine Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ?_ (((isProbVec_iff _).mp (pol.hprob _)).1 i)
    have hiter := h (Fin.snoc ω i)
    simpa only [CDPolicy.iterate_succ, Fin.init_snoc, Fin.snoc_last] using hiter

private lemma expectation_linear (P : PrimalDualSetup ι H) (pol : CDPolicy P)
    (α₀ : ι → ℝ) (a b : ℝ) (Φ Ψ : (ι → ℝ) → ℝ) :
    ∀ t : ℕ,
      pol.expectation α₀ t (fun α ↦ a * Φ α + b * Ψ α) =
        a * pol.expectation α₀ t Φ + b * pol.expectation α₀ t Ψ
  | 0 => by simp only [CDPolicy.expectation_zero]
  | t + 1 => by
    simp only [CDPolicy.expectation_succ, oneStepExpectation_apply]
    have hrew : (fun α ↦ ∑ i, pol.prob α i * (a * Φ (pol.step α i) + b * Ψ (pol.step α i))) =
        fun α ↦ a * (∑ i, pol.prob α i * Φ (pol.step α i)) +
          b * (∑ i, pol.prob α i * Ψ (pol.step α i)) := by
      ext α
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1 <;>
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew, expectation_linear P pol α₀ a b _ _ t]

/-- **Theorem 3.7 (`theorem_gapwise`, eq. `(12)`)**: for any $1/\beta$-smooth $f$ and convex
regularizers $g_i$ with $\mu_i \ge 0$, if coordinates are sampled according to `gapwiseProb` and
$\mathbb{E}[F^{(k)}_g] \le F^\circ_g$ for all $k < t$ ($F^\circ_g \ge 0$), then
$\mathbb{E}[\varepsilon_A^{(t)}] \le \frac{2 F^\circ_g n^2 + 2 n \varepsilon_A^{(0)}}{t + 2 n}$. -/
theorem theorem_gapwise [DecidableEq ι] [Nonempty ι] (P : PrimalDualSetup ι H)
    (pol : CDPolicy P) (hprob : ∀ α, pol.prob α = gapwiseProb P α)
    (hstep : ∀ α i, IsExactCoordStep P α (pol.step α i) i)
    (α₀ αStar : ι → ℝ) (hα₀ : ∀ i, P.g i (α₀ i) ≠ ⊤) (hStar : primalObj P αStar ≠ ⊤)
    (hε₀ : 0 ≤ (primalObj P α₀).toReal - (primalObj P αStar).toReal)
    {F_g0 : ℝ} (hF_g0_nonneg : 0 ≤ F_g0) {t : ℕ}
    (hF_g0 : ∀ k < t, pol.expectation α₀ k (F_gap P) ≤ F_g0) :
    pol.expectation α₀ t (fun x ↦ (primalObj P x).toReal - (primalObj P αStar).toReal) ≤
      (2 * F_g0 * (Fintype.card ι : ℝ) ^ 2 +
        2 * (Fintype.card ι : ℝ) *
          ((primalObj P α₀).toReal - (primalObj P αStar).toReal)) /
        ((t : ℝ) + 2 * (Fintype.card ι : ℝ)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set ε : (ι → ℝ) → ℝ := fun x ↦ (primalObj P x).toReal - (primalObj P αStar).toReal
  have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn_ge_one
  have hn_ne : n ≠ 0 := hn_pos.ne'
  induction t with
  | zero =>
    rw [CDPolicy.expectation_zero]
    simp only [Nat.cast_zero, zero_add]
    have hrew : (2 * F_g0 * n ^ 2 + 2 * n * ε α₀) / (2 * n) = F_g0 * n + ε α₀ := by
      field_simp [hn_ne]
    rw [hrew]
    exact le_add_of_nonneg_left (mul_nonneg hF_g0_nonneg hn_pos.le)
  | succ k ih =>
    have hih := ih fun j hj ↦ hF_g0 j (Nat.lt_succ_of_lt hj)
    rw [CDPolicy.expectation_succ]
    have hmono := expectation_mono_of_iterate P pol α₀ k
      (Φ := fun α ↦ oneStepExpectation (pol.prob α) (pol.step α) ε)
      (Ψ := fun α ↦ (1 - 2 / ((k : ℝ) + 2 * n)) * ε α +
        (2 * n ^ 2 / ((k : ℝ) + 2 * n) ^ 2) * F_gap P α) fun ω ↦ by
      rw [hprob]
      exact gapwise_oneStep_bound P αStar hStar (pol.iterate α₀ ω)
        (iterate_g_ne_top P pol α₀ hα₀ hstep k ω) (pol.step (pol.iterate α₀ ω))
        (hstep (pol.iterate α₀ ω)) k
    rw [expectation_linear] at hmono
    set x : ℝ := (k : ℝ) + 2 * n
    have hx_ge_two : 2 ≤ x := by
      dsimp only [x]; have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have hx_pos : 0 < x := by linarith
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hx1_pos : 0 < x + 1 := by linarith
    have hcoeff1_nonneg : 0 ≤ 1 - 2 / x := sub_nonneg.mpr ((div_le_one hx_pos).mpr hx_ge_two)
    have hcoeff2_nonneg : 0 ≤ 2 * n ^ 2 / x ^ 2 := by positivity
    have hFk : pol.expectation α₀ k (F_gap P) ≤ F_g0 := hF_g0 k (Nat.lt_succ_self k)
    have hstep_comb :
        (1 - 2 / x) * pol.expectation α₀ k ε +
            (2 * n ^ 2 / x ^ 2) * pol.expectation α₀ k (F_gap P) ≤
          (1 - 2 / x) * ((2 * F_g0 * n ^ 2 + 2 * n * ε α₀) / x) +
            (2 * n ^ 2 / x ^ 2) * F_g0 :=
      add_le_add (mul_le_mul_of_nonneg_left hih hcoeff1_nonneg)
        (mul_le_mul_of_nonneg_left hFk hcoeff2_nonneg)
    set C : ℝ := F_g0 * n + ε α₀
    have hC_nonneg : 0 ≤ C := add_nonneg (mul_nonneg hF_g0_nonneg hn_pos.le) hε₀
    have halg1 :
        (1 - 2 / x) * ((2 * F_g0 * n ^ 2 + 2 * n * ε α₀) / x) + (2 * n ^ 2 / x ^ 2) * F_g0 ≤
          2 * n * C * ((x - 1) / x ^ 2) := by
      have heq :
          (1 - 2 / x) * ((2 * F_g0 * n ^ 2 + 2 * n * ε α₀) / x) + (2 * n ^ 2 / x ^ 2) * F_g0 =
            (2 * n / x ^ 2) * ((x - 2) * C + F_g0 * n) := by
        dsimp only [C]; field_simp [hx_ne]
      rw [heq]
      calc (2 * n / x ^ 2) * ((x - 2) * C + F_g0 * n)
          ≤ (2 * n / x ^ 2) * ((x - 2) * C + C) :=
            mul_le_mul_of_nonneg_left
              (add_le_add_right (le_add_of_nonneg_right hε₀) ((x - 2) * C)) (by positivity)
        _ = 2 * n * C * ((x - 1) / x ^ 2) := by ring
    have hfrac : (x - 1) / x ^ 2 ≤ 1 / (x + 1) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hx_pos) hx1_pos]; nlinarith
    have halg2 : 2 * n * C * (1 / (x + 1)) =
        (2 * F_g0 * n ^ 2 + 2 * n * ε α₀) / (((k + 1 : ℕ) : ℝ) + 2 * n) := by
      have hx1_eq : x + 1 = ((k + 1 : ℕ) : ℝ) + 2 * n := by dsimp only [x]; push_cast; ring
      rw [hx1_eq]; dsimp only [C]; ring
    exact hmono.trans (hstep_comb.trans (halg1.trans
      ((mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq halg2)))

/-- **Best-case rate comparison (Section 3.2.1, L789–790)**: when $\chi(\vec{F}) = 1$ and
$\chi(\vec{G}) = \sqrt{n}$, $F^{(t)}_g = \frac{1}{n^{5/2} \beta} \sum_i \|a_i\|^2 \kappa_i^2$, so
the convergence bound simplifies to
$\frac{\frac{2}{\beta \sqrt{n}} \sum_i \kappa_i^2 \|a_i\|^2 + 2 n \varepsilon_A^{(0)}}{2 n + t}$. -/
theorem gapwise_best_case_bound [Nonempty ι] (P : PrimalDualSetup ι H) (α : ι → ℝ)
    (hF : nonuniformity (residualNormSqVec P α) = 1)
    (hG : nonuniformity (gapVec P α) = Real.sqrt (Fintype.card ι)) (ε₀ : ℝ) (t : ℕ) :
    (2 * F_gap P α * (Fintype.card ι : ℝ) ^ 2 + 2 * (Fintype.card ι : ℝ) * ε₀) /
        ((t : ℝ) + 2 * (Fintype.card ι : ℝ)) =
      ((2 / (P.β * Real.sqrt (Fintype.card ι))) *
          ∑ i, (dualResidual P α i) ^ 2 * ‖P.a i‖ ^ 2 +
        2 * (Fintype.card ι : ℝ) * ε₀) /
        (2 * (Fintype.card ι : ℝ) + (t : ℝ)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hβ_ne : P.β ≠ 0 := P.hβ.ne'
  rw [F_gap_def, hF, hG]
  have hsqrt_cube : (Real.sqrt n) ^ 3 = n * Real.sqrt n := by
    calc (Real.sqrt n) ^ 3 = (Real.sqrt n) ^ 2 * Real.sqrt n := by ring
      _ = n * Real.sqrt n := by rw [Real.sq_sqrt hn_pos.le]
  have hsum_comm : ∑ i, ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2 =
      ∑ i, (dualResidual P α i) ^ 2 * ‖P.a i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  dsimp only [n]
  rw [hsqrt_cube, hsum_comm]
  have hden : (t : ℝ) + 2 * (Fintype.card ι : ℝ) = 2 * (Fintype.card ι : ℝ) + (t : ℝ) := by ring
  rw [hden]
  have hden_ne : 2 * (Fintype.card ι : ℝ) + (t : ℝ) ≠ 0 := by positivity
  field_simp [hn_ne, hsqrt_ne, hβ_ne, hden_ne]
  ring

/-- **Worst-case threshold vs. uniform sampling (Section 3.2.1, L791)**: since
$\chi(\vec{F}) \le \sqrt{n}$, whenever $\chi(\vec{G}) \ge n^{1/6}$ we have
$\chi(\vec{G})^3 \ge \sqrt{n} \ge \chi(\vec{F})$ and hence
$F^{(t)}_g \le F^{(t)}_{\mathrm{unif}}$, so the gap-wise rate bound is at least as fast as uniform
sampling. -/
theorem gapwise_vs_uniform_threshold [Nonempty ι] (P : PrimalDualSetup ι H)
    (α : ι → ℝ)
    (hG : ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 6)) ≤ nonuniformity (gapVec P α)) :
    F_gap P α ≤ F_genconv P α (fun _ ↦ 1 / (Fintype.card ι : ℝ)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hβ_ne : P.β ≠ 0 := P.hβ.ne'
  have hχF_le : nonuniformity (residualNormSqVec P α) ≤ Real.sqrt n :=
    nonuniformity_le_sqrt_card fun i ↦ by rw [residualNormSqVec_apply]; positivity
  have hsqrt_le_cube : Real.sqrt n ≤ (nonuniformity (gapVec P α)) ^ 3 := by
    have hpow : (n ^ ((1 : ℝ) / 6)) ^ 3 = Real.sqrt n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]; norm_num
    rw [← hpow]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hG 3
  have hratio : nonuniformity (residualNormSqVec P α) / (nonuniformity (gapVec P α)) ^ 3 ≤ 1 :=
    (div_le_one (pow_pos (nonuniformity_pos _) 3)).mpr (hχF_le.trans hsqrt_le_cube)
  have hunif_eq :
      F_genconv P α (fun _ ↦ 1 / n) =
        (1 / (n * P.β)) * ∑ i, ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2 := by
    rw [F_genconv_def]
    have hsub :
        ∑ i ∈ supportSet P α, ((dualResidual P α i) ^ 2 * ‖P.a i‖ ^ 2) / (1 / n) =
          ∑ i ∈ Finset.univ, ((dualResidual P α i) ^ 2 * ‖P.a i‖ ^ 2) / (1 / n) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      rw [mem_supportSet_iff, not_ne_iff] at hi
      rw [hi]; simp
    rw [hsub, ← Finset.sum_div]
    calc (1 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) *
          ((∑ i, (dualResidual P α i) ^ 2 * ‖P.a i‖ ^ 2) / (1 / n))
        = ((1 / (n ^ 2 * P.β)) / (1 / n)) *
            ∑ i, (dualResidual P α i) ^ 2 * ‖P.a i‖ ^ 2 := by dsimp only [n]; ring
      _ = (1 / (n * P.β)) * ∑ i, ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2 := by
          congr 1
          · dsimp only [n]; field_simp [hn_ne, hβ_ne]
          · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [F_gap_def, hunif_eq]
  have hsum_nonneg : 0 ≤ ∑ i, ‖P.a i‖ ^ 2 * (dualResidual P α i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  have hrewrite :
      nonuniformity (residualNormSqVec P α) /
        ((Fintype.card ι : ℝ) * P.β * (nonuniformity (gapVec P α)) ^ 3) =
      (nonuniformity (residualNormSqVec P α) / (nonuniformity (gapVec P α)) ^ 3) *
        (1 / (n * P.β)) := by
    dsimp only [n]; ring
  rw [hrewrite, mul_assoc]
  exact mul_le_of_le_one_left
    (mul_nonneg (div_nonneg zero_le_one (mul_nonneg hn_pos.le P.hβ.le)) hsum_nonneg) hratio

end GapwiseSampling

/-! ### Strategy II: Support-set uniform, adaptive, mixture, and importance sampling -/

section AdaptiveUniformMixture

variable {ι : Type*} {H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Equation `(16)` (Section 3.3)**: support-set uniform sampling distribution
$p_i^{(t)} = 1 / m_t$ for $i \in I_t$ ($\kappa_i^{(t)} \ne 0$) and $0$ otherwise
(with uniform $1/n$ fallback when $I_t = \emptyset$). -/
noncomputable def supportSetUniformProb (P : PrimalDualSetup ι H) (α : ι → ℝ)
    [DecidableEq ι] : ι → ℝ :=
  if supportSet P α = ∅ then
    fun _ ↦ 1 / (Fintype.card ι : ℝ)
  else
    fun i ↦ if dualResidual P α i ≠ 0 then 1 / ((supportSet P α).card : ℝ) else 0

theorem supportSetUniformProb_def (P : PrimalDualSetup ι H) (α : ι → ℝ) [DecidableEq ι] :
    supportSetUniformProb P α =
      if supportSet P α = ∅ then
        fun _ ↦ 1 / (Fintype.card ι : ℝ)
      else
        fun i ↦ if dualResidual P α i ≠ 0 then 1 / ((supportSet P α).card : ℝ) else 0 := by
  unfold supportSetUniformProb; rfl

theorem supportSetUniformProb_isProbVec [DecidableEq ι] [Nonempty ι] (P : PrimalDualSetup ι H)
    (α : ι → ℝ) : IsProbVec (supportSetUniformProb P α) := by
  rw [isProbVec_iff, supportSetUniformProb_def]
  split_ifs with hemp
  · have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact ⟨fun _ ↦ by positivity, by simp [hn_ne]⟩
  · have hcard_pos : (0 : ℝ) < (supportSet P α).card :=
      Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp).card_pos
    refine ⟨fun i ↦ by dsimp only; split_ifs <;> positivity, ?_⟩
    have hsum :
        ∑ i : ι, (if dualResidual P α i ≠ 0 then 1 / ((supportSet P α).card : ℝ) else 0) =
          ∑ i ∈ supportSet P α, (1 / ((supportSet P α).card : ℝ)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x; simp [mem_supportSet_iff]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']

/-- **Equation `(17)` (Section 3.3)**: adaptive residual-norm sampling distribution
$p_i^{(t)} := \frac{|\kappa_i^{(t)}| \|a_i\|}{\sum_j |\kappa_j^{(t)}| \|a_j\|}$
(with support-set uniform fallback when the denominator vanishes). -/
noncomputable def adaptiveResidualProb (P : PrimalDualSetup ι H) (α : ι → ℝ)
    [DecidableEq ι] : ι → ℝ :=
  if ∑ j, dualResidual P α j * ‖P.a j‖ = 0 then
    supportSetUniformProb P α
  else
    fun i ↦ (dualResidual P α i * ‖P.a i‖) / ∑ j, dualResidual P α j * ‖P.a j‖

theorem adaptiveResidualProb_def (P : PrimalDualSetup ι H) (α : ι → ℝ) [DecidableEq ι] :
    adaptiveResidualProb P α =
      if ∑ j, dualResidual P α j * ‖P.a j‖ = 0 then
        supportSetUniformProb P α
      else
        fun i ↦ (dualResidual P α i * ‖P.a i‖) / ∑ j, dualResidual P α j * ‖P.a j‖ := by
  unfold adaptiveResidualProb; rfl

theorem adaptiveResidualProb_isProbVec [DecidableEq ι] [Nonempty ι] (P : PrimalDualSetup ι H)
    (α : ι → ℝ) : IsProbVec (adaptiveResidualProb P α) := by
  rw [adaptiveResidualProb_def]
  split_ifs with h0
  · exact supportSetUniformProb_isProbVec P α
  · rw [isProbVec_iff]
    have hnonneg : ∀ j, 0 ≤ dualResidual P α j * ‖P.a j‖ := fun j ↦
      mul_nonneg (dualResidual_nonneg P α j) (norm_nonneg _)
    refine ⟨fun i ↦ div_nonneg (hnonneg i) (Finset.sum_nonneg fun j _ ↦ hnonneg j), ?_⟩
    rw [← Finset.sum_div, div_self h0]

/-- Closed-form expression for $F^{(t)}_{\mathrm{ada}}$ under `adaptiveResidualProb` whenever
each active column $a_i$ ($i \in I_t$) is nonzero. -/
theorem adaptiveResidual_F_genconv [DecidableEq ι] (P : PrimalDualSetup ι H) (α : ι → ℝ)
    (ha : ∀ i ∈ supportSet P α, P.a i ≠ 0) :
    F_genconv P α (adaptiveResidualProb P α) =
      (1 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) *
        (∑ j, dualResidual P α j * ‖P.a j‖) ^ 2 := by
  rw [F_genconv_def, adaptiveResidualProb_def]
  by_cases hemp : supportSet P α = ∅
  · have hsum0 : ∑ j, dualResidual P α j * ‖P.a j‖ = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : j ∉ supportSet P α := by simp [hemp]
      rw [mem_supportSet_iff, not_ne_iff] at hj; simp [hj]
    simp [hemp, hsum0]
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hκ₀ : 0 < dualResidual P α i₀ :=
      lt_of_le_of_ne (dualResidual_nonneg P α i₀) ((mem_supportSet_iff P α i₀).mp hi₀).symm
    have ha₀ : 0 < ‖P.a i₀‖ := norm_pos_iff.mpr (ha i₀ hi₀)
    have hsum_pos : 0 < ∑ j, dualResidual P α j * ‖P.a j‖ :=
      lt_of_lt_of_le (mul_pos hκ₀ ha₀) (Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (dualResidual_nonneg P α j) (norm_nonneg _)) (Finset.mem_univ i₀))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum_pos.ne']
    congr 1
    have hterm : ∀ i ∈ supportSet P α,
        ((dualResidual P α i) ^ 2 * ‖P.a i‖ ^ 2) /
          ((dualResidual P α i * ‖P.a i‖) / ∑ j, dualResidual P α j * ‖P.a j‖) =
        (dualResidual P α i * ‖P.a i‖) * ∑ j, dualResidual P α j * ‖P.a j‖ := by
      intro i hi
      have hκi : dualResidual P α i ≠ 0 := (mem_supportSet_iff P α i).mp hi
      have hai : ‖P.a i‖ ≠ 0 := norm_ne_zero_iff.mpr (ha i hi)
      field_simp [hκi, hai, hsum_pos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sq]
    congr 1
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    rw [mem_supportSet_iff, not_ne_iff] at hi; simp [hi]

/-- **Equation `(18)` (Section 3.3)**: the mixed adaptive & support-set uniform
distribution $p_i^{(t)} = \frac{\sigma}{m_t} + (1 - \sigma) \frac{|\kappa_i^{(t)}| \|a_i\|}{
\sum_j |\kappa_j^{(t)}| \|a_j\|}$ on $I_t$ and $0$ outside $I_t$. -/
noncomputable def mixedAdaptiveUniformProb (P : PrimalDualSetup ι H) (α : ι → ℝ) (σ : ℝ)
    [DecidableEq ι] : ι → ℝ :=
  if supportSet P α = ∅ then
    fun _ ↦ 1 / (Fintype.card ι : ℝ)
  else
    fun i ↦
      if dualResidual P α i ≠ 0 then
        σ / ((supportSet P α).card : ℝ) + (1 - σ) * adaptiveResidualProb P α i
      else 0

theorem mixedAdaptiveUniformProb_def (P : PrimalDualSetup ι H) (α : ι → ℝ) (σ : ℝ)
    [DecidableEq ι] :
    mixedAdaptiveUniformProb P α σ =
      if supportSet P α = ∅ then
        fun _ ↦ 1 / (Fintype.card ι : ℝ)
      else
        fun i ↦
          if dualResidual P α i ≠ 0 then
            σ / ((supportSet P α).card : ℝ) + (1 - σ) * adaptiveResidualProb P α i
          else 0 := by
  unfold mixedAdaptiveUniformProb; rfl

/-- Convex-combination identity
`mixedAdaptiveUniformProb P α σ i = σ * supportSetUniformProb P α i +`
`(1 - σ) * adaptiveResidualProb P α i`. -/
theorem mixedAdaptiveUniformProb_eq_convComb (P : PrimalDualSetup ι H) (α : ι → ℝ) (σ : ℝ)
    [DecidableEq ι] (i : ι) :
    mixedAdaptiveUniformProb P α σ i =
      σ * supportSetUniformProb P α i + (1 - σ) * adaptiveResidualProb P α i := by
  by_cases hemp : supportSet P α = ∅
  · have hsum0 : ∑ j, dualResidual P α j * ‖P.a j‖ = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : j ∉ supportSet P α := by simp [hemp]
      rw [mem_supportSet_iff, not_ne_iff] at hj; simp [hj]
    rw [mixedAdaptiveUniformProb_def, adaptiveResidualProb_def, supportSetUniformProb_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hemp h,
      ite_eq_left_iff.mpr fun h ↦ absurd hsum0 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hemp h]
    ring
  · rw [mixedAdaptiveUniformProb_def, supportSetUniformProb_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h hemp,
      ite_eq_right_iff.mpr fun h ↦ absurd h hemp]
    by_cases hκ : dualResidual P α i = 0
    · have hada0 : adaptiveResidualProb P α i = 0 := by
        rw [adaptiveResidualProb_def]
        split_ifs
        · rw [supportSetUniformProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hemp]
          simp [hκ]
        · simp [hκ]
      simp [hκ, hada0]
    · simp [hκ, div_eq_mul_inv]

/-- For every $\sigma \in [0, 1]$, `mixedAdaptiveUniformProb P α σ` is a probability vector. -/
theorem mixed_isProbVec [DecidableEq ι] [Nonempty ι] (P : PrimalDualSetup ι H) (α : ι → ℝ)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    IsProbVec (mixedAdaptiveUniformProb P α σ) := by
  obtain ⟨hp1_nonneg, hp1_sum⟩ := (isProbVec_iff _).mp (supportSetUniformProb_isProbVec P α)
  obtain ⟨hp2_nonneg, hp2_sum⟩ := (isProbVec_iff _).mp (adaptiveResidualProb_isProbVec P α)
  rw [isProbVec_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [mixedAdaptiveUniformProb_eq_convComb]
    exact add_nonneg (mul_nonneg hσ.1 (hp1_nonneg i))
      (mul_nonneg (sub_nonneg.mpr hσ.2) (hp2_nonneg i))
  · simp_rw [mixedAdaptiveUniformProb_eq_convComb, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp1_sum, hp2_sum]
    ring

/-- For every $\sigma \in (0, 1]$, `mixedAdaptiveUniformProb P α σ` is coherent with
$\kappa(\alpha)$. -/
theorem mixed_isCoherent [DecidableEq ι] [Nonempty ι] (P : PrimalDualSetup ι H) (α : ι → ℝ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) :
    IsCoherent P α (mixedAdaptiveUniformProb P α σ) := by
  rw [isCoherent_iff]
  refine ⟨mixed_isProbVec P α ⟨hσ.1.le, hσ.2⟩, fun i hκ ↦ ?_⟩
  have hhi : (supportSet P α).Nonempty := ⟨i, (mem_supportSet_iff P α i).mpr hκ⟩
  have hemp : supportSet P α ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hhi
  obtain ⟨hp2_nonneg, _⟩ := (isProbVec_iff _).mp (adaptiveResidualProb_isProbVec P α)
  rw [mixedAdaptiveUniformProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hemp,
    ite_eq_left_iff.mpr fun h ↦ absurd hκ h]
  have hcard_pos : (0 : ℝ) < (supportSet P α).card := Nat.cast_pos.mpr hhi.card_pos
  have h1 : 0 < σ / ((supportSet P α).card : ℝ) := div_pos hσ.1 hcard_pos
  have h2 : 0 ≤ (1 - σ) * adaptiveResidualProb P α i :=
    mul_nonneg (sub_nonneg.mpr hσ.2) (hp2_nonneg i)
  linarith

/-- **Strategy II bound on $F^{(t)}$ (Section 3.3, L834)**: for $\sigma \in [0, 1)$,
$F^{(t)}_{\mathrm{mix}} \le \frac{F^{(t)}_{\mathrm{ada}}}{1 - \sigma}$. -/
theorem mixed_F_genconv_le [DecidableEq ι] [Nonempty ι] (P : PrimalDualSetup ι H) (α : ι → ℝ)
    {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) :
    F_genconv P α (mixedAdaptiveUniformProb P α σ) ≤
      F_genconv P α (adaptiveResidualProb P α) / (1 - σ) := by
  have h1σ_pos : 0 < 1 - σ := sub_pos.mpr hσ.2
  have hβ_pos : 0 < P.β := P.hβ
  have hn_nonneg : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [F_genconv_def, F_genconv_def, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  by_cases hai : P.a i = 0
  · simp [hai]
  · have hκ_pos : 0 < dualResidual P α i :=
      lt_of_le_of_ne (dualResidual_nonneg P α i) ((mem_supportSet_iff P α i).mp hi).symm
    have ha_pos : 0 < ‖P.a i‖ := norm_pos_iff.mpr hai
    have hsum_pos : 0 < ∑ j, dualResidual P α j * ‖P.a j‖ :=
      lt_of_lt_of_le (mul_pos hκ_pos ha_pos) (Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (dualResidual_nonneg P α j) (norm_nonneg _)) (Finset.mem_univ i))
    have hada_pos : 0 < adaptiveResidualProb P α i := by
      rw [adaptiveResidualProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsum_pos.ne']
      exact div_pos (mul_pos hκ_pos ha_pos) hsum_pos
    obtain ⟨hp1_nonneg, _⟩ := (isProbVec_iff _).mp (supportSetUniformProb_isProbVec P α)
    have hmix_ge : (1 - σ) * adaptiveResidualProb P α i ≤ mixedAdaptiveUniformProb P α σ i := by
      rw [mixedAdaptiveUniformProb_eq_convComb]
      have hnonneg : 0 ≤ σ * supportSetUniformProb P α i := mul_nonneg hσ.1 (hp1_nonneg i)
      linarith
    exact (div_le_div_of_nonneg_left (by positivity) (mul_pos h1σ_pos hada_pos)
      hmix_ge).trans_eq (by rw [div_div, mul_comm (1 - σ)])

/-- **Strategy II bound on $1 / p_{\min}$ (Section 3.3, L834)**: for $\sigma \in (0, 1]$ and
$1 \le m_t \le m$, on every active coordinate $i \in I_t$ we have
$p_{\mathrm{mix}, i}^{(t)} \ge \sigma / m$, and hence $\frac{1}{p_{\min}} \le \frac{m}{\sigma}$.
-/
theorem mixed_inv_pMin_le [DecidableEq ι] (P : PrimalDualSetup ι H) (α : ι → ℝ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) {m : ℕ} (hm : (supportSet P α).card ≤ m)
    {pMin : ℝ} (hpMin_pos : 0 < pMin)
    (hpMin_glb : ∀ r : ℝ, (∀ i ∈ supportSet P α, r ≤ mixedAdaptiveUniformProb P α σ i) →
      r ≤ pMin)
    (hsupp : (supportSet P α).Nonempty) :
    1 / pMin ≤ (m : ℝ) / σ := by
  have hemp : supportSet P α ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hsupp
  have hcard_pos : (0 : ℝ) < (supportSet P α).card := Nat.cast_pos.mpr hsupp.card_pos
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le hcard_pos (Nat.cast_le.mpr hm)
  have hcoord : ∀ i ∈ supportSet P α, σ / (m : ℝ) ≤ mixedAdaptiveUniformProb P α σ i := by
    intro i hi
    have hκi : dualResidual P α i ≠ 0 := (mem_supportSet_iff P α i).mp hi
    have hp2_nonneg : 0 ≤ adaptiveResidualProb P α i := by
      rw [adaptiveResidualProb_def]
      split_ifs
      · rw [supportSetUniformProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hemp]
        split_ifs; positivity
      · exact div_nonneg (mul_nonneg (dualResidual_nonneg P α i) (norm_nonneg _))
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (dualResidual_nonneg P α j) (norm_nonneg _))
    rw [mixedAdaptiveUniformProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hemp,
      ite_eq_left_iff.mpr fun h ↦ absurd hκi h]
    have h1 : σ / (m : ℝ) ≤ σ / ((supportSet P α).card : ℝ) :=
      div_le_div_of_nonneg_left hσ.1.le hcard_pos (Nat.cast_le.mpr hm)
    have h2 : 0 ≤ (1 - σ) * adaptiveResidualProb P α i :=
      mul_nonneg (sub_nonneg.mpr hσ.2) hp2_nonneg
    linarith
  have hpMin_ge : σ / (m : ℝ) ≤ pMin := hpMin_glb (σ / (m : ℝ)) hcoord
  rw [div_le_div_iff₀ hpMin_pos hσ.1]
  have hmul : σ ≤ pMin * (m : ℝ) := (div_le_iff₀ hm_pos).mp hpMin_ge
  linarith

/-- **Equation `(19)` (Section 3.3)**: substituting $F^\circ_{\mathrm{mix}} \le
\frac{F^\circ_{\mathrm{ada}}}{1 - \sigma}$ and $\frac{1}{p_{\min}} \le \frac{m}{\sigma}$ into the
iteration-complexity bound `(15)` gives
$T \ge \frac{5 F^\circ_{\mathrm{ada}} n^2}{\varepsilon (1 - \sigma)} +
\frac{5 \varepsilon_A^{(0)} m}{\varepsilon \sigma} \implies
T \ge \frac{5 F^\circ_{\mathrm{mix}} n^2}{\varepsilon} +
\frac{5 \varepsilon_A^{(0)}}{\varepsilon p_{\min}}$. -/
theorem mixed_iteration_complexity {n F_ada F_mix ε ε₀ pMin m σ T : ℝ}
    (hε : 0 < ε) (hε₀ : 0 ≤ ε₀) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hF_le : F_mix ≤ F_ada / (1 - σ)) (hpMin_le : 1 / pMin ≤ m / σ)
    (hT : (5 * F_ada * n ^ 2) / (ε * (1 - σ)) + (5 * ε₀ * m) / (ε * σ) ≤ T) :
    (5 * F_mix * n ^ 2) / ε + (5 * ε₀) / (ε * pMin) ≤ T := by
  have h1σ_pos : 0 < 1 - σ := sub_pos.mpr hσ.2
  have hterm1 : (5 * F_mix * n ^ 2) / ε ≤ (5 * F_ada * n ^ 2) / (ε * (1 - σ)) := by
    have hnum : 5 * F_mix * n ^ 2 ≤ (5 * F_ada * n ^ 2) / (1 - σ) := by
      calc 5 * F_mix * n ^ 2 ≤ 5 * (F_ada / (1 - σ)) * n ^ 2 := by gcongr
        _ = (5 * F_ada * n ^ 2) / (1 - σ) := by ring
    calc (5 * F_mix * n ^ 2) / ε ≤ ((5 * F_ada * n ^ 2) / (1 - σ)) / ε :=
          div_le_div_of_nonneg_right hnum hε.le
      _ = (5 * F_ada * n ^ 2) / (ε * (1 - σ)) := by rw [div_div, mul_comm (1 - σ) ε]
  have hterm2 : (5 * ε₀) / (ε * pMin) ≤ (5 * ε₀ * m) / (ε * σ) := by
    rw [show (5 * ε₀) / (ε * pMin) = (5 * ε₀ / ε) * (1 / pMin) by ring,
      show (5 * ε₀ * m) / (ε * σ) = (5 * ε₀ / ε) * (m / σ) by ring]
    exact mul_le_mul_of_nonneg_left hpMin_le (by positivity)
  linarith

/-- **Importance sampling distribution (Section 3.4, L889)**: the fixed data-dependent
distribution $p_i := \frac{L_i \|a_i\|}{\sum_j L_j \|a_j\|}$ obtained by upper-bounding
$\kappa_i^{(t)} \le 2 L_i$ via Lemma 2.7 (`dualResidual_le_two_mul`). -/
noncomputable def importanceSamplingProb (P : PrimalDualSetup ι H) (L : ι → ℝ) : ι → ℝ :=
  if ∑ j, L j * ‖P.a j‖ = 0 then
    fun _ ↦ 1 / (Fintype.card ι : ℝ)
  else
    fun i ↦ (L i * ‖P.a i‖) / ∑ j, L j * ‖P.a j‖

theorem importanceSamplingProb_def (P : PrimalDualSetup ι H) (L : ι → ℝ) :
    importanceSamplingProb P L =
      if ∑ j, L j * ‖P.a j‖ = 0 then
        fun _ ↦ 1 / (Fintype.card ι : ℝ)
      else
        fun i ↦ (L i * ‖P.a i‖) / ∑ j, L j * ‖P.a j‖ := by
  unfold importanceSamplingProb; rfl

theorem importanceSamplingProb_isProbVec [Nonempty ι] (P : PrimalDualSetup ι H) {L : ι → ℝ}
    (hL : ∀ i, 0 ≤ L i) : IsProbVec (importanceSamplingProb P L) := by
  rw [isProbVec_iff, importanceSamplingProb_def]
  split_ifs with h0
  · have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact ⟨fun _ ↦ by positivity, by simp [hn_ne]⟩
  · have hsum_nonneg : 0 ≤ ∑ j, L j * ‖P.a j‖ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hL j) (norm_nonneg _)
    refine ⟨fun i ↦ div_nonneg (mul_nonneg (hL i) (norm_nonneg _)) hsum_nonneg, ?_⟩
    rw [← Finset.sum_div, div_self h0]

theorem importanceSamplingProb_isCoherent [Nonempty ι] (P : PrimalDualSetup ι H) {L : ι → ℝ}
    (hL : ∀ i, 0 ≤ L i) (α : ι → ℝ)
    (hpos : ∀ i, dualResidual P α i ≠ 0 → 0 < L i * ‖P.a i‖) :
    IsCoherent P α (importanceSamplingProb P L) := by
  rw [isCoherent_iff]
  refine ⟨importanceSamplingProb_isProbVec P hL, fun i hκ ↦ ?_⟩
  rw [importanceSamplingProb_def]
  split_ifs with h0
  · have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  · have hsum_pos : 0 < ∑ j, L j * ‖P.a j‖ :=
      lt_of_lt_of_le (hpos i hκ) (Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (hL j) (norm_nonneg _)) (Finset.mem_univ i))
    exact div_pos (hpos i hκ) hsum_pos

/-- **Importance sampling upper bound via Lemma 2.7 (`dualResidual_le_two_mul`, Section 3.4)**:
when each $g_i$ has $L_i$-bounded support and $L_i \|a_i\| > 0$ on $I_t$, bounding
$\kappa_i(\alpha) \le 2 L_i$ yields
$F^{(t)}_{\mathrm{imp}} \le \frac{4}{n^2 \beta} \bigl(\sum_j L_j \|a_j\|\bigr)^2$. -/
theorem importanceSampling_F_genconv_le (P : PrimalDualSetup ι H) {L : ι → ℝ}
    (hsupp : ∀ i, HasBoundedSupport (L i) (P.g i)) (α : ι → ℝ) (hα : ∀ i, P.g i (α i) ≠ ⊤)
    (hpos : ∀ i ∈ supportSet P α, 0 < L i * ‖P.a i‖) :
    F_genconv P α (importanceSamplingProb P L) ≤
      (4 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) * (∑ j, L j * ‖P.a j‖) ^ 2 := by
  have hL : ∀ i, 0 ≤ L i := fun i ↦ ((hasBoundedSupport_iff (L i) (P.g i)).mp (hsupp i)).1
  have hβ_pos : 0 < P.β := P.hβ
  have hn_nonneg : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [F_genconv_def, importanceSamplingProb_def]
  by_cases hemp : supportSet P α = ∅
  · simp only [hemp, Finset.sum_empty, mul_zero]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hsum_pos : 0 < ∑ j, L j * ‖P.a j‖ :=
      lt_of_lt_of_le (hpos i₀ hi₀) (Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (hL j) (norm_nonneg _)) (Finset.mem_univ i₀))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum_pos.ne']
    rw [show (4 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) * (∑ j, L j * ‖P.a j‖) ^ 2 =
        (1 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) * (4 * (∑ j, L j * ‖P.a j‖) ^ 2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcoord : ∀ i ∈ supportSet P α,
        ((dualResidual P α i) ^ 2 * ‖P.a i‖ ^ 2) /
          ((L i * ‖P.a i‖) / ∑ j, L j * ‖P.a j‖) ≤
        4 * (L i * ‖P.a i‖) * ∑ j, L j * ‖P.a j‖ := by
      intro i hi
      have hκ_le : dualResidual P α i ≤ 2 * L i := dualResidual_le_two_mul P hsupp α i (hα i)
      have hκ_sq : (dualResidual P α i) ^ 2 ≤ (2 * L i) ^ 2 :=
        pow_le_pow_left₀ (dualResidual_nonneg P α i) hκ_le 2
      have hpi_pos : 0 < (L i * ‖P.a i‖) / ∑ j, L j * ‖P.a j‖ := div_pos (hpos i hi) hsum_pos
      have h1 :
          ((dualResidual P α i) ^ 2 * ‖P.a i‖ ^ 2) /
            ((L i * ‖P.a i‖) / ∑ j, L j * ‖P.a j‖) ≤
          ((2 * L i) ^ 2 * ‖P.a i‖ ^ 2) /
            ((L i * ‖P.a i‖) / ∑ j, L j * ‖P.a j‖) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hκ_sq (sq_nonneg _)) hpi_pos.le
      refine h1.trans_eq ?_
      have hLi_ne : L i ≠ 0 := left_ne_zero_of_mul (hpos i hi).ne'
      have hai_ne : ‖P.a i‖ ≠ 0 := right_ne_zero_of_mul (hpos i hi).ne'
      field_simp [hLi_ne, hai_ne, hsum_pos.ne']
      ring
    calc ∑ i ∈ supportSet P α,
          ((dualResidual P α i) ^ 2 * ‖P.a i‖ ^ 2) /
            ((L i * ‖P.a i‖) / ∑ j, L j * ‖P.a j‖)
        ≤ ∑ i ∈ supportSet P α, 4 * (L i * ‖P.a i‖) * ∑ j, L j * ‖P.a j‖ :=
          Finset.sum_le_sum hcoord
      _ ≤ ∑ i ∈ Finset.univ, 4 * (L i * ‖P.a i‖) * ∑ j, L j * ‖P.a j‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ by
            have := hL i; positivity
      _ = 4 * (∑ j, L j * ‖P.a j‖) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring

end AdaptiveUniformMixture

end Papers.arxiv_1703_02518
