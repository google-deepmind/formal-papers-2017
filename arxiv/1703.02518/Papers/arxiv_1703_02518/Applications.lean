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
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Data.EReal.Operations

/-!
# Applications: Lasso, Sparse Logistic Regression, and Hinge-Loss SVM

This module formalizes Section 4.1, Section 4.2, and the corresponding closed-form coordinate
updates and adaptive sampling quantities in Appendix B of Perekrestenko, Cevher, and Jaggi
(`arXiv:1703.02518v1`), together with a concrete non-degenerate two-variable witness:

1. **Lasso & Sparse Logistic Regression (Section 4.1 & Appendix B.1–B.2)**:
   - The Lipschitzing-trick regularizer `lipschitzingReg` ($\bar{g}_i(\alpha_i)$), its properness,
     convexity (`IsStronglyConvexWith 0`), and $B$-bounded support.
   - Exact Fenchel conjugate `fenchelConjugate_lipschitzingReg`
     ($\bar{g}_i^*(u) = B \max(0, |u| - \lambda)$) and global $B$-Lipschitz continuity
     `lipschitzWith_fenchelConjugate_lipschitzingReg`.
   - Monotonicity coordinate bound `lasso_iterate_coord_bound`, coordinate-wise and total duality
     gap formulas `lasso_coordDualityGap_eq` and `lasso_primalDualityGap_eq`, soft-thresholding
     coordinate minimizers `softThreshold_isMinimizer` and `softThreshold_isMinimizer_scaled`, and
     the exact dual residual formula `lasso_dualResidual_eq`.
2. **Hinge-Loss SVM (Section 4.2 & Appendix B.1–B.2)**:
   - Hinge loss `hingeLoss`, its conjugate `hingeLossConjugate`, biconjugate identity
     `fenchelConjugate_hingeLossConjugate`, scaled dual regularizer `svmReg`, $1$-bounded support
     `svmReg_hasBoundedSupport`, conjugate `fenchelConjugate_svmReg`, dual objective
     `svm_dualObj_eq`, coordinate-wise duality gap `svm_coordDualityGap_eq`, and the exact
     clipped box-constrained coordinate step `svm_exactCoordStep`.
3. **Non-vacuity concrete witness (`exists_nonvacuous_primalDualSetup`)**:
   - An explicit two-variable Lasso `PrimalDualSetup (Fin 2) (EuclideanSpace ℝ (Fin 2))` showing
     all setup hypotheses hold jointly with nontrivial support set, positive dual residual, and
     positive general-convexity constant `fGenconv`.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_1703_02518

/-! ### Private `EReal` and real-analysis helpers -/

private lemma ereal_coe_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← EReal.coe_add]

private lemma sInf_image_abs_sub_Icc {a b x : ℝ} (hab : a ≤ b) :
    sInf {d : ℝ | ∃ u ∈ Set.Icc a b, d = |u - x|} =
      if x < a then a - x else if b < x then x - b else 0 := by
  let S : Set ℝ := {d : ℝ | ∃ u ∈ Set.Icc a b, d = |u - x|}
  have hS_bdd : BddBelow S := ⟨0, by rintro d ⟨u, _, rfl⟩; exact abs_nonneg _⟩
  split_ifs with hxa hbx
  · have hS_ne : S.Nonempty := ⟨|a - x|, a, ⟨le_rfl, hab⟩, rfl⟩
    refine le_antisymm ?_ (le_csInf hS_ne ?_)
    · exact (csInf_le hS_bdd ⟨a, ⟨le_rfl, hab⟩, rfl⟩).trans_eq (abs_of_pos (sub_pos.mpr hxa))
    · rintro d ⟨u, ⟨hau, _⟩, rfl⟩
      exact le_trans (by linarith) (le_abs_self (u - x))
  · have hS_ne : S.Nonempty := ⟨|b - x|, b, ⟨hab, le_rfl⟩, rfl⟩
    refine le_antisymm ?_ (le_csInf hS_ne ?_)
    · refine (csInf_le hS_bdd ⟨b, ⟨hab, le_rfl⟩, rfl⟩).trans_eq ?_
      rw [abs_of_neg (sub_neg.mpr hbx)]; ring
    · rintro d ⟨u, ⟨_, hub⟩, rfl⟩
      exact le_trans (by linarith) (neg_le_abs (u - x))
  · push Not at hxa hbx
    have hS_ne : S.Nonempty := ⟨|x - x|, x, ⟨hxa, hbx⟩, rfl⟩
    refine le_antisymm ?_ (le_csInf hS_ne ?_)
    · exact (csInf_le hS_bdd ⟨x, ⟨hxa, hbx⟩, rfl⟩).trans_eq (by simp)
    · rintro d ⟨u, _, rfl⟩; exact abs_nonneg _

private lemma subdifferential_eq_singleton_of_hasDerivAt {h : ℝ → ℝ} {v d : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hd : HasDerivAt h d v) :
    TauCeti.subdifferential (innerₗ ℝ) (fun u ↦ (h u : EReal)) v = {d} := by
  have hfderiv : HasFDerivAt h (innerSL ℝ ((fun _ : ℝ ↦ d) v)) v := by
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [smul_eq_mul, mul_comm]
  ext u
  rw [Set.mem_singleton_iff]
  exact TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
    (g := fun _ : ℝ ↦ d) hconv hfderiv

/-! ### Section 4.1: Lasso and Sparse Logistic Regression -/

section Lasso

/-- The Lipschitzing-trick regularizer $\bar{g}_i(x) = \lambda |x|$ if $|x| \le B$, and $+\infty$
otherwise (Section 4.1, lines 1013–1018). -/
noncomputable def lipschitzingReg (lam B : ℝ) (x : ℝ) : EReal :=
  if |x| ≤ B then ((lam * |x| : ℝ) : EReal) else ⊤

theorem lipschitzingReg_def (lam B x : ℝ) :
    lipschitzingReg lam B x = if |x| ≤ B then ((lam * |x| : ℝ) : EReal) else ⊤ := by rfl

@[simp]
theorem lipschitzingReg_of_abs_le {lam B x : ℝ} (hx : |x| ≤ B) :
    lipschitzingReg lam B x = ((lam * |x| : ℝ) : EReal) := by
  unfold lipschitzingReg
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem lipschitzingReg_of_lt_abs {lam B x : ℝ} (hx : B < |x|) :
    lipschitzingReg lam B x = ⊤ := by
  unfold lipschitzingReg
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

theorem lipschitzingReg_ne_bot (lam B x : ℝ) : lipschitzingReg lam B x ≠ ⊥ := by
  unfold lipschitzingReg
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

theorem lipschitzingReg_ne_top_iff (lam B x : ℝ) :
    lipschitzingReg lam B x ≠ ⊤ ↔ |x| ≤ B := by
  by_cases hx : |x| ≤ B
  · rw [lipschitzingReg_of_abs_le hx]
    exact ⟨fun _ ↦ hx, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [lipschitzingReg_of_lt_abs (not_le.mp hx)]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hx⟩

/-- For $B \ge 0$, `lipschitzingReg lam B` is proper (finite at `0` and never `⊥`). -/
theorem lipschitzingReg_isProperFun {lam B : ℝ} (hB : 0 ≤ B) :
    IsProperFun (lipschitzingReg lam B) := by
  rw [isProperFun_iff]
  exact ⟨lipschitzingReg_ne_bot lam B, ⟨0, by simp [hB]⟩⟩

/-- For $\lambda \ge 0$, `lipschitzingReg lam B` has convex epigraph (`IsStronglyConvexWith 0`). -/
theorem lipschitzingReg_isStronglyConvexWith_zero {lam B : ℝ} (hlam : 0 ≤ lam) :
    VariationalAnalysis.IsStronglyConvexWith 0 (lipschitzingReg lam B) := by
  rw [VariationalAnalysis.isStronglyConvexWith_zero_iff]
  rintro ⟨x, r₁⟩ hr₁ ⟨y, r₂⟩ hr₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hr₁ hr₂ ⊢
  have hx : |x| ≤ B := by
    by_contra h
    rw [lipschitzingReg_of_lt_abs (not_le.mp h)] at hr₁
    exact EReal.coe_ne_top _ (top_le_iff.mp hr₁)
  have hy : |y| ≤ B := by
    by_contra h
    rw [lipschitzingReg_of_lt_abs (not_le.mp h)] at hr₂
    exact EReal.coe_ne_top _ (top_le_iff.mp hr₂)
  rw [lipschitzingReg_of_abs_le hx, EReal.coe_le_coe_iff] at hr₁
  rw [lipschitzingReg_of_abs_le hy, EReal.coe_le_coe_iff] at hr₂
  have hxy : |a * x + b * y| ≤ B := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
      _ = B := by linear_combination B * hab
  rw [lipschitzingReg_of_abs_le hxy, EReal.coe_le_coe_iff]
  have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith [mul_le_mul_of_nonneg_left habs hlam]

/-- For $B \ge 0$, `lipschitzingReg lam B` has $B$-bounded support (Section 4.1, line 1011). -/
theorem lipschitzingReg_hasBoundedSupport {lam B : ℝ} (hB : 0 ≤ B) :
    HasBoundedSupport B (lipschitzingReg lam B) := by
  rw [hasBoundedSupport_iff]
  exact ⟨hB, fun u hu ↦ by
    rw [Real.norm_eq_abs]
    exact (lipschitzingReg_ne_top_iff lam B u).mp hu⟩

/-- For all $\lambda, B \in \mathbb{R}$, `lipschitzingReg lam B` is lower semicontinuous. -/
theorem lipschitzingReg_lowerSemicontinuous {lam B : ℝ} :
    LowerSemicontinuous (lipschitzingReg lam B) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  induction c using EReal.rec with
  | bot =>
    have hemp : lipschitzingReg lam B ⁻¹' Set.Iic (⊥ : EReal) = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      exact not_le_of_gt (bot_lt_iff_ne_bot.mpr (lipschitzingReg_ne_bot lam B x))
    rw [hemp]
    exact isClosed_empty
  | coe r =>
    have hpre : lipschitzingReg lam B ⁻¹' Set.Iic (r : EReal) =
        Set.Icc (-B) B ∩ {x : ℝ | lam * |x| ≤ r} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_Icc,
        Set.mem_ofPred_eq]
      by_cases hx : |x| ≤ B
      · rw [lipschitzingReg_of_abs_le hx, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ ⟨abs_le.mp hx, h⟩, fun h ↦ h.2⟩
      · rw [lipschitzingReg_of_lt_abs (not_le.mp hx)]
        exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.coe_lt_top r)),
          fun h ↦ absurd (abs_le.mpr h.1) hx⟩
    rw [hpre]
    exact isClosed_Icc.inter (isClosed_le (continuous_const.mul continuous_abs) continuous_const)
  | top => simp

/-- Exact Fenchel conjugate of the Lipschitzing-trick regularizer (Section 4.1, line 1021):
$\bar{g}_i^*(u) = B \max(0, |u| - \lambda)$ for $B \ge 0$. -/
theorem fenchelConjugate_lipschitzingReg {lam B : ℝ} (hB : 0 ≤ B) (u : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (lipschitzingReg lam B) u =
      ((B * max 0 (|u| - lam) : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_) ?_
  · by_cases hx : |x| ≤ B
    · rw [lipschitzingReg_of_abs_le hx, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have h1 : u * x ≤ |x| * |u| := by
        calc u * x ≤ |u * x| := le_abs_self _
          _ = |x| * |u| := by rw [abs_mul, mul_comm]
      have h2 : |x| * (|u| - lam) ≤ |x| * max 0 (|u| - lam) :=
        mul_le_mul_of_nonneg_left (le_max_right 0 (|u| - lam)) (abs_nonneg x)
      have h3 : |x| * max 0 (|u| - lam) ≤ B * max 0 (|u| - lam) :=
        mul_le_mul_of_nonneg_right hx (le_max_left 0 (|u| - lam))
      linarith
    · rw [lipschitzingReg_of_lt_abs (not_le.mp hx), EReal.sub_top]
      exact bot_le
  · have hzero : ((0 : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ ℝ) (lipschitzingReg lam B) u := by
      have h := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (lipschitzingReg lam B) 0 u
      have hx0 : |(0 : ℝ)| ≤ B := by simpa using hB
      simpa [lipschitzingReg_of_abs_le hx0] using h
    let xB : ℝ := if 0 ≤ u then B else -B
    have hxB : |xB| ≤ B := by
      dsimp only [xB]
      split_ifs <;> simp [abs_of_nonneg hB]
    have hbound : ((B * (|u| - lam) : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ ℝ) (lipschitzingReg lam B) u := by
      have h := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (lipschitzingReg lam B) xB u
      rw [lipschitzingReg_of_abs_le hxB, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
        ← EReal.coe_sub] at h
      refine le_trans ?_ h
      rw [EReal.coe_le_coe_iff]
      dsimp only [xB]
      split_ifs with hu
      · rw [abs_of_nonneg hB, abs_of_nonneg hu]; linarith
      · push Not at hu
        rw [abs_neg, abs_of_nonneg hB, abs_of_neg hu]; linarith
    have hmax : B * max 0 (|u| - lam) = max 0 (B * (|u| - lam)) := by
      rcases le_total 0 (|u| - lam) with hpos | hneg
      · rw [max_eq_right hpos, max_eq_right (mul_nonneg hB hpos)]
      · rw [max_eq_left hneg, mul_zero, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hB hneg)]
    rw [hmax]
    rcases le_total 0 (B * (|u| - lam)) with hpos | hneg
    · rwa [max_eq_right hpos]
    · rwa [max_eq_left hneg]

/-- The conjugate $\bar{g}_i^*$ of `lipschitzingReg lam B` is globally $B$-Lipschitz continuous
(Section 4.1, line 1011). -/
theorem lipschitzWith_fenchelConjugate_lipschitzingReg {lam B : ℝ} (hB : 0 ≤ B) :
    LipschitzWith ⟨B, hB⟩
      (fun u ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (lipschitzingReg lam B) u).toReal) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simp only [fenchelConjugate_lipschitzingReg hB, EReal.toReal_coe, Real.dist_eq]
  change |B * max 0 (|u| - lam) - B * max 0 (|v| - lam)| ≤ B * |u - v|
  rw [← mul_sub, abs_mul, abs_of_nonneg hB]
  refine mul_le_mul_of_nonneg_left ?_ hB
  have hmax : |max 0 (|u| - lam) - max 0 (|v| - lam)| ≤ |(|u| - lam) - (|v| - lam)| := by
    rcases le_total 0 (|u| - lam) with hu | hu <;>
      rcases le_total 0 (|v| - lam) with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv]
      exact le_trans (by linarith) (neg_le_abs _)
    · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
      exact abs_nonneg _
  refine hmax.trans ?_
  have hsub : (|u| - lam) - (|v| - lam) = |u| - |v| := by ring
  rw [hsub]
  exact abs_abs_sub_abs_le_abs_sub u v

/-- **Monotonicity coordinate bound for Lasso / $\ell_1$-regularized problems (Section 4.1,
line 1011)**: if $f(z) \ge 0$ for all $z$, $\lambda > 0$, and $B := \lambda^{-1}(f(A\alpha^{(0)})
+ \lambda \|\alpha^{(0)}\|_1)$, then every iterate $\alpha$ with objective at most the initial
objective satisfies $|\alpha_i| \le B$ for all $i$, so $\bar{g}_i(\alpha_i) = \lambda |\alpha_i|$.
-/
theorem lasso_iterate_coord_bound {ι : Type*} {H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} (hf : ∀ z, 0 ≤ f z) (a : ι → H) {lam : ℝ} (hlam : 0 < lam)
    (α₀ α : ι → ℝ)
    (hmono : f (∑ i, α i • a i) + lam * ∑ i, |α i| ≤
      f (∑ i, α₀ i • a i) + lam * ∑ i, |α₀ i|) :
    let B := (f (∑ i, α₀ i • a i) + lam * ∑ i, |α₀ i|) / lam
    (∀ i, |α i| ≤ B) ∧ ∀ i, lipschitzingReg lam B (α i) = ((lam * |α i| : ℝ) : EReal) := by
  intro B
  have hcoord : ∀ i, |α i| ≤ B := fun i ↦ by
    have hle_sum : |α i| ≤ ∑ j, |α j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (α j)) (Finset.mem_univ i)
    have hmul : |α i| * lam ≤ f (∑ j, α₀ j • a j) + lam * ∑ j, |α₀ j| := by
      calc |α i| * lam = lam * |α i| := mul_comm _ _
        _ ≤ lam * ∑ j, |α j| := mul_le_mul_of_nonneg_left hle_sum hlam.le
        _ ≤ f (∑ j, α j • a j) + lam * ∑ j, |α j| := le_add_of_nonneg_left (hf _)
        _ ≤ f (∑ j, α₀ j • a j) + lam * ∑ j, |α₀ j| := hmono
    exact (le_div_iff₀ hlam).mpr hmul
  exact ⟨hcoord, fun i ↦ lipschitzingReg_of_abs_le (hcoord i)⟩

/-- Coordinate-wise duality gap formula for modified Lasso and sparse logistic regression
(Section 4.1, eq. `(21)`, `adaptive-CD-aistats.tex:1025-1030`). -/
theorem lasso_coordDualityGap_eq {ι : Type*} {H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : PrimalDualSetup ι H) {lam B : ℝ} (hB : 0 ≤ B)
    {i : ι} (hgi : P.g i = lipschitzingReg lam B)
    {α : ι → ℝ} (hαi : |α i| ≤ B) :
    (coordDualityGap P α i).toReal =
      B * max 0 (|⟪P.a i, dualMap P α⟫_ℝ| - lam) + lam * |α i| +
        α i * ⟪P.a i, dualMap P α⟫_ℝ := by
  rw [coordDualityGap_apply, VariationalAnalysis.fenchelYoungGap_apply, hgi,
    lipschitzingReg_of_abs_le hαi, fenchelConjugate_lipschitzingReg hB,
    innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  simp only [abs_neg, ← EReal.coe_add, ← EReal.coe_sub, EReal.toReal_coe]
  ring

/-- Total duality gap decomposition for modified Lasso and sparse logistic regression
(Section 4.1, eq. `(21)`, `adaptive-CD-aistats.tex:1025-1030`). -/
theorem lasso_primalDualityGap_eq {ι : Type*} {H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : PrimalDualSetup ι H) {lam B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i, P.g i = lipschitzingReg lam B)
    {α : ι → ℝ} (hα : ∀ i, |α i| ≤ B) :
    (primalDualityGap P α).toReal =
      ∑ i, (B * max 0 (|⟪P.a i, dualMap P α⟫_ℝ| - lam) + lam * |α i| +
        α i * ⟪P.a i, dualMap P α⟫_ℝ) := by
  set w : H := dualMap P α with hw
  have hfconj : TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) w =
      ((⟪dataVec P α, w⟫_ℝ - P.f (dataVec P α) : ℝ) : EReal) := by
    rw [hw, dualMap_apply]
    exact TauCeti.fenchelConjugate_coe_grad_eq P.hf_conv (P.hf_smooth.hasFDerivAt (dataVec P α))
  have hsum_g : (∑ i, P.g i (α i)) = ((∑ i, lam * |α i| : ℝ) : EReal) := by
    simp_rw [hg, lipschitzingReg_of_abs_le (hα _)]
    exact ereal_coe_finset_sum Finset.univ _
  have hsum_conj : (∑ i, TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, w⟫_ℝ)) =
      ((∑ i, B * max 0 (|⟪P.a i, w⟫_ℝ| - lam) : ℝ) : EReal) := by
    simp_rw [hg, fenchelConjugate_lipschitzingReg hB, abs_neg]
    exact ereal_coe_finset_sum Finset.univ _
  have hinner : ⟪dataVec P α, w⟫_ℝ = ∑ i, α i * ⟪P.a i, w⟫_ℝ := by
    rw [dataVec_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]
  rw [primalDualityGap_apply, dualityGap_apply, primalObj_apply, dualObj_apply, ← hw]
  rw [hsum_g, hfconj, hsum_conj]
  simp only [← EReal.coe_add, EReal.toReal_coe]
  have cancel_f : P.f (dataVec P α) + ∑ i, lam * |α i| +
      ((⟪dataVec P α, w⟫_ℝ - P.f (dataVec P α)) + ∑ i, B * max 0 (|⟪P.a i, w⟫_ℝ| - lam)) =
      (∑ i, B * max 0 (|⟪P.a i, w⟫_ℝ| - lam) + ∑ i, lam * |α i|) + ⟪dataVec P α, w⟫_ℝ := by ring
  rw [cancel_f, hinner, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

/-- The soft-thresholding operator $s_\tau(w) := \mathrm{sign}(w) \max(0, |w| - \tau)$
(Appendix B.1, line 1561). -/
noncomputable def softThreshold (τ w : ℝ) : ℝ :=
  Real.sign w * max 0 (|w| - τ)

theorem softThreshold_def (τ w : ℝ) :
    softThreshold τ w = Real.sign w * max 0 (|w| - τ) := by rfl

theorem softThreshold_of_abs_le {τ w : ℝ} (hw : |w| ≤ τ) : softThreshold τ w = 0 := by
  unfold softThreshold
  rw [max_eq_left (sub_nonpos.mpr hw), mul_zero]

theorem softThreshold_of_lt {τ : ℝ} (hτ : 0 ≤ τ) {w : ℝ} (hw : τ < w) :
    softThreshold τ w = w - τ := by
  have hwpos : 0 < w := lt_of_le_of_lt hτ hw
  unfold softThreshold
  rw [Real.sign_of_pos hwpos, one_mul, abs_of_pos hwpos, max_eq_right (sub_nonneg.mpr hw.le)]

theorem softThreshold_of_lt_neg {τ : ℝ} (hτ : 0 ≤ τ) {w : ℝ} (hw : w < -τ) :
    softThreshold τ w = w + τ := by
  have hwneg : w < 0 := by linarith
  unfold softThreshold
  rw [Real.sign_of_neg hwneg, abs_of_neg hwneg, max_eq_right (by linarith)]
  ring

/-- **Soft-thresholding optimality (Appendix B, Algorithms 2–3 and 6–9)**: for $\tau \ge 0$,
$s_\tau(w)$ is the global minimizer of $u \mapsto \frac{1}{2}(u - w)^2 + \tau |u|$ on $\mathbb{R}$.
-/
theorem softThreshold_isMinimizer {τ : ℝ} (hτ : 0 ≤ τ) (w : ℝ) :
    IsMinOn (fun u : ℝ ↦ (1 / 2) * (u - w) ^ 2 + τ * |u|) Set.univ (softThreshold τ w) := by
  rw [isMinOn_iff]
  intro u _
  rcases lt_trichotomy τ w with hgt | rfl | hlt
  · rw [softThreshold_of_lt hτ hgt, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
    have hdiff : ((1 / 2) * (u - w) ^ 2 + τ * |u|) -
        ((1 / 2) * ((w - τ) - w) ^ 2 + τ * (w - τ)) =
        (1 / 2) * (u - (w - τ)) ^ 2 + τ * (|u| - u) := by ring
    have h1 : 0 ≤ (1 / 2) * (u - (w - τ)) ^ 2 := by positivity
    have h2 : 0 ≤ τ * (|u| - u) := mul_nonneg hτ (sub_nonneg.mpr (le_abs_self u))
    linarith
  · rw [softThreshold_of_abs_le (by simp [abs_of_nonneg hτ])]
    simp only [abs_zero, mul_zero, add_zero]
    have hdiff : ((1 / 2) * (u - τ) ^ 2 + τ * |u|) - (1 / 2) * (0 - τ) ^ 2 =
        (1 / 2) * u ^ 2 + τ * (|u| - u) := by ring
    have h1 : 0 ≤ (1 / 2) * u ^ 2 := by positivity
    have h2 : 0 ≤ τ * (|u| - u) := mul_nonneg hτ (sub_nonneg.mpr (le_abs_self u))
    linarith
  · rcases lt_trichotomy w (-τ) with hneg | rfl | hmid
    · rw [softThreshold_of_lt_neg hτ hneg, abs_of_nonpos (by linarith)]
      have hdiff : ((1 / 2) * (u - w) ^ 2 + τ * |u|) -
          ((1 / 2) * ((w + τ) - w) ^ 2 + τ * -(w + τ)) =
          (1 / 2) * (u - (w + τ)) ^ 2 + τ * (|u| + u) := by ring
      have h1 : 0 ≤ (1 / 2) * (u - (w + τ)) ^ 2 := by positivity
      have h2 : 0 ≤ τ * (|u| + u) := mul_nonneg hτ (by linarith [neg_le_abs u])
      linarith
    · rw [softThreshold_of_abs_le (by simp [abs_of_nonneg hτ])]
      simp only [abs_zero, mul_zero, add_zero]
      have hdiff : ((1 / 2) * (u - -τ) ^ 2 + τ * |u|) - (1 / 2) * (0 - -τ) ^ 2 =
          (1 / 2) * u ^ 2 + τ * (|u| + u) := by ring
      have h1 : 0 ≤ (1 / 2) * u ^ 2 := by positivity
      have h2 : 0 ≤ τ * (|u| + u) := mul_nonneg hτ (by linarith [neg_le_abs u])
      linarith
    · have habs : |w| ≤ τ := abs_le.mpr ⟨hmid.le, hlt.le⟩
      rw [softThreshold_of_abs_le habs]
      simp only [abs_zero, mul_zero, add_zero]
      have hdiff : ((1 / 2) * (u - w) ^ 2 + τ * |u|) - (1 / 2) * (0 - w) ^ 2 =
          (1 / 2) * u ^ 2 + (τ * |u| - w * u) := by ring
      have hwu : w * u ≤ τ * |u| := by
        calc w * u ≤ |w * u| := le_abs_self _
          _ = |w| * |u| := abs_mul w u
          _ ≤ τ * |u| := mul_le_mul_of_nonneg_right habs (abs_nonneg u)
      have h1 : 0 ≤ (1 / 2) * u ^ 2 := by positivity
      linarith

/-- Scaled quadratic-plus-$\ell_1$ coordinate minimization: for $L > 0$ and $\lambda \ge 0$,
$s_{\lambda / L}(\alpha_j - z_j / L)$ minimizes $u \mapsto \frac{L}{2}(u - \alpha_j)^2 +
z_j (u - \alpha_j) + \lambda |u|$ over $u \in \mathbb{R}$. -/
theorem softThreshold_isMinimizer_scaled {L lam : ℝ} (hL : 0 < L) (hlam : 0 ≤ lam)
    (αj zj : ℝ) :
    IsMinOn (fun u : ℝ ↦ (L / 2) * (u - αj) ^ 2 + zj * (u - αj) + lam * |u|) Set.univ
      (softThreshold (lam / L) (αj - zj / L)) := by
  rw [isMinOn_iff]
  intro u _
  have hmin :
      (1 / 2) * (softThreshold (lam / L) (αj - zj / L) - (αj - zj / L)) ^ 2 +
        (lam / L) * |softThreshold (lam / L) (αj - zj / L)| ≤
      (1 / 2) * (u - (αj - zj / L)) ^ 2 + (lam / L) * |u| :=
    (isMinOn_iff.mp (softThreshold_isMinimizer (div_nonneg hlam hL.le) (αj - zj / L)))
      u (Set.mem_univ u)
  have hmul := mul_le_mul_of_nonneg_left hmin hL.le
  have hLne : L ≠ 0 := hL.ne'
  have hid : ∀ x : ℝ, L * ((1 / 2) * (x - (αj - zj / L)) ^ 2 + (lam / L) * |x|) =
      (L / 2) * (x - αj) ^ 2 + zj * (x - αj) + lam * |x| + zj ^ 2 / (2 * L) := fun x ↦ by
    field_simp
    ring
  rw [hid u, hid (softThreshold (lam / L) (αj - zj / L))] at hmul
  linarith

/-- Exact dual residual formula for the Lipschitzing-trick regularizer $\bar{g}_i$
when $0 < \lambda$, $0 < B$, and $|\alpha_i| \le B$, expressed in terms of
$s := \langle a_i, w(\alpha)\rangle$. -/
theorem lasso_dualResidual_eq {ι : Type*} {H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : PrimalDualSetup ι H) {lam B : ℝ} (hlam : 0 < lam) (hB : 0 < B)
    {i : ι} (hgi : P.g i = lipschitzingReg lam B)
    {α : ι → ℝ} (hαi : |α i| ≤ B) :
    let s := ⟪P.a i, dualMap P α⟫_ℝ
    dualResidual P α i =
      if lam < s then α i + B
      else if s < -lam then B - α i
      else if s = lam then max 0 (α i)
      else if s = -lam then max 0 (-α i)
      else |α i| := by
  intro s
  let h : ℝ → ℝ := fun u ↦ B * max 0 (|u| - lam)
  have hh_conv : ConvexOn ℝ Set.univ h := by
    refine ConvexOn.smul hB.le ?_
    have hsub_conv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ |u| - lam) :=
      ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        simp only [smul_eq_mul]
        have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
          calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
            _ = a * |x| + b * |y| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        have hlam_eq : a * lam + b * lam = lam := by linear_combination lam * hab
        linarith⟩
    exact (convexOn_const 0 convex_univ).sup hsub_conv
  have hconj_eq : TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) = fun u ↦ (h u : EReal) := by
    ext u
    rw [hgi, fenchelConjugate_lipschitzingReg hB.le u]
  have hsub_eq : dualResidualSet P α i =
      TauCeti.subdifferential (innerₗ ℝ) (fun u ↦ (h u : EReal)) (-s) := by
    ext u
    rw [mem_dualResidualSet_iff, hconj_eq]
  have hα_bounds := abs_le.mp hαi
  rw [dualResidual_def, hsub_eq]
  split_ifs with h1 h2 h3 h4
  · have hd : HasDerivAt h (-B) (-s) := by
      have hev : (fun u : ℝ ↦ B * (-u - lam)) =ᶠ[nhds (-s)] h := by
        filter_upwards [eventually_lt_nhds (show -s < -lam by linarith)] with u hu
        have huneg : u < 0 := by linarith
        dsimp only [h]
        rw [abs_of_neg huneg, max_eq_right (by linarith)]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev.symm
      simpa using ((hasDerivAt_id (-s)).neg.sub_const lam).const_mul B
    rw [subdifferential_eq_singleton_of_hasDerivAt hh_conv hd]
    have hset : {d : ℝ | ∃ u ∈ ({-B} : Set ℝ), d = |u - α i|} = {|-B - α i|} := by
      ext d; simp
    rw [hset, csInf_singleton, abs_of_nonpos (by linarith)]
    ring
  · have hd : HasDerivAt h B (-s) := by
      have hev : (fun u : ℝ ↦ B * (u - lam)) =ᶠ[nhds (-s)] h := by
        filter_upwards [eventually_gt_nhds (show lam < -s by linarith)] with u hu
        have hupos : 0 < u := lt_trans hlam hu
        dsimp only [h]
        rw [abs_of_pos hupos, max_eq_right (by linarith)]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev.symm
      simpa using ((hasDerivAt_id (-s)).sub_const lam).const_mul B
    rw [subdifferential_eq_singleton_of_hasDerivAt hh_conv hd]
    have hset : {d : ℝ | ∃ u ∈ ({B} : Set ℝ), d = |u - α i|} = {|B - α i|} := by
      ext d; simp
    rw [hset, csInf_singleton, abs_of_nonneg (by linarith)]
  · have hsub_Icc : TauCeti.subdifferential (innerₗ ℝ) (fun u ↦ (h u : EReal)) (-s) =
        Set.Icc (-B) 0 := by
      ext u
      rw [TauCeti.mem_subdifferential_coe_iff]
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, h3, h,
        abs_neg, abs_of_pos hlam, sub_self, max_self, mul_zero, zero_add, Set.mem_Icc]
      refine ⟨fun hall ↦ ⟨?_, ?_⟩, fun hu x' ↦ ?_⟩
      · have hle := hall (-lam - 1)
        have habs : |-lam - 1| = lam + 1 := by
          rw [abs_of_neg (by linarith)]; ring
        rw [habs] at hle
        have hmax : max 0 (lam + 1 - lam) = 1 := by
          rw [add_sub_cancel_left, max_eq_right zero_le_one]
        rw [hmax, mul_one] at hle
        linarith
      · have hle := hall 0
        simp only [abs_zero, zero_sub, max_eq_left (by linarith : -lam ≤ 0), mul_zero,
          sub_neg_eq_add, zero_add] at hle
        nlinarith
      · rcases le_total 0 (|x'| - lam) with hpos | hneg
        · rw [max_eq_right hpos]
          rcases le_or_gt x' (-lam) with hxle | hxgt
          · have hxneg : x' < 0 := lt_of_le_of_lt hxle (by linarith)
            have h1 : x' - -lam ≤ 0 := by linarith
            have h2 : -(x' - -lam) = |x'| - lam := by
              rw [abs_of_neg hxneg]; ring
            nlinarith [hu.1]
          · have h1 : 0 ≤ x' - -lam := by linarith
            have h2 : u * (x' - -lam) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu.2 h1
            exact h2.trans (mul_nonneg hB.le hpos)
        · rw [max_eq_left hneg, mul_zero]
          have h1 : 0 ≤ x' - -lam := by
            rcases le_total 0 x' with hx0 | hx0
            · linarith
            · rw [abs_of_nonpos hx0] at hneg; linarith
          exact mul_nonpos_of_nonpos_of_nonneg hu.2 h1
    rw [hsub_Icc, sInf_image_abs_sub_Icc (by linarith)]
    split_ifs with hlt1 hlt2
    · linarith [hα_bounds.1]
    · rw [sub_zero, max_eq_right hlt2.le]
    · push Not at hlt2
      exact (max_eq_left hlt2).symm
  · have hsub_Icc : TauCeti.subdifferential (innerₗ ℝ) (fun u ↦ (h u : EReal)) (-s) =
        Set.Icc 0 B := by
      ext u
      rw [TauCeti.mem_subdifferential_coe_iff]
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, h4, neg_neg, h,
        abs_of_pos hlam, sub_self, max_self, mul_zero, zero_add, Set.mem_Icc]
      refine ⟨fun hall ↦ ⟨?_, ?_⟩, fun hu x' ↦ ?_⟩
      · have hle := hall 0
        simp only [abs_zero, zero_sub, max_eq_left (by linarith : -lam ≤ 0), mul_zero] at hle
        nlinarith
      · have hle := hall (lam + 1)
        rw [abs_of_pos (by linarith), add_sub_cancel_left, max_eq_right zero_le_one] at hle
        linarith
      · rcases le_total 0 (|x'| - lam) with hpos | hneg
        · rw [max_eq_right hpos]
          rcases le_or_gt lam x' with hxge | hxlt
          · have hxpos : 0 < x' := lt_of_lt_of_le hlam hxge
            have h1 : 0 ≤ x' - lam := by linarith
            have h2 : x' - lam = |x'| - lam := by rw [abs_of_pos hxpos]
            nlinarith [hu.2]
          · have h1 : x' - lam ≤ 0 := by linarith
            have h2 : u * (x' - lam) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.1 h1
            exact h2.trans (mul_nonneg hB.le hpos)
        · rw [max_eq_left hneg, mul_zero]
          have h1 : x' - lam ≤ 0 := by
            rcases le_total 0 x' with hx0 | hx0
            · rw [abs_of_nonneg hx0] at hneg; linarith
            · linarith
          exact mul_nonpos_of_nonneg_of_nonpos hu.1 h1
    rw [hsub_Icc, sInf_image_abs_sub_Icc hB.le]
    split_ifs with hlt1 hlt2
    · rw [zero_sub, max_eq_right (by linarith : 0 ≤ -α i)]
    · linarith [hα_bounds.2]
    · push Not at hlt1
      exact (max_eq_left (by linarith)).symm
  · push Not at h1 h2
    have hlt_pos : -s < lam := lt_of_le_of_ne (by linarith) (fun h' ↦ h4 (by linarith))
    have hgt_neg : -lam < -s := lt_of_le_of_ne (by linarith) (fun h' ↦ h3 (by linarith))
    have hd : HasDerivAt h 0 (-s) := by
      have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[nhds (-s)] h := by
        filter_upwards [eventually_lt_nhds hlt_pos, eventually_gt_nhds hgt_neg] with u hu1 hu2
        have habsu : |u| - lam ≤ 0 := by
          rw [sub_nonpos, abs_le]
          exact ⟨hu2.le, hu1.le⟩
        dsimp only [h]
        rw [max_eq_left habsu, mul_zero]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev.symm
      exact hasDerivAt_const (-s) (0 : ℝ)
    rw [subdifferential_eq_singleton_of_hasDerivAt hh_conv hd]
    have hset : {d : ℝ | ∃ u ∈ ({0} : Set ℝ), d = |u - α i|} = {|0 - α i|} := by
      ext d; simp
    rw [hset, csInf_singleton, zero_sub, abs_neg]

end Lasso

/-! ### Section 4.2: Hinge-Loss Support Vector Machine (SVM) -/

section HingeLossSVM

/-- The hinge loss $\phi_i(s) := \max(0, 1 - s y_i)$ (Section 4.2, line 1036). -/
def hingeLoss (y s : ℝ) : ℝ :=
  max 0 (1 - s * y)

theorem hingeLoss_def (y s : ℝ) : hingeLoss y s = max 0 (1 - s * y) := by rfl

theorem hingeLoss_nonneg (y s : ℝ) : 0 ≤ hingeLoss y s :=
  le_max_left 0 _

/-- The Fenchel conjugate of the hinge loss (Section 4.2, line 1050):
$\phi_i^*(u) = u y_i$ if $u y_i \in [-1, 0]$, and $+\infty$ otherwise. -/
noncomputable def hingeLossConjugate (y u : ℝ) : EReal :=
  if u * y ∈ Set.Icc (-1 : ℝ) 0 then ((u * y : ℝ) : EReal) else ⊤

theorem hingeLossConjugate_def (y u : ℝ) :
    hingeLossConjugate y u =
      if u * y ∈ Set.Icc (-1 : ℝ) 0 then ((u * y : ℝ) : EReal) else ⊤ := by rfl

@[simp]
theorem hingeLossConjugate_of_mem {y u : ℝ} (hu : u * y ∈ Set.Icc (-1 : ℝ) 0) :
    hingeLossConjugate y u = ((u * y : ℝ) : EReal) := by
  unfold hingeLossConjugate
  exact ite_eq_left_iff.mpr fun h ↦ absurd hu h

@[simp]
theorem hingeLossConjugate_of_notMem {y u : ℝ} (hu : u * y ∉ Set.Icc (-1 : ℝ) 0) :
    hingeLossConjugate y u = ⊤ := by
  unfold hingeLossConjugate
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hu

theorem hingeLossConjugate_ne_bot (y u : ℝ) : hingeLossConjugate y u ≠ ⊥ := by
  unfold hingeLossConjugate
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

theorem hingeLossConjugate_ne_top_iff (y u : ℝ) :
    hingeLossConjugate y u ≠ ⊤ ↔ u * y ∈ Set.Icc (-1 : ℝ) 0 := by
  by_cases hu : u * y ∈ Set.Icc (-1 : ℝ) 0
  · rw [hingeLossConjugate_of_mem hu]
    exact ⟨fun _ ↦ hu, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [hingeLossConjugate_of_notMem hu]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hu⟩

/-- For binary labels $y \in \{-1, +1\}$ ($y^2 = 1$), the Fenchel conjugate of
`hingeLossConjugate y` recovers the hinge loss $\phi_i(s) = \max(0, 1 - s y)$
(Section 4.2, line 1050). -/
theorem fenchelConjugate_hingeLossConjugate {y : ℝ} (hy : y ^ 2 = 1) (s : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (hingeLossConjugate y) s =
      ((hingeLoss y s : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun u ↦ ?_) ?_
  · by_cases hu : u * y ∈ Set.Icc (-1 : ℝ) 0
    · rw [hingeLossConjugate_of_mem hu, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hid : s * u - u * y = (-(u * y)) * (1 - s * y) := by
        calc s * u - u * y = u * (s - y) := by ring
          _ = u * (s * y ^ 2 - y) := by rw [hy, mul_one]
          _ = (-(u * y)) * (1 - s * y) := by ring
      rw [hid]
      have h1 : 0 ≤ -(u * y) := by linarith [hu.2]
      have h2 : -(u * y) ≤ 1 := by linarith [hu.1]
      calc (-(u * y)) * (1 - s * y) ≤ (-(u * y)) * max 0 (1 - s * y) :=
            mul_le_mul_of_nonneg_left (le_max_right 0 _) h1
        _ ≤ 1 * max 0 (1 - s * y) :=
            mul_le_mul_of_nonneg_right h2 (le_max_left 0 _)
        _ = hingeLoss y s := one_mul _
    · rw [hingeLossConjugate_of_notMem hu, EReal.sub_top]
      exact bot_le
  · have hzero : ((0 : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ ℝ) (hingeLossConjugate y) s := by
      have h := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (hingeLossConjugate y) 0 s
      have hm : (0 : ℝ) * y ∈ Set.Icc (-1 : ℝ) 0 := by simp
      simpa [hingeLossConjugate_of_mem hm] using h
    have hneg : ((1 - s * y : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ ℝ) (hingeLossConjugate y) s := by
      have h := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (hingeLossConjugate y) (-y) s
      have hm : (-y) * y ∈ Set.Icc (-1 : ℝ) 0 := by
        have : (-y) * y = -1 := by
          calc (-y) * y = -(y ^ 2) := by ring
            _ = -1 := by rw [hy]
        rw [this]
        exact ⟨le_rfl, by norm_num⟩
      rw [hingeLossConjugate_of_mem hm, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
        ← EReal.coe_sub] at h
      refine le_trans ?_ h
      rw [EReal.coe_le_coe_iff]
      have : s * (-y) - (-y) * y = y ^ 2 - s * y := by ring
      rw [this, hy]
    unfold hingeLoss
    rcases le_total 0 (1 - s * y) with hpos | hneg'
    · rwa [max_eq_right hpos]
    · rwa [max_eq_left hneg']

/-- The scaled SVM dual regularizer $g_i(\alpha_i) = \frac{1}{n} \phi_i^*(-\alpha_i)$
(Section 4.2, eq. `(22)`, `adaptive-CD-aistats.tex:1045-1047`). -/
noncomputable def svmReg (n : ℕ) (y αi : ℝ) : EReal :=
  if (-αi) * y ∈ Set.Icc (-1 : ℝ) 0 then (((-αi * y) / (n : ℝ) : ℝ) : EReal) else ⊤

theorem svmReg_def (n : ℕ) (y αi : ℝ) :
    svmReg n y αi =
      if (-αi) * y ∈ Set.Icc (-1 : ℝ) 0 then (((-αi * y) / (n : ℝ) : ℝ) : EReal) else ⊤ := by rfl

@[simp]
theorem svmReg_of_mem {n : ℕ} {y αi : ℝ} (h : αi * y ∈ Set.Icc (0 : ℝ) 1) :
    svmReg n y αi = (((-αi * y) / (n : ℝ) : ℝ) : EReal) := by
  have hm : (-αi) * y ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [h.2], by linarith [h.1]⟩
  unfold svmReg
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hm hnot

@[simp]
theorem svmReg_of_notMem {n : ℕ} {y αi : ℝ} (h : αi * y ∉ Set.Icc (0 : ℝ) 1) :
    svmReg n y αi = ⊤ := by
  have hm : (-αi) * y ∉ Set.Icc (-1 : ℝ) 0 := fun hm' ↦
    h ⟨by linarith [hm'.2], by linarith [hm'.1]⟩
  unfold svmReg
  exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hm

theorem svmReg_ne_bot (n : ℕ) (y αi : ℝ) : svmReg n y αi ≠ ⊥ := by
  unfold svmReg
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

theorem svmReg_ne_top_iff (n : ℕ) (y αi : ℝ) :
    svmReg n y αi ≠ ⊤ ↔ αi * y ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · intro hne
    by_contra h
    rw [svmReg_of_notMem h] at hne
    exact hne rfl
  · intro h
    rw [svmReg_of_mem h]
    exact EReal.coe_ne_top _

theorem svmReg_eq_mul_hingeLossConjugate {n : ℕ} (hn : 0 < n) (y αi : ℝ) :
    svmReg n y αi = (((1 / (n : ℝ) : ℝ) : EReal)) * hingeLossConjugate y (-αi) := by
  unfold svmReg hingeLossConjugate
  split_ifs with h
  · rw [← EReal.coe_mul]
    congr 1
    ring
  · have hpos : (0 : EReal) < ((1 / (n : ℝ) : ℝ) : EReal) := by
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
      positivity
    rw [EReal.mul_top_of_pos hpos]

/-- `svmReg n y` is proper for all $n \in \mathbb{N}$ and $y \in \mathbb{R}$. -/
theorem svmReg_isProperFun (n : ℕ) (y : ℝ) : IsProperFun (svmReg n y) := by
  rw [isProperFun_iff]
  exact ⟨svmReg_ne_bot n y, ⟨0, by simp⟩⟩

/-- `svmReg n y` has convex epigraph (`IsStronglyConvexWith 0`). -/
theorem svmReg_isStronglyConvexWith_zero (n : ℕ) (y : ℝ) :
    VariationalAnalysis.IsStronglyConvexWith 0 (svmReg n y) := by
  rw [VariationalAnalysis.isStronglyConvexWith_zero_iff]
  rintro ⟨x, r₁⟩ hr₁ ⟨z, r₂⟩ hr₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hr₁ hr₂ ⊢
  have hx : x * y ∈ Set.Icc (0 : ℝ) 1 := by
    by_contra h
    rw [svmReg_of_notMem h] at hr₁
    exact EReal.coe_ne_top _ (top_le_iff.mp hr₁)
  have hz : z * y ∈ Set.Icc (0 : ℝ) 1 := by
    by_contra h
    rw [svmReg_of_notMem h] at hr₂
    exact EReal.coe_ne_top _ (top_le_iff.mp hr₂)
  rw [svmReg_of_mem hx, EReal.coe_le_coe_iff] at hr₁
  rw [svmReg_of_mem hz, EReal.coe_le_coe_iff] at hr₂
  have hxz : (a * x + b * z) * y ∈ Set.Icc (0 : ℝ) 1 := by
    have hid : (a * x + b * z) * y = a * (x * y) + b * (z * y) := by ring
    rw [hid]
    refine ⟨?_, ?_⟩
    · nlinarith [hx.1, hz.1]
    · nlinarith [hx.2, hz.2]
  rw [svmReg_of_mem hxz, EReal.coe_le_coe_iff]
  have hid2 : (-((a * x + b * z)) * y) / (n : ℝ) =
      a * ((-x * y) / (n : ℝ)) + b * ((-z * y) / (n : ℝ)) := by ring
  rw [hid2]
  nlinarith

/-- For binary labels $y \in \{-1, +1\}$ ($y^2 = 1$), `svmReg n y` has $1$-bounded support. -/
theorem svmReg_hasBoundedSupport (n : ℕ) {y : ℝ} (hy : y ^ 2 = 1) :
    HasBoundedSupport 1 (svmReg n y) := by
  rw [hasBoundedSupport_iff]
  refine ⟨zero_le_one, fun u hu ↦ ?_⟩
  rw [svmReg_ne_top_iff] at hu
  rw [Real.norm_eq_abs]
  have hsq : u ^ 2 ≤ 1 := by
    have hmul : 0 ≤ u * y ∧ u * y ≤ 1 := hu
    have h1 : (u * y) ^ 2 ≤ 1 ^ 2 := by nlinarith
    have h2 : (u * y) ^ 2 = u ^ 2 := by
      calc (u * y) ^ 2 = u ^ 2 * y ^ 2 := by ring
        _ = u ^ 2 * 1 := by rw [hy]
        _ = u ^ 2 := mul_one _
    linarith
  nlinarith [sq_abs u, abs_nonneg u]

/-- For all $n \in \mathbb{N}$ and $y \in \mathbb{R}$, `svmReg n y` is lower semicontinuous. -/
theorem svmReg_lowerSemicontinuous {n : ℕ} {y : ℝ} :
    LowerSemicontinuous (svmReg n y) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  induction c using EReal.rec with
  | bot =>
    have hemp : svmReg n y ⁻¹' Set.Iic (⊥ : EReal) = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      exact not_le_of_gt (bot_lt_iff_ne_bot.mpr (svmReg_ne_bot n y x))
    rw [hemp]
    exact isClosed_empty
  | coe r =>
    have hpre : svmReg n y ⁻¹' Set.Iic (r : EReal) =
        {x : ℝ | x * y ∈ Set.Icc (0 : ℝ) 1} ∩ {x : ℝ | (-x * y) / (n : ℝ) ≤ r} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases hx : x * y ∈ Set.Icc (0 : ℝ) 1
      · rw [svmReg_of_mem hx, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
      · rw [svmReg_of_notMem hx]
        exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.coe_lt_top r)), fun h ↦ absurd h.1 hx⟩
    rw [hpre]
    exact (isClosed_Icc.preimage (continuous_id.mul continuous_const)).inter
      (isClosed_le ((continuous_id.neg.mul continuous_const).div_const _) continuous_const)
  | top => simp

/-- Exact Fenchel conjugate of `svmReg n y` for $n > 0$ and $y^2 = 1$:
$g_i^*(v) = \frac{1}{n} \phi_i(-n v)$. -/
theorem fenchelConjugate_svmReg {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : y ^ 2 = 1) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (svmReg n y) v =
      (((1 / (n : ℝ)) * hingeLoss y (-((n : ℝ) * v)) : ℝ) : EReal) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hconj := fenchelConjugate_hingeLossConjugate hy (-((n : ℝ) * v))
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun αi ↦ ?_) ?_
  · by_cases hα : αi * y ∈ Set.Icc (0 : ℝ) 1
    · rw [svmReg_of_mem hα, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hm : (-αi) * y ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
      have hterm := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (hingeLossConjugate y) (-αi)
        (-((n : ℝ) * v))
      rw [hconj, hingeLossConjugate_of_mem hm, innerₗ_apply_apply, RCLike.inner_apply,
        conj_trivial, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hterm
      have hscaled := mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hn_pos.le)
      have hid1 : (n : ℝ)⁻¹ * (-((n : ℝ) * v) * (-αi) - (-αi) * y) =
          v * αi - (-αi * y) / (n : ℝ) := by
        field_simp
      have hid2 : (n : ℝ)⁻¹ * hingeLoss y (-((n : ℝ) * v)) =
          (1 / (n : ℝ)) * hingeLoss y (-((n : ℝ) * v)) := by ring
      rwa [hid1, hid2] at hscaled
    · rw [svmReg_of_notMem hα, EReal.sub_top]
      exact bot_le
  · rw [← EReal.coe_mul_le_coe_mul_iff hn_pos, ← EReal.coe_mul]
    have hcancel : (n : ℝ) * ((1 / (n : ℝ)) * hingeLoss y (-((n : ℝ) * v))) =
        hingeLoss y (-((n : ℝ) * v)) := by
      field_simp
    rw [hcancel, ← hconj, TauCeti.fenchelConjugate_le_iff]
    intro u
    have hterm := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (svmReg n y) (-u) v
    have hmul : ((n : ℝ) : EReal) *
        (((innerₗ ℝ) (-u) v : EReal) - svmReg n y (-u)) ≤
        ((n : ℝ) : EReal) * TauCeti.fenchelConjugate (innerₗ ℝ) (svmReg n y) v :=
      (EReal.coe_mul_le_coe_mul_iff hn_pos _ _).mpr hterm
    refine le_trans ?_ hmul
    by_cases hu : u * y ∈ Set.Icc (-1 : ℝ) 0
    · have hm : (-u) * y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [hingeLossConjugate_of_mem hu, svmReg_of_mem hm]
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
        ← EReal.coe_mul, EReal.coe_le_coe_iff]
      have hid : (n : ℝ) * (v * -u - (-(-u) * y) / (n : ℝ)) =
          -((n : ℝ) * v) * u - u * y := by
        field_simp
      rw [hid]
    · rw [hingeLossConjugate_of_notMem hu, EReal.sub_top]
      exact bot_le

/-- Evaluated at the scaled dual input $v = -\frac{1}{n}\langle x_i, w\rangle$,
$g_i^*(-\langle a_i, w\rangle) = \frac{1}{n} \phi_i(\langle x_i, w\rangle)$
(Section 4.2, line 1050). -/
theorem fenchelConjugate_svmReg_scaled {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : y ^ 2 = 1) (s : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (svmReg n y) (-((1 / (n : ℝ)) * s)) =
      (((1 / (n : ℝ)) * hingeLoss y s : ℝ) : EReal) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [fenchelConjugate_svmReg hn hy]
  congr 2
  field_simp

/-- Dual objective formula for Hinge-Loss SVM (Section 4.2, line 1050):
$\mathcal{O}_B(w) = \frac{\lambda}{2}\|w\|^2 + \frac{1}{n}\sum_i \phi_i(\langle x_i, w\rangle)$
when $P.f(z) = \frac{1}{2\lambda}\|z\|^2$, $P.a_i = \frac{1}{n} x_i$, and
$P.g_i = \mathrm{svmReg}\,n\,y_i$. -/
theorem svm_dualObj_eq {ι : Type*} {H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : PrimalDualSetup ι H) (x : ι → H) (y : ι → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hy : ∀ i, (y i) ^ 2 = 1)
    (hf : ∀ z, P.f z = (1 / (2 * lam)) * ‖z‖ ^ 2)
    (ha : ∀ i, P.a i = (1 / (Fintype.card ι : ℝ)) • x i)
    (hg : ∀ i, P.g i = svmReg (Fintype.card ι) (y i))
    (w : H) :
    dualObj P w =
      (((lam / 2) * ‖w‖ ^ 2 +
        (1 / (Fintype.card ι : ℝ)) * ∑ i, hingeLoss (y i) ⟪x i, w⟫_ℝ : ℝ) : EReal) := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  have hf_eq : (fun z ↦ (P.f z : EReal)) =
      fun z ↦ ((((1 / lam) / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
    ext z; rw [hf]; congr 1; ring
  have h1 : TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) w =
      (((lam / 2) * ‖w‖ ^ 2 : ℝ) : EReal) := by
    rw [hf_eq, TauCeti.fenchelConjugate_half_mul_norm_sq (one_div_pos.mpr hlam)]
    congr 1
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp
  have h2 : (∑ i, TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, w⟫_ℝ)) =
      (((1 / (Fintype.card ι : ℝ)) * ∑ i, hingeLoss (y i) ⟪x i, w⟫_ℝ : ℝ) : EReal) := by
    have hterm : ∀ i, TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, w⟫_ℝ) =
        (((1 / (Fintype.card ι : ℝ)) * hingeLoss (y i) ⟪x i, w⟫_ℝ : ℝ) : EReal) := fun i ↦ by
      rw [hg i, ha i, real_inner_smul_left, fenchelConjugate_svmReg_scaled hn (hy i)]
    simp_rw [hterm]
    rw [ereal_coe_finset_sum Finset.univ _, Finset.mul_sum]
  rw [dualObj_apply, h1, h2, ← EReal.coe_add]

/-- Coordinate-wise duality gap for Hinge-Loss SVM (Appendix B.1, Algorithm 5, line 1638):
$G_i(\alpha) = \frac{1}{n} \big(\phi_i(\langle x_i, w(\alpha)\rangle) - \alpha_i y_i +
\alpha_i \langle x_i, w(\alpha)\rangle\big)$ whenever $\alpha_i y_i \in [0, 1]$. -/
theorem svm_coordDualityGap_eq {ι : Type*} {H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : PrimalDualSetup ι H) (x : ι → H) (y : ι → ℝ)
    {i : ι} (hyi : (y i) ^ 2 = 1)
    (hai : P.a i = (1 / (Fintype.card ι : ℝ)) • x i)
    (hgi : P.g i = svmReg (Fintype.card ι) (y i))
    {α : ι → ℝ} (hαi : α i * y i ∈ Set.Icc (0 : ℝ) 1) :
    (coordDualityGap P α i).toReal =
      (1 / (Fintype.card ι : ℝ)) *
        (hingeLoss (y i) ⟪x i, dualMap P α⟫_ℝ - α i * y i + α i * ⟪x i, dualMap P α⟫_ℝ) := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  rw [coordDualityGap_apply, VariationalAnalysis.fenchelYoungGap_apply, hgi, svmReg_of_mem hαi,
    hai, real_inner_smul_left, fenchelConjugate_svmReg_scaled hn hyi,
    innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.toReal_coe]
  ring

/-- One-dimensional clipped quadratic minimizer on $[0, 1]$: for $q > 0$,
$t^\star = \max(0, \min(1, -c / q))$ minimizes $t \mapsto \frac{q}{2} t^2 + c t$ on $[0, 1]$. -/
theorem clippedBoxQuad_isMinOn {q : ℝ} (hq : 0 < q) (c : ℝ) :
    let tStar := max (0 : ℝ) (min 1 (-c / q))
    tStar ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (q / 2) * tStar ^ 2 + c * tStar ≤ (q / 2) * t ^ 2 + c * t := by
  intro tStar
  have hmem : tStar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  refine ⟨hmem, fun t ht ↦ ?_⟩
  have hid : ((q / 2) * t ^ 2 + c * t) - ((q / 2) * tStar ^ 2 + c * tStar) =
      (q / 2) * (t - tStar) ^ 2 + (q * tStar + c) * (t - tStar) := by ring
  have hq_nonneg : 0 ≤ (q / 2) * (t - tStar) ^ 2 := by positivity
  have hgrad : 0 ≤ (q * tStar + c) * (t - tStar) := by
    rcases le_or_gt (-c / q) 0 with hle0 | hgt0
    · have ht0 : tStar = 0 := by
        dsimp only [tStar]
        rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
      have hc0 : 0 ≤ c := by
        have hmul := mul_nonpos_of_nonpos_of_nonneg hle0 hq.le
        have hcancel : (-c / q) * q = -c := div_mul_cancel₀ (-c) hq.ne'
        linarith
      rw [ht0]
      nlinarith [ht.1]
    · rcases le_or_gt (-c / q) 1 with hle1 | hgt1
      · have hteq : tStar = -c / q := by
          dsimp only [tStar]
          rw [min_eq_right hle1, max_eq_right hgt0.le]
        have hzero : q * tStar + c = 0 := by
          rw [hteq]
          field_simp [hq.ne']
          ring
        rw [hzero, zero_mul]
      · have ht1 : tStar = 1 := by
          dsimp only [tStar]
          rw [min_eq_left hgt1.le, max_eq_right zero_le_one]
        have hlt_c : q < -c := (one_lt_div hq).mp hgt1
        have hneg : q * 1 + c ≤ 0 := by linarith
        have ht_le : t - 1 ≤ 0 := by linarith [ht.2]
        rw [ht1]
        exact mul_nonneg_of_nonpos_of_nonpos hneg ht_le
  linarith

/-- **Exact clipped coordinate update for Hinge-Loss SVM (Appendix B.1, Algorithm 4, line 1623)**:
for $n > 0$, $\lambda > 0$, $x_j \ne 0$, $y_j^2 = 1$, and feasible $\alpha$
($\alpha_i y_i \in [0, 1]$), the closed-form clipped update
$\Delta \alpha_j = y_j \max\Big(0, \min\Big(1, \frac{1 - y_j \langle x_j, w(\alpha)\rangle}
{\|x_j\|^2 / (\lambda n)} + y_j \alpha_j\Big)\Big) - \alpha_j$
is an exact coordinate minimizer (`IsExactCoordStep`) of $\mathcal{O}_A$. -/
theorem svm_exactCoordStep {ι : Type*} {H : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : PrimalDualSetup ι H) (x : ι → H) (y : ι → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hy : ∀ i, (y i) ^ 2 = 1)
    (hf : ∀ z, P.f z = (1 / (2 * lam)) * ‖z‖ ^ 2)
    (ha : ∀ i, P.a i = (1 / (Fintype.card ι : ℝ)) • x i)
    (hg : ∀ i, P.g i = svmReg (Fintype.card ι) (y i))
    {α : ι → ℝ} (hα : ∀ i, α i * y i ∈ Set.Icc (0 : ℝ) 1)
    {j : ι} (hxj : x j ≠ 0) :
    let n : ℝ := (Fintype.card ι : ℝ)
    let w : H := dualMap P α
    let Δ : ℝ := y j * max 0 (min 1
      ((1 - y j * ⟪x j, w⟫_ℝ) / (‖x j‖ ^ 2 / (lam * n)) + y j * α j)) - α j
    ∀ Δ' : ℝ, primalObj P (coordUpdate α j Δ) ≤ primalObj P (coordUpdate α j Δ') := by
  intro n w Δ
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hxj_pos : 0 < ‖x j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxj)
  have hyj_sq : (y j) ^ 2 = 1 := hy j
  have hgrad_eq : ∀ z, P.gradf z = (1 / lam) • z := fun z ↦ by
    have hd1 := P.hf_smooth.hasFDerivAt z
    have hf_eq : P.f = fun u ↦ ((1 / lam) / 2) * ‖u‖ ^ 2 := by
      ext u; rw [hf u]; ring
    have hd2 := (TauCeti.hasLipschitzGrad_half_mul_norm_sq
      (H := H) (one_div_nonneg.mpr hlam.le)).hasFDerivAt z
    rw [← hf_eq] at hd2
    have hlin := hd1.unique hd2
    have hinner : ∀ v : H, ⟪P.gradf z - (1 / lam) • z, v⟫_ℝ = 0 := fun v ↦ by
      have hv := congrFun (congrArg DFunLike.coe hlin) v
      change ⟪P.gradf z, v⟫_ℝ = ⟪(1 / lam) • z, v⟫_ℝ at hv
      rw [inner_sub_left, hv, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner _))
  have hw_dataVec : w = (1 / lam) • dataVec P α := by
    change dualMap P α = (1 / lam) • dataVec P α
    rw [dualMap_apply, hgrad_eq]
  let q : ℝ := ‖x j‖ ^ 2 / (lam * n ^ 2)
  let c : ℝ := (y j * ⟪x j, w⟫_ℝ - 1) / n - q * (y j * α j)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hratio : -c / q = (1 - y j * ⟪x j, w⟫_ℝ) / (‖x j‖ ^ 2 / (lam * n)) + y j * α j := by
    dsimp only [c, q]
    have hxj_ne : ‖x j‖ ^ 2 ≠ 0 := hxj_pos.ne'
    field_simp
    ring
  let tStar : ℝ := max (0 : ℝ) (min 1 (-c / q))
  have htStar_spec := clippedBoxQuad_isMinOn hq_pos c
  have hΔ_eq : Δ = y j * tStar - α j := by
    dsimp only [Δ, tStar]
    rw [hratio]
  let constTerm : ℝ := P.f (dataVec P α) + ∑ i ∈ Finset.univ.erase j, ((-α i * y i) / n) -
    (α j / n) * ⟪x j, w⟫_ℝ + (q / 2) * (α j) ^ 2
  have hobj_formula : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      primalObj P (coordUpdate α j (y j * t - α j)) =
        (((q / 2) * t ^ 2 + c * t + constTerm : ℝ) : EReal) := fun t ht ↦ by
    have hmem_j : (coordUpdate α j (y j * t - α j) j) * y j ∈ Set.Icc (0 : ℝ) 1 := by
      rw [coordUpdate_self]
      have : (α j + (y j * t - α j)) * y j = y j ^ 2 * t := by ring
      rw [this, hyj_sq, one_mul]
      exact ht
    have hsum_g : (∑ i, P.g i (coordUpdate α j (y j * t - α j) i)) =
        (((-t / n + ∑ i ∈ Finset.univ.erase j, ((-α i * y i) / n) : ℝ) : EReal)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hg j, svmReg_of_mem hmem_j,
        coordUpdate_self]
      have hgj_val : (-((α j + (y j * t - α j))) * y j) / n = -t / n := by
        calc (-((α j + (y j * t - α j))) * y j) / n = (-(y j ^ 2) * t) / n := by ring
          _ = -t / n := by rw [hyj_sq]; ring
      rw [hgj_val]
      have herase : (∑ i ∈ Finset.univ.erase j, P.g i (coordUpdate α j (y j * t - α j) i)) =
          ((∑ i ∈ Finset.univ.erase j, ((-α i * y i) / n) : ℝ) : EReal) := by
        have hcongr : (∑ i ∈ Finset.univ.erase j, P.g i (coordUpdate α j (y j * t - α j) i)) =
            ∑ i ∈ Finset.univ.erase j, (((-α i * y i) / n : ℝ) : EReal) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          rw [coordUpdate_of_ne α hij, hg i, svmReg_of_mem (hα i)]
        rw [hcongr, ereal_coe_finset_sum]
      rw [herase, ← EReal.coe_add]
    have hdata : dataVec P (coordUpdate α j (y j * t - α j)) =
        dataVec P α + ((y j * t - α j) / n) • x j := by
      rw [dataVec_apply, dataVec_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      rw [coordUpdate_self, ha j, smul_smul, smul_smul]
      have herase : (∑ i ∈ Finset.univ.erase j, (coordUpdate α j (y j * t - α j) i) • P.a i) =
          ∑ i ∈ Finset.univ.erase j, α i • P.a i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [coordUpdate_of_ne α (Finset.mem_erase.mp hi).1]
      rw [herase]
      have hcoef : (α j + (y j * t - α j)) * (1 / n) =
          α j * (1 / n) + (y j * t - α j) / n := by ring
      change ((α j + (y j * t - α j)) * (1 / n)) • x j + _ =
        (α j * (1 / n)) • x j + _ + _
      rw [hcoef, add_smul]
      abel
    have hw_inner : (1 / lam) * ⟪dataVec P α, x j⟫_ℝ = ⟪x j, w⟫_ℝ := by
      rw [hw_dataVec, real_inner_smul_right, real_inner_comm]
    have hf_val : P.f (dataVec P (coordUpdate α j (y j * t - α j))) =
        P.f (dataVec P α) + ((y j * t - α j) / n) * ⟪x j, w⟫_ℝ +
          (q / 2) * (t - y j * α j) ^ 2 := by
      rw [hdata, hf, hf, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right]
      have hsq : ((y j * t - α j) / n) ^ 2 * ‖x j‖ ^ 2 =
          (q / 2) * (t - y j * α j) ^ 2 * (2 * lam) := by
        dsimp only [q]
        have hsq_eq : (y j * t - α j) ^ 2 = (t - y j * α j) ^ 2 := by
          calc (y j * t - α j) ^ 2 = y j ^ 2 * t ^ 2 - 2 * y j * t * α j + (α j) ^ 2 := by ring
            _ = 1 * t ^ 2 - 2 * y j * t * α j + 1 * (α j) ^ 2 := by rw [hyj_sq]; ring
            _ = t ^ 2 - 2 * y j * t * α j + y j ^ 2 * (α j) ^ 2 := by rw [hyj_sq]; ring
            _ = (t - y j * α j) ^ 2 := by ring
        rw [div_pow, hsq_eq]
        field_simp
      have hcross : 2 * (((y j * t - α j) / n) * ⟪dataVec P α, x j⟫_ℝ) =
          ((y j * t - α j) / n) * ⟪x j, w⟫_ℝ * (2 * lam) := by
        rw [← hw_inner]
        field_simp
      rw [mul_add, mul_add, hcross, hsq]
      field_simp
    rw [primalObj_apply, hf_val, hsum_g, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    dsimp only [constTerm, c]
    have hsq_expand : (t - y j * α j) ^ 2 = t ^ 2 - 2 * y j * α j * t + (α j) ^ 2 := by
      calc (t - y j * α j) ^ 2 = t ^ 2 - 2 * y j * α j * t + y j ^ 2 * (α j) ^ 2 := by ring
        _ = t ^ 2 - 2 * y j * α j * t + (α j) ^ 2 := by rw [hyj_sq, one_mul]
    rw [hsq_expand]
    ring
  intro Δ'
  rw [hΔ_eq, hobj_formula tStar htStar_spec.1]
  by_cases hfeas : (α j + Δ') * y j ∈ Set.Icc (0 : ℝ) 1
  · let t' : ℝ := (α j + Δ') * y j
    have hΔ'_eq : Δ' = y j * t' - α j := by
      dsimp only [t']
      calc Δ' = 1 * Δ' := (one_mul _).symm
        _ = y j ^ 2 * Δ' := by rw [hyj_sq]
        _ = y j * ((α j + Δ') * y j) - α j * y j ^ 2 := by ring
        _ = y j * ((α j + Δ') * y j) - α j := by rw [hyj_sq, mul_one]
    rw [hΔ'_eq, hobj_formula t' hfeas, EReal.coe_le_coe_iff]
    linarith [htStar_spec.2 t' hfeas]
  · have htop : primalObj P (coordUpdate α j Δ') = ⊤ := by
      rw [primalObj_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hg j,
        coordUpdate_self, svmReg_of_notMem hfeas]
      have herase : (∑ i ∈ Finset.univ.erase j, P.g i (coordUpdate α j Δ' i)) =
          ((∑ i ∈ Finset.univ.erase j, ((-α i * y i) / n) : ℝ) : EReal) := by
        have hcongr : (∑ i ∈ Finset.univ.erase j, P.g i (coordUpdate α j Δ' i)) =
            ∑ i ∈ Finset.univ.erase j, (((-α i * y i) / n : ℝ) : EReal) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [coordUpdate_of_ne α (Finset.mem_erase.mp hi).1, hg i, svmReg_of_mem (hα i)]
        rw [hcongr, ereal_coe_finset_sum]
      rw [herase, EReal.top_add_coe, EReal.coe_add_top]
    rw [htop]
    exact le_top

end HingeLossSVM

/-! ### Non-vacuity concrete witness (2-variable Lasso setup) -/

section NonVacuousWitness

/-- **Non-vacuity concrete witness**: an explicit two-variable Lasso `PrimalDualSetup (Fin 2)
(EuclideanSpace ℝ (Fin 2))` with nonzero data columns $a_0 = e_0$, $a_1 = e_1$, regularization
$\lambda = 1$, Lipschitzing bound $B = 2$, and inverse smoothness $\beta = 1/2$, proving all setup
hypotheses hold jointly with nontrivial support set $I_0 = \{0\}$, positive dual residual
$\kappa_0(0) = 2 > 0$, positive coordinate duality gap $G_0(0) = 6 > 0$, coherent uniform sampling,
and positive general-convexity constant $F^{(0)} = 4 > 0$. -/
theorem exists_nonvacuous_primalDualSetup :
    ∃ (P : PrimalDualSetup (Fin 2) (EuclideanSpace ℝ (Fin 2)))
      (α p : Fin 2 → ℝ),
      P.a 0 ≠ 0 ∧ P.a 1 ≠ 0 ∧
      (∀ i, |α i| ≤ P.B i) ∧
      IsCoherent P α p ∧
      supportSet P α = {0} ∧
      dualResidual P α 0 = 2 ∧
      0 < dualResidual P α 0 ∧
      dualResidual P α 1 = 0 ∧
      0 < fGenconv P α p ∧
      (coordDualityGap P α 0).toReal = 6 := by
  let H := EuclideanSpace ℝ (Fin 2)
  let a0 : H := WithLp.toLp 2 ![1, 0]
  let a1 : H := WithLp.toLp 2 ![0, 1]
  let y : H := WithLp.toLp 2 ![2, 0]
  let a : Fin 2 → H := ![a0, a1]
  let f : H → ℝ := fun z ↦ ‖z - y‖ ^ 2
  let gradf : H → H := fun z ↦ (2 : ℝ) • (z - y)
  have hf_eq : f = fun z ↦ ((2 : ℝ) / 2) * ‖z - y‖ ^ 2 := by
    ext z; dsimp only [f]; ring
  have hf_conv : ConvexOn ℝ Set.univ f := by
    rw [hf_eq]
    refine ⟨convex_univ, fun u _ v _ c d hc hd hcd ↦ ?_⟩
    have hbase := (TauCeti.convexOn_half_mul_norm_sq (H := H) (by norm_num : (0 : ℝ) ≤ 2)).2
      (Set.mem_univ (u - y)) (Set.mem_univ (v - y)) hc hd hcd
    have hlin : c • u + d • v - y = c • (u - y) + d • (v - y) := by
      calc c • u + d • v - y = c • u + d • v - (c + d) • y := by rw [hcd, one_smul]
        _ = c • (u - y) + d • (v - y) := by rw [add_smul, smul_sub, smul_sub]; abel
    simpa only [hlin] using hbase
  have hf_smooth : TauCeti.HasLipschitzGrad (1 / (1 / 2 : ℝ)) f gradf := by
    rw [TauCeti.hasLipschitzGrad_iff]
    have hbase := TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := H) (by norm_num : (0 : ℝ) ≤ 2)
    refine ⟨by norm_num, fun z ↦ ?_, fun u v ↦ ?_⟩
    · have hd0 : HasFDerivAt (fun w : H ↦ ((2 : ℝ) / 2) * ‖w‖ ^ 2)
          (innerSL ℝ ((2 : ℝ) • (z - y))) (z - y) := hbase.hasFDerivAt (z - y)
      have htrans : HasFDerivAt (fun w : H ↦ w - y) (ContinuousLinearMap.id ℝ H) z :=
        (hasFDerivAt_id z).sub_const y
      have hcomp := hd0.comp z htrans
      simpa only [Function.comp_def, hf_eq, ContinuousLinearMap.comp_id] using hcomp
    · have hsub : (2 : ℝ) • (u - y) - (2 : ℝ) • (v - y) = (2 : ℝ) • (u - v) := by
        rw [← smul_sub]; congr 1; abel
      dsimp only [gradf]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
  let P : PrimalDualSetup (Fin 2) H := {
    a := a
    f := f
    gradf := gradf
    β := 1 / 2
    hβ := by norm_num
    hf_conv := hf_conv
    hf_smooth := hf_smooth
    g := fun _ ↦ lipschitzingReg 1 2
    μ := fun _ ↦ 0
    hμ := fun _ ↦ le_rfl
    hg_proper := fun _ ↦ lipschitzingReg_isProperFun (by norm_num)
    hg_sconv := fun _ ↦ lipschitzingReg_isStronglyConvexWith_zero (by norm_num)
    B := fun _ ↦ 2
    hB_nonneg := fun _ ↦ by norm_num
    hg_supp := fun _ _ ↦ lipschitzingReg_hasBoundedSupport (by norm_num)
  }
  let α : Fin 2 → ℝ := ![0, 0]
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have ha0_ne : P.a 0 ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [P, a, a0] at h0
  have ha1_ne : P.a 1 ≠ 0 := by
    intro h
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simp [P, a, a1] at h1
  have hw_eq : dualMap P α = WithLp.toLp 2 ![-4, 0] := by
    rw [dualMap_apply, dataVec_apply]
    ext i
    change (WithLp.ofLp ((2 : ℝ) • ((∑ j : Fin 2, α j • a j) - y))) i =
      (WithLp.ofLp (WithLp.toLp 2 ![-4, 0])) i
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply]
    fin_cases i <;>
      simp [Fin.sum_univ_two, α, a, a0, a1, y]
    norm_num
  have hinner0 : ⟪P.a 0, dualMap P α⟫_ℝ = -4 := by
    rw [hw_eq]
    change ∑ i : Fin 2, (WithLp.ofLp (WithLp.toLp 2 ![-4, 0]) i) * (WithLp.ofLp a0 i) = -4
    simp [a0, Fin.sum_univ_two]
  have hinner1 : ⟪P.a 1, dualMap P α⟫_ℝ = 0 := by
    rw [hw_eq]
    change ∑ i : Fin 2, (WithLp.ofLp (WithLp.toLp 2 ![-4, 0]) i) * (WithLp.ofLp a1 i) = 0
    simp [a1, Fin.sum_univ_two]
  have hres0 : dualResidual P α 0 = 2 := by
    have h := lasso_dualResidual_eq P (lam := 1) (B := 2) (by norm_num) (by norm_num)
      (i := 0) rfl (α := α) (by simp [α])
    dsimp only at h
    rw [hinner0] at h
    norm_num [α] at h
    exact h
  have hres1 : dualResidual P α 1 = 0 := by
    have h := lasso_dualResidual_eq P (lam := 1) (B := 2) (by norm_num) (by norm_num)
      (i := 1) rfl (α := α) (by simp [α])
    dsimp only at h
    rw [hinner1] at h
    norm_num [α] at h
    exact h
  have hsupp : supportSet P α = {0} := by
    ext i
    rw [mem_supportSet_iff]
    fin_cases i <;> simp [hres0, hres1]
  have hcoh : IsCoherent P α p := by
    rw [isCoherent_iff, isProbVec_iff]
    refine ⟨⟨fun _ ↦ by norm_num, by simp [p]⟩, fun i _ ↦ ?_⟩
    fin_cases i <;> simp [p]
  have ha0_norm : ‖P.a 0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    change ∑ i : Fin 2, (WithLp.ofLp a0 i) * (WithLp.ofLp a0 i) = 1
    simp [a0, Fin.sum_univ_two]
  have hF : fGenconv P α p = 4 := by
    rw [F_genconv_def, hsupp, Finset.sum_singleton, hres0, ha0_norm]
    simp [P, p]
    norm_num
  have hgap0 : (coordDualityGap P α 0).toReal = 6 := by
    rw [lasso_coordDualityGap_eq P (lam := 1) (B := 2) (by norm_num) (i := 0) rfl
      (α := α) (by simp [α]), hinner0]
    norm_num [α]
  exact ⟨P, α, p, ha0_ne, ha1_ne, fun i ↦ by fin_cases i <;> simp [P, α],
    hcoh, hsupp, hres0, by linarith, hres1, by linarith, hgap0⟩

end NonVacuousWitness

end Papers.arxiv_1703_02518
