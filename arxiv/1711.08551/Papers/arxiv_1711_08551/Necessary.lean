module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Jen-Chih Yao, Ching-Feng
   Wen, "A note on approximate Karush-Kuhn-Tucker conditions in locally Lipschitz multiobjective
   optimization", arXiv:1711.08551v2, https://arxiv.org/abs/1711.08551v2, DOI:
   https://doi.org/10.1007/s11590-018-1261-y. Original paper copyright (c) 2017 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1711_08551.Defs
public import Papers.arxiv_1711_08551.SubdiffProperties
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
import PaperLib.Optimization.VariationalAnalysis.MordukhovichCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Necessary Optimality Conditions for Locally Lipschitz Multiobjective Problems

Formalizes Theorem 3.1 and Remarks 3.1–3.2 (on `AKKT'`, `(SGN)`, and `(SCZ)`) from Section 3 of
Tuyen–Yao–Wen (`arXiv:1711.08551v2`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_1711_08551.necessary_theorem_signFlip`: adjusted formulation of Theorem 3.1
  showing every local weak efficient solution satisfies `IsAKKTSeq`, `ConditionE1`, and
  `ConditionE2` for a sign-normalized problem `P.signFlip eps` (`eps j = ±1`).
- `Papers.arxiv_1711_08551.necessary_theorem_akkt`: AKKT necessity for the original problem `P`.
- `Papers.arxiv_1711_08551.necessary_theorem_sgn`: original-problem necessity giving `IsAKKTSeq`
  with unsigned `|tau k j|` alongside `ConditionSGN` and `ConditionE2` for signed multipliers
  `tau k j = b k * P.h j (x k)`.
- `Papers.arxiv_1711_08551.mVal_le_mPrimeVal`,
  `Papers.arxiv_1711_08551.Problem.IsAKKTPrimeSeq.isAKKTSeq`,
  `Papers.arxiv_1711_08551.Problem.IsAKKTPrime.isAKKT`,
  `Papers.arxiv_1711_08551.isAKKTPrimeSeq_iff_isAKKTSeq_of_r_zero`,
  `Papers.arxiv_1711_08551.necessary_theorem_smooth_eq`,
  `Papers.arxiv_1711_08551.necessary_theorem_smooth_eq_signFlip`: Remark 3.1 (`AKKT'` and `C^1`
  equality refinement).
- `Papers.arxiv_1711_08551.Problem.ConditionE1.conditionSGN`,
  `Papers.arxiv_1711_08551.conditionSCZ_of_conditionSGN_of_conditionE2`,
  `Papers.arxiv_1711_08551.exists_akkt_scz_not_sgn_not_e2`: Remark 3.2 (`(E1) ⇒ (SGN)`,
  `(A0)+(SGN)+(E2) ⇒ (SCZ)`, and non-converse witness on `EuclideanSpace ℝ (Fin 1)`).

## Source correspondence

- Theorem 3.1 (`OPTL-D-17-00448_R2.tex:210-315`): `necessary_theorem_signFlip`,
  `necessary_theorem_akkt`, `necessary_theorem_sgn`.
- Remark 3.1 (`OPTL-D-17-00448_R2.tex:317-337`): `mVal_le_mPrimeVal`,
  `Problem.IsAKKTPrimeSeq.isAKKTSeq`, `Problem.IsAKKTPrime.isAKKT`,
  `isAKKTPrimeSeq_iff_isAKKTSeq_of_r_zero`, `necessary_theorem_smooth_eq`,
  `necessary_theorem_smooth_eq_signFlip`.
- Remark 3.2 (`OPTL-D-17-00448_R2.tex:352-354`):
  `Problem.ConditionE1.conditionSGN`, `conditionSCZ_of_conditionSGN_of_conditionE2`,
  `exists_akkt_scz_not_sgn_not_e2`.

## Formalization Notes

See `README.md` (`## Formalization Notes`) and `Papers.arxiv_1711_08551.Errata` regarding the
per-constraint sign normalization `P.signFlip eps` in `(E1)` of Theorem 3.1 and Remark 3.1.
-/

public section

open Filter Set VariationalAnalysis Multiobjective
open scoped Topology Pointwise

namespace Papers.arxiv_1711_08551

/-! ### Private Helpers -/

private lemma isLocallyLipschitzAt_const {X : Type*} [SeminormedAddCommGroup X]
    (c : ℝ) (x : X) : IsLocallyLipschitzAt (fun _ : X ↦ c) x :=
  ⟨0, le_rfl, univ, univ_mem, fun _ _ _ _ ↦ by simp⟩

private lemma isLocallyLipschitzAt_sub_const {X : Type*} [SeminormedAddCommGroup X]
    {f : X → ℝ} {x : X} (hf : IsLocallyLipschitzAt f x) (c : ℝ) :
    IsLocallyLipschitzAt (fun z ↦ f z - c) x := by
  obtain ⟨K, hK, U, hU, hLip⟩ := hf
  refine ⟨K, hK, U, hU, fun y hy z hz ↦ ?_⟩
  simpa only [sub_sub_sub_cancel_right] using hLip y hy z hz

private lemma isLocallyLipschitzAt_finset_sum {X : Type*} [SeminormedAddCommGroup X]
    {ι : Type*} (s : Finset ι) {φ : ι → X → ℝ} {x : X}
    (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) x) :
    IsLocallyLipschitzAt (fun z ↦ ∑ l ∈ s, φ l z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocallyLipschitzAt_const 0 x
  | insert a s ha ih =>
    have hfun : (fun z ↦ ∑ l ∈ insert a s, φ l z) = φ a + fun z ↦ ∑ l ∈ s, φ l z := by
      ext z; simp [Finset.sum_insert ha]
    rw [hfun]; exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun l hl ↦ hφ l (Finset.mem_insert_of_mem hl))

private lemma isLocallyLipschitzAt_smul_fun {X : Type*} [SeminormedAddCommGroup X]
    {f : X → ℝ} {x : X} (hf : IsLocallyLipschitzAt f x) (c : ℝ) :
    IsLocallyLipschitzAt (fun z ↦ c * f z) x := by
  obtain ⟨K, hK, U, hU, hLip⟩ := hf
  refine ⟨|c| * K, mul_nonneg (abs_nonneg c) hK, U, hU, fun y hy z hz ↦ ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hLip y hy z hz) (abs_nonneg c)

private lemma isLocallyLipschitzAt_max_zero {X : Type*} [SeminormedAddCommGroup X]
    {f : X → ℝ} {x : X} (hf : IsLocallyLipschitzAt f x) :
    IsLocallyLipschitzAt (fun z ↦ max (f z) 0) x := by
  obtain ⟨K, hK, U, hU, hLip⟩ := hf
  refine ⟨K, hK, U, hU, fun y hy z hz ↦ ?_⟩
  have hmax : |max (f y) 0 - max (f z) 0| ≤ |f y - f z| := by
    rw [abs_le]
    have h1 : -(f y - f z) ≤ |f y - f z| := neg_le_abs _
    have h2 : f y - f z ≤ |f y - f z| := le_abs_self _
    have h0 : 0 ≤ |f y - f z| := abs_nonneg _
    rcases le_total (f y) 0 with hy0 | hy0 <;> rcases le_total (f z) 0 with hz0 | hz0
    · rw [max_eq_right hy0, max_eq_right hz0, sub_self]; exact ⟨by linarith, h0⟩
    · rw [max_eq_right hy0, max_eq_left hz0]; constructor <;> linarith
    · rw [max_eq_left hy0, max_eq_right hz0]; constructor <;> linarith
    · rw [max_eq_left hy0, max_eq_left hz0]; exact ⟨by linarith, h2⟩
  exact hmax.trans (hLip y hy z hz)

private lemma isLocallyLipschitzAt_sq {X : Type*} [SeminormedAddCommGroup X]
    {f : X → ℝ} {x : X} (hf : IsLocallyLipschitzAt f x) :
    IsLocallyLipschitzAt (fun z ↦ (f z) ^ 2) x := by
  have hcont : ContinuousAt f x := hf.continuousAt
  obtain ⟨K, hK, U, hU, hLip⟩ := hf
  have hbd : ∀ᶠ z in 𝓝 x, |f z| ≤ |f x| + 1 := by
    filter_upwards [hcont.eventually (Metric.ball_mem_nhds (f x) one_pos)] with z hz
    have h1 : |f z - f x| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hz
    linarith [abs_sub_abs_le_abs_sub (f z) (f x)]
  refine ⟨(2 * (|f x| + 1)) * K, by positivity, U ∩ {z | |f z| ≤ |f x| + 1},
    inter_mem hU hbd, fun y hy z hz ↦ ?_⟩
  rw [show (f y) ^ 2 - (f z) ^ 2 = (f y + f z) * (f y - f z) by ring, abs_mul]
  have hsum : |f y + f z| ≤ 2 * (|f x| + 1) := by
    calc |f y + f z| ≤ |f y| + |f z| := abs_add_le _ _
      _ ≤ (|f x| + 1) + (|f x| + 1) := add_le_add hy.2 hz.2
      _ = 2 * (|f x| + 1) := by ring
  exact (mul_le_mul hsum (hLip y hy.1 z hz.1) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → ℝ} {φ' : StrongDual ℝ X} {x : X} (hφ : HasStrictFDerivAt φ φ' x) :
    mordukhovichSubdiffReal φ x = {φ'} := by
  have hsub : HasStrictFDerivAt (fun z ↦ φ z - φ' z) (0 : StrongDual ℝ X) x := by
    simpa only [sub_self] using hφ.fun_sub φ'.hasStrictFDerivAt
  rw [mordukhovichSubdiffReal_eq_of_hasStrictFDerivAt_sub hsub]
  have hconv : ConvexOn ℝ Set.univ (fun z : X ↦ φ' z) :=
    ⟨convex_univ, fun z₁ _ z₂ _ a b _ _ _ ↦ by simp [map_add, map_smul]⟩
  rw [mordukhovichSubdiffReal_eq_frechetSubdiff_of_convexOn hconv φ'.continuous.continuousAt]
  exact φ'.hasFDerivAt.frechetSubdiff_coe_eq_singleton

private lemma hasStrictFDerivAt_half_norm_sq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (xBar x : H) :
    HasStrictFDerivAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z - xBar‖ ^ 2) (innerSL ℝ (x - xBar)) x := by
  have hsub : HasStrictFDerivAt (fun z : H ↦ z - xBar) (ContinuousLinearMap.id ℝ H) x :=
    (hasStrictFDerivAt_id x).sub_const xBar
  have hmul := ((hasStrictFDerivAt_norm_sq (x - xBar)).comp x hsub).const_mul (1 / 2 : ℝ)
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [nsmul_eq_mul]

private lemma isLocallyLipschitzAt_half_norm_sq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (xBar x : H) :
    IsLocallyLipschitzAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z - xBar‖ ^ 2) x :=
  locallyLipschitzAt_iff_isLocallyLipschitzAt.1
    (hasStrictFDerivAt_half_norm_sq_sub xBar x).locallyLipschitzAt

private lemma opNorm_innerSL_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : H) : ‖innerSL ℝ v‖ = ‖v‖ :=
  (show innerSL ℝ v = InnerProductSpace.toDual ℝ H v by ext _; rfl) ▸
    (InnerProductSpace.toDual ℝ H).norm_map v

private lemma exists_of_mem_finset_sum_set {ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (S : ι → Set M) {ξ : M} (hξ : ξ ∈ ∑ l ∈ s, S l) :
    ∃ v : ι → M, (∀ l ∈ s, v l ∈ S l) ∧ ξ = ∑ l ∈ s, v l := by
  classical
  induction s using Finset.induction_on generalizing ξ with
  | empty =>
    simp only [Finset.sum_empty, Set.mem_zero] at hξ
    exact ⟨fun _ ↦ 0, fun _ hl ↦ False.elim (Finset.notMem_empty _ hl), hξ⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hξ
    rcases Set.mem_add.1 hξ with ⟨u, hu, w, hw, rfl⟩
    obtain ⟨v, hv, rfl⟩ := ih hw
    refine ⟨Function.update v a u, fun l hl ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hl with rfl | hl'
      · simp [hu]
      · have hne : l ≠ a := fun h ↦ ha (h ▸ hl')
        simp [Function.update_of_ne hne, hv l hl']
    · rw [Finset.sum_insert ha, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun l hl ↦ by
        have hne : l ≠ a := fun h ↦ ha (h ▸ hl)
        rw [Function.update_of_ne hne]

private lemma max_zero_mul_self (t : ℝ) : max t 0 * t = (max t 0) ^ 2 := by
  rcases le_total t 0 with ht | ht
  · simp [max_eq_right ht]
  · simp [max_eq_left ht, sq]

private lemma penalized_sequence_exists {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {p m r : ℕ} [NeZero p]
    {P : Problem H p m r} {xBar : H} (hloc : P.IsLocalWeakEfficient xBar) :
    ∃ (b : ℕ → ℝ) (x : ℕ → H) (lam : ℕ → Fin p → ℝ) (mu : ℕ → Fin m → ℝ)
      (xi : ℕ → Fin p → StrongDual ℝ H) (eta : ℕ → Fin m → StrongDual ℝ H)
      (vh : ℕ → Fin r → StrongDual ℝ H),
      (∀ k, 0 < b k) ∧
      (∀ k l, 0 ≤ lam k l) ∧
      (∀ k, (∑ l, lam k l) = 1) ∧
      (∀ k i, mu k i = b k * max (P.g i (x k)) 0 ∧ 0 ≤ mu k i) ∧
      Tendsto x atTop (𝓝 xBar) ∧
      (∀ i, P.g i xBar < 0 → ∀ᶠ k in atTop, mu k i = 0) ∧
      (∀ k l, xi k l ∈ mordukhovichSubdiffReal (P.f l) (x k)) ∧
      (∀ k i, eta k i ∈ mordukhovichSubdiffReal (P.g i) (x k)) ∧
      (∀ k j, vh k j ∈
        mordukhovichSubdiffReal (fun z ↦ (b k / 2) * (P.h j z) ^ 2) (x k)) ∧
      (∀ k, (∑ l, lam k l • xi k l) + (∑ i, mu k i • eta k i) +
        (∑ j, vh k j) + innerSL ℝ (x k - xBar) = 0) ∧
      (∀ k l, P.f l (x k) - P.f l xBar + (1 / 2 : ℝ) *
        ((∑ i, mu k i * P.g i (x k)) + (∑ j, (b k * P.h j (x k)) * P.h j (x k))) ≤ 0) := by
  obtain ⟨hxBar, δ, hδ, hW⟩ := Problem.isLocalWeakEfficient_iff_exists_closedBall_pos.1 hloc
  have hf_lip : ∀ l x, IsLocallyLipschitzAt (P.f l) x := fun l x ↦
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hf_lip l) x
  have hg_lip : ∀ i x, IsLocallyLipschitzAt (P.g i) x := fun i x ↦
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hg_lip i) x
  have hh_lip : ∀ j x, IsLocallyLipschitzAt (P.h j) x := fun j x ↦
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hh_lip j) x
  let φ₀ : H → ℝ := fun y ↦
    Finset.univ.sup' Finset.univ_nonempty (fun l ↦ P.f l y - P.f l xBar)
  have hφ₀_xBar : φ₀ xBar = 0 := by
    dsimp only [φ₀]
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun l _ ↦ by simp
    · exact le_trans (by simp)
        (Finset.le_sup' (fun l : Fin p ↦ P.f l xBar - P.f l xBar) (Finset.mem_univ 0))
  have hφ₀_nonneg : ∀ y ∈ P.feasibleSet ∩ Metric.closedBall xBar δ, 0 ≤ φ₀ y := fun y hy ↦ by
    obtain ⟨l, hl⟩ := (isWeaklyEfficient_iff_exists_not_lt.1 hW).2 y hy
    exact le_trans (sub_nonneg.2 (not_lt.1 hl))
      (Finset.le_sup' (fun l : Fin p ↦ P.f l y - P.f l xBar) (Finset.mem_univ l))
  have hφ₀_cont : Continuous φ₀ := continuous_iff_continuousAt.2 fun y ↦
    (isLocallyLipschitzAt_finsetSup'_univ fun l ↦
      isLocallyLipschitzAt_sub_const (hf_lip l y) (P.f l xBar)).continuousAt
  let pen : H → ℝ := fun y ↦ (∑ i, (max (P.g i y) 0) ^ 2) + (∑ j, (P.h j y) ^ 2)
  have hpen_nonneg : ∀ y, 0 ≤ pen y := fun y ↦
    add_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hpen_xBar : pen xBar = 0 := by
    have hg0 : ∀ i, P.g i xBar ≤ 0 := (Problem.mem_feasibleSet_iff.1 hxBar).1
    have hh0 : ∀ j, P.h j xBar = 0 := (Problem.mem_feasibleSet_iff.1 hxBar).2
    simp [pen, hg0, hh0]
  have hpen_cont : Continuous pen := continuous_iff_continuousAt.2 fun y ↦
    ((isLocallyLipschitzAt_finset_sum Finset.univ fun i _ ↦
      isLocallyLipschitzAt_sq (isLocallyLipschitzAt_max_zero (hg_lip i y))).add
      (isLocallyLipschitzAt_finset_sum Finset.univ fun j _ ↦
        isLocallyLipschitzAt_sq (hh_lip j y))).continuousAt
  let φk : ℕ → H → ℝ := fun n y ↦
    φ₀ y + (((n : ℝ) + 1) / 2) * pen y + (1 / 2 : ℝ) * ‖y - xBar‖ ^ 2
  have hφk_xBar : ∀ n, φk n xBar = 0 := fun n ↦ by
    simp [φk, hφ₀_xBar, hpen_xBar]
  have hφk_cont : ∀ n, Continuous (φk n) := fun n ↦
    (hφ₀_cont.add (continuous_const.mul hpen_cont)).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  let B : Set H := Metric.closedBall xBar δ
  have hB_comp : IsCompact B := isCompact_closedBall xBar δ
  have hB_ne : B.Nonempty := ⟨xBar, Metric.mem_closedBall_self hδ.le⟩
  choose x_seq hx_mem hx_min using fun n : ℕ ↦
    hB_comp.exists_isMinOn hB_ne (hφk_cont n).continuousOn
  have hineq : ∀ n, φk n (x_seq n) ≤ 0 := fun n ↦
    (hx_min n (Metric.mem_closedBall_self hδ.le)).trans_eq (hφk_xBar n)
  obtain ⟨M, hM_mem⟩ := hB_comp.bddBelow_image hφ₀_cont.continuousOn
  have hM : ∀ y ∈ B, M ≤ φ₀ y := fun y hy ↦ hM_mem (Set.mem_image_of_mem φ₀ hy)
  have hpen_bd : ∀ n, pen (x_seq n) ≤ (2 * (-M)) * (1 / ((n : ℝ) + 1)) := fun n ↦ by
    have h1 := hineq n
    have hM_le : M ≤ φ₀ (x_seq n) := hM (x_seq n) (hx_mem n)
    have hsq_nn : 0 ≤ (1 / 2 : ℝ) * ‖x_seq n - xBar‖ ^ 2 := by positivity
    have h2 : (((n : ℝ) + 1) / 2) * pen (x_seq n) ≤ -M := by
      dsimp only [φk] at h1; linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc pen (x_seq n) = 2 * ((((n : ℝ) + 1) / 2) * pen (x_seq n)) / ((n : ℝ) + 1) := by
          field_simp
      _ ≤ (2 * (-M)) / ((n : ℝ) + 1) := by
          gcongr
      _ = (2 * (-M)) * (1 / ((n : ℝ) + 1)) := by ring
  have hpen_lim : Tendsto (fun n ↦ pen (x_seq n)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ hpen_nonneg (x_seq n)) hpen_bd
      (by simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)).const_mul (2 * (-M)))
  have hx_lim : Tendsto x_seq atTop (𝓝 xBar) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    rcases hnot with ⟨ε, hε, hfreq⟩
    have hfreq' : ∃ᶠ n in atTop, ε ≤ dist (x_seq n) xBar :=
      Filter.frequently_atTop.2 hfreq
    obtain ⟨σ, hσ, hσ_dist⟩ := Filter.extraction_of_frequently_atTop hfreq'
    obtain ⟨xTilde, hxTilde_mem, τ, hτ, hτ_lim⟩ :=
      hB_comp.tendsto_subseq (fun k ↦ hx_mem (σ k))
    have hdist_lim : Tendsto (fun k ↦ dist (x_seq (σ (τ k))) xBar) atTop
        (𝓝 (dist xTilde xBar)) :=
      hτ_lim.dist tendsto_const_nhds
    have hε_le : ε ≤ dist xTilde xBar :=
      ge_of_tendsto' hdist_lim fun k ↦ hσ_dist (τ k)
    have hxTilde_ne : xTilde ≠ xBar := fun heq ↦ by
      rw [heq, dist_self] at hε_le; linarith
    have hpen_xTilde : pen xTilde = 0 := tendsto_nhds_unique
      (hpen_cont.continuousAt.tendsto.comp hτ_lim)
      ((hpen_lim.comp hσ.tendsto_atTop).comp hτ.tendsto_atTop)
    have hxTilde_feas : xTilde ∈ P.feasibleSet := by
      have hg_zero : ∀ i, (max (P.g i xTilde) 0) ^ 2 = 0 := fun i ↦ by
        have hsum0 : (∑ i', (max (P.g i' xTilde) 0) ^ 2) = 0 := le_antisymm
          (le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
            hpen_xTilde.le) (Finset.sum_nonneg fun i' _ ↦ sq_nonneg _)
        exact Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦ sq_nonneg _) |>.1 hsum0 i
          (Finset.mem_univ i)
      have hh_zero : ∀ j, (P.h j xTilde) ^ 2 = 0 := fun j ↦ by
        have hsum0 : (∑ j', (P.h j' xTilde) ^ 2) = 0 := le_antisymm
          (le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
            hpen_xTilde.le) (Finset.sum_nonneg fun j' _ ↦ sq_nonneg _)
        exact Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ sq_nonneg _) |>.1 hsum0 j
          (Finset.mem_univ j)
      refine Problem.mem_feasibleSet_iff.2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hm : max (P.g i xTilde) 0 = 0 := sq_eq_zero_iff.1 (hg_zero i)
        exact le_trans (le_max_left _ 0) hm.le
      · exact sq_eq_zero_iff.1 (hh_zero j)
    have hφ₀_nn := hφ₀_nonneg xTilde ⟨hxTilde_feas, hxTilde_mem⟩
    have hle_sub : ∀ k, φ₀ (x_seq (σ (τ k))) +
        (1 / 2 : ℝ) * ‖x_seq (σ (τ k)) - xBar‖ ^ 2 ≤ 0 := fun k ↦ by
      have h1 := hineq (σ (τ k))
      have h2 : 0 ≤ (((σ (τ k) : ℝ) + 1) / 2) * pen (x_seq (σ (τ k))) :=
        mul_nonneg (by positivity) (hpen_nonneg _)
      dsimp only [φk] at h1; linarith
    have hcont_sub : Continuous (fun y : H ↦ φ₀ y + (1 / 2 : ℝ) * ‖y - xBar‖ ^ 2) :=
      hφ₀_cont.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    have hlim_le : φ₀ xTilde + (1 / 2 : ℝ) * ‖xTilde - xBar‖ ^ 2 ≤ 0 :=
      le_of_tendsto (hcont_sub.continuousAt.tendsto.comp hτ_lim) (Eventually.of_forall hle_sub)
    have hnorm_pos : 0 < (1 / 2 : ℝ) * ‖xTilde - xBar‖ ^ 2 := by
      have hpos : 0 < ‖xTilde - xBar‖ := norm_pos_iff.2 (sub_ne_zero.2 hxTilde_ne)
      positivity
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hx_lim.eventually (Metric.ball_mem_nhds xBar hδ))
  let b : ℕ → ℝ := fun k ↦ (k + N₀ : ℝ) + 1
  let x : ℕ → H := fun k ↦ x_seq (k + N₀)
  have hlocal : ∀ k, IsLocalMin (φk (k + N₀)) (x k) := fun k ↦ by
    have hball_mem : x k ∈ Metric.ball xBar δ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have hB_nhds : B ∈ 𝓝 (x k) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hball_mem) Metric.ball_subset_closedBall
    exact Filter.Eventually.mono hB_nhds fun y hy ↦ hx_min (k + N₀) hy
  have hdecomp : ∀ k, ∃ (lam_k : Fin p → ℝ) (xi_k : Fin p → StrongDual ℝ H)
      (eta_k : Fin m → StrongDual ℝ H) (vh_k : Fin r → StrongDual ℝ H),
      (∀ l, 0 ≤ lam_k l) ∧ (∑ l, lam_k l) = 1 ∧
      (∀ l, xi_k l ∈ mordukhovichSubdiffReal (P.f l) (x k)) ∧
      (∀ i, eta_k i ∈ mordukhovichSubdiffReal (P.g i) (x k)) ∧
      (∀ j, vh_k j ∈ mordukhovichSubdiffReal (fun z ↦ (b k / 2) * (P.h j z) ^ 2) (x k)) ∧
      (∑ l, lam_k l • xi_k l) + (∑ i, (b k * max (P.g i (x k)) 0) • eta_k i) +
        (∑ j, vh_k j) + innerSL ℝ (x k - xBar) = 0 := fun k ↦ by
    have hb_pos : 0 < b k := by dsimp only [b]; positivity
    have h0 : (0 : StrongDual ℝ H) ∈ mordukhovichSubdiffReal (φk (k + N₀)) (x k) :=
      zero_mem_mordukhovichSubdiffReal_of_isLocalMin (hlocal k)
    let Gsum : H → ℝ := fun z ↦ ∑ i, (b k / 2) * (max (P.g i z) 0) ^ 2
    let Hsum : H → ℝ := fun z ↦ ∑ j, (b k / 2) * (P.h j z) ^ 2
    let Q : H → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z - xBar‖ ^ 2
    have hφ₀_lip : IsLocallyLipschitzAt φ₀ (x k) := isLocallyLipschitzAt_finsetSup'_univ
      fun l ↦ isLocallyLipschitzAt_sub_const (hf_lip l (x k)) (P.f l xBar)
    have hgi_lip : ∀ i, IsLocallyLipschitzAt
        (fun z ↦ (b k / 2) * (max (P.g i z) 0) ^ 2) (x k) := fun i ↦
      isLocallyLipschitzAt_smul_fun
        (isLocallyLipschitzAt_sq (isLocallyLipschitzAt_max_zero (hg_lip i (x k)))) (b k / 2)
    have hhj_lip : ∀ j, IsLocallyLipschitzAt
        (fun z ↦ (b k / 2) * (P.h j z) ^ 2) (x k) := fun j ↦
      isLocallyLipschitzAt_smul_fun (isLocallyLipschitzAt_sq (hh_lip j (x k))) (b k / 2)
    have hG_lip : IsLocallyLipschitzAt Gsum (x k) :=
      isLocallyLipschitzAt_finset_sum Finset.univ fun i _ ↦ hgi_lip i
    have hH_lip : IsLocallyLipschitzAt Hsum (x k) :=
      isLocallyLipschitzAt_finset_sum Finset.univ fun j _ ↦ hhj_lip j
    have hQ_lip : IsLocallyLipschitzAt Q (x k) :=
      isLocallyLipschitzAt_half_norm_sq_sub xBar (x k)
    have hfun : φk (k + N₀) = fun z ↦ (φ₀ z + Gsum z) + (Hsum z + Q z) := by
      ext z
      dsimp only [φk, pen, Gsum, Hsum, Q, b]
      push_cast
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      ring
    rw [hfun] at h0
    have hsum1 := mordukhovichSubdiffReal_add_subset (hφ₀_lip.add hG_lip) (hH_lip.add hQ_lip) h0
    rcases Set.mem_add.1 hsum1 with ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩
    have hsum2 := mordukhovichSubdiffReal_add_subset hφ₀_lip hG_lip hu₁
    rcases Set.mem_add.1 hsum2 with ⟨vf, hvf, vg, hvg, hvg_eq⟩
    have hsum3 := mordukhovichSubdiffReal_add_subset hH_lip hQ_lip hu₂
    rcases Set.mem_add.1 hsum3 with ⟨vh, hvh, vn, hvn, hvn_eq⟩
    have hvn_eq' : vn = innerSL ℝ (x k - xBar) := by
      have hsing := mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt
        (hasStrictFDerivAt_half_norm_sq_sub xBar (x k))
      rw [hsing] at hvn
      exact hvn
    obtain ⟨lam_k, xi_k, hlam_nn, hlam_sum, _, hxi_mem, hvf_eq⟩ :=
      mordukhovichSubdiffReal_finsetSup'_subset_sum
        (fun l ↦ isLocallyLipschitzAt_sub_const (hf_lip l (x k)) (P.f l xBar)) hvf
    have hxi_mem' : ∀ l, xi_k l ∈ mordukhovichSubdiffReal (P.f l) (x k) := fun l ↦ by
      have hsub : HasStrictFDerivAt (fun z ↦ (P.f l z - P.f l xBar) - P.f l z)
          (0 : StrongDual ℝ H) (x k) := by
        have hconst : (fun z : H ↦ (P.f l z - P.f l xBar) - P.f l z) = fun _ ↦ -P.f l xBar := by
          ext z; ring
        rw [hconst]
        exact hasStrictFDerivAt_const (-P.f l xBar) (x k)
      rw [← mordukhovichSubdiffReal_eq_of_hasStrictFDerivAt_sub hsub]
      exact hxi_mem l
    have hG_sub := mordukhovichSubdiffReal_sum_subset Finset.univ (fun i _ ↦ hgi_lip i) hvg
    obtain ⟨vg_vec, hvg_vec, hvg_sum⟩ := exists_of_mem_finset_sum_set Finset.univ _ hG_sub
    have hvg_unpack : ∀ i, ∃ η : StrongDual ℝ H,
        η ∈ mordukhovichSubdiffReal (P.g i) (x k) ∧
        vg_vec i = (b k * max (P.g i (x k)) 0) • η := fun i ↦ by
      have hm := hvg_vec i (Finset.mem_univ i)
      rw [mordukhovichSubdiffReal_smul_of_pos (half_pos hb_pos),
        mordukhovichSubdiffReal_comp_sq_max_zero_eq (hg_lip i (x k))] at hm
      rcases Set.mem_smul_set.1 hm with ⟨w, hw, hwk⟩
      rcases Set.mem_smul_set.1 hw with ⟨η, hη, hwη⟩
      refine ⟨η, hη, ?_⟩
      rw [← hwk, ← hwη, smul_smul]
      congr 1
      ring
    choose eta_k heta_mem heta_eq using hvg_unpack
    have hH_sub := mordukhovichSubdiffReal_sum_subset Finset.univ (fun j _ ↦ hhj_lip j) hvh
    obtain ⟨vh_k, hvh_mem, hvh_sum⟩ := exists_of_mem_finset_sum_set Finset.univ _ hH_sub
    refine ⟨lam_k, xi_k, eta_k, vh_k, hlam_nn, hlam_sum, hxi_mem', heta_mem,
      fun j ↦ hvh_mem j (Finset.mem_univ j), ?_⟩
    have hsum_zero : vf + vg + vh + vn = 0 := by
      have h1 : vf + vg + (vh + vn) = 0 := by rw [hvg_eq, hvn_eq, hu_eq]
      rw [← add_assoc] at h1; exact h1
    calc (∑ l, lam_k l • xi_k l) + (∑ i, (b k * max (P.g i (x k)) 0) • eta_k i) +
          (∑ j, vh_k j) + innerSL ℝ (x k - xBar)
        = vf + vg + vh + vn := by
          rw [← hvf_eq, hvg_sum, hvh_sum, hvn_eq']
          congr 3
          exact Finset.sum_congr rfl fun i _ ↦ (heta_eq i).symm
      _ = 0 := hsum_zero
  choose lam xi eta vh hlam_nn hlam_sum hxi_mem heta_mem hvh_mem hstat using hdecomp
  let mu : ℕ → Fin m → ℝ := fun k i ↦ b k * max (P.g i (x k)) 0
  have hb_pos : ∀ k, 0 < b k := fun k ↦ by dsimp only [b]; positivity
  have hx_lim' : Tendsto x atTop (𝓝 xBar) := hx_lim.comp (tendsto_add_atTop_nat N₀)
  have hmu_a3 : ∀ i, P.g i xBar < 0 → ∀ᶠ k in atTop, mu k i = 0 := fun i hgi ↦ by
    have hcont_g : ContinuousAt (P.g i) xBar := (hg_lip i xBar).continuousAt
    have hev : ∀ᶠ k in atTop, P.g i (x k) < 0 :=
      (hcont_g.tendsto.comp hx_lim').eventually (Iio_mem_nhds hgi)
    refine hev.mono fun k hk ↦ ?_
    simp [mu, max_eq_right hk.le]
  have he2 : ∀ k l, P.f l (x k) - P.f l xBar + (1 / 2 : ℝ) *
      ((∑ i, mu k i * P.g i (x k)) + (∑ j, (b k * P.h j (x k)) * P.h j (x k))) ≤ 0 := fun k l ↦ by
    have h1 := hineq (k + N₀)
    have hf_le : P.f l (x k) - P.f l xBar ≤ φ₀ (x k) :=
      Finset.le_sup' (fun l' : Fin p ↦ P.f l' (x k) - P.f l' xBar) (Finset.mem_univ l)
    have hsq_nn : 0 ≤ (1 / 2 : ℝ) * ‖x k - xBar‖ ^ 2 := by positivity
    have hgi_eq : ∀ i, mu k i * P.g i (x k) = b k * (max (P.g i (x k)) 0) ^ 2 := fun i ↦ by
      dsimp only [mu]; rw [mul_assoc, max_zero_mul_self]
    have hhj_eq : ∀ j, (b k * P.h j (x k)) * P.h j (x k) = b k * (P.h j (x k)) ^ 2 := fun j ↦ by
      ring
    have hpen_eq : (1 / 2 : ℝ) * ((∑ i, mu k i * P.g i (x k)) +
        (∑ j, (b k * P.h j (x k)) * P.h j (x k))) = (((k + N₀ : ℕ) : ℝ) + 1) / 2 * pen (x k) := by
      simp_rw [hgi_eq, hhj_eq]
      dsimp only [pen, b]
      push_cast
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      ring
    dsimp only [φk] at h1
    change φ₀ (x k) + (((k + N₀ : ℕ) : ℝ) + 1) / 2 * pen (x k) +
      (1 / 2 : ℝ) * ‖x k - xBar‖ ^ 2 ≤ 0 at h1
    linarith
  exact ⟨b, x, lam, mu, xi, eta, vh, hb_pos, hlam_nn, hlam_sum,
    fun k i ↦ ⟨rfl, mul_nonneg (hb_pos k).le (le_max_right _ _)⟩, hx_lim', hmu_a3, hxi_mem,
    heta_mem, hvh_mem, hstat, he2⟩

private lemma exists_strictMono_sign_nonneg :
    ∀ (r : ℕ) (u : Fin r → ℕ → ℝ),
      ∃ (eps : Fin r → ℝ) (σ : ℕ → ℕ),
        (∀ j, eps j = 1 ∨ eps j = -1) ∧ StrictMono σ ∧
        ∀ k j, 0 ≤ eps j * u j (σ k)
  | 0, _ => ⟨Fin.elim0, id, fun j ↦ j.elim0, strictMono_id, fun _ j ↦ j.elim0⟩
  | r + 1, u => by
    obtain ⟨eps', σ', heps', hσ', hnn'⟩ :=
      exists_strictMono_sign_nonneg r (fun j ↦ u j.castSucc)
    let v : ℕ → ℝ := fun k ↦ u (Fin.last r) (σ' k)
    by_cases hfreq : ∃ᶠ k in atTop, 0 ≤ v k
    · obtain ⟨τ, hτ, hτ_nn⟩ := Filter.extraction_of_frequently_atTop hfreq
      refine ⟨Fin.snoc eps' 1, σ' ∘ τ, ?_, hσ'.comp hτ, fun k j ↦ ?_⟩
      · refine Fin.lastCases ?_ ?_
        · simp
        · intro i; simpa [Fin.snoc_castSucc] using heps' i
      · refine Fin.lastCases ?_ ?_ j
        · simpa [Fin.snoc_last] using hτ_nn k
        · intro i; simpa [Fin.snoc_castSucc] using hnn' (τ k) i
    · have hev : ∀ᶠ k in atTop, v k < 0 := by
        simpa only [Filter.not_frequently, not_le] using hfreq
      obtain ⟨M, hM⟩ := eventually_atTop.1 hev
      let τ : ℕ → ℕ := fun k ↦ k + M
      have hτ : StrictMono τ := fun a b hab ↦ Nat.add_lt_add_right hab M
      refine ⟨Fin.snoc eps' (-1), σ' ∘ τ, ?_, hσ'.comp hτ, fun k j ↦ ?_⟩
      · refine Fin.lastCases ?_ ?_
        · simp
        · intro i; simpa [Fin.snoc_castSucc] using heps' i
      · refine Fin.lastCases ?_ ?_ j
        · have hneg : v (τ k) < 0 := hM (τ k) (Nat.le_add_left M k)
          have hpos : 0 ≤ (-1 : ℝ) * v (τ k) := by linarith
          simpa [Fin.snoc_last, v] using hpos
        · intro i; simpa [Fin.snoc_castSucc] using hnn' (τ k) i

/-! ### 1. Necessary Optimality Theorems (Theorem 3.1) -/

section NecessaryTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {p m r : ℕ}

/-- Adjusted formulation of Theorem 3.1 (`OPTL-D-17-00448_R2.tex:210-315`): every local weak
efficient solution of `P` satisfies `IsAKKTSeq`, `ConditionE1`, and `ConditionE2` for a
per-constraint sign-normalized problem `P.signFlip eps` (`eps j ∈ {1, -1}`). -/
theorem necessary_theorem_signFlip [NeZero p] {P : Problem H p m r} {xBar : H}
    (hloc : P.IsLocalWeakEfficient xBar) :
    ∃ (eps : Fin r → ℝ) (x : ℕ → H) (lam : ℕ → Fin p → ℝ)
      (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ),
      (∀ j, eps j = 1 ∨ eps j = -1) ∧
      (P.signFlip eps).IsAKKTSeq xBar x lam mu tau ∧
      (P.signFlip eps).ConditionE1 x mu tau ∧
      (P.signFlip eps).ConditionE2 xBar x mu tau := by
  obtain ⟨b, x, lam, mu, xi, eta, vh, hb_pos, hlam_nn, hlam_sum, hmu_eq, hx_lim, hmu_a3,
    hxi_mem, heta_mem, hvh_mem, hstat, he2⟩ := penalized_sequence_exists hloc
  have hh_lip : ∀ j x', IsLocallyLipschitzAt (P.h j) x' := fun j x' ↦
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hh_lip j) x'
  have hgamma_ex : ∀ k j, ∃ γ : StrongDual ℝ H,
      γ ∈ P.symSubdiff j (x k) ∧ vh k j = (b k * |P.h j (x k)|) • γ := fun k j ↦ by
    have hm := hvh_mem k j
    rw [mordukhovichSubdiffReal_smul_of_pos (half_pos (hb_pos k))] at hm
    rcases Set.mem_smul_set.1 hm with ⟨w, hw, hwk⟩
    have hw_sub := mordukhovichSubdiffReal_comp_sq_subset (hh_lip j (x k)) hw
    rcases Set.mem_smul_set.1 hw_sub with ⟨γ, hγ, hw_eq⟩
    refine ⟨γ, hγ, ?_⟩
    rw [← hwk, ← hw_eq, smul_smul]
    congr 1
    ring
  choose gamma hgamma_mem hgamma_eq using hgamma_ex
  obtain ⟨eps, σ, heps, hσ, hsign⟩ := exists_strictMono_sign_nonneg r (fun j k ↦ P.h j (x k))
  let x' : ℕ → H := fun k ↦ x (σ k)
  let b' : ℕ → ℝ := fun k ↦ b (σ k)
  let lam' : ℕ → Fin p → ℝ := fun k ↦ lam (σ k)
  let mu' : ℕ → Fin m → ℝ := fun k ↦ mu (σ k)
  let tau' : ℕ → Fin r → ℝ := fun k j ↦ b' k * (eps j * P.h j (x' k))
  have hb'_pos : ∀ k, 0 < b' k := fun k ↦ hb_pos (σ k)
  have htau_eq : ∀ k j, tau' k j = b (σ k) * |P.h j (x (σ k))| := fun k j ↦ by
    have habs_eps : |eps j| = 1 := by rcases heps j with hj | hj <;> simp [hj]
    have hnn : 0 ≤ eps j * P.h j (x (σ k)) := hsign k j
    dsimp only [tau', b', x']
    congr 1
    rw [← abs_of_nonneg hnn, abs_mul, habs_eps, one_mul]
  have hx'_lim : Tendsto x' atTop (𝓝 xBar) := hx_lim.comp hσ.tendsto_atTop
  have hm_le : ∀ k,
      (P.signFlip eps).mVal (x' k) (lam' k) (mu' k) (tau' k) ≤ ‖x' k - xBar‖ := fun k ↦ by
    have hm := (P.signFlip eps).mVal_le (lam := lam' k) (mu := mu' k) (tau := tau' k)
      (fun l ↦ hxi_mem (σ k) l) (fun i ↦ heta_mem (σ k) i)
      (fun j ↦ (Problem.symSubdiff_signFlip heps j (x' k)).symm ▸ hgamma_mem (σ k) j)
    have hsum_eq : (∑ l, lam' k l • xi (σ k) l) + (∑ i, mu' k i • eta (σ k) i) +
        (∑ j, tau' k j • gamma (σ k) j) = -(innerSL ℝ (x' k - xBar)) := by
      have hsum_j : ∑ j, tau' k j • gamma (σ k) j = ∑ j, vh (σ k) j :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [htau_eq k j, ← hgamma_eq (σ k) j]
      rw [hsum_j]
      exact eq_neg_of_add_eq_zero_left (hstat (σ k))
    rw [hsum_eq, norm_neg, opNorm_innerSL_eq] at hm
    exact hm
  have hm_lim : Tendsto
      (fun k ↦ (P.signFlip eps).mVal (x' k) (lam' k) (mu' k) (tau' k)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (P.signFlip eps).mVal_nonneg _ _ _ _) hm_le
      (tendsto_iff_norm_sub_tendsto_zero.1 hx'_lim)
  refine ⟨eps, x', lam', mu', tau', heps, ?_, ?_, ?_⟩
  · refine ⟨fun k l ↦ hlam_nn (σ k) l, fun k i ↦ (hmu_eq (σ k) i).2, hx'_lim, hm_lim,
      fun k ↦ hlam_sum (σ k), fun i hgi ↦ ?_⟩
    exact hσ.tendsto_atTop.eventually (hmu_a3 i hgi)
  · exact ⟨b', b', hb'_pos, hb'_pos, fun k i ↦ hmu_eq (σ k) i,
      fun k j ↦ ⟨rfl, mul_nonneg (hb'_pos k).le (hsign k j)⟩⟩
  · intro k l
    have hsq_j : ∀ j, tau' k j * (P.signFlip eps).h j (x' k) =
        (b (σ k) * P.h j (x (σ k))) * P.h j (x (σ k)) := fun j ↦ by
      have heps_sq : eps j ^ 2 = 1 := by rcases heps j with hj | hj <;> simp [hj]
      dsimp only [tau', b', x', Problem.signFlip_h]
      calc (b (σ k) * (eps j * P.h j (x (σ k)))) * (eps j * P.h j (x (σ k)))
          = b (σ k) * (eps j ^ 2) * P.h j (x (σ k)) * P.h j (x (σ k)) := by ring
        _ = (b (σ k) * P.h j (x (σ k))) * P.h j (x (σ k)) := by rw [heps_sq, mul_one]
    simpa only [Problem.signFlip_f, Problem.signFlip_g, hsq_j] using he2 (σ k) l

/-- AKKT necessary optimality condition for the original problem `P`: every local weak efficient
solution satisfies `P.IsAKKT xBar`. -/
theorem necessary_theorem_akkt [NeZero p] {P : Problem H p m r} {xBar : H}
    (hloc : P.IsLocalWeakEfficient xBar) : P.IsAKKT xBar := by
  obtain ⟨eps, x, lam, mu, tau, heps, hakkt, _, _⟩ := necessary_theorem_signFlip hloc
  have hxBar : xBar ∈ (P.signFlip eps).feasibleSet := by
    rw [Problem.feasibleSet_signFlip heps]
    exact (Problem.isLocalWeakEfficient_iff.1 hloc).1
  exact (Problem.isAKKT_signFlip heps).1 ⟨hxBar, x, lam, mu, tau, hakkt⟩

/-- Original-problem necessary optimality theorem without sign-flipping: yields `IsAKKTSeq`
with unsigned multipliers `|tau k j|`, together with `ConditionSGN` and `ConditionE2` for the
signed multipliers `tau k j = b k * P.h j (x k)` (and `mu k i = b k * max (P.g i (x k)) 0`). -/
theorem necessary_theorem_sgn [NeZero p] {P : Problem H p m r} {xBar : H}
    (hloc : P.IsLocalWeakEfficient xBar) :
    ∃ (b : ℕ → ℝ) (x : ℕ → H) (lam : ℕ → Fin p → ℝ)
      (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ),
      (∀ k, 0 < b k) ∧
      (∀ k i, mu k i = b k * max (P.g i (x k)) 0) ∧
      (∀ k j, tau k j = b k * P.h j (x k)) ∧
      P.IsAKKTSeq xBar x lam mu (fun k j ↦ |tau k j|) ∧
      P.ConditionSGN x mu tau ∧
      P.ConditionE2 xBar x mu tau := by
  obtain ⟨b, x, lam, mu, xi, eta, vh, hb_pos, hlam_nn, hlam_sum, hmu_eq, hx_lim, hmu_a3,
    hxi_mem, heta_mem, hvh_mem, hstat, he2⟩ := penalized_sequence_exists hloc
  have hh_lip : ∀ j x', IsLocallyLipschitzAt (P.h j) x' := fun j x' ↦
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hh_lip j) x'
  have hgamma_ex : ∀ k j, ∃ γ : StrongDual ℝ H,
      γ ∈ P.symSubdiff j (x k) ∧ vh k j = (b k * |P.h j (x k)|) • γ := fun k j ↦ by
    have hm := hvh_mem k j
    rw [mordukhovichSubdiffReal_smul_of_pos (half_pos (hb_pos k))] at hm
    rcases Set.mem_smul_set.1 hm with ⟨w, hw, hwk⟩
    have hw_sub := mordukhovichSubdiffReal_comp_sq_subset (hh_lip j (x k)) hw
    rcases Set.mem_smul_set.1 hw_sub with ⟨γ, hγ, hw_eq⟩
    refine ⟨γ, hγ, ?_⟩
    rw [← hwk, ← hw_eq, smul_smul]
    congr 1
    ring
  choose gamma hgamma_mem hgamma_eq using hgamma_ex
  let tau : ℕ → Fin r → ℝ := fun k j ↦ b k * P.h j (x k)
  have htau_abs : ∀ k j, |tau k j| = b k * |P.h j (x k)| := fun k j ↦ by
    dsimp only [tau]; rw [abs_mul, abs_of_pos (hb_pos k)]
  have hm_le : ∀ k, P.mVal (x k) (lam k) (mu k) (fun j ↦ |tau k j|) ≤ ‖x k - xBar‖ := fun k ↦ by
    have hm := P.mVal_le (lam := lam k) (mu := mu k) (tau := fun j ↦ |tau k j|)
      (hxi_mem k) (heta_mem k) (hgamma_mem k)
    have hsum_eq : (∑ l, lam k l • xi k l) + (∑ i, mu k i • eta k i) +
        (∑ j, |tau k j| • gamma k j) = -(innerSL ℝ (x k - xBar)) := by
      have hsum_j : ∑ j, |tau k j| • gamma k j = ∑ j, vh k j :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [htau_abs k j, ← hgamma_eq k j]
      rw [hsum_j]
      exact eq_neg_of_add_eq_zero_left (hstat k)
    rw [hsum_eq, norm_neg, opNorm_innerSL_eq] at hm
    exact hm
  have hm_lim : Tendsto
      (fun k ↦ P.mVal (x k) (lam k) (mu k) (fun j ↦ |tau k j|)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ P.mVal_nonneg _ _ _ _) hm_le
      (tendsto_iff_norm_sub_tendsto_zero.1 hx_lim)
  refine ⟨b, x, lam, mu, tau, hb_pos, fun k i ↦ (hmu_eq k i).1, fun _ _ ↦ rfl,
    ⟨hlam_nn, fun k i ↦ (hmu_eq k i).2, hx_lim, hm_lim, hlam_sum, hmu_a3⟩, fun k ↦ ⟨?_, ?_⟩, he2⟩
  · intro i
    rw [(hmu_eq k i).1, mul_assoc, max_zero_mul_self]
    exact mul_nonneg (hb_pos k).le (sq_nonneg _)
  · intro j
    dsimp only [tau]
    rw [mul_assoc, ← sq]
    exact mul_nonneg (hb_pos k).le (sq_nonneg _)

end NecessaryTheorem

/-! ### 2. Remark on `AKKT'` and Continuously Differentiable Equalities -/

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {p m r : ℕ}

/-- Comparison between the nonsmooth residual `mVal` and the smooth-equality residual `mPrimeVal`
when all `h_j` are Fréchet differentiable at `x`. -/
theorem mVal_le_mPrimeVal {P : Problem H p m r} {x : H}
    {lam : Fin p → ℝ} {mu : Fin m → ℝ} {tau : Fin r → ℝ}
    (hh : ∀ j, DifferentiableAt ℝ (P.h j) x) :
    P.mVal x lam mu tau ≤ P.mPrimeVal x lam mu tau := by
  have hne_f : ∀ l, (mordukhovichSubdiffReal (P.f l) x).Nonempty := fun l ↦
    nonempty_mordukhovichSubdiffReal_of_isLocallyLipschitzAt
      (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hf_lip l) x)
  have hne_g : ∀ i, (mordukhovichSubdiffReal (P.g i) x).Nonempty := fun i ↦
    nonempty_mordukhovichSubdiffReal_of_isLocallyLipschitzAt
      (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hg_lip i) x)
  choose xi hxi using hne_f
  choose eta heta using hne_g
  refine le_csInf ⟨_, ⟨xi, eta, hxi, heta, rfl⟩⟩ ?_
  rintro _ ⟨xi', eta', hxi', heta', rfl⟩
  exact P.mVal_le hxi' heta' fun j ↦ Or.inl (hh j).hasFDerivAt.mem_mordukhovichSubdiffReal

/-- If all `h_j` are differentiable along `x`, then `IsAKKTPrimeSeq` implies `IsAKKTSeq`. -/
theorem Problem.IsAKKTPrimeSeq.isAKKTSeq {P : Problem H p m r} {xBar : H} {x : ℕ → H}
    {lam : ℕ → Fin p → ℝ} {mu : ℕ → Fin m → ℝ} {tau : ℕ → Fin r → ℝ}
    (hh : ∀ j k, DifferentiableAt ℝ (P.h j) (x k))
    (hakkt' : P.IsAKKTPrimeSeq xBar x lam mu tau) :
    P.IsAKKTSeq xBar x lam mu tau := by
  rcases hakkt' with ⟨hlam_nn, hmu_nn, hx, hm', hlam_sum, ha3⟩
  refine ⟨hlam_nn, hmu_nn, hx, ?_, hlam_sum, ha3⟩
  exact squeeze_zero (fun k ↦ P.mVal_nonneg _ _ _ _)
    (fun k ↦ mVal_le_mPrimeVal (fun j ↦ hh j k)) hm'

/-- If all `h_j` are everywhere differentiable, then `IsAKKTPrime` implies `IsAKKT`. -/
theorem Problem.IsAKKTPrime.isAKKT {P : Problem H p m r} {xBar : H}
    (hh : ∀ j x, DifferentiableAt ℝ (P.h j) x)
    (hakkt' : P.IsAKKTPrime xBar) :
    P.IsAKKT xBar := by
  rcases hakkt' with ⟨hxBar, x, lam, mu, tau, hseq⟩
  exact ⟨hxBar, x, lam, mu, tau, hseq.isAKKTSeq (fun j k ↦ hh j (x k))⟩

end

/-- When there are no equality constraints (`r = 0`), `mPrimeVal` equals `mVal`. -/
theorem mPrimeVal_eq_mVal_of_r_zero {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {p m : ℕ} (P : Problem H p m 0) (x : H)
    (lam : Fin p → ℝ) (mu : Fin m → ℝ) (tau : Fin 0 → ℝ) :
    P.mPrimeVal x lam mu tau = P.mVal x lam mu tau := by
  rw [Problem.mPrimeVal_def, Problem.mVal_def]
  congr 1
  ext s
  constructor
  · rintro ⟨xi, eta, hxi, heta, rfl⟩
    exact ⟨xi, eta, Fin.elim0, hxi, heta, fun j ↦ j.elim0, by simp⟩
  · rintro ⟨xi, eta, _, hxi, heta, _, rfl⟩
    exact ⟨xi, eta, hxi, heta, by simp⟩

/-- When there are no equality constraints (`r = 0`), `IsAKKTPrimeSeq` and `IsAKKTSeq` coincide. -/
theorem isAKKTPrimeSeq_iff_isAKKTSeq_of_r_zero {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {p m : ℕ} {P : Problem H p m 0} {xBar : H} {x : ℕ → H}
    {lam : ℕ → Fin p → ℝ} {mu : ℕ → Fin m → ℝ} {tau : ℕ → Fin 0 → ℝ} :
    P.IsAKKTPrimeSeq xBar x lam mu tau ↔ P.IsAKKTSeq xBar x lam mu tau := by
  simp only [Problem.isAKKTPrimeSeq_iff, Problem.isAKKTSeq_iff, mPrimeVal_eq_mVal_of_r_zero]

/-- When there are no equality constraints (`r = 0`), `IsAKKTPrime` and `IsAKKT` coincide. -/
theorem isAKKTPrime_iff_isAKKT_of_r_zero {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {p m : ℕ} {P : Problem H p m 0} {xBar : H} :
    P.IsAKKTPrime xBar ↔ P.IsAKKT xBar := by
  simp only [Problem.isAKKTPrime_iff, Problem.isAKKT_iff,
    isAKKTPrimeSeq_iff_isAKKTSeq_of_r_zero]

/-- For `C^1` equality constraints, `symSubdiff j x = {fderiv ℝ (P.h j) x, -fderiv ℝ (P.h j) x}`
(`OPTL-D-17-00448_R2.tex:321`). -/
theorem symSubdiff_eq_pair_of_contDiff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {p m r : ℕ} (P : Problem H p m r) {j : Fin r}
    (hh : ContDiff ℝ 1 (P.h j)) (x : H) :
    P.symSubdiff j x = {fderiv ℝ (P.h j) x, -fderiv ℝ (P.h j) x} := by
  have hs : HasStrictFDerivAt (P.h j) (fderiv ℝ (P.h j) x) x :=
    (hh.contDiffAt (x := x)).hasStrictFDerivAt_fderiv one_ne_zero
  rw [Problem.symSubdiff_def, mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt hs,
    mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt hs.neg, Set.union_singleton]
  exact Set.pair_comm _ _

/-- For `C^1` equality constraints, `∂(h_j^2)(x) = {2 * h_j(x) • fderiv ℝ (P.h j) x}`
(`OPTL-D-17-00448_R2.tex:319`). -/
theorem mordukhovichSubdiffReal_sq_eq_of_contDiff {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {p m r : ℕ} (P : Problem H p m r) {j : Fin r}
    (hh : ContDiff ℝ 1 (P.h j)) (x : H) :
    mordukhovichSubdiffReal (fun z ↦ (P.h j z) ^ 2) x =
      {(2 * P.h j x) • fderiv ℝ (P.h j) x} := by
  have hs : HasStrictFDerivAt (P.h j) (fderiv ℝ (P.h j) x) x :=
    (hh.contDiffAt (x := x)).hasStrictFDerivAt_fderiv one_ne_zero
  have hsq : HasStrictDerivAt (fun t : ℝ ↦ t ^ 2) (2 * P.h j x) (P.h j x) :=
    (hasStrictDerivAt_pow 2 (P.h j x)).congr_deriv (by norm_num)
  have hcomp : HasStrictFDerivAt (fun z ↦ (P.h j z) ^ 2)
      ((2 * P.h j x) • fderiv ℝ (P.h j) x) x :=
    hsq.comp_hasStrictFDerivAt x hs
  exact mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt hcomp

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {p m r : ℕ}

/-- Smooth-equality strengthening of Theorem 3.1 (Remark 3.1, `OPTL-D-17-00448_R2.tex:317-337`):
when all `h_j` are `C^1`, any local weak efficient solution satisfies `IsAKKTPrimeSeq`,
`ConditionSGN`, and `ConditionE2` with `mu k i = b k * max (P.g i (x k)) 0` and
`tau k j = b k * P.h j (x k)`. -/
theorem necessary_theorem_smooth_eq [NeZero p] {P : Problem H p m r} {xBar : H}
    (hh : ∀ j, ContDiff ℝ 1 (P.h j)) (hloc : P.IsLocalWeakEfficient xBar) :
    ∃ (b : ℕ → ℝ) (x : ℕ → H) (lam : ℕ → Fin p → ℝ)
      (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ),
      (∀ k, 0 < b k) ∧
      (∀ k i, mu k i = b k * max (P.g i (x k)) 0) ∧
      (∀ k j, tau k j = b k * P.h j (x k)) ∧
      P.IsAKKTPrimeSeq xBar x lam mu tau ∧
      P.ConditionSGN x mu tau ∧
      P.ConditionE2 xBar x mu tau := by
  obtain ⟨b, x, lam, mu, xi, eta, vh, hb_pos, hlam_nn, hlam_sum, hmu_eq, hx_lim, hmu_a3,
    hxi_mem, heta_mem, hvh_mem, hstat, he2⟩ := penalized_sequence_exists hloc
  let tau : ℕ → Fin r → ℝ := fun k j ↦ b k * P.h j (x k)
  have hvh_eq : ∀ k j, vh k j = tau k j • fderiv ℝ (P.h j) (x k) := fun k j ↦ by
    have hm := hvh_mem k j
    rw [mordukhovichSubdiffReal_smul_of_pos (half_pos (hb_pos k)),
      mordukhovichSubdiffReal_sq_eq_of_contDiff P (hh j) (x k)] at hm
    rcases Set.mem_smul_set.1 hm with ⟨w, hw, hwk⟩
    rw [Set.mem_singleton_iff] at hw
    rw [← hwk, hw, smul_smul]
    congr 1
    dsimp only [tau]; ring
  have hm_le : ∀ k, P.mPrimeVal (x k) (lam k) (mu k) (tau k) ≤ ‖x k - xBar‖ := fun k ↦ by
    have hm := P.mPrimeVal_le (lam := lam k) (mu := mu k) (tau := tau k)
      (hxi_mem k) (heta_mem k)
    have hsum_eq : (∑ l, lam k l • xi k l) + (∑ i, mu k i • eta k i) +
        (∑ j, tau k j • fderiv ℝ (P.h j) (x k)) = -(innerSL ℝ (x k - xBar)) := by
      have hsum_j : ∑ j, tau k j • fderiv ℝ (P.h j) (x k) = ∑ j, vh k j :=
        Finset.sum_congr rfl fun j _ ↦ (hvh_eq k j).symm
      rw [hsum_j]
      exact eq_neg_of_add_eq_zero_left (hstat k)
    rw [hsum_eq, norm_neg, opNorm_innerSL_eq] at hm
    exact hm
  have hm_lim : Tendsto (fun k ↦ P.mPrimeVal (x k) (lam k) (mu k) (tau k)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ P.mPrimeVal_nonneg _ _ _ _) hm_le
      (tendsto_iff_norm_sub_tendsto_zero.1 hx_lim)
  refine ⟨b, x, lam, mu, tau, hb_pos, fun k i ↦ (hmu_eq k i).1, fun _ _ ↦ rfl,
    ⟨hlam_nn, fun k i ↦ (hmu_eq k i).2, hx_lim, hm_lim, hlam_sum, hmu_a3⟩, fun k ↦ ⟨?_, ?_⟩, he2⟩
  · intro i
    rw [(hmu_eq k i).1, mul_assoc, max_zero_mul_self]
    exact mul_nonneg (hb_pos k).le (sq_nonneg _)
  · intro j
    dsimp only [tau]
    rw [mul_assoc, ← sq]
    exact mul_nonneg (hb_pos k).le (sq_nonneg _)

/-- Sign-normalized `C^1` strengthening: when all `h_j` are `C^1`, `(P.signFlip eps)`
simultaneously satisfies `IsAKKTPrimeSeq`, `ConditionE1`, and `ConditionE2`. -/
theorem necessary_theorem_smooth_eq_signFlip [NeZero p] {P : Problem H p m r} {xBar : H}
    (hh : ∀ j, ContDiff ℝ 1 (P.h j)) (hloc : P.IsLocalWeakEfficient xBar) :
    ∃ (eps : Fin r → ℝ) (x : ℕ → H) (lam : ℕ → Fin p → ℝ)
      (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ),
      (∀ j, eps j = 1 ∨ eps j = -1) ∧
      (P.signFlip eps).IsAKKTPrimeSeq xBar x lam mu tau ∧
      (P.signFlip eps).ConditionE1 x mu tau ∧
      (P.signFlip eps).ConditionE2 xBar x mu tau := by
  obtain ⟨b, x, lam, mu, tau, hb_pos, hmu_eq, htau_eq, hakkt', _, he2⟩ :=
    necessary_theorem_smooth_eq hh hloc
  obtain ⟨eps, σ, heps, hσ, hsign⟩ := exists_strictMono_sign_nonneg r (fun j k ↦ P.h j (x k))
  let x' : ℕ → H := fun k ↦ x (σ k)
  let b' : ℕ → ℝ := fun k ↦ b (σ k)
  let lam' : ℕ → Fin p → ℝ := fun k ↦ lam (σ k)
  let mu' : ℕ → Fin m → ℝ := fun k ↦ mu (σ k)
  let tau' : ℕ → Fin r → ℝ := fun k j ↦ eps j * tau (σ k) j
  have hgrad : ∀ k j, tau' k j • fderiv ℝ ((P.signFlip eps).h j) (x' k) =
      tau (σ k) j • fderiv ℝ (P.h j) (x (σ k)) := fun k j ↦ by
    have hfun : (P.signFlip eps).h j = fun z ↦ eps j * P.h j z := rfl
    have hdf : fderiv ℝ ((P.signFlip eps).h j) (x' k) = eps j • fderiv ℝ (P.h j) (x' k) := by
      have hs : HasFDerivAt (P.h j) (fderiv ℝ (P.h j) (x' k)) (x' k) :=
        ((hh j).differentiable one_ne_zero (x' k)).hasFDerivAt
      simpa only [hfun] using (hs.const_mul (eps j)).fderiv
    have heps_sq : eps j * eps j = 1 := by rcases heps j with hj | hj <;> simp [hj]
    rw [hdf, smul_smul]
    dsimp only [tau', x']
    rw [show eps j * tau (σ k) j * eps j = (eps j * eps j) * tau (σ k) j by ring,
      heps_sq, one_mul]
  have hm_eq : ∀ k, (P.signFlip eps).mPrimeVal (x' k) (lam' k) (mu' k) (tau' k) =
      P.mPrimeVal (x (σ k)) (lam (σ k)) (mu (σ k)) (tau (σ k)) := fun k ↦ by
    simp only [Problem.mPrimeVal_def, Problem.signFlip_f, Problem.signFlip_g]
    have hsum : ∑ j, tau' k j • fderiv ℝ ((P.signFlip eps).h j) (x' k) =
        ∑ j, tau (σ k) j • fderiv ℝ (P.h j) (x (σ k)) :=
      Finset.sum_congr rfl fun j _ ↦ hgrad k j
    simp_rw [hsum]
    rfl
  rcases hakkt' with ⟨hlam_nn, hmu_nn, hx_lim, hm'_lim, hlam_sum, ha3⟩
  refine ⟨eps, x', lam', mu', tau', heps,
    ⟨fun k l ↦ hlam_nn (σ k) l, fun k i ↦ hmu_nn (σ k) i, hx_lim.comp hσ.tendsto_atTop,
      (hm'_lim.comp hσ.tendsto_atTop).congr fun k ↦ (hm_eq k).symm,
      fun k ↦ hlam_sum (σ k), fun i hgi ↦ hσ.tendsto_atTop.eventually (ha3 i hgi)⟩,
    ⟨b', b', fun k ↦ hb_pos (σ k), fun k ↦ hb_pos (σ k),
      fun k i ↦ ⟨hmu_eq (σ k) i, hmu_nn (σ k) i⟩,
      fun k j ↦ ⟨by dsimp only [tau', b', x', Problem.signFlip_h]; rw [htau_eq (σ k) j]; ring,
        by dsimp only [tau', x']; rw [htau_eq (σ k) j, mul_left_comm]
           exact mul_nonneg (hb_pos (σ k)).le (hsign k j)⟩⟩,
    fun k l ↦ ?_⟩
  have hterm : ∀ j, tau' k j * (P.signFlip eps).h j (x' k) =
      tau (σ k) j * P.h j (x (σ k)) := fun j ↦ by
    have heps_sq : eps j ^ 2 = 1 := by rcases heps j with hj | hj <;> simp [hj]
    dsimp only [tau', x', Problem.signFlip_h]
    calc (eps j * tau (σ k) j) * (eps j * P.h j (x (σ k)))
        = (eps j ^ 2) * (tau (σ k) j * P.h j (x (σ k))) := by ring
      _ = tau (σ k) j * P.h j (x (σ k)) := by rw [heps_sq, one_mul]
  simpa only [Problem.signFlip_f, Problem.signFlip_g, hterm] using he2 (σ k) l

end

/-! ### 3. Remark on `(SGN)` and `(SCZ)` -/

section SGNAndSCZ

/-- Condition `(E1)` implies the sign condition `(SGN)` (`OPTL-D-17-00448_R2.tex:352`). -/
theorem Problem.ConditionE1.conditionSGN {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {p m r : ℕ} {P : Problem H p m r} {x : ℕ → H}
    {mu : ℕ → Fin m → ℝ} {tau : ℕ → Fin r → ℝ}
    (he1 : P.ConditionE1 x mu tau) : P.ConditionSGN x mu tau := by
  rcases he1 with ⟨b, c, hb, hc, hmu, htau⟩
  intro k
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [(hmu k i).1, mul_assoc, max_zero_mul_self]
    exact mul_nonneg (hb k).le (sq_nonneg _)
  · rw [(htau k j).1, mul_assoc, ← sq]
    exact mul_nonneg (hc k).le (sq_nonneg _)

/-- Conditions `(A0)` (via `x k → xBar`), `(SGN)`, and `(E2)` imply `(SCZ)`
(`OPTL-D-17-00448_R2.tex:352-353`). -/
theorem conditionSCZ_of_conditionSGN_of_conditionE2 {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {p m r : ℕ} [NeZero p] {P : Problem H p m r} {xBar : H} {x : ℕ → H}
    {mu : ℕ → Fin m → ℝ} {tau : ℕ → Fin r → ℝ}
    (hx : Tendsto x atTop (𝓝 xBar))
    (hsgn : P.ConditionSGN x mu tau)
    (he2 : P.ConditionE2 xBar x mu tau) :
    P.ConditionSCZ x mu tau := by
  let s : ℕ → ℝ := fun k ↦ (∑ i, mu k i * P.g i (x k)) + (∑ j, tau k j * P.h j (x k))
  have hs_nn : ∀ k, 0 ≤ s k := fun k ↦
    add_nonneg (Finset.sum_nonneg fun i _ ↦ (hsgn k).1 i)
      (Finset.sum_nonneg fun j _ ↦ (hsgn k).2 j)
  have hs_le : ∀ k, s k ≤ 2 * (P.f 0 xBar - P.f 0 (x k)) := fun k ↦ by
    have h0 := he2 k 0
    dsimp only [s]; linarith
  have hcont : ContinuousAt (P.f 0) xBar :=
    (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (P.hf_lip 0) xBar).continuousAt
  have hlim : Tendsto (fun k ↦ 2 * (P.f 0 xBar - P.f 0 (x k))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ P.f 0 (x k)) atTop (𝓝 (P.f 0 xBar)) := hcont.tendsto.comp hx
    simpa only [sub_self, mul_zero] using
      (tendsto_const_nhds (x := P.f 0 xBar).sub h0).const_mul 2
  exact squeeze_zero hs_nn hs_le hlim

/-- Non-converse witness for `OPTL-D-17-00448_R2.tex:353-354`: `IsAKKTSeq` and `ConditionSCZ` can
hold at a global weak efficient solution `xBar` while both `ConditionSGN` and `ConditionE2` fail.
-/
theorem exists_akkt_scz_not_sgn_not_e2 :
    ∃ (P : Problem (EuclideanSpace ℝ (Fin 1)) 1 1 0) (xBar : EuclideanSpace ℝ (Fin 1))
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (lam : ℕ → Fin 1 → ℝ)
      (mu : ℕ → Fin 1 → ℝ) (tau : ℕ → Fin 0 → ℝ),
      P.IsWeakEfficient xBar ∧
      P.IsAKKTSeq xBar x lam mu tau ∧
      P.ConditionSCZ x mu tau ∧
      ¬ P.ConditionSGN x mu tau ∧
      ¬ P.ConditionE2 xBar x mu tau := by
  let H := EuclideanSpace ℝ (Fin 1)
  let e0 : H := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let L : StrongDual ℝ H := innerSL ℝ e0
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    have h0 : e0 0 = 1 := PiLp.single_eq_same 2 0 1
    simp [h0]
  have hL_e0 : L e0 = 1 := by
    simp [L, innerSL_apply_apply, he0_norm]
  let P : Problem H 1 1 0 :=
    { f := fun _ z ↦ L z
      g := fun _ z ↦ -L z
      h := Fin.elim0
      hf_lip := fun _ ↦ L.lipschitzWith.locallyLipschitz
      hg_lip := fun _ ↦ (-L).lipschitzWith.locallyLipschitz
      hh_lip := fun j ↦ j.elim0 }
  let x : ℕ → H := fun k ↦ ((1 : ℝ) / ((k : ℝ) + 1)) • e0
  let lam : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  let mu : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  let tau : ℕ → Fin 0 → ℝ := fun _ ↦ Fin.elim0
  have hL_x : ∀ k, L (x k) = (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    dsimp only [x]; rw [L.map_smul, smul_eq_mul, hL_e0, mul_one]
  have hx_lim : Tendsto x atTop (𝓝 0) := by
    simpa only [zero_smul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0)).smul_const e0
  have hwe : P.IsWeakEfficient 0 := by
    refine Problem.isWeakEfficient_iff.2 ⟨Problem.mem_feasibleSet_iff.2 ⟨fun _ ↦ by
      simp [P], fun j ↦ j.elim0⟩, fun z hz ↦ ⟨0, ?_⟩⟩
    have hgz : P.g 0 z ≤ 0 := (Problem.mem_feasibleSet_iff.1 hz).1 0
    simp only [P, map_zero] at hgz ⊢
    linarith
  have hakkt : P.IsAKKTSeq 0 x lam mu tau := by
    refine ⟨fun _ _ ↦ zero_le_one, fun _ _ ↦ zero_le_one, hx_lim, ?_,
      fun _ ↦ by simp [lam], fun i hi ↦ by simp [P] at hi⟩
    have hm_zero : ∀ k, P.mVal (x k) (lam k) (mu k) (tau k) = 0 := fun k ↦ by
      refine le_antisymm ?_ (P.mVal_nonneg _ _ _ _)
      have hf0 : L ∈ mordukhovichSubdiffReal (P.f 0) (x k) :=
        (L.hasFDerivAt (x := x k)).mem_mordukhovichSubdiffReal
      have hg0 : (-L) ∈ mordukhovichSubdiffReal (P.g 0) (x k) :=
        ((-L).hasFDerivAt (x := x k)).mem_mordukhovichSubdiffReal
      have hm := P.mVal_le (lam := lam k) (mu := mu k) (tau := tau k) (gamma := Fin.elim0)
        (fun _ ↦ hf0) (fun _ ↦ hg0) (fun j ↦ j.elim0)
      have hzero : (∑ l : Fin 1, lam k l • L) + (∑ i : Fin 1, mu k i • (-L)) +
          (∑ j : Fin 0, tau k j • Fin.elim0 j) = 0 := by
        simp [lam, mu]
      exact hm.trans_eq (by rw [hzero, norm_zero])
    simp_rw [hm_zero]
    exact tendsto_const_nhds
  have hscz : P.ConditionSCZ x mu tau := by
    rw [Problem.conditionSCZ_iff]
    have hterm : (fun k : ℕ ↦
        (∑ i, mu k i * P.g i (x k)) + (∑ j, tau k j * P.h j (x k))) =
        fun k : ℕ ↦ -((1 : ℝ) / ((k : ℝ) + 1)) := by
      ext k; simp [P, mu, hL_x k]
    rw [hterm]
    simpa only [neg_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0)).neg
  have hnot_sgn : ¬ P.ConditionSGN x mu tau := by
    intro hsgn
    have h0 := (hsgn 0).1 0
    have hl0 : L (x 0) = 1 := by simpa using hL_x 0
    simp only [P, mu, hl0, mul_neg, mul_one, Left.nonneg_neg_iff] at h0
    linarith
  have hnot_e2 : ¬ P.ConditionE2 0 x mu tau := by
    intro he2
    have h0 := he2 0 0
    have hl0 : L (x 0) = 1 := by simpa using hL_x 0
    simp only [P, mu, hl0, map_zero, sub_zero, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, mul_neg, mul_one] at h0
    norm_num at h0
  exact ⟨P, 0, x, lam, mu, tau, hwe, hakkt, hscz, hnot_sgn, hnot_e2⟩

end SGNAndSCZ

end Papers.arxiv_1711_08551

