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
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Defs

import PaperLib.Data.EReal.Scaling
import PaperLib.Optimization.VariationalAnalysis.MordukhovichCalculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Data.EReal.Operations

/-!
# Formalization Notes: Counterexamples and Adjusted Formulations

Formalizes genuine-carrier counterexamples and adjusted formulations for the three statement
discrepancies in `OPTL-D-17-00448_R2.tex` (`arXiv:1711.08551v2`), together with a
standing-assumption non-vacuity witness under standard Lean axioms:

1. Proposition 2.1 (`OPTL-D-17-00448_R2.tex:129-130`): fails at `λ = 0` for
   `φ(x) = -√‖x‖` (continuous, hence lower semicontinuous, and finite everywhere), where
   `∂(0 · φ)(0) = {0}` while `0 • ∂φ(0) = 0 • ∅ = ∅`. Adjusted for `λ > 0`
   (`nonnegative_scaling_ereal_of_pos`) or locally Lipschitz functions
   (`nonnegative_scaling_real_of_isLocallyLipschitzAt`).
2. Proposition 2.7 (`OPTL-D-17-00448_R2.tex:165-166`): graph closedness of `∂φ` for lower
   semicontinuous `φ` fails without `φ`-attentive convergence `φ(u_k) → φ(xBar)`. Adjusted in
   `mordukhovichSubdiff_closed_of_tendsto_val`.
3. Literal `(E1)` in Theorem 3.1 (`OPTL-D-17-00448_R2.tex:210-215`) and Remark 3.1: fails without
   the per-constraint sign normalization `ε_j h_j` (`ε_j ∈ {-1, 1}`) used in lines 299–306 of the
   paper's proof. Adjusted via `Problem.signFlip`.

## Main declarations

- `Papers.arxiv_1711_08551.exists_not_nonnegative_scaling_ereal`
- `Papers.arxiv_1711_08551.nonnegative_scaling_ereal_of_pos`
- `Papers.arxiv_1711_08551.nonnegative_scaling_real_of_isLocallyLipschitzAt`
- `Papers.arxiv_1711_08551.exists_not_closed_graph_mordukhovichSubdiff_lsc`
- `Papers.arxiv_1711_08551.mordukhovichSubdiff_closed_of_tendsto_val`
- `Papers.arxiv_1711_08551.necessary_theorem_literal_E1_false`
- `Papers.arxiv_1711_08551.necessary_theorem_literal_E1_false_pos_dims`
- `Papers.arxiv_1711_08551.necessary_theorem_signFlip_repair_witness`
- `Papers.arxiv_1711_08551.exists_problem_standing_hypotheses_nonvacuous`

## Source correspondence

- Proposition 2.1 (`OPTL-D-17-00448_R2.tex:129-130`):
  `exists_not_nonnegative_scaling_ereal`, `nonnegative_scaling_ereal_of_pos`,
  `nonnegative_scaling_real_of_isLocallyLipschitzAt`.
- Proposition 2.7 (`OPTL-D-17-00448_R2.tex:165-166`):
  `exists_not_closed_graph_mordukhovichSubdiff_lsc`, `mordukhovichSubdiff_closed_of_tendsto_val`.
- Theorem 3.1 `(E1)` and Remark 3.1 (`OPTL-D-17-00448_R2.tex:210-215, 317-337`):
  `necessary_theorem_literal_E1_false`, `necessary_theorem_literal_E1_false_pos_dims`,
  `necessary_theorem_signFlip_repair_witness`.

## Formalization Notes

All three items above correspond directly to the verified statement discrepancies recorded in
`README.md` (`## Formalization Notes`).
-/

public section

open Filter Set VariationalAnalysis Multiobjective
open scoped Topology Pointwise

namespace Papers.arxiv_1711_08551

private lemma euclideanSpace_fin1_norm (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_sq_eq_abs _

private lemma euclideanSpace_fin1_eq_smul (x : EuclideanSpace ℝ (Fin 1)) :
    x = (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  fin_cases i
  simp

private lemma euclideanSpace_fin1_opNorm_le
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) :
    ‖η‖ ≤ |η (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
  conv_lhs => rw [euclideanSpace_fin1_eq_smul v]
  rw [η.map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, mul_comm,
    ← euclideanSpace_fin1_norm v]

private lemma mordukhovichSubdiff_neg_sqrt_norm_zero :
    mordukhovichSubdiff
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ((-Real.sqrt ‖x‖ : ℝ) : EReal)) 0 = ∅ := by
  let H := EuclideanSpace ℝ (Fin 1)
  let e0 : H := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    rw [euclideanSpace_fin1_norm, show e0 0 = 1 from PiLp.single_eq_same 2 0 1, abs_one]
  rw [eq_empty_iff_forall_notMem]
  intro ξ hξ
  change ξ ∈ mordukhovichSubdiffReal (fun x : H ↦ -Real.sqrt ‖x‖) 0 at hξ
  rw [mem_mordukhovichSubdiffReal_iff] at hξ
  rcases hξ with ⟨u, ε, η, hε0, hε, hu, _, hmem, hweak⟩
  have hη_eval : Tendsto (fun n ↦ η n e0) atTop (𝓝 (ξ e0)) :=
    ((WeakDual.eval_continuous e0).tendsto (WeakDual.toStrongDual.symm ξ)).comp hweak
  have hη_bd : ∀ᶠ n in atTop, ‖η n‖ ≤ |ξ e0| + 1 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hη_eval 1 zero_lt_one
    refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have hdist : |η n e0 - ξ e0| < 1 := by simpa [Real.dist_eq] using hN n hn
    have habs : |η n e0| ≤ |ξ e0| + 1 := by
      calc |η n e0| = |(η n e0 - ξ e0) + ξ e0| := by ring_nf
        _ ≤ |η n e0 - ξ e0| + |ξ e0| := abs_add_le _ _
        _ ≤ 1 + |ξ e0| := by linarith
        _ = |ξ e0| + 1 := add_comm _ _
    exact (euclideanSpace_fin1_opNorm_le (η n)).trans habs
  have hlower : ∀ n : ℕ, (1 / 3 : ℝ) ≤ (‖η n‖ + ε n + 1) * Real.sqrt ‖u n‖ := fun n ↦ by
    let M : ℝ := ‖η n‖ + ε n + 1
    have hM_ge : 1 ≤ M := by
      dsimp [M]
      linarith [norm_nonneg (η n), hε0 n]
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.1 ((mem_analyticEpsSubdiff_coe_iff.1 (hmem n)).2 1 zero_lt_one)
    by_cases hu0 : u n = 0
    · exfalso
      let t : ℝ := min (δ / 2) (1 / (4 * (M + 1) ^ 2))
      have ht_pos : 0 < t := lt_min (half_pos hδ) (by positivity)
      have ht_lt : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hsqrt_le : Real.sqrt t ≤ 1 / (2 * (M + 1)) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        calc t ≤ 1 / (4 * (M + 1) ^ 2) := min_le_right _ _
          _ = (1 / (2 * (M + 1))) ^ 2 := by field_simp; ring
      let y : H := t • e0
      have hy_dist : dist y (u n) < δ := by
        rw [hu0, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, he0_norm, mul_one]
        exact ht_lt
      have hineq := hball hy_dist
      rw [hu0, norm_zero, Real.sqrt_zero, neg_zero, zero_add, sub_zero] at hineq
      have hy_norm : ‖y‖ = t := by
        dsimp [y]
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he0_norm, mul_one]
      rw [hy_norm] at hineq
      have hηy : -‖η n‖ * t ≤ η n y := by
        have h1 : |η n y| ≤ ‖η n‖ * t := by
          simpa [Real.norm_eq_abs, hy_norm] using (η n).le_opNorm y
        linarith [(neg_abs_le (η n y))]
      have hsq : Real.sqrt t ≤ M * t := by dsimp [M]; linarith
      have ht_sq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht_pos.le).symm
      rw [ht_sq, ← mul_assoc] at hsq
      have h1 : 1 ≤ M * Real.sqrt t := by
        have hsp : 0 < Real.sqrt t := Real.sqrt_pos.2 ht_pos
        nlinarith
      have h2 : M * Real.sqrt t ≤ M * (1 / (2 * (M + 1))) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      have h3 : M * (1 / (2 * (M + 1))) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
      linarith
    · have hun_pos : 0 < ‖u n‖ := norm_pos_iff.2 hu0
      let s : ℝ := min (1 / 2) (δ / (2 * ‖u n‖))
      have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hδ (by positivity))
      have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
      have hs_norm_lt : s * ‖u n‖ < δ := by
        calc s * ‖u n‖ ≤ (δ / (2 * ‖u n‖)) * ‖u n‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hun_pos.le
          _ = δ / 2 := by field_simp [hun_pos.ne']
          _ < δ := half_lt_self hδ
      let y : H := (1 + s) • u n
      have hyu : y - u n = s • u n := by
        dsimp [y]
        rw [add_smul, one_smul, add_sub_cancel_left]
      have hy_dist : dist y (u n) < δ := by
        rw [dist_eq_norm, hyu, norm_smul, Real.norm_of_nonneg hs_pos.le]
        exact hs_norm_lt
      have hy_norm : ‖y‖ = (1 + s) * ‖u n‖ := by
        dsimp [y]
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      have hineq := hball hy_dist
      rw [hyu, hy_norm, (η n).map_smul, smul_eq_mul, norm_smul,
        Real.norm_of_nonneg hs_pos.le] at hineq
      have hsqrt_prod :
          Real.sqrt ((1 + s) * ‖u n‖) = Real.sqrt (1 + s) * Real.sqrt ‖u n‖ :=
        Real.sqrt_mul (by linarith) ‖u n‖
      rw [hsqrt_prod] at hineq
      have hηu : -‖η n‖ * ‖u n‖ ≤ η n (u n) := by
        have h1 : |η n (u n)| ≤ ‖η n‖ * ‖u n‖ := (η n).le_opNorm (u n)
        linarith [neg_abs_le (η n (u n))]
      have hdiff_sqrt :
          (Real.sqrt (1 + s) - 1) * Real.sqrt ‖u n‖ ≤ s * M * ‖u n‖ := by
        have hs_mul : s * (-‖η n‖ * ‖u n‖) ≤ s * η n (u n) :=
          mul_le_mul_of_nonneg_left hηu hs_pos.le
        dsimp [M]
        nlinarith
      have hsqrt_1s_le : Real.sqrt (1 + s) ≤ 2 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by linarith⟩
      have hconj : (Real.sqrt (1 + s) - 1) * (Real.sqrt (1 + s) + 1) = s := by
        have hsq : Real.sqrt (1 + s) * Real.sqrt (1 + s) = 1 + s :=
          Real.mul_self_sqrt (by linarith)
        nlinarith
      have h13 : s / 3 ≤ Real.sqrt (1 + s) - 1 := by
        have hpos3 : 0 < Real.sqrt (1 + s) + 1 := by positivity
        nlinarith
      have hmain : (s / 3) * Real.sqrt ‖u n‖ ≤ s * M * ‖u n‖ :=
        (mul_le_mul_of_nonneg_right h13 (Real.sqrt_nonneg _)).trans hdiff_sqrt
      have hcancel_s : (1 / 3 : ℝ) * Real.sqrt ‖u n‖ ≤ M * ‖u n‖ := by
        have h1 : s * ((1 / 3 : ℝ) * Real.sqrt ‖u n‖) ≤ s * (M * ‖u n‖) := by linarith
        exact (mul_le_mul_iff_right₀ hs_pos).1 h1
      have hsq_u : Real.sqrt ‖u n‖ * Real.sqrt ‖u n‖ = ‖u n‖ := Real.mul_self_sqrt hun_pos.le
      have hsr_pos : 0 < Real.sqrt ‖u n‖ := Real.sqrt_pos.2 hun_pos
      have h2 : Real.sqrt ‖u n‖ * (1 / 3 : ℝ) ≤ Real.sqrt ‖u n‖ * (M * Real.sqrt ‖u n‖) := by
        nlinarith
      exact (mul_le_mul_iff_right₀ hsr_pos).1 h2
  have hsqrt_lim : Tendsto (fun n ↦ Real.sqrt ‖u n‖) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by simpa using hu.norm
    simpa using hnorm.sqrt
  have hrhs_lim : Tendsto (fun n ↦ (|ξ e0| + 1 + ε n + 1) * Real.sqrt ‖u n‖) atTop (𝓝 0) := by
    have hconst : Tendsto (fun n ↦ |ξ e0| + 1 + ε n + 1) atTop (𝓝 (|ξ e0| + 1 + 0 + 1)) :=
      ((tendsto_const_nhds.add hε).add tendsto_const_nhds)
    simpa using hconst.mul hsqrt_lim
  have hcontr : ∀ᶠ n in atTop, (1 / 3 : ℝ) ≤ (|ξ e0| + 1 + ε n + 1) * Real.sqrt ‖u n‖ :=
    hη_bd.mono fun n hn ↦ (hlower n).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have hge : (1 / 3 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim hcontr
  norm_num at hge

/-- **Formalization Note 1 counterexample (Proposition 2.1, `OPTL-D-17-00448_R2.tex:129-130`)**:
scaling homogeneity `∂(λ φ)(xBar) = λ ∂φ(xBar)` for lower semicontinuous `φ : ℝ^n → EReal`
fails at `λ = 0`, even for continuous everywhere-finite `φ(x) = -√‖x‖`, where
`∂(0 · φ)(0) = {0}` while `0 • ∂φ(0) = 0 • ∅ = ∅`. -/
theorem exists_not_nonnegative_scaling_ereal :
    ∃ (φ : EuclideanSpace ℝ (Fin 1) → EReal) (xBar : EuclideanSpace ℝ (Fin 1)) (c : ℝ),
      LowerSemicontinuous φ ∧ Continuous φ ∧ (∀ x, φ x ≠ ⊥ ∧ φ x ≠ ⊤) ∧ 0 ≤ c ∧
        mordukhovichSubdiff (fun x ↦ (c : EReal) * φ x) xBar ≠
          c • mordukhovichSubdiff φ xBar := by
  let H := EuclideanSpace ℝ (Fin 1)
  let φ : H → EReal := fun x ↦ ((-Real.sqrt ‖x‖ : ℝ) : EReal)
  refine ⟨φ, 0, 0, ?_, ?_, fun x ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, le_rfl, ?_⟩
  · exact (continuous_coe_real_ereal.comp continuous_norm.sqrt.neg).lowerSemicontinuous
  · exact continuous_coe_real_ereal.comp continuous_norm.sqrt.neg
  · have hzero : (fun x : H ↦ ((0 : ℝ) : EReal) * φ x) = fun _ ↦ ((0 : ℝ) : EReal) := by
      ext x
      simp
    rw [hzero]
    have hlhs : mordukhovichSubdiff (fun _ : H ↦ ((0 : ℝ) : EReal)) 0 = {0} :=
      mordukhovichSubdiffReal_zero (0 : H)
    have hrhs : (0 : ℝ) • mordukhovichSubdiff φ 0 = ∅ := by
      rw [mordukhovichSubdiff_neg_sqrt_norm_zero, Set.smul_set_empty]
    rw [hlhs, hrhs]
    exact Set.singleton_ne_empty 0

private lemma tendsto_coe_mul_ereal_of_pos {α : Type*} {l : Filter α} {f : α → EReal}
    {b : EReal} {c : ℝ} (hc : 0 < c) (hf : Tendsto f l (𝓝 b)) :
    Tendsto (fun x ↦ (c : EReal) * f x) l (𝓝 ((c : EReal) * b)) := by
  simpa only [Function.comp_def, EReal.mulLeftCoeOrderIso_apply] using
    ((EReal.mulLeftCoeOrderIso c hc).continuous.tendsto b).comp hf

private lemma coe_mul_ereal_toReal {c : ℝ} (hc : 0 < c) (a : EReal) :
    ((c : EReal) * a).toReal = c * a.toReal := by
  cases a using EReal.rec with
  | bot => rw [EReal.coe_mul_bot_of_pos hc, EReal.toReal_bot, mul_zero]
  | top => rw [EReal.coe_mul_top_of_pos hc, EReal.toReal_top, mul_zero]
  | coe r => rw [← EReal.coe_mul, EReal.toReal_coe, EReal.toReal_coe]

private lemma coe_mul_ereal_ne_bot_iff {c : ℝ} (hc : 0 < c) {a : EReal} :
    (c : EReal) * a ≠ ⊥ ↔ a ≠ ⊥ := by
  cases a using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe r => simp [← EReal.coe_mul]

private lemma coe_mul_ereal_ne_top_iff {c : ℝ} (hc : 0 < c) {a : EReal} :
    (c : EReal) * a ≠ ⊤ ↔ a ≠ ⊤ := by
  cases a using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe r => simp [← EReal.coe_mul]

/-- **Adjusted formulation of Proposition 2.1 for extended-real functions**: when `0 < c`,
`mordukhovichSubdiff (fun x ↦ (c : EReal) * φ x) xBar = c • mordukhovichSubdiff φ xBar` holds
unconditionally. -/
theorem nonnegative_scaling_ereal_of_pos {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (φ : X → EReal) (xBar : X) {c : ℝ} (hc : 0 < c) :
    mordukhovichSubdiff (fun x ↦ (c : EReal) * φ x) xBar = c • mordukhovichSubdiff φ xBar := by
  have hsub : ∀ {ψ : X → EReal} {a : ℝ}, 0 < a →
      a • mordukhovichSubdiff ψ xBar ⊆ mordukhovichSubdiff (fun x ↦ (a : EReal) * ψ x) xBar := by
    rintro ψ a ha _ ⟨ξ, hξ, rfl⟩
    rw [mem_mordukhovichSubdiff_iff] at hξ ⊢
    rcases hξ with ⟨hbot, htop, u, ε, η, hε0, hε, hu, hψu, hmem, hweak⟩
    refine ⟨(coe_mul_ereal_ne_bot_iff ha).2 hbot, (coe_mul_ereal_ne_top_iff ha).2 htop,
      u, fun n ↦ a * ε n, fun n ↦ a • η n, fun n ↦ mul_nonneg ha.le (hε0 n),
      by simpa using hε.const_mul a, hu, tendsto_coe_mul_ereal_of_pos ha hψu,
      fun n ↦ ?_, by simpa only [← map_smul] using hweak.const_smul a⟩
    have hn := hmem n
    rw [mem_analyticEpsSubdiff_iff] at hn ⊢
    rcases hn with ⟨hεn, hnb, hnt, hineq⟩
    refine ⟨mul_nonneg ha.le hεn, (coe_mul_ereal_ne_bot_iff ha).2 hnb,
      (coe_mul_ereal_ne_top_iff ha).2 hnt, fun δ hδ ↦ ?_⟩
    filter_upwards [hineq (δ / a) (div_pos hδ ha)] with y hy
    rw [coe_mul_ereal_toReal ha (ψ (u n))]
    have hmul := (EReal.coe_mul_le_coe_mul_iff ha _ _).2 hy
    rw [← EReal.coe_mul] at hmul
    refine le_trans (le_of_eq ?_) hmul
    congr 1
    simp only [smul_apply, smul_eq_mul]
    field_simp [ha.ne']
  refine Subset.antisymm (fun ζ hζ ↦ ?_) (hsub hc)
  have hmem : c⁻¹ • ζ ∈
      mordukhovichSubdiff (fun x ↦ (c⁻¹ : EReal) * ((c : EReal) * φ x)) xBar :=
    hsub (inv_pos.2 hc) ⟨ζ, hζ, rfl⟩
  have hfun : (fun x ↦ (c⁻¹ : EReal) * ((c : EReal) * φ x)) = φ :=
    funext fun x ↦ EReal.inv_coe_mul_cancel_left hc.ne' (φ x)
  rw [hfun] at hmem
  exact ⟨c⁻¹ • ζ, hmem, smul_inv_smul₀ hc.ne' ζ⟩

/-- **Adjusted formulation of Proposition 2.1 for locally Lipschitz real functions**: when `f` is
locally Lipschitz at `xBar` and `0 ≤ c`, `(mordukhovichSubdiffReal f xBar).Nonempty` holds and
therefore `mordukhovichSubdiffReal (c • f) xBar = c • mordukhovichSubdiffReal f xBar`. -/
theorem nonnegative_scaling_real_of_isLocallyLipschitzAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ} {xBar : H}
    (hf : IsLocallyLipschitzAt f xBar) {c : ℝ} (hc : 0 ≤ c) :
    mordukhovichSubdiffReal (c • f) xBar = c • mordukhovichSubdiffReal f xBar :=
  mordukhovichSubdiffReal_smul_of_nonneg
    (nonempty_mordukhovichSubdiffReal_of_isLocallyLipschitzAt hf) hc

/-- **Formalization Note 2 counterexample (Proposition 2.7, `OPTL-D-17-00448_R2.tex:165-166`)**:
the set-valued mapping `x ↦ ∂φ(x)` of a lower semicontinuous function need not have a closed
graph when `φ(u_k)` does not converge to `φ(xBar)`. Here
`φ(x) = if x₀ ≤ 0 then 0 else max 1 (2 - x₀)` is lower semicontinuous and finite everywhere,
`u_n = (1/(n+2)) e₀ → 0`, constant `-e₀* ∈ ∂φ(u_n)`, yet `-e₀* ∉ ∂φ(0)`. -/
theorem exists_not_closed_graph_mordukhovichSubdiff_lsc :
    ∃ (φ : EuclideanSpace ℝ (Fin 1) → EReal)
      (u : ℕ → EuclideanSpace ℝ (Fin 1)) (xBar : EuclideanSpace ℝ (Fin 1))
      (η : ℕ → StrongDual ℝ (EuclideanSpace ℝ (Fin 1)))
      (ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))),
      LowerSemicontinuous φ ∧
      (∀ x, φ x ≠ ⊥ ∧ φ x ≠ ⊤) ∧
      Tendsto u atTop (𝓝 xBar) ∧
      (∀ n, η n ∈ mordukhovichSubdiff φ (u n)) ∧
      Tendsto η atTop (𝓝 ξ) ∧
      ξ ∉ mordukhovichSubdiff φ xBar := by
  let H := EuclideanSpace ℝ (Fin 1)
  let e0 : H := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let p0 : StrongDual ℝ H := EuclideanSpace.proj (0 : Fin 1)
  have he0_norm : ‖e0‖ = 1 := by
    rw [euclideanSpace_fin1_norm, show e0 0 = 1 from PiLp.single_eq_same 2 0 1, abs_one]
  have hp0_e0 : p0 e0 = 1 := by
    rw [EuclideanSpace.coe_proj]
    simp [e0]
  let φ : H → EReal :=
    fun x ↦ if p0 x ≤ 0 then (0 : EReal) else ((max 1 (2 - p0 x) : ℝ) : EReal)
  have hlsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    cases a using EReal.rec with
    | bot =>
      have huniv : φ ⁻¹' Ioi ⊥ = Set.univ := by
        ext x
        simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
        dsimp [φ]
        split_ifs <;> simp [EReal.bot_lt_coe]
      rw [huniv]
      exact isOpen_univ
    | top =>
      have hempty : φ ⁻¹' Ioi ⊤ = ∅ := by
        ext x
        simp [φ]
      rw [hempty]
      exact isOpen_empty
    | coe r =>
      by_cases hr0 : r < 0
      · have huniv : φ ⁻¹' Ioi (r : EReal) = Set.univ := by
          ext x
          simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
          dsimp [φ]
          split_ifs with hx
          · exact EReal.coe_lt_coe_iff.2 hr0
          · exact EReal.coe_lt_coe_iff.2 (hr0.trans_le (by linarith [le_max_left 1 (2 - p0 x)]))
        rw [huniv]
        exact isOpen_univ
      · have hr_nn : 0 ≤ r := le_of_not_gt hr0
        by_cases hr1 : r < 1
        · have heq : φ ⁻¹' Ioi (r : EReal) = p0 ⁻¹' Ioi 0 := by
            ext x
            simp only [mem_preimage, mem_Ioi]
            dsimp [φ]
            split_ifs with hx
            · rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
              exact ⟨fun h ↦ False.elim (by linarith), fun h ↦ False.elim (by linarith)⟩
            · have hx_pos : 0 < p0 x := lt_of_not_ge hx
              have hlt : (r : EReal) < ((max 1 (2 - p0 x) : ℝ) : EReal) :=
                EReal.coe_lt_coe_iff.2 (hr1.trans_le (le_max_left _ _))
              exact ⟨fun _ ↦ hx_pos, fun _ ↦ hlt⟩
          rw [heq]
          exact p0.continuous.isOpen_preimage (Ioi 0) isOpen_Ioi
        · have hr_ge1 : 1 ≤ r := le_of_not_gt hr1
          have heq : φ ⁻¹' Ioi (r : EReal) = p0 ⁻¹' Ioo 0 (2 - r) := by
            ext x
            simp only [mem_preimage, mem_Ioi, mem_Ioo]
            dsimp [φ]
            split_ifs with hx
            · rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
              exact ⟨fun h ↦ False.elim (by linarith), fun h ↦ False.elim (by linarith [h.1])⟩
            · have hx_pos : 0 < p0 x := lt_of_not_ge hx
              rw [EReal.coe_lt_coe_iff, lt_max_iff]
              refine ⟨fun h ↦ ⟨hx_pos, ?_⟩, fun ⟨_, h2⟩ ↦ Or.inr (by linarith)⟩
              rcases h with h | h <;> linarith
          rw [heq]
          exact p0.continuous.isOpen_preimage (Ioo 0 (2 - r)) isOpen_Ioo
  have hfin : ∀ x, φ x ≠ ⊥ ∧ φ x ≠ ⊤ := fun x ↦ by
    dsimp [φ]; split_ifs <;> simp
  let u : ℕ → H := fun n ↦ ((1 : ℝ) / ((n : ℝ) + 2)) • e0
  have hu_lim : Tendsto u atTop (𝓝 (0 : H)) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        simp; ring
    simpa [u] using hinv.smul_const e0
  let ξ : StrongDual ℝ H := -p0
  have hξ_mem : ∀ n, ξ ∈ mordukhovichSubdiff φ (u n) := fun n ↦ by
    refine frechetSubdiff_subset_mordukhovichSubdiff φ (u n) ?_
    have hun_coord : p0 (u n) = (1 : ℝ) / ((n : ℝ) + 2) := by
      dsimp [u]
      rw [p0.map_smul, smul_eq_mul, hp0_e0, mul_one]
    have hun_mem : u n ∈ p0 ⁻¹' Ioo 0 1 := by
      simp only [mem_preimage, mem_Ioo, hun_coord]
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one (by positivity)]
      linarith
    have hopen : IsOpen (p0 ⁻¹' Ioo (0 : ℝ) 1) :=
      p0.continuous.isOpen_preimage (Ioo 0 1) isOpen_Ioo
    have hfd : HasFDerivAt (fun y : H ↦ 2 - p0 y) ξ (u n) := p0.hasFDerivAt.const_sub (2 : ℝ)
    have hsub := hfd.mem_frechetSubdiff
    rw [mem_frechetSubdiff_iff] at hsub ⊢
    refine ⟨(hfin (u n)).1, (hfin (u n)).2, fun ε hε ↦ ?_⟩
    filter_upwards [hopen.mem_nhds hun_mem, hsub.2.2 ε hε] with y hy hy_ineq
    have hy_pos : ¬ p0 y ≤ 0 := not_le.2 hy.1
    have hy_lt1 : p0 y < 1 := hy.2
    have hφu : (φ (u n)).toReal = 2 - p0 (u n) := by
      dsimp [φ]
      split_ifs with hu_le
      · exfalso; rw [hun_coord] at hu_le; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
      · rw [EReal.toReal_coe,
          max_eq_right (by rw [hun_coord]; linarith [show p0 (u n) < 1 from hun_mem.2])]
    let val : ℝ := 2 - p0 y
    have hφy : φ y = (val : EReal) := by
      dsimp [φ]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy_pos, max_eq_right (by linarith)]
    rw [hφu, hφy]
    exact hy_ineq
  have hξ_not : ξ ∉ mordukhovichSubdiff φ 0 := by
    intro hmem
    rw [mem_mordukhovichSubdiff_iff] at hmem
    rcases hmem with ⟨_, _, v, ε, η', hε0, hε, _, hφv, hη'_mem, hweak⟩
    have hφ0 : φ 0 = (0 : EReal) := by simp [φ]
    rw [hφ0] at hφv
    have hv_le : ∀ᶠ k in atTop, p0 (v k) ≤ 0 := by
      filter_upwards [hφv.eventually (Iio_mem_nhds (by simp : (0 : EReal) < (1 : EReal)))] with
        k hk
      by_contra hpos
      have hge1 : (1 : EReal) ≤ φ (v k) := by
        dsimp [φ]
        split_ifs
        exact EReal.coe_le_coe_iff.2 (le_max_left _ _)
      exact (lt_of_le_of_lt hge1 hk).false
    have hineq : ∀ᶠ k in atTop, -ε k ≤ η' k e0 := by
      filter_upwards [hv_le] with k hk
      refine le_of_forall_pos_le_add fun α hα ↦ ?_
      have hα2 : 0 < α / 2 := half_pos hα
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
        ((mem_analyticEpsSubdiff_iff.1 (hη'_mem k)).2.2.2 (α / 2) hα2)
      let t : ℝ := δ / 2
      have ht_pos : 0 < t := half_pos hδ
      let y : H := v k - t • e0
      have hy_dist : dist y (v k) < δ := by
        rw [dist_eq_norm, show y - v k = -(t • e0) by dsimp [y]; abel, norm_neg, norm_smul,
          Real.norm_of_nonneg ht_pos.le, he0_norm, mul_one]
        exact half_lt_self hδ
      have hsub := hball hy_dist
      have hvk_eq : φ (v k) = (0 : EReal) := by simp [φ, hk]
      have hy_eq : φ y = (0 : EReal) := by
        have hy0 : p0 y ≤ 0 := by
          dsimp [y]
          rw [p0.map_sub, p0.map_smul, smul_eq_mul, hp0_e0, mul_one]
          linarith
        simp [φ, hy0]
      rw [hvk_eq, hy_eq, EReal.toReal_zero, zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        at hsub
      rw [show y - v k = -(t • e0) by dsimp [y]; abel, (η' k).map_neg, (η' k).map_smul,
        smul_eq_mul, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, he0_norm, mul_one] at hsub
      have hmul : t * (-η' k e0 - (ε k + α / 2)) ≤ 0 := by linarith
      have hnonpos : -η' k e0 - (ε k + α / 2) ≤ 0 :=
        nonpos_of_mul_nonpos_right hmul ht_pos
      linarith
    have hη_eval : Tendsto (fun k ↦ η' k e0) atTop (𝓝 (ξ e0)) :=
      ((WeakDual.eval_continuous e0).tendsto (WeakDual.toStrongDual.symm ξ)).comp hweak
    have h0_le : 0 ≤ ξ e0 :=
      le_of_tendsto_of_tendsto (by simpa using hε.neg) hη_eval hineq
    have hξ_e0 : ξ e0 = -1 := by simp [ξ, hp0_e0]
    linarith
  exact ⟨φ, u, 0, fun _ ↦ ξ, ξ, hlsc, hfin, hu_lim, hξ_mem, tendsto_const_nhds, hξ_not⟩

private lemma tendsto_strongDual_of_weakDual {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {η : ℕ → StrongDual ℝ H} {ξ : StrongDual ℝ H}
    (hη : Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop
      (𝓝 (WeakDual.toStrongDual.symm ξ))) :
    Tendsto η atTop (𝓝 ξ) := by
  let b := Module.finBasis ℝ H
  let T : H →L[ℝ] (Fin (Module.finrank ℝ H) → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  have hsub : Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n - ξ)) atTop (𝓝 0) := by
    simpa using hη.sub_const (WeakDual.toStrongDual.symm ξ)
  have hbound : ∀ n, ‖η n - ξ‖ ≤ ∑ i : Fin (Module.finrank ℝ H), ‖T‖ * ‖(η n - ξ) (b i)‖ :=
    fun n ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg T) (norm_nonneg _)) fun x ↦ ?_
      have hsum : (η n - ξ) x = ∑ i, b.equivFun x i * (η n - ξ) (b i) := by
        conv_lhs => rw [← b.sum_repr x]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; rfl
      calc ‖(η n - ξ) x‖ = ‖∑ i, b.equivFun x i * (η n - ξ) (b i)‖ := by rw [hsum]
        _ ≤ ∑ i, ‖b.equivFun x i * (η n - ξ) (b i)‖ := norm_sum_le _ _
        _ ≤ ∑ i, (‖T‖ * ‖(η n - ξ) (b i)‖) * ‖x‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul]
          have hc := (norm_le_pi_norm (T x) i).trans (T.le_opNorm x)
          exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (by ring)
        _ = (∑ i, ‖T‖ * ‖(η n - ξ) (b i)‖) * ‖x‖ := by rw [Finset.sum_mul]
  have hzero : Tendsto (fun n ↦ ∑ i : Fin (Module.finrank ℝ H), ‖T‖ * ‖(η n - ξ) (b i)‖)
      atTop (𝓝 0) := by
    have hsum0 : (∑ i : Fin (Module.finrank ℝ H), ‖T‖ * ‖(0 : WeakDual ℝ H) (b i)‖) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have h0 : (0 : WeakDual ℝ H) (b i) = 0 := by
          rw [← WeakDual.toStrongDual_apply, map_zero, zero_apply]
        rw [h0, norm_zero, mul_zero]
    rw [← hsum0]
    exact tendsto_finsetSum Finset.univ fun i _ ↦
      (((WeakDual.eval_continuous (b i)).tendsto 0).comp hsub).norm.const_mul ‖T‖
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero)

/-- **Adjusted formulation of Proposition 2.7**: on a finite-dimensional normed space `H`,
`mordukhovichSubdiff` is sequentially closed along `φ`-attentive sequences `(u_n, η_n) → (xBar, ξ)`
satisfying `φ(u_n) → φ(xBar)`. -/
theorem mordukhovichSubdiff_closed_of_tendsto_val {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {φ : H → EReal} {xBar : H} {ξ : StrongDual ℝ H}
    {u : ℕ → H} {η : ℕ → StrongDual ℝ H}
    (hbot : φ xBar ≠ ⊥) (htop : φ xBar ≠ ⊤)
    (hu : Tendsto u atTop (𝓝 xBar))
    (hφ : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ xBar)))
    (hmem : ∀ n, η n ∈ mordukhovichSubdiff φ (u n))
    (hη : Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop
      (𝓝 (WeakDual.toStrongDual.symm ξ))) :
    ξ ∈ mordukhovichSubdiff φ xBar := by
  have hη_norm : Tendsto η atTop (𝓝 ξ) := tendsto_strongDual_of_weakDual hη
  let r : ℝ := (φ xBar).toReal
  have hφ_fin : ∀ᶠ n in atTop, φ (u n) ≠ ⊥ ∧ φ (u n) ≠ ⊤ := by
    have h1 : ∀ᶠ n in atTop, ((r - 1 : ℝ) : EReal) < φ (u n) :=
      hφ.eventually (Ioi_mem_nhds (by
        rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]; linarith))
    have h2 : ∀ᶠ n in atTop, φ (u n) < ((r + 1 : ℝ) : EReal) :=
      hφ.eventually (Iio_mem_nhds (by
        rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]; linarith))
    filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨ne_of_gt (lt_trans (EReal.bot_lt_coe _) hn1),
      ne_of_lt (lt_trans hn2 (EReal.coe_lt_top _))⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hφ_fin
  have hex (k : ℕ) : ∃ (v : H) (ε' : ℝ) (ζ : StrongDual ℝ H),
      0 ≤ ε' ∧ ε' < (1 : ℝ) / ((k : ℝ) + 1) ∧
      ζ ∈ analyticEpsSubdiff ε' φ v ∧
      dist v (u (k + N0)) < (1 : ℝ) / ((k : ℝ) + 1) ∧
      dist (φ v).toReal (φ (u (k + N0))).toReal < (1 : ℝ) / ((k : ℝ) + 1) ∧
      dist ζ (η (k + N0)) < (1 : ℝ) / ((k : ℝ) + 1) ∧
      φ v ≠ ⊥ ∧ φ v ≠ ⊤ := by
    rcases mem_mordukhovichSubdiff_iff.1 (hmem (k + N0)) with
      ⟨_, _, v', ε', ζ', hε'0, hε', hv', hφv', hmem', hweak'⟩
    have hφu_bot : φ (u (k + N0)) ≠ ⊥ := (hN0 (k + N0) (Nat.le_add_left N0 k)).1
    have hφu_top : φ (u (k + N0)) ≠ ⊤ := (hN0 (k + N0) (Nat.le_add_left N0 k)).2
    have hζ'_norm : Tendsto ζ' atTop (𝓝 (η (k + N0))) := tendsto_strongDual_of_weakDual hweak'
    have htol : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    have hφv'_real : Tendsto (fun m ↦ (φ (v' m)).toReal) atTop (𝓝 (φ (u (k + N0))).toReal) :=
      (EReal.tendsto_toReal hφu_top hφu_bot).comp hφv'
    obtain ⟨m, ⟨⟨hm1, hm2⟩, ⟨hm3, hm4⟩⟩⟩ :=
      (((hε'.eventually (Iio_mem_nhds htol)).and (hv'.eventually (Metric.ball_mem_nhds _ htol))).and
        ((hφv'_real.eventually (Metric.ball_mem_nhds _ htol)).and
          (hζ'_norm.eventually (Metric.ball_mem_nhds _ htol)))).exists
    exact ⟨v' m, ε' m, ζ' m, hε'0 m, hm1, hmem' m, hm2, hm3, hm4,
      (hmem' m).2.1, (hmem' m).2.2.1⟩
  choose v ε' ζ hε'0 hε'lt hmem' hv_dist hφ_dist hζ_dist hv_bot hv_top using hex
  have h1div : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_shift : Tendsto (fun k ↦ u (k + N0)) atTop (𝓝 xBar) :=
    hu.comp (tendsto_add_atTop_nat N0)
  have hv_lim : Tendsto v atTop (𝓝 xBar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_triangle (v k) (u (k + N0)) xBar).trans (add_le_add (hv_dist k).le le_rfl))
      (by simpa using h1div.add (tendsto_iff_dist_tendsto_zero.1 hu_shift))
  have hε'_lim : Tendsto ε' atTop (𝓝 0) :=
    squeeze_zero hε'0 (fun k ↦ (hε'lt k).le) h1div
  have hφ_shift : Tendsto (fun k ↦ (φ (u (k + N0))).toReal) atTop (𝓝 (φ xBar).toReal) :=
    ((EReal.tendsto_toReal htop hbot).comp hφ).comp (tendsto_add_atTop_nat N0)
  have hφv_real : Tendsto (fun k ↦ (φ (v k)).toReal) atTop (𝓝 (φ xBar).toReal) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_triangle (φ (v k)).toReal (φ (u (k + N0))).toReal (φ xBar).toReal).trans
        (add_le_add (hφ_dist k).le le_rfl))
      (by simpa using h1div.add (tendsto_iff_dist_tendsto_zero.1 hφ_shift))
  have hφv_lim : Tendsto (fun k ↦ φ (v k)) atTop (𝓝 (φ xBar)) := by
    have hcoe := (EReal.tendsto_coe.2 hφv_real)
    rw [EReal.coe_toReal htop hbot] at hcoe
    exact hcoe.congr fun k ↦ EReal.coe_toReal (hv_top k) (hv_bot k)
  have hζ_lim : Tendsto ζ atTop (𝓝 ξ) := by
    have hη_shift := hη_norm.comp (tendsto_add_atTop_nat N0)
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_triangle (ζ k) (η (k + N0)) ξ).trans (add_le_add (hζ_dist k).le le_rfl))
      (by simpa using h1div.add (tendsto_iff_dist_tendsto_zero.1 hη_shift))
  exact mem_mordukhovichSubdiff_iff.2 ⟨hbot, htop, v, ε', ζ, hε'0, hε'_lim, hv_lim, hφv_lim,
    hmem', (NormedSpace.Dual.toWeakDual_continuous.tendsto ξ).comp hζ_lim⟩

private lemma mordukhovichSubdiffReal_proj0_eq_singleton
    (x : EuclideanSpace ℝ (Fin 1)) :
    mordukhovichSubdiffReal (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) x =
      {EuclideanSpace.proj (0 : Fin 1)} := by
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (0 : Fin 1)
  have hp0_eq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) = ⇑p0 := rfl
  rw [hp0_eq]
  have hconv : ConvexOn ℝ Set.univ (⇑p0) :=
    ⟨convex_univ, fun z _ w _ a b _ _ _ ↦ by
      rw [p0.map_add, p0.map_smul, p0.map_smul, smul_eq_mul, smul_eq_mul]⟩
  have hcont : ContinuousAt (⇑p0) x := p0.continuous.continuousAt
  refine Subset.antisymm ?_ (singleton_subset_iff.2 p0.hasFDerivAt.mem_mordukhovichSubdiffReal)
  intro ξ hξ
  rw [mordukhovichSubdiffReal_eq_subdifferential_of_convexOn hconv hcont,
    TauCeti.mem_subdifferential_coe_iff] at hξ
  rw [mem_singleton_iff]
  ext v
  have h1 : p0 x + ξ ((x + v) - x) ≤ p0 (x + v) := by simpa [evalPairing_apply] using hξ (x + v)
  have h2 : p0 x + ξ ((x - v) - x) ≤ p0 (x - v) := by simpa [evalPairing_apply] using hξ (x - v)
  rw [add_sub_cancel_left, p0.map_add] at h1
  rw [sub_sub_cancel_left, ξ.map_neg, p0.map_sub] at h2
  linarith

private lemma no_akkt_e1_e2_aux {m : ℕ}
    (P : Problem (EuclideanSpace ℝ (Fin 1)) 1 m 1)
    (hf0 : P.f 0 = fun z ↦ z 0)
    (hh0 : P.h 0 = fun z ↦ z 0)
    (hg_nonpos : ∀ i (z : EuclideanSpace ℝ (Fin 1)), P.g i z ≤ 0) :
    ¬ ∃ (x : ℕ → EuclideanSpace ℝ (Fin 1)) (lam : ℕ → Fin 1 → ℝ)
        (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin 1 → ℝ),
      P.IsAKKTSeq 0 x lam mu tau ∧ P.ConditionE1 x mu tau ∧ P.ConditionE2 0 x mu tau := by
  rintro ⟨x, lam, mu, tau, hakkt, he1, he2⟩
  rw [Problem.isAKKTSeq_iff] at hakkt
  rcases hakkt with ⟨_, _, _, hm_lim, hlam_sum, _⟩
  rw [Problem.conditionE1_iff] at he1
  rcases he1 with ⟨b, c, _, hc, hmu_e1, htau_e1⟩
  rw [Problem.conditionE2_iff] at he2
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (0 : Fin 1)
  have hp0 : ∀ z : EuclideanSpace ℝ (Fin 1), z 0 = p0 z := fun _ ↦ rfl
  have hxk_nonneg : ∀ k, 0 ≤ x k 0 := fun k ↦ by
    obtain ⟨htau_eq, htau_nn⟩ := htau_e1 k 0
    rw [hh0] at htau_eq
    rw [htau_eq, mul_comm] at htau_nn
    exact (mul_nonneg_iff_of_pos_right (hc k)).1 htau_nn
  have hmu_zero : ∀ k i, mu k i = 0 := fun k i ↦ by
    obtain ⟨hmu_eq, _⟩ := hmu_e1 k i
    rw [hmu_eq, max_eq_right (hg_nonpos i (x k)), mul_zero]
  have hxk_zero : ∀ k, x k 0 = 0 := fun k ↦ by
    have h2 := he2 k 0
    simp only [hf0, hh0, hp0, map_zero, sub_zero, Fin.sum_univ_one] at h2
    have hsum_mu : ∑ i : Fin m, mu k i * P.g i (x k) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hmu_zero k i, zero_mul]
    rw [hsum_mu, zero_add] at h2
    have htau_nn : 0 ≤ tau k 0 := (htau_e1 k 0).2
    have hprod_nn : 0 ≤ (1 / 2 : ℝ) * (tau k 0 * p0 (x k)) :=
      mul_nonneg (by positivity) (mul_nonneg htau_nn (hxk_nonneg k))
    have hp0_nn : 0 ≤ p0 (x k) := hxk_nonneg k
    have hp0_zero : p0 (x k) = 0 := by linarith
    exact hp0_zero
  have htau_zero : ∀ k, tau k 0 = 0 := fun k ↦ by
    rw [(htau_e1 k 0).1, hh0]
    dsimp
    rw [hxk_zero k, mul_zero]
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hm_ge1 : ∀ k, 1 ≤ P.mVal (x k) (lam k) (mu k) (tau k) := fun k ↦ by
    rw [Problem.mVal_def]
    have hf_sub : p0 ∈ mordukhovichSubdiffReal (P.f 0) (x k) := by
      rw [hf0, mordukhovichSubdiffReal_proj0_eq_singleton]
      exact mem_singleton p0
    have hg_sub : ∀ i, ∃ ηi, ηi ∈ mordukhovichSubdiffReal (P.g i) (x k) := fun i ↦
      nonempty_mordukhovichSubdiffReal_of_isLocallyLipschitzAt
        (locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp (P.hg_lip i) (x k))
    choose eta heta using hg_sub
    have hh_sub : p0 ∈ P.symSubdiff 0 (x k) := by
      rw [Problem.mem_symSubdiff_iff]
      left
      rw [hh0, mordukhovichSubdiffReal_proj0_eq_singleton]
      exact mem_singleton p0
    refine le_csInf ⟨_, fun l ↦ p0, eta, fun _ ↦ p0,
      fun l ↦ by fin_cases l; exact hf_sub, heta, fun j ↦ by fin_cases j; exact hh_sub, rfl⟩ ?_
    rintro s ⟨xi, eta', gamma, hxi, _, _, rfl⟩
    have hxi0 : xi 0 = p0 := by
      have h1 := hxi 0
      rw [hf0, mordukhovichSubdiffReal_proj0_eq_singleton, mem_singleton_iff] at h1
      exact h1
    have hlam0 : lam k 0 = 1 := by simpa [Fin.sum_univ_one] using hlam_sum k
    have hvec : (∑ l : Fin 1, lam k l • xi l) + (∑ i : Fin m, mu k i • eta' i) +
        (∑ j : Fin 1, tau k j • gamma j) = p0 := by
      simp only [Fin.sum_univ_one, hxi0, hlam0, one_smul, htau_zero k, zero_smul, add_zero]
      have hsum_mu : ∑ i : Fin m, mu k i • eta' i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hmu_zero k i, zero_smul]
      rw [hsum_mu, add_zero]
    rw [hvec]
    have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    have hp0_e0 : p0 e0 = 1 := by
      rw [EuclideanSpace.coe_proj]
      simp [e0]
    have hnorm := p0.le_opNorm e0
    rw [hp0_e0, he0_norm, mul_one] at hnorm
    exact (le_abs_self 1).trans hnorm
  have hm_ge1_lim : 1 ≤ (0 : ℝ) := le_of_tendsto_of_tendsto tendsto_const_nhds hm_lim
    (Eventually.of_forall hm_ge1)
  linarith

private lemma isLocalWeakEfficient_of_isWeakEfficient {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {p m r : ℕ} {P : Problem H p m r} {xBar : H}
    (h : P.IsWeakEfficient xBar) : P.IsLocalWeakEfficient xBar := by
  rw [Problem.isLocalWeakEfficient_def]
  rw [Problem.isWeakEfficient_def] at h
  exact IsWeaklyEfficient.isLocallyWeaklyEfficient h

private lemma locallyLipschitz_fin1_coord0 :
    LocallyLipschitz (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) := by
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (0 : Fin 1)
  rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
  intro _
  refine ⟨1, zero_le_one, univ, univ_mem, fun y _ w _ ↦ ?_⟩
  change |p0 y - p0 w| ≤ 1 * ‖y - w‖
  rw [one_mul, ← p0.map_sub, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (y - w) (0 : Fin 1)

/-- **Formalization Note 3 counterexample (Theorem 3.1 `(E1)`, `OPTL-D-17-00448_R2.tex:210-215`)**:
without the per-constraint sign normalization `ε_j h_j` (`ε_j ∈ {-1, 1}`), literal condition `(E1)`
together with `IsAKKTSeq` and `(E2)` fails at a local weak efficient solution of a smooth linear
problem on `EuclideanSpace ℝ (Fin 1)` with `p = 1, m = 0, r = 1`. -/
theorem necessary_theorem_literal_E1_false :
    ∃ (P : Problem (EuclideanSpace ℝ (Fin 1)) 1 0 1) (xBar : EuclideanSpace ℝ (Fin 1)),
      P.IsLocalWeakEfficient xBar ∧
      ¬ ∃ (x : ℕ → EuclideanSpace ℝ (Fin 1)) (lam : ℕ → Fin 1 → ℝ)
          (mu : ℕ → Fin 0 → ℝ) (tau : ℕ → Fin 1 → ℝ),
        P.IsAKKTSeq xBar x lam mu tau ∧ P.ConditionE1 x mu tau ∧ P.ConditionE2 xBar x mu tau := by
  let H := EuclideanSpace ℝ (Fin 1)
  let p0 : StrongDual ℝ H := EuclideanSpace.proj (0 : Fin 1)
  have hp0 : ∀ z : H, z 0 = p0 z := fun _ ↦ rfl
  let P : Problem H 1 0 1 :=
    ⟨fun _ z ↦ z 0, Fin.elim0, fun _ z ↦ z 0,
      fun _ ↦ locallyLipschitz_fin1_coord0, fun i ↦ Fin.elim0 i,
      fun _ ↦ locallyLipschitz_fin1_coord0⟩
  have hweff : P.IsWeakEfficient 0 := by
    rw [Problem.isWeakEfficient_iff]
    refine ⟨⟨fun i ↦ Fin.elim0 i, fun j ↦ by simp [P, hp0]⟩, fun y hy ↦ ⟨0, ?_⟩⟩
    rw [Problem.mem_feasibleSet_iff] at hy
    have hy0 := hy.2 0
    simp only [P, hp0, map_zero] at hy0 ⊢
    linarith
  exact ⟨P, 0, isLocalWeakEfficient_of_isWeakEfficient hweff,
    no_akkt_e1_e2_aux P rfl rfl (fun i ↦ Fin.elim0 i)⟩

/-- Positive-dimension (`p = 1, m = 1, r = 1`) variant of `necessary_theorem_literal_E1_false`,
exhibiting a problem with `p, m, r ≥ 1` where literal `(E1)` + `AKKT` + `(E2)` fails. -/
theorem necessary_theorem_literal_E1_false_pos_dims :
    ∃ (P : Problem (EuclideanSpace ℝ (Fin 1)) 1 1 1) (xBar : EuclideanSpace ℝ (Fin 1)),
      P.IsLocalWeakEfficient xBar ∧
      ¬ ∃ (x : ℕ → EuclideanSpace ℝ (Fin 1)) (lam : ℕ → Fin 1 → ℝ)
          (mu : ℕ → Fin 1 → ℝ) (tau : ℕ → Fin 1 → ℝ),
        P.IsAKKTSeq xBar x lam mu tau ∧ P.ConditionE1 x mu tau ∧ P.ConditionE2 xBar x mu tau := by
  let H := EuclideanSpace ℝ (Fin 1)
  let p0 : StrongDual ℝ H := EuclideanSpace.proj (0 : Fin 1)
  have hp0 : ∀ z : H, z 0 = p0 z := fun _ ↦ rfl
  have hconst_lip : LocallyLipschitz (fun _ : H ↦ (-1 : ℝ)) := by
    rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro _
    exact ⟨0, le_rfl, univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
  let P : Problem H 1 1 1 :=
    ⟨fun _ z ↦ z 0, fun _ _ ↦ -1, fun _ z ↦ z 0,
      fun _ ↦ locallyLipschitz_fin1_coord0, fun _ ↦ hconst_lip,
      fun _ ↦ locallyLipschitz_fin1_coord0⟩
  have hweff : P.IsWeakEfficient 0 := by
    rw [Problem.isWeakEfficient_iff]
    refine ⟨⟨fun _ ↦ by norm_num [P], fun _ ↦ by simp [P, hp0]⟩, fun y hy ↦ ⟨0, ?_⟩⟩
    rw [Problem.mem_feasibleSet_iff] at hy
    have hy0 := hy.2 0
    simp only [P, hp0, map_zero] at hy0 ⊢
    linarith
  exact ⟨P, 0, isLocalWeakEfficient_of_isWeakEfficient hweff,
    no_akkt_e1_e2_aux P rfl rfl (fun _ _ ↦ by norm_num [P])⟩

/-- **Sharp sign-flip repair for `necessary_theorem_literal_E1_false`**: on the exact problem `P`
from `necessary_theorem_literal_E1_false`, flipping `h_0` by `eps 0 = -1` restores `IsAKKTSeq`,
`ConditionE1`, and `ConditionE2` at `xBar = 0`. -/
theorem necessary_theorem_signFlip_repair_witness :
    ∃ (P : Problem (EuclideanSpace ℝ (Fin 1)) 1 0 1) (xBar : EuclideanSpace ℝ (Fin 1))
      (eps : Fin 1 → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 1)) (lam : ℕ → Fin 1 → ℝ)
      (mu : ℕ → Fin 0 → ℝ) (tau : ℕ → Fin 1 → ℝ),
      P.IsLocalWeakEfficient xBar ∧
      (∀ j, eps j = 1 ∨ eps j = -1) ∧
      (P.signFlip eps).IsAKKTSeq xBar x lam mu tau ∧
      (P.signFlip eps).ConditionE1 x mu tau ∧
      (P.signFlip eps).ConditionE2 xBar x mu tau := by
  let H := EuclideanSpace ℝ (Fin 1)
  let p0 : StrongDual ℝ H := EuclideanSpace.proj (0 : Fin 1)
  have hp0 : ∀ z : H, z 0 = p0 z := fun _ ↦ rfl
  let P : Problem H 1 0 1 :=
    ⟨fun _ z ↦ z 0, Fin.elim0, fun _ z ↦ z 0,
      fun _ ↦ locallyLipschitz_fin1_coord0, fun i ↦ Fin.elim0 i,
      fun _ ↦ locallyLipschitz_fin1_coord0⟩
  have hweff : P.IsWeakEfficient 0 := by
    rw [Problem.isWeakEfficient_iff]
    refine ⟨⟨fun i ↦ Fin.elim0 i, fun _ ↦ by simp [P, hp0]⟩, fun y hy ↦ ⟨0, ?_⟩⟩
    rw [Problem.mem_feasibleSet_iff] at hy
    have hy0 := hy.2 0
    simp only [P, hp0, map_zero] at hy0 ⊢
    linarith
  let eps : Fin 1 → ℝ := fun _ ↦ -1
  let e0 : H := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hp0_e0 : p0 e0 = 1 := by
    rw [EuclideanSpace.coe_proj]
    simp [e0]
  let x : ℕ → H := fun k ↦ (-((1 : ℝ) / ((k : ℝ) + 1))) • e0
  let lam : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  let mu : ℕ → Fin 0 → ℝ := fun _ ↦ Fin.elim0
  let tau : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  have hx_lim : Tendsto x atTop (𝓝 (0 : H)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hinv : Tendsto (fun k : ℕ ↦ -((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using h0.neg
    simpa [x] using hinv.smul_const e0
  have hx_coord : ∀ k, p0 (x k) = -((1 : ℝ) / ((k : ℝ) + 1)) := fun k ↦ by
    dsimp [x]
    rw [p0.map_smul, smul_eq_mul, hp0_e0, mul_one]
  have hm_zero : ∀ k, (P.signFlip eps).mVal (x k) (lam k) (mu k) (tau k) = 0 := fun k ↦ by
    have hf_sub : p0 ∈ mordukhovichSubdiffReal ((P.signFlip eps).f 0) (x k) :=
      p0.hasFDerivAt.mem_mordukhovichSubdiffReal
    have hh_sub : -p0 ∈ (P.signFlip eps).symSubdiff 0 (x k) := by
      rw [Problem.mem_symSubdiff_iff]
      left
      have hh_eq : (P.signFlip eps).h 0 = ⇑(-p0) := by
        ext z
        simp [P, eps, hp0]
      rw [hh_eq]
      exact (-p0).hasFDerivAt.mem_mordukhovichSubdiffReal
    have hle := (P.signFlip eps).mVal_le (x := x k) (lam := lam k) (mu := mu k) (tau := tau k)
      (xi := fun _ ↦ p0) (eta := Fin.elim0) (gamma := fun _ ↦ -p0)
      (fun _ ↦ hf_sub) (fun i ↦ Fin.elim0 i) (fun _ ↦ hh_sub)
    have hzero : (∑ l : Fin 1, lam k l • p0) + (∑ i : Fin 0, mu k i • Fin.elim0 i) +
        (∑ j : Fin 1, tau k j • (-p0)) = 0 := by
      simp [lam, tau]
    rw [hzero, norm_zero] at hle
    exact le_antisymm hle ((P.signFlip eps).mVal_nonneg _ _ _ _)
  refine ⟨P, 0, eps, x, lam, mu, tau, isLocalWeakEfficient_of_isWeakEfficient hweff,
    fun _ ↦ Or.inr rfl, ?_, ?_, ?_⟩
  · rw [Problem.isAKKTSeq_iff]
    exact ⟨fun _ _ ↦ zero_le_one, fun _ i ↦ Fin.elim0 i, hx_lim,
      tendsto_const_nhds.congr (fun k ↦ (hm_zero k).symm),
      fun _ ↦ by simp [lam], fun i ↦ Fin.elim0 i⟩
  · rw [Problem.conditionE1_iff]
    refine ⟨fun _ ↦ 1, fun k ↦ (k : ℝ) + 1, fun _ ↦ zero_lt_one, fun k ↦ by positivity,
      fun _ i ↦ Fin.elim0 i, fun k j ↦ ⟨?_, zero_le_one⟩⟩
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [tau, Problem.signFlip_h, P, eps, hp0, hx_coord k]
    field_simp
  · rw [Problem.conditionE2_iff]
    intro k l
    simp only [Problem.signFlip_f, Problem.signFlip_g, Problem.signFlip_h, P, eps, tau,
      hp0, map_zero, sub_zero, Fin.sum_univ_zero, zero_add, Fin.sum_univ_one, hx_coord k]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    nlinarith [inv_pos.2 hk_pos, show (1 : ℝ) / ((k : ℝ) + 1) > 0 by positivity]

/-- **Standing-assumption non-vacuity witness**: exhibits a concrete multiobjective problem `P` on
`EuclideanSpace ℝ (Fin 2)` with `p = 1, m = 1, r = 1`, locally Lipschitz nonsmooth inequality,
infinite feasible set `[-1, 1] × {0}`, and a local (and global) weak efficient solution `0` under
standard Lean axioms. -/
theorem exists_problem_standing_hypotheses_nonvacuous :
    ∃ (P : Problem (EuclideanSpace ℝ (Fin 2)) 1 1 1) (xBar : EuclideanSpace ℝ (Fin 2)),
      xBar ∈ P.feasibleSet ∧
      P.IsLocalWeakEfficient xBar ∧
      (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ) ∈ P.feasibleSet) ∧
      (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ) ≠ xBar) := by
  let H := EuclideanSpace ℝ (Fin 2)
  let e0 : H →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let e1 : H →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have he0_lip : ∀ y z : H, |e0 y - e0 z| ≤ ‖y - z‖ := fun y z ↦ by
    rw [← e0.map_sub, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (y - z) (0 : Fin 2)
  have he1_lip : ∀ y z : H, |e1 y - e1 z| ≤ ‖y - z‖ := fun y z ↦ by
    rw [← e1.map_sub, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (y - z) (1 : Fin 2)
  have hf_lip : ∀ _ : Fin 1, LocallyLipschitz (fun y : H ↦ e0 y ^ 2 + e1 y) := fun _ ↦ by
    rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro z
    obtain ⟨r, hr, _⟩ := Metric.mem_nhds_iff.1 (Metric.ball_mem_nhds z zero_lt_one)
    refine ⟨2 * (‖z‖ + r) + 1, by positivity, Metric.ball z r, Metric.ball_mem_nhds z hr,
      fun y hy w hw ↦ ?_⟩
    have hy_bd : |e0 y| ≤ ‖z‖ + r := by
      have h1 : ‖y‖ ≤ ‖z‖ + r := by
        have hyz : ‖y - z‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.1 hy
        linarith [norm_sub_norm_le y z]
      have h2 : |e0 y| ≤ ‖y‖ := by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le y (0 : Fin 2)
      exact h2.trans h1
    have hw_bd : |e0 w| ≤ ‖z‖ + r := by
      have h1 : ‖w‖ ≤ ‖z‖ + r := by
        have hwz : ‖w - z‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.1 hw
        linarith [norm_sub_norm_le w z]
      have h2 : |e0 w| ≤ ‖w‖ := by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le w (0 : Fin 2)
      exact h2.trans h1
    have hsq : |e0 y ^ 2 - e0 w ^ 2| ≤ (2 * (‖z‖ + r)) * ‖y - w‖ := by
      rw [show e0 y ^ 2 - e0 w ^ 2 = (e0 y + e0 w) * (e0 y - e0 w) by ring, abs_mul]
      exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) (he0_lip y w)
        (abs_nonneg _) (by positivity)
    have hdiff : |(e0 y ^ 2 + e1 y) - (e0 w ^ 2 + e1 w)| ≤
        |e0 y ^ 2 - e0 w ^ 2| + |e1 y - e1 w| := by
      rw [show (e0 y ^ 2 + e1 y) - (e0 w ^ 2 + e1 w) = (e0 y ^ 2 - e0 w ^ 2) + (e1 y - e1 w)
        by ring]
      exact abs_add_le _ _
    linarith [he1_lip y w]
  have hg_lip : ∀ _ : Fin 1, LocallyLipschitz (fun y : H ↦ |e0 y| - 1) := fun _ ↦ by
    rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro _
    refine ⟨1, zero_le_one, univ, univ_mem, fun y _ w _ ↦ ?_⟩
    dsimp
    rw [show (|e0 y| - 1) - (|e0 w| - 1) = |e0 y| - |e0 w| by ring, one_mul]
    exact (abs_abs_sub_abs_le_abs_sub (e0 y) (e0 w)).trans (he0_lip y w)
  have hh_lip : ∀ _ : Fin 1, LocallyLipschitz (fun y : H ↦ e1 y) := fun _ ↦ by
    rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro _
    refine ⟨1, zero_le_one, univ, univ_mem, fun y _ w _ ↦ ?_⟩
    rw [one_mul]
    exact he1_lip y w
  let P : Problem H 1 1 1 := ⟨_, _, _, hf_lip, hg_lip, hh_lip⟩
  have h0_feas : (0 : H) ∈ P.feasibleSet := by
    rw [Problem.mem_feasibleSet_iff]
    exact ⟨fun _ ↦ by simp [P], fun _ ↦ by simp [P]⟩
  have hweff : P.IsWeakEfficient 0 := by
    rw [Problem.isWeakEfficient_iff]
    refine ⟨h0_feas, fun y hy ↦ ⟨0, ?_⟩⟩
    rw [Problem.mem_feasibleSet_iff] at hy
    have hy1 := hy.2 0
    dsimp [P] at hy1 ⊢
    rw [e0.map_zero, e1.map_zero, hy1]
    nlinarith [sq_nonneg (e0 y)]
  have he0_half : e0 (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) = 1 / 2 := by
    rw [EuclideanSpace.coe_proj]; simp
  have he1_half : e1 (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) = 0 := by
    rw [EuclideanSpace.coe_proj]; simp
  have hhalf_feas : EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ) ∈ P.feasibleSet := by
    rw [Problem.mem_feasibleSet_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · dsimp [P]; rw [he0_half]; norm_num
    · dsimp [P]; exact he1_half
  have hne : EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ) ≠ (0 : H) := fun h ↦ by
    have h0 := congrArg e0 h
    rw [he0_half, e0.map_zero] at h0
    norm_num at h0
  exact ⟨P, 0, h0_feas, isLocalWeakEfficient_of_isWeakEfficient hweff, hhalf_feas, hne⟩

end Papers.arxiv_1711_08551
