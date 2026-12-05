module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wanwan Wang, "Existence and nonexistence of
solutions to Choquard equations", arXiv:1706.00706v1, https://arxiv.org/abs/1706.00706v1.
Original paper copyright (c) 2017 Wanwan Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_1706_00706.Defs

import PaperLib.Analysis.SemilinearEllipticSplitting.LionsVanishing
import Mathlib.Analysis.Calculus.ParametricIntegral
import Papers.arxiv_1706_00706.GroundStateMin
import Papers.arxiv_1706_00706.GroundStatePositivity
import Papers.arxiv_1706_00706.NehariIdentity
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# Positive Ground States via Euler–Lagrange Scaling (`arXiv:1706.00706`, Section 3 & Theorem 1.1)

Formalization of the Euler–Lagrange equation, Lagrange-multiplier scaling
(Proposition 3.1), and positive ground state existence (Theorem 1.1) in
Wanwan Wang, *"Existence and nonexistence of solutions to Choquard equations"*
(`arXiv:1706.00706v1`).

## Main declarations

* `Papers.arxiv_1706_00706.isChoquardWeakSol_and_groundState_of_nonneg_minimizer`: Lagrange
  multiplier rescaling $u = (M_p / (p + q))^{1 / (p + q - 2)} w$ turning any nonnegative
  minimizer $w$ of $M_p$ into an almost-everywhere strictly positive weak solution and ground
  state (`IsChoquardGroundState α p q u`).
* `Papers.arxiv_1706_00706.theorem1_positive_ground_state`: existence of an a.e. strictly
  positive ground state solution $u \in H^1(\mathbb{R}^N)$ under
  `IsAdmissibleChoquardExponents N α p q`.
* `Papers.arxiv_1706_00706.theorem1_positive_ground_state_of_bounds`: same conclusion stated
  directly from the explicit dimension and exponent inequalities.

## Source correspondence

* `main.tex` (`arXiv:1706.00706v1`), Theorem 1.1 /
  Eq. (1.3) (lines 218–224) and Proposition 3.1 (lines 339–342).

## Formalization Notes

Statement discrepancy / formalization note on Theorem 1.1 (Eq. (1.3), lines 218–224):
on $H^1(\mathbb{R}^N)$ ($N \ge 3$, $0 < \alpha < N$), controlling the asymmetric nonlocal term via
HLS and subcritical Sobolev embeddings requires `IsAdmissibleChoquardExponents N α p q`
($2 (N + \alpha) / N < p + q < 2 (N + \alpha) / (N - 2)$ together with
$2 \alpha / N < p, q < 2 N / (N - 2)$); see `Defs.lean` and `Vanishing.lean` for the sharpness
counterexample at $(3, 2, 1, 3)$.
-/

public noncomputable section

namespace Papers.arxiv_1706_00706

open TauCeti Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private def toW1p0Top {N : ℕ} (u : ChoquardH1 N) : W1p0 volume ⊤Ω[N] 2 :=
  ⟨u, W1p.mem_w1p0Submodule_top (by norm_num) u⟩

private lemma norm_toW1p0Top_sq {N : ℕ} (u : ChoquardH1 N) :
    ‖toW1p0Top u‖ ^ 2 = choquardH1NormSq u := by
  rw [choquardH1NormSq_eq_norm_sq]
  rfl

private lemma h1Inner_eq_l2_grad_add_val {N : ℕ} (w z : ChoquardH1 N) :
    ⟪toW1p0Top w, toW1p0Top z⟫_ℝ =
      ⟪W1p.value w, W1p.value z⟫_ℝ + ⟪W1p.gradient w, W1p.gradient z⟫_ℝ := by
  have hadd_sq := norm_add_sq_real (toW1p0Top w) (toW1p0Top z)
  have hwv_sq : ‖toW1p0Top (w + z)‖ ^ 2 =
      ‖W1p.value w + W1p.value z‖ ^ 2 + ‖W1p.gradient w + W1p.gradient z‖ ^ 2 := by
    simpa only [toW1p0Top, W1p.value_add, W1p.gradient_add] using
      W1p0.norm_sq_eq (toW1p0Top (w + z))
  have hw_sq : ‖toW1p0Top w‖ ^ 2 = ‖W1p.value w‖ ^ 2 + ‖W1p.gradient w‖ ^ 2 :=
    W1p0.norm_sq_eq (toW1p0Top w)
  have hz_sq : ‖toW1p0Top z‖ ^ 2 = ‖W1p.value z‖ ^ 2 + ‖W1p.gradient z‖ ^ 2 :=
    W1p0.norm_sq_eq (toW1p0Top z)
  have hv1 := norm_add_sq_real (W1p.value w) (W1p.value z)
  have hg1 := norm_add_sq_real (W1p.gradient w) (W1p.gradient z)
  have hsum : toW1p0Top (w + z) = toW1p0Top w + toW1p0Top z := rfl
  rw [hsum, hadd_sq, hw_sq, hz_sq] at hwv_sq
  linarith

private lemma norm_toW1p0Top_add_smul_sq {N : ℕ} (w v : ChoquardH1 N) (t : ℝ) :
    ‖toW1p0Top (w + t • v)‖ ^ 2 =
      ‖toW1p0Top w‖ ^ 2 + 2 * t * ⟪toW1p0Top w, toW1p0Top v⟫_ℝ +
        t ^ 2 * ‖toW1p0Top v‖ ^ 2 := by
  have h1 : ‖toW1p0Top (w + t • v)‖ ^ 2 =
      ‖W1p.value w + t • W1p.value v‖ ^ 2 + ‖W1p.gradient w + t • W1p.gradient v‖ ^ 2 := by
    simpa only [toW1p0Top, W1p.value_add, W1p.value_smul, W1p.gradient_add,
      W1p.gradient_smul] using W1p0.norm_sq_eq (toW1p0Top (w + t • v))
  have hv_sq : ‖W1p.value w + t • W1p.value v‖ ^ 2 =
      ‖W1p.value w‖ ^ 2 + 2 * t * ⟪W1p.value w, W1p.value v⟫_ℝ + t ^ 2 * ‖W1p.value v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hg_sq : ‖W1p.gradient w + t • W1p.gradient v‖ ^ 2 =
      ‖W1p.gradient w‖ ^ 2 + 2 * t * ⟪W1p.gradient w, W1p.gradient v⟫_ℝ +
        t ^ 2 * ‖W1p.gradient v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hw_sq : ‖toW1p0Top w‖ ^ 2 = ‖W1p.value w‖ ^ 2 + ‖W1p.gradient w‖ ^ 2 :=
    W1p0.norm_sq_eq (toW1p0Top w)
  have hvv_sq : ‖toW1p0Top v‖ ^ 2 = ‖W1p.value v‖ ^ 2 + ‖W1p.gradient v‖ ^ 2 :=
    W1p0.norm_sq_eq (toW1p0Top v)
  calc ‖toW1p0Top (w + t • v)‖ ^ 2
      = ‖W1p.value w + t • W1p.value v‖ ^ 2 + ‖W1p.gradient w + t • W1p.gradient v‖ ^ 2 := h1
    _ = (‖W1p.value w‖ ^ 2 + 2 * t * ⟪W1p.value w, W1p.value v⟫_ℝ + t ^ 2 * ‖W1p.value v‖ ^ 2) +
          (‖W1p.gradient w‖ ^ 2 + 2 * t * ⟪W1p.gradient w, W1p.gradient v⟫_ℝ +
            t ^ 2 * ‖W1p.gradient v‖ ^ 2) := by rw [hv_sq, hg_sq]
    _ = (‖W1p.value w‖ ^ 2 + ‖W1p.gradient w‖ ^ 2) +
          2 * t * (⟪W1p.value w, W1p.value v⟫_ℝ + ⟪W1p.gradient w, W1p.gradient v⟫_ℝ) +
          t ^ 2 * (‖W1p.value v‖ ^ 2 + ‖W1p.gradient v‖ ^ 2) := by ring
    _ = ‖toW1p0Top w‖ ^ 2 + 2 * t * ⟪toW1p0Top w, toW1p0Top v⟫_ℝ + t ^ 2 * ‖toW1p0Top v‖ ^ 2 := by
        linear_combination -hw_sq - t ^ 2 * hvv_sq - 2 * t * h1Inner_eq_l2_grad_add_val w v

private lemma hasDerivAt_choquardH1NormSq_add_smul {N : ℕ} (w v : ChoquardH1 N) :
    HasDerivAt (fun t : ℝ ↦ choquardH1NormSq (w + t • v)) (2 * ⟪toW1p0Top w, toW1p0Top v⟫_ℝ) 0 := by
  simp_rw [← norm_toW1p0Top_sq, norm_toW1p0Top_add_smul_sq]
  generalize ‖toW1p0Top w‖ ^ 2 = c0, ⟪toW1p0Top w, toW1p0Top v⟫_ℝ = c1, ‖toW1p0Top v‖ ^ 2 = c2
  have h1 : HasDerivAt (fun t : ℝ ↦ c0 + 2 * t * c1) (2 * c1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const c1).const_add c0
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c2
  exact ((h1.add h2).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (add_zero _)

private lemma ae_volume_of_top {N : ℕ} {α : Type*} {f g : ℝ^[N] → α}
    (h : f =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] g) : f =ᵐ[volume] g := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma ae_prod_fst {N : ℕ} {P : ℝ^[N] → Prop} (h : ∀ᵐ x : ℝ^[N], P x) :
    ∀ᵐ z : ℝ^[N] × ℝ^[N] ∂(volume.prod volume), P z.1 :=
  ae_iff.mpr ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).preimage_null
    (ae_iff.mp h))

private lemma ae_prod_snd {N : ℕ} {P : ℝ^[N] → Prop} (h : ∀ᵐ x : ℝ^[N], P x) :
    ∀ᵐ z : ℝ^[N] × ℝ^[N] ∂(volume.prod volume), P z.2 :=
  ae_iff.mpr ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).preimage_null
    (ae_iff.mp h))

private lemma memLp_abs_rpow_of_mul {N : ℕ} {r a : ℝ} (hr0 : 0 < r) (ha0 : 0 < a)
    {g : ℝ^[N] → ℝ} (hg : MemLp g (ENNReal.ofReal (r * a)) volume) :
    MemLp (fun x : ℝ^[N] ↦ |g x| ^ r) (ENNReal.ofReal a) volume := by
  have hm : AEStronglyMeasurable (fun x : ℝ^[N] ↦ |g x| ^ r) volume :=
    (hg.aestronglyMeasurable.norm.aemeasurable.pow_const r).aestronglyMeasurable
  have heq : eLpNorm (fun x : ℝ^[N] ↦ |g x| ^ r) (ENNReal.ofReal a) volume =
      eLpNorm g (ENNReal.ofReal (r * a)) volume ^ r := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr ha0).ne'
        ENNReal.ofReal_ne_top hm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (mul_pos hr0 ha0)).ne'
        ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal ha0.le, ENNReal.toReal_ofReal (mul_pos hr0 ha0).le,
      ← ENNReal.rpow_mul, show 1 / (r * a) * r = 1 / a by field_simp [hr0.ne', ha0.ne']]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_rpow_of_nonneg (abs_nonneg _) hr0.le, ← Real.norm_eq_abs, eNorm_norm,
      ← ENNReal.rpow_mul]
  exact memLp_iff.mpr (heq ▸ ENNReal.rpow_lt_top_of_nonneg hr0.le hg.ne)

private lemma h1Inner_eq_grad_add_val {N : ℕ} (w z : ChoquardH1 N) :
    ⟪toW1p0Top w, toW1p0Top z⟫_ℝ =
      (∫ x : ℝ^[N], ⟪W1p.gradient w x, W1p.gradient z x⟫_ℝ) +
        (∫ x : ℝ^[N], W1p.value w x * W1p.value z x) := by
  have h1 := norm_add_sq_real (toW1p0Top w) (toW1p0Top z)
  have hz_sum : ‖toW1p0Top w + toW1p0Top z‖ ^ 2 =
      ‖W1p.value w + W1p.value z‖ ^ 2 + ‖W1p.gradient w + W1p.gradient z‖ ^ 2 := by
    simpa only [toW1p0Top, Submodule.coe_add, W1p.value_add, W1p.gradient_add] using
      W1p0.norm_sq_eq (toW1p0Top w + toW1p0Top z)
  have h2 := norm_add_sq_real (W1p.value w) (W1p.value z)
  have h3 := norm_add_sq_real (W1p.gradient w) (W1p.gradient z)
  have hw_sq : ‖toW1p0Top w‖ ^ 2 = ‖W1p.value w‖ ^ 2 + ‖W1p.gradient w‖ ^ 2 := by
    simpa only [toW1p0Top] using W1p0.norm_sq_eq (toW1p0Top w)
  have hz_sq : ‖toW1p0Top z‖ ^ 2 = ‖W1p.value z‖ ^ 2 + ‖W1p.gradient z‖ ^ 2 := by
    simpa only [toW1p0Top] using W1p0.norm_sq_eq (toW1p0Top z)
  have hsp : ⟪toW1p0Top w, toW1p0Top z⟫_ℝ =
      ⟪W1p.gradient w, W1p.gradient z⟫_ℝ + ⟪W1p.value w, W1p.value z⟫_ℝ := by linarith
  rw [hsp, L2.inner_def, W1p.inner_value_eq_setIntegral]
  simp only [Opens.coe_top, setIntegral_univ]

private lemma h1Inner_ofTestFunction_top {N : ℕ} (w : ChoquardH1 N) (ψ : 𝓓(⊤Ω[N], ℝ)) :
    ⟪toW1p0Top w, toW1p0Top (W1p.ofTestFunctionₗ volume ⊤Ω[N] (2 : ℝ≥0∞) ψ)⟫_ℝ =
      (∫ x : ℝ^[N], ⟪W1p.gradient w x, ∇ (ψ : ℝ^[N] → ℝ) x⟫_ℝ) +
        (∫ x : ℝ^[N], W1p.value w x * (ψ : ℝ^[N] → ℝ) x) := by
  rw [h1Inner_eq_grad_add_val]; congr 1
  · exact integral_congr_ae ((W1p.gradient_ofTestFunctionₗ_top_ae (p := (2 : ℝ≥0∞)) ψ).mono
      fun _ hx ↦ by dsimp only; rw [hx])
  · exact integral_congr_ae ((W1p.value_ofTestFunctionₗ_top_ae (p := (2 : ℝ≥0∞)) ψ).mono
      fun _ hx ↦ by dsimp only; rw [hx])

private lemma rpow_sub_one_anti {r a b : ℝ} (hr1 : r ≤ 1) (ha : 0 < a) (hab : a ≤ b) :
    b ^ (r - 1) ≤ a ^ (r - 1) := by
  rw [show r - 1 = -(1 - r) by ring, Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hab (sub_nonneg.mpr hr1))

private lemma rpow_shifted_mul_test_le {N : ℕ} {r R c fx gx φx : ℝ}
    (hc : 0 < c) {φ : ℝ^[N] → ℝ} (hφ_supp : tsupport φ ⊆ ball (0 : ℝ^[N]) R) {x : ℝ^[N]}
    (hφx : φ x = φx) (hg_pos : 0 < gx) (hg_lb : x ∈ ball (0 : ℝ^[N]) R → c / 2 ≤ gx)
    (hg_ub : gx ≤ 2 * |fx|) :
    gx ^ (r - 1) * |φx| ≤ ((c / 2) ^ (r - 1) + (2 * |fx|) ^ (r - 1)) * |φx| := by
  by_cases hxB : x ∈ ball (0 : ℝ^[N]) R
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rcases le_or_gt 1 r with hr1 | hr1
    · linarith [Real.rpow_le_rpow hg_pos.le hg_ub (sub_nonneg.mpr hr1),
        Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ c / 2) (r - 1)]
    · linarith [rpow_sub_one_anti hr1.le (by positivity) (hg_lb hxB),
        Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * |fx|) (r - 1)]
  · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxB (hφ_supp hm)
    simp [← hφx, hφ0]

private lemma memLp_rpow_sub_one_mul_test {N : ℕ} {r a R c : ℝ}
    (hr0 : 0 < r) (ha1 : 1 < a) (hc : 0 < c) {f : ℝ^[N] → ℝ}
    (hf_mem : MemLp f (ENNReal.ofReal (r * a)) volume)
    (hf_lb : ∀ᵐ x ∂volume.restrict (ball (0 : ℝ^[N]) R), c ≤ f x)
    {φ : ℝ^[N] → ℝ} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ)
    (hφ_supp : tsupport φ ⊆ ball (0 : ℝ^[N]) R) :
    MemLp (fun x : ℝ^[N] ↦ ((c / 2) ^ (r - 1) + (2 * |f x|) ^ (r - 1)) * |φ x|)
      (ENNReal.ofReal a) volume := by
  have ha0 : 0 < a := zero_lt_one.trans ha1
  obtain ⟨Mφ, hMφ⟩ := hφ_cont.norm.bddAbove_range_of_hasCompactSupport hφ_cs.norm
  have hMφ_nn : 0 ≤ Mφ := (norm_nonneg (φ 0)).trans (hMφ ⟨0, rfl⟩)
  have hmeas_2f : AEStronglyMeasurable (fun x : ℝ^[N] ↦ (2 * |f x|) ^ (r - 1) * |φ x|) volume :=
    ((hf_mem.aestronglyMeasurable.norm.const_mul 2 |>.aemeasurable.pow_const
      (r - 1) |>.aestronglyMeasurable).mul hφ_cont.norm.aestronglyMeasurable)
  have h1 : MemLp (fun x : ℝ^[N] ↦ (c / 2) ^ (r - 1) * |φ x|) (ENNReal.ofReal a) volume :=
    (continuous_const.mul (continuous_abs.comp hφ_cont)).memLp_of_hasCompactSupport
      hφ_cs.norm.mul_left
  have h2 : MemLp (fun x : ℝ^[N] ↦ (2 * |f x|) ^ (r - 1) * |φ x|) (ENNReal.ofReal a) volume := by
    rcases le_or_gt r 1 with hr1 | hr1
    · refine ((continuous_const.mul (continuous_abs.comp hφ_cont)).memLp_of_hasCompactSupport
          hφ_cs.norm.mul_left : MemLp (fun x : ℝ^[N] ↦ (2 * c) ^ (r - 1) * |φ x|)
          (ENNReal.ofReal a) volume).mono hmeas_2f ?_
      filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mp hf_lb] with x hx
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_abs,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_abs]
      by_cases hxB : x ∈ ball (0 : ℝ^[N]) R
      · have hfx : 2 * c ≤ 2 * |f x| := by
          have := hx hxB; rw [abs_of_nonneg (hc.le.trans this)]; linarith
        exact mul_le_mul_of_nonneg_right (rpow_sub_one_anti hr1 (by positivity) hfx) (abs_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hxB (hφ_supp hmem)]
    · have hpart1 : MemLp (fun x : ℝ^[N] ↦
          2 ^ (r - 1) * Mφ * (ball (0 : ℝ^[N]) R).indicator (fun _ ↦ 1) x)
          (ENNReal.ofReal a) volume :=
        (memLp_indicator_const _ measurableSet_ball.nullMeasurableSet 1
          (Or.inr measure_ball_lt_top.ne)).const_mul _
      have hpart2 : MemLp (fun x : ℝ^[N] ↦ 2 ^ (r - 1) * Mφ * |f x| ^ r)
          (ENNReal.ofReal a) volume := (memLp_abs_rpow_of_mul hr0 ha0 hf_mem).const_mul _
      refine (hpart1.add hpart2).mono hmeas_2f (.of_forall fun x ↦ ?_)
      have hnn_rhs : 0 ≤
          ((fun x ↦ 2 ^ (r - 1) * Mφ * (ball (0 : ℝ^[N]) R).indicator (fun _ ↦ 1) x) +
            fun x ↦ 2 ^ (r - 1) * Mφ * |f x| ^ r) x :=
        add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hMφ_nn)
          (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hMφ_nn)
            (Real.rpow_nonneg (abs_nonneg _) _))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_abs,
        Real.norm_eq_abs, abs_of_nonneg hnn_rhs]; dsimp only [Pi.add_apply]
      by_cases hxB : x ∈ ball (0 : ℝ^[N]) R
      · rw [indicator_of_mem hxB, mul_one, Real.mul_rpow zero_le_two (abs_nonneg _)]
        have hpow_le : |f x| ^ (r - 1) ≤ 1 + |f x| ^ r := by
          rcases le_or_gt |f x| 1 with hle1 | hgt1
          · linarith [Real.rpow_le_one (abs_nonneg _) hle1 (sub_nonneg.mpr hr1.le),
              Real.rpow_nonneg (abs_nonneg (f x)) r]
          · linarith [Real.rpow_le_rpow_of_exponent_le hgt1.le (sub_le_self r zero_le_one)]
        have hmul_le := mul_le_mul hpow_le
          (Real.norm_eq_abs (φ x) ▸ hMφ ⟨x, rfl⟩ : |φ x| ≤ Mφ) (abs_nonneg _) (by positivity)
        nlinarith [Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (r - 1)]
      · rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hxB (hφ_supp hmem), abs_zero, mul_zero]
        exact add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hMφ_nn)
          (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hMφ_nn)
            (Real.rpow_nonneg (abs_nonneg _) _))
  exact (h1.add h2).ae_eq (.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

private lemma hasDerivAt_choquardNonlocalTerm_linear {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) {w : ChoquardH1 N}
    (hw_pos : ∀ᵐ x : ℝ^[N], 0 < W1p.value w x)
    (hw_ball_lb : ∀ R : ℝ, 0 < R → ∃ c : ℝ, 0 < c ∧
      ∀ᵐ x ∂volume.restrict (ball (0 : ℝ^[N]) R), c ≤ W1p.value w x)
    (φ : ℝ^[N] → ℝ) (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ) :
    Integrable (fun x : ℝ^[N] ↦ choquardNonlinearity α p q (W1p.value w) x * φ x) volume ∧
    HasDerivAt (fun t : ℝ ↦ choquardNonlocalTerm α p q (fun x ↦ W1p.value w x + t * φ x))
      (∫ x : ℝ^[N], choquardNonlinearity α p q (W1p.value w) x * φ x) 0 := by
  obtain ⟨R₀, hR₀⟩ := hφ_cs.isBounded.subset_ball (0 : ℝ^[N])
  set R : ℝ := max R₀ 1; have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hφ_supp : tsupport φ ⊆ ball (0 : ℝ^[N]) R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  obtain ⟨c, hc, hf_lb⟩ := hw_ball_lb R hR
  obtain ⟨Mφ, hMφ⟩ := hφ_cd.continuous.norm.bddAbove_range_of_hasCompactSupport hφ_cs.norm
  have hMφ_nn : 0 ≤ Mφ := (norm_nonneg (φ 0)).trans (hMφ ⟨0, rfl⟩)
  set δ₀ : ℝ := c / (2 * (Mφ + 1)); have hδ₀ : 0 < δ₀ := by positivity
  set f : ℝ^[N] → ℝ := ⇑(W1p.value w)
  have hf_meas : AEStronglyMeasurable f volume := (W1p.memLp_value w).aestronglyMeasurable
  obtain ⟨a, b, ha, hb, hsum, hpa1, _, hqb1, _⟩ := exists_hls_sobolev_exponents h
  obtain ⟨_, _, hglob_pa⟩ := exists_global_sobolev_rpow_le
    (isEnergySubcritical_iff.mpr ⟨h.one_le_dim, hpa1, fun _ ↦ by rwa [sobolevCriticalExp_def]⟩)
  obtain ⟨_, _, hglob_qb⟩ := exists_global_sobolev_rpow_le
    (isEnergySubcritical_iff.mpr ⟨h.one_le_dim, hqb1, fun _ ↦ by rwa [sobolevCriticalExp_def]⟩)
  have hf_pa : MemLp f (ENNReal.ofReal (p * a)) volume := (hglob_pa (toW1p0Top w)).1
  have hf_qb : MemLp f (ENNReal.ofReal (q * b)) volume := (hglob_qb (toW1p0Top w)).1
  let Bp : ℝ^[N] → ℝ := fun x ↦ p * ((c / 2) ^ (p - 1) + (2 * |f x|) ^ (p - 1)) * |φ x|
  let Bq : ℝ^[N] → ℝ := fun x ↦ q * ((c / 2) ^ (q - 1) + (2 * |f x|) ^ (q - 1)) * |φ x|
  have hBp_lp : MemLp Bp (ENNReal.ofReal a) volume :=
    ((memLp_rpow_sub_one_mul_test h.p_pos ha hc hf_pa hf_lb
      hφ_cd.continuous hφ_cs hφ_supp).const_mul p).ae_eq (.of_forall fun _ ↦ by
        dsimp only [Pi.mul_apply, Bp]; ring)
  have hBq_lp : MemLp Bq (ENNReal.ofReal b) volume :=
    ((memLp_rpow_sub_one_mul_test h.q_pos hb hc hf_qb hf_lb
      hφ_cd.continuous hφ_cs hφ_supp).const_mul q).ae_eq (.of_forall fun _ ↦ by
        dsimp only [Pi.mul_apply, Bq]; ring)
  have h2fp_lp : MemLp (fun x : ℝ^[N] ↦ (2 * |f x|) ^ p) (ENNReal.ofReal a) volume :=
    ((memLp_abs_rpow_of_mul h.p_pos (zero_lt_one.trans ha) hf_pa).const_mul (2 ^ p)).ae_eq
      (.of_forall fun _ ↦ (Real.mul_rpow zero_le_two (abs_nonneg _)).symm)
  have h2fq_lp : MemLp (fun x : ℝ^[N] ↦ (2 * |f x|) ^ q) (ENNReal.ofReal b) volume :=
    ((memLp_abs_rpow_of_mul h.q_pos (zero_lt_one.trans hb) hf_qb).const_mul (2 ^ q)).ae_eq
      (.of_forall fun _ ↦ (Real.mul_rpow zero_le_two (abs_nonneg _)).symm)
  obtain ⟨_, _, hls⟩ :=
    exists_choquardBilinearPairing_hls_bound h.alpha_pos h.alpha_lt_dim ha hb hsum
  let bnd : ℝ^[N] × ℝ^[N] → ℝ := fun z ↦
    choquardRieszKernel N α (z.1 - z.2) * Bp z.2 * (2 * |f z.1|) ^ q +
    choquardRieszKernel N α (z.1 - z.2) * (2 * |f z.2|) ^ p * Bq z.1
  have hbnd_int : Integrable bnd (volume.prod volume) :=
    (hls Bp _ hBp_lp h2fq_lp).1.add (hls _ Bq h2fp_lp hBq_lp).1
  let F : ℝ → ℝ^[N] × ℝ^[N] → ℝ := fun t z ↦
    choquardRieszKernel N α (z.1 - z.2) * |f z.2 + t * φ z.2| ^ p * |f z.1 + t * φ z.1| ^ q
  let F' : ℝ → ℝ^[N] × ℝ^[N] → ℝ := fun t z ↦ choquardRieszKernel N α (z.1 - z.2) *
    ((p * (f z.2 + t * φ z.2) ^ (p - 1) * φ z.2) * (f z.1 + t * φ z.1) ^ q +
     (f z.2 + t * φ z.2) ^ p * (q * (f z.1 + t * φ z.1) ^ (q - 1) * φ z.1))
  have hk_meas : Measurable fun z : ℝ^[N] × ℝ^[N] ↦ choquardRieszKernel N α (z.1 - z.2) := by
    rw [show (fun z : ℝ^[N] × ℝ^[N] ↦ choquardRieszKernel N α (z.1 - z.2)) =
      fun z ↦ rieszNormConst N α * ‖z.1 - z.2‖ ^ (α - (N : ℝ)) from
        funext fun z ↦ choquardRieszKernel_def ..]
    exact measurable_const.mul ((measurable_fst.sub measurable_snd).norm.pow_const _)
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) (volume.prod volume) := fun t ↦ by
    have hshift := hf_meas.add (hφ_cd.continuous.aestronglyMeasurable.const_mul t)
    exact (hk_meas.aestronglyMeasurable.mul
      ((hshift.norm.aemeasurable.pow_const p).aestronglyMeasurable.comp_snd)).mul
      ((hshift.norm.aemeasurable.pow_const q).aestronglyMeasurable.comp_fst)
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.prod volume) := by
    have hp1_m := ((hf_meas.aemeasurable.pow_const (p - 1)).aestronglyMeasurable.const_mul p).mul
      hφ_cd.continuous.aestronglyMeasurable
    have hq1_m := ((hf_meas.aemeasurable.pow_const (q - 1)).aestronglyMeasurable.const_mul q).mul
      hφ_cd.continuous.aestronglyMeasurable
    exact (hk_meas.aestronglyMeasurable.mul
      ((hp1_m.comp_snd.mul ((hf_meas.aemeasurable.pow_const q).aestronglyMeasurable.comp_fst)).add
        (((hf_meas.aemeasurable.pow_const p).aestronglyMeasurable.comp_snd).mul
          hq1_m.comp_fst))).congr (.of_forall fun z ↦ by dsimp [F']; simp)
  have hgood_pt : ∀ᵐ x : ℝ^[N], 0 < f x ∧ (x ∈ ball (0 : ℝ^[N]) R → c ≤ f x) :=
    (hw_pos.and ((ae_restrict_iff' isOpen_ball.measurableSet).mp hf_lb)).mono fun _ h1 ↦ h1
  have hgood_bounds : ∀ {x : ℝ^[N]} {t : ℝ}, 0 < f x → (x ∈ ball (0 : ℝ^[N]) R → c ≤ f x) →
      t ∈ closedBall (0 : ℝ) δ₀ → 0 < f x + t * φ x ∧
        (x ∈ ball (0 : ℝ^[N]) R → c / 2 ≤ f x + t * φ x) ∧ f x + t * φ x ≤ 2 * |f x| := by
    intro x t hfx hlb ht; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
    by_cases hxB : x ∈ ball (0 : ℝ^[N]) R
    · have hcx := hlb hxB
      have hmul_abs : |t * φ x| ≤ c / 2 := by
        rw [abs_mul]
        calc |t| * |φ x| ≤ δ₀ * Mφ := mul_le_mul ht (hMφ ⟨x, rfl⟩) (abs_nonneg _) hδ₀.le
          _ = (c / 2) * (Mφ / (Mφ + 1)) := by dsimp [δ₀]; field_simp
          _ ≤ (c / 2) * 1 := mul_le_mul_of_nonneg_left
              (div_le_one_of_le₀ (by linarith) (by positivity)) (by positivity)
          _ = c / 2 := mul_one _
      have hab := abs_le.mp hmul_abs; rw [abs_of_pos hfx]
      exact ⟨by linarith, fun _ ↦ by linarith, by linarith⟩
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxB (hφ_supp hm)
      rw [hφ0, mul_zero, add_zero, abs_of_pos hfx]
      exact ⟨hfx, fun hm ↦ (hxB hm).elim, by linarith⟩
  have hk_nn_prod : ∀ z : ℝ^[N] × ℝ^[N], 0 ≤ choquardRieszKernel N α (z.1 - z.2) := fun z ↦
    choquardRieszKernel_nonneg h.alpha_pos h.alpha_lt_dim (z.1 - z.2)
  have hdiff_and_bound : ∀ᵐ z ∂(volume.prod volume), ∀ t ∈ closedBall (0 : ℝ) δ₀,
      HasDerivAt (fun s ↦ F s z) (F' t z) t ∧ ‖F' t z‖ ≤ bnd z := by
    filter_upwards [ae_prod_fst hgood_pt, ae_prod_snd hgood_pt] with z hz1 hz2 t ht
    obtain ⟨hq_pos_t, hq_lb_t, hq_ub_t⟩ := hgood_bounds hz1.1 hz1.2 ht
    obtain ⟨hp_pos_t, hp_lb_t, hp_ub_t⟩ := hgood_bounds hz2.1 hz2.2 ht
    have hpow_d : ∀ {y φy r : ℝ}, 0 < y + t * φy →
        HasDerivAt (fun s ↦ |y + s * φy| ^ r) (r * (y + t * φy) ^ (r - 1) * φy) t :=
      fun {y φy r} hpos ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ y + s * φy) φy t := by
          simpa using ((hasDerivAt_id t).mul_const φy).const_add y
        have hpow := (Real.hasDerivAt_rpow_const (p := r) (x := y + t * φy)
          (Or.inl hpos.ne')).comp t hlin
        have hev : (fun s ↦ |y + s * φy| ^ r) =ᶠ[𝓝 t] fun s ↦ (y + s * φy) ^ r :=
          ((continuous_const.add (continuous_id.mul continuous_const)).tendsto t |>.eventually
            (isOpen_Ioi.mem_nhds hpos)).mono fun s (hs : 0 < y + s * φy) ↦ by
              dsimp only; rw [abs_of_pos hs]
        simpa only [Function.comp_def, mul_assoc] using hpow.congr_of_eventuallyEq hev
    refine ⟨by
      have hd := ((hpow_d (r := p) hp_pos_t).mul (hpow_d (r := q) hq_pos_t)).const_mul
        (choquardRieszKernel N α (z.1 - z.2))
      exact (hd.congr_of_eventuallyEq (.of_forall fun _ ↦ by
        dsimp [F]; ring)).congr_deriv (by
        dsimp [F']; rw [abs_of_pos hp_pos_t, abs_of_pos hq_pos_t]), ?_⟩
    have hp_term := rpow_shifted_mul_test_le (r := p) hc hφ_supp rfl hp_pos_t hp_lb_t hp_ub_t
    have hq_term := rpow_shifted_mul_test_le (r := q) hc hφ_supp rfl hq_pos_t hq_lb_t hq_ub_t
    have hq_pow_le := Real.rpow_le_rpow hq_pos_t.le hq_ub_t h.q_pos.le
    have hp_pow_le := Real.rpow_le_rpow hp_pos_t.le hp_ub_t h.p_pos.le
    have hp_sum_nn : 0 ≤ (c / 2) ^ (p - 1) + (2 * |f z.2|) ^ (p - 1) := by positivity
    have hq_sum_nn : 0 ≤ (c / 2) ^ (q - 1) + (2 * |f z.1|) ^ (q - 1) := by positivity
    have hb1 : |p * (f z.2 + t * φ z.2) ^ (p - 1) * φ z.2 * (f z.1 + t * φ z.1) ^ q| ≤
        Bp z.2 * (2 * |f z.1|) ^ q := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos h.p_pos,
        abs_of_nonneg (Real.rpow_nonneg hp_pos_t.le _),
        abs_of_nonneg (Real.rpow_nonneg hq_pos_t.le _)]
      have hnn1 : 0 ≤ p * (((c / 2) ^ (p - 1) + (2 * |f z.2|) ^ (p - 1)) * |φ z.2|) :=
        mul_nonneg h.p_pos.le (mul_nonneg hp_sum_nn (abs_nonneg _))
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hp_term h.p_pos.le) hq_pow_le
        (Real.rpow_nonneg hq_pos_t.le _) hnn1
      dsimp [Bp]
      linarith only [hmul]
    have hb2 : |(f z.2 + t * φ z.2) ^ p * (q * (f z.1 + t * φ z.1) ^ (q - 1) * φ z.1)| ≤
        (2 * |f z.2|) ^ p * Bq z.1 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos h.q_pos,
        abs_of_nonneg (Real.rpow_nonneg hp_pos_t.le _),
        abs_of_nonneg (Real.rpow_nonneg hq_pos_t.le _)]
      have hmul := mul_le_mul hp_pow_le (mul_le_mul_of_nonneg_left hq_term h.q_pos.le)
        (mul_nonneg h.q_pos.le (mul_nonneg (Real.rpow_nonneg hq_pos_t.le _) (abs_nonneg _)))
        (by positivity)
      dsimp [Bq]
      linarith only [hmul]
    dsimp [F', bnd]
    rw [abs_mul, abs_of_nonneg (hk_nn_prod z), mul_assoc (choquardRieszKernel N α (z.1 - z.2)),
      mul_assoc (choquardRieszKernel N α (z.1 - z.2)), ← mul_add]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hb1 hb2)) (hk_nn_prod z)
  obtain ⟨_, hderiv_prod⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (closedBall_mem_nhds (0 : ℝ) hδ₀) (Eventually.of_forall hF_meas)
    (by simpa [F] using (exists_choquardNonlocalTerm_h1_bound h).choose_spec.2 w |>.1) hF'_meas
    (hdiff_and_bound.mono fun z hz t ht ↦ (hz t ht).2) hbnd_int
    (hdiff_and_bound.mono fun z hz t ht ↦ (hz t ht).1)
  have hprod_eq : ∀ t : ℝ, choquardNonlocalTerm α p q (fun x ↦ f x + t * φ x) =
      ∫ z, F t z ∂(volume.prod volume) := fun t ↦ by
    rw [choquardNonlocalTerm_eq_bilinearPairing]
    exact (hls _ _
      (memLp_abs_rpow_of_mul h.p_pos (zero_lt_one.trans ha)
        (hf_pa.add ((hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs).const_mul t)))
      (memLp_abs_rpow_of_mul h.q_pos (zero_lt_one.trans hb)
        (hf_qb.add ((hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs).const_mul t)))).2.2.1
  let G1 : ℝ^[N] × ℝ^[N] → ℝ := fun z ↦
    choquardRieszKernel N α (z.1 - z.2) * |f z.2| ^ p * (q * |f z.1| ^ (q - 2) * f z.1 * φ z.1)
  let G2 : ℝ^[N] × ℝ^[N] → ℝ := fun z ↦
    choquardRieszKernel N α (z.1 - z.2) * (p * |f z.2| ^ (p - 2) * f z.2 * φ z.2) * |f z.1| ^ q
  have hF'0_eq : F' 0 =ᵐ[volume.prod volume] fun z ↦ G1 z + G2 z := by
    filter_upwards [ae_prod_fst hw_pos, ae_prod_snd hw_pos] with z hz1 hz2
    dsimp [F', G1, G2]; rw [zero_mul, add_zero, zero_mul, add_zero, abs_of_pos hz1, abs_of_pos hz2]
    have hp_eq : (f z.2) ^ (p - 2) * f z.2 = (f z.2) ^ (p - 1) := by
      rw [← Real.rpow_add_one hz2.ne', show p - 2 + 1 = p - 1 by ring]
    have hq_eq : (f z.1) ^ (q - 2) * f z.1 = (f z.1) ^ (q - 1) := by
      rw [← Real.rpow_add_one hz1.ne', show q - 2 + 1 = q - 1 by ring]
    rw [← hp_eq, ← hq_eq]; ring
  let G2' : ℝ^[N] × ℝ^[N] → ℝ := fun z ↦
    choquardRieszKernel N α (z.1 - z.2) * |f z.2| ^ q * (p * |f z.1| ^ (p - 2) * f z.1 * φ z.1)
  have hint_side : ∀ {r s : ℝ} {Br Bs : ℝ^[N] → ℝ}, 0 < r → 0 < s →
      (∀ x, Br x = r * ((c / 2) ^ (r - 1) + (2 * |f x|) ^ (r - 1)) * |φ x|) →
      (∀ x, Bs x = (2 * |f x|) ^ s) →
      Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
        choquardRieszKernel N α (z.1 - z.2) * Bs z.2 * Br z.1) (volume.prod volume) →
      Integrable (fun z : ℝ^[N] × ℝ^[N] ↦ choquardRieszKernel N α (z.1 - z.2) * |f z.2| ^ s *
        (r * |f z.1| ^ (r - 2) * f z.1 * φ z.1)) (volume.prod volume) :=
    fun {r s Br Bs} hr hs hBr hBs hdom ↦ by
      refine hdom.mono' ((hk_meas.aestronglyMeasurable.mul
          ((hf_meas.norm.aemeasurable.pow_const s).aestronglyMeasurable.comp_snd)).mul
          (((((hf_meas.norm.aemeasurable.pow_const (r - 2)).aestronglyMeasurable.const_mul r).mul
            hf_meas).mul hφ_cd.continuous.aestronglyMeasurable).comp_fst)) ?_
      filter_upwards [ae_prod_fst hgood_pt] with z hz1
      rw [Real.norm_eq_abs, hBr, hBs]
      have hr_pow : |f z.1| ^ (r - 2) * |f z.1| = |f z.1| ^ (r - 1) := by
        rw [← Real.rpow_add_one (abs_ne_zero.mpr hz1.1.ne'), show r - 2 + 1 = r - 1 by ring]
      have h1 := Real.rpow_le_rpow (abs_nonneg (f z.2))
        (le_mul_of_one_le_left (abs_nonneg _) one_le_two) hs.le
      have h2 := rpow_shifted_mul_test_le (r := r) hc hφ_supp rfl (abs_pos.mpr hz1.1.ne')
        (fun hxB ↦ (half_le_self hc.le).trans (by rw [abs_of_pos hz1.1]; exact hz1.2 hxB))
        (le_mul_of_one_le_left (abs_nonneg _) one_le_two)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hk_nn_prod z),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_pos hr,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc r, hr_pow]
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left h1 (hk_nn_prod z))
        (mul_le_mul_of_nonneg_left h2 hr.le)
        (mul_nonneg hr.le (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)))
        (mul_nonneg (hk_nn_prod z) (Real.rpow_nonneg (by positivity) _))
      linarith only [hmul]
  have hG1_int : Integrable G1 (volume.prod volume) :=
    hint_side h.q_pos h.p_pos (fun _ ↦ rfl) (fun _ ↦ rfl) (hls _ Bq h2fp_lp hBq_lp).1
  have hG2'_int : Integrable G2' (volume.prod volume) :=
    hint_side h.p_pos h.q_pos (fun _ ↦ rfl) (fun _ ↦ rfl)
      ((hls Bp _ hBp_lp h2fq_lp).1.swap.congr (.of_forall fun z ↦ by
        simp only [Function.comp_def, Prod.swap]; rw [choquardRieszKernel_sub_comm]; ring))
  have hG2_int : Integrable G2 (volume.prod volume) := hG2'_int.swap.congr (.of_forall fun z ↦ by
    dsimp [Function.comp_def, Prod.swap, G2, G2']; rw [choquardRieszKernel_sub_comm]; ring)
  have h1_slice : (fun x : ℝ^[N] ↦ ∫ y : ℝ^[N], G1 (x, y)) = fun x : ℝ^[N] ↦
      (q * choquardRieszConv α (fun y ↦ |f y| ^ p) x * |f x| ^ (q - 2) * f x) * φ x :=
    funext fun x ↦ by
      dsimp [G1]; rw [integral_mul_const, ← mul_assoc, ← mul_assoc, mul_left_comm _ q,
        ← mul_assoc q, choquardRieszConv_def]
  have h2_slice : (fun x : ℝ^[N] ↦ ∫ y : ℝ^[N], G2' (x, y)) = fun x : ℝ^[N] ↦
      (p * choquardRieszConv α (fun y ↦ |f y| ^ q) x * |f x| ^ (p - 2) * f x) * φ x :=
    funext fun x ↦ by
      dsimp [G2']; rw [integral_mul_const, ← mul_assoc, ← mul_assoc, mul_left_comm _ p,
        ← mul_assoc p, choquardRieszConv_def]
  have hint1 := h1_slice ▸ hG1_int.integral_prod_left
  have hint2 := h2_slice ▸ hG2'_int.integral_prod_left
  have hnl_eq : ∀ x, (q * choquardRieszConv α (fun y ↦ |f y| ^ p) x * |f x| ^ (q - 2) * f x) * φ x +
      (p * choquardRieszConv α (fun y ↦ |f y| ^ q) x * |f x| ^ (p - 2) * f x) * φ x =
      choquardNonlinearity α p q f x * φ x := fun x ↦ by rw [choquardNonlinearity_def]; ring
  have hF'0_int : ∫ z, F' 0 z ∂(volume.prod volume) =
      ∫ x : ℝ^[N], choquardNonlinearity α p q f x * φ x := by
    have hG2_swap : ∫ z, G2 z ∂(volume.prod volume) = ∫ z, G2' z ∂(volume.prod volume) := by
      rw [← integral_prod_swap]; exact integral_congr_ae (.of_forall fun z ↦ by
        dsimp [Prod.swap, G2, G2']; rw [choquardRieszKernel_sub_comm]; ring)
    rw [integral_congr_ae hF'0_eq, integral_add hG1_int hG2_int, hG2_swap,
      integral_prod G1 hG1_int, integral_prod G2' hG2'_int, h1_slice, h2_slice,
      ← integral_add hint1 hint2]
    exact integral_congr_ae (.of_forall hnl_eq)
  exact ⟨(hint1.add hint2).congr (.of_forall hnl_eq), by
    rw [← hF'0_int]; exact hderiv_prod.congr_of_eventuallyEq (.of_forall fun t ↦ hprod_eq t)⟩

private lemma eulerLagrange_unscaled_minimizer {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) {w : ChoquardH1 N}
    (hw_mem : w ∈ choquardMinSet N α p q) (hw_min : choquardH1NormSq w = choquardMinValue N α p q)
    (hw_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value w x)
    (φ : ℝ^[N] → ℝ) (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ) :
    Integrable (fun x ↦ choquardNonlinearity α p q (W1p.value w) x * φ x) volume ∧
    (∫ x, ⟪W1p.gradient w x, ∇ φ x⟫_ℝ) + (∫ x, W1p.value w x * φ x) =
      (choquardMinValue N α p q / (p + q)) *
        ∫ x, choquardNonlinearity α p q (W1p.value w) x * φ x := by
  obtain ⟨hint_φ, hI_deriv⟩ := hasDerivAt_choquardNonlocalTerm_linear h
    (ae_pos_of_nonneg_minimizer h hw_mem hw_min hw_nn)
    (exists_ball_essential_lower_bound_of_nonneg_minimizer h hw_mem hw_min hw_nn) φ hφ_cd hφ_cs
  refine ⟨hint_φ, ?_⟩
  let ψ : 𝓓(⊤Ω[N], ℝ) := ⟨φ, hφ_cd, hφ_cs, by simp⟩
  let v : ChoquardH1 N := W1p.ofTestFunctionₗ volume ⊤Ω[N] (2 : ℝ≥0∞) ψ
  let I : ℝ → ℝ := fun t ↦ choquardNonlocalTerm α p q (fun x ↦ W1p.value w x + t * φ x)
  have hI_eq : ∀ t : ℝ, choquardNonlocalTerm α p q (W1p.value (w + t • v)) = I t := fun t ↦
    choquardNonlocalTerm_congr_ae α p q (by
      filter_upwards [ae_volume_of_top (W1p.value_add_ae w (t • v)),
        ae_volume_of_top (W1p.value_smul_ae t v),
        W1p.value_ofTestFunctionₗ_top_ae (p := (2 : ℝ≥0∞)) ψ] with x ha hs hv
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hv]; rfl)
  have hI0 : I 0 = 1 := by
    have : I 0 = choquardNonlocalTerm α p q (W1p.value w) := by dsimp [I]; simp
    rw [this, mem_choquardMinSet_iff.mp hw_mem]
  have hpow_deriv : HasDerivAt (fun t : ℝ ↦ (I t) ^ (2 / (p + q)))
      ((2 / (p + q)) * ∫ x, choquardNonlinearity α p q (W1p.value w) x * φ x) 0 := by
    have hd := (Real.hasDerivAt_rpow_const (p := 2 / (p + q)) (x := I 0)
      (Or.inl (by rw [hI0]; exact one_ne_zero))).comp (0 : ℝ) hI_deriv
    rwa [hI0, Real.one_rpow, mul_one] at hd
  let g : ℝ → ℝ := fun t ↦
    choquardH1NormSq (w + t • v) - choquardMinValue N α p q * (I t) ^ (2 / (p + q))
  have hg_deriv : HasDerivAt g (2 * ⟪toW1p0Top w, toW1p0Top v⟫_ℝ - choquardMinValue N α p q *
      ((2 / (p + q)) * ∫ x, choquardNonlinearity α p q (W1p.value w) x * φ x)) 0 :=
    (hasDerivAt_choquardH1NormSq_add_smul w v).sub (hpow_deriv.const_mul (choquardMinValue N α p q))
  have hlmin : IsLocalMin g 0 := Filter.Eventually.of_forall fun t ↦ by
    dsimp [g]; rw [zero_smul, add_zero, hw_min, hI0, Real.one_rpow, mul_one, sub_self, ← hI_eq t]
    linarith [choquardMinValue_mul_rpow_le h (w + t • v)]
  have hcrit := hg_deriv.deriv ▸ hlmin.deriv_eq_zero
  have hpq_ne : p + q ≠ 0 := (add_pos h.p_pos h.q_pos).ne'
  have hinner_eq : ⟪toW1p0Top w, toW1p0Top v⟫_ℝ = (choquardMinValue N α p q / (p + q)) *
      ∫ x, choquardNonlinearity α p q (W1p.value w) x * φ x := by
    have hmul : choquardMinValue N α p q * ((2 / (p + q)) *
        ∫ x, choquardNonlinearity α p q (W1p.value w) x * φ x) = 2 *
        ((choquardMinValue N α p q / (p + q)) *
          ∫ x, choquardNonlinearity α p q (W1p.value w) x * φ x) := by field_simp [hpq_ne]
    linarith
  rwa [h1Inner_ofTestFunction_top] at hinner_eq

private lemma choquardNonlinearity_smul_pos {N : ℕ} {α p q lam : ℝ} (hlam : 0 < lam)
    (f : ℝ^[N] → ℝ) (x : ℝ^[N]) : choquardNonlinearity α p q (fun y ↦ lam * f y) x =
      lam ^ (p + q - 1) * choquardNonlinearity α p q f x := by
  have hconv : ∀ r : ℝ, choquardRieszConv α (fun y ↦ |lam * f y| ^ r) x =
      lam ^ r * choquardRieszConv α (fun y ↦ |f y| ^ r) x := fun r ↦ by
    rw [choquardRieszConv_def, choquardRieszConv_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [abs_mul, abs_of_pos hlam, Real.mul_rpow hlam.le (abs_nonneg _)]; ring)
  have hexp : ∀ r s : ℝ, lam ^ r * lam ^ (s - 2) * lam = lam ^ (r + s - 1) := fun r s ↦ by
    rw [← Real.rpow_add hlam, ← Real.rpow_add_one hlam.ne']; congr 1; ring
  rw [choquardNonlinearity_def, choquardNonlinearity_def, hconv p, hconv q, abs_mul,
    abs_of_pos hlam, Real.mul_rpow hlam.le (abs_nonneg _), Real.mul_rpow hlam.le (abs_nonneg _)]
  calc _ = (lam ^ p * lam ^ (q - 2) * lam) *
          (q * choquardRieszConv α (fun y ↦ |f y| ^ p) x * |f x| ^ (q - 2) * f x) +
        (lam ^ q * lam ^ (p - 2) * lam) *
          (p * choquardRieszConv α (fun y ↦ |f y| ^ q) x * |f x| ^ (p - 2) * f x) := by ring
    _ = _ := by rw [hexp p q, hexp q p, add_comm q p]; ring

private lemma groundState_of_weakSol_and_norm_eq {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) {u : ChoquardH1 N}
    (hu_ne : u ≠ 0) (hu_sol : IsChoquardWeakSol α p q u)
    (hu_norm : choquardH1NormSq u =
      (p + q) * (choquardMinValue N α p q / (p + q)) ^ ((p + q) / (p + q - 2))) :
    IsChoquardGroundState α p q u := by
  have hpq2 := sub_pos.mpr h.two_lt_add; have hpq_pos := add_pos h.p_pos h.q_pos
  have hc₀ := div_pos (choquardMinValue_pos h) hpq_pos
  obtain ⟨_, _, hbound⟩ := exists_choquardNonlocalTerm_h1_bound h
  rw [isChoquardGroundState_iff]; refine ⟨hu_ne, hu_sol, fun v hv_ne hv_sol ↦ ?_⟩
  rw [choquardEnergy_eq_mul_h1NormSq_of_isChoquardWeakSol
      h.alpha_pos h.alpha_lt_dim h.p_pos h.q_pos hu_sol,
    choquardEnergy_eq_mul_h1NormSq_of_isChoquardWeakSol
      h.alpha_pos h.alpha_lt_dim h.p_pos h.q_pos hv_sol]
  refine mul_le_mul_of_nonneg_left ?_ (by
    have := one_div_lt_one_div_of_lt zero_lt_two h.two_lt_add; linarith)
  set Iv := choquardNonlocalTerm α p q (W1p.value v)
  have hIv_pos : 0 < Iv := (hbound v).2.2.mpr hv_ne
  have hneh_v : choquardH1NormSq v = (p + q) * Iv :=
    choquardH1NormSq_eq_mul_nonlocal_of_isChoquardWeakSol
      h.alpha_pos h.alpha_lt_dim h.p_pos h.q_pos hv_sol
  have hsob_v : (choquardMinValue N α p q / (p + q)) * Iv ^ (2 / (p + q)) ≤ Iv := by
    have h1 : choquardMinValue N α p q * Iv ^ (2 / (p + q)) ≤ (p + q) * Iv := by
      simpa only [hneh_v] using choquardMinValue_mul_rpow_le h v
    rw [div_mul_eq_mul_div, div_le_iff₀ hpq_pos]; linarith
  have hexp_sum : (p + q - 2) / (p + q) + 2 / (p + q) = 1 := by field_simp [hpq_pos.ne']; ring
  have hpow_le : choquardMinValue N α p q / (p + q) ≤ Iv ^ ((p + q - 2) / (p + q)) := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hIv_pos (2 / (p + q)))
    calc (choquardMinValue N α p q / (p + q)) * Iv ^ (2 / (p + q)) ≤ Iv := hsob_v
      _ = Iv ^ ((p + q - 2) / (p + q) + 2 / (p + q)) := by rw [hexp_sum, Real.rpow_one]
      _ = Iv ^ ((p + q - 2) / (p + q)) * Iv ^ (2 / (p + q)) := Real.rpow_add hIv_pos _ _
  have hIv_ge : (choquardMinValue N α p q / (p + q)) ^ ((p + q) / (p + q - 2)) ≤ Iv :=
    (Real.rpow_le_rpow hc₀.le hpow_le (by positivity)).trans_eq (by
      rw [← Real.rpow_mul hIv_pos.le, div_mul_div_cancel₀ hpq_pos.ne', div_self hpq2.ne',
        Real.rpow_one])
  rw [hu_norm, hneh_v]; exact mul_le_mul_of_nonneg_left hIv_ge hpq_pos.le

/-- **Lagrange multiplier rescaling to a positive ground state (Proposition 3.1).**
Under `IsAdmissibleChoquardExponents N α p q`, for any nonnegative minimizer
$w \in \text{choquardMinSet } N\, \alpha\, p\, q$ with
`choquardH1NormSq w = choquardMinValue N α p q`, the rescaled function
$u = (M_p / (p + q))^{1 / (p + q - 2)} w$ is an almost-everywhere strictly positive weak
solution and ground state (`IsChoquardGroundState α p q u`). -/
theorem isChoquardWeakSol_and_groundState_of_nonneg_minimizer {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) {w : ChoquardH1 N}
    (hw_mem : w ∈ choquardMinSet N α p q) (hw_min : choquardH1NormSq w = choquardMinValue N α p q)
    (hw_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value w x) :
    let u : ChoquardH1 N := (choquardMinValue N α p q / (p + q)) ^ (1 / (p + q - 2)) • w
    IsChoquardWeakSol α p q u ∧ IsChoquardGroundState α p q u ∧
      ∀ᵐ x : ℝ^[N], 0 < W1p.value u x := by
  intro u
  have hpq2 := sub_pos.mpr h.two_lt_add; have hpq_pos := add_pos h.p_pos h.q_pos
  set c₀ : ℝ := choquardMinValue N α p q / (p + q)
  have hc₀ := div_pos (choquardMinValue_pos h) hpq_pos
  set lam : ℝ := c₀ ^ (1 / (p + q - 2)); have hlam := Real.rpow_pos_of_pos hc₀ (1 / (p + q - 2))
  have hu_val_ae : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ lam * W1p.value w x :=
    (ae_volume_of_top (W1p.value_smul_ae lam w)).mono fun _ hx ↦ by
      rw [hx, Pi.smul_apply, smul_eq_mul]
  have hu_grad_ae : (W1p.gradient u : ℝ^[N] → ℝ^[N]) =ᵐ[volume] fun x ↦ lam • W1p.gradient w x :=
    (W1p.gradient_smul lam w).symm ▸ ae_volume_of_top (Lp.coeFn_smul lam (W1p.gradient w))
  have hu_pos : ∀ᵐ x : ℝ^[N], 0 < W1p.value u x :=
    (hu_val_ae.and (ae_pos_of_nonneg_minimizer h hw_mem hw_min hw_nn)).mono fun _ ⟨h1, h2⟩ ↦
      h1 ▸ mul_pos hlam h2
  have hlam_pow : lam ^ (p + q - 1) = c₀ * lam := by
    have h1 : lam ^ (p + q - 2) = c₀ := by
      dsimp [lam]; rw [← Real.rpow_mul hc₀.le, one_div_mul_cancel hpq2.ne', Real.rpow_one]
    calc lam ^ (p + q - 1) = lam ^ ((p + q - 2) + 1) := by ring_nf
      _ = c₀ * lam := by rw [Real.rpow_add hlam, Real.rpow_one, h1]
  have hnl_u_ae : choquardNonlinearity α p q (W1p.value u) =ᵐ[volume]
      fun x ↦ c₀ * lam * choquardNonlinearity α p q (W1p.value w) x :=
    (choquardNonlinearity_congr_ae α p q hu_val_ae).trans (.of_forall fun _ ↦ by
      rw [choquardNonlinearity_smul_pos hlam, hlam_pow])
  have hcomm : IsAdmissibleChoquardExponents N α q p := by
    rcases isAdmissibleChoquardExponents_iff.mp h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact isAdmissibleChoquardExponents_iff.mpr
      ⟨h1, h2, h3, by linarith, by linarith, h8, h9, h6, h7⟩
  obtain ⟨a, b, ha, hb, hsum, hpa1, hpa2, hqb1, hqb2⟩ := exists_hls_sobolev_exponents h
  obtain ⟨a', b', ha', hb', hsum', hqa1, hqa2, hpb1, hpb2⟩ := exists_hls_sobolev_exponents hcomm
  have hglob : ∀ {r : ℝ}, 2 < r → r < 2 * (N : ℝ) / ((N : ℝ) - 2) →
      MemLp (W1p.value u) (ENNReal.ofReal r) volume := fun hr1 hr2 ↦ by
    obtain ⟨_, _, hg⟩ := exists_global_sobolev_rpow_le
      (isEnergySubcritical_iff.mpr ⟨h.one_le_dim, hr1, fun _ ↦ by rwa [sobolevCriticalExp_def]⟩)
    exact (hg (toW1p0Top u)).1
  obtain ⟨_, _, hls⟩ :=
    exists_choquardBilinearPairing_hls_bound h.alpha_pos h.alpha_lt_dim ha hb hsum
  obtain ⟨_, _, hls'⟩ :=
    exists_choquardBilinearPairing_hls_bound h.alpha_pos h.alpha_lt_dim ha' hb' hsum'
  have hu_conv_ae : ∀ᵐ x : ℝ^[N], W1p.value u x ≠ 0 →
      Integrable (fun y ↦ choquardRieszKernel N α (x - y) * |W1p.value u y| ^ p) volume ∧
      Integrable (fun y ↦ choquardRieszKernel N α (x - y) * |W1p.value u y| ^ q) volume :=
    (((hls _ _ (memLp_abs_rpow_of_mul h.p_pos (zero_lt_one.trans ha) (hglob hpa1 hpa2))
      (memLp_abs_rpow_of_mul h.q_pos (zero_lt_one.trans hb) (hglob hqb1 hqb2))).2.1).and
      ((hls' _ _ (memLp_abs_rpow_of_mul h.q_pos (zero_lt_one.trans ha') (hglob hqa1 hqa2))
      (memLp_abs_rpow_of_mul h.p_pos (zero_lt_one.trans hb') (hglob hpb1 hpb2))).2.1)).mono
      fun _ ⟨h1, h2⟩ _ ↦ ⟨h1, h2⟩
  have hu_sol : IsChoquardWeakSol α p q u := by
    rw [isChoquardWeakSol_iff]; refine ⟨hu_conv_ae, fun φ hφ_cd hφ_cs ↦ ?_⟩
    obtain ⟨hint_w, heq_w⟩ := eulerLagrange_unscaled_minimizer h hw_mem hw_min hw_nn φ hφ_cd hφ_cs
    refine ⟨(hint_w.const_mul (c₀ * lam)).congr
      (hnl_u_ae.mono fun _ hx ↦ by dsimp only; rw [hx]; ring), ?_⟩
    have hg_u : (∫ x, ⟪W1p.gradient u x, ∇ φ x⟫_ℝ) = lam * ∫ x, ⟪W1p.gradient w x, ∇ φ x⟫_ℝ := by
      rw [← integral_const_mul]; exact integral_congr_ae
        (hu_grad_ae.mono fun _ hx ↦ by dsimp only; rw [hx, inner_smul_left, RCLike.conj_to_real])
    have hv_u : (∫ x, W1p.value u x * φ x) = lam * ∫ x, W1p.value w x * φ x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (hu_val_ae.mono fun _ hx ↦ by dsimp only; rw [hx]; ring)
    have hrhs_u : (∫ x, choquardNonlinearity α p q (W1p.value u) x * φ x) =
        lam * (c₀ * ∫ x, choquardNonlinearity α p q (W1p.value w) x * φ x) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (hnl_u_ae.mono fun _ hx ↦ by dsimp only; rw [hx]; ring)
    rw [hg_u, hv_u, hrhs_u, ← mul_add, heq_w]
  have hu_ne : u ≠ 0 := fun hu0 ↦
    ((hu_pos.and (by rw [hu0, W1p.value_zero]; exact ae_volume_of_top (Lp.coeFn_zero ℝ 2 _))).mono
      fun _ ⟨h1, h2⟩ ↦ absurd h2 h1.ne').exists.elim fun _ hf ↦ hf
  have hu_norm_eq : choquardH1NormSq u = (p + q) * c₀ ^ ((p + q) / (p + q - 2)) := by
    have hlam2 : lam ^ 2 = c₀ ^ (2 / (p + q - 2)) := by
      dsimp [lam]; rw [← Real.rpow_natCast (c₀ ^ (1 / (p + q - 2))) 2, ← Real.rpow_mul hc₀.le]
      congr 1; push_cast; ring
    have hw_sq : ‖w‖ ^ 2 = choquardH1NormSq w := (choquardH1NormSq_eq_norm_sq w).symm
    have hMp_eq : choquardMinValue N α p q = c₀ * (p + q) := (div_mul_cancel₀ _ hpq_pos.ne').symm
    rw [choquardH1NormSq_eq_norm_sq]; change ‖lam • w‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow, hlam2, hw_sq, hw_min, hMp_eq]
    calc c₀ ^ (2 / (p + q - 2)) * (c₀ * (p + q))
        = (p + q) * (c₀ ^ (2 / (p + q - 2)) * c₀ ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = (p + q) * c₀ ^ ((p + q) / (p + q - 2)) := by
          rw [← Real.rpow_add hc₀]; congr 2; field_simp [hpq2.ne']; ring
  exact ⟨hu_sol, groundState_of_weakSol_and_norm_eq h hu_ne hu_sol hu_norm_eq, hu_pos⟩

/-- **Existence of a positive ground state solution (Theorem 1.1).**
Under `IsAdmissibleChoquardExponents N α p q`, there exists a ground state weak solution
$u \in H^1(\mathbb{R}^N)$ (`IsChoquardGroundState α p q u`) satisfying
$\forall^{\mathrm{a.e.}}\, x \in \mathbb{R}^N,\; 0 < u(x)$. -/
theorem theorem1_positive_ground_state {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) :
    ∃ u : ChoquardH1 N, IsChoquardGroundState α p q u ∧ ∀ᵐ x : ℝ^[N], 0 < W1p.value u x := by
  obtain ⟨w, hw_mem, hw_min, hw_nn⟩ := proposition3_1_minimizer_exists h
  obtain ⟨_, hu_gs, hu_pos⟩ :=
    isChoquardWeakSol_and_groundState_of_nonneg_minimizer h hw_mem hw_min hw_nn
  exact ⟨_, hu_gs, hu_pos⟩

/-- **Existence of a positive ground state from explicit exponent bounds (Theorem 1.1).**
Given $3 \le N$, $0 < \alpha < N$, $2 (N + \alpha) / N < p + q < 2 (N + \alpha) / (N - 2)$, and
$2 \alpha / N < p, q < 2 N / (N - 2)$, there exists an almost-everywhere strictly positive ground
state weak solution $u \in H^1(\mathbb{R}^N)$ (`IsChoquardGroundState α p q u`). -/
theorem theorem1_positive_ground_state_of_bounds {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hsum_low : 2 * ((N : ℝ) + α) / (N : ℝ) < p + q)
    (hsum_high : p + q < 2 * ((N : ℝ) + α) / ((N : ℝ) - 2))
    (hp_low : 2 * α / (N : ℝ) < p) (hp_high : p < 2 * (N : ℝ) / ((N : ℝ) - 2))
    (hq_low : 2 * α / (N : ℝ) < q) (hq_high : q < 2 * (N : ℝ) / ((N : ℝ) - 2)) :
    ∃ u : ChoquardH1 N, IsChoquardGroundState α p q u ∧ ∀ᵐ x : ℝ^[N], 0 < W1p.value u x :=
  theorem1_positive_ground_state (isAdmissibleChoquardExponents_iff.mpr
    ⟨hN, hα₀, hαN, hsum_low, hsum_high, hp_low, hp_high, hq_low, hq_high⟩)

end Papers.arxiv_1706_00706
