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
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# Nonlocal Lions Vanishing Lemma and Exponent-Sharpness Counterexamples

This module establishes the concentration-compactness vanishing theory for the two-exponent
nonlinear Choquard functional on $H^1(\mathbb{R}^N)$ ($N \ge 3$) together with explicit
three-dimensional counterexamples at $(N, \alpha, p, q) = (3, 2, 1, 3)$ demonstrating the
necessity of the individual Hardy–Littlewood–Sobolev exponent bounds
$2 \alpha / N < p < 2 N / (N - 2)$ and $2 \alpha / N < q < 2 N / (N - 2)$.

## Main declarations

* `Papers.arxiv_1706_00706.ballLpSup`, `Papers.arxiv_1706_00706.ballLpSup_def`,
  `Papers.arxiv_1706_00706.nonempty_ball_setIntegral_rpow`,
  `Papers.arxiv_1706_00706.bddAbove_ball_setIntegral_rpow`,
  `Papers.arxiv_1706_00706.setIntegral_ball_rpow_le_ballLpSup`,
  `Papers.arxiv_1706_00706.ballLpSup_le_iff`, `Papers.arxiv_1706_00706.ballLpSup_nonneg`,
  `Papers.arxiv_1706_00706.tendsto_ballLpSup_zero_iff`: guarded ball-integral supremum
  $\sup_{z \in \mathbb{R}^N} \int_{B_r(z)} |u(x)|^s\,dx$ on $H^1(\mathbb{R}^N)$ for
  $2 \le s < 2 N / (N - 2)$.
* `Papers.arxiv_1706_00706.tendsto_integral_abs_rpow_zero_of_ballLpSup_zero`,
  `Papers.arxiv_1706_00706.tendsto_eLpNorm_zero_of_ballLpSup_zero`: general-radius, general-$s$
  Lions
  concentration-compactness vanishing lemma on $H^1(\mathbb{R}^N)$ yielding $L^\sigma(\mathbb{R}^N)$
  convergence to $0$ for every subcritical exponent $2 < \sigma < 2 N / (N - 2)$.
* `Papers.arxiv_1706_00706.lemma3_1_nonlocal_vanishing`,
  `Papers.arxiv_1706_00706.IsAdmissibleChoquardExponents.tendsto_choquardNonlocalTerm_zero`:
  nonlocal
  Choquard vanishing $\int_{\mathbb{R}^N} (I_\alpha * |v_m|^p) |v_m|^q\,dx \to 0$ for bounded
  $H^1(\mathbb{R}^N)$ sequences with vanishing ball $L^s$ integrals under the individual and sum
  HLS–Sobolev exponent bounds.
* `Papers.arxiv_1706_00706.not_isAdmissibleChoquardExponents_three_two_one_three`,
  `Papers.arxiv_1706_00706.exists_counterexample_lemma3_1`,
  `Papers.arxiv_1706_00706.choquardMinValue_three_two_one_three_eq_zero`,
  `Papers.arxiv_1706_00706.not_exists_minimizer_three_two_one_three`,
  `Papers.arxiv_1706_00706.not_exists_pos_choquardWeakSol_three_two_one_three`,
  `Papers.arxiv_1706_00706.not_exists_pos_choquardGroundState_three_two_one_three`: sharpness
  counterexamples at $(N, \alpha, p, q) = (3, 2, 1, 3)$.

## Source correspondence

From `main.tex` (`arXiv:1706.00706v1`):

* Lemma 3.1 (lines 345–366): `ballLpSup`, `tendsto_ballLpSup_zero_iff`,
  `tendsto_integral_abs_rpow_zero_of_ballLpSup_zero`, `tendsto_eLpNorm_zero_of_ballLpSup_zero`,
  `lemma3_1_nonlocal_vanishing`, `exists_counterexample_lemma3_1`.
* Eq. (1.4) / Eq. (3.1), Proposition 3.1 (lines 228–244, 335–342):
  `IsAdmissibleChoquardExponents.tendsto_choquardNonlocalTerm_zero`,
  `choquardMinValue_three_two_one_three_eq_zero`, `not_exists_minimizer_three_two_one_three`.
* Theorem 1.1, Eq. (1.3) (lines 218–224):
  `not_isAdmissibleChoquardExponents_three_two_one_three`,
  `not_exists_pos_choquardWeakSol_three_two_one_three`,
  `not_exists_pos_choquardGroundState_three_two_one_three`.

## Formalization Notes

Statement discrepancy / formalization note on Lemma 3.1, Proposition 3.1, and
Theorem 1.1 in `arXiv:1706.00706v1`:

1. In Lemma 3.1 (lines 356–360), the Hardy–Littlewood–Sobolev inequality is invoked at
   $l = \frac{p + q}{q} \frac{N}{N + \alpha}$ and $t = \frac{p + q}{p} \frac{N}{N + \alpha}$. While
   $1 / l + 1 / t + (N - \alpha) / N = 2$, the HLS hypotheses $l > 1$ and $t > 1$ require
   $(p + q) / q > (N + \alpha) / N$ and $(p + q) / p > (N + \alpha) / N$, which do not follow from
   $(N + \alpha) s / N < p + q < 2 (N + \alpha) / (N - 2)$ alone. By Fourier–Motzkin elimination
   (`exists_hls_sobolev_exponents`), controlling the Choquard functional on $H^1(\mathbb{R}^N)$ via
   HLS and subcritical Sobolev embeddings requires $2 \alpha / N < p, q < 2 N / (N - 2)$
   (`lemma3_1_nonlocal_vanishing`).
2. At $(N, \alpha, p, q) = (3, 2, 1, 3)$, all standing positivity and sum bounds hold while
   $p = 1 \le 4 / 3 = 2 \alpha / N$. A bounded two-scale $H^1(\mathbb{R}^3)$ sequence with
   $\sup_{z \in \mathbb{R}^3} \int_{B_1(z)} |v_m|^2\,dx \to 0$ has
   $\int_{\mathbb{R}^3} (I_2 * |v_m|) |v_m|^3\,dx \to +\infty$ (`exists_counterexample_lemma3_1`),
   forcing $M_p = 0$ without a minimizer (`choquardMinValue_three_two_one_three_eq_zero`,
   `not_exists_minimizer_three_two_one_three`), and no a.e.-positive weak or ground state solution
   exists (`not_exists_pos_choquardWeakSol_three_two_one_three`,
   `not_exists_pos_choquardGroundState_three_two_one_three`).
-/

public noncomputable section

namespace Papers.arxiv_1706_00706

open TauCeti Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### 1. Guarded ball-integral supremum `ballLpSup` -/

section BallLpSup

/-- Translation-invariant supremum $\sup_{z \in \mathbb{R}^N} \int_{B_r(z)} |u(x)|^s\,dx$ of ball
$L^s$ integrals for $u \in H^1(\mathbb{R}^N)$. -/
def ballLpSup {N : ℕ} (r s : ℝ) (u : ChoquardH1 N) : ℝ :=
  sSup ((fun z : ℝ^[N] ↦ ∫ x in Metric.ball z r, |W1p.value u x| ^ s) '' Set.univ)

/-- Definitional formula for `Papers.arxiv_1706_00706.ballLpSup`. -/
theorem ballLpSup_def {N : ℕ} (r s : ℝ) (u : ChoquardH1 N) :
    ballLpSup r s u =
      sSup ((fun z : ℝ^[N] ↦ ∫ x in Metric.ball z r, |W1p.value u x| ^ s) '' Set.univ) := by
  rfl

/-- The family of ball integrals $\{\int_{B_r(z)} |u(x)|^s\,dx : z \in \mathbb{R}^N\}$ is nonempty
for all $(N, r, s)$ and $u \in H^1(\mathbb{R}^N)$. -/
theorem nonempty_ball_setIntegral_rpow {N : ℕ} (r s : ℝ) (u : ChoquardH1 N) :
    ((fun z : ℝ^[N] ↦ ∫ x in Metric.ball z r, |W1p.value u x| ^ s) '' Set.univ).Nonempty :=
  ⟨_, ⟨0, Set.mem_univ 0, rfl⟩⟩

private lemma integrable_value_abs_rpow {N : ℕ} {s : ℝ} (hN : 3 ≤ N) (hs2 : 2 ≤ s)
    (hs_lt : s < 2 * (N : ℝ) / ((N : ℝ) - 2)) (u : ChoquardH1 N) :
    Integrable (fun x : ℝ^[N] ↦ |W1p.value u x| ^ s) volume := by
  rcases hs2.eq_or_lt with rfl | hs_gt
  · have hsq : (fun x : ℝ^[N] ↦ |W1p.value u x| ^ (2 : ℝ)) = fun x ↦ (W1p.value u x) ^ 2 := by
      funext x; rw [Real.rpow_two, sq_abs]
    exact hsq ▸ (W1p.memLp_value u).integrable_sq
  · have hsub : IsEnergySubcritical N s :=
      isEnergySubcritical_iff.mpr ⟨by omega, hs_gt, fun _ ↦ by rwa [sobolevCriticalExp_def]⟩
    obtain ⟨_, _, hglob⟩ := exists_global_sobolev_rpow_le hsub
    exact (hglob ⟨u, W1p.mem_w1p0Submodule_top (by norm_num) u⟩).2.1

/-- For $N \ge 3$ and $2 \le s < 2 N / (N - 2)$, the set of ball integrals
$\{\int_{B_r(z)} |u(x)|^s\,dx : z \in \mathbb{R}^N\}$ is bounded above by the global integral
$\int_{\mathbb{R}^N} |u(x)|^s\,dx$. -/
theorem bddAbove_ball_setIntegral_rpow {N : ℕ} {s : ℝ} (hN : 3 ≤ N) (hs2 : 2 ≤ s)
    (hs_lt : s < 2 * (N : ℝ) / ((N : ℝ) - 2)) (r : ℝ) (u : ChoquardH1 N) :
    BddAbove ((fun z : ℝ^[N] ↦ ∫ x in Metric.ball z r, |W1p.value u x| ^ s) '' Set.univ) := by
  refine ⟨∫ x : ℝ^[N], |W1p.value u x| ^ s, ?_⟩
  rintro _ ⟨z, _, rfl⟩
  exact setIntegral_le_integral (integrable_value_abs_rpow hN hs2 hs_lt u)
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) s)

/-- Pointwise bound $\int_{B_r(z)} |u(x)|^s\,dx \le \text{ballLpSup } r\, s\, u$ for $N \ge 3$ and
$2 \le s < 2 N / (N - 2)$. -/
theorem setIntegral_ball_rpow_le_ballLpSup {N : ℕ} {s : ℝ} (hN : 3 ≤ N) (hs2 : 2 ≤ s)
    (hs_lt : s < 2 * (N : ℝ) / ((N : ℝ) - 2)) (r : ℝ) (u : ChoquardH1 N) (z : ℝ^[N]) :
    (∫ x in Metric.ball z r, |W1p.value u x| ^ s) ≤ ballLpSup r s u :=
  le_csSup (bddAbove_ball_setIntegral_rpow hN hs2 hs_lt r u) ⟨z, Set.mem_univ z, rfl⟩

/-- Upper-bound characterization of `ballLpSup` for $N \ge 3$ and $2 \le s < 2 N / (N - 2)$. -/
theorem ballLpSup_le_iff {N : ℕ} {s : ℝ} (hN : 3 ≤ N) (hs2 : 2 ≤ s)
    (hs_lt : s < 2 * (N : ℝ) / ((N : ℝ) - 2)) {r c : ℝ} {u : ChoquardH1 N} :
    ballLpSup r s u ≤ c ↔
      ∀ z : ℝ^[N], (∫ x in Metric.ball z r, |W1p.value u x| ^ s) ≤ c := by
  rw [ballLpSup_def,
    csSup_le_iff (bddAbove_ball_setIntegral_rpow hN hs2 hs_lt r u)
      (nonempty_ball_setIntegral_rpow r s u)]
  simp

/-- Nonnegativity of `ballLpSup r s u` for $N \ge 3$ and $2 \le s < 2 N / (N - 2)$. -/
theorem ballLpSup_nonneg {N : ℕ} {s : ℝ} (hN : 3 ≤ N) (hs2 : 2 ≤ s)
    (hs_lt : s < 2 * (N : ℝ) / ((N : ℝ) - 2)) (r : ℝ) (u : ChoquardH1 N) :
    0 ≤ ballLpSup r s u :=
  (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) s).trans
    (setIntegral_ball_rpow_le_ballLpSup hN hs2 hs_lt r u 0)

/-- Equivalence between `ballLpSup r s (v m) → 0` and uniform decay of ball integrals
$\int_{B_r(z)} |v_m(x)|^s\,dx$ over $z \in \mathbb{R}^N$, for $N \ge 3$ and
$2 \le s < 2 N / (N - 2)$. -/
theorem tendsto_ballLpSup_zero_iff {N : ℕ} {s : ℝ} (hN : 3 ≤ N) (hs2 : 2 ≤ s)
    (hs_lt : s < 2 * (N : ℝ) / ((N : ℝ) - 2)) (r : ℝ) (v : ℕ → ChoquardH1 N) :
    Tendsto (fun m ↦ ballLpSup r s (v m)) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ m in atTop, ∀ z : ℝ^[N],
        ∫ x in Metric.ball z r, |W1p.value (v m) x| ^ s ≤ ε := by
  refine ⟨fun htend ε hε ↦ (htend.eventually (Iio_mem_nhds hε)).mono fun m hm z ↦
    (setIntegral_ball_rpow_le_ballLpSup hN hs2 hs_lt r (v m) z).trans hm.le, fun h ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h (ε / 2) (half_pos hε))
  refine ⟨M, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ballLpSup_nonneg hN hs2 hs_lt r (v m))]
  linarith [(ballLpSup_le_iff hN hs2 hs_lt).mpr (hM m hm)]

end BallLpSup

/-! ### 2. General-radius, general-$s$ Lions vanishing lemma on $H^1(\mathbb{R}^N)$ -/

section LionsVanishingGeneral

private lemma sq_le_add_rpow_of_two_le {s δ t : ℝ} (hs2 : 2 ≤ s) (hδ : 0 < δ) (ht : 0 ≤ t) :
    t ^ 2 ≤ δ + δ ^ (-((s - 2) / 2)) * t ^ s := by
  rcases le_or_gt (t ^ 2) δ with hle | hgt
  · linarith [show 0 ≤ δ ^ (-((s - 2) / 2)) * t ^ s by positivity]
  · have ht_pos : 0 < t := ht.eq_or_lt.resolve_left fun h0 ↦ by subst h0; norm_num at hgt; linarith
    have ht2 : δ ≤ t ^ (2 : ℝ) := by rw [Real.rpow_two]; exact hgt.le
    have hpow : δ ^ ((s - 2) / 2) ≤ t ^ (s - 2) :=
      (Real.rpow_le_rpow hδ.le ht2 (div_nonneg (sub_nonneg.mpr hs2) zero_le_two)).trans_eq
        (by rw [← Real.rpow_mul ht_pos.le, mul_div_cancel₀ _ two_ne_zero])
    have hmul1 : t ^ 2 * δ ^ ((s - 2) / 2) ≤ t ^ s :=
      (mul_le_mul_of_nonneg_left hpow (sq_nonneg t)).trans_eq
        (by rw [← Real.rpow_two, ← Real.rpow_add ht_pos, show (2 : ℝ) + (s - 2) = s by ring])
    have hmul2 : t ^ 2 ≤ δ ^ (-((s - 2) / 2)) * t ^ s := by
      calc t ^ 2
          = δ ^ (-((s - 2) / 2)) * (t ^ 2 * δ ^ ((s - 2) / 2)) := by
            rw [mul_left_comm, ← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ δ ^ (-((s - 2) / 2)) * t ^ s :=
            mul_le_mul_of_nonneg_left hmul1 (Real.rpow_nonneg hδ.le _)
    linarith

private lemma setIntegral_ball_one_rpow_le_mul_ballLpSup {N : ℕ} {s r : ℝ} (hN : 3 ≤ N)
    (hs2 : 2 ≤ s) (hs_lt : s < 2 * (N : ℝ) / ((N : ℝ) - 2)) (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u : ChoquardH1 N) (y : ℝ^[N]),
      (∫ x in Metric.ball y 1, |W1p.value u x| ^ s) ≤ K * ballLpSup r s u := by
  obtain ⟨F, hF⟩ := (isCompact_closedBall (0 : ℝ^[N]) 1).elim_finite_subcover
    (fun w : ℝ^[N] ↦ Metric.ball w r) (fun _ ↦ isOpen_ball)
    (fun w _ ↦ mem_iUnion.mpr ⟨w, mem_ball_self hr⟩)
  refine ⟨(F.card : ℝ) + 1, by positivity, fun u y ↦ ?_⟩
  let g : ℝ^[N] → ℝ := fun x ↦ |W1p.value u x| ^ s
  have hg_int : Integrable g volume := integrable_value_abs_rpow hN hs2 hs_lt u
  have hg_nn : ∀ x : ℝ^[N], 0 ≤ g x := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) s
  have hpt : ∀ x : ℝ^[N],
      (Metric.ball y 1).indicator g x ≤ ∑ w ∈ F, (Metric.ball (y + w) r).indicator g x := by
    intro x
    by_cases hx : x ∈ Metric.ball y 1
    · obtain ⟨w, hwF, hxw⟩ := mem_iUnion₂.mp
        (hF (mem_closedBall_zero_iff.mpr (dist_eq_norm x y ▸ (mem_ball.mp hx).le)))
      have hxyw : x ∈ Metric.ball (y + w) r := by
        rw [mem_ball, dist_eq_norm, show x - (y + w) = (x - y) - w by abel, ← dist_eq_norm]
        exact mem_ball.mp hxw
      rw [indicator_of_mem hx, ← indicator_of_mem hxyw g]
      exact Finset.single_le_sum (f := fun z ↦ (Metric.ball (y + z) r).indicator g x)
        (fun _ _ ↦ indicator_nonneg (fun p _ ↦ hg_nn p) x) hwF
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun p _ ↦ hg_nn p) x
  have hsum_le : (∫ x in Metric.ball y 1, g x) ≤
      ∑ w ∈ F, ∫ x in Metric.ball (y + w) r, g x := by
    rw [← integral_indicator measurableSet_ball]
    exact (integral_mono (hg_int.indicator measurableSet_ball)
      (integrable_finsetSum F fun _ _ ↦ hg_int.indicator measurableSet_ball) hpt).trans_eq
      ((integral_finsetSum F fun _ _ ↦ hg_int.indicator measurableSet_ball).trans
        (by simp_rw [integral_indicator measurableSet_ball]))
  have hcard : ∑ w ∈ F, ∫ x in Metric.ball (y + w) r, g x ≤ (F.card : ℝ) * ballLpSup r s u :=
    (Finset.sum_le_sum fun w _ ↦
      setIntegral_ball_rpow_le_ballLpSup hN hs2 hs_lt r u (y + w)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  linarith [ballLpSup_nonneg hN hs2 hs_lt r u]

/-- **General-radius, general-$s$ Lions vanishing lemma on $H^1(\mathbb{R}^N)$ (integral form).**
For $N \ge 3$, $2 \le s < 2 N / (N - 2)$, $r > 0$, any bounded sequence $v_m \in H^1(\mathbb{R}^N)$
with $\text{ballLpSup } r\, s\, (v_m) \to 0$, and any subcritical exponent
$2 < \sigma < 2 N / (N - 2)$, one has $\int_{\mathbb{R}^N} |v_m(x)|^\sigma\,dx \to 0$. -/
theorem tendsto_integral_abs_rpow_zero_of_ballLpSup_zero {N : ℕ} {s r σ : ℝ}
    (hN : 3 ≤ N) (hs2 : 2 ≤ s) (hs_lt : s < 2 * (N : ℝ) / ((N : ℝ) - 2)) (hr : 0 < r)
    {v : ℕ → ChoquardH1 N} (hbdd : ∃ M : ℝ, ∀ m : ℕ, ‖v m‖ ≤ M)
    (hvan : Tendsto (fun m ↦ ballLpSup r s (v m)) atTop (𝓝 0))
    (hσ2 : 2 < σ) (hσ_lt : σ < 2 * (N : ℝ) / ((N : ℝ) - 2)) :
    Tendsto (fun m ↦ ∫ x, |W1p.value (v m) x| ^ σ) atTop (𝓝 0) := by
  obtain ⟨K, hK_pos, hK⟩ := setIntegral_ball_one_rpow_le_mul_ballLpSup hN hs2 hs_lt hr
  let V : ℝ := volume.real (Metric.ball (0 : ℝ^[N]) 1)
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hvan2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ y : ℝ^[N],
      ∫ x in Metric.ball y 1, (W1p.value (v m) x) ^ 2 ≤ ε := by
    intro ε hε
    let δ : ℝ := ε / (2 * (V + 1))
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    let Cδ : ℝ := δ ^ (-((s - 2) / 2))
    have hCδ_pos : 0 < Cδ := Real.rpow_pos_of_pos hδ_pos _
    refine (hvan.eventually (Iio_mem_nhds (div_pos hε (by positivity : 0 < 2 * K * Cδ)))).mono
      fun m hm y ↦ ?_
    have hs_int : IntegrableOn (fun x ↦ |W1p.value (v m) x| ^ s) (Metric.ball y 1) volume :=
      (integrable_value_abs_rpow hN hs2 hs_lt (v m)).integrableOn
    have hdom_int : IntegrableOn (fun x ↦ δ + Cδ * |W1p.value (v m) x| ^ s)
        (Metric.ball y 1) volume :=
      (integrableOn_const measure_ball_lt_top.ne).add (hs_int.const_mul Cδ)
    have hmono := setIntegral_mono_on (W1p.memLp_value (v m)).integrable_sq.integrableOn
      hdom_int measurableSet_ball
      fun x _ ↦ sq_abs (W1p.value (v m) x) ▸ sq_le_add_rpow_of_two_le hs2 hδ_pos (abs_nonneg _)
    rw [integral_add (integrableOn_const measure_ball_lt_top.ne) (hs_int.const_mul Cδ),
      setIntegral_const, smul_eq_mul, volume.addHaar_real_ball_center y 1,
      integral_const_mul] at hmono
    have hterm1 : V * δ ≤ ε / 2 := by
      have hV1 : V / (V + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have heq : V * δ = (V / (V + 1)) * (ε / 2) := by
        dsimp only [δ]; field_simp [(by positivity : (0 : ℝ) < V + 1).ne']
      nlinarith
    have hterm2 : Cδ * (∫ x in Metric.ball y 1, |W1p.value (v m) x| ^ s) ≤ ε / 2 :=
      ((mul_le_mul_of_nonneg_left (hK (v m) y) hCδ_pos.le).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm.le hK_pos.le) hCδ_pos.le)).trans_eq
        (by field_simp [hK_pos.ne', hCδ_pos.ne'])
    change (∫ x in Metric.ball y 1, (W1p.value (v m) x) ^ 2) ≤ ε
    linarith
  obtain ⟨M, hM⟩ := hbdd
  exact tendsto_integral_abs_rpow_zero_of_vanishing
    (isEnergySubcritical_iff.mpr ⟨by omega, hσ2, fun _ ↦ by rwa [sobolevCriticalExp_def]⟩)
    (v := fun m ↦ ⟨v m, W1p.mem_w1p0Submodule_top (by norm_num) (v m)⟩)
    ⟨M, fun m ↦ by simpa using hM m⟩ hvan2

private lemma eLpNorm_toReal_eq_integral_rpow {N : ℕ} {σ : ℝ} (hσ0 : 0 < σ)
    {f : ℝ^[N] → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hint : Integrable (fun x ↦ |f x| ^ σ) volume) :
    (eLpNorm f (ENNReal.ofReal σ) volume).toReal = (∫ x, |f x| ^ σ) ^ (1 / σ) := by
  have hl : (∫⁻ x, ‖f x‖ₑ ^ σ) = ENNReal.ofReal (∫ x, |f x| ^ σ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) σ)]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hσ0.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hσ0).ne'
    ENNReal.ofReal_ne_top hf_meas, ENNReal.toReal_ofReal hσ0.le, hl, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) σ)]

/-- **General-radius, general-$s$ Lions vanishing lemma on $H^1(\mathbb{R}^N)$ ($L^\sigma$-norm
form).** For $N \ge 3$, $2 \le s < 2 N / (N - 2)$, $r > 0$, any bounded sequence
$v_m \in H^1(\mathbb{R}^N)$ with $\text{ballLpSup } r\, s\, (v_m) \to 0$, and any subcritical
exponent $2 < \sigma < 2 N / (N - 2)$, one has $\|v_m\|_{L^\sigma(\mathbb{R}^N)} \to 0$. -/
theorem tendsto_eLpNorm_zero_of_ballLpSup_zero {N : ℕ} {s r σ : ℝ}
    (hN : 3 ≤ N) (hs2 : 2 ≤ s) (hs_lt : s < 2 * (N : ℝ) / ((N : ℝ) - 2)) (hr : 0 < r)
    {v : ℕ → ChoquardH1 N} (hbdd : ∃ M : ℝ, ∀ m : ℕ, ‖v m‖ ≤ M)
    (hvan : Tendsto (fun m ↦ ballLpSup r s (v m)) atTop (𝓝 0))
    (hσ2 : 2 < σ) (hσ_lt : σ < 2 * (N : ℝ) / ((N : ℝ) - 2)) :
    Tendsto (fun m ↦ (eLpNorm (W1p.value (v m)) (ENNReal.ofReal σ) volume).toReal)
      atTop (𝓝 0) := by
  have hσ0 : 0 < σ := by linarith
  have hpow : Tendsto (fun m ↦ (∫ x, |W1p.value (v m) x| ^ σ) ^ (1 / σ)) atTop (𝓝 0) := by
    have hcont := Real.continuousAt_rpow_const 0 (1 / σ) (Or.inr (by positivity))
    simpa only [Function.comp_def, Real.zero_rpow (one_div_ne_zero hσ0.ne')] using
      hcont.tendsto.comp
        (tendsto_integral_abs_rpow_zero_of_ballLpSup_zero hN hs2 hs_lt hr hbdd hvan hσ2 hσ_lt)
  exact hpow.congr fun m ↦ (eLpNorm_toReal_eq_integral_rpow hσ0
    (W1p.memLp_value (v m)).aestronglyMeasurable
    (integrable_value_abs_rpow hN hσ2.le hσ_lt (v m))).symm

end LionsVanishingGeneral

/-! ### 3. Repaired nonlocal Choquard vanishing lemma -/

section NonlocalVanishing

private lemma memLp_and_toReal_rpow_eq {N : ℕ} {p a : ℝ} (hp : 0 < p) (ha : 0 < a)
    {f : ℝ^[N] → ℝ} (hmem : MemLp f (ENNReal.ofReal (p * a)) volume) :
    MemLp (fun x ↦ |f x| ^ p) (ENNReal.ofReal a) volume ∧
      (eLpNorm (fun x ↦ |f x| ^ p) (ENNReal.ofReal a) volume).toReal =
        (eLpNorm f (ENNReal.ofReal (p * a)) volume).toReal ^ p := by
  have hpa_pos : 0 < p * a := mul_pos hp ha
  have hf_meas := hmem.aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (fun x ↦ |f x| ^ p) volume :=
    (hf_meas.norm.aemeasurable.pow_const p).aestronglyMeasurable
  have heq : eLpNorm (fun x ↦ |f x| ^ p) (ENNReal.ofReal a) volume =
      eLpNorm f (ENNReal.ofReal (p * a)) volume ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr ha).ne'
        ENNReal.ofReal_ne_top hg_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpa_pos).ne'
        ENNReal.ofReal_ne_top hf_meas,
      ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hpa_pos.le, ← ENNReal.rpow_mul,
      show 1 / (p * a) * p = 1 / a by field_simp [hp.ne', ha.ne']]
    exact congrArg (· ^ (1 / a)) (lintegral_congr fun x ↦ by
      rw [Real.eNorm_rpow_of_nonneg (abs_nonneg _) hp.le, ← Real.norm_eq_abs, eNorm_norm,
        ← ENNReal.rpow_mul])
  exact ⟨memLp_iff.mpr (heq ▸ ENNReal.rpow_lt_top_of_nonneg hp.le hmem.ne),
    by rw [heq, ENNReal.toReal_rpow]⟩

/-- **Nonlocal Choquard vanishing lemma on $H^1(\mathbb{R}^N)$.**
Let $N \ge 3$, $0 < \alpha < N$, $2 \le s < 2 N / (N - 2)$, $r > 0$,
$(N + \alpha) s / N < p + q < 2 (N + \alpha) / (N - 2)$,
$2 \alpha / N < p < 2 N / (N - 2)$, and $2 \alpha / N < q < 2 N / (N - 2)$.
For every bounded sequence $v_m \in H^1(\mathbb{R}^N)$ satisfying
$\text{ballLpSup } r\, s\, (v_m) \to 0$, one has
$\int_{\mathbb{R}^N} (I_\alpha * |v_m|^p)(x) |v_m(x)|^q\,dx \to 0$. -/
theorem lemma3_1_nonlocal_vanishing {N : ℕ} {α s r p q : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hs2 : 2 ≤ s) (hs_lt : s < 2 * (N : ℝ) / ((N : ℝ) - 2)) (hr : 0 < r)
    (hsum1 : ((N : ℝ) + α) * s / (N : ℝ) < p + q)
    (hsum2 : p + q < 2 * ((N : ℝ) + α) / ((N : ℝ) - 2))
    (hp1 : 2 * α / (N : ℝ) < p) (hp2 : p < 2 * (N : ℝ) / ((N : ℝ) - 2))
    (hq1 : 2 * α / (N : ℝ) < q) (hq2 : q < 2 * (N : ℝ) / ((N : ℝ) - 2))
    {v : ℕ → ChoquardH1 N} (hbdd : ∃ M : ℝ, ∀ m : ℕ, ‖v m‖ ≤ M)
    (hvan : Tendsto (fun m ↦ ballLpSup r s (v m)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ choquardNonlocalTerm α p q (W1p.value (v m))) atTop (𝓝 0) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlow : 2 * ((N : ℝ) + α) / (N : ℝ) < p + q :=
    (div_le_div_of_nonneg_right (by nlinarith) hN_pos.le).trans_lt hsum1
  have hadm : IsAdmissibleChoquardExponents N α p q :=
    isAdmissibleChoquardExponents_iff.mpr ⟨hN, hα₀, hαN, hlow, hsum2, hp1, hp2, hq1, hq2⟩
  obtain ⟨a, b, ha, hb, hsum, hpa1, hpa2, hqb1, hqb2⟩ := exists_hls_sobolev_exponents hadm
  obtain ⟨C, _, hC⟩ := exists_choquardBilinearPairing_hls_bound hα₀ hαN ha hb hsum
  obtain ⟨_, _, hglob_pa⟩ := exists_global_sobolev_rpow_le
    (isEnergySubcritical_iff.mpr ⟨hadm.one_le_dim, hpa1, fun _ ↦ by rwa [sobolevCriticalExp_def]⟩)
  obtain ⟨_, _, hglob_qb⟩ := exists_global_sobolev_rpow_le
    (isEnergySubcritical_iff.mpr ⟨hadm.one_le_dim, hqb1, fun _ ↦ by rwa [sobolevCriticalExp_def]⟩)
  have hpow1 : Tendsto
      (fun m ↦ (eLpNorm (W1p.value (v m)) (ENNReal.ofReal (p * a)) volume).toReal ^ p)
      atTop (𝓝 0) := by
    have hc := Real.continuousAt_rpow_const 0 p (Or.inr hadm.p_pos.le)
    simpa only [Function.comp_def, Real.zero_rpow hadm.p_pos.ne'] using hc.tendsto.comp
      (tendsto_eLpNorm_zero_of_ballLpSup_zero hN hs2 hs_lt hr hbdd hvan hpa1 hpa2)
  have hpow2 : Tendsto
      (fun m ↦ (eLpNorm (W1p.value (v m)) (ENNReal.ofReal (q * b)) volume).toReal ^ q)
      atTop (𝓝 0) := by
    have hc := Real.continuousAt_rpow_const 0 q (Or.inr hadm.q_pos.le)
    simpa only [Function.comp_def, Real.zero_rpow hadm.q_pos.ne'] using hc.tendsto.comp
      (tendsto_eLpNorm_zero_of_ballLpSup_zero hN hs2 hs_lt hr hbdd hvan hqb1 hqb2)
  have hprod : Tendsto (fun m ↦
      C * (eLpNorm (W1p.value (v m)) (ENNReal.ofReal (p * a)) volume).toReal ^ p *
        (eLpNorm (W1p.value (v m)) (ENNReal.ofReal (q * b)) volume).toReal ^ q)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hpow1).mul hpow2
  refine squeeze_zero (fun m ↦ choquardNonlocalTerm_nonneg hα₀ hαN p q (W1p.value (v m)))
    (fun m ↦ ?_) hprod
  let u₀ : W1p0 volume ⊤Ω[N] 2 := ⟨v m, W1p.mem_w1p0Submodule_top (by norm_num) (v m)⟩
  obtain ⟨hmem_p, heq_p⟩ :=
    memLp_and_toReal_rpow_eq hadm.p_pos (zero_lt_one.trans ha) (hglob_pa u₀).1
  obtain ⟨hmem_q, heq_q⟩ :=
    memLp_and_toReal_rpow_eq hadm.q_pos (zero_lt_one.trans hb) (hglob_qb u₀).1
  rw [choquardNonlocalTerm_eq_bilinearPairing]
  exact (le_abs_self _).trans (((hC _ _ hmem_p hmem_q).2.2.2.2).trans_eq (by rw [heq_p, heq_q]))

/-- Specialization of `lemma3_1_nonlocal_vanishing` to $s = 2$ under
`IsAdmissibleChoquardExponents N α p q`. -/
theorem IsAdmissibleChoquardExponents.tendsto_choquardNonlocalTerm_zero {N : ℕ} {α p q r : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) (hr : 0 < r)
    {v : ℕ → ChoquardH1 N} (hbdd : ∃ M : ℝ, ∀ m : ℕ, ‖v m‖ ≤ M)
    (hvan : Tendsto (fun m ↦ ballLpSup r 2 (v m)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ choquardNonlocalTerm α p q (W1p.value (v m))) atTop (𝓝 0) := by
  rcases isAdmissibleChoquardExponents_iff.mp h with
    ⟨hN, hα₀, hαN, hsum1, hsum2, hp1, hp2, hq1, hq2⟩
  exact lemma3_1_nonlocal_vanishing hN hα₀ hαN le_rfl
    (by rw [lt_div_iff₀ h.sub_two_pos]; linarith) hr
    (by rwa [mul_comm ((N : ℝ) + α) 2]) hsum2 hp1 hp2 hq1 hq2 hbdd hvan

end NonlocalVanishing

/-! ### 4. Sharp counterexamples at $(N, \alpha, p, q) = (3, 2, 1, 3)$ -/

section CounterexamplesThreeTwoOneThree

/-- The tuple $(N, \alpha, p, q) = (3, 2, 1, 3)$ satisfies all standing positivity and sum bounds
($3 \le 3$, $0 < 2 < 3$, $0 < 1$, $0 < 3$, $2(3 + 2)/3 < 1 + 3 < 2(3 + 2)/(3 - 2)$), while failing
`IsAdmissibleChoquardExponents 3 2 1 3` because $p = 1 \le 4 / 3 = 2 \alpha / N$. -/
theorem not_isAdmissibleChoquardExponents_three_two_one_three :
    (3 : ℕ) ≤ 3 ∧ (0 : ℝ) < 2 ∧ (2 : ℝ) < (3 : ℕ) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 ∧
      2 * (((3 : ℕ) : ℝ) + 2) / ((3 : ℕ) : ℝ) < (1 : ℝ) + 3 ∧
      (1 : ℝ) + 3 < 2 * (((3 : ℕ) : ℝ) + 2) / (((3 : ℕ) : ℝ) - 2) ∧
      ¬ IsAdmissibleChoquardExponents 3 2 1 3 := by
  rw [isAdmissibleChoquardExponents_iff]
  norm_num

private lemma inv_even_pow_rpow_three_halves {L : ℝ} (hL : 0 < L) (k : ℕ) :
    ((L ^ (2 * k))⁻¹) ^ ((3 : ℝ) / 2) = (L ^ (3 * k))⁻¹ := by
  have h1 : (L ^ (2 * k))⁻¹ = ((L ^ k)⁻¹) ^ (2 : ℝ) := by
    rw [Real.rpow_two, inv_pow, ← pow_mul, mul_comm k 2]
  rw [h1, ← Real.rpow_mul (by positivity),
    show (2 : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    inv_pow, ← pow_mul, mul_comm k 3]

private lemma volume_real_ball_three {R : ℝ} (hR : 0 < R) (x : ℝ^[3]) :
    volume.real (Metric.ball x R) = R ^ 3 * volume.real (Metric.ball (0 : ℝ^[3]) 1) := by
  rw [Measure.real, volume.addHaar_ball_of_pos x hR, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le 3), Measure.real]

private lemma norm_coe_fiberDilateUniv_le_two_mul {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (u : W1p0 volume ⊤Ω[3] 2) :
    ‖(W1p0.fiberDilateUniv t ht0 u : ChoquardH1 3)‖ ≤ 2 * ‖(u : ChoquardH1 3)‖ := by
  have h1 := W1p.norm_le_norm_value_add_norm_gradient
    (W1p0.fiberDilateUniv t ht0 u : ChoquardH1 3)
  rw [W1p0.norm_value_fiberDilateUniv, W1p0.norm_gradient_fiberDilateUniv] at h1
  have hv := W1p.norm_value_le (u : ChoquardH1 3)
  have hg := W1p.norm_gradient_le (u : ChoquardH1 3)
  linarith [mul_le_mul_of_nonneg_right ht1 (norm_nonneg (W1p.gradient (u : ChoquardH1 3)))]

open scoped Pointwise in
private lemma ae_comp_smul_three {t : ℝ} (ht : 0 < t) {f₁ f₂ : ℝ^[3] → ℝ}
    (h : f₁ =ᵐ[volume] f₂) :
    (fun x : ℝ^[3] ↦ f₁ (t • x)) =ᵐ[volume] fun x : ℝ^[3] ↦ f₂ (t • x) := by
  rw [EventuallyEq, ae_iff] at h ⊢
  have hpre : {x : ℝ^[3] | f₁ (t • x) ≠ f₂ (t • x)} = t⁻¹ • {y : ℝ^[3] | f₁ y ≠ f₂ y} := by
    ext x; simp [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ht.ne')]
  rw [hpre, Measure.addHaar_smul volume, h, mul_zero]

private lemma integrable_prod_three_two_one_three_of_cont_cs {g : ℝ^[3] → ℝ}
    (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) :
    Integrable (fun z : ℝ^[3] × ℝ^[3] ↦
      choquardRieszKernel 3 2 (z.1 - z.2) * |g z.2| ^ (1 : ℝ) * |g z.1| ^ (3 : ℝ))
      (volume.prod volume) := by
  obtain ⟨_, _, hC_hls⟩ := exists_choquardBilinearPairing_hls_bound (N := 3) (α := 2)
    (a := 6 / 5) (b := 6 / 5) two_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcs_rpow : ∀ {r : ℝ}, 0 < r → HasCompactSupport (fun x ↦ |g x| ^ r) := fun {r} hr ↦
    hg_cs.mono fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢
      exact fun hg0 ↦ hx (by rw [hg0, abs_zero, Real.zero_rpow hr.ne'])
  exact (hC_hls _ _
    (((continuous_abs.comp hg_cont).rpow_const fun _ ↦ Or.inr zero_le_one)
      |>.memLp_of_hasCompactSupport (hcs_rpow one_pos))
    (((continuous_abs.comp hg_cont).rpow_const fun _ ↦ Or.inr (by norm_num))
      |>.memLp_of_hasCompactSupport (hcs_rpow (by norm_num)))).1

private lemma nonlocal_lower_bound_two_scale (φ : ContDiffBump (0 : ℝ^[3]))
    (hφ_in : φ.rIn = 1) {L : ℝ} (hL1 : 1 ≤ L) :
    let ν : ℝ := (L ^ (2 * 1))⁻¹
    let μ : ℝ := (L ^ (2 * 10))⁻¹
    let g : ℝ^[3] → ℝ := fun x ↦
      μ ^ ((3 : ℝ) / 2) * φ (μ • x) + ν ^ ((3 : ℝ) / 2) * φ (ν • x)
    let V₁ : ℝ := volume.real (Metric.ball (0 : ℝ^[3]) 1)
    V₁ * V₁ * (rieszNormConst 3 2 / 2) * L ^ 7 ≤ choquardNonlocalTerm 2 1 3 g := by
  intro ν μ g V₁
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hν_pos : 0 < ν := by dsimp only [ν]; positivity
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hφ_cont : Continuous (φ : ℝ^[3] → ℝ) := (φ.contDiff (n := 1)).continuous
  have hg_cont : Continuous g :=
    (continuous_const.mul (hφ_cont.comp (continuous_id.const_smul μ))).add
      (continuous_const.mul (hφ_cont.comp (continuous_id.const_smul ν)))
  have hg_cs : HasCompactSupport g :=
    (φ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero μ hμ_pos.ne')).mul_left.add
      (φ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero ν hν_pos.ne')).mul_left
  have hg_nn : ∀ x : ℝ^[3], 0 ≤ g x := fun _ ↦
    add_nonneg (mul_nonneg (Real.rpow_nonneg hμ_pos.le _) φ.nonneg)
      (mul_nonneg (Real.rpow_nonneg hν_pos.le _) φ.nonneg)
  have hint_g := integrable_prod_three_two_one_three_of_cont_cs hg_cont hg_cs
  rw [choquardNonlocalTerm_eq_bilinearPairing, choquardBilinearPairing_eq_integral_prod hint_g]
  let T : Set (ℝ^[3] × ℝ^[3]) :=
    (Metric.ball 0 (L ^ 2) ×ˢ Metric.ball 0 (L ^ 20)) \ {z : ℝ^[3] × ℝ^[3] | z.1 = z.2}
  have hdiag_meas : MeasurableSet {z : ℝ^[3] × ℝ^[3] | z.1 = z.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hdiag_null : (volume.prod volume) {z : ℝ^[3] × ℝ^[3] | z.1 = z.2} = 0 := by
    rw [Measure.prod_apply hdiag_meas]
    have hsing : ∀ x : ℝ^[3], Prod.mk x ⁻¹' {z : ℝ^[3] × ℝ^[3] | z.1 = z.2} = {x} :=
      fun x ↦ by ext y; simp [eq_comm]
    simp [hsing]
  have hT_vol : (volume.prod volume) T =
      volume (Metric.ball (0 : ℝ^[3]) (L ^ 2)) * volume (Metric.ball (0 : ℝ^[3]) (L ^ 20)) :=
    (measure_sdiff_null hdiag_null).trans (Measure.prod_prod _ _)
  have hT_fin : (volume.prod volume) T < ∞ :=
    hT_vol ▸ ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
  have hT_real : (volume.prod volume).real T = (L ^ 6 * V₁) * (L ^ 60 * V₁) := by
    rw [Measure.real, hT_vol, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
      volume_real_ball_three (pow_pos hL0 2) 0, volume_real_ball_three (pow_pos hL0 20) 0]
    dsimp only [V₁]; ring
  let δ : ℝ := (rieszNormConst 3 2 / 2) * (L ^ 20)⁻¹ * (L ^ 30)⁻¹ * (L ^ 9)⁻¹
  have hF_lb : ∀ z ∈ T,
      δ ≤ choquardRieszKernel 3 2 (z.1 - z.2) * |g z.2| ^ (1 : ℝ) * |g z.1| ^ (3 : ℝ) := by
    intro z ⟨⟨hz1, hz2⟩, hne⟩
    have hdist_pos : 0 < ‖z.1 - z.2‖ := norm_sub_pos_iff.mpr hne
    have hz1_norm : ‖z.1‖ < L ^ 2 := mem_ball_zero_iff.mp hz1
    have hz2_norm : ‖z.2‖ < L ^ 20 := mem_ball_zero_iff.mp hz2
    have hdist_le : ‖z.1 - z.2‖ ≤ 2 * L ^ 20 := by
      linarith [pow_le_pow_right₀ hL1 (by norm_num : 2 ≤ 20), norm_sub_le z.1 z.2]
    have hk_lb : (rieszNormConst 3 2 / 2) * (L ^ 20)⁻¹ ≤ choquardRieszKernel 3 2 (z.1 - z.2) := by
      rw [choquardRieszKernel_def, show (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      calc (rieszNormConst 3 2 / 2) * (L ^ 20)⁻¹
          = rieszNormConst 3 2 * (2 * L ^ 20)⁻¹ := by field_simp [hL0.ne']
        _ ≤ rieszNormConst 3 2 * ‖z.1 - z.2‖⁻¹ := mul_le_mul_of_nonneg_left
              (inv_anti₀ hdist_pos hdist_le) (rieszNormConst_nonneg two_pos (by norm_num))
    have hy_lb : (L ^ 30)⁻¹ ≤ |g z.2| ^ (1 : ℝ) := by
      rw [Real.rpow_one, abs_of_nonneg (hg_nn z.2)]
      have hφ_eq : φ (μ • z.2) = 1 := φ.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, hφ_in, norm_smul, Real.norm_of_nonneg hμ_pos.le]
        exact (mul_le_mul_of_nonneg_left hz2_norm.le (by positivity)).trans_eq
          (inv_mul_cancel₀ (pow_ne_zero 20 hL0.ne')))
      have h2_nn : 0 ≤ ν ^ ((3 : ℝ) / 2) * φ (ν • z.2) :=
        mul_nonneg (Real.rpow_nonneg hν_pos.le _) φ.nonneg
      dsimp only [g]; rw [hφ_eq, mul_one, inv_even_pow_rpow_three_halves hL0 10]; linarith
    have hx_lb : (L ^ 9)⁻¹ ≤ |g z.1| ^ (3 : ℝ) := by
      have hφ_eq : φ (ν • z.1) = 1 := φ.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, hφ_in, norm_smul, Real.norm_of_nonneg hν_pos.le]
        exact (mul_le_mul_of_nonneg_left hz1_norm.le (by positivity)).trans_eq
          (inv_mul_cancel₀ (pow_ne_zero 2 hL0.ne')))
      have h1_nn : 0 ≤ μ ^ ((3 : ℝ) / 2) * φ (μ • z.1) :=
        mul_nonneg (Real.rpow_nonneg hμ_pos.le _) φ.nonneg
      have hgx : (L ^ 3)⁻¹ ≤ |g z.1| := by
        rw [abs_of_nonneg (hg_nn z.1)]; dsimp only [g]
        rw [hφ_eq, mul_one, inv_even_pow_rpow_three_halves hL0 1]; linarith
      calc (L ^ 9)⁻¹ = ((L ^ 3)⁻¹) ^ (3 : ℕ) := by rw [inv_pow, ← pow_mul]
        _ = ((L ^ 3)⁻¹) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
        _ ≤ |g z.1| ^ (3 : ℝ) := Real.rpow_le_rpow (by positivity) hgx (by norm_num)
    exact mul_le_mul (mul_le_mul hk_lb hy_lb (by positivity)
      (choquardRieszKernel_nonneg two_pos (by norm_num) _)) hx_lb (by positivity)
      (mul_nonneg (choquardRieszKernel_nonneg two_pos (by norm_num) _)
        (Real.rpow_nonneg (abs_nonneg _) _))
  calc V₁ * V₁ * (rieszNormConst 3 2 / 2) * L ^ 7
      = ∫ _ in T, δ ∂(volume.prod volume) := by
        rw [setIntegral_const, smul_eq_mul, hT_real]; dsimp only [δ]; field_simp [hL0.ne']
    _ ≤ ∫ z in T, choquardRieszKernel 3 2 (z.1 - z.2) *
          |g z.2| ^ (1 : ℝ) * |g z.1| ^ (3 : ℝ) ∂(volume.prod volume) :=
        setIntegral_mono_on (integrableOn_const hT_fin.ne) hint_g.integrableOn
          ((measurableSet_ball.prod measurableSet_ball).diff hdiag_meas) hF_lb
    _ ≤ ∫ z : ℝ^[3] × ℝ^[3], choquardRieszKernel 3 2 (z.1 - z.2) *
          |g z.2| ^ (1 : ℝ) * |g z.1| ^ (3 : ℝ) ∂(volume.prod volume) :=
        setIntegral_le_integral hint_g (.of_forall fun _ ↦
          mul_nonneg (mul_nonneg (choquardRieszKernel_nonneg two_pos (by norm_num) _)
            (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _))

private lemma exists_two_scale_bump_seq_three :
    ∃ (v : ℕ → ChoquardH1 3) (M c₀ : ℝ), 0 ≤ M ∧ 0 < c₀ ∧
      (∀ m : ℕ, ‖v m‖ ≤ M) ∧
      Tendsto (fun m ↦ ballLpSup 1 2 (v m)) atTop (𝓝 0) ∧
      (∀ m : ℕ, Integrable (fun z : ℝ^[3] × ℝ^[3] ↦
        choquardRieszKernel 3 2 (z.1 - z.2) *
          |W1p.value (v m) z.2| ^ (1 : ℝ) * |W1p.value (v m) z.1| ^ (3 : ℝ))
        (volume.prod volume)) ∧
      (∀ m : ℕ, c₀ * ((m : ℝ) + 1) ^ 7 ≤ choquardNonlocalTerm 2 1 3 (W1p.value (v m))) := by
  let φ : ContDiffBump (0 : ℝ^[3]) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨u_base, hu_val, _, _, _⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := volume) (p := 2)
      (φ.contDiff (n := 1)) φ.hasCompactSupport
  let u₀ : W1p0 volume ⊤Ω[3] 2 := ⟨u_base, W1p.mem_w1p0Submodule_top (by norm_num) u_base⟩
  let ν : ℕ → ℝ := fun m ↦ (((m : ℝ) + 1) ^ (2 * 1))⁻¹
  let μ : ℕ → ℝ := fun m ↦ (((m : ℝ) + 1) ^ (2 * 10))⁻¹
  have hν_pos : ∀ m : ℕ, 0 < ν m := fun _ ↦ by dsimp only [ν]; positivity
  have hμ_pos : ∀ m : ℕ, 0 < μ m := fun _ ↦ by dsimp only [μ]; positivity
  let v : ℕ → ChoquardH1 3 := fun m ↦
    ((W1p0.fiberDilateUniv (μ m) (hμ_pos m) u₀ +
      W1p0.fiberDilateUniv (ν m) (hν_pos m) u₀ : W1p0 volume ⊤Ω[3] 2) : ChoquardH1 3)
  let g : ℕ → ℝ^[3] → ℝ := fun m x ↦
    μ m ^ ((3 : ℝ) / 2) * φ (μ m • x) + ν m ^ ((3 : ℝ) / 2) * φ (ν m • x)
  have hvg_ae : ∀ m : ℕ, (W1p.value (v m) : ℝ^[3] → ℝ) =ᵐ[volume] g m := by
    intro m
    let A := (W1p0.fiberDilateUniv (μ m) (hμ_pos m) u₀ : ChoquardH1 3)
    let C := (W1p0.fiberDilateUniv (ν m) (hν_pos m) u₀ : ChoquardH1 3)
    have hadd : (W1p.value (v m) : ℝ^[3] → ℝ) =ᵐ[volume] W1p.value A + W1p.value C := by
      simpa only [v, Submodule.coe_add, Opens.coe_top, Measure.restrict_univ] using
        W1p.value_add_ae A C
    filter_upwards [hadd, W1p0.value_fiberDilateUniv_ae (μ m) (hμ_pos m) u₀,
      W1p0.value_fiberDilateUniv_ae (ν m) (hν_pos m) u₀,
      ae_comp_smul_three (hμ_pos m) hu_val, ae_comp_smul_three (hν_pos m) hu_val]
      with x hx ha hc hφμ hφν
    dsimp only [Pi.add_apply, g] at hx hφμ hφν ⊢
    rw [hx, ha, hc, hφμ, hφν]; norm_num
  have hφ_cont : Continuous (φ : ℝ^[3] → ℝ) := (φ.contDiff (n := 1)).continuous
  have hg_cont : ∀ m : ℕ, Continuous (g m) := fun m ↦
    (continuous_const.mul (hφ_cont.comp (continuous_id.const_smul (μ m)))).add
      (continuous_const.mul (hφ_cont.comp (continuous_id.const_smul (ν m))))
  have hg_cs : ∀ m : ℕ, HasCompactSupport (g m) := fun m ↦
    (φ.hasCompactSupport.comp_homeomorph
      (Homeomorph.smulOfNeZero (μ m) (hμ_pos m).ne')).mul_left.add
      (φ.hasCompactSupport.comp_homeomorph
        (Homeomorph.smulOfNeZero (ν m) (hν_pos m).ne')).mul_left
  have hg_nn : ∀ (m : ℕ) (x : ℝ^[3]), 0 ≤ g m x := fun m _ ↦
    add_nonneg (mul_nonneg (Real.rpow_nonneg (hμ_pos m).le _) φ.nonneg)
      (mul_nonneg (Real.rpow_nonneg (hν_pos m).le _) φ.nonneg)
  let V₁ : ℝ := volume.real (Metric.ball (0 : ℝ^[3]) 1)
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : ℝ^[3]) one_pos).ne' measure_ball_lt_top.ne
  have hk_pos : 0 < rieszNormConst 3 2 := rieszNormConst_pos two_pos (by norm_num)
  refine ⟨v, 4 * ‖u_base‖, V₁ * V₁ * (rieszNormConst 3 2 / 2), by positivity, by positivity,
    ?_, ?_, ?_, ?_⟩
  · intro m
    have hA := norm_coe_fiberDilateUniv_le_two_mul (hμ_pos m)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))) u₀
    have hC := norm_coe_fiberDilateUniv_le_two_mul (hν_pos m)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))) u₀
    have htri : ‖v m‖ ≤ ‖(W1p0.fiberDilateUniv (μ m) (hμ_pos m) u₀ : ChoquardH1 3)‖ +
        ‖(W1p0.fiberDilateUniv (ν m) (hν_pos m) u₀ : ChoquardH1 3)‖ := by
      simpa only [v, Submodule.coe_add] using
        norm_add_le (W1p0.fiberDilateUniv (μ m) (hμ_pos m) u₀ : ChoquardH1 3)
          (W1p0.fiberDilateUniv (ν m) (hν_pos m) u₀ : ChoquardH1 3)
    have hu₀_norm : ‖(u₀ : ChoquardH1 3)‖ = ‖u_base‖ := rfl
    linarith
  · rw [tendsto_ballLpSup_zero_iff le_rfl le_rfl (by norm_num) 1 v]
    have hdecay : Tendsto (fun m : ℕ ↦ V₁ * (4 * (((m : ℝ) + 1) ^ 6)⁻¹)) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop (by norm_num : 6 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1))
    intro ε hε
    refine (hdecay.eventually (Iio_mem_nhds hε)).mono fun m hm z ↦ ?_
    let L : ℝ := (m : ℝ) + 1
    have hL1 : 1 ≤ L := by dsimp only [L]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hL0 : 0 < L := zero_lt_one.trans_le hL1
    have hg_ub : ∀ x : ℝ^[3], g m x ≤ 2 * (L ^ 3)⁻¹ := fun x ↦ by
      have hpow_le : (L ^ 30)⁻¹ ≤ (L ^ 3)⁻¹ :=
        inv_anti₀ (pow_pos hL0 3) (pow_le_pow_right₀ hL1 (by norm_num))
      dsimp only [g]
      rw [inv_even_pow_rpow_three_halves hL0 10, inv_even_pow_rpow_three_halves hL0 1]
      nlinarith [φ.le_one (x := μ m • x), φ.le_one (x := ν m • x),
        inv_nonneg.mpr (pow_nonneg hL0.le 30), inv_nonneg.mpr (pow_nonneg hL0.le 3)]
    have hsq_eq : (fun x : ℝ^[3] ↦ |W1p.value (v m) x| ^ (2 : ℝ)) =
        fun x ↦ (W1p.value (v m) x) ^ 2 := by funext x; rw [Real.rpow_two, sq_abs]
    rw [hsq_eq]
    refine (integral_mono_ae (W1p.memLp_value (v m)).integrable_sq.integrableOn
      (integrableOn_const (C := (2 * (L ^ 3)⁻¹) ^ 2) measure_ball_lt_top.ne) ?_).trans
      (hm.le.trans' ?_)
    · filter_upwards [ae_restrict_of_ae (hvg_ae m)] with x hx
      exact hx ▸ (sq_le_sq₀ (hg_nn m x) (by positivity)).mpr (hg_ub x)
    · rw [setIntegral_const, smul_eq_mul, volume.addHaar_real_ball_center z 1]
      exact le_of_eq (by change V₁ * (2 * (L ^ 3)⁻¹) ^ 2 = V₁ * (4 * (L ^ 6)⁻¹); ring_nf)
  · intro m
    refine (integrable_prod_three_two_one_three_of_cont_cs (hg_cont m) (hg_cs m)).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (hvg_ae m).symm,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp (hvg_ae m).symm] with z hz1 hz2
    dsimp only [Function.comp_def] at hz1 hz2 ⊢; rw [hz1, hz2]
  · intro m
    rw [choquardNonlocalTerm_congr_ae 2 1 3 (hvg_ae m)]
    exact nonlocal_lower_bound_two_scale φ rfl
      (show 1 ≤ (m : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- **Counterexample to nonlocal Choquard vanishing without individual exponent bounds.**
At $(N, \alpha, p, q) = (3, 2, 1, 3)$, there exists a bounded sequence
$v_m \in H^1(\mathbb{R}^3)$ with $\text{ballLpSup } 1\, 2\, (v_m) \to 0$ and `(volume.prod volume)`
integrable Choquard integrands such that `choquardNonlocalTerm 2 1 3 (W1p.value (v m))` does not
converge to $0$. -/
theorem exists_counterexample_lemma3_1 :
    ∃ v : ℕ → ChoquardH1 3,
      (∃ M : ℝ, ∀ m : ℕ, ‖v m‖ ≤ M) ∧
      Tendsto (fun m ↦ ballLpSup 1 2 (v m)) atTop (𝓝 0) ∧
      (∀ m : ℕ, Integrable (fun z : ℝ^[3] × ℝ^[3] ↦
        choquardRieszKernel 3 2 (z.1 - z.2) *
          |W1p.value (v m) z.2| ^ (1 : ℝ) * |W1p.value (v m) z.1| ^ (3 : ℝ))
        (volume.prod volume)) ∧
      ¬ Tendsto (fun m ↦ choquardNonlocalTerm 2 1 3 (W1p.value (v m))) atTop (𝓝 0) := by
  obtain ⟨v, M, c₀, _, hc₀, hbdd, hvan, hint, hlb⟩ := exists_two_scale_bump_seq_three
  refine ⟨v, ⟨M, hbdd⟩, hvan, hint, fun htend ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hc₀))
  have h1 : 1 ≤ ((N₀ : ℝ) + 1) ^ 7 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N₀])
  exact not_lt_of_ge (by nlinarith [hlb N₀] : c₀ ≤ choquardNonlocalTerm 2 1 3 (W1p.value (v N₀)))
    (hN₀ N₀ le_rfl)

/-- **Collapse of the Choquard minimization infimum at $(N, \alpha, p, q) = (3, 2, 1, 3)$.**
When $p = 1 \le 2 \alpha / N = 4 / 3$, the unit-constraint infimum `choquardMinValue 3 2 1 3`
equals $0$. -/
theorem choquardMinValue_three_two_one_three_eq_zero :
    choquardMinValue 3 2 1 3 = 0 := by
  obtain ⟨v, M, c₀, hM0, hc₀, hbdd, _, _, hlb⟩ := exists_two_scale_bump_seq_three
  let I : ℕ → ℝ := fun m ↦ choquardNonlocalTerm 2 1 3 (W1p.value (v m))
  have hI_pos : ∀ m : ℕ, 0 < I m := fun m ↦
    (by positivity : 0 < c₀ * ((m : ℝ) + 1) ^ 7).trans_le (hlb m)
  let lam : ℕ → ℝ := fun m ↦ (I m) ^ (-(1 / (4 : ℝ)))
  have hlam_pos : ∀ m : ℕ, 0 < lam m := fun m ↦ Real.rpow_pos_of_pos (hI_pos m) _
  let w : ℕ → ChoquardH1 3 := fun m ↦ lam m • v m
  have hw_mem : ∀ m : ℕ, w m ∈ choquardMinSet 3 2 1 3 := fun m ↦ by
    rw [mem_choquardMinSet_iff, choquardNonlocalTerm_value_smul 2 one_pos (by norm_num) (lam m),
      abs_of_pos (hlam_pos m)]
    dsimp only [lam, I]
    rw [show (1 : ℝ) + 3 = 4 by norm_num, ← Real.rpow_mul (hI_pos m).le,
      show -(1 / (4 : ℝ)) * 4 = -1 by ring, Real.rpow_neg_one, inv_mul_cancel₀ (hI_pos m).ne']
  have hmin_nn : 0 ≤ choquardMinValue 3 2 1 3 := by
    rw [choquardMinValue_def]
    refine le_csInf ⟨choquardH1NormSq (w 0), ⟨w 0, hw_mem 0, rfl⟩⟩ ?_
    rintro _ ⟨u, _, rfl⟩; exact choquardH1NormSq_nonneg u
  have hub_tend : Tendsto (fun m : ℕ ↦ (c₀ * ((m : ℝ) + 1) ^ 7) ^ (-(1 / (2 : ℝ))) * M ^ 2)
      atTop (𝓝 0) := by
    have hpow7 := (tendsto_pow_atTop (by norm_num : 7 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (Tendsto.const_mul_atTop hc₀ hpow7)
    simpa using h2.mul_const (M ^ 2)
  refine le_antisymm (ge_of_tendsto' hub_tend fun m ↦ ?_) hmin_nn
  have hle := choquardMinValue_le_of_mem (hw_mem m)
  rw [choquardH1NormSq_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (hlam_pos m),
    mul_pow] at hle
  have hlam_sq : (lam m) ^ 2 ≤ (c₀ * ((m : ℝ) + 1) ^ 7) ^ (-(1 / (2 : ℝ))) := by
    have hsq_eq : (lam m) ^ 2 = (I m) ^ (-(1 / (2 : ℝ))) := by
      dsimp only [lam]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hI_pos m).le]
      congr 1; push_cast; ring
    rw [hsq_eq, Real.rpow_neg (hI_pos m).le, Real.rpow_neg (by positivity)]
    have hbase_pos : 0 < c₀ * ((m : ℝ) + 1) ^ 7 := by positivity
    exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos _)
      (Real.rpow_le_rpow hbase_pos.le (hlb m) (by norm_num))
  exact hle.trans (mul_le_mul hlam_sq ((sq_le_sq₀ (norm_nonneg _) hM0).mpr (hbdd m))
    (sq_nonneg _) (by positivity))

/-- **Non-attainment of `choquardMinValue 3 2 1 3`.**
No $w \in \text{choquardMinSet } 3\, 2\, 1\, 3$ achieves `choquardMinValue 3 2 1 3`. -/
theorem not_exists_minimizer_three_two_one_three :
    ¬ ∃ w ∈ choquardMinSet 3 2 1 3, choquardH1NormSq w = choquardMinValue 3 2 1 3 := by
  rintro ⟨w, hw_mem, hw_eq⟩
  rw [choquardMinValue_three_two_one_three_eq_zero, choquardH1NormSq_eq_zero_iff] at hw_eq
  subst hw_eq
  have hzero_ae : (W1p.value (0 : ChoquardH1 3) : ℝ^[3] → ℝ) =ᵐ[volume] 0 := by
    rw [W1p.value_zero]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[3] : Set ℝ^[3]))
  have h1 := mem_choquardMinSet_iff.mp hw_mem
  rw [choquardNonlocalTerm_congr_ae 2 1 3 hzero_ae, choquardNonlocalTerm_zero] at h1
  exact zero_ne_one h1

private lemma exists_pos_slice_in_unit_ball {g : ℝ^[3] → ℝ} (hg_meas : Measurable g)
    (hg_pos : ∀ᵐ x : ℝ^[3], 0 < g x) :
    ∃ (c₀ : ℝ) (S : Set ℝ^[3]), 0 < c₀ ∧ MeasurableSet S ∧ S ⊆ Metric.ball 0 1 ∧
      (∀ y ∈ S, c₀ ≤ g y) ∧ 0 < volume S ∧ volume S < ∞ := by
  let Sseq : ℕ → Set ℝ^[3] := fun k ↦ Metric.ball (0 : ℝ^[3]) 1 ∩ {y | ((k : ℝ) + 1)⁻¹ ≤ g y}
  have hcov : Metric.ball (0 : ℝ^[3]) 1 ∩ {y | 0 < g y} ⊆ ⋃ k : ℕ, Sseq k := by
    rintro y ⟨hy_ball, hy_pos⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (g y)⁻¹
    exact mem_iUnion.mpr ⟨k, hy_ball,
      (inv_le_comm₀ hy_pos (by positivity)).mp (by linarith : (g y)⁻¹ ≤ (k : ℝ) + 1)⟩
  have hpos_inter : 0 < volume (Metric.ball (0 : ℝ^[3]) 1 ∩ {y | 0 < g y}) := by
    have hnull : volume (Metric.ball (0 : ℝ^[3]) 1 \ {y | 0 < g y}) = 0 :=
      measure_mono_null (sdiff_subset_compl (Metric.ball (0 : ℝ^[3]) 1) {y | 0 < g y})
        (ae_iff.mp hg_pos)
    have hunion : Metric.ball (0 : ℝ^[3]) 1 =
        (Metric.ball (0 : ℝ^[3]) 1 ∩ {y | 0 < g y}) ∪
          (Metric.ball (0 : ℝ^[3]) 1 \ {y | 0 < g y}) := (inter_union_sdiff _ _).symm
    have hle : volume (Metric.ball (0 : ℝ^[3]) 1) ≤
        volume (Metric.ball (0 : ℝ^[3]) 1 ∩ {y | 0 < g y}) := by
      calc volume (Metric.ball (0 : ℝ^[3]) 1)
          ≤ volume (Metric.ball (0 : ℝ^[3]) 1 ∩ {y | 0 < g y}) +
              volume (Metric.ball (0 : ℝ^[3]) 1 \ {y | 0 < g y}) := by
            nth_rw 1 [hunion]; exact measure_union_le _ _
        _ = volume (Metric.ball (0 : ℝ^[3]) 1 ∩ {y | 0 < g y}) := by rw [hnull, add_zero]
    exact (measure_ball_pos volume (0 : ℝ^[3]) one_pos).trans_le hle
  have hex : ∃ k : ℕ, volume (Sseq k) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hpos_inter.ne' (measure_mono_null hcov (measure_iUnion_null_iff.mpr hall))
  obtain ⟨k, hk⟩ := hex
  exact ⟨((k : ℝ) + 1)⁻¹, Sseq k, by positivity,
    measurableSet_ball.inter (measurableSet_Ici.preimage hg_meas), inter_subset_left,
    fun _ hy ↦ hy.2, pos_iff_ne_zero.mpr hk,
    (measure_mono inter_subset_left).trans_lt measure_ball_lt_top⟩

private lemma ae_nonlinearity_lb_of_pos_sol {u : ChoquardH1 3}
    (hu_pos : ∀ᵐ x : ℝ^[3], 0 < W1p.value u x)
    (hae_conv : ∀ᵐ x : ℝ^[3], W1p.value u x ≠ 0 →
      Integrable (fun y ↦ choquardRieszKernel 3 2 (x - y) * |W1p.value u y| ^ (1 : ℝ)) volume ∧
      Integrable (fun y ↦ choquardRieszKernel 3 2 (x - y) * |W1p.value u y| ^ (3 : ℝ)) volume) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ x : ℝ^[3], 2 ≤ ‖x‖ →
      κ * ‖x‖⁻¹ ≤ choquardNonlinearity 2 1 3 (W1p.value u) x := by
  have hu_meas := (W1p.memLp_value u).aestronglyMeasurable
  let g : ℝ^[3] → ℝ := hu_meas.aemeasurable.mk (W1p.value u)
  have hug : (W1p.value u : ℝ^[3] → ℝ) =ᵐ[volume] g := hu_meas.aemeasurable.ae_eq_mk
  have hg_pos : ∀ᵐ x : ℝ^[3], 0 < g x := by
    filter_upwards [hu_pos, hug] with x hx hxeq; rwa [← hxeq]
  obtain ⟨c₀, S, hc₀, hS_meas, hS_ball, hS_lb, hS_pos, hS_fin⟩ :=
    exists_pos_slice_in_unit_ball hu_meas.aemeasurable.measurable_mk hg_pos
  let κ : ℝ := volume.real S * rieszNormConst 3 2 * c₀ ^ (3 : ℝ) / 2
  have hκ_pos : 0 < κ := by
    have hvol : 0 < volume.real S := ENNReal.toReal_pos hS_pos.ne' hS_fin.ne
    have hk : 0 < rieszNormConst 3 2 := rieszNormConst_pos two_pos (by norm_num)
    have hc3 : 0 < c₀ ^ (3 : ℝ) := Real.rpow_pos_of_pos hc₀ _
    positivity
  refine ⟨κ, hκ_pos, ?_⟩
  filter_upwards [hu_pos, hae_conv] with x hux hconv hx_norm
  have hx_pos : 0 < ‖x‖ := by linarith
  have hpow3_ae : (fun y ↦ |W1p.value u y| ^ (3 : ℝ)) =ᵐ[volume] fun y ↦ |g y| ^ (3 : ℝ) :=
    hug.mono fun _ hy ↦ by dsimp only; rw [hy]
  have hint_g3 : Integrable (fun y ↦ choquardRieszKernel 3 2 (x - y) * |g y| ^ (3 : ℝ)) volume :=
    ((hconv hux.ne').2).congr (hug.mono fun _ hy ↦ by dsimp only; rw [hy])
  have hconv_lb : κ * ‖x‖⁻¹ ≤ choquardRieszConv 2 (fun y ↦ |W1p.value u y| ^ (3 : ℝ)) x := by
    rw [choquardRieszConv_congr_ae 2 hpow3_ae x, choquardRieszConv_def]
    have hpt : ∀ y ∈ S, rieszNormConst 3 2 * (2 * ‖x‖)⁻¹ * c₀ ^ (3 : ℝ) ≤
        choquardRieszKernel 3 2 (x - y) * |g y| ^ (3 : ℝ) := fun y hy ↦ by
      have hy_norm : ‖y‖ < 1 := mem_ball_zero_iff.mp (hS_ball hy)
      have hxy_pos : 0 < ‖x - y‖ :=
        zero_lt_one.trans ((by linarith : 1 < ‖x‖ - ‖y‖).trans_le (norm_sub_norm_le x y))
      have hk_le : rieszNormConst 3 2 * (2 * ‖x‖)⁻¹ ≤ choquardRieszKernel 3 2 (x - y) := by
        rw [choquardRieszKernel_def, show (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hxy_pos (by linarith [norm_sub_le x y]))
          (rieszNormConst_nonneg two_pos (by norm_num))
      exact mul_le_mul hk_le
        (Real.rpow_le_rpow hc₀.le ((hS_lb y hy).trans (le_abs_self _)) (by norm_num))
        (by positivity) (choquardRieszKernel_nonneg two_pos (by norm_num) _)
    calc κ * ‖x‖⁻¹
        = ∫ _ in S, rieszNormConst 3 2 * (2 * ‖x‖)⁻¹ * c₀ ^ (3 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul]; dsimp only [κ]; field_simp [hx_pos.ne']
      _ ≤ ∫ y in S, choquardRieszKernel 3 2 (x - y) * |g y| ^ (3 : ℝ) :=
          setIntegral_mono_on (integrableOn_const hS_fin.ne) hint_g3.integrableOn hS_meas hpt
      _ ≤ ∫ y, choquardRieszKernel 3 2 (x - y) * |g y| ^ (3 : ℝ) :=
          setIntegral_le_integral hint_g3 (.of_forall fun _ ↦
            mul_nonneg (choquardRieszKernel_nonneg two_pos (by norm_num) _)
              (Real.rpow_nonneg (abs_nonneg _) _))
  rw [choquardNonlinearity_def]
  have hterm1_nn : 0 ≤ 3 * choquardRieszConv 2 (fun y ↦ |W1p.value u y| ^ (1 : ℝ)) x *
      |W1p.value u x| ^ ((3 : ℝ) - 2) * W1p.value u x := by
    have hc1 := choquardRieszConv_nonneg two_pos (by norm_num)
      (.of_forall fun y ↦ Real.rpow_nonneg (abs_nonneg (W1p.value u y)) (1 : ℝ)) x
    have hr1 : 0 ≤ |W1p.value u x| ^ ((3 : ℝ) - 2) := Real.rpow_nonneg (abs_nonneg _) _
    have hu_nn : 0 ≤ W1p.value u x := hux.le
    positivity
  have hterm2_eq : 1 * choquardRieszConv 2 (fun y ↦ |W1p.value u y| ^ (3 : ℝ)) x *
      |W1p.value u x| ^ ((1 : ℝ) - 2) * W1p.value u x =
      choquardRieszConv 2 (fun y ↦ |W1p.value u y| ^ (3 : ℝ)) x := by
    rw [one_mul, mul_assoc, abs_of_pos hux, show (1 : ℝ) - 2 = -1 by norm_num,
      Real.rpow_neg_one, inv_mul_cancel₀ hux.ne', mul_one]
  rw [hterm2_eq]
  exact le_add_of_nonneg_of_le hterm1_nn hconv_lb

private lemma integral_le_mul_integral_add_ball_of_zero_outside {R a b : ℝ} (ha : 0 ≤ a)
    {F Q : ℝ^[3] → ℝ} (hF : Integrable F volume) (hQ : Integrable Q volume)
    (hQ_nn : ∀ x : ℝ^[3], 0 ≤ Q x) (h0 : ∀ x ∉ Metric.ball (0 : ℝ^[3]) R, F x = 0)
    (hpt : ∀ x ∈ Metric.ball (0 : ℝ^[3]) R, F x ≤ a * Q x + b) :
    (∫ x, F x) ≤ a * (∫ x, Q x) + volume.real (Metric.ball (0 : ℝ^[3]) R) * b := by
  let B : Set ℝ^[3] := Metric.ball (0 : ℝ^[3]) R
  have hset : (∫ x, F x) = ∫ x in B, F x := by
    rw [← integral_indicator (s := B) measurableSet_ball]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, h0 x hx]
  have hdom : IntegrableOn (fun x ↦ a * Q x + b) B volume :=
    (hQ.integrableOn.const_mul a).add (integrableOn_const measure_ball_lt_top.ne)
  have hmono := setIntegral_mono_on hF.integrableOn hdom measurableSet_ball hpt
  rw [integral_add (hQ.integrableOn.const_mul a) (integrableOn_const measure_ball_lt_top.ne),
    integral_const_mul, setIntegral_const, smul_eq_mul] at hmono
  have hQ_le : a * (∫ x in B, Q x) ≤ a * (∫ x, Q x) :=
    mul_le_mul_of_nonneg_left (setIntegral_le_integral hQ (.of_forall hQ_nn)) ha
  rw [hset]; change (∫ x in B, F x) ≤ a * (∫ x, Q x) + volume.real B * b; linarith

private lemma exists_shifted_outer_cutoff :
    ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∃ (x₀ : ℝ^[3]) (φR : ℝ^[3] → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φR ∧ ContDiff ℝ 1 φR ∧ HasCompactSupport φR ∧
        (∀ x : ℝ^[3], 0 ≤ φR x) ∧ (∀ x : ℝ^[3], φR x ≤ 1) ∧
        (∀ x : ℝ^[3], ‖x‖ ≤ 2 → φR x = 0) ∧
        (∀ x : ℝ^[3], 6 * R < ‖x‖ → φR =ᶠ[𝓝 x] 0) ∧
        (∀ x ∈ Metric.ball (R • x₀) R, φR x = 1 ∧ 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 5 * R) ∧
        (∀ x : ℝ^[3], ‖∇ φR x‖ ≤ R⁻¹ * Cψ) := by
  let x₀ : ℝ^[3] := PiLp.single 2 (0 : Fin 3) (4 : ℝ)
  have hx₀_norm : ‖x₀‖ = 4 := by rw [PiLp.norm_single]; norm_num
  let ψ : ContDiffBump (0 : ℝ^[3]) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨Cψ, hCψ_nn, hCψ⟩ := (((ψ.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      (ψ.hasCompactSupport.fderiv ℝ).norm) |> fun ⟨C, hC⟩ ↦
      (⟨C, (norm_nonneg _).trans (hC ⟨0, rfl⟩), fun z ↦ hC ⟨z, rfl⟩⟩ :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ^[3], ‖fderiv ℝ ψ z‖ ≤ C)
  refine ⟨Cψ, hCψ_nn, fun {R} hR1 ↦ ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  let aff : ℝ^[3] → ℝ^[3] := fun x ↦ R⁻¹ • x - x₀
  let φR : ℝ^[3] → ℝ := (ψ : ℝ^[3] → ℝ) ∘ aff
  have hφR_zero_out : ∀ x : ℝ^[3], 6 * R < ‖x‖ → φR =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    change ψ (R⁻¹ • y - x₀) = 0
    apply ψ.zero_of_le_dist
    have htri := norm_sub_norm_le (R⁻¹ • y) x₀
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le), hx₀_norm] at htri
    have hgt : 6 < R⁻¹ * ‖y‖ := (lt_inv_mul_iff₀ hR0).mpr (by linarith)
    rw [dist_zero_right]; change (2 : ℝ) ≤ ‖R⁻¹ • y - x₀‖; linarith
  have hφR_cs : HasCompactSupport φR :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ^[3]) (7 * R))
      fun x hx ↦ by
        rw [Function.mem_support] at hx
        by_contra hnot; rw [mem_closedBall_zero_iff, not_le] at hnot
        exact hx ((hφR_zero_out x (by linarith)).eq_of_nhds)
  have hφR_zero_in : ∀ x : ℝ^[3], ‖x‖ ≤ 2 → φR x = 0 := fun x hx ↦ by
    change ψ (R⁻¹ • x - x₀) = 0; apply ψ.zero_of_le_dist
    have htri := norm_sub_norm_le x₀ (R⁻¹ • x)
    rw [norm_sub_rev, hx₀_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le)] at htri
    have hle : R⁻¹ * ‖x‖ ≤ 2 := by nlinarith [inv_le_one_of_one_le₀ hR1, norm_nonneg x]
    rw [dist_zero_right]; change (2 : ℝ) ≤ ‖R⁻¹ • x - x₀‖; linarith
  have hφR_ball : ∀ x ∈ Metric.ball (R • x₀) R, φR x = 1 ∧ 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 5 * R := by
    intro x hxBR
    have hdist : ‖x - R • x₀‖ < R := mem_ball.mp hxBR
    refine ⟨?_, ?_, ?_⟩
    · change ψ (R⁻¹ • x - x₀) = 1
      apply ψ.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff, show R⁻¹ • x - x₀ = R⁻¹ • (x - R • x₀) by
        rw [smul_sub, inv_smul_smul₀ hR0.ne'], norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR0.le)]
      exact (inv_mul_le_iff₀ hR0).mpr (by linarith)
    · have htri' := norm_sub_norm_le (R • x₀) (R • x₀ - x)
      rw [sub_sub_cancel, norm_sub_rev, norm_smul, Real.norm_of_nonneg hR0.le, hx₀_norm] at htri'
      linarith
    · have htri := norm_add_le (x - R • x₀) (R • x₀)
      rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hR0.le, hx₀_norm] at htri; linarith
  have hφR_grad_le : ∀ x : ℝ^[3], ‖∇ φR x‖ ≤ R⁻¹ * Cψ := fun x ↦ by
    rw [norm_gradient_eq_norm_fderiv]
    have hd1 : DifferentiableAt ℝ (ψ : ℝ^[3] → ℝ) (aff x) :=
      ((ψ.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt
    have hd2 : HasFDerivAt aff (R⁻¹ • ContinuousLinearMap.id ℝ ℝ^[3]) x :=
      ((hasFDerivAt_id x).const_smul R⁻¹).sub_const x₀
    have hfd : fderiv ℝ φR x = R⁻¹ • fderiv ℝ (ψ : ℝ^[3] → ℝ) (aff x) := by
      dsimp only [φR]; rw [fderiv_comp x hd1 hd2.differentiableAt, hd2.fderiv]
      ext v; simp
    rw [hfd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le)]
    exact mul_le_mul_of_nonneg_left (hCψ _) (inv_nonneg.mpr hR0.le)
  exact ⟨x₀, φR, ψ.contDiff.comp ((contDiff_id.const_smul R⁻¹).sub contDiff_const),
    (ψ.contDiff (n := 1)).comp ((contDiff_id.const_smul R⁻¹).sub contDiff_const),
    hφR_cs, fun _ ↦ ψ.nonneg, fun _ ↦ ψ.le_one, hφR_zero_in, hφR_zero_out, hφR_ball, hφR_grad_le⟩

/-- **Nonexistence of a.e.-positive weak solutions at $(N, \alpha, p, q) = (3, 2, 1, 3)$.**
There is no $u \in H^1(\mathbb{R}^3)$ with $u > 0$ almost everywhere satisfying
`IsChoquardWeakSol 2 1 3 u`. -/
theorem not_exists_pos_choquardWeakSol_three_two_one_three :
    ¬ ∃ u : ChoquardH1 3,
      (∀ᵐ x : ℝ^[3], 0 < W1p.value u x) ∧ IsChoquardWeakSol 2 1 3 u := by
  rintro ⟨u, hu_pos, hsol⟩
  rcases isChoquardWeakSol_iff.mp hsol with ⟨hae_conv, htest⟩
  obtain ⟨κ, hκ_pos, hnl_lb⟩ := ae_nonlinearity_lb_of_pos_sol hu_pos hae_conv
  obtain ⟨Cψ, hCψ_nn, hcutoff⟩ := exists_shifted_outer_cutoff
  let V₁ : ℝ := volume.real (Metric.ball (0 : ℝ^[3]) 1)
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : ℝ^[3]) one_pos).ne' measure_ball_lt_top.ne
  let crhs : ℝ := V₁ * κ / 5
  have hcrhs_pos : 0 < crhs := by positivity
  let η : ℝ := crhs / (4 * (343 * V₁ + 1))
  have hη_pos : 0 < η := by positivity
  let C₀ : ℝ := (1 / 2 : ℝ) * ‖W1p.gradient u‖ ^ 2
  let C₁ : ℝ := (1 / (2 * η)) * ‖W1p.value u‖ ^ 2 + (343 / 2 : ℝ) * V₁ * Cψ ^ 2
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hC₁_nn : 0 ≤ C₁ := by positivity
  let R : ℝ := max 1 ((4 * (C₀ + C₁ + 1)) / crhs)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  obtain ⟨x₀, φR, hφR_cd, hφR_cd1, hφR_cs, hφR_nn, hφR_le1, hφR_zero_in,
    hφR_zero_out, hφR_ball, hφR_grad_le⟩ := hcutoff hR1
  obtain ⟨hint_nl, heq_test⟩ := htest φR hφR_cd hφR_cs
  have hrhs_lb : crhs * R ^ 2 ≤ ∫ x, choquardNonlinearity 2 1 3 (W1p.value u) x * φR x := by
    let BR : Set ℝ^[3] := Metric.ball (R • x₀) R
    have hnl_nn : ∀ᵐ x : ℝ^[3], 0 ≤ choquardNonlinearity 2 1 3 (W1p.value u) x * φR x := by
      filter_upwards [hnl_lb] with x hx
      by_cases h2 : 2 ≤ ‖x‖
      · exact mul_nonneg ((by positivity : 0 ≤ κ * ‖x‖⁻¹).trans (hx h2)) (hφR_nn x)
      · rw [hφR_zero_in x (le_of_not_ge h2), mul_zero]
    have hBR_lb : ∀ᵐ x ∂(volume.restrict BR),
        κ * (5 * R)⁻¹ ≤ choquardNonlinearity 2 1 3 (W1p.value u) x * φR x := by
      filter_upwards [ae_restrict_of_ae hnl_lb, ae_restrict_mem measurableSet_ball] with x hx hxBR
      rcases hφR_ball x hxBR with ⟨hφ1, hx_gt2, hx_le5⟩
      rw [hφ1, mul_one]
      exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) hx_le5) hκ_pos.le).trans
        (hx hx_gt2)
    calc crhs * R ^ 2
        = ∫ _ in BR, κ * (5 * R)⁻¹ := by
          rw [setIntegral_const, smul_eq_mul, volume_real_ball_three hR0 (R • x₀)]
          dsimp only [crhs, V₁]; field_simp [hR0.ne']
      _ ≤ ∫ x in BR, choquardNonlinearity 2 1 3 (W1p.value u) x * φR x :=
          integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) hint_nl.integrableOn hBR_lb
      _ ≤ ∫ x, choquardNonlinearity 2 1 3 (W1p.value u) x * φR x :=
          setIntegral_le_integral hint_nl hnl_nn
  have hB7_vol : volume.real (Metric.ball (0 : ℝ^[3]) (7 * R)) = 343 * V₁ * R ^ 3 := by
    rw [volume_real_ball_three (by positivity : 0 < 7 * R) 0]
    change (7 * R) ^ 3 * V₁ = 343 * V₁ * R ^ 3; ring
  have hgrad_ub : (∫ x, ⟪W1p.gradient u x, ∇ φR x⟫_ℝ) ≤
      (1 / 2 : ℝ) * ‖W1p.gradient u‖ ^ 2 + (343 / 2 : ℝ) * V₁ * Cψ ^ 2 * R := by
    have hg_mem : MemLp (W1p.gradient u : ℝ^[3] → ℝ^[3]) 2 volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient u)
    have hφg_mem : MemLp (∇ φR) 2 volume := hφR_cs.memLp_gradient hφR_cd1
    have hint_g : Integrable (fun x ↦ ⟪W1p.gradient u x, ∇ φR x⟫_ℝ) volume :=
      (L2.integrable_inner (𝕜 := ℝ) (hg_mem.toLp _) (hφg_mem.toLp _)).congr
        (by filter_upwards [hg_mem.coeFn_toLp, hφg_mem.coeFn_toLp] with _ h1 h2; rw [h1, h2])
    have hle := integral_le_mul_integral_add_ball_of_zero_outside (R := 7 * R)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ) * (R⁻¹ * Cψ) ^ 2) (by norm_num) hint_g
      (hg_mem.integrable_norm_pow (by norm_num)) (fun _ ↦ sq_nonneg _)
      (fun x hx ↦ by
        rw [mem_ball_zero_iff, not_lt] at hx
        rw [(hφR_zero_out x (by linarith)).gradient_eq.trans (gradient_fun_const x 0),
          inner_zero_right])
      (fun x _ ↦ by
        nlinarith [real_inner_le_norm (W1p.gradient u x) (∇ φR x),
          mul_le_mul_of_nonneg_left (hφR_grad_le x) (norm_nonneg (W1p.gradient u x)),
          sq_nonneg (‖W1p.gradient u x‖ - R⁻¹ * Cψ)])
    have hgn : (∫ x, ‖W1p.gradient u x‖ ^ 2) = ‖W1p.gradient u‖ ^ 2 := by
      simpa only [Opens.coe_top, setIntegral_univ] using
        W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u
    exact hle.trans_eq (by rw [hgn, hB7_vol]; field_simp [hR0.ne'])
  have hval_ub : (∫ x, W1p.value u x * φR x) ≤
      (1 / (2 * η)) * ‖W1p.value u‖ ^ 2 * R + (crhs / 4) * R ^ 2 := by
    have hint_v : Integrable (fun x ↦ W1p.value u x * φR x) volume :=
      (W1p.memLp_value u).integrable_mul
        (hφR_cd.continuous.memLp_of_hasCompactSupport (p := 2) hφR_cs)
    have hle := integral_le_mul_integral_add_ball_of_zero_outside (R := 7 * R)
      (a := (1 / (2 * η)) * R) (b := (η / 2) * R⁻¹) (by positivity) hint_v
      (W1p.memLp_value u).integrable_sq (fun _ ↦ sq_nonneg _)
      (fun x hx ↦ by
        rw [mem_ball_zero_iff, not_lt] at hx
        rw [(hφR_zero_out x (by linarith)).eq_of_nhds, Pi.zero_apply, mul_zero])
      (fun x _ ↦ by
        have h1 : W1p.value u x * φR x ≤ |W1p.value u x| * 1 :=
          (mul_le_mul_of_nonneg_right (le_abs_self _) (hφR_nn x)).trans
            (mul_le_mul_of_nonneg_left (hφR_le1 x) (abs_nonneg _))
        have hmul : 2 * (η * R⁻¹) * |W1p.value u x| ≤ (W1p.value u x) ^ 2 + (η * R⁻¹) ^ 2 := by
          nlinarith [sq_nonneg (|W1p.value u x| - η * R⁻¹), sq_abs (W1p.value u x)]
        have hamgm : |W1p.value u x| ≤
            ((1 / (2 * η)) * R) * (W1p.value u x) ^ 2 + (η / 2) * R⁻¹ :=
          ((le_div_iff₀' (by positivity : 0 < 2 * (η * R⁻¹))).mpr hmul).trans_eq
            (by field_simp [hη_pos.ne', hR0.ne'])
        linarith)
    have hvn : (∫ x, (W1p.value u x) ^ 2) = ‖W1p.value u‖ ^ 2 := by
      simpa only [Opens.coe_top, setIntegral_univ] using
        W1p.integral_value_sq_eq_norm_value_sq u
    rw [hvn, hB7_vol] at hle
    have hsecond : (343 * V₁ * R ^ 3) * ((η / 2) * R⁻¹) ≤ (crhs / 4) * R ^ 2 := by
      have heq : (343 * V₁ * R ^ 3) * ((η / 2) * R⁻¹) =
          ((343 * V₁) / (2 * (343 * V₁ + 1))) * ((crhs / 4) * R ^ 2) := by
        dsimp only [η]; field_simp [hR0.ne', (by positivity : (0 : ℝ) < 343 * V₁ + 1).ne']
      exact heq ▸ mul_le_of_le_one_left (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))
    linarith
  have htot : crhs * R ^ 2 ≤ C₀ + C₁ * R + (crhs / 4) * R ^ 2 := by
    dsimp only [C₀, C₁]; linarith [heq_test]
  have hmul_R : 4 * (C₀ + C₁ + 1) ≤ crhs * R := (div_le_iff₀' hcrhs_pos).mp (le_max_right _ _)
  nlinarith

/-- **Nonexistence of a.e.-positive ground states at $(N, \alpha, p, q) = (3, 2, 1, 3)$.**
Corollary of `not_exists_pos_choquardWeakSol_three_two_one_three`: there is no
$u \in H^1(\mathbb{R}^3)$ with $u > 0$ almost everywhere satisfying
`IsChoquardGroundState 2 1 3 u`. -/
theorem not_exists_pos_choquardGroundState_three_two_one_three :
    ¬ ∃ u : ChoquardH1 3,
      (∀ᵐ x : ℝ^[3], 0 < W1p.value u x) ∧ IsChoquardGroundState 2 1 3 u := by
  rintro ⟨u, hu_pos, hgs⟩
  exact not_exists_pos_choquardWeakSol_three_two_one_three
    ⟨u, hu_pos, (isChoquardGroundState_iff.mp hgs).2.1⟩

end CounterexamplesThreeTwoOneThree

end Papers.arxiv_1706_00706
