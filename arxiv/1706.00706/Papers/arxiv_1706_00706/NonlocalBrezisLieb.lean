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
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Papers.arxiv_1706_00706.PowerRemainder
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Nonlocal Brezis–Lieb Splitting for Asymmetric Choquard Functionals (`arXiv:1706.00706`, Section 2)

Nonlocal Brezis–Lieb splitting for $\int_{\mathbb{R}^N} (I_\alpha * |u|^p)(x) |u(x)|^q\,dx$ from
Section 2 of Wanwan Wang, *"Existence and nonexistence of solutions to Choquard equations"*
(`arXiv:1706.00706v1`), with Riesz $L^a \to L^{b'}$ mapping, bilinear pairing linearity, the
whole-space $H^1(\mathbb{R}^N)$ corollary, and a counterexample when $\alpha p \ge N q$.

## Main declarations

* `Papers.arxiv_1706_00706.exists_memLp_choquardRieszConv_of_hls`: $L^a(\mathbb{R}^N) \to
  L^{b'}(\mathbb{R}^N)$ boundedness of `choquardRieszConv` under $1 / a + 1 / b + (N - \alpha) /
  N = 2$ and $1 / b + 1 / b' = 1$.
* `Papers.arxiv_1706_00706.choquardBilinearPairing_add_left`,
  `Papers.arxiv_1706_00706.choquardBilinearPairing_add_right`,
  `Papers.arxiv_1706_00706.choquardBilinearPairing_sub_left`,
  `Papers.arxiv_1706_00706.choquardBilinearPairing_sub_right`: bilinear linearity on
  $L^a(\mathbb{R}^N) \times L^b(\mathbb{R}^N)$.
* `Papers.arxiv_1706_00706.tendsto_integral_mul_of_bdd_Lp_ae`: weak-$L^b(\mathbb{R}^N)$
  convergence from
  uniform $L^b(\mathbb{R}^N)$ boundedness and almost-everywhere convergence.
* `Papers.arxiv_1706_00706.tendsto_choquardNonlocalTerm_sub_of_hls_bdd`: general two-exponent
  nonlocal
  Brezis–Lieb splitting under uniform $L^{p a}(\mathbb{R}^N) \cap L^{q b}(\mathbb{R}^N)$ bounds.
* `Papers.arxiv_1706_00706.lemma2_2_nonlocal_brezis_lieb`: single-space
  $L^{N(p + q) / (N + \alpha)}(\mathbb{R}^N)$ nonlocal Brezis–Lieb splitting under $\alpha p < N q$
  and $\alpha q < N p$.
* `Papers.arxiv_1706_00706.tendsto_choquardNonlocalTerm_sub_of_h1_bdd`: whole-space
  $H^1(\mathbb{R}^N)$
  nonlocal Brezis–Lieb corollary under `IsAdmissibleChoquardExponents N α p q`.
* `Papers.arxiv_1706_00706.exists_counterexample_lemma2_2`: counterexample at $(3, 2, 5, 2)$
  (`IsAdmissibleChoquardExponents 3 2 5 2`) refuting unconstrained $L^{21/5}(\mathbb{R}^3)$
  nonlocal Brezis–Lieb splitting when $\alpha p > N q$.

## Source correspondence

* `main.tex` (Lemma 2.2, lines 279–325):
  `Papers.arxiv_1706_00706.exists_memLp_choquardRieszConv_of_hls`,
  `Papers.arxiv_1706_00706.choquardBilinearPairing_add_left`,
  `Papers.arxiv_1706_00706.choquardBilinearPairing_add_right`,
  `Papers.arxiv_1706_00706.choquardBilinearPairing_sub_left`,
  `Papers.arxiv_1706_00706.choquardBilinearPairing_sub_right`,
  `Papers.arxiv_1706_00706.tendsto_integral_mul_of_bdd_Lp_ae`,
  `Papers.arxiv_1706_00706.tendsto_choquardNonlocalTerm_sub_of_hls_bdd`,
  `Papers.arxiv_1706_00706.lemma2_2_nonlocal_brezis_lieb`,
  `Papers.arxiv_1706_00706.tendsto_choquardNonlocalTerm_sub_of_h1_bdd`,
  `Papers.arxiv_1706_00706.exists_counterexample_lemma2_2`.

## Formalization Notes

Statement discrepancy / formalization note on Lemma 2.2 (`arXiv:1706.00706v1`, lines
279–325): on $L^s(\mathbb{R}^N)$ ($s = N(p + q) / (N + \alpha)$), controlling $I_\alpha * |w_m|^p$
via Hardy–Littlewood–Sobolev at $a = s / p$ in lines 306–311 requires $a > 1$ ($\alpha p < N q$),
and symmetrically $b = s / q > 1$ requires $\alpha q < N p$. At $(3, 2, 5, 2)$ ($s = 21 / 5$,
$\alpha p = 10 > 6 = N q$), `exists_counterexample_lemma2_2` constructs an $L^{21/5}(\mathbb{R}^3)$
bounded sequence converging weakly and almost everywhere to $\mathbf{1}_{B_1(0)}$ whose nonlocal
Brezis–Lieb difference diverges at rate $(m + 2)^{4/7}$. Adding $\alpha p < N q$ and $\alpha q <
N p$ yields `lemma2_2_nonlocal_brezis_lieb`, while `tendsto_choquardNonlocalTerm_sub_of_h1_bdd`
recovers full $H^1(\mathbb{R}^N)$ splitting across all `IsAdmissibleChoquardExponents`.
-/

public noncomputable section

namespace Papers.arxiv_1706_00706

open TauCeti Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### 1. Riesz potential $L^a \to L^{b'}$ mapping and bilinear pairing algebra -/

section RieszMappingAndBilinear

private lemma aestronglyMeasurable_choquardRieszConv {N : ℕ} {α a b : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (ha : 1 < a) (hb : 1 < b)
    (hsum : 1 / a + 1 / b + ((N : ℝ) - α) / (N : ℝ) = 2)
    {f : ℝ^[N] → ℝ} (hf : MemLp f (ENNReal.ofReal a) volume) :
    AEStronglyMeasurable (choquardRieszConv α f) volume := by
  obtain ⟨_, _, hls⟩ := exists_choquardBilinearPairing_hls_bound hα₀ hαN ha hb hsum
  let ind : ℕ → ℝ^[N] → ℝ := fun k ↦ (ball (0 : ℝ^[N]) ((k : ℝ) + 1)).indicator 1
  let approx : ℕ → ℝ^[N] → ℝ := fun k x ↦ choquardRieszConv α f x * ind k x
  have happrox_meas : ∀ k : ℕ, AEStronglyMeasurable (approx k) volume := fun k ↦ by
    have hwk : MemLp (ind k) (ENNReal.ofReal b) volume :=
      memLp_indicator_const _ measurableSet_ball.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne)
    refine (((hls f (ind k) hf hwk).1).integral_prod_left).aestronglyMeasurable.congr
      (.of_forall fun x ↦ ?_)
    dsimp only [approx]; rw [integral_mul_const, choquardRieszConv_def]
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox_meas (.of_forall fun x ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌊‖x‖⌋₊] with k hk
  have hxk : x ∈ ball (0 : ℝ^[N]) ((k : ℝ) + 1) := by
    rw [mem_ball_zero_iff]; linarith [Nat.lt_floor_add_one ‖x‖, (Nat.cast_le (α := ℝ)).mpr hk]
  dsimp only [approx, ind]; rw [indicator_of_mem hxk, Pi.one_apply, mul_one]

/-- **Hardy–Littlewood–Sobolev $L^a \to L^{b'}$ boundedness of `choquardRieszConv`.**
For $0 < \alpha < N$ and $1 < a, b, b'$ with $1 / a + 1 / b + (N - \alpha) / N = 2$ and
$1 / b + 1 / b' = 1$, there exists $C > 0$ such that `choquardRieszConv α f` belongs to
$L^{b'}(\mathbb{R}^N)$ with $\|\mathrm{choquardRieszConv}\;\alpha\,f\|_{L^{b'}} \le C \|f\|_{L^a}$
for all $f \in L^a(\mathbb{R}^N)$. -/
theorem exists_memLp_choquardRieszConv_of_hls {N : ℕ} {α a b b' : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (ha : 1 < a) (hb : 1 < b) (hb' : 1 < b')
    (hsum : 1 / a + 1 / b + ((N : ℝ) - α) / (N : ℝ) = 2) (hbb' : 1 / b + 1 / b' = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ^[N] → ℝ, MemLp f (ENNReal.ofReal a) volume →
      MemLp (choquardRieszConv α f) (ENNReal.ofReal b') volume ∧
      (eLpNorm (choquardRieszConv α f) (ENNReal.ofReal b') volume).toReal ≤
        C * (eLpNorm f (ENNReal.ofReal a) volume).toReal := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb'0 : 0 < b' := zero_lt_one.trans hb'
  have hN_pos : 0 < (N : ℝ) := hα₀.trans hαN
  let p₀ : ℝ≥0 := a.toNNReal
  let q₀ : ℝ≥0 := b'.toNNReal
  have hp₀_coe : (p₀ : ℝ) = a := Real.coe_toNNReal a ha0.le
  have hq₀_coe : (q₀ : ℝ) = b' := Real.coe_toNNReal b' hb'0.le
  have hp₀_enn : (p₀ : ℝ≥0∞) = ENNReal.ofReal a := by rw [← ENNReal.ofReal_coe_nnreal, hp₀_coe]
  have hq₀_enn : (q₀ : ℝ≥0∞) = ENNReal.ofReal b' := by rw [← ENNReal.ofReal_coe_nnreal, hq₀_coe]
  have hp₀_gt : 1 < p₀ := by rw [← NNReal.coe_lt_coe, hp₀_coe]; exact ha
  have hpq : (q₀ : ℝ)⁻¹ = (p₀ : ℝ)⁻¹ - α / finrank ℝ ℝ^[N] := by
    rw [hp₀_coe, hq₀_coe, finrank_euclideanSpace_fin]
    have hdiv : ((N : ℝ) - α) / (N : ℝ) = 1 - α / (N : ℝ) := by rw [sub_div, div_self hN_pos.ne']
    have hsum' : a⁻¹ + b⁻¹ + (1 - α / (N : ℝ)) = 2 := by simpa only [one_div, hdiv] using hsum
    linarith [show b⁻¹ + (b')⁻¹ = 1 by simpa only [one_div] using hbb']
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.exists_eLpNorm_rieszPotential_le (E := ℝ^[N]) (F := ℝ) volume hα₀ hp₀_gt hpq
  set c : ℝ := rieszNormConst N α
  have hc_pos : 0 < c := rieszNormConst_pos hα₀ hαN
  let C : ℝ := c * (C₀ : ℝ) + 1
  have hC_pos : 0 < C := by dsimp only [C]; linarith [mul_nonneg hc_pos.le C₀.coe_nonneg]
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  have hmeas := aestronglyMeasurable_choquardRieszConv hα₀ hαN ha hb hsum hf
  let rawPot : ℝ^[N] → ℝ := fun x ↦ ∫ y : ℝ^[N], ‖x - y‖ ^ (α - finrank ℝ ℝ^[N]) • f y
  have hconv_eq : choquardRieszConv α f = c • rawPot := by
    funext x; rw [choquardRieszConv_def, Pi.smul_apply, smul_eq_mul]
    dsimp only [rawPot, c]; rw [finrank_euclideanSpace_fin, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [choquardRieszKernel_def, smul_eq_mul, mul_assoc])
  have hraw_meas : AEStronglyMeasurable rawPot volume := by
    have hraw_eq : rawPot = c⁻¹ • choquardRieszConv α f := by
      rw [hconv_eq, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
    rw [hraw_eq]; exact hmeas.const_smul c⁻¹
  have hraw_le : eLpNorm rawPot (q₀ : ℝ≥0∞) volume ≤ C₀ * eLpNorm f (p₀ : ℝ≥0∞) volume :=
    (eLpNorm_mono_eNorm hraw_meas fun x ↦ by
      rw [eNorm_eq_self]
      exact TauCeti.enorm_integral_norm_sub_rpow_smul_le_rieszPotential volume α f x).trans (hC₀ f)
  have heLp_le : eLpNorm (choquardRieszConv α f) (ENNReal.ofReal b') volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal a) volume := by
    rw [← hq₀_enn, ← hp₀_enn, hconv_eq, eLpNorm_const_smul, Real.eNorm_of_nonneg hc_pos.le]
    calc ENNReal.ofReal c * eLpNorm rawPot (q₀ : ℝ≥0∞) volume
        ≤ ENNReal.ofReal c * ((C₀ : ℝ≥0∞) * eLpNorm f (p₀ : ℝ≥0∞) volume) :=
          mul_le_mul_of_nonneg_left hraw_le zero_le
      _ = ENNReal.ofReal (c * (C₀ : ℝ)) * eLpNorm f (p₀ : ℝ≥0∞) volume := by
          rw [← mul_assoc, ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal C * eLpNorm f (p₀ : ℝ≥0∞) volume := by gcongr; dsimp only [C]; linarith
  have hrhs_fin : ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal a) volume < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top
  have htoReal := ENNReal.toReal_mono hrhs_fin.ne heLp_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] at htoReal
  exact ⟨memLp_iff.mpr (heLp_le.trans_lt hrhs_fin), htoReal⟩

/-- Left additivity of `choquardBilinearPairing` on $L^a(\mathbb{R}^N) \times L^b(\mathbb{R}^N)$
under $1 / a + 1 / b + (N - \alpha) / N = 2$. -/
theorem choquardBilinearPairing_add_left {N : ℕ} {α a b : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (ha : 1 < a) (hb : 1 < b)
    (hsum : 1 / a + 1 / b + ((N : ℝ) - α) / (N : ℝ) = 2) {u₁ u₂ v : ℝ^[N] → ℝ}
    (hu₁ : MemLp u₁ (ENNReal.ofReal a) volume) (hu₂ : MemLp u₂ (ENNReal.ofReal a) volume)
    (hv : MemLp v (ENNReal.ofReal b) volume) :
    choquardBilinearPairing α (fun x ↦ u₁ x + u₂ x) v =
      choquardBilinearPairing α u₁ v + choquardBilinearPairing α u₂ v := by
  obtain ⟨_, _, hls⟩ := exists_choquardBilinearPairing_hls_bound hα₀ hαN ha hb hsum
  rw [(hls (fun x ↦ u₁ x + u₂ x) v (hu₁.add hu₂) hv).2.2.1, (hls u₁ v hu₁ hv).2.2.1,
    (hls u₂ v hu₂ hv).2.2.1, ← integral_add (hls u₁ v hu₁ hv).1 (hls u₂ v hu₂ hv).1]
  exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring)

/-- Right additivity of `choquardBilinearPairing` on $L^a(\mathbb{R}^N) \times L^b(\mathbb{R}^N)$
under $1 / a + 1 / b + (N - \alpha) / N = 2$. -/
theorem choquardBilinearPairing_add_right {N : ℕ} {α a b : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (ha : 1 < a) (hb : 1 < b)
    (hsum : 1 / a + 1 / b + ((N : ℝ) - α) / (N : ℝ) = 2) {u v₁ v₂ : ℝ^[N] → ℝ}
    (hu : MemLp u (ENNReal.ofReal a) volume) (hv₁ : MemLp v₁ (ENNReal.ofReal b) volume)
    (hv₂ : MemLp v₂ (ENNReal.ofReal b) volume) :
    choquardBilinearPairing α u (fun x ↦ v₁ x + v₂ x) =
      choquardBilinearPairing α u v₁ + choquardBilinearPairing α u v₂ := by
  obtain ⟨_, _, hls⟩ := exists_choquardBilinearPairing_hls_bound hα₀ hαN ha hb hsum
  rw [(hls u (fun x ↦ v₁ x + v₂ x) hu (hv₁.add hv₂)).2.2.2.1,
    choquardBilinearPairing_add_left hα₀ hαN hb ha (by linarith) hv₁ hv₂ hu,
    (hls u v₁ hu hv₁).2.2.2.1, (hls u v₂ hu hv₂).2.2.2.1]

/-- Left subtraction linearity of `choquardBilinearPairing` on
$L^a(\mathbb{R}^N) \times L^b(\mathbb{R}^N)$ under $1 / a + 1 / b + (N - \alpha) / N = 2$. -/
theorem choquardBilinearPairing_sub_left {N : ℕ} {α a b : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (ha : 1 < a) (hb : 1 < b)
    (hsum : 1 / a + 1 / b + ((N : ℝ) - α) / (N : ℝ) = 2) {u₁ u₂ v : ℝ^[N] → ℝ}
    (hu₁ : MemLp u₁ (ENNReal.ofReal a) volume) (hu₂ : MemLp u₂ (ENNReal.ofReal a) volume)
    (hv : MemLp v (ENNReal.ofReal b) volume) :
    choquardBilinearPairing α (fun x ↦ u₁ x - u₂ x) v =
      choquardBilinearPairing α u₁ v - choquardBilinearPairing α u₂ v := by
  obtain ⟨_, _, hls⟩ := exists_choquardBilinearPairing_hls_bound hα₀ hαN ha hb hsum
  rw [(hls (fun x ↦ u₁ x - u₂ x) v (hu₁.sub hu₂) hv).2.2.1, (hls u₁ v hu₁ hv).2.2.1,
    (hls u₂ v hu₂ hv).2.2.1, ← integral_sub (hls u₁ v hu₁ hv).1 (hls u₂ v hu₂ hv).1]
  exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring)

/-- Right subtraction linearity of `choquardBilinearPairing` on
$L^a(\mathbb{R}^N) \times L^b(\mathbb{R}^N)$ under $1 / a + 1 / b + (N - \alpha) / N = 2$. -/
theorem choquardBilinearPairing_sub_right {N : ℕ} {α a b : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (ha : 1 < a) (hb : 1 < b)
    (hsum : 1 / a + 1 / b + ((N : ℝ) - α) / (N : ℝ) = 2) {u v₁ v₂ : ℝ^[N] → ℝ}
    (hu : MemLp u (ENNReal.ofReal a) volume) (hv₁ : MemLp v₁ (ENNReal.ofReal b) volume)
    (hv₂ : MemLp v₂ (ENNReal.ofReal b) volume) :
    choquardBilinearPairing α u (fun x ↦ v₁ x - v₂ x) =
      choquardBilinearPairing α u v₁ - choquardBilinearPairing α u v₂ := by
  obtain ⟨_, _, hls⟩ := exists_choquardBilinearPairing_hls_bound hα₀ hαN ha hb hsum
  rw [(hls u (fun x ↦ v₁ x - v₂ x) hu (hv₁.sub hv₂)).2.2.2.1,
    choquardBilinearPairing_sub_left hα₀ hαN hb ha (by linarith) hv₁ hv₂ hu,
    (hls u v₁ hu hv₁).2.2.2.1, (hls u v₂ hu hv₂).2.2.2.1]

end RieszMappingAndBilinear

/-! ### 2. Weak-$L^b(\mathbb{R}^N)$ convergence from boundedness and a.e. convergence -/

section WeakConvergence

private lemma holderTriple_ofReal_conj {b b' : ℝ} (hb : 1 < b) (hb' : 1 < b')
    (hbb' : 1 / b + 1 / b' = 1) :
    ENNReal.HolderTriple (ENNReal.ofReal b') (ENNReal.ofReal b) 1 where
  inv_add_inv_eq_inv := by
    have hb0 : 0 < b := zero_lt_one.trans hb
    have hb'0 : 0 < b' := zero_lt_one.trans hb'
    rw [← ENNReal.ofReal_inv_of_pos hb'0, ← ENNReal.ofReal_inv_of_pos hb0,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hb'0.le) (inv_nonneg.mpr hb0.le),
      show (b')⁻¹ + b⁻¹ = 1 by simpa only [one_div, add_comm] using hbb', ENNReal.ofReal_one,
      inv_one]

/-- **Weak-$L^b(\mathbb{R}^N)$ convergence from uniform $L^b$ boundedness and a.e. convergence.**
For $1 < b, b'$ with $1 / b + 1 / b' = 1$, if $f_m$ is uniformly bounded in $L^b(\mathbb{R}^N)$ and
$f_m \to f_0$ almost everywhere on $\mathbb{R}^N$, then $f_0 \in L^b(\mathbb{R}^N)$ and for every
$h \in L^{b'}(\mathbb{R}^N)$, each $h f_m$ and $h f_0$ is integrable with $\int h f_m \to
\int h f_0$. -/
theorem tendsto_integral_mul_of_bdd_Lp_ae {N : ℕ}
    {b b' : ℝ} (hb : 1 < b) (hb' : 1 < b') (hbb' : 1 / b + 1 / b' = 1)
    {f : ℕ → ℝ^[N] → ℝ} {f₀ : ℝ^[N] → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ m : ℕ, MemLp (f m) (ENNReal.ofReal b) volume ∧
      (eLpNorm (f m) (ENNReal.ofReal b) volume).toReal ≤ M)
    (hf_ae : ∀ᵐ x : ℝ^[N], Tendsto (fun m ↦ f m x) atTop (𝓝 (f₀ x))) :
    MemLp f₀ (ENNReal.ofReal b) volume ∧
    ∀ h : ℝ^[N] → ℝ, MemLp h (ENNReal.ofReal b') volume →
      (∀ m : ℕ, Integrable (fun x ↦ h x * f m x) volume) ∧
      Integrable (fun x ↦ h x * f₀ x) volume ∧
      Tendsto (fun m ↦ ∫ x, h x * f m x) atTop (𝓝 (∫ x, h x * f₀ x)) := by
  rcases hf_bdd with ⟨M, hM⟩
  set pb : ℝ≥0∞ := ENNReal.ofReal b
  have hpb1 : 1 ≤ pb := ENNReal.one_le_ofReal.mpr hb.le
  have heLp_le : ∀ m : ℕ, eLpNorm (f m) pb volume ≤ ENNReal.ofReal M := fun m ↦ by
    rw [← ENNReal.ofReal_toReal (hM m).1.eLpNorm_ne_top]; exact ENNReal.ofReal_le_ofReal (hM m).2
  have hf₀_meas : AEStronglyMeasurable f₀ volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hM m).1.aestronglyMeasurable) hf_ae
  have hf₀_eLp : eLpNorm f₀ pb volume ≤ ENNReal.ofReal M :=
    Lp.eLpNorm_le_of_ae_tendsto (.of_forall heLp_le)
      (fun m ↦ (hM m).1.aestronglyMeasurable) hf₀_meas hf_ae
  have hf₀_lp : MemLp f₀ pb volume := hf₀_eLp.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf₀_lp, fun h hh ↦ ?_⟩
  have hHT : ENNReal.HolderTriple (ENNReal.ofReal b') pb 1 := holderTriple_ofReal_conj hb hb' hbb'
  have hint_m : ∀ m : ℕ, Integrable (fun x ↦ h x * f m x) volume := fun m ↦
    hh.integrable_mul (hM m).1
  have hint_0 : Integrable (fun x ↦ h x * f₀ x) volume := hh.integrable_mul hf₀_lp
  let g : ℕ → ℝ^[N] → ℝ := fun m x ↦ f m x - f₀ x
  have hg_bdd : ∃ K : ℝ, ∀ m : ℕ, MemLp (g m) pb volume ∧ (eLpNorm (g m) pb volume).toReal ≤ K := by
    refine ⟨(ENNReal.ofReal M + ENNReal.ofReal M).toReal, fun m ↦ ⟨(hM m).1.sub hf₀_lp, ?_⟩⟩
    have h1 : eLpNorm (f m - f₀) pb volume ≤ eLpNorm (f m) pb volume + eLpNorm (-f₀) pb volume := by
      simpa only [sub_eq_add_neg] using eLpNorm_add_le (f := f m) (g := -f₀) hpb1
    have htri : eLpNorm (g m) pb volume ≤ ENNReal.ofReal M + ENNReal.ofReal M :=
      h1.trans (by rw [eLpNorm_neg]; exact add_le_add (heLp_le m) hf₀_eLp)
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) htri
  have hg_ae : ∀ᵐ x : ℝ^[N], Tendsto (fun m ↦ g m x) atTop (𝓝 0) :=
    hf_ae.mono fun x hx ↦ by simpa only [g, sub_self] using hx.sub_const (f₀ x)
  have hadd := ((tendsto_integral_mul_zero_of_bdd_Lp_ae_zero hb hb' hbb' hh hg_bdd hg_ae).2
    ).add_const (∫ x, h x * f₀ x)
  rw [zero_add] at hadd
  refine ⟨hint_m, hint_0, hadd.congr fun m ↦ ?_⟩
  have hsub_eq : (∫ x, h x * g m x) = (∫ x, h x * f m x) - ∫ x, h x * f₀ x := by
    rw [← integral_sub (hint_m m) hint_0]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [g]; ring)
  linarith

end WeakConvergence

/-! ### 3. General two-exponent Nonlocal Brezis–Lieb Theorem and specializations -/

section NonlocalBrezisLieb

private lemma conj_exponent_gt_one_and_sum {b : ℝ} (hb : 1 < b) :
    1 < b / (b - 1) ∧ 1 / b + 1 / (b / (b - 1)) = 1 := by
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  have hb0 : 0 < b := zero_lt_one.trans hb
  exact ⟨(one_lt_div hb1).mpr (by linarith), by field_simp [hb0.ne', hb1.ne']; ring⟩

private lemma memLp_abs_rpow_and_bound {N : ℕ} {p a : ℝ} (hp : 0 < p) (ha : 0 < a)
    {f : ℝ^[N] → ℝ} (hf : MemLp f (ENNReal.ofReal (p * a)) volume)
    {M : ℝ} (hM0 : 0 ≤ M) (hle : (eLpNorm f (ENNReal.ofReal (p * a)) volume).toReal ≤ M) :
    MemLp (fun x ↦ |f x| ^ p) (ENNReal.ofReal a) volume ∧
      (eLpNorm (fun x ↦ |f x| ^ p) (ENNReal.ofReal a) volume).toReal ≤ M ^ p := by
  have ha_ne : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hpa_pos : 0 < p * a := mul_pos hp ha
  have hg_meas : AEStronglyMeasurable (fun x ↦ |f x| ^ p) volume :=
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
  have heq : eLpNorm (fun x ↦ |f x| ^ p) (ENNReal.ofReal a) volume =
      eLpNorm f (ENNReal.ofReal (p * a)) volume ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal ha_ne ENNReal.ofReal_ne_top hg_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpa_pos).ne'
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hpa_pos.le, ← ENNReal.rpow_mul,
      show 1 / (p * a) * p = 1 / a by field_simp [hp.ne', ha.ne']]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_rpow_of_nonneg (abs_nonneg _) hp.le, ← Real.norm_eq_abs, eNorm_norm,
      ← ENNReal.rpow_mul]
  have hf_le : eLpNorm f (ENNReal.ofReal (p * a)) volume ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top]; exact ENNReal.ofReal_le_ofReal hle
  have hbound := heq.trans_le (ENNReal.rpow_le_rpow hf_le hp.le)
  have hfin : ENNReal.ofReal M ^ p < ∞ := ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have htoReal := ENNReal.toReal_mono hfin.ne hbound
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM0] at htoReal
  exact ⟨memLp_iff.mpr (hbound.trans_lt hfin), htoReal⟩

private lemma integral_abs_rpow_eq_toReal_rpow {N : ℕ} {a : ℝ} (ha : 0 < a)
    {g : ℝ^[N] → ℝ} (hg : MemLp g (ENNReal.ofReal a) volume) :
    ∫ x, |g x| ^ a = (eLpNorm g (ENNReal.ofReal a) volume).toReal ^ a := by
  have hlp := lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr ha).ne'
    ENNReal.ofReal_ne_top hg.aestronglyMeasurable
  simp only [ENNReal.toReal_ofReal ha.le, Real.norm_eq_abs, ← toReal_eLpNorm] at hlp
  have hint_nn : 0 ≤ ∫ x, |g x| ^ a := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [hlp, ← Real.rpow_mul hint_nn, inv_mul_cancel₀ ha.ne', Real.rpow_one]

private lemma power_splitting_estimates {N : ℕ} {p a : ℝ} (hp : 0 < p) (ha : 1 < a)
    {wseq : ℕ → ℝ^[N] → ℝ} {w : ℝ^[N] → ℝ}
    (hw_bdd : ∃ M : ℝ, ∀ m : ℕ, MemLp (wseq m) (ENNReal.ofReal (p * a)) volume ∧
      (eLpNorm (wseq m) (ENNReal.ofReal (p * a)) volume).toReal ≤ M)
    (hw_ae : ∀ᵐ x : ℝ^[N], Tendsto (fun m ↦ wseq m x) atTop (𝓝 (w x))) :
    MemLp (fun x ↦ |w x| ^ p) (ENNReal.ofReal a) volume ∧
    (∃ MF : ℝ, ∀ m : ℕ, MemLp (fun x ↦ |wseq m x| ^ p) (ENNReal.ofReal a) volume ∧
      (eLpNorm (fun x ↦ |wseq m x| ^ p) (ENNReal.ofReal a) volume).toReal ≤ MF) ∧
    (∃ MU : ℝ, ∀ m : ℕ, MemLp (fun x ↦ |wseq m x - w x| ^ p) (ENNReal.ofReal a) volume ∧
      (eLpNorm (fun x ↦ |wseq m x - w x| ^ p) (ENNReal.ofReal a) volume).toReal ≤ MU) ∧
    (∀ m : ℕ, MemLp (fun x ↦ |wseq m x| ^ p - |wseq m x - w x| ^ p - |w x| ^ p)
      (ENNReal.ofReal a) volume) ∧
    Tendsto (fun m ↦ (eLpNorm (fun x ↦ |wseq m x| ^ p - |wseq m x - w x| ^ p - |w x| ^ p)
      (ENNReal.ofReal a) volume).toReal) atTop (𝓝 0) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  rcases hw_bdd with ⟨M, hM⟩
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hbdd_univ : ∃ M' : ℝ, ∀ m : ℕ,
      MemLp (wseq m) (ENNReal.ofReal (p * a)) (volume.restrict Set.univ) ∧
      (eLpNorm (wseq m) (ENNReal.ofReal (p * a)) (volume.restrict Set.univ)).toReal ≤ M' := by
    refine ⟨max M 0, fun m ↦ ?_⟩
    rw [Measure.restrict_univ]; exact ⟨(hM m).1, (hM m).2.trans (le_max_left M 0)⟩
  obtain ⟨hw_lp_univ, _, hrem_lim_univ⟩ := tendsto_setIntegral_abs_rpow_sub_rpow
    MeasurableSet.univ hp (le_mul_of_one_le_right hp.le ha.le) hbdd_univ
    (by rwa [Measure.restrict_univ])
  rw [Measure.restrict_univ] at hw_lp_univ
  have hrem_lim : Tendsto
      (fun m ↦ ∫ x, |(|wseq m x| ^ p - |wseq m x - w x| ^ p - |w x| ^ p)| ^ a) atTop (𝓝 0) := by
    simpa only [setIntegral_univ, mul_div_cancel_left₀ a hp.ne'] using hrem_lim_univ
  have hw_pow := (memLp_abs_rpow_and_bound hp ha0 hw_lp_univ ENNReal.toReal_nonneg le_rfl).1
  have hF_all := fun m : ℕ ↦
    memLp_abs_rpow_and_bound hp ha0 (hM m).1 hM0 ((hM m).2.trans (le_max_left M 0))
  set pa : ℝ≥0∞ := ENNReal.ofReal (p * a)
  set K : ℝ≥0∞ := pa.LpAddConst * (ENNReal.ofReal (max M 0) + eLpNorm w pa volume)
  have hK_fin : K < ∞ := ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top pa)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hw_lp_univ.eLpNorm_lt_top⟩)
  have hU_all : ∀ m : ℕ,
      MemLp (fun x ↦ |wseq m x - w x| ^ p) (ENNReal.ofReal a) volume ∧
      (eLpNorm (fun x ↦ |wseq m x - w x| ^ p) (ENNReal.ofReal a) volume).toReal ≤ K.toReal ^ p := by
    intro m
    have hm_le : eLpNorm (wseq m) pa volume ≤ ENNReal.ofReal (max M 0) := by
      rw [← ENNReal.ofReal_toReal (hM m).1.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal ((hM m).2.trans (le_max_left M 0))
    have h1 : eLpNorm (wseq m - w) pa volume ≤
        pa.LpAddConst * (eLpNorm (wseq m) pa volume + eLpNorm w pa volume) := by
      simpa only [sub_eq_add_neg, eLpNorm_neg] using eLpNorm_add_le' (f := wseq m) (g := -w) pa
    have htri : eLpNorm (fun x ↦ wseq m x - w x) pa volume ≤ K :=
      h1.trans (mul_le_mul_of_nonneg_left (add_le_add hm_le le_rfl) zero_le)
    exact memLp_abs_rpow_and_bound hp ha0 ((hM m).1.sub hw_lp_univ) ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hK_fin.ne htri)
  have hP_lp : ∀ m : ℕ,
      MemLp (fun x ↦ |wseq m x| ^ p - |wseq m x - w x| ^ p - |w x| ^ p)
        (ENNReal.ofReal a) volume := fun m ↦ ((hF_all m).1.sub (hU_all m).1).sub hw_pow
  have hrpow :=
    (Real.continuousAt_rpow_const 0 a⁻¹ (Or.inr (inv_pos.mpr ha0).le)).tendsto.comp hrem_lim
  rw [Real.zero_rpow (inv_pos.mpr ha0).ne'] at hrpow
  refine ⟨hw_pow, ⟨(max M 0) ^ p, hF_all⟩, ⟨K.toReal ^ p, hU_all⟩, hP_lp, hrpow.congr fun m ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [integral_abs_rpow_eq_toReal_rpow ha0 (hP_lp m), ← Real.rpow_mul ENNReal.toReal_nonneg,
    mul_inv_cancel₀ ha0.ne', Real.rpow_one]

private lemma tendsto_zero_of_abs_le_mul_tendsto_zero {f g : ℕ → ℝ} {C : ℝ}
    (hle : ∀ m : ℕ, |f m| ≤ C * g m) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hmul : Tendsto (fun m ↦ C * g m) atTop (𝓝 0) := by simpa only [mul_zero] using hg.const_mul C
  have hneg : Tendsto (fun m ↦ -(C * g m)) atTop (𝓝 0) := by simpa only [neg_zero] using hmul.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hmul
    (fun m ↦ (abs_le.mp (hle m)).1) (fun m ↦ (abs_le.mp (hle m)).2)

private lemma tendsto_pairing_pow_sub_zero {N : ℕ} {α q a b : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hq : 0 < q) (ha : 1 < a) (hb : 1 < b)
    (hsum : 1 / a + 1 / b + ((N : ℝ) - α) / (N : ℝ) = 2)
    {F₀ : ℝ^[N] → ℝ} (hF₀ : MemLp F₀ (ENNReal.ofReal a) volume) {wseq : ℕ → ℝ^[N] → ℝ}
    {w : ℝ^[N] → ℝ} (hV_bdd : ∃ MV : ℝ, ∀ m : ℕ,
      MemLp (fun x ↦ |wseq m x - w x| ^ q) (ENNReal.ofReal b) volume ∧
      (eLpNorm (fun x ↦ |wseq m x - w x| ^ q) (ENNReal.ofReal b) volume).toReal ≤ MV)
    (hw_ae : ∀ᵐ x : ℝ^[N], Tendsto (fun m ↦ wseq m x) atTop (𝓝 (w x))) :
    Tendsto (fun m ↦ choquardBilinearPairing α F₀ (fun x ↦ |wseq m x - w x| ^ q)) atTop (𝓝 0) := by
  obtain ⟨hb', hbb'⟩ := conj_exponent_gt_one_and_sum hb
  obtain ⟨_, _, hconv⟩ := exists_memLp_choquardRieszConv_of_hls hα₀ hαN ha hb hb' hsum hbb'
  have hV_ae : ∀ᵐ x : ℝ^[N], Tendsto (fun m ↦ |wseq m x - w x| ^ q) atTop (𝓝 0) := by
    filter_upwards [hw_ae] with x hx
    simpa [Function.comp_def, Real.zero_rpow hq.ne'] using
      (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.comp
        (by simpa using (hx.sub_const (w x)).abs : Tendsto (fun m ↦ |wseq m x - w x|) atTop (𝓝 0))
  simpa only [choquardBilinearPairing_def] using
    (tendsto_integral_mul_zero_of_bdd_Lp_ae_zero hb hb' hbb' (hconv F₀ hF₀).1 hV_bdd hV_ae).2

/-- **General Two-Exponent Nonlocal Brezis–Lieb Theorem.**
For $0 < \alpha < N$, $p, q > 0$, and $1 < a, b$ with $1 / a + 1 / b + (N - \alpha) / N = 2$, if
$w_m$ is uniformly bounded in $L^{p a}(\mathbb{R}^N) \cap L^{q b}(\mathbb{R}^N)$ and $w_m \to w$
almost everywhere on $\mathbb{R}^N$, then `choquardNonlocalTerm α p q (wseq m) -
choquardNonlocalTerm α p q (wseq m - w)` converges to `choquardNonlocalTerm α p q w`. -/
theorem tendsto_choquardNonlocalTerm_sub_of_hls_bdd {N : ℕ} {α p q a b : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q) (ha : 1 < a) (hb : 1 < b)
    (hsum : 1 / a + 1 / b + ((N : ℝ) - α) / (N : ℝ) = 2) {wseq : ℕ → ℝ^[N] → ℝ} {w : ℝ^[N] → ℝ}
    (hw_pa : ∃ M₁ : ℝ, ∀ m : ℕ, MemLp (wseq m) (ENNReal.ofReal (p * a)) volume ∧
      (eLpNorm (wseq m) (ENNReal.ofReal (p * a)) volume).toReal ≤ M₁)
    (hw_qb : ∃ M₂ : ℝ, ∀ m : ℕ, MemLp (wseq m) (ENNReal.ofReal (q * b)) volume ∧
      (eLpNorm (wseq m) (ENNReal.ofReal (q * b)) volume).toReal ≤ M₂)
    (hw_ae : ∀ᵐ x : ℝ^[N], Tendsto (fun m ↦ wseq m x) atTop (𝓝 (w x))) :
    Tendsto (fun m ↦ choquardNonlocalTerm α p q (wseq m) -
        choquardNonlocalTerm α p q (fun x ↦ wseq m x - w x))
      atTop (𝓝 (choquardNonlocalTerm α p q w)) := by
  obtain ⟨hF₀_lp, _, ⟨MU, hU_all⟩, hP_lp, hP_lim⟩ := power_splitting_estimates hp ha hw_pa hw_ae
  obtain ⟨hG₀_lp, ⟨MG, hG_all⟩, ⟨MV, hV_all⟩, hQ_lp, hQ_lim⟩ :=
    power_splitting_estimates hq hb hw_qb hw_ae
  obtain ⟨Chls, hChls_pos, hls⟩ := exists_choquardBilinearPairing_hls_bound hα₀ hαN ha hb hsum
  let U : ℕ → ℝ^[N] → ℝ := fun m x ↦ |wseq m x - w x| ^ p
  let F₀ : ℝ^[N] → ℝ := fun x ↦ |w x| ^ p
  let P : ℕ → ℝ^[N] → ℝ := fun m x ↦ |wseq m x| ^ p - |wseq m x - w x| ^ p - |w x| ^ p
  let G : ℕ → ℝ^[N] → ℝ := fun m x ↦ |wseq m x| ^ q
  let V : ℕ → ℝ^[N] → ℝ := fun m x ↦ |wseq m x - w x| ^ q
  let G₀ : ℝ^[N] → ℝ := fun x ↦ |w x| ^ q
  let Q : ℕ → ℝ^[N] → ℝ := fun m x ↦ |wseq m x| ^ q - |wseq m x - w x| ^ q - |w x| ^ q
  have hdecomp : ∀ m : ℕ,
      choquardNonlocalTerm α p q (wseq m) -
        choquardNonlocalTerm α p q (fun x ↦ wseq m x - w x) - choquardNonlocalTerm α p q w =
      choquardBilinearPairing α (P m) (G m) +
        choquardBilinearPairing α (fun x ↦ U m x + F₀ x) (Q m) +
        choquardBilinearPairing α F₀ (V m) + choquardBilinearPairing α (U m) G₀ := fun m ↦ by
    have hUF_lp : MemLp (fun x ↦ U m x + F₀ x) (ENNReal.ofReal a) volume := (hU_all m).1.add hF₀_lp
    have hVG_lp : MemLp (fun x ↦ V m x + G₀ x) (ENNReal.ofReal b) volume := (hV_all m).1.add hG₀_lp
    have hF_congr : choquardBilinearPairing α (fun x ↦ |wseq m x| ^ p) (G m) =
        choquardBilinearPairing α (fun x ↦ P m x + (U m x + F₀ x)) (G m) :=
      choquardBilinearPairing_congr_ae α (.of_forall fun _ ↦ by dsimp [P, U, F₀]; ring) .rfl
    have hG_congr : choquardBilinearPairing α (fun x ↦ U m x + F₀ x) (G m) =
        choquardBilinearPairing α (fun x ↦ U m x + F₀ x) (fun x ↦ Q m x + (V m x + G₀ x)) :=
      choquardBilinearPairing_congr_ae α .rfl (.of_forall fun _ ↦ by dsimp [G, Q, V, G₀]; ring)
    have h1 := choquardBilinearPairing_add_left hα₀ hαN ha hb hsum (hP_lp m) hUF_lp (hG_all m).1
    have h2 := choquardBilinearPairing_add_right hα₀ hαN ha hb hsum hUF_lp (hQ_lp m) hVG_lp
    have h3 := choquardBilinearPairing_add_left hα₀ hαN ha hb hsum (hU_all m).1 hF₀_lp hVG_lp
    have h4 := choquardBilinearPairing_add_right hα₀ hαN ha hb hsum (hU_all m).1 (hV_all m).1 hG₀_lp
    have h5 := choquardBilinearPairing_add_right hα₀ hαN ha hb hsum hF₀_lp (hV_all m).1 hG₀_lp
    rw [choquardNonlocalTerm_eq_bilinearPairing, choquardNonlocalTerm_eq_bilinearPairing,
      choquardNonlocalTerm_eq_bilinearPairing]
    change choquardBilinearPairing α (fun x ↦ |wseq m x| ^ p) (G m) -
      choquardBilinearPairing α (U m) (V m) - choquardBilinearPairing α F₀ G₀ = _
    linarith
  have hterm1 : Tendsto (fun m ↦ choquardBilinearPairing α (P m) (G m)) atTop (𝓝 0) :=
    tendsto_zero_of_abs_le_mul_tendsto_zero (C := Chls * MG) (fun m ↦
      ((hls (P m) (G m) (hP_lp m) (hG_all m).1).2.2.2.2.trans
        (mul_le_mul_of_nonneg_left (hG_all m).2
          (mul_nonneg hChls_pos.le ENNReal.toReal_nonneg))).trans_eq (by ring)) hP_lim
  have hterm2 : Tendsto (fun m ↦ choquardBilinearPairing α (fun x ↦ U m x + F₀ x) (Q m))
      atTop (𝓝 0) := by
    set KF : ℝ := MU + (eLpNorm F₀ (ENNReal.ofReal a) volume).toReal
    refine tendsto_zero_of_abs_le_mul_tendsto_zero (C := Chls * KF) (fun m ↦ ?_) hQ_lim
    have hUF_lp : MemLp (fun x ↦ U m x + F₀ x) (ENNReal.ofReal a) volume := (hU_all m).1.add hF₀_lp
    have htri := eLpNorm_add_le (f := U m) (g := F₀) (μ := volume) (ENNReal.one_le_ofReal.mpr ha.le)
    have htoR := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(hU_all m).1.eLpNorm_ne_top, hF₀_lp.eLpNorm_ne_top⟩) htri
    rw [ENNReal.toReal_add (hU_all m).1.eLpNorm_ne_top hF₀_lp.eLpNorm_ne_top] at htoR
    exact (hls _ (Q m) hUF_lp (hQ_lp m)).2.2.2.2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (htoR.trans (add_le_add (hU_all m).2 le_rfl)) hChls_pos.le) ENNReal.toReal_nonneg)
  have hterm3 := tendsto_pairing_pow_sub_zero hα₀ hαN hq ha hb hsum hF₀_lp ⟨MV, hV_all⟩ hw_ae
  have hterm4 : Tendsto (fun m ↦ choquardBilinearPairing α (U m) G₀) atTop (𝓝 0) :=
    (tendsto_pairing_pow_sub_zero hα₀ hαN hp hb ha (by linarith) hG₀_lp ⟨MU, hU_all⟩ hw_ae).congr
      fun m ↦ ((hls (U m) G₀ (hU_all m).1 hG₀_lp).2.2.2.1).symm
  have h0 : Tendsto (fun m ↦ choquardBilinearPairing α (P m) (G m) +
      choquardBilinearPairing α (fun x ↦ U m x + F₀ x) (Q m) +
      choquardBilinearPairing α F₀ (V m) + choquardBilinearPairing α (U m) G₀) atTop (𝓝 0) := by
    simpa using ((hterm1.add hterm2).add hterm3).add hterm4
  simpa only [zero_add, sub_add_cancel] using
    (Filter.Tendsto.congr (fun m ↦ (hdecomp m).symm) h0).add_const (choquardNonlocalTerm α p q w)

/-- **Single-Space Nonlocal Brezis–Lieb Splitting on $L^{N(p + q) / (N + \alpha)}(\mathbb{R}^N)$.**
For $0 < \alpha < N$ and $p, q > 0$ with $\alpha p < N q$ and $\alpha q < N p$, if $w_m$ is
uniformly bounded in $L^{N(p + q) / (N + \alpha)}(\mathbb{R}^N)$ and $w_m \to w$ almost everywhere
on $\mathbb{R}^N$, then `choquardNonlocalTerm α p q (wseq m) -
choquardNonlocalTerm α p q (wseq m - w)` converges to `choquardNonlocalTerm α p q w` (weak
convergence in $L^{N(p + q) / (N + \alpha)}(\mathbb{R}^N)$ when $N(p + q) / (N + \alpha) > 1$ is
already implied by `tendsto_integral_mul_of_bdd_Lp_ae`). -/
theorem lemma2_2_nonlocal_brezis_lieb {N : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    (hαp : α * p < (N : ℝ) * q) (hαq : α * q < (N : ℝ) * p) {wseq : ℕ → ℝ^[N] → ℝ} {w : ℝ^[N] → ℝ}
    (hw_bdd : ∃ M : ℝ, ∀ m : ℕ,
      MemLp (wseq m) (ENNReal.ofReal ((N : ℝ) * (p + q) / ((N : ℝ) + α))) volume ∧
      (eLpNorm (wseq m) (ENNReal.ofReal ((N : ℝ) * (p + q) / ((N : ℝ) + α))) volume).toReal ≤ M)
    (hw_ae : ∀ᵐ x : ℝ^[N], Tendsto (fun m ↦ wseq m x) atTop (𝓝 (w x))) :
    Tendsto (fun m ↦ choquardNonlocalTerm α p q (wseq m) -
        choquardNonlocalTerm α p q (fun x ↦ wseq m x - w x))
      atTop (𝓝 (choquardNonlocalTerm α p q w)) := by
  have hN_pos : 0 < (N : ℝ) := hα₀.trans hαN
  have hNα_pos : 0 < (N : ℝ) + α := add_pos hN_pos hα₀
  have hpq_pos : 0 < p + q := add_pos hp hq
  let a : ℝ := ((N : ℝ) * (p + q)) / (((N : ℝ) + α) * p)
  let b : ℝ := ((N : ℝ) * (p + q)) / (((N : ℝ) + α) * q)
  have ha : 1 < a := by dsimp only [a]; rw [one_lt_div (mul_pos hNα_pos hp)]; linarith
  have hb : 1 < b := by dsimp only [b]; rw [one_lt_div (mul_pos hNα_pos hq)]; linarith
  have hsum : 1 / a + 1 / b + ((N : ℝ) - α) / (N : ℝ) = 2 := by
    dsimp only [a, b]; field_simp [hN_pos.ne', hNα_pos.ne', hpq_pos.ne', hp.ne', hq.ne']; ring
  have hpa : p * a = (N : ℝ) * (p + q) / ((N : ℝ) + α) := by
    dsimp only [a]; field_simp [hNα_pos.ne', hp.ne']
  have hqb : q * b = (N : ℝ) * (p + q) / ((N : ℝ) + α) := by
    dsimp only [b]; field_simp [hNα_pos.ne', hq.ne']
  exact tendsto_choquardNonlocalTerm_sub_of_hls_bdd hα₀ hαN hp hq ha hb hsum
    (by rwa [hpa]) (by rwa [hqb]) hw_ae

private lemma memLp_value_seq_of_h1_bdd {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr1 : 2 < r) (hr2 : r < 2 * (N : ℝ) / ((N : ℝ) - 2))
    {wseq : ℕ → ChoquardH1 N} (hw_bdd : ∃ M : ℝ, ∀ m : ℕ, ‖wseq m‖ ≤ M) :
    ∃ Mr : ℝ, ∀ m : ℕ, MemLp (W1p.value (wseq m)) (ENNReal.ofReal r) volume ∧
      (eLpNorm (W1p.value (wseq m)) (ENNReal.ofReal r) volume).toReal ≤ Mr := by
  have hsub : IsEnergySubcritical N r :=
    isEnergySubcritical_iff.mpr ⟨hN, hr1, fun _ ↦ by rwa [sobolevCriticalExp_def]⟩
  obtain ⟨K, hK⟩ := exists_global_subcritical_eLpNorm_le hN hr1.le hsub.subcritical_gain
  rcases hw_bdd with ⟨M, hM⟩
  have hM0 : 0 ≤ M := (norm_nonneg (wseq 0)).trans (hM 0)
  refine ⟨(K : ℝ) * M, fun m ↦ ?_⟩
  let u₀ : W1p0 volume ⊤Ω[N] 2 := ⟨wseq m, W1p.mem_w1p0Submodule_top (by norm_num) (wseq m)⟩
  have hu₀_norm : ‖u₀‖ = ‖wseq m‖ := Submodule.norm_coe u₀
  have hle : eLpNorm (W1p.value (wseq m)) (ENNReal.ofReal r) volume ≤
      (K : ℝ≥0∞) * ENNReal.ofReal M := (hK u₀).trans (by rw [hu₀_norm]; gcongr; exact hM m)
  have hfin : (K : ℝ≥0∞) * ENNReal.ofReal M < ∞ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  have htoR := ENNReal.toReal_mono hfin.ne hle
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hM0] at htoR
  exact ⟨memLp_iff.mpr (hle.trans_lt hfin), htoR⟩

/-- **Whole-Space $H^1(\mathbb{R}^N)$ Nonlocal Brezis–Lieb Corollary.**
Under `IsAdmissibleChoquardExponents N α p q`, for any bounded sequence $w_m$ in $H^1(\mathbb{R}^N)$
whose values converge almost everywhere to $w \in H^1(\mathbb{R}^N)$, `choquardNonlocalTerm α p q
(W1p.value (wseq m)) - choquardNonlocalTerm α p q (W1p.value (wseq m - w))` converges to
`choquardNonlocalTerm α p q (W1p.value w)`. -/
theorem tendsto_choquardNonlocalTerm_sub_of_h1_bdd {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) {wseq : ℕ → ChoquardH1 N} {w : ChoquardH1 N}
    (hw_bdd : ∃ M : ℝ, ∀ m : ℕ, ‖wseq m‖ ≤ M)
    (hw_ae : ∀ᵐ x : ℝ^[N], Tendsto (fun m ↦ W1p.value (wseq m) x) atTop (𝓝 (W1p.value w x))) :
    Tendsto (fun m ↦ choquardNonlocalTerm α p q (W1p.value (wseq m)) -
        choquardNonlocalTerm α p q (W1p.value (wseq m - w)))
      atTop (𝓝 (choquardNonlocalTerm α p q (W1p.value w))) := by
  obtain ⟨a, b, ha, hb, hsum, hpa1, hpa2, hqb1, hqb2⟩ := exists_hls_sobolev_exponents h
  have hlim := tendsto_choquardNonlocalTerm_sub_of_hls_bdd
    h.alpha_pos h.alpha_lt_dim h.p_pos h.q_pos ha hb hsum
    (memLp_value_seq_of_h1_bdd h.one_le_dim hpa1 hpa2 hw_bdd)
    (memLp_value_seq_of_h1_bdd h.one_le_dim hqb1 hqb2 hw_bdd) hw_ae
  refine hlim.congr fun m ↦ ?_
  have hsub_ae : (W1p.value (wseq m - w) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value (wseq m) x - W1p.value w x := by
    simpa only [Opens.coe_top, Measure.restrict_univ, Pi.sub_def] using W1p.value_sub_ae (wseq m) w
  rw [choquardNonlocalTerm_congr_ae α p q hsub_ae.symm]

end NonlocalBrezisLieb

/-! ### 4. Counterexample to unconstrained single-space nonlocal Brezis–Lieb splitting -/

section Counterexample

private def ceBase : ℝ^[3] → ℝ := (ball (0 : ℝ^[3]) 1).indicator (fun _ ↦ 1)
private def ceRadius (m : ℕ) : ℝ := ((m : ℝ) + 2)⁻¹
private def ceAmp (m : ℕ) : ℝ := ((m : ℝ) + 2) ^ ((5 : ℝ) / 7)
private def ceBall (m : ℕ) : Set ℝ^[3] := ball (0 : ℝ^[3]) (ceRadius m)
private def ceSpike (m : ℕ) : ℝ^[3] → ℝ := (ceBall m).indicator (fun _ ↦ ceAmp m)
private def ceSeq (m : ℕ) (x : ℝ^[3]) : ℝ := ceBase x + ceSpike m x

private lemma ceRadius_pos (m : ℕ) : 0 < ceRadius m := inv_pos.mpr (by positivity)
private lemma ceAmp_pos (m : ℕ) : 0 < ceAmp m := Real.rpow_pos_of_pos (by positivity) _
private lemma isAdmissible_three_two_five_two : IsAdmissibleChoquardExponents 3 2 5 2 := by
  rw [isAdmissibleChoquardExponents_iff]; norm_num

private lemma ceRadius_le_half (m : ℕ) : ceRadius m ≤ 1 / 2 := by
  dsimp only [ceRadius]; rw [one_div]
  exact inv_anti₀ zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma ceBall_subset_unitBall (m : ℕ) : ceBall m ⊆ ball (0 : ℝ^[3]) 1 :=
  ball_subset_ball ((ceRadius_le_half m).trans (by norm_num))

private lemma volume_ceBall_eq (m : ℕ) :
    volume (ceBall m) = ENNReal.ofReal (ceRadius m ^ 3) * volume (ball (0 : ℝ^[3]) 1) := by
  simpa only [ceBall, finrank_euclideanSpace_fin] using
    Measure.addHaar_ball_of_pos (volume : Measure ℝ^[3]) (0 : ℝ^[3]) (ceRadius_pos m)

private lemma ceBase_memLp_and_seq_bdd :
    let s : ℝ := (21 : ℝ) / 5
    MemLp ceBase (ENNReal.ofReal s) volume ∧
    ∃ M : ℝ, ∀ m : ℕ, MemLp (ceSeq m) (ENNReal.ofReal s) volume ∧
      (eLpNorm (ceSeq m) (ENNReal.ofReal s) volume).toReal ≤ M := by
  intro s; set ps : ℝ≥0∞ := ENNReal.ofReal s; set V1 : ℝ≥0∞ := volume (ball (0 : ℝ^[3]) 1)
  have hs_pos : 0 < s := by norm_num [s]
  have hs_inv_nn : 0 ≤ 1 / s := div_nonneg zero_le_one hs_pos.le
  have hps0 : ps ≠ 0 := (ENNReal.ofReal_pos.mpr hs_pos).ne'
  have hps_top : ps ≠ ∞ := ENNReal.ofReal_ne_top
  have hps1 : 1 ≤ ps := ENNReal.one_le_ofReal.mpr (by norm_num [s])
  have hps_toR : ps.toReal = s := ENNReal.toReal_ofReal hs_pos.le
  have hB1_lt : V1 ^ (1 / s) < ∞ := ENNReal.rpow_lt_top_of_nonneg hs_inv_nn measure_ball_lt_top.ne
  have hw_norm : eLpNorm ceBase ps volume = V1 ^ (1 / s) := by
    rw [ceBase, eLpNorm_indicator_const (s := ball (0 : ℝ^[3]) 1)
      measurableSet_ball.nullMeasurableSet hps0 hps_top]; simp [hps_toR, V1]
  have hw_lp : MemLp ceBase ps volume := memLp_iff.mpr (hw_norm.trans_lt hB1_lt)
  have htop : 2 * V1 ^ (1 / s) < ∞ := ENNReal.mul_lt_top (by simp) hB1_lt
  refine ⟨hw_lp, (2 * V1 ^ (1 / s)).toReal, fun m ↦ ?_⟩
  have hg_norm : eLpNorm (ceSpike m) ps volume = V1 ^ (1 / s) := by
    rw [ceSpike, eLpNorm_indicator_const (s := ceBall m)
      measurableSet_ball.nullMeasurableSet hps0 hps_top, volume_ceBall_eq m, hps_toR,
      ENNReal.mul_rpow_of_nonneg _ _ hs_inv_nn, ← mul_assoc]
    have hprod_one : ‖ceAmp m‖ₑ * ENNReal.ofReal (ceRadius m ^ 3) ^ (1 / s) = 1 := by
      have ht : 0 < (m : ℝ) + 2 := by positivity
      have ha_nn : 0 ≤ ceAmp m := (ceAmp_pos m).le
      have hr_nn : 0 ≤ ceRadius m ^ 3 := pow_nonneg (ceRadius_pos m).le 3
      rw [Real.eNorm_of_nonneg ha_nn, ENNReal.ofReal_rpow_of_nonneg hr_nn hs_inv_nn,
        ← ENNReal.ofReal_mul ha_nn]
      have hpow_s : (ceAmp m * (ceRadius m ^ 3) ^ (1 / s)) ^ s = 1 := by
        rw [Real.mul_rpow ha_nn (Real.rpow_nonneg hr_nn _), ← Real.rpow_mul hr_nn,
          one_div_mul_cancel hs_pos.ne', Real.rpow_one, ceAmp, ← Real.rpow_mul ht.le,
          show (5 : ℝ) / 7 * s = ((3 : ℕ) : ℝ) by norm_num [s], Real.rpow_natCast, ceRadius,
          inv_pow, mul_inv_cancel₀ (pow_ne_zero 3 ht.ne')]
      have hbase_pos : 0 < ceAmp m * (ceRadius m ^ 3) ^ (1 / s) :=
        mul_pos (ceAmp_pos m) (Real.rpow_pos_of_pos (pow_pos (ceRadius_pos m) 3) _)
      have h1 := congrArg (fun t : ℝ ↦ t ^ (1 / s)) hpow_s
      rw [← Real.rpow_mul hbase_pos.le, mul_one_div_cancel hs_pos.ne', Real.rpow_one,
        Real.one_rpow] at h1
      rw [h1, ENNReal.ofReal_one]
    rw [hprod_one, one_mul]
  have hseq_le : eLpNorm (ceSeq m) ps volume ≤ 2 * V1 ^ (1 / s) :=
    (eLpNorm_add_le (f := ceBase) (g := ceSpike m) hps1).trans_eq
      (by rw [hw_norm, hg_norm, two_mul])
  exact ⟨hw_lp.add (memLp_iff.mpr (hg_norm.trans_lt hB1_lt)), ENNReal.toReal_mono htop.ne hseq_le⟩

private lemma ceSeq_ae_tendsto :
    ∀ᵐ x : ℝ^[3], Tendsto (fun m ↦ ceSeq m x) atTop (𝓝 (ceBase x)) := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ^[3]))] with x hx0
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ‖x‖⁻¹
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m₀] with m hm
  have hm_gt : ‖x‖⁻¹ < (m : ℝ) + 2 := by linarith [hm₀, (Nat.cast_le (α := ℝ)).mpr hm]
  have hx_not : x ∉ ceBall m := by
    rw [ceBall, mem_ball_zero_iff, not_lt]
    exact ((inv_lt_comm₀ hx_pos (by positivity)).mp hm_gt).le
  simp [ceSeq, ceSpike, hx_not]

private lemma ce_all_prod_integrable :
    Integrable (fun z : ℝ^[3] × ℝ^[3] ↦
      choquardRieszKernel 3 2 (z.1 - z.2) * |ceBase z.2| ^ (5 : ℝ) * |ceBase z.1| ^ (2 : ℝ))
      (volume.prod volume) ∧
    ∀ m : ℕ,
      Integrable (fun z : ℝ^[3] × ℝ^[3] ↦
        choquardRieszKernel 3 2 (z.1 - z.2) *
          |ceSeq m z.2| ^ (5 : ℝ) * |ceSeq m z.1| ^ (2 : ℝ)) (volume.prod volume) ∧
      Integrable (fun z : ℝ^[3] × ℝ^[3] ↦
        choquardRieszKernel 3 2 (z.1 - z.2) *
          |ceSeq m z.2 - ceBase z.2| ^ (5 : ℝ) * |ceSeq m z.1 - ceBase z.1| ^ (2 : ℝ))
        (volume.prod volume) := by
  obtain ⟨a, b, ha, hb, hsum, _, _, _, _⟩ :=
    exists_hls_sobolev_exponents isAdmissible_three_two_five_two
  obtain ⟨_, _, hls⟩ := exists_choquardBilinearPairing_hls_bound
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < (3 : ℝ)) ha hb hsum
  have hpow_base : ∀ r : ℝ, r ≠ 0 → (fun x ↦ |ceBase x| ^ r) = ceBase := fun r hr ↦ by
    funext x; by_cases hx : x ∈ ball (0 : ℝ^[3]) 1 <;> simp [ceBase, hx, Real.zero_rpow hr]
  have hbase_lp : ∀ r : ℝ, MemLp ceBase (ENNReal.ofReal r) volume := fun _ ↦
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne)
  have hw_int := (hls _ _ ((hpow_base 5 (by norm_num)).symm ▸ hbase_lp a)
    ((hpow_base 2 (by norm_num)).symm ▸ hbase_lp b)).1
  have hb_nn : ∀ x, 0 ≤ ceBase x := fun x ↦ by
    by_cases hx : x ∈ ball (0 : ℝ^[3]) 1 <;> simp [ceBase, hx]
  have hdom : ∀ (f : ℝ^[3] → ℝ) (K : ℝ), Measurable f → 0 ≤ K → (∀ x, |f x| ≤ K * ceBase x) →
      Integrable (fun z : ℝ^[3] × ℝ^[3] ↦
        choquardRieszKernel 3 2 (z.1 - z.2) * |f z.2| ^ (5 : ℝ) * |f z.1| ^ (2 : ℝ))
        (volume.prod volume) := by
    intro f K hf_m hK hf_le
    have hk_m : Measurable fun z : ℝ^[3] × ℝ^[3] ↦ choquardRieszKernel 3 2 (z.1 - z.2) := by
      rw [funext fun z : ℝ^[3] × ℝ^[3] ↦ choquardRieszKernel_def 3 2 (z.1 - z.2)]; fun_prop
    have hm : Measurable fun z : ℝ^[3] × ℝ^[3] ↦
        choquardRieszKernel 3 2 (z.1 - z.2) * |f z.2| ^ (5 : ℝ) * |f z.1| ^ (2 : ℝ) :=
      (hk_m.mul (((hf_m.comp measurable_snd).norm).pow_const 5)).mul
        (((hf_m.comp measurable_fst).norm).pow_const 2)
    have hpow_le : ∀ (x : ℝ^[3]) {r : ℝ}, 0 ≤ r → |f x| ^ r ≤ K ^ r * |ceBase x| ^ r :=
      fun x {r} hr ↦ (Real.rpow_le_rpow (abs_nonneg _) (hf_le x) hr).trans_eq
        (by rw [Real.mul_rpow hK (hb_nn x), abs_of_nonneg (hb_nn x)])
    refine (hw_int.const_mul (K ^ (5 : ℝ) * K ^ (2 : ℝ))).mono' hm.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    have hk_nn := choquardRieszKernel_nonneg (N := 3) (α := 2) (by norm_num) (by norm_num)
      (z.1 - z.2)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hk_nn (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_nonneg (abs_nonneg _) _))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hpow_le z.2 (by norm_num)) hk_nn)
      (hpow_le z.1 (by norm_num)) (Real.rpow_nonneg (abs_nonneg _) _)
      (mul_nonneg hk_nn (by positivity))).trans_eq (by ring)
  refine ⟨hw_int, fun m ↦ ?_⟩
  have hw_m : Measurable ceBase := measurable_const.indicator measurableSet_ball
  have hsp_m : Measurable (ceSpike m) := measurable_const.indicator measurableSet_ball
  have hsp_le : ∀ x, |ceSpike m x| ≤ ceAmp m * ceBase x := fun x ↦ by
    by_cases hx : x ∈ ceBall m
    · simp [ceSpike, ceBase, hx, ceBall_subset_unitBall m hx, abs_of_pos (ceAmp_pos m)]
    · simp [ceSpike, hx, mul_nonneg (ceAmp_pos m).le (hb_nn x)]
  refine ⟨hdom (ceSeq m) (1 + ceAmp m) (hw_m.add hsp_m) (add_nonneg zero_le_one (ceAmp_pos m).le)
    fun x ↦ ?_, hdom (fun x ↦ ceSeq m x - ceBase x) (ceAmp m) ((hw_m.add hsp_m).sub hw_m)
    (ceAmp_pos m).le fun x ↦ by simpa only [ceSeq, add_sub_cancel_left] using hsp_le x⟩
  have hs : ceSeq m x = ceBase x + ceSpike m x := rfl
  rw [hs, add_mul, one_mul]
  exact (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg (hb_nn x))) (hsp_le x))

private lemma ce_shell_measureReal_pos :
    0 < volume.real (ball (0 : ℝ^[3]) 1 \ ball (0 : ℝ^[3]) (1 / 2)) := by
  set B1 : Set ℝ^[3] := ball 0 1; set Bh : Set ℝ^[3] := ball 0 (1 / 2)
  have hV1_pos : 0 < volume.real B1 :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hVh : volume.real Bh = (1 / 8 : ℝ) * volume.real B1 := by
    have hh := Measure.addHaar_ball_of_pos (volume : Measure ℝ^[3]) (0 : ℝ^[3])
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [finrank_euclideanSpace_fin] at hh
    rw [measureReal_def, hh, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ← measureReal_def]; ring
  have hsh_lt : volume (B1 \ Bh) < ∞ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
  refine ENNReal.toReal_pos (fun h0 ↦ ?_) hsh_lt.ne
  have hunion : B1 ⊆ Bh ∪ (B1 \ Bh) := fun x hx ↦
    (em (x ∈ Bh)).elim Or.inl fun h ↦ Or.inr ⟨hx, h⟩
  have hle : volume B1 ≤ volume Bh :=
    (measure_mono hunion).trans ((measure_union_le _ _).trans_eq (by rw [h0, add_zero]))
  have hle_real : volume.real B1 ≤ volume.real Bh := by
    rw [measureReal_def, measureReal_def]; exact ENNReal.toReal_mono measure_ball_lt_top.ne hle
  linarith

private lemma ce_nonlocal_diff_lower_bound (m : ℕ) :
    let shell : Set ℝ^[3] := ball (0 : ℝ^[3]) 1 \ ball (0 : ℝ^[3]) (1 / 2)
    rieszNormConst 3 2 * (1 / 2 : ℝ) * volume.real shell *
        volume.real (ball (0 : ℝ^[3]) 1) * (((m : ℝ) + 2) ^ ((4 : ℝ) / 7)) ≤
      choquardNonlocalTerm 2 5 2 (ceSeq m) -
        choquardNonlocalTerm 2 5 2 (fun x ↦ ceSeq m x - ceBase x) := by
  intro shell; obtain ⟨hseq_int, hdiff_int⟩ := ce_all_prod_integrable.2 m
  rw [choquardNonlocalTerm_eq_bilinearPairing, choquardNonlocalTerm_eq_bilinearPairing,
    choquardBilinearPairing_eq_integral_prod hseq_int,
    choquardBilinearPairing_eq_integral_prod hdiff_int, ← integral_sub hseq_int hdiff_int]
  let D : ℝ^[3] × ℝ^[3] → ℝ := fun z ↦
    choquardRieszKernel 3 2 (z.1 - z.2) * |ceSeq m z.2| ^ (5 : ℝ) * |ceSeq m z.1| ^ (2 : ℝ) -
      choquardRieszKernel 3 2 (z.1 - z.2) *
        |ceSeq m z.2 - ceBase z.2| ^ (5 : ℝ) * |ceSeq m z.1 - ceBase z.1| ^ (2 : ℝ)
  have hD_int : Integrable D (volume.prod volume) := hseq_int.sub hdiff_int
  have hD_nn : ∀ z : ℝ^[3] × ℝ^[3], 0 ≤ D z := fun z ↦ by
    have hk_nn := choquardRieszKernel_nonneg (N := 3) (α := 2) (by norm_num) (by norm_num)
      (z.1 - z.2)
    have hle_abs : ∀ x : ℝ^[3], |ceSeq m x - ceBase x| ≤ |ceSeq m x| := fun x ↦ by
      have hb_nn : 0 ≤ ceBase x := by by_cases hx : x ∈ ball (0 : ℝ^[3]) 1 <;> simp [ceBase, hx]
      have hs_nn : 0 ≤ ceSpike m x := by
        by_cases hx : x ∈ ceBall m <;> simp [ceSpike, hx, (ceAmp_pos m).le]
      have hs : ceSeq m x = ceBase x + ceSpike m x := rfl
      rw [hs, add_sub_cancel_left, abs_of_nonneg hs_nn, abs_of_nonneg (add_nonneg hb_nn hs_nn)]
      exact le_add_of_nonneg_left hb_nn
    have hp_le := Real.rpow_le_rpow (abs_nonneg _) (hle_abs z.2) (by norm_num : (0 : ℝ) ≤ 5)
    have hq_le := Real.rpow_le_rpow (abs_nonneg _) (hle_abs z.1) (by norm_num : (0 : ℝ) ≤ 2)
    have hmul_le := mul_le_mul (mul_le_mul_of_nonneg_left hp_le hk_nn) hq_le
      (Real.rpow_nonneg (abs_nonneg _) _) (mul_nonneg hk_nn (Real.rpow_nonneg (abs_nonneg _) _))
    dsimp only [D]; linarith
  let T : Set (ℝ^[3] × ℝ^[3]) := shell ×ˢ ceBall m
  have hT_meas : MeasurableSet T :=
    (measurableSet_ball.diff measurableSet_ball).prod measurableSet_ball
  have hT_vol : (volume.prod volume) T = volume shell * volume (ceBall m) :=
    Measure.prod_prod shell (ceBall m)
  have hT_fin : (volume.prod volume) T < ∞ := by
    rw [hT_vol]
    exact ENNReal.mul_lt_top ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top)
      measure_ball_lt_top
  let L : ℝ := rieszNormConst 3 2 * (1 / 2 : ℝ) * ceAmp m ^ (5 : ℝ)
  have hD_lb : ∀ z ∈ T, L ≤ D z := by
    rintro z ⟨⟨hz1_in, hz1_out⟩, hz2_in⟩
    have hz1_norm_lt : ‖z.1‖ < 1 := mem_ball_zero_iff.mp hz1_in
    have hz1_norm_ge : 1 / 2 ≤ ‖z.1‖ := not_lt.mp (hz1_out ∘ mem_ball_zero_iff.mpr)
    have hz2_half : ‖z.2‖ < 1 / 2 := (mem_ball_zero_iff.mp hz2_in).trans_le (ceRadius_le_half m)
    have hz1_not_ce : z.1 ∉ ceBall m := by
      rw [ceBall, mem_ball_zero_iff, not_lt]; exact (ceRadius_le_half m).trans hz1_norm_ge
    have hdist_pos : 0 < ‖z.1 - z.2‖ := by
      linarith [norm_sub_norm_le z.1 z.2, le_abs_self (‖z.1‖ - ‖z.2‖)]
    have hk_lb : rieszNormConst 3 2 * (1 / 2 : ℝ) ≤ choquardRieszKernel 3 2 (z.1 - z.2) := by
      rw [choquardRieszKernel_def, show (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      refine mul_le_mul_of_nonneg_left ?_ (rieszNormConst_nonneg (by norm_num) (by norm_num))
      rw [one_div]; exact inv_anti₀ hdist_pos (by linarith [norm_sub_le z.1 z.2])
    have hseq_z1 : ceSeq m z.1 = 1 := by simp [ceSeq, ceBase, ceSpike, hz1_in, hz1_not_ce]
    have hdiff_z1 : ceSeq m z.1 - ceBase z.1 = 0 := by simp [ceSeq, ceSpike, hz1_not_ce]
    have hp_lb : ceAmp m ^ (5 : ℝ) ≤ |ceSeq m z.2| ^ (5 : ℝ) := by
      have hval : ceSeq m z.2 = 1 + ceAmp m := by
        simp [ceSeq, ceBase, ceSpike, ceBall_subset_unitBall m hz2_in, hz2_in]
      refine Real.rpow_le_rpow (ceAmp_pos m).le ?_ (by norm_num)
      rw [hval, abs_of_pos (by linarith [ceAmp_pos m])]; linarith
    dsimp only [D, L]; rw [hdiff_z1, hseq_z1]
    simp only [abs_one, Real.one_rpow, mul_one, abs_zero,
      Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), mul_zero, sub_zero]
    exact mul_le_mul hk_lb hp_lb (Real.rpow_nonneg (ceAmp_pos m).le _)
      (choquardRieszKernel_nonneg (by norm_num) (by norm_num) _)
  have hT_real : (volume.prod volume).real T =
      volume.real shell * (ceRadius m ^ 3 * volume.real (ball (0 : ℝ^[3]) 1)) := by
    rw [measureReal_def, hT_vol, ENNReal.toReal_mul, ← measureReal_def, volume_ceBall_eq m,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (ceRadius_pos m).le 3),
      ← measureReal_def]
  have hscale : ceRadius m ^ 3 * ceAmp m ^ (5 : ℝ) = ((m : ℝ) + 2) ^ ((4 : ℝ) / 7) := by
    have ht : 0 < (m : ℝ) + 2 := by positivity
    have h1 : ceRadius m ^ 3 = ((m : ℝ) + 2) ^ (-3 : ℝ) := by
      rw [ceRadius, inv_pow, ← Real.rpow_natCast ((m : ℝ) + 2) 3, ← Real.rpow_neg ht.le]; norm_num
    have h2 : ceAmp m ^ (5 : ℝ) = ((m : ℝ) + 2) ^ ((25 : ℝ) / 7) := by
      rw [ceAmp, ← Real.rpow_mul ht.le]; norm_num
    rw [h1, h2, ← Real.rpow_add ht]; norm_num
  calc rieszNormConst 3 2 * (1 / 2 : ℝ) * volume.real shell *
        volume.real (ball (0 : ℝ^[3]) 1) * (((m : ℝ) + 2) ^ ((4 : ℝ) / 7))
      = (volume.prod volume).real T * L := by rw [hT_real, ← hscale]; dsimp only [L]; ring
    _ = ∫ _ in T, L ∂(volume.prod volume) := by simp [smul_eq_mul]
    _ ≤ ∫ z in T, D z ∂(volume.prod volume) :=
          setIntegral_mono_on (integrableOn_const (hs := hT_fin.ne)) hD_int.integrableOn
            hT_meas hD_lb
    _ ≤ ∫ z, D z ∂(volume.prod volume) := setIntegral_le_integral hD_int (.of_forall hD_nn)

/-- **Counterexample to unconstrained single-space nonlocal Brezis–Lieb splitting.**
At $(N, \alpha, p, q) = (3, 2, 5, 2)$ (`IsAdmissibleChoquardExponents 3 2 5 2`, $s = 21 / 5$,
$s' = 21 / 16$, violating $\alpha p < N q$), there exist $w_m$ uniformly bounded in
$L^s(\mathbb{R}^3)$ and $w \in L^s(\mathbb{R}^3)$ with $w_m \rightharpoonup w$ weakly in
$L^s(\mathbb{R}^3)$, $w_m \to w$ almost everywhere on $\mathbb{R}^3$, and integrable two-point
Choquard integrands for $w$, $w_m$, and $w_m - w$, yet `choquardNonlocalTerm α p q (wseq m) -
choquardNonlocalTerm α p q (wseq m - w)` fails to converge to `choquardNonlocalTerm α p q w`. -/
theorem exists_counterexample_lemma2_2 :
    ∃ (N : ℕ) (α p q : ℝ) (wseq : ℕ → ℝ^[N] → ℝ) (w : ℝ^[N] → ℝ),
      IsAdmissibleChoquardExponents N α p q ∧
      (let s : ℝ := (N : ℝ) * (p + q) / ((N : ℝ) + α); let s' : ℝ := s / (s - 1)
       1 < s ∧ 1 < s' ∧ 1 / s + 1 / s' = 1 ∧
       (∃ M : ℝ, ∀ m : ℕ, MemLp (wseq m) (ENNReal.ofReal s) volume ∧
         (eLpNorm (wseq m) (ENNReal.ofReal s) volume).toReal ≤ M) ∧
       MemLp w (ENNReal.ofReal s) volume ∧
       (∀ g : ℝ^[N] → ℝ, MemLp g (ENNReal.ofReal s') volume →
         Tendsto (fun m ↦ ∫ x, g x * wseq m x) atTop (𝓝 (∫ x, g x * w x))) ∧
       (∀ᵐ x : ℝ^[N], Tendsto (fun m ↦ wseq m x) atTop (𝓝 (w x))) ∧
       Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
         choquardRieszKernel N α (z.1 - z.2) * |w z.2| ^ p * |w z.1| ^ q) (volume.prod volume) ∧
       (∀ m : ℕ,
         Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
           choquardRieszKernel N α (z.1 - z.2) * |wseq m z.2| ^ p * |wseq m z.1| ^ q)
           (volume.prod volume) ∧
         Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
           choquardRieszKernel N α (z.1 - z.2) *
             |wseq m z.2 - w z.2| ^ p * |wseq m z.1 - w z.1| ^ q) (volume.prod volume)) ∧
       ¬ Tendsto (fun m ↦ choquardNonlocalTerm α p q (wseq m) -
           choquardNonlocalTerm α p q (fun x ↦ wseq m x - w x))
         atTop (𝓝 (choquardNonlocalTerm α p q w))) := by
  refine ⟨3, 2, 5, 2, ceSeq, ceBase, isAdmissible_three_two_five_two, ?_⟩
  dsimp only
  have hs_eq : ((3 : ℕ) : ℝ) * (5 + 2) / (((3 : ℕ) : ℝ) + 2) = (21 : ℝ) / 5 := by norm_num
  rw [hs_eq]
  have hs1 : (1 : ℝ) < (21 : ℝ) / 5 := by norm_num
  obtain ⟨hs'1, hss'⟩ := conj_exponent_gt_one_and_sum hs1
  obtain ⟨hw_lp, hw_bdd⟩ := ceBase_memLp_and_seq_bdd
  have hw_ae := ceSeq_ae_tendsto
  have hweak := (tendsto_integral_mul_of_bdd_Lp_ae hs1 hs'1 hss' hw_bdd hw_ae).2
  obtain ⟨hw_prod, hall_prod⟩ := ce_all_prod_integrable
  refine ⟨hs1, hs'1, hss', hw_bdd, hw_lp, fun g hg ↦ (hweak g hg).2.2, hw_ae,
    hw_prod, hall_prod, fun hlim ↦ ?_⟩
  set shell : Set ℝ^[3] := ball (0 : ℝ^[3]) 1 \ ball (0 : ℝ^[3]) (1 / 2)
  set c₀ : ℝ := rieszNormConst 3 2 * (1 / 2 : ℝ) * volume.real shell *
    volume.real (ball (0 : ℝ^[3]) 1)
  have hc₀_pos : 0 < c₀ := by
    have hk : 0 < rieszNormConst 3 2 := rieszNormConst_pos (by norm_num) (by norm_num)
    have hsh : 0 < volume.real shell := ce_shell_measureReal_pos
    have hb1 : 0 < volume.real (ball (0 : ℝ^[3]) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : ℝ^[3]) one_pos).ne' measure_ball_lt_top.ne
    dsimp only [c₀]; positivity
  set L₀ : ℝ := choquardNonlocalTerm 2 5 2 ceBase
  have hev := hlim.eventually (gt_mem_nhds (lt_add_one L₀))
  have hrpow_top : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2) ^ ((4 : ℝ) / 7)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 7)).comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hmul_top := Tendsto.const_mul_atTop hc₀_pos hrpow_top
  obtain ⟨m, hm_lt, hm_gt⟩ := (hev.and (hmul_top.eventually_gt_atTop (L₀ + 1))).exists
  have hlb := ce_nonlocal_diff_lower_bound m
  dsimp only [c₀, shell] at hm_gt hlb
  linarith

end Counterexample

end Papers.arxiv_1706_00706
