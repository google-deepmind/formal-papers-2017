module

public import Papers.arxiv_1711_05418.UncertaintyL2Local

import Papers.arxiv_1711_05418.SchattenCriteria
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

/-!
# Gap Uncertainty Principle: Orthonormal Sequences and Support-Complement Witness

Strong uncertainty preliminaries on $L^2(\Omega, \mu)$ for Fourier-like integral transforms,
proved under standard Lean axioms:
1. Dilation-generated orthonormal sequences `{D_{2^{-n}} f}` supported on disjoint dyadic annuli
   with constant weighted $L^2$ dispersion product, plus an explicit smooth radial Schwartz
   witness for the Euclidean Fourier transform
   (`exists_orthonormal_seq_bdd_dispersion_product_euclidean`).
2. Existence of nonzero (and unit-norm) $L^2(\Omega, \mu)$ functions supported in $S^c$ whose
   transform is supported in $F^c$ whenever $\mu(S), \mu(F) < \infty$
   (`exists_nonzero_support_compl`, `exists_unit_support_compl`).

## Main declarations

* `FourierLikeTransform.dilatedSeq`, `FourierLikeTransform.norm_dilatedSeq`,
  `FourierLikeTransform.dilatedSeq_support`, `FourierLikeTransform.orthonormal_dilatedSeq`,
  `FourierLikeTransform.transform_dilatedSeq`, `FourierLikeTransform.weightedL2ENorm_dilatedSeq`,
  `FourierLikeTransform.weightedL2ENorm_transform_dilatedSeq`,
  `FourierLikeTransform.weightedL2ENorm_mul_transform_dilatedSeq`.
* `Papers.arxiv_1711_05418.exists_orthonormal_seq_bdd_dispersion_product_euclidean`.
* `FourierLikeTransform.exists_nonzero_support_compl`,
  `FourierLikeTransform.exists_unit_support_compl`.

## Source correspondence

Formalized from S. Ghobber, *Fourier-like multipliers and applications for integral operators*
(`arXiv:1711.05418v1`), Section 5.2.3 (orthonormal sequence construction and Lemma 5.12 at
`main.tex:1679-1682`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace ComplexInnerProductSpace
  SchwartzMap FourierTransform

namespace Papers.arxiv_1711_05418

/-! ### 1. Dyadic Orthonormal Sequence with Bounded Dispersion Product -/

namespace FourierLikeTransform

section OrthonormalSequence

variable {d : ℕ} (T : FourierLikeTransform d)

private lemma dilationOp_congr {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (h : t₁ = t₂)
    (f : Lp ℂ 2 T.hcm.measure) : T.dilationOp ht₁ f = T.dilationOp ht₂ f := by
  subst h; rfl

private lemma quasiMeasurePreserving_smul_local {t : ℝ} (ht : 0 < t) :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ t • x)
      T.hcm.measure T.hcm.measure := by
  refine ⟨(Homeomorph.smulOfNeZero t ht.ne').measurableEmbedding.measurable.aemeasurable, ?_⟩
  rw [T.hcm.map_smul_eq ht]; exact Measure.AbsolutelyContinuous.smul_left .rfl _

private lemma timeLimitingOp_eq_self_of_ae {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) {f : Lp ℂ 2 T.hcm.measure}
    (hf : ∀ᵐ x ∂T.hcm.measure, x ∉ S → (f : EuclideanSpace ℝ (Fin d) → ℂ) x = 0) :
    timeLimitingOp T.hcm.measure S hS f = f := by
  apply Lp.ext
  filter_upwards [coeFn_timeLimitingOp T.hcm.measure S hS f, hf] with x h1 h2
  rw [h1]; by_cases hx : x ∈ S <;> simp [hx, h2]

private lemma ae_zero_compl_of_timeLimitingOp_eq_self {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) {f : Lp ℂ 2 T.hcm.measure}
    (hf : timeLimitingOp T.hcm.measure S hS f = f) :
    ∀ᵐ x ∂T.hcm.measure, x ∉ S → (f : EuclideanSpace ℝ (Fin d) → ℂ) x = 0 := by
  filter_upwards [coeFn_timeLimitingOp T.hcm.measure S hS f] with x hx hxS
  rw [hf] at hx; simpa [Set.indicator_of_notMem hxS] using hx

/-- The dyadically scaled sequence $f_n = D_{2^{-n}} f$ in $L^2(\Omega, \mu)$. -/
def dilatedSeq (f : Lp ℂ 2 T.hcm.measure) (n : ℕ) : Lp ℂ 2 T.hcm.measure :=
  T.dilationOp (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ))) f

theorem dilatedSeq_def (f : Lp ℂ 2 T.hcm.measure) (n : ℕ) :
    T.dilatedSeq f n = T.dilationOp (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ))) f := by
  rw [dilatedSeq]

/-- The dilation sequence preserves $L^2$ norms: $\|f_n\|_{2,\mu} = \|f\|_{2,\mu}$. -/
@[simp] theorem norm_dilatedSeq (f : Lp ℂ 2 T.hcm.measure) (n : ℕ) :
    ‖T.dilatedSeq f n‖ = ‖f‖ :=
  (T.dilationOp _).norm_map f

private lemma mem_dyadic_annulus_iff (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (2 : ℝ) ^ (n : ℤ) • x ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ Metric.ball 0 1 ↔
      x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((2 : ℝ) ^ (-(n : ℤ) + 1)) \
        Metric.ball 0 ((2 : ℝ) ^ (-(n : ℤ))) := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ (n : ℤ) := by positivity
  have hmul_lt (r : ℝ) : (2 : ℝ) ^ (n : ℤ) * ‖x‖ < r ↔ ‖x‖ < (2 : ℝ) ^ (-(n : ℤ)) * r := by
    rw [← lt_div_iff₀' h2n, div_eq_inv_mul, zpow_neg]
  simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg h2n.le]
  rw [hmul_lt 2, hmul_lt 1, mul_one, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- If $f$ is supported in the annulus $B(0, 2) \setminus B(0, 1)$, then $f_n = D_{2^{-n}} f$ is
supported in $B(0, 2^{-n+1}) \setminus B(0, 2^{-n})$. -/
theorem dilatedSeq_support {f : Lp ℂ 2 T.hcm.measure}
    (hf : timeLimitingOp T.hcm.measure
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ Metric.ball 0 1)
      (measurableSet_ball.diff measurableSet_ball) f = f)
    (n : ℕ) :
    timeLimitingOp T.hcm.measure
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((2 : ℝ) ^ (-(n : ℤ) + 1)) \
        Metric.ball 0 ((2 : ℝ) ^ (-(n : ℤ))))
      (measurableSet_ball.diff measurableSet_ball) (T.dilatedSeq f n) = T.dilatedSeq f n := by
  have hqmp := T.quasiMeasurePreserving_smul_local (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n : ℤ))
  have hae := hqmp.ae (T.ae_zero_compl_of_timeLimitingOp_eq_self
    (measurableSet_ball.diff measurableSet_ball) hf)
  refine T.timeLimitingOp_eq_self_of_ae (measurableSet_ball.diff measurableSet_ball) ?_
  filter_upwards [T.coeFn_dilationOp (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ))) f, hae]
    with x hx hx2 hxnot
  rw [dilatedSeq_def, hx]
  have hinv : ((2 : ℝ) ^ (-(n : ℤ)))⁻¹ • x = (2 : ℝ) ^ (n : ℤ) • x := by rw [zpow_neg, inv_inv]
  rw [hinv, hx2 ((mem_dyadic_annulus_iff (d := d) n x).not.mpr hxnot), mul_zero]

private lemma disjoint_dyadic_annulus :
    Pairwise fun m n : ℕ ↦
      Disjoint
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((2 : ℝ) ^ (-(m : ℤ) + 1)) \
          Metric.ball 0 ((2 : ℝ) ^ (-(m : ℤ))))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((2 : ℝ) ^ (-(n : ℤ) + 1)) \
          Metric.ball 0 ((2 : ℝ) ^ (-(n : ℤ)))) := by
  have haux {m n : ℕ} (hmn : m < n) :
      Disjoint
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((2 : ℝ) ^ (-(m : ℤ) + 1)) \
          Metric.ball 0 ((2 : ℝ) ^ (-(m : ℤ))))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((2 : ℝ) ^ (-(n : ℤ) + 1)) \
          Metric.ball 0 ((2 : ℝ) ^ (-(n : ℤ)))) := by
    rw [Set.disjoint_left]; intro x hxm hxn
    have hpow : (2 : ℝ) ^ (-(n : ℤ) + 1) ≤ (2 : ℝ) ^ (-(m : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    exact hxm.2 (by simpa [Metric.mem_ball, dist_zero_right] using
      lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hxn.1) hpow)
  intro m n hne
  rcases lt_or_gt_of_ne hne with h | h <;> [exact haux h; exact (haux h).symm]

/-- If $\|f\|_{2,\mu} = 1$ and $f$ is supported in $B(0, 2) \setminus B(0, 1)$, then
$\{D_{2^{-n}} f\}_{n \in \mathbb{N}}$ is an orthonormal sequence in $L^2(\Omega, \mu)$. -/
theorem orthonormal_dilatedSeq {f : Lp ℂ 2 T.hcm.measure} (hnorm : ‖f‖ = 1)
    (hf : timeLimitingOp T.hcm.measure
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ Metric.ball 0 1)
      (measurableSet_ball.diff measurableSet_ball) f = f) :
    Orthonormal ℂ (T.dilatedSeq f) := by
  refine ⟨fun n ↦ ?_, fun {m n} hne ↦ ?_⟩
  · rw [T.norm_dilatedSeq, hnorm]
  · dsimp only; rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
    have hm := T.ae_zero_compl_of_timeLimitingOp_eq_self
      (measurableSet_ball.diff measurableSet_ball) (T.dilatedSeq_support hf m)
    have hn := T.ae_zero_compl_of_timeLimitingOp_eq_self
      (measurableSet_ball.diff measurableSet_ball) (T.dilatedSeq_support hf n)
    filter_upwards [hm, hn] with x hxm hxn
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((2 : ℝ) ^ (-(m : ℤ) + 1)) \
        Metric.ball 0 ((2 : ℝ) ^ (-(m : ℤ)))
    · simp [hxn (Set.disjoint_left.mp (disjoint_dyadic_annulus (d := d) hne) hx)]
    · simp [hxm hx]

/-- Transform of the dyadic sequence: $\mathcal{T}(D_{2^{-n}} f) = D_{2^n}(\mathcal{T} f)$. -/
theorem transform_dilatedSeq (f : Lp ℂ 2 T.hcm.measure) (n : ℕ) :
    T.transform (T.dilatedSeq f n) =
      T.dilationOp (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n : ℤ)) (T.transform f) := by
  rw [dilatedSeq_def, T.transform_dilationOp]
  exact T.dilationOp_congr _ _ (by rw [zpow_neg, inv_inv]) (T.transform f)

/-- Weighted $L^2$ dispersion of $D_{2^{-n}} f$:
$\||x|^s f_n\|_{2,\mu} = 2^{-ns} \||x|^s f\|_{2,\mu}$. -/
theorem weightedL2ENorm_dilatedSeq (s : ℝ) (f : Lp ℂ 2 T.hcm.measure) (n : ℕ) :
    weightedL2ENorm T.hcm.measure s (T.dilatedSeq f n) =
      ENNReal.ofReal ((2 : ℝ) ^ (-((n : ℝ) * s))) * weightedL2ENorm T.hcm.measure s f := by
  rw [dilatedSeq_def, T.weightedL2ENorm_dilationOp _ s f]
  congr 2
  rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two, Int.cast_neg, Int.cast_natCast, neg_mul]

/-- Weighted $L^2$ dispersion of $\mathcal{T} f_n$:
$\||\xi|^s \mathcal{T} f_n\|_{2,\mu} = 2^{ns} \||\xi|^s \mathcal{T} f\|_{2,\mu}$. -/
theorem weightedL2ENorm_transform_dilatedSeq (s : ℝ) (f : Lp ℂ 2 T.hcm.measure) (n : ℕ) :
    weightedL2ENorm T.hcm.measure s (T.transform (T.dilatedSeq f n)) =
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * s)) *
        weightedL2ENorm T.hcm.measure s (T.transform f) := by
  rw [T.transform_dilatedSeq, T.weightedL2ENorm_dilationOp _ s (T.transform f)]
  congr 2
  rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two, Int.cast_natCast]

/-- Constancy of the dispersion product along the dyadic sequence:
$\||x|^s f_n\|_{2,\mu}\,\||\xi|^s \mathcal{T} f_n\|_{2,\mu} =
\||x|^s f\|_{2,\mu}\,\||\xi|^s \mathcal{T} f\|_{2,\mu}$. -/
@[simp] theorem weightedL2ENorm_mul_transform_dilatedSeq (s : ℝ) (f : Lp ℂ 2 T.hcm.measure)
    (n : ℕ) :
    weightedL2ENorm T.hcm.measure s (T.dilatedSeq f n) *
        weightedL2ENorm T.hcm.measure s (T.transform (T.dilatedSeq f n)) =
      weightedL2ENorm T.hcm.measure s f * weightedL2ENorm T.hcm.measure s (T.transform f) := by
  rw [T.weightedL2ENorm_dilatedSeq, T.weightedL2ENorm_transform_dilatedSeq, mul_mul_mul_comm,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), ← Real.rpow_add zero_lt_two,
    neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

end OrthonormalSequence

end FourierLikeTransform

section EuclideanWitness

private lemma weightedL2ENorm_schwartz_lt_top (d : ℕ) {s : ℝ} (hs : 0 < s)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    weightedL2ENorm (volume : Measure (EuclideanSpace ℝ (Fin d))) s
      (g.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) < ∞ := by
  rw [weightedL2ENorm_congr_ae (g.coeFn_toLp 2 volume), weightedL2ENorm_def]
  have hnorm_s : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ s) :=
    continuous_norm.rpow_const (fun _ ↦ Or.inr hs.le)
  refine MemLp.eLpNorm_lt_top ((memLp_two_iff_integrable_sq_norm
    (hnorm_s.smul g.continuous).aestronglyMeasurable).mpr ?_)
  let k : ℕ := Nat.ceil (2 * s)
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      SchwartzMap.seminorm ℝ 0 0 g * ((1 + ‖x‖ ^ k) * ‖g x‖)) volume :=
    ((g.integrable.norm).add (g.integrable_pow_mul volume k)).congr
      (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring) |>.const_mul _
  refine hdom.mono ((hnorm_s.smul g.continuous).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hpow : ‖x‖ ^ (2 * s) ≤ 1 + ‖x‖ ^ k := by
    by_cases hx1 : ‖x‖ ≤ 1
    · exact (Real.rpow_le_one (norm_nonneg x) hx1 (by positivity)).trans
        (le_add_of_nonneg_right (pow_nonneg (norm_nonneg x) k))
    · exact ((Real.rpow_le_rpow_of_exponent_le (not_le.mp hx1).le (Nat.le_ceil _)).trans_eq
        (Real.rpow_natCast _ k)).trans (le_add_of_nonneg_left zero_le_one)
  have hnorm_eq : ‖‖(‖x‖ ^ s : ℝ) • g x‖ ^ 2‖ = ‖x‖ ^ (2 * s) * ‖g x‖ ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg
      (norm_nonneg x) s), mul_pow, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg x), mul_comm s 2]
  change ‖‖(‖x‖ ^ s : ℝ) • g x‖ ^ 2‖ ≤ _
  rw [hnorm_eq, Real.norm_of_nonneg (by positivity)]
  calc ‖x‖ ^ (2 * s) * ‖g x‖ ^ 2
      ≤ (1 + ‖x‖ ^ k) * (SchwartzMap.seminorm ℝ 0 0 g * ‖g x‖) := by
        rw [sq]; exact mul_le_mul hpow
          (mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ g x) (norm_nonneg _))
          (by positivity) (by positivity)
    _ = SchwartzMap.seminorm ℝ 0 0 g * ((1 + ‖x‖ ^ k) * ‖g x‖) := by ring

/-- For the Euclidean Fourier transform on $\mathbb{R}^d$ ($d \ge 1$), there exists an infinite
orthonormal sequence $\{f_n\}_{n \in \mathbb{N}}$ in $L^2(\mathbb{R}^d)$ whose weighted
dispersion product $\||x|^s f_n\|_2 \||\xi|^s \widehat{f_n}\|_2$ is uniformly bounded for every
$s > 0$. -/
theorem exists_orthonormal_seq_bdd_dispersion_product_euclidean (d : ℕ) [NeZero d] :
    ∃ f : ℕ → Lp ℂ 2 (euclideanFourierTransform d).hcm.measure,
      Orthonormal ℂ f ∧
      ∀ s > 0, (⨆ n,
        weightedL2ENorm (euclideanFourierTransform d).hcm.measure s (f n) *
          weightedL2ENorm (euclideanFourierTransform d).hcm.measure s
            ((euclideanFourierTransform d).transform (f n))) < ∞ := by
  let φ₁ : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (φ₁ ‖x‖ : ℂ)
  have hψ_zero_lt {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < 5 / 4) : ψ x = 0 := by
    have hle : φ₁.rOut ≤ dist ‖x‖ (3 / 2 : ℝ) := by
      dsimp only [φ₁]; rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
    simp [ψ, φ₁.zero_of_le_dist hle]
  have hψ_support_annulus :
      Function.support ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ Metric.ball 0 1 := by
    intro x hx
    have hmem : ‖x‖ ∈ Metric.ball (3 / 2 : ℝ) (1 / 4) := by
      rw [← φ₁.support_eq]; simpa [ψ] using hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt]
    constructor <;> linarith
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
      (hψ_support_annulus.trans (Set.sdiff_subset.trans Metric.ball_subset_closedBall))
  have hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : ‖x‖ < 5 / 4
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
      exact hψ_zero_lt (mem_ball_zero_iff.mp hy)
    · have hx0 : x ≠ 0 := fun h ↦ hx (by simp [h])
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (φ₁.contDiff.contDiffAt.comp x (contDiffAt_norm ℝ hx0))
  let ψS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := hψ_supp.toSchwartzMap hψ_smooth
  have hψS_ne : ψS ≠ 0 := by
    intro h0
    let x₀ : EuclideanSpace ℝ (Fin d) :=
      (3 / 2 : ℝ) • EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1
    have hx₀_norm : ‖x₀‖ = 3 / 2 := by
      simp [x₀, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have hx₀_val : ψS x₀ = 1 := by
      change (φ₁ ‖x₀‖ : ℂ) = 1
      rw [hx₀_norm, φ₁.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
      simp
    have hx₀_zero := DFunLike.congr_fun h0 x₀
    simp only [zero_apply] at hx₀_zero
    exact one_ne_zero (hx₀_val.symm.trans hx₀_zero)
  have hψ_lp_ne : ψS.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≠ 0 := fun h0 ↦
    hψS_ne (SchwartzMap.injective_toLp 2 volume
      (h0.trans (map_zero (SchwartzMap.toLpCLM ℝ ℂ 2 volume)).symm))
  have hnorm_pos : 0 < ‖ψS.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ :=
    norm_pos_iff.mpr hψ_lp_ne
  let c : ℂ := ((‖ψS.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖⁻¹ : ℝ) : ℂ)
  let ψ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := c • ψS
  let f₀ : Lp ℂ 2 (euclideanFourierTransform d).hcm.measure := ψ₀.toLp 2 volume
  have hf₀_norm : ‖f₀‖ = 1 := by
    change ‖c • ψS.toLp 2 volume‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hf₀_supp : timeLimitingOp (euclideanFourierTransform d).hcm.measure
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ Metric.ball 0 1)
      (measurableSet_ball.diff measurableSet_ball) f₀ = f₀ := by
    refine (euclideanFourierTransform d).timeLimitingOp_eq_self_of_ae _ ?_
    filter_upwards [ψ₀.coeFn_toLp 2 volume] with x hx hxnot
    have hx_zero : ψ x = 0 :=
      Function.notMem_support.mp fun hmem ↦ hxnot (hψ_support_annulus hmem)
    simpa [f₀, ψ₀, ψS, hx_zero] using hx
  refine ⟨(euclideanFourierTransform d).dilatedSeq f₀,
    (euclideanFourierTransform d).orthonormal_dilatedSeq hf₀_norm hf₀_supp, fun s hs ↦ ?_⟩
  simp_rw [(euclideanFourierTransform d).weightedL2ENorm_mul_transform_dilatedSeq s f₀]
  rw [ciSup_const]
  have hf₀_fin : weightedL2ENorm (euclideanFourierTransform d).hcm.measure s f₀ < ∞ := by
    simpa [f₀] using weightedL2ENorm_schwartz_lt_top d hs ψ₀
  have hTf₀_fin : weightedL2ENorm (euclideanFourierTransform d).hcm.measure s
      ((euclideanFourierTransform d).transform f₀) < ∞ := by
    have htr : (euclideanFourierTransform d).transform f₀ = (𝓕 ψ₀).toLp 2 volume :=
      SchwartzMap.toLp_fourier_eq ψ₀
    rw [htr]; simpa using weightedL2ENorm_schwartz_lt_top d hs (𝓕 ψ₀)
  exact ENNReal.mul_lt_top hf₀_fin hTf₀_fin

end EuclideanWitness

/-! ### 2. Support-Complement Witness for Finite-Measure Pairs -/

namespace FourierLikeTransform

section SupportComplement

variable {d : ℕ} (T : FourierLikeTransform d)

private lemma exists_radial_shell_measure {r₀ t_target : ℝ} (hr₀ : 0 < r₀) (ht : 0 < t_target)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hS_fin : T.hcm.measure S < ∞) :
    ∃ r₁ > r₀,
      T.hcm.measure ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₁ \
        Metric.closedBall 0 r₀) \ S) = ENNReal.ofReal t_target := by
  let μ := T.hcm.measure
  let B := fun t : ℝ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t
  let φ : ℝ → ℝ := fun t ↦ (μ ((B t \ B r₀) \ S)).toReal
  let g : ℝ → ℝ := fun t ↦ T.hcm.radialConst / (2 * T.hcm.a) * t ^ (2 * T.hcm.a)
  have hφ_sub {t₁ t₂ : ℝ} (ht₁ : r₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
      0 ≤ φ t₂ - φ t₁ ∧ φ t₂ - φ t₁ ≤ g t₂ - g t₁ := by
    have ht₁_pos : 0 < t₁ := hr₀.trans_le ht₁
    have ht₂_pos : 0 < t₂ := ht₁_pos.trans_le ht₁₂
    have hBt₂_fin : μ (B t₂) ≠ ∞ := T.hcm.measure_closedBall_zero_ne_top ht₂_pos
    have hdisj : Disjoint ((B t₁ \ B r₀) \ S) ((B t₂ \ B t₁) \ S) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.1.2 hx1.1.1
    have hunion : (B t₂ \ B r₀) \ S = ((B t₁ \ B r₀) \ S) ∪ ((B t₂ \ B t₁) \ S) := by
      ext x; simp only [B, Set.mem_sdiff, Set.mem_union, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨⟨hx2, hxr⟩, hxS⟩
        by_cases hx1 : ‖x‖ ≤ t₁
        · exact Or.inl ⟨⟨hx1, hxr⟩, hxS⟩
        · exact Or.inr ⟨⟨hx2, hx1⟩, hxS⟩
      · rintro (⟨⟨hx1, hxr⟩, hxS⟩ | ⟨⟨hx2, hx1⟩, hxS⟩)
        · exact ⟨⟨hx1.trans ht₁₂, hxr⟩, hxS⟩
        · exact ⟨⟨hx2, fun hle ↦ hx1 (hle.trans ht₁)⟩, hxS⟩
    have hm2 : MeasurableSet ((B t₂ \ B t₁) \ S) :=
      (measurableSet_closedBall.diff measurableSet_closedBall).diff hS
    have hfin1 : μ ((B t₁ \ B r₀) \ S) ≠ ∞ := ne_top_of_le_ne_top hBt₂_fin
      (measure_mono ((Set.sdiff_subset.trans Set.sdiff_subset).trans
        (Metric.closedBall_subset_closedBall ht₁₂)))
    have hfin2 : μ ((B t₂ \ B t₁) \ S) ≠ ∞ :=
      ne_top_of_le_ne_top hBt₂_fin (measure_mono (Set.sdiff_subset.trans Set.sdiff_subset))
    have hreal : φ t₂ - φ t₁ = (μ ((B t₂ \ B t₁) \ S)).toReal := by
      dsimp only [φ]; rw [hunion, measure_union hdisj hm2, ENNReal.toReal_add hfin1 hfin2]; ring
    rw [hreal]; refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hB_eq : μ (B t₂) = μ (B t₁) + μ (B t₂ \ B t₁) := by
      rw [← measure_union disjoint_sdiff_self_right
        (measurableSet_closedBall.diff measurableSet_closedBall),
        Set.union_sdiff_cancel (Metric.closedBall_subset_closedBall ht₁₂)]
    have hfin_B1 : μ (B t₁) ≠ ∞ := T.hcm.measure_closedBall_zero_ne_top ht₁_pos
    have hfin_diff : μ (B t₂ \ B t₁) ≠ ∞ :=
      ne_top_of_le_ne_top hBt₂_fin (measure_mono Set.sdiff_subset)
    have hm_eq := congrArg ENNReal.toReal hB_eq
    rw [ENNReal.toReal_add hfin_B1 hfin_diff, ← Measure.real, ← Measure.real,
      T.hcm.measureReal_closedBall_zero ht₁_pos,
      T.hcm.measureReal_closedBall_zero ht₂_pos] at hm_eq
    have hle := ENNReal.toReal_mono hfin_diff (measure_mono (Set.sdiff_subset (t := S)))
    dsimp only [g] at *; linarith
  have hg_cont : ContinuousOn g (Set.Ici r₀) := ContinuousOn.mul continuousOn_const
    (ContinuousOn.rpow_const continuousOn_id fun _ ht_mem ↦ Or.inl (hr₀.trans_le ht_mem).ne')
  have hφ_cont : ContinuousOn φ (Set.Ici r₀) := by
    rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousOn_iff.mp hg_cont t₀ ht₀ ε hε
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    have hbound {a b : ℝ} (ha : r₀ ≤ a) (hab : a ≤ b) :
        dist (φ b) (φ a) ≤ dist (g b) (g a) := by
      obtain ⟨h0, hle⟩ := hφ_sub ha hab
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg h0,
        abs_of_nonneg (sub_nonneg.mpr (by linarith [h0, hle]))]
      exact hle
    rcases le_total t₀ t with h | h
    · exact (hbound ht₀ h).trans_lt (hδ_bound t ht hdist)
    · rw [dist_comm]
      exact (hbound ht h).trans_lt (by rw [dist_comm]; exact hδ_bound t ht hdist)
  have h_large : ∃ T_hi : ℝ, r₀ ≤ T_hi ∧ t_target ≤ φ T_hi := by
    have h2a_pos : 0 < 2 * T.hcm.a := mul_pos zero_lt_two T.hcm.ha
    have htend : Tendsto g atTop atTop := Tendsto.const_mul_atTop
      (div_pos T.hcm.radialConst_pos h2a_pos) (tendsto_rpow_atTop h2a_pos)
    obtain ⟨T_hi, hT_val, hT_ge⟩ :=
      ((htend.eventually_ge_atTop (t_target + (μ (B r₀)).toReal + (μ S).toReal)).and
        (eventually_ge_atTop r₀)).exists
    have hT_pos : 0 < T_hi := hr₀.trans_le hT_ge
    have hcov : B T_hi ⊆ ((B T_hi \ B r₀) \ S) ∪ B r₀ ∪ S := fun x hx ↦ by
      by_cases hxS : x ∈ S; · exact Or.inr hxS
      by_cases hxr : x ∈ B r₀; · exact Or.inl (Or.inr hxr)
      exact Or.inl (Or.inl ⟨⟨hx, hxr⟩, hxS⟩)
    have hfin_diff : μ ((B T_hi \ B r₀) \ S) ≠ ∞ :=
      ne_top_of_le_ne_top (T.hcm.measure_closedBall_zero_ne_top hT_pos)
        (measure_mono (Set.sdiff_subset.trans Set.sdiff_subset))
    have hfin_r0 : μ (B r₀) ≠ ∞ := T.hcm.measure_closedBall_zero_ne_top hr₀
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin_diff, hfin_r0⟩, hS_fin.ne⟩)
      ((measure_mono hcov).trans ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl)))
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin_diff, hfin_r0⟩) hS_fin.ne,
      ENNReal.toReal_add hfin_diff hfin_r0, ← Measure.real,
      T.hcm.measureReal_closedBall_zero hT_pos] at hreal
    refine ⟨T_hi, hT_ge, ?_⟩
    dsimp only [φ, g] at hT_val ⊢; linarith
  obtain ⟨T_hi, hT_ge, hT_val⟩ := h_large
  have hφ_r0 : φ r₀ = 0 := by simp [φ]
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ :=
    intermediate_value_Icc hT_ge (hφ_cont.mono Set.Icc_subset_Ici_self) ⟨by linarith, hT_val⟩
  have hr₁_gt : r₀ < r₁ := lt_of_le_of_ne hr₁_mem.1 fun h ↦ by rw [← h, hφ_r0] at hr₁_eq; linarith
  have hfin_r1 : μ ((B r₁ \ B r₀) \ S) ≠ ∞ :=
    ne_top_of_le_ne_top (T.hcm.measure_closedBall_zero_ne_top (hr₀.trans hr₁_gt))
      (measure_mono (Set.sdiff_subset.trans Set.sdiff_subset))
  refine ⟨r₁, hr₁_gt, ?_⟩
  change μ ((B r₁ \ B r₀) \ S) = ENNReal.ofReal t_target
  rw [← ENNReal.ofReal_toReal hfin_r1, ← hr₁_eq]

private lemma exists_radial_shell_seq {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hS_fin : T.hcm.measure S < ∞) :
    ∃ r : ℕ → ℝ, r 0 = 1 ∧ (∀ n, 0 < r n) ∧ (∀ n, r n < r (n + 1)) ∧
      (∀ n, T.hcm.measure ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r (n + 1)) \
        Metric.closedBall 0 (r n)) \ S) = ENNReal.ofReal ((8 : ℝ)⁻¹ ^ n)) := by
  have hstep (n : ℕ) (r₀ : ℝ) (hr₀ : 0 < r₀) :
      ∃ r₁ > r₀, T.hcm.measure ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₁ \
        Metric.closedBall 0 r₀) \ S) = ENNReal.ofReal ((8 : ℝ)⁻¹ ^ n) :=
    T.exists_radial_shell_measure hr₀ (by positivity) hS hS_fin
  choose next hnext_gt hnext_meas using hstep
  let R : ℕ → {x : ℝ // 0 < x} :=
    Nat.rec ⟨1, zero_lt_one⟩ (fun n x ↦ ⟨next n x.1 x.2, x.2.trans (hnext_gt n x.1 x.2)⟩)
  exact ⟨fun n ↦ (R n).1, rfl, fun n ↦ (R n).2, fun n ↦ hnext_gt n (R n).1 (R n).2,
    fun n ↦ hnext_meas n (R n).1 (R n).2⟩

private lemma exists_unbounded_L2_supported_compl {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hS_fin : T.hcm.measure S < ∞) :
    ∃ w : Lp ℂ 2 T.hcm.measure,
      timeLimitingOp T.hcm.measure Sᶜ hS.compl w = w ∧
      eLpNorm (w : EuclideanSpace ℝ (Fin d) → ℂ) ∞ T.hcm.measure = ∞ := by
  obtain ⟨r, -, -, hr_lt, hr_meas⟩ := T.exists_radial_shell_seq hS hS_fin
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r (n + 1)) \ Metric.closedBall 0 (r n)) \ S
  have hA_meas (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_closedBall.diff measurableSet_closedBall).diff hS
  have hA_disj : Pairwise fun m n ↦ Disjoint (A m) (A n) := by
    have haux {m n : ℕ} (hmn : m < n) : Disjoint (A m) (A n) :=
      Set.disjoint_left.mpr fun x hxm hxn ↦ hxn.1.2 (Metric.closedBall_subset_closedBall
        ((strictMono_nat_of_lt_succ hr_lt).monotone (Nat.succ_le_of_lt hmn)) hxm.1.1)
    intro m n hne; rcases lt_or_gt_of_ne hne with h | h <;> [exact haux h; exact (haux h).symm]
  let w_fun : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ↦ ∑' n : ℕ, (A n).indicator (fun _ ↦ ((2 : ℝ) ^ n : ℂ)) x
  have hw_fun_mem {k : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ A k) :
      w_fun x = ((2 : ℝ) ^ k : ℂ) := by
    dsimp only [w_fun]; rw [tsum_eq_single k]
    · simp [hx]
    · intro n hne; simp [Set.disjoint_left.mp (hA_disj hne.symm) hx]
  have hw_fun_notMem {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ n, x ∉ A n) : w_fun x = 0 := by
    simp [w_fun, hx]
  have hw_meas : Measurable w_fun := by
    let part : ℕ → EuclideanSpace ℝ (Fin d) → ℂ :=
      fun N x ↦ ∑ n ∈ Finset.range N, (A n).indicator (fun _ ↦ ((2 : ℝ) ^ n : ℂ)) x
    have hpart_meas (N : ℕ) : Measurable (part N) :=
      Finset.measurable_sum _ fun n _ ↦ measurable_const.indicator (hA_meas n)
    refine measurable_of_tendsto_metrizable hpart_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
    by_cases hex : ∃ k, x ∈ A k
    · obtain ⟨k, hk⟩ := hex
      refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN ↦ ?_
      dsimp only [part]
      rw [Finset.sum_eq_single k
        (fun n _ hne ↦ by simp [Set.disjoint_left.mp (hA_disj hne.symm) hk])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hN))
          hnot)]
      simp [hw_fun_mem hk, hk]
    · push Not at hex
      exact tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ by
        simp [part, hw_fun_notMem hex, hex]
  have hsq_eq (x : EuclideanSpace ℝ (Fin d)) :
      ‖w_fun x‖ₑ ^ (2 : ℝ) =
        ∑' n : ℕ, (A n).indicator (fun _ ↦ ENNReal.ofReal ((4 : ℝ) ^ n)) x := by
    by_cases hex : ∃ k, x ∈ A k
    · obtain ⟨k, hk⟩ := hex
      rw [hw_fun_mem hk, tsum_eq_single k]
      · simp only [Set.indicator_of_mem hk, ENNReal.rpow_two]
        rw [← ofReal_norm, norm_pow, Complex.norm_real, Real.norm_of_nonneg zero_le_two,
          ← ENNReal.ofReal_pow (pow_nonneg zero_le_two k), ← pow_mul, mul_comm k 2, pow_mul]
        norm_num
      · intro n hne; simp [Set.disjoint_left.mp (hA_disj hne.symm) hk]
    · push Not at hex; simp [hw_fun_notMem hex, hex]
  have hmemLp : MemLp w_fun 2 T.hcm.measure := by
    refine memLp_two_iff_integrable_sq_norm hw_meas.aestronglyMeasurable |>.mpr
      ⟨(hw_meas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hlint : ∫⁻ x, ‖w_fun x‖ₑ ^ (2 : ℝ) ∂T.hcm.measure < ∞ := by
      simp_rw [hsq_eq]
      rw [lintegral_tsum fun n ↦ (measurable_const.indicator (hA_meas n)).aemeasurable]
      have hterm (n : ℕ) :
          ∫⁻ x, (A n).indicator (fun _ ↦ ENNReal.ofReal ((4 : ℝ) ^ n)) x ∂T.hcm.measure =
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
        rw [lintegral_indicator (hA_meas n), setLIntegral_const, hr_meas n,
          ← ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n), ← mul_pow]
        congr 2; norm_num
      simp_rw [hterm]
      have hgeom : Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg (by positivity) n) hgeom]
      exact ENNReal.ofReal_lt_top
    refine hlint.trans_eq' (lintegral_congr fun x ↦ ?_)
    rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.rpow_two, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
  let w : Lp ℂ 2 T.hcm.measure := hmemLp.toLp w_fun
  refine ⟨w, T.timeLimitingOp_eq_self_of_ae hS.compl ?_, ?_⟩
  · filter_upwards [hmemLp.coeFn_toLp] with x hx hxnot
    rw [hx]; exact hw_fun_notMem fun n hn ↦ hxnot hn.2
  · rw [eq_top_iff]; refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    by_cases hb_top : b = ∞; · simp [hb_top] at hb
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b.toReal one_lt_two
    have h_ae : ∀ᵐ x ∂T.hcm.measure, (w : EuclideanSpace ℝ (Fin d) → ℂ) x = w_fun x ∧
        ‖(w : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ≤
          eLpNorm (w : EuclideanSpace ℝ (Fin d) → ℂ) ∞ T.hcm.measure :=
      hmemLp.coeFn_toLp.and (by
        rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable w)]; exact ae_le_eLpNormEssSup)
    have hex : ∃ x ∈ A n, (w : EuclideanSpace ℝ (Fin d) → ℂ) x = w_fun x ∧
        ‖(w : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ≤
          eLpNorm (w : EuclideanSpace ℝ (Fin d) → ℂ) ∞ T.hcm.measure := by
      by_contra hnone
      have hpos : 0 < T.hcm.measure (A n) := by rw [hr_meas n, ENNReal.ofReal_pos]; positivity
      have hsub : A n ⊆ {x | ¬ ((w : EuclideanSpace ℝ (Fin d) → ℂ) x = w_fun x ∧
          ‖(w : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ≤
            eLpNorm (w : EuclideanSpace ℝ (Fin d) → ℂ) ∞ T.hcm.measure)} :=
        fun x hx hmem ↦ hnone ⟨x, hx, hmem⟩
      exact hpos.ne' (measure_mono_null hsub (ae_iff.mp h_ae))
    obtain ⟨x, hxA, hxw, hxnorm⟩ := hex
    have hwn : ENNReal.ofReal ((2 : ℝ) ^ n) = ‖(w : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ := by
      rw [hxw, hw_fun_mem hxA, ← ofReal_norm]; simp
    calc b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb_top).symm
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n) := ENNReal.ofReal_le_ofReal hn.le
      _ ≤ eLpNorm (w : EuclideanSpace ℝ (Fin d) → ℂ) ∞ T.hcm.measure := hwn ▸ hxnorm

/-- Lemma 5.12 (`main.tex:1679-1693`): if $S, F \subseteq \mathbb{R}^d$ are measurable sets of
finite $\mu$-measure, then there exists a nonzero function $f \in L^2(\Omega, \mu)$ such that
$E_{S^c} f = f$ and $F_{F^c} f = f$. -/
theorem exists_nonzero_support_compl {S F : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞) :
    ∃ f : Lp ℂ 2 T.hcm.measure,
      f ≠ 0 ∧
      timeLimitingOp T.hcm.measure Sᶜ hS.compl f = f ∧
      T.freqLimitingOp Fᶜ hF.compl f = f := by
  let H := Lp ℂ 2 T.hcm.measure
  let E_S : H →L[ℂ] H := timeLimitingOp T.hcm.measure S hS
  let E_Sc : H →L[ℂ] H := timeLimitingOp T.hcm.measure Sᶜ hS.compl
  let F_F : H →L[ℂ] H := T.freqLimitingOp F hF
  let F_Fc : H →L[ℂ] H := T.freqLimitingOp Fᶜ hF.compl
  let A : H →L[ℂ] H := E_S ∘L F_F
  let K : H →L[ℂ] H := ContinuousLinearMap.adjoint A ∘L A
  have hE_S_adj : ContinuousLinearMap.adjoint E_S = E_S :=
    (ContinuousLinearMap.star_eq_adjoint E_S).symm.trans
      (isSelfAdjoint_timeLimitingOp T.hcm.measure S hS).star_eq
  have hF_F_adj : ContinuousLinearMap.adjoint F_F = F_F :=
    (ContinuousLinearMap.star_eq_adjoint F_F).symm.trans
      (T.isSelfAdjoint_freqLimitingOp F hF).star_eq
  have hA_HS : A.IsHilbertSchmidt := by
    rw [show A = ContinuousLinearMap.adjoint (F_F ∘L E_S) by
      rw [ContinuousLinearMap.adjoint_comp, hE_S_adj, hF_F_adj]]
    exact
      (T.isHilbertSchmidt_freqLimitingOp_comp_timeLimitingOp hS hF hS_fin.ne hF_fin.ne).adjoint
  have hK_compact : IsCompactOperator K := K.isCompactOperator_of_nuclearENorm_ne_top
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr
        (adjoint_comp_mem_traceClass_of_isHilbertSchmidt hA_HS).2)).ne
  have hK_symm : (K : H →ₗ[ℂ] H).IsSymmetric := fun x y ↦ by
    simp only [ContinuousLinearMap.coe_coe, K, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hK_inner (x : H) : inner ℂ x (K x) = ((‖A x‖ ^ 2 : ℝ) : ℂ) := by
    calc inner ℂ x (K x) = inner ℂ (A x) (A x) :=
          ContinuousLinearMap.adjoint_inner_right A x (A x)
      _ = ((‖A x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp
  obtain ⟨s, b, ν, hb, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    hK_compact hK_symm
  let r : s → ℝ := fun i ↦ ‖A (b i)‖ ^ 2
  have hr_eq (i : s) : K (b i) = ((r i : ℝ) : ℂ) • b i := by
    have hKb : K (b i) = ν i • b i := by
      have hbi : (b i : H) = (i : H) := congrFun hb i
      rw [hbi]; exact Module.End.mem_eigenspace_iff.mp (hev i).1
    have hnu : ν i = ((r i : ℝ) : ℂ) := by
      have h1 : inner ℂ (b i) (K (b i)) = ν i * inner ℂ (b i) (b i) := by
        rw [hKb, inner_smul_right, mul_comm]
      have hbb : inner ℂ (b i) (b i) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
      rw [hbb, mul_one, hK_inner] at h1; exact h1.symm
    rw [hKb, hnu]
  have hr_le_one (i : s) : r i ≤ 1 := by
    have hA_le : ‖A (b i)‖ ≤ 1 :=
      (ContinuousLinearMap.le_opNorm E_S _).trans
        ((mul_le_mul (norm_timeLimitingOp_le T.hcm.measure S hS)
          (ContinuousLinearMap.le_opNorm F_F _) (norm_nonneg _) zero_le_one).trans
          ((mul_le_mul_of_nonneg_left (mul_le_mul (T.norm_freqLimitingOp_le F hF)
            (b.orthonormal.1 i).le (norm_nonneg _) zero_le_one) zero_le_one).trans_eq
            (by norm_num)))
    exact (pow_le_pow_left₀ (norm_nonneg _) hA_le 2).trans_eq (one_pow 2)
  have hnorm_Kb (i : s) : ‖K (b i)‖ = r i := by
    rw [hr_eq i, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      b.orthonormal.1 i, mul_one]
  have h_gap : ∃ c : ℝ, 0 < c ∧ ∀ i : s, r i < 1 → c ≤ 1 - r i := by
    classical
    let S_large : Finset s :=
      ((b.orthonormal.finite_setOf_le_norm_apply hK_compact
        (by norm_num : (0 : ℝ) < 1 / 2)).toFinset).filter (fun i ↦ r i < 1)
    rcases S_large.eq_empty_or_nonempty with h_empty | h_ne
    · refine ⟨1 / 2, by norm_num, fun i hi ↦ ?_⟩
      have hnot : i ∉ S_large := by rw [h_empty]; simp
      simp only [S_large, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        hnorm_Kb, not_and] at hnot
      linarith [not_le.mp fun hle ↦ hnot hle hi]
    · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image S_large r h_ne
      refine ⟨min (1 / 2) (1 - r i₀), lt_min (by norm_num)
        (sub_pos.mpr (Finset.mem_filter.mp hi₀).2), fun i hi ↦ ?_⟩
      by_cases hhalf : r i < 1 / 2
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith [hmax i (by
          simp only [S_large, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
            hnorm_Kb]
          exact ⟨not_lt.mp hhalf, hi⟩)])
  obtain ⟨c, hc_pos, hc_gap⟩ := h_gap
  let M : Submodule ℂ H :=
    { carrier := {f : H | F_F f = f ∧ ∀ i : s, r i = 1 → inner ℂ (b i) f = 0}
      zero_mem' := ⟨map_zero F_F, fun _ _ ↦ inner_zero_right _⟩
      add_mem' := fun {f₁ f₂} hf₁ hf₂ ↦ ⟨by rw [map_add, hf₁.1, hf₂.1],
        fun i hi ↦ by rw [inner_add_right, hf₁.2 i hi, hf₂.2 i hi, add_zero]⟩
      smul_mem' := fun a {f} hf ↦ ⟨by rw [map_smul, hf.1],
        fun i hi ↦ by rw [inner_smul_right, hf.2 i hi, mul_zero]⟩ }
  have hM_closed : IsClosed (M : Set H) := by
    change IsClosed {f : H | F_F f = f ∧ ∀ i : s, r i = 1 → inner ℂ (b i) f = 0}
    rw [show {f : H | F_F f = f ∧ ∀ i : s, r i = 1 → inner ℂ (b i) f = 0} =
        {f : H | F_F f = f} ∩ ⋂ (i : s) (_ : r i = 1), {f : H | inner ℂ (b i) f = 0} by
      ext f; simp]
    exact (isClosed_eq F_F.continuous continuous_id).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq (innerSL ℂ (b i)).continuous continuous_const)
  have hM_coercive {f : H} (hf : f ∈ M) : c * ‖f‖ ^ 2 ≤ ‖E_Sc f‖ ^ 2 := by
    have hnorm_sq : HasSum (fun i : s ↦ ‖inner ℂ (b i) f‖ ^ 2) (‖f‖ ^ 2) := by
      have hp := lp.hasSum_norm (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr f)
      simpa only [ENNReal.toReal_ofNat, b.repr_apply_apply, b.repr.norm_map, Real.rpow_two]
        using hp
    have hK_sum : HasSum (fun i : s ↦ ((r i : ℝ) : ℂ) • b.repr f i • b i) (K f) :=
      K.hasSum_smul_repr_of_apply_eq_smul b (fun i ↦ ((r i : ℝ) : ℂ)) hr_eq f
    have hinner_K : HasSum (fun i : s ↦ r i * ‖inner ℂ (b i) f‖ ^ 2)
        (RCLike.re (inner ℂ f (K f))) := by
      refine ((hK_sum.mapL (innerSL ℂ f)).mapL (RCLike.reCLM (K := ℂ))).congr_fun fun i ↦ ?_
      simp only [innerSL_apply_apply, RCLike.reCLM_apply]
      rw [inner_smul_right, inner_smul_right, b.repr_apply_apply, ← inner_conj_symm f (b i),
        RCLike.mul_conj]
      simp only [RCLike.re_eq_complex_re, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hE_Sc_sq : ‖E_Sc f‖ ^ 2 = ‖f‖ ^ 2 - RCLike.re (inner ℂ f (K f)) := by
      have hpyth := norm_sq_eq_timeLimitingOp_add_compl T.hcm.measure S hS f
      have hEf : E_S f = A f := by dsimp only [A]; rw [ContinuousLinearMap.comp_apply, hf.1]
      have hre : RCLike.re (inner ℂ f (K f)) = ‖E_S f‖ ^ 2 := by
        rw [hK_inner, ← hEf]; norm_cast
      linarith
    have hdiff_sum : HasSum (fun i : s ↦ (1 - r i) * ‖inner ℂ (b i) f‖ ^ 2) (‖E_Sc f‖ ^ 2) := by
      rw [hE_Sc_sq]; simpa only [one_sub_mul] using hnorm_sq.sub hinner_K
    refine hasSum_le (fun i ↦ ?_) (hnorm_sq.mul_left c) hdiff_sum
    by_cases hri : r i = 1
    · simp [hf.2 i hri]
    · exact mul_le_mul_of_nonneg_right (hc_gap i (lt_of_le_of_ne (hr_le_one i) hri)) (sq_nonneg _)
  let Λ : Submodule ℂ H := Submodule.map (E_Sc : H →ₗ[ℂ] H) M
  have hΛ_closed : IsClosed (Λ : Set H) := by
    refine IsSeqClosed.isClosed fun v l hv_mem hv_tend ↦ ?_
    have hex_f : ∀ n, ∃ f ∈ M, E_Sc f = v n := fun n ↦ by
      simpa [Λ, Submodule.mem_map] using hv_mem n
    choose f hfM hfv using hex_f
    have hcauchy_f : CauchySeq f := by
      rw [Metric.cauchySeq_iff] at *; intro ε hε
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hv_tend.cauchySeq) (Real.sqrt c * ε)
        (mul_pos (Real.sqrt_pos.mpr hc_pos) hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hsub := hM_coercive (M.sub_mem (hfM m) (hfM n))
      rw [map_sub, hfv m, hfv n] at hsub
      have hv_lt : ‖v m - v n‖ < Real.sqrt c * ε := by simpa [dist_eq_norm] using hN m hm n hn
      have hsq : c * ‖f m - f n‖ ^ 2 < c * ε ^ 2 := by
        calc c * ‖f m - f n‖ ^ 2 ≤ ‖v m - v n‖ ^ 2 := hsub
          _ < (Real.sqrt c * ε) ^ 2 := pow_lt_pow_left₀ hv_lt (norm_nonneg _) two_ne_zero
          _ = c * ε ^ 2 := by rw [mul_pow, Real.sq_sqrt hc_pos.le]
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (lt_of_mul_lt_mul_left hsq hc_pos.le)
    obtain ⟨f₀, hf₀_tend⟩ := cauchySeq_tendsto_of_complete hcauchy_f
    have hE_tend : Tendsto (fun n ↦ E_Sc (f n)) atTop (𝓝 (E_Sc f₀)) :=
      E_Sc.continuous.continuousAt.tendsto.comp hf₀_tend
    exact ⟨f₀, hM_closed.mem_of_tendsto hf₀_tend (Eventually.of_forall hfM),
      (tendsto_nhds_unique (by simpa [hfv] using hv_tend) hE_tend).symm⟩
  have hE_FF_mem (u : H) : E_Sc (F_F u) ∈ Λ := by
    let N : Submodule ℂ H := LinearMap.ker (((1 : H →L[ℂ] H) - K : H →L[ℂ] H) : H →ₗ[ℂ] H)
    have : N.HasOrthogonalProjection := Submodule.hasOrthogonalProjection_iff_isClosed.mpr
      (isClosed_singleton.preimage ((1 : H →L[ℂ] H) - K).continuous)
    let h := F_F u
    have hFh : F_F h = h :=
      congrArg (fun L : H →L[ℂ] H ↦ L u) (T.freqLimitingOp_comp_self F hF)
    let f₁ : H := N.starProjection h
    let f₂ : H := h - f₁
    have hf₁_K : K f₁ = f₁ := (sub_eq_zero.mp (N.starProjection_apply_mem h)).symm
    have hK_eq : K = F_F ∘L E_S ∘L F_F := by
      dsimp only [K, A]
      rw [ContinuousLinearMap.adjoint_comp, hE_S_adj, hF_F_adj, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc E_S E_S, timeLimitingOp_comp_self]
    have hf₁_FF : F_F f₁ = f₁ := by
      calc F_F f₁ = F_F (K f₁) := by rw [hf₁_K]
        _ = (F_F ∘L F_F) (E_S (F_F f₁)) := by rw [hK_eq]; rfl
        _ = F_F (E_S (F_F f₁)) := by rw [T.freqLimitingOp_comp_self F hF]
        _ = K f₁ := by rw [hK_eq]; rfl
        _ = f₁ := hf₁_K
    have hf₁_ESc : E_Sc f₁ = 0 := by
      have hsq : ‖E_S f₁‖ ^ 2 = ‖f₁‖ ^ 2 := by
        have h1 := hK_inner f₁
        rw [hf₁_K, inner_self_eq_norm_sq_to_K] at h1
        have hre := congrArg RCLike.re h1
        norm_cast at hre; simp only [RCLike.re_eq_complex_re, Complex.ofReal_re] at hre
        have hA1 : A f₁ = E_S f₁ := by dsimp only [A]; rw [ContinuousLinearMap.comp_apply, hf₁_FF]
        rwa [hA1, eq_comm] at hre
      have hpyth := norm_sq_eq_timeLimitingOp_add_compl T.hcm.measure S hS f₁
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hf₂_M : f₂ ∈ M := by
      refine ⟨by dsimp only [f₂]; rw [map_sub, hFh, hf₁_FF], fun i hri ↦ ?_⟩
      have hb_N : b i ∈ N := by
        change ((1 : H →L[ℂ] H) - K) (b i) = 0
        rw [sub_apply, one_apply_eq_self, hr_eq i, hri]; simp
      exact Submodule.inner_right_of_mem_orthogonal hb_N (N.sub_starProjection_mem_orthogonal h)
    have h_eq : E_Sc (F_F u) = E_Sc f₂ := by
      change E_Sc h = E_Sc (h - f₁); rw [map_sub, hf₁_ESc, sub_zero]
    rw [h_eq]; exact ⟨f₂, hf₂_M, rfl⟩
  have hΛ_Linfty {v : H} (hv : v ∈ Λ) :
      eLpNorm (v : EuclideanSpace ℝ (Fin d) → ℂ) ∞ T.hcm.measure < ∞ := by
    obtain ⟨f, hfM, rfl⟩ := hv
    have : Fact (T.hcm.measure F < ∞) := ⟨hF_fin⟩
    have hTF_int : Integrable (T.transform f : EuclideanSpace ℝ (Fin d) → ℂ) T.hcm.measure := by
      have h1 := ((integrable_indicator_iff hF).mpr (memLp_one_iff_integrable.mp
        (((Lp.memLp (T.transform f)).restrict F).mono_exponent one_le_two))).congr
        (coeFn_timeLimitingOp T.hcm.measure F hF (T.transform f)).symm
      rwa [← T.transform_freqLimitingOp F hF f, hfM.1] at h1
    have hf_top := T.dual.eLpNorm_top_transform_le (T.transform f) hTF_int
    change eLpNorm (T.transform.symm (T.transform f) : EuclideanSpace ℝ (Fin d) → ℂ) ∞
        T.hcm.measure ≤
      ENNReal.ofReal T.cK * eLpNorm (T.transform f : EuclideanSpace ℝ (Fin d) → ℂ) 1
        T.hcm.measure at hf_top
    rw [T.transform.symm_apply_apply] at hf_top
    have hf_fin : eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) ∞ T.hcm.measure < ∞ :=
      hf_top.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (memLp_one_iff_integrable.mpr hTF_int).eLpNorm_lt_top)
    refine (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_).trans_lt hf_fin
    filter_upwards [coeFn_timeLimitingOp T.hcm.measure Sᶜ hS.compl f] with x hx
    change ‖(E_Sc f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ≤ ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖
    dsimp only [E_Sc]; rw [hx]; by_cases hxS : x ∈ Sᶜ <;> simp [hxS]
  obtain ⟨w, hw_supp, hw_top⟩ := T.exists_unbounded_L2_supported_compl hS hS_fin
  have hw_not_mem : w ∉ Λ := fun hw ↦ hw_top.not_lt (hΛ_Linfty hw)
  have : Λ.HasOrthogonalProjection := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hΛ_closed
  let g : H := w - Λ.starProjection w
  have hg_ne : g ≠ 0 := fun h0 ↦ hw_not_mem (sub_eq_zero.mp h0 ▸ Λ.starProjection_apply_mem w)
  have hg_supp : E_Sc g = g := by
    obtain ⟨u, _, hu_eq⟩ := Λ.starProjection_apply_mem w
    have hproj : E_Sc (Λ.starProjection w) = Λ.starProjection w := by
      rw [← hu_eq]
      exact congrArg (fun L : H →L[ℂ] H ↦ L u)
        (timeLimitingOp_comp_self T.hcm.measure Sᶜ hS.compl)
    dsimp only [g]; rw [map_sub, hw_supp, hproj]
  have hE_Sc_adj : ContinuousLinearMap.adjoint E_Sc = E_Sc :=
    (ContinuousLinearMap.star_eq_adjoint E_Sc).symm.trans
      (isSelfAdjoint_timeLimitingOp T.hcm.measure Sᶜ hS.compl).star_eq
  have hFg : F_F g = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    have h1 : inner ℂ (F_F g) (F_F g) = inner ℂ (F_F (F_F g)) g := by
      calc inner ℂ (F_F g) (F_F g)
          = inner ℂ (ContinuousLinearMap.adjoint F_F (F_F g)) g :=
            (ContinuousLinearMap.adjoint_inner_left F_F g (F_F g)).symm
        _ = inner ℂ (F_F (F_F g)) g := by rw [hF_F_adj]
    have h2 : inner ℂ (F_F (F_F g)) g = inner ℂ (E_Sc (F_F (F_F g))) g := by
      calc inner ℂ (F_F (F_F g)) g = inner ℂ (F_F (F_F g)) (E_Sc g) := by rw [hg_supp]
        _ = inner ℂ (ContinuousLinearMap.adjoint E_Sc (F_F (F_F g))) g :=
            (ContinuousLinearMap.adjoint_inner_left E_Sc g (F_F (F_F g))).symm
        _ = inner ℂ (E_Sc (F_F (F_F g))) g := by rw [hE_Sc_adj]
    rw [h1, h2]
    exact Submodule.inner_right_of_mem_orthogonal (hE_FF_mem (F_F g))
      (Λ.sub_starProjection_mem_orthogonal w)
  have hg_freq : F_Fc g = g := by
    have hsub := T.freqLimitingOp_sub_self F hF g
    change F_F g - g = -(F_Fc g) at hsub
    rw [hFg, zero_sub] at hsub
    exact (neg_inj.mp hsub).symm
  exact ⟨g, hg_ne, hg_supp, hg_freq⟩

/-- Lemma 5.12 (`main.tex:1679-1693`), normalized witness: if $S, F \subseteq \mathbb{R}^d$ are
measurable sets of finite $\mu$-measure, there exists $f \in L^2(\Omega, \mu)$ with
$\|f\|_{2,\mu} = 1$, $E_{S^c} f = f$, and $F_{F^c} f = f$. -/
theorem exists_unit_support_compl {S F : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞) :
    ∃ f : Lp ℂ 2 T.hcm.measure,
      ‖f‖ = 1 ∧
      timeLimitingOp T.hcm.measure Sᶜ hS.compl f = f ∧
      T.freqLimitingOp Fᶜ hF.compl f = f := by
  obtain ⟨g, hg_ne, hg_S, hg_F⟩ := T.exists_nonzero_support_compl hS hF hS_fin hF_fin
  have hnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  refine ⟨((‖g‖⁻¹ : ℝ) : ℂ) • g, ?_, by rw [map_smul, hg_S], by rw [map_smul, hg_F]⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
    inv_mul_cancel₀ hnorm.ne']

end SupportComplement

end FourierLikeTransform

end Papers.arxiv_1711_05418
