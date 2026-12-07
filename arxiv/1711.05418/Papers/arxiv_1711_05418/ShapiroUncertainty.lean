module

public import Papers.arxiv_1711_05418.PhaseSpaceOperator
public import Papers.arxiv_1711_05418.GapUncertainty
public import Papers.arxiv_1711_05418.UncertaintyL2

import Papers.arxiv_1711_05418.SchattenCriteria
import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

/-!
# Shapiro-Type Uncertainty Principles and Phase-Space Non-Vacuity

Shapiro-type uncertainty principles on $L^2(\Omega, \mu)$ for Fourier-like integral transforms
(Ghobber, `arXiv:1711.05418v1`, Section 1 Theorem A, Section 5.1, and Section 5.2), proved under
standard Lean axioms:
1. Eigenfunction span localization $V_{n(\varepsilon, S, F)} \subseteq L^2(\varepsilon, S, F)$.
2. Finite dimensionality of orthonormal systems in $L^2(\varepsilon_1, \varepsilon_2, S, F)$
   (Theorem 5.7) and in dispersion-bounded balls (Corollary 5.8).
3. Uniform dyadic dispersion lower bound for unit vectors (Corollary 5.9), Shapiro's quantitative
   sum dispersion inequality for orthonormal sequences (Theorem 5.10 / Theorem A(1)), and
   unboundedness of the supremum sum (Corollary 5.11).
4. Strong uncertainty principle for orthonormal bases: unboundedness of the dispersion product
   (Theorem 5.13 / Theorem A(2)).
5. Joint non-vacuity instantiation on `euclideanFourierTransform d` ($d \ge 1$).

## Main declarations

* `FourierLikeTransform.mem_L2PhaseSpaceSet_of_mem_span_eigenfunctions`.
* `FourierLikeTransform.card_lt_of_orthonormal_mem_L2LocalizedSet`,
  `card_lt_of_orthonormal_mem_L2LocalizedSet_of_pos`, `not_orthonormal_seq_mem_L2LocalizedSet`.
* `FourierLikeTransform.mem_L2LocalizedSet_of_weightedL2ENorm_le`,
  `card_le_of_orthonormal_weightedL2ENorm_le`.
* `FourierLikeTransform.exists_int_le_max_weightedL2ENorm`, `shapiro_sum_dispersion_ge`,
  `shapiro_sup_max_dispersion_ge`, `shapiro_iSup_add_dispersion_eq_top`.
* `FourierLikeTransform.shapiro_iSup_mul_dispersion_eq_top`.
* `Papers.arxiv_1711_05418.euclidean_phaseSpace_joint_witness`.

## Source correspondence

Formalized from S. Ghobber, *Fourier-like multipliers and applications for integral operators*
(`arXiv:1711.05418v1`), Theorem A (`main.tex:310-325`), Section 5.1 (`main.tex:1415-1422`), and
Section 5.2 (Theorem 5.7 `main.tex:1513-1519`, Corollary 5.8 `main.tex:1532-1540`, Corollary 5.9
`main.tex:1574-1580`, Theorem 5.10 `main.tex:1583-1590`, Corollary 5.11 `main.tex:1642-1653`, and
Theorem 5.13 `main.tex:1697-1702`).
-/

public section

noncomputable section

open Complex Filter Finset InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace ComplexInnerProductSpace

namespace Papers.arxiv_1711_05418

/-! ### 0. Internal Orthogonality, Dyadic Partition, and Cauchy–Schwarz Helpers -/

section Helpers

private lemma norm_sum_sq_of_orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : ℕ → H} (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0) (u : Finset ℕ) :
    ‖∑ n ∈ u, v n‖ ^ 2 = ∑ n ∈ u, ‖v n‖ ^ 2 := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq (𝕜 := ℂ), ih, inner_sum]
    simp [Finset.sum_eq_zero fun j hj ↦ horth a j fun h ↦ ha (h ▸ hj)]

private lemma enorm_Lp_sq_eq_lintegral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (g : Lp ℂ 2 μ) : ‖g‖ₑ ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable g)]
  simp only [ENNReal.toReal_ofNat, one_div]; exact ENNReal.rpow_inv_rpow two_ne_zero _

private lemma weightedL2ENorm_sq_eq_lintegral {d : ℕ} (hcm : HomogeneousConeMeasure d) (s : ℝ)
    (g : Lp ℂ 2 hcm.measure) :
    weightedL2ENorm hcm.measure s g ^ (2 : ℝ) =
      ∫⁻ x, (ENNReal.ofReal (‖x‖ ^ s) * ‖g x‖ₑ) ^ (2 : ℝ) ∂hcm.measure := by
  have hm : AEStronglyMeasurable (fun x ↦ (‖x‖ ^ s : ℝ) • g x) hcm.measure :=
    (Complex.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.pow_const s)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g)
  rw [weightedL2ENorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := (2 : ℝ≥0∞)) two_ne_zero
    ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat, one_div]; rw [ENNReal.rpow_inv_rpow two_ne_zero]
  exact lintegral_congr fun x ↦ by
    rw [eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) s)]

private lemma inner_sq_le_of_timeLimitingOp_compl_closedBall {d : ℕ}
    (hcm : HomogeneousConeMeasure d) {s R M : ℝ} (hs : 0 < s) (hR : 0 < R) (hM : 0 ≤ M)
    {g h : Lp ℂ 2 hcm.measure} (hg : ‖g‖ = 1)
    (hg_supp : timeLimitingOp hcm.measure
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ
      measurableSet_closedBall.compl g = g)
    (hh_bound : weightedL2ENorm hcm.measure s h ≤ ENNReal.ofReal M) :
    ‖⟪g, h⟫_ℂ‖ ^ 2 ≤ R ^ (-2 * s) * M ^ 2 := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  let u : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ‖g x‖ₑ
  let v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖x‖ ^ s) * ‖h x‖ₑ
  have hu : AEMeasurable u hcm.measure := (Lp.aestronglyMeasurable g).eNorm
  have hv : AEMeasurable v hcm.measure :=
    (ENNReal.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.pow_const s)).aemeasurable.mul (Lp.aestronglyMeasurable h).eNorm
  have hae_pt : ∀ᵐ x ∂hcm.measure, ‖⟪(g : EuclideanSpace ℝ (Fin d) → ℂ) x, h x⟫_ℂ‖ₑ ≤
      ENNReal.ofReal (R ^ (-s)) * (u x * v x) := by
    filter_upwards [coeFn_timeLimitingOp hcm.measure Bᶜ measurableSet_closedBall.compl g]
      with x hx
    rw [hg_supp] at hx
    by_cases hxB : x ∈ Bᶜ
    · have hRx : R < ‖x‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hxB
      have h1 : (1 : ℝ) ≤ R ^ (-s) * ‖x‖ ^ s :=
        (by rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero] :
          (1 : ℝ) = R ^ (-s) * R ^ s).le.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hR.le hRx.le hs.le) (Real.rpow_nonneg hR.le _))
      calc ‖⟪(g : EuclideanSpace ℝ (Fin d) → ℂ) x, h x⟫_ℂ‖ₑ
          = (u x * ‖h x‖ₑ) * 1 := by simp [u, RCLike.inner_apply, eNorm_mul, mul_comm]
        _ ≤ (u x * ‖h x‖ₑ) * ENNReal.ofReal (R ^ (-s) * ‖x‖ ^ s) :=
            mul_le_mul_right (ENNReal.one_le_ofReal.mpr h1) _
        _ = ENNReal.ofReal (R ^ (-s)) * (u x * v x) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]; dsimp only [v]; ring
    · have hg0 : (g : EuclideanSpace ℝ (Fin d) → ℂ) x = 0 := by
        rw [hx, Set.indicator_of_notMem hxB]
      simp [hg0]
  have hinner_enorm : ‖⟪g, h⟫_ℂ‖ₑ ≤ ENNReal.ofReal (R ^ (-s) * M) := by
    calc ‖⟪g, h⟫_ℂ‖ₑ
        = ‖∫ x, ⟪(g : EuclideanSpace ℝ (Fin d) → ℂ) x, h x⟫_ℂ ∂hcm.measure‖ₑ := by rw [L2.inner_def]
      _ ≤ ∫⁻ x, ‖⟪(g : EuclideanSpace ℝ (Fin d) → ℂ) x, h x⟫_ℂ‖ₑ ∂hcm.measure :=
            eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x, ENNReal.ofReal (R ^ (-s)) * (u x * v x) ∂hcm.measure := lintegral_mono_ae hae_pt
      _ = ENNReal.ofReal (R ^ (-s)) * ∫⁻ x, (u * v) x ∂hcm.measure :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (R ^ (-s)) * ((∫⁻ x, u x ^ (2 : ℝ) ∂hcm.measure) ^ (1 / 2 : ℝ) *
            (∫⁻ x, v x ^ (2 : ℝ) ∂hcm.measure) ^ (1 / 2 : ℝ)) := mul_le_mul_right
            (ENNReal.lintegral_mul_le_Lp_mul_Lq hcm.measure Real.HolderConjugate.two_two hu hv) _
      _ = ENNReal.ofReal (R ^ (-s)) * (‖g‖ₑ * weightedL2ENorm hcm.measure s h) := by
            rw [← enorm_Lp_sq_eq_lintegral g, ← weightedL2ENorm_sq_eq_lintegral hcm s h,
              one_div, ENNReal.rpow_rpow_inv two_ne_zero, ENNReal.rpow_rpow_inv two_ne_zero]
      _ ≤ ENNReal.ofReal (R ^ (-s)) * (1 * ENNReal.ofReal M) := by
            rw [← ofReal_norm, hg, ENNReal.ofReal_one]
            exact mul_le_mul_right (mul_le_mul_right hh_bound _) _
      _ = ENNReal.ofReal (R ^ (-s) * M) := by
            rw [one_mul, ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
  rw [← ofReal_norm] at hinner_enorm
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hR.le _) hM)).mp
    hinner_enorm
  refine (pow_le_pow_left₀ (norm_nonneg _) hreal 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_two (R ^ (-s)), ← Real.rpow_mul hR.le, neg_mul, mul_comm s 2, ← neg_mul]

private lemma exists_dyadic_zpow_interval {x : ℝ} (hx : 0 < x) :
    ∃ k : ℤ, (2 : ℝ) ^ (-k : ℤ) < x ∧ x ≤ (2 : ℝ) ^ (-k + 1 : ℤ) := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt x⁻¹ one_lt_two
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt x one_lt_two
  have ha_lt : (2 : ℝ) ^ (-(a : ℤ)) < x := by
    rw [zpow_neg, zpow_natCast]; exact inv_lt_of_inv_lt₀ hx ha
  have hex : ∃ m : ℕ, x ≤ (2 : ℝ) ^ (-(a : ℤ) + (m : ℤ)) :=
    ⟨a + b, hb.le.trans_eq (by rw [Nat.cast_add, neg_add_cancel_left, zpow_natCast])⟩
  classical
  have hm_pos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun hm0 ↦ by
    have h0 := Nat.find_spec hex; rw [hm0, Int.ofNat_zero, add_zero] at h0; exact ha_lt.not_ge h0
  refine ⟨(a : ℤ) - ((Nat.find hex - 1 : ℕ) : ℤ), ?_, (Nat.find_spec hex).trans_eq (by
    congr 1; have : 1 ≤ Nat.find hex := hm_pos; omega)⟩
  have hmin : (2 : ℝ) ^ (-(a : ℤ) + ((Nat.find hex - 1 : ℕ) : ℤ)) < x :=
    lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one))
  rwa [show -((a : ℤ) - ((Nat.find hex - 1 : ℕ) : ℤ)) =
    -(a : ℤ) + ((Nat.find hex - 1 : ℕ) : ℤ) by omega]

end Helpers

namespace FourierLikeTransform

variable {d : ℕ} (T : FourierLikeTransform d)

/-! ### 1. Eigenfunction Span Localization (Section 5.1) -/

/-- Every vector in the finite-dimensional span $V_{n(\varepsilon, S, F)} =
\mathrm{span}\{\varphi_n : n < n(\varepsilon, S, F)\}$ belongs to $L^2(\varepsilon, S, F)$. -/
theorem mem_L2PhaseSpaceSet_of_mem_span_eigenfunctions
    {ε : ℝ} (hε : ε < 1) {S F : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞)
    {f : Lp ℂ 2 T.hcm.measure}
    (hf : f ∈ Submodule.span ℂ
      (T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin ''
        Set.Iio (eigenvalueCount (T.phaseSpaceEigenvalues hS hF hS_fin hF_fin) ε))) :
    f ∈ T.L2PhaseSpaceSet ε S F hS hF := by
  let lam := T.phaseSpaceEigenvalues hS hF hS_fin hF_fin
  let φ := T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin
  let N := eigenvalueCount lam ε
  have hN := lt_eigenvalueCount_iff (T.antitone_phaseSpaceEigenvalues hS hF hS_fin hF_fin)
    (T.tendsto_phaseSpaceEigenvalues_atTop hS hF hS_fin hF_fin) hε
  have hmem_span : ∀ g ∈ Submodule.span ℂ (φ '' Set.Iio N),
      ∃ c : ℕ → ℂ, g = ∑ n ∈ Finset.range N, c n • φ n := fun g hg ↦ by
    induction hg using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, hk, rfl⟩
      exact ⟨fun n ↦ if n = k then 1 else 0, by
        rw [Finset.sum_eq_single k (fun n _ hne ↦ by simp [hne])
          (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot)]; simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨cx, rfl⟩ := hx; obtain ⟨cy, rfl⟩ := hy
      exact ⟨cx + cy, by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul a x _ hx => obtain ⟨cx, rfl⟩ := hx; exact ⟨a • cx, by simp [Finset.smul_sum, smul_smul]⟩
  obtain ⟨c, rfl⟩ := hmem_span f hf
  have hnorm_φ {n : ℕ} (hn : n ∈ Finset.range N) : ‖φ n‖ = 1 :=
    T.norm_phaseSpaceEigenfunctions hS hF hS_fin hF_fin
      ((sub_pos.mpr hε).trans_le ((hN n).mp (Finset.mem_range.mp hn))).ne'
  have hnorm_sq : ‖∑ n ∈ Finset.range N, c n • φ n‖ ^ 2 = ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := by
    rw [norm_sum_sq_of_orth fun i j hij ↦ by
      rw [inner_smul_left, inner_smul_right,
        T.inner_phaseSpaceEigenfunctions_eq_zero hS hF hS_fin hF_fin hij, mul_zero, mul_zero]]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [norm_smul, hnorm_φ hn, mul_one]
  have hLf : T.phaseSpaceOp S F hS hF (∑ n ∈ Finset.range N, c n • φ n) =
      ∑ n ∈ Finset.range N, (c n * (lam n : ℂ)) • φ n := by
    rw [map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul]; dsimp only [lam, φ]
    rw [T.phaseSpaceOp_phaseSpaceEigenfunctions hS hF hS_fin hF_fin n, smul_smul, mul_comm]
  have hinner : (⟪T.phaseSpaceOp S F hS hF (∑ n ∈ Finset.range N, c n • φ n),
      ∑ n ∈ Finset.range N, c n • φ n⟫_ℂ).re = ∑ n ∈ Finset.range N, lam n * ‖c n‖ ^ 2 := by
    rw [hLf, sum_inner, ← Complex.reCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [inner_sum, Finset.sum_eq_single n (fun m _ hmn ↦ by
        rw [inner_smul_left, inner_smul_right,
          T.inner_phaseSpaceEigenfunctions_eq_zero hS hF hS_fin hF_fin hmn.symm, mul_zero,
          mul_zero]) (fun hnot ↦ absurd hn hnot),
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm_φ hn,
      Complex.reCLM_apply, RCLike.ofReal_one, one_pow, mul_one, map_mul, Complex.conj_ofReal,
      mul_right_comm _ (lam n : ℂ), Complex.conj_mul', mul_comm, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [T.mem_L2PhaseSpaceSet_iff, hnorm_sq, hinner, Finset.mul_sum]
  exact Finset.sum_le_sum fun n hn ↦
    mul_le_mul_of_nonneg_right ((hN n).mp (Finset.mem_range.mp hn)) (sq_nonneg _)

/-! ### 2. Theorem 5.7: Finite Dimensionality in $L^2(\varepsilon_1, \varepsilon_2, S, F)$ -/

/-- Theorem 5.7 (`main.tex:1513-1519`): if $\{f_n\}_{n=1}^N$ ($N \ge 1$) is an
orthonormal system in $L^2(\varepsilon_1, \varepsilon_2, S, F)$ with $0 < \varepsilon_1 < 1$ and
$2\varepsilon_1 + \varepsilon_2 < 1$, then $N < c_{\mathcal{K}}^2 \mu(S)\mu(F) /
(1 - 2\varepsilon_1 - \varepsilon_2)$. -/
theorem card_lt_of_orthonormal_mem_L2LocalizedSet
    {ε₁ ε₂ : ℝ} (hε₁₀ : 0 < ε₁) (hε₁₁ : ε₁ < 1) (hε : 2 * ε₁ + ε₂ < 1)
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞)
    {N : ℕ} (hN : 0 < N) (f : Fin N → Lp ℂ 2 T.hcm.measure) (hf : Orthonormal ℂ f)
    (hmem : ∀ i, f i ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF) :
    (N : ℝ) < T.cK ^ 2 * (T.hcm.measure.real S * T.hcm.measure.real F) /
      (1 - 2 * ε₁ - ε₂) := by
  have h1ε : 0 < 1 - 2 * ε₁ - ε₂ := by linarith
  have hi (i : Fin N) : 1 - 2 * ε₁ - ε₂ < (⟪T.phaseSpaceOp S F hS hF (f i), f i⟫_ℂ).re := by
    have hlt := T.re_inner_sub_phaseSpaceOp_lt_of_mem_L2LocalizedSet hε₁₀ hε₁₁ hS hF (hmem i)
    rw [inner_sub_left, Complex.sub_re, ← RCLike.re_eq_complex_re,
      inner_self_eq_norm_sq (𝕜 := ℂ), hf.1 i, one_pow, mul_one, RCLike.re_eq_complex_re] at hlt
    linarith
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin N)) fun i _ ↦ hi i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
  have hsum_le := T.sum_re_inner_phaseSpaceOp_le hS hF hS_fin hF_fin f hf
  rw [lt_div_iff₀ h1ε]; linarith

/-- Theorem 5.7 for arbitrary $N \in \mathbb{N}$ when $\mu(S) > 0$ and $\mu(F) > 0$. -/
theorem card_lt_of_orthonormal_mem_L2LocalizedSet_of_pos
    {ε₁ ε₂ : ℝ} (hε₁₀ : 0 < ε₁) (hε₁₁ : ε₁ < 1) (hε : 2 * ε₁ + ε₂ < 1)
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_pos : 0 < T.hcm.measure S) (hF_pos : 0 < T.hcm.measure F)
    (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞)
    (N : ℕ) (f : Fin N → Lp ℂ 2 T.hcm.measure) (hf : Orthonormal ℂ f)
    (hmem : ∀ i, f i ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF) :
    (N : ℝ) < T.cK ^ 2 * (T.hcm.measure.real S * T.hcm.measure.real F) /
      (1 - 2 * ε₁ - ε₂) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hcK := T.hcK; have h1ε : 0 < 1 - 2 * ε₁ - ε₂ := by linarith
    have hmS : 0 < T.hcm.measure.real S := ENNReal.toReal_pos hS_pos.ne' hS_fin.ne
    have hmF : 0 < T.hcm.measure.real F := ENNReal.toReal_pos hF_pos.ne' hF_fin.ne
    simpa only [Nat.cast_zero] using div_pos (mul_pos (sq_pos_of_pos hcK) (mul_pos hmS hmF)) h1ε
  · exact T.card_lt_of_orthonormal_mem_L2LocalizedSet hε₁₀ hε₁₁ hε hS hF
      hS_fin hF_fin hN f hf hmem

/-- No infinite orthonormal sequence $\{f_n\}_{n \in \mathbb{N}}$ can lie in
$L^2(\varepsilon_1, \varepsilon_2, S, F)$ when $2\varepsilon_1 + \varepsilon_2 < 1$ and
$\mu(S), \mu(F) < \infty$. -/
theorem not_orthonormal_seq_mem_L2LocalizedSet
    {ε₁ ε₂ : ℝ} (hε₁₀ : 0 < ε₁) (hε₁₁ : ε₁ < 1) (hε : 2 * ε₁ + ε₂ < 1)
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞) :
    ¬ ∃ f : ℕ → Lp ℂ 2 T.hcm.measure,
      Orthonormal ℂ f ∧ ∀ n, f n ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF := by
  rintro ⟨f, hf, hmem⟩
  let B := T.cK ^ 2 * (T.hcm.measure.real S * T.hcm.measure.real F) / (1 - 2 * ε₁ - ε₂)
  have hlt := T.card_lt_of_orthonormal_mem_L2LocalizedSet hε₁₀ hε₁₁ hε hS hF
    hS_fin hF_fin (N := Nat.floor B + 1) (Nat.succ_pos _) (f ∘ Fin.val)
    (hf.comp Fin.val Fin.val_injective) (fun i ↦ hmem i.1)
  rw [Nat.cast_add, Nat.cast_one] at hlt; linarith [Nat.lt_floor_add_one B]

/-! ### 3. Corollary 5.8: Finite Dimensionality for Uniformly Bounded Dispersions -/

/-- Corollary 5.8, localization step (`main.tex:1532-1555`): if $\|f\|_{2,\mu} = 1$,
$\||x|^s f\|_{2,\mu}^{1/s} \le A_1$, and $\||\xi|^s \mathcal{T} f\|_{2,\mu}^{1/s} \le A_2$,
then $f \in L^2(\tfrac{1}{4}, \tfrac{1}{4}, B_{4^{1/s} A_1}, B_{4^{1/s} A_2})$. -/
theorem mem_L2LocalizedSet_of_weightedL2ENorm_le
    {s A₁ A₂ : ℝ} (hs : 0 < s) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    {f : Lp ℂ 2 T.hcm.measure} (hf : ‖f‖ = 1)
    (hw₁ : weightedL2ENorm T.hcm.measure s f ^ s⁻¹ ≤ ENNReal.ofReal A₁)
    (hw₂ : weightedL2ENorm T.hcm.measure s (T.transform f) ^ s⁻¹ ≤ ENNReal.ofReal A₂) :
    f ∈ T.L2LocalizedSet (1 / 4) (1 / 4)
      (Metric.closedBall 0 (4 ^ s⁻¹ * A₁)) (Metric.closedBall 0 (4 ^ s⁻¹ * A₂))
      measurableSet_closedBall measurableSet_closedBall := by
  have hstep {A : ℝ} (hA : 0 < A) {g : Lp ℂ 2 T.hcm.measure} (hg : ‖g‖ = 1)
      (hw : weightedL2ENorm T.hcm.measure s g ^ s⁻¹ ≤ ENNReal.ofReal A) :
      IsEpsConcentrated T.hcm.measure (1 / 4) (Metric.closedBall 0 (4 ^ s⁻¹ * A))
        measurableSet_closedBall g := by
    have h4 : (0 : ℝ) < 4 ^ s⁻¹ := by positivity
    have hr : 0 < 4 ^ s⁻¹ * A := mul_pos h4 hA
    have hw2s : weightedL2ENorm T.hcm.measure s g ^ (2 : ℝ) ≤ ENNReal.ofReal (A ^ (2 * s)) := by
      have hp := ENNReal.rpow_le_rpow hw (by positivity : 0 ≤ 2 * s)
      rwa [← ENNReal.rpow_mul, show s⁻¹ * (2 * s) = 2 by field_simp [hs.ne'],
        ENNReal.ofReal_rpow_of_pos hA] at hp
    have hprod : (4 ^ s⁻¹ * A) ^ (-s * 2) * A ^ (2 * s) = (1 / 4 : ℝ) ^ 2 := by
      rw [Real.mul_rpow h4.le hA.le, ← Real.rpow_mul zero_le_four,
        show s⁻¹ * (-s * 2) = -2 by field_simp [hs.ne'], mul_assoc, ← Real.rpow_add hA,
        show -s * 2 + 2 * s = 0 by ring, Real.rpow_zero, mul_one]; norm_num
    have hsq : ‖timeLimitingOp T.hcm.measure (Metric.closedBall 0 (4 ^ s⁻¹ * A))ᶜ
        measurableSet_closedBall.compl g‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ 2) :=
      (T.enorm_timeLimitingOp_compl_closedBall_sq_le hr hs g).trans ((mul_le_mul_right hw2s _
        ).trans_eq (by rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), hprod]))
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), Real.rpow_two] at hsq
    rw [isEpsConcentrated_iff]
    refine ⟨norm_ne_zero_iff.mp (hg ▸ one_ne_zero), ?_⟩
    rw [hg, mul_one]; exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  refine (T.mem_L2LocalizedSet_iff _ _ _ _ _ _ f).mpr ⟨hstep hA₁ hf hw₁, ?_⟩
  rw [T.isEpsBandlimited_iff_transform_isEpsConcentrated]
  exact hstep hA₂ (by rw [T.transform.norm_map, hf]) hw₂

/-- Corollary 5.8 (`main.tex:1532-1540`): for every $s > 0$, there exists $C > 0$ depending only on
$\mathcal{T}$ and $s$ such that any orthonormal system $\{f_n\}_{n=1}^N$ satisfying
$\||x|^s f_n\|_{2,\mu}^{1/s} \le A_1$ and $\||\xi|^s \mathcal{T} f_n\|_{2,\mu}^{1/s} \le A_2$
has $N \le C (A_1 A_2)^{2a}$. -/
theorem card_le_of_orthonormal_weightedL2ENorm_le {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (A₁ A₂ : ℝ), 0 < A₁ → 0 < A₂ →
      ∀ (N : ℕ) (f : Fin N → Lp ℂ 2 T.hcm.measure), Orthonormal ℂ f →
      (∀ n, weightedL2ENorm T.hcm.measure s (f n) ^ s⁻¹ ≤ ENNReal.ofReal A₁) →
      (∀ n, weightedL2ENorm T.hcm.measure s (T.transform (f n)) ^ s⁻¹ ≤ ENNReal.ofReal A₂) →
      (N : ℝ) ≤ C * (A₁ * A₂) ^ (2 * T.hcm.a) := by
  have ha := T.hcm.ha; have hcK := T.hcK; have hQ := T.hcm.radialConst_pos
  let k : ℝ := T.hcm.radialConst / (2 * T.hcm.a) * (4 ^ s⁻¹) ^ (2 * T.hcm.a)
  have hk_pos : 0 < k := by positivity
  refine ⟨4 * T.cK ^ 2 * k ^ 2, by positivity, fun A₁ A₂ hA₁ hA₂ N f hf hw₁ hw₂ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero]; positivity
  · let r₁ := 4 ^ s⁻¹ * A₁; let r₂ := 4 ^ s⁻¹ * A₂
    have hr₁ : 0 < r₁ := mul_pos (by positivity) hA₁
    have hr₂ : 0 < r₂ := mul_pos (by positivity) hA₂
    have hlt := T.card_lt_of_orthonormal_mem_L2LocalizedSet
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
      (by norm_num : 2 * (1 / 4 : ℝ) + 1 / 4 < 1) measurableSet_closedBall measurableSet_closedBall
      (T.hcm.measure_closedBall_zero_ne_top hr₁).lt_top
      (T.hcm.measure_closedBall_zero_ne_top hr₂).lt_top hN f hf fun i ↦
      T.mem_L2LocalizedSet_of_weightedL2ENorm_le hs hA₁ hA₂ (hf.1 i) (hw₁ i) (hw₂ i)
    refine hlt.le.trans_eq ?_
    rw [T.hcm.measureReal_closedBall_zero hr₁, T.hcm.measureReal_closedBall_zero hr₂,
      Real.mul_rpow (by positivity) hA₁.le, Real.mul_rpow (by positivity) hA₂.le,
      show (1 - 2 * (1 / 4 : ℝ) - 1 / 4) = 4⁻¹ by norm_num, div_inv_eq_mul,
      Real.mul_rpow hA₁.le hA₂.le]; dsimp only [k]; ring

/-! ### 4. Corollary 5.9 and Theorem 5.10 / Theorem A(1) -/

/-- Corollary 5.9 (`main.tex:1574-1580`), uniform unit-vector form: for every
$s > 0$, there exists $j_0 \in \mathbb{Z}$ depending only on $\mathcal{T}$ and $s$ such that
$\max(\||x|^s f\|_{2,\mu}, \||\xi|^s \mathcal{T} f\|_{2,\mu}) \ge 2^{s(j_0 - 1)}$ for every
unit vector $f \in L^2(\Omega, \mu)$. -/
theorem exists_int_le_max_weightedL2ENorm {s : ℝ} (hs : 0 < s) :
    ∃ j₀ : ℤ, ∀ f : Lp ℂ 2 T.hcm.measure, ‖f‖ = 1 →
      ENNReal.ofReal ((2 : ℝ) ^ (s * ((j₀ : ℝ) - 1))) ≤
        max (weightedL2ENorm T.hcm.measure s f)
          (weightedL2ENorm T.hcm.measure s (T.transform f)) := by
  obtain ⟨C, hC, hadd⟩ := T.heisenberg_uncertainty_L2_add_sq hs
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((Real.sqrt (C / 2))⁻¹) (Real.one_lt_rpow one_lt_two hs)
  refine ⟨-(k : ℤ) + 1, fun f hf ↦ ?_⟩
  let M := max (weightedL2ENorm T.hcm.measure s f)
    (weightedL2ENorm T.hcm.measure s (T.transform f))
  have h1 := hadd f
  rw [← ofReal_norm, hf, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one] at h1
  have hC_eq : ENNReal.ofReal C = (2 : ℝ≥0∞) * ENNReal.ofReal (C / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]; ring_nf
  have h3 := ENNReal.rpow_le_rpow ((ENNReal.mul_le_mul_iff_right two_ne_zero
    ENNReal.ofNat_ne_top).mp (hC_eq ▸ h1.trans (by
      rw [two_mul]
      exact add_le_add (ENNReal.rpow_le_rpow (le_max_left _ _) zero_le_two)
        (ENNReal.rpow_le_rpow (le_max_right _ _) zero_le_two)))) (by positivity : (0 : ℝ) ≤ 2⁻¹)
  rw [ENNReal.rpow_rpow_inv two_ne_zero,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h3
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h3
  have hk_lt : (2 : ℝ) ^ (-((k : ℝ) * s)) < Real.sqrt (C / 2) := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_of_inv_lt₀ (Real.sqrt_pos.mpr (by positivity)) (hk.trans_eq (by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ s) k, ← Real.rpow_mul zero_le_two, mul_comm s (k : ℝ)]))
  exact le_trans (le_of_eq (by congr 1; push_cast; ring)) hk_lt.le

/-- Corollary 5.9 (`main.tex:1574-1580`), orthonormal sequence form. -/
theorem exists_int_le_max_weightedL2ENorm_orthonormal {s : ℝ} (hs : 0 < s) :
    ∃ j₀ : ℤ, ∀ (f : ℕ → Lp ℂ 2 T.hcm.measure), Orthonormal ℂ f → ∀ n,
      ENNReal.ofReal ((2 : ℝ) ^ (s * ((j₀ : ℝ) - 1))) ≤
        max (weightedL2ENorm T.hcm.measure s (f n))
          (weightedL2ENorm T.hcm.measure s (T.transform (f n))) :=
  let ⟨j₀, hj₀⟩ := T.exists_int_le_max_weightedL2ENorm hs
  ⟨j₀, fun f hf n ↦ hj₀ (f n) (hf.1 n)⟩

/-- Theorem 5.10 / Theorem A(1) (Eq. `(1.11)`, `main.tex:310-318`, `main.tex:1583-1590`): for every
$s > 0$, there exists $C > 0$ such that for any orthonormal sequence $\{f_n\}_{n \in \mathbb{N}}$ in
$L^2(\Omega, \mu)$ and any $N \ge 1$,
$\sum_{n < N} (\||x|^s f_n\|_{2,\mu}^2 + \||\xi|^s \mathcal{T} f_n\|_{2,\mu}^2) \ge
C N^{1 + s/(2a)}$. -/
theorem shapiro_sum_dispersion_ge {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (f : ℕ → Lp ℂ 2 T.hcm.measure), Orthonormal ℂ f → ∀ (N : ℕ), 1 ≤ N →
      ENNReal.ofReal (C * (N : ℝ) ^ (1 + s / (2 * T.hcm.a))) ≤
        ∑ n ∈ Finset.range N,
          (weightedL2ENorm T.hcm.measure s (f n) ^ (2 : ℝ) +
            weightedL2ENorm T.hcm.measure s (T.transform (f n)) ^ (2 : ℝ)) := by
  classical
  have ha := T.hcm.ha
  obtain ⟨C₀, hC₀, hcard⟩ := T.card_le_of_orthonormal_weightedL2ENorm_le hs
  let C : ℝ := 2⁻¹ * (2 * C₀) ^ (-(s / (2 * T.hcm.a)))
  refine ⟨C, by positivity, fun f hf N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let R : ℝ := ((N : ℝ) / (2 * C₀)) ^ (4 * T.hcm.a)⁻¹
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  let S_R : Finset ℕ := (Finset.range N).filter fun n ↦
    weightedL2ENorm T.hcm.measure s (f n) ^ s⁻¹ ≤ ENNReal.ofReal R ∧
      weightedL2ENorm T.hcm.measure s (T.transform (f n)) ^ s⁻¹ ≤ ENNReal.ofReal R
  let T_R : Finset ℕ := Finset.range N \ S_R
  let e := S_R.equivFin
  have hS_card : (S_R.card : ℝ) ≤ (N : ℝ) / 2 := by
    refine (hcard R R hR_pos hR_pos S_R.card (fun i ↦ f (e.symm i).1)
      (hf.comp (fun i ↦ (e.symm i).1) (Subtype.val_injective.comp e.symm.injective))
      (fun i ↦ (Finset.mem_filter.mp (e.symm i).2).2.1)
      (fun i ↦ (Finset.mem_filter.mp (e.symm i).2).2.2)).trans_eq ?_
    dsimp only [R]
    rw [← sq, ← Real.rpow_natCast R 2, Nat.cast_ofNat, ← Real.rpow_mul hR_pos.le,
      show (2 : ℝ) * (2 * T.hcm.a) = 4 * T.hcm.a by ring, ← Real.rpow_mul (by positivity),
      inv_mul_cancel₀ (by positivity), Real.rpow_one]
    field_simp [hC₀.ne']
  have hT_card : (N : ℝ) / 2 ≤ T_R.card := by
    have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : S_R ⊆ _)
    change T_R.card + S_R.card = (Finset.range N).card at hsplit
    rw [Finset.card_range] at hsplit
    have hreal : (T_R.card : ℝ) + S_R.card = N := by exact_mod_cast hsplit
    linarith
  have hterm {n : ℕ} (hn : n ∈ T_R) :
      ENNReal.ofReal (R ^ (2 * s)) ≤
        weightedL2ENorm T.hcm.measure s (f n) ^ (2 : ℝ) +
          weightedL2ENorm T.hcm.measure s (T.transform (f n)) ^ (2 : ℝ) := by
    rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_and_or, not_le, not_le] at hn
    have hpow {g : Lp ℂ 2 T.hcm.measure}
        (hg : ENNReal.ofReal R < weightedL2ENorm T.hcm.measure s g ^ s⁻¹) :
        ENNReal.ofReal (R ^ (2 * s)) ≤ weightedL2ENorm T.hcm.measure s g ^ (2 : ℝ) := by
      have hp := ENNReal.rpow_le_rpow hg.le (by positivity : 0 ≤ 2 * s)
      rwa [← ENNReal.rpow_mul, show s⁻¹ * (2 * s) = 2 by field_simp [hs.ne'],
        ENNReal.ofReal_rpow_of_pos hR_pos] at hp
    rcases hn.2 hn.1 with h1 | h2
    · exact (hpow h1).trans le_self_add
    · exact (hpow h2).trans le_add_self
  have halg : (N : ℝ) / 2 * R ^ (2 * s) = C * (N : ℝ) ^ (1 + s / (2 * T.hcm.a)) := by
    dsimp only [R, C]
    rw [← Real.rpow_mul (by positivity),
      show (4 * T.hcm.a)⁻¹ * (2 * s) = s / (2 * T.hcm.a) by field_simp [ha.ne']; ring,
      Real.div_rpow hN_pos.le (by positivity), div_eq_mul_inv ((N : ℝ) ^ _),
      ← Real.rpow_neg (by positivity), Real.rpow_add hN_pos, Real.rpow_one]
    ring
  calc ENNReal.ofReal (C * (N : ℝ) ^ (1 + s / (2 * T.hcm.a)))
      = ENNReal.ofReal ((N : ℝ) / 2) * ENNReal.ofReal (R ^ (2 * s)) := by
          rw [← halg, ENNReal.ofReal_mul (by positivity)]
    _ ≤ (T_R.card : ℝ≥0∞) * ENNReal.ofReal (R ^ (2 * s)) := by
          rw [← ENNReal.ofReal_natCast]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hT_card) _
    _ = ∑ _n ∈ T_R, ENNReal.ofReal (R ^ (2 * s)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ T_R, (weightedL2ENorm T.hcm.measure s (f n) ^ (2 : ℝ) +
          weightedL2ENorm T.hcm.measure s (T.transform (f n)) ^ (2 : ℝ)) :=
          Finset.sum_le_sum fun _ hn ↦ hterm hn
    _ ≤ _ := Finset.sum_le_sum_of_subset Finset.sdiff_subset

/-! ### 5. Corollary 5.11: Unboundedness of Supremum Dispersion Sums -/

/-- Corollary 5.11, quantitative finite maximum form: for every $s > 0$, there exists $C > 0$
such that for any orthonormal sequence $\{f_n\}_{n \in \mathbb{N}}$ and $N \ge 1$,
$\max_{n < N} \max(\||x|^s f_n\|_{2,\mu}^2, \||\xi|^s \mathcal{T} f_n\|_{2,\mu}^2) \ge
C N^{s/(2a)}$. -/
theorem shapiro_sup_max_dispersion_ge {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (f : ℕ → Lp ℂ 2 T.hcm.measure), Orthonormal ℂ f → ∀ (N : ℕ), 1 ≤ N →
      ENNReal.ofReal (C * (N : ℝ) ^ (s / (2 * T.hcm.a))) ≤
        ⨆ n : Fin N, max (weightedL2ENorm T.hcm.measure s (f n) ^ (2 : ℝ))
          (weightedL2ENorm T.hcm.measure s (T.transform (f n)) ^ (2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hsum⟩ := T.shapiro_sum_dispersion_ge hs
  refine ⟨C₀ / 2, by positivity, fun f hf N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let M : ℝ≥0∞ := ⨆ n : Fin N, max (weightedL2ENorm T.hcm.measure s (f n) ^ (2 : ℝ))
    (weightedL2ENorm T.hcm.measure s (T.transform (f n)) ^ (2 : ℝ))
  have hsum_le : ∑ n ∈ Finset.range N,
      (weightedL2ENorm T.hcm.measure s (f n) ^ (2 : ℝ) +
        weightedL2ENorm T.hcm.measure s (T.transform (f n)) ^ (2 : ℝ)) ≤
      ENNReal.ofReal (2 * N) * M := by
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← mul_assoc, mul_comm (ENNReal.ofReal (N : ℝ)) 2, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul zero_le_two])
    have hnM := le_iSup (fun i : Fin N ↦ max (weightedL2ENorm T.hcm.measure s (f i) ^ (2 : ℝ))
      (weightedL2ENorm T.hcm.measure s (T.transform (f i)) ^ (2 : ℝ)))
      ⟨n, Finset.mem_range.mp hn⟩
    exact (add_le_add (le_trans (le_max_left _ _) hnM)
      (le_trans (le_max_right _ _) hnM)).trans_eq (two_mul M).symm
  have hlhs : ENNReal.ofReal (C₀ * (N : ℝ) ^ (1 + s / (2 * T.hcm.a))) =
      ENNReal.ofReal (2 * N) * ENNReal.ofReal (C₀ / 2 * (N : ℝ) ^ (s / (2 * T.hcm.a))) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add hN_pos, Real.rpow_one]; congr 1; ring
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mp (hlhs ▸ (hsum f hf N hN).trans hsum_le)

/-- Corollary 5.11 (`main.tex:1642-1653`): for any orthonormal sequence
$\{f_n\}_{n \in \mathbb{N}}$ in $L^2(\Omega, \mu)$ and $s > 0$,
$\sup_n (\||x|^s f_n\|_{2,\mu}^2 + \||\xi|^s \mathcal{T} f_n\|_{2,\mu}^2) = \infty$. -/
theorem shapiro_iSup_add_dispersion_eq_top {s : ℝ} (hs : 0 < s)
    (f : ℕ → Lp ℂ 2 T.hcm.measure) (hf : Orthonormal ℂ f) :
    (⨆ n : ℕ, (weightedL2ENorm T.hcm.measure s (f n) ^ (2 : ℝ) +
      weightedL2ENorm T.hcm.measure s (T.transform (f n)) ^ (2 : ℝ))) = ⊤ := by
  have ha := T.hcm.ha; obtain ⟨C, hC, hsup⟩ := T.shapiro_sup_max_dispersion_ge hs
  rw [eq_top_iff]; refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  obtain ⟨N, hN_ge, hN1⟩ := ((((tendsto_rpow_atTop (by positivity : 0 < s / (2 * T.hcm.a))).comp
    tendsto_natCast_atTop_atTop |>.const_mul_atTop hC).eventually_ge_atTop b.toReal).and
    (eventually_ge_atTop 1)).exists
  calc b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
    _ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (s / (2 * T.hcm.a))) := ENNReal.ofReal_le_ofReal hN_ge
    _ ≤ _ := (hsup f hf N hN1).trans (iSup_le fun i ↦ le_trans (max_le le_self_add le_add_self)
        (le_iSup (fun n : ℕ ↦ weightedL2ENorm T.hcm.measure s (f n) ^ (2 : ℝ) +
          weightedL2ENorm T.hcm.measure s (T.transform (f n)) ^ (2 : ℝ)) i.1))

/-! ### 6. Theorem 5.13 / Theorem A(2): Strong Uncertainty for Orthonormal Bases -/

/-- Theorem 5.13 / Theorem A(2) (Eq. `(1.12)`, `main.tex:319-325`, `main.tex:1697-1702`): for any
orthonormal basis $\{b_n\}_{n \in \mathbb{N}}$ of $L^2(\Omega, \mu)$ and any $s > 0$,
$\sup_n (\||x|^s b_n\|_{2,\mu}\,\||\xi|^s \mathcal{T} b_n\|_{2,\mu}) = \infty$. -/
theorem shapiro_iSup_mul_dispersion_eq_top {s : ℝ} (hs : 0 < s)
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 T.hcm.measure)) :
    (⨆ n : ℕ, weightedL2ENorm T.hcm.measure s (b n) *
      weightedL2ENorm T.hcm.measure s (T.transform (b n))) = ⊤ := by
  by_contra hne
  set M := ⨆ n : ℕ, weightedL2ENorm T.hcm.measure s (b n) *
    weightedL2ENorm T.hcm.measure s (T.transform (b n))
  let A : ℝ := max 1 (M.toReal ^ (2 * s)⁻¹)
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_le : M ≤ ENNReal.ofReal (A ^ (2 * s)) := by
    rw [← ENNReal.ofReal_toReal hne]; refine ENNReal.ofReal_le_ofReal ?_
    have hp := Real.rpow_le_rpow (by positivity) (le_max_right 1 (M.toReal ^ (2 * s)⁻¹))
      (by positivity : 0 ≤ 2 * s)
    rwa [← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_cancel₀ (by positivity),
      Real.rpow_one] at hp
  have hb_ne (n : ℕ) : b n ≠ 0 := norm_ne_zero_iff.mp (by rw [b.orthonormal.1 n]; exact one_ne_zero)
  have hw1_pos (n : ℕ) : 0 < weightedL2ENorm T.hcm.measure s (b n) :=
    weightedL2ENorm_pos_of_ne_zero T.hcm s (hb_ne n)
  have hw2_pos (n : ℕ) : 0 < weightedL2ENorm T.hcm.measure s (T.transform (b n)) :=
    weightedL2ENorm_pos_of_ne_zero T.hcm s fun h ↦ hb_ne n (T.transform.injective (by simp [h]))
  have hfin (n : ℕ) : weightedL2ENorm T.hcm.measure s (b n) ≠ ∞ ∧
      weightedL2ENorm T.hcm.measure s (T.transform (b n)) ≠ ∞ := by
    have hxy := (le_iSup (fun m ↦ weightedL2ENorm T.hcm.measure s (b m) *
      weightedL2ENorm T.hcm.measure s (T.transform (b m))) n).trans_lt (lt_top_iff_ne_top.mpr hne)
    exact ⟨fun h ↦ by simp [h, (hw2_pos n).ne'] at hxy,
      fun h ↦ by simp [h, (hw1_pos n).ne'] at hxy⟩
  let w₁ : ℕ → ℝ := fun n ↦ (weightedL2ENorm T.hcm.measure s (b n)).toReal ^ s⁻¹
  let w₂ : ℕ → ℝ := fun n ↦ (weightedL2ENorm T.hcm.measure s (T.transform (b n))).toReal ^ s⁻¹
  have hw1_rpos (n : ℕ) : 0 < w₁ n :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos (hw1_pos n).ne' (hfin n).1) _
  have hw_enorm {g : Lp ℂ 2 T.hcm.measure} (hg : weightedL2ENorm T.hcm.measure s g ≠ ∞) :
      weightedL2ENorm T.hcm.measure s g ^ s⁻¹ =
        ENNReal.ofReal ((weightedL2ENorm T.hcm.measure s g).toReal ^ s⁻¹) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hg]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
  have hprod_le (n : ℕ) : w₁ n * w₂ n ≤ A ^ 2 := by
    have h1 := (le_iSup (fun m ↦ weightedL2ENorm T.hcm.measure s (b m) *
      weightedL2ENorm T.hcm.measure s (T.transform (b m))) n).trans hM_le
    have hp := ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ s⁻¹)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hw_enorm (hfin n).1,
      hw_enorm (hfin n).2, ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hA.le,
      show 2 * s * s⁻¹ = (2 : ℝ) by field_simp [hs.ne'], Real.rpow_two] at hp
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg A)).mp hp
  have hκ_ex : ∀ n : ℕ, ∃ k : ℤ,
      (2 : ℝ) ^ (-k : ℤ) * A < w₁ n ∧ w₁ n ≤ (2 : ℝ) ^ (-k + 1 : ℤ) * A := fun n ↦ by
    obtain ⟨k, hk1, hk2⟩ := exists_dyadic_zpow_interval (div_pos (hw1_rpos n) hA)
    exact ⟨k, (lt_div_iff₀ hA).mp hk1, (div_le_iff₀ hA).mp hk2⟩
  choose κ hκ_gt hκ_le using hκ_ex
  have hw2_zpow {n : ℕ} {k : ℤ} (hk : κ n = k) : w₂ n ≤ (2 : ℝ) ^ k * A := by
    have hdiv : A ^ 2 / w₁ n ≤ A ^ 2 / ((2 : ℝ) ^ (-k : ℤ) * A) :=
      div_le_div_of_nonneg_left (sq_nonneg A) (by positivity) (hk ▸ hκ_gt n).le
    refine ((le_div_iff₀' (hw1_rpos n)).mpr (hprod_le n)).trans (hdiv.trans_eq ?_)
    rw [zpow_neg, inv_eq_one_div, sq]; field_simp [hA.ne']
  obtain ⟨C₁, hC₁, hcard⟩ := T.card_le_of_orthonormal_weightedL2ENorm_le hs
  let C : ℝ := C₁ * (2 * A ^ 2) ^ (2 * T.hcm.a)
  have hcard_k (k : ℤ) (U : Finset ℕ) (hU : ∀ n ∈ U, κ n = k) : (U.card : ℝ) ≤ C := by
    let e := U.equivFin
    refine (hcard ((2 : ℝ) ^ (-k + 1 : ℤ) * A) ((2 : ℝ) ^ k * A) (by positivity) (by positivity)
      U.card (fun i ↦ b (e.symm i).1)
      (b.orthonormal.comp (fun i ↦ (e.symm i).1) (Subtype.val_injective.comp e.symm.injective))
      (fun i ↦ (hw_enorm (hfin _).1).trans_le <| ENNReal.ofReal_le_ofReal
        ((hκ_le _).trans_eq (by rw [hU _ (e.symm i).2])))
      (fun i ↦ (hw_enorm (hfin _).2).trans_le <| ENNReal.ofReal_le_ofReal
        (hw2_zpow (hU _ (e.symm i).2)))).trans_eq ?_
    dsimp only [C]; congr 2
    rw [mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← sq]; norm_num
  have hgeom : Summable fun m : ℕ ↦ ((4 : ℝ) ^ (-s)) ^ m :=
    summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs))
  let G : ℝ := ∑' m : ℕ, ((4 : ℝ) ^ (-s)) ^ m
  let K_tot : ℝ := C * ((2 * A) ^ (2 * s) + A ^ (2 * s)) * G
  have hbound_all : ∀ R : ℝ, 0 < R → 1 ≤ K_tot * R ^ (-2 * s) := by
    intro R hR
    obtain ⟨f, hf_norm, hf_S, hf_F⟩ := T.exists_unit_support_compl measurableSet_closedBall
      measurableSet_closedBall (T.hcm.measure_closedBall_zero_ne_top hR).lt_top
      (T.hcm.measure_closedBall_zero_ne_top hR).lt_top
    have hparseval : HasSum (fun n : ℕ ↦ ‖⟪f, b n⟫_ℂ‖ ^ 2) 1 := by
      have hp := lp.hasSum_norm (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr f)
      simpa only [ENNReal.toReal_ofNat, b.repr_apply_apply, b.repr.norm_map, Real.rpow_two,
        hf_norm, one_pow, norm_inner_symm] using hp
    have h4pow (m : ℕ) : ((2 : ℝ) ^ (-(m : ℤ))) ^ (2 * s) = ((4 : ℝ) ^ (-s)) ^ m := by
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_neg zero_le_two,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((4 : ℝ) ^ (-s)) m,
        ← Real.rpow_mul (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul zero_le_two]; congr 1; ring
    have hw_pow {g : Lp ℂ 2 T.hcm.measure} {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
        (hg : weightedL2ENorm T.hcm.measure s g ^ s⁻¹ ≤ ENNReal.ofReal M₀) :
        weightedL2ENorm T.hcm.measure s g ≤ ENNReal.ofReal (M₀ ^ s) := by
      have hp := ENNReal.rpow_le_rpow hg hs.le
      rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hs.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hM₀ hs.le] at hp
    have hpos_bound {n m : ℕ} (hm : κ n = (m : ℤ)) :
        ‖⟪f, b n⟫_ℂ‖ ^ 2 ≤ R ^ (-2 * s) * (2 * A) ^ (2 * s) * ((4 : ℝ) ^ (-s)) ^ m := by
      have hw := hw_pow (M₀ := 2 * A * (2 : ℝ) ^ (-(m : ℤ))) (by positivity) <|
        (hw_enorm (hfin n).1).trans_le <| ENNReal.ofReal_le_ofReal <|
          (hκ_le n).trans_eq (by rw [hm, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring)
      refine (inner_sq_le_of_timeLimitingOp_compl_closedBall T.hcm hs hR (by positivity)
        hf_norm hf_S hw).trans_eq ?_
      rw [← Real.rpow_two (((2 * A) * (2 : ℝ) ^ (-(m : ℤ))) ^ s), ← Real.rpow_mul (by positivity),
        mul_comm s 2, Real.mul_rpow (by positivity) (by positivity), h4pow m]; ring
    have hneg_bound {n m : ℕ} (hm : κ n = -((m + 1 : ℕ) : ℤ)) :
        ‖⟪f, b n⟫_ℂ‖ ^ 2 ≤ R ^ (-2 * s) * A ^ (2 * s) * ((4 : ℝ) ^ (-s)) ^ m := by
      have hTf_supp : timeLimitingOp T.hcm.measure
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ
          measurableSet_closedBall.compl (T.transform f) = T.transform f := by
        rw [← T.transform_freqLimitingOp _ measurableSet_closedBall.compl f, hf_F]
      have hle := (hw2_zpow hm).trans (mul_le_mul_of_nonneg_right
        (zpow_le_zpow_right₀ one_le_two (by omega : -((m + 1 : ℕ) : ℤ) ≤ -(m : ℤ))) hA.le)
      have hw := hw_pow (M₀ := A * (2 : ℝ) ^ (-(m : ℤ))) (by positivity) <|
        (hw_enorm (hfin n).2).trans_le <| ENNReal.ofReal_le_ofReal (hle.trans_eq (mul_comm _ _))
      have hcs := inner_sq_le_of_timeLimitingOp_compl_closedBall T.hcm hs hR (by positivity)
        (by rw [T.transform.norm_map, hf_norm]) hTf_supp hw
      rw [T.transform.inner_map_map] at hcs
      refine hcs.trans_eq ?_
      rw [← Real.rpow_two ((A * (2 : ℝ) ^ (-(m : ℤ))) ^ s), ← Real.rpow_mul (by positivity),
        mul_comm s 2, Real.mul_rpow hA.le (by positivity), h4pow m]; ring
    have hpartial (N : ℕ) : ∑ n ∈ Finset.range N, ‖⟪f, b n⟫_ℂ‖ ^ 2 ≤ K_tot * R ^ (-2 * s) := by
      let K_max : ℕ := (Finset.range N).sup fun n ↦ (κ n).natAbs
      let S_pos : ℕ → Finset ℕ := fun m ↦ (Finset.range N).filter fun n ↦ κ n = (m : ℤ)
      let S_neg : ℕ → Finset ℕ := fun m ↦
        (Finset.range N).filter fun n ↦ κ n = -((m + 1 : ℕ) : ℤ)
      have hcov : Finset.range N ⊆
          (Finset.range (K_max + 1)).biUnion S_pos ∪
            (Finset.range (K_max + 1)).biUnion S_neg := fun n hn ↦ by
        have hle_abs : (κ n).natAbs < K_max + 1 :=
          Nat.lt_succ_of_le (Finset.le_sup (f := fun n ↦ (κ n).natAbs) hn)
        rcases le_or_gt 0 (κ n) with _ | _
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(κ n).toNat,
            Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hn, by omega⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(-κ n - 1).toNat,
            Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hn, by omega⟩⟩)
      have hdisj (kfn : ℕ → ℤ) (hkfn : Function.Injective kfn) :
          (Finset.range (K_max + 1) : Set ℕ).PairwiseDisjoint
            (fun m ↦ (Finset.range N).filter fun n ↦ κ n = kfn m) :=
        fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <| hkfn <| by
          have e₁ := (Finset.mem_filter.mp h₁).2; have e₂ := (Finset.mem_filter.mp h₂).2; omega
      have hpn_disj : Disjoint ((Finset.range (K_max + 1)).biUnion S_pos)
          ((Finset.range (K_max + 1)).biUnion S_neg) :=
        Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rcases Finset.mem_biUnion.mp h₁ with ⟨_, _, m₁⟩
          rcases Finset.mem_biUnion.mp h₂ with ⟨_, _, m₂⟩
          have e₁ := (Finset.mem_filter.mp m₁).2; have e₂ := (Finset.mem_filter.mp m₂).2; omega
      have hG_nn : 0 ≤ G := tsum_nonneg fun _ ↦ pow_nonneg (Real.rpow_nonneg (by norm_num) _) _
      have hsum_U (U : ℕ → Finset ℕ) (kfn : ℕ → ℤ) (hUk : ∀ m n, n ∈ U m → κ n = kfn m)
          (A₀ : ℝ) (hA₀ : 0 ≤ A₀)
          (hbnd : ∀ m n, n ∈ U m → ‖⟪f, b n⟫_ℂ‖ ^ 2 ≤ R ^ (-2 * s) * A₀ * ((4 : ℝ) ^ (-s)) ^ m) :
          ∑ m ∈ Finset.range (K_max + 1), ∑ n ∈ U m, ‖⟪f, b n⟫_ℂ‖ ^ 2 ≤
            C * A₀ * G * R ^ (-2 * s) := by
        have hC_nn : 0 ≤ C := by positivity
        refine (Finset.sum_le_sum fun m _ ↦
          ((Finset.sum_le_sum fun n hn ↦ hbnd m n hn).trans_eq (by
            rw [Finset.sum_const, nsmul_eq_mul])).trans
            (mul_le_mul_of_nonneg_right (hcard_k (kfn m) (U m) (hUk m)) (by positivity))).trans ?_
        rw [show ∑ m ∈ Finset.range (K_max + 1), C * (R ^ (-2 * s) * A₀ * ((4 : ℝ) ^ (-s)) ^ m) =
            C * A₀ * R ^ (-2 * s) * ∑ m ∈ Finset.range (K_max + 1), ((4 : ℝ) ^ (-s)) ^ m from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        exact (mul_le_mul_of_nonneg_left (hgeom.sum_le_tsum (Finset.range _) fun _ _ ↦
          pow_nonneg (Real.rpow_nonneg (by norm_num) _) _) (by positivity)).trans_eq (by ring)
      calc ∑ n ∈ Finset.range N, ‖⟪f, b n⟫_ℂ‖ ^ 2
          ≤ ∑ n ∈ (Finset.range (K_max + 1)).biUnion S_pos ∪
              (Finset.range (K_max + 1)).biUnion S_neg, ‖⟪f, b n⟫_ℂ‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ sq_nonneg _
        _ = (∑ m ∈ Finset.range (K_max + 1), ∑ n ∈ S_pos m, ‖⟪f, b n⟫_ℂ‖ ^ 2) +
              (∑ m ∈ Finset.range (K_max + 1), ∑ n ∈ S_neg m, ‖⟪f, b n⟫_ℂ‖ ^ 2) := by
              rw [Finset.sum_union hpn_disj,
                Finset.sum_biUnion (hdisj (fun m ↦ (m : ℤ)) Nat.cast_injective),
                Finset.sum_biUnion (hdisj (fun m ↦ -((m + 1 : ℕ) : ℤ))
                  fun _ _ h ↦ by dsimp only at h; omega)]
        _ ≤ C * (2 * A) ^ (2 * s) * G * R ^ (-2 * s) +
              C * A ^ (2 * s) * G * R ^ (-2 * s) := add_le_add
                (hsum_U S_pos (fun m ↦ (m : ℤ)) (fun _ _ hn ↦ (Finset.mem_filter.mp hn).2)
                  ((2 * A) ^ (2 * s)) (by positivity) fun _ _ hn ↦
                    hpos_bound (Finset.mem_filter.mp hn).2)
                (hsum_U S_neg (fun m ↦ -((m + 1 : ℕ) : ℤ))
                  (fun _ _ hn ↦ (Finset.mem_filter.mp hn).2) (A ^ (2 * s)) (by positivity)
                  fun _ _ hn ↦ hneg_bound (Finset.mem_filter.mp hn).2)
        _ = K_tot * R ^ (-2 * s) := by dsimp only [K_tot]; ring
    exact le_of_tendsto hparseval.tendsto_sum_nat (Eventually.of_forall hpartial)
  have hC_nn : 0 ≤ C := by positivity
  have hG_nn : 0 ≤ G := tsum_nonneg fun _ ↦ pow_nonneg (Real.rpow_nonneg (by norm_num) _) _
  rcases eq_or_lt_of_le (by positivity : 0 ≤ K_tot) with hK0 | hK_pos
  · have h1 := hbound_all 1 zero_lt_one; rw [← hK0, zero_mul] at h1; norm_num at h1
  · have h1 := hbound_all ((2 * K_tot) ^ (2 * s)⁻¹) (Real.rpow_pos_of_pos (by positivity) _)
    rw [← Real.rpow_mul (by positivity), show (2 * s)⁻¹ * (-2 * s) = -1 by field_simp [hs.ne'],
      Real.rpow_neg_one] at h1
    have hval : K_tot * (2 * K_tot)⁻¹ = 1 / 2 := by field_simp [hK_pos.ne']
    linarith

end FourierLikeTransform

/-! ### 7. Concrete Joint Non-Vacuity Witness on $\mathbb{R}^d$ -/

/-- Joint non-vacuity witness for the phase-space spectral theory on `euclideanFourierTransform d`
($d \ge 1$) and the unit closed ball $B_1$: $0 < \mu(B_1) < \infty$, $(B_1, B_1)$ is weakly
annihilating, $0 < \|L_{B_1, B_1}\| < 1$, and $\lambda_0(B_1, B_1) > 0$. -/
theorem euclidean_phaseSpace_joint_witness (d : ℕ) [NeZero d] :
    let T := euclideanFourierTransform d
    let B₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
    0 < T.hcm.measure B₁ ∧
    T.hcm.measure B₁ < ∞ ∧
    T.IsWeaklyAnnihilating B₁ B₁ measurableSet_closedBall measurableSet_closedBall ∧
    0 < ‖T.phaseSpaceOp B₁ B₁ measurableSet_closedBall measurableSet_closedBall‖ ∧
    ‖T.phaseSpaceOp B₁ B₁ measurableSet_closedBall measurableSet_closedBall‖ < 1 ∧
    0 < T.phaseSpaceEigenvalues measurableSet_closedBall measurableSet_closedBall
      (T.hcm.measure_closedBall_zero_ne_top zero_lt_one).lt_top
      (T.hcm.measure_closedBall_zero_ne_top zero_lt_one).lt_top 0 := by
  intro T B₁
  have hB₁_pos : 0 < T.hcm.measure B₁ := T.hcm.measure_closedBall_zero_pos zero_lt_one
  have hB₁_fin : T.hcm.measure B₁ < ∞ :=
    (T.hcm.measure_closedBall_zero_ne_top zero_lt_one).lt_top
  have hweak : T.IsWeaklyAnnihilating B₁ B₁ measurableSet_closedBall measurableSet_closedBall :=
    isWeaklyAnnihilating_euclideanFourierTransform_of_isBounded d measurableSet_closedBall
      measurableSet_closedBall Metric.isBounded_closedBall Metric.isBounded_closedBall
  have hlt1 : ‖T.phaseSpaceOp B₁ B₁ measurableSet_closedBall measurableSet_closedBall‖ < 1 :=
    (T.norm_phaseSpaceOp_lt_one_iff_isWeaklyAnnihilating measurableSet_closedBall
      measurableSet_closedBall hB₁_fin hB₁_fin).mpr hweak
  have htr : ((T.phaseSpaceOp B₁ B₁ measurableSet_closedBall
        measurableSet_closedBall).operatorTrace).re = T.hcm.measure.real B₁ ^ 2 := by
    rw [T.operatorTrace_phaseSpaceOp_eq_double_integral measurableSet_closedBall
      measurableSet_closedBall hB₁_fin hB₁_fin]
    have hker (x ξ : EuclideanSpace ℝ (Fin d)) : ((‖T.kernel x ξ‖ ^ 2 : ℝ) : ℂ) = 1 := by
      dsimp only [T]; rw [euclideanFourierTransform_kernel]
      simp only [Circle.norm_coe, one_pow, Complex.ofReal_one]
    simp_rw [hker]
    have : Fact (T.hcm.measure B₁ < ∞) := ⟨hB₁_fin⟩
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.subset_univ,
      inf_of_le_right, real_smul, mul_one, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sq]
    rfl
  have htr_pos : 0 < ((T.phaseSpaceOp B₁ B₁ measurableSet_closedBall
      measurableSet_closedBall).operatorTrace).re := by
    rw [htr]; exact sq_pos_of_pos (ENNReal.toReal_pos hB₁_pos.ne' hB₁_fin.ne)
  have hnorm_pos :
      0 < ‖T.phaseSpaceOp B₁ B₁ measurableSet_closedBall measurableSet_closedBall‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ ?_
    have hL0 : T.phaseSpaceOp B₁ B₁ measurableSet_closedBall measurableSet_closedBall = 0 :=
      norm_eq_zero.mp h0.symm
    have hnucl := T.toReal_nuclearENorm_phaseSpaceOp_eq_sq_schatten_two measurableSet_closedBall
      measurableSet_closedBall hB₁_fin hB₁_fin
    have htr_hs := sq_toReal_gauge_schatten_two_eq_re_operatorTrace_adjoint_comp
      (T.isHilbertSchmidt_freqLimitingOp_comp_timeLimitingOp
        measurableSet_closedBall measurableSet_closedBall hB₁_fin.ne hB₁_fin.ne)
    rw [← T.phaseSpaceOp_eq_adjoint_comp _ _ measurableSet_closedBall measurableSet_closedBall,
      ← hnucl, RCLike.re_eq_complex_re] at htr_hs
    rw [hL0, ContinuousLinearMap.nuclearENorm_zero, ENNReal.toReal_zero] at htr_hs
    rw [hL0] at htr_pos; linarith
  have hlam0_pos : 0 < T.phaseSpaceEigenvalues measurableSet_closedBall measurableSet_closedBall
      hB₁_fin hB₁_fin 0 := by
    rw [T.phaseSpaceEigenvalues_zero_eq_norm measurableSet_closedBall measurableSet_closedBall
      hB₁_fin hB₁_fin]
    exact hnorm_pos
  exact ⟨hB₁_pos, hB₁_fin, hweak, hnorm_pos, hlt1, hlam0_pos⟩

end Papers.arxiv_1711_05418
