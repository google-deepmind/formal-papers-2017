module

public import Papers.arxiv_1711_05418.UncertaintyL2Local

/-!
# Global and Localized Heisenberg Uncertainty Principles on $L^2(\Omega, \mu)$

Support uncertainty (Benedicks–Amrein–Berthier), essential-support dispersion bounds, localized
Heisenberg inequalities on $L^2(\varepsilon_1, \varepsilon_2, S, F)$, and global Heisenberg-type
uncertainty principles on $L^2(\Omega, \mu)$, proved under standard Lean axioms.

## Source correspondence

Formalized from S. Ghobber, *Fourier-like multipliers and applications for integral operators*
(`arXiv:1711.05418v1`), Sections 1, 3.1, and 5.2.2 (`\label{th:HeisenbergTint}`,
`\label{eqheisenbergTint}`, `\label{esssupdiseq2bisint}`, `\label{esssupdist2eq2int}`,
`\label{heisnew2int}`, `\label{cor1}`, `\label{localT1eq4}`, `\label{cor2}`,
`\label{esssupdisteq1}`, `\label{esssupdist2eq2}`, `\label{esssupdisteq3}`, `\label{localT2}`,
`\label{localT2eq1}`, `\label{esssupdiseq1bis}`, `\label{localT2eq2}`, `\label{esssupdiseq2bis}`,
`\label{localT2eq3}`, `\label{esssupdiseq3bis}`, `\label{localT2eq4}`, `\label{thheisenbergnew}`,
`\label{heisnew1}`, `\label{heisnew2}`, `\label{heisnew3}`, `\label{dsnew}`,
`\label{eqconstantf}`, `\label{varn0}`, `\label{varn0biss}`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace ComplexInnerProductSpace

namespace Papers.arxiv_1711_05418

section Helpers

private lemma rpow_pos_of_pos {x : ℝ≥0∞} {p : ℝ} (hx : 0 < x) (hp : 0 < p) : 0 < x ^ p := by
  by_cases h : x = ∞ <;> [simp [h, ENNReal.top_rpow_of_pos hp]; exact ENNReal.rpow_pos hx h]

private lemma enorm_rpow_ofReal {x : ℝ≥0∞} (hx : x ≠ ∞) {p : ℝ} (hp : 0 ≤ p) :
    x ^ p = ENNReal.ofReal (x.toReal ^ p) := by
  have h := ENNReal.ofReal_rpow_of_nonneg (ENNReal.toReal_nonneg (a := x)) hp
  rwa [ENNReal.ofReal_toReal hx] at h

private lemma lp_enorm_rpow_ofReal {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (g : Lp ℂ 2 μ) {p : ℝ} (hp : 0 ≤ p) : ‖g‖ₑ ^ p = ENNReal.ofReal (‖g‖ ^ p) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

private lemma ofReal_sq_eq {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal x ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
  rw [← Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg hx zero_le_two]

private lemma balance_rpow {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B) :
    let t := (B / A) ^ (a + b)⁻¹
    0 < t ∧ t ^ a * A = A ^ (b / (a + b)) * B ^ (a / (a + b)) ∧
      t ^ (-b) * B = A ^ (b / (a + b)) * B ^ (a / (a + b)) := by
  intro t; have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hB hA) _
  have hs : t = B ^ (a + b)⁻¹ * A ^ (-(a + b)⁻¹) := by
    dsimp only [t]; rw [Real.div_rpow hB.le hA.le, div_eq_mul_inv, ← Real.rpow_neg hA.le]
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  refine ⟨ht, ?_, ?_⟩
  · rw [hs, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB.le,
      ← Real.rpow_mul hA.le, mul_assoc, ← Real.rpow_add_one hA.ne', mul_comm (B ^ _)]
    congr 1 <;> [congr 1; congr 1] <;> field_simp [hab]; ring
  · rw [hs, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB.le,
      ← Real.rpow_mul hA.le, mul_right_comm, ← Real.rpow_add_one hB.ne', mul_comm (B ^ _)]
    congr 1 <;> [congr 1; congr 1] <;> field_simp [hab]; ring

private lemma mul_enorm_bounds {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ≥0∞}
    (h1 : a₁ * b₁ ≤ c₁ * d₁) (h2 : a₂ * b₂ ≤ c₂ * d₂) :
    (a₁ * a₂) * (b₁ * b₂) ≤ (c₁ * c₂) * (d₁ * d₂) := by
  calc (a₁ * a₂) * (b₁ * b₂) = (a₁ * b₁) * (a₂ * b₂) := by ring
    _ ≤ (c₁ * d₁) * (c₂ * d₂) := mul_le_mul' h1 h2
    _ = (c₁ * c₂) * (d₁ * d₂) := by ring

end Helpers

/-! ### 4. Support Uncertainty Principle and Bandlimited Dispersion Bounds -/

namespace FourierLikeTransform

section SupportAndBandlimited

variable {d : ℕ} (T : FourierLikeTransform d)

private lemma bandlimited_master {s α γ C₀ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hC₀ : 0 < C₀)
    (hloc : ∀ (f : Lp ℂ 2 T.hcm.measure) (F : Set (EuclideanSpace ℝ (Fin d)))
      (hF : MeasurableSet F), 0 < T.hcm.measure F → T.hcm.measure F < ∞ →
      ‖T.freqLimitingOp F hF f‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal C₀ * T.hcm.measure F ^ α * ‖f‖ₑ ^ (2 - 2 * γ) *
          weightedL2ENorm T.hcm.measure s f ^ (2 * γ))
    {ε₂ : ℝ} (hε₂₀ : 0 ≤ ε₂) (hε₂₁ : ε₂ < 1) (f : Lp ℂ 2 T.hcm.measure)
    (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F)
    (hf : T.IsEpsBandlimited ε₂ F hF f) :
    ENNReal.ofReal (C₀ ^ (-γ⁻¹) * (1 - ε₂ ^ 2) ^ γ⁻¹) * ‖f‖ₑ ^ (2 : ℝ) ≤
      T.hcm.measure F ^ (α / γ) * weightedL2ENorm T.hcm.measure s f ^ (2 : ℝ) := by
  obtain ⟨hf_ne, hcompl⟩ := (T.isEpsBandlimited_iff ε₂ F hF f).mp hf
  have hF_pos := T.measure_pos_of_isEpsBandlimited hε₂₁ hF hf
  have hW_pos := weightedL2ENorm_pos_of_ne_zero T.hcm s hf_ne
  by_cases hF_top : T.hcm.measure F = ∞
  · rw [hF_top, ENNReal.top_rpow_of_pos (div_pos hα hγ),
      ENNReal.top_mul (rpow_pos_of_pos hW_pos zero_lt_two).ne']; exact le_top
  by_cases hW_top : weightedL2ENorm T.hcm.measure s f = ∞
  · rw [hW_top, ENNReal.top_rpow_of_pos zero_lt_two,
      ENNReal.mul_top (rpow_pos_of_pos hF_pos (div_pos hα hγ)).ne']; exact le_top
  have h1 := hloc f F hF hF_pos (lt_top_iff_ne_top.mpr hF_top)
  have hx : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  have hm : 0 < T.hcm.measure.real F := ENNReal.toReal_pos hF_pos.ne' hF_top
  have hw : 0 < (weightedL2ENorm T.hcm.measure s f).toReal := ENNReal.toReal_pos hW_pos.ne' hW_top
  have h1ε₂ : 0 < 1 - ε₂ ^ 2 := by nlinarith
  rw [lp_enorm_rpow_ofReal _ zero_le_two, Real.rpow_two, enorm_rpow_ofReal hF_top hα.le,
    ← Measure.real, lp_enorm_rpow_ofReal f (by linarith), enorm_rpow_ofReal hW_top (by positivity),
    ← ENNReal.ofReal_mul hC₀.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at h1
  have hpyth := T.norm_sq_eq_freqLimitingOp_add_compl F hF f
  have hband : (1 - ε₂ ^ 2) * ‖f‖ ^ 2 ≤ ‖T.freqLimitingOp F hF f‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hcompl 2]
  have hreal := hband.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1)
  have hsplit : ‖f‖ ^ 2 = ‖f‖ ^ (2 * γ) * ‖f‖ ^ (2 - 2 * γ) := by
    rw [← Real.rpow_two, ← Real.rpow_add hx]; congr 1; ring
  rw [hsplit, ← mul_assoc (1 - ε₂ ^ 2)] at hreal
  have hcancel : (1 - ε₂ ^ 2) * ‖f‖ ^ (2 * γ) ≤
      C₀ * T.hcm.measure.real F ^ α * (weightedL2ENorm T.hcm.measure s f).toReal ^ (2 * γ) :=
    le_of_mul_le_mul_right (by linarith) (Real.rpow_pos_of_pos hx _)
  have hpow := Real.rpow_le_rpow (by positivity) hcancel (inv_nonneg.mpr hγ.le)
  rw [Real.mul_rpow h1ε₂.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hC₀.le (by positivity), ← Real.rpow_mul hx.le, ← Real.rpow_mul hm.le,
    ← Real.rpow_mul hw.le, show α * γ⁻¹ = α / γ by ring,
    show 2 * γ * γ⁻¹ = 2 by field_simp [hγ.ne'], Real.rpow_two, Real.rpow_two] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hC₀.le (-γ⁻¹))
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hC₀, neg_add_cancel,
    Real.rpow_zero, one_mul] at hmul
  rw [lp_enorm_rpow_ofReal f zero_le_two, Real.rpow_two, enorm_rpow_ofReal hF_top (by positivity),
    ← Measure.real, enorm_rpow_ofReal hW_top zero_le_two, Real.rpow_two,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hmul

/-- Subcritical essential-support time-dispersion inequality ($0 < s < a$):
$C (1 - \varepsilon_2^2) \|f\|_{2,\mu}^2 \le \mu(F)^{s/a} \||x|^s f\|_{2,\mu}^2$. -/
theorem isEpsBandlimited_weightedL2ENorm_ge_of_lt {s : ℝ} (hs₀ : 0 < s) (hs : s < T.hcm.a) :
    ∃ C > 0, ∀ {ε₂ : ℝ}, 0 ≤ ε₂ → ε₂ < 1 → ∀ (f : Lp ℂ 2 T.hcm.measure)
      (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F),
      T.IsEpsBandlimited ε₂ F hF f →
        ENNReal.ofReal (C * (1 - ε₂ ^ 2)) * ‖f‖ₑ ^ (2 : ℝ) ≤
          T.hcm.measure F ^ (s / T.hcm.a) * weightedL2ENorm T.hcm.measure s f ^ (2 : ℝ) := by
  have ha := T.hcm.ha
  obtain ⟨C₁, hC₁, hsub⟩ := T.enorm_freqLimitingOp_sq_le_of_lt hs₀ hs
  refine ⟨C₁⁻¹, by positivity, fun {ε₂} hε₂₀ hε₂₁ f F hF hf ↦ ?_⟩
  simpa [Real.rpow_neg_one] using T.bandlimited_master (s := s) (α := s / T.hcm.a) (γ := 1)
    (C₀ := C₁) (by positivity) zero_lt_one le_rfl hC₁
    (fun g E hE hE₀ hE_lt ↦ by simpa using hsub g E hE hE₀ hE_lt) hε₂₀ hε₂₁ f F hF hf

/-- Supercritical essential-support time-dispersion inequality ($s > a$):
$C (1 - \varepsilon_2^2)^{s/a} \|f\|_{2,\mu}^2 \le \mu(F)^{s/a} \||x|^s f\|_{2,\mu}^2$. -/
theorem isEpsBandlimited_weightedL2ENorm_ge_of_gt {s : ℝ} (hs : T.hcm.a < s) :
    ∃ C > 0, ∀ {ε₂ : ℝ}, 0 ≤ ε₂ → ε₂ < 1 → ∀ (f : Lp ℂ 2 T.hcm.measure)
      (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F),
      T.IsEpsBandlimited ε₂ F hF f →
        ENNReal.ofReal (C * (1 - ε₂ ^ 2) ^ (s / T.hcm.a)) * ‖f‖ₑ ^ (2 : ℝ) ≤
          T.hcm.measure F ^ (s / T.hcm.a) * weightedL2ENorm T.hcm.measure s f ^ (2 : ℝ) := by
  have ha := T.hcm.ha; have hs₀ : 0 < s := ha.trans hs
  obtain ⟨C₂, hC₂, hsup⟩ := T.enorm_freqLimitingOp_sq_le_of_gt hs
  refine ⟨C₂ ^ (-(s / T.hcm.a)), Real.rpow_pos_of_pos hC₂ _, fun {ε₂} hε₂₀ hε₂₁ f F hF hf ↦ ?_⟩
  simpa [one_div_div] using T.bandlimited_master (s := s) (α := 1) (γ := T.hcm.a / s) (C₀ := C₂)
    zero_lt_one (by positivity) ((div_le_one hs₀).mpr hs.le) hC₂
    (fun g E hE hE₀ hE_lt ↦ by simpa [ENNReal.rpow_one, mul_div_assoc] using hsup g E hE hE₀ hE_lt)
    hε₂₀ hε₂₁ f F hF hf

/-- Critical essential-support time-dispersion inequality ($s = a$): for $\varepsilon \in (0, 1)$,
$C (1 - \varepsilon_2^2)^{1/(1 - \varepsilon)} \|f\|_{2,\mu}^2 \le
\mu(F) \||x|^a f\|_{2,\mu}^2$. -/
theorem isEpsBandlimited_weightedL2ENorm_ge_critical {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C > 0, ∀ {ε₂ : ℝ}, 0 ≤ ε₂ → ε₂ < 1 → ∀ (f : Lp ℂ 2 T.hcm.measure)
      (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F),
      T.IsEpsBandlimited ε₂ F hF f →
        ENNReal.ofReal (C * (1 - ε₂ ^ 2) ^ ((1 - ε)⁻¹)) * ‖f‖ₑ ^ (2 : ℝ) ≤
          T.hcm.measure F * weightedL2ENorm T.hcm.measure T.hcm.a f ^ (2 : ℝ) := by
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  obtain ⟨C₃, hC₃, hcrit⟩ := T.enorm_freqLimitingOp_sq_le_critical hε₀ hε₁
  refine ⟨C₃ ^ (-(1 - ε)⁻¹), Real.rpow_pos_of_pos hC₃ _, fun {ε₂} hε₂₀ hε₂₁ f F hF hf ↦ ?_⟩
  simpa [div_self h1e.ne'] using T.bandlimited_master (s := T.hcm.a) (α := 1 - ε) (γ := 1 - ε)
    (C₀ := C₃) h1e h1e (by linarith) hC₃ (fun g E hE hE₀ hE_lt ↦ by
      simpa [show (2 : ℝ) - 2 * (1 - ε) = 2 * ε by ring,
        show (2 : ℝ) * (1 - ε) = 2 - 2 * ε by ring] using hcrit g E hE hE₀ hE_lt)
    hε₂₀ hε₂₁ f F hF hf

/-- Benedicks–Amrein–Berthier support-dispersion inequality for $\mathcal{T}$: for every $s > 0$,
$C\,\|f\|_{2,\mu}^{2a/s} \le \mu(\mathrm{supp}\,\mathcal{T} f)\,\||x|^s f\|_{2,\mu}^{2a/s}$. -/
theorem measure_support_transform_mul_weightedL2ENorm_ge {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ f : Lp ℂ 2 T.hcm.measure,
      ENNReal.ofReal C * ‖f‖ₑ ^ (2 * T.hcm.a / s) ≤
        T.hcm.measure (Function.support (T.transform f : EuclideanSpace ℝ (Fin d) → ℂ)) *
          weightedL2ENorm T.hcm.measure s f ^ (2 * T.hcm.a / s) := by
  have ha := T.hcm.ha; have hexp : 0 < 2 * T.hcm.a / s := by positivity
  have hband0 {f : Lp ℂ 2 T.hcm.measure} (hf : f ≠ 0) :
      T.IsEpsBandlimited 0 (toMeasurable T.hcm.measure
        (Function.support (T.transform f : EuclideanSpace ℝ (Fin d) → ℂ)))
        (measurableSet_toMeasurable _ _) f := by
    rw [T.isEpsBandlimited_iff_isEpsLocalized, isEpsLocalized_iff]; refine ⟨hf, ?_⟩
    set F₀ := toMeasurable T.hcm.measure
      (Function.support (T.transform f : EuclideanSpace ℝ (Fin d) → ℂ))
    have hfix : T.freqLimitingOp F₀ (measurableSet_toMeasurable _ _) f = f := by
      apply T.transform.injective; rw [T.transform_freqLimitingOp]; apply Lp.ext
      filter_upwards [coeFn_timeLimitingOp T.hcm.measure F₀ (measurableSet_toMeasurable _ _)
        (T.transform f)] with ξ hξ
      rw [hξ]
      by_cases hmem : ξ ∈ Function.support (T.transform f : EuclideanSpace ℝ (Fin d) → ℂ)
      · exact Set.indicator_of_mem (subset_toMeasurable _ _ hmem) _
      · simp [Function.notMem_support.mp hmem]
    rw [hfix]; simp
  have hrpow_step {C₀ : ℝ} (hC₀ : 0 < C₀)
      (h0 : ∀ (f : Lp ℂ 2 T.hcm.measure), f ≠ 0 →
        ENNReal.ofReal C₀ * ‖f‖ₑ ^ (2 : ℝ) ≤
          T.hcm.measure (Function.support (T.transform f : EuclideanSpace ℝ (Fin d) → ℂ)) ^
            (s / T.hcm.a) * weightedL2ENorm T.hcm.measure s f ^ (2 : ℝ)) :
      ∃ C > 0, ∀ f : Lp ℂ 2 T.hcm.measure,
        ENNReal.ofReal C * ‖f‖ₑ ^ (2 * T.hcm.a / s) ≤
          T.hcm.measure (Function.support (T.transform f : EuclideanSpace ℝ (Fin d) → ℂ)) *
            weightedL2ENorm T.hcm.measure s f ^ (2 * T.hcm.a / s) := by
    refine ⟨C₀ ^ (T.hcm.a / s), Real.rpow_pos_of_pos hC₀ _, fun f ↦ ?_⟩
    by_cases hf : f = 0; · simp [hf, ENNReal.zero_rpow_of_pos hexp]
    have hp := ENNReal.rpow_le_rpow (h0 f hf) (by positivity : 0 ≤ T.hcm.a / s)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_pos hC₀,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show s / T.hcm.a * (T.hcm.a / s) = 1 by field_simp [ha.ne', hs.ne'], ENNReal.rpow_one,
      show 2 * (T.hcm.a / s) = 2 * T.hcm.a / s by ring] at hp
  rcases lt_trichotomy s T.hcm.a with hlt | rfl | hgt
  · obtain ⟨C₀, hC₀, h1⟩ := T.isEpsBandlimited_weightedL2ENorm_ge_of_lt hs hlt
    exact hrpow_step hC₀ fun f hf ↦ by
      simpa [measure_toMeasurable] using h1 le_rfl zero_lt_one f _ _ (hband0 hf)
  · obtain ⟨C₀, hC₀, h1⟩ := T.isEpsBandlimited_weightedL2ENorm_ge_critical
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨C₀, hC₀, fun f ↦ ?_⟩
    rw [show 2 * T.hcm.a / T.hcm.a = (2 : ℝ) by field_simp [ha.ne']]
    by_cases hf : f = 0; · simp [hf]
    simpa [measure_toMeasurable] using h1 le_rfl zero_lt_one f _ _ (hband0 hf)
  · obtain ⟨C₀, hC₀, h1⟩ := T.isEpsBandlimited_weightedL2ENorm_ge_of_gt hgt
    exact hrpow_step hC₀ fun f hf ↦ by
      simpa [measure_toMeasurable, Real.one_rpow] using h1 le_rfl zero_lt_one f _ _ (hband0 hf)

/-- For $s > 0$, every $f \in \mathrm{range}(F_F)$ satisfies
$\mu(\mathrm{supp}\,\mathcal{T} f) \le \mu(F)$ and
$C\,\|f\|_{2,\mu}^{2a/s} \le \mu(F)\,\||x|^s f\|_{2,\mu}^{2a/s}$. -/
theorem measure_mul_weightedL2ENorm_ge_of_mem_range_freqLimitingOp {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F)
      (f : Lp ℂ 2 T.hcm.measure),
      f ∈ LinearMap.range (T.freqLimitingOp F hF : Lp ℂ 2 T.hcm.measure →ₗ[ℂ] Lp ℂ 2 T.hcm.measure)
        → T.hcm.measure (Function.support (T.transform f : EuclideanSpace ℝ (Fin d) → ℂ)) ≤
            T.hcm.measure F ∧
          ENNReal.ofReal C * ‖f‖ₑ ^ (2 * T.hcm.a / s) ≤
            T.hcm.measure F * weightedL2ENorm T.hcm.measure s f ^ (2 * T.hcm.a / s) := by
  obtain ⟨C, hC, hsupp⟩ := T.measure_support_transform_mul_weightedL2ENorm_ge hs
  refine ⟨C, hC, fun F hF f ⟨g, hg⟩ ↦ ?_⟩
  have hFf : T.freqLimitingOp F hF f = f := by
    rw [← hg]; exact congrArg (fun L : Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure ↦ L g)
      (T.freqLimitingOp_comp_self F hF)
  have hdiff : T.hcm.measure
      (Function.support (T.transform f : EuclideanSpace ℝ (Fin d) → ℂ) \ F) = 0 := by
    have hae := coeFn_timeLimitingOp T.hcm.measure F hF (T.transform f)
    rw [← T.transform_freqLimitingOp, hFf, Filter.EventuallyEq, ae_iff] at hae
    refine measure_mono_null (fun ξ (hξ : ξ ∈ _ \ F) ↦ ?_) hae
    intro hEq; simp only [Set.indicator_of_notMem hξ.2] at hEq; exact hξ.1 hEq
  have hmeas_le : T.hcm.measure (Function.support (T.transform f : EuclideanSpace ℝ (Fin d) → ℂ)) ≤
      T.hcm.measure F :=
    (measure_mono (Set.subset_sdiff_union _ _)).trans
      ((measure_union_le _ _).trans_eq (by rw [hdiff, zero_add]))
  exact ⟨hmeas_le, (hsupp f).trans (mul_le_mul_left hmeas_le _)⟩

end SupportAndBandlimited

/-! ### 5. Dual Frequency-Dispersion Bounds on Time-Limiting Operators -/

section DualTimeLimiting

variable {d : ℕ} (T : FourierLikeTransform d)

private lemma dual_freqLimitingOp_transform_enorm {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (f : Lp ℂ 2 T.hcm.measure) :
    ‖T.dual.freqLimitingOp S hS (T.transform f)‖ₑ = ‖timeLimitingOp T.hcm.measure S hS f‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, T.dual.norm_freqLimitingOp_apply S hS (T.transform f)]
  change ENNReal.ofReal ‖timeLimitingOp T.hcm.measure S hS (T.transform.symm (T.transform f))‖ = _
  rw [T.transform.symm_apply_apply]

private lemma dual_isEpsBandlimited_transform_iff {ε₁ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (f : Lp ℂ 2 T.hcm.measure) :
    T.dual.IsEpsBandlimited ε₁ S hS (T.transform f) ↔
      IsEpsConcentrated T.hcm.measure ε₁ S hS f := by
  rw [T.dual.isEpsBandlimited_iff_transform_isEpsConcentrated ε₁ S hS (T.transform f)]
  change IsEpsConcentrated T.hcm.measure ε₁ S hS (T.transform.symm (T.transform f)) ↔ _
  rw [T.transform.symm_apply_apply]

private lemma transform_enorm_eq (f : Lp ℂ 2 T.hcm.measure) : ‖T.transform f‖ₑ = ‖f‖ₑ := by
  rw [← ofReal_norm, T.transform.norm_map, ofReal_norm]

/-- Subcritical time-limiting dispersion bound ($0 < \beta < a$):
$\|E_S f\|_{2,\mu}^2 \le C\,\mu(S)^{\beta/a}\,\||\xi|^\beta \mathcal{T} f\|_{2,\mu}^2$. -/
theorem enorm_timeLimitingOp_sq_le_of_lt {β : ℝ} (hβ₀ : 0 < β) (hβ : β < T.hcm.a) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure) (S : Set (EuclideanSpace ℝ (Fin d)))
      (hS : MeasurableSet S), 0 < T.hcm.measure S → T.hcm.measure S < ∞ →
      ‖timeLimitingOp T.hcm.measure S hS f‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal C * T.hcm.measure S ^ (β / T.hcm.a) *
          weightedL2ENorm T.hcm.measure β (T.transform f) ^ (2 : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := T.dual.enorm_freqLimitingOp_sq_le_of_lt hβ₀ hβ
  refine ⟨C, hC, fun f S hS hS₀ hS_lt ↦ ?_⟩
  have hm := hmain (T.transform f) S hS hS₀ hS_lt
  change ‖T.dual.freqLimitingOp S hS (T.transform f)‖ₑ ^ (2 : ℝ) ≤
    ENNReal.ofReal C * T.hcm.measure S ^ (β / T.hcm.a) *
      weightedL2ENorm T.hcm.measure β (T.transform f) ^ (2 : ℝ) at hm
  rwa [T.dual_freqLimitingOp_transform_enorm] at hm

/-- Subcritical concentration frequency-dispersion bound ($0 < \beta < a$):
$C (1 - \varepsilon_1^2) \|f\|_{2,\mu}^2 \le
\mu(S)^{\beta/a}\,\||\xi|^\beta \mathcal{T} f\|_{2,\mu}^2$. -/
theorem isEpsConcentrated_weightedL2ENorm_transform_ge_of_lt {β : ℝ} (hβ₀ : 0 < β)
    (hβ : β < T.hcm.a) :
    ∃ C > 0, ∀ {ε₁ : ℝ}, 0 ≤ ε₁ → ε₁ < 1 → ∀ (f : Lp ℂ 2 T.hcm.measure)
      (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S),
      IsEpsConcentrated T.hcm.measure ε₁ S hS f →
        ENNReal.ofReal (C * (1 - ε₁ ^ 2)) * ‖f‖ₑ ^ (2 : ℝ) ≤
          T.hcm.measure S ^ (β / T.hcm.a) *
            weightedL2ENorm T.hcm.measure β (T.transform f) ^ (2 : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := T.dual.isEpsBandlimited_weightedL2ENorm_ge_of_lt hβ₀ hβ
  refine ⟨C, hC, fun hε₁₀ hε₁₁ f S hS hf ↦ ?_⟩
  have hm := hmain hε₁₀ hε₁₁ (T.transform f) S hS
    ((T.dual_isEpsBandlimited_transform_iff hS f).mpr hf)
  change ENNReal.ofReal (C * (1 - _ ^ 2)) * ‖T.transform f‖ₑ ^ (2 : ℝ) ≤
    T.hcm.measure S ^ (β / T.hcm.a) *
      weightedL2ENorm T.hcm.measure β (T.transform f) ^ (2 : ℝ) at hm
  rwa [T.transform_enorm_eq] at hm

/-- Supercritical time-limiting dispersion bound ($\beta > a$):
$\|E_S f\|_{2,\mu}^2 \le C\,\mu(S)\,\|f\|_{2,\mu}^{2 - 2a/\beta}\,
\||\xi|^\beta \mathcal{T} f\|_{2,\mu}^{2a/\beta}$. -/
theorem enorm_timeLimitingOp_sq_le_of_gt {β : ℝ} (hβ : T.hcm.a < β) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure) (S : Set (EuclideanSpace ℝ (Fin d)))
      (hS : MeasurableSet S), 0 < T.hcm.measure S → T.hcm.measure S < ∞ →
      ‖timeLimitingOp T.hcm.measure S hS f‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal C * T.hcm.measure S * ‖f‖ₑ ^ (2 - 2 * T.hcm.a / β) *
          weightedL2ENorm T.hcm.measure β (T.transform f) ^ (2 * T.hcm.a / β) := by
  obtain ⟨C, hC, hmain⟩ := T.dual.enorm_freqLimitingOp_sq_le_of_gt hβ
  refine ⟨C, hC, fun f S hS hS₀ hS_lt ↦ ?_⟩
  have hm := hmain (T.transform f) S hS hS₀ hS_lt
  change ‖T.dual.freqLimitingOp S hS (T.transform f)‖ₑ ^ (2 : ℝ) ≤
    ENNReal.ofReal C * T.hcm.measure S * ‖T.transform f‖ₑ ^ (2 - 2 * T.hcm.a / β) *
      weightedL2ENorm T.hcm.measure β (T.transform f) ^ (2 * T.hcm.a / β) at hm
  rwa [T.dual_freqLimitingOp_transform_enorm, T.transform_enorm_eq] at hm

/-- Supercritical concentration frequency-dispersion bound ($\beta > a$):
$C (1 - \varepsilon_1^2)^{\beta/a} \|f\|_{2,\mu}^2 \le
\mu(S)^{\beta/a}\,\||\xi|^\beta \mathcal{T} f\|_{2,\mu}^2$. -/
theorem isEpsConcentrated_weightedL2ENorm_transform_ge_of_gt {β : ℝ} (hβ : T.hcm.a < β) :
    ∃ C > 0, ∀ {ε₁ : ℝ}, 0 ≤ ε₁ → ε₁ < 1 → ∀ (f : Lp ℂ 2 T.hcm.measure)
      (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S),
      IsEpsConcentrated T.hcm.measure ε₁ S hS f →
        ENNReal.ofReal (C * (1 - ε₁ ^ 2) ^ (β / T.hcm.a)) * ‖f‖ₑ ^ (2 : ℝ) ≤
          T.hcm.measure S ^ (β / T.hcm.a) *
            weightedL2ENorm T.hcm.measure β (T.transform f) ^ (2 : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := T.dual.isEpsBandlimited_weightedL2ENorm_ge_of_gt hβ
  refine ⟨C, hC, fun hε₁₀ hε₁₁ f S hS hf ↦ ?_⟩
  have hm := hmain hε₁₀ hε₁₁ (T.transform f) S hS
    ((T.dual_isEpsBandlimited_transform_iff hS f).mpr hf)
  change ENNReal.ofReal (C * (1 - _ ^ 2) ^ (β / T.hcm.a)) * ‖T.transform f‖ₑ ^ (2 : ℝ) ≤
    T.hcm.measure S ^ (β / T.hcm.a) *
      weightedL2ENorm T.hcm.measure β (T.transform f) ^ (2 : ℝ) at hm
  rwa [T.transform_enorm_eq] at hm

/-- Critical time-limiting dispersion bound ($\beta = a$): for $\varepsilon \in (0, 1)$,
$\|E_S f\|_{2,\mu}^2 \le C\,\mu(S)^{1 - \varepsilon}\,\|f\|_{2,\mu}^{2\varepsilon}\,
\||\xi|^a \mathcal{T} f\|_{2,\mu}^{2 - 2\varepsilon}$. -/
theorem enorm_timeLimitingOp_sq_le_critical {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure) (S : Set (EuclideanSpace ℝ (Fin d)))
      (hS : MeasurableSet S), 0 < T.hcm.measure S → T.hcm.measure S < ∞ →
      ‖timeLimitingOp T.hcm.measure S hS f‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal C * T.hcm.measure S ^ (1 - ε) * ‖f‖ₑ ^ (2 * ε) *
          weightedL2ENorm T.hcm.measure T.hcm.a (T.transform f) ^ (2 - 2 * ε) := by
  obtain ⟨C, hC, hmain⟩ := T.dual.enorm_freqLimitingOp_sq_le_critical hε₀ hε₁
  refine ⟨C, hC, fun f S hS hS₀ hS_lt ↦ ?_⟩
  have hm := hmain (T.transform f) S hS hS₀ hS_lt
  change ‖T.dual.freqLimitingOp S hS (T.transform f)‖ₑ ^ (2 : ℝ) ≤
    ENNReal.ofReal C * T.hcm.measure S ^ (1 - ε) * ‖T.transform f‖ₑ ^ (2 * ε) *
      weightedL2ENorm T.hcm.measure T.hcm.a (T.transform f) ^ (2 - 2 * ε) at hm
  rwa [T.dual_freqLimitingOp_transform_enorm, T.transform_enorm_eq] at hm

/-- Critical concentration frequency-dispersion bound ($\beta = a$): for $\varepsilon \in (0, 1)$,
$C (1 - \varepsilon_1^2)^{1/(1 - \varepsilon)} \|f\|_{2,\mu}^2 \le
\mu(S)\,\||\xi|^a \mathcal{T} f\|_{2,\mu}^2$. -/
theorem isEpsConcentrated_weightedL2ENorm_transform_ge_critical {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) :
    ∃ C > 0, ∀ {ε₁ : ℝ}, 0 ≤ ε₁ → ε₁ < 1 → ∀ (f : Lp ℂ 2 T.hcm.measure)
      (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S),
      IsEpsConcentrated T.hcm.measure ε₁ S hS f →
        ENNReal.ofReal (C * (1 - ε₁ ^ 2) ^ ((1 - ε)⁻¹)) * ‖f‖ₑ ^ (2 : ℝ) ≤
          T.hcm.measure S * weightedL2ENorm T.hcm.measure T.hcm.a (T.transform f) ^ (2 : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := T.dual.isEpsBandlimited_weightedL2ENorm_ge_critical hε₀ hε₁
  refine ⟨C, hC, fun hε₁₀ hε₁₁ f S hS hf ↦ ?_⟩
  have hm := hmain hε₁₀ hε₁₁ (T.transform f) S hS
    ((T.dual_isEpsBandlimited_transform_iff hS f).mpr hf)
  change ENNReal.ofReal (C * (1 - _ ^ 2) ^ (1 - ε)⁻¹) * ‖T.transform f‖ₑ ^ (2 : ℝ) ≤
    T.hcm.measure S * weightedL2ENorm T.hcm.measure T.hcm.a (T.transform f) ^ (2 : ℝ) at hm
  rwa [T.transform_enorm_eq] at hm

/-- Dual Benedicks–Amrein–Berthier support-dispersion inequality: for $\beta > 0$,
$C\,\|f\|_{2,\mu}^{2a/\beta} \le \mu(\mathrm{supp}\,f)\,
\||\xi|^\beta \mathcal{T} f\|_{2,\mu}^{2a/\beta}$. -/
theorem measure_support_mul_weightedL2ENorm_transform_ge {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ f : Lp ℂ 2 T.hcm.measure,
      ENNReal.ofReal C * ‖f‖ₑ ^ (2 * T.hcm.a / β) ≤
        T.hcm.measure (Function.support (f : EuclideanSpace ℝ (Fin d) → ℂ)) *
          weightedL2ENorm T.hcm.measure β (T.transform f) ^ (2 * T.hcm.a / β) := by
  obtain ⟨C, hC, hmain⟩ := T.dual.measure_support_transform_mul_weightedL2ENorm_ge hβ
  refine ⟨C, hC, fun f ↦ ?_⟩
  have hm := hmain (T.transform f)
  change ENNReal.ofReal C * ‖T.transform f‖ₑ ^ (2 * T.hcm.a / β) ≤
    T.hcm.measure (Function.support (T.transform.symm (T.transform f) : _ → ℂ)) *
      weightedL2ENorm T.hcm.measure β (T.transform f) ^ (2 * T.hcm.a / β) at hm
  rwa [T.transform.symm_apply_apply, T.transform_enorm_eq] at hm

/-- For $\beta > 0$, every $f \in \mathrm{range}(E_S)$ satisfies
$\mu(\mathrm{supp}\,f) \le \mu(S)$ and
$C\,\|f\|_{2,\mu}^{2a/\beta} \le \mu(S)\,\||\xi|^\beta \mathcal{T} f\|_{2,\mu}^{2a/\beta}$. -/
theorem measure_mul_weightedL2ENorm_transform_ge_of_mem_range_timeLimitingOp {β : ℝ}
    (hβ : 0 < β) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
      (f : Lp ℂ 2 T.hcm.measure),
      f ∈ LinearMap.range (timeLimitingOp T.hcm.measure S hS :
        Lp ℂ 2 T.hcm.measure →ₗ[ℂ] Lp ℂ 2 T.hcm.measure) →
        T.hcm.measure (Function.support (f : EuclideanSpace ℝ (Fin d) → ℂ)) ≤ T.hcm.measure S ∧
          ENNReal.ofReal C * ‖f‖ₑ ^ (2 * T.hcm.a / β) ≤
            T.hcm.measure S *
              weightedL2ENorm T.hcm.measure β (T.transform f) ^ (2 * T.hcm.a / β) := by
  obtain ⟨C, hC, hmain⟩ := T.dual.measure_mul_weightedL2ENorm_ge_of_mem_range_freqLimitingOp hβ
  refine ⟨C, hC, fun S hS f ⟨g, hg⟩ ↦ ?_⟩
  have hmem : T.transform f ∈ LinearMap.range (T.dual.freqLimitingOp S hS :
      Lp ℂ 2 T.dual.hcm.measure →ₗ[ℂ] Lp ℂ 2 T.dual.hcm.measure) := by
    refine ⟨T.transform g, ?_⟩
    change T.dual.freqLimitingOp S hS (T.transform g) = T.transform f
    apply T.dual.transform.injective
    exact (T.dual.transform_freqLimitingOp S hS (T.transform g)).trans (by
      change timeLimitingOp T.hcm.measure S hS (T.transform.symm (T.transform g)) =
        T.transform.symm (T.transform f)
      rw [T.transform.symm_apply_apply, T.transform.symm_apply_apply]; exact hg)
  have hm := hmain S hS (T.transform f) hmem
  change T.hcm.measure (Function.support (T.transform.symm (T.transform f) : _ → ℂ)) ≤
      T.hcm.measure S ∧
    ENNReal.ofReal C * ‖T.transform f‖ₑ ^ (2 * T.hcm.a / β) ≤
      T.hcm.measure S * weightedL2ENorm T.hcm.measure β (T.transform f) ^ (2 * T.hcm.a / β) at hm
  rwa [T.transform.symm_apply_apply, T.transform_enorm_eq] at hm

end DualTimeLimiting

/-! ### 6. Localized Heisenberg Principles on $L^2(\varepsilon_1, \varepsilon_2, S, F)$ -/

section LocalizedHeisenberg

variable {d : ℕ} (T : FourierLikeTransform d)

/-- Extended-real signal dispersion constant
$C(s, \beta, f) = \left(\frac{\|f\|_{2,\mu}^{s+\beta}}{\||x|^s f\|_{2,\mu}^\beta
\||\xi|^\beta \mathcal{T} f\|_{2,\mu}^s}\right)^{2a/(s\beta)}$. -/
def dispersionSignalConst (s β : ℝ) (f : Lp ℂ 2 T.hcm.measure) : ℝ≥0∞ :=
  (‖f‖ₑ ^ (s + β) / (weightedL2ENorm T.hcm.measure s f ^ β *
    weightedL2ENorm T.hcm.measure β (T.transform f) ^ s)) ^ (2 * T.hcm.a / (s * β))

/-- Subcritical localized Heisenberg inequality ($0 < s < a$, $0 < \beta < a$):
$C (1 - \varepsilon_1^2)^{s/2} (1 - \varepsilon_2^2)^{\beta/2} \|f\|_{2,\mu}^{s + \beta} \le
(\mu(S)\,\mu(F))^{s\beta/(2a)}\,\||x|^s f\|_{2,\mu}^\beta\,
\||\xi|^\beta \mathcal{T} f\|_{2,\mu}^s$. -/
theorem localized_heisenberg_of_lt {s β : ℝ} (hs₀ : 0 < s) (hs : s < T.hcm.a) (hβ₀ : 0 < β)
    (hβ : β < T.hcm.a) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ}, 0 ≤ ε₁ → ε₁ < 1 → 0 ≤ ε₂ → ε₂ < 1 →
      ∀ {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
        {f : Lp ℂ 2 T.hcm.measure}, f ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF →
        ENNReal.ofReal (C * (1 - ε₁ ^ 2) ^ (s / 2) * (1 - ε₂ ^ 2) ^ (β / 2)) *
            ‖f‖ₑ ^ (s + β) ≤
          (T.hcm.measure S * T.hcm.measure F) ^ (s * β / (2 * T.hcm.a)) *
            weightedL2ENorm T.hcm.measure s f ^ β *
            weightedL2ENorm T.hcm.measure β (T.transform f) ^ s := by
  have ha := T.hcm.ha
  obtain ⟨C₁, hC₁, h1⟩ := T.isEpsBandlimited_weightedL2ENorm_ge_of_lt hs₀ hs
  obtain ⟨C₂, hC₂, h2⟩ := T.isEpsConcentrated_weightedL2ENorm_transform_ge_of_lt hβ₀ hβ
  refine ⟨C₁ ^ (β / 2) * C₂ ^ (s / 2), by positivity,
    fun {ε₁ ε₂} hε₁₀ hε₁₁ hε₂₀ hε₂₁ {S F} hS hF {f} hf ↦ ?_⟩
  obtain ⟨hfS, hfF⟩ := (T.mem_L2LocalizedSet_iff ε₁ ε₂ S F hS hF f).mp hf
  have h1ε₁ : 0 ≤ 1 - ε₁ ^ 2 := by nlinarith
  have h1ε₂ : 0 ≤ 1 - ε₂ ^ 2 := by nlinarith
  have hp1 := ENNReal.rpow_le_rpow (h1 hε₂₀ hε₂₁ f F hF hfF) (by positivity : 0 ≤ β / 2)
  have hp2 := ENNReal.rpow_le_rpow (h2 hε₁₀ hε₁₁ f S hS hfS) (by positivity : 0 ≤ s / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow hC₁.le h1ε₂, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (2 : ℝ) * (β / 2) = β by ring,
    show s / T.hcm.a * (β / 2) = s * β / (2 * T.hcm.a) by ring] at hp1
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow hC₂.le h1ε₁, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (2 : ℝ) * (s / 2) = s by ring,
    show β / T.hcm.a * (s / 2) = s * β / (2 * T.hcm.a) by ring] at hp2
  have hmul := mul_enorm_bounds hp2 hp1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.rpow_add_of_nonneg _ _ hs₀.le hβ₀.le,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_comm (weightedL2ENorm _ β _ ^ s),
    ← mul_assoc] at hmul
  rw [show C₁ ^ (β / 2) * C₂ ^ (s / 2) * (1 - ε₁ ^ 2) ^ (s / 2) * (1 - ε₂ ^ 2) ^ (β / 2) =
    C₂ ^ (s / 2) * (1 - ε₁ ^ 2) ^ (s / 2) * C₁ ^ (β / 2) * (1 - ε₂ ^ 2) ^ (β / 2) by ring]
  simpa only [mul_assoc] using hmul

/-- Supercritical localized Heisenberg inequality ($s > a$, $\beta > a$):
$C ((1 - \varepsilon_1^2)(1 - \varepsilon_2^2))^{s\beta/(2a)} \|f\|_{2,\mu}^{s + \beta} \le
(\mu(S)\,\mu(F))^{s\beta/(2a)}\,\||x|^s f\|_{2,\mu}^\beta\,
\||\xi|^\beta \mathcal{T} f\|_{2,\mu}^s$. -/
theorem localized_heisenberg_of_gt {s β : ℝ} (hs : T.hcm.a < s) (hβ : T.hcm.a < β) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ}, 0 ≤ ε₁ → ε₁ < 1 → 0 ≤ ε₂ → ε₂ < 1 →
      ∀ {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
        {f : Lp ℂ 2 T.hcm.measure}, f ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF →
        ENNReal.ofReal (C * ((1 - ε₁ ^ 2) * (1 - ε₂ ^ 2)) ^ (s * β / (2 * T.hcm.a))) *
            ‖f‖ₑ ^ (s + β) ≤
          (T.hcm.measure S * T.hcm.measure F) ^ (s * β / (2 * T.hcm.a)) *
            weightedL2ENorm T.hcm.measure s f ^ β *
            weightedL2ENorm T.hcm.measure β (T.transform f) ^ s := by
  have ha := T.hcm.ha; have hs₀ : 0 < s := ha.trans hs; have hβ₀ : 0 < β := ha.trans hβ
  obtain ⟨C₁, hC₁, h1⟩ := T.isEpsBandlimited_weightedL2ENorm_ge_of_gt hs
  obtain ⟨C₂, hC₂, h2⟩ := T.isEpsConcentrated_weightedL2ENorm_transform_ge_of_gt hβ
  refine ⟨C₁ ^ (β / 2) * C₂ ^ (s / 2), by positivity,
    fun {ε₁ ε₂} hε₁₀ hε₁₁ hε₂₀ hε₂₁ {S F} hS hF {f} hf ↦ ?_⟩
  obtain ⟨hfS, hfF⟩ := (T.mem_L2LocalizedSet_iff ε₁ ε₂ S F hS hF f).mp hf
  have h1ε₁ : 0 ≤ 1 - ε₁ ^ 2 := by nlinarith
  have h1ε₂ : 0 ≤ 1 - ε₂ ^ 2 := by nlinarith
  have hp1 := ENNReal.rpow_le_rpow (h1 hε₂₀ hε₂₁ f F hF hfF) (by positivity : 0 ≤ β / 2)
  have hp2 := ENNReal.rpow_le_rpow (h2 hε₁₀ hε₁₁ f S hS hfS) (by positivity : 0 ≤ s / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow hC₁.le (by positivity), ← Real.rpow_mul h1ε₂, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (β / 2) = β by ring,
    show s / T.hcm.a * (β / 2) = s * β / (2 * T.hcm.a) by ring] at hp1
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow hC₂.le (by positivity), ← Real.rpow_mul h1ε₁, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (s / 2) = s by ring,
    show β / T.hcm.a * (s / 2) = s * β / (2 * T.hcm.a) by ring] at hp2
  have hmul := mul_enorm_bounds hp2 hp1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.rpow_add_of_nonneg _ _ hs₀.le hβ₀.le,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_comm (weightedL2ENorm _ β _ ^ s),
    ← mul_assoc] at hmul
  rw [Real.mul_rpow h1ε₁ h1ε₂,
    show C₁ ^ (β / 2) * C₂ ^ (s / 2) * ((1 - ε₁ ^ 2) ^ (s * β / (2 * T.hcm.a)) *
      (1 - ε₂ ^ 2) ^ (s * β / (2 * T.hcm.a))) =
      C₂ ^ (s / 2) * (1 - ε₁ ^ 2) ^ (s * β / (2 * T.hcm.a)) * C₁ ^ (β / 2) *
        (1 - ε₂ ^ 2) ^ (s * β / (2 * T.hcm.a)) by ring]
  exact hmul.trans_eq (mul_assoc _ _ _).symm

/-- Critical localized Heisenberg inequality ($s = \beta = a$): for $\varepsilon \in (0, 1)$,
$C ((1 - \varepsilon_1^2)(1 - \varepsilon_2^2))^{1/(2 - 2\varepsilon)} \|f\|_{2,\mu}^2 \le
(\mu(S)\,\mu(F))^{1/2}\,\||x|^a f\|_{2,\mu}\,\||\xi|^a \mathcal{T} f\|_{2,\mu}$. -/
theorem localized_heisenberg_critical {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ}, 0 ≤ ε₁ → ε₁ < 1 → 0 ≤ ε₂ → ε₂ < 1 →
      ∀ {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
        {f : Lp ℂ 2 T.hcm.measure}, f ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF →
        ENNReal.ofReal (C * ((1 - ε₁ ^ 2) * (1 - ε₂ ^ 2)) ^ ((2 - 2 * ε)⁻¹)) *
            ‖f‖ₑ ^ (2 : ℝ) ≤
          (T.hcm.measure S * T.hcm.measure F) ^ (2 : ℝ)⁻¹ *
            weightedL2ENorm T.hcm.measure T.hcm.a f *
            weightedL2ENorm T.hcm.measure T.hcm.a (T.transform f) := by
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  obtain ⟨C₁, hC₁, h1⟩ := T.isEpsBandlimited_weightedL2ENorm_ge_critical hε₀ hε₁
  obtain ⟨C₂, hC₂, h2⟩ := T.isEpsConcentrated_weightedL2ENorm_transform_ge_critical hε₀ hε₁
  refine ⟨Real.sqrt (C₁ * C₂), by positivity,
    fun {ε₁ ε₂} hε₁₀ hε₁₁ hε₂₀ hε₂₁ {S F} hS hF {f} hf ↦ ?_⟩
  obtain ⟨hfS, hfF⟩ := (T.mem_L2LocalizedSet_iff ε₁ ε₂ S F hS hF f).mp hf
  have h1ε₁ : 0 ≤ 1 - ε₁ ^ 2 := by nlinarith
  have h1ε₂ : 0 ≤ 1 - ε₂ ^ 2 := by nlinarith
  have hmul := mul_enorm_bounds (h2 hε₁₀ hε₁₁ f S hS hfS) (h1 hε₂₀ hε₂₁ f F hF hfF)
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.rpow_add_of_nonneg _ _ zero_le_two zero_le_two,
    mul_comm (weightedL2ENorm _ T.hcm.a _ ^ (2 : ℝ)), ← mul_assoc] at hmul
  have hp := ENNReal.rpow_le_rpow hmul (by positivity : (0 : ℝ) ≤ 2⁻¹)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, ENNReal.rpow_rpow_inv two_ne_zero,
    ENNReal.rpow_rpow_inv two_ne_zero, show ((2 : ℝ) + 2) * 2⁻¹ = 2 by norm_num,
    ← mul_assoc] at hp
  have hconst : (C₂ * (1 - ε₁ ^ 2) ^ (1 - ε)⁻¹ * C₁ * (1 - ε₂ ^ 2) ^ (1 - ε)⁻¹) ^ (2 : ℝ)⁻¹ =
      Real.sqrt (C₁ * C₂) * ((1 - ε₁ ^ 2) * (1 - ε₂ ^ 2)) ^ (2 - 2 * ε)⁻¹ := by
    rw [show C₂ * (1 - ε₁ ^ 2) ^ (1 - ε)⁻¹ * C₁ * (1 - ε₂ ^ 2) ^ (1 - ε)⁻¹ =
        (C₁ * C₂) * ((1 - ε₁ ^ 2) * (1 - ε₂ ^ 2)) ^ (1 - ε)⁻¹ by
        rw [Real.mul_rpow h1ε₁ h1ε₂]; ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      show (1 - ε)⁻¹ * (2 : ℝ)⁻¹ = (2 - 2 * ε)⁻¹ by field_simp [h1e.ne'],
      show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  rw [hconst, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hp
  exact hp

private lemma rpow_div_of_mul_le {s β C₀ : ℝ} {S F : Set (EuclideanSpace ℝ (Fin d))}
    {f : Lp ℂ 2 T.hcm.measure} (hs₀ : 0 < s) (hβ₀ : 0 < β) (hC₀ : 0 ≤ C₀)
    (h : ENNReal.ofReal C₀ * ‖f‖ₑ ^ (s + β) ≤
      (T.hcm.measure S * T.hcm.measure F) ^ (s * β / (2 * T.hcm.a)) *
        weightedL2ENorm T.hcm.measure s f ^ β *
        weightedL2ENorm T.hcm.measure β (T.transform f) ^ s) :
    ENNReal.ofReal (C₀ ^ (2 * T.hcm.a / (s * β))) * T.dispersionSignalConst s β f ≤
      T.hcm.measure S * T.hcm.measure F := by
  have ha := T.hcm.ha; have hexp : 0 < 2 * T.hcm.a / (s * β) := by positivity
  rw [mul_assoc, mul_comm ((T.hcm.measure S * T.hcm.measure F) ^ _)] at h
  have hdiv : ENNReal.ofReal C₀ * (‖f‖ₑ ^ (s + β) / (weightedL2ENorm T.hcm.measure s f ^ β *
        weightedL2ENorm T.hcm.measure β (T.transform f) ^ s)) ≤
      (T.hcm.measure S * T.hcm.measure F) ^ (s * β / (2 * T.hcm.a)) := by
    rw [← mul_div_assoc]; exact ENNReal.div_le_of_le_mul' h
  have hp := ENNReal.rpow_le_rpow hdiv hexp.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hexp.le, ENNReal.ofReal_rpow_of_nonneg hC₀ hexp.le,
    ← ENNReal.rpow_mul, show s * β / (2 * T.hcm.a) * (2 * T.hcm.a / (s * β)) = 1 by
      field_simp [ha.ne', hs₀.ne', hβ₀.ne'], ENNReal.rpow_one] at hp
  exact hp

/-- Subcritical essential-support product lower bound ($0 < s < a$, $0 < \beta < a$):
$C (1 - \varepsilon_1^2)^{a/\beta} (1 - \varepsilon_2^2)^{a/s}\,C(s,\beta,f) \le
\mu(S)\,\mu(F)$. -/
theorem localized_measure_mul_ge_of_lt {s β : ℝ} (hs₀ : 0 < s) (hs : s < T.hcm.a) (hβ₀ : 0 < β)
    (hβ : β < T.hcm.a) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ}, 0 ≤ ε₁ → ε₁ < 1 → 0 ≤ ε₂ → ε₂ < 1 →
      ∀ {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
        {f : Lp ℂ 2 T.hcm.measure}, f ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF →
        ENNReal.ofReal (C * (1 - ε₁ ^ 2) ^ (T.hcm.a / β) * (1 - ε₂ ^ 2) ^ (T.hcm.a / s)) *
          T.dispersionSignalConst s β f ≤ T.hcm.measure S * T.hcm.measure F := by
  have ha := T.hcm.ha
  obtain ⟨C₀, hC₀, hheis⟩ := T.localized_heisenberg_of_lt hs₀ hs hβ₀ hβ
  refine ⟨C₀ ^ (2 * T.hcm.a / (s * β)), Real.rpow_pos_of_pos hC₀ _,
    fun {ε₁ ε₂} hε₁₀ hε₁₁ hε₂₀ hε₂₁ {S F} hS hF {f} hf ↦ ?_⟩
  have h1ε₁ : 0 ≤ 1 - ε₁ ^ 2 := by nlinarith
  have h1ε₂ : 0 ≤ 1 - ε₂ ^ 2 := by nlinarith
  refine (T.rpow_div_of_mul_le hs₀ hβ₀ (by positivity)
    (hheis hε₁₀ hε₁₁ hε₂₀ hε₂₁ hS hF hf)).trans_eq' ?_
  congr 2
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC₀.le (by positivity),
    ← Real.rpow_mul h1ε₁, ← Real.rpow_mul h1ε₂,
    show s / 2 * (2 * T.hcm.a / (s * β)) = T.hcm.a / β by field_simp [hs₀.ne', hβ₀.ne'],
    show β / 2 * (2 * T.hcm.a / (s * β)) = T.hcm.a / s by field_simp [hs₀.ne', hβ₀.ne']]

/-- Supercritical essential-support product lower bound ($s > a$, $\beta > a$):
$C (1 - \varepsilon_1^2)(1 - \varepsilon_2^2)\,C(s,\beta,f) \le \mu(S)\,\mu(F)$. -/
theorem localized_measure_mul_ge_of_gt {s β : ℝ} (hs : T.hcm.a < s) (hβ : T.hcm.a < β) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ}, 0 ≤ ε₁ → ε₁ < 1 → 0 ≤ ε₂ → ε₂ < 1 →
      ∀ {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
        {f : Lp ℂ 2 T.hcm.measure}, f ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF →
        ENNReal.ofReal (C * (1 - ε₁ ^ 2) * (1 - ε₂ ^ 2)) *
          T.dispersionSignalConst s β f ≤ T.hcm.measure S * T.hcm.measure F := by
  have ha := T.hcm.ha; have hs₀ : 0 < s := ha.trans hs; have hβ₀ : 0 < β := ha.trans hβ
  obtain ⟨C₀, hC₀, hheis⟩ := T.localized_heisenberg_of_gt hs hβ
  refine ⟨C₀ ^ (2 * T.hcm.a / (s * β)), Real.rpow_pos_of_pos hC₀ _,
    fun {ε₁ ε₂} hε₁₀ hε₁₁ hε₂₀ hε₂₁ {S F} hS hF {f} hf ↦ ?_⟩
  have h1ε₁ : 0 ≤ 1 - ε₁ ^ 2 := by nlinarith
  have h1ε₂ : 0 ≤ 1 - ε₂ ^ 2 := by nlinarith
  refine (T.rpow_div_of_mul_le hs₀ hβ₀ (by positivity)
    (hheis hε₁₀ hε₁₁ hε₂₀ hε₂₁ hS hF hf)).trans_eq' ?_
  congr 2
  rw [Real.mul_rpow hC₀.le (by positivity), ← Real.rpow_mul (mul_nonneg h1ε₁ h1ε₂),
    show s * β / (2 * T.hcm.a) * (2 * T.hcm.a / (s * β)) = 1 by
      field_simp [ha.ne', hs₀.ne', hβ₀.ne'], Real.rpow_one]; ring

/-- Critical essential-support product lower bound ($s = \beta = a$): for $\varepsilon \in (0, 1)$,
$C ((1 - \varepsilon_1^2)(1 - \varepsilon_2^2))^{1/(1 - \varepsilon)}\,C(a,a,f) \le
\mu(S)\,\mu(F)$. -/
theorem localized_measure_mul_ge_critical {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ}, 0 ≤ ε₁ → ε₁ < 1 → 0 ≤ ε₂ → ε₂ < 1 →
      ∀ {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
        {f : Lp ℂ 2 T.hcm.measure}, f ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF →
        ENNReal.ofReal (C * ((1 - ε₁ ^ 2) * (1 - ε₂ ^ 2)) ^ ((1 - ε)⁻¹)) *
          T.dispersionSignalConst T.hcm.a T.hcm.a f ≤ T.hcm.measure S * T.hcm.measure F := by
  have ha := T.hcm.ha; have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  obtain ⟨C₀, hC₀, hheis⟩ := T.localized_heisenberg_critical hε₀ hε₁
  refine ⟨C₀ ^ (2 : ℝ), by positivity,
    fun {ε₁ ε₂} hε₁₀ hε₁₁ hε₂₀ hε₂₁ {S F} hS hF {f} hf ↦ ?_⟩
  have h1ε₁ : 0 ≤ 1 - ε₁ ^ 2 := by nlinarith
  have h1ε₂ : 0 ≤ 1 - ε₂ ^ 2 := by nlinarith
  have h := hheis hε₁₀ hε₁₁ hε₂₀ hε₂₁ hS hF hf
  rw [mul_assoc, mul_comm ((T.hcm.measure S * T.hcm.measure F) ^ _)] at h
  have hdiv : ENNReal.ofReal (C₀ * ((1 - ε₁ ^ 2) * (1 - ε₂ ^ 2)) ^ (2 - 2 * ε)⁻¹) *
        (‖f‖ₑ ^ (2 : ℝ) / (weightedL2ENorm T.hcm.measure T.hcm.a f *
          weightedL2ENorm T.hcm.measure T.hcm.a (T.transform f))) ≤
      (T.hcm.measure S * T.hcm.measure F) ^ (2 : ℝ)⁻¹ := by
    rw [← mul_div_assoc]; exact ENNReal.div_le_of_le_mul' h
  have hp := ENNReal.rpow_le_rpow hdiv zero_le_two
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one] at hp
  refine hp.trans_eq' ?_
  have hsig : T.dispersionSignalConst T.hcm.a T.hcm.a f =
      (‖f‖ₑ ^ (2 : ℝ) / (weightedL2ENorm T.hcm.measure T.hcm.a f *
        weightedL2ENorm T.hcm.measure T.hcm.a (T.transform f))) ^ (2 : ℝ) := by
    dsimp only [dispersionSignalConst]
    rw [show ‖f‖ₑ ^ (T.hcm.a + T.hcm.a) = (‖f‖ₑ ^ (2 : ℝ)) ^ T.hcm.a by
          rw [← ENNReal.rpow_mul, two_mul],
      ← ENNReal.mul_rpow_of_nonneg _ _ ha.le, ← ENNReal.div_rpow_of_nonneg _ _ ha.le,
      ← ENNReal.rpow_mul, show T.hcm.a * (2 * T.hcm.a / (T.hcm.a * T.hcm.a)) = 2 by
        field_simp [ha.ne']]
  rw [hsig]; congr 2
  rw [Real.mul_rpow hC₀.le (by positivity), ← Real.rpow_mul (mul_nonneg h1ε₁ h1ε₂),
    show (2 - 2 * ε)⁻¹ * 2 = (1 - ε)⁻¹ by field_simp [h1e.ne']]

end LocalizedHeisenberg

/-! ### 7. Global Heisenberg-Type Uncertainty Principles on $L^2(\Omega, \mu)$ -/

section GlobalHeisenberg

variable {d : ℕ} (T : FourierLikeTransform d)

private lemma exists_freqLimitingOp_closedBall_one_bound {s : ℝ} (hs : 0 < s) :
    ∃ M > 0, ∀ (g : Lp ℂ 2 T.hcm.measure), g ≠ 0 →
      weightedL2ENorm T.hcm.measure s g ≠ ∞ →
      ‖T.freqLimitingOp (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        measurableSet_closedBall g‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖g‖ ^ 2 + M * (weightedL2ENorm T.hcm.measure s g).toReal ^ 2 := by
  have ha := T.hcm.ha
  let B₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have hB₁_pos : 0 < T.hcm.measure B₁ := T.hcm.measure_closedBall_zero_pos zero_lt_one
  have hB₁_lt : T.hcm.measure B₁ < ∞ := (T.hcm.measure_closedBall_zero_ne_top zero_lt_one).lt_top
  have hB₁_real : 0 < T.hcm.measure.real B₁ := ENNReal.toReal_pos hB₁_pos.ne' hB₁_lt.ne
  rcases lt_trichotomy s T.hcm.a with hlt | rfl | hgt
  · obtain ⟨C₁, hC₁, hsub⟩ := T.enorm_freqLimitingOp_sq_le_of_lt hs hlt
    refine ⟨C₁ * T.hcm.measure.real B₁ ^ (s / T.hcm.a), by positivity, fun g _ hW ↦ ?_⟩
    have h1 := hsub g B₁ measurableSet_closedBall hB₁_pos hB₁_lt
    rw [lp_enorm_rpow_ofReal _ zero_le_two, Real.rpow_two,
      enorm_rpow_ofReal hB₁_lt.ne (div_nonneg hs.le ha.le), ← Measure.real,
      enorm_rpow_ofReal hW zero_le_two, Real.rpow_two,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h1
    nlinarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1, sq_nonneg ‖g‖]
  · obtain ⟨C₁, hC₁, hcrit⟩ := T.enorm_freqLimitingOp_sq_le_critical
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    set K := C₁ * T.hcm.measure.real B₁ ^ (1 - (1 / 2 : ℝ))
    have hK : 0 < K := by positivity
    refine ⟨K ^ 2 / 2, by positivity, fun g _ hW ↦ ?_⟩
    have h1 := hcrit g B₁ measurableSet_closedBall hB₁_pos hB₁_lt
    rw [lp_enorm_rpow_ofReal _ zero_le_two, Real.rpow_two,
      enorm_rpow_ofReal hB₁_lt.ne (by norm_num), ← Measure.real,
      lp_enorm_rpow_ofReal g (by norm_num), enorm_rpow_ofReal hW (by norm_num),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, Real.rpow_one, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    dsimp only [K]
    nlinarith [sq_nonneg (‖g‖ -
      (C₁ * T.hcm.measure.real B₁ ^ (1 - (1 / 2 : ℝ))) *
        (weightedL2ENorm T.hcm.measure T.hcm.a g).toReal)]
  · obtain ⟨C₁, hC₁, hsup⟩ := T.enorm_freqLimitingOp_sq_le_of_gt hgt
    set K := 2 * C₁ * T.hcm.measure.real B₁
    have hK : 0 < K := by positivity
    refine ⟨(T.hcm.a / s) * K ^ (s / T.hcm.a), by positivity, fun g hg0 hW ↦ ?_⟩
    have h1 := hsup g B₁ measurableSet_closedBall hB₁_pos hB₁_lt
    have hexp1 : 0 < 2 - 2 * T.hcm.a / s := by
      have : 2 * T.hcm.a / s < 2 := (div_lt_iff₀ hs).mpr (by linarith); linarith
    rw [lp_enorm_rpow_ofReal _ zero_le_two, Real.rpow_two, ← ENNReal.ofReal_toReal hB₁_lt.ne,
      ← Measure.real, lp_enorm_rpow_ofReal g hexp1.le,
      enorm_rpow_ofReal hW (div_nonneg (by positivity) hs.le),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    set A := ‖g‖; set W := (weightedL2ENorm T.hcm.measure s g).toReal
    have hA : 0 < A := norm_pos_iff.mpr hg0
    have hWpos : 0 < W := ENNReal.toReal_pos (weightedL2ENorm_pos_of_ne_zero T.hcm s hg0).ne' hW
    have hw1 : 0 < 1 - T.hcm.a / s := sub_pos.mpr ((div_lt_one hs).mpr hgt)
    have hw2 : 0 < T.hcm.a / s := by positivity
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le
      (sq_nonneg A) (mul_nonneg (Real.rpow_nonneg hK.le (s / T.hcm.a)) (sq_nonneg W))
      (sub_add_cancel _ _)
    rw [Real.mul_rpow (Real.rpow_nonneg hK.le _) (sq_nonneg W), ← Real.rpow_mul hK.le,
      show (s / T.hcm.a) * (T.hcm.a / s) = 1 by field_simp [ha.ne', hs.ne'], Real.rpow_one,
      ← Real.rpow_two A, ← Real.rpow_two W, ← Real.rpow_mul hA.le, ← Real.rpow_mul hWpos.le,
      show (2 : ℝ) * (1 - T.hcm.a / s) = 2 - 2 * T.hcm.a / s by ring,
      show (2 : ℝ) * (T.hcm.a / s) = 2 * T.hcm.a / s by ring, ← mul_assoc (T.hcm.a / s),
      Real.rpow_two A, Real.rpow_two W] at hgm
    have hhalf : C₁ * T.hcm.measure.real B₁ * A ^ (2 - 2 * T.hcm.a / s) * W ^ (2 * T.hcm.a / s) =
        (1 / 2) * (A ^ (2 - 2 * T.hcm.a / s) * (K * W ^ (2 * T.hcm.a / s))) := by
      dsimp only [K]; ring
    have h1a : (1 / 2 : ℝ) * (1 - T.hcm.a / s) * A ^ 2 ≤ (1 / 2 : ℝ) * A ^ 2 := by
      nlinarith [mul_nonneg hw2.le (sq_nonneg A)]
    have h2w : (1 / 2 : ℝ) * ((T.hcm.a / s) * K ^ (s / T.hcm.a) * W ^ 2) ≤
        (T.hcm.a / s) * K ^ (s / T.hcm.a) * W ^ 2 := by
      have : 0 ≤ (T.hcm.a / s) * K ^ (s / T.hcm.a) * W ^ 2 := by positivity
      linarith
    have h12 : (1 / 2 : ℝ) * ((1 - T.hcm.a / s) * A ^ 2 +
          (T.hcm.a / s) * K ^ (s / T.hcm.a) * W ^ 2) ≤
        (1 / 2 : ℝ) * A ^ 2 + (T.hcm.a / s) * K ^ (s / T.hcm.a) * W ^ 2 := by
      calc (1 / 2 : ℝ) * ((1 - T.hcm.a / s) * A ^ 2 + (T.hcm.a / s) * K ^ (s / T.hcm.a) * W ^ 2)
          = (1 / 2 : ℝ) * (1 - T.hcm.a / s) * A ^ 2 +
              (1 / 2 : ℝ) * ((T.hcm.a / s) * K ^ (s / T.hcm.a) * W ^ 2) := by ring
        _ ≤ (1 / 2 : ℝ) * A ^ 2 + (T.hcm.a / s) * K ^ (s / T.hcm.a) * W ^ 2 := add_le_add h1a h2w
    exact (h2.trans_eq hhalf).trans ((mul_le_mul_of_nonneg_left hgm (by norm_num)).trans h12)

private lemma exists_heisenberg_add_sq_unit_scale {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    ∃ c > 0, ∀ g : Lp ℂ 2 T.hcm.measure,
      ENNReal.ofReal c * ‖g‖ₑ ^ (2 : ℝ) ≤
        weightedL2ENorm T.hcm.measure s g ^ (2 : ℝ) +
          weightedL2ENorm T.hcm.measure β (T.transform g) ^ (2 : ℝ) := by
  obtain ⟨M, hM, hB₁⟩ := T.exists_freqLimitingOp_closedBall_one_bound hs
  refine ⟨(2 * max M 1)⁻¹, by positivity, fun g ↦ ?_⟩
  by_cases hg0 : g = 0; · simp [hg0]
  by_cases hW1 : weightedL2ENorm T.hcm.measure s g = ∞
  · simp [hW1, ENNReal.top_rpow_of_pos zero_lt_two]
  by_cases hW2 : weightedL2ENorm T.hcm.measure β (T.transform g) = ∞
  · simp [hW2, ENNReal.top_rpow_of_pos zero_lt_two]
  let B₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have hcompl_enorm : ‖T.freqLimitingOp B₁ᶜ measurableSet_closedBall.compl g‖ₑ ^ (2 : ℝ) ≤
      weightedL2ENorm T.hcm.measure β (T.transform g) ^ (2 : ℝ) := by
    have h1 : ‖T.freqLimitingOp B₁ᶜ measurableSet_closedBall.compl g‖ₑ =
        ‖timeLimitingOp T.hcm.measure B₁ᶜ measurableSet_closedBall.compl (T.transform g)‖ₑ := by
      rw [← ofReal_norm, ← T.transform.norm_map, T.transform_freqLimitingOp, ofReal_norm]
    rw [h1]
    simpa [Real.one_rpow] using
      T.enorm_timeLimitingOp_compl_closedBall_sq_le zero_lt_one hβ (T.transform g)
  rw [lp_enorm_rpow_ofReal _ zero_le_two, Real.rpow_two,
    enorm_rpow_ofReal hW2 zero_le_two, Real.rpow_two] at hcompl_enorm
  have hcompl_sq : ‖T.freqLimitingOp B₁ᶜ measurableSet_closedBall.compl g‖ ^ 2 ≤
      (weightedL2ENorm T.hcm.measure β (T.transform g)).toReal ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hcompl_enorm
  have hpyth := T.norm_sq_eq_freqLimitingOp_add_compl B₁ measurableSet_closedBall g
  have h1 := hB₁ g hg0 hW1
  have hmax : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hsum : (1 / 2 : ℝ) * ‖g‖ ^ 2 ≤ max M 1 * ((weightedL2ENorm T.hcm.measure s g).toReal ^ 2 +
      (weightedL2ENorm T.hcm.measure β (T.transform g)).toReal ^ 2) := by
    nlinarith [le_max_left M 1, le_max_right M 1,
      sq_nonneg (weightedL2ENorm T.hcm.measure s g).toReal,
      sq_nonneg (weightedL2ENorm T.hcm.measure β (T.transform g)).toReal]
  have hreal : (2 * max M 1)⁻¹ * ‖g‖ ^ 2 ≤ (weightedL2ENorm T.hcm.measure s g).toReal ^ 2 +
      (weightedL2ENorm T.hcm.measure β (T.transform g)).toReal ^ 2 := by
    calc (2 * max M 1)⁻¹ * ‖g‖ ^ 2 = (max M 1)⁻¹ * ((1 / 2 : ℝ) * ‖g‖ ^ 2) := by
          field_simp [hmax.ne']
      _ ≤ (max M 1)⁻¹ * (max M 1 * ((weightedL2ENorm T.hcm.measure s g).toReal ^ 2 +
            (weightedL2ENorm T.hcm.measure β (T.transform g)).toReal ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by field_simp [hmax.ne']
  rw [lp_enorm_rpow_ofReal g zero_le_two, Real.rpow_two, enorm_rpow_ofReal hW1 zero_le_two,
    Real.rpow_two, enorm_rpow_ofReal hW2 zero_le_two, Real.rpow_two,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma dilation_add_sq_step {s β c : ℝ} (hs : 0 < s) (hβ : 0 < β) (hc : 0 < c)
    (hadd : ∀ g : Lp ℂ 2 T.hcm.measure,
      ENNReal.ofReal c * ‖g‖ₑ ^ (2 : ℝ) ≤
        weightedL2ENorm T.hcm.measure s g ^ (2 : ℝ) +
          weightedL2ENorm T.hcm.measure β (T.transform g) ^ (2 : ℝ))
    {f : Lp ℂ 2 T.hcm.measure} (hf0 : f ≠ 0)
    (hW1 : weightedL2ENorm T.hcm.measure s f ≠ ∞)
    (hW2 : weightedL2ENorm T.hcm.measure β (T.transform f) ≠ ∞) :
    (c / 2) * ‖f‖ ^ 2 ≤ ((weightedL2ENorm T.hcm.measure s f).toReal ^ (β / (s + β)) *
      (weightedL2ENorm T.hcm.measure β (T.transform f)).toReal ^ (s / (s + β))) ^ 2 := by
  have hTf0 : T.transform f ≠ 0 := fun h ↦ hf0 (T.transform.injective (by simp [h]))
  set W₁ := (weightedL2ENorm T.hcm.measure s f).toReal
  set W₂ := (weightedL2ENorm T.hcm.measure β (T.transform f)).toReal
  have hW₁ : 0 < W₁ := ENNReal.toReal_pos (weightedL2ENorm_pos_of_ne_zero T.hcm s hf0).ne' hW1
  have hW₂ : 0 < W₂ := ENNReal.toReal_pos (weightedL2ENorm_pos_of_ne_zero T.hcm β hTf0).ne' hW2
  obtain ⟨ht, hterm1, hterm2⟩ := balance_rpow hs hβ hW₁ hW₂
  set t := (W₂ / W₁) ^ (s + β)⁻¹
  have hg := hadd (T.dilationOp ht f)
  have hdil : ‖T.dilationOp ht f‖ₑ = ‖f‖ₑ := by
    rw [← ofReal_norm, (T.dilationOp ht).norm_map, ofReal_norm]
  rw [hdil, T.weightedL2ENorm_dilationOp ht s f, T.transform_dilationOp ht f,
    T.weightedL2ENorm_dilationOp (inv_pos.mpr ht) β (T.transform f),
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    ofReal_sq_eq (Real.rpow_nonneg ht.le s),
    ofReal_sq_eq (Real.rpow_nonneg (inv_pos.mpr ht).le β),
    lp_enorm_rpow_ofReal f zero_le_two, enorm_rpow_ofReal hW1 zero_le_two,
    enorm_rpow_ofReal hW2 zero_le_two, Real.rpow_two, Real.rpow_two, Real.rpow_two,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hg
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hg
  rw [← mul_pow, ← mul_pow, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, hterm1, hterm2] at hreal
  linarith

/-- Global Heisenberg-type uncertainty principle on $L^2(\Omega, \mu)$: for all $s, \beta > 0$,
$C\,\|f\|_{2,\mu}^{s + \beta} \le \||x|^s f\|_{2,\mu}^\beta\,
\||\xi|^\beta \mathcal{T} f\|_{2,\mu}^s$. -/
theorem heisenberg_uncertainty_L2 {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    ∃ C > 0, ∀ f : Lp ℂ 2 T.hcm.measure,
      ENNReal.ofReal C * ‖f‖ₑ ^ (s + β) ≤
        weightedL2ENorm T.hcm.measure s f ^ β *
          weightedL2ENorm T.hcm.measure β (T.transform f) ^ s := by
  obtain ⟨c, hc, hadd⟩ := T.exists_heisenberg_add_sq_unit_scale hs hβ
  refine ⟨(c / 2) ^ ((s + β) / 2), Real.rpow_pos_of_pos (by positivity) _, fun f ↦ ?_⟩
  by_cases hf0 : f = 0; · simp [hf0, ENNReal.zero_rpow_of_pos (add_pos hs hβ)]
  have hTf0 : T.transform f ≠ 0 := fun h ↦ hf0 (T.transform.injective (by simp [h]))
  have hW1_pos := weightedL2ENorm_pos_of_ne_zero T.hcm s hf0
  have hW2_pos := weightedL2ENorm_pos_of_ne_zero T.hcm β hTf0
  by_cases hW1 : weightedL2ENorm T.hcm.measure s f = ∞
  · rw [hW1, ENNReal.top_rpow_of_pos hβ, ENNReal.top_mul (rpow_pos_of_pos hW2_pos hs).ne']
    exact le_top
  by_cases hW2 : weightedL2ENorm T.hcm.measure β (T.transform f) = ∞
  · rw [hW2, ENNReal.top_rpow_of_pos hs, ENNReal.mul_top (rpow_pos_of_pos hW1_pos hβ).ne']
    exact le_top
  set W₁ := (weightedL2ENorm T.hcm.measure s f).toReal
  set W₂ := (weightedL2ENorm T.hcm.measure β (T.transform f)).toReal
  have hW₁ : 0 < W₁ := ENNReal.toReal_pos hW1_pos.ne' hW1
  have hW₂ : 0 < W₂ := ENNReal.toReal_pos hW2_pos.ne' hW2
  have hp := Real.rpow_le_rpow (by positivity)
    (T.dilation_add_sq_step hs hβ hc hadd hf0 hW1 hW2) (by positivity : 0 ≤ (s + β) / 2)
  rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_two ‖f‖,
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_two (W₁ ^ _ * W₂ ^ _),
    ← Real.rpow_mul (by positivity), show (2 : ℝ) * ((s + β) / 2) = s + β by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hW₁.le, ← Real.rpow_mul hW₂.le,
    show β / (s + β) * (s + β) = β by field_simp [(add_pos hs hβ).ne'],
    show s / (s + β) * (s + β) = s by field_simp [(add_pos hs hβ).ne']] at hp
  rw [lp_enorm_rpow_ofReal f (add_pos hs hβ).le, enorm_rpow_ofReal hW1 hβ.le,
    enorm_rpow_ofReal hW2 hs.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hp

/-- Equal-exponent product Heisenberg uncertainty principle ($s = \beta > 0$):
$C\,\|f\|_{2,\mu}^2 \le \||x|^s f\|_{2,\mu}\,\||\xi|^s \mathcal{T} f\|_{2,\mu}$. -/
theorem heisenberg_uncertainty_L2_eq {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ f : Lp ℂ 2 T.hcm.measure,
      ENNReal.ofReal C * ‖f‖ₑ ^ (2 : ℝ) ≤
        weightedL2ENorm T.hcm.measure s f * weightedL2ENorm T.hcm.measure s (T.transform f) := by
  obtain ⟨C₀, hC₀, hmain⟩ := T.heisenberg_uncertainty_L2 hs hs
  refine ⟨C₀ ^ s⁻¹, Real.rpow_pos_of_pos hC₀ _, fun f ↦ ?_⟩
  have hp := ENNReal.rpow_le_rpow (hmain f) (inv_nonneg.mpr hs.le)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hs.le),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hs.le),
    ENNReal.ofReal_rpow_of_pos hC₀, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (s + s) * s⁻¹ = 2 by field_simp [hs.ne']; ring,
    mul_inv_cancel₀ hs.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hp

/-- Dilation equivalence between the equal-exponent product form
$C \|f\|_{2,\mu}^2 \le \||x|^s f\|_{2,\mu}\,\||\xi|^s \mathcal{T} f\|_{2,\mu}$ and the additive
form $2C \|f\|_{2,\mu}^2 \le \||x|^s f\|_{2,\mu}^2 + \||\xi|^s \mathcal{T} f\|_{2,\mu}^2$. -/
theorem heisenberg_uncertainty_L2_mul_iff_add_sq {s C : ℝ} (hs : 0 < s) (hC : 0 < C) :
    (∀ f : Lp ℂ 2 T.hcm.measure,
      ENNReal.ofReal C * ‖f‖ₑ ^ (2 : ℝ) ≤
        weightedL2ENorm T.hcm.measure s f * weightedL2ENorm T.hcm.measure s (T.transform f)) ↔
    (∀ f : Lp ℂ 2 T.hcm.measure,
      ENNReal.ofReal (2 * C) * ‖f‖ₑ ^ (2 : ℝ) ≤
        weightedL2ENorm T.hcm.measure s f ^ (2 : ℝ) +
          weightedL2ENorm T.hcm.measure s (T.transform f) ^ (2 : ℝ)) := by
  refine ⟨fun hmul f ↦ ?_, fun hadd f ↦ ?_⟩
  · by_cases hW1 : weightedL2ENorm T.hcm.measure s f = ∞
    · simp [hW1, ENNReal.top_rpow_of_pos zero_lt_two]
    by_cases hW2 : weightedL2ENorm T.hcm.measure s (T.transform f) = ∞
    · simp [hW2, ENNReal.top_rpow_of_pos zero_lt_two]
    have h1 := hmul f
    rw [lp_enorm_rpow_ofReal f zero_le_two, Real.rpow_two, ← ENNReal.ofReal_toReal hW1,
      ← ENNReal.ofReal_toReal hW2, ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h1
    have hr := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    rw [lp_enorm_rpow_ofReal f zero_le_two, Real.rpow_two, enorm_rpow_ofReal hW1 zero_le_two,
      Real.rpow_two, enorm_rpow_ofReal hW2 zero_le_two, Real.rpow_two,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by
      nlinarith [sq_nonneg ((weightedL2ENorm T.hcm.measure s f).toReal -
        (weightedL2ENorm T.hcm.measure s (T.transform f)).toReal)])
  · by_cases hf0 : f = 0; · simp [hf0]
    have hTf0 : T.transform f ≠ 0 := fun h ↦ hf0 (T.transform.injective (by simp [h]))
    have hW1_pos := weightedL2ENorm_pos_of_ne_zero T.hcm s hf0
    have hW2_pos := weightedL2ENorm_pos_of_ne_zero T.hcm s hTf0
    by_cases hW1 : weightedL2ENorm T.hcm.measure s f = ∞
    · rw [hW1, ENNReal.top_mul hW2_pos.ne']; exact le_top
    by_cases hW2 : weightedL2ENorm T.hcm.measure s (T.transform f) = ∞
    · rw [hW2, ENNReal.mul_top hW1_pos.ne']; exact le_top
    have hr := T.dilation_add_sq_step hs hs (mul_pos zero_lt_two hC) hadd hf0 hW1 hW2
    set W₁ := (weightedL2ENorm T.hcm.measure s f).toReal
    set W₂ := (weightedL2ENorm T.hcm.measure s (T.transform f)).toReal
    have hW₁ : 0 < W₁ := ENNReal.toReal_pos hW1_pos.ne' hW1
    have hW₂ : 0 < W₂ := ENNReal.toReal_pos hW2_pos.ne' hW2
    have hprod_sq : (W₁ ^ (s / (s + s)) * W₂ ^ (s / (s + s))) ^ 2 = W₁ * W₂ := by
      rw [mul_pow, ← Real.rpow_two (W₁ ^ _), ← Real.rpow_two (W₂ ^ _), ← Real.rpow_mul hW₁.le,
        ← Real.rpow_mul hW₂.le, show s / (s + s) * 2 = 1 by field_simp [hs.ne']; ring,
        Real.rpow_one, Real.rpow_one]
    rw [hprod_sq] at hr
    rw [lp_enorm_rpow_ofReal f zero_le_two, Real.rpow_two, ← ENNReal.ofReal_toReal hW1,
      ← ENNReal.ofReal_toReal hW2, ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Equal-exponent additive Heisenberg uncertainty principle ($s > 0$):
$C\,\|f\|_{2,\mu}^2 \le \||x|^s f\|_{2,\mu}^2 + \||\xi|^s \mathcal{T} f\|_{2,\mu}^2$. -/
theorem heisenberg_uncertainty_L2_add_sq {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ f : Lp ℂ 2 T.hcm.measure,
      ENNReal.ofReal C * ‖f‖ₑ ^ (2 : ℝ) ≤
        weightedL2ENorm T.hcm.measure s f ^ (2 : ℝ) +
          weightedL2ENorm T.hcm.measure s (T.transform f) ^ (2 : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := T.heisenberg_uncertainty_L2_eq hs
  exact ⟨2 * C, by positivity, (T.heisenberg_uncertainty_L2_mul_iff_add_sq hs hC).mp hmain⟩

end GlobalHeisenberg

end FourierLikeTransform

end Papers.arxiv_1711_05418
