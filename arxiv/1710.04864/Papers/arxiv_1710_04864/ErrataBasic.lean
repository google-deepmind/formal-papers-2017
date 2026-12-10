module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. K. Panchal, Pravinkumar V. Dole, "Linear
   Canonical Transform On Boehmian Space", arXiv:1710.04864, https://arxiv.org/abs/1710.04864.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_04864.BoehmianLCT

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Standing Non-Vacuity, Integrability, and Delta-Example Errata

Foundational non-vacuity witness, shared Gaussian test functions, and counterexamples to the
early integrability, real-valuedness, and Example delta-sequence discrepancies in S. K. Panchal
and Pravinkumar V. Dole, *"Linear Canonical Transform On Boehmian Space"* (`arXiv:1710.04864v1`).

## Main declarations

- `Papers.arxiv_1710_04864.standing_hypotheses_nonvacuous`: joint satisfiability witness.
- `Papers.arxiv_1710_04864.lctFun_not_integrable_of_l12`: counterexample to line 66.
- `Papers.arxiv_1710_04864.gaussChirpFun`, `Papers.arxiv_1710_04864.l12Gauss`,
  `Papers.arxiv_1710_04864.lctFun_gaussChirpFun`,
  `Papers.arxiv_1710_04864.lctFun_l12Gauss_ne_zero`: Gaussian chirp test element in
  $\mathcal{L}^{1,2}(\mathbb{R})$ and its non-vanishing LCT.
- `Papers.arxiv_1710_04864.literal_example_not_real_valued`: counterexample to line 91.
- `Papers.arxiv_1710_04864.literalExampleFun`,
  `Papers.arxiv_1710_04864.literalExampleFun_discontinuous`,
  `Papers.arxiv_1710_04864.literalExampleFun_chirped_integral_eq`,
  `Papers.arxiv_1710_04864.literalExampleFun_chirped_integral_ne_one`: counterexamples to lines
  96–103 (with `literalExampleFun_chirped_integral_zero` recording vanishing on $(-\infty, 0]$
  for $b \neq 0$ and $n \ge 1$).
- `Papers.arxiv_1710_04864.lctNormConst_ne_one`,
  `Papers.arxiv_1710_04864.lctFun_deltaSeq_zero`: normalization helper disproofs.

## Source correspondence

- `main.tex`: Section 1 line 66; Section 2 lines 91, 96–103. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_1710_04864

open MeasureTheory Complex Filter Set Topology
open scoped Real ENNReal Matrix.SpecialLinearGroup Interval

/-! ### 0. Joint non-vacuity witness -/

/-- Joint satisfiability witness on $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{SL}(2, \mathbb{R})$: $a, b, d \neq 0$, both canonical delta sequences belong to
$\bigtriangledown$, and $\delta_0$ embeds nontrivially into $\mathcal{B}_{\mathcal{L}^{1,2}}$. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0),
      paramA A ≠ 0 ∧ paramD A ≠ 0 ∧ smoothDeltaSeq A ∈ deltaSeqSet A ∧
      repairedExampleDeltaSeq A ∈ deltaSeqSet A ∧
      embedL12 A hb (smoothDeltaSeq A 0) ≠ 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then 1 else if j = 1 then 1 else 0
  have hdet : M.det = 1 := by rw [Matrix.det_fin_two]; simp [M]
  let A : Matrix.SpecialLinearGroup (Fin 2) ℝ := ⟨M, hdet⟩
  have ha : paramA A ≠ 0 := by change M 0 0 ≠ 0; simp [M]
  have hb : paramB A ≠ 0 := by change M 0 1 ≠ 0; simp [M]
  have hd : paramD A ≠ 0 := by change M 1 1 ≠ 0; simp [M]
  refine ⟨A, hb, ha, hd, smoothDeltaSeq_mem_deltaSeqSet A,
    repairedExampleDeltaSeq_mem_deltaSeqSet A, fun hzero ↦ ?_⟩
  have h0 : smoothDeltaSeq A 0 = 0 :=
    embedL12_injective A hb (hzero.trans (map_zero _).symm)
  have hint := (mem_deltaSeqSet_iff.mp (smoothDeltaSeq_mem_deltaSeqSet A)).integral_chirp_eq_one 0
  have hint0 : ∫ t : ℝ, lctChirp (paramA A / paramB A) t * smoothDeltaSeq A 0 t = 0 := by
    rw [h0]
    exact (integral_congr_ae (L12.coeFn_zero.mono fun t ht ↦ by
      simp only [ht, Pi.zero_apply, mul_zero])).trans (integral_zero ℝ ℂ)
  exact zero_ne_one (hint0.symm.trans hint)

private lemma not_integrableOn_Ioi_inv_add {c : ℝ} (hc : 0 ≤ c) (T : ℝ) :
    ¬ IntegrableOn (fun t : ℝ ↦ (t + c)⁻¹) (Ioi T) := by
  intro h
  let M : ℝ := max (max c 1) T
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_right c 1).trans (le_max_left _ _))
  refine not_integrableOn_Ioi_rpow_of_neg_one_le (a := M) (s := -1) le_rfl ?_
  refine ((h.mono (Ioi_subset_Ioi (le_max_right (max c 1) T)) le_rfl).const_mul 2).mono'
    ((measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htc : c ≤ t := ((le_max_left c 1).trans (le_max_left _ _)).trans (le_of_lt ht)
  have ht0 : 0 < t := hM.trans ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _), Real.rpow_neg_one,
    ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ ht0 (by linarith)]
  linarith

/-! ### 1. Non-integrability of LCT on $\mathcal{L}^{1,2}(\mathbb{R})$ (line 66) -/

/-- Counterexample to line 66: for every $A \in \mathrm{SL}(2, \mathbb{R})$ with $b \neq 0$, there
exists $f \in \mathcal{L}^{1,2}(\mathbb{R})$ whose LCT is not in $L^1(\mathbb{R})$. -/
theorem lctFun_not_integrable_of_l12 {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) : ∃ f : L12, ¬ Integrable (lctFun A f) volume := by
  let g0 : ℝ → ℝ := (Ici (0 : ℝ)).indicator fun t : ℝ ↦ Real.exp (-t)
  let f0 : ℝ → ℂ := fun t ↦ lctChirp (-(paramA A / paramB A)) t * (g0 t : ℂ)
  have hg0_int : Integrable g0 volume := by
    rw [integrable_indicator_iff measurableSet_Ici]
    exact (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).congr_set_ae
      Ioi_ae_eq_Ici.symm |>.congr_fun (fun t _ ↦ by simp [neg_mul]) measurableSet_Ici
  have hg0_two : MemLp g0 2 volume := by
    have hsq : (fun t ↦ g0 t ^ 2) = (Ici (0 : ℝ)).indicator fun t : ℝ ↦ Real.exp (-2 * t) := by
      ext t; by_cases ht : t ∈ Ici (0 : ℝ)
      · simp only [g0, Set.indicator_of_mem ht, ← Real.exp_nat_mul]; congr 1; ring
      · simp [g0, ht]
    refine (memLp_two_iff_integrable_sq
      ((Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ici)).mpr ?_
    rw [hsq, integrable_indicator_iff measurableSet_Ici]
    exact (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  let f : L12 := L12.ofFun f0 (integrable_chirp_mul _ hg0_int.ofReal)
    (memLp_chirp_mul _ hg0_two.ofReal)
  refine ⟨f, fun hint ↦ ?_⟩
  have hval : ∀ u : ℝ, lctFun A f u = MeasureTheory.lctNormConst (paramB A) *
      lctChirp (paramD A / paramB A) u * (1 + I * ((u / paramB A : ℝ) : ℂ))⁻¹ := fun u ↦ by
    rw [lctFun_congr_ae hb (L12.coeFn_ofFun _ _ _) u, lctFun_eq_factored_integral hb]; congr 1
    let a : ℂ := -(1 + I * ((u / paramB A : ℝ) : ℂ))
    have heq : (fun t : ℝ ↦ Complex.exp (-(I / (paramB A : ℂ)) * (u : ℂ) * (t : ℂ)) *
        (lctChirp (paramA A / paramB A) t * f0 t)) =
        (Ici (0 : ℝ)).indicator fun t : ℝ ↦ Complex.exp (a * (t : ℂ)) := by
      ext t; dsimp only [f0, g0]; rw [← mul_assoc (lctChirp _ t), lctChirp_mul_neg, one_mul]
      by_cases ht : t ∈ Ici (0 : ℝ)
      · simp only [Set.indicator_of_mem ht, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; dsimp only [a]; push_cast; ring
      · simp [Set.indicator_of_notMem ht]
    rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_exp_mul_complex_Ioi (by simp [a]) 0, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
    dsimp only [a]; rw [neg_div, div_neg, neg_neg, one_div]
  let c : ℝ := ‖MeasureTheory.lctNormConst (paramB A)‖ * |paramB A|
  have hc : 0 < c := mul_pos (norm_pos_iff.mpr (lctNormConst_ne_zero hb)) (abs_pos.mpr hb)
  have hint_inv : IntegrableOn (fun u : ℝ ↦ (u + |paramB A|)⁻¹) (Ioi 0) := by
    refine (hint.norm.integrableOn (s := Ioi 0)).const_mul c⁻¹ |>.mono'
      (ContinuousOn.aestronglyMeasurable (fun u hu ↦
        ((continuousAt_id.add continuousAt_const).inv₀ (by
          dsimp only [Pi.add_apply, id_eq]
          linarith [show (0 : ℝ) < u from hu, abs_nonneg (paramB A)])).continuousWithinAt)
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : (0 : ℝ) < u := hu; have hba : 0 < |paramB A| := abs_pos.mpr hb
    have hlow : ‖MeasureTheory.lctNormConst (paramB A)‖ / (1 + u / |paramB A|) ≤
        ‖lctFun A f u‖ := by
      rw [hval u, norm_mul, norm_mul, norm_lctChirp, mul_one, norm_inv, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_left (norm_nonneg _)
        (norm_pos_iff.mpr fun h0 ↦ by have hr := congr_arg Complex.re h0; simp at hr) ?_
      calc ‖(1 : ℂ) + I * ((u / paramB A : ℝ) : ℂ)‖
        _ ≤ ‖(1 : ℂ)‖ + ‖I * ((u / paramB A : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = 1 + u / |paramB A| := by
            rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_div, abs_of_pos hu0]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), inv_mul_eq_div, le_div_iff₀ hc]
    calc (u + |paramB A|)⁻¹ * c
      _ = ‖MeasureTheory.lctNormConst (paramB A)‖ / (1 + u / |paramB A|) := by
          dsimp only [c]; field_simp [hba.ne']; ring
      _ ≤ ‖lctFun A f u‖ := hlow
  exact not_integrableOn_Ioi_inv_add (abs_nonneg _) 0 hint_inv

/-! ### 2. Gaussian chirp helper and real-valuedness check (line 91) -/

private lemma integrable_exp_neg_sq : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume :=
  (integrable_exp_neg_mul_sq one_pos).congr (.of_forall fun _ ↦ by dsimp only; rw [neg_one_mul])

/-- Gaussian chirp test function $t \mapsto e^{-\frac{i a}{2 b} t^2} e^{-t^2}$. -/
def gaussChirpFun (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ) : ℂ :=
  lctChirp (-(paramA A / paramB A)) t * (Real.exp (-t ^ 2) : ℂ)

/-- Pointwise evaluation formula for `gaussChirpFun`. -/
theorem gaussChirpFun_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ) :
    gaussChirpFun A t =
      lctChirp (-(paramA A / paramB A)) t * (Real.exp (-t ^ 2) : ℂ) := by rfl

/-- Integrability of `gaussChirpFun A` with respect to Lebesgue measure. -/
theorem integrable_gaussChirpFun (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    Integrable (gaussChirpFun A) volume := by
  rw [show gaussChirpFun A = fun t ↦ lctChirp (-(paramA A / paramB A)) t *
    (Real.exp (-t ^ 2) : ℂ) from funext (gaussChirpFun_apply A)]
  exact integrable_chirp_mul _ (Complex.ofRealCLM.integrable_comp integrable_exp_neg_sq)

/-- Square-integrability (`MemLp _ 2 volume`) of `gaussChirpFun A`. -/
theorem memLp_two_gaussChirpFun (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    MemLp (gaussChirpFun A) 2 volume := by
  rw [show gaussChirpFun A = fun t ↦ lctChirp (-(paramA A / paramB A)) t *
    (Real.exp (-t ^ 2) : ℂ) from funext (gaussChirpFun_apply A)]
  have h2 : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2) ^ 2) volume :=
    (integrable_exp_neg_mul_sq (b := 2) (by norm_num)).congr (.of_forall fun _ ↦ by
      dsimp only; rw [← Real.exp_nat_mul]; congr 1; ring)
  exact memLp_chirp_mul _ (MemLp.ofReal ((memLp_two_iff_integrable_sq (by fun_prop)).mpr h2))

/-- Gaussian test element `gaussChirpFun A` in $\mathcal{L}^{1,2}(\mathbb{R})$. -/
def l12Gauss (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) : L12 :=
  L12.ofFun (gaussChirpFun A) (integrable_gaussChirpFun A) (memLp_two_gaussChirpFun A)

/-- Almost-everywhere representative of `l12Gauss A` is `gaussChirpFun A`. -/
theorem coeFn_l12Gauss (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (l12Gauss A : ℝ → ℂ) =ᵐ[volume] gaussChirpFun A :=
  L12.coeFn_ofFun _ _ _

/-- Explicit Gaussian formula for `lctFun A (gaussChirpFun A) u`. -/
theorem lctFun_gaussChirpFun {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    (u : ℝ) : lctFun A (gaussChirpFun A) u = MeasureTheory.lctNormConst (paramB A) *
      lctChirp (paramD A / paramB A) u * ((Real.sqrt Real.pi : ℂ) *
        Complex.exp (-((Real.pi : ℂ) ^ 2) *
          ((u / (2 * Real.pi * paramB A) : ℝ) : ℂ) ^ 2)) := by
  rw [lctFun_eq_fourier hb]; congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfun : (fun t : ℝ ↦ lctChirp (paramA A / paramB A) t * gaussChirpFun A t) =
      fun t : ℝ ↦ Complex.exp (-↑Real.pi * ((Real.pi⁻¹ : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
    ext t; rw [gaussChirpFun_apply, ← mul_assoc, lctChirp_mul_neg, one_mul, Complex.ofReal_exp]
    congr 1; push_cast; field_simp [hpi]
  rw [hfun, congrFun (fourier_gaussian_pi (by simp [inv_pos.mpr Real.pi_pos]))
    (u / (2 * Real.pi * paramB A))]
  have hconst : 1 / ((Real.pi⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [Complex.ofReal_inv, one_div, Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne), inv_inv,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  have hexp : Complex.exp (-↑Real.pi / ((Real.pi⁻¹ : ℝ) : ℂ) *
      ((u / (2 * Real.pi * paramB A) : ℝ) : ℂ) ^ 2) =
      Complex.exp (-((Real.pi : ℂ) ^ 2) * ((u / (2 * Real.pi * paramB A) : ℝ) : ℂ) ^ 2) := by
    congr 1; push_cast; field_simp [hpi]
  rw [hconst, hexp]

/-- Everywhere non-vanishing of `lctFun A (l12Gauss A)`. -/
theorem lctFun_l12Gauss_ne_zero {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (u : ℝ) : lctFun A (l12Gauss A) u ≠ 0 := by
  rw [lctFun_congr_ae hb (coeFn_l12Gauss A) u, lctFun_gaussChirpFun hb u]
  exact mul_ne_zero (mul_ne_zero (lctNormConst_ne_zero hb) (lctChirp_ne_zero _ _))
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
      (Complex.exp_ne_zero _))

/-- Counterexample to line 91: for $a, b \neq 0$, `repairedExampleDeltaSeq A 0` is not
almost-everywhere equal to any real-valued function. -/
theorem literal_example_not_real_valued {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (ha : paramA A ≠ 0) (hb : paramB A ≠ 0) :
    ¬ ∃ r : ℝ → ℝ, (repairedExampleDeltaSeq A 0 : ℝ → ℂ) =ᵐ[volume] fun t ↦ (r t : ℂ) := by
  rintro ⟨r, hr⟩
  have hae : ∀ᵐ t ∂volume, (repairedExampleMap A 0 t).im = 0 := by
    filter_upwards [coeFn_repairedExampleDeltaSeq A 0, hr] with t h1 h2
    rw [← h1, h2, Complex.ofReal_im]
  let α : ℝ := -(paramA A / paramB A); have hα : α ≠ 0 := neg_ne_zero.mpr (div_ne_zero ha hb)
  let δ : ℝ := min 1 (Real.sqrt (Real.pi / |α|))
  have hδ : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos Real.pi_pos (abs_pos.mpr hα)))
  have hne : (ae (volume.restrict (Ioo 0 δ))).NeBot := ae_neBot.mpr (by
    rw [ne_eq, Measure.restrict_eq_zero, Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero,
      not_le]
    exact hδ)
  rcases ((ae_restrict_of_ae hae).and (ae_restrict_mem (s := Ioo 0 δ) measurableSet_Ioo)).exists
    with ⟨t, hzero, ht⟩
  have ht0_pos : 0 < t := ht.1
  have htent : repairedExampleTent 0 t = t := by
    simpa using repairedExampleTent_eq_left 0 ht0_pos.le
      (by simpa using ht.2.le.trans (min_le_left _ _))
  have him : (repairedExampleMap A 0 t).im = Real.sin (α * t ^ 2 / 2) * t := by
    rw [repairedExampleMap_apply, htent, lctChirp_apply,
      show (I / 2) * ((-(paramA A / paramB A) : ℝ) : ℂ) * (t : ℂ) ^ 2 =
        ((α * t ^ 2 / 2 : ℝ) : ℂ) * I by dsimp only [α]; push_cast; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.exp_ofReal_mul_I_im]
  rw [him, mul_eq_zero] at hzero
  rcases hzero with hsin | ht0
  · have hlt : t < Real.sqrt (Real.pi / |α|) := lt_of_lt_of_le ht.2 (min_le_right _ _)
    have hsq : t ^ 2 < Real.pi / |α| := (pow_lt_pow_left₀ hlt ht0_pos.le two_ne_zero).trans_eq
      (Real.sq_sqrt (div_nonneg Real.pi_pos.le (abs_nonneg _)))
    have hbound : |α| * t ^ 2 / 2 < Real.pi / 2 := by
      have hm := (mul_lt_mul_of_pos_left hsq (abs_pos.mpr hα)).trans_eq
        (mul_div_cancel₀ _ (abs_pos.mpr hα).ne')
      linarith
    have hsin_nz : Real.sin (|α| * t ^ 2 / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · rw [abs_of_neg hneg, neg_mul, neg_div, Real.sin_neg, neg_ne_zero] at hsin_nz
      exact hsin_nz hsin
    · rw [abs_of_pos hpos] at hsin_nz; exact hsin_nz hsin
  · linarith

/-! ### 3. Literal Example formula (lines 96–103) -/

/-- Literal piecewise sequence $\delta_n(t)$ from lines 99–101 of `main.tex`, defined for
$b \neq 0$ and $n \ge 1$. -/
def literalExampleFun (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (_hb : paramB A ≠ 0)
    (n : ℕ) (_hn : 1 ≤ n) (t : ℝ) : ℂ :=
  if 1 / (n : ℝ) ≤ t ∧ t ≤ 2 / (n : ℝ) then
    lctChirp (-(paramA A / paramB A)) t * (((n : ℝ) ^ 2 * (2 / (n : ℝ) - t) : ℝ) : ℂ)
  else if 0 ≤ t ∧ t ≤ 1 / (n : ℝ) then
    lctChirp (-(paramA A / paramB A)) t * (t : ℂ)
  else 0

/-- For $b \neq 0$ and $n \ge 2$, `literalExampleFun A hb n` is discontinuous at $t = 1/n$. -/
theorem literalExampleFun_discontinuous {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    ¬ Continuous (literalExampleFun A hb n (by omega)) := by
  intro hcont; have hn_pos : (0 : ℝ) < n := by positivity
  let x : ℕ → ℝ := fun k ↦ 1 / (n : ℝ) - 1 / ((k : ℝ) + 2 * n)
  have hx_tend : Tendsto x atTop (𝓝 (1 / (n : ℝ))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  have hx_norm : ∀ k : ℕ, ‖literalExampleFun A hb n (by omega) (x k)‖ = x k := fun k ↦ by
    have hx_lt : x k < 1 / (n : ℝ) := sub_lt_self _ (one_div_pos.mpr (by positivity))
    have hx_nn : 0 ≤ x k := sub_nonneg.mpr
      (one_div_le_one_div_of_le hn_pos (by linarith [show (0 : ℝ) ≤ k by positivity]))
    simp only [literalExampleFun, not_le_of_gt hx_lt, false_and, ↓reduceIte, hx_nn, hx_lt.le,
      and_self, norm_mul, norm_lctChirp, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx_nn]
  have hval_norm : ‖literalExampleFun A hb n (by omega) (1 / (n : ℝ))‖ = (n : ℝ) := by
    have h12 : 1 / (n : ℝ) ≤ 2 / (n : ℝ) := by gcongr; norm_num
    simp only [literalExampleFun, le_rfl, h12, and_self, ↓reduceIte, norm_mul, norm_lctChirp,
      one_mul]
    rw [show (n : ℝ) ^ 2 * (2 / (n : ℝ) - 1 / (n : ℝ)) = n by field_simp [hn_pos.ne']; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn_pos]
  have h1 : Tendsto (fun k ↦ ‖literalExampleFun A hb n (by omega) (x k)‖) atTop
      (𝓝 ‖literalExampleFun A hb n (by omega) (1 / (n : ℝ))‖) :=
    ((continuous_norm.comp hcont).continuousAt.tendsto).comp hx_tend
  simp_rw [hx_norm, hval_norm] at h1
  have heq : 1 / (n : ℝ) = n := tendsto_nhds_unique hx_tend h1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (n : ℝ) ^ 2 = 1 := by field_simp [hn_pos.ne'] at heq; linarith
  nlinarith

/-- For $b \neq 0$ and $n \ge 1$, the chirped integral of `literalExampleFun A hb n hn` equals
$1/(2n^2) + 1/2$. -/
theorem literalExampleFun_chirped_integral_eq {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∫ t : ℝ, lctChirp (paramA A / paramB A) t * literalExampleFun A hb n hn t =
      ((1 / (2 * (n : ℝ) ^ 2) + 1 / 2 : ℝ) : ℂ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h12 : 1 / (n : ℝ) ≤ 2 / (n : ℝ) := by gcongr; norm_num
  have hzero : ∀ t ∉ Ioc (0 : ℝ) (2 / (n : ℝ)),
      lctChirp (paramA A / paramB A) t * literalExampleFun A hb n hn t = 0 := fun t ht ↦ by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ht; dsimp only [literalExampleFun]
    split_ifs with h1 h2
    · exfalso; rcases ht with ht0 | ht2 <;> linarith [one_div_pos.mpr hn_pos]
    · rcases ht with ht0 | ht2
      · rw [le_antisymm ht0 h2.1, Complex.ofReal_zero, mul_zero, mul_zero]
      · exfalso; linarith
    · rw [mul_zero]
  let g : ℝ → ℂ := fun t ↦ lctChirp (paramA A / paramB A) t * literalExampleFun A hb n hn t
  have hae1 : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) (1 / (n : ℝ)) → g t = (t : ℂ) := by
    filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ t : ℝ ∂volume, t ≠ 1 / (n : ℝ))] with t hne ht
    rw [uIoc_of_le (one_div_pos.mpr hn_pos).le] at ht
    have hlt : t < 1 / (n : ℝ) := lt_of_le_of_ne ht.2 hne
    dsimp only [g, literalExampleFun]; split_ifs with h1 h2
    · exfalso; linarith [h1.1]
    · rw [← mul_assoc, lctChirp_mul_neg, one_mul]
    · exfalso; exact h2 ⟨ht.1.le, hlt.le⟩
  have hint1 : IntervalIntegrable g volume 0 (1 / (n : ℝ)) :=
    (Complex.continuous_ofReal.intervalIntegrable _ _).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae1.mono fun _ ht hmem ↦ (ht hmem).symm))
  have hae2 : ∀ᵐ t ∂volume, t ∈ Ι (1 / (n : ℝ)) (2 / (n : ℝ)) →
      g t = (((n : ℝ) ^ 2 * (2 / (n : ℝ) - t) : ℝ) : ℂ) := .of_forall fun t ht ↦ by
    rw [uIoc_of_le h12] at ht; dsimp only [g, literalExampleFun]; split_ifs with h1
    · rw [← mul_assoc, lctChirp_mul_neg, one_mul]
    · exfalso; exact h1 ⟨ht.1.le, ht.2⟩
    · exfalso; exact h1 ⟨ht.1.le, ht.2⟩
  have hint2 : IntervalIntegrable g volume (1 / (n : ℝ)) (2 / (n : ℝ)) :=
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable
      _ _).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae2.mono fun _ ht hmem ↦ (ht hmem).symm))
  have hsub : ∫ x in (1 / (n : ℝ))..(2 / (n : ℝ)), (2 / (n : ℝ) - x) =
      (2 / (n : ℝ)) * (2 / (n : ℝ) - 1 / (n : ℝ)) -
        ((2 / (n : ℝ)) ^ 2 - (1 / (n : ℝ)) ^ 2) / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id, smul_eq_mul, mul_comm]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ)),
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, integral_id,
    intervalIntegral.integral_const_mul, hsub, ← Complex.ofReal_add]
  congr 1; field_simp [hn_pos.ne']; ring

/-- For $b \neq 0$ and $n \ge 1$, the chirped integral of `literalExampleFun A hb n hn` over
$(-\infty, 0]$ vanishes. -/
theorem literalExampleFun_chirped_integral_zero {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in Iic (0 : ℝ), lctChirp (paramA A / paramB A) t * literalExampleFun A hb n hn t = 0 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  rw [mem_Iic] at ht
  dsimp only [literalExampleFun]
  split_ifs with h1 h2
  · exfalso; linarith [one_div_pos.mpr hn_pos]
  · have ht0 : t = 0 := le_antisymm ht h2.1
    simp [ht0]
  · simp

/-- For $b \neq 0$ and every $n \ge 2$, the literal sequence fails the unit chirped integral
condition. -/
theorem literalExampleFun_chirped_integral_ne_one {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    ∫ t : ℝ, lctChirp (paramA A / paramB A) t * literalExampleFun A hb n (by omega) t ≠ 1 := by
  rw [literalExampleFun_chirped_integral_eq hb (by omega)]
  intro h; have hr := Complex.ofReal_injective h
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : 1 / (2 * (n : ℝ) ^ 2) + 1 / 2 ≤ 1 / 8 + 1 / 2 := by gcongr; nlinarith
  linarith

/-! ### 4. Normalization helper disproofs -/

/-- For every $b \neq 0$, the LCT normalization constant $\sqrt{1/(2\pi i b)}$ is never $1$. -/
theorem lctNormConst_ne_one {b : ℝ} (hb : b ≠ 0) : MeasureTheory.lctNormConst b ≠ 1 := by
  intro h1
  have hconv : lctConvConst b = 1 := by
    have hmul := lctNormConst_mul_lctConvConst hb; rwa [h1, one_mul] at hmul
  have hsq : lctConvConst b ^ 2 = 2 * (Real.pi : ℂ) * I * (b : ℂ) := by
    rw [lctConvConst_def, sq, ← Complex.cpow_add _ _ (mul_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hb))]; norm_num
  rw [hconv, one_pow] at hsq
  have hre := congr_arg Complex.re hsq
  rw [show 2 * (Real.pi : ℂ) * I * (b : ℂ) = ((2 * Real.pi * b : ℝ) : ℂ) * I by push_cast; ring,
    Complex.one_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero] at hre
  exact one_ne_zero hre

/-- Value of the LCT of a delta-sequence term at the origin: $\mathcal{L}_A(\delta_n)(0) =
\sqrt{1/(2\pi i b)}$. -/
theorem lctFun_deltaSeq_zero {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    {δ : ℕ → L12} (hδ : IsDeltaSeq A δ) (n : ℕ) :
    lctFun A (δ n) 0 = MeasureTheory.lctNormConst (paramB A) := by
  rw [lctFun_eq_factored_integral hb]
  simp only [lctChirp_zero_right, mul_one, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, one_mul, hδ.integral_chirp_eq_one n]

end Papers.arxiv_1710_04864

end
