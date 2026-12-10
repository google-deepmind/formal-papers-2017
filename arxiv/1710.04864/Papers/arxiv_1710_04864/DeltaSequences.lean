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

public import PaperLib.Analysis.HarmonicAnalysis.BoehmianSpace
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Fourier.Convolution
public import Papers.arxiv_1710_04864.L12Space
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Delta Sequences and Approximate-Identity Convergence for the LCT

This module formalizes the delta-sequence family $\bigtriangledown$ (Section 2, lines 91–109) and
Lemma 3.4 (lines 132–134) of S. K. Panchal and Pravinkumar V. Dole,
*"Linear Canonical Transform On Boehmian Space"* (`arXiv:1710.04864v1`).

## Main declarations

- `Papers.arxiv_1710_04864.HasCompactContinuousRep`, `L12.ofCompactContinuous`: continuous
  compactly supported functions in $C_c(\mathbb{R}, \mathbb{C})$ embedded into `L12`.
- `Papers.arxiv_1710_04864.IsDeltaSeq`, `deltaSeqSet`: repaired delta-sequence class
  $\bigtriangledown$ of complex-valued continuous compactly supported functions in
  $\mathcal{L}^{1,2}(\mathbb{R})$ with unit chirped integral, uniform $L^1$ bound, and shrinking
  $L^1$ tails (lines 91–95).
- `Papers.arxiv_1710_04864.IsDeltaSeq.lctConv`: Lemma 2.3 (lines 104–106), closure of
  $\bigtriangledown$ under $*^A$.
- `Papers.arxiv_1710_04864.smoothDeltaSeq`: smooth `ContDiffBump`-based delta sequence in
  $\bigtriangledown$, needed for covariant-derivative Boehmians.
- `Papers.arxiv_1710_04864.repairedExampleDeltaSeq`: repaired tent delta sequence from the
  Example (lines 96–103) using slope $(n+1)^2$ on $[0, 1/(n+1)]$ and $[1/(n+1), 2/(n+1)]$.
- `Papers.arxiv_1710_04864.tendstoUniformlyOn_lctChi_mul_lctFun_deltaSeq`: repaired Lemma 3.4
  (lines 132–134), uniform convergence on compact sets of
  $\chi_A \cdot \mathcal{L}_A(\delta_n)$ to $1$.
- `Papers.arxiv_1710_04864.tendsto_lctConv_deltaSeq`, `tendsto_lctConvLpTwo_deltaSeq`,
  `lctConv_deltaSeq_cancel`, `lctConvLpTwo_deltaSeq_cancel`: Lemma 2.4 (lines 107–109),
  $L^2$-approximation $f *^A \delta_n \to f$ on $\mathcal{L}^{1,2}(\mathbb{R})$ and
  $L^2(\mathbb{R})$, plus sequence cancellation for Boehmian spaces.
-/

public section

noncomputable section

namespace Papers.arxiv_1710_04864

open MeasureTheory Complex Filter Set Topology ContinuousLinearMap
open scoped Real ENNReal FourierTransform Convolution Matrix.SpecialLinearGroup

/-! ### Compactly supported continuous representatives in `L12` -/

/-- Predicate asserting that `f : L12` has an almost-everywhere continuous compactly supported
representative in $C_c(\mathbb{R}, \mathbb{C})$. -/
def HasCompactContinuousRep (f : L12) : Prop :=
  ∃ φ : CompactlySupportedContinuousMap ℝ ℂ, (f : ℝ → ℂ) =ᵐ[volume] φ

@[simp]
theorem hasCompactContinuousRep_iff {f : L12} :
    HasCompactContinuousRep f ↔
      ∃ φ : CompactlySupportedContinuousMap ℝ ℂ, (f : ℝ → ℂ) =ᵐ[volume] φ :=
  Iff.rfl

theorem HasCompactContinuousRep.exists_cc {f : L12} (hf : HasCompactContinuousRep f) :
    ∃ φ : CompactlySupportedContinuousMap ℝ ℂ, (f : ℝ → ℂ) =ᵐ[volume] φ :=
  hf

/-- Embed a compactly supported continuous map `φ : C_c(ℝ, ℂ)` into `L12`. -/
def L12.ofCompactContinuous (φ : CompactlySupportedContinuousMap ℝ ℂ) : L12 :=
  L12.ofFun φ (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)

theorem L12.coeFn_ofCompactContinuous (φ : CompactlySupportedContinuousMap ℝ ℂ) :
    (L12.ofCompactContinuous φ : ℝ → ℂ) =ᵐ[volume] φ :=
  L12.coeFn_ofFun _ _ _

theorem hasCompactContinuousRep_ofCompactContinuous
    (φ : CompactlySupportedContinuousMap ℝ ℂ) :
    HasCompactContinuousRep (L12.ofCompactContinuous φ) :=
  ⟨φ, L12.coeFn_ofCompactContinuous φ⟩

private theorem lctConvFun_cc_mem_cc (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (φ ψ : CompactlySupportedContinuousMap ℝ ℂ) :
    ∃ χ : CompactlySupportedContinuousMap ℝ ℂ, lctConvFun A φ ψ = χ := by
  let α : ℝ := paramA A / paramB A
  let cφ : ℝ → ℂ := fun t ↦ lctChirp α t * φ t
  let cψ : ℝ → ℂ := fun t ↦ lctChirp α t * ψ t
  have hcφ_cont : Continuous cφ := (continuous_lctChirp α).mul φ.continuous
  have hcψ_cont : Continuous cψ := (continuous_lctChirp α).mul ψ.continuous
  have hcφ_supp : HasCompactSupport cφ := φ.hasCompactSupport.mul_left
  have hcψ_supp : HasCompactSupport cψ := ψ.hasCompactSupport.mul_left
  have hconv_cont : Continuous (cφ ⋆[mul ℂ ℂ, volume] cψ) :=
    hcφ_supp.continuous_convolution_left (mul ℂ ℂ) hcφ_cont hcψ_cont.locallyIntegrable
  have hconv_supp : HasCompactSupport (cφ ⋆[mul ℂ ℂ, volume] cψ) :=
    hcφ_supp.convolution (mul ℂ ℂ) hcψ_supp
  have htot_cont : Continuous (lctConvFun A φ ψ) := by
    rw [show lctConvFun A φ ψ = fun t ↦ lctChirp (-α) t * (cφ ⋆[mul ℂ ℂ, volume] cψ) t from
      funext (lctConvFun_eq_chirp_convolution A φ ψ)]
    exact (continuous_lctChirp (-α)).mul hconv_cont
  have htot_supp : HasCompactSupport (lctConvFun A φ ψ) := by
    rw [show lctConvFun A φ ψ = fun t ↦ lctChirp (-α) t * (cφ ⋆[mul ℂ ℂ, volume] cψ) t from
      funext (lctConvFun_eq_chirp_convolution A φ ψ)]
    exact hconv_supp.mul_left
  exact ⟨⟨⟨lctConvFun A φ ψ, htot_cont⟩, htot_supp⟩, rfl⟩

/-- Chirp convolution `*ᵀ` preserves compactly supported continuous representability. -/
theorem HasCompactContinuousRep.lctConv {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {f g : L12}
    (hf : HasCompactContinuousRep f) (hg : HasCompactContinuousRep g) :
    HasCompactContinuousRep (L12.lctConv A f g) := by
  rcases hf with ⟨φ, hφ⟩
  rcases hg with ⟨ψ, hψ⟩
  obtain ⟨χ, hχ⟩ := lctConvFun_cc_mem_cc A φ ψ
  refine ⟨χ, ?_⟩
  refine (L12.coeFn_lctConv A f g).trans ?_
  rw [lctConvFun_congr_ae A hφ hψ, hχ]

/-! ### Repaired delta sequences $\bigtriangledown$ and Lemma 2.3 (lines 91–95, 104–106) -/

/-- Repaired family of delta sequences $\bigtriangledown$ (lines 91–95): complex-valued continuous
compactly supported functions in $\mathcal{L}^{1,2}(\mathbb{R})$ satisfying:
(i) $\int_{\mathbb{R}} e^{\frac{ia}{2b} t^2}\delta_n(t)\,dt = 1$,
(ii) uniform $L^1$ boundedness
$\exists M,\, \forall n,\, \int_{\mathbb{R}} |\delta_n(t)|\,dt \le M$,
(iii) $\lim_{n\to\infty} \int_{|t| > \epsilon} |\delta_n(t)|\,dt = 0$ for each $\epsilon > 0$. -/
structure IsDeltaSeq (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (δ : ℕ → L12) : Prop where
  /-- Each $\delta_n$ admits a continuous compactly supported representative. -/
  continuous_compact : ∀ n : ℕ, HasCompactContinuousRep (δ n)
  /-- Chirp-weighted unit integral $\int e^{\frac{ia}{2b}t^2} \delta_n(t)\,dt = 1$. -/
  integral_chirp_eq_one : ∀ n : ℕ,
    ∫ t : ℝ, lctChirp (paramA A / paramB A) t * δ n t = 1
  /-- Uniform $L^1$ bound (required for Lemma 2.3, Lemma 2.4, Lemma 3.4, and Lemma 3.7). -/
  l1_bounded : ∃ M : ℝ, ∀ n : ℕ, ∫ t : ℝ, ‖δ n t‖ ≤ M
  /-- $L^1$ tails outside $(-\epsilon, \epsilon)$ vanish as $n \to \infty$. -/
  tail_tendsto_zero : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ ↦ ∫ t in {t : ℝ | ε < |t|}, ‖δ n t‖) atTop (𝓝 0)

/-- The set $\bigtriangledown$ of repaired delta sequences for parameter
$A \in \mathrm{SL}(2, \mathbb{R})$. -/
def deltaSeqSet (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Set (ℕ → L12) :=
  {δ | IsDeltaSeq A δ}

@[simp]
theorem mem_deltaSeqSet_iff {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {δ : ℕ → L12} :
    δ ∈ deltaSeqSet A ↔ IsDeltaSeq A δ := Iff.rfl

theorem IsDeltaSeq.exists_nonneg_l1_bound {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {δ : ℕ → L12} (hδ : IsDeltaSeq A δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, ∫ t : ℝ, ‖δ n t‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hδ.l1_bounded
  exact ⟨max M₀ 1, le_max_right _ _, fun n ↦ (hM₀ n).trans (le_max_left _ _)⟩

private theorem lctConv_integral_chirp_eq_one (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {φ ψ : L12}
    (hφ : ∫ t : ℝ, lctChirp (paramA A / paramB A) t * φ t = 1)
    (hψ : ∫ t : ℝ, lctChirp (paramA A / paramB A) t * ψ t = 1) :
    ∫ t : ℝ, lctChirp (paramA A / paramB A) t * L12.lctConv A φ ψ t = 1 := by
  have hconv_ae : (fun t ↦ lctChirp (paramA A / paramB A) t * L12.lctConv A φ ψ t) =ᵐ[volume]
      ((fun x ↦ lctChirp (paramA A / paramB A) x * φ x) ⋆[mul ℂ ℂ, volume]
        (fun x ↦ lctChirp (paramA A / paramB A) x * ψ x)) := by
    filter_upwards [L12.coeFn_lctConv A φ ψ] with t ht
    rw [ht, chirp_mul_lctConvFun]
  rw [integral_congr_ae hconv_ae,
    integral_convolution (mul ℂ ℂ) (integrable_chirp_mul _ φ.integrable)
      (integrable_chirp_mul _ ψ.integrable)]
  simp only [paramA_apply, paramB_apply] at hφ hψ ⊢
  simp [hφ, hψ]

private theorem setIntegral_tail_lctConv_le (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {φ ψ : L12} (hφ_cc : HasCompactContinuousRep φ) (hψ_cc : HasCompactContinuousRep ψ)
    {ε : ℝ} (_hε : 0 < ε) :
    ∫ t in {t : ℝ | ε < |t|}, ‖L12.lctConv A φ ψ t‖ ≤
      (∫ τ : ℝ, ‖ψ τ‖) * (∫ τ in {τ : ℝ | ε / 2 < |τ|}, ‖φ τ‖) +
      (∫ τ : ℝ, ‖φ τ‖) * (∫ s in {s : ℝ | ε / 2 < |s|}, ‖ψ s‖) := by
  rcases hφ_cc with ⟨φ₀, hφ₀⟩
  rcases hψ_cc with ⟨ψ₀, hψ₀⟩
  let S : Set ℝ := {t : ℝ | ε < |t|}
  let H : Set ℝ := {t : ℝ | ε / 2 < |t|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hH : MeasurableSet H := measurableSet_lt measurable_const continuous_abs.measurable
  have hconv_int : Integrable (fun t ↦ ‖L12.lctConv A φ ψ t‖) volume :=
    (L12.lctConv A φ ψ).integrable.norm
  have hφ_int : Integrable (fun t ↦ ‖(φ₀ : ℝ → ℂ) t‖) volume :=
    (φ.integrable.congr hφ₀).norm
  have hψ_int : Integrable (fun t ↦ ‖(ψ₀ : ℝ → ℂ) t‖) volume :=
    (ψ.integrable.congr hψ₀).norm
  have hconv_eq_cc : (L12.lctConv A φ ψ : ℝ → ℂ) =ᵐ[volume] lctConvFun A φ₀ ψ₀ :=
    (L12.coeFn_lctConv A φ ψ).trans (.of_forall fun t ↦ by
      rw [lctConvFun_congr_ae A hφ₀ hψ₀])
  have hLHS_enn : ENNReal.ofReal (∫ t in S, ‖L12.lctConv A φ ψ t‖) =
      ∫⁻ t in S, ‖lctConvFun A φ₀ ψ₀ t‖ₑ ∂volume := by
    rw [ofReal_integral_eq_lintegral_ofReal hconv_int.integrableOn
      (.of_forall fun _ ↦ norm_nonneg _)]
    refine lintegral_congr_ae (ae_restrict_of_ae (hconv_eq_cc.mono fun t ht ↦ ?_))
    dsimp only
    rw [ht, ofReal_norm]
  have hconv_le_enn : ∀ t : ℝ,
      ‖lctConvFun A φ₀ ψ₀ t‖ₑ ≤ ∫⁻ τ : ℝ, ‖φ₀ τ‖ₑ * ‖ψ₀ (t - τ)‖ₑ ∂volume := fun t ↦ by
    rw [lctConvFun_apply]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    refine lintegral_congr fun τ ↦ ?_
    rw [eNorm_mul, eNorm_mul, ← ofReal_norm (lctWeight A t τ), norm_lctWeight,
      ENNReal.ofReal_one, mul_one]
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun t τ : ℝ ↦ S.indicator (fun t ↦ ‖φ₀ τ‖ₑ * ‖ψ₀ (t - τ)‖ₑ) t)
      (volume.prod volume) := by
    have hmeas_fn : Measurable (fun p : ℝ × ℝ ↦ ‖φ₀ p.2‖ₑ * ‖ψ₀ (p.1 - p.2)‖ₑ) :=
      (φ₀.continuous.eNorm.comp continuous_snd).measurable.mul
        (ψ₀.continuous.eNorm.comp (continuous_fst.sub continuous_snd)).measurable
    have hmeas : Measurable (fun p : ℝ × ℝ ↦
        S.indicator (fun t ↦ ‖φ₀ p.2‖ₑ * ‖ψ₀ (t - p.2)‖ₑ) p.1) := by
      rw [show (fun p : ℝ × ℝ ↦ S.indicator (fun t ↦ ‖φ₀ p.2‖ₑ * ‖ψ₀ (t - p.2)‖ₑ) p.1) =
          (Prod.fst ⁻¹' S).indicator (fun p : ℝ × ℝ ↦ ‖φ₀ p.2‖ₑ * ‖ψ₀ (p.1 - p.2)‖ₑ) by
        ext ⟨t, τ⟩; simp [Set.indicator]]
      exact hmeas_fn.indicator (hS.preimage measurable_fst)
    exact hmeas.aemeasurable
  have hswap : ∫⁻ t in S, (∫⁻ τ : ℝ, ‖φ₀ τ‖ₑ * ‖ψ₀ (t - τ)‖ₑ) ∂volume =
      ∫⁻ τ : ℝ, ‖φ₀ τ‖ₑ * (∫⁻ t in S, ‖ψ₀ (t - τ)‖ₑ ∂volume) ∂volume := by
    rw [← lintegral_indicator hS]
    calc
      ∫⁻ t : ℝ, S.indicator (fun t ↦ ∫⁻ τ : ℝ, ‖φ₀ τ‖ₑ * ‖ψ₀ (t - τ)‖ₑ) t ∂volume
        = ∫⁻ t : ℝ, ∫⁻ τ : ℝ, S.indicator (fun t ↦ ‖φ₀ τ‖ₑ * ‖ψ₀ (t - τ)‖ₑ) t ∂volume := by
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : t ∈ S <;> simp [ht]
      _ = ∫⁻ τ : ℝ, ∫⁻ t : ℝ, S.indicator (fun t ↦ ‖φ₀ τ‖ₑ * ‖ψ₀ (t - τ)‖ₑ) t ∂volume :=
          lintegral_lintegral_swap hmeas_prod
      _ = ∫⁻ τ : ℝ, ‖φ₀ τ‖ₑ * (∫⁻ t in S, ‖ψ₀ (t - τ)‖ₑ ∂volume) ∂volume := by
          refine lintegral_congr fun τ ↦ ?_
          have hmeas_ψ : Measurable (fun t : ℝ ↦ ‖ψ₀ (t - τ)‖ₑ) :=
            (ψ₀.continuous.eNorm.comp (continuous_id.sub continuous_const)).measurable
          rw [← lintegral_const_mul ‖φ₀ τ‖ₑ hmeas_ψ, ← lintegral_indicator hS]
  have hmeas_φ : Measurable (fun τ : ℝ ↦ ‖φ₀ τ‖ₑ) := φ₀.continuous.eNorm.measurable
  have hsplit : ∫⁻ τ : ℝ, ‖φ₀ τ‖ₑ * (∫⁻ t in S, ‖ψ₀ (t - τ)‖ₑ ∂volume) ∂volume ≤
      (∫⁻ s : ℝ, ‖ψ₀ s‖ₑ) * (∫⁻ τ in H, ‖φ₀ τ‖ₑ) +
      (∫⁻ τ : ℝ, ‖φ₀ τ‖ₑ) * (∫⁻ s in H, ‖ψ₀ s‖ₑ) := by
    rw [← lintegral_add_compl (fun τ : ℝ ↦ ‖φ₀ τ‖ₑ * (∫⁻ t in S, ‖ψ₀ (t - τ)‖ₑ ∂volume)) hH]
    refine add_le_add ?_ ?_
    · calc
        ∫⁻ τ in H, ‖φ₀ τ‖ₑ * (∫⁻ t in S, ‖ψ₀ (t - τ)‖ₑ ∂volume) ∂volume
          ≤ ∫⁻ τ in H, ‖φ₀ τ‖ₑ * (∫⁻ s : ℝ, ‖ψ₀ s‖ₑ ∂volume) ∂volume := by
            refine lintegral_mono fun τ ↦ mul_le_mul_of_nonneg_left ?_ zero_le
            calc
              ∫⁻ t in S, ‖ψ₀ (t - τ)‖ₑ ∂volume ≤ ∫⁻ t : ℝ, ‖ψ₀ (t - τ)‖ₑ ∂volume :=
                setLIntegral_le_lintegral _ _
              _ = ∫⁻ s : ℝ, ‖ψ₀ s‖ₑ ∂volume := by
                simp_rw [sub_eq_add_neg]
                exact lintegral_add_right_eq_self (fun s : ℝ ↦ ‖ψ₀ s‖ₑ) (-τ)
        _ = (∫⁻ s : ℝ, ‖ψ₀ s‖ₑ ∂volume) * (∫⁻ τ in H, ‖φ₀ τ‖ₑ ∂volume) := by
            rw [lintegral_mul_const _ hmeas_φ, mul_comm]
    · calc
        ∫⁻ τ in Hᶜ, ‖φ₀ τ‖ₑ * (∫⁻ t in S, ‖ψ₀ (t - τ)‖ₑ ∂volume) ∂volume
          ≤ ∫⁻ τ in Hᶜ, ‖φ₀ τ‖ₑ * (∫⁻ s in H, ‖ψ₀ s‖ₑ ∂volume) ∂volume := by
            refine setLIntegral_mono' hH.compl fun τ hτ ↦ mul_le_mul_of_nonneg_left ?_ zero_le
            have hτ_le : |τ| ≤ ε / 2 := by simpa [H] using hτ
            rw [← lintegral_indicator hS, ← lintegral_indicator hH]
            calc
              ∫⁻ t : ℝ, S.indicator (fun t ↦ ‖ψ₀ (t - τ)‖ₑ) t ∂volume
                ≤ ∫⁻ t : ℝ, H.indicator (fun s ↦ ‖ψ₀ s‖ₑ) (t - τ) ∂volume := by
                  refine lintegral_mono fun t ↦ ?_
                  by_cases ht : t ∈ S
                  · have ht_gt : ε < |t| := ht
                    have hsub : ε / 2 < |t - τ| := by
                      have htri := abs_sub_abs_le_abs_sub t τ
                      linarith
                    simp [ht, show t - τ ∈ H from hsub]
                  · simp [ht]
              _ = ∫⁻ s : ℝ, H.indicator (fun s ↦ ‖ψ₀ s‖ₑ) s ∂volume := by
                  simp_rw [sub_eq_add_neg]
                  exact lintegral_add_right_eq_self (H.indicator fun s : ℝ ↦ ‖ψ₀ s‖ₑ) (-τ)
        _ ≤ ∫⁻ τ : ℝ, ‖φ₀ τ‖ₑ * (∫⁻ s in H, ‖ψ₀ s‖ₑ ∂volume) ∂volume :=
            setLIntegral_le_lintegral _ _
        _ = (∫⁻ τ : ℝ, ‖φ₀ τ‖ₑ ∂volume) * (∫⁻ s in H, ‖ψ₀ s‖ₑ ∂volume) :=
            lintegral_mul_const _ hmeas_φ
  have hRHS_enn : ENNReal.ofReal
      ((∫ τ : ℝ, ‖ψ τ‖) * (∫ τ in H, ‖φ τ‖) +
        (∫ τ : ℝ, ‖φ τ‖) * (∫ s in H, ‖ψ s‖)) =
      (∫⁻ s : ℝ, ‖ψ₀ s‖ₑ) * (∫⁻ τ in H, ‖φ₀ τ‖ₑ) +
      (∫⁻ τ : ℝ, ‖φ₀ τ‖ₑ) * (∫⁻ s in H, ‖ψ₀ s‖ₑ) := by
    have hψ_full : ENNReal.ofReal (∫ τ : ℝ, ‖ψ τ‖) = ∫⁻ s : ℝ, ‖ψ₀ s‖ₑ ∂volume := by
      simp_rw [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal hψ_int (.of_forall fun _ ↦ norm_nonneg _)]
      congr 1
      exact integral_congr_ae (hψ₀.symm.mono fun t ht ↦ by dsimp only; rw [ht])
    have hφ_full : ENNReal.ofReal (∫ τ : ℝ, ‖φ τ‖) = ∫⁻ τ : ℝ, ‖φ₀ τ‖ₑ ∂volume := by
      simp_rw [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal hφ_int (.of_forall fun _ ↦ norm_nonneg _)]
      congr 1
      exact integral_congr_ae (hφ₀.symm.mono fun t ht ↦ by dsimp only; rw [ht])
    have hφ_H : ENNReal.ofReal (∫ τ in H, ‖φ τ‖) = ∫⁻ τ in H, ‖φ₀ τ‖ₑ ∂volume := by
      simp_rw [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal hφ_int.integrableOn
        (.of_forall fun _ ↦ norm_nonneg _)]
      congr 1
      exact setIntegral_congr_ae hH (hφ₀.symm.mono fun t ht _ ↦ by rw [ht])
    have hψ_H : ENNReal.ofReal (∫ s in H, ‖ψ s‖) = ∫⁻ s in H, ‖ψ₀ s‖ₑ ∂volume := by
      simp_rw [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal hψ_int.integrableOn
        (.of_forall fun _ ↦ norm_nonneg _)]
      congr 1
      exact setIntegral_congr_ae hH (hψ₀.symm.mono fun t ht _ ↦ by rw [ht])
    have h1 : 0 ≤ (∫ τ : ℝ, ‖ψ τ‖) * (∫ τ in H, ‖φ τ‖) :=
      mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
        (setIntegral_nonneg hH fun _ _ ↦ norm_nonneg _)
    have h2 : 0 ≤ (∫ τ : ℝ, ‖φ τ‖) * (∫ s in H, ‖ψ s‖) :=
      mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
        (setIntegral_nonneg hH fun _ _ ↦ norm_nonneg _)
    rw [ENNReal.ofReal_add h1 h2, ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _), hψ_full, hφ_H, hφ_full, hψ_H]
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
      (setIntegral_nonneg hH fun _ _ ↦ norm_nonneg _))
    (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
      (setIntegral_nonneg hH fun _ _ ↦ norm_nonneg _))),
    hLHS_enn, hRHS_enn]
  exact (lintegral_mono fun t ↦ hconv_le_enn t).trans (hswap.trans_le hsplit)

/-- Lemma 2.3 (`\label{lemma2.3}`, lines 104–106): if $\{\varphi_n\}, \{\psi_n\} \in
\bigtriangledown$, then $\{\varphi_n *^A \psi_n\} \in \bigtriangledown$. -/
theorem IsDeltaSeq.lctConv {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {φ ψ : ℕ → L12}
    (hφ : IsDeltaSeq A φ) (hψ : IsDeltaSeq A ψ) :
    IsDeltaSeq A (fun n ↦ L12.lctConv A (φ n) (ψ n)) where
  continuous_compact n := (hφ.continuous_compact n).lctConv (hψ.continuous_compact n)
  integral_chirp_eq_one n :=
    lctConv_integral_chirp_eq_one A (hφ.integral_chirp_eq_one n) (hψ.integral_chirp_eq_one n)
  l1_bounded := by
    obtain ⟨M₁, hM₁_one, hM₁⟩ := hφ.exists_nonneg_l1_bound
    obtain ⟨M₂, hM₂_one, hM₂⟩ := hψ.exists_nonneg_l1_bound
    refine ⟨M₁ * M₂, fun n ↦ ?_⟩
    have hle : eLpNorm (L12.lctConv A (φ n) (ψ n) : ℝ → ℂ) 1 volume ≤
        eLpNorm (φ n : ℝ → ℂ) 1 volume * eLpNorm (ψ n : ℝ → ℂ) 1 volume := by
      calc
        eLpNorm (L12.lctConv A (φ n) (ψ n) : ℝ → ℂ) 1 volume
          = eLpNorm (lctConvFun A (φ n) (ψ n)) 1 volume :=
            eLpNorm_congr_ae (L12.coeFn_lctConv A (φ n) (ψ n))
        _ ≤ eLpNorm (φ n : ℝ → ℂ) 1 volume * eLpNorm (ψ n : ℝ → ℂ) 1 volume :=
            eLpNorm_lctConvFun_le A (φ n).integrable.aestronglyMeasurable
              (ψ n).integrable.aestronglyMeasurable le_rfl
    have hnorm := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (φ n).memLp_one.eLpNorm_lt_top.ne (ψ n).memLp_one.eLpNorm_lt_top.ne) hle
    rw [ENNReal.toReal_mul] at hnorm
    have hto : ∀ f : L12, (eLpNorm (f : ℝ → ℂ) 1 volume).toReal = ∫ t : ℝ, ‖f t‖ := fun f ↦ by
      rw [← f.norm_toLpOne_eq_integral, Lp.norm_def, eLpNorm_congr_ae f.coeFn_toLpOne]
    rw [hto, hto, hto] at hnorm
    exact hnorm.trans (mul_le_mul (hM₁ n) (hM₂ n) (integral_nonneg fun _ ↦ norm_nonneg _)
      (by linarith))
  tail_tendsto_zero ε hε := by
    obtain ⟨M₁, hM₁_one, hM₁⟩ := hφ.exists_nonneg_l1_bound
    obtain ⟨M₂, hM₂_one, hM₂⟩ := hψ.exists_nonneg_l1_bound
    have hhalf : 0 < ε / 2 := half_pos hε
    have hlim₁ : Tendsto (fun n ↦ M₂ * ∫ τ in {τ : ℝ | ε / 2 < |τ|}, ‖φ n τ‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hφ.tail_tendsto_zero (ε / 2) hhalf).const_mul M₂
    have hlim₂ : Tendsto (fun n ↦ M₁ * ∫ s in {s : ℝ | ε / 2 < |s|}, ‖ψ n s‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hψ.tail_tendsto_zero (ε / 2) hhalf).const_mul M₁
    have hlim_sum : Tendsto (fun n ↦
        M₂ * (∫ τ in {τ : ℝ | ε / 2 < |τ|}, ‖φ n τ‖) +
        M₁ * (∫ s in {s : ℝ | ε / 2 < |s|}, ‖ψ n s‖)) atTop (𝓝 0) := by
      simpa only [add_zero] using hlim₁.add hlim₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_sum (fun n ↦ ?_)
      (fun n ↦ ?_)
    · exact setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
        fun _ _ ↦ norm_nonneg _
    · refine (setIntegral_tail_lctConv_le A (hφ.continuous_compact n) (hψ.continuous_compact n)
        hε).trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_right (hM₂ n)
          (setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
            fun _ _ ↦ norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right (hM₁ n)
          (setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
            fun _ _ ↦ norm_nonneg _)

/-! ### Smooth `ContDiffBump` delta sequence and repaired tent Example (lines 96–103) -/

/-- Smooth real normed bump function $\rho_n \in C_c^\infty(\mathbb{R})$ supported in
$[-1/(n+1), 1/(n+1)]$ with $\rho_n \ge 0$ and $\int \rho_n = 1$. -/
def smoothDeltaBump (n : ℕ) (t : ℝ) : ℝ :=
  (ContDiffBump.shrinking (c := (0 : ℝ)) (one_pos : (0 : ℝ) < 1) n).normed volume t

theorem smoothDeltaBump_nonneg (n : ℕ) (t : ℝ) : 0 ≤ smoothDeltaBump n t :=
  (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n).nonneg_normed t

theorem smoothDeltaBump_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (smoothDeltaBump n) :=
  (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n).contDiff_normed

theorem smoothDeltaBump_integral (n : ℕ) : ∫ t : ℝ, smoothDeltaBump n t = 1 :=
  (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n).integral_normed

theorem smoothDeltaBump_hasCompactSupport (n : ℕ) : HasCompactSupport (smoothDeltaBump n) :=
  (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n).hasCompactSupport_normed

theorem smoothDeltaBump_eq_zero_of_lt (n : ℕ) {t : ℝ} (ht : 1 / ((n : ℝ) + 1) < |t|) :
    smoothDeltaBump n t = 0 := by
  by_contra hne
  have hmem : t ∈ Function.support (smoothDeltaBump n) := hne
  unfold smoothDeltaBump at hmem
  rw [(ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n).support_normed_eq,
    Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
    ContDiffBump.rOut_shrinking] at hmem
  linarith

/-- Smooth compactly supported representative of the $n$-th `ContDiffBump` delta function:
$\delta_n(t) = e^{-\frac{ia}{2b} t^2} \rho_n(t)$. -/
def smoothDeltaMap (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) :
    CompactlySupportedContinuousMap ℝ ℂ where
  toFun t := lctChirp (-(paramA A / paramB A)) t * (smoothDeltaBump n t : ℂ)
  continuous_toFun :=
    (continuous_lctChirp _).mul
      (Complex.continuous_ofReal.comp (smoothDeltaBump_contDiff n).continuous)
  hasCompactSupport' := by
    refine ((smoothDeltaBump_hasCompactSupport n).comp_left Complex.ofReal_zero).mul_left

@[simp]
theorem smoothDeltaMap_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) (t : ℝ) :
    smoothDeltaMap A n t = lctChirp (-(paramA A / paramB A)) t * (smoothDeltaBump n t : ℂ) := by
  rfl

theorem smoothDeltaMap_contDiff (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ smoothDeltaMap A n t) := by
  have hchirp : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ lctChirp (-(paramA A / paramB A)) t) := by
    have hfun : (fun t : ℝ ↦ lctChirp (-(paramA A / paramB A)) t) =
        fun t : ℝ ↦ Complex.exp ((I / 2) * ((-(paramA A / paramB A) : ℝ) : ℂ) * (t : ℂ) ^ 2) :=
      funext (lctChirp_def _)
    rw [hfun]
    exact Complex.contDiff_exp.comp
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2)))
  exact hchirp.mul (Complex.ofRealCLM.contDiff.comp (smoothDeltaBump_contDiff n))

/-- Smooth bump delta sequence `smoothDeltaSeq A` in `L12`. -/
def smoothDeltaSeq (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) : L12 :=
  L12.ofCompactContinuous (smoothDeltaMap A n)

theorem coeFn_smoothDeltaSeq (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) :
    (smoothDeltaSeq A n : ℝ → ℂ) =ᵐ[volume] smoothDeltaMap A n :=
  L12.coeFn_ofCompactContinuous (smoothDeltaMap A n)

theorem smoothDeltaSeq_mem_deltaSeqSet (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    smoothDeltaSeq A ∈ deltaSeqSet A where
  continuous_compact n := hasCompactContinuousRep_ofCompactContinuous (smoothDeltaMap A n)
  integral_chirp_eq_one n := by
    have hae : (fun t : ℝ ↦ lctChirp (paramA A / paramB A) t * smoothDeltaSeq A n t) =ᵐ[volume]
        fun t : ℝ ↦ (smoothDeltaBump n t : ℂ) := by
      filter_upwards [coeFn_smoothDeltaSeq A n] with t ht
      rw [ht, smoothDeltaMap_apply, ← mul_assoc, lctChirp_mul_neg, one_mul]
    rw [integral_congr_ae hae, integral_complex_ofReal, smoothDeltaBump_integral]
    exact Complex.ofReal_one
  l1_bounded := by
    refine ⟨1, fun n ↦ ?_⟩
    have hae : (fun t : ℝ ↦ ‖smoothDeltaSeq A n t‖) =ᵐ[volume] smoothDeltaBump n := by
      filter_upwards [coeFn_smoothDeltaSeq A n] with t ht
      rw [ht, smoothDeltaMap_apply, norm_mul, norm_lctChirp, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (smoothDeltaBump_nonneg n t)]
    rw [integral_congr_ae hae, smoothDeltaBump_integral]
  tail_tendsto_zero ε hε := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hev : ∀ᶠ n : ℕ in atTop,
        ∫ t in {t : ℝ | ε < |t|}, ‖smoothDeltaSeq A n t‖ = 0 := by
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hsub : 1 / ((n : ℝ) + 1) < ε := by
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
        exact hle.trans_lt hN
      have hae : ∀ᵐ t ∂volume.restrict {t : ℝ | ε < |t|}, ‖smoothDeltaSeq A n t‖ = 0 := by
        filter_upwards [ae_restrict_mem
            (measurableSet_lt measurable_const continuous_abs.measurable),
          ae_restrict_of_ae (coeFn_smoothDeltaSeq A n)] with t hgt ht
        have hgt' : 1 / ((n : ℝ) + 1) < |t| := hsub.trans hgt
        rw [ht, smoothDeltaMap_apply, smoothDeltaBump_eq_zero_of_lt n hgt', Complex.ofReal_zero,
          mul_zero, norm_zero]
      exact integral_eq_zero_of_ae hae
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Repaired real tent profile for the Example (lines 96–103):
$\tau_n(t) = \max\big(0,\, (n+1) - (n+1)^2 |t - \frac{1}{n+1}|\big)$,
which equals $(n+1)^2 t$ on $[0, \frac{1}{n+1}]$, $(n+1)^2(\frac{2}{n+1}-t)$ on
$[\frac{1}{n+1}, \frac{2}{n+1}]$, and $0$ otherwise, repairing both continuity at the peak and
the unit integral normalization. -/
def repairedExampleTent (n : ℕ) (t : ℝ) : ℝ :=
  max 0 ((n + 1 : ℝ) - (n + 1 : ℝ) ^ 2 * |t - 1 / (n + 1 : ℝ)|)

theorem repairedExampleTent_nonneg (n : ℕ) (t : ℝ) : 0 ≤ repairedExampleTent n t :=
  le_max_left _ _

theorem continuous_repairedExampleTent (n : ℕ) : Continuous (repairedExampleTent n) := by
  unfold repairedExampleTent
  fun_prop

theorem repairedExampleTent_eq_left (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / ((n : ℝ) + 1)) :
    repairedExampleTent n t = ((n : ℝ) + 1) ^ 2 * t := by
  have hm : 0 < (n : ℝ) + 1 := by positivity
  have habs : |t - 1 / ((n : ℝ) + 1)| = 1 / ((n : ℝ) + 1) - t := by
    rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
  have hval : ((n : ℝ) + 1) - ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1) - t) =
      ((n : ℝ) + 1) ^ 2 * t := by
    field_simp [hm.ne']
    ring
  rw [repairedExampleTent, habs, hval, max_eq_right (mul_nonneg (sq_nonneg _) h0)]

theorem repairedExampleTent_eq_right (n : ℕ) {t : ℝ} (h1 : 1 / ((n : ℝ) + 1) ≤ t)
    (h2 : t ≤ 2 / ((n : ℝ) + 1)) :
    repairedExampleTent n t = ((n : ℝ) + 1) ^ 2 * (2 / ((n : ℝ) + 1) - t) := by
  have hm : 0 < (n : ℝ) + 1 := by positivity
  have habs : |t - 1 / ((n : ℝ) + 1)| = t - 1 / ((n : ℝ) + 1) :=
    abs_of_nonneg (sub_nonneg.mpr h1)
  have hval : ((n : ℝ) + 1) - ((n : ℝ) + 1) ^ 2 * (t - 1 / ((n : ℝ) + 1)) =
      ((n : ℝ) + 1) ^ 2 * (2 / ((n : ℝ) + 1) - t) := by
    field_simp [hm.ne']
    ring
  rw [repairedExampleTent, habs, hval, max_eq_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h2))]

theorem repairedExampleTent_eq_zero_of_notMem (n : ℕ) {t : ℝ}
    (ht : t ∉ Icc (0 : ℝ) (2 / ((n : ℝ) + 1))) :
    repairedExampleTent n t = 0 := by
  have hm : 0 < (n : ℝ) + 1 := by positivity
  rw [repairedExampleTent, max_eq_left]
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht0 | ht2
  · have habs : 1 / ((n : ℝ) + 1) ≤ |t - 1 / ((n : ℝ) + 1)| := by
      rw [abs_of_neg (by linarith [one_div_pos.mpr hm])]
      linarith
    have hmul : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 * |t - 1 / ((n : ℝ) + 1)| := by
      calc
        (n : ℝ) + 1 = ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1)) := by field_simp [hm.ne']
        _ ≤ ((n : ℝ) + 1) ^ 2 * |t - 1 / ((n : ℝ) + 1)| :=
          mul_le_mul_of_nonneg_left habs (sq_nonneg _)
    linarith
  · have hsplit : 2 / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
    have habs : 1 / ((n : ℝ) + 1) ≤ |t - 1 / ((n : ℝ) + 1)| := by
      have : 1 / ((n : ℝ) + 1) < t - 1 / ((n : ℝ) + 1) := by linarith
      exact this.le.trans (le_abs_self _)
    have hmul : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 * |t - 1 / ((n : ℝ) + 1)| := by
      calc
        (n : ℝ) + 1 = ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1)) := by field_simp [hm.ne']
        _ ≤ ((n : ℝ) + 1) ^ 2 * |t - 1 / ((n : ℝ) + 1)| :=
          mul_le_mul_of_nonneg_left habs (sq_nonneg _)
    linarith

theorem repairedExampleTent_hasCompactSupport (n : ℕ) :
    HasCompactSupport (repairedExampleTent n) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht ↦ by
    by_contra hnot
    exact ht (repairedExampleTent_eq_zero_of_notMem n hnot)

theorem repairedExampleTent_integral (n : ℕ) : ∫ t : ℝ, repairedExampleTent n t = 1 := by
  have hm : (n : ℝ) + 1 ≠ 0 := by positivity
  have hzero : ∀ t ∉ Ioc (0 : ℝ) (2 / ((n : ℝ) + 1)), repairedExampleTent n t = 0 := by
    intro t ht
    by_cases ht0 : t = 0
    · rw [ht0, repairedExampleTent_eq_left n le_rfl (by positivity), mul_zero]
    · apply repairedExampleTent_eq_zero_of_notMem n
      intro hmem
      exact ht ⟨lt_of_le_of_ne hmem.1 (Ne.symm ht0), hmem.2⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) by positivity),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_repairedExampleTent n).intervalIntegrable 0 (1 / ((n : ℝ) + 1)))
      ((continuous_repairedExampleTent n).intervalIntegrable (1 / ((n : ℝ) + 1))
        (2 / ((n : ℝ) + 1)))]
  have hleft : ∫ t in (0 : ℝ)..(1 / ((n : ℝ) + 1)), repairedExampleTent n t =
      ∫ t in (0 : ℝ)..(1 / ((n : ℝ) + 1)), ((n : ℝ) + 1) ^ 2 * t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by positivity)] at ht
    exact repairedExampleTent_eq_left n ht.1 ht.2
  have hright : ∫ t in (1 / ((n : ℝ) + 1))..(2 / ((n : ℝ) + 1)), repairedExampleTent n t =
      ∫ t in (1 / ((n : ℝ) + 1))..(2 / ((n : ℝ) + 1)),
        ((n : ℝ) + 1) ^ 2 * (2 / ((n : ℝ) + 1) - t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by gcongr; norm_num)] at ht
    exact repairedExampleTent_eq_right n ht.1 ht.2
  rw [hleft, hright, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  field_simp [hm]
  ring

/-- Repaired compactly supported continuous representative for the Example (lines 96–103). -/
def repairedExampleMap (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) :
    CompactlySupportedContinuousMap ℝ ℂ where
  toFun t := lctChirp (-(paramA A / paramB A)) t * (repairedExampleTent n t : ℂ)
  continuous_toFun :=
    (continuous_lctChirp _).mul (Complex.continuous_ofReal.comp (continuous_repairedExampleTent n))
  hasCompactSupport' :=
    ((repairedExampleTent_hasCompactSupport n).comp_left Complex.ofReal_zero).mul_left

@[simp]
theorem repairedExampleMap_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) (t : ℝ) :
    repairedExampleMap A n t =
      lctChirp (-(paramA A / paramB A)) t * (repairedExampleTent n t : ℂ) := by
  rfl

/-- Repaired tent delta sequence from the Example (lines 96–103) in `L12`. -/
def repairedExampleDeltaSeq (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) : L12 :=
  L12.ofCompactContinuous (repairedExampleMap A n)

theorem coeFn_repairedExampleDeltaSeq (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) :
    (repairedExampleDeltaSeq A n : ℝ → ℂ) =ᵐ[volume] repairedExampleMap A n :=
  L12.coeFn_ofCompactContinuous (repairedExampleMap A n)

theorem repairedExampleDeltaSeq_mem_deltaSeqSet (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    repairedExampleDeltaSeq A ∈ deltaSeqSet A where
  continuous_compact n := hasCompactContinuousRep_ofCompactContinuous (repairedExampleMap A n)
  integral_chirp_eq_one n := by
    have hae : (fun t : ℝ ↦ lctChirp (paramA A / paramB A) t *
        repairedExampleDeltaSeq A n t) =ᵐ[volume]
        fun t : ℝ ↦ (repairedExampleTent n t : ℂ) := by
      filter_upwards [coeFn_repairedExampleDeltaSeq A n] with t ht
      rw [ht, repairedExampleMap_apply, ← mul_assoc, lctChirp_mul_neg, one_mul]
    rw [integral_congr_ae hae, integral_complex_ofReal, repairedExampleTent_integral]
    exact Complex.ofReal_one
  l1_bounded := by
    refine ⟨1, fun n ↦ ?_⟩
    have hae : (fun t : ℝ ↦ ‖repairedExampleDeltaSeq A n t‖) =ᵐ[volume]
        repairedExampleTent n := by
      filter_upwards [coeFn_repairedExampleDeltaSeq A n] with t ht
      rw [ht, repairedExampleMap_apply, norm_mul, norm_lctChirp, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (repairedExampleTent_nonneg n t)]
    rw [integral_congr_ae hae, repairedExampleTent_integral]
  tail_tendsto_zero ε hε := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    have hev : ∀ᶠ n : ℕ in atTop,
        ∫ t in {t : ℝ | ε < |t|}, ‖repairedExampleDeltaSeq A n t‖ = 0 := by
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have h2le : 2 / ((n : ℝ) + 1) < ε := by
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
        have hsplit : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
        linarith
      have hae : ∀ᵐ t ∂volume.restrict {t : ℝ | ε < |t|},
          ‖repairedExampleDeltaSeq A n t‖ = 0 := by
        filter_upwards [ae_restrict_mem
            (measurableSet_lt measurable_const continuous_abs.measurable),
          ae_restrict_of_ae (coeFn_repairedExampleDeltaSeq A n)] with t hgt ht
        have hnot : t ∉ Icc (0 : ℝ) (2 / ((n : ℝ) + 1)) := by
          intro hmem
          have : |t| ≤ 2 / ((n : ℝ) + 1) := by
            rw [abs_of_nonneg hmem.1]
            exact hmem.2
          linarith
        rw [ht, repairedExampleMap_apply, repairedExampleTent_eq_zero_of_notMem n hnot,
          Complex.ofReal_zero, mul_zero, norm_zero]
      exact integral_eq_zero_of_ae hae
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-! ### $\chi_A \mathcal{L}_A(\delta_n) \to 1$ (Lemma 3.4 `\label{lemma3.7}`) and Lemma 2.4 -/

theorem lctChi_mul_lctFun_deltaSeq_eq_fourier
    {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0) (f : ℝ → ℂ) (u : ℝ) :
    lctChi A u * lctFun A f u =
      𝓕 (fun t ↦ lctChirp (paramA A / paramB A) t * f t) (u / (2 * Real.pi * paramB A)) := by
  rw [lctChi_def, lctFun_eq_fourier hb]
  calc
    lctConvConst (paramB A) * lctChirp (-(paramD A / paramB A)) u *
        (MeasureTheory.lctNormConst (paramB A) * lctChirp (paramD A / paramB A) u *
          𝓕 (fun t ↦ lctChirp (paramA A / paramB A) t * f t) (u / (2 * Real.pi * paramB A)))
      = (MeasureTheory.lctNormConst (paramB A) * lctConvConst (paramB A)) *
          (lctChirp (-(paramD A / paramB A)) u * lctChirp (paramD A / paramB A) u) *
          𝓕 (fun t ↦ lctChirp (paramA A / paramB A) t * f t) (u / (2 * Real.pi * paramB A)) := by
          ring
    _ = 𝓕 (fun t ↦ lctChirp (paramA A / paramB A) t * f t) (u / (2 * Real.pi * paramB A)) := by
          rw [lctNormConst_mul_lctConvConst hb, lctChirp_neg_mul, one_mul, one_mul]

theorem norm_lctChi_mul_lctFun_le {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    (f : ℝ → ℂ) (u : ℝ) :
    ‖lctChi A u * lctFun A f u‖ ≤ ∫ t : ℝ, ‖f t‖ := by
  rw [lctChi_mul_lctFun_deltaSeq_eq_fourier hb]
  calc
    ‖𝓕 (fun t ↦ lctChirp (paramA A / paramB A) t * f t) (u / (2 * Real.pi * paramB A))‖
      ≤ ∫ t : ℝ, ‖lctChirp (paramA A / paramB A) t * f t‖ :=
        Real.norm_fourier_le_integral_norm _ _
    _ = ∫ t : ℝ, ‖f t‖ := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [norm_mul, norm_lctChirp, one_mul]

/-- Repaired Lemma 3.4 (`\label{lemma3.7}`, lines 132–134): for any
$\{\delta_n\} \in \bigtriangledown$, the chirp-rescaled transform
$\chi_A(u)\,\mathcal{L}_A(\delta_n)(u)$ converges uniformly on every compact subset of $\mathbb{R}$
to the constant function $1$. -/
theorem tendstoUniformlyOn_lctChi_mul_lctFun_deltaSeq
    {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    {δ : ℕ → L12} (hδ : IsDeltaSeq A δ) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n u ↦ lctChi A u * lctFun A (δ n) u) (fun _ ↦ (1 : ℂ)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨M, hM_one, hM⟩ := hδ.exists_nonneg_l1_bound
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_one
  obtain ⟨R, hR_pos, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ u ∈ K, |u| ≤ R := by
    rcases hK.bddAbove_image continuous_abs.continuousOn with ⟨R₀, hR₀⟩
    refine ⟨max R₀ 1, le_max_right _ _, fun u hu ↦ (hR₀ ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩
  let η : ℝ := ε * |paramB A| / (4 * R * M)
  have hη : 0 < η := by
    have hb_pos : 0 < |paramB A| := abs_pos.mpr hb
    have hR_p : 0 < R := lt_of_lt_of_le zero_lt_one hR_pos
    positivity
  have htail := Metric.tendsto_nhds.mp (hδ.tail_tendsto_zero η hη) (ε / 4) (by positivity)
  filter_upwards [htail] with n hn u hu
  rw [dist_comm, dist_eq_norm, lctChi_mul_lctFun_deltaSeq_eq_fourier hb]
  have hunit : (1 : ℂ) = ∫ t : ℝ, lctChirp (paramA A / paramB A) t * δ n t :=
    (hδ.integral_chirp_eq_one n).symm
  have hsub : 𝓕 (fun t ↦ lctChirp (paramA A / paramB A) t * δ n t) (u / (2 * Real.pi * paramB A)) -
      1 = ∫ t : ℝ, (Complex.exp (-(u * t / paramB A : ℝ) * I) - 1) *
        (lctChirp (paramA A / paramB A) t * δ n t) := by
    conv_lhs => rw [Real.fourier_real_eq]; rhs; rw [hunit]
    rw [← integral_sub]
    · refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, sub_mul, one_mul]
      congr 2
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hb' : (paramB A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
      push_cast
      field_simp [hpi, hb']
    · rw [show (fun t : ℝ ↦
          Real.fourierChar (-(t * (u / (2 * Real.pi * paramB A)))) •
            (lctChirp (paramA A / paramB A) t * δ n t)) =
          fun t : ℝ ↦
            Complex.exp (2 * Real.pi * -(t * (u / (2 * Real.pi * paramB A))) * I) *
              (lctChirp (paramA A / paramB A) t * δ n t) by
        ext t; simp [Circle.smul_def, Real.fourierChar_apply]]
      refine ((integrable_chirp_mul (paramA A / paramB A) (δ n).integrable).norm).mono' ?_
        (.of_forall fun t ↦ ?_)
      · exact (by fun_prop : Continuous fun t : ℝ ↦
            Complex.exp (2 * Real.pi * -(t * (u / (2 * Real.pi * paramB A))) * I)
          ).aestronglyMeasurable.mul
          (integrable_chirp_mul (paramA A / paramB A) (δ n).integrable).aestronglyMeasurable
      · rw [norm_mul]
        have h1 : ‖Complex.exp
            ((2 * Real.pi * -(t * (u / (2 * Real.pi * paramB A))) : ℝ) * I)‖ = 1 :=
          Complex.norm_exp_ofReal_mul_I _
        push_cast at h1 ⊢
        rw [h1, one_mul]
    · exact integrable_chirp_mul _ (δ n).integrable
  have hint_bnd : Integrable (fun t : ℝ ↦
      ‖(Complex.exp (-(u * t / paramB A : ℝ) * I) - 1) *
        (lctChirp (paramA A / paramB A) t * δ n t)‖) volume := by
    refine ((δ n).integrable.norm.const_mul 2).mono' ?_ (.of_forall fun t ↦ ?_)
    · have hc1 : Continuous (fun t : ℝ ↦
          (Complex.exp (-(u * t / paramB A : ℝ) * I) - 1) * lctChirp (paramA A / paramB A) t) :=
        ((by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-(u * t / paramB A : ℝ) * I) - 1)).mul (continuous_lctChirp _)
      refine (hc1.aestronglyMeasurable.mul (δ n).integrable.aestronglyMeasurable).norm.congr ?_
      exact .of_forall fun t ↦ by simp [mul_assoc]
    · rw [Real.norm_eq_abs, abs_norm, norm_mul, norm_mul, norm_lctChirp, one_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc
        ‖Complex.exp (-(u * t / paramB A : ℝ) * I) - 1‖
          ≤ ‖Complex.exp (-(u * t / paramB A : ℝ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by
            have h1 : ‖Complex.exp (-(u * t / paramB A : ℝ) * I)‖ = 1 := by
              rw [← Complex.ofReal_neg]
              exact Complex.norm_exp_ofReal_mul_I _
            rw [h1, norm_one]; norm_num
  let S : Set ℝ := {t : ℝ | η < |t|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  rw [hsub]
  have hSc_le : ∫ t in Sᶜ, ‖(Complex.exp (-(u * t / paramB A : ℝ) * I) - 1) *
      (lctChirp (paramA A / paramB A) t * δ n t)‖ ≤ ε / 4 := by
    calc
      ∫ t in Sᶜ, ‖(Complex.exp (-(u * t / paramB A : ℝ) * I) - 1) *
          (lctChirp (paramA A / paramB A) t * δ n t)‖
        ≤ ∫ t in Sᶜ, (ε / (4 * M)) * ‖δ n t‖ := by
          refine setIntegral_mono_on hint_bnd.integrableOn
            ((δ n).integrable.norm.const_mul _).integrableOn hS.compl fun t ht ↦ ?_
          have ht_le : |t| ≤ η := not_lt.mp ht
          rw [norm_mul, norm_mul, norm_lctChirp, one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have harg : ‖Complex.exp (-(u * t / paramB A : ℝ) * I) - 1‖ ≤
              |u| * |t| / |paramB A| := by
            have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(u * t / paramB A))
            simpa [mul_comm I _, Complex.ofReal_neg, abs_neg, abs_div, abs_mul] using h
          calc
            ‖Complex.exp (-(u * t / paramB A : ℝ) * I) - 1‖
              ≤ |u| * |t| / |paramB A| := harg
            _ ≤ R * η / |paramB A| := by
                gcongr
                exact hR u hu
            _ = ε / (4 * M) := by
                dsimp only [η]
                have hR_p : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR_pos
                have hb_pos : 0 < |paramB A| := abs_pos.mpr hb
                field_simp [hR_p.ne', hM_pos.ne', hb_pos.ne']
      _ ≤ ∫ t : ℝ, (ε / (4 * M)) * ‖δ n t‖ :=
          setIntegral_le_integral ((δ n).integrable.norm.const_mul _)
            (.of_forall fun _ ↦ mul_nonneg (by positivity) (norm_nonneg _))
      _ = (ε / (4 * M)) * ∫ t : ℝ, ‖δ n t‖ := integral_const_mul _ _
      _ ≤ (ε / (4 * M)) * M :=
          mul_le_mul_of_nonneg_left (hM n) (by positivity)
      _ = ε / 4 := by field_simp [hM_pos.ne']
  have hS_le : ∫ t in S, ‖(Complex.exp (-(u * t / paramB A : ℝ) * I) - 1) *
      (lctChirp (paramA A / paramB A) t * δ n t)‖ ≤ 2 * (ε / 4) := by
    calc
      ∫ t in S, ‖(Complex.exp (-(u * t / paramB A : ℝ) * I) - 1) *
          (lctChirp (paramA A / paramB A) t * δ n t)‖
        ≤ ∫ t in S, 2 * ‖δ n t‖ := by
          refine setIntegral_mono_on hint_bnd.integrableOn
            ((δ n).integrable.norm.const_mul 2).integrableOn hS fun t _ ↦ ?_
          rw [norm_mul, norm_mul, norm_lctChirp, one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc
            ‖Complex.exp (-(u * t / paramB A : ℝ) * I) - 1‖
              ≤ ‖Complex.exp (-(u * t / paramB A : ℝ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by
                have h1 : ‖Complex.exp (-(u * t / paramB A : ℝ) * I)‖ = 1 := by
                  rw [← Complex.ofReal_neg]
                  exact Complex.norm_exp_ofReal_mul_I _
                rw [h1, norm_one]; norm_num
      _ = 2 * ∫ t in S, ‖δ n t‖ := integral_const_mul _ _
      _ ≤ 2 * (ε / 4) := by
          rw [dist_zero_right, Real.norm_eq_abs,
            abs_of_nonneg (setIntegral_nonneg hS fun _ _ ↦ norm_nonneg _)] at hn
          exact mul_le_mul_of_nonneg_left hn.le zero_le_two
  calc
    ‖∫ t : ℝ, (Complex.exp (-(u * t / paramB A : ℝ) * I) - 1) *
        (lctChirp (paramA A / paramB A) t * δ n t)‖
      ≤ ∫ t : ℝ, ‖(Complex.exp (-(u * t / paramB A : ℝ) * I) - 1) *
          (lctChirp (paramA A / paramB A) t * δ n t)‖ := norm_integral_le_integral_norm _
    _ = (∫ t in Sᶜ, ‖(Complex.exp (-(u * t / paramB A : ℝ) * I) - 1) *
            (lctChirp (paramA A / paramB A) t * δ n t)‖) +
        (∫ t in S, ‖(Complex.exp (-(u * t / paramB A : ℝ) * I) - 1) *
            (lctChirp (paramA A / paramB A) t * δ n t)‖) := by
        rw [← integral_add_compl hS hint_bnd, add_comm]
    _ ≤ (ε / 4) + (2 * (ε / 4)) := add_le_add hSc_le hS_le
    _ < ε := by linarith

/-- Pointwise convergence $\chi_A(u)\,\mathcal{L}_A(\delta_n)(u) \to 1$ for every
$u \in \mathbb{R}$. -/
theorem tendsto_lctChi_mul_lctFun_deltaSeq {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) {δ : ℕ → L12} (hδ : IsDeltaSeq A δ) (u : ℝ) :
    Tendsto (fun n ↦ lctChi A u * lctFun A (δ n) u) atTop (𝓝 1) :=
  (tendstoUniformlyOn_lctChi_mul_lctFun_deltaSeq hb hδ isCompact_singleton).tendsto_at
    (mem_singleton u)

/-- Lemma 2.4 (lines 107–109): if $f \in \mathcal{L}^{1,2}(\mathbb{R})$ and
$\{\delta_n\} \in \bigtriangledown$, then $f *^A \delta_n \to f$ in $L^2(\mathbb{R})$. -/
theorem tendsto_lctConv_deltaSeq {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    {δ : ℕ → L12} (hδ : IsDeltaSeq A δ) (f : L12) :
    Tendsto (fun n ↦ L12.lctConv A f (δ n)) atTop (𝓝 f) := by
  rw [L12.tendsto_iff_tendsto_toLpTwo]
  have hunit : Tendsto (fun n ↦ MeasureTheory.lct1DLIE A (L12.lctConv A f (δ n)).toLpTwo)
      atTop (𝓝 (MeasureTheory.lct1DLIE A f.toLpTwo)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨M, hM_one, hM⟩ := hδ.exists_nonneg_l1_bound
    let Cnn : NNReal := ⟨M + 1, by linarith⟩
    have hlim_enorm : Tendsto (fun n ↦
        eLpNorm ((fun u ↦ (lctChi A u * lctFun A (δ n) u) * lctFun A f u) - lctFun A f)
          2 volume) atTop (𝓝 0) := by
      refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto
        (bound := (lctFun A f : ℝ → ℂ)) (C := Cnn) ENNReal.ofNat_ne_top
        (.of_forall fun n ↦ ?_) ?_ (.of_forall fun n ↦ .of_forall fun u ↦ ?_)
        (.of_forall fun u ↦ ?_)
      · exact ((continuous_lctChi A).aestronglyMeasurable.mul
          (continuous_lctFun hb (δ n).integrable).aestronglyMeasurable).mul
          (continuous_lctFun hb f.integrable).aestronglyMeasurable
      · exact (Lp.memLp (MeasureTheory.lct1DLIE A f.toLpTwo)).ae_eq (coeFn_lct1DLIE_of_l12 A f)
      · rw [← sub_one_mul, eNorm_mul]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        have hle : ‖lctChi A u * lctFun A (δ n) u - 1‖ ≤ (Cnn : ℝ) := by
          calc
            ‖lctChi A u * lctFun A (δ n) u - 1‖
              ≤ ‖lctChi A u * lctFun A (δ n) u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ (∫ t : ℝ, ‖δ n t‖) + 1 := add_le_add (norm_lctChi_mul_lctFun_le hb _ u) (by simp)
            _ ≤ M + 1 := add_le_add (hM n) le_rfl
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_coe_nnreal.le
      · simpa only [one_mul] using
          (tendsto_lctChi_mul_lctFun_deltaSeq hb hδ u).mul_const (lctFun A f u)
    have hnorm_eq : (fun n ↦ ‖MeasureTheory.lct1DLIE A (L12.lctConv A f (δ n)).toLpTwo -
        MeasureTheory.lct1DLIE A f.toLpTwo‖) =
        ENNReal.toReal ∘ fun n ↦
          eLpNorm ((fun u ↦ (lctChi A u * lctFun A (δ n) u) * lctFun A f u) - lctFun A f)
            2 volume := by
      funext n
      rw [Function.comp_apply, Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (MeasureTheory.lct1DLIE A (L12.lctConv A f (δ n)).toLpTwo)
          (MeasureTheory.lct1DLIE A f.toLpTwo),
        coeFn_lct1DLIE_of_l12 A (L12.lctConv A f (δ n)),
        coeFn_lct1DLIE_of_l12 A f] with u hsub h1 h2
      rw [hsub, Pi.sub_apply, Pi.sub_apply, h1, h2]
      have hconv_eq : lctFun A (L12.lctConv A f (δ n)) u =
          lctFun A (lctConvFun A f (δ n)) u :=
        lctFun_congr_ae hb (L12.coeFn_lctConv A f (δ n)) u
      rw [hconv_eq, lctFun_lctConvFun hb f.integrable (δ n).integrable u]
      ring
    rw [hnorm_eq]
    simpa only [ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_enorm
  have hback := ((MeasureTheory.lct1DLIE A).symm.continuous.tendsto _).comp hunit
  rw [(MeasureTheory.lct1DLIE A).symm_apply_apply] at hback
  refine hback.congr' (.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  exact (MeasureTheory.lct1DLIE A).symm_apply_apply _

/-- Extension of Lemma 2.4 to $L^2(\mathbb{R})$: for any $g \in L^2(\mathbb{R})$ and
$\{\delta_n\} \in \bigtriangledown$, $\delta_n *^A g \to g$ in $L^2(\mathbb{R})$. -/
theorem tendsto_lctConvLpTwo_deltaSeq {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    {δ : ℕ → L12} (hδ : IsDeltaSeq A δ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun n ↦ lctConvLpTwo A (δ n) g) atTop (𝓝 g) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM_one, hM⟩ := hδ.exists_nonneg_l1_bound
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_one
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp
    ((SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top) g) (ε / (3 * M)) (by positivity)
  rw [SchwartzMap.toLpCLM_apply] at hdist
  let f : L12 := L12.ofSchwartz φ
  have hf_to : f.toLpTwo = φ.toLp 2 volume := L12.toLpTwo_ofSchwartz φ
  have hf_lim : Tendsto (fun n ↦ (L12.lctConv A f (δ n)).toLpTwo) atTop (𝓝 f.toLpTwo) :=
    L12.tendsto_iff_tendsto_toLpTwo.mp (tendsto_lctConv_deltaSeq hb hδ f)
  have hsch := Metric.tendsto_nhds.mp hf_lim (ε / 3) (by positivity)
  filter_upwards [hsch] with n hn
  rw [dist_eq_norm] at hdist hn ⊢
  have hcomm : lctConvLpTwo A (δ n) f.toLpTwo = (L12.lctConv A f (δ n)).toLpTwo := by
    rw [lctConvLpTwo_toLpTwo, L12.lctConv_comm]
  have hsplit : lctConvLpTwo A (δ n) g - g =
      lctConvLpTwo A (δ n) (g - f.toLpTwo) + (lctConvLpTwo A (δ n) f.toLpTwo - f.toLpTwo) +
        (f.toLpTwo - g) := by
    have hsub : lctConvLpTwo A (δ n) (g - f.toLpTwo) =
        lctConvLpTwo A (δ n) g - lctConvLpTwo A (δ n) f.toLpTwo := by
      rw [sub_eq_add_neg, lctConvLpTwo_add_right,
        show lctConvLpTwo A (δ n) (-f.toLpTwo) = -lctConvLpTwo A (δ n) f.toLpTwo by
          simpa using lctConvLpTwo_smul_right A (δ n) (-1) f.toLpTwo,
        ← sub_eq_add_neg]
    rw [hsub]
    abel
  have hbound1 : ‖lctConvLpTwo A (δ n) (g - f.toLpTwo)‖ ≤ M * ‖g - f.toLpTwo‖ := by
    refine (norm_lctConvLpTwo_le A (δ n) (g - f.toLpTwo)).trans ?_
    rw [L12.norm_toLpOne_eq_integral]
    exact mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)
  have htri : ‖lctConvLpTwo A (δ n) g - g‖ ≤
      ‖lctConvLpTwo A (δ n) (g - f.toLpTwo)‖ + ‖lctConvLpTwo A (δ n) f.toLpTwo - f.toLpTwo‖ +
        ‖f.toLpTwo - g‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  rw [hcomm] at htri
  have h1 : M * ‖g - f.toLpTwo‖ < ε / 3 := by
    rw [hf_to]
    calc
      M * ‖g - φ.toLp 2 volume‖ < M * (ε / (3 * M)) :=
        mul_lt_mul_of_pos_left hdist hM_pos
      _ = ε / 3 := by field_simp [hM_pos.ne']
  have h2 : ‖f.toLpTwo - g‖ < ε / 3 := by
    rw [hf_to]
    have : ε / (3 * M) ≤ ε / 3 := div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
    have hdist' : ‖φ.toLp 2 volume - g‖ < ε / (3 * M) := by rwa [norm_sub_rev]
    exact hdist'.trans_le this
  linarith

/-- Delta-sequence cancellation on `L12`: if $\delta_n *^A f_1 = \delta_n *^A f_2$ for all $n$,
then $f_1 = f_2$. -/
theorem lctConv_deltaSeq_cancel {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    {δ : ℕ → L12} (hδ : IsDeltaSeq A δ) {f₁ f₂ : L12}
    (h : ∀ n : ℕ, L12.lctConv A (δ n) f₁ = L12.lctConv A (δ n) f₂) : f₁ = f₂ := by
  have hlim₁ : Tendsto (fun n ↦ L12.lctConv A (δ n) f₁) atTop (𝓝 f₁) := by
    simpa only [L12.lctConv_comm] using tendsto_lctConv_deltaSeq hb hδ f₁
  have hlim₂ : Tendsto (fun n ↦ L12.lctConv A (δ n) f₂) atTop (𝓝 f₂) := by
    simpa only [L12.lctConv_comm] using tendsto_lctConv_deltaSeq hb hδ f₂
  rw [show (fun n ↦ L12.lctConv A (δ n) f₁) = (fun n ↦ L12.lctConv A (δ n) f₂) from funext h]
    at hlim₁
  exact tendsto_nhds_unique hlim₁ hlim₂

/-- Delta-sequence cancellation on $L^2(\mathbb{R})$: if $\delta_n *^A g_1 = \delta_n *^A g_2$ for
all $n$, then $g_1 = g_2$. -/
theorem lctConvLpTwo_deltaSeq_cancel {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    {δ : ℕ → L12} (hδ : IsDeltaSeq A δ) {g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ n : ℕ, lctConvLpTwo A (δ n) g₁ = lctConvLpTwo A (δ n) g₂) : g₁ = g₂ := by
  have hlim₁ := tendsto_lctConvLpTwo_deltaSeq hb hδ g₁
  have hlim₂ := tendsto_lctConvLpTwo_deltaSeq hb hδ g₂
  rw [show (fun n ↦ lctConvLpTwo A (δ n) g₁) = (fun n ↦ lctConvLpTwo A (δ n) g₂) from funext h]
    at hlim₁
  exact tendsto_nhds_unique hlim₁ hlim₂

end Papers.arxiv_1710_04864

end
