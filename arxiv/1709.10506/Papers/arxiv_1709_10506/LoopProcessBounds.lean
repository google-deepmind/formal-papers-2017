module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Figueiredo, Giulio Iacobelli,
   Roberto I. Oliveira, Bruce Reed, Rodrigo Ribeiro, "Building your path to escape from home",
   arXiv:1709.10506, https://arxiv.org/abs/1709.10506. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1709_10506.LoopProcess

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Conditional Degree Multiplication and Hitting-Time Bounds for the Loop Process

Formalizes (under standard Lean axioms) the quantitative hitting-time estimates of Section 4.1 of
Figueiredo, Iacobelli, Oliveira, Reed, and Ribeiro (`arXiv:1709.10506`): Claim 4.1 (conditional
degree-multiplication lower bound on visits to `Fin.last ℓ`, in both uniform `p ∈ [p₀, 1]` and
fixed-`p` forms), Lemma 4.1 (`\label{lemma:xlooptime}`, exponential hitting-time bound on
`η^loop_0`), and Corollary 4.1 (`\label{cor:xlooptime}`, stretched-exponential `e^{√ℓ}` bound).

## Main declarations
- `exists_loopLaw_visit_degree_mul_ge_uniform`, `exists_loopLaw_visit_degree_mul_ge`,
  `exists_condExp_visit_degree_mul_ge_uniform`, `exists_condExp_visit_degree_mul_ge`.
- `exists_loopLaw_etaLoopZero_le_exp_le_uniform`, `exists_loopLaw_etaLoopZero_le_exp_le`.
- `exists_loopLaw_etaLoopZero_le_exp_sqrt_le_uniform`, `exists_loopLaw_etaLoopZero_le_exp_sqrt_le`.

## Source correspondence
- `loopprocess.tex` (`arXiv:1709.10506`, §4.1, lines 27–121):
  Claim 4.1 (lines 63–67), Lemma 4.1 (`\label{lemma:xlooptime}`), and Corollary 4.1
  (`\label{cor:xlooptime}`).
-/

public section

namespace Papers.arxiv_1709_10506

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

section Claim41

private lemma one_sub_inv_pow_self_ge {d : ℕ} (hd : 2 ≤ d) :
    (1 / 4 : ℝ) ≤ ((d - 1 : ℝ) / d) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    refine ih.trans ?_
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk_sub_pos : (0 : ℝ) < k - 1 := by linarith
    have hsub1 : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
    have hbern : 1 + (k : ℝ) * ((k : ℝ) ^ 2 - 1)⁻¹ ≤ (1 + ((k : ℝ) ^ 2 - 1)⁻¹) ^ k := by
      simpa [mul_comm] using one_add_mul_le_pow
        (by linarith [show (0 : ℝ) ≤ ((k : ℝ) ^ 2 - 1)⁻¹ by positivity]) k
    have hratio : (k + 1 : ℝ) / k ≤ ((k : ℝ) ^ 2 / (((k : ℝ) - 1) * (k + 1))) ^ k := by
      rw [show (k : ℝ) ^ 2 / (((k : ℝ) - 1) * (k + 1)) = 1 + ((k : ℝ) ^ 2 - 1)⁻¹ by
        field_simp [hk_sub_pos.ne', hk1_pos.ne', hsub1.ne']; ring]
      refine le_trans ?_ hbern
      rw [div_le_iff₀ hk_pos]; field_simp [hk_pos.ne', hsub1.ne']; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hratio (pow_pos (div_pos hk_sub_pos hk_pos) k).le
    rw [← mul_pow, show ((k - 1 : ℝ) / k) * ((k : ℝ) ^ 2 / (((k : ℝ) - 1) * (k + 1))) =
      (k : ℝ) / (k + 1) by field_simp [hk_pos.ne', hk_sub_pos.ne', hk1_pos.ne']] at hmul
    rw [show (((k + 1 : ℕ) : ℝ) - 1) / ((k + 1 : ℕ) : ℝ) = (k : ℝ) / (k + 1) by push_cast; ring,
      pow_succ]
    calc ((k - 1 : ℝ) / k) ^ k
      _ = ((k - 1 : ℝ) / k) ^ k * ((k + 1 : ℝ) / k) * ((k : ℝ) / (k + 1)) := by
          field_simp [hk_pos.ne', hk1_pos.ne']
      _ ≤ ((k : ℝ) / (k + 1)) ^ k * ((k : ℝ) / (k + 1)) :=
          mul_le_mul_of_nonneg_right hmul (div_nonneg hk_pos.le hk1_pos.le)

private lemma loopWalkStep_stay_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {B : PreBackbone ℓ} {d : ℕ}
    (hd : 2 ≤ d) (hBd : d ≤ B.edgeDeg (Fin.last ℓ)) :
    ENNReal.ofReal ((d - 1 : ℝ) / d) ≤ loopWalkStep B (Fin.last ℓ) {(B, Fin.last ℓ)} := by
  have hd1 := B.one_le_edgeDeg hℓ (Fin.last ℓ)
  rw [← lintegral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _),
    lintegral_loopWalkStep, ite_eq_right (by omega),
    Finset.sum_eq_zero fun j hj ↦ by
      simp [show j ≠ Fin.last ℓ from fun h ↦ not_mem_pathNeighbors_self _ (h ▸ hj)],
    zero_add, indicator_of_mem rfl, Pi.one_apply, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hloops : (B.loops (Fin.last ℓ) : ℝ) = (B.edgeDeg (Fin.last ℓ) : ℝ) - 1 := by
    linarith [show (B.edgeDeg (Fin.last ℓ) : ℝ) = 1 + B.loops (Fin.last ℓ) by
      exact_mod_cast B.edgeDeg_last hℓ]
  rw [hloops, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (2 : ℝ) ≤ d by exact_mod_cast hd,
    show (d : ℝ) ≤ B.edgeDeg (Fin.last ℓ) by exact_mod_cast hBd]

private lemma loopKernel_stay_addLoop_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {B : PreBackbone ℓ} {d : ℕ} (hd : 2 ≤ d) (hBd : d ≤ B.edgeDeg (Fin.last ℓ)) :
    ENNReal.ofReal (((d - 1 : ℝ) / d) * p) ≤
      loopKernel ℓ p (B, Fin.last ℓ) {(B.addLoop (Fin.last ℓ), Fin.last ℓ)} := by
  have hd_nn : 0 ≤ (d - 1 : ℝ) / d :=
    div_nonneg (by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]) (by positivity)
  rw [loopKernel_apply_of_mem_Icc hp0 hp1, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.ofReal_mul hd_nn, mul_comm (ENNReal.ofReal p)]
  exact le_self_add.trans' (mul_le_mul_left
    (loopWalkStep_stay_ge hℓ hd (hBd.trans (B.edgeDeg_le_edgeDeg_addLoop _ _))) _)

private lemma loopKernel_stay_noAdd_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {B : PreBackbone ℓ} {d : ℕ} (hd : 2 ≤ d) (hBd : d ≤ B.edgeDeg (Fin.last ℓ)) :
    ENNReal.ofReal (((d - 1 : ℝ) / d) * (1 - p)) ≤
      loopKernel ℓ p (B, Fin.last ℓ) {(B, Fin.last ℓ)} := by
  have hd_nn : 0 ≤ (d - 1 : ℝ) / d :=
    div_nonneg (by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]) (by positivity)
  rw [loopKernel_apply_of_mem_Icc hp0 hp1, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.ofReal_mul hd_nn, mul_comm (ENNReal.ofReal (1 - p))]
  exact le_add_self.trans' (mul_le_mul_left (loopWalkStep_stay_ge hℓ hd hBd) _)

private lemma measurableSet_stayLast (ℓ m : ℕ) :
    MeasurableSet {ω : ℕ → LoopState ℓ | ∀ t ≤ m, (ω t).2 = Fin.last ℓ} := by
  have heq : {ω : ℕ → LoopState ℓ | ∀ t ≤ m, (ω t).2 = Fin.last ℓ} =
      ⋂ t ∈ Finset.Iic m, {ω | (ω t).2 = Fin.last ℓ} := by ext ω; simp
  rw [heq]; exact Finset.measurableSet_biInter _ fun t _ ↦
    measurableSet_loopCoord t (fun s ↦ s.2 = Fin.last ℓ)

private lemma loopLaw_stay_allAdd_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (m : ℕ) (B : PreBackbone ℓ), 2 ≤ B.edgeDeg (Fin.last ℓ) →
      ENNReal.ofReal ((p / 2) ^ m) ≤ loopLaw ℓ p B (Fin.last ℓ)
        {ω | (∀ t ≤ m, (ω t).2 = Fin.last ℓ) ∧
          B.loops (Fin.last ℓ) + m ≤ (ω m).1.loops (Fin.last ℓ)}
  | 0, B, _ => by
    simp only [pow_zero, ENNReal.ofReal_one, add_zero]
    rw [← measure_univ (μ := loopLaw ℓ p B (Fin.last ℓ))]
    refine loopLaw_le_of_inter_zero_subset fun ω ⟨_, h0⟩ ↦ ⟨fun t ht ↦ ?_, by rw [h0]⟩
    rw [Nat.le_zero.mp ht, h0]
  | m + 1, B, hBd => by
    let B' := B.addLoop (Fin.last ℓ)
    let E : Set (ℕ → LoopState ℓ) := {η | (∀ t ≤ m, (η t).2 = Fin.last ℓ) ∧
      B'.loops (Fin.last ℓ) + m ≤ (η m).1.loops (Fin.last ℓ)}
    have hmeasE : MeasurableSet E := (measurableSet_stayLast ℓ m).inter
      (measurableSet_loopCoord m (fun s ↦ B'.loops (Fin.last ℓ) + m ≤ s.1.loops (Fin.last ℓ)))
    have hmono : loopLaw ℓ p B (Fin.last ℓ) ((shift (LoopState ℓ)) ⁻¹' E) ≤
        loopLaw ℓ p B (Fin.last ℓ) {ω | (∀ t ≤ m + 1, (ω t).2 = Fin.last ℓ) ∧
          B.loops (Fin.last ℓ) + (m + 1) ≤ (ω (m + 1)).1.loops (Fin.last ℓ)} :=
      loopLaw_le_of_inter_zero_subset fun ω ⟨⟨hstay, hloops⟩, h0⟩ ↦ ⟨fun t ht ↦ by
        cases t with
        | zero => rw [h0]
        | succ t => simpa [shift_apply] using hstay t (by omega), by
        simp only [B', PreBackbone.loops_addLoop_self, shift_apply] at hloops
        omega⟩
    refine le_trans ?_ hmono; rw [loopLaw_shift_one p B (Fin.last ℓ) hmeasE]
    have hpt : ({(B', Fin.last ℓ)} : Set (LoopState ℓ)).indicator
        (fun _ ↦ loopLaw ℓ p B' (Fin.last ℓ) E) ≤ fun s' ↦ loopLaw ℓ p s'.1 s'.2 E := fun s' ↦ by
      by_cases hs : s' = (B', Fin.last ℓ) <;> [subst hs; skip] <;> simp [*]
    have hstep' : ENNReal.ofReal (p / 2) ≤ loopKernel ℓ p (B, Fin.last ℓ) {(B', Fin.last ℓ)} := by
      convert loopKernel_stay_addLoop_ge hℓ hp0 hp1 (le_refl 2) hBd using 2; norm_num; ring
    have hih := loopLaw_stay_allAdd_ge hℓ hp0 hp1 m B'
      (hBd.trans (PreBackbone.edgeDeg_le_edgeDeg_addLoop B _ _))
    rw [pow_succ', ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul' hstep' hih).trans ?_
    rw [mul_comm, ← lintegral_indicator_const (DiscreteMeasurableSpace.forall_measurableSet _)]
    exact lintegral_mono hpt

private lemma loopLaw_stay_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {d : ℕ} (hd : 2 ≤ d) :
    ∀ (m : ℕ) (B : PreBackbone ℓ), d ≤ B.edgeDeg (Fin.last ℓ) →
      ENNReal.ofReal (((d - 1 : ℝ) / d) ^ m) ≤
        loopLaw ℓ p B (Fin.last ℓ) {ω | ∀ t ≤ m, (ω t).2 = Fin.last ℓ}
  | 0, B, _ => by
    simp only [pow_zero, ENNReal.ofReal_one]
    rw [← measure_univ (μ := loopLaw ℓ p B (Fin.last ℓ))]
    refine loopLaw_le_of_inter_zero_subset fun ω ⟨_, h0⟩ t ht ↦ ?_
    rw [Nat.le_zero.mp ht, h0]
  | m + 1, B, hBd => by
    let E : Set (ℕ → LoopState ℓ) := {η | ∀ t ≤ m, (η t).2 = Fin.last ℓ}
    have hmono : loopLaw ℓ p B (Fin.last ℓ) ((shift (LoopState ℓ)) ⁻¹' E) ≤
        loopLaw ℓ p B (Fin.last ℓ) {ω | ∀ t ≤ m + 1, (ω t).2 = Fin.last ℓ} :=
      loopLaw_le_of_inter_zero_subset fun ω ⟨hstay, h0⟩ t ht ↦ by
        cases t with
        | zero => rw [h0]
        | succ t => simpa [shift_apply] using hstay t (by omega)
    refine le_trans ?_ hmono
    rw [loopLaw_shift_one p B (Fin.last ℓ) (measurableSet_stayLast ℓ m)]
    let st1 := (B.addLoop (Fin.last ℓ), Fin.last ℓ)
    let st2 := (B, Fin.last ℓ)
    have hne : st1 ≠ st2 := fun h ↦ by
      have := congrArg (fun s : LoopState ℓ ↦ s.1.loops (Fin.last ℓ)) h
      simp only [st1, st2, PreBackbone.loops_addLoop_self] at this; omega
    let f : LoopState ℓ → ℝ≥0∞ := fun s' ↦ loopLaw ℓ p s'.1 s'.2 E
    have hle_ind : ∀ s', ({st1} : Set (LoopState ℓ)).indicator (fun _ ↦ f st1) s' +
        ({st2} : Set (LoopState ℓ)).indicator (fun _ ↦ f st2) s' ≤ f s' := fun s' ↦ by
      by_cases h1 : s' = st1
      · subst h1; simp [hne]
      · by_cases h2 : s' = st2 <;> [subst h2; skip] <;> simp [hne.symm, *]
    have hd_sub : 0 ≤ (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
    have hnn1 : 0 ≤ ((d - 1 : ℝ) / d) * p := mul_nonneg (div_nonneg hd_sub (by positivity)) hp0
    have hnn2 : 0 ≤ ((d - 1 : ℝ) / d) * (1 - p) :=
      mul_nonneg (div_nonneg hd_sub (by positivity)) (sub_nonneg.mpr hp1)
    have hnn_m : 0 ≤ ((d - 1 : ℝ) / d) ^ m := pow_nonneg (div_nonneg hd_sub (by positivity)) m
    have halg : ((d - 1 : ℝ) / d) ^ (m + 1) =
        (((d - 1 : ℝ) / d) * p) * ((d - 1 : ℝ) / d) ^ m +
          (((d - 1 : ℝ) / d) * (1 - p)) * ((d - 1 : ℝ) / d) ^ m := by rw [pow_succ]; ring
    calc ENNReal.ofReal (((d - 1 : ℝ) / d) ^ (m + 1))
      _ = ENNReal.ofReal (((d - 1 : ℝ) / d) * p) * ENNReal.ofReal (((d - 1 : ℝ) / d) ^ m) +
          ENNReal.ofReal (((d - 1 : ℝ) / d) * (1 - p)) *
            ENNReal.ofReal (((d - 1 : ℝ) / d) ^ m) := by
          rw [halg, ENNReal.ofReal_add (mul_nonneg hnn1 hnn_m) (mul_nonneg hnn2 hnn_m),
            ENNReal.ofReal_mul hnn1, ENNReal.ofReal_mul hnn2]
      _ ≤ loopKernel ℓ p (B, Fin.last ℓ) {st1} * f st1 +
          loopKernel ℓ p (B, Fin.last ℓ) {st2} * f st2 :=
          add_le_add (mul_le_mul' (loopKernel_stay_addLoop_ge hℓ hp0 hp1 hd hBd)
              (loopLaw_stay_ge hℓ hp0 hp1 hd m _ (hBd.trans (B.edgeDeg_le_edgeDeg_addLoop _ _))))
            (mul_le_mul' (loopKernel_stay_noAdd_ge hℓ hp0 hp1 hd hBd)
              (loopLaw_stay_ge hℓ hp0 hp1 hd m B hBd))
      _ = ∫⁻ s', ({st1} : Set (LoopState ℓ)).indicator (fun _ ↦ f st1) s' +
            ({st2} : Set (LoopState ℓ)).indicator (fun _ ↦ f st2) s'
            ∂loopKernel ℓ p (B, Fin.last ℓ) := by
          rw [lintegral_add_left (measurable_of_countable _),
            lintegral_indicator_const (DiscreteMeasurableSpace.forall_measurableSet _),
            lintegral_indicator_const (DiscreteMeasurableSpace.forall_measurableSet _),
            mul_comm (f st1), mul_comm (f st2)]
      _ ≤ _ := lintegral_mono hle_ind

private lemma loopLaw_stay_tilt_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (m : ℕ) (B : PreBackbone ℓ),
      ∫⁻ ω, ({ω : ℕ → LoopState ℓ | ∀ t ≤ m, (ω t).2 = Fin.last ℓ}).indicator
          (fun ω ↦ ENNReal.ofReal ((2 / 3 : ℝ) ^ ((ω m).1.loops (Fin.last ℓ)))) ω
          ∂loopLaw ℓ p B (Fin.last ℓ) ≤
        ENNReal.ofReal ((1 - p / 3) ^ m * (2 / 3 : ℝ) ^ (B.loops (Fin.last ℓ)))
  | 0, B => by
    simp only [pow_zero, one_mul]
    have hae : ∀ᵐ ω ∂loopLaw ℓ p B (Fin.last ℓ),
        ({ω : ℕ → LoopState ℓ | ∀ t ≤ 0, (ω t).2 = Fin.last ℓ}).indicator
          (fun ω ↦ ENNReal.ofReal ((2 / 3 : ℝ) ^ ((ω 0).1.loops (Fin.last ℓ)))) ω =
          ENNReal.ofReal ((2 / 3 : ℝ) ^ (B.loops (Fin.last ℓ))) := by
      filter_upwards [loopLaw_ae_zero ℓ p B (Fin.last ℓ)] with ω h0
      rw [indicator_of_mem (fun t ht ↦ by rw [Nat.le_zero.mp ht, h0]), h0]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  | m + 1, B => by
    let gStep : LoopState ℓ → ℝ≥0∞ :=
      fun s ↦ ENNReal.ofReal ((2 / 3 : ℝ) ^ (s.1.loops (Fin.last ℓ)))
    let F (k : ℕ) : (ℕ → LoopState ℓ) → ℝ≥0∞ :=
      ({η | ∀ t ≤ k, (η t).2 = Fin.last ℓ}).indicator fun η ↦ gStep (η k)
    have hFm : Measurable (F m) :=
      ((measurable_of_countable gStep).comp (measurable_pi_apply m)).indicator
        (measurableSet_stayLast ℓ m)
    have hle_sh : ∀ ω, F (m + 1) ω ≤ F m (shift (LoopState ℓ) ω) := fun ω ↦ by
      by_cases h : ω ∈ {η : ℕ → LoopState ℓ | ∀ t ≤ m + 1, (η t).2 = Fin.last ℓ}
      · have hsh : shift (LoopState ℓ) ω ∈ {η : ℕ → LoopState ℓ | ∀ t ≤ m, (η t).2 = Fin.last ℓ} :=
          fun t ht ↦ by simpa [shift_apply] using h (t + 1) (by omega)
        dsimp only [F]; rw [indicator_of_mem h, indicator_of_mem hsh]
        simp [gStep, shift_apply]
      · simp [F, indicator_of_notMem h]
    refine (lintegral_mono hle_sh).trans ?_
    rw [lintegral_shift_loopLaw p B (Fin.last ℓ) hFm, lintegral_loopKernel_of_mem_Icc hp0 hp1]
    have hwalk_bound : ∀ B' : PreBackbone ℓ,
        ∫⁻ s', (∫⁻ η, F m η ∂loopLaw ℓ p s'.1 s'.2) ∂loopWalkStep B' (Fin.last ℓ) ≤
          ENNReal.ofReal ((1 - p / 3) ^ m * (2 / 3 : ℝ) ^ (B'.loops (Fin.last ℓ))) := fun B' ↦ by
      have hpt : ∀ j : Fin (ℓ + 1), ∫⁻ η, F m η ∂loopLaw ℓ p B' j ≤
          ENNReal.ofReal ((1 - p / 3) ^ m * (2 / 3 : ℝ) ^ (B'.loops (Fin.last ℓ))) := fun j ↦ by
        by_cases hj : j = Fin.last ℓ
        · subst hj; exact loopLaw_stay_tilt_le hℓ hp0 hp1 m B'
        · have hae0 : ∀ᵐ η ∂loopLaw ℓ p B' j, F m η = 0 := by
            filter_upwards [loopLaw_ae_zero ℓ p B' j] with η h0
            refine indicator_of_notMem (fun h ↦ hj ?_) _
            have := h 0 (Nat.zero_le m); rwa [h0] at this
          rw [lintegral_congr_ae hae0, lintegral_zero]; exact zero_le
      have hd1 := B'.one_le_edgeDeg hℓ (Fin.last ℓ)
      let c := ENNReal.ofReal ((1 - p / 3) ^ m * (2 / 3 : ℝ) ^ (B'.loops (Fin.last ℓ)))
      have hsum : ∫⁻ s', (∫⁻ η, F m η ∂loopLaw ℓ p s'.1 s'.2) ∂loopWalkStep B' (Fin.last ℓ) ≤
          ∫⁻ _, c ∂loopWalkStep B' (Fin.last ℓ) := by
        rw [lintegral_loopWalkStep, lintegral_loopWalkStep, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact add_le_add (Finset.sum_le_sum fun j _ ↦ mul_le_mul_right (hpt j) _)
          (mul_le_mul_right (hpt _) _)
      simpa [lintegral_const, loopWalkStep_univ] using hsum
    have h1 := hwalk_bound (B.addLoop (Fin.last ℓ))
    simp only [PreBackbone.loops_addLoop_self] at h1
    refine (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right (hwalk_bound B) _)).trans_eq ?_
    have hnn_m : 0 ≤ (1 - p / 3) ^ m := pow_nonneg (by linarith) m
    rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; rw [pow_succ, pow_succ]; ring

private def visitSuccessEvent {ℓ : ℕ} (p : ℝ) (N : ℕ) (ω : ℕ → LoopState ℓ) : Prop :=
  (∀ t ≤ N * (ω 0).1.edgeDeg (Fin.last ℓ), (ω t).2 = Fin.last ℓ) ∧
    (ω (N * (ω 0).1.edgeDeg (Fin.last ℓ))).1.loops (Fin.last ℓ) ≥
      (ω 0).1.loops (Fin.last ℓ) + ⌈p * (ω 0).1.edgeDeg (Fin.last ℓ)⌉₊

private lemma visitSuccessEvent_edgeDeg_mul {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {p₀ p : ℝ}
    (hp : p₀ ≤ p) {N : ℕ} {ω : ℕ → LoopState ℓ} (hvis : visitSuccessEvent p N ω) :
    (1 + p₀) * ((ω 0).1.edgeDeg (Fin.last ℓ) : ℝ) ≤
        ((ω (N * (ω 0).1.edgeDeg (Fin.last ℓ))).1.edgeDeg (Fin.last ℓ) : ℝ) ∧
      loopFirstExit ω ≥ ((N * (ω 0).1.edgeDeg (Fin.last ℓ) : ℕ) : WithTop ℕ) := by
  let d := (ω 0).1.edgeDeg (Fin.last ℓ)
  refine ⟨?_, ?_⟩
  · have hceil : p₀ * d ≤ (⌈p * d⌉₊ : ℝ) :=
      (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg d)).trans (Nat.le_ceil _)
    have hloops : ((ω 0).1.loops (Fin.last ℓ) : ℝ) + ⌈p * d⌉₊ ≤
        ((ω (N * d)).1.loops (Fin.last ℓ) : ℝ) := by exact_mod_cast hvis.2
    have hd_r : (d : ℝ) = 1 + (ω 0).1.loops (Fin.last ℓ) := by
      exact_mod_cast (ω 0).1.edgeDeg_last hℓ
    have hd1_r : ((ω (N * d)).1.edgeDeg (Fin.last ℓ) : ℝ) =
        1 + (ω (N * d)).1.loops (Fin.last ℓ) := by exact_mod_cast (ω (N * d)).1.edgeDeg_last hℓ
    linarith
  · by_contra! hlt
    have hle : loopFirstExit ω ≤ ((N * d - 1 : ℕ) : WithTop ℕ) := by
      cases hfe : loopFirstExit ω with
      | top => rw [hfe] at hlt; exact absurd hlt not_top_lt
      | coe t => rw [hfe] at hlt; exact Nat.cast_le.mpr (Nat.le_pred_of_lt (Nat.cast_lt.mp hlt))
    obtain ⟨t, _, ht_le, hne⟩ := loopFirstExit_le_coe_iff.mp hle
    exact hne ((hvis.1 t (ht_le.trans (Nat.sub_le _ _))).trans (hvis.1 0 (Nat.zero_le _)).symm)

private lemma exists_visitSuccessEvent_ge_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 / 2 ∧
      ∀ {ℓ : ℕ}, 1 ≤ ℓ → ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
        ∀ (B : PreBackbone ℓ), B.IsBackbone →
          ENNReal.ofReal q ≤ loopLaw ℓ p B (Fin.last ℓ) {ω | visitSuccessEvent p 4 ω} := by
  let D₀ := ⌈12 / p₀⌉₊ + 2
  let q : ℝ := min (3 / 1024) ((p₀ / 2) ^ (4 * D₀))
  have hq_pos : 0 < q := lt_min (by norm_num) (pow_pos (by positivity) _)
  have hq_half : q ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hp₀_half_le : p₀ / 2 ≤ 1 := by linarith
  refine ⟨q, hq_pos, hq_half, fun {ℓ} hℓ {p} hp_ge hp1 B hB ↦ ?_⟩
  have hp0 : 0 < p := hp₀.trans_le hp_ge
  let d := B.edgeDeg (Fin.last ℓ)
  have hd2 : 2 ≤ d := hB.two_le_edgeDeg_last hℓ
  by_cases hdD : d < D₀
  · have hq_le : q ≤ (p / 2) ^ (4 * d) := (min_le_right _ _).trans
      ((pow_le_pow_of_le_one (by positivity) hp₀_half_le (by omega)).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) _))
    refine (ENNReal.ofReal_le_ofReal hq_le).trans
      ((loopLaw_stay_allAdd_ge hℓ hp0.le hp1 (4 * d) B hd2).trans ?_)
    have hceil : ⌈p * d⌉₊ ≤ 4 * d :=
      Nat.ceil_le.mpr (by push_cast; nlinarith [show (0 : ℝ) ≤ d by positivity])
    refine loopLaw_le_of_inter_zero_subset fun ω ⟨⟨hstay, hloops⟩, h0⟩ ↦ ?_
    have hd0 : (ω 0).1.edgeDeg (Fin.last ℓ) = d := by rw [h0]
    exact ⟨fun t ht ↦ hstay t (by rwa [hd0] at ht),
      by rw [hd0, show (ω 0).1.loops (Fin.last ℓ) = B.loops (Fin.last ℓ) by rw [h0]]
         exact (Nat.add_le_add_left hceil _).trans hloops⟩
  · have hdD' : D₀ ≤ d := not_lt.mp hdD
    have hpd12 : 12 < p * d := by
      have h1 : 12 / p₀ < (d : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈12 / p₀⌉₊ < d))
      have h2 : 12 < (d : ℝ) * p₀ := (div_lt_iff₀ hp₀).mp h1
      nlinarith [show (0 : ℝ) ≤ d by positivity]
    let Stay : Set (ℕ → LoopState ℓ) := {ω | ∀ t ≤ 4 * d, (ω t).2 = Fin.last ℓ}
    let c := ⌈p * d⌉₊
    have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (by positivity)
    let L := B.loops (Fin.last ℓ)
    let Bad : Set (ℕ → LoopState ℓ) := Stay ∩ {ω | (ω (4 * d)).1.loops (Fin.last ℓ) < L + c}
    have hBad_meas : MeasurableSet Bad := (measurableSet_stayLast ℓ (4 * d)).inter
      (measurableSet_loopCoord (4 * d) (fun s ↦ s.1.loops (Fin.last ℓ) < L + c))
    have hstay_ge : ENNReal.ofReal (1 / 256) ≤ loopLaw ℓ p B (Fin.last ℓ) Stay := by
      have hpow : (1 / 256 : ℝ) ≤ ((d - 1 : ℝ) / d) ^ (4 * d) := by
        have hb := pow_le_pow_left₀ (by norm_num) (one_sub_inv_pow_self_ge hd2) 4
        exact (by norm_num : (1 / 256 : ℝ) = (1 / 4) ^ 4).trans_le
          (hb.trans_eq (by rw [← pow_mul, mul_comm]))
      exact (ENNReal.ofReal_le_ofReal hpow).trans
        (loopLaw_stay_ge hℓ hp0.le hp1 hd2 (4 * d) B le_rfl)
    have hBad_le : loopLaw ℓ p B (Fin.last ℓ) Bad ≤ ENNReal.ofReal (1 / 1024) := by
      have hpt : Bad.indicator (fun _ ↦ ENNReal.ofReal ((2 / 3 : ℝ) ^ (L + (c - 1)))) ≤
          Stay.indicator (fun ω ↦
            ENNReal.ofReal ((2 / 3 : ℝ) ^ ((ω (4 * d)).1.loops (Fin.last ℓ)))) := fun ω ↦ by
        by_cases hb : ω ∈ Bad
        · rw [indicator_of_mem hb, indicator_of_mem hb.1]
          have hlt : (ω (4 * d)).1.loops (Fin.last ℓ) < L + c := hb.2
          exact ENNReal.ofReal_le_ofReal
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        · simp [indicator_of_notMem hb]
      have hmarkov : ENNReal.ofReal ((2 / 3 : ℝ) ^ (L + (c - 1))) *
            loopLaw ℓ p B (Fin.last ℓ) Bad ≤
          ENNReal.ofReal ((1 - p / 3) ^ (4 * d) * (2 / 3 : ℝ) ^ L) := by
        have hl := (lintegral_mono hpt).trans (loopLaw_stay_tilt_le hℓ hp0.le hp1 (4 * d) B)
        rwa [lintegral_indicator_const hBad_meas] at hl
      have hreal_bad : (loopLaw ℓ p B (Fin.last ℓ)).real Bad ≤ 1 / 1024 := by
        have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (by linarith) _) (by positivity)),
          ← measureReal_def, pow_add, mul_assoc] at hr
        have hr2 : (2 / 3 : ℝ) ^ (c - 1) * (loopLaw ℓ p B (Fin.last ℓ)).real Bad ≤
            (1 - p / 3) ^ (4 * d) :=
          le_of_mul_le_mul_left (a := (2 / 3 : ℝ) ^ L) (by linarith) (by positivity)
        have h32 : (loopLaw ℓ p B (Fin.last ℓ)).real Bad ≤
            (3 / 2 : ℝ) ^ (c - 1) * (1 - p / 3) ^ (4 * d) := by
          have hinv : ((2 / 3 : ℝ) ^ (c - 1))⁻¹ = (3 / 2 : ℝ) ^ (c - 1) := by
            rw [← inv_pow]; norm_num
          calc (loopLaw ℓ p B (Fin.last ℓ)).real Bad
            _ = ((2 / 3 : ℝ) ^ (c - 1))⁻¹ *
                  ((2 / 3 : ℝ) ^ (c - 1) * (loopLaw ℓ p B (Fin.last ℓ)).real Bad) := by
                field_simp
            _ ≤ (3 / 2 : ℝ) ^ (c - 1) * (1 - p / 3) ^ (4 * d) := by
                rw [← hinv]; exact mul_le_mul_of_nonneg_left hr2 (by positivity)
        have hexp1 : (3 / 2 : ℝ) ^ (c - 1) ≤ Real.exp (p * d / 2) := by
          have h2 : (3 / 2 : ℝ) ^ (c - 1) ≤ (Real.exp (1 / 2)) ^ (c - 1) :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]) _
          rw [← Real.exp_nat_mul] at h2
          refine h2.trans (Real.exp_le_exp.mpr ?_)
          have hclt : (c : ℝ) < p * d + 1 := Nat.ceil_lt_add_one (by positivity)
          have hsub_c : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
            rw [Nat.cast_sub hc1, Nat.cast_one]
          linarith
        have hexp2 : (1 - p / 3) ^ (4 * d) ≤ Real.exp (-(4 * p * d / 3)) := by
          have h2 : (1 - p / 3) ^ (4 * d) ≤ (Real.exp (-(p / 3))) ^ (4 * d) :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(p / 3))]) _
          rw [← Real.exp_nat_mul] at h2
          exact h2.trans (Real.exp_le_exp.mpr (by push_cast; linarith))
        have hexp10 : Real.exp (-10) ≤ 1 / 1024 := by
          have hp10 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 10
          rw [← Real.exp_nat_mul] at hp10
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by norm_num at hp10 ⊢; exact hp10)
        refine h32.trans ((mul_le_mul hexp1 hexp2 (pow_nonneg (by linarith) _)
          (Real.exp_pos _).le).trans ?_)
        rw [← Real.exp_add]; exact (Real.exp_le_exp.mpr (by linarith)).trans hexp10
      rw [measureReal_def] at hreal_bad
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ Bad)]
      exact ENNReal.ofReal_le_ofReal hreal_bad
    have hdiff_ge : ENNReal.ofReal (3 / 1024) ≤ loopLaw ℓ p B (Fin.last ℓ) (Stay \ Bad) := by
      have hunion : Stay = (Stay \ Bad) ∪ Bad := (sdiff_union_of_subset inter_subset_left).symm
      have hle_sum : loopLaw ℓ p B (Fin.last ℓ) Stay ≤
          loopLaw ℓ p B (Fin.last ℓ) (Stay \ Bad) + ENNReal.ofReal (1 / 1024) := by
        calc loopLaw ℓ p B (Fin.last ℓ) Stay
          _ = loopLaw ℓ p B (Fin.last ℓ) ((Stay \ Bad) ∪ Bad) := by rw [← hunion]
          _ ≤ loopLaw ℓ p B (Fin.last ℓ) (Stay \ Bad) + loopLaw ℓ p B (Fin.last ℓ) Bad :=
              measure_union_le _ _
          _ ≤ _ := add_le_add_right hBad_le _
      have hsplit : ENNReal.ofReal (1 / 256) =
          ENNReal.ofReal (3 / 1024) + ENNReal.ofReal (1 / 1024) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      exact WithTop.le_of_add_le_add_right ENNReal.ofReal_ne_top (hsplit ▸ hstay_ge.trans hle_sum)
    refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hdiff_ge.trans ?_)
    refine loopLaw_le_of_inter_zero_subset fun ω ⟨⟨hstay, hnotbad⟩, h0⟩ ↦ ?_
    have hd0 : (ω 0).1.edgeDeg (Fin.last ℓ) = d := by rw [h0]
    have hge : L + c ≤ (ω (4 * d)).1.loops (Fin.last ℓ) := by
      by_contra! hlt; exact hnotbad ⟨hstay, hlt⟩
    exact ⟨fun t ht ↦ hstay t (by rwa [hd0] at ht),
      by rwa [hd0, show (ω 0).1.loops (Fin.last ℓ) = L by rw [h0]]⟩

/-- **Claim 4.1 (`arXiv:1709.10506`, Section 4.1)**: uniformly for `p ∈ [p₀, 1]` and any
backbone `B` on `{0, ..., ℓ}` (`1 ≤ ℓ`), starting from `(B, Fin.last ℓ)`, with probability at
least `q > 0` (depending only on `p₀`), the visit to `Fin.last ℓ` raises `edgeDeg (Fin.last ℓ)` by
at least `1 + ε * p` before `loopFirstExit`. -/
theorem exists_loopLaw_visit_degree_mul_ge_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1)
    {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    ∃ q : ℝ, 0 < q ∧
      ∀ {ℓ : ℕ}, 1 ≤ ℓ → ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
        ∀ (B : PreBackbone ℓ), B.IsBackbone →
          ENNReal.ofReal q ≤ loopLaw ℓ p B (Fin.last ℓ)
            {ω | ∃ t : ℕ, (t : WithTop ℕ) ≤ loopFirstExit ω ∧
              ((ω t).1.edgeDeg (Fin.last ℓ) : ℝ) ≥
                (1 + ε * p) * (B.edgeDeg (Fin.last ℓ) : ℝ)} := by
  obtain ⟨q, hq, _, hbound⟩ := exists_visitSuccessEvent_ge_uniform hp₀ hp₁
  refine ⟨q, hq, fun {ℓ} hℓ {p} hp_ge hp1 B hB ↦ (hbound hℓ hp_ge hp1 B hB).trans ?_⟩
  refine loopLaw_le_of_inter_zero_subset fun ω ⟨hvis, h0⟩ ↦ ?_
  obtain ⟨hdeg, hfe⟩ := visitSuccessEvent_edgeDeg_mul hℓ (le_refl p) hvis
  have hdeg0 : (ω 0).1.edgeDeg (Fin.last ℓ) = B.edgeDeg (Fin.last ℓ) := by rw [h0]
  refine ⟨4 * B.edgeDeg (Fin.last ℓ), by rwa [← hdeg0], ?_⟩
  rw [hdeg0] at hdeg
  have hp_pos : 0 ≤ p := (hp₀.trans_le hp_ge).le
  exact (mul_le_mul_of_nonneg_right (by linarith [mul_le_of_le_one_left hp_pos hε.2.le])
    (Nat.cast_nonneg _)).trans hdeg

/-- **Claim 4.1 (`arXiv:1709.10506`, eq. (4.7))**, fixed-`p` form. -/
theorem exists_loopLaw_visit_degree_mul_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    ∃ q : ℝ, 0 < q ∧
      ∀ {ℓ : ℕ}, 1 ≤ ℓ → ∀ (B : PreBackbone ℓ), B.IsBackbone →
        ENNReal.ofReal q ≤ loopLaw ℓ p B (Fin.last ℓ)
          {ω | ∃ t : ℕ, (t : WithTop ℕ) ≤ loopFirstExit ω ∧
            ((ω t).1.edgeDeg (Fin.last ℓ) : ℝ) ≥
              (1 + ε * p) * (B.edgeDeg (Fin.last ℓ) : ℝ)} := by
  obtain ⟨q, hq, h⟩ := exists_loopLaw_visit_degree_mul_ge_uniform hp0 hp1 hε
  exact ⟨q, hq, fun hℓ B hB ↦ h hℓ le_rfl hp1 B hB⟩

/-- **Claim 4.1 (`arXiv:1709.10506`, eq. (4.7))**, conditional expectation given `ℱ_{τ_k}`
uniformly for `p ∈ [p₀, 1]`. -/
theorem exists_condExp_visit_degree_mul_ge_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1)
    {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    ∃ q : ℝ, 0 < q ∧
      ∀ {ℓ : ℕ}, 1 ≤ ℓ → ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
        ∀ (B₀ : PreBackbone ℓ), B₀.IsBackbone →
          ∀ (i₀ : Fin (ℓ + 1)) (k : ℕ),
            let E : Set (ℕ → LoopState ℓ) :=
              {ω | ∃ t : ℕ, (t : WithTop ℕ) ≤ loopFirstExit ω ∧
                ((ω t).1.edgeDeg (Fin.last ℓ) : ℝ) ≥
                  (1 + ε * p) * ((ω 0).1.edgeDeg (Fin.last ℓ) : ℝ)}
            ({ω | loopEmbeddedWalk k ω = Fin.last ℓ}).indicator (fun _ ↦ q) ≤ᵐ[loopLaw ℓ p B₀ i₀]
              (loopLaw ℓ p B₀ i₀)[
                ({ω | loopJumpTime k ω ≠ ⊤ ∧ loopEmbeddedWalk k ω = Fin.last ℓ} ∩
                  stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n])
                    (loopJumpTime k) ⁻¹' E).indicator 1
                | (isStoppingTime_loopJumpTime ℓ k).measurableSpace] := by
  obtain ⟨q, hq, hbound⟩ := exists_loopLaw_visit_degree_mul_ge_uniform hp₀ hp₁ hε
  refine ⟨q, hq, fun {ℓ} hℓ {p} hp_ge hp1 B₀ hB₀ i₀ k ↦ ?_⟩
  intro E
  let τ := loopJumpTime k (ℓ := ℓ)
  let hτ := isStoppingTime_loopJumpTime ℓ k
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋃ t : ℕ, {η : ℕ → LoopState ℓ | (t : WithTop ℕ) ≤ loopFirstExit η} ∩
        ((fun η : ℕ → LoopState ℓ ↦ (η t, η 0)) ⁻¹'
          {q | (q.1.1.edgeDeg (Fin.last ℓ) : ℝ) ≥
            (1 + ε * p) * (q.2.1.edgeDeg (Fin.last ℓ) : ℝ)}) := by ext η; simp [E]
    rw [heq]; exact MeasurableSet.iUnion fun t ↦
      ((measurableSet_Ici : MeasurableSet (Set.Ici (t : WithTop ℕ))).preimage
        (isStoppingTime_loopFirstExit ℓ).measurable').inter
      (((measurable_pi_apply t).prodMk (measurable_pi_apply 0))
        (DiscreteMeasurableSpace.forall_measurableSet _))
  have hce := loopLaw_condExp_indicator_stoppedValue_shift p B₀ i₀ hτ hE_meas
  let A : Set (ℕ → LoopState ℓ) := {ω | loopEmbeddedWalk k ω = Fin.last ℓ}
  have hA_meas : MeasurableSet[hτ.measurableSpace] A :=
    (measurable_loopEmbeddedWalk_stopped ℓ k)
      (DiscreteMeasurableSpace.forall_measurableSet ({Fin.last ℓ} : Set (Fin (ℓ + 1))))
  have hS_meas : MeasurableSet ({ω : ℕ → LoopState ℓ | τ ω ≠ ⊤} ∩
      stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ ⁻¹' E) :=
    ((hτ.measurable' (measurableSet_singleton ⊤)).compl).inter
      ((measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
        hτ.measurable') hE_meas)
  have hmul := MeasureTheory.condExp_indicator (μ := loopLaw ℓ p B₀ i₀)
    (m := hτ.measurableSpace)
    ((integrable_const (1 : ℝ)).indicator hS_meas) hA_meas
  have hmatch : A.indicator (({ω | τ ω ≠ ⊤} ∩
      stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ ⁻¹' E).indicator
        (fun _ : ℕ → LoopState ℓ ↦ (1 : ℝ))) =
      ({ω | τ ω ≠ ⊤ ∧ loopEmbeddedWalk k ω = Fin.last ℓ} ∩
        stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ ⁻¹' E).indicator 1 := by
    rw [Set.indicator_indicator]
    have hset : A ∩ ({ω | τ ω ≠ ⊤} ∩ stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ ⁻¹' E) =
        {ω | τ ω ≠ ⊤ ∧ loopEmbeddedWalk k ω = Fin.last ℓ} ∩
          stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ ⁻¹' E := by
      ext ω; simp [A, and_comm, and_assoc]
    rw [hset]; rfl
  have hcond_eq : (loopLaw ℓ p B₀ i₀)[
      ({ω | τ ω ≠ ⊤ ∧ loopEmbeddedWalk k ω = Fin.last ℓ} ∩
        stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ ⁻¹' E).indicator 1
      | hτ.measurableSpace] =ᵐ[loopLaw ℓ p B₀ i₀]
      A.indicator (({ω | τ ω ≠ ⊤}).indicator fun ω ↦
        (loopLaw ℓ p (stoppedValue (fun n (u : ℕ → LoopState ℓ) ↦ u n) τ ω).1
          (stoppedValue (fun n (u : ℕ → LoopState ℓ) ↦ u n) τ ω).2).real E) := by
    rw [← hmatch]; exact hmul.trans (hce.indicator (s := A))
  filter_upwards [hcond_eq, ae_loopJumpTime_ne_top hℓ p B₀ i₀ k,
    ae_loopLaw_isBackbone p hB₀ i₀] with ω hcond hfin hback
  rw [hcond]; change A.indicator (fun _ ↦ q) ω ≤ _
  by_cases hAω : ω ∈ A
  · rw [indicator_of_mem hAω, indicator_of_mem hAω,
      indicator_of_mem (show ω ∈ {u | τ u ≠ ⊤} from hfin)]
    let Bτ := (stoppedValue (fun n (u : ℕ → LoopState ℓ) ↦ u n) τ ω).1
    have hBack_τ : Bτ.IsBackbone := by
      cases hτ_eq : τ ω with
      | top => exact absurd hτ_eq hfin
      | coe t =>
        have : stoppedValue (fun n (u : ℕ → LoopState ℓ) ↦ u n) τ ω = ω t := by
          dsimp only [stoppedValue]; rw [hτ_eq]; rfl
        dsimp only [Bτ]; rw [this]; exact hback t
    have hpos_τ : (stoppedValue (fun n (u : ℕ → LoopState ℓ) ↦ u n) τ ω).2 = Fin.last ℓ := by
      rw [← loopEmbeddedWalk_def]; exact hAω
    rw [hpos_τ, ← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact (hbound hℓ hp_ge hp1 Bτ hBack_τ).trans
      (loopLaw_le_of_inter_zero_subset fun η ⟨⟨t, ht, hd⟩, h0⟩ ↦ ⟨t, ht, by rwa [h0]⟩)
  · simp [hAω]

/-- **Claim 4.1 (`arXiv:1709.10506`, eq. (4.7))**, conditional expectation given `ℱ_{τ_k}`. -/
theorem exists_condExp_visit_degree_mul_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    ∃ q : ℝ, 0 < q ∧
      ∀ {ℓ : ℕ}, 1 ≤ ℓ → ∀ (B₀ : PreBackbone ℓ), B₀.IsBackbone →
        ∀ (i₀ : Fin (ℓ + 1)) (k : ℕ),
          let E : Set (ℕ → LoopState ℓ) :=
            {ω | ∃ t : ℕ, (t : WithTop ℕ) ≤ loopFirstExit ω ∧
              ((ω t).1.edgeDeg (Fin.last ℓ) : ℝ) ≥
                (1 + ε * p) * ((ω 0).1.edgeDeg (Fin.last ℓ) : ℝ)}
          ({ω | loopEmbeddedWalk k ω = Fin.last ℓ}).indicator (fun _ ↦ q) ≤ᵐ[loopLaw ℓ p B₀ i₀]
            (loopLaw ℓ p B₀ i₀)[
              ({ω | loopJumpTime k ω ≠ ⊤ ∧ loopEmbeddedWalk k ω = Fin.last ℓ} ∩
                stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n])
                  (loopJumpTime k) ⁻¹' E).indicator 1
              | (isStoppingTime_loopJumpTime ℓ k).measurableSpace] := by
  obtain ⟨q, hq, h⟩ := exists_condExp_visit_degree_mul_ge_uniform hp0 hp1 hε
  exact ⟨q, hq, fun hℓ B₀ hB₀ i₀ k ↦ h hℓ le_rfl hp1 B₀ hB₀ i₀ k⟩

end Claim41

section Lemma41AndCor41

private lemma loopLaw_etaLoopZero_le_rec {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p₀ p : ℝ} (hp₀ : 0 < p₀)
    (hp_ge : p₀ ≤ p) {q : ℝ} (hq_pos : 0 < q) (hq_half : q ≤ 1 / 2)
    (hq : ∀ B : PreBackbone ℓ, B.IsBackbone →
      ENNReal.ofReal q ≤ loopLaw ℓ p B (Fin.last ℓ) {ω | visitSuccessEvent p 4 ω}) (T : ℕ) :
    ∀ (M w : ℕ) (B₁ : PreBackbone ℓ), B₁.IsBackbone →
      (T : ℝ) < 4 * (1 + p₀) ^ w * (B₁.edgeDeg (Fin.last ℓ) : ℝ) →
      (loopLaw ℓ p B₁ (Fin.last ℓ)).real {ω | etaLoopZero ω ≤ (T : ℕ∞)} ≤
        min 1 (1 - (1 - 1 / (ℓ : ℝ)) ^ M + (1 - q / 2) ^ M * (2 : ℝ) ^ w)
  | 0, w, B₁, _, _ => by
    have hprob : (loopLaw ℓ p B₁ (Fin.last ℓ)).real {ω | etaLoopZero ω ≤ (T : ℕ∞)} ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    refine le_min hprob (hprob.trans ?_)
    simp only [pow_zero, sub_self, zero_add, one_mul]
    exact one_le_pow₀ (by norm_num)
  | M + 1, w, B₁, hB₁, hT => by
    let r : ℝ := 1 - 1 / (ℓ : ℝ)
    let α : ℝ := 1 - q / 2
    have hr_nn : 0 ≤ r := sub_nonneg.mpr (div_le_one_of_le₀
      (by exact_mod_cast (by omega : 1 ≤ ℓ)) (by positivity))
    have hr_le1 : r ≤ 1 := sub_le_self _ (by positivity)
    have hα_nn : 0 ≤ α := by dsimp only [α]; linarith
    let E_T : Set (ℕ → LoopState ℓ) := {ω | etaLoopZero ω ≤ (T : ℕ∞)}
    have hE_T : MeasurableSet E_T := measurableSet_etaLoopZero_le_coe ℓ T
    have hprob1 : (loopLaw ℓ p B₁ (Fin.last ℓ)).real E_T ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    refine le_min hprob1 ?_
    let μ := loopLaw ℓ p B₁ (Fin.last ℓ)
    let d := B₁.edgeDeg (Fin.last ℓ)
    let i_pred : Fin (ℓ + 1) := ⟨ℓ - 1, by omega⟩
    let τ₁ := loopFirstExit (ℓ := ℓ)
    have hτ₁ := isStoppingTime_loopFirstExit ℓ
    let Y₁ := stoppedValue (fun n (w : ℕ → LoopState ℓ) ↦ w n) τ₁
    have hY₁_meas :=
      (Filtration.adapted_piLE (X := fun _ : ℕ ↦ LoopState ℓ)).measurable_stoppedValue hτ₁
    let S_val : Set (ℕ → LoopState ℓ) :=
      {ω | Y₁ ω ∈ {s : LoopState ℓ | s.2 = i_pred ∧ s.1.IsBackbone ∧
        d ≤ s.1.edgeDeg (Fin.last ℓ)}}
    have hS_val : MeasurableSet[hτ₁.measurableSpace] S_val :=
      hY₁_meas (DiscreteMeasurableSpace.forall_measurableSet _)
    let D_succ : Set (ℕ → LoopState ℓ) :=
      {ω | ((4 * d : ℕ) : WithTop ℕ) ≤ τ₁ ω} ∩
        {ω | Y₁ ω ∈ {s : LoopState ℓ | (1 + p₀) * (d : ℝ) ≤ (s.1.edgeDeg (Fin.last ℓ) : ℝ)}}
    have hge_meas : MeasurableSet[hτ₁.measurableSpace] {ω | ((4 * d : ℕ) : WithTop ℕ) ≤ τ₁ ω} := by
      have heq : {ω : ℕ → LoopState ℓ | ((4 * d : ℕ) : WithTop ℕ) ≤ τ₁ ω} =
          (⋃ m < 4 * d, {ω | τ₁ ω = WithTop.some m})ᶜ := by
        ext ω; cases h : τ₁ ω with
        | top => simp [h]
        | coe m =>
          simp only [h, mem_ofPred_eq, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
          exact ⟨fun hle i hi hmi ↦ by
              cases WithTop.coe_injective hmi; have := Nat.cast_le.mp hle; omega,
            fun hall ↦ Nat.cast_le.mpr (by by_contra! hlt; exact hall m hlt rfl)⟩
      rw [heq]
      exact (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
        hτ₁.measurableSet_eq_of_countable' m).compl
    have hD_succ : MeasurableSet[hτ₁.measurableSpace] D_succ :=
      hge_meas.inter (hY₁_meas (DiscreteMeasurableSpace.forall_measurableSet _))
    let A_succ := S_val ∩ D_succ
    let A_fail := S_val \ D_succ
    have hA_succ : MeasurableSet[hτ₁.measurableSpace] A_succ := hS_val.inter hD_succ
    have hA_fail : MeasurableSet[hτ₁.measurableSpace] A_fail := hS_val.diff hD_succ
    let Good₁ := {ω : ℕ → LoopState ℓ |
      ω 0 = (B₁, Fin.last ℓ) ∧ (∀ t : ℕ, LoopValidStep (ω t) (ω (t + 1))) ∧ τ₁ ω ≠ ⊤}
    have hGood₁_ae : ∀ᵐ ω ∂μ, ω ∈ Good₁ :=
      (loopLaw_ae_zero ℓ p B₁ (Fin.last ℓ)).and
        ((ae_loopLaw_loopValidStep p B₁ (Fin.last ℓ)).and
          (ae_loopFirstExit_ne_top (by omega) p B₁ (Fin.last ℓ)))
    have hGood_in_Sval : ∀ ω ∈ Good₁, ω ∈ S_val ∧
        ∀ m : ℕ, τ₁ ω = (m : WithTop ℕ) → (∀ j < m, (ω j).2 = Fin.last ℓ) ∧ 1 ≤ m := by
      intro ω ⟨h0, hstep, hfin⟩
      cases hτ_eq : τ₁ ω with
      | top => exact absurd hτ_eq hfin
      | coe m =>
        have hm1 : 1 ≤ m := by
          have hle : (1 : WithTop ℕ) ≤ τ₁ ω := one_le_loopFirstExit ω
          rw [hτ_eq] at hle; exact Nat.cast_le.mp hle
        have hstay_m : ∀ j < m, (ω j).2 = Fin.last ℓ := fun j hj ↦ by
          rcases eq_or_ne j 0 with rfl | hj0
          · rw [h0]
          · by_contra hne
            have hle : τ₁ ω ≤ (j : WithTop ℕ) := loopFirstExit_le_coe_iff.mpr
              ⟨j, Nat.pos_of_ne_zero hj0, le_rfl, by rwa [h0]⟩
            rw [hτ_eq] at hle; exact not_lt_of_ge (Nat.cast_le.mp hle) hj
        have hne_m : (ω m).2 ≠ Fin.last ℓ := by
          obtain ⟨t, _, htm, hne_t⟩ := loopFirstExit_le_coe_iff.mp (show loopFirstExit ω ≤ m from
            hτ_eq.le)
          rw [h0] at hne_t
          rcases lt_or_eq_of_le htm with hlt | rfl
          · exact absurd (hstay_m t hlt) hne_t
          · exact hne_t
        have hprev : (ω (m - 1)).2 = Fin.last ℓ := hstay_m (m - 1) (by omega)
        have hstep_prev := (hstep (m - 1)).2.2
        rw [Nat.sub_add_cancel hm1, hprev] at hstep_prev
        have hm_pred : (ω m).2 = i_pred := by
          rcases hstep_prev with heq | hpn
          · exact absurd heq hne_m
          · rw [pathNeighbors_last (by omega), Finset.mem_singleton] at hpn; exact hpn
        have hloops_m : ∀ j, B₁.loops j ≤ (ω m).1.loops j := fun j ↦ by
          have h0j : B₁.loops j = (ω 0).1.loops j := by rw [h0]
          exact h0j.trans_le (loopValidStep_loops_mono hstep (Nat.zero_le m) j)
        have hYm : Y₁ ω = ω m := by dsimp only [Y₁, stoppedValue]; rw [hτ_eq]; rfl
        refine ⟨?_, fun m' hm' ↦ ?_⟩
        · change Y₁ ω ∈ {s : LoopState ℓ | s.2 = i_pred ∧ s.1.IsBackbone ∧
            d ≤ s.1.edgeDeg (Fin.last ℓ)}
          rw [hYm]
          exact ⟨hm_pred, hB₁.mono (hloops_m _), B₁.edgeDeg_mono_loops (hloops_m _)⟩
        · cases WithTop.coe_injective hm'; exact ⟨hstay_m, hm1⟩
    let S_succ := A_succ ∩ {ω | τ₁ ω ≠ ⊤}
    let S_fail := A_fail ∩ {ω | τ₁ ω ≠ ⊤}
    have hS_fail_meas : MeasurableSet S_fail :=
      (hτ₁.measurableSpace_le _ hA_fail).inter
        ((hτ₁.measurable' (measurableSet_singleton ⊤)).compl)
    let ps := μ.real S_succ
    let pf := μ.real S_fail
    have hq_le_ps : q ≤ ps := by
      have hvis_sub : {ω | visitSuccessEvent p 4 ω} ∩ Good₁ ⊆ S_succ := by
        intro ω ⟨hvis, hG⟩
        obtain ⟨hSv, _⟩ := hGood_in_Sval ω hG
        obtain ⟨hdeg_mul, hfe_ge⟩ := visitSuccessEvent_edgeDeg_mul (by omega) hp_ge hvis
        have hd0 : (ω 0).1.edgeDeg (Fin.last ℓ) = d := by rw [hG.1]
        rw [hd0] at hdeg_mul hfe_ge
        refine ⟨⟨hSv, hfe_ge, ?_⟩, hG.2.2⟩
        cases hτ_eq : τ₁ ω with
        | top => exact absurd hτ_eq hG.2.2
        | coe m =>
          have hfe_m : ((4 * d : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ) := by
            change ((4 * d : ℕ) : WithTop ℕ) ≤ τ₁ ω at hfe_ge; rwa [hτ_eq] at hfe_ge
          have h4m : 4 * d ≤ m := Nat.cast_le.mp hfe_m
          have hYm : Y₁ ω = ω m := by dsimp only [Y₁, stoppedValue]; rw [hτ_eq]; rfl
          change (1 + p₀) * (d : ℝ) ≤ ((Y₁ ω).1.edgeDeg (Fin.last ℓ) : ℝ)
          rw [hYm]
          have hmon : (ω (4 * d)).1.edgeDeg (Fin.last ℓ) ≤ (ω m).1.edgeDeg (Fin.last ℓ) :=
            (ω (4 * d)).1.edgeDeg_mono_loops (loopValidStep_loops_mono hG.2.1 h4m _)
          exact hdeg_mul.trans (by exact_mod_cast hmon)
      have hnull : μ ({ω | visitSuccessEvent p 4 ω} \ Good₁) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) (ae_iff.mp hGood₁_ae)
      have hm : ENNReal.ofReal q ≤ μ S_succ :=
        (hq B₁ hB₁).trans (((measure_le_inter_add_sdiff μ _ Good₁).trans_eq
          (by rw [hnull, add_zero])).trans (measure_mono hvis_sub))
      have hr := ENNReal.toReal_mono (measure_ne_top _ S_succ) hm
      rwa [ENNReal.toReal_ofReal hq_pos.le, ← measureReal_def] at hr
    have hdisj_sf : Disjoint S_succ S_fail :=
      Set.disjoint_left.mpr fun _ ⟨⟨_, hD⟩, _⟩ ⟨⟨_, hnD⟩, _⟩ ↦ hnD hD
    have hps_pf : ps + pf ≤ 1 := by
      rw [show ps + pf = μ.real (S_succ ∪ S_fail) from
          (measureReal_union hdisj_sf hS_fail_meas).symm, measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    let H_fn (w' : ℕ) : ℝ := min 1 (1 - r ^ M + α ^ M * (2 : ℝ) ^ w')
    have hH_nn : ∀ w', 0 ≤ H_fn w' := fun w' ↦ le_min zero_le_one
      (add_nonneg (sub_nonneg.mpr (pow_le_one₀ hr_nn hr_le1))
        (mul_nonneg (pow_nonneg hα_nn M) (by positivity)))
    have hH_le1 : ∀ w', H_fn w' ≤ 1 := fun _ ↦ min_le_left _ _
    have hH_step : ∀ w',
        1 / (ℓ : ℝ) + r * H_fn w' ≤ 1 - r ^ (M + 1) + r * α ^ M * (2 : ℝ) ^ w' := by
      intro w'
      have hmin : H_fn w' ≤ 1 - r ^ M + α ^ M * (2 : ℝ) ^ w' := min_le_right _ _
      have h1 : 1 / (ℓ : ℝ) + r * (1 - r ^ M + α ^ M * (2 : ℝ) ^ w') =
          1 - r ^ (M + 1) + r * α ^ M * (2 : ℝ) ^ w' := by
        dsimp only [r]; rw [pow_succ]; ring
      linarith [mul_le_mul_of_nonneg_left hmin hr_nn]
    let c_fail : ℝ := 1 / (ℓ : ℝ) + r * H_fn w
    have hc_fail_nn : 0 ≤ c_fail := add_nonneg (by positivity) (mul_nonneg hr_nn (hH_nn w))
    have hfail_bound : μ.real (S_fail ∩
        stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₁ ⁻¹' E_T) ≤ c_fail * pf :=
      loopLaw_inter_shift_real_le p B₁ (Fin.last ℓ) hτ₁ hA_fail hE_T hc_fail_nn
        fun ω ⟨⟨hSv, _⟩, _⟩ ↦ by
          rw [hSv.1]
          exact loopLaw_predLast_hitZero_le hℓ p T hSv.2.1 (hH_nn w) (hH_le1 w) fun B₂ hB₂ hd₂ ↦
            loopLaw_etaLoopZero_le_rec hℓ hp₀ hp_ge hq_pos hq_half hq T M w B₂ hB₂
              (hT.trans_le (mul_le_mul_of_nonneg_left
                (by exact_mod_cast hSv.2.2.trans hd₂) (by positivity)))
    have hnull_ET : μ (E_T \ Good₁) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) (ae_iff.mp hGood₁_ae)
    have hET_shift : ∀ ω ∈ E_T ∩ Good₁,
        ω ∈ (S_succ ∪ S_fail) ∧
          stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₁ ω ∈ E_T ∧
          (w = 0 → ω ∈ S_fail) := by
      intro ω ⟨hET, hG⟩
      obtain ⟨hSv, hm_prop⟩ := hGood_in_Sval ω hG
      obtain ⟨t₀, _, htT, ht0⟩ := etaLoopZero_le_coe_iff.mp hET
      cases hτ_eq : τ₁ ω with
      | top => exact absurd hτ_eq hG.2.2
      | coe m =>
        obtain ⟨hstay_m, _⟩ := hm_prop m hτ_eq
        have hYm : Y₁ ω = ω m := by dsimp only [Y₁, stoppedValue]; rw [hτ_eq]; rfl
        have hm_pred : (ω m).2 = i_pred := by rw [← hYm]; exact hSv.1
        have hm_lt_t0 : m < t₀ := by
          rcases lt_trichotomy t₀ m with hlt | rfl | hgt
          · have hlast := hstay_m t₀ hlt
            have : (ω t₀).2.1 = ℓ := by rw [hlast, Fin.val_last]
            omega
          · have : (ω t₀).2.1 = ℓ - 1 := by rw [hm_pred]
            omega
          · exact hgt
        have hin_sh : stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₁ ω ∈ E_T := by
          have hsv : stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₁ ω =
              (shift (LoopState ℓ))^[m] ω := by dsimp only [stoppedValue]; rw [hτ_eq]; rfl
          change etaLoopZero _ ≤ (T : ℕ∞)
          rw [hsv, etaLoopZero_le_coe_iff]
          refine ⟨t₀ - m, by omega, by omega, ?_⟩
          simp only [shift_iterate_apply, Nat.sub_add_cancel hm_lt_t0.le]; exact ht0
        have hor : ω ∈ S_succ ∪ S_fail := by
          by_cases hD : ω ∈ D_succ
          · exact Or.inl ⟨⟨hSv, hD⟩, hG.2.2⟩
          · exact Or.inr ⟨⟨hSv, hD⟩, hG.2.2⟩
        refine ⟨hor, hin_sh, fun hw0 ↦ ⟨⟨hSv, fun hD ↦ ?_⟩, hG.2.2⟩⟩
        have h4m : 4 * d ≤ m := by
          have hge : ((4 * d : ℕ) : WithTop ℕ) ≤ τ₁ ω := hD.1
          rw [hτ_eq] at hge; exact Nat.cast_le.mp hge
        have hT4 : (T : ℝ) < 4 * (d : ℝ) := by simpa [hw0] using hT
        have hTd : T < 4 * d := by exact_mod_cast hT4
        omega
    cases w with
    | zero =>
      have hsub0 : E_T ∩ Good₁ ⊆
          S_fail ∩ stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₁ ⁻¹' E_T :=
        fun ω hω ↦ ⟨(hET_shift ω hω).2.2 rfl, (hET_shift ω hω).2.1⟩
      have hm0 : μ E_T ≤ μ (S_fail ∩
          stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₁ ⁻¹' E_T) :=
        ((measure_le_inter_add_sdiff μ E_T Good₁).trans_eq (by rw [hnull_ET, add_zero])).trans
          (measure_mono hsub0)
      have hr0 : μ.real E_T ≤ c_fail * pf :=
        (ENNReal.toReal_mono (measure_ne_top _ _) hm0).trans hfail_bound
      have hc_le : c_fail ≤ 1 - r ^ (M + 1) + r * α ^ M := by
        have h := hH_step 0; rw [pow_zero, mul_one] at h; exact h
      have hpf_nn : 0 ≤ pf := measureReal_nonneg
      have hpf_le_α : pf ≤ α := by dsimp only [α]; linarith
      have hpf_le1 : pf ≤ 1 := by linarith [show 0 ≤ ps from measureReal_nonneg]
      have h1mr_nn : 0 ≤ 1 - r ^ (M + 1) := sub_nonneg.mpr (pow_le_one₀ hr_nn hr_le1)
      have hrpf_le : r * pf ≤ α :=
        (mul_le_of_le_one_left hpf_nn hr_le1).trans hpf_le_α
      calc μ.real E_T
        _ ≤ (1 - r ^ (M + 1) + r * α ^ M) * pf :=
            hr0.trans (mul_le_mul_of_nonneg_right hc_le hpf_nn)
        _ = (1 - r ^ (M + 1)) * pf + (r * pf) * α ^ M := by ring
        _ ≤ (1 - r ^ (M + 1)) * 1 + α * α ^ M :=
            add_le_add (mul_le_mul_of_nonneg_left hpf_le1 h1mr_nn)
              (mul_le_mul_of_nonneg_right hrpf_le (pow_nonneg hα_nn M))
        _ = 1 - r ^ (M + 1) + α ^ (M + 1) * (2 : ℝ) ^ 0 := by
            rw [pow_zero, mul_one, mul_one, ← pow_succ']
    | succ w' =>
      let c_succ : ℝ := 1 / (ℓ : ℝ) + r * H_fn w'
      have hc_succ_nn : 0 ≤ c_succ := add_nonneg (by positivity) (mul_nonneg hr_nn (hH_nn w'))
      have hsucc_bound : μ.real (S_succ ∩
          stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₁ ⁻¹' E_T) ≤ c_succ * ps :=
        loopLaw_inter_shift_real_le p B₁ (Fin.last ℓ) hτ₁ hA_succ hE_T hc_succ_nn
          fun ω ⟨⟨hSv, hD⟩, _⟩ ↦ by
            rw [hSv.1]
            exact loopLaw_predLast_hitZero_le hℓ p T hSv.2.1 (hH_nn w') (hH_le1 w')
              fun B₂ hB₂ hd₂ ↦
                loopLaw_etaLoopZero_le_rec hℓ hp₀ hp_ge hq_pos hq_half hq T M w' B₂ hB₂ (by
                  have hd_B2 : (1 + p₀) * (d : ℝ) ≤ (B₂.edgeDeg (Fin.last ℓ) : ℝ) :=
                    hD.2.trans (by exact_mod_cast hd₂)
                  have hmul := mul_le_mul_of_nonneg_left hd_B2
                    (show (0 : ℝ) ≤ 4 * (1 + p₀) ^ w' by positivity)
                  exact hT.trans_le (by rw [pow_succ] at *; linarith))
      have hsub1 : E_T ∩ Good₁ ⊆
          (S_succ ∩ stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₁ ⁻¹' E_T) ∪
            (S_fail ∩ stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₁ ⁻¹' E_T) := by
        intro ω hω
        rcases (hET_shift ω hω).1 with hs | hf
        · exact Or.inl ⟨hs, (hET_shift ω hω).2.1⟩
        · exact Or.inr ⟨hf, (hET_shift ω hω).2.1⟩
      have hm1 : μ E_T ≤ μ ((S_succ ∩
            stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₁ ⁻¹' E_T) ∪
          (S_fail ∩ stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₁ ⁻¹' E_T)) :=
        ((measure_le_inter_add_sdiff μ E_T Good₁).trans_eq (by rw [hnull_ET, add_zero])).trans
          (measure_mono hsub1)
      have hr1 : μ.real E_T ≤ c_succ * ps + c_fail * pf :=
        ((ENNReal.toReal_mono (measure_ne_top _ _) hm1).trans (measureReal_union_le _ _)).trans
          (add_le_add hsucc_bound hfail_bound)
      have hc_s : c_succ ≤ 1 - r ^ (M + 1) + r * α ^ M * (2 : ℝ) ^ w' := hH_step w'
      have hc_f : c_fail ≤ 1 - r ^ (M + 1) + r * α ^ M * (2 : ℝ) ^ (w' + 1) := hH_step (w' + 1)
      have hps_nn : 0 ≤ ps := measureReal_nonneg
      have hpf_nn : 0 ≤ pf := measureReal_nonneg
      have h1mr_nn : 0 ≤ 1 - r ^ (M + 1) := sub_nonneg.mpr (pow_le_one₀ hr_nn hr_le1)
      have h2pf_ps : ps + 2 * pf ≤ 2 * α := by dsimp only [α]; linarith
      have hr_2pf_ps : r * (ps + 2 * pf) ≤ 2 * α :=
        (mul_le_of_le_one_left (by positivity) hr_le1).trans h2pf_ps
      calc μ.real E_T
        _ ≤ (1 - r ^ (M + 1) + r * α ^ M * (2 : ℝ) ^ w') * ps +
            (1 - r ^ (M + 1) + r * α ^ M * (2 : ℝ) ^ (w' + 1)) * pf :=
            hr1.trans (add_le_add (mul_le_mul_of_nonneg_right hc_s hps_nn)
              (mul_le_mul_of_nonneg_right hc_f hpf_nn))
        _ = (1 - r ^ (M + 1)) * (ps + pf) +
            (r * (ps + 2 * pf)) * (α ^ M * (2 : ℝ) ^ w') := by rw [pow_succ]; ring
        _ ≤ (1 - r ^ (M + 1)) * 1 + (2 * α) * (α ^ M * (2 : ℝ) ^ w') :=
            add_le_add (mul_le_mul_of_nonneg_left hps_pf h1mr_nn)
              (mul_le_mul_of_nonneg_right hr_2pf_ps
                (mul_nonneg (pow_nonneg hα_nn M) (by positivity)))
        _ = 1 - r ^ (M + 1) + α ^ (M + 1) * (2 : ℝ) ^ (w' + 1) := by
            rw [pow_succ, pow_succ]; ring

/-- **Lemma 4.1 (`arXiv:1709.10506`, `\label{lemma:xlooptime}`)**: for any `0 < p₀ ≤ 1`, there
exist constants `c₁, c₂ > 0` depending only on `p₀` such that uniformly for all `p ∈ [p₀, 1]`,
all `ℓ ≥ 1`, all backbones `B₀ : PreBackbone ℓ`, and all `K : ℕ`,
`ℙ_ℓ(η^loop_0 ≤ e^K) ≤ 1 - (1 - 1 / (2 ℓ))^{c₂ K} + e^{-c₁ K}`. -/
theorem exists_loopLaw_etaLoopZero_le_exp_le_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {ℓ : ℕ}, 1 ≤ ℓ → ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
        ∀ (B₀ : PreBackbone ℓ), B₀.IsBackbone → ∀ (K : ℕ),
          (loopLaw ℓ p B₀ (Fin.last ℓ)).real
              {ω | ENat.toENNReal (etaLoopZero ω) ≤ ENNReal.ofReal (Real.exp (K : ℝ))} ≤
            1 - (1 - 1 / (2 * (ℓ : ℝ))) ^ (c₂ * (K : ℝ)) + Real.exp (-c₁ * (K : ℝ)) := by
  obtain ⟨q, hq_pos, hq_half, hq_bound⟩ := exists_visitSuccessEvent_ge_uniform hp₀ hp₁
  let W₁ : ℕ := ⌈3 / p₀⌉₊ + 1
  let m₀ : ℕ := ⌈2 * ((W₁ : ℝ) + 1) / q⌉₊ + 1
  have hm₀_pos : 1 ≤ m₀ := by omega
  let c₁ : ℝ := 1
  let c₂ : ℝ := (3 * m₀ : ℝ)
  refine ⟨c₁, c₂, by norm_num, by positivity, fun {ℓ} hℓ {p} hp_ge hp1 B₀ hB₀ K ↦ ?_⟩
  let T : ℕ := ⌊Real.exp (K : ℝ)⌋₊
  have hev : {ω : ℕ → LoopState ℓ |
      ENat.toENNReal (etaLoopZero ω) ≤ ENNReal.ofReal (Real.exp (K : ℝ))} =
      {ω | etaLoopZero ω ≤ (T : ℕ∞)} := by
    ext ω; simp only [mem_ofPred_eq]
    rw [etaLoopZero_toENNReal_le_ofReal_iff (Real.exp_pos _).le,
      etaLoopZero_le_floor_iff (Real.exp_pos _).le]
  rw [hev]
  have hprob1 : (loopLaw ℓ p B₀ (Fin.last ℓ)).real {ω | etaLoopZero ω ≤ (T : ℕ∞)} ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hexp_m1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have h12 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (Real.exp (-1 / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) h12 2
    rw [← Real.exp_nat_mul] at hsq
    exact (by norm_num : (1 / 4 : ℝ) = (1 / 2) ^ 2).trans_le
      (hsq.trans_eq (by congr 1; norm_num))
  have hexp1_le4 : Real.exp 1 ≤ 4 := by
    rw [Real.exp_neg] at hexp_m1
    have hinv := inv_anti₀ (by norm_num) hexp_m1
    simpa using hinv
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · have hrpow_eq : ((1 - 1 / (2 * ((1 : ℕ) : ℝ))) : ℝ) ^ (c₂ * (K : ℝ)) =
        (1 / 2 : ℝ) ^ (3 * m₀ * K) := by
      have hcast : c₂ * (K : ℝ) = ((3 * m₀ * K : ℕ) : ℝ) := by dsimp only [c₂]; push_cast; ring
      rw [hcast, Real.rpow_natCast]; congr 1; norm_num
    rw [hrpow_eq]
    have hpow_le : (1 / 2 : ℝ) ^ (3 * m₀ * K) ≤ Real.exp (-c₁ * (K : ℝ)) := by
      have h3m : (1 / 2 : ℝ) ^ (3 * m₀) ≤ 1 / 4 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ 3 * m₀)).trans_eq
          (by norm_num)
      calc (1 / 2 : ℝ) ^ (3 * m₀ * K)
        _ = ((1 / 2 : ℝ) ^ (3 * m₀)) ^ K := pow_mul _ _ _
        _ ≤ (Real.exp (-1)) ^ K := pow_le_pow_left₀ (by norm_num) (h3m.trans hexp_m1) K
        _ = Real.exp (-c₁ * (K : ℝ)) := by rw [← Real.exp_nat_mul]; dsimp only [c₁]; ring_nf
    linarith
  · have hℓ2' : 2 ≤ ℓ := hℓ2
    have hW1_4 : 4 ≤ (1 + p₀) ^ W₁ := by
      have hb := one_add_mul_le_pow (by linarith : -2 ≤ p₀) W₁
      have hceil : 3 / p₀ ≤ (W₁ : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp only [W₁]; push_cast; linarith)
      have hm : 3 ≤ p₀ * (W₁ : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hceil hp₀.le
        rwa [mul_div_cancel₀ _ hp₀.ne'] at h
      linarith
    have hT_lt : (T : ℝ) < 4 * (1 + p₀) ^ (W₁ * K) * (B₀.edgeDeg (Fin.last ℓ) : ℝ) := by
      have hfl : (T : ℝ) ≤ Real.exp (K : ℝ) := Nat.floor_le (Real.exp_pos _).le
      have hexpK : Real.exp (K : ℝ) ≤ (1 + p₀) ^ (W₁ * K) := by
        calc Real.exp (K : ℝ)
          _ = (Real.exp 1) ^ K := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ 4 ^ K := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_le4 K
          _ ≤ ((1 + p₀) ^ W₁) ^ K := pow_le_pow_left₀ (by norm_num) hW1_4 K
          _ = (1 + p₀) ^ (W₁ * K) := (pow_mul _ _ _).symm
      have hd2 : (2 : ℝ) ≤ B₀.edgeDeg (Fin.last ℓ) := by
        exact_mod_cast hB₀.two_le_edgeDeg_last (by omega)
      have hpos_pow : 0 < (1 + p₀) ^ (W₁ * K) := by positivity
      nlinarith
    have hrec := (loopLaw_etaLoopZero_le_rec hℓ2' hp₀ hp_ge hq_pos hq_half
      (fun B hB ↦ hq_bound (by omega) hp_ge hp1 B hB) T (m₀ * K) (W₁ * K) B₀ hB₀ hT_lt).trans
      (min_le_right _ _)
    refine hrec.trans (add_le_add ?_ ?_)
    · let u : ℝ := 1 - 1 / (2 * (ℓ : ℝ))
      let r : ℝ := 1 - 1 / (ℓ : ℝ)
      have hu_eq : u ^ (c₂ * (K : ℝ)) = (u ^ 3) ^ (m₀ * K) := by
        have hcast : c₂ * (K : ℝ) = ((3 * (m₀ * K) : ℕ) : ℝ) := by
          dsimp only [c₂]; push_cast; ring
        rw [hcast, Real.rpow_natCast, pow_mul]
      rw [hu_eq]
      have hx_pos : 0 < 1 / (2 * (ℓ : ℝ)) := by positivity
      have hx_le : 1 / (2 * (ℓ : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [show (2 : ℝ) ≤ ℓ by exact_mod_cast hℓ2']
      have hu3_le : u ^ 3 ≤ r := by
        let x := 1 / (2 * (ℓ : ℝ))
        have hr_x : r = 1 - 2 * x := by dsimp only [r, x]; field_simp
        change (1 - x) ^ 3 ≤ r; rw [hr_x]
        have hdiff : 1 - 2 * x - (1 - x) ^ 3 = x * (1 - 3 * x + x ^ 2) := by ring
        nlinarith [sq_nonneg x]
      have hu_nn : 0 ≤ u := by dsimp only [u]; linarith
      exact sub_le_sub_left (pow_le_pow_left₀ (pow_nonneg hu_nn 3) hu3_le _) 1
    · let α : ℝ := 1 - q / 2
      have hα_m0 : α ^ m₀ * (2 : ℝ) ^ W₁ ≤ Real.exp (-1) := by
        have h1 : α ^ m₀ ≤ Real.exp (-(m₀ : ℝ) * (q / 2)) := by
          have ha : α ≤ Real.exp (-(q / 2)) := by
            dsimp only [α]; linarith [Real.add_one_le_exp (-(q / 2))]
          exact (pow_le_pow_left₀ (by dsimp only [α]; linarith) ha m₀).trans_eq
            (by rw [← Real.exp_nat_mul]; ring_nf)
        have h2 : (2 : ℝ) ^ W₁ ≤ Real.exp (W₁ : ℝ) := by
          have hb : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          exact (pow_le_pow_left₀ (by norm_num) hb W₁).trans_eq
            (by rw [← Real.exp_nat_mul, mul_one])
        have hm0_ge : 2 * ((W₁ : ℝ) + 1) / q ≤ (m₀ : ℝ) :=
          (Nat.le_ceil _).trans (by dsimp only [m₀]; push_cast; linarith)
        have hmq : (W₁ : ℝ) + 1 ≤ (m₀ : ℝ) * (q / 2) := by
          have hm := mul_le_mul_of_nonneg_right hm0_ge (by positivity : 0 ≤ q / 2)
          have hsimp : 2 * ((W₁ : ℝ) + 1) / q * (q / 2) = (W₁ : ℝ) + 1 := by
            field_simp [hq_pos.ne']
          linarith
        calc α ^ m₀ * (2 : ℝ) ^ W₁
          _ ≤ Real.exp (-(m₀ : ℝ) * (q / 2)) * Real.exp (W₁ : ℝ) :=
              mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
          _ = Real.exp (-(m₀ : ℝ) * (q / 2) + (W₁ : ℝ)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      calc α ^ (m₀ * K) * (2 : ℝ) ^ (W₁ * K)
        _ = (α ^ m₀ * (2 : ℝ) ^ W₁) ^ K := by rw [pow_mul, pow_mul, ← mul_pow]
        _ ≤ (Real.exp (-1)) ^ K :=
            pow_le_pow_left₀ (mul_nonneg (pow_nonneg (by dsimp only [α]; linarith) _)
              (by positivity)) hα_m0 K
        _ = Real.exp (-c₁ * (K : ℝ)) := by rw [← Real.exp_nat_mul]; dsimp only [c₁]; ring_nf

/-- **Lemma 4.1 (`arXiv:1709.10506`, `\label{lemma:xlooptime}`)**, fixed-`p` and trajectory-witness
form. -/
theorem exists_loopLaw_etaLoopZero_le_exp_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {ℓ : ℕ}, 1 ≤ ℓ → ∀ (B₀ : PreBackbone ℓ), B₀.IsBackbone → ∀ (K : ℕ),
        (loopLaw ℓ p B₀ (Fin.last ℓ)).real
            {ω | ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ Real.exp (K : ℝ) ∧ (ω t).2.1 = 0} ≤
          1 - (1 - 1 / (2 * (ℓ : ℝ))) ^ (c₂ * (K : ℝ)) + Real.exp (-c₁ * (K : ℝ)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := exists_loopLaw_etaLoopZero_le_exp_le_uniform hp0 hp1
  refine ⟨c₁, c₂, hc₁, hc₂, fun {ℓ} hℓ B₀ hB₀ K ↦ ?_⟩
  have heq : {ω : ℕ → LoopState ℓ |
      ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ Real.exp (K : ℝ) ∧ (ω t).2.1 = 0} =
      {ω | ENat.toENNReal (etaLoopZero ω) ≤ ENNReal.ofReal (Real.exp (K : ℝ))} := by
    ext ω; exact (etaLoopZero_toENNReal_le_ofReal_iff (Real.exp_pos _).le).symm
  rw [heq]; exact h hℓ le_rfl hp1 B₀ hB₀ K

/-- **Corollary 4.1 (`arXiv:1709.10506`, `\label{cor:xlooptime}`)**: uniformly for `p ∈ [p₀, 1]`
(`0 < p₀ ≤ 1`), there exists `C > 0` depending only on `p₀` such that for all `ℓ ≥ 1` and any
backbone `B₀ : PreBackbone ℓ`, `ℙ_ℓ(η^loop_0 ≤ e^{√ℓ}) ≤ C / √ℓ`. -/
theorem exists_loopLaw_etaLoopZero_le_exp_sqrt_le_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ℓ : ℕ}, 1 ≤ ℓ → ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
        ∀ (B₀ : PreBackbone ℓ), B₀.IsBackbone →
          (loopLaw ℓ p B₀ (Fin.last ℓ)).real
              {ω | ENat.toENNReal (etaLoopZero ω) ≤
                ENNReal.ofReal (Real.exp (Real.sqrt (ℓ : ℝ)))} ≤
            C / Real.sqrt (ℓ : ℝ) := by
  obtain ⟨c₁, c₂, hc₁, _, hlem⟩ := exists_loopLaw_etaLoopZero_le_exp_le_uniform hp₀ hp₁
  let N₂ : ℕ := ⌈c₂⌉₊
  let C : ℝ := 2 * (N₂ : ℝ) + 1 / c₁
  refine ⟨C, by positivity, fun {ℓ} hℓ {p} hp_ge hp1 B₀ hB₀ ↦ ?_⟩
  let K : ℕ := ⌈Real.sqrt (ℓ : ℝ)⌉₊
  have hsqrt_ge1 : 1 ≤ Real.sqrt (ℓ : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hℓ)
  have hsqrt_pos : 0 < Real.sqrt (ℓ : ℝ) := by positivity
  have hK_ge : Real.sqrt (ℓ : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 2 * Real.sqrt (ℓ : ℝ) := by
    have hlt : (K : ℝ) < Real.sqrt (ℓ : ℝ) + 1 := Nat.ceil_lt_add_one hsqrt_pos.le
    linarith
  have hsub : {ω : ℕ → LoopState ℓ |
      ENat.toENNReal (etaLoopZero ω) ≤ ENNReal.ofReal (Real.exp (Real.sqrt (ℓ : ℝ)))} ⊆
      {ω | ENat.toENNReal (etaLoopZero ω) ≤ ENNReal.ofReal (Real.exp (K : ℝ))} :=
    fun ω hω ↦ hω.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hK_ge))
  have hmono : (loopLaw ℓ p B₀ (Fin.last ℓ)).real
        {ω | ENat.toENNReal (etaLoopZero ω) ≤ ENNReal.ofReal (Real.exp (Real.sqrt (ℓ : ℝ)))} ≤
      (loopLaw ℓ p B₀ (Fin.last ℓ)).real
        {ω | ENat.toENNReal (etaLoopZero ω) ≤ ENNReal.ofReal (Real.exp (K : ℝ))} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  refine (hmono.trans (hlem hℓ hp_ge hp1 B₀ hB₀ K)).trans ?_
  let u : ℝ := 1 - 1 / (2 * (ℓ : ℝ))
  have hu_pos : 0 < u := by
    have hle : 1 / (2 * (ℓ : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [show (1 : ℝ) ≤ ℓ by exact_mod_cast hℓ]
    dsimp only [u]; linarith
  have hu_le1 : u ≤ 1 := sub_le_self _ (by positivity)
  have hterm1 : 1 - u ^ (c₂ * (K : ℝ)) ≤ 2 * (N₂ : ℝ) / Real.sqrt (ℓ : ℝ) := by
    have hexp_le : c₂ * (K : ℝ) ≤ ((N₂ * K : ℕ) : ℝ) := by
      push_cast; exact mul_le_mul_of_nonneg_right (Nat.le_ceil c₂) (Nat.cast_nonneg K)
    have hrpow : u ^ (N₂ * K) ≤ u ^ (c₂ * (K : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 hexp_le
    have hbern : 1 - ((N₂ * K : ℕ) : ℝ) / (2 * (ℓ : ℝ)) ≤ u ^ (N₂ * K) := by
      have hb := one_add_mul_le_pow (show -2 ≤ -(1 / (2 * (ℓ : ℝ))) by linarith) (N₂ * K)
      simpa [u, sub_eq_add_neg, div_eq_mul_inv, mul_comm] using hb
    have h1 : 1 - u ^ (c₂ * (K : ℝ)) ≤ ((N₂ : ℝ) * (K : ℝ)) / (2 * (ℓ : ℝ)) := by
      push_cast at hbern; linarith
    refine h1.trans ?_
    have hℓ_sq : (ℓ : ℝ) = Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg ℓ)).symm
    rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
    have hm1 : (N₂ : ℝ) * (K : ℝ) * Real.sqrt (ℓ : ℝ) ≤
        (N₂ : ℝ) * (2 * Real.sqrt (ℓ : ℝ)) * Real.sqrt (ℓ : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hK_le (Nat.cast_nonneg N₂)) hsqrt_pos.le
    have hm2 : (N₂ : ℝ) * (2 * Real.sqrt (ℓ : ℝ)) * Real.sqrt (ℓ : ℝ) =
        2 * (N₂ : ℝ) * (ℓ : ℝ) := by
      calc (N₂ : ℝ) * (2 * Real.sqrt (ℓ : ℝ)) * Real.sqrt (ℓ : ℝ)
        _ = 2 * (N₂ : ℝ) * (Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) := by ring
        _ = 2 * (N₂ : ℝ) * (ℓ : ℝ) := by rw [← hℓ_sq]
    linarith [show (0 : ℝ) ≤ (N₂ : ℝ) * (ℓ : ℝ) by positivity]
  have hterm2 : Real.exp (-c₁ * (K : ℝ)) ≤ (1 / c₁) / Real.sqrt (ℓ : ℝ) := by
    have hexp_ge : c₁ * Real.sqrt (ℓ : ℝ) ≤ Real.exp (c₁ * (K : ℝ)) := by
      have h1 : c₁ * Real.sqrt (ℓ : ℝ) ≤ c₁ * (K : ℝ) + 1 :=
        by nlinarith [mul_le_mul_of_nonneg_left hK_ge hc₁.le]
      exact h1.trans (Real.add_one_le_exp (c₁ * (K : ℝ)))
    rw [show -c₁ * (K : ℝ) = -(c₁ * (K : ℝ)) by ring, Real.exp_neg,
      show (1 / c₁) / Real.sqrt (ℓ : ℝ) = (c₁ * Real.sqrt (ℓ : ℝ))⁻¹ by field_simp [hc₁.ne']]
    exact inv_anti₀ (by positivity) hexp_ge
  calc 1 - u ^ (c₂ * (K : ℝ)) + Real.exp (-c₁ * (K : ℝ))
    _ ≤ 2 * (N₂ : ℝ) / Real.sqrt (ℓ : ℝ) + (1 / c₁) / Real.sqrt (ℓ : ℝ) :=
        add_le_add hterm1 hterm2
    _ = C / Real.sqrt (ℓ : ℝ) := by dsimp only [C]; ring

/-- **Corollary 4.1 (`arXiv:1709.10506`, `\label{cor:xlooptime}`)**, fixed-`p` and trajectory
witness form. -/
theorem exists_loopLaw_etaLoopZero_le_exp_sqrt_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ℓ : ℕ}, 1 ≤ ℓ → ∀ (B₀ : PreBackbone ℓ), B₀.IsBackbone →
        (loopLaw ℓ p B₀ (Fin.last ℓ)).real
            {ω | ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ Real.exp (Real.sqrt (ℓ : ℝ)) ∧ (ω t).2.1 = 0} ≤
          C / Real.sqrt (ℓ : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_loopLaw_etaLoopZero_le_exp_sqrt_le_uniform hp0 hp1
  refine ⟨C, hC, fun {ℓ} hℓ B₀ hB₀ ↦ ?_⟩
  have heq : {ω : ℕ → LoopState ℓ |
      ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ Real.exp (Real.sqrt (ℓ : ℝ)) ∧ (ω t).2.1 = 0} =
      {ω | ENat.toENNReal (etaLoopZero ω) ≤ ENNReal.ofReal (Real.exp (Real.sqrt (ℓ : ℝ)))} := by
    ext ω; exact (etaLoopZero_toENNReal_le_ofReal_iff (Real.exp_pos _).le).symm
  rw [heq]; exact h hℓ le_rfl hp1 B₀ hB₀

end Lemma41AndCor41

end Papers.arxiv_1709_10506
