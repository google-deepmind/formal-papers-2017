module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Chen, Jie Shen, Li-Lian Wang,
   "Laguerre Functions and Their Applications to Tempered Fractional Differential Equations on
   Infinite Intervals", arXiv:1703.04942 (v1), https://arxiv.org/abs/1703.04942. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_04942.Approximation.ModelProblemScheme

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Model Tempered Fractional Problem: Regularity Transfer, Theorem 3.5, and Benchmark

Completes Section 3.3 (`L1606–L1622`) of Chen–Shen–Wang (`arXiv:1703.04942v1`):

* Exact integer-order and model-solution derivative transfer formulas:
  `temperedDerivLeft_natCast_add_one` and `temperedDerivLeft_temperedModelExactSol_add_nat`,
  establishing $|u|_{A_{s,\lambda}^m} = |f|_{A_{0,\lambda}^m} = \|{}_0\mathrm{D}_x^{m,\lambda}
  f\|_{\omega^m}$ and `memANuLam_temperedModelExactSol`.
* Direct regularity and boundary verification for smooth source data $f \in C^m([0, \infty))$:
  `contDiffAt_riemannLiouvilleIntegral_nat_add`,
  `locallyTemperedSmoothLeft_temperedModelExactSol`,
  `tendsto_iteratedDeriv_temperedPrimitiveLeft_temperedModelExactSol`,
  `glfCoeff_temperedDerivLeft_temperedModelExactSol_eq`, and
  `glfCoeff_shiftedDerivLeft_eq_of_contDiffOn`.
* Theorem 3.5 (`\label{ThmAppRight}`, `\label{Thm11}`): `thm_app_right_exact` and
  `thm_app_right_asymptotic`, proved directly from smooth source data via `thm_app_I_exact_zero`
  and `thm_app_I_asymptotic_zero`.
* Model benchmark (`L1617–L1620`, Figure `\label{InitialP}`): binomial shifted-derivative rule
  `shiftedDerivLeft_eq_sum_choose` and verification of `benchmarkModelF x = e^{-x} sin x`
  (`glfCoeff_shiftedDerivLeft_benchmarkModelF`, `benchmarkModel_thm_app_right`).

## Main declarations

* `temperedDerivLeft_natCast_add_one`, `temperedDerivLeft_temperedModelExactSol_add_nat`,
  `seminormANuLam_zero_eq_shiftedDerivLeft`, `seminormANuLam_temperedModelExactSol`,
  `memLp_zero_of_shiftedDerivLeft`, `memANuLam_temperedModelExactSol`.
* `contDiffAt_riemannLiouvilleIntegral_nat_add`,
  `locallyTemperedSmoothLeft_temperedModelExactSol`,
  `tendsto_iteratedDeriv_temperedPrimitiveLeft_temperedModelExactSol`,
  `glfCoeff_temperedDerivLeft_temperedModelExactSol_eq`,
  `glfCoeff_shiftedDerivLeft_eq_of_contDiffOn`.
* `thm_app_right_exact`, `thm_app_right_asymptotic`.
* `shiftedDerivLeft_eq_sum_choose`, `benchmarkModelF`, `memLp_shiftedDerivLeft_benchmarkModelF`,
  `glfCoeff_shiftedDerivLeft_benchmarkModelF`, `benchmarkModel_thm_app_right`.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Section 3.3 (`L1606–L1622`, Theorem `\label{ThmAppRight}`, eq. `\label{Thm11}`):
  `temperedDerivLeft_temperedModelExactSol_add_nat`, `seminormANuLam_temperedModelExactSol`,
  `memANuLam_temperedModelExactSol`, `locallyTemperedSmoothLeft_temperedModelExactSol`,
  `tendsto_iteratedDeriv_temperedPrimitiveLeft_temperedModelExactSol`,
  `thm_app_right_exact`, `thm_app_right_asymptotic`,
  `shiftedDerivLeft_eq_sum_choose`, `benchmarkModelF`, `benchmarkModel_thm_app_right`.

## Formalization notes

Uses the consistent Petrov–Galerkin scheme `IsModelPetrovGalerkinSol` from
`ModelProblemScheme.lean` (Eqs. `(3.32)–(3.33)`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ContDiff ENNReal InnerProductSpace Nat Real Topology

namespace Papers.arxiv_1703_04942

section DerivativeTransfer

private lemma iteratedDeriv_riemannLiouvilleIntegral_nat {F : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn F (Icc 0 δ)) :
    ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Ioo (0 : ℝ) δ,
      iteratedDeriv n (riemannLiouvilleIntegral (n : ℝ) 0 F) x = F x := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hm x hx
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hev : deriv (riemannLiouvilleIntegral 1 0 F) =ᶠ[𝓝 x] F := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        have hint : IntervalIntegrable F volume 0 δ := hF.intervalIntegrable_of_Icc hδ.le
        have hy_u : y ∈ uIcc 0 δ := by rw [uIcc_of_le hδ.le]; exact Ioo_subset_Icc_self hy
        have hd := intervalIntegral.integral_hasDerivAt_right
          (hint.mono_set (uIcc_subset_uIcc_left hy_u))
          ((hF.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy)
          (hF.continuousAt (Icc_mem_nhds hy.1 hy.2))
        refine (hd.congr_of_eventuallyEq ?_).deriv
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hz.1.le]
      rw [Nat.zero_add, Nat.cast_one, iteratedDeriv_one]
      exact hev.eq_of_nhds
    · have hcont_m : ContinuousOn (riemannLiouvilleIntegral (m : ℝ) 0 F) (Icc 0 δ) :=
        continuousOn_riemannLiouvilleIntegral (by exact_mod_cast hm_pos) hδ.le hF
      have hev : deriv (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) 0 F) =ᶠ[𝓝 x]
          riemannLiouvilleIntegral (m : ℝ) 0 F := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        have hint : IntervalIntegrable (riemannLiouvilleIntegral (m : ℝ) 0 F) volume 0 δ :=
          hcont_m.intervalIntegrable_of_Icc hδ.le
        have hy_u : y ∈ uIcc 0 δ := by rw [uIcc_of_le hδ.le]; exact Ioo_subset_Icc_self hy
        have hd := intervalIntegral.integral_hasDerivAt_right
          (hint.mono_set (uIcc_subset_uIcc_left hy_u))
          ((hcont_m.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy)
          (hcont_m.continuousAt (Icc_mem_nhds hy.1 hy.2))
        refine (hd.congr_of_eventuallyEq ?_).deriv
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (a := (0 : ℝ)) (b := δ)
          (α := 1) (β := (m : ℝ)) one_pos (by exact_mod_cast hm_pos) hF (Ioo_subset_Icc_self hz)
        rw [Nat.cast_add, Nat.cast_one, add_comm (m : ℝ) 1, ← hsemi, riemannLiouvilleIntegral_one,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.1.le]
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m]
      exact ih hm_pos x hx

/-- Integer-order reduction of `temperedDerivLeft`: for $k \in \mathbb{N}$, $\lambda \in
\mathbb{R}$, $x > 0$, and `f` continuous on `[0, x + 1]`,
`temperedDerivLeft (k + 1) k lam 0 f x = shiftedDerivLeft k lam f x`. -/
theorem temperedDerivLeft_natCast_add_one (k : ℕ) (lam : ℝ) {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf_cont : ContinuousOn f (Icc 0 (x + 1))) :
    temperedDerivLeft (k + 1) (k : ℝ) lam 0 f x = shiftedDerivLeft k lam f x := by
  rw [temperedDerivLeft_def, shiftedDerivLeft_def]
  congr 1
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (lam * t) • f t) (Icc 0 (x + 1)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hf_cont
  exact riemannLiouvilleDerivOrder_natCast_add_one hcont ⟨hx, by linarith⟩

/-- Exact higher-order derivative transfer for `temperedModelExactSol`: for $s > 0$, $k \in
\mathbb{N}$, $x > 0$, and `f` continuous on `[0, x + 1]`,
${}_0\mathrm{D}_x^{s + k, \lambda}({}_0\mathrm{I}_x^{s, \lambda} f)(x) =
{}_0\mathrm{D}_x^{k, \lambda} f(x)$. -/
theorem temperedDerivLeft_temperedModelExactSol_add_nat {s lam : ℝ} (hs : 0 < s) (k : ℕ)
    {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hf_cont : ContinuousOn f (Icc 0 (x + 1))) :
    temperedDerivLeft (⌊s + (k : ℝ)⌋₊ + 1) (s + (k : ℝ)) lam 0
        (temperedModelExactSol s lam f) x =
      shiftedDerivLeft k lam f x := by
  set m₀ : ℕ := ⌊s⌋₊ + 1
  have hfl : ⌊s + (k : ℝ)⌋₊ + 1 = k + m₀ := by
    rw [Nat.floor_add_natCast hs.le]; dsimp only [m₀]; ring
  have hm₀_gt : s < (m₀ : ℝ) := by exact_mod_cast Nat.lt_floor_add_one s
  have hσ : 0 < (m₀ : ℝ) - s := sub_pos.mpr hm₀_gt
  let g : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * f t
  have hg_cont : ContinuousOn g (Icc 0 (x + 1)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf_cont
  have hev_int : riemannLiouvilleIntegral (((k + m₀ : ℕ) : ℝ) - (s + (k : ℝ))) 0
      (fun t : ℝ ↦ Real.exp (lam * t) • temperedModelExactSol s lam f t) =ᶠ[𝓝 x]
      riemannLiouvilleIntegral (m₀ : ℝ) 0 g := by
    rw [show (((k + m₀ : ℕ) : ℝ) - (s + (k : ℝ))) = (m₀ : ℝ) - s by push_cast; ring]
    filter_upwards [Ioo_mem_nhds hx (by linarith : x < x + 1)] with y hy
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ Real.exp (lam * t) • temperedModelExactSol s lam f t)
        (riemannLiouvilleIntegral s 0 g) (Set.Ioo 0 y) := fun t _ ↦ by
      simp only [temperedModelExactSol_apply, temperedIntegralLeft_def, g, smul_eq_mul,
        ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (a := (0 : ℝ)) (b := x + 1)
      hσ hs hg_cont (Ioo_subset_Icc_self hy)
    rw [sub_add_cancel] at hsemi
    rw [riemannLiouvilleIntegral_congr hcongr, hsemi]
  have hev_deriv : iteratedDeriv m₀ (riemannLiouvilleIntegral (m₀ : ℝ) 0 g) =ᶠ[𝓝 x] g := by
    filter_upwards [Ioo_mem_nhds hx (by linarith : x < x + 1)] with y hy
    exact iteratedDeriv_riemannLiouvilleIntegral_nat (by positivity : 0 < x + 1) hg_cont m₀
      (by omega) y hy
  rw [temperedDerivLeft_def, shiftedDerivLeft_def, hfl, riemannLiouvilleDerivOrder_def,
    hev_int.iteratedDeriv_eq (k + m₀), iteratedDeriv_eq_iterate, Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate, hev_deriv.iteratedDeriv_eq k]
  rfl

/-- On continuous `f` on `[0, ∞)`, `seminormANuLam 0 lam m f` equals
`weightedL2Norm m (shiftedDerivLeft m lam f)`. -/
theorem seminormANuLam_zero_eq_shiftedDerivLeft (lam : ℝ) (m : ℕ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) :
    seminormANuLam 0 lam m f = weightedL2Norm (m : ℝ) (shiftedDerivLeft m lam f) := by
  rw [seminormANuLam_apply]
  refine weightedL2Norm_congr_ae ?_
  filter_upwards [ae_pos_laguerreWeight (m : ℝ)] with x (hx : 0 < x)
  rw [zero_add, Nat.floor_natCast]
  exact temperedDerivLeft_natCast_add_one m lam hx (hf_cont.mono Icc_subset_Ici_self)

/-- Exact Sobolev semi-norm identity `|u|_{A_{s, \lambda}^m} = |f|_{A_{0, \lambda}^m}` for
`u = temperedModelExactSol s lam f`. -/
theorem seminormANuLam_temperedModelExactSol {s lam : ℝ} (hs : 0 < s) (m : ℕ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) :
    seminormANuLam s lam m (temperedModelExactSol s lam f) = seminormANuLam 0 lam m f := by
  rw [seminormANuLam_zero_eq_shiftedDerivLeft lam m hf_cont, seminormANuLam_apply]
  refine weightedL2Norm_congr_ae ?_
  filter_upwards [ae_pos_laguerreWeight (m : ℝ)] with x (hx : 0 < x)
  exact temperedDerivLeft_temperedModelExactSol_add_nat hs m hx
    (hf_cont.mono Icc_subset_Ici_self)

/-- Membership in $L^2(\mathbb{R}^+)$ extracted from `MemLp (shiftedDerivLeft 0 lam f) 2
(laguerreWeight 0)`. -/
theorem memLp_zero_of_shiftedDerivLeft (lam : ℝ) {f : ℝ → ℝ}
    (hf : MemLp (shiftedDerivLeft 0 lam f) 2 (laguerreWeight 0)) :
    MemLp f 2 (laguerreWeight 0) :=
  hf.ae_eq (.of_forall fun x ↦ by
    rw [shiftedDerivLeft_def, iteratedDeriv_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])

/-- Membership `MemANuLam s lam m (temperedModelExactSol s lam f)` for continuous source
$f \in C([0, \infty))$ whose integer-order shifted derivatives $(D + \lambda)^k f$ lie in
$L^2_{\omega^k}(\mathbb{R}^+)$ for all $k \le m$. -/
theorem memANuLam_temperedModelExactSol {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) {m : ℕ}
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_mem : ∀ k ≤ m, MemLp (shiftedDerivLeft k lam f) 2 (laguerreWeight k)) :
    MemANuLam s lam m (temperedModelExactSol s lam f) := by
  have hf0 : MemLp f 2 (laguerreWeight 0) := memLp_zero_of_shiftedDerivLeft lam
    (by simpa only [Nat.cast_zero] using hf_mem 0 (Nat.zero_le m))
  refine ⟨(memLp_temperedModelExactSol hs hlam hf0).1, fun k hk ↦ ?_⟩
  refine (hf_mem k hk).ae_eq ?_
  filter_upwards [ae_pos_laguerreWeight (k : ℝ)] with x hx
  exact (temperedDerivLeft_temperedModelExactSol_add_nat hs k hx
    (hf_cont.mono Icc_subset_Ici_self)).symm

end DerivativeTransfer

section ModelRegularityAndBoundary

/-- Integer-order Riemann–Liouville integration raises `ContDiffOn ℝ m` regularity on `[0, ∞)` to
`ContDiffAt ℝ (K + m)` on `(0, ∞)` for every `1 ≤ K`. -/
theorem contDiffAt_riemannLiouvilleIntegral_nat_add {g : ℝ → ℝ} {m K : ℕ} (hK : 1 ≤ K)
    (hg : ContDiffOn ℝ m g (Ici 0)) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ((K + m : ℕ) : ℕ∞ω) (riemannLiouvilleIntegral (K : ℝ) 0 g) x := by
  have hg_cont : ContinuousOn g (Ici 0) := hg.continuousOn
  have hderiv_1 : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt (riemannLiouvilleIntegral 1 0 g) (g y) y := fun y (hy : 0 < y) ↦ by
    have hg_cc : ContinuousOn g (Icc 0 (y + 1)) := hg_cont.mono Icc_subset_Ici_self
    have hint : IntervalIntegrable g volume 0 (y + 1) :=
      hg_cc.intervalIntegrable_of_Icc (by positivity)
    have hy_u : y ∈ uIcc 0 (y + 1) := by
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ y + 1)]; exact ⟨hy.le, by linarith⟩
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set (uIcc_subset_uIcc_left hy_u))
      ((hg_cc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y
        ⟨hy, by linarith⟩)
      (hg_cc.continuousAt (Icc_mem_nhds hy (by linarith)))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hy (by linarith : y < y + 1)] with z hz
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hz.1.le]
  have hderiv_succ : ∀ j : ℕ, 1 ≤ j → ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt (riemannLiouvilleIntegral ((j + 1 : ℕ) : ℝ) 0 g)
        (riemannLiouvilleIntegral (j : ℝ) 0 g y) y := fun j hj y (hy : 0 < y) ↦ by
    have hg_cc : ContinuousOn g (Icc 0 (y + 1)) := hg_cont.mono Icc_subset_Ici_self
    have hcont_j : ContinuousOn (riemannLiouvilleIntegral (j : ℝ) 0 g) (Icc 0 (y + 1)) :=
      continuousOn_riemannLiouvilleIntegral (by exact_mod_cast hj) (by positivity) hg_cc
    have hint : IntervalIntegrable (riemannLiouvilleIntegral (j : ℝ) 0 g) volume 0 (y + 1) :=
      hcont_j.intervalIntegrable_of_Icc (by positivity)
    have hy_u : y ∈ uIcc 0 (y + 1) := by
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ y + 1)]; exact ⟨hy.le, by linarith⟩
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set (uIcc_subset_uIcc_left hy_u))
      ((hcont_j.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y
        ⟨hy, by linarith⟩)
      (hcont_j.continuousAt (Icc_mem_nhds hy (by linarith)))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hy (by linarith : y < y + 1)] with z hz
    have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (a := (0 : ℝ)) (b := y + 1)
      (α := 1) (β := (j : ℝ)) one_pos (by exact_mod_cast hj) hg_cc (Ioo_subset_Icc_self hz)
    rw [Nat.cast_add, Nat.cast_one, add_comm (j : ℝ) 1, ← hsemi, riemannLiouvilleIntegral_one,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.1.le]
  suffices h : ∀ j : ℕ, 1 ≤ j →
      ContDiffOn ℝ ((j + m : ℕ) : ℕ∞ω) (riemannLiouvilleIntegral (j : ℝ) 0 g) (Ioi 0) from
    (h K hK).contDiffAt (Ioi_mem_nhds hx)
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rw [Nat.zero_add, Nat.cast_one, show (1 + m : ℕ) = m + 1 by ring, Nat.cast_succ,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun y hy ↦ (hderiv_1 y hy).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, ?_⟩
      exact (hg.mono Ioi_subset_Ici_self).congr fun y hy ↦ (hderiv_1 y hy).deriv
    · rw [show (j + 1 + m : ℕ) = (j + m) + 1 by ring, Nat.cast_succ,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun y hy ↦ (hderiv_succ j hj_pos y hy).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, ?_⟩
      exact (ih hj_pos).congr fun y hy ↦ (hderiv_succ j hj_pos y hy).deriv

/-- Unconditional verification of `LocallyTemperedSmoothLeft s lam m` for
`u = temperedModelExactSol s lam f` when $f \in C^m([0, \infty))$. -/
theorem locallyTemperedSmoothLeft_temperedModelExactSol {s : ℝ} (hs : 0 < s) (lam : ℝ)
    {m : ℕ} {f : ℝ → ℝ} (hf_cd : ContDiffOn ℝ m f (Ici 0)) :
    LocallyTemperedSmoothLeft s lam m (temperedModelExactSol s lam f) := by
  let K : ℕ := ⌊s⌋₊ + 1
  have hK_pos : 1 ≤ K := Nat.succ_pos _
  have hσ_pos : 0 < (K : ℝ) - s := sub_pos.mpr (by exact_mod_cast Nat.lt_floor_add_one s)
  let g : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * f t
  have hg_cd : ContDiffOn ℝ m g (Ici 0) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn.mul hf_cd
  have h_mul_eq : (fun t : ℝ ↦ Real.exp (lam * t) * temperedModelExactSol s lam f t) =
      riemannLiouvilleIntegral s 0 g := by
    ext t
    simp only [temperedModelExactSol_apply, temperedIntegralLeft_def, smul_eq_mul, g,
      ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [locallyTemperedSmoothLeft_iff]
  intro k hkm x (hx : 0 < x)
  rw [floor_add_nat_sub_eq hs.le k, h_mul_eq]
  refine ⟨?_, ?_⟩
  · filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    exact (continuousOn_riemannLiouvilleIntegral hs hy.le
      (hg_cd.continuousOn.mono Icc_subset_Ici_self)).riemannLiouvilleIntegrable hσ_pos
  · have hev : riemannLiouvilleIntegral (((⌊s⌋₊ + 1 : ℕ) : ℝ) - s) 0
          (riemannLiouvilleIntegral s 0 g) =ᶠ[𝓝 x]
        riemannLiouvilleIntegral (K : ℝ) 0 g := by
      filter_upwards [Ioo_mem_nhds hx (by linarith : x < x + 1)] with y hy
      have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (a := (0 : ℝ)) (b := x + 1)
        (α := (K : ℝ) - s) (β := s) hσ_pos hs (hg_cd.continuousOn.mono Icc_subset_Ici_self)
        (Ioo_subset_Icc_self hy)
      simpa only [K, sub_add_cancel] using hsemi
    have hcd := contDiffAt_riemannLiouvilleIntegral_nat_add hK_pos hg_cd hx
    have hord : ((⌊s + (k : ℝ)⌋₊ : ℕ∞ω) + 1) ≤ ((K + m : ℕ) : ℕ∞ω) := by
      rw [Nat.floor_add_natCast hs.le]; dsimp only [K]; norm_cast; omega
    exact (hcd.of_le hord).congr_of_eventuallyEq hev

/-- Automatic origin-vanishing of `iteratedDeriv r (temperedPrimitiveLeft s lam
(temperedModelExactSol s lam f))` for all $r < \lfloor s \rfloor_+ + 1$ and $f \in C([0, \infty))$.
-/
theorem tendsto_iteratedDeriv_temperedPrimitiveLeft_temperedModelExactSol {s lam : ℝ} (hs : 0 < s)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) :
    ∀ r < ⌊s⌋₊ + 1,
      Tendsto (iteratedDeriv r (temperedPrimitiveLeft s lam (temperedModelExactSol s lam f)))
        (𝓝[>] 0) (𝓝 0) := by
  let K : ℕ := ⌊s⌋₊ + 1
  have hσ_pos : 0 < (K : ℝ) - s := sub_pos.mpr (by exact_mod_cast Nat.lt_floor_add_one s)
  let g : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * f t
  have hg_cont : ContinuousOn g (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf_cont
  have h_H_eq : Set.EqOn (temperedPrimitiveLeft s lam (temperedModelExactSol s lam f))
      (riemannLiouvilleIntegral (K : ℝ) 0 g) (Ioi 0) := fun x (hx : 0 < x) ↦ by
    rw [temperedPrimitiveLeft_apply]
    have h_mul : (fun t : ℝ ↦ Real.exp (lam * t) * temperedModelExactSol s lam f t) =
        riemannLiouvilleIntegral s 0 g := by
      ext t
      simp only [temperedModelExactSol_apply, temperedIntegralLeft_def, smul_eq_mul, g,
        ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [h_mul]
    have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (a := (0 : ℝ)) (b := x)
      (α := (K : ℝ) - s) (β := s) hσ_pos hs (hg_cont.mono Icc_subset_Ici_self)
      (Set.right_mem_Icc.mpr hx.le)
    simpa only [K, sub_add_cancel] using hsemi
  have h_nat_deriv : ∀ j : ℕ, 1 ≤ j → ∀ x > 0,
      HasDerivAt (riemannLiouvilleIntegral ((j + 1 : ℕ) : ℝ) 0 g)
        (riemannLiouvilleIntegral (j : ℝ) 0 g x) x := fun j hj x (hx : 0 < x) ↦ by
    have hg_cc : ContinuousOn g (Icc 0 (x + 1)) := hg_cont.mono Icc_subset_Ici_self
    have hcont_j : ContinuousOn (riemannLiouvilleIntegral (j : ℝ) 0 g) (Icc 0 (x + 1)) :=
      continuousOn_riemannLiouvilleIntegral (by exact_mod_cast hj) (by positivity) hg_cc
    have hd := intervalIntegral.integral_hasDerivAt_right
      ((hcont_j.intervalIntegrable_of_Icc (by positivity)).mono_set
        (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ x + 1) ▸
          ⟨hx.le, by linarith⟩)))
      ((hcont_j.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x
        ⟨hx, by linarith⟩)
      (hcont_j.continuousAt (Icc_mem_nhds hx (by linarith)))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx (by linarith : x < x + 1)] with z hz
    have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (a := (0 : ℝ)) (b := x + 1)
      (α := 1) (β := (j : ℝ)) one_pos (by exact_mod_cast hj) hg_cc (Ioo_subset_Icc_self hz)
    rw [Nat.cast_add, Nat.cast_one, add_comm (j : ℝ) 1, ← hsemi, riemannLiouvilleIntegral_one,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.1.le]
  have h_H_sub : ∀ r < K, ∀ x > 0,
      iteratedDeriv r (temperedPrimitiveLeft s lam (temperedModelExactSol s lam f)) x =
        riemannLiouvilleIntegral ((K - r : ℕ) : ℝ) 0 g x := by
    intro r
    induction r with
    | zero =>
      intro _ x hx
      rw [iteratedDeriv_zero, Nat.sub_zero, h_H_eq hx]
    | succ r ih =>
      intro hrK x hx
      have hev : iteratedDeriv r (temperedPrimitiveLeft s lam (temperedModelExactSol s lam f))
          =ᶠ[𝓝 x] riemannLiouvilleIntegral ((K - r : ℕ) : ℝ) 0 g := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact ih (Nat.lt_of_succ_lt hrK) y hy
      have hKr : K - r = (K - (r + 1)) + 1 := by omega
      have hKr1 : 1 ≤ K - (r + 1) := by omega
      rw [iteratedDeriv_succ, hev.deriv_eq, hKr]
      exact (h_nat_deriv (K - (r + 1)) hKr1 x hx).deriv
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.mono Icc_subset_Ici_self)
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Set.left_mem_Icc.mpr zero_le_one))
  intro r hr
  set q : ℕ := K - r
  have hq_pos : 1 ≤ q := by omega
  have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hqG : 0 < Real.Gamma (q : ℝ) := Real.Gamma_pos_of_pos hq_real
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hg_lim : Tendsto (fun x : ℝ ↦ M * (x ^ q / Real.Gamma ((q : ℝ) + 1))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ M * (x ^ q / Real.Gamma ((q : ℝ) + 1))) := by fun_prop
    have h0 : M * ((0 : ℝ) ^ q / Real.Gamma ((q : ℝ) + 1)) = 0 := by
      rw [zero_pow (by omega : q ≠ 0), zero_div, mul_zero]
    exact (h0 ▸ (hc.continuousAt (x := 0)).tendsto).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_ hg_lim
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x (hx : x ∈ Set.Ioo (0 : ℝ) 1)
  dsimp only [Function.comp_def]
  rw [h_H_sub r hr x hx.1, riemannLiouvilleIntegral_def]
  simp_rw [smul_eq_mul]
  have hint_ker : IntegrableOn (fun t : ℝ ↦ (x - t) ^ ((q : ℝ) - 1) / Real.Gamma (q : ℝ))
      (Set.Ioo 0 x) := by
    simpa only [mul_one, smul_eq_mul, sub_zero, Real.rpow_zero] using
      riemannLiouvilleIntegrable_iff.mp
        (riemannLiouvilleIntegrable_sub_rpow hq_real (by norm_num : (-1 : ℝ) < 0) 0 x)
  have hint_g : IntegrableOn
      (fun t : ℝ ↦ ((x - t) ^ ((q : ℝ) - 1) / Real.Gamma (q : ℝ)) * g t) (Set.Ioo 0 x) := by
    simpa only [smul_eq_mul] using
      riemannLiouvilleIntegrable_iff.mp
        ((hg_cont.mono Icc_subset_Ici_self).riemannLiouvilleIntegrable hq_real)
  refine abs_integral_le_integral_abs.trans
    ((setIntegral_mono_on hint_g.abs (hint_ker.const_mul M) measurableSet_Ioo
      fun t (ht : t ∈ Set.Ioo 0 x) ↦ ?_).trans_eq ?_)
  · have hker_nn : 0 ≤ (x - t) ^ ((q : ℝ) - 1) / Real.Gamma (q : ℝ) :=
      div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _) hqG.le
    have hgt : |g t| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM t ⟨ht.1.le, ht.2.le.trans hx.2.le⟩
    rw [abs_mul, abs_of_nonneg hker_nn, mul_comm M]
    exact mul_le_mul_of_nonneg_left hgt hker_nn
  · have hrl := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) (β := (0 : ℝ)) hq_real
      (by norm_num : (-1 : ℝ) < 0) hx.1
    simp only [riemannLiouvilleIntegral_def, smul_eq_mul, sub_zero, Real.rpow_zero, mul_one,
      Real.Gamma_one, zero_add, add_zero] at hrl
    rw [integral_const_mul, hrl, Real.rpow_natCast]; ring

/-- Direct GLF spectral differentiation identity for `u = temperedModelExactSol s lam f` when
$f \in C^m([0, \infty))$ and $(D + \lambda)^j f \in L^2_{\omega^j}(\mathbb{R}^+)$ ($j \le m$). -/
theorem glfCoeff_temperedDerivLeft_temperedModelExactSol_eq {s lam : ℝ} (hs : 0 < s)
    (hlam : 0 < lam) {k m : ℕ} (hkm : k ≤ m) {n : ℕ} (hkn : k ≤ n) {f : ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ m f (Ici 0))
    (hf_mem : ∀ j ≤ m, MemLp (shiftedDerivLeft j lam f) 2 (laguerreWeight j)) :
    glfCoeff ℝ (k : ℝ) hlam
        (((memANuLam_temperedModelExactSol hs hlam hf_cd.continuousOn hf_mem).memDeriv k hkm).toLp
          (fun x ↦ temperedDerivLeft (⌊s + (k : ℝ)⌋₊ + 1) (s + (k : ℝ)) lam 0
            (temperedModelExactSol s lam f) x)) (n - k) =
      (-2 * lam) ^ k * hnab s s n *
        glfCoeff ℝ (-s) hlam
          ((memANuLam_temperedModelExactSol hs hlam hf_cd.continuousOn hf_mem).memBase.toLp
            (temperedModelExactSol s lam f)) n :=
  glfCoeff_temperedDerivLeft_eq hs hlam hkm hkn
    (memANuLam_temperedModelExactSol hs hlam hf_cd.continuousOn hf_mem)
    (locallyTemperedSmoothLeft_temperedModelExactSol hs lam hf_cd)
    (tendsto_iteratedDeriv_temperedPrimitiveLeft_temperedModelExactSol hs hf_cd.continuousOn)

/-- Direct GLF spectral differentiation identity for smooth functions $f \in C^m([0, \infty))$ with
$(D + \lambda)^j f \in L^2_{\omega^j}(\mathbb{R}^+)$ ($j \le m$), derived by applying
`glfCoeff_temperedDerivLeft_temperedModelExactSol_eq` at $s = 1$. -/
theorem glfCoeff_shiftedDerivLeft_eq_of_contDiffOn {lam : ℝ} (hlam : 0 < lam) {k m : ℕ}
    (hkm : k ≤ m) {n : ℕ} (hkn : k ≤ n) {f : ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ m f (Ici 0))
    (hf_mem : ∀ j ≤ m, MemLp (shiftedDerivLeft j lam f) 2 (laguerreWeight j)) :
    glfCoeff ℝ (k : ℝ) hlam ((hf_mem k hkm).toLp (shiftedDerivLeft k lam f)) (n - k) =
      (-2 * lam) ^ k *
        glfCoeff ℝ 0 hlam
          ((memLp_zero_of_shiftedDerivLeft lam (by
            simpa only [Nat.cast_zero] using hf_mem 0 (Nat.zero_le m))).toLp f) n := by
  have hf0 : MemLp f 2 (laguerreWeight 0) := memLp_zero_of_shiftedDerivLeft lam
    (by simpa only [Nat.cast_zero] using hf_mem 0 (Nat.zero_le m))
  have hu := memANuLam_temperedModelExactSol one_pos hlam hf_cd.continuousOn hf_mem
  have hdk_lp : (hf_mem k hkm).toLp (shiftedDerivLeft k lam f) =
      (hu.memDeriv k hkm).toLp
        (fun x ↦ temperedDerivLeft (⌊(1 : ℝ) + (k : ℝ)⌋₊ + 1) ((1 : ℝ) + (k : ℝ)) lam 0
          (temperedModelExactSol 1 lam f) x) := by
    apply Lp.ext
    filter_upwards [(hf_mem k hkm).coeFn_toLp, (hu.memDeriv k hkm).coeFn_toLp,
      ae_pos_laguerreWeight (k : ℝ)] with x h1 h2 hx
    rw [h1, h2, temperedDerivLeft_temperedModelExactSol_add_nat one_pos k hx
      (hf_cd.continuousOn.mono Icc_subset_Ici_self)]
  have hu_lp : hu.memBase.toLp (temperedModelExactSol 1 lam f) =
      (memLp_temperedModelExactSol one_pos hlam hf0).1.toLp (temperedModelExactSol 1 lam f) := by
    apply Lp.ext
    filter_upwards [hu.memBase.coeFn_toLp,
      (memLp_temperedModelExactSol one_pos hlam hf0).1.coeFn_toLp] with x h1 _
    rw [h1]
  have hh_ne : hnab 1 1 n ≠ 0 := by
    rw [hnab_self]
    exact (div_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
  rw [hdk_lp, glfCoeff_temperedDerivLeft_temperedModelExactSol_eq one_pos hlam hkm hkn hf_cd hf_mem,
    hu_lp, glfCoeff_temperedModelExactSol one_pos hlam hf0 n, mul_assoc,
    mul_div_cancel₀ _ hh_ne]

end ModelRegularityAndBoundary

section Theorem35AndBenchmark

/-- **Theorem 3.5 (Exact Gamma-ratio form, `\label{ThmAppRight}`, `\label{Thm11}`)**: if $u$ and
$u_N$ solve `\label{problemoriginal}` and `\label{GP-initial}`, and $f \in C^m([0, \infty))$ has
$(D + \lambda)^k f \in L^2_{\omega^k}(\mathbb{R}^+)$ ($k \le m$), then for all $m \le N + 1$,
$|u|_{A_{s, \lambda}^m} = \|{}_0\mathrm{D}_x^{m, \lambda} f\|_{\omega^m}$ and
$\|u - u_N\|_{\omega^{-s}} \le \big(\frac{\Gamma(N + 2 - m)}{(2\lambda)^{s + m}
\Gamma(N + 2 + s)}\big)^{1/2} \|{}_0\mathrm{D}_x^{m, \lambda} f\|_{\omega^m}$. -/
theorem thm_app_right_exact {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) {m N : ℕ}
    (hmN : m ≤ N + 1) {f : ℝ → ℝ} (hf_cd : ContDiffOn ℝ m f (Ici 0))
    (hf_mem : ∀ k ≤ m, MemLp (shiftedDerivLeft k lam f) 2 (laguerreWeight k))
    {u_N : Lp ℝ 2 (laguerreWeight (-s))}
    (huN : IsModelPetrovGalerkinSol s lam hlam N
      ((memLp_zero_of_shiftedDerivLeft lam (by
        simpa only [Nat.cast_zero] using hf_mem 0 (Nat.zero_le m))).toLp f)
      u_N) :
    seminormANuLam s lam m (temperedModelExactSol s lam f) =
        weightedL2Norm (m : ℝ) (shiftedDerivLeft m lam f) ∧
      weightedL2Norm (-s) (fun x ↦ (u_N : ℝ → ℝ) x - temperedModelExactSol s lam f x) ≤
        Real.sqrt (Real.Gamma ((N + 2 : ℝ) - (m : ℝ)) /
          ((2 * lam) ^ (s + (m : ℝ)) * Real.Gamma ((N + 2 : ℝ) + s))) *
          weightedL2Norm (m : ℝ) (shiftedDerivLeft m lam f) := by
  have hf_cont : ContinuousOn f (Ici 0) := hf_cd.continuousOn
  have hf0 : MemLp f 2 (laguerreWeight 0) := memLp_zero_of_shiftedDerivLeft lam
    (by simpa only [Nat.cast_zero] using hf_mem 0 (Nat.zero_le m))
  have huN_eq : u_N = modelGalerkinApproxLp s lam hlam N (hf0.toLp f) :=
    (isModelPetrovGalerkinSol_iff hs hlam N (hf0.toLp f) u_N).mp huN
  have hu := memANuLam_temperedModelExactSol hs hlam hf_cont hf_mem
  have hu_lp_eq : hu.memBase.toLp (temperedModelExactSol s lam f) =
      (memLp_temperedModelExactSol hs hlam hf0).1.toLp (temperedModelExactSol s lam f) := by
    apply Lp.ext
    filter_upwards [hu.memBase.coeFn_toLp,
      (memLp_temperedModelExactSol hs hlam hf0).1.coeFn_toLp] with x h1 _
    rw [h1]
  have hproj_ae : (u_N : ℝ → ℝ) =ᵐ[laguerreWeight (-s)]
      glfProjNegFun s lam hlam N (hu.memBase.toLp (temperedModelExactSol s lam f)) := by
    rw [huN_eq, modelGalerkinApproxLp_eq_glfProjNeg hs hlam N hf0, ← hu_lp_eq]
    exact (coeFn_glfProjNegFun s lam hlam N _).symm
  have hcongr_sub : (fun x ↦ (u_N : ℝ → ℝ) x - temperedModelExactSol s lam f x) =ᵐ[
      laguerreWeight (-s)]
      fun x ↦ glfProjNegFun s lam hlam N
        (hu.memBase.toLp (temperedModelExactSol s lam f)) x -
        temperedModelExactSol s lam f x :=
    hproj_ae.mono fun x hx ↦ by dsimp only; rw [hx]
  have hsemi : seminormANuLam s lam m (temperedModelExactSol s lam f) =
      weightedL2Norm (m : ℝ) (shiftedDerivLeft m lam f) := by
    rw [seminormANuLam_temperedModelExactSol hs m hf_cont,
      seminormANuLam_zero_eq_shiftedDerivLeft lam m hf_cont]
  refine ⟨hsemi, ?_⟩
  rw [weightedL2Norm_congr_ae hcongr_sub, ← hsemi]
  exact thm_app_I_exact_zero hs hlam hmN hu
    (locallyTemperedSmoothLeft_temperedModelExactSol hs lam hf_cd)
    (tendsto_iteratedDeriv_temperedPrimitiveLeft_temperedModelExactSol hs hf_cont)

/-- **Theorem 3.5 (Asymptotic form, `\label{ThmAppRight}`, `\label{Thm11}`)**: for every
$s, \lambda > 0$, $m \in \mathbb{N}$, and $c > 1$, there exists $N_0 \in \mathbb{N}$ such that
for all $N \ge N_0$ with $m \le N + 1$ and all $f \in C^m([0, \infty))$ with
$(D + \lambda)^k f \in L^2_{\omega^k}(\mathbb{R}^+)$ ($k \le m$), any solution `u_N` of
`\label{GP-initial}` satisfies
$\|u - u_N\|_{\omega^{-s}} \le c (2\lambda N)^{-(s + m)/2}
\|{}_0\mathrm{D}_x^{m, \lambda} f\|_{\omega^m}$. -/
theorem thm_app_right_asymptotic {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) (m : ℕ)
    {c : ℝ} (hc : 1 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → m ≤ N + 1 →
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ m f (Ici 0) →
        ∀ (hf_mem : ∀ k ≤ m, MemLp (shiftedDerivLeft k lam f) 2 (laguerreWeight k))
          {u_N : Lp ℝ 2 (laguerreWeight (-s))},
        IsModelPetrovGalerkinSol s lam hlam N
          ((memLp_zero_of_shiftedDerivLeft lam (by
            simpa only [Nat.cast_zero] using hf_mem 0 (Nat.zero_le m))).toLp f)
          u_N →
          weightedL2Norm (-s) (fun x ↦ (u_N : ℝ → ℝ) x - temperedModelExactSol s lam f x) ≤
            c * (2 * lam * (N : ℝ)) ^ (-(s + (m : ℝ)) / 2) *
              weightedL2Norm (m : ℝ) (shiftedDerivLeft m lam f) := by
  obtain ⟨N₀, hN₀⟩ := thm_app_I_asymptotic_zero hs hlam m hc
  refine ⟨N₀, fun N hN hmN {f} hf_cd hf_mem {u_N} huN ↦ ?_⟩
  have hf_cont : ContinuousOn f (Ici 0) := hf_cd.continuousOn
  have hf0 : MemLp f 2 (laguerreWeight 0) := memLp_zero_of_shiftedDerivLeft lam
    (by simpa only [Nat.cast_zero] using hf_mem 0 (Nat.zero_le m))
  have huN_eq : u_N = modelGalerkinApproxLp s lam hlam N (hf0.toLp f) :=
    (isModelPetrovGalerkinSol_iff hs hlam N (hf0.toLp f) u_N).mp huN
  have hu := memANuLam_temperedModelExactSol hs hlam hf_cont hf_mem
  have hu_lp_eq : hu.memBase.toLp (temperedModelExactSol s lam f) =
      (memLp_temperedModelExactSol hs hlam hf0).1.toLp (temperedModelExactSol s lam f) := by
    apply Lp.ext
    filter_upwards [hu.memBase.coeFn_toLp,
      (memLp_temperedModelExactSol hs hlam hf0).1.coeFn_toLp] with x h1 _
    rw [h1]
  have hproj_ae : (u_N : ℝ → ℝ) =ᵐ[laguerreWeight (-s)]
      glfProjNegFun s lam hlam N (hu.memBase.toLp (temperedModelExactSol s lam f)) := by
    rw [huN_eq, modelGalerkinApproxLp_eq_glfProjNeg hs hlam N hf0, ← hu_lp_eq]
    exact (coeFn_glfProjNegFun s lam hlam N _).symm
  have hcongr_sub : (fun x ↦ (u_N : ℝ → ℝ) x - temperedModelExactSol s lam f x) =ᵐ[
      laguerreWeight (-s)]
      fun x ↦ glfProjNegFun s lam hlam N
        (hu.memBase.toLp (temperedModelExactSol s lam f)) x -
        temperedModelExactSol s lam f x :=
    hproj_ae.mono fun x hx ↦ by dsimp only; rw [hx]
  have hsemi : seminormANuLam s lam m (temperedModelExactSol s lam f) =
      weightedL2Norm (m : ℝ) (shiftedDerivLeft m lam f) := by
    rw [seminormANuLam_temperedModelExactSol hs m hf_cont,
      seminormANuLam_zero_eq_shiftedDerivLeft lam m hf_cont]
  rw [weightedL2Norm_congr_ae hcongr_sub, ← hsemi]
  exact hN₀ N hN hmN hu (locallyTemperedSmoothLeft_temperedModelExactSol hs lam hf_cd)
    (tendsto_iteratedDeriv_temperedPrimitiveLeft_temperedModelExactSol hs hf_cont)

/-- Binomial expansion (`L1619`) of integer-order left shifted derivatives:
`e^{-λ x} D^m (e^{λ x} f) = ∑ k ≤ m, (m choose k) λ^{m - k} D^k f`. -/
theorem shiftedDerivLeft_eq_sum_choose (m : ℕ) (lam : ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ m f x) :
    shiftedDerivLeft m lam f x =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * lam ^ (m - k) * iteratedDeriv k f x := by
  simpa only [smul_eq_mul] using shiftedDerivLeft_eq_sum m lam hf

/-- Smooth benchmark source function $f(x) = e^{-x} \sin x$ from Section 3.3 (`L1617`,
Figure `\label{InitialP}`). -/
def benchmarkModelF (x : ℝ) : ℝ := Real.exp (-x) * Real.sin x

/-- Unapplied definitional expansion of `benchmarkModelF`. -/
theorem benchmarkModelF_def : benchmarkModelF = fun x ↦ Real.exp (-x) * Real.sin x := by rfl

/-- Pointwise definitional expansion of `benchmarkModelF`. -/
@[simp]
theorem benchmarkModelF_apply (x : ℝ) : benchmarkModelF x = Real.exp (-x) * Real.sin x := by rfl

/-- Smoothness `ContDiff ℝ ⊤ benchmarkModelF`. -/
theorem contDiff_benchmarkModelF : ContDiff ℝ ⊤ benchmarkModelF := by
  rw [benchmarkModelF_def]
  exact (Real.contDiff_exp.comp contDiff_neg).mul Real.contDiff_sin

private lemma imCLM_iteratedDeriv_comp (j : ℕ) {g : ℝ → ℂ} (hg : ContDiff ℝ ⊤ g) (x : ℝ) :
    iteratedDeriv j (fun t ↦ Complex.imCLM (g t)) x = Complex.imCLM (iteratedDeriv j g x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun t ↦ Complex.imCLM (g t)) =
        fun t ↦ Complex.imCLM (iteratedDeriv j g t) := _root_.funext (ih)
    rw [hfun]
    have hd : DifferentiableAt ℝ (iteratedDeriv j g) x :=
      (hg.differentiable_iteratedDeriv j (by simp)).differentiableAt
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv

private lemma iteratedDeriv_cexp_mul (c : ℂ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) x =
      c ^ j * Complex.exp (c * (x : ℂ)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) =
        fun t : ℝ ↦ c ^ j * Complex.exp (c * (t : ℂ)) := _root_.funext ih
    have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
        (c * Complex.exp (c * (x : ℂ))) x := by
      have hl : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      simpa [mul_comm] using hl.cexp
    rw [hfun, (hd.const_mul (c ^ j)).deriv, pow_succ']; ring

/-- Derivative decay bound `‖D^j (e^{-x} sin x)‖ ≤ (√2)^j e^{-x}` for all $j \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem norm_iteratedDeriv_benchmarkModelF_le (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j benchmarkModelF x‖ ≤ Real.sqrt 2 ^ j * Real.exp (-x) := by
  let c : ℂ := (-1 : ℂ) + Complex.I
  let g : ℝ → ℂ := fun t ↦ Complex.exp (c * (t : ℂ))
  have hg_cd : ContDiff ℝ ⊤ g :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hbm : benchmarkModelF = fun t : ℝ ↦ Complex.imCLM (g t) := by
    ext t
    have heq : c * (t : ℂ) = ((-t : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      dsimp only [c]; push_cast; ring
    have hce : Complex.exp (c * (t : ℂ)) = ((Real.exp (-t) * Real.cos t : ℝ) : ℂ) +
        ((Real.exp (-t) * Real.sin t : ℝ) : ℂ) * Complex.I := by
      rw [heq, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
      push_cast; ring
    rw [benchmarkModelF_apply, Complex.imCLM_apply]
    dsimp only [g]
    rw [hce, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
  rw [hbm, imCLM_iteratedDeriv_comp j hg_cd x, Complex.imCLM_apply]
  have hle : ‖(iteratedDeriv j g x).im‖ ≤ ‖iteratedDeriv j g x‖ := by
    rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm _
  refine hle.trans_eq ?_
  rw [show iteratedDeriv j g x = c ^ j * Complex.exp (c * (x : ℂ)) from
      iteratedDeriv_cexp_mul c j x,
    norm_mul, norm_pow, Complex.norm_exp]
  have hnc : ‖c‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [c]; norm_num
  have hre : (c * (x : ℂ)).re = -x := by dsimp only [c]; simp
  rw [hnc, hre]

/-- Weighted $L^2_{\omega^k}(\mathbb{R}^+)$ integrability of `(D + λ)^k (e^{-x} sin x)` for all
`λ > 0` and `k : ℕ`. -/
theorem memLp_shiftedDerivLeft_benchmarkModelF {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    MemLp (shiftedDerivLeft k lam benchmarkModelF) 2 (laguerreWeight k) := by
  let C : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * |lam| ^ (k - j) * Real.sqrt 2 ^ j
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ by positivity
  have hcont : Continuous (shiftedDerivLeft k lam benchmarkModelF) := by
    have hfn : shiftedDerivLeft k lam benchmarkModelF = fun x ↦
        Real.exp (-(lam * x)) •
          iteratedDeriv k (fun t ↦ Real.exp (lam * t) • benchmarkModelF t) x :=
      _root_.funext fun x ↦ shiftedDerivLeft_def k lam benchmarkModelF x
    rw [hfn]
    exact (Real.continuous_exp.comp
        ((continuous_const : Continuous fun _ : ℝ ↦ lam).mul continuous_id).neg).smul
      (((Real.contDiff_exp.comp
        ((contDiff_const : ContDiff ℝ ⊤ fun _ : ℝ ↦ lam).mul contDiff_id)).smul
        contDiff_benchmarkModelF).continuous_iteratedDeriv k (by simp))
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable,
    laguerreWeight_eq_Ioi_withDensity,
    integrable_withDensity_iff (measurable_laguerreWeightDensity (k : ℝ)).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hbound : ∀ x ∈ Ioi (0 : ℝ), ‖shiftedDerivLeft k lam benchmarkModelF x‖ ^ 2 *
      (ENNReal.ofReal (laguerreWeightDensity (k : ℝ) x)).toReal ≤
      C ^ 2 * (x ^ (((k : ℝ) + 1) - 1) * Real.exp (-(2 * x))) := fun x (hx : 0 < x) ↦ by
    rw [ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ x), laguerreWeightDensity_apply,
      ite_eq_left hx, shiftedDerivLeft_eq_sum_choose k lam
        (contDiff_benchmarkModelF.contDiffAt.of_le le_top),
      Real.norm_eq_abs]
    have hpt : |∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * lam ^ (k - j) * iteratedDeriv j benchmarkModelF x| ≤
        C * Real.exp (-x) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, ← Real.norm_eq_abs]
      calc (k.choose j : ℝ) * |lam| ^ (k - j) * ‖iteratedDeriv j benchmarkModelF x‖
          ≤ (k.choose j : ℝ) * |lam| ^ (k - j) * (Real.sqrt 2 ^ j * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left (norm_iteratedDeriv_benchmarkModelF_le j x) (by positivity)
        _ = (k.choose j : ℝ) * |lam| ^ (k - j) * Real.sqrt 2 ^ j * Real.exp (-x) := by ring
    have hsq : |∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * lam ^ (k - j) * iteratedDeriv j benchmarkModelF x| ^ 2 ≤
        (C * Real.exp (-x)) ^ 2 := by
      nlinarith [abs_nonneg (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * lam ^ (k - j) * iteratedDeriv j benchmarkModelF x),
        mul_nonneg hC_nn (Real.exp_pos (-x)).le]
    have hexp2 : (Real.exp (-x)) ^ 2 = Real.exp (-(2 * x)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hk_sub : (k : ℝ) = ((k : ℝ) + 1) - 1 := by ring
    calc _ ≤ (C * Real.exp (-x)) ^ 2 * x ^ (k : ℝ) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hx.le _)
      _ = C ^ 2 * (x ^ (((k : ℝ) + 1) - 1) * Real.exp (-(2 * x))) := by
          rw [mul_pow, hexp2, congrArg (x ^ ·) hk_sub]; ring
  have hint_dom : IntegrableOn (fun x : ℝ ↦ C ^ 2 * (x ^ (((k : ℝ) + 1) - 1) * Real.exp (-(2 * x))))
      (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num : (0 : ℝ) < 2)).const_mul _
  have hdens_meas : AEStronglyMeasurable
      (fun x ↦ (ENNReal.ofReal (laguerreWeightDensity (k : ℝ) x)).toReal)
      (volume.restrict (Ioi 0)) :=
    (measurable_laguerreWeightDensity (k : ℝ)).aestronglyMeasurable.congr
      (.of_forall fun x ↦ (ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ x)).symm)
  refine hint_dom.mono' (AEStronglyMeasurable.mul
      ((hcont.aestronglyMeasurable.mono_measure Measure.restrict_le_self).norm.pow 2)
      hdens_meas)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x hx ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)]
      exact hbound x hx))

/-- Explicit GLF spectral differentiation identity `(D + λ)^k (e^{-x} sin x)` for all
$\lambda > 0$ and $k \le n$. -/
theorem glfCoeff_shiftedDerivLeft_benchmarkModelF {lam : ℝ} (hlam : 0 < lam)
    {k n : ℕ} (hkn : k ≤ n) :
    glfCoeff ℝ (k : ℝ) hlam
        ((memLp_shiftedDerivLeft_benchmarkModelF hlam k).toLp
          (shiftedDerivLeft k lam benchmarkModelF)) (n - k) =
      (-2 * lam) ^ k *
        glfCoeff ℝ 0 hlam
          ((memLp_zero_of_shiftedDerivLeft lam (by
            simpa only [Nat.cast_zero] using memLp_shiftedDerivLeft_benchmarkModelF hlam 0)).toLp
            benchmarkModelF) n :=
  glfCoeff_shiftedDerivLeft_eq_of_contDiffOn hlam le_rfl hkn
    (contDiff_benchmarkModelF.contDiffOn.of_le le_top)
    fun j _ ↦ memLp_shiftedDerivLeft_benchmarkModelF hlam j

/-- Application of Theorem 3.5 (`thm_app_right_asymptotic`) to the Section 3.3 benchmark
$f(x) = e^{-x} \sin x$ (`L1617`, Figure `\label{InitialP}`): the Petrov–Galerkin error converges at
spectral rate $O(N^{-(s + m)/2})$ for every $m \in \mathbb{N}$ and $\lambda > 0$. -/
theorem benchmarkModel_thm_app_right {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) (m : ℕ)
    {c : ℝ} (hc : 1 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → m ≤ N + 1 →
      ∀ {u_N : Lp ℝ 2 (laguerreWeight (-s))},
        IsModelPetrovGalerkinSol s lam hlam N
          ((memLp_zero_of_shiftedDerivLeft lam (by
            simpa only [Nat.cast_zero] using memLp_shiftedDerivLeft_benchmarkModelF hlam 0)).toLp
            benchmarkModelF)
          u_N →
          weightedL2Norm (-s) (fun x ↦ (u_N : ℝ → ℝ) x -
              temperedModelExactSol s lam benchmarkModelF x) ≤
            c * (2 * lam * (N : ℝ)) ^ (-(s + (m : ℝ)) / 2) *
              weightedL2Norm (m : ℝ) (shiftedDerivLeft m lam benchmarkModelF) := by
  obtain ⟨N₀, hN₀⟩ := thm_app_right_asymptotic hs hlam m hc
  refine ⟨N₀, fun N hN hmN {u_N} huN ↦ ?_⟩
  exact hN₀ N hN hmN (contDiff_benchmarkModelF.contDiffOn.of_le le_top)
    (fun k _ ↦ memLp_shiftedDerivLeft_benchmarkModelF hlam k) huN

end Theorem35AndBenchmark

end Papers.arxiv_1703_04942
