module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Musheer Ahmad, Akshay Chopra, "Chaotic
   Dynamic S Boxes Based Substitution Approach for Digital Images", arXiv:1709.07620v1,
   https://arxiv.org/abs/1709.07620. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Dynamics.IntervalMap.TentLogistic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chaotic Maps for `arXiv:1709.07620v1`

Formalization of Sections 3.1 and 3.2 of Musheer Ahmad and Akshay Chopra,
*Chaotic Dynamic S Boxes Based Substitution Approach for Digital Images* (`arXiv:1709.07620v1`):

- **Section 3.1 (Chaotic Logistic Map, Eqn. 1)**: `x(n + 1) = λ · x(n) · (1 - x(n))`.
  We prove interval invariance on `[0, 1]` for `λ ∈ [0, 4]` and on `(0, 1)` for `λ ∈ (0, 4)`,
  global convergence to `0` for `λ ∈ [0, 1]`, global convergence to `1 - 1 / λ` on `(0, 1)` for
  `λ ∈ (1, 3]`, existence and interiority of the period-2 orbit for `λ > 3`, and the derivative
  stability formula `(f ∘ f)'(x_±) = 4 + 2λ - λ²` (showing that the 2-cycle is already repelling
  at `λ = 7/2 ∈ (3, 3.57]`, where period doubling has already occurred beyond `1 + √6`).
- **Section 3.2 (Piece-wise Linear Chaotic Map, Eqn. 2)**: `y(n + 1) = y(n) / p` for
  `0 < y(n) ≤ p` and `(1 - y(n)) / (1 - p)` for `p < y(n) < 1`.
  We prove `[0, 1]`-invariance, `(0, 1)`-invariance off `y = p` together with the boundary value
  `pwlcmStep p p = 1 ∉ (0, 1)`, exact 2-to-1 surjectivity onto `(0, 1)`, local expansion
  (`|deriv| > 1`) on both linear branches, and exact Lebesgue measure preservation on `(0, 1)`.

## Main definitions

- `Papers.arxiv_1709_07620.logisticStep`, `logisticIter`: 1D logistic map and its iterates.
- `Papers.arxiv_1709_07620.logisticPeriodTwoLow`, `logisticPeriodTwoHigh`: period-2 cycle points.
- `Papers.arxiv_1709_07620.pwlcmStep`, `pwlcmIter`: 1D piece-wise linear chaotic map (PWLCM).

## Main results

- `Papers.arxiv_1709_07620.logisticIter_mem_Ioo`: open-interval invariance for `0 < λ < 4`.
- `Papers.arxiv_1709_07620.logisticIter_tendsto_zero`: convergence to `0` for `λ ∈ [0, 1]`.
- `Papers.arxiv_1709_07620.logisticIter_tendsto_fixedPoint`: convergence to `1 - 1/λ` for
  `λ ∈ (1, 3]`.
- `Papers.arxiv_1709_07620.logistic_periodTwo_repelling_at_seven_halves`: repelling 2-cycle at
  `λ = 3.5 ∈ (3, 3.57]`.
- `Papers.arxiv_1709_07620.pwlcmStep_two_preimages`: 2-to-1 surjectivity of PWLCM onto `(0, 1)`.
- `Papers.arxiv_1709_07620.pwlcmStep_measurePreserving`: Lebesgue measure invariance on `(0, 1)`.
-/

public section

namespace Papers.arxiv_1709_07620

open Filter MeasureTheory Set

/-! ### Section 3.1: Chaotic Logistic Map (Eqn. 1) -/

/-- One step of the 1D logistic map `x ↦ λ · x · (1 - x)` (`paper.md`, Section 3.1, Eqn. 1),
reusing `Dynamics.logisticMap` from `PaperLib.Dynamics.IntervalMap.TentLogistic`. -/
abbrev logisticStep (lam x : ℝ) : ℝ :=
  Dynamics.logisticMap lam x

/-- The `n`-th iterate `x(n)` of the 1D logistic map from initial condition `x0`. -/
def logisticIter (lam x0 : ℝ) (n : ℕ) : ℝ :=
  (logisticStep lam)^[n] x0

/-- The zeroth iterate of the logistic map is the initial condition. -/
@[simp]
theorem logisticIter_zero (lam x0 : ℝ) : logisticIter lam x0 0 = x0 := by
  rfl

/-- Recurrence equation `x(n + 1) = λ · x(n) · (1 - x(n))` (`paper.md`, Eqn. 1). -/
@[simp]
theorem logisticIter_succ (lam x0 : ℝ) (n : ℕ) :
    logisticIter lam x0 (n + 1) = logisticStep lam (logisticIter lam x0 n) :=
  Function.iterate_succ_apply' (logisticStep lam) n x0

/-- The logistic step is continuous in the state variable `x`. -/
@[fun_prop]
theorem continuous_logisticStep (lam : ℝ) : Continuous (logisticStep lam) := by
  rw [show logisticStep lam = fun x ↦ lam * x * (1 - x) from rfl]
  fun_prop

/-- Explicit derivative `f'_λ(x) = λ · (1 - 2x)` of the logistic map. -/
theorem hasDerivAt_logisticStep (lam x : ℝ) :
    HasDerivAt (logisticStep lam) (lam * (1 - 2 * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ lam * t) lam x := by
    simpa using (hasDerivAt_id x).const_mul lam
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hmul : HasDerivAt (fun t : ℝ ↦ (lam * t) * (1 - t)) (lam * (1 - x) + lam * x * (-1)) x :=
    h1.mul h2
  have heq : (fun t : ℝ ↦ (lam * t) * (1 - t)) = logisticStep lam := rfl
  rw [heq] at hmul
  convert hmul using 1
  ring

/-- The logistic step satisfies `logisticStep lam x ≤ lam / 4` for `0 ≤ lam`. -/
theorem logisticStep_le_quarter {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    logisticStep lam x ≤ lam / 4 := by
  simp only [logisticStep, Dynamics.logisticMap_def]
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- For `λ ∈ [0, 4]`, the logistic map preserves `[0, 1]`. -/
theorem logisticStep_mem_Icc {lam x : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 4) (hx : x ∈ Icc (0 : ℝ) 1) :
    logisticStep lam x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · simp only [logisticStep, Dynamics.logisticMap_def]
    exact mul_nonneg (mul_nonneg hlam.1 hx.1) (sub_nonneg.mpr hx.2)
  · exact (logisticStep_le_quarter hlam.1 x).trans (by linarith [hlam.2])

/-- All iterates of the logistic map remain in `[0, 1]` for `λ ∈ [0, 4]` and `x₀ ∈ [0, 1]`. -/
theorem logisticIter_mem_Icc {lam x0 : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 4)
    (hx0 : x0 ∈ Icc (0 : ℝ) 1) (n : ℕ) : logisticIter lam x0 n ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact hx0
  | succ k ih =>
    rw [logisticIter_succ]
    exact logisticStep_mem_Icc hlam ih

/-- For `λ ∈ (0, 4)`, the logistic map preserves `(0, 1)` (in particular for `3.57 < λ < 4`). -/
theorem logisticStep_mem_Ioo {lam x : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 4) (hx : x ∈ Ioo (0 : ℝ) 1) :
    logisticStep lam x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · simp only [logisticStep, Dynamics.logisticMap_def]
    exact mul_pos (mul_pos hlam.1 hx.1) (sub_pos.mpr hx.2)
  · exact (logisticStep_le_quarter hlam.1.le x).trans_lt (by linarith [hlam.2])

/-- All iterates of the logistic map remain in `(0, 1)` for `λ ∈ (0, 4)` and `x₀ ∈ (0, 1)`. -/
theorem logisticIter_mem_Ioo {lam x0 : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 4)
    (hx0 : x0 ∈ Ioo (0 : ℝ) 1) (n : ℕ) : logisticIter lam x0 n ∈ Ioo (0 : ℝ) 1 := by
  induction n with
  | zero => exact hx0
  | succ k ih =>
    rw [logisticIter_succ]
    exact logisticStep_mem_Ioo hlam ih

/-- Characterization of fixed points of the logistic map: `x = 0` or `λx = λ - 1`. -/
theorem logisticStep_eq_self_iff (lam x : ℝ) :
    logisticStep lam x = x ↔ x = 0 ∨ lam * x = lam - 1 := by
  simp only [logisticStep, Dynamics.logisticMap_def]
  constructor
  · intro h
    have hfac : x * (lam * x - (lam - 1)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hx | hx
    · exact Or.inl hx
    · exact Or.inr (by linarith)
  · rintro (rfl | h)
    · ring
    · calc
        lam * x * (1 - x) = (lam - 1) * (1 - x) := by rw [h]
        _ = lam - 1 - lam * x + x := by ring
        _ = x := by linarith

/-- For `λ ≠ 0`, `1 - 1 / λ` is a fixed point of the logistic map. -/
theorem logisticStep_fixed_nonzero {lam : ℝ} (hlam : lam ≠ 0) :
    logisticStep lam (1 - 1 / lam) = 1 - 1 / lam := by
  simp only [logisticStep, Dynamics.logisticMap_def]
  field_simp
  ring

/-- Polynomial factorization of `f(f(x)) - x` isolating fixed points and the period-2 factor. -/
theorem logisticStep_two_sub_self (lam x : ℝ) :
    logisticStep lam (logisticStep lam x) - x =
      (logisticStep lam x - x) * (lam ^ 2 * x ^ 2 - lam * (lam + 1) * x + (lam + 1)) := by
  simp only [logisticStep, Dynamics.logisticMap_def]
  ring

/-- For `λ ∈ [0, 1]` and `x₀ ∈ [0, 1]`, the logistic orbit converges to `0` (`paper.md`, §3.1). -/
theorem logisticIter_tendsto_zero {lam x0 : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hx0 : x0 ∈ Icc (0 : ℝ) 1) :
    Tendsto (logisticIter lam x0) atTop (nhds 0) := by
  have hmem : ∀ n, logisticIter lam x0 n ∈ Icc (0 : ℝ) 1 :=
    logisticIter_mem_Icc ⟨hlam.1, hlam.2.trans (by norm_num)⟩ hx0
  have hanti : Antitone (logisticIter lam x0) :=
    antitone_nat_of_succ_le fun n ↦ by
      rw [logisticIter_succ]
      simp only [logisticStep, Dynamics.logisticMap_def]
      have hn := hmem n
      have h1 : lam * logisticIter lam x0 n ≤ logisticIter lam x0 n :=
        mul_le_of_le_one_left hn.1 hlam.2
      have h2 : lam * logisticIter lam x0 n * (1 - logisticIter lam x0 n) ≤
          lam * logisticIter lam x0 n :=
        mul_le_of_le_one_right (mul_nonneg hlam.1 hn.1) (by linarith [hn.1])
      exact h2.trans h1
  have hbdd : BddBelow (range (logisticIter lam x0)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (hmem n).1⟩
  set L := ⨅ n, logisticIter lam x0 n
  have hlim : Tendsto (logisticIter lam x0) atTop (nhds L) := tendsto_atTop_ciInf hanti hbdd
  have hlim_succ : Tendsto (fun n ↦ logisticIter lam x0 (n + 1)) atTop (nhds L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hlim_step : Tendsto (fun n ↦ logisticStep lam (logisticIter lam x0 n)) atTop
      (nhds (logisticStep lam L)) :=
    ((continuous_logisticStep lam).tendsto L).comp hlim
  have hfix : logisticStep lam L = L :=
    tendsto_nhds_unique hlim_step (by simpa only [logisticIter_succ] using hlim_succ)
  have hL_nonneg : 0 ≤ L := le_ciInf fun n ↦ (hmem n).1
  have hL_zero : L = 0 := by
    rcases (logisticStep_eq_self_iff lam L).mp hfix with h0 | h1
    · exact h0
    · have hprod : 0 ≤ lam * L := mul_nonneg hlam.1 hL_nonneg
      have hle : lam - 1 ≤ 0 := sub_nonpos.mpr hlam.2
      have hlam1 : lam = 1 := by linarith
      rw [hlam1] at h1
      linarith
  simpa [hL_zero] using hlim

private theorem logisticIter_shift_eq (lam x0 : ℝ) (k n : ℕ) :
    logisticIter lam x0 (k + n) = logisticIter lam (logisticIter lam x0 k) n := by
  simp only [logisticIter]
  rw [Nat.add_comm, Function.iterate_add_apply]

private theorem logisticStep_antitoneOn_half_one {lam : ℝ} (hlam : 0 ≤ lam) :
    AntitoneOn (logisticStep lam) (Icc (1 / 2 : ℝ) 1) := by
  intro x hx y hy hxy
  simp only [logisticStep, Dynamics.logisticMap_def]
  have hdiff : lam * x * (1 - x) - lam * y * (1 - y) = lam * (y - x) * (x + y - 1) := by ring
  have hnn : 0 ≤ lam * (y - x) * (x + y - 1) :=
    mul_nonneg (mul_nonneg hlam (sub_nonneg.mpr hxy)) (by linarith [hx.1, hy.1])
  linarith

private theorem logisticStep_monotoneOn_zero_half {lam : ℝ} (hlam : 0 ≤ lam) :
    MonotoneOn (logisticStep lam) (Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  simp only [logisticStep, Dynamics.logisticMap_def]
  have hdiff : lam * y * (1 - y) - lam * x * (1 - x) = lam * (y - x) * (1 - x - y) := by ring
  have hnn : 0 ≤ lam * (y - x) * (1 - x - y) :=
    mul_nonneg (mul_nonneg hlam (sub_nonneg.mpr hxy)) (by linarith [hx.2, hy.2])
  linarith

private theorem logistic_quad_pos {lam x : ℝ} (hlam1 : 1 < lam) (hlam3 : lam ≤ 3)
    (hneq : x ≠ 1 - 1 / lam) :
    0 < lam ^ 2 * x ^ 2 - lam * (lam + 1) * x + (lam + 1) := by
  have h4 : 4 * (lam ^ 2 * x ^ 2 - lam * (lam + 1) * x + (lam + 1)) =
      (2 * lam * x - (lam + 1)) ^ 2 + (lam + 1) * (3 - lam) := by ring
  rcases lt_or_eq_of_le hlam3 with hlt | rfl
  · have hpos : 0 < (lam + 1) * (3 - lam) := by nlinarith
    nlinarith [sq_nonneg (2 * lam * x - (lam + 1))]
  · have hnz : 2 * (3 : ℝ) * x - (3 + 1) ≠ 0 := by
      intro h
      apply hneq
      linarith
    have hsq : 0 < (2 * (3 : ℝ) * x - (3 + 1)) ^ 2 := sq_pos_of_ne_zero hnz
    linarith

private theorem logisticStep_quarter_ge_half {lam : ℝ} (hlam2 : 2 < lam) (hlam3 : lam ≤ 3) :
    (1 / 2 : ℝ) ≤ logisticStep lam (lam / 4) := by
  have hdiff : logisticStep lam (lam / 4) - 1 / 2 =
      (lam - 2) * ((3 - lam) * (lam + 1) + 1) / 16 := by
    simp only [logisticStep, Dynamics.logisticMap_def]; ring
  have hnn : 0 ≤ (lam - 2) * ((3 - lam) * (lam + 1) + 1) :=
    mul_nonneg (by linarith) (by nlinarith)
  linarith

private theorem logistic_two_iter_tendsto_of_mem_Icc_left {lam y0 : ℝ} (hlam2 : 2 < lam)
    (hlam3 : lam ≤ 3) (hy : y0 ∈ Icc (1 / 2 : ℝ) (1 - 1 / lam)) :
    Tendsto (fun k ↦ (logisticStep lam ∘ logisticStep lam)^[k] y0) atTop
      (nhds (1 - 1 / lam)) := by
  set f := logisticStep lam
  set g := f ∘ f
  set p := 1 - 1 / lam
  have hlam0 : 0 < lam := by linarith
  have hp_gt : 1 / 2 < p := by
    have : 1 / lam < 1 / 2 := by rw [div_lt_div_iff₀ hlam0 (by norm_num)]; linarith
    linarith
  have hp_le : p ≤ lam / 4 := by
    have hsq : 0 ≤ (lam - 2) ^ 2 / (4 * lam) := div_nonneg (sq_nonneg _) (by linarith)
    have hdiff : lam / 4 - p = (lam - 2) ^ 2 / (4 * lam) := by
      dsimp only [p]; field_simp; ring
    linarith
  have hf_fix : f p = p := logisticStep_fixed_nonzero hlam0.ne'
  have hf_maps : ∀ x ∈ Icc (1 / 2 : ℝ) (lam / 4), f x ∈ Icc (1 / 2 : ℝ) (lam / 4) := by
    intro x hx
    refine ⟨?_, logisticStep_le_quarter hlam0.le x⟩
    exact (logisticStep_quarter_ge_half hlam2 hlam3).trans
      (logisticStep_antitoneOn_half_one hlam0.le
        ⟨hx.1, hx.2.trans (by linarith)⟩ ⟨by linarith, by linarith⟩ hx.2)
  have hg_pres : ∀ x ∈ Icc (1 / 2 : ℝ) p, g x ∈ Icc (1 / 2 : ℝ) p := by
    intro x hx
    have hx' : x ∈ Icc (1 / 2 : ℝ) (lam / 4) := ⟨hx.1, hx.2.trans hp_le⟩
    have hfx_mem : f x ∈ Icc (1 / 2 : ℝ) (lam / 4) := hf_maps x hx'
    have hfx_ge : p ≤ f x := by
      rw [← hf_fix]
      exact logisticStep_antitoneOn_half_one hlam0.le
        ⟨hx.1, hx.2.trans (by linarith [hp_le])⟩ ⟨hp_gt.le, by linarith [hp_le]⟩ hx.2
    refine ⟨(hf_maps (f x) hfx_mem).1, ?_⟩
    change f (f x) ≤ p
    rw [← hf_fix]
    exact logisticStep_antitoneOn_half_one hlam0.le
      ⟨hp_gt.le, by linarith [hp_le]⟩ ⟨hfx_mem.1, hfx_mem.2.trans (by linarith)⟩ hfx_ge
  have hmem : ∀ k, g^[k] y0 ∈ Icc (1 / 2 : ℝ) p := by
    intro k
    induction k with
    | zero => exact hy
    | succ k ih => rw [Function.iterate_succ_apply']; exact hg_pres _ ih
  have hmono : Monotone (fun k ↦ g^[k] y0) :=
    monotone_nat_of_le_succ fun k ↦ by
      rw [Function.iterate_succ_apply']
      set x := g^[k] y0
      have hx := hmem k
      have hsub : g x - x =
          (f x - x) * (lam ^ 2 * x ^ 2 - lam * (lam + 1) * x + (lam + 1)) :=
        logisticStep_two_sub_self lam x
      have hfx_ge : 0 ≤ f x - x := by
        have hfx : f x - x = lam * x * (p - x) := by
          dsimp only [f, p]; simp only [logisticStep, Dynamics.logisticMap_def]; field_simp; ring
        rw [hfx]
        exact mul_nonneg (mul_nonneg hlam0.le (by linarith [hx.1])) (sub_nonneg.mpr hx.2)
      have hq_nonneg : 0 ≤ lam ^ 2 * x ^ 2 - lam * (lam + 1) * x + (lam + 1) := by
        by_cases hxp : x = p
        · rw [hxp]; dsimp only [p]
          have hval : lam ^ 2 * (1 - 1 / lam) ^ 2 - lam * (lam + 1) * (1 - 1 / lam) +
              (lam + 1) = 3 - lam := by field_simp; ring
          linarith
        · exact (logistic_quad_pos (by linarith) hlam3 hxp).le
      nlinarith
  have hbdd : BddAbove (range (fun k ↦ g^[k] y0)) :=
    ⟨p, by rintro _ ⟨k, rfl⟩; exact (hmem k).2⟩
  set L := ⨆ k, g^[k] y0
  have hlim : Tendsto (fun k ↦ g^[k] y0) atTop (nhds L) := tendsto_atTop_ciSup hmono hbdd
  have hlim_succ : Tendsto (fun k ↦ g (g^[k] y0)) atTop (nhds L) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr hlim
    simpa only [Function.iterate_succ_apply'] using h1
  have hg_cont : Continuous g := (continuous_logisticStep lam).comp (continuous_logisticStep lam)
  have hg_fix : g L = L :=
    tendsto_nhds_unique ((hg_cont.tendsto L).comp hlim) hlim_succ
  have hL_ge : 1 / 2 ≤ L := le_ciSup_of_le hbdd 0 hy.1
  have hL_eq : L = p := by
    by_contra hneq
    have hq_pos := logistic_quad_pos (by linarith) hlam3 hneq
    have hg_eq : f (f L) = L := hg_fix
    have hprod : (f L - L) * (lam ^ 2 * L ^ 2 - lam * (lam + 1) * L + (lam + 1)) = 0 := by
      rw [← logisticStep_two_sub_self]; exact sub_eq_zero.mpr hg_eq
    have hfL : f L = L := by
      rcases mul_eq_zero.mp hprod with h0 | h0
      · linarith
      · linarith
    rcases (logisticStep_eq_self_iff lam L).mp hfL with h0 | h1
    · linarith
    · apply hneq; dsimp only [p]; field_simp; linarith
  rwa [hL_eq] at hlim

private theorem logistic_two_iter_tendsto_of_mem_Icc_right {lam y0 : ℝ} (hlam2 : 2 < lam)
    (hlam3 : lam ≤ 3) (hy : y0 ∈ Icc (1 - 1 / lam) (lam / 4)) :
    Tendsto (fun k ↦ (logisticStep lam ∘ logisticStep lam)^[k] y0) atTop
      (nhds (1 - 1 / lam)) := by
  set f := logisticStep lam
  set p := 1 - 1 / lam
  have hlam0 : 0 < lam := by linarith
  have hp_gt : 1 / 2 < p := by
    have : 1 / lam < 1 / 2 := by rw [div_lt_div_iff₀ hlam0 (by norm_num)]; linarith
    linarith
  have hf_fix : f p = p := logisticStep_fixed_nonzero hlam0.ne'
  have hfy_ge : 1 / 2 ≤ f y0 :=
    (logisticStep_quarter_ge_half hlam2 hlam3).trans
      (logisticStep_antitoneOn_half_one hlam0.le
        ⟨hp_gt.le.trans hy.1, hy.2.trans (by linarith)⟩ ⟨by linarith, by linarith⟩ hy.2)
  have hfy_le : f y0 ≤ p := by
    rw [← hf_fix]
    exact logisticStep_antitoneOn_half_one hlam0.le
      ⟨hp_gt.le, by linarith [hy.1, hy.2]⟩ ⟨hp_gt.le.trans hy.1, hy.2.trans (by linarith)⟩ hy.1
  have hleft := logistic_two_iter_tendsto_of_mem_Icc_left hlam2 hlam3 ⟨hfy_ge, hfy_le⟩
  have hshift : Tendsto (fun k ↦ f ((f ∘ f)^[k] (f y0))) atTop (nhds (f p)) :=
    ((continuous_logisticStep lam).tendsto p).comp hleft
  rw [hf_fix] at hshift
  have hcomm : ∀ k, f ((f ∘ f)^[k] (f y0)) = (f ∘ f)^[k + 1] y0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' (f ∘ f) k (f y0),
        Function.iterate_succ_apply' (f ∘ f) (k + 1) y0]
      dsimp only [Function.comp_apply] at ih ⊢
      rw [← ih]
  simp_rw [hcomm] at hshift
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- For `λ ∈ (1, 3]` and `x₀ ∈ (0, 1)`, the logistic orbit converges to the nonzero fixed point
`1 - 1 / λ` (`paper.md`, Section 3.1). -/
theorem logisticIter_tendsto_fixedPoint {lam x0 : ℝ} (hlam : lam ∈ Ioc (1 : ℝ) 3)
    (hx0 : x0 ∈ Ioo (0 : ℝ) 1) :
    Tendsto (logisticIter lam x0) atTop (nhds (1 - 1 / lam)) := by
  set f := logisticStep lam
  set p := 1 - 1 / lam
  have hlam0 : 0 < lam := by linarith [hlam.1]
  have hlamIoo : lam ∈ Ioo (0 : ℝ) 4 := ⟨hlam0, by linarith [hlam.2]⟩
  have hf_fix : f p = p := logisticStep_fixed_nonzero hlam0.ne'
  by_cases hlam2 : lam ≤ 2
  · -- Case 1 < λ ≤ 2: x₁ ∈ (0, 1/2], where f is monotone and converges monotonically to p.
    set x1 := logisticIter lam x0 1
    have hx1_pos : 0 < x1 := (logisticIter_mem_Ioo hlamIoo hx0 1).1
    have hx1_half : x1 ≤ 1 / 2 :=
      (logisticStep_le_quarter hlam0.le x0).trans (by linarith)
    have hp_pos : 0 < p := by
      have : 1 / lam < 1 := (div_lt_one hlam0).mpr hlam.1
      linarith
    have hp_half : p ≤ 1 / 2 := by
      have : 1 / 2 ≤ 1 / lam := by rw [div_le_div_iff₀ (by norm_num) hlam0]; linarith
      linarith
    suffices h1 : Tendsto (logisticIter lam x1) atTop (nhds p) by
      have heq : (fun n ↦ logisticIter lam x0 (n + 1)) = logisticIter lam x1 := by
        funext n
        rw [Nat.add_comm, logisticIter_shift_eq]
      exact (tendsto_add_atTop_iff_nat 1).mp (heq ▸ h1)
    rcases le_or_gt x1 p with hx1p | hpx1
    · have hmem : ∀ n, logisticIter lam x1 n ∈ Icc x1 p := by
        intro n
        induction n with
        | zero => exact ⟨le_rfl, hx1p⟩
        | succ k ih =>
          rw [logisticIter_succ]
          refine ⟨ih.1.trans ?_, ?_⟩
          · have hdiff : f (logisticIter lam x1 k) - logisticIter lam x1 k =
                lam * logisticIter lam x1 k * (p - logisticIter lam x1 k) := by
              dsimp only [f, p]
              simp only [logisticStep, Dynamics.logisticMap_def]
              field_simp
              ring
            have hnn : 0 ≤ lam * logisticIter lam x1 k * (p - logisticIter lam x1 k) :=
              mul_nonneg (mul_nonneg hlam0.le (hx1_pos.le.trans ih.1)) (sub_nonneg.mpr ih.2)
            exact sub_nonneg.mp (hdiff.symm ▸ hnn)
          · rw [← hf_fix]
            exact logisticStep_monotoneOn_zero_half hlam0.le
              ⟨by linarith [ih.1], ih.2.trans hp_half⟩ ⟨hp_pos.le, hp_half⟩ ih.2
      have hmono : Monotone (logisticIter lam x1) :=
        monotone_nat_of_le_succ fun k ↦ by
          rw [logisticIter_succ]
          have hdiff : f (logisticIter lam x1 k) - logisticIter lam x1 k =
              lam * logisticIter lam x1 k * (p - logisticIter lam x1 k) := by
            dsimp only [f, p]; simp only [logisticStep, Dynamics.logisticMap_def]; field_simp; ring
          have hk := hmem k
          have hnn : 0 ≤ lam * logisticIter lam x1 k * (p - logisticIter lam x1 k) :=
            mul_nonneg (mul_nonneg hlam0.le (hx1_pos.le.trans hk.1)) (sub_nonneg.mpr hk.2)
          exact sub_nonneg.mp (hdiff.symm ▸ hnn)
      have hbdd : BddAbove (range (logisticIter lam x1)) :=
        ⟨p, by rintro _ ⟨k, rfl⟩; exact (hmem k).2⟩
      set L := ⨆ k, logisticIter lam x1 k
      have hlim : Tendsto (logisticIter lam x1) atTop (nhds L) := tendsto_atTop_ciSup hmono hbdd
      have hlim_succ : Tendsto (fun k ↦ f (logisticIter lam x1 k)) atTop (nhds L) := by
        simpa only [logisticIter_succ] using (tendsto_add_atTop_iff_nat 1).mpr hlim
      have hfix : f L = L :=
        tendsto_nhds_unique (((continuous_logisticStep lam).tendsto L).comp hlim) hlim_succ
      have hL_pos : 0 < L := hx1_pos.trans_le (le_ciSup_of_le hbdd 0 le_rfl)
      have hLp : L = p := by
        rcases (logisticStep_eq_self_iff lam L).mp hfix with h0 | h1
        · linarith
        · dsimp only [p]; field_simp; linarith
      rwa [hLp] at hlim
    · have hmem : ∀ n, logisticIter lam x1 n ∈ Icc p x1 := by
        intro n
        induction n with
        | zero => exact ⟨hpx1.le, le_rfl⟩
        | succ k ih =>
          rw [logisticIter_succ]
          refine ⟨?_, ?_⟩
          · rw [← hf_fix]
            exact logisticStep_monotoneOn_zero_half hlam0.le
              ⟨hp_pos.le, hp_half⟩ ⟨by linarith [ih.1], ih.2.trans hx1_half⟩ ih.1
          · have hdiff : logisticIter lam x1 k - f (logisticIter lam x1 k) =
                lam * logisticIter lam x1 k * (logisticIter lam x1 k - p) := by
              dsimp only [f, p]
              simp only [logisticStep, Dynamics.logisticMap_def]
              field_simp
              ring
            have hnn : 0 ≤ lam * logisticIter lam x1 k * (logisticIter lam x1 k - p) :=
              mul_nonneg (mul_nonneg hlam0.le (hp_pos.le.trans ih.1)) (sub_nonneg.mpr ih.1)
            have hle : f (logisticIter lam x1 k) ≤ logisticIter lam x1 k :=
              sub_nonneg.mp (hdiff.symm ▸ hnn)
            exact hle.trans ih.2
      have hanti : Antitone (logisticIter lam x1) :=
        antitone_nat_of_succ_le fun k ↦ by
          rw [logisticIter_succ]
          have hdiff : logisticIter lam x1 k - f (logisticIter lam x1 k) =
              lam * logisticIter lam x1 k * (logisticIter lam x1 k - p) := by
            dsimp only [f, p]; simp only [logisticStep, Dynamics.logisticMap_def]; field_simp; ring
          have hk := hmem k
          have hnn : 0 ≤ lam * logisticIter lam x1 k * (logisticIter lam x1 k - p) :=
            mul_nonneg (mul_nonneg hlam0.le (hp_pos.le.trans hk.1)) (sub_nonneg.mpr hk.1)
          exact sub_nonneg.mp (hdiff.symm ▸ hnn)
      have hbdd : BddBelow (range (logisticIter lam x1)) :=
        ⟨p, by rintro _ ⟨k, rfl⟩; exact (hmem k).1⟩
      set L := ⨅ k, logisticIter lam x1 k
      have hlim : Tendsto (logisticIter lam x1) atTop (nhds L) := tendsto_atTop_ciInf hanti hbdd
      have hlim_succ : Tendsto (fun k ↦ f (logisticIter lam x1 k)) atTop (nhds L) := by
        simpa only [logisticIter_succ] using (tendsto_add_atTop_iff_nat 1).mpr hlim
      have hfix : f L = L :=
        tendsto_nhds_unique (((continuous_logisticStep lam).tendsto L).comp hlim) hlim_succ
      have hL_pos : 0 < L := hp_pos.trans_le (le_ciInf fun k ↦ (hmem k).1)
      have hLp : L = p := by
        rcases (logisticStep_eq_self_iff lam L).mp hfix with h0 | h1
        · linarith
        · dsimp only [p]; field_simp; linarith
      rwa [hLp] at hlim
  · -- Case 2 < λ ≤ 3: orbit enters [1/2, λ/4], where even & odd subsequences both converge to p.
    push Not at hlam2
    have hp_gt : 1 / 2 < p := by
      have : 1 / lam < 1 / 2 := by rw [div_lt_div_iff₀ hlam0 (by norm_num)]; linarith
      linarith
    have hEntry : ∃ N : ℕ, logisticIter lam x0 N ∈ Icc (1 / 2 : ℝ) (lam / 4) := by
      by_contra hNone
      push Not at hNone
      have hlt : ∀ k : ℕ, logisticIter lam x0 (k + 1) < 1 / 2 := by
        intro k
        by_contra hge
        push Not at hge
        have hle : logisticIter lam x0 (k + 1) ≤ lam / 4 := by
          rw [logisticIter_succ]; exact logisticStep_le_quarter hlam0.le _
        exact hNone (k + 1) ⟨hge, hle⟩
      set y := fun k ↦ logisticIter lam x0 (k + 1)
      have hy_pos : ∀ k, 0 < y k := fun k ↦ (logisticIter_mem_Ioo hlamIoo hx0 (k + 1)).1
      have hmono : Monotone y :=
        monotone_nat_of_le_succ fun k ↦ by
          have hy_succ : y (k + 1) = f (y k) := logisticIter_succ lam x0 (k + 1)
          rw [hy_succ]
          have hdiff : f (y k) - y k = lam * y k * (p - y k) := by
            dsimp only [f, p]; simp only [logisticStep, Dynamics.logisticMap_def]; field_simp; ring
          have hnn : 0 ≤ lam * y k * (p - y k) :=
            mul_nonneg (mul_nonneg hlam0.le (hy_pos k).le) (by linarith [hlt k])
          exact sub_nonneg.mp (hdiff.symm ▸ hnn)
      have hbdd : BddAbove (range y) := ⟨1 / 2, by rintro _ ⟨k, rfl⟩; exact (hlt k).le⟩
      set L := ⨆ k, y k
      have hlim : Tendsto y atTop (nhds L) := tendsto_atTop_ciSup hmono hbdd
      have hlim_succ : Tendsto (fun k ↦ f (y k)) atTop (nhds L) := by
        have h1 : (fun k ↦ f (y k)) = fun k ↦ y (k + 1) := by
          funext k; exact (logisticIter_succ lam x0 (k + 1)).symm
        rw [h1]
        exact (tendsto_add_atTop_iff_nat 1).mpr hlim
      have hfix : f L = L :=
        tendsto_nhds_unique (((continuous_logisticStep lam).tendsto L).comp hlim) hlim_succ
      have hL_pos : 0 < L := (hy_pos 0).trans_le (le_ciSup_of_le hbdd 0 le_rfl)
      have hL_le : L ≤ 1 / 2 := ciSup_le fun k ↦ (hlt k).le
      rcases (logisticStep_eq_self_iff lam L).mp hfix with h0 | h1
      · linarith
      · have hLp : L = p := by dsimp only [p]; field_simp; linarith
        linarith
    obtain ⟨N, hN⟩ := hEntry
    set y0 := logisticIter lam x0 N
    have hf_maps : f y0 ∈ Icc (1 / 2 : ℝ) (lam / 4) :=
      ⟨(logisticStep_quarter_ge_half hlam2 hlam.2).trans
        (logisticStep_antitoneOn_half_one hlam0.le
          ⟨hN.1, hN.2.trans (by linarith [hlam.2])⟩ ⟨by linarith, by linarith [hlam.2]⟩ hN.2),
       logisticStep_le_quarter hlam0.le y0⟩
    have hTwoTendsto : ∀ z ∈ Icc (1 / 2 : ℝ) (lam / 4),
        Tendsto (fun k ↦ (f ∘ f)^[k] z) atTop (nhds p) := by
      intro z hz
      rcases le_or_gt z p with hzp | hpz
      · exact logistic_two_iter_tendsto_of_mem_Icc_left hlam2 hlam.2 ⟨hz.1, hzp⟩
      · exact logistic_two_iter_tendsto_of_mem_Icc_right hlam2 hlam.2 ⟨hpz.le, hz.2⟩
    have heven : Tendsto (fun k ↦ logisticIter lam y0 (2 * k)) atTop (nhds p) := by
      have heq : (fun k ↦ logisticIter lam y0 (2 * k)) = fun k ↦ (f ∘ f)^[k] y0 := by
        funext k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Nat.mul_succ, logisticIter_succ, logisticIter_succ,
            Function.iterate_succ_apply', Function.comp_apply, ih]
      rw [heq]
      exact hTwoTendsto y0 hN
    have hodd : Tendsto (fun k ↦ logisticIter lam y0 (2 * k + 1)) atTop (nhds p) := by
      have heq : (fun k ↦ logisticIter lam y0 (2 * k + 1)) = fun k ↦ (f ∘ f)^[k] (f y0) := by
        funext k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Nat.mul_succ, logisticIter_succ, logisticIter_succ,
            Function.iterate_succ_apply', Function.comp_apply, ih]
      rw [heq]
      exact hTwoTendsto (f y0) hf_maps
    have hy0_lim : Tendsto (logisticIter lam y0) atTop (nhds p) := by
      rw [Metric.tendsto_atTop] at heven hodd ⊢
      intro ε hε
      obtain ⟨K1, hK1⟩ := heven ε hε
      obtain ⟨K2, hK2⟩ := hodd ε hε
      refine ⟨2 * max K1 K2, fun n hn ↦ ?_⟩
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact hK1 k (by omega)
      · exact hK2 k (by omega)
    have hshift : (fun n ↦ logisticIter lam x0 (n + N)) = logisticIter lam y0 := by
      funext n
      rw [Nat.add_comm, logisticIter_shift_eq]
    exact (tendsto_add_atTop_iff_nat N).mp (hshift ▸ hy0_lim)

/-- Lower point of the logistic map's period-2 cycle for `λ > 3`. -/
noncomputable def logisticPeriodTwoLow (lam : ℝ) : ℝ :=
  (lam + 1 - Real.sqrt ((lam + 1) * (lam - 3))) / (2 * lam)

/-- Upper point of the logistic map's period-2 cycle for `λ > 3`. -/
noncomputable def logisticPeriodTwoHigh (lam : ℝ) : ℝ :=
  (lam + 1 + Real.sqrt ((lam + 1) * (lam - 3))) / (2 * lam)

/-- The two points of the period-2 orbit are strictly distinct for `λ > 3`. -/
theorem logisticPeriodTwoLow_lt_high {lam : ℝ} (hlam : 3 < lam) :
    logisticPeriodTwoLow lam < logisticPeriodTwoHigh lam := by
  unfold logisticPeriodTwoLow logisticPeriodTwoHigh
  have hsqrt : 0 < Real.sqrt ((lam + 1) * (lam - 3)) :=
    Real.sqrt_pos.mpr (by nlinarith)
  have hden : 0 < 2 * lam := by linarith
  rw [div_lt_div_iff_of_pos_right hden]
  linarith

/-- The logistic map sends `logisticPeriodTwoLow λ` to `logisticPeriodTwoHigh λ` for `λ > 3`. -/
theorem logisticStep_periodTwoLow {lam : ℝ} (hlam : 3 < lam) :
    logisticStep lam (logisticPeriodTwoLow lam) = logisticPeriodTwoHigh lam := by
  simp only [logisticStep, Dynamics.logisticMap_def]
  unfold logisticPeriodTwoLow logisticPeriodTwoHigh
  have hlam0 : lam ≠ 0 := by linarith
  have hsq : Real.sqrt ((lam + 1) * (lam - 3)) ^ 2 = (lam + 1) * (lam - 3) :=
    Real.sq_sqrt (by nlinarith)
  field_simp
  nlinarith

/-- The logistic map sends `logisticPeriodTwoHigh λ` to `logisticPeriodTwoLow λ` for `λ > 3`. -/
theorem logisticStep_periodTwoHigh {lam : ℝ} (hlam : 3 < lam) :
    logisticStep lam (logisticPeriodTwoHigh lam) = logisticPeriodTwoLow lam := by
  simp only [logisticStep, Dynamics.logisticMap_def]
  unfold logisticPeriodTwoLow logisticPeriodTwoHigh
  have hlam0 : lam ≠ 0 := by linarith
  have hsq : Real.sqrt ((lam + 1) * (lam - 3)) ^ 2 = (lam + 1) * (lam - 3) :=
    Real.sq_sqrt (by nlinarith)
  field_simp
  nlinarith

/-- Both period-2 cycle points lie strictly inside `(0, 1)` for all `λ > 3`. -/
theorem logisticPeriodTwo_mem_Ioo {lam : ℝ} (hlam3 : 3 < lam) :
    logisticPeriodTwoLow lam ∈ Ioo (0 : ℝ) 1 ∧ logisticPeriodTwoHigh lam ∈ Ioo (0 : ℝ) 1 := by
  unfold logisticPeriodTwoLow logisticPeriodTwoHigh
  have hden : 0 < 2 * lam := by linarith
  have hsq : Real.sqrt ((lam + 1) * (lam - 3)) ^ 2 = (lam + 1) * (lam - 3) :=
    Real.sq_sqrt (by nlinarith)
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((lam + 1) * (lam - 3)) := Real.sqrt_nonneg _
  have hlt1 : Real.sqrt ((lam + 1) * (lam - 3)) < lam - 1 := by
    nlinarith [sq_nonneg (Real.sqrt ((lam + 1) * (lam - 3)) - (lam - 1))]
  have hlt2 : Real.sqrt ((lam + 1) * (lam - 3)) < lam + 1 := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact div_pos (by linarith) hden
  · rw [div_lt_one hden]; linarith
  · exact div_pos (by linarith) hden
  · rw [div_lt_one hden]; linarith

/-- Explicit multiplier `(f ∘ f)'(x_-) = 4 + 2λ - λ²` of the period-2 orbit for `λ > 3`. -/
theorem hasDerivAt_logisticStep_comp_periodTwoLow {lam : ℝ} (hlam : 3 < lam) :
    HasDerivAt (fun x ↦ logisticStep lam (logisticStep lam x)) (4 + 2 * lam - lam ^ 2)
      (logisticPeriodTwoLow lam) := by
  have h1 := hasDerivAt_logisticStep lam (logisticPeriodTwoLow lam)
  have h2 := hasDerivAt_logisticStep lam (logisticPeriodTwoHigh lam)
  rw [← logisticStep_periodTwoLow hlam] at h2
  have hcomp : HasDerivAt (fun x ↦ logisticStep lam (logisticStep lam x))
      ((lam * (1 - 2 * logisticStep lam (logisticPeriodTwoLow lam))) *
        (lam * (1 - 2 * logisticPeriodTwoLow lam))) (logisticPeriodTwoLow lam) :=
    h2.comp (logisticPeriodTwoLow lam) h1
  convert hcomp using 1
  rw [logisticStep_periodTwoLow hlam]
  unfold logisticPeriodTwoLow logisticPeriodTwoHigh
  have hlam0 : lam ≠ 0 := by linarith
  have hsq : Real.sqrt ((lam + 1) * (lam - 3)) ^ 2 = (lam + 1) * (lam - 3) :=
    Real.sq_sqrt (by nlinarith)
  field_simp
  nlinarith

/-- Formalization note witness for `paper.md`, Section 3.1: at `λ = 7/2 ∈ (3, 3.57]`, the
period-2 orbit is already repelling (`|(f ∘ f)'(x_-)| = 5/4 > 1`), since period doubling to
period 4 occurs at `1 + √6 ≈ 3.4495 < 3.57`. -/
theorem logistic_periodTwo_repelling_at_seven_halves :
    (3 : ℝ) < 7 / 2 ∧ (7 / 2 : ℝ) ≤ 357 / 100 ∧
      HasDerivAt (fun x ↦ logisticStep (7 / 2) (logisticStep (7 / 2) x)) (-5 / 4)
        (logisticPeriodTwoLow (7 / 2)) ∧
      (1 : ℝ) < |-5 / 4| := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  convert hasDerivAt_logisticStep_comp_periodTwoLow (lam := 7 / 2) (by norm_num) using 1
  norm_num

/-! ### Section 3.2: Piece-wise Linear Chaotic Map (Eqn. 2) -/

/-- One step of the piece-wise linear chaotic map (`paper.md`, Section 3.2, Eqn. 2):
`y / p` if `y ≤ p`, else `(1 - y) / (1 - p)`. -/
noncomputable def pwlcmStep (p y : ℝ) : ℝ :=
  if y ≤ p then y / p else (1 - y) / (1 - p)

/-- The `n`-th iterate `y(n)` of the piece-wise linear chaotic map from initial condition `y0`. -/
noncomputable def pwlcmIter (p y0 : ℝ) (n : ℕ) : ℝ :=
  (pwlcmStep p)^[n] y0

/-- The zeroth iterate of PWLCM is the initial condition. -/
@[simp]
theorem pwlcmIter_zero (p y0 : ℝ) : pwlcmIter p y0 0 = y0 := by
  rfl

/-- Recurrence equation for PWLCM (`paper.md`, Eqn. 2). -/
@[simp]
theorem pwlcmIter_succ (p y0 : ℝ) (n : ℕ) :
    pwlcmIter p y0 (n + 1) = pwlcmStep p (pwlcmIter p y0 n) :=
  Function.iterate_succ_apply' (pwlcmStep p) n y0

/-- The piece-wise linear chaotic map is Borel measurable. -/
@[fun_prop]
theorem measurable_pwlcmStep (p : ℝ) : Measurable (pwlcmStep p) := by
  unfold pwlcmStep
  exact Measurable.ite (measurableSet_Iic (a := p)) (measurable_id.div_const p)
    ((measurable_const.sub measurable_id).div_const (1 - p))

/-- For `p ∈ (0, 1)`, PWLCM preserves the closed unit interval `[0, 1]`. -/
theorem pwlcmStep_mem_Icc {p y : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    pwlcmStep p y ∈ Icc (0 : ℝ) 1 := by
  unfold pwlcmStep
  split_ifs with h
  · exact ⟨div_nonneg hy.1 hp.1.le, (div_le_one hp.1).mpr h⟩
  · push Not at h
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    exact ⟨div_nonneg (sub_nonneg.mpr hy.2) h1p.le, (div_le_one h1p).mpr (by linarith)⟩

/-- All iterates of PWLCM remain in `[0, 1]` for `p ∈ (0, 1)` and `y₀ ∈ [0, 1]`. -/
theorem pwlcmIter_mem_Icc {p y0 : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hy0 : y0 ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    pwlcmIter p y0 n ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact hy0
  | succ k ih =>
    rw [pwlcmIter_succ]
    exact pwlcmStep_mem_Icc hp ih

/-- For `p ∈ (0, 1)` and `y ∈ (0, 1) \ {p}`, `pwlcmStep p y ∈ (0, 1)`. -/
theorem pwlcmStep_mem_Ioo {p y : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hne : y ≠ p) : pwlcmStep p y ∈ Ioo (0 : ℝ) 1 := by
  unfold pwlcmStep
  split_ifs with h
  · have hlt : y < p := lt_of_le_of_ne h hne
    exact ⟨div_pos hy.1 hp.1, (div_lt_one hp.1).mpr hlt⟩
  · push Not at h
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    exact ⟨div_pos (sub_pos.mpr hy.2) h1p, (div_lt_one h1p).mpr (by linarith)⟩

/-- Formalization note witness for `paper.md`, Section 3.2, Eqn. 2: at `y = p ∈ (0, 1)`, the
closed-branch condition `0 < y(n) ≤ p` yields `pwlcmStep p p = 1 ∉ (0, 1)`. -/
theorem pwlcmStep_self_eq_one {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    pwlcmStep p p = 1 ∧ pwlcmStep p p ∉ Ioo (0 : ℝ) 1 := by
  have h1 : pwlcmStep p p = 1 := by
    unfold pwlcmStep
    simp only [le_rfl, ↓reduceIte, div_self hp.1.ne']
  exact ⟨h1, by rw [h1]; simp⟩

/-- Every target `z ∈ (0, 1)` has two distinct preimages in `(0, p)` and `(p, 1)` under PWLCM,
confirming surjectivity onto `(0, 1)` (`paper.md`, Section 3.2). -/
theorem pwlcmStep_two_preimages {p z : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    p * z ∈ Ioo (0 : ℝ) p ∧ 1 - (1 - p) * z ∈ Ioo p 1 ∧
      pwlcmStep p (p * z) = z ∧ pwlcmStep p (1 - (1 - p) * z) = z := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have h1 : p * z ∈ Ioo (0 : ℝ) p := ⟨mul_pos hp.1 hz.1, by nlinarith [hp.1, hz.2]⟩
  have h2 : 1 - (1 - p) * z ∈ Ioo p 1 := ⟨by nlinarith [h1p, hz.2], by nlinarith [h1p, hz.1]⟩
  refine ⟨h1, h2, ?_, ?_⟩
  · unfold pwlcmStep
    simp only [h1.2.le, ↓reduceIte, mul_div_cancel_left₀ z hp.1.ne']
  · unfold pwlcmStep
    simp only [not_le.mpr h2.1, ↓reduceIte]
    field_simp [h1p.ne']
    ring

/-- On the left branch `y < p`, PWLCM has expanding derivative `1 / p > 1`. -/
theorem hasDerivAt_pwlcmStep_left {p y : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hy : y < p) :
    HasDerivAt (pwlcmStep p) (1 / p) y ∧ 1 < (1 / p : ℝ) := by
  have hEq : pwlcmStep p =ᶠ[nhds y] fun t ↦ t / p := by
    filter_upwards [Iio_mem_nhds hy] with t ht
    unfold pwlcmStep
    simp only [le_of_lt ht, ↓reduceIte]
  refine ⟨?_, (one_lt_div hp.1).mpr hp.2⟩
  exact ((hasDerivAt_id y).div_const p).congr_of_eventuallyEq hEq

/-- On the right branch `p < y`, PWLCM has expanding derivative `-1 / (1 - p) < -1`. -/
theorem hasDerivAt_pwlcmStep_right {p y : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hy : p < y) :
    HasDerivAt (pwlcmStep p) (-1 / (1 - p)) y ∧ (-1 / (1 - p) : ℝ) < -1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hEq : pwlcmStep p =ᶠ[nhds y] fun t ↦ (1 - t) / (1 - p) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    unfold pwlcmStep
    simp only [not_le.mpr ht, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · have hderiv : HasDerivAt (fun t : ℝ ↦ (1 - t) / (1 - p)) (-1 / (1 - p)) y := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
      simpa using hsub.div_const (1 - p)
    exact hderiv.congr_of_eventuallyEq hEq
  · rw [div_lt_iff₀ h1p]
    linarith [hp.1]

/-- For every `p ∈ (0, 1)`, the piece-wise linear chaotic map preserves Lebesgue measure on
`(0, 1)` (`paper.md`, Section 3.2). -/
theorem pwlcmStep_measurePreserving {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    MeasurePreserving (pwlcmStep p) (volume.restrict (Ioo (0 : ℝ) 1))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine ⟨measurable_pwlcmStep p, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pwlcmStep p) hs,
    Measure.restrict_apply (measurable_pwlcmStep p hs),
    Measure.restrict_apply hs]
  set t := s ∩ Ioo (0 : ℝ) 1
  have ht : MeasurableSet t := hs.inter measurableSet_Ioo
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  set A := (fun y : ℝ ↦ p⁻¹ * y) ⁻¹' t
  set B := (fun y : ℝ ↦ (-(1 - p)⁻¹) * y + (1 - p)⁻¹) ⁻¹' t
  have hA_sub : A ⊆ Ioo (0 : ℝ) p := by
    intro y hy
    have hyI : p⁻¹ * y ∈ Ioo (0 : ℝ) 1 := hy.2
    refine ⟨?_, ?_⟩
    · nlinarith [inv_pos.mpr hp.1, hyI.1]
    · have : y < p * 1 := by
        have := mul_lt_mul_of_pos_left hyI.2 hp.1
        rwa [← mul_assoc, mul_inv_cancel₀ hp.1.ne', one_mul] at this
      linarith
  have hB_sub : B ⊆ Ioo p 1 := by
    intro y hy
    have hyI : -(1 - p)⁻¹ * y + (1 - p)⁻¹ ∈ Ioo (0 : ℝ) 1 := hy.2
    have hrew : -(1 - p)⁻¹ * y + (1 - p)⁻¹ = (1 - y) / (1 - p) := by
      field_simp [h1p.ne']; ring
    rw [hrew] at hyI
    refine ⟨?_, ?_⟩
    · have := (div_lt_one h1p).mp hyI.2
      linarith
    · have := (div_pos_iff_of_pos_right h1p).mp hyI.1
      linarith
  have hA_eq : A = pwlcmStep p ⁻¹' s ∩ Ioo (0 : ℝ) p := by
    ext y
    constructor
    · intro hy
      have hyI := hA_sub hy
      refine ⟨?_, hyI⟩
      change pwlcmStep p y ∈ s
      unfold pwlcmStep
      simp only [hyI.2.le, ↓reduceIte, div_eq_inv_mul]
      exact hy.1
    · rintro ⟨hys, hyI⟩
      change p⁻¹ * y ∈ s ∧ p⁻¹ * y ∈ Ioo (0 : ℝ) 1
      refine ⟨?_, ?_, ?_⟩
      · have : pwlcmStep p y = p⁻¹ * y := by
          unfold pwlcmStep
          simp only [hyI.2.le, ↓reduceIte, div_eq_inv_mul]
        rwa [← this]
      · exact mul_pos (inv_pos.mpr hp.1) hyI.1
      · rw [← div_eq_inv_mul]; exact (div_lt_one hp.1).mpr hyI.2
  have hB_eq : B = pwlcmStep p ⁻¹' s ∩ Ioo p 1 := by
    ext y
    constructor
    · intro hy
      have hyI := hB_sub hy
      refine ⟨?_, hyI⟩
      change pwlcmStep p y ∈ s
      unfold pwlcmStep
      simp only [not_le.mpr hyI.1, ↓reduceIte]
      have hrew : (1 - y) / (1 - p) = -(1 - p)⁻¹ * y + (1 - p)⁻¹ := by
        field_simp [h1p.ne']; ring
      rw [hrew]
      exact hy.1
    · rintro ⟨hys, hyI⟩
      have hrew : -(1 - p)⁻¹ * y + (1 - p)⁻¹ = (1 - y) / (1 - p) := by
        field_simp [h1p.ne']; ring
      change -(1 - p)⁻¹ * y + (1 - p)⁻¹ ∈ s ∧ -(1 - p)⁻¹ * y + (1 - p)⁻¹ ∈ Ioo (0 : ℝ) 1
      rw [hrew]
      refine ⟨?_, div_pos (sub_pos.mpr hyI.2) h1p, (div_lt_one h1p).mpr (by linarith [hyI.1])⟩
      have : pwlcmStep p y = (1 - y) / (1 - p) := by
        unfold pwlcmStep
        simp only [not_le.mpr hyI.1, ↓reduceIte]
      rwa [← this]
  have hsplit : pwlcmStep p ⁻¹' s ∩ Ioo (0 : ℝ) 1 =
      (A ∪ B) ∪ (pwlcmStep p ⁻¹' s ∩ {p}) := by
    rw [hA_eq, hB_eq]
    ext y
    simp only [mem_inter_iff, mem_union, mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨hys, h0, h1⟩
      rcases lt_trichotomy y p with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hys, h0, hlt⟩)
      · exact Or.inr ⟨hys, rfl⟩
      · exact Or.inl (Or.inr ⟨hys, hgt, h1⟩)
    · rintro ((⟨hys, h0, hlt⟩ | ⟨hys, hgt, h1⟩) | ⟨hys, rfl⟩)
      · exact ⟨hys, h0, hlt.trans hp.2⟩
      · exact ⟨hys, hp.1.trans hgt, h1⟩
      · exact ⟨hys, hp.1, hp.2⟩
  have hdisjAB : Disjoint A B :=
    Set.disjoint_left.mpr fun y hyA hyB ↦ by linarith [(hA_sub hyA).2, (hB_sub hyB).1]
  have hmeasB : MeasurableSet B := by
    have : Measurable (fun y : ℝ ↦ -(1 - p)⁻¹ * y + (1 - p)⁻¹) := by fun_prop
    exact this ht
  have hvol_pt : volume (pwlcmStep p ⁻¹' s ∩ {p}) = 0 :=
    measure_mono_null Set.inter_subset_right (Real.volume_singleton)
  have hvol_union : volume (pwlcmStep p ⁻¹' s ∩ Ioo (0 : ℝ) 1) = volume A + volume B := by
    rw [hsplit]
    have hle1 : volume ((A ∪ B) ∪ (pwlcmStep p ⁻¹' s ∩ {p})) ≤
        volume (A ∪ B) + volume (pwlcmStep p ⁻¹' s ∩ {p}) := measure_union_le _ _
    have hle2 : volume (A ∪ B) ≤ volume ((A ∪ B) ∪ (pwlcmStep p ⁻¹' s ∩ {p})) :=
      measure_mono Set.subset_union_left
    rw [hvol_pt, add_zero] at hle1
    rw [le_antisymm hle1 hle2, measure_union hdisjAB hmeasB]
  have hvolA : volume A = ENNReal.ofReal p * volume t := by
    dsimp only [A]
    rw [Real.volume_preimage_mul_left (inv_ne_zero hp.1.ne'), inv_inv, abs_of_pos hp.1]
  have hvolB : volume B = ENNReal.ofReal (1 - p) * volume t := by
    have hB_comp : B = (fun y : ℝ ↦ -(1 - p)⁻¹ * y) ⁻¹'
        ((fun z : ℝ ↦ z + (1 - p)⁻¹) ⁻¹' t) := rfl
    rw [hB_comp, Real.volume_preimage_mul_left (neg_ne_zero.mpr (inv_ne_zero h1p.ne')),
      MeasureTheory.measure_preimage_add_right, inv_neg, inv_inv, abs_neg, abs_of_pos h1p]
  rw [hvol_union, hvolA, hvolB, ← add_mul, ← ENNReal.ofReal_add hp.1.le h1p.le]
  simp

end Papers.arxiv_1709_07620
