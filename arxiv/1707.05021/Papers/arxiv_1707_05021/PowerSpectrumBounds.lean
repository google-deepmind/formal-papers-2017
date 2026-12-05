module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohong Lan, Yimin Xiao, "Strong Local
   Nondeterminism of Spherical Fractional Brownian Motion", arXiv:1707.05021v2,
   https://arxiv.org/abs/1707.05021v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1707_05021.PowerSpectrum

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Sharp Asymptotic Bounds for the Angular Power Spectrum ($0 < H < 1/2$)

Proves sharp two-sided bounds of order $\ell^{-(2H+2)}$ for the sign-corrected angular power
spectrum $d_\ell^{\mathrm{spec}} = -d_\ell$ ($\ell \ge 1$) and $d_0^{\mathrm{spec}} = d_0$ for all
$H \in (0, 1/2)$, together with the weighted summability
$\sum_{\ell=0}^\infty (2\ell + 1) |d_\ell| < \infty$ required for absolute uniform convergence of
the zonal Legendre Fourier expansion of $d_{\mathbb{S}^2}(x, y)^{2H}$.

## Main declarations

* `Papers.arxiv_1707_05021.signedAngularPowerSpectrum_bounds`:
  for $0 < H < 1/2$, there exists $K_1 > 0$ such that $K_1^{-1} \le d_0^{\mathrm{spec}} \le K_1$
  and $K_1^{-1} \ell^{-(2H+2)} \le d_\ell^{\mathrm{spec}} \le K_1 \ell^{-(2H+2)}$ for all
  $\ell \ge 1$.
* `Papers.arxiv_1707_05021.angularPowerSpectrum_neg_bounds`:
  restatement in terms of `angularPowerSpectrum H 0` and `-angularPowerSpectrum H ℓ` ($\ell \ge 1$).
* `Papers.arxiv_1707_05021.summable_two_mul_add_one_mul_abs_angularPowerSpectrum`:
  $\sum_{\ell=0}^\infty (2\ell + 1) |d_\ell| < \infty$ for $0 < H < 1/2$.

## Source correspondence

* Source: Xiaohong Lan and Yimin Xiao, *Strong Local Nondeterminism of Spherical Fractional
  Brownian Motion*, `arXiv:1707.05021v2` (revised 2017-11-16; v1 2017-07-17; CC0 1.0 Public
  Domain Dedication), `main.tex`:
  - Theorem 2.2 (Eq. (9)): sharp repair for $0 < H < 1/2$ via
    `signedAngularPowerSpectrum_bounds` and `angularPowerSpectrum_neg_bounds`.

## Formalization notes

* In `main.tex` (Theorem 2.2, Eq. (9)), the asymptotic bounds
  $K_1^{-1} \ell^{-(2H+2)} \le d_\ell \le K_1 \ell^{-(2H+2)}$ are stated for $d_\ell$ without the
  minus sign and across the closed-right interval $H \in (0, 1/2]$. Here we establish the sharp
  corrected bounds for $d_\ell^{\mathrm{spec}} = -d_\ell$ ($\ell \ge 1$) on the open interval
  $0 < H < 1/2$; the literal sign and $H = 1/2$ endpoint are refuted in
  `Papers.arxiv_1707_05021.ErrataWitnesses`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Finset
open scoped Real Topology ENNReal

namespace Papers.arxiv_1707_05021

-- ## Product representation and uniform ratio bounds for `legendreCosLaplace`

private noncomputable def laplaceEvenProd (k : ℕ) (u : ℝ) : ℝ :=
  ∏ j ∈ Finset.range k,
    ((u ^ 2 + (2 * (j : ℝ) + 1) ^ 2) / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2))

private noncomputable def laplaceOddProd (k : ℕ) (u : ℝ) : ℝ :=
  ∏ j ∈ Finset.range k,
    ((u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) / (u ^ 2 + (2 * (j : ℝ) + 3) ^ 2))

private lemma laplaceEvenProd_pos (k : ℕ) (u : ℝ) : 0 < laplaceEvenProd k u := by
  refine Finset.prod_pos fun j _ ↦ ?_
  positivity

private lemma laplaceOddProd_pos (k : ℕ) (u : ℝ) : 0 < laplaceOddProd k u := by
  refine Finset.prod_pos fun j _ ↦ ?_
  positivity

private lemma legendreCosLaplace_two_mul {u : ℝ} (hu : 0 < u) (k : ℕ) :
    legendreCosLaplace (2 * k) u = laplaceEvenProd k u * legendreCosLaplace 0 u := by
  induction k with
  | zero => simp [laplaceEvenProd]
  | succ k ih =>
    have hrec := legendreCosLaplace_recurrence (2 * k) hu
    have hden : (u ^ 2 + ((2 * k : ℕ) + 2 : ℝ) ^ 2) ≠ 0 := by positivity
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2]
    have hstep : legendreCosLaplace (2 * k + 2) u =
        ((u ^ 2 + (2 * (k : ℝ) + 1) ^ 2) / (u ^ 2 + (2 * (k : ℝ) + 2) ^ 2)) *
          legendreCosLaplace (2 * k) u := by
      have hcast1 : ((2 * k : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((2 * k : ℕ) : ℝ) + 2 = 2 * (k : ℝ) + 2 := by push_cast; ring
      rw [hcast1, hcast2] at hrec
      apply mul_left_cancel₀ (show u ^ 2 + (2 * (k : ℝ) + 2) ^ 2 ≠ 0 by positivity)
      calc (u ^ 2 + (2 * (k : ℝ) + 2) ^ 2) * legendreCosLaplace (2 * k + 2) u
          = (u ^ 2 + (2 * (k : ℝ) + 1) ^ 2) * legendreCosLaplace (2 * k) u := hrec
        _ = (u ^ 2 + (2 * (k : ℝ) + 2) ^ 2) *
              (((u ^ 2 + (2 * (k : ℝ) + 1) ^ 2) / (u ^ 2 + (2 * (k : ℝ) + 2) ^ 2)) *
                legendreCosLaplace (2 * k) u) := by
            field_simp [(show u ^ 2 + (2 * (k : ℝ) + 2) ^ 2 ≠ 0 by positivity)]
    rw [hstep, ih]
    dsimp only [laplaceEvenProd]
    rw [Finset.prod_range_succ]
    ring

private lemma legendreCosLaplace_two_mul_add_one {u : ℝ} (hu : 0 < u) (k : ℕ) :
    legendreCosLaplace (2 * k + 1) u = laplaceOddProd k u * legendreCosLaplace 1 u := by
  induction k with
  | zero => simp [laplaceOddProd]
  | succ k ih =>
    have hrec := legendreCosLaplace_recurrence (2 * k + 1) hu
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h2]
    have hstep : legendreCosLaplace (2 * k + 1 + 2) u =
        ((u ^ 2 + (2 * (k : ℝ) + 2) ^ 2) / (u ^ 2 + (2 * (k : ℝ) + 3) ^ 2)) *
          legendreCosLaplace (2 * k + 1) u := by
      have hcast1 : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 2 := by push_cast; ring
      have hcast2 : ((2 * k + 1 : ℕ) : ℝ) + 2 = 2 * (k : ℝ) + 3 := by push_cast; ring
      rw [hcast1, hcast2] at hrec
      apply mul_left_cancel₀ (show u ^ 2 + (2 * (k : ℝ) + 3) ^ 2 ≠ 0 by positivity)
      calc (u ^ 2 + (2 * (k : ℝ) + 3) ^ 2) * legendreCosLaplace (2 * k + 1 + 2) u
          = (u ^ 2 + (2 * (k : ℝ) + 2) ^ 2) * legendreCosLaplace (2 * k + 1) u := hrec
        _ = (u ^ 2 + (2 * (k : ℝ) + 3) ^ 2) *
              (((u ^ 2 + (2 * (k : ℝ) + 2) ^ 2) / (u ^ 2 + (2 * (k : ℝ) + 3) ^ 2)) *
                legendreCosLaplace (2 * k + 1) u) := by
            field_simp [(show u ^ 2 + (2 * (k : ℝ) + 3) ^ 2 ≠ 0 by positivity)]
    rw [hstep, ih]
    dsimp only [laplaceOddProd]
    rw [Finset.prod_range_succ]
    ring

private lemma laplaceEvenProd_mul_laplaceOddProd (k : ℕ) (u : ℝ) :
    laplaceEvenProd k u * laplaceOddProd k u = (u ^ 2 + 1) / (u ^ 2 + (2 * (k : ℝ) + 1) ^ 2) := by
  induction k with
  | zero =>
    simp only [laplaceEvenProd, laplaceOddProd, Finset.prod_range_zero, mul_one,
      Nat.cast_zero, mul_zero, zero_add, one_pow]
    rw [div_self (by positivity)]
  | succ k ih =>
    have hprod_eq : laplaceEvenProd (k + 1) u * laplaceOddProd (k + 1) u =
        (laplaceEvenProd k u * laplaceOddProd k u) *
          (((u ^ 2 + (2 * (k : ℝ) + 1) ^ 2) / (u ^ 2 + (2 * (k : ℝ) + 2) ^ 2)) *
          ((u ^ 2 + (2 * (k : ℝ) + 2) ^ 2) / (u ^ 2 + (2 * (k : ℝ) + 3) ^ 2))) := by
      dsimp only [laplaceEvenProd, laplaceOddProd]
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      ring
    rw [hprod_eq, ih]
    have h1 : u ^ 2 + (2 * (k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have h2 : u ^ 2 + (2 * (k : ℝ) + 2) ^ 2 ≠ 0 := by positivity
    have h3 : u ^ 2 + (2 * (k : ℝ) + 3) ^ 2 ≠ 0 := by positivity
    push_cast
    rw [show 2 * ((k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 3 by ring]
    field_simp [h1, h2, h3]

private noncomputable def ratioFactor (j : ℕ) (u : ℝ) : ℝ :=
  ((u ^ 2 + (2 * (j : ℝ) + 1) ^ 2) * (u ^ 2 + (2 * (j : ℝ) + 3) ^ 2)) /
    (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2

private lemma laplaceEvenProd_div_laplaceOddProd (k : ℕ) (u : ℝ) :
    laplaceEvenProd k u / laplaceOddProd k u = ∏ j ∈ Finset.range k, ratioFactor j u := by
  rw [laplaceEvenProd, laplaceOddProd, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp [ratioFactor]
  have h1 : u ^ 2 + (2 * (j : ℝ) + 2) ^ 2 ≠ 0 := by positivity
  have h2 : u ^ 2 + (2 * (j : ℝ) + 3) ^ 2 ≠ 0 := by positivity
  field_simp [h1, h2]

private lemma ratioFactor_ge_zero_eval (j : ℕ) (u : ℝ) :
    (((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3)) / (2 * (j : ℝ) + 2) ^ 2) ^ 2 ≤ ratioFactor j u := by
  dsimp [ratioFactor]
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  nlinarith [sq_nonneg u, sq_nonneg (u * (2 * (j : ℝ) + 2)),
    sq_nonneg (u ^ 2), sq_nonneg ((2 * (j : ℝ) + 2) ^ 2)]

private lemma prod_telescoping_Ico {k : ℕ} (hk : 1 ≤ k) :
    ∏ j ∈ Finset.Ico 1 k, (((j : ℝ) * ((j : ℝ) + 2)) / ((j : ℝ) + 1) ^ 2) =
      ((k : ℝ) + 1) / (2 * (k : ℝ)) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.prod_Ico_succ_top hk, ih]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hk0, hk1]
    ring

private lemma prod_ratio_zero_eval_ge (k : ℕ) :
    (3 / 8 : ℝ) ≤ ∏ j ∈ Finset.range k,
      (((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3)) / (2 * (j : ℝ) + 2) ^ 2) := by
  cases k with
  | zero => norm_num
  | succ m =>
    have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.prod_insert (by simp)]
    have h0 : ((2 * ((0 : ℕ) : ℝ) + 1) * (2 * ((0 : ℕ) : ℝ) + 3)) /
        (2 * ((0 : ℕ) : ℝ) + 2) ^ 2 = 3 / 4 := by norm_num
    rw [h0]
    have hterm : ∀ j ∈ Finset.Ico 1 (m + 1),
        ((j : ℝ) * ((j : ℝ) + 2)) / ((j : ℝ) + 1) ^ 2 ≤
          ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3)) / (2 * (j : ℝ) + 2) ^ 2 := by
      intro j _
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((j : ℝ) + 1)]
    have hprod_le : ∏ j ∈ Finset.Ico 1 (m + 1),
          ((j : ℝ) * ((j : ℝ) + 2)) / ((j : ℝ) + 1) ^ 2 ≤
        ∏ j ∈ Finset.Ico 1 (m + 1),
          ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3)) / (2 * (j : ℝ) + 2) ^ 2 :=
      Finset.prod_le_prod₀ (fun j _ ↦ by positivity) hterm
    rw [prod_telescoping_Ico (by omega)] at hprod_le
    have hhalf : (1 / 2 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + 1) / (2 * ((m + 1 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast
      linarith
    nlinarith [hhalf.trans hprod_le]

private lemma nine_sixtyfourths_le_ratio (k : ℕ) (u : ℝ) :
    (9 / 64 : ℝ) ≤ laplaceEvenProd k u / laplaceOddProd k u := by
  rw [laplaceEvenProd_div_laplaceOddProd]
  have h1 : (9 / 64 : ℝ) = (3 / 8 : ℝ) ^ 2 := by norm_num
  have h2 : (3 / 8 : ℝ) ^ 2 ≤
      (∏ j ∈ Finset.range k,
        (((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3)) / (2 * (j : ℝ) + 2) ^ 2)) ^ 2 := by
    have hp := prod_ratio_zero_eval_ge k
    nlinarith
  have h3 : (∏ j ∈ Finset.range k,
        (((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3)) / (2 * (j : ℝ) + 2) ^ 2)) ^ 2 ≤
      ∏ j ∈ Finset.range k, ratioFactor j u := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ratioFactor_ge_zero_eval j u
  linarith

private lemma ratioFactor_le_add_excess (j : ℕ) (u : ℝ) :
    ratioFactor j u ≤ 1 + 2 * u ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2 := by
  dsimp [ratioFactor]
  have hden : (0 : ℝ) < (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2 := by positivity
  rw [one_add_div hden.ne', div_le_div_iff₀ hden hden]
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hexp : (u ^ 2 + (2 * (j : ℝ) + 1) ^ 2) * (u ^ 2 + (2 * (j : ℝ) + 3) ^ 2) ≤
      (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2 + 2 * u ^ 2 := by
    nlinarith [sq_nonneg (j : ℝ)]
  exact mul_le_mul_of_nonneg_right hexp hden.le

private lemma sum_ratio_excess_le (k : ℕ) {u : ℝ} (hu : 0 < u) :
    ∑ j ∈ Finset.range k, 2 * u ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2 ≤ 3 / 2 := by
  let S := Finset.range k
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j : ℕ ↦ 2 * (j : ℝ) + 2 ≤ u)]
  have hS1 : ∑ j ∈ S.filter (fun j : ℕ ↦ 2 * (j : ℝ) + 2 ≤ u),
      2 * u ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2 ≤ 1 / 2 := by
    set F₁ := S.filter (fun j : ℕ ↦ 2 * (j : ℝ) + 2 ≤ u)
    by_cases hne : F₁.Nonempty
    · obtain ⟨j₀, hj₀⟩ := hne
      have hj₀' := (Finset.mem_filter.mp hj₀).2
      have hu2 : (2 : ℝ) ≤ u := by
        have : (0 : ℝ) ≤ (j₀ : ℝ) := Nat.cast_nonneg j₀
        linarith
      have hsub : F₁ ⊆ Finset.range (Nat.floor (u / 2)) := by
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        have hj1 : j + 1 ≤ Nat.floor (u / 2) := Nat.le_floor (by push_cast; linarith)
        exact Finset.mem_range.mpr (by omega)
      have hcard : (F₁.card : ℝ) ≤ u / 2 := by
        have hc : F₁.card ≤ Nat.floor (u / 2) :=
          (Finset.card_le_card hsub).trans (Finset.card_range _).le
        have hcR : (F₁.card : ℝ) ≤ (Nat.floor (u / 2) : ℝ) := Nat.cast_le.mpr hc
        exact hcR.trans (Nat.floor_le (by positivity))
      have hterm : ∀ j ∈ F₁,
          2 * u ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2 ≤ 2 / u ^ 2 := by
        intro j _
        have hden : u ^ 4 ≤ (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2 := by
          have : u ^ 2 ≤ u ^ 2 + (2 * (j : ℝ) + 2) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
          calc u ^ 4 = (u ^ 2) ^ 2 := by ring
            _ ≤ (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2 := by gcongr
        calc 2 * u ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2
            ≤ 2 * u ^ 2 / u ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = 2 / u ^ 2 := by field_simp [hu.ne']
      calc ∑ j ∈ F₁, 2 * u ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2
          ≤ ∑ _j ∈ F₁, (2 / u ^ 2) := Finset.sum_le_sum hterm
        _ = (F₁.card : ℝ) * (2 / u ^ 2) := by simp
        _ ≤ (u / 2) * (2 / u ^ 2) := by gcongr
        _ = 1 / u := by field_simp [hu.ne']
        _ ≤ 1 / 2 := by
            rw [one_div, one_div]
            exact inv_anti₀ (by norm_num) hu2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      norm_num
  have hS2 : ∑ j ∈ S.filter (fun j : ℕ ↦ ¬ 2 * (j : ℝ) + 2 ≤ u),
      2 * u ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2 ≤ 1 := by
    set F₂ := S.filter (fun j : ℕ ↦ ¬ 2 * (j : ℝ) + 2 ≤ u)
    have hterm : ∀ j ∈ F₂,
        2 * u ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2 ≤
          (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
      intro j hj
      have hj' : u < 2 * (j : ℝ) + 2 := lt_of_not_ge (Finset.mem_filter.mp hj).2
      have hu_sq : u ^ 2 ≤ (2 * (j : ℝ) + 2) ^ 2 := by nlinarith [hu]
      have hden_le : (2 * (j : ℝ) + 2) ^ 4 ≤ (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2 := by
        have h1 : (2 * (j : ℝ) + 2) ^ 2 ≤ u ^ 2 + (2 * (j : ℝ) + 2) ^ 2 :=
          le_add_of_nonneg_left (sq_nonneg u)
        calc (2 * (j : ℝ) + 2) ^ 4 = ((2 * (j : ℝ) + 2) ^ 2) ^ 2 := by ring
          _ ≤ (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2 := by gcongr
      have h1 : 2 * u ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2 ≤
          2 * (2 * (j : ℝ) + 2) ^ 2 / (2 * (j : ℝ) + 2) ^ 4 := by
        calc 2 * u ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2
            ≤ 2 * (2 * (j : ℝ) + 2) ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2 := by gcongr
          _ ≤ 2 * (2 * (j : ℝ) + 2) ^ 2 / (2 * (j : ℝ) + 2) ^ 4 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      have h2 : 2 * (2 * (j : ℝ) + 2) ^ 2 / (2 * (j : ℝ) + 2) ^ 4 =
          1 / (2 * ((j : ℝ) + 1) ^ 2) := by
        have hpos : 2 * (j : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hpos]
      have h3 : 1 / (2 * ((j : ℝ) + 1) ^ 2) ≤ 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
        have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
        have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
        have hdiff : 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) =
            1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
          field_simp [hj1, hj2]
          ring
        rw [hdiff]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
      linarith
    have hsum_filter : ∑ j ∈ F₂, 2 * u ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2 ≤
        ∑ j ∈ F₂, (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := Finset.sum_le_sum hterm
    have hsum_sub : ∑ j ∈ F₂, (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) ≤
        ∑ j ∈ S, (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ by
        have hj1 : (j : ℝ) + 1 ≤ (j : ℝ) + 2 := by linarith
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hj1)
    have htele : ∑ j ∈ S, (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) = 1 - 1 / ((k : ℝ) + 1) := by
      have h := Finset.sum_range_sub' (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) k
      push_cast at h
      simp_rw [show ∀ j : ℕ, (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by intro; ring] at h
      simpa [S, one_div] using h
    have hle1 : 1 - 1 / ((k : ℝ) + 1) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      linarith
    linarith
  linarith

private lemma ratio_le_exp_three_halves (k : ℕ) {u : ℝ} (hu : 0 < u) :
    laplaceEvenProd k u / laplaceOddProd k u ≤ Real.exp (3 / 2) := by
  rw [laplaceEvenProd_div_laplaceOddProd]
  have hprod : ∏ j ∈ Finset.range k, ratioFactor j u ≤
      ∏ j ∈ Finset.range k, Real.exp (2 * u ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · dsimp [ratioFactor]; positivity
    · refine (ratioFactor_le_add_excess j u).trans ?_
      linarith [Real.add_one_le_exp (2 * u ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2)]
  calc ∏ j ∈ Finset.range k, ratioFactor j u
      ≤ ∏ j ∈ Finset.range k, Real.exp (2 * u ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2) := hprod
    _ = Real.exp (∑ j ∈ Finset.range k, 2 * u ^ 2 / (u ^ 2 + (2 * (j : ℝ) + 2) ^ 2) ^ 2) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (3 / 2) := Real.exp_le_exp.mpr (sum_ratio_excess_le k hu)

-- ## Pointwise two-sided bounds on `laplaceEvenProd`, `laplaceOddProd`, and `legendreSinLaplace`

private lemma laplaceEvenProd_bounds (k : ℕ) {u : ℝ} (hu : 0 < u) :
    (3 / 16 : ℝ) * ((u + 1) / (u + (2 * (k : ℝ) + 1))) ≤ laplaceEvenProd k u ∧
      laplaceEvenProd k u ≤ (2 * Real.exp (3 / 4)) * ((u + 1) / (u + (2 * (k : ℝ) + 1))) := by
  have he : 0 < laplaceEvenProd k u := laplaceEvenProd_pos k u
  have ho : 0 < laplaceOddProd k u := laplaceOddProd_pos k u
  have hprod := laplaceEvenProd_mul_laplaceOddProd k u
  have hr_lo := nine_sixtyfourths_le_ratio k u
  have hr_hi := ratio_le_exp_three_halves k hu
  have hsq_eq : (laplaceEvenProd k u) ^ 2 =
      (laplaceEvenProd k u * laplaceOddProd k u) * (laplaceEvenProd k u / laplaceOddProd k u) := by
    field_simp [ho.ne']
  have h1_lo : (1 / 2 : ℝ) * (u + 1) ^ 2 ≤ u ^ 2 + 1 := by
    nlinarith [sq_nonneg (u - 1)]
  have h1_hi : u ^ 2 + 1 ≤ (u + 1) ^ 2 := by
    nlinarith [hu]
  have h2_lo : (1 / 2 : ℝ) * (u + (2 * (k : ℝ) + 1)) ^ 2 ≤ u ^ 2 + (2 * (k : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg (u - (2 * (k : ℝ) + 1))]
  have h2_hi : u ^ 2 + (2 * (k : ℝ) + 1) ^ 2 ≤ (u + (2 * (k : ℝ) + 1)) ^ 2 := by
    nlinarith [hu, Nat.cast_nonneg (α := ℝ) k]
  have hsq_lo : ((3 / 16 : ℝ) * ((u + 1) / (u + (2 * (k : ℝ) + 1)))) ^ 2 ≤
      (laplaceEvenProd k u) ^ 2 := by
    rw [hsq_eq, hprod]
    have hfrac : (1 / 2 : ℝ) * ((u + 1) / (u + (2 * (k : ℝ) + 1))) ^ 2 ≤
        (u ^ 2 + 1) / (u ^ 2 + (2 * (k : ℝ) + 1) ^ 2) := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul h1_lo h2_hi (by positivity) (by positivity)
    have h9 : (9 / 64 : ℝ) * ((1 / 2 : ℝ) * ((u + 1) / (u + (2 * (k : ℝ) + 1))) ^ 2) ≤
        ((u ^ 2 + 1) / (u ^ 2 + (2 * (k : ℝ) + 1) ^ 2)) *
          (laplaceEvenProd k u / laplaceOddProd k u) := by
      rw [mul_comm (9 / 64 : ℝ)]
      exact mul_le_mul hfrac hr_lo (by norm_num) (by positivity)
    calc ((3 / 16 : ℝ) * ((u + 1) / (u + (2 * (k : ℝ) + 1)))) ^ 2
        ≤ (9 / 64 : ℝ) * ((1 / 2 : ℝ) * ((u + 1) / (u + (2 * (k : ℝ) + 1))) ^ 2) := by
          have : (0 : ℝ) ≤ ((u + 1) / (u + (2 * (k : ℝ) + 1))) ^ 2 := sq_nonneg _
          nlinarith
      _ ≤ ((u ^ 2 + 1) / (u ^ 2 + (2 * (k : ℝ) + 1) ^ 2)) *
            (laplaceEvenProd k u / laplaceOddProd k u) := h9
  have hsq_hi : (laplaceEvenProd k u) ^ 2 ≤
      ((2 * Real.exp (3 / 4)) * ((u + 1) / (u + (2 * (k : ℝ) + 1)))) ^ 2 := by
    rw [hsq_eq, hprod]
    have hfrac : (u ^ 2 + 1) / (u ^ 2 + (2 * (k : ℝ) + 1) ^ 2) ≤
        2 * ((u + 1) / (u + (2 * (k : ℝ) + 1))) ^ 2 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc (u ^ 2 + 1) * (u + (2 * (k : ℝ) + 1)) ^ 2
          ≤ (u + 1) ^ 2 * (2 * (u ^ 2 + (2 * (k : ℝ) + 1) ^ 2)) := by
            have hd1 : 0 ≤ u ^ 2 + 1 := by positivity
            have hd2 : 0 ≤ (u + (2 * (k : ℝ) + 1)) ^ 2 := sq_nonneg _
            nlinarith [h1_hi, h2_lo]
        _ = 2 * (u + 1) ^ 2 * (u ^ 2 + (2 * (k : ℝ) + 1) ^ 2) := by ring
    have hexp2 : Real.exp (3 / 4 : ℝ) ^ 2 = Real.exp (3 / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    calc ((u ^ 2 + 1) / (u ^ 2 + (2 * (k : ℝ) + 1) ^ 2)) *
          (laplaceEvenProd k u / laplaceOddProd k u)
        ≤ (2 * ((u + 1) / (u + (2 * (k : ℝ) + 1))) ^ 2) * Real.exp (3 / 2) :=
          mul_le_mul hfrac hr_hi (by positivity) (by positivity)
      _ ≤ ((2 * Real.exp (3 / 4)) * ((u + 1) / (u + (2 * (k : ℝ) + 1)))) ^ 2 := by
          rw [mul_pow, mul_pow, hexp2]
          have : 0 ≤ Real.exp (3 / 2 : ℝ) * ((u + 1) / (u + (2 * (k : ℝ) + 1))) ^ 2 := by
            positivity
          linarith
  refine ⟨?_, ?_⟩
  · nlinarith [le_of_sq_le_sq hsq_lo he.le]
  · exact le_of_sq_le_sq hsq_hi (by positivity)

private lemma laplaceOddProd_bounds (k : ℕ) {u : ℝ} (hu : 0 < u) :
    ((1 / 2 : ℝ) * Real.exp (-(3 / 4))) * ((u + 1) / (u + (2 * (k : ℝ) + 1))) ≤
        laplaceOddProd k u ∧
      laplaceOddProd k u ≤ 4 * ((u + 1) / (u + (2 * (k : ℝ) + 1))) := by
  have he : 0 < laplaceEvenProd k u := laplaceEvenProd_pos k u
  have ho : 0 < laplaceOddProd k u := laplaceOddProd_pos k u
  have hprod := laplaceEvenProd_mul_laplaceOddProd k u
  have hr_lo := nine_sixtyfourths_le_ratio k u
  have hr_hi := ratio_le_exp_three_halves k hu
  have hsq_eq : (laplaceOddProd k u) ^ 2 =
      (laplaceEvenProd k u * laplaceOddProd k u) / (laplaceEvenProd k u / laplaceOddProd k u) := by
    field_simp [he.ne', ho.ne']
  have h1_lo : (1 / 2 : ℝ) * (u + 1) ^ 2 ≤ u ^ 2 + 1 := by
    nlinarith [sq_nonneg (u - 1)]
  have h1_hi : u ^ 2 + 1 ≤ (u + 1) ^ 2 := by nlinarith [hu]
  have h2_lo : (1 / 2 : ℝ) * (u + (2 * (k : ℝ) + 1)) ^ 2 ≤ u ^ 2 + (2 * (k : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg (u - (2 * (k : ℝ) + 1))]
  have h2_hi : u ^ 2 + (2 * (k : ℝ) + 1) ^ 2 ≤ (u + (2 * (k : ℝ) + 1)) ^ 2 := by
    nlinarith [hu, Nat.cast_nonneg (α := ℝ) k]
  have hsq_lo : (((1 / 2 : ℝ) * Real.exp (-(3 / 4))) *
      ((u + 1) / (u + (2 * (k : ℝ) + 1)))) ^ 2 ≤ (laplaceOddProd k u) ^ 2 := by
    rw [hsq_eq, hprod]
    have hfrac : (1 / 2 : ℝ) * ((u + 1) / (u + (2 * (k : ℝ) + 1))) ^ 2 ≤
        (u ^ 2 + 1) / (u ^ 2 + (2 * (k : ℝ) + 1) ^ 2) := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul h1_lo h2_hi (by positivity) (by positivity)
    have hinv : Real.exp (-(3 / 2 : ℝ)) ≤ (laplaceEvenProd k u / laplaceOddProd k u)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) hr_hi
    have hexp2 : Real.exp (-(3 / 4 : ℝ)) ^ 2 = Real.exp (-(3 / 2)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [div_eq_mul_inv]
    calc (((1 / 2 : ℝ) * Real.exp (-(3 / 4))) * ((u + 1) / (u + (2 * (k : ℝ) + 1)))) ^ 2
        = ((1 / 4 : ℝ) * Real.exp (-(3 / 2))) * ((u + 1) / (u + (2 * (k : ℝ) + 1))) ^ 2 := by
          rw [mul_pow, mul_pow, hexp2]; ring
      _ ≤ ((1 / 2 : ℝ) * ((u + 1) / (u + (2 * (k : ℝ) + 1))) ^ 2) * Real.exp (-(3 / 2)) := by
          have : 0 ≤ Real.exp (-(3 / 2 : ℝ)) * ((u + 1) / (u + (2 * (k : ℝ) + 1))) ^ 2 := by
            positivity
          linarith
      _ ≤ ((u ^ 2 + 1) / (u ^ 2 + (2 * (k : ℝ) + 1) ^ 2)) *
            (laplaceEvenProd k u / laplaceOddProd k u)⁻¹ :=
          mul_le_mul hfrac hinv (by positivity) (by positivity)
  have hsq_hi : (laplaceOddProd k u) ^ 2 ≤ (4 * ((u + 1) / (u + (2 * (k : ℝ) + 1)))) ^ 2 := by
    rw [hsq_eq, hprod]
    have hfrac : (u ^ 2 + 1) / (u ^ 2 + (2 * (k : ℝ) + 1) ^ 2) ≤
        2 * ((u + 1) / (u + (2 * (k : ℝ) + 1))) ^ 2 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc (u ^ 2 + 1) * (u + (2 * (k : ℝ) + 1)) ^ 2
          ≤ (u + 1) ^ 2 * (2 * (u ^ 2 + (2 * (k : ℝ) + 1) ^ 2)) := by
            have hd1 : 0 ≤ u ^ 2 + 1 := by positivity
            have hd2 : 0 ≤ (u + (2 * (k : ℝ) + 1)) ^ 2 := sq_nonneg _
            nlinarith [h1_hi, h2_lo]
        _ = 2 * (u + 1) ^ 2 * (u ^ 2 + (2 * (k : ℝ) + 1) ^ 2) := by ring
    have hinv : (laplaceEvenProd k u / laplaceOddProd k u)⁻¹ ≤ (64 / 9 : ℝ) := by
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 64) hr_lo
    rw [div_eq_mul_inv]
    calc ((u ^ 2 + 1) / (u ^ 2 + (2 * (k : ℝ) + 1) ^ 2)) *
          (laplaceEvenProd k u / laplaceOddProd k u)⁻¹
        ≤ (2 * ((u + 1) / (u + (2 * (k : ℝ) + 1))) ^ 2) * (64 / 9) :=
          mul_le_mul hfrac hinv (by positivity) (by positivity)
      _ ≤ (4 * ((u + 1) / (u + (2 * (k : ℝ) + 1)))) ^ 2 := by
          rw [mul_pow]
          have : 0 ≤ ((u + 1) / (u + (2 * (k : ℝ) + 1))) ^ 2 := sq_nonneg _
          linarith
  exact ⟨le_of_sq_le_sq hsq_lo ho.le, le_of_sq_le_sq hsq_hi (by positivity)⟩

private lemma legendreCosLaplace_zero_bounds {u : ℝ} (hu : 0 < u) :
    1 / (u + 1) ≤ legendreCosLaplace 0 u ∧ legendreCosLaplace 0 u ≤ (2 * π) / (u + 1) := by
  rw [legendreCosLaplace_zero hu]
  have hlo : 1 / (u + 1) ≤ (1 - Real.exp (-u * π)) / u := by
    have hexp : 1 + u * π ≤ Real.exp (u * π) := by linarith [Real.add_one_le_exp (u * π)]
    have hinv : Real.exp (-u * π) ≤ (1 + u * π)⁻¹ := by
      rw [show -u * π = -(u * π) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) hexp
    have hnum : (u * π) / (1 + u * π) ≤ 1 - Real.exp (-u * π) := by
      have hne : (1 + u * π) ≠ 0 := by positivity
      calc (u * π) / (1 + u * π) = 1 - (1 + u * π)⁻¹ := by field_simp [hne]; ring
        _ ≤ 1 - Real.exp (-u * π) := sub_le_sub_left hinv 1
    have hdiv : π / (1 + u * π) ≤ (1 - Real.exp (-u * π)) / u := by
      calc π / (1 + u * π) = ((u * π) / (1 + u * π)) / u := by field_simp [hu.ne']
        _ ≤ (1 - Real.exp (-u * π)) / u := div_le_div_of_nonneg_right hnum hu.le
    have hpi : 1 ≤ π := by linarith [Real.two_le_pi]
    have hle : 1 / (u + 1) ≤ π / (1 + u * π) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hle.trans hdiv
  have hhi : (1 - Real.exp (-u * π)) / u ≤ (2 * π) / (u + 1) := by
    by_cases hu1 : u ≤ 1
    · have hexp : 1 - u * π ≤ Real.exp (-u * π) := by
        have := Real.add_one_le_exp (-u * π)
        linarith
      have hnum : (1 - Real.exp (-u * π)) / u ≤ π := by
        rw [div_le_iff₀ hu]
        linarith
      have hpi : π ≤ (2 * π) / (u + 1) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      exact hnum.trans hpi
    · push Not at hu1
      have hnum : 1 - Real.exp (-u * π) ≤ 1 := by linarith [Real.exp_pos (-u * π)]
      have hdiv : (1 - Real.exp (-u * π)) / u ≤ 1 / u :=
        div_le_div_of_nonneg_right hnum hu.le
      have hle : 1 / u ≤ (2 * π) / (u + 1) := by
        rw [div_le_div_iff₀ hu (by positivity)]
        nlinarith [Real.two_le_pi]
      exact hdiv.trans hle
  exact ⟨hlo, hhi⟩

private lemma legendreCosLaplace_one_bounds {u : ℝ} (hu : 0 < u) :
    u / (u ^ 2 + 1) ≤ legendreCosLaplace 1 u ∧ legendreCosLaplace 1 u ≤ 2 * u / (u ^ 2 + 1) := by
  rw [legendreCosLaplace_one hu]
  have hpos : 0 < Real.exp (-u * π) := Real.exp_pos _
  have hle1 : Real.exp (-u * π) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  refine ⟨?_, ?_⟩
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith

private lemma legendreSinLaplace_upper {u : ℝ} (hu : 0 < u) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    legendreSinLaplace ℓ u ≤ (96 * π * Real.exp (3 / 4)) * (u / (u + (ℓ : ℝ)) ^ 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  rw [legendreSinLaplace_succ_eq_div_mul hu m]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [legendreCosLaplace_two_mul hu k]
    have hE := (laplaceEvenProd_bounds k hu).2
    have hC := (legendreCosLaplace_zero_bounds hu).2
    have hC0 : 0 ≤ legendreCosLaplace 0 u :=
      (by positivity : (0 : ℝ) ≤ 1 / (u + 1)).trans (legendreCosLaplace_zero_bounds hu).1
    have hden1 : (1 / 2 : ℝ) * (u + (2 * (k : ℝ) + 2)) ^ 2 ≤ u ^ 2 + ((2 * k : ℕ) + 2 : ℝ) ^ 2 := by
      have hc : ((2 * k : ℕ) + 2 : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
      rw [hc]
      nlinarith [sq_nonneg (u - (2 * (k : ℝ) + 2))]
    have hden2 : (1 / 2 : ℝ) * (u + (2 * (k : ℝ) + 2)) ≤ u + (2 * (k : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hfrac1 : u / (u ^ 2 + ((2 * k : ℕ) + 2 : ℝ) ^ 2) ≤
        2 * u / (u + (2 * (k : ℝ) + 2)) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hprod_bound : laplaceEvenProd k u * legendreCosLaplace 0 u ≤
        (4 * π * Real.exp (3 / 4)) / (u + (2 * (k : ℝ) + 1)) := by
      calc laplaceEvenProd k u * legendreCosLaplace 0 u
          ≤ ((2 * Real.exp (3 / 4)) * ((u + 1) / (u + (2 * (k : ℝ) + 1)))) *
              ((2 * π) / (u + 1)) :=
            mul_le_mul hE hC hC0 (by positivity)
        _ = (4 * π * Real.exp (3 / 4)) / (u + (2 * (k : ℝ) + 1)) := by
            have hu1 : u + 1 ≠ 0 := by positivity
            have hk1 : u + (2 * (k : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hu1, hk1]
            norm_num
    have hprod_bound2 : (4 * π * Real.exp (3 / 4)) / (u + (2 * (k : ℝ) + 1)) ≤
        (8 * π * Real.exp (3 / 4)) / (u + (2 * (k : ℝ) + 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hden2 (by positivity : 0 ≤ 8 * π * Real.exp (3 / 4))
      linarith
    calc (u / (u ^ 2 + ((2 * k : ℕ) + 2 : ℝ) ^ 2)) *
          (laplaceEvenProd k u * legendreCosLaplace 0 u)
        ≤ (2 * u / (u + (2 * (k : ℝ) + 2)) ^ 2) *
            ((8 * π * Real.exp (3 / 4)) / (u + (2 * (k : ℝ) + 2))) :=
          mul_le_mul hfrac1 (hprod_bound.trans hprod_bound2)
            (mul_nonneg (laplaceEvenProd_pos k u).le hC0) (by positivity)
      _ = (16 * π * Real.exp (3 / 4)) * (u / (u + (2 * (k : ℝ) + 2)) ^ 3) := by
          have hk2 : u + (2 * (k : ℝ) + 2) ≠ 0 := by positivity
          field_simp [hk2]
          ring
      _ ≤ (96 * π * Real.exp (3 / 4)) * (u / (u + ((2 * k + 1 : ℕ) : ℝ)) ^ 3) := by
          have hpow : (u + ((2 * k + 1 : ℕ) : ℝ)) ^ 3 ≤ (u + (2 * (k : ℝ) + 2)) ^ 3 := by
            gcongr; push_cast; linarith
          have hdiv : u / (u + (2 * (k : ℝ) + 2)) ^ 3 ≤ u / (u + ((2 * k + 1 : ℕ) : ℝ)) ^ 3 :=
            div_le_div_of_nonneg_left hu.le (by positivity) hpow
          have hcoef : (16 * π * Real.exp (3 / 4)) ≤ (96 * π * Real.exp (3 / 4)) := by
            nlinarith [Real.pi_pos, Real.exp_pos (3 / 4 : ℝ)]
          exact mul_le_mul hcoef hdiv (by positivity) (by positivity)
  · rw [legendreCosLaplace_two_mul_add_one hu k]
    have hO := (laplaceOddProd_bounds k hu).2
    have hC := (legendreCosLaplace_one_bounds hu).2
    have hC0 : 0 ≤ legendreCosLaplace 1 u :=
      (by positivity : (0 : ℝ) ≤ u / (u ^ 2 + 1)).trans (legendreCosLaplace_one_bounds hu).1
    have hden1 : (1 / 2 : ℝ) * (u + (2 * (k : ℝ) + 3)) ^ 2 ≤
        u ^ 2 + ((2 * k + 1 : ℕ) + 2 : ℝ) ^ 2 := by
      have hc : ((2 * k + 1 : ℕ) + 2 : ℝ) = 2 * (k : ℝ) + 3 := by push_cast; ring
      rw [hc]
      nlinarith [sq_nonneg (u - (2 * (k : ℝ) + 3))]
    have hu1_sq : (1 / 2 : ℝ) * (u + 1) ^ 2 ≤ u ^ 2 + 1 := by
      nlinarith [sq_nonneg (u - 1)]
    have hfrac1 : u / (u ^ 2 + ((2 * k + 1 : ℕ) + 2 : ℝ) ^ 2) ≤
        2 * u / (u + (2 * (k : ℝ) + 3)) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hfracC : legendreCosLaplace 1 u ≤ 4 * u / (u + 1) ^ 2 := by
      refine hC.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hprod_bound : laplaceOddProd k u * legendreCosLaplace 1 u ≤
        16 / (u + (2 * (k : ℝ) + 1)) := by
      have hu_lt : u / (u + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc laplaceOddProd k u * legendreCosLaplace 1 u
          ≤ (4 * ((u + 1) / (u + (2 * (k : ℝ) + 1)))) * (4 * u / (u + 1) ^ 2) :=
            mul_le_mul hO hfracC hC0 (by positivity)
        _ = (16 / (u + (2 * (k : ℝ) + 1))) * (u / (u + 1)) := by
            have hu1 : u + 1 ≠ 0 := by positivity
            have hk1 : u + (2 * (k : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hu1, hk1]
            norm_num
        _ ≤ (16 / (u + (2 * (k : ℝ) + 1))) * 1 := by gcongr
        _ = 16 / (u + (2 * (k : ℝ) + 1)) := mul_one _
    have hden_k : (1 / 3 : ℝ) * (u + (2 * (k : ℝ) + 3)) ≤ u + (2 * (k : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hprod_bound2 : 16 / (u + (2 * (k : ℝ) + 1)) ≤ 48 / (u + (2 * (k : ℝ) + 3)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hpow : (u + ((2 * k + 1 + 1 : ℕ) : ℝ)) ^ 3 ≤ (u + (2 * (k : ℝ) + 3)) ^ 3 := by
      gcongr
      push_cast; linarith
    have hdiv : u / (u + (2 * (k : ℝ) + 3)) ^ 3 ≤
        u / (u + ((2 * k + 1 + 1 : ℕ) : ℝ)) ^ 3 :=
      div_le_div_of_nonneg_left hu.le (by positivity) hpow
    have h96 : (96 : ℝ) ≤ 96 * π * Real.exp (3 / 4) := by
      have hpi1 : 1 ≤ π := by linarith [Real.two_le_pi]
      have hexp1 : 1 ≤ Real.exp (3 / 4 : ℝ) := Real.one_le_exp (by norm_num)
      nlinarith
    calc (u / (u ^ 2 + ((2 * k + 1 : ℕ) + 2 : ℝ) ^ 2)) *
          (laplaceOddProd k u * legendreCosLaplace 1 u)
        ≤ (2 * u / (u + (2 * (k : ℝ) + 3)) ^ 2) * (48 / (u + (2 * (k : ℝ) + 3))) :=
          mul_le_mul hfrac1 (hprod_bound.trans hprod_bound2)
            (mul_nonneg (laplaceOddProd_pos k u).le hC0) (by positivity)
      _ = 96 * (u / (u + (2 * (k : ℝ) + 3)) ^ 3) := by
          have hk3 : u + (2 * (k : ℝ) + 3) ≠ 0 := by positivity
          field_simp [hk3]
          norm_num
      _ ≤ (96 * π * Real.exp (3 / 4)) * (u / (u + ((2 * k + 1 + 1 : ℕ) : ℝ)) ^ 3) :=
          mul_le_mul h96 hdiv (by positivity) (by positivity)

private lemma legendreSinLaplace_lower_ge_one {u : ℝ} (hu1 : 1 ≤ u) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Real.exp (-(3 / 4)) / 32) * (u / (u + (ℓ : ℝ)) ^ 3) ≤ legendreSinLaplace ℓ u := by
  have hu : 0 < u := by linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  rw [legendreSinLaplace_succ_eq_div_mul hu m]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [legendreCosLaplace_two_mul hu k]
    have hE := (laplaceEvenProd_bounds k hu).1
    have hC := (legendreCosLaplace_zero_bounds hu).1
    have hden1 : u ^ 2 + ((2 * k : ℕ) + 2 : ℝ) ^ 2 ≤ (u + (2 * (k : ℝ) + 2)) ^ 2 := by
      have hc : ((2 * k : ℕ) + 2 : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
      rw [hc]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hfrac1 : u / (u + (2 * (k : ℝ) + 2)) ^ 2 ≤
        u / (u ^ 2 + ((2 * k : ℕ) + 2 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left hu.le (by positivity) hden1
    have hprod_bound : (3 / 16 : ℝ) / (u + (2 * (k : ℝ) + 1)) ≤
        laplaceEvenProd k u * legendreCosLaplace 0 u := by
      calc (3 / 16 : ℝ) / (u + (2 * (k : ℝ) + 1))
          = ((3 / 16 : ℝ) * ((u + 1) / (u + (2 * (k : ℝ) + 1)))) * (1 / (u + 1)) := by
            have hu1_ne : u + 1 ≠ 0 := by positivity
            field_simp [hu1_ne]
        _ ≤ laplaceEvenProd k u * legendreCosLaplace 0 u :=
            mul_le_mul hE hC (by positivity) (laplaceEvenProd_pos k u).le
    have hpow : (u + (2 * (k : ℝ) + 2)) ^ 2 * (u + (2 * (k : ℝ) + 1)) ≤
        4 * (u + ((2 * k + 1 : ℕ) : ℝ)) ^ 3 := by
      have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have h2sq : (u + (2 * (k : ℝ) + 2)) ^ 2 ≤ (2 * (u + (2 * (k : ℝ) + 1))) ^ 2 := by
        gcongr; linarith
      calc (u + (2 * (k : ℝ) + 2)) ^ 2 * (u + (2 * (k : ℝ) + 1))
          ≤ (2 * (u + (2 * (k : ℝ) + 1))) ^ 2 * (u + (2 * (k : ℝ) + 1)) := by gcongr
        _ = 4 * (u + (2 * (k : ℝ) + 1)) ^ 3 := by ring
    have hdiv : u / (4 * (u + ((2 * k + 1 : ℕ) : ℝ)) ^ 3) ≤
        u / ((u + (2 * (k : ℝ) + 2)) ^ 2 * (u + (2 * (k : ℝ) + 1))) :=
      div_le_div_of_nonneg_left hu.le (by positivity) hpow
    have hcoef : Real.exp (-(3 / 4 : ℝ)) / 32 ≤ 3 / 64 := by
      have : Real.exp (-(3 / 4 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have hcast_eq : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    calc (Real.exp (-(3 / 4)) / 32) * (u / (u + ((2 * k + 1 : ℕ) : ℝ)) ^ 3)
        ≤ (3 / 64 : ℝ) * (u / (u + ((2 * k + 1 : ℕ) : ℝ)) ^ 3) := by gcongr
      _ = (3 / 16 : ℝ) * (u / (4 * (u + ((2 * k + 1 : ℕ) : ℝ)) ^ 3)) := by
          have hk1 : u + ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hk1]
          norm_num
      _ ≤ (3 / 16 : ℝ) * (u / ((u + (2 * (k : ℝ) + 2)) ^ 2 * (u + (2 * (k : ℝ) + 1)))) := by
          gcongr
      _ = (u / (u + (2 * (k : ℝ) + 2)) ^ 2) * ((3 / 16 : ℝ) / (u + (2 * (k : ℝ) + 1))) := by
          have hk1 : u + (2 * (k : ℝ) + 1) ≠ 0 := by positivity
          have hk2 : u + (2 * (k : ℝ) + 2) ≠ 0 := by positivity
          field_simp [hk1, hk2]
      _ ≤ (u / (u ^ 2 + ((2 * k : ℕ) + 2 : ℝ) ^ 2)) *
            (laplaceEvenProd k u * legendreCosLaplace 0 u) :=
          mul_le_mul hfrac1 hprod_bound (by positivity) (by positivity)
  · rw [legendreCosLaplace_two_mul_add_one hu k]
    have hO := (laplaceOddProd_bounds k hu).1
    have hC := (legendreCosLaplace_one_bounds hu).1
    have hden1 : u ^ 2 + ((2 * k + 1 : ℕ) + 2 : ℝ) ^ 2 ≤ (u + (2 * (k : ℝ) + 3)) ^ 2 := by
      have hc : ((2 * k + 1 : ℕ) + 2 : ℝ) = 2 * (k : ℝ) + 3 := by push_cast; ring
      rw [hc]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hfrac1 : u / (u + (2 * (k : ℝ) + 3)) ^ 2 ≤
        u / (u ^ 2 + ((2 * k + 1 : ℕ) + 2 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left hu.le (by positivity) hden1
    have hC2 : u / (u + 1) ^ 2 ≤ legendreCosLaplace 1 u := by
      refine (div_le_div_of_nonneg_left hu.le (by positivity) ?_).trans hC
      nlinarith
    have hu_half : (1 / 2 : ℝ) ≤ u / (u + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hprod_bound : (Real.exp (-(3 / 4)) / 4) / (u + (2 * (k : ℝ) + 1)) ≤
        laplaceOddProd k u * legendreCosLaplace 1 u := by
      have he1 : ((1 / 2 : ℝ) * Real.exp (-(3 / 4))) * ((u + 1) / (u + (2 * (k : ℝ) + 1))) *
            (u / (u + 1) ^ 2) =
          (Real.exp (-(3 / 4)) / 2) * (u / (u + 1)) / (u + (2 * (k : ℝ) + 1)) := by
        have hu1_ne : u + 1 ≠ 0 := by positivity
        field_simp [hu1_ne]
      have he2 : (Real.exp (-(3 / 4)) / 4) / (u + (2 * (k : ℝ) + 1)) ≤
          (Real.exp (-(3 / 4)) / 2) * (u / (u + 1)) / (u + (2 * (k : ℝ) + 1)) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc Real.exp (-(3 / 4)) / 4 = (Real.exp (-(3 / 4)) / 2) * (1 / 2) := by ring
          _ ≤ (Real.exp (-(3 / 4)) / 2) * (u / (u + 1)) := by
              exact mul_le_mul_of_nonneg_left hu_half (by positivity)
      exact he2.trans (he1 ▸ mul_le_mul hO hC2 (by positivity) (laplaceOddProd_pos k u).le)
    have hpow : (u + (2 * (k : ℝ) + 3)) ^ 2 * (u + (2 * (k : ℝ) + 1)) ≤
        4 * (u + ((2 * k + 1 + 1 : ℕ) : ℝ)) ^ 3 := by
      have hcast : ((2 * k + 1 + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have h1_le : u + (2 * (k : ℝ) + 1) ≤ u + (2 * (k : ℝ) + 2) := by linarith
      have h3_sq : (u + (2 * (k : ℝ) + 3)) ^ 2 ≤ (2 * (u + (2 * (k : ℝ) + 2))) ^ 2 := by
        gcongr
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      calc (u + (2 * (k : ℝ) + 3)) ^ 2 * (u + (2 * (k : ℝ) + 1))
          ≤ (2 * (u + (2 * (k : ℝ) + 2))) ^ 2 * (u + (2 * (k : ℝ) + 2)) :=
            mul_le_mul h3_sq h1_le (by positivity) (by positivity)
        _ = 4 * (u + (2 * (k : ℝ) + 2)) ^ 3 := by ring
    have hdiv : u / (4 * (u + ((2 * k + 1 + 1 : ℕ) : ℝ)) ^ 3) ≤
        u / ((u + (2 * (k : ℝ) + 3)) ^ 2 * (u + (2 * (k : ℝ) + 1))) :=
      div_le_div_of_nonneg_left hu.le (by positivity) hpow
    calc (Real.exp (-(3 / 4)) / 32) * (u / (u + ((2 * k + 1 + 1 : ℕ) : ℝ)) ^ 3)
        ≤ (Real.exp (-(3 / 4)) / 16) * (u / (u + ((2 * k + 1 + 1 : ℕ) : ℝ)) ^ 3) := by
          gcongr; norm_num
      _ = (Real.exp (-(3 / 4)) / 4) *
            (u / (4 * (u + ((2 * k + 1 + 1 : ℕ) : ℝ)) ^ 3)) := by
          have hk2 : u + ((2 * k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hk2]
          norm_num
      _ ≤ (Real.exp (-(3 / 4)) / 4) *
            (u / ((u + (2 * (k : ℝ) + 3)) ^ 2 * (u + (2 * (k : ℝ) + 1)))) := by gcongr
      _ = (u / (u + (2 * (k : ℝ) + 3)) ^ 2) *
            ((Real.exp (-(3 / 4)) / 4) / (u + (2 * (k : ℝ) + 1))) := by
          have hk1 : u + (2 * (k : ℝ) + 1) ≠ 0 := by positivity
          have hk3 : u + (2 * (k : ℝ) + 3) ≠ 0 := by positivity
          field_simp [hk1, hk3]
      _ ≤ (u / (u ^ 2 + ((2 * k + 1 : ℕ) + 2 : ℝ) ^ 2)) *
            (laplaceOddProd k u * legendreCosLaplace 1 u) :=
          mul_le_mul hfrac1 hprod_bound (by positivity) (by positivity)

-- ## Integration and scaling of $w^{-2H} / (w + 1)^3$

private noncomputable def laplaceScaleKernel (α w : ℝ) : ℝ :=
  w ^ (-α) / (w + 1) ^ 3

private lemma aestronglyMeasurable_laplaceScaleKernel (α : ℝ) :
    AEStronglyMeasurable (laplaceScaleKernel α) (volume.restrict (Set.Ioi 0)) := by
  have hc : ContinuousOn (laplaceScaleKernel α) (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun _ hw ↦ Or.inl (Set.mem_Ioi.mp hw).ne').div
      ((continuous_id.add continuous_const).pow 3).continuousOn
      fun w hw ↦ by have : (0 : ℝ) < w := Set.mem_Ioi.mp hw; positivity
  exact hc.aestronglyMeasurable measurableSet_Ioi

private lemma integrableOn_laplaceScaleKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (laplaceScaleKernel α) (Set.Ioi 0) volume := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hint : IntegrableOn (fun w : ℝ ↦ w ^ (-α)) (Set.Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
    refine hint.mono' ((aestronglyMeasurable_laplaceScaleKernel α).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have hw0 : 0 < w := hw.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [laplaceScaleKernel]; positivity)]
    have hden : (1 : ℝ) ≤ (w + 1) ^ 3 := by
      have : (1 : ℝ) ≤ w + 1 := by linarith
      exact one_le_pow₀ this
    exact div_le_self (Real.rpow_nonneg hw0.le _) hden
  · have hint : IntegrableOn (fun w : ℝ ↦ w ^ (-3 : ℝ)) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine hint.mono' ((aestronglyMeasurable_laplaceScaleKernel α).mono_measure
      (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw1 : 1 < w := hw
    have hw0 : 0 < w := zero_lt_one.trans hw1
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [laplaceScaleKernel]; positivity)]
    have hpow : w ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hw1.le (by linarith)
    have hden : w ^ 3 ≤ (w + 1) ^ 3 := by gcongr; linarith
    have hrew : w ^ (-3 : ℝ) = (w ^ (3 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hw0.le]
      norm_cast
    calc laplaceScaleKernel α w = w ^ (-α) / (w + 1) ^ 3 := rfl
      _ ≤ 1 / w ^ 3 := div_le_div₀ zero_le_one hpow (by positivity) hden
      _ = w ^ (-3 : ℝ) := by rw [one_div, hrew]

private lemma laplaceScaleKernel_integral_one_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < ∫ w in Set.Ioi (1 : ℝ), laplaceScaleKernel α w := by
  have hint1 : IntegrableOn (laplaceScaleKernel α) (Set.Ioi 1) volume :=
    (integrableOn_laplaceScaleKernel hα0 hα1).mono_set (Set.Ioi_subset_Ioi zero_le_one)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw0 : 0 < w := zero_lt_one.trans hw.out
      dsimp [laplaceScaleKernel]
      positivity) hint1]
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Function.support (laplaceScaleKernel α) ∩ Set.Ioi 1 := by
    intro w hw
    refine ⟨?_, hw.1⟩
    rw [Function.mem_support]
    have hw0 : 0 < w := zero_lt_one.trans hw.1
    dsimp [laplaceScaleKernel]
    positivity
  exact (by simp [Real.volume_Ioo] : (0 : ℝ≥0∞) < volume (Set.Ioo (1 : ℝ) 2)).trans_le
    (measure_mono hsub)

private lemma integrableOn_scaled_rpow_div_cube {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-α) / (u + (ℓ : ℝ)) ^ 3) (Set.Ioi 0) volume := by
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ (-α) / (u + (ℓ : ℝ)) ^ 3)
      (volume.restrict (Set.Ioi 0)) := by
    have hc : ContinuousOn (fun u : ℝ ↦ u ^ (-α) / (u + (ℓ : ℝ)) ^ 3) (Set.Ioi 0) :=
      (continuousOn_id.rpow_const fun _ hu ↦ Or.inl (Set.mem_Ioi.mp hu).ne').div
        ((continuous_id.add continuous_const).pow 3).continuousOn
        fun u hu ↦ by have : (0 : ℝ) < u := Set.mem_Ioi.mp hu; positivity
    exact hc.aestronglyMeasurable measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-α)) (Set.Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
    refine hint.mono' (hmeas.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hden : (1 : ℝ) ≤ (u + (ℓ : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
    exact div_le_self (Real.rpow_nonneg hu0.le _) hden
  · have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-3 : ℝ)) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine hint.mono'
      (hmeas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 < u := hu
    have hu0 : 0 < u := zero_lt_one.trans hu1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow : u ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1.le (by linarith)
    have hden : u ^ 3 ≤ (u + (ℓ : ℝ)) ^ 3 := by gcongr; linarith
    have hrew : u ^ (-3 : ℝ) = (u ^ (3 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hu0.le]; norm_cast
    calc u ^ (-α) / (u + (ℓ : ℝ)) ^ 3
        ≤ 1 / u ^ 3 := div_le_div₀ zero_le_one hpow (by positivity) hden
      _ = u ^ (-3 : ℝ) := by rw [one_div, hrew]

private lemma scaled_rpow_div_cube_eq {α : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {w : ℝ} (hw : 0 < w) :
    ((ℓ : ℝ) * w) ^ (-α) / ((ℓ : ℝ) * w + (ℓ : ℝ)) ^ 3 =
      (ℓ : ℝ) ^ (-(α + 3)) * laplaceScaleKernel α w := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hw1_ne : w + 1 ≠ 0 := by positivity
  rw [Real.mul_rpow hℓ_pos.le hw.le,
    show (ℓ : ℝ) * w + (ℓ : ℝ) = (ℓ : ℝ) * (w + 1) by ring, mul_pow]
  have h3 : (ℓ : ℝ) ^ (-(α + 3)) = (ℓ : ℝ) ^ (-α) / (ℓ : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (ℓ : ℝ) 3, ← Real.rpow_sub hℓ_pos]
    congr 1; ring
  dsimp [laplaceScaleKernel]
  rw [h3]
  field_simp [hℓ_pos.ne', hw1_ne]

private lemma integral_rpow_div_add_cube_Ioi {α : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (-α) / (u + (ℓ : ℝ)) ^ 3 =
      (ℓ : ℝ) ^ (-(α + 2)) * ∫ w in Set.Ioi (0 : ℝ), laplaceScaleKernel α w := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hscale := integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ (-α) / (u + (ℓ : ℝ)) ^ 3)
    (a := (0 : ℝ)) (b := (ℓ : ℝ)) hℓ_pos
  simp only [mul_zero, smul_eq_mul] at hscale
  have hrew : ∫ w in Set.Ioi (0 : ℝ), ((ℓ : ℝ) * w) ^ (-α) / ((ℓ : ℝ) * w + (ℓ : ℝ)) ^ 3 =
      (ℓ : ℝ) ^ (-(α + 3)) * ∫ w in Set.Ioi (0 : ℝ), laplaceScaleKernel α w := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun w hw ↦ scaled_rpow_div_cube_eq hℓ hw),
      integral_const_mul]
  rw [hrew] at hscale
  have h1 : (ℓ : ℝ) * ((ℓ : ℝ) ^ (-(α + 3)) * ∫ w in Set.Ioi (0 : ℝ), laplaceScaleKernel α w) =
      (ℓ : ℝ) ^ (-(α + 2)) * ∫ w in Set.Ioi (0 : ℝ), laplaceScaleKernel α w := by
    have hpow : (ℓ : ℝ) * (ℓ : ℝ) ^ (-(α + 3)) = (ℓ : ℝ) ^ (-(α + 2)) := by
      nth_rw 1 [← Real.rpow_one (ℓ : ℝ)]
      rw [← Real.rpow_add hℓ_pos]
      congr 1; ring
    rw [← mul_assoc, hpow]
  calc ∫ u in Set.Ioi (0 : ℝ), u ^ (-α) / (u + (ℓ : ℝ)) ^ 3
      = (ℓ : ℝ) * ((ℓ : ℝ)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), u ^ (-α) / (u + (ℓ : ℝ)) ^ 3) := by
          field_simp [hℓ_pos.ne']
    _ = (ℓ : ℝ) * ((ℓ : ℝ) ^ (-(α + 3)) * ∫ w in Set.Ioi (0 : ℝ), laplaceScaleKernel α w) := by
          rw [← hscale]
    _ = (ℓ : ℝ) ^ (-(α + 2)) * ∫ w in Set.Ioi (0 : ℝ), laplaceScaleKernel α w := h1

private lemma integral_rpow_div_add_cube_Ioi_one_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (ℓ : ℝ) ^ (-(α + 2)) * ∫ w in Set.Ioi (1 : ℝ), laplaceScaleKernel α w ≤
      ∫ u in Set.Ioi (1 : ℝ), u ^ (-α) / (u + (ℓ : ℝ)) ^ 3 := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hinv_le : (ℓ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓ1
  have hinv_nn : (0 : ℝ) ≤ (ℓ : ℝ)⁻¹ := inv_nonneg.mpr hℓ_pos.le
  have hscale := integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ (-α) / (u + (ℓ : ℝ)) ^ 3)
    (a := (ℓ : ℝ)⁻¹) (b := (ℓ : ℝ)) hℓ_pos
  simp only [mul_inv_cancel₀ hℓ_pos.ne', smul_eq_mul] at hscale
  have hint_inv : IntegrableOn (laplaceScaleKernel α) (Set.Ioi ((ℓ : ℝ)⁻¹)) volume :=
    (integrableOn_laplaceScaleKernel hα0 hα1).mono_set (Set.Ioi_subset_Ioi hinv_nn)
  have hmono : ∫ w in Set.Ioi (1 : ℝ), laplaceScaleKernel α w ≤
      ∫ w in Set.Ioi ((ℓ : ℝ)⁻¹), laplaceScaleKernel α w := by
    refine setIntegral_mono_set hint_inv ?_ (Eventually.of_forall (Set.Ioi_subset_Ioi hinv_le))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := hinv_nn.trans_lt hw.out
    dsimp [laplaceScaleKernel]; positivity
  have hrew : ∫ w in Set.Ioi ((ℓ : ℝ)⁻¹), ((ℓ : ℝ) * w) ^ (-α) / ((ℓ : ℝ) * w + (ℓ : ℝ)) ^ 3 =
      (ℓ : ℝ) ^ (-(α + 3)) * ∫ w in Set.Ioi ((ℓ : ℝ)⁻¹), laplaceScaleKernel α w := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun w hw ↦
        scaled_rpow_div_cube_eq hℓ (hinv_nn.trans_lt hw)),
      integral_const_mul]
  rw [hrew] at hscale
  have hpow : (ℓ : ℝ) * (ℓ : ℝ) ^ (-(α + 3)) = (ℓ : ℝ) ^ (-(α + 2)) := by
    nth_rw 1 [← Real.rpow_one (ℓ : ℝ)]
    rw [← Real.rpow_add hℓ_pos]
    congr 1; ring
  calc (ℓ : ℝ) ^ (-(α + 2)) * ∫ w in Set.Ioi (1 : ℝ), laplaceScaleKernel α w
      ≤ (ℓ : ℝ) ^ (-(α + 2)) * ∫ w in Set.Ioi ((ℓ : ℝ)⁻¹), laplaceScaleKernel α w := by
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (ℓ : ℝ) * ((ℓ : ℝ) ^ (-(α + 3)) *
          ∫ w in Set.Ioi ((ℓ : ℝ)⁻¹), laplaceScaleKernel α w) := by
        rw [← mul_assoc, hpow]
    _ = (ℓ : ℝ) * ((ℓ : ℝ)⁻¹ * ∫ u in Set.Ioi (1 : ℝ), u ^ (-α) / (u + (ℓ : ℝ)) ^ 3) := by
        rw [hscale]
    _ = ∫ u in Set.Ioi (1 : ℝ), u ^ (-α) / (u + (ℓ : ℝ)) ^ 3 := by
        field_simp [hℓ_pos.ne']

-- ## Main sharp angular power spectrum bounds for $0 < H < 1/2$ (Theorem 2.2 repair)

/-- Sharp two-sided bounds of order $\ell^{-(2H+2)}$ for the sign-corrected angular power
spectrum $d_\ell^{\mathrm{spec}}$ (`signedAngularPowerSpectrum H ℓ`) for every Hurst index
$0 < H < 1/2$. This is the sharp mathematical repair of Theorem 2.2 (Eq. (9)) in `main.tex`. -/
theorem signedAngularPowerSpectrum_bounds {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    ∃ K₁ : ℝ, 0 < K₁ ∧
      K₁⁻¹ ≤ signedAngularPowerSpectrum H 0 ∧ signedAngularPowerSpectrum H 0 ≤ K₁ ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ →
        K₁⁻¹ * (ℓ : ℝ) ^ (-(2 * H + 2)) ≤ signedAngularPowerSpectrum H ℓ ∧
        signedAngularPowerSpectrum H ℓ ≤ K₁ * (ℓ : ℝ) ^ (-(2 * H + 2)) := by
  obtain ⟨c, hc_pos, hc_lap⟩ := neg_angularPowerSpectrum_eq_laplace hH0 hH1
  have h2H0 : 0 < 2 * H := by linarith
  have h2H1 : 2 * H < 1 := by linarith
  set J_full : ℝ := ∫ w in Set.Ioi (0 : ℝ), laplaceScaleKernel (2 * H) w
  set J_tail : ℝ := ∫ w in Set.Ioi (1 : ℝ), laplaceScaleKernel (2 * H) w
  have hJ_tail_pos : 0 < J_tail := laplaceScaleKernel_integral_one_pos h2H0 h2H1
  have hJ_full_pos : 0 < J_full := by
    have hint0 := integrableOn_laplaceScaleKernel h2H0 h2H1
    have hle : J_tail ≤ J_full := by
      refine setIntegral_mono_set hint0 ?_ (Eventually.of_forall (Set.Ioi_subset_Ioi zero_le_one))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw0 : 0 < w := hw.out
      dsimp [laplaceScaleKernel]; positivity
    exact hJ_tail_pos.trans_le hle
  set A_lo : ℝ := c * (Real.exp (-(3 / 4)) / 32) * J_tail
  set A_hi : ℝ := c * (96 * π * Real.exp (3 / 4)) * J_full
  have hA_lo_pos : 0 < A_lo := by dsimp [A_lo]; positivity
  have hA_hi_pos : 0 < A_hi := by dsimp [A_hi]; positivity
  have hd0_pos : 0 < angularPowerSpectrum H 0 := angularPowerSpectrum_zero_pos hH0
  set K₁ : ℝ := max (max (angularPowerSpectrum H 0) (angularPowerSpectrum H 0)⁻¹)
    (max A_hi A_lo⁻¹)
  have hK₁_pos : 0 < K₁ := by positivity
  refine ⟨K₁, hK₁_pos, ?_, ?_, fun ℓ hℓ ↦ ?_⟩
  · rw [signedAngularPowerSpectrum_zero]
    have h1 : (angularPowerSpectrum H 0)⁻¹ ≤ K₁ :=
      (le_max_right _ _).trans (le_max_left _ _)
    calc K₁⁻¹ ≤ ((angularPowerSpectrum H 0)⁻¹)⁻¹ := inv_anti₀ (by positivity) h1
      _ = angularPowerSpectrum H 0 := inv_inv _
  · rw [signedAngularPowerSpectrum_zero]
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have hℓ_ne : ℓ ≠ 0 := by omega
    rw [signedAngularPowerSpectrum_of_ne_zero H hℓ_ne]
    obtain ⟨hint_lap, hneg_eq⟩ := hc_lap hℓ
    have hint_g0 : IntegrableOn (fun u : ℝ ↦ u ^ (-(2 * H)) / (u + (ℓ : ℝ)) ^ 3)
        (Set.Ioi 0) volume := integrableOn_scaled_rpow_div_cube h2H0 h2H1 hℓ
    have hint_g1 : IntegrableOn (fun u : ℝ ↦ u ^ (-(2 * H)) / (u + (ℓ : ℝ)) ^ 3)
        (Set.Ioi 1) volume := hint_g0.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have hrew_u (u : ℝ) (hu : 0 < u) :
        u ^ (-(2 * H) - 1) * (u / (u + (ℓ : ℝ)) ^ 3) = u ^ (-(2 * H)) / (u + (ℓ : ℝ)) ^ 3 := by
      have hsub : u ^ (-(2 * H) - 1) * u = u ^ (-(2 * H)) := by
        nth_rw 2 [← Real.rpow_one u]
        rw [← Real.rpow_add hu]
        congr 1; ring
      rw [mul_div_assoc', hsub]
    have h_lo_int : (Real.exp (-(3 / 4)) / 32) *
          ((ℓ : ℝ) ^ (-(2 * H + 2)) * J_tail) ≤
        ∫ u in Set.Ioi (0 : ℝ), u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u := by
      have hsub_dom : ∫ u in Set.Ioi (1 : ℝ), u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u ≤
          ∫ u in Set.Ioi (0 : ℝ), u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u := by
        refine setIntegral_mono_set hint_lap ?_
          (Eventually.of_forall (Set.Ioi_subset_Ioi zero_le_one))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg (Real.rpow_nonneg hu.out.le _) (legendreSinLaplace_pos hu.out hℓ).le
      have hpt_lo : ∫ u in Set.Ioi (1 : ℝ), (Real.exp (-(3 / 4)) / 32) *
            (u ^ (-(2 * H)) / (u + (ℓ : ℝ)) ^ 3) ≤
          ∫ u in Set.Ioi (1 : ℝ), u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u := by
        refine integral_mono_ae (hint_g1.const_mul _)
          (hint_lap.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu1 : 1 < u := hu
        have hu0 : 0 < u := zero_lt_one.trans hu1
        have hS := legendreSinLaplace_lower_ge_one hu1.le hℓ
        calc (Real.exp (-(3 / 4)) / 32) * (u ^ (-(2 * H)) / (u + (ℓ : ℝ)) ^ 3)
            = u ^ (-(2 * H) - 1) * ((Real.exp (-(3 / 4)) / 32) * (u / (u + (ℓ : ℝ)) ^ 3)) := by
              rw [← hrew_u u hu0]; ring
          _ ≤ u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u :=
              mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hu0.le _)
      rw [integral_const_mul] at hpt_lo
      have hscale_lo := integral_rpow_div_add_cube_Ioi_one_ge h2H0 h2H1 hℓ
      calc (Real.exp (-(3 / 4)) / 32) * ((ℓ : ℝ) ^ (-(2 * H + 2)) * J_tail)
          ≤ (Real.exp (-(3 / 4)) / 32) *
              ∫ u in Set.Ioi (1 : ℝ), u ^ (-(2 * H)) / (u + (ℓ : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left hscale_lo (by positivity)
        _ ≤ ∫ u in Set.Ioi (1 : ℝ), u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u := hpt_lo
        _ ≤ ∫ u in Set.Ioi (0 : ℝ), u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u := hsub_dom
    have h_hi_int : ∫ u in Set.Ioi (0 : ℝ), u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u ≤
        (96 * π * Real.exp (3 / 4)) * ((ℓ : ℝ) ^ (-(2 * H + 2)) * J_full) := by
      have hpt_hi : ∫ u in Set.Ioi (0 : ℝ), u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u ≤
          ∫ u in Set.Ioi (0 : ℝ), (96 * π * Real.exp (3 / 4)) *
            (u ^ (-(2 * H)) / (u + (ℓ : ℝ)) ^ 3) := by
        refine integral_mono_ae hint_lap (hint_g0.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := hu
        have hS := legendreSinLaplace_upper hu0 hℓ
        calc u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u
            ≤ u ^ (-(2 * H) - 1) *
                ((96 * π * Real.exp (3 / 4)) * (u / (u + (ℓ : ℝ)) ^ 3)) :=
              mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hu0.le _)
          _ = (96 * π * Real.exp (3 / 4)) * (u ^ (-(2 * H)) / (u + (ℓ : ℝ)) ^ 3) := by
              rw [← hrew_u u hu0]; ring
      rw [integral_const_mul, integral_rpow_div_add_cube_Ioi hℓ] at hpt_hi
      exact hpt_hi
    have hlo_A : A_lo * (ℓ : ℝ) ^ (-(2 * H + 2)) ≤ -angularPowerSpectrum H ℓ := by
      rw [hneg_eq]
      calc A_lo * (ℓ : ℝ) ^ (-(2 * H + 2))
          = c * ((Real.exp (-(3 / 4)) / 32) * ((ℓ : ℝ) ^ (-(2 * H + 2)) * J_tail)) := by
            dsimp [A_lo]; ring
        _ ≤ c * ∫ u in Set.Ioi (0 : ℝ), u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u :=
            mul_le_mul_of_nonneg_left h_lo_int hc_pos.le
    have hhi_A : -angularPowerSpectrum H ℓ ≤ A_hi * (ℓ : ℝ) ^ (-(2 * H + 2)) := by
      rw [hneg_eq]
      calc c * ∫ u in Set.Ioi (0 : ℝ), u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u
          ≤ c * ((96 * π * Real.exp (3 / 4)) * ((ℓ : ℝ) ^ (-(2 * H + 2)) * J_full)) :=
            mul_le_mul_of_nonneg_left h_hi_int hc_pos.le
        _ = A_hi * (ℓ : ℝ) ^ (-(2 * H + 2)) := by dsimp [A_hi]; ring
    have hK_lo : K₁⁻¹ ≤ A_lo := by
      have h1 : A_lo⁻¹ ≤ K₁ := (le_max_right _ _).trans (le_max_right _ _)
      calc K₁⁻¹ ≤ (A_lo⁻¹)⁻¹ := inv_anti₀ (by positivity) h1
        _ = A_lo := inv_inv _
    have hK_hi : A_hi ≤ K₁ := (le_max_left _ _).trans (le_max_right _ _)
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hK_lo (by positivity)).trans hlo_A
    · exact hhi_A.trans (mul_le_mul_of_nonneg_right hK_hi (by positivity))

/-- Equivalent two-sided $\Theta(\ell^{-(2H+2)})$ bounds phrased directly in terms of
`angularPowerSpectrum H 0` and `-angularPowerSpectrum H ℓ` ($\ell \ge 1$) for $0 < H < 1/2$. -/
theorem angularPowerSpectrum_neg_bounds {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    ∃ K₁ : ℝ, 0 < K₁ ∧
      K₁⁻¹ ≤ angularPowerSpectrum H 0 ∧ angularPowerSpectrum H 0 ≤ K₁ ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ →
        K₁⁻¹ * (ℓ : ℝ) ^ (-(2 * H + 2)) ≤ -angularPowerSpectrum H ℓ ∧
        -angularPowerSpectrum H ℓ ≤ K₁ * (ℓ : ℝ) ^ (-(2 * H + 2)) := by
  obtain ⟨K₁, hK₁, h0_lo, h0_hi, h_tail⟩ := signedAngularPowerSpectrum_bounds hH0 hH1
  refine ⟨K₁, hK₁, by simpa using h0_lo, by simpa using h0_hi, fun ℓ hℓ ↦ ?_⟩
  simpa [signedAngularPowerSpectrum_of_ne_zero H (by omega : ℓ ≠ 0)] using h_tail ℓ hℓ

/-- Weighted summability $\sum_{\ell=0}^\infty (2\ell + 1) |d_\ell| < \infty$ of the angular power
spectrum for all $0 < H < 1/2$. -/
theorem summable_two_mul_add_one_mul_abs_angularPowerSpectrum {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    Summable (fun ℓ : ℕ ↦ (2 * (ℓ : ℝ) + 1) * |angularPowerSpectrum H ℓ|) := by
  obtain ⟨K₁, hK₁, _, _, h_tail⟩ := angularPowerSpectrum_neg_bounds hH0 hH1
  have hbase : Summable (fun ℓ : ℕ ↦ (3 * K₁) * ((ℓ : ℝ) ^ (2 * H + 1))⁻¹) := by
    have hp : 1 < 2 * H + 1 := by linarith
    exact (Real.summable_nat_rpow_inv.mpr hp).mul_left (3 * K₁)
  refine Summable.of_nonneg_of_le (fun ℓ ↦ mul_nonneg (by positivity) (abs_nonneg _))
    (fun ℓ ↦ ?_) ((summable_nat_add_iff 1).mpr hbase) |> (summable_nat_add_iff 1).mp
  have hℓ : 1 ≤ ℓ + 1 := Nat.succ_le_succ (Nat.zero_le ℓ)
  have hℓ_pos : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by positivity
  have hneg_pos : 0 < -angularPowerSpectrum H (ℓ + 1) :=
    angularPowerSpectrum_neg_of_lt_half hH0 hH1 hℓ
  have habs : |angularPowerSpectrum H (ℓ + 1)| = -angularPowerSpectrum H (ℓ + 1) :=
    abs_of_neg (by linarith)
  have hbound : -angularPowerSpectrum H (ℓ + 1) ≤ K₁ * ((ℓ + 1 : ℕ) : ℝ) ^ (-(2 * H + 2)) :=
    (h_tail (ℓ + 1) hℓ).2
  have h2ℓ : 2 * ((ℓ + 1 : ℕ) : ℝ) + 1 ≤ 3 * ((ℓ + 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast hℓ
    linarith
  have hpow : ((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ (-(2 * H + 2)) =
      (((ℓ + 1 : ℕ) : ℝ) ^ (2 * H + 1))⁻¹ := by
    rw [← Real.rpow_neg hℓ_pos.le]
    nth_rw 1 [← Real.rpow_one (((ℓ + 1 : ℕ) : ℝ))]
    rw [← Real.rpow_add hℓ_pos]
    congr 1; ring
  calc (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) * |angularPowerSpectrum H (ℓ + 1)|
      = (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) * (-angularPowerSpectrum H (ℓ + 1)) := by rw [habs]
    _ ≤ (3 * ((ℓ + 1 : ℕ) : ℝ)) * (K₁ * ((ℓ + 1 : ℕ) : ℝ) ^ (-(2 * H + 2))) :=
        mul_le_mul h2ℓ hbound (by positivity) (by positivity)
    _ = (3 * K₁) * (((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ (-(2 * H + 2))) := by ring
    _ = (3 * K₁) * (((ℓ + 1 : ℕ) : ℝ) ^ (2 * H + 1))⁻¹ := by rw [hpow]

end Papers.arxiv_1707_05021

