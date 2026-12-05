module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, "Asymptotic
   behavior for the radial eigenvalues of p-Laplacian in certain annular domains",
   arXiv:1705.05182v1, https://arxiv.org/abs/1705.05182v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HalfLinearDirichlet.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Radial-to-Unit-Interval Change of Variables for the Annular $p$-Laplacian

This module formalizes the change of variables mapping the $1$-dimensional radial Dirichlet
$p$-Laplacian eigenvalue problem Eq. (1.3) on $(R, \overline{R})$ to the weighted
unit-interval Dirichlet problem Eq. (1.4) on $(0, 1)$, following
`main.tex` (`arXiv:1705.05182v1`, Section 1 L143–187, Section 2 L323–340 & L393–420,
and Section 3 L498–517).

## Main declarations

* `subcritA`, `subcritB`, `subcritT`, `subcritR`, `subcritWeight`: constants $A, B$, coordinate
  maps $t(r) = -A / r^{(N-p)/(p-1)} + B$, $r(t) = (A / (B - t))^{(p-1)/(N-p)}$, and weight
  $q_{R,\overline{R}}(t)$ (Eq. (1.5)) for $1 < p < N$.
* `critT`, `critR`, `critWeight`: coordinate maps $t(r) = \ln(r / R) / \ln(\overline{R} / R)$,
  $r(t) = R (\overline{R} / R)^t$, and weight $q_{R,\overline{R}}(t)$ (Eq. (1.6)) for $p = N$.
* `radialToUnit`, `radialToUnitInv`, `annularWeight`, `qBarMinus`, `qBarPlus`: unified coordinate
  maps, transformed weight $q_{R,\overline{R}}$, and truncated integral means $\bar{q}_-$,
  $\bar{q}_+$.
* `hasDerivAt_subcritWeight`, `subcritWeight_zero_le_le_one`, `subcritWeight_two_zero`,
  `subcritWeight_two_one`, `subcritWeight_odd_dim`, `subcritWeight_odd_dim_unit_gap_zero`,
  `subcritWeight_odd_dim_unit_gap_one`: monotonicity, $C^1([0, 1])$ regularity, and explicit
  endpoint evaluations in Sections 2 and 3.
* `hasDerivAt_critWeight`, `critWeight_zero_le_le_one`, `contDiffOn_one_annularWeight`,
  `strictMonoOn_annularWeight`, `annularWeight_bounds_on_Icc`: regularity, positivity,
  monotonicity, and endpoint bounds for $1 < p \le N$.
* `radial_to_unit_dirichlet`, `unit_to_radial_dirichlet`, `radial_unit_dirichlet_iff`:
  bidirectional equivalence between Eq. (1.3) on $[R, \overline{R}]$ and Eq. (1.4) on
  $[0, 1]$, preserving eigenvalues $\lambda$, boundary conditions, nontriviality, and exact
  interior zero counts $k - 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_1705_05182

open Filter MeasureTheory ODE Real Set TauCeti.Manifold
open scoped Topology

/-! ### Section 1: Exact Paper Definitions (Eq. (1.5), Eq. (1.6), $\bar{q}_-$, $\bar{q}_+$) -/

section Definitions

/-- Constant $A = (R\overline{R})^{(N-p)/(p-1)} / (\overline{R}^{(N-p)/(p-1)} - R^{(N-p)/(p-1)})$
(`main.tex` L146). -/
def subcritA (N : ℕ) (p R Rbar : ℝ) : ℝ :=
  (R * Rbar) ^ (((N : ℝ) - p) / (p - 1)) /
    (Rbar ^ (((N : ℝ) - p) / (p - 1)) - R ^ (((N : ℝ) - p) / (p - 1)))

/-- Definitional unfolding of `subcritA`. -/
theorem subcritA_def (N : ℕ) (p R Rbar : ℝ) :
    subcritA N p R Rbar =
      (R * Rbar) ^ (((N : ℝ) - p) / (p - 1)) /
        (Rbar ^ (((N : ℝ) - p) / (p - 1)) - R ^ (((N : ℝ) - p) / (p - 1))) := by
  rw [subcritA]

/-- Constant $B = \overline{R}^{(N-p)/(p-1)} / (\overline{R}^{(N-p)/(p-1)} - R^{(N-p)/(p-1)})$
(`main.tex` L146). -/
def subcritB (N : ℕ) (p R Rbar : ℝ) : ℝ :=
  Rbar ^ (((N : ℝ) - p) / (p - 1)) /
    (Rbar ^ (((N : ℝ) - p) / (p - 1)) - R ^ (((N : ℝ) - p) / (p - 1)))

/-- Definitional unfolding of `subcritB`. -/
theorem subcritB_def (N : ℕ) (p R Rbar : ℝ) :
    subcritB N p R Rbar =
      Rbar ^ (((N : ℝ) - p) / (p - 1)) /
        (Rbar ^ (((N : ℝ) - p) / (p - 1)) - R ^ (((N : ℝ) - p) / (p - 1))) := by
  rw [subcritB]

/-- Coordinate map $t(r) = -A / r^{(N-p)/(p-1)} + B$ for $N > p$ (`main.tex` L145). -/
def subcritT (N : ℕ) (p R Rbar r : ℝ) : ℝ :=
  -subcritA N p R Rbar / r ^ (((N : ℝ) - p) / (p - 1)) + subcritB N p R Rbar

/-- Definitional unfolding of `subcritT`. -/
theorem subcritT_def (N : ℕ) (p R Rbar r : ℝ) :
    subcritT N p R Rbar r =
      -subcritA N p R Rbar / r ^ (((N : ℝ) - p) / (p - 1)) + subcritB N p R Rbar := by
  rw [subcritT]

/-- Inverse coordinate map $r(t) = (A / (B - t))^{(p-1)/(N-p)}$ for $N > p$ (`main.tex` L145). -/
def subcritR (N : ℕ) (p R Rbar t : ℝ) : ℝ :=
  (subcritA N p R Rbar / (subcritB N p R Rbar - t)) ^ ((p - 1) / ((N : ℝ) - p))

/-- Definitional unfolding of `subcritR`. -/
theorem subcritR_def (N : ℕ) (p R Rbar t : ℝ) :
    subcritR N p R Rbar t =
      (subcritA N p R Rbar / (subcritB N p R Rbar - t)) ^ ((p - 1) / ((N : ℝ) - p)) := by
  rw [subcritR]

/-- Transformed ODE weight $q_{R,\overline{R}}(t)$ for $N > p$ (Eq. (1.5), `main.tex` L159). -/
def subcritWeight (N : ℕ) (p R Rbar t : ℝ) : ℝ :=
  ((p - 1) / ((N : ℝ) - p)) ^ p * (subcritA N p R Rbar) ^ ((p - 1) * p / ((N : ℝ) - p)) /
    (subcritB N p R Rbar - t) ^ (p * ((N : ℝ) - 1) / ((N : ℝ) - p))

/-- Definitional unfolding of `subcritWeight`. -/
theorem subcritWeight_def (N : ℕ) (p R Rbar t : ℝ) :
    subcritWeight N p R Rbar t =
      ((p - 1) / ((N : ℝ) - p)) ^ p * (subcritA N p R Rbar) ^ ((p - 1) * p / ((N : ℝ) - p)) /
        (subcritB N p R Rbar - t) ^ (p * ((N : ℝ) - 1) / ((N : ℝ) - p)) := by
  rw [subcritWeight]

/-- Coordinate map $t(r) = \ln(r / R) / \ln(\overline{R} / R)$ for $p = N$ (`main.tex` L162). -/
def critT (R Rbar r : ℝ) : ℝ :=
  Real.log (r / R) / Real.log (Rbar / R)

/-- Definitional unfolding of `critT`. -/
theorem critT_def (R Rbar r : ℝ) :
    critT R Rbar r = Real.log (r / R) / Real.log (Rbar / R) := by
  rw [critT]

/-- Inverse coordinate map $r(t) = R (\overline{R} / R)^t$ for $p = N$ (`main.tex` L162). -/
def critR (R Rbar t : ℝ) : ℝ :=
  R * (Rbar / R) ^ t

/-- Definitional unfolding of `critR`. -/
theorem critR_def (R Rbar t : ℝ) :
    critR R Rbar t = R * (Rbar / R) ^ t := by
  rw [critR]

/-- Transformed ODE weight $q_{R,\overline{R}}(t) =
(R (\overline{R} / R)^t \ln(\overline{R} / R))^p$ for $p = N$ (Eq. (1.6), `main.tex` L164). -/
def critWeight (p R Rbar t : ℝ) : ℝ :=
  (R * (Rbar / R) ^ t * Real.log (Rbar / R)) ^ p

/-- Definitional unfolding of `critWeight`. -/
theorem critWeight_def (p R Rbar t : ℝ) :
    critWeight p R Rbar t = (R * (Rbar / R) ^ t * Real.log (Rbar / R)) ^ p := by
  rw [critWeight]

/-- Unified radial-to-unit-interval coordinate map (`main.tex` L145, L162). -/
def radialToUnit (N : ℕ) (p R Rbar r : ℝ) : ℝ :=
  if p = (N : ℝ) then critT R Rbar r else subcritT N p R Rbar r

/-- Definitional unfolding of `radialToUnit`. -/
theorem radialToUnit_def (N : ℕ) (p R Rbar r : ℝ) :
    radialToUnit N p R Rbar r =
      if p = (N : ℝ) then critT R Rbar r else subcritT N p R Rbar r := by
  rw [radialToUnit]

/-- Simplification of `radialToUnit` when $p = N$. -/
@[simp]
theorem radialToUnit_of_eq {N : ℕ} {p : ℝ} (hpN : p = (N : ℝ)) (R Rbar r : ℝ) :
    radialToUnit N p R Rbar r = critT R Rbar r := by
  simp [radialToUnit_def, hpN]

/-- Simplification of `radialToUnit` when $p < N$. -/
@[simp]
theorem radialToUnit_of_lt {N : ℕ} {p : ℝ} (hpN : p < (N : ℝ)) (R Rbar r : ℝ) :
    radialToUnit N p R Rbar r = subcritT N p R Rbar r := by
  simp [radialToUnit_def, hpN.ne]

/-- Unified inverse coordinate map (`main.tex` L145, L162). -/
def radialToUnitInv (N : ℕ) (p R Rbar t : ℝ) : ℝ :=
  if p = (N : ℝ) then critR R Rbar t else subcritR N p R Rbar t

/-- Definitional unfolding of `radialToUnitInv`. -/
theorem radialToUnitInv_def (N : ℕ) (p R Rbar t : ℝ) :
    radialToUnitInv N p R Rbar t =
      if p = (N : ℝ) then critR R Rbar t else subcritR N p R Rbar t := by
  rw [radialToUnitInv]

/-- Simplification of `radialToUnitInv` when $p = N$. -/
@[simp]
theorem radialToUnitInv_of_eq {N : ℕ} {p : ℝ} (hpN : p = (N : ℝ)) (R Rbar t : ℝ) :
    radialToUnitInv N p R Rbar t = critR R Rbar t := by
  simp [radialToUnitInv_def, hpN]

/-- Simplification of `radialToUnitInv` when $p < N$. -/
@[simp]
theorem radialToUnitInv_of_lt {N : ℕ} {p : ℝ} (hpN : p < (N : ℝ)) (R Rbar t : ℝ) :
    radialToUnitInv N p R Rbar t = subcritR N p R Rbar t := by
  simp [radialToUnitInv_def, hpN.ne]

/-- Unified transformed weight $q_{R,\overline{R}}(t)$ (Eqs. (1.5)–(1.6)). -/
def annularWeight (N : ℕ) (p R Rbar t : ℝ) : ℝ :=
  if p = (N : ℝ) then critWeight p R Rbar t else subcritWeight N p R Rbar t

/-- Definitional unfolding of `annularWeight`. -/
theorem annularWeight_def (N : ℕ) (p R Rbar t : ℝ) :
    annularWeight N p R Rbar t =
      if p = (N : ℝ) then critWeight p R Rbar t else subcritWeight N p R Rbar t := by
  rw [annularWeight]

/-- Simplification of `annularWeight` when $p = N$. -/
@[simp]
theorem annularWeight_of_eq {N : ℕ} {p : ℝ} (hpN : p = (N : ℝ)) (R Rbar t : ℝ) :
    annularWeight N p R Rbar t = critWeight p R Rbar t := by
  simp [annularWeight_def, hpN]

/-- Simplification of `annularWeight` when $p < N$. -/
@[simp]
theorem annularWeight_of_lt {N : ℕ} {p : ℝ} (hpN : p < (N : ℝ)) (R Rbar t : ℝ) :
    annularWeight N p R Rbar t = subcritWeight N p R Rbar t := by
  simp [annularWeight_def, hpN.ne]

/-- Lower truncated integral mean $\bar{q}_-(R, \overline{R}) = \int_0^1 \min\{1, q(t)\}\,dt$
(`main.tex` L181). -/
def qBarMinus (N : ℕ) (p R Rbar : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, min 1 (annularWeight N p R Rbar t)

/-- Definitional unfolding of `qBarMinus`. -/
@[simp]
theorem qBarMinus_def (N : ℕ) (p R Rbar : ℝ) :
    qBarMinus N p R Rbar = ∫ t in (0 : ℝ)..1, min 1 (annularWeight N p R Rbar t) := by
  rw [qBarMinus]

/-- Upper truncated integral mean $\bar{q}_+(R, \overline{R}) = \int_0^1 \max\{1, q(t)\}\,dt$
(`main.tex` L185). -/
def qBarPlus (N : ℕ) (p R Rbar : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, max 1 (annularWeight N p R Rbar t)

/-- Definitional unfolding of `qBarPlus`. -/
@[simp]
theorem qBarPlus_def (N : ℕ) (p R Rbar : ℝ) :
    qBarPlus N p R Rbar = ∫ t in (0 : ℝ)..1, max 1 (annularWeight N p R Rbar t) := by
  rw [qBarPlus]

end Definitions

/-! ### Section 2: Subcritical ($1 < p < N$) Coordinate Maps and Weight Properties -/

section Subcritical

private lemma subcrit_exp_pos {N : ℕ} {p : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ)) :
    0 < ((N : ℝ) - p) / (p - 1) :=
  div_pos (sub_pos.mpr hpN) (sub_pos.mpr hp)

private lemma subcrit_inv_exp_pos {N : ℕ} {p : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ)) :
    0 < (p - 1) / ((N : ℝ) - p) :=
  div_pos (sub_pos.mpr hp) (sub_pos.mpr hpN)

private lemma subcrit_exp_mul_inv {N : ℕ} {p : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ)) :
    (((N : ℝ) - p) / (p - 1)) * ((p - 1) / ((N : ℝ) - p)) = 1 := by
  field_simp [(sub_pos.mpr hp).ne', (sub_pos.mpr hpN).ne']

private lemma subcrit_denom_pos {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    0 < Rbar ^ (((N : ℝ) - p) / (p - 1)) - R ^ (((N : ℝ) - p) / (p - 1)) :=
  sub_pos.mpr (rpow_lt_rpow hR.le hRR (subcrit_exp_pos hp hpN))

/-- Positivity of $A$ for $1 < p < N$ and $0 < R < \overline{R}$. -/
theorem subcritA_pos {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    0 < subcritA N p R Rbar := by
  rw [subcritA_def]
  exact div_pos (rpow_pos_of_pos (mul_pos hR (hR.trans hRR)) _) (subcrit_denom_pos hp hpN hR hRR)

/-- Strict inequality $1 < B$ for $1 < p < N$ and $0 < R < \overline{R}$. -/
theorem one_lt_subcritB {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    1 < subcritB N p R Rbar := by
  have hD := subcrit_denom_pos hp hpN hR hRR
  have hRpow : 0 < R ^ (((N : ℝ) - p) / (p - 1)) := rpow_pos_of_pos hR _
  rw [subcritB_def, one_lt_div hD]; linarith

private lemma subcritB_sub_one_eq {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    subcritB N p R Rbar - 1 =
      R ^ (((N : ℝ) - p) / (p - 1)) /
        (Rbar ^ (((N : ℝ) - p) / (p - 1)) - R ^ (((N : ℝ) - p) / (p - 1))) := by
  have hD := (subcrit_denom_pos hp hpN hR hRR).ne'
  rw [subcritB_def]; field_simp [hD]; ring

/-- Positivity of $B - t$ on $[0, 1]$. -/
theorem subcritB_sub_pos_of_mem_Icc {N : ℕ} {p R Rbar t : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (ht : t ∈ Icc 0 1) :
    0 < subcritB N p R Rbar - t := by
  linarith [one_lt_subcritB hp hpN hR hRR, ht.2]

private lemma subcritA_div_subcritB {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    subcritA N p R Rbar / subcritB N p R Rbar = R ^ (((N : ℝ) - p) / (p - 1)) := by
  have hRbar : 0 < Rbar := hR.trans hRR
  have hD := (subcrit_denom_pos hp hpN hR hRR).ne'
  have hRb := (rpow_pos_of_pos hRbar (((N : ℝ) - p) / (p - 1))).ne'
  rw [subcritA_def, subcritB_def, mul_rpow hR.le hRbar.le]; field_simp [hD, hRb]

private lemma subcritA_div_subcritB_sub_one {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    subcritA N p R Rbar / (subcritB N p R Rbar - 1) = Rbar ^ (((N : ℝ) - p) / (p - 1)) := by
  have hRbar : 0 < Rbar := hR.trans hRR
  have hD := (subcrit_denom_pos hp hpN hR hRR).ne'
  have hRp := (rpow_pos_of_pos hR (((N : ℝ) - p) / (p - 1))).ne'
  rw [subcritA_def, subcritB_sub_one_eq hp hpN hR hRR, mul_rpow hR.le hRbar.le]
  field_simp [hD, hRp]

/-- Endpoint `subcritT N p R Rbar R = 0`. -/
theorem subcritT_left {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    subcritT N p R Rbar R = 0 := by
  have hRp := (rpow_pos_of_pos hR (((N : ℝ) - p) / (p - 1))).ne'
  have hB : subcritB N p R Rbar ≠ 0 := (zero_lt_one.trans (one_lt_subcritB hp hpN hR hRR)).ne'
  have hA : subcritA N p R Rbar = subcritB N p R Rbar * R ^ (((N : ℝ) - p) / (p - 1)) := by
    rw [← subcritA_div_subcritB hp hpN hR hRR, mul_div_cancel₀ _ hB]
  rw [subcritT_def, hA]; field_simp [hRp]; ring

/-- Endpoint `subcritT N p R Rbar Rbar = 1`. -/
theorem subcritT_right {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    subcritT N p R Rbar Rbar = 1 := by
  have hRb := (rpow_pos_of_pos (hR.trans hRR) (((N : ℝ) - p) / (p - 1))).ne'
  have hB1 : subcritB N p R Rbar - 1 ≠ 0 := (sub_pos.mpr (one_lt_subcritB hp hpN hR hRR)).ne'
  have hA : subcritA N p R Rbar =
      (subcritB N p R Rbar - 1) * Rbar ^ (((N : ℝ) - p) / (p - 1)) := by
    rw [← subcritA_div_subcritB_sub_one hp hpN hR hRR, mul_div_cancel₀ _ hB1]
  rw [subcritT_def, hA]; field_simp [hRb]; ring

/-- Endpoint `subcritR N p R Rbar 0 = R`. -/
theorem subcritR_zero {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    subcritR N p R Rbar 0 = R := by
  rw [subcritR_def, sub_zero, subcritA_div_subcritB hp hpN hR hRR, ← rpow_mul hR.le,
    subcrit_exp_mul_inv hp hpN, rpow_one]

/-- Endpoint `subcritR N p R Rbar 1 = Rbar`. -/
theorem subcritR_one {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    subcritR N p R Rbar 1 = Rbar := by
  rw [subcritR_def, subcritA_div_subcritB_sub_one hp hpN hR hRR,
    ← rpow_mul (hR.trans hRR).le, subcrit_exp_mul_inv hp hpN, rpow_one]

/-- Left inverse `subcritR N p R Rbar (subcritT N p R Rbar r) = r` for `0 < r`. -/
theorem subcritR_subcritT {N : ℕ} {p R Rbar r : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (hr : 0 < r) :
    subcritR N p R Rbar (subcritT N p R Rbar r) = r := by
  have hA := (subcritA_pos hp hpN hR hRR).ne'
  have hrp := (rpow_pos_of_pos hr (((N : ℝ) - p) / (p - 1))).ne'
  rw [subcritR_def, subcritT_def]
  have hquot : subcritA N p R Rbar /
      (subcritB N p R Rbar - (-subcritA N p R Rbar / r ^ (((N : ℝ) - p) / (p - 1)) +
        subcritB N p R Rbar)) = r ^ (((N : ℝ) - p) / (p - 1)) := by
    field_simp [hA, hrp]; ring
  rw [hquot, ← rpow_mul hr.le, subcrit_exp_mul_inv hp hpN, rpow_one]

/-- Right inverse `subcritT N p R Rbar (subcritR N p R Rbar t) = t` for `t < subcritB`. -/
theorem subcritT_subcritR {N : ℕ} {p R Rbar t : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (ht : t < subcritB N p R Rbar) :
    subcritT N p R Rbar (subcritR N p R Rbar t) = t := by
  have hA := (subcritA_pos hp hpN hR hRR).ne'
  have hBt : 0 < subcritB N p R Rbar - t := sub_pos.mpr ht
  rw [subcritT_def, subcritR_def,
    ← rpow_mul (div_nonneg (subcritA_pos hp hpN hR hRR).le hBt.le),
    mul_comm, subcrit_exp_mul_inv hp hpN, rpow_one]
  field_simp [hA, hBt.ne']; ring

/-- Derivative of `subcritT` at `r > 0`. -/
theorem hasDerivAt_subcritT {N : ℕ} {p R Rbar r : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hr : 0 < r) :
    HasDerivAt (subcritT N p R Rbar)
      (subcritA N p R Rbar * (((N : ℝ) - p) / (p - 1)) *
        r ^ (-(((N : ℝ) - p) / (p - 1)) - 1)) r := by
  set α : ℝ := ((N : ℝ) - p) / (p - 1)
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (-α)) ((-α) * r ^ (-α - 1)) r :=
    hasDerivAt_rpow_const (Or.inl hr.ne')
  have hev : EqOn (subcritT N p R Rbar)
      (fun s : ℝ ↦ (-subcritA N p R Rbar) * s ^ (-α) + subcritB N p R Rbar) (Ioi 0) := by
    intro s hs; dsimp only [α]; rw [subcritT_def, rpow_neg (le_of_lt hs)]; ring
  refine (((hpow.const_mul (-subcritA N p R Rbar)).add_const
    (subcritB N p R Rbar)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with s hs; exact hev hs)).congr_deriv ?_
  have := (subcrit_exp_pos hp hpN).ne'; ring

/-- Derivative of `subcritR` at `t < subcritB`. -/
theorem hasDerivAt_subcritR {N : ℕ} {p R Rbar t : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (ht : t < subcritB N p R Rbar) :
    HasDerivAt (subcritR N p R Rbar)
      (((p - 1) / ((N : ℝ) - p)) * (subcritA N p R Rbar) ^ ((p - 1) / ((N : ℝ) - p)) *
        (subcritB N p R Rbar - t) ^ (-((p - 1) / ((N : ℝ) - p)) - 1)) t := by
  set β : ℝ := (p - 1) / ((N : ℝ) - p)
  have hA := subcritA_pos hp hpN hR hRR
  have hBt : 0 < subcritB N p R Rbar - t := sub_pos.mpr ht
  have hpow : HasDerivAt (fun s : ℝ ↦ (subcritB N p R Rbar - s) ^ (-β))
      ((-β) * (subcritB N p R Rbar - t) ^ (-β - 1) * (-1)) t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_rpow_const (Or.inl hBt.ne')).comp t
        ((hasDerivAt_id' t).const_sub (subcritB N p R Rbar))
  have hev : EqOn (subcritR N p R Rbar)
      (fun s : ℝ ↦ (subcritA N p R Rbar) ^ β * (subcritB N p R Rbar - s) ^ (-β))
      (Iio (subcritB N p R Rbar)) := by
    intro s hs; dsimp only [β]
    have hBs : 0 < subcritB N p R Rbar - s := sub_pos.mpr hs
    rw [subcritR_def, div_rpow hA.le hBs.le, rpow_neg hBs.le, div_eq_mul_inv]
  refine ((hpow.const_mul ((subcritA N p R Rbar) ^ β)).congr_of_eventuallyEq
    (by filter_upwards [Iio_mem_nhds ht] with s hs; exact hev hs)).congr_deriv ?_
  ring

/-- `subcritT` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_subcritT {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    StrictMonoOn (subcritT N p R Rbar) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun r hr ↦ (hasDerivAt_subcritT hp hpN hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ ?_)
  rw [interior_Ioi] at hr; rw [(hasDerivAt_subcritT hp hpN hr).deriv]
  exact mul_pos (mul_pos (subcritA_pos hp hpN hR hRR) (subcrit_exp_pos hp hpN))
    (rpow_pos_of_pos hr _)

/-- `subcritR` is strictly increasing on `(-∞, B)`. -/
theorem strictMonoOn_subcritR {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    StrictMonoOn (subcritR N p R Rbar) (Iio (subcritB N p R Rbar)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio _)
    (fun t ht ↦ (hasDerivAt_subcritR hp hpN hR hRR ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ ?_)
  rw [interior_Iio] at ht; rw [(hasDerivAt_subcritR hp hpN hR hRR ht).deriv]
  exact mul_pos
    (mul_pos (subcrit_inv_exp_pos hp hpN) (rpow_pos_of_pos (subcritA_pos hp hpN hR hRR) _))
    (rpow_pos_of_pos (sub_pos.mpr ht) _)

/-- `subcritT` is a bijection from `[R, Rbar]` onto `[0, 1]`. -/
theorem bijOn_subcritT_Icc {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    BijOn (subcritT N p R Rbar) (Icc R Rbar) (Icc 0 1) := by
  have hmono := (strictMonoOn_subcritT hp hpN hR hRR).mono
    (fun r hr ↦ hR.trans_le hr.1 : Icc R Rbar ⊆ Ioi 0)
  have hB := one_lt_subcritB hp hpN hR hRR
  refine ⟨fun r hr ↦ ⟨?_, ?_⟩, hmono.injOn, fun t ht ↦ ?_⟩
  · rw [← subcritT_left hp hpN hR hRR]; exact hmono.monotoneOn ⟨le_rfl, hRR.le⟩ hr hr.1
  · rw [← subcritT_right hp hpN hR hRR]; exact hmono.monotoneOn hr ⟨hRR.le, le_rfl⟩ hr.2
  · have hRmono := (strictMonoOn_subcritR hp hpN hR hRR).mono
      (fun s hs ↦ hs.2.trans_lt hB : Icc 0 1 ⊆ Iio (subcritB N p R Rbar))
    refine ⟨subcritR N p R Rbar t, ⟨?_, ?_⟩, subcritT_subcritR hp hpN hR hRR (ht.2.trans_lt hB)⟩
    · calc R = subcritR N p R Rbar 0 := (subcritR_zero hp hpN hR hRR).symm
        _ ≤ subcritR N p R Rbar t := hRmono.monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1
    · calc subcritR N p R Rbar t ≤ subcritR N p R Rbar 1 :=
          hRmono.monotoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2
        _ = Rbar := subcritR_one hp hpN hR hRR

/-- `subcritT` is a bijection from `(R, Rbar)` onto `(0, 1)`. -/
theorem bijOn_subcritT_Ioo {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    BijOn (subcritT N p R Rbar) (Ioo R Rbar) (Ioo 0 1) := by
  have hmono := (strictMonoOn_subcritT hp hpN hR hRR).mono
    (fun r hr ↦ hR.trans hr.1 : Ioo R Rbar ⊆ Ioi 0)
  have hB := one_lt_subcritB hp hpN hR hRR
  refine ⟨fun r hr ↦ ⟨?_, ?_⟩, hmono.injOn, fun t ht ↦ ?_⟩
  · rw [← subcritT_left hp hpN hR hRR]
    exact (strictMonoOn_subcritT hp hpN hR hRR) hR (hR.trans hr.1) hr.1
  · rw [← subcritT_right hp hpN hR hRR]
    exact (strictMonoOn_subcritT hp hpN hR hRR) (hR.trans hr.1) (hR.trans hRR) hr.2
  · refine ⟨subcritR N p R Rbar t, ⟨?_, ?_⟩, subcritT_subcritR hp hpN hR hRR (ht.2.trans hB)⟩
    · calc R = subcritR N p R Rbar 0 := (subcritR_zero hp hpN hR hRR).symm
        _ < subcritR N p R Rbar t :=
          (strictMonoOn_subcritR hp hpN hR hRR) (zero_lt_one.trans hB) (ht.2.trans hB) ht.1
    · calc subcritR N p R Rbar t < subcritR N p R Rbar 1 :=
          (strictMonoOn_subcritR hp hpN hR hRR) (ht.2.trans hB) hB ht.2
        _ = Rbar := subcritR_one hp hpN hR hRR

/-- Derivative of `subcritWeight` at `t < subcritB` (`main.tex` L399). -/
theorem hasDerivAt_subcritWeight {N : ℕ} {p R Rbar t : ℝ} (ht : t < subcritB N p R Rbar) :
    HasDerivAt (subcritWeight N p R Rbar)
      (((p - 1) / ((N : ℝ) - p)) ^ p * (subcritA N p R Rbar) ^ ((p - 1) * p / ((N : ℝ) - p)) *
        (p * ((N : ℝ) - 1) / ((N : ℝ) - p)) *
        (subcritB N p R Rbar - t) ^ (-(p * ((N : ℝ) - 1) / ((N : ℝ) - p)) - 1)) t := by
  set C : ℝ := ((p - 1) / ((N : ℝ) - p)) ^ p *
    (subcritA N p R Rbar) ^ ((p - 1) * p / ((N : ℝ) - p))
  set γ : ℝ := p * ((N : ℝ) - 1) / ((N : ℝ) - p)
  have hBt : 0 < subcritB N p R Rbar - t := sub_pos.mpr ht
  have hpow : HasDerivAt (fun s : ℝ ↦ (subcritB N p R Rbar - s) ^ (-γ))
      ((-γ) * (subcritB N p R Rbar - t) ^ (-γ - 1) * (-1)) t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_rpow_const (Or.inl hBt.ne')).comp t
        ((hasDerivAt_id' t).const_sub (subcritB N p R Rbar))
  have hev : EqOn (subcritWeight N p R Rbar)
      (fun s : ℝ ↦ C * (subcritB N p R Rbar - s) ^ (-γ)) (Iio (subcritB N p R Rbar)) := by
    intro s hs; dsimp only [C, γ]
    rw [subcritWeight_def, rpow_neg (sub_pos.mpr hs).le, div_eq_mul_inv]
  refine ((hpow.const_mul C).congr_of_eventuallyEq
    (by filter_upwards [Iio_mem_nhds ht] with s hs; exact hev hs)).congr_deriv ?_
  ring

/-- Positivity of `subcritWeight` on `[0, 1]`. -/
theorem subcritWeight_pos {N : ℕ} {p R Rbar t : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (ht : t ∈ Icc 0 1) :
    0 < subcritWeight N p R Rbar t := by
  rw [subcritWeight_def]
  exact div_pos
    (mul_pos (rpow_pos_of_pos (subcrit_inv_exp_pos hp hpN) _)
      (rpow_pos_of_pos (subcritA_pos hp hpN hR hRR) _))
    (rpow_pos_of_pos (subcritB_sub_pos_of_mem_Icc hp hpN hR hRR ht) _)

/-- Strict monotonicity of `subcritWeight` on `[0, 1]` (`main.tex` L401). -/
theorem strictMonoOn_subcritWeight {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    StrictMonoOn (subcritWeight N p R Rbar) (Icc 0 1) := by
  have hB := one_lt_subcritB hp hpN hR hRR
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hmono : StrictMonoOn (subcritWeight N p R Rbar) (Iio (subcritB N p R Rbar)) := by
    refine strictMonoOn_of_deriv_pos (convex_Iio _)
      (fun t ht ↦ (hasDerivAt_subcritWeight ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Iio] at ht; rw [(hasDerivAt_subcritWeight ht).deriv]
    exact mul_pos (mul_pos (mul_pos (rpow_pos_of_pos (subcrit_inv_exp_pos hp hpN) _)
      (rpow_pos_of_pos (subcritA_pos hp hpN hR hRR) _))
      (div_pos (mul_pos (zero_lt_one.trans hp) hN1) (sub_pos.mpr hpN)))
      (rpow_pos_of_pos (sub_pos.mpr ht) _)
  exact hmono.mono (fun t ht ↦ ht.2.trans_lt hB)

/-- $C^1([0, 1])$ regularity of `subcritWeight` (`main.tex` L169). -/
theorem contDiffOn_one_subcritWeight {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    ContDiffOn ℝ 1 (subcritWeight N p R Rbar) (Icc 0 1) := by
  set C : ℝ := ((p - 1) / ((N : ℝ) - p)) ^ p *
    (subcritA N p R Rbar) ^ ((p - 1) * p / ((N : ℝ) - p))
  set γ : ℝ := p * ((N : ℝ) - 1) / ((N : ℝ) - p)
  have hpow : ContDiffOn ℝ 1 (fun s : ℝ ↦ (subcritB N p R Rbar - s) ^ (-γ)) (Icc 0 1) :=
    (contDiffOn_const.sub contDiffOn_id).rpow contDiffOn_const fun s hs ↦
      (subcritB_sub_pos_of_mem_Icc hp hpN hR hRR hs).ne'
  refine ((contDiffOn_const (c := C)).mul hpow).congr fun s hs ↦ ?_
  dsimp only [C, γ]
  rw [subcritWeight_def, rpow_neg (subcritB_sub_pos_of_mem_Icc hp hpN hR hRR hs).le, div_eq_mul_inv]

/-- Endpoint bounds `0 < q(0) ≤ q(t) ≤ q(1)` on `[0, 1]` for `subcritWeight` (`main.tex` L403). -/
theorem subcritWeight_zero_le_le_one {N : ℕ} {p R Rbar t : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (ht : t ∈ Icc 0 1) :
    0 < subcritWeight N p R Rbar 0 ∧
      subcritWeight N p R Rbar 0 ≤ subcritWeight N p R Rbar t ∧
      subcritWeight N p R Rbar t ≤ subcritWeight N p R Rbar 1 := by
  have hmono := (strictMonoOn_subcritWeight hp hpN hR hRR).monotoneOn
  exact ⟨subcritWeight_pos hp hpN hR hRR ⟨le_rfl, zero_le_one⟩,
    hmono ⟨le_rfl, zero_le_one⟩ ht ht.1, hmono ht ⟨zero_le_one, le_rfl⟩ ht.2⟩

/-- Explicit `q(0)` when `p = 2` and `3 ≤ N` (`main.tex` L414). -/
theorem subcritWeight_two_zero {N : ℕ} (hN : 3 ≤ N) {R Rbar : ℝ} (hR : 0 < R) (hRR : R < Rbar) :
    subcritWeight N 2 R Rbar 0 =
      1 / ((N : ℝ) - 2) ^ 2 * R ^ 2 *
        ((Rbar ^ (N - 2) - R ^ (N - 2)) / Rbar ^ (N - 2)) ^ 2 := by
  have hpN : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  have hN2 : (N : ℝ) - 2 ≠ 0 := (sub_pos.mpr hpN).ne'
  have hexp : ((N : ℝ) - 2) / (2 - 1) = ((N - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]; ring
  have hB_pos : 0 < subcritB N 2 R Rbar := zero_lt_one.trans (one_lt_subcritB one_lt_two hpN hR hRR)
  have hA : subcritA N 2 R Rbar = R ^ (N - 2) * subcritB N 2 R Rbar := by
    have hAB := subcritA_div_subcritB one_lt_two hpN hR hRR
    rw [hexp, rpow_natCast] at hAB
    rw [← hAB, div_mul_cancel₀ _ hB_pos.ne']
  have hApow : (subcritA N 2 R Rbar) ^ ((2 - 1) * 2 / ((N : ℝ) - 2)) =
      R ^ 2 * (subcritB N 2 R Rbar) ^ ((2 - 1) * 2 / ((N : ℝ) - 2)) := by
    have h2 : ((N - 2 : ℕ) : ℝ) * ((2 - 1) * 2 / ((N : ℝ) - 2)) = (2 : ℕ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]; field_simp [hN2]; norm_num
    rw [hA, mul_rpow (pow_nonneg hR.le _) hB_pos.le, ← rpow_natCast R (N - 2), ← rpow_mul hR.le,
      h2, rpow_natCast]
  have hB_pow :
      (subcritB N 2 R Rbar) ^ ((2 - 1) * 2 / ((N : ℝ) - 2)) /
        (subcritB N 2 R Rbar) ^ (2 * ((N : ℝ) - 1) / ((N : ℝ) - 2)) =
      (subcritB N 2 R Rbar) ^ ((-2 : ℤ) : ℝ) := by
    rw [← rpow_sub hB_pos]; congr 1; push_cast; field_simp [hN2]; ring
  have hB_val : subcritB N 2 R Rbar = Rbar ^ (N - 2) / (Rbar ^ (N - 2) - R ^ (N - 2)) := by
    rw [subcritB_def, hexp, rpow_natCast, rpow_natCast]
  rw [subcritWeight_def, sub_zero, hApow, ← mul_assoc, mul_div_assoc, hB_pow, rpow_intCast,
    zpow_neg, hB_val]
  simp only [rpow_ofNat, div_pow, zpow_ofNat, inv_div]; ring

/-- Explicit `q(1)` when `p = 2` and `3 ≤ N` (`main.tex` L418). -/
theorem subcritWeight_two_one {N : ℕ} (hN : 3 ≤ N) {R Rbar : ℝ} (hR : 0 < R) (hRR : R < Rbar) :
    subcritWeight N 2 R Rbar 1 =
      1 / ((N : ℝ) - 2) ^ 2 * Rbar ^ 2 *
        ((Rbar ^ (N - 2) - R ^ (N - 2)) / R ^ (N - 2)) ^ 2 := by
  have hpN : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  have hN2 : (N : ℝ) - 2 ≠ 0 := (sub_pos.mpr hpN).ne'
  have hexp : ((N : ℝ) - 2) / (2 - 1) = ((N - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]; ring
  have hB1_pos : 0 < subcritB N 2 R Rbar - 1 := sub_pos.mpr (one_lt_subcritB one_lt_two hpN hR hRR)
  have hA : subcritA N 2 R Rbar = Rbar ^ (N - 2) * (subcritB N 2 R Rbar - 1) := by
    have hAB1 := subcritA_div_subcritB_sub_one one_lt_two hpN hR hRR
    rw [hexp, rpow_natCast] at hAB1
    rw [← hAB1, div_mul_cancel₀ _ hB1_pos.ne']
  have hApow : (subcritA N 2 R Rbar) ^ ((2 - 1) * 2 / ((N : ℝ) - 2)) =
      Rbar ^ 2 * (subcritB N 2 R Rbar - 1) ^ ((2 - 1) * 2 / ((N : ℝ) - 2)) := by
    have h2 : ((N - 2 : ℕ) : ℝ) * ((2 - 1) * 2 / ((N : ℝ) - 2)) = (2 : ℕ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]; field_simp [hN2]; norm_num
    rw [hA, mul_rpow (pow_nonneg (hR.trans hRR).le _) hB1_pos.le, ← rpow_natCast Rbar (N - 2),
      ← rpow_mul (hR.trans hRR).le, h2, rpow_natCast]
  have hB1_pow :
      (subcritB N 2 R Rbar - 1) ^ ((2 - 1) * 2 / ((N : ℝ) - 2)) /
        (subcritB N 2 R Rbar - 1) ^ (2 * ((N : ℝ) - 1) / ((N : ℝ) - 2)) =
      (subcritB N 2 R Rbar - 1) ^ ((-2 : ℤ) : ℝ) := by
    rw [← rpow_sub hB1_pos]; congr 1; push_cast; field_simp [hN2]; ring
  have hB1_val : subcritB N 2 R Rbar - 1 = R ^ (N - 2) / (Rbar ^ (N - 2) - R ^ (N - 2)) := by
    rw [subcritB_sub_one_eq one_lt_two hpN hR hRR, hexp, rpow_natCast, rpow_natCast]
  rw [subcritWeight_def, hApow, ← mul_assoc, mul_div_assoc, hB1_pow, rpow_intCast,
    zpow_neg, hB1_val]
  simp only [rpow_ofNat, div_pow, zpow_ofNat, inv_div]; ring

/-- Explicit weight for `p = r + 1` and `N = 2 * r + 1` (`1 ≤ r`) (`main.tex` L504). -/
theorem subcritWeight_odd_dim {r : ℕ} (hr : 1 ≤ r) {R Rbar t : ℝ} :
    subcritWeight (2 * r + 1) ((r : ℝ) + 1) R Rbar t =
      (R * Rbar / (Rbar - R)) ^ (r + 1) / (Rbar / (Rbar - R) - t) ^ (2 * (r + 1)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hNp : ((2 * r + 1 : ℕ) : ℝ) - ((r : ℝ) + 1) = (r : ℝ) := by push_cast; ring
  have hp1 : ((r : ℝ) + 1) - 1 = (r : ℝ) := by ring
  have hexp1 : (((2 * r + 1 : ℕ) : ℝ) - ((r : ℝ) + 1)) / (((r : ℝ) + 1) - 1) = 1 := by
    rw [hNp, hp1, div_self hr_pos.ne']
  have hexp2 : (((r : ℝ) + 1) - 1) / (((2 * r + 1 : ℕ) : ℝ) - ((r : ℝ) + 1)) = 1 := by
    rw [hNp, hp1, div_self hr_pos.ne']
  have hexp3 : (((r : ℝ) + 1) - 1) * ((r : ℝ) + 1) / (((2 * r + 1 : ℕ) : ℝ) - ((r : ℝ) + 1)) =
      ((r + 1 : ℕ) : ℝ) := by
    rw [hNp, hp1]; push_cast; field_simp [hr_pos.ne']
  have hexp4 : ((r : ℝ) + 1) * (((2 * r + 1 : ℕ) : ℝ) - 1) /
      (((2 * r + 1 : ℕ) : ℝ) - ((r : ℝ) + 1)) = ((2 * (r + 1) : ℕ) : ℝ) := by
    rw [hNp]; push_cast; field_simp [hr_pos.ne']; ring
  have hA : subcritA (2 * r + 1) ((r : ℝ) + 1) R Rbar = R * Rbar / (Rbar - R) := by
    rw [subcritA_def, hexp1, rpow_one, rpow_one, rpow_one]
  have hB : subcritB (2 * r + 1) ((r : ℝ) + 1) R Rbar = Rbar / (Rbar - R) := by
    rw [subcritB_def, hexp1, rpow_one, rpow_one]
  rw [subcritWeight_def, hexp2, one_rpow, one_mul, hexp3, hexp4, hA, hB, rpow_natCast, rpow_natCast]

/-- Explicit endpoint `q(0) = (R / (R + 1)) ^ (r + 1)` when `p = r + 1`, `N = 2 * r + 1`, and
`Rbar = R + 1` (`main.tex` L512). -/
theorem subcritWeight_odd_dim_unit_gap_zero {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hR : 0 < R) :
    subcritWeight (2 * r + 1) ((r : ℝ) + 1) R (R + 1) 0 = (R / (R + 1)) ^ (r + 1) := by
  have hR1 : R + 1 ≠ 0 := by linarith
  have hpow2 : (R + 1) ^ (2 * (r + 1)) = (R + 1) ^ (r + 1) * (R + 1) ^ (r + 1) := by
    rw [show 2 * (r + 1) = (r + 1) + (r + 1) by ring, pow_add]
  rw [subcritWeight_odd_dim hr, sub_zero, add_sub_cancel_left, div_one, div_one,
    mul_pow, div_pow, hpow2]
  field_simp [hR1]

/-- Explicit endpoint `q(1) = ((R + 1) / R) ^ (r + 1)` when `p = r + 1`, `N = 2 * r + 1`, and
`Rbar = R + 1` (`main.tex` L516). -/
theorem subcritWeight_odd_dim_unit_gap_one {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hR : 0 < R) :
    subcritWeight (2 * r + 1) ((r : ℝ) + 1) R (R + 1) 1 = ((R + 1) / R) ^ (r + 1) := by
  have hpow2 : R ^ (2 * (r + 1)) = R ^ (r + 1) * R ^ (r + 1) := by
    rw [show 2 * (r + 1) = (r + 1) + (r + 1) by ring, pow_add]
  rw [subcritWeight_odd_dim hr, add_sub_cancel_left, div_one, div_one, add_sub_cancel_right,
    mul_pow, div_pow, hpow2]
  field_simp [hR.ne']

end Subcritical

/-! ### Section 3: Critical ($p = N$) Coordinate Maps and Weight Properties -/

section Critical

private lemma log_ratio_pos {R Rbar : ℝ} (hR : 0 < R) (hRR : R < Rbar) :
    0 < Real.log (Rbar / R) :=
  Real.log_pos ((one_lt_div hR).mpr hRR)

/-- Endpoint `critT R Rbar R = 0`. -/
theorem critT_left {R Rbar : ℝ} (hR : 0 < R) : critT R Rbar R = 0 := by
  rw [critT_def, div_self hR.ne', Real.log_one, zero_div]

/-- Endpoint `critT R Rbar Rbar = 1`. -/
theorem critT_right {R Rbar : ℝ} (hR : 0 < R) (hRR : R < Rbar) : critT R Rbar Rbar = 1 := by
  rw [critT_def, div_self (log_ratio_pos hR hRR).ne']

/-- Endpoint `critR R Rbar 0 = R`. -/
theorem critR_zero (R Rbar : ℝ) : critR R Rbar 0 = R := by
  rw [critR_def, rpow_zero, mul_one]

/-- Endpoint `critR R Rbar 1 = Rbar`. -/
theorem critR_one {R Rbar : ℝ} (hR : 0 < R) : critR R Rbar 1 = Rbar := by
  rw [critR_def, rpow_one, mul_div_cancel₀ _ hR.ne']

/-- Left inverse `critR R Rbar (critT R Rbar r) = r` for `0 < R < Rbar` and `0 < r`. -/
theorem critR_critT {R Rbar r : ℝ} (hR : 0 < R) (hRR : R < Rbar) (hr : 0 < r) :
    critR R Rbar (critT R Rbar r) = r := by
  have hratio : 0 < Rbar / R := div_pos (hR.trans hRR) hR
  rw [critR_def, critT_def, rpow_def_of_pos hratio,
    mul_div_cancel₀ _ (log_ratio_pos hR hRR).ne', Real.exp_log (div_pos hr hR),
    mul_div_cancel₀ _ hR.ne']

/-- Right inverse `critT R Rbar (critR R Rbar t) = t` for `0 < R < Rbar`. -/
theorem critT_critR {R Rbar t : ℝ} (hR : 0 < R) (hRR : R < Rbar) :
    critT R Rbar (critR R Rbar t) = t := by
  have hratio : 0 < Rbar / R := div_pos (hR.trans hRR) hR
  rw [critT_def, critR_def, mul_div_cancel_left₀ _ hR.ne',
    Real.log_rpow hratio, mul_div_cancel_right₀ _ (log_ratio_pos hR hRR).ne']

/-- Derivative of `critT` at `r > 0`. -/
theorem hasDerivAt_critT {R Rbar r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (critT R Rbar) (1 / (r * Real.log (Rbar / R))) r := by
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s / R)) ((r / R)⁻¹ * (1 / R)) r := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_log (div_pos hr hR).ne').comp r ((hasDerivAt_id' r).div_const R)
  refine (hlog.div_const (Real.log (Rbar / R))).congr_deriv ?_
  field_simp [hR.ne', hr.ne']

/-- Derivative of `critR` at `t : ℝ`. -/
theorem hasDerivAt_critR {R Rbar : ℝ} (hR : 0 < R) (hRR : R < Rbar) (t : ℝ) :
    HasDerivAt (critR R Rbar) (R * (Rbar / R) ^ t * Real.log (Rbar / R)) t := by
  have hratio : 0 < Rbar / R := div_pos (hR.trans hRR) hR
  refine (((hasDerivAt_id' t).const_rpow hratio).const_mul R).congr_deriv ?_
  ring

/-- `critT` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_critT {R Rbar : ℝ} (hR : 0 < R) (hRR : R < Rbar) :
    StrictMonoOn (critT R Rbar) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun r hr ↦ (hasDerivAt_critT hR hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ ?_)
  rw [interior_Ioi] at hr; rw [(hasDerivAt_critT hR hr).deriv]
  exact one_div_pos.mpr (mul_pos hr (log_ratio_pos hR hRR))

/-- `critR` is strictly increasing on `ℝ`. -/
theorem strictMono_critR {R Rbar : ℝ} (hR : 0 < R) (hRR : R < Rbar) :
    StrictMono (critR R Rbar) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(hasDerivAt_critR hR hRR t).deriv]
  exact mul_pos (mul_pos hR (rpow_pos_of_pos (div_pos (hR.trans hRR) hR) _))
    (log_ratio_pos hR hRR)

/-- `critT` is a bijection from `[R, Rbar]` onto `[0, 1]`. -/
theorem bijOn_critT_Icc {R Rbar : ℝ} (hR : 0 < R) (hRR : R < Rbar) :
    BijOn (critT R Rbar) (Icc R Rbar) (Icc 0 1) := by
  have hmono := (strictMonoOn_critT hR hRR).mono (fun r hr ↦ hR.trans_le hr.1 : Icc R Rbar ⊆ Ioi 0)
  have hRmono := (strictMono_critR hR hRR).monotone
  refine ⟨fun r hr ↦ ⟨?_, ?_⟩, hmono.injOn, fun t ht ↦ ?_⟩
  · rw [← critT_left hR]; exact hmono.monotoneOn ⟨le_rfl, hRR.le⟩ hr hr.1
  · rw [← critT_right hR hRR]; exact hmono.monotoneOn hr ⟨hRR.le, le_rfl⟩ hr.2
  · refine ⟨critR R Rbar t, ⟨?_, ?_⟩, critT_critR hR hRR⟩
    · calc R = critR R Rbar 0 := (critR_zero R Rbar).symm
        _ ≤ critR R Rbar t := hRmono ht.1
    · calc critR R Rbar t ≤ critR R Rbar 1 := hRmono ht.2
        _ = Rbar := critR_one hR

/-- `critT` is a bijection from `(R, Rbar)` onto `(0, 1)`. -/
theorem bijOn_critT_Ioo {R Rbar : ℝ} (hR : 0 < R) (hRR : R < Rbar) :
    BijOn (critT R Rbar) (Ioo R Rbar) (Ioo 0 1) := by
  have hmono := (strictMonoOn_critT hR hRR).mono (fun r hr ↦ hR.trans hr.1 : Ioo R Rbar ⊆ Ioi 0)
  have hRmono := strictMono_critR hR hRR
  refine ⟨fun r hr ↦ ⟨?_, ?_⟩, hmono.injOn, fun t ht ↦ ?_⟩
  · rw [← critT_left hR]; exact (strictMonoOn_critT hR hRR) hR (hR.trans hr.1) hr.1
  · rw [← critT_right hR hRR]
    exact (strictMonoOn_critT hR hRR) (hR.trans hr.1) (hR.trans hRR) hr.2
  · refine ⟨critR R Rbar t, ⟨?_, ?_⟩, critT_critR hR hRR⟩
    · calc R = critR R Rbar 0 := (critR_zero R Rbar).symm
        _ < critR R Rbar t := hRmono ht.1
    · calc critR R Rbar t < critR R Rbar 1 := hRmono ht.2
        _ = Rbar := critR_one hR

/-- Derivative of `critWeight` at `t : ℝ` (`main.tex` L330). -/
theorem hasDerivAt_critWeight {p R Rbar : ℝ} (hR : 0 < R) (hRR : R < Rbar) (t : ℝ) :
    HasDerivAt (critWeight p R Rbar)
      (p * (R * (Rbar / R) ^ t * Real.log (Rbar / R)) ^ (p - 1) *
        (R * (Rbar / R) ^ t * (Real.log (Rbar / R)) ^ 2)) t := by
  have hbase_pos : 0 < R * (Rbar / R) ^ t * Real.log (Rbar / R) :=
    mul_pos (mul_pos hR (rpow_pos_of_pos (div_pos (hR.trans hRR) hR) _)) (log_ratio_pos hR hRR)
  have hbase : HasDerivAt (fun s : ℝ ↦ R * (Rbar / R) ^ s * Real.log (Rbar / R))
      (R * (Rbar / R) ^ t * (Real.log (Rbar / R)) ^ 2) t :=
    ((hasDerivAt_critR hR hRR t).mul_const (Real.log (Rbar / R))).congr_deriv (by ring)
  have hcomp : HasDerivAt (fun s : ℝ ↦ (R * (Rbar / R) ^ s * Real.log (Rbar / R)) ^ p)
      (p * (R * (Rbar / R) ^ t * Real.log (Rbar / R)) ^ (p - 1) *
        (R * (Rbar / R) ^ t * (Real.log (Rbar / R)) ^ 2)) t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_rpow_const (Or.inl hbase_pos.ne')).comp t hbase
  exact (hcomp.congr_of_eventuallyEq
    (by filter_upwards with s; exact (critWeight_def p R Rbar s).symm)).congr_deriv (by ring)

/-- Positivity of `critWeight` at `t : ℝ`. -/
theorem critWeight_pos {p R Rbar : ℝ} (hR : 0 < R) (hRR : R < Rbar) (t : ℝ) :
    0 < critWeight p R Rbar t := by
  rw [critWeight_def]
  exact rpow_pos_of_pos
    (mul_pos (mul_pos hR (rpow_pos_of_pos (div_pos (hR.trans hRR) hR) _)) (log_ratio_pos hR hRR)) _

/-- Strict monotonicity of `critWeight` on `ℝ` (`main.tex` L332). -/
theorem strictMono_critWeight {p R Rbar : ℝ} (hp : 1 < p) (hR : 0 < R) (hRR : R < Rbar) :
    StrictMono (critWeight p R Rbar) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(hasDerivAt_critWeight hR hRR t).deriv]
  have hbase_pos : 0 < R * (Rbar / R) ^ t * Real.log (Rbar / R) :=
    mul_pos (mul_pos hR (rpow_pos_of_pos (div_pos (hR.trans hRR) hR) _)) (log_ratio_pos hR hRR)
  exact mul_pos (mul_pos (zero_lt_one.trans hp) (rpow_pos_of_pos hbase_pos _))
    (mul_pos (mul_pos hR (rpow_pos_of_pos (div_pos (hR.trans hRR) hR) _))
      (sq_pos_of_pos (log_ratio_pos hR hRR)))

/-- $C^1([0, 1])$ regularity of `critWeight` (`main.tex` L169). -/
theorem contDiffOn_one_critWeight {p R Rbar : ℝ} (hR : 0 < R) (hRR : R < Rbar) :
    ContDiffOn ℝ 1 (critWeight p R Rbar) (Icc 0 1) := by
  have hratio : 0 < Rbar / R := div_pos (hR.trans hRR) hR
  have hpow : ContDiffOn ℝ 1 (fun s : ℝ ↦ (Rbar / R) ^ s) (Icc 0 1) :=
    contDiffOn_const.rpow contDiffOn_id fun _ _ ↦ hratio.ne'
  have hbase : ContDiffOn ℝ 1 (fun s : ℝ ↦ R * (Rbar / R) ^ s * Real.log (Rbar / R)) (Icc 0 1) :=
    (contDiffOn_const.mul hpow).mul contDiffOn_const
  exact hbase.rpow contDiffOn_const fun s _ ↦
    (mul_pos (mul_pos hR (rpow_pos_of_pos hratio _)) (log_ratio_pos hR hRR)).ne'

/-- Endpoint bounds `(R ln(Rbar/R))^p ≤ q(t) ≤ (Rbar ln(Rbar/R))^p` on `[0, 1]`
(`main.tex` L334–338). -/
theorem critWeight_zero_le_le_one {p R Rbar t : ℝ} (hp : 1 < p) (hR : 0 < R) (hRR : R < Rbar)
    (ht : t ∈ Icc 0 1) :
    0 < critWeight p R Rbar 0 ∧
      (R * Real.log (Rbar / R)) ^ p ≤ critWeight p R Rbar t ∧
      critWeight p R Rbar t ≤ (Rbar * Real.log (Rbar / R)) ^ p := by
  have hmono := (strictMono_critWeight hp hR hRR).monotone
  have hq0 : critWeight p R Rbar 0 = (R * Real.log (Rbar / R)) ^ p := by
    rw [critWeight_def, rpow_zero, mul_one]
  have hq1 : critWeight p R Rbar 1 = (Rbar * Real.log (Rbar / R)) ^ p := by
    rw [critWeight_def, rpow_one, mul_div_cancel₀ _ hR.ne']
  exact ⟨critWeight_pos hR hRR 0, hq0 ▸ hmono ht.1, hq1 ▸ hmono ht.2⟩

end Critical

/-! ### Section 4: Unified Weight Regularity, Positivity, Monotonicity, and Bounds -/

section UnifiedWeight

/-- $C^1([0, 1])$ regularity of `annularWeight` for $1 < p \le N$ (`main.tex` L169). -/
theorem contDiffOn_one_annularWeight {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    ContDiffOn ℝ 1 (annularWeight N p R Rbar) (Icc 0 1) := by
  rcases eq_or_lt_of_le hpN with rfl | hlt
  · exact (contDiffOn_one_critWeight hR hRR).congr
      fun t _ ↦ annularWeight_of_eq (N := N) (p := (N : ℝ)) rfl R Rbar t
  · exact (contDiffOn_one_subcritWeight hp hlt hR hRR).congr
      fun t _ ↦ annularWeight_of_lt (N := N) hlt R Rbar t

/-- Continuity of `annularWeight` on $[0, 1]$. -/
theorem continuousOn_annularWeight {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    ContinuousOn (annularWeight N p R Rbar) (Icc 0 1) :=
  (contDiffOn_one_annularWeight hp hpN hR hRR).continuousOn

/-- Strict positivity of `annularWeight` on $[0, 1]$ (`main.tex` L169). -/
theorem annularWeight_pos {N : ℕ} {p R Rbar t : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (ht : t ∈ Icc 0 1) :
    0 < annularWeight N p R Rbar t := by
  rcases eq_or_lt_of_le hpN with rfl | hlt
  · rw [annularWeight_of_eq rfl]; exact critWeight_pos hR hRR t
  · rw [annularWeight_of_lt hlt]; exact subcritWeight_pos hp hlt hR hRR ht

/-- Strict monotonicity of `annularWeight` on $[0, 1]$. -/
theorem strictMonoOn_annularWeight {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    StrictMonoOn (annularWeight N p R Rbar) (Icc 0 1) := by
  rcases eq_or_lt_of_le hpN with rfl | hlt
  · exact ((strictMono_critWeight hp hR hRR).strictMonoOn (Icc 0 1)).congr
      fun t _ ↦ (annularWeight_of_eq (N := N) (p := (N : ℝ)) rfl R Rbar t).symm
  · exact (strictMonoOn_subcritWeight hp hlt hR hRR).congr
      fun t _ ↦ (annularWeight_of_lt (N := N) hlt R Rbar t).symm

/-- Endpoint bounds `0 < q(0) ≤ q(t) ≤ q(1)` on $[0, 1]$ for `annularWeight`. -/
theorem annularWeight_bounds_on_Icc {N : ℕ} {p R Rbar t : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (ht : t ∈ Icc 0 1) :
    0 < annularWeight N p R Rbar 0 ∧
      annularWeight N p R Rbar 0 ≤ annularWeight N p R Rbar t ∧
      annularWeight N p R Rbar t ≤ annularWeight N p R Rbar 1 := by
  have hmono := (strictMonoOn_annularWeight hp hpN hR hRR).monotoneOn
  exact ⟨annularWeight_pos hp hpN hR hRR ⟨le_rfl, zero_le_one⟩,
    hmono ⟨le_rfl, zero_le_one⟩ ht ht.1, hmono ht ⟨zero_le_one, le_rfl⟩ ht.2⟩

end UnifiedWeight

/-! ### Section 5: Bidirectional Equivalence Eq. (1.3) $\leftrightarrow$ Eq. (1.4) -/

section ODEEquivalence

private lemma isHalfLinearWeightSolOn_congr {p lam a b : ℝ} {P q u₁ u₂ : ℝ → ℝ}
    (heq : EqOn u₁ u₂ (Icc a b)) (hu : IsHalfLinearWeightSolOn p lam P q (Icc a b) u₁) :
    IsHalfLinearWeightSolOn p lam P q (Icc a b) u₂ := by
  rw [isHalfLinearWeightSolOn_iff] at hu ⊢
  refine ⟨hu.1.congr heq.symm, fun t ht ↦ ?_⟩
  have hdeq : EqOn (fun s ↦ P s * signedPower p (derivWithin u₂ (Icc a b) s))
      (fun s ↦ P s * signedPower p (derivWithin u₁ (Icc a b) s)) (Icc a b) := by
    intro s hs; dsimp only; rw [derivWithin_congr heq.symm (heq.symm hs)]
  exact ((hu.2 t ht).congr hdeq (hdeq ht)).congr_deriv (by rw [heq ht])

private lemma ncard_zeros_comp_eq_of_bijOn {a b c d : ℝ} {ρ u : ℝ → ℝ}
    (hbij : BijOn ρ (Ioo c d) (Ioo a b)) :
    ({t ∈ Ioo c d | u (ρ t) = 0}).ncard = ({r ∈ Ioo a b | u r = 0}).ncard := by
  have hbij' : BijOn ρ {t ∈ Ioo c d | u (ρ t) = 0} {r ∈ Ioo a b | u r = 0} := by
    refine ⟨fun t ht ↦ ⟨hbij.1 ht.1, ht.2⟩, hbij.2.1.mono fun _ ht ↦ ht.1, ?_⟩
    rintro r ⟨hr_mem, hr_zero⟩
    obtain ⟨t, ht_mem, rfl⟩ := hbij.2.2 hr_mem
    exact ⟨t, ⟨ht_mem, hr_zero⟩, rfl⟩
  rw [← hbij'.image_eq, hbij'.injOn.ncard_image]

private lemma radial_to_unit_interior {N : ℕ} {p lam R Rbar c : ℝ} (hp : 1 < p)
    {ρ ρ' q u : ℝ → ℝ}
    (hρ_map : MapsTo ρ (Ioo 0 1) (Ioo R Rbar))
    (hρ_deriv : ∀ t ∈ Ioo 0 1, HasDerivAt ρ (ρ' t) t)
    (hρ'_pos : ∀ t ∈ Ioo 0 1, 0 < ρ' t)
    (hjac1 : ∀ t ∈ Ioo 0 1, (ρ' t) ^ (p - 1) = c * (ρ t) ^ (N - 1))
    (hjac2 : ∀ t ∈ Ioo 0 1, q t = c * (ρ t) ^ (N - 1) * ρ' t)
    (hu : IsHalfLinearWeightSol p lam (fun r : ℝ ↦ r ^ (N - 1)) (fun r : ℝ ↦ r ^ (N - 1))
      (Ioo R Rbar) u) :
    IsHalfLinearWeightSol p lam (fun _ : ℝ ↦ 1) q (Ioo 0 1) (fun t ↦ u (ρ t)) := by
  rw [isHalfLinearWeightSol_iff] at hu ⊢
  intro t ht
  have hv_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt (fun x ↦ u (ρ x)) (deriv u (ρ s) * ρ' s) s := by
    intro s hs
    simpa only [Function.comp_def] using (hu (ρ s) (hρ_map hs)).1.comp s (hρ_deriv s hs)
  have hflux_eq : EqOn (fun s ↦ (1 : ℝ) * signedPower p (deriv (fun x ↦ u (ρ x)) s))
      (fun s ↦ c * ((ρ s) ^ (N - 1) * signedPower p (deriv u (ρ s)))) (Ioo 0 1) := by
    intro s hs; dsimp only
    rw [one_mul, (hv_deriv s hs).deriv, signedPower_mul,
      signedPower_of_nonneg hp (hρ'_pos s hs).le, hjac1 s hs]; ring
  have hF_comp : HasDerivAt (fun s ↦ c * ((ρ s) ^ (N - 1) * signedPower p (deriv u (ρ s))))
      (c * ((-lam * (ρ t) ^ (N - 1) * signedPower p (u (ρ t))) * ρ' t)) t := by
    simpa only [Function.comp_def] using
      ((hu (ρ t) (hρ_map ht)).2.comp t (hρ_deriv t ht)).const_mul c
  refine ⟨(hv_deriv t ht).differentiableAt.hasDerivAt, (hF_comp.congr_of_eventuallyEq
    (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hflux_eq hs)).congr_deriv ?_⟩
  rw [hjac2 t ht]; ring

private lemma unit_to_radial_interior {N : ℕ} {p lam R Rbar c : ℝ} (hp : 1 < p) (hR : 0 < R)
    (hc : 0 < c) {ρ ρ' τ τ' q v : ℝ → ℝ}
    (hτ_map : MapsTo τ (Ioo R Rbar) (Ioo 0 1))
    (hρ_τ : ∀ r ∈ Ioo R Rbar, ρ (τ r) = r)
    (hτ_deriv : ∀ r ∈ Ioo R Rbar, HasDerivAt τ (τ' r) r)
    (hτ'_pos : ∀ r ∈ Ioo R Rbar, 0 < τ' r)
    (hτ'_inv : ∀ r ∈ Ioo R Rbar, τ' r = (ρ' (τ r))⁻¹)
    (hjac1 : ∀ t ∈ Ioo 0 1, (ρ' t) ^ (p - 1) = c * (ρ t) ^ (N - 1))
    (hjac2 : ∀ t ∈ Ioo 0 1, q t = c * (ρ t) ^ (N - 1) * ρ' t)
    (hv : IsHalfLinearWeightSol p lam (fun _ : ℝ ↦ 1) q (Ioo 0 1) v) :
    IsHalfLinearWeightSol p lam (fun r : ℝ ↦ r ^ (N - 1)) (fun r : ℝ ↦ r ^ (N - 1))
      (Ioo R Rbar) (fun r ↦ v (τ r)) := by
  rw [isHalfLinearWeightSol_iff] at hv ⊢
  intro r hr
  have ht : τ r ∈ Ioo 0 1 := hτ_map hr
  have hu_deriv : ∀ s ∈ Ioo R Rbar, HasDerivAt (fun x ↦ v (τ x)) (deriv v (τ s) * τ' s) s := by
    intro s hs
    simpa only [Function.comp_def] using (hv (τ s) (hτ_map hs)).1.comp s (hτ_deriv s hs)
  have hflux_eq : EqOn (fun s ↦ s ^ (N - 1) * signedPower p (deriv (fun x ↦ v (τ x)) s))
      (fun s ↦ c⁻¹ * ((1 : ℝ) * signedPower p (deriv v (τ s)))) (Ioo R Rbar) := by
    intro s hs
    have hs_ne : s ≠ 0 := (hR.trans hs.1).ne'
    have hρ's_ne : ρ' (τ s) ≠ 0 := by
      have hpos := hτ'_pos s hs; rw [hτ'_inv s hs, inv_pos] at hpos; exact hpos.ne'
    have h1 := hjac1 (τ s) (hτ_map hs); rw [hρ_τ s hs] at h1
    dsimp only
    rw [(hu_deriv s hs).deriv, signedPower_mul, signedPower_of_nonneg hp (hτ'_pos s hs).le,
      hτ'_inv s hs, inv_rpow (inv_pos.mp (hτ'_inv s hs ▸ hτ'_pos s hs)).le, h1, one_mul]
    field_simp [hc.ne', hρ's_ne, hs_ne]
  have hG_comp : HasDerivAt (fun s ↦ c⁻¹ * ((1 : ℝ) * signedPower p (deriv v (τ s))))
      (c⁻¹ * ((-lam * q (τ r) * signedPower p (v (τ r))) * τ' r)) r := by
    simpa only [Function.comp_def] using ((hv (τ r) ht).2.comp r (hτ_deriv r hr)).const_mul c⁻¹
  refine ⟨(hu_deriv r hr).differentiableAt.hasDerivAt, (hG_comp.congr_of_eventuallyEq
    (by filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs; exact hflux_eq hs)).congr_deriv ?_⟩
  have h2 := hjac2 (τ r) ht; rw [hρ_τ r hr] at h2
  have hr_ne : r ≠ 0 := (hR.trans hr.1).ne'
  have hρ'r_ne : ρ' (τ r) ≠ 0 := by
    have hpos := hτ'_pos r hr; rw [hτ'_inv r hr, inv_pos] at hpos; exact hpos.ne'
  rw [h2, hτ'_inv r hr]; field_simp [hc.ne', hρ'r_ne, hr_ne]

private lemma subcrit_jacobian_one {N : ℕ} {p R Rbar t : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (ht : t < subcritB N p R Rbar) :
    (((p - 1) / ((N : ℝ) - p)) * (subcritA N p R Rbar) ^ ((p - 1) / ((N : ℝ) - p)) *
      (subcritB N p R Rbar - t) ^ (-((p - 1) / ((N : ℝ) - p)) - 1)) ^ (p - 1) =
    (((p - 1) / ((N : ℝ) - p)) / subcritA N p R Rbar) ^ (p - 1) *
      (subcritR N p R Rbar t) ^ (N - 1) := by
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  have hA := subcritA_pos hp hpN hR hRR
  have hBt : 0 < subcritB N p R Rbar - t := sub_pos.mpr ht
  set β : ℝ := (p - 1) / ((N : ℝ) - p)
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hp) hNp
  have hN1 : 1 ≤ N := by exact_mod_cast (hp.trans hpN).le
  have hR_eq : subcritR N p R Rbar t =
      (subcritA N p R Rbar) ^ β * (subcritB N p R Rbar - t) ^ (-β) := by
    rw [subcritR_def, div_rpow hA.le hBt.le, rpow_neg hBt.le, div_eq_mul_inv]
  rw [mul_rpow (mul_nonneg hβ_pos.le (rpow_nonneg hA.le _)) (rpow_nonneg hBt.le _),
    mul_rpow hβ_pos.le (rpow_nonneg hA.le _), div_rpow hβ_pos.le hA.le, hR_eq,
    ← rpow_natCast (_ * _), mul_rpow (rpow_nonneg hA.le _) (rpow_nonneg hBt.le _),
    ← rpow_mul hA.le, ← rpow_mul hA.le, ← rpow_mul hBt.le, ← rpow_mul hBt.le,
    div_eq_mul_inv (β ^ (p - 1)),
    show β * (p - 1) = -(p - 1) + β * ((N - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hN1, Nat.cast_one]; dsimp only [β]; field_simp [hNp.ne']; ring,
    rpow_add hA, rpow_neg hA.le,
    show (-β - 1) * (p - 1) = -β * ((N - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hN1, Nat.cast_one]; dsimp only [β]; field_simp [hNp.ne']; ring]
  ring

private lemma subcrit_jacobian_two {N : ℕ} {p R Rbar t : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (ht : t < subcritB N p R Rbar) :
    subcritWeight N p R Rbar t =
      (((p - 1) / ((N : ℝ) - p)) / subcritA N p R Rbar) ^ (p - 1) *
        (subcritR N p R Rbar t) ^ (N - 1) *
        (((p - 1) / ((N : ℝ) - p)) * (subcritA N p R Rbar) ^ ((p - 1) / ((N : ℝ) - p)) *
          (subcritB N p R Rbar - t) ^ (-((p - 1) / ((N : ℝ) - p)) - 1)) := by
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  have hA := subcritA_pos hp hpN hR hRR
  have hBt : 0 < subcritB N p R Rbar - t := sub_pos.mpr ht
  set β : ℝ := (p - 1) / ((N : ℝ) - p)
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hp) hNp
  rw [← subcrit_jacobian_one hp hpN hR hRR ht,
    ← rpow_add_one (mul_pos (mul_pos hβ_pos (rpow_pos_of_pos hA _)) (rpow_pos_of_pos hBt _)).ne',
    sub_add_cancel,
    mul_rpow (mul_nonneg hβ_pos.le (rpow_nonneg hA.le _)) (rpow_nonneg hBt.le _),
    mul_rpow hβ_pos.le (rpow_nonneg hA.le _),
    ← rpow_mul hA.le, ← rpow_mul hBt.le,
    show β * p = (p - 1) * p / ((N : ℝ) - p) by dsimp only [β]; ring,
    show (-β - 1) * p = -(p * ((N : ℝ) - 1) / ((N : ℝ) - p)) by
      dsimp only [β]; field_simp [hNp.ne']; ring,
    subcritWeight_def, rpow_neg hBt.le, div_eq_mul_inv]

private lemma crit_jacobian_one {N : ℕ} {p R Rbar t : ℝ} (hp : 1 < p) (hpN : p = (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    (R * (Rbar / R) ^ t * Real.log (Rbar / R)) ^ (p - 1) =
      (Real.log (Rbar / R)) ^ (N - 1) * (critR R Rbar t) ^ (N - 1) := by
  have hN1 : 1 ≤ N := by exact_mod_cast (hpN ▸ hp : (1 : ℝ) < (N : ℝ)).le
  have hL := log_ratio_pos hR hRR
  rw [critR_def,
    mul_rpow (mul_nonneg hR.le (rpow_nonneg (div_pos (hR.trans hRR) hR).le _)) hL.le,
    hpN, ← rpow_natCast (Real.log (Rbar / R)), ← rpow_natCast (R * (Rbar / R) ^ t),
    Nat.cast_sub hN1, Nat.cast_one]
  ring

private lemma crit_jacobian_two {N : ℕ} {p R Rbar t : ℝ} (hp : 1 < p) (hpN : p = (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) :
    critWeight p R Rbar t =
      (Real.log (Rbar / R)) ^ (N - 1) * (critR R Rbar t) ^ (N - 1) *
        (R * (Rbar / R) ^ t * Real.log (Rbar / R)) := by
  have hbase_pos : 0 < R * (Rbar / R) ^ t * Real.log (Rbar / R) :=
    mul_pos (mul_pos hR (rpow_pos_of_pos (div_pos (hR.trans hRR) hR) _)) (log_ratio_pos hR hRR)
  rw [← crit_jacobian_one hp hpN hR hRR, ← rpow_add_one hbase_pos.ne', sub_add_cancel,
    critWeight_def]

/-- Forward equivalence Eq. (1.3) → Eq. (1.4) in the subcritical case $1 < p < N$. -/
theorem subcrit_radial_to_unit_dirichlet {N : ℕ} {p lam R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (k : ℕ) {u : ℝ → ℝ}
    (hu : IsHalfLinearWeightSolOn p lam (fun r : ℝ ↦ r ^ (N - 1)) (fun r : ℝ ↦ r ^ (N - 1))
      (Icc R Rbar) u)
    (huR : u R = 0) (huRbar : u Rbar = 0) (hne : ∃ r ∈ Icc R Rbar, u r ≠ 0)
    (hzeros : ({r ∈ Ioo R Rbar | u r = 0}).ncard = k - 1) :
    let v : ℝ → ℝ := fun t ↦ u (subcritR N p R Rbar t)
    IsHalfLinearWeightSolOn p lam (fun _ : ℝ ↦ 1) (subcritWeight N p R Rbar) (Icc 0 1) v ∧
      v 0 = 0 ∧ v 1 = 0 ∧ (∃ t ∈ Icc 0 1, v t ≠ 0) ∧
      ({t ∈ Ioo 0 1 | v t = 0}).ncard = k - 1 := by
  intro v
  have hB := one_lt_subcritB hp hpN hR hRR
  have hbij_Icc := bijOn_subcritT_Icc hp hpN hR hRR
  have hbij_Ioo := bijOn_subcritT_Ioo hp hpN hR hRR
  have hR_Icc : MapsTo (subcritR N p R Rbar) (Icc 0 1) (Icc R Rbar) := by
    intro t ht; obtain ⟨r, hr, rfl⟩ := hbij_Icc.2.2 ht
    rwa [subcritR_subcritT hp hpN hR hRR (hR.trans_le hr.1)]
  have hR_Ioo : MapsTo (subcritR N p R Rbar) (Ioo 0 1) (Ioo R Rbar) := by
    intro t ht; obtain ⟨r, hr, rfl⟩ := hbij_Ioo.2.2 ht
    rwa [subcritR_subcritT hp hpN hR hRR (hR.trans hr.1)]
  have hv_sol := (radial_to_unit_interior hp hR_Ioo
    (fun t ht ↦ hasDerivAt_subcritR hp hpN hR hRR (ht.2.trans hB))
    (fun t ht ↦ mul_pos
      (mul_pos (subcrit_inv_exp_pos hp hpN) (rpow_pos_of_pos (subcritA_pos hp hpN hR hRR) _))
      (rpow_pos_of_pos (sub_pos.mpr (ht.2.trans hB)) _))
    (fun t ht ↦ subcrit_jacobian_one hp hpN hR hRR (ht.2.trans hB))
    (fun t ht ↦ subcrit_jacobian_two hp hpN hR hRR (ht.2.trans hB))
    hu.isHalfLinearWeightSol_Ioo).isHalfLinearWeightSolOn_Icc hp zero_lt_one continuousOn_const
      (contDiffOn_one_subcritWeight hp hpN hR hRR).continuousOn (fun _ _ ↦ zero_lt_one)
      (hu.continuousOn.comp (fun t ht ↦
        (hasDerivAt_subcritR hp hpN hR hRR (ht.2.trans_lt hB)).continuousAt.continuousWithinAt)
        hR_Icc)
  refine ⟨hv_sol, ?_, ?_, ?_, ?_⟩
  · dsimp only [v]; rw [subcritR_zero hp hpN hR hRR, huR]
  · dsimp only [v]; rw [subcritR_one hp hpN hR hRR, huRbar]
  · obtain ⟨r₀, hr₀, hur₀⟩ := hne
    refine ⟨subcritT N p R Rbar r₀, hbij_Icc.1 hr₀, ?_⟩
    dsimp only [v]; rwa [subcritR_subcritT hp hpN hR hRR (hR.trans_le hr₀.1)]
  · have hbij_R : BijOn (subcritR N p R Rbar) (Ioo 0 1) (Ioo R Rbar) :=
      ⟨hR_Ioo, (strictMonoOn_subcritR hp hpN hR hRR).injOn.mono fun _ ht ↦ ht.2.trans hB,
        fun r hr ↦ ⟨subcritT N p R Rbar r, hbij_Ioo.1 hr,
          subcritR_subcritT hp hpN hR hRR (hR.trans hr.1)⟩⟩
    rw [ncard_zeros_comp_eq_of_bijOn hbij_R, hzeros]

/-- Backward equivalence Eq. (1.4) → Eq. (1.3) in the subcritical case $1 < p < N$. -/
theorem subcrit_unit_to_radial_dirichlet {N : ℕ} {p lam R Rbar : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (k : ℕ) {v : ℝ → ℝ}
    (hv : IsHalfLinearWeightSolOn p lam (fun _ : ℝ ↦ 1) (subcritWeight N p R Rbar) (Icc 0 1) v)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hne : ∃ t ∈ Icc 0 1, v t ≠ 0)
    (hzeros : ({t ∈ Ioo 0 1 | v t = 0}).ncard = k - 1) :
    let u : ℝ → ℝ := fun r ↦ v (subcritT N p R Rbar r)
    IsHalfLinearWeightSolOn p lam (fun r : ℝ ↦ r ^ (N - 1)) (fun r : ℝ ↦ r ^ (N - 1))
      (Icc R Rbar) u ∧
      u R = 0 ∧ u Rbar = 0 ∧ (∃ r ∈ Icc R Rbar, u r ≠ 0) ∧
      ({r ∈ Ioo R Rbar | u r = 0}).ncard = k - 1 := by
  intro u
  have hB := one_lt_subcritB hp hpN hR hRR
  have hbij_Icc := bijOn_subcritT_Icc hp hpN hR hRR
  have hbij_Ioo := bijOn_subcritT_Ioo hp hpN hR hRR
  set c : ℝ := (((p - 1) / ((N : ℝ) - p)) / subcritA N p R Rbar) ^ (p - 1)
  have hc : 0 < c := rpow_pos_of_pos
    (div_pos (subcrit_inv_exp_pos hp hpN) (subcritA_pos hp hpN hR hRR)) _
  have hu_Ioo : IsHalfLinearWeightSol p lam (fun r : ℝ ↦ r ^ (N - 1))
      (fun r : ℝ ↦ r ^ (N - 1)) (Ioo R Rbar) u := by
    refine unit_to_radial_interior hp hR hc hbij_Ioo.1
      (fun r hr ↦ subcritR_subcritT hp hpN hR hRR (hR.trans hr.1))
      (fun r hr ↦ hasDerivAt_subcritT hp hpN (hR.trans hr.1))
      (fun r hr ↦ mul_pos (mul_pos (subcritA_pos hp hpN hR hRR) (subcrit_exp_pos hp hpN))
        (rpow_pos_of_pos (hR.trans hr.1) _))
      (fun r hr ↦ ?_)
      (fun t ht ↦ subcrit_jacobian_one hp hpN hR hRR (ht.2.trans hB))
      (fun t ht ↦ subcrit_jacobian_two hp hpN hR hRR (ht.2.trans hB))
      hv.isHalfLinearWeightSol_Ioo
    have hr_pos : 0 < r := hR.trans hr.1
    have hcomp : HasDerivAt (fun s ↦ subcritR N p R Rbar (subcritT N p R Rbar s))
        (((p - 1) / ((N : ℝ) - p)) * (subcritA N p R Rbar) ^ ((p - 1) / ((N : ℝ) - p)) *
          (subcritB N p R Rbar - subcritT N p R Rbar r) ^ (-((p - 1) / ((N : ℝ) - p)) - 1) *
          (subcritA N p R Rbar * (((N : ℝ) - p) / (p - 1)) *
            r ^ (-(((N : ℝ) - p) / (p - 1)) - 1))) r := by
      simpa only [Function.comp_def] using
        (hasDerivAt_subcritR hp hpN hR hRR ((hbij_Ioo.1 hr).2.trans hB)).comp r
          (hasDerivAt_subcritT hp hpN hr_pos)
    have h1 := (hcomp.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr_pos] with s hs
          exact (subcritR_subcritT hp hpN hR hRR hs).symm)).unique (hasDerivAt_id' r)
    exact eq_inv_of_mul_eq_one_right h1
  have hu_sol := hu_Ioo.isHalfLinearWeightSolOn_Icc hp hRR
    (continuous_pow (N - 1)).continuousOn (continuous_pow (N - 1)).continuousOn
    (fun r hr ↦ pow_pos (hR.trans_le hr.1) _)
    (hv.continuousOn.comp (fun r hr ↦
      (hasDerivAt_subcritT hp hpN (hR.trans_le hr.1)).continuousAt.continuousWithinAt)
      hbij_Icc.1)
  refine ⟨hu_sol, ?_, ?_, ?_, ?_⟩
  · dsimp only [u]; rw [subcritT_left hp hpN hR hRR, hv0]
  · dsimp only [u]; rw [subcritT_right hp hpN hR hRR, hv1]
  · obtain ⟨t₀, ht₀, hvt₀⟩ := hne
    obtain ⟨r₀, hr₀, rfl⟩ := hbij_Icc.2.2 ht₀
    exact ⟨r₀, hr₀, hvt₀⟩
  · rw [ncard_zeros_comp_eq_of_bijOn hbij_Ioo, hzeros]

/-- Forward equivalence Eq. (1.3) → Eq. (1.4) in the critical case $p = N$. -/
theorem crit_radial_to_unit_dirichlet {N : ℕ} {p lam R Rbar : ℝ} (hp : 1 < p) (hpN : p = (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (k : ℕ) {u : ℝ → ℝ}
    (hu : IsHalfLinearWeightSolOn p lam (fun r : ℝ ↦ r ^ (N - 1)) (fun r : ℝ ↦ r ^ (N - 1))
      (Icc R Rbar) u)
    (huR : u R = 0) (huRbar : u Rbar = 0) (hne : ∃ r ∈ Icc R Rbar, u r ≠ 0)
    (hzeros : ({r ∈ Ioo R Rbar | u r = 0}).ncard = k - 1) :
    let v : ℝ → ℝ := fun t ↦ u (critR R Rbar t)
    IsHalfLinearWeightSolOn p lam (fun _ : ℝ ↦ 1) (critWeight p R Rbar) (Icc 0 1) v ∧
      v 0 = 0 ∧ v 1 = 0 ∧ (∃ t ∈ Icc 0 1, v t ≠ 0) ∧
      ({t ∈ Ioo 0 1 | v t = 0}).ncard = k - 1 := by
  intro v
  have hbij_Icc := bijOn_critT_Icc hR hRR
  have hbij_Ioo := bijOn_critT_Ioo hR hRR
  have hR_Icc : MapsTo (critR R Rbar) (Icc 0 1) (Icc R Rbar) := by
    intro t ht; obtain ⟨r, hr, rfl⟩ := hbij_Icc.2.2 ht
    rwa [critR_critT hR hRR (hR.trans_le hr.1)]
  have hR_Ioo : MapsTo (critR R Rbar) (Ioo 0 1) (Ioo R Rbar) := by
    intro t ht; obtain ⟨r, hr, rfl⟩ := hbij_Ioo.2.2 ht
    rwa [critR_critT hR hRR (hR.trans hr.1)]
  have hv_sol := (radial_to_unit_interior hp hR_Ioo
    (fun t _ ↦ hasDerivAt_critR hR hRR t)
    (fun t _ ↦ mul_pos (mul_pos hR (rpow_pos_of_pos (div_pos (hR.trans hRR) hR) _))
      (log_ratio_pos hR hRR))
    (fun t _ ↦ crit_jacobian_one hp hpN hR hRR)
    (fun t _ ↦ crit_jacobian_two hp hpN hR hRR)
    hu.isHalfLinearWeightSol_Ioo).isHalfLinearWeightSolOn_Icc hp zero_lt_one continuousOn_const
      (contDiffOn_one_critWeight hR hRR).continuousOn (fun _ _ ↦ zero_lt_one)
      (hu.continuousOn.comp (fun t _ ↦ (hasDerivAt_critR hR hRR t).continuousAt.continuousWithinAt)
        hR_Icc)
  refine ⟨hv_sol, ?_, ?_, ?_, ?_⟩
  · dsimp only [v]; rw [critR_zero, huR]
  · dsimp only [v]; rw [critR_one hR, huRbar]
  · obtain ⟨r₀, hr₀, hur₀⟩ := hne
    refine ⟨critT R Rbar r₀, hbij_Icc.1 hr₀, ?_⟩
    dsimp only [v]; rwa [critR_critT hR hRR (hR.trans_le hr₀.1)]
  · have hbij_R : BijOn (critR R Rbar) (Ioo 0 1) (Ioo R Rbar) :=
      ⟨hR_Ioo, ((strictMono_critR hR hRR).strictMonoOn (Ioo 0 1)).injOn,
        fun r hr ↦ ⟨critT R Rbar r, hbij_Ioo.1 hr, critR_critT hR hRR (hR.trans hr.1)⟩⟩
    rw [ncard_zeros_comp_eq_of_bijOn hbij_R, hzeros]

/-- Backward equivalence Eq. (1.4) → Eq. (1.3) in the critical case $p = N$. -/
theorem crit_unit_to_radial_dirichlet {N : ℕ} {p lam R Rbar : ℝ} (hp : 1 < p) (hpN : p = (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (k : ℕ) {v : ℝ → ℝ}
    (hv : IsHalfLinearWeightSolOn p lam (fun _ : ℝ ↦ 1) (critWeight p R Rbar) (Icc 0 1) v)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hne : ∃ t ∈ Icc 0 1, v t ≠ 0)
    (hzeros : ({t ∈ Ioo 0 1 | v t = 0}).ncard = k - 1) :
    let u : ℝ → ℝ := fun r ↦ v (critT R Rbar r)
    IsHalfLinearWeightSolOn p lam (fun r : ℝ ↦ r ^ (N - 1)) (fun r : ℝ ↦ r ^ (N - 1))
      (Icc R Rbar) u ∧
      u R = 0 ∧ u Rbar = 0 ∧ (∃ r ∈ Icc R Rbar, u r ≠ 0) ∧
      ({r ∈ Ioo R Rbar | u r = 0}).ncard = k - 1 := by
  intro u
  have hbij_Icc := bijOn_critT_Icc hR hRR
  have hbij_Ioo := bijOn_critT_Ioo hR hRR
  set c : ℝ := (Real.log (Rbar / R)) ^ (N - 1)
  have hc : 0 < c := pow_pos (log_ratio_pos hR hRR) _
  have hu_Ioo : IsHalfLinearWeightSol p lam (fun r : ℝ ↦ r ^ (N - 1))
      (fun r : ℝ ↦ r ^ (N - 1)) (Ioo R Rbar) u := by
    refine unit_to_radial_interior hp hR hc hbij_Ioo.1
      (fun r hr ↦ critR_critT hR hRR (hR.trans hr.1))
      (fun r hr ↦ hasDerivAt_critT hR (hR.trans hr.1))
      (fun r hr ↦ one_div_pos.mpr (mul_pos (hR.trans hr.1) (log_ratio_pos hR hRR)))
      (fun r hr ↦ ?_)
      (fun t _ ↦ crit_jacobian_one hp hpN hR hRR)
      (fun t _ ↦ crit_jacobian_two hp hpN hR hRR)
      hv.isHalfLinearWeightSol_Ioo
    have hr_pos : 0 < r := hR.trans hr.1
    have hcomp : HasDerivAt (fun s ↦ critR R Rbar (critT R Rbar s))
        ((R * (Rbar / R) ^ critT R Rbar r * Real.log (Rbar / R)) *
          (1 / (r * Real.log (Rbar / R)))) r := by
      simpa only [Function.comp_def] using
        (hasDerivAt_critR hR hRR (critT R Rbar r)).comp r (hasDerivAt_critT hR hr_pos)
    have h1 := (hcomp.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr_pos] with s hs
          exact (critR_critT hR hRR hs).symm)).unique (hasDerivAt_id' r)
    exact eq_inv_of_mul_eq_one_right h1
  have hu_sol := hu_Ioo.isHalfLinearWeightSolOn_Icc hp hRR
    (continuous_pow (N - 1)).continuousOn (continuous_pow (N - 1)).continuousOn
    (fun r hr ↦ pow_pos (hR.trans_le hr.1) _)
    (hv.continuousOn.comp (fun r hr ↦
      (hasDerivAt_critT hR (hR.trans_le hr.1)).continuousAt.continuousWithinAt)
      hbij_Icc.1)
  refine ⟨hu_sol, ?_, ?_, ?_, ?_⟩
  · dsimp only [u]; rw [critT_left hR, hv0]
  · dsimp only [u]; rw [critT_right hR hRR, hv1]
  · obtain ⟨t₀, ht₀, hvt₀⟩ := hne
    obtain ⟨r₀, hr₀, rfl⟩ := hbij_Icc.2.2 ht₀
    exact ⟨r₀, hr₀, hvt₀⟩
  · rw [ncard_zeros_comp_eq_of_bijOn hbij_Ioo, hzeros]

/-- Unified forward equivalence Eq. (1.3) → Eq. (1.4) for $1 < p \le N$. -/
theorem radial_to_unit_dirichlet {N : ℕ} {p lam R Rbar : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (k : ℕ) {u : ℝ → ℝ}
    (hu : IsHalfLinearWeightSolOn p lam (fun r : ℝ ↦ r ^ (N - 1)) (fun r : ℝ ↦ r ^ (N - 1))
      (Icc R Rbar) u)
    (huR : u R = 0) (huRbar : u Rbar = 0) (hne : ∃ r ∈ Icc R Rbar, u r ≠ 0)
    (hzeros : ({r ∈ Ioo R Rbar | u r = 0}).ncard = k - 1) :
    let v : ℝ → ℝ := fun t ↦ u (radialToUnitInv N p R Rbar t)
    IsHalfLinearWeightSolOn p lam (fun _ : ℝ ↦ 1) (annularWeight N p R Rbar) (Icc 0 1) v ∧
      v 0 = 0 ∧ v 1 = 0 ∧ (∃ t ∈ Icc 0 1, v t ≠ 0) ∧
      ({t ∈ Ioo 0 1 | v t = 0}).ncard = k - 1 := by
  rcases eq_or_lt_of_le hpN with rfl | hlt
  · have hq : annularWeight N (N : ℝ) R Rbar = critWeight (N : ℝ) R Rbar :=
      funext (annularWeight_of_eq rfl R Rbar)
    have hρ : radialToUnitInv N (N : ℝ) R Rbar = critR R Rbar :=
      funext (radialToUnitInv_of_eq rfl R Rbar)
    dsimp only; rw [hq, hρ]
    exact crit_radial_to_unit_dirichlet hp rfl hR hRR k hu huR huRbar hne hzeros
  · have hq : annularWeight N p R Rbar = subcritWeight N p R Rbar :=
      funext (annularWeight_of_lt hlt R Rbar)
    have hρ : radialToUnitInv N p R Rbar = subcritR N p R Rbar :=
      funext (radialToUnitInv_of_lt hlt R Rbar)
    dsimp only; rw [hq, hρ]
    exact subcrit_radial_to_unit_dirichlet hp hlt hR hRR k hu huR huRbar hne hzeros

/-- Unified backward equivalence Eq. (1.4) → Eq. (1.3) for $1 < p \le N$. -/
theorem unit_to_radial_dirichlet {N : ℕ} {p lam R Rbar : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (k : ℕ) {v : ℝ → ℝ}
    (hv : IsHalfLinearWeightSolOn p lam (fun _ : ℝ ↦ 1) (annularWeight N p R Rbar) (Icc 0 1) v)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hne : ∃ t ∈ Icc 0 1, v t ≠ 0)
    (hzeros : ({t ∈ Ioo 0 1 | v t = 0}).ncard = k - 1) :
    let u : ℝ → ℝ := fun r ↦ v (radialToUnit N p R Rbar r)
    IsHalfLinearWeightSolOn p lam (fun r : ℝ ↦ r ^ (N - 1)) (fun r : ℝ ↦ r ^ (N - 1))
      (Icc R Rbar) u ∧
      u R = 0 ∧ u Rbar = 0 ∧ (∃ r ∈ Icc R Rbar, u r ≠ 0) ∧
      ({r ∈ Ioo R Rbar | u r = 0}).ncard = k - 1 := by
  rcases eq_or_lt_of_le hpN with rfl | hlt
  · have hq : annularWeight N (N : ℝ) R Rbar = critWeight (N : ℝ) R Rbar :=
      funext (annularWeight_of_eq rfl R Rbar)
    have hτ : radialToUnit N (N : ℝ) R Rbar = critT R Rbar :=
      funext (radialToUnit_of_eq rfl R Rbar)
    dsimp only; rw [hq] at hv; rw [hτ]
    exact crit_unit_to_radial_dirichlet hp rfl hR hRR k hv hv0 hv1 hne hzeros
  · have hq : annularWeight N p R Rbar = subcritWeight N p R Rbar :=
      funext (annularWeight_of_lt hlt R Rbar)
    have hτ : radialToUnit N p R Rbar = subcritT N p R Rbar :=
      funext (radialToUnit_of_lt hlt R Rbar)
    dsimp only; rw [hq] at hv; rw [hτ]
    exact subcrit_unit_to_radial_dirichlet hp hlt hR hRR k hv hv0 hv1 hne hzeros

/-- Full bidirectional equivalence between radial Dirichlet eigenfunctions Eq. (1.3) on
$[R, \overline{R}]$ and unit-interval Dirichlet eigenfunctions Eq. (1.4) on $[0, 1]$ for
$1 < p \le N$ and $0 < R < \overline{R}$. -/
theorem radial_unit_dirichlet_iff {N : ℕ} {p lam R Rbar : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (hR : 0 < R) (hRR : R < Rbar) (k : ℕ) {u : ℝ → ℝ} :
    (IsHalfLinearWeightSolOn p lam (fun r : ℝ ↦ r ^ (N - 1)) (fun r : ℝ ↦ r ^ (N - 1))
        (Icc R Rbar) u ∧
      u R = 0 ∧ u Rbar = 0 ∧ (∃ r ∈ Icc R Rbar, u r ≠ 0) ∧
      ({r ∈ Ioo R Rbar | u r = 0}).ncard = k - 1) ↔
    (IsHalfLinearWeightSolOn p lam (fun _ : ℝ ↦ 1) (annularWeight N p R Rbar) (Icc 0 1)
        (fun t ↦ u (radialToUnitInv N p R Rbar t)) ∧
      u (radialToUnitInv N p R Rbar 0) = 0 ∧ u (radialToUnitInv N p R Rbar 1) = 0 ∧
      (∃ t ∈ Icc 0 1, u (radialToUnitInv N p R Rbar t) ≠ 0) ∧
      ({t ∈ Ioo 0 1 | u (radialToUnitInv N p R Rbar t) = 0}).ncard = k - 1) := by
  refine ⟨fun ⟨hu, huR, huRbar, hne, hzeros⟩ ↦
      radial_to_unit_dirichlet hp hpN hR hRR k hu huR huRbar hne hzeros,
    fun ⟨hv, hv0, hv1, hne, hzeros⟩ ↦ ?_⟩
  obtain ⟨hu', huR', huRbar', hne', hzeros'⟩ :=
    unit_to_radial_dirichlet hp hpN hR hRR k hv hv0 hv1 hne hzeros
  have heq : EqOn (fun r ↦ u (radialToUnitInv N p R Rbar (radialToUnit N p R Rbar r))) u
      (Icc R Rbar) := by
    intro r hr; dsimp only
    rcases eq_or_lt_of_le hpN with rfl | hlt
    · rw [radialToUnit_of_eq rfl, radialToUnitInv_of_eq rfl, critR_critT hR hRR (hR.trans_le hr.1)]
    · rw [radialToUnit_of_lt hlt, radialToUnitInv_of_lt hlt,
        subcritR_subcritT hp hlt hR hRR (hR.trans_le hr.1)]
  refine ⟨isHalfLinearWeightSolOn_congr heq hu', ?_, ?_, ?_, ?_⟩
  · rwa [heq ⟨le_rfl, hRR.le⟩] at huR'
  · rwa [heq ⟨hRR.le, le_rfl⟩] at huRbar'
  · obtain ⟨r₀, hr₀, hur₀⟩ := hne'
    exact ⟨r₀, hr₀, by rwa [heq hr₀] at hur₀⟩
  · have hset : {r ∈ Ioo R Rbar | u (radialToUnitInv N p R Rbar (radialToUnit N p R Rbar r)) = 0} =
        {r ∈ Ioo R Rbar | u r = 0} := by
      ext r; simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro hr
      have h1 := heq (Ioo_subset_Icc_self hr); dsimp only at h1; rw [h1]
    rwa [hset] at hzeros'

end ODEEquivalence

end Papers.arxiv_1705_05182

end
