module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irit Dinur, Inbal Livni Navon,
   "Exponentially Small Soundness for the Direct Product Z-Test", lipics-ccc-2017-29, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.29. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.Analysis.BooleanFunction.ProductMarkov
public import Papers.lipics_ccc_2017_29.Defs
public import Papers.lipics_ccc_2017_29.ReverseHypercontractivity

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Two-Exponent Reverse Hypercontractivity: Claim 14, Corollary 15, Claim 16

Proves the two-exponent reverse hypercontractivity inequality of Mossel–Oleszkiewicz–Sen (2013)
Proposition 9.2 (`prodMarkov_claim14_rhc`) and unconditionally deduces **Claim 14**,
**Corollary 15**, and **Claim 16** (both `claim16_le` and strict `claim16`) from Section 2.1
and Appendix A of Dinur and Livni Navon (`lipics-ccc-2017-29`) under standard Lean axioms.

## Main results

- `prodMarkov_claim14_rhc`: tensorized two-exponent reverse hypercontractivity for the product
  Markov semigroup at `t = log (1 / ρ)` with exponents
  `r = 2(1 - ρ) / (2 - ρ + ρ λ)`, `s = 2(1 - ρ) / (2 - ρ + ρ / λ)`, and `q = r / (r - 1)`.
- `claim14`: unconditional proof of Claim 14 (Section 2.1).
- `corollary15`: unconditional proof of Corollary 15 (Section 2.1, Appendix A).
- `claim16`, `claim16_le`: unconditional proof of Claim 16 (strict for `η ∈ (0, 1)` and
  non-strict for `η ≥ 0`).
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

private lemma claim14_params_spec {ρ lam : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) :
    let r : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ * lam)
    let s : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ / lam)
    let q : ℝ := r / (r - 1)
    0 < r ∧ r < 1 ∧ 0 < s ∧ s < 1 ∧ q < 0 := by
  intro r s q
  have hden_r : 0 < 2 - ρ + ρ * lam := by linarith [mul_pos hρ0 hlam]
  have hden_s : 0 < 2 - ρ + ρ / lam := by linarith [div_pos hρ0 hlam]
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]; rw [div_lt_one hden_r]; linarith [mul_pos hρ0 hlam]
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs1 : s < 1 := by
    dsimp [s]; rw [div_lt_one hden_s]; linarith [div_pos hρ0 hlam]
  exact ⟨hr0, hr1, hs0, hs1, div_neg_of_pos_of_neg hr0 (sub_neg.mpr hr1)⟩

private lemma claim14_poly_nonneg {ρ lam : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) :
    let r : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ * lam)
    let s : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ / lam)
    let q : ℝ := r / (r - 1)
    let u : ℝ := 1 - s
    let v : ℝ := 1 - q
    0 ≤ (v + 1) ^ 2 * (1 - ρ) * u - (v - u) * (ρ + u * v) := by
  intro r s q u v
  have h2ρ : 0 < 2 - ρ := by linarith
  have hden_r : 0 < 2 - ρ + ρ * lam := by linarith [mul_pos hρ0 hlam]
  have hden_s : 0 < 2 - ρ + ρ / lam := by linarith [div_pos hρ0 hlam]
  have hden : 0 < (2 - ρ) * lam + ρ := by positivity
  have hr_sub : r - 1 = -(ρ * (1 + lam)) / (2 - ρ + ρ * lam) := by
    dsimp [r]; field_simp [hden_r.ne']; ring
  have hq_eq : q = -2 * (1 - ρ) / (ρ * (1 + lam)) := by
    dsimp [q]; rw [hr_sub]; dsimp [r]
    field_simp [hden_r.ne', (by positivity : ρ * (1 + lam) ≠ 0)]
  have hu_eq : u = ρ * (1 + lam) / ((2 - ρ) * lam + ρ) := by
    dsimp [u, s]; field_simp [hden_s.ne', hden.ne', hlam.ne']; ring
  have hv_eq : v = (2 - ρ + ρ * lam) / (ρ * (1 + lam)) := by
    dsimp [v]; rw [hq_eq]
    field_simp [(by positivity : ρ * (1 + lam) ≠ 0)]; ring
  have hid :
      (v + 1) ^ 2 * (1 - ρ) * u - (v - u) * (ρ + u * v) =
        2 * ρ * (lam - 1) ^ 2 * (1 - ρ) ^ 2 / ((2 - ρ) * lam + ρ) ^ 2 := by
    rw [hu_eq, hv_eq]
    field_simp [(by positivity : ρ * (1 + lam) ≠ 0), hden.ne']; ring
  rw [hid]
  positivity

private lemma claim14_H_nonneg {ρ lam b : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam)
    (hb : 0 < b) :
    let r : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ * lam)
    let s : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ / lam)
    let q : ℝ := r / (r - 1)
    let u : ℝ := 1 - s
    let v : ℝ := 1 - q
    0 ≤ u * (1 - ρ) * b ^ (v + 1) - (v - u) * ρ * b + v * ρ * (1 - ρ) := by
  intro r s q u v
  obtain ⟨_, _, _, hs1, hq_neg⟩ := claim14_params_spec hρ0 hρ1 hlam
  have hu0 : 0 < u := sub_pos.mpr hs1
  have hv1 : 1 < v := by dsimp [v]; linarith
  have hv1_pos : 0 < v + 1 := by linarith
  have hw1 : 0 ≤ 1 / (v + 1) := by positivity
  have hw2 : 0 ≤ v / (v + 1) := by positivity
  have hws : 1 / (v + 1) + v / (v + 1) = 1 := by
    rw [← add_div, add_comm 1 v, div_self hv1_pos.ne']
  have ham1 := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (by positivity : 0 ≤ (v + 1) * u * (1 - ρ) * b ^ (v + 1))
    (by positivity : 0 ≤ (v + 1) * ρ * (1 - ρ)) hws
  have harith1 :
      1 / (v + 1) * ((v + 1) * u * (1 - ρ) * b ^ (v + 1)) +
        v / (v + 1) * ((v + 1) * ρ * (1 - ρ)) =
        u * (1 - ρ) * b ^ (v + 1) + v * ρ * (1 - ρ) := by
    field_simp [hv1_pos.ne']
  have hgeom1 :
      ((v + 1) * u * (1 - ρ) * b ^ (v + 1)) ^ (1 / (v + 1)) *
        ((v + 1) * ρ * (1 - ρ)) ^ (v / (v + 1)) =
        (v + 1) * (1 - ρ) * u ^ (1 / (v + 1)) * ρ ^ (v / (v + 1)) * b := by
    have hp1 : ((v + 1) * u * (1 - ρ) * b ^ (v + 1)) ^ (1 / (v + 1)) =
        ((v + 1) * (1 - ρ)) ^ (1 / (v + 1)) * u ^ (1 / (v + 1)) * b := by
      rw [show (v + 1) * u * (1 - ρ) * b ^ (v + 1) =
          (((v + 1) * (1 - ρ)) * u) * b ^ (v + 1) by ring,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hb.le _),
        Real.mul_rpow (by positivity) hu0.le,
        ← Real.rpow_mul hb.le, mul_one_div_cancel hv1_pos.ne', Real.rpow_one]
    have hp2 : ((v + 1) * ρ * (1 - ρ)) ^ (v / (v + 1)) =
        ((v + 1) * (1 - ρ)) ^ (v / (v + 1)) * ρ ^ (v / (v + 1)) := by
      rw [show (v + 1) * ρ * (1 - ρ) = ((v + 1) * (1 - ρ)) * ρ by ring,
        Real.mul_rpow (by positivity) hρ0.le]
    have hbase : ((v + 1) * (1 - ρ)) ^ (1 / (v + 1)) * ((v + 1) * (1 - ρ)) ^ (v / (v + 1)) =
        (v + 1) * (1 - ρ) := by
      rw [← Real.rpow_add (by positivity), hws, Real.rpow_one]
    rw [hp1, hp2]
    linear_combination (u ^ (1 / (v + 1)) * ρ ^ (v / (v + 1)) * b) * hbase
  rw [harith1, hgeom1] at ham1
  have ham2 := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (by positivity : 0 ≤ ρ / u) zero_le_one hws
  rw [Real.one_rpow, mul_one] at ham2
  have ham2' : (ρ / u) ^ (1 / (v + 1)) ≤ (ρ + u * v) / ((v + 1) * u) := by
    refine ham2.trans_eq ?_
    field_simp [hv1_pos.ne', hu0.ne']
  have hrpow_pos : 0 < (ρ / u) ^ (1 / (v + 1)) := Real.rpow_pos_of_pos (by positivity) _
  have hinv_le : ((ρ + u * v) / ((v + 1) * u))⁻¹ ≤ ((ρ / u) ^ (1 / (v + 1)))⁻¹ :=
    (inv_le_inv₀ (by positivity) hrpow_pos).mpr ham2'
  have hgeom2 : u ^ (1 / (v + 1)) * ρ ^ (v / (v + 1)) = ρ * ((ρ / u) ^ (1 / (v + 1)))⁻¹ := by
    rw [Real.div_rpow hρ0.le hu0.le, inv_div]
    have hρsum : ρ ^ (v / (v + 1)) * ρ ^ (1 / (v + 1)) = ρ := by
      rw [← Real.rpow_add hρ0, add_comm (v / (v + 1)), hws, Real.rpow_one]
    have hρpow : ρ ^ (1 / (v + 1)) ≠ 0 := (Real.rpow_pos_of_pos hρ0 _).ne'
    calc u ^ (1 / (v + 1)) * ρ ^ (v / (v + 1))
        = (u ^ (1 / (v + 1)) * (ρ ^ (v / (v + 1)) * ρ ^ (1 / (v + 1)))) / ρ ^ (1 / (v + 1)) := by
          field_simp [hρpow]
      _ = ρ * (u ^ (1 / (v + 1)) / ρ ^ (1 / (v + 1))) := by
          rw [hρsum]; ring
  have hgeom2_lb : ρ * (v + 1) * u / (ρ + u * v) ≤ u ^ (1 / (v + 1)) * ρ ^ (v / (v + 1)) := by
    rw [hgeom2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hinv_le hρ0.le)
    rw [inv_div]; ring_nf; exact le_rfl
  have hcomb : (v + 1) * (1 - ρ) * (ρ * (v + 1) * u / (ρ + u * v)) * b ≤
      u * (1 - ρ) * b ^ (v + 1) + v * ρ * (1 - ρ) := by
    calc (v + 1) * (1 - ρ) * (ρ * (v + 1) * u / (ρ + u * v)) * b
        ≤ (v + 1) * (1 - ρ) * (u ^ (1 / (v + 1)) * ρ ^ (v / (v + 1))) * b := by
          refine mul_le_mul_of_nonneg_right ?_ hb.le
          exact mul_le_mul_of_nonneg_left hgeom2_lb (by positivity)
      _ = (v + 1) * (1 - ρ) * u ^ (1 / (v + 1)) * ρ ^ (v / (v + 1)) * b := by ring
      _ ≤ u * (1 - ρ) * b ^ (v + 1) + v * ρ * (1 - ρ) := ham1
  have hpoly := claim14_poly_nonneg hρ0 hρ1 hlam
  dsimp only at hpoly
  have hden_pos : 0 < ρ + u * v := by positivity
  have hcoeff : (v - u) * ρ ≤ (v + 1) * (1 - ρ) * (ρ * (v + 1) * u / (ρ + u * v)) := by
    rw [show (v + 1) * (1 - ρ) * (ρ * (v + 1) * u / (ρ + u * v)) =
        ρ * ((v + 1) ^ 2 * (1 - ρ) * u) / (ρ + u * v) by ring, le_div_iff₀ hden_pos]
    nlinarith
  linarith [(mul_le_mul_of_nonneg_right hcoeff hb.le).trans hcomb]

private lemma claim14_pointwise {ρ lam a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam)
    (ha : 0 < a) :
    let r : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ * lam)
    let s : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ / lam)
    let q : ℝ := r / (r - 1)
    a ^ s - (s / q) * (ρ * a + 1 - ρ) ^ q ≤ (1 - s / q) + s * (1 - ρ) * (a - 1) := by
  intro r s q
  obtain ⟨_, _, hs0, hs1, hq0⟩ := claim14_params_spec hρ0 hρ1 hlam
  set u : ℝ := 1 - s
  set v : ℝ := 1 - q
  have hb_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < ρ * x + 1 - ρ := fun x hx ↦ by
    have : 0 < x := hx
    linarith [mul_pos hρ0 this]
  let ψ : ℝ → ℝ := fun x ↦ x ^ u * (ρ * (ρ * x + 1 - ρ) ^ (-v) + (1 - ρ))
  let ψ' : ℝ → ℝ := fun x ↦ x ^ (u - 1) * (ρ * x + 1 - ρ) ^ (-v - 1) *
    (u * (1 - ρ) * (ρ * x + 1 - ρ) ^ (v + 1) -
      (v - u) * ρ * (ρ * x + 1 - ρ) + v * ρ * (1 - ρ))
  have hdψ : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ (ψ' x) x := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hb : 0 < ρ * x + 1 - ρ := hb_pos x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ u) (u * x ^ (u - 1)) x := by
      simpa [one_mul] using (hasDerivAt_id' x).rpow_const (Or.inl hx_pos.ne')
    have hlin : HasDerivAt (fun y : ℝ ↦ ρ * y + 1 - ρ) ρ x := by
      convert (((hasDerivAt_id' x).const_mul ρ).add_const (1 - ρ)) using 1
      · ext y; ring
      · simp
    have hpow : HasDerivAt (fun y : ℝ ↦ (ρ * y + 1 - ρ) ^ (-v))
        (ρ * (-v) * (ρ * x + 1 - ρ) ^ (-v - 1)) x :=
      hlin.rpow_const (Or.inl hb.ne')
    have h2 : HasDerivAt (fun y : ℝ ↦ ρ * (ρ * y + 1 - ρ) ^ (-v) + (1 - ρ))
        (ρ * (ρ * (-v) * (ρ * x + 1 - ρ) ^ (-v - 1))) x :=
      (hpow.const_mul ρ).add_const (1 - ρ)
    convert h1.mul h2 using 1
    have hpow_b : (ρ * x + 1 - ρ) ^ (-v) =
        (ρ * x + 1 - ρ) ^ (-v - 1) * (ρ * x + 1 - ρ) := by
      rw [← Real.rpow_add_one' hb.le (by linarith : (-v - 1) + 1 ≠ 0)]
      congr 1; ring
    have hpow_bv : (ρ * x + 1 - ρ) ^ (-v - 1) * (ρ * x + 1 - ρ) ^ (v + 1) = 1 := by
      rw [← Real.rpow_add hb, show (-v - 1) + (v + 1) = 0 by ring, Real.rpow_zero]
    have hpow_x : x ^ u = x ^ (u - 1) * x := by
      rw [← Real.rpow_add_one' hx_pos.le (by linarith : (u - 1) + 1 ≠ 0)]
      congr 1; ring
    have hbx : ρ * x = (ρ * x + 1 - ρ) - (1 - ρ) := by ring
    rw [hpow_b, hpow_x]
    dsimp [ψ']
    linear_combination u * x ^ (u - 1) * (1 - ρ) * hpow_bv -
      x ^ (u - 1) * (ρ * x + 1 - ρ) ^ (-v - 1) * v * ρ * hbx
  have hψ_mono : MonotoneOn ψ (Set.Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) (f' := ψ')
      (fun x hx ↦ (hdψ x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx; rw [interior_Ioi] at hx; exact (hdψ x hx).hasDerivWithinAt
    · intro x hx; rw [interior_Ioi] at hx
      have hx_pos : 0 < x := hx
      have hb : 0 < ρ * x + 1 - ρ := hb_pos x hx
      have hH := claim14_H_nonneg hρ0 hρ1 hlam hb
      dsimp only at hH
      exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hx_pos _).le
        (Real.rpow_pos_of_pos hb _).le) hH
  have hψ_one : ψ 1 = 1 := by
    dsimp [ψ]
    rw [Real.one_rpow, one_mul, show ρ * 1 + 1 - ρ = 1 by ring, Real.one_rpow, mul_one]
    ring
  let F : ℝ → ℝ := fun x ↦
    x ^ s - (s / q) * (ρ * x + 1 - ρ) ^ q - (1 - s / q) - s * (1 - ρ) * (x - 1)
  let F' : ℝ → ℝ := fun x ↦ s * x ^ (-u) * (1 - ψ x)
  have hdF : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' x) x := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hb : 0 < ρ * x + 1 - ρ := hb_pos x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ s) (s * x ^ (s - 1)) x := by
      simpa [one_mul] using (hasDerivAt_id' x).rpow_const (Or.inl hx_pos.ne')
    have hlin : HasDerivAt (fun y : ℝ ↦ ρ * y + 1 - ρ) ρ x := by
      convert (((hasDerivAt_id' x).const_mul ρ).add_const (1 - ρ)) using 1
      · ext y; ring
      · simp
    have hpow : HasDerivAt (fun y : ℝ ↦ (ρ * y + 1 - ρ) ^ q)
        (ρ * q * (ρ * x + 1 - ρ) ^ (q - 1)) x :=
      hlin.rpow_const (Or.inl hb.ne')
    have h2 : HasDerivAt (fun y : ℝ ↦ (s / q) * (ρ * y + 1 - ρ) ^ q)
        ((s / q) * (ρ * q * (ρ * x + 1 - ρ) ^ (q - 1))) x :=
      hpow.const_mul (s / q)
    have h3 : HasDerivAt (fun y : ℝ ↦ (1 - s / q) + s * (1 - ρ) * (y - 1))
        (s * (1 - ρ)) x := by
      convert ((((hasDerivAt_id' x).sub_const 1).const_mul (s * (1 - ρ))).const_add
        (1 - s / q)) using 1
      simp
    have hF_rew : F = fun y ↦ (y ^ s - (s / q) * (ρ * y + 1 - ρ) ^ q) -
        ((1 - s / q) + s * (1 - ρ) * (y - 1)) := by
      ext y; ring
    rw [hF_rew]
    convert (h1.sub h2).sub h3 using 1
    have hxu : x ^ (s - 1) = x ^ (-u) := by congr 1; dsimp [u]; ring
    have hxv : (ρ * x + 1 - ρ) ^ (q - 1) = (ρ * x + 1 - ρ) ^ (-v) := by
      congr 1; dsimp [v]; ring
    have hux : x ^ (-u) * x ^ u = 1 := by
      rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero]
    rw [hxu, hxv]
    dsimp [F', ψ]
    have hq_cancel : s / q * (ρ * q * (ρ * x + 1 - ρ) ^ (-v)) =
        s * ρ * (ρ * x + 1 - ρ) ^ (-v) := by
      calc s / q * (ρ * q * (ρ * x + 1 - ρ) ^ (-v))
          = (q / q) * (s * ρ * (ρ * x + 1 - ρ) ^ (-v)) := by ring
        _ = s * ρ * (ρ * x + 1 - ρ) ^ (-v) := by rw [div_self hq0.ne, one_mul]
    rw [hq_cancel]
    have hd_eq : s * x ^ (-u) * (1 - x ^ u * (ρ * (ρ * x + 1 - ρ) ^ (-v) + (1 - ρ))) =
        s * x ^ (-u) - s * ρ * (ρ * x + 1 - ρ) ^ (-v) - s * (1 - ρ) := by
      calc s * x ^ (-u) * (1 - x ^ u * (ρ * (ρ * x + 1 - ρ) ^ (-v) + (1 - ρ)))
          = s * x ^ (-u) - s * (x ^ (-u) * x ^ u) * (ρ * (ρ * x + 1 - ρ) ^ (-v) + (1 - ρ)) := by
            ring
        _ = s * x ^ (-u) - s * ρ * (ρ * x + 1 - ρ) ^ (-v) - s * (1 - ρ) := by rw [hux]; ring
    exact hd_eq
  have hF_one : F 1 = 0 := by
    dsimp [F]
    rw [Real.one_rpow, show ρ * 1 + 1 - ρ = 1 by ring, Real.one_rpow]
    ring
  have hFa : F a ≤ F 1 := by
    rcases le_or_gt a 1 with ha1 | ha1
    · have hmono : MonotoneOn F (Set.Ioc 0 1) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 1) (f' := F')
          (fun x hx ↦ (hdF x hx.1).continuousAt.continuousWithinAt) ?_ ?_
        · intro x hx; rw [interior_Ioc] at hx; exact (hdF x hx.1).hasDerivWithinAt
        · intro x hx; rw [interior_Ioc] at hx
          have hψ_le : ψ x ≤ ψ 1 := hψ_mono hx.1 (by norm_num) hx.2.le
          rw [hψ_one] at hψ_le
          exact mul_nonneg (mul_nonneg hs0.le (Real.rpow_pos_of_pos hx.1 _).le)
            (sub_nonneg.mpr hψ_le)
      exact hmono ⟨ha, ha1⟩ ⟨zero_lt_one, le_rfl⟩ ha1
    · have hanti : AntitoneOn F (Set.Ici 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1) (f' := F')
          (fun x hx ↦ (hdF x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt)
          ?_ ?_
        · intro x hx; rw [interior_Ici] at hx; exact (hdF x (zero_lt_one.trans hx)).hasDerivWithinAt
        · intro x hx; rw [interior_Ici] at hx
          have hx0 : 0 < x := zero_lt_one.trans hx
          have hψ_ge : ψ 1 ≤ ψ x := hψ_mono (by norm_num) hx0 hx.le
          rw [hψ_one] at hψ_ge
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg hs0.le (Real.rpow_pos_of_pos hx0 _).le) (sub_nonpos.mpr hψ_ge)
      exact hanti (by norm_num) ha1.le ha1.le
  rw [hF_one] at hFa
  dsimp [F] at hFa
  linarith

private lemma single_site_claim14_rhc {α : Type*} [Fintype α]
    {w f : α → ℝ} (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) (hf : ∀ x, 0 < f x)
    {ρ lam : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) :
    let r : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ * lam)
    let s : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ / lam)
    let q : ℝ := r / (r - 1)
    let Ef : ℝ := ∑ y, w y * f y
    (∑ x, w x * f x ^ s) ^ (1 / s) ≤
      (∑ x, w x * (ρ * f x + (1 - ρ) * Ef) ^ q) ^ (1 / q) := by
  intro r s q Ef
  obtain ⟨_, _, hs0, _, hq0⟩ := claim14_params_spec hρ0 hρ1 hlam
  have hne_w : ∃ x₀ : α, 0 < w x₀ := by
    by_contra! hle
    have h0 : ∑ x, w x = 0 := Finset.sum_eq_zero fun x _ ↦ le_antisymm (hle x) (hw x)
    linarith
  obtain ⟨x₀, hx₀⟩ := hne_w
  have hEf_pos : 0 < Ef := Finset.sum_pos' (fun y _ ↦ mul_nonneg (hw y) (hf y).le)
    ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (hf x₀)⟩
  set a : α → ℝ := fun x ↦ f x / Ef
  have ha_pos : ∀ x, 0 < a x := fun x ↦ div_pos (hf x) hEf_pos
  have ha_sum : ∑ x, w x * a x = 1 := by
    have hrew : ∀ x, w x * a x = (w x * f x) / Ef := fun x ↦ by dsimp [a]; ring
    simp_rw [hrew, ← Finset.sum_div]
    exact div_self hEf_pos.ne'
  set X : ℝ := ∑ x, w x * (ρ * a x + 1 - ρ) ^ q
  have hb_pos : ∀ x, 0 < ρ * a x + 1 - ρ := fun x ↦ by linarith [mul_pos hρ0 (ha_pos x)]
  have hX_pos : 0 < X := Finset.sum_pos'
    (fun x _ ↦ mul_nonneg (hw x) (Real.rpow_pos_of_pos (hb_pos x) q).le)
    ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (Real.rpow_pos_of_pos (hb_pos x₀) q)⟩
  have hpt : ∀ x, w x * a x ^ s - (s / q) * (w x * (ρ * a x + 1 - ρ) ^ q) ≤
      (1 - s / q) * w x + s * (1 - ρ) * (w x * a x - w x) := fun x ↦ by
    have hp := claim14_pointwise hρ0 hρ1 hlam (ha_pos x)
    dsimp only at hp
    have hmul := mul_le_mul_of_nonneg_left hp (hw x)
    calc w x * a x ^ s - s / q * (w x * (ρ * a x + 1 - ρ) ^ q)
        = w x * (a x ^ s - s / q * (ρ * a x + 1 - ρ) ^ q) := by ring
      _ ≤ w x * ((1 - s / q) + s * (1 - ρ) * (a x - 1)) := hmul
      _ = (1 - s / q) * w x + s * (1 - ρ) * (w x * a x - w x) := by ring
  have hsum_le : ∑ x, w x * a x ^ s ≤ (1 - s / q) + (s / q) * X := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ hpt x
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, ha_sum]
      at h1
    linarith
  set p : ℝ := -(s : ℝ) / q
  have hp_pos : 0 < p := div_pos_of_neg_of_neg (neg_lt_zero.mpr hs0) hq0
  have hp1_pos : 0 < p + 1 := by linarith
  have hw1 : 0 ≤ 1 / (p + 1) := by positivity
  have hw2 : 0 ≤ p / (p + 1) := by positivity
  have hws : 1 / (p + 1) + p / (p + 1) = 1 := by
    rw [← add_div, add_comm 1 p, div_self hp1_pos.ne']
  have hyoung := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_pos_of_pos hX_pos (-p)).le hX_pos.le hws
  have hgeom : (X ^ (-p)) ^ (1 / (p + 1)) * X ^ (p / (p + 1)) = 1 := by
    rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos,
      show (-p) * (1 / (p + 1)) + p / (p + 1) = 0 by field_simp [hp1_pos.ne']; ring,
      Real.rpow_zero]
  rw [hgeom] at hyoung
  have hX_pow : (1 - s / q) + (s / q) * X ≤ X ^ (s / q) := by
    have hsq_eq : s / q = -p := by dsimp [p]; ring
    have h1_le : 1 - (p / (p + 1)) * X ≤ (1 / (p + 1)) * X ^ (-p) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1_le hp1_pos.le
    rw [hsq_eq]
    have hlhs : (p + 1) * (1 - p / (p + 1) * X) = (1 - (-p)) + (-p) * X := by
      field_simp [hp1_pos.ne']; ring
    have hrhs : (p + 1) * (1 / (p + 1) * X ^ (-p)) = X ^ (-p) := by
      field_simp [hp1_pos.ne']
    linarith
  have hnorm : ∑ x, w x * a x ^ s ≤ X ^ (s / q) := hsum_le.trans hX_pow
  have hS_pos : 0 < ∑ x, w x * a x ^ s := Finset.sum_pos'
    (fun x _ ↦ mul_nonneg (hw x) (Real.rpow_pos_of_pos (ha_pos x) s).le)
    ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (Real.rpow_pos_of_pos (ha_pos x₀) s)⟩
  have hpow := Real.rpow_le_rpow hS_pos.le hnorm (one_div_pos.mpr hs0).le
  have hexp_sq : s / q * (1 / s) = 1 / q := by
    calc s / q * (1 / s) = (s / s) * (1 / q) := by ring
      _ = 1 / q := by rw [div_self hs0.ne', one_mul]
  rw [← Real.rpow_mul hX_pos.le, hexp_sq] at hpow
  have hL : (∑ x, w x * f x ^ s) ^ (1 / s) = Ef * (∑ x, w x * a x ^ s) ^ (1 / s) := by
    have hterm : ∀ x, w x * f x ^ s = Ef ^ s * (w x * a x ^ s) := fun x ↦ by
      dsimp [a]
      rw [Real.div_rpow (hf x).le hEf_pos.le]
      field_simp [hEf_pos.ne', (Real.rpow_pos_of_pos hEf_pos s).ne']
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hEf_pos s).le hS_pos.le,
      ← Real.rpow_mul hEf_pos.le, mul_one_div_cancel hs0.ne', Real.rpow_one]
  have hR : (∑ x, w x * (ρ * f x + (1 - ρ) * Ef) ^ q) ^ (1 / q) = Ef * X ^ (1 / q) := by
    have hterm : ∀ x, w x * (ρ * f x + (1 - ρ) * Ef) ^ q = Ef ^ q * (w x * (ρ * a x + 1 - ρ) ^ q) :=
      fun x ↦ by
        have hrew : ρ * f x + (1 - ρ) * Ef = Ef * (ρ * a x + 1 - ρ) := by
          dsimp [a]; field_simp [hEf_pos.ne']; ring
        rw [hrew, Real.mul_rpow hEf_pos.le (hb_pos x).le]
        ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hEf_pos q).le hX_pos.le,
      ← Real.rpow_mul hEf_pos.le, mul_one_div_cancel hq0.ne, Real.rpow_one]
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left hpow hEf_pos.le

/-! ### Tensorization to Finite Product Spaces (`prodMarkov_claim14_rhc`) -/

private lemma two_term_minkowski_neg {α : Type*} [Fintype α] {u A B : α → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
    (hne : ∃ i₀ : α, 0 < u i₀) {r : ℝ} (hr_neg : r < 0) :
    (∑ i, u i * A i ^ r) ^ (1 / r) + (∑ i, u i * B i ^ r) ^ (1 / r) ≤
      (∑ i, u i * (A i + B i) ^ r) ^ (1 / r) := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hr0 : r ≠ 0 := hr_neg.ne
  have h1mr : 0 < 1 - r := by linarith
  have hAB : ∀ i, 0 < A i + B i := fun i ↦ add_pos (hA i) (hB i)
  set S : ℝ := ∑ i, u i * (A i + B i) ^ r
  have hS_pos : 0 < S := Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (hu i) (Real.rpow_pos_of_pos (hAB i) r).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (Real.rpow_pos_of_pos (hAB i₀) r)⟩
  have hsplit : (∑ i, u i * A i * (A i + B i) ^ (r - 1)) +
      (∑ i, u i * B i * (A i + B i) ^ (r - 1)) = S := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : (A i + B i) * (A i + B i) ^ (r - 1) = (A i + B i) ^ r := by
      rw [← Real.rpow_one_add' (hAB i).le (by linarith : 1 + (r - 1) ≠ 0), add_sub_cancel]
    linear_combination u i * hpow
  have hp : 1 < (1 - r) / (-r) := (one_lt_div (neg_pos.mpr hr_neg)).mpr (by linarith)
  have hpq : Real.HolderConjugate ((1 - r) / (-r)) (1 - r) :=
    Real.holderConjugate_iff.mpr ⟨hp, by field_simp [hr_neg.ne', h1mr.ne']; ring⟩
  have hhold : ∀ C : α → ℝ, (∀ i, 0 < C i) →
      S ^ (-(1 - r) / r) * (∑ i, u i * C i ^ r) ^ (1 / r) ≤
        ∑ i, u i * C i * (A i + B i) ^ (r - 1) := fun C hC ↦ by
    have hi := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
      (f := fun i ↦ (u i * C i * (A i + B i) ^ (r - 1)) ^ ((-r) / (1 - r)))
      (g := fun i ↦ (u i * C i ^ r) ^ (1 / (1 - r))) hpq
      (fun i _ ↦ Real.rpow_nonneg
        (mul_nonneg (mul_nonneg (hu i) (hC i).le) (Real.rpow_nonneg (hAB i).le _)) _)
      (fun i _ ↦ Real.rpow_nonneg (mul_nonneg (hu i) (Real.rpow_nonneg (hC i).le _)) _)
    have hl : ∑ i, (u i * C i * (A i + B i) ^ (r - 1)) ^ ((-r) / (1 - r)) *
        (u i * C i ^ r) ^ (1 / (1 - r)) = S := Finset.sum_congr rfl fun i _ ↦ by
      have hnn1 : 0 ≤ u i * C i := mul_nonneg (hu i) (hC i).le
      rw [Real.mul_rpow hnn1 (Real.rpow_nonneg (hAB i).le _),
        Real.mul_rpow (hu i) (hC i).le, Real.mul_rpow (hu i) (Real.rpow_nonneg (hC i).le _),
        ← Real.rpow_mul (hAB i).le, ← Real.rpow_mul (hC i).le]
      have e1 : (r - 1) * ((-r) / (1 - r)) = r := by field_simp [h1mr.ne']; ring
      have e2 : (-r) / (1 - r) + r * (1 / (1 - r)) = 0 := by field_simp [h1mr.ne']; ring
      have e3 : (-r) / (1 - r) + 1 / (1 - r) = 1 := by field_simp [h1mr.ne']; ring
      rw [e1]
      calc (u i ^ ((-r) / (1 - r)) * C i ^ ((-r) / (1 - r))) * (A i + B i) ^ r *
            (u i ^ (1 / (1 - r)) * C i ^ (r * (1 / (1 - r))))
          = (u i ^ ((-r) / (1 - r)) * u i ^ (1 / (1 - r))) *
              (C i ^ ((-r) / (1 - r)) * C i ^ (r * (1 / (1 - r)))) * (A i + B i) ^ r := by ring
        _ = u i * (A i + B i) ^ r := by
            rw [← Real.rpow_add' (hu i) (by rw [e3]; exact one_ne_zero),
              ← Real.rpow_add (hC i), e3, e2, Real.rpow_one, Real.rpow_zero, mul_one]
    have hr1' : (∑ i, ((u i * C i * (A i + B i) ^ (r - 1)) ^ ((-r) / (1 - r))) ^
        ((1 - r) / (-r))) ^ (1 / ((1 - r) / (-r))) =
        (∑ i, u i * C i * (A i + B i) ^ (r - 1)) ^ ((-r) / (1 - r)) := by
      have hinv : 1 / ((1 - r) / (-r)) = (-r) / (1 - r) := by field_simp [h1mr.ne', hr_neg.ne']
      rw [hinv]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnn : 0 ≤ u i * C i * (A i + B i) ^ (r - 1) :=
        mul_nonneg (mul_nonneg (hu i) (hC i).le) (Real.rpow_nonneg (hAB i).le _)
      rw [← Real.rpow_mul hnn, div_mul_div_cancel₀ h1mr.ne',
        div_self (neg_ne_zero.mpr hr0), Real.rpow_one]
    have hr2' : (∑ i, ((u i * C i ^ r) ^ (1 / (1 - r))) ^ (1 - r)) ^ (1 / (1 - r)) =
        (∑ i, u i * C i ^ r) ^ (1 / (1 - r)) := by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnn : 0 ≤ u i * C i ^ r := mul_nonneg (hu i) (Real.rpow_nonneg (hC i).le _)
      rw [← Real.rpow_mul hnn, one_div_mul_cancel h1mr.ne', Real.rpow_one]
    rw [hl, hr1', hr2'] at hi
    set T₁ : ℝ := ∑ i, u i * C i * (A i + B i) ^ (r - 1)
    set T₂ : ℝ := ∑ i, u i * C i ^ r
    have hT₂_pos : 0 < T₂ := Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (hu i) (Real.rpow_nonneg (hC i).le _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (Real.rpow_pos_of_pos (hC i₀) _)⟩
    have hT₁_pos : 0 < T₁ := Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (mul_nonneg (hu i) (hC i).le) (Real.rpow_nonneg (hAB i).le _))
      ⟨i₀, Finset.mem_univ i₀,
        mul_pos (mul_pos hi₀ (hC i₀)) (Real.rpow_pos_of_pos (hAB i₀) _)⟩
    have hpow := Real.rpow_le_rpow hS_pos.le hi (by positivity : 0 ≤ (1 - r) / (-r))
    have hexp_t2 : (1 / (1 - r)) * ((1 - r) / -r) = 1 / -r := by field_simp [h1mr.ne', hr_neg.ne']
    rw [Real.mul_rpow (Real.rpow_nonneg hT₁_pos.le _) (Real.rpow_nonneg hT₂_pos.le _),
      ← Real.rpow_mul hT₁_pos.le, ← Real.rpow_mul hT₂_pos.le,
      div_mul_div_cancel₀ h1mr.ne', div_self (neg_ne_zero.mpr hr0), Real.rpow_one,
      hexp_t2] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hT₂_pos (1 / r)).le
    rw [mul_assoc, ← Real.rpow_add hT₂_pos,
      show 1 / (-r) + 1 / r = 0 by field_simp [hr_neg.ne']; ring,
      Real.rpow_zero, mul_one] at hmul
    refine hmul.trans_eq' ?_; congr 1; field_simp [hr_neg.ne']
  have h1 := hhold A hA; have h2 := hhold B hB
  have hsum : S ^ (-(1 - r) / r) *
      ((∑ i, u i * A i ^ r) ^ (1 / r) + (∑ i, u i * B i ^ r) ^ (1 / r)) ≤ S := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_pos_of_pos hS_pos ((1 - r) / r)).le
  have hexp0 : (1 - r) / r + -(1 - r) / r = 0 := by field_simp [hr_neg.ne']; ring
  have hexp1 : 1 + (1 - r) / r = 1 / r := by field_simp [hr_neg.ne']; ring
  rw [← mul_assoc, ← Real.rpow_add hS_pos, hexp0, Real.rpow_zero, one_mul,
    ← Real.rpow_add_one' hS_pos.le
      (by rw [add_comm _ 1, hexp1]; exact one_div_ne_zero hr_neg.ne),
    add_comm _ 1, hexp1] at hmul
  exact hmul

private lemma weighted_rpow_sum_comm_neg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → ℝ} {v : κ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hne_u : ∃ i₀ : ι, 0 < u i₀) {H : ι → κ → ℝ} (hH : ∀ i j, 0 < H i j)
    {r : ℝ} (hr_neg : r < 0) :
    ∑ i, u i * (∑ j, v j * H i j ^ r) ^ (1 / r) ≤
      (∑ j, v j * (∑ i, u i * H i j) ^ r) ^ (1 / r) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne_u
  have hr0 : r ≠ 0 := hr_neg.ne
  have ha_pos : ∀ j : κ, 0 < ∑ i, u i * H i j := fun j ↦
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (hu i) (hH i j).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hH i₀ j)⟩
  have h1r0 : (1 / r : ℝ) ≠ 0 := one_div_ne_zero hr0
  have hfin : ∀ s : Finset κ,
      ∑ i, u i * (∑ j ∈ s, v j * H i j ^ r) ^ (1 / r) ≤
        (∑ j ∈ s, v j * (∑ i, u i * H i j) ^ r) ^ (1 / r) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Real.zero_rpow h1r0, mul_zero, Finset.sum_const_zero, le_rfl]
    | insert j₀ s hj₀ ih =>
      simp only [Finset.sum_insert hj₀]
      rcases eq_or_lt_of_le (hv j₀) with hvj0 | hvj0
      · simp only [← hvj0, zero_mul, zero_add]; exact ih
      by_cases hvs : ∃ j₁ ∈ s, 0 < v j₁
      · obtain ⟨j₁, hj₁, hvj1⟩ := hvs
        set A : ι → ℝ := fun i ↦ v j₀ * H i j₀ ^ r
        set B : ι → ℝ := fun i ↦ ∑ j ∈ s, v j * H i j ^ r
        have hA : ∀ i, 0 < A i := fun i ↦ mul_pos hvj0 (Real.rpow_pos_of_pos (hH i j₀) r)
        have hB : ∀ i, 0 < B i := fun i ↦ Finset.sum_pos'
          (fun j _ ↦ mul_nonneg (hv j) (Real.rpow_pos_of_pos (hH i j) r).le)
          ⟨j₁, hj₁, mul_pos hvj1 (Real.rpow_pos_of_pos (hH i j₁) r)⟩
        set P₀ : ℝ := v j₀ * (∑ i, u i * H i j₀) ^ r
        set Ps : ℝ := ∑ j ∈ s, v j * (∑ i, u i * H i j) ^ r
        set Qs : ℝ := ∑ i, u i * B i ^ (1 / r)
        set Q_ins : ℝ := ∑ i, u i * (A i + B i) ^ (1 / r)
        have hP₀_pos : 0 < P₀ := mul_pos hvj0 (Real.rpow_pos_of_pos (ha_pos j₀) r)
        have hPs_pos : 0 < Ps := Finset.sum_pos'
          (fun j _ ↦ mul_nonneg (hv j) (Real.rpow_pos_of_pos (ha_pos j) r).le)
          ⟨j₁, hj₁, mul_pos hvj1 (Real.rpow_pos_of_pos (ha_pos j₁) r)⟩
        have hQs_pos : 0 < Qs := Finset.sum_pos'
          (fun i _ ↦ mul_nonneg (hu i) (Real.rpow_pos_of_pos (hB i) (1 / r)).le)
          ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (Real.rpow_pos_of_pos (hB i₀) (1 / r))⟩
        have hQins_pos : 0 < Q_ins := Finset.sum_pos'
          (fun i _ ↦ mul_nonneg (hu i) (Real.rpow_pos_of_pos (add_pos (hA i) (hB i)) (1 / r)).le)
          ⟨i₀, Finset.mem_univ i₀,
            mul_pos hi₀ (Real.rpow_pos_of_pos (add_pos (hA i₀) (hB i₀)) (1 / r))⟩
        have hQ₀_pow : (∑ i, u i * A i ^ (1 / r)) ^ r = P₀ := by
          have hterm : ∀ i : ι, u i * A i ^ (1 / r) = v j₀ ^ (1 / r) * (u i * H i j₀) := fun i ↦ by
            rw [Real.mul_rpow hvj0.le (Real.rpow_nonneg (hH i j₀).le r),
              ← Real.rpow_mul (hH i j₀).le, mul_one_div_cancel hr0, Real.rpow_one]
            ring
          simp_rw [hterm, ← Finset.mul_sum]
          rw [Real.mul_rpow (Real.rpow_nonneg hvj0.le _) (ha_pos j₀).le,
            ← Real.rpow_mul hvj0.le, one_div_mul_cancel hr0, Real.rpow_one]
        have hm := two_term_minkowski_neg hu hA hB ⟨i₀, hi₀⟩ (one_div_neg.mpr hr_neg)
        rw [one_div_one_div, hQ₀_pow] at hm
        have hPs_le : Ps ≤ Qs ^ r := by
          have hle := Real.rpow_le_rpow_of_nonpos hQs_pos ih hr_neg.le
          rwa [← Real.rpow_mul hPs_pos.le, one_div_mul_cancel hr0, Real.rpow_one] at hle
        have hsum_le : P₀ + Ps ≤ Q_ins ^ r := by linarith
        have hpow := Real.rpow_le_rpow_of_nonpos (add_pos hP₀_pos hPs_pos)
          hsum_le (one_div_nonpos.mpr hr_neg.le)
        rwa [← Real.rpow_mul hQins_pos.le, mul_one_div_cancel hr0, Real.rpow_one] at hpow
      · push Not at hvs
        have hvs0 : ∀ j ∈ s, v j = 0 := fun j hj ↦ le_antisymm (hvs j hj) (hv j)
        have hps0 : ∑ j ∈ s, v j * (∑ i, u i * H i j) ^ r = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [hvs0 j hj]
        have hqs0 : ∀ i, ∑ j ∈ s, v j * H i j ^ r = 0 := fun i ↦
          Finset.sum_eq_zero fun j hj ↦ by simp [hvs0 j hj]
        simp_rw [hps0, hqs0, add_zero]
        have heq : (v j₀ * (∑ i, u i * H i j₀) ^ r) ^ (1 / r) =
            ∑ i, u i * (v j₀ * H i j₀ ^ r) ^ (1 / r) := by
          rw [Real.mul_rpow hvj0.le (Real.rpow_nonneg (ha_pos j₀).le r),
            ← Real.rpow_mul (ha_pos j₀).le, mul_one_div_cancel hr0, Real.rpow_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.mul_rpow hvj0.le (Real.rpow_nonneg (hH i j₀).le r),
            ← Real.rpow_mul (hH i j₀).le, mul_one_div_cancel hr0, Real.rpow_one]
          ring
        exact heq.ge
  exact hfin Finset.univ

private lemma prod_piSplitAt {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {Ω : ι → Type*} (G : ∀ i, Ω i → ℝ) (a : Ω i₀) (b : ∀ j : {j // j ≠ i₀}, Ω j.1) :
    (∏ i : ι, G i ((Equiv.piSplitAt i₀ Ω).symm (a, b) i)) =
      G i₀ a * ∏ j : {j // j ≠ i₀}, G j.1 (b j) := by
  let e := Equiv.piSplitAt i₀ Ω
  have hfst : e.symm (a, b) i₀ = a := congrArg Prod.fst (e.apply_symm_apply (a, b))
  have hsnd : ∀ j : {j // j ≠ i₀}, e.symm (a, b) j.1 = b j :=
    fun j ↦ congrFun (congrArg Prod.snd (e.apply_symm_apply (a, b))) j
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hfst]
  congr 1
  have hsub : (Finset.univ : Finset ι).erase i₀ =
      (Finset.univ : Finset {j // j ≠ i₀}).map (Function.Embedding.subtype _) := by
    ext j; simp [Finset.mem_erase, Finset.mem_map, ne_comm]
  rw [hsub, Finset.prod_map]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Function.Embedding.coe_subtype, hsnd j]

private lemma sum_piSplitAt {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (F : ((i : ι) → Ω i) → ℝ) :
    (∑ x : (i : ι) → Ω i, F x) =
      ∑ a : Ω i₀, ∑ b : (∀ j : {j // j ≠ i₀}, Ω j.1),
        F ((Equiv.piSplitAt i₀ Ω).symm (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.piSplitAt i₀ Ω).symm
    (fun ab ↦ F ((Equiv.piSplitAt i₀ Ω).symm ab)) F fun _ ↦ rfl).symm

private lemma prodMarkov_claim14_rhc_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (_ : Fintype.card ι = n)
      {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
      {μ : ∀ i, Ω i → ℝ} (_ : ∀ i y, 0 ≤ μ i y) (_ : ∀ i, ∑ y, μ i y = 1)
      {ρ lam : ℝ} (_ : 0 < ρ) (_ : ρ < 1) (_ : 0 < lam)
      {f : ((i : ι) → Ω i) → ℝ} (_ : ∀ x, 0 < f x),
      let r : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ * lam)
      let s : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ / lam)
      let q : ℝ := r / (r - 1)
      BooleanFunction.prodMarkovPowerNorm μ s f ≤
        BooleanFunction.prodMarkovPowerNorm μ q
          (BooleanFunction.prodMarkovOp μ (Real.log (1 / ρ)) f)
  | 0, ι, _, _, hn, Ω, _, _, μ, _hμ, _hμ_sum, ρ, lam, hρ0, hρ1, hlam, f, hf => by
    intro r s q
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    have : Unique ((i : ι) → Ω i) :=
      ⟨⟨fun i ↦ isEmptyElim i⟩, fun x ↦ funext fun i ↦ isEmptyElim i⟩
    obtain ⟨_, _, hs0, _, hq0⟩ := claim14_params_spec hρ0 hρ1 hlam
    set t : ℝ := Real.log (1 / ρ)
    have hexp_eq : ∀ g : ((i : ι) → Ω i) → ℝ,
        BooleanFunction.prodMarkovExpect μ g = g default := fun g ↦ by
      rw [BooleanFunction.prodMarkovExpect_def, Finset.univ_unique, Finset.sum_singleton,
        Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    have hop_eq : BooleanFunction.prodMarkovOp μ t f default = f default := by
      rw [BooleanFunction.prodMarkovOp_def, Finset.univ_unique, Finset.sum_singleton,
        BooleanFunction.prodMarkovKernel_def, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rw [BooleanFunction.prodMarkovPowerNorm_of_ne_zero μ hs0.ne',
      BooleanFunction.prodMarkovPowerNorm_of_ne_zero μ hq0.ne,
      hexp_eq, hexp_eq, hop_eq,
      ← Real.rpow_mul (hf default).le, ← Real.rpow_mul (hf default).le,
      mul_one_div_cancel hs0.ne', mul_one_div_cancel hq0.ne, Real.rpow_one]
  | n + 1, ι, _, _, hn, Ω, _, _, μ, hμ, hμ_sum, ρ, lam, hρ0, hρ1, hlam, f, hf => by
    intro r s q
    classical
    obtain ⟨_, _, hs0, _, hq0⟩ := claim14_params_spec hρ0 hρ1 hlam
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hcard_pos : 0 < Fintype.card ι := hn ▸ Nat.succ_pos n
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hcard_pos
    let ι' := {j : ι // j ≠ i₀}
    have hn' : Fintype.card ι' = n := by
      rw [Fintype.card_subtype_compl (fun j : ι ↦ j = i₀), Fintype.card_subtype_eq, hn,
        Nat.add_sub_cancel]
    let Ω' : ι' → Type _ := fun j ↦ Ω j.1
    let μ' : ∀ j, Ω' j → ℝ := fun j ↦ μ j.1
    have hμ' : ∀ j y, 0 ≤ μ' j y := fun j y ↦ hμ j.1 y
    have hμ'_sum : ∀ j, ∑ y, μ' j y = 1 := fun j ↦ hμ_sum j.1
    set e := Equiv.piSplitAt i₀ Ω
    set t : ℝ := Real.log (1 / ρ)
    have ht_nn : 0 ≤ t := Real.log_nonneg ((one_le_div hρ0).mpr hρ1.le)
    have hexp_t : Real.exp (-t) = ρ := by
      dsimp [t]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hρ0]
    set u₀ : Ω i₀ → ℝ := μ i₀
    set v' : ((j : ι') → Ω' j) → ℝ := fun b ↦ ∏ j : ι', μ' j (b j)
    have hu₀ : ∀ a, 0 ≤ u₀ a := hμ i₀
    have hu₀_sum : ∑ a, u₀ a = 1 := hμ_sum i₀
    have hv' : ∀ b, 0 ≤ v' b := fun b ↦ Finset.prod_nonneg fun j _ ↦ hμ' j (b j)
    have hne_u₀ : ∃ a₀ : Ω i₀, 0 < u₀ a₀ := by
      by_contra! hle
      have h0 : ∑ a, u₀ a = 0 := Finset.sum_eq_zero fun a _ ↦ le_antisymm (hle a) (hu₀ a)
      linarith
    have hne_v' : ∃ b₀ : (∀ j : ι', Ω' j), 0 < v' b₀ := by
      have hv'_sum : ∑ b, v' b = 1 := by dsimp [v']; rw [← Fintype.prod_sum]; simp [hμ'_sum]
      by_contra! hle
      have h0 : ∑ b, v' b = 0 := Finset.sum_eq_zero fun b _ ↦ le_antisymm (hle b) (hv' b)
      linarith
    set g₁ : Ω i₀ → (∀ j : ι', Ω' j) → ℝ := fun a b ↦
      ρ * f (e.symm (a, b)) + (1 - ρ) * ∑ c : Ω i₀, u₀ c * f (e.symm (c, b))
    have hg₁_pos : ∀ a b, 0 < g₁ a b := fun a b ↦ by
      have hsum_nn : 0 ≤ ∑ c : Ω i₀, u₀ c * f (e.symm (c, b)) :=
        Finset.sum_nonneg fun c _ ↦ mul_nonneg (hu₀ c) (hf _).le
      dsimp [g₁]
      linarith [mul_pos hρ0 (hf (e.symm (a, b))), mul_nonneg h1ρ.le hsum_nn]
    set g₂ : Ω i₀ → (∀ j : ι', Ω' j) → ℝ := fun a b ↦
      BooleanFunction.prodMarkovOp μ' t (fun d ↦ g₁ a d) b
    have hg₂_pos : ∀ a b, 0 < g₂ a b :=
      fun a b ↦ BooleanFunction.prodMarkovOp_pos hμ' hμ'_sum ht_nn (hg₁_pos a) b
    have hg₂_eq : ∀ a b, g₂ a b = BooleanFunction.prodMarkovOp μ t f (e.symm (a, b)) := by
      intro a b
      rw [BooleanFunction.prodMarkovOp_def, sum_piSplitAt i₀]
      have hfst : e.symm (a, b) i₀ = a := congrArg Prod.fst (e.apply_symm_apply (a, b))
      have hsnd : ∀ j : ι', e.symm (a, b) j.1 = b j :=
        fun j ↦ congrFun (congrArg Prod.snd (e.apply_symm_apply (a, b))) j
      have hker : ∀ (c : Ω i₀) (d : (j : ι') → Ω j.1),
          BooleanFunction.prodMarkovKernel μ t ((Equiv.piSplitAt i₀ Ω).symm (a, b))
            ((Equiv.piSplitAt i₀ Ω).symm (c, d)) =
          BooleanFunction.prodMarkovSiteKernel μ t i₀ a c *
            BooleanFunction.prodMarkovKernel μ' t b d := fun c d ↦ by
        rw [BooleanFunction.prodMarkovKernel_def, BooleanFunction.prodMarkovSiteKernel_def,
          BooleanFunction.prodMarkovKernel_def,
          prod_piSplitAt i₀ (fun i y ↦
            Real.exp (-t) * (if y = e.symm (a, b) i then 1 else 0) +
              (1 - Real.exp (-t)) * μ i y) c d, hfst]
        congr 1; simp_rw [hsnd]; rfl
      dsimp [e] at hker ⊢; simp_rw [hker]; dsimp [g₂, g₁]
      simp_rw [BooleanFunction.prodMarkovOp_def, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hpull : ∑ c : Ω i₀, BooleanFunction.prodMarkovSiteKernel μ t i₀ a c *
            BooleanFunction.prodMarkovKernel μ' t b d *
            f ((Equiv.piSplitAt i₀ Ω).symm (c, d)) =
          BooleanFunction.prodMarkovKernel μ' t b d *
            ∑ c : Ω i₀, BooleanFunction.prodMarkovSiteKernel μ t i₀ a c *
              f ((Equiv.piSplitAt i₀ Ω).symm (c, d)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hpull]; congr 1
      have hterm : ∀ c : Ω i₀,
          BooleanFunction.prodMarkovSiteKernel μ t i₀ a c *
            f ((Equiv.piSplitAt i₀ Ω).symm (c, d)) =
          ρ * (if c = a then f ((Equiv.piSplitAt i₀ Ω).symm (c, d)) else 0) +
            (1 - ρ) * (u₀ c * f ((Equiv.piSplitAt i₀ Ω).symm (c, d))) := fun c ↦ by
        rw [BooleanFunction.prodMarkovSiteKernel_def, hexp_t]; dsimp [u₀]
        by_cases hca : c = a <;> simp [hca] <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rfl
    have hstep1 : ∀ b, (∑ a, u₀ a * f (e.symm (a, b)) ^ s) ^ (1 / s) ≤
        (∑ a, u₀ a * g₁ a b ^ q) ^ (1 / q) := fun b ↦
      single_site_claim14_rhc hu₀ hu₀_sum (fun a ↦ hf (e.symm (a, b))) hρ0 hρ1 hlam
    have hstep2 : (∑ b, v' b * ∑ a, u₀ a * f (e.symm (a, b)) ^ s) ^ (1 / s) ≤
        (∑ b, v' b * ((∑ a, u₀ a * g₁ a b ^ q) ^ (1 / q)) ^ s) ^ (1 / s) := by
      have hterm : ∀ b, ((∑ a, u₀ a * f (e.symm (a, b)) ^ s) ^ (1 / s)) ^ s =
          ∑ a, u₀ a * f (e.symm (a, b)) ^ s := fun b ↦ by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun a _ ↦
          mul_nonneg (hu₀ a) (Real.rpow_pos_of_pos (hf _) s).le),
          one_div_mul_cancel hs0.ne', Real.rpow_one]
      have hs1_pos : ∀ b, 0 < (∑ a, u₀ a * f (e.symm (a, b)) ^ s) ^ (1 / s) := fun b ↦ by
        obtain ⟨a₀, ha₀⟩ := hne_u₀
        exact Real.rpow_pos_of_pos (Finset.sum_pos'
          (fun a _ ↦ mul_nonneg (hu₀ a) (Real.rpow_pos_of_pos (hf _) s).le)
          ⟨a₀, Finset.mem_univ a₀, mul_pos ha₀ (Real.rpow_pos_of_pos (hf _) s)⟩) _
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hv' b)
        (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hu₀ a) (Real.rpow_pos_of_pos (hf _) s).le))
        (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
          ((hterm b) ▸ Real.rpow_le_rpow (hs1_pos b).le (hstep1 b) hs0.le) (hv' b))
        (by positivity)
    have hstep3 : (∑ b, v' b * ((∑ a, u₀ a * g₁ a b ^ q) ^ (1 / q)) ^ s) ^ (1 / s) ≤
        (∑ a, u₀ a * ((∑ b, v' b * g₁ a b ^ s) ^ (1 / s)) ^ q) ^ (1 / q) := by
      set H : Ω i₀ → (∀ j : ι', Ω' j) → ℝ := fun a b ↦ g₁ a b ^ q
      have hH_pos : ∀ a b, 0 < H a b := fun a b ↦ Real.rpow_pos_of_pos (hg₁_pos a b) q
      set r' : ℝ := s / q
      have hr'_neg : r' < 0 := div_neg_of_pos_of_neg hs0 hq0
      have hcomm := weighted_rpow_sum_comm_neg hu₀ hv' hne_u₀ hH_pos hr'_neg
      have hlhs_rew : ∀ b, ((∑ a, u₀ a * g₁ a b ^ q) ^ (1 / q)) ^ s =
          (∑ a, u₀ a * H a b) ^ r' := fun b ↦ by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hu₀ a) (hH_pos a b).le),
          one_div_mul_eq_div]
      have hrhs_rew : ∀ a, ((∑ b, v' b * g₁ a b ^ s) ^ (1 / s)) ^ q =
          (∑ b, v' b * H a b ^ r') ^ (1 / r') := fun a ↦ by
        have hHr : ∀ b, H a b ^ r' = g₁ a b ^ s := fun b ↦ by
          rw [← Real.rpow_mul (hg₁_pos a b).le, mul_div_cancel₀ _ hq0.ne]
        simp_rw [hHr]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun b _ ↦
          mul_nonneg (hv' b) (Real.rpow_pos_of_pos (hg₁_pos a b) s).le)]
        congr 1; dsimp [r']; field_simp [hs0.ne', hq0.ne]
      simp_rw [hlhs_rew]
      rw [show (∑ a, u₀ a * ((∑ b, v' b * g₁ a b ^ s) ^ (1 / s)) ^ q) =
          ∑ a, u₀ a * (∑ b, v' b * H a b ^ r') ^ (1 / r') from
        Finset.sum_congr rfl fun a _ ↦ by rw [hrhs_rew a]]
      obtain ⟨a₀, ha₀⟩ := hne_u₀; obtain ⟨b₀, hb₀⟩ := hne_v'
      have hpos_r : 0 < (∑ a, u₀ a * (∑ b, v' b * H a b ^ r') ^ (1 / r')) :=
        Finset.sum_pos' (fun a _ ↦ mul_nonneg (hu₀ a) (Real.rpow_nonneg
          (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hv' b)
            (Real.rpow_pos_of_pos (hH_pos a b) r').le) _))
          ⟨a₀, Finset.mem_univ a₀, mul_pos ha₀ (Real.rpow_pos_of_pos
            (Finset.sum_pos' (fun b _ ↦ mul_nonneg (hv' b)
              (Real.rpow_pos_of_pos (hH_pos a₀ b) r').le)
              ⟨b₀, Finset.mem_univ b₀, mul_pos hb₀ (Real.rpow_pos_of_pos (hH_pos a₀ b₀) r')⟩)
            _)⟩
      have hpow := Real.rpow_le_rpow_of_nonpos hpos_r hcomm (one_div_nonpos.mpr hq0.le)
      rw [← Real.rpow_mul (Finset.sum_nonneg fun b _ ↦
        mul_nonneg (hv' b) (Real.rpow_pos_of_pos (Finset.sum_pos'
          (fun a _ ↦ mul_nonneg (hu₀ a) (hH_pos a b).le)
          ⟨a₀, Finset.mem_univ a₀, mul_pos ha₀ (hH_pos a₀ b)⟩) r').le)] at hpow
      have hexp_rq : 1 / r' * (1 / q) = 1 / s := by
        calc 1 / r' * (1 / q) = 1 / (r' * q) := by rw [one_div_mul_one_div]
          _ = 1 / s := by dsimp [r']; rw [div_mul_cancel₀ _ hq0.ne]
      rwa [hexp_rq] at hpow
    have hstep4 : (∑ a, u₀ a * ((∑ b, v' b * g₁ a b ^ s) ^ (1 / s)) ^ q) ^ (1 / q) ≤
        (∑ a, u₀ a * ∑ b, v' b * g₂ a b ^ q) ^ (1 / q) := by
      have hih : ∀ a, (∑ b, v' b * g₁ a b ^ s) ^ (1 / s) ≤
          (∑ b, v' b * g₂ a b ^ q) ^ (1 / q) := fun a ↦ by
        have hcall := prodMarkov_claim14_rhc_aux n hn' hμ' hμ'_sum hρ0 hρ1 hlam (hg₁_pos a)
        dsimp only at hcall
        rwa [BooleanFunction.prodMarkovPowerNorm_of_ne_zero μ' hs0.ne',
          BooleanFunction.prodMarkovPowerNorm_of_ne_zero μ' hq0.ne,
          BooleanFunction.prodMarkovExpect_def, BooleanFunction.prodMarkovExpect_def] at hcall
      obtain ⟨b₀, hb₀⟩ := hne_v'
      have ht1_pos : ∀ a, 0 < (∑ b, v' b * g₁ a b ^ s) ^ (1 / s) := fun a ↦
        Real.rpow_pos_of_pos (Finset.sum_pos'
          (fun b _ ↦ mul_nonneg (hv' b) (Real.rpow_pos_of_pos (hg₁_pos a b) s).le)
          ⟨b₀, Finset.mem_univ b₀, mul_pos hb₀ (Real.rpow_pos_of_pos (hg₁_pos a b₀) s)⟩) _
      have hterm : ∀ a, ((∑ b, v' b * g₂ a b ^ q) ^ (1 / q)) ^ q =
          ∑ b, v' b * g₂ a b ^ q := fun a ↦ by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun b _ ↦
          mul_nonneg (hv' b) (Real.rpow_pos_of_pos (hg₂_pos a b) q).le),
          one_div_mul_cancel hq0.ne, Real.rpow_one]
      have hsum_le : ∑ a, u₀ a * ∑ b, v' b * g₂ a b ^ q ≤
          ∑ a, u₀ a * ((∑ b, v' b * g₁ a b ^ s) ^ (1 / s)) ^ q :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          ((hterm a) ▸ Real.rpow_le_rpow_of_nonpos (ht1_pos a) (hih a) hq0.le) (hu₀ a)
      obtain ⟨a₀, ha₀⟩ := hne_u₀
      exact Real.rpow_le_rpow_of_nonpos (Finset.sum_pos'
        (fun a _ ↦ mul_nonneg (hu₀ a) (Finset.sum_nonneg fun b _ ↦
          mul_nonneg (hv' b) (Real.rpow_pos_of_pos (hg₂_pos a b) q).le))
        ⟨a₀, Finset.mem_univ a₀, mul_pos ha₀ (Finset.sum_pos'
          (fun b _ ↦ mul_nonneg (hv' b) (Real.rpow_pos_of_pos (hg₂_pos a₀ b) q).le)
          ⟨b₀, Finset.mem_univ b₀, mul_pos hb₀ (Real.rpow_pos_of_pos (hg₂_pos a₀ b₀) q)⟩)⟩)
        hsum_le (one_div_nonpos.mpr hq0.le)
    have hlhs_eq : BooleanFunction.prodMarkovPowerNorm μ s f =
        (∑ b, v' b * ∑ a, u₀ a * f (e.symm (a, b)) ^ s) ^ (1 / s) := by
      rw [BooleanFunction.prodMarkovPowerNorm_of_ne_zero μ hs0.ne',
        BooleanFunction.prodMarkovExpect_def, sum_piSplitAt i₀, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [prod_piSplitAt i₀ μ a b]; dsimp [u₀, v']; ring
    have hrhs_eq : BooleanFunction.prodMarkovPowerNorm μ q
        (BooleanFunction.prodMarkovOp μ t f) =
        (∑ a, u₀ a * ∑ b, v' b * g₂ a b ^ q) ^ (1 / q) := by
      rw [BooleanFunction.prodMarkovPowerNorm_of_ne_zero μ hq0.ne,
        BooleanFunction.prodMarkovExpect_def, sum_piSplitAt i₀]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [prod_piSplitAt i₀ μ a b, hg₂_eq a b]; dsimp [u₀, v']; ring
    rw [hlhs_eq, hrhs_eq]
    exact hstep2.trans (hstep3.trans hstep4)

/-- Tensorized two-exponent reverse hypercontractivity for the product Markov semigroup at
time `t = log (1 / ρ)` (`ρ ∈ (0, 1)`, `λ > 0`), with exponents
`r = 2(1 - ρ) / (2 - ρ + ρ λ)`, `s = 2(1 - ρ) / (2 - ρ + ρ / λ)`, and `q = r / (r - 1)`. -/
theorem prodMarkov_claim14_rhc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    {μ : ∀ i, Ω i → ℝ} (hμ : ∀ i y, 0 ≤ μ i y) (hμ_sum : ∀ i, ∑ y, μ i y = 1)
    {ρ lam : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam)
    {f : ((i : ι) → Ω i) → ℝ} (hf : ∀ x, 0 < f x) :
    let r : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ * lam)
    let s : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ / lam)
    let q : ℝ := r / (r - 1)
    BooleanFunction.prodMarkovPowerNorm μ s f ≤
      BooleanFunction.prodMarkovPowerNorm μ q
        (BooleanFunction.prodMarkovOp μ (Real.log (1 / ρ)) f) :=
  prodMarkov_claim14_rhc_aux (Fintype.card ι) rfl hμ hμ_sum hρ0 hρ1 hlam hf

private lemma two_set_claim14_rpow {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) {ρ lam : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam)
    (A B : Finset (ι → Fin N)) :
    let r : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ * lam)
    let s : ℝ := 2 * (1 - ρ) / (2 - ρ + ρ / lam)
    ((A.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ (1 / r) *
      ((B.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ (1 / s) ≤
      uniformAvg (fun x ↦ if x ∈ A then rhoCorrProb ρ x (fun y _ ↦ y ∈ B) else 0) := by
  intro r s
  obtain ⟨hr0, hr1, hs0, _, _⟩ := claim14_params_spec hρ0 hρ1 hlam
  refine two_set_rpow_of_prodMarkov hN hρ0 hρ1.le hr0 hr1 hs0 A B fun g hg ↦ ?_
  let μ : ι → Fin N → ℝ := fun _ _ ↦ (1 : ℝ) / (N : ℝ)
  have hμ : ∀ i y, 0 ≤ μ i y := fun _ _ ↦ by dsimp [μ]; positivity
  have hμ_sum : ∀ i, ∑ y : Fin N, μ i y = 1 := fun _ ↦ by
    dsimp [μ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne')]
  exact prodMarkov_claim14_rhc hμ hμ_sum hρ0 hρ1 hlam hg

/-! ### Unconditional Claim 14, Corollary 15, and Claim 16 -/

private lemma card_fin_fun_le_one {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (A : Finset (ι → Fin N)) :
    (A.card : ℝ) / (N : ℝ) ^ Fintype.card ι ≤ 1 := by
  classical
  rw [div_le_one (by positivity)]
  have hcard : A.card ≤ (Finset.univ : Finset (ι → Fin N)).card := Finset.card_le_univ A
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard
  exact_mod_cast hcard

private lemma eq_univ_of_measure_one {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) (A : Finset (ι → Fin N))
    (hA : (A.card : ℝ) / (N : ℝ) ^ Fintype.card ι = 1) :
    A = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Fintype.card_fun, Fintype.card_fin]
  have hden : (0 : ℝ) < (N : ℝ) ^ Fintype.card ι := by positivity
  exact_mod_cast (div_eq_one_iff_eq hden.ne').mp hA

/-- **Claim 14** (Section 2.1, quoting Mossel–Oleszkiewicz–Sen 2013 Proposition 9.2):
for `A, B ⊆ [N]^k` with measures `exp (-a^2 / 2)` and `exp (-b^2 / 2)` (`a, b ≥ 0`) and
`ρ ∈ (0, 1)`,
`Pr_{x, (y, J) ~ N_ρ(x)}[x ∈ A, y ∈ B] ≥
  exp (-((2 - ρ)(a^2 + b^2))/(4(1 - ρ)) - ρ a b / (2(1 - ρ)))`. -/
theorem claim14 {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) {ρ a b : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (A B : Finset (ι → Fin N))
    (hA : (A.card : ℝ) / (N : ℝ) ^ Fintype.card ι = Real.exp (-(a ^ 2) / 2))
    (hB : (B.card : ℝ) / (N : ℝ) ^ Fintype.card ι = Real.exp (-(b ^ 2) / 2)) :
    Real.exp (-((2 - ρ) * (a ^ 2 + b ^ 2)) / (4 * (1 - ρ)) -
        ρ * a * b / (2 * (1 - ρ))) ≤
      uniformAvg (fun x ↦ if x ∈ A then rhoCorrProb ρ x (fun y _ ↦ y ∈ B) else 0) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hA_univ := eq_univ_of_measure_one hN A (by simpa using hA)
    have hrw := uniformAvg_rhoCorrProb_univ_right hN ρ B
    rw [hA_univ, uniformAvg_rhoCorrProb_symm hρ0 Finset.univ B, hrw, hB]
    apply Real.exp_le_exp.mpr
    have hdiff : -(b ^ 2) / 2 - (-((2 - ρ) * (0 ^ 2 + b ^ 2)) / (4 * (1 - ρ)) -
        ρ * 0 * b / (2 * (1 - ρ))) = ρ * b ^ 2 / (4 * (1 - ρ)) := by
      field_simp [h1ρ.ne']; ring
    linarith [show 0 ≤ ρ * b ^ 2 / (4 * (1 - ρ)) by positivity]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have hB_univ := eq_univ_of_measure_one hN B (by simpa using hB)
      rw [hB_univ, uniformAvg_rhoCorrProb_univ_right hN ρ A, hA]
      apply Real.exp_le_exp.mpr
      have hdiff : -(a ^ 2) / 2 - (-((2 - ρ) * (a ^ 2 + 0 ^ 2)) / (4 * (1 - ρ)) -
          ρ * a * 0 / (2 * (1 - ρ))) = ρ * a ^ 2 / (4 * (1 - ρ)) := by
        field_simp [h1ρ.ne']; ring
      linarith [show 0 ≤ ρ * a ^ 2 / (4 * (1 - ρ)) by positivity]
    · set lam : ℝ := b / a
      have hmain := two_set_claim14_rpow hN hρ0 hρ1 (div_pos hb_pos ha_pos) A B
      dsimp only at hmain
      rw [hA, hB, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at hmain
      refine le_trans (le_of_eq ?_) hmain
      congr 1; field_simp [ha_pos.ne', hb_pos.ne', h1ρ.ne']; ring

/-- **Corollary 15** (Section 2.1, Appendix A): for `A, B ⊆ [N]^k` with `|A| ≥ |B|` and
`ρ ∈ (0, 1)`,
`Pr[x ∈ A, y ∈ B] ≥ μ(A)^{1 + ρ / (2(1 - ρ))} * μ(B)^{1 + 3ρ / (2(1 - ρ))}`. -/
theorem corollary15 {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (A B : Finset (ι → Fin N)) (hAB : B.card ≤ A.card) :
    ((A.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ (1 + ρ / (2 * (1 - ρ))) *
      ((B.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ (1 + 3 * ρ / (2 * (1 - ρ))) ≤
      uniformAvg (fun x ↦ if x ∈ A then rhoCorrProb ρ x (fun y _ ↦ y ∈ B) else 0) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  rcases eq_or_ne B.card 0 with hB0 | hBne
  · have hpos_exp : 0 < 1 + 3 * ρ / (2 * (1 - ρ)) := by positivity
    rw [hB0, Nat.cast_zero, zero_div, Real.zero_rpow hpos_exp.ne', mul_zero,
      uniformAvg_eq_div_univ]
    refine div_nonneg (Finset.sum_nonneg fun x _ ↦ ?_) (Nat.cast_nonneg _)
    split_ifs
    · rw [rhoCorrProb_eq]
      exact Finset.sum_nonneg fun J _ ↦ Finset.sum_nonneg fun y _ ↦ by
        split_ifs; exacts [rhoCorrWeight_nonneg hρ0.le hρ1.le x y J, le_rfl]
    · exact le_rfl
  · set μA : ℝ := (A.card : ℝ) / (N : ℝ) ^ Fintype.card ι
    set μB : ℝ := (B.card : ℝ) / (N : ℝ) ^ Fintype.card ι
    have hB_pos : 0 < μB := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hBne)) (by positivity)
    have hA_pos : 0 < μA :=
      lt_of_lt_of_le hB_pos (div_le_div_of_nonneg_right (Nat.cast_le.mpr hAB) (by positivity))
    have hlogA_le : Real.log μA ≤ 0 := Real.log_nonpos hA_pos.le (card_fin_fun_le_one hN A)
    have hlogB_le : Real.log μB ≤ 0 := Real.log_nonpos hB_pos.le (card_fin_fun_le_one hN B)
    set a : ℝ := Real.sqrt (-2 * Real.log μA)
    set b : ℝ := Real.sqrt (-2 * Real.log μB)
    have ha2 : a ^ 2 = -2 * Real.log μA := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = -2 * Real.log μB := Real.sq_sqrt (by linarith)
    have hA_exp : μA = Real.exp (-(a ^ 2) / 2) := by
      rw [ha2, show -(-2 * Real.log μA) / 2 = Real.log μA by ring, Real.exp_log hA_pos]
    have hB_exp : μB = Real.exp (-(b ^ 2) / 2) := by
      rw [hb2, show -(-2 * Real.log μB) / 2 = Real.log μB by ring, Real.exp_log hB_pos]
    have h14 := claim14 hN hρ0 hρ1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) A B hA_exp hB_exp
    have hab : a ≤ b := by
      have hsq : a ^ 2 ≤ b ^ 2 := by
        rw [ha2, hb2]
        linarith [Real.log_le_log hB_pos
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hAB) (by positivity))]
      nlinarith [Real.sqrt_nonneg (-2 * Real.log μA), Real.sqrt_nonneg (-2 * Real.log μB)]
    have hcross : a * b ≤ b ^ 2 := by nlinarith [Real.sqrt_nonneg (-2 * Real.log μB)]
    have hexp_le :
        -(a ^ 2) / 2 * (1 + ρ / (2 * (1 - ρ))) + -(b ^ 2) / 2 * (1 + 3 * ρ / (2 * (1 - ρ))) ≤
          -((2 - ρ) * (a ^ 2 + b ^ 2)) / (4 * (1 - ρ)) - ρ * a * b / (2 * (1 - ρ)) := by
      have hdiff :
          (-((2 - ρ) * (a ^ 2 + b ^ 2)) / (4 * (1 - ρ)) - ρ * a * b / (2 * (1 - ρ))) -
            (-(a ^ 2) / 2 * (1 + ρ / (2 * (1 - ρ))) +
              -(b ^ 2) / 2 * (1 + 3 * ρ / (2 * (1 - ρ)))) =
            ρ * (b ^ 2 - a * b) / (2 * (1 - ρ)) := by
        field_simp [h1ρ.ne']; ring
      linarith [div_nonneg (mul_nonneg hρ0.le (sub_nonneg.mpr hcross))
        (by linarith : 0 ≤ 2 * (1 - ρ))]
    change μA ^ (1 + ρ / (2 * (1 - ρ))) * μB ^ (1 + 3 * ρ / (2 * (1 - ρ))) ≤ _
    rw [hA_exp, hB_exp, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    exact (Real.exp_le_exp.mpr hexp_le).trans h14

/-- **Claim 16** (Section 2.1, non-strict form valid for all `η ≥ 0`). -/
theorem claim16_le {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) (G : Finset (ι → Fin N)) {ν η : ℝ}
    (hν : (G.card : ℝ) / (N : ℝ) ^ Fintype.card ι = ν) (hν_pos : 0 < ν) (hη : 0 ≤ η) :
    ((cfilter Finset.univ fun w : ι → Fin N ↦
        rhoCorrProb (3 / 4) w (fun v _ ↦ v ∈ G) ≤ η).card : ℝ) /
        (N : ℝ) ^ Fintype.card ι ≤
      ν ^ (-(11 : ℝ) / 9) * η ^ ((2 : ℝ) / 9) := by
  set L : Finset (ι → Fin N) :=
    cfilter Finset.univ fun w : ι → Fin N ↦ rhoCorrProb (3 / 4) w (fun v _ ↦ v ∈ G) ≤ η
  set μL : ℝ := (L.card : ℝ) / (N : ℝ) ^ Fintype.card ι
  rcases eq_or_lt_of_le (by positivity : 0 ≤ μL) with h0 | hμL_pos
  · rw [← h0]; exact mul_nonneg (Real.rpow_pos_of_pos hν_pos _).le (Real.rpow_nonneg hη _)
  · have hμL_le_one : μL ≤ 1 := card_fin_fun_le_one hN L
    have hν_le_one : ν ≤ 1 := hν ▸ card_fin_fun_le_one hN G
    have he1 : (1 + (3 / 4 : ℝ) / (2 * (1 - 3 / 4))) = (5 : ℝ) / 2 := by norm_num
    have he2 : (1 + 3 * (3 / 4 : ℝ) / (2 * (1 - 3 / 4))) = (11 : ℝ) / 2 := by norm_num
    have hlow : μL ^ ((11 : ℝ) / 2) * ν ^ ((11 : ℝ) / 2) ≤
        uniformAvg (fun w ↦ if w ∈ L then rhoCorrProb (3 / 4) w (fun v _ ↦ v ∈ G) else 0) := by
      rcases le_total G.card L.card with hGL | hLG
      · have h := corollary15 hN (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
          L G hGL
        rw [he1, he2, hν] at h
        exact (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hμL_pos hμL_le_one (by norm_num))
          (Real.rpow_pos_of_pos hν_pos _).le).trans h
      · have h := corollary15 hN (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
          G L hLG
        rw [he1, he2, hν, uniformAvg_rhoCorrProb_symm (by norm_num) G L] at h
        calc μL ^ ((11 : ℝ) / 2) * ν ^ ((11 : ℝ) / 2)
            = ν ^ ((11 : ℝ) / 2) * μL ^ ((11 : ℝ) / 2) := mul_comm _ _
          _ ≤ ν ^ ((5 : ℝ) / 2) * μL ^ ((11 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_ge hν_pos hν_le_one (by norm_num))
                (Real.rpow_pos_of_pos hμL_pos _).le
          _ ≤ _ := h
    have hcomb : μL ^ ((11 : ℝ) / 2) * ν ^ ((11 : ℝ) / 2) ≤ μL * η :=
      hlow.trans (uniformAvg_rhoCorrProb_le_mul (3 / 4) G L fun _ hw ↦ (mem_cfilter.mp hw).2)
    have hpow9 : μL ^ ((9 : ℝ) / 2) * ν ^ ((11 : ℝ) / 2) ≤ η := by
      have hfactor : μL * (μL ^ ((9 : ℝ) / 2) * ν ^ ((11 : ℝ) / 2)) ≤ μL * η := by
        calc μL * (μL ^ ((9 : ℝ) / 2) * ν ^ ((11 : ℝ) / 2))
            = (μL ^ (1 : ℝ) * μL ^ ((9 : ℝ) / 2)) * ν ^ ((11 : ℝ) / 2) := by
              rw [Real.rpow_one, mul_assoc]
          _ = μL ^ ((11 : ℝ) / 2) * ν ^ ((11 : ℝ) / 2) := by
              rw [← Real.rpow_add hμL_pos, show (1 : ℝ) + (9 : ℝ) / 2 = (11 : ℝ) / 2 by norm_num]
          _ ≤ μL * η := hcomb
      exact le_of_mul_le_mul_left hfactor hμL_pos
    have hle_div : μL ^ ((9 : ℝ) / 2) ≤ ν ^ (-((11 : ℝ) / 2)) * η := by
      rw [Real.rpow_neg hν_pos.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hν_pos _)]
      exact hpow9
    have hrpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hμL_pos _).le hle_div
      (by norm_num : (0 : ℝ) ≤ 2 / 9)
    rw [← Real.rpow_mul hμL_pos.le, show ((9 : ℝ) / 2) * (2 / 9) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (Real.rpow_pos_of_pos hν_pos _).le hη, ← Real.rpow_mul hν_pos.le,
      show (-((11 : ℝ) / 2)) * (2 / 9) = -(11 : ℝ) / 9 by norm_num] at hrpow
    exact hrpow

/-- **Claim 16** (Section 2.1, strict bound for `η ∈ (0, 1)`):
for `G ⊆ [N]^k` of measure `ν > 0` and `η ∈ (0, 1)`, the lonely set
`L = {w | Pr_{(v, J) ~ N_{3/4}(w)}[v ∈ G] ≤ η}` has measure `< ν ^ (-11 / 9) * η ^ (2 / 9)`. -/
theorem claim16 {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) (G : Finset (ι → Fin N)) {ν η : ℝ}
    (hν : (G.card : ℝ) / (N : ℝ) ^ Fintype.card ι = ν) (hν_pos : 0 < ν)
    (hη0 : 0 < η) (hη1 : η < 1) :
    ((cfilter Finset.univ fun w : ι → Fin N ↦
        rhoCorrProb (3 / 4) w (fun v _ ↦ v ∈ G) ≤ η).card : ℝ) /
        (N : ℝ) ^ Fintype.card ι <
      ν ^ (-(11 : ℝ) / 9) * η ^ ((2 : ℝ) / 9) := by
  set L : Finset (ι → Fin N) :=
    cfilter Finset.univ fun w : ι → Fin N ↦ rhoCorrProb (3 / 4) w (fun v _ ↦ v ∈ G) ≤ η
  set μL : ℝ := (L.card : ℝ) / (N : ℝ) ^ Fintype.card ι
  have hμL_le_one : μL ≤ 1 := card_fin_fun_le_one hN L
  have hν_le_one : ν ≤ 1 := hν ▸ card_fin_fun_le_one hN G
  rcases eq_or_lt_of_le (by positivity : 0 ≤ μL) with h0 | hμL_pos
  · rw [← h0]; exact mul_pos (Real.rpow_pos_of_pos hν_pos _) (Real.rpow_pos_of_pos hη0 _)
  · rcases eq_or_lt_of_le hν_le_one with hν1 | hν_lt
    · exfalso
      have hG_univ := eq_univ_of_measure_one hN G (by rw [hν, hν1])
      have hL_empty : L = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        have hw' := (mem_cfilter.mp hw).2
        have h1 : rhoCorrProb (3 / 4) w (fun v _ ↦ v ∈ G) = 1 := by
          rw [rhoCorrProb_eq, hG_univ]; simp_rw [Finset.mem_univ, reduceIte]
          exact sum_rhoCorrWeight hN (3 / 4) w
        linarith
      have hL0 : μL = 0 := by dsimp [μL]; rw [hL_empty, Finset.card_empty, Nat.cast_zero, zero_div]
      linarith
    · rcases lt_trichotomy (ν ^ ((11 : ℝ) / 2)) η with hη_gt | hη_eq | hη_lt
      · have hrhs_gt : 1 < ν ^ (-(11 : ℝ) / 9) * η ^ ((2 : ℝ) / 9) := by
          have h1 : (ν ^ ((11 : ℝ) / 2)) ^ ((2 : ℝ) / 9) < η ^ ((2 : ℝ) / 9) :=
            Real.rpow_lt_rpow (Real.rpow_pos_of_pos hν_pos _).le hη_gt (by norm_num)
          have hmul := mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hν_pos (-(11 : ℝ) / 9))
          have hlhs_one : ν ^ (-(11 : ℝ) / 9) * (ν ^ ((11 : ℝ) / 2)) ^ ((2 : ℝ) / 9) = 1 := by
            rw [← Real.rpow_mul hν_pos.le, ← Real.rpow_add hν_pos,
              show -(11 : ℝ) / 9 + 11 / 2 * (2 / 9) = 0 by norm_num, Real.rpow_zero]
          rwa [hlhs_one] at hmul
        exact hμL_le_one.trans_lt hrhs_gt
      · have hη_lt_ν : η < ν := by
          rw [← hη_eq]
          simpa using Real.rpow_lt_rpow_of_exponent_gt hν_pos hν_lt (by norm_num : (1 : ℝ) < 11 / 2)
        have hL_ne : L ≠ Finset.univ := fun hL_univ ↦ by
          have havg_eq :
              uniformAvg (fun w ↦ if w ∈ L then rhoCorrProb (3 / 4) w (fun v _ ↦ v ∈ G) else 0) =
                ν := by
            rw [hL_univ, uniformAvg_rhoCorrProb_symm (by norm_num) Finset.univ G,
              uniformAvg_rhoCorrProb_univ_right hN (3 / 4) G, hν]
          have havg_le :=
            uniformAvg_rhoCorrProb_le_mul (3 / 4) G L fun _ hw ↦ (mem_cfilter.mp hw).2
          have hμL_one : (L.card : ℝ) / (N : ℝ) ^ Fintype.card ι = 1 := by
            rw [hL_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
            push_cast; exact div_self (by positivity)
          rw [havg_eq, hμL_one, one_mul] at havg_le; linarith
        have hL_lt : L.card < N ^ Fintype.card ι := by
          have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hL_ne)
          rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hlt
        have hμL_lt : μL < 1 := by dsimp [μL]; rw [div_lt_one (by positivity)]; exact_mod_cast hL_lt
        have hrhs_one : ν ^ (-(11 : ℝ) / 9) * η ^ ((2 : ℝ) / 9) = 1 := by
          rw [← hη_eq, ← Real.rpow_mul hν_pos.le, ← Real.rpow_add hν_pos,
            show -(11 : ℝ) / 9 + 11 / 2 * (2 / 9) = 0 by norm_num, Real.rpow_zero]
        rwa [hrhs_one]
      · have hlow := two_set_claim14_rpow hN (ρ := 3 / 4) (lam := 1)
          (by norm_num) (by norm_num) (by norm_num) L G
        dsimp only at hlow
        have hexp4 : (1 : ℝ) / (2 * (1 - (3 / 4 : ℝ)) / (2 - 3 / 4 + 3 / 4 * 1)) = 4 := by
          norm_num
        have hexp4' : (1 : ℝ) / (2 * (1 - (3 / 4 : ℝ)) / (2 - 3 / 4 + 3 / 4 / 1)) = 4 := by
          norm_num
        rw [hexp4, hexp4', hν] at hlow
        have hcomb : μL ^ (4 : ℝ) * ν ^ (4 : ℝ) ≤ μL * η :=
          hlow.trans (uniformAvg_rhoCorrProb_le_mul (3 / 4) G L fun _ hw ↦ (mem_cfilter.mp hw).2)
        have hpow3 : μL ^ (3 : ℝ) * ν ^ (4 : ℝ) ≤ η := by
          have hfactor : μL * (μL ^ (3 : ℝ) * ν ^ (4 : ℝ)) ≤ μL * η := by
            calc μL * (μL ^ (3 : ℝ) * ν ^ (4 : ℝ))
                = (μL ^ (1 : ℝ) * μL ^ (3 : ℝ)) * ν ^ (4 : ℝ) := by rw [Real.rpow_one, mul_assoc]
              _ = μL ^ (4 : ℝ) * ν ^ (4 : ℝ) := by
                  rw [← Real.rpow_add hμL_pos, show (1 : ℝ) + 3 = 4 by norm_num]
              _ ≤ μL * η := hcomb
          exact le_of_mul_le_mul_left hfactor hμL_pos
        have hle_div : μL ^ (3 : ℝ) ≤ ν ^ (-(4 : ℝ)) * η := by
          rw [Real.rpow_neg hν_pos.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hν_pos _)]
          exact hpow3
        have hrpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hμL_pos _).le hle_div
          (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul hμL_pos.le, show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one,
          Real.mul_rpow (Real.rpow_pos_of_pos hν_pos _).le hη0.le,
          ← Real.rpow_mul hν_pos.le, show (-(4 : ℝ)) * (1 / 3) = -(4 : ℝ) / 3 by norm_num] at hrpow
        have hη_lt_ν : η < ν := by
          have hν_le := Real.rpow_le_rpow_of_exponent_ge hν_pos hν_le_one
            (by norm_num : (1 : ℝ) ≤ 11 / 2)
          rw [Real.rpow_one] at hν_le; exact hη_lt.trans_le hν_le
        have hratio_lt : (η / ν) ^ ((1 : ℝ) / 9) < 1 :=
          Real.rpow_lt_one (div_nonneg hη0.le hν_pos.le) ((div_lt_one hν_pos).mpr hη_lt_ν)
            (by norm_num)
        have hrew : ν ^ (-(4 : ℝ) / 3) * η ^ ((1 : ℝ) / 3) =
            (ν ^ (-(11 : ℝ) / 9) * η ^ ((2 : ℝ) / 9)) * (η / ν) ^ ((1 : ℝ) / 9) := by
          have hν_rew : ν ^ (-(4 : ℝ) / 3) = ν ^ (-(11 : ℝ) / 9) * ν ^ (-(1 : ℝ) / 9) := by
            rw [← Real.rpow_add hν_pos]; congr 1; norm_num
          have hη_rew : η ^ ((1 : ℝ) / 3) = η ^ ((2 : ℝ) / 9) * η ^ ((1 : ℝ) / 9) := by
            rw [← Real.rpow_add hη0]; congr 1; norm_num
          have hdiv_rew : (η / ν) ^ ((1 : ℝ) / 9) = η ^ ((1 : ℝ) / 9) * ν ^ (-(1 : ℝ) / 9) := by
            rw [Real.div_rpow hη0.le hν_pos.le, div_eq_mul_inv, ← Real.rpow_neg hν_pos.le]
            congr 2; norm_num
          rw [hν_rew, hη_rew, hdiv_rew]; ring
        have hstrict : ν ^ (-(4 : ℝ) / 3) * η ^ ((1 : ℝ) / 3) <
            ν ^ (-(11 : ℝ) / 9) * η ^ ((2 : ℝ) / 9) := by
          rw [hrew]
          simpa using mul_lt_mul_of_pos_left hratio_lt
            (mul_pos (Real.rpow_pos_of_pos hν_pos _) (Real.rpow_pos_of_pos hη0 _))
        exact hrpow.trans_lt hstrict

end Papers.lipics_ccc_2017_29

end
