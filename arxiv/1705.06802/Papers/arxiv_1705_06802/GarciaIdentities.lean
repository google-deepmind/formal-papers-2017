module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Berriochoa, A. Cachafeiro, J. M. García
   Amor, "About Nodal systems for Lagrange interpolation on the circle", arXiv:1705.06802 (v1),
   https://arxiv.org/abs/1705.06802. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1705_06802.SzegoTransform

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# García Amor Orthogonal Polynomial Identities (García Amor 2003)

Formalization of the first two orthogonal polynomial identities from García Amor (2003,
lines 254–255 of `main.tex`) relating the monic orthogonal polynomials `P_n(x, μ_i)` (`i = 2, 3`)
for the modified interval measures on `[-1, 1]`:
- `dμ₂(x) = (1 - x^2) dμ₁(x)`,
- `dμ₃(x) = (1 - x) dμ₁(x)`,
to the para-orthogonal polynomials `ω_{2n+2}(z, -1)` and `ω_{2n+1}(z, -1)` of the
Szegő-transformed measure `dν(θ) = (1/2) w(cos θ) |sin θ| dθ` on `Circle` (the third identity for
`dμ₄` is proved in `GarciaIdentityMu4.lean`).
-/

public section
noncomputable section

open Complex MeasureTheory Filter Polynomial
open scoped Real NNReal ENNReal Topology

namespace Papers.arxiv_1705_06802

/-! ### Chebyshev Polynomials of the Second Kind and Half-Angle Identities -/

/-- Upper degree bound `deg(U_n) ≤ n` for Chebyshev polynomials of the second kind. -/
lemma degree_chebyshev_U_le (n : ℕ) :
    (Chebyshev.U ℝ (n : ℤ)).degree ≤ (n : WithBot ℕ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [Polynomial.Chebyshev.U_zero]
    · rw [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, Polynomial.Chebyshev.U_one]
      have h2X : (2 * X : ℝ[X]).degree ≤ (1 : WithBot ℕ) := by
        rw [← C_ofNat]
        exact (degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le)
      exact h2X
    · have hrec : Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ) =
          2 * X * Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) - Chebyshev.U ℝ (m : ℤ) := by
        simp [Nat.cast_add, Chebyshev.U_add_two (R := ℝ) (m : ℤ)]
      rw [hrec]
      refine (degree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (degree_mul_le _ _).trans ?_
        have h2X : (2 * X : ℝ[X]).degree ≤ (1 : WithBot ℕ) := by
          rw [← C_ofNat]
          exact (degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le)
        have h1 := ih (m + 1) (by omega)
        calc (2 * X : ℝ[X]).degree + (Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).degree
            ≤ (1 : WithBot ℕ) + ((m + 1 : ℕ) : WithBot ℕ) := add_le_add h2X h1
          _ = ((m + 2 : ℕ) : WithBot ℕ) := by norm_cast; omega
      · exact (ih m (by omega)).trans (Nat.cast_le.mpr (by omega))

/-- Leading coefficient `coeff(U_n, n) = 2^n` for Chebyshev polynomials of the second kind. -/
lemma coeff_chebyshev_U_self (n : ℕ) :
    (Chebyshev.U ℝ (n : ℤ)).coeff n = 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [Polynomial.Chebyshev.U_zero]
    · simp [Polynomial.Chebyshev.U_one]
    · have hrec : Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ) =
          2 * X * Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) - Chebyshev.U ℝ (m : ℤ) := by
        simp [Nat.cast_add, Chebyshev.U_add_two (R := ℝ) (m : ℤ)]
      rw [hrec, coeff_sub]
      have hm_zero : (Chebyshev.U ℝ (m : ℤ)).coeff (m + 2) = 0 :=
        coeff_eq_zero_of_degree_lt
          ((degree_chebyshev_U_le m).trans_lt (Nat.cast_lt.mpr (by omega)))
      rw [hm_zero, sub_zero, ← C_ofNat, mul_assoc, coeff_C_mul,
        coeff_X_mul, ih (m + 1) (by omega)]
      ring

private lemma sin_half_add_mul_eq_sin_half_mul_U (k : ℕ) (θ : ℝ) :
    Real.sin (((k : ℝ) + 1 / 2) * θ) =
      Real.sin (θ / 2) *
        ((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) +
          (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos θ)) := by
  have h_off : ∀ φ : ℝ, Real.cos (φ / 2) ≠ 0 →
      Real.sin (((k : ℝ) + 1 / 2) * φ) =
        Real.sin (φ / 2) *
          ((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) +
            (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ)) := by
    intro φ hcos_ne
    have hmul : 2 * Real.cos (φ / 2) * Real.sin (((k : ℝ) + 1 / 2) * φ) =
        2 * Real.cos (φ / 2) *
          (Real.sin (φ / 2) *
            ((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) +
              (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ))) := by
      have hsin_diff : Real.sin (((k : ℝ) + 1) * φ) - Real.sin ((k : ℝ) * φ) =
          2 * Real.sin (φ / 2) * Real.cos (((k : ℝ) + 1 / 2) * φ) := by
        have h1 := Real.sin_sub_sin (((k : ℝ) + 1) * φ) ((k : ℝ) * φ)
        have ha : (((k : ℝ) + 1) * φ - (k : ℝ) * φ) / 2 = φ / 2 := by ring
        have hb : (((k : ℝ) + 1) * φ + (k : ℝ) * φ) / 2 = ((k : ℝ) + 1 / 2) * φ := by ring
        rwa [ha, hb] at h1
      have hsin_sum : Real.sin (((k : ℝ) + 1) * φ) + Real.sin ((k : ℝ) * φ) =
          2 * Real.sin (((k : ℝ) + 1 / 2) * φ) * Real.cos (φ / 2) := by
        have h1 := Real.sin_add_sin (((k : ℝ) + 1) * φ) ((k : ℝ) * φ)
        have ha : (((k : ℝ) + 1) * φ + (k : ℝ) * φ) / 2 = ((k : ℝ) + 1 / 2) * φ := by ring
        have hb : (((k : ℝ) + 1) * φ - (k : ℝ) * φ) / 2 = φ / 2 := by ring
        rwa [ha, hb] at h1
      have hsin_phi : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
        have h1 := Real.sin_two_mul (φ / 2)
        rwa [show 2 * (φ / 2) = φ by ring] at h1
      have hU1 : (Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) * Real.sin φ =
          Real.sin (((k : ℝ) + 1) * φ) := by
        simp [Chebyshev.U_real_cos φ (k : ℤ)]
      have hU2 : (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ) * Real.sin φ =
          Real.sin ((k : ℝ) * φ) := by
        have h := Chebyshev.U_real_cos φ ((k : ℤ) - 1)
        push_cast at h
        rw [sub_add_cancel] at h
        exact h
      calc 2 * Real.cos (φ / 2) * Real.sin (((k : ℝ) + 1 / 2) * φ)
          = 2 * Real.sin (((k : ℝ) + 1 / 2) * φ) * Real.cos (φ / 2) := by ring
        _ = Real.sin (((k : ℝ) + 1) * φ) + Real.sin ((k : ℝ) * φ) := hsin_sum.symm
        _ = ((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) +
              (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ)) * Real.sin φ := by
            rw [← hU1, ← hU2]; ring
        _ = 2 * Real.cos (φ / 2) *
              (Real.sin (φ / 2) *
                ((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) +
                  (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ))) := by
            rw [hsin_phi]; ring
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hcos_ne) hmul
  by_cases hcos0 : Real.cos (θ / 2) = 0
  · have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        Real.sin (((k : ℝ) + 1 / 2) * (θ + t)) =
          Real.sin ((θ + t) / 2) *
            ((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos (θ + t)) +
              (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos (θ + t))) := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
      refine h_off (θ + t) fun hzero ↦ ?_
      rw [show (θ + t) / 2 = θ / 2 + t / 2 by ring, Real.cos_add, hcos0, zero_mul, zero_sub,
        neg_eq_zero, mul_eq_zero] at hzero
      rcases hzero with hsin_th | hsin_t
      · have h1 := Real.sin_sq_add_cos_sq (θ / 2)
        rw [hsin_th, hcos0] at h1
        norm_num at h1
      · have hpos := Real.sin_pos_of_pos_of_lt_pi (half_pos ht.1) (by linarith [ht.2, Real.pi_pos])
        linarith
    have hcont_rpoly : ∀ p : ℝ[X], Continuous fun x : ℝ ↦ p.eval x := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
      | monomial n c =>
        simp only [Polynomial.eval_monomial]
        exact continuous_const.mul (continuous_pow n)
    have hcont1 : Continuous (fun t : ℝ ↦ Real.sin (((k : ℝ) + 1 / 2) * (θ + t))) :=
      Real.continuous_sin.comp (continuous_const.mul (continuous_const.add continuous_id))
    have hcont2 : Continuous (fun t : ℝ ↦
        Real.sin ((θ + t) / 2) *
          ((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos (θ + t)) +
            (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos (θ + t)))) :=
      (Real.continuous_sin.comp ((continuous_const.add continuous_id).div_const 2)).mul
        (((hcont_rpoly _).comp
            (Real.continuous_cos.comp (continuous_const.add continuous_id))).add
          ((hcont_rpoly _).comp
            (Real.continuous_cos.comp (continuous_const.add continuous_id))))
    have hlim := tendsto_nhds_unique
      ((hcont1.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto.congr' hev)
      (hcont2.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    simpa using hlim
  · exact h_off θ hcos0

/-- Half-angle cosine Chebyshev identity
`cos((k + 1/2)θ) = cos(θ/2)(U_k(cos θ) - U_{k-1}(cos θ))`. -/
lemma cos_half_add_mul_eq_cos_half_mul_U (k : ℕ) (θ : ℝ) :
    Real.cos (((k : ℝ) + 1 / 2) * θ) =
      Real.cos (θ / 2) *
        ((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) -
          (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos θ)) := by
  have h_off : ∀ φ : ℝ, Real.sin (φ / 2) ≠ 0 →
      Real.cos (((k : ℝ) + 1 / 2) * φ) =
        Real.cos (φ / 2) *
          ((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) -
            (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ)) := by
    intro φ hsin_ne
    have hmul : 2 * Real.sin (φ / 2) * Real.cos (((k : ℝ) + 1 / 2) * φ) =
        2 * Real.sin (φ / 2) *
          (Real.cos (φ / 2) *
            ((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) -
              (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ))) := by
      have hsin_diff : Real.sin (((k : ℝ) + 1) * φ) - Real.sin ((k : ℝ) * φ) =
          2 * Real.sin (φ / 2) * Real.cos (((k : ℝ) + 1 / 2) * φ) := by
        have h1 := Real.sin_sub_sin (((k : ℝ) + 1) * φ) ((k : ℝ) * φ)
        have ha : (((k : ℝ) + 1) * φ - (k : ℝ) * φ) / 2 = φ / 2 := by ring
        have hb : (((k : ℝ) + 1) * φ + (k : ℝ) * φ) / 2 = ((k : ℝ) + 1 / 2) * φ := by ring
        rwa [ha, hb] at h1
      have hsin_phi : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
        have h1 := Real.sin_two_mul (φ / 2)
        rwa [show 2 * (φ / 2) = φ by ring] at h1
      have hU1 : (Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) * Real.sin φ =
          Real.sin (((k : ℝ) + 1) * φ) := by
        simp [Chebyshev.U_real_cos φ (k : ℤ)]
      have hU2 : (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ) * Real.sin φ =
          Real.sin ((k : ℝ) * φ) := by
        have h := Chebyshev.U_real_cos φ ((k : ℤ) - 1)
        push_cast at h
        rw [sub_add_cancel] at h
        exact h
      calc 2 * Real.sin (φ / 2) * Real.cos (((k : ℝ) + 1 / 2) * φ)
          = Real.sin (((k : ℝ) + 1) * φ) - Real.sin ((k : ℝ) * φ) := hsin_diff.symm
        _ = ((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) -
              (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ)) * Real.sin φ := by
            rw [← hU1, ← hU2]; ring
        _ = 2 * Real.sin (φ / 2) *
              (Real.cos (φ / 2) *
                ((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) -
                  (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ))) := by
            rw [hsin_phi]; ring
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hsin_ne) hmul
  by_cases hsin0 : Real.sin (θ / 2) = 0
  · have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        Real.cos (((k : ℝ) + 1 / 2) * (θ + t)) =
          Real.cos ((θ + t) / 2) *
            ((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos (θ + t)) -
              (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos (θ + t))) := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
      refine h_off (θ + t) fun hzero ↦ ?_
      rw [show (θ + t) / 2 = θ / 2 + t / 2 by ring, Real.sin_add, hsin0, zero_mul, zero_add,
        mul_eq_zero] at hzero
      rcases hzero with hcos_th | hsin_t
      · have h1 := Real.sin_sq_add_cos_sq (θ / 2)
        rw [hsin0, hcos_th] at h1
        norm_num at h1
      · have hpos := Real.sin_pos_of_pos_of_lt_pi (half_pos ht.1) (by linarith [ht.2, Real.pi_pos])
        linarith
    have hcont_rpoly : ∀ p : ℝ[X], Continuous fun x : ℝ ↦ p.eval x := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
      | monomial n c =>
        simp only [Polynomial.eval_monomial]
        exact continuous_const.mul (continuous_pow n)
    have hcont1 : Continuous (fun t : ℝ ↦ Real.cos (((k : ℝ) + 1 / 2) * (θ + t))) :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_const.add continuous_id))
    have hcont2 : Continuous (fun t : ℝ ↦
        Real.cos ((θ + t) / 2) *
          ((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos (θ + t)) -
            (Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos (θ + t)))) :=
      (Real.continuous_cos.comp ((continuous_const.add continuous_id).div_const 2)).mul
        (((hcont_rpoly _).comp
            (Real.continuous_cos.comp (continuous_const.add continuous_id))).sub
          ((hcont_rpoly _).comp
            (Real.continuous_cos.comp (continuous_const.add continuous_id))))
    have hlim := tendsto_nhds_unique
      ((hcont1.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto.congr' hev)
      (hcont2.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    simpa using hlim
  · exact h_off θ hsin0

/-! ### Half-Angle Exponential Helpers -/

private lemma circle_exp_half_add_sub_symm (n k : ℕ) (hkn : k ≤ n) (θ : ℝ) :
    (Circle.exp θ : ℂ) ^ (n + 1 + k) - (Circle.exp θ : ℂ) ^ (n - k) =
      (Circle.exp (θ / 2) : ℂ) ^ (2 * n + 1) *
        (2 * Complex.I * Real.sin (((k : ℝ) + 1 / 2) * θ) : ℂ) := by
  have h1 : (Circle.exp θ : ℂ) ^ (n + 1 + k) =
      (Circle.exp (θ / 2) : ℂ) ^ (2 * n + 1) *
        Complex.exp ((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I) := by
    simp only [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : (Circle.exp θ : ℂ) ^ (n - k) =
      (Circle.exp (θ / 2) : ℂ) ^ (2 * n + 1) *
        Complex.exp (-((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I)) := by
    have hsub_cast : ((n - k : ℕ) : ℂ) = (n : ℂ) - (k : ℂ) := by
      have h0 : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
      exact_mod_cast h0
    simp only [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_add, hsub_cast]
    congr 1; push_cast; ring
  rw [h1, h2, ← mul_sub]
  congr 1
  have hsin : Complex.sin (((k : ℝ) + 1 / 2) * θ : ℝ) =
      (Complex.exp (-((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I)) -
        Complex.exp ((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I)) * Complex.I / 2 := by
    rw [Complex.sin, neg_mul]
  rw [← Complex.ofReal_sin] at hsin
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc Complex.exp ((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I) -
          Complex.exp (-((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I))
      = (Complex.exp (-((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I)) -
          Complex.exp ((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I)) *
          (Complex.I * Complex.I) := by rw [hI2]; ring
    _ = 2 * Complex.I *
          ((Complex.exp (-((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I)) -
            Complex.exp ((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I)) * Complex.I / 2) := by ring
    _ = 2 * Complex.I * (Real.sin (((k : ℝ) + 1 / 2) * θ) : ℂ) := by rw [← hsin]

/-- Half-angle symmetric sum `e^{i(n+1+k)θ} + e^{i(n-k)θ} = e^{i(2n+1)θ/2} (2 cos((k+1/2)θ))`. -/
lemma circle_exp_half_add_add_symm (n k : ℕ) (hkn : k ≤ n) (θ : ℝ) :
    (Circle.exp θ : ℂ) ^ (n + 1 + k) + (Circle.exp θ : ℂ) ^ (n - k) =
      (Circle.exp (θ / 2) : ℂ) ^ (2 * n + 1) *
        (2 * Real.cos (((k : ℝ) + 1 / 2) * θ) : ℂ) := by
  have h1 : (Circle.exp θ : ℂ) ^ (n + 1 + k) =
      (Circle.exp (θ / 2) : ℂ) ^ (2 * n + 1) *
        Complex.exp ((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I) := by
    simp only [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : (Circle.exp θ : ℂ) ^ (n - k) =
      (Circle.exp (θ / 2) : ℂ) ^ (2 * n + 1) *
        Complex.exp (-((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I)) := by
    have hsub_cast : ((n - k : ℕ) : ℂ) = (n : ℂ) - (k : ℂ) := by
      have h0 : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
      exact_mod_cast h0
    simp only [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_add, hsub_cast]
    congr 1; push_cast; ring
  rw [h1, h2, ← mul_add]
  congr 1
  have hcos : Complex.cos (((k : ℝ) + 1 / 2) * θ : ℝ) =
      (Complex.exp ((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I) +
        Complex.exp (-((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I))) / 2 := by
    rw [Complex.cos, neg_mul]
  rw [← Complex.ofReal_cos] at hcos
  linear_combination -2 * hcos

/-! ### García Amor Identity 1 (`dμ₂(x) = (1 - x^2) dμ₁(x)`, Line 254) -/

/-- **García Amor identity (García Amor 2003, main.tex:254)**: for `P₂` the MOPS of
`dμ₂(x) = (1 - x^2) dμ₁(x)` on `[-1, 1]`,
`sin θ · P₂(n, cos θ) = ω_{2n+2}(e^{iθ}, -1) / (2^{n+1} i (1 - φ_{2n+2}(0)) e^{i(n+1)θ})`.
For `θ ∈ (0, π)` (`x = cos θ ∈ (-1, 1)`), `sin θ = √(1 - x^2)`, matching
`√(1 - x^2) P_n(x, μ₂) = ω_{2n+2}(z, -1) / (2^{n+1} i (1 - φ_{2n+2}(0)) z^{n+1})`. -/
theorem garcia_identity_mu2 {g : ℝ → ℝ} (hsz : IsAnalyticPositiveSzegoWeight g)
    {P₂ : ℕ → ℝ[X]} (hP₂ : IsIntervalMOPS g (fun x : ℝ ↦ 1 - x ^ 2) P₂) (n : ℕ) (θ : ℝ) :
    ((Real.sin θ * (P₂ n).eval (Real.cos θ) : ℝ) : ℂ) =
      1 / ((2 : ℂ) ^ (n + 1) * Complex.I *
        (1 - (opucPhi (szegoCircleMeasure g) (2 * n + 2)).eval 0) *
        (Circle.exp θ : ℂ) ^ (n + 1)) *
        (paraOrthogPoly (szegoCircleMeasure g) (2 * n + 2) (-1)).eval (Circle.exp θ : ℂ) := by
  have hsz_nu := isSzegoAnalyticNonvanishing_szegoCircleMeasure hsz
  have hfin : IsFiniteMeasure (szegoCircleMeasure g) :=
    isFiniteMeasure_of_isSzegoAnalyticNonvanishing hsz_nu
  have hsupp : (szegoCircleMeasure g).support.Infinite :=
    infinite_support_of_isSzegoAnalyticNonvanishing hsz_nu
  let ν := szegoCircleMeasure g
  let Q : ℕ → ℝ[X] := fun m ↦
    let φm := opucPhi ν (2 * m + 2)
    let am : ℕ → ℝ := fun j ↦ (φm.coeff j).re
    ∑ k ∈ Finset.Icc 1 (m + 1),
      C ((am (m + 1 + k) - am (m + 1 - k)) / (2 ^ m * (1 - am 0))) *
        Chebyshev.U ℝ ((k : ℤ) - 1)
  have hQ_eval : ∀ (m : ℕ) (φ : ℝ),
      ((Real.sin φ * (Q m).eval (Real.cos φ) : ℝ) : ℂ) =
        1 / ((2 : ℂ) ^ (m + 1) * Complex.I *
          (1 - (opucPhi ν (2 * m + 2)).eval 0) * (Circle.exp φ : ℂ) ^ (m + 1)) *
          (paraOrthogPoly ν (2 * m + 2) (-1)).eval (Circle.exp φ : ℂ) := by
    intro m φ
    let φm := opucPhi ν (2 * m + 2)
    let am : ℕ → ℝ := fun j ↦ (φm.coeff j).re
    have ham_eq : ∀ j : ℕ, φm.coeff j = (am j : ℂ) := fun j ↦
      Complex.ext rfl (by dsimp [am]; exact opucPhi_szego_coeff_im_eq_zero hsz (2 * m + 2) j)
    have hdenm_pos : 0 < 1 - am 0 := by
      have h := (opucPhi_szego_eval_zero_bounds hsz (2 * m + 2)).2 (by omega)
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h
      exact h
    have hdenm_ne : (1 - (φm.eval 0 : ℂ)) ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, ham_eq 0]
      exact_mod_cast hdenm_pos.ne'
    have hzm_ne : (Circle.exp φ : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (Circle.exp φ).coe_ne_zero
    rw [one_div_mul_eq_div,
      eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0))
        Complex.I_ne_zero) hdenm_ne) hzm_ne)]
    have hdeg_m : φm.degree ≤ ((2 * m + 2 : ℕ) : WithBot ℕ) := (degree_opucPhi ν (2 * m + 2)).le
    rw [paraOrthogPoly_def, eval_add, eval_mul, eval_C, Circle.coe_neg, Circle.coe_one,
      opucPhiStar_def, eval_circleStar_circle (2 * m + 2) hdeg_m (Circle.exp φ)]
    have hphi_sum : φm.eval (Circle.exp φ : ℂ) =
        ∑ j ∈ Finset.range (2 * m + 3), (am j : ℂ) * (Circle.exp φ : ℂ) ^ j := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_of_degree_le hdeg_m))]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [ham_eq j]
    have hstar_sum : (Circle.exp φ : ℂ) ^ (2 * m + 2) *
        starRingEnd ℂ (φm.eval (Circle.exp φ : ℂ)) =
        ∑ j ∈ Finset.range (2 * m + 3), (am j : ℂ) * (Circle.exp φ : ℂ) ^ (2 * m + 2 - j) := by
      rw [hphi_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ 2 * m + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hconj_z : starRingEnd ℂ (Circle.exp φ : ℂ) = (Circle.exp φ : ℂ)⁻¹ := by
        rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
      simp only [map_mul, map_pow, Complex.conj_ofReal, hconj_z, inv_pow]
      have hz_ne : (Circle.exp φ : ℂ) ≠ 0 := (Circle.exp φ).coe_ne_zero
      have hpow : (Circle.exp φ : ℂ) ^ (2 * m + 2) * ((Circle.exp φ : ℂ) ^ j)⁻¹ =
          (Circle.exp φ : ℂ) ^ (2 * m + 2 - j) := by
        have hexp : ((2 * m + 2 : ℕ) : ℤ) - (j : ℤ) = ((2 * m + 2 - j : ℕ) : ℤ) := by omega
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz_ne,
          ← sub_eq_add_neg, hexp, zpow_natCast]
      calc (Circle.exp φ : ℂ) ^ (2 * m + 2) * ((am j : ℂ) * ((Circle.exp φ : ℂ) ^ j)⁻¹)
          = (am j : ℂ) * ((Circle.exp φ : ℂ) ^ (2 * m + 2) * ((Circle.exp φ : ℂ) ^ j)⁻¹) := by ring
        _ = (am j : ℂ) * (Circle.exp φ : ℂ) ^ (2 * m + 2 - j) := by rw [hpow]
    rw [hstar_sum, hphi_sum, neg_one_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    have hsplit : (∑ j ∈ Finset.range (2 * m + 3),
        ((am j : ℂ) * (Circle.exp φ : ℂ) ^ j -
          (am j : ℂ) * (Circle.exp φ : ℂ) ^ (2 * m + 2 - j))) =
        ∑ k ∈ Finset.Icc 1 (m + 1),
          ((am (m + 1 + k) : ℂ) - (am (m + 1 - k) : ℂ)) *
            ((Circle.exp φ : ℂ) ^ (m + 1 + k) - (Circle.exp φ : ℂ) ^ (m + 1 - k)) := by
      have h3 : (∑ j ∈ Finset.range (2 * (m + 1) + 1),
          ((am j : ℂ) * (Circle.exp φ : ℂ) ^ j -
            (am j : ℂ) * (Circle.exp φ : ℂ) ^ (2 * m + 2 - j))) =
          ((am (m + 1) : ℂ) * (Circle.exp φ : ℂ) ^ (m + 1) -
            (am (m + 1) : ℂ) * (Circle.exp φ : ℂ) ^ (2 * m + 2 - (m + 1))) +
          ∑ k ∈ Finset.Icc 1 (m + 1),
            (((am (m + 1 + k) : ℂ) * (Circle.exp φ : ℂ) ^ (m + 1 + k) -
              (am (m + 1 + k) : ℂ) * (Circle.exp φ : ℂ) ^ (2 * m + 2 - (m + 1 + k))) +
             ((am (m + 1 - k) : ℂ) * (Circle.exp φ : ℂ) ^ (m + 1 - k) -
              (am (m + 1 - k) : ℂ) * (Circle.exp φ : ℂ) ^ (2 * m + 2 - (m + 1 - k)))) :=
        sum_range_two_mul_add_one (m + 1) _
      rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega, h3,
        show 2 * m + 2 - (m + 1) = m + 1 by omega, sub_self, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
      rw [show 2 * m + 2 - (m + 1 + k) = m + 1 - k by omega,
        show 2 * m + 2 - (m + 1 - k) = m + 1 + k by omega]
      ring
    rw [hsplit]
    dsimp [Q]
    rw [Polynomial.eval_finsetSum, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [eval_mul, eval_C]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_ofNat, ← Circle.coe_exp]
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
    have hU_sin : ((Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ) * Real.sin φ : ℝ) =
        Real.sin ((k : ℝ) * φ) := by
      have h := Chebyshev.U_real_cos φ ((k : ℤ) - 1)
      push_cast at h
      rw [sub_add_cancel] at h
      exact h
    have hexp_sin : (Circle.exp φ : ℂ) ^ (m + 1 + k) - (Circle.exp φ : ℂ) ^ (m + 1 - k) =
        (Circle.exp φ : ℂ) ^ (m + 1) * (2 * Complex.I * Real.sin ((k : ℝ) * φ) : ℂ) := by
      rw [show m + 1 + k = (m + 1) + k by omega, pow_add,
        show (Circle.exp φ : ℂ) ^ (m + 1 - k) =
          (Circle.exp φ : ℂ) ^ (m + 1) * ((Circle.exp φ : ℂ) ^ k)⁻¹ by
          have hz_ne : (Circle.exp φ : ℂ) ≠ 0 := (Circle.exp φ).coe_ne_zero
          have hexp : ((m + 1 : ℕ) : ℤ) - (k : ℤ) = ((m + 1 - k : ℕ) : ℤ) := by omega
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz_ne,
            ← sub_eq_add_neg, hexp, zpow_natCast],
        ← mul_sub, circle_exp_pow_sub_inv]
    rw [hexp_sin, ← Polynomial.coeff_zero_eq_eval_zero, ham_eq 0]
    have hsin_prod : (Real.sin φ : ℂ) *
        (((Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ) : ℝ) : ℂ) =
        (Real.sin ((k : ℝ) * φ) : ℂ) := by
      rw [← Complex.ofReal_mul, mul_comm, ← hU_sin]
    have hden_c : (2 : ℂ) ^ m * (1 - (am 0 : ℂ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero m (by norm_num)) (by exact_mod_cast hdenm_pos.ne')
    have hmul_sin : (Real.sin φ : ℂ) *
        (((am (m + 1 + k) : ℂ) - (am (m + 1 - k) : ℂ)) / ((2 : ℂ) ^ m * (1 - (am 0 : ℂ))) *
          (((Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ) : ℝ) : ℂ)) =
        (((am (m + 1 + k) : ℂ) - (am (m + 1 - k) : ℂ)) / ((2 : ℂ) ^ m * (1 - (am 0 : ℂ)))) *
          (Real.sin ((k : ℝ) * φ) : ℂ) := by
      calc _ = (((am (m + 1 + k) : ℂ) - (am (m + 1 - k) : ℂ)) / ((2 : ℂ) ^ m * (1 - (am 0 : ℂ)))) *
            ((Real.sin φ : ℂ) * (((Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ) : ℝ) : ℂ)) := by
            ring
        _ = _ := by rw [hsin_prod]
    dsimp [am, φm] at hmul_sin hden_c ⊢
    rw [hmul_sin, pow_succ']
    have hdiv :=
      div_mul_cancel₀ ((↑((opucPhi ν (2 * m + 2)).coeff (m + 1 + k)).re : ℂ) -
        ↑((opucPhi ν (2 * m + 2)).coeff (m + 1 - k)).re) hden_c
    calc _ = (((↑((opucPhi ν (2 * m + 2)).coeff (m + 1 + k)).re -
            ↑((opucPhi ν (2 * m + 2)).coeff (m + 1 - k)).re) /
          (2 ^ m * (1 - ↑((opucPhi ν (2 * m + 2)).coeff 0).re))) *
          (2 ^ m * (1 - ↑((opucPhi ν (2 * m + 2)).coeff 0).re))) *
          (2 * Complex.I * ↑(Real.sin ((k : ℝ) * φ)) *
            cexp (↑φ * Complex.I) ^ (m + 1)) := by ring
      _ = _ := by rw [hdiv]; ring
  have hQ_mops : IsIntervalMOPS g (fun x : ℝ ↦ 1 - x ^ 2) Q := by
    refine ⟨fun m ↦ ?_, fun m l hlm ↦ ?_⟩
    · dsimp [Q]
      let φm := opucPhi ν (2 * m + 2)
      let am : ℕ → ℝ := fun j ↦ (φm.coeff j).re
      have hdenm_pos : 0 < 1 - am 0 := by
        have h := (opucPhi_szego_eval_zero_bounds hsz (2 * m + 2)).2 (by omega)
        rw [← Polynomial.coeff_zero_eq_eval_zero] at h
        exact h
      have hcoeff_m : (∑ k ∈ Finset.Icc 1 (m + 1),
          C ((am (m + 1 + k) - am (m + 1 - k)) / (2 ^ m * (1 - am 0))) *
            Chebyshev.U ℝ ((k : ℤ) - 1)).coeff m = 1 := by
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (m + 1)]
        · rw [coeff_C_mul, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
            coeff_chebyshev_U_self m]
          have hlc : am (2 * m + 2) = 1 := by
            have h := opucPhi_monic ν (2 * m + 2)
            have hdeg := natDegree_eq_of_degree_eq_some (degree_opucPhi ν (2 * m + 2))
            rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] at h
            dsimp [am, φm]
            rw [h, Complex.one_re]
          rw [show m + 1 + (m + 1) = 2 * m + 2 by omega, show m + 1 - (m + 1) = 0 by omega, hlc]
          have hden_ne : (2 : ℝ) ^ m * (1 - am 0) ≠ 0 :=
            mul_ne_zero (pow_ne_zero m (by norm_num)) hdenm_pos.ne'
          field_simp [hden_ne]
        · intro k hk hkne
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkm : k < m + 1 := Nat.lt_of_le_of_ne (Finset.mem_Icc.mp hk).2 hkne
          have hdeg_lt : (Chebyshev.U ℝ ((k : ℤ) - 1)).degree < (m : WithBot ℕ) := by
            have h := degree_chebyshev_U_le (k - 1)
            rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega] at h
            exact h.trans_lt (Nat.cast_lt.mpr (by omega))
          rw [coeff_C_mul, coeff_eq_zero_of_degree_lt hdeg_lt, mul_zero]
        · intro hnot; exfalso; exact hnot (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hdeg_le : (∑ k ∈ Finset.Icc 1 (m + 1),
          C ((am (m + 1 + k) - am (m + 1 - k)) / (2 ^ m * (1 - am 0))) *
            Chebyshev.U ℝ ((k : ℤ) - 1)).natDegree ≤ m := by
        refine natDegree_le_of_degree_le (degree_sum_le _ _ |>.trans (Finset.sup_le fun k hk ↦ ?_))
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
        refine (degree_mul_le _ _).trans ?_
        have h := degree_chebyshev_U_le (k - 1)
        rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega] at h
        calc (C ((am (m + 1 + k) - am (m + 1 - k)) / (2 ^ m * (1 - am 0)))).degree +
              (Chebyshev.U ℝ ((k : ℤ) - 1)).degree
            ≤ 0 + ((k - 1 : ℕ) : WithBot ℕ) := add_le_add degree_C_le h
          _ ≤ (m : WithBot ℕ) := by rw [zero_add]; exact Nat.cast_le.mpr (by omega)
      have hdeg_eq : (∑ k ∈ Finset.Icc 1 (m + 1),
          C ((am (m + 1 + k) - am (m + 1 - k)) / (2 ^ m * (1 - am 0))) *
            Chebyshev.U ℝ ((k : ℤ) - 1)).natDegree = m :=
        le_antisymm hdeg_le (le_natDegree_of_ne_zero (by rw [hcoeff_m]; exact one_ne_zero))
      refine ⟨?_, hdeg_eq⟩
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_m]
    · -- Orthogonality of `Q m` to `X ^ l` for `l < m` with weight `(1 - x^2) g(x)`
      have hre_inner :
          ((intervalWeightInner g (fun x : ℝ ↦ 1 - x ^ 2) (X ^ l) (Q m) : ℝ) : ℂ) = 0 := by
        have hcont_rpoly : ∀ p : ℝ[X], Continuous fun x : ℝ ↦ p.eval x := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
          | monomial n c =>
            simp only [Polynomial.eval_monomial]
            exact continuous_const.mul (continuous_pow n)
        have hsub := integral_szegoCircleMeasure_re hsz
          (Φ := fun x : ℝ ↦ x ^ l * (1 - x ^ 2) * (Q m).eval x)
          (((continuous_pow l).mul (continuous_const.sub (continuous_pow 2))).mul
            (hcont_rpoly (Q m))).continuousOn
        have h2pi : (intervalWeightInner g (fun x : ℝ ↦ 1 - x ^ 2) (X ^ l) (Q m) : ℝ) =
            (2 * Real.pi) *
              ∫ z : Circle, (z : ℂ).re ^ l * (1 - (z : ℂ).re ^ 2) * (Q m).eval (z : ℂ).re ∂ν := by
          rw [intervalWeightInner_def]
          rw [hsub]
          simp only [eval_pow, eval_X]
          have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi_ne]
          congr 1; ext θ; ring
        have h_ofReal_int :
            ((∫ z : Circle,
              (z : ℂ).re ^ l * (1 - (z : ℂ).re ^ 2) * (Q m).eval (z : ℂ).re ∂ν : ℝ) : ℂ) =
              ∫ z : Circle,
                (((z : ℂ).re ^ l * (1 - (z : ℂ).re ^ 2) * (Q m).eval (z : ℂ).re : ℝ) : ℂ) ∂ν := by
          have hre_cont : Continuous fun z : Circle ↦ (z : ℂ).re :=
            Complex.continuous_re.comp continuous_subtype_val
          have hcont : Continuous (fun z : Circle ↦
              (z : ℂ).re ^ l * (1 - (z : ℂ).re ^ 2) * (Q m).eval (z : ℂ).re) :=
            ((hre_cont.pow l).mul (continuous_const.sub (hre_cont.pow 2))).mul
              ((hcont_rpoly (Q m)).comp hre_cont)
          exact (Complex.ofRealCLM.integral_comp_comm
            (integrable_of_continuous_circle ν hcont)).symm
        rw [h2pi, Complex.ofReal_mul, h_ofReal_int]
        have hzero_int : (∫ z : Circle,
            (((z : ℂ).re ^ l * (1 - (z : ℂ).re ^ 2) * (Q m).eval (z : ℂ).re : ℝ) : ℂ) ∂ν) = 0 := by
          have hrew_fn : (fun z : Circle ↦
              (((z : ℂ).re ^ l * (1 - (z : ℂ).re ^ 2) * (Q m).eval (z : ℂ).re : ℝ) : ℂ)) =
              fun z : Circle ↦
                1 / (-((2 : ℂ) ^ (m + l + 2)) *
                  (1 - (opucPhi ν (2 * m + 2)).eval 0)) *
                  ((paraOrthogPoly ν (2 * m + 2) (-1)).eval (z : ℂ) *
                    starRingEnd ℂ
                      (∑ j ∈ Finset.range (l + 1),
                        (Nat.choose l j : ℂ) *
                          ((z : ℂ) ^ (m + l - 2 * j) - (z : ℂ) ^ (m + l - 2 * j + 2)))) := by
            ext z
            obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, Circle.exp φ = z := by
              refine ⟨Complex.arg (z : ℂ), Subtype.ext ?_⟩
              have h1 := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
              rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
              rw [Circle.coe_exp, h1]
            subst hφ
            have hcos_φ : (Circle.exp φ : ℂ).re = Real.cos φ := by simp [Circle.coe_exp]
            have hsin_sq : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 := by
              have h := Real.sin_sq_add_cos_sq φ; linarith
            rw [hcos_φ, hsin_sq]
            have h1 : (((Real.cos φ) ^ l * (Real.sin φ) ^ 2 * (Q m).eval (Real.cos φ) : ℝ) : ℂ) =
                ((Real.cos φ : ℂ) ^ l * (Real.sin φ : ℂ)) *
                  ((Real.sin φ * (Q m).eval (Real.cos φ) : ℝ) : ℂ) := by
              push_cast; ring
            rw [h1, hQ_eval m φ]
            have hcos_exp : (Real.cos φ : ℂ) =
                (1 / 2 : ℂ) * ((Circle.exp φ : ℂ) + ((Circle.exp φ : ℂ))⁻¹) := by
              have h2 := circle_add_inv_div_two (Circle.exp φ)
              rw [hcos_φ] at h2
              rw [← h2]; ring
            have hsin_exp : (Real.sin φ : ℂ) =
                (1 / (2 * Complex.I)) * ((Circle.exp φ : ℂ) - ((Circle.exp φ : ℂ))⁻¹) := by
              have h := circle_exp_pow_sub_inv 1 φ
              simp only [pow_one, Nat.cast_one, one_mul] at h
              rw [h]; field_simp [Complex.I_ne_zero]
            have hz_ne : (Circle.exp φ : ℂ) ≠ 0 := (Circle.exp φ).coe_ne_zero
            have hbinom : ((Circle.exp φ : ℂ) + ((Circle.exp φ : ℂ))⁻¹) ^ l =
                ((Circle.exp φ : ℂ) ^ l)⁻¹ *
                  ∑ j ∈ Finset.range (l + 1),
                    (Nat.choose l j : ℂ) * (Circle.exp φ : ℂ) ^ (2 * j) := by
              have h2 : (Circle.exp φ : ℂ) + ((Circle.exp φ : ℂ))⁻¹ =
                  ((Circle.exp φ : ℂ))⁻¹ * ((Circle.exp φ : ℂ) ^ 2 + 1) := by
                rw [mul_add, mul_one, sq, ← mul_assoc, inv_mul_cancel₀ hz_ne, one_mul]
              rw [h2, mul_pow, inv_pow, add_pow]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [one_pow, mul_one, ← pow_mul, mul_comm (2 : ℕ), mul_comm]
            have hconj_sum : starRingEnd ℂ
                (∑ j ∈ Finset.range (l + 1),
                  (Nat.choose l j : ℂ) *
                    ((Circle.exp φ : ℂ) ^ (m + l - 2 * j) -
                      (Circle.exp φ : ℂ) ^ (m + l - 2 * j + 2))) =
                ∑ j ∈ Finset.range (l + 1),
                  (Nat.choose l j : ℂ) *
                    (((Circle.exp φ : ℂ) ^ (m + l - 2 * j))⁻¹ -
                      ((Circle.exp φ : ℂ) ^ (m + l - 2 * j + 2))⁻¹) := by
              simp only [map_sum, map_mul, map_sub, map_natCast, map_pow]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hconj_z : starRingEnd ℂ (Circle.exp φ : ℂ) = (Circle.exp φ : ℂ)⁻¹ := by
                rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
              rw [hconj_z, inv_pow, inv_pow]
            rw [hcos_exp, hsin_exp, mul_pow, hbinom, hconj_sum]
            have hpow_cancel : ∀ j ∈ Finset.range (l + 1),
                ((Circle.exp φ : ℂ) ^ l)⁻¹ * (Circle.exp φ : ℂ) ^ (2 * j) *
                  ((Circle.exp φ : ℂ) - ((Circle.exp φ : ℂ))⁻¹) *
                  ((Circle.exp φ : ℂ) ^ (m + 1))⁻¹ =
                ((Circle.exp φ : ℂ) ^ (m + l - 2 * j))⁻¹ -
                  ((Circle.exp φ : ℂ) ^ (m + l - 2 * j + 2))⁻¹ := by
              intro j hj
              rw [mul_sub, sub_mul]
              have hj_le : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have he1 : (Circle.exp φ : ℂ) ^ (2 * j) * (Circle.exp φ : ℂ) *
                  ((Circle.exp φ : ℂ) ^ (m + l - 2 * j)) =
                  (Circle.exp φ : ℂ) ^ l * (Circle.exp φ : ℂ) ^ (m + 1) := by
                rw [← pow_succ, ← pow_add, ← pow_add]; congr 1; omega
              have he2 : (Circle.exp φ : ℂ) ^ (2 * j) *
                  ((Circle.exp φ : ℂ) ^ (m + l - 2 * j + 2)) =
                  (Circle.exp φ : ℂ) ^ l * (Circle.exp φ : ℂ) * (Circle.exp φ : ℂ) ^ (m + 1) := by
                rw [← pow_add, ← pow_succ, ← pow_add]; congr 1; omega
              have hne_l : (Circle.exp φ : ℂ) ^ l ≠ 0 := pow_ne_zero l hz_ne
              have hne_m1 : (Circle.exp φ : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hz_ne
              have hne_a : (Circle.exp φ : ℂ) ^ (m + l - 2 * j) ≠ 0 := pow_ne_zero _ hz_ne
              have hne_b : (Circle.exp φ : ℂ) ^ (m + l - 2 * j + 2) ≠ 0 := pow_ne_zero _ hz_ne
              congr 1
              · field_simp [hne_l, hne_m1, hne_a]
                linear_combination he1
              · field_simp [hz_ne, hne_l, hne_m1, hne_b]
                linear_combination he2
            have hI2 : Complex.I⁻¹ * Complex.I⁻¹ = (-1 : ℂ) := by
              rw [← mul_inv, Complex.I_mul_I, inv_neg, inv_one]
            have h2pow : (2 : ℂ) ^ (m + l + 2) = (2 : ℂ) ^ (m + 1) * (2 : ℂ) ^ l * 2 := by
              rw [show m + l + 2 = (m + 1) + l + 1 by omega, pow_add, pow_add, pow_one]
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [← hpow_cancel j hj, h2pow]
            simp only [one_div, mul_inv, inv_pow]
            linear_combination hI2 * ((2 : ℂ) ^ (m + 1))⁻¹ * ((2 : ℂ) ^ l)⁻¹ * 2⁻¹ *
              (1 - (opucPhi ν (2 * m + 2)).eval 0)⁻¹ *
              (paraOrthogPoly ν (2 * m + 2) (-1)).eval (Circle.exp φ : ℂ) *
              (Nat.choose l j : ℂ) *
              (((Circle.exp φ : ℂ) ^ l)⁻¹ * (Circle.exp φ : ℂ) ^ (2 * j) *
                ((Circle.exp φ : ℂ) - ((Circle.exp φ : ℂ))⁻¹) *
                ((Circle.exp φ : ℂ) ^ (m + 1))⁻¹)
          rw [hrew_fn, MeasureTheory.integral_const_mul, mul_eq_zero]
          right
          simp only [Finset.mul_sum, map_sum, map_mul, map_sub, map_natCast]
          have hcont_val : Continuous fun z : Circle ↦ (z : ℂ) := continuous_subtype_val
          have hcont_poly : ∀ p : ℂ[X], Continuous fun z : Circle ↦ p.eval (z : ℂ) := by
            intro p
            induction p using Polynomial.induction_on' with
            | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
            | monomial n c =>
              simp only [Polynomial.eval_monomial]
              exact continuous_const.mul (hcont_val.pow n)
          have hcont_omega : Continuous fun z : Circle ↦
              (paraOrthogPoly ν (2 * m + 2) (-1)).eval (z : ℂ) := hcont_poly _
          have hcont_conj_pow : ∀ d : ℕ, Continuous fun z : Circle ↦
              starRingEnd ℂ ((z : ℂ) ^ d) := fun d ↦
            Complex.continuous_conj.comp (hcont_val.pow d)
          have hcont_term : ∀ j : ℕ, Continuous fun z : Circle ↦
              (paraOrthogPoly ν (2 * m + 2) (-1)).eval (z : ℂ) *
                ((Nat.choose l j : ℂ) *
                  (starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) -
                    starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 2)))) := fun j ↦
            hcont_omega.mul (continuous_const.mul
              ((hcont_conj_pow (m + l - 2 * j)).sub (hcont_conj_pow (m + l - 2 * j + 2))))
          have hint_sum : ∀ s : Finset ℕ,
              (∫ z : Circle, ∑ j ∈ s,
                (paraOrthogPoly ν (2 * m + 2) (-1)).eval (z : ℂ) *
                  ((Nat.choose l j : ℂ) *
                    (starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) -
                      starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 2)))) ∂ν) =
              ∑ j ∈ s, ∫ z : Circle,
                (paraOrthogPoly ν (2 * m + 2) (-1)).eval (z : ℂ) *
                  ((Nat.choose l j : ℂ) *
                    (starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) -
                      starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 2)))) ∂ν := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              have hcont_s : Continuous fun z : Circle ↦
                  ∑ j ∈ s, (paraOrthogPoly ν (2 * m + 2) (-1)).eval (z : ℂ) *
                    ((Nat.choose l j : ℂ) *
                      (starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) -
                        starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 2)))) := by
                clear ha ih
                induction s using Finset.induction_on with
                | empty =>
                  simp only [Finset.sum_empty]
                  exact continuous_const
                | insert b t hb iht =>
                  simp only [Finset.sum_insert hb]
                  exact (hcont_term b).add iht
              rw [MeasureTheory.integral_add
                (integrable_of_continuous_circle ν (hcont_term a))
                (integrable_of_continuous_circle ν hcont_s), ih]
          rw [hint_sum]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_le : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have horth1 := circlePolyInner_paraOrthog_X_pow hsupp (-1)
            (show 1 ≤ m + l - 2 * j by omega) (show m + l - 2 * j < 2 * m + 2 by omega)
          have horth2 := circlePolyInner_paraOrthog_X_pow hsupp (-1)
            (show 1 ≤ m + l - 2 * j + 2 by omega) (show m + l - 2 * j + 2 < 2 * m + 2 by omega)
          rw [MeasureTheory.circlePolyInner_def] at horth1 horth2
          simp only [eval_pow, eval_X] at horth1 horth2
          have hpull : (∫ z : Circle,
              (paraOrthogPoly ν (2 * m + 2) (-1)).eval (z : ℂ) *
                ((Nat.choose l j : ℂ) *
                  (starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) -
                    starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 2)))) ∂ν) =
              (Nat.choose l j : ℂ) *
                ((∫ z : Circle,
                  (paraOrthogPoly ν (2 * m + 2) (-1)).eval (z : ℂ) *
                    starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) ∂ν) -
                 (∫ z : Circle,
                  (paraOrthogPoly ν (2 * m + 2) (-1)).eval (z : ℂ) *
                    starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 2)) ∂ν)) := by
            have hlin := MeasureTheory.integral_sub
              (integrable_of_continuous_circle ν
                (hcont_omega.mul (hcont_conj_pow (m + l - 2 * j))))
              (integrable_of_continuous_circle ν
                (hcont_omega.mul (hcont_conj_pow (m + l - 2 * j + 2))))
            dsimp only [Pi.mul_apply] at hlin
            rw [← hlin, ← MeasureTheory.integral_const_mul]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
          rw [hpull, horth1, horth2, sub_self, mul_zero]
        rw [hzero_int, mul_zero]
      exact Complex.ofReal_eq_zero.mp hre_inner
  have hP₂_eq : P₂ = Q :=
    isIntervalMOPS_unique hsz
      ((continuous_const.sub (continuous_pow 2)).continuousOn)
      (fun x hx ↦ by dsimp only [Pi.sub_apply]; nlinarith [hx.1, hx.2]) hP₂ hQ_mops
  rw [hP₂_eq]
  exact hQ_eval n θ

/-! ### García Amor Identity 2 (`dμ₃(x) = (1 - x) dμ₁(x)`, Line 255) -/

/-- **García Amor identity (García Amor 2003, main.tex:255)**: for `P₃` the MOPS of
`dμ₃(x) = (1 - x) dμ₁(x)` on `[-1, 1]`,
`√2 sin(θ / 2) · P₃(n, cos θ) = ω_{2n+1}(e^{iθ}, -1) / (2^n √2 i (1 - φ_{2n+1}(0)) e^{i(2n+1)θ/2})`.
For `θ ∈ (0, π)` (`x = cos θ ∈ (-1, 1)`), `√2 sin(θ / 2) = √(1 - x)`, matching
`√(1 - x) P_n(x, μ₃) = ω_{2n+1}(z, -1) / (2^{n+1/2} i (1 - φ_{2n+1}(0)) z^{n+1/2})`. -/
theorem garcia_identity_mu3 {g : ℝ → ℝ} (hsz : IsAnalyticPositiveSzegoWeight g)
    {P₃ : ℕ → ℝ[X]} (hP₃ : IsIntervalMOPS g (fun x : ℝ ↦ 1 - x) P₃) (n : ℕ) (θ : ℝ) :
    ((Real.sqrt 2 * Real.sin (θ / 2) * (P₃ n).eval (Real.cos θ) : ℝ) : ℂ) =
      1 / ((2 : ℂ) ^ n * (Real.sqrt 2 : ℂ) * Complex.I *
        (1 - (opucPhi (szegoCircleMeasure g) (2 * n + 1)).eval 0) *
        (Circle.exp (θ / 2) : ℂ) ^ (2 * n + 1)) *
        (paraOrthogPoly (szegoCircleMeasure g) (2 * n + 1) (-1)).eval (Circle.exp θ : ℂ) := by
  have hsz_nu := isSzegoAnalyticNonvanishing_szegoCircleMeasure hsz
  have hfin : IsFiniteMeasure (szegoCircleMeasure g) :=
    isFiniteMeasure_of_isSzegoAnalyticNonvanishing hsz_nu
  have hsupp : (szegoCircleMeasure g).support.Infinite :=
    infinite_support_of_isSzegoAnalyticNonvanishing hsz_nu
  let ν := szegoCircleMeasure g
  let Q : ℕ → ℝ[X] := fun m ↦
    let φm := opucPhi ν (2 * m + 1)
    let am : ℕ → ℝ := fun j ↦ (φm.coeff j).re
    ∑ k ∈ Finset.range (m + 1),
      C ((am (m + 1 + k) - am (m - k)) / (2 ^ m * (1 - am 0))) *
        (Chebyshev.U ℝ (k : ℤ) + Chebyshev.U ℝ ((k : ℤ) - 1))
  have hQ_eval : ∀ (m : ℕ) (φ : ℝ),
      ((Real.sqrt 2 * Real.sin (φ / 2) * (Q m).eval (Real.cos φ) : ℝ) : ℂ) =
        1 / ((2 : ℂ) ^ m * (Real.sqrt 2 : ℂ) * Complex.I *
          (1 - (opucPhi ν (2 * m + 1)).eval 0) * (Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1)) *
          (paraOrthogPoly ν (2 * m + 1) (-1)).eval (Circle.exp φ : ℂ) := by
    intro m φ
    let φm := opucPhi ν (2 * m + 1)
    let am : ℕ → ℝ := fun j ↦ (φm.coeff j).re
    have ham_eq : ∀ j : ℕ, φm.coeff j = (am j : ℂ) := fun j ↦
      Complex.ext rfl (by dsimp [am]; exact opucPhi_szego_coeff_im_eq_zero hsz (2 * m + 1) j)
    have hdenm_pos : 0 < 1 - am 0 := by
      have h := (opucPhi_szego_eval_zero_bounds hsz (2 * m + 1)).2 (by omega)
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h
      exact h
    have hdenm_ne : (1 - (φm.eval 0 : ℂ)) ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, ham_eq 0]
      exact_mod_cast hdenm_pos.ne'
    have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hzm_ne : (Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1) ≠ 0 :=
      pow_ne_zero _ (Circle.exp (φ / 2)).coe_ne_zero
    rw [one_div_mul_eq_div,
      eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0))
        hsqrt2_ne) Complex.I_ne_zero) hdenm_ne) hzm_ne)]
    have hdeg_m : φm.degree ≤ ((2 * m + 1 : ℕ) : WithBot ℕ) := (degree_opucPhi ν (2 * m + 1)).le
    rw [paraOrthogPoly_def, eval_add, eval_mul, eval_C, Circle.coe_neg, Circle.coe_one,
      opucPhiStar_def, eval_circleStar_circle (2 * m + 1) hdeg_m (Circle.exp φ)]
    have hphi_sum : φm.eval (Circle.exp φ : ℂ) =
        ∑ j ∈ Finset.range (2 * m + 2), (am j : ℂ) * (Circle.exp φ : ℂ) ^ j := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_of_degree_le hdeg_m))]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [ham_eq j]
    have hstar_sum : (Circle.exp φ : ℂ) ^ (2 * m + 1) *
        starRingEnd ℂ (φm.eval (Circle.exp φ : ℂ)) =
        ∑ j ∈ Finset.range (2 * m + 2), (am j : ℂ) * (Circle.exp φ : ℂ) ^ (2 * m + 1 - j) := by
      rw [hphi_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hconj_z : starRingEnd ℂ (Circle.exp φ : ℂ) = (Circle.exp φ : ℂ)⁻¹ := by
        rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
      simp only [map_mul, map_pow, Complex.conj_ofReal, hconj_z, inv_pow]
      have hz_ne : (Circle.exp φ : ℂ) ≠ 0 := (Circle.exp φ).coe_ne_zero
      have hpow : (Circle.exp φ : ℂ) ^ (2 * m + 1) * ((Circle.exp φ : ℂ) ^ j)⁻¹ =
          (Circle.exp φ : ℂ) ^ (2 * m + 1 - j) := by
        have hexp : ((2 * m + 1 : ℕ) : ℤ) - (j : ℤ) = ((2 * m + 1 - j : ℕ) : ℤ) := by omega
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz_ne,
          ← sub_eq_add_neg, hexp, zpow_natCast]
      calc (Circle.exp φ : ℂ) ^ (2 * m + 1) * ((am j : ℂ) * ((Circle.exp φ : ℂ) ^ j)⁻¹)
          = (am j : ℂ) * ((Circle.exp φ : ℂ) ^ (2 * m + 1) * ((Circle.exp φ : ℂ) ^ j)⁻¹) := by ring
        _ = (am j : ℂ) * (Circle.exp φ : ℂ) ^ (2 * m + 1 - j) := by rw [hpow]
    rw [hstar_sum, hphi_sum, neg_one_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
      sum_range_two_mul_add_two m]
    dsimp [Q]
    rw [Polynomial.eval_finsetSum, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [eval_mul, eval_add, eval_C]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat, ← Circle.coe_exp]
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show 2 * m + 1 - (m + 1 + k) = m - k by omega,
      show 2 * m + 1 - (m - k) = m + 1 + k by omega]
    have hexp_sin := circle_exp_half_add_sub_symm m k hkm φ
    have hU_sin := sin_half_add_mul_eq_sin_half_mul_U k φ
    rw [← Polynomial.coeff_zero_eq_eval_zero, ham_eq 0]
    have hden_c : (2 : ℂ) ^ m * (1 - (am 0 : ℂ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero m (by norm_num)) (by exact_mod_cast hdenm_pos.ne')
    have hsqrt2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
    have hsin_prod : (Real.sin (φ / 2) : ℂ) *
        ((((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) : ℝ) : ℂ) +
          (((Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ) : ℝ) : ℂ)) =
        (Real.sin (((k : ℝ) + 1 / 2) * φ) : ℂ) := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_mul, ← hU_sin]
    have hmul_sin : (Real.sin (φ / 2) : ℂ) *
        (((am (m + 1 + k) : ℂ) - (am (m - k) : ℂ)) / ((2 : ℂ) ^ m * (1 - (am 0 : ℂ))) *
          ((((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) : ℝ) : ℂ) +
            (((Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ) : ℝ) : ℂ))) =
        (((am (m + 1 + k) : ℂ) - (am (m - k) : ℂ)) / ((2 : ℂ) ^ m * (1 - (am 0 : ℂ)))) *
          (Real.sin (((k : ℝ) + 1 / 2) * φ) : ℂ) := by
      calc _ = (((am (m + 1 + k) : ℂ) - (am (m - k) : ℂ)) / ((2 : ℂ) ^ m * (1 - (am 0 : ℂ)))) *
            ((Real.sin (φ / 2) : ℂ) *
              ((((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) : ℝ) : ℂ) +
                (((Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ) : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hsin_prod]
    have hrhs : ((am (m + 1 + k) : ℂ) * (Circle.exp φ : ℂ) ^ (m + 1 + k) -
          (am (m + 1 + k) : ℂ) * (Circle.exp φ : ℂ) ^ (m - k)) +
        ((am (m - k) : ℂ) * (Circle.exp φ : ℂ) ^ (m - k) -
          (am (m - k) : ℂ) * (Circle.exp φ : ℂ) ^ (m + 1 + k)) =
        ((am (m + 1 + k) : ℂ) - (am (m - k) : ℂ)) *
          ((Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1) *
            (2 * Complex.I * (Real.sin (((k : ℝ) + 1 / 2) * φ) : ℂ))) := by
      rw [← hexp_sin]; ring
    dsimp [am, φm] at hmul_sin hden_c hrhs ⊢
    rw [mul_assoc (Real.sqrt 2 : ℂ), hmul_sin, hrhs]
    have hdiv :=
      div_mul_cancel₀ ((↑((opucPhi ν (2 * m + 1)).coeff (m + 1 + k)).re : ℂ) -
        ↑((opucPhi ν (2 * m + 1)).coeff (m - k)).re) hden_c
    calc _ = (((↑((opucPhi ν (2 * m + 1)).coeff (m + 1 + k)).re -
            ↑((opucPhi ν (2 * m + 1)).coeff (m - k)).re) /
          (2 ^ m * (1 - ↑((opucPhi ν (2 * m + 1)).coeff 0).re))) *
          (2 ^ m * (1 - ↑((opucPhi ν (2 * m + 1)).coeff 0).re))) *
          ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
          (Complex.I * ↑(Real.sin (((k : ℝ) + 1 / 2) * φ)) *
            cexp ((φ : ℂ) / 2 * Complex.I) ^ (2 * m + 1)) := by ring
      _ = _ := by rw [hdiv, hsqrt2_sq, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  have hQ_mops : IsIntervalMOPS g (fun x : ℝ ↦ 1 - x) Q := by
    refine ⟨fun m ↦ ?_, fun m l hlm ↦ ?_⟩
    · dsimp [Q]
      let φm := opucPhi ν (2 * m + 1)
      let am : ℕ → ℝ := fun j ↦ (φm.coeff j).re
      have hdenm_pos : 0 < 1 - am 0 := by
        have h := (opucPhi_szego_eval_zero_bounds hsz (2 * m + 1)).2 (by omega)
        rw [← Polynomial.coeff_zero_eq_eval_zero] at h
        exact h
      have hcoeff_m : (∑ k ∈ Finset.range (m + 1),
          C ((am (m + 1 + k) - am (m - k)) / (2 ^ m * (1 - am 0))) *
            (Chebyshev.U ℝ (k : ℤ) + Chebyshev.U ℝ ((k : ℤ) - 1))).coeff m = 1 := by
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
        · rw [coeff_C_mul, coeff_add, coeff_chebyshev_U_self m]
          have hm1_zero : (Chebyshev.U ℝ ((m : ℤ) - 1)).coeff m = 0 := by
            rcases m with _ | m'
            · simp [Chebyshev.U_neg_one]
            · refine coeff_eq_zero_of_degree_lt ?_
              have h := degree_chebyshev_U_le m'
              rw [show ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) by omega]
              exact h.trans_lt (Nat.cast_lt.mpr (by omega))
          rw [hm1_zero, add_zero]
          have hlc : am (2 * m + 1) = 1 := by
            have h := opucPhi_monic ν (2 * m + 1)
            have hdeg := natDegree_eq_of_degree_eq_some (degree_opucPhi ν (2 * m + 1))
            rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] at h
            dsimp [am, φm]
            rw [h, Complex.one_re]
          rw [show m + 1 + m = 2 * m + 1 by omega, show m - m = 0 by omega, hlc]
          have hden_ne : (2 : ℝ) ^ m * (1 - am 0) ≠ 0 :=
            mul_ne_zero (pow_ne_zero m (by norm_num)) hdenm_pos.ne'
          field_simp [hden_ne]
        · intro k hk hkne
          have hkm : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkne
          have hdeg_lt : (Chebyshev.U ℝ (k : ℤ) + Chebyshev.U ℝ ((k : ℤ) - 1)).degree <
              (m : WithBot ℕ) := by
            refine (degree_add_le _ _).trans_lt (max_lt
              ((degree_chebyshev_U_le k).trans_lt (Nat.cast_lt.mpr hkm)) ?_)
            rcases k with _ | k'
            · simp [Polynomial.Chebyshev.U_neg_one]
            · have h := degree_chebyshev_U_le k'
              rw [show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by omega]
              exact h.trans_lt (Nat.cast_lt.mpr (by omega))
          rw [coeff_C_mul, coeff_eq_zero_of_degree_lt hdeg_lt, mul_zero]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self m))
      have hdeg_le : (∑ k ∈ Finset.range (m + 1),
          C ((am (m + 1 + k) - am (m - k)) / (2 ^ m * (1 - am 0))) *
            (Chebyshev.U ℝ (k : ℤ) + Chebyshev.U ℝ ((k : ℤ) - 1))).natDegree ≤ m := by
        refine natDegree_le_of_degree_le (degree_sum_le _ _ |>.trans (Finset.sup_le fun k hk ↦ ?_))
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        refine (degree_mul_le _ _).trans ?_
        have hsum_deg : (Chebyshev.U ℝ (k : ℤ) + Chebyshev.U ℝ ((k : ℤ) - 1)).degree ≤
            (k : WithBot ℕ) := by
          refine (degree_add_le _ _).trans (max_le (degree_chebyshev_U_le k) ?_)
          rcases k with _ | k'
          · simp [Polynomial.Chebyshev.U_neg_one]
          · have h := degree_chebyshev_U_le k'
            rw [show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by omega]
            exact h.trans (Nat.cast_le.mpr (by omega))
        calc (C ((am (m + 1 + k) - am (m - k)) / (2 ^ m * (1 - am 0)))).degree +
              (Chebyshev.U ℝ (k : ℤ) + Chebyshev.U ℝ ((k : ℤ) - 1)).degree
            ≤ 0 + (k : WithBot ℕ) := add_le_add degree_C_le hsum_deg
          _ ≤ (m : WithBot ℕ) := by rw [zero_add]; exact Nat.cast_le.mpr hkm
      have hdeg_eq : (∑ k ∈ Finset.range (m + 1),
          C ((am (m + 1 + k) - am (m - k)) / (2 ^ m * (1 - am 0))) *
            (Chebyshev.U ℝ (k : ℤ) + Chebyshev.U ℝ ((k : ℤ) - 1))).natDegree = m :=
        le_antisymm hdeg_le (le_natDegree_of_ne_zero (by rw [hcoeff_m]; exact one_ne_zero))
      refine ⟨?_, hdeg_eq⟩
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_m]
    · -- Orthogonality of `Q m` to `X ^ l` for `l < m` with weight `(1 - x) g(x)`
      have hre_inner :
          ((intervalWeightInner g (fun x : ℝ ↦ 1 - x) (X ^ l) (Q m) : ℝ) : ℂ) = 0 := by
        have hcont_rpoly : ∀ p : ℝ[X], Continuous fun x : ℝ ↦ p.eval x := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
          | monomial n c =>
            simp only [Polynomial.eval_monomial]
            exact continuous_const.mul (continuous_pow n)
        have hsub := integral_szegoCircleMeasure_re hsz
          (Φ := fun x : ℝ ↦ x ^ l * (1 - x) * (Q m).eval x)
          (((continuous_pow l).mul (continuous_const.sub continuous_id)).mul
            (hcont_rpoly (Q m))).continuousOn
        have h2pi : (intervalWeightInner g (fun x : ℝ ↦ 1 - x) (X ^ l) (Q m) : ℝ) =
            (2 * Real.pi) *
              ∫ z : Circle, (z : ℂ).re ^ l * (1 - (z : ℂ).re) * (Q m).eval (z : ℂ).re ∂ν := by
          rw [intervalWeightInner_def]
          rw [hsub]
          simp only [eval_pow, eval_X]
          have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi_ne]
          congr 1; ext θ; ring
        have h_ofReal_int :
            ((∫ z : Circle,
              (z : ℂ).re ^ l * (1 - (z : ℂ).re) * (Q m).eval (z : ℂ).re ∂ν : ℝ) : ℂ) =
              ∫ z : Circle,
                (((z : ℂ).re ^ l * (1 - (z : ℂ).re) * (Q m).eval (z : ℂ).re : ℝ) : ℂ) ∂ν := by
          have hre_cont : Continuous fun z : Circle ↦ (z : ℂ).re :=
            Complex.continuous_re.comp continuous_subtype_val
          have hcont : Continuous (fun z : Circle ↦
              (z : ℂ).re ^ l * (1 - (z : ℂ).re) * (Q m).eval (z : ℂ).re) :=
            ((hre_cont.pow l).mul (continuous_const.sub hre_cont)).mul
              ((hcont_rpoly (Q m)).comp hre_cont)
          exact (Complex.ofRealCLM.integral_comp_comm
            (integrable_of_continuous_circle ν hcont)).symm
        rw [h2pi, Complex.ofReal_mul, h_ofReal_int]
        have hzero_int : (∫ z : Circle,
            (((z : ℂ).re ^ l * (1 - (z : ℂ).re) * (Q m).eval (z : ℂ).re : ℝ) : ℂ) ∂ν) = 0 := by
          have hrew_fn : (fun z : Circle ↦
              (((z : ℂ).re ^ l * (1 - (z : ℂ).re) * (Q m).eval (z : ℂ).re : ℝ) : ℂ)) =
              fun z : Circle ↦
                1 / (-((2 : ℂ) ^ (m + l + 1)) *
                  (1 - (opucPhi ν (2 * m + 1)).eval 0)) *
                  ((paraOrthogPoly ν (2 * m + 1) (-1)).eval (z : ℂ) *
                    starRingEnd ℂ
                      (∑ j ∈ Finset.range (l + 1),
                        (Nat.choose l j : ℂ) *
                          ((z : ℂ) ^ (m + l - 2 * j) - (z : ℂ) ^ (m + l - 2 * j + 1)))) := by
            ext z
            obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, Circle.exp φ = z := by
              refine ⟨Complex.arg (z : ℂ), Subtype.ext ?_⟩
              have h1 := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
              rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
              rw [Circle.coe_exp, h1]
            subst hφ
            have hcos_φ : (Circle.exp φ : ℂ).re = Real.cos φ := by simp [Circle.coe_exp]
            have h1_sub_cos : 1 - Real.cos φ = (Real.sqrt 2 * Real.sin (φ / 2)) ^ 2 := by
              have h := Real.cos_two_mul (φ / 2)
              have hsc := Real.sin_sq_add_cos_sq (φ / 2)
              rw [show 2 * (φ / 2) = φ by ring] at h
              rw [mul_pow, Real.sq_sqrt (by norm_num)]
              linarith
            rw [hcos_φ, h1_sub_cos]
            have h1 : (((Real.cos φ) ^ l * (Real.sqrt 2 * Real.sin (φ / 2)) ^ 2 *
                  (Q m).eval (Real.cos φ) : ℝ) : ℂ) =
                ((Real.cos φ : ℂ) ^ l * ((Real.sqrt 2 : ℂ) * (Real.sin (φ / 2) : ℂ))) *
                  ((Real.sqrt 2 * Real.sin (φ / 2) * (Q m).eval (Real.cos φ) : ℝ) : ℂ) := by
              push_cast; ring
            rw [h1, hQ_eval m φ]
            have hcos_exp : (Real.cos φ : ℂ) =
                (1 / 2 : ℂ) * ((Circle.exp φ : ℂ) + ((Circle.exp φ : ℂ))⁻¹) := by
              have h2 := circle_add_inv_div_two (Circle.exp φ)
              rw [hcos_φ] at h2
              rw [← h2]; ring
            have hsin_half_exp : (Real.sin (φ / 2) : ℂ) =
                (1 / (2 * Complex.I)) *
                  ((Circle.exp (φ / 2) : ℂ) - ((Circle.exp (φ / 2) : ℂ))⁻¹) := by
              have h := circle_exp_pow_sub_inv 1 (φ / 2)
              simp only [pow_one, Nat.cast_one, one_mul] at h
              rw [h]; field_simp [Complex.I_ne_zero]
            have hz_ne : (Circle.exp φ : ℂ) ≠ 0 := (Circle.exp φ).coe_ne_zero
            have hbinom : ((Circle.exp φ : ℂ) + ((Circle.exp φ : ℂ))⁻¹) ^ l =
                ((Circle.exp φ : ℂ) ^ l)⁻¹ *
                  ∑ j ∈ Finset.range (l + 1),
                    (Nat.choose l j : ℂ) * (Circle.exp φ : ℂ) ^ (2 * j) := by
              have h2 : (Circle.exp φ : ℂ) + ((Circle.exp φ : ℂ))⁻¹ =
                  ((Circle.exp φ : ℂ))⁻¹ * ((Circle.exp φ : ℂ) ^ 2 + 1) := by
                rw [mul_add, mul_one, sq, ← mul_assoc, inv_mul_cancel₀ hz_ne, one_mul]
              rw [h2, mul_pow, inv_pow, add_pow]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [one_pow, mul_one, ← pow_mul, mul_comm (2 : ℕ), mul_comm]
            have hconj_sum : starRingEnd ℂ
                (∑ j ∈ Finset.range (l + 1),
                  (Nat.choose l j : ℂ) *
                    ((Circle.exp φ : ℂ) ^ (m + l - 2 * j) -
                      (Circle.exp φ : ℂ) ^ (m + l - 2 * j + 1))) =
                ∑ j ∈ Finset.range (l + 1),
                  (Nat.choose l j : ℂ) *
                    (((Circle.exp φ : ℂ) ^ (m + l - 2 * j))⁻¹ -
                      ((Circle.exp φ : ℂ) ^ (m + l - 2 * j + 1))⁻¹) := by
              simp only [map_sum, map_mul, map_sub, map_natCast, map_pow]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hconj_z : starRingEnd ℂ (Circle.exp φ : ℂ) = (Circle.exp φ : ℂ)⁻¹ := by
                rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
              rw [hconj_z, inv_pow, inv_pow]
            rw [hcos_exp, hsin_half_exp, mul_pow, hbinom, hconj_sum]
            have hhalf_factor : ((Circle.exp (φ / 2) : ℂ) - ((Circle.exp (φ / 2) : ℂ))⁻¹) *
                ((Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1))⁻¹ =
                ((Circle.exp φ : ℂ) ^ m)⁻¹ - ((Circle.exp φ : ℂ) ^ (m + 1))⁻¹ := by
              have heq1 : (Circle.exp (φ / 2) : ℂ) *
                  ((Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1))⁻¹ =
                  ((Circle.exp φ : ℂ) ^ m)⁻¹ := by
                simp only [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_neg,
                  ← Complex.exp_add]
                congr 1; push_cast; ring
              have heq2 : ((Circle.exp (φ / 2) : ℂ))⁻¹ *
                  ((Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1))⁻¹ =
                  ((Circle.exp φ : ℂ) ^ (m + 1))⁻¹ := by
                simp only [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_neg,
                  ← Complex.exp_add]
                congr 1; push_cast; ring
              rw [sub_mul, heq1, heq2]
            have hpow_cancel : ∀ j ∈ Finset.range (l + 1),
                ((Circle.exp φ : ℂ) ^ l)⁻¹ * (Circle.exp φ : ℂ) ^ (2 * j) *
                  (((Circle.exp (φ / 2) : ℂ) - ((Circle.exp (φ / 2) : ℂ))⁻¹) *
                    ((Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1))⁻¹) =
                ((Circle.exp φ : ℂ) ^ (m + l - 2 * j))⁻¹ -
                  ((Circle.exp φ : ℂ) ^ (m + l - 2 * j + 1))⁻¹ := by
              intro j hj
              rw [hhalf_factor, mul_sub]
              have hj_le : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have he1 : (Circle.exp φ : ℂ) ^ (2 * j) * ((Circle.exp φ : ℂ) ^ (m + l - 2 * j)) =
                  (Circle.exp φ : ℂ) ^ l * (Circle.exp φ : ℂ) ^ m := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              have he2 : (Circle.exp φ : ℂ) ^ (2 * j) * ((Circle.exp φ : ℂ) ^ (m + l - 2 * j + 1)) =
                  (Circle.exp φ : ℂ) ^ l * (Circle.exp φ : ℂ) ^ (m + 1) := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              have hne_l : (Circle.exp φ : ℂ) ^ l ≠ 0 := pow_ne_zero l hz_ne
              have hne_m : (Circle.exp φ : ℂ) ^ m ≠ 0 := pow_ne_zero m hz_ne
              have hne_m1 : (Circle.exp φ : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hz_ne
              have hne_a : (Circle.exp φ : ℂ) ^ (m + l - 2 * j) ≠ 0 := pow_ne_zero _ hz_ne
              have hne_b : (Circle.exp φ : ℂ) ^ (m + l - 2 * j + 1) ≠ 0 := pow_ne_zero _ hz_ne
              congr 1
              · field_simp [hne_l, hne_m, hne_a]
                linear_combination he1
              · field_simp [hne_l, hne_m1, hne_b]
                linear_combination he2
            have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
              exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
            have hcancel_sqrt2 :
                ((1 / 2 : ℂ) ^ l *
                  (((Circle.exp φ : ℂ) ^ l)⁻¹ *
                    ∑ j ∈ Finset.range (l + 1),
                      (Nat.choose l j : ℂ) * (Circle.exp φ : ℂ) ^ (2 * j)) *
                  ((Real.sqrt 2 : ℂ) *
                    (1 / (2 * Complex.I) *
                      ((Circle.exp (φ / 2) : ℂ) - ((Circle.exp (φ / 2) : ℂ))⁻¹)))) *
                (1 / ((2 : ℂ) ^ m * (Real.sqrt 2 : ℂ) * Complex.I *
                  (1 - (opucPhi ν (2 * m + 1)).eval 0) *
                  (Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1)) *
                  (paraOrthogPoly ν (2 * m + 1) (-1)).eval (Circle.exp φ : ℂ)) =
                ((1 / 2 : ℂ) ^ l *
                  (((Circle.exp φ : ℂ) ^ l)⁻¹ *
                    ∑ j ∈ Finset.range (l + 1),
                      (Nat.choose l j : ℂ) * (Circle.exp φ : ℂ) ^ (2 * j)) *
                  (1 / 2 *
                    ((Circle.exp (φ / 2) : ℂ) - ((Circle.exp (φ / 2) : ℂ))⁻¹))) *
                (1 / ((2 : ℂ) ^ m * (-1) *
                  (1 - (opucPhi ν (2 * m + 1)).eval 0) *
                  (Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1)) *
                  (paraOrthogPoly ν (2 * m + 1) (-1)).eval (Circle.exp φ : ℂ)) := by
              field_simp [hsqrt2_ne, Complex.I_ne_zero]
              rw [Complex.I_sq]
              ring
            have h2pow : (2 : ℂ) ^ (m + l + 1) = (2 : ℂ) ^ m * (2 : ℂ) ^ l * 2 := by
              rw [pow_add, pow_add, pow_one]
            rw [hcancel_sqrt2]
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [← hpow_cancel j hj, h2pow]
            simp only [one_div, mul_inv, inv_pow]
            ring
          rw [hrew_fn, MeasureTheory.integral_const_mul, mul_eq_zero]
          right
          simp only [Finset.mul_sum, map_sum, map_mul, map_sub, map_natCast]
          have hcont_val : Continuous fun z : Circle ↦ (z : ℂ) := continuous_subtype_val
          have hcont_poly : ∀ p : ℂ[X], Continuous fun z : Circle ↦ p.eval (z : ℂ) := by
            intro p
            induction p using Polynomial.induction_on' with
            | add p q hp hq =>
              simp only [Polynomial.eval_add]
              exact hp.add hq
            | monomial n c =>
              simp only [Polynomial.eval_monomial]
              exact continuous_const.mul (hcont_val.pow n)
          have hcont_omega : Continuous fun z : Circle ↦
              (paraOrthogPoly ν (2 * m + 1) (-1)).eval (z : ℂ) :=
            hcont_poly _
          have hcont_conj_pow : ∀ d : ℕ, Continuous fun z : Circle ↦
              starRingEnd ℂ ((z : ℂ) ^ d) := fun d ↦
            Complex.continuous_conj.comp (hcont_val.pow d)
          have hcont_term : ∀ j : ℕ, Continuous fun z : Circle ↦
              (paraOrthogPoly ν (2 * m + 1) (-1)).eval (z : ℂ) *
                ((Nat.choose l j : ℂ) *
                  (starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) -
                    starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 1)))) := fun j ↦
            hcont_omega.mul (continuous_const.mul
              ((hcont_conj_pow (m + l - 2 * j)).sub (hcont_conj_pow (m + l - 2 * j + 1))))
          have hint_sum : ∀ s : Finset ℕ,
              (∫ z : Circle, ∑ j ∈ s,
                (paraOrthogPoly ν (2 * m + 1) (-1)).eval (z : ℂ) *
                  ((Nat.choose l j : ℂ) *
                    (starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) -
                      starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 1)))) ∂ν) =
              ∑ j ∈ s, ∫ z : Circle,
                (paraOrthogPoly ν (2 * m + 1) (-1)).eval (z : ℂ) *
                  ((Nat.choose l j : ℂ) *
                    (starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) -
                      starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 1)))) ∂ν := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              have hcont_s : Continuous fun z : Circle ↦ ∑ j ∈ s,
                  (paraOrthogPoly ν (2 * m + 1) (-1)).eval (z : ℂ) *
                    ((Nat.choose l j : ℂ) *
                      (starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) -
                        starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 1)))) := by
                clear ha ih
                induction s using Finset.induction_on with
                | empty =>
                  simp only [Finset.sum_empty]
                  exact continuous_const
                | insert b t hb iht =>
                  simp only [Finset.sum_insert hb]
                  exact (hcont_term b).add iht
              rw [MeasureTheory.integral_add
                (integrable_of_continuous_circle ν (hcont_term a))
                (integrable_of_continuous_circle ν hcont_s), ih]
          rw [hint_sum]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_le : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have horth1 := circlePolyInner_paraOrthog_X_pow hsupp (-1)
            (show 1 ≤ m + l - 2 * j by omega) (show m + l - 2 * j < 2 * m + 1 by omega)
          have horth2 := circlePolyInner_paraOrthog_X_pow hsupp (-1)
            (show 1 ≤ m + l - 2 * j + 1 by omega) (show m + l - 2 * j + 1 < 2 * m + 1 by omega)
          rw [MeasureTheory.circlePolyInner_def] at horth1 horth2
          simp only [eval_pow, eval_X] at horth1 horth2
          have hpull : (∫ z : Circle,
              (paraOrthogPoly ν (2 * m + 1) (-1)).eval (z : ℂ) *
                ((Nat.choose l j : ℂ) *
                  (starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) -
                    starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 1)))) ∂ν) =
              (Nat.choose l j : ℂ) *
                ((∫ z : Circle,
                  (paraOrthogPoly ν (2 * m + 1) (-1)).eval (z : ℂ) *
                    starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) ∂ν) -
                 (∫ z : Circle,
                  (paraOrthogPoly ν (2 * m + 1) (-1)).eval (z : ℂ) *
                    starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 1)) ∂ν)) := by
            have hlin := MeasureTheory.integral_sub
              (integrable_of_continuous_circle ν
                (hcont_omega.mul (hcont_conj_pow (m + l - 2 * j))))
              (integrable_of_continuous_circle ν
                (hcont_omega.mul (hcont_conj_pow (m + l - 2 * j + 1))))
            dsimp only [Pi.mul_apply] at hlin
            rw [← hlin, ← MeasureTheory.integral_const_mul]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
          rw [hpull, horth1, horth2, sub_self, mul_zero]
        rw [hzero_int, mul_zero]
      exact Complex.ofReal_eq_zero.mp hre_inner
  have hP₃_eq : P₃ = Q :=
    isIntervalMOPS_unique hsz
      ((continuous_const.sub continuous_id).continuousOn)
      (fun x hx ↦ by simp only [Pi.sub_apply, id_eq]; linarith [hx.2]) hP₃ hQ_mops
  rw [hP₃_eq]
  exact hQ_eval n θ

end Papers.arxiv_1705_06802
