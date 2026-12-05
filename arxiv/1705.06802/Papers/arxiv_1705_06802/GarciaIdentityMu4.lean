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
public import Papers.arxiv_1705_06802.GarciaIdentities

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# García Amor Orthogonal Polynomial Identity for `dμ₄(x) = (1 + x) dμ₁(x)` (García Amor 2003)

Formalization of the third orthogonal polynomial identity from García Amor (2003, line 256 of
`main.tex`) relating the monic orthogonal polynomials `P_n(x, μ₄)` for `dμ₄(x) = (1 + x) dμ₁(x)`
on `[-1, 1]` to the para-orthogonal polynomials `ω_{2n+1}(z, 1)` of the Szegő-transformed measure
`dν(θ) = (1/2) w(cos θ) |sin θ| dθ` on `Circle`.
-/

public section
noncomputable section

open Complex MeasureTheory Filter Polynomial
open scoped Real NNReal ENNReal Topology

namespace Papers.arxiv_1705_06802

/-! ### García Amor Identity 3 (`dμ₄(x) = (1 + x) dμ₁(x)`, Line 256) -/

/-- **García Amor identity (García Amor 2003, main.tex:256)**: for `P₄` the MOPS of
`dμ₄(x) = (1 + x) dμ₁(x)` on `[-1, 1]`,
`√2 cos(θ / 2) · P₄(n, cos θ) = ω_{2n+1}(e^{iθ}, 1) / (2^n √2 (1 + φ_{2n+1}(0)) e^{i(2n+1)θ/2})`.
For `θ ∈ (0, π)` (`x = cos θ ∈ (-1, 1)`), `√2 cos(θ / 2) = √(1 + x)`, matching
`√(1 + x) P_n(x, μ₄) = ω_{2n+1}(z, 1) / (2^{n+1/2} (1 + φ_{2n+1}(0)) z^{n+1/2})`. -/
theorem garcia_identity_mu4 {g : ℝ → ℝ} (hsz : IsAnalyticPositiveSzegoWeight g)
    {P₄ : ℕ → ℝ[X]} (hP₄ : IsIntervalMOPS g (fun x : ℝ ↦ 1 + x) P₄) (n : ℕ) (θ : ℝ) :
    ((Real.sqrt 2 * Real.cos (θ / 2) * (P₄ n).eval (Real.cos θ) : ℝ) : ℂ) =
      1 / ((2 : ℂ) ^ n * (Real.sqrt 2 : ℂ) *
        (1 + (opucPhi (szegoCircleMeasure g) (2 * n + 1)).eval 0) *
        (Circle.exp (θ / 2) : ℂ) ^ (2 * n + 1)) *
        (paraOrthogPoly (szegoCircleMeasure g) (2 * n + 1) 1).eval (Circle.exp θ : ℂ) := by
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
      C ((am (m + 1 + k) + am (m - k)) / (2 ^ m * (1 + am 0))) *
        (Chebyshev.U ℝ (k : ℤ) - Chebyshev.U ℝ ((k : ℤ) - 1))
  have hQ_eval : ∀ (m : ℕ) (φ : ℝ),
      ((Real.sqrt 2 * Real.cos (φ / 2) * (Q m).eval (Real.cos φ) : ℝ) : ℂ) =
        1 / ((2 : ℂ) ^ m * (Real.sqrt 2 : ℂ) *
          (1 + (opucPhi ν (2 * m + 1)).eval 0) * (Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1)) *
          (paraOrthogPoly ν (2 * m + 1) 1).eval (Circle.exp φ : ℂ) := by
    intro m φ
    let φm := opucPhi ν (2 * m + 1)
    let am : ℕ → ℝ := fun j ↦ (φm.coeff j).re
    have ham_eq : ∀ j : ℕ, φm.coeff j = (am j : ℂ) := fun j ↦
      Complex.ext rfl (by dsimp [am]; exact opucPhi_szego_coeff_im_eq_zero hsz (2 * m + 1) j)
    have hdenm_pos : 0 < 1 + am 0 := by
      have h := (opucPhi_szego_eval_zero_bounds hsz (2 * m + 1)).1
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h
      exact h
    have hdenm_ne : (1 + (φm.eval 0 : ℂ)) ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, ham_eq 0]
      exact_mod_cast hdenm_pos.ne'
    have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hzm_ne : (Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1) ≠ 0 :=
      pow_ne_zero _ (Circle.exp (φ / 2)).coe_ne_zero
    rw [one_div_mul_eq_div,
      eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0))
        hsqrt2_ne) hdenm_ne) hzm_ne)]
    have hdeg_m : φm.degree ≤ ((2 * m + 1 : ℕ) : WithBot ℕ) := (degree_opucPhi ν (2 * m + 1)).le
    rw [paraOrthogPoly_def, eval_add, eval_mul, eval_C, Circle.coe_one, one_mul,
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
    rw [hstar_sum, hphi_sum, ← Finset.sum_add_distrib, sum_range_two_mul_add_two m]
    dsimp [Q]
    rw [Polynomial.eval_finsetSum, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [eval_mul, eval_sub, eval_C]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat, ← Circle.coe_exp]
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show 2 * m + 1 - (m + 1 + k) = m - k by omega,
      show 2 * m + 1 - (m - k) = m + 1 + k by omega]
    have hexp_cos := circle_exp_half_add_add_symm m k hkm φ
    have hU_cos := cos_half_add_mul_eq_cos_half_mul_U k φ
    rw [← Polynomial.coeff_zero_eq_eval_zero, ham_eq 0]
    have hden_c : (2 : ℂ) ^ m * (1 + (am 0 : ℂ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero m (by norm_num)) (by exact_mod_cast hdenm_pos.ne')
    have hsqrt2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
    have hcos_prod : (Real.cos (φ / 2) : ℂ) *
        ((((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) : ℝ) : ℂ) -
          (((Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ) : ℝ) : ℂ)) =
        (Real.cos (((k : ℝ) + 1 / 2) * φ) : ℂ) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← hU_cos]
    have hmul_cos : (Real.cos (φ / 2) : ℂ) *
        (((am (m + 1 + k) : ℂ) + (am (m - k) : ℂ)) / ((2 : ℂ) ^ m * (1 + (am 0 : ℂ))) *
          ((((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) : ℝ) : ℂ) -
            (((Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ) : ℝ) : ℂ))) =
        (((am (m + 1 + k) : ℂ) + (am (m - k) : ℂ)) / ((2 : ℂ) ^ m * (1 + (am 0 : ℂ)))) *
          (Real.cos (((k : ℝ) + 1 / 2) * φ) : ℂ) := by
      calc _ = (((am (m + 1 + k) : ℂ) + (am (m - k) : ℂ)) / ((2 : ℂ) ^ m * (1 + (am 0 : ℂ)))) *
            ((Real.cos (φ / 2) : ℂ) *
              ((((Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) : ℝ) : ℂ) -
                (((Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos φ) : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hcos_prod]
    have hrhs : ((am (m + 1 + k) : ℂ) * (Circle.exp φ : ℂ) ^ (m + 1 + k) +
          (am (m + 1 + k) : ℂ) * (Circle.exp φ : ℂ) ^ (m - k)) +
        ((am (m - k) : ℂ) * (Circle.exp φ : ℂ) ^ (m - k) +
          (am (m - k) : ℂ) * (Circle.exp φ : ℂ) ^ (m + 1 + k)) =
        ((am (m + 1 + k) : ℂ) + (am (m - k) : ℂ)) *
          ((Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1) *
            (2 * (Real.cos (((k : ℝ) + 1 / 2) * φ) : ℂ))) := by
      rw [← hexp_cos]; ring
    dsimp [am, φm] at hmul_cos hden_c hrhs ⊢
    rw [mul_assoc (Real.sqrt 2 : ℂ), hmul_cos, hrhs]
    have hdiv :=
      div_mul_cancel₀ ((↑((opucPhi ν (2 * m + 1)).coeff (m + 1 + k)).re : ℂ) +
        ↑((opucPhi ν (2 * m + 1)).coeff (m - k)).re) hden_c
    calc _ = (((↑((opucPhi ν (2 * m + 1)).coeff (m + 1 + k)).re +
            ↑((opucPhi ν (2 * m + 1)).coeff (m - k)).re) /
          (2 ^ m * (1 + ↑((opucPhi ν (2 * m + 1)).coeff 0).re))) *
          (2 ^ m * (1 + ↑((opucPhi ν (2 * m + 1)).coeff 0).re))) *
          ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
          (↑(Real.cos (((k : ℝ) + 1 / 2) * φ)) *
            cexp ((φ : ℂ) / 2 * Complex.I) ^ (2 * m + 1)) := by ring
      _ = _ := by rw [hdiv, hsqrt2_sq, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  have hQ_mops : IsIntervalMOPS g (fun x : ℝ ↦ 1 + x) Q := by
    refine ⟨fun m ↦ ?_, fun m l hlm ↦ ?_⟩
    · dsimp [Q]
      let φm := opucPhi ν (2 * m + 1)
      let am : ℕ → ℝ := fun j ↦ (φm.coeff j).re
      have hdenm_pos : 0 < 1 + am 0 := by
        have h := (opucPhi_szego_eval_zero_bounds hsz (2 * m + 1)).1
        rw [← Polynomial.coeff_zero_eq_eval_zero] at h
        exact h
      have hcoeff_m : (∑ k ∈ Finset.range (m + 1),
          C ((am (m + 1 + k) + am (m - k)) / (2 ^ m * (1 + am 0))) *
            (Chebyshev.U ℝ (k : ℤ) - Chebyshev.U ℝ ((k : ℤ) - 1))).coeff m = 1 := by
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
        · rw [coeff_C_mul, coeff_sub, coeff_chebyshev_U_self m]
          have hm1_zero : (Chebyshev.U ℝ ((m : ℤ) - 1)).coeff m = 0 := by
            rcases m with _ | m'
            · simp [Polynomial.Chebyshev.U_neg_one]
            · refine coeff_eq_zero_of_degree_lt ?_
              have h := degree_chebyshev_U_le m'
              rw [show ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) by omega]
              exact h.trans_lt (Nat.cast_lt.mpr (by omega))
          rw [hm1_zero, sub_zero]
          have hlc : am (2 * m + 1) = 1 := by
            have h := opucPhi_monic ν (2 * m + 1)
            have hdeg := natDegree_eq_of_degree_eq_some (degree_opucPhi ν (2 * m + 1))
            rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] at h
            dsimp [am, φm]
            rw [h, Complex.one_re]
          rw [show m + 1 + m = 2 * m + 1 by omega, show m - m = 0 by omega, hlc]
          have hden_ne : (2 : ℝ) ^ m * (1 + am 0) ≠ 0 :=
            mul_ne_zero (pow_ne_zero m (by norm_num)) hdenm_pos.ne'
          field_simp [hden_ne]
        · intro k hk hkne
          have hkm : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkne
          have hdeg_lt : (Chebyshev.U ℝ (k : ℤ) - Chebyshev.U ℝ ((k : ℤ) - 1)).degree <
              (m : WithBot ℕ) := by
            refine (degree_sub_le _ _).trans_lt (max_lt
              ((degree_chebyshev_U_le k).trans_lt (Nat.cast_lt.mpr hkm)) ?_)
            rcases k with _ | k'
            · simp [Polynomial.Chebyshev.U_neg_one]
            · have h := degree_chebyshev_U_le k'
              rw [show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by omega]
              exact h.trans_lt (Nat.cast_lt.mpr (by omega))
          rw [coeff_C_mul, coeff_eq_zero_of_degree_lt hdeg_lt, mul_zero]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self m))
      have hdeg_le : (∑ k ∈ Finset.range (m + 1),
          C ((am (m + 1 + k) + am (m - k)) / (2 ^ m * (1 + am 0))) *
            (Chebyshev.U ℝ (k : ℤ) - Chebyshev.U ℝ ((k : ℤ) - 1))).natDegree ≤ m := by
        refine natDegree_le_of_degree_le (degree_sum_le _ _ |>.trans (Finset.sup_le fun k hk ↦ ?_))
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        refine (degree_mul_le _ _).trans ?_
        have hsum_deg : (Chebyshev.U ℝ (k : ℤ) - Chebyshev.U ℝ ((k : ℤ) - 1)).degree ≤
            (k : WithBot ℕ) := by
          refine (degree_sub_le _ _).trans (max_le (degree_chebyshev_U_le k) ?_)
          rcases k with _ | k'
          · simp [Polynomial.Chebyshev.U_neg_one]
          · have h := degree_chebyshev_U_le k'
            rw [show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by omega]
            exact h.trans (Nat.cast_le.mpr (by omega))
        calc (C ((am (m + 1 + k) + am (m - k)) / (2 ^ m * (1 + am 0)))).degree +
              (Chebyshev.U ℝ (k : ℤ) - Chebyshev.U ℝ ((k : ℤ) - 1)).degree
            ≤ 0 + (k : WithBot ℕ) := add_le_add degree_C_le hsum_deg
          _ ≤ (m : WithBot ℕ) := by rw [zero_add]; exact Nat.cast_le.mpr hkm
      have hdeg_eq : (∑ k ∈ Finset.range (m + 1),
          C ((am (m + 1 + k) + am (m - k)) / (2 ^ m * (1 + am 0))) *
            (Chebyshev.U ℝ (k : ℤ) - Chebyshev.U ℝ ((k : ℤ) - 1))).natDegree = m :=
        le_antisymm hdeg_le (le_natDegree_of_ne_zero (by rw [hcoeff_m]; exact one_ne_zero))
      refine ⟨?_, hdeg_eq⟩
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_m]
    · -- Orthogonality of `Q m` to `X ^ l` for `l < m` with weight `(1 + x) g(x)`
      have hre_inner :
          ((intervalWeightInner g (fun x : ℝ ↦ 1 + x) (X ^ l) (Q m) : ℝ) : ℂ) = 0 := by
        have hcont_rpoly : ∀ p : ℝ[X], Continuous fun x : ℝ ↦ p.eval x := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
          | monomial n c =>
            simp only [Polynomial.eval_monomial]
            exact continuous_const.mul (continuous_pow n)
        have hsub := integral_szegoCircleMeasure_re hsz
          (Φ := fun x : ℝ ↦ x ^ l * (1 + x) * (Q m).eval x)
          (((continuous_pow l).mul (continuous_const.add continuous_id)).mul
            (hcont_rpoly (Q m))).continuousOn
        have h2pi : (intervalWeightInner g (fun x : ℝ ↦ 1 + x) (X ^ l) (Q m) : ℝ) =
            (2 * Real.pi) *
              ∫ z : Circle, (z : ℂ).re ^ l * (1 + (z : ℂ).re) * (Q m).eval (z : ℂ).re ∂ν := by
          rw [intervalWeightInner_def]
          rw [hsub]
          simp only [eval_pow, eval_X]
          have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi_ne]
          congr 1; ext θ; ring
        have h_ofReal_int :
            ((∫ z : Circle,
              (z : ℂ).re ^ l * (1 + (z : ℂ).re) * (Q m).eval (z : ℂ).re ∂ν : ℝ) : ℂ) =
              ∫ z : Circle,
                (((z : ℂ).re ^ l * (1 + (z : ℂ).re) * (Q m).eval (z : ℂ).re : ℝ) : ℂ) ∂ν := by
          have hre_cont : Continuous fun z : Circle ↦ (z : ℂ).re :=
            Complex.continuous_re.comp continuous_subtype_val
          have hcont : Continuous (fun z : Circle ↦
              (z : ℂ).re ^ l * (1 + (z : ℂ).re) * (Q m).eval (z : ℂ).re) :=
            ((hre_cont.pow l).mul (continuous_const.add hre_cont)).mul
              ((hcont_rpoly (Q m)).comp hre_cont)
          exact (Complex.ofRealCLM.integral_comp_comm
            (integrable_of_continuous_circle ν hcont)).symm
        rw [h2pi, Complex.ofReal_mul, h_ofReal_int]
        have hzero_int : (∫ z : Circle,
            (((z : ℂ).re ^ l * (1 + (z : ℂ).re) * (Q m).eval (z : ℂ).re : ℝ) : ℂ) ∂ν) = 0 := by
          have hrew_fn : (fun z : Circle ↦
              (((z : ℂ).re ^ l * (1 + (z : ℂ).re) * (Q m).eval (z : ℂ).re : ℝ) : ℂ)) =
              fun z : Circle ↦
                1 / ((2 : ℂ) ^ (m + l + 1) *
                  (1 + (opucPhi ν (2 * m + 1)).eval 0)) *
                  ((paraOrthogPoly ν (2 * m + 1) 1).eval (z : ℂ) *
                    starRingEnd ℂ
                      (∑ j ∈ Finset.range (l + 1),
                        (Nat.choose l j : ℂ) *
                          ((z : ℂ) ^ (m + l - 2 * j) + (z : ℂ) ^ (m + l - 2 * j + 1)))) := by
            ext z
            obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, Circle.exp φ = z := by
              refine ⟨Complex.arg (z : ℂ), Subtype.ext ?_⟩
              have h1 := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
              rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
              rw [Circle.coe_exp, h1]
            subst hφ
            have hcos_φ : (Circle.exp φ : ℂ).re = Real.cos φ := by simp [Circle.coe_exp]
            have h1_add_cos : 1 + Real.cos φ = (Real.sqrt 2 * Real.cos (φ / 2)) ^ 2 := by
              have h := Real.cos_two_mul (φ / 2)
              have hsc := Real.sin_sq_add_cos_sq (φ / 2)
              rw [show 2 * (φ / 2) = φ by ring] at h
              rw [mul_pow, Real.sq_sqrt (by norm_num)]
              linarith
            rw [hcos_φ, h1_add_cos]
            have h1 : (((Real.cos φ) ^ l * (Real.sqrt 2 * Real.cos (φ / 2)) ^ 2 *
                  (Q m).eval (Real.cos φ) : ℝ) : ℂ) =
                ((Real.cos φ : ℂ) ^ l * ((Real.sqrt 2 : ℂ) * (Real.cos (φ / 2) : ℂ))) *
                  ((Real.sqrt 2 * Real.cos (φ / 2) * (Q m).eval (Real.cos φ) : ℝ) : ℂ) := by
              push_cast; ring
            rw [h1, hQ_eval m φ]
            have hcos_exp : (Real.cos φ : ℂ) =
                (1 / 2 : ℂ) * ((Circle.exp φ : ℂ) + ((Circle.exp φ : ℂ))⁻¹) := by
              have h2 := circle_add_inv_div_two (Circle.exp φ)
              rw [hcos_φ] at h2
              rw [← h2]; ring
            have hcos_half_exp : (Real.cos (φ / 2) : ℂ) =
                (1 / 2 : ℂ) * ((Circle.exp (φ / 2) : ℂ) + ((Circle.exp (φ / 2) : ℂ))⁻¹) := by
              have h := circle_add_inv_div_two (Circle.exp (φ / 2))
              have hre : (Circle.exp (φ / 2) : ℂ).re = Real.cos (φ / 2) := by
                rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
              rw [hre] at h
              rw [← h]; ring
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
                    ((Circle.exp φ : ℂ) ^ (m + l - 2 * j) +
                      (Circle.exp φ : ℂ) ^ (m + l - 2 * j + 1))) =
                ∑ j ∈ Finset.range (l + 1),
                  (Nat.choose l j : ℂ) *
                    (((Circle.exp φ : ℂ) ^ (m + l - 2 * j))⁻¹ +
                      ((Circle.exp φ : ℂ) ^ (m + l - 2 * j + 1))⁻¹) := by
              simp only [map_sum, map_mul, map_add, map_natCast, map_pow]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hconj_z : starRingEnd ℂ (Circle.exp φ : ℂ) = (Circle.exp φ : ℂ)⁻¹ := by
                rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
              rw [hconj_z, inv_pow, inv_pow]
            rw [hcos_exp, hcos_half_exp, mul_pow, hbinom, hconj_sum]
            have hhalf_factor : ((Circle.exp (φ / 2) : ℂ) + ((Circle.exp (φ / 2) : ℂ))⁻¹) *
                ((Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1))⁻¹ =
                ((Circle.exp φ : ℂ) ^ m)⁻¹ + ((Circle.exp φ : ℂ) ^ (m + 1))⁻¹ := by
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
              rw [add_mul, heq1, heq2]
            have hpow_cancel : ∀ j ∈ Finset.range (l + 1),
                ((Circle.exp φ : ℂ) ^ l)⁻¹ * (Circle.exp φ : ℂ) ^ (2 * j) *
                  (((Circle.exp (φ / 2) : ℂ) + ((Circle.exp (φ / 2) : ℂ))⁻¹) *
                    ((Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1))⁻¹) =
                ((Circle.exp φ : ℂ) ^ (m + l - 2 * j))⁻¹ +
                  ((Circle.exp φ : ℂ) ^ (m + l - 2 * j + 1))⁻¹ := by
              intro j hj
              rw [hhalf_factor, mul_add]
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
                    ((1 / 2 : ℂ) *
                      ((Circle.exp (φ / 2) : ℂ) + ((Circle.exp (φ / 2) : ℂ))⁻¹)))) *
                (1 / ((2 : ℂ) ^ m * (Real.sqrt 2 : ℂ) *
                  (1 + (opucPhi ν (2 * m + 1)).eval 0) *
                  (Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1)) *
                  (paraOrthogPoly ν (2 * m + 1) 1).eval (Circle.exp φ : ℂ)) =
                ((1 / 2 : ℂ) ^ l *
                  (((Circle.exp φ : ℂ) ^ l)⁻¹ *
                    ∑ j ∈ Finset.range (l + 1),
                      (Nat.choose l j : ℂ) * (Circle.exp φ : ℂ) ^ (2 * j)) *
                  ((1 / 2 : ℂ) *
                    ((Circle.exp (φ / 2) : ℂ) + ((Circle.exp (φ / 2) : ℂ))⁻¹))) *
                (1 / ((2 : ℂ) ^ m *
                  (1 + (opucPhi ν (2 * m + 1)).eval 0) *
                  (Circle.exp (φ / 2) : ℂ) ^ (2 * m + 1)) *
                  (paraOrthogPoly ν (2 * m + 1) 1).eval (Circle.exp φ : ℂ)) := by
              field_simp [hsqrt2_ne]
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
          simp only [Finset.mul_sum, map_sum, map_mul, map_add, map_natCast]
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
              (paraOrthogPoly ν (2 * m + 1) 1).eval (z : ℂ) :=
            hcont_poly _
          have hcont_conj_pow : ∀ d : ℕ, Continuous fun z : Circle ↦
              starRingEnd ℂ ((z : ℂ) ^ d) := fun d ↦
            Complex.continuous_conj.comp (hcont_val.pow d)
          have hcont_term : ∀ j : ℕ, Continuous fun z : Circle ↦
              (paraOrthogPoly ν (2 * m + 1) 1).eval (z : ℂ) *
                ((Nat.choose l j : ℂ) *
                  (starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) +
                    starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 1)))) := fun j ↦
            hcont_omega.mul (continuous_const.mul
              ((hcont_conj_pow (m + l - 2 * j)).add (hcont_conj_pow (m + l - 2 * j + 1))))
          have hint_sum : ∀ s : Finset ℕ,
              (∫ z : Circle, ∑ j ∈ s,
                (paraOrthogPoly ν (2 * m + 1) 1).eval (z : ℂ) *
                  ((Nat.choose l j : ℂ) *
                    (starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) +
                      starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 1)))) ∂ν) =
              ∑ j ∈ s, ∫ z : Circle,
                (paraOrthogPoly ν (2 * m + 1) 1).eval (z : ℂ) *
                  ((Nat.choose l j : ℂ) *
                    (starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) +
                      starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 1)))) ∂ν := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              have hcont_s : Continuous fun z : Circle ↦ ∑ j ∈ s,
                  (paraOrthogPoly ν (2 * m + 1) 1).eval (z : ℂ) *
                    ((Nat.choose l j : ℂ) *
                      (starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) +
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
          have horth1 := circlePolyInner_paraOrthog_X_pow hsupp 1
            (show 1 ≤ m + l - 2 * j by omega) (show m + l - 2 * j < 2 * m + 1 by omega)
          have horth2 := circlePolyInner_paraOrthog_X_pow hsupp 1
            (show 1 ≤ m + l - 2 * j + 1 by omega) (show m + l - 2 * j + 1 < 2 * m + 1 by omega)
          rw [MeasureTheory.circlePolyInner_def] at horth1 horth2
          simp only [eval_pow, eval_X] at horth1 horth2
          have hpull : (∫ z : Circle,
              (paraOrthogPoly ν (2 * m + 1) 1).eval (z : ℂ) *
                ((Nat.choose l j : ℂ) *
                  (starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) +
                    starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 1)))) ∂ν) =
              (Nat.choose l j : ℂ) *
                ((∫ z : Circle,
                  (paraOrthogPoly ν (2 * m + 1) 1).eval (z : ℂ) *
                    starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j)) ∂ν) +
                 (∫ z : Circle,
                  (paraOrthogPoly ν (2 * m + 1) 1).eval (z : ℂ) *
                    starRingEnd ℂ ((z : ℂ) ^ (m + l - 2 * j + 1)) ∂ν)) := by
            have hlin := MeasureTheory.integral_add
              (integrable_of_continuous_circle ν
                (hcont_omega.mul (hcont_conj_pow (m + l - 2 * j))))
              (integrable_of_continuous_circle ν
                (hcont_omega.mul (hcont_conj_pow (m + l - 2 * j + 1))))
            dsimp only [Pi.mul_apply] at hlin
            rw [← hlin, ← MeasureTheory.integral_const_mul]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
          rw [hpull, horth1, horth2, add_zero, mul_zero]
        rw [hzero_int, mul_zero]
      exact Complex.ofReal_eq_zero.mp hre_inner
  have hP₄_eq : P₄ = Q :=
    isIntervalMOPS_unique hsz
      ((continuous_const.add continuous_id).continuousOn)
      (fun x hx ↦ by simp only [Pi.add_apply, id_eq]; linarith [hx.1]) hP₄ hQ_mops
  rw [hP₄_eq]
  exact hQ_eval n θ

end Papers.arxiv_1705_06802
