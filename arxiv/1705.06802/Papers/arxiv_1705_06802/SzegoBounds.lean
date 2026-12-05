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

public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1705_06802.ParaOrthogonal

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Uniform Para-Orthogonal Bounds and Szegő-Class Interpolation Convergence

Formalization of Theorem 3 and Corollary 1 of `arXiv:1705.06802v1` for Szegő-class measures on
`Circle` whose Szegő function extends analytically across `Circle` without zeros on the closed
unit disk (`IsSzegoAnalyticNonvanishing`).

## Main declarations

* `theorem_3_para_orthogonal_bounds`: Theorem 3, proving uniform bounds
  `‖ω_n(z, τ)‖ ≤ A`, `B₁ ≤ ‖ω_n'(z, τ)‖ / n ≤ B₂`, and
  `(‖ω_n(z, τ)‖^2 / n^2) * ∑_{j=1}^n 1 / ‖z - z_j‖^2 ≤ L` for all `z : Circle` and sufficiently
  large `n`.
* `isAdmissibleCircleNodes_paraOrthog`: admissibility (`IsAdmissibleCircleNodes`) of the zeros of
  `paraOrthogPoly μ n τ` for `IsSzegoAnalyticNonvanishing μ`.
* `corollary_1_para_orthogonal_convergence`: Corollary 1, uniform convergence of Laurent Lagrange
  interpolation at the para-orthogonal zeros of `ω_n(·, τ)`.

## Source correspondence

* `main.tex` (`arXiv:1705.06802v1`), Section 2:
  - Theorem 3 (lines 167–175): `theorem_3_para_orthogonal_bounds`.
  - Corollary 1 (lines 180–189): `corollary_1_para_orthogonal_convergence`.
-/

@[expose] public section
noncomputable section

open Filter Finset MeasureTheory Metric Polynomial
open scoped Topology

namespace Papers.arxiv_1705_06802

/-! ### Derivative Identity for Reversed Polynomials on `Circle` -/

private lemma eval_circleStar_derivative_circle {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hdeg : P.degree ≤ (n : WithBot ℕ)) (z : Circle) :
    (z : ℂ) * (circleStar n P).derivative.eval (z : ℂ) =
      (n : ℂ) * (circleStar n P).eval (z : ℂ) -
        (z : ℂ) ^ (n - 1) * starRingEnd ℂ (P.derivative.eval (z : ℂ)) := by
  have hP_sum : P = ∑ j ∈ Finset.range (n + 1), C (P.coeff j) * X ^ j := by
    ext m
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hm
    · rfl
    · exact coeff_eq_zero_of_degree_lt
        (lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr (Nat.not_lt.mp hm)))
  have hP_deriv : P.derivative =
      ∑ j ∈ Finset.range (n + 1), C (P.coeff j * (j : ℂ)) * X ^ (j - 1) := by
    conv_lhs => rw [hP_sum]
    rw [derivative_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [derivative_C_mul, derivative_X_pow]
    change C (P.coeff j) * (C (j : ℂ) * X ^ (j - 1)) = C (P.coeff j * (j : ℂ)) * X ^ (j - 1)
    rw [← mul_assoc, ← map_mul]
  have hstar_deriv : (circleStar n P).derivative =
      ∑ k ∈ Finset.range (n + 1),
        C (starRingEnd ℂ (P.coeff (n - k)) * (k : ℂ)) * X ^ (k - 1) := by
    rw [circleStar_def, derivative_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [derivative_C_mul, derivative_X_pow]
    change C (starRingEnd ℂ (P.coeff (n - k))) * (C (k : ℂ) * X ^ (k - 1)) =
      C (starRingEnd ℂ (P.coeff (n - k)) * (k : ℂ)) * X ^ (k - 1)
    rw [← mul_assoc, ← map_mul]
  have hz_ne : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have hz_conj : starRingEnd ℂ (z : ℂ) = (z : ℂ)⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
  have h1 : (n : ℂ) * (circleStar n P).eval (z : ℂ) -
      (z : ℂ) * (circleStar n P).derivative.eval (z : ℂ) =
      ∑ k ∈ Finset.range (n + 1),
        starRingEnd ℂ (P.coeff (n - k)) * (((n - k : ℕ) : ℂ) * (z : ℂ) ^ k) := by
    rw [hstar_deriv, circleStar_def, eval_finsetSum, eval_finsetSum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    cases k with
    | zero => simp [mul_comm]
    | succ m =>
      have hpow : (z : ℂ) * (z : ℂ) ^ m = (z : ℂ) ^ (m + 1) := by rw [pow_succ']
      rw [Nat.succ_sub_one, Nat.cast_sub hk_le]
      calc (n : ℂ) * (starRingEnd ℂ (P.coeff (n - (m + 1))) * (z : ℂ) ^ (m + 1)) -
            (z : ℂ) * (starRingEnd ℂ (P.coeff (n - (m + 1))) * ((m + 1 : ℕ) : ℂ) * (z : ℂ) ^ m)
          = starRingEnd ℂ (P.coeff (n - (m + 1))) *
              ((n : ℂ) * (z : ℂ) ^ (m + 1) - ((m + 1 : ℕ) : ℂ) * ((z : ℂ) * (z : ℂ) ^ m)) := by
            ring
        _ = starRingEnd ℂ (P.coeff (n - (m + 1))) *
              (((n : ℂ) - ((m + 1 : ℕ) : ℂ)) * (z : ℂ) ^ (m + 1)) := by
            rw [hpow]; ring
  have h2 : ∑ k ∈ Finset.range (n + 1),
        starRingEnd ℂ (P.coeff (n - k)) * (((n - k : ℕ) : ℂ) * (z : ℂ) ^ k) =
      (z : ℂ) ^ (n - 1) * starRingEnd ℂ (P.derivative.eval (z : ℂ)) := by
    have hrefl : ∑ x ∈ Finset.range (n + 1),
          starRingEnd ℂ (P.coeff (n - x)) * (((n - x : ℕ) : ℂ) * (z : ℂ) ^ x) =
        ∑ j ∈ Finset.range (n + 1),
          starRingEnd ℂ (P.coeff j) * ((j : ℂ) * (z : ℂ) ^ (n - j)) := by
      have h0 := Finset.sum_range_reflect (fun j ↦
        starRingEnd ℂ (P.coeff j) * ((j : ℂ) * (z : ℂ) ^ (n - j))) (n + 1)
      simp only [Nat.add_succ_sub_one, Nat.add_zero] at h0
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]
    rw [hrefl, hP_deriv, eval_finsetSum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [eval_mul, eval_C, eval_pow, eval_X, map_mul, Complex.conj_natCast, map_pow, hz_conj]
    cases j with
    | zero => simp
    | succ m =>
      have hpow_eq : (z : ℂ) ^ (n - (m + 1)) = (z : ℂ) ^ (n - 1) * ((z : ℂ)⁻¹) ^ m := by
        have hsplit : n - 1 = (n - (m + 1)) + m := by omega
        rw [hsplit, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz_ne, one_pow, mul_one]
      rw [Nat.succ_sub_one, hpow_eq]
      ring
  have h3 := h1.trans h2
  linear_combination -h3

/-! ### Christoffel–Darboux Kernel and Para-Orthogonal Reproducing Identity -/

/-- The `n`-th Christoffel–Darboux kernel
`K_{n-1}(w₁, w₂) = ∑_{k < n} Φ_k(w₁) conj(Φ_k(w₂)) / ‖Φ_k‖_μ^2`. -/
def cdKernel (μ : Measure Circle) (n : ℕ) (w₁ w₂ : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n,
    ((opucPhi μ k).eval w₁ * starRingEnd ℂ ((opucPhi μ k).eval w₂)) / (opucNormSq μ k : ℂ)

/-- The polynomial `w₁ ↦ cdKernel μ n w₁ w₂` in `ℂ[X]`. -/
def cdKernelPoly (μ : Measure Circle) (n : ℕ) (w₂ : ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range n,
    C (starRingEnd ℂ ((opucPhi μ k).eval w₂) / (opucNormSq μ k : ℂ)) * opucPhi μ k

private lemma eval_cdKernelPoly (μ : Measure Circle) (n : ℕ) (w₁ w₂ : ℂ) :
    (cdKernelPoly μ n w₂).eval w₁ = cdKernel μ n w₁ w₂ := by
  simp only [cdKernelPoly, cdKernel, eval_finsetSum, eval_mul, eval_C]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma degree_cdKernelPoly_lt (μ : Measure Circle) {n : ℕ} (_hn : 1 ≤ n) (w₂ : ℂ) :
    (cdKernelPoly μ n w₂).degree < (n : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk ↦ ?_)
  have hk_lt : k < n := Finset.mem_range.mp hk
  calc (C (starRingEnd ℂ ((opucPhi μ k).eval w₂) / (opucNormSq μ k : ℂ)) * opucPhi μ k).degree
      ≤ (C (starRingEnd ℂ ((opucPhi μ k).eval w₂) / (opucNormSq μ k : ℂ))).degree +
          (opucPhi μ k).degree := degree_mul_le _ _
    _ ≤ 0 + (k : WithBot ℕ) := add_le_add degree_C_le (degree_opucPhi μ k).le
    _ = (k : WithBot ℕ) := zero_add _
    _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr hk_lt

private lemma cdKernel_conj_symm (μ : Measure Circle) (n : ℕ) (w₁ w₂ : ℂ) :
    starRingEnd ℂ (cdKernel μ n w₁ w₂) = cdKernel μ n w₂ w₁ := by
  simp only [cdKernel, map_sum, map_div₀, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma cdKernel_self_im (μ : Measure Circle) (n : ℕ) (w : ℂ) :
    (cdKernel μ n w w).im = 0 := by
  have h := congrArg Complex.im (cdKernel_conj_symm μ n w w)
  simp only [Complex.conj_im] at h
  linarith

private lemma cdKernel_self_re_eq (μ : Measure Circle) (n : ℕ) (w : ℂ) :
    (cdKernel μ n w w).re =
      ∑ k ∈ Finset.range n, ‖(opucPhi μ k).eval w‖ ^ 2 / opucNormSq μ k := by
  simp only [cdKernel, Complex.re_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_div, Complex.ofReal_re]

private lemma cdKernel_self_re_pos {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    0 < (cdKernel μ n w w).re := by
  rw [cdKernel_self_re_eq]
  refine Finset.sum_pos' (fun k _ ↦ div_nonneg (sq_nonneg _) (opucNormSq_nonneg μ k))
    ⟨0, Finset.mem_range.mpr hn, ?_⟩
  simp only [opucPhi_zero, eval_one, norm_one, one_pow]
  exact div_pos zero_lt_one (opucNormSq_pos hsupp 0)

private lemma christoffel_darboux_kernel {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (w₁ w₂ : ℂ) :
    (1 - w₁ * starRingEnd ℂ w₂) * cdKernel μ n w₁ w₂ =
      ((opucPhiStar μ n).eval w₁ * starRingEnd ℂ ((opucPhiStar μ n).eval w₂) -
        (opucPhi μ n).eval w₁ * starRingEnd ℂ ((opucPhi μ n).eval w₂)) /
        (opucNormSq μ n : ℂ) := by
  induction n with
  | zero => simp [cdKernel]
  | succ k ih =>
    rw [cdKernel, Finset.sum_range_succ, mul_add]
    change (1 - w₁ * starRingEnd ℂ w₂) * cdKernel μ k w₁ w₂ +
        (1 - w₁ * starRingEnd ℂ w₂) *
          (((opucPhi μ k).eval w₁ * starRingEnd ℂ ((opucPhi μ k).eval w₂)) /
            (opucNormSq μ k : ℂ)) = _
    rw [ih, opucNormSq_succ_eq_opucRho_mul hsupp k, Complex.ofReal_mul]
    let α : ℂ := verblunskyAlpha μ (k + 1)
    let A₁ : ℂ := (opucPhiStar μ k).eval w₁
    let B₁ : ℂ := w₁ * (opucPhi μ k).eval w₁
    let A₂ : ℂ := (opucPhiStar μ k).eval w₂
    let B₂ : ℂ := w₂ * (opucPhi μ k).eval w₂
    have hphi1 : (opucPhi μ (k + 1)).eval w₁ = B₁ + α * A₁ := by
      rw [opucPhi_succ_eq hsupp k, eval_add, eval_mul, eval_X, eval_mul, eval_C]
    have hphi2 : (opucPhi μ (k + 1)).eval w₂ = B₂ + α * A₂ := by
      rw [opucPhi_succ_eq hsupp k, eval_add, eval_mul, eval_X, eval_mul, eval_C]
    have hstar1 : (opucPhiStar μ (k + 1)).eval w₁ = A₁ + starRingEnd ℂ α * B₁ := by
      rw [opucPhiStar_succ_eq hsupp k, eval_add, eval_mul, eval_mul, eval_C, eval_X]
      dsimp only [A₁, B₁, α]; ring
    have hstar2 : (opucPhiStar μ (k + 1)).eval w₂ = A₂ + starRingEnd ℂ α * B₂ := by
      rw [opucPhiStar_succ_eq hsupp k, eval_add, eval_mul, eval_mul, eval_C, eval_X]
      dsimp only [A₂, B₂, α]; ring
    have hrho_c : (opucRho μ (k + 1) : ℂ) = 1 - α * starRingEnd ℂ α := by
      rw [opucRho_def, Complex.ofReal_sub, Complex.ofReal_one, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hrho_ne : (opucRho μ (k + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (opucRho_succ_pos hsupp k).ne'
    have hnk_ne : (opucNormSq μ k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (opucNormSq_pos hsupp k).ne'
    rw [hphi1, hphi2, hstar1, hstar2, hrho_c]
    rw [hrho_c] at hrho_ne
    dsimp only [A₁, B₁, A₂, B₂, α]
    dsimp only [α] at hrho_ne
    simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    generalize verblunskyAlpha μ (k + 1) = cα at hrho_ne ⊢
    generalize (opucPhi μ k).eval w₁ = p1
    generalize (opucPhiStar μ k).eval w₁ = s1
    generalize (opucPhi μ k).eval w₂ = p2
    generalize (opucPhiStar μ k).eval w₂ = s2
    generalize (opucNormSq μ k : ℂ) = nsq at hnk_ne ⊢
    have hrho_ne' : 1 - starRingEnd ℂ cα * cα ≠ 0 := by rwa [mul_comm (starRingEnd ℂ cα) cα]
    field_simp [hrho_ne, hrho_ne', hnk_ne]
    ring

private lemma cdKernel_at_paraOrthog_root {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (τ z_j : Circle)
    (hroot : (paraOrthogPoly μ n τ).eval (z_j : ℂ) = 0) (w₁ : ℂ) :
    (1 - w₁ * starRingEnd ℂ (z_j : ℂ)) * cdKernel μ n w₁ (z_j : ℂ) =
      (starRingEnd ℂ (τ : ℂ) * starRingEnd ℂ ((opucPhiStar μ n).eval (z_j : ℂ)) /
        (opucNormSq μ n : ℂ)) * (paraOrthogPoly μ n τ).eval w₁ := by
  rw [christoffel_darboux_kernel hsupp n w₁ (z_j : ℂ)]
  have hphi_root : (opucPhi μ n).eval (z_j : ℂ) =
      -((τ : ℂ) * (opucPhiStar μ n).eval (z_j : ℂ)) := by
    rw [paraOrthogPoly_def, eval_add, eval_mul, eval_C] at hroot
    exact eq_neg_of_add_eq_zero_left hroot
  have htau : (τ : ℂ) * starRingEnd ℂ (τ : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
  have htau' : starRingEnd ℂ (τ : ℂ) * (τ : ℂ) = 1 := by
    rw [mul_comm, htau]
  rw [hphi_root, paraOrthogPoly_def, eval_add, eval_mul, eval_C]
  simp only [map_neg, map_mul]
  calc ((opucPhiStar μ n).eval w₁ * starRingEnd ℂ ((opucPhiStar μ n).eval (z_j : ℂ)) -
        (opucPhi μ n).eval w₁ *
          -(starRingEnd ℂ (τ : ℂ) * starRingEnd ℂ ((opucPhiStar μ n).eval (z_j : ℂ)))) /
        (opucNormSq μ n : ℂ)
      = (starRingEnd ℂ ((opucPhiStar μ n).eval (z_j : ℂ)) / (opucNormSq μ n : ℂ)) *
          ((starRingEnd ℂ (τ : ℂ) * (τ : ℂ)) * (opucPhiStar μ n).eval w₁ +
            starRingEnd ℂ (τ : ℂ) * (opucPhi μ n).eval w₁) := by
          rw [htau']; ring
    _ = (starRingEnd ℂ (τ : ℂ) * starRingEnd ℂ ((opucPhiStar μ n).eval (z_j : ℂ)) /
          (opucNormSq μ n : ℂ)) *
          ((opucPhi μ n).eval w₁ + (τ : ℂ) * (opucPhiStar μ n).eval w₁) := by
          ring

private lemma cdKernel_paraOrthog_root_diag_norm {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) (τ z_j : Circle)
    (hroot : (paraOrthogPoly μ n τ).eval (z_j : ℂ) = 0) :
    (cdKernel μ n (z_j : ℂ) (z_j : ℂ)).re =
      ‖(opucPhiStar μ n).eval (z_j : ℂ)‖ *
        ‖(paraOrthogPoly μ n τ).derivative.eval (z_j : ℂ)‖ / opucNormSq μ n := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hroot
  have hQ_eval : Q.eval (z_j : ℂ) = (paraOrthogPoly μ n τ).derivative.eval (z_j : ℂ) := by
    have hd := congrArg (fun p : ℂ[X] ↦ p.derivative.eval (z_j : ℂ)) hQ
    rw [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X,
      eval_C, sub_self, zero_mul, add_zero] at hd
    exact hd.symm
  have hfac : ∀ w₁ : ℂ,
      1 - w₁ * starRingEnd ℂ (z_j : ℂ) = -starRingEnd ℂ (z_j : ℂ) * (w₁ - (z_j : ℂ)) := by
    intro w₁
    have hzz : (z_j : ℂ) * starRingEnd ℂ (z_j : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
    linear_combination -hzz
  have heq_off : ∀ w₁ : ℂ, w₁ ≠ (z_j : ℂ) →
      -starRingEnd ℂ (z_j : ℂ) * cdKernel μ n w₁ (z_j : ℂ) =
        (starRingEnd ℂ (τ : ℂ) * starRingEnd ℂ ((opucPhiStar μ n).eval (z_j : ℂ)) /
          (opucNormSq μ n : ℂ)) * Q.eval w₁ := by
    intro w₁ hw1
    have hid := cdKernel_at_paraOrthog_root hsupp n τ z_j hroot w₁
    rw [hfac, hQ, eval_mul, eval_sub, eval_X, eval_C] at hid
    have hsub_ne : w₁ - (z_j : ℂ) ≠ 0 := sub_ne_zero.mpr hw1
    have hid' : (w₁ - (z_j : ℂ)) * (-starRingEnd ℂ (z_j : ℂ) * cdKernel μ n w₁ (z_j : ℂ)) =
        (w₁ - (z_j : ℂ)) * ((starRingEnd ℂ (τ : ℂ) *
          starRingEnd ℂ ((opucPhiStar μ n).eval (z_j : ℂ)) /
          (opucNormSq μ n : ℂ)) * Q.eval w₁) := by
      linear_combination hid
    exact mul_left_cancel₀ hsub_ne hid'
  have hlhs_cont : Continuous (fun w₁ : ℂ ↦
      -starRingEnd ℂ (z_j : ℂ) * cdKernel μ n w₁ (z_j : ℂ)) := by
    rw [show (fun w₁ : ℂ ↦ -starRingEnd ℂ (z_j : ℂ) * cdKernel μ n w₁ (z_j : ℂ)) =
      fun w₁ : ℂ ↦ -starRingEnd ℂ (z_j : ℂ) * (cdKernelPoly μ n (z_j : ℂ)).eval w₁ by
        ext w₁; rw [eval_cdKernelPoly]]
    exact continuous_const.mul (cdKernelPoly μ n (z_j : ℂ)).continuous
  have hrhs_cont : Continuous (fun w₁ : ℂ ↦
      (starRingEnd ℂ (τ : ℂ) * starRingEnd ℂ ((opucPhiStar μ n).eval (z_j : ℂ)) /
        (opucNormSq μ n : ℂ)) * Q.eval w₁) :=
    continuous_const.mul Q.continuous
  have heq_at : -starRingEnd ℂ (z_j : ℂ) * cdKernel μ n (z_j : ℂ) (z_j : ℂ) =
      (starRingEnd ℂ (τ : ℂ) * starRingEnd ℂ ((opucPhiStar μ n).eval (z_j : ℂ)) /
        (opucNormSq μ n : ℂ)) * Q.eval (z_j : ℂ) := by
    have hnhds : (𝓝[≠] (z_j : ℂ)).NeBot := by
      rw [nhdsWithin_neBot]
      intro s hs
      obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
      refine ⟨(z_j : ℂ) + (r / 2 : ℝ), hrs ?_, ?_⟩
      · rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      · intro heq
        have h1 : (r / 2 : ℝ) = 0 :=
          Complex.ofReal_injective (add_left_cancel (heq.trans (add_zero (z_j : ℂ)).symm))
        linarith
    refine @tendsto_nhds_unique ℂ ℂ _ _
      (fun w₁ : ℂ ↦ -starRingEnd ℂ (z_j : ℂ) * cdKernel μ n w₁ (z_j : ℂ))
      (𝓝[≠] (z_j : ℂ)) _ _ hnhds
      ((hlhs_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
      (((hrhs_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w₁ hw1
    exact (heq_off w₁ hw1).symm
  rw [hQ_eval] at heq_at
  have hnorm_eq := congrArg norm heq_at
  rw [norm_mul, norm_neg, Complex.norm_conj, Circle.norm_coe, one_mul, norm_mul, norm_div,
    norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_of_nonneg (opucNormSq_nonneg μ n)] at hnorm_eq
  have hre_norm : ‖cdKernel μ n (z_j : ℂ) (z_j : ℂ)‖ = (cdKernel μ n (z_j : ℂ) (z_j : ℂ)).re := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, cdKernel_self_im, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (cdKernel_self_re_pos hsupp hn (z_j : ℂ)).le]
  rw [hre_norm, div_mul_eq_mul_div] at hnorm_eq
  exact hnorm_eq

private lemma cdKernel_reproducing_at_paraOrthog_nodes {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) (τ : Circle)
    {z_nodes : Fin n → Circle} (hz_inj : Function.Injective z_nodes)
    (hz_roots : ∀ j : Fin n, (paraOrthogPoly μ n τ).eval (z_nodes j : ℂ) = 0) (w₁ : ℂ) :
    cdKernel μ n w₁ w₁ =
      ∑ j : Fin n, cdKernel μ n (z_nodes j : ℂ) w₁ *
        (cdKernel μ n w₁ (z_nodes j : ℂ) / cdKernel μ n (z_nodes j : ℂ) (z_nodes j : ℂ)) := by
  let P : ℂ[X] := cdKernelPoly μ n w₁
  let R : ℂ[X] := P - ∑ j : Fin n,
    C (P.eval (z_nodes j : ℂ) / cdKernel μ n (z_nodes j : ℂ) (z_nodes j : ℂ)) *
      cdKernelPoly μ n (z_nodes j : ℂ)
  have hR_deg : R.degree < (n : WithBot ℕ) := by
    refine (degree_sub_le _ _).trans_lt (max_lt (degree_cdKernelPoly_lt μ hn w₁) ?_)
    refine (degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦ ?_)
    exact (degree_mul_le _ _).trans_lt (by
      calc (C (P.eval (z_nodes j : ℂ) / cdKernel μ n (z_nodes j : ℂ) (z_nodes j : ℂ))).degree +
            (cdKernelPoly μ n (z_nodes j : ℂ)).degree
          ≤ 0 + (cdKernelPoly μ n (z_nodes j : ℂ)).degree :=
            add_le_add degree_C_le le_rfl
        _ = (cdKernelPoly μ n (z_nodes j : ℂ)).degree := zero_add _
        _ < (n : WithBot ℕ) := degree_cdKernelPoly_lt μ hn (z_nodes j : ℂ))
  have hR_roots : ∀ i : Fin n, R.eval (z_nodes i : ℂ) = 0 := by
    intro i
    simp only [R, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_cdKernelPoly]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag_ne : cdKernel μ n (z_nodes i : ℂ) (z_nodes i : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      exact (cdKernel_self_re_pos hsupp hn (z_nodes i : ℂ)).ne' hre
    have hoff_zero : ∑ j ∈ Finset.univ.erase i,
        P.eval (z_nodes j : ℂ) / cdKernel μ n (z_nodes j : ℂ) (z_nodes j : ℂ) *
          cdKernel μ n (z_nodes i : ℂ) (z_nodes j : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hid := cdKernel_at_paraOrthog_root hsupp n τ (z_nodes j) (hz_roots j) (z_nodes i : ℂ)
      rw [hz_roots i, mul_zero] at hid
      have hfac_ne : 1 - (z_nodes i : ℂ) * starRingEnd ℂ (z_nodes j : ℂ) ≠ 0 := by
        intro h0
        have hzz : (z_nodes j : ℂ) * starRingEnd ℂ (z_nodes j : ℂ) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
        have hstar_ne : starRingEnd ℂ (z_nodes j : ℂ) ≠ 0 :=
          star_ne_zero.mpr (Circle.coe_ne_zero _)
        have heq_c : (z_nodes i : ℂ) = (z_nodes j : ℂ) := by
          have h1 : (z_nodes i : ℂ) * starRingEnd ℂ (z_nodes j : ℂ) =
              (z_nodes j : ℂ) * starRingEnd ℂ (z_nodes j : ℂ) :=
            (sub_eq_zero.mp h0).symm.trans hzz.symm
          exact mul_right_cancel₀ hstar_ne h1
        exact hij (hz_inj (Subtype.ext heq_c))
      have hk_zero : cdKernel μ n (z_nodes i : ℂ) (z_nodes j : ℂ) = 0 :=
        (mul_eq_zero.mp hid).resolve_left hfac_ne
      rw [hk_zero, mul_zero]
    rw [hoff_zero, add_zero, div_mul_cancel₀ _ hdiag_ne, sub_self]
  have hR_zero : R = 0 := by
    by_contra hne
    let S : Finset ℂ := Finset.univ.image (fun i : Fin n ↦ (z_nodes i : ℂ))
    have hS_card : S.card = n := by
      rw [Finset.card_image_of_injective _ (fun i j h ↦ hz_inj (Subtype.ext h)), Finset.card_univ,
        Fintype.card_fin]
    have hR_natDeg : R.natDegree < S.card := by
      rw [hS_card]
      have h1 := degree_eq_natDegree hne
      rw [h1, Nat.cast_lt] at hR_deg
      exact hR_deg
    exact hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R S
      (fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hR_roots i) hR_natDeg)
  have heval_w1 := congrArg (fun p : ℂ[X] ↦ p.eval w₁) hR_zero
  simp only [R, P, eval_zero, eval_sub, eval_finsetSum, eval_mul, eval_C,
    eval_cdKernelPoly] at heval_w1
  rw [sub_eq_zero] at heval_w1
  rw [heval_w1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_comm (cdKernel μ n (z_nodes j : ℂ) w₁)]

/-! ### Theorem 3 and Corollary 1 -/

private lemma geom_weighted_sum_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) ≤ r / (1 - r) ^ 2 := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hid : (1 - r) * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * r ^ k =
      (∑ k ∈ Finset.range n, r ^ k) - (n : ℝ) * r ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
      push_cast
      rw [pow_succ']
      ring
  have hgeom_le : (∑ k ∈ Finset.range n, r ^ k) ≤ (1 - r)⁻¹ := by
    have h1 : (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
      rw [mul_comm (1 - r), geom_sum_mul_neg]
    have h2 : (1 - r) * ∑ k ∈ Finset.range n, r ^ k ≤ 1 := by
      linarith [pow_nonneg hr0.le n]
    have h3 : (∑ k ∈ Finset.range n, r ^ k) ≤ 1 / (1 - r) :=
      (le_div_iff₀' h1r_pos).mpr h2
    rwa [one_div] at h3
  have hsum_le : ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * r ^ k ≤ (1 - r) ^ (-2 : ℤ) := by
    have hnonneg : 0 ≤ (n : ℝ) * r ^ n := by positivity
    have h1 : (1 - r) * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * r ^ k ≤ (1 - r)⁻¹ := by
      linarith
    have h2 : ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * r ^ k ≤ (1 - r)⁻¹ / (1 - r) :=
      (le_div_iff₀' h1r_pos).mpr h1
    have hpow : (1 - r)⁻¹ / (1 - r) = (1 - r) ^ (-2 : ℤ) := by
      rw [div_eq_mul_inv, zpow_neg, zpow_two, mul_inv]
    rwa [hpow] at h2
  calc ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)
      = r * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * r ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ']; ring
    _ ≤ r * (1 - r) ^ (-2 : ℤ) := mul_le_mul_of_nonneg_left hsum_le hr0.le
    _ = r / (1 - r) ^ 2 := by
          rw [div_eq_mul_inv, zpow_neg, zpow_two]; ring

/-- **Theorem 3**: for a Szegő-class measure `μ` on `Circle` whose Szegő
function extends analytically across `Circle` without zeros on the closed unit disk, the
para-orthogonal polynomials `ω_n(z, τ) = Φ_n(z) + τ Φ_n^*(z)` (`|τ| = 1`) satisfy uniform bounds
on `‖ω_n‖`, `‖ω_n'‖ / n`, and squared reciprocal distances to the zeros of `ω_n(·, τ)` for all
sufficiently large `n`. -/
theorem theorem_3_para_orthogonal_bounds {μ : Measure Circle}
    (hsz : IsSzegoAnalyticNonvanishing μ) (τ : Circle) :
    ∃ (A B₁ B₂ L : ℝ) (N : ℕ), 0 < A ∧ 0 < B₁ ∧ 0 < B₂ ∧ 0 < L ∧ 1 ≤ N ∧
      ∀ {n : ℕ}, N ≤ n → ∀ (z_nodes : Fin n → Circle),
        Function.Injective z_nodes →
        (∀ j : Fin n, (paraOrthogPoly μ n τ).eval (z_nodes j : ℂ) = 0) →
        ∀ z : Circle,
          ‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ ≤ A ∧
          B₁ ≤ ‖(paraOrthogPoly μ n τ).derivative.eval (z : ℂ)‖ / (n : ℝ) ∧
          ‖(paraOrthogPoly μ n τ).derivative.eval (z : ℂ)‖ / (n : ℝ) ≤ B₂ ∧
          (‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ ^ 2 / (n : ℝ) ^ 2) *
            ∑ j : Fin n, 1 / ‖(z : ℂ) - (z_nodes j : ℂ)‖ ^ 2 ≤ L := by
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_of_isSzegoAnalyticNonvanishing hsz
  have hsupp : μ.support.Infinite := infinite_support_of_isSzegoAnalyticNonvanishing hsz
  obtain ⟨C, r, hC, hr0, hr1, hα⟩ := nevai_totik_geometric_decay hsz
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hstar_norm : ∀ (k : ℕ) (z : Circle),
      ‖(opucPhiStar μ k).eval (z : ℂ)‖ = ‖(opucPhi μ k).eval (z : ℂ)‖ := by
    intro k z
    rw [opucPhiStar_def, eval_circleStar_circle k (degree_opucPhi μ k).le z, norm_mul, norm_pow,
      Circle.norm_coe, one_pow, one_mul, Complex.norm_conj]
  let M₀ : ℝ := Real.exp (C * r / (1 - r))
  have hM₀_ge1 : 1 ≤ M₀ := Real.one_le_exp (by positivity)
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀_ge1
  have hphi_upper : ∀ (n : ℕ) (z : Circle), ‖(opucPhi μ n).eval (z : ℂ)‖ ≤ M₀ := by
    intro n z
    have hind : ‖(opucPhi μ n).eval (z : ℂ)‖ ≤
        Real.exp (C * ∑ k ∈ Finset.range n, r ^ (k + 1)) := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [opucPhi_succ_eq hsupp k, eval_add, eval_mul, eval_X, eval_mul, eval_C]
        have hstep : ‖(z : ℂ) * (opucPhi μ k).eval (z : ℂ) +
              verblunskyAlpha μ (k + 1) * (opucPhiStar μ k).eval (z : ℂ)‖ ≤
            (1 + C * r ^ (k + 1)) * ‖(opucPhi μ k).eval (z : ℂ)‖ := by
          calc ‖(z : ℂ) * (opucPhi μ k).eval (z : ℂ) +
                verblunskyAlpha μ (k + 1) * (opucPhiStar μ k).eval (z : ℂ)‖
              ≤ ‖(z : ℂ) * (opucPhi μ k).eval (z : ℂ)‖ +
                  ‖verblunskyAlpha μ (k + 1) * (opucPhiStar μ k).eval (z : ℂ)‖ := norm_add_le _ _
            _ = ‖(opucPhi μ k).eval (z : ℂ)‖ +
                  ‖verblunskyAlpha μ (k + 1)‖ * ‖(opucPhi μ k).eval (z : ℂ)‖ := by
                  rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, hstar_norm]
            _ ≤ ‖(opucPhi μ k).eval (z : ℂ)‖ +
                  (C * r ^ (k + 1)) * ‖(opucPhi μ k).eval (z : ℂ)‖ := by
                  gcongr; exact hα (k + 1)
            _ = (1 + C * r ^ (k + 1)) * ‖(opucPhi μ k).eval (z : ℂ)‖ := by ring
        have hexp : 1 + C * r ^ (k + 1) ≤ Real.exp (C * r ^ (k + 1)) := by
          linarith [Real.add_one_le_exp (C * r ^ (k + 1))]
        calc ‖(z : ℂ) * (opucPhi μ k).eval (z : ℂ) +
              verblunskyAlpha μ (k + 1) * (opucPhiStar μ k).eval (z : ℂ)‖
            ≤ Real.exp (C * r ^ (k + 1)) * ‖(opucPhi μ k).eval (z : ℂ)‖ :=
              hstep.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
          _ ≤ Real.exp (C * r ^ (k + 1)) *
                Real.exp (C * ∑ j ∈ Finset.range k, r ^ (j + 1)) :=
              mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
          _ = Real.exp (C * ∑ j ∈ Finset.range (k + 1), r ^ (j + 1)) := by
              rw [← Real.exp_add, Finset.sum_range_succ]; ring_nf
    have hsum_le : ∑ k ∈ Finset.range n, r ^ (k + 1) ≤ r / (1 - r) := by
      have h1 : ∑ k ∈ Finset.range n, r ^ (k + 1) = r * ∑ k ∈ Finset.range n, r ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
      have h2 : (1 - r) * ∑ k ∈ Finset.range n, r ^ k ≤ 1 := by
        rw [mul_comm (1 - r), geom_sum_mul_neg]; linarith [pow_nonneg hr0.le n]
      rw [h1, le_div_iff₀ h1r_pos]
      nlinarith
    have hmul_le : C * ∑ k ∈ Finset.range n, r ^ (k + 1) ≤ C * r / (1 - r) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hsum_le hC.le
    exact hind.trans (Real.exp_le_exp.mpr hmul_le)
  have htend_alpha : Tendsto (fun k : ℕ ↦ C * r ^ (k + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ r ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    have h2 : Tendsto (fun k : ℕ ↦ (C * r) * r ^ k) atTop (nhds ((C * r) * 0)) :=
      h1.const_mul (C * r)
    rw [mul_zero] at h2
    exact h2.congr fun k ↦ by rw [pow_succ']; ring
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_alpha (1 / 2) (by norm_num)
  have hα_half : ∀ k ≥ N₀, C * r ^ (k + 1) ≤ 1 / 2 := fun k hk ↦ by
    have h := hN₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  obtain ⟨z₀, _, hz₀_min⟩ := (isCompact_univ : IsCompact (Set.univ : Set Circle)).exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set Circle).Nonempty)
    ((opucPhi μ N₀).continuous.comp continuous_subtype_val).norm.continuousOn
  let m₀ : ℝ := ‖(opucPhi μ N₀).eval (z₀ : ℂ)‖
  have hm₀_pos : 0 < m₀ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hlt := opucPhi_eval_root_norm_lt_one hsupp N₀ h0
    simp at hlt
  let m₁ : ℝ := m₀ * Real.exp (-2 * C * r / (1 - r))
  have hm₁_pos : 0 < m₁ := mul_pos hm₀_pos (Real.exp_pos _)
  have hphi_lower : ∀ {n : ℕ}, N₀ ≤ n → ∀ z : Circle, m₁ ≤ ‖(opucPhi μ n).eval (z : ℂ)‖ := by
    intro n hn z
    have hind : m₀ * Real.exp (-2 * C * ∑ k ∈ Finset.Ico N₀ n, r ^ (k + 1)) ≤
        ‖(opucPhi μ n).eval (z : ℂ)‖ := by
      induction n, hn using Nat.le_induction with
      | base =>
        simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
        exact hz₀_min trivial
      | succ k hk ih =>
        have hstep : (1 - C * r ^ (k + 1)) * ‖(opucPhi μ k).eval (z : ℂ)‖ ≤
            ‖(opucPhi μ (k + 1)).eval (z : ℂ)‖ := by
          rw [opucPhi_succ_eq hsupp k, eval_add, eval_mul, eval_X, eval_mul, eval_C]
          have htri := norm_sub_norm_le ((z : ℂ) * (opucPhi μ k).eval (z : ℂ))
            (-(verblunskyAlpha μ (k + 1) * (opucPhiStar μ k).eval (z : ℂ)))
          rw [sub_neg_eq_add, norm_neg, norm_mul, Circle.norm_coe, one_mul, norm_mul,
            hstar_norm] at htri
          have hαk : ‖verblunskyAlpha μ (k + 1)‖ * ‖(opucPhi μ k).eval (z : ℂ)‖ ≤
              (C * r ^ (k + 1)) * ‖(opucPhi μ k).eval (z : ℂ)‖ :=
            mul_le_mul_of_nonneg_right (hα (k + 1)) (norm_nonneg _)
          linarith
        have hx : 0 ≤ C * r ^ (k + 1) := by positivity
        have hx_half : C * r ^ (k + 1) ≤ 1 / 2 := hα_half k hk
        have hexp_low : Real.exp (-2 * (C * r ^ (k + 1))) ≤ 1 - C * r ^ (k + 1) := by
          have h1 : Real.exp (-2 * (C * r ^ (k + 1))) ≤ (1 + 2 * (C * r ^ (k + 1)))⁻¹ := by
            rw [show (-2 : ℝ) * (C * r ^ (k + 1)) = -(2 * (C * r ^ (k + 1))) by ring,
              Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by linarith)]
            linarith [Real.add_one_le_exp (2 * (C * r ^ (k + 1)))]
          have h2 : (1 + 2 * (C * r ^ (k + 1)))⁻¹ ≤ 1 - C * r ^ (k + 1) := by
            refine (inv_le_iff_one_le_mul₀' (by linarith)).mpr ?_
            have hmul : (1 + 2 * (C * r ^ (k + 1))) * (1 - C * r ^ (k + 1)) =
                1 + (C * r ^ (k + 1)) * (1 - 2 * (C * r ^ (k + 1))) := by ring
            nlinarith
          exact h1.trans h2
        calc m₀ * Real.exp (-2 * C * ∑ j ∈ Finset.Ico N₀ (k + 1), r ^ (j + 1))
            = Real.exp (-2 * (C * r ^ (k + 1))) *
                (m₀ * Real.exp (-2 * C * ∑ j ∈ Finset.Ico N₀ k, r ^ (j + 1))) := by
                rw [Finset.sum_Ico_succ_top hk, mul_add, Real.exp_add]
                ring_nf
          _ ≤ (1 - C * r ^ (k + 1)) * ‖(opucPhi μ k).eval (z : ℂ)‖ :=
                mul_le_mul hexp_low ih (by positivity) (by linarith)
          _ ≤ ‖(opucPhi μ (k + 1)).eval (z : ℂ)‖ := hstep
    have hsum_le : ∑ k ∈ Finset.Ico N₀ n, r ^ (k + 1) ≤ r / (1 - r) := by
      have hsub : ∑ k ∈ Finset.Ico N₀ n, r ^ (k + 1) ≤ ∑ k ∈ Finset.range n, r ^ (k + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2) fun _ _ _ ↦ by positivity
      have h1 : ∑ k ∈ Finset.range n, r ^ (k + 1) = r * ∑ k ∈ Finset.range n, r ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
      have h2 : (1 - r) * ∑ k ∈ Finset.range n, r ^ k ≤ 1 := by
        rw [mul_comm (1 - r), geom_sum_mul_neg]; linarith [pow_nonneg hr0.le n]
      calc ∑ k ∈ Finset.Ico N₀ n, r ^ (k + 1)
          ≤ r * ∑ k ∈ Finset.range n, r ^ k := h1 ▸ hsub
        _ ≤ r / (1 - r) := (le_div_iff₀ h1r_pos).mpr (by nlinarith)
    have hexp_mono : Real.exp (-2 * C * r / (1 - r)) ≤
        Real.exp (-2 * C * ∑ k ∈ Finset.Ico N₀ n, r ^ (k + 1)) := by
      apply Real.exp_le_exp.mpr
      have h1 : -2 * C * r / (1 - r) = (-2 * C) * (r / (1 - r)) := by ring
      rw [h1]
      exact mul_le_mul_of_nonpos_left hsum_le (by linarith)
    exact (mul_le_mul_of_nonneg_left hexp_mono hm₀_pos.le).trans hind
  have hderiv_upper : ∀ (n : ℕ) (z : Circle),
      max ‖(opucPhi μ n).derivative.eval (z : ℂ)‖
        ‖(opucPhiStar μ n).derivative.eval (z : ℂ)‖ ≤ (n : ℝ) * M₀ ^ 2 := by
    intro n z
    let P : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, (1 + C * r ^ (j + 1))
    have hP_ge1 : ∀ k : ℕ, 1 ≤ P k := by
      intro k
      induction k with
      | zero => simp [P]
      | succ k ih =>
        dsimp only [P] at ih ⊢
        rw [Finset.prod_range_succ]
        have hterm : 1 ≤ 1 + C * r ^ (k + 1) := by
          linarith [show 0 ≤ C * r ^ (k + 1) by positivity]
        nlinarith
    have hP_le : ∀ k : ℕ, P k ≤ M₀ := by
      intro k
      have h1 : P k ≤ Real.exp (C * ∑ j ∈ Finset.range k, r ^ (j + 1)) := by
        induction k with
        | zero => simp [P]
        | succ k ih =>
          dsimp only [P] at ih ⊢
          rw [Finset.prod_range_succ, Finset.sum_range_succ, mul_add C, Real.exp_add]
          have hexp : 1 + C * r ^ (k + 1) ≤ Real.exp (C * r ^ (k + 1)) := by
            linarith [Real.add_one_le_exp (C * r ^ (k + 1))]
          exact mul_le_mul ih hexp (by positivity) (by positivity)
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hsum : ∑ j ∈ Finset.range k, r ^ (j + 1) ≤ r / (1 - r) := by
        have h2 : ∑ j ∈ Finset.range k, r ^ (j + 1) = r * ∑ j ∈ Finset.range k, r ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
        have h3 : (1 - r) * ∑ j ∈ Finset.range k, r ^ j ≤ 1 := by
          rw [mul_comm (1 - r), geom_sum_mul_neg]; linarith [pow_nonneg hr0.le k]
        rw [h2, le_div_iff₀ h1r_pos]; nlinarith
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hsum hC.le
    have hind : max ‖(opucPhi μ n).derivative.eval (z : ℂ)‖
        ‖(opucPhiStar μ n).derivative.eval (z : ℂ)‖ ≤ (n : ℝ) * M₀ * P n := by
      induction n with
      | zero => simp [P]
      | succ k ih =>
        let Dk : ℝ := max ‖(opucPhi μ k).derivative.eval (z : ℂ)‖
          ‖(opucPhiStar μ k).derivative.eval (z : ℂ)‖
        have hd1 : (opucPhi μ (k + 1)).derivative.eval (z : ℂ) =
            (opucPhi μ k).eval (z : ℂ) + (z : ℂ) * (opucPhi μ k).derivative.eval (z : ℂ) +
              verblunskyAlpha μ (k + 1) * (opucPhiStar μ k).derivative.eval (z : ℂ) := by
          simp only [opucPhi_succ_eq hsupp k, derivative_add, derivative_mul, derivative_X,
            derivative_C, one_mul, zero_mul, zero_add, eval_add, eval_mul, eval_X, eval_C]
        have hd2 : (opucPhiStar μ (k + 1)).derivative.eval (z : ℂ) =
            (opucPhiStar μ k).derivative.eval (z : ℂ) +
              starRingEnd ℂ (verblunskyAlpha μ (k + 1)) * (opucPhi μ k).eval (z : ℂ) +
              starRingEnd ℂ (verblunskyAlpha μ (k + 1)) * (z : ℂ) *
                (opucPhi μ k).derivative.eval (z : ℂ) := by
          simp only [opucPhiStar_succ_eq hsupp k, derivative_add, derivative_mul, derivative_C,
            derivative_X, mul_one, zero_mul, zero_add, eval_add, eval_mul, eval_C, eval_X]
          ring
        have hb1 : ‖(opucPhi μ (k + 1)).derivative.eval (z : ℂ)‖ ≤
            (1 + C * r ^ (k + 1)) * (Dk + M₀) := by
          rw [hd1]
          calc ‖(opucPhi μ k).eval (z : ℂ) + (z : ℂ) * (opucPhi μ k).derivative.eval (z : ℂ) +
                verblunskyAlpha μ (k + 1) * (opucPhiStar μ k).derivative.eval (z : ℂ)‖
              ≤ ‖(opucPhi μ k).eval (z : ℂ)‖ +
                  ‖(z : ℂ) * (opucPhi μ k).derivative.eval (z : ℂ)‖ +
                  ‖verblunskyAlpha μ (k + 1) * (opucPhiStar μ k).derivative.eval (z : ℂ)‖ :=
                (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
            _ ≤ M₀ + Dk + (C * r ^ (k + 1)) * Dk := by
                rw [norm_mul, Circle.norm_coe, one_mul, norm_mul]
                gcongr
                · exact hphi_upper k z
                · exact le_max_left _ _
                · exact hα (k + 1)
                · exact le_max_right _ _
            _ ≤ (1 + C * r ^ (k + 1)) * (Dk + M₀) := by
                have : 0 ≤ (C * r ^ (k + 1)) * M₀ := by positivity
                linarith
        have hb2 : ‖(opucPhiStar μ (k + 1)).derivative.eval (z : ℂ)‖ ≤
            (1 + C * r ^ (k + 1)) * (Dk + M₀) := by
          rw [hd2]
          calc ‖(opucPhiStar μ k).derivative.eval (z : ℂ) +
                starRingEnd ℂ (verblunskyAlpha μ (k + 1)) * (opucPhi μ k).eval (z : ℂ) +
                starRingEnd ℂ (verblunskyAlpha μ (k + 1)) * (z : ℂ) *
                  (opucPhi μ k).derivative.eval (z : ℂ)‖
              ≤ ‖(opucPhiStar μ k).derivative.eval (z : ℂ)‖ +
                  ‖starRingEnd ℂ (verblunskyAlpha μ (k + 1)) * (opucPhi μ k).eval (z : ℂ)‖ +
                  ‖starRingEnd ℂ (verblunskyAlpha μ (k + 1)) * (z : ℂ) *
                    (opucPhi μ k).derivative.eval (z : ℂ)‖ :=
                (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
            _ ≤ Dk + (C * r ^ (k + 1)) * M₀ + (C * r ^ (k + 1)) * Dk := by
                rw [norm_mul, Complex.norm_conj, norm_mul, norm_mul, Complex.norm_conj,
                  Circle.norm_coe, mul_one]
                gcongr
                · exact le_max_right _ _
                · exact hα (k + 1)
                · exact hphi_upper k z
                · exact hα (k + 1)
                · exact le_max_left _ _
            _ ≤ (1 + C * r ^ (k + 1)) * (Dk + M₀) := by nlinarith [hM₀_pos]
        have hP_succ : P (k + 1) = (1 + C * r ^ (k + 1)) * P k := by
          dsimp [P]; rw [Finset.prod_range_succ, mul_comm]
        calc max ‖(opucPhi μ (k + 1)).derivative.eval (z : ℂ)‖
              ‖(opucPhiStar μ (k + 1)).derivative.eval (z : ℂ)‖
            ≤ (1 + C * r ^ (k + 1)) * (Dk + M₀) := max_le hb1 hb2
          _ ≤ (1 + C * r ^ (k + 1)) * ((k : ℝ) * M₀ * P k + M₀ * P k) := by
              gcongr
              exact le_mul_of_one_le_right hM₀_pos.le (hP_ge1 k)
          _ = ((k + 1 : ℕ) : ℝ) * M₀ * P (k + 1) := by
              rw [hP_succ]; push_cast; ring
    calc max ‖(opucPhi μ n).derivative.eval (z : ℂ)‖
          ‖(opucPhiStar μ n).derivative.eval (z : ℂ)‖
        ≤ (n : ℝ) * M₀ * P n := hind
      _ ≤ (n : ℝ) * M₀ * M₀ := by gcongr; exact hP_le n
      _ = (n : ℝ) * M₀ ^ 2 := by ring
  let C_star : ℝ := C * (M₀ + M₀ ^ 2) * (r / (1 - r) ^ 2)
  have hC_star_pos : 0 < C_star := by positivity
  have hstar_deriv_upper : ∀ (n : ℕ) (z : Circle),
      ‖(opucPhiStar μ n).derivative.eval (z : ℂ)‖ ≤ C_star := by
    intro n z
    have hind : ‖(opucPhiStar μ n).derivative.eval (z : ℂ)‖ ≤
        C * (M₀ + M₀ ^ 2) * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) := by
      induction n with
      | zero => simp
      | succ k ih =>
        have hd2 : (opucPhiStar μ (k + 1)).derivative.eval (z : ℂ) =
            (opucPhiStar μ k).derivative.eval (z : ℂ) +
              starRingEnd ℂ (verblunskyAlpha μ (k + 1)) *
                ((opucPhi μ k).eval (z : ℂ) + (z : ℂ) * (opucPhi μ k).derivative.eval (z : ℂ)) := by
          simp only [opucPhiStar_succ_eq hsupp k, derivative_add, derivative_mul, derivative_C,
            derivative_X, mul_one, zero_mul, zero_add, eval_add, eval_mul, eval_C, eval_X]
          ring
        have hstep : ‖(opucPhiStar μ (k + 1)).derivative.eval (z : ℂ)‖ ≤
            ‖(opucPhiStar μ k).derivative.eval (z : ℂ)‖ +
              C * (M₀ + M₀ ^ 2) * (((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) := by
          rw [hd2]
          calc ‖(opucPhiStar μ k).derivative.eval (z : ℂ) +
                starRingEnd ℂ (verblunskyAlpha μ (k + 1)) *
                  ((opucPhi μ k).eval (z : ℂ) + (z : ℂ) * (opucPhi μ k).derivative.eval (z : ℂ))‖
              ≤ ‖(opucPhiStar μ k).derivative.eval (z : ℂ)‖ +
                  ‖verblunskyAlpha μ (k + 1)‖ *
                    (‖(opucPhi μ k).eval (z : ℂ)‖ + ‖(opucPhi μ k).derivative.eval (z : ℂ)‖) := by
                refine (norm_add_le _ _).trans
                  (add_le_add_right ?_ ‖(opucPhiStar μ k).derivative.eval (z : ℂ)‖)
                rw [norm_mul, Complex.norm_conj]
                refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
                rw [norm_mul, Circle.norm_coe, one_mul]
            _ ≤ ‖(opucPhiStar μ k).derivative.eval (z : ℂ)‖ +
                  (C * r ^ (k + 1)) * (M₀ + (k : ℝ) * M₀ ^ 2) := by
                gcongr
                · exact hα (k + 1)
                · exact hphi_upper k z
                · exact (le_max_left _ _).trans (hderiv_upper k z)
            _ ≤ ‖(opucPhiStar μ k).derivative.eval (z : ℂ)‖ +
                  C * (M₀ + M₀ ^ 2) * (((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) := by
                have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
                have h1_le : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
                have hlin : M₀ + (k : ℝ) * M₀ ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * (M₀ + M₀ ^ 2) := by
                  nlinarith [sq_nonneg M₀]
                have hmul : (C * r ^ (k + 1)) * (M₀ + (k : ℝ) * M₀ ^ 2) ≤
                    (C * r ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) * (M₀ + M₀ ^ 2)) :=
                  mul_le_mul_of_nonneg_left hlin (by positivity)
                linarith [show (C * r ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) * (M₀ + M₀ ^ 2)) =
                  C * (M₀ + M₀ ^ 2) * (((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) by ring]
        calc ‖(opucPhiStar μ (k + 1)).derivative.eval (z : ℂ)‖
            ≤ ‖(opucPhiStar μ k).derivative.eval (z : ℂ)‖ +
                C * (M₀ + M₀ ^ 2) * (((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) := hstep
          _ ≤ C * (M₀ + M₀ ^ 2) * ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) +
                C * (M₀ + M₀ ^ 2) * (((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) :=
              add_le_add_left ih (C * (M₀ + M₀ ^ 2) * (((k + 1 : ℕ) : ℝ) * r ^ (k + 1)))
          _ = C * (M₀ + M₀ ^ 2) * ∑ j ∈ Finset.range (k + 1), ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) := by
              rw [Finset.sum_range_succ]; ring
    exact hind.trans (mul_le_mul_of_nonneg_left (geom_weighted_sum_le hr0 hr1 n) (by positivity))
  have hnorm_mono : ∀ {k n : ℕ}, k ≤ n → opucNormSq μ n ≤ opucNormSq μ k := by
    intro k n hkn
    induction n, hkn using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      rw [opucNormSq_succ hsupp m]
      have hrho_le1 : 1 - ‖verblunskyAlpha μ (m + 1)‖ ^ 2 ≤ 1 := by
        linarith [sq_nonneg ‖verblunskyAlpha μ (m + 1)‖]
      exact (mul_le_of_le_one_left (opucNormSq_nonneg μ m) hrho_le1).trans ih
  let A : ℝ := 2 * M₀
  let B₁ : ℝ := m₁ / 2
  let B₂ : ℝ := 2 * M₀ ^ 2
  let L : ℝ := B₂ * M₀ ^ 2 / m₁
  let N : ℕ := max (max N₀ 1) (Nat.ceil (4 * C_star / m₁) + 1)
  refine ⟨A, B₁, B₂, L, N, by positivity, by positivity, by positivity, by positivity,
    (le_max_right N₀ 1).trans (le_max_left _ _), ?_⟩
  intro n hn z_nodes hz_inj hz_roots z
  have hn1 : 1 ≤ n := ((le_max_right N₀ 1).trans (le_max_left _ _)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_N₀ : N₀ ≤ n := ((le_max_left N₀ 1).trans (le_max_left _ _)).trans hn
  have h1_bound : ‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ ≤ A := by
    rw [paraOrthogPoly_def, eval_add, eval_mul, eval_C]
    calc ‖(opucPhi μ n).eval (z : ℂ) + (τ : ℂ) * (opucPhiStar μ n).eval (z : ℂ)‖
        ≤ ‖(opucPhi μ n).eval (z : ℂ)‖ + ‖(τ : ℂ) * (opucPhiStar μ n).eval (z : ℂ)‖ :=
          norm_add_le _ _
      _ = 2 * ‖(opucPhi μ n).eval (z : ℂ)‖ := by
          rw [norm_mul, Circle.norm_coe, one_mul, hstar_norm]; ring
      _ ≤ A := by dsimp [A]; linarith [hphi_upper n z]
  have h2_upper : ‖(paraOrthogPoly μ n τ).derivative.eval (z : ℂ)‖ / (n : ℝ) ≤ B₂ := by
    rw [div_le_iff₀ hn_pos, paraOrthogPoly_def, derivative_add, derivative_C_mul, eval_add,
      eval_mul, eval_C]
    calc ‖(opucPhi μ n).derivative.eval (z : ℂ) +
          (τ : ℂ) * (opucPhiStar μ n).derivative.eval (z : ℂ)‖
        ≤ ‖(opucPhi μ n).derivative.eval (z : ℂ)‖ +
            ‖(τ : ℂ) * (opucPhiStar μ n).derivative.eval (z : ℂ)‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * M₀ ^ 2 + (n : ℝ) * M₀ ^ 2 := by
          rw [norm_mul, Circle.norm_coe, one_mul]
          exact add_le_add ((le_max_left _ _).trans (hderiv_upper n z))
            ((le_max_right _ _).trans (hderiv_upper n z))
      _ = B₂ * (n : ℝ) := by dsimp [B₂]; ring
  have h2_lower : B₁ ≤ ‖(paraOrthogPoly μ n τ).derivative.eval (z : ℂ)‖ / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have hid := eval_circleStar_derivative_circle hn1 (degree_opucPhi μ n).le z
    rw [← opucPhiStar_def] at hid
    have hphi_deriv_low : (n : ℝ) * m₁ - C_star ≤ ‖(opucPhi μ n).derivative.eval (z : ℂ)‖ := by
      have hnorm := congrArg norm hid
      rw [norm_mul, Circle.norm_coe, one_mul] at hnorm
      have htri := norm_sub_norm_le ((n : ℂ) * (opucPhiStar μ n).eval (z : ℂ))
        ((z : ℂ) ^ (n - 1) * starRingEnd ℂ ((opucPhi μ n).derivative.eval (z : ℂ)))
      rw [norm_mul, Complex.norm_natCast, hstar_norm, norm_mul, norm_pow, Circle.norm_coe,
        one_pow, one_mul, Complex.norm_conj] at htri
      have hm1_le := hphi_lower hn_N₀ z
      have hcs_le := hstar_deriv_upper n z
      nlinarith
    have homega_deriv_low : (n : ℝ) * m₁ - 2 * C_star ≤
        ‖(paraOrthogPoly μ n τ).derivative.eval (z : ℂ)‖ := by
      rw [paraOrthogPoly_def, derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C]
      have htri := norm_sub_norm_le ((opucPhi μ n).derivative.eval (z : ℂ))
        (-((τ : ℂ) * (opucPhiStar μ n).derivative.eval (z : ℂ)))
      rw [sub_neg_eq_add, norm_neg, norm_mul, Circle.norm_coe, one_mul] at htri
      linarith [hstar_deriv_upper n z]
    have hn_ge_ceil : 4 * C_star / m₁ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans
        (by exact_mod_cast (le_trans (Nat.le_succ _) ((le_max_right _ _).trans hn)))
    have h4C : 4 * C_star ≤ (n : ℝ) * m₁ := (div_le_iff₀ hm₁_pos).mp hn_ge_ceil
    dsimp [B₁]
    nlinarith
  have h3_bound : (‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ ^ 2 / (n : ℝ) ^ 2) *
      ∑ j : Fin n, 1 / ‖(z : ℂ) - (z_nodes j : ℂ)‖ ^ 2 ≤ L := by
    have hrep := cdKernel_reproducing_at_paraOrthog_nodes hsupp hn1 τ hz_inj hz_roots (z : ℂ)
    have hrep_re := congrArg Complex.re hrep
    rw [Complex.re_sum] at hrep_re
    have hterm_eq : ∀ j : Fin n,
        (cdKernel μ n (z_nodes j : ℂ) (z : ℂ) *
          (cdKernel μ n (z : ℂ) (z_nodes j : ℂ) /
            cdKernel μ n (z_nodes j : ℂ) (z_nodes j : ℂ))).re =
        ‖cdKernel μ n (z : ℂ) (z_nodes j : ℂ)‖ ^ 2 /
          (cdKernel μ n (z_nodes j : ℂ) (z_nodes j : ℂ)).re := by
      intro j
      have hconj : cdKernel μ n (z_nodes j : ℂ) (z : ℂ) =
          starRingEnd ℂ (cdKernel μ n (z : ℂ) (z_nodes j : ℂ)) :=
        (cdKernel_conj_symm μ n (z : ℂ) (z_nodes j : ℂ)).symm
      have hdiag_real : cdKernel μ n (z_nodes j : ℂ) (z_nodes j : ℂ) =
          ((cdKernel μ n (z_nodes j : ℂ) (z_nodes j : ℂ)).re : ℂ) := by
        apply Complex.ext <;> simp [cdKernel_self_im]
      conv_lhs =>
        rw [hconj, hdiag_real, ← mul_div_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
          ← Complex.ofReal_div, Complex.ofReal_re]
    simp_rw [hterm_eq] at hrep_re
    have hterm_low : ∀ j : Fin n,
        (m₁ / (opucNormSq μ n * (B₂ * (n : ℝ)))) *
          (‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ ^ 2 /
            ‖(z : ℂ) - (z_nodes j : ℂ)‖ ^ 2) ≤
        ‖cdKernel μ n (z : ℂ) (z_nodes j : ℂ)‖ ^ 2 /
          (cdKernel μ n (z_nodes j : ℂ) (z_nodes j : ℂ)).re := by
      intro j
      have hnum_id := congrArg norm
        (cdKernel_at_paraOrthog_root hsupp n τ (z_nodes j) (hz_roots j) (z : ℂ))
      rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul,
        Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (opucNormSq_nonneg μ n)]
        at hnum_id
      have hfac_norm : ‖1 - (z : ℂ) * starRingEnd ℂ (z_nodes j : ℂ)‖ =
          ‖(z : ℂ) - (z_nodes j : ℂ)‖ := by
        have hzz : (z_nodes j : ℂ) * starRingEnd ℂ (z_nodes j : ℂ) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
        have h1 : 1 - (z : ℂ) * starRingEnd ℂ (z_nodes j : ℂ) =
            -((z : ℂ) - (z_nodes j : ℂ)) * starRingEnd ℂ (z_nodes j : ℂ) := by
          linear_combination -hzz
        rw [h1, norm_mul, norm_neg, Complex.norm_conj, Circle.norm_coe, mul_one]
      rw [hfac_norm] at hnum_id
      have hdiag_norm := cdKernel_paraOrthog_root_diag_norm hsupp hn1 τ (z_nodes j) (hz_roots j)
      have hphi_j_pos : 0 < ‖(opucPhiStar μ n).eval (z_nodes j : ℂ)‖ := by
        rw [hstar_norm]; exact hm₁_pos.trans_le (hphi_lower hn_N₀ (z_nodes j))
      have hder_j_pos : 0 < ‖(paraOrthogPoly μ n τ).derivative.eval (z_nodes j : ℂ)‖ :=
        norm_pos_iff.mpr (derivative_paraOrthogPoly_eval_root_ne_zero hsupp hn1 τ (hz_roots j))
      have hnn_pos : 0 < opucNormSq μ n := opucNormSq_pos hsupp n
      by_cases hzj : (z : ℂ) = (z_nodes j : ℂ)
      · rw [hzj, hz_roots j, norm_zero, sq, zero_mul, zero_div, mul_zero]
        exact div_nonneg (sq_nonneg _) (cdKernel_self_re_pos hsupp hn1 (z_nodes j : ℂ)).le
      · have hdist_pos : 0 < ‖(z : ℂ) - (z_nodes j : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzj)
        have hk_norm : ‖cdKernel μ n (z : ℂ) (z_nodes j : ℂ)‖ =
            (‖(opucPhiStar μ n).eval (z_nodes j : ℂ)‖ / opucNormSq μ n) *
              (‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ / ‖(z : ℂ) - (z_nodes j : ℂ)‖) := by
          rw [← mul_div_assoc]
          refine (eq_div_iff hdist_pos.ne').mpr ?_
          calc ‖cdKernel μ n (z : ℂ) (z_nodes j : ℂ)‖ * ‖(z : ℂ) - (z_nodes j : ℂ)‖
              = ‖(z : ℂ) - (z_nodes j : ℂ)‖ * ‖cdKernel μ n (z : ℂ) (z_nodes j : ℂ)‖ :=
                mul_comm _ _
            _ = ‖(opucPhiStar μ n).eval (z_nodes j : ℂ)‖ / opucNormSq μ n *
                  ‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ := hnum_id
        rw [hk_norm, hdiag_norm]
        have halg : ((‖(opucPhiStar μ n).eval (z_nodes j : ℂ)‖ / opucNormSq μ n) *
              (‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ / ‖(z : ℂ) - (z_nodes j : ℂ)‖)) ^ 2 /
            (‖(opucPhiStar μ n).eval (z_nodes j : ℂ)‖ *
              ‖(paraOrthogPoly μ n τ).derivative.eval (z_nodes j : ℂ)‖ / opucNormSq μ n) =
            (‖(opucPhiStar μ n).eval (z_nodes j : ℂ)‖ /
              (opucNormSq μ n * ‖(paraOrthogPoly μ n τ).derivative.eval (z_nodes j : ℂ)‖)) *
              (‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ ^ 2 /
                ‖(z : ℂ) - (z_nodes j : ℂ)‖ ^ 2) := by
          field_simp [hphi_j_pos.ne', hder_j_pos.ne', hnn_pos.ne', hdist_pos.ne']
        rw [halg]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hphi_ge : m₁ ≤ ‖(opucPhiStar μ n).eval (z_nodes j : ℂ)‖ := by
          rw [hstar_norm]; exact hphi_lower hn_N₀ (z_nodes j)
        have hder_le : ‖(paraOrthogPoly μ n τ).derivative.eval (z_nodes j : ℂ)‖ ≤ B₂ * (n : ℝ) := by
          have hb := (le_max_left _ _).trans (hderiv_upper n (z_nodes j))
          have hb' := (le_max_right _ _).trans (hderiv_upper n (z_nodes j))
          rw [paraOrthogPoly_def, derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C]
          calc ‖(opucPhi μ n).derivative.eval (z_nodes j : ℂ) +
                (τ : ℂ) * (opucPhiStar μ n).derivative.eval (z_nodes j : ℂ)‖
              ≤ ‖(opucPhi μ n).derivative.eval (z_nodes j : ℂ)‖ +
                  ‖(τ : ℂ) * (opucPhiStar μ n).derivative.eval (z_nodes j : ℂ)‖ :=
                norm_add_le _ _
            _ ≤ (n : ℝ) * M₀ ^ 2 + (n : ℝ) * M₀ ^ 2 := by
                rw [norm_mul, Circle.norm_coe, one_mul]; exact add_le_add hb hb'
            _ = B₂ * (n : ℝ) := by dsimp [B₂]; ring
        exact div_le_div₀ (by positivity) hphi_ge (by positivity)
          (mul_le_mul_of_nonneg_left hder_le hnn_pos.le)
    have hK_upper : (cdKernel μ n (z : ℂ) (z : ℂ)).re ≤ (n : ℝ) * M₀ ^ 2 / opucNormSq μ n := by
      rw [cdKernel_self_re_eq]
      calc ∑ k ∈ Finset.range n, ‖(opucPhi μ k).eval (z : ℂ)‖ ^ 2 / opucNormSq μ k
          ≤ ∑ _k ∈ Finset.range n, M₀ ^ 2 / opucNormSq μ n := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact div_le_div₀ (sq_nonneg M₀)
              (pow_le_pow_left₀ (norm_nonneg _) (hphi_upper k z) 2)
              (opucNormSq_pos hsupp n) (hnorm_mono (Finset.mem_range.mp hk).le)
        _ = (n : ℝ) * M₀ ^ 2 / opucNormSq μ n := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    have hsum_low : (m₁ / (opucNormSq μ n * (B₂ * (n : ℝ)))) *
        (‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ ^ 2 *
          ∑ j : Fin n, 1 / ‖(z : ℂ) - (z_nodes j : ℂ)‖ ^ 2) ≤
        (n : ℝ) * M₀ ^ 2 / opucNormSq μ n := by
      have h1 : (m₁ / (opucNormSq μ n * (B₂ * (n : ℝ)))) *
          (‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ ^ 2 *
            ∑ j : Fin n, 1 / ‖(z : ℂ) - (z_nodes j : ℂ)‖ ^ 2) =
          ∑ j : Fin n, (m₁ / (opucNormSq μ n * (B₂ * (n : ℝ)))) *
            (‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ ^ 2 /
              ‖(z : ℂ) - (z_nodes j : ℂ)‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [h1]
      exact ((Finset.sum_le_sum fun j _ ↦ hterm_low j).trans hrep_re.symm.le).trans hK_upper
    have hnn_pos : 0 < opucNormSq μ n := opucNormSq_pos hsupp n
    have hfront_pos : 0 < m₁ / (opucNormSq μ n * (B₂ * (n : ℝ))) := by positivity
    have hprod_le : ‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ ^ 2 *
        ∑ j : Fin n, 1 / ‖(z : ℂ) - (z_nodes j : ℂ)‖ ^ 2 ≤
        L * (n : ℝ) ^ 2 := by
      have hmul := (le_div_iff₀' hfront_pos).mpr hsum_low
      have hrhs_eq : ((n : ℝ) * M₀ ^ 2 / opucNormSq μ n) /
          (m₁ / (opucNormSq μ n * (B₂ * (n : ℝ)))) = L * (n : ℝ) ^ 2 := by
        dsimp [L]
        field_simp [hnn_pos.ne', hm₁_pos.ne']
      rwa [hrhs_eq] at hmul
    calc (‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ ^ 2 / (n : ℝ) ^ 2) *
          ∑ j : Fin n, 1 / ‖(z : ℂ) - (z_nodes j : ℂ)‖ ^ 2
        = (‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ ^ 2 *
            ∑ j : Fin n, 1 / ‖(z : ℂ) - (z_nodes j : ℂ)‖ ^ 2) / (n : ℝ) ^ 2 := by ring
      _ ≤ L := (div_le_iff₀ (sq_pos_of_pos hn_pos)).mpr hprod_le
  exact ⟨h1_bound, h2_lower, h2_upper, h3_bound⟩

/-- For any measure `μ` satisfying `IsSzegoAnalyticNonvanishing μ`, any sequence of nodal systems
`z_nodes n : Fin n → Circle` consisting of the roots of `paraOrthogPoly μ n τ` satisfies
`IsAdmissibleCircleNodes z_nodes`. -/
theorem isAdmissibleCircleNodes_paraOrthog {μ : Measure Circle}
    (hsz : IsSzegoAnalyticNonvanishing μ) (τ : Circle)
    (z_nodes : ∀ n : ℕ, Fin n → Circle)
    (hz_inj : ∀ n : ℕ, 1 ≤ n → Function.Injective (z_nodes n))
    (hz_roots : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n,
      (paraOrthogPoly μ n τ).eval (z_nodes n j : ℂ) = 0) :
    ∃ B L, IsAdmissibleCircleNodes z_nodes B L := by
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_of_isSzegoAnalyticNonvanishing hsz
  have hsupp : μ.support.Infinite := infinite_support_of_isSzegoAnalyticNonvanishing hsz
  obtain ⟨A, B₁, B₂, L, N, _, hB₁, _, hL, hN1, hbounds⟩ :=
    theorem_3_para_orthogonal_bounds hsz τ
  obtain ⟨Cα, r, hCα, hr0, hr1, hα⟩ := nevai_totik_geometric_decay hsz
  have htend_α : Tendsto (fun n : ℕ ↦ Cα * r ^ n) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ r ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    simpa using h1.const_mul Cα
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend_α (1 / 2) (by norm_num)
  let N₂ : ℕ := max N N₁
  refine ⟨B₁ / 2, L * 4, by positivity, by positivity, N₂, fun n hn z ↦ ?_⟩
  have hn_N : N ≤ n := (le_max_left N N₁).trans hn
  have hn_N₁ : N₁ ≤ n := (le_max_right N N₁).trans hn
  have hn1 : 1 ≤ n := hN1.trans hn_N
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hα_le : ‖verblunskyAlpha μ n‖ ≤ 1 / 2 := by
    have h := hN₁ n hn_N₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact (hα n).trans h.le
  let c_n : ℂ := 1 + (τ : ℂ) * starRingEnd ℂ (verblunskyAlpha μ n)
  have hcn_low : 1 / 2 ≤ ‖c_n‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-((τ : ℂ) * starRingEnd ℂ (verblunskyAlpha μ n)))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Circle.norm_coe, one_mul,
      Complex.norm_conj] at htri
    dsimp [c_n]; linarith
  have hcn_up : ‖c_n‖ ≤ 2 := by
    calc ‖c_n‖ ≤ ‖(1 : ℂ)‖ + ‖(τ : ℂ) * starRingEnd ℂ (verblunskyAlpha μ n)‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 2 := by
          rw [norm_one, norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj]; linarith
      _ ≤ 2 := by norm_num
  obtain ⟨_, h2_low, _, h3_up⟩ := hbounds hn_N (z_nodes n) (hz_inj n hn1) (hz_roots n hn1) z
  have hP_eq : paraOrthogPoly μ n τ = C c_n * nodalPoly (z_nodes n) := by
    let P : ℂ[X] := paraOrthogPoly μ n τ
    have hP_ne : P ≠ 0 := paraOrthogPoly_ne_zero hsupp hn1 τ
    have hP_natDeg : P.natDegree = n := natDegree_paraOrthogPoly hsupp hn1 τ
    have hP_lc : P.leadingCoeff = c_n := by
      rw [Polynomial.leadingCoeff, hP_natDeg]; exact coeff_paraOrthogPoly_self μ n τ
    have hsplits : P.Splits := IsAlgClosed.splits P
    have hroots_card : P.roots.card = n := by
      rw [splits_iff_card_roots.mp hsplits, hP_natDeg]
    let S : Finset ℂ := Finset.univ.image (fun j : Fin n ↦ (z_nodes n j : ℂ))
    have hS_card : S.card = n := by
      rw [Finset.card_image_of_injective _ (fun i j h ↦ hz_inj n hn1 (Subtype.ext h)),
        Finset.card_univ, Fintype.card_fin]
    have hS_sub : S.val ≤ P.roots := by
      rw [Multiset.le_iff_subset S.nodup]
      intro w hw
      rcases Finset.mem_image.mp (Finset.mem_val.mp hw) with ⟨j, _, rfl⟩
      exact (mem_roots hP_ne).mpr (hz_roots n hn1 j)
    have hroots_eq : P.roots = S.val :=
      (Multiset.eq_of_le_of_card_le hS_sub (by rw [Finset.card_def] at hS_card; omega)).symm
    have hprod_eq : (P.roots.map fun w ↦ X - C w).prod = nodalPoly (z_nodes n) := by
      rw [hroots_eq, nodalPoly_def]
      change ∏ w ∈ S, (X - C w) = ∏ j : Fin n, (X - C (z_nodes n j : ℂ))
      exact Finset.prod_image (fun i _ j _ h ↦ hz_inj n hn1 (Subtype.ext h))
    change P = C c_n * nodalPoly (z_nodes n)
    rw [hsplits.eq_prod_roots, hP_lc, hprod_eq]
  have hderiv_rel : ‖(paraOrthogPoly μ n τ).derivative.eval (z : ℂ)‖ =
      ‖c_n‖ * ‖(nodalPoly (z_nodes n)).derivative.eval (z : ℂ)‖ := by
    rw [hP_eq, derivative_C_mul, eval_mul, eval_C, norm_mul]
  have hval_rel : ‖(paraOrthogPoly μ n τ).eval (z : ℂ)‖ =
      ‖c_n‖ * ‖(nodalPoly (z_nodes n)).eval (z : ℂ)‖ := by
    rw [hP_eq, eval_mul, eval_C, norm_mul]
  refine ⟨?_, ?_⟩
  · rw [hderiv_rel, mul_div_assoc] at h2_low
    have h1 : B₁ ≤ 2 * (‖(nodalPoly (z_nodes n)).derivative.eval (z : ℂ)‖ / (n : ℝ)) :=
      h2_low.trans (mul_le_mul_of_nonneg_right hcn_up (by positivity))
    linarith
  · rw [hval_rel, mul_pow] at h3_up
    have hcn_sq : (1 / 4 : ℝ) ≤ ‖c_n‖ ^ 2 := by nlinarith
    have hnonneg : 0 ≤ (‖(nodalPoly (z_nodes n)).eval (z : ℂ)‖ ^ 2 / (n : ℝ) ^ 2) *
        ∑ j : Fin n, 1 / ‖(z : ℂ) - (z_nodes n j : ℂ)‖ ^ 2 := by positivity
    have h1 : (1 / 4 : ℝ) * ((‖(nodalPoly (z_nodes n)).eval (z : ℂ)‖ ^ 2 / (n : ℝ) ^ 2) *
        ∑ j : Fin n, 1 / ‖(z : ℂ) - (z_nodes n j : ℂ)‖ ^ 2) ≤ L := by
      calc (1 / 4 : ℝ) * ((‖(nodalPoly (z_nodes n)).eval (z : ℂ)‖ ^ 2 / (n : ℝ) ^ 2) *
            ∑ j : Fin n, 1 / ‖(z : ℂ) - (z_nodes n j : ℂ)‖ ^ 2)
          ≤ ‖c_n‖ ^ 2 * ((‖(nodalPoly (z_nodes n)).eval (z : ℂ)‖ ^ 2 / (n : ℝ) ^ 2) *
            ∑ j : Fin n, 1 / ‖(z : ℂ) - (z_nodes n j : ℂ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hcn_sq hnonneg
        _ = (‖c_n‖ ^ 2 * ‖(nodalPoly (z_nodes n)).eval (z : ℂ)‖ ^ 2 / (n : ℝ) ^ 2) *
            ∑ j : Fin n, 1 / ‖(z : ℂ) - (z_nodes n j : ℂ)‖ ^ 2 := by ring
        _ ≤ L := h3_up
    linarith

/-- **Corollary 1**: for any continuous function `F : C(Circle, ℂ)` with
modulus of continuity `λ(F, δ) = o(δ^{1/2})`, any Szegő-class measure `μ` on `Circle` whose
Szegő function extends analytically across `Circle` without zeros on the closed unit disk, and
any unimodular `τ : Circle`, the Laurent Lagrange interpolants at the zeros of
`paraOrthogPoly μ n τ` converge uniformly to `F` on `Circle`. -/
theorem corollary_1_para_orthogonal_convergence (F : C(Circle, ℂ))
    (hF : IsLittleOHalf (circleModulus F)) (p q : ℕ → ℕ)
    (hpq : ∀ n ≥ 2, p n + q n = n - 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hr_lim : Tendsto (fun n : ℕ ↦ (p n : ℝ) / ((n : ℝ) - 1)) atTop (nhds r))
    {μ : Measure Circle} (hsz : IsSzegoAnalyticNonvanishing μ) (τ : Circle)
    (z_nodes : ∀ n : ℕ, Fin n → Circle)
    (hz_inj : ∀ n : ℕ, 1 ≤ n → Function.Injective (z_nodes n))
    (hz_roots : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n,
      (paraOrthogPoly μ n τ).eval (z_nodes n j : ℂ) = 0) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ζ : Circle,
      ‖evalCircle (laurentLagrangeInterp (p n) (z_nodes n) (fun j ↦ F (z_nodes n j))) ζ - F ζ‖ <
        ε := by
  obtain ⟨B, L, hadm⟩ := isAdmissibleCircleNodes_paraOrthog hsz τ z_nodes hz_inj hz_roots
  exact theorem_2_laurent_lagrange_convergence F hF p q hpq hr0 hr1 hr_lim z_nodes hadm

end Papers.arxiv_1705_06802
