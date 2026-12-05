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
public import Papers.arxiv_1705_06802.CircleConvergence

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.Laurent.Basic

/-!
# Para-Orthogonal Polynomials and Exponential Decay of Verblunsky Coefficients

Formalization of para-orthogonal polynomials `ω_n(z, τ) = Φ_n(z) + τ Φ_n^*(z)` (`|τ| = 1`),
localization and simplicity of their `n` zeros on `Circle`, Szegő-class measures whose Szegő
function extends analytically across `Circle` and does not vanish on the closed unit disk
(`IsSzegoAnalyticNonvanishing`), and exponential decay of their Verblunsky coefficients
(`nevai_totik_geometric_decay`, Nevai–Totik 1989).

## Main declarations

* `paraOrthogPoly`: the para-orthogonal polynomial
  `ω_n(z, τ) = opucPhi μ n + C τ * opucPhiStar μ n`.
* `paraOrthogPoly_eval_root_norm_eq_one`, `derivative_paraOrthogPoly_eval_root_ne_zero`,
  `exists_paraOrthogPoly_nodes`: localization of all `n` simple roots of `ω_n(·, τ)` on `Circle`.
* `IsSzegoAnalyticNonvanishing`: Szegő-class measures on `Circle` whose Szegő function extends
  analytically across `Circle` and does not vanish on the closed unit disk.
* `nevai_totik_geometric_decay`: geometric decay `‖verblunskyAlpha μ n‖ ≤ C * r ^ n` (`0 < r < 1`)
  for measures satisfying `IsSzegoAnalyticNonvanishing μ`.

## Source correspondence

* `main.tex` (`arXiv:1705.06802v1`), Section 2 (lines 165–191).
-/

@[expose] public section
noncomputable section

open Filter Finset MeasureTheory Metric Polynomial
open scoped Topology

namespace Papers.arxiv_1705_06802

/-! ### Para-Orthogonal Polynomials and Zero Localization on `Circle` -/

/-- The `n`-th para-orthogonal polynomial `ω_n(z, τ) = Φ_n(z) + τ Φ_n^*(z)` associated with a
finite Borel measure `μ` on `Circle` and unimodular parameter `τ : Circle`. -/
def paraOrthogPoly (μ : Measure Circle) (n : ℕ) (τ : Circle) : ℂ[X] :=
  opucPhi μ n + C (τ : ℂ) * opucPhiStar μ n

/-- Definitional unfolding of `paraOrthogPoly`. -/
theorem paraOrthogPoly_def (μ : Measure Circle) (n : ℕ) (τ : Circle) :
    paraOrthogPoly μ n τ = opucPhi μ n + C (τ : ℂ) * opucPhiStar μ n :=
  rfl

/-- Leading `n`-th coefficient of `paraOrthogPoly μ n τ`. -/
theorem coeff_paraOrthogPoly_self (μ : Measure Circle) (n : ℕ) (τ : Circle) :
    (paraOrthogPoly μ n τ).coeff n =
      1 + (τ : ℂ) * starRingEnd ℂ (verblunskyAlpha μ n) := by
  have h1 : (opucPhi μ n).coeff n = 1 := by
    have hlc := (opucPhi_monic μ n).coeff_natDegree
    rwa [natDegree_eq_of_degree_eq_some (degree_opucPhi μ n)] at hlc
  rw [paraOrthogPoly_def, coeff_add, coeff_C_mul, h1, coeff_opucPhiStar_self]

/-- For `1 ≤ n` and infinitely supported `μ`, `1 + τ * conj(verblunskyAlpha μ n) ≠ 0`. -/
theorem leadingCoeff_paraOrthogPoly_ne_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) (τ : Circle) :
    1 + (τ : ℂ) * starRingEnd ℂ (verblunskyAlpha μ n) ≠ 0 := by
  intro h0
  have hnorm : ‖(τ : ℂ) * starRingEnd ℂ (verblunskyAlpha μ n)‖ = 1 := by
    have heq : (τ : ℂ) * starRingEnd ℂ (verblunskyAlpha μ n) = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one]
  rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj] at hnorm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (norm_verblunskyAlpha_lt_one hsupp m).ne hnorm

/-- Degree and nonzero properties of `paraOrthogPoly μ n τ` for `1 ≤ n`. -/
theorem degree_paraOrthogPoly {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) (τ : Circle) :
    (paraOrthogPoly μ n τ).degree = (n : WithBot ℕ) := by
  have hle : (paraOrthogPoly μ n τ).degree ≤ (n : WithBot ℕ) := by
    refine (degree_add_le _ _).trans (max_le (degree_opucPhi μ n).le ?_)
    exact (degree_mul_le _ _).trans
      (by simpa using add_le_add (degree_C_le (a := (τ : ℂ))) (degree_opucPhiStar_le μ n))
  have hcoeff_ne : (paraOrthogPoly μ n τ).coeff n ≠ 0 := by
    rw [coeff_paraOrthogPoly_self]
    exact leadingCoeff_paraOrthogPoly_ne_zero hsupp hn τ
  have hne : paraOrthogPoly μ n τ ≠ 0 := fun h0 ↦ hcoeff_ne (by simp [h0])
  have hge : (n : WithBot ℕ) ≤ (paraOrthogPoly μ n τ).degree := by
    rw [degree_eq_natDegree hne, Nat.cast_le]
    exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne
  exact le_antisymm hle hge

theorem paraOrthogPoly_ne_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) (τ : Circle) :
    paraOrthogPoly μ n τ ≠ 0 := by
  intro h0
  have hd := degree_paraOrthogPoly hsupp hn τ
  rw [h0, degree_zero] at hd
  exact absurd hd (by simp)

theorem natDegree_paraOrthogPoly {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) (τ : Circle) :
    (paraOrthogPoly μ n τ).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_paraOrthogPoly hsupp hn τ)

/-- Para-orthogonality: `paraOrthogPoly μ n τ` is orthogonal to `X ^ k` for `1 ≤ k < n`. -/
theorem paraOrthogPoly_orthog_X_pow {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (τ : Circle) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    circlePolyInner μ (paraOrthogPoly μ n τ) (X ^ k) = 0 := by
  rw [paraOrthogPoly_def, circlePolyInner_add_left, circlePolyInner_C_mul_left,
    opucPhi_orthog_X_pow hsupp n hkn, opucPhiStar_orthog_X_pow hsupp n hk1 hkn.le, mul_zero,
    add_zero]

/-- Conjugate-reciprocity of `paraOrthogPoly μ n τ` on `Circle`. -/
theorem eval_paraOrthogPoly_circle (μ : Measure Circle) (n : ℕ) (τ z : Circle) :
    (paraOrthogPoly μ n τ).eval (z : ℂ) =
      (τ : ℂ) * (z : ℂ) ^ n * starRingEnd ℂ ((paraOrthogPoly μ n τ).eval (z : ℂ)) := by
  have hstar : (opucPhiStar μ n).eval (z : ℂ) =
      (z : ℂ) ^ n * starRingEnd ℂ ((opucPhi μ n).eval (z : ℂ)) := by
    rw [opucPhiStar_def, eval_circleStar_circle n (degree_opucPhi μ n).le z]
  have htau : (τ : ℂ) * starRingEnd ℂ (τ : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
  have hzn : (z : ℂ) ^ n * (starRingEnd ℂ (z : ℂ)) ^ n = 1 := by
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
  rw [paraOrthogPoly_def, eval_add, eval_mul, eval_C, hstar, map_add, map_mul, map_mul,
    map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply]
  calc (opucPhi μ n).eval (z : ℂ) +
          (τ : ℂ) * ((z : ℂ) ^ n * starRingEnd ℂ ((opucPhi μ n).eval (z : ℂ)))
      = ((τ : ℂ) * starRingEnd ℂ (τ : ℂ)) *
          ((z : ℂ) ^ n * (starRingEnd ℂ (z : ℂ)) ^ n) * (opucPhi μ n).eval (z : ℂ) +
          (τ : ℂ) * ((z : ℂ) ^ n * starRingEnd ℂ ((opucPhi μ n).eval (z : ℂ))) := by
          rw [htau, hzn, one_mul, one_mul]
    _ = (τ : ℂ) * (z : ℂ) ^ n *
          (starRingEnd ℂ ((opucPhi μ n).eval (z : ℂ)) +
            starRingEnd ℂ (τ : ℂ) *
              ((starRingEnd ℂ (z : ℂ)) ^ n * (opucPhi μ n).eval (z : ℂ))) := by
          ring

/-- Szegő recurrence difference of squared norms:
`‖Φ_{m+1}^*(w)‖^2 - ‖Φ_{m+1}(w)‖^2 = ρ_{m+1} * (‖Φ_m^*(w)‖^2 - ‖w‖^2 * ‖Φ_m(w)‖^2)`. -/
theorem norm_opucPhiStar_sq_sub_norm_opucPhi_sq_succ {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (m : ℕ) (w : ℂ) :
    ‖(opucPhiStar μ (m + 1)).eval w‖ ^ 2 - ‖(opucPhi μ (m + 1)).eval w‖ ^ 2 =
      opucRho μ (m + 1) *
        (‖(opucPhiStar μ m).eval w‖ ^ 2 - ‖w‖ ^ 2 * ‖(opucPhi μ m).eval w‖ ^ 2) := by
  let α : ℂ := verblunskyAlpha μ (m + 1)
  let A : ℂ := (opucPhiStar μ m).eval w
  let B : ℂ := w * (opucPhi μ m).eval w
  have h1 : (opucPhi μ (m + 1)).eval w = B + α * A := by
    rw [opucPhi_succ_eq hsupp m, eval_add, eval_mul, eval_X, eval_mul, eval_C]
  have h2 : (opucPhiStar μ (m + 1)).eval w = A + starRingEnd ℂ α * B := by
    rw [opucPhiStar_succ_eq hsupp m, eval_add, eval_mul, eval_mul, eval_C, eval_X]
    dsimp only [A, B, α]; ring
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, opucRho_def, ← Complex.normSq_eq_norm_sq, h1, h2]
  dsimp only [A, B, α]
  have hid : Complex.normSq ((opucPhiStar μ m).eval w +
      starRingEnd ℂ (verblunskyAlpha μ (m + 1)) * (w * (opucPhi μ m).eval w)) -
      Complex.normSq (w * (opucPhi μ m).eval w +
        verblunskyAlpha μ (m + 1) * (opucPhiStar μ m).eval w) =
      (1 - Complex.normSq (verblunskyAlpha μ (m + 1))) *
        (Complex.normSq ((opucPhiStar μ m).eval w) -
          Complex.normSq w * Complex.normSq ((opucPhi μ m).eval w)) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  exact hid

/-- Strict inequality `‖Φ_n(w)‖ < ‖Φ_n^*(w)‖` for `1 ≤ n` and `‖w‖ < 1`. -/
theorem norm_opucPhi_lt_opucPhiStar_of_norm_lt_one {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖(opucPhi μ n).eval w‖ < ‖(opucPhiStar μ n).eval w‖ := by
  suffices hsq : ‖(opucPhi μ n).eval w‖ ^ 2 < ‖(opucPhiStar μ n).eval w‖ ^ 2 from
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  induction n, hn using Nat.le_induction with
  | base =>
    have hrho : 0 < opucRho μ 1 := opucRho_succ_pos hsupp 0
    have hw2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    have hdiff : 0 < opucRho μ 1 * (1 - ‖w‖ ^ 2) := mul_pos hrho (sub_pos.mpr hw2)
    have hrec := norm_opucPhiStar_sq_sub_norm_opucPhi_sq_succ hsupp 0 w
    simp only [opucPhiStar_zero, opucPhi_zero, eval_one, norm_one, one_pow, mul_one] at hrec
    linarith
  | succ k hk ih =>
    have hrec := norm_opucPhiStar_sq_sub_norm_opucPhi_sq_succ hsupp k w
    have hrho : 0 < opucRho μ (k + 1) := opucRho_succ_pos hsupp k
    have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    have hterm : ‖w‖ ^ 2 * ‖(opucPhi μ k).eval w‖ ^ 2 ≤ ‖(opucPhi μ k).eval w‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hw2
    have hpos : 0 < opucRho μ (k + 1) *
        (‖(opucPhiStar μ k).eval w‖ ^ 2 - ‖w‖ ^ 2 * ‖(opucPhi μ k).eval w‖ ^ 2) :=
      mul_pos hrho (by linarith)
    linarith

/-- Strict inequality `‖Φ_n^*(w)‖ < ‖Φ_n(w)‖` for `1 ≤ n` and `1 < ‖w‖`. -/
theorem norm_opucPhiStar_lt_opucPhi_of_one_lt_norm {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : 1 < ‖w‖) :
    ‖(opucPhiStar μ n).eval w‖ < ‖(opucPhi μ n).eval w‖ := by
  suffices hsq : ‖(opucPhiStar μ n).eval w‖ ^ 2 < ‖(opucPhi μ n).eval w‖ ^ 2 from
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  induction n, hn using Nat.le_induction with
  | base =>
    have hrho : 0 < opucRho μ 1 := opucRho_succ_pos hsupp 0
    have hw2 : 1 < ‖w‖ ^ 2 := by nlinarith
    have hneg : opucRho μ 1 * (1 - ‖w‖ ^ 2) < 0 := mul_neg_of_pos_of_neg hrho (by linarith)
    have hrec := norm_opucPhiStar_sq_sub_norm_opucPhi_sq_succ hsupp 0 w
    simp only [opucPhiStar_zero, opucPhi_zero, eval_one, norm_one, one_pow, mul_one] at hrec
    linarith
  | succ k hk ih =>
    have hrec := norm_opucPhiStar_sq_sub_norm_opucPhi_sq_succ hsupp k w
    have hrho : 0 < opucRho μ (k + 1) := opucRho_succ_pos hsupp k
    have hw2 : 1 ≤ ‖w‖ ^ 2 := by nlinarith
    have hterm : ‖(opucPhi μ k).eval w‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖(opucPhi μ k).eval w‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hw2
    have hneg : opucRho μ (k + 1) *
        (‖(opucPhiStar μ k).eval w‖ ^ 2 - ‖w‖ ^ 2 * ‖(opucPhi μ k).eval w‖ ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hrho (by linarith)
    linarith

/-- **Root localization (Jones–Njåstad–Thron 1989)**: every complex root `w` of
`paraOrthogPoly μ n τ` (`1 ≤ n`) lies on the unit circle `‖w‖ = 1`. -/
theorem paraOrthogPoly_eval_root_norm_eq_one {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) (τ : Circle) {w : ℂ}
    (hroot : (paraOrthogPoly μ n τ).eval w = 0) :
    ‖w‖ = 1 := by
  have heq_norm : ‖(opucPhi μ n).eval w‖ = ‖(opucPhiStar μ n).eval w‖ := by
    rw [paraOrthogPoly_def, eval_add, eval_mul, eval_C] at hroot
    have h1 : (opucPhi μ n).eval w = -((τ : ℂ) * (opucPhiStar μ n).eval w) :=
      eq_neg_of_add_eq_zero_left hroot
    rw [h1, norm_neg, norm_mul, Circle.norm_coe, one_mul]
  rcases lt_trichotomy ‖w‖ 1 with hlt | heq | hgt
  · exact absurd heq_norm (norm_opucPhi_lt_opucPhiStar_of_norm_lt_one hsupp hn hlt).ne
  · exact heq
  · exact absurd heq_norm (norm_opucPhiStar_lt_opucPhi_of_one_lt_norm hsupp hn hgt).ne'

/-- Diagonal Christoffel–Darboux identity for OPUC:
`(‖Φ_n^*(w)‖^2 - ‖Φ_n(w)‖^2) / ‖Φ_n‖_μ^2 = (1 - ‖w‖^2) * ∑_{k < n} ‖Φ_k(w)‖^2 / ‖Φ_k‖_μ^2`. -/
theorem christoffel_darboux_diag {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (w : ℂ) :
    (‖(opucPhiStar μ n).eval w‖ ^ 2 - ‖(opucPhi μ n).eval w‖ ^ 2) / opucNormSq μ n =
      (1 - ‖w‖ ^ 2) * ∑ k ∈ Finset.range n, ‖(opucPhi μ k).eval w‖ ^ 2 / opucNormSq μ k := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih,
      norm_opucPhiStar_sq_sub_norm_opucPhi_sq_succ hsupp k w,
      opucNormSq_succ_eq_opucRho_mul hsupp k]
    have hrho : opucRho μ (k + 1) ≠ 0 := (opucRho_succ_pos hsupp k).ne'
    have hnk : opucNormSq μ k ≠ 0 := (opucNormSq_pos hsupp k).ne'
    field_simp [hrho, hnk]
    ring

/-- **Simplicity of para-orthogonal zeros**: for `1 ≤ n`, every root `w` of
`paraOrthogPoly μ n τ` is simple (`(paraOrthogPoly μ n τ).derivative.eval w ≠ 0`). -/
theorem derivative_paraOrthogPoly_eval_root_ne_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) (τ : Circle) {w : ℂ}
    (hroot : (paraOrthogPoly μ n τ).eval w = 0) :
    (paraOrthogPoly μ n τ).derivative.eval w ≠ 0 := by
  intro hder0
  have hw_norm : ‖w‖ = 1 := paraOrthogPoly_eval_root_norm_eq_one hsupp hn τ hroot
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hroot
  have hQ_root : Q.eval w = 0 := by
    have hd := congrArg (fun p : ℂ[X] ↦ p.derivative.eval w) hQ
    rw [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X,
      eval_C, sub_self, zero_mul, add_zero, hder0] at hd
    exact hd.symm
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hQ_root
  have hP_sq : paraOrthogPoly μ n τ = (X - C w) ^ 2 * R := by
    rw [hQ, hR, sq, mul_assoc]
  let M : ℝ := sSup ((fun r : ℝ ↦
    ‖R.eval ((r : ℂ) * w)‖ *
      (‖(opucPhiStar μ n).eval ((r : ℂ) * w)‖ + ‖(opucPhi μ n).eval ((r : ℂ) * w)‖)) ''
    Set.Icc (0 : ℝ) 1)
  have hcont_bound : Continuous (fun r : ℝ ↦
      ‖R.eval ((r : ℂ) * w)‖ *
        (‖(opucPhiStar μ n).eval ((r : ℂ) * w)‖ + ‖(opucPhi μ n).eval ((r : ℂ) * w)‖)) := by
    have hline : Continuous (fun r : ℝ ↦ (r : ℂ) * w) :=
      Complex.continuous_ofReal.mul continuous_const
    exact (R.continuous.comp hline).norm.mul
      (((opucPhiStar μ n).continuous.comp hline).norm.add
        ((opucPhi μ n).continuous.comp hline).norm)
  have hM_bound : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖R.eval ((r : ℂ) * w)‖ *
        (‖(opucPhiStar μ n).eval ((r : ℂ) * w)‖ + ‖(opucPhi μ n).eval ((r : ℂ) * w)‖) ≤ M :=
    fun r hr ↦ le_csSup (isCompact_Icc.image hcont_bound).bddAbove ⟨r, hr, rfl⟩
  let S : ℝ → ℝ := fun r ↦ opucNormSq μ n *
    ∑ k ∈ Finset.range n, ‖(opucPhi μ k).eval ((r : ℂ) * w)‖ ^ 2 / opucNormSq μ k
  have hS_cont : Continuous S := by
    have hline : Continuous (fun r : ℝ ↦ (r : ℂ) * w) :=
      Complex.continuous_ofReal.mul continuous_const
    have hsum_cont : Continuous (fun r : ℝ ↦
        ∑ k ∈ Finset.range n, ‖(opucPhi μ k).eval ((r : ℂ) * w)‖ ^ 2 / opucNormSq μ k) := by
      induction Finset.range n using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        exact (((opucPhi μ k).continuous.comp hline).norm.pow 2 |>.div_const _).add ih
    exact continuous_const.mul hsum_cont
  have hS_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1, S r ≤ M * (1 - r) / (1 + r) := by
    intro r hr
    have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
    have hr2 : 0 < 1 + r := by linarith [hr.1]
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hcd := christoffel_darboux_diag hsupp n ((r : ℂ) * w)
    have hnn : opucNormSq μ n ≠ 0 := (opucNormSq_pos hsupp n).ne'
    have hmul := (div_eq_iff hnn).mp hcd
    have hnorm_rw : ‖(r : ℂ) * w‖ ^ 2 = r ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hw_norm, mul_one]
    rw [hnorm_rw] at hmul
    have hSr : (1 - r ^ 2) * S r =
        ‖(opucPhiStar μ n).eval ((r : ℂ) * w)‖ ^ 2 - ‖(opucPhi μ n).eval ((r : ℂ) * w)‖ ^ 2 := by
      dsimp only [S]
      linarith
    have hdiff_le :
        ‖(opucPhiStar μ n).eval ((r : ℂ) * w)‖ ^ 2 - ‖(opucPhi μ n).eval ((r : ℂ) * w)‖ ^ 2 ≤
        ‖(paraOrthogPoly μ n τ).eval ((r : ℂ) * w)‖ *
          (‖(opucPhiStar μ n).eval ((r : ℂ) * w)‖ + ‖(opucPhi μ n).eval ((r : ℂ) * w)‖) := by
      have hphi_sub : (opucPhi μ n).eval ((r : ℂ) * w) =
          (paraOrthogPoly μ n τ).eval ((r : ℂ) * w) -
            (τ : ℂ) * (opucPhiStar μ n).eval ((r : ℂ) * w) := by
        rw [paraOrthogPoly_def, eval_add, eval_mul, eval_C]; ring
      have htri : ‖(opucPhiStar μ n).eval ((r : ℂ) * w)‖ - ‖(opucPhi μ n).eval ((r : ℂ) * w)‖ ≤
          ‖(paraOrthogPoly μ n τ).eval ((r : ℂ) * w)‖ := by
        have h1 : ‖(τ : ℂ) * (opucPhiStar μ n).eval ((r : ℂ) * w)‖ =
            ‖(opucPhiStar μ n).eval ((r : ℂ) * w)‖ := by
          rw [norm_mul, Circle.norm_coe, one_mul]
        have h2 := norm_sub_norm_le ((τ : ℂ) * (opucPhiStar μ n).eval ((r : ℂ) * w))
          ((paraOrthogPoly μ n τ).eval ((r : ℂ) * w))
        have hsub_eq : (τ : ℂ) * (opucPhiStar μ n).eval ((r : ℂ) * w) -
            (paraOrthogPoly μ n τ).eval ((r : ℂ) * w) =
            -((paraOrthogPoly μ n τ).eval ((r : ℂ) * w) -
              (τ : ℂ) * (opucPhiStar μ n).eval ((r : ℂ) * w)) := by ring
        rw [hsub_eq, norm_neg, ← hphi_sub, h1] at h2
        linarith
      have hfac : ‖(opucPhiStar μ n).eval ((r : ℂ) * w)‖ ^ 2 -
          ‖(opucPhi μ n).eval ((r : ℂ) * w)‖ ^ 2 =
          (‖(opucPhiStar μ n).eval ((r : ℂ) * w)‖ - ‖(opucPhi μ n).eval ((r : ℂ) * w)‖) *
            (‖(opucPhiStar μ n).eval ((r : ℂ) * w)‖ + ‖(opucPhi μ n).eval ((r : ℂ) * w)‖) := by
        ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right htri (by positivity)
    have hP_eval : ‖(paraOrthogPoly μ n τ).eval ((r : ℂ) * w)‖ =
        (1 - r) ^ 2 * ‖R.eval ((r : ℂ) * w)‖ := by
      rw [hP_sq, eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_pow]
      have hsub : ‖(r : ℂ) * w - w‖ = 1 - r := by
        have h1 : (r : ℂ) * w - w = (((r - 1 : ℝ) : ℂ)) * w := by push_cast; ring
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith), hw_norm, mul_one]
        ring
      rw [hsub]
    rw [hP_eval] at hdiff_le
    have hMb := hM_bound r ⟨hr.1.le, hr.2.le⟩
    have hprod_le : (1 - r ^ 2) * S r ≤ (1 - r) ^ 2 * M := by
      calc (1 - r ^ 2) * S r
          ≤ (1 - r) ^ 2 * ‖R.eval ((r : ℂ) * w)‖ *
              (‖(opucPhiStar μ n).eval ((r : ℂ) * w)‖ +
                ‖(opucPhi μ n).eval ((r : ℂ) * w)‖) := by linarith
        _ = (1 - r) ^ 2 * (‖R.eval ((r : ℂ) * w)‖ *
              (‖(opucPhiStar μ n).eval ((r : ℂ) * w)‖ +
                ‖(opucPhi μ n).eval ((r : ℂ) * w)‖)) := by ring
        _ ≤ (1 - r) ^ 2 * M := mul_le_mul_of_nonneg_left hMb (sq_nonneg _)
    rw [le_div_iff₀ hr2]
    have h1r2_fac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    rw [h1r2_fac] at hprod_le
    have hcancel : (1 + r) * S r ≤ (1 - r) * M :=
      (mul_le_mul_iff_of_pos_left hr1).mp (by linarith)
    linarith
  have hlim_rhs : Tendsto (fun r : ℝ ↦ M * (1 - r) / (1 + r))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ M * (1 - r) / (1 + r)) 1 :=
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_lhs : Tendsto S (nhdsWithin 1 (Set.Iio 1)) (nhds (S 1)) :=
    hS_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), S r ≤ M * (1 - r) / (1 + r) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact hS_le r hr
  have hS1_le0 : S 1 ≤ 0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
  have hS1_pos : 0 < S 1 := by
    have hnn_pos : 0 < opucNormSq μ n := opucNormSq_pos hsupp n
    have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
    have hsum_pos : 0 < ∑ k ∈ Finset.range n,
        ‖(opucPhi μ k).eval ((1 : ℂ) * w)‖ ^ 2 / opucNormSq μ k := by
      refine Finset.sum_pos' (fun k _ ↦ div_nonneg (sq_nonneg _) (opucNormSq_nonneg μ k))
        ⟨0, h0_mem, ?_⟩
      simp only [opucPhi_zero, eval_one, norm_one, one_pow]
      exact div_pos zero_lt_one (opucNormSq_pos hsupp 0)
    exact mul_pos hnn_pos hsum_pos
  linarith

/-- **Existence of `n` distinct circle nodes**: for `1 ≤ n` and infinitely supported finite
measure `μ`, `paraOrthogPoly μ n τ` splits as `C (1 + τ * conj(α_n)) * nodalPoly z` for an
injective tuple `z : Fin n → Circle`. -/
theorem exists_paraOrthogPoly_nodes {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) (τ : Circle) :
    ∃ z : Fin n → Circle, Function.Injective z ∧
      paraOrthogPoly μ n τ =
        C (1 + (τ : ℂ) * starRingEnd ℂ (verblunskyAlpha μ n)) * nodalPoly z := by
  let P : ℂ[X] := paraOrthogPoly μ n τ
  have hP_ne : P ≠ 0 := paraOrthogPoly_ne_zero hsupp hn τ
  have hP_natDeg : P.natDegree = n := natDegree_paraOrthogPoly hsupp hn τ
  have hP_lc : P.leadingCoeff = 1 + (τ : ℂ) * starRingEnd ℂ (verblunskyAlpha μ n) := by
    rw [Polynomial.leadingCoeff, hP_natDeg]
    exact coeff_paraOrthogPoly_self μ n τ
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hroots_card : P.roots.card = n := by
    rw [splits_iff_card_roots.mp hsplits, hP_natDeg]
  have hroots_nodup : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro w
    by_cases hw : w ∈ P.roots
    · have hroot : P.eval w = 0 := (mem_roots hP_ne).mp hw
      have hder_ne : P.derivative.eval w ≠ 0 :=
        derivative_paraOrthogPoly_eval_root_ne_zero hsupp hn τ hroot
      have hnot_dvd : ¬ ((X - C w) ^ 2 ∣ P) := by
        rintro ⟨Q, hQ⟩
        have hd : ((X - C w) ^ 2 * Q).derivative.eval w = 0 := by
          rw [derivative_mul, derivative_pow, eval_add, eval_mul, eval_mul, eval_mul, eval_pow,
            eval_sub, eval_X, eval_C]
          simp
        rw [← hQ] at hd
        exact hder_ne hd
      have hmult_lt : P.rootMultiplicity w < 2 := by
        rw [← not_le, Polynomial.le_rootMultiplicity_iff hP_ne]
        exact hnot_dvd
      rw [Polynomial.count_roots]
      omega
    · rw [Multiset.count_eq_zero.mpr hw]
      exact zero_le_one
  have hfin_card : P.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hroots_nodup, hroots_card]
  let e : P.roots.toFinset ≃ Fin n := P.roots.toFinset.equivFinOfCardEq hfin_card
  let z : Fin n → Circle := fun j ↦
    ⟨(e.symm j).1, mem_sphere_zero_iff_norm.mpr
      (paraOrthogPoly_eval_root_norm_eq_one hsupp hn τ ((mem_roots hP_ne).mp
        (Multiset.mem_toFinset.mp (e.symm j).2)))⟩
  have hz_inj : Function.Injective z := fun i j hij ↦ by
    have hsub : e.symm i = e.symm j := Subtype.ext (congrArg ((↑) : Circle → ℂ) hij)
    exact e.symm.injective hsub
  refine ⟨z, hz_inj, ?_⟩
  have hP_eq : P = C P.leadingCoeff * (P.roots.map fun w ↦ X - C w).prod :=
    hsplits.eq_prod_roots
  have hroots_eq : P.roots = P.roots.toFinset.val :=
    hroots_nodup.dedup.symm.trans (Multiset.toFinset_val P.roots).symm
  have hprod_eq : (P.roots.map fun w ↦ X - C w).prod = nodalPoly z := by
    rw [hroots_eq, nodalPoly_def]
    change ∏ w ∈ P.roots.toFinset, (X - C w) = ∏ j : Fin n, (X - C (z j : ℂ))
    refine Finset.prod_bij (fun w hw ↦ e ⟨w, hw⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ congrArg Subtype.val (e.injective h))
      (fun j _ ↦ ⟨(e.symm j).1, (e.symm j).2, e.apply_symm_apply j⟩) ?_
    intro w hw
    congr 2
    have he_eq : e.symm (e ⟨w, hw⟩) = ⟨w, hw⟩ := e.symm_apply_apply ⟨w, hw⟩
    exact (congrArg Subtype.val he_eq).symm
  change P = C (1 + (τ : ℂ) * starRingEnd ℂ (verblunskyAlpha μ n)) * nodalPoly z
  rw [hP_eq, hP_lc, hprod_eq]

/-! ### Szegő-Class Measures with Analytic Non-Vanishing Szegő Function -/

/-- A Borel measure `μ` on `Circle` belongs to the Szegő class with Szegő function `D` extending
analytically across `Circle` (`ball 0 R` for some `R > 1`) and non-vanishing on the closed unit
disk (`‖z‖ ≤ 1 → D z ≠ 0`), so `μ = TauCeti.circleDensityMeasure (fun z ↦ ‖D z‖ ^ 2)`. -/
def IsSzegoAnalyticNonvanishing (μ : Measure Circle) : Prop :=
  ∃ (R : ℝ) (D : ℂ → ℂ), 1 < R ∧ DifferentiableOn ℂ D (Metric.ball 0 R) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → D z ≠ 0) ∧
    μ = TauCeti.circleDensityMeasure (fun z : ℂ ↦ ‖D z‖ ^ 2)

/-- Every measure satisfying `IsSzegoAnalyticNonvanishing` is a finite Borel measure on `Circle`. -/
theorem isFiniteMeasure_of_isSzegoAnalyticNonvanishing {μ : Measure Circle}
    (hsz : IsSzegoAnalyticNonvanishing μ) :
    IsFiniteMeasure μ := by
  obtain ⟨R, D, hR1, hD_diff, _, rfl⟩ := hsz
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hR1
  have hD_cont : ContinuousOn D (Metric.closedBall 0 1) := (hD_diff.mono hsub).continuousOn
  have hw_cont : Continuous (fun θ : ℝ ↦ ‖D (circleMap 0 1 θ)‖ ^ 2) := by
    refine (hD_cont.comp_continuous (continuous_circleMap 0 1) fun θ ↦ ?_).norm.pow 2
    simp
  exact TauCeti.isFiniteMeasure_circleDensityMeasure (hw_cont.intervalIntegrable 0 (2 * Real.pi))

/-- Every measure satisfying `IsSzegoAnalyticNonvanishing` has infinite topological support. -/
theorem infinite_support_of_isSzegoAnalyticNonvanishing {μ : Measure Circle}
    (hsz : IsSzegoAnalyticNonvanishing μ) :
    μ.support.Infinite := by
  obtain ⟨R, D, hR1, hD_diff, hD_ne, rfl⟩ := hsz
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hR1
  have hD_cont : ContinuousOn D (Metric.closedBall 0 1) := (hD_diff.mono hsub).continuousOn
  let proj : ℂ → ℂ := fun w ↦ (max 1 ‖w‖)⁻¹ • w
  have hproj_mem : ∀ w : ℂ, proj w ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro w
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [proj]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left 1 _)))]
    have hpos : 0 < max 1 ‖w‖ := zero_lt_one.trans_le (le_max_left 1 _)
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact le_max_right 1 ‖w‖
  have hproj_cont : Continuous proj :=
    ((continuous_const.max continuous_norm).inv₀ fun w ↦
      (zero_lt_one.trans_le (le_max_left 1 _)).ne').smul continuous_id
  let φ_ext : ℂ → ℝ := fun w ↦ ‖D (proj w)‖ ^ 2
  have hφ_cont : Continuous φ_ext :=
    (hD_cont.comp_continuous hproj_cont hproj_mem).norm.pow 2
  have hφ_agree : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖D z‖ ^ 2 = φ_ext z := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    simp [φ_ext, proj, hz]
  have hmeas_eq : TauCeti.circleDensityMeasure (fun z : ℂ ↦ ‖D z‖ ^ 2) =
      TauCeti.circleDensityMeasure φ_ext := by
    refine MeasureTheory.Measure.ext fun s hs ↦ ?_
    let g_ind : ℂ → ℝ := (((↑) : Circle → ℂ) '' s).indicator (fun _ ↦ (1 : ℝ))
    have h1 := TauCeti.integral_circleDensityMeasure (E := ℝ) (φ := fun z : ℂ ↦ ‖D z‖ ^ 2)
      ((hφ_cont.comp (continuous_circleMap 0 1)).congr fun θ ↦
        (hφ_agree (circleMap 0 1 θ) (by simp)).symm).aestronglyMeasurable
      (fun _ _ ↦ sq_nonneg _) g_ind
    have h2 := TauCeti.integral_circleDensityMeasure (E := ℝ) (φ := φ_ext)
      (hφ_cont.comp (continuous_circleMap 0 1)).aestronglyMeasurable
      (fun _ _ ↦ sq_nonneg _) g_ind
    have havg_eq : Real.circleAverage (fun ζ : ℂ ↦ ‖D ζ‖ ^ 2 • g_ind ζ) 0 1 =
        Real.circleAverage (fun ζ : ℂ ↦ φ_ext ζ • g_ind ζ) 0 1 := by
      refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
      rw [abs_one] at hζ
      rw [hφ_agree ζ hζ]
    rw [havg_eq, ← h2] at h1
    have hg_eq : ∀ z : Circle, g_ind (z : ℂ) = s.indicator (fun _ ↦ (1 : ℝ)) z := by
      intro z
      by_cases hz : z ∈ s
      · have hz_im : (z : ℂ) ∈ ((↑) : Circle → ℂ) '' s := ⟨z, hz, rfl⟩
        simp [g_ind, hz, hz_im]
      · have hz_im : (z : ℂ) ∉ ((↑) : Circle → ℂ) '' s := by
          rintro ⟨w, hw, hwz⟩
          exact hz (Subtype.ext hwz ▸ hw)
        simp [g_ind, hz, hz_im]
    simp_rw [hg_eq] at h1
    simp only [integral_indicator hs, integral_const, MeasurableSet.univ, Measure.restrict_apply,
      Set.univ_inter, smul_eq_mul, mul_one, Measure.real] at h1
    have hfin1 : IsFiniteMeasure (TauCeti.circleDensityMeasure (fun z : ℂ ↦ ‖D z‖ ^ 2)) :=
      TauCeti.isFiniteMeasure_circleDensityMeasure
        (((hφ_cont.comp (continuous_circleMap 0 1)).congr fun θ ↦
          (hφ_agree (circleMap 0 1 θ) (by simp)).symm).intervalIntegrable 0 (2 * Real.pi))
    have hfin2 : IsFiniteMeasure (TauCeti.circleDensityMeasure φ_ext) :=
      TauCeti.isFiniteMeasure_circleDensityMeasure
        ((hφ_cont.comp (continuous_circleMap 0 1)).intervalIntegrable 0 (2 * Real.pi))
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ s) (measure_ne_top _ s)).mp h1
  rw [hmeas_eq]
  refine infinite_support_circleDensityMeasure hφ_cont fun z hz ↦ ?_
  rw [← hφ_agree z hz]
  rw [Metric.mem_sphere, dist_zero_right] at hz
  exact pow_pos (norm_pos_iff.mpr (hD_ne z hz.le)) 2

/-- **Nevai–Totik exponential decay of Verblunsky coefficients (Nevai–Totik 1989)**:
if `μ` is a Szegő-class measure on `Circle` whose Szegő function `D` extends analytically across
`Circle` without zeros on the closed unit disk, then there exist `C > 0` and `r ∈ (0, 1)` such
that `‖verblunskyAlpha μ n‖ ≤ C * r ^ n` for all `n : ℕ`. -/
theorem nevai_totik_geometric_decay {μ : Measure Circle}
    (hsz : IsSzegoAnalyticNonvanishing μ) :
    ∃ (C r : ℝ), 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ n : ℕ, ‖verblunskyAlpha μ n‖ ≤ C * r ^ n := by
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_of_isSzegoAnalyticNonvanishing hsz
  have hsupp : μ.support.Infinite := infinite_support_of_isSzegoAnalyticNonvanishing hsz
  obtain ⟨R, D, hR1, hD_diff, hD_ne, hμ_eq⟩ := hsz
  let U : Set ℂ := {z : ℂ | z ∈ Metric.ball 0 R ∧ D z ≠ 0}
  have hU_open : IsOpen U := by
    have hcont : ContinuousOn D (Metric.ball 0 R) := hD_diff.continuousOn
    rw [continuousOn_iff_continuous_domRestrict] at hcont
    have hopen_sub : IsOpen {x : Metric.ball (0 : ℂ) R | D x.1 ≠ 0} :=
      isOpen_ne_fun hcont continuous_const
    rw [isOpen_induced_iff] at hopen_sub
    obtain ⟨V, hV_open, hV_eq⟩ := hopen_sub
    have hU_eq : U = Metric.ball 0 R ∩ V := by
      ext z; constructor
      · rintro ⟨hzB, hzD⟩
        have hmem : (⟨z, hzB⟩ : Metric.ball (0 : ℂ) R) ∈ {x : Metric.ball (0 : ℂ) R | D x.1 ≠ 0} :=
          hzD
        rw [← hV_eq] at hmem
        exact ⟨hzB, hmem⟩
      · rintro ⟨hzB, hzV⟩
        have hmem : (⟨z, hzB⟩ : Metric.ball (0 : ℂ) R) ∈ Subtype.val ⁻¹' V := hzV
        rw [hV_eq] at hmem
        exact ⟨hzB, hmem⟩
    rw [hU_eq]
    exact Metric.isOpen_ball.inter hV_open
  have hK_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U := fun z hz ↦
    ⟨Metric.closedBall_subset_ball hR1 hz, hD_ne z (by simpa using hz)⟩
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hU_open hK_sub
  let r₀ : NNReal := ⟨1 + δ / 2, by positivity⟩
  have hr₀_coe : (r₀ : ℝ) = 1 + δ / 2 := rfl
  have hr₀_gt1 : (1 : ℝ) < (r₀ : ℝ) := by linarith
  have hr₀_pos : (0 : NNReal) < r₀ := by
    rw [← NNReal.coe_lt_coe]; exact zero_lt_one.trans hr₀_gt1
  have hr₀_sub : Metric.closedBall (0 : ℂ) r₀ ⊆ U := by
    intro z hz
    refine hthick (Metric.mem_thickening_iff.mpr ?_)
    have hz_le : ‖z‖ ≤ 1 + δ / 2 := by simpa [hr₀_coe] using hz
    rcases le_or_gt ‖z‖ 1 with hle1 | hgt1
    · exact ⟨z, by simpa using hle1, by simpa using hδ_pos⟩
    · have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hgt1).ne'
      refine ⟨(‖z‖⁻¹ : ℝ) • z, ?_, ?_⟩
      · simp [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
      · rw [dist_eq_norm, show z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹) • z by
            rw [sub_smul, one_smul], norm_smul]
        have hinv_lt1 : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
        have hnonneg : 0 ≤ 1 - ‖z‖⁻¹ := sub_nonneg.mpr hinv_lt1.le
        have habs : |1 - ‖z‖⁻¹| = 1 - ‖z‖⁻¹ := abs_of_nonneg hnonneg
        rw [Real.norm_eq_abs, habs]
        have : (1 - ‖z‖⁻¹) * ‖z‖ = ‖z‖ - 1 := by
          rw [sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0), one_mul]
        linarith
  let g : ℂ → ℂ := fun z ↦ (D z)⁻¹
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall 0 r₀) :=
    (hD_diff.mono fun z hz ↦ (hr₀_sub hz).1).inv fun z hz ↦ (hr₀_sub hz).2
  have hfps : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 r₀) 0 r₀ :=
    hg_diff.hasFPowerSeriesOnBall hr₀_pos
  let c : ℕ → ℂ := fun k ↦ (cauchyPowerSeries g 0 r₀).coeff k
  have hc0 : c 0 = g 0 := by
    have h0 := hfps.coeff_zero 1
    simpa [c] using h0
  have hD0_ne : D 0 ≠ 0 := hD_ne 0 (by simp)
  have hc0_ne : c 0 ≠ 0 := by rw [hc0]; exact inv_ne_zero hD0_ne
  let M_g : ℝ := max 1 (sSup ((fun z : ℂ ↦ ‖g z‖) '' Metric.sphere 0 r₀))
  have hMg_pos : 0 < M_g := zero_lt_one.trans_le (le_max_left _ _)
  have hMg_bound : ∀ z ∈ Metric.sphere (0 : ℂ) r₀, ‖g z‖ ≤ M_g := fun z hz ↦
    (le_csSup ((isCompact_sphere (0 : ℂ) r₀).image_of_continuousOn
      (hg_diff.continuousOn.mono Metric.sphere_subset_closedBall).norm).bddAbove
      ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  let ρ : ℝ := (r₀ : ℝ)⁻¹
  have hρ_pos : 0 < ρ := inv_pos.mpr (zero_lt_one.trans hr₀_gt1)
  have hρ_lt1 : ρ < 1 := inv_lt_one_of_one_lt₀ hr₀_gt1
  have hc_bound : ∀ k : ℕ, ‖c k‖ ≤ M_g * ρ ^ k := by
    intro k
    have h1 := TauCeti.norm_circleLaurentCoeff_le (NNReal.coe_nonneg r₀) hMg_bound (k : ℤ)
    rw [TauCeti.circleLaurentCoeff_natCast] at h1
    have hpow : (r₀ : ℝ) ^ (-(k : ℤ)) = ρ ^ k := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rwa [hpow] at h1
  let M_D : ℝ := max 1 (sSup ((fun z : ℂ ↦ ‖D z‖) '' Metric.closedBall 0 1))
  have hMD_pos : 0 < M_D := zero_lt_one.trans_le (le_max_left _ _)
  have hMD_bound : ∀ z : Circle, ‖D (z : ℂ)‖ ≤ M_D := fun z ↦
    (le_csSup ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hD_diff.continuousOn.mono (Metric.closedBall_subset_ball hR1)).norm).bddAbove
      ⟨(z : ℂ), by simp, rfl⟩).trans (le_max_right _ _)
  let C_tail : ℝ := M_g * ρ / (1 - ρ)
  have hC_tail_pos : 0 < C_tail := div_pos (mul_pos hMg_pos hρ_pos) (sub_pos.mpr hρ_lt1)
  let C_prod : ℝ := 2 * (C_tail * M_D) + (C_tail * M_D) ^ 2
  have hC_prod_pos : 0 < C_prod := by positivity
  have hnormSq_upper : ∀ m : ℕ, opucNormSq μ m ≤ ‖D 0‖ ^ 2 + ‖D 0‖ ^ 2 * C_prod * ρ ^ m := by
    intro m
    let Pm : ℂ[X] := ∑ k ∈ Finset.range (m + 1), C (c k) * X ^ k
    let Qm : ℂ[X] := C ((starRingEnd ℂ (c 0))⁻¹) * circleStar m Pm
    have hPm_deg : Pm.degree ≤ (m : WithBot ℕ) := by
      refine (degree_sum_le _ _).trans ((Finset.sup_le_iff).mpr fun k hk ↦ ?_)
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc (C (c k) * X ^ k).degree
          ≤ (C (c k)).degree + (X ^ k : ℂ[X]).degree := degree_mul_le _ _
        _ ≤ 0 + (k : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
        _ = (k : WithBot ℕ) := zero_add _
        _ ≤ (m : WithBot ℕ) := WithBot.coe_le_coe.mpr hk_le
    have hQm_coeff : Qm.coeff m = 1 := by
      dsimp only [Qm]
      rw [coeff_C_mul, coeff_circleStar_self]
      have hPm0 : Pm.coeff 0 = c 0 := by simp [Pm, coeff_X_pow]
      have hstar_ne : starRingEnd ℂ (c 0) ≠ 0 :=
        (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hc0_ne
      rw [hPm0, inv_mul_cancel₀ hstar_ne]
    have hQm_ne : Qm ≠ 0 := by
      intro h0
      rw [h0, coeff_zero] at hQm_coeff
      exact zero_ne_one hQm_coeff
    have hQm_deg : Qm.degree = (m : WithBot ℕ) := by
      have hle : Qm.degree ≤ (m : WithBot ℕ) :=
        (degree_mul_le _ _).trans
          (by simpa using add_le_add degree_C_le (degree_circleStar_le m Pm))
      have hge : (m : WithBot ℕ) ≤ Qm.degree := by
        rw [degree_eq_natDegree hQm_ne, Nat.cast_le]
        exact Polynomial.le_natDegree_of_ne_zero (by rw [hQm_coeff]; exact one_ne_zero)
      exact le_antisymm hle hge
    have hQm_monic : Qm.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_eq_of_degree_eq_some hQm_deg,
        hQm_coeff]
    have hphi_le_Qm : opucNormSq μ m ≤ (circlePolyInner μ Qm Qm).re := by
      have hdiff_deg : (Qm - opucPhi μ m).degree < (m : WithBot ℕ) := by
        rw [← hQm_deg]
        exact degree_sub_lt_left (hQm_deg.trans (degree_opucPhi μ m).symm) hQm_ne
          (hQm_monic.leadingCoeff.trans (opucPhi_monic μ m).leadingCoeff.symm)
      have horth1 : circlePolyInner μ (opucPhi μ m) (Qm - opucPhi μ m) = 0 :=
        opucPhi_orthog_of_degree_lt hsupp m hdiff_deg
      have horth2 : circlePolyInner μ (Qm - opucPhi μ m) (opucPhi μ m) = 0 := by
        rw [← circlePolyInner_conj_symm, horth1, map_zero]
      have hsplit : Qm = opucPhi μ m + (Qm - opucPhi μ m) := by ring
      have hpyth : circlePolyInner μ Qm Qm =
          circlePolyInner μ (opucPhi μ m) (opucPhi μ m) +
            circlePolyInner μ (Qm - opucPhi μ m) (Qm - opucPhi μ m) := by
        conv_lhs => rw [hsplit]
        rw [circlePolyInner_add_left, circlePolyInner_add_right, circlePolyInner_add_right,
          horth1, horth2]
        ring
      have hre := congrArg Complex.re hpyth
      rw [Complex.add_re, ← opucNormSq_def] at hre
      linarith [circlePolyInner_self_re_nonneg μ (Qm - opucPhi μ m)]
    have hpointwise : ∀ z : Circle,
        ‖Qm.eval (z : ℂ)‖ ^ 2 * ‖D (z : ℂ)‖ ^ 2 ≤
          ‖D 0‖ ^ 2 + ‖D 0‖ ^ 2 * C_prod * ρ ^ m := by
      intro z
      have hz_eball : (z : ℂ) ∈ Metric.eball 0 r₀ := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
          ← NNReal.coe_lt_coe]
        simpa using hr₀_gt1
      have hsum : HasSum (fun k : ℕ ↦ c k * (z : ℂ) ^ k) (g (z : ℂ)) := by
        have h := hfps.hasSum hz_eball
        simpa [c, mul_comm] using h
      have htail_sum : HasSum (fun k : ℕ ↦ c (k + (m + 1)) * (z : ℂ) ^ (k + (m + 1)))
          (g (z : ℂ) - Pm.eval (z : ℂ)) := by
        have hsplit := (hasSum_nat_add_iff' (m + 1)).mpr hsum
        have hPm_eval : Pm.eval (z : ℂ) = ∑ k ∈ Finset.range (m + 1), c k * (z : ℂ) ^ k := by
          simp [Pm, eval_finsetSum]
        rw [← hPm_eval] at hsplit
        exact hsplit
      have hgeom : Summable (fun k : ℕ ↦ M_g * ρ ^ (k + (m + 1))) :=
        ((summable_geometric_of_lt_one hρ_pos.le hρ_lt1).mul_left (M_g * ρ ^ (m + 1))).congr
          fun k ↦ by rw [pow_add]; ring
      have hterm_le : ∀ k : ℕ,
          ‖c (k + (m + 1)) * (z : ℂ) ^ (k + (m + 1))‖ ≤ M_g * ρ ^ (k + (m + 1)) := fun k ↦ by
        rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]
        exact hc_bound _
      have hsumm_norm : Summable (fun k : ℕ ↦ ‖c (k + (m + 1)) * (z : ℂ) ^ (k + (m + 1))‖) :=
        hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      have htail_norm : ‖g (z : ℂ) - Pm.eval (z : ℂ)‖ ≤ C_tail * ρ ^ m := by
        rw [← htail_sum.tsum_eq]
        calc ‖∑' k : ℕ, c (k + (m + 1)) * (z : ℂ) ^ (k + (m + 1))‖
            ≤ ∑' k : ℕ, ‖c (k + (m + 1)) * (z : ℂ) ^ (k + (m + 1))‖ :=
              norm_tsum_le_tsum_norm hsumm_norm
          _ ≤ ∑' k : ℕ, M_g * ρ ^ (k + (m + 1)) :=
              hsumm_norm.tsum_mono hgeom hterm_le
          _ = ∑' k : ℕ, (M_g * ρ ^ (m + 1)) * ρ ^ k := by
              congr 1; ext k; rw [pow_add]; ring
          _ = (M_g * ρ ^ (m + 1)) * (1 - ρ)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one hρ_pos.le hρ_lt1]
          _ = C_tail * ρ ^ m := by
              dsimp [C_tail]; rw [div_eq_mul_inv, pow_succ']; ring
      have hPD_diff : Pm.eval (z : ℂ) * D (z : ℂ) - 1 =
          (Pm.eval (z : ℂ) - g (z : ℂ)) * D (z : ℂ) := by
        have hgD : g (z : ℂ) * D (z : ℂ) = 1 :=
          inv_mul_cancel₀ (hD_ne (z : ℂ) (by simp))
        linear_combination hgD
      have hPD_norm : ‖Pm.eval (z : ℂ) * D (z : ℂ)‖ ≤ 1 + (C_tail * M_D) * ρ ^ m := by
        have htri : ‖Pm.eval (z : ℂ) * D (z : ℂ)‖ ≤ 1 + ‖Pm.eval (z : ℂ) * D (z : ℂ) - 1‖ := by
          have h1 := norm_add_le (1 : ℂ) (Pm.eval (z : ℂ) * D (z : ℂ) - 1)
          simpa using h1
        have hsub_norm : ‖Pm.eval (z : ℂ) * D (z : ℂ) - 1‖ =
            ‖g (z : ℂ) - Pm.eval (z : ℂ)‖ * ‖D (z : ℂ)‖ := by
          rw [hPD_diff, norm_mul, norm_sub_rev]
        rw [hsub_norm] at htri
        have hmul_le : ‖g (z : ℂ) - Pm.eval (z : ℂ)‖ * ‖D (z : ℂ)‖ ≤ (C_tail * M_D) * ρ ^ m := by
          calc ‖g (z : ℂ) - Pm.eval (z : ℂ)‖ * ‖D (z : ℂ)‖
              ≤ (C_tail * ρ ^ m) * M_D :=
                mul_le_mul htail_norm (hMD_bound z) (norm_nonneg _) (by positivity)
            _ = (C_tail * M_D) * ρ ^ m := by ring
        linarith
      have hPD_sq : ‖Pm.eval (z : ℂ) * D (z : ℂ)‖ ^ 2 ≤ 1 + C_prod * ρ ^ m := by
        have h1 : ‖Pm.eval (z : ℂ) * D (z : ℂ)‖ ^ 2 ≤ (1 + (C_tail * M_D) * ρ ^ m) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hPD_norm 2
        have hρm_le : (ρ ^ m) ^ 2 ≤ ρ ^ m :=
          pow_le_of_le_one (pow_nonneg hρ_pos.le m) (pow_le_one₀ hρ_pos.le hρ_lt1.le) (by norm_num)
        dsimp [C_prod]
        nlinarith [sq_nonneg (C_tail * M_D)]
      have hQm_norm : ‖Qm.eval (z : ℂ)‖ = ‖D 0‖ * ‖Pm.eval (z : ℂ)‖ := by
        dsimp only [Qm]
        rw [eval_mul, eval_C, eval_circleStar_circle m hPm_deg z, norm_mul, norm_inv,
          Complex.norm_conj, hc0, norm_inv, inv_inv, norm_mul, norm_pow, Circle.norm_coe,
          one_pow, one_mul, Complex.norm_conj]
      calc ‖Qm.eval (z : ℂ)‖ ^ 2 * ‖D (z : ℂ)‖ ^ 2
          = ‖D 0‖ ^ 2 * ‖Pm.eval (z : ℂ) * D (z : ℂ)‖ ^ 2 := by
            rw [hQm_norm, norm_mul]; ring
        _ ≤ ‖D 0‖ ^ 2 * (1 + C_prod * ρ ^ m) :=
            mul_le_mul_of_nonneg_left hPD_sq (sq_nonneg _)
        _ = ‖D 0‖ ^ 2 + ‖D 0‖ ^ 2 * C_prod * ρ ^ m := by ring
    have hQm_inner : (circlePolyInner μ Qm Qm).re ≤ ‖D 0‖ ^ 2 + ‖D 0‖ ^ 2 * C_prod * ρ ^ m := by
      rw [hμ_eq, circlePolyInner_def]
      have hw_cont : Continuous (fun θ : ℝ ↦ ‖D (circleMap 0 1 θ)‖ ^ 2) := by
        refine ((hD_diff.continuousOn.mono (Metric.closedBall_subset_ball hR1)).comp_continuous
          (continuous_circleMap 0 1) fun θ ↦ by simp).norm.pow 2
      have havg := TauCeti.integral_circleDensityMeasure (E := ℂ) (φ := fun z : ℂ ↦ ‖D z‖ ^ 2)
        hw_cont.aestronglyMeasurable (fun _ _ ↦ sq_nonneg _)
        (fun ζ : ℂ ↦ Qm.eval ζ * starRingEnd ℂ (Qm.eval ζ))
      rw [havg]
      have hre_avg : (Real.circleAverage (fun ζ : ℂ ↦
          ‖D ζ‖ ^ 2 • (Qm.eval ζ * starRingEnd ℂ (Qm.eval ζ))) 0 1).re =
          Real.circleAverage (fun ζ : ℂ ↦ ‖Qm.eval ζ‖ ^ 2 * ‖D ζ‖ ^ 2) 0 1 := by
        simp only [Real.circleAverage_def, Complex.real_smul, smul_eq_mul]
        have hint : IntervalIntegrable (fun θ : ℝ ↦
            ((‖D (circleMap 0 1 θ)‖ ^ 2 : ℝ) : ℂ) *
              (Qm.eval (circleMap 0 1 θ) * starRingEnd ℂ (Qm.eval (circleMap 0 1 θ))))
            MeasureTheory.volume 0 (2 * Real.pi) := by
          refine ((Complex.continuous_ofReal.comp hw_cont).mul ?_).intervalIntegrable
            0 (2 * Real.pi)
          exact (Qm.continuous.comp (continuous_circleMap 0 1)).mul
            (continuous_star.comp (Qm.continuous.comp (continuous_circleMap 0 1)))
        rw [Complex.re_ofReal_mul, ← Complex.reCLM_apply,
          ← Complex.reCLM.intervalIntegral_comp_comm hint]
        congr 1
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [Complex.reCLM_apply, Complex.re_ofReal_mul, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_re, mul_comm]
      rw [hre_avg, Real.circleAverage_def, smul_eq_mul]
      have hconst_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (‖D 0‖ ^ 2 + ‖D 0‖ ^ 2 * C_prod * ρ ^ m) =
          (2 * Real.pi) * (‖D 0‖ ^ 2 + ‖D 0‖ ^ 2 * C_prod * ρ ^ m) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hint_lhs : IntervalIntegrable
          (fun θ : ℝ ↦ ‖Qm.eval (circleMap 0 1 θ)‖ ^ 2 * ‖D (circleMap 0 1 θ)‖ ^ 2)
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (((Qm.continuous.comp (continuous_circleMap 0 1)).norm.pow 2).mul
          hw_cont).intervalIntegrable 0 (2 * Real.pi)
      have hle_int := intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_lhs
        intervalIntegrable_const fun θ _ ↦ by
          have hcm : circleMap 0 1 θ = (Circle.exp θ : ℂ) := by
            simp [circleMap, Circle.coe_exp]
          simpa [hcm] using hpointwise (Circle.exp θ)
      rw [hconst_int] at hle_int
      calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖Qm.eval (circleMap 0 1 θ)‖ ^ 2 * ‖D (circleMap 0 1 θ)‖ ^ 2
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (‖D 0‖ ^ 2 + ‖D 0‖ ^ 2 * C_prod * ρ ^ m)) :=
            mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr Real.two_pi_pos.le)
        _ = ‖D 0‖ ^ 2 + ‖D 0‖ ^ 2 * C_prod * ρ ^ m := by
            rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
    exact hphi_le_Qm.trans hQm_inner
  have hnormSq_lower : ∀ m : ℕ, ‖D 0‖ ^ 2 ≤ opucNormSq μ (m + 1) := by
    intro m
    let F : ℂ → ℂ := fun z ↦ (opucPhiStar μ (m + 1)).eval z * D z
    have hF_diff : DifferentiableOn ℂ F (Metric.closedBall 0 (1 : NNReal)) :=
      (opucPhiStar μ (m + 1)).differentiable.differentiableOn.mul
        (hD_diff.mono (Metric.closedBall_subset_ball hR1))
    have hF_fps : HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 (1 : NNReal)) 0 (1 : NNReal) :=
      hF_diff.hasFPowerSeriesOnBall zero_lt_one
    have hF0 : F 0 = D 0 := by simp [F]
    have havg_F : Real.circleAverage F 0 1 = D 0 := by
      have hc0_F : (cauchyPowerSeries F 0 (1 : NNReal)).coeff 0 = D 0 := by
        have h := hF_fps.coeff_zero 1
        simpa [hF0] using h
      rw [← hc0_F, ← TauCeti.circleLaurentCoeff_natCast F 0 (1 : NNReal) 0,
        TauCeti.circleLaurentCoeff_def]
      simp only [Nat.cast_zero, neg_zero, zero_sub, zpow_neg_one, NNReal.coe_one,
        Real.circleAverage_def, circleIntegral, circleMap, deriv_circleMap, zero_add,
        Complex.ofReal_one, one_mul, sub_zero, smul_eq_mul]
      have hconst_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (↑θ * Complex.I))⁻¹ * (Complex.I * Complex.exp (↑θ * Complex.I)) *
            F (Complex.exp (↑θ * Complex.I)) =
          Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), F (Complex.exp (↑θ * Complex.I)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hexp_ne : Complex.exp (↑θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
        calc (Complex.exp (↑θ * Complex.I))⁻¹ * (Complex.I * Complex.exp (↑θ * Complex.I)) *
              F (Complex.exp (↑θ * Complex.I))
            = Complex.I * ((Complex.exp (↑θ * Complex.I))⁻¹ * Complex.exp (↑θ * Complex.I)) *
                F (Complex.exp (↑θ * Complex.I)) := by ring
          _ = Complex.I * F (Complex.exp (↑θ * Complex.I)) := by
                rw [inv_mul_cancel₀ hexp_ne, mul_one]
      have hrew_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (↑θ * Complex.I) * Complex.I *
            ((Complex.exp (↑θ * Complex.I))⁻¹ * F (Complex.exp (↑θ * Complex.I)))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (Complex.exp (↑θ * Complex.I))⁻¹ * (Complex.I * Complex.exp (↑θ * Complex.I)) *
              F (Complex.exp (↑θ * Complex.I)) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        ring
      rw [hrew_int, hconst_int]
      have hcomm_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), F (Complex.exp (↑θ * Complex.I))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), F (Complex.exp (Complex.I * ↑θ)) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [mul_comm (↑θ : ℂ) Complex.I]
      rw [hcomm_int]
      field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      field_simp [Real.pi_ne_zero]
    have hF_cont : Continuous (fun θ : ℝ ↦ F (circleMap 0 1 θ)) := by
      refine ((opucPhiStar μ (m + 1)).continuous.comp (continuous_circleMap 0 1)).mul ?_
      exact (hD_diff.continuousOn.mono (Metric.closedBall_subset_ball hR1)).comp_continuous
        (continuous_circleMap 0 1) fun θ ↦ by simp
    have hD0_le : ‖D 0‖ ≤ Real.circleAverage (fun ζ : ℂ ↦ ‖F ζ‖) 0 1 := by
      rw [← havg_F, Real.circleAverage_def, Real.circleAverage_def, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le), smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
        (inv_nonneg.mpr Real.two_pi_pos.le)
    let a : ℝ := Real.circleAverage (fun ζ : ℂ ↦ ‖F ζ‖) 0 1
    have hvar : 0 ≤ Real.circleAverage (fun ζ : ℂ ↦ (‖F ζ‖ - a) ^ 2) 0 1 := by
      rw [Real.circleAverage_def, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
    have hcs : a ^ 2 ≤ Real.circleAverage (fun ζ : ℂ ↦ ‖F ζ‖ ^ 2) 0 1 := by
      have hint1 : IntervalIntegrable (fun θ : ℝ ↦ ‖F (circleMap 0 1 θ)‖ ^ 2)
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (hF_cont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)
      have hint2 : IntervalIntegrable (fun θ : ℝ ↦ 2 * a * ‖F (circleMap 0 1 θ)‖)
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (hF_cont.norm.const_mul (2 * a)).intervalIntegrable 0 (2 * Real.pi)
      have hexp : Real.circleAverage (fun ζ : ℂ ↦ (‖F ζ‖ - a) ^ 2) 0 1 =
          Real.circleAverage (fun ζ : ℂ ↦ ‖F ζ‖ ^ 2) 0 1 - a ^ 2 := by
        simp only [Real.circleAverage_def, smul_eq_mul]
        have hfun : (fun θ : ℝ ↦ (‖F (circleMap 0 1 θ)‖ - a) ^ 2) =
            fun θ : ℝ ↦ (‖F (circleMap 0 1 θ)‖ ^ 2 - 2 * a * ‖F (circleMap 0 1 θ)‖) + a ^ 2 := by
          ext θ; ring
        rw [hfun, intervalIntegral.integral_add (hint1.sub hint2) intervalIntegrable_const,
          intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
        have hconst : ∫ θ in (0 : ℝ)..(2 * Real.pi), a ^ 2 = (2 * Real.pi) * a ^ 2 := by
          simp [mul_comm]
        rw [hconst]
        have havg_a : (2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (circleMap 0 1 θ)‖ = a := by
          simp [a, Real.circleAverage_def, smul_eq_mul]
        have h2pi_ne : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
        rw [mul_add, mul_sub, ← mul_assoc, mul_comm ((2 * Real.pi)⁻¹) (2 * a),
          mul_assoc (2 * a), havg_a, ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
        ring
      linarith
    have havg_eq_normSq : Real.circleAverage (fun ζ : ℂ ↦ ‖F ζ‖ ^ 2) 0 1 =
        opucNormSq μ (m + 1) := by
      have hw_cont : Continuous (fun θ : ℝ ↦ ‖D (circleMap 0 1 θ)‖ ^ 2) := by
        refine ((hD_diff.continuousOn.mono (Metric.closedBall_subset_ball hR1)).comp_continuous
          (continuous_circleMap 0 1) fun θ ↦ by simp).norm.pow 2
      have havg := TauCeti.integral_circleDensityMeasure (E := ℂ) (φ := fun z : ℂ ↦ ‖D z‖ ^ 2)
        hw_cont.aestronglyMeasurable (fun _ _ ↦ sq_nonneg _)
        (fun ζ : ℂ ↦ (opucPhiStar μ (m + 1)).eval ζ *
          starRingEnd ℂ ((opucPhiStar μ (m + 1)).eval ζ))
      rw [hμ_eq] at havg
      rw [opucNormSq_def, ← circlePolyInner_opucPhiStar_self, hμ_eq, circlePolyInner_def,
        havg, Real.circleAverage_def, Real.circleAverage_def, Complex.real_smul, smul_eq_mul]
      have hint : IntervalIntegrable (fun θ : ℝ ↦
          ‖D (circleMap 0 1 θ)‖ ^ 2 •
            ((opucPhiStar μ (m + 1)).eval (circleMap 0 1 θ) *
              starRingEnd ℂ ((opucPhiStar μ (m + 1)).eval (circleMap 0 1 θ))))
          MeasureTheory.volume 0 (2 * Real.pi) := by
        refine (hw_cont.smul ?_).intervalIntegrable 0 (2 * Real.pi)
        exact ((opucPhiStar μ (m + 1)).continuous.comp (continuous_circleMap 0 1)).mul
          (continuous_star.comp ((opucPhiStar μ (m + 1)).continuous.comp
            (continuous_circleMap 0 1)))
      rw [← hμ_eq, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
        ← Complex.reCLM.intervalIntegral_comp_comm hint]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      dsimp [F]
      rw [norm_mul]; ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hD0_le 2).trans (hcs.trans havg_eq_normSq.le)
  let r : ℝ := Real.sqrt ρ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hρ_pos
  have hρ_eq : ρ = r ^ 2 := (Real.sq_sqrt hρ_pos.le).symm
  have hr_lt1 : r < 1 := by
    rw [← sq_lt_sq₀ hr_pos.le zero_le_one, ← hρ_eq, one_pow]
    exact hρ_lt1
  let C_alpha : ℝ := max 1 (Real.sqrt C_prod / r)
  have hC_alpha_pos : 0 < C_alpha := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C_alpha, r, hC_alpha_pos, hr_pos, hr_lt1, fun n ↦ ?_⟩
  cases n with
  | zero =>
    simp only [verblunskyAlpha_zero, norm_one, pow_zero, mul_one]
    exact le_max_left _ _
  | succ m =>
    have hlow := hnormSq_lower m
    have hup := hnormSq_upper m
    rw [opucNormSq_succ hsupp m] at hlow
    have hα_lt1 : ‖verblunskyAlpha μ (m + 1)‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (norm_verblunskyAlpha_lt_one hsupp m).le
    have h1 : ‖D 0‖ ^ 2 ≤ (1 - ‖verblunskyAlpha μ (m + 1)‖ ^ 2) *
        (‖D 0‖ ^ 2 + ‖D 0‖ ^ 2 * C_prod * ρ ^ m) :=
      hlow.trans (mul_le_mul_of_nonneg_left hup (by linarith))
    have hD0_sq_pos : 0 < ‖D 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hD0_ne)
    have h2 : ‖D 0‖ ^ 2 * ‖verblunskyAlpha μ (m + 1)‖ ^ 2 ≤ ‖D 0‖ ^ 2 * (C_prod * ρ ^ m) := by
      have h3 : ‖verblunskyAlpha μ (m + 1)‖ ^ 2 * (‖D 0‖ ^ 2 * C_prod * ρ ^ m) ≥ 0 :=
        by positivity
      nlinarith
    have hα_sq : ‖verblunskyAlpha μ (m + 1)‖ ^ 2 ≤ C_prod * ρ ^ m :=
      (mul_le_mul_iff_of_pos_left hD0_sq_pos).mp h2
    have hα_le : ‖verblunskyAlpha μ (m + 1)‖ ≤ Real.sqrt C_prod * r ^ m := by
      have hsq_rhs : (Real.sqrt C_prod * r ^ m) ^ 2 = C_prod * ρ ^ m := by
        rw [mul_pow, Real.sq_sqrt hC_prod_pos.le, ← pow_mul, mul_comm m 2, pow_mul, ← hρ_eq]
      exact le_of_sq_le_sq (by rw [hsq_rhs]; exact hα_sq) (by positivity)
    calc ‖verblunskyAlpha μ (m + 1)‖
        ≤ Real.sqrt C_prod * r ^ m := hα_le
      _ = (Real.sqrt C_prod / r) * r ^ (m + 1) := by
          rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ hr_pos.ne']
      _ ≤ C_alpha * r ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_pos.le _)

end Papers.arxiv_1705_06802
