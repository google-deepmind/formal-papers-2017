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

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_1705_06802.CircleConvergence

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Lagrange Interpolation on `[-1, 1]` via Unit-Circle Lifts

Formalization of polynomial Lagrange interpolation on `[-1, 1]`, the upper-semicircle nodal lift
`x ↦ (x, √(1 - x^2))`, the algebraic identification `L_{-n, n-1}(F; z) = l_{n-1}(f; (z + z⁻¹)/2)`,
and Theorem 4 of `arXiv:1705.06802v1`.

## Main declarations

* `polyLagrangeInterp`: Lagrange interpolation polynomial on `ℝ` via `Lagrange.interpolate`.
* `upperCircleLift`: canonical map `[-1, 1] → Circle` sending `x` to `x + i √(1 - x^2)`.
* `theorem_4_interval_lagrange_convergence`: Theorem 4, uniform convergence of
  Lagrange interpolation polynomials on `[-1, 1]` for functions with `λ(f, δ) = o(δ^{1/2})`
  when the lifted symmetric nodal polynomial `W_{2n}(z) = ∏_{j=1}^n (z - z_j)(z - \bar{z_j})`
  satisfies the admissibility bounds.

## Source correspondence

* `main.tex` (`arXiv:1705.06802v1`), Section 3:
  - Theorem 4 (lines 197–223): `theorem_4_interval_lagrange_convergence`.
-/

@[expose] public section
noncomputable section

open Filter Finset Metric Polynomial
open scoped Topology

namespace Papers.arxiv_1705_06802

/-! ### Polynomial Lagrange Interpolation on `ℝ` and Upper-Semicircle Lift -/

/-- The Lagrange interpolation polynomial `l_{n-1}(x)` on `ℝ` at nodes `x : Fin n → ℝ` with
values `y : Fin n → ℝ`. -/
def polyLagrangeInterp {n : ℕ} (x y : Fin n → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ x y

/-- Definitional unfolding of `polyLagrangeInterp`. -/
theorem polyLagrangeInterp_def {n : ℕ} (x y : Fin n → ℝ) :
    polyLagrangeInterp x y = Lagrange.interpolate Finset.univ x y :=
  rfl

/-- At each distinct node `x j`, `polyLagrangeInterp x y` evaluates to `y j`. -/
@[simp]
theorem eval_polyLagrangeInterp_node {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (y : Fin n → ℝ) (j : Fin n) :
    (polyLagrangeInterp x y).eval (x j) = y j :=
  Lagrange.eval_interpolate_at_node y hx.injOn (Finset.mem_univ j)

/-- For `1 ≤ n` and injective `x : Fin n → ℝ`, `(polyLagrangeInterp x y).degree < n`. -/
theorem degree_polyLagrangeInterp_lt {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : Function.Injective x) (y : Fin n → ℝ) :
    (polyLagrangeInterp x y).degree < (n : WithBot ℕ) := by
  refine (Lagrange.degree_interpolate_le y hx.injOn).trans_lt ?_
  rw [Finset.card_univ, Fintype.card_fin]
  exact_mod_cast (show n - 1 < n by omega)

/-- Canonical upper-semicircle lift `x ↦ x + i √(1 - x^2) : Circle` for `x ∈ [-1, 1]`. -/
def upperCircleLift (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : Circle :=
  ⟨⟨x, Real.sqrt (1 - x ^ 2)⟩, by
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hnsq : Complex.normSq ⟨x, Real.sqrt (1 - x ^ 2)⟩ = 1 := by
      rw [Complex.normSq_apply, Real.mul_self_sqrt h1]
      ring
    change (⟨x, Real.sqrt (1 - x ^ 2)⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← Complex.normSq_eq_norm_sq, hnsq, one_pow]⟩

@[simp]
theorem re_upperCircleLift (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (upperCircleLift x hx : ℂ).re = x :=
  rfl

@[simp]
theorem im_upperCircleLift (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (upperCircleLift x hx : ℂ).im = Real.sqrt (1 - x ^ 2) :=
  rfl

/-- On `Circle`, `(z + z⁻¹) / 2 = z.re`. -/
theorem circle_add_inv_div_two (z : Circle) :
    ((z : ℂ) + (z : ℂ)⁻¹) / 2 = ((z : ℂ).re : ℂ) := by
  have hinv : (z : ℂ)⁻¹ = starRingEnd ℂ (z : ℂ) := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
  rw [hinv, Complex.add_conj]
  push_cast
  ring

/-- For `x ∈ (-1, 1)`, `upperCircleLift x hx` and its inverse `(upperCircleLift x hx)⁻¹` are
distinct points on `Circle`. -/
theorem upperCircleLift_ne_inv {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    upperCircleLift x ⟨hx.1.le, hx.2.le⟩ ≠ (upperCircleLift x ⟨hx.1.le, hx.2.le⟩)⁻¹ := by
  intro heq
  have him := congrArg (fun z : Circle ↦ (z : ℂ).im) heq
  rw [Circle.coe_inv_eq_conj, Complex.conj_im] at him
  change Real.sqrt (1 - x ^ 2) = -Real.sqrt (1 - x ^ 2) at him
  have hpos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
  linarith

/-! ### Laurent Lift of Polynomials in `(z + z⁻¹) / 2` -/

/-- Lift a real polynomial `P : ℝ[X]` to the symmetric Laurent polynomial `P((T + T⁻¹) / 2)` in
`LaurentPolynomial ℂ`. -/
def realPolyToSymmLaurent (P : ℝ[X]) : LaurentPolynomial ℂ :=
  Polynomial.eval₂ ((LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ).comp Complex.ofRealHom)
    ((1 / 2 : ℂ) • (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))) P

private lemma evalCircle_realPolyToSymmLaurent (P : ℝ[X]) (z : Circle) :
    evalCircle (realPolyToSymmLaurent P) z = ((Polynomial.eval (z : ℂ).re P : ℝ) : ℂ) := by
  have heval_base :
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 (z : ℂ) z.coe_ne_zero)
        ((1 / 2 : ℂ) • (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))) =
      ((z : ℂ).re : ℂ) := by
    rw [LaurentPolynomial.smul_eq_C_mul, map_mul, map_add, LaurentPolynomial.eval₂_C,
      RingHom.id_apply, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T]
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0, zpow_one, zpow_neg_one]
    have h := circle_add_inv_div_two z
    linear_combination h
  have hP_eval : Polynomial.eval (z : ℂ).re P =
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (z : ℂ).re ^ i :=
    Polynomial.eval_eq_sum_range (p := P) (x := (z : ℂ).re)
  rw [hP_eval, realPolyToSymmLaurent, Polynomial.eval₂_eq_sum_range, evalCircle_def]
  simp only [map_sum, map_mul, RingHom.coe_comp, Function.comp_apply, LaurentPolynomial.eval₂_C,
    RingHom.id_apply, map_pow, heval_base, Complex.ofRealHom_eq_coe, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow]

private lemma mul_T_one_mem_laurentSpan {x : LaurentPolynomial ℂ} {p q : ℕ}
    (hx : x ∈ laurentSpan p q) :
    x * LaurentPolynomial.T 1 ∈ laurentSpan p (q + 1) := by
  rw [laurentSpan_def] at hx ⊢
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun y₁ y₂ _ _ ih1 ih2 ↦ by rw [add_mul]; exact Submodule.add_mem _ ih1 ih2)
    (fun c y _ ih ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ih) hx
  rcases hy with ⟨k, hk, rfl⟩
  simp only [Finset.coe_Icc, Set.mem_Icc] at hk
  rw [← LaurentPolynomial.T_add]
  exact T_mem_laurentSpan (by omega) (by omega)

private lemma mul_T_neg_one_mem_laurentSpan {x : LaurentPolynomial ℂ} {p q : ℕ}
    (hx : x ∈ laurentSpan p q) :
    x * LaurentPolynomial.T (-1) ∈ laurentSpan (p + 1) q := by
  rw [laurentSpan_def] at hx ⊢
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun y₁ y₂ _ _ ih1 ih2 ↦ by rw [add_mul]; exact Submodule.add_mem _ ih1 ih2)
    (fun c y _ ih ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ih) hx
  rcases hy with ⟨k, hk, rfl⟩
  simp only [Finset.coe_Icc, Set.mem_Icc] at hk
  rw [← LaurentPolynomial.T_add]
  exact T_mem_laurentSpan (by omega) (by omega)

private lemma symmBasis_pow_mem_laurentSpan (m : ℕ) :
    (((1 / 2 : ℂ) • (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))) :
      LaurentPolynomial ℂ) ^ m ∈ laurentSpan m m := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact T_mem_laurentSpan le_rfl le_rfl
  | succ j ih =>
    rw [pow_succ, mul_smul_comm, mul_add]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
    · exact laurentSpan_mono (by omega) le_rfl (mul_T_one_mem_laurentSpan ih)
    · exact laurentSpan_mono le_rfl (by omega) (mul_T_neg_one_mem_laurentSpan ih)

private lemma realPolyToSymmLaurent_mem_laurentSpan {P : ℝ[X]} {n : ℕ}
    (hdeg : P.degree < (n : WithBot ℕ)) :
    realPolyToSymmLaurent P ∈ laurentSpan n (n - 1) := by
  by_cases hP0 : P = 0
  · subst hP0
    simp [realPolyToSymmLaurent]
  rw [realPolyToSymmLaurent, Polynomial.eval₂_eq_sum_range]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hk_lt : k < n := by
    have h1 := Finset.mem_range.mp hk
    rw [degree_eq_natDegree hP0, Nat.cast_lt] at hdeg
    omega
  rw [RingHom.coe_comp, Function.comp_apply, Complex.ofRealHom_eq_coe,
    ← LaurentPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _
    (laurentSpan_mono (by omega) (by omega) (symmBasis_pow_mem_laurentSpan k))

/-! ### Theorem 4 -/

/-- Pairing `n` interior nodes `x : Fin n → ℝ` (`x j ∈ (-1, 1)`) into `2n` distinct points on
`Circle` via `z_j = upperCircleLift (x j)` and `z_{n+j} = z_j⁻¹`. -/
def pairedCircleNodes {n : ℕ} (x : Fin n → ℝ) (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) :
    Fin (n + n) → Circle :=
  Fin.addCases (fun j ↦ upperCircleLift (x j) ⟨(hx j).1.le, (hx j).2.le⟩)
    (fun j ↦ (upperCircleLift (x j) ⟨(hx j).1.le, (hx j).2.le⟩)⁻¹)

/-- Definitional unfolding of `pairedCircleNodes`. -/
theorem pairedCircleNodes_def {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) :
    pairedCircleNodes x hx =
      Fin.addCases (fun j ↦ upperCircleLift (x j) ⟨(hx j).1.le, (hx j).2.le⟩)
        (fun j ↦ (upperCircleLift (x j) ⟨(hx j).1.le, (hx j).2.le⟩)⁻¹) :=
  rfl

/-- First half of `pairedCircleNodes` evaluates to `upperCircleLift (x j)`. -/
theorem pairedCircleNodes_left {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) (j : Fin n) :
    pairedCircleNodes x hx (Fin.castAdd n j) =
      upperCircleLift (x j) ⟨(hx j).1.le, (hx j).2.le⟩ :=
  Fin.addCases_left j

/-- Second half of `pairedCircleNodes` evaluates to `(upperCircleLift (x j))⁻¹`. -/
theorem pairedCircleNodes_right {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) (j : Fin n) :
    pairedCircleNodes x hx (Fin.natAdd n j) =
      (upperCircleLift (x j) ⟨(hx j).1.le, (hx j).2.le⟩)⁻¹ :=
  Fin.addCases_right j

/-- Injectivity of `pairedCircleNodes` for injective interior nodes in `(-1, 1)`. -/
theorem pairedCircleNodes_injective {n : ℕ} {x : Fin n → ℝ}
    (hx_inj : Function.Injective x) (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) :
    Function.Injective (pairedCircleNodes x hx) := by
  intro i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;>
    intro hij
  · rw [pairedCircleNodes_left, pairedCircleNodes_left] at hij
    have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) hij
    change x i₁ = x j₁ at hre
    rw [hx_inj hre]
  · rw [pairedCircleNodes_left, pairedCircleNodes_right] at hij
    have him := congrArg (fun z : Circle ↦ (z : ℂ).im) hij
    rw [Circle.coe_inv_eq_conj, Complex.conj_im] at him
    change Real.sqrt (1 - x i₁ ^ 2) = -Real.sqrt (1 - x j₂ ^ 2) at him
    have hpos1 : 0 < Real.sqrt (1 - x i₁ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [(hx i₁).1, (hx i₁).2])
    have hpos2 : 0 < Real.sqrt (1 - x j₂ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [(hx j₂).1, (hx j₂).2])
    linarith
  · rw [pairedCircleNodes_right, pairedCircleNodes_left] at hij
    have him := congrArg (fun z : Circle ↦ (z : ℂ).im) hij
    rw [Circle.coe_inv_eq_conj, Complex.conj_im] at him
    change -Real.sqrt (1 - x i₂ ^ 2) = Real.sqrt (1 - x j₁ ^ 2) at him
    have hpos1 : 0 < Real.sqrt (1 - x i₂ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [(hx i₂).1, (hx i₂).2])
    have hpos2 : 0 < Real.sqrt (1 - x j₁ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [(hx j₁).1, (hx j₁).2])
    linarith
  · rw [pairedCircleNodes_right, pairedCircleNodes_right] at hij
    have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) (inv_injective hij)
    change x i₂ = x j₂ at hre
    rw [hx_inj hre]

/-- Factorization of `nodalPoly (pairedCircleNodes x hx)` into conjugate root pairs. -/
theorem nodalPoly_pairedCircleNodes {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) :
    nodalPoly (pairedCircleNodes x hx) =
      ∏ j : Fin n,
        (X - C (upperCircleLift (x j) ⟨(hx j).1.le, (hx j).2.le⟩ : ℂ)) *
          (X - C (starRingEnd ℂ (upperCircleLift (x j) ⟨(hx j).1.le, (hx j).2.le⟩ : ℂ))) := by
  rw [nodalPoly_def, Fin.prod_univ_add, Finset.prod_mul_distrib]
  dsimp only [pairedCircleNodes]
  simp only [Fin.addCases_left, Fin.addCases_right, Circle.coe_inv_eq_conj]

/-- **Theorem 4**: let `f` be continuous on `[-1, 1]` with modulus of continuity
`λ(f, δ) = o(δ^{1/2})`, and let `x_nodes n : Fin n → ℝ` be nodal systems in `(-1, 1)` whose
lifted symmetric circle nodal polynomials `W_{2n}(z) = ∏_{j=1}^n (z - z_j)(z - \bar{z_j})` satisfy
`B ≤ ‖W_{2n}'(z)‖ / (2n)` and
`‖W_{2n}(z)‖^2 ∑_{j=1}^n (|z - z_j|⁻² + |z - \bar{z_j}|⁻²) ≤ L (2n)^2`.
Then the Lagrange interpolation polynomials `l_{n-1}(f, x)` converge uniformly to `f(x)` on
`[-1, 1]`. -/
theorem theorem_4_interval_lagrange_convergence
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_mod : IsLittleOHalf (intervalModulus (fun x : ℝ ↦ (f x : ℂ))))
    (x_nodes : ∀ n : ℕ, Fin n → ℝ)
    (hx_inj : ∀ n : ℕ, 1 ≤ n → Function.Injective (x_nodes n))
    (hx_mem : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n, x_nodes n j ∈ Set.Ioo (-1 : ℝ) 1)
    {B L : ℝ} {N : ℕ} (hB : 0 < B) (hL : 0 < L) (hN : 1 ≤ N)
    (hW_bounds : ∀ {n : ℕ} (hn : N ≤ n) (z : Circle),
      let W : ℂ[X] := ∏ j : Fin n,
        (X - C (upperCircleLift (x_nodes n j)
          ⟨(hx_mem n (hN.trans hn) j).1.le, (hx_mem n (hN.trans hn) j).2.le⟩ : ℂ)) *
        (X - C (starRingEnd ℂ (upperCircleLift (x_nodes n j)
          ⟨(hx_mem n (hN.trans hn) j).1.le, (hx_mem n (hN.trans hn) j).2.le⟩ : ℂ)))
      B ≤ ‖W.derivative.eval (z : ℂ)‖ / (2 * (n : ℝ)) ∧
      ‖W.eval (z : ℂ)‖ ^ 2 * ∑ j : Fin n,
        (1 / ‖(z : ℂ) - (upperCircleLift (x_nodes n j)
            ⟨(hx_mem n (hN.trans hn) j).1.le, (hx_mem n (hN.trans hn) j).2.le⟩ : ℂ)‖ ^ 2 +
          1 / ‖(z : ℂ) - starRingEnd ℂ (upperCircleLift (x_nodes n j)
            ⟨(hx_mem n (hN.trans hn) j).1.le, (hx_mem n (hN.trans hn) j).2.le⟩ : ℂ)‖ ^ 2) ≤
        L * (2 * (n : ℝ)) ^ 2) :
    Tendsto (fun n : ℕ ↦
      sSup ((fun x : ℝ ↦
        |(polyLagrangeInterp (x_nodes n) (fun j ↦ f (x_nodes n j))).eval x - f x|) ''
        Set.Icc (-1 : ℝ) 1))
      atTop (nhds 0) := by
  let F : Circle → ℂ := fun z ↦ (f (z : ℂ).re : ℂ)
  have hre_mem : ∀ z : Circle, (z : ℂ).re ∈ Set.Icc (-1 : ℝ) 1 := by
    intro z
    have h1 := Complex.abs_re_le_norm (z : ℂ)
    rw [Circle.norm_coe, abs_le] at h1
    exact h1
  have hF_cont : Continuous F :=
    Complex.continuous_ofReal.comp
      (hf_cont.comp_continuous (Complex.continuous_re.comp continuous_subtype_val) hre_mem)
  have hF_mod_le : ∀ {δ : ℝ}, 0 < δ →
      circleModulus F δ ≤ intervalModulus (fun x : ℝ ↦ (f x : ℂ)) δ := by
    intro δ hδ
    rw [circleModulus_def, intervalModulus_def]
    refine csSup_le ?_ ?_
    · refine ⟨‖F 1 - F 1‖, 1, 1, ?_, rfl⟩
      simpa using hδ
    · rintro _ ⟨z₁, z₂, hdist, rfl⟩
      have hre_dist : dist (z₁ : ℂ).re (z₂ : ℂ).re < δ := by
        rw [Real.dist_eq]
        exact (Complex.abs_re_le_norm ((z₁ : ℂ) - (z₂ : ℂ))).trans_lt hdist
      refine le_csSup ?_ ⟨(z₁ : ℂ).re, hre_mem z₁, (z₂ : ℂ).re, hre_mem z₂, hre_dist, rfl⟩
      have hcont_diff : ContinuousOn (fun p : ℝ × ℝ ↦ ‖(f p.1 : ℂ) - (f p.2 : ℂ)‖)
          (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
        (((Complex.continuous_ofReal.comp_continuousOn hf_cont).comp
            (continuous_fst (X := ℝ) (Y := ℝ)).continuousOn
            (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ↦ hp.1)).sub
          ((Complex.continuous_ofReal.comp_continuousOn hf_cont).comp
            (continuous_snd (X := ℝ) (Y := ℝ)).continuousOn
            (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ↦ hp.2))).norm
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_diff
      refine ⟨M, ?_⟩
      rintro _ ⟨x₁, hx₁, x₂, hx₂, _, rfl⟩
      have hb := hM (x₁, x₂) ⟨hx₁, hx₂⟩
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at hb
  have hcircleMod_nonneg : ∀ δ : ℝ, 0 ≤ circleModulus F δ := by
    intro δ
    by_cases hδ : 0 < δ
    · obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.norm.continuousOn
      refine le_csSup ?_ ⟨1, 1, by simpa using hδ, by simp⟩
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨z₁, z₂, _, rfl⟩
      have h1 := hM z₁ trivial
      have h2 := hM z₂ trivial
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1 h2
      calc ‖F z₁ - F z₂‖ ≤ ‖F z₁‖ + ‖F z₂‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add h1 h2
        _ = 2 * M := by ring
    · have hempty :
          { r : ℝ | ∃ z₁ z₂ : Circle, ‖(z₁ : ℂ) - (z₂ : ℂ)‖ < δ ∧ r = ‖F z₁ - F z₂‖ } = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro z₁ z₂ hlt _; linarith [norm_nonneg ((z₁ : ℂ) - (z₂ : ℂ))]
      rw [circleModulus_def, hempty, Real.sSup_empty]
  have hF_mod : IsLittleOHalf (circleModulus F) := by
    rw [IsLittleOHalf_iff, Asymptotics.isLittleO_iff] at hf_mod ⊢
    intro c hc
    filter_upwards [hf_mod hc, self_mem_nhdsWithin] with δ hδ hδ_pos
    have hmod_le := hF_mod_le (Set.mem_Ioi.mp hδ_pos)
    rw [Real.norm_of_nonneg ((hcircleMod_nonneg δ).trans hmod_le)] at hδ
    rw [Real.norm_of_nonneg (hcircleMod_nonneg δ)]
    exact hmod_le.trans hδ
  let z_sys : ∀ m : ℕ, Fin m → Circle := fun m ↦
    if hm : 2 ≤ m ∧ m % 2 = 0 then
      fun idx ↦
        pairedCircleNodes (x_nodes (m / 2)) (hx_mem (m / 2) (by omega))
          (Fin.cast (by omega) idx)
    else
      rotatedRootsOfUnity 1 m
  have hz_sys_even : ∀ {n : ℕ} (hn : 1 ≤ n),
      z_sys (n + n) = pairedCircleNodes (x_nodes n) (hx_mem n hn) := by
    intro n hn
    have hcond : 2 ≤ n + n ∧ (n + n) % 2 = 0 := ⟨by omega, by omega⟩
    dsimp only [z_sys]
    rw [dite_eq_left hcond]
    have h1 : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkeq : k = n),
        (fun idx : Fin (n + n) ↦ pairedCircleNodes (x_nodes k) (hx_mem k hk1)
          (Fin.cast (by omega) idx)) =
        pairedCircleNodes (x_nodes n) (hx_mem n hn) := by
      rintro k hk1 rfl
      ext idx
      rfl
    exact h1 ((n + n) / 2) (by omega) (by omega)
  have hadm : ∃ B' L', IsAdmissibleCircleNodes z_sys B' L' := by
    obtain ⟨hB₀, hL₀, N₀, hb₀⟩ :=
      isAdmissibleCircleNodes_rotatedRootsOfUnity (fun _ ↦ 1)
    refine ⟨min B 1, max L 1, lt_min hB zero_lt_one,
      lt_of_lt_of_le hL (le_max_left L 1), max (N + N) (max N₀ 2), fun m hm z ↦ ?_⟩
    by_cases hcond : 2 ≤ m ∧ m % 2 = 0
    · have hmk : m = m / 2 + m / 2 := by omega
      have hk1 : 1 ≤ m / 2 := by omega
      have hk_N : N ≤ m / 2 := by
        have h1 : N + N ≤ m := (le_max_left _ _).trans hm
        omega
      have heq_nod : nodalPoly (z_sys m) =
          nodalPoly (pairedCircleNodes (x_nodes (m / 2)) (hx_mem (m / 2) hk1)) := by
        dsimp only [z_sys]
        rw [dite_eq_left hcond, nodalPoly_def, nodalPoly_def]
        refine Finset.prod_bij (fun idx _ ↦ Fin.cast hmk idx) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.cast_injective hmk h)
          (fun idx' _ ↦ ⟨Fin.cast hmk.symm idx', Finset.mem_univ _, by simp⟩)
          (fun _ _ ↦ rfl)
      rw [heq_nod, nodalPoly_pairedCircleNodes]
      obtain ⟨hb1, hb2⟩ := hW_bounds hk_N z
      have hk_pos : (0 : ℝ) < ((m / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hk1
      have hm_eq_2k : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by
        have h2 : m = 2 * (m / 2) := by omega
        exact_mod_cast h2
      refine ⟨(min_le_left B 1).trans ?_, ?_⟩
      · rwa [hm_eq_2k]
      · have hsum_eq : ∑ j : Fin m, 1 / ‖(z : ℂ) - (z_sys m j : ℂ)‖ ^ 2 =
            ∑ j : Fin (m / 2),
              (1 / ‖(z : ℂ) - (upperCircleLift (x_nodes (m / 2) j)
                  ⟨(hx_mem (m / 2) hk1 j).1.le, (hx_mem (m / 2) hk1 j).2.le⟩ : ℂ)‖ ^ 2 +
                1 / ‖(z : ℂ) - starRingEnd ℂ (upperCircleLift (x_nodes (m / 2) j)
                  ⟨(hx_mem (m / 2) hk1 j).1.le, (hx_mem (m / 2) hk1 j).2.le⟩ : ℂ)‖ ^ 2) := by
          have h1 : ∑ j : Fin m, 1 / ‖(z : ℂ) - (z_sys m j : ℂ)‖ ^ 2 =
              ∑ j : Fin (m / 2 + m / 2),
                1 / ‖(z : ℂ) - (pairedCircleNodes (x_nodes (m / 2)) (hx_mem (m / 2) hk1) j :
                  ℂ)‖ ^ 2 := by
            refine Finset.sum_bij (fun idx _ ↦ Fin.cast hmk idx) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.cast_injective hmk h)
              (fun idx' _ ↦ ⟨Fin.cast hmk.symm idx', Finset.mem_univ _, by simp⟩) fun idx _ ↦ ?_
            dsimp only [z_sys]
            rw [dite_eq_left hcond]
          rw [h1, Fin.sum_univ_add, ← Finset.sum_add_distrib]
          dsimp only [pairedCircleNodes]
          simp only [Fin.addCases_left, Fin.addCases_right, Circle.coe_inv_eq_conj]
        rw [hsum_eq, hm_eq_2k]
        have hdiv : ‖(∏ j : Fin (m / 2),
            (X - C (upperCircleLift (x_nodes (m / 2) j)
              ⟨(hx_mem (m / 2) hk1 j).1.le, (hx_mem (m / 2) hk1 j).2.le⟩ : ℂ)) *
            (X - C (starRingEnd ℂ (upperCircleLift (x_nodes (m / 2) j)
              ⟨(hx_mem (m / 2) hk1 j).1.le, (hx_mem (m / 2) hk1 j).2.le⟩ : ℂ)))).eval
              (z : ℂ)‖ ^ 2 / (2 * ((m / 2 : ℕ) : ℝ)) ^ 2 *
            ∑ j : Fin (m / 2),
              (1 / ‖(z : ℂ) - (upperCircleLift (x_nodes (m / 2) j)
                  ⟨(hx_mem (m / 2) hk1 j).1.le, (hx_mem (m / 2) hk1 j).2.le⟩ : ℂ)‖ ^ 2 +
                1 / ‖(z : ℂ) - starRingEnd ℂ (upperCircleLift (x_nodes (m / 2) j)
                  ⟨(hx_mem (m / 2) hk1 j).1.le, (hx_mem (m / 2) hk1 j).2.le⟩ : ℂ)‖ ^ 2) ≤ L := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact hb2
        exact hdiv.trans (le_max_left L 1)
    · dsimp only [z_sys]
      rw [dite_eq_right hcond]
      have hm' : N₀ ≤ m := (le_max_left N₀ 2).trans ((le_max_right _ _).trans hm)
      obtain ⟨hb1, hb2⟩ := hb₀ m hm' z
      exact ⟨(min_le_right B 1).trans hb1, hb2.trans (le_max_right L 1)⟩
  obtain ⟨B', L', hadm'⟩ := hadm
  let p : ℕ → ℕ := fun m ↦ m / 2
  let q : ℕ → ℕ := fun m ↦ m - 1 - m / 2
  have hpq : ∀ m ≥ 2, p m + q m = m - 1 := fun m hm ↦ by dsimp [p, q]; omega
  have hpr : Tendsto (fun m : ℕ ↦ (p m : ℝ) / ((m : ℝ) - 1)) atTop (nhds (1 / 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 2 (Nat.ceil (1 / ε) + 2), fun m hm ↦ ?_⟩
    have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    rw [Real.dist_eq, abs_lt]
    have hp_bounds : (m : ℝ) - 1 ≤ 2 * (p m : ℝ) ∧ 2 * (p m : ℝ) ≤ (m : ℝ) := by
      dsimp [p]
      have h1 : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
      have h2 : m ≤ 2 * (m / 2) + 1 := by omega
      constructor
      · have hle : m - 1 ≤ 2 * (m / 2) := by omega
        have hcast : ((m - 1 : ℕ) : ℝ) ≤ ((2 * (m / 2) : ℕ) : ℝ) := by exact_mod_cast hle
        rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast
        push_cast at hcast; exact hcast
      · exact_mod_cast h1
    have h1_lt : 1 / ε < (m : ℝ) - 1 := by
      have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (1 / ε) + 2 ≤ m := (le_max_right _ _).trans hm
      have hcast : (Nat.ceil (1 / ε) : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hle
      linarith
    have h1_mul : 1 < ε * ((m : ℝ) - 1) := by linarith [(div_lt_iff₀ hε).mp h1_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hm1_pos]
      nlinarith [hp_bounds.1]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hm1_pos]
      nlinarith [hp_bounds.2]
  have hconv_circle := theorem_2_laurent_lagrange_convergence ⟨F, hF_cont⟩ hF_mod p q hpq
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hpr z_sys hadm'
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hconv_circle (ε / 2) (half_pos hε)
  refine ⟨max 1 N₁, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₁).trans hn
  have h2n_ge : N₁ ≤ n + n := by
    have : n ≤ n + n := Nat.le_add_right n n
    exact ((le_max_right 1 N₁).trans hn).trans this
  have hcirc := hN₁ (n + n) h2n_ge
  rw [Real.dist_eq, abs_lt]
  have hp2n : p (n + n) = n := by dsimp [p]; omega
  let Ln : LaurentPolynomial ℂ :=
    laurentLagrangeInterp n (pairedCircleNodes (x_nodes n) (hx_mem n hn1))
      (fun k ↦ F (pairedCircleNodes (x_nodes n) (hx_mem n hn1) k))
  let ln : ℝ[X] := polyLagrangeInterp (x_nodes n) (fun j ↦ f (x_nodes n j))
  have hval_eq : (fun k ↦ F (pairedCircleNodes (x_nodes n) (hx_mem n hn1) k)) =
      (fun k ↦ evalCircle (realPolyToSymmLaurent ln)
        (pairedCircleNodes (x_nodes n) (hx_mem n hn1) k)) := by
    ext k
    rw [evalCircle_realPolyToSymmLaurent]
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
    · dsimp only [F]
      rw [pairedCircleNodes_left]
      change (f (x_nodes n j) : ℂ) =
        ((Polynomial.eval (x_nodes n j)
          (polyLagrangeInterp (x_nodes n) (fun j ↦ f (x_nodes n j))) : ℝ) : ℂ)
      rw [eval_polyLagrangeInterp_node (hx_inj n hn1)]
    · dsimp only [F]
      rw [pairedCircleNodes_right, Circle.coe_inv_eq_conj, Complex.conj_re]
      change (f (x_nodes n j) : ℂ) =
        ((Polynomial.eval (x_nodes n j)
          (polyLagrangeInterp (x_nodes n) (fun j ↦ f (x_nodes n j))) : ℝ) : ℂ)
      rw [eval_polyLagrangeInterp_node (hx_inj n hn1)]
  have hLn_eq : Ln = realPolyToSymmLaurent ln := by
    dsimp only [Ln]
    rw [hval_eq]
    exact laurentLagrangeInterp_eq_of_mem_laurentSpan (by omega) (by omega)
      (pairedCircleNodes_injective (hx_inj n hn1) (hx_mem n hn1))
      (realPolyToSymmLaurent_mem_laurentSpan (degree_polyLagrangeInterp_lt hn1 (hx_inj n hn1) _))
  have hsup_le : sSup ((fun x : ℝ ↦ |ln.eval x - f x|) '' Set.Icc (-1 : ℝ) 1) ≤ ε / 2 := by
    refine csSup_le ?_ ?_
    · exact ⟨|ln.eval 0 - f 0|, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      let z : Circle := upperCircleLift x hx
      have heq_val : |ln.eval x - f x| = ‖evalCircle Ln z - F z‖ := by
        rw [hLn_eq, evalCircle_realPolyToSymmLaurent]
        dsimp only [F, z]
        rw [re_upperCircleLift, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      dsimp only
      rw [heq_val]
      have hz_bound : ‖evalCircle Ln z - F z‖ < ε / 2 := by
        have h1 := hcirc z
        rw [hz_sys_even hn1, hp2n] at h1
        exact h1
      exact hz_bound.le
  have hsup_nonneg : 0 ≤ sSup ((fun x : ℝ ↦ |ln.eval x - f x|) '' Set.Icc (-1 : ℝ) 1) :=
    le_csSup_of_le (by
      obtain ⟨Mf, hMf⟩ :=
        (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn hf_cont.norm
      refine ⟨(∑ i ∈ ln.support, |ln.coeff i|) + Mf, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hx_abs : |x| ≤ 1 := abs_le.mpr hx
      have hln_le : |ln.eval x| ≤ ∑ i ∈ ln.support, |ln.coeff i| := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul, abs_pow]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx_abs)
      have hf_le : |f x| ≤ Mf := by
        have hb := hMf x hx
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at hb
        exact hb
      calc |ln.eval x - f x| ≤ |ln.eval x| + |f x| := abs_sub _ _
        _ ≤ (∑ i ∈ ln.support, |ln.coeff i|) + Mf := add_le_add hln_le hf_le)
      ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩ (abs_nonneg _)
  constructor <;> linarith

end Papers.arxiv_1705_06802
