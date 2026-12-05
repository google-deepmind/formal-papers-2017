module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Haradhan Kundu, Musavvir
   Ali, Zafar Ahsan, "Curvature properties of a special type of pure radiation metrics",
   arXiv:1703.10734 (v1), https://arxiv.org/abs/1703.10734. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1703_10734.CoordinateBasis

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Partial Derivative Calculus, Inverse Metric, and Christoffel Symbols of `gprmMetric`

Provides a reusable coordinate partial-derivative calculus on `Coord4` / `halfSpace4`, closed-form
inverse metric entries `g^{ij}`, first coordinate partial derivatives `∂_k g_{ij}`
(`gprmBilinDeriv`), complete Christoffel symbols `Γ^k_{ij}` (`gprmChristoffelEntry`), and
covariant derivatives of the null coframe 1-form `du = coordOneForm4 0` and null vector field
`∂_r = coordField4 1` for the pure radiation type metric `gprmMetric`.

## Main declarations

* `Papers.«arxiv-1703.10734».partialDeriv_eq_fderiv`,
  `Papers.«arxiv-1703.10734».partialDeriv_pd`,
  `Papers.«arxiv-1703.10734».partialDeriv_proj`,
  `Papers.«arxiv-1703.10734».partialDeriv_monomial`,
  `Papers.«arxiv-1703.10734».partialDeriv_congr_on`
* `Papers.«arxiv-1703.10734».gprmMetric_eq_nondegenerateMetric`,
  `Papers.«arxiv-1703.10734».gprmInv_eq`,
  `Papers.«arxiv-1703.10734».gprmBilinDeriv`, `Papers.«arxiv-1703.10734».partialDeriv_gprmBilin`
* `Papers.«arxiv-1703.10734».gprmChristoffelEntry`,
  `Papers.«arxiv-1703.10734».gprmChristoffelCoeff_eq_entry`,
  `Papers.«arxiv-1703.10734».leviCivita_gprm_coordField4`
* `Papers.«arxiv-1703.10734».covDeriv01_gprm_du`,
  `Papers.«arxiv-1703.10734».covDeriv_gprm_coordField4_one`,
  `Papers.«arxiv-1703.10734».covDeriv_gprm_coordField4_one_eq_zero`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`):
* Section 4 (`\label{gen}`, lines 411–422, 495–496): inverse metric, Christoffel symbols, and `∇ e₁`
  for the pure radiation type metric `\eqref{gprm}`.

## Formalization Notes

In line 496 of `main.tex`, the nonzero components of `∇ e₁` are printed in shorthand as
`∇₁ e₁ = a r / x²` and `∇₃ e₁ = b / (2 x)`; as a `(0, 2)` tensor, the exact nonzero coordinate
components are `(∇₀ e₁)₀ = a r / x²` and `(∇₀ e₁)₂ = (∇₂ e₁)₀ = b / (2 x)`
(`covDeriv01_gprm_du`). All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

/-! ### 1. Coordinate Partial Derivative Calculus on `Coord4` and `halfSpace4` -/

section PartialDerivCalculus

/-- Coordinate partial derivative `partialDeriv k φ z` evaluated via `fderiv ℝ φ z (coordVec k)`. -/
theorem partialDeriv_eq_fderiv {φ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (k : Fin 4) :
    partialDeriv k φ z = fderiv ℝ φ z (coordVec k) := by
  rw [fderiv_eq_sum_partialDeriv hφ (coordVec k)]; simp [coordVec_apply]

/-- Appending index `j` to `pd is φ` equals taking `partialDeriv j` of `pd is φ`. -/
theorem partialDeriv_pd (is : List (Fin 4)) (j : Fin 4) (φ : Coord4 → ℝ) (z : Coord4) :
    partialDeriv j (pd is φ) z = pd (is ++ [j]) φ z := by
  rw [pd_append]; simp

private theorem diff_add {φ ψ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) :
    DifferentiableAt ℝ (fun y ↦ φ y + ψ y) z := hφ.add hψ

private theorem diff_sub {φ ψ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) :
    DifferentiableAt ℝ (fun y ↦ φ y - ψ y) z := hφ.sub hψ

private theorem diff_neg {φ : Coord4 → ℝ} {z : Coord4} (hφ : DifferentiableAt ℝ φ z) :
    DifferentiableAt ℝ (fun y ↦ -φ y) z := hφ.neg

private theorem diff_mul {φ ψ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) :
    DifferentiableAt ℝ (fun y ↦ φ y * ψ y) z := hφ.mul hψ

private theorem diff_pow {φ : Coord4 → ℝ} {z : Coord4} (hφ : DifferentiableAt ℝ φ z) (n : ℕ) :
    DifferentiableAt ℝ (fun y ↦ φ y ^ n) z := hφ.pow n

/-- Coordinate projection `y ↦ y j` on `Coord4` is differentiable everywhere. -/
theorem differentiableAt_proj (j : Fin 4) (z : Coord4) :
    DifferentiableAt ℝ (fun y : Coord4 ↦ y j) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) j).differentiableAt

/-- Quotient of differentiable functions on `Coord4` is differentiable at nonvanishing points. -/
theorem differentiableAt_div {φ ψ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) (hψ0 : ψ z ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ φ y / ψ y) z := by
  have h : (fun y ↦ φ y / ψ y) = fun y ↦ φ y * (ψ y)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
  rw [h]; exact diff_mul hφ (hψ.inv hψ0)

/-- Power of coordinate projection `y ↦ y j ^ n` on `Coord4` is differentiable everywhere. -/
theorem differentiableAt_pow_proj (j : Fin 4) (n : ℕ) (z : Coord4) :
    DifferentiableAt ℝ (fun y : Coord4 ↦ y j ^ n) z :=
  diff_pow (differentiableAt_proj j z) n

/-- Coordinate monomial `y ↦ c * y 1 ^ a / y 2 ^ b` is differentiable on `halfSpace4`. -/
theorem differentiableAt_monomial (c : ℝ) (a b : ℕ) {z : Coord4} (hz : z ∈ halfSpace4) :
    DifferentiableAt ℝ (fun y : Coord4 ↦ c * y 1 ^ a / y 2 ^ b) z :=
  differentiableAt_div ((differentiableAt_pow_proj 1 a z).const_mul c)
    (differentiableAt_pow_proj 2 b z) (pow_ne_zero b (ne_of_gt (mem_halfSpace4_iff.mp hz)))

/-- Coordinate partial derivative of a constant function vanishes. -/
theorem partialDeriv_const (k : Fin 4) (c : ℝ) (z : Coord4) :
    partialDeriv k (fun _ : Coord4 ↦ c) z = 0 := by
  rw [partialDeriv_eq_fderiv (differentiableAt_const c) k]; simp

/-- Coordinate partial derivative of coordinate projection `y ↦ y j`. -/
theorem partialDeriv_proj (k j : Fin 4) (z : Coord4) :
    partialDeriv k (fun y : Coord4 ↦ y j) z = if k = j then 1 else 0 := by
  have h : HasFDerivAt (fun y : Coord4 ↦ y j)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) j) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) j).hasFDerivAt
  rw [partialDeriv_eq_fderiv (differentiableAt_proj j z) k, h.fderiv]
  simp [coordVec_apply, eq_comm]

/-- Linearity of `partialDeriv` over addition. -/
theorem partialDeriv_add {φ ψ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) (k : Fin 4) :
    partialDeriv k (fun y ↦ φ y + ψ y) z = partialDeriv k φ z + partialDeriv k ψ z := by
  rw [partialDeriv_eq_fderiv (diff_add hφ hψ) k, partialDeriv_eq_fderiv hφ k,
    partialDeriv_eq_fderiv hψ k]
  change fderiv ℝ (φ + ψ) z (coordVec k) = _
  rw [(hφ.hasFDerivAt.add hψ.hasFDerivAt).fderiv]; simp

/-- Linearity of `partialDeriv` over subtraction. -/
theorem partialDeriv_sub {φ ψ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) (k : Fin 4) :
    partialDeriv k (fun y ↦ φ y - ψ y) z = partialDeriv k φ z - partialDeriv k ψ z := by
  rw [partialDeriv_eq_fderiv (diff_sub hφ hψ) k, partialDeriv_eq_fderiv hφ k,
    partialDeriv_eq_fderiv hψ k]
  change fderiv ℝ (φ - ψ) z (coordVec k) = _
  rw [(hφ.hasFDerivAt.sub hψ.hasFDerivAt).fderiv]; simp

/-- Linearity of `partialDeriv` over negation. -/
theorem partialDeriv_neg {φ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (k : Fin 4) :
    partialDeriv k (fun y ↦ -φ y) z = -partialDeriv k φ z := by
  rw [partialDeriv_eq_fderiv (diff_neg hφ) k, partialDeriv_eq_fderiv hφ k]
  change fderiv ℝ (-φ) z (coordVec k) = _
  rw [hφ.hasFDerivAt.neg.fderiv]; simp

/-- Scalar multiplication rule for `partialDeriv`. -/
theorem partialDeriv_const_mul {φ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (c : ℝ) (k : Fin 4) :
    partialDeriv k (fun y ↦ c * φ y) z = c * partialDeriv k φ z := by
  rw [partialDeriv_eq_fderiv (hφ.const_mul c) k, partialDeriv_eq_fderiv hφ k,
    (hφ.hasFDerivAt.const_mul c).fderiv]; simp

/-- Product rule for `partialDeriv`. -/
theorem partialDeriv_mul {φ ψ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) (k : Fin 4) :
    partialDeriv k (fun y ↦ φ y * ψ y) z =
      partialDeriv k φ z * ψ z + φ z * partialDeriv k ψ z := by
  rw [partialDeriv_eq_fderiv (diff_mul hφ hψ) k, partialDeriv_eq_fderiv hφ k,
    partialDeriv_eq_fderiv hψ k]
  change fderiv ℝ (φ * ψ) z (coordVec k) = _
  rw [(hφ.hasFDerivAt.mul hψ.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- Power rule for `partialDeriv`. -/
theorem partialDeriv_pow {φ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (n : ℕ) (k : Fin 4) :
    partialDeriv k (fun y ↦ φ y ^ n) z = n * φ z ^ (n - 1) * partialDeriv k φ z := by
  have h := (hasDerivAt_pow n (φ z)).comp_hasFDerivAt z hφ.hasFDerivAt
  have hfd : fderiv ℝ (fun y ↦ φ y ^ n) z = (↑n * φ z ^ (n - 1)) • fderiv ℝ φ z := h.fderiv
  rw [partialDeriv_eq_fderiv (diff_pow hφ n) k, partialDeriv_eq_fderiv hφ k, hfd]
  simp [mul_assoc]

/-- Square rule for `partialDeriv`. -/
theorem partialDeriv_pow_two {φ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (k : Fin 4) :
    partialDeriv k (fun y ↦ φ y ^ 2) z = 2 * φ z * partialDeriv k φ z := by
  have h : (fun y ↦ φ y ^ 2) = fun y ↦ φ y * φ y := funext fun y ↦ sq (φ y)
  rw [h, partialDeriv_mul hφ hφ k]; ring

/-- Cube rule for `partialDeriv`. -/
theorem partialDeriv_pow_three {φ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (k : Fin 4) :
    partialDeriv k (fun y ↦ φ y ^ 3) z = 3 * φ z ^ 2 * partialDeriv k φ z := by
  have h : (fun y ↦ φ y ^ 3) = fun y ↦ (fun t ↦ φ t ^ 2) y * φ y :=
    funext fun y ↦ pow_succ (φ y) 2
  rw [h, partialDeriv_mul (diff_pow hφ 2) hφ k, partialDeriv_pow_two hφ k]; ring

/-- Congruence of `partialDeriv` on the open domain `halfSpace4`. -/
theorem partialDeriv_congr_on {φ ψ : Coord4 → ℝ} {z : Coord4} (hz : z ∈ halfSpace4)
    (hφ : DifferentiableAt ℝ φ z) (heq : ∀ y ∈ halfSpace4, φ y = ψ y) (k : Fin 4) :
    partialDeriv k φ z = partialDeriv k ψ z := by
  have hev : φ =ᶠ[𝓝 z] ψ := Filter.eventually_of_mem (halfSpace4.isOpen.mem_nhds hz) heq
  rw [partialDeriv_eq_fderiv hφ k, partialDeriv_eq_fderiv (hev.differentiableAt_iff.mp hφ) k,
    hev.fderiv_eq]

/-- Quotient rule for `partialDeriv`. -/
theorem partialDeriv_div {φ ψ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) (hψ0 : ψ z ≠ 0) (k : Fin 4) :
    partialDeriv k (fun y ↦ φ y / ψ y) z =
      (partialDeriv k φ z * ψ z - φ z * partialDeriv k ψ z) / ψ z ^ 2 := by
  have hdiv : DifferentiableAt ℝ (fun y ↦ φ y / ψ y) z := differentiableAt_div hφ hψ hψ0
  have hev : (fun y ↦ (φ y / ψ y) * ψ y) =ᶠ[𝓝 z] φ :=
    (hψ.continuousAt.eventually_ne hψ0).mono fun y hy ↦ div_mul_cancel₀ (φ y) hy
  have hmul : partialDeriv k (fun y ↦ (φ y / ψ y) * ψ y) z = partialDeriv k φ z := by
    rw [partialDeriv_eq_fderiv (diff_mul hdiv hψ) k, partialDeriv_eq_fderiv hφ k, hev.fderiv_eq]
  rw [partialDeriv_mul hdiv hψ k] at hmul
  have hsol : partialDeriv k (fun y ↦ φ y / ψ y) z * ψ z =
      partialDeriv k φ z - (φ z / ψ z) * partialDeriv k ψ z := by linarith
  calc partialDeriv k (fun y ↦ φ y / ψ y) z
      = (partialDeriv k (fun y ↦ φ y / ψ y) z * ψ z) / ψ z := (mul_div_cancel_right₀ _ hψ0).symm
    _ = (partialDeriv k φ z - (φ z / ψ z) * partialDeriv k ψ z) / ψ z := by rw [hsol]
    _ = (partialDeriv k φ z * ψ z - φ z * partialDeriv k ψ z) / ψ z ^ 2 := by field_simp [hψ0]

/-- Reciprocal rule for `partialDeriv`. -/
theorem partialDeriv_inv {ψ : Coord4 → ℝ} {z : Coord4}
    (hψ : DifferentiableAt ℝ ψ z) (hψ0 : ψ z ≠ 0) (k : Fin 4) :
    partialDeriv k (fun y ↦ (ψ y)⁻¹) z = -partialDeriv k ψ z / ψ z ^ 2 := by
  have h : (fun y ↦ (ψ y)⁻¹) = fun y ↦ 1 / ψ y := funext fun y ↦ inv_eq_one_div _
  rw [h, partialDeriv_div (differentiableAt_const 1) hψ hψ0 k, partialDeriv_const]
  ring

/-- Coordinate partial derivative of a rational monomial `y ↦ c * y 1 ^ a / y 2 ^ b`. -/
theorem partialDeriv_monomial (c : ℝ) (a b : ℕ) {z : Coord4} (hz : z ∈ halfSpace4)
    (i : Fin 4) :
    partialDeriv i (fun y : Coord4 ↦ c * y 1 ^ a / y 2 ^ b) z =
      if i = 1 then c * a * z 1 ^ (a - 1) / z 2 ^ b
      else if i = 2 then -(c * b * z 1 ^ a / z 2 ^ (b + 1)) else 0 := by
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  have hxb : z 2 ^ b ≠ 0 := pow_ne_zero b hx0
  have ha := differentiableAt_pow_proj 1 a z
  have hb := differentiableAt_pow_proj 2 b z
  rw [partialDeriv_div (ha.const_mul c) hb hxb i, partialDeriv_const_mul ha c i,
    partialDeriv_pow (differentiableAt_proj 1 z) a i,
    partialDeriv_pow (differentiableAt_proj 2 z) b i,
    partialDeriv_proj i 1 z, partialDeriv_proj i 2 z]
  fin_cases i
  · simp
  · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero]
    field_simp [hx0]
  · cases b with
    | zero => simp
    | succ b =>
      simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, mul_one, zero_sub,
        Nat.add_sub_cancel, pow_succ]
      field_simp [hx0]
  · simp

private theorem pd_nil_eq (φ : Coord4 → ℝ) : pd [] φ = φ := funext (pd_nil φ)
private theorem pd_one_eq (i : Fin 4) (φ : Coord4 → ℝ) : pd [i] φ = partialDeriv i φ :=
  funext fun z ↦ by rw [pd_cons, pd_nil]

/-- Differentiability of `P.w` on `halfSpace4`. -/
theorem differentiableAt_w (P : PrmBaseFun) {z : Coord4} (hz : z ∈ halfSpace4) :
    DifferentiableAt ℝ P.w z := pd_nil_eq P.w ▸ P.differentiableAt_pd_w [] hz

/-- Differentiability of `P.f` on `halfSpace4`. -/
theorem differentiableAt_f (P : PrmBaseFun) {z : Coord4} (hz : z ∈ halfSpace4) :
    DifferentiableAt ℝ P.f z := pd_nil_eq P.f ▸ P.differentiableAt_pd_f [] hz

/-- Differentiability of first partial derivatives `partialDeriv i P.w` on `halfSpace4`. -/
theorem differentiableAt_dw (P : PrmBaseFun) (i : Fin 4) {z : Coord4} (hz : z ∈ halfSpace4) :
    DifferentiableAt ℝ (partialDeriv i P.w) z :=
  pd_one_eq i P.w ▸ P.differentiableAt_pd_w [i] hz

/-- Differentiability of first partial derivatives `partialDeriv i P.f` on `halfSpace4`. -/
theorem differentiableAt_df (P : PrmBaseFun) (i : Fin 4) {z : Coord4} (hz : z ∈ halfSpace4) :
    DifferentiableAt ℝ (partialDeriv i P.f) z :=
  pd_one_eq i P.f ▸ P.differentiableAt_pd_f [i] hz

/-- `∂_r P.w = 0`. -/
theorem partialDeriv_w_1 (P : PrmBaseFun) (z : Coord4) : partialDeriv 1 P.w z = 0 :=
  pd_nil_eq P.w ▸ P.pd_w_r [] z

/-- `∂_u P.f = 0`. -/
theorem partialDeriv_f_0 (P : PrmBaseFun) (z : Coord4) : partialDeriv 0 P.f z = 0 :=
  pd_nil_eq P.f ▸ P.pd_f_u [] z

/-- `∂_r P.f = 0`. -/
theorem partialDeriv_f_1 (P : PrmBaseFun) (z : Coord4) : partialDeriv 1 P.f z = 0 :=
  pd_nil_eq P.f ▸ P.pd_f_r [] z

/-- `∂_r ∂_i P.w = 0`. -/
theorem partialDeriv_dw_1 (P : PrmBaseFun) (i : Fin 4) (z : Coord4) :
    partialDeriv 1 (partialDeriv i P.w) z = 0 := pd_one_eq i P.w ▸ P.pd_w_r [i] z

/-- `∂_u ∂_i P.f = 0`. -/
theorem partialDeriv_df_0 (P : PrmBaseFun) (i : Fin 4) (z : Coord4) :
    partialDeriv 0 (partialDeriv i P.f) z = 0 := pd_one_eq i P.f ▸ P.pd_f_u [i] z

/-- `∂_r ∂_i P.f = 0`. -/
theorem partialDeriv_df_1 (P : PrmBaseFun) (i : Fin 4) (z : Coord4) :
    partialDeriv 1 (partialDeriv i P.f) z = 0 := pd_one_eq i P.f ▸ P.pd_f_r [i] z

/-- Symmetry of mixed second partial derivatives `∂_i ∂_j P.w = ∂_j ∂_i P.w` on `halfSpace4`. -/
theorem partialDeriv_dw_comm (P : PrmBaseFun) (i j : Fin 4) {z : Coord4} (hz : z ∈ halfSpace4) :
    partialDeriv i (partialDeriv j P.w) z = partialDeriv j (partialDeriv i P.w) z :=
  pd_nil_eq P.w ▸ P.pd_w_comm i j [] hz

/-- If `∂_j P.f = 0` on `halfSpace4`, then `∂_i ∂_j P.f = 0` on `halfSpace4`. -/
theorem partialDeriv_df_eq_zero_of_eq (P : PrmBaseFun) (i j : Fin 4)
    (h : ∀ y ∈ halfSpace4, partialDeriv j P.f y = 0) {z : Coord4} (hz : z ∈ halfSpace4) :
    partialDeriv i (partialDeriv j P.f) z = 0 := by
  rw [partialDeriv_congr_on hz (differentiableAt_df P j hz) h i, partialDeriv_const]

/-- If `P.f` is constant on `halfSpace4`, all its first partial derivatives vanish. -/
theorem partialDeriv_f_eq_zero_of_const (P : PrmBaseFun) (c₀ : ℝ)
    (hc : ∀ y ∈ halfSpace4, P.f y = c₀) (i : Fin 4) {z : Coord4} (hz : z ∈ halfSpace4) :
    partialDeriv i P.f z = 0 := by
  rw [partialDeriv_congr_on hz (differentiableAt_f P hz) hc i, partialDeriv_const]

/-- If `P.f` is constant on `halfSpace4`, all its second partial derivatives vanish. -/
theorem partialDeriv_ddf_eq_zero_of_const (P : PrmBaseFun) (c₀ : ℝ)
    (hc : ∀ y ∈ halfSpace4, P.f y = c₀) (i j : Fin 4) {z : Coord4} (hz : z ∈ halfSpace4) :
    partialDeriv i (partialDeriv j P.f) z = 0 :=
  partialDeriv_df_eq_zero_of_eq P i j
    (fun _ hy ↦ partialDeriv_f_eq_zero_of_const P c₀ hc j hy) hz

end PartialDerivCalculus

/-! ### 2. Metric Components, Inverse Metric, Christoffel Symbols, and `∇ du`, `∇ ∂_r` -/

section ChristoffelAndCovDeriv

/-- Unfolding equality relating `gprmMetric` to `halfSpace4.nondegenerateMetric`. -/
theorem gprmMetric_eq_nondegenerateMetric (P : PrmBaseFun) (a b : ℝ) :
    gprmMetric P a b =
      halfSpace4.nondegenerateMetric (gprmBilin P a b)
        (gprmBilin_contDiffOn P a b) (gprmBilin_isSymm P a b)
        (gprmBilin_nondegenerate P a b) := by
  ext z u v; rw [gprmMetric_apply, halfSpace4.nondegenerateMetric_apply]

/-- Explicit closed-form inverse metric entry `g^{ij} = gprmInv P a b z i j` on `halfSpace4`. -/
theorem gprmInv_eq (P : PrmBaseFun) (a b : ℝ) {z : Coord4} (hz : z ∈ halfSpace4) (i j : Fin 4) :
    gprmInv P a b z i j =
      let g00 := z 2 * P.w z + a * z 1 ^ 2 / z 2 ^ 2
      let g02 := b * z 1 / z 2
      match i, j with
      | 0, 1 | 1, 0 => 1
      | 1, 1 => -g00 + g02 ^ 2 / P.f z
      | 1, 2 | 2, 1 => -g02 / P.f z
      | 2, 2 | 3, 3 => 1 / P.f z
      | _, _ => 0 := by
  have hf0 : P.f z ≠ 0 := P.hf_ne_zero z hz
  have h1 := gprmInv_mul_gprmBilin P a b hz i 1
  have h3 := gprmInv_mul_gprmBilin P a b hz i 3
  have h2 := gprmInv_mul_gprmBilin P a b hz i 2
  have h0 := gprmInv_mul_gprmBilin P a b hz i 0
  simp only [Fin.sum_univ_four, gprmBilin_coordVec_eq, mul_zero, mul_one, add_zero, zero_add]
    at h1 h3 h2 h0
  have hi0 : gprmInv P a b z i 0 = if i = 1 then 1 else 0 := h1
  have hi3 : gprmInv P a b z i 3 = if i = 3 then 1 / P.f z else 0 := by
    rw [eq_div_of_mul_eq hf0 h3]; fin_cases i <;> simp
  have hi2 : gprmInv P a b z i 2 =
      ((if i = 2 then (1 : ℝ) else 0) - (if i = 1 then (1 : ℝ) else 0) * (b * z 1 / z 2)) /
        P.f z := by
    rw [hi0] at h2; exact eq_div_of_mul_eq hf0 (by linarith)
  have hi1 : gprmInv P a b z i 1 =
      (if i = 0 then (1 : ℝ) else 0) -
        gprmInv P a b z i 0 * (z 2 * P.w z + a * z 1 ^ 2 / z 2 ^ 2) -
        gprmInv P a b z i 2 * (b * z 1 / z 2) := by linarith
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [hi0]; fin_cases i <;> simp
  · rw [hi1, hi0, hi2]; fin_cases i <;> simp <;> ring
  · rw [hi2]; fin_cases i <;> simp
  · rw [hi3]; fin_cases i <;> simp

/-- Explicit first-order coordinate partial derivative `∂_k g_{ij}` of the pure radiation type
metric `\eqref{gprm}`. -/
def gprmBilinDeriv (P : PrmBaseFun) (a b : ℝ) (z : Coord4) (k i j : Fin 4) : ℝ :=
  match k, i, j with
  | 0, 0, 0 => z 2 * partialDeriv 0 P.w z
  | 1, 0, 0 => 2 * a * z 1 / z 2 ^ 2
  | 2, 0, 0 => P.w z + z 2 * partialDeriv 2 P.w z - 2 * a * z 1 ^ 2 / z 2 ^ 3
  | 3, 0, 0 => z 2 * partialDeriv 3 P.w z
  | 1, 0, 2 | 1, 2, 0 => b / z 2
  | 2, 0, 2 | 2, 2, 0 => -(b * z 1 / z 2 ^ 2)
  | 2, 2, 2 | 2, 3, 3 => partialDeriv 2 P.f z
  | 3, 2, 2 | 3, 3, 3 => partialDeriv 3 P.f z
  | _, _, _ => 0

theorem gprmBilinDeriv_def (P : PrmBaseFun) (a b : ℝ) (z : Coord4) (k i j : Fin 4) :
    gprmBilinDeriv P a b z k i j =
      match k, i, j with
      | 0, 0, 0 => z 2 * partialDeriv 0 P.w z
      | 1, 0, 0 => 2 * a * z 1 / z 2 ^ 2
      | 2, 0, 0 => P.w z + z 2 * partialDeriv 2 P.w z - 2 * a * z 1 ^ 2 / z 2 ^ 3
      | 3, 0, 0 => z 2 * partialDeriv 3 P.w z
      | 1, 0, 2 | 1, 2, 0 => b / z 2
      | 2, 0, 2 | 2, 2, 0 => -(b * z 1 / z 2 ^ 2)
      | 2, 2, 2 | 2, 3, 3 => partialDeriv 2 P.f z
      | 3, 2, 2 | 3, 3, 3 => partialDeriv 3 P.f z
      | _, _, _ => 0 := by rfl

/-- First-order coordinate partial derivatives `∂_k g_{ij}` of `gprmBilin` on `halfSpace4`. -/
theorem partialDeriv_gprmBilin (P : PrmBaseFun) (a b : ℝ) {z : Coord4} (hz : z ∈ halfSpace4)
    (k i j : Fin 4) :
    partialDeriv k (fun y ↦ gprmBilin P a b y (coordVec i) (coordVec j)) z =
      gprmBilinDeriv P a b z k i j := by
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  have hx2 : z 2 ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  simp_rw [gprmBilin_coordVec_eq]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have h1 := diff_mul (differentiableAt_proj 2 z) (differentiableAt_w P hz)
    have h2 := differentiableAt_div ((differentiableAt_pow_proj 1 2 z).const_mul a)
      (differentiableAt_pow_proj 2 2 z) hx2
    rw [partialDeriv_add h1 h2 k,
      partialDeriv_mul (differentiableAt_proj 2 z) (differentiableAt_w P hz) k,
      partialDeriv_div ((differentiableAt_pow_proj 1 2 z).const_mul a)
        (differentiableAt_pow_proj 2 2 z) hx2 k,
      partialDeriv_const_mul (differentiableAt_pow_proj 1 2 z) a k,
      partialDeriv_pow_two (differentiableAt_proj 1 z) k,
      partialDeriv_pow_two (differentiableAt_proj 2 z) k,
      partialDeriv_proj k 2 z, partialDeriv_proj k 1 z]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gprmBilinDeriv,
      partialDeriv_w_1, Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, mul_zero, mul_one,
      add_zero, zero_add, sub_zero, zero_sub, zero_div]
    · field_simp [hx0]
    · field_simp [hx0]; ring
  all_goals try (
    rw [partialDeriv_div ((differentiableAt_proj 1 z).const_mul b)
        (differentiableAt_proj 2 z) hx0 k,
      partialDeriv_const_mul (differentiableAt_proj 1 z) b k,
      partialDeriv_proj k 1 z, partialDeriv_proj k 2 z]
    fin_cases k <;> simp [gprmBilinDeriv] <;> field_simp [hx0])
  all_goals (fin_cases k <;> simp [gprmBilinDeriv, partialDeriv_const,
    partialDeriv_f_0, partialDeriv_f_1])

/-- Explicit closed-form Christoffel symbol `Γ^k_{ij}` for the pure radiation type metric
`gprmMetric` at `z : Coord4` in coordinates `(0, 1, 2, 3) = (u, r, x, y)`. -/
def gprmChristoffelEntry (P : PrmBaseFun) (a b : ℝ) (z : Coord4) (k i j : Fin 4) : ℝ :=
  let r := z 1; let x := z 2; let w := P.w z; let f := P.f z
  let w0 := partialDeriv 0 P.w z; let w2 := partialDeriv 2 P.w z; let w3 := partialDeriv 3 P.w z
  let f2 := partialDeriv 2 P.f z; let f3 := partialDeriv 3 P.f z
  let g00 := x * w + a * r ^ 2 / x ^ 2; let g02 := b * r / x
  match k, i, j with
  | 0, 0, 0 => -(a * r / x ^ 2)
  | 0, 0, 2 | 0, 2, 0 => -(b / (2 * x))
  | 1, 0, 0 => x * w0 / 2 + (-g00 + g02 ^ 2 / f) * (-(a * r / x ^ 2)) +
      (-g02 / f) * (-(w + x * w2 - 2 * a * r ^ 2 / x ^ 3) / 2)
  | 1, 0, 1 | 1, 1, 0 => a * r / x ^ 2 - b ^ 2 * r / (2 * f * x ^ 2)
  | 1, 0, 2 | 1, 2, 0 => (w + x * w2 - 2 * a * r ^ 2 / x ^ 3) / 2 +
      (-g00 + g02 ^ 2 / f) * (-(b / (2 * x)))
  | 1, 0, 3 | 1, 3, 0 => x * w3 / 2
  | 1, 1, 2 | 1, 2, 1 => b / (2 * x)
  | 1, 2, 2 => -(b * r / x ^ 2) - b * r * f2 / (2 * f * x)
  | 1, 2, 3 | 1, 3, 2 => -(b * r * f3 / (2 * f * x))
  | 1, 3, 3 => b * r * f2 / (2 * f * x)
  | 2, 0, 0 => a * (b + 1) * r ^ 2 / (f * x ^ 3) - (w + x * w2) / (2 * f)
  | 2, 0, 1 | 2, 1, 0 => b / (2 * f * x)
  | 2, 0, 2 | 2, 2, 0 => b ^ 2 * r / (2 * f * x ^ 2)
  | 2, 2, 2 => f2 / (2 * f)
  | 2, 2, 3 | 2, 3, 2 => f3 / (2 * f)
  | 2, 3, 3 => -(f2 / (2 * f))
  | 3, 0, 0 => -(x * w3 / (2 * f))
  | 3, 2, 2 => -(f3 / (2 * f))
  | 3, 2, 3 | 3, 3, 2 => f2 / (2 * f)
  | 3, 3, 3 => f3 / (2 * f)
  | _, _, _ => 0

theorem gprmChristoffelEntry_def (P : PrmBaseFun) (a b : ℝ) (z : Coord4) (k i j : Fin 4) :
    gprmChristoffelEntry P a b z k i j =
      let r := z 1; let x := z 2; let w := P.w z; let f := P.f z
      let w0 := partialDeriv 0 P.w z; let w2 := partialDeriv 2 P.w z
      let w3 := partialDeriv 3 P.w z; let f2 := partialDeriv 2 P.f z
      let f3 := partialDeriv 3 P.f z
      let g00 := x * w + a * r ^ 2 / x ^ 2; let g02 := b * r / x
      match k, i, j with
      | 0, 0, 0 => -(a * r / x ^ 2)
      | 0, 0, 2 | 0, 2, 0 => -(b / (2 * x))
      | 1, 0, 0 => x * w0 / 2 + (-g00 + g02 ^ 2 / f) * (-(a * r / x ^ 2)) +
          (-g02 / f) * (-(w + x * w2 - 2 * a * r ^ 2 / x ^ 3) / 2)
      | 1, 0, 1 | 1, 1, 0 => a * r / x ^ 2 - b ^ 2 * r / (2 * f * x ^ 2)
      | 1, 0, 2 | 1, 2, 0 => (w + x * w2 - 2 * a * r ^ 2 / x ^ 3) / 2 +
          (-g00 + g02 ^ 2 / f) * (-(b / (2 * x)))
      | 1, 0, 3 | 1, 3, 0 => x * w3 / 2
      | 1, 1, 2 | 1, 2, 1 => b / (2 * x)
      | 1, 2, 2 => -(b * r / x ^ 2) - b * r * f2 / (2 * f * x)
      | 1, 2, 3 | 1, 3, 2 => -(b * r * f3 / (2 * f * x))
      | 1, 3, 3 => b * r * f2 / (2 * f * x)
      | 2, 0, 0 => a * (b + 1) * r ^ 2 / (f * x ^ 3) - (w + x * w2) / (2 * f)
      | 2, 0, 1 | 2, 1, 0 => b / (2 * f * x)
      | 2, 0, 2 | 2, 2, 0 => b ^ 2 * r / (2 * f * x ^ 2)
      | 2, 2, 2 => f2 / (2 * f)
      | 2, 2, 3 | 2, 3, 2 => f3 / (2 * f)
      | 2, 3, 3 => -(f2 / (2 * f))
      | 3, 0, 0 => -(x * w3 / (2 * f))
      | 3, 2, 2 => -(f3 / (2 * f))
      | 3, 2, 3 | 3, 3, 2 => f2 / (2 * f)
      | 3, 3, 3 => f3 / (2 * f)
      | _, _, _ => 0 := by rfl

private theorem diff_gprmBilin_entry (P : PrmBaseFun) (a b : ℝ) {z : Coord4}
    (hz : z ∈ halfSpace4) (u v : Coord4) :
    DifferentiableAt ℝ (fun y ↦ gprmBilin P a b y u v) z :=
  ((((gprmBilin_contDiffOn P a b).clm_apply contDiffOn_const).clm_apply contDiffOn_const).contDiffAt
    (halfSpace4.isOpen.mem_nhds hz)).differentiableAt (by simp)

private theorem gprmChristoffel_koszul (P : PrmBaseFun) (a b : ℝ) {z : Coord4}
    (hz : z ∈ halfSpace4) (i j m : Fin 4) :
    2 * ∑ c : Fin 4, gprmChristoffelCoeff P a b z c i j *
        gprmBilin P a b z (coordVec c) (coordVec m) =
      gprmBilinDeriv P a b z i j m + gprmBilinDeriv P a b z j i m -
        gprmBilinDeriv P a b z m i j := by
  have h := ((isChristoffelOn_iff ..).mp (isChristoffelOn_gprmMetric P a b)).2 z hz
    (coordVec i) (coordVec j) (coordVec m)
  rw [gprmChristoffel_coordVec, map_sum, sum_apply] at h
  simp only [map_smul, smul_apply, smul_eq_mul] at h
  rw [← partialDeriv_eq_fderiv (diff_gprmBilin_entry P a b hz _ _) i,
    ← partialDeriv_eq_fderiv (diff_gprmBilin_entry P a b hz _ _) j,
    ← partialDeriv_eq_fderiv (diff_gprmBilin_entry P a b hz _ _) m,
    partialDeriv_gprmBilin P a b hz, partialDeriv_gprmBilin P a b hz,
    partialDeriv_gprmBilin P a b hz] at h
  exact h

private theorem gprmChristoffelCoeff_0 (P : PrmBaseFun) (a b : ℝ) {z : Coord4}
    (hz : z ∈ halfSpace4) (i j : Fin 4) :
    gprmChristoffelCoeff P a b z 0 i j = gprmChristoffelEntry P a b z 0 i j := by
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  have h1 := gprmChristoffel_koszul P a b hz i j 1
  simp only [Fin.sum_univ_four, gprmBilin_coordVec_eq, mul_zero, mul_one, add_zero] at h1
  have hΓ0 : gprmChristoffelCoeff P a b z 0 i j =
      (gprmBilinDeriv P a b z i j 1 + gprmBilinDeriv P a b z j i 1 -
        gprmBilinDeriv P a b z 1 i j) / 2 := by linarith
  rw [hΓ0]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gprmBilinDeriv, gprmChristoffelEntry] <;>
    field_simp [hx0] <;> ring

private theorem gprmChristoffelCoeff_2 (P : PrmBaseFun) (a b : ℝ) {z : Coord4}
    (hz : z ∈ halfSpace4) (i j : Fin 4) :
    gprmChristoffelCoeff P a b z 2 i j = gprmChristoffelEntry P a b z 2 i j := by
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  have hf0 : P.f z ≠ 0 := P.hf_ne_zero z hz
  have h2f : 2 * P.f z ≠ 0 := mul_ne_zero two_ne_zero hf0
  have h2 := gprmChristoffel_koszul P a b hz i j 2
  simp only [Fin.sum_univ_four, gprmBilin_coordVec_eq, mul_zero, add_zero] at h2
  rw [gprmChristoffelCoeff_0 P a b hz i j] at h2
  have hΓ2 : gprmChristoffelCoeff P a b z 2 i j =
      (gprmBilinDeriv P a b z i j 2 + gprmBilinDeriv P a b z j i 2 -
        gprmBilinDeriv P a b z 2 i j -
        2 * gprmChristoffelEntry P a b z 0 i j * (b * z 1 / z 2)) / (2 * P.f z) :=
    eq_div_of_mul_eq h2f (by linarith)
  rw [hΓ2]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gprmBilinDeriv, gprmChristoffelEntry] <;>
    field_simp [hx0, hf0] <;> ring

private theorem gprmChristoffelCoeff_3 (P : PrmBaseFun) (a b : ℝ) {z : Coord4}
    (hz : z ∈ halfSpace4) (i j : Fin 4) :
    gprmChristoffelCoeff P a b z 3 i j = gprmChristoffelEntry P a b z 3 i j := by
  have hf0 : P.f z ≠ 0 := P.hf_ne_zero z hz
  have h2f : 2 * P.f z ≠ 0 := mul_ne_zero two_ne_zero hf0
  have h3 := gprmChristoffel_koszul P a b hz i j 3
  simp only [Fin.sum_univ_four, gprmBilin_coordVec_eq, mul_zero, add_zero, zero_add] at h3
  have hΓ3 : gprmChristoffelCoeff P a b z 3 i j =
      (gprmBilinDeriv P a b z i j 3 + gprmBilinDeriv P a b z j i 3 -
        gprmBilinDeriv P a b z 3 i j) / (2 * P.f z) := eq_div_of_mul_eq h2f (by linarith)
  rw [hΓ3]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gprmBilinDeriv, gprmChristoffelEntry] <;>
    field_simp [hf0] <;> ring

/-- Every Koszul Christoffel coefficient `gprmChristoffelCoeff` agrees on `halfSpace4` with the
explicit closed-form table `gprmChristoffelEntry`. -/
theorem gprmChristoffelCoeff_eq_entry (P : PrmBaseFun) (a b : ℝ) {z : Coord4}
    (hz : z ∈ halfSpace4) (k i j : Fin 4) :
    gprmChristoffelCoeff P a b z k i j = gprmChristoffelEntry P a b z k i j := by
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact gprmChristoffelCoeff_0 P a b hz i j
  · have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
    have hf0 : P.f z ≠ 0 := P.hf_ne_zero z hz
    have hkos0 := gprmChristoffel_koszul P a b hz i j 0
    simp only [Fin.sum_univ_four, gprmBilin_coordVec_eq, mul_zero, mul_one, add_zero] at hkos0
    rw [gprmChristoffelCoeff_0 P a b hz i j, gprmChristoffelCoeff_2 P a b hz i j] at hkos0
    have hΓ1 : gprmChristoffelCoeff P a b z 1 i j =
        (gprmBilinDeriv P a b z i j 0 + gprmBilinDeriv P a b z j i 0 -
          gprmBilinDeriv P a b z 0 i j) / 2 -
        gprmChristoffelEntry P a b z 0 i j * (z 2 * P.w z + a * z 1 ^ 2 / z 2 ^ 2) -
        gprmChristoffelEntry P a b z 2 i j * (b * z 1 / z 2) := by linarith
    rw [hΓ1]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gprmBilinDeriv,
        gprmChristoffelEntry] <;>
      field_simp [hx0, hf0] <;> ring
  · exact gprmChristoffelCoeff_2 P a b hz i j
  · exact gprmChristoffelCoeff_3 P a b hz i j

/-- Coordinate formula for the Levi-Civita covariant derivative `∇_{∂_i} ∂_j` of `gprmMetric`. -/
theorem leviCivita_gprm_coordField4 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) (i j : Fin 4) :
    (gprmMetric P a b).leviCivitaConnection (coordField4 j) z (coordField4 i z) =
      ∑ k : Fin 4, gprmChristoffelCoeff P a b z.1 k i j • coordField4 k z := by
  rw [coordField4_def, coordField4_apply, gprmMetric_eq_nondegenerateMetric,
    halfSpace4.leviCivita_constantField (gprmBilin_contDiffOn P a b)
      (gprmBilin_isSymm P a b) (gprmBilin_nondegenerate P a b)
      (isChristoffelOn_gprmMetric P a b) z (coordVec i) (coordVec j),
    gprmChristoffel_coordVec]
  apply (tangentSpaceCastModel 𝓘(ℝ, Coord4) z).injective
  simp only [tangentSpaceCastModel_constantField, map_sum, map_smul, coordField4_apply]

/-- Explicit `(0, 2)` covariant derivative `(∇_{∂_i} du)(∂_j)` of the null 1-form
`du = coordOneForm4 0` for `gprmMetric` (`main.tex` line 496). -/
theorem covDeriv01_gprm_du (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) (i j : Fin 4) :
    covDeriv01 (gprmMetric P a b) (coordOneForm4 0) z (coordField4 i z) (coordField4 j z) =
      match i, j with
      | 0, 0 => a * z.1 1 / z.1 2 ^ 2
      | 0, 2 | 2, 0 => b / (2 * z.1 2)
      | _, _ => 0 := by
  have hdu_eq : ∀ y : halfSpace4, ∀ v : TangentSpace 𝓘(ℝ, Coord4) y,
      coordOneForm4 0 y v = gprmMetric P a b y (coordField4 1 y) v := fun y v ↦ by
    rw [gprmMetric_apply, coordField4_apply, tangentSpaceCastModel_constantField,
      gprmBilin_apply, coordOneForm4_apply]; simp [coordVec_apply]
  have hη : ∀ ⦃σ : Π y : halfSpace4, TangentSpace 𝓘(ℝ, Coord4) y⦄,
      MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent (T% σ) z →
      MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) (fun y ↦ coordOneForm4 0 y (σ y)) z := by
    intro σ hσ
    have hfun : (fun y ↦ coordOneForm4 0 y (σ y)) =
        fun y ↦ gprmMetric P a b y (coordField4 1 y) (σ y) := funext fun y ↦ hdu_eq y (σ y)
    rw [hfun]
    exact (gprmMetric P a b).mdifferentiableAt_apply
      ((contMDiff_coordField4 1 z).mdifferentiableAt (by simp)) hσ
  have hconst : (fun y : halfSpace4 ↦ coordOneForm4 0 y (coordField4 j y)) =
      fun _ ↦ if j = 0 then (1 : ℝ) else 0 := funext fun y ↦ coordOneForm4_basis 0 j y
  rw [covDeriv01_apply (gprmMetric P a b) (coordOneForm4 0) hη
      ((contMDiff_coordField4 j z).mdifferentiableAt (by simp)) (coordField4 i z),
    hconst, mvfderiv_const, zero_apply, zero_sub,
    leviCivita_gprm_coordField4, map_sum]
  simp only [map_smul, smul_eq_mul, coordOneForm4_basis, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, gprmChristoffelCoeff_eq_entry P a b z.2]
  fin_cases i <;> fin_cases j <;> simp [gprmChristoffelEntry]

/-- Explicit covariant derivative `∇_{∂_i} ∂_r` of the null vector field `∂_r = coordField4 1`
for `gprmMetric`. -/
theorem covDeriv_gprm_coordField4_one (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) (i : Fin 4) :
    (gprmMetric P a b).leviCivitaConnection (coordField4 1) z (coordField4 i z) =
      match i with
      | 0 => (a * z.1 1 / z.1 2 ^ 2 - b ^ 2 * z.1 1 / (2 * P.f z.1 * z.1 2 ^ 2)) •
          coordField4 1 z + (b / (2 * P.f z.1 * z.1 2)) • coordField4 2 z
      | 2 => (b / (2 * z.1 2)) • coordField4 1 z
      | _ => 0 := by
  rw [leviCivita_gprm_coordField4, Fin.sum_univ_four]
  simp only [gprmChristoffelCoeff_eq_entry P a b z.2]
  fin_cases i <;> simp [gprmChristoffelEntry]

/-- When `a = b = 0`, the null vector field `∂_r = coordField4 1` is covariantly constant for
`gprmMetric P 0 0`. -/
theorem covDeriv_gprm_coordField4_one_eq_zero (P : PrmBaseFun) (z : halfSpace4)
    (u : TangentSpace 𝓘(ℝ, Coord4) z) :
    (gprmMetric P 0 0).leviCivitaConnection (coordField4 1) z u = 0 := by
  rw [tangent_eq_sum_coordField4 z u, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, covDeriv_gprm_coordField4_one]
  fin_cases i <;> simp

end ChristoffelAndCovDeriv

end Papers.arxiv_1703_10734
