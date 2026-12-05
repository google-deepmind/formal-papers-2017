module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Thomas Chuna, "Honors Thesis: On the faithfulness of the
Burau representation at roots of unity", arXiv:1712.07527v2 (2018-01-16;
originally submitted 2017-12-20), https://arxiv.org/abs/1712.07527v2. Original
paper copyright (c) 2017 Thomas Chuna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_1712_07527.BurauPowers
public import TauCeti.KnotTheory.Burau.Reduced.Basic

/-!
# Kernel Periodicity of `σ₀ σ₁ σ₀` and Unfaithfulness at Roots of Unity

This module formalizes Section 3 of Thomas Chuna's preprint
*Honors Thesis: On the faithfulness of the Burau representation at roots of unity*
(`arXiv:1712.07527v2`, `jams-l-template.tex`).

Using `TauCeti.KnotTheory.reducedBurauCol` on `BraidGroup 3` and the even-power matrix
formula from `Papers.arxiv_1712_07527.BurauPowers`, we show:
1. Odd powers of `ζ = burau 3 t zetaBraid` are never the identity over any nontrivial
   commutative ring.
2. When `1 + t + t^2` is regular, a positive power `ζ^k` equals `1` iff `k` is even and
   `t^(3k/2) = 1`.
3. At any primitive `τ`-th root of unity with `τ > 3` (including `t = exp (2 * π * I / τ)`),
   `ζ^(2τ) = 1`, and the minimal positive period is `orderOf (burauZeta t) = 2 * τ / 3` when
   `τ % 3 = 0` and `2 * τ` otherwise; at `τ = 3`, every positive power of `ζ` differs from `1`.
4. Hence the unreduced Burau representation `burau 3 t` is unfaithful, and via the segmented
   block embedding `I_i ⊕ ζ^k ⊕ I_{n-(i+3)}`, `burau n t` is unfaithful for every `n ≥ 3`.

## Main declarations

- `Papers.arxiv_1712_07527.expRootUnit`, `Papers.arxiv_1712_07527.isPrimitiveRoot_expRootUnit`:
  complex unit `exp (2 * π * I / τ)` as a primitive `τ`-th root of unity.
- `Papers.arxiv_1712_07527.burauZeta_pow_odd_ne_one`,
  `Papers.arxiv_1712_07527.burauZeta_pow_even_eq_one_iff`,
  `Papers.arxiv_1712_07527.burauZeta_pow_eq_one_iff`: odd non-identity and even-power kernel
  criterion for `burauZeta t`.
- `Papers.arxiv_1712_07527.kernel_zeta_pow_exists`,
  `Papers.arxiv_1712_07527.kernel_zeta_pow_exists_of_isPrimitiveRoot`: existence of a positive
  even exponent `k` with `ζ^k = I_3`.
- `Papers.arxiv_1712_07527.orderOf_burauZeta_of_dvd_three`,
  `Papers.arxiv_1712_07527.orderOf_burauZeta_of_not_dvd_three`,
  `Papers.arxiv_1712_07527.isLeast_burauZeta_expRootUnit_pow_eq_one`,
  `Papers.arxiv_1712_07527.burauZeta_expRootUnit_three_pow_ne_one`: exact minimal period
  (`2τ/3` vs `2τ`) and `τ = 3` sharpness witness.
- `Papers.arxiv_1712_07527.not_injective_burau_three_of_isPrimitiveRoot`,
  `Papers.arxiv_1712_07527.midZetaBraid`, `Papers.arxiv_1712_07527.embedMidBraid`,
  `Papers.arxiv_1712_07527.blockMidMatrix`, `Papers.arxiv_1712_07527.coe_burau_midZetaBraid_pow`,
  `Papers.arxiv_1712_07527.not_injective_burau_of_isPrimitiveRoot`,
  `Papers.arxiv_1712_07527.not_injective_burau_expRootUnit`: unfaithfulness of `burau n t` for all
  `n ≥ 3` at primitive `τ`-th roots of unity with `τ > 3`.

## Source correspondence

- `jams-l-template.tex`:
  - Equation (3.1): `Papers.arxiv_1712_07527.burauZeta_pow_even_eq_one_iff`,
    `Papers.arxiv_1712_07527.burauZeta_pow_eq_one_iff`.
  - Theorem 3.1: `Papers.arxiv_1712_07527.expRootUnit`,
    `Papers.arxiv_1712_07527.burauZeta_expRootUnit_pow_two_mul`,
    `Papers.arxiv_1712_07527.kernel_zeta_pow_exists`,
    `Papers.arxiv_1712_07527.kernel_zeta_pow_exists_of_isPrimitiveRoot`.
  - Corollary 3.1: `Papers.arxiv_1712_07527.orderOf_burauZeta_of_dvd_three`,
    `Papers.arxiv_1712_07527.orderOf_burauZeta_of_not_dvd_three`,
    `Papers.arxiv_1712_07527.isLeast_burauZeta_pow_eq_one_of_dvd_three`,
    `Papers.arxiv_1712_07527.isLeast_burauZeta_pow_eq_one_of_not_dvd_three`,
    `Papers.arxiv_1712_07527.isLeast_burauZeta_expRootUnit_pow_eq_one`,
    `Papers.arxiv_1712_07527.burauZeta_expRootUnit_three_pow_ne_one`.
  - Corollary 3.2:
    `Papers.arxiv_1712_07527.not_injective_burau_three_of_isPrimitiveRoot`,
    `Papers.arxiv_1712_07527.nontrivial_ker_burau_three_of_isPrimitiveRoot`.
  - Corollary 3.3 / Equation (3.2): `Papers.arxiv_1712_07527.midZetaBraid`,
    `Papers.arxiv_1712_07527.embedMidBraid`, `Papers.arxiv_1712_07527.blockMidMatrix`,
    `Papers.arxiv_1712_07527.coe_burau_embedMidBraid`,
    `Papers.arxiv_1712_07527.coe_burau_midZetaBraid_pow`,
    `Papers.arxiv_1712_07527.not_injective_burau_of_isPrimitiveRoot`,
    `Papers.arxiv_1712_07527.not_injective_burau_expRootUnit`,
    `Papers.arxiv_1712_07527.nontrivial_ker_burau_of_isPrimitiveRoot`.
-/

public section

open Matrix Polynomial TauCeti TauCeti.KnotTheory

namespace Papers.arxiv_1712_07527

/-! ### 1. Complex Roots of Unity and Odd Powers of `ζ` -/

section OddPowers

/-- The complex unit `exp (2 * π * I / τ)` in `ℂˣ`. -/
@[expose] noncomputable def expRootUnit (τ : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / τ)) (Complex.exp_ne_zero _)

/-- Defining equation for `expRootUnit`. -/
theorem expRootUnit_def (τ : ℕ) :
    expRootUnit τ = Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / τ)) (Complex.exp_ne_zero _) :=
  rfl

/-- Coercion of `expRootUnit τ` to `ℂ`. -/
@[simp, grind =]
theorem coe_expRootUnit (τ : ℕ) :
    (expRootUnit τ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / τ) :=
  rfl

/-- For every `τ ≠ 0`, `(expRootUnit τ : ℂ)` is a primitive `τ`-th root of unity. -/
theorem isPrimitiveRoot_expRootUnit {τ : ℕ} (hτ : τ ≠ 0) :
    IsPrimitiveRoot (expRootUnit τ : ℂ) τ := by
  simpa only [coe_expRootUnit] using Complex.isPrimitiveRoot_exp τ hτ

/-- Explicit `2 × 2` reduced Burau matrix of `zetaBraid` in the Burau-column basis. -/
@[simp, grind =]
theorem coe_reducedBurauCol_zetaBraid {R : Type*} [CommRing R] (t : Rˣ) :
    (reducedBurauCol 3 t zetaBraid : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 1 => -(t : R) ^ 2
        | 1, 0 => -(t : R)
        | _, _ => 0 := by
  rw [zetaBraid_def, map_mul, map_mul, Units.val_mul, Units.val_mul,
    coe_reducedBurauCol_sigma, coe_reducedBurauCol_sigma,
    reducedBurauColMatrix_three_zero, reducedBurauColMatrix_three_one]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [sq]

/-- The square of `reducedBurauCol 3 t zetaBraid` is the scalar matrix `t^3 • 1`. -/
theorem coe_reducedBurauCol_zetaBraid_pow_two {R : Type*} [CommRing R] (t : Rˣ) :
    (reducedBurauCol 3 t zetaBraid ^ 2 : Matrix (Fin 2) (Fin 2) R) = ((t : R) ^ 3) • 1 := by
  rw [sq, coe_reducedBurauCol_zetaBraid]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Every even power `2 * m` of `reducedBurauCol 3 t zetaBraid` equals `t^(3 * m) • 1`. -/
theorem coe_reducedBurauCol_zetaBraid_pow_two_mul {R : Type*} [CommRing R] (t : Rˣ) (m : ℕ) :
    (reducedBurauCol 3 t zetaBraid ^ (2 * m) : Matrix (Fin 2) (Fin 2) R) =
      ((t : R) ^ (3 * m)) • 1 := by
  rw [pow_mul, coe_reducedBurauCol_zetaBraid_pow_two, smul_pow, one_pow, ← pow_mul]

/-- Odd powers of `reducedBurauCol 3 t zetaBraid` are never the identity over any nontrivial
commutative ring. -/
theorem reducedBurauCol_zetaBraid_pow_odd_ne_one {R : Type*} [CommRing R] [Nontrivial R]
    (t : Rˣ) {k : ℕ} (hk : Odd k) :
    reducedBurauCol 3 t zetaBraid ^ k ≠ 1 := by
  obtain ⟨m, rfl⟩ := hk
  intro h
  have h00 := congrArg (fun g : GL (Fin 2) R ↦ (g : Matrix (Fin 2) (Fin 2) R) 0 0) h
  rw [pow_succ, Units.val_mul, Units.val_pow_eq_pow_val, coe_reducedBurauCol_zetaBraid_pow_two_mul,
    coe_reducedBurauCol_zetaBraid, Units.val_one] at h00
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul] at h00
  norm_num at h00

/-- Over any nontrivial commutative ring, odd natural-number powers of `burauZeta t` are never
equal to `1`. -/
theorem burauZeta_pow_odd_ne_one {R : Type*} [CommRing R] [Nontrivial R] (t : Rˣ) {k : ℕ}
    (hk : Odd k) : burauZeta t ^ k ≠ 1 := by
  intro h
  apply reducedBurauCol_zetaBraid_pow_odd_ne_one t hk
  apply Units.ext
  rw [Units.val_one, ← map_pow, reducedBurauCol_eq, map_pow, ← burauZeta_def, h,
    Units.val_one, Matrix.mul_one, burauCoordMatrix_mul_burauColMatrix]

/-- Over any nontrivial commutative ring, odd integer powers of `burauZeta t` are never equal
to `1`. -/
theorem burauZeta_zpow_odd_ne_one {R : Type*} [CommRing R] [Nontrivial R] (t : Rˣ) {k : ℤ}
    (hk : Odd k) : burauZeta t ^ k ≠ 1 := by
  intro h
  obtain ⟨r, rfl⟩ := hk
  rcases le_or_gt 0 r with hr | hr
  · lift r to ℕ using hr
    have hk_eq : (2 * (r : ℤ) + 1 : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hk_eq, zpow_natCast] at h
    exact burauZeta_pow_odd_ne_one t ⟨r, rfl⟩ h
  · have hpos : 0 ≤ -r - 1 := by omega
    lift -r - 1 to ℕ using hpos with m hm
    have hk_eq : -(2 * r + 1 : ℤ) = ((2 * m + 1 : ℕ) : ℤ) := by omega
    have hpow : burauZeta t ^ (2 * m + 1) = 1 := by
      rw [← zpow_natCast, ← hk_eq, _root_.zpow_neg, h, inv_one]
    exact burauZeta_pow_odd_ne_one t ⟨m, rfl⟩ hpow

end OddPowers

/-! ### 2. Kernel Criterion and Existence at Primitive Roots of Unity -/

section KernelCriterion

/-- At any primitive `τ`-th root of unity with `3 < τ`, `1 + t + t^2 ≠ 0`. -/
theorem one_add_add_sq_ne_zero_of_isPrimitiveRoot {R : Type*} [CommRing R]
    {t : R} {τ : ℕ} (hτ : 3 < τ) (ht : IsPrimitiveRoot t τ) :
    1 + t + t ^ 2 ≠ 0 := by
  intro h0
  have h3 : t ^ 3 = 1 := by linear_combination (t - 1) * h0
  have hdvd : τ ∣ 3 := (ht.pow_eq_one_iff_dvd 3).mp h3
  exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)

/-- For positive even `k` and regular `1 + t + t^2`, `burauZeta t ^ k = 1` iff `t^(3k/2) = 1`. -/
theorem burauZeta_pow_even_eq_one_iff {R : Type*} [CommRing R] (t : Rˣ)
    (hΦ : IsRegular (1 + (t : R) + (t : R) ^ 2)) {k : ℕ} (hk_pos : 0 < k) (hk_even : Even k) :
    burauZeta t ^ k = 1 ↔ (t : R) ^ (3 * k / 2) = 1 := by
  obtain ⟨m, rfl⟩ := hk_even
  have hm_eq : m + m = 2 * m := (two_mul m).symm
  rw [hm_eq] at hk_pos ⊢
  have hm : 1 ≤ m := by omega
  have hdiv : 3 * (2 * m) / 2 = 3 * m := by omega
  rw [hdiv]
  constructor
  · intro h
    have h01 := congrArg (fun g : GL (Fin 3) R ↦ (g : Matrix (Fin 3) (Fin 3) R) 0 1) h
    rw [coe_burauZeta_pow_even t hk_pos (even_two_mul m), burauZetaEvenMatrix_01,
      Units.val_one, Matrix.one_apply_ne (by decide), hdiv] at h01
    have ha : Polynomial.aeval (t : R) (burauCoeffPoly (3 * m - 2)) = 0 := by
      have hm0 := congrArg (((↑t⁻¹ : R)) * ·) h01
      simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using hm0
    have hmul := aeval_burauCoeffPoly_mul_one_mod (t : R) (by omega : (3 * m - 2) % 3 = 1)
    rw [ha, zero_mul, show 3 * m - 2 + 2 = 3 * m by omega] at hmul
    exact (sub_eq_zero.mp hmul.symm).symm
  · intro ht
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    rw [coe_burauZeta_pow_even t hk_pos (even_two_mul m), Units.val_one]
    have h0 := aeval_burauCoeffPoly_mul_zero_mod (t : R) (by omega : (3 * m) % 3 = 0)
    have h1 := aeval_burauCoeffPoly_mul_one_mod (t : R) (by omega : (3 * m - 2) % 3 = 1)
    have h2 := aeval_burauCoeffPoly_mul_two_mod (t : R) (by omega : (3 * m - 1) % 3 = 2)
    have h3 := aeval_burauCoeffPoly_mul_zero_mod (t : R) (by omega : (3 * m - 3) % 3 = 0)
    have hexp1 : 3 * m - 2 + 2 = 3 * m := by omega
    have hexp2 : 3 * m - 1 + 2 = 3 * m + 1 := by omega
    have hexp3 : 3 * m - 3 + 1 = 3 * m - 2 := by omega
    have hexp4 : 3 * m - 3 + 2 = 3 * m - 1 := by omega
    rw [hexp1, ht, sub_self] at h1
    have ht1 : (t : R) ^ (3 * m + 1) = (t : R) := by rw [pow_succ, ht, one_mul]
    have ht2 : (t : R) ^ (3 * m + 2) = (t : R) ^ 2 := by rw [pow_add, ht, one_mul]
    rw [ht1, ht2] at h0
    have hd1 : (t : R) * (Polynomial.aeval (t : R) (burauCoeffPoly (3 * m - 1)) *
        (1 + (t : R) + (t : R) ^ 2)) = 1 + (t : R) + (t : R) ^ 2 := by
      rw [h2, hexp2, ht1]
      have hpow1 : (t : R) * (t : R) ^ (3 * m - 1) = 1 := by
        rw [← pow_succ', show 3 * m - 1 + 1 = 3 * m by omega, ht]
      calc
        (t : R) * (1 + (t : R) ^ (3 * m - 1) + (t : R))
          = (t : R) + (t : R) * (t : R) ^ (3 * m - 1) + (t : R) ^ 2 := by ring
        _ = 1 + (t : R) + (t : R) ^ 2 := by rw [hpow1]; ring
    have hd2 : (t : R) ^ 2 * (Polynomial.aeval (t : R) (burauCoeffPoly (3 * m - 3)) *
        (1 + (t : R) + (t : R) ^ 2)) = 1 + (t : R) + (t : R) ^ 2 := by
      rw [h3, hexp3, hexp4]
      have hpow2 : (t : R) ^ 2 * (t : R) ^ (3 * m - 2) = 1 := by
        rw [← pow_add, show 2 + (3 * m - 2) = 3 * m by omega, ht]
      have hpow3 : (t : R) ^ 2 * (t : R) ^ (3 * m - 1) = (t : R) := by
        have hstep : 2 + (3 * m - 1) = 3 * m + 1 := by omega
        rw [← pow_add, hstep, pow_succ, ht, one_mul]
      calc
        (t : R) ^ 2 * (1 + (t : R) ^ (3 * m - 2) + (t : R) ^ (3 * m - 1))
          = (t : R) ^ 2 + (t : R) ^ 2 * (t : R) ^ (3 * m - 2) +
              (t : R) ^ 2 * (t : R) ^ (3 * m - 1) := by ring
        _ = 1 + (t : R) + (t : R) ^ 2 := by rw [hpow2, hpow3]; ring
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    rcases hi3 with rfl | rfl | rfl <;> rcases hj3 with rfl | rfl | rfl <;>
      · refine hΦ.right ?_
        change _ * (1 + (t : R) + (t : R) ^ 2) = _ * (1 + (t : R) + (t : R) ^ 2)
        simp [hdiv, mul_assoc, h0, h1, hd1, hd2]

/-- Combined criterion for positive natural-number powers `burauZeta t ^ k = 1` when `1 + t + t^2`
is regular over a nontrivial commutative ring. -/
theorem burauZeta_pow_eq_one_iff {R : Type*} [CommRing R] [Nontrivial R] (t : Rˣ)
    (hΦ : IsRegular (1 + (t : R) + (t : R) ^ 2)) {k : ℕ} (hk_pos : 0 < k) :
    burauZeta t ^ k = 1 ↔ Even k ∧ (t : R) ^ (3 * k / 2) = 1 := by
  by_cases hk : Even k
  · simp [hk, burauZeta_pow_even_eq_one_iff t hΦ hk_pos hk]
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
    simp [hk, burauZeta_pow_odd_ne_one t hodd]

/-- Over an integral domain, at any primitive `τ`-th root of unity with `τ > 3`,
`burauZeta t ^ k = 1` iff `k` is even and `τ ∣ (3 * k / 2)`. -/
theorem burauZeta_pow_eq_one_iff_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    {τ : ℕ} (hτ : 3 < τ) {t : Rˣ} (ht : IsPrimitiveRoot (t : R) τ) {k : ℕ} (hk_pos : 0 < k) :
    burauZeta t ^ k = 1 ↔ Even k ∧ τ ∣ (3 * k / 2) := by
  have hΦ : IsRegular (1 + (t : R) + (t : R) ^ 2) :=
    IsRegular.of_ne_zero (one_add_add_sq_ne_zero_of_isPrimitiveRoot hτ ht)
  rw [burauZeta_pow_eq_one_iff t hΦ hk_pos, ht.pow_eq_one_iff_dvd]

/-- For any primitive `τ`-th root of unity with `τ > 3` over an integral domain,
`burauZeta t ^ (2 * τ) = 1`. -/
theorem burauZeta_pow_two_mul_eq_one_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    {τ : ℕ} (hτ : 3 < τ) {t : Rˣ} (ht : IsPrimitiveRoot (t : R) τ) :
    burauZeta t ^ (2 * τ) = 1 := by
  rw [burauZeta_pow_eq_one_iff_of_isPrimitiveRoot hτ ht (by omega)]
  refine ⟨even_two_mul τ, ?_⟩
  rw [show 3 * (2 * τ) / 2 = 3 * τ by omega]
  exact dvd_mul_left τ 3

/-- At `t = exp (2 * π * I / τ)` with `τ > 3`, `burauZeta (expRootUnit τ) ^ (2 * τ) = 1`. -/
theorem burauZeta_expRootUnit_pow_two_mul {τ : ℕ} (hτ : 3 < τ) :
    burauZeta (expRootUnit τ) ^ (2 * τ) = 1 :=
  burauZeta_pow_two_mul_eq_one_of_isPrimitiveRoot hτ (isPrimitiveRoot_expRootUnit (by omega))

/-- For `t = exp (2 * π * I / τ)` with `τ > 3`, there exists a positive integer `k : ℤ` such that
`burauZeta (expRootUnit τ) ^ k = 1`. -/
theorem kernel_zeta_pow_exists {τ : ℕ} (hτ : 3 < τ) :
    ∃ k : ℤ, 0 < k ∧ burauZeta (expRootUnit τ) ^ k = 1 :=
  ⟨((2 * τ : ℕ) : ℤ), by positivity, by
    rw [zpow_natCast]
    exact burauZeta_expRootUnit_pow_two_mul hτ⟩

/-- Over any integral domain, for every primitive `τ`-th root of unity with `τ > 3`, there exists
a positive integer `k : ℤ` such that `burauZeta t ^ k = 1`. -/
theorem kernel_zeta_pow_exists_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    {τ : ℕ} (hτ : 3 < τ) {t : Rˣ} (ht : IsPrimitiveRoot (t : R) τ) :
    ∃ k : ℤ, 0 < k ∧ burauZeta t ^ k = 1 :=
  ⟨((2 * τ : ℕ) : ℤ), by positivity, by
    rw [zpow_natCast]
    exact burauZeta_pow_two_mul_eq_one_of_isPrimitiveRoot hτ ht⟩

end KernelCriterion

/-! ### 3. Minimal Periodicity and Sharpness at `τ = 3` -/

section MinimalPeriodicity

/-- When `τ > 3` and `τ ≡ 0 (mod 3)`, `2 * τ / 3` is the least positive exponent `k` satisfying
`burauZeta t ^ k = 1`. -/
theorem isLeast_burauZeta_pow_eq_one_of_dvd_three {R : Type*} [CommRing R] [IsDomain R]
    {τ : ℕ} (hτ : 3 < τ) (hmod : τ % 3 = 0) {t : Rˣ} (ht : IsPrimitiveRoot (t : R) τ) :
    IsLeast {k : ℕ | 0 < k ∧ burauZeta t ^ k = 1} (2 * τ / 3) := by
  obtain ⟨l, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hl : 2 ≤ l := by omega
  have hdiv : 2 * (3 * l) / 3 = 2 * l := by omega
  rw [hdiv]
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · rw [burauZeta_pow_eq_one_iff_of_isPrimitiveRoot hτ ht (by omega)]
    refine ⟨even_two_mul l, ?_⟩
    rw [show 3 * (2 * l) / 2 = 3 * l by omega]
  · intro m ⟨hm_pos, hm_eq⟩
    rw [burauZeta_pow_eq_one_iff_of_isPrimitiveRoot hτ ht hm_pos] at hm_eq
    rcases hm_eq with ⟨⟨q, rfl⟩, hdvd⟩
    rw [show 3 * (q + q) / 2 = 3 * q by omega] at hdvd
    have hlq : l ∣ q := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hdvd
    have hmul : 2 * l ∣ q + q := by
      rw [← two_mul]
      exact mul_dvd_mul_left 2 hlq
    exact Nat.le_of_dvd hm_pos hmul

/-- When `τ > 3` and `τ ≡ 0 (mod 3)`, `orderOf (burauZeta t) = 2 * τ / 3`. -/
theorem orderOf_burauZeta_of_dvd_three {R : Type*} [CommRing R] [IsDomain R]
    {τ : ℕ} (hτ : 3 < τ) (hmod : τ % 3 = 0) {t : Rˣ} (ht : IsPrimitiveRoot (t : R) τ) :
    orderOf (burauZeta t) = 2 * τ / 3 := by
  have hleast := isLeast_burauZeta_pow_eq_one_of_dvd_three hτ hmod ht
  rw [orderOf_eq_iff hleast.1.1]
  refine ⟨hleast.1.2, fun m hml hm_pos hm_eq ↦ ?_⟩
  exact absurd (hleast.2 ⟨hm_pos, hm_eq⟩) (by omega)

/-- When `τ > 3` and `τ ≡ 1` or `2 (mod 3)`, `2 * τ` is the least positive exponent `k` satisfying
`burauZeta t ^ k = 1`. -/
theorem isLeast_burauZeta_pow_eq_one_of_not_dvd_three {R : Type*} [CommRing R] [IsDomain R]
    {τ : ℕ} (hτ : 3 < τ) (hmod : τ % 3 = 1 ∨ τ % 3 = 2) {t : Rˣ}
    (ht : IsPrimitiveRoot (t : R) τ) :
    IsLeast {k : ℕ | 0 < k ∧ burauZeta t ^ k = 1} (2 * τ) := by
  refine ⟨⟨by omega, burauZeta_pow_two_mul_eq_one_of_isPrimitiveRoot hτ ht⟩, ?_⟩
  intro m ⟨hm_pos, hm_eq⟩
  rw [burauZeta_pow_eq_one_iff_of_isPrimitiveRoot hτ ht hm_pos] at hm_eq
  rcases hm_eq with ⟨⟨q, rfl⟩, hdvd⟩
  rw [show 3 * (q + q) / 2 = 3 * q by omega] at hdvd
  have hcop : Nat.Coprime τ 3 := by
    refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr ?_ |>.symm
    omega
  have hτq : τ ∣ q := hcop.dvd_of_dvd_mul_left hdvd
  have hmul : 2 * τ ∣ q + q := by
    rw [← two_mul]
    exact mul_dvd_mul_left 2 hτq
  exact Nat.le_of_dvd hm_pos hmul

/-- When `τ > 3` and `τ ≡ 1` or `2 (mod 3)`, `orderOf (burauZeta t) = 2 * τ`. -/
theorem orderOf_burauZeta_of_not_dvd_three {R : Type*} [CommRing R] [IsDomain R]
    {τ : ℕ} (hτ : 3 < τ) (hmod : τ % 3 = 1 ∨ τ % 3 = 2) {t : Rˣ}
    (ht : IsPrimitiveRoot (t : R) τ) :
    orderOf (burauZeta t) = 2 * τ := by
  have hleast := isLeast_burauZeta_pow_eq_one_of_not_dvd_three hτ hmod ht
  rw [orderOf_eq_iff hleast.1.1]
  refine ⟨hleast.1.2, fun m hml hm_pos hm_eq ↦ ?_⟩
  exact absurd (hleast.2 ⟨hm_pos, hm_eq⟩) (by omega)

/-- Combined minimal-exponent theorem for `t = exp (2 * π * I / τ)` (`τ > 3`): the least positive
power `k` with `burauZeta (expRootUnit τ) ^ k = 1` is `2 * τ / 3` if `τ % 3 = 0`, and `2 * τ`
otherwise. -/
theorem isLeast_burauZeta_expRootUnit_pow_eq_one {τ : ℕ} (hτ : 3 < τ) :
    IsLeast {k : ℕ | 0 < k ∧ burauZeta (expRootUnit τ) ^ k = 1}
      (if τ % 3 = 0 then 2 * τ / 3 else 2 * τ) := by
  split_ifs with hmod
  · exact isLeast_burauZeta_pow_eq_one_of_dvd_three hτ hmod
      (isPrimitiveRoot_expRootUnit (by omega))
  · exact isLeast_burauZeta_pow_eq_one_of_not_dvd_three hτ (by omega)
      (isPrimitiveRoot_expRootUnit (by omega))

/-- Exact group order of `burauZeta (expRootUnit τ)` for `τ > 3`. -/
theorem orderOf_burauZeta_expRootUnit {τ : ℕ} (hτ : 3 < τ) :
    orderOf (burauZeta (expRootUnit τ)) = if τ % 3 = 0 then 2 * τ / 3 else 2 * τ := by
  split_ifs with hmod
  · exact orderOf_burauZeta_of_dvd_three hτ hmod (isPrimitiveRoot_expRootUnit (by omega))
  · exact orderOf_burauZeta_of_not_dvd_three hτ (by omega)
      (isPrimitiveRoot_expRootUnit (by omega))

private lemma burauCoeffPoly_three_mul_sub_two (m : ℕ) (hm : 1 ≤ m) :
    burauCoeffPoly (3 * m - 2) =
      (1 - Polynomial.X) * ∑ j ∈ Finset.range m, Polynomial.X ^ (3 * j) := by
  have hΦ : Polynomial.cyclotomic 3 ℤ ≠ 0 := Polynomial.cyclotomic_ne_zero 3 ℤ
  refine mul_right_cancel₀ hΦ ?_
  rw [burauCoeffPoly_mul_cyclotomic_three_one_mod (by omega : (3 * m - 2) % 3 = 1),
    show 3 * m - 2 + 2 = 3 * m by omega, mul_assoc,
    mul_comm (∑ j ∈ Finset.range m, (Polynomial.X : ℤ[X]) ^ (3 * j)), ← mul_assoc]
  have hfac : (1 - Polynomial.X : ℤ[X]) * Polynomial.cyclotomic 3 ℤ = 1 - Polynomial.X ^ 3 := by
    rw [Polynomial.cyclotomic_three]
    ring
  have hsum : (∑ j ∈ Finset.range m, (Polynomial.X : ℤ[X]) ^ (3 * j)) * (1 - Polynomial.X ^ 3) =
      1 - Polynomial.X ^ (3 * m) := by
    have hpow : ∀ j, (Polynomial.X : ℤ[X]) ^ (3 * j) = (Polynomial.X ^ 3 : ℤ[X]) ^ j := fun j ↦ by
      rw [← pow_mul]
    simp_rw [hpow]
    rw [geom_sum_mul_neg, ← pow_mul]
  rw [hfac, mul_comm (1 - Polynomial.X ^ 3), hsum]

/-- Sharpness of `3 < τ`: at the primitive cube root of unity `t = exp (2 * π * I / 3)`, no
positive integer power of `burauZeta (expRootUnit 3)` equals the identity matrix. -/
theorem burauZeta_expRootUnit_three_pow_ne_one {k : ℕ} (hk : 0 < k) :
    burauZeta (expRootUnit 3) ^ k ≠ 1 := by
  by_cases heven : Even k
  · obtain ⟨m, rfl⟩ := heven
    have hm_eq : m + m = 2 * m := (two_mul m).symm
    rw [hm_eq]
    have hm : 1 ≤ m := by omega
    intro h
    have h01 := congrArg (fun g : GL (Fin 3) ℂ ↦ (g : Matrix (Fin 3) (Fin 3) ℂ) 0 1) h
    rw [coe_burauZeta_pow_even (expRootUnit 3) (by omega) (even_two_mul m),
      burauZetaEvenMatrix_01, show 3 * (2 * m) / 2 = 3 * m by omega,
      burauCoeffPoly_three_mul_sub_two m hm, Units.val_one, Matrix.one_apply_ne (by decide)]
      at h01
    have hprim : IsPrimitiveRoot (expRootUnit 3 : ℂ) 3 :=
      isPrimitiveRoot_expRootUnit (by decide)
    have ht3 : (expRootUnit 3 : ℂ) ^ 3 = 1 := hprim.pow_eq_one
    have hsum : (∑ j ∈ Finset.range m, (expRootUnit 3 : ℂ) ^ (3 * j)) = (m : ℂ) := by
      calc
        ∑ j ∈ Finset.range m, (expRootUnit 3 : ℂ) ^ (3 * j)
          = ∑ j ∈ Finset.range m, ((expRootUnit 3 : ℂ) ^ 3) ^ j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_mul]
        _ = ∑ _j ∈ Finset.range m, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [ht3, one_pow]
        _ = (m : ℂ) := by simp
    simp only [map_mul, map_sub, map_one, Polynomial.aeval_X, map_sum, map_pow] at h01
    rw [hsum] at h01
    have hne0 : (expRootUnit 3 : ℂ) ≠ 0 := (expRootUnit 3).ne_zero
    have hne1 : 1 - (expRootUnit 3 : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (hprim.ne_one (by decide)).symm
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hne0 (mul_ne_zero hne1 hm0) h01
  · exact burauZeta_pow_odd_ne_one (expRootUnit 3) (Nat.not_even_iff_odd.mp heven)

end MinimalPeriodicity

/-! ### 4. Unfaithfulness on `B_3` and Generalization to `B_n` (`n ≥ 3`) -/

section Unfaithfulness

/-- The exponent sum of `zetaBraid` is `3`. -/
theorem toAdd_exponentSum_zetaBraid :
    Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) zetaBraid) = 3 := by
  have hs0 : ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) (BraidGroup.sigma 0) =
      Multiplicative.ofAdd 1 := BraidGroup.exponentSum_sigma 0
  have hs1 : ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) (BraidGroup.sigma 1) =
      Multiplicative.ofAdd 1 := BraidGroup.exponentSum_sigma 1
  simp [zetaBraid_def, map_mul, hs0, hs1, toAdd_mul]

/-- Every positive power `zetaBraid ^ k` (`k ≠ 0`) is nontrivial in `BraidGroup 3`. -/
theorem zetaBraid_pow_ne_one {k : ℕ} (hk : k ≠ 0) : zetaBraid ^ k ≠ 1 := by
  intro h
  have hexp := congrArg (fun b ↦ Multiplicative.toAdd (ArtinGroup.exponentSum _ b)) h
  rw [map_pow, toAdd_pow, toAdd_exponentSum_zetaBraid, map_one, toAdd_one, nsmul_eq_mul] at hexp
  omega

/-- Every nonzero integer power `zetaBraid ^ k` (`k ≠ 0`) is nontrivial in `BraidGroup 3`. -/
theorem zetaBraid_zpow_ne_one {k : ℤ} (hk : k ≠ 0) : zetaBraid ^ k ≠ 1 := by
  intro h
  have hexp := congrArg (fun b ↦ Multiplicative.toAdd (ArtinGroup.exponentSum _ b)) h
  rw [map_zpow, toAdd_zpow, toAdd_exponentSum_zetaBraid, map_one, toAdd_one, smul_eq_mul] at hexp
  omega

/-- Over any integral domain, the unreduced Burau representation `burau 3 t` is unfaithful
at every primitive `τ`-th root of unity with `τ > 3`. -/
theorem not_injective_burau_three_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    {τ : ℕ} (hτ : 3 < τ) {t : Rˣ} (ht : IsPrimitiveRoot (t : R) τ) :
    ¬ Function.Injective (burau 3 t) := by
  intro hinj
  have h1 : burau 3 t (zetaBraid ^ (2 * τ)) = burau 3 t 1 := by
    rw [map_pow, ← burauZeta_def, burauZeta_pow_two_mul_eq_one_of_isPrimitiveRoot hτ ht, map_one]
  exact zetaBraid_pow_ne_one (by omega : 2 * τ ≠ 0) (hinj h1)

/-- At `t = exp (2 * π * I / τ)` with `τ > 3`, `burau 3 (expRootUnit τ)` is unfaithful. -/
theorem not_injective_burau_three_expRootUnit {τ : ℕ} (hτ : 3 < τ) :
    ¬ Function.Injective (burau 3 (expRootUnit τ)) :=
  not_injective_burau_three_of_isPrimitiveRoot hτ (isPrimitiveRoot_expRootUnit (by omega))

/-- Over any integral domain, `(burau 3 t).ker` is nontrivial at any primitive `τ`-th root of
unity with `τ > 3`. -/
theorem nontrivial_ker_burau_three_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    {τ : ℕ} (hτ : 3 < τ) {t : Rˣ} (ht : IsPrimitiveRoot (t : R) τ) :
    (burau 3 t).ker ≠ ⊥ := by
  intro hbot
  exact not_injective_burau_three_of_isPrimitiveRoot hτ ht
    ((MonoidHom.ker_eq_bot_iff (burau 3 t)).mp hbot)

/-- The braid element `σ_i σ_{i+1} σ_i` in `BraidGroup n` (`0`-indexed, `i + 3 ≤ n`). -/
@[expose] def midZetaBraid {n : ℕ} (i : ℕ) (hi : i + 3 ≤ n) : BraidGroup n :=
  BraidGroup.sigma ⟨i, by omega⟩ * BraidGroup.sigma ⟨i + 1, by omega⟩ *
    BraidGroup.sigma ⟨i, by omega⟩

/-- Defining equation for `midZetaBraid`. -/
theorem midZetaBraid_def {n : ℕ} (i : ℕ) (hi : i + 3 ≤ n) :
    midZetaBraid i hi =
      BraidGroup.sigma ⟨i, by omega⟩ * BraidGroup.sigma ⟨i + 1, by omega⟩ *
        BraidGroup.sigma ⟨i, by omega⟩ :=
  rfl

/-- Canonical embedding `BraidGroup 3 →* BraidGroup n` placing the three strands on `{i, i+1, i+2}`
for `i + 3 ≤ n`. -/
@[expose] def embedMidBraid {n : ℕ} (i : ℕ) (hi : i + 3 ≤ n) : BraidGroup 3 →* BraidGroup n :=
  BraidGroup.lift (n := 3)
    (fun j : Fin 2 ↦ BraidGroup.sigma (n := n) ⟨i + j, by omega⟩)
    (fun {j k} h ↦ by
      exfalso
      fin_cases j <;> fin_cases k <;> simp at h)
    (fun {j k} h ↦ by
      fin_cases j <;> fin_cases k
      · simp at h
      · exact BraidGroup.sigma_braid (n := n) (Or.inl (by simp))
      · exact BraidGroup.sigma_braid (n := n) (Or.inr (by simp))
      · simp at h)

/-- On `BraidGroup.sigma j`, `embedMidBraid i hi` returns `BraidGroup.sigma ⟨i + j, _⟩`. -/
@[simp, grind =]
theorem embedMidBraid_sigma {n : ℕ} (i : ℕ) (hi : i + 3 ≤ n) (j : Fin 2) :
    embedMidBraid i hi (BraidGroup.sigma j) = BraidGroup.sigma (n := n) ⟨i + j, by omega⟩ :=
  BraidGroup.lift_sigma (n := 3) _ _ _ j

/-- `embedMidBraid i hi` maps `zetaBraid` to `midZetaBraid i hi`. -/
@[simp, grind =]
theorem embedMidBraid_zetaBraid {n : ℕ} (i : ℕ) (hi : i + 3 ≤ n) :
    embedMidBraid i hi zetaBraid = midZetaBraid i hi := by
  rw [zetaBraid_def, map_mul, map_mul, embedMidBraid_sigma, embedMidBraid_sigma,
    midZetaBraid_def]
  rfl

/-- `embedMidBraid i hi` preserves exponent sums, so `midZetaBraid i hi ^ k ≠ 1` for `k ≠ 0`. -/
theorem midZetaBraid_pow_ne_one {n : ℕ} (i : ℕ) (hi : i + 3 ≤ n) {k : ℕ} (hk : k ≠ 0) :
    midZetaBraid i hi ^ k ≠ 1 := by
  intro h
  have hexp := congrArg (fun b ↦ Multiplicative.toAdd (ArtinGroup.exponentSum _ b)) h
  have hs0 : ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))
      (BraidGroup.sigma (n := n) ⟨i, by omega⟩) = Multiplicative.ofAdd 1 :=
    BraidGroup.exponentSum_sigma _
  have hs1 : ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))
      (BraidGroup.sigma (n := n) ⟨i + 1, by omega⟩) = Multiplicative.ofAdd 1 :=
    BraidGroup.exponentSum_sigma _
  simp only [midZetaBraid_def, map_pow, toAdd_pow, map_mul, toAdd_mul, hs0, hs1, toAdd_ofAdd,
    map_one, toAdd_one, nsmul_eq_mul] at hexp
  omega

/-- Segmented block matrix `I_i ⊕ M ⊕ I_{n-(i+3)}` of size `n × n`. -/
@[expose] def blockMidMatrix {R : Type*} [Zero R] [One R] (n i : ℕ)
    (M : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b : Fin n ↦
    if ha : i ≤ (a : ℕ) ∧ (a : ℕ) < i + 3 then
      if hb : i ≤ (b : ℕ) ∧ (b : ℕ) < i + 3 then
        M ⟨(a : ℕ) - i, by omega⟩ ⟨(b : ℕ) - i, by omega⟩
      else 0
    else if a = b then 1 else 0

/-- Defining equation for `blockMidMatrix`. -/
theorem blockMidMatrix_def {R : Type*} [Zero R] [One R] (n i : ℕ)
    (M : Matrix (Fin 3) (Fin 3) R) :
    blockMidMatrix n i M =
      Matrix.of fun a b : Fin n ↦
        if ha : i ≤ (a : ℕ) ∧ (a : ℕ) < i + 3 then
          if hb : i ≤ (b : ℕ) ∧ (b : ℕ) < i + 3 then
            M ⟨(a : ℕ) - i, by omega⟩ ⟨(b : ℕ) - i, by omega⟩
          else 0
        else if a = b then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `blockMidMatrix`. -/
@[simp, grind =]
theorem blockMidMatrix_apply {R : Type*} [Zero R] [One R] (n i : ℕ)
    (M : Matrix (Fin 3) (Fin 3) R) (a b : Fin n) :
    blockMidMatrix n i M a b =
      if ha : i ≤ (a : ℕ) ∧ (a : ℕ) < i + 3 then
        if hb : i ≤ (b : ℕ) ∧ (b : ℕ) < i + 3 then
          M ⟨(a : ℕ) - i, by omega⟩ ⟨(b : ℕ) - i, by omega⟩
        else 0
      else if a = b then 1 else 0 :=
  rfl

/-- `blockMidMatrix n i` sends the `3 × 3` identity matrix to the `n × n` identity matrix. -/
@[simp]
theorem blockMidMatrix_one {R : Type*} [Zero R] [One R] (n i : ℕ) :
    blockMidMatrix n i (1 : Matrix (Fin 3) (Fin 3) R) = (1 : Matrix (Fin n) (Fin n) R) := by
  refine Matrix.ext fun a b ↦ ?_
  rw [blockMidMatrix_apply, Matrix.one_apply]
  by_cases ha : i ≤ (a : ℕ) ∧ (a : ℕ) < i + 3
  · rw [dite_eq_left ha]
    by_cases hb : i ≤ (b : ℕ) ∧ (b : ℕ) < i + 3
    · rw [dite_eq_left hb]
      have heq : (⟨(a : ℕ) - i, by omega⟩ : Fin 3) = ⟨(b : ℕ) - i, by omega⟩ ↔ a = b := by
        simp only [Fin.ext_iff]
        omega
      simp only [Matrix.one_apply, heq]
    · rw [dite_eq_right hb]
      have hne : a ≠ b := by
        intro h
        subst h
        exact hb ha
      simp [hne]
  · rw [dite_eq_right ha]

private lemma sum_fin_mid_three {R : Type*} [AddCommMonoid R] {n i : ℕ} (hi : i + 3 ≤ n)
    (f : Fin n → R) (hf : ∀ x : Fin n, ¬ (i ≤ (x : ℕ) ∧ (x : ℕ) < i + 3) → f x = 0) :
    ∑ x : Fin n, f x =
      f ⟨i, by omega⟩ + f ⟨i + 1, by omega⟩ + f ⟨i + 2, by omega⟩ := by
  let x0 : Fin n := ⟨i, by omega⟩
  let x1 : Fin n := ⟨i + 1, by omega⟩
  let x2 : Fin n := ⟨i + 2, by omega⟩
  have h01 : x0 ≠ x1 := by simp [Fin.ext_iff, x0, x1]
  have h02 : x0 ≠ x2 := by simp [Fin.ext_iff, x0, x2]
  have h12 : x1 ≠ x2 := by simp [Fin.ext_iff, x1, x2]
  have hsub : ({x0, x1, x2} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton, ← add_assoc]
  · intro x _ hx
    apply hf
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, x0, x1, x2] at hx
    omega

/-- Segmented block multiplication law `(I_i ⊕ M ⊕ I_m) * (I_i ⊕ N ⊕ I_m) = I_i ⊕ (M * N) ⊕ I_m`.
-/
theorem blockMidMatrix_mul {R : Type*} [Semiring R] {n : ℕ} (i : ℕ) (hi : i + 3 ≤ n)
    (M N : Matrix (Fin 3) (Fin 3) R) :
    blockMidMatrix n i M * blockMidMatrix n i N = blockMidMatrix n i (M * N) := by
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.mul_apply, blockMidMatrix_apply]
  by_cases ha : i ≤ (a : ℕ) ∧ (a : ℕ) < i + 3
  · rw [dite_eq_left ha]
    have hzero : ∀ x : Fin n, ¬ (i ≤ (x : ℕ) ∧ (x : ℕ) < i + 3) →
        blockMidMatrix n i M a x * blockMidMatrix n i N x b = 0 := by
      intro x hx
      simp [blockMidMatrix_apply, ha, hx]
    rw [sum_fin_mid_three hi _ hzero]
    by_cases hb : i ≤ (b : ℕ) ∧ (b : ℕ) < i + 3
    · rw [dite_eq_left hb, Matrix.mul_apply, Fin.sum_univ_three]
      simp [blockMidMatrix_apply, ha, hb]
    · rw [dite_eq_right hb]
      simp [blockMidMatrix_apply, ha, hb]
  · rw [dite_eq_right ha]
    rw [Finset.sum_eq_single a]
    · simp [blockMidMatrix_apply, ha]
    · intro x _ hxa
      simp [blockMidMatrix_apply, ha, hxa.symm]
    · intro ha_mem
      exact absurd (Finset.mem_univ a) ha_mem

/-- The segmented block matrix embedding `blockMidMatrix n i` matches
`burau n t (embedMidBraid i hi b)` for every `3`-strand braid `b`. -/
theorem coe_burau_embedMidBraid {R : Type*} [CommRing R] {n : ℕ} (t : Rˣ) (i : ℕ)
    (hi : i + 3 ≤ n) (b : BraidGroup 3) :
    (burau n t (embedMidBraid i hi b) : Matrix (Fin n) (Fin n) R) =
      blockMidMatrix n i (burau 3 t b : Matrix (Fin 3) (Fin 3) R) := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma j =>
    rw [embedMidBraid_sigma, burau_sigma, burau_sigma, coe_burauGL, coe_burauGL]
    refine Matrix.ext fun a b ↦ ?_
    rw [blockMidMatrix_apply]
    have hj_lt : (j : ℕ) < 2 := j.isLt
    have hs_n : BraidGroup.strand (n := n) ⟨i + j, by omega⟩ = ⟨i + j, by omega⟩ :=
      Fin.ext (by simp)
    have hss_n : BraidGroup.strandSucc (n := n) ⟨i + j, by omega⟩ = ⟨i + j + 1, by omega⟩ :=
      Fin.ext (by simp)
    have hs_3 : BraidGroup.strand (n := 3) j = ⟨j, by omega⟩ := Fin.ext (by simp)
    have hss_3 : BraidGroup.strandSucc (n := 3) j = ⟨j + 1, by omega⟩ := Fin.ext (by simp)
    by_cases ha : i ≤ (a : ℕ) ∧ (a : ℕ) < i + 3
    · rw [dite_eq_left ha]
      by_cases hb : i ≤ (b : ℕ) ∧ (b : ℕ) < i + 3
      · rw [dite_eq_left hb, burauMatrix_apply, burauMatrix_apply, burauCol_apply, burauRow_apply,
          burauCol_apply, burauRow_apply, hs_n, hss_n, hs_3, hss_3]
        simp only [Fin.ext_iff]
        have h1 : ((a : ℕ) = (b : ℕ)) ↔ ((a : ℕ) - i = (b : ℕ) - i) := by omega
        have h2 : ((a : ℕ) = i + (j : ℕ)) ↔ ((a : ℕ) - i = (j : ℕ)) := by omega
        have h3 : ((a : ℕ) = i + (j : ℕ) + 1) ↔ ((a : ℕ) - i = (j : ℕ) + 1) := by omega
        have h4 : ((b : ℕ) = i + (j : ℕ)) ↔ ((b : ℕ) - i = (j : ℕ)) := by omega
        have h5 : ((b : ℕ) = i + (j : ℕ) + 1) ↔ ((b : ℕ) - i = (j : ℕ) + 1) := by omega
        simp [h1, h2, h3, h4, h5]
      · rw [dite_eq_right hb, burauMatrix_apply, burauRow_apply, hs_n, hss_n]
        have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
        have hb1 : b ≠ ⟨i + j, by omega⟩ := fun h ↦ by
          simp only [Fin.ext_iff] at h
          omega
        have hb2 : b ≠ ⟨i + j + 1, by omega⟩ := fun h ↦ by
          simp only [Fin.ext_iff] at h
          omega
        simp [hab, hb1, hb2]
    · rw [dite_eq_right ha]
      have ha1 : a ≠ BraidGroup.strand (n := n) ⟨i + j, by omega⟩ := by
        intro h
        apply ha
        simp only [hs_n, Fin.ext_iff] at h
        omega
      have ha2 : a ≠ BraidGroup.strandSucc (n := n) ⟨i + j, by omega⟩ := by
        intro h
        apply ha
        simp only [hss_n, Fin.ext_iff] at h
        omega
      exact burauMatrix_apply_of_ne (t : R) ⟨i + j, by omega⟩ ha1 ha2 b
  | one =>
    simp only [map_one, Units.val_one, blockMidMatrix_one]
  | mul b₁ b₂ hb₁ hb₂ =>
    rw [map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul, hb₁, hb₂,
      blockMidMatrix_mul i hi]
  | inv b hb =>
    have hYX : (burau n t (embedMidBraid i hi b) : Matrix (Fin n) (Fin n) R) *
        (burau n t (embedMidBraid i hi b⁻¹) : Matrix (Fin n) (Fin n) R) = 1 := by
      rw [← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, Units.val_one]
    have hBY : blockMidMatrix n i ((burau 3 t b⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) *
        (burau n t (embedMidBraid i hi b) : Matrix (Fin n) (Fin n) R) = 1 := by
      rw [hb, blockMidMatrix_mul i hi, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
        Units.val_one, blockMidMatrix_one]
    calc
      (burau n t (embedMidBraid i hi b⁻¹) : Matrix (Fin n) (Fin n) R)
        = 1 * (burau n t (embedMidBraid i hi b⁻¹) : Matrix (Fin n) (Fin n) R) :=
          (Matrix.one_mul _).symm
      _ = (blockMidMatrix n i ((burau 3 t b⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) *
            (burau n t (embedMidBraid i hi b) : Matrix (Fin n) (Fin n) R)) *
            (burau n t (embedMidBraid i hi b⁻¹) : Matrix (Fin n) (Fin n) R) := by rw [hBY]
      _ = blockMidMatrix n i ((burau 3 t b⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) *
            ((burau n t (embedMidBraid i hi b) : Matrix (Fin n) (Fin n) R) *
              (burau n t (embedMidBraid i hi b⁻¹) : Matrix (Fin n) (Fin n) R)) :=
          Matrix.mul_assoc _ _ _
      _ = blockMidMatrix n i ((burau 3 t b⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) := by
          rw [hYX, Matrix.mul_one]

/-- Segmented block matrix form of `burau n t (midZetaBraid i hi ^ k)` for all `k : ℕ`. -/
theorem coe_burau_midZetaBraid_pow {R : Type*} [CommRing R] {n : ℕ} (t : Rˣ) (i : ℕ)
    (hi : i + 3 ≤ n) (k : ℕ) :
    (burau n t (midZetaBraid i hi ^ k) : Matrix (Fin n) (Fin n) R) =
      blockMidMatrix n i ((burauZeta t ^ k : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) := by
  rw [← embedMidBraid_zetaBraid i hi, ← map_pow, coe_burau_embedMidBraid, map_pow, ← burauZeta_def]

/-- For every `n ≥ 3`, `τ > 3`, and primitive `τ`-th root of unity `t : Rˣ` over an integral
domain `R`, the unreduced Burau representation `burau n t` is unfaithful. -/
theorem not_injective_burau_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (hn : 3 ≤ n) {τ : ℕ} (hτ : 3 < τ) {t : Rˣ} (ht : IsPrimitiveRoot (t : R) τ) :
    ¬ Function.Injective (burau n t) := by
  intro hinj
  have h1 : burau n t (midZetaBraid 0 hn ^ (2 * τ)) = burau n t 1 := by
    apply Units.ext
    rw [coe_burau_midZetaBraid_pow, burauZeta_pow_two_mul_eq_one_of_isPrimitiveRoot hτ ht,
      Units.val_one, blockMidMatrix_one, map_one, Units.val_one]
  exact midZetaBraid_pow_ne_one 0 hn (by omega : 2 * τ ≠ 0) (hinj h1)

/-- For every `n ≥ 3` and `τ > 3`, `burau n (expRootUnit τ)` over `ℂ` is unfaithful. -/
theorem not_injective_burau_expRootUnit {n : ℕ} (hn : 3 ≤ n) {τ : ℕ} (hτ : 3 < τ) :
    ¬ Function.Injective (burau n (expRootUnit τ)) :=
  not_injective_burau_of_isPrimitiveRoot hn hτ (isPrimitiveRoot_expRootUnit (by omega))

/-- For every `n ≥ 3`, `τ > 3`, and primitive `τ`-th root of unity `t : Rˣ` over an integral
domain `R`, `(burau n t).ker ≠ ⊥` with explicit nontrivial witness `midZetaBraid 0 hn ^ (2 * τ)`.
-/
theorem nontrivial_ker_burau_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (hn : 3 ≤ n) {τ : ℕ} (hτ : 3 < τ) {t : Rˣ} (ht : IsPrimitiveRoot (t : R) τ) :
    (burau n t).ker ≠ ⊥ := by
  intro hbot
  exact not_injective_burau_of_isPrimitiveRoot hn hτ ht
    ((MonoidHom.ker_eq_bot_iff (burau n t)).mp hbot)

end Unfaithfulness

end Papers.arxiv_1712_07527
