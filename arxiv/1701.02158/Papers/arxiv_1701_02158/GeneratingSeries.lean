module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilmaz Simsek, "Combinatorial applications of the special numbers and polynomials",
arXiv:1701.02158v1 (2017-01-09; published in Filomat 32 (2018), no. 20, 6869–6877,
DOI: 10.2298/FIL1820869S), https://arxiv.org/abs/1701.02158. Original paper copyright (c) 2017
Yilmaz Simsek, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
public import Papers.arxiv_1701_02158.Rainville

/-!
# Formal Exponential Generating Series for Section 1 Special Numbers and Polynomials

This module defines and develops the formal exponential generating series over an arbitrary
commutative $\mathbb{Q}$-algebra $R$ from Section 1 of Yilmaz Simsek, *"Combinatorial
applications of the special numbers and polynomials"* (`arXiv:1701.02158v1`):

- `apostolEulerGenSeries`: first-kind Apostol--Euler polynomial series
  $F_{P1}(X, x; k, \lambda) = (2 / (\lambda e^X + 1))^k e^{x X}$.
- `apostolEulerNegGenSeries`: negative-order Apostol--Euler polynomial series
  $F_{P1}(X, x; -k, \lambda) = ((\lambda e^X + 1) / 2)^k e^{x X}$.
- `secondEulerNegSeries` and `secondEulerSeries`: second-kind Euler series
  $F_{E2}(X, k) = (\cosh X)^k$ and its integer-order extension.
- `lambdaStirlingSecondSeries`: $\lambda$-Stirling series
  $F_S(X, v; \lambda) = (\lambda e^X - 1)^v / v!$.
- `lambdaArraySeries`: $\lambda$-array polynomial series
  $F_A(X, x, v; \lambda) = F_S(X, v; \lambda)\, e^{x X}$.
- `centralFactorialTSeries`: central factorial series
  $F_T(X, k) = \frac{1}{(2k)!} (e^X + e^{-X} - 2)^k$, bridged to
  `PowerSeries.centralFactorialSecondSeries R (2 * k)`.
- `y1Series` and `y2Series`: generating series $F_{y_1}(X, k; \lambda)$ and
  $F_{y_2}(X, k; \lambda)$.

## Source correspondence

- Eq. (1.1) (`arXiv:1701.02158v1`, Section 1): `apostolEulerGenSeries`,
  `apostolEulerNegGenSeries`.
- Eq. (1.2) (`arXiv:1701.02158v1`, Section 1): `secondEulerNegSeries`, `secondEulerSeries`.
- Eqs. (1.3), (1.4) (`arXiv:1701.02158v1`, Section 1):
  `lambdaStirlingSecondSeries`, `lambdaArraySeries`.
- Eq. (1.5) (`arXiv:1701.02158v1`, Section 1): `centralFactorialTSeries`.
- Eqs. (1.6), (1.9) (`arXiv:1701.02158v1`, Section 1): `y1Series`, `y2Series`.
-/

public section

namespace Papers.arxiv_1701_02158

open scoped PowerSeries

private lemma inv_factorial_mul_factorial_eq_one {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R) = 1 := by
  rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

section ApostolEuler

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Invertibility criterion for `PowerSeries.C lam * PowerSeries.exp R + 1` in `R⟦X⟧`. -/
theorem isUnit_C_mul_exp_add_one (lam : R) (hlam : IsUnit (lam + 1)) :
    IsUnit (PowerSeries.C lam * PowerSeries.exp R + 1) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_exp, map_one, mul_one]
  exact hlam

private lemma C_mul_exp_add_one_mul_inv (lam : R) (hlam : IsUnit (lam + 1)) :
    (PowerSeries.C lam * PowerSeries.exp R + 1) *
        (((isUnit_C_mul_exp_add_one lam hlam).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 :=
  (isUnit_C_mul_exp_add_one lam hlam).mul_val_inv

/-- Formal exponential generating series
$F_{P1}(X, x; k, \lambda) = (2 / (\lambda e^X + 1))^k e^{x X} \in R\llbracket X \rrbracket$
of the first-kind Apostol--Euler polynomials of order $k \in \mathbb{N}$ over a commutative
$\mathbb{Q}$-algebra $R$, assuming $\lambda + 1$ is a unit in $R$. -/
noncomputable def apostolEulerGenSeries (x : R) (k : ℕ) (lam : R) (hlam : IsUnit (lam + 1)) :
    R⟦X⟧ :=
  (PowerSeries.C (2 : R) *
      (((isUnit_C_mul_exp_add_one lam hlam).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ k *
    PowerSeries.rescale x (PowerSeries.exp R)

/-- Unfolding identity for `apostolEulerGenSeries`. -/
theorem apostolEulerGenSeries_def (x : R) (k : ℕ) (lam : R) (hlam : IsUnit (lam + 1)) :
    apostolEulerGenSeries x k lam hlam =
      (PowerSeries.C (2 : R) *
          (((isUnit_C_mul_exp_add_one lam hlam).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ k *
        PowerSeries.rescale x (PowerSeries.exp R) :=
  (rfl)

/-- Defining functional equation
$(\lambda e^X + 1)^k F_{P1}(X, x; k, \lambda) = 2^k e^{x X}$ for `apostolEulerGenSeries`. -/
theorem exp_mul_add_one_pow_mul_apostolEulerGenSeries (x : R) (k : ℕ) (lam : R)
    (hlam : IsUnit (lam + 1)) :
    (PowerSeries.C lam * PowerSeries.exp R + 1) ^ k * apostolEulerGenSeries x k lam hlam =
      (2 : R⟦X⟧) ^ k * PowerSeries.rescale x (PowerSeries.exp R) := by
  rw [apostolEulerGenSeries_def, ← mul_assoc, ← mul_pow]
  have hinv : (PowerSeries.C lam * PowerSeries.exp R + 1) *
      (PowerSeries.C (2 : R) *
        (((isUnit_C_mul_exp_add_one lam hlam).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = 2 := by
    rw [mul_left_comm, C_mul_exp_add_one_mul_inv lam hlam, mul_one, map_ofNat]
  rw [hinv]

/-- Exponential factorization
$F_{P1}(X, x; k, \lambda) = F_{P1}(X, 0; k, \lambda)\, e^{x X}$. -/
theorem apostolEulerGenSeries_eq_zero_mul_exp (x : R) (k : ℕ) (lam : R)
    (hlam : IsUnit (lam + 1)) :
    apostolEulerGenSeries x k lam hlam =
      apostolEulerGenSeries (0 : R) k lam hlam * PowerSeries.rescale x (PowerSeries.exp R) := by
  simp [apostolEulerGenSeries_def]

/-- Functoriality of `apostolEulerGenSeries` under $\mathbb{Q}$-algebra ring homomorphisms. -/
theorem map_apostolEulerGenSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (x : R) (k : ℕ) (lam : R) (hlam : IsUnit (lam + 1)) :
    PowerSeries.map f (apostolEulerGenSeries x k lam hlam) =
      apostolEulerGenSeries (f x) k (f lam) (by simpa using hlam.map f) := by
  have hu : IsUnit (PowerSeries.C (f lam) * PowerSeries.exp S + 1) :=
    isUnit_C_mul_exp_add_one (f lam) (by simpa using hlam.map f)
  apply (hu.pow k).mul_left_injective
  have hmap : PowerSeries.map f (PowerSeries.C lam * PowerSeries.exp R + 1) =
      PowerSeries.C (f lam) * PowerSeries.exp S + 1 := by
    simp [PowerSeries.map_exp]
  have hres : PowerSeries.map f (PowerSeries.rescale x (PowerSeries.exp R)) =
      PowerSeries.rescale (f x) (PowerSeries.exp S) := by
    ext n
    simp [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      RingHom.map_rat_algebraMap]
  have h1 := exp_mul_add_one_pow_mul_apostolEulerGenSeries x k lam hlam
  have h2 := exp_mul_add_one_pow_mul_apostolEulerGenSeries (f x) k (f lam)
    (by simpa using hlam.map f)
  have hm := congrArg (PowerSeries.map f) h1
  rw [map_mul, map_pow, hmap, map_mul, map_pow, map_ofNat, hres] at hm
  change PowerSeries.map f (apostolEulerGenSeries x k lam hlam) *
      (PowerSeries.C (f lam) * PowerSeries.exp S + 1) ^ k =
    apostolEulerGenSeries (f x) k (f lam) (by simpa using hlam.map f) *
      (PowerSeries.C (f lam) * PowerSeries.exp S + 1) ^ k
  rw [mul_comm _ ((PowerSeries.C (f lam) * PowerSeries.exp S + 1) ^ k),
    mul_comm (apostolEulerGenSeries (f x) k (f lam) _)]
  exact hm.trans h2.symm

/-- Formal exponential generating series
$F_{P1}(X, x; -k, \lambda) = ((\lambda e^X + 1)/2)^k e^{x X} \in R\llbracket X \rrbracket$
of the negative-order first-kind Apostol--Euler polynomials $E_n^{(-k)}(x; \lambda)$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def apostolEulerNegGenSeries (x : R) (k : ℕ) (lam : R) : R⟦X⟧ :=
  (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
      (PowerSeries.C lam * PowerSeries.exp R + 1)) ^ k *
    PowerSeries.rescale x (PowerSeries.exp R)

/-- Unfolding identity for `apostolEulerNegGenSeries`. -/
theorem apostolEulerNegGenSeries_def (x : R) (k : ℕ) (lam : R) :
    apostolEulerNegGenSeries x k lam =
      (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
          (PowerSeries.C lam * PowerSeries.exp R + 1)) ^ k *
        PowerSeries.rescale x (PowerSeries.exp R) :=
  (rfl)

/-- Inverse product identity
$F_{P1}(X, x; k, \lambda)\, F_{P1}(X, y; -k, \lambda) = e^{(x + y) X}$. -/
theorem apostolEulerGenSeries_mul_neg (x y : R) (k : ℕ) (lam : R) (hlam : IsUnit (lam + 1)) :
    apostolEulerGenSeries x k lam hlam * apostolEulerNegGenSeries y k lam =
      PowerSeries.rescale (x + y) (PowerSeries.exp R) := by
  have h2 : PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * PowerSeries.C (2 : R) = 1 := by
    rw [← map_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  have hu : (PowerSeries.C lam * PowerSeries.exp R + 1) *
      (((isUnit_C_mul_exp_add_one lam hlam).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 :=
    C_mul_exp_add_one_mul_inv lam hlam
  have hunit : (PowerSeries.C (2 : R) *
        (((isUnit_C_mul_exp_add_one lam hlam).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
      (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
        (PowerSeries.C lam * PowerSeries.exp R + 1)) = 1 := by
    calc
      (PowerSeries.C (2 : R) *
            (((isUnit_C_mul_exp_add_one lam hlam).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
          (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
            (PowerSeries.C lam * PowerSeries.exp R + 1))
          = (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * PowerSeries.C (2 : R)) *
              ((PowerSeries.C lam * PowerSeries.exp R + 1) *
                (((isUnit_C_mul_exp_add_one lam hlam).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by ring
      _ = 1 * 1 := by rw [h2, hu]
      _ = 1 := one_mul 1
  rw [apostolEulerGenSeries_def, apostolEulerNegGenSeries_def]
  calc
    (PowerSeries.C (2 : R) *
          (((isUnit_C_mul_exp_add_one lam hlam).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ k *
          PowerSeries.rescale x (PowerSeries.exp R) *
        ((PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
            (PowerSeries.C lam * PowerSeries.exp R + 1)) ^ k *
          PowerSeries.rescale y (PowerSeries.exp R))
        = (((PowerSeries.C (2 : R) *
              (((isUnit_C_mul_exp_add_one lam hlam).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ k *
            (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
              (PowerSeries.C lam * PowerSeries.exp R + 1)) ^ k)) *
            (PowerSeries.rescale x (PowerSeries.exp R) *
              PowerSeries.rescale y (PowerSeries.exp R)) := by ring
    _ = ((PowerSeries.C (2 : R) *
            (((isUnit_C_mul_exp_add_one lam hlam).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
            (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
              (PowerSeries.C lam * PowerSeries.exp R + 1))) ^ k *
            (PowerSeries.rescale x (PowerSeries.exp R) *
              PowerSeries.rescale y (PowerSeries.exp R)) := by rw [← mul_pow]
    _ = 1 ^ k * PowerSeries.rescale (x + y) (PowerSeries.exp R) := by
          rw [hunit, PowerSeries.exp_mul_exp_eq_exp_add]
    _ = PowerSeries.rescale (x + y) (PowerSeries.exp R) := by rw [one_pow, one_mul]

/-- Functoriality of `apostolEulerNegGenSeries` under $\mathbb{Q}$-algebra ring homomorphisms. -/
@[simp]
theorem map_apostolEulerNegGenSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (x : R) (k : ℕ) (lam : R) :
    PowerSeries.map f (apostolEulerNegGenSeries x k lam) =
      apostolEulerNegGenSeries (f x) k (f lam) := by
  have hres : PowerSeries.map f (PowerSeries.rescale x (PowerSeries.exp R)) =
      PowerSeries.rescale (f x) (PowerSeries.exp S) := by
    ext n
    simp [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      RingHom.map_rat_algebraMap]
  simp [apostolEulerNegGenSeries_def, PowerSeries.map_exp, hres, RingHom.map_rat_algebraMap]

end ApostolEuler

section SecondEuler

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating series
$F_{E2}(X, k) = \left(\frac{2}{e^X + e^{-X}}\right)^{-k} = (\cosh X)^k \in R\llbracket X \rrbracket$
of the second-kind Euler numbers of negative order $E_n^{*(-k)}$ over a commutative
$\mathbb{Q}$-algebra $R$. -/
noncomputable def secondEulerNegSeries (k : ℕ) : R⟦X⟧ :=
  (PowerSeries.cosh R) ^ k

/-- Integer-order extension of $F_{E2}(X, k) = (2 / (e^X + e^{-X}))^{-k}$ over a commutative
$\mathbb{Q}$-algebra $R$: equals `secondEulerNegSeries R k` for $k \ge 0$ and
`(PowerSeries.euler R) ^ m` for $k = -m < 0$. -/
noncomputable def secondEulerSeries : ℤ → R⟦X⟧
  | Int.ofNat m => (PowerSeries.cosh R) ^ m
  | Int.negSucc m => (PowerSeries.euler R) ^ (m + 1)

variable {R}

/-- Unfolding identity for `secondEulerNegSeries`. -/
theorem secondEulerNegSeries_def (k : ℕ) :
    secondEulerNegSeries R k = (PowerSeries.cosh R) ^ k :=
  (rfl)

/-- Unfolding identity for `secondEulerSeries` at nonnegative integers. -/
@[simp]
theorem secondEulerSeries_natCast (k : ℕ) :
    secondEulerSeries R (k : ℤ) = secondEulerNegSeries R k :=
  (rfl)

/-- Unfolding identity for `secondEulerSeries` at negative integers `-((m + 1 : ℕ) : ℤ)`. -/
theorem secondEulerSeries_neg_succ (m : ℕ) :
    secondEulerSeries R (-((m + 1 : ℕ) : ℤ)) = (PowerSeries.euler R) ^ (m + 1) := by
  rw [show (-((m + 1 : ℕ) : ℤ)) = Int.negSucc m by rfl]
  rfl

/-- Multiplicative inverse law `secondEulerSeries R k * secondEulerSeries R (-k) = 1`. -/
theorem secondEulerSeries_mul_neg (k : ℤ) :
    secondEulerSeries R k * secondEulerSeries R (-k) = 1 := by
  cases k with
  | ofNat m =>
    cases m with
    | zero =>
      rw [show Int.ofNat 0 = (0 : ℤ) from rfl, neg_zero, ← Nat.cast_zero (R := ℤ),
        secondEulerSeries_natCast, secondEulerNegSeries_def, pow_zero, mul_one]
    | succ m =>
      rw [Int.ofNat_eq_natCast, secondEulerSeries_natCast, secondEulerSeries_neg_succ,
        secondEulerNegSeries_def, ← mul_pow, PowerSeries.cosh_mul_euler, one_pow]
  | negSucc m =>
    have heq : -(Int.negSucc m) = ((m + 1 : ℕ) : ℤ) := rfl
    have heq' : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [heq, heq', secondEulerSeries_natCast, secondEulerSeries_neg_succ,
      secondEulerNegSeries_def, ← mul_pow, PowerSeries.euler_mul_cosh, one_pow]

@[simp]
theorem secondEulerNegSeries_zero : secondEulerNegSeries R 0 = 1 := by
  simp [secondEulerNegSeries_def]

@[simp]
theorem secondEulerNegSeries_one : secondEulerNegSeries R 1 = PowerSeries.cosh R := by
  simp [secondEulerNegSeries_def]

/-- Odd-degree coefficients of `secondEulerNegSeries R k` vanish for every `k`. -/
theorem coeff_secondEulerNegSeries_two_mul_add_one (k m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (secondEulerNegSeries R k) = 0 := by
  induction k generalizing m with
  | zero => simp [secondEulerNegSeries_zero]
  | succ k ih =>
    rw [secondEulerNegSeries_def, pow_succ, ← secondEulerNegSeries_def]
    exact coeff_odd_mul_of_both_odd_eq_zero ih (PowerSeries.coeff_cosh_two_mul_add_one R) m

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`secondEulerNegSeries`. -/
@[simp]
theorem map_secondEulerNegSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) :
    PowerSeries.map f (secondEulerNegSeries R k) = secondEulerNegSeries S k := by
  simp [secondEulerNegSeries_def]

end SecondEuler

section LambdaStirlingAndArray

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma exp_pow_eq_rescale_exp' (a : R) (k : ℕ) :
    PowerSeries.rescale a (PowerSeries.exp R) ^ k =
      PowerSeries.rescale ((k : R) * a) (PowerSeries.exp R) := by
  induction k with
  | zero => ext n; cases n <;> simp
  | succ k ih =>
    rw [pow_succ, ih, PowerSeries.exp_mul_exp_eq_exp_add]
    push_cast
    ring_nf

/-- Formal exponential generating series
$F_S(X, v; \lambda) = \frac{(\lambda e^X - 1)^v}{v!} \in R\llbracket X \rrbracket$
of the $\lambda$-Stirling numbers of the second kind over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def lambdaStirlingSecondSeries (v : ℕ) (lam : R) : R⟦X⟧ :=
  algebraMap ℚ R (1 / (v.factorial : ℚ)) • (PowerSeries.C lam * PowerSeries.exp R - 1) ^ v

/-- Unfolding identity for `lambdaStirlingSecondSeries`. -/
theorem lambdaStirlingSecondSeries_def (v : ℕ) (lam : R) :
    lambdaStirlingSecondSeries v lam =
      algebraMap ℚ R (1 / (v.factorial : ℚ)) • (PowerSeries.C lam * PowerSeries.exp R - 1) ^ v :=
  (rfl)

@[simp]
theorem map_lambdaStirlingSecondSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (v : ℕ) (lam : R) :
    PowerSeries.map f (lambdaStirlingSecondSeries v lam) =
      lambdaStirlingSecondSeries v (f lam) := by
  rw [lambdaStirlingSecondSeries_def, lambdaStirlingSecondSeries_def, PowerSeries.smul_eq_C_mul,
    PowerSeries.smul_eq_C_mul, map_mul, map_pow, map_sub, map_mul, map_one, PowerSeries.map_C,
    PowerSeries.map_C, PowerSeries.map_exp, RingHom.map_rat_algebraMap]

/-- Formal exponential generating series
$F_A(X, x, v; \lambda) = \frac{(\lambda e^X - 1)^v}{v!} e^{x X} \in R\llbracket X \rrbracket$
of the $\lambda$-array polynomials $S_v^n(x; \lambda)$ over a commutative $\mathbb{Q}$-algebra
$R$. -/
noncomputable def lambdaArraySeries (x : R) (v : ℕ) (lam : R) : R⟦X⟧ :=
  lambdaStirlingSecondSeries v lam * PowerSeries.rescale x (PowerSeries.exp R)

/-- Unfolding identity for `lambdaArraySeries`. -/
theorem lambdaArraySeries_def (x : R) (v : ℕ) (lam : R) :
    lambdaArraySeries x v lam =
      lambdaStirlingSecondSeries v lam * PowerSeries.rescale x (PowerSeries.exp R) :=
  (rfl)

@[simp]
theorem lambdaArraySeries_zero (v : ℕ) (lam : R) :
    lambdaArraySeries (0 : R) v lam = lambdaStirlingSecondSeries v lam := by
  simp [lambdaArraySeries_def]

@[simp]
theorem map_lambdaArraySeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (x : R) (v : ℕ) (lam : R) :
    PowerSeries.map f (lambdaArraySeries x v lam) = lambdaArraySeries (f x) v (f lam) := by
  have hres : PowerSeries.map f (PowerSeries.rescale x (PowerSeries.exp R)) =
      PowerSeries.rescale (f x) (PowerSeries.exp S) := by
    ext n
    simp [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      RingHom.map_rat_algebraMap]
  simp [lambdaArraySeries_def, hres]

end LambdaStirlingAndArray

section CentralFactorialT

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating series
$F_T(X, k) = \sum_{n=0}^{\infty} T(n, k) \frac{X^{2n}}{(2n)!} \in R\llbracket X \rrbracket$
of the central factorial numbers of the second kind over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def centralFactorialTSeries (k : ℕ) : R⟦X⟧ :=
  PowerSeries.centralFactorialSecondSeries R (2 * k)

variable {R}

/-- Unfolding identity for `centralFactorialTSeries`. -/
theorem centralFactorialTSeries_def (k : ℕ) :
    centralFactorialTSeries R k = PowerSeries.centralFactorialSecondSeries R (2 * k) :=
  (rfl)

/-- Generating identity
$F_T(X, k) = \frac{1}{(2k)!} \left(e^X + e^{-X} - 2\right)^k$ in $R\llbracket X \rrbracket$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem centralFactorialTSeries_eq_pow (k : ℕ) :
    centralFactorialTSeries R k =
      algebraMap ℚ R (1 / ((2 * k).factorial : ℚ)) •
        (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) ^ k := by
  have hsq : (PowerSeries.rescale (algebraMap ℚ R (1 / 2)) (PowerSeries.exp R) -
      PowerSeries.rescale (algebraMap ℚ R (-1 / 2)) (PowerSeries.exp R)) ^ 2 =
      PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2 := by
    have h1 : PowerSeries.rescale (algebraMap ℚ R (1 / 2)) (PowerSeries.exp R) ^ 2 =
        PowerSeries.exp R := by
      rw [exp_pow_eq_rescale_exp']
      have hq : ((2 : ℕ) : R) * algebraMap ℚ R (1 / 2) = 1 := by
        rw [← map_natCast (algebraMap ℚ R) 2, ← map_mul]
        norm_num
      rw [hq, PowerSeries.rescale_one, RingHom.id_apply]
    have h2 : PowerSeries.rescale (algebraMap ℚ R (-1 / 2)) (PowerSeries.exp R) ^ 2 =
        PowerSeries.evalNegHom (PowerSeries.exp R) := by
      rw [exp_pow_eq_rescale_exp']
      have hq : ((2 : ℕ) : R) * algebraMap ℚ R (-1 / 2) = -1 := by
        rw [← map_natCast (algebraMap ℚ R) 2, ← map_mul]
        norm_num
      rw [hq]
      rfl
    have h12 : PowerSeries.rescale (algebraMap ℚ R (1 / 2)) (PowerSeries.exp R) *
        PowerSeries.rescale (algebraMap ℚ R (-1 / 2)) (PowerSeries.exp R) = 1 := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add, ← map_add]
      norm_num
    linear_combination h1 + h2 - 2 * h12
  have hpow := PowerSeries.exp_half_sub_exp_neg_half_pow R (2 * k)
  rw [pow_mul, hsq, ← centralFactorialTSeries_def] at hpow
  rw [hpow, smul_smul, ← map_natCast (algebraMap ℚ R) (2 * k).factorial, ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))), map_one, one_smul]

@[simp]
theorem centralFactorialTSeries_zero : centralFactorialTSeries R 0 = 1 := by
  simp [centralFactorialTSeries_def]

@[simp]
theorem map_centralFactorialTSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (k : ℕ) :
    PowerSeries.map f (centralFactorialTSeries R k) = centralFactorialTSeries S k := by
  simp [centralFactorialTSeries_def]

/-- Odd-degree coefficients of `centralFactorialTSeries R k` vanish. -/
theorem coeff_centralFactorialTSeries_two_mul_add_one (k m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (centralFactorialTSeries R k) = 0 := by
  rw [centralFactorialTSeries_def, PowerSeries.coeff_centralFactorialSecondSeries,
    centralFactorialSecond_eq_zero_of_odd_add (by use m + k; omega), zero_div, map_zero]

end CentralFactorialT

section Y1AndY2

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating series
$F_{y_1}(X, k; \lambda) = \frac{1}{k!} (\lambda e^X + 1)^k \in R\llbracket X \rrbracket$
of the numbers $y_1(n, k; \lambda)$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def y1Series (k : ℕ) (lam : R) : R⟦X⟧ :=
  algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.C lam * PowerSeries.exp R + 1) ^ k

/-- Unfolding identity for `y1Series`. -/
theorem y1Series_def (k : ℕ) (lam : R) :
    y1Series k lam =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.C lam * PowerSeries.exp R + 1) ^ k :=
  (rfl)

@[simp]
theorem map_y1Series {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) (lam : R) :
    PowerSeries.map f (y1Series k lam) = y1Series k (f lam) := by
  rw [y1Series_def, y1Series_def, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul,
    map_pow, map_add, map_mul, map_one, PowerSeries.map_C, PowerSeries.map_C,
    PowerSeries.map_exp, RingHom.map_rat_algebraMap]

/-- Formal exponential generating series
$F_{y_2}(X, k; \lambda) = \frac{1}{(2k)!} (\lambda e^X + \lambda^{-1} e^{-X} + 2)^k \in
R\llbracket X \rrbracket$ of the numbers $y_2(n, k; \lambda)$ over a commutative
$\mathbb{Q}$-algebra $R$, with $\lambda \in R^\times$. -/
noncomputable def y2Series (k : ℕ) (lam : Rˣ) : R⟦X⟧ :=
  algebraMap ℚ R (1 / ((2 * k).factorial : ℚ)) •
    (PowerSeries.C (lam : R) * PowerSeries.exp R +
      PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R) + 2) ^ k

/-- Unfolding identity for `y2Series`. -/
theorem y2Series_def (k : ℕ) (lam : Rˣ) :
    y2Series k lam = algebraMap ℚ R (1 / ((2 * k).factorial : ℚ)) •
      (PowerSeries.C (lam : R) * PowerSeries.exp R +
        PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R) + 2) ^ k :=
  (rfl)

@[simp]
theorem y2Series_zero (lam : Rˣ) : y2Series 0 lam = 1 := by
  simp [y2Series_def]

@[simp]
theorem map_y2Series {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) (lam : Rˣ) :
    PowerSeries.map f (y2Series k lam) = y2Series k (Units.map f.toMonoidHom lam) := by
  rw [y2Series_def, y2Series_def, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul,
    map_pow, map_add, map_add, map_mul, map_mul, map_ofNat, PowerSeries.map_C,
    PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_exp, RingHom.map_rat_algebraMap]
  have hneg : PowerSeries.map f (PowerSeries.evalNegHom (PowerSeries.exp R)) =
      PowerSeries.evalNegHom (PowerSeries.exp S) := by
    ext n
    simp [PowerSeries.evalNegHom, PowerSeries.coeff_map, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, RingHom.map_rat_algebraMap]
  rw [hneg]
  rfl

/-- Symmetry under $X \mapsto -X$ for `y2Series`:
$F_{y_2}(-X, k; \lambda) = F_{y_2}(X, k; \lambda^{-1})$. -/
theorem evalNegHom_y2Series (k : ℕ) (lam : Rˣ) :
    PowerSeries.evalNegHom (y2Series k lam) = y2Series k lam⁻¹ := by
  have hev : PowerSeries.evalNegHom (PowerSeries.evalNegHom (PowerSeries.exp R)) =
      PowerSeries.exp R := by
    ext n
    simp only [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]
    ring_nf
    simp
  have hC : ∀ a : R, PowerSeries.evalNegHom (PowerSeries.C a) = PowerSeries.C a := fun a ↦ by
    ext n
    cases n with
    | zero => simp [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]
    | succ n => simp [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]
  rw [y2Series_def, y2Series_def, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul,
    hC, map_pow, map_add, map_add, map_mul, map_mul, hC, hC, map_ofNat, hev, inv_inv]
  ring_nf

/-- At $\lambda = 1$, every odd-degree coefficient of `y2Series k 1` vanishes. -/
theorem coeff_y2Series_two_mul_add_one_one (k m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (y2Series k (1 : Rˣ)) = 0 := by
  have heven : PowerSeries.evalNegHom (y2Series k (1 : Rˣ)) = y2Series k (1 : Rˣ) := by
    simpa using evalNegHom_y2Series k (1 : Rˣ)
  have hc := congrArg (PowerSeries.coeff (2 * m + 1)) heven
  rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, pow_add, pow_mul, neg_one_sq, one_pow,
    one_mul, pow_one, neg_one_mul] at hc
  have h2 : (2 : R) * PowerSeries.coeff (2 * m + 1) (y2Series k (1 : Rˣ)) = 0 := by
    linear_combination -hc
  have hinv := inv_factorial_mul_factorial_eq_one (R := R) 2
  rw [Nat.factorial_two, Nat.cast_ofNat] at hinv
  calc
    PowerSeries.coeff (2 * m + 1) (y2Series k (1 : Rˣ))
        = algebraMap ℚ R (1 / 2 : ℚ) *
            (2 * PowerSeries.coeff (2 * m + 1) (y2Series k (1 : Rˣ))) := by
          linear_combination -PowerSeries.coeff (2 * m + 1) (y2Series k (1 : Rˣ)) * hinv
    _ = 0 := by rw [h2, mul_zero]

end Y1AndY2

end Papers.arxiv_1701_02158
