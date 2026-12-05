module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilmaz Simsek, "Combinatorial applications of the special numbers and polynomials",
arXiv:1701.02158v1 (2017-01-09; published in Filomat 32 (2018), no. 20, 6869–6877,
DOI: 10.2298/FIL1820869S), https://arxiv.org/abs/1701.02158. Original paper copyright (c) 2017
Yilmaz Simsek, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import Papers.arxiv_1701_02158.GeneratingSeries

/-!
# Special Numbers and Polynomials (Section 1)

This module defines and develops the special numbers and polynomials from Section 1 of Yilmaz
Simsek, *"Combinatorial applications of the special numbers and polynomials"*
(`arXiv:1701.02158v1`), bridged directly to canonical `Mathlib` and `PaperLib` carriers:

- `apostolEulerPoly`, `apostolEulerNum`, `simsekEulerNum`, `apostolEulerNegPoly`,
  `apostolEulerNegNum`: first-kind Apostol--Euler polynomials/numbers (positive and negative order),
  bridged at $k = \lambda = 1$ to `Polynomial.euler`.
- `secondEulerNegNum`: second-kind Euler numbers of negative order $E_n^{*(-k)}$.
- `lambdaStirlingSecond` and `lambdaArrayPoly`: $\lambda$-Stirling numbers of the second kind
  (bridged at $\lambda = 1$ to `Nat.stirlingSecond` and `Finpartition` counts) and
  $\lambda$-array polynomials $S_v^n(x; \lambda)$.
- `centralFactorialT`: central factorial numbers of the second kind $T(n, k)$, bridged to
  `centralFactorialSecond (2 * n) (2 * k)`.
- `y1Num` and `y2Num`: the special number families $y_1(n, k; \lambda)$ and
  $y_2(n, k; \lambda)$.

## Source correspondence

- Eq. (1.1) (`arXiv:1701.02158v1`, Section 1): `apostolEulerPoly`, `apostolEulerNum`,
  `simsekEulerNum`, `apostolEulerPoly_one_one_eq_aeval_euler`, `simsekEulerNum_eq_euler_eval_zero`,
  `apostolEulerNegPoly`, `apostolEulerNegNum`.
- Eq. (1.2) (`arXiv:1701.02158v1`, Section 1): `secondEulerNegNum`,
  `secondEulerNegNum_two_mul_add_one`.
- Eq. (1.3) (`arXiv:1701.02158v1`, Section 1): `lambdaStirlingSecond`,
  `coeff_lambdaStirlingSecondSeries`, `lambdaStirlingSecond_one`,
  `card_finpartition_eq_lambdaStirlingSecond`.
- Eq. (1.4) (`arXiv:1701.02158v1`, Section 1): `lambdaArrayPoly`,
  `lambdaArrayPoly_eq_sum_choose`, `lambdaArrayPoly_eq_alternating_sum`.
- Eq. (1.5) (`arXiv:1701.02158v1`, Section 1): `centralFactorialT`,
  `coeff_centralFactorialTSeries_two_mul`.
- Eqs. (1.6), (1.9) (`arXiv:1701.02158v1`, Section 1): `y1Num`,
  `stirlingSecond_eq_y1Num`, `y2Num`, `y2Num_two_mul_add_one_one`.
-/

public section

namespace Papers.arxiv_1701_02158

open Finset
open scoped PowerSeries

private lemma inv_factorial_mul_factorial_eq_one_sn {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) :
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R) = 1 := by
  rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

private lemma inv_factorial_mul_inv_factorial {n k : ℕ} (hk : k ≤ n) :
    (1 / (k.factorial : ℚ)) * (1 / ((n - k).factorial : ℚ)) =
      (1 / (n.factorial : ℚ)) * (n.choose k : ℚ) := by
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hk0, hnk0, hn0]
  linarith

section ApostolEulerNumbers

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $n$-th first-kind Apostol--Euler polynomial $E_n^{(k)}(x; \lambda)$ of order $k$
evaluated at $x \in R$, defined via the generating series `apostolEulerGenSeries`. -/
noncomputable def apostolEulerPoly (n : ℕ) (x : R) (k : ℕ) (lam : R) (hlam : IsUnit (lam + 1)) :
    R :=
  (n.factorial : R) * PowerSeries.coeff n (apostolEulerGenSeries x k lam hlam)

/-- Unfolding identity for `apostolEulerPoly`. -/
theorem apostolEulerPoly_def (n : ℕ) (x : R) (k : ℕ) (lam : R) (hlam : IsUnit (lam + 1)) :
    apostolEulerPoly n x k lam hlam =
      (n.factorial : R) * PowerSeries.coeff n (apostolEulerGenSeries x k lam hlam) :=
  (rfl)

/-- Coefficient relation
`PowerSeries.coeff n (apostolEulerGenSeries x k lam hlam) = E_n^{(k)}(x; λ) / n!`. -/
theorem coeff_apostolEulerGenSeries (n : ℕ) (x : R) (k : ℕ) (lam : R) (hlam : IsUnit (lam + 1)) :
    PowerSeries.coeff n (apostolEulerGenSeries x k lam hlam) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * apostolEulerPoly n x k lam hlam := by
  rw [apostolEulerPoly_def, ← mul_assoc, inv_factorial_mul_factorial_eq_one_sn, one_mul]

/-- The $n$-th first-kind Apostol--Euler number $E_n^{(k)}(\lambda) = E_n^{(k)}(0; \lambda)$
of order $k$. -/
noncomputable def apostolEulerNum (n k : ℕ) (lam : R) (hlam : IsUnit (lam + 1)) : R :=
  apostolEulerPoly n (0 : R) k lam hlam

/-- Unfolding identity for `apostolEulerNum`. -/
theorem apostolEulerNum_def (n k : ℕ) (lam : R) (hlam : IsUnit (lam + 1)) :
    apostolEulerNum n k lam hlam = apostolEulerPoly n (0 : R) k lam hlam :=
  (rfl)

/-- Simsek's first-kind Euler number $E_n = E_n^{(1)}(1) \in \mathbb{Q}$, generated by
$\frac{2}{e^t + 1} = \sum_{n=0}^{\infty} E_n \frac{t^n}{n!}$. -/
noncomputable def simsekEulerNum (n : ℕ) : ℚ :=
  apostolEulerNum n 1 (1 : ℚ) (by norm_num)

/-- Unfolding identity for `simsekEulerNum`. -/
theorem simsekEulerNum_def (n : ℕ) :
    simsekEulerNum n = apostolEulerNum n 1 (1 : ℚ) (by norm_num) :=
  (rfl)

/-- Bridge to `PaperLib`: for $k = 1$ and $\lambda = 1$, $E_n^{(1)}(x; 1)$ equals
`Polynomial.aeval x (Polynomial.euler n)` in any commutative $\mathbb{Q}$-algebra $R$. -/
theorem apostolEulerPoly_one_one_eq_aeval_euler (n : ℕ) (x : R)
    (h1 : IsUnit ((1 : R) + 1)) :
    apostolEulerPoly n x 1 (1 : R) h1 = Polynomial.aeval x (Polynomial.euler n) := by
  have hu : IsUnit (PowerSeries.exp R + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_exp, map_one]
    simpa using h1
  have hser : apostolEulerGenSeries x 1 (1 : R) h1 = PowerSeries.eulerPoly x := by
    apply hu.mul_left_injective
    have hpow := exp_mul_add_one_pow_mul_apostolEulerGenSeries x 1 (1 : R) h1
    simp only [map_one, one_mul, pow_one] at hpow
    change apostolEulerGenSeries x 1 (1 : R) h1 * (PowerSeries.exp R + 1) =
      PowerSeries.eulerPoly x * (PowerSeries.exp R + 1)
    rw [mul_comm _ (PowerSeries.exp R + 1), mul_comm (PowerSeries.eulerPoly x), hpow,
      PowerSeries.exp_add_one_mul_eulerPoly]
  rw [apostolEulerPoly_def, hser, PowerSeries.coeff_eulerPoly, Algebra.smul_def,
    ← one_div, ← mul_assoc, mul_comm (n.factorial : R), inv_factorial_mul_factorial_eq_one_sn,
    one_mul]

/-- Bridge to `PaperLib`: Simsek's first-kind Euler number $E_n^{(1)}(1)$ equals
`(Polynomial.euler n).eval 0`. -/
theorem simsekEulerNum_eq_euler_eval_zero (n : ℕ) :
    simsekEulerNum n = (Polynomial.euler n).eval 0 := by
  rw [simsekEulerNum_def, apostolEulerNum_def,
    apostolEulerPoly_one_one_eq_aeval_euler n 0 (by norm_num)]
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]

/-- The $n$-th negative-order first-kind Apostol--Euler polynomial $E_n^{(-k)}(x; \lambda)$
evaluated at $x \in R$, defined via `apostolEulerNegGenSeries`. -/
noncomputable def apostolEulerNegPoly (n : ℕ) (x : R) (k : ℕ) (lam : R) : R :=
  (n.factorial : R) * PowerSeries.coeff n (apostolEulerNegGenSeries x k lam)

/-- Unfolding identity for `apostolEulerNegPoly`. -/
theorem apostolEulerNegPoly_def (n : ℕ) (x : R) (k : ℕ) (lam : R) :
    apostolEulerNegPoly n x k lam =
      (n.factorial : R) * PowerSeries.coeff n (apostolEulerNegGenSeries x k lam) :=
  (rfl)

/-- Coefficient relation
`PowerSeries.coeff n (apostolEulerNegGenSeries x k lam) = E_n^{(-k)}(x; λ) / n!`. -/
theorem coeff_apostolEulerNegGenSeries (n : ℕ) (x : R) (k : ℕ) (lam : R) :
    PowerSeries.coeff n (apostolEulerNegGenSeries x k lam) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * apostolEulerNegPoly n x k lam := by
  rw [apostolEulerNegPoly_def, ← mul_assoc, inv_factorial_mul_factorial_eq_one_sn, one_mul]

/-- The $n$-th negative-order first-kind Apostol--Euler number
$E_n^{(-k)}(\lambda) = E_n^{(-k)}(0; \lambda)$. -/
noncomputable def apostolEulerNegNum (n k : ℕ) (lam : R) : R :=
  apostolEulerNegPoly n (0 : R) k lam

/-- Unfolding identity for `apostolEulerNegNum`. -/
theorem apostolEulerNegNum_def (n k : ℕ) (lam : R) :
    apostolEulerNegNum n k lam = apostolEulerNegPoly n (0 : R) k lam :=
  (rfl)

/-- Explicit sum formula for $E_n^{(-k)}(x; \lambda)$:
$E_n^{(-k)}(x; \lambda) = 2^{-k} \sum_{j=0}^{k} \binom{k}{j} \lambda^j (x + j)^n$. -/
theorem apostolEulerNegPoly_eq_sum (n : ℕ) (x : R) (k : ℕ) (lam : R) :
    apostolEulerNegPoly n x k lam =
      algebraMap ℚ R (1 / (2 : ℚ) ^ k) *
        ∑ j ∈ range (k + 1), (k.choose j : R) * lam ^ j * (x + (j : R)) ^ n := by
  rw [apostolEulerNegPoly_def, apostolEulerNegGenSeries_def, mul_pow,
    ← map_pow PowerSeries.C, ← map_pow, add_pow, mul_assoc, Finset.sum_mul, Finset.mul_sum,
    map_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hexpj : ∀ m : ℕ,
      (PowerSeries.exp R) ^ m = PowerSeries.rescale (m : R) (PowerSeries.exp R) := by
    intro m
    induction m with
    | zero => ext s; cases s <;> simp
    | succ m ih =>
      rw [pow_succ, ih]
      nth_rw 2 [← RingHom.id_apply (PowerSeries.exp R)]
      rw [← PowerSeries.rescale_one, PowerSeries.exp_mul_exp_eq_exp_add]
      push_cast
      rfl
  have hres_mul :
      PowerSeries.rescale (j : R) (PowerSeries.exp R) *
          PowerSeries.rescale x (PowerSeries.exp R) =
        PowerSeries.rescale (x + (j : R)) (PowerSeries.exp R) := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, add_comm]
  have hterm :
      PowerSeries.C (algebraMap ℚ R ((1 / 2 : ℚ) ^ k)) *
          ((PowerSeries.C lam * PowerSeries.exp R) ^ j * (1 : R⟦X⟧) ^ (k - j) *
            (k.choose j : R⟦X⟧) * PowerSeries.rescale x (PowerSeries.exp R)) =
        PowerSeries.C (algebraMap ℚ R ((1 / 2 : ℚ) ^ k)) *
          (PowerSeries.C (lam ^ j * (k.choose j : R)) *
            PowerSeries.rescale (x + (j : R)) (PowerSeries.exp R)) := by
    rw [one_pow, mul_one, mul_pow, ← map_pow PowerSeries.C, hexpj j,
      ← map_natCast PowerSeries.C]
    calc
      PowerSeries.C (algebraMap ℚ R ((1 / 2 : ℚ) ^ k)) *
          (PowerSeries.C (lam ^ j) * PowerSeries.rescale (j : R) (PowerSeries.exp R) *
            PowerSeries.C (k.choose j : R) * PowerSeries.rescale x (PowerSeries.exp R))
          = PowerSeries.C (algebraMap ℚ R ((1 / 2 : ℚ) ^ k)) *
              ((PowerSeries.C (lam ^ j) * PowerSeries.C (k.choose j : R)) *
                (PowerSeries.rescale (j : R) (PowerSeries.exp R) *
                  PowerSeries.rescale x (PowerSeries.exp R))) := by ring
      _ = PowerSeries.C (algebraMap ℚ R ((1 / 2 : ℚ) ^ k)) *
            (PowerSeries.C (lam ^ j * (k.choose j : R)) *
              PowerSeries.rescale (x + (j : R)) (PowerSeries.exp R)) := by
            rw [hres_mul, ← map_mul]
  rw [hterm, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, one_div, inv_pow]
  calc
    (n.factorial : R) *
        (algebraMap ℚ R (((2 : ℚ) ^ k)⁻¹) *
          (lam ^ j * (k.choose j : R) *
            ((x + (j : R)) ^ n * algebraMap ℚ R (1 / (n.factorial : ℚ)))))
        = (algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R)) *
            (algebraMap ℚ R (((2 : ℚ) ^ k)⁻¹) *
              ((k.choose j : R) * lam ^ j * (x + (j : R)) ^ n)) := by ring
    _ = algebraMap ℚ R (((2 : ℚ) ^ k)⁻¹) * ((k.choose j : R) * lam ^ j * (x + (j : R)) ^ n) := by
          rw [inv_factorial_mul_factorial_eq_one_sn, one_mul]
    _ = algebraMap ℚ R (1 / (2 : ℚ) ^ k) * ((k.choose j : R) * lam ^ j * (x + (j : R)) ^ n) := by
          rw [one_div]

end ApostolEulerNumbers

section SecondEulerNeg

/-- The $n$-th second-kind Euler number of negative order $E_n^{*(-k)} \in \mathbb{Q}$, generated
by $\left(\frac{2}{e^t + e^{-t}}\right)^{-k} = (\cosh t)^k = \sum_{n=0}^{\infty} E_n^{*(-k)}
\frac{t^n}{n!}$. -/
noncomputable def secondEulerNegNum (n k : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (secondEulerNegSeries ℚ k)

/-- Unfolding identity for `secondEulerNegNum`. -/
theorem secondEulerNegNum_def (n k : ℕ) :
    secondEulerNegNum n k =
      (n.factorial : ℚ) * PowerSeries.coeff n (secondEulerNegSeries ℚ k) :=
  (rfl)

/-- Coefficient relation in any commutative $\mathbb{Q}$-algebra $R$:
`PowerSeries.coeff n (secondEulerNegSeries R k) = E_n^{*(-k)} / n!`. -/
theorem coeff_secondEulerNegSeries {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    PowerSeries.coeff n (secondEulerNegSeries R k) =
      algebraMap ℚ R (secondEulerNegNum n k / (n.factorial : ℚ)) := by
  have hmap : secondEulerNegSeries R k =
      PowerSeries.map (algebraMap ℚ R) (secondEulerNegSeries ℚ k) := by
    simp
  rw [hmap, PowerSeries.coeff_map, secondEulerNegNum_def]
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  congr 1
  field_simp [hn]

/-- Odd-indexed second-kind Euler numbers of negative order vanish: $E_{2m+1}^{*(-k)} = 0$. -/
theorem secondEulerNegNum_two_mul_add_one (m k : ℕ) :
    secondEulerNegNum (2 * m + 1) k = 0 := by
  rw [secondEulerNegNum_def, coeff_secondEulerNegSeries_two_mul_add_one, mul_zero]

@[simp]
theorem secondEulerNegNum_zero_right (n : ℕ) :
    secondEulerNegNum n 0 = if n = 0 then 1 else 0 := by
  rw [secondEulerNegNum_def, secondEulerNegSeries_zero, PowerSeries.coeff_one]
  cases n <;> simp

@[simp]
theorem secondEulerNegNum_one_right (n : ℕ) :
    secondEulerNegNum n 1 = if Even n then 1 else 0 := by
  rw [secondEulerNegNum_def, secondEulerNegSeries_one, PowerSeries.coeff_cosh]
  split_ifs
  · simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · simp

end SecondEulerNeg

section LambdaStirlingAndArray

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $\lambda$-Stirling number of the second kind
$S_2(n, v; \lambda) = \frac{1}{v!} \sum_{j=0}^{v} \binom{v}{j} (-1)^{v-j} \lambda^j j^n$
in a commutative $\mathbb{Q}$-algebra $R$. -/
def lambdaStirlingSecond (n v : ℕ) (lam : R) : R :=
  algebraMap ℚ R (1 / (v.factorial : ℚ)) *
    ∑ j ∈ range (v + 1), (v.choose j : R) * (-1 : R) ^ (v - j) * lam ^ j * (j : R) ^ n

/-- Unfolding identity for `lambdaStirlingSecond`. -/
theorem lambdaStirlingSecond_def (n v : ℕ) (lam : R) :
    lambdaStirlingSecond n v lam =
      algebraMap ℚ R (1 / (v.factorial : ℚ)) *
        ∑ j ∈ range (v + 1), (v.choose j : R) * (-1 : R) ^ (v - j) * lam ^ j * (j : R) ^ n :=
  (rfl)

/-- Generating function coefficient formula for $S_2(n, v; \lambda)$ (Eq. (1.3)):
$[X^n]\, F_S(X, v; \lambda) = \frac{S_2(n, v; \lambda)}{n!}$. -/
theorem coeff_lambdaStirlingSecondSeries (n v : ℕ) (lam : R) :
    PowerSeries.coeff n (lambdaStirlingSecondSeries v lam) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * lambdaStirlingSecond n v lam := by
  rw [lambdaStirlingSecondSeries_def, PowerSeries.coeff_smul, smul_eq_mul,
    sub_eq_add_neg, add_pow, map_sum, Finset.mul_sum, lambdaStirlingSecond_def, Finset.mul_sum,
    Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hterm : (PowerSeries.C lam * PowerSeries.exp R) ^ j * (-1 : R⟦X⟧) ^ (v - j) *
      (v.choose j : R⟦X⟧) =
      PowerSeries.C ((v.choose j : R) * (-1 : R) ^ (v - j) * lam ^ j) *
        PowerSeries.rescale (j : R) (PowerSeries.exp R) := by
    rw [mul_pow, ← map_pow PowerSeries.C, PowerSeries.exp_pow_eq_rescale_exp,
      ← map_natCast PowerSeries.C, ← map_one PowerSeries.C, ← map_neg PowerSeries.C,
      ← map_pow PowerSeries.C]
    simp only [map_mul]
    ring
  rw [hterm, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  ring

/-- Factorial-cleared generating relation for $S_2(n, v; \lambda)$. -/
theorem factorial_mul_coeff_lambdaStirlingSecondSeries (n v : ℕ) (lam : R) :
    (n.factorial : R) * PowerSeries.coeff n (lambdaStirlingSecondSeries v lam) =
      lambdaStirlingSecond n v lam := by
  rw [coeff_lambdaStirlingSecondSeries, ← mul_assoc, mul_comm (n.factorial : R),
    inv_factorial_mul_factorial_eq_one_sn, one_mul]

/-- Specialization at $\lambda = 1$: $S_2(n, v; 1) = S_2(n, v)$ (`Nat.stirlingSecond n v`). -/
theorem lambdaStirlingSecond_one (n v : ℕ) :
    lambdaStirlingSecond n v (1 : R) = (Nat.stirlingSecond n v : R) := by
  have h1 :
      (∑ j ∈ range (v + 1), (v.choose j : R) * (-1 : R) ^ (v - j) * (1 : R) ^ j * (j : R) ^ n) =
        ((v.factorial * Nat.stirlingSecond n v : ℕ) : R) := by
    have hz := congrArg (Int.cast (R := R))
      (Nat.factorial_mul_stirlingSecond_eq_alternating_sum n v)
    simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one] at hz
    rw [hz]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one]
    ring
  rw [lambdaStirlingSecond_def, h1, Nat.cast_mul, ← mul_assoc,
    inv_factorial_mul_factorial_eq_one_sn, one_mul]

/-- Set-partition interpretation at $\lambda = 1$: the number of `Finpartition`s of a finite set
`s` into `v` nonempty blocks equals `S_2(#s, v; 1)`. -/
theorem card_finpartition_eq_lambdaStirlingSecond {α : Type*} [DecidableEq α]
    (s : Finset α) (v : ℕ) :
    (#{P : Finpartition s | #P.parts = v} : R) = lambdaStirlingSecond s.card v (1 : R) := by
  rw [Finpartition.card_filter_card_parts_eq, lambdaStirlingSecond_one]

/-- Functoriality of `lambdaStirlingSecond` under $\mathbb{Q}$-algebra ring homomorphisms. -/
@[simp]
theorem map_lambdaStirlingSecond {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (n v : ℕ) (lam : R) :
    f (lambdaStirlingSecond n v lam) = lambdaStirlingSecond n v (f lam) := by
  simp [lambdaStirlingSecond_def, RingHom.map_rat_algebraMap]

/-- The $\lambda$-array polynomial $S_v^n(x; \lambda)$ evaluated at $x \in R$, defined via its
exponential generating series `lambdaArraySeries`. -/
noncomputable def lambdaArrayPoly (n : ℕ) (x : R) (v : ℕ) (lam : R) : R :=
  (n.factorial : R) * PowerSeries.coeff n (lambdaArraySeries x v lam)

/-- Unfolding identity for `lambdaArrayPoly`. -/
theorem lambdaArrayPoly_def (n : ℕ) (x : R) (v : ℕ) (lam : R) :
    lambdaArrayPoly n x v lam =
      (n.factorial : R) * PowerSeries.coeff n (lambdaArraySeries x v lam) :=
  (rfl)

/-- Coefficient relation
`PowerSeries.coeff n (lambdaArraySeries x v lam) = S_v^n(x; λ) / n!`. -/
theorem coeff_lambdaArraySeries (n : ℕ) (x : R) (v : ℕ) (lam : R) :
    PowerSeries.coeff n (lambdaArraySeries x v lam) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * lambdaArrayPoly n x v lam := by
  rw [lambdaArrayPoly_def, ← mul_assoc, inv_factorial_mul_factorial_eq_one_sn, one_mul]

/-- Evaluation at $x = 0$ recovers $S_v^n(0; \lambda) = S_2(n, v; \lambda)$. -/
@[simp]
theorem lambdaArrayPoly_zero (n v : ℕ) (lam : R) :
    lambdaArrayPoly n (0 : R) v lam = lambdaStirlingSecond n v lam := by
  rw [lambdaArrayPoly_def, lambdaArraySeries_zero,
    factorial_mul_coeff_lambdaStirlingSecondSeries]

/-- Binomial expansion of the $\lambda$-array polynomial in terms of $\lambda$-Stirling numbers:
$S_v^n(x; \lambda) = \sum_{j=0}^{n} \binom{n}{j} S_2(j, v; \lambda) x^{n-j}$. -/
theorem lambdaArrayPoly_eq_sum_choose (n : ℕ) (x : R) (v : ℕ) (lam : R) :
    lambdaArrayPoly n x v lam =
      ∑ j ∈ range (n + 1), (n.choose j : R) * lambdaStirlingSecond j v lam * x ^ (n - j) := by
  rw [lambdaArrayPoly_def, lambdaArraySeries_def, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [coeff_lambdaStirlingSecondSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hq : (n.factorial : R) *
      (algebraMap ℚ R (1 / (j.factorial : ℚ)) *
        algebraMap ℚ R (1 / ((n - j).factorial : ℚ))) = (n.choose j : R) := by
    rw [← map_mul, inv_factorial_mul_inv_factorial hjn, map_mul, ← mul_assoc,
      ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul,
      map_natCast]
  linear_combination lambdaStirlingSecond j v lam * x ^ (n - j) * hq

/-- Closed alternating-sum representation of the $\lambda$-array polynomial:
$S_v^n(x; \lambda) = \frac{1}{v!} \sum_{j=0}^{v} \binom{v}{j} (-1)^{v-j} \lambda^j (x + j)^n$. -/
theorem lambdaArrayPoly_eq_alternating_sum (n : ℕ) (x : R) (v : ℕ) (lam : R) :
    lambdaArrayPoly n x v lam =
      algebraMap ℚ R (1 / (v.factorial : ℚ)) *
        ∑ j ∈ range (v + 1),
          (v.choose j : R) * (-1 : R) ^ (v - j) * lam ^ j * (x + (j : R)) ^ n := by
  rw [lambdaArrayPoly_eq_sum_choose]
  simp_rw [lambdaStirlingSecond_def]
  have hstep :
      (∑ i ∈ range (n + 1),
          (n.choose i : R) *
            (algebraMap ℚ R (1 / (v.factorial : ℚ)) *
              ∑ j ∈ range (v + 1),
                (v.choose j : R) * (-1 : R) ^ (v - j) * lam ^ j * (j : R) ^ i) *
            x ^ (n - i)) =
        ∑ i ∈ range (n + 1),
          ∑ j ∈ range (v + 1),
            (n.choose i : R) *
              (algebraMap ℚ R (1 / (v.factorial : ℚ)) *
                ((v.choose j : R) * (-1 : R) ^ (v - j) * lam ^ j * (j : R) ^ i)) *
              x ^ (n - i) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  rw [hstep, sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hbin : (x + (j : R)) ^ n =
      ∑ i ∈ range (n + 1), (n.choose i : R) * (j : R) ^ i * x ^ (n - i) := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun i _ ↦ by ring
  rw [hbin, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ by ring

/-- Functoriality of `lambdaArrayPoly` under $\mathbb{Q}$-algebra ring homomorphisms. -/
@[simp]
theorem map_lambdaArrayPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (n : ℕ) (x : R) (v : ℕ) (lam : R) :
    f (lambdaArrayPoly n x v lam) = lambdaArrayPoly n (f x) v (f lam) := by
  rw [lambdaArrayPoly_def, lambdaArrayPoly_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
    map_lambdaArraySeries]

end LambdaStirlingAndArray

section CentralFactorialT

/-- Simsek's central factorial number of the second kind $T(n, k) \in \mathbb{Q}$, bridged directly
to `centralFactorialSecond (2 * n) (2 * k)`. -/
def centralFactorialT (n k : ℕ) : ℚ :=
  centralFactorialSecond (2 * n) (2 * k)

/-- Unfolding identity for `centralFactorialT`. -/
theorem centralFactorialT_def (n k : ℕ) :
    centralFactorialT n k = centralFactorialSecond (2 * n) (2 * k) :=
  (rfl)

/-- Coefficient extraction for `centralFactorialTSeries` at even degrees (Eq. (1.5)). -/
theorem coeff_centralFactorialTSeries_two_mul {R : Type*} [CommRing R] [Algebra ℚ R] (k n : ℕ) :
    PowerSeries.coeff (2 * n) (centralFactorialTSeries R k) =
      algebraMap ℚ R (centralFactorialT n k / ((2 * n).factorial : ℚ)) := by
  rw [centralFactorialTSeries_def, PowerSeries.coeff_centralFactorialSecondSeries,
    centralFactorialT_def]

theorem centralFactorialT_zero_zero : centralFactorialT 0 0 = 1 := by
  simp [centralFactorialT_def]

@[simp]
theorem centralFactorialT_zero_right (n : ℕ) :
    centralFactorialT n 0 = if n = 0 then 1 else 0 := by
  simp [centralFactorialT_def]

@[simp]
theorem centralFactorialT_self (k : ℕ) : centralFactorialT k k = 1 := by
  simp [centralFactorialT_def]

theorem centralFactorialT_eq_zero_of_lt {n k : ℕ} (h : n < k) : centralFactorialT n k = 0 :=
  centralFactorialSecond_eq_zero_of_lt (by omega)

end CentralFactorialT

section Y1AndY2

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The number $y_1(n, k; \lambda)$ defined via the generating series `y1Series` (Eq. (1.6)). -/
noncomputable def y1Num (n k : ℕ) (lam : R) : R :=
  (n.factorial : R) * PowerSeries.coeff n (y1Series k lam)

/-- Unfolding identity for `y1Num`. -/
theorem y1Num_def (n k : ℕ) (lam : R) :
    y1Num n k lam = (n.factorial : R) * PowerSeries.coeff n (y1Series k lam) :=
  (rfl)

/-- Coefficient relation `PowerSeries.coeff n (y1Series k lam) = y_1(n, k; λ) / n!`. -/
theorem coeff_y1Series (n k : ℕ) (lam : R) :
    PowerSeries.coeff n (y1Series k lam) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * y1Num n k lam := by
  rw [y1Num_def, ← mul_assoc, inv_factorial_mul_factorial_eq_one_sn, one_mul]

/-- Explicit binomial sum formula for $y_1(n, k; \lambda)$:
$y_1(n, k; \lambda) = \frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} \lambda^j j^n$. -/
theorem y1Num_eq_sum (n k : ℕ) (lam : R) :
    y1Num n k lam =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ j ∈ range (k + 1), (k.choose j : R) * lam ^ j * (j : R) ^ n := by
  have hrel : y1Series k lam = (-1 : R) ^ k • lambdaStirlingSecondSeries k (-lam) := by
    rw [y1Series_def, lambdaStirlingSecondSeries_def, PowerSeries.smul_eq_C_mul,
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_pow, map_neg, map_one]
    have hpow : (PowerSeries.C lam * PowerSeries.exp R + 1) ^ k =
        (PowerSeries.C (-1 : R)) ^ k *
          (PowerSeries.C (-lam) * PowerSeries.exp R - 1) ^ k := by
      rw [← mul_pow]
      congr 1
      calc
        PowerSeries.C lam * PowerSeries.exp R + 1
            = PowerSeries.C ((-1 : R) * (-lam)) * PowerSeries.exp R -
                PowerSeries.C (-1 : R) * 1 := by
              rw [neg_mul_neg, one_mul, map_neg, map_one]
              ring
        _ = PowerSeries.C (-1 : R) * (PowerSeries.C (-lam) * PowerSeries.exp R - 1) := by
              rw [map_mul]
              ring
    rw [hpow, map_neg PowerSeries.C, map_one PowerSeries.C]
    ring
  rw [y1Num_def, hrel, PowerSeries.coeff_smul, smul_eq_mul, mul_left_comm,
    factorial_mul_coeff_lambdaStirlingSecondSeries, lambdaStirlingSecond_def, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hneg : (-1 : R) ^ k * ((-1 : R) ^ (k - j) * (-lam) ^ j) = lam ^ j := by
    rw [neg_pow lam j, show (-1 : R) ^ k * ((-1 : R) ^ (k - j) * ((-1 : R) ^ j * lam ^ j)) =
      ((-1 : R) ^ k * (-1 : R) ^ (k - j) * (-1 : R) ^ j) * lam ^ j by ring,
      ← pow_add, ← pow_add]
    have h2 : k + (k - j) + j = 2 * k := by omega
    rw [h2, pow_mul, neg_one_sq, one_pow, one_mul]
  linear_combination
    algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.choose j : R) * (j : R) ^ n * hneg

/-- Specialization to Stirling numbers of the second kind:
$S_2(n, k) = (-1)^k y_1(n, k; -1)$. -/
theorem stirlingSecond_eq_y1Num (n k : ℕ) :
    (Nat.stirlingSecond n k : R) = (-1 : R) ^ k * y1Num n k (-1 : R) := by
  rw [← lambdaStirlingSecond_one (R := R) n k, lambdaStirlingSecond_def, y1Num_eq_sum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hpow : (-1 : R) ^ k * (-1 : R) ^ j = (-1 : R) ^ (k - j) := by
    rw [← pow_add, show k + j = (k - j) + 2 * j by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
  linear_combination
    algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.choose j : R) * (j : R) ^ n * hpow.symm

@[simp]
theorem map_y1Num {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (n k : ℕ) (lam : R) :
    f (y1Num n k lam) = y1Num n k (f lam) := by
  rw [y1Num_def, y1Num_def, map_mul, map_natCast, ← PowerSeries.coeff_map, map_y1Series]

/-- The number $y_2(n, k; \lambda)$ defined via the generating series `y2Series` (Eq. (1.9)). -/
noncomputable def y2Num (n k : ℕ) (lam : Rˣ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (y2Series k lam)

/-- Unfolding identity for `y2Num`. -/
theorem y2Num_def (n k : ℕ) (lam : Rˣ) :
    y2Num n k lam = (n.factorial : R) * PowerSeries.coeff n (y2Series k lam) :=
  (rfl)

/-- Coefficient relation `PowerSeries.coeff n (y2Series k lam) = y_2(n, k; λ) / n!`. -/
theorem coeff_y2Series (n k : ℕ) (lam : Rˣ) :
    PowerSeries.coeff n (y2Series k lam) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * y2Num n k lam := by
  rw [y2Num_def, ← mul_assoc, inv_factorial_mul_factorial_eq_one_sn, one_mul]

/-- At $\lambda = 1$, every odd-indexed number $y_2(2m + 1, k; 1)$ vanishes. -/
theorem y2Num_two_mul_add_one_one (m k : ℕ) :
    y2Num (2 * m + 1) k (1 : Rˣ) = 0 := by
  rw [y2Num_def, coeff_y2Series_two_mul_add_one_one, mul_zero]

@[simp]
theorem y2Num_zero_right (n : ℕ) (lam : Rˣ) :
    y2Num n 0 lam = if n = 0 then 1 else 0 := by
  rw [y2Num_def, y2Series_zero, PowerSeries.coeff_one]
  cases n <;> simp

@[simp]
theorem map_y2Num {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (n k : ℕ) (lam : Rˣ) :
    f (y2Num n k lam) = y2Num n k (Units.map f.toMonoidHom lam) := by
  rw [y2Num_def, y2Num_def, map_mul, map_natCast, ← PowerSeries.coeff_map, map_y2Series]

end Y1AndY2

end Papers.arxiv_1701_02158
