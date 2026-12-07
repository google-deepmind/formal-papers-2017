module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan A. Huang, "A MacDonald formula for
   zeta functions of varieties over finite fields", arXiv:1707.03479v2,
   https://arxiv.org/abs/1707.03479. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

import PaperLib.AlgebraicGeometry.PerverseSheaves.DworkRationalityProof
import PaperLib.AlgebraicGeometry.PerverseSheaves.WeilConjectures
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
public import PaperLib.RingTheory.WittVector.LambdaRing.SpecialLambdaRing

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Section 2 & Section 3: Big Witt Rings, Opposite $\lambda$-Series, and Hasse–Weil Witt Vectors

This module formalizes Section 2 (`lambdarings.tex`) and the first half of Section 3
(`finitefieldcase.tex`, lines 3–38) of Jonathan A. Huang, *A MacDonald Formula for Zeta Functions
of Varieties Over Finite Fields* (`arXiv:1707.03479v2`), inside `namespace Papers.arxiv_1707_03479`.
All results through the general Teichmüller presentation
`hasseWeilWittVector_map_complex_eq_sum_teichmuller` (for arbitrary separated finite-type schemes
via Dwork rationality) are proved under standard Lean axioms; the smooth-proper Deligne purity
refinement `hasseWeilWittVector_map_complex_eq_sum_teichmuller_of_smoothProper` uses the external
theorem axiom `AlgebraicGeometry.deligne_weil_theorem`.

1. **Ghost map, Newton recurrence $\phi$, and Frobenius (`lambdarings.tex`, Lemma 2.1)**:
   - `newtonPhi`: the recursive Newton polynomial $\phi(b_1, \dots, b_n)$ expressing the $n$-th
     power-series coefficient $a_n$ of $P(t) \in \Lambda(A)$ in terms of its ghost coordinates
     $b_1, \dots, b_n$.
   - `witt_newton_identity` and `coeff_eq_newtonPhi`: Newton's recurrence
     $n a_n = b_n + a_1 b_{n-1} + \cdots + a_{n-1} b_1$ and unique recovery of $P(t)$ from
     $(b_n)_{n \ge 1}$ over $\mathbb{Z}$-torsion-free rings.
2. **Opposite $\lambda$-series and double Teichmüller elements (`lambdarings.tex`,
   Proposition 2.2)**:
   - `lambda_map_oppositeSeries_eq_oppositeSeries`: for any special $\lambda$-ring $R$ (with no
     torsion-freeness hypothesis), the opposite $\lambda$-series $\sigma_t : R \to+* W(R)$
     satisfies $\Lambda_{\sigma_t}(\sigma_t(a)) = \boldsymbol{\sigma}_u(\sigma_t(a)) \in W(W(R))$.
   - Section 2 examples: `int_oppositeSeries_eq_smul_one` and `int_oppositeOp_nat_eq_choose`
     on $\mathbb{Z}$, `toricPolynomial_oppositeSeries_X` and `toricPolynomial_oppositeOp_X` on
     $A[z]$, and `doubleTeichmuller` / `oppositeSeries_teichmuller_eq_doubleTeichmuller`
     ($\boldsymbol{\sigma}_u([a]) = [[\;[a]\;]]$) on $W(A)$.
3. **Integral Hasse–Weil Witt vector and Proposition 3.1 (`finitefieldcase.tex`, §3)**:
   - `hasseWeilZeta_coeff_isInt` and `hasseWeilWittVector`: unconditional lift of the Hasse–Weil
     zeta series $Z(X, t)$ of any finite-type $F$-scheme $a : X \to \mathrm{Spec}\,F$ to an
     integral Big Witt vector $Z_W(a) \in W(\mathbb{Z})$ with $b_r(Z_W(a)) = N_r(X)$.
   - `hasseWeilWittVector_pullback` and `frobenius_hasseWeilWittVector` (Proposition 3.1):
     $Z_W(X \times_F Y) = Z_W(X) *_W Z_W(Y)$ and $\mathrm{Fr}_r(Z_W(X / F)) = Z_W(X_E / E)$ for
     every degree-$r$ finite extension $E / F$.
   - `hasseWeilWittVector_map_complex_eq_sum_teichmuller`: general Teichmüller presentation
     $Z_W(X) = \sum_{i \in \{0, 1\}} (-1)^i \sum_{\alpha \in \alpha_i} [\alpha] \in W(\mathbb{C})$
     for any separated, quasi-compact, locally finite-type $F$-scheme (covering all
     quasi-projective varieties over $F$), proved under standard Lean axioms via Dwork rationality.
   - `hasseWeilWittVector_map_complex_eq_sum_teichmuller_of_smoothProper`: smooth-proper Deligne
     purity refinement giving
     $Z_W(X) = \sum_{i = 0}^{2d} (-1)^i \sum_{\alpha \in \alpha_i} [\alpha]$
     with $|\alpha| = q^{i/2}$ (via `AlgebraicGeometry.deligne_weil_theorem`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry PaperLib
open scoped Polynomial PowerSeries

namespace Papers.arxiv_1707_03479

/-! ### 1. Ghost Map, Newton Recurrence $\phi$, and Opposite $\lambda$-Series (Section 2) -/

section Section2LambdaWitt

/-- Recursive Newton polynomial $\phi(b_1, \dots, b_n)$ recovering the $n$-th coefficient
$[t^n] P(t)$ of a Big Witt vector $P(t) = 1 + \sum_{n \ge 1} a_n t^n$ from its ghost coordinates
$b_k = \mathrm{gh}_k(P)$ (`lambdarings.tex`, Lemma 2.1 and `finitefieldcase.tex`, §3.1). -/
noncomputable def newtonPhi {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) (b : ℕ → A) : A :=
  BigWittVector.newtonCoeff n b

/-- At $n = 0$, $\phi() = 1$. -/
@[simp]
theorem newtonPhi_zero {A : Type*} [CommRing A] [Algebra ℚ A] (b : ℕ → A) :
    newtonPhi 0 b = 1 :=
  BigWittVector.newtonCoeff_zero b

/-- Recursive step for $\phi(b_1, \dots, b_{m+1})$ (`finitefieldcase.tex`, lines 53–57):
$(m + 1) \phi(b_1, \dots, b_{m+1}) = b_{m+1} + \sum_{k=1}^{m} \phi(b_1, \dots, b_k) b_{m + 1 - k}$.
-/
theorem natCast_succ_mul_newtonPhi_succ {A : Type*} [CommRing A] [Algebra ℚ A]
    (m : ℕ) (b : ℕ → A) :
    ((m + 1 : ℕ) : A) * newtonPhi (m + 1) b =
      b (m + 1) + ∑ k ∈ Finset.Ico 1 (m + 1), newtonPhi k b * b (m + 1 - k) := by
  have h1 :
      ((m + 1 : ℕ) : ℚ)⁻¹ •
        (b (m + 1) + ∑ k ∈ Finset.Ico 1 (m + 1), BigWittVector.newtonCoeff k b * b (m + 1 - k)) =
        newtonPhi (m + 1) b :=
    (BigWittVector.newtonCoeff_succ m b).symm
  have hmul := congrArg (fun x : A ↦ ((m + 1 : ℕ) : A) * x) h1
  have hm_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ A), ← map_mul,
    mul_inv_cancel₀ hm_ne, map_one, one_mul, map_natCast] at hmul
  exact hmul.symm

/-- **Lemma 2.1 (`lambdarings.tex`)**: For $P(t) = 1 + \sum_{n \ge 1} a_n t^n
\in W(A)$ and $b_n = \mathrm{gh}_n(P)$, $n a_n = b_n + a_1 b_{n-1} + \cdots + a_{n-1} b_1$ for
every $n \ge 1$. -/
theorem witt_newton_identity {A : Type*} [CommRing A] (P : BigWittVector A)
    {n : ℕ} (hn : 1 ≤ n) :
    (n : A) * P.coeff n =
      P.ghostComponent n +
        ∑ k ∈ Finset.Ico 1 n, P.coeff k * P.ghostComponent (n - k) :=
  BigWittVector.natCast_mul_coeff_eq_ghostComponent_add_sum hn P

/-- Evaluating the $n$-th coefficient of $P \in W(R)$ in any commutative $\mathbb{Q}$-algebra
$A$ via $f : R \to+* A$ recovers $\phi(f(b_1(P)), \dots, f(b_n(P)))$ (`finitefieldcase.tex`,
line 57). -/
theorem map_coeff_eq_newtonPhi {R A : Type*} [CommRing R] [CommRing A] [Algebra ℚ A]
    (f : R →+* A) (P : BigWittVector R) (n : ℕ) :
    f (P.coeff n) = newtonPhi n (fun k ↦ f (P.ghostComponent k)) :=
  BigWittVector.map_coeff_eq_newtonCoeff f P n

/-- Over a $\mathbb{Q}$-algebra $A$, $P_n = \phi(b_1(P), \dots, b_n(P))$ for all $n \in \mathbb{N}$.
-/
theorem coeff_eq_newtonPhi {A : Type*} [CommRing A] [Algebra ℚ A]
    (P : BigWittVector A) (n : ℕ) :
    P.coeff n = newtonPhi n (fun k ↦ P.ghostComponent k) :=
  BigWittVector.coeff_eq_newtonCoeff P n

/-- Over a $\mathbb{Z}$-torsion-free commutative ring $R$, the ghost coordinates
$b_1(P), \dots, b_n(P)$ uniquely determine the $n$-th coefficient $P_n$ (`lambdarings.tex`,
Lemma 2.1). -/
theorem coeff_eq_of_ghostComponent_eq_le {R : Type*} [CommRing R] [NoZeroSMulDivisors ℕ R]
    {P Q : BigWittVector R} {n : ℕ}
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → P.ghostComponent k = Q.ghostComponent k) :
    P.coeff n = Q.coeff n :=
  BigWittVector.coeff_eq_of_ghostComponent_eq_le h n le_rfl

/-- **Proposition 2.2 (`lambdarings.tex`)**: In any special $\lambda$-ring $R$, the opposite
$\lambda$-series $\sigma_t : R \to+* W(R)$ is a $\lambda$-ring homomorphism, and for every
$a \in R$, $\Lambda_{\sigma_t}(\sigma_t(a)) = \boldsymbol{\sigma}_u(\sigma_t(a))$ in $W(W(R))$. -/
theorem lambda_map_oppositeSeries_eq_oppositeSeries
    {R : Type*} [CommRing R] [PreLambdaRing R] [IsSpecialLambdaRing R] (a : R) :
    BigWittVector.map (PreLambdaRing.oppositeRingHom R) (PreLambdaRing.oppositeSeries a) =
      PreLambdaRing.oppositeSeries (PreLambdaRing.oppositeSeries a) := by
  have h := PreLambdaRing.map_oppositeSeries (PreLambdaRing.oppositeRingHom R)
    (fun n x ↦ by
      rw [PreLambdaRing.oppositeRingHom_apply, PreLambdaRing.oppositeRingHom_apply]
      exact PreLambdaRing.oppositeSeries_lambda n x) a
  rwa [PreLambdaRing.oppositeRingHom_apply] at h

/-- Section 2 Example 1 (`lambdarings.tex`, line 66): on the binomial $\lambda$-ring $\mathbb{Z}$,
$\sigma_t(a) = a \cdot [1]$ in $W(\mathbb{Z})$ for every $a \in \mathbb{Z}$. -/
theorem int_oppositeSeries_eq_smul_one (a : ℤ) :
    @PreLambdaRing.oppositeSeries ℤ _ LambdaRing.intPreLambdaRing a =
      a • (1 : BigWittVector ℤ) :=
  LambdaRing.int_oppositeSeries a

/-- Section 2 Example 1 (`lambdarings.tex`, line 66 & `lambdaringmeasures.tex`, line 70):
on $\mathbb{Z}$, for every $a \in \mathbb{N}$ and $n \in \mathbb{N}$,
$\sigma^n(a) = \binom{a + n - 1}{n}$. -/
theorem int_oppositeOp_nat_eq_choose (a n : ℕ) :
    @PreLambdaRing.oppositeOp ℤ _ LambdaRing.intPreLambdaRing n (a : ℤ) =
      ((a + n - 1).choose n : ℤ) := by
  let _ : PreLambdaRing ℤ := LambdaRing.intPreLambdaRing
  let _ : IsSpecialLambdaRing ℤ := LambdaRing.instIsSpecialLambdaRingInt
  have h1 :
      (PreLambdaRing.oppositeSeries (a : ℤ)).series =
        (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1) ^ a := by
    have hmul := map_natCast (PreLambdaRing.oppositeRingHom ℤ) a
    have hna : (a : BigWittVector ℤ) = a • (1 : BigWittVector ℤ) := by
      rw [nsmul_eq_mul, mul_one]
    rw [PreLambdaRing.oppositeRingHom_apply, hna] at hmul
    have h1ser :
        (1 : BigWittVector ℤ).series =
          PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1 := by
      have hu : IsUnit (1 - PowerSeries.X : PowerSeries ℤ) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
      refine hu.mul_left_cancel ?_
      rw [PowerSeries.mul_invOfUnit _ 1 (by simp), BigWittVector.one_def,
        BigWittVector.series_teichmuller]
      ext n
      rcases n with _ | m
      · simp [PowerSeries.constantCoeff_one]
      · simp [sub_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]
    rw [hmul, BigWittVector.series_nsmul, h1ser]
  have hcoeff :
      PreLambdaRing.oppositeOp n (a : ℤ) =
        PowerSeries.coeff n
          ((PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1) ^ a) := by
    rw [PreLambdaRing.oppositeOp_def, BigWittVector.coeff_def, h1]
  rw [hcoeff]
  clear h1 hcoeff
  induction a generalizing n with
  | zero =>
    rcases n with _ | m
    · simp
    · simp [PowerSeries.coeff_one]
  | succ k ih =>
    have hmul_sub :
        (1 - PowerSeries.X : PowerSeries ℤ) *
          ((PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1) ^ (k + 1)) =
        (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1) ^ k := by
      rw [pow_succ', ← mul_assoc, PowerSeries.mul_invOfUnit _ 1 (by simp), one_mul]
    induction n with
    | zero =>
      have h0 := congrArg PowerSeries.constantCoeff hmul_sub
      simp only [map_sub, map_mul, PowerSeries.constantCoeff_one,
        PowerSeries.constantCoeff_X, sub_zero, one_mul] at h0
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ih 0]
      simp
    | succ m ihm =>
      have hm := congrArg (PowerSeries.coeff (m + 1)) hmul_sub
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, sub_eq_iff_eq_add] at hm
      rw [hm, ih (m + 1), ihm]
      have hch : k + 1 + (m + 1) - 1 = (k + (m + 1) - 1) + 1 := by omega
      have hch2 : k + 1 + m - 1 = k + (m + 1) - 1 := by omega
      rw [hch, Nat.choose_succ_succ, hch2, Nat.cast_add, add_comm]

/-- Section 2 Example 2 (`lambdarings.tex`, lines 68–72): on the toric polynomial ring
$\mathbb{Z}[z]$, $\sigma_t(z) = [z]$ and $\sigma^n(z) = z^n$ for all $n \in \mathbb{N}$. -/
theorem toricPolynomial_oppositeSeries_X :
    @PreLambdaRing.oppositeSeries (Polynomial ℤ) _ LambdaRing.toricPolynomialPreLambdaRing
        Polynomial.X =
      BigWittVector.teichmuller Polynomial.X :=
  LambdaRing.toricPolynomial_oppositeSeries_X

/-- Coefficient form $\sigma^n(z) = z^n$ on toric $\mathbb{Z}[z]$ (`lambdarings.tex`, line 70). -/
theorem toricPolynomial_oppositeOp_X (n : ℕ) :
    @PreLambdaRing.oppositeOp (Polynomial ℤ) _ LambdaRing.toricPolynomialPreLambdaRing n
        Polynomial.X =
      Polynomial.X ^ n := by
  let _ : PreLambdaRing (Polynomial ℤ) := LambdaRing.toricPolynomialPreLambdaRing
  rw [PreLambdaRing.oppositeOp_def, toricPolynomial_oppositeSeries_X,
    BigWittVector.coeff_teichmuller]

/-- Scalar multiple $\sigma_t(a \cdot z) = a \cdot [z]$ in $W(\mathbb{Z}[z])$ (`lambdarings.tex`,
line 72). -/
theorem toricPolynomial_oppositeSeries_int_smul_X (a : ℤ) :
    @PreLambdaRing.oppositeSeries (Polynomial ℤ) _ LambdaRing.toricPolynomialPreLambdaRing
        (a • Polynomial.X) =
      a • BigWittVector.teichmuller Polynomial.X := by
  let _ : PreLambdaRing (Polynomial ℤ) := LambdaRing.toricPolynomialPreLambdaRing
  have h : ∀ k : ℤ,
      PreLambdaRing.oppositeSeries (k • (Polynomial.X : Polynomial ℤ)) =
        k • PreLambdaRing.oppositeSeries (Polynomial.X : Polynomial ℤ) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_smul, one_smul, PreLambdaRing.oppositeSeries_add, ih, add_smul, one_smul]
    | pred n ih =>
      rw [sub_smul, one_smul, sub_eq_add_neg, PreLambdaRing.oppositeSeries_add,
        PreLambdaRing.oppositeSeries_neg, ih, sub_smul, one_smul, sub_eq_add_neg]
  exact (h a).trans (by rw [toricPolynomial_oppositeSeries_X])

/-- Section 2 Example 3 (`lambdarings.tex`, line 73): the double Teichmüller element
$[[\;[a]\;]] \in W(W(A))$ for $a \in A$. -/
@[expose] noncomputable def doubleTeichmuller {A : Type*} [CommRing A] (a : A) :
    BigWittVector (BigWittVector A) :=
  BigWittVector.teichmuller (BigWittVector.teichmuller a)

/-- Definitional unfolding of `doubleTeichmuller`. -/
theorem doubleTeichmuller_def {A : Type*} [CommRing A] (a : A) :
    doubleTeichmuller a = BigWittVector.teichmuller (BigWittVector.teichmuller a) :=
  rfl

/-- Double Teichmüller identity (`lambdarings.tex`, line 73):
$\boldsymbol{\sigma}_u([a]) = [[\;[a]\;]] \in W(W(A))$. -/
theorem oppositeSeries_teichmuller_eq_doubleTeichmuller {A : Type*} [CommRing A] (a : A) :
    PreLambdaRing.oppositeSeries (BigWittVector.teichmuller a) = doubleTeichmuller a :=
  BigWittVector.oppositeSeries_teichmuller a

/-- The $u^n$-coefficient of $[[\;[a]\;]] \in W(W(A))$ is $[a^n] \in W(A)$ (`examples.tex`,
line 24). -/
@[simp]
theorem coeff_doubleTeichmuller {A : Type*} [CommRing A] (n : ℕ) (a : A) :
    (doubleTeichmuller a).coeff n = BigWittVector.teichmuller (a ^ n) := by
  rw [doubleTeichmuller_def, BigWittVector.coeff_teichmuller, BigWittVector.teichmuller_pow]

end Section2LambdaWitt

/-! ### 2. Integral Hasse–Weil Witt Vector $Z_W(X) \in W(\mathbb{Z})$ and Proposition 3.1 -/

section Section3HasseWeilWitt

universe u

variable {F : Type u} [Field F] [Finite F] {X Y : Scheme.{u}}

private theorem eulerFactor_rat_eq_map_int (d : ℕ) :
    PowerSeries.eulerFactor ℚ d =
      (PowerSeries.eulerFactor ℤ d).map (Int.castRingHom ℚ) := by
  ext k
  rw [PowerSeries.coeff_map, PowerSeries.coeff_eulerFactor, PowerSeries.coeff_eulerFactor]
  split_ifs <;> simp

private theorem ghostComponent_eq_of_logOf_eq_mk (P : BigWittVector ℚ) (c : ℕ → ℚ)
    (hlog : PowerSeries.logOf P.series = PowerSeries.mk fun m ↦ (m : ℚ)⁻¹ • c m)
    {k : ℕ} (hk : 1 ≤ k) :
    P.ghostComponent k = c k := by
  have hdiff := (PowerSeries.logOf_eq_mk_iff P.constantCoeff_series c).mp hlog
  have hmulX := congrArg (fun f : ℚ⟦X⟧ ↦ PowerSeries.X * f) hdiff
  rw [← mul_assoc, ← BigWittVector.series_mul_ghostSeries P, mul_comm _ P.series] at hmulX
  have hu : IsUnit P.series :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [P.constantCoeff_series]; exact isUnit_one)
  have hgs : P.ghostSeries = PowerSeries.X * PowerSeries.mk fun m ↦ c (m + 1) :=
    hu.mul_left_cancel hmulX.symm
  rcases k with _ | m
  · omega
  · rw [BigWittVector.ghostComponent_def, hgs, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

/-- **Integrality of Hasse–Weil zeta coefficients (`finitefieldcase.tex`, line 8)**:
for every scheme $a : X \to \mathrm{Spec}\,F$ of finite type over a finite field $F$, every
power-series coefficient $[t^n] Z(X, t)$ lies in $\mathbb{Z} \subset \mathbb{Q}$. -/
theorem hasseWeilZeta_coeff_isInt (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a] (n : ℕ) :
    ∃ c : ℤ, (c : ℚ) = PowerSeries.coeff n a.hasseWeilZeta := by
  classical
  let S : Finset X :=
    (Finset.Icc 1 n).biUnion fun m ↦
      if hm : 0 < m then (a.closedPoints_residueDegree_dvd_finite hm).toFinset else ∅
  have hS_closed : ∀ x ∈ S, x ∈ closedPoints X := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨m, _, hxm⟩
    split_ifs at hxm with hm
    · exact ((Set.Finite.mem_toFinset _).mp hxm).1
    · simp at hxm
  have hS_pos : ∀ x ∈ S, 0 < a.residueDegree x := fun x hx ↦
    a.residueDegree_pos_of_mem_closedPoints (hS_closed x hx)
  let PZ : ℤ⟦X⟧ := ∏ x ∈ S, PowerSeries.eulerFactor ℤ (a.residueDegree x)
  let PQ : ℚ⟦X⟧ := ∏ x ∈ S, PowerSeries.eulerFactor ℚ (a.residueDegree x)
  have hPQ_map : PQ = PZ.map (Int.castRingHom ℚ) := by
    dsimp only [PQ, PZ]
    rw [map_prod]
    exact Finset.prod_congr rfl fun x _ ↦ eulerFactor_rat_eq_map_int (a.residueDegree x)
  have hPQ_const : PowerSeries.constantCoeff PQ = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one fun x _ ↦ PowerSeries.constantCoeff_eulerFactor ℚ _
  let WZ : BigWittVector ℚ := ⟨a.hasseWeilZeta, a.constantCoeff_hasseWeilZeta⟩
  let WP : BigWittVector ℚ := ⟨PQ, hPQ_const⟩
  have hghost : ∀ k : ℕ, 1 ≤ k → k ≤ n → WZ.ghostComponent k = WP.ghostComponent k := by
    intro k hk1 hkn
    have hk_pos : 0 < k := by omega
    have hWZ_k : WZ.ghostComponent k = (a.extensionPointCount k : ℚ) := by
      refine ghostComponent_eq_of_logOf_eq_mk WZ (fun m ↦ (a.extensionPointCount m : ℚ)) ?_ hk1
      simp [WZ, smul_eq_mul]
    have hPQ_seq :
        PQ =
          PowerSeries.seqZeta
            (fun m ↦ ∑ x ∈ S with a.residueDegree x ∣ m, (a.residueDegree x : ℚ)) :=
      PowerSeries.prod_eulerFactor_eq_seqZeta S (fun x ↦ a.residueDegree x) hS_pos
    have hWP_k :
        WP.ghostComponent k = ∑ x ∈ S with a.residueDegree x ∣ k, (a.residueDegree x : ℚ) := by
      refine ghostComponent_eq_of_logOf_eq_mk WP
        (fun m ↦ ∑ x ∈ S with a.residueDegree x ∣ m, (a.residueDegree x : ℚ)) ?_ hk1
      change PowerSeries.logOf PQ = _
      rw [hPQ_seq, PowerSeries.logOf_seqZeta]
    rw [hWZ_k, hWP_k]
    let ht := a.closedPoints_residueDegree_dvd_finite hk_pos
    rw [a.extensionPointCount_eq_sum_closedPoints hk_pos ht, Nat.cast_sum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨fun hx ↦ ⟨?_, hx.2⟩, fun hx ↦ ⟨hS_closed x hx.1, hx.2⟩⟩
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkn⟩, ?_⟩
    split_ifs
    exact (Set.Finite.mem_toFinset ht).mpr hx
  have hcoeff_eq := BigWittVector.coeff_eq_of_ghostComponent_eq_le hghost n le_rfl
  refine ⟨(PowerSeries.coeff n PZ : ℤ), ?_⟩
  have hq : PowerSeries.coeff n PQ = ((PowerSeries.coeff n PZ : ℤ) : ℚ) := by
    rw [hPQ_map, PowerSeries.coeff_map, eq_intCast]
  rw [← hq]
  exact (BigWittVector.coeff_def n WP).symm.trans
    (hcoeff_eq.symm.trans (BigWittVector.coeff_def n WZ))

/-- The Hasse–Weil zeta function viewed as an integral Big Witt vector $Z_W(X) \in W(\mathbb{Z})$
for any finite-type $F$-scheme $a : X \to \mathrm{Spec}\,F$ (`finitefieldcase.tex`, line 22). -/
noncomputable def hasseWeilWittVector (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a] : BigWittVector ℤ where
  series := PowerSeries.mk fun n ↦ (hasseWeilZeta_coeff_isInt a n).choose
  constantCoeff_series := by
    rw [PowerSeries.constantCoeff_mk]
    apply Int.cast_injective (α := ℚ)
    rw [(hasseWeilZeta_coeff_isInt a 0).choose_spec, Int.cast_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, a.constantCoeff_hasseWeilZeta]

/-- Base-change of `hasseWeilWittVector a` along $\mathbb{Z} \hookrightarrow \mathbb{Q}$ recovers
`a.hasseWeilZeta`. -/
theorem series_map_intCast_hasseWeilWittVector (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a] :
    (BigWittVector.map (Int.castRingHom ℚ) (hasseWeilWittVector a)).series = a.hasseWeilZeta := by
  ext n
  rw [BigWittVector.series_map, PowerSeries.coeff_map, eq_intCast]
  have hcoeff :
      PowerSeries.coeff n
          (PowerSeries.mk fun m ↦ (hasseWeilZeta_coeff_isInt a m).choose) =
        (hasseWeilZeta_coeff_isInt a n).choose :=
    PowerSeries.coeff_mk n _
  change ((PowerSeries.coeff n
    (PowerSeries.mk fun m ↦ (hasseWeilZeta_coeff_isInt a m).choose) : ℤ) : ℚ) = _
  rw [hcoeff]
  exact (hasseWeilZeta_coeff_isInt a n).choose_spec

/-- The $r$-th ghost coordinate of $Z_W(X) \in W(\mathbb{Z})$ is $N_r(X) = \#X(\mathbb{F}_{q^r})$
for every $r \ge 1$ (`finitefieldcase.tex`, line 31). -/
@[simp]
theorem ghostComponent_hasseWeilWittVector (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a] {r : ℕ} (hr : 1 ≤ r) :
    (hasseWeilWittVector a).ghostComponent r = (a.extensionPointCount r : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  have hmap := BigWittVector.ghostComponent_map (Int.castRingHom ℚ) r (hasseWeilWittVector a)
  rw [eq_intCast] at hmap
  rw [← hmap]
  let WZ : BigWittVector ℚ :=
    BigWittVector.map (Int.castRingHom ℚ) (hasseWeilWittVector a)
  have hWZ_eq : WZ.series = a.hasseWeilZeta := series_map_intCast_hasseWeilWittVector a
  refine ghostComponent_eq_of_logOf_eq_mk WZ (fun m ↦ (a.extensionPointCount m : ℚ)) ?_ hr
  rw [hWZ_eq, a.logOf_hasseWeilZeta]
  ext m
  simp [smul_eq_mul]

/-- Isomorphic finite-type $F$-schemes have equal Hasse–Weil Witt vectors in $W(\mathbb{Z})$. -/
theorem hasseWeilWittVector_eq_of_iso {a : X ⟶ Spec (.of F)} {b : Y ⟶ Spec (.of F)}
    [LocallyOfFiniteType a] [QuasiCompact a] [LocallyOfFiniteType b] [QuasiCompact b]
    (e : X ≅ Y) (he : e.hom ≫ b = a) :
    hasseWeilWittVector a = hasseWeilWittVector b := by
  refine BigWittVector.ext_of_ghostComponent fun r hr ↦ ?_
  rw [ghostComponent_hasseWeilWittVector a hr, ghostComponent_hasseWeilWittVector b hr,
    a.extensionPointCount_eq_of_iso e he r]

/-- **Proposition 3.1 (Product part, `finitefieldcase.tex`)**:
For finite-type $F$-schemes $X$ and $Y$, $Z_W(X \times_F Y) = Z_W(X) *_W Z_W(Y)$ in
$W(\mathbb{Z})$. -/
theorem hasseWeilWittVector_pullback (a : X ⟶ Spec (.of F)) (b : Y ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a] [LocallyOfFiniteType b] [QuasiCompact b] :
    hasseWeilWittVector (pullback.fst a b ≫ a) =
      hasseWeilWittVector a * hasseWeilWittVector b := by
  refine BigWittVector.ext_of_ghostComponent fun r hr ↦ ?_
  rw [ghostComponent_hasseWeilWittVector _ hr, BigWittVector.ghostComponent_mul,
    ghostComponent_hasseWeilWittVector a hr, ghostComponent_hasseWeilWittVector b hr,
    a.extensionPointCount_pullback b r, Nat.cast_mul]

/-- Extension point counts under finite-field base change $X_E = X \times_{\mathrm{Spec}\,F}
\mathrm{Spec}\,E$ for a degree-$r$ extension $E / F$: $N_m(X_E / E) = N_{m r}(X / F)$. -/
theorem extensionPointCount_baseChange (a : X ⟶ Spec (.of F))
    (E : Type u) [Field E] [Finite E] [Algebra F E] {r : ℕ} (hr : 1 ≤ r)
    (hdeg : Module.finrank F E = r) (m : ℕ) :
    (pullback.snd a (Spec.map (CommRingCat.ofHom (algebraMap F E)))).extensionPointCount m =
      a.extensionPointCount (m * r) := by
  rcases m with _ | k
  · simp
  · let sE : Spec (.of E) ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom (algebraMap F E))
    let aE : pullback a sE ⟶ Spec (.of E) := pullback.snd a sE
    let _ : CharP E (ringChar E) := ringChar.charP E
    let _ : CharP F (ringChar F) := ringChar.charP F
    let L := ULift.{u} (FiniteField.Extension E (ringChar E) (k + 1))
    let _ : Algebra F L := RingHom.toAlgebra ((algebraMap E L).comp (algebraMap F E))
    let _ : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq' rfl
    have hEL : Module.finrank E L = k + 1 := by
      rw [(ULift.algEquiv (R := E)
        (A := FiniteField.Extension E (ringChar E) (k + 1))).toLinearEquiv.finrank_eq,
        FiniteField.finrank_extension]
    have hFL : Module.finrank F L = (k + 1) * r := by
      rw [← Module.finrank_mul_finrank F E L, hdeg, hEL, mul_comm]
    have hm1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hmr : (k + 1) * r ≠ 0 := Nat.mul_ne_zero hm1 (by omega)
    rw [aE.extensionPointCount_of_neZero (k + 1),
      ← a.numberOfRationalPoints_eq_extensionPointCount L hFL hmr,
      Scheme.Hom.numberOfRationalPoints_def, Scheme.Hom.numberOfRationalPoints_def]
    let sLE : Spec (.of L) ⟶ Spec (.of E) := Spec.map (CommRingCat.ofHom (algebraMap E L))
    let sLF : Spec (.of L) ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom (algebraMap F L))
    have hscomp : sLE ≫ sE = sLF := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine Nat.card_congr
      { toFun := fun y ↦ ⟨y.1 ≫ pullback.fst a sE, by
          rw [Category.assoc, pullback.condition, ← Category.assoc, y.2, hscomp]⟩
        invFun := fun x ↦ ⟨pullback.lift x.1 sLE (by rw [x.2, hscomp]), pullback.lift_snd _ _ _⟩
        left_inv := fun y ↦ Subtype.ext <| by
          apply pullback.hom_ext
          · simp
          · simp only [pullback.lift_snd]
            exact y.2.symm
        right_inv := fun x ↦ Subtype.ext (pullback.lift_fst _ _ _) }

/-- **Proposition 3.1 (Frobenius part, `finitefieldcase.tex`)**:
For any finite-type $F$-scheme $a : X \to \mathrm{Spec}\,F$ and any degree-$r$ finite extension
$E / F$ ($r \ge 1$), $\mathrm{Fr}_r(Z_W(X / F)) = Z_W(X_E / E)$ in $W(\mathbb{Z})$. -/
theorem frobenius_hasseWeilWittVector (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a]
    (E : Type u) [Field E] [Finite E] [Algebra F E] {r : ℕ} (hr : 1 ≤ r)
    (hdeg : Module.finrank F E = r) :
    BigWittVector.frobenius r hr (hasseWeilWittVector a) =
      hasseWeilWittVector (pullback.snd a (Spec.map (CommRingCat.ofHom (algebraMap F E)))) := by
  refine BigWittVector.ext_of_ghostComponent fun m hm ↦ ?_
  rw [BigWittVector.ghostComponent_frobenius,
    ghostComponent_hasseWeilWittVector a (Nat.mul_pos hm hr),
    ghostComponent_hasseWeilWittVector _ hm,
    extensionPointCount_baseChange a E hr hdeg m]

private lemma complex_factorization_of_coeff_zero_eq_one (p : Polynomial ℤ) (hp0 : p.coeff 0 = 1) :
    ∃ α : Multiset ℂ,
      p.map (Int.castRingHom ℂ) = (α.map fun z ↦ 1 - Polynomial.C z * Polynomial.X).prod := by
  let q : Polynomial ℂ := p.map (Int.castRingHom ℂ)
  let α : Multiset ℂ := q.roots.map Inv.inv
  have hq0 : q.coeff 0 = 1 := by simp [q, hp0]
  have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hq0
  have hcard_roots : q.roots.card = q.natDegree :=
    (IsAlgClosed.splits q).natDegree_eq_card_roots.symm
  have hprod_lin :
      q = Polynomial.C q.leadingCoeff *
        (q.roots.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_roots).symm
  have hroot_ne_zero : ∀ ρ ∈ q.roots, ρ ≠ 0 := fun ρ hρ h0 ↦ by
    have hIsRoot : q.IsRoot ρ := (Polynomial.mem_roots hq_ne).mp hρ
    rw [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, hq0] at hIsRoot
    exact one_ne_zero hIsRoot
  have hterm :
      (q.roots.map fun ρ ↦ Polynomial.X - Polynomial.C ρ) =
        (q.roots.map fun ρ ↦ Polynomial.C (-ρ) * (1 - Polynomial.C ρ⁻¹ * Polynomial.X)) := by
    refine Multiset.map_congr rfl fun ρ hρ ↦ ?_
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ (hroot_ne_zero ρ hρ)]
    simp only [map_neg, map_one]; ring
  have hprod_split :
      (q.roots.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod =
        Polynomial.C (q.roots.map fun ρ ↦ -ρ).prod *
          (α.map fun z ↦ 1 - Polynomial.C z * Polynomial.X).prod := by
    rw [hterm, Multiset.prod_map_mul]
    congr 1
    · rw [map_multiset_prod, Multiset.map_map]; rfl
    · rw [Multiset.map_map]; rfl
  have hconst : q.leadingCoeff * (q.roots.map fun ρ ↦ -ρ).prod = 1 := by
    have heval := congrArg (Polynomial.eval 0) hprod_lin
    rw [← Polynomial.coeff_zero_eq_eval_zero, hq0, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map] at heval
    have hmap : (q.roots.map ((Polynomial.eval 0) ∘ fun ρ ↦ Polynomial.X - Polynomial.C ρ)) =
        (q.roots.map fun ρ ↦ -ρ) := Multiset.map_congr rfl fun _ _ ↦ by simp
    rw [hmap] at heval; exact heval.symm
  refine ⟨α, ?_⟩
  change q = _
  rw [hprod_lin, hprod_split, ← mul_assoc, ← map_mul, hconst, map_one, one_mul]

private lemma series_teichmuller_mul_one_sub_complex (z : ℂ) :
    (BigWittVector.teichmuller z).series * (1 - PowerSeries.C z * PowerSeries.X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, BigWittVector.series_teichmuller]
  rcases n with _ | m
  · simp [PowerSeries.constantCoeff_mk]
  · have hmul :
        (PowerSeries.mk fun k ↦ z ^ k) * (PowerSeries.C z * PowerSeries.X) =
          PowerSeries.X * ((PowerSeries.mk fun k ↦ z ^ k) * PowerSeries.C z) := by
      ring
    rw [hmul, PowerSeries.coeff_succ_X_mul]
    simp [PowerSeries.coeff_mk, pow_succ]

private lemma series_multiset_sum_teichmuller_mul_prod (s : Multiset ℂ) :
    ((s.map BigWittVector.teichmuller).sum).series *
      (s.map fun z ↦ (1 - PowerSeries.C z * PowerSeries.X : PowerSeries ℂ)).prod = 1 := by
  induction s using Multiset.induction with
  | empty => simp [BigWittVector.series_zero]
  | cons z t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, BigWittVector.series_add]
    calc
      ((BigWittVector.teichmuller z).series * ((t.map BigWittVector.teichmuller).sum).series) *
          ((1 - PowerSeries.C z * PowerSeries.X) *
            (t.map fun w ↦ (1 - PowerSeries.C w * PowerSeries.X : PowerSeries ℂ)).prod)
        = ((BigWittVector.teichmuller z).series * (1 - PowerSeries.C z * PowerSeries.X)) *
          (((t.map BigWittVector.teichmuller).sum).series *
            (t.map fun w ↦ (1 - PowerSeries.C w * PowerSeries.X : PowerSeries ℂ)).prod) := by ring
      _ = 1 * 1 := by rw [series_teichmuller_mul_one_sub_complex z, ih]
      _ = 1 := mul_one 1

private lemma coe_prod_one_sub_polynomial (s : Multiset ℂ) :
    (((s.map fun z ↦ 1 - Polynomial.C z * Polynomial.X).prod : Polynomial ℂ) : PowerSeries ℂ) =
      (s.map fun z ↦ (1 - PowerSeries.C z * PowerSeries.X : PowerSeries ℂ)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons z t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, ih]

/-- **Teichmüller Presentation (`finitefieldcase.tex`, §3, after Proposition 3.1)**:
For any separated, quasi-compact, locally finite-type $F$-scheme $a : X \to \mathrm{Spec}\,F$ over
a finite field $F$ (covering all quasi-projective varieties over $F$), Dwork–Grothendieck
rationality yields finite multisets $\alpha_0, \alpha_1$ of complex inverse roots such that in
$W(\mathbb{C})$,
$Z_W(X) = \sum_{i \in \{0, 1\}} (-1)^i \sum_{\alpha \in \alpha_i} [\alpha]$.
Proved under standard Lean axioms. -/
theorem hasseWeilWittVector_map_complex_eq_sum_teichmuller
    (a : X ⟶ Spec (.of F)) [IsSeparated a] [QuasiCompact a] [LocallyOfFiniteType a] :
    ∃ α : Fin 2 → Multiset ℂ,
      BigWittVector.map (Int.castRingHom ℂ) (hasseWeilWittVector a) =
        ∑ i : Fin 2, (-1 : ℤ) ^ i.1 • ((α i).map BigWittVector.teichmuller).sum := by
  obtain ⟨P, Q, hP0, hQ0, hrat⟩ := AlgebraicGeometry.Dwork.dwork_hasseWeilZeta_rational_proof a
  obtain ⟨αP, hαP⟩ := complex_factorization_of_coeff_zero_eq_one P hP0
  obtain ⟨αQ, hαQ⟩ := complex_factorization_of_coeff_zero_eq_one Q hQ0
  refine ⟨fun i ↦ if i.1 = 0 then αQ else αP, ?_⟩
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, ↓reduceIte, pow_zero, one_zsmul, Fin.val_one, one_ne_zero, pow_one,
    neg_one_zsmul, ← sub_eq_add_neg]
  let WQ : BigWittVector ℂ := (αQ.map BigWittVector.teichmuller).sum
  let WP : BigWittVector ℂ := (αP.map BigWittVector.teichmuller).sum
  let W : BigWittVector ℂ := WQ - WP
  change BigWittVector.map (Int.castRingHom ℂ) (hasseWeilWittVector a) = W
  have hZ_series :
      (BigWittVector.map (Int.castRingHom ℂ) (hasseWeilWittVector a)).series =
        a.hasseWeilZeta.map (Rat.castHom ℂ) := by
    have hcomp : Int.castRingHom ℂ = (Rat.castHom ℂ).comp (Int.castRingHom ℚ) := by ext; simp
    rw [hcomp, ← BigWittVector.map_map, BigWittVector.series_map,
      series_map_intCast_hasseWeilWittVector]
  have hpoly_map : ∀ p : Polynomial ℤ,
      ((p.map (Int.castRingHom ℚ)).toPowerSeries).map (Rat.castHom ℂ) =
        ((p.map (Int.castRingHom ℂ) : Polynomial ℂ) : PowerSeries ℂ) := fun p ↦ by
    ext n; simp
  have hratC := congrArg (PowerSeries.map (Rat.castHom ℂ)) hrat
  rw [map_mul, hpoly_map Q, hpoly_map P, hαQ, hαP,
    coe_prod_one_sub_polynomial αQ, coe_prod_one_sub_polynomial αP] at hratC
  set sQ : PowerSeries ℂ :=
    (αQ.map fun z ↦ (1 - PowerSeries.C z * PowerSeries.X : PowerSeries ℂ)).prod
  set sP : PowerSeries ℂ :=
    (αP.map fun z ↦ (1 - PowerSeries.C z * PowerSeries.X : PowerSeries ℂ)).prod
  have hWQ : WQ.series * sQ = 1 := series_multiset_sum_teichmuller_mul_prod αQ
  have hWP : WP.series * sP = 1 := series_multiset_sum_teichmuller_mul_prod αP
  have hW_add : W.series * WP.series = WQ.series := by
    have h : W + WP = WQ := sub_add_cancel WQ WP
    have h' := congrArg BigWittVector.series h
    rwa [BigWittVector.series_add] at h'
  have hW_mul : sQ * W.series = sP := by
    calc
      sQ * W.series = sQ * (W.series * (WP.series * sP)) := by rw [hWP, mul_one]
      _ = ((W.series * WP.series) * sQ) * sP := by ring
      _ = (WQ.series * sQ) * sP := by rw [hW_add]
      _ = 1 * sP := by rw [hWQ]
      _ = sP := one_mul sP
  have hunit : IsUnit sQ := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_multiset_prod]
    have h1 : (αQ.map (PowerSeries.constantCoeff ∘
        fun z : ℂ ↦ (1 - PowerSeries.C z * PowerSeries.X : PowerSeries ℂ))).prod = 1 :=
      Multiset.prod_eq_one fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
        simp
    rw [Multiset.map_map, h1]
    exact isUnit_one
  refine BigWittVector.ext ?_
  rw [hZ_series]
  exact hunit.mul_left_cancel (hratC.trans hW_mul.symm)

/-- **Deligne–Ramachandran Smooth-Proper Purity Refinement (`finitefieldcase.tex`, line 35)**:
For a smooth proper morphism $a : X \to \mathrm{Spec}\,F$ of pure relative dimension $d$ over a
finite field $F$, `AlgebraicGeometry.deligne_weil_theorem` refines the Teichmüller presentation to
pure-weight Frobenius eigenvalues $\alpha_0, \dots, \alpha_{2d}$ with $|\alpha| = q^{i/2}$ such
that in $W(\mathbb{C})$,
$Z_W(X) = \sum_{i = 0}^{2d} (-1)^i \sum_{\alpha \in \alpha_i} [\alpha]$. -/
theorem hasseWeilWittVector_map_complex_eq_sum_teichmuller_of_smoothProper
    {d : ℕ} (a : X ⟶ Spec (.of F)) [IsProper a] [SmoothOfRelativeDimension d a] :
    ∃ α : Fin (2 * d + 1) → Multiset ℂ,
      (∀ (i : Fin (2 * d + 1)), ∀ z ∈ α i,
        ‖z‖ = (Nat.card F : ℝ) ^ ((i.1 : ℝ) / 2)) ∧
      BigWittVector.map (Int.castRingHom ℂ) (hasseWeilWittVector a) =
        ∑ i : Fin (2 * d + 1), (-1 : ℤ) ^ i.1 • ((α i).map BigWittVector.teichmuller).sum := by
  obtain ⟨_, α, _, _, hnorm, _, htrace⟩ :=
    AlgebraicGeometry.deligne_weil_complex_factorization_and_trace (d := d) a
  refine ⟨α, hnorm, BigWittVector.ext_of_ghostComponent fun m hm ↦ ?_⟩
  rw [BigWittVector.ghostComponent_map, ghostComponent_hasseWeilWittVector a hm,
    eq_intCast, Int.cast_natCast, htrace m hm, ← BigWittVector.ghostAddHom_apply m, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  induction (α i) using Multiset.induction with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, map_add, BigWittVector.ghostAddHom_apply,
      BigWittVector.ghostComponent_teichmuller z hm, ih]

end Section3HasseWeilWitt

end Papers.arxiv_1707_03479
