module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Casale, "A note on integrating
   products of linear forms over the unit simplex", arXiv:1704.05867 (v5),
   https://arxiv.org/abs/1704.05867. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_1704_05867.Defs
import Papers.arxiv_1704_05867.SimplexIntegral

/-!
# Eulerian Explicit Formula for Normalizing Constants and Simplex Integrals

This module formalizes the second explicit multiclass formula in Section 2.2.2
(Eq. 11, `7359967.tex:150–155`) of Giuliano Casale, *A note on integrating products
of linear forms over the unit simplex* (`arXiv:1704.05867v5`), proved entirely under standard
Lean axioms via formal power series and Eulerian-type polynomials.

## Main declarations

* `Papers.arxiv_1704_05867.simplexLattice`: the finite lattice simplex
  $\{\boldsymbol{h} \in \mathbb{N}^n \mid \sum_{i=1}^n h_i \le N\}$.
* `Papers.arxiv_1704_05867.powPowerSeries`: the formal power series
  $\sum_{m=0}^{\infty} m^k X^m \in \mathbb{R}[[X]]$.
* `Papers.arxiv_1704_05867.eulerianPoly`: the Eulerian-type polynomial $A_k(X)$ satisfying
  $(1 - X)^{k+1} \sum_{m=0}^\infty m^k X^m = A_k(X)$, $\deg A_k \le k$, and $A_k(1) = k!$.
* `Papers.arxiv_1704_05867.sum_simplexLattice_alternating_prod_pow`: the multivariate alternating
  binomial-power identity
  $\sum_{h_1 + \cdots + h_n \le N} (-1)^{N - h} \binom{N + n - 1}{N - h} \prod_{i=1}^n h_i^{k_i}
  = \prod_{i=1}^n k_i!$ for $N = \sum_{i=1}^n k_i$.
* `Papers.arxiv_1704_05867.normalizingConstant_eq_explicit2`: Equation (11)
  (`7359967.tex:153`), expressing $G(\boldsymbol{\theta}, \boldsymbol{N})$ as an alternating
  sum over `simplexLattice n (totalPop N)`.
* `Papers.arxiv_1704_05867.simplexIntegral_eq_explicit2`: the corresponding explicit formula for
  the simplex integral $J(\boldsymbol{\theta}, \boldsymbol{N})$ obtained by combining Equation (3)
  and Equation (11).

## Source correspondence

* `7359967.tex:150–155` (Eq. 11): `simplexLattice`,
  `normalizingConstant_eq_explicit2`, `simplexIntegral_eq_explicit2`.
-/

public section

namespace Papers.arxiv_1704_05867

/-! ### 1. The Lattice Simplex Index Set -/

/-- The finite index set of nonnegative integer vectors $\boldsymbol{h} \in \mathbb{N}^n$ with
total sum $\sum_{i=1}^n h_i \le N$. -/
def simplexLattice (n N : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.range (N + 1)).biUnion fun s ↦
    Finset.piAntidiag (Finset.univ : Finset (Fin n)) s

theorem simplexLattice_def (n N : ℕ) :
    simplexLattice n N =
      (Finset.range (N + 1)).biUnion fun s ↦
        Finset.piAntidiag (Finset.univ : Finset (Fin n)) s := by rfl

/-- Membership characterization for the lattice simplex:
$\boldsymbol{h} \in \mathrm{simplexLattice}(n, N) \iff \sum_{i=1}^n h_i \le N$. -/
@[simp]
theorem mem_simplexLattice_iff {n N : ℕ} {h : Fin n → ℕ} :
    h ∈ simplexLattice n N ↔ ∑ i : Fin n, h i ≤ N := by
  rw [simplexLattice_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨s, hs, hh⟩
    rw [Finset.mem_range] at hs
    rw [Finset.mem_piAntidiag] at hh
    have hsum : ∑ i : Fin n, h i = s := hh.1
    omega
  · intro hle
    refine ⟨∑ i : Fin n, h i, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), ?_⟩
    rw [Finset.mem_piAntidiag]
    exact ⟨rfl, fun i _ ↦ Finset.mem_univ i⟩

/-- Decomposition of a sum over the lattice simplex by total coordinate sum
$s = \sum_{i=1}^n h_i \in \{0, \dots, N\}$. -/
theorem sum_simplexLattice_eq_sum_range {n N : ℕ} (f : (Fin n → ℕ) → ℝ) :
    ∑ h ∈ simplexLattice n N, f h =
      ∑ s ∈ Finset.range (N + 1),
        ∑ h ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) s, f h := by
  rw [simplexLattice_def, Finset.sum_biUnion]
  intro s₁ _ s₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro h h₁ h₂
  rw [Finset.mem_piAntidiag] at h₁ h₂
  exact hne (h₁.1.symm.trans h₂.1)

/-! ### 2. Formal Power Series and Eulerian-Type Polynomials -/

/-- The formal power series $\sum_{m=0}^{\infty} m^k X^m \in \mathbb{R}[[X]]$. -/
noncomputable def powPowerSeries (k : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun m ↦ (m : ℝ) ^ k

theorem powPowerSeries_def (k : ℕ) :
    powPowerSeries k = PowerSeries.mk fun m ↦ (m : ℝ) ^ k := by rfl

/-- The $m$-th coefficient of `powPowerSeries k` is $m^k$. -/
@[simp]
theorem coeff_powPowerSeries (k m : ℕ) :
    PowerSeries.coeff m (powPowerSeries k) = (m : ℝ) ^ k := by
  rw [powPowerSeries_def, PowerSeries.coeff_mk]

/-- The Eulerian-type polynomial $A_k(X) \in \mathbb{R}[X]$ satisfying
$(1 - X)^{k+1} \sum_{m=0}^\infty m^k X^m = A_k(X)$, defined recursively by
$A_0(X) = 1$ and $A_{k+1}(X) = X (1 - X) A_k'(X) + (k + 1) X A_k(X)$. -/
noncomputable def eulerianPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 =>
      Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (eulerianPoly k) +
        Polynomial.C ((k + 1 : ℕ) : ℝ) * Polynomial.X * eulerianPoly k

/-- Base value $A_0(X) = 1$. -/
@[simp]
theorem eulerianPoly_zero : eulerianPoly 0 = 1 := by rfl

/-- Recurrence relation $A_{k+1}(X) = X (1 - X) A_k'(X) + (k + 1) X A_k(X)$. -/
theorem eulerianPoly_succ (k : ℕ) :
    eulerianPoly (k + 1) =
      Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (eulerianPoly k) +
        Polynomial.C ((k + 1 : ℕ) : ℝ) * Polynomial.X * eulerianPoly k := by rfl

/-- The degree of the Eulerian-type polynomial $A_k(X)$ is at most $k$. -/
theorem natDegree_eulerianPoly_le (k : ℕ) : (eulerianPoly k).natDegree ≤ k := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [eulerianPoly_succ]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · by_cases hd : Polynomial.derivative (eulerianPoly k) = 0
        · simp [hd]
        · have hkpos : 1 ≤ k := by
            cases k with
            | zero =>
                simp [eulerianPoly_zero] at hd
            | succ m =>
                omega
          have hX : (Polynomial.X * (1 - Polynomial.X) : Polynomial ℝ).natDegree ≤ 2 := by
            refine le_trans (Polynomial.natDegree_mul_le) ?_
            have h1X : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
              rw [sub_eq_add_neg]
              refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
              · simp
              · simp
            have hX1 : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
            omega
          have hderiv :
              (Polynomial.derivative (eulerianPoly k)).natDegree ≤ k - 1 :=
            le_trans (Polynomial.natDegree_derivative_le (eulerianPoly k))
              (Nat.sub_le_sub_right ih 1)
          have hmul :=
            Polynomial.natDegree_mul_le (p := Polynomial.X * (1 - Polynomial.X))
              (q := Polynomial.derivative (eulerianPoly k))
          omega
      · have hCX :
            (Polynomial.C ((k + 1 : ℕ) : ℝ) * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
          refine le_trans Polynomial.natDegree_mul_le ?_
          simp
        have hmul :=
          Polynomial.natDegree_mul_le
            (p := Polynomial.C ((k + 1 : ℕ) : ℝ) * Polynomial.X)
            (q := eulerianPoly k)
        omega

/-- Evaluation of the Eulerian-type polynomial $A_k(X)$ at $X = 1$ gives $k!$. -/
theorem eval_one_eulerianPoly (k : ℕ) : (eulerianPoly k).eval 1 = (k.factorial : ℝ) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [eulerianPoly_succ]
      simp [ih, Nat.factorial_succ]

/-- The Euler operator $\theta = X \frac{d}{dX}$ on formal power series, multiplying the $m$-th
coefficient by $m$. -/
private noncomputable def thetaOp (f : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m ↦ (m : ℝ) * PowerSeries.coeff m f

private theorem coeff_thetaOp (f : PowerSeries ℝ) (m : ℕ) :
    PowerSeries.coeff m (thetaOp f) = (m : ℝ) * PowerSeries.coeff m f := by
  rw [thetaOp, PowerSeries.coeff_mk]

private theorem thetaOp_powPowerSeries (k : ℕ) :
    thetaOp (powPowerSeries k) = powPowerSeries (k + 1) := by
  ext m
  rw [coeff_thetaOp, coeff_powPowerSeries, coeff_powPowerSeries, pow_succ']

private theorem thetaOp_mul (f g : PowerSeries ℝ) :
    thetaOp (f * g) = thetaOp f * g + f * thetaOp g := by
  ext m
  rw [coeff_thetaOp, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hsum : (m : ℝ) = (p.1 : ℝ) + (p.2 : ℝ) := by
    exact_mod_cast (Finset.mem_antidiagonal.mp hp).symm
  rw [coeff_thetaOp, coeff_thetaOp, hsum]
  ring

private theorem thetaOp_one_sub_X :
    thetaOp (1 - PowerSeries.X) = -PowerSeries.X := by
  ext m
  rw [coeff_thetaOp, map_neg, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X]
  rcases m with _ | _ | m <;> simp

private theorem thetaOp_one_sub_X_pow_succ (r : ℕ) :
    thetaOp ((1 - PowerSeries.X) ^ (r + 1)) =
      -PowerSeries.C ((r + 1 : ℕ) : ℝ) * PowerSeries.X * (1 - PowerSeries.X) ^ r := by
  induction r with
  | zero =>
      simp [thetaOp_one_sub_X]
  | succ r ih =>
      rw [pow_succ', thetaOp_mul, thetaOp_one_sub_X, ih]
      rw [show ((r + 1 + 1 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        map_add, map_one]
      ring

private theorem thetaOp_coe_polynomial (p : Polynomial ℝ) :
    thetaOp (p : PowerSeries ℝ) =
      ((Polynomial.X * Polynomial.derivative p : Polynomial ℝ) : PowerSeries ℝ) := by
  ext m
  rw [coeff_thetaOp, Polynomial.coeff_coe, Polynomial.coeff_coe]
  cases m with
  | zero =>
      simp
  | succ n =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring

/-- Fundamental formal power series identity for Eulerian-type polynomials:
$(1 - X)^{k+1} \sum_{m=0}^\infty m^k X^m = A_k(X)$. -/
theorem one_sub_X_pow_mul_powPowerSeries (k : ℕ) :
    ((1 - PowerSeries.X) ^ (k + 1)) * powPowerSeries k =
      (eulerianPoly k : PowerSeries ℝ) := by
  induction k with
  | zero =>
      ext m
      rw [pow_one, sub_mul, one_mul, map_sub, eulerianPoly_zero, Polynomial.coe_one,
        PowerSeries.coeff_one, coeff_powPowerSeries]
      cases m with
      | zero =>
          simp
      | succ n =>
          simp [PowerSeries.coeff_succ_X_mul]
  | succ k ih =>
      have htheta := congrArg thetaOp ih
      rw [thetaOp_mul, thetaOp_one_sub_X_pow_succ, thetaOp_powPowerSeries,
        thetaOp_coe_polynomial] at htheta
      have hmul := congrArg (fun f : PowerSeries ℝ ↦ (1 - PowerSeries.X) * f) htheta
      have hsub :
          (1 - PowerSeries.X) *
            (-PowerSeries.C ((k + 1 : ℕ) : ℝ) * PowerSeries.X * (1 - PowerSeries.X) ^ k *
              powPowerSeries k) =
          -PowerSeries.C ((k + 1 : ℕ) : ℝ) * PowerSeries.X *
            (eulerianPoly k : PowerSeries ℝ) := by
        rw [← ih]
        ring
      have hlhs :
          (1 - PowerSeries.X) *
            (-PowerSeries.C ((k + 1 : ℕ) : ℝ) * PowerSeries.X * (1 - PowerSeries.X) ^ k *
              powPowerSeries k +
              (1 - PowerSeries.X) ^ (k + 1) * powPowerSeries (k + 1)) =
          -PowerSeries.C ((k + 1 : ℕ) : ℝ) * PowerSeries.X *
            (eulerianPoly k : PowerSeries ℝ) +
            (1 - PowerSeries.X) ^ (k + 2) * powPowerSeries (k + 1) := by
        rw [mul_add, hsub]
        ring
      rw [hlhs] at hmul
      have hEq :
          (1 - PowerSeries.X) ^ (k + 2) * powPowerSeries (k + 1) =
            (1 - PowerSeries.X) *
              ((Polynomial.X * Polynomial.derivative (eulerianPoly k) : Polynomial ℝ) :
                PowerSeries ℝ) +
              PowerSeries.C ((k + 1 : ℕ) : ℝ) * PowerSeries.X *
                (eulerianPoly k : PowerSeries ℝ) := by
        linear_combination hmul
      rw [hEq, eulerianPoly_succ]
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_X, Polynomial.coe_C]
      ring

/-! ### 3. Multivariate Alternating Binomial-Power Identity -/

private theorem coeff_one_sub_X_pow (r m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.X : PowerSeries ℝ) ^ r) =
      (-1 : ℝ) ^ m * (Nat.choose r m : ℝ) := by
  induction r generalizing m with
  | zero =>
      cases m <;> simp
  | succ r ih =>
      rw [pow_succ, mul_sub, mul_one, mul_comm _ PowerSeries.X, map_sub]
      cases m with
      | zero =>
          simp [ih 0]
      | succ m =>
          rw [PowerSeries.coeff_succ_X_mul, ih (m + 1), ih m, Nat.choose_succ_succ, Nat.cast_add,
            pow_succ]
          ring

private theorem coeff_prod_powerSeries {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (f : ι → PowerSeries ℝ) (s : ℕ) :
    PowerSeries.coeff s (∏ i ∈ I, f i) =
      ∑ h ∈ Finset.piAntidiag I s, ∏ i ∈ I, PowerSeries.coeff (h i) (f i) := by
  classical
  induction I using Finset.induction_on generalizing s with
  | empty =>
      cases s with
      | zero => simp
      | succ s => simp [Finset.piAntidiag_empty_of_ne_zero]
  | insert a I ha ih =>
      rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
      simp_rw [ih]
      rw [Finset.piAntidiag_insert ha, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hga : g a = 0 := by
            by_contra hne
            exact ha ((Finset.mem_piAntidiag.mp hg).2 a hne)
          rw [Finset.prod_insert ha]
          simp only [↓reduceIte, hga, zero_add]
          congr 1
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
          simp [hia]
        · intro g₁ _ g₂ _ heq
          ext j
          have hj := congrFun heq j
          exact Nat.add_right_cancel hj
      · intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro h h₁ h₂
        rw [Finset.mem_image] at h₁ h₂
        rcases h₁ with ⟨g₁, hg₁, rfl⟩
        rcases h₂ with ⟨g₂, hg₂, heq⟩
        have hg₁a : g₁ a = 0 := by
          by_contra h0
          exact ha ((Finset.mem_piAntidiag.mp hg₁).2 a h0)
        have hg₂a : g₂ a = 0 := by
          by_contra h0
          exact ha ((Finset.mem_piAntidiag.mp hg₂).2 a h0)
        have hfst : p₁.1 = p₂.1 := by
          have haeq := congrFun heq a
          simpa [hg₁a, hg₂a] using haeq.symm
        have hsnd : p₁.2 = p₂.2 := by
          have h1 : ∑ i ∈ I, g₁ i = p₁.2 := (Finset.mem_piAntidiag.mp hg₁).1
          have h2 : ∑ i ∈ I, g₂ i = p₂.2 := (Finset.mem_piAntidiag.mp hg₂).1
          have hsum : ∑ i ∈ I, g₁ i = ∑ i ∈ I, g₂ i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
            have hieq := congrFun heq i
            simpa [hia] using hieq.symm
          omega
        exact hne (Prod.ext hfst hsnd)

private theorem coe_prod_polynomial {ι : Type*} (I : Finset ι) (p : ι → Polynomial ℝ) :
    ((∏ i ∈ I, p i : Polynomial ℝ) : PowerSeries ℝ) = ∏ i ∈ I, (p i : PowerSeries ℝ) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih]

private theorem eval_one_eq_sum_range_coeff_of_natDegree_le (Q : Polynomial ℝ) {N : ℕ}
    (hdeg : Q.natDegree ≤ N) :
    Q.eval 1 = ∑ r ∈ Finset.range (N + 1), Q.coeff r := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  exact Finset.sum_congr rfl fun r _ ↦ by simp

/-- Multivariate alternating binomial-power identity on the lattice simplex: for $n \ge 1$ and
exponents $k_1, \dots, k_n \in \mathbb{N}$ with $N = \sum_{i=1}^n k_i$,
$$\sum_{\boldsymbol{h} \ge \boldsymbol{0} : \sum_i h_i \le N}
  (-1)^{N - \sum_i h_i} \binom{N + n - 1}{N - \sum_i h_i} \prod_{i=1}^n h_i^{k_i}
  = \prod_{i=1}^n k_i!.$$ -/
theorem sum_simplexLattice_alternating_prod_pow {n : ℕ} [NeZero n] (k : Fin n → ℕ) :
    ∑ h ∈ simplexLattice n (∑ i : Fin n, k i),
      (-1 : ℝ) ^ ((∑ i : Fin n, k i) - ∑ i : Fin n, h i) *
        (Nat.choose ((∑ i : Fin n, k i) + n - 1)
          ((∑ i : Fin n, k i) - ∑ i : Fin n, h i) : ℝ) *
        ∏ i : Fin n, (h i : ℝ) ^ k i =
      ∏ i : Fin n, ((k i).factorial : ℝ) := by
  set N : ℕ := ∑ i : Fin n, k i
  let F : PowerSeries ℝ :=
    (1 - PowerSeries.X) ^ (N + n - 1) * ∏ i : Fin n, powPowerSeries (k i)
  let Q : Polynomial ℝ := ∏ i : Fin n, eulerianPoly (k i)
  have hLHS :
      PowerSeries.coeff N F =
        ∑ h ∈ simplexLattice n N,
          (-1 : ℝ) ^ (N - ∑ i : Fin n, h i) *
            (Nat.choose (N + n - 1) (N - ∑ i : Fin n, h i) : ℝ) *
            ∏ i : Fin n, (h i : ℝ) ^ k i := by
    rw [show PowerSeries.coeff N F =
        ∑ p ∈ Finset.antidiagonal N,
          PowerSeries.coeff p.1 ((1 - PowerSeries.X : PowerSeries ℝ) ^ (N + n - 1)) *
            PowerSeries.coeff p.2 (∏ i : Fin n, powPowerSeries (k i)) from
      PowerSeries.coeff_mul N _ _]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_simplexLattice_eq_sum_range,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsle : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    dsimp only
    rw [Nat.succ_sub_one, Nat.sub_sub_self hsle, coeff_one_sub_X_pow, coeff_prod_powerSeries,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hsum : ∑ i : Fin n, h i = s := (Finset.mem_piAntidiag.mp hh).1
    simp_rw [coeff_powPowerSeries, hsum]
  have h1X_F : (1 - PowerSeries.X) * F = (Q : PowerSeries ℝ) := by
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hexp : N + n - 1 + 1 = ∑ i : Fin n, (k i + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
      omega
    calc
      (1 - PowerSeries.X) * F
          = (1 - PowerSeries.X) ^ (N + n - 1 + 1) * ∏ i : Fin n, powPowerSeries (k i) := by
              dsimp only [F]
              rw [pow_succ', mul_assoc]
      _ = (∏ i : Fin n, (1 - PowerSeries.X) ^ (k i + 1)) *
            ∏ i : Fin n, powPowerSeries (k i) := by
              rw [hexp, Finset.prod_pow_eq_pow_sum]
      _ = ∏ i : Fin n, ((1 - PowerSeries.X) ^ (k i + 1) * powPowerSeries (k i)) := by
              rw [Finset.prod_mul_distrib]
      _ = ∏ i : Fin n, (eulerianPoly (k i) : PowerSeries ℝ) := by
              refine Finset.prod_congr rfl fun i _ ↦ one_sub_X_pow_mul_powPowerSeries (k i)
      _ = (Q : PowerSeries ℝ) := by
              dsimp only [Q]
              rw [coe_prod_polynomial]
  have hinv : powPowerSeries 0 * (1 - PowerSeries.X) = 1 := by
    have h0 := one_sub_X_pow_mul_powPowerSeries 0
    simpa [pow_one, mul_comm] using h0
  have hF_eq : F = powPowerSeries 0 * (Q : PowerSeries ℝ) := by
    calc
      F = (powPowerSeries 0 * (1 - PowerSeries.X)) * F := by rw [hinv, one_mul]
      _ = powPowerSeries 0 * ((1 - PowerSeries.X) * F) := by rw [mul_assoc]
      _ = powPowerSeries 0 * (Q : PowerSeries ℝ) := by rw [h1X_F]
  have hQdeg : Q.natDegree ≤ N := by
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    exact Finset.sum_le_sum fun i _ ↦ natDegree_eulerianPoly_le (k i)
  have hRHS : PowerSeries.coeff N F = ∏ i : Fin n, ((k i).factorial : ℝ) := by
    rw [hF_eq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsimp :
        ∑ r ∈ Finset.range (N + 1),
          PowerSeries.coeff r (powPowerSeries 0) *
            PowerSeries.coeff (N - r) (Q : PowerSeries ℝ) =
        ∑ r ∈ Finset.range (N + 1), Q.coeff (N - r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [coeff_powPowerSeries, pow_zero, one_mul, Polynomial.coeff_coe]
    dsimp only
    rw [hsimp]
    have href :
        ∑ r ∈ Finset.range (N + 1), Q.coeff (N - r) =
          ∑ r ∈ Finset.range (N + 1), Q.coeff r := by
      simpa [Nat.succ_sub_one] using (Finset.sum_range_reflect (fun r ↦ Q.coeff r) (N + 1))
    rw [href, ← eval_one_eq_sum_range_coeff_of_natDegree_le Q hQdeg]
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun i _ ↦ eval_one_eulerianPoly (k i)
  rw [← hLHS, hRHS]

/-! ### 4. Main Theorems: Explicit Eulerian Formulas for $G(\boldsymbol{\theta}, \boldsymbol{N})$
and $J(\boldsymbol{\theta}, \boldsymbol{N})$ -/

private theorem stateWeight_eq_prod_coeff_mul_prod_stationLoad_factorial {n d : ℕ}
    (θ : Matrix (Fin n) (Fin d) ℝ) (k : Fin n → Fin d → ℕ) :
    (∏ i : Fin n,
      ((∏ l : Fin d, θ i l ^ k i l) / (∏ j : Fin d, ((k i j).factorial : ℝ)))) *
      (∏ i : Fin n, ((stationLoad k i).factorial : ℝ)) =
    stateWeight θ k := by
  rw [stateWeight_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

/-- Equation (11) (`7359967.tex:153`): for $n \ge 1$ stations and arbitrary demand matrix
$\boldsymbol{\theta} \in \mathbb{R}^{n \times d}$, the closed queueing network normalizing
constant $G(\boldsymbol{\theta}, \boldsymbol{N})$ admits the explicit alternating sum
$$G(\boldsymbol{\theta}, \boldsymbol{N})
  = \sum_{\boldsymbol{h} \ge \boldsymbol{0} : h \le N}
      \frac{(-1)^{N - h}}{N_1! \cdots N_d!} \binom{N + n - 1}{N - h}
      \prod_{j=1}^d \left(\sum_{i=1}^n h_i \theta_{ij}\right)^{N_j},$$
where $N = \sum_{j=1}^d N_j$ and $h = \sum_{i=1}^n h_i$. -/
theorem normalizingConstant_eq_explicit2 {n d : ℕ} [NeZero n]
    (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ) :
    normalizingConstant θ N =
      ∑ h ∈ simplexLattice n (totalPop N),
        ((-1 : ℝ) ^ (totalPop N - ∑ i : Fin n, h i) /
          ∏ j : Fin d, ((N j).factorial : ℝ)) *
        (Nat.choose (totalPop N + n - 1) (totalPop N - ∑ i : Fin n, h i) : ℝ) *
        ∏ j : Fin d, (∑ i : Fin n, (h i : ℝ) * θ i j) ^ N j := by
  have hNne : (∏ j : Fin d, ((N j).factorial : ℝ)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero _)
  have hexpand :
      ∑ h ∈ simplexLattice n (totalPop N),
        ((-1 : ℝ) ^ (totalPop N - ∑ i : Fin n, h i) /
          ∏ j : Fin d, ((N j).factorial : ℝ)) *
        (Nat.choose (totalPop N + n - 1) (totalPop N - ∑ i : Fin n, h i) : ℝ) *
        ∏ j : Fin d, (∑ i : Fin n, (h i : ℝ) * θ i j) ^ N j =
      ∑ h ∈ simplexLattice n (totalPop N),
        ∑ k ∈ stateSpace n N,
          (∏ i : Fin n,
            ((∏ l : Fin d, θ i l ^ k i l) / (∏ j : Fin d, ((k i j).factorial : ℝ)))) *
          ((-1 : ℝ) ^ (totalPop N - ∑ i : Fin n, h i) *
            (Nat.choose (totalPop N + n - 1) (totalPop N - ∑ i : Fin n, h i) : ℝ) *
            ∏ i : Fin n, (h i : ℝ) ^ stationLoad k i) := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hcomm :
        (∏ j : Fin d, (∑ i : Fin n, (h i : ℝ) * θ i j) ^ N j) =
          ∏ j : Fin d, (∑ i : Fin n, θ i j * (h i : ℝ)) ^ N j := by
      refine Finset.prod_congr rfl fun j _ ↦ congrArg (· ^ N j) ?_
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm, prod_sum_mul_pow_eq_sum_stateSpace θ N (fun i ↦ (h i : ℝ))]
    have hcancel :
        ((-1 : ℝ) ^ (totalPop N - ∑ i : Fin n, h i) /
            ∏ j : Fin d, ((N j).factorial : ℝ)) *
          (Nat.choose (totalPop N + n - 1) (totalPop N - ∑ i : Fin n, h i) : ℝ) *
          ((∏ j : Fin d, ((N j).factorial : ℝ)) *
            ∑ k ∈ stateSpace n N,
              (∏ i : Fin n,
                ((∏ l : Fin d, θ i l ^ k i l) / (∏ j : Fin d, ((k i j).factorial : ℝ)))) *
                ∏ i : Fin n, (h i : ℝ) ^ stationLoad k i) =
        ((-1 : ℝ) ^ (totalPop N - ∑ i : Fin n, h i) *
            (Nat.choose (totalPop N + n - 1) (totalPop N - ∑ i : Fin n, h i) : ℝ)) *
          ∑ k ∈ stateSpace n N,
            (∏ i : Fin n,
              ((∏ l : Fin d, θ i l ^ k i l) / (∏ j : Fin d, ((k i j).factorial : ℝ)))) *
              ∏ i : Fin n, (h i : ℝ) ^ stationLoad k i := by
      field_simp [hNne]
    rw [hcancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexpand, Finset.sum_comm, normalizingConstant_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.mul_sum]
  have hload : ∑ i : Fin n, stationLoad k i = totalPop N := sum_stationLoad_eq_totalPop hk
  have hid := sum_simplexLattice_alternating_prod_pow (stationLoad k)
  rw [hload] at hid
  rw [hid, stateWeight_eq_prod_coeff_mul_prod_stationLoad_factorial θ k]

/-- Explicit Eulerian formula for the simplex integral $J(\boldsymbol{\theta}, \boldsymbol{N})$
obtained by combining Equation (3) and Equation (11): for $n \ge 1$,
$$J(\boldsymbol{\theta}, \boldsymbol{N})
  = \frac{1}{(N + n - 1)!}
    \sum_{\boldsymbol{h} \ge \boldsymbol{0} : h \le N}
      (-1)^{N - h} \binom{N + n - 1}{N - h}
      \prod_{j=1}^d \left(\sum_{i=1}^n h_i \theta_{ij}\right)^{N_j}.$$ -/
theorem simplexIntegral_eq_explicit2 {n d : ℕ} [NeZero n]
    (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ) :
    simplexIntegral θ N =
      (1 / ((totalPop N + n - 1).factorial : ℝ)) *
        ∑ h ∈ simplexLattice n (totalPop N),
          (-1 : ℝ) ^ (totalPop N - ∑ i : Fin n, h i) *
          (Nat.choose (totalPop N + n - 1) (totalPop N - ∑ i : Fin n, h i) : ℝ) *
          ∏ j : Fin d, (∑ i : Fin n, (h i : ℝ) * θ i j) ^ N j := by
  have hNne : (∏ j : Fin d, ((N j).factorial : ℝ)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero _)
  rw [simplexIntegral_eq_normalizingConstant, normalizingConstant_eq_explicit2,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  field_simp [hNne]

end Papers.arxiv_1704_05867
