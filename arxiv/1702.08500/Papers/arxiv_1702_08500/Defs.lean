module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Power-Sum Diophantine Equation Definitions and Denominator Clearing

This module formalizes the core solution predicates, symmetric cubic substitution,
quasi-homogeneous denominator clearing, and local modulo-$9$ zero-exponent counterexample
for the Diophantine equation
$$X^3 + Y^3 + Z^3 + a U^k = \sum_{i=0}^n c_i U_i^{t_i}$$
studied by Farzali Izadi and Mehdi Baghalaghdam (`arXiv:1702.08500v1`), in Lean with standard
axioms.

## Main declarations

- `Diophantine.rhsPowerSum`, `Diophantine.IsRatPowerSumSol`, `Diophantine.IsIntPowerSumSol`:
  the right-hand power sum $\sum_{i=0}^n c_i U_i^{t_i}$ and rational/integer solution predicates.
- `Diophantine.ratPowerSumSolSet`, `Diophantine.intPowerSumSolSet`:
  sets of rational and integer solutions $(X, Y, Z, U, U_{\mathrm{vec}})$.
- `Diophantine.cube_neg_add_add_cube_neg_sub_add_cube`,
  `Diophantine.isRatPowerSumSol_neg_add_neg_sub_iff`:
  the symmetric substitution $X = -s + t_0$, $Y = -s - t_0$, $Z = s$ reducing the left-hand cubic
  sum to $-s^3 - 6 s t_0^2$ and isolating $t_0^2$.
- `Diophantine.exists_intPowerSumSol_of_isRatPowerSumSol`,
  `Diophantine.infinite_weightedRatios_of_infinite_slice`,
  `Diophantine.infinite_intPowerSumSolSet_of_infinite_slice`:
  quasi-homogeneous denominator clearing producing integer solutions preserving the weighted
  projective ratios $(X/Z, Y/Z, U^k/Z^3)$ whenever $k > 0$ and $t_i > 0$ for all $c_i \neq 0$.
- `Diophantine.int_cube_sum_add_nine_mul_ne_four`,
  `Diophantine.intPowerSumSolSet_nine_four_zero_eq_empty`:
  modulo-$9$ obstruction showing $X^3 + Y^3 + Z^3 + 9 U^k = 4$ (`c = ![4]`, `t = ![0]`) has no
  integer solutions despite admitting rational solutions.

## Source correspondence

- `main.tex` (`arXiv:1702.08500v1`):
  - Eq. `(1.3)`: `Diophantine.rhsPowerSum`, `Diophantine.IsRatPowerSumSol`,
    `Diophantine.IsIntPowerSumSol`, `Diophantine.ratPowerSumSolSet`,
    `Diophantine.intPowerSumSolSet`.
  - Eqs. `(2.1)` and `(3.1)`:
    `Diophantine.cube_neg_add_add_cube_neg_sub_add_cube`,
    `Diophantine.isRatPowerSumSol_neg_add_neg_sub_iff`.
  - Denominator-clearing step in the proofs of Main Theorems `2.1` and `3.1`:
    `Diophantine.exists_intPowerSumSol_of_isRatPowerSumSol`,
    `Diophantine.infinite_weightedRatios_of_infinite_slice`,
    `Diophantine.infinite_intPowerSumSolSet_of_infinite_slice`.

## Formalization Notes

In `arXiv:1702.08500v1`, the general setup allows $t_i \in \mathbb{N} \cup \{0\}$, so a right-hand
term with $c_i \neq 0$ and $t_i = 0$ is a fixed constant that cannot absorb denominator scaling.
In particular, `Diophantine.intPowerSumSolSet_nine_four_zero_eq_empty` shows that
$X^3 + Y^3 + Z^3 + 9 U^k = 4 \cdot U_0^0$ has empty integer solution set for every
$k \in \mathbb{N}$ by congruence modulo $9$. Denominator clearing holds under the natural
positivity condition $t_i > 0$ for every $i$ with $c_i \neq 0$
(`Diophantine.exists_intPowerSumSol_of_isRatPowerSumSol`).
-/

@[expose] public section

namespace Papers.arxiv_1702_08500

namespace Diophantine

/-! ### 1. Power-sum equation and solution sets -/

/-- The right-hand power sum $\sum_{i=0}^n c_i U_i^{t_i}$ of the Diophantine equation. -/
def rhsPowerSum {n : ℕ} (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (U_vec : Fin (n + 1) → ℚ) : ℚ :=
  ∑ i, c i * U_vec i ^ t i

/-- Definitional unfolding of `Diophantine.rhsPowerSum`. -/
theorem rhsPowerSum_def {n : ℕ} (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (U_vec : Fin (n + 1) → ℚ) :
    rhsPowerSum c t U_vec = ∑ i, c i * U_vec i ^ t i :=
  rfl

/-- Simplification lemma evaluating `Diophantine.rhsPowerSum`. -/
@[simp, grind =]
theorem rhsPowerSum_apply {n : ℕ} (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (U_vec : Fin (n + 1) → ℚ) :
    rhsPowerSum c t U_vec = ∑ i, c i * U_vec i ^ t i :=
  rfl

/-- Rational solution predicate for the Diophantine equation
$X^3 + Y^3 + Z^3 + a U^k = \sum_{i=0}^n c_i U_i^{t_i}$. -/
def IsRatPowerSumSol {n : ℕ} (k : ℕ) (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (X Y Z U : ℚ) (U_vec : Fin (n + 1) → ℚ) : Prop :=
  X ^ 3 + Y ^ 3 + Z ^ 3 + a * U ^ k = ∑ i, c i * U_vec i ^ t i

/-- Definitional unfolding of `Diophantine.IsRatPowerSumSol`. -/
theorem isRatPowerSumSol_def {n : ℕ} (k : ℕ) (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (X Y Z U : ℚ) (U_vec : Fin (n + 1) → ℚ) :
    IsRatPowerSumSol k a c t X Y Z U U_vec =
      (X ^ 3 + Y ^ 3 + Z ^ 3 + a * U ^ k = ∑ i, c i * U_vec i ^ t i) :=
  rfl

/-- Equivalence characterization of `Diophantine.IsRatPowerSumSol`. -/
@[simp, grind =]
theorem isRatPowerSumSol_iff {n : ℕ} {k : ℕ} {a : ℚ} {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ}
    {X Y Z U : ℚ} {U_vec : Fin (n + 1) → ℚ} :
    IsRatPowerSumSol k a c t X Y Z U U_vec ↔
      X ^ 3 + Y ^ 3 + Z ^ 3 + a * U ^ k = ∑ i, c i * U_vec i ^ t i :=
  Iff.rfl

/-- Integer solution predicate for the Diophantine equation
$X^3 + Y^3 + Z^3 + a U^k = \sum_{i=0}^n c_i U_i^{t_i}$ with rational coefficients $a, c_i$. -/
def IsIntPowerSumSol {n : ℕ} (k : ℕ) (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (X Y Z U : ℤ) (U_vec : Fin (n + 1) → ℤ) : Prop :=
  (X : ℚ) ^ 3 + (Y : ℚ) ^ 3 + (Z : ℚ) ^ 3 + a * (U : ℚ) ^ k = ∑ i, c i * (U_vec i : ℚ) ^ t i

/-- Definitional unfolding of `Diophantine.IsIntPowerSumSol`. -/
theorem isIntPowerSumSol_def {n : ℕ} (k : ℕ) (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (X Y Z U : ℤ) (U_vec : Fin (n + 1) → ℤ) :
    IsIntPowerSumSol k a c t X Y Z U U_vec =
      ((X : ℚ) ^ 3 + (Y : ℚ) ^ 3 + (Z : ℚ) ^ 3 + a * (U : ℚ) ^ k =
        ∑ i, c i * (U_vec i : ℚ) ^ t i) :=
  rfl

/-- Equivalence characterization of `Diophantine.IsIntPowerSumSol`. -/
@[simp, grind =]
theorem isIntPowerSumSol_iff {n : ℕ} {k : ℕ} {a : ℚ} {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ}
    {X Y Z U : ℤ} {U_vec : Fin (n + 1) → ℤ} :
    IsIntPowerSumSol k a c t X Y Z U U_vec ↔
      (X : ℚ) ^ 3 + (Y : ℚ) ^ 3 + (Z : ℚ) ^ 3 + a * (U : ℚ) ^ k =
        ∑ i, c i * (U_vec i : ℚ) ^ t i :=
  Iff.rfl

/-- An integer tuple satisfies `IsIntPowerSumSol` if and only if its rational cast satisfies
`IsRatPowerSumSol`. -/
theorem isIntPowerSumSol_iff_isRatPowerSumSol {n : ℕ} {k : ℕ} {a : ℚ} {c : Fin (n + 1) → ℚ}
    {t : Fin (n + 1) → ℕ} {X Y Z U : ℤ} {U_vec : Fin (n + 1) → ℤ} :
    IsIntPowerSumSol k a c t X Y Z U U_vec ↔
      IsRatPowerSumSol k a c t (X : ℚ) (Y : ℚ) (Z : ℚ) (U : ℚ) (fun i ↦ (U_vec i : ℚ)) :=
  Iff.rfl

/-- The set of rational solutions $(X, Y, Z, U, U_{\mathrm{vec}})$ to
$X^3 + Y^3 + Z^3 + a U^k = \sum_{i=0}^n c_i U_i^{t_i}$. -/
def ratPowerSumSolSet {n : ℕ} (k : ℕ) (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ) :
    Set (ℚ × ℚ × ℚ × ℚ × (Fin (n + 1) → ℚ)) :=
  {s | IsRatPowerSumSol k a c t s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2}

/-- Definitional unfolding of `Diophantine.ratPowerSumSolSet`. -/
theorem ratPowerSumSolSet_def {n : ℕ} (k : ℕ) (a : ℚ) (c : Fin (n + 1) → ℚ)
    (t : Fin (n + 1) → ℕ) :
    ratPowerSumSolSet k a c t =
      {s | IsRatPowerSumSol k a c t s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2} :=
  rfl

/-- Membership characterization for `Diophantine.ratPowerSumSolSet`. -/
@[simp, grind =]
theorem mem_ratPowerSumSolSet_iff {n : ℕ} {k : ℕ} {a : ℚ} {c : Fin (n + 1) → ℚ}
    {t : Fin (n + 1) → ℕ} {s : ℚ × ℚ × ℚ × ℚ × (Fin (n + 1) → ℚ)} :
    s ∈ ratPowerSumSolSet k a c t ↔
      IsRatPowerSumSol k a c t s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 :=
  Iff.rfl

/-- The set of integer solutions $(X, Y, Z, U, U_{\mathrm{vec}})$ to
$X^3 + Y^3 + Z^3 + a U^k = \sum_{i=0}^n c_i U_i^{t_i}$. -/
def intPowerSumSolSet {n : ℕ} (k : ℕ) (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ) :
    Set (ℤ × ℤ × ℤ × ℤ × (Fin (n + 1) → ℤ)) :=
  {s | IsIntPowerSumSol k a c t s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2}

/-- Definitional unfolding of `Diophantine.intPowerSumSolSet`. -/
theorem intPowerSumSolSet_def {n : ℕ} (k : ℕ) (a : ℚ) (c : Fin (n + 1) → ℚ)
    (t : Fin (n + 1) → ℕ) :
    intPowerSumSolSet k a c t =
      {s | IsIntPowerSumSol k a c t s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2} :=
  rfl

/-- Membership characterization for `Diophantine.intPowerSumSolSet`. -/
@[simp, grind =]
theorem mem_intPowerSumSolSet_iff {n : ℕ} {k : ℕ} {a : ℚ} {c : Fin (n + 1) → ℚ}
    {t : Fin (n + 1) → ℕ} {s : ℤ × ℤ × ℤ × ℤ × (Fin (n + 1) → ℤ)} :
    s ∈ intPowerSumSolSet k a c t ↔
      IsIntPowerSumSol k a c t s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 :=
  Iff.rfl

/-! ### 2. Symmetric cubic cancellation and slice reduction -/

/-- Over any commutative ring, the symmetric substitution $X = -z + t$, $Y = -z - t$, $Z = z$
reduces $X^3 + Y^3 + Z^3$ to $-z ^ 3 - 6 z t^2$. -/
theorem cube_neg_add_add_cube_neg_sub_add_cube {R : Type*} [CommRing R] (z t : R) :
    (-z + t) ^ 3 + (-z - t) ^ 3 + z ^ 3 = -z ^ 3 - 6 * z * t ^ 2 := by
  ring

/-- For any nonzero $s \in \mathbb{Q}$, substituting $X = -s + t_0$, $Y = -s - t_0$, $Z = s$, and
$U_{\mathrm{vec}} = P$ into $X^3 + Y^3 + Z^3 + a U^k = \sum_{i=0}^n c_i U_i^{t_i}$ is equivalent to
$t_0^2 = \frac{a}{6 s} U^k + \left(-\frac{s^2}{6} - \frac{\sum_{i=0}^n c_i P_i^{t_i}}{6 s}\right)$.
-/
theorem isRatPowerSumSol_neg_add_neg_sub_iff {n : ℕ} {k : ℕ} {a : ℚ} {c : Fin (n + 1) → ℚ}
    {t : Fin (n + 1) → ℕ} {s t₀ U : ℚ} (hs : s ≠ 0) (P : Fin (n + 1) → ℚ) :
    IsRatPowerSumSol k a c t (-s + t₀) (-s - t₀) s U P ↔
      t₀ ^ 2 = (a / (6 * s)) * U ^ k + (-s ^ 2 / 6 - (∑ i, c i * P i ^ t i) / (6 * s)) := by
  rw [isRatPowerSumSol_iff, cube_neg_add_add_cube_neg_sub_add_cube]
  have h6s : (6 : ℚ) * s ≠ 0 := mul_ne_zero (by norm_num) hs
  constructor <;> intro h
  · field_simp
    linarith
  · field_simp at h
    linarith

/-! ### 3. Quasi-homogeneous denominator clearing -/

/-- Multiplying a rational `q` by a natural multiple `M` of `q.den` produces the cast of an
explicit integer. -/
theorem intCast_div_mul_num_eq {q : ℚ} {M : ℕ} (hdvd : q.den ∣ M) :
    (((M / q.den : ℕ) * q.num : ℤ) : ℚ) = (M : ℚ) * q := by
  have hM : ((M / q.den : ℕ) : ℚ) * (q.den : ℚ) = (M : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hq : (q.num : ℚ) = q * (q.den : ℚ) := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    exact (div_eq_iff hden).mp (Rat.num_div_den q)
  rw [Int.cast_mul, Int.cast_natCast, hq, ← mul_assoc, mul_right_comm, hM]

/-- Quasi-homogeneous denominator clearing for a single rational solution: when $k > 0$ and every
nonzero right-hand coefficient $c_i \neq 0$ has positive exponent $t_i > 0$, any rational solution
$(x, y, z, u, p)$ with $z \neq 0$ scales to an integer solution $(X, Y, Z, U, P)$ with $Z \neq 0$
preserving the weighted projective ratios $X / Z = x / z$, $Y / Z = y / z$, and
$U^k / Z^3 = u^k / z^3$. -/
theorem exists_intPowerSumSol_of_isRatPowerSumSol {n : ℕ} {k : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {x y z u : ℚ} {p : Fin (n + 1) → ℚ}
    (hk : 0 < k) (ht : ∀ i, c i ≠ 0 → 0 < t i) (hz : z ≠ 0)
    (hsol : IsRatPowerSumSol k a c t x y z u p) :
    ∃ sol ∈ intPowerSumSolSet k a c t,
      sol.2.2.1 ≠ 0 ∧
      (sol.1 : ℚ) / (sol.2.2.1 : ℚ) = x / z ∧
      (sol.2.1 : ℚ) / (sol.2.2.1 : ℚ) = y / z ∧
      (sol.2.2.2.1 : ℚ) ^ k / (sol.2.2.1 : ℚ) ^ 3 = u ^ k / z ^ 3 := by
  set P_exp : ℕ := ∏ i : Fin (n + 1), max (t i) 1
  have hP_pos : 0 < P_exp := Finset.prod_pos fun i _ ↦ lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  set T : ℕ := k * P_exp
  have hT_pos : 0 < T := Nat.mul_pos hk hP_pos
  set L : ℕ := x.den * (y.den * (z.den * (u.den * ∏ i : Fin (n + 1), (p i).den)))
  have hL_pos : 0 < L :=
    Nat.mul_pos x.pos (Nat.mul_pos y.pos (Nat.mul_pos z.pos
      (Nat.mul_pos u.pos (Finset.prod_pos fun i _ ↦ (p i).pos))))
  have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  have hdvd_pow : ∀ {d e : ℕ}, d ∣ L → 0 < e → d ∣ L ^ e := fun hd he ↦
    dvd_trans hd (dvd_pow_self L he.ne')
  have hx_dvd : x.den ∣ L ^ T := hdvd_pow ⟨_, rfl⟩ hT_pos
  have hy_dvd : y.den ∣ L ^ T :=
    hdvd_pow (dvd_mul_of_dvd_right ⟨_, rfl⟩ _) hT_pos
  have hz_dvd : z.den ∣ L ^ T :=
    hdvd_pow (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ⟨_, rfl⟩ _) _) hT_pos
  have hu_dvd : u.den ∣ L ^ (3 * P_exp) :=
    hdvd_pow (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ⟨_, rfl⟩ _) _) _)
      (Nat.mul_pos (by decide) hP_pos)
  set X : ℤ := (L ^ T / x.den : ℕ) * x.num
  set Y : ℤ := (L ^ T / y.den : ℕ) * y.num
  set Z : ℤ := (L ^ T / z.den : ℕ) * z.num
  set U : ℤ := (L ^ (3 * P_exp) / u.den : ℕ) * u.num
  let P_int : Fin (n + 1) → ℤ := fun i ↦
    if c i = 0 then 0 else (L ^ (3 * (T / t i)) / (p i).den : ℕ) * (p i).num
  have hX : (X : ℚ) = (L : ℚ) ^ T * x := by
    simpa only [Nat.cast_pow] using intCast_div_mul_num_eq hx_dvd
  have hY : (Y : ℚ) = (L : ℚ) ^ T * y := by
    simpa only [Nat.cast_pow] using intCast_div_mul_num_eq hy_dvd
  have hZ : (Z : ℚ) = (L : ℚ) ^ T * z := by
    simpa only [Nat.cast_pow] using intCast_div_mul_num_eq hz_dvd
  have hU : (U : ℚ) = (L : ℚ) ^ (3 * P_exp) * u := by
    simpa only [Nat.cast_pow] using intCast_div_mul_num_eq hu_dvd
  have hZ_q_ne : (Z : ℚ) ≠ 0 := by
    rw [hZ]
    exact mul_ne_zero (pow_ne_zero T hL_ne) hz
  have hZ_ne : Z ≠ 0 := Int.cast_ne_zero.mp hZ_q_ne
  have hP_term : ∀ i : Fin (n + 1),
      c i * (P_int i : ℚ) ^ t i = (L : ℚ) ^ (3 * T) * (c i * p i ^ t i) := by
    intro i
    by_cases hci : c i = 0
    · simp [hci]
    · have hti_pos : 0 < t i := ht i hci
      have hti_max : max (t i) 1 = t i := max_eq_left (Nat.succ_le_of_lt hti_pos)
      have hti_dvd_P : t i ∣ P_exp := by
        rw [← hti_max]
        exact Finset.dvd_prod_of_mem (fun j ↦ max (t j) 1) (Finset.mem_univ i)
      have hti_dvd_T : t i ∣ T := dvd_mul_of_dvd_right hti_dvd_P k
      have hquot_pos : 0 < T / t i := Nat.div_pos (Nat.le_of_dvd hT_pos hti_dvd_T) hti_pos
      have hp_dvd_L : (p i).den ∣ L :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_right
            (Finset.dvd_prod_of_mem (fun j ↦ (p j).den) (Finset.mem_univ i)) _) _) _) _
      have hp_dvd : (p i).den ∣ L ^ (3 * (T / t i)) :=
        hdvd_pow hp_dvd_L (Nat.mul_pos (by decide) hquot_pos)
      have hPi : (P_int i : ℚ) = (L : ℚ) ^ (3 * (T / t i)) * p i := by
        dsimp only [P_int]
        rw [ite_eq_right hci]
        simpa only [Nat.cast_pow] using intCast_div_mul_num_eq hp_dvd
      have hexp : 3 * (T / t i) * t i = 3 * T := by
        rw [mul_assoc, Nat.div_mul_cancel hti_dvd_T]
      rw [hPi, mul_pow, ← pow_mul, hexp]
      ring
  refine ⟨(X, Y, Z, U, P_int), ?_, hZ_ne, ?_, ?_, ?_⟩
  · rw [mem_intPowerSumSolSet_iff, isIntPowerSumSol_iff, hX, hY, hZ, hU]
    have hsum : ∑ i, c i * (P_int i : ℚ) ^ t i =
        (L : ℚ) ^ (3 * T) * ∑ i, c i * p i ^ t i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hP_term i
    have hUk : (L : ℚ) ^ (3 * P_exp * k) = (L : ℚ) ^ (3 * T) := by
      congr 1
      dsimp only [T]
      ring
    rw [hsum, ← isRatPowerSumSol_iff.mp hsol, mul_pow, mul_pow, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, hUk]
    ring
  · rw [hX, hZ, mul_div_mul_left _ _ (pow_ne_zero T hL_ne)]
  · rw [hY, hZ, mul_div_mul_left _ _ (pow_ne_zero T hL_ne)]
  · have hUk : ((L : ℚ) ^ (3 * P_exp) * u) ^ k = (L : ℚ) ^ (3 * T) * u ^ k := by
      rw [mul_pow, ← pow_mul]
      congr 2
      dsimp only [T]
      ring
    have hZ3 : ((L : ℚ) ^ T * z) ^ 3 = (L : ℚ) ^ (3 * T) * z ^ 3 := by
      rw [mul_pow, ← pow_mul, mul_comm T 3]
    rw [hU, hZ, hUk, hZ3, mul_div_mul_left _ _ (pow_ne_zero (3 * T) hL_ne)]

/-- If two rationals have equal positive powers $u_1^k = u_2^k$ ($k > 0$), they agree up to sign. -/
private lemma eq_or_eq_neg_of_pow_eq_rat {u₁ u₂ : ℚ} {k : ℕ} (hk : 0 < k)
    (h : u₁ ^ k = u₂ ^ k) : u₁ = u₂ ∨ u₁ = -u₂ := by
  have habs_pow : |u₁| ^ k = |u₂| ^ k := by
    rw [← abs_pow, ← abs_pow, h]
  have habs : |u₁| = |u₂| :=
    (pow_left_inj₀ (abs_nonneg u₁) (abs_nonneg u₂) hk.ne').mp habs_pow
  exact abs_eq_abs.mp habs

/-- Infinite-slice clearing (weighted projective form): if $k > 0$, $t_i > 0$ whenever $c_i \neq 0$,
$s \neq 0$, and there are infinitely many rational pairs $(U, t_0)$ solving
$X^3 + Y^3 + Z^3 + a U^k = \sum_{i=0}^n c_i P_i^{t_i}$ along $X = -s + t_0$, $Y = -s - t_0$,
$Z = s$, then `intPowerSumSolSet` realizes infinitely many distinct weighted projective ratio
triples $(X / Z, Y / Z, U^k / Z^3)$. -/
theorem infinite_weightedRatios_of_infinite_slice {n : ℕ} {k : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {s : ℚ} {P : Fin (n + 1) → ℚ}
    (hk : 0 < k) (ht : ∀ i, c i ≠ 0 → 0 < t i) (hs : s ≠ 0)
    (hinf : {q : ℚ × ℚ | IsRatPowerSumSol k a c t (-s + q.2) (-s - q.2) s q.1 P}.Infinite) :
    {r : ℚ × ℚ × ℚ | ∃ sol ∈ intPowerSumSolSet k a c t, sol.2.2.1 ≠ 0 ∧
      ((sol.1 : ℚ) / sol.2.2.1, (sol.2.1 : ℚ) / sol.2.2.1,
        (sol.2.2.2.1 : ℚ) ^ k / (sol.2.2.1 : ℚ) ^ 3) = r}.Infinite := by
  let S : Set (ℚ × ℚ) := {q | IsRatPowerSumSol k a c t (-s + q.2) (-s - q.2) s q.1 P}
  let Φ : ℚ × ℚ → ℚ × ℚ × ℚ := fun q ↦ ((-s + q.2) / s, (-s - q.2) / s, q.1 ^ k / s ^ 3)
  have hΦ_inf : (Φ '' S).Infinite := by
    intro hfin
    have hfib : ∀ r ∈ Φ '' S, (S ∩ Φ ⁻¹' {r}).Finite := by
      rintro _ ⟨⟨u₀, t₀⟩, -, rfl⟩
      refine ({(u₀, t₀), (-u₀, t₀)} : Set (ℚ × ℚ)).toFinite.subset ?_
      rintro ⟨u, t'⟩ ⟨-, hΦeq⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Φ, Prod.mk.injEq] at hΦeq
      rcases hΦeq with ⟨h1, -, h3⟩
      have ht_eq : t' = t₀ := by
        have hmul := (div_eq_div_iff hs hs).mp h1
        have hsub : (-s + t' - (-s + t₀)) * s = 0 := by linear_combination hmul
        have hlin := (mul_eq_zero.mp hsub).resolve_right hs
        linarith
      have hu_pow : u ^ k = u₀ ^ k := by
        have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
        have hmul := (div_eq_div_iff hs3 hs3).mp h3
        have hsub : (u ^ k - u₀ ^ k) * s ^ 3 = 0 := by linear_combination hmul
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hs3)
      rcases eq_or_eq_neg_of_pow_eq_rat hk hu_pow with rfl | rfl
      · simp [ht_eq]
      · simp [ht_eq]
    have hS_sub : S ⊆ ⋃ r ∈ Φ '' S, (S ∩ Φ ⁻¹' {r}) := fun q hq ↦
      Set.mem_biUnion (Set.mem_image_of_mem Φ hq) ⟨hq, rfl⟩
    exact hinf ((hfin.biUnion hfib).subset hS_sub)
  refine hΦ_inf.mono ?_
  rintro r ⟨⟨u, t₀⟩, hq, rfl⟩
  obtain ⟨sol, hsol_mem, hZ, hX, hY, hU⟩ :=
    exists_intPowerSumSol_of_isRatPowerSumSol hk ht hs hq
  exact ⟨sol, hsol_mem, hZ, Prod.ext hX (Prod.ext hY hU)⟩

/-- Embedding an infinite rational slice of pairs $(U, t_0)$ along
$(-s + t_0, -s - t_0, s, U, P)$ yields an infinite rational solution set
`ratPowerSumSolSet k a c t` for every $k \in \mathbb{N}$ and $t : \mathrm{Fin}(n + 1) \to
\mathbb{N}$. -/
theorem infinite_ratPowerSumSolSet_of_infinite_slice {n : ℕ} {k : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s : ℚ}
    (hslice : {q : ℚ × ℚ | IsRatPowerSumSol k a c t (-s + q.2) (-s - q.2) s q.1 P}.Infinite) :
    (ratPowerSumSolSet k a c t).Infinite := by
  let ι : ℚ × ℚ → ℚ × ℚ × ℚ × ℚ × (Fin (n + 1) → ℚ) :=
    fun q ↦ (-s + q.2, -s - q.2, s, q.1, P)
  have hinj : Function.Injective ι := by
    rintro ⟨u₁, t₁⟩ ⟨u₂, t₂⟩ h
    simp only [ι, Prod.mk.injEq] at h
    exact Prod.ext h.2.2.2.1 (add_left_cancel h.1)
  refine (hslice.image hinj.injOn).mono ?_
  rintro _ ⟨q, hq, rfl⟩
  exact mem_ratPowerSumSolSet_iff.mpr hq

/-- Infinite-slice clearing: if $k > 0$, $t_i > 0$ whenever $c_i \neq 0$, $s \neq 0$, and there are
infinitely many rational pairs $(U, t_0)$ solving
$X^3 + Y^3 + Z^3 + a U^k = \sum_{i=0}^n c_i P_i^{t_i}$ along $X = -s + t_0$, $Y = -s - t_0$,
$Z = s$, then the integer solution set `intPowerSumSolSet k a c t` is infinite. -/
theorem infinite_intPowerSumSolSet_of_infinite_slice {n : ℕ} {k : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {s : ℚ} {P : Fin (n + 1) → ℚ}
    (hk : 0 < k) (ht : ∀ i, c i ≠ 0 → 0 < t i) (hs : s ≠ 0)
    (hinf : {q : ℚ × ℚ | IsRatPowerSumSol k a c t (-s + q.2) (-s - q.2) s q.1 P}.Infinite) :
    (intPowerSumSolSet k a c t).Infinite := by
  have hratios := infinite_weightedRatios_of_infinite_slice hk ht hs hinf
  let Ψ : ℤ × ℤ × ℤ × ℤ × (Fin (n + 1) → ℤ) → ℚ × ℚ × ℚ := fun sol ↦
    ((sol.1 : ℚ) / sol.2.2.1, (sol.2.1 : ℚ) / sol.2.2.1,
      (sol.2.2.2.1 : ℚ) ^ k / (sol.2.2.1 : ℚ) ^ 3)
  have hsub : {r : ℚ × ℚ × ℚ | ∃ sol ∈ intPowerSumSolSet k a c t, sol.2.2.1 ≠ 0 ∧ Ψ sol = r} ⊆
      Ψ '' intPowerSumSolSet k a c t := by
    rintro r ⟨sol, hmem, -, rfl⟩
    exact ⟨sol, hmem, rfl⟩
  exact (hratios.mono hsub).of_image Ψ

/-! ### 4. Modulo-9 local obstruction for zero-exponent constant terms -/

/-- Every cube in `ZMod 9` lies in `{0, 1, 8}`. -/
private lemma zmod9_cube (x : ZMod 9) : x ^ 3 = 0 ∨ x ^ 3 = 1 ∨ x ^ 3 = 8 := by
  revert x
  decide

/-- No four integers $X, Y, Z, W \in \mathbb{Z}$ satisfy $X^3 + Y^3 + Z^3 + 9 W = 4$. -/
theorem int_cube_sum_add_nine_mul_ne_four (X Y Z W : ℤ) :
    X ^ 3 + Y ^ 3 + Z ^ 3 + 9 * W ≠ 4 := by
  intro h
  have hmod : (X : ZMod 9) ^ 3 + (Y : ZMod 9) ^ 3 + (Z : ZMod 9) ^ 3 = (4 : ZMod 9) := by
    have hcast := congrArg (Int.cast : ℤ → ZMod 9) h
    have h9 : (9 : ZMod 9) = 0 := by decide
    push_cast at hcast
    rw [h9, zero_mul, add_zero] at hcast
    exact hcast
  rcases zmod9_cube (X : ZMod 9) with hx | hx | hx <;>
    rcases zmod9_cube (Y : ZMod 9) with hy | hy | hy <;>
    rcases zmod9_cube (Z : ZMod 9) with hz | hz | hz <;>
    rw [hx, hy, hz] at hmod <;>
    revert hmod <;>
    decide

/-- For every $k \in \mathbb{N}$, the Diophantine equation $X^3 + Y^3 + Z^3 + 9 U^k = 4 U_0^0$
(`a = 9`, `c = ![4]`, `t = ![0]`) has no integer solutions. -/
theorem intPowerSumSolSet_nine_four_zero_eq_empty (k : ℕ) :
    intPowerSumSolSet k 9 ![4] ![0] = ∅ := by
  ext ⟨X, Y, Z, U, U_vec⟩
  simp only [mem_intPowerSumSolSet_iff, isIntPowerSumSol_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  rw [Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_zero, pow_zero, mul_one] at h
  have hint : X ^ 3 + Y ^ 3 + Z ^ 3 + 9 * U ^ k = 4 := by
    exact_mod_cast h
  exact int_cube_sum_add_nine_mul_ne_four X Y Z (U ^ k) hint

end Diophantine

end Papers.arxiv_1702_08500

end
