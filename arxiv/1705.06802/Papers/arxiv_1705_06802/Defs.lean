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
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Definitions for Laurent Lagrange Interpolation on the Unit Circle

Core definitions and algebraic properties for Lagrange interpolation in Laurent polynomial
subspaces `Λ_{-p, q}` on `Circle`, moduli of continuity on `Circle`, `[-1, 1]`, and `[0, 2π]`,
and admissibility conditions for circle nodal systems.

## Main declarations

* `laurentSpan`: the complex subspace `Λ_{-p, q} = span {T^k : -p ≤ k ≤ q}` of
  `LaurentPolynomial ℂ`.
* `evalCircle`: evaluation of a complex Laurent polynomial at `z : Circle`.
* `nodalPoly`: the monic nodal polynomial `W_n(X) = ∏ j, (X - C (z j : ℂ))` for nodes
  `z : Fin n → Circle`.
* `laurentLagrangeBasis`, `laurentLagrangeInterp`: fundamental Laurent Lagrange polynomials
  `l_{j, n-1}` and the interpolant `L_{-p, q}(z) = ∑ j, u j • l_{j, n-1}(z)`.
* `circleModulus`, `intervalModulus`, `periodModulus`, `IsLittleOHalf`, `IsBigOPower`:
  uniform moduli of continuity and `o(δ^{1/2})` / `O(δ^p)` asymptotic conditions.
* `IsAdmissibleCircleNodes`: uniform derivative lower bound and squared-reciprocal nodal sum
  bound for sequences of circle nodal systems.

## Source correspondence

* `main.tex` (`arXiv:1705.06802v1`), Section 2:
  - Eq. (1): `laurentSpan`, `laurentLagrangeInterp`, `evalCircle_laurentLagrangeInterp_node`.
  - Eqs. (2) and (3): `nodalPoly`, `laurentLagrangeBasis`,
    `laurentLagrangeInterp_eq_sum`, `evalCircle_laurentLagrangeBasis_off_node`.
  - Theorem 2 conditions (i)–(ii): `IsAdmissibleCircleNodes`.
-/

@[expose] public section
noncomputable section

open Filter Finset Polynomial
open scoped Topology

namespace Papers.arxiv_1705_06802

/-! ### Laurent Polynomial Subspaces and Evaluation on `Circle` -/

/-- The subspace `Λ_{-p, q} = span {T^k : -p ≤ k ≤ q}` of `LaurentPolynomial ℂ`. -/
def laurentSpan (p q : ℕ) : Submodule ℂ (LaurentPolynomial ℂ) :=
  Submodule.span ℂ
    ((fun k : ℤ ↦ (LaurentPolynomial.T k : LaurentPolynomial ℂ)) ''
      (Finset.Icc (-(p : ℤ)) (q : ℤ) : Set ℤ))

/-- Definitional unfolding of `laurentSpan`. -/
theorem laurentSpan_def (p q : ℕ) :
    laurentSpan p q =
      Submodule.span ℂ
        ((fun k : ℤ ↦ (LaurentPolynomial.T k : LaurentPolynomial ℂ)) ''
          (Finset.Icc (-(p : ℤ)) (q : ℤ) : Set ℤ)) :=
  rfl

/-- Every monomial `T k` with `-p ≤ k ≤ q` belongs to `laurentSpan p q`. -/
theorem T_mem_laurentSpan {p q : ℕ} {k : ℤ} (hlo : -(p : ℤ) ≤ k) (hhi : k ≤ (q : ℤ)) :
    (LaurentPolynomial.T k : LaurentPolynomial ℂ) ∈ laurentSpan p q :=
  Submodule.subset_span ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hlo, hhi⟩), rfl⟩

/-- Monotonicity of `laurentSpan p q` in `(p, q)`. -/
theorem laurentSpan_mono {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    laurentSpan p₁ q₁ ≤ laurentSpan p₂ q₂ := by
  refine Submodule.span_mono (Set.image_mono fun k hk ↦ ?_)
  rw [Finset.mem_coe, Finset.mem_Icc] at hk ⊢
  exact ⟨by omega, by omega⟩

/-- Shifted polynomial `LaurentPolynomial.C c * T (-(p : ℤ)) * toLaurent P` lies in
`laurentSpan p q` whenever `P.natDegree ≤ p + q`. -/
theorem C_mul_T_neg_mul_toLaurent_mem_laurentSpan {p q : ℕ} (c : ℂ) {P : ℂ[X]}
    (hdeg : P.natDegree ≤ p + q) :
    LaurentPolynomial.C c * LaurentPolynomial.T (-(p : ℤ)) * P.toLaurent ∈ laurentSpan p q := by
  rw [P.as_sum_range, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hk_lt : k < p + q + 1 := by have := Finset.mem_range.mp hk; omega
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.toLaurent_C,
    Polynomial.toLaurent_X_pow, ← mul_assoc, mul_right_comm (LaurentPolynomial.C c),
    mul_assoc (LaurentPolynomial.C c * LaurentPolynomial.C (P.coeff k)),
    ← LaurentPolynomial.T_add, ← map_mul, ← LaurentPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (T_mem_laurentSpan (by omega) (by omega))

/-- Evaluation of a Laurent polynomial `L : LaurentPolynomial ℂ` at a point `z : Circle`. -/
def evalCircle (L : LaurentPolynomial ℂ) (z : Circle) : ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 (z : ℂ) z.coe_ne_zero) L

/-- Definitional unfolding of `evalCircle`. -/
theorem evalCircle_def (L : LaurentPolynomial ℂ) (z : Circle) :
    evalCircle L z =
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 (z : ℂ) z.coe_ne_zero) L :=
  rfl

@[simp, grind =]
theorem evalCircle_zero (z : Circle) : evalCircle 0 z = 0 := by
  simp [evalCircle_def]

@[simp, grind =]
theorem evalCircle_one (z : Circle) : evalCircle 1 z = 1 := by
  simp [evalCircle_def]

@[simp, grind =]
theorem evalCircle_add (L₁ L₂ : LaurentPolynomial ℂ) (z : Circle) :
    evalCircle (L₁ + L₂) z = evalCircle L₁ z + evalCircle L₂ z := by
  simp [evalCircle_def]

@[simp, grind =]
theorem evalCircle_sub (L₁ L₂ : LaurentPolynomial ℂ) (z : Circle) :
    evalCircle (L₁ - L₂) z = evalCircle L₁ z - evalCircle L₂ z := by
  simp [evalCircle_def]

@[simp, grind =]
theorem evalCircle_mul (L₁ L₂ : LaurentPolynomial ℂ) (z : Circle) :
    evalCircle (L₁ * L₂) z = evalCircle L₁ z * evalCircle L₂ z := by
  simp [evalCircle_def]

@[simp, grind =]
theorem evalCircle_C (c : ℂ) (z : Circle) : evalCircle (LaurentPolynomial.C c) z = c := by
  simp [evalCircle_def]

@[simp, grind =]
theorem evalCircle_T (k : ℤ) (z : Circle) :
    evalCircle (LaurentPolynomial.T k) z = (z : ℂ) ^ k := by
  simp [evalCircle_def]

@[simp, grind =]
theorem evalCircle_toLaurent (P : ℂ[X]) (z : Circle) :
    evalCircle P.toLaurent z = P.eval (z : ℂ) := by
  simp [evalCircle_def]

@[simp, grind =]
theorem evalCircle_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℂ) (z : Circle) :
    evalCircle (∑ i ∈ s, f i) z = ∑ i ∈ s, evalCircle (f i) z := by
  simp [evalCircle_def]

/-- Continuity of `z ↦ evalCircle L z` on `Circle`. -/
@[fun_prop]
theorem continuous_evalCircle (L : LaurentPolynomial ℂ) : Continuous (evalCircle L) := by
  induction L using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have hfun : evalCircle (p + q) = evalCircle p + evalCircle q := funext (evalCircle_add p q)
    rw [hfun]
    exact hp.add hq
  | C_mul_T k c =>
    have heq : evalCircle (LaurentPolynomial.C c * LaurentPolynomial.T k) =
        fun z : Circle ↦ c * (z : ℂ) ^ k := by
      ext z; simp
    rw [heq]
    have hcoe : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
    exact continuous_const.mul (hcoe.zpow₀ k fun z : Circle ↦ Or.inl z.coe_ne_zero)

/-! ### Nodal Polynomials and Laurent Lagrange Interpolation -/

/-- The monic nodal polynomial `W_n(X) = ∏ j, (X - C (z j : ℂ))` associated with `n` circle
nodes `z : Fin n → Circle`. -/
def nodalPoly {n : ℕ} (z : Fin n → Circle) : ℂ[X] :=
  Lagrange.nodal Finset.univ (fun j ↦ (z j : ℂ))

/-- Definitional unfolding of `nodalPoly`. -/
theorem nodalPoly_def {n : ℕ} (z : Fin n → Circle) :
    nodalPoly z = ∏ j : Fin n, (X - C (z j : ℂ)) :=
  rfl

/-- Evaluation of `nodalPoly z` at `w : ℂ`. -/
@[simp, grind =]
theorem eval_nodalPoly {n : ℕ} (z : Fin n → Circle) (w : ℂ) :
    (nodalPoly z).eval w = ∏ j : Fin n, (w - (z j : ℂ)) := by
  rw [nodalPoly_def, eval_prod]
  simp [eval_sub, eval_X, eval_C]

/-- `nodalPoly z` is monic. -/
theorem monic_nodalPoly {n : ℕ} (z : Fin n → Circle) : (nodalPoly z).Monic := by
  rw [nodalPoly_def]
  exact monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _

/-- `nodalPoly z` has natural degree `n`. -/
theorem natDegree_nodalPoly {n : ℕ} (z : Fin n → Circle) : (nodalPoly z).natDegree = n := by
  rw [nodalPoly, Lagrange.natDegree_nodal, Finset.card_fin]

/-- Derivative of `nodalPoly z` at the `j`-th node `z j`. -/
theorem eval_derivative_nodalPoly_node {n : ℕ} (z : Fin n → Circle) (j : Fin n) :
    (nodalPoly z).derivative.eval (z j : ℂ) =
      ∏ k ∈ Finset.univ.erase j, ((z j : ℂ) - (z k : ℂ)) := by
  have hsplit : nodalPoly z = (X - C (z j : ℂ)) * ∏ k ∈ Finset.univ.erase j, (X - C (z k : ℂ)) := by
    rw [nodalPoly_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [hsplit, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_prod, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  simp [eval_sub, eval_X, eval_C]

/-- For injective `z : Fin n → Circle`, `(nodalPoly z).derivative.eval (z j : ℂ) ≠ 0`. -/
theorem eval_derivative_nodalPoly_node_ne_zero {n : ℕ} {z : Fin n → Circle}
    (hz : Function.Injective z) (j : Fin n) :
    (nodalPoly z).derivative.eval (z j : ℂ) ≠ 0 := by
  rw [eval_derivative_nodalPoly_node, Finset.prod_ne_zero_iff]
  intro k hk
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  exact sub_ne_zero.mpr fun h ↦ hkj (hz (Subtype.ext h)).symm

/-- Fundamental Laurent polynomial `l_{j, n-1}` of Lagrange interpolation in `Λ_{-p, q}`:
`l_{j, n-1}(z) = (z_j / z)^p * Lagrange.basis univ (fun k ↦ (z k : ℂ)) j (z)`. -/
def laurentLagrangeBasis (p : ℕ) {n : ℕ} (z : Fin n → Circle) (j : Fin n) :
    LaurentPolynomial ℂ :=
  LaurentPolynomial.C ((z j : ℂ) ^ p) * LaurentPolynomial.T (-(p : ℤ)) *
    (Lagrange.basis Finset.univ (fun k ↦ (z k : ℂ)) j).toLaurent

/-- Definitional unfolding of `laurentLagrangeBasis`. -/
theorem laurentLagrangeBasis_def (p : ℕ) {n : ℕ} (z : Fin n → Circle) (j : Fin n) :
    laurentLagrangeBasis p z j =
      LaurentPolynomial.C ((z j : ℂ) ^ p) * LaurentPolynomial.T (-(p : ℤ)) *
        (Lagrange.basis Finset.univ (fun k ↦ (z k : ℂ)) j).toLaurent :=
  rfl

/-- Each fundamental Laurent polynomial `laurentLagrangeBasis p z j` lies in `laurentSpan p q`
whenever `p + q = n - 1` and `z` is injective. -/
theorem laurentLagrangeBasis_mem_laurentSpan {p q n : ℕ} (hpq : p + q = n - 1)
    {z : Fin n → Circle} (hz : Function.Injective z) (j : Fin n) :
    laurentLagrangeBasis p z j ∈ laurentSpan p q := by
  refine C_mul_T_neg_mul_toLaurent_mem_laurentSpan ((z j : ℂ) ^ p) ?_
  have hinj : Set.InjOn (fun k : Fin n ↦ (z k : ℂ))
      ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
    fun a _ b _ h ↦ hz (Subtype.ext h)
  rw [Lagrange.natDegree_basis hinj (Finset.mem_univ j), Finset.card_fin]
  omega

/-- Kronecker delta property `l_{j, n-1}(z_k) = δ_{j, k}` for injective circle nodes. -/
theorem evalCircle_laurentLagrangeBasis_node (p : ℕ) {n : ℕ} {z : Fin n → Circle}
    (hz : Function.Injective z) (j k : Fin n) :
    evalCircle (laurentLagrangeBasis p z j) (z k) = if j = k then 1 else 0 := by
  have hinj : Set.InjOn (fun i : Fin n ↦ (z i : ℂ))
      ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
    fun a _ b _ h ↦ hz (Subtype.ext h)
  rw [laurentLagrangeBasis_def, evalCircle_mul, evalCircle_mul, evalCircle_C, evalCircle_T,
    evalCircle_toLaurent]
  by_cases hjk : j = k
  · subst hjk
    simp [Lagrange.eval_basis_self hinj (Finset.mem_univ j), zpow_neg, zpow_natCast]
  · simp only [hjk, ↓reduceIte, mul_eq_zero]
    right
    exact Lagrange.eval_basis_of_ne (v := fun i : Fin n ↦ (z i : ℂ)) hjk (Finset.mem_univ k)

/-- Explicit nodal-polynomial formula for `laurentLagrangeBasis p z j` away from `z j`. -/
theorem evalCircle_laurentLagrangeBasis_off_node (p : ℕ) {n : ℕ} {z : Fin n → Circle}
    (hz : Function.Injective z) (j : Fin n) {w : Circle} (hw : w ≠ z j) :
    evalCircle (laurentLagrangeBasis p z j) w =
      ((z j : ℂ) ^ p * (nodalPoly z).eval (w : ℂ)) /
        ((nodalPoly z).derivative.eval (z j : ℂ) * ((w : ℂ) - (z j : ℂ)) * (w : ℂ) ^ p) := by
  have hwd : (w : ℂ) - (z j : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hw (Subtype.ext h)
  have hder : (nodalPoly z).derivative.eval (z j : ℂ) ≠ 0 :=
    eval_derivative_nodalPoly_node_ne_zero hz j
  have hwp : (w : ℂ) ^ p ≠ 0 := pow_ne_zero p w.coe_ne_zero
  have hbasis : (Lagrange.basis Finset.univ (fun k ↦ (z k : ℂ)) j).eval (w : ℂ) =
      (∏ k ∈ Finset.univ.erase j, ((w : ℂ) - (z k : ℂ))) /
        (nodalPoly z).derivative.eval (z j : ℂ) := by
    rw [Lagrange.basis, eval_prod, eval_derivative_nodalPoly_node, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, div_eq_inv_mul]
  have hnodal : (nodalPoly z).eval (w : ℂ) =
      ((w : ℂ) - (z j : ℂ)) * ∏ k ∈ Finset.univ.erase j, ((w : ℂ) - (z k : ℂ)) := by
    rw [eval_nodalPoly, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [laurentLagrangeBasis_def, evalCircle_mul, evalCircle_mul, evalCircle_C, evalCircle_T,
    evalCircle_toLaurent, hbasis, hnodal, zpow_neg, zpow_natCast]
  field_simp [hwd, hder, hwp]

/-- The Laurent polynomial of Lagrange interpolation `L_{-p, q}(z) = ∑ j, u_j l_{j, n-1}(z)`. -/
def laurentLagrangeInterp (p : ℕ) {n : ℕ} (z : Fin n → Circle) (u : Fin n → ℂ) :
    LaurentPolynomial ℂ :=
  ∑ j : Fin n, LaurentPolynomial.C (u j) * laurentLagrangeBasis p z j

/-- Definitional unfolding of `laurentLagrangeInterp`. -/
theorem laurentLagrangeInterp_def (p : ℕ) {n : ℕ} (z : Fin n → Circle) (u : Fin n → ℂ) :
    laurentLagrangeInterp p z u =
      ∑ j : Fin n, LaurentPolynomial.C (u j) * laurentLagrangeBasis p z j :=
  rfl

/-- Pointwise evaluation formula for `laurentLagrangeInterp`. -/
theorem evalCircle_laurentLagrangeInterp_eq_sum (p : ℕ) {n : ℕ} (z : Fin n → Circle)
    (u : Fin n → ℂ) (w : Circle) :
    evalCircle (laurentLagrangeInterp p z u) w =
      ∑ j : Fin n, evalCircle (laurentLagrangeBasis p z j) w * u j := by
  rw [laurentLagrangeInterp_def, evalCircle_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalCircle_mul, evalCircle_C, mul_comm]

/-- `laurentLagrangeInterp p z u` belongs to `laurentSpan p q` when `p + q = n - 1` and `z` is
injective. -/
theorem laurentLagrangeInterp_mem_laurentSpan {p q n : ℕ} (hpq : p + q = n - 1)
    {z : Fin n → Circle} (hz : Function.Injective z) (u : Fin n → ℂ) :
    laurentLagrangeInterp p z u ∈ laurentSpan p q := by
  rw [laurentLagrangeInterp_def]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [← LaurentPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (laurentLagrangeBasis_mem_laurentSpan hpq hz j)

/-- Interpolation property `L_{-p, q}(z_k) = u_k` at every node `z_k`. -/
theorem evalCircle_laurentLagrangeInterp_node (p : ℕ) {n : ℕ} {z : Fin n → Circle}
    (hz : Function.Injective z) (u : Fin n → ℂ) (k : Fin n) :
    evalCircle (laurentLagrangeInterp p z u) (z k) = u k := by
  rw [evalCircle_laurentLagrangeInterp_eq_sum]
  simp only [evalCircle_laurentLagrangeBasis_node p hz, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Uniqueness of Laurent Lagrange interpolation in `laurentSpan p q` (`p + q = n - 1`, `1 ≤ n`):
any `L ∈ laurentSpan p q` is reproduced by
`laurentLagrangeInterp p z (fun j ↦ evalCircle L (z j))`. -/
theorem laurentLagrangeInterp_eq_of_mem_laurentSpan {p q n : ℕ} (hn : 1 ≤ n) (hpq : p + q = n - 1)
    {z : Fin n → Circle} (hz : Function.Injective z) {L : LaurentPolynomial ℂ}
    (hL : L ∈ laurentSpan p q) :
    laurentLagrangeInterp p z (fun j ↦ evalCircle L (z j)) = L := by
  have hdiff : laurentLagrangeInterp p z (fun j ↦ evalCircle L (z j)) - L ∈ laurentSpan p q :=
    Submodule.sub_mem _ (laurentLagrangeInterp_mem_laurentSpan hpq hz _) hL
  suffices hzero : ∀ M ∈ laurentSpan p q,
      (∀ k : Fin n, evalCircle M (z k) = 0) → M = 0 by
    refine sub_eq_zero.mp (hzero _ hdiff fun k ↦ ?_)
    rw [evalCircle_sub, evalCircle_laurentLagrangeInterp_node p hz, sub_self]
  intro M hM
  have hM_mul : ∃ P : ℂ[X], M * LaurentPolynomial.T (p : ℤ) = P.toLaurent ∧
      P.natDegree ≤ n - 1 := by
    induction hM using Submodule.span_induction with
    | mem _ hk =>
      rcases hk with ⟨k, hk, rfl⟩
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      obtain ⟨m, hm⟩ : ∃ m : ℕ, k + (p : ℤ) = (m : ℤ) := ⟨(k + p).toNat, by omega⟩
      refine ⟨X ^ m, ?_, ?_⟩
      · rw [← LaurentPolynomial.T_add, hm, Polynomial.toLaurent_X_pow]
      · rw [natDegree_X_pow]; omega
    | zero => exact ⟨0, by simp, by simp⟩
    | add A B _ _ ihA ihB =>
      rcases ihA with ⟨PA, hPA, hdA⟩
      rcases ihB with ⟨PB, hPB, hdB⟩
      refine ⟨PA + PB, ?_, ?_⟩
      · rw [add_mul, hPA, hPB, map_add]
      · exact (natDegree_add_le PA PB).trans (max_le hdA hdB)
    | smul c A _ ihA =>
      rcases ihA with ⟨PA, hPA, hdA⟩
      refine ⟨C c * PA, ?_, ?_⟩
      · rw [LaurentPolynomial.smul_eq_C_mul, mul_assoc, hPA, ← Polynomial.toLaurent_C, ← map_mul]
      · exact (natDegree_C_mul_le c PA).trans hdA
  intro hM_nodes
  rcases hM_mul with ⟨P, hP_eq, hP_deg⟩
  have hP_roots : ∀ k : Fin n, P.eval (z k : ℂ) = 0 := fun k ↦ by
    have h1 := congrArg (fun Q ↦ evalCircle Q (z k)) hP_eq
    simp only [evalCircle_mul, hM_nodes k, zero_mul, evalCircle_toLaurent] at h1
    exact h1.symm
  have hP_zero : P = 0 := by
    by_contra hP_ne
    have hcard : n ≤ P.roots.card := by
      have hinj : Set.InjOn (fun k : Fin n ↦ (z k : ℂ))
          ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
        fun a _ b _ h ↦ hz (Subtype.ext h)
      calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
        _ = (Finset.univ.image (fun k : Fin n ↦ (z k : ℂ))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ P.roots.card := by
            refine Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr fun w hw ↦ ?_)
            rcases Finset.mem_image.mp (Finset.mem_val.mp hw) with ⟨k, _, rfl⟩
            exact Polynomial.mem_roots'.mpr ⟨hP_ne, hP_roots k⟩
    have hdeg_ge : n ≤ P.natDegree := hcard.trans (Polynomial.card_roots' P)
    omega
  rw [hP_zero, map_zero] at hP_eq
  have hT_unit : IsUnit (LaurentPolynomial.T (p : ℤ) : LaurentPolynomial ℂ) :=
    ⟨⟨LaurentPolynomial.T (p : ℤ), LaurentPolynomial.T (-(p : ℤ)),
      by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
      by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩, rfl⟩
  exact hT_unit.mul_left_eq_zero.mp hP_eq

/-! ### Moduli of Continuity and Admissible Circle Nodal Systems -/

/-- Uniform modulus of continuity `λ(F, δ) = sup { ‖F z₁ - F z₂‖ | z₁, z₂ ∈ Circle, ‖z₁ - z₂‖ < δ }`
for a function `F : Circle → ℂ`. -/
def circleModulus (F : Circle → ℂ) (δ : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ z₁ z₂ : Circle, ‖(z₁ : ℂ) - (z₂ : ℂ)‖ < δ ∧ r = ‖F z₁ - F z₂‖ }

/-- Definitional unfolding of `circleModulus`. -/
theorem circleModulus_def (F : Circle → ℂ) (δ : ℝ) :
    circleModulus F δ =
      sSup { r : ℝ | ∃ z₁ z₂ : Circle, ‖(z₁ : ℂ) - (z₂ : ℂ)‖ < δ ∧ r = ‖F z₁ - F z₂‖ } :=
  rfl

/-- Uniform modulus of continuity `λ(f, δ)` on `[-1, 1]` for `f : ℝ → ℂ`. -/
def intervalModulus (f : ℝ → ℂ) (δ : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ x₁ ∈ Set.Icc (-1 : ℝ) 1, ∃ x₂ ∈ Set.Icc (-1 : ℝ) 1,
    |x₁ - x₂| < δ ∧ r = ‖f x₁ - f x₂‖ }

/-- Definitional unfolding of `intervalModulus`. -/
theorem intervalModulus_def (f : ℝ → ℂ) (δ : ℝ) :
    intervalModulus f δ =
      sSup { r : ℝ | ∃ x₁ ∈ Set.Icc (-1 : ℝ) 1, ∃ x₂ ∈ Set.Icc (-1 : ℝ) 1,
        |x₁ - x₂| < δ ∧ r = ‖f x₁ - f x₂‖ } :=
  rfl

/-- Uniform modulus of continuity `λ(f, δ)` on `[0, 2π]` for `f : ℝ → ℝ`. -/
def periodModulus (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ θ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
    ∃ θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |θ₁ - θ₂| < δ ∧ r = |f θ₁ - f θ₂| }

/-- Definitional unfolding of `periodModulus`. -/
theorem periodModulus_def (f : ℝ → ℝ) (δ : ℝ) :
    periodModulus f δ =
      sSup { r : ℝ | ∃ θ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∃ θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |θ₁ - θ₂| < δ ∧ r = |f θ₁ - f θ₂| } :=
  rfl

/-- Condition `ω(δ) = o(δ^{1/2})` as `δ → 0⁺`. -/
def IsLittleOHalf (ω : ℝ → ℝ) : Prop :=
  Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) ω (fun δ : ℝ ↦ δ ^ ((1 : ℝ) / 2))

/-- Definitional characterization of `IsLittleOHalf`. -/
theorem IsLittleOHalf_iff (ω : ℝ → ℝ) :
    IsLittleOHalf ω ↔
      Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) ω (fun δ : ℝ ↦ δ ^ ((1 : ℝ) / 2)) :=
  Iff.rfl

/-- Condition `ω(δ) = O(δ^p)` as `δ → 0⁺`. -/
def IsBigOPower (ω : ℝ → ℝ) (p : ℝ) : Prop :=
  Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) ω (fun δ : ℝ ↦ δ ^ p)

/-- Admissibility of a sequence of circle nodal systems `z : ∀ n, Fin n → Circle` in the sense of
Theorem 2: there exist `B > 0`, `L > 0`, and `N₀ : ℕ` such that for all `n ≥ N₀`
and all `ζ : Circle`:
(i) `B ≤ ‖(nodalPoly (z n)).derivative.eval (ζ : ℂ)‖ / n`,
(ii) `‖(nodalPoly (z n)).eval (ζ : ℂ)‖ ^ 2 / (n : ℝ) ^ 2 *
      ∑ j : Fin n, 1 / ‖(ζ : ℂ) - (z n j : ℂ)‖ ^ 2 ≤ L`. -/
def IsAdmissibleCircleNodes (z : ∀ n : ℕ, Fin n → Circle) (B L : ℝ) : Prop :=
  0 < B ∧ 0 < L ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ζ : Circle,
    B ≤ ‖(nodalPoly (z n)).derivative.eval (ζ : ℂ)‖ / (n : ℝ) ∧
    ‖(nodalPoly (z n)).eval (ζ : ℂ)‖ ^ 2 / (n : ℝ) ^ 2 *
      (∑ j : Fin n, 1 / ‖(ζ : ℂ) - (z n j : ℂ)‖ ^ 2) ≤ L

end Papers.arxiv_1705_06802
