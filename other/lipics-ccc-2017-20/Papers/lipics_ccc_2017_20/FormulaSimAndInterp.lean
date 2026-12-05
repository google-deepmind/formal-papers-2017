module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Christian Ikenmeyer, Jeroen
   Zuiddam, "On Algebraic Branching Programs of Small Width", lipics-ccc-2017-20, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.20. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2017_20.Defs

import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# Constant-Width ABP Simulation by Formulas and Poly-Approximation Interpolation

This module formalizes Sections 7 and 8 of Bringmann, Ikenmeyer, and Zuiddam (LIPIcs CCC 2017,
doi:10.4230/LIPIcs.CCC.2017.20) under standard Lean axioms:

- **Proposition 7.1** (`proposition_7_1_g`, `proposition_7_1`): every constant-width `k ≥ 1`
  layered ABP family lies in `VPe` (`VPk k t F ⊆ VPe F`).
- **Proposition 8.1** (`VPe_subset_polyApproxClosure`, `proposition_8_1`): over any infinite
  field `F`, `polyApproxClosure VPe F = VPe F` via Lagrange interpolation.
- **Remark 8.2** (`VPs_subset_polyApproxClosure`, `remark_8_2_VPs`, `VP_subset_polyApproxClosure`,
  `remark_8_2_VP`): over any infinite field `F`, `polyApproxClosure VPs F = VPs F` and
  `polyApproxClosure VP F = VP F`.
- **Non-idempotence of `polyApproxClosure`** (`not_polyApproxClosure_idempotent`): counterexample
  over every field `F` showing `polyApproxClosure` is not idempotent in general.
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

/-! ### 1. Proposition 7.1: Constant-Width ABPs Have Polynomial-Size Formulas -/

private def affineToFormula {F : Type*} [CommSemiring F] {v : ℕ}
    (A : AffineForm F (Fin v)) : AlgebraicFormula F (Fin v) :=
  (AlgebraicFormula.const A.const).add
    (AlgebraicFormula.sumFin fun x : Fin v ↦ (AlgebraicFormula.const (A.linear x)).mul (.var x))

private lemma toMvPolynomial_affineToFormula {F : Type*} [CommSemiring F] {v : ℕ}
    (A : AffineForm F (Fin v)) : (affineToFormula A).toMvPolynomial = A.toMvPolynomial := by
  rw [affineToFormula, AlgebraicFormula.toMvPolynomial_add, AlgebraicFormula.toMvPolynomial_const,
    AlgebraicFormula.toMvPolynomial_sumFin]
  simp only [AlgebraicFormula.toMvPolynomial_mul, AlgebraicFormula.toMvPolynomial_const,
    AlgebraicFormula.toMvPolynomial_var]
  rw [AffineForm.toMvPolynomial_mk]; congr 1; symm
  exact Finsupp.sum_fintype _ _ (fun _ ↦ by simp)

private lemma leafSize_affineToFormula_le {F : Type*} [CommSemiring F] {v : ℕ}
    (A : AffineForm F (Fin v)) : (affineToFormula A).leafSize ≤ 2 * v + 2 := by
  rw [affineToFormula, AlgebraicFormula.leafSize_add, AlgebraicFormula.leafSize_const]
  have hsum := AlgebraicFormula.leafSize_sumFin_le
    (fun x : Fin v ↦ (AlgebraicFormula.const (A.linear x)).mul (.var x)) (s := 2) (fun _ ↦ by simp)
  omega

private lemma matProd_cast {R : Type*} [Semiring R] {k a b : ℕ} (h : a = b)
    (M : Fin a → Matrix (Fin k) (Fin k) R) :
    LayeredABP.matProd M = LayeredABP.matProd (fun i : Fin b ↦ M (Fin.cast h.symm i)) := by
  subst h; rfl

private lemma matProd_add {R : Type*} [Semiring R] {k a b : ℕ}
    (M : Fin (a + b) → Matrix (Fin k) (Fin k) R) :
    LayeredABP.matProd M =
      LayeredABP.matProd (fun i : Fin a ↦ M (Fin.castAdd b i)) *
        LayeredABP.matProd (fun j : Fin b ↦ M (Fin.natAdd a j)) := by
  induction a with
  | zero =>
    rw [LayeredABP.matProd_zero, Matrix.one_mul, matProd_cast (Nat.zero_add b) M]
    congr 1; funext l; congr 1; exact Fin.ext (by simp)
  | succ a ih =>
    rw [matProd_cast (Nat.add_right_comm a 1 b) M, LayeredABP.matProd_succ,
      ih (fun l ↦ M (Fin.cast (Nat.add_right_comm a 1 b).symm l.succ)), ← Matrix.mul_assoc]
    congr 2; funext j; congr 1; exact Fin.ext (by simp [Fin.natAdd]; omega)

private lemma matProd_pad_one {R : Type*} [Semiring R] {k m Mlen : ℕ} (hm : m ≤ Mlen)
    (M : Fin m → Matrix (Fin k) (Fin k) R) :
    LayeredABP.matProd (fun l : Fin Mlen ↦ if h : l.val < m then M ⟨l.val, h⟩ else 1) =
      LayeredABP.matProd M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [matProd_add]
  have hleft : LayeredABP.matProd (fun i : Fin m ↦
      if h : (Fin.castAdd d i).val < m then M ⟨(Fin.castAdd d i).val, h⟩ else 1) =
      LayeredABP.matProd M := by congr 1; funext i; simp [i.isLt]
  have hright : LayeredABP.matProd (fun j : Fin d ↦
      if h : (Fin.natAdd m j).val < m then M ⟨(Fin.natAdd m j).val, h⟩ else 1) = 1 := by
    have hid : (fun j : Fin d ↦ if h : (Fin.natAdd m j).val < m then M ⟨(Fin.natAdd m j).val, h⟩
        else 1) = fun _ ↦ 1 := by
      funext j
      simp
    rw [hid]; clear hleft hid hm
    induction d with
    | zero => exact LayeredABP.matProd_zero _
    | succ d ih => rw [LayeredABP.matProd_succ, ih, Matrix.one_mul]
  rw [hleft, hright, Matrix.mul_one]

private lemma exists_formula_matProd_pow_two {F : Type*} [CommSemiring F] {k v s₀ : ℕ}
    (hk : 1 ≤ k) (hs₀ : 1 ≤ s₀) :
    ∀ (r : ℕ) (M : Fin (2 ^ r) → Matrix (Fin k) (Fin k) (MvPolynomial (Fin v) F)),
      (∀ l i j, ∃ φ : AlgebraicFormula F (Fin v), φ.leafSize ≤ s₀ ∧ φ.toMvPolynomial = M l i j) →
      ∀ i j, ∃ φ : AlgebraicFormula F (Fin v),
        φ.leafSize ≤ (2 * k) ^ r * s₀ ∧ φ.toMvPolynomial = LayeredABP.matProd M i j
  | 0, M, hM, i, j => by
    obtain ⟨φ, hleaf, hpoly⟩ := hM 0 i j
    refine ⟨φ, by simpa using hleaf, ?_⟩
    have h0 : LayeredABP.matProd M = M 0 := by
      rw [matProd_cast (by simp : 2 ^ 0 = 1) M, LayeredABP.matProd_succ,
        LayeredABP.matProd_zero, Matrix.mul_one]; rfl
    rw [hpoly, h0]
  | r + 1, M, hM, i, j => by
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, mul_two]
    let M₁ : Fin (2 ^ r) → Matrix (Fin k) (Fin k) (MvPolynomial (Fin v) F) :=
      fun l ↦ M (Fin.cast hpow.symm (Fin.castAdd (2 ^ r) l))
    let M₂ : Fin (2 ^ r) → Matrix (Fin k) (Fin k) (MvPolynomial (Fin v) F) :=
      fun l ↦ M (Fin.cast hpow.symm (Fin.natAdd (2 ^ r) l))
    choose φ₁ hleaf₁ hpoly₁ using exists_formula_matProd_pow_two hk hs₀ r M₁ (fun l a b ↦ hM _ a b)
    choose φ₂ hleaf₂ hpoly₂ using exists_formula_matProd_pow_two hk hs₀ r M₂ (fun l a b ↦ hM _ a b)
    refine ⟨AlgebraicFormula.sumFin (fun p : Fin k ↦ (φ₁ i p).mul (φ₂ p j)), ?_, ?_⟩
    · have hsum : (AlgebraicFormula.sumFin fun p : Fin k ↦ (φ₁ i p).mul (φ₂ p j)).leafSize ≤
          k * (2 * ((2 * k) ^ r * s₀)) := AlgebraicFormula.leafSize_sumFin_of_pos hk fun p ↦ by
        simp only [AlgebraicFormula.leafSize_mul]
        have h1 := hleaf₁ i p; have h2 := hleaf₂ p j; omega
      exact hsum.trans_eq (by rw [pow_succ]; ring)
    · rw [AlgebraicFormula.toMvPolynomial_sumFin, matProd_cast hpow M, matProd_add,
      Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [AlgebraicFormula.toMvPolynomial_mul, hpoly₁, hpoly₂]

private lemma pow_clog_le (b m : ℕ) (hb : 1 ≤ b) :
    b ^ Nat.clog 2 m ≤ b * (m + 1) ^ Nat.clog 2 b := by
  by_cases hm : m ≤ 1
  · rw [Nat.le_zero.mp ((Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)), pow_zero]
    exact hb.trans (Nat.le_mul_of_pos_right b (Nat.one_le_pow _ _ (Nat.succ_pos m)))
  · have hclog_pos : 1 ≤ Nat.clog 2 m := by
      by_contra h0; have : m ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by decide)).mp (by omega); omega
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hle; push Not at hle
      have : Nat.clog 2 m ≤ Nat.clog 2 m - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr hle; omega
    calc b ^ Nat.clog 2 m = b * b ^ (Nat.clog 2 m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hclog_pos]
      _ ≤ b * (2 ^ Nat.clog 2 b) ^ (Nat.clog 2 m - 1) :=
          Nat.mul_le_mul_left b (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) b) _)
      _ = b * (2 ^ (Nat.clog 2 m - 1)) ^ Nat.clog 2 b := by
          rw [← pow_mul, mul_comm (Nat.clog 2 b), pow_mul]
      _ ≤ b * (m + 1) ^ Nat.clog 2 b :=
          Nat.mul_le_mul_left b (Nat.pow_le_pow_left (by omega) _)

/-- **Proposition 7.1** (general edge labels): for `k ≥ 1`, every polynomial family computable by
width-`k` general ABPs lies in `VPe` (`VPk k .g F ⊆ VPe F`). -/
theorem proposition_7_1_g {k : ℕ} (hk : 1 ≤ k) (F : Type u) [Field F] :
    VPk k .g F ⊆ VPe F := by
  rintro f ⟨hv, L, hL, hB⟩
  let Cpow := Nat.clog 2 (2 * k)
  let s₀ : ℕ → ℕ := fun n ↦ 2 * f.vars n + 2
  let S : ℕ → ℕ := fun n ↦ (2 * k) * (L n + 1) ^ Cpow * s₀ n
  let s : ℕ → ℕ := fun n ↦ k * (s₀ n + k * (S n + s₀ n))
  refine ⟨hv, s, by dsimp [s, S, s₀]; fun_prop, fun n ↦ ?_⟩
  obtain ⟨B, -, hlen, hev⟩ := hB n
  let r := Nat.clog 2 B.length
  let Mpad : Fin (2 ^ r) → Matrix (Fin k) (Fin k) (MvPolynomial (Fin (f.vars n)) F) :=
    fun l ↦ if h : l.val < B.length then LayeredABP.layerMatrix (B.layers ⟨l.val, h⟩) else 1
  have hMpad_form : ∀ l i j, ∃ φ : AlgebraicFormula F (Fin (f.vars n)),
      φ.leafSize ≤ s₀ n ∧ φ.toMvPolynomial = Mpad l i j := fun l i j ↦ by
    dsimp only [Mpad]; split_ifs with h
    · exact ⟨affineToFormula (B.layers ⟨l.val, h⟩ i j),
        leafSize_affineToFormula_le _, toMvPolynomial_affineToFormula _⟩
    · by_cases hij : i = j
      · subst hij; exact ⟨AlgebraicFormula.const (1 : F), by simp [s₀], by simp⟩
      · exact ⟨AlgebraicFormula.const (0 : F), by simp [s₀], by simp [hij]⟩
  choose φmat hmat using exists_formula_matProd_pow_two hk (by dsimp [s₀]; omega) r Mpad hMpad_form
  let φ : AlgebraicFormula F (Fin (f.vars n)) :=
    AlgebraicFormula.sumFin fun i : Fin k ↦ (affineToFormula (B.src i)).mul
      (AlgebraicFormula.sumFin fun j : Fin k ↦ (φmat i j).mul (affineToFormula (B.snk j)))
  refine ⟨φ, ?_, ?_⟩
  · have hpow_le : (2 * k) ^ r ≤ (2 * k) * (L n + 1) ^ Cpow :=
      (pow_clog_le (2 * k) B.length (by omega)).trans
        (Nat.mul_le_mul_left (2 * k) (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) Cpow))
    refine AlgebraicFormula.leafSize_sumFin_of_pos hk fun i ↦ Nat.add_le_add
      (leafSize_affineToFormula_le _) (AlgebraicFormula.leafSize_sumFin_of_pos hk fun j ↦ ?_)
    simp only [AlgebraicFormula.leafSize_mul]
    exact Nat.add_le_add ((hmat i j).1.trans (Nat.mul_le_mul_right (s₀ n) hpow_le))
      (leafSize_affineToFormula_le _)
  · rw [← hev, LayeredABP.evalPoly_eq]
    simp only [φ, AlgebraicFormula.toMvPolynomial_sumFin, AlgebraicFormula.toMvPolynomial_mul,
      toMvPolynomial_affineToFormula, dotProduct, Matrix.mulVec]
    have hpad_eq : LayeredABP.matProd Mpad =
        LayeredABP.matProd (fun l ↦ LayeredABP.layerMatrix (B.layers l)) :=
      matProd_pad_one (Nat.le_pow_clog (by decide : 1 < 2) B.length)
        (fun l ↦ LayeredABP.layerMatrix (B.layers l))
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [(hmat i j).2, hpad_eq]

/-- **Proposition 7.1**: for `k ≥ 1` and every edge label restriction `t`, `VPk k t F ⊆ VPe F`. -/
theorem proposition_7_1 {k : ℕ} (hk : 1 ≤ k) (t : LabelType) (F : Type u) [Field F] :
    VPk k t F ⊆ VPe F :=
  (VPk_mono_label (by cases t <;> decide) F).trans (proposition_7_1_g hk F)

/-! ### 2. Proposition 8.1 and Remark 8.2: Poly-Approximation Closure via Interpolation -/

private lemma ratFunc_add_eq_div {F : Type u} [Field F] (x y : RatFunc F) :
    x + y = algebraMap (Polynomial F) (RatFunc F) (x.num * y.denom + y.num * x.denom) /
        algebraMap (Polynomial F) (RatFunc F) (x.denom * y.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
  have hx0 : algebraMap (Polynomial F) (RatFunc F) x.denom ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))]
    exact x.denom_ne_zero
  have hy0 : algebraMap (Polynomial F) (RatFunc F) y.denom ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))]
    exact y.denom_ne_zero
  rw [div_add_div _ _ hx0 hy0, map_add, map_mul, map_mul, map_mul]; ring

private lemma ratFunc_mul_eq_div {F : Type u} [Field F] (x y : RatFunc F) :
    x * y = algebraMap (Polynomial F) (RatFunc F) (x.num * y.num) /
        algebraMap (Polynomial F) (RatFunc F) (x.denom * y.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
  rw [div_mul_div_comm, map_mul, map_mul]

private lemma evalAt_eq_of_eq_div {F : Type u} [Field F] {α : F} {x : RatFunc F}
    {p q : Polynomial F} (hq : q.eval α ≠ 0)
    (hx : x = algebraMap (Polynomial F) (RatFunc F) p / algebraMap (Polynomial F) (RatFunc F) q) :
    x.num.eval α / x.denom.eval α = p.eval α / q.eval α := by
  have hq0 : q ≠ 0 := fun h ↦ hq (by simp [h])
  have hd_ne : x.denom.eval α ≠ 0 := by
    rcases (RatFunc.denom_dvd hq0).mpr ⟨p, hx⟩ with ⟨d, rfl⟩
    intro hd0; exact hq (by simp [hd0])
  have hq_alg : algebraMap (Polynomial F) (RatFunc F) q ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))]; exact hq0
  have hd_alg : algebraMap (Polynomial F) (RatFunc F) x.denom ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))]
    exact x.denom_ne_zero
  have hcross_rat : algebraMap (Polynomial F) (RatFunc F) (x.num * q) =
      algebraMap (Polynomial F) (RatFunc F) (p * x.denom) := by
    rw [map_mul, map_mul]; exact (div_eq_div_iff hd_alg hq_alg).mp (by rw [RatFunc.num_div_denom,
      hx])
  have heval := congrArg (Polynomial.eval α)
    (IsFractionRing.injective (Polynomial F) (RatFunc F) hcross_rat)
  simp only [Polynomial.eval_mul] at heval
  exact (div_eq_div_iff hd_ne hq).mpr heval

private def denomNonzeroSubring {F : Type u} [Field F] (α : F) : Subring (RatFunc F) where
  carrier := { x : RatFunc F | x.denom.eval α ≠ 0 }
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' {x} hx := by
    change (-x).denom.eval α ≠ 0
    rcases (RatFunc.denom_dvd x.denom_ne_zero).mpr ⟨-x.num, by
      rw [map_neg, neg_div, RatFunc.num_div_denom]⟩ with ⟨d, hd⟩
    intro h0; exact hx (by rw [hd, Polynomial.eval_mul, h0, zero_mul])
  add_mem' {x y} hx hy := by
    change (x + y).denom.eval α ≠ 0
    have hxy : (x.denom * y.denom).eval α ≠ 0 := by
      rw [Polynomial.eval_mul]; exact mul_ne_zero hx hy
    rcases (RatFunc.denom_dvd (fun h ↦ hxy (by simp [h]))).mpr ⟨_, ratFunc_add_eq_div x y⟩ with
      ⟨d, hd⟩
    intro h0; exact hxy (by rw [hd, Polynomial.eval_mul, h0, zero_mul])
  mul_mem' {x y} hx hy := by
    change (x * y).denom.eval α ≠ 0
    have hxy : (x.denom * y.denom).eval α ≠ 0 := by
      rw [Polynomial.eval_mul]; exact mul_ne_zero hx hy
    rcases (RatFunc.denom_dvd (fun h ↦ hxy (by simp [h]))).mpr ⟨_, ratFunc_mul_eq_div x y⟩ with
      ⟨d, hd⟩
    intro h0; exact hxy (by rw [hd, Polynomial.eval_mul, h0, zero_mul])

private noncomputable def evalAtRatFunc {F : Type u} [Field F] (α : F) (x : RatFunc F) : F :=
  x.num.eval α / x.denom.eval α

private noncomputable def evalAtRingHom {F : Type u} [Field F] (α : F) :
    denomNonzeroSubring α →+* F where
  toFun x := evalAtRatFunc α x.1
  map_one' := by simp [evalAtRatFunc]
  map_zero' := by simp [evalAtRatFunc]
  map_add' x y := by
    have hxy : (x.1.denom * y.1.denom).eval α ≠ 0 := by
      rw [Polynomial.eval_mul]; exact mul_ne_zero x.2 y.2
    change (x.1 + y.1).num.eval α / (x.1 + y.1).denom.eval α = _
    rw [evalAt_eq_of_eq_div hxy (ratFunc_add_eq_div x.1 y.1), Polynomial.eval_add,
      Polynomial.eval_mul]
    simp only [evalAtRatFunc, Polynomial.eval_mul, div_add_div _ _ x.2 y.2]; ring
  map_mul' x y := by
    have hxy : (x.1.denom * y.1.denom).eval α ≠ 0 := by
      rw [Polynomial.eval_mul]; exact mul_ne_zero x.2 y.2
    change (x.1 * y.1).num.eval α / (x.1 * y.1).denom.eval α =
      (x.1.num.eval α / x.1.denom.eval α) * (y.1.num.eval α / y.1.denom.eval α)
    rw [evalAt_eq_of_eq_div hxy (ratFunc_mul_eq_div x.1 y.1), Polynomial.eval_mul,
      Polynomial.eval_mul, div_mul_div_comm]

private lemma mem_denomNonzeroSubring_of_eq_div {F : Type u} [Field F] {α : F} {x : RatFunc F}
    {p : Polynomial F}
    (hx : x = algebraMap (Polynomial F) (RatFunc F) p / algebraMap (Polynomial F) (RatFunc F) 1) :
    x ∈ denomNonzeroSubring α := by
  change x.denom.eval α ≠ 0
  rcases (RatFunc.denom_dvd one_ne_zero).mpr ⟨p, hx⟩ with ⟨d, hd⟩
  intro h0
  have h1 : (1 : Polynomial F).eval α = 0 := by rw [hd, Polynomial.eval_mul, h0, zero_mul]
  simp at h1

private lemma algRatS {F : Type u} [Field F] (α : F) :
    ∃ (algS : F →+* denomNonzeroSubring α) (epsS : denomNonzeroSubring α),
      (∀ a, (algS a).1 = algebraMap F (RatFunc F) a) ∧
      (∀ a, evalAtRingHom α (algS a) = a) ∧
      epsS.1 = eps F ∧ evalAtRingHom α epsS = α := by
  have halg : ∀ a : F, algebraMap F (RatFunc F) a ∈ denomNonzeroSubring α := fun a ↦
    mem_denomNonzeroSubring_of_eq_div (p := Polynomial.C a) (by rw [map_one, div_one]; rfl)
  have heps : eps F ∈ denomNonzeroSubring α :=
    mem_denomNonzeroSubring_of_eq_div (p := Polynomial.X) (by rw [map_one, div_one, eps_eq])
  let algS : F →+* denomNonzeroSubring α :=
    { toFun := fun a ↦ ⟨algebraMap F (RatFunc F) a, halg a⟩
      map_one' := Subtype.ext (map_one _), map_zero' := Subtype.ext (map_zero _),
      map_add' := fun a b ↦ Subtype.ext (map_add _ _ _),
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ _ _) }
  refine ⟨algS, ⟨eps F, heps⟩, fun _ ↦ rfl, fun a ↦ ?_, rfl, ?_⟩
  · change evalAtRatFunc α (algebraMap F (RatFunc F) a) = a
    rw [evalAtRatFunc, evalAt_eq_of_eq_div (p := Polynomial.C a) (q := 1) (by simp)
      (by rw [map_one, div_one]; rfl)]
    simp
  · change evalAtRatFunc α (eps F) = α
    rw [evalAtRatFunc, evalAt_eq_of_eq_div (p := Polynomial.X) (q := 1) (by simp)
      (by rw [map_one, div_one, eps_eq])]
    simp

private lemma exists_inj_avoiding {F : Type u} [Field F] [Infinite F] (bad : Finset F) :
    ∀ m : ℕ, ∃ α : Fin m → F, Function.Injective α ∧ ∀ j, α j ∉ bad
  | 0 => ⟨Fin.elim0, fun i _ _ ↦ i.elim0, fun j ↦ j.elim0⟩
  | m + 1 => by
    classical
    obtain ⟨α, hinj, hmem⟩ := exists_inj_avoiding bad m
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (bad ∪ Finset.univ.image α)
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at ha
    refine ⟨Fin.cases a α, ?_, fun j ↦ Fin.cases ha.1 hmem j⟩
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact absurd hij.symm (ha.2 j)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (ha.2 i)
      | succ j => exact congrArg Fin.succ (hinj hij)

private lemma lagrange_recover_const_coeff {F : Type u} [Field F] {v e : ℕ}
    (cs : Fin (e + 1) → MvPolynomial (Fin v) F) (α : Fin (e + 1) → F)
    (hα : Function.Injective α) :
    cs 0 = ∑ j : Fin (e + 1), MvPolynomial.C ((Lagrange.basis Finset.univ α j).coeff 0) *
        (∑ i : Fin (e + 1), MvPolynomial.C (α j ^ i.val) * cs i) := by
  let q : Polynomial (MvPolynomial (Fin v) F) :=
    ∑ i : Fin (e + 1), Polynomial.monomial i.val (cs i)
  have hdeg : q.natDegree < (Finset.univ : Finset (Fin (e + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    exact ⟨Nat.succ_pos e, fun i _ ↦ (Polynomial.natDegree_monomial_le (cs i)).trans_lt i.isLt⟩
  have hq0 : q.coeff 0 = cs 0 := by
    change Polynomial.lcoeff (MvPolynomial (Fin v) F) 0 q = cs 0
    simp only [q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single (0 : Fin (e + 1))]
    · simp
    · intro i _ hi; exact Finsupp.single_eq_of_ne (fun h ↦ hi (Fin.ext h.symm))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hval : ∀ j : Fin (e + 1),
      q.eval (algebraMap F (MvPolynomial (Fin v) F) (α j)) =
        ∑ i : Fin (e + 1), MvPolynomial.C (α j ^ i.val) * cs i := fun j ↦ by
    change Polynomial.evalRingHom (algebraMap F (MvPolynomial (Fin v) F) (α j)) q = _
    simp only [q, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
      MvPolynomial.algebraMap_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← map_pow, mul_comm]
  have hlag := Lagrange.coeff_eq_sum_coeff_basis_smul_eval
    (s := Finset.univ) (v := α) (fun _ _ _ _ h ↦ hα h) hdeg 0
  rw [hq0] at hlag; rw [hlag]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hval j, MvPolynomial.smul_eq_C_mul]

private lemma approxPoly_eval_at_alpha {F : Type u} [Field F] {v e : ℕ}
    {cs : Fin (e + 1) → MvPolynomial (Fin v) F} (α : F)
    (P : MvPolynomial (Fin v) (denomNonzeroSubring α))
    (hP : MvPolynomial.map (denomNonzeroSubring α).subtype P =
      ∑ i : Fin (e + 1),
        MvPolynomial.C (eps F ^ i.val) * MvPolynomial.map (algebraMap F (RatFunc F)) (cs i)) :
    MvPolynomial.map (evalAtRingHom α) P =
      ∑ i : Fin (e + 1), MvPolynomial.C (α ^ i.val) * cs i := by
  obtain ⟨algS, epsS, halg_coe, halg_ev, heps_coe, heps_ev⟩ := algRatS α
  have halg_comp : (denomNonzeroSubring α).subtype.comp algS = algebraMap F (RatFunc F) := by
    ext a; exact halg_coe a
  have hmapS :
      MvPolynomial.map (denomNonzeroSubring α).subtype P =
        MvPolynomial.map (denomNonzeroSubring α).subtype
          (∑ i : Fin (e + 1), MvPolynomial.C (epsS ^ i.val) * MvPolynomial.map algS (cs i)) := by
    rw [hP, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_map, halg_comp]
    simp [heps_coe]
  rw [MvPolynomial.map_injective _ Subtype.coe_injective hmapS, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, MvPolynomial.map_C, map_pow, heps_ev, MvPolynomial.map_map]
  have hcomp : (evalAtRingHom α).comp algS = RingHom.id F := by ext a; exact halg_ev a
  rw [hcomp, MvPolynomial.map_id]

private def formulaConsts {F σ : Type*} : AlgebraicFormula F σ → List F
  | .const c => [c] | .var _ => []
  | .add φ₁ φ₂ | .mul φ₁ φ₂ => formulaConsts φ₁ ++ formulaConsts φ₂

private def formulaMapConst {F K σ : Type*} (f : F → K) :
    AlgebraicFormula F σ → AlgebraicFormula K σ
  | .const c => .const (f c) | .var x => .var x
  | .add φ₁ φ₂ => .add (formulaMapConst f φ₁) (formulaMapConst f φ₂)
  | .mul φ₁ φ₂ => .mul (formulaMapConst f φ₁) (formulaMapConst f φ₂)

private lemma leafSize_formulaMapConst {F K σ : Type*} (f : F → K) (φ : AlgebraicFormula F σ) :
    (formulaMapConst f φ).leafSize = φ.leafSize := by induction φ <;> simp [formulaMapConst, *]

private lemma toMvPolynomial_formulaMapConst {F K σ : Type*} [CommSemiring F] [CommSemiring K]
    (f : F →+* K) (φ : AlgebraicFormula F σ) :
    (formulaMapConst f φ).toMvPolynomial = MvPolynomial.map f φ.toMvPolynomial := by
  induction φ <;> simp [formulaMapConst, *]

private lemma formula_exists_subring_poly {F : Type u} [Field F] {v : ℕ} (α : F) :
    ∀ (φ : AlgebraicFormula (RatFunc F) (Fin v)),
      (∀ c ∈ formulaConsts φ, c ∈ denomNonzeroSubring α) →
      ∃ P : MvPolynomial (Fin v) (denomNonzeroSubring α),
        φ.toMvPolynomial = MvPolynomial.map (denomNonzeroSubring α).subtype P ∧
        (formulaMapConst (evalAtRatFunc α) φ).toMvPolynomial = MvPolynomial.map (evalAtRingHom α) P
  | .const c, hc =>
    ⟨MvPolynomial.C ⟨c, hc c (by simp [formulaConsts])⟩, by simp,
      by simp [formulaMapConst]; rfl⟩
  | .var x, _ => ⟨MvPolynomial.X x, by simp, by simp [formulaMapConst]⟩
  | .add φ₁ φ₂, h => by
    obtain ⟨P₁, h1a, h1b⟩ :=
      formula_exists_subring_poly α φ₁ fun c hc ↦ h c (by simp [formulaConsts, hc])
    obtain ⟨P₂, h2a, h2b⟩ :=
      formula_exists_subring_poly α φ₂ fun c hc ↦ h c (by simp [formulaConsts, hc])
    exact ⟨P₁ + P₂, by simp [h1a, h2a], by simp [formulaMapConst, h1b, h2b]⟩
  | .mul φ₁ φ₂, h => by
    obtain ⟨P₁, h1a, h1b⟩ :=
      formula_exists_subring_poly α φ₁ fun c hc ↦ h c (by simp [formulaConsts, hc])
    obtain ⟨P₂, h2a, h2b⟩ :=
      formula_exists_subring_poly α φ₂ fun c hc ↦ h c (by simp [formulaConsts, hc])
    exact ⟨P₁ * P₂, by simp [h1a, h2a], by simp [formulaMapConst, h1b, h2b]⟩

/-- Every family in `VPe F` lies in `polyApproxClosure VPe F`. -/
theorem VPe_subset_polyApproxClosure (F : Type u) [Field F] :
    VPe F ⊆ polyApproxClosure VPe F := by
  rintro f ⟨hv, s, hs, hφ⟩
  refine ⟨fun _ ↦ 0,
    ⟨f.vars, fun n ↦ MvPolynomial.map (algebraMap F (RatFunc F)) (f.poly n)⟩,
    PolynomiallyBounded.const 0, ⟨hv, s, hs, fun n ↦ ?_⟩, fun _ ↦ rfl, fun n ↦ ?_⟩
  · obtain ⟨φ, hleaf, hpoly⟩ := hφ n
    exact ⟨formulaMapConst (algebraMap F (RatFunc F)) φ,
      by rw [leafSize_formulaMapConst]; exact hleaf, by rw [toMvPolynomial_formulaMapConst, hpoly]⟩
  · simpa using approxPoly_self (f.poly n)

/-- **Proposition 8.1**: over any infinite field `F`, `polyApproxClosure VPe F = VPe F`. -/
theorem proposition_8_1 (F : Type u) [Field F] [Infinite F] :
    polyApproxClosure VPe F = VPe F := by
  classical
  refine Set.Subset.antisymm ?_ (VPe_subset_polyApproxClosure F)
  rintro f ⟨e, g, he, ⟨hgv, s, hs, hφ⟩, hv, happ⟩
  refine ⟨by rw [show f.vars = g.vars from funext fun n ↦ (hv n).symm]; exact hgv,
    fun n ↦ (e n + 1) * (s n + 1), by fun_prop, fun n ↦ ?_⟩
  obtain ⟨φ, hleaf, hpoly⟩ := hφ n
  let φ' : AlgebraicFormula (RatFunc F) (Fin (f.vars n)) := φ.rename (Fin.cast (hv n))
  have hφ'_poly : φ'.toMvPolynomial = MvPolynomial.rename (Fin.cast (hv n)) (g.poly n) := by
    rw [AlgebraicFormula.toMvPolynomial_rename, hpoly]
  obtain ⟨cs, hcs0, hg⟩ := happ n
  let bad : Finset F := (formulaConsts φ').toFinset.biUnion fun c ↦ c.denom.roots.toFinset
  obtain ⟨α, hα_inj, hα_avoid⟩ := exists_inj_avoiding bad (e n + 1)
  have hsub : ∀ j : Fin (e n + 1), ∀ c ∈ formulaConsts φ', c ∈ denomNonzeroSubring (α j) :=
    fun j c hc h0 ↦ hα_avoid j (Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr hc,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots c.denom_ne_zero).mpr h0)⟩)
  let ψ : Fin (e n + 1) → AlgebraicFormula F (Fin (f.vars n)) :=
    fun j ↦ formulaMapConst (evalAtRatFunc (α j)) φ'
  let β : Fin (e n + 1) → F := fun j ↦ (Lagrange.basis Finset.univ α j).coeff 0
  refine ⟨AlgebraicFormula.sumFin fun j ↦ (AlgebraicFormula.const (β j)).mul (ψ j), ?_, ?_⟩
  · refine AlgebraicFormula.leafSize_sumFin_of_pos (Nat.succ_pos (e n)) fun j ↦ ?_
    simp only [AlgebraicFormula.leafSize_mul, AlgebraicFormula.leafSize_const, ψ,
      leafSize_formulaMapConst]
    have hφ'_leaf : φ'.leafSize ≤ s n := by simpa [φ'] using hleaf
    omega
  · rw [AlgebraicFormula.toMvPolynomial_sumFin]
    simp only [AlgebraicFormula.toMvPolynomial_mul, AlgebraicFormula.toMvPolynomial_const]
    have hψ : ∀ j, (ψ j).toMvPolynomial =
      ∑ i : Fin (e n + 1), MvPolynomial.C (α j ^ i.val) * cs i :=
      fun j ↦ by
      obtain ⟨P, hPa, hPb⟩ := formula_exists_subring_poly (α j) φ' (hsub j)
      rw [hPb]; exact approxPoly_eval_at_alpha (α j) P (hPa.symm.trans (hφ'_poly.trans hg))
    dsimp only [β]
    simp_rw [hψ]
    rw [← lagrange_recover_const_coeff cs α hα_inj, hcs0]

/-! #### Remark 8.2: Poly-Approximation Closure of `VP` -/

private def mapArithOp {F K : Type*} (f : F → K) : ArithOp F → ArithOp K
  | .add => .add | .mul => .mul | .const c => .const (f c)

private def lineMapArithConst {F K : Type*} {n g : ℕ} (f : F → K) :
    Line (arithSignature F) n g → Line (arithSignature K) n g
  | ⟨.add, w⟩ => ⟨.add, w⟩ | ⟨.mul, w⟩ => ⟨.mul, w⟩ | ⟨.const c, w⟩ => ⟨.const (f c), w⟩

private def programMapArithConst {F K : Type*} {n g : ℕ} (f : F → K) :
    Program (arithSignature F) n g → Program (arithSignature K) n g
  | .empty => .empty | .gate p l => .gate (programMapArithConst f p) (lineMapArithConst f l)

private def circuitMapArithConst {F K : Type*} {n m : ℕ} (f : F → K)
    (c : Circuit (arithSignature F) n m) : Circuit (arithSignature K) n m :=
  ⟨programMapArithConst f c.program, c.outputs⟩

private lemma circuitPolynomial_mapArithConst {F K : Type*}
    [CommSemiring F] [CommSemiring K] {n m : ℕ} (f : F →+* K)
    (c : Circuit (arithSignature F) n m) (j : Fin m) :
    (circuitMapArithConst f c).polynomial j = MvPolynomial.map f (c.polynomial j) := by
  have hp : ∀ {g : ℕ} (p : Program (arithSignature F) n g) (x : Fin n → MvPolynomial (Fin n) F),
      MvPolynomial.map f ∘ p.eval (arithInterpretationWith F C) x =
        (programMapArithConst f p).eval (arithInterpretationWith K C) (MvPolynomial.map f ∘ x) := by
    intro g p x; induction p with
    | empty => exact Subsingleton.elim _ _
    | gate p l ih =>
      funext k; cases k using Fin.lastCases with
      | last =>
        cases l with | mk op wires =>
        have hwire : ∀ a : Fin ((arithSignature F).Arity op),
            Wire.elim (MvPolynomial.map f ∘ x) ((programMapArithConst f p).eval
              (arithInterpretationWith K C) (MvPolynomial.map f ∘ x)) (wires a) =
            MvPolynomial.map f (Wire.elim x (p.eval (arithInterpretationWith F C) x) (wires a)) :=
          fun a ↦ by cases wires a with | input i => rfl | gate t => exact (congrFun ih t).symm
        cases op <;> simp only [Program.eval_gate_last, programMapArithConst, Function.comp_apply,
          Line.eval, lineMapArithConst, arithInterpretationWith_add, arithInterpretationWith_mul,
          arithInterpretationWith_const, map_add, map_mul, MvPolynomial.map_C]
        · rw [hwire 0, hwire 1]
        · rw [hwire 0, hwire 1]
      | cast k =>
        simp only [Program.eval_gate_castSucc, programMapArithConst, Function.comp_apply]
        exact congrFun ih k
  cases hw : c.outputs j with
  | input i =>
    simp only [Circuit.polynomial, Circuit.eval, Function.comp_apply, circuitMapArithConst, hw,
      Program.trace_input, MvPolynomial.map_X]
  | gate k =>
    simp only [Circuit.polynomial, Circuit.eval, Function.comp_apply, circuitMapArithConst, hw,
      Program.trace, Wire.elim]
    simpa [Function.comp_def] using (congrFun (hp c.program MvPolynomial.X) k).symm

private def programConsts {F : Type*} {n : ℕ} :
    {g : ℕ} → Program (arithSignature F) n g → List F
  | _, .empty => []
  | _, .gate p l => match l.op with | .const c => c :: programConsts p | _ => programConsts p

private lemma program_exists_subring_poly {F : Type u} [Field F] {v : ℕ} (α : F) :
    ∀ {g : ℕ} (p : Program (arithSignature (RatFunc F)) v g),
      (∀ c ∈ programConsts p, c ∈ denomNonzeroSubring α) →
      ∀ w : Wire v g, ∃ P : MvPolynomial (Fin v) (denomNonzeroSubring α),
        p.trace (arithInterpretationWith (RatFunc F) C) MvPolynomial.X w =
          MvPolynomial.map (denomNonzeroSubring α).subtype P ∧
        (programMapArithConst (evalAtRatFunc α) p).trace (arithInterpretationWith F C)
            MvPolynomial.X w =
          MvPolynomial.map (evalAtRingHom α) P
  | _, .empty, _, .input i => ⟨MvPolynomial.X i, by simp [Program.trace], by simp [Program.trace]⟩
  | _, .empty, _, .gate j => j.elim0
  | g + 1, .gate p l, _, .input i =>
    ⟨MvPolynomial.X i, by simp [Program.trace], by simp [Program.trace]⟩
  | g + 1, .gate p l, h, .gate k => by
    have hp : ∀ c ∈ programConsts p, c ∈ denomNonzeroSubring α := fun c hc ↦
      h c (by cases hl : l.op <;> simp [programConsts, hl, hc])
    cases k using Fin.lastCases with
    | cast k =>
      change ∃ P, (p.gate l).trace (arithInterpretationWith (RatFunc F) C) MvPolynomial.X
          (Wire.castSucc (.gate k)) = _ ∧
        (programMapArithConst (evalAtRatFunc α) (p.gate l)).trace
          (arithInterpretationWith F C) MvPolynomial.X (Wire.castSucc (.gate k)) = _
      simpa only [Program.trace_gate_castSucc, programMapArithConst] using
        program_exists_subring_poly α p hp (.gate k)
    | last =>
      cases l with | mk op wires =>
      have ih := fun a ↦ program_exists_subring_poly α p hp (wires a)
      cases op with
      | add =>
        obtain ⟨P₀, h0a, h0b⟩ := ih 0; obtain ⟨P₁, h1a, h1b⟩ := ih 1
        refine ⟨P₀ + P₁, ?_, ?_⟩
        · simpa [Program.trace, Line.eval, arithInterpretationWith_add, Wire.elim] using
            congrArg₂ (· + ·) h0a h1a
        · simpa [Program.trace, programMapArithConst, lineMapArithConst, Line.eval,
            arithInterpretationWith_add, Wire.elim] using congrArg₂ (· + ·) h0b h1b
      | mul =>
        obtain ⟨P₀, h0a, h0b⟩ := ih 0; obtain ⟨P₁, h1a, h1b⟩ := ih 1
        refine ⟨P₀ * P₁, ?_, ?_⟩
        · simpa [Program.trace, Line.eval, arithInterpretationWith_mul, Wire.elim] using
            congrArg₂ (· * ·) h0a h1a
        · simpa [Program.trace, programMapArithConst, lineMapArithConst, Line.eval,
            arithInterpretationWith_mul, Wire.elim] using congrArg₂ (· * ·) h0b h1b
      | const c =>
        have hc : c ∈ denomNonzeroSubring α := h c (by simp [programConsts])
        exact ⟨MvPolynomial.C ⟨c, hc⟩, by simp [Program.trace, Line.eval],
          by simp [Program.trace, programMapArithConst, lineMapArithConst, Line.eval]; rfl⟩

private lemma circuitSynthesisPolynomial {K : Type u} [CommSemiring K] {n : ℕ}
    (c : Circuit (arithSignature K) n 1) (s : Set ((Fin n → MvPolynomial (Fin n) K) →
      MvPolynomial (Fin n) K)) :
    Synthesis (arithInterpretationWith K C) s {fun x ↦ aeval x (c.polynomial 0)} c.size := by
  intro g₁ p₁ _
  refine ⟨g₁ + c.size, p₁.append Wire.input c.program, le_rfl, ?_, ?_⟩
  · intro f hf; obtain ⟨w, hw⟩ := mem_available.mp hf
    exact mem_available.mpr ⟨w.castAdd c.size, fun x ↦
      (Program.trace_append_castAdd p₁ Wire.input _ x c.program w).trans (hw x)⟩
  · rw [Set.singleton_subset_iff, mem_available]
    refine ⟨Program.appendedWire Wire.input (c.outputs 0), fun x ↦ ?_⟩
    rw [Program.trace_append_appendedWire, c.aeval_polynomial_mvPolynomial, Circuit.eval]
    simp [Program.trace_input]

private lemma circuitPolynomial_mapInputs {K : Type u} [CommSemiring K] {m n : ℕ}
    (f : Fin m → Fin n) (c : Circuit (arithSignature K) m 1) :
    (c.mapInputs f).polynomial 0 = MvPolynomial.rename f (c.polynomial 0) := by
  rw [Circuit.polynomial, Circuit.eval_mapInputs]
  have hren : MvPolynomial.rename f (c.polynomial 0) =
      aeval (fun i ↦ MvPolynomial.X (f i)) (c.polynomial 0) := by
    rw [MvPolynomial.rename_eq_aeval]; rfl
  rw [hren, c.aeval_polynomial_mvPolynomial]; rfl

private lemma totalDegree_map_le' {A B : Type*} [CommSemiring A] [CommSemiring B]
    {σ : Type*} (f : A →+* B) (p : MvPolynomial σ A) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree_eq, MvPolynomial.totalDegree_eq]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm
  exact Finset.le_sup (f := fun m : σ →₀ ℕ ↦ (Finsupp.toMultiset m).card)
    (MvPolynomial.mem_support_iff.mpr fun h0 ↦ hm (by simp [h0]))

private lemma totalDegree_map_eq_of_injective {A B : Type*} [CommSemiring A] [CommSemiring B]
    {σ : Type*} {f : A →+* B} (hf : Function.Injective f) (p : MvPolynomial σ A) :
    (MvPolynomial.map f p).totalDegree = p.totalDegree := by
  classical
  refine le_antisymm (totalDegree_map_le' f p) ?_
  rw [MvPolynomial.totalDegree_eq, MvPolynomial.totalDegree_eq]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [MvPolynomial.mem_support_iff] at hm
  exact Finset.le_sup (f := fun m : σ →₀ ℕ ↦ (Finsupp.toMultiset m).card)
    (MvPolynomial.mem_support_iff.mpr fun h0 ↦ by
      rw [MvPolynomial.coeff_map] at h0; exact hm (hf (h0.trans (map_zero f).symm)))

/-- Every family in `VP F` lies in `polyApproxClosure (fun K _ ↦ VP K) F`. -/
theorem VP_subset_polyApproxClosure (F : Type u) [Field F] :
    Cslib.Circuits.Arithmetic.VP F ⊆
      polyApproxClosure (fun K _ ↦ Cslib.Circuits.Arithmetic.VP K) F := by
  rintro f ⟨⟨hfv, hfd⟩, c, hc, hcp⟩
  refine ⟨fun _ ↦ 0,
    ⟨f.vars, fun n ↦ MvPolynomial.map (algebraMap F (RatFunc F)) (f.poly n)⟩,
    PolynomiallyBounded.const 0, ⟨⟨hfv, hfd.mono_of_le fun n ↦ totalDegree_map_le' _ _⟩,
      fun n ↦ circuitMapArithConst (algebraMap F (RatFunc F)) (c n),
      hc.mono_of_le fun n ↦ le_rfl, fun n ↦ ?_⟩, fun _ ↦ rfl, fun n ↦ ?_⟩
  · rw [circuitPolynomial_mapArithConst, hcp n]
  · simpa using approxPoly_self (f.poly n)

/-- **Remark 8.2**: over any infinite field `F`, `polyApproxClosure VP F = VP F`. -/
theorem remark_8_2_VP (F : Type u) [Field F] [Infinite F] :
    polyApproxClosure (fun K _ ↦ Cslib.Circuits.Arithmetic.VP K) F =
      Cslib.Circuits.Arithmetic.VP F := by
  classical
  refine Set.Subset.antisymm ?_ (VP_subset_polyApproxClosure F)
  rintro f ⟨e, g, he, ⟨⟨hgv, hgd⟩, c, hc, hcp⟩, hv, happ⟩
  have hstep : ∀ n, ∃ (α : Fin (e n + 1) → F)
      (cα : Fin (e n + 1) → Circuit (arithSignature F) (f.vars n) 1),
      Function.Injective α ∧ (∀ j, (cα j).size = (c n).size) ∧
      (∀ j, ((cα j).polynomial 0).totalDegree ≤ (g.poly n).totalDegree) ∧
      f.poly n = ∑ j : Fin (e n + 1),
        MvPolynomial.C ((Lagrange.basis Finset.univ α j).coeff 0) * (cα j).polynomial 0 := by
    intro n; obtain ⟨cs, hcs0, hg⟩ := happ n
    let c' : Circuit (arithSignature (RatFunc F)) (f.vars n) 1 := (c n).mapInputs (Fin.cast (hv n))
    let bad : Finset F := (programConsts c'.program).toFinset.biUnion fun r ↦ r.denom.roots.toFinset
    obtain ⟨α, hα_inj, hα_avoid⟩ := exists_inj_avoiding bad (e n + 1)
    have hc'_poly : c'.polynomial 0 = MvPolynomial.rename (Fin.cast (hv n)) (g.poly n) := by
      rw [circuitPolynomial_mapInputs, hcp n]
    have hsub : ∀ j : Fin (e n + 1), ∀ r ∈ programConsts c'.program,
        r ∈ denomNonzeroSubring (α j) := fun j r hr h0 ↦ hα_avoid j (Finset.mem_biUnion.mpr
      ⟨r, List.mem_toFinset.mpr hr, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots r.denom_ne_zero).mpr h0)⟩)
    let cα : Fin (e n + 1) → Circuit (arithSignature F) (f.vars n) 1 :=
      fun j ↦ circuitMapArithConst (evalAtRatFunc (α j)) c'
    choose P hPa hPb using fun j ↦ program_exists_subring_poly (α j) c'.program (hsub j)
      (c'.outputs 0)
    have hPa' : ∀ j, c'.polynomial 0 = MvPolynomial.map (denomNonzeroSubring (α j)).subtype (P j) :=
      hPa
    have hPb' : ∀ j, (cα j).polynomial 0 = MvPolynomial.map (evalAtRingHom (α j)) (P j) := hPb
    refine ⟨α, cα, hα_inj, fun _ ↦ rfl, fun j ↦ ?_, ?_⟩
    · have hm := congrArg MvPolynomial.totalDegree (hPa' j)
      rw [totalDegree_map_eq_of_injective Subtype.coe_injective, hc'_poly] at hm
      rw [hPb' j]
      exact (totalDegree_map_le' _ _).trans
        (hm.symm.le.trans (MvPolynomial.totalDegree_rename_le _ _))
    · rw [← hcs0, lagrange_recover_const_coeff cs α hα_inj]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hPb' j, approxPoly_eval_at_alpha (α j) (P j) ((hPa' j).symm.trans (hc'_poly.trans hg))]
  choose α cα _hα_inj hcα_size hcα_deg hf_eq using hstep
  have hfv : PolynomiallyBounded f.vars := by
    rw [show f.vars = g.vars from funext fun n ↦ (hv n).symm]; exact hgv
  have hfd : PolynomiallyBounded fun n ↦ (f.poly n).totalDegree := by
    refine hgd.mono_of_le fun n ↦ ?_
    rw [hf_eq n]
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]; exact hcα_deg n j
  let β : ∀ n, Fin (e n + 1) → F := fun n j ↦ (Lagrange.basis Finset.univ (α n) j).coeff 0
  let Fsynth : ∀ n, (Fin (f.vars n) → MvPolynomial (Fin (f.vars n)) F) →
      MvPolynomial (Fin (f.vars n)) F := fun n x ↦
    ∑ j : Fin (e n + 1), (MvPolynomial.C (σ := Fin (f.vars n)) (β n j)) *
      aeval x ((cα n j).polynomial 0)
  refine VP.of_synthesis ⟨hfv, hfd⟩ (cost := fun n ↦ 1 + (e n + 1) * ((c n).size + 3))
    (by fun_prop) Fsynth
    (fun n ↦ by simp only [Fsynth, MvPolynomial.aeval_X_left_apply]; exact (hf_eq n).symm)
    fun n ↦ ?_
  have hzero : Synthesis (arithInterpretationWith F C) (inputs (f.vars n))
      {fun _ ↦ (0 : MvPolynomial (Fin (f.vars n)) F)} 1 := by
    simpa using Synthesis.arith_const (K := F) (n := f.vars n) (constant := C) (0 : F)
  refine hzero.trans ?_
  have hsum := Synthesis.arith_sum (K := F) (n := f.vars n) (constant := C)
    (s := inputs (f.vars n) ∪ {fun _ ↦ (0 : MvPolynomial (Fin (f.vars n)) F)})
    (indices := Finset.univ)
    (summand := fun j x ↦ (MvPolynomial.C (σ := Fin (f.vars n)) (β n j)) *
      aeval x ((cα n j).polynomial 0))
    (cost := fun _ ↦ (c n).size + 2) (Set.mem_union_right _ rfl) fun j _ ↦ ?_
  · exact hsum.mono Set.Subset.rfl Set.Subset.rfl (by simp [Nat.add_assoc])
  · have hc_syn := hcα_size n j ▸ circuitSynthesisPolynomial (cα n j)
      (inputs (f.vars n) ∪ {fun _ ↦ (0 : MvPolynomial (Fin (f.vars n)) F)})
    have hconst : Synthesis (arithInterpretationWith F C)
        (inputs (f.vars n) ∪ {fun _ ↦ (0 : MvPolynomial (Fin (f.vars n)) F)})
        {fun _ ↦ (MvPolynomial.C (σ := Fin (f.vars n)) (β n j))} 1 := Synthesis.arith_const (β n j)
    exact (hconst.combine hc_syn
      (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))).mono
      Set.Subset.rfl Set.Subset.rfl (by omega)

/-! #### Remark 8.2 (cont.): Poly-Approximation Closure of `VPs` -/

private noncomputable def mapAffineForm {R S σ : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (φ : R →+* S) (L : AffineForm R σ) : AffineForm S σ :=
  ⟨φ L.const, L.linear.mapRange φ (map_zero φ)⟩

private lemma toMvPolynomial_mapAffineForm {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (L : AffineForm R σ) :
    (mapAffineForm φ L).toMvPolynomial = MvPolynomial.map φ L.toMvPolynomial := by
  cases L with | mk c lin =>
  rw [mapAffineForm, AffineForm.toMvPolynomial_mk, AffineForm.toMvPolynomial_mk, map_add,
    MvPolynomial.map_C]
  congr 1
  rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
  simp only [Finsupp.sum, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

private noncomputable def mapABP {R S σ : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (φ : R →+* S) (B : AlgebraicBranchingProgram R σ) : AlgebraicBranchingProgram S σ where
  internalVerts := B.internalVerts
  edges := B.edges
  isForward := B.isForward
  label e := mapAffineForm φ (B.label e)
  label_zero_of_notMem e he := by
    rw [B.label_zero_of_notMem e he]
    ext <;> simp [mapAffineForm]

private lemma toMvPolynomial_mapABP {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (B : AlgebraicBranchingProgram R σ) :
    (mapABP φ B).toMvPolynomial = MvPolynomial.map φ B.toMvPolynomial := by
  have hm_lt {n : ℕ} (hn : n < B.internalVerts + 2) :
      n < (mapABP φ B).internalVerts + 2 := hn
  suffices ∀ (n : ℕ) (hn : n < B.internalVerts + 2),
      (mapABP φ B).nodePoly ⟨n, hm_lt hn⟩ = MvPolynomial.map φ (B.nodePoly ⟨n, hn⟩) from
    this (B.internalVerts + 1) (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rw [(mapABP φ B).nodePoly_eq, B.nodePoly_eq]
    dsimp only []
    split_ifs with h0
    · simp
    · simp only [map_sum, map_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ih u.val u.isLt (Nat.lt_trans u.isLt hn)]
      congr 1
      exact toMvPolynomial_mapAffineForm φ _

private noncomputable def abpConsts {F : Type*} [Zero F] {v : ℕ}
    (B : AlgebraicBranchingProgram F (Fin v)) : Finset F := by
  classical
  exact B.edges.biUnion fun e ↦
    insert (B.label e).const ((B.label e).linear.support.image (B.label e).linear)

private noncomputable def abpLiftSubring {F : Type u} [Field F] {v : ℕ} (α : F)
    (B : AlgebraicBranchingProgram (RatFunc F) (Fin v))
    (hc : ∀ e, (B.label e).const ∈ denomNonzeroSubring α)
    (hl : ∀ e x, (B.label e).linear x ∈ denomNonzeroSubring α) :
    AlgebraicBranchingProgram (denomNonzeroSubring α) (Fin v) where
  internalVerts := B.internalVerts
  edges := B.edges
  isForward := B.isForward
  label e :=
    ⟨⟨(B.label e).const, hc e⟩,
      Finsupp.onFinset (B.label e).linear.support
        (fun x ↦ ⟨(B.label e).linear x, hl e x⟩)
        (fun x hx ↦ Finsupp.mem_support_iff.mpr fun h0 ↦ hx (by simp [h0]))⟩
  label_zero_of_notMem e he := by
    have h0 := B.label_zero_of_notMem e he
    ext x
    · simp [h0]
    · simp [h0]

private lemma abp_exists_subring_poly {F : Type u} [Field F] {v : ℕ} (α : F)
    (B : AlgebraicBranchingProgram (RatFunc F) (Fin v))
    (hmem : ∀ c ∈ abpConsts B, c ∈ denomNonzeroSubring α) :
    ∃ Bα : AlgebraicBranchingProgram F (Fin v),
      Bα.edgeSize = B.edgeSize ∧
      ∃ P : MvPolynomial (Fin v) (denomNonzeroSubring α),
        B.toMvPolynomial = MvPolynomial.map (denomNonzeroSubring α).subtype P ∧
        Bα.toMvPolynomial = MvPolynomial.map (evalAtRingHom α) P := by
  classical
  have hc : ∀ e, (B.label e).const ∈ denomNonzeroSubring α := fun e ↦ by
    by_cases he : e ∈ B.edges
    · exact hmem _ (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_insert_self _ _⟩)
    · rw [B.label_zero_of_notMem e he, AffineForm.zero_const]
      exact Subring.zero_mem _
  have hl : ∀ e x, (B.label e).linear x ∈ denomNonzeroSubring α := fun e x ↦ by
    by_cases he : e ∈ B.edges
    · by_cases hx : x ∈ (B.label e).linear.support
      · exact hmem _ (Finset.mem_biUnion.mpr ⟨e, he,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)⟩)
      · rw [Finsupp.notMem_support_iff.mp hx]
        exact Subring.zero_mem _
    · rw [B.label_zero_of_notMem e he, AffineForm.zero_linear, Finsupp.coe_zero, Pi.zero_apply]
      exact Subring.zero_mem _
  let Bsub := abpLiftSubring α B hc hl
  have hlift : mapABP (denomNonzeroSubring α).subtype Bsub = B := by
    refine AlgebraicBranchingProgram.ext rfl HEq.rfl ?_
    refine heq_of_eq (funext fun e ↦ ?_)
    ext x
    · rfl
    · dsimp only [Bsub, mapABP, abpLiftSubring, mapAffineForm]
      simp only [Finsupp.mapRange_apply, Finsupp.onFinset_apply]
      rfl
  refine ⟨mapABP (evalAtRingHom α) Bsub, rfl, Bsub.toMvPolynomial, ?_,
    toMvPolynomial_mapABP (evalAtRingHom α) Bsub⟩
  rw [← hlift, toMvPolynomial_mapABP]

/-- Every family in `VPs F` lies in `polyApproxClosure VPs F`. -/
theorem VPs_subset_polyApproxClosure (F : Type u) [Field F] :
    VPs F ⊆ polyApproxClosure VPs F := by
  rintro f ⟨hv, s, hs, hB⟩
  refine ⟨fun _ ↦ 0,
    ⟨f.vars, fun n ↦ MvPolynomial.map (algebraMap F (RatFunc F)) (f.poly n)⟩,
    PolynomiallyBounded.const 0, ⟨hv, s, hs, fun n ↦ ?_⟩, fun _ ↦ rfl, fun n ↦ ?_⟩
  · obtain ⟨B, hle, hpoly⟩ := hB n
    exact ⟨mapABP (algebraMap F (RatFunc F)) B, hle, by rw [toMvPolynomial_mapABP, hpoly]⟩
  · simpa using approxPoly_self (f.poly n)

/-- **Remark 8.2 (for `VPs`)**: over any infinite field `F`, `polyApproxClosure VPs F = VPs F`. -/
theorem remark_8_2_VPs (F : Type u) [Field F] [Infinite F] :
    polyApproxClosure VPs F = VPs F := by
  classical
  refine Set.Subset.antisymm ?_ (VPs_subset_polyApproxClosure F)
  rintro f ⟨e, g, he, ⟨hgv, s, hs, hB⟩, hv, happ⟩
  refine ⟨by rw [show f.vars = g.vars from funext fun n ↦ (hv n).symm]; exact hgv,
    fun n ↦ (e n + 1) * s n, by fun_prop, fun n ↦ ?_⟩
  obtain ⟨B, hle, hpoly⟩ := hB n
  let B' : AlgebraicBranchingProgram (RatFunc F) (Fin (f.vars n)) :=
    B.rename (Fin.cast (hv n))
  have hB'_edge : B'.edgeSize ≤ s n := (AlgebraicBranchingProgram.edgeSize_rename_le _ _).trans hle
  have hB'_poly : B'.toMvPolynomial = MvPolynomial.rename (Fin.cast (hv n)) (g.poly n) := by
    rw [AlgebraicBranchingProgram.toMvPolynomial_rename, hpoly]
  obtain ⟨cs, hcs0, hg⟩ := happ n
  let bad : Finset F := (abpConsts B').biUnion fun c ↦ c.denom.roots.toFinset
  obtain ⟨α, hα_inj, hα_avoid⟩ := exists_inj_avoiding bad (e n + 1)
  have hsub : ∀ j : Fin (e n + 1), ∀ c ∈ abpConsts B', c ∈ denomNonzeroSubring (α j) :=
    fun j c hc h0 ↦ hα_avoid j (Finset.mem_biUnion.mpr
      ⟨c, hc, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots c.denom_ne_zero).mpr h0)⟩)
  choose Bα hBα_edge P hPa hPb using
    fun j : Fin (e n + 1) ↦ abp_exists_subring_poly (α j) B' (hsub j)
  let β : Fin (e n + 1) → F := fun j ↦ (Lagrange.basis Finset.univ α j).coeff 0
  let Bsum : AlgebraicBranchingProgram F (Fin (f.vars n)) :=
    AlgebraicBranchingProgram.sumFin fun j ↦ (Bα j).smul (β j)
  refine ⟨Bsum, ?_, ?_⟩
  · refine AlgebraicBranchingProgram.edgeSize_sumFin_le _ fun j ↦ ?_
    exact (AlgebraicBranchingProgram.edgeSize_smul_le _ _).trans ((hBα_edge j).symm ▸ hB'_edge)
  · rw [AlgebraicBranchingProgram.toMvPolynomial_sumFin]
    simp only [AlgebraicBranchingProgram.toMvPolynomial_smul]
    have hBα_poly : ∀ j, (Bα j).toMvPolynomial =
        ∑ i : Fin (e n + 1), MvPolynomial.C (α j ^ i.val) * cs i := fun j ↦ by
      rw [hPb j]
      exact approxPoly_eval_at_alpha (α j) (P j) ((hPa j).symm.trans (hB'_poly.trans hg))
    simp_rw [hBα_poly]
    rw [← lagrange_recover_const_coeff cs α hα_inj, hcs0]

/-! ### 3. Non-Idempotence of `polyApproxClosure` -/

private lemma sq_le_two_pow : ∀ m : ℕ, 4 ≤ m → m * m ≤ 2 ^ m
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, hm => by omega
  | 3, hm => by omega
  | 4, _ => by decide
  | m + 5, _ => by
    have ih := sq_le_two_pow (m + 4) (by omega)
    have hmul : 3 * (m + 4) ≤ (m + 4) * (m + 4) := Nat.mul_le_mul_right (m + 4) (by omega)
    have hlin : 2 * (m + 4) + 1 ≤ (m + 4) * (m + 4) := by omega
    calc (m + 5) * (m + 5) = (m + 4) * (m + 4) + (2 * (m + 4) + 1) := by ring
      _ ≤ (m + 4) * (m + 4) + (m + 4) * (m + 4) := Nat.add_le_add_left hlin _
      _ ≤ 2 ^ (m + 4) + 2 ^ (m + 4) := Nat.add_le_add ih ih
      _ = 2 ^ (m + 5) := by rw [pow_succ 2 (m + 4)]; omega

private lemma exists_pow_lt_two_pow (d N : ℕ) : ∃ n, N ≤ n ∧ n ^ d < 2 ^ n := by
  let m := max (max N 4) (d + 1)
  have hm4 : 4 ≤ m := le_trans (le_max_right N 4) (le_max_left _ _)
  have hmN : N ≤ m := le_trans (le_max_left N 4) (le_max_left _ _)
  have hmd : d < m := Nat.lt_of_succ_le (le_max_right _ _)
  refine ⟨2 ^ m, hmN.trans Nat.lt_two_pow_self.le, ?_⟩
  rw [← pow_mul]
  refine Nat.pow_lt_pow_right (by decide) ?_
  calc m * d < m * m := Nat.mul_lt_mul_of_pos_left hmd (by omega)
    _ ≤ 2 ^ m := sq_le_two_pow m hm4

private lemma approxPoly_zero_coeff_poly {F : Type u} [Field F] {e : ℕ}
    {P : MvPolynomial (Fin 2) (RatFunc F)} (hP : ApproxPoly 0 e P)
    (m : Fin 2 →₀ ℕ) :
    ∃ p : Polynomial F,
      p.natDegree ≤ e ∧ p.coeff 0 = 0 ∧
      algebraMap (Polynomial F) (RatFunc F) p = P.coeff m := by
  obtain ⟨cs, hcs0, hsum⟩ := hP
  refine ⟨∑ i : Fin (e + 1), Polynomial.monomial i.val ((cs i).coeff m), ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le e, fun i _ ↦ (Polynomial.natDegree_monomial_le _).trans (by omega)⟩
  · change Polynomial.lcoeff F 0
        (∑ i : Fin (e + 1), Polynomial.monomial i.val ((cs i).coeff m)) = 0
    simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single (0 : Fin (e + 1))]
    · simp [hcs0]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hsum, MvPolynomial.coeff_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ← eps_eq,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm]
    rfl

private lemma one_le_natDegree_of_ne_zero_of_coeff_zero {F : Type*} [Field F]
    {p : Polynomial F} (hp0 : p ≠ 0) (hc0 : p.coeff 0 = 0) : 1 ≤ p.natDegree := by
  by_contra hlt
  have h0 : p.natDegree = 0 := by omega
  have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
  rw [hc0, map_zero] at hC
  exact hp0 hC

private lemma not_approxPoly_exp_const {F : Type u} [Field F] {e n : ℕ}
    {a b : RatFunc F} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (happ : ApproxPoly 0 e
      (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C b * MvPolynomial.X 1 +
        MvPolynomial.C (a ^ (2 ^ n) * b))) :
    2 ^ n + 1 ≤ e := by
  have hm01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
    have := congrArg (fun φ : Fin 2 →₀ ℕ ↦ φ 0) h
    simp at this
  have hm00 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := fun h ↦ by
    have := congrArg (fun φ : Fin 2 →₀ ℕ ↦ φ 0) h
    simp at this
  have hm10 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := fun h ↦ by
    have := congrArg (fun φ : Fin 2 →₀ ℕ ↦ φ 1) h
    simp at this
  obtain ⟨pa, _, hpa0, hpa_alg⟩ := approxPoly_zero_coeff_poly happ (Finsupp.single 0 1)
  obtain ⟨pb, _, hpb0, hpb_alg⟩ := approxPoly_zero_coeff_poly happ (Finsupp.single 1 1)
  obtain ⟨pc, hpc_deg, _, hpc_alg⟩ := approxPoly_zero_coeff_poly happ 0
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
    hm01, hm01.symm, hm00, hm00.symm, hm10, hm10.symm, ↓reduceIte,
    mul_one, mul_zero, add_zero, zero_add] at hpa_alg hpb_alg hpc_alg
  have hpa_ne : pa ≠ 0 := fun h ↦ ha0 (by rw [← hpa_alg, h, map_zero])
  have hpb_ne : pb ≠ 0 := fun h ↦ hb0 (by rw [← hpb_alg, h, map_zero])
  have hpa_deg1 : 1 ≤ pa.natDegree := one_le_natDegree_of_ne_zero_of_coeff_zero hpa_ne hpa0
  have hpb_deg1 : 1 ≤ pb.natDegree := one_le_natDegree_of_ne_zero_of_coeff_zero hpb_ne hpb0
  have hpc_eq : pc = pa ^ (2 ^ n) * pb := by
    apply IsFractionRing.injective (Polynomial F) (RatFunc F)
    rw [hpc_alg, map_mul, map_pow, hpa_alg, hpb_alg]
  have hpa_pow : pa ^ (2 ^ n) ≠ 0 := pow_ne_zero (2 ^ n) hpa_ne
  rw [hpc_eq, Polynomial.natDegree_mul hpa_pow hpb_ne, Polynomial.natDegree_pow] at hpc_deg
  have hpow_le : 2 ^ n ≤ 2 ^ n * pa.natDegree := Nat.le_mul_of_pos_right _ hpa_deg1
  omega

/-- `polyApproxClosure` is not idempotent in general: over every field `F`, there exists a class
`C` such that `polyApproxClosure (polyApproxClosure C) F ≠ polyApproxClosure C F`, refuting the
closure-operator inference at `paper.md:282`. -/
theorem not_polyApproxClosure_idempotent (F : Type u) [Field F] :
    ∃ C : ∀ (K : Type u) [Field K], Set (PolynomialFamily K),
      polyApproxClosure (polyApproxClosure C) F ≠ polyApproxClosure C F := by
  let C : ∀ (K : Type u) [Field K], Set (PolynomialFamily K) := fun K _ ↦
    { g | ∀ n, ∃ hv : g.vars n = 2, ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧
        MvPolynomial.rename (Fin.cast hv) (g.poly n) =
          MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 +
            MvPolynomial.C (a ^ (2 ^ n) * b) }
  refine ⟨C, fun heq ↦ ?_⟩
  let f : PolynomialFamily F := { vars := fun _ ↦ 2, poly := fun _ ↦ 0 }
  have hf_in : f ∈ polyApproxClosure (polyApproxClosure C) F := by
    let g : PolynomialFamily (RatFunc F) :=
      { vars := fun _ ↦ 2, poly := fun _ ↦ MvPolynomial.C (eps F) * MvPolynomial.X 0 }
    refine ⟨fun _ ↦ 1, g, PolynomiallyBounded.const 1, ?_, fun _ ↦ rfl, fun n ↦ ?_⟩
    · let a₀ : RatFunc (RatFunc F) := algebraMap (RatFunc F) (RatFunc (RatFunc F)) (eps F)
      let b₀ : RatFunc (RatFunc F) := eps (RatFunc F)
      let h : PolynomialFamily (RatFunc (RatFunc F)) :=
        { vars := fun _ ↦ 2
          poly := fun n ↦ MvPolynomial.C a₀ * MvPolynomial.X 0 +
            MvPolynomial.C b₀ * MvPolynomial.X 1 + MvPolynomial.C (a₀ ^ (2 ^ n) * b₀) }
      refine ⟨fun _ ↦ 1, h, PolynomiallyBounded.const 1, ?_, fun _ ↦ rfl, fun n ↦ ?_⟩
      · intro n
        refine ⟨rfl, a₀, b₀,
          (map_ne_zero_iff _ (RingHom.injective _)).mpr (eps_ne_zero F),
          eps_ne_zero (RatFunc F), ?_⟩
        simp [h]
      · refine ⟨![MvPolynomial.C (eps F) * MvPolynomial.X 0,
            MvPolynomial.X 1 + MvPolynomial.C ((eps F) ^ (2 ^ n))], rfl, ?_⟩
        change MvPolynomial.rename (Fin.cast rfl) (h.poly n) = _
        rw [show Fin.cast (rfl : 2 = 2) = id from funext fun _ ↦ rfl, MvPolynomial.rename_id]
        simp [h, a₀, b₀, Fin.sum_univ_two]
        ring
    · refine ⟨![0, MvPolynomial.X 0], rfl, ?_⟩
      simp [g]
  have hf_not : f ∉ polyApproxClosure C F := by
    rintro ⟨e, g, he, hg, hv, happ⟩
    have hbound : ∀ n, 2 ^ n + 1 ≤ e n := by
      intro n
      obtain ⟨hvn, a, b, ha0, hb0, hpoly⟩ := hg n
      have hcast_eq : MvPolynomial.rename (Fin.cast (hv n)) (g.poly n) =
          MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 +
            MvPolynomial.C (a ^ (2 ^ n) * b) := hpoly
      have happ' : ApproxPoly 0 (e n)
          (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C b * MvPolynomial.X 1 +
            MvPolynomial.C (a ^ (2 ^ n) * b)) := by
        have h0 := happ n
        rw [hcast_eq] at h0
        exact h0
      exact not_approxPoly_exp_const ha0 hb0 happ'
    obtain ⟨d, hd⟩ := he
    rw [Filter.EventuallyLE, Filter.eventually_atTop] at hd
    obtain ⟨N, hN⟩ := hd
    obtain ⟨n, hnN, hlt⟩ := exists_pow_lt_two_pow d N
    have h1 := hbound n
    have h2 := hN n hnN
    omega
  exact hf_not (heq ▸ hf_in)

end Papers.lipics_ccc_2017_20

