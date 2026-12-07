module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J J H Bashingwa, A H Kara, "A basis of
   hierarchy of generalized symmetries and their conservation laws for the (3+1)-dimensional
   diffusion equation", arXiv:1712.02117v1, https://arxiv.org/abs/1712.02117. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_1712_02117.PointVectorFields

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Point Symmetry Lie Algebra of the (3+1)-D Diffusion Equation

This module formalizes the 13-dimensional Lie algebra of point symmetry generators
`X_1, ..., X_{13}` (`ptGen`) and the infinite-dimensional family `X_{14}(f)` (`ptGenInf`) of
the (3+1)-dimensional diffusion equation `u_t = u_{xx} + u_{yy} + u_{zz}`, verifies all 78
upper-triangular Lie bracket relations (`lie_ptGen_eq`), proves linear independence of rank 13,
and constructs the closed 13-, 10-, and 7-dimensional Lie subalgebras (`ptLieAlgebra`,
`ptSubalgebra10`, `ptSubalgebra7`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `ptGen`, `ptGenInf`: the 13 finite-dimensional generators `X_1, ..., X_{13}` and the
  infinite-dimensional family `X_{14}(f) = f(t, x, y, z) ∂_u`.
* `ptGenTerm`, `ptGenBracket`, `lie_ptGen_eq`, `lie_ptGen_pointVF`: complete verification of all
  33 nonzero and 45 vanishing upper-triangular commutators, plus individual lemmas for all 33
  nonzero brackets.
* `linearIndependent_ptGen`, `linearIndependent_ptGen_pointVF`: `ℝ`-linear independence of the
  13 generators.
* `mkSubalgebraFromSpan`, `ptLieAlgebra`, `ptSubalgebra10`, `ptSubalgebra7`, `ptLieAlgebraVF`,
  `ptSubalgebra10VF`, `ptSubalgebra7VF`: the 13-, 10-, and 7-dimensional closed Lie subalgebras
  and their exact `Module.finrank` values.

## Source correspondence

* `main.tex`, Section 2.1 (point generators and 13- and
  10-dimensional commutator tables, lines 244–308) and Section 4 (lines 1824–1842).

## Formalization notes

* Line 250 (and line 1830) of `main.tex` prints `X_5 = -x ∂_z + z ∂_y`; this module uses the
  spatial rotation generator `X_5 = -x ∂_z + z ∂_x` (`ptGen 4`).
-/

public section

namespace Papers.arxiv_1712_02117

noncomputable section

open scoped ContDiff

/-! ### The 13 Point Symmetry Generators and Infinite-Dimensional Family -/

/-- The 13 point symmetry generators `X_1, ..., X_{13}` of the (3+1)-D diffusion equation, indexed
by `k : Fin 13` (`k = 0` for `X_1`, ..., `k = 12` for `X_{13}`). Generator `X_5` (`k = 4`) is
the rotation `-x ∂_z + z ∂_x` in the `(x, z)`-plane. -/
@[expose]
def ptGen (k : Fin 13) : AffinePointVF :=
  let t : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 0
  let x : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 1
  let y : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 2
  let z : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 3
  match k with
  | 0 => ⟨![0, MvPolynomial.C 2 * t, 0, 0], -x⟩
  | 1 => ⟨![0, 0, MvPolynomial.C 2 * t, 0], -y⟩
  | 2 => ⟨![0, 0, 0, MvPolynomial.C 2 * t], -z⟩
  | 3 => ⟨![0, y, -x, 0], 0⟩
  | 4 => ⟨![0, z, 0, -x], 0⟩
  | 5 => ⟨![0, 1, 0, 0], 0⟩
  | 6 => ⟨![0, 0, z, -y], 0⟩
  | 7 => ⟨![0, 0, 1, 0], 0⟩
  | 8 => ⟨![0, 0, 0, 1], 0⟩
  | 9 => ⟨0, 1⟩
  | 10 => ⟨![1, 0, 0, 0], 0⟩
  | 11 => ⟨![MvPolynomial.C 2 * t, x, y, z], 0⟩
  | 12 => ⟨![MvPolynomial.C 4 * t ^ 2, MvPolynomial.C 4 * t * x,
      MvPolynomial.C 4 * t * y, MvPolynomial.C 4 * t * z],
      -(MvPolynomial.C 6 * t + x ^ 2 + y ^ 2 + z ^ 2)⟩

/-- Unfolding lemma for `ptGen`. -/
theorem ptGen_def (k : Fin 13) :
    ptGen k =
      let t : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 0
      let x : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 1
      let y : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 2
      let z : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 3
      match k with
      | 0 => ⟨![0, MvPolynomial.C 2 * t, 0, 0], -x⟩
      | 1 => ⟨![0, 0, MvPolynomial.C 2 * t, 0], -y⟩
      | 2 => ⟨![0, 0, 0, MvPolynomial.C 2 * t], -z⟩
      | 3 => ⟨![0, y, -x, 0], 0⟩
      | 4 => ⟨![0, z, 0, -x], 0⟩
      | 5 => ⟨![0, 1, 0, 0], 0⟩
      | 6 => ⟨![0, 0, z, -y], 0⟩
      | 7 => ⟨![0, 0, 1, 0], 0⟩
      | 8 => ⟨![0, 0, 0, 1], 0⟩
      | 9 => ⟨0, 1⟩
      | 10 => ⟨![1, 0, 0, 0], 0⟩
      | 11 => ⟨![MvPolynomial.C 2 * t, x, y, z], 0⟩
      | 12 => ⟨![MvPolynomial.C 4 * t ^ 2, MvPolynomial.C 4 * t * x,
          MvPolynomial.C 4 * t * y, MvPolynomial.C 4 * t * z],
          -(MvPolynomial.C 6 * t + x ^ 2 + y ^ 2 + z ^ 2)⟩ := by rfl

/-- The infinite-dimensional symmetry generator `X_{14}(f) = f(t, x, y, z) ∂_u`. -/
def ptGenInf (f : (Fin 4 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) : PointVectorField where
  ξ := fun _ _ _ ↦ 0
  η := fun x _ ↦ f x
  contDiff_ξ := fun _ ↦ contDiff_const
  contDiff_η := hf.comp contDiff_fst

@[simp]
theorem ptGenInf_ξ (f : (Fin 4 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (i : Fin 4) (x : Fin 4 → ℝ) (u : ℝ) : (ptGenInf f hf).ξ i x u = 0 := by rfl

@[simp]
theorem ptGenInf_η (f : (Fin 4 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (x : Fin 4 → ℝ) (u : ℝ) : (ptGenInf f hf).η x u = f x := by rfl

private def ptGenEvalξ (k i : ℕ) (x : Fin 4 → ℝ) : ℝ :=
  match k, i with
  | 0, 1 => 2 * x 0 | 1, 2 => 2 * x 0 | 2, 3 => 2 * x 0
  | 3, 1 => x 2 | 3, 2 => -x 1 | 4, 1 => x 3 | 4, 3 => -x 1
  | 5, 1 => 1 | 6, 2 => x 3 | 6, 3 => -x 2 | 7, 2 => 1 | 8, 3 => 1 | 10, 0 => 1
  | 11, 0 => 2 * x 0 | 11, 1 => x 1 | 11, 2 => x 2 | 11, 3 => x 3
  | 12, 0 => 4 * x 0 ^ 2 | 12, 1 => 4 * x 0 * x 1
  | 12, 2 => 4 * x 0 * x 2 | 12, 3 => 4 * x 0 * x 3 | _, _ => 0

private def ptGenEvalf (k : ℕ) (x : Fin 4 → ℝ) : ℝ :=
  match k with
  | 0 => -x 1 | 1 => -x 2 | 2 => -x 3 | 9 => 1
  | 12 => -(6 * x 0 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) | _ => 0

private abbrev ZMon := ℕ × ℕ × ℕ × ℕ
private abbrev ZPoly := List (ZMon × ℤ)

private def zMonLt (a b : ZMon) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 &&
    (a.2.2.1 < b.2.2.1 || (a.2.2.1 == b.2.2.1 && a.2.2.2 < b.2.2.2)))))

private def zMonAdd (a b : ZMon) : ZMon :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private def evalZMon (m : ZMon) (x : Fin 4 → ℝ) : ℝ :=
  x 0 ^ m.1 * x 1 ^ m.2.1 * x 2 ^ m.2.2.1 * x 3 ^ m.2.2.2

private theorem evalZMon_add (a b : ZMon) (x : Fin 4 → ℝ) :
    evalZMon (zMonAdd a b) x = evalZMon a x * evalZMon b x := by
  simp only [evalZMon, zMonAdd, pow_add]; ring

private def evalZP (p : ZPoly) (x : Fin 4 → ℝ) : ℝ :=
  p.foldr (fun tc acc ↦ (tc.2 : ℝ) * evalZMon tc.1 x + acc) 0

private def zpInsert (m : ZMon) (c : ℤ) : ZPoly → ZPoly
  | [] => if c = 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    if m = m' then if c + c' = 0 then rest else (m, c + c') :: rest
    else if zMonLt m m' then if c = 0 then (m', c') :: rest else (m, c) :: (m', c') :: rest
    else (m', c') :: zpInsert m c rest

private theorem evalZP_insert (m : ZMon) (c : ℤ) (p : ZPoly) (x : Fin 4 → ℝ) :
    evalZP (zpInsert m c p) x = (c : ℝ) * evalZMon m x + evalZP p x := by
  induction p with
  | nil => simp only [zpInsert, evalZP, List.foldr_nil]; split_ifs <;> simp_all
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [zpInsert]
    split_ifs with heq hsum hlt hc
    · subst heq
      have h0 : (c : ℝ) * evalZMon m x + (c' : ℝ) * evalZMon m x = 0 := by
        rw [← add_mul, ← Int.cast_add, hsum, Int.cast_zero, zero_mul]
      simp only [evalZP, List.foldr_cons]; linarith
    · subst heq
      simp only [evalZP, List.foldr_cons, Int.cast_add]; ring
    · simp only [evalZP, List.foldr_cons, hc, Int.cast_zero, zero_mul, zero_add]
    · simp only [evalZP, List.foldr_cons]
    · simp only [evalZP, List.foldr_cons] at ih ⊢; rw [ih]; ring

private def zpAdd (p q : ZPoly) : ZPoly :=
  q.foldr (fun tc acc ↦ zpInsert tc.1 tc.2 acc) p

private theorem evalZP_add (p q : ZPoly) (x : Fin 4 → ℝ) :
    evalZP (zpAdd p q) x = evalZP p x + evalZP q x := by
  induction q with
  | nil => simp [zpAdd, evalZP]
  | cons hd tl ih =>
    change evalZP (zpInsert hd.1 hd.2 (zpAdd p tl)) x =
      evalZP p x + ((hd.2 : ℝ) * evalZMon hd.1 x + evalZP tl x)
    rw [evalZP_insert, ih]; ring

private def zpSmul (k : ℤ) (p : ZPoly) : ZPoly :=
  p.foldr (fun tc acc ↦ zpInsert tc.1 (k * tc.2) acc) []

private theorem evalZP_smul (k : ℤ) (p : ZPoly) (x : Fin 4 → ℝ) :
    evalZP (zpSmul k p) x = (k : ℝ) * evalZP p x := by
  induction p with
  | nil => simp [zpSmul, evalZP]
  | cons hd tl ih =>
    change evalZP (zpInsert hd.1 (k * hd.2) (zpSmul k tl)) x =
      (k : ℝ) * ((hd.2 : ℝ) * evalZMon hd.1 x + evalZP tl x)
    rw [evalZP_insert, ih, Int.cast_mul]; ring

private def zpSub (p q : ZPoly) : ZPoly := zpAdd p (zpSmul (-1) q)

private theorem evalZP_sub (p q : ZPoly) (x : Fin 4 → ℝ) :
    evalZP (zpSub p q) x = evalZP p x - evalZP q x := by
  simp only [zpSub, evalZP_add, evalZP_smul, Int.cast_neg, Int.cast_one]; ring

private def zpMulTerm (m : ZMon) (c : ℤ) (q : ZPoly) : ZPoly :=
  q.foldr (fun tc acc ↦ zpInsert (zMonAdd m tc.1) (c * tc.2) acc) []

private theorem evalZP_mulTerm (m : ZMon) (c : ℤ) (q : ZPoly) (x : Fin 4 → ℝ) :
    evalZP (zpMulTerm m c q) x = (c : ℝ) * evalZMon m x * evalZP q x := by
  induction q with
  | nil => simp [zpMulTerm, evalZP]
  | cons hd tl ih =>
    change evalZP (zpInsert (zMonAdd m hd.1) (c * hd.2) (zpMulTerm m c tl)) x =
      (c : ℝ) * evalZMon m x * ((hd.2 : ℝ) * evalZMon hd.1 x + evalZP tl x)
    rw [evalZP_insert, ih, evalZMon_add, Int.cast_mul]; ring

private def zpMul (p q : ZPoly) : ZPoly :=
  p.foldr (fun tc acc ↦ zpAdd (zpMulTerm tc.1 tc.2 q) acc) []

private theorem evalZP_mul (p q : ZPoly) (x : Fin 4 → ℝ) :
    evalZP (zpMul p q) x = evalZP p x * evalZP q x := by
  induction p with
  | nil => simp [zpMul, evalZP]
  | cons hd tl ih =>
    change evalZP (zpAdd (zpMulTerm hd.1 hd.2 q) (zpMul tl q)) x =
      ((hd.2 : ℝ) * evalZMon hd.1 x + evalZP tl x) * evalZP q x
    rw [evalZP_add, evalZP_mulTerm, ih]; ring

private def zpξ (k i : ℕ) : ZPoly :=
  match k, i with
  | 0, 1 => [((1, 0, 0, 0), 2)] | 1, 2 => [((1, 0, 0, 0), 2)] | 2, 3 => [((1, 0, 0, 0), 2)]
  | 3, 1 => [((0, 0, 1, 0), 1)] | 3, 2 => [((0, 1, 0, 0), -1)]
  | 4, 1 => [((0, 0, 0, 1), 1)] | 4, 3 => [((0, 1, 0, 0), -1)]
  | 5, 1 => [((0, 0, 0, 0), 1)] | 6, 2 => [((0, 0, 0, 1), 1)] | 6, 3 => [((0, 0, 1, 0), -1)]
  | 7, 2 => [((0, 0, 0, 0), 1)] | 8, 3 => [((0, 0, 0, 0), 1)] | 10, 0 => [((0, 0, 0, 0), 1)]
  | 11, 0 => [((1, 0, 0, 0), 2)] | 11, 1 => [((0, 1, 0, 0), 1)]
  | 11, 2 => [((0, 0, 1, 0), 1)] | 11, 3 => [((0, 0, 0, 1), 1)]
  | 12, 0 => [((2, 0, 0, 0), 4)] | 12, 1 => [((1, 1, 0, 0), 4)]
  | 12, 2 => [((1, 0, 1, 0), 4)] | 12, 3 => [((1, 0, 0, 1), 4)] | _, _ => []

private def zpf (k : ℕ) : ZPoly :=
  match k with
  | 0 => [((0, 1, 0, 0), -1)] | 1 => [((0, 0, 1, 0), -1)] | 2 => [((0, 0, 0, 1), -1)]
  | 9 => [((0, 0, 0, 0), 1)]
  | 12 => [((1, 0, 0, 0), -6), ((0, 2, 0, 0), -1), ((0, 0, 2, 0), -1), ((0, 0, 0, 2), -1)]
  | _ => []

private def zpDξ (k j i : ℕ) : ZPoly :=
  match k, j, i with
  | 0, 0, 1 => [((0, 0, 0, 0), 2)] | 1, 0, 2 => [((0, 0, 0, 0), 2)]
  | 2, 0, 3 => [((0, 0, 0, 0), 2)]
  | 3, 2, 1 => [((0, 0, 0, 0), 1)] | 3, 1, 2 => [((0, 0, 0, 0), -1)]
  | 4, 3, 1 => [((0, 0, 0, 0), 1)] | 4, 1, 3 => [((0, 0, 0, 0), -1)]
  | 6, 3, 2 => [((0, 0, 0, 0), 1)] | 6, 2, 3 => [((0, 0, 0, 0), -1)]
  | 11, 0, 0 => [((0, 0, 0, 0), 2)] | 11, 1, 1 => [((0, 0, 0, 0), 1)]
  | 11, 2, 2 => [((0, 0, 0, 0), 1)] | 11, 3, 3 => [((0, 0, 0, 0), 1)]
  | 12, 0, 0 => [((1, 0, 0, 0), 8)] | 12, 0, 1 => [((0, 1, 0, 0), 4)]
  | 12, 1, 1 => [((1, 0, 0, 0), 4)] | 12, 0, 2 => [((0, 0, 1, 0), 4)]
  | 12, 2, 2 => [((1, 0, 0, 0), 4)] | 12, 0, 3 => [((0, 0, 0, 1), 4)]
  | 12, 3, 3 => [((1, 0, 0, 0), 4)] | _, _, _ => []

private def zpDf (k j : ℕ) : ZPoly :=
  match k, j with
  | 0, 1 => [((0, 0, 0, 0), -1)] | 1, 2 => [((0, 0, 0, 0), -1)]
  | 2, 3 => [((0, 0, 0, 0), -1)] | 12, 0 => [((0, 0, 0, 0), -6)]
  | 12, 1 => [((0, 1, 0, 0), -2)] | 12, 2 => [((0, 0, 1, 0), -2)]
  | 12, 3 => [((0, 0, 0, 1), -2)] | _, _ => []

private theorem eval_ptGen_ξ (k : Fin 13) (i : Fin 4) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x ((ptGen k).ξ i) = ptGenEvalξ k.val i.val x := by
  fin_cases k <;> fin_cases i <;> dsimp [ptGenEvalξ] <;> simp [ptGen]

private theorem eval_ptGen_f (k : Fin 13) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (ptGen k).f = ptGenEvalf k.val x := by
  fin_cases k <;> dsimp [ptGenEvalf] <;> simp [ptGen]

private theorem evalZP_zpξ (k : Fin 13) (i : Fin 4) (x : Fin 4 → ℝ) :
    evalZP (zpξ k.val i.val) x = ptGenEvalξ k.val i.val x := by
  fin_cases k <;> fin_cases i <;>
    dsimp [zpξ, ptGenEvalξ] <;> simp [evalZP, evalZMon, mul_assoc]

private theorem evalZP_zpf (k : Fin 13) (x : Fin 4 → ℝ) :
    evalZP (zpf k.val) x = ptGenEvalf k.val x := by
  fin_cases k <;> dsimp [zpf, ptGenEvalf] <;> simp [evalZP, evalZMon]; ring

private theorem eval_pderiv_ptGen_ξ_0 (k : Fin 13) (hk : k.val < 4) (j i : Fin 4)
    (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (MvPolynomial.pderiv j ((ptGen k).ξ i)) =
      evalZP (zpDξ k.val j.val i.val) x := by
  fin_cases k
  all_goals first | exact absurd hk (by decide) |
    (fin_cases j <;> fin_cases i <;> dsimp [zpDξ] <;> simp [ptGen, evalZP, evalZMon])

private theorem eval_pderiv_ptGen_ξ_1 (k : Fin 13) (hk1 : 4 ≤ k.val) (hk2 : k.val < 8)
    (j i : Fin 4) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (MvPolynomial.pderiv j ((ptGen k).ξ i)) =
      evalZP (zpDξ k.val j.val i.val) x := by
  fin_cases k
  all_goals first | exact absurd hk1 (by decide) | exact absurd hk2 (by decide) |
    (fin_cases j <;> fin_cases i <;> dsimp [zpDξ] <;> simp [ptGen, evalZP, evalZMon])

private theorem eval_pderiv_ptGen_ξ_2 (k : Fin 13) (hk1 : 8 ≤ k.val) (hk2 : k.val < 12)
    (j i : Fin 4) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (MvPolynomial.pderiv j ((ptGen k).ξ i)) =
      evalZP (zpDξ k.val j.val i.val) x := by
  fin_cases k
  all_goals first | exact absurd hk1 (by decide) | exact absurd hk2 (by decide) |
    (fin_cases j <;> fin_cases i <;> dsimp [zpDξ] <;> simp [ptGen, evalZP, evalZMon])

private theorem eval_pderiv_ptGen_ξ (k : Fin 13) (j i : Fin 4) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (MvPolynomial.pderiv j ((ptGen k).ξ i)) =
      evalZP (zpDξ k.val j.val i.val) x := by
  by_cases h0 : k.val < 4
  · exact eval_pderiv_ptGen_ξ_0 k h0 j i x
  · by_cases h1 : k.val < 8
    · exact eval_pderiv_ptGen_ξ_1 k (by omega) h1 j i x
    · by_cases h2 : k.val < 12
      · exact eval_pderiv_ptGen_ξ_2 k (by omega) h2 j i x
      · have hk12 : k = 12 := Fin.ext (by omega)
        subst hk12; fin_cases j <;> fin_cases i <;>
          dsimp [zpDξ] <;> simp [ptGen, evalZP, evalZMon] <;> ring

private theorem eval_pderiv_ptGen_f (k : Fin 13) (j : Fin 4) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (MvPolynomial.pderiv j (ptGen k).f) = evalZP (zpDf k.val j.val) x := by
  by_cases hk : k = 12
  · subst hk; fin_cases j <;> dsimp [zpDf] <;> simp [ptGen, evalZP, evalZMon]
  · fin_cases k
    all_goals first | exact absurd rfl hk |
      (fin_cases j <;> dsimp [zpDf] <;> simp [ptGen, evalZP, evalZMon])

/-- Structure constants `(c₁, k₁), (c₂, k₂)` for `[X_i, X_j]` with `i < j`. -/
@[expose]
def ptGenTerm (i j : ℕ) : (ℤ × Fin 13) × (ℤ × Fin 13) :=
  match i, j with
  | 0, 3 => ((-1, 1), (0, 0)) | 0, 4 => ((-1, 2), (0, 0)) | 0, 5 => ((1, 9), (0, 0))
  | 0, 10 => ((-2, 5), (0, 0)) | 0, 11 => ((-1, 0), (0, 0))
  | 1, 3 => ((1, 0), (0, 0)) | 1, 6 => ((-1, 2), (0, 0)) | 1, 7 => ((1, 9), (0, 0))
  | 1, 10 => ((-2, 7), (0, 0)) | 1, 11 => ((-1, 1), (0, 0))
  | 2, 4 => ((1, 0), (0, 0)) | 2, 6 => ((1, 1), (0, 0)) | 2, 8 => ((1, 9), (0, 0))
  | 2, 10 => ((-2, 8), (0, 0)) | 2, 11 => ((-1, 2), (0, 0))
  | 3, 4 => ((1, 6), (0, 0)) | 3, 5 => ((1, 7), (0, 0)) | 3, 6 => ((-1, 4), (0, 0))
  | 3, 7 => ((-1, 5), (0, 0))
  | 4, 5 => ((1, 8), (0, 0)) | 4, 6 => ((1, 3), (0, 0)) | 4, 8 => ((-1, 5), (0, 0))
  | 5, 11 => ((1, 5), (0, 0)) | 5, 12 => ((2, 0), (0, 0))
  | 6, 7 => ((1, 8), (0, 0)) | 6, 8 => ((-1, 7), (0, 0))
  | 7, 11 => ((1, 7), (0, 0)) | 7, 12 => ((2, 1), (0, 0))
  | 8, 11 => ((1, 8), (0, 0)) | 8, 12 => ((2, 2), (0, 0))
  | 10, 11 => ((2, 10), (0, 0)) | 10, 12 => ((4, 11), (-6, 9)) | 11, 12 => ((2, 12), (0, 0))
  | _, _ => ((0, 0), (0, 0))

/-- Expected commutator `[ptGen i, ptGen j]` matching the commutator table of the 13-dimensional
point symmetry Lie algebra. -/
def ptGenBracket (i j : Fin 13) : AffinePointVF :=
  if i.val < j.val then
    (let t := ptGenTerm i.val j.val; (t.1.1 : ℝ) • ptGen t.1.2 + (t.2.1 : ℝ) • ptGen t.2.2)
  else if j.val < i.val then
    (let t := ptGenTerm j.val i.val; -((t.1.1 : ℝ) • ptGen t.1.2 + (t.2.1 : ℝ) • ptGen t.2.2))
  else 0

theorem ptGenBracket_def (i j : Fin 13) :
    ptGenBracket i j =
      if i.val < j.val then
        (let t := ptGenTerm i.val j.val; (t.1.1 : ℝ) • ptGen t.1.2 + (t.2.1 : ℝ) • ptGen t.2.2)
      else if j.val < i.val then
        (let t := ptGenTerm j.val i.val; -((t.1.1 : ℝ) • ptGen t.1.2 + (t.2.1 : ℝ) • ptGen t.2.2))
      else 0 := by rfl

@[simp]
theorem ptGenBracket_self (i : Fin 13) : ptGenBracket i i = 0 := by simp [ptGenBracket]

/-- Skew-symmetry of the tabulated bracket `ptGenBracket`. -/
theorem ptGenBracket_skew (i j : Fin 13) : ptGenBracket i j = -ptGenBracket j i := by
  rw [ptGenBracket_def, ptGenBracket_def]
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp [h, not_lt_of_gt h]
  · simp [h]
  · simp [h, not_lt_of_gt h]

private theorem zp_bracket_ξ_eq (d : Fin 4) : ∀ i j : Fin 13, i.val < j.val →
    (Fin.foldr 4 (fun m acc ↦ zpAdd (zpSub (zpMul (zpξ i.val m.val) (zpDξ j.val m.val d.val))
      (zpMul (zpξ j.val m.val) (zpDξ i.val m.val d.val))) acc) []) =
    let t := ptGenTerm i.val j.val
    zpAdd (zpSmul t.1.1 (zpξ t.1.2.val d.val)) (zpSmul t.2.1 (zpξ t.2.2.val d.val)) := by
  fin_cases d <;> decide

private theorem zp_bracket_f_eq : ∀ i j : Fin 13, i.val < j.val →
    (Fin.foldr 4 (fun m acc ↦ zpAdd (zpSub (zpMul (zpξ i.val m.val) (zpDf j.val m.val))
      (zpMul (zpξ j.val m.val) (zpDf i.val m.val))) acc) []) =
    let t := ptGenTerm i.val j.val
    zpAdd (zpSmul t.1.1 (zpf t.1.2.val)) (zpSmul t.2.1 (zpf t.2.2.val)) := by
  decide

private theorem evalZP_foldr4 (g : Fin 4 → ZPoly) (x : Fin 4 → ℝ) :
    evalZP (Fin.foldr 4 (fun m acc ↦ zpAdd (g m) acc) []) x = ∑ m : Fin 4, evalZP (g m) x := by
  rw [Fin.foldr_succ, Fin.foldr_succ, Fin.foldr_succ, Fin.foldr_succ, Fin.foldr_zero,
    Fin.sum_univ_four]
  rw [evalZP_add, evalZP_add, evalZP_add, evalZP_add]
  have hnil : evalZP [] x = 0 := rfl
  rw [hnil, add_zero]
  change evalZP (g 0) x + (evalZP (g 1) x + (evalZP (g 2) x + evalZP (g 3) x)) = _
  ring

private theorem lie_ptGen_of_lt {i j : Fin 13} (h : i.val < j.val) :
    ⁅ptGen i, ptGen j⁆ = ptGenBracket i j := by
  refine AffinePointVF.ext_eval (fun d x ↦ ?_) (fun x ↦ ?_)
  · have hzp := congrArg (fun p ↦ evalZP p x) (zp_bracket_ξ_eq d i j h)
    rw [evalZP_foldr4] at hzp
    simp only [evalZP_sub, evalZP_mul, evalZP_add, evalZP_smul, evalZP_zpξ] at hzp
    simp [ptGenBracket, h, eval_ptGen_ξ, eval_pderiv_ptGen_ξ, hzp]
  · have hzp := congrArg (fun p ↦ evalZP p x) (zp_bracket_f_eq i j h)
    rw [evalZP_foldr4] at hzp
    simp only [evalZP_sub, evalZP_mul, evalZP_add, evalZP_smul, evalZP_zpξ, evalZP_zpf] at hzp
    simp [ptGenBracket, h, eval_ptGen_ξ, eval_ptGen_f, eval_pderiv_ptGen_f, hzp]

/-- Unified Lie bracket relation for all pairs among the 13 point symmetry generators (all 33
nonzero and 45 vanishing upper-triangular commutators, plus diagonal and skew-symmetry). -/
theorem lie_ptGen_eq (i j : Fin 13) : ⁅ptGen i, ptGen j⁆ = ptGenBracket i j := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact lie_ptGen_of_lt h
  · have hij : i = j := Fin.ext h; subst hij; simp
  · rw [← lie_skew (ptGen i) (ptGen j), lie_ptGen_of_lt h, ptGenBracket_skew i j]

/-- Image of `lie_ptGen_eq` in `PointVectorField`. -/
theorem lie_ptGen_pointVF (i j : Fin 13) :
    ⁅(ptGen i : PointVectorField), (ptGen j : PointVectorField)⁆ =
      (ptGenBracket i j : PointVectorField) := by
  rw [← AffinePointVF.toPointVectorField_bracket, lie_ptGen_eq]

private theorem lie_lt {i j : Fin 13} (h : i.val < j.val) :
    ⁅ptGen i, ptGen j⁆ = (let t := ptGenTerm i.val j.val;
      (t.1.1 : ℝ) • ptGen t.1.2 + (t.2.1 : ℝ) • ptGen t.2.2) := by
  rw [lie_ptGen_eq, ptGenBracket]; split_ifs; rfl

private theorem l1 (i j k : Fin 13) (c : ℤ) {v : AffinePointVF}
    (h : i.val < j.val := by decide)
    (ht : ptGenTerm i.val j.val = ((c, k), (0, 0)) := by rfl)
    (hv : (c : ℝ) • ptGen k = v := by simp) : ⁅ptGen i, ptGen j⁆ = v := by
  rw [lie_lt h]; dsimp only; rw [ht]; simp [hv]

/-! #### Individual Named Lie Bracket Relations -/

/-- `[X_1, X_4] = -X_2`. -/
theorem lie_ptGen_1_4 : ⁅ptGen 0, ptGen 3⁆ = -ptGen 1 := l1 0 3 1 (-1)
/-- `[X_1, X_5] = -X_3`. -/
theorem lie_ptGen_1_5 : ⁅ptGen 0, ptGen 4⁆ = -ptGen 2 := l1 0 4 2 (-1)
/-- `[X_1, X_6] = X_{10}`. -/
theorem lie_ptGen_1_6 : ⁅ptGen 0, ptGen 5⁆ = ptGen 9 := l1 0 5 9 1
/-- `[X_1, X_{11}] = -2 X_6`. -/
theorem lie_ptGen_1_11 : ⁅ptGen 0, ptGen 10⁆ = -(2 : ℝ) • ptGen 5 := l1 0 10 5 (-2)
/-- `[X_1, X_{12}] = -X_1`. -/
theorem lie_ptGen_1_12 : ⁅ptGen 0, ptGen 11⁆ = -ptGen 0 := l1 0 11 0 (-1)
/-- `[X_2, X_4] = X_1`. -/
theorem lie_ptGen_2_4 : ⁅ptGen 1, ptGen 3⁆ = ptGen 0 := l1 1 3 0 1
/-- `[X_2, X_7] = -X_3`. -/
theorem lie_ptGen_2_7 : ⁅ptGen 1, ptGen 6⁆ = -ptGen 2 := l1 1 6 2 (-1)
/-- `[X_2, X_8] = X_{10}`. -/
theorem lie_ptGen_2_8 : ⁅ptGen 1, ptGen 7⁆ = ptGen 9 := l1 1 7 9 1
/-- `[X_2, X_{11}] = -2 X_8`. -/
theorem lie_ptGen_2_11 : ⁅ptGen 1, ptGen 10⁆ = -(2 : ℝ) • ptGen 7 := l1 1 10 7 (-2)
/-- `[X_2, X_{12}] = -X_2`. -/
theorem lie_ptGen_2_12 : ⁅ptGen 1, ptGen 11⁆ = -ptGen 1 := l1 1 11 1 (-1)
/-- `[X_3, X_5] = X_1`. -/
theorem lie_ptGen_3_5 : ⁅ptGen 2, ptGen 4⁆ = ptGen 0 := l1 2 4 0 1
/-- `[X_3, X_7] = X_2`. -/
theorem lie_ptGen_3_7 : ⁅ptGen 2, ptGen 6⁆ = ptGen 1 := l1 2 6 1 1
/-- `[X_3, X_9] = X_{10}`. -/
theorem lie_ptGen_3_9 : ⁅ptGen 2, ptGen 8⁆ = ptGen 9 := l1 2 8 9 1
/-- `[X_3, X_{11}] = -2 X_9`. -/
theorem lie_ptGen_3_11 : ⁅ptGen 2, ptGen 10⁆ = -(2 : ℝ) • ptGen 8 := l1 2 10 8 (-2)
/-- `[X_3, X_{12}] = -X_3`. -/
theorem lie_ptGen_3_12 : ⁅ptGen 2, ptGen 11⁆ = -ptGen 2 := l1 2 11 2 (-1)
/-- `[X_4, X_5] = X_7`. -/
theorem lie_ptGen_4_5 : ⁅ptGen 3, ptGen 4⁆ = ptGen 6 := l1 3 4 6 1
/-- `[X_4, X_6] = X_8`. -/
theorem lie_ptGen_4_6 : ⁅ptGen 3, ptGen 5⁆ = ptGen 7 := l1 3 5 7 1
/-- `[X_4, X_7] = -X_5`. -/
theorem lie_ptGen_4_7 : ⁅ptGen 3, ptGen 6⁆ = -ptGen 4 := l1 3 6 4 (-1)
/-- `[X_4, X_8] = -X_6`. -/
theorem lie_ptGen_4_8 : ⁅ptGen 3, ptGen 7⁆ = -ptGen 5 := l1 3 7 5 (-1)
/-- `[X_5, X_6] = X_9`. -/
theorem lie_ptGen_5_6 : ⁅ptGen 4, ptGen 5⁆ = ptGen 8 := l1 4 5 8 1
/-- `[X_5, X_7] = X_4`. -/
theorem lie_ptGen_5_7 : ⁅ptGen 4, ptGen 6⁆ = ptGen 3 := l1 4 6 3 1
/-- `[X_5, X_9] = -X_6`. -/
theorem lie_ptGen_5_9 : ⁅ptGen 4, ptGen 8⁆ = -ptGen 5 := l1 4 8 5 (-1)
/-- `[X_6, X_{12}] = X_6`. -/
theorem lie_ptGen_6_12 : ⁅ptGen 5, ptGen 11⁆ = ptGen 5 := l1 5 11 5 1
/-- `[X_6, X_{13}] = 2 X_1`. -/
theorem lie_ptGen_6_13 : ⁅ptGen 5, ptGen 12⁆ = (2 : ℝ) • ptGen 0 := l1 5 12 0 2
/-- `[X_7, X_8] = X_9`. -/
theorem lie_ptGen_7_8 : ⁅ptGen 6, ptGen 7⁆ = ptGen 8 := l1 6 7 8 1
/-- `[X_7, X_9] = -X_8`. -/
theorem lie_ptGen_7_9 : ⁅ptGen 6, ptGen 8⁆ = -ptGen 7 := l1 6 8 7 (-1)
/-- `[X_8, X_{12}] = X_8`. -/
theorem lie_ptGen_8_12 : ⁅ptGen 7, ptGen 11⁆ = ptGen 7 := l1 7 11 7 1
/-- `[X_8, X_{13}] = 2 X_2`. -/
theorem lie_ptGen_8_13 : ⁅ptGen 7, ptGen 12⁆ = (2 : ℝ) • ptGen 1 := l1 7 12 1 2
/-- `[X_9, X_{12}] = X_9`. -/
theorem lie_ptGen_9_12 : ⁅ptGen 8, ptGen 11⁆ = ptGen 8 := l1 8 11 8 1
/-- `[X_9, X_{13}] = 2 X_3`. -/
theorem lie_ptGen_9_13 : ⁅ptGen 8, ptGen 12⁆ = (2 : ℝ) • ptGen 2 := l1 8 12 2 2
/-- `[X_{11}, X_{12}] = 2 X_{11}`. -/
theorem lie_ptGen_11_12 : ⁅ptGen 10, ptGen 11⁆ = (2 : ℝ) • ptGen 10 := l1 10 11 10 2
/-- `[X_{11}, X_{13}] = 4 X_{12} - 6 X_{10}`. -/
theorem lie_ptGen_11_13 : ⁅ptGen 10, ptGen 12⁆ = (4 : ℝ) • ptGen 11 - (6 : ℝ) • ptGen 9 := by
  rw [lie_lt (by decide)]; dsimp [ptGenTerm]; simp [sub_eq_add_neg, neg_smul]
/-- `[X_{12}, X_{13}] = 2 X_{13}`. -/
theorem lie_ptGen_12_13 : ⁅ptGen 11, ptGen 12⁆ = (2 : ℝ) • ptGen 12 := l1 11 12 12 2

/-! ### Linear Independence and Closed Lie Subalgebras -/

/-- The 13 point symmetry generators `X_1, ..., X_{13}` are linearly independent over `ℝ`. -/
theorem linearIndependent_ptGen : LinearIndependent ℝ ptGen := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hξ : ∀ (i : Fin 4) (x : Fin 4 → ℝ), ∑ k : Fin 13, c k * ptGenEvalξ k i x = 0 := by
    intro i x
    have := congrArg (fun V : AffinePointVF ↦ MvPolynomial.eval x (V.ξ i)) hc
    simpa [eval_ptGen_ξ, smul_eq_mul] using this
  have hf : ∀ x : Fin 4 → ℝ, ∑ k : Fin 13, c k * ptGenEvalf k x = 0 := by
    intro x
    have := congrArg (fun V : AffinePointVF ↦ MvPolynomial.eval x V.f) hc
    simpa [eval_ptGen_f, smul_eq_mul] using this
  have sum_fin13 : ∀ (g : Fin 13 → ℝ), ∑ k : Fin 13, g k =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 := fun g ↦ by
    have hs : (∑ k : Fin 13, g k) = g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 +
        (g 7 + (g 8 + (g 9 + (g 10 + (g 11 + (g 12 + 0)))))))))))) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; rfl
    rw [hs]; ring
  have sum_f : ∀ x : Fin 4 → ℝ,
      c 0 * (-x 1) + c 1 * (-x 2) + c 2 * (-x 3) + c 9 * 1 +
        c 12 * (-(6 * x 0 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) = 0 := fun x ↦ by
    have hx := hf x
    rw [sum_fin13] at hx
    simp [ptGenEvalf] at hx
    linarith
  have sum_ξ0 : ∀ x : Fin 4 → ℝ,
      c 10 * 1 + c 11 * (2 * x 0) + c 12 * (4 * x 0 ^ 2) = 0 := fun x ↦ by
    have hx := hξ 0 x
    rw [sum_fin13] at hx
    simp [ptGenEvalξ] at hx
    linarith
  have sum_ξ1 : ∀ x : Fin 4 → ℝ,
      c 0 * (2 * x 0) + c 3 * x 2 + c 4 * x 3 + c 5 * 1 + c 11 * x 1 +
        c 12 * (4 * x 0 * x 1) = 0 := fun x ↦ by
    have hx := hξ 1 x
    rw [sum_fin13] at hx
    simp [ptGenEvalξ] at hx
    linarith
  have sum_ξ2 : ∀ x : Fin 4 → ℝ,
      c 1 * (2 * x 0) + c 3 * (-x 1) + c 6 * x 3 + c 7 * 1 + c 11 * x 2 +
        c 12 * (4 * x 0 * x 2) = 0 := fun x ↦ by
    have hx := hξ 2 x
    rw [sum_fin13] at hx
    simp [ptGenEvalξ] at hx
    linarith
  have sum_ξ3 : ∀ x : Fin 4 → ℝ,
      c 2 * (2 * x 0) + c 4 * (-x 1) + c 6 * (-x 2) + c 8 * 1 + c 11 * x 3 +
        c 12 * (4 * x 0 * x 3) = 0 := fun x ↦ by
    have hx := hξ 3 x
    rw [sum_fin13] at hx
    simp [ptGenEvalξ] at hx
    linarith
  have hc9 : c 9 = 0 := by
    have h := sum_f ![0, 0, 0, 0]; norm_num at h; exact h
  have hc10 : c 10 = 0 := by
    have h := sum_ξ0 ![0, 0, 0, 0]; norm_num at h; exact h
  have hc12 : c 12 = 0 := by
    have h1 := sum_ξ0 ![1, 0, 0, 0]; have h2 := sum_ξ0 ![-1, 0, 0, 0]
    norm_num [hc10] at h1 h2; linarith
  have hc11 : c 11 = 0 := by
    have h1 := sum_ξ0 ![1, 0, 0, 0]; norm_num [hc10, hc12] at h1; exact h1
  have hc0 : c 0 = 0 := by
    have h := sum_f ![0, 1, 0, 0]; norm_num [hc9, hc12] at h; exact h
  have hc1 : c 1 = 0 := by
    have h := sum_f ![0, 0, 1, 0]; norm_num [hc9, hc12] at h; exact h
  have hc2 : c 2 = 0 := by
    have h := sum_f ![0, 0, 0, 1]; norm_num [hc9, hc12] at h; exact h
  have hc5 : c 5 = 0 := by
    have h := sum_ξ1 ![0, 0, 0, 0]; norm_num at h; exact h
  have hc3 : c 3 = 0 := by
    have h := sum_ξ1 ![0, 0, 1, 0]; norm_num [hc5] at h; exact h
  have hc4 : c 4 = 0 := by
    have h := sum_ξ1 ![0, 0, 0, 1]; norm_num [hc5] at h; exact h
  have hc7 : c 7 = 0 := by
    have h := sum_ξ2 ![0, 0, 0, 0]; norm_num at h; exact h
  have hc6 : c 6 = 0 := by
    have h := sum_ξ2 ![0, 0, 0, 1]; norm_num [hc7] at h; exact h
  have hc8 : c 8 = 0 := by
    have h := sum_ξ3 ![0, 0, 0, 0]; norm_num at h; exact h
  intro k
  fin_cases k <;> assumption

/-- Linear independence of the 13 generators inside `PointVectorField`. -/
theorem linearIndependent_ptGen_pointVF :
    LinearIndependent ℝ (fun k : Fin 13 ↦ (ptGen k : PointVectorField)) := by
  change LinearIndependent ℝ (AffinePointVF.toLieHom.toLinearMap ∘ ptGen)
  exact linearIndependent_ptGen.map' AffinePointVF.toLieHom.toLinearMap
    (LinearMap.ker_eq_bot.mpr AffinePointVF.toLieHom_injective)

/-- Build a closed `LieSubalgebra ℝ L` from a generator family closed under pairwise brackets. -/
@[expose]
def mkSubalgebraFromSpan {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {ι : Type*} (b : ι → L)
    (hclosed : ∀ i j, ⁅b i, b j⁆ ∈ Submodule.span ℝ (Set.range b)) :
    LieSubalgebra ℝ L where
  toSubmodule := Submodule.span ℝ (Set.range b)
  lie_mem' {x y} hx hy := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, rfl⟩; exact hclosed i j
      · simp
      · intro a b _ _ ha hb; simpa [lie_add] using Submodule.add_mem _ ha hb
      · intro c a _ ha; simpa [lie_smul] using Submodule.smul_mem _ c ha
    · simp
    · intro a b _ _ ha hb; simpa [add_lie] using Submodule.add_mem _ ha hb
    · intro c a _ ha; simpa [smul_lie] using Submodule.smul_mem _ c ha

/-- The 13-dimensional Lie subalgebra of `AffinePointVF` spanned by `X_1, ..., X_{13}`. -/
@[expose]
def ptLieAlgebra : LieSubalgebra ℝ AffinePointVF :=
  mkSubalgebraFromSpan ptGen fun i j ↦ by
    rw [lie_ptGen_eq, ptGenBracket_def]; split_ifs
    · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    · exact Submodule.neg_mem _ <| Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    · exact Submodule.zero_mem _

/-- Every generator `ptGen k` lies in `ptLieAlgebra`. -/
theorem ptGen_mem_ptLieAlgebra (k : Fin 13) : ptGen k ∈ ptLieAlgebra :=
  Submodule.subset_span ⟨k, rfl⟩

/-- The dimension of `ptLieAlgebra` over `ℝ` is `13`. -/
theorem finrank_ptLieAlgebra : Module.finrank ℝ ptLieAlgebra = 13 := by
  change Module.finrank ℝ (Submodule.span ℝ (Set.range ptGen)) = 13
  rw [finrank_span_eq_card linearIndependent_ptGen, Fintype.card_fin]

/-- Indexing of the 10-dimensional subalgebra `{X_1, ..., X_{10}}` inside `Fin 13`. -/
@[expose]
def sub10Idx (k : Fin 10) : Fin 13 := ⟨k.val, by omega⟩

private theorem ptGenTerm_sub10 :
    ∀ a b : Fin 10, let t := ptGenTerm (sub10Idx a).val (sub10Idx b).val
      (t.1.1 = 0 ∨ t.1.2.val < 10) ∧ (t.2.1 = 0 ∨ t.2.2.val < 10) := by decide

/-- Bracket terms of generators in `{X_1, ..., X_{10}}` stay inside their span. -/
theorem ptGenTerm_sub10_mem {a b : Fin 10} :
    (let t := ptGenTerm (sub10Idx a).val (sub10Idx b).val
     (t.1.1 : ℝ) • ptGen t.1.2 + (t.2.1 : ℝ) • ptGen t.2.2) ∈
      Submodule.span ℝ (Set.range (fun k : Fin 10 ↦ ptGen (sub10Idx k))) := by
  have h := ptGenTerm_sub10 a b
  have mem_term : ∀ (c : ℤ) (idx : Fin 13), c = 0 ∨ idx.val < 10 → (c : ℝ) • ptGen idx ∈
      Submodule.span ℝ (Set.range (fun k : Fin 10 ↦ ptGen (sub10Idx k))) := by
    rintro c idx (rfl | hlt); · simp
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨idx.val, hlt⟩, rfl⟩)
  exact Submodule.add_mem _ (mem_term _ _ h.1) (mem_term _ _ h.2)

/-- The 10-dimensional Lie subalgebra spanned by `X_1, ..., X_{10}`. -/
@[expose]
def ptSubalgebra10 : LieSubalgebra ℝ AffinePointVF :=
  mkSubalgebraFromSpan (fun k : Fin 10 ↦ ptGen (sub10Idx k)) fun i j ↦ by
    rw [lie_ptGen_eq, ptGenBracket_def]; split_ifs
    · exact ptGenTerm_sub10_mem
    · exact Submodule.neg_mem _ ptGenTerm_sub10_mem
    · exact Submodule.zero_mem _

/-- Every pair `(i, j)` in `ptSubalgebra10` satisfies the restricted 10-dimensional commutator
table. -/
theorem lie_sub10_eq (i j : Fin 10) :
    ⁅ptGen (sub10Idx i), ptGen (sub10Idx j)⁆ = ptGenBracket (sub10Idx i) (sub10Idx j) :=
  lie_ptGen_eq (sub10Idx i) (sub10Idx j)

/-- Inclusion of `ptSubalgebra10` inside `ptLieAlgebra`. -/
theorem ptSubalgebra10_le : ptSubalgebra10 ≤ ptLieAlgebra := by
  change Submodule.span ℝ _ ≤ Submodule.span ℝ _
  refine Submodule.span_le.mpr ?_; rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨sub10Idx k, rfl⟩

/-- The dimension of `ptSubalgebra10` over `ℝ` is `10`. -/
theorem finrank_ptSubalgebra10 : Module.finrank ℝ ptSubalgebra10 = 10 := by
  have hli : LinearIndependent ℝ (fun k : Fin 10 ↦ ptGen (sub10Idx k)) :=
    linearIndependent_ptGen.comp sub10Idx fun a b h ↦ Fin.ext (Fin.mk.inj h)
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (fun k : Fin 10 ↦ ptGen (sub10Idx k)))) = 10
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- Indexing of the 7-dimensional subalgebra `{X_4, X_5, X_6, X_7, X_8, X_9, X_{11}}`. -/
@[expose]
def sub7Idx (k : Fin 7) : Fin 13 :=
  match k with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 8 | 6 => 10

private theorem sub7Idx_injective : Function.Injective sub7Idx := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [sub7Idx]

private theorem ptGenTerm_sub7 :
    ∀ a b : Fin 7, let t := ptGenTerm (sub7Idx a).val (sub7Idx b).val
      (t.1.1 = 0 ∨ ∃ k : Fin 7, sub7Idx k = t.1.2) ∧
      (t.2.1 = 0 ∨ ∃ k : Fin 7, sub7Idx k = t.2.2) := by decide

/-- Bracket terms of generators in `{X_4..X_9, X_{11}}` remain inside their span. -/
theorem ptGenTerm_sub7_mem {a b : Fin 7} :
    (let t := ptGenTerm (sub7Idx a).val (sub7Idx b).val
     (t.1.1 : ℝ) • ptGen t.1.2 + (t.2.1 : ℝ) • ptGen t.2.2) ∈
      Submodule.span ℝ (Set.range (fun k : Fin 7 ↦ ptGen (sub7Idx k))) := by
  have h := ptGenTerm_sub7 a b
  have mem_term : ∀ (c : ℤ) (idx : Fin 13), c = 0 ∨ (∃ k : Fin 7, sub7Idx k = idx) →
      (c : ℝ) • ptGen idx ∈
        Submodule.span ℝ (Set.range (fun k : Fin 7 ↦ ptGen (sub7Idx k))) := by
    rintro c idx (rfl | ⟨k, rfl⟩); · simp
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact Submodule.add_mem _ (mem_term _ _ h.1) (mem_term _ _ h.2)

/-- The 7-dimensional Lie subalgebra spanned by `{X_4, X_5, X_6, X_7, X_8, X_9, X_{11}}`. -/
@[expose]
def ptSubalgebra7 : LieSubalgebra ℝ AffinePointVF :=
  mkSubalgebraFromSpan (fun k : Fin 7 ↦ ptGen (sub7Idx k)) fun i j ↦ by
    rw [lie_ptGen_eq, ptGenBracket_def]; split_ifs
    · exact ptGenTerm_sub7_mem
    · exact Submodule.neg_mem _ ptGenTerm_sub7_mem
    · exact Submodule.zero_mem _

/-- Inclusion of `ptSubalgebra7` inside `ptLieAlgebra`. -/
theorem ptSubalgebra7_le : ptSubalgebra7 ≤ ptLieAlgebra := by
  change Submodule.span ℝ _ ≤ Submodule.span ℝ _
  refine Submodule.span_le.mpr ?_; rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨sub7Idx k, rfl⟩

/-- The dimension of `ptSubalgebra7` over `ℝ` is `7`. -/
theorem finrank_ptSubalgebra7 : Module.finrank ℝ ptSubalgebra7 = 7 := by
  have hli : LinearIndependent ℝ (fun k : Fin 7 ↦ ptGen (sub7Idx k)) :=
    linearIndependent_ptGen.comp sub7Idx sub7Idx_injective
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (fun k : Fin 7 ↦ ptGen (sub7Idx k)))) = 7
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- Embedded 13-dimensional Lie subalgebra in `PointVectorField`. -/
def ptLieAlgebraVF : LieSubalgebra ℝ PointVectorField := ptLieAlgebra.map AffinePointVF.toLieHom

/-- Embedded 10-dimensional Lie subalgebra in `PointVectorField`. -/
def ptSubalgebra10VF : LieSubalgebra ℝ PointVectorField :=
  ptSubalgebra10.map AffinePointVF.toLieHom

/-- Embedded 7-dimensional Lie subalgebra in `PointVectorField`. -/
def ptSubalgebra7VF : LieSubalgebra ℝ PointVectorField := ptSubalgebra7.map AffinePointVF.toLieHom

private theorem finrank_map_toLieHom (S : LieSubalgebra ℝ AffinePointVF) :
    Module.finrank ℝ (S.map AffinePointVF.toLieHom) = Module.finrank ℝ S := by
  change Module.finrank ℝ ((S : Submodule ℝ AffinePointVF).map
    AffinePointVF.toLieHom.toLinearMap) = Module.finrank ℝ (S : Submodule ℝ AffinePointVF)
  exact (Submodule.equivMapOfInjective AffinePointVF.toLieHom.toLinearMap
    AffinePointVF.toLieHom_injective S.toSubmodule).finrank_eq.symm

/-- The embedded subalgebra `ptLieAlgebraVF` has dimension `13`. -/
theorem finrank_ptLieAlgebraVF : Module.finrank ℝ ptLieAlgebraVF = 13 := by
  rw [ptLieAlgebraVF, finrank_map_toLieHom, finrank_ptLieAlgebra]

/-- The embedded subalgebra `ptSubalgebra10VF` has dimension `10`. -/
theorem finrank_ptSubalgebra10VF : Module.finrank ℝ ptSubalgebra10VF = 10 := by
  rw [ptSubalgebra10VF, finrank_map_toLieHom, finrank_ptSubalgebra10]

/-- The embedded subalgebra `ptSubalgebra7VF` has dimension `7`. -/
theorem finrank_ptSubalgebra7VF : Module.finrank ℝ ptSubalgebra7VF = 7 := by
  rw [ptSubalgebra7VF, finrank_map_toLieHom, finrank_ptSubalgebra7]

end

end Papers.arxiv_1712_02117
