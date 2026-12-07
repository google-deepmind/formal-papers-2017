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

public import Papers.arxiv_1712_02117.JetCalculus
public import Papers.arxiv_1712_02117.PointSymmetryAlgebra

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Recursion Operators, Jet Action, and Low-Order Hierarchy Relations

This module formalizes a computable normal-form evaluation engine (`WTerm`, `WForm`, `evalWForm`)
for `spatialOp`, defines the nine recursion operators `recOp : Fin 9 → spatialOp` and the
subalgebra `recOpSubalgebra` they generate, proves that `recOp` and `recOpSubalgebra` commute with
`heatOp` and preserve heat solutions, formalizes the jet-space recursion operator action
`opApplyJet : spatialOp →ₐ[ℝ] Module.End ℝ JetPoly` and its equivalence with `IsInvariantJetPoly`,
computes all pairwise commutators `[recOp i, recOp j]` alongside the evolutionary correspondence
with `ptGen`, and verifies the three first-order and two second-order operator dependencies, in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `WTerm`, `WForm`, `wformAdd`, `wformSmul`, `wformSub`, `wformMul`, `wformPow`, `wformComm`,
  `wformHeatComm`, `evalWForm`, `evalWFormDiv`: computable PBW normal form for spatial Weyl
  operators with homomorphism lemmas.
- `recOp`, `wformRec`, `heatCommutator_recOp`, `recOpSubalgebra`: the nine recursion operators and
  heat-commutation / solution-preservation on `recOpSubalgebra`.
- `opApplyJet`, `opApplyJet_mul`, `opApplyJet_one_char`, `invarianceDefect_opApplyJet`,
  `IsRecursionOp`, `isInvariantJetPoly_opApplyJet_of_comm`, `isInvariantJetPoly_opApplyJet_iff`:
  action of `spatialOp` on `JetPoly` and equivalence of invariance preservation with `opToJetChar`.
- `recOpBracket`, `comm_recOp_eq`, `affineVFEvolChar`, `ptSub10EvolOp`,
  `affineVFEvolChar_ptGen_sub10`, `affineVFEvolChar_bracket_sub10`, `recOp_three_eq`,
  `recOp_four_eq`, `recOp_six_eq`, `recOp_two_mul_three_eq`, `recOp_five_mul_six_eq`: commutator
  table, evolutionary characteristic bridge to `ptGen`, and first- and second-order dependencies.

## Source correspondence

- `main.tex`, Section 1 (`Definition 1.1`, `Proposition 1.1`, lines
  157–166), Section 2.1 (10-generator commutator table and recursion operators, lines 292–339),
  and Section 2.2 (first- and second-order dependencies, lines 355–369).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1712_02117

/-! ### 1. Computable Normal-Form Engine on `spatialOp` -/

/-- Normal-form Weyl monomial exponent multi-index `(a0, a1, a2, a3, b0, b1, b2)` representing
$t^{a_0} x^{a_1} y^{a_2} z^{a_3} \partial_x^{b_0} \partial_y^{b_1} \partial_z^{b_2}$. -/
@[ext]
structure WTerm where
  /-- Exponents of `t, x, y, z` and `∂_x, ∂_y, ∂_z`. -/
  (a0 a1 a2 a3 b0 b1 b2 : ℕ)

/-- Exposed decidable equality on `WTerm` for kernel `decide` reduction across modules. -/
@[expose]
def decEqWTerm (u v : WTerm) : Decidable (u = v) :=
  match u, v with
  | ⟨a0, a1, a2, a3, b0, b1, b2⟩, ⟨a0', a1', a2', a3', b0', b1', b2'⟩ =>
    if h0 : a0 = a0' then if h1 : a1 = a1' then if h2 : a2 = a2' then
    if h3 : a3 = a3' then if h4 : b0 = b0' then if h5 : b1 = b1' then
    if h6 : b2 = b2' then
      isTrue (by subst h0 h1 h2 h3 h4 h5 h6; rfl)
    else isFalse (fun h => WTerm.noConfusion h fun _ _ _ _ _ _ h' => h6 h')
    else isFalse (fun h => WTerm.noConfusion h fun _ _ _ _ _ h' _ => h5 h')
    else isFalse (fun h => WTerm.noConfusion h fun _ _ _ _ h' _ _ => h4 h')
    else isFalse (fun h => WTerm.noConfusion h fun _ _ _ h' _ _ _ => h3 h')
    else isFalse (fun h => WTerm.noConfusion h fun _ _ h' _ _ _ _ => h2 h')
    else isFalse (fun h => WTerm.noConfusion h fun _ h' _ _ _ _ _ => h1 h')
    else isFalse (fun h => WTerm.noConfusion h fun h' _ _ _ _ _ _ => h0 h')

instance : DecidableEq WTerm := decEqWTerm

/-- Sorted list of `(WTerm, ℤ)` pairs representing an integer-coefficient spatial Weyl operator. -/
abbrev WForm : Type := List (WTerm × ℤ)

/-- Strict lexicographical ordering on `WTerm` for canonical normal forms. -/
@[expose]
def wTermLt (u v : WTerm) : Bool :=
  u.a0 < v.a0 || (u.a0 == v.a0 && (u.a1 < v.a1 || (u.a1 == v.a1 &&
    (u.a2 < v.a2 || (u.a2 == v.a2 && (u.a3 < v.a3 || (u.a3 == v.a3 &&
      (u.b0 < v.b0 || (u.b0 == v.b0 && (u.b1 < v.b1 || (u.b1 == v.b1 && u.b2 < v.b2)))))))))))

/-- Insert a scalar multiple `(t, c)` into a canonical `WForm`. -/
@[expose]
def wformInsert (t : WTerm) (c : ℤ) (f : WForm) : WForm :=
  if c = 0 then f
  else match f with
  | [] => [(t, c)]
  | (t', c') :: rest =>
    if t = t' then if c + c' = 0 then rest else (t, c + c') :: rest
    else if wTermLt t t' then (t, c) :: (t', c') :: rest
    else (t', c') :: wformInsert t c rest

/-- The unit `1` in `WForm`. -/
@[expose]
def wformOne : WForm := [(⟨0, 0, 0, 0, 0, 0, 0⟩, 1)]

/-- Addition of two `WForm` operators. -/
@[expose]
def wformAdd (f g : WForm) : WForm := g.foldr (fun tc acc ↦ wformInsert tc.1 tc.2 acc) f

/-- Integer scalar multiplication on `WForm`. -/
@[expose]
def wformSmul (k : ℤ) (f : WForm) : WForm :=
  f.foldr (fun tc acc ↦ wformInsert tc.1 (k * tc.2) acc) []

/-- Subtraction of two `WForm` operators. -/
@[expose]
def wformSub (f g : WForm) : WForm := wformAdd f (wformSmul (-1) g)

/-- Increment the exponent of coordinate `x_i` (`0 = t, 1 = x, 2 = y, 3 = z`). -/
@[expose]
def wXBump : Fin 4 → WTerm → WTerm
  | 0, t => { t with a0 := t.a0 + 1 } | 1, t => { t with a1 := t.a1 + 1 }
  | 2, t => { t with a2 := t.a2 + 1 } | 3, t => { t with a3 := t.a3 + 1 }

/-- Increment the exponent of spatial derivative `∂_{s+1}`. -/
@[expose]
def wDBump : Fin 3 → WTerm → WTerm
  | 0, t => { t with b0 := t.b0 + 1 } | 1, t => { t with b1 := t.b1 + 1 }
  | 2, t => { t with b2 := t.b2 + 1 }

/-- Read the exponent of spatial coordinate `x_{s+1}` (`0 = x, 1 = y, 2 = z`). -/
@[expose]
def wXGet : Fin 3 → WTerm → ℕ
  | 0, t => t.a1 | 1, t => t.a2 | 2, t => t.a3

/-- Decrement the exponent of spatial coordinate `x_{s+1}` by one. -/
@[expose]
def wXDec : Fin 3 → WTerm → WTerm
  | 0, t => { t with a1 := t.a1 - 1 } | 1, t => { t with a2 := t.a2 - 1 }
  | 2, t => { t with a3 := t.a3 - 1 }

/-- Left multiplication by coordinate `x_i` on `WForm`. -/
@[expose]
def wformMulX (i : Fin 4) (f : WForm) : WForm :=
  f.foldr (fun tc acc ↦ wformInsert (wXBump i tc.1) tc.2 acc) []

/-- Left multiplication by spatial derivative `∂_{s+1}` on `WForm`. -/
@[expose]
def wformMulD (s : Fin 3) (f : WForm) : WForm :=
  f.foldr (fun tc acc ↦
    wformInsert (wXDec s tc.1) ((wXGet s tc.1 : ℤ) * tc.2)
      (wformInsert (wDBump s tc.1) tc.2 acc)) []

/-- Left multiplication by a single scaled normal-form monomial `c * t` on `WForm`. -/
@[expose]
def wformMulTerm (t : WTerm) (c : ℤ) (g : WForm) : WForm :=
  wformSmul c ((wformMulX 0)^[t.a0] ((wformMulX 1)^[t.a1] ((wformMulX 2)^[t.a2]
    ((wformMulX 3)^[t.a3] ((wformMulD 0)^[t.b0] ((wformMulD 1)^[t.b1]
      ((wformMulD 2)^[t.b2] g)))))))

/-- Multiplication of two `WForm` operators. -/
@[expose]
def wformMul (f g : WForm) : WForm :=
  f.foldr (fun tc acc ↦ wformAdd (wformMulTerm tc.1 tc.2 g) acc) []

/-- Nonnegative integer power of a `WForm` operator. -/
@[expose]
def wformPow (f : WForm) : ℕ → WForm
  | 0 => wformOne | n + 1 => wformMul f (wformPow f n)

/-- Ring commutator `[f, g] = f * g - g * f` on `WForm`. -/
@[expose]
def wformComm (f g : WForm) : WForm := wformSub (wformMul f g) (wformMul g f)

/-- Contribution of a single scaled monomial `(t, c)` to `[heatOp, ·]` in `WForm`. -/
@[expose]
def wformHeatCommTerm (t : WTerm) (c : ℤ) (acc : WForm) : WForm :=
  let a1 := wformInsert { t with a0 := t.a0 - 1 } (t.a0 * c) acc
  let a2 := wformInsert { t with a1 := t.a1 - 2 } (-((t.a1 * (t.a1 - 1) : ℕ) : ℤ) * c) a1
  let a3 := wformInsert { t with a1 := t.a1 - 1, b0 := t.b0 + 1 } (-2 * t.a1 * c) a2
  let a4 := wformInsert { t with a2 := t.a2 - 2 } (-((t.a2 * (t.a2 - 1) : ℕ) : ℤ) * c) a3
  let a5 := wformInsert { t with a2 := t.a2 - 1, b1 := t.b1 + 1 } (-2 * t.a2 * c) a4
  let a6 := wformInsert { t with a3 := t.a3 - 2 } (-((t.a3 * (t.a3 - 1) : ℕ) : ℤ) * c) a5
  wformInsert { t with a3 := t.a3 - 1, b2 := t.b2 + 1 } (-2 * t.a3 * c) a6

/-- Computable commutator `[heatOp, f]` in `WForm`. -/
@[expose]
def wformHeatComm (f : WForm) : WForm :=
  f.foldr (fun tc acc ↦ wformHeatCommTerm tc.1 tc.2 acc) []

/-- Evaluate a normal-form Weyl monomial `WTerm` in `spatialOp`. -/
@[expose]
noncomputable def evalWTerm (t : WTerm) : spatialOp :=
  spatialXOp 0 ^ t.a0 * spatialXOp 1 ^ t.a1 * spatialXOp 2 ^ t.a2 * spatialXOp 3 ^ t.a3 *
    spatialDOp 0 ^ t.b0 * spatialDOp 1 ^ t.b1 * spatialDOp 2 ^ t.b2

/-- Evaluate a `WForm` normal-form operator in `spatialOp`. -/
@[expose]
noncomputable def evalWForm (f : WForm) : spatialOp :=
  f.foldr (fun tc acc ↦ (tc.2 : ℝ) • evalWTerm tc.1 + acc) 0

/-- Evaluate a `WForm` operator scaled by the reciprocal `(d : ℝ)⁻¹`. -/
@[expose]
noncomputable def evalWFormDiv (d : ℕ) (f : WForm) : spatialOp := (d : ℝ)⁻¹ • evalWForm f

@[simp] theorem evalWForm_nil : evalWForm [] = 0 := by rfl

@[simp] theorem evalWForm_one : evalWForm wformOne = 1 := by simp [wformOne, evalWForm, evalWTerm]

/-- Evaluation of `wformInsert t c f` adds `(c : ℝ) • evalWTerm t` to `evalWForm f`. -/
theorem evalWForm_insert (t : WTerm) (c : ℤ) (f : WForm) :
    evalWForm (wformInsert t c f) = (c : ℝ) • evalWTerm t + evalWForm f := by
  by_cases hc : c = 0
  · subst hc; rw [wformInsert.eq_def]; simp
  · induction f with
    | nil => simp [wformInsert, hc, evalWForm]
    | cons hd tl ih =>
      rcases hd with ⟨t', c'⟩
      simp only [wformInsert, hc, ↓reduceIte]
      split_ifs with heq hsum hlt
      · subst heq
        have h0 : (c : ℝ) • evalWTerm t + (c' : ℝ) • evalWTerm t = 0 := by
          rw [← add_smul, ← Int.cast_add, hsum, Int.cast_zero, zero_smul]
        simp only [evalWForm, List.foldr_cons]; rw [← add_assoc, h0, zero_add]
      · subst heq; simp only [evalWForm, List.foldr_cons, Int.cast_add, add_smul, add_assoc]
      · simp [evalWForm]
      · simp only [evalWForm, List.foldr_cons] at ih ⊢; rw [ih]; abel

@[simp] theorem evalWForm_add (f g : WForm) :
    evalWForm (wformAdd f g) = evalWForm f + evalWForm g := by
  induction g with
  | nil => simp [wformAdd, evalWForm]
  | cons hd tl ih =>
    change evalWForm (wformInsert hd.1 hd.2 (wformAdd f tl)) =
      evalWForm f + ((hd.2 : ℝ) • evalWTerm hd.1 + evalWForm tl)
    rw [evalWForm_insert, ih]; abel

@[simp] theorem evalWForm_smul (k : ℤ) (f : WForm) :
    evalWForm (wformSmul k f) = (k : ℝ) • evalWForm f := by
  induction f with
  | nil => simp [wformSmul, evalWForm]
  | cons hd tl ih =>
    change evalWForm (wformInsert hd.1 (k * hd.2) (wformSmul k tl)) =
      (k : ℝ) • ((hd.2 : ℝ) • evalWTerm hd.1 + evalWForm tl)
    rw [evalWForm_insert, ih, Int.cast_mul, smul_add, mul_smul]

@[simp] theorem evalWForm_sub (f g : WForm) :
    evalWForm (wformSub f g) = evalWForm f - evalWForm g := by simp [wformSub, sub_eq_add_neg]

/-- Cross-multiplication identity for rationally scaled `WForm` operators. -/
theorem evalWFormDiv_eq_of_smul {d₁ d₂ : ℕ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    {f₁ f₂ : WForm} (h : wformSmul d₂ f₁ = wformSmul d₁ f₂) :
    evalWFormDiv d₁ f₁ = evalWFormDiv d₂ f₂ := by
  have hd₁r : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁
  have hd₂r : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂
  have heq : (d₂ : ℝ) • evalWForm f₁ = (d₁ : ℝ) • evalWForm f₂ := by
    have := congrArg evalWForm h; simpa [evalWForm_smul] using this
  have hswap : (d₂ : ℝ)⁻¹ • evalWForm f₂ = (d₁ : ℝ)⁻¹ • evalWForm f₁ := by
    rw [← inv_smul_smul₀ hd₂r ((d₁ : ℝ)⁻¹ • evalWForm f₁),
      smul_comm (d₂ : ℝ) (d₁ : ℝ)⁻¹, heq, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hd₁r, mul_one]
  simp only [evalWFormDiv]
  rw [← inv_smul_smul₀ hd₁r ((d₂ : ℝ)⁻¹ • evalWForm f₂), hswap,
    smul_smul, inv_mul_cancel₀ hd₁r, one_smul]

private theorem spatialXOp_comm (i j : Fin 4) :
    spatialXOp i * spatialXOp j = spatialXOp j * spatialXOp i :=
  spatialToWeyl_injective (by simp [spatialToWeyl_mul, xOp_comm])

private theorem spatialDOp_comm (r s : Fin 3) :
    spatialDOp r * spatialDOp s = spatialDOp s * spatialDOp r :=
  spatialToWeyl_injective (by simp [spatialToWeyl_mul, dOp_comm])

private theorem spatialDOp_mul_spatialXOp_of_ne {s : Fin 3} {i : Fin 4} (h : s.succ ≠ i) :
    spatialDOp s * spatialXOp i = spatialXOp i * spatialDOp s :=
  spatialToWeyl_injective (by simp [spatialToWeyl_mul, dOp_mul_xOp_of_ne h])

private theorem spatialDOp_mul_spatialXOp_self (s : Fin 3) :
    spatialDOp s * spatialXOp s.succ = spatialXOp s.succ * spatialDOp s + 1 :=
  spatialToWeyl_injective (by simp [spatialToWeyl_mul, spatialToWeyl_add,
    spatialToWeyl_one, dOp_mul_xOp_self])

private theorem spatialDOp_mul_spatialXOp_pow_of_ne {s : Fin 3} {i : Fin 4} (h : s.succ ≠ i)
    (k : ℕ) : spatialDOp s * spatialXOp i ^ k = spatialXOp i ^ k * spatialDOp s :=
  (Commute.pow_right (spatialDOp_mul_spatialXOp_of_ne h) k).eq

private theorem spatialDOp_mul_spatialXOp_pow_self (s : Fin 3) (k : ℕ) :
    spatialDOp s * spatialXOp s.succ ^ k =
      spatialXOp s.succ ^ k * spatialDOp s + (k : ℝ) • spatialXOp s.succ ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, spatialDOp_mul_spatialXOp_self,
      mul_add, mul_one, smul_mul_assoc, ← pow_succ]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [← mul_assoc, ← pow_succ]; abel

private theorem evalWTerm_wXBump (i : Fin 4) (t : WTerm) :
    evalWTerm (wXBump i t) = spatialXOp i * evalWTerm t := by
  have hx (a b : Fin 4) (k : ℕ) :
      spatialXOp a * spatialXOp b ^ k = spatialXOp b ^ k * spatialXOp a :=
    (Commute.pow_right (spatialXOp_comm a b) k).eq
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · simp [wXBump, evalWTerm, pow_succ', mul_assoc]
  · simp only [wXBump, evalWTerm, pow_succ', ← mul_assoc]; rw [← hx 1 0 t.a0]
  · simp only [wXBump, evalWTerm, pow_succ', ← mul_assoc]
    rw [mul_assoc (spatialXOp 0 ^ t.a0), ← hx 2 1 t.a1, ← mul_assoc, ← hx 2 0 t.a0]
  · simp only [wXBump, evalWTerm, pow_succ', ← mul_assoc]
    rw [mul_assoc (spatialXOp 0 ^ t.a0 * spatialXOp 1 ^ t.a1), ← hx 3 2 t.a2, ← mul_assoc,
      mul_assoc (spatialXOp 0 ^ t.a0), ← hx 3 1 t.a1, ← mul_assoc, ← hx 3 0 t.a0]

private theorem spatialDOp_mul_evalWTerm (s : Fin 3) (t : WTerm) :
    spatialDOp s * evalWTerm t =
      evalWTerm (wDBump s t) + ((wXGet s t : ℕ) : ℝ) • evalWTerm (wXDec s t) := by
  have hd (a b : Fin 3) (k : ℕ) (R : spatialOp) :
      spatialDOp a * (spatialDOp b ^ k * R) = spatialDOp b ^ k * (spatialDOp a * R) := by
    rw [← mul_assoc, (Commute.pow_right (spatialDOp_comm a b) k).eq, mul_assoc]
  have hx (a : Fin 3) (b : Fin 4) (h : a.succ ≠ b) (k : ℕ) (R : spatialOp) :
      spatialDOp a * (spatialXOp b ^ k * R) = spatialXOp b ^ k * (spatialDOp a * R) := by
    rw [← mul_assoc, spatialDOp_mul_spatialXOp_pow_of_ne h k, mul_assoc]
  rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
  · simp only [wDBump, wXGet, wXDec, evalWTerm, pow_succ', mul_assoc]
    rw [hx 0 0 (by decide), show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
      ← mul_assoc (spatialDOp 0), spatialDOp_mul_spatialXOp_pow_self 0 t.a1]
    simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [hx 0 2 (by decide), hx 0 3 (by decide)]
  · simp only [wDBump, wXGet, wXDec, evalWTerm, pow_succ', mul_assoc]
    rw [hx 1 0 (by decide), hx 1 1 (by decide), show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
      ← mul_assoc (spatialDOp 1), spatialDOp_mul_spatialXOp_pow_self 1 t.a2]
    simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [hx 1 3 (by decide), hd 1 0]
  · simp only [wDBump, wXGet, wXDec, evalWTerm, pow_succ', mul_assoc]
    rw [hx 2 0 (by decide), hx 2 1 (by decide), hx 2 2 (by decide),
      show (3 : Fin 4) = (2 : Fin 3).succ from rfl, ← mul_assoc (spatialDOp 2),
      spatialDOp_mul_spatialXOp_pow_self 2 t.a3]
    simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [hd 2 0, hd 2 1]

@[simp] theorem evalWForm_mulX (i : Fin 4) (f : WForm) :
    evalWForm (wformMulX i f) = spatialXOp i * evalWForm f := by
  induction f with
  | nil => simp [wformMulX, evalWForm]
  | cons hd tl ih =>
    change evalWForm (wformInsert (wXBump i hd.1) hd.2 (wformMulX i tl)) =
      spatialXOp i * ((hd.2 : ℝ) • evalWTerm hd.1 + evalWForm tl)
    rw [evalWForm_insert, ih, evalWTerm_wXBump, mul_add, mul_smul_comm]

@[simp] theorem evalWForm_mulD (s : Fin 3) (f : WForm) :
    evalWForm (wformMulD s f) = spatialDOp s * evalWForm f := by
  induction f with
  | nil => simp [wformMulD, evalWForm]
  | cons hd tl ih =>
    change evalWForm (wformInsert (wXDec s hd.1) ((wXGet s hd.1 : ℤ) * hd.2)
        (wformInsert (wDBump s hd.1) hd.2 (wformMulD s tl))) =
      spatialDOp s * ((hd.2 : ℝ) • evalWTerm hd.1 + evalWForm tl)
    rw [evalWForm_insert, evalWForm_insert, ih, mul_add, mul_smul_comm, spatialDOp_mul_evalWTerm,
      smul_add, Int.cast_mul, Int.cast_natCast, mul_smul, smul_comm ((wXGet s hd.1 : ℕ) : ℝ),
      ← add_assoc, add_comm (((hd.2 : ℝ) • _))]

private theorem evalWForm_iterate_mulX (i : Fin 4) (n : ℕ) (f : WForm) :
    evalWForm ((wformMulX i)^[n] f) = spatialXOp i ^ n * evalWForm f := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', evalWForm_mulX, ih, pow_succ', mul_assoc]

private theorem evalWForm_iterate_mulD (s : Fin 3) (n : ℕ) (f : WForm) :
    evalWForm ((wformMulD s)^[n] f) = spatialDOp s ^ n * evalWForm f := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', evalWForm_mulD, ih, pow_succ', mul_assoc]

@[simp] theorem evalWForm_mul (f g : WForm) :
    evalWForm (wformMul f g) = evalWForm f * evalWForm g := by
  induction f with
  | nil => simp [wformMul, evalWForm]
  | cons hd tl ih =>
    have hm : evalWForm (wformMulTerm hd.1 hd.2 g) = (hd.2 : ℝ) • evalWTerm hd.1 * evalWForm g := by
      simp only [wformMulTerm, evalWForm_smul, evalWForm_iterate_mulX, evalWForm_iterate_mulD,
        smul_mul_assoc, evalWTerm, mul_assoc]
    change evalWForm (wformAdd (wformMulTerm hd.1 hd.2 g) (wformMul tl g)) =
      ((hd.2 : ℝ) • evalWTerm hd.1 + evalWForm tl) * evalWForm g
    rw [evalWForm_add, hm, ih, add_mul]

@[simp] theorem evalWForm_pow (f : WForm) (n : ℕ) : evalWForm (wformPow f n) = evalWForm f ^ n := by
  induction n with
  | zero => simp [wformPow] | succ n ih => rw [wformPow, evalWForm_mul, ih, pow_succ']

@[simp] theorem evalWForm_comm (f g : WForm) :
    evalWForm (wformComm f g) = evalWForm f * evalWForm g - evalWForm g * evalWForm f := by
  simp [wformComm]

/-- The zero operator commutes with `heatOp`. -/
theorem heatCommutator_zero : heatCommutator 0 = 0 :=
  spatialToWeyl_injective (by simp [spatialToWeyl_heatCommutator, spatialToWeyl_zero])

/-- The identity operator commutes with `heatOp`. -/
theorem heatCommutator_one : heatCommutator 1 = 0 :=
  spatialToWeyl_injective (by simp [spatialToWeyl_heatCommutator, spatialToWeyl_one])

/-- Scalar homogeneity of `heatCommutator`. -/
theorem heatCommutator_smul (r : ℝ) (R : spatialOp) :
    heatCommutator (r • R) = r • heatCommutator R :=
  spatialToWeyl_injective (by simp [spatialToWeyl_heatCommutator, smul_sub])

/-- Leibniz rule for `heatCommutator` on products in `spatialOp`. -/
theorem heatCommutator_mul (R₁ R₂ : spatialOp) :
    heatCommutator (R₁ * R₂) = heatCommutator R₁ * R₂ + R₁ * heatCommutator R₂ :=
  spatialToWeyl_injective (by simp [spatialToWeyl_heatCommutator, spatialToWeyl_add,
    spatialToWeyl_mul, mul_sub, sub_mul, mul_assoc, sub_add_sub_cancel])

/-- Scalar operators commute with `heatOp`. -/
theorem heatCommutator_algebraMap (r : ℝ) :
    heatCommutator (algebraMap ℝ spatialOp r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, heatCommutator_smul, heatCommutator_one, smul_zero]

private theorem heatCommutator_spatialDOp (s : Fin 3) : heatCommutator (spatialDOp s) = 0 := by
  apply spatialToWeyl_injective
  rw [spatialToWeyl_heatCommutator, spatialToWeyl_spatialDOp, spatialToWeyl_zero, heatOp_def]
  simp only [sub_mul, mul_sub, add_mul, mul_add]
  rw [dOp_comm 0 s.succ, (Commute.pow_left (dOp_comm 1 s.succ) 2).eq,
    (Commute.pow_left (dOp_comm 2 s.succ) 2).eq, (Commute.pow_left (dOp_comm 3 s.succ) 2).eq,
    sub_self]

private theorem heatCommutator_spatialXOp_zero : heatCommutator (spatialXOp 0) = 1 := by
  apply spatialToWeyl_injective
  rw [spatialToWeyl_heatCommutator, spatialToWeyl_spatialXOp, spatialToWeyl_one, heatOp_def]
  simp only [sub_mul, mul_sub, add_mul, mul_add]
  rw [dOp_mul_xOp_self 0,
    (Commute.pow_left (dOp_mul_xOp_of_ne (by decide : (1 : Fin 4) ≠ 0)) 2).eq,
    (Commute.pow_left (dOp_mul_xOp_of_ne (by decide : (2 : Fin 4) ≠ 0)) 2).eq,
    (Commute.pow_left (dOp_mul_xOp_of_ne (by decide : (3 : Fin 4) ≠ 0)) 2).eq]; abel

private theorem heatCommutator_spatialXOp_succ (s : Fin 3) :
    heatCommutator (spatialXOp s.succ) = -(2 : ℝ) • spatialDOp s := by
  apply spatialToWeyl_injective
  rw [spatialToWeyl_heatCommutator, spatialToWeyl_spatialXOp, spatialToWeyl_smul,
    spatialToWeyl_spatialDOp, heatOp_def]
  have hsq (i : Fin 4) : dOp i ^ 2 * xOp i = xOp i * dOp i ^ 2 + (2 : ℝ) • dOp i := by
    rw [sq, mul_assoc, dOp_mul_xOp_self, mul_add, mul_one, ← mul_assoc, dOp_mul_xOp_self,
      add_mul, one_mul, two_smul ℝ, ← mul_assoc (xOp i)]; abel
  have hd0 := dOp_mul_xOp_of_ne (Fin.succ_ne_zero s).symm
  have hne (r q : Fin 4) (hrq : r ≠ q) : dOp r ^ 2 * xOp q = xOp q * dOp r ^ 2 :=
    (Commute.pow_left (dOp_mul_xOp_of_ne hrq) 2).eq
  rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;>
    simp only [sub_mul, mul_sub, add_mul, mul_add, hd0]
  · rw [Fin.succ_zero_eq_one, hne 2 1 (by decide), hne 3 1 (by decide), hsq 1]
    simp only [neg_smul]; abel
  · rw [Fin.succ_one_eq_two, hne 1 2 (by decide), hne 3 2 (by decide), hsq 2]
    simp only [neg_smul]; abel
  · rw [show (2 : Fin 3).succ = 3 from rfl, hne 1 3 (by decide), hne 2 3 (by decide), hsq 3]
    simp only [neg_smul]; abel

private theorem heatCommutator_spatialXOp_zero_pow (k : ℕ) :
    heatCommutator (spatialXOp 0 ^ k) = (k : ℝ) • spatialXOp 0 ^ (k - 1) := by
  induction k with
  | zero => simpa using heatCommutator_one
  | succ k ih =>
    rw [pow_succ', heatCommutator_mul, ih, heatCommutator_spatialXOp_zero, one_mul, mul_smul_comm]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, ← pow_succ', Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel

private theorem heatCommutator_spatialXOp_succ_pow (s : Fin 3) (k : ℕ) :
    heatCommutator (spatialXOp s.succ ^ k) =
      -((k * (k - 1) : ℕ) : ℝ) • spatialXOp s.succ ^ (k - 2) -
        (2 * (k : ℝ)) • (spatialXOp s.succ ^ (k - 1) * spatialDOp s) := by
  induction k with
  | zero => simpa using heatCommutator_one
  | succ k ih =>
    rw [pow_succ', heatCommutator_mul, ih, heatCommutator_spatialXOp_succ]
    cases k with
    | zero => simp [neg_smul]
    | succ k =>
      simp only [Nat.add_sub_cancel, neg_smul, mul_sub, mul_neg]
      rw [show (2 : ℝ) • spatialDOp s = spatialDOp s + spatialDOp s from two_smul ℝ _, neg_mul,
        add_mul, spatialDOp_mul_spatialXOp_pow_self s (k + 1)]
      cases k with
      | zero =>
        simp only [zero_add, mul_zero, Nat.cast_zero, zero_smul, neg_zero, pow_zero,
          mul_one, one_mul, pow_one, Nat.sub_self, Nat.cast_one, one_smul, mul_smul_comm,
          Nat.cast_add]
        rw [show (2 : ℝ) * (1 + 1) = 2 + 2 by norm_num, add_smul, two_smul ℝ]
        simp only [one_smul, two_smul ℝ, add_smul]; abel
      | succ k =>
        simp only [Nat.add_sub_cancel, mul_smul_comm, ← mul_assoc, ← pow_succ',
          show k + 1 + 1 - 2 + 1 = k + 1 by omega, show k + 1 + 1 + 1 - 2 = k + 1 by omega]
        have hcA : -(spatialXOp s.succ ^ (k + 1 + 1) * spatialDOp s +
              ((k + 1 + 1 : ℕ) : ℝ) • spatialXOp s.succ ^ (k + 1) +
            (spatialXOp s.succ ^ (k + 1 + 1) * spatialDOp s +
              ((k + 1 + 1 : ℕ) : ℝ) • spatialXOp s.succ ^ (k + 1))) -
            (((k + 1 + 1) * (k + 1) : ℕ) : ℝ) • spatialXOp s.succ ^ (k + 1) =
            -(((k + 1 + 1 + 1) * (k + 1 + 1) : ℕ) : ℝ) • spatialXOp s.succ ^ (k + 1) -
              (2 : ℝ) • (spatialXOp s.succ ^ (k + 1 + 1) * spatialDOp s) := by
          have hcast : (((k + 1 + 1 + 1) * (k + 1 + 1) : ℕ) : ℝ) =
              ((k + 1 + 1 : ℕ) : ℝ) + ((k + 1 + 1 : ℕ) : ℝ) +
                (((k + 1 + 1) * (k + 1) : ℕ) : ℝ) := by push_cast; ring
          rw [hcast, neg_smul, add_smul, add_smul, two_smul ℝ]; abel
        have hcB : (2 * ((k + 1 + 1 + 1 : ℕ) : ℝ)) •
              (spatialXOp s.succ ^ (k + 1 + 1) * spatialDOp s) =
            (2 : ℝ) • (spatialXOp s.succ ^ (k + 1 + 1) * spatialDOp s) +
              (2 * ((k + 1 + 1 : ℕ) : ℝ)) •
                (spatialXOp s.succ ^ (k + 1 + 1) * spatialDOp s) := by
          have h2k : (2 : ℝ) * ((k + 1 + 1 + 1 : ℕ) : ℝ) =
              2 + 2 * ((k + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [h2k, add_smul]
        rw [hcB, ← sub_sub, ← add_sub_assoc, ← sub_eq_add_neg, hcA, neg_smul]

private theorem evalWForm_heatCommTerm (t : WTerm) (c : ℤ) (acc : WForm) :
    evalWForm (wformHeatCommTerm t c acc) =
      (c : ℝ) • heatCommutator (evalWTerm t) + evalWForm acc := by
  have hpow_d (s : Fin 3) (n : ℕ) : heatCommutator (spatialDOp s ^ n) = 0 := by
    induction n with
    | zero => simpa using heatCommutator_one
    | succ n ih => rw [pow_succ', heatCommutator_mul, ih, heatCommutator_spatialDOp]; simp
  have hcomm_d (s : Fin 3) (i : Fin 4) (h : s.succ ≠ i) (k : ℕ) (R : spatialOp) :
      spatialDOp s * (spatialXOp i ^ k * R) = spatialXOp i ^ k * (spatialDOp s * R) := by
    rw [← mul_assoc, spatialDOp_mul_spatialXOp_pow_of_ne h k, mul_assoc]
  have hcomm_dp (s j : Fin 3) (k : ℕ) (R : spatialOp) :
      spatialDOp s * (spatialDOp j ^ k * R) = spatialDOp j ^ k * (spatialDOp s * R) := by
    rw [← mul_assoc, (Commute.pow_right (spatialDOp_comm s j) k).eq, mul_assoc]
  have hpow_merge (s : Fin 3) (n : ℕ) (R : spatialOp) :
      spatialDOp s * (spatialDOp s ^ n * R) = spatialDOp s ^ (n + 1) * R := by
    rw [← mul_assoc, ← pow_succ']
  have ht : heatCommutator (evalWTerm t) =
      (t.a0 : ℝ) • evalWTerm { t with a0 := t.a0 - 1 } -
        ((t.a1 * (t.a1 - 1) : ℕ) : ℝ) • evalWTerm { t with a1 := t.a1 - 2 } -
        (2 * (t.a1 : ℝ)) • evalWTerm { t with a1 := t.a1 - 1, b0 := t.b0 + 1 } -
        ((t.a2 * (t.a2 - 1) : ℕ) : ℝ) • evalWTerm { t with a2 := t.a2 - 2 } -
        (2 * (t.a2 : ℝ)) • evalWTerm { t with a2 := t.a2 - 1, b1 := t.b1 + 1 } -
        ((t.a3 * (t.a3 - 1) : ℕ) : ℝ) • evalWTerm { t with a3 := t.a3 - 2 } -
        (2 * (t.a3 : ℝ)) • evalWTerm { t with a3 := t.a3 - 1, b2 := t.b2 + 1 } := by
    rw [evalWTerm, heatCommutator_mul, heatCommutator_mul, heatCommutator_mul,
      heatCommutator_mul, heatCommutator_mul, heatCommutator_mul, hpow_d, hpow_d, hpow_d,
      heatCommutator_spatialXOp_zero_pow, show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
      heatCommutator_spatialXOp_succ_pow 0, show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
      heatCommutator_spatialXOp_succ_pow 1, show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
      heatCommutator_spatialXOp_succ_pow 2]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl,
      mul_zero, add_zero, add_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [hcomm_d 0 2 (by decide), hcomm_d 0 3 (by decide), hcomm_d 1 3 (by decide),
      hcomm_dp 1 0, hcomm_dp 2 0, hcomm_dp 2 1, hpow_merge 0, hpow_merge 1]
    simp only [evalWTerm, mul_assoc, ← pow_succ', neg_smul]; abel
  rw [wformHeatCommTerm, evalWForm_insert, evalWForm_insert, evalWForm_insert, evalWForm_insert,
    evalWForm_insert, evalWForm_insert, evalWForm_insert, ht]
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, neg_mul,
    smul_sub, smul_smul, neg_smul, mul_assoc, mul_comm (c : ℝ)]; abel

@[simp] theorem evalWForm_heatComm (f : WForm) :
    evalWForm (wformHeatComm f) = heatCommutator (evalWForm f) := by
  induction f with
  | nil => simp [wformHeatComm, heatCommutator_zero]
  | cons hd tl ih =>
    change evalWForm (wformHeatCommTerm hd.1 hd.2 (wformHeatComm tl)) =
      heatCommutator ((hd.2 : ℝ) • evalWTerm hd.1 + evalWForm tl)
    rw [evalWForm_heatCommTerm, ih, heatCommutator_add, heatCommutator_smul]

/-! ### 2. The Nine Recursion Operators and `recOpSubalgebra` -/

/-- Normal-form `WForm` representation of the nine recursion operators. -/
@[expose]
def wformRec : Fin 9 → WForm
  | 0 => [(⟨0, 1, 0, 0, 0, 0, 0⟩, 1), (⟨1, 0, 0, 0, 1, 0, 0⟩, 2)]
  | 1 => [(⟨0, 0, 1, 0, 0, 0, 0⟩, 1), (⟨1, 0, 0, 0, 0, 1, 0⟩, 2)]
  | 2 => [(⟨0, 0, 0, 1, 0, 0, 0⟩, 1), (⟨1, 0, 0, 0, 0, 0, 1⟩, 2)]
  | 3 => [(⟨0, 0, 1, 0, 1, 0, 0⟩, 1), (⟨0, 1, 0, 0, 0, 1, 0⟩, -1)]
  | 4 => [(⟨0, 0, 0, 1, 1, 0, 0⟩, 1), (⟨0, 1, 0, 0, 0, 0, 1⟩, -1)]
  | 5 => [(⟨0, 0, 0, 0, 1, 0, 0⟩, 1)]
  | 6 => [(⟨0, 0, 0, 1, 0, 1, 0⟩, 1), (⟨0, 0, 1, 0, 0, 0, 1⟩, -1)]
  | 7 => [(⟨0, 0, 0, 0, 0, 1, 0⟩, 1)]
  | 8 => [(⟨0, 0, 0, 0, 0, 0, 1⟩, 1)]

/-- The nine first-order recursion operators `R_1, ..., R_9` in `spatialOp`:
`2t ∂_x + x`, `2t ∂_y + y`, `2t ∂_z + z`, `-x ∂_y + y ∂_x`, `-x ∂_z + z ∂_x`, `∂_x`,
`-y ∂_z + z ∂_y`, `∂_y`, and `∂_z`. -/
@[expose]
noncomputable def recOp : Fin 9 → spatialOp
  | 0 => (2 : ℝ) • (spatialXOp 0 * spatialDOp 0) + spatialXOp 1
  | 1 => (2 : ℝ) • (spatialXOp 0 * spatialDOp 1) + spatialXOp 2
  | 2 => (2 : ℝ) • (spatialXOp 0 * spatialDOp 2) + spatialXOp 3
  | 3 => -(spatialXOp 1 * spatialDOp 1) + spatialXOp 2 * spatialDOp 0
  | 4 => -(spatialXOp 1 * spatialDOp 2) + spatialXOp 3 * spatialDOp 0
  | 5 => spatialDOp 0
  | 6 => -(spatialXOp 2 * spatialDOp 2) + spatialXOp 3 * spatialDOp 1
  | 7 => spatialDOp 1
  | 8 => spatialDOp 2

theorem recOp_def :
    recOp = fun i : Fin 9 ↦ match i with
      | 0 => (2 : ℝ) • (spatialXOp 0 * spatialDOp 0) + spatialXOp 1
      | 1 => (2 : ℝ) • (spatialXOp 0 * spatialDOp 1) + spatialXOp 2
      | 2 => (2 : ℝ) • (spatialXOp 0 * spatialDOp 2) + spatialXOp 3
      | 3 => -(spatialXOp 1 * spatialDOp 1) + spatialXOp 2 * spatialDOp 0
      | 4 => -(spatialXOp 1 * spatialDOp 2) + spatialXOp 3 * spatialDOp 0
      | 5 => spatialDOp 0
      | 6 => -(spatialXOp 2 * spatialDOp 2) + spatialXOp 3 * spatialDOp 1
      | 7 => spatialDOp 1
      | 8 => spatialDOp 2 := by rfl

@[simp] theorem evalWForm_wformRec (i : Fin 9) : evalWForm (wformRec i) = recOp i := by
  fin_cases i <;> simp [wformRec, recOp, evalWForm, evalWTerm] <;> abel

private theorem wformHeatComm_wformRec : ∀ i : Fin 9, wformHeatComm (wformRec i) = [] := by
  decide

/-- Each of the nine recursion operators commutes with `heatOp` (`heatCommutator (recOp i) = 0`). -/
theorem heatCommutator_recOp (i : Fin 9) : heatCommutator (recOp i) = 0 := by
  rw [← evalWForm_wformRec i, ← evalWForm_heatComm, wformHeatComm_wformRec i, evalWForm_nil]

/-- The `ℝ`-subalgebra of `spatialOp` generated by the nine recursion operators `recOp`. -/
@[expose]
noncomputable def recOpSubalgebra : Subalgebra ℝ spatialOp := Algebra.adjoin ℝ (Set.range recOp)

/-- Every operator in `recOpSubalgebra` has vanishing heat commutator. -/
theorem heatCommutator_eq_zero_of_mem_recOpSubalgebra {R : spatialOp}
    (hR : R ∈ recOpSubalgebra) : heatCommutator R = 0 := by
  induction hR using Algebra.adjoin_induction with
  | mem x hx => rcases hx with ⟨i, rfl⟩; exact heatCommutator_recOp i
  | algebraMap r => exact heatCommutator_algebraMap r
  | add x y _ _ ihx ihy => rw [heatCommutator_add, ihx, ihy, add_zero]
  | mul x y _ _ ihx ihy => rw [heatCommutator_mul, ihx, ihy, zero_mul, mul_zero, add_zero]

/-- Every operator in `recOpSubalgebra` commutes with `heatOp` inside `WeylOp`. -/
theorem heatOp_commute_of_mem_recOpSubalgebra {R : spatialOp} (hR : R ∈ recOpSubalgebra) :
    heatOp * spatialToWeyl R = spatialToWeyl R * heatOp := by
  rw [← sub_eq_zero, ← spatialToWeyl_heatCommutator,
    heatCommutator_eq_zero_of_mem_recOpSubalgebra hR, spatialToWeyl_zero]

/-- Every operator in `recOpSubalgebra` maps smooth heat solutions to smooth heat solutions. -/
theorem preserves_heatSolution_of_mem_recOpSubalgebra {R : spatialOp} (hR : R ∈ recOpSubalgebra)
    {u : (Fin 4 → ℝ) → ℝ} (hu : IsHeatSolution u) :
    IsHeatSolution (evalWeylOp (spatialToWeyl R) u) :=
  evalWeylOp_mem_heatSolutions_of_commute (heatOp_commute_of_mem_recOpSubalgebra hR) hu

/-- Every operator in `recOpSubalgebra` produces an invariant jet characteristic. -/
theorem isInvariantJetPoly_opToJetChar_of_mem_recOpSubalgebra {R : spatialOp}
    (hR : R ∈ recOpSubalgebra) : IsInvariantJetPoly (opToJetChar R) :=
  (proposition_1_1_commute_iff_invariant R).mp (heatOp_commute_of_mem_recOpSubalgebra hR)

/-! ### 3. Jet-Space Action of `spatialOp`, Recursion Property, and Equivalence -/

private theorem totalDeriv_comm_X (i j : Fin 4) (k : Fin 4 ⊕ (Fin 3 →₀ ℕ)) :
    totalDeriv i (totalDeriv j (MvPolynomial.X k)) =
      totalDeriv j (totalDeriv i (MvPolynomial.X k)) := by
  rcases k with m | α
  · fin_cases i <;> fin_cases j <;> simp [totalDeriv_inl] <;> split_ifs <;> simp
  · have hstep (m : Fin 4) (β : Fin 3 →₀ ℕ) :
        totalDeriv m (MvPolynomial.X (Sum.inr β)) =
          if m = 0 then
            MvPolynomial.X (Sum.inr (β + Finsupp.single 0 2)) +
              MvPolynomial.X (Sum.inr (β + Finsupp.single 1 2)) +
              MvPolynomial.X (Sum.inr (β + Finsupp.single 2 2))
          else if m = 1 then MvPolynomial.X (Sum.inr (β + Finsupp.single 0 1))
          else if m = 2 then MvPolynomial.X (Sum.inr (β + Finsupp.single 1 1))
          else MvPolynomial.X (Sum.inr (β + Finsupp.single 2 1)) := by
      fin_cases m
      · exact totalDeriv_zero_inr β
      · exact totalDeriv_succ_inr 0 β
      · exact totalDeriv_succ_inr 1 β
      · exact totalDeriv_succ_inr 2 β
    fin_cases i <;> fin_cases j <;> simp [hstep] <;> ac_rfl

/-- Total derivative derivations `totalDeriv i` and `totalDeriv j` commute on `JetPoly`. -/
theorem totalDeriv_comm (i j : Fin 4) (Q : JetPoly) :
    totalDeriv i (totalDeriv j Q) = totalDeriv j (totalDeriv i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [← MvPolynomial.algebraMap_eq]
  | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X P k hP =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hP, totalDeriv_comm_X]; ring

/-- Iterated spatial total derivative `(D_x)^{β_0} (D_y)^{β_1} (D_z)^{β_2}` on `JetPoly`. -/
noncomputable def totalDerivSpatial (β : Fin 3 →₀ ℕ) : Module.End ℝ JetPoly :=
  (totalDeriv 1).toLinearMap ^ β 0 * (totalDeriv 2).toLinearMap ^ β 1 *
    (totalDeriv 3).toLinearMap ^ β 2

@[simp] theorem totalDerivSpatial_zero : totalDerivSpatial 0 = 1 := by simp [totalDerivSpatial]

private theorem mul6_comm {M : Type*} [Monoid M] {a1 a2 a3 b1 b2 b3 : M}
    (h21 : b1 * a2 = a2 * b1) (h31 : b1 * a3 = a3 * b1) (h32 : b2 * a3 = a3 * b2) :
    (a1 * b1) * (a2 * b2) * (a3 * b3) = (a1 * a2 * a3) * (b1 * b2 * b3) := by
  calc (a1 * b1) * (a2 * b2) * (a3 * b3)
    _ = a1 * ((b1 * a2) * (b2 * a3)) * b3 := by simp only [mul_assoc]
    _ = a1 * ((a2 * b1) * (a3 * b2)) * b3 := by rw [h21, h32]
    _ = a1 * (a2 * (b1 * a3) * b2) * b3 := by simp only [mul_assoc]
    _ = a1 * (a2 * (a3 * b1) * b2) * b3 := by rw [h31]
    _ = (a1 * a2 * a3) * (b1 * b2 * b3) := by simp only [mul_assoc]

/-- Multiplicativity of iterated spatial total derivatives `totalDerivSpatial`. -/
theorem totalDerivSpatial_add (α β : Fin 3 →₀ ℕ) :
    totalDerivSpatial (α + β) = totalDerivSpatial α * totalDerivSpatial β := by
  have hc {i j : Fin 4} (m n : ℕ) :
      (totalDeriv i).toLinearMap ^ m * (totalDeriv j).toLinearMap ^ n =
        (totalDeriv j).toLinearMap ^ n * (totalDeriv i).toLinearMap ^ m :=
    (Commute.pow_pow (LinearMap.ext (totalDeriv_comm i j)) m n).eq
  simp only [totalDerivSpatial, Finsupp.add_apply, pow_add]
  exact mul6_comm (hc _ _) (hc _ _) (hc _ _)

private theorem totalDerivSpatial_single_one (s : Fin 3) :
    totalDerivSpatial (Finsupp.single s 1) = (totalDeriv s.succ).toLinearMap := by
  fin_cases s <;> simp [totalDerivSpatial]

private theorem restrictSpatial_zero_eq : restrictSpatial 0 = 0 := by ext s; simp

private theorem restrictSpatial_single_succ (s : Fin 3) :
    restrictSpatial (Finsupp.single s.succ 1) = Finsupp.single s 1 := by
  ext r; simp [Finsupp.single_apply]

private theorem totalDerivSpatial_X_inr_zero (β : Fin 3 →₀ ℕ) :
    totalDerivSpatial β (MvPolynomial.X (Sum.inr 0)) = MvPolynomial.X (Sum.inr β) := by
  have hpow (s : Fin 3) (n : ℕ) (α : Fin 3 →₀ ℕ) :
      ((totalDeriv s.succ).toLinearMap ^ n) (MvPolynomial.X (Sum.inr α)) =
        MvPolynomial.X (Sum.inr (α + Finsupp.single s n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, Derivation.coeFn_coe, totalDeriv_succ_inr,
        add_assoc, Finsupp.single_add]
  simp only [totalDerivSpatial, mul_apply_eq_comp]
  rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, hpow 2,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl, hpow 1,
    show (1 : Fin 4) = (0 : Fin 3).succ from rfl, hpow 0]
  congr 2; ext s; fin_cases s <;> simp

/-- Linear map turning a PBW symbol into an endomorphism of `JetPoly`. -/
noncomputable def symbolApplyJet :
    MvPolynomial (Fin 4) (MvPolynomial (Fin 4) ℝ) →ₗ[ℝ] Module.End ℝ JetPoly :=
  (Finsupp.lsum ℝ fun α : Fin 4 →₀ ℕ ↦
    (LinearMap.mulRight ℝ (totalDerivSpatial (restrictSpatial α))).comp
      ((LinearMap.mul ℝ JetPoly).comp
        (MvPolynomial.rename Sum.inl : MvPolynomial (Fin 4) ℝ →ₐ[ℝ] JetPoly).toLinearMap)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

@[simp]
theorem symbolApplyJet_monomial (α : Fin 4 →₀ ℕ) (p : MvPolynomial (Fin 4) ℝ) (Q : JetPoly) :
    symbolApplyJet (MvPolynomial.monomial α p) Q =
      MvPolynomial.rename Sum.inl p * totalDerivSpatial (restrictSpatial α) Q := by
  have heq : symbolApplyJet (MvPolynomial.monomial α p) =
      (LinearMap.mulRight ℝ (totalDerivSpatial (restrictSpatial α))).comp
        ((LinearMap.mul ℝ JetPoly).comp
          (MvPolynomial.rename Sum.inl : MvPolynomial (Fin 4) ℝ →ₐ[ℝ] JetPoly).toLinearMap) p := by
    rw [symbolApplyJet, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change (Finsupp.lsum ℝ fun β : Fin 4 →₀ ℕ ↦ _) (Finsupp.single α p) = _
    rw [Finsupp.lsum_single]
  rw [heq]; rfl

/-- Left multiplication by coordinate `X i` in the PBW symbol corresponds to multiplying `Q` by
`X (Sum.inl i)`. -/
theorem symbolApplyJet_C_X_mul (i : Fin 4)
    (c : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) ℝ)) (Q : JetPoly) :
    symbolApplyJet (MvPolynomial.C (MvPolynomial.X i) * c) Q =
      MvPolynomial.X (Sum.inl i) * symbolApplyJet c Q := by
  induction c using MvPolynomial.induction_on' with
  | monomial α p =>
    rw [MvPolynomial.C_mul_monomial, symbolApplyJet_monomial, symbolApplyJet_monomial,
      map_mul, MvPolynomial.rename_X, mul_assoc]
  | add c₁ c₂ ih₁ ih₂ => simp only [mul_add, map_add, LinearMap.add_apply, ih₁, ih₂]

/-- Product-rule intertwining between spatial total derivative `totalDeriv s.succ` and Weyl
symbol multiplication plus coefficient differentiation. -/
theorem symbolApplyJet_X_mul_add_pderiv (s : Fin 3)
    (c : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) ℝ)) (Q : JetPoly) :
    symbolApplyJet (MvPolynomial.X s.succ * c + MvPolynomial.weylSymbolMapPDeriv ℝ s.succ c) Q =
      totalDeriv s.succ (symbolApplyJet c Q) := by
  induction c using MvPolynomial.induction_on' with
  | monomial α p =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.weylSymbolMapPDeriv_monomial, map_add, LinearMap.add_apply,
      symbolApplyJet_monomial, symbolApplyJet_monomial, symbolApplyJet_monomial,
      show restrictSpatial (Finsupp.single s.succ 1 + α) = Finsupp.single s 1 + restrictSpatial α by
        ext r; simp [Finsupp.single_apply],
      totalDerivSpatial_add, totalDerivSpatial_single_one, mul_apply_eq_comp,
      Derivation.coeFn_coe, Derivation.leibniz, totalDeriv_rename_inl, smul_eq_mul, smul_eq_mul,
      mul_comm (totalDerivSpatial _ Q), add_comm]
  | add c₁ c₂ ih₁ ih₂ =>
    simp only [mul_add, map_add, LinearMap.add_apply] at ih₁ ih₂ ⊢; rw [← ih₁, ← ih₂]; abel

private theorem symbolApplyJet_one (Q : JetPoly) : symbolApplyJet (weylSymbol 1) Q = Q := by
  rw [weylSymbol_one, ← MvPolynomial.C_1, MvPolynomial.C_apply, symbolApplyJet_monomial, map_one,
    one_mul, restrictSpatial_zero_eq, totalDerivSpatial_zero, one_apply_eq_self]

private theorem symbolApplyJet_xOp (i : Fin 4) (Q : JetPoly) :
    symbolApplyJet (weylSymbol (xOp i)) Q = MvPolynomial.X (Sum.inl i) * Q := by
  rw [weylSymbol_xOp, MvPolynomial.C_apply, symbolApplyJet_monomial, MvPolynomial.rename_X,
    restrictSpatial_zero_eq, totalDerivSpatial_zero, one_apply_eq_self]

private theorem symbolApplyJet_dOp_succ (s : Fin 3) (Q : JetPoly) :
    symbolApplyJet (weylSymbol (dOp s.succ)) Q = totalDeriv s.succ Q := by
  rw [weylSymbol_dOp, MvPolynomial.X, symbolApplyJet_monomial, map_one, one_mul,
    restrictSpatial_single_succ, totalDerivSpatial_single_one]; rfl

/-- Multiplicativity of `symbolApplyJet ∘ weylSymbol ∘ spatialToWeyl` on `spatialOp`. -/
theorem opApplyJet_mul_aux (R S : spatialOp) :
    symbolApplyJet (weylSymbol (spatialToWeyl (R * S))) =
      symbolApplyJet (weylSymbol (spatialToWeyl R)) *
        symbolApplyJet (weylSymbol (spatialToWeyl S)) := by
  rcases R with ⟨T, hT⟩
  revert S
  induction hT using Algebra.adjoin_induction with
  | mem x hx =>
    intro S
    rcases hx with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · have hEq : (⟨MvPolynomial.weylMulX ℝ i, xOp_mem_spatialOp i⟩ : spatialOp) =
          spatialXOp i := by rfl
      refine LinearMap.ext fun Q ↦ ?_
      rw [hEq, spatialToWeyl_mul, spatialToWeyl_spatialXOp, weylSymbol_xOp_mul,
        mul_apply_eq_comp, symbolApplyJet_C_X_mul, symbolApplyJet_xOp]
    · have hEq : (⟨MvPolynomial.weylPderiv ℝ s.succ, dOp_succ_mem_spatialOp s⟩ : spatialOp) =
          spatialDOp s := by rfl
      refine LinearMap.ext fun Q ↦ ?_
      rw [hEq, spatialToWeyl_mul, spatialToWeyl_spatialDOp, weylSymbol_dOp_mul,
        mul_apply_eq_comp, symbolApplyJet_X_mul_add_pderiv, symbolApplyJet_dOp_succ]
  | algebraMap r =>
    intro S
    have hEq : (⟨algebraMap ℝ (Module.End ℝ (MvPolynomial (Fin 4) ℝ)) r,
        spatialOp.algebraMap_mem r⟩ : spatialOp) = r • 1 :=
      Subtype.ext (by change algebraMap ℝ _ r = r • (1 : Module.End ℝ _); rw [Algebra.smul_def,
        mul_one])
    refine LinearMap.ext fun Q ↦ ?_
    rw [hEq, smul_mul_assoc, one_mul, spatialToWeyl_smul, spatialToWeyl_smul, spatialToWeyl_one,
      weylSymbol_smul, weylSymbol_smul, map_smul, map_smul, mul_apply_eq_comp,
      LinearMap.smul_apply, LinearMap.smul_apply, symbolApplyJet_one]
  | add x y hx hy ihx ihy =>
    intro S
    let R₁ : spatialOp := ⟨x, hx⟩; let R₂ : spatialOp := ⟨y, hy⟩
    change symbolApplyJet (weylSymbol (spatialToWeyl ((R₁ + R₂) * S))) =
      symbolApplyJet (weylSymbol (spatialToWeyl (R₁ + R₂))) *
        symbolApplyJet (weylSymbol (spatialToWeyl S))
    rw [add_mul, spatialToWeyl_add, spatialToWeyl_add, weylSymbol_add, weylSymbol_add, map_add,
      map_add, add_mul, ihx S, ihy S]
  | mul x y hx hy ihx ihy =>
    intro S
    let R₁ : spatialOp := ⟨x, hx⟩; let R₂ : spatialOp := ⟨y, hy⟩
    change symbolApplyJet (weylSymbol (spatialToWeyl ((R₁ * R₂) * S))) =
      symbolApplyJet (weylSymbol (spatialToWeyl (R₁ * R₂))) *
        symbolApplyJet (weylSymbol (spatialToWeyl S))
    rw [mul_assoc, ihx (R₂ * S), ihy S, ihx R₂, mul_assoc]

/-- Action of a spatial differential operator `R : spatialOp` as an endomorphism of `JetPoly`,
sending `spatialXOp i` to multiplication by `X (Sum.inl i)` and `spatialDOp s` to
`totalDeriv s.succ`. -/
@[expose]
noncomputable def opApplyJet : spatialOp →ₐ[ℝ] Module.End ℝ JetPoly where
  toFun R := symbolApplyJet (weylSymbol (spatialToWeyl R))
  map_one' := LinearMap.ext fun Q ↦ by
    rw [spatialToWeyl_one, symbolApplyJet_one, one_apply_eq_self]
  map_mul' R S := opApplyJet_mul_aux R S
  map_zero' := LinearMap.ext fun Q ↦ by
    rw [spatialToWeyl_zero, weylSymbol_zero, LinearMap.map_zero, LinearMap.zero_apply]
  map_add' R₁ R₂ := LinearMap.ext fun Q ↦ by
    rw [spatialToWeyl_add, weylSymbol_add, LinearMap.map_add, LinearMap.add_apply]
  commutes' r := LinearMap.ext fun Q ↦ by
    have hr : algebraMap ℝ spatialOp r = r • 1 := Algebra.algebraMap_eq_smul_one r
    rw [hr, spatialToWeyl_smul, spatialToWeyl_one, weylSymbol_smul, LinearMap.map_smul,
      LinearMap.smul_apply, symbolApplyJet_one]
    rfl

theorem opApplyJet_def (R : spatialOp) (Q : JetPoly) :
    opApplyJet R Q = symbolApplyJet (weylSymbol (spatialToWeyl R)) Q := by rfl

/-- Multiplicative composition law for `opApplyJet`. -/
theorem opApplyJet_mul (R S : spatialOp) (Q : JetPoly) :
    opApplyJet (R * S) Q = opApplyJet R (opApplyJet S Q) := by rw [map_mul]; rfl

@[simp] theorem opApplyJet_spatialXOp (i : Fin 4) (Q : JetPoly) :
    opApplyJet (spatialXOp i) Q = MvPolynomial.X (Sum.inl i) * Q := symbolApplyJet_xOp i Q

@[simp] theorem opApplyJet_spatialDOp (s : Fin 3) (Q : JetPoly) :
    opApplyJet (spatialDOp s) Q = totalDeriv s.succ Q := symbolApplyJet_dOp_succ s Q

/-- Applying `opApplyJet R` to the base dependent variable `U` recovers `opToJetChar R`. -/
theorem opApplyJet_one_char (R : spatialOp) :
    opApplyJet R (MvPolynomial.X (Sum.inr 0)) = opToJetChar R := by
  rw [opApplyJet_def, opToJetChar_def]
  have hsym : ∀ c : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) ℝ),
      symbolApplyJet c (MvPolynomial.X (Sum.inr 0)) = symbolToJet c := by
    intro c
    induction c using MvPolynomial.induction_on' with
    | monomial α p =>
      rw [symbolApplyJet_monomial, totalDerivSpatial_X_inr_zero, symbolToJet_monomial]
    | add c₁ c₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  exact hsym (weylSymbol (spatialToWeyl R))

private noncomputable def invarianceDefectMap : Module.End ℝ JetPoly :=
  (totalDeriv 0).toLinearMap -
    ((totalDeriv 1).toLinearMap ^ 2 + (totalDeriv 2).toLinearMap ^ 2 +
      (totalDeriv 3).toLinearMap ^ 2)

private theorem invarianceDefectMap_apply (Q : JetPoly) :
    invarianceDefectMap Q = invarianceDefect Q := by
  simp [invarianceDefectMap, invarianceDefect_def, sq, mul_apply_eq_comp]

private theorem invarianceDefect_mul_X (i : Fin 4) (Q : JetPoly) :
    invarianceDefect (MvPolynomial.X (Sum.inl i) * Q) -
      MvPolynomial.X (Sum.inl i) * invarianceDefect Q =
        opApplyJet (heatCommutator (spatialXOp i)) Q := by
  have hderiv (k : Fin 4) (P : JetPoly) :
      totalDeriv k (MvPolynomial.X (Sum.inl i) * P) =
        (if i = k then P else 0) + MvPolynomial.X (Sum.inl i) * totalDeriv k P := by
    rw [Derivation.leibniz, totalDeriv_inl, smul_eq_mul, smul_eq_mul]
    split_ifs with h <;> simp [h, add_comm]
  have hderiv2 (k : Fin 4) (P : JetPoly) :
      totalDeriv k (totalDeriv k (MvPolynomial.X (Sum.inl i) * P)) =
        (if i = k then 2 * totalDeriv k P else 0) +
          MvPolynomial.X (Sum.inl i) * totalDeriv k (totalDeriv k P) := by
    rw [hderiv k P]; split_ifs with hik <;> rw [map_add, hderiv] <;> simp [hik]; ring
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [heatCommutator_spatialXOp_zero, map_one, one_apply_eq_self, invarianceDefect_def,
      invarianceDefect_def, hderiv, hderiv2, hderiv2, hderiv2]; simp; ring
  · rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, heatCommutator_spatialXOp_succ 0, map_smul,
      LinearMap.smul_apply, neg_smul, opApplyJet_spatialDOp, Fin.succ_zero_eq_one,
      invarianceDefect_def, invarianceDefect_def, hderiv, hderiv2, hderiv2, hderiv2]
    simp [two_smul ℝ]; ring
  · rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, heatCommutator_spatialXOp_succ 1, map_smul,
      LinearMap.smul_apply, neg_smul, opApplyJet_spatialDOp, Fin.succ_one_eq_two,
      invarianceDefect_def, invarianceDefect_def, hderiv, hderiv2, hderiv2, hderiv2]
    simp [two_smul ℝ]; ring
  · rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, heatCommutator_spatialXOp_succ 2, map_smul,
      LinearMap.smul_apply, neg_smul, opApplyJet_spatialDOp, show (2 : Fin 3).succ = 3 from rfl,
      invarianceDefect_def, invarianceDefect_def, hderiv, hderiv2, hderiv2, hderiv2]
    simp [two_smul ℝ]; ring

/-- Commutator identity intertwining `invarianceDefect` with `opApplyJet` and `heatCommutator`. -/
theorem invarianceDefect_opApplyJet (R : spatialOp) (Q : JetPoly) :
    invarianceDefect (opApplyJet R Q) =
      opApplyJet R (invarianceDefect Q) + opApplyJet (heatCommutator R) Q := by
  have hcomm : ∀ T ∈ spatialOp, ∀ (R' : spatialOp), R'.1 = T →
      invarianceDefectMap * opApplyJet R' - opApplyJet R' * invarianceDefectMap =
        opApplyJet (heatCommutator R') := by
    intro T hT
    induction hT using Algebra.adjoin_induction with
    | mem x hx =>
      intro R' hR'
      rcases hx with ⟨i, rfl⟩ | ⟨s, rfl⟩
      · have hEq : R' = spatialXOp i := Subtype.ext hR'
        rw [hEq]; apply LinearMap.ext; intro Q'
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, invarianceDefectMap_apply,
          opApplyJet_spatialXOp, invarianceDefect_mul_X]
      · have hEq : R' = spatialDOp s := Subtype.ext hR'
        rw [hEq, heatCommutator_spatialDOp, map_zero]; apply LinearMap.ext; intro Q'
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, invarianceDefectMap_apply,
          opApplyJet_spatialDOp, LinearMap.zero_apply, invarianceDefect_def, map_sub, map_add,
          totalDeriv_comm _ s.succ, sub_self]
    | algebraMap r =>
      intro R' hR'
      have hEq : R' = algebraMap ℝ spatialOp r := Subtype.ext hR'
      rw [hEq, heatCommutator_algebraMap, map_zero, AlgHom.commutes, Algebra.commutes, sub_self]
    | add x y hx hy ihx ihy =>
      intro R' hR'
      let R₁ : spatialOp := ⟨x, hx⟩; let R₂ : spatialOp := ⟨y, hy⟩
      have hEq : R' = R₁ + R₂ := Subtype.ext hR'
      rw [hEq, heatCommutator_add, map_add, map_add, mul_add, add_mul, ← ihx R₁ rfl,
        ← ihy R₂ rfl]; abel
    | mul x y hx hy ihx ihy =>
      intro R' hR'
      let R₁ : spatialOp := ⟨x, hx⟩; let R₂ : spatialOp := ⟨y, hy⟩
      have hEq : R' = R₁ * R₂ := Subtype.ext hR'
      rw [hEq, heatCommutator_mul, map_add, map_mul, map_mul, map_mul, ← ihx R₁ rfl,
        ← ihy R₂ rfl]
      simp only [sub_mul, mul_sub, mul_assoc]; abel
  have hQ := LinearMap.congr_fun (hcomm R.1 R.2 R rfl) Q
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, invarianceDefectMap_apply] at hQ
  exact eq_add_of_sub_eq' hQ

/-- A spatial operator `R : spatialOp` is a linear recursion operator if it maps every invariant
jet polynomial to an invariant jet polynomial (`(3+1)`-D heat-equation specialization of
Definition 1.1, `main.tex:157-159`). -/
@[expose]
def IsRecursionOp (R : spatialOp) : Prop :=
  ∀ Q : JetPoly, IsInvariantJetPoly Q → IsInvariantJetPoly (opApplyJet R Q)

theorem isRecursionOp_def (R : spatialOp) :
    IsRecursionOp R =
      ∀ Q : JetPoly, IsInvariantJetPoly Q → IsInvariantJetPoly (opApplyJet R Q) := by
  rfl

/-- Any spatial operator commuting with `heatOp` preserves `IsInvariantJetPoly`. -/
theorem isInvariantJetPoly_opApplyJet_of_comm {R : spatialOp} (hcomm : heatCommutator R = 0)
    {Q : JetPoly} (hQ : IsInvariantJetPoly Q) : IsInvariantJetPoly (opApplyJet R Q) := by
  rw [isInvariantJetPoly_def] at hQ ⊢
  rw [invarianceDefect_opApplyJet, hQ, hcomm, map_zero, map_zero, LinearMap.zero_apply, add_zero]

private theorem isInvariantJetPoly_U : IsInvariantJetPoly (MvPolynomial.X (Sum.inr 0)) := by
  rw [isInvariantJetPoly_def, invarianceDefect_def,
    show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
    show (3 : Fin 4) = (2 : Fin 3).succ from rfl]
  simp only [totalDeriv_zero_inr, totalDeriv_succ_inr, zero_add, ← Finsupp.single_add]; abel

/-- A spatial differential operator preserves `IsInvariantJetPoly` (is a recursion operator)
iff `opToJetChar R` satisfies `IsInvariantJetPoly` (`(3+1)`-D heat-equation specialization of
Proposition 1.1, `main.tex:164-165`). -/
theorem isInvariantJetPoly_opApplyJet_iff (R : spatialOp) :
    IsRecursionOp R ↔ IsInvariantJetPoly (opToJetChar R) := by
  constructor
  · intro hR; rw [← opApplyJet_one_char]
    exact hR (MvPolynomial.X (Sum.inr 0)) isInvariantJetPoly_U
  · intro hchar Q hQ
    have hcomm : heatCommutator R = 0 := by
      apply spatialToWeyl_injective
      rw [spatialToWeyl_heatCommutator, spatialToWeyl_zero]
      exact sub_eq_zero.mpr ((proposition_1_1_commute_iff_invariant R).mpr hchar)
    exact isInvariantJetPoly_opApplyJet_of_comm hcomm hQ

/-- A spatial operator is a recursion operator iff its heat commutator vanishes. -/
theorem isRecursionOp_iff_heatCommutator (R : spatialOp) :
    IsRecursionOp R ↔ heatCommutator R = 0 := by
  rw [isInvariantJetPoly_opApplyJet_iff, ← proposition_1_1_commute_iff_invariant, ← sub_eq_zero,
    ← spatialToWeyl_heatCommutator]
  exact ⟨fun h ↦ spatialToWeyl_injective (h.trans spatialToWeyl_zero.symm),
    fun h ↦ by rw [h, spatialToWeyl_zero]⟩

/-- Every operator in `recOpSubalgebra` is a recursion operator. -/
theorem isRecursionOp_of_mem_recOpSubalgebra {R : spatialOp} (hR : R ∈ recOpSubalgebra) :
    IsRecursionOp R :=
  (isRecursionOp_iff_heatCommutator R).mpr (heatCommutator_eq_zero_of_mem_recOpSubalgebra hR)

/-! ### 4. Commutator Table, Evolutionary Bridge, and Low-Order Dependencies -/

/-- Normal-form `WForm` representation of the first ten point-symmetry operators (`0..8 ↦ recOp`,
`9 ↦ -1`). -/
@[expose]
def wformSub10 (k : Fin 10) : WForm :=
  if hk : k.val < 9 then wformRec ⟨k.val, hk⟩ else wformSmul (-1) wformOne

/-- Spatial differential operators associated to `ptGen (sub10Idx k)` (`recOp` for `0..8`, `-1`
for `X_{10}`). -/
@[expose]
noncomputable def sub10ToSpatialOp (k : Fin 10) : spatialOp :=
  if hk : k.val < 9 then recOp ⟨k.val, hk⟩ else -1

@[simp] theorem evalWForm_wformSub10 (k : Fin 10) :
    evalWForm (wformSub10 k) = sub10ToSpatialOp k := by
  fin_cases k <;> simp [wformSub10, sub10ToSpatialOp, neg_smul]

/-- Normal-form `WForm` bracket table for `recOp`. -/
@[expose]
def wformRecBracket (i j : Fin 9) : WForm :=
  if i.val < j.val then
    let t := ptGenTerm i.val j.val
    if hk : t.1.2.val < 10 then wformSmul t.1.1 (wformSub10 ⟨t.1.2.val, hk⟩) else []
  else if j.val < i.val then
    let t := ptGenTerm j.val i.val
    if hk : t.1.2.val < 10 then wformSmul (-t.1.1) (wformSub10 ⟨t.1.2.val, hk⟩) else []
  else []

/-- Expected commutator `[recOp i, recOp j]` in `spatialOp`, matching the subalgebra structure
constants with `-1` in place of `X_{10}`. -/
@[expose]
noncomputable def recOpBracket (i j : Fin 9) : spatialOp :=
  if i.val < j.val then
    let t := ptGenTerm i.val j.val
    if hk : t.1.2.val < 10 then (t.1.1 : ℝ) • sub10ToSpatialOp ⟨t.1.2.val, hk⟩ else 0
  else if j.val < i.val then
    let t := ptGenTerm j.val i.val
    if hk : t.1.2.val < 10 then (-t.1.1 : ℝ) • sub10ToSpatialOp ⟨t.1.2.val, hk⟩ else 0
  else 0

@[simp] theorem evalWForm_wformRecBracket (i j : Fin 9) :
    evalWForm (wformRecBracket i j) = recOpBracket i j := by
  simp only [wformRecBracket, recOpBracket]; split_ifs with h1 h2 h3 h4 <;> simp

private theorem wformComm_wformRec_eq :
    ∀ i j : Fin 9, wformComm (wformRec i) (wformRec j) = wformRecBracket i j := by decide

/-- Commutator table for all 81 pairs `(i, j)` of the nine recursion operators in `spatialOp`. -/
theorem comm_recOp_eq (i j : Fin 9) :
    recOp i * recOp j - recOp j * recOp i = recOpBracket i j := by
  rw [← evalWForm_wformRec i, ← evalWForm_wformRec j, ← evalWForm_comm, wformComm_wformRec_eq i j,
    evalWForm_wformRecBracket]

/-- Evolutionary characteristic `f U - ∑ i, ξ^i D_i(U)` of an affine point vector field on spatial
jet space `JetPoly`. -/
@[expose]
noncomputable def affineVFEvolChar (V : AffinePointVF) : JetPoly :=
  MvPolynomial.rename Sum.inl V.f * MvPolynomial.X (Sum.inr 0) -
    ∑ i : Fin 4, MvPolynomial.rename Sum.inl (V.ξ i) * totalDeriv i (MvPolynomial.X (Sum.inr 0))

/-- Evolutionary operator `-recOp i` (`i < 9`) and `1` (`i = 9`) matching `ptGen (sub10Idx i)`
under `opToJetChar`. -/
@[expose]
noncomputable def ptSub10EvolOp (k : Fin 10) : spatialOp := -sub10ToSpatialOp k

/-- Each of the first nine point generators `ptGen i` (`i < 9`) matches `-recOp i` via
`affineVFEvolChar` and `opToJetChar`. -/
theorem affineVFEvolChar_ptGen_lt_nine (i : Fin 9) :
    affineVFEvolChar (ptGen ⟨i.val, by omega⟩) = opToJetChar (-recOp i) := by
  have hxs (j : Fin 4) (s : Fin 3) : opToJetChar (spatialXOp j * spatialDOp s) =
      MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr (Finsupp.single s 1)) := by
    rw [← opApplyJet_one_char, opApplyJet_mul, opApplyJet_spatialXOp, opApplyJet_spatialDOp,
      totalDeriv_succ_inr, zero_add]
  have hs (s : Fin 3) : opToJetChar (spatialDOp s) =
      MvPolynomial.X (Sum.inr (Finsupp.single s 1)) := by
    rw [← opApplyJet_one_char, opApplyJet_spatialDOp, totalDeriv_succ_inr, zero_add]
  have hx (j : Fin 4) : opToJetChar (spatialXOp j) =
      MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr 0) := by
    rw [← opApplyJet_one_char, opApplyJet_spatialXOp]
  have hd (s : Fin 3) : totalDeriv s.succ (MvPolynomial.X (Sum.inr 0)) =
      MvPolynomial.X (Sum.inr (Finsupp.single s 1)) := by rw [totalDeriv_succ_inr, zero_add]
  have hd1 : totalDeriv 1 (MvPolynomial.X (Sum.inr 0)) =
      MvPolynomial.X (Sum.inr (Finsupp.single 0 1)) := hd 0
  have hd2 : totalDeriv 2 (MvPolynomial.X (Sum.inr 0)) =
      MvPolynomial.X (Sum.inr (Finsupp.single 1 1)) := hd 1
  have hd3 : totalDeriv 3 (MvPolynomial.X (Sum.inr 0)) =
      MvPolynomial.X (Sum.inr (Finsupp.single 2 1)) := hd 2
  have hC2 : MvPolynomial.C (2 : ℝ) = (2 : JetPoly) := map_ofNat MvPolynomial.C 2
  fin_cases i <;>
    simp [affineVFEvolChar, Fin.sum_univ_four, ptGen_def, recOp_def, hs, hxs, hx,
      hd1, hd2, hd3, hC2, two_smul ℝ] <;> ring

/-- The tenth point generator `ptGen 9 = u ∂_u` matches `1 : spatialOp` via `affineVFEvolChar`. -/
theorem affineVFEvolChar_ptGen_nine :
    affineVFEvolChar (ptGen 9) = opToJetChar (1 : spatialOp) := by
  rw [← opApplyJet_one_char, map_one, one_apply_eq_self, affineVFEvolChar, ptGen_def]; simp

/-- Uniform correspondence between `affineVFEvolChar (ptGen (sub10Idx k))` and
`opToJetChar (ptSub10EvolOp k)` for all `k : Fin 10`. -/
theorem affineVFEvolChar_ptGen_sub10 (k : Fin 10) :
    affineVFEvolChar (ptGen (sub10Idx k)) = opToJetChar (ptSub10EvolOp k) := by
  by_cases hk : k.val < 9
  · have hidx : sub10Idx k = ⟨k.val, by omega⟩ := by rfl
    have heq : ptSub10EvolOp k = -recOp ⟨k.val, hk⟩ := by simp [ptSub10EvolOp, sub10ToSpatialOp, hk]
    rw [hidx, heq]; exact affineVFEvolChar_ptGen_lt_nine ⟨k.val, hk⟩
  · have hk9 : k = 9 := Fin.ext (by omega)
    subst hk9
    have hidx : sub10Idx 9 = 9 := by rfl
    have heq : ptSub10EvolOp 9 = 1 := by simp [ptSub10EvolOp, sub10ToSpatialOp, neg_neg]
    rw [hidx, heq]; exact affineVFEvolChar_ptGen_nine

private theorem affineVFEvolChar_add (V W : AffinePointVF) :
    affineVFEvolChar (V + W) = affineVFEvolChar V + affineVFEvolChar W := by
  simp only [affineVFEvolChar, AffinePointVF.add_f, AffinePointVF.add_ξ, map_add, add_mul,
    Finset.sum_add_distrib]; abel

private theorem affineVFEvolChar_neg (V : AffinePointVF) :
    affineVFEvolChar (-V) = -affineVFEvolChar V := by
  simp only [affineVFEvolChar, AffinePointVF.neg_f, AffinePointVF.neg_ξ, map_neg, neg_mul,
    Finset.sum_neg_distrib]; abel

private theorem affineVFEvolChar_smul (r : ℝ) (V : AffinePointVF) :
    affineVFEvolChar (r • V) = r • affineVFEvolChar V := by
  simp only [affineVFEvolChar, AffinePointVF.smul_f, AffinePointVF.smul_ξ, Algebra.smul_def,
    map_mul, MvPolynomial.rename_C, MvPolynomial.algebraMap_eq, mul_assoc, Finset.mul_sum, mul_sub]

private theorem wformComm_wformSub10_eq :
    ∀ i j : Fin 10, wformComm (wformSub10 i) (wformSub10 j) =
      if i.val < j.val then
        let t := ptGenTerm i.val j.val
        if hk : t.1.2.val < 10 then wformSmul t.1.1 (wformSub10 ⟨t.1.2.val, hk⟩) else []
      else if j.val < i.val then
        let t := ptGenTerm j.val i.val
        if hk : t.1.2.val < 10 then wformSmul (-t.1.1) (wformSub10 ⟨t.1.2.val, hk⟩) else []
      else [] := by decide

private theorem ptGenTerm_sub10_second_zero :
    ∀ a b : Fin 10, (ptGenTerm a.val b.val).2.1 = 0 := by decide

private theorem ptGenTerm_sub10_first_lt :
    ∀ a b : Fin 10, (ptGenTerm a.val b.val).1.1 = 0 ∨ (ptGenTerm a.val b.val).1.2.val < 10 := by
  decide

/-- Lie brackets in `ptSubalgebra10` correspond under `affineVFEvolChar` and `opToJetChar` to the
reversed commutator `[ptSub10EvolOp j, ptSub10EvolOp i]`. -/
theorem affineVFEvolChar_bracket_sub10 (i j : Fin 10) :
    affineVFEvolChar ⁅ptGen (sub10Idx i), ptGen (sub10Idx j)⁆ =
      opToJetChar (ptSub10EvolOp j * ptSub10EvolOp i - ptSub10EvolOp i * ptSub10EvolOp j) := by
  have hcomm := congrArg evalWForm (wformComm_wformSub10_eq i j)
  rw [evalWForm_comm, evalWForm_wformSub10, evalWForm_wformSub10] at hcomm
  have hsub : ptSub10EvolOp j * ptSub10EvolOp i - ptSub10EvolOp i * ptSub10EvolOp j =
      -(sub10ToSpatialOp i * sub10ToSpatialOp j - sub10ToSpatialOp j * sub10ToSpatialOp i) := by
    rw [ptSub10EvolOp, ptSub10EvolOp]; simp only [neg_mul, mul_neg, neg_neg]; abel
  rw [hsub, hcomm, lie_sub10_eq, ptGenBracket_def]
  have hidx_i : (sub10Idx i).val = i.val := by rfl
  have hidx_j : (sub10Idx j).val = j.val := by rfl
  rw [hidx_i, hidx_j]
  have hterm (a b : Fin 10) :
      affineVFEvolChar (((ptGenTerm a.val b.val).1.1 : ℝ) • ptGen (ptGenTerm a.val b.val).1.2 +
          ((ptGenTerm a.val b.val).2.1 : ℝ) • ptGen (ptGenTerm a.val b.val).2.2) =
        opToJetChar (-if hk : (ptGenTerm a.val b.val).1.2.val < 10 then
          ((ptGenTerm a.val b.val).1.1 : ℝ) • sub10ToSpatialOp ⟨_, hk⟩ else 0) := by
    rw [affineVFEvolChar_add, affineVFEvolChar_smul, affineVFEvolChar_smul,
      ptGenTerm_sub10_second_zero a b, Int.cast_zero, zero_smul, add_zero]
    rcases ptGenTerm_sub10_first_lt a b with hc0 | hlt
    · simp [hc0, neg_zero]
    · have hev : affineVFEvolChar (ptGen (ptGenTerm a.val b.val).1.2) =
          opToJetChar (ptSub10EvolOp ⟨(ptGenTerm a.val b.val).1.2.val, hlt⟩) :=
        affineVFEvolChar_ptGen_sub10 ⟨_, hlt⟩
      simp only [hlt, ↓reduceDIte]
      rw [hev, ptSub10EvolOp, map_neg, smul_neg, ← map_smul, ← map_neg]
  split_ifs with hij hji
  · simp only [apply_dite evalWForm, evalWForm_smul, evalWForm_wformSub10, evalWForm_nil]
    simpa using hterm i j
  · simp only [apply_dite evalWForm, evalWForm_smul, evalWForm_wformSub10, evalWForm_nil,
      Int.cast_neg, neg_smul]
    rw [affineVFEvolChar_neg, hterm j i, ← map_neg, neg_neg]
    exact congrArg opToJetChar (by split_ifs <;> simp)
  · simp [affineVFEvolChar, neg_zero]

/-! ### 5. First- and Second-Order Recursion Dependencies -/

/-- First-order dependency `R_4 = -R_1 R_8 + R_2 R_6`. -/
theorem recOp_three_eq : recOp 3 = -recOp 0 * recOp 7 + recOp 1 * recOp 5 := by
  have h : wformRec 3 = wformAdd (wformSmul (-1) (wformMul (wformRec 0) (wformRec 7)))
      (wformMul (wformRec 1) (wformRec 5)) := by decide
  simpa [neg_one_smul] using congrArg evalWForm h

/-- First-order dependency `R_5 = -R_1 R_9 + R_3 R_6`. -/
theorem recOp_four_eq : recOp 4 = -recOp 0 * recOp 8 + recOp 2 * recOp 5 := by
  have h : wformRec 4 = wformAdd (wformSmul (-1) (wformMul (wformRec 0) (wformRec 8)))
      (wformMul (wformRec 2) (wformRec 5)) := by decide
  simpa [neg_one_smul] using congrArg evalWForm h

/-- First-order dependency `R_7 = -R_2 R_9 + R_3 R_8`. -/
theorem recOp_six_eq : recOp 6 = -recOp 1 * recOp 8 + recOp 2 * recOp 7 := by
  have h : wformRec 6 = wformAdd (wformSmul (-1) (wformMul (wformRec 1) (wformRec 8)))
      (wformMul (wformRec 2) (wformRec 7)) := by decide
  simpa [neg_one_smul] using congrArg evalWForm h

/-- Second-order dependency `R_3 R_4 = R_2 R_5 - R_1 R_7`. -/
theorem recOp_two_mul_three_eq : recOp 2 * recOp 3 = recOp 1 * recOp 4 - recOp 0 * recOp 6 := by
  have h : wformMul (wformRec 2) (wformRec 3) =
      wformSub (wformMul (wformRec 1) (wformRec 4)) (wformMul (wformRec 0) (wformRec 6)) := by
    decide
  simpa using congrArg evalWForm h

/-- Second-order dependency `R_6 R_7 = R_5 R_8 - R_4 R_9`. -/
theorem recOp_five_mul_six_eq : recOp 5 * recOp 6 = recOp 4 * recOp 7 - recOp 3 * recOp 8 := by
  have h : wformMul (wformRec 5) (wformRec 6) =
      wformSub (wformMul (wformRec 4) (wformRec 7)) (wformMul (wformRec 3) (wformRec 8)) := by
    decide
  simpa using congrArg evalWForm h

end Papers.arxiv_1712_02117
