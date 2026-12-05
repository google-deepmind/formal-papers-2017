module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Tang, Ting Yao, Shixin Zhu,
   Xiaoshan Kai, "A family of constacyclic codes over $\mathbb{F}_{2^{m}}+u\mathbb{F}_{2^{m}}$
   and its application to quantum codes", arXiv:1712.02081 (v2),
   https://arxiv.org/abs/1712.02081. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1712_02081.ConstacyclicGray
public import Papers.arxiv_1712_02081.FieldF4
public import Papers.arxiv_1712_02081.PolyDualCRT

/-!
# Computable Polynomial Arithmetic and Weight Bounds for `Example 6.6`

Computable arithmetic over $\mathbb{F}_4$ (`Fin 4` encoding) and $\mathbb{F}_4 + u\mathbb{F}_4$
(`Fin 4 × Fin 4` encoding), Horner remainder checks for polynomial divisibility, Lee-to-Hamming
weight lower bounds, and cyclic-gap meet-in-the-middle distance checks used in `Example 6.6` of
`arXiv:1712.02081v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1712_02081.f4OfCode`, `Papers.arxiv_1712_02081.dnOfCode`,
  `Papers.arxiv_1712_02081.evalList4`, `Papers.arxiv_1712_02081.evalListDN`,
  `Papers.arxiv_1712_02081.evalList4_mul`, `Papers.arxiv_1712_02081.evalListDN_mul`,
  `Papers.arxiv_1712_02081.evalList4_prod`, `Papers.arxiv_1712_02081.evalListDN_prod`.
* `Papers.arxiv_1712_02081.dvd_evalList4_of_hornerRem4`,
  `Papers.arxiv_1712_02081.dvd_evalListDN_of_hornerRemDN`.
* `Papers.arxiv_1712_02081.hammingNorm_fst_le_leeWeight`,
  `Papers.arxiv_1712_02081.two_mul_hammingNorm_snd_le_leeWeight`,
  `Papers.arxiv_1712_02081.leeMinDist_ge_five_of_hamming_bounds`.

## Source correspondence

Computational infrastructure supporting `main.tex`
(`arXiv:1712.02081v2`), Example 6.6.
-/

public section

namespace Papers.arxiv_1712_02081

open Finset Module Polynomial

/-! ### 1. Computable $\mathbb{F}_4$ and $\mathbb{F}_4 + u\mathbb{F}_4$ Encodings -/

section ComputableF4

/-- Decodes `0 ↦ 0`, `1 ↦ 1`, `2 ↦ ω`, `3 ↦ ω^2` into `F4`. -/
@[expose] noncomputable def f4OfCode (a : Fin 4) : F4 :=
  match a.1 with
  | 0 => 0
  | 1 => 1
  | 2 => omegaF4
  | _ => omegaF4 ^ 2

/-- Bitwise XOR addition on `Fin 4` representing `F4` addition. -/
@[expose] def f4Add (a b : Fin 4) : Fin 4 :=
  ⟨a.1 ^^^ b.1, by fin_cases a <;> fin_cases b <;> decide⟩

/-- Multiplication on `Fin 4` representing `F4` multiplication. -/
@[expose] def f4Mul (a b : Fin 4) : Fin 4 :=
  if a.1 == 0 || b.1 == 0 then 0
  else if a.1 == 1 then b
  else if b.1 == 1 then a
  else if a.1 == 2 then (if b.1 == 2 then 3 else 1)
  else (if b.1 == 3 then 2 else 1)

theorem f4OfCode_zero : f4OfCode 0 = 0 := rfl

theorem f4OfCode_one : f4OfCode 1 = 1 := rfl

theorem f4Add_val (a b : Fin 4) : (f4Add a b).1 = a.1 ^^^ b.1 := rfl

theorem f4Mul_one_left (a : Fin 4) : f4Mul 1 a = a := by
  fin_cases a <;> decide

private lemma one_ne_omegaF4 : (1 : F4) ≠ omegaF4 := by
  intro h
  have := omegaF4_spec
  rw [← h, one_pow, add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
  exact one_ne_zero this

private lemma one_ne_omegaF4_sq : (1 : F4) ≠ omegaF4 ^ 2 := by
  intro h
  have := omegaF4_add_omegaF4_sq
  rw [← h, add_comm] at this
  have h0 : omegaF4 = 0 := by
    have h' := congrArg (fun x ↦ x + 1) this
    rwa [add_right_comm, CharTwo.add_self_eq_zero, zero_add] at h'
  exact omegaF4_ne_zero h0

private lemma omegaF4_ne_omegaF4_sq : omegaF4 ≠ omegaF4 ^ 2 := by
  intro h
  have := omegaF4_add_omegaF4_sq
  rw [← h, CharTwo.add_self_eq_zero] at this
  exact zero_ne_one this

theorem f4OfCode_injective : Function.Injective f4OfCode := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exfalso
  · exact one_ne_zero hab.symm
  · exact omegaF4_ne_zero hab.symm
  · exact omegaF4_sq_ne_zero hab.symm
  · exact one_ne_zero hab
  · exact one_ne_omegaF4 hab
  · exact one_ne_omegaF4_sq hab
  · exact omegaF4_ne_zero hab
  · exact one_ne_omegaF4 hab.symm
  · exact omegaF4_ne_omegaF4_sq hab
  · exact omegaF4_sq_ne_zero hab
  · exact one_ne_omegaF4_sq hab.symm
  · exact omegaF4_ne_omegaF4_sq hab.symm

theorem f4OfCode_surjective : Function.Surjective f4OfCode := by
  classical
  have _ : Fintype F4 := Fintype.ofFinite F4
  have hcard : Fintype.card (Fin 4) = Fintype.card F4 := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_F4]
  exact (Fintype.bijective_iff_injective_and_card f4OfCode).mpr
    ⟨f4OfCode_injective, hcard⟩ |>.2

theorem f4OfCode_add (a b : Fin 4) : f4OfCode (f4Add a b) = f4OfCode a + f4OfCode b := by
  fin_cases a <;> fin_cases b <;>
    simp only [f4OfCode, f4Add, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceFinMk,
      Nat.reduceXor, omegaF4_sq, add_zero, zero_add, CharTwo.add_self_eq_zero] <;>
    first
    | exact add_comm _ _
    | (rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero])
    | (rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add])
    | (rw [add_assoc, CharTwo.add_self_eq_zero, add_zero])
    | (rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add])

theorem f4OfCode_mul (a b : Fin 4) : f4OfCode (f4Mul a b) = f4OfCode a * f4OfCode b := by
  fin_cases a <;> fin_cases b <;>
    simp [f4OfCode, f4Mul, omegaF4_mul_self, omegaF4_mul_add_one, add_one_mul_omegaF4,
      add_one_mul_self_F4]

/-- Decodes `(r, q) : Fin 4 × Fin 4` into `DualNumber F4`. -/
@[expose] noncomputable def dnOfCode (x : Fin 4 × Fin 4) : DualNumber F4 :=
  TrivSqZeroExt.inl (f4OfCode x.1) + TrivSqZeroExt.inr (f4OfCode x.2)

/-- Addition on `Fin 4 × Fin 4` representing `DualNumber F4` addition. -/
@[expose] def dnAdd (x y : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  (f4Add x.1 y.1, f4Add x.2 y.2)

/-- Multiplication on `Fin 4 × Fin 4` representing `DualNumber F4` multiplication. -/
@[expose] def dnMul (x y : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  (f4Mul x.1 y.1, f4Add (f4Mul x.1 y.2) (f4Mul x.2 y.1))

theorem dnOfCode_zero : dnOfCode (0, 0) = 0 := by
  simp [dnOfCode, f4OfCode_zero]

theorem dnOfCode_one : dnOfCode (1, 0) = 1 := by
  simp [dnOfCode, f4OfCode_one, f4OfCode_zero]

theorem dnOfCode_onePlusU : dnOfCode (1, 1) = onePlusU F4 := by
  ext <;> simp [dnOfCode, f4OfCode_one, onePlusU_def]

theorem dnOfCode_add (x y : Fin 4 × Fin 4) :
    dnOfCode (dnAdd x y) = dnOfCode x + dnOfCode y := by
  ext <;> simp [dnOfCode, dnAdd, f4OfCode_add]

theorem dnOfCode_mul (x y : Fin 4 × Fin 4) :
    dnOfCode (dnMul x y) = dnOfCode x * dnOfCode y := by
  ext
  · simp [dnOfCode, dnMul, f4OfCode_mul]
  · simp [dnOfCode, dnMul, f4OfCode_add, f4OfCode_mul, add_comm]

theorem dnOfCode_injective : Function.Injective dnOfCode := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 := congrArg TrivSqZeroExt.fst h
  have h2 := congrArg TrivSqZeroExt.snd h
  simp only [dnOfCode, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
    add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
    zero_add] at h1 h2
  exact Prod.ext (f4OfCode_injective h1) (f4OfCode_injective h2)

end ComputableF4

/-! ### 2. Computable Polynomials over `Fin 4` and `Fin 4 × Fin 4` -/

section ComputablePoly

/-- Evaluates a low-degree-first coefficient list over `Fin 4` into `F4[X]`. -/
@[expose] noncomputable def evalList4 : List (Fin 4) → F4[X]
  | [] => 0
  | c :: cs => Polynomial.C (f4OfCode c) + Polynomial.X * evalList4 cs

/-- Adds two coefficient lists over `Fin 4`. -/
@[expose] def addList4 : List (Fin 4) → List (Fin 4) → List (Fin 4)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => f4Add a b :: addList4 p q

/-- Scales a coefficient list over `Fin 4`. -/
@[expose] def scaleList4 (s : Fin 4) : List (Fin 4) → List (Fin 4)
  | [] => []
  | a :: p => f4Mul s a :: scaleList4 s p

/-- Multiplies two coefficient lists over `Fin 4`. -/
@[expose] def mulList4 : List (Fin 4) → List (Fin 4) → List (Fin 4)
  | [], _ => []
  | a :: p, q => addList4 (scaleList4 a q) (0 :: mulList4 p q)

/-- Product of a list of coefficient lists over `Fin 4`. -/
@[expose] def prodList4 (ps : List (List (Fin 4))) : List (Fin 4) :=
  ps.foldl mulList4 [1]

/-- Strips trailing zero coefficients from a list over `Fin 4`. -/
@[expose] def trimList4 (p : List (Fin 4)) : List (Fin 4) :=
  p.reverse.dropWhile (· == 0) |>.reverse

@[simp] theorem evalList4_nil : evalList4 [] = 0 := rfl

@[simp] theorem evalList4_cons (c : Fin 4) (cs : List (Fin 4)) :
    evalList4 (c :: cs) = Polynomial.C (f4OfCode c) + Polynomial.X * evalList4 cs := rfl

@[simp] theorem addList4_nil_left (q : List (Fin 4)) : addList4 [] q = q := rfl

@[simp] theorem addList4_nil_right (p : List (Fin 4)) : addList4 p [] = p := by
  cases p <;> rfl

@[simp] theorem addList4_cons (a b : Fin 4) (p q : List (Fin 4)) :
    addList4 (a :: p) (b :: q) = f4Add a b :: addList4 p q := rfl

theorem addList4_length (p q : List (Fin 4)) :
    (addList4 p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp
  | cons a p ih => cases q <;> simp [ih]

@[simp] theorem scaleList4_nil (s : Fin 4) : scaleList4 s [] = [] := rfl

@[simp] theorem scaleList4_cons (s a : Fin 4) (p : List (Fin 4)) :
    scaleList4 s (a :: p) = f4Mul s a :: scaleList4 s p := rfl

theorem scaleList4_length (s : Fin 4) (p : List (Fin 4)) :
    (scaleList4 s p).length = p.length := by
  induction p <;> simp [*]

theorem scaleList4_one (p : List (Fin 4)) : scaleList4 1 p = p := by
  induction p with
  | nil => simp
  | cons c cs ih => simp [f4Mul_one_left, ih]

theorem evalList4_add (p q : List (Fin 4)) :
    evalList4 (addList4 p q) = evalList4 p + evalList4 q := by
  induction p generalizing q with
  | nil => cases q <;> simp [addList4, evalList4]
  | cons a p ih =>
    cases q with
    | nil => simp [addList4, evalList4]
    | cons b q =>
      simp only [addList4, evalList4_cons, f4OfCode_add, map_add, ih]
      ring

theorem evalList4_scale (s : Fin 4) (p : List (Fin 4)) :
    evalList4 (scaleList4 s p) = Polynomial.C (f4OfCode s) * evalList4 p := by
  induction p with
  | nil => simp [scaleList4, evalList4]
  | cons a p ih =>
    simp only [scaleList4, evalList4_cons, f4OfCode_mul, map_mul, ih]
    ring

theorem evalList4_mul (p q : List (Fin 4)) :
    evalList4 (mulList4 p q) = evalList4 p * evalList4 q := by
  induction p with
  | nil => simp [mulList4, evalList4]
  | cons a p ih =>
    simp only [mulList4, evalList4_add, evalList4_scale, evalList4_cons, f4OfCode_zero, map_zero,
      zero_add, ih]
    ring

private lemma evalList4_foldl_mul (init : List (Fin 4)) (ps : List (List (Fin 4))) :
    evalList4 (ps.foldl mulList4 init) = evalList4 init * (ps.map evalList4).prod := by
  induction ps generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, evalList4_mul, mul_assoc]

theorem evalList4_prod (ps : List (List (Fin 4))) :
    evalList4 (prodList4 ps) = (ps.map evalList4).prod := by
  rw [prodList4, evalList4_foldl_mul]
  have h1 : evalList4 [1] = 1 := by simp [evalList4, f4OfCode_one]
  rw [h1, one_mul]

private lemma trimList4_aux (p : List (Fin 4)) :
    evalList4 (p.dropWhile (· == 0)).reverse = evalList4 p.reverse := by
  induction p with
  | nil => simp
  | cons a p ih =>
    by_cases ha : a = 0
    · subst ha
      simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.reverse_cons]
      have happend : ∀ (xs : List (Fin 4)),
          evalList4 (xs ++ [0]) = evalList4 xs := by
        intro xs
        induction xs with
        | nil => simp [evalList4, f4OfCode_zero]
        | cons x xs ihx => simp [evalList4, ihx]
      rw [happend, ih]
    · have hb : (a == 0) = false := beq_false_of_ne ha
      simp [hb]

theorem evalList4_trim (p : List (Fin 4)) : evalList4 (trimList4 p) = evalList4 p := by
  simpa [trimList4] using trimList4_aux p.reverse

/-- Evaluates a low-degree-first coefficient list over `Fin 4 × Fin 4` into `(DualNumber F4)[X]`. -/
@[expose] noncomputable def evalListDN : List (Fin 4 × Fin 4) → (DualNumber F4)[X]
  | [] => 0
  | c :: cs => Polynomial.C (dnOfCode c) + Polynomial.X * evalListDN cs

/-- Adds two coefficient lists over `Fin 4 × Fin 4`. -/
@[expose] def addListDN : List (Fin 4 × Fin 4) → List (Fin 4 × Fin 4) → List (Fin 4 × Fin 4)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => dnAdd a b :: addListDN p q

/-- Scales a coefficient list over `Fin 4 × Fin 4`. -/
@[expose] def scaleListDN (s : Fin 4 × Fin 4) : List (Fin 4 × Fin 4) → List (Fin 4 × Fin 4)
  | [] => []
  | a :: p => dnMul s a :: scaleListDN s p

/-- Multiplies two coefficient lists over `Fin 4 × Fin 4`. -/
@[expose] def mulListDN : List (Fin 4 × Fin 4) → List (Fin 4 × Fin 4) → List (Fin 4 × Fin 4)
  | [], _ => []
  | a :: p, q => addListDN (scaleListDN a q) ((0, 0) :: mulListDN p q)

/-- Product of a list of coefficient lists over `Fin 4 × Fin 4`. -/
@[expose] def prodListDN (ps : List (List (Fin 4 × Fin 4))) : List (Fin 4 × Fin 4) :=
  ps.foldl mulListDN [(1, 0)]

/-- Strips trailing zero coefficients from a list over `Fin 4 × Fin 4`. -/
@[expose] def trimListDN (p : List (Fin 4 × Fin 4)) : List (Fin 4 × Fin 4) :=
  p.reverse.dropWhile (· == (0, 0)) |>.reverse

theorem evalListDN_add (p q : List (Fin 4 × Fin 4)) :
    evalListDN (addListDN p q) = evalListDN p + evalListDN q := by
  induction p generalizing q with
  | nil => cases q <;> simp [addListDN, evalListDN]
  | cons a p ih =>
    cases q with
    | nil => simp [addListDN, evalListDN]
    | cons b q =>
      simp only [addListDN, evalListDN, dnOfCode_add, map_add, ih]; ring

theorem evalListDN_scale (s : Fin 4 × Fin 4) (p : List (Fin 4 × Fin 4)) :
    evalListDN (scaleListDN s p) = Polynomial.C (dnOfCode s) * evalListDN p := by
  induction p with
  | nil => simp [scaleListDN, evalListDN]
  | cons a p ih =>
    simp only [scaleListDN, evalListDN, dnOfCode_mul, map_mul, ih]; ring

theorem evalListDN_mul (p q : List (Fin 4 × Fin 4)) :
    evalListDN (mulListDN p q) = evalListDN p * evalListDN q := by
  induction p with
  | nil => simp [mulListDN, evalListDN]
  | cons a p ih =>
    simp only [mulListDN, evalListDN_add, evalListDN_scale, evalListDN, dnOfCode_zero, map_zero,
      zero_add, ih]
    ring

private lemma evalListDN_foldl_mul (init : List (Fin 4 × Fin 4))
    (ps : List (List (Fin 4 × Fin 4))) :
    evalListDN (ps.foldl mulListDN init) = evalListDN init * (ps.map evalListDN).prod := by
  induction ps generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, evalListDN_mul, mul_assoc]

theorem evalListDN_prod (ps : List (List (Fin 4 × Fin 4))) :
    evalListDN (prodListDN ps) = (ps.map evalListDN).prod := by
  rw [prodListDN, evalListDN_foldl_mul]
  have h1 : evalListDN [(1, 0)] = 1 := by simp [evalListDN, dnOfCode_one]
  rw [h1, one_mul]

private lemma trimListDN_aux (p : List (Fin 4 × Fin 4)) :
    evalListDN (p.dropWhile (· == (0, 0))).reverse = evalListDN p.reverse := by
  induction p with
  | nil => simp
  | cons a p ih =>
    by_cases ha : a = (0, 0)
    · subst ha
      simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.reverse_cons]
      have happend : ∀ (xs : List (Fin 4 × Fin 4)),
          evalListDN (xs ++ [(0, 0)]) = evalListDN xs := by
        intro xs
        induction xs with
        | nil => simp [evalListDN, dnOfCode_zero]
        | cons x xs ihx => simp [evalListDN, ihx]
      rw [happend, ih]
    · have hb : (a == (0, 0)) = false := beq_false_of_ne ha
      simp [hb]

theorem evalListDN_trim (p : List (Fin 4 × Fin 4)) :
    evalListDN (trimListDN p) = evalListDN p := by
  simpa [trimListDN] using trimListDN_aux p.reverse

theorem evalList4_X_pow_sub_one (n : ℕ) :
    evalList4 (1 :: List.replicate (n - 1) 0 ++ [1]) =
      if 0 < n then (Polynomial.X ^ n - 1 : F4[X]) else 1 + Polynomial.X := by
  split_ifs with hn
  · have hsum : ∀ (k : ℕ) (r : List (Fin 4)),
        evalList4 (List.replicate k 0 ++ r) = Polynomial.X ^ k * evalList4 r := by
      intro k r
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [List.replicate_succ, List.cons_append, evalList4, f4OfCode_zero, map_zero,
          zero_add, ih, pow_succ']; ring
    have heq : evalList4 (1 :: List.replicate (n - 1) 0 ++ [1]) = 1 + Polynomial.X ^ n := by
      rw [List.cons_append]
      simp only [evalList4, f4OfCode_one, map_one, hsum, mul_zero, add_zero, mul_one]
      rw [← pow_succ', Nat.sub_add_cancel hn, add_comm]
    rw [heq, CharTwo.sub_eq_add, add_comm]
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    simp [evalList4, f4OfCode_one]

theorem evalListDN_X_pow_sub_onePlusU (n : ℕ) (hn : 0 < n) :
    evalListDN ((1, 1) :: List.replicate (n - 1) (0, 0) ++ [(1, 0)]) =
      (Polynomial.X ^ n - Polynomial.C (onePlusU F4) : (DualNumber F4)[X]) := by
  have _ : CharP (DualNumber F4) 2 := charP_two_dualNumber F4
  have hsum : ∀ (k : ℕ) (r : List (Fin 4 × Fin 4)),
      evalListDN (List.replicate k (0, 0) ++ r) = Polynomial.X ^ k * evalListDN r := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, evalListDN, dnOfCode_zero, map_zero,
        zero_add, ih, pow_succ']; ring
  rw [List.cons_append]
  simp only [evalListDN, dnOfCode_onePlusU, hsum, dnOfCode_one, map_one, mul_zero, add_zero,
    mul_one]
  rw [← pow_succ', Nat.sub_add_cancel hn, poly_dualNumber_sub_eq_add, add_comm]

end ComputablePoly

/-! ### 3. Horner Remainder Divisibility -/

section HornerDivisibility

/-- One Horner reduction step of `c + X * acc` modulo a monic polynomial `t ++ [1]` over
`Fin 4`. -/
@[expose] def stepRem4 (t acc : List (Fin 4)) (c : Fin 4) : List (Fin 4) :=
  let top := acc.getLastD 0
  let shifted := c :: acc.dropLast
  addList4 shifted (scaleList4 top t)

/-- Horner remainder of `p` modulo monic `t ++ [1]` over `Fin 4`. -/
@[expose] def hornerRem4 (t p : List (Fin 4)) : List (Fin 4) :=
  p.foldr (fun c acc ↦ stepRem4 t acc c) (List.replicate t.length 0)

theorem evalList4_append (as bs : List (Fin 4)) :
    evalList4 (as ++ bs) = evalList4 as + Polynomial.X ^ as.length * evalList4 bs := by
  induction as with
  | nil => simp [evalList4]
  | cons a as ih =>
    simp only [List.cons_append, evalList4_cons, List.length_cons, ih, pow_succ']; ring

private lemma evalList4_dropLast_add_top {k : ℕ} (acc : List (Fin 4)) (hlen : acc.length = k)
    (hk : 0 < k) :
    evalList4 acc =
      evalList4 acc.dropLast +
        Polynomial.C (f4OfCode (acc.getLastD 0)) * Polynomial.X ^ (k - 1) := by
  induction acc using List.reverseRecOn generalizing k with
  | nil => simp at hlen; omega
  | append_singleton xs x _ =>
    rw [List.length_append, List.length_singleton] at hlen
    have hxs : xs.length = k - 1 := by omega
    rw [List.dropLast_concat, List.getLastD_concat, evalList4_append xs [x], hxs]
    simp only [evalList4, mul_zero, add_zero]
    ring

theorem stepRem4_length {t acc : List (Fin 4)} {c : Fin 4}
    (hlen : acc.length = t.length) (ht : 0 < t.length) :
    (stepRem4 t acc c).length = t.length := by
  rw [stepRem4, addList4_length, scaleList4_length, List.length_cons, List.length_dropLast, hlen]
  omega

theorem evalList4_stepRem4 (t acc : List (Fin 4)) (c : Fin 4)
    (hlen : acc.length = t.length) (ht : 0 < t.length) :
    Polynomial.C (f4OfCode c) + Polynomial.X * evalList4 acc =
      Polynomial.C (f4OfCode (acc.getLastD 0)) * evalList4 (t ++ [1]) +
        evalList4 (stepRem4 t acc c) := by
  have hdiv : evalList4 (t ++ [1]) = evalList4 t + Polynomial.X ^ t.length := by
    rw [evalList4_append]; simp [evalList4, f4OfCode_one]
  have hacc := evalList4_dropLast_add_top acc hlen ht
  rw [stepRem4, evalList4_add, evalList4_scale, evalList4_cons, hdiv, hacc]
  have hpow : (Polynomial.X : F4[X]) * Polynomial.X ^ (t.length - 1) =
      Polynomial.X ^ t.length := by
    rw [← pow_succ', Nat.sub_add_cancel ht]
  have htwo : ∀ p : F4[X], p + p = 0 := CharTwo.add_self_eq_zero
  calc Polynomial.C (f4OfCode c) +
        Polynomial.X * (evalList4 acc.dropLast +
          Polynomial.C (f4OfCode (acc.getLastD 0)) * Polynomial.X ^ (t.length - 1))
      = (Polynomial.C (f4OfCode (acc.getLastD 0)) * evalList4 t +
          Polynomial.C (f4OfCode (acc.getLastD 0)) * evalList4 t) +
        (Polynomial.C (f4OfCode c) + Polynomial.X * evalList4 acc.dropLast +
          Polynomial.C (f4OfCode (acc.getLastD 0)) *
            (Polynomial.X * Polynomial.X ^ (t.length - 1))) := by
        rw [htwo, zero_add]; ring
    _ = _ := by rw [hpow]; ring

theorem dvd_evalList4_of_hornerRem4 (t p : List (Fin 4)) (ht : 0 < t.length)
    (hrem : hornerRem4 t p = List.replicate t.length 0) :
    evalList4 (t ++ [1]) ∣ evalList4 p := by
  have haux : ∀ xs : List (Fin 4),
      (xs.foldr (fun c acc ↦ stepRem4 t acc c) (List.replicate t.length 0)).length = t.length ∧
      ∃ q : F4[X], evalList4 xs =
        q * evalList4 (t ++ [1]) +
          evalList4 (xs.foldr (fun c acc ↦ stepRem4 t acc c) (List.replicate t.length 0)) := by
    intro xs
    induction xs with
    | nil =>
      refine ⟨List.length_replicate, 0, ?_⟩
      have h0 : ∀ k : ℕ, evalList4 (List.replicate k 0) = 0 := by
        intro k; induction k <;> simp [List.replicate_succ, f4OfCode_zero, *]
      simp [h0]
    | cons c xs ih =>
      rcases ih with ⟨hlen, q, hq⟩
      let acc := xs.foldr (fun c acc ↦ stepRem4 t acc c) (List.replicate t.length 0)
      refine ⟨stepRem4_length hlen ht, q * Polynomial.X + Polynomial.C (f4OfCode (acc.getLastD 0)),
        ?_⟩
      simp only [List.foldr_cons, evalList4_cons]
      have hq' : evalList4 xs = q * evalList4 (t ++ [1]) + evalList4 acc := hq
      have hstep := evalList4_stepRem4 t acc c hlen ht
      calc Polynomial.C (f4OfCode c) + Polynomial.X * evalList4 xs
          = Polynomial.X * q * evalList4 (t ++ [1]) +
              (Polynomial.C (f4OfCode c) + Polynomial.X * evalList4 acc) := by rw [hq']; ring
        _ = (q * Polynomial.X + Polynomial.C (f4OfCode (acc.getLastD 0))) *
              evalList4 (t ++ [1]) +
            evalList4 (stepRem4 t acc c) := by rw [hstep]; ring
  rcases (haux p).2 with ⟨q, hq⟩
  have h0 : ∀ k : ℕ, evalList4 (List.replicate k 0) = 0 := by
    intro k; induction k <;> simp [List.replicate_succ, f4OfCode_zero, *]
  rw [hornerRem4] at hrem
  rw [hrem, h0, add_zero] at hq
  exact ⟨q, hq.trans (mul_comm _ _)⟩

/-- One Horner reduction step modulo monic `t ++ [(1, 0)]` over `Fin 4 × Fin 4`. -/
@[expose] def stepRemDN (t acc : List (Fin 4 × Fin 4)) (c : Fin 4 × Fin 4) :
    List (Fin 4 × Fin 4) :=
  let top := acc.getLastD (0, 0)
  let shifted := c :: acc.dropLast
  addListDN shifted (scaleListDN top t)

/-- Horner remainder of `p` modulo monic `t ++ [(1, 0)]` over `Fin 4 × Fin 4`. -/
@[expose] def hornerRemDN (t p : List (Fin 4 × Fin 4)) : List (Fin 4 × Fin 4) :=
  p.foldr (fun c acc ↦ stepRemDN t acc c) (List.replicate t.length (0, 0))

private lemma evalListDN_append (as bs : List (Fin 4 × Fin 4)) :
    evalListDN (as ++ bs) = evalListDN as + Polynomial.X ^ as.length * evalListDN bs := by
  induction as with
  | nil => simp [evalListDN]
  | cons a as ih => simp only [List.cons_append, evalListDN, List.length_cons, ih, pow_succ']; ring

private lemma evalListDN_dropLast_add_top {k : ℕ} (acc : List (Fin 4 × Fin 4))
    (hlen : acc.length = k) (hk : 0 < k) :
    evalListDN acc =
      evalListDN acc.dropLast +
        Polynomial.C (dnOfCode (acc.getLastD (0, 0))) * Polynomial.X ^ (k - 1) := by
  induction acc using List.reverseRecOn generalizing k with
  | nil => simp at hlen; omega
  | append_singleton xs x _ =>
    rw [List.length_append, List.length_singleton] at hlen
    have hxs : xs.length = k - 1 := by omega
    rw [List.dropLast_concat, List.getLastD_concat, evalListDN_append xs [x], hxs]
    simp only [evalListDN, mul_zero, add_zero]
    ring

private lemma stepRemDN_length {t acc : List (Fin 4 × Fin 4)} {c : Fin 4 × Fin 4}
    (hlen : acc.length = t.length) (ht : 0 < t.length) :
    (stepRemDN t acc c).length = t.length := by
  have hadd : ∀ a b : List (Fin 4 × Fin 4), (addListDN a b).length = max a.length b.length := by
    intro a; induction a with
    | nil => intro b; cases b <;> simp [addListDN]
    | cons x a ih => intro b; cases b <;> simp [addListDN, ih]
  have hsc : ∀ (s : Fin 4 × Fin 4) (b : List (Fin 4 × Fin 4)),
      (scaleListDN s b).length = b.length := by
    intro s b; induction b <;> simp [scaleListDN, *]
  rw [stepRemDN, hadd, hsc, List.length_cons, List.length_dropLast, hlen]
  omega

private lemma evalListDN_stepRemDN (t acc : List (Fin 4 × Fin 4)) (c : Fin 4 × Fin 4)
    (hlen : acc.length = t.length) (ht : 0 < t.length) :
    Polynomial.C (dnOfCode c) + Polynomial.X * evalListDN acc =
      Polynomial.C (dnOfCode (acc.getLastD (0, 0))) * evalListDN (t ++ [(1, 0)]) +
        evalListDN (stepRemDN t acc c) := by
  have _ : CharP (DualNumber F4) 2 := charP_two_dualNumber F4
  have hdiv : evalListDN (t ++ [(1, 0)]) = evalListDN t + Polynomial.X ^ t.length := by
    rw [evalListDN_append]; simp [evalListDN, dnOfCode_one]
  have hacc := evalListDN_dropLast_add_top acc hlen ht
  rw [stepRemDN, evalListDN_add, evalListDN_scale, evalListDN, hdiv, hacc]
  have hpow : (Polynomial.X : (DualNumber F4)[X]) * Polynomial.X ^ (t.length - 1) =
      Polynomial.X ^ t.length := by
    rw [← pow_succ', Nat.sub_add_cancel ht]
  have htwo : ∀ p : (DualNumber F4)[X], p + p = 0 := CharTwo.add_self_eq_zero
  calc Polynomial.C (dnOfCode c) +
        Polynomial.X * (evalListDN acc.dropLast +
          Polynomial.C (dnOfCode (acc.getLastD (0, 0))) * Polynomial.X ^ (t.length - 1))
      = (Polynomial.C (dnOfCode (acc.getLastD (0, 0))) * evalListDN t +
          Polynomial.C (dnOfCode (acc.getLastD (0, 0))) * evalListDN t) +
        (Polynomial.C (dnOfCode c) + Polynomial.X * evalListDN acc.dropLast +
          Polynomial.C (dnOfCode (acc.getLastD (0, 0))) *
            (Polynomial.X * Polynomial.X ^ (t.length - 1))) := by
        rw [htwo, zero_add]; ring
    _ = _ := by rw [hpow]; ring

theorem dvd_evalListDN_of_hornerRemDN (t p : List (Fin 4 × Fin 4)) (ht : 0 < t.length)
    (hrem : hornerRemDN t p = List.replicate t.length (0, 0)) :
    evalListDN (t ++ [(1, 0)]) ∣ evalListDN p := by
  have haux : ∀ xs : List (Fin 4 × Fin 4),
      (xs.foldr (fun c acc ↦ stepRemDN t acc c) (List.replicate t.length (0, 0))).length =
        t.length ∧
      ∃ q : (DualNumber F4)[X], evalListDN xs =
        q * evalListDN (t ++ [(1, 0)]) +
          evalListDN (xs.foldr (fun c acc ↦ stepRemDN t acc c)
            (List.replicate t.length (0, 0))) := by
    intro xs
    induction xs with
    | nil =>
      refine ⟨List.length_replicate, 0, ?_⟩
      have h0 : ∀ k : ℕ, evalListDN (List.replicate k (0, 0)) = 0 := by
        intro k; induction k <;> simp [List.replicate_succ, evalListDN, dnOfCode_zero, *]
      simp [evalListDN, h0]
    | cons c xs ih =>
      rcases ih with ⟨hlen, q, hq⟩
      let acc := xs.foldr (fun c acc ↦ stepRemDN t acc c) (List.replicate t.length (0, 0))
      refine ⟨stepRemDN_length hlen ht,
        q * Polynomial.X + Polynomial.C (dnOfCode (acc.getLastD (0, 0))), ?_⟩
      simp only [List.foldr_cons, evalListDN]
      have hq' : evalListDN xs = q * evalListDN (t ++ [(1, 0)]) + evalListDN acc := hq
      have hstep := evalListDN_stepRemDN t acc c hlen ht
      calc Polynomial.C (dnOfCode c) + Polynomial.X * evalListDN xs
          = Polynomial.X * q * evalListDN (t ++ [(1, 0)]) +
              (Polynomial.C (dnOfCode c) + Polynomial.X * evalListDN acc) := by rw [hq']; ring
        _ = (q * Polynomial.X + Polynomial.C (dnOfCode (acc.getLastD (0, 0)))) *
              evalListDN (t ++ [(1, 0)]) +
            evalListDN (stepRemDN t acc c) := by rw [hstep]; ring
  rcases (haux p).2 with ⟨q, hq⟩
  have h0 : ∀ k : ℕ, evalListDN (List.replicate k (0, 0)) = 0 := by
    intro k; induction k <;> simp [List.replicate_succ, evalListDN, dnOfCode_zero, *]
  rw [hornerRemDN] at hrem
  rw [hrem, h0, add_zero] at hq
  exact ⟨q, hq.trans (mul_comm _ _)⟩

end HornerDivisibility

/-! ### 4. Lee-Weight and Hamming-Weight Lower Bounds -/

section WeightBounds

private lemma hammingNorm_add_le {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    hammingNorm (u + v) ≤ hammingNorm u + hammingNorm v := by
  have htri := hammingDist_triangle (-u) 0 v
  simp only [hammingDist_eq_hammingNorm, neg_neg, neg_zero, zero_add, add_zero] at htri
  exact htri

private lemma hammingNorm_basisF4_fst_le_leeWeightElem (z : DualNumber F4) :
    hammingNorm (basisF4.equivFun z.fst) ≤ leeWeightElem basisF4 z := by
  have heq : z.fst = z.snd + (z.fst + z.snd) := by
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  conv_lhs => rw [heq, map_add]
  exact hammingNorm_add_le _ _

theorem hammingNorm_fst_le_leeWeight {n : ℕ} (c : Fin n → DualNumber F4) [DecidableEq F4] :
    hammingNorm (fun i ↦ (c i).fst) ≤ leeWeight basisF4 c := by
  rw [leeWeight_def]
  simp only [hammingNorm, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · have hpos : 0 < hammingNorm (basisF4.equivFun (c i).fst) := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      rw [hammingNorm_eq_zero] at h0
      exact hi (basisF4.equivFun.injective (by simpa using h0))
    exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos (hammingNorm_basisF4_fst_le_leeWeightElem (c i)))
  · exact Nat.zero_le _

theorem two_mul_hammingNorm_snd_le_leeWeight {n : ℕ} (c : Fin n → DualNumber F4) [DecidableEq F4]
    (hfst : ∀ i, (c i).fst = 0) :
    2 * hammingNorm (fun i ↦ (c i).snd) ≤ leeWeight basisF4 c := by
  rw [leeWeight_def]
  simp only [hammingNorm, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : leeWeightElem basisF4 (c i) = 2 * hammingNorm (basisF4.equivFun (c i).snd) := by
    rw [leeWeightElem_def, hfst i, zero_add, two_mul]
  rw [hle]
  split_ifs with hi
  · have hpos : 0 < hammingNorm (basisF4.equivFun (c i).snd) := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      rw [hammingNorm_eq_zero] at h0
      exact hi (basisF4.equivFun.injective (by simpa using h0))
    omega
  · simp

private lemma fstPoly_dvd_of_mem_constacyclicPolyCode {n : ℕ}
    {f g h : (DualNumber F4)[X]} (hfgh : f * g * h = Polynomial.X ^ n - Polynomial.C (onePlusU F4))
    {c : Fin n → DualNumber F4}
    (hc : c ∈ constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g)) :
    fstPoly (f * h) ∣ TauCeti.codewordToPoly (fun i ↦ (c i).fst) := by
  rw [mem_constacyclicPolyCode] at hc
  obtain ⟨a, z₁, hz₁, ha⟩ := Ideal.mem_span_insert.mp hc
  obtain ⟨b, z₂, hz₂, hb⟩ := Ideal.mem_span_insert.mp hz₁
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hz₂
  have hc_poly : TauCeti.codewordToPoly c =
      a * (f * h) + (b * (Polynomial.C DualNumber.eps * f * g) +
        d * (Polynomial.X ^ n - Polynomial.C (onePlusU F4))) := by
    simpa only [smul_eq_mul] using ha.trans (by rw [hb, hd, mul_comm _ d])
  have h1 := congrArg fstPoly hc_poly
  have hceps : fstPoly (Polynomial.C (DualNumber.eps : DualNumber F4)) = 0 := by simp
  simp only [map_add, map_mul, hceps, zero_mul, mul_zero, zero_add] at h1
  rw [← hfgh, map_mul, map_mul] at h1
  have hcw : fstPoly (TauCeti.codewordToPoly c) =
      TauCeti.codewordToPoly (fun i ↦ (c i).fst) := by
    ext k
    rw [coeff_fstPoly]
    by_cases hk : k < n
    · let ik : Fin n := ⟨k, hk⟩
      have hk1 : (TauCeti.codewordToPoly c).coeff k = c ik :=
        TauCeti.coeff_codewordToPoly c ik
      have hk2 : (TauCeti.codewordToPoly (fun i ↦ (c i).fst)).coeff k = (c ik).fst :=
        TauCeti.coeff_codewordToPoly (fun i ↦ (c i).fst) ik
      rw [hk1, hk2]
    · have hk' : n ≤ k := not_lt.mp hk
      rw [TauCeti.coeff_codewordToPoly_of_ge c hk',
        TauCeti.coeff_codewordToPoly_of_ge (fun i ↦ (c i).fst) hk']
      rfl
  rw [hcw] at h1
  rw [h1, map_mul]
  exact ⟨fstPoly a + fstPoly d * fstPoly g, by ring⟩

theorem sndPoly_dvd_of_fst_zero_mem_constacyclicPolyCode {n : ℕ}
    {f g h : (DualNumber F4)[X]} (hmf : f.Monic) (hmh : h.Monic)
    (hfgh : f * g * h = Polynomial.X ^ n - Polynomial.C (onePlusU F4))
    {c : Fin n → DualNumber F4}
    (hc : c ∈ constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g))
    (hfst : ∀ i, (c i).fst = 0) :
    fstPoly f ∣ TauCeti.codewordToPoly (fun i ↦ (c i).snd) := by
  rw [mem_constacyclicPolyCode] at hc
  obtain ⟨a, z₁, hz₁, ha⟩ := Ideal.mem_span_insert.mp hc
  obtain ⟨b, z₂, hz₂, hb⟩ := Ideal.mem_span_insert.mp hz₁
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hz₂
  have hc_poly : TauCeti.codewordToPoly c =
      a * (f * h) + (b * (Polynomial.C DualNumber.eps * f * g) +
        d * (Polynomial.X ^ n - Polynomial.C (onePlusU F4))) := by
    simpa only [smul_eq_mul] using ha.trans (by rw [hb, hd, mul_comm _ d])
  have h1 := congrArg fstPoly hc_poly
  have hceps : fstPoly (Polynomial.C (DualNumber.eps : DualNumber F4)) = 0 := by simp
  have hcw_fst : fstPoly (TauCeti.codewordToPoly c) = 0 := by
    ext k
    rw [coeff_fstPoly, Polynomial.coeff_zero]
    by_cases hk : k < n
    · rw [TauCeti.coeff_codewordToPoly c ⟨k, hk⟩, hfst ⟨k, hk⟩]
    · rw [TauCeti.coeff_codewordToPoly_of_ge c (not_lt.mp hk)]; rfl
  simp only [hcw_fst, map_add, map_mul, hceps, zero_mul, mul_zero, zero_add] at h1
  rw [← hfgh, map_mul, map_mul] at h1
  have ha_eq : fstPoly a = -fstPoly d * fstPoly g := by
    have hmul0 : (fstPoly a + fstPoly d * fstPoly g) * (fstPoly f * fstPoly h) = 0 := by
      linear_combination -h1
    have hsum0 : fstPoly a + fstPoly d * fstPoly g = 0 :=
      (mul_eq_zero.mp hmul0).resolve_right
        ((fstPoly_monic hmf).mul (fstPoly_monic hmh)).ne_zero
    linear_combination hsum0
  have h2 := congrArg sndPoly hc_poly
  rw [show b * (Polynomial.C DualNumber.eps * f * g) =
      Polynomial.C DualNumber.eps * (b * f * g) by ring, ← hfgh,
    sndPoly_add, sndPoly_add, sndPoly_C_eps_mul] at h2
  simp only [sndPoly_mul, map_mul, ha_eq] at h2
  have hcw_snd : sndPoly (TauCeti.codewordToPoly c) =
      TauCeti.codewordToPoly (fun i ↦ (c i).snd) := by
    ext k
    rw [coeff_sndPoly]
    by_cases hk : k < n
    · rw [TauCeti.coeff_codewordToPoly c ⟨k, hk⟩,
        TauCeti.coeff_codewordToPoly (fun i ↦ (c i).snd) ⟨k, hk⟩]
    · rw [TauCeti.coeff_codewordToPoly_of_ge c (not_lt.mp hk),
        TauCeti.coeff_codewordToPoly_of_ge (fun i ↦ (c i).snd) (not_lt.mp hk)]
      rfl
  rw [hcw_snd] at h2
  refine ⟨sndPoly a * fstPoly h + fstPoly b * fstPoly g +
      fstPoly d * sndPoly g * fstPoly h + sndPoly d * fstPoly g * fstPoly h, ?_⟩
  linear_combination h2

theorem leeMinDist_ge_five_of_hamming_bounds {n : ℕ}
    {f g h : (DualNumber F4)[X]} (hmf : f.Monic) (hmh : h.Monic) [DecidableEq F4]
    (hfgh : f * g * h = Polynomial.X ^ n - Polynomial.C (onePlusU F4))
    (hne_cw : ∃ c ∈ constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g),
      c ≠ 0)
    (hfst_bound : ∀ v : Fin n → F4, v ≠ 0 → fstPoly (f * h) ∣ TauCeti.codewordToPoly v →
      5 ≤ hammingNorm v)
    (hsnd_bound : ∀ v : Fin n → F4, v ≠ 0 → fstPoly f ∣ TauCeti.codewordToPoly v →
      3 ≤ hammingNorm v) :
    5 ≤ leeMinDist basisF4
      (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g) :
        Set (Fin n → DualNumber F4)) := by
  set C := constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g)
  rw [leeMinDist_eq_sInf_leeWeight]
  obtain ⟨c₀, hc₀, hc₀_ne⟩ := hne_cw
  refine le_csInf ⟨leeWeight basisF4 c₀, c₀, hc₀, hc₀_ne, rfl⟩ ?_
  rintro d ⟨c, hc, hc_ne, rfl⟩
  by_cases hfst0 : (fun i ↦ (c i).fst) = 0
  · have hfst_i : ∀ i, (c i).fst = 0 := fun i ↦ congrFun hfst0 i
    have hsnd_ne : (fun i ↦ (c i).snd) ≠ 0 := by
      intro h0
      apply hc_ne
      ext i
      · exact hfst_i i
      · exact congrFun h0 i
    have hdvd_snd := sndPoly_dvd_of_fst_zero_mem_constacyclicPolyCode hmf hmh hfgh hc hfst_i
    have h3 := hsnd_bound (fun i ↦ (c i).snd) hsnd_ne hdvd_snd
    have h2 := two_mul_hammingNorm_snd_le_leeWeight c hfst_i
    omega
  · have hdvd_fst := fstPoly_dvd_of_mem_constacyclicPolyCode hfgh hc
    have h5 := hfst_bound (fun i ↦ (c i).fst) hfst0 hdvd_fst
    exact le_trans h5 (hammingNorm_fst_le_leeWeight c)

end WeightBounds

end Papers.arxiv_1712_02081

