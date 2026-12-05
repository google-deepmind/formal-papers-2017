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

public import Papers.arxiv_1712_02081.Example66Poly
public import PaperLib.InformationTheory.Coding.CyclicCode

/-!
# Cyclic-Gap Meet-in-the-Middle Minimum Hamming Distance Checker for `Example 6.6`

Base-4 polynomial packing, precomputed remainder tables, 4-modulus Bloom filter checks, and
cyclic-shift / minimum-gap reduction proving `3 ≤ hammingNorm v` and `5 ≤ hammingNorm v` for
nonzero codewords in cyclic codes over $\mathbb{F}_4$ (`Example 6.6` of `arXiv:1712.02081v2`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1712_02081.packList4`, `Papers.arxiv_1712_02081.xPowRows`,
  `Papers.arxiv_1712_02081.checkMinHamming3`, `Papers.arxiv_1712_02081.checkMinHamming5`.
* `Papers.arxiv_1712_02081.min_hamming_ge_three_of_check`,
  `Papers.arxiv_1712_02081.min_hamming_ge_five_of_check`.

## Source correspondence

Computational verification supporting the minimum distance bounds `[85, 4^{154}, 5]` and
`[93, 4^{164} 2^{10}, 5]` in `main.tex` (`arXiv:1712.02081v2`),
Example 6.6.
-/

public section

namespace Papers.arxiv_1712_02081

open Finset Module Polynomial

/-! ### 1. Base-4 Packing and Precomputed Remainder Rows -/

section Base4Packing

/-- Encodes a low-degree-first list of `Fin 4` digits into a natural number in base `4`. -/
@[expose] def packList4 : List (Fin 4) → ℕ
  | [] => 0
  | c :: cs => c.1 + 4 * packList4 cs

private lemma testBit_add_four_mul_of_lt {c : ℕ} (hc : c < 4) (w k : ℕ) :
    (c + 4 * w).testBit k = if k < 2 then c.testBit k else w.testBit (k - 2) := by
  rcases k with _ | _ | k
  · have hm : (c + 4 * w) % 2 = c % 2 := by omega
    simp [Nat.testBit_zero, hm]
  · have hm : (c + 4 * w) / 2 % 2 = c / 2 % 2 := by omega
    simp [Nat.testBit_succ, Nat.testBit_zero, hm]
  · have hd : (c + 4 * w) / 2 / 2 = w := by omega
    simp [Nat.testBit_succ, hd]

private lemma xor_four_mul (a b : Fin 4) (u v : ℕ) :
    (a.1 ^^^ b.1) + 4 * (u ^^^ v) = (a.1 + 4 * u) ^^^ (b.1 + 4 * v) := by
  have hab : a.1 ^^^ b.1 < 4 := by fin_cases a <;> fin_cases b <;> decide
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  rw [Nat.testBit_xor, testBit_add_four_mul_of_lt hab, testBit_add_four_mul_of_lt a.isLt,
    testBit_add_four_mul_of_lt b.isLt]
  rcases k with _ | _ | k
  · simp only [show (0 : ℕ) < 2 by decide, ↓reduceIte]
    fin_cases a <;> fin_cases b <;> decide
  · simp only [show (1 : ℕ) < 2 by decide, ↓reduceIte]
    fin_cases a <;> fin_cases b <;> decide
  · simp [Nat.testBit_xor]

theorem packList4_addList4 (p q : List (Fin 4)) :
    packList4 (addList4 p q) = packList4 p ^^^ packList4 q := by
  induction p generalizing q with
  | nil => cases q <;> simp [packList4]
  | cons a p ih =>
    cases q with
    | nil => simp [packList4]
    | cons b q =>
      simp only [addList4_cons, packList4, f4Add_val, ih]
      exact xor_four_mul a b (packList4 p) (packList4 q)

theorem packList4_injective_of_length_eq {p q : List (Fin 4)}
    (hlen : p.length = q.length) (hpq : packList4 p = packList4 q) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a p ih =>
    cases q with
    | nil => simp at hlen
    | cons b q =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [packList4] at hpq
      have ha : a.1 = b.1 := by have := a.isLt; have := b.isLt; omega
      have hp' : packList4 p = packList4 q := by omega
      exact congrArg₂ List.cons (Fin.ext ha) (ih hlen hp')

private lemma coeff_evalList4 (p : List (Fin 4)) (i : ℕ) :
    (evalList4 p).coeff i = if h : i < p.length then f4OfCode p[i] else 0 := by
  induction p generalizing i with
  | nil => simp
  | cons c cs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [evalList4_cons, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, List.length_cons, Nat.add_lt_add_iff_right,
        List.getElem_cons_succ]

theorem evalList4_injective_of_length_eq {p q : List (Fin 4)}
    (hlen : p.length = q.length) (hpq : evalList4 p = evalList4 q) : p = q := by
  refine List.ext_getElem hlen fun i hi _ ↦ ?_
  have hc := congrArg (fun f : F4[X] ↦ f.coeff i) hpq
  rw [coeff_evalList4, coeff_evalList4] at hc
  have hi' : i < q.length := hlen ▸ hi
  simp only [hi, hi', ↓reduceDIte] at hc
  exact f4OfCode_injective hc

private lemma evalList4_replicate_zero (k : ℕ) :
    evalList4 (List.replicate k (0 : Fin 4)) = 0 := by
  induction k <;> simp [List.replicate_succ, f4OfCode_zero, *]

private lemma packList4_replicate_zero (k : ℕ) :
    packList4 (List.replicate k (0 : Fin 4)) = 0 := by
  induction k <;> simp [List.replicate_succ, packList4, *]

/-- Constant polynomial `1` padded to `t.length` digits. -/
@[expose] def unitList4 (t : List (Fin 4)) : List (Fin 4) :=
  1 :: List.replicate (t.length - 1) 0

private lemma unitList4_length {t : List (Fin 4)} (ht : 0 < t.length) :
    (unitList4 t).length = t.length := by
  simp only [unitList4, List.length_cons, List.length_replicate]; omega

private lemma evalList4_unitList4 (t : List (Fin 4)) : evalList4 (unitList4 t) = 1 := by
  simp [unitList4, evalList4_replicate_zero, f4OfCode_one]

private lemma packList4_unitList4 (t : List (Fin 4)) : packList4 (unitList4 t) = 1 := by
  simp [unitList4, packList4, packList4_replicate_zero]

/-- Precomputes packed `(1, ω, ω^2)` multiples of `X^j mod (t ++ [1])` for `k` steps starting at
`cur`. -/
@[expose] def xPowRowsAux (t cur : List (Fin 4)) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | k + 1 =>
    (packList4 cur, packList4 (scaleList4 2 cur), packList4 (scaleList4 3 cur)) ::
      xPowRowsAux t (stepRem4 t cur 0) k

/-- Precomputes packed `(1, ω, ω^2)` multiples of `X^j mod (t ++ [1])` for `0 ≤ j < n`. -/
@[expose] def xPowRows (t : List (Fin 4)) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  xPowRowsAux t (unitList4 t) n

/-- Selects the `Fin 4` scalar multiple (`1`, `2`, `3`) from a packed row triple. -/
@[expose] def rowPick (row : ℕ × ℕ × ℕ) (a : Fin 4) : ℕ :=
  match a.1 with
  | 1 => row.1
  | 2 => row.2.1
  | _ => row.2.2

private lemma xPowRowsAux_length (t cur : List (Fin 4)) (k : ℕ) :
    (xPowRowsAux t cur k).length = k := by
  induction k generalizing cur <;> simp [xPowRowsAux, *]

private lemma xPowRows_length (t : List (Fin 4)) (n : ℕ) : (xPowRows t n).length = n :=
  xPowRowsAux_length t _ n

private lemma stepRem4_zero_dvd (t cur : List (Fin 4)) (hlen : cur.length = t.length)
    (ht : 0 < t.length) {offset : ℕ}
    (hdvd : evalList4 (t ++ [1]) ∣ Polynomial.X ^ offset - evalList4 cur) :
    evalList4 (t ++ [1]) ∣ Polynomial.X ^ (offset + 1) - evalList4 (stepRem4 t cur 0) := by
  have hstep := evalList4_stepRem4 t cur 0 hlen ht
  rw [f4OfCode_zero, map_zero, zero_add] at hstep
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨Polynomial.X * q + Polynomial.C (f4OfCode (cur.getLastD 0)), ?_⟩
  have h1 : Polynomial.X ^ (offset + 1) - Polynomial.X * evalList4 cur =
      evalList4 (t ++ [1]) * (Polynomial.X * q) := by
    calc Polynomial.X ^ (offset + 1) - Polynomial.X * evalList4 cur
        = Polynomial.X * (Polynomial.X ^ offset - evalList4 cur) := by rw [pow_succ]; ring
      _ = evalList4 (t ++ [1]) * (Polynomial.X * q) := by rw [hq]; ring
  have h2 : Polynomial.X * evalList4 cur - evalList4 (stepRem4 t cur 0) =
      evalList4 (t ++ [1]) * Polynomial.C (f4OfCode (cur.getLastD 0)) := by
    rw [hstep, add_sub_cancel_right, mul_comm]
  calc Polynomial.X ^ (offset + 1) - evalList4 (stepRem4 t cur 0)
      = (Polynomial.X ^ (offset + 1) - Polynomial.X * evalList4 cur) +
          (Polynomial.X * evalList4 cur - evalList4 (stepRem4 t cur 0)) := by ring
    _ = evalList4 (t ++ [1]) * (Polynomial.X * q + Polynomial.C (f4OfCode (cur.getLastD 0))) := by
        rw [h1, h2, mul_add]

private lemma xPowRowsAux_spec (t cur : List (Fin 4)) (ht : 0 < t.length)
    (hlen : cur.length = t.length) (offset k j : ℕ) (hj : j < k)
    (hdvd : evalList4 (t ++ [1]) ∣ Polynomial.X ^ offset - evalList4 cur)
    (a : Fin 4) (ha : a ≠ 0) :
    ∃ l : List (Fin 4),
      l.length = t.length ∧
      (evalList4 (t ++ [1]) ∣
        Polynomial.C (f4OfCode a) * Polynomial.X ^ (offset + j) - evalList4 l) ∧
      ∀ row ∈ (xPowRowsAux t cur k)[j]?, packList4 l = rowPick row a := by
  induction k generalizing cur offset j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero =>
      refine ⟨scaleList4 a cur, (scaleList4_length a cur).trans hlen, ?_, ?_⟩
      · rw [add_zero, evalList4_scale, ← mul_sub]
        exact dvd_mul_of_dvd_right hdvd _
      · intro row hrow
        simp only [xPowRowsAux, List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at hrow
        subst hrow
        fin_cases a
        · exact absurd rfl ha
        · simp [rowPick, scaleList4_one]
        · simp [rowPick]
        · simp [rowPick]
    | succ j =>
      obtain ⟨l, hl_len, hl_dvd, hl_row⟩ := ih (stepRem4 t cur 0)
        (stepRem4_length hlen ht) (offset + 1) j (Nat.lt_of_succ_lt_succ hj)
        (stepRem4_zero_dvd t cur hlen ht hdvd)
      refine ⟨l, hl_len, ?_, ?_⟩
      · simpa only [add_assoc, Nat.add_comm 1 j] using hl_dvd
      · intro row hrow
        simp only [xPowRowsAux, List.getElem?_cons_succ] at hrow
        exact hl_row row hrow

private lemma xPowRows_spec (t : List (Fin 4)) (ht : 0 < t.length) {n j : ℕ} (hj : j < n)
    (a : Fin 4) (ha : a ≠ 0) :
    ∃ l : List (Fin 4),
      l.length = t.length ∧
      (evalList4 (t ++ [1]) ∣ Polynomial.C (f4OfCode a) * Polynomial.X ^ j - evalList4 l) ∧
      ∀ row ∈ (xPowRows t n)[j]?, packList4 l = rowPick row a := by
  have hdvd0 : evalList4 (t ++ [1]) ∣ Polynomial.X ^ 0 - evalList4 (unitList4 t) := by
    rw [pow_zero, evalList4_unitList4, sub_self]; exact dvd_zero _
  rw [xPowRows]
  simpa only [zero_add] using
    xPowRowsAux_spec t (unitList4 t) ht (unitList4_length ht) 0 n j hj hdvd0 a ha

end Base4Packing

/-! ### 2. 4-Modulus Bloom Filter and Distance Checkers -/

section DistanceCheckers

/-- Builds a bitmask of `x % m` residues for `x ∈ xs`. -/
@[expose] def mkBloomMask (m : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc x ↦ acc ||| (1 <<< (x % m))) 0

private lemma not_mem_of_testBit_mkBloomMask_false {m : ℕ} {xs : List ℕ} {v : ℕ}
    (hf : (mkBloomMask m xs).testBit (v % m) = false) : v ∉ xs := by
  have hmono : ∀ (ys : List ℕ) (acc : ℕ) (k : ℕ), acc.testBit k = true →
      (ys.foldl (fun a x ↦ a ||| (1 <<< (x % m))) acc).testBit k = true := by
    intro ys
    induction ys with
    | nil => intro acc k ha; exact ha
    | cons y ys ih =>
      intro acc k ha
      refine ih _ k ?_
      rw [Nat.testBit_or, ha, Bool.true_or]
  have hmem : ∀ (ys : List ℕ) (acc : ℕ), v ∈ ys →
      (ys.foldl (fun a x ↦ a ||| (1 <<< (x % m))) acc).testBit (v % m) = true := by
    intro ys
    induction ys with
    | nil => intro _ hv; cases hv
    | cons y ys ih =>
      intro acc hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · refine hmono ys _ _ ?_
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        simp
      · exact ih _ hv'
  intro hv
  rw [mkBloomMask, hmem xs 0 hv] at hf
  cases hf

/-- Returns `true` only if `v ∉ rhs` using four Bloom masks followed by an exact fallback. -/
@[expose] def notInRHS (v : ℕ) (rhs : List ℕ) (b1 b2 b3 b4 : ℕ) : Bool :=
  !b1.testBit (v % 2048) || !b2.testBit (v % 2039) ||
    !b3.testBit (v % 2029) || !b4.testBit (v % 2027) || !(rhs.elem v)

private lemma not_mem_of_notInRHS {v : ℕ} {rhs : List ℕ}
    (h : notInRHS v rhs (mkBloomMask 2048 rhs) (mkBloomMask 2039 rhs)
      (mkBloomMask 2029 rhs) (mkBloomMask 2027 rhs) = true) :
    v ∉ rhs := by
  simp only [notInRHS, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with (((h1 | h2) | h3) | h4) | h5
  · exact not_mem_of_testBit_mkBloomMask_false h1
  · exact not_mem_of_testBit_mkBloomMask_false h2
  · exact not_mem_of_testBit_mkBloomMask_false h3
  · exact not_mem_of_testBit_mkBloomMask_false h4
  · exact fun hv ↦ absurd (List.elem_eq_true_of_mem hv) (by rw [h5]; decide)

/-- Flattens rows for `1 ≤ j < n` into the list of nonzero-scalar packed remainders. -/
@[expose] def rhsListOfRows (rows : List (ℕ × ℕ × ℕ)) : List ℕ :=
  (rows.drop 1).foldr (fun r acc ↦ r.1 :: r.2.1 :: r.2.2 :: acc) []

private lemma mem_rhsListOfRows_of_mem {rows : List (ℕ × ℕ × ℕ)} {row : ℕ × ℕ × ℕ}
    (hrow : row ∈ rows.drop 1) {a : Fin 4} (ha : a ≠ 0) :
    rowPick row a ∈ rhsListOfRows rows := by
  have haux : ∀ (L : List (ℕ × ℕ × ℕ)), row ∈ L →
      rowPick row a ∈ L.foldr (fun r acc ↦ r.1 :: r.2.1 :: r.2.2 :: acc) [] := by
    intro L hL
    induction L with
    | nil => cases hL
    | cons r rs ih =>
      rcases List.mem_cons.mp hL with rfl | hrs
      · fin_cases a
        · exact absurd rfl ha
        · simp [rowPick]
        · simp [rowPick]
        · simp [rowPick]
      · simp only [List.foldr_cons, List.mem_cons]
        right; right; right; exact ih hrs
  exact haux (rows.drop 1) hrow

/-- Checks all 2-term combinations `1 + a₁ X^{j₁}` (`1 ≤ j₁ ≤ n / 2`). -/
@[expose] def checkK2List (r0 : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (p1, p2, p3) :: rest =>
    (r0 ^^^ p1 != 0) && (r0 ^^^ p2 != 0) && (r0 ^^^ p3 != 0) && checkK2List r0 rest

private lemma checkK2List_sound {r0 : ℕ} {L : List (ℕ × ℕ × ℕ)}
    (h : checkK2List r0 L = true) {row : ℕ × ℕ × ℕ} (hrow : row ∈ L) {a : Fin 4} (ha : a ≠ 0) :
    r0 ^^^ rowPick row a ≠ 0 := by
  induction L with
  | nil => cases hrow
  | cons r rs ih =>
    simp only [checkK2List, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, hrest⟩
    rcases List.mem_cons.mp hrow with rfl | hrs
    · fin_cases a
      · exact absurd rfl ha
      · exact h1
      · exact h2
      · exact h3
    · exact ih hrest hrs

/-- Checks all 3-term combinations `1 + a₁ X^{j₁} + a₂ X^{j₂}` via RHS lookup. -/
@[expose] def checkK3List (r0 : ℕ) (rhs : List ℕ) (b1 b2 b3 b4 : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (p1, p2, p3) :: rest =>
    notInRHS (r0 ^^^ p1) rhs b1 b2 b3 b4 &&
    notInRHS (r0 ^^^ p2) rhs b1 b2 b3 b4 &&
    notInRHS (r0 ^^^ p3) rhs b1 b2 b3 b4 &&
    checkK3List r0 rhs b1 b2 b3 b4 rest

private lemma checkK3List_sound {r0 : ℕ} {rhs : List ℕ} {b1 b2 b3 b4 : ℕ}
    {L : List (ℕ × ℕ × ℕ)} (h : checkK3List r0 rhs b1 b2 b3 b4 L = true)
    {row : ℕ × ℕ × ℕ} (hrow : row ∈ L) {a : Fin 4} (ha : a ≠ 0) :
    notInRHS (r0 ^^^ rowPick row a) rhs b1 b2 b3 b4 = true := by
  induction L with
  | nil => cases hrow
  | cons r rs ih =>
    simp only [checkK3List, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, hrest⟩
    rcases List.mem_cons.mp hrow with rfl | hrs
    · fin_cases a
      · exact absurd rfl ha
      · exact h1
      · exact h2
      · exact h3
    · exact ih hrest hrs

/-- Inner loop of the 4-term check against fixed first-term XORs `(x1, x2, x3)`. -/
@[expose] def checkK4Pair (x1 x2 x3 : ℕ) (rhs : List ℕ) (b1 b2 b3 b4 : ℕ) :
    List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (p1, p2, p3) :: rest =>
    notInRHS (x1 ^^^ p1) rhs b1 b2 b3 b4 &&
    notInRHS (x1 ^^^ p2) rhs b1 b2 b3 b4 &&
    notInRHS (x1 ^^^ p3) rhs b1 b2 b3 b4 &&
    notInRHS (x2 ^^^ p1) rhs b1 b2 b3 b4 &&
    notInRHS (x2 ^^^ p2) rhs b1 b2 b3 b4 &&
    notInRHS (x2 ^^^ p3) rhs b1 b2 b3 b4 &&
    notInRHS (x3 ^^^ p1) rhs b1 b2 b3 b4 &&
    notInRHS (x3 ^^^ p2) rhs b1 b2 b3 b4 &&
    notInRHS (x3 ^^^ p3) rhs b1 b2 b3 b4 &&
    checkK4Pair x1 x2 x3 rhs b1 b2 b3 b4 rest

private lemma checkK4Pair_sound {r0 : ℕ} {r1 : ℕ × ℕ × ℕ} {rhs : List ℕ} {b1 b2 b3 b4 : ℕ}
    {rest : List (ℕ × ℕ × ℕ)}
    (h : checkK4Pair (r0 ^^^ r1.1) (r0 ^^^ r1.2.1) (r0 ^^^ r1.2.2) rhs b1 b2 b3 b4 rest = true)
    {r2 : ℕ × ℕ × ℕ} (hr2 : r2 ∈ rest) {a₁ a₂ : Fin 4} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    notInRHS (r0 ^^^ rowPick r1 a₁ ^^^ rowPick r2 a₂) rhs b1 b2 b3 b4 = true := by
  induction rest with
  | nil => cases hr2
  | cons p ps ih =>
    simp only [checkK4Pair, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h11, h12⟩, h13⟩, h21⟩, h22⟩, h23⟩, h31⟩, h32⟩, h33⟩, hrest⟩
    rcases List.mem_cons.mp hr2 with rfl | hps
    · fin_cases a₁ <;> fin_cases a₂
      · exact absurd rfl ha₁
      · exact absurd rfl ha₁
      · exact absurd rfl ha₁
      · exact absurd rfl ha₁
      · exact absurd rfl ha₂
      · exact h11
      · exact h12
      · exact h13
      · exact absurd rfl ha₂
      · exact h21
      · exact h22
      · exact h23
      · exact absurd rfl ha₂
      · exact h31
      · exact h32
      · exact h33
    · exact ih hrest hps

/-- Outer loop of the 4-term check over `(rows.drop 1).take (n / 2)`. -/
@[expose] def checkK4From (r0 : ℕ) (rhs : List ℕ) (b1 b2 b3 b4 : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | r1 :: rest =>
    checkK4Pair (r0 ^^^ r1.1) (r0 ^^^ r1.2.1) (r0 ^^^ r1.2.2) rhs b1 b2 b3 b4 rest &&
      checkK4From r0 rhs b1 b2 b3 b4 rest

private lemma checkK4From_sound {r0 : ℕ} {rhs : List ℕ} {b1 b2 b3 b4 : ℕ}
    {L : List (ℕ × ℕ × ℕ)} (h : checkK4From r0 rhs b1 b2 b3 b4 L = true)
    {u v : ℕ} (huv : u < v) (hv : v < L.length) {a₁ a₂ : Fin 4} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    notInRHS (r0 ^^^ rowPick L[u] a₁ ^^^ rowPick L[v] a₂) rhs b1 b2 b3 b4 = true := by
  induction L generalizing u v with
  | nil => simp at hv
  | cons r1 rest ih =>
    simp only [checkK4From, Bool.and_eq_true] at h
    cases u with
    | zero =>
      cases v with
      | zero => omega
      | succ v' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hv
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact checkK4Pair_sound h.1 (List.getElem_mem hv) ha₁ ha₂
    | succ u' =>
      cases v with
      | zero => omega
      | succ v' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hv
        simp only [List.getElem_cons_succ]
        exact ih h.2 (Nat.lt_of_succ_lt_succ huv) hv

/-- Decidable certificate proving minimum Hamming weight `≥ 3` for cyclic code `⟨t ++ [1]⟩`. -/
@[expose] def checkMinHamming3 (t : List (Fin 4)) (n : ℕ) : Bool :=
  let rows := xPowRows t n
  checkK2List 1 ((rows.drop 1).take (n / 2))

/-- Decidable certificate proving minimum Hamming weight `≥ 5` for cyclic code `⟨t ++ [1]⟩`. -/
@[expose] def checkMinHamming5 (t : List (Fin 4)) (n : ℕ) : Bool :=
  let rows := xPowRows t n
  let rhs := rhsListOfRows rows
  let b1 := mkBloomMask 2048 rhs
  let b2 := mkBloomMask 2039 rhs
  let b3 := mkBloomMask 2029 rhs
  let b4 := mkBloomMask 2027 rhs
  let half := (rows.drop 1).take (n / 2)
  checkK2List 1 half &&
    checkK3List 1 rhs b1 b2 b3 b4 ((rows.drop 1).take (n / 3)) &&
    checkK4From 1 rhs b1 b2 b3 b4 half

end DistanceCheckers

/-! ### 3. Soundness Proofs via Cyclic-Shift and Minimum-Gap Reduction -/

section Soundness

private lemma evalList4_append_one_monic_deg (t : List (Fin 4)) :
    (evalList4 (t ++ [1])).Monic ∧
    (evalList4 (t ++ [1])).degree = (t.length : WithBot ℕ) ∧
    (evalList4 (t ++ [1])).natDegree = t.length := by
  have heq : evalList4 (t ++ [1]) = evalList4 t + Polynomial.X ^ t.length := by
    rw [evalList4_append]; simp [f4OfCode_one]
  have hlt : (evalList4 t).degree < (Polynomial.X ^ t.length : F4[X]).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    simp [coeff_evalList4, show ¬ (k < t.length) by omega]
  have hlt' : (evalList4 t).degree < (t.length : WithBot ℕ) := by
    rwa [← Polynomial.degree_X_pow (R := F4)]
  have hmon : (evalList4 (t ++ [1])).Monic := by
    rw [heq, add_comm]; exact Polynomial.monic_X_pow_add hlt'
  have hdeg : (evalList4 (t ++ [1])).degree = (t.length : WithBot ℕ) := by
    rw [heq, Polynomial.degree_add_eq_right_of_degree_lt hlt, Polynomial.degree_X_pow]
  have hndeg : (evalList4 (t ++ [1])).natDegree = t.length := by
    rw [Polynomial.natDegree_eq_of_degree_eq_some hdeg]
  exact ⟨hmon, hdeg, hndeg⟩

private lemma evalList4_eq_zero_of_dvd_of_length_eq {t s : List (Fin 4)}
    (hlen : s.length = t.length) (hdvd : evalList4 (t ++ [1]) ∣ evalList4 s) :
    evalList4 s = 0 := by
  obtain ⟨hmon, hdeg, _⟩ := evalList4_append_one_monic_deg t
  have hs_lt : (evalList4 s).degree < (evalList4 (t ++ [1])).degree := by
    rw [hdeg, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    simp [coeff_evalList4, show ¬ (k < s.length) by omega]
  obtain ⟨q, hq⟩ := hdvd
  by_contra hs0
  have hq0 : q ≠ 0 := fun h ↦ hs0 (by rw [hq, h, mul_zero])
  have hlc : (evalList4 (t ++ [1])).leadingCoeff * q.leadingCoeff ≠ 0 := by
    rw [hmon.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hq0
  have hge : (evalList4 (t ++ [1])).degree ≤ (evalList4 s).degree := by
    rw [hq, Polynomial.degree_mul' hlc, Polynomial.degree_eq_natDegree hq0]
    exact le_add_of_nonneg_right (WithBot.coe_le_coe.mpr (Nat.zero_le _))
  exact not_lt_of_ge hge hs_lt

private lemma packList4_sum_zero_of_dvd {t : List (Fin 4)}
    (ls : List (List (Fin 4))) (hlens : ∀ l ∈ ls, l.length = t.length)
    (hdvd : evalList4 (t ++ [1]) ∣ (ls.map evalList4).sum) :
    ls.foldl (fun acc l ↦ acc ^^^ packList4 l) 0 = 0 := by
  have hadd : ∀ (xs : List (List (Fin 4))) (init : List (Fin 4)),
      init.length = t.length → (∀ l ∈ xs, l.length = t.length) →
      (xs.foldl addList4 init).length = t.length ∧
      evalList4 (xs.foldl addList4 init) = evalList4 init + (xs.map evalList4).sum ∧
      packList4 (xs.foldl addList4 init) =
        xs.foldl (fun a l ↦ a ^^^ packList4 l) (packList4 init) := by
    intro xs
    induction xs with
    | nil => intro init hi _; exact ⟨hi, by simp, rfl⟩
    | cons x xs ih =>
      intro init hi hxs
      have hx : x.length = t.length := hxs x List.mem_cons_self
      have hlen1 : (addList4 init x).length = t.length := by
        rw [addList4_length, hi, hx, max_self]
      obtain ⟨hL, hE, hP⟩ := ih (addList4 init x) hlen1
        (fun l hl ↦ hxs l (List.mem_cons_of_mem _ hl))
      refine ⟨hL, ?_, ?_⟩
      · rw [List.foldl_cons, hE, evalList4_add]
        simp only [List.map_cons, List.sum_cons, add_assoc]
      · rw [List.foldl_cons, hP, packList4_addList4]; rfl
  let z0 : List (Fin 4) := List.replicate t.length 0
  have hz0 : z0.length = t.length := List.length_replicate
  obtain ⟨hL, hE, hP⟩ := hadd ls z0 hz0 hlens
  rw [evalList4_replicate_zero, zero_add] at hE
  rw [packList4_replicate_zero] at hP
  have h0 : evalList4 (ls.foldl addList4 z0) = 0 :=
    evalList4_eq_zero_of_dvd_of_length_eq hL (hE ▸ hdvd)
  have heq : ls.foldl addList4 z0 = z0 :=
    evalList4_injective_of_length_eq (hL.trans hz0.symm)
      (h0.trans (evalList4_replicate_zero t.length).symm)
  rw [← hP, heq, packList4_replicate_zero]

private lemma xor_three_eq_zero_iff (a b c : ℕ) : a ^^^ b ^^^ c = 0 ↔ a ^^^ b = c := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun k ↦ ?_
    have hk := congrArg (fun x ↦ x.testBit k) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at hk
    rw [Nat.testBit_xor]
    revert hk
    generalize a.testBit k = x; generalize b.testBit k = y; generalize c.testBit k = z
    cases x <;> cases y <;> cases z <;> decide
  · rintro rfl
    exact Nat.xor_self _

private lemma getElem?_eq_some_take_drop {α : Type*} (L : List α) (m j : ℕ)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) (hjn : j < L.length) :
    ∃ r ∈ (L.drop 1).take m, L[j]? = some r := by
  have hj_take : j - 1 < ((L.drop 1).take m).length := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨((L.drop 1).take m)[j - 1], List.getElem_mem hj_take, ?_⟩
  rw [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem hjn]
  have heq : 1 + (j - 1) = j := by omega
  simp [heq]

private lemma getElem?_eq_some_drop {α : Type*} (L : List α) (j : ℕ)
    (hj1 : 1 ≤ j) (hjn : j < L.length) :
    ∃ r ∈ L.drop 1, L[j]? = some r := by
  have hj_drop : j - 1 < (L.drop 1).length := by rw [List.length_drop]; omega
  refine ⟨(L.drop 1)[j - 1], List.getElem_mem hj_drop, ?_⟩
  rw [List.getElem_drop, List.getElem?_eq_getElem hjn]
  have heq : 1 + (j - 1) = j := by omega
  simp [heq]

private lemma dvd_two_terms_impossible {t : List (Fin 4)} (ht : 0 < t.length) {n j₁ : ℕ}
    (hj₁ : 1 ≤ j₁) (hj₁_half : j₁ ≤ n / 2) (hcheck : checkMinHamming3 t n = true)
    {a₁ : Fin 4} (ha₁ : a₁ ≠ 0)
    (hdvd : evalList4 (t ++ [1]) ∣ 1 + Polynomial.C (f4OfCode a₁) * Polynomial.X ^ j₁) :
    False := by
  have hj₁_lt : j₁ < n := by omega
  obtain ⟨l₁, hl₁_len, hl₁_dvd, hl₁_row⟩ := xPowRows_spec t ht hj₁_lt a₁ ha₁
  let rows := xPowRows t n
  have hrows_len : rows.length = n := xPowRows_length t n
  obtain ⟨row₁, hrow₁_mem, hrow₁_get⟩ :=
    getElem?_eq_some_take_drop rows (n / 2) j₁ hj₁ hj₁_half (hrows_len ▸ hj₁_lt)
  have hdvd_sum : evalList4 (t ++ [1]) ∣ ([unitList4 t, l₁].map evalList4).sum := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      evalList4_unitList4]
    have hsum : (1 + evalList4 l₁) =
        (1 + Polynomial.C (f4OfCode a₁) * Polynomial.X ^ j₁) +
          -(Polynomial.C (f4OfCode a₁) * Polynomial.X ^ j₁ - evalList4 l₁) := by ring
    rw [hsum]
    exact dvd_add hdvd (dvd_neg.mpr hl₁_dvd)
  have hxor := packList4_sum_zero_of_dvd [unitList4 t, l₁] (by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact unitList4_length ht
    · rcases List.mem_cons.mp hl with rfl | hl <;> [exact hl₁_len; cases hl]) hdvd_sum
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor, packList4_unitList4,
    hl₁_row row₁ hrow₁_get] at hxor
  exact checkK2List_sound hcheck hrow₁_mem ha₁ hxor

private lemma dvd_three_terms_impossible {t : List (Fin 4)} (ht : 0 < t.length) {n j₁ j₂ : ℕ}
    (hj₁ : 1 ≤ j₁) (hj₁_third : j₁ ≤ n / 3) (hj₂ : 1 ≤ j₂) (hj₂_lt : j₂ < n)
    (hcheck : checkMinHamming5 t n = true) {a₁ a₂ : Fin 4} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hdvd : evalList4 (t ++ [1]) ∣
      1 + Polynomial.C (f4OfCode a₁) * Polynomial.X ^ j₁ +
        Polynomial.C (f4OfCode a₂) * Polynomial.X ^ j₂) :
    False := by
  simp only [checkMinHamming5, Bool.and_eq_true] at hcheck
  have hj₁_lt : j₁ < n := by omega
  obtain ⟨l₁, hl₁_len, hl₁_dvd, hl₁_row⟩ := xPowRows_spec t ht hj₁_lt a₁ ha₁
  obtain ⟨l₂, hl₂_len, hl₂_dvd, hl₂_row⟩ := xPowRows_spec t ht hj₂_lt a₂ ha₂
  let rows := xPowRows t n
  have hrows_len : rows.length = n := xPowRows_length t n
  obtain ⟨row₁, hrow₁_mem, hrow₁_get⟩ :=
    getElem?_eq_some_take_drop rows (n / 3) j₁ hj₁ hj₁_third (hrows_len ▸ hj₁_lt)
  obtain ⟨row₂, hrow₂_mem, hrow₂_get⟩ :=
    getElem?_eq_some_drop rows j₂ hj₂ (hrows_len ▸ hj₂_lt)
  have hdvd_sum : evalList4 (t ++ [1]) ∣ ([unitList4 t, l₁, l₂].map evalList4).sum := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      evalList4_unitList4]
    have hsum : 1 + (evalList4 l₁ + evalList4 l₂) =
        (1 + Polynomial.C (f4OfCode a₁) * Polynomial.X ^ j₁ +
          Polynomial.C (f4OfCode a₂) * Polynomial.X ^ j₂) +
        -(Polynomial.C (f4OfCode a₁) * Polynomial.X ^ j₁ - evalList4 l₁) +
        -(Polynomial.C (f4OfCode a₂) * Polynomial.X ^ j₂ - evalList4 l₂) := by ring
    rw [hsum]
    exact dvd_add (dvd_add hdvd (dvd_neg.mpr hl₁_dvd)) (dvd_neg.mpr hl₂_dvd)
  have hxor := packList4_sum_zero_of_dvd [unitList4 t, l₁, l₂] (by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact unitList4_length ht
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact hl₁_len
      · rcases List.mem_cons.mp hl with rfl | hl <;> [exact hl₂_len; cases hl]) hdvd_sum
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor, packList4_unitList4,
    hl₁_row row₁ hrow₁_get, hl₂_row row₂ hrow₂_get] at hxor
  rw [xor_three_eq_zero_iff] at hxor
  have hnot := not_mem_of_notInRHS (checkK3List_sound hcheck.1.2 hrow₁_mem ha₁)
  exact hnot (hxor ▸ mem_rhsListOfRows_of_mem hrow₂_mem ha₂)

private lemma dvd_four_terms_impossible {t : List (Fin 4)} (ht : 0 < t.length) {n j₁ j₂ j₃ : ℕ}
    (hj₁ : 1 ≤ j₁) (hj₁₂ : j₁ < j₂) (hj₂_half : j₂ ≤ n / 2)
    (hj₃ : 1 ≤ j₃) (hj₃_lt : j₃ < n)
    (hcheck : checkMinHamming5 t n = true) {a₁ a₂ a₃ : Fin 4}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (hdvd : evalList4 (t ++ [1]) ∣
      1 + Polynomial.C (f4OfCode a₁) * Polynomial.X ^ j₁ +
        Polynomial.C (f4OfCode a₂) * Polynomial.X ^ j₂ +
        Polynomial.C (f4OfCode a₃) * Polynomial.X ^ j₃) :
    False := by
  simp only [checkMinHamming5, Bool.and_eq_true] at hcheck
  have hj₁_lt : j₁ < n := by omega
  have hj₂_lt : j₂ < n := by omega
  obtain ⟨l₁, hl₁_len, hl₁_dvd, hl₁_row⟩ := xPowRows_spec t ht hj₁_lt a₁ ha₁
  obtain ⟨l₂, hl₂_len, hl₂_dvd, hl₂_row⟩ := xPowRows_spec t ht hj₂_lt a₂ ha₂
  obtain ⟨l₃, hl₃_len, hl₃_dvd, hl₃_row⟩ := xPowRows_spec t ht hj₃_lt a₃ ha₃
  let rows := xPowRows t n
  have hrows_len : rows.length = n := xPowRows_length t n
  let half := (rows.drop 1).take (n / 2)
  have hhalf_len : half.length = n / 2 := by
    simp only [half, List.length_take, List.length_drop, hrows_len]; omega
  have hu_lt : j₁ - 1 < j₂ - 1 := by omega
  have hv_lt : j₂ - 1 < half.length := by omega
  have hget₁ : rows[j₁]? = some half[j₁ - 1] := by
    rw [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem (by omega)]
    simp [show 1 + (j₁ - 1) = j₁ by omega]
  have hget₂ : rows[j₂]? = some half[j₂ - 1] := by
    rw [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem (by omega)]
    simp [show 1 + (j₂ - 1) = j₂ by omega]
  obtain ⟨row₃, hrow₃_mem, hrow₃_get⟩ :=
    getElem?_eq_some_drop rows j₃ hj₃ (hrows_len ▸ hj₃_lt)
  have hdvd_sum : evalList4 (t ++ [1]) ∣ ([unitList4 t, l₁, l₂, l₃].map evalList4).sum := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      evalList4_unitList4]
    have hsum : 1 + (evalList4 l₁ + (evalList4 l₂ + evalList4 l₃)) =
        (1 + Polynomial.C (f4OfCode a₁) * Polynomial.X ^ j₁ +
          Polynomial.C (f4OfCode a₂) * Polynomial.X ^ j₂ +
          Polynomial.C (f4OfCode a₃) * Polynomial.X ^ j₃) +
        -(Polynomial.C (f4OfCode a₁) * Polynomial.X ^ j₁ - evalList4 l₁) +
        -(Polynomial.C (f4OfCode a₂) * Polynomial.X ^ j₂ - evalList4 l₂) +
        -(Polynomial.C (f4OfCode a₃) * Polynomial.X ^ j₃ - evalList4 l₃) := by ring
    rw [hsum]
    exact dvd_add (dvd_add (dvd_add hdvd (dvd_neg.mpr hl₁_dvd)) (dvd_neg.mpr hl₂_dvd))
      (dvd_neg.mpr hl₃_dvd)
  have hxor := packList4_sum_zero_of_dvd [unitList4 t, l₁, l₂, l₃] (by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact unitList4_length ht
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact hl₁_len
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact hl₂_len
        · rcases List.mem_cons.mp hl with rfl | hl <;> [exact hl₃_len; cases hl]) hdvd_sum
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor, packList4_unitList4,
    hl₁_row half[j₁ - 1] hget₁, hl₂_row half[j₂ - 1] hget₂, hl₃_row row₃ hrow₃_get] at hxor
  rw [xor_three_eq_zero_iff] at hxor
  have hnot := not_mem_of_notInRHS (checkK4From_sound hcheck.2 hu_lt hv_lt ha₁ ha₂)
  exact hnot (hxor ▸ mem_rhsListOfRows_of_mem hrow₃_mem ha₃)

private lemma cyclicShiftPerm_iterate_val {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((TauCeti.cyclicShiftPerm n)^[k] i : Fin n) : ℕ) = ((i : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      add_assoc]

private lemma cyclicShift_iterate_mem {n : ℕ} [NeZero n] {g : F4[X]}
    (hg : g ∣ Polynomial.X ^ n - 1) {v : Fin n → F4}
    (hv : g ∣ TauCeti.codewordToPoly v) (k : ℕ) :
    g ∣ TauCeti.codewordToPoly ((TauCeti.cyclicShift F4 n)^[k] v) := by
  change (TauCeti.cyclicShift F4 n)^[k] v ∈ TauCeti.cyclicCodeOfGenPoly n g
  have hc := TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg
  have hv0 : v ∈ TauCeti.cyclicCodeOfGenPoly n g := (TauCeti.mem_cyclicCodeOfGenPoly).mpr hv
  induction k with
  | zero => exact hv0
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (TauCeti.isCyclicCode_iff).mp hc _ ih

private lemma cyclicShift_iterate_apply_perm {n : ℕ} (k : ℕ) (v : Fin n → F4)
    (j : Fin n) :
    ((TauCeti.cyclicShift F4 n)^[k] v) ((TauCeti.cyclicShiftPerm n)^[k] j) = v j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      TauCeti.cyclicShift_apply, Equiv.symm_apply_apply]
    exact ih j

private lemma cyclicShift_iterate_support_decomp {n : ℕ} [NeZero n] [DecidableEq F4]
    {t : List (Fin 4)} (hdvdM : evalList4 (t ++ [1]) ∣ Polynomial.X ^ n - 1)
    {v : Fin n → F4} (hdvd : evalList4 (t ++ [1]) ∣ TauCeti.codewordToPoly v)
    (i₀ : Fin n) (hi₀ : v i₀ ≠ 0) :
    let w := (v i₀)⁻¹ • ((TauCeti.cyclicShift F4 n)^[n - i₀.1] v)
    evalList4 (t ++ [1]) ∣ TauCeti.codewordToPoly w ∧
    TauCeti.codewordToPoly w =
      1 + ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0).erase i₀,
        Polynomial.C (w ((TauCeti.cyclicShiftPerm n)^[n - i₀.1] i)) *
          Polynomial.X ^ (((i : ℕ) + (n - i₀.1)) % n) ∧
    (∀ i : Fin n, v i ≠ 0 → w ((TauCeti.cyclicShiftPerm n)^[n - i₀.1] i) ≠ 0) := by
  let k := n - i₀.1
  let w : Fin n → F4 := (v i₀)⁻¹ • ((TauCeti.cyclicShift F4 n)^[k] v)
  have hw_dvd : evalList4 (t ++ [1]) ∣ TauCeti.codewordToPoly w := by
    rw [map_smul, Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (cyclicShift_iterate_mem hdvdM hdvd k) _
  have hperm0 : (TauCeti.cyclicShiftPerm n)^[k] i₀ = 0 := by
    apply Fin.ext
    rw [cyclicShiftPerm_iterate_val, show i₀.1 + (n - i₀.1) = n by omega, Nat.mod_self]; rfl
  have hw_val : ∀ i : Fin n, w ((TauCeti.cyclicShiftPerm n)^[k] i) = (v i₀)⁻¹ * v i := by
    intro i
    simp only [w, Pi.smul_apply, smul_eq_mul, cyclicShift_iterate_apply_perm]
  have hw0 : w 0 = 1 := by
    rw [← hperm0, hw_val i₀, inv_mul_cancel₀ hi₀]
  have hw_nz : ∀ i : Fin n, v i ≠ 0 → w ((TauCeti.cyclicShiftPerm n)^[k] i) ≠ 0 := by
    intro i hi
    rw [hw_val i]
    exact mul_ne_zero (inv_ne_zero hi₀) hi
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ v i ≠ 0
  have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
  have hsum : TauCeti.codewordToPoly w =
      ∑ i ∈ Finset.univ, Polynomial.C (w i) * Polynomial.X ^ (i : ℕ) := by
    ext d
    conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hd : d < n
    · rw [TauCeti.coeff_codewordToPoly w ⟨d, hd⟩, Finset.sum_eq_single ⟨d, hd⟩]
      · simp
      · intro b _ hb
        have hne : d ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
        rw [Polynomial.coeff_C_mul_X_pow]; simp only [hne, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hge : n ≤ d := not_lt.mp hd
      rw [TauCeti.coeff_codewordToPoly_of_ge w hge]
      refine (Finset.sum_eq_zero fun b _ ↦ ?_).symm
      have hne : d ≠ (b : ℕ) := by omega
      rw [Polynomial.coeff_C_mul_X_pow]; simp only [hne, ↓reduceIte]
  have hbij : ∑ i ∈ Finset.univ, Polynomial.C (w i) * Polynomial.X ^ (i : ℕ) =
      ∑ i ∈ Finset.univ,
        Polynomial.C (w ((TauCeti.cyclicShiftPerm n)^[k] i)) *
          Polynomial.X ^ (((i : ℕ) + k) % n) := by
    rw [← Equiv.sum_comp ((TauCeti.cyclicShiftPerm n) ^ k)
      (fun i : Fin n ↦ Polynomial.C (w i) * Polynomial.X ^ (i : ℕ))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : (((TauCeti.cyclicShiftPerm n) ^ k) i : Fin n) =
        (TauCeti.cyclicShiftPerm n)^[k] i := by
      simp [Equiv.Perm.coe_pow]
    rw [hpow, ← cyclicShiftPerm_iterate_val k i]
  have hsupp : ∑ i ∈ Finset.univ,
        Polynomial.C (w ((TauCeti.cyclicShiftPerm n)^[k] i)) *
          Polynomial.X ^ (((i : ℕ) + k) % n) =
      ∑ i ∈ S,
        Polynomial.C (w ((TauCeti.cyclicShiftPerm n)^[k] i)) *
          Polynomial.X ^ (((i : ℕ) + k) % n) := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_).symm
    have hvi : v i = 0 := by simpa [S] using hiS
    rw [hw_val i, hvi, mul_zero, map_zero, zero_mul]
  refine ⟨hw_dvd, ?_, hw_nz⟩
  change TauCeti.codewordToPoly w =
    1 + ∑ i ∈ S.erase i₀,
      Polynomial.C (w ((TauCeti.cyclicShiftPerm n)^[k] i)) * Polynomial.X ^ (((i : ℕ) + k) % n)
  rw [hsum, hbij, hsupp, ← Finset.add_sum_erase S _ hi₀S, hperm0, hw0, map_one, one_mul,
    show (i₀.1 + k) % n = 0 by rw [show i₀.1 + (n - i₀.1) = n by omega, Nat.mod_self],
    pow_zero]

private lemma f4_code_of_ne_zero (x : F4) (hx : x ≠ 0) :
    ∃ a : Fin 4, a ≠ 0 ∧ f4OfCode a = x := by
  obtain ⟨a, ha⟩ := f4OfCode_surjective x
  refine ⟨a, fun h0 ↦ hx (by rw [← ha, h0, f4OfCode_zero]), ha⟩

private lemma one_term_dvd_impossible {t : List (Fin 4)} (ht : 0 < t.length)
    (hdvd : evalList4 (t ++ [1]) ∣ 1) : False := by
  have hle := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
  rw [(evalList4_append_one_monic_deg t).2.2, Polynomial.natDegree_one] at hle
  omega

private lemma support_card_one_impossible {t : List (Fin 4)} (ht : 0 < t.length) {n : ℕ}
    [NeZero n] [DecidableEq F4] (hdvdM : evalList4 (t ++ [1]) ∣ Polynomial.X ^ n - 1)
    {v : Fin n → F4} (hdvd : evalList4 (t ++ [1]) ∣ TauCeti.codewordToPoly v)
    (S : Finset (Fin n)) (hS : S = Finset.univ.filter fun i : Fin n ↦ v i ≠ 0)
    (hcard : S.card = 1) : False := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
  have hvi₀ : v i₀ ≠ 0 := by
    have hmem : i₀ ∈ S := hi₀ ▸ Finset.mem_singleton_self i₀
    rw [hS, Finset.mem_filter] at hmem; exact hmem.2
  obtain ⟨hw_dvd, hw_eq, _⟩ := cyclicShift_iterate_support_decomp hdvdM hdvd i₀ hvi₀
  rw [← hS, hi₀, Finset.erase_singleton, Finset.sum_empty, add_zero] at hw_eq
  exact one_term_dvd_impossible ht (hw_eq ▸ hw_dvd)

private lemma support_card_two_impossible {t : List (Fin 4)} (ht : 0 < t.length) {n : ℕ}
    [NeZero n] [DecidableEq F4] (hdvdM : evalList4 (t ++ [1]) ∣ Polynomial.X ^ n - 1)
    (hcheck : checkMinHamming3 t n = true)
    {v : Fin n → F4} (hdvd : evalList4 (t ++ [1]) ∣ TauCeti.codewordToPoly v)
    (S : Finset (Fin n)) (hS : S = Finset.univ.filter fun i : Fin n ↦ v i ≠ 0)
    (hcard : S.card = 2) : False := by
  obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp hcard
  wlog hlt : x.1 < y.1 generalizing x y
  · exact this y x hxy.symm (by rw [Finset.pair_comm]; exact hSxy)
      (lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hxy (Fin.ext h).symm)
  have hvx : v x ≠ 0 := by
    have hmem : x ∈ S := hSxy ▸ Finset.mem_insert_self _ _
    rw [hS, Finset.mem_filter] at hmem; exact hmem.2
  have hvy : v y ≠ 0 := by
    have hmem : y ∈ S := hSxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [hS, Finset.mem_filter] at hmem; exact hmem.2
  by_cases hgap : y.1 - x.1 ≤ n / 2
  · obtain ⟨hw_dvd, hw_eq, hw_nz⟩ := cyclicShift_iterate_support_decomp hdvdM hdvd x hvx
    rw [← hS, hSxy, Finset.erase_insert (by simp [hxy]), Finset.sum_singleton] at hw_eq
    have hpos : (y.1 + (n - x.1)) % n = y.1 - x.1 := by
      rw [show y.1 + (n - x.1) = (y.1 - x.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hpos] at hw_eq
    obtain ⟨a₁, ha₁, ha₁_eq⟩ := f4_code_of_ne_zero _ (hw_nz y hvy)
    rw [← ha₁_eq] at hw_eq
    exact dvd_two_terms_impossible ht (by omega) hgap hcheck ha₁ (hw_eq ▸ hw_dvd)
  · have hgap2 : n + x.1 - y.1 ≤ n / 2 := by omega
    obtain ⟨hw_dvd, hw_eq, hw_nz⟩ := cyclicShift_iterate_support_decomp hdvdM hdvd y hvy
    have hSxy' : S = {y, x} := by rw [hSxy, Finset.pair_comm]
    rw [← hS, hSxy', Finset.erase_insert (by simp [hxy.symm]), Finset.sum_singleton] at hw_eq
    have hpos : (x.1 + (n - y.1)) % n = n + x.1 - y.1 := by
      rw [show x.1 + (n - y.1) = n + x.1 - y.1 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hpos] at hw_eq
    obtain ⟨a₁, ha₁, ha₁_eq⟩ := f4_code_of_ne_zero _ (hw_nz x hvx)
    rw [← ha₁_eq] at hw_eq
    exact dvd_two_terms_impossible ht (by omega) hgap2 hcheck ha₁ (hw_eq ▸ hw_dvd)

private lemma sort_finset_three {n : ℕ} (S : Finset (Fin n)) (hcard : S.card = 3) :
    ∃ a b c : Fin n, a.1 < b.1 ∧ b.1 < c.1 ∧ S = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Finset.card_eq_three.mp hcard
  have hne1 : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
  have hne2 : x.1 ≠ z.1 := fun h ↦ hxz (Fin.ext h)
  have hne3 : y.1 ≠ z.1 := fun h ↦ hyz (Fin.ext h)
  rcases lt_or_gt_of_ne hne1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hne2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne hne3 with h3 | h3
  · exact ⟨x, y, z, h1, h3, hS⟩
  · exact ⟨x, z, y, h2, h3, by
      rw [hS]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · omega
  · exact ⟨z, x, y, h2, h1, by
      rw [hS]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · exact ⟨y, x, z, h1, h2, by
      rw [hS]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · omega
  · exact ⟨y, z, x, h3, h2, by
      rw [hS]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · exact ⟨z, y, x, h3, h1, by
      rw [hS]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩

private lemma support_card_three_impossible {t : List (Fin 4)} (ht : 0 < t.length) {n : ℕ}
    [NeZero n] [DecidableEq F4] (hdvdM : evalList4 (t ++ [1]) ∣ Polynomial.X ^ n - 1)
    (hcheck : checkMinHamming5 t n = true)
    {v : Fin n → F4} (hdvd : evalList4 (t ++ [1]) ∣ TauCeti.codewordToPoly v)
    (S : Finset (Fin n)) (hS : S = Finset.univ.filter fun i : Fin n ↦ v i ≠ 0)
    (hcard : S.card = 3) : False := by
  obtain ⟨a, b, c, hab, hbc, hSabc⟩ := sort_finset_three S hcard
  have hva : v a ≠ 0 := by
    have hmem : a ∈ S := hSabc ▸ Finset.mem_insert_self _ _
    rw [hS, Finset.mem_filter] at hmem; exact hmem.2
  have hvb : v b ≠ 0 := by
    have hmem : b ∈ S := hSabc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rw [hS, Finset.mem_filter] at hmem; exact hmem.2
  have hvc : v c ≠ 0 := by
    have hmem : c ∈ S :=
      hSabc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [hS, Finset.mem_filter] at hmem; exact hmem.2
  have hbc_ne : b ≠ c := fun h ↦ by subst h; exact Nat.lt_irrefl _ hbc
  have hac_ne : a ≠ c := fun h ↦ by subst h; omega
  have hab_ne : a ≠ b := fun h ↦ by subst h; exact Nat.lt_irrefl _ hab
  have hmin : b.1 - a.1 ≤ n / 3 ∨ c.1 - b.1 ≤ n / 3 ∨ n + a.1 - c.1 ≤ n / 3 := by omega
  rcases hmin with hd0 | hd1 | hd2
  · obtain ⟨hw_dvd, hw_eq, hw_nz⟩ := cyclicShift_iterate_support_decomp hdvdM hdvd a hva
    rw [← hS, hSabc, Finset.erase_insert (by simp [hab_ne, hac_ne]),
      Finset.sum_pair hbc_ne] at hw_eq
    have hbpos : (b.1 + (n - a.1)) % n = b.1 - a.1 := by
      rw [show b.1 + (n - a.1) = (b.1 - a.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hcpos : (c.1 + (n - a.1)) % n = c.1 - a.1 := by
      rw [show c.1 + (n - a.1) = (c.1 - a.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hbpos, hcpos, ← add_assoc] at hw_eq
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := f4_code_of_ne_zero _ (hw_nz b hvb)
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := f4_code_of_ne_zero _ (hw_nz c hvc)
    rw [← hc₁_eq, ← hc₂_eq] at hw_eq
    exact dvd_three_terms_impossible ht (by omega) hd0 (by omega) (by omega) hcheck hc₁ hc₂
      (hw_eq ▸ hw_dvd)
  · obtain ⟨hw_dvd, hw_eq, hw_nz⟩ := cyclicShift_iterate_support_decomp hdvdM hdvd b hvb
    have hSbca : S = {b, c, a} := by
      rw [hSabc]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [← hS, hSbca, Finset.erase_insert (by simp [hbc_ne, hab_ne.symm]),
      Finset.sum_pair hac_ne.symm] at hw_eq
    have hcpos : (c.1 + (n - b.1)) % n = c.1 - b.1 := by
      rw [show c.1 + (n - b.1) = (c.1 - b.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hapos : (a.1 + (n - b.1)) % n = n + a.1 - b.1 := by
      rw [show a.1 + (n - b.1) = n + a.1 - b.1 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hcpos, hapos, ← add_assoc] at hw_eq
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := f4_code_of_ne_zero _ (hw_nz c hvc)
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := f4_code_of_ne_zero _ (hw_nz a hva)
    rw [← hc₁_eq, ← hc₂_eq] at hw_eq
    exact dvd_three_terms_impossible ht (by omega) hd1 (by omega) (by omega) hcheck hc₁ hc₂
      (hw_eq ▸ hw_dvd)
  · obtain ⟨hw_dvd, hw_eq, hw_nz⟩ := cyclicShift_iterate_support_decomp hdvdM hdvd c hvc
    have hScab : S = {c, a, b} := by
      rw [hSabc]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [← hS, hScab, Finset.erase_insert (by simp [hac_ne.symm, hbc_ne.symm]),
      Finset.sum_pair hab_ne] at hw_eq
    have hapos : (a.1 + (n - c.1)) % n = n + a.1 - c.1 := by
      rw [show a.1 + (n - c.1) = n + a.1 - c.1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hbpos : (b.1 + (n - c.1)) % n = n + b.1 - c.1 := by
      rw [show b.1 + (n - c.1) = n + b.1 - c.1 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hapos, hbpos, ← add_assoc] at hw_eq
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := f4_code_of_ne_zero _ (hw_nz a hva)
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := f4_code_of_ne_zero _ (hw_nz b hvb)
    rw [← hc₁_eq, ← hc₂_eq] at hw_eq
    exact dvd_three_terms_impossible ht (by omega) hd2 (by omega) (by omega) hcheck hc₁ hc₂
      (hw_eq ▸ hw_dvd)

private lemma sort_finset_four {n : ℕ} (S : Finset (Fin n)) (hcard : S.card = 4) :
    ∃ a b c d : Fin n, a.1 < b.1 ∧ b.1 < c.1 ∧ c.1 < d.1 ∧ S = {a, b, c, d} := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let a : Fin n := S.min' hne
  have haS : a ∈ S := Finset.min'_mem S hne
  have hcard3 : (S.erase a).card = 3 := by rw [Finset.card_erase_of_mem haS, hcard]
  obtain ⟨b, c, d, hbc, hcd, hS3⟩ := sort_finset_three (S.erase a) hcard3
  have hb_mem : b ∈ S.erase a := hS3 ▸ Finset.mem_insert_self _ _
  have hab_le : a ≤ b := Finset.min'_le S b (Finset.mem_of_mem_erase hb_mem)
  have hab_ne : a ≠ b := (Finset.mem_erase.mp hb_mem).1.symm
  have hab : a.1 < b.1 := lt_of_le_of_ne hab_le (fun h ↦ hab_ne (Fin.ext h))
  refine ⟨a, b, c, d, hab, hbc, hcd, ?_⟩
  rw [← Finset.insert_erase haS, hS3]

private lemma support_card_four_impossible {t : List (Fin 4)} (ht : 0 < t.length) {n : ℕ}
    [NeZero n] [DecidableEq F4] (hdvdM : evalList4 (t ++ [1]) ∣ Polynomial.X ^ n - 1)
    (hcheck : checkMinHamming5 t n = true)
    {v : Fin n → F4} (hdvd : evalList4 (t ++ [1]) ∣ TauCeti.codewordToPoly v)
    (S : Finset (Fin n)) (hS : S = Finset.univ.filter fun i : Fin n ↦ v i ≠ 0)
    (hcard : S.card = 4) : False := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, hSabcd⟩ := sort_finset_four S hcard
  have hva : v a ≠ 0 := by
    have hmem : a ∈ S := hSabcd ▸ Finset.mem_insert_self _ _
    rw [hS, Finset.mem_filter] at hmem; exact hmem.2
  have hvb : v b ≠ 0 := by
    have hmem : b ∈ S := hSabcd ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rw [hS, Finset.mem_filter] at hmem; exact hmem.2
  have hvc : v c ≠ 0 := by
    have hmem : c ∈ S :=
      hSabcd ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [hS, Finset.mem_filter] at hmem; exact hmem.2
  have hvd : v d ≠ 0 := by
    have hmem : d ∈ S := hSabcd ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    rw [hS, Finset.mem_filter] at hmem; exact hmem.2
  have hbc_ne : b ≠ c := fun h ↦ by subst h; omega
  have hbd_ne : b ≠ d := fun h ↦ by subst h; omega
  have hcd_ne : c ≠ d := fun h ↦ by subst h; omega
  have ha_not : a ∉ ({b, c, d} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by subst h; omega, fun h ↦ by subst h; omega, fun h ↦ by subst h; omega⟩
  have hhalf : c.1 - a.1 ≤ n / 2 ∨ n + a.1 - c.1 ≤ n / 2 := by omega
  rcases hhalf with hc1 | hc2
  · obtain ⟨hw_dvd, hw_eq, hw_nz⟩ := cyclicShift_iterate_support_decomp hdvdM hdvd a hva
    rw [← hS, hSabcd, Finset.erase_insert ha_not, Finset.sum_insert (by simp [hbc_ne, hbd_ne]),
      Finset.sum_pair hcd_ne] at hw_eq
    have hbpos : (b.1 + (n - a.1)) % n = b.1 - a.1 := by
      rw [show b.1 + (n - a.1) = (b.1 - a.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hcpos : (c.1 + (n - a.1)) % n = c.1 - a.1 := by
      rw [show c.1 + (n - a.1) = (c.1 - a.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hdpos : (d.1 + (n - a.1)) % n = d.1 - a.1 := by
      rw [show d.1 + (n - a.1) = (d.1 - a.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hbpos, hcpos, hdpos] at hw_eq
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := f4_code_of_ne_zero _ (hw_nz b hvb)
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := f4_code_of_ne_zero _ (hw_nz c hvc)
    obtain ⟨c₃, hc₃, hc₃_eq⟩ := f4_code_of_ne_zero _ (hw_nz d hvd)
    rw [← hc₁_eq, ← hc₂_eq, ← hc₃_eq, ← add_assoc, ← add_assoc] at hw_eq
    exact dvd_four_terms_impossible ht (by omega) (by omega) hc1 (by omega) (by omega)
      hcheck hc₁ hc₂ hc₃ (hw_eq ▸ hw_dvd)
  · obtain ⟨hw_dvd, hw_eq, hw_nz⟩ := cyclicShift_iterate_support_decomp hdvdM hdvd c hvc
    have hScdab : S = {c, d, a, b} := by
      rw [hSabcd]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hc_not : c ∉ ({d, a, b} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ by subst h; omega, fun h ↦ by subst h; omega, fun h ↦ by subst h; omega⟩
    have hab_ne : a ≠ b := fun h ↦ by subst h; omega
    have hda_ne : d ≠ a := fun h ↦ by subst h; omega
    have hdb_ne : d ≠ b := fun h ↦ by subst h; omega
    rw [← hS, hScdab, Finset.erase_insert hc_not, Finset.sum_insert (by simp [hda_ne, hdb_ne]),
      Finset.sum_pair hab_ne] at hw_eq
    have hdpos : (d.1 + (n - c.1)) % n = d.1 - c.1 := by
      rw [show d.1 + (n - c.1) = (d.1 - c.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hapos : (a.1 + (n - c.1)) % n = n + a.1 - c.1 := by
      rw [show a.1 + (n - c.1) = n + a.1 - c.1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hbpos : (b.1 + (n - c.1)) % n = n + b.1 - c.1 := by
      rw [show b.1 + (n - c.1) = n + b.1 - c.1 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hdpos, hapos, hbpos] at hw_eq
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := f4_code_of_ne_zero _ (hw_nz d hvd)
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := f4_code_of_ne_zero _ (hw_nz a hva)
    obtain ⟨c₃, hc₃, hc₃_eq⟩ := f4_code_of_ne_zero _ (hw_nz b hvb)
    rw [← hc₁_eq, ← hc₂_eq, ← hc₃_eq, ← add_assoc, ← add_assoc] at hw_eq
    exact dvd_four_terms_impossible ht (by omega) (by omega) hc2 (by omega) (by omega)
      hcheck hc₁ hc₂ hc₃ (hw_eq ▸ hw_dvd)

private lemma checkMinHamming3_of_5 {t : List (Fin 4)} {n : ℕ}
    (h : checkMinHamming5 t n = true) : checkMinHamming3 t n = true := by
  simp only [checkMinHamming5, Bool.and_eq_true] at h
  exact h.1.1

/-- If `checkMinHamming3 t n = true` and `evalList4 (t ++ [1]) ∣ X^n - 1`, then every nonzero
codeword divisible by `evalList4 (t ++ [1])` has Hamming weight `≥ 3`. -/
theorem min_hamming_ge_three_of_check {t : List (Fin 4)} (ht : 0 < t.length) {n : ℕ} [NeZero n]
    [DecidableEq F4] (hdvdM : evalList4 (t ++ [1]) ∣ Polynomial.X ^ n - 1)
    (hcheck : checkMinHamming3 t n = true) {v : Fin n → F4} (hv : v ≠ 0)
    (hdvd : evalList4 (t ++ [1]) ∣ TauCeti.codewordToPoly v) :
    3 ≤ hammingNorm v := by
  by_contra hlt
  have hnorm_lt : hammingNorm v < 3 := not_le.mp hlt
  have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ v i ≠ 0
  have hS_lt : S.card < 3 := hnorm_lt
  interval_cases hc : S.card
  · exact absurd hc hpos.ne'
  · exact support_card_one_impossible ht hdvdM hdvd S rfl hc
  · exact support_card_two_impossible ht hdvdM hcheck hdvd S rfl hc

/-- If `checkMinHamming5 t n = true` and `evalList4 (t ++ [1]) ∣ X^n - 1`, then every nonzero
codeword divisible by `evalList4 (t ++ [1])` has Hamming weight `≥ 5`. -/
theorem min_hamming_ge_five_of_check {t : List (Fin 4)} (ht : 0 < t.length) {n : ℕ} [NeZero n]
    [DecidableEq F4] (hdvdM : evalList4 (t ++ [1]) ∣ Polynomial.X ^ n - 1)
    (hcheck : checkMinHamming5 t n = true) {v : Fin n → F4} (hv : v ≠ 0)
    (hdvd : evalList4 (t ++ [1]) ∣ TauCeti.codewordToPoly v) :
    5 ≤ hammingNorm v := by
  by_contra hlt
  have hnorm_lt : hammingNorm v < 5 := not_le.mp hlt
  have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ v i ≠ 0
  have hS_lt : S.card < 5 := hnorm_lt
  interval_cases hc : S.card
  · exact absurd hc hpos.ne'
  · exact support_card_one_impossible ht hdvdM hdvd S rfl hc
  · exact support_card_two_impossible ht hdvdM (checkMinHamming3_of_5 hcheck) hdvd S rfl hc
  · exact support_card_three_impossible ht hdvdM hcheck hdvd S rfl hc
  · exact support_card_four_impossible ht hdvdM hcheck hdvd S rfl hc

end Soundness

end Papers.arxiv_1712_02081
