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

public import Papers.arxiv_1712_02081.Example66MinDist
public import Papers.arxiv_1712_02081.QuantumCSS

/-!
# Length-`93` Quantum CSS Code `[[372, 304, 5]]_2` (`Example 6.6`)

Formalization of the second construction (`n = 93`) in `Example 6.6` of `arXiv:1712.02081v2`
(`main.tex:732–761`) over $\mathbb{F}_4 + u\mathbb{F}_4$
(`DualNumber F4`) under standard Lean axioms:

1. Explicit `21`-factor decompositions of $X^{93} - 1$ over $\mathbb{F}_4$
   (`factorization_X_pow_93_sub_one_F4`) and $X^{93} - (1 + u)$ over
   $\mathbb{F}_4 + u\mathbb{F}_4$ (`factorization_X_pow_93_sub_onePlusU_DN`).
2. Monic pairwise coprime triple `(f93, g93, h93)` with `deg f93 = 6`, `deg h93 = 5`,
   `deg g93 = 82`, `f93 * g93 * h93 = X ^ 93 - C (onePlusU F4)`, and dual-containing condition
   `f93 ∣ g93*` (`f93_dvd_reciprocal_g93`).
3. Code parameters `[93, 4^164 * 2^10, 5]` (`natCard_ex93Code`, `finrank_grayImage_ex93Code`,
   `leeMinDist_ex93Code`) and the resulting binary quantum CSS code `[[372, 304, 5]]_2`
   (`exists_cssCode_ex93`).

## Main declarations

* `Papers.arxiv_1712_02081.factors93F4`, `Papers.arxiv_1712_02081.factors93DN`,
  `Papers.arxiv_1712_02081.factorization_X_pow_93_sub_one_F4`,
  `Papers.arxiv_1712_02081.factorization_X_pow_93_sub_onePlusU_DN`.
* `Papers.arxiv_1712_02081.f93`, `Papers.arxiv_1712_02081.g93`,
  `Papers.arxiv_1712_02081.h93`, `Papers.arxiv_1712_02081.ex93Code`,
  `Papers.arxiv_1712_02081.f93_def`, `Papers.arxiv_1712_02081.g93_def`,
  `Papers.arxiv_1712_02081.h93_def`, `Papers.arxiv_1712_02081.ex93Code_def`,
  `Papers.arxiv_1712_02081.isConstacyclicCode_ex93Code`,
  `Papers.arxiv_1712_02081.f93_dvd_reciprocal_g93`.
* `Papers.arxiv_1712_02081.natCard_ex93Code`,
  `Papers.arxiv_1712_02081.finrank_grayImage_ex93Code`,
  `Papers.arxiv_1712_02081.leeMinDist_ex93Code`,
  `Papers.arxiv_1712_02081.exists_cssCode_ex93`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1712.02081v2`), Example 6.6
(second part, `n = 93`, `main.tex:732–761`).

## Formalization Notes

None (minor LaTeX typesetting typos `((x^5 + \omega^2 x^3 + \omega^2)` at `main.tex:735` and
`w^2` at `main.tex:739` in the $X^{93} - 1$ display do not alter the mathematical polynomials).
-/

public section

namespace Papers.arxiv_1712_02081

open Finset Module Polynomial

/-! ### 1. Computable Polynomial, Reciprocal, Dot-Product, and Lee-Weight Bridges -/

section ComputableBridges

private lemma dnOfCode_eq_local (x : Fin 4 × Fin 4) :
    dnOfCode x = TrivSqZeroExt.inl (f4OfCode x.1) + TrivSqZeroExt.inr (f4OfCode x.2) := rfl

private lemma dnOfCode_fst_local (x : Fin 4 × Fin 4) : (dnOfCode x).fst = f4OfCode x.1 := by
  rw [dnOfCode_eq_local, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
    add_zero]

private lemma dnOfCode_snd_local (x : Fin 4 × Fin 4) : (dnOfCode x).snd = f4OfCode x.2 := by
  rw [dnOfCode_eq_local, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
    zero_add]

private lemma evalListDN_nil_local : evalListDN [] = 0 := rfl

private lemma evalListDN_cons_local (c : Fin 4 × Fin 4) (cs : List (Fin 4 × Fin 4)) :
    evalListDN (c :: cs) = Polynomial.C (dnOfCode c) + Polynomial.X * evalListDN cs := rfl

private lemma coeff_zero_evalListDN (p : List (Fin 4 × Fin 4)) :
    (evalListDN p).coeff 0 = dnOfCode (p.headD (0, 0)) := by
  cases p <;> simp [evalListDN_nil_local, evalListDN_cons_local, dnOfCode_zero]

private lemma coeff_evalListDN_ite (p : List (Fin 4 × Fin 4)) (i : ℕ) :
    (evalListDN p).coeff i = if h : i < p.length then dnOfCode p[i] else 0 := by
  induction p generalizing i with
  | nil => simp [evalListDN_nil_local]
  | cons c cs ih =>
    cases i with
    | zero => simp [evalListDN_cons_local]
    | succ i =>
      simp only [evalListDN_cons_local, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, List.length_cons, Nat.add_lt_add_iff_right,
        List.getElem_cons_succ]

private lemma evalListDN_append (as bs : List (Fin 4 × Fin 4)) :
    evalListDN (as ++ bs) = evalListDN as + Polynomial.X ^ as.length * evalListDN bs := by
  induction as with
  | nil => simp [evalListDN_nil_local]
  | cons a as ih =>
    simp only [List.cons_append, evalListDN_cons_local, List.length_cons, ih, pow_succ']; ring

private lemma evalListDN_append_one_monic_deg (t : List (Fin 4 × Fin 4)) :
    (evalListDN (t ++ [(1, 0)])).Monic ∧
    (evalListDN (t ++ [(1, 0)])).degree = (t.length : WithBot ℕ) ∧
    (evalListDN (t ++ [(1, 0)])).natDegree = t.length := by
  have heq : evalListDN (t ++ [(1, 0)]) = evalListDN t + Polynomial.X ^ t.length := by
    rw [evalListDN_append]
    simp [evalListDN_cons_local, evalListDN_nil_local, dnOfCode_one]
  have hlt : (evalListDN t).degree < (Polynomial.X ^ t.length : (DualNumber F4)[X]).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    simp [coeff_evalListDN_ite, show ¬ (k < t.length) by omega]
  have hlt' : (evalListDN t).degree < (t.length : WithBot ℕ) := by
    rwa [← Polynomial.degree_X_pow (R := DualNumber F4)]
  have hmon : (evalListDN (t ++ [(1, 0)])).Monic := by
    rw [heq, add_comm]
    exact Polynomial.monic_X_pow_add hlt'
  have hdeg : (evalListDN (t ++ [(1, 0)])).degree = (t.length : WithBot ℕ) := by
    rw [heq, Polynomial.degree_add_eq_right_of_degree_lt hlt, Polynomial.degree_X_pow]
  have hndeg : (evalListDN (t ++ [(1, 0)])).natDegree = t.length :=
    Polynomial.natDegree_eq_of_degree_eq_some hdeg
  exact ⟨hmon, hdeg, hndeg⟩

private lemma fstPoly_evalListDN (p : List (Fin 4 × Fin 4)) :
    fstPoly (evalListDN p) = evalList4 (p.map Prod.fst) := by
  induction p with
  | nil => simp [evalListDN_nil_local]
  | cons c cs ih =>
    have hc : (dnOfCode c).fst = f4OfCode c.1 := dnOfCode_fst_local c
    simp only [evalListDN_cons_local, List.map_cons, evalList4_cons, map_add, map_mul, fstPoly_C,
      fstPoly_X, hc, ih]

private lemma evalListDN_reverse_eq (t : List (Fin 4 × Fin 4)) :
    (evalListDN (t ++ [(1, 0)])).reverse = evalListDN (t ++ [(1, 0)]).reverse := by
  set p := t ++ [(1, 0)]
  have hlen : p.length = t.length + 1 := by simp [p]
  have hdeg : (evalListDN p).natDegree = t.length := (evalListDN_append_one_monic_deg t).2.2
  rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  intro k
  by_cases hk : k ≤ t.length
  · have hlt_rev : k < p.reverse.length := by rw [List.length_reverse, hlen]; omega
    have hlt_sub : t.length - k < p.length := by omega
    rw [Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le hk, coeff_evalListDN_ite,
      coeff_evalListDN_ite]
    simp only [hlt_sub, hlt_rev, ↓reduceDIte, List.getElem_reverse]
    have hidx : p.length - 1 - k = t.length - k := by omega
    simp only [hidx]
  · have hk' : t.length < k := Nat.lt_of_not_ge hk
    have hlt_rev_deg : (evalListDN p).reverse.natDegree < k :=
      ((Polynomial.reverse_natDegree (f := evalListDN p)).trans_le (Nat.sub_le _ _)).trans_lt
        (hdeg.symm ▸ hk')
    have hnot_lt : ¬ k < p.reverse.length := by rw [List.length_reverse, hlen]; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt_rev_deg, coeff_evalListDN_ite,
      dite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lt)]

private lemma isUnit_and_reciprocalPoly_evalListDN (c0 inv0 : Fin 4 × Fin 4)
    (t : List (Fin 4 × Fin 4)) (hmul : dnMul c0 inv0 = (1, 0)) :
    ∃ h0 : IsUnit ((evalListDN ((c0 :: t) ++ [(1, 0)])).coeff 0),
      reciprocalPoly (evalListDN ((c0 :: t) ++ [(1, 0)])) h0 =
        evalListDN (scaleListDN inv0 ((c0 :: t) ++ [(1, 0)]).reverse) := by
  have hc0 : (evalListDN ((c0 :: t) ++ [(1, 0)])).coeff 0 = dnOfCode c0 := by
    simp [evalListDN_cons_local]
  have hinv_mul : dnOfCode inv0 * (evalListDN ((c0 :: t) ++ [(1, 0)])).coeff 0 = 1 := by
    rw [hc0, mul_comm, ← dnOfCode_mul, hmul, dnOfCode_one]
  have h0 : IsUnit ((evalListDN ((c0 :: t) ++ [(1, 0)])).coeff 0) :=
    IsUnit.of_mul_eq_one (dnOfCode inv0) (by rw [mul_comm, hinv_mul])
  refine ⟨h0, ?_⟩
  have hu_inv : ((h0.unit⁻¹ : (DualNumber F4)ˣ) : DualNumber F4) = dnOfCode inv0 := by
    calc ((h0.unit⁻¹ : (DualNumber F4)ˣ) : DualNumber F4)
        = ((h0.unit⁻¹ : (DualNumber F4)ˣ) : DualNumber F4) *
            ((h0.unit : DualNumber F4) * dnOfCode inv0) := by
          rw [IsUnit.unit_spec h0, mul_comm _ (dnOfCode inv0), hinv_mul, mul_one]
      _ = (((h0.unit⁻¹ * h0.unit : (DualNumber F4)ˣ) : (DualNumber F4)ˣ) : DualNumber F4) *
            dnOfCode inv0 := by rw [Units.val_mul, mul_assoc]
      _ = dnOfCode inv0 := by rw [inv_mul_cancel, Units.val_one, one_mul]
  rw [reciprocalPoly_def, hu_inv, evalListDN_reverse_eq (c0 :: t), ← evalListDN_scale]

private lemma isCoprime_triple_of_mul_X_pow_sub_onePlusU {n : ℕ} (hn : Odd n)
    {f g h : (DualNumber F4)[X]}
    (hfgh : f * g * h = Polynomial.X ^ n - Polynomial.C (onePlusU F4)) :
    IsCoprime f g ∧ IsCoprime f h ∧ IsCoprime g h := by
  have hsep : (Polynomial.X ^ n - 1 : F4[X]).Separable := separable_X_pow_sub_one_of_odd hn
  have hfst : fstPoly f * fstPoly g * fstPoly h = Polynomial.X ^ n - 1 := by
    have h1 := congrArg fstPoly hfgh
    rwa [map_mul, map_mul, fstPoly_X_pow_sub_onePlusU] at h1
  refine ⟨isCoprime_of_fstPoly (isCoprime_of_squarefree_mul
      (Squarefree.squarefree_of_dvd ⟨fstPoly h, hfst.symm⟩ hsep.squarefree)),
    isCoprime_of_fstPoly (isCoprime_of_squarefree_mul
      (Squarefree.squarefree_of_dvd ⟨fstPoly g, by rw [← hfst]; ring⟩ hsep.squarefree)),
    isCoprime_of_fstPoly (isCoprime_of_squarefree_mul
      (Squarefree.squarefree_of_dvd ⟨fstPoly f, by rw [← hfst]; ring⟩ hsep.squarefree))⟩

private lemma degree_evalListDN_lt_of_length_le {n : ℕ}
    (xs : List (Fin 4 × Fin 4)) (hlen : xs.length ≤ n) :
    (evalListDN xs).degree < (n : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_evalListDN_ite]
  exact dite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))

private def listDotDN : List (Fin 4 × Fin 4) → List (Fin 4 × Fin 4) → Fin 4 × Fin 4
  | [], _ => (0, 0)
  | _, [] => (0, 0)
  | a :: as, b :: bs => dnAdd (dnMul a b) (listDotDN as bs)

private lemma dotProduct_polyToCodeword_evalListDN :
    ∀ (as bs : List (Fin 4 × Fin 4)) (n : ℕ), as.length ≤ n → bs.length ≤ n →
      TauCeti.polyToCodeword n (evalListDN as) ⬝ᵥ TauCeti.polyToCodeword n (evalListDN bs) =
        dnOfCode (listDotDN as bs)
  | [], _, _, _, _ => by simp [evalListDN_nil_local, listDotDN, dnOfCode_zero]
  | _ :: _, [], _, _, _ => by simp [evalListDN_nil_local, listDotDN, dnOfCode_zero]
  | a :: as, b :: bs, 0, has, _ => by simp at has
  | a :: as, b :: bs, m + 1, has, hbs => by
    have has' : as.length ≤ m := by simpa using has
    have hbs' : bs.length ≤ m := by simpa using hbs
    have ih := dotProduct_polyToCodeword_evalListDN as bs m has' hbs'
    rw [dotProduct, Fin.sum_univ_succ]
    have h0 :
        TauCeti.polyToCodeword (m + 1) (evalListDN (a :: as)) 0 *
          TauCeti.polyToCodeword (m + 1) (evalListDN (b :: bs)) 0 =
          dnOfCode (dnMul a b) := by
      simp [TauCeti.polyToCodeword_apply, evalListDN_cons_local, dnOfCode_mul]
    have htail :
        (∑ j : Fin m,
          TauCeti.polyToCodeword (m + 1) (evalListDN (a :: as)) j.succ *
            TauCeti.polyToCodeword (m + 1) (evalListDN (b :: bs)) j.succ) =
          TauCeti.polyToCodeword m (evalListDN as) ⬝ᵥ
            TauCeti.polyToCodeword m (evalListDN bs) := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [TauCeti.polyToCodeword_apply, evalListDN_cons_local]
    rw [h0, htail, ih, listDotDN, dnOfCode_add]

private def f4CodeWt (a : Fin 4) : ℕ :=
  match a.1 with
  | 0 => 0
  | 1 => 2
  | _ => 1

private def dnCodeWt (x : Fin 4 × Fin 4) : ℕ :=
  f4CodeWt x.2 + f4CodeWt (f4Add x.1 x.2)

private def listLeeWeight : List (Fin 4 × Fin 4) → ℕ
  | [] => 0
  | x :: xs => dnCodeWt x + listLeeWeight xs

private lemma hammingNorm_basisF4_f4OfCode (a : Fin 4) :
    hammingNorm (basisF4.equivFun (f4OfCode a)) = f4CodeWt a := by
  fin_cases a
  · change hammingNorm (basisF4.equivFun (f4OfCode 0)) = 0
    rw [f4OfCode_zero, basisF4_equivFun_zero]; decide
  · change hammingNorm (basisF4.equivFun (f4OfCode 1)) = 2
    rw [f4OfCode_one, basisF4_equivFun_one]; decide
  · change hammingNorm (basisF4.equivFun omegaF4) = 1
    rw [basisF4_equivFun_omega]; decide
  · change hammingNorm (basisF4.equivFun (omegaF4 ^ 2)) = 1
    rw [basisF4_equivFun_omega_sq]; decide

private lemma leeWeightElem_dnOfCode (x : Fin 4 × Fin 4) :
    leeWeightElem basisF4 (dnOfCode x) = dnCodeWt x := by
  have h1 : (dnOfCode x).snd = f4OfCode x.2 := dnOfCode_snd_local x
  have h2 : (dnOfCode x).fst + (dnOfCode x).snd = f4OfCode (f4Add x.1 x.2) := by
    rw [dnOfCode_fst_local, dnOfCode_snd_local, f4OfCode_add]
  rw [leeWeightElem_def, dnCodeWt, h2, h1, hammingNorm_basisF4_f4OfCode,
    hammingNorm_basisF4_f4OfCode]

private lemma leeWeight_polyToCodeword_evalListDN :
    ∀ (xs : List (Fin 4 × Fin 4)) (n : ℕ), xs.length ≤ n →
      leeWeight basisF4 (TauCeti.polyToCodeword n (evalListDN xs)) = listLeeWeight xs
  | [], _, _ => by simp [evalListDN_nil_local, listLeeWeight]
  | _ :: _, 0, hlen => by simp at hlen
  | x :: xs, m + 1, hlen => by
    have hlen' : xs.length ≤ m := by simpa using hlen
    have ih := leeWeight_polyToCodeword_evalListDN xs m hlen'
    rw [leeWeight_def, Fin.sum_univ_succ]
    have h0 :
        leeWeightElem basisF4 (TauCeti.polyToCodeword (m + 1) (evalListDN (x :: xs)) 0) =
          dnCodeWt x := by
      simp [TauCeti.polyToCodeword_apply, evalListDN_cons_local, leeWeightElem_dnOfCode]
    have htail :
        (∑ j : Fin m,
          leeWeightElem basisF4
            (TauCeti.polyToCodeword (m + 1) (evalListDN (x :: xs)) j.succ)) =
          leeWeight basisF4 (TauCeti.polyToCodeword m (evalListDN xs)) := by
      rw [leeWeight_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [TauCeti.polyToCodeword_apply, evalListDN_cons_local]
    rw [h0, htail, ih, listLeeWeight]

private lemma reindex_checkedBy_ex {ι ρ ρ' : Type*} [Fintype ι]
    (H : Matrix ρ' ι (ZMod 2)) (e : ρ ≃ ρ') :
    (H.submatrix e id).checkedBy = H.checkedBy := by
  ext x
  rw [Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff]
  constructor
  · intro hx
    ext r
    have h := congrFun hx (e.symm r)
    change H.mulVec x (e (e.symm r)) = 0 at h
    simpa only [e.apply_symm_apply, Pi.zero_apply] using h
  · intro hx
    ext r'
    exact congrFun hx (e r')

private lemma reindex_generatedBy_ex {ι ρ ρ' : Type*} [Fintype ρ] [Fintype ρ']
    (H : Matrix ρ' ι (ZMod 2)) (e : ρ ≃ ρ') :
    (H.submatrix e id).generatedBy = H.generatedBy := by
  ext x
  rw [Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun r ↦ a (e.symm r), ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
    exact Fintype.sum_equiv e.symm _ _ fun r' ↦ by simp
  · rintro ⟨a, rfl⟩
    refine ⟨fun r' ↦ a (e r'), ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
    exact Fintype.sum_equiv e (fun r' ↦ a (e r') * H (e r') j)
      (fun r ↦ a r * H r j) fun _ ↦ rfl

private noncomputable def reindexCSSCode {ι ρ ρ' : Type*} [Fintype ι] [Fintype ρ] [Fintype ρ']
    (Q₀ : TauCeti.CSSCode (ZMod 2) ι ρ' ρ') (e : ρ ≃ ρ') :
    TauCeti.CSSCode (ZMod 2) ι ρ ρ where
  checkX := Q₀.checkX.submatrix e id
  checkZ := Q₀.checkZ.submatrix e id
  comm := by
    ext r₁ r₂
    have h := congrFun (congrFun Q₀.comm (e r₁)) (e r₂)
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq,
      Matrix.zero_apply] using h

end ComputableBridges

/-! ### 2. Factorization of $X^{93} - 1$ and $X^{93} - (1 + u)$ (`main.tex:733–752`) -/

section Length93Factorization

/-- The `21` irreducible factors of $X^{93} - 1$ over $\mathbb{F}_4$ (`main.tex:734–739`). -/
@[expose] def factors93F4 : List (List (Fin 4)) :=
  [ [1, 1],
    [2, 1],
    [3, 1],
    [1, 0, 1, 0, 0, 1],
    [2, 0, 1, 0, 0, 1],
    [1, 0, 0, 1, 0, 1],
    [2, 0, 0, 2, 0, 1],
    [3, 0, 0, 3, 0, 1],
    [2, 3, 0, 2, 3, 1],
    [2, 3, 1, 0, 3, 1],
    [1, 1, 0, 1, 1, 1],
    [1, 0, 1, 1, 1, 1],
    [2, 3, 1, 2, 0, 1],
    [1, 1, 1, 0, 1, 1],
    [1, 1, 1, 1, 0, 1],
    [2, 0, 1, 2, 3, 1],
    [3, 2, 1, 0, 2, 1],
    [3, 0, 1, 3, 2, 1],
    [3, 0, 1, 0, 0, 1],
    [3, 2, 1, 3, 0, 1],
    [3, 2, 0, 3, 2, 1] ]

/-- Verification that the `21` factors in `factors93F4` multiply to $X^{93} - 1$ over
$\mathbb{F}_4$ (`main.tex:734–739`). -/
theorem factorization_X_pow_93_sub_one_F4 :
    (factors93F4.map evalList4).prod = (Polynomial.X ^ 93 - 1 : F4[X]) := by
  have hprod : prodList4 factors93F4 = 1 :: List.replicate 92 0 ++ [1] := by decide +kernel
  rw [← evalList4_prod, hprod, evalList4_X_pow_sub_one 93]
  rfl

/-- The `21` factors of $X^{93} - (1 + u)$ over $\mathbb{F}_4 + u\mathbb{F}_4$
(`main.tex:743–751`). -/
@[expose] def factors93DN : List (List (Fin 4 × Fin 4)) :=
  [ [(1, 1), (1, 0)],
    [(2, 2), (1, 0)],
    [(3, 3), (1, 0)],
    [(1, 1), (0, 0), (1, 1), (0, 0), (0, 0), (1, 0)],
    [(2, 2), (0, 0), (1, 1), (0, 0), (0, 0), (1, 0)],
    [(3, 3), (0, 0), (1, 1), (0, 0), (0, 0), (1, 0)],
    [(3, 3), (0, 0), (0, 0), (3, 0), (0, 0), (1, 0)],
    [(1, 1), (0, 0), (1, 1), (1, 0), (1, 1), (1, 0)],
    [(1, 1), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0)],
    [(3, 3), (2, 0), (1, 1), (3, 0), (0, 0), (1, 0)],
    [(2, 2), (0, 0), (0, 0), (2, 0), (0, 0), (1, 0)],
    [(1, 1), (1, 0), (1, 1), (0, 0), (1, 1), (1, 0)],
    [(1, 1), (1, 0), (1, 1), (1, 0), (0, 0), (1, 0)],
    [(1, 1), (1, 0), (0, 0), (1, 0), (1, 1), (1, 0)],
    [(2, 2), (3, 0), (1, 1), (2, 0), (0, 0), (1, 0)],
    [(3, 3), (2, 0), (1, 1), (0, 0), (2, 2), (1, 0)],
    [(3, 3), (2, 0), (0, 0), (3, 0), (2, 2), (1, 0)],
    [(3, 3), (0, 0), (1, 1), (3, 0), (2, 2), (1, 0)],
    [(2, 2), (3, 0), (1, 1), (0, 0), (3, 3), (1, 0)],
    [(2, 2), (3, 0), (0, 0), (2, 0), (3, 3), (1, 0)],
    [(2, 2), (0, 0), (1, 1), (2, 0), (3, 3), (1, 0)] ]

/-- Verification that the `21` factors in `factors93DN` multiply to $X^{93} - (1 + u)$ over
$\mathbb{F}_4 + u\mathbb{F}_4$ (`main.tex:743–751`). -/
theorem factorization_X_pow_93_sub_onePlusU_DN :
    (factors93DN.map evalListDN).prod =
      (Polynomial.X ^ 93 - Polynomial.C (onePlusU F4) : (DualNumber F4)[X]) := by
  have hprod :
      prodListDN factors93DN = (1, 1) :: List.replicate (93 - 1) (0, 0) ++ [(1, 0)] := by
    decide +kernel
  rw [← evalListDN_prod, hprod, evalListDN_X_pow_sub_onePlusU 93 (by decide)]

end Length93Factorization

/-! ### 3. Generator Polynomials `(f93, g93, h93)` and `[93, 4^164 * 2^10, 5]` Code -/

section Length93Code

private def f93Body : List (Fin 4 × Fin 4) :=
  [(3, 0), (3, 3), (3, 0), (3, 3), (3, 0), (1, 1)]

private def h93Body : List (Fin 4 × Fin 4) :=
  [(1, 1), (0, 0), (1, 1), (1, 0), (1, 1)]

private def fh93Body : List (Fin 4 × Fin 4) :=
  [(3, 3), (3, 0), (0, 0), (3, 0), (0, 0), (1, 0),
    (1, 1), (2, 0), (0, 0), (3, 0), (0, 0)]

private def f93FstBody : List (Fin 4) :=
  [3, 3, 3, 3, 3, 1]

private def fh93FstBody : List (Fin 4) :=
  [3, 3, 0, 3, 0, 1, 1, 2, 0, 3, 0]

private def g93RemFactors : List (List (Fin 4 × Fin 4)) :=
  [ [(1, 1), (1, 0)],
    [(3, 3), (1, 0)],
    [(1, 1), (0, 0), (1, 1), (0, 0), (0, 0), (1, 0)],
    [(2, 2), (0, 0), (1, 1), (0, 0), (0, 0), (1, 0)],
    [(3, 3), (0, 0), (1, 1), (0, 0), (0, 0), (1, 0)],
    [(3, 3), (0, 0), (0, 0), (3, 0), (0, 0), (1, 0)],
    [(1, 1), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0)],
    [(3, 3), (2, 0), (1, 1), (3, 0), (0, 0), (1, 0)],
    [(2, 2), (0, 0), (0, 0), (2, 0), (0, 0), (1, 0)],
    [(1, 1), (1, 0), (1, 1), (0, 0), (1, 1), (1, 0)],
    [(1, 1), (1, 0), (1, 1), (1, 0), (0, 0), (1, 0)],
    [(1, 1), (1, 0), (0, 0), (1, 0), (1, 1), (1, 0)],
    [(2, 2), (3, 0), (1, 1), (2, 0), (0, 0), (1, 0)],
    [(3, 3), (2, 0), (1, 1), (0, 0), (2, 2), (1, 0)],
    [(3, 3), (2, 0), (0, 0), (3, 0), (2, 2), (1, 0)],
    [(3, 3), (0, 0), (1, 1), (3, 0), (2, 2), (1, 0)],
    [(2, 2), (3, 0), (1, 1), (0, 0), (3, 3), (1, 0)],
    [(2, 2), (0, 0), (1, 1), (2, 0), (3, 3), (1, 0)] ]

private def g93Mid : List (Fin 4 × Fin 4) :=
  ((prodListDN g93RemFactors).drop 1).dropLast

private lemma g93_list_eq : ((2, 0) :: g93Mid) ++ [(1, 0)] = prodListDN g93RemFactors := by
  decide +kernel

private lemma f93_list_eq :
    f93Body ++ [(1, 0)] =
      mulListDN [(2, 2), (3, 0), (0, 0), (2, 0), (3, 3), (1, 0)] [(2, 2), (1, 0)] := by
  decide

private lemma fh93_list_eq :
    fh93Body ++ [(1, 0)] = mulListDN (f93Body ++ [(1, 0)]) (h93Body ++ [(1, 0)]) := by
  decide

/-- The generator factor
$f_{93}(X) = (X^5 + \omega^2(1+u)X^4 + \omega X^3 + \omega^2 X + \omega(1+u))(X + \omega(1+u))$
of degree `6` (`main.tex:753–754`). -/
noncomputable def f93 : (DualNumber F4)[X] :=
  evalListDN (f93Body ++ [(1, 0)])

/-- The cofactor $g_{93}(X) = (X^{93} - (1 + u)) / (f_{93}(X) h_{93}(X))$ of degree `82`
(`main.tex:755`). -/
noncomputable def g93 : (DualNumber F4)[X] :=
  evalListDN (((2, 0) :: g93Mid) ++ [(1, 0)])

/-- The generator factor $h_{93}(X) = X^5 + (1+u)X^4 + X^3 + (1+u)X^2 + 1 + u$ of degree `5`
(`main.tex:755`). -/
noncomputable def h93 : (DualNumber F4)[X] :=
  evalListDN (h93Body ++ [(1, 0)])

/-- The `(1 + u)`-constacyclic code $C_{93} = \langle f_{93} h_{93}, u f_{93} g_{93} \rangle$
of length `93` over $\mathbb{F}_4 + u\mathbb{F}_4$ (`main.tex:756`). -/
noncomputable def ex93Code : TauCeti.LinearCode (DualNumber F4) (Fin 93) :=
  constacyclicPolyCode 93 (f93 * h93) (Polynomial.C DualNumber.eps * f93 * g93)

theorem f93_monic : f93.Monic := (evalListDN_append_one_monic_deg f93Body).1

theorem g93_monic : g93.Monic := (evalListDN_append_one_monic_deg ((2, 0) :: g93Mid)).1

theorem h93_monic : h93.Monic := (evalListDN_append_one_monic_deg h93Body).1

theorem f93_natDegree : f93.natDegree = 6 := (evalListDN_append_one_monic_deg f93Body).2.2

theorem g93_natDegree : g93.natDegree = 82 := by
  rw [g93, (evalListDN_append_one_monic_deg ((2, 0) :: g93Mid)).2.2]
  decide +kernel

theorem h93_natDegree : h93.natDegree = 5 := (evalListDN_append_one_monic_deg h93Body).2.2

private lemma f93_mul_h93_eq : f93 * h93 = evalListDN (fh93Body ++ [(1, 0)]) := by
  rw [f93, h93, ← evalListDN_mul, ← fh93_list_eq]

/-- Factorization `f93 * g93 * h93 = X ^ 93 - C (onePlusU F4)`. -/
theorem f93_mul_g93_mul_h93 :
    f93 * g93 * h93 = Polynomial.X ^ 93 - Polynomial.C (onePlusU F4) := by
  have hprod :
      mulListDN (fh93Body ++ [(1, 0)]) (((2, 0) :: g93Mid) ++ [(1, 0)]) =
        (1, 1) :: List.replicate (93 - 1) (0, 0) ++ [(1, 0)] := by
    decide +kernel
  rw [mul_right_comm, f93_mul_h93_eq, g93, ← evalListDN_mul, hprod,
    evalListDN_X_pow_sub_onePlusU 93 (by decide)]

/-- Definitional factorization formula for `f93` (`main.tex:753–754`). -/
theorem f93_def :
    f93 = evalListDN [(2, 2), (3, 0), (0, 0), (2, 0), (3, 3), (1, 0)] *
      evalListDN [(2, 2), (1, 0)] := by
  rw [f93, f93_list_eq, evalListDN_mul]

/-- Definitional quotient formula for `g93` (`main.tex:755`). -/
theorem g93_def :
    g93 = (Polynomial.X ^ 93 - Polynomial.C (onePlusU F4)) /ₘ (f93 * h93) := by
  have hmon : (f93 * h93).Monic := f93_monic.mul h93_monic
  rw [← f93_mul_g93_mul_h93, mul_right_comm, Polynomial.mul_divByMonic_cancel_left _ hmon]

/-- Definitional coefficient-list formula for `h93` (`main.tex:755`). -/
theorem h93_def :
    h93 = evalListDN [(1, 1), (0, 0), (1, 1), (1, 0), (1, 1), (1, 0)] := by
  rw [h93]; rfl

/-- Definitional unfolding of `ex93Code` (`main.tex:756`). -/
theorem ex93Code_def :
    ex93Code = constacyclicPolyCode 93 (f93 * h93) (Polynomial.C DualNumber.eps * f93 * g93) := by
  rw [ex93Code]

/-- `ex93Code` is a `(1 + u)`-constacyclic code of length `93` over $\mathbb{F}_4 + u\mathbb{F}_4$
(`main.tex:756`). -/
theorem isConstacyclicCode_ex93Code :
    TauCeti.IsConstacyclicCode (onePlusUUnit F4) ex93Code :=
  isConstacyclicCode_constacyclicPolyCode _ _

private lemma f93_g93_h93_coprime :
    IsCoprime f93 g93 ∧ IsCoprime f93 h93 ∧ IsCoprime g93 h93 :=
  isCoprime_triple_of_mul_X_pow_sub_onePlusU (by decide : Odd 93) f93_mul_g93_mul_h93

private lemma g93_reciprocal_spec :
    ∃ hg0 : IsUnit (g93.coeff 0),
      reciprocalPoly g93 hg0 =
        evalListDN (scaleListDN (3, 0) (((2, 0) :: g93Mid) ++ [(1, 0)]).reverse) :=
  isUnit_and_reciprocalPoly_evalListDN (2, 0) (3, 0) g93Mid (by decide)

theorem g93_isUnit_coeff_zero : IsUnit (g93.coeff 0) := g93_reciprocal_spec.choose

/-- Dual-containing divisibility `f93 ∣ g93*` (`main.tex:760`). -/
theorem f93_dvd_reciprocal_g93 : f93 ∣ reciprocalPoly g93 g93_isUnit_coeff_zero := by
  have hrec := g93_reciprocal_spec.choose_spec
  have hrem :
      hornerRemDN f93Body (scaleListDN (3, 0) (((2, 0) :: g93Mid) ++ [(1, 0)]).reverse) =
        List.replicate f93Body.length (0, 0) := by
    decide +kernel
  rw [f93, hrec]
  exact dvd_evalListDN_of_hornerRemDN f93Body _ (by decide) hrem

/-- `ex93Code` contains its Euclidean dual (`main.tex:760`). -/
theorem euclideanDual_le_ex93Code : Submodule.euclideanDual ex93Code ≤ ex93Code := by
  have _ : Fintype F4 := Fintype.ofFinite F4
  have hm : Fintype.card F4 = 2 ^ 2 := by rw [← Nat.card_eq_fintype_card, card_F4]; norm_num
  exact (euclideanDual_le_iff_dvd_reciprocal hm (by decide : Odd 93) f93_monic g93_monic
    h93_monic f93_g93_h93_coprime.1 f93_g93_h93_coprime.2.1 f93_g93_h93_coprime.2.2
    f93_mul_g93_mul_h93 g93_isUnit_coeff_zero).mpr f93_dvd_reciprocal_g93

/-- Cardinality `Nat.card ex93Code = 4 ^ 164 * 2 ^ 10` (`main.tex:759`). -/
theorem natCard_ex93Code : Nat.card ex93Code = 4 ^ 164 * 2 ^ 10 := by
  have _ : Fintype F4 := Fintype.ofFinite F4
  have hm : Fintype.card F4 = 2 ^ 2 := by rw [← Nat.card_eq_fintype_card, card_F4]; norm_num
  have h_is := isUnit_coeff_zero_factors (n := 93) f93_mul_g93_mul_h93
  have hc := (constacyclicPolyCode_natCard_and_dual hm (by decide : Odd 93)
    f93_monic g93_monic h93_monic f93_g93_h93_coprime.1 f93_g93_h93_coprime.2.1
    f93_g93_h93_coprime.2.2 f93_mul_g93_mul_h93 h_is.1 h_is.2.1 h_is.2.2).1
  change Nat.card ex93Code = _ at hc
  rw [hc, g93_natDegree, h93_natDegree]
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]

/-- Binary Gray-image dimension `Module.finrank (ZMod 2) (grayImage basisF4 ex93Code) = 338`. -/
theorem finrank_grayImage_ex93Code :
    Module.finrank (ZMod 2) (grayImage basisF4 ex93Code) = 338 := by
  have _ : Fintype F4 := Fintype.ofFinite F4
  have hm : Fintype.card F4 = 2 ^ 2 := by rw [← Nat.card_eq_fintype_card, card_F4]; norm_num
  have hfin := finrank_grayImage_constacyclicPolyCode hm (by decide : Odd 93) basisF4
    f93_monic g93_monic h93_monic f93_g93_h93_coprime.1 f93_g93_h93_coprime.2.1
    f93_g93_h93_coprime.2.2 f93_mul_g93_mul_h93
  change Module.finrank (ZMod 2) (grayImage basisF4 ex93Code) = _ at hfin
  rw [hfin, g93_natDegree, h93_natDegree]

private def c93List : List (Fin 4 × Fin 4) :=
  [(2, 0), (2, 2)] ++ List.replicate 5 (0, 0) ++ [(2, 2)] ++ List.replicate 14 (0, 0) ++
    [(2, 0)] ++ List.replicate 39 (0, 0) ++ [(2, 0)]

private noncomputable def c93Witness : Fin 93 → DualNumber F4 :=
  TauCeti.polyToCodeword 93 (evalListDN c93List)

private lemma c93Witness_mem : c93Witness ∈ ex93Code := by
  rw [ex93Code, mem_constacyclicPolyCode]
  have hdeg : (evalListDN c93List).degree < (93 : WithBot ℕ) :=
    degree_evalListDN_lt_of_length_le c93List (by decide)
  rw [c93Witness, TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hdeg]
  have hrem : hornerRemDN fh93Body c93List = List.replicate fh93Body.length (0, 0) := by
    decide +kernel
  obtain ⟨q, hq⟩ := dvd_evalListDN_of_hornerRemDN fh93Body c93List (by decide) hrem
  rw [← f93_mul_h93_eq] at hq
  rw [hq]
  exact Ideal.mul_mem_right q _ (Ideal.subset_span (Set.mem_insert _ _))

private lemma c93Witness_not_mem_dual : c93Witness ∉ Submodule.euclideanDual ex93Code := by
  intro hc_dual
  rw [Submodule.mem_euclideanDual] at hc_dual
  let fh93Cw : Fin 93 → DualNumber F4 :=
    TauCeti.polyToCodeword 93 (evalListDN (fh93Body ++ [(1, 0)]))
  have hfh93_mem : fh93Cw ∈ ex93Code := by
    rw [ex93Code, mem_constacyclicPolyCode]
    have hdeg : (evalListDN (fh93Body ++ [(1, 0)])).degree < (93 : WithBot ℕ) :=
      degree_evalListDN_lt_of_length_le _ (by decide)
    rw [TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hdeg, ← f93_mul_h93_eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hdot0 := hc_dual fh93Cw hfh93_mem
  have hdot :
      fh93Cw ⬝ᵥ c93Witness = dnOfCode (listDotDN (fh93Body ++ [(1, 0)]) c93List) :=
    dotProduct_polyToCodeword_evalListDN (fh93Body ++ [(1, 0)]) c93List 93 (by decide) (by decide)
  rw [hdot0, ← dnOfCode_zero] at hdot
  have hne : listDotDN (fh93Body ++ [(1, 0)]) c93List ≠ (0, 0) := by decide
  exact hne (dnOfCode_injective hdot.symm)

private lemma c93Witness_leeWeight : leeWeight basisF4 c93Witness = 5 := by
  rw [c93Witness, leeWeight_polyToCodeword_evalListDN c93List 93 (by decide)]
  decide

private lemma c93Witness_ne_zero : c93Witness ≠ 0 := by
  intro h0
  have hw := c93Witness_leeWeight
  rw [h0, leeWeight_zero] at hw
  omega

/-- Minimum Lee distance `leeMinDist basisF4 ex93Code = 5` (`main.tex:759`). -/
theorem leeMinDist_ex93Code :
    leeMinDist basisF4 (ex93Code : Set (Fin 93 → DualNumber F4)) = 5 := by
  classical
  have hfst_fh_dvd : fstPoly (f93 * h93) ∣ Polynomial.X ^ 93 - 1 := by
    obtain ⟨q, hq⟩ := (⟨g93, by
      calc Polynomial.X ^ 93 - Polynomial.C (onePlusU F4)
          = f93 * g93 * h93 := f93_mul_g93_mul_h93.symm
        _ = f93 * h93 * g93 := by ring⟩ :
      f93 * h93 ∣ Polynomial.X ^ 93 - Polynomial.C (onePlusU F4))
    refine ⟨fstPoly q, ?_⟩
    have h1 := congrArg fstPoly hq
    rwa [fstPoly_X_pow_sub_onePlusU, map_mul] at h1
  have hfst_f_dvd : fstPoly f93 ∣ Polynomial.X ^ 93 - 1 :=
    dvd_trans (map_dvd fstPoly (dvd_mul_right f93 h93)) hfst_fh_dvd
  have hfst_fh_eq : fstPoly (f93 * h93) = evalList4 (fh93FstBody ++ [1]) := by
    rw [f93_mul_h93_eq, fstPoly_evalListDN]
    congr 1
  have hfst_f_eq : fstPoly f93 = evalList4 (f93FstBody ++ [1]) := by
    rw [f93, fstPoly_evalListDN]
    congr 1
  have hdvdM_fh : evalList4 (fh93FstBody ++ [1]) ∣ Polynomial.X ^ 93 - 1 :=
    hfst_fh_eq ▸ hfst_fh_dvd
  have hdvdM_f : evalList4 (f93FstBody ++ [1]) ∣ Polynomial.X ^ 93 - 1 :=
    hfst_f_eq ▸ hfst_f_dvd
  have hcheck5 : checkMinHamming5 fh93FstBody 93 = true := by decide +kernel
  have hcheck3 : checkMinHamming3 f93FstBody 93 = true := by decide +kernel
  have hge5 : 5 ≤ leeMinDist basisF4 (ex93Code : Set (Fin 93 → DualNumber F4)) := by
    refine leeMinDist_ge_five_of_hamming_bounds f93_monic h93_monic f93_mul_g93_mul_h93
      ⟨c93Witness, c93Witness_mem, c93Witness_ne_zero⟩ ?_ ?_
    · intro v hv hdvd
      rw [hfst_fh_eq] at hdvd
      exact min_hamming_ge_five_of_check (by decide) hdvdM_fh hcheck5 hv hdvd
    · intro v hv hdvd
      rw [hfst_f_eq] at hdvd
      exact min_hamming_ge_three_of_check (by decide) hdvdM_f hcheck3 hv hdvd
  apply le_antisymm _ hge5
  rw [leeMinDist_eq_sInf_leeWeight]
  exact Nat.sInf_le ⟨c93Witness, c93Witness_mem, c93Witness_ne_zero, c93Witness_leeWeight⟩

/-- Binary quantum CSS code `Q' = [[372, 304, 5]]_2` obtained from `ex93Code` via `Theorem 6.5`
(`main.tex:760`). -/
theorem exists_cssCode_ex93 :
    ∃ Q : TauCeti.CSSCode (ZMod 2) (Fin 372) (Fin 34) (Fin 34),
      Q.codeX = grayImage basisF4 ex93Code ∧
      Q.codeZ = grayImage basisF4 ex93Code ∧
      Q.stabX = Submodule.euclideanDual (grayImage basisF4 ex93Code) ∧
      Q.stabZ = Submodule.euclideanDual (grayImage basisF4 ex93Code) ∧
      Q.logicalQubits = 304 ∧
      Q.minDist = 5 := by
  have _ : Fintype F4 := Fintype.ofFinite F4
  have hm : Fintype.card F4 = 2 ^ 2 := by rw [← Nat.card_eq_fintype_card, card_F4]; norm_num
  let Q₀ := cssCodeOfConstacyclic hm (by decide : Odd 93) basisF4
    isTraceOrthogonalBasis_basisF4 f93_monic g93_monic h93_monic f93_g93_h93_coprime.1
    f93_g93_h93_coprime.2.1 f93_g93_h93_coprime.2.2 f93_mul_g93_mul_h93
    g93_isUnit_coeff_zero f93_dvd_reciprocal_g93
  have hdim_eq : 2 * 2 * 93 - (2 * 2 * g93.natDegree + 2 * h93.natDegree) = 34 := by
    rw [g93_natDegree, h93_natDegree]
  let e : Fin 34 ≃ Fin (2 * 2 * 93 - (2 * 2 * g93.natDegree + 2 * h93.natDegree)) :=
    finCongr hdim_eq.symm
  let Q : TauCeti.CSSCode (ZMod 2) (Fin 372) (Fin 34) (Fin 34) := reindexCSSCode Q₀ e
  have hcodeX : Q.codeX = grayImage basisF4 ex93Code := by
    rw [TauCeti.CSSCode.codeX_def]
    change (Q₀.checkZ.submatrix e id).checkedBy = _
    rw [reindex_checkedBy_ex, ← TauCeti.CSSCode.codeX_def]
    exact cssCodeOfConstacyclic_codeX hm (by decide : Odd 93) basisF4
      isTraceOrthogonalBasis_basisF4 f93_monic g93_monic h93_monic f93_g93_h93_coprime.1
      f93_g93_h93_coprime.2.1 f93_g93_h93_coprime.2.2 f93_mul_g93_mul_h93
      g93_isUnit_coeff_zero f93_dvd_reciprocal_g93
  have hcodeZ : Q.codeZ = grayImage basisF4 ex93Code := by
    rw [TauCeti.CSSCode.codeZ_def]
    change (Q₀.checkX.submatrix e id).checkedBy = _
    rw [reindex_checkedBy_ex, ← TauCeti.CSSCode.codeZ_def]
    exact cssCodeOfConstacyclic_codeZ hm (by decide : Odd 93) basisF4
      isTraceOrthogonalBasis_basisF4 f93_monic g93_monic h93_monic f93_g93_h93_coprime.1
      f93_g93_h93_coprime.2.1 f93_g93_h93_coprime.2.2 f93_mul_g93_mul_h93
      g93_isUnit_coeff_zero f93_dvd_reciprocal_g93
  have hstabX : Q.stabX = Submodule.euclideanDual (grayImage basisF4 ex93Code) := by
    rw [TauCeti.CSSCode.stabX_def]
    change (Q₀.checkX.submatrix e id).generatedBy = _
    rw [reindex_generatedBy_ex, ← TauCeti.CSSCode.stabX_def]
    exact cssCodeOfConstacyclic_stabX hm (by decide : Odd 93) basisF4
      isTraceOrthogonalBasis_basisF4 f93_monic g93_monic h93_monic f93_g93_h93_coprime.1
      f93_g93_h93_coprime.2.1 f93_g93_h93_coprime.2.2 f93_mul_g93_mul_h93
      g93_isUnit_coeff_zero f93_dvd_reciprocal_g93
  have hstabZ : Q.stabZ = Submodule.euclideanDual (grayImage basisF4 ex93Code) := by
    rw [TauCeti.CSSCode.stabZ_def]
    change (Q₀.checkZ.submatrix e id).generatedBy = _
    rw [reindex_generatedBy_ex, ← TauCeti.CSSCode.stabZ_def]
    exact cssCodeOfConstacyclic_stabZ hm (by decide : Odd 93) basisF4
      isTraceOrthogonalBasis_basisF4 f93_monic g93_monic h93_monic f93_g93_h93_coprime.1
      f93_g93_h93_coprime.2.1 f93_g93_h93_coprime.2.2 f93_mul_g93_mul_h93
      g93_isUnit_coeff_zero f93_dvd_reciprocal_g93
  have hdimX : Module.finrank (ZMod 2) Q.codeX = 372 - Q.checkZ.rank := by
    rw [TauCeti.CSSCode.codeX_def, Matrix.finrank_checkedBy, Fintype.card_fin]
  rw [hcodeX, finrank_grayImage_ex93Code] at hdimX
  have hdimZ : Module.finrank (ZMod 2) Q.codeZ = 372 - Q.checkX.rank := by
    rw [TauCeti.CSSCode.codeZ_def, Matrix.finrank_checkedBy, Fintype.card_fin]
  rw [hcodeZ, finrank_grayImage_ex93Code] at hdimZ
  have hrkX : Q.checkX.rank ≤ 372 := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width Q.checkX
  have hrkZ : Q.checkZ.rank ≤ 372 := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width Q.checkZ
  have hlog : Q.logicalQubits = 304 := by
    rw [TauCeti.CSSCode.logicalQubits_def, Fintype.card_fin]
    omega
  have hmin : Q.minDist = 5 := by
    refine cssCode_minDist_eq_of_witness basisF4 isTraceOrthogonalBasis_basisF4 ex93Code Q
      hcodeX hcodeZ hstabX hstabZ (by omega) leeMinDist_ex93Code.ge
      ⟨c93Witness, c93Witness_mem, c93Witness_not_mem_dual, c93Witness_leeWeight⟩
  exact ⟨Q, hcodeX, hcodeZ, hstabX, hstabZ, hlog, hmin⟩

end Length93Code

end Papers.arxiv_1712_02081
