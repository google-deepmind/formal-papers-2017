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
# Length-`85` Quantum CSS Code `[[340, 276, 5]]_2` (`Example 6.6`)

Formalization of the first construction (`n = 85`) in `Example 6.6` of `arXiv:1712.02081v2`
(`main.tex:695–731`) over $\mathbb{F}_4 + u\mathbb{F}_4$
(`DualNumber F4`) under standard Lean axioms:

1. Explicit `23`-factor decomposition of $X^{85} - 1$ over $\mathbb{F}_4$, explicit disproof of the
   printed factorization of $X^{85} - (1 + u)$ at `main.tex:711`
   (`printed_X_pow_85_sub_onePlusU_ne`, whose 5th printed factor has constant term `1` instead of
   `1 + u`), and verification of the repaired `23`-factorization
   (`repaired_X_pow_85_sub_onePlusU_eq`).
2. Monic pairwise coprime triple `(f85, g85, h85)` with `h85 = 1`, `deg f85 = 8`, `deg g85 = 77`,
   `f85 * g85 * h85 = X ^ 85 - C (onePlusU F4)`, and dual-containing condition `f85 ∣ g85*`
   (`f85_dvd_reciprocal_g85`).
3. Code parameters `[85, 4^154, 5]` (`natCard_ex85Code`, `finrank_grayImage_ex85Code`,
   `leeMinDist_ex85Code`) and the resulting binary quantum CSS code `[[340, 276, 5]]_2`
   (`exists_cssCode_ex85`).

## Main declarations

* `Papers.arxiv_1712_02081.factors85F4`, `Papers.arxiv_1712_02081.factors85DNPrinted`,
  `Papers.arxiv_1712_02081.factors85DNRepaired`,
  `Papers.arxiv_1712_02081.factorization_X_pow_85_sub_one_F4`,
  `Papers.arxiv_1712_02081.printed_X_pow_85_sub_onePlusU_ne`,
  `Papers.arxiv_1712_02081.repaired_X_pow_85_sub_onePlusU_eq`.
* `Papers.arxiv_1712_02081.f85`, `Papers.arxiv_1712_02081.g85`,
  `Papers.arxiv_1712_02081.h85`, `Papers.arxiv_1712_02081.ex85Code`,
  `Papers.arxiv_1712_02081.f85_def`, `Papers.arxiv_1712_02081.g85_def`,
  `Papers.arxiv_1712_02081.h85_def`, `Papers.arxiv_1712_02081.ex85Code_def`,
  `Papers.arxiv_1712_02081.isConstacyclicCode_ex85Code`,
  `Papers.arxiv_1712_02081.f85_dvd_reciprocal_g85`.
* `Papers.arxiv_1712_02081.natCard_ex85Code`,
  `Papers.arxiv_1712_02081.finrank_grayImage_ex85Code`,
  `Papers.arxiv_1712_02081.leeMinDist_ex85Code`,
  `Papers.arxiv_1712_02081.exists_cssCode_ex85`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1712.02081v2`), Example 6.6
(first part, `n = 85`, `main.tex:695–731`).

## Formalization Notes

* At `main.tex:711`, the 5th printed factor of $x^{85} - (1 + u)$ is written
  $((1+u)x^4 + \omega x^3 + (1+u)\omega^2 x^2 + 1)$ with constant term $1$ instead of $1 + u$.
  `printed_X_pow_85_sub_onePlusU_ne` proves the printed product does not equal
  $X^{85} - (1 + u)$, and `repaired_X_pow_85_sub_onePlusU_eq` verifies the corrected
  `23`-factorization (`(1 + u)` constant term).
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

/-! ### 2. Factorization of $X^{85} - 1$ and $X^{85} - (1 + u)$ (`main.tex:699–721`) -/

section Length85Factorization

/-- The `23` irreducible factors of $X^{85} - 1$ over $\mathbb{F}_4$ (`main.tex:700–706`). -/
@[expose] def factors85F4 : List (List (Fin 4)) :=
  [ [1, 1],
    [1, 2, 1],
    [1, 3, 1],
    [1, 2, 1, 0, 1],
    [1, 3, 1, 3, 1],
    [1, 3, 2, 0, 1],
    [1, 2, 3, 0, 1],
    [1, 2, 0, 1, 1],
    [1, 3, 0, 1, 1],
    [1, 1, 2, 1, 1],
    [1, 1, 3, 1, 1],
    [1, 3, 3, 2, 1],
    [1, 0, 3, 2, 1],
    [1, 2, 3, 3, 1],
    [1, 1, 0, 3, 1],
    [1, 1, 0, 2, 1],
    [1, 0, 1, 3, 1],
    [1, 3, 2, 2, 1],
    [1, 0, 1, 2, 1],
    [1, 2, 1, 2, 1],
    [1, 3, 1, 0, 1],
    [1, 0, 2, 3, 1],
    [1, 2, 2, 3, 1] ]

/-- Verification that the `23` factors in `factors85F4` multiply to $X^{85} - 1$ over
$\mathbb{F}_4$ (`main.tex:700–706`). -/
theorem factorization_X_pow_85_sub_one_F4 :
    (factors85F4.map evalList4).prod = (Polynomial.X ^ 85 - 1 : F4[X]) := by
  have hprod : prodList4 factors85F4 = 1 :: List.replicate 84 0 ++ [1] := by decide +kernel
  rw [← evalList4_prod, hprod, evalList4_X_pow_sub_one 85]
  rfl

/-- The `23` printed factors of $X^{85} - (1 + u)$ over $\mathbb{F}_4 + u\mathbb{F}_4$ as written
in `main.tex:710–720` (where the 5th factor has constant term `1` instead of `1 + u`). -/
@[expose] def factors85DNPrinted : List (List (Fin 4 × Fin 4)) :=
  [ [(1, 1), (1, 0)],
    [(1, 1), (2, 0), (1, 1)],
    [(1, 1), (2, 0), (1, 1), (0, 0), (1, 1)],
    [(1, 1), (3, 0), (3, 3), (2, 0), (1, 1)],
    [(1, 0), (0, 0), (3, 3), (2, 0), (1, 1)],
    [(1, 1), (0, 0), (2, 2), (3, 0), (1, 1)],
    [(1, 1), (2, 0), (2, 2), (3, 0), (1, 1)],
    [(1, 1), (3, 0), (2, 2), (2, 0), (1, 1)],
    [(1, 1), (0, 0), (1, 1), (2, 0), (1, 1)],
    [(1, 1), (2, 0), (1, 1), (2, 0), (1, 1)],
    [(1, 1), (3, 0), (1, 1), (0, 0), (1, 1)],
    [(1, 1), (2, 0), (3, 3), (3, 0), (1, 1)],
    [(1, 1), (1, 0), (0, 0), (3, 0), (1, 1)],
    [(1, 1), (3, 0), (2, 2), (0, 0), (1, 1)],
    [(1, 1), (2, 0), (3, 3), (0, 0), (1, 1)],
    [(1, 1), (1, 0), (2, 2), (1, 0), (1, 1)],
    [(1, 1), (3, 0), (0, 0), (1, 0), (1, 1)],
    [(1, 1), (2, 0), (0, 0), (1, 0), (1, 1)],
    [(1, 1), (1, 0), (3, 3), (1, 0), (1, 1)],
    [(1, 1), (3, 0), (1, 1)],
    [(1, 1), (3, 0), (1, 1), (3, 0), (1, 1)],
    [(1, 1), (1, 0), (0, 0), (2, 0), (1, 1)],
    [(1, 1), (0, 0), (1, 1), (3, 0), (1, 1)] ]

/-- Repaired `23` factors of $X^{85} - (1 + u)$ over $\mathbb{F}_4 + u\mathbb{F}_4$ with
constant term `(1, 1)` (`1 + u`) in the 5th factor. -/
@[expose] def factors85DNRepaired : List (List (Fin 4 × Fin 4)) :=
  [ [(1, 1), (1, 0)],
    [(1, 1), (2, 0), (1, 1)],
    [(1, 1), (2, 0), (1, 1), (0, 0), (1, 1)],
    [(1, 1), (3, 0), (3, 3), (2, 0), (1, 1)],
    [(1, 1), (0, 0), (3, 3), (2, 0), (1, 1)],
    [(1, 1), (0, 0), (2, 2), (3, 0), (1, 1)],
    [(1, 1), (2, 0), (2, 2), (3, 0), (1, 1)],
    [(1, 1), (3, 0), (2, 2), (2, 0), (1, 1)],
    [(1, 1), (0, 0), (1, 1), (2, 0), (1, 1)],
    [(1, 1), (2, 0), (1, 1), (2, 0), (1, 1)],
    [(1, 1), (3, 0), (1, 1), (0, 0), (1, 1)],
    [(1, 1), (2, 0), (3, 3), (3, 0), (1, 1)],
    [(1, 1), (1, 0), (0, 0), (3, 0), (1, 1)],
    [(1, 1), (3, 0), (2, 2), (0, 0), (1, 1)],
    [(1, 1), (2, 0), (3, 3), (0, 0), (1, 1)],
    [(1, 1), (1, 0), (2, 2), (1, 0), (1, 1)],
    [(1, 1), (3, 0), (0, 0), (1, 0), (1, 1)],
    [(1, 1), (2, 0), (0, 0), (1, 0), (1, 1)],
    [(1, 1), (1, 0), (3, 3), (1, 0), (1, 1)],
    [(1, 1), (3, 0), (1, 1)],
    [(1, 1), (3, 0), (1, 1), (3, 0), (1, 1)],
    [(1, 1), (1, 0), (0, 0), (2, 0), (1, 1)],
    [(1, 1), (0, 0), (1, 1), (3, 0), (1, 1)] ]

/-- Statement-discrepancy disproof (`main.tex:711`, `arXiv:1712.02081v2`): the printed product
of the `23` factors at `main.tex:710–720` does not equal $X^{85} - (1 + u)$ because the 5th factor
has constant term `1` rather than `1 + u`. -/
theorem printed_X_pow_85_sub_onePlusU_ne :
    (factors85DNPrinted.map evalListDN).prod ≠
      (Polynomial.X ^ 85 - Polynomial.C (onePlusU F4) : (DualNumber F4)[X]) := by
  intro heq
  rw [← evalListDN_prod, ← evalListDN_X_pow_sub_onePlusU 85 (by decide)] at heq
  have h0 := congrArg (fun p : (DualNumber F4)[X] ↦ p.coeff 0) heq
  rw [coeff_zero_evalListDN, coeff_zero_evalListDN, List.cons_append, List.headD_cons] at h0
  have hne : (prodListDN factors85DNPrinted).headD (0, 0) ≠ (1, 1) := by decide +kernel
  exact hne (dnOfCode_injective h0)

/-- Verification that the repaired `23` factors in `factors85DNRepaired` multiply to
$X^{85} - (1 + u)$ over $\mathbb{F}_4 + u\mathbb{F}_4$. -/
theorem repaired_X_pow_85_sub_onePlusU_eq :
    (factors85DNRepaired.map evalListDN).prod =
      (Polynomial.X ^ 85 - Polynomial.C (onePlusU F4) : (DualNumber F4)[X]) := by
  have hprod :
      prodListDN factors85DNRepaired = (1, 1) :: List.replicate (85 - 1) (0, 0) ++ [(1, 0)] := by
    decide +kernel
  rw [← evalListDN_prod, hprod, evalListDN_X_pow_sub_onePlusU 85 (by decide)]

end Length85Factorization

/-! ### 3. Generator Polynomials `(f85, g85, h85)` and `[85, 4^154, 5]` Code -/

section Length85Code

private def f85Body : List (Fin 4 × Fin 4) :=
  [(1, 0), (0, 0), (3, 0), (3, 3), (1, 0), (2, 2), (2, 0), (0, 0)]

private def f85FstBody : List (Fin 4) :=
  [1, 0, 3, 3, 1, 2, 2, 0]

private def g85RemFactors : List (List (Fin 4 × Fin 4)) :=
  [ [(1, 1), (1, 0)],
    [(1, 1), (2, 0), (1, 1)],
    [(1, 1), (2, 0), (1, 1), (0, 0), (1, 1)],
    [(1, 1), (0, 0), (3, 3), (2, 0), (1, 1)],
    [(1, 1), (0, 0), (2, 2), (3, 0), (1, 1)],
    [(1, 1), (2, 0), (2, 2), (3, 0), (1, 1)],
    [(1, 1), (0, 0), (1, 1), (2, 0), (1, 1)],
    [(1, 1), (2, 0), (1, 1), (2, 0), (1, 1)],
    [(1, 1), (3, 0), (1, 1), (0, 0), (1, 1)],
    [(1, 1), (2, 0), (3, 3), (3, 0), (1, 1)],
    [(1, 1), (1, 0), (0, 0), (3, 0), (1, 1)],
    [(1, 1), (3, 0), (2, 2), (0, 0), (1, 1)],
    [(1, 1), (2, 0), (3, 3), (0, 0), (1, 1)],
    [(1, 1), (1, 0), (2, 2), (1, 0), (1, 1)],
    [(1, 1), (3, 0), (0, 0), (1, 0), (1, 1)],
    [(1, 1), (2, 0), (0, 0), (1, 0), (1, 1)],
    [(1, 1), (1, 0), (3, 3), (1, 0), (1, 1)],
    [(1, 1), (3, 0), (1, 1)],
    [(1, 1), (3, 0), (1, 1), (3, 0), (1, 1)],
    [(1, 1), (1, 0), (0, 0), (2, 0), (1, 1)],
    [(1, 1), (0, 0), (1, 1), (3, 0), (1, 1)] ]

private def g85Mid : List (Fin 4 × Fin 4) :=
  ((prodListDN g85RemFactors).drop 1).dropLast

private lemma g85_list_eq : ((1, 1) :: g85Mid) ++ [(1, 0)] = prodListDN g85RemFactors := by
  decide +kernel

private lemma f85_list_eq :
    f85Body ++ [(1, 0)] =
      mulListDN [(1, 1), (3, 0), (2, 2), (2, 0), (1, 1)]
        [(1, 1), (3, 0), (3, 3), (2, 0), (1, 1)] := by
  decide

/-- The generator factor
$f_{85}(X) = ((1+u)X^4 + \omega X^3 + \omega(1+u)X^2 + \omega^2 X + 1+u)
((1+u)X^4 + \omega X^3 + \omega^2(1+u)X^2 + \omega^2 X + 1+u)$ (`main.tex:722–724`). -/
noncomputable def f85 : (DualNumber F4)[X] :=
  evalListDN (f85Body ++ [(1, 0)])

/-- The cofactor $g_{85}(X) = (X^{85} - (1 + u)) / (f_{85}(X) h_{85}(X))$ of degree `77`
(`main.tex:725`). -/
noncomputable def g85 : (DualNumber F4)[X] :=
  evalListDN (((1, 1) :: g85Mid) ++ [(1, 0)])

/-- The trivial factor $h_{85}(X) = 1$ (`main.tex:724`). -/
noncomputable def h85 : (DualNumber F4)[X] := 1

/-- The `(1 + u)`-constacyclic code $C_{85} = \langle f_{85} h_{85}, u f_{85} g_{85} \rangle$
of length `85` over $\mathbb{F}_4 + u\mathbb{F}_4$ (`main.tex:726`). -/
noncomputable def ex85Code : TauCeti.LinearCode (DualNumber F4) (Fin 85) :=
  constacyclicPolyCode 85 (f85 * h85) (Polynomial.C DualNumber.eps * f85 * g85)

theorem f85_monic : f85.Monic := (evalListDN_append_one_monic_deg f85Body).1

theorem g85_monic : g85.Monic := (evalListDN_append_one_monic_deg ((1, 1) :: g85Mid)).1

theorem h85_monic : h85.Monic := Polynomial.monic_one

theorem f85_natDegree : f85.natDegree = 8 := (evalListDN_append_one_monic_deg f85Body).2.2

theorem g85_natDegree : g85.natDegree = 77 := by
  rw [g85, (evalListDN_append_one_monic_deg ((1, 1) :: g85Mid)).2.2]
  decide +kernel

theorem h85_natDegree : h85.natDegree = 0 := Polynomial.natDegree_one

/-- Factorization `f85 * g85 * h85 = X ^ 85 - C (onePlusU F4)`. -/
theorem f85_mul_g85_mul_h85 :
    f85 * g85 * h85 = Polynomial.X ^ 85 - Polynomial.C (onePlusU F4) := by
  have hprod :
      mulListDN (f85Body ++ [(1, 0)]) (((1, 1) :: g85Mid) ++ [(1, 0)]) =
        (1, 1) :: List.replicate (85 - 1) (0, 0) ++ [(1, 0)] := by
    decide +kernel
  rw [f85, g85, h85, mul_one, ← evalListDN_mul, hprod, evalListDN_X_pow_sub_onePlusU 85 (by decide)]

/-- Definitional factorization formula for `f85` (`main.tex:722–724`). -/
theorem f85_def :
    f85 = evalListDN [(1, 1), (3, 0), (2, 2), (2, 0), (1, 1)] *
      evalListDN [(1, 1), (3, 0), (3, 3), (2, 0), (1, 1)] := by
  rw [f85, f85_list_eq, evalListDN_mul]

/-- Definitional quotient formula for `g85` (`main.tex:725`). -/
theorem g85_def :
    g85 = (Polynomial.X ^ 85 - Polynomial.C (onePlusU F4)) /ₘ (f85 * h85) := by
  have hmon : (f85 * h85).Monic := f85_monic.mul h85_monic
  rw [← f85_mul_g85_mul_h85, mul_right_comm, Polynomial.mul_divByMonic_cancel_left _ hmon]

/-- Definitional equality `h85 = 1` (`main.tex:724`). -/
theorem h85_def : h85 = 1 := by rw [h85]

/-- Definitional unfolding of `ex85Code` (`main.tex:726`). -/
theorem ex85Code_def :
    ex85Code = constacyclicPolyCode 85 (f85 * h85) (Polynomial.C DualNumber.eps * f85 * g85) := by
  rw [ex85Code]

/-- `ex85Code` is a `(1 + u)`-constacyclic code of length `85` over $\mathbb{F}_4 + u\mathbb{F}_4$
(`main.tex:726–727`). -/
theorem isConstacyclicCode_ex85Code :
    TauCeti.IsConstacyclicCode (onePlusUUnit F4) ex85Code :=
  isConstacyclicCode_constacyclicPolyCode _ _

private lemma f85_g85_h85_coprime :
    IsCoprime f85 g85 ∧ IsCoprime f85 h85 ∧ IsCoprime g85 h85 :=
  isCoprime_triple_of_mul_X_pow_sub_onePlusU (by decide : Odd 85) f85_mul_g85_mul_h85

private lemma g85_reciprocal_spec :
    ∃ hg0 : IsUnit (g85.coeff 0),
      reciprocalPoly g85 hg0 =
        evalListDN (scaleListDN (1, 1) (((1, 1) :: g85Mid) ++ [(1, 0)]).reverse) :=
  isUnit_and_reciprocalPoly_evalListDN (1, 1) (1, 1) g85Mid (by decide)

theorem g85_isUnit_coeff_zero : IsUnit (g85.coeff 0) := g85_reciprocal_spec.choose

/-- Dual-containing divisibility `f85 ∣ g85*` (`main.tex:728`). -/
theorem f85_dvd_reciprocal_g85 : f85 ∣ reciprocalPoly g85 g85_isUnit_coeff_zero := by
  have hrec := g85_reciprocal_spec.choose_spec
  have hrem :
      hornerRemDN f85Body (scaleListDN (1, 1) (((1, 1) :: g85Mid) ++ [(1, 0)]).reverse) =
        List.replicate f85Body.length (0, 0) := by
    decide +kernel
  rw [f85, hrec]
  exact dvd_evalListDN_of_hornerRemDN f85Body _ (by decide) hrem

/-- `ex85Code` contains its Euclidean dual (`main.tex:728`). -/
theorem euclideanDual_le_ex85Code : Submodule.euclideanDual ex85Code ≤ ex85Code := by
  have _ : Fintype F4 := Fintype.ofFinite F4
  have hm : Fintype.card F4 = 2 ^ 2 := by rw [← Nat.card_eq_fintype_card, card_F4]; norm_num
  exact (euclideanDual_le_iff_dvd_reciprocal hm (by decide : Odd 85) f85_monic g85_monic
    h85_monic f85_g85_h85_coprime.1 f85_g85_h85_coprime.2.1 f85_g85_h85_coprime.2.2
    f85_mul_g85_mul_h85 g85_isUnit_coeff_zero).mpr f85_dvd_reciprocal_g85

/-- Cardinality `Nat.card ex85Code = 4 ^ 154` (`main.tex:728`). -/
theorem natCard_ex85Code : Nat.card ex85Code = 4 ^ 154 := by
  have _ : Fintype F4 := Fintype.ofFinite F4
  have hm : Fintype.card F4 = 2 ^ 2 := by rw [← Nat.card_eq_fintype_card, card_F4]; norm_num
  have h_is := isUnit_coeff_zero_factors (n := 85) f85_mul_g85_mul_h85
  have hc := (constacyclicPolyCode_natCard_and_dual hm (by decide : Odd 85)
    f85_monic g85_monic h85_monic f85_g85_h85_coprime.1 f85_g85_h85_coprime.2.1
    f85_g85_h85_coprime.2.2 f85_mul_g85_mul_h85 h_is.1 h_is.2.1 h_is.2.2).1
  change Nat.card ex85Code = _ at hc
  rw [hc, g85_natDegree, h85_natDegree, show 2 * (2 * 77 + 0) = 2 * 154 by norm_num, pow_mul]
  norm_num

/-- Binary Gray-image dimension `Module.finrank (ZMod 2) (grayImage basisF4 ex85Code) = 308`. -/
theorem finrank_grayImage_ex85Code :
    Module.finrank (ZMod 2) (grayImage basisF4 ex85Code) = 308 := by
  have _ : Fintype F4 := Fintype.ofFinite F4
  have hm : Fintype.card F4 = 2 ^ 2 := by rw [← Nat.card_eq_fintype_card, card_F4]; norm_num
  have hfin := finrank_grayImage_constacyclicPolyCode hm (by decide : Odd 85) basisF4
    f85_monic g85_monic h85_monic f85_g85_h85_coprime.1 f85_g85_h85_coprime.2.1
    f85_g85_h85_coprime.2.2 f85_mul_g85_mul_h85
  change Module.finrank (ZMod 2) (grayImage basisF4 ex85Code) = _ at hfin
  rw [hfin, g85_natDegree, h85_natDegree]

private def c85List : List (Fin 4 × Fin 4) :=
  [(2, 0), (3, 3), (2, 0)] ++ List.replicate 13 (0, 0) ++ [(3, 0)] ++
    List.replicate 15 (0, 0) ++ [(2, 0)]

private noncomputable def c85Witness : Fin 85 → DualNumber F4 :=
  TauCeti.polyToCodeword 85 (evalListDN c85List)

private lemma c85Witness_mem : c85Witness ∈ ex85Code := by
  rw [ex85Code, mem_constacyclicPolyCode]
  have hdeg : (evalListDN c85List).degree < (85 : WithBot ℕ) :=
    degree_evalListDN_lt_of_length_le c85List (by decide)
  rw [c85Witness, TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hdeg, h85, mul_one]
  have hrem : hornerRemDN f85Body c85List = List.replicate f85Body.length (0, 0) := by
    decide +kernel
  obtain ⟨q, hq⟩ := dvd_evalListDN_of_hornerRemDN f85Body c85List (by decide) hrem
  change evalListDN c85List = f85 * q at hq
  rw [hq]
  exact Ideal.mul_mem_right q _ (Ideal.subset_span (Set.mem_insert _ _))

private lemma c85Witness_not_mem_dual : c85Witness ∉ Submodule.euclideanDual ex85Code := by
  intro hc_dual
  rw [Submodule.mem_euclideanDual] at hc_dual
  let f85Cw : Fin 85 → DualNumber F4 := TauCeti.polyToCodeword 85 (evalListDN (f85Body ++ [(1, 0)]))
  have hf85_mem : f85Cw ∈ ex85Code := by
    rw [ex85Code, mem_constacyclicPolyCode]
    have hdeg : (evalListDN (f85Body ++ [(1, 0)])).degree < (85 : WithBot ℕ) :=
      degree_evalListDN_lt_of_length_le _ (by decide)
    rw [TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hdeg, h85, mul_one, ← f85]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hdot0 := hc_dual f85Cw hf85_mem
  have hdot :
      f85Cw ⬝ᵥ c85Witness = dnOfCode (listDotDN (f85Body ++ [(1, 0)]) c85List) :=
    dotProduct_polyToCodeword_evalListDN (f85Body ++ [(1, 0)]) c85List 85 (by decide) (by decide)
  rw [hdot0, ← dnOfCode_zero] at hdot
  have hne : listDotDN (f85Body ++ [(1, 0)]) c85List ≠ (0, 0) := by decide
  exact hne (dnOfCode_injective hdot.symm)

private lemma c85Witness_leeWeight : leeWeight basisF4 c85Witness = 5 := by
  rw [c85Witness, leeWeight_polyToCodeword_evalListDN c85List 85 (by decide)]
  decide

private lemma c85Witness_ne_zero : c85Witness ≠ 0 := by
  intro h0
  have hw := c85Witness_leeWeight
  rw [h0, leeWeight_zero] at hw
  omega

/-- Minimum Lee distance `leeMinDist basisF4 ex85Code = 5` (`main.tex:728`). -/
theorem leeMinDist_ex85Code :
    leeMinDist basisF4 (ex85Code : Set (Fin 85 → DualNumber F4)) = 5 := by
  classical
  have hfst_dvd : fstPoly f85 ∣ Polynomial.X ^ 85 - 1 := by
    obtain ⟨q, hq⟩ := (⟨g85, by simpa only [h85, mul_one] using f85_mul_g85_mul_h85.symm⟩ :
      f85 ∣ Polynomial.X ^ 85 - Polynomial.C (onePlusU F4))
    refine ⟨fstPoly q, ?_⟩
    have h1 := congrArg fstPoly hq
    rwa [fstPoly_X_pow_sub_onePlusU, map_mul] at h1
  have hfst_eq : fstPoly f85 = evalList4 (f85FstBody ++ [1]) := by
    rw [f85, fstPoly_evalListDN]
    congr 1
  have hdvdM : evalList4 (f85FstBody ++ [1]) ∣ Polynomial.X ^ 85 - 1 := hfst_eq ▸ hfst_dvd
  have hcheck5 : checkMinHamming5 f85FstBody 85 = true := by decide +kernel
  have hcheck3 : checkMinHamming3 f85FstBody 85 = true := by decide +kernel
  have hge5 : 5 ≤ leeMinDist basisF4 (ex85Code : Set (Fin 85 → DualNumber F4)) := by
    refine leeMinDist_ge_five_of_hamming_bounds f85_monic h85_monic f85_mul_g85_mul_h85
      ⟨c85Witness, c85Witness_mem, c85Witness_ne_zero⟩ ?_ ?_
    · intro v hv hdvd
      rw [h85, mul_one, hfst_eq] at hdvd
      exact min_hamming_ge_five_of_check (by decide) hdvdM hcheck5 hv hdvd
    · intro v hv hdvd
      rw [hfst_eq] at hdvd
      exact min_hamming_ge_three_of_check (by decide) hdvdM hcheck3 hv hdvd
  apply le_antisymm _ hge5
  rw [leeMinDist_eq_sInf_leeWeight]
  exact Nat.sInf_le ⟨c85Witness, c85Witness_mem, c85Witness_ne_zero, c85Witness_leeWeight⟩

/-- Binary quantum CSS code `Q = [[340, 276, 5]]_2` obtained from `ex85Code` via `Theorem 6.5`
(`main.tex:728–729`). -/
theorem exists_cssCode_ex85 :
    ∃ Q : TauCeti.CSSCode (ZMod 2) (Fin 340) (Fin 32) (Fin 32),
      Q.codeX = grayImage basisF4 ex85Code ∧
      Q.codeZ = grayImage basisF4 ex85Code ∧
      Q.stabX = Submodule.euclideanDual (grayImage basisF4 ex85Code) ∧
      Q.stabZ = Submodule.euclideanDual (grayImage basisF4 ex85Code) ∧
      Q.logicalQubits = 276 ∧
      Q.minDist = 5 := by
  have _ : Fintype F4 := Fintype.ofFinite F4
  have hm : Fintype.card F4 = 2 ^ 2 := by rw [← Nat.card_eq_fintype_card, card_F4]; norm_num
  let Q₀ := cssCodeOfConstacyclic hm (by decide : Odd 85) basisF4
    isTraceOrthogonalBasis_basisF4 f85_monic g85_monic h85_monic f85_g85_h85_coprime.1
    f85_g85_h85_coprime.2.1 f85_g85_h85_coprime.2.2 f85_mul_g85_mul_h85
    g85_isUnit_coeff_zero f85_dvd_reciprocal_g85
  have hdim_eq : 2 * 2 * 85 - (2 * 2 * g85.natDegree + 2 * h85.natDegree) = 32 := by
    rw [g85_natDegree, h85_natDegree]
  let e : Fin 32 ≃ Fin (2 * 2 * 85 - (2 * 2 * g85.natDegree + 2 * h85.natDegree)) :=
    finCongr hdim_eq.symm
  let Q : TauCeti.CSSCode (ZMod 2) (Fin 340) (Fin 32) (Fin 32) := reindexCSSCode Q₀ e
  have hcodeX : Q.codeX = grayImage basisF4 ex85Code := by
    rw [TauCeti.CSSCode.codeX_def]
    change (Q₀.checkZ.submatrix e id).checkedBy = _
    rw [reindex_checkedBy_ex, ← TauCeti.CSSCode.codeX_def]
    exact cssCodeOfConstacyclic_codeX hm (by decide : Odd 85) basisF4
      isTraceOrthogonalBasis_basisF4 f85_monic g85_monic h85_monic f85_g85_h85_coprime.1
      f85_g85_h85_coprime.2.1 f85_g85_h85_coprime.2.2 f85_mul_g85_mul_h85
      g85_isUnit_coeff_zero f85_dvd_reciprocal_g85
  have hcodeZ : Q.codeZ = grayImage basisF4 ex85Code := by
    rw [TauCeti.CSSCode.codeZ_def]
    change (Q₀.checkX.submatrix e id).checkedBy = _
    rw [reindex_checkedBy_ex, ← TauCeti.CSSCode.codeZ_def]
    exact cssCodeOfConstacyclic_codeZ hm (by decide : Odd 85) basisF4
      isTraceOrthogonalBasis_basisF4 f85_monic g85_monic h85_monic f85_g85_h85_coprime.1
      f85_g85_h85_coprime.2.1 f85_g85_h85_coprime.2.2 f85_mul_g85_mul_h85
      g85_isUnit_coeff_zero f85_dvd_reciprocal_g85
  have hstabX : Q.stabX = Submodule.euclideanDual (grayImage basisF4 ex85Code) := by
    rw [TauCeti.CSSCode.stabX_def]
    change (Q₀.checkX.submatrix e id).generatedBy = _
    rw [reindex_generatedBy_ex, ← TauCeti.CSSCode.stabX_def]
    exact cssCodeOfConstacyclic_stabX hm (by decide : Odd 85) basisF4
      isTraceOrthogonalBasis_basisF4 f85_monic g85_monic h85_monic f85_g85_h85_coprime.1
      f85_g85_h85_coprime.2.1 f85_g85_h85_coprime.2.2 f85_mul_g85_mul_h85
      g85_isUnit_coeff_zero f85_dvd_reciprocal_g85
  have hstabZ : Q.stabZ = Submodule.euclideanDual (grayImage basisF4 ex85Code) := by
    rw [TauCeti.CSSCode.stabZ_def]
    change (Q₀.checkZ.submatrix e id).generatedBy = _
    rw [reindex_generatedBy_ex, ← TauCeti.CSSCode.stabZ_def]
    exact cssCodeOfConstacyclic_stabZ hm (by decide : Odd 85) basisF4
      isTraceOrthogonalBasis_basisF4 f85_monic g85_monic h85_monic f85_g85_h85_coprime.1
      f85_g85_h85_coprime.2.1 f85_g85_h85_coprime.2.2 f85_mul_g85_mul_h85
      g85_isUnit_coeff_zero f85_dvd_reciprocal_g85
  have hdimX : Module.finrank (ZMod 2) Q.codeX = 340 - Q.checkZ.rank := by
    rw [TauCeti.CSSCode.codeX_def, Matrix.finrank_checkedBy, Fintype.card_fin]
  rw [hcodeX, finrank_grayImage_ex85Code] at hdimX
  have hdimZ : Module.finrank (ZMod 2) Q.codeZ = 340 - Q.checkX.rank := by
    rw [TauCeti.CSSCode.codeZ_def, Matrix.finrank_checkedBy, Fintype.card_fin]
  rw [hcodeZ, finrank_grayImage_ex85Code] at hdimZ
  have hrkX : Q.checkX.rank ≤ 340 := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width Q.checkX
  have hrkZ : Q.checkZ.rank ≤ 340 := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width Q.checkZ
  have hlog : Q.logicalQubits = 276 := by
    rw [TauCeti.CSSCode.logicalQubits_def, Fintype.card_fin]
    omega
  have hmin : Q.minDist = 5 := by
    refine cssCode_minDist_eq_of_witness basisF4 isTraceOrthogonalBasis_basisF4 ex85Code Q
      hcodeX hcodeZ hstabX hstabZ (by omega) leeMinDist_ex85Code.ge
      ⟨c85Witness, c85Witness_mem, c85Witness_not_mem_dual, c85Witness_leeWeight⟩
  exact ⟨Q, hcodeX, hcodeZ, hstabX, hstabZ, hlog, hmin⟩

end Length85Code

end Papers.arxiv_1712_02081
