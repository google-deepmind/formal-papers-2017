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

public import Papers.arxiv_1712_02081.PolyDualCRT
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Chinese Remainder Theorem and Local Ideal Trichotomy for Odd-Length Cyclic Codes over $R$

Algebraic infrastructure decomposing `(DualNumber F)[X] ⧸ Ideal.span {X ^ n - 1}` (odd `n`,
characteristic `2`) into a finite product of dual-number rings over polynomial residue fields,
formalized under standard Lean axioms:

1. Ring equivalence `polyDualEquiv : (DualNumber F)[X] ≃+* DualNumber (F[X])` and component
   quotient identification `quotInlEquivDualQuot`.
2. Ideal trichotomy (`⊥`, `Ideal.span {DualNumber.eps}`, `⊤`) and cardinalities in
   `DualNumber K` for a field `K`, plus finite-product ideal utilities.
3. The irreducible factor finset `cyclicFactorsFinset` of `X ^ n - 1` (`Odd n`, `CharP F 2`) and
   the CRT ring equivalence `cyclicCRTEquiv`.

## Main declarations

* `Papers.arxiv_1712_02081.polyDualEquiv`, `Papers.arxiv_1712_02081.dualNumberMapRingHom`,
  `Papers.arxiv_1712_02081.quotInlEquivDualQuot`.
* `Papers.arxiv_1712_02081.dualNumber_field_isUnit_iff`,
  `Papers.arxiv_1712_02081.ideal_dualNumber_field_trichotomy`,
  `Papers.arxiv_1712_02081.natCard_dualNumber_top`,
  `Papers.arxiv_1712_02081.natCard_dualNumber_span_eps`,
  `Papers.arxiv_1712_02081.dualNumber_ideals_ne`.
* `Papers.arxiv_1712_02081.ideal_pi_eq_iff`, `Papers.arxiv_1712_02081.idealPiEquiv`,
  `Papers.arxiv_1712_02081.finset_iInf_span_eq_span_prod`,
  `Papers.arxiv_1712_02081.natCard_quotient_poly_field`,
  `Papers.arxiv_1712_02081.quotient_isUnit_of_isCoprime`,
  `Papers.arxiv_1712_02081.ideal_quotient_poly_field_props`.
* `Papers.arxiv_1712_02081.cyclicFactorsFinset`,
  `Papers.arxiv_1712_02081.cyclicFactorsFinset_props`,
  `Papers.arxiv_1712_02081.cyclicCRTComp`, `Papers.arxiv_1712_02081.cyclicCRTEquiv`,
  `Papers.arxiv_1712_02081.cyclicCRTEquiv_apply_mk`,
  `Papers.arxiv_1712_02081.cyclicCRTEquiv_apply_eps`,
  `Papers.arxiv_1712_02081.cyclicCRTEquiv_eval_poly`.

## Source correspondence

Corresponds to the CRT reduction modulo irreducible factors of $x^n - 1$ over $R$ cited in
Section 6 (`Theorem 6.1`, citing Reference `[4]`) of `main.tex`
(`arXiv:1712.02081v2`).
-/

public section

namespace Papers.arxiv_1712_02081

open Polynomial

/-! ### 1. Polynomial dual-number ring equivalences -/

section DualPolyQuotients

/-- Canonical ring equivalence `(DualNumber F)[X] ≃+* DualNumber (F[X])`. -/
noncomputable def polyDualEquiv (F : Type*) [CommRing F] :
    (DualNumber F)[X] ≃+* DualNumber (F[X]) where
  toFun p := TrivSqZeroExt.inl (fstPoly p) + TrivSqZeroExt.inr (sndPoly p)
  invFun z := inlPoly z.fst + Polynomial.C DualNumber.eps * inlPoly z.snd
  left_inv p := by
    change inlPoly (TrivSqZeroExt.inl (fstPoly p) + TrivSqZeroExt.inr (sndPoly p)).fst +
        Polynomial.C DualNumber.eps *
          inlPoly (TrivSqZeroExt.inl (fstPoly p) + TrivSqZeroExt.inr (sndPoly p)).snd = p
    rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    exact (poly_decomp_dual p).symm
  right_inv z := by
    rw [TrivSqZeroExt.ext_iff]
    simp [map_add, sndPoly_add, fstPoly_inlPoly, sndPoly_inlPoly, fstPoly_C_eps_mul,
      sndPoly_C_eps_mul]
  map_add' p q := by
    rw [TrivSqZeroExt.ext_iff]
    simp [map_add, sndPoly_add]
  map_mul' p q := by
    rw [TrivSqZeroExt.ext_iff]
    refine ⟨?_, ?_⟩
    · simp [map_mul]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_mul, sndPoly_mul, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]

/-- Evaluation formula for `polyDualEquiv`. -/
@[simp, grind =]
theorem polyDualEquiv_apply {F : Type*} [CommRing F] (p : (DualNumber F)[X]) :
    polyDualEquiv F p = TrivSqZeroExt.inl (fstPoly p) + TrivSqZeroExt.inr (sndPoly p) := by
  rfl

/-- Evaluation formula for `(polyDualEquiv F).symm`. -/
@[simp, grind =]
theorem polyDualEquiv_symm_apply {F : Type*} [CommRing F] (z : DualNumber (F[X])) :
    (polyDualEquiv F).symm z = inlPoly z.fst + Polynomial.C DualNumber.eps * inlPoly z.snd := by
  rfl

/-- Functorial lift of a ring homomorphism `A →+* B` to `DualNumber A →+* DualNumber B`. -/
noncomputable def dualNumberMapRingHom {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) : DualNumber A →+* DualNumber B where
  toFun z := TrivSqZeroExt.inl (f z.fst) + TrivSqZeroExt.inr (f z.snd)
  map_one' := by rw [TrivSqZeroExt.ext_iff]; simp
  map_mul' x y := by
    rw [TrivSqZeroExt.ext_iff]
    refine ⟨?_, ?_⟩
    · simp [map_mul]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_mul, map_mul, map_add, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  map_zero' := by rw [TrivSqZeroExt.ext_iff]; simp
  map_add' x y := by rw [TrivSqZeroExt.ext_iff]; simp [map_add]

/-- Evaluation formula for `dualNumberMapRingHom`. -/
@[simp, grind =]
theorem dualNumberMapRingHom_apply {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (z : DualNumber A) :
    dualNumberMapRingHom f z = TrivSqZeroExt.inl (f z.fst) + TrivSqZeroExt.inr (f z.snd) := by
  rfl

private noncomputable def quotInlMapRingHom {F : Type*} [CommRing F] (p : F[X]) :
    (DualNumber F)[X] →+* DualNumber (F[X] ⧸ Ideal.span ({p} : Set F[X])) :=
  (dualNumberMapRingHom (Ideal.Quotient.mk (Ideal.span ({p} : Set F[X])))).comp
    (polyDualEquiv F).toRingHom

private lemma quotInlMapRingHom_apply {F : Type*} [CommRing F] (p : F[X])
    (q : (DualNumber F)[X]) :
    quotInlMapRingHom p q =
      TrivSqZeroExt.inl (Ideal.Quotient.mk (Ideal.span ({p} : Set F[X])) (fstPoly q)) +
        TrivSqZeroExt.inr (Ideal.Quotient.mk (Ideal.span ({p} : Set F[X])) (sndPoly q)) := by
  simp [quotInlMapRingHom]

private lemma quotInlMapRingHom_surjective {F : Type*} [CommRing F] (p : F[X]) :
    Function.Surjective (quotInlMapRingHom p) := by
  intro z
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective z.fst
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective z.snd
  refine ⟨inlPoly a + Polynomial.C DualNumber.eps * inlPoly b, ?_⟩
  rw [quotInlMapRingHom_apply, map_add, fstPoly_inlPoly, fstPoly_C_eps_mul, add_zero,
    sndPoly_add, sndPoly_inlPoly, sndPoly_C_eps_mul, fstPoly_inlPoly, zero_add, ha, hb,
    TrivSqZeroExt.ext_iff]
  simp

private lemma quotInlMapRingHom_ker {F : Type*} [CommRing F] (p : F[X]) :
    RingHom.ker (quotInlMapRingHom p) = Ideal.span ({inlPoly p} : Set (DualNumber F)[X]) := by
  ext q
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, quotInlMapRingHom_apply, TrivSqZeroExt.ext_iff]
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
    TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨inlPoly a + Polynomial.C DualNumber.eps * inlPoly b, ?_⟩
    rw [poly_decomp_dual q, ha, hb, map_mul, map_mul]; ring
  · rintro ⟨r, rfl⟩
    exact ⟨⟨fstPoly r, by rw [map_mul, fstPoly_inlPoly]⟩,
      ⟨sndPoly r, by rw [sndPoly_mul, fstPoly_inlPoly, sndPoly_inlPoly, zero_mul,
        add_zero, mul_comm]⟩⟩

/-- Canonical ring equivalence between `(DualNumber F)[X] ⧸ ⟨inlPoly p⟩` and
`DualNumber (F[X] ⧸ ⟨p⟩)`. -/
noncomputable def quotInlEquivDualQuot {F : Type*} [CommRing F] (p : F[X]) :
    ((DualNumber F)[X] ⧸ Ideal.span ({inlPoly p} : Set (DualNumber F)[X])) ≃+*
      DualNumber (F[X] ⧸ Ideal.span ({p} : Set F[X])) :=
  (Ideal.quotEquivOfEq (quotInlMapRingHom_ker p).symm).trans
    (RingHom.quotientKerEquivOfSurjective (quotInlMapRingHom_surjective p))

/-- Action of `quotInlEquivDualQuot` on embedded polynomials `inlPoly q`. -/
theorem quotInlEquivDualQuot_apply {F : Type*} [CommRing F] (p q : F[X]) :
    quotInlEquivDualQuot p
        (Ideal.Quotient.mk (Ideal.span ({inlPoly p} : Set (DualNumber F)[X])) (inlPoly q)) =
      TrivSqZeroExt.inl (Ideal.Quotient.mk (Ideal.span ({p} : Set F[X])) q) := by
  dsimp only [quotInlEquivDualQuot, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rw [RingHom.quotientKerEquivOfSurjective_apply_mk, quotInlMapRingHom_apply,
    fstPoly_inlPoly, sndPoly_inlPoly, map_zero, TrivSqZeroExt.inr_zero, add_zero]

/-- Action of `quotInlEquivDualQuot` on the constant `C DualNumber.eps`. -/
theorem quotInlEquivDualQuot_apply_eps {F : Type*} [CommRing F] (p : F[X]) :
    quotInlEquivDualQuot p
        (Ideal.Quotient.mk (Ideal.span ({inlPoly p} : Set (DualNumber F)[X]))
          (Polynomial.C DualNumber.eps)) =
      DualNumber.eps := by
  dsimp only [quotInlEquivDualQuot, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rw [RingHom.quotientKerEquivOfSurjective_apply_mk, quotInlMapRingHom_apply,
    ← mul_one (Polynomial.C (DualNumber.eps : DualNumber F)), fstPoly_C_eps_mul,
    sndPoly_C_eps_mul, map_one, map_zero, TrivSqZeroExt.inl_zero, zero_add]
  rw [TrivSqZeroExt.ext_iff]; simp

end DualPolyQuotients

/-! ### 2. Ideal trichotomy in `DualNumber K` and finite-product utilities -/

section IdealTrichotomy

/-- Characterization of units in `DualNumber K` over a division-capable ring `K`. -/
theorem dualNumber_field_isUnit_iff {K : Type*} [CommRing K] [Nontrivial K]
    (hinv : ∀ x : K, x ≠ 0 → ∃ y : K, x * y = 1) (z : DualNumber K) :
    IsUnit z ↔ z.fst ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 := congrArg TrivSqZeroExt.fst u.val_inv
    simp only [TrivSqZeroExt.fst_mul, h0, zero_mul, TrivSqZeroExt.fst_one] at h1
    exact zero_ne_one h1
  · intro ha
    obtain ⟨y, hy⟩ := hinv z.fst ha
    refine ⟨⟨z, TrivSqZeroExt.inl y - TrivSqZeroExt.inr (y ^ 2 * z.snd), ?_, ?_⟩, rfl⟩
    · ext
      · simp [hy]
      · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, sub_zero, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_sub, TrivSqZeroExt.snd_one, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        calc z.fst * -(y ^ 2 * z.snd) + z.snd * y
            = -(z.fst * y) * (y * z.snd) + y * z.snd := by ring
          _ = 0 := by rw [hy]; ring
    · ext
      · simp [mul_comm y z.fst, hy]
      · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, sub_zero, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_sub, TrivSqZeroExt.snd_one, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        calc y * z.snd + -(y ^ 2 * z.snd) * z.fst
            = y * z.snd - (z.fst * y) * (y * z.snd) := by ring
          _ = 0 := by rw [hy]; ring

/-- Every ideal of `DualNumber K` (over a field `K`) is `⊤`, `Ideal.span {DualNumber.eps}`, or
`⊥`. -/
theorem ideal_dualNumber_field_trichotomy {K : Type*} [CommRing K] [Nontrivial K]
    (hinv : ∀ x : K, x ≠ 0 → ∃ y : K, x * y = 1) (L : Ideal (DualNumber K)) :
    L = ⊤ ∨ L = Ideal.span ({DualNumber.eps} : Set (DualNumber K)) ∨ L = ⊥ := by
  by_cases hfst : ∃ z ∈ L, z.fst ≠ 0
  · obtain ⟨z, hzL, hzfst⟩ := hfst
    exact Or.inl (Ideal.eq_top_of_isUnit_mem L hzL ((dualNumber_field_isUnit_iff hinv z).mpr hzfst))
  · push Not at hfst
    by_cases hsnd : ∃ z ∈ L, z.snd ≠ 0
    · obtain ⟨z, hzL, hzsnd⟩ := hsnd
      obtain ⟨y, hy⟩ := hinv z.snd hzsnd
      right; left
      refine le_antisymm (fun w hwL ↦ Ideal.mem_span_singleton.mpr
        ⟨TrivSqZeroExt.inl w.snd, by rw [TrivSqZeroExt.ext_iff]; simp [hfst w hwL]⟩) ?_
      rw [Ideal.span_singleton_le_iff_mem]
      have heq : DualNumber.eps = TrivSqZeroExt.inl y * z := by
        rw [TrivSqZeroExt.ext_iff]; simp [hfst z hzL, mul_comm y z.snd, hy]
      rw [heq]; exact L.mul_mem_left _ hzL
    · push Not at hsnd
      right; right
      rw [Submodule.eq_bot_iff]
      intro z hzL; rw [TrivSqZeroExt.ext_iff]; exact ⟨hfst z hzL, hsnd z hzL⟩

/-- Cardinality of `(⊤ : Ideal (DualNumber K))` equals `(Nat.card K) ^ 2`. -/
theorem natCard_dualNumber_top {K : Type*} [CommRing K] :
    Nat.card (⊤ : Ideal (DualNumber K)) = Nat.card K ^ 2 := by
  let e : (⊤ : Ideal (DualNumber K)) ≃ DualNumber K :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, Submodule.mem_top⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 : DualNumber K ≃ K × K :=
    { toFun := fun z ↦ (z.fst, z.snd)
      invFun := fun ab ↦ TrivSqZeroExt.inl ab.1 + TrivSqZeroExt.inr ab.2
      left_inv := fun z ↦ by rw [TrivSqZeroExt.ext_iff]; simp
      right_inv := fun ab ↦ by ext <;> simp }
  rw [Nat.card_congr e, Nat.card_congr e2, Nat.card_prod, sq]

/-- Cardinality of `Ideal.span {DualNumber.eps}` in `DualNumber K` equals `Nat.card K`. -/
theorem natCard_dualNumber_span_eps {K : Type*} [CommRing K] :
    Nat.card (Ideal.span ({DualNumber.eps} : Set (DualNumber K))) = Nat.card K := by
  let e : K ≃ (Ideal.span ({DualNumber.eps} : Set (DualNumber K))) :=
    { toFun := fun b ↦ ⟨TrivSqZeroExt.inr b, Ideal.mem_span_singleton.mpr
        ⟨TrivSqZeroExt.inl b, by rw [TrivSqZeroExt.ext_iff]; simp⟩⟩
      invFun := fun z ↦ z.1.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Subtype.ext <| by
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp z.2
        rw [TrivSqZeroExt.ext_iff]; simp [hw] }
  exact (Nat.card_congr e).symm

/-- Pairwise distinctness of `⊤`, `Ideal.span {DualNumber.eps}`, and `⊥` in `DualNumber K`. -/
theorem dualNumber_ideals_ne {K : Type*} [CommRing K] [Nontrivial K] :
    (⊤ : Ideal (DualNumber K)) ≠ Ideal.span {DualNumber.eps} ∧
      (⊤ : Ideal (DualNumber K)) ≠ ⊥ ∧
      (Ideal.span ({DualNumber.eps} : Set (DualNumber K))) ≠ ⊥ := by
  refine ⟨fun h ↦ ?_, top_ne_bot, fun h ↦ ?_⟩
  · have h1 : (1 : DualNumber K) ∈ Ideal.span ({DualNumber.eps} : Set (DualNumber K)) := by
      rw [← h]; exact Submodule.mem_top
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp h1
    have hfst := congrArg TrivSqZeroExt.fst hw
    simp at hfst
  · have heps : (DualNumber.eps : DualNumber K) ∈ (⊥ : Ideal (DualNumber K)) := by
      rw [← h]; exact Ideal.subset_span (Set.mem_singleton _)
    rw [Submodule.mem_bot, TrivSqZeroExt.ext_iff] at heps
    exact one_ne_zero heps.2

/-- Membership in an ideal `M` of a finite product `∀ i, A i` holds coordinatewise. -/
theorem ideal_pi_eq_iff {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] (M : Ideal (∀ i, A i)) (x : ∀ i, A i) :
    x ∈ M ↔ ∀ i, x i ∈ M.map (Pi.evalRingHom A i) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun hx i ↦ Ideal.mem_map_of_mem _ hx, fun hx ↦ ?_⟩
  have hcomp : ∀ i, Pi.single i (x i) ∈ M := by
    intro i
    obtain ⟨y, hyM, hyi⟩ :=
      (Ideal.mem_map_iff_of_surjective (Pi.evalRingHom A i)
        (Function.surjective_eval i)).mp (hx i)
    have hsingle : Pi.single i (x i) = Pi.single i 1 * y := by
      ext j
      by_cases hji : j = i
      · subst hji; rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same, one_mul]; exact hyi.symm
      · simp [hji]
    rw [hsingle]
    exact M.mul_mem_left _ hyM
  rw [show x = ∑ i : ι, Pi.single i (x i) from funext fun j ↦ by simp]
  exact M.sum_mem fun i _ ↦ hcomp i

/-- Canonical equivalence between an ideal of a finite product ring and the product of its
projections. -/
noncomputable def idealPiEquiv {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] (M : Ideal (∀ i, A i)) :
    M ≃ ∀ i, M.map (Pi.evalRingHom A i) where
  toFun x i := ⟨x.1 i, (ideal_pi_eq_iff M x.1).mp x.2 i⟩
  invFun f := ⟨fun i ↦ (f i).1, (ideal_pi_eq_iff M _).mpr fun i ↦ (f i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma finset_iInf_mem_span_eq_span_prod {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (a : ι → R) (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (a i) (a j)) :
    (⨅ i ∈ s, Ideal.span ({a i} : Set R)) = Ideal.span ({∏ i ∈ s, a i} : Set R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.iInf_insert, Finset.prod_insert hx,
      ih fun i hi j hj hij ↦ hcop i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij]
    have hcop_prod : IsCoprime (a x) (∏ i ∈ s, a i) :=
      IsCoprime.prod_right fun i hi ↦
        hcop x (Finset.mem_insert_self x s) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ hx (h ▸ hi))
    have hcop_id :
        IsCoprime (Ideal.span ({a x} : Set R)) (Ideal.span ({∏ i ∈ s, a i} : Set R)) :=
      (Ideal.isCoprime_span_singleton_iff _ _).mpr hcop_prod
    rw [← Ideal.mul_eq_inf_of_isCoprime hcop_id, Ideal.span_singleton_mul_span_singleton]

/-- Infimum of pairwise coprime principal ideals indexed by a finset equals the principal ideal
generated by their product. -/
theorem finset_iInf_span_eq_span_prod {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (a : ι → R) (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (a i) (a j)) :
    (⨅ i : s, Ideal.span ({a i.1} : Set R)) = Ideal.span ({∏ i ∈ s, a i} : Set R) := by
  calc (⨅ i : s, Ideal.span ({a i.1} : Set R))
      = ⨅ i ∈ s, Ideal.span ({a i} : Set R) := iInf_subtype
    _ = Ideal.span ({∏ i ∈ s, a i} : Set R) := finset_iInf_mem_span_eq_span_prod s a hcop

/-- Cardinality of `F[X] ⧸ Ideal.span {p}` for a monic polynomial `p` over `F` of size `2^m`. -/
theorem natCard_quotient_poly_field {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : Fintype.card F = 2 ^ m) {p : F[X]} (hp : p.Monic) :
    Nat.card (F[X] ⧸ Ideal.span ({p} : Set F[X])) = 2 ^ (m * p.natDegree) := by
  let φ : Polynomial.degreeLT F p.natDegree →ₗ[F] (F[X] ⧸ Ideal.span ({p} : Set F[X])) :=
    (Ideal.Quotient.mkₐ F (Ideal.span ({p} : Set F[X]))).toLinearMap.comp
      (Polynomial.degreeLT F p.natDegree).subtype
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      rw [LinearMap.mem_ker] at hq
      change Ideal.Quotient.mk (Ideal.span {p}) q.1 = 0 at hq
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
      obtain ⟨r, hr⟩ := hq
      apply Subtype.ext
      by_contra hq0
      have hr0 : r ≠ 0 := fun h ↦ hq0 (by simpa [h] using hr)
      have hqdeg :=
        (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr (Polynomial.mem_degreeLT.mp q.2)
      rw [hr, Polynomial.natDegree_mul hp.ne_zero hr0] at hqdeg
      omega
    · intro y
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hrem_mem : q %ₘ p ∈ Polynomial.degreeLT F p.natDegree := by
        rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hp.ne_zero]
        exact Polynomial.degree_modByMonic_lt q hp
      refine ⟨⟨q %ₘ p, hrem_mem⟩, ?_⟩
      change Ideal.Quotient.mk (Ideal.span {p}) (q %ₘ p) = Ideal.Quotient.mk (Ideal.span {p}) q
      rw [Ideal.Quotient.eq]
      have hdiff : q %ₘ p - q = p * (-(q /ₘ p)) := by
        calc q %ₘ p - q = q %ₘ p - (q %ₘ p + p * (q /ₘ p)) := by
              nth_rw 2 [← Polynomial.modByMonic_add_div q p]
          _ = p * (-(q /ₘ p)) := by ring
      rw [hdiff, Ideal.mem_span_singleton]
      exact dvd_mul_right p _
  rw [← Nat.card_congr (LinearEquiv.ofBijective φ hbij).toEquiv,
    Nat.card_congr (Polynomial.degreeLTEquiv F p.natDegree).toEquiv,
    Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.card_eq_fintype_card, hm, ← pow_mul]

/-- If `IsCoprime p q`, then `q mod p` is a unit in `R ⧸ Ideal.span {p}`. -/
theorem quotient_isUnit_of_isCoprime {R : Type*} [CommRing R] {p q : R}
    (hcop : IsCoprime p q) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({p} : Set R)) q) := by
  obtain ⟨u, v, huv⟩ := hcop
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (Ideal.span ({p} : Set R)) v) ?_
  have h1 : q * v = 1 - u * p := by
    calc q * v = v * q := mul_comm _ _
      _ = 1 - u * p := eq_sub_of_add_eq' huv
  have hp0 : Ideal.Quotient.mk (Ideal.span ({p} : Set R)) p = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [← map_mul, h1, map_sub, map_one, map_mul, hp0, mul_zero, sub_zero]

private lemma field_inv_props {K : Type*} [Field K] :
    Nontrivial K ∧ ∀ x : K, x ≠ 0 → ∃ y : K, x * y = 1 :=
  ⟨inferInstance, fun x hx ↦ ⟨x⁻¹, mul_inv_cancel₀ hx⟩⟩

/-- Field properties (`Nontrivial` and existence of right inverses) for `F[X] ⧸ Ideal.span {p}`
when `p` is irreducible. -/
theorem ideal_quotient_poly_field_props {F : Type*} [Field F] {p : F[X]}
    (hp : Irreducible p) :
    Nontrivial (F[X] ⧸ Ideal.span ({p} : Set F[X])) ∧
      ∀ x : F[X] ⧸ Ideal.span ({p} : Set F[X]), x ≠ 0 → ∃ y, x * y = 1 := by
  have _ : (Ideal.span ({p} : Set F[X])).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp
  exact @field_inv_props _ (Ideal.Quotient.field _)

end IdealTrichotomy

/-! ### 3. Irreducible factors of `X ^ n - 1` and CRT decomposition -/

section CyclicCRT

/-- Finset of distinct monic irreducible factors of `X ^ n - 1` over `F`. -/
noncomputable def cyclicFactorsFinset {F : Type*} [Field F]
    {n : ℕ} (_hn : Odd n) : Finset F[X] := by
  classical
  exact (UniqueFactorizationMonoid.normalizedFactors (X ^ n - 1 : F[X])).toFinset

/-- Product, irreducibility, monicity, and pairwise coprimality of `cyclicFactorsFinset`. -/
theorem cyclicFactorsFinset_props {F : Type*} [Field F] [CharP F 2]
    {n : ℕ} (hn : Odd n) :
    let S := cyclicFactorsFinset (F := F) hn
    (∏ p ∈ S, p = (X ^ n - 1 : F[X])) ∧
    (∀ p ∈ S, Irreducible p) ∧
    (∀ p ∈ S, p.Monic) ∧
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → IsCoprime p q) := by
  classical
  dsimp only [cyclicFactorsFinset]
  set P : F[X] := X ^ n - 1
  have hP_monic : P.Monic := by
    simpa only [P, Polynomial.C_1] using Polynomial.monic_X_pow_sub_C (1 : F) hn.pos.ne'
  have hP_sep : P.Separable := separable_X_pow_sub_one_of_odd hn
  have hP_nodup : (UniqueFactorizationMonoid.normalizedFactors P).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hP_monic.ne_zero).mp
      hP_sep.squarefree
  set S : Finset F[X] := (UniqueFactorizationMonoid.normalizedFactors P).toFinset
  have hS_prod : ∏ p ∈ S, p = P := by
    have hcnt : (UniqueFactorizationMonoid.normalizedFactors P).prod = ∏ p ∈ S, p := by
      rw [Finset.prod_multiset_count]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Multiset.count_eq_one_of_mem hP_nodup (Multiset.mem_toFinset.mp hp), pow_one]
    have hlc := Polynomial.leadingCoeff_mul_prod_normalizedFactors P
    rwa [hP_monic.leadingCoeff, map_one, one_mul, hcnt] at hlc
  have hS_irred : ∀ p ∈ S, Irreducible p := fun p hp ↦
    ((Polynomial.mem_normalizedFactors_iff hP_monic.ne_zero).mp (Multiset.mem_toFinset.mp hp)).1
  have hS_monic : ∀ p ∈ S, p.Monic := fun p hp ↦
    ((Polynomial.mem_normalizedFactors_iff hP_monic.ne_zero).mp (Multiset.mem_toFinset.mp hp)).2.1
  have hS_cop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → IsCoprime p q := fun p hp q hq hpq ↦ by
    refine (EuclideanDomain.gcd_isUnit_iff).mp ?_
    rcases (hS_irred p hp).dvd_iff.mp (EuclideanDomain.gcd_dvd_left p q) with hu | hassoc
    · exact hu
    · exfalso
      have hp_dvd_q : p ∣ q := hassoc.dvd.trans (EuclideanDomain.gcd_dvd_right p q)
      rcases (hS_irred q hq).dvd_iff.mp hp_dvd_q with hpu | hassoc_pq
      · exact (hS_irred p hp).not_isUnit hpu
      · exact hpq
          (Polynomial.eq_of_monic_of_associated (hS_monic p hp) (hS_monic q hq) hassoc_pq.symm)
  exact ⟨hS_prod, hS_irred, hS_monic, hS_cop⟩

/-- Local component ring `DualNumber (F[X] ⧸ Ideal.span {p.1})` in the cyclic CRT product. -/
abbrev cyclicCRTComp (F : Type*) [Field F] {n : ℕ} (hn : Odd n)
    (p : cyclicFactorsFinset (F := F) hn) : Type _ :=
  DualNumber (F[X] ⧸ Ideal.span ({p.1} : Set F[X]))

/-- Chinese Remainder Theorem ring equivalence decomposing
`(DualNumber F)[X] ⧸ Ideal.span {X ^ n - 1}` into `∀ p, cyclicCRTComp F hn p` (`Odd n`,
`CharP F 2`). -/
noncomputable def cyclicCRTEquiv {F : Type*} [Field F] [CharP F 2]
    {n : ℕ} (hn : Odd n) :
    ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])) ≃+*
      ∀ p : cyclicFactorsFinset (F := F) hn, cyclicCRTComp F hn p := by
  obtain ⟨hS_prod, _, _, hS_cop⟩ := cyclicFactorsFinset_props (F := F) hn
  set S := cyclicFactorsFinset (F := F) hn
  have hS_inl_prod : ∏ p ∈ S, inlPoly p = (X ^ n - 1 : (DualNumber F)[X]) := by
    rw [← map_prod, hS_prod, map_sub, map_pow, map_one, inlPoly_def,
      Polynomial.coe_mapRingHom, Polynomial.map_X]
  have hS_inl_cop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → IsCoprime (inlPoly p) (inlPoly q) :=
    fun p hp q hq hpq ↦ (hS_cop p hp q hq hpq).map inlPoly
  have hJ_iInf : (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])) =
      ⨅ p : S, Ideal.span ({inlPoly p.1} : Set (DualNumber F)[X]) := by
    symm
    exact (finset_iInf_span_eq_span_prod S inlPoly hS_inl_cop).trans (by rw [hS_inl_prod])
  have hI_cop : Pairwise (Function.onFun IsCoprime
      (fun p : S ↦ Ideal.span ({inlPoly p.1} : Set (DualNumber F)[X]))) := fun p q hpq ↦
    (Ideal.isCoprime_span_singleton_iff _ _).mpr
      (hS_inl_cop p.1 p.2 q.1 q.2 (Subtype.coe_ne_coe.mpr hpq))
  exact (Ideal.quotEquivOfEq hJ_iInf).trans
    ((Ideal.quotientInfRingEquivPiQuotient _ hI_cop).trans
      (RingEquiv.piCongrRight fun p ↦ quotInlEquivDualQuot p.1))

/-- Action of `cyclicCRTEquiv hn` on `inlPoly q mod (X ^ n - 1)`. -/
theorem cyclicCRTEquiv_apply_mk {F : Type*} [Field F] [CharP F 2] {n : ℕ} (hn : Odd n)
    (q : F[X]) (p : cyclicFactorsFinset (F := F) hn) :
    cyclicCRTEquiv hn
        (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])) (inlPoly q)) p =
      TrivSqZeroExt.inl (Ideal.Quotient.mk (Ideal.span ({p.1} : Set F[X])) q) := by
  dsimp only [cyclicCRTEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    Ideal.quotientInfRingEquivPiQuotient_mk_apply, RingEquiv.piCongrRight_apply]
  exact quotInlEquivDualQuot_apply p.1 q

/-- Action of `cyclicCRTEquiv hn` on `C DualNumber.eps mod (X ^ n - 1)`. -/
theorem cyclicCRTEquiv_apply_eps {F : Type*} [Field F] [CharP F 2] {n : ℕ} (hn : Odd n)
    (p : cyclicFactorsFinset (F := F) hn) :
    cyclicCRTEquiv hn
        (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))
          (Polynomial.C DualNumber.eps)) p =
      DualNumber.eps := by
  dsimp only [cyclicCRTEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    Ideal.quotientInfRingEquivPiQuotient_mk_apply, RingEquiv.piCongrRight_apply]
  exact quotInlEquivDualQuot_apply_eps p.1

/-- Decomposition of `cyclicCRTEquiv hn (q mod (X ^ n - 1)) p` into `fstPoly q` and `sndPoly q`. -/
theorem cyclicCRTEquiv_eval_poly {F : Type*} [Field F] [CharP F 2] {n : ℕ} (hn : Odd n)
    (q : (DualNumber F)[X]) (p : cyclicFactorsFinset (F := F) hn) :
    cyclicCRTEquiv hn
        (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])) q) p =
      TrivSqZeroExt.inl (Ideal.Quotient.mk (Ideal.span ({p.1} : Set F[X])) (fstPoly q)) +
        DualNumber.eps *
          TrivSqZeroExt.inl (Ideal.Quotient.mk (Ideal.span ({p.1} : Set F[X])) (sndPoly q)) := by
  conv_lhs => rw [poly_decomp_dual q]
  rw [map_add, map_add, map_mul, map_mul, Pi.add_apply, Pi.mul_apply,
    cyclicCRTEquiv_apply_mk, cyclicCRTEquiv_apply_mk, cyclicCRTEquiv_apply_eps]

end CyclicCRT

end Papers.arxiv_1712_02081
