module

/- Source paper attribution (adapted work):
   Derived from David Oscari, "Explicit linear pfaffian representations of plane curves up to
   degree 5", arXiv:1712.03600 (v1), https://arxiv.org/abs/1712.03600.
   Copyright © 2017 David Oscari.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranty (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original author or arXiv is implied. -/

public import Papers.arxiv_1712_03600.Defs

/-!
# Explicit Linear Pfaffian Representations in Degrees 1, 2, and 3

Explicit nice global linear Pfaffian representations of generic homogeneous ternary polynomials in
degrees `d = 1`, `d = 2`, and `d = 3`, together with their specialization to arbitrary commutative
rings `R`, formalizing Section 2 (Example 2.2, equations (1) and (2), and Remark 2.4 following
Definition 2.3) of David Oscari's preprint *"Explicit linear pfaffian representations of plane
curves up to degree 5"* (`arXiv:1712.03600v1`).

## Main declarations

* `Papers.arxiv_1712_03600.degOneMonom`, `Papers.arxiv_1712_03600.degOneMatrices`,
  `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_degOne`,
  `Papers.arxiv_1712_03600.degOneGlobalMatrices`,
  `Papers.arxiv_1712_03600.isNiceGlobalPfaffianRepr_degOne`,
  `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_deg_one`,
  `Papers.arxiv_1712_03600.exists_nice_linearPfaffianRepr_of_deg_one`: explicit `2 × 2` nice
  linear Pfaffian representation for degree-`1` ternary forms.
* `Papers.arxiv_1712_03600.degTwoMonom`, `Papers.arxiv_1712_03600.degTwoMatrices`,
  `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_degTwo`,
  `Papers.arxiv_1712_03600.degTwoGlobalMatrices`,
  `Papers.arxiv_1712_03600.isNiceGlobalPfaffianRepr_degTwo`,
  `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_deg_two`,
  `Papers.arxiv_1712_03600.exists_nice_linearPfaffianRepr_of_deg_two`: explicit `4 × 4` nice
  linear Pfaffian representation for degree-`2` ternary forms.
* `Papers.arxiv_1712_03600.degThreeMonom`, `Papers.arxiv_1712_03600.degThreeMatrices`,
  `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_degThree`,
  `Papers.arxiv_1712_03600.degThreeGlobalMatrices`,
  `Papers.arxiv_1712_03600.isNiceGlobalPfaffianRepr_degThree`,
  `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_deg_three`,
  `Papers.arxiv_1712_03600.exists_nice_linearPfaffianRepr_of_deg_three`: explicit `6 × 6` nice
  linear Pfaffian representation for degree-`3` ternary forms.
* `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_le_three`,
  `Papers.arxiv_1712_03600.exists_nice_linearPfaffianRepr_of_le_three`: combined existence of nice
  linear Pfaffian representations for all ternary homogeneous polynomials of degree `1 ≤ d ≤ 3`.

## Source correspondence

* Example 2.2, equation (1): `Papers.arxiv_1712_03600.degTwoMonom`,
  `Papers.arxiv_1712_03600.degTwoMatrices`, `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_degTwo`,
  `Papers.arxiv_1712_03600.degTwoGlobalMatrices`,
  `Papers.arxiv_1712_03600.isNiceGlobalPfaffianRepr_degTwo`.
* Example 2.2, equation (2): `Papers.arxiv_1712_03600.degThreeMonom`,
  `Papers.arxiv_1712_03600.degThreeMatrices`,
  `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_degThree`,
  `Papers.arxiv_1712_03600.degThreeGlobalMatrices`,
  `Papers.arxiv_1712_03600.isNiceGlobalPfaffianRepr_degThree`.
* Remark 2.4 (following Definition 2.3): `Papers.arxiv_1712_03600.degOneMonom`,
  `Papers.arxiv_1712_03600.degOneMatrices`, `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_degOne`,
  `Papers.arxiv_1712_03600.degOneGlobalMatrices`,
  `Papers.arxiv_1712_03600.isNiceGlobalPfaffianRepr_degOne`,
  `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_deg_one`,
  `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_deg_two`,
  `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_deg_three`,
  `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_le_three`,
  `Papers.arxiv_1712_03600.exists_nice_linearPfaffianRepr_of_le_three`.

## Formalization Notes

In `main.tex` (`arXiv:1712.03600v1`), Example 2.2 equation (1) (line 310) prints the label of the
third matrix as `[b_{ij}]` instead of `[c_{ij}]`; the matrix entries and resulting Pfaffian
expansion are unaffected. See `README.md` (`## Formalization Notes`) for full details.
-/

@[expose] public section

namespace Papers.arxiv_1712_03600

/-! ### 0. Internal Helpers for Ternary Monomials and Nice Global Verification -/

section Helpers

private lemma ternaryMonom_sum_eq {d : ℕ} (α : TernaryMonom d) :
    α.1 0 + α.1 1 + α.1 2 = d := by
  simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype,
    Fin.sum_univ_three, add_assoc] using α.2

private lemma ternaryMonom_eq_monom3 {d : ℕ} {α : TernaryMonom d} {a b c : ℕ}
    (ha : α.1 0 = a) (hb : α.1 1 = b) (hc : α.1 2 = c) :
    α.1 = monom3 a b c := by
  ext i
  fin_cases i <;> simp [ha, hb, hc]

private lemma mem_pmOneZero_neg {S : Type*} [Ring S] {x : S}
    (hx : x ∈ ({-1, 0, 1} : Set S)) : -x ∈ ({-1, 0, 1} : Set S) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl | rfl
  · right; right; simp
  · right; left; simp
  · left; rfl

private lemma mem_pmOneZero_ne_X {σ : Type*} (α : σ) {c : MvPolynomial σ ℤ}
    (hc : c ∈ ({-1, 0, 1} : Set (MvPolynomial σ ℤ))) :
    c ≠ MvPolynomial.X α ∧ c ≠ -MvPolynomial.X α := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl
  · constructor <;> intro h
    · have h0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : ℤ))) h
      simp at h0
    · have h0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : ℤ))) h
      simp at h0
  · constructor <;> intro h
    · have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) h
      simp at h1
    · have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) h
      simp at h1
  · constructor <;> intro h
    · have h0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : ℤ))) h
      simp at h0
    · have h0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : ℤ))) h
      simp at h0

private lemma X_ne_neg_X {σ : Type*} (α β : σ) :
    (MvPolynomial.X α : MvPolynomial σ ℤ) ≠ -MvPolynomial.X β := by
  intro h
  have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) h
  simp at h1

private lemma isNiceGlobalPfaffianRepr_of_upper {d N : ℕ} (e : Fin N ≃ TernaryMonom d)
    (A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) (MvPolynomial (TernaryMonom d) ℤ))
    (hrepr : IsLinearPfaffianRepr (genericTernaryForm d) A)
    (pos : Fin N → Fin 3 × { p : Fin (2 * d) × Fin (2 * d) // p.1 < p.2 })
    (hpos_val : ∀ r : Fin N, A (pos r).1 (pos r).2.1.1 (pos r).2.1.2 = MvPolynomial.X (e r))
    (hoff : ∀ (k : Fin 3) (p : { p : Fin (2 * d) × Fin (2 * d) // p.1 < p.2 }),
      (∀ r : Fin N, (k, p) ≠ pos r) →
      A k p.1.1 p.1.2 ∈ ({-1, 0, 1} : Set (MvPolynomial (TernaryMonom d) ℤ))) :
    IsNiceGlobalPfaffianRepr d A := by
  have halt : ∀ k, (A k).IsAlternating := (isLinearPfaffianRepr_iff.mp hrepr).1
  refine (isNiceGlobalPfaffianRepr_iff d A).mpr ⟨hrepr, fun k i j ↦ ?_, fun α ↦ ?_⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · by_cases hex : ∃ r : Fin N, (k, ⟨(i, j), hij⟩) = pos r
      · rcases hex with ⟨r, hr⟩
        right
        refine ⟨e r, Or.inl ?_⟩
        have hval := hpos_val r
        rw [← hr] at hval
        exact hval
      · push Not at hex
        left
        exact hoff k ⟨(i, j), hij⟩ hex
    · left
      rw [(halt k).diag_eq_zero i]
      simp
    · rw [(halt k).apply_symm j i]
      by_cases hex : ∃ r : Fin N, (k, ⟨(j, i), hji⟩) = pos r
      · rcases hex with ⟨r, hr⟩
        right
        refine ⟨e r, Or.inr ?_⟩
        have hval := hpos_val r
        rw [← hr] at hval
        simp [hval]
      · push Not at hex
        left
        exact mem_pmOneZero_neg (hoff k ⟨(j, i), hji⟩ hex)
  · refine ⟨pos (e.symm α), Or.inl ?_, ?_⟩
    · simpa using hpos_val (e.symm α)
    · rintro ⟨k, p⟩ hq
      by_cases hex : ∃ r : Fin N, (k, p) = pos r
      · rcases hex with ⟨r, hr⟩
        have hval := hpos_val r
        rw [← hr] at hval
        dsimp only at hq
        rw [hval] at hq
        rcases hq with hX | hnegX
        · have her : e r = α := MvPolynomial.X_injective hX
          rw [hr, ← her, e.symm_apply_apply]
        · exact absurd hnegX (X_ne_neg_X (e r) α)
      · push Not at hex
        obtain ⟨hne1, hne2⟩ := mem_pmOneZero_ne_X α (hoff k p hex)
        rcases hq with hq | hq
        · exact absurd hq hne1
        · exact absurd hq hne2

private lemma sum_univ_ten {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

private lemma fin3_eq (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

end Helpers

/-! ### 1. Degree 1 -/

section DegreeOne

/-- Explicit enumeration of the `3` ternary monomials of degree `1`. -/
noncomputable def degOneMonom : Fin 3 ≃ TernaryMonom 1 where
  toFun := ![⟨monom3 1 0 0, by simp⟩, ⟨monom3 0 1 0, by simp⟩, ⟨monom3 0 0 1, by simp⟩]
  invFun α := if α.1 0 = 1 then 0 else if α.1 1 = 1 then 1 else 2
  left_inv k := by fin_cases k <;> simp
  right_inv α := by
    have hsum := ternaryMonom_sum_eq α
    have h0 : α.1 0 ≤ 1 := by omega
    have h1 : α.1 1 ≤ 1 := by omega
    interval_cases h0v : α.1 0 <;> interval_cases h1v : α.1 1
    · have hc : α.1 2 = 1 := by omega
      apply Subtype.ext; simpa [h0v, h1v] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · have hc : α.1 2 = 0 := by omega
      apply Subtype.ext; simpa [h0v, h1v] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · have hc : α.1 2 = 0 := by omega
      apply Subtype.ext; simpa [h0v] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · omega

/-- Definitional unfolding of `degOneMonom`. -/
theorem degOneMonom_def (k : Fin 3) :
    degOneMonom k =
      ![⟨monom3 1 0 0, by simp⟩, ⟨monom3 0 1 0, by simp⟩, ⟨monom3 0 0 1, by simp⟩] k :=
  rfl

/-- Coordinate values of `degOneMonom` in `Fin 3 →₀ ℕ`. -/
@[simp]
theorem degOneMonom_val_eq (k : Fin 3) :
    (degOneMonom k).1 = ![monom3 1 0 0, monom3 0 1 0, monom3 0 0 1] k := by
  fin_cases k <;> rfl

/-- Explicit `2 × 2` alternating coefficient matrices for degree-`1` ternary forms. -/
def degOneMatrices {S : Type*} [CommRing S] (θ : Fin 3 → S) :
    Fin 3 → Matrix (Fin (2 * 1)) (Fin (2 * 1)) S :=
  fun k ↦ skewOfUpper fun i j ↦ if i = 0 ∧ j = 1 then θ k else 0

/-- Definitional unfolding of `degOneMatrices`. -/
theorem degOneMatrices_def {S : Type*} [CommRing S] (θ : Fin 3 → S) (k : Fin 3) :
    degOneMatrices θ k = skewOfUpper fun i j ↦ if i = 0 ∧ j = 1 then θ k else 0 :=
  rfl

/-- Each matrix in `degOneMatrices θ` is alternating. -/
theorem isAlternating_degOneMatrices {S : Type*} [CommRing S] (θ : Fin 3 → S) (k : Fin 3) :
    (degOneMatrices θ k).IsAlternating :=
  isAlternating_skewOfUpper _

/-- Ring-homomorphism base change commutes with `degOneMatrices`. -/
@[simp]
theorem map_degOneMatrices {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) (θ : Fin 3 → S) (k : Fin 3) :
    (degOneMatrices θ k).map φ = degOneMatrices (fun r ↦ φ (θ r)) k := by
  rw [degOneMatrices_def, degOneMatrices_def, map_skewOfUpper]
  congr 1; ext i j
  split_ifs <;> simp

/-- Explicit Pfaffian evaluation of the ternary pencil formed from `degOneMatrices`. -/
theorem pfaffian_ternaryPencil_degOne {S : Type*} [CommRing S] (x y z : S) (θ : Fin 3 → S) :
    (ternaryPencil x y z
      (degOneMatrices θ 0) (degOneMatrices θ 1) (degOneMatrices θ 2)).pfaffian =
      θ 0 * x + θ 1 * y + θ 2 * z := by
  rw [Matrix.pfaffian_fin_two, ternaryPencil_apply]
  simp only [degOneMatrices_def, skewOfUpper_apply_of_lt _ (by decide : (0 : Fin 2) < 1),
    ↓reduceIte, and_self]
  ring

/-- Universal `2 × 2` nice global linear Pfaffian representation matrices in degree `1`. -/
noncomputable def degOneGlobalMatrices :
    Fin 3 → Matrix (Fin (2 * 1)) (Fin (2 * 1)) (MvPolynomial (TernaryMonom 1) ℤ) :=
  degOneMatrices (fun k ↦ MvPolynomial.X (degOneMonom k))

/-- Definitional unfolding of `degOneGlobalMatrices`. -/
theorem degOneGlobalMatrices_def :
    degOneGlobalMatrices = degOneMatrices (fun k ↦ MvPolynomial.X (degOneMonom k)) :=
  rfl

/-- Componentwise evaluation of `degOneGlobalMatrices`. -/
@[simp]
theorem degOneGlobalMatrices_apply (k : Fin 3) :
    degOneGlobalMatrices k = degOneMatrices (fun r ↦ MvPolynomial.X (degOneMonom r)) k :=
  rfl

/-- `degOneGlobalMatrices` is a nice global linear Pfaffian representation of the
universal degree-`1` ternary form `genericTernaryForm 1`. -/
theorem isNiceGlobalPfaffianRepr_degOne :
    IsNiceGlobalPfaffianRepr 1 degOneGlobalMatrices := by
  have hrepr : IsLinearPfaffianRepr (genericTernaryForm 1) degOneGlobalMatrices := by
    refine isLinearPfaffianRepr_iff.mpr ⟨fun k ↦ isAlternating_degOneMatrices _ k, ?_⟩
    rw [linearPencil_finThree_eq_ternaryPencil]
    simp only [degOneGlobalMatrices_apply, map_degOneMatrices, pfaffian_ternaryPencil_degOne]
    rw [genericTernaryForm_eq_sum_equiv degOneMonom, Fin.sum_univ_three]
    simp only [degOneMonom_val_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      monomial_monom3_one, pow_zero, pow_one, mul_one, one_mul]
  let pos : Fin 3 → Fin 3 × { p : Fin (2 * 1) × Fin (2 * 1) // p.1 < p.2 } :=
    fun r ↦ (r, ⟨(0, 1), by decide⟩)
  refine isNiceGlobalPfaffianRepr_of_upper degOneMonom degOneGlobalMatrices hrepr pos
    (fun r ↦ ?_) (fun k p hne ↦ ?_)
  · simp [pos, degOneGlobalMatrices_apply, degOneMatrices_def]
  · rcases p with ⟨⟨i, j⟩, hij⟩
    have hi : i = 0 ∧ j = 1 := by
      fin_cases i <;> fin_cases j <;> first | exact ⟨rfl, rfl⟩ | exact absurd hij (by decide)
    exact False.elim (hne k (Prod.ext rfl (Subtype.ext (Prod.ext hi.1 hi.2))))

/-- Every homogeneous ternary polynomial of degree `1` over any commutative ring `R` admits a
linear Pfaffian `R`-representation. -/
theorem admitsLinearPfaffianRepr_of_deg_one {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous 1) :
    AdmitsLinearPfaffianRepr 1 f :=
  admitsLinearPfaffianRepr_of_generic isNiceGlobalPfaffianRepr_degOne.1 hf

/-- Every homogeneous ternary polynomial of degree `1` over any commutative ring `R` admits a nice
linear Pfaffian `R`-representation. -/
theorem exists_nice_linearPfaffianRepr_of_deg_one {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous 1) :
    ∃ A, IsNiceLinearPfaffianRepr 1 f A :=
  ⟨_, (isNiceGlobalPfaffianRepr_degOne.spec hf).1⟩

end DegreeOne

/-! ### 2. Degree 2 -/

section DegreeTwo

/-- Explicit enumeration of the `6` ternary monomials of degree `2`. -/
noncomputable def degTwoMonom : Fin 6 ≃ TernaryMonom 2 where
  toFun := ![⟨monom3 2 0 0, by simp⟩, ⟨monom3 0 2 0, by simp⟩, ⟨monom3 0 0 2, by simp⟩,
    ⟨monom3 1 1 0, by simp⟩, ⟨monom3 1 0 1, by simp⟩, ⟨monom3 0 1 1, by simp⟩]
  invFun α :=
    if α.1 0 = 2 then 0
    else if α.1 1 = 2 then 1
    else if α.1 2 = 2 then 2
    else if α.1 0 = 1 ∧ α.1 1 = 1 then 3
    else if α.1 0 = 1 then 4
    else 5
  left_inv k := by fin_cases k <;> simp
  right_inv α := by
    have hsum := ternaryMonom_sum_eq α
    have h0 : α.1 0 ≤ 2 := by omega
    have h1 : α.1 1 ≤ 2 := by omega
    interval_cases h0v : α.1 0 <;> interval_cases h1v : α.1 1
    · have hc : α.1 2 = 2 := by omega
      apply Subtype.ext; simpa [h0v, h1v, hc] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · have hc : α.1 2 = 1 := by omega
      apply Subtype.ext; simpa [h0v, h1v, hc] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · have hc : α.1 2 = 0 := by omega
      apply Subtype.ext; simpa [h0v, h1v] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · have hc : α.1 2 = 1 := by omega
      apply Subtype.ext; simpa [h0v, h1v, hc] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · have hc : α.1 2 = 0 := by omega
      apply Subtype.ext; simpa [h0v, h1v, hc] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · omega
    · have hc : α.1 2 = 0 := by omega
      apply Subtype.ext; simpa [h0v] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · omega
    · omega

/-- Definitional unfolding of `degTwoMonom`. -/
theorem degTwoMonom_def (k : Fin 6) :
    degTwoMonom k =
      ![⟨monom3 2 0 0, by simp⟩, ⟨monom3 0 2 0, by simp⟩, ⟨monom3 0 0 2, by simp⟩,
        ⟨monom3 1 1 0, by simp⟩, ⟨monom3 1 0 1, by simp⟩, ⟨monom3 0 1 1, by simp⟩] k :=
  rfl

/-- Coordinate values of `degTwoMonom` in `Fin 3 →₀ ℕ`. -/
@[simp]
theorem degTwoMonom_val_eq (k : Fin 6) :
    (degTwoMonom k).1 =
      ![monom3 2 0 0, monom3 0 2 0, monom3 0 0 2,
        monom3 1 1 0, monom3 1 0 1, monom3 0 1 1] k := by
  fin_cases k <;> rfl

/-- Explicit `4 × 4` alternating coefficient matrices for degree-`2` ternary forms. -/
def degTwoMatrices {S : Type*} [CommRing S] (θ : Fin 6 → S) (k : Fin 3) :
    Matrix (Fin (2 * 2)) (Fin (2 * 2)) S :=
  skewOfUpper fun i j ↦
    if k = 0 then
      if i = 0 ∧ j = 1 then 1
      else if i = 0 ∧ j = 2 then θ 3
      else if i = 0 ∧ j = 3 then θ 4
      else if i = 2 ∧ j = 3 then θ 0
      else 0
    else if k = 1 then
      if i = 0 ∧ j = 2 then θ 1
      else if i = 0 ∧ j = 3 then θ 5
      else if i = 1 ∧ j = 3 then -1
      else 0
    else
      if i = 0 ∧ j = 3 then θ 2
      else if i = 1 ∧ j = 2 then 1
      else 0

/-- Definitional unfolding of `degTwoMatrices`. -/
theorem degTwoMatrices_def {S : Type*} [CommRing S] (θ : Fin 6 → S) (k : Fin 3) :
    degTwoMatrices θ k =
      skewOfUpper fun i j ↦
        if k = 0 then
          if i = 0 ∧ j = 1 then 1
          else if i = 0 ∧ j = 2 then θ 3
          else if i = 0 ∧ j = 3 then θ 4
          else if i = 2 ∧ j = 3 then θ 0
          else 0
        else if k = 1 then
          if i = 0 ∧ j = 2 then θ 1
          else if i = 0 ∧ j = 3 then θ 5
          else if i = 1 ∧ j = 3 then -1
          else 0
        else
          if i = 0 ∧ j = 3 then θ 2
          else if i = 1 ∧ j = 2 then 1
          else 0 :=
  rfl

/-- Each matrix in `degTwoMatrices θ` is alternating. -/
theorem isAlternating_degTwoMatrices {S : Type*} [CommRing S] (θ : Fin 6 → S) (k : Fin 3) :
    (degTwoMatrices θ k).IsAlternating :=
  isAlternating_skewOfUpper _

/-- Ring-homomorphism base change commutes with `degTwoMatrices`. -/
@[simp]
theorem map_degTwoMatrices {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) (θ : Fin 6 → S) (k : Fin 3) :
    (degTwoMatrices θ k).map φ = degTwoMatrices (fun r ↦ φ (θ r)) k := by
  rw [degTwoMatrices_def, degTwoMatrices_def, map_skewOfUpper]
  congr 1; ext i j
  split_ifs <;> simp

/-- Explicit Pfaffian evaluation of the ternary pencil formed from `degTwoMatrices`. -/
theorem pfaffian_ternaryPencil_degTwo {S : Type*} [CommRing S] (x y z : S) (θ : Fin 6 → S) :
    (ternaryPencil x y z
      (degTwoMatrices θ 0) (degTwoMatrices θ 1) (degTwoMatrices θ 2)).pfaffian =
      θ 0 * x ^ 2 + θ 1 * y ^ 2 + θ 2 * z ^ 2 + θ 3 * x * y + θ 4 * x * z + θ 5 * y * z := by
  rw [Matrix.pfaffian_fin_four]
  simp only [ternaryPencil_apply, degTwoMatrices_def,
    skewOfUpper_apply_of_lt _ (by decide : (0 : Fin 4) < 1),
    skewOfUpper_apply_of_lt _ (by decide : (0 : Fin 4) < 2),
    skewOfUpper_apply_of_lt _ (by decide : (0 : Fin 4) < 3),
    skewOfUpper_apply_of_lt _ (by decide : (1 : Fin 4) < 2),
    skewOfUpper_apply_of_lt _ (by decide : (1 : Fin 4) < 3),
    skewOfUpper_apply_of_lt _ (by decide : (2 : Fin 4) < 3)]
  norm_num
  ring

/-- Universal `4 × 4` nice global linear Pfaffian representation matrices in degree `2`. -/
noncomputable def degTwoGlobalMatrices :
    Fin 3 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) (MvPolynomial (TernaryMonom 2) ℤ) :=
  degTwoMatrices (fun k ↦ MvPolynomial.X (degTwoMonom k))

/-- Definitional unfolding of `degTwoGlobalMatrices`. -/
theorem degTwoGlobalMatrices_def :
    degTwoGlobalMatrices = degTwoMatrices (fun k ↦ MvPolynomial.X (degTwoMonom k)) :=
  rfl

/-- Componentwise evaluation of `degTwoGlobalMatrices`. -/
@[simp]
theorem degTwoGlobalMatrices_apply (k : Fin 3) :
    degTwoGlobalMatrices k = degTwoMatrices (fun r ↦ MvPolynomial.X (degTwoMonom r)) k :=
  rfl

/-- `degTwoGlobalMatrices` is a nice global linear Pfaffian representation of the
universal degree-`2` ternary form `genericTernaryForm 2`. -/
theorem isNiceGlobalPfaffianRepr_degTwo :
    IsNiceGlobalPfaffianRepr 2 degTwoGlobalMatrices := by
  have hrepr : IsLinearPfaffianRepr (genericTernaryForm 2) degTwoGlobalMatrices := by
    refine isLinearPfaffianRepr_iff.mpr ⟨fun k ↦ isAlternating_degTwoMatrices _ k, ?_⟩
    rw [linearPencil_finThree_eq_ternaryPencil]
    simp only [degTwoGlobalMatrices_apply, map_degTwoMatrices, pfaffian_ternaryPencil_degTwo]
    rw [genericTernaryForm_eq_sum_equiv degTwoMonom, Fin.sum_univ_six]
    simp only [degTwoMonom_val_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      monomial_monom3_one, pow_zero, pow_one, mul_one, one_mul]
    ring
  let pos : Fin 6 → Fin 3 × { p : Fin (2 * 2) × Fin (2 * 2) // p.1 < p.2 } :=
    ![(0, ⟨(2, 3), by decide⟩), (1, ⟨(0, 2), by decide⟩), (2, ⟨(0, 3), by decide⟩),
      (0, ⟨(0, 2), by decide⟩), (0, ⟨(0, 3), by decide⟩), (1, ⟨(0, 3), by decide⟩)]
  refine isNiceGlobalPfaffianRepr_of_upper degTwoMonom degTwoGlobalMatrices hrepr pos
    (fun r ↦ ?_) (fun k p hne ↦ ?_)
  · fin_cases r <;> simp [pos, degTwoGlobalMatrices_apply, degTwoMatrices_def]
  · rcases p with ⟨⟨i, j⟩, hij⟩
    rw [degTwoGlobalMatrices_apply, degTwoMatrices_def, skewOfUpper_apply_of_lt _ hij]
    rcases fin3_eq k with rfl | rfl | rfl
    · simp only [↓reduceIte]
      split_ifs with h01 h02 h03 h23
      · simp
      · exact False.elim (hne 3 (Prod.ext rfl (Subtype.ext (Prod.ext h02.1 h02.2))))
      · exact False.elim (hne 4 (Prod.ext rfl (Subtype.ext (Prod.ext h03.1 h03.2))))
      · exact False.elim (hne 0 (Prod.ext rfl (Subtype.ext (Prod.ext h23.1 h23.2))))
      · simp
    · simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      split_ifs with h02 h03 h13
      · exact False.elim (hne 1 (Prod.ext rfl (Subtype.ext (Prod.ext h02.1 h02.2))))
      · exact False.elim (hne 5 (Prod.ext rfl (Subtype.ext (Prod.ext h03.1 h03.2))))
      · simp
      · simp
    · simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
      split_ifs with h03 h12
      · exact False.elim (hne 2 (Prod.ext rfl (Subtype.ext (Prod.ext h03.1 h03.2))))
      · simp
      · simp

/-- Every homogeneous ternary polynomial of degree `2` over any commutative ring `R` admits a
linear Pfaffian `R`-representation. -/
theorem admitsLinearPfaffianRepr_of_deg_two {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous 2) :
    AdmitsLinearPfaffianRepr 2 f :=
  admitsLinearPfaffianRepr_of_generic isNiceGlobalPfaffianRepr_degTwo.1 hf

/-- Every homogeneous ternary polynomial of degree `2` over any commutative ring `R` admits a nice
linear Pfaffian `R`-representation. -/
theorem exists_nice_linearPfaffianRepr_of_deg_two {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous 2) :
    ∃ A, IsNiceLinearPfaffianRepr 2 f A :=
  ⟨_, (isNiceGlobalPfaffianRepr_degTwo.spec hf).1⟩

end DegreeTwo

/-! ### 3. Degree 3 -/

section DegreeThree

/-- Explicit enumeration of the `10` ternary monomials of degree `3`. -/
noncomputable def degThreeMonom : Fin 10 ≃ TernaryMonom 3 where
  toFun := ![⟨monom3 3 0 0, by simp⟩, ⟨monom3 0 3 0, by simp⟩, ⟨monom3 0 0 3, by simp⟩,
    ⟨monom3 2 1 0, by simp⟩, ⟨monom3 1 2 0, by simp⟩, ⟨monom3 2 0 1, by simp⟩,
    ⟨monom3 1 0 2, by simp⟩, ⟨monom3 0 2 1, by simp⟩, ⟨monom3 0 1 2, by simp⟩,
    ⟨monom3 1 1 1, by simp⟩]
  invFun α :=
    if α.1 0 = 3 then 0
    else if α.1 1 = 3 then 1
    else if α.1 2 = 3 then 2
    else if α.1 0 = 2 ∧ α.1 1 = 1 then 3
    else if α.1 0 = 1 ∧ α.1 1 = 2 then 4
    else if α.1 0 = 2 then 5
    else if α.1 0 = 1 ∧ α.1 2 = 2 then 6
    else if α.1 1 = 2 then 7
    else if α.1 1 = 1 ∧ α.1 2 = 2 then 8
    else 9
  left_inv k := by fin_cases k <;> simp
  right_inv α := by
    have hsum := ternaryMonom_sum_eq α
    have h0 : α.1 0 ≤ 3 := by omega
    have h1 : α.1 1 ≤ 3 := by omega
    interval_cases h0v : α.1 0 <;> interval_cases h1v : α.1 1
    · have hc : α.1 2 = 3 := by omega
      apply Subtype.ext; simpa [h0v, h1v, hc] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · have hc : α.1 2 = 2 := by omega
      apply Subtype.ext; simpa [h0v, h1v, hc] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · have hc : α.1 2 = 1 := by omega
      apply Subtype.ext; simpa [h0v, h1v, hc] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · have hc : α.1 2 = 0 := by omega
      apply Subtype.ext; simpa [h0v, h1v] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · have hc : α.1 2 = 2 := by omega
      apply Subtype.ext; simpa [h0v, h1v, hc] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · have hc : α.1 2 = 1 := by omega
      apply Subtype.ext; simpa [h0v, h1v, hc] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · have hc : α.1 2 = 0 := by omega
      apply Subtype.ext; simpa [h0v, h1v, hc] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · omega
    · have hc : α.1 2 = 1 := by omega
      apply Subtype.ext; simpa [h0v, h1v, hc] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · have hc : α.1 2 = 0 := by omega
      apply Subtype.ext; simpa [h0v, h1v, hc] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · omega
    · omega
    · have hc : α.1 2 = 0 := by omega
      apply Subtype.ext; simpa [h0v] using (ternaryMonom_eq_monom3 h0v h1v hc).symm
    · omega
    · omega
    · omega

/-- Definitional unfolding of `degThreeMonom`. -/
theorem degThreeMonom_def (k : Fin 10) :
    degThreeMonom k =
      ![⟨monom3 3 0 0, by simp⟩, ⟨monom3 0 3 0, by simp⟩, ⟨monom3 0 0 3, by simp⟩,
        ⟨monom3 2 1 0, by simp⟩, ⟨monom3 1 2 0, by simp⟩, ⟨monom3 2 0 1, by simp⟩,
        ⟨monom3 1 0 2, by simp⟩, ⟨monom3 0 2 1, by simp⟩, ⟨monom3 0 1 2, by simp⟩,
        ⟨monom3 1 1 1, by simp⟩] k :=
  rfl

/-- Coordinate values of `degThreeMonom` in `Fin 3 →₀ ℕ`. -/
@[simp]
theorem degThreeMonom_val_eq (k : Fin 10) :
    (degThreeMonom k).1 =
      ![monom3 3 0 0, monom3 0 3 0, monom3 0 0 3, monom3 2 1 0, monom3 1 2 0,
        monom3 2 0 1, monom3 1 0 2, monom3 0 2 1, monom3 0 1 2, monom3 1 1 1] k := by
  fin_cases k <;> rfl

/-- Explicit `6 × 6` alternating coefficient matrices for degree-`3` ternary forms. -/
def degThreeMatrices {S : Type*} [CommRing S] (θ : Fin 10 → S) (k : Fin 3) :
    Matrix (Fin (2 * 3)) (Fin (2 * 3)) S :=
  skewOfUpper fun i j ↦
    if k = 0 then
      if i = 0 ∧ j = 1 then θ 0
      else if i = 0 ∧ j = 2 then θ 9
      else if i = 0 ∧ j = 4 then θ 5
      else if i = 0 ∧ j = 5 then θ 4
      else if i = 2 ∧ j = 3 then -1
      else if i = 4 ∧ j = 5 then -1
      else 0
    else if k = 1 then
      if i = 0 ∧ j = 1 then θ 3
      else if i = 0 ∧ j = 4 then -1
      else if i = 0 ∧ j = 5 then θ 1
      else if i = 1 ∧ j = 2 then -1
      else if i = 3 ∧ j = 4 then -1
      else 0
    else
      if i = 0 ∧ j = 2 then θ 8
      else if i = 0 ∧ j = 3 then 1
      else if i = 0 ∧ j = 4 then θ 6
      else if i = 0 ∧ j = 5 then θ 7
      else if i = 1 ∧ j = 5 then 1
      else if i = 2 ∧ j = 4 then θ 2
      else 0

/-- Definitional unfolding of `degThreeMatrices`. -/
theorem degThreeMatrices_def {S : Type*} [CommRing S] (θ : Fin 10 → S) (k : Fin 3) :
    degThreeMatrices θ k =
      skewOfUpper fun i j ↦
        if k = 0 then
          if i = 0 ∧ j = 1 then θ 0
          else if i = 0 ∧ j = 2 then θ 9
          else if i = 0 ∧ j = 4 then θ 5
          else if i = 0 ∧ j = 5 then θ 4
          else if i = 2 ∧ j = 3 then -1
          else if i = 4 ∧ j = 5 then -1
          else 0
        else if k = 1 then
          if i = 0 ∧ j = 1 then θ 3
          else if i = 0 ∧ j = 4 then -1
          else if i = 0 ∧ j = 5 then θ 1
          else if i = 1 ∧ j = 2 then -1
          else if i = 3 ∧ j = 4 then -1
          else 0
        else
          if i = 0 ∧ j = 2 then θ 8
          else if i = 0 ∧ j = 3 then 1
          else if i = 0 ∧ j = 4 then θ 6
          else if i = 0 ∧ j = 5 then θ 7
          else if i = 1 ∧ j = 5 then 1
          else if i = 2 ∧ j = 4 then θ 2
          else 0 :=
  rfl

/-- Each matrix in `degThreeMatrices θ` is alternating. -/
theorem isAlternating_degThreeMatrices {S : Type*} [CommRing S] (θ : Fin 10 → S) (k : Fin 3) :
    (degThreeMatrices θ k).IsAlternating :=
  isAlternating_skewOfUpper _

/-- Ring-homomorphism base change commutes with `degThreeMatrices`. -/
@[simp]
theorem map_degThreeMatrices {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) (θ : Fin 10 → S) (k : Fin 3) :
    (degThreeMatrices θ k).map φ = degThreeMatrices (fun r ↦ φ (θ r)) k := by
  rw [degThreeMatrices_def, degThreeMatrices_def, map_skewOfUpper]
  congr 1; ext i j
  split_ifs <;> simp

/-- Explicit Pfaffian evaluation of the ternary pencil formed from
`degThreeMatrices`. -/
theorem pfaffian_ternaryPencil_degThree {S : Type*} [CommRing S] (x y z : S) (θ : Fin 10 → S) :
    (ternaryPencil x y z
      (degThreeMatrices θ 0) (degThreeMatrices θ 1) (degThreeMatrices θ 2)).pfaffian =
      θ 0 * x ^ 3 + θ 1 * y ^ 3 + θ 2 * z ^ 3 +
        θ 3 * x ^ 2 * y + θ 4 * x * y ^ 2 + θ 5 * x ^ 2 * z + θ 6 * x * z ^ 2 +
        θ 7 * y ^ 2 * z + θ 8 * y * z ^ 2 + θ 9 * x * y * z := by
  rw [← Matrix.submatrix_id_id (ternaryPencil x y z
    (degThreeMatrices θ 0) (degThreeMatrices θ 1) (degThreeMatrices θ 2))]
  rw [pfaffian_submatrix_fin6]
  simp only [pfaffian_submatrix_fin4, id_eq, vec4_zero, vec4_one,
    vec4_two, vec4_three, ternaryPencil_apply, degThreeMatrices_def,
    skewOfUpper_apply_of_lt _ (by decide : (0 : Fin 6) < 1),
    skewOfUpper_apply_of_lt _ (by decide : (0 : Fin 6) < 2),
    skewOfUpper_apply_of_lt _ (by decide : (0 : Fin 6) < 3),
    skewOfUpper_apply_of_lt _ (by decide : (0 : Fin 6) < 4),
    skewOfUpper_apply_of_lt _ (by decide : (0 : Fin 6) < 5),
    skewOfUpper_apply_of_lt _ (by decide : (1 : Fin 6) < 2),
    skewOfUpper_apply_of_lt _ (by decide : (1 : Fin 6) < 3),
    skewOfUpper_apply_of_lt _ (by decide : (1 : Fin 6) < 4),
    skewOfUpper_apply_of_lt _ (by decide : (1 : Fin 6) < 5),
    skewOfUpper_apply_of_lt _ (by decide : (2 : Fin 6) < 3),
    skewOfUpper_apply_of_lt _ (by decide : (2 : Fin 6) < 4),
    skewOfUpper_apply_of_lt _ (by decide : (2 : Fin 6) < 5),
    skewOfUpper_apply_of_lt _ (by decide : (3 : Fin 6) < 4),
    skewOfUpper_apply_of_lt _ (by decide : (3 : Fin 6) < 5),
    skewOfUpper_apply_of_lt _ (by decide : (4 : Fin 6) < 5)]
  norm_num
  ring

/-- Universal `6 × 6` nice global linear Pfaffian representation matrices in degree `3`. -/
noncomputable def degThreeGlobalMatrices :
    Fin 3 → Matrix (Fin (2 * 3)) (Fin (2 * 3)) (MvPolynomial (TernaryMonom 3) ℤ) :=
  degThreeMatrices (fun k ↦ MvPolynomial.X (degThreeMonom k))

/-- Definitional unfolding of `degThreeGlobalMatrices`. -/
theorem degThreeGlobalMatrices_def :
    degThreeGlobalMatrices = degThreeMatrices (fun k ↦ MvPolynomial.X (degThreeMonom k)) :=
  rfl

/-- Componentwise evaluation of `degThreeGlobalMatrices`. -/
@[simp]
theorem degThreeGlobalMatrices_apply (k : Fin 3) :
    degThreeGlobalMatrices k = degThreeMatrices (fun r ↦ MvPolynomial.X (degThreeMonom r)) k :=
  rfl

/-- `degThreeGlobalMatrices` is a nice global linear Pfaffian representation of the
universal degree-`3` ternary form `genericTernaryForm 3`. -/
theorem isNiceGlobalPfaffianRepr_degThree :
    IsNiceGlobalPfaffianRepr 3 degThreeGlobalMatrices := by
  have hrepr : IsLinearPfaffianRepr (genericTernaryForm 3) degThreeGlobalMatrices := by
    refine isLinearPfaffianRepr_iff.mpr ⟨fun k ↦ isAlternating_degThreeMatrices _ k, ?_⟩
    rw [linearPencil_finThree_eq_ternaryPencil]
    simp only [degThreeGlobalMatrices_apply, map_degThreeMatrices, pfaffian_ternaryPencil_degThree]
    rw [genericTernaryForm_eq_sum_equiv degThreeMonom, sum_univ_ten]
    simp only [degThreeMonom_val_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      monomial_monom3_one, pow_zero, pow_one, mul_one, one_mul]
    ring
  let pos : Fin 10 → Fin 3 × { p : Fin (2 * 3) × Fin (2 * 3) // p.1 < p.2 } :=
    ![(0, ⟨(0, 1), by decide⟩), (1, ⟨(0, 5), by decide⟩), (2, ⟨(2, 4), by decide⟩),
      (1, ⟨(0, 1), by decide⟩), (0, ⟨(0, 5), by decide⟩), (0, ⟨(0, 4), by decide⟩),
      (2, ⟨(0, 4), by decide⟩), (2, ⟨(0, 5), by decide⟩), (2, ⟨(0, 2), by decide⟩),
      (0, ⟨(0, 2), by decide⟩)]
  refine isNiceGlobalPfaffianRepr_of_upper degThreeMonom degThreeGlobalMatrices hrepr pos
    (fun r ↦ ?_) (fun k p hne ↦ ?_)
  · fin_cases r <;> simp [pos, degThreeGlobalMatrices_apply, degThreeMatrices_def]
  · rcases p with ⟨⟨i, j⟩, hij⟩
    rw [degThreeGlobalMatrices_apply, degThreeMatrices_def, skewOfUpper_apply_of_lt _ hij]
    rcases fin3_eq k with rfl | rfl | rfl
    · simp only [↓reduceIte]
      split_ifs with h01 h02 h04 h05 h23 h45
      · exact False.elim (hne 0 (Prod.ext rfl (Subtype.ext (Prod.ext h01.1 h01.2))))
      · exact False.elim (hne 9 (Prod.ext rfl (Subtype.ext (Prod.ext h02.1 h02.2))))
      · exact False.elim (hne 5 (Prod.ext rfl (Subtype.ext (Prod.ext h04.1 h04.2))))
      · exact False.elim (hne 4 (Prod.ext rfl (Subtype.ext (Prod.ext h05.1 h05.2))))
      · simp
      · simp
      · simp
    · simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      split_ifs with h01 h04 h05 h12 h34
      · exact False.elim (hne 3 (Prod.ext rfl (Subtype.ext (Prod.ext h01.1 h01.2))))
      · simp
      · exact False.elim (hne 1 (Prod.ext rfl (Subtype.ext (Prod.ext h05.1 h05.2))))
      · simp
      · simp
      · simp
    · simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
      split_ifs with h02 h03 h04 h05 h15 h24
      · exact False.elim (hne 8 (Prod.ext rfl (Subtype.ext (Prod.ext h02.1 h02.2))))
      · simp
      · exact False.elim (hne 6 (Prod.ext rfl (Subtype.ext (Prod.ext h04.1 h04.2))))
      · exact False.elim (hne 7 (Prod.ext rfl (Subtype.ext (Prod.ext h05.1 h05.2))))
      · simp
      · exact False.elim (hne 2 (Prod.ext rfl (Subtype.ext (Prod.ext h24.1 h24.2))))
      · simp

/-- Every homogeneous ternary polynomial of degree `3` over any commutative ring `R` admits a
linear Pfaffian `R`-representation. -/
theorem admitsLinearPfaffianRepr_of_deg_three {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous 3) :
    AdmitsLinearPfaffianRepr 3 f :=
  admitsLinearPfaffianRepr_of_generic isNiceGlobalPfaffianRepr_degThree.1 hf

/-- Every homogeneous ternary polynomial of degree `3` over any commutative ring `R` admits a nice
linear Pfaffian `R`-representation. -/
theorem exists_nice_linearPfaffianRepr_of_deg_three {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous 3) :
    ∃ A, IsNiceLinearPfaffianRepr 3 f A :=
  ⟨_, (isNiceGlobalPfaffianRepr_degThree.spec hf).1⟩

end DegreeThree

/-! ### 4. Combined Low-Degree Existence (`1 ≤ d ≤ 3`) -/

section CombinedLowDegree

/-- Every homogeneous ternary polynomial of degree `d` with `1 ≤ d ≤ 3` over any commutative ring
`R` admits a linear Pfaffian `R`-representation. -/
theorem admitsLinearPfaffianRepr_of_le_three {R : Type*} [CommRing R] {d : ℕ}
    (hd₁ : 1 ≤ d) (hd₃ : d ≤ 3) {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous d) :
    AdmitsLinearPfaffianRepr d f := by
  interval_cases d
  · exact admitsLinearPfaffianRepr_of_deg_one hf
  · exact admitsLinearPfaffianRepr_of_deg_two hf
  · exact admitsLinearPfaffianRepr_of_deg_three hf

/-- Every homogeneous ternary polynomial of degree `d` with `1 ≤ d ≤ 3` over any commutative ring
`R` admits a nice linear Pfaffian `R`-representation. -/
theorem exists_nice_linearPfaffianRepr_of_le_three {R : Type*} [CommRing R] {d : ℕ}
    (hd₁ : 1 ≤ d) (hd₃ : d ≤ 3) {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous d) :
    ∃ A, IsNiceLinearPfaffianRepr d f A := by
  interval_cases d
  · exact exists_nice_linearPfaffianRepr_of_deg_one hf
  · exact exists_nice_linearPfaffianRepr_of_deg_two hf
  · exact exists_nice_linearPfaffianRepr_of_deg_three hf

end CombinedLowDegree

end Papers.arxiv_1712_03600
