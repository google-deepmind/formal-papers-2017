/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengwei Liu, Kim Morrison, David
   Penneys, "Lifting shadings on symmetrically self-dual subfactor planar algebras",
   arXiv:1709.05023 (v1), https://arxiv.org/abs/1709.05023. Original paper copyright (c) 2017
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
module

public import PaperLib.Algebra.Superalgebra.CommutationFactor
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.IntegralDomain

/-!
# Bicharacters on finite abelian groups

A bicharacter on an abelian group `A` is a pairing `χ : A × A → ℂ` which is a character in each
variable. By Tambara and Yamagami, the fusion categories with simple objects `A ∪ {m}` and fusion
rules `m ⊗ m ≅ ⨁_{g ∈ A} g` are classified by triples `(A, χ, ±)` with `χ` a non-degenerate
symmetric bicharacter, up to automorphisms of `A`. This module develops the elementary theory of
bicharacters used in Section 3 of Liu, Morrison and Penneys, *Lifting shadings on symmetrically
self-dual subfactor planar algebras* (`arXiv:1709.05023v1`), and proves the two counting
statements of Example 2.4.

## Main definitions

* `Bicharacter A`: complex bicharacters on a commutative group `A`, written multiplicatively.
  `Bicharacter.equivColorAlgebra` identifies them with `ColorAlgebra.Bicharacter (Additive A) ℂ`
  from `PaperLib.Algebra.Superalgebra.CommutationFactor`.
* `Bicharacter.IsNonDegenerate`, `Bicharacter.IsSymmetric`, and `Bicharacter.IsEquiv`, the
  equivalence of bicharacters under isomorphisms of groups.
* `Bicharacter.ofZMod2Form`: the bicharacter `(-1)^{B(a, b)}` of a biadditive form
  `B : V × V → ℤ/2`, and `Bicharacter.ofZMod4Root`: the bicharacter `z^{ab}` on `ℤ/4` of a fourth
  root of unity `z`.
* `zmod2ProdDiag`, `zmod2ProdHyp`: the two non-degenerate symmetric bicharacters on `ℤ/2 × ℤ/2`.
* `zmod4Pos`, `zmod4Neg`: the two non-degenerate symmetric bicharacters on `ℤ/4`.

## Main results

* `Bicharacter.norm_eq_one`, `Bicharacter.star_eq_inv_left`, `Bicharacter.star_eq_inv_right`: on a
  finite group, the values of a bicharacter lie on the unit circle.
* `Bicharacter.sum_right_eq`, `Bicharacter.sum_left_eq`, `Bicharacter.unitarity_right`,
  `Bicharacter.unitarity_left`: orthogonality relations for a non-degenerate bicharacter.
* `example_2_4_zmod2Prod`: up to equivalence there are exactly two non-degenerate symmetric
  bicharacters on `ℤ/2 × ℤ/2` (Example 2.4).
* `example_2_4_zmod4`: up to equivalence there are exactly two non-degenerate symmetric
  bicharacters on `ℤ/4` (Example 2.4).
-/

namespace Papers.arxiv_1709_05023

public section

/-- A complex bicharacter `χ : A × A → ℂ` on a commutative group `A`: a character in each
argument. -/
structure Bicharacter (A : Type*) [CommGroup A] : Type _ where
  /-- The underlying pairing `A → A → ℂ`. -/
  toFun : A → A → ℂ
  /-- Multiplicativity in the first argument. -/
  map_mul_left' : ∀ g₁ g₂ h : A, toFun (g₁ * g₂) h = toFun g₁ h * toFun g₂ h
  /-- Multiplicativity in the second argument. -/
  map_mul_right' : ∀ g h₁ h₂ : A, toFun g (h₁ * h₂) = toFun g h₁ * toFun g h₂
  /-- Normalization at the identity in the first argument. -/
  map_one_left' : ∀ h : A, toFun 1 h = 1
  /-- Normalization at the identity in the second argument. -/
  map_one_right' : ∀ g : A, toFun g 1 = 1

namespace Bicharacter

section Basic

variable {A : Type*} [CommGroup A]

instance : CoeFun (Bicharacter A) (fun _ => A → A → ℂ) where
  coe := toFun

/-- Two bicharacters are equal if they take the same values. -/
@[ext]
theorem ext {χ₁ χ₂ : Bicharacter A} (h : ∀ g h, χ₁ g h = χ₂ g h) : χ₁ = χ₂ := by
  obtain ⟨f₁, _, _, _, _⟩ := χ₁
  obtain ⟨f₂, _, _, _, _⟩ := χ₂
  obtain rfl : f₁ = f₂ := funext₂ h
  rfl

@[simp]
lemma map_mul_left (χ : Bicharacter A) (g₁ g₂ h : A) : χ (g₁ * g₂) h = χ g₁ h * χ g₂ h :=
  χ.map_mul_left' g₁ g₂ h

@[simp]
lemma map_mul_right (χ : Bicharacter A) (g h₁ h₂ : A) : χ g (h₁ * h₂) = χ g h₁ * χ g h₂ :=
  χ.map_mul_right' g h₁ h₂

@[simp]
lemma map_one_left (χ : Bicharacter A) (h : A) : χ 1 h = 1 :=
  χ.map_one_left' h

@[simp]
lemma map_one_right (χ : Bicharacter A) (g : A) : χ g 1 = 1 :=
  χ.map_one_right' g

/-- The character `g ↦ χ g h` of `A`. -/
def leftHom (χ : Bicharacter A) (h : A) : A →* ℂ where
  toFun g := χ g h
  map_one' := χ.map_one_left h
  map_mul' g₁ g₂ := χ.map_mul_left g₁ g₂ h

/-- The character `h ↦ χ g h` of `A`. -/
def rightHom (χ : Bicharacter A) (g : A) : A →* ℂ where
  toFun h := χ g h
  map_one' := χ.map_one_right g
  map_mul' h₁ h₂ := χ.map_mul_right g h₁ h₂

lemma map_npow_left (χ : Bicharacter A) (g h : A) (n : ℕ) : χ (g ^ n) h = χ g h ^ n :=
  map_pow (χ.leftHom h) g n

lemma map_npow_right (χ : Bicharacter A) (g h : A) (n : ℕ) : χ g (h ^ n) = χ g h ^ n :=
  map_pow (χ.rightHom g) h n

lemma mul_inv_left (χ : Bicharacter A) (g h : A) : χ g h * χ g⁻¹ h = 1 := by
  rw [← χ.map_mul_left, mul_inv_cancel, χ.map_one_left]

lemma mul_inv_right (χ : Bicharacter A) (g h : A) : χ g h * χ g h⁻¹ = 1 := by
  rw [← χ.map_mul_right, mul_inv_cancel, χ.map_one_right]

lemma ne_zero (χ : Bicharacter A) (g h : A) : χ g h ≠ 0 :=
  left_ne_zero_of_mul_eq_one (χ.mul_inv_left g h)

lemma map_inv_left (χ : Bicharacter A) (g h : A) : χ g⁻¹ h = (χ g h)⁻¹ :=
  eq_inv_of_mul_eq_one_right (χ.mul_inv_left g h)

lemma map_inv_right (χ : Bicharacter A) (g h : A) : χ g h⁻¹ = (χ g h)⁻¹ :=
  eq_inv_of_mul_eq_one_right (χ.mul_inv_right g h)

lemma map_inv_left_eq_right (χ : Bicharacter A) (g h : A) : χ g⁻¹ h = χ g h⁻¹ := by
  rw [χ.map_inv_left, χ.map_inv_right]

/-- Complex bicharacters on `A` are the same as the bicharacters `Additive A × Additive A → ℂˣ`
of `PaperLib.Algebra.Superalgebra.CommutationFactor`. -/
noncomputable def equivColorAlgebra :
    Bicharacter A ≃ ColorAlgebra.Bicharacter (Additive A) ℂ where
  toFun χ :=
    { toFun := fun a b => Units.mk0 (χ a.toMul b.toMul) (χ.ne_zero _ _)
      map_add_left' := fun a b c => Units.ext (χ.map_mul_left a.toMul b.toMul c.toMul)
      map_add_right' := fun a b c => Units.ext (χ.map_mul_right a.toMul b.toMul c.toMul) }
  invFun β :=
    { toFun := fun g h => (β (.ofMul g) (.ofMul h) : ℂ)
      map_mul_left' := fun g₁ g₂ h =>
        congrArg Units.val (β.map_add_left (.ofMul g₁) (.ofMul g₂) (.ofMul h))
      map_mul_right' := fun g h₁ h₂ =>
        congrArg Units.val (β.map_add_right (.ofMul g) (.ofMul h₁) (.ofMul h₂))
      map_one_left' := fun h => congrArg Units.val (β.map_zero_left (.ofMul h))
      map_one_right' := fun g => congrArg Units.val (β.map_zero_right (.ofMul g)) }
  left_inv χ := by
    ext g h
    rfl
  right_inv β := by
    ext a b
    rfl

/-- A bicharacter is *non-degenerate* if its left and right kernels are trivial. -/
@[expose] def IsNonDegenerate (χ : Bicharacter A) : Prop :=
  (∀ g : A, (∀ h : A, χ g h = 1) → g = 1) ∧
  (∀ h : A, (∀ g : A, χ g h = 1) → h = 1)

/-- A bicharacter is *symmetric* if `χ g h = χ h g` for all `g` and `h`. -/
@[expose] def IsSymmetric (χ : Bicharacter A) : Prop :=
  ∀ g h : A, χ g h = χ h g

/-- Two bicharacters `χ` on `A` and `χ'` on `A'` are *equivalent* if there is an isomorphism of
groups `e : A ≃* A'` with `χ' (e g) (e h) = χ g h` (Example 2.4). -/
@[expose] def IsEquiv {A' : Type*} [CommGroup A']
    (χ : Bicharacter A) (χ' : Bicharacter A') : Prop :=
  ∃ e : A ≃* A', ∀ g h : A, χ' (e g) (e h) = χ g h

lemma IsEquiv.refl (χ : Bicharacter A) : χ.IsEquiv χ :=
  ⟨MulEquiv.refl A, fun _ _ => rfl⟩

lemma IsEquiv.symm {A' : Type*} [CommGroup A'] {χ : Bicharacter A} {χ' : Bicharacter A'}
    (h : χ.IsEquiv χ') : χ'.IsEquiv χ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun g h => by simpa using (he (e.symm g) (e.symm h)).symm⟩

lemma IsEquiv.trans {A' A'' : Type*} [CommGroup A'] [CommGroup A'']
    {χ : Bicharacter A} {χ' : Bicharacter A'} {χ'' : Bicharacter A''}
    (h₁ : χ.IsEquiv χ') (h₂ : χ'.IsEquiv χ'') : χ.IsEquiv χ'' := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁.trans e₂, fun g h => by simp [he₂, he₁]⟩

end Basic

/-! ### Bicharacters on finite groups -/

section Finite

variable {A : Type*} [CommGroup A]

/-- On a finite group `A`, every value of a bicharacter is an `|A|`-th root of unity. -/
theorem pow_card_eq_one [Fintype A] (χ : Bicharacter A) (g h : A) :
    χ g h ^ Fintype.card A = 1 := by
  rw [← χ.map_npow_left, _root_.pow_card_eq_one, χ.map_one_left]

/-- On a finite group, every value of a bicharacter lies on the unit circle. -/
theorem norm_eq_one [Finite A] (χ : Bicharacter A) (g h : A) : ‖χ g h‖ = 1 := by
  have := Fintype.ofFinite A
  exact Complex.norm_eq_one_of_pow_eq_one (χ.pow_card_eq_one g h) Fintype.card_ne_zero

/-- `conj (χ g h) = χ g⁻¹ h`. -/
theorem star_eq_inv_left [Finite A] (χ : Bicharacter A) (g h : A) : star (χ g h) = χ g⁻¹ h := by
  rw [χ.map_inv_left, Complex.inv_eq_conj (χ.norm_eq_one g h)]
  rfl

/-- `conj (χ g h) = χ g h⁻¹`. -/
theorem star_eq_inv_right [Finite A] (χ : Bicharacter A) (g h : A) : star (χ g h) = χ g h⁻¹ := by
  rw [χ.star_eq_inv_left, χ.map_inv_left_eq_right]

/-- Orthogonality in the second argument: `∑_h χ(g, h) = |A| δ_{g, 1}` for a non-degenerate
bicharacter `χ`. -/
theorem sum_right_eq [Fintype A] [DecidableEq A] (χ : Bicharacter A) (hnd : χ.IsNonDegenerate)
    (g : A) :
    (∑ h : A, χ g h) = if g = 1 then (Fintype.card A : ℂ) else 0 := by
  split_ifs with hg
  · simp [hg]
  · exact sum_hom_units_eq_zero (χ.rightHom g) fun h1 =>
      hg (hnd.left g fun h => DFunLike.congr_fun h1 h)

/-- Orthogonality in the first argument: `∑_g χ(g, h) = |A| δ_{h, 1}` for a non-degenerate
bicharacter `χ`. -/
theorem sum_left_eq [Fintype A] [DecidableEq A] (χ : Bicharacter A) (hnd : χ.IsNonDegenerate)
    (h : A) :
    (∑ g : A, χ g h) = if h = 1 then (Fintype.card A : ℂ) else 0 := by
  split_ifs with hh
  · simp [hh]
  · exact sum_hom_units_eq_zero (χ.leftHom h) fun h1 =>
      hh (hnd.right h fun g => DFunLike.congr_fun h1 g)

/-- Unitarity in the second argument: `∑_h χ(g₁, h) conj(χ(g₂, h)) = |A| δ_{g₁, g₂}`. -/
theorem unitarity_right [Fintype A] [DecidableEq A] (χ : Bicharacter A) (hnd : χ.IsNonDegenerate)
    (g₁ g₂ : A) :
    (∑ h : A, χ g₁ h * star (χ g₂ h)) = if g₁ = g₂ then (Fintype.card A : ℂ) else 0 := by
  have hrew : (∑ h : A, χ g₁ h * star (χ g₂ h)) = ∑ h : A, χ (g₁ * g₂⁻¹) h :=
    Finset.sum_congr rfl fun h _ => by rw [χ.star_eq_inv_left, ← χ.map_mul_left]
  rw [hrew, χ.sum_right_eq hnd (g₁ * g₂⁻¹)]
  simp [mul_inv_eq_one]

/-- Unitarity in the first argument: `∑_g χ(g, h₁) conj(χ(g, h₂)) = |A| δ_{h₁, h₂}`. -/
theorem unitarity_left [Fintype A] [DecidableEq A] (χ : Bicharacter A) (hnd : χ.IsNonDegenerate)
    (h₁ h₂ : A) :
    (∑ g : A, χ g h₁ * star (χ g h₂)) = if h₁ = h₂ then (Fintype.card A : ℂ) else 0 := by
  have hrew : (∑ g : A, χ g h₁ * star (χ g h₂)) = ∑ g : A, χ g (h₁ * h₂⁻¹) :=
    Finset.sum_congr rfl fun g _ => by rw [χ.star_eq_inv_right, ← χ.map_mul_right]
  rw [hrew, χ.sum_left_eq hnd (h₁ * h₂⁻¹)]
  simp [mul_inv_eq_one]

end Finite

end Bicharacter

/-! ### Sign bicharacters of biadditive forms over `ℤ/2` -/

private lemma zmod2_cases {P : ZMod 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ x : ZMod 2, P x := by
  intro x
  fin_cases x
  · exact h0
  · exact h1

/-- The sign character `ℤ/2 → ℂ`, sending `0` to `1` and `1` to `-1`. -/
@[expose] def zmod2SignC (x : ZMod 2) : ℂ :=
  if x = 0 then 1 else -1

@[simp]
lemma zmod2SignC_zero : zmod2SignC 0 = 1 := rfl

@[simp]
lemma zmod2SignC_one : zmod2SignC 1 = -1 := by
  simp [zmod2SignC]

lemma zmod2SignC_add (x y : ZMod 2) : zmod2SignC (x + y) = zmod2SignC x * zmod2SignC y := by
  induction x using zmod2_cases <;> induction y using zmod2_cases <;>
    simp [zmod2SignC, show (1 : ZMod 2) + 1 = 0 by decide]

lemma zmod2SignC_eq_one_iff {x : ZMod 2} : zmod2SignC x = 1 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zmod2SignC_zero]⟩
  by_contra hx
  simp only [zmod2SignC, hx, ite_false] at h
  norm_num at h

namespace Bicharacter

section ZMod2Form

variable {V : Type*} [AddCommGroup V] {B : V → V → ZMod 2}
  {hl : ∀ a b c, B (a + b) c = B a c + B b c} {hr : ∀ a b c, B a (b + c) = B a b + B a c}

/-- The bicharacter `(a, b) ↦ (-1)^{B(a, b)}` on `V` attached to a biadditive form
`B : V × V → ℤ/2`. -/
@[expose] def ofZMod2Form (B : V → V → ZMod 2) (hl : ∀ a b c, B (a + b) c = B a c + B b c)
    (hr : ∀ a b c, B a (b + c) = B a b + B a c) : Bicharacter (Multiplicative V) where
  toFun g h := zmod2SignC (B g.toAdd h.toAdd)
  map_mul_left' g₁ g₂ h := by rw [toAdd_mul, hl, zmod2SignC_add]
  map_mul_right' g h₁ h₂ := by rw [toAdd_mul, hr, zmod2SignC_add]
  map_one_left' h := by
    have h0 : B 0 h.toAdd = 0 := by simpa using hl 0 0 h.toAdd
    rw [toAdd_one, h0, zmod2SignC_zero]
  map_one_right' g := by
    have h0 : B g.toAdd 0 = 0 := by simpa using hr g.toAdd 0 0
    rw [toAdd_one, h0, zmod2SignC_zero]

@[simp]
lemma ofZMod2Form_apply (a b : V) :
    ofZMod2Form B hl hr (.ofAdd a) (.ofAdd b) = zmod2SignC (B a b) := rfl

lemma ofZMod2Form_isSymmetric (hB : ∀ a b, B a b = B b a) : (ofZMod2Form B hl hr).IsSymmetric :=
  fun g h => congrArg zmod2SignC (hB g.toAdd h.toAdd)

lemma ofZMod2Form_isNonDegenerate_iff :
    (ofZMod2Form B hl hr).IsNonDegenerate ↔
      (∀ a, (∀ b, B a b = 0) → a = 0) ∧ (∀ b, (∀ a, B a b = 0) → b = 0) := by
  simp only [IsNonDegenerate, Multiplicative.forall, ofZMod2Form_apply, zmod2SignC_eq_one_iff,
    ofAdd_eq_one]

/-- An isomorphism of groups which preserves the forms is an equivalence of their sign
bicharacters. -/
lemma ofZMod2Form_isEquiv {V' : Type*} [AddCommGroup V'] {B' : V' → V' → ZMod 2}
    {hl' : ∀ a b c, B' (a + b) c = B' a c + B' b c} {hr' : ∀ a b c, B' a (b + c) = B' a b + B' a c}
    (e : V ≃+ V') (h : ∀ a b, B' (e a) (e b) = B a b) :
    (ofZMod2Form B hl hr).IsEquiv (ofZMod2Form B' hl' hr') :=
  ⟨AddEquiv.toMultiplicative e, fun g k => congrArg zmod2SignC (h g.toAdd k.toAdd)⟩

end ZMod2Form

end Bicharacter

/-!
### Example 2.4: bicharacters on `ℤ/2 × ℤ/2`

By Tambara and Yamagami, the fusion categories with fusion rules `TY(A)` correspond to triples
`(A, χ, ±)` with `χ` a non-degenerate symmetric bicharacter on `A`, up to automorphisms of `A`.
Example 2.4 records that there are four such categories for `A = ℤ/2 × ℤ/2`, that is, exactly two
non-degenerate symmetric bicharacters up to equivalence.
-/

/-- The diagonal bicharacter on `ℤ/2 × ℤ/2`: `χ((a₁, a₂), (b₁, b₂)) = (-1)^(a₁ b₁ + a₂ b₂)`. -/
@[expose] def zmod2ProdDiag : Bicharacter (Multiplicative (ZMod 2 × ZMod 2)) :=
  .ofZMod2Form (fun a b => a.fst * b.fst + a.snd * b.snd)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)

/-- The hyperbolic bicharacter on `ℤ/2 × ℤ/2`: `χ((a₁, a₂), (b₁, b₂)) = (-1)^(a₁ b₂ + a₂ b₁)`. -/
@[expose] def zmod2ProdHyp : Bicharacter (Multiplicative (ZMod 2 × ZMod 2)) :=
  .ofZMod2Form (fun a b => a.fst * b.snd + a.snd * b.fst)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)

/-- `zmod2ProdDiag` is symmetric. -/
theorem zmod2ProdDiag_isSymmetric : zmod2ProdDiag.IsSymmetric :=
  Bicharacter.ofZMod2Form_isSymmetric (by decide)

/-- `zmod2ProdHyp` is symmetric. -/
theorem zmod2ProdHyp_isSymmetric : zmod2ProdHyp.IsSymmetric :=
  Bicharacter.ofZMod2Form_isSymmetric (by decide)

/-- `zmod2ProdDiag` is non-degenerate. -/
theorem zmod2ProdDiag_isNonDegenerate : zmod2ProdDiag.IsNonDegenerate :=
  Bicharacter.ofZMod2Form_isNonDegenerate_iff.mpr ⟨by decide, by decide⟩

/-- `zmod2ProdHyp` is non-degenerate. -/
theorem zmod2ProdHyp_isNonDegenerate : zmod2ProdHyp.IsNonDegenerate :=
  Bicharacter.ofZMod2Form_isNonDegenerate_iff.mpr ⟨by decide, by decide⟩

/-- `zmod2ProdDiag` and `zmod2ProdHyp` are not equivalent: `zmod2ProdHyp` is trivial on the
diagonal, whereas `zmod2ProdDiag` takes the value `-1` at `((1, 0), (1, 0))`. -/
theorem not_isEquiv_zmod2ProdDiag_zmod2ProdHyp : ¬ zmod2ProdDiag.IsEquiv zmod2ProdHyp := by
  rintro ⟨e, he⟩
  have hHyp : ∀ p : ZMod 2 × ZMod 2, p.fst * p.snd + p.snd * p.fst = 0 := by decide
  have h := he (.ofAdd (1, 0)) (.ofAdd (1, 0))
  have h₁ : zmod2ProdHyp (e (.ofAdd (1, 0))) (e (.ofAdd (1, 0))) = 1 :=
    zmod2SignC_eq_one_iff.mpr (hHyp _)
  have h₂ : zmod2ProdDiag (.ofAdd (1, 0)) (.ofAdd (1, 0)) = -1 :=
    (congrArg zmod2SignC (by decide : (1 : ZMod 2) * 1 + 0 * 0 = 1)).trans zmod2SignC_one
  rw [h₁, h₂] at h
  norm_num at h

/-- The automorphism `(a, b) ↦ (a + b, b)` of `ℤ/2 × ℤ/2`. -/
private def zmod2ProdShear : ZMod 2 × ZMod 2 ≃+ ZMod 2 × ZMod 2 where
  toFun p := (p.fst + p.snd, p.snd)
  invFun p := (p.fst + p.snd, p.snd)
  left_inv p := by revert p; decide
  right_inv p := by revert p; decide
  map_add' p q := by revert p q; decide

/-- The symmetric biadditive form on `ℤ/2 × ℤ/2` with Gram matrix
`[[β₁₁, β₁₂], [β₁₂, β₂₂]]`. -/
private def gramForm (β₁₁ β₁₂ β₂₂ : ZMod 2) (a b : ZMod 2 × ZMod 2) : ZMod 2 :=
  β₁₁ * (a.fst * b.fst) + β₁₂ * (a.fst * b.snd + a.snd * b.fst) + β₂₂ * (a.snd * b.snd)

/-- The sign bicharacter of `gramForm`. -/
private def gramBicharacter (β₁₁ β₁₂ β₂₂ : ZMod 2) :
    Bicharacter (Multiplicative (ZMod 2 × ZMod 2)) :=
  .ofZMod2Form (gramForm β₁₁ β₁₂ β₂₂)
    (fun a b c => by simp only [gramForm, Prod.fst_add, Prod.snd_add]; ring)
    (fun a b c => by simp only [gramForm, Prod.fst_add, Prod.snd_add]; ring)

/-- A bicharacter on `ℤ/2 × ℤ/2` is determined by its values on the generators `(1, 0)` and
`(0, 1)`. -/
private lemma ext_zmod2Prod {χ χ' : Bicharacter (Multiplicative (ZMod 2 × ZMod 2))}
    (h₁₁ : χ (.ofAdd (1, 0)) (.ofAdd (1, 0)) = χ' (.ofAdd (1, 0)) (.ofAdd (1, 0)))
    (h₁₂ : χ (.ofAdd (1, 0)) (.ofAdd (0, 1)) = χ' (.ofAdd (1, 0)) (.ofAdd (0, 1)))
    (h₂₁ : χ (.ofAdd (0, 1)) (.ofAdd (1, 0)) = χ' (.ofAdd (0, 1)) (.ofAdd (1, 0)))
    (h₂₂ : χ (.ofAdd (0, 1)) (.ofAdd (0, 1)) = χ' (.ofAdd (0, 1)) (.ofAdd (0, 1))) :
    χ = χ' := by
  have hdecomp : ∀ a : ZMod 2 × ZMod 2, Multiplicative.ofAdd a =
      Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) ^ a.fst.val *
        Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) ^ a.snd.val := fun a =>
    congrArg Multiplicative.ofAdd
      (show a = a.fst.val • ((1, 0) : ZMod 2 × ZMod 2) + a.snd.val • (0, 1) by revert a; decide)
  ext g k
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective k
  rw [hdecomp a, hdecomp b]
  simp only [Bicharacter.map_mul_left, Bicharacter.map_mul_right, Bicharacter.map_npow_left,
    Bicharacter.map_npow_right, h₁₁, h₁₂, h₂₁, h₂₂]

/-- Every symmetric bicharacter on `ℤ/2 × ℤ/2` is the sign bicharacter of a symmetric form. -/
private lemma exists_eq_gramBicharacter (χ : Bicharacter (Multiplicative (ZMod 2 × ZMod 2)))
    (hsym : χ.IsSymmetric) : ∃ β₁₁ β₁₂ β₂₂, χ = gramBicharacter β₁₁ β₁₂ β₂₂ := by
  -- every value of `χ` is a sign, since every element of `ℤ/2 × ℤ/2` has order at most two
  have hval : ∀ g h, ∃ β : ZMod 2, χ g h = zmod2SignC β := fun g h => by
    have hg : g ^ 2 = 1 :=
      congrArg Multiplicative.ofAdd ((by decide : ∀ a : ZMod 2 × ZMod 2, 2 • a = 0) g.toAdd)
    have hsq : χ g h ^ 2 = 1 := by rw [← χ.map_npow_left, hg, χ.map_one_left]
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exact ⟨0, h1⟩
    · exact ⟨1, h1.trans zmod2SignC_one.symm⟩
  obtain ⟨β₁₁, h₁₁⟩ := hval (.ofAdd (1, 0)) (.ofAdd (1, 0))
  obtain ⟨β₁₂, h₁₂⟩ := hval (.ofAdd (1, 0)) (.ofAdd (0, 1))
  obtain ⟨β₂₂, h₂₂⟩ := hval (.ofAdd (0, 1)) (.ofAdd (0, 1))
  have h₂₁ := (hsym (.ofAdd (0, 1)) (.ofAdd (1, 0))).trans h₁₂
  refine ⟨β₁₁, β₁₂, β₂₂, ext_zmod2Prod ?_ ?_ ?_ ?_⟩ <;>
    simp [h₁₁, h₁₂, h₂₁, h₂₂, gramBicharacter, gramForm]

/-- The classification of symmetric biadditive forms on `ℤ/2 × ℤ/2`: such a form is degenerate,
or equivalent to the diagonal form, or equal to the hyperbolic form. -/
private lemma gramForm_classification : ∀ β₁₁ β₁₂ β₂₂ : ZMod 2,
    (∃ a, a ≠ 0 ∧ ∀ b, gramForm β₁₁ β₁₂ β₂₂ a b = 0) ∨
    (∀ a b : ZMod 2 × ZMod 2, a.fst * b.fst + a.snd * b.snd = gramForm β₁₁ β₁₂ β₂₂ a b) ∨
    (∀ a b, (zmod2ProdShear a).fst * (zmod2ProdShear b).fst +
      (zmod2ProdShear a).snd * (zmod2ProdShear b).snd = gramForm β₁₁ β₁₂ β₂₂ a b) ∨
    (∀ a b, (zmod2ProdShear a.swap).fst * (zmod2ProdShear b.swap).fst +
      (zmod2ProdShear a.swap).snd * (zmod2ProdShear b.swap).snd = gramForm β₁₁ β₁₂ β₂₂ a b) ∨
    (∀ a b : ZMod 2 × ZMod 2, a.fst * b.snd + a.snd * b.fst = gramForm β₁₁ β₁₂ β₂₂ a b) := by
  decide

/-- **Example 2.4.** Up to equivalence, there are exactly two non-degenerate symmetric
bicharacters on `ℤ/2 × ℤ/2`, namely `zmod2ProdDiag` and `zmod2ProdHyp`. With the sign `±` this
gives the four Tambara-Yamagami categories for `ℤ/2 × ℤ/2`. -/
theorem example_2_4_zmod2Prod :
    zmod2ProdDiag.IsNonDegenerate ∧ zmod2ProdDiag.IsSymmetric ∧
    zmod2ProdHyp.IsNonDegenerate ∧ zmod2ProdHyp.IsSymmetric ∧
    ¬ zmod2ProdDiag.IsEquiv zmod2ProdHyp ∧
    ∀ χ : Bicharacter (Multiplicative (ZMod 2 × ZMod 2)),
      χ.IsNonDegenerate → χ.IsSymmetric →
      χ.IsEquiv zmod2ProdDiag ∨ χ.IsEquiv zmod2ProdHyp := by
  refine ⟨zmod2ProdDiag_isNonDegenerate, zmod2ProdDiag_isSymmetric,
    zmod2ProdHyp_isNonDegenerate, zmod2ProdHyp_isSymmetric,
    not_isEquiv_zmod2ProdDiag_zmod2ProdHyp, fun χ hnd hsym => ?_⟩
  obtain ⟨β₁₁, β₁₂, β₂₂, rfl⟩ := exists_eq_gramBicharacter χ hsym
  rcases gramForm_classification β₁₁ β₁₂ β₂₂ with ⟨a, ha, hker⟩ | h | h | h | h
  · exact absurd ((Bicharacter.ofZMod2Form_isNonDegenerate_iff.mp hnd).left a hker) ha
  · exact .inl (Bicharacter.ofZMod2Form_isEquiv (AddEquiv.refl _) h)
  · exact .inl (Bicharacter.ofZMod2Form_isEquiv zmod2ProdShear h)
  · exact .inl (Bicharacter.ofZMod2Form_isEquiv (AddEquiv.prodComm.trans zmod2ProdShear) h)
  · exact .inr (Bicharacter.ofZMod2Form_isEquiv (AddEquiv.refl _) h)

/-!
### Example 2.4: bicharacters on `ℤ/4`

Example 2.4 also records that there are four Tambara-Yamagami categories for `A = ℤ/4`, that is,
exactly two non-degenerate symmetric bicharacters up to equivalence. They are `(a, b) ↦ i^{ab}`
and `(a, b) ↦ (-i)^{ab}`.
-/

private lemma zmod4_cases {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ x : ZMod 4, P x := by
  intro x
  fin_cases x
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma pow_zmod4_mul_add (z : ℂ) (hz : z ^ 4 = 1) (a₁ a₂ b : ZMod 4) :
    z ^ ((a₁ + a₂).val * b.val) = z ^ (a₁.val * b.val) * z ^ (a₂.val * b.val) := by
  rw [← pow_add, ← add_mul, pow_eq_pow_mod _ hz, pow_eq_pow_mod ((a₁.val + a₂.val) * b.val) hz,
    ZMod.val_add, Nat.mod_mul_mod]

namespace Bicharacter

/-- The bicharacter `(a, b) ↦ z^{ab}` on `ℤ/4` attached to a fourth root of unity `z`. -/
@[expose] def ofZMod4Root (z : ℂ) (hz : z ^ 4 = 1) : Bicharacter (Multiplicative (ZMod 4)) where
  toFun g h := z ^ (g.toAdd.val * h.toAdd.val)
  map_mul_left' _ _ _ := by exact pow_zmod4_mul_add z hz _ _ _
  map_mul_right' g h₁ h₂ := by
    simpa only [toAdd_mul, mul_comm] using pow_zmod4_mul_add z hz h₁.toAdd h₂.toAdd g.toAdd
  map_one_left' _ := by simp
  map_one_right' _ := by simp

lemma ofZMod4Root_isSymmetric (z : ℂ) (hz : z ^ 4 = 1) : (ofZMod4Root z hz).IsSymmetric :=
  fun g h => congrArg (z ^ ·) (mul_comm g.toAdd.val h.toAdd.val)

/-- If `z` is a primitive fourth root of unity, then `(a, b) ↦ z^{ab}` is non-degenerate. -/
lemma ofZMod4Root_isNonDegenerate {z : ℂ} (hz : z ^ 4 = 1) (hz2 : z ^ 2 = -1) :
    (ofZMod4Root z hz).IsNonDegenerate := by
  have hleft : ∀ g : Multiplicative (ZMod 4), (∀ h, ofZMod4Root z hz g h = 1) → g = 1 := by
    intro g hg
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    have h1 : z ^ (a.val * (1 : ZMod 4).val) = 1 := hg (.ofAdd 1)
    induction a using zmod4_cases
    · rfl
    · rw [show (1 : ZMod 4).val * (1 : ZMod 4).val = 1 from rfl, pow_one] at h1
      norm_num [h1] at hz2
    · rw [show (2 : ZMod 4).val * (1 : ZMod 4).val = 2 from rfl, hz2] at h1
      norm_num at h1
    · rw [show (3 : ZMod 4).val * (1 : ZMod 4).val = 3 from rfl] at h1
      have hz1 : z = -1 := by linear_combination (-1 : ℂ) * h1 + z * hz2
      norm_num [hz1] at hz2
  exact ⟨hleft, fun h hh => hleft h fun g => (ofZMod4Root_isSymmetric z hz h g).trans (hh g)⟩

end Bicharacter

private lemma neg_I_pow_four : (-Complex.I) ^ 4 = 1 :=
  (Even.neg_pow (by decide) _).trans Complex.I_pow_four

/-- The bicharacter `χ(a, b) = i^(a b)` on `ℤ/4`. -/
@[expose] def zmod4Pos : Bicharacter (Multiplicative (ZMod 4)) :=
  .ofZMod4Root Complex.I Complex.I_pow_four

/-- The bicharacter `χ(a, b) = (-i)^(a b)` on `ℤ/4`. -/
@[expose] def zmod4Neg : Bicharacter (Multiplicative (ZMod 4)) :=
  .ofZMod4Root (-Complex.I) (by exact neg_I_pow_four)

/-- `zmod4Pos` is symmetric. -/
theorem zmod4Pos_isSymmetric : zmod4Pos.IsSymmetric :=
  Bicharacter.ofZMod4Root_isSymmetric _ _

/-- `zmod4Neg` is symmetric. -/
theorem zmod4Neg_isSymmetric : zmod4Neg.IsSymmetric :=
  Bicharacter.ofZMod4Root_isSymmetric _ _

/-- `zmod4Pos` is non-degenerate. -/
theorem zmod4Pos_isNonDegenerate : zmod4Pos.IsNonDegenerate :=
  Bicharacter.ofZMod4Root_isNonDegenerate _ Complex.I_sq

/-- `zmod4Neg` is non-degenerate. -/
theorem zmod4Neg_isNonDegenerate : zmod4Neg.IsNonDegenerate :=
  Bicharacter.ofZMod4Root_isNonDegenerate _ (by rw [neg_sq, Complex.I_sq])

/-- `zmod4Pos` and `zmod4Neg` are not equivalent: `zmod4Pos` takes the value `i` at `(1, 1)`,
whereas the values of `zmod4Neg` on the diagonal are `1` and `-i`. -/
theorem not_isEquiv_zmod4Pos_zmod4Neg : ¬ zmod4Pos.IsEquiv zmod4Neg := by
  rintro ⟨e, he⟩
  have h : (-Complex.I) ^ (_ * _) = Complex.I ^ ((1 : ZMod 4).val * (1 : ZMod 4).val) :=
    he (.ofAdd 1) (.ofAdd 1)
  have hdiag : ∀ a : ZMod 4, a.val * a.val % 4 = 0 ∨ a.val * a.val % 4 = 1 := by decide
  rw [show (1 : ZMod 4).val * (1 : ZMod 4).val = 1 from rfl, pow_one,
    pow_eq_pow_mod _ neg_I_pow_four] at h
  rcases hdiag (e (.ofAdd 1)).toAdd with h4 | h4 <;> rw [h4] at h <;>
    norm_num [Complex.ext_iff] at h

/-- **Example 2.4.** Up to equivalence, there are exactly two non-degenerate symmetric
bicharacters on `ℤ/4`, namely `zmod4Pos` and `zmod4Neg`. With the sign `±` this gives the four
Tambara-Yamagami categories for `ℤ/4`. In fact every non-degenerate bicharacter on `ℤ/4` is equal
to `zmod4Pos` or to `zmod4Neg`. -/
theorem example_2_4_zmod4 :
    zmod4Pos.IsNonDegenerate ∧ zmod4Pos.IsSymmetric ∧
    zmod4Neg.IsNonDegenerate ∧ zmod4Neg.IsSymmetric ∧
    ¬ zmod4Pos.IsEquiv zmod4Neg ∧
    ∀ χ : Bicharacter (Multiplicative (ZMod 4)),
      χ.IsNonDegenerate → χ.IsSymmetric →
      χ.IsEquiv zmod4Pos ∨ χ.IsEquiv zmod4Neg := by
  refine ⟨zmod4Pos_isNonDegenerate, zmod4Pos_isSymmetric,
    zmod4Neg_isNonDegenerate, zmod4Neg_isSymmetric,
    not_isEquiv_zmod4Pos_zmod4Neg, fun χ hnd _ => ?_⟩
  -- `χ` is determined by the fourth root of unity `z = χ(1, 1)`: `χ(a, b) = z^{ab}`
  let g₁ : Multiplicative (ZMod 4) := .ofAdd 1
  let z : ℂ := χ g₁ g₁
  have hz4 : z ^ 4 = 1 := χ.pow_card_eq_one g₁ g₁
  have hdecomp : ∀ g : Multiplicative (ZMod 4), g = g₁ ^ g.toAdd.val := fun g =>
    congrArg Multiplicative.ofAdd
      ((by decide : ∀ a : ZMod 4, a = a.val • (1 : ZMod 4)) g.toAdd)
  have heval : ∀ g h : Multiplicative (ZMod 4), χ g h = z ^ (g.toAdd.val * h.toAdd.val) :=
    fun g h => by
      conv_lhs => rw [hdecomp g, hdecomp h]
      rw [χ.map_npow_left, χ.map_npow_right, ← pow_mul, mul_comm]
  -- `z² ≠ 1`, as otherwise `2` would lie in the kernel of `χ`
  have hz2_ne : z ^ 2 ≠ 1 := fun hsq => by
    have hker : g₁ ^ 2 = 1 := hnd.left (g₁ ^ 2) fun h => by
      rw [χ.map_npow_left, hdecomp h, χ.map_npow_right, ← pow_mul, mul_comm _ 2, pow_mul, hsq,
        one_pow]
    exact absurd (congrArg Multiplicative.toAdd hker) (by decide : (2 : ℕ) • (1 : ZMod 4) ≠ 0)
  -- hence `z² = -1` and `z = ± i`
  have hz2 : z ^ 2 = -1 :=
    (sq_eq_one_iff.mp (by rw [← pow_mul]; exact hz4)).resolve_left hz2_ne
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz2.trans Complex.I_sq.symm) with hz | hz
  · exact .inl ⟨MulEquiv.refl _, fun g h => by rw [heval g h, hz]; rfl⟩
  · exact .inr ⟨MulEquiv.refl _, fun g h => by rw [heval g h, hz]; rfl⟩

end

end Papers.arxiv_1709_05023
