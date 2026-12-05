module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, David Penneys, "Monoidal
   categories enriched in braided monoidal categories", arXiv:1701.00567,
   https://arxiv.org/abs/1701.00567. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Alternating Integer Powers of a Braiding ($\beta^k$)

Defines `swapObj`, `swapHom`, `braidPowIso`, and `braidPow` for arbitrary integers `k : ℤ` in a
braided monoidal category `V`, together with naturality, parity addition, inverse cancellation,
unitors, and associativity laws used by `Rotation.lean` (Section 2.4 of Morrison and Penneys,
`arXiv:1701.00567v1`).

## Main declarations

- `Papers.arxiv_1701_00567.swapObj`, `Papers.arxiv_1701_00567.swapHom`: target tensor object
  and transport morphism for the `k`-th alternating braiding power.
- `Papers.arxiv_1701_00567.braidPowIso`, `Papers.arxiv_1701_00567.braidPow`: the `k`-th
  alternating braiding isomorphism/morphism $\beta^k : X \otimes Y \to \mathrm{swapObj}\ k\ X\ Y$.
- `Papers.arxiv_1701_00567.braidPow_natural_even`,
  `Papers.arxiv_1701_00567.braidPow_natural_odd`,
  `Papers.arxiv_1701_00567.braidPow_assoc_even`,
  `Papers.arxiv_1701_00567.braidPow_assoc_odd`: naturality and associativity identities.

## Source correspondence

- `enriched.tex`, Section 2.4 (Rotation, lines 923–965,
  `arXiv:1701.00567v1`).
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace Papers.arxiv_1701_00567

universe w v

section SwapObj

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]

/-- Target tensor object after applying the `k`-th alternating braiding power `braidPow k X Y`. -/
@[expose] def swapObj (k : ℤ) (X Y : V) : V :=
  if k % 2 = 0 then X ⊗ Y else Y ⊗ X

theorem swapObj_def (k : ℤ) :
    swapObj k = fun X Y : V ↦ if k % 2 = 0 then X ⊗ Y else Y ⊗ X := rfl

@[simp]
theorem swapObj_apply (k : ℤ) (X Y : V) :
    swapObj k X Y = if k % 2 = 0 then X ⊗ Y else Y ⊗ X := rfl

theorem swapObj_even {k : ℤ} (hk : Even k) (X Y : V) :
    swapObj k X Y = X ⊗ Y := by
  have he : k % 2 = 0 := Int.even_iff.mp hk
  rw [swapObj_apply]; split_ifs; rfl

theorem swapObj_odd {k : ℤ} (hk : Odd k) (X Y : V) :
    swapObj k X Y = Y ⊗ X := by
  have hne : k % 2 ≠ 0 := by rw [Int.odd_iff.mp hk]; decide
  rw [swapObj_apply]; split_ifs with h
  · exact absurd h hne
  · rfl

theorem swapObj_add_even {m : ℤ} (hm : Even m) (k : ℤ) (X Y : V) :
    swapObj (m + k) X Y = swapObj k X Y := by
  have hm2 : (m + k) % 2 = k % 2 := by
    rw [Int.add_emod, Int.even_iff.mp hm, zero_add, Int.emod_emod]
  simp only [swapObj_apply, hm2]

/-- Transport morphism on `swapObj k X Y` induced by `f : X ⟶ X'` and `g : Y ⟶ Y'`. -/
noncomputable def swapHom (k : ℤ) {X X' Y Y' : V} (f : X ⟶ X') (g : Y ⟶ Y') :
    swapObj k X Y ⟶ swapObj k X' Y' :=
  if hk : k % 2 = 0 then
    eqToHom (swapObj_even (Int.even_iff.mpr hk) X Y) ≫ (f ⊗ₘ g) ≫
      eqToHom (swapObj_even (Int.even_iff.mpr hk) X' Y').symm
  else
    have hko : Odd k := Int.not_even_iff_odd.mp (fun he ↦ hk (Int.even_iff.mp he))
    eqToHom (swapObj_odd hko X Y) ≫ (g ⊗ₘ f) ≫ eqToHom (swapObj_odd hko X' Y').symm

theorem swapHom_even {k : ℤ} (hk : Even k) {X X' Y Y' : V} (f : X ⟶ X') (g : Y ⟶ Y') :
    swapHom k f g =
      eqToHom (swapObj_even hk X Y) ≫ (f ⊗ₘ g) ≫ eqToHom (swapObj_even hk X' Y').symm := by
  have he : k % 2 = 0 := Int.even_iff.mp hk
  dsimp only [swapHom]; split_ifs; rfl

theorem swapHom_odd {k : ℤ} (hk : Odd k) {X X' Y Y' : V} (f : X ⟶ X') (g : Y ⟶ Y') :
    swapHom k f g =
      eqToHom (swapObj_odd hk X Y) ≫ (g ⊗ₘ f) ≫ eqToHom (swapObj_odd hk X' Y').symm := by
  have hne : k % 2 ≠ 0 := by rw [Int.odd_iff.mp hk]; decide
  dsimp only [swapHom]; split_ifs with h
  · exact absurd h hne
  · rfl

end SwapObj

section BraidingPowers

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

private noncomputable def doubleBraidNat (X Y : V) : ℕ → (X ⊗ Y ≅ X ⊗ Y)
  | 0 => Iso.refl (X ⊗ Y)
  | n + 1 => β_ X Y ≪≫ β_ Y X ≪≫ doubleBraidNat X Y n

/-- Double-braiding isomorphism `(β_ Y X ∘ β_ X Y)^m` on `X ⊗ Y` for `m : ℤ`. -/
noncomputable def doubleBraidZ (X Y : V) : ℤ → (X ⊗ Y ≅ X ⊗ Y)
  | Int.ofNat n => doubleBraidNat X Y n
  | Int.negSucc n => (doubleBraidNat X Y (n + 1)).symm

private lemma doubleBraidNat_add (X Y : V) (m n : ℕ) :
    doubleBraidNat X Y (m + n) = doubleBraidNat X Y m ≪≫ doubleBraidNat X Y n := by
  induction m with
  | zero => simp [doubleBraidNat]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [doubleBraidNat, ih, Iso.trans_assoc]

@[simp]
theorem doubleBraidZ_zero (X Y : V) : doubleBraidZ X Y 0 = Iso.refl (X ⊗ Y) := by
  change doubleBraidNat X Y 0 = _
  rfl

theorem doubleBraidZ_one (X Y : V) : doubleBraidZ X Y 1 = β_ X Y ≪≫ β_ Y X := by
  change doubleBraidNat X Y 1 = _
  simp [doubleBraidNat]

private lemma doubleBraidZ_neg_one (X Y : V) :
    doubleBraidZ X Y (-1) = (β_ X Y ≪≫ β_ Y X).symm := by
  change (doubleBraidNat X Y 1).symm = _
  simp [doubleBraidNat]

private lemma doubleBraidZ_neg (X Y : V) (m : ℤ) :
    doubleBraidZ X Y (-m) = (doubleBraidZ X Y m).symm := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => apply Iso.ext; simp [doubleBraidZ, doubleBraidNat]
    | succ n => rfl
  | negSucc n =>
    change doubleBraidNat X Y (n + 1) = (doubleBraidNat X Y (n + 1)).symm.symm
    simp

private lemma doubleBraidNat_comm (X Y : V) (m n : ℕ) :
    (doubleBraidNat X Y m).hom ≫ (doubleBraidNat X Y n).hom =
      (doubleBraidNat X Y n).hom ≫ (doubleBraidNat X Y m).hom := by
  have h1 := congrArg Iso.hom (doubleBraidNat_add X Y m n)
  have h2 := congrArg Iso.hom (doubleBraidNat_add X Y n m)
  rw [Nat.add_comm] at h1
  exact h1.symm.trans h2

private lemma doubleBraidZ_add (X Y : V) (m n : ℤ) :
    doubleBraidZ X Y (m + n) = doubleBraidZ X Y m ≪≫ doubleBraidZ X Y n := by
  have inv_eq : ∀ {A B : V} (α : A ≅ B) (f : B ⟶ A), α.hom ≫ f = 𝟙 A → α.inv = f := by
    intro _ _ α f h; rw [← Category.comp_id α.inv, ← h, ← Category.assoc, α.inv_hom_id,
      Category.id_comp]
  have cancel_left : ∀ a b : ℕ,
      doubleBraidZ X Y (↑a + Int.negSucc b) =
        doubleBraidZ X Y a ≪≫ doubleBraidZ X Y (Int.negSucc b) := by
    intro a b
    by_cases h : a ≤ b + 1
    · have hsub : (↑a : ℤ) + Int.negSucc b = -((b + 1 - a : ℕ) : ℤ) := by omega
      have hadd : (b + 1 - a) + a = b + 1 := by omega
      rw [hsub, doubleBraidZ_neg]; apply Iso.ext
      dsimp only [doubleBraidZ, Iso.trans_hom, Iso.symm_hom]
      refine inv_eq _ _ ?_
      have hd := congrArg Iso.hom (doubleBraidNat_add X Y (b + 1 - a) a)
      rw [hadd] at hd; dsimp only [Iso.trans_hom] at hd
      rw [← Category.assoc, ← hd, Iso.hom_inv_id]
    · have hsub : (↑a : ℤ) + Int.negSucc b = ((a - (b + 1) : ℕ) : ℤ) := by omega
      have hadd : (a - (b + 1)) + (b + 1) = a := by omega
      rw [hsub]; apply Iso.ext; dsimp only [doubleBraidZ, Iso.trans_hom, Iso.symm_hom]
      refine (Iso.eq_comp_inv _).mpr ?_
      have hd := congrArg Iso.hom (doubleBraidNat_add X Y (a - (b + 1)) (b + 1))
      rw [hadd] at hd; exact hd.symm
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b => exact doubleBraidNat_add X Y a b
    | negSucc b => exact cancel_left a b
  | negSucc a =>
    cases n with
    | ofNat b =>
      change doubleBraidZ X Y (Int.negSucc a + (b : ℤ)) = _
      rw [add_comm (Int.negSucc a) (b : ℤ), cancel_left b a]
      apply Iso.ext; dsimp only [doubleBraidZ, Iso.trans_hom, Iso.symm_hom]
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, doubleBraidNat_comm]
    | negSucc b =>
      have hsub : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
      rw [hsub]; apply Iso.ext; dsimp only [doubleBraidZ, Iso.symm_hom, Iso.trans_hom]
      refine inv_eq _ _ ?_
      have hd := congrArg Iso.hom (doubleBraidNat_add X Y (b + 1) (a + 1))
      rw [show b + 1 + (a + 1) = a + b + 1 + 1 by omega] at hd
      dsimp only [Iso.trans_hom] at hd
      rw [hd, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

theorem doubleBraidZ_hom_add (X Y : V) (m n : ℤ) :
    (doubleBraidZ X Y (m + n)).hom =
      (doubleBraidZ X Y m).hom ≫ (doubleBraidZ X Y n).hom :=
  congrArg Iso.hom (doubleBraidZ_add X Y m n)

private lemma doubleBraidZ_hom_natural (m : ℤ) {X X' Y Y' : V} (f : X ⟶ X') (g : Y ⟶ Y') :
    (doubleBraidZ X Y m).hom ≫ (f ⊗ₘ g) = (f ⊗ₘ g) ≫ (doubleBraidZ X' Y' m).hom := by
  have h1 : (β_ X Y).hom ≫ (β_ Y X).hom ≫ (f ⊗ₘ g) =
      (f ⊗ₘ g) ≫ (β_ X' Y').hom ≫ (β_ Y' X').hom := by
    rw [← braiding_naturality g f, ← braiding_naturality_assoc f g]
  have hnat : ∀ n : ℕ, (doubleBraidNat X Y n).hom ≫ (f ⊗ₘ g) =
      (f ⊗ₘ g) ≫ (doubleBraidNat X' Y' n).hom := by
    intro n; induction n with
    | zero => simp [doubleBraidNat]
    | succ n ih =>
      dsimp only [doubleBraidNat, Iso.trans_hom]
      simp only [Category.assoc]
      rw [ih, ← Category.assoc (β_ Y X).hom, ← Category.assoc (β_ X Y).hom, h1, Category.assoc,
        Category.assoc]
  cases m with
  | ofNat n => exact hnat n
  | negSucc n =>
    dsimp only [doubleBraidZ, Iso.symm_hom]
    rw [Iso.inv_comp_eq, ← Category.assoc, hnat (n + 1), Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

private lemma braiding_comp_doubleBraidZ (m : ℤ) (X Y : V) :
    (β_ X Y).hom ≫ (doubleBraidZ Y X m).hom = (doubleBraidZ X Y m).hom ≫ (β_ X Y).hom := by
  have hnat : ∀ n : ℕ, (β_ X Y).hom ≫ (doubleBraidNat Y X n).hom =
      (doubleBraidNat X Y n).hom ≫ (β_ X Y).hom := by
    intro n; induction n with
    | zero => simp [doubleBraidNat]
    | succ n ih =>
      dsimp only [doubleBraidNat, Iso.trans_hom]
      simp only [Category.assoc, ← ih]
  cases m with
  | ofNat n => exact hnat n
  | negSucc n =>
    dsimp only [doubleBraidZ, Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, hnat (n + 1), ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]

/-- The `k`-th alternating braiding isomorphism `X ⊗ Y ≅ swapObj k X Y`. -/
noncomputable def braidPowIso (k : ℤ) (X Y : V) : X ⊗ Y ≅ swapObj k X Y :=
  if hk : k % 2 = 0 then
    doubleBraidZ X Y (k / 2) ≪≫ eqToIso (swapObj_even (Int.even_iff.mpr hk) X Y).symm
  else
    have hko : Odd k := Int.not_even_iff_odd.mp (fun he ↦ hk (Int.even_iff.mp he))
    doubleBraidZ X Y (k / 2) ≪≫ β_ X Y ≪≫ eqToIso (swapObj_odd hko X Y).symm

/-- The `k`-th alternating braiding power `braidPow k X Y : X ⊗ Y ⟶ swapObj k X Y`. -/
noncomputable def braidPow (k : ℤ) (X Y : V) : X ⊗ Y ⟶ swapObj k X Y :=
  (braidPowIso k X Y).hom

theorem braidPow_eq_even {k : ℤ} (hk : Even k) (X Y : V) :
    braidPow k X Y = (doubleBraidZ X Y (k / 2)).hom ≫ eqToHom (swapObj_even hk X Y).symm := by
  have he : k % 2 = 0 := Int.even_iff.mp hk
  dsimp only [braidPow, braidPowIso]; split_ifs; rfl

theorem braidPow_eq_odd {k : ℤ} (hk : Odd k) (X Y : V) :
    braidPow k X Y = (doubleBraidZ X Y (k / 2)).hom ≫ (β_ X Y).hom ≫
      eqToHom (swapObj_odd hk X Y).symm := by
  have hne : k % 2 ≠ 0 := by rw [Int.odd_iff.mp hk]; decide
  dsimp only [braidPow, braidPowIso]; split_ifs with h
  · exact absurd h hne
  · rfl

/-- The double-braiding `(k / 2)` automorphism `X ⊗ Y ⟶ X ⊗ Y` agrees with `braidPow k` on even
`k`, and its composition with `β_ X Y` agrees with `braidPow k` on odd `k`. -/
theorem braidPow_even_eq_cast {k : ℤ} (hk : Even k) (X Y : V) :
    braidPow k X Y ≫ eqToHom (swapObj_even hk X Y) = (doubleBraidZ X Y (k / 2)).hom := by
  rw [braidPow_eq_even hk, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma braidPow_congr {a b : ℤ} (hab : a = b) (X Y : V) :
    braidPow a X Y = braidPow b X Y ≫ eqToHom (congrArg (fun k ↦ swapObj k X Y) hab.symm) := by
  subst hab
  rw [Subsingleton.elim (congrArg (fun k ↦ swapObj k X Y) rfl.symm) rfl, eqToHom_refl,
    Category.comp_id]

@[simp]
theorem braidPow_zero (X Y : V) : braidPow (0 : ℤ) X Y = 𝟙 (X ⊗ Y) := by
  have h0 : Even (0 : ℤ) := ⟨0, rfl⟩
  rw [braidPow_eq_even h0, Int.zero_ediv, doubleBraidZ_zero, Iso.refl_hom, Category.id_comp,
    Subsingleton.elim (swapObj_even h0 X Y).symm rfl]
  rfl

@[simp]
theorem braidPow_one (X Y : V) : braidPow (1 : ℤ) X Y = (β_ X Y).hom := by
  have h1 : Odd (1 : ℤ) := ⟨0, rfl⟩
  rw [braidPow_eq_odd h1, show (1 : ℤ) / 2 = 0 by decide, doubleBraidZ_zero, Iso.refl_hom,
    Category.id_comp, Subsingleton.elim (swapObj_odd h1 X Y).symm (rfl : Y ⊗ X = swapObj 1 X Y)]
  change (β_ X Y).hom ≫ 𝟙 (Y ⊗ X) = (β_ X Y).hom
  exact Category.comp_id _

@[simp]
theorem braidPow_neg_one (X Y : V) : braidPow (-1 : ℤ) X Y = (β_ Y X).inv := by
  have hm1 : Odd (-1 : ℤ) := ⟨-1, rfl⟩
  rw [braidPow_eq_odd hm1, show (-1 : ℤ) / 2 = -1 by decide, doubleBraidZ_neg_one]
  dsimp only [Iso.symm_hom, Iso.trans_inv]
  rw [Category.assoc, Iso.inv_hom_id_assoc,
    Subsingleton.elim (swapObj_odd hm1 X Y).symm (rfl : Y ⊗ X = swapObj (-1) X Y)]
  change (β_ Y X).inv ≫ 𝟙 (Y ⊗ X) = (β_ Y X).inv
  exact Category.comp_id _

theorem braidPow_natural (k : ℤ) {X X' Y Y' : V} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ braidPow k X' Y' = braidPow k X Y ≫ swapHom k f g := by
  by_cases hk : Even k
  · rw [braidPow_eq_even hk, braidPow_eq_even hk, swapHom_even hk]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, ← doubleBraidZ_hom_natural, Category.assoc]
  · have hko : Odd k := Int.not_even_iff_odd.mp hk
    rw [braidPow_eq_odd hko, braidPow_eq_odd hko, swapHom_odd hko]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc _ (doubleBraidZ _ _ _).hom, ← doubleBraidZ_hom_natural, Category.assoc,
      braiding_naturality_assoc]

theorem braidPow_natural_even {k : ℤ} (hk : Even k) {X X' Y Y' : V}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ braidPow k X' Y' ≫ eqToHom (swapObj_even hk X' Y') =
      (braidPow k X Y ≫ eqToHom (swapObj_even hk X Y)) ≫ (f ⊗ₘ g) := by
  rw [← Category.assoc, braidPow_natural, swapHom_even hk]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem braidPow_natural_odd {k : ℤ} (hk : Odd k) {X X' Y Y' : V}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ braidPow k X' Y' ≫ eqToHom (swapObj_odd hk X' Y') =
      (braidPow k X Y ≫ eqToHom (swapObj_odd hk X Y)) ≫ (g ⊗ₘ f) := by
  rw [← Category.assoc, braidPow_natural, swapHom_odd hk]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem braidPow_add_even {m : ℤ} (hm : Even m) (k : ℤ) (X Y : V) :
    braidPow m X Y ≫ eqToHom (swapObj_even hm X Y) ≫ braidPow k X Y =
      braidPow (m + k) X Y ≫ eqToHom (swapObj_add_even hm k X Y) := by
  rcases hm with ⟨r, rfl⟩
  have hm' : Even (r + r) := ⟨r, rfl⟩
  have hdiv : (r + r + k) / 2 = r + k / 2 := by omega
  have hdiv0 : (r + r) / 2 = r := by omega
  by_cases hk : Even k
  · have hmk : Even (r + r + k) := hm'.add hk
    rw [braidPow_eq_even hm', braidPow_eq_even hk, braidPow_eq_even hmk]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
    rw [← Category.assoc, hdiv0, hdiv, doubleBraidZ_hom_add, Category.assoc]
  · have hko : Odd k := Int.not_even_iff_odd.mp hk
    have hmko : Odd (r + r + k) := by
      rcases hko with ⟨b, rfl⟩; exact ⟨r + b, by omega⟩
    rw [braidPow_eq_even hm', braidPow_eq_odd hko, braidPow_eq_odd hmko]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
    rw [← Category.assoc _ _ ((β_ X Y).hom ≫ _), hdiv0, hdiv, doubleBraidZ_hom_add]

theorem braidPow_add_odd {k l : ℤ} (hk : Odd k) (hl : Odd l) (X Y : V) :
    braidPow k X Y ≫ eqToHom (swapObj_odd hk X Y) ≫ braidPow l Y X ≫
      eqToHom (swapObj_odd hl Y X) =
      braidPow (k + l) X Y ≫ eqToHom (swapObj_even (hk.add_odd hl) X Y) := by
  have hdiv : (k + l) / 2 = k / 2 + l / 2 + 1 := by
    rcases hk with ⟨a, rfl⟩; rcases hl with ⟨b, rfl⟩; omega
  rw [braidPow_eq_odd hk, braidPow_eq_odd hl, braidPow_eq_even (hk.add_odd hl)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans,
    Category.comp_id]
  slice_lhs 2 3 => rw [braiding_comp_doubleBraidZ]
  simp only [Category.assoc]
  rw [← Category.assoc (doubleBraidZ X Y (k / 2)).hom, ← doubleBraidZ_hom_add]
  have hdb : (β_ X Y).hom ≫ (β_ Y X).hom = (doubleBraidZ X Y 1).hom := by
    rw [doubleBraidZ_one]; rfl
  rw [hdb, ← doubleBraidZ_hom_add, hdiv]

theorem braidPow_inv_cancel_even {k : ℤ} (hk : Even k) (X Y : V) :
    braidPow k X Y ≫ eqToHom (swapObj_even hk X Y) ≫ braidPow (-k) X Y ≫
      eqToHom (swapObj_even hk.neg X Y) = 𝟙 (X ⊗ Y) := by
  have h0 : Even (0 : ℤ) := ⟨0, rfl⟩
  have hb0 : braidPow (0 : ℤ) X Y = eqToHom (swapObj_even h0 X Y).symm := by
    rw [braidPow_zero, Subsingleton.elim (swapObj_even h0 X Y).symm (rfl : X ⊗ Y = swapObj 0 X Y)]
    rfl
  rw [← Category.assoc (eqToHom _) (braidPow (-k) X Y) (eqToHom _),
    ← Category.assoc (braidPow k X Y) _ (eqToHom _), braidPow_add_even hk (-k) X Y,
    Category.assoc, braidPow_congr (add_neg_cancel k), hb0]
  simp only [eqToHom_trans, eqToHom_refl]

theorem braidPow_inv_cancel_odd {k : ℤ} (hk : Odd k) (X Y : V) :
    braidPow k X Y ≫ eqToHom (swapObj_odd hk X Y) ≫ braidPow (-k) Y X ≫
      eqToHom (swapObj_odd hk.neg Y X) = 𝟙 (X ⊗ Y) := by
  have h0 : Even (0 : ℤ) := ⟨0, rfl⟩
  have hb0 : braidPow (0 : ℤ) X Y = eqToHom (swapObj_even h0 X Y).symm := by
    rw [braidPow_zero, Subsingleton.elim (swapObj_even h0 X Y).symm (rfl : X ⊗ Y = swapObj 0 X Y)]
    rfl
  rw [braidPow_add_odd hk hk.neg X Y, braidPow_congr (add_neg_cancel k), hb0]
  simp only [eqToHom_trans, eqToHom_refl]

theorem braidPow_inv_cancel (k : ℤ) (X Y : V) :
    (if hk : k % 2 = 0 then
      braidPow k X Y ≫ eqToHom (swapObj_even (Int.even_iff.mpr hk) X Y) ≫ braidPow (-k) X Y ≫
        eqToHom (swapObj_even (Int.even_iff.mpr hk).neg X Y)
    else
      have hko : Odd k := Int.not_even_iff_odd.mp (fun he ↦ hk (Int.even_iff.mp he))
      braidPow k X Y ≫ eqToHom (swapObj_odd hko X Y) ≫ braidPow (-k) Y X ≫
        eqToHom (swapObj_odd hko.neg Y X)) = 𝟙 (X ⊗ Y) := by
  split_ifs with hk
  · exact braidPow_inv_cancel_even (Int.even_iff.mpr hk) X Y
  · exact braidPow_inv_cancel_odd (Int.not_even_iff_odd.mp (fun he ↦ hk (Int.even_iff.mp he))) X Y

private lemma doubleBraidNat_tensorUnit_left (n : ℕ) (X : V) :
    (doubleBraidNat (𝟙_ V) X n).hom = 𝟙 (𝟙_ V ⊗ X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [doubleBraidNat, Iso.trans_hom]
    rw [ih, Category.comp_id, braiding_tensorUnit_left, braiding_tensorUnit_right]
    simp

private lemma doubleBraidNat_tensorUnit_right (n : ℕ) (X : V) :
    (doubleBraidNat X (𝟙_ V) n).hom = 𝟙 (X ⊗ 𝟙_ V) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [doubleBraidNat, Iso.trans_hom]
    rw [ih, Category.comp_id, braiding_tensorUnit_right, braiding_tensorUnit_left]
    simp

private lemma doubleBraidZ_tensorUnit_left (m : ℤ) (X : V) :
    (doubleBraidZ (𝟙_ V) X m).hom = 𝟙 (𝟙_ V ⊗ X) := by
  cases m with
  | ofNat n => exact doubleBraidNat_tensorUnit_left n X
  | negSucc n =>
    dsimp only [doubleBraidZ, Iso.symm_hom]
    rw [← cancel_epi (doubleBraidNat (𝟙_ V) X (n + 1)).hom, Iso.hom_inv_id,
      doubleBraidNat_tensorUnit_left, Category.comp_id]

private lemma doubleBraidZ_tensorUnit_right (m : ℤ) (X : V) :
    (doubleBraidZ X (𝟙_ V) m).hom = 𝟙 (X ⊗ 𝟙_ V) := by
  cases m with
  | ofNat n => exact doubleBraidNat_tensorUnit_right n X
  | negSucc n =>
    dsimp only [doubleBraidZ, Iso.symm_hom]
    rw [← cancel_epi (doubleBraidNat X (𝟙_ V) (n + 1)).hom, Iso.hom_inv_id,
      doubleBraidNat_tensorUnit_right, Category.comp_id]

theorem braidPow_tensorUnit_left_even {k : ℤ} (hk : Even k) (X : V) :
    braidPow k (𝟙_ V) X ≫ eqToHom (swapObj_even hk (𝟙_ V) X) = 𝟙 (𝟙_ V ⊗ X) := by
  rw [braidPow_eq_even hk, doubleBraidZ_tensorUnit_left, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

theorem braidPow_tensorUnit_right_even {k : ℤ} (hk : Even k) (X : V) :
    braidPow k X (𝟙_ V) ≫ eqToHom (swapObj_even hk X (𝟙_ V)) = 𝟙 (X ⊗ 𝟙_ V) := by
  rw [braidPow_eq_even hk, doubleBraidZ_tensorUnit_right, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

theorem braidPow_tensorUnit_left_odd {k : ℤ} (hk : Odd k) (X : V) :
    braidPow k (𝟙_ V) X ≫ eqToHom (swapObj_odd hk (𝟙_ V) X) = (λ_ X).hom ≫ (ρ_ X).inv := by
  rw [braidPow_eq_odd hk, doubleBraidZ_tensorUnit_left, Category.id_comp, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id, braiding_tensorUnit_left]

theorem braidPow_tensorUnit_right_odd {k : ℤ} (hk : Odd k) (X : V) :
    braidPow k X (𝟙_ V) ≫ eqToHom (swapObj_odd hk X (𝟙_ V)) = (ρ_ X).hom ≫ (λ_ X).inv := by
  rw [braidPow_eq_odd hk, doubleBraidZ_tensorUnit_right, Category.id_comp, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id, braiding_tensorUnit_right]

private lemma braiding_assoc_one (X Y Z : V) :
    ((β_ X Y).hom ▷ Z) ≫ (β_ (Y ⊗ X) Z).hom =
      (α_ X Y Z).hom ≫ (X ◁ (β_ Y Z).hom) ≫ (β_ X (Z ⊗ Y)).hom ≫ (α_ Z Y X).hom := by
  have hrev : (β_ (Y ⊗ X) Z).hom =
      (α_ Y X Z).hom ≫ (Y ◁ (β_ X Z).hom) ≫ (α_ Y Z X).inv ≫
        ((β_ Y Z).hom ▷ X) ≫ (α_ Z Y X).hom := by
    have h := hexagon_reverse Y X Z
    rw [← cancel_epi (α_ Y X Z).inv, ← cancel_mono (α_ Z Y X).inv]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h
  have hfwd : (β_ X (Z ⊗ Y)).hom ≫ (α_ Z Y X).hom =
      (α_ X Z Y).inv ≫ ((β_ X Z).hom ▷ Y) ≫ (α_ Z X Y).hom ≫ (Z ◁ (β_ X Y).hom) := by
    have h := hexagon_forward X Z Y
    rw [← cancel_epi (α_ X Z Y).hom]
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h
  rw [hrev, hfwd]
  have hyb := congrArg ((α_ X Y Z).hom ≫ ·) (yang_baxter X Y Z)
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hyb

private lemma doubleBraidZ_one_assoc (X Y Z : V) :
    ((doubleBraidZ X Y 1).hom ▷ Z) ≫ (doubleBraidZ (X ⊗ Y) Z 1).hom =
      (α_ X Y Z).hom ≫ (X ◁ (doubleBraidZ Y Z 1).hom) ≫
        (doubleBraidZ X (Y ⊗ Z) 1).hom ≫ (α_ X Y Z).inv := by
  rw [doubleBraidZ_one, doubleBraidZ_one, doubleBraidZ_one, doubleBraidZ_one]
  dsimp only [Iso.trans_hom]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hnat : ((β_ Y X).hom ▷ Z) ≫ (β_ (X ⊗ Y) Z).hom =
      (β_ (Y ⊗ X) Z).hom ≫ (Z ◁ (β_ Y X).hom) := by
    simpa [tensorHom_id, id_tensorHom] using
      (braiding_naturality (β_ Y X).hom (𝟙 Z))
  slice_lhs 2 3 => rw [hnat]
  slice_lhs 1 2 => rw [braiding_assoc_one X Y Z]
  have hba : (α_ Z Y X).hom ≫ (Z ◁ (β_ Y X).hom) ≫ (β_ Z (X ⊗ Y)).hom =
      ((β_ Z Y).hom ▷ X) ≫ (β_ (Y ⊗ Z) X).hom ≫ (α_ X Y Z).inv := by
    have h := braiding_assoc_one Z Y X
    rw [← Category.assoc ((β_ Z Y).hom ▷ X), h, Category.assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc]
  slice_lhs 4 6 => rw [hba]
  have hnat2 : (β_ X (Z ⊗ Y)).hom ≫ ((β_ Z Y).hom ▷ X) =
      (X ◁ (β_ Z Y).hom) ≫ (β_ X (Y ⊗ Z)).hom := by
    simpa [tensorHom_id, id_tensorHom] using (braiding_naturality (𝟙 X) (β_ Z Y).hom).symm
  slice_lhs 3 4 => rw [hnat2]
  simp only [Category.assoc]

private lemma doubleBraidZ_assoc_iso (m : ℤ) (X Y Z : V) :
    (whiskerRightIso (doubleBraidZ X Y m) Z ≪≫ doubleBraidZ (X ⊗ Y) Z m) =
      (α_ X Y Z ≪≫ whiskerLeftIso X (doubleBraidZ Y Z m) ≪≫
        doubleBraidZ X (Y ⊗ Z) m ≪≫ (α_ X Y Z).symm) := by
  let L : ℤ → ((X ⊗ Y) ⊗ Z ≅ (X ⊗ Y) ⊗ Z) :=
    fun r ↦ whiskerRightIso (doubleBraidZ X Y r) Z ≪≫ doubleBraidZ (X ⊗ Y) Z r
  let R : ℤ → ((X ⊗ Y) ⊗ Z ≅ (X ⊗ Y) ⊗ Z) :=
    fun r ↦ α_ X Y Z ≪≫ whiskerLeftIso X (doubleBraidZ Y Z r) ≪≫
      doubleBraidZ X (Y ⊗ Z) r ≪≫ (α_ X Y Z).symm
  have hL0 : L 0 = Iso.refl _ := by
    apply Iso.ext; dsimp only [L, Iso.trans_hom, whiskerRightIso_hom]
    rw [doubleBraidZ_zero, doubleBraidZ_zero]; simp
  have hR0 : R 0 = Iso.refl _ := by
    apply Iso.ext; dsimp only [R, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [doubleBraidZ_zero, doubleBraidZ_zero]; simp
  have hL_add : ∀ a b : ℤ, L (a + b) = L a ≪≫ L b := by
    intro a b; apply Iso.ext; dsimp only [L, Iso.trans_hom]
    simp only [whiskerRightIso_hom]
    rw [doubleBraidZ_hom_add (X ⊗ Y) Z a b, doubleBraidZ_hom_add X Y a b,
      comp_whiskerRight, Category.assoc]
    have hc : ((doubleBraidZ X Y b).hom ▷ Z) ≫ (doubleBraidZ (X ⊗ Y) Z a).hom =
        (doubleBraidZ (X ⊗ Y) Z a).hom ≫ ((doubleBraidZ X Y b).hom ▷ Z) := by
      simpa [tensorHom_id] using (doubleBraidZ_hom_natural a (doubleBraidZ X Y b).hom (𝟙 Z)).symm
    slice_lhs 2 3 => rw [hc]
    simp only [Category.assoc]
  have hR_add : ∀ a b : ℤ, R (a + b) = R a ≪≫ R b := by
    intro a b; apply Iso.ext; dsimp only [R, Iso.trans_hom, Iso.symm_hom]
    simp only [whiskerLeftIso_hom]
    rw [doubleBraidZ_hom_add X (Y ⊗ Z) a b, doubleBraidZ_hom_add Y Z a b]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hc : (X ◁ (doubleBraidZ Y Z b).hom) ≫ (doubleBraidZ X (Y ⊗ Z) a).hom =
        (doubleBraidZ X (Y ⊗ Z) a).hom ≫ (X ◁ (doubleBraidZ Y Z b).hom) := by
      simpa [id_tensorHom] using (doubleBraidZ_hom_natural a (𝟙 X) (doubleBraidZ Y Z b).hom).symm
    slice_lhs 3 4 => rw [hc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hL1 : L 1 = R 1 := Iso.ext (doubleBraidZ_one_assoc X Y Z)
  have hnat : ∀ n : ℕ, L n = R n := by
    intro n; induction n with
    | zero => exact hL0.trans hR0.symm
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, hL_add, hR_add, ih, hL1]
  have hneg : ∀ a : ℤ, L a = R a → L (-a) = R (-a) := by
    intro a ha
    have hLa : L (-a) ≪≫ L a = Iso.refl _ := by rw [← hL_add, neg_add_cancel, hL0]
    have hRa : R (-a) ≪≫ R a = Iso.refl _ := by rw [← hR_add, neg_add_cancel, hR0]
    apply Iso.ext
    calc (L (-a)).hom = (L (-a)).hom ≫ (L a).hom ≫ (L a).inv := by simp
      _ = ((L (-a) ≪≫ L a).hom) ≫ (L a).inv := by simp only [Iso.trans_hom, Category.assoc]
      _ = (L a).inv := by rw [hLa]; simp
      _ = (R a).inv := by rw [ha]
      _ = ((R (-a) ≪≫ R a).hom) ≫ (R a).inv := by rw [hRa]; simp
      _ = (R (-a)).hom := by simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
  cases m with
  | ofNat n => exact hnat n
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega]
    exact hneg _ (hnat (n + 1))

private lemma doubleBraidZ_hom_assoc (m : ℤ) (X Y Z : V) :
    ((doubleBraidZ X Y m).hom ▷ Z) ≫ (doubleBraidZ (X ⊗ Y) Z m).hom =
      (α_ X Y Z).hom ≫ (X ◁ (doubleBraidZ Y Z m).hom) ≫
        (doubleBraidZ X (Y ⊗ Z) m).hom ≫ (α_ X Y Z).inv :=
  congrArg Iso.hom (doubleBraidZ_assoc_iso m X Y Z)

theorem braidPow_assoc_even {k : ℤ} (hk : Even k) (X Y Z : V) :
    ((braidPow k X Y ≫ eqToHom (swapObj_even hk X Y)) ▷ Z) ≫
        braidPow k (X ⊗ Y) Z ≫ eqToHom (swapObj_even hk (X ⊗ Y) Z) =
      (α_ X Y Z).hom ≫
        (X ◁ (braidPow k Y Z ≫ eqToHom (swapObj_even hk Y Z))) ≫
        braidPow k X (Y ⊗ Z) ≫ eqToHom (swapObj_even hk X (Y ⊗ Z)) ≫ (α_ X Y Z).inv := by
  rw [braidPow_eq_even hk, braidPow_eq_even hk, braidPow_eq_even hk, braidPow_eq_even hk]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  simpa only [Category.assoc] using doubleBraidZ_hom_assoc (k / 2) X Y Z

theorem braidPow_assoc_odd {k : ℤ} (hk : Odd k) (X Y Z : V) :
    ((braidPow k X Y ≫ eqToHom (swapObj_odd hk X Y)) ▷ Z) ≫
        braidPow k (Y ⊗ X) Z ≫ eqToHom (swapObj_odd hk (Y ⊗ X) Z) =
      (α_ X Y Z).hom ≫
        (X ◁ (braidPow k Y Z ≫ eqToHom (swapObj_odd hk Y Z))) ≫
        braidPow k X (Z ⊗ Y) ≫ eqToHom (swapObj_odd hk X (Z ⊗ Y)) ≫ (α_ Z Y X).hom := by
  rw [braidPow_eq_odd hk, braidPow_eq_odd hk, braidPow_eq_odd hk, braidPow_eq_odd hk]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  have hnatL : ((β_ X Y).hom ▷ Z) ≫ (doubleBraidZ (Y ⊗ X) Z (k / 2)).hom =
      (doubleBraidZ (X ⊗ Y) Z (k / 2)).hom ≫ ((β_ X Y).hom ▷ Z) := by
    simpa [tensorHom_id] using (doubleBraidZ_hom_natural (k / 2) (β_ X Y).hom (𝟙 Z)).symm
  have hnatR : (X ◁ (β_ Y Z).hom) ≫ (doubleBraidZ X (Z ⊗ Y) (k / 2)).hom =
      (doubleBraidZ X (Y ⊗ Z) (k / 2)).hom ≫ (X ◁ (β_ Y Z).hom) := by
    simpa [id_tensorHom] using (doubleBraidZ_hom_natural (k / 2) (𝟙 X) (β_ Y Z).hom).symm
  slice_lhs 2 3 => rw [hnatL]
  slice_rhs 3 4 => rw [hnatR]
  slice_lhs 1 2 => rw [doubleBraidZ_hom_assoc (k / 2) X Y Z]
  simp only [Category.assoc]
  rw [braiding_assoc_one]
  simp only [Iso.inv_hom_id_assoc]

end BraidingPowers

end Papers.arxiv_1701_00567
