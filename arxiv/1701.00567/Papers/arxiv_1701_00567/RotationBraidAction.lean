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

public import Papers.arxiv_1701_00567.BraidingPowers
public import Papers.arxiv_1701_00567.EquationsInBraids

import Mathlib.Tactic.FinCases

/-!
# Braid-Group Action for Integer Rotations ($\mathcal{C}^{\mathrm{rot}}$)

Defines the 4-strand braid words `rotDelta2`, `rotLHS k l`, and `rotRHS k l` governing the braided
interchange relation of `Rotate V k l C` (Rotation, `enriched.tex:966-1056`), proves the
diagonal braid identity `rotLHS_diag_eq_rotRHS_diag`, and evaluates `braidAct4` / `braidInputHom` on
both words across all parities of `k` and `l`.

## Main declarations

- `Papers.arxiv_1701_00567.rotDelta2`, `Papers.arxiv_1701_00567.rotLHS`,
  `Papers.arxiv_1701_00567.rotRHS`: the 4-strand braid words `Δ₂`, `σ₀^l σ₂^l Δ₂^k`, and
  `σ₁ σ₀^k σ₂^k Δ₂^l σ₁⁻¹`.
- `Papers.arxiv_1701_00567.rotLHS_diag_eq_rotRHS_diag`: algebraic proof that
  `rotLHS k k = rotRHS k k` in `BraidGroup 4` for all `k : ℤ`.
- `Papers.arxiv_1701_00567.permHom_rotLHS_eq_rotRHS`: equality of underlying permutations in
  `Equiv.Perm (Fin 4)` for all `k, l : ℤ`.
- `Papers.arxiv_1701_00567.braidInputHom_rotLHS_eval` and
  `Papers.arxiv_1701_00567.braidInputHom_rotRHS_comp_tensorμ`: parity-resolved evaluations of
  `braidInputHom` for `rotLHS` and `rotRHS`.

## Source correspondence

- `enriched.tex`, Section 2.4 (Rotation, lines 966–1040,
  `arXiv:1701.00567v1`).
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
open TauCeti (BraidGroup)

namespace Papers.arxiv_1701_00567

universe w v

section BraidWords

/-- Two-strand cabling of the braiding in `BraidGroup 4`: `σ₁ σ₀ σ₂ σ₁`. -/
def rotDelta2 : BraidGroup 4 :=
  BraidGroup.sigma 1 * BraidGroup.sigma 0 * BraidGroup.sigma 2 * BraidGroup.sigma 1

/-- Left-hand 4-strand braid word `σ₀^l σ₂^l Δ₂^k` for the `(k, l)`-rotation interchange. -/
def rotLHS (k l : ℤ) : BraidGroup 4 :=
  BraidGroup.sigma 0 ^ l * BraidGroup.sigma 2 ^ l * rotDelta2 ^ k

/-- Right-hand 4-strand braid word `σ₁ σ₀^k σ₂^k Δ₂^l σ₁⁻¹` for the `(k, l)`-rotation
interchange. -/
def rotRHS (k l : ℤ) : BraidGroup 4 :=
  BraidGroup.sigma 1 * BraidGroup.sigma 0 ^ k * BraidGroup.sigma 2 ^ k * rotDelta2 ^ l *
    (BraidGroup.sigma 1)⁻¹

theorem rotDelta2_def :
    rotDelta2 = BraidGroup.sigma 1 * BraidGroup.sigma 0 * BraidGroup.sigma 2 *
      BraidGroup.sigma 1 := by rfl

theorem rotLHS_def (k l : ℤ) :
    rotLHS k l = BraidGroup.sigma 0 ^ l * BraidGroup.sigma 2 ^ l * rotDelta2 ^ k := by rfl

theorem rotRHS_def (k l : ℤ) :
    rotRHS k l = BraidGroup.sigma 1 * BraidGroup.sigma 0 ^ k * BraidGroup.sigma 2 ^ k *
      rotDelta2 ^ l * (BraidGroup.sigma 1)⁻¹ := by rfl

private lemma s0_comm_s2 :
    BraidGroup.sigma (n := 4) 0 * BraidGroup.sigma (n := 4) 2 =
      BraidGroup.sigma (n := 4) 2 * BraidGroup.sigma (n := 4) 0 :=
  BraidGroup.sigma_mul_sigma_comm (by decide)

private lemma s01_braid :
    BraidGroup.sigma (n := 4) 0 * BraidGroup.sigma 1 * BraidGroup.sigma 0 =
      BraidGroup.sigma (n := 4) 1 * BraidGroup.sigma 0 * BraidGroup.sigma 1 :=
  BraidGroup.sigma_braid (by decide)

private lemma s12_braid :
    BraidGroup.sigma (n := 4) 1 * BraidGroup.sigma 2 * BraidGroup.sigma 1 =
      BraidGroup.sigma (n := 4) 2 * BraidGroup.sigma 1 * BraidGroup.sigma 2 :=
  BraidGroup.sigma_braid (by decide)

theorem s0_s2_comm_rotDelta2 :
    (BraidGroup.sigma (n := 4) 0 * BraidGroup.sigma 2) * rotDelta2 =
      rotDelta2 * (BraidGroup.sigma 0 * BraidGroup.sigma 2) := by
  let s0 : BraidGroup 4 := BraidGroup.sigma 0
  let s1 : BraidGroup 4 := BraidGroup.sigma 1
  let s2 : BraidGroup 4 := BraidGroup.sigma 2
  have h02 : s0 * s2 = s2 * s0 := s0_comm_s2
  have h010 : s0 * s1 * s0 = s1 * s0 * s1 := s01_braid
  have h121 : s1 * s2 * s1 = s2 * s1 * s2 := s12_braid
  symm
  calc rotDelta2 * (s0 * s2)
      = s1 * s0 * s2 * s1 * s0 * s2 := by simp [rotDelta2, s0, s1, s2, mul_assoc]
    _ = s1 * (s2 * s0) * s1 * s0 * s2 := by rw [mul_assoc s1 s0 s2, h02]
    _ = s1 * s2 * (s0 * s1 * s0) * s2 := by simp [mul_assoc]
    _ = (s1 * s2 * s1) * s0 * s1 * s2 := by rw [h010]; simp [mul_assoc]
    _ = s2 * s1 * (s2 * s0) * s1 * s2 := by rw [h121]; simp [mul_assoc]
    _ = s2 * s1 * s0 * (s2 * s1 * s2) := by rw [← h02]; simp [mul_assoc]
    _ = s2 * s1 * s0 * (s1 * s2 * s1) := by rw [← h121]
    _ = s2 * (s1 * s0 * s1) * s2 * s1 := by simp [mul_assoc]
    _ = (s2 * s0) * s1 * s0 * s2 * s1 := by rw [← h010]; simp [mul_assoc]
    _ = (s0 * s2) * rotDelta2 := by rw [← h02]; simp [rotDelta2, s0, s1, s2, mul_assoc]

theorem s1_comm_rotWord :
    BraidGroup.sigma (n := 4) 1 * (BraidGroup.sigma 0 * BraidGroup.sigma 2 * rotDelta2) =
      (BraidGroup.sigma 0 * BraidGroup.sigma 2 * rotDelta2) * BraidGroup.sigma 1 := by
  let s0 : BraidGroup 4 := BraidGroup.sigma 0
  let s1 : BraidGroup 4 := BraidGroup.sigma 1
  let s2 : BraidGroup 4 := BraidGroup.sigma 2
  calc s1 * (s0 * s2 * rotDelta2)
      = (s1 * s0 * s2 * s1) * (s0 * s2) * s1 := by
          simp [rotDelta2, s0, s1, s2, mul_assoc]
    _ = rotDelta2 * (s0 * s2) * s1 := by rfl
    _ = (s0 * s2) * rotDelta2 * s1 := by rw [s0_s2_comm_rotDelta2]
    _ = (s0 * s2 * rotDelta2) * s1 := by rw [mul_assoc]

theorem rotLHS_diag_eq_rotRHS_diag (k : ℤ) : rotLHS k k = rotRHS k k := by
  let s0 : BraidGroup 4 := BraidGroup.sigma 0
  let s1 : BraidGroup 4 := BraidGroup.sigma 1
  let s2 : BraidGroup 4 := BraidGroup.sigma 2
  have hc02 : Commute s0 s2 := s0_comm_s2
  have hc02d : Commute (s0 * s2) rotDelta2 := s0_s2_comm_rotDelta2
  have hcw : Commute s1 (s0 * s2 * rotDelta2) := s1_comm_rotWord
  have hw : s0 ^ k * s2 ^ k * rotDelta2 ^ k = (s0 * s2 * rotDelta2) ^ k := by
    rw [hc02d.mul_zpow, hc02.mul_zpow]
  have h1w : s1 * (s0 * s2 * rotDelta2) ^ k = (s0 * s2 * rotDelta2) ^ k * s1 :=
    (hcw.zpow_right k).eq
  dsimp only [rotLHS, rotRHS]
  change s0 ^ k * s2 ^ k * rotDelta2 ^ k = s1 * s0 ^ k * s2 ^ k * rotDelta2 ^ k * s1⁻¹
  rw [show s1 * s0 ^ k * s2 ^ k * rotDelta2 ^ k * s1⁻¹ =
      (s1 * (s0 ^ k * s2 ^ k * rotDelta2 ^ k)) * s1⁻¹ by simp only [mul_assoc],
    hw, h1w, mul_assoc _ s1 s1⁻¹, mul_inv_cancel, mul_one]

theorem rotRHS_mul_s1 (k l : ℤ) :
    rotRHS k l * BraidGroup.sigma 1 =
      BraidGroup.sigma 1 * (BraidGroup.sigma 0 ^ k * BraidGroup.sigma 2 ^ k) * rotDelta2 ^ l := by
  dsimp only [rotRHS]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

theorem trans0_eval (i : Fin 4) :
    BraidGroup.transposition (n := 4) 0 i = ![1, 0, 2, 3] i :=
  Fin.ext (by fin_cases i <;> simp [BraidGroup.val_transposition_apply])

theorem trans1_eval (i : Fin 4) :
    BraidGroup.transposition (n := 4) 1 i = ![0, 2, 1, 3] i :=
  Fin.ext (by fin_cases i <;> simp [BraidGroup.val_transposition_apply])

theorem trans2_eval (i : Fin 4) :
    BraidGroup.transposition (n := 4) 2 i = ![0, 1, 3, 2] i :=
  Fin.ext (by fin_cases i <;> simp [BraidGroup.val_transposition_apply])

/-- Permutation in `Equiv.Perm (Fin 4)` induced by `rotDelta2` (`(0 2)(1 3)`). -/
def permDelta2 : Equiv.Perm (Fin 4) :=
  BraidGroup.transposition (n := 4) 1 * BraidGroup.transposition (n := 4) 0 *
    BraidGroup.transposition (n := 4) 2 * BraidGroup.transposition (n := 4) 1

theorem permHom_rotDelta2 : BraidGroup.permHom 4 rotDelta2 = permDelta2 := by
  simp only [rotDelta2, permDelta2, map_mul, BraidGroup.permHom_sigma]

theorem permDelta2_eval (i : Fin 4) : permDelta2 i = ![2, 3, 0, 1] i := by
  simp only [permDelta2, Equiv.Perm.mul_apply, trans0_eval, trans1_eval, trans2_eval]
  fin_cases i <;> rfl

theorem permDelta2_sq : permDelta2 * permDelta2 = 1 := by
  ext i; simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, permDelta2_eval]
  fin_cases i <;> rfl

private lemma permHom_zpow_of_sq_one (γ : BraidGroup 4) {p : Equiv.Perm (Fin 4)}
    (hp : BraidGroup.permHom 4 γ = p) (hp2 : p * p = 1) (n : ℤ) :
    BraidGroup.permHom 4 (γ ^ n) = if n % 2 = 0 then 1 else p := by
  have hpz : p ^ (2 : ℤ) = 1 := by rw [zpow_two, hp2]
  rw [map_zpow, hp]
  split_ifs with hn
  · have hdiv : n = 2 * (n / 2) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hn)).symm
    conv_lhs => rw [hdiv]
    rw [zpow_mul, hpz, one_zpow]
  · have hmod : n % 2 = 1 := Int.emod_two_ne_zero.mp hn
    have hdec : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [hdec]
    rw [zpow_add, zpow_mul, hpz, one_zpow, one_mul, zpow_one]

private lemma permHom_zpow_even (γ : BraidGroup 4) {p : Equiv.Perm (Fin 4)}
    (hp : BraidGroup.permHom 4 γ = p) (hp2 : p * p = 1) {n : ℤ} (hn : Even n) :
    BraidGroup.permHom 4 (γ ^ n) = 1 := by
  rw [permHom_zpow_of_sq_one γ hp hp2 n, ite_eq_left_iff]
  exact fun h ↦ absurd (Int.even_iff.mp hn) h

private lemma permHom_zpow_odd (γ : BraidGroup 4) {p : Equiv.Perm (Fin 4)}
    (hp : BraidGroup.permHom 4 γ = p) (hp2 : p * p = 1) {n : ℤ} (hn : Odd n) :
    BraidGroup.permHom 4 (γ ^ n) = p := by
  rw [permHom_zpow_of_sq_one γ hp hp2 n, ite_eq_right_iff]
  have hne : n % 2 ≠ 0 := by rw [Int.odd_iff.mp hn]; decide
  exact fun h ↦ absurd h hne

theorem permHom_rotLHS_eq (k l : ℤ) :
    BraidGroup.permHom 4 (rotLHS k l) =
      (if l % 2 = 0 then 1
        else BraidGroup.transposition 0 * BraidGroup.transposition 2) *
      (if k % 2 = 0 then 1 else permDelta2) := by
  dsimp only [rotLHS]
  simp only [map_mul, permHom_zpow_of_sq_one _ (BraidGroup.permHom_sigma 0)
      (BraidGroup.transposition_mul_self 0),
    permHom_zpow_of_sq_one _ (BraidGroup.permHom_sigma 2) (BraidGroup.transposition_mul_self 2),
    permHom_zpow_of_sq_one _ permHom_rotDelta2 permDelta2_sq]
  split_ifs <;> simp [mul_one, one_mul]

theorem permHom_rotLHS_eq_rotRHS (k l : ℤ) :
    BraidGroup.permHom 4 (rotLHS k l) = BraidGroup.permHom 4 (rotRHS k l) := by
  dsimp only [rotLHS, rotRHS]
  simp only [map_mul, map_inv, permHom_zpow_of_sq_one _ (BraidGroup.permHom_sigma 0)
      (BraidGroup.transposition_mul_self 0),
    permHom_zpow_of_sq_one _ (BraidGroup.permHom_sigma 2) (BraidGroup.transposition_mul_self 2),
    permHom_zpow_of_sq_one _ permHom_rotDelta2 permDelta2_sq, BraidGroup.permHom_sigma]
  have ht1_inv : (BraidGroup.transposition (n := 4) 1)⁻¹ = BraidGroup.transposition 1 :=
    inv_eq_of_mul_eq_one_left (BraidGroup.transposition_mul_self 1)
  rw [ht1_inv]
  by_cases hk : k % 2 = 0 <;> by_cases hl : l % 2 = 0 <;>
    simp only [hk, hl, ↓reduceIte, mul_one, one_mul] <;>
    ext i <;>
    simp only [Equiv.Perm.mul_apply, trans0_eval, trans1_eval, trans2_eval, permDelta2_eval] <;>
    fin_cases i <;> rfl

end BraidWords

section LocalVecHelpers

private lemma obj4_vec {V : Type v} [Category.{w} V] [MonoidalCategory V] (A B C D : V) :
    obj4 ![A, B, C, D] = (A ⊗ B) ⊗ (C ⊗ D) := rfl

private lemma eq_of_comp_eqToHom_rfl {V : Type v} [Category.{w} V] {A B : V} {f g : A ⟶ B}
    (h : B = B) (hfg : f = g) : f ≫ eqToHom h = g := by simpa using hfg

private lemma eqToHom_eq_id {V : Type v} [Category.{w} V] {A : V} (h : A = A) :
    eqToHom h = 𝟙 A := by simp

private lemma comp_eqToHom_congr {V : Type v} [Category.{w} V] {A B C D : V}
    {f g : B ⟶ C} (hfg : f = g) (h1 h1' : A = B) (h2 h2' : C = D) :
    eqToHom h1 ≫ f ≫ eqToHom h2 = eqToHom h1' ≫ g ≫ eqToHom h2' := by
  subst hfg; rfl

private lemma comp2_eqToHom_congr {V : Type v} [Category.{w} V] {A B C D E : V}
    {f₁ g₁ : B ⟶ C} {f₂ g₂ : C ⟶ D} (h1 : f₁ = g₁) (h2 : f₂ = g₂)
    (ha ha' : A = B) (hd hd' : D = E) :
    eqToHom ha ≫ f₁ ≫ f₂ ≫ eqToHom hd = eqToHom ha' ≫ g₁ ≫ g₂ ≫ eqToHom hd' := by
  subst h1 h2; rfl

private lemma comp_eqToHom_of_eq {V : Type v} [Category.{w} V] {A B C : V}
    {f : A ⟶ B} {g : A ⟶ C} (hbc : B = C) (hfg : HEq f g) :
    f = g ≫ eqToHom hbc.symm := by
  subst hbc; cases hfg; simp

end LocalVecHelpers

section Act4Eval

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

private lemma rot_interchange_aux_word_eval (A B C D : V) :
    tensorμ A B C D ≫ ((β_ A C).hom ⊗ₘ (β_ B D).hom) ≫ tensorμ C A D B =
      (β_ (A ⊗ B) (C ⊗ D)).hom := by
  have hL1 : A ◁ (β_ B C).hom ▷ D =
      (α_ A (B ⊗ C) D).inv ≫ (A ◁ (β_ B C).hom) ▷ D ≫ (α_ A (C ⊗ B) D).hom := by
    rw [← cancel_epi (α_ A (B ⊗ C) D).hom, Iso.hom_inv_id_assoc, associator_naturality_middle]
  have hL2 : (β_ A C).hom ▷ (B ⊗ D) =
      (α_ (A ⊗ C) B D).inv ≫ ((β_ A C).hom ▷ B) ▷ D ≫ (α_ (C ⊗ A) B D).hom := by
    rw [← cancel_epi (α_ (A ⊗ C) B D).hom, Iso.hom_inv_id_assoc,
      ← associator_naturality_left]
  have hR3 : (C ⊗ A) ◁ (β_ B D).hom =
      (α_ C A (B ⊗ D)).hom ≫ C ◁ A ◁ (β_ B D).hom ≫ (α_ C A (D ⊗ B)).inv := by
    rw [← cancel_mono (α_ C A (D ⊗ B)).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← associator_naturality_right]
  dsimp only [tensorμ]
  rw [braiding_tensor_right_hom, braiding_tensor_left_hom, braiding_tensor_left_hom,
    tensorHom_def, hL1, hL2, hR3]
  monoidal

private noncomputable def act4 (γ : BraidGroup 4) {p : Equiv.Perm (Fin 4)}
    (hp : BraidGroup.permHom 4 γ = p) (X : Fin 4 → V) :
    obj4 X ⟶ obj4 (fun i ↦ X (p i)) :=
  ((braidAct4 V γ).hom X).hom ≫
    eqToHom (congrArg (fun q : Equiv.Perm (Fin 4) ↦ obj4 fun i ↦ X (q i))
      ((braidAct4_perm V γ).trans hp))

private lemma act4_eq_of {γ : BraidGroup 4} {p : Equiv.Perm (Fin 4)}
    (hp : BraidGroup.permHom 4 γ = p) {s : BraidedPerm4 V} (hss : braidAct4 V γ = s)
    (hs : s.perm = p) (X : Fin 4 → V) :
    act4 V γ hp X = (s.hom X).hom ≫
      eqToHom (congrArg (fun q : Equiv.Perm (Fin 4) ↦ obj4 fun i ↦ X (q i)) hs) := by
  dsimp only [act4]
  have aux : ∀ (t : BraidedPerm4 V) (_ : t = s) (hpt : t.perm = p),
      (t.hom X).hom ≫
        eqToHom (congrArg (fun q : Equiv.Perm (Fin 4) ↦ obj4 fun i ↦ X (q i)) hpt) =
        (s.hom X).hom ≫
          eqToHom (congrArg (fun q : Equiv.Perm (Fin 4) ↦ obj4 fun i ↦ X (q i)) hs) := by
    rintro t rfl hpt; rfl
  exact aux (braidAct4 V γ) hss ((braidAct4_perm V γ).trans hp)

private lemma act4_congr {γ₁ γ₂ : BraidGroup 4} (hγ : γ₁ = γ₂) {p : Equiv.Perm (Fin 4)}
    (hp₁ : BraidGroup.permHom 4 γ₁ = p) (hp₂ : BraidGroup.permHom 4 γ₂ = p) (X : Fin 4 → V) :
    act4 V γ₁ hp₁ X = act4 V γ₂ hp₂ X := by
  subst hγ; rfl

private lemma act4_one (X : Fin 4 → V) :
    act4 V (1 : BraidGroup 4) (map_one _) X =
      eqToHom (congrArg obj4 (funext fun i ↦ congrArg X (Equiv.Perm.one_apply i).symm)) := by
  dsimp only [act4]
  have aux : ∀ (t : BraidedPerm4 V) (_ : t = 1) (htp : t.perm = 1),
      (t.hom X).hom ≫
        eqToHom (congrArg (fun q : Equiv.Perm (Fin 4) ↦ obj4 fun i ↦ X (q i)) htp) =
        eqToHom (congrArg obj4 (funext fun i ↦ congrArg X (Equiv.Perm.one_apply i).symm)) := by
    rintro t rfl htp
    exact eq_of_comp_eqToHom_rfl _ (BraidedPerm4.hom_one X)
  exact aux (braidAct4 V 1) (map_one _) ((braidAct4_perm V 1).trans (map_one _))

private lemma act4_mul (a b : BraidGroup 4) {pa pb : Equiv.Perm (Fin 4)}
    (ha : BraidGroup.permHom 4 a = pa) (hb : BraidGroup.permHom 4 b = pb) (X : Fin 4 → V) :
    act4 V (a * b) (by rw [map_mul, ha, hb]) X =
      act4 V a ha X ≫ act4 V b hb (fun i ↦ X (pa i)) ≫
        eqToHom (congrArg obj4 (funext fun i ↦
          congrArg X (Equiv.Perm.mul_apply pa pb i).symm)) := by
  have hca : (braidAct4 V a).perm = pa := (braidAct4_perm V a).trans ha
  have hcb : (braidAct4 V b).perm = pb := (braidAct4_perm V b).trans hb
  have hm : (braidAct4 V a * braidAct4 V b).perm = pa * pb := by
    change (braidAct4 V a).perm * (braidAct4 V b).perm = pa * pb; rw [hca, hcb]
  have aux : ∀ (ta tb : BraidedPerm4 V) (pa' pb' : Equiv.Perm (Fin 4))
      (hta : ta.perm = pa') (htb : tb.perm = pb')
      (hmul : (ta * tb).perm = pa' * pb'),
      ((ta * tb).hom X).hom ≫
        eqToHom (congrArg (fun q : Equiv.Perm (Fin 4) ↦ obj4 fun i ↦ X (q i)) hmul) =
        ((ta.hom X).hom ≫
          eqToHom (congrArg (fun q : Equiv.Perm (Fin 4) ↦ obj4 fun i ↦ X (q i)) hta)) ≫
        ((tb.hom (fun i ↦ X (pa' i))).hom ≫
          eqToHom (congrArg (fun q : Equiv.Perm (Fin 4) ↦ obj4 fun i ↦ X (pa' (q i))) htb)) ≫
        eqToHom (congrArg obj4 (funext fun i ↦
          congrArg X (Equiv.Perm.mul_apply pa' pb' i).symm)) := by
    rintro ta tb _ _ rfl rfl hmul
    simp only [eqToHom_refl, Category.comp_id]
    exact eq_of_comp_eqToHom_rfl _ (BraidedPerm4.hom_mul ta tb X)
  rw [act4_eq_of V (by rw [map_mul, ha, hb]) (map_mul (braidAct4 V) a b) hm X,
    act4_eq_of V ha rfl hca X, act4_eq_of V hb rfl hcb (fun i ↦ X (pa i))]
  exact aux (braidAct4 V a) (braidAct4 V b) pa pb hca hcb hm

private lemma act4_mul' (a b : BraidGroup 4) {pa pb p : Equiv.Perm (Fin 4)}
    (ha : BraidGroup.permHom 4 a = pa) (hb : BraidGroup.permHom 4 b = pb)
    (hp : pa * pb = p) (X : Fin 4 → V) :
    act4 V (a * b) (by rw [map_mul, ha, hb, hp]) X =
      act4 V a ha X ≫ act4 V b hb (fun i ↦ X (pa i)) ≫
        eqToHom (congrArg obj4 (funext fun i ↦
          congrArg X (by rw [← hp]; exact (Equiv.Perm.mul_apply pa pb i).symm))) := by
  subst hp
  exact act4_mul V a b ha hb X

omit [BraidedCategory V] in
private lemma perm_trans0 (A B C D : V) :
    obj4 (fun i ↦ ![A, B, C, D] ((BraidGroup.transposition (n := 4) 0) i)) =
      (B ⊗ A) ⊗ (C ⊗ D) := by
  rw [obj4_apply]; simp only [trans0_eval]; rfl

omit [BraidedCategory V] in
private lemma perm_trans1 (A B C D : V) :
    obj4 (fun i ↦ ![A, B, C, D] ((BraidGroup.transposition (n := 4) 1) i)) =
      (A ⊗ C) ⊗ (B ⊗ D) := by
  rw [obj4_apply]; simp only [trans1_eval]; rfl

omit [BraidedCategory V] in
private lemma perm_trans2 (A B C D : V) :
    obj4 (fun i ↦ ![A, B, C, D] ((BraidGroup.transposition (n := 4) 2) i)) =
      (A ⊗ B) ⊗ (D ⊗ C) := by
  rw [obj4_apply]; simp only [trans2_eval]; rfl

omit [BraidedCategory V] in
private lemma perm_delta2 (A B C D : V) :
    obj4 (fun i ↦ ![A, B, C, D] (permDelta2 i)) = (C ⊗ D) ⊗ (A ⊗ B) := by
  rw [obj4_apply]; simp only [permDelta2_eval]; rfl

private lemma act4_s0_from {X : Fin 4 → V} (A B C D : V) (hX : X = ![A, B, C, D]) :
    act4 V (BraidGroup.sigma (n := 4) 0) (BraidGroup.permHom_sigma 0) X =
      eqToHom (by rw [hX, obj4_vec]) ≫ ((β_ A B).hom ▷ (C ⊗ D)) ≫
        eqToHom (by rw [hX]; exact (perm_trans0 V A B C D).symm) := by
  subst hX
  exact braidAct4_sigma0 (V := V) ![A, B, C, D]

private lemma act4_s1_from {X : Fin 4 → V} (A B C D : V) (hX : X = ![A, B, C, D]) :
    act4 V (BraidGroup.sigma (n := 4) 1) (BraidGroup.permHom_sigma 1) X =
      eqToHom (by rw [hX, obj4_vec]) ≫ tensorμ A B C D ≫
        eqToHom (by rw [hX]; exact (perm_trans1 V A B C D).symm) := by
  subst hX
  exact braidAct4_sigma1 (V := V) ![A, B, C, D]

private lemma act4_s2_from {X : Fin 4 → V} (A B C D : V) (hX : X = ![A, B, C, D]) :
    act4 V (BraidGroup.sigma (n := 4) 2) (BraidGroup.permHom_sigma 2) X =
      eqToHom (by rw [hX, obj4_vec]) ≫ ((A ⊗ B) ◁ (β_ C D).hom) ≫
        eqToHom (by rw [hX]; exact (perm_trans2 V A B C D).symm) := by
  subst hX
  exact braidAct4_sigma2 (V := V) ![A, B, C, D]

private lemma act4_rotDelta2_one (A B C D : V) :
    act4 V rotDelta2 permHom_rotDelta2 ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫ (β_ (A ⊗ B) (C ⊗ D)).hom ≫
        eqToHom (perm_delta2 V A B C D).symm := by
  have ht1 : (fun i ↦ ![A, B, C, D] (BraidGroup.transposition (n := 4) 1 i)) =
      ![A, C, B, D] := by
    ext i; simp only [trans1_eval]; fin_cases i <;> rfl
  have ht10 : (fun i ↦ ![A, B, C, D]
      ((BraidGroup.transposition (n := 4) 1 * BraidGroup.transposition (n := 4) 0) i)) =
      ![C, A, B, D] := by
    ext i; simp only [Equiv.Perm.mul_apply, trans0_eval, trans1_eval]; fin_cases i <;> rfl
  have ht102 : (fun i ↦ ![A, B, C, D]
      ((BraidGroup.transposition (n := 4) 1 * BraidGroup.transposition (n := 4) 0 *
        BraidGroup.transposition (n := 4) 2) i)) = ![C, A, D, B] := by
    ext i
    simp only [Equiv.Perm.mul_apply, trans0_eval, trans1_eval, trans2_eval]
    fin_cases i <;> rfl
  have hp10 : BraidGroup.permHom 4 (BraidGroup.sigma (n := 4) 1 * BraidGroup.sigma 0) =
      BraidGroup.transposition 1 * BraidGroup.transposition 0 := by
    simp only [map_mul, BraidGroup.permHom_sigma]
  have hp102 : BraidGroup.permHom 4
      (BraidGroup.sigma (n := 4) 1 * BraidGroup.sigma 0 * BraidGroup.sigma 2) =
      BraidGroup.transposition 1 * BraidGroup.transposition 0 * BraidGroup.transposition 2 := by
    simp only [map_mul, BraidGroup.permHom_sigma]
  have hp1021 : (BraidGroup.transposition (n := 4) 1 * BraidGroup.transposition 0 *
      BraidGroup.transposition 2) * BraidGroup.transposition 1 = permDelta2 := rfl
  have hrot :
      act4 V rotDelta2 permHom_rotDelta2 ![A, B, C, D] =
        act4 V (BraidGroup.sigma 1 * BraidGroup.sigma 0 * BraidGroup.sigma 2 * BraidGroup.sigma 1)
          (by rw [map_mul, hp102, BraidGroup.permHom_sigma, hp1021]) ![A, B, C, D] :=
    act4_congr V rotDelta2_def permHom_rotDelta2 _ ![A, B, C, D]
  rw [hrot,
    act4_mul' V (BraidGroup.sigma 1 * BraidGroup.sigma 0 * BraidGroup.sigma 2)
      (BraidGroup.sigma 1) hp102 (BraidGroup.permHom_sigma 1) hp1021 ![A, B, C, D],
    act4_mul V (BraidGroup.sigma 1 * BraidGroup.sigma 0) (BraidGroup.sigma 2)
      hp10 (BraidGroup.permHom_sigma 2) ![A, B, C, D],
    act4_mul V (BraidGroup.sigma 1) (BraidGroup.sigma 0)
      (BraidGroup.permHom_sigma 1) (BraidGroup.permHom_sigma 0) ![A, B, C, D]]
  rw [act4_s1_from V A B C D rfl, act4_s0_from V A C B D ht1,
    act4_s2_from V C A B D ht10, act4_s1_from V C A D B ht102]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp]
  rw [← tensorHom_def_assoc]
  have hmid := rot_interchange_aux_word_eval V A B C D
  slice_lhs 2 4 => rw [hmid]

private lemma zpow_double_act (γ : BraidGroup 4) {p : Equiv.Perm (Fin 4)}
    (hp : BraidGroup.permHom 4 γ = p) (hp2 : p * p = 1) (X : Fin 4 → V)
    (f : ℤ → (obj4 X ⟶ obj4 X)) (hf0 : f 0 = 𝟙 (obj4 X))
    (hf_add : ∀ a b : ℤ, f (a + b) = f a ≫ f b) [IsIso (f 1)]
    (hg1 : act4 V (γ ^ (2 : ℤ)) (by rw [map_zpow, hp, zpow_two, hp2]) X = f 1) (m : ℤ) :
    act4 V (γ ^ (2 * m)) (by rw [map_zpow, hp, zpow_mul, zpow_two, hp2, one_zpow]) X =
      f m := by
  have hp_pow : ∀ n : ℤ, BraidGroup.permHom 4 ((γ ^ (2 : ℤ)) ^ n) = 1 := fun n ↦ by
    rw [map_zpow, map_zpow, hp, zpow_two, hp2, one_zpow]
  have hsq : ∀ n : ℤ,
      act4 V (γ ^ (2 * n)) (by rw [map_zpow, hp, zpow_mul, zpow_two, hp2, one_zpow]) X =
        act4 V ((γ ^ (2 : ℤ)) ^ n) (hp_pow n) X :=
    fun n ↦ act4_congr (p := 1) V (zpow_mul γ 2 n) _ _ X
  let g : ℤ → (obj4 X ⟶ obj4 X) := fun n ↦ act4 V ((γ ^ (2 : ℤ)) ^ n) (hp_pow n) X
  have hg0 : g 0 = 𝟙 (obj4 X) := by
    dsimp only [g]
    rw [act4_congr (p := 1) V (zpow_zero _) _ (map_one _) X, act4_one]
    exact eqToHom_eq_id _
  have hg_succ : ∀ n : ℤ, g (n + 1) = g n ≫ g 1 := by
    intro n; dsimp only [g]
    have hx1 : (fun i ↦ X ((1 : Equiv.Perm (Fin 4)) i)) = X :=
      funext fun i ↦ congrArg X (Equiv.Perm.one_apply i)
    have aux : ∀ {Y : Fin 4 → V} (hY : Y = X) (f₀ : obj4 X ⟶ obj4 Y)
        (_ : f₀ = g n ≫ eqToHom (congrArg obj4 hY.symm))
        (h : obj4 (fun i ↦ Y ((1 : Equiv.Perm (Fin 4)) i)) =
          obj4 (fun i ↦ X ((1 : Equiv.Perm (Fin 4)) i))),
        f₀ ≫ act4 V ((γ ^ (2 : ℤ)) ^ (1 : ℤ)) (hp_pow 1) Y ≫ eqToHom h = g n ≫ g 1 := by
      rintro Y rfl f₀ rfl h
      rw [eqToHom_refl, Category.comp_id, Subsingleton.elim h rfl, eqToHom_refl,
        Category.comp_id]; rfl
    exact (act4_congr (p := 1) V (zpow_add _ n 1) _
        (by rw [map_mul, hp_pow, hp_pow, mul_one]) X).trans
      ((act4_mul' V ((γ ^ (2 : ℤ)) ^ n) ((γ ^ (2 : ℤ)) ^ (1 : ℤ))
        (hp_pow n) (hp_pow 1) (mul_one _) X).trans
      (aux hx1 (act4 V ((γ ^ (2 : ℤ)) ^ n) (hp_pow n) X)
        (comp_eqToHom_of_eq (congrArg obj4 hx1) HEq.rfl) _))
  have hf_succ : ∀ n : ℤ, f (n + 1) = f n ≫ f 1 := fun n ↦ hf_add n 1
  have hg1' : g 1 = f 1 := by
    dsimp only [g]
    exact (act4_congr (p := 1) V (zpow_one _) _ _ X).trans hg1
  have hind : ∀ n : ℤ, g n = f n := by
    intro n; induction n using Int.induction_on with
    | zero => exact hg0.trans hf0.symm
    | succ a ih => rw [hg_succ, hf_succ, ih, hg1']
    | pred a ih =>
      rw [← cancel_mono (f 1), ← hg1', ← hg_succ, hg1', ← hf_succ]
      simp only [sub_add_cancel]; exact ih
  exact (hsq m).trans (hind m)

private lemma act4_s0_even {n : ℤ} (hn : Even n) (A B C D : V) :
    act4 V (BraidGroup.sigma (n := 4) 0 ^ n)
      (permHom_zpow_even _ (BraidGroup.permHom_sigma 0)
        (BraidGroup.transposition_mul_self 0) hn) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        ((braidPow n A B ≫ eqToHom (swapObj_even hn A B)) ▷ (C ⊗ D)) ≫
        eqToHom (obj4_vec A B C D).symm := by
  have hne := Int.even_iff.mp hn
  have hd : n = 2 * (n / 2) := by omega
  have h1 : act4 V (BraidGroup.sigma (n := 4) 0 ^ (2 : ℤ))
      (by rw [map_zpow, BraidGroup.permHom_sigma, zpow_two,
        BraidGroup.transposition_mul_self]) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        ((doubleBraidZ A B 1).hom ▷ (C ⊗ D)) ≫
        eqToHom (obj4_vec A B C D).symm := by
    have ht0 : (fun i ↦ ![A, B, C, D] (BraidGroup.transposition (n := 4) 0 i)) =
        ![B, A, C, D] := by
      ext i; simp only [trans0_eval]; fin_cases i <;> rfl
    refine (act4_congr (p := 1) V (zpow_two _) _
      (by rw [map_mul, BraidGroup.permHom_sigma, BraidGroup.transposition_mul_self])
      ![A, B, C, D]).trans ?_
    refine (act4_mul' V (BraidGroup.sigma 0) (BraidGroup.sigma 0)
      (BraidGroup.permHom_sigma 0) (BraidGroup.permHom_sigma 0)
      (BraidGroup.transposition_mul_self 0) ![A, B, C, D]).trans ?_
    rw [act4_s0_from V A B C D rfl, act4_s0_from V B A C D ht0]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, doubleBraidZ_one, Iso.trans_hom, comp_whiskerRight]
    exact comp2_eqToHom_congr (V := V) rfl rfl _ _ _ _
  have hf : act4 V (BraidGroup.sigma (n := 4) 0 ^ (2 * (n / 2)))
      (by rw [map_zpow, BraidGroup.permHom_sigma, zpow_mul, zpow_two,
        BraidGroup.transposition_mul_self, one_zpow]) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        ((doubleBraidZ A B (n / 2)).hom ▷ (C ⊗ D)) ≫
        eqToHom (obj4_vec A B C D).symm := by
    have h0 : eqToHom (obj4_vec A B C D) ≫
        ((doubleBraidZ A B 0).hom ▷ (C ⊗ D)) ≫
        eqToHom (obj4_vec A B C D).symm = 𝟙 (obj4 ![A, B, C, D]) := by
      rw [doubleBraidZ_zero, Iso.refl_hom, MonoidalCategory.id_whiskerRight, Category.id_comp,
        eqToHom_trans, eqToHom_refl]
    refine zpow_double_act V (BraidGroup.sigma 0) (BraidGroup.permHom_sigma 0)
      (BraidGroup.transposition_mul_self 0) ![A, B, C, D]
      (fun m ↦ eqToHom (obj4_vec A B C D) ≫
        ((doubleBraidZ A B m).hom ▷ (C ⊗ D)) ≫ eqToHom (obj4_vec A B C D).symm)
      h0 (fun a b ↦ by
        rw [doubleBraidZ_hom_add, comp_whiskerRight]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
      h1 (n / 2)
  refine (act4_congr (p := 1) V (congrArg (BraidGroup.sigma (n := 4) 0 ^ ·) hd) _
    (by rw [map_zpow, BraidGroup.permHom_sigma, zpow_mul, zpow_two,
      BraidGroup.transposition_mul_self, one_zpow]) ![A, B, C, D]).trans ?_
  refine hf.trans ?_
  refine comp_eqToHom_congr (V := V) ?_ _ _ _ _
  rw [braidPow_eq_even hn]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma act4_s0_odd {n : ℤ} (hn : Odd n) (A B C D : V) :
    act4 V (BraidGroup.sigma (n := 4) 0 ^ n)
      (permHom_zpow_odd _ (BraidGroup.permHom_sigma 0)
        (BraidGroup.transposition_mul_self 0) hn) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        ((braidPow n A B ≫ eqToHom (swapObj_odd hn A B)) ▷ (C ⊗ D)) ≫
        eqToHom (perm_trans0 V A B C D).symm := by
  have hno := Int.odd_iff.mp hn
  have hd : n = 2 * (n / 2) + 1 := by omega
  have he : Even (2 * (n / 2)) := ⟨n / 2, by omega⟩
  refine (act4_congr (p := BraidGroup.transposition 0) V
    (congrArg (BraidGroup.sigma (n := 4) 0 ^ ·) hd) _
    (by rw [zpow_add, zpow_one, map_mul, permHom_zpow_even _ (BraidGroup.permHom_sigma 0)
      (BraidGroup.transposition_mul_self 0) he, BraidGroup.permHom_sigma, one_mul])
    ![A, B, C, D]).trans ?_
  refine (act4_congr (p := BraidGroup.transposition 0) V (zpow_add _ _ 1) _
    (by rw [map_mul, permHom_zpow_even _ (BraidGroup.permHom_sigma 0)
      (BraidGroup.transposition_mul_self 0) he, zpow_one, BraidGroup.permHom_sigma, one_mul])
    ![A, B, C, D]).trans ?_
  refine (act4_mul' V (BraidGroup.sigma 0 ^ (2 * (n / 2))) (BraidGroup.sigma 0 ^ (1 : ℤ))
    (permHom_zpow_even _ (BraidGroup.permHom_sigma 0) (BraidGroup.transposition_mul_self 0) he)
    (by rw [zpow_one, BraidGroup.permHom_sigma])
    (one_mul (BraidGroup.transposition 0)) ![A, B, C, D]).trans ?_
  have heq : (fun i ↦ ![A, B, C, D] ((1 : Equiv.Perm (Fin 4)) i)) = ![A, B, C, D] := by
    ext i; rfl
  have h1 : act4 V (BraidGroup.sigma (n := 4) 0 ^ (2 * (n / 2)))
      (permHom_zpow_even _ (BraidGroup.permHom_sigma 0)
        (BraidGroup.transposition_mul_self 0) he) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        ((braidPow (2 * (n / 2)) A B ≫ eqToHom (swapObj_even he A B)) ▷ (C ⊗ D)) ≫
        eqToHom (by rw [heq, obj4_vec]) :=
    (act4_s0_even V he A B C D).trans (comp_eqToHom_congr (V := V) rfl _ _ _ _)
  have h2 : act4 V (BraidGroup.sigma (n := 4) 0 ^ (1 : ℤ))
      (by rw [zpow_one, BraidGroup.permHom_sigma])
      (fun i ↦ ![A, B, C, D] ((1 : Equiv.Perm (Fin 4)) i)) =
      eqToHom (by rw [heq, obj4_vec]) ≫ ((β_ A B).hom ▷ (C ⊗ D)) ≫
        eqToHom (by
          simp only [Equiv.Perm.one_apply]; exact (perm_trans0 V A B C D).symm) :=
    (act4_congr (p := BraidGroup.transposition 0) V (zpow_one _) _
      (BraidGroup.permHom_sigma 0) _).trans (act4_s0_from V A B C D heq)
  rw [h1, h2, braidPow_eq_odd hn, braidPow_eq_even he]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id, comp_whiskerRight, show 2 * (n / 2) / 2 = n / 2 by omega]

private lemma act4_s2_even {n : ℤ} (hn : Even n) (A B C D : V) :
    act4 V (BraidGroup.sigma (n := 4) 2 ^ n)
      (permHom_zpow_even _ (BraidGroup.permHom_sigma 2)
        (BraidGroup.transposition_mul_self 2) hn) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        ((A ⊗ B) ◁ (braidPow n C D ≫ eqToHom (swapObj_even hn C D))) ≫
        eqToHom (obj4_vec A B C D).symm := by
  have hne := Int.even_iff.mp hn
  have hd : n = 2 * (n / 2) := by omega
  have h1 : act4 V (BraidGroup.sigma (n := 4) 2 ^ (2 : ℤ))
      (by rw [map_zpow, BraidGroup.permHom_sigma, zpow_two,
        BraidGroup.transposition_mul_self]) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        ((A ⊗ B) ◁ (doubleBraidZ C D 1).hom) ≫
        eqToHom (obj4_vec A B C D).symm := by
    have ht2 : (fun i ↦ ![A, B, C, D] (BraidGroup.transposition (n := 4) 2 i)) =
        ![A, B, D, C] := by
      ext i; simp only [trans2_eval]; fin_cases i <;> rfl
    refine (act4_congr (p := 1) V (zpow_two _) _
      (by rw [map_mul, BraidGroup.permHom_sigma, BraidGroup.transposition_mul_self])
      ![A, B, C, D]).trans ?_
    refine (act4_mul' V (BraidGroup.sigma 2) (BraidGroup.sigma 2)
      (BraidGroup.permHom_sigma 2) (BraidGroup.permHom_sigma 2)
      (BraidGroup.transposition_mul_self 2) ![A, B, C, D]).trans ?_
    rw [act4_s2_from V A B C D rfl, act4_s2_from V A B D C ht2]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, doubleBraidZ_one, Iso.trans_hom, MonoidalCategory.whiskerLeft_comp]
    exact comp2_eqToHom_congr (V := V) rfl rfl _ _ _ _
  have hf : act4 V (BraidGroup.sigma (n := 4) 2 ^ (2 * (n / 2)))
      (by rw [map_zpow, BraidGroup.permHom_sigma, zpow_mul, zpow_two,
        BraidGroup.transposition_mul_self, one_zpow]) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        ((A ⊗ B) ◁ (doubleBraidZ C D (n / 2)).hom) ≫
        eqToHom (obj4_vec A B C D).symm := by
    have h0 : eqToHom (obj4_vec A B C D) ≫
        ((A ⊗ B) ◁ (doubleBraidZ C D 0).hom) ≫
        eqToHom (obj4_vec A B C D).symm = 𝟙 (obj4 ![A, B, C, D]) := by
      rw [doubleBraidZ_zero, Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        eqToHom_trans, eqToHom_refl]
    refine zpow_double_act V (BraidGroup.sigma 2) (BraidGroup.permHom_sigma 2)
      (BraidGroup.transposition_mul_self 2) ![A, B, C, D]
      (fun m ↦ eqToHom (obj4_vec A B C D) ≫
        ((A ⊗ B) ◁ (doubleBraidZ C D m).hom) ≫ eqToHom (obj4_vec A B C D).symm)
      h0 (fun a b ↦ by
        rw [doubleBraidZ_hom_add, MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
      h1 (n / 2)
  refine (act4_congr (p := 1) V (congrArg (BraidGroup.sigma (n := 4) 2 ^ ·) hd) _
    (by rw [map_zpow, BraidGroup.permHom_sigma, zpow_mul, zpow_two,
      BraidGroup.transposition_mul_self, one_zpow]) ![A, B, C, D]).trans ?_
  refine hf.trans ?_
  refine comp_eqToHom_congr (V := V) ?_ _ _ _ _
  rw [braidPow_eq_even hn]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma act4_s2_odd {n : ℤ} (hn : Odd n) (A B C D : V) :
    act4 V (BraidGroup.sigma (n := 4) 2 ^ n)
      (permHom_zpow_odd _ (BraidGroup.permHom_sigma 2)
        (BraidGroup.transposition_mul_self 2) hn) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        ((A ⊗ B) ◁ (braidPow n C D ≫ eqToHom (swapObj_odd hn C D))) ≫
        eqToHom (perm_trans2 V A B C D).symm := by
  have hno := Int.odd_iff.mp hn
  have hd : n = 2 * (n / 2) + 1 := by omega
  have he : Even (2 * (n / 2)) := ⟨n / 2, by omega⟩
  refine (act4_congr (p := BraidGroup.transposition 2) V
    (congrArg (BraidGroup.sigma (n := 4) 2 ^ ·) hd) _
    (by rw [zpow_add, zpow_one, map_mul, permHom_zpow_even _ (BraidGroup.permHom_sigma 2)
      (BraidGroup.transposition_mul_self 2) he, BraidGroup.permHom_sigma, one_mul])
    ![A, B, C, D]).trans ?_
  refine (act4_congr (p := BraidGroup.transposition 2) V (zpow_add _ _ 1) _
    (by rw [map_mul, permHom_zpow_even _ (BraidGroup.permHom_sigma 2)
      (BraidGroup.transposition_mul_self 2) he, zpow_one, BraidGroup.permHom_sigma, one_mul])
    ![A, B, C, D]).trans ?_
  refine (act4_mul' V (BraidGroup.sigma 2 ^ (2 * (n / 2))) (BraidGroup.sigma 2 ^ (1 : ℤ))
    (permHom_zpow_even _ (BraidGroup.permHom_sigma 2) (BraidGroup.transposition_mul_self 2) he)
    (by rw [zpow_one, BraidGroup.permHom_sigma])
    (one_mul (BraidGroup.transposition 2)) ![A, B, C, D]).trans ?_
  have heq : (fun i ↦ ![A, B, C, D] ((1 : Equiv.Perm (Fin 4)) i)) = ![A, B, C, D] := by
    ext i; rfl
  have h1 : act4 V (BraidGroup.sigma (n := 4) 2 ^ (2 * (n / 2)))
      (permHom_zpow_even _ (BraidGroup.permHom_sigma 2)
        (BraidGroup.transposition_mul_self 2) he) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        ((A ⊗ B) ◁ (braidPow (2 * (n / 2)) C D ≫ eqToHom (swapObj_even he C D))) ≫
        eqToHom (by rw [heq, obj4_vec]) :=
    (act4_s2_even V he A B C D).trans (comp_eqToHom_congr (V := V) rfl _ _ _ _)
  have h2 : act4 V (BraidGroup.sigma (n := 4) 2 ^ (1 : ℤ))
      (by rw [zpow_one, BraidGroup.permHom_sigma])
      (fun i ↦ ![A, B, C, D] ((1 : Equiv.Perm (Fin 4)) i)) =
      eqToHom (by rw [heq, obj4_vec]) ≫ ((A ⊗ B) ◁ (β_ C D).hom) ≫
        eqToHom (by
          simp only [Equiv.Perm.one_apply]; exact (perm_trans2 V A B C D).symm) :=
    (act4_congr (p := BraidGroup.transposition 2) V (zpow_one _) _
      (BraidGroup.permHom_sigma 2) _).trans (act4_s2_from V A B C D heq)
  rw [h1, h2, braidPow_eq_odd hn, braidPow_eq_even he]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id, MonoidalCategory.whiskerLeft_comp,
    show 2 * (n / 2) / 2 = n / 2 by omega]

private lemma act4_rotDelta2_from {X : Fin 4 → V} (A B C D : V) (hX : X = ![A, B, C, D]) :
    act4 V rotDelta2 permHom_rotDelta2 X =
      eqToHom (by rw [hX, obj4_vec]) ≫ (β_ (A ⊗ B) (C ⊗ D)).hom ≫
        eqToHom (by rw [hX]; exact (perm_delta2 V A B C D).symm) := by
  subst hX; exact act4_rotDelta2_one V A B C D

private lemma act4_rotDelta2_even {n : ℤ} (hn : Even n) (A B C D : V) :
    act4 V (rotDelta2 ^ n)
      (permHom_zpow_even _ permHom_rotDelta2 permDelta2_sq hn) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        braidPow n (A ⊗ B) (C ⊗ D) ≫ eqToHom (swapObj_even hn (A ⊗ B) (C ⊗ D)) ≫
        eqToHom (obj4_vec A B C D).symm := by
  have hne := Int.even_iff.mp hn
  have hd : n = 2 * (n / 2) := by omega
  have h1 : act4 V (rotDelta2 ^ (2 : ℤ))
      (by rw [map_zpow, permHom_rotDelta2, zpow_two, permDelta2_sq]) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        (doubleBraidZ (A ⊗ B) (C ⊗ D) 1).hom ≫
        eqToHom (obj4_vec A B C D).symm := by
    have htd : (fun i ↦ ![A, B, C, D] (permDelta2 i)) = ![C, D, A, B] := by
      ext i; simp only [permDelta2_eval]; fin_cases i <;> rfl
    refine (act4_congr (p := 1) V (zpow_two _) _
      (by rw [map_mul, permHom_rotDelta2, permDelta2_sq]) ![A, B, C, D]).trans ?_
    refine (act4_mul' V rotDelta2 rotDelta2 permHom_rotDelta2 permHom_rotDelta2
      permDelta2_sq ![A, B, C, D]).trans ?_
    rw [act4_rotDelta2_from V A B C D rfl, act4_rotDelta2_from V C D A B htd]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, doubleBraidZ_one, Iso.trans_hom]
    exact comp2_eqToHom_congr (V := V) rfl rfl _ _ _ _
  have hf : act4 V (rotDelta2 ^ (2 * (n / 2)))
      (by rw [map_zpow, permHom_rotDelta2, zpow_mul, zpow_two, permDelta2_sq, one_zpow])
        ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        (doubleBraidZ (A ⊗ B) (C ⊗ D) (n / 2)).hom ≫
        eqToHom (obj4_vec A B C D).symm := by
    have h0 : eqToHom (obj4_vec A B C D) ≫
        (doubleBraidZ (A ⊗ B) (C ⊗ D) 0).hom ≫
        eqToHom (obj4_vec A B C D).symm = 𝟙 (obj4 ![A, B, C, D]) := by
      rw [doubleBraidZ_zero, Iso.refl_hom, Category.id_comp, eqToHom_trans, eqToHom_refl]
    refine zpow_double_act V rotDelta2 permHom_rotDelta2 permDelta2_sq ![A, B, C, D]
      (fun m ↦ eqToHom (obj4_vec A B C D) ≫
        (doubleBraidZ (A ⊗ B) (C ⊗ D) m).hom ≫ eqToHom (obj4_vec A B C D).symm)
      h0 (fun a b ↦ by
        rw [doubleBraidZ_hom_add]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
      h1 (n / 2)
  refine (act4_congr (p := 1) V (congrArg (rotDelta2 ^ ·) hd) _
    (by rw [map_zpow, permHom_rotDelta2, zpow_mul, zpow_two, permDelta2_sq, one_zpow])
    ![A, B, C, D]).trans ?_
  refine hf.trans ?_
  rw [braidPow_eq_even hn]
  simp only [Category.assoc, eqToHom_trans]
  exact comp_eqToHom_congr (V := V) rfl _ _ _ _

private lemma act4_rotDelta2_odd {n : ℤ} (hn : Odd n) (A B C D : V) :
    act4 V (rotDelta2 ^ n)
      (permHom_zpow_odd _ permHom_rotDelta2 permDelta2_sq hn) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        braidPow n (A ⊗ B) (C ⊗ D) ≫ eqToHom (swapObj_odd hn (A ⊗ B) (C ⊗ D)) ≫
        eqToHom (perm_delta2 V A B C D).symm := by
  have hno := Int.odd_iff.mp hn
  have hd : n = 2 * (n / 2) + 1 := by omega
  have he : Even (2 * (n / 2)) := ⟨n / 2, by omega⟩
  refine (act4_congr (p := permDelta2) V (congrArg (rotDelta2 ^ ·) hd) _
    (by rw [zpow_add, zpow_one, map_mul, permHom_zpow_even _ permHom_rotDelta2
      permDelta2_sq he, permHom_rotDelta2, one_mul]) ![A, B, C, D]).trans ?_
  refine (act4_congr (p := permDelta2) V (zpow_add _ _ 1) _
    (by rw [map_mul, permHom_zpow_even _ permHom_rotDelta2 permDelta2_sq he,
      zpow_one, permHom_rotDelta2, one_mul]) ![A, B, C, D]).trans ?_
  refine (act4_mul' V (rotDelta2 ^ (2 * (n / 2))) (rotDelta2 ^ (1 : ℤ))
    (permHom_zpow_even _ permHom_rotDelta2 permDelta2_sq he)
    (by rw [zpow_one, permHom_rotDelta2]) (one_mul permDelta2) ![A, B, C, D]).trans ?_
  have heq : (fun i ↦ ![A, B, C, D] ((1 : Equiv.Perm (Fin 4)) i)) = ![A, B, C, D] := by
    ext i; rfl
  have h1 : act4 V (rotDelta2 ^ (2 * (n / 2)))
      (permHom_zpow_even _ permHom_rotDelta2 permDelta2_sq he) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        braidPow (2 * (n / 2)) (A ⊗ B) (C ⊗ D) ≫
        eqToHom (swapObj_even he (A ⊗ B) (C ⊗ D)) ≫ eqToHom (by rw [heq, obj4_vec]) :=
    (act4_rotDelta2_even V he A B C D).trans (comp2_eqToHom_congr (V := V) rfl rfl _ _ _ _)
  have h2 : act4 V (rotDelta2 ^ (1 : ℤ)) (by rw [zpow_one, permHom_rotDelta2])
      (fun i ↦ ![A, B, C, D] ((1 : Equiv.Perm (Fin 4)) i)) =
      eqToHom (by rw [heq, obj4_vec]) ≫ (β_ (A ⊗ B) (C ⊗ D)).hom ≫
        eqToHom (by
          simp only [Equiv.Perm.one_apply]; exact (perm_delta2 V A B C D).symm) :=
    (act4_congr (p := permDelta2) V (zpow_one _) _ permHom_rotDelta2 _).trans
      (act4_rotDelta2_from V A B C D heq)
  rw [h1, h2, braidPow_eq_odd hn, braidPow_eq_even he]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, show 2 * (n / 2) / 2 = n / 2 by omega]

private lemma act4_s0_s2_even {n : ℤ} (hn : Even n) (A B C D : V) :
    act4 V (BraidGroup.sigma (n := 4) 0 ^ n * BraidGroup.sigma 2 ^ n)
      (by rw [map_mul, permHom_zpow_even _ (BraidGroup.permHom_sigma 0)
          (BraidGroup.transposition_mul_self 0) hn,
        permHom_zpow_even _ (BraidGroup.permHom_sigma 2)
          (BraidGroup.transposition_mul_self 2) hn, mul_one]) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        ((braidPow n A B ≫ eqToHom (swapObj_even hn A B)) ⊗ₘ
          (braidPow n C D ≫ eqToHom (swapObj_even hn C D))) ≫
        eqToHom (obj4_vec A B C D).symm := by
  have heq : (fun i ↦ ![A, B, C, D] ((1 : Equiv.Perm (Fin 4)) i)) = ![A, B, C, D] := by
    ext i; rfl
  have hp0 := permHom_zpow_even _ (BraidGroup.permHom_sigma 0)
    (BraidGroup.transposition_mul_self 0) hn
  have hp2 := permHom_zpow_even _ (BraidGroup.permHom_sigma 2)
    (BraidGroup.transposition_mul_self 2) hn
  have h1 : act4 V (BraidGroup.sigma (n := 4) 0 ^ n) hp0 ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        ((braidPow n A B ≫ eqToHom (swapObj_even hn A B)) ▷ (C ⊗ D)) ≫
        eqToHom (by rw [heq, obj4_vec]) :=
    (act4_s0_even V hn A B C D).trans (comp_eqToHom_congr (V := V) rfl _ _ _ _)
  have h2_aux : ∀ {Z : Fin 4 → V} (hZ : Z = ![A, B, C, D]),
      act4 V (BraidGroup.sigma (n := 4) 2 ^ n) hp2 Z =
        eqToHom (by rw [hZ, obj4_vec]) ≫
          ((A ⊗ B) ◁ (braidPow n C D ≫ eqToHom (swapObj_even hn C D))) ≫
          eqToHom (by
            rw [hZ]
            exact (show (A ⊗ B) ⊗ (C ⊗ D) =
              obj4 (fun i ↦ ![A, B, C, D] ((1 : Equiv.Perm (Fin 4)) i)) from by
                rw [heq]; exact (obj4_vec A B C D).symm)) := by
    intro Z hZ; subst hZ; exact act4_s2_even V hn A B C D
  refine (act4_mul' V (BraidGroup.sigma 0 ^ n) (BraidGroup.sigma 2 ^ n)
    hp0 hp2 (mul_one (1 : Equiv.Perm (Fin 4))) ![A, B, C, D]).trans ?_
  rw [h1, h2_aux heq]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp]
  rw [← tensorHom_def_assoc]
  exact comp_eqToHom_congr (V := V) rfl _ _ _ _

private lemma act4_s0_s2_odd {n : ℤ} (hn : Odd n) (A B C D : V) :
    act4 V (BraidGroup.sigma (n := 4) 0 ^ n * BraidGroup.sigma 2 ^ n)
      (by rw [map_mul, permHom_zpow_odd _ (BraidGroup.permHom_sigma 0)
          (BraidGroup.transposition_mul_self 0) hn,
        permHom_zpow_odd _ (BraidGroup.permHom_sigma 2)
          (BraidGroup.transposition_mul_self 2) hn]) ![A, B, C, D] =
      eqToHom (obj4_vec A B C D) ≫
        ((braidPow n A B ≫ eqToHom (swapObj_odd hn A B)) ⊗ₘ
          (braidPow n C D ≫ eqToHom (swapObj_odd hn C D))) ≫
        eqToHom (by
          rw [obj4_apply]
          simp only [Equiv.Perm.mul_apply, trans0_eval, trans2_eval]; rfl) := by
  have ht0 : (fun i ↦ ![A, B, C, D] (BraidGroup.transposition (n := 4) 0 i)) =
      ![B, A, C, D] := by
    ext i; simp only [trans0_eval]; fin_cases i <;> rfl
  have hcast : ∀ {X : Fin 4 → V} (hX : X = ![B, A, C, D]),
      act4 V (BraidGroup.sigma (n := 4) 2 ^ n)
        (permHom_zpow_odd _ (BraidGroup.permHom_sigma 2)
          (BraidGroup.transposition_mul_self 2) hn) X =
        eqToHom (by rw [hX, obj4_vec]) ≫
          ((B ⊗ A) ◁ (braidPow n C D ≫ eqToHom (swapObj_odd hn C D))) ≫
          eqToHom (by rw [hX]; exact (perm_trans2 V B A C D).symm) := by
    intro X hX; subst hX; exact act4_s2_odd V hn B A C D
  rw [act4_mul V (BraidGroup.sigma 0 ^ n) (BraidGroup.sigma 2 ^ n)
      (permHom_zpow_odd _ (BraidGroup.permHom_sigma 0) (BraidGroup.transposition_mul_self 0) hn)
      (permHom_zpow_odd _ (BraidGroup.permHom_sigma 2) (BraidGroup.transposition_mul_self 2) hn)
      ![A, B, C, D],
    act4_s0_odd V hn A B C D, hcast ht0]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp]
  rw [← tensorHom_def_assoc]

private lemma act4_s0_s2_from {n : ℤ} {p : Equiv.Perm (Fin 4)}
    (hp : BraidGroup.permHom 4 (BraidGroup.sigma 0 ^ n * BraidGroup.sigma 2 ^ n) = p)
    {X : Fin 4 → V} (A B C D : V) (hX : X = ![A, B, C, D]) :
    act4 V (BraidGroup.sigma 0 ^ n * BraidGroup.sigma 2 ^ n) hp X =
      if hn : n % 2 = 0 then
        eqToHom (by rw [hX, obj4_vec]) ≫
          ((braidPow n A B ≫ eqToHom (swapObj_even (Int.even_iff.mpr hn) A B)) ⊗ₘ
            (braidPow n C D ≫ eqToHom (swapObj_even (Int.even_iff.mpr hn) C D))) ≫
          eqToHom (by
            subst hX
            have hne := Int.even_iff.mpr hn
            have hp1 : p = 1 := hp.symm.trans (by
              rw [map_mul, permHom_zpow_even _ (BraidGroup.permHom_sigma 0)
                  (BraidGroup.transposition_mul_self 0) hne,
                permHom_zpow_even _ (BraidGroup.permHom_sigma 2)
                  (BraidGroup.transposition_mul_self 2) hne, mul_one])
            subst hp1; rw [obj4_apply]; simp [Equiv.Perm.one_apply])
      else
        have hno : Odd n := Int.not_even_iff_odd.mp fun he ↦ hn (Int.even_iff.mp he)
        eqToHom (by rw [hX, obj4_vec]) ≫
          ((braidPow n A B ≫ eqToHom (swapObj_odd hno A B)) ⊗ₘ
            (braidPow n C D ≫ eqToHom (swapObj_odd hno C D))) ≫
          eqToHom (by
            subst hX
            have hp1 : p = BraidGroup.transposition 0 * BraidGroup.transposition 2 :=
              hp.symm.trans (by
                rw [map_mul, permHom_zpow_odd _ (BraidGroup.permHom_sigma 0)
                    (BraidGroup.transposition_mul_self 0) hno,
                  permHom_zpow_odd _ (BraidGroup.permHom_sigma 2)
                    (BraidGroup.transposition_mul_self 2) hno])
            subst hp1; rw [obj4_apply]
            simp only [Equiv.Perm.mul_apply, trans0_eval, trans2_eval]; rfl) := by
  subst hX
  split_ifs with hn
  · have hne := Int.even_iff.mpr hn
    have hp1 : p = 1 := hp.symm.trans (by
      rw [map_mul, permHom_zpow_even _ (BraidGroup.permHom_sigma 0)
          (BraidGroup.transposition_mul_self 0) hne,
        permHom_zpow_even _ (BraidGroup.permHom_sigma 2)
          (BraidGroup.transposition_mul_self 2) hne, mul_one])
    subst hp1
    exact act4_s0_s2_even V hne A B C D
  · have hno := Int.not_even_iff_odd.mp fun he ↦ hn (Int.even_iff.mp he)
    have hp1 : p = BraidGroup.transposition 0 * BraidGroup.transposition 2 :=
      hp.symm.trans (by
        rw [map_mul, permHom_zpow_odd _ (BraidGroup.permHom_sigma 0)
            (BraidGroup.transposition_mul_self 0) hno,
          permHom_zpow_odd _ (BraidGroup.permHom_sigma 2)
            (BraidGroup.transposition_mul_self 2) hno])
    subst hp1
    exact act4_s0_s2_odd V hno A B C D

private lemma act4_rotDelta2_pow_from {n : ℤ} {p : Equiv.Perm (Fin 4)}
    (hp : BraidGroup.permHom 4 (rotDelta2 ^ n) = p) {X : Fin 4 → V} (A B C D : V)
    (hX : X = ![A, B, C, D]) :
    act4 V (rotDelta2 ^ n) hp X =
      if hn : n % 2 = 0 then
        eqToHom (by rw [hX, obj4_vec]) ≫
          braidPow n (A ⊗ B) (C ⊗ D) ≫
          eqToHom (swapObj_even (Int.even_iff.mpr hn) (A ⊗ B) (C ⊗ D)) ≫
          eqToHom (by
            subst hX
            have hne := Int.even_iff.mpr hn
            have hp1 : p = 1 := hp.symm.trans
              (permHom_zpow_even _ permHom_rotDelta2 permDelta2_sq hne)
            subst hp1; rw [obj4_apply]; simp [Equiv.Perm.one_apply])
      else
        eqToHom (by rw [hX, obj4_vec]) ≫
          braidPow n (A ⊗ B) (C ⊗ D) ≫
          eqToHom (swapObj_odd (Int.not_even_iff_odd.mp fun he ↦ hn (Int.even_iff.mp he))
            (A ⊗ B) (C ⊗ D)) ≫
          eqToHom (by
            subst hX
            have hno := Int.not_even_iff_odd.mp fun he ↦ hn (Int.even_iff.mp he)
            have hp1 : p = permDelta2 := hp.symm.trans
              (permHom_zpow_odd _ permHom_rotDelta2 permDelta2_sq hno)
            subst hp1; exact (perm_delta2 V A B C D).symm) := by
  subst hX
  split_ifs with hn
  · have hne := Int.even_iff.mpr hn
    have hp1 : p = 1 := hp.symm.trans (permHom_zpow_even _ permHom_rotDelta2 permDelta2_sq hne)
    subst hp1
    exact act4_rotDelta2_even V hne A B C D
  · have hno := Int.not_even_iff_odd.mp fun he ↦ hn (Int.even_iff.mp he)
    have hp1 : p = permDelta2 := hp.symm.trans
      (permHom_zpow_odd _ permHom_rotDelta2 permDelta2_sq hno)
    subst hp1
    exact act4_rotDelta2_odd V hno A B C D

private lemma braidInputHom_eq_act4_p (γ : BraidGroup 4) {p : Equiv.Perm (Fin 4)}
    (hp : BraidGroup.permHom 4 γ = p) (X Y : Fin 4 → V)
    (hY : Y = fun i ↦ X ((BraidGroup.permHom 4 γ)⁻¹ i)) :
    braidInputHom V γ X =
      eqToHom (congrArg obj4 hY.symm) ≫
        act4 V γ hp Y ≫
        eqToHom (congrArg obj4 (funext fun i ↦ by
          rw [hY, ← hp]; exact congrArg X ((BraidGroup.permHom 4 γ).symm_apply_apply i))) := by
  subst hp; subst hY
  rw [braidInputHom_def]; dsimp only [act4]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans]

private lemma braidLHS_rhs_congr {k l : ℤ} {A B C D Z U : V}
    {AB₀ CD₀ AB' CD' : V} (hAB : AB₀ = AB') (hCD : CD₀ = CD')
    (h1 h1' : U = (A ⊗ B) ⊗ (C ⊗ D))
    (sAB : swapObj l A B = AB₀) (sAB' : swapObj l A B = AB')
    (sCD : swapObj l C D = CD₀) (sCD' : swapObj l C D = CD')
    (sK : swapObj k AB₀ CD₀ = Z) (sK' : swapObj k AB' CD' = Z) :
    eqToHom h1' ≫
        ((braidPow l A B ≫ eqToHom sAB') ⊗ₘ (braidPow l C D ≫ eqToHom sCD')) ≫
        braidPow k AB' CD' ≫ eqToHom sK' =
      eqToHom h1 ≫
        ((braidPow l A B ≫ eqToHom sAB) ⊗ₘ (braidPow l C D ≫ eqToHom sCD)) ≫
        braidPow k AB₀ CD₀ ≫ eqToHom sK := by
  subst hAB hCD
  rw [Subsingleton.elim h1' h1, Subsingleton.elim sAB' sAB, Subsingleton.elim sCD' sCD,
    Subsingleton.elim sK' sK]

private lemma braidRHS_rhs_congr {k l : ℤ} {A B C D Z U : V}
    {AC₀ BD₀ AC' BD' : V} (hAC : AC₀ = AC') (hBD : BD₀ = BD')
    (h1 h1' : U = (A ⊗ B) ⊗ (C ⊗ D))
    (sAC : swapObj k A C = AC₀) (sAC' : swapObj k A C = AC')
    (sBD : swapObj k B D = BD₀) (sBD' : swapObj k B D = BD')
    (sL : swapObj l AC₀ BD₀ = Z) (sL' : swapObj l AC' BD' = Z) :
    eqToHom h1' ≫ tensorμ A B C D ≫
        ((braidPow k A C ≫ eqToHom sAC') ⊗ₘ (braidPow k B D ≫ eqToHom sBD')) ≫
        braidPow l AC' BD' ≫ eqToHom sL' =
      eqToHom h1 ≫ tensorμ A B C D ≫
        ((braidPow k A C ≫ eqToHom sAC) ⊗ₘ (braidPow k B D ≫ eqToHom sBD)) ≫
        braidPow l AC₀ BD₀ ≫ eqToHom sL := by
  subst hAC hBD
  rw [Subsingleton.elim h1' h1, Subsingleton.elim sAC' sAC, Subsingleton.elim sBD' sBD,
    Subsingleton.elim sL' sL]

/-- Parity-uniform evaluation of `braidInputHom V (rotLHS k l) X`: expresses `braidInputHom`
on `X` (up to `eqToHom` on domain and codomain) as `(braidPow l ⊗ₘ braidPow l) ≫ braidPow k`
evaluated on `Y = ![A, B, C, D]`. -/
theorem braidInputHom_rotLHS_eval (k l : ℤ) (X : Fin 4 → V) (A B C D : V)
    (hY : (fun i ↦ X ((BraidGroup.permHom 4 (rotLHS k l))⁻¹ i)) = ![A, B, C, D]) :
    let AB := if l % 2 = 0 then A ⊗ B else B ⊗ A
    let CD := if l % 2 = 0 then C ⊗ D else D ⊗ C
    let sAB : swapObj l A B = AB := by
      by_cases hl : l % 2 = 0
      · exact (swapObj_even (Int.even_iff.mpr hl) A B).trans (by simp [AB, hl])
      · have hlo : Odd l := Int.not_even_iff_odd.mp fun he ↦ hl (Int.even_iff.mp he)
        exact (swapObj_odd hlo A B).trans (by simp [AB, hl])
    let sCD : swapObj l C D = CD := by
      by_cases hl : l % 2 = 0
      · exact (swapObj_even (Int.even_iff.mpr hl) C D).trans (by simp [CD, hl])
      · have hlo : Odd l := Int.not_even_iff_odd.mp fun he ↦ hl (Int.even_iff.mp he)
        exact (swapObj_odd hlo C D).trans (by simp [CD, hl])
    let sK : swapObj k AB CD = if k % 2 = 0 then AB ⊗ CD else CD ⊗ AB := by
      rw [swapObj_apply]
    braidInputHom V (rotLHS k l) X =
      eqToHom (by rw [hY, obj4_vec]) ≫
        ((braidPow l A B ≫ eqToHom sAB) ⊗ₘ (braidPow l C D ≫ eqToHom sCD)) ≫
        braidPow k AB CD ≫ eqToHom sK ≫
        eqToHom (by
          have hp := permHom_rotLHS_eq k l
          have hX : X = fun i ↦ ![A, B, C, D] ((BraidGroup.permHom 4 (rotLHS k l)) i) := by
            ext i; rw [← hY]
            exact congrArg X ((BraidGroup.permHom 4 (rotLHS k l)).symm_apply_apply i).symm
          rw [hX, hp]
          by_cases hk : k % 2 = 0 <;> by_cases hl : l % 2 = 0 <;>
            simp only [AB, CD, hk, hl, ↓reduceIte, mul_one, one_mul, obj4_apply,
              Equiv.Perm.one_apply, Equiv.Perm.mul_apply, trans0_eval, trans2_eval,
              permDelta2_eval] <;> rfl) := by
  intro AB CD sAB sCD sK
  have hp02 : BraidGroup.permHom 4 (BraidGroup.sigma (n := 4) 0 ^ l * BraidGroup.sigma 2 ^ l) =
      if l % 2 = 0 then 1 else BraidGroup.transposition 0 * BraidGroup.transposition 2 := by
    rw [map_mul, permHom_zpow_of_sq_one _ (BraidGroup.permHom_sigma 0)
        (BraidGroup.transposition_mul_self 0),
      permHom_zpow_of_sq_one _ (BraidGroup.permHom_sigma 2)
        (BraidGroup.transposition_mul_self 2)]
    split_ifs <;> simp [mul_one]
  have hpK : BraidGroup.permHom 4 (rotDelta2 ^ k) =
      if k % 2 = 0 then 1 else permDelta2 :=
    permHom_zpow_of_sq_one _ permHom_rotDelta2 permDelta2_sq k
  have hpLHS := permHom_rotLHS_eq k l
  rw [braidInputHom_eq_act4_p V (rotLHS k l) hpLHS X _ hY.symm]
  change _ = _ ≫ ((braidPow l A B ≫ eqToHom sAB) ⊗ₘ (braidPow l C D ≫ eqToHom sCD)) ≫ _
  have hmul := act4_mul V (BraidGroup.sigma 0 ^ l * BraidGroup.sigma 2 ^ l) (rotDelta2 ^ k)
    hp02 hpK ![A, B, C, D]
  have hcongr := act4_congr V (rotLHS_def k l)
    hpLHS (by rw [map_mul, hp02, hpK]) ![A, B, C, D]
  rw [hcongr, hmul, act4_s0_s2_from V hp02 A B C D rfl]
  by_cases hl : l % 2 = 0
  · have hZ : (fun i ↦ ![A, B, C, D] ((if l % 2 = 0 then (1 : Equiv.Perm (Fin 4))
        else BraidGroup.transposition 0 * BraidGroup.transposition 2) i)) = ![A, B, C, D] := by
      simp only [hl, ↓reduceIte]; ext i; simp [Equiv.Perm.one_apply]
    rw [dite_eq_left hl, act4_rotDelta2_pow_from V hpK A B C D hZ]
    have hAB : AB = A ⊗ B := ite_eq_left hl
    have hCD : CD = C ⊗ D := ite_eq_left hl
    by_cases hk : k % 2 = 0
    · rw [dite_eq_left hk]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
      exact braidLHS_rhs_congr V hAB hCD _ _ sAB _ sCD _ _ _
    · rw [dite_eq_right hk]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
      exact braidLHS_rhs_congr V hAB hCD _ _ sAB _ sCD _ _ _
  · have hZ : (fun i ↦ ![A, B, C, D] ((if l % 2 = 0 then (1 : Equiv.Perm (Fin 4))
        else BraidGroup.transposition 0 * BraidGroup.transposition 2) i)) = ![B, A, D, C] := by
      simp only [hl, ↓reduceIte]; ext i
      simp only [Equiv.Perm.mul_apply, trans0_eval, trans2_eval]
      fin_cases i <;> rfl
    rw [dite_eq_right hl, act4_rotDelta2_pow_from V hpK B A D C hZ]
    have hAB : AB = B ⊗ A := ite_eq_right hl
    have hCD : CD = D ⊗ C := ite_eq_right hl
    by_cases hk : k % 2 = 0
    · rw [dite_eq_left hk]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
      exact braidLHS_rhs_congr V hAB hCD _ _ sAB _ sCD _ _ _
    · rw [dite_eq_right hk]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
      exact braidLHS_rhs_congr V hAB hCD _ _ sAB _ sCD _ _ _

/-- Parity-uniform evaluation of `braidInputHom V (rotRHS k l) X ≫ tensorμ (X 0) (X 1) (X 2) (X 3)`:
since `rotRHS k l * σ₁ = σ₁ σ₀^k σ₂^k Δ₂^l`, composing `braidInputHom V (rotRHS k l) X` with the
interchange crossing `tensorμ` equals `tensorμ ≫ (braidPow k ⊗ₘ braidPow k) ≫ braidPow l` on `Y`. -/
theorem braidInputHom_rotRHS_comp_tensorμ (k l : ℤ) (X : Fin 4 → V) (A B C D : V)
    (hY : (fun i ↦ X ((BraidGroup.permHom 4 (rotRHS k l))⁻¹ i)) = ![A, B, C, D]) :
    let AC := if k % 2 = 0 then A ⊗ C else C ⊗ A
    let BD := if k % 2 = 0 then B ⊗ D else D ⊗ B
    let sAC : swapObj k A C = AC := by
      by_cases hk : k % 2 = 0
      · exact (swapObj_even (Int.even_iff.mpr hk) A C).trans (by simp [AC, hk])
      · have hko : Odd k := Int.not_even_iff_odd.mp fun he ↦ hk (Int.even_iff.mp he)
        exact (swapObj_odd hko A C).trans (by simp [AC, hk])
    let sBD : swapObj k B D = BD := by
      by_cases hk : k % 2 = 0
      · exact (swapObj_even (Int.even_iff.mpr hk) B D).trans (by simp [BD, hk])
      · have hko : Odd k := Int.not_even_iff_odd.mp fun he ↦ hk (Int.even_iff.mp he)
        exact (swapObj_odd hko B D).trans (by simp [BD, hk])
    let sL : swapObj l AC BD = if l % 2 = 0 then AC ⊗ BD else BD ⊗ AC := by
      rw [swapObj_apply]
    braidInputHom V (rotRHS k l) X ≫ eqToHom (obj4_apply X) ≫
        tensorμ (X 0) (X 1) (X 2) (X 3) =
      eqToHom (by rw [hY, obj4_vec]) ≫
        tensorμ A B C D ≫
        ((braidPow k A C ≫ eqToHom sAC) ⊗ₘ (braidPow k B D ≫ eqToHom sBD)) ≫
        braidPow l AC BD ≫ eqToHom sL ≫
        eqToHom (by
          have hX : X = fun i ↦ ![A, B, C, D] ((BraidGroup.permHom 4 (rotRHS k l)) i) := by
            ext i; rw [← hY]
            exact congrArg X ((BraidGroup.permHom 4 (rotRHS k l)).symm_apply_apply i).symm
          rw [hX, ← permHom_rotLHS_eq_rotRHS k l, permHom_rotLHS_eq k l]
          by_cases hk : k % 2 = 0 <;> by_cases hl : l % 2 = 0 <;>
            simp only [AC, BD, hk, hl, ↓reduceIte, mul_one, one_mul,
              Equiv.Perm.one_apply, Equiv.Perm.mul_apply, trans0_eval, trans2_eval,
              permDelta2_eval] <;> rfl) := by
  intro AC BD sAC sBD sL
  let pR := BraidGroup.permHom 4 (rotRHS k l)
  let t1 := BraidGroup.transposition (n := 4) 1
  have hX : (fun i ↦ ![A, B, C, D] (pR i)) = X := by
    ext i; rw [← hY]; exact congrArg X (pR.symm_apply_apply i)
  have hX_vec : (fun i ↦ ![A, B, C, D] (pR i)) = ![X 0, X 1, X 2, X 3] := by
    ext i; rw [congrFun hX i]; fin_cases i <;> rfl
  have hp02 : BraidGroup.permHom 4 (BraidGroup.sigma (n := 4) 0 ^ k * BraidGroup.sigma 2 ^ k) =
      if k % 2 = 0 then 1 else BraidGroup.transposition 0 * BraidGroup.transposition 2 := by
    rw [map_mul, permHom_zpow_of_sq_one _ (BraidGroup.permHom_sigma 0)
        (BraidGroup.transposition_mul_self 0),
      permHom_zpow_of_sq_one _ (BraidGroup.permHom_sigma 2)
        (BraidGroup.transposition_mul_self 2)]
    split_ifs <;> simp [mul_one]
  have hpL : BraidGroup.permHom 4 (rotDelta2 ^ l) = if l % 2 = 0 then 1 else permDelta2 :=
    permHom_zpow_of_sq_one _ permHom_rotDelta2 permDelta2_sq l
  have hp102 : BraidGroup.permHom 4
      (BraidGroup.sigma (n := 4) 1 * (BraidGroup.sigma 0 ^ k * BraidGroup.sigma 2 ^ k)) =
      t1 * (if k % 2 = 0 then 1 else BraidGroup.transposition 0 * BraidGroup.transposition 2) := by
    rw [map_mul, BraidGroup.permHom_sigma, hp02]
  have hpR1 : pR * t1 =
      (t1 * (if k % 2 = 0 then 1 else BraidGroup.transposition 0 * BraidGroup.transposition 2)) *
        (if l % 2 = 0 then 1 else permDelta2) := by
    conv_lhs =>
      dsimp only [pR, t1]
      rw [← BraidGroup.permHom_sigma (n := 4) 1, ← map_mul, rotRHS_mul_s1, map_mul, hp102, hpL]
  have hpR1_hom : BraidGroup.permHom 4 (rotRHS k l * BraidGroup.sigma 1) =
      (t1 * (if k % 2 = 0 then 1 else BraidGroup.transposition 0 * BraidGroup.transposition 2)) *
        (if l % 2 = 0 then 1 else permDelta2) := by
    rw [map_mul]; exact (congrArg (· * BraidGroup.permHom 4 (BraidGroup.sigma 1)) rfl).trans
      (by rw [BraidGroup.permHom_sigma]; exact hpR1)
  have hEnd :
      obj4 (fun i ↦ ![A, B, C, D]
        (((t1 * (if k % 2 = 0 then (1 : Equiv.Perm (Fin 4))
            else BraidGroup.transposition 0 * BraidGroup.transposition 2)) *
          (if l % 2 = 0 then 1 else permDelta2)) i)) =
        ((X 0 ⊗ X 2) ⊗ (X 1 ⊗ X 3)) := by
    have h1 : (fun i ↦ ![A, B, C, D]
        (((t1 * (if k % 2 = 0 then (1 : Equiv.Perm (Fin 4))
            else BraidGroup.transposition 0 * BraidGroup.transposition 2)) *
          (if l % 2 = 0 then 1 else permDelta2)) i)) = (fun i ↦ X (t1 i)) := by
      ext i; rw [← hpR1, Equiv.Perm.mul_apply]; exact congrFun hX (t1 i)
    rw [h1, obj4_apply]; dsimp only [t1]; simp only [trans1_eval]; rfl
  have hL_side :
      braidInputHom V (rotRHS k l) X ≫ eqToHom (obj4_apply X) ≫
          tensorμ (X 0) (X 1) (X 2) (X 3) =
        eqToHom (congrArg obj4 hY) ≫
          act4 V (rotRHS k l * BraidGroup.sigma 1) hpR1_hom ![A, B, C, D] ≫
          eqToHom hEnd := by
    rw [braidInputHom_eq_act4_p V (rotRHS k l)
        (rfl : BraidGroup.permHom 4 (rotRHS k l) = pR) X _ hY.symm,
      act4_mul' V (rotRHS k l) (BraidGroup.sigma 1) rfl (BraidGroup.permHom_sigma 1) hpR1
        ![A, B, C, D]]
    have hact1 : eqToHom (congrArg obj4 (funext fun i ↦ congrFun hX i)) ≫
          eqToHom (obj4_apply X) ≫ tensorμ (X 0) (X 1) (X 2) (X 3) =
        act4 V (BraidGroup.sigma 1) (BraidGroup.permHom_sigma 1)
            (fun i ↦ ![A, B, C, D] (pR i)) ≫
          eqToHom (congrArg obj4 (funext fun i ↦
            congrArg ![A, B, C, D] (by rw [← hpR1]; exact (Equiv.Perm.mul_apply pR t1 i).symm))) ≫
          eqToHom hEnd := by
      rw [act4_s1_from V (X 0) (X 1) (X 2) (X 3) hX_vec]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    simp only [Category.assoc] at hact1 ⊢
    rw [hact1]
  have hcongr := act4_congr V (rotRHS_mul_s1 k l) hpR1_hom
    (by rw [map_mul, hp102, hpL]) ![A, B, C, D]
  rw [hL_side, hcongr,
    act4_mul V (BraidGroup.sigma 1 * (BraidGroup.sigma 0 ^ k * BraidGroup.sigma 2 ^ k))
      (rotDelta2 ^ l) hp102 hpL ![A, B, C, D],
    act4_mul V (BraidGroup.sigma 1) (BraidGroup.sigma 0 ^ k * BraidGroup.sigma 2 ^ k)
      (BraidGroup.permHom_sigma 1) hp02 ![A, B, C, D]]
  have ht1 : (fun i ↦ ![A, B, C, D] (t1 i)) = ![A, C, B, D] := by
    ext i; simp only [t1, trans1_eval]; fin_cases i <;> rfl
  rw [act4_s1_from V A B C D rfl, act4_s0_s2_from V hp02 A C B D ht1]
  by_cases hk : k % 2 = 0
  · have hZ : (fun i ↦ ![A, B, C, D] ((t1 * (if k % 2 = 0 then (1 : Equiv.Perm (Fin 4))
        else BraidGroup.transposition 0 * BraidGroup.transposition 2)) i)) = ![A, C, B, D] := by
      simp only [hk, ↓reduceIte, mul_one]; exact ht1
    rw [dite_eq_left hk, act4_rotDelta2_pow_from V hpL A C B D hZ]
    have hAC : AC = A ⊗ C := ite_eq_left hk
    have hBD : BD = B ⊗ D := ite_eq_left hk
    by_cases hl : l % 2 = 0
    · rw [dite_eq_left hl]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
      exact braidRHS_rhs_congr V hAC hBD _ _ sAC _ sBD _ _ _
    · rw [dite_eq_right hl]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
      exact braidRHS_rhs_congr V hAC hBD _ _ sAC _ sBD _ _ _
  · have hZ : (fun i ↦ ![A, B, C, D] ((t1 * (if k % 2 = 0 then (1 : Equiv.Perm (Fin 4))
        else BraidGroup.transposition 0 * BraidGroup.transposition 2)) i)) = ![C, A, D, B] := by
      simp only [hk, ↓reduceIte]; ext i
      simp only [t1, Equiv.Perm.mul_apply, trans0_eval, trans1_eval, trans2_eval]
      fin_cases i <;> rfl
    rw [dite_eq_right hk, act4_rotDelta2_pow_from V hpL C A D B hZ]
    have hAC : AC = C ⊗ A := ite_eq_right hk
    have hBD : BD = D ⊗ B := ite_eq_right hk
    by_cases hl : l % 2 = 0
    · rw [dite_eq_left hl]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
      exact braidRHS_rhs_congr V hAC hBD _ _ sAC _ sBD _ _ _
    · rw [dite_eq_right hl]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
      exact braidRHS_rhs_congr V hAC hBD _ _ sAC _ sBD _ _ _

end Act4Eval

end Papers.arxiv_1701_00567
