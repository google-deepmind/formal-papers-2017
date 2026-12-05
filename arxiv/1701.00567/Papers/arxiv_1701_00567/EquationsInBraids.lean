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


public import Papers.arxiv_1701_00567.SelfEnriched
public import Papers.arxiv_1701_00567.ProdCospanBraid
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import Mathlib.Tactic.FinCases

/-!
# Four-Strand Braid Action and Lemma 2.6

Formalizes the four-strand braid action and Lemma 2.6 from Section 2.3 of
Morrison and Penneys (`arXiv:1701.00567v1`), using $\widehat{\mathsf{ProdCospan}}$.

- `Papers.arxiv_1701_00567.obj4`, `Papers.arxiv_1701_00567.BraidedPerm4`, and
  `Papers.arxiv_1701_00567.braidAct4`: the 4-strand braid group action on 4-fold tensor products
  `(X 0 ⊗ X 1) ⊗ (X 2 ⊗ X 3)` in any braided monoidal category `V`.
- `Papers.arxiv_1701_00567.braidSlotObj`, `Papers.arxiv_1701_00567.braidInputHom`, and
  `Papers.arxiv_1701_00567.equationsInBraids`: Lemma 2.6, showing that any two
  4-strand braids with the same underlying permutation that equalize the universal tensor-and-comp
  diagram across all `V` and `C` are equal in `BraidGroup 4`.

## Source correspondence

- `enriched.tex`, Section 2.3 (Lemma 2.6,
  lines 815–912, `arXiv:1701.00567v1`).
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
open TauCeti (BraidGroup)

namespace Papers.arxiv_1701_00567

universe v w u u₁

section LocalBraidHelpers

private lemma braiding_unit_left_inv {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] (X : V) : (β_ (𝟙_ V) X).inv = (ρ_ X).hom ≫ (λ_ X).inv := by
  rw [← Category.comp_id (β_ (𝟙_ V) X).inv, Iso.inv_comp_eq, braiding_tensorUnit_left]; simp

private lemma braiding_inv_eqToHom_conj_left {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] {X X' Y : V} (h : X = X') :
    (β_ Y X).inv = (eqToHom h ▷ Y) ≫ (β_ Y X').inv ≫ (Y ◁ eqToHom h.symm) := by subst h; simp

private lemma braiding_inv_eqToHom_conj_right {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] {X Y Y' : V} (h : Y = Y') :
    (β_ Y X).inv = (X ◁ eqToHom h) ≫ (β_ Y' X).inv ≫ (eqToHom h.symm ▷ X) := by subst h; simp

private lemma strict_braiding_unit_right_inv {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] [IsStrictMonoidal V] (X : V) :
    (β_ (𝟙_ V) X).inv =
      eqToHom ((IsStrictMonoidal.tensorObj_tensorUnit X).trans
        (IsStrictMonoidal.tensorUnit_tensorObj X).symm) := by
  rw [braiding_unit_left_inv, IsStrictMonoidal.rightUnitor_hom_eq,
    IsStrictMonoidal.leftUnitor_inv_eq, eqToHom_trans]

private lemma eqToHom_whiskerLeft {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {X Y Y' : V} (h : Y = Y') : X ◁ eqToHom h = eqToHom (congrArg (X ⊗ ·) h) := by cases h; simp

end LocalBraidHelpers

/-! ### 3. Four-Strand Braid Action and Lemma 2.6 -/

section BraidedActionAndEquations

/-- Four-fold parenthesized tensor product `(X 0 ⊗ X 1) ⊗ (X 2 ⊗ X 3)` in `V`. -/
@[expose] def obj4 {V : Type v} [Category.{w} V] [MonoidalCategory V] (X : Fin 4 → V) : V :=
  (X 0 ⊗ X 1) ⊗ (X 2 ⊗ X 3)

theorem obj4_def {V : Type v} [Category.{w} V] [MonoidalCategory V] :
    @obj4 V _ _ = fun X ↦ (X 0 ⊗ X 1) ⊗ (X 2 ⊗ X 3) := rfl

@[simp] theorem obj4_apply {V : Type v} [Category.{w} V] [MonoidalCategory V] (X : Fin 4 → V) :
    obj4 X = (X 0 ⊗ X 1) ⊗ (X 2 ⊗ X 3) := rfl

/-- Element of the 4-strand braid action on 4-fold tensor products `obj4 X` in `V`. -/
structure BraidedPerm4 (V : Type v) [Category.{w} V] [MonoidalCategory V] where
  /-- Underlying permutation of the four slots `Fin 4`. -/
  perm : Equiv.Perm (Fin 4)
  /-- Coherence/braiding isomorphism `obj4 X ≅ obj4 (fun i ↦ X (perm i))`. -/
  hom : ∀ X : Fin 4 → V, obj4 X ≅ obj4 (fun i ↦ X (perm i))

@[ext (iff := false)]
theorem BraidedPerm4.ext {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {a b : BraidedPerm4 V} (hp : a.perm = b.perm)
    (hh : ∀ X : Fin 4 → V, (a.hom X).hom ≫
      eqToHom (congrArg (fun p : Equiv.Perm (Fin 4) ↦ obj4 (fun i ↦ X (p i))) hp) =
      (b.hom X).hom) : a = b := by
  rcases a with ⟨pa, ha⟩; rcases b with ⟨pb, hb⟩
  change pa = pb at hp; subst hp; congr; funext X; apply Iso.ext
  have hX := hh X
  change (ha X).hom ≫ eqToHom (congrArg _ rfl) = (hb X).hom at hX
  simpa only [eqToHom_refl, Category.comp_id] using hX

private lemma braidedPerm4_hom_cast_assoc {V : Type v} [Category.{w} V] [MonoidalCategory V]
    (a : BraidedPerm4 V) {X Y : Fin 4 → V} {Z : V} (h : X = Y)
    (g : obj4 (fun i ↦ Y (a.perm i)) ⟶ Z) :
    eqToHom (congrArg obj4 h) ≫ (a.hom Y).hom ≫ g =
      (a.hom X).hom ≫ eqToHom (congrArg obj4 (funext fun i ↦ congrArg (· (a.perm i)) h)) ≫ g := by
  subst h; simp only [eqToHom_refl, Category.id_comp]

namespace BraidedPerm4

/-- Composition/multiplication of 4-strand braided permutations. -/
@[expose] noncomputable def mul {V : Type v} [Category.{w} V] [MonoidalCategory V]
    (a b : BraidedPerm4 V) : BraidedPerm4 V where
  perm := a.perm * b.perm
  hom X := a.hom X ≪≫ b.hom (fun i ↦ X (a.perm i)) ≪≫
    eqToIso (congrArg obj4 (funext fun i ↦ congrArg X (Equiv.Perm.mul_apply a.perm b.perm i).symm))

/-- Identity 4-strand braided permutation. -/
@[expose] noncomputable def one {V : Type v} [Category.{w} V] [MonoidalCategory V] :
    BraidedPerm4 V where
  perm := 1
  hom X := eqToIso (congrArg obj4 (funext fun i ↦ congrArg X (Equiv.Perm.one_apply i).symm))

/-- Inverse of a 4-strand braided permutation. -/
@[expose] noncomputable def inv {V : Type v} [Category.{w} V] [MonoidalCategory V]
    (a : BraidedPerm4 V) : BraidedPerm4 V where
  perm := a.perm⁻¹
  hom X :=
    eqToIso (congrArg obj4 (funext fun i ↦ congrArg X (a.perm.symm_apply_apply i).symm)) ≪≫
      (a.hom (fun i ↦ X (a.perm⁻¹ i))).symm

end BraidedPerm4

private lemma mul_assoc_aux {V : Type v} [Category.{w} V] [MonoidalCategory V]
    (a b c : BraidedPerm4 V) :
    BraidedPerm4.mul (BraidedPerm4.mul a b) c = BraidedPerm4.mul a (BraidedPerm4.mul b c) := by
  dsimp only [BraidedPerm4.mul]
  refine BraidedPerm4.ext (mul_assoc a.perm b.perm c.perm) fun X ↦ ?_
  dsimp only [Iso.trans_hom, eqToIso.hom]; simp only [Category.assoc]
  rw [braidedPerm4_hom_cast_assoc c
    (funext fun i ↦ congrArg X (Equiv.Perm.mul_apply a.perm b.perm i).symm)]
  simp only [eqToHom_trans]

private lemma one_mul_aux {V : Type v} [Category.{w} V] [MonoidalCategory V] (a : BraidedPerm4 V) :
    BraidedPerm4.mul BraidedPerm4.one a = a := by
  dsimp only [BraidedPerm4.mul, BraidedPerm4.one]
  refine BraidedPerm4.ext (one_mul a.perm) fun X ↦ ?_
  dsimp only [Iso.trans_hom, eqToIso.hom]; simp only [Category.assoc]
  rw [braidedPerm4_hom_cast_assoc a (funext fun i ↦ congrArg X (Equiv.Perm.one_apply i).symm)]
  simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma mul_one_aux {V : Type v} [Category.{w} V] [MonoidalCategory V] (a : BraidedPerm4 V) :
    BraidedPerm4.mul a BraidedPerm4.one = a := by
  dsimp only [BraidedPerm4.mul, BraidedPerm4.one]
  refine BraidedPerm4.ext (mul_one a.perm) fun X ↦ ?_
  dsimp only [Iso.trans_hom, eqToIso.hom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma inv_mul_cancel_aux {V : Type v} [Category.{w} V] [MonoidalCategory V]
    (a : BraidedPerm4 V) : BraidedPerm4.mul (BraidedPerm4.inv a) a = BraidedPerm4.one := by
  dsimp only [BraidedPerm4.mul, BraidedPerm4.inv, BraidedPerm4.one]
  refine BraidedPerm4.ext (inv_mul_cancel a.perm) fun X ↦ ?_
  dsimp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans]

noncomputable instance instGroupBraidedPerm4 {V : Type v} [Category.{w} V]
    [MonoidalCategory V] : Group (BraidedPerm4 V) where
  mul := BraidedPerm4.mul; one := BraidedPerm4.one; inv := BraidedPerm4.inv
  mul_assoc a b c := by exact mul_assoc_aux a b c
  one_mul a := by exact one_mul_aux a
  mul_one a := by exact mul_one_aux a
  inv_mul_cancel a := by exact inv_mul_cancel_aux a

namespace BraidedPerm4

@[simp] theorem perm_one {V : Type v} [Category.{w} V] [MonoidalCategory V] :
    (1 : BraidedPerm4 V).perm = 1 := rfl
@[simp] theorem perm_mul {V : Type v} [Category.{w} V] [MonoidalCategory V]
    (a b : BraidedPerm4 V) : (a * b).perm = a.perm * b.perm := rfl
@[simp] theorem perm_inv {V : Type v} [Category.{w} V] [MonoidalCategory V]
    (a : BraidedPerm4 V) : a⁻¹.perm = a.perm⁻¹ := rfl
theorem hom_one {V : Type v} [Category.{w} V] [MonoidalCategory V] (X : Fin 4 → V) :
    ((1 : BraidedPerm4 V).hom X).hom =
      eqToHom (congrArg obj4 (funext fun i ↦ congrArg X (Equiv.Perm.one_apply i).symm)) := rfl
theorem hom_mul {V : Type v} [Category.{w} V] [MonoidalCategory V]
    (a b : BraidedPerm4 V) (X : Fin 4 → V) :
    ((a * b).hom X).hom = (a.hom X).hom ≫ (b.hom (fun i ↦ X (a.perm i))).hom ≫
      eqToHom (congrArg obj4 (funext fun i ↦
        congrArg X (Equiv.Perm.mul_apply a.perm b.perm i).symm)) := rfl

end BraidedPerm4

private noncomputable def pureS0 {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] (A B C D : V) : (A ⊗ B) ⊗ (C ⊗ D) ≅ (B ⊗ A) ⊗ (C ⊗ D) :=
  whiskerRightIso (β_ A B) (C ⊗ D)

private noncomputable def pureS1 {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] (A B C D : V) : (A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ C) ⊗ (B ⊗ D) :=
  α_ A B (C ⊗ D) ≪≫
    whiskerLeftIso A ((α_ B C D).symm ≪≫ whiskerRightIso (β_ B C) D ≪≫ α_ C B D) ≪≫
    (α_ A C (B ⊗ D)).symm

private noncomputable def pureS2 {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] (A B C D : V) : (A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ B) ⊗ (D ⊗ C) :=
  whiskerLeftIso (A ⊗ B) (β_ C D)

private lemma eqToHom_pure_assoc {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {G : V → V → V → V → V} (F : ∀ A B C D : V, (A ⊗ B) ⊗ (C ⊗ D) ≅ G A B C D)
    {A A' B B' C C' D D' Z : V} (ha : A = A') (hb : B = B') (hc : C = C') (hd : D = D')
    (h : (A ⊗ B) ⊗ (C ⊗ D) = (A' ⊗ B') ⊗ (C' ⊗ D')) (g : G A' B' C' D' ⟶ Z) :
    eqToHom h ≫ (F A' B' C' D').hom ≫ g =
      (F A B C D).hom ≫ eqToHom (by subst ha hb hc hd; rfl) ≫ g := by
  subst ha hb hc hd; simp

private lemma obj4_eq_of {V : Type v} [Category.{w} V] [MonoidalCategory V] {A B C D : V}
    {Y : Fin 4 → V} (h : A = Y 0 ∧ B = Y 1 ∧ C = Y 2 ∧ D = Y 3) :
    (A ⊗ B) ⊗ (C ⊗ D) = obj4 Y := by rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private lemma trans0_eval {V : Type v} (X : Fin 4 → V) :
    X 1 = X (BraidGroup.transposition 0 0) ∧ X 0 = X (BraidGroup.transposition 0 1) ∧
    X 2 = X (BraidGroup.transposition 0 2) ∧ X 3 = X (BraidGroup.transposition 0 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact congrArg X (Fin.ext (by simp [BraidGroup.val_transposition_apply])).symm

private lemma trans1_eval {V : Type v} (X : Fin 4 → V) :
    X 0 = X (BraidGroup.transposition 1 0) ∧ X 2 = X (BraidGroup.transposition 1 1) ∧
    X 1 = X (BraidGroup.transposition 1 2) ∧ X 3 = X (BraidGroup.transposition 1 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact congrArg X (Fin.ext (by simp [BraidGroup.val_transposition_apply])).symm

private lemma trans2_eval {V : Type v} (X : Fin 4 → V) :
    X 0 = X (BraidGroup.transposition 2 0) ∧ X 1 = X (BraidGroup.transposition 2 1) ∧
    X 3 = X (BraidGroup.transposition 2 2) ∧ X 2 = X (BraidGroup.transposition 2 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact congrArg X (Fin.ext (by simp [BraidGroup.val_transposition_apply])).symm

private noncomputable def sigmaGen {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] : Fin 3 → BraidedPerm4 V
  | ⟨0, _⟩ =>
    { perm := BraidGroup.transposition (n := 4) 0
      hom := fun X ↦ eqToIso (obj4_apply X) ≪≫ pureS0 (X 0) (X 1) (X 2) (X 3) ≪≫
        eqToIso (obj4_eq_of (trans0_eval X)) }
  | ⟨1, _⟩ =>
    { perm := BraidGroup.transposition (n := 4) 1
      hom := fun X ↦ eqToIso (obj4_apply X) ≪≫ pureS1 (X 0) (X 1) (X 2) (X 3) ≪≫
        eqToIso (obj4_eq_of (trans1_eval X)) }
  | ⟨2, _⟩ =>
    { perm := BraidGroup.transposition (n := 4) 2
      hom := fun X ↦ eqToIso (obj4_apply X) ≪≫ pureS2 (X 0) (X 1) (X 2) (X 3) ≪≫
        eqToIso (obj4_eq_of (trans2_eval X)) }

private lemma sigmaGen_perm_0 {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] : (sigmaGen (V := V) 0).perm = BraidGroup.transposition (n := 4) 0 := rfl

private lemma sigmaGen_perm_1 {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] : (sigmaGen (V := V) 1).perm = BraidGroup.transposition (n := 4) 1 := rfl

private lemma sigmaGen_perm_2 {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] : (sigmaGen (V := V) 2).perm = BraidGroup.transposition (n := 4) 2 := rfl

private abbrev permCast {V : Type v} [Category.{w} V] [MonoidalCategory V]
    (X : Fin 4 → V) {p q : Equiv.Perm (Fin 4)} (h : p = q) :
    obj4 (fun i ↦ X (p i)) ⟶ obj4 (fun i ↦ X (q i)) :=
  eqToHom (congrArg obj4 (funext fun i ↦ congrArg X (congrArg (· i) h)))

private lemma sigmaGen_hom_eq {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {p : Equiv.Perm (Fin 4)} {G : V → V → V → V → V}
    (F : ∀ A B C D : V, (A ⊗ B) ⊗ (C ⊗ D) ≅ G A B C D)
    {s : BraidedPerm4 V} (hp : s.perm = p) {X : Fin 4 → V}
    (hY : G (X 0) (X 1) (X 2) (X 3) = obj4 fun i ↦ X (p i))
    (hs : s.hom X = eqToIso (obj4_apply X) ≪≫ F (X 0) (X 1) (X 2) (X 3) ≪≫
      eqToIso (hY.trans (congrArg obj4 (funext fun i ↦ congrArg X (congrArg (· i) hp.symm))))) :
    (s.hom X).hom ≫ permCast X hp =
      eqToHom (obj4_apply X) ≫ (F (X 0) (X 1) (X 2) (X 3)).hom ≫ eqToHom hY := by
  subst p; rw [hs]; dsimp only [Iso.trans_hom, eqToIso.hom, permCast]
  simp only [Category.assoc, eqToHom_trans]

private lemma pureS0_pureS2_comm {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] (A B C D : V) :
    (pureS0 A B C D).hom ≫ (pureS2 B A C D).hom =
      (pureS2 A B C D).hom ≫ (pureS0 A B D C).hom := by
  dsimp only [pureS0, pureS2, whiskerRightIso, whiskerLeftIso]
  exact (whisker_exchange (β_ A B).hom (β_ C D).hom).symm

private lemma pureS0_pureS1_braid {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] (A B C D : V) :
    (pureS0 A B C D).hom ≫ (pureS1 B A C D).hom ≫ (pureS0 B C A D).hom =
      (pureS1 A B C D).hom ≫ (pureS0 A C B D).hom ≫ (pureS1 C A B D).hom := by
  have hl : (pureS0 A B C D).hom ≫ (pureS1 B A C D).hom ≫ (pureS0 B C A D).hom =
      𝟙 _ ⊗≫ ((α_ A B C).inv ≫ (β_ A B).hom ▷ C ≫ (α_ B A C).hom ≫ B ◁ (β_ A C).hom ≫
        (α_ B C A).inv ≫ (β_ B C).hom ▷ A ≫ (α_ C B A).hom) ▷ D ⊗≫ 𝟙 _ := by
    dsimp only [pureS0, pureS1, whiskerRightIso, whiskerLeftIso, Iso.trans_hom, Iso.symm_hom]
    monoidal
  rw [hl, yang_baxter A B C]
  dsimp only [pureS0, pureS1, whiskerRightIso, whiskerLeftIso, Iso.trans_hom, Iso.symm_hom]
  monoidal

private lemma pureS1_pureS2_braid {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] (A B C D : V) :
    (pureS1 A B C D).hom ≫ (pureS2 A C B D).hom ≫ (pureS1 A C D B).hom =
      (pureS2 A B C D).hom ≫ (pureS1 A B D C).hom ≫ (pureS2 A D B C).hom := by
  have hl : (pureS1 A B C D).hom ≫ (pureS2 A C B D).hom ≫ (pureS1 A C D B).hom =
      𝟙 _ ⊗≫ A ◁ ((α_ B C D).inv ≫ (β_ B C).hom ▷ D ≫ (α_ C B D).hom ≫ C ◁ (β_ B D).hom ≫
        (α_ C D B).inv ≫ (β_ C D).hom ▷ B ≫ (α_ D C B).hom) ⊗≫ 𝟙 _ := by
    dsimp only [pureS1, pureS2, whiskerRightIso, whiskerLeftIso, Iso.trans_hom, Iso.symm_hom]
    monoidal
  rw [hl, yang_baxter B C D]
  dsimp only [pureS1, pureS2, whiskerRightIso, whiskerLeftIso, Iso.trans_hom, Iso.symm_hom]
  monoidal

private lemma hom_mul₂_ext {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {a b c d : BraidedPerm4 V} {pa pb pc pd : Equiv.Perm (Fin 4)}
    (ha : a.perm = pa) (hb : b.perm = pb) (hc : c.perm = pc) (hd : d.perm = pd)
    (hp : pa * pb = pc * pd)
    (hh : ∀ X : Fin 4 → V,
      ((a.hom X).hom ≫ permCast X ha) ≫ ((b.hom (fun i ↦ X (pa i))).hom ≫
        permCast (fun i ↦ X (pa i)) hb) ≫ eqToHom (congrArg obj4 (funext fun i ↦ congrArg X
          ((Equiv.Perm.mul_apply pa pb i).symm.trans
            ((congrArg (· i) hp).trans (Equiv.Perm.mul_apply pc pd i))))) =
      ((c.hom X).hom ≫ permCast X hc) ≫ ((d.hom (fun i ↦ X (pc i))).hom ≫
        permCast (fun i ↦ X (pc i)) hd)) : a * b = c * d := by
  subst pa pb pc pd
  change BraidedPerm4.mul a b = BraidedPerm4.mul c d; dsimp only [BraidedPerm4.mul]
  refine BraidedPerm4.ext hp fun X ↦ ?_
  have hX := hh X; simp only [eqToHom_refl, Category.comp_id] at hX
  have hX' := congrArg (· ≫ eqToHom (congrArg obj4 (funext fun i ↦
    congrArg X (Equiv.Perm.mul_apply c.perm d.perm i).symm))) hX
  dsimp only [Iso.trans_hom, eqToIso.hom]
  simp only [Category.assoc, eqToHom_trans] at hX' ⊢; exact hX'

private lemma hom_mul₃_ext {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {a b c d e f : BraidedPerm4 V} {pa pb pc pd pe pf : Equiv.Perm (Fin 4)}
    (ha : a.perm = pa) (hb : b.perm = pb) (hc : c.perm = pc)
    (hd : d.perm = pd) (he : e.perm = pe) (hf : f.perm = pf)
    (hp : pa * pb * pc = pd * pe * pf)
    (hh : ∀ X : Fin 4 → V,
      ((a.hom X).hom ≫ permCast X ha) ≫
        ((b.hom (fun i ↦ X (pa i))).hom ≫ permCast (fun i ↦ X (pa i)) hb) ≫
        ((c.hom (fun i ↦ X (pa (pb i)))).hom ≫ permCast (fun i ↦ X (pa (pb i))) hc) ≫
        eqToHom (congrArg obj4 (funext fun i ↦ congrArg X
          ((Equiv.Perm.mul_apply pa pb (pc i)).symm.trans
            ((Equiv.Perm.mul_apply (pa * pb) pc i).symm.trans ((congrArg (· i) hp).trans
              ((Equiv.Perm.mul_apply (pd * pe) pf i).trans
                (Equiv.Perm.mul_apply pd pe (pf i)))))))) =
      ((d.hom X).hom ≫ permCast X hd) ≫
        ((e.hom (fun i ↦ X (pd i))).hom ≫ permCast (fun i ↦ X (pd i)) he) ≫
        ((f.hom (fun i ↦ X (pd (pe i)))).hom ≫ permCast (fun i ↦ X (pd (pe i))) hf)) :
    a * b * c = d * e * f := by
  subst pa pb pc pd pe pf
  change BraidedPerm4.mul (BraidedPerm4.mul a b) c = BraidedPerm4.mul (BraidedPerm4.mul d e) f
  dsimp only [BraidedPerm4.mul]; refine BraidedPerm4.ext hp fun X ↦ ?_
  have hX := hh X; simp only [eqToHom_refl, Category.comp_id] at hX
  dsimp only [Iso.trans_hom, eqToIso.hom]; simp only [Category.assoc]
  rw [braidedPerm4_hom_cast_assoc c
      (funext fun i ↦ congrArg X (Equiv.Perm.mul_apply a.perm b.perm i).symm),
    braidedPerm4_hom_cast_assoc f
      (funext fun i ↦ congrArg X (Equiv.Perm.mul_apply d.perm e.perm i).symm)]
  have hX' := congrArg (· ≫ eqToHom (congrArg obj4 (funext fun i ↦
    (congrArg X ((Equiv.Perm.mul_apply (d.perm * e.perm) f.perm i).trans
      (Equiv.Perm.mul_apply d.perm e.perm (f.perm i)))).symm))) hX
  simp only [Category.assoc, eqToHom_trans] at hX' ⊢; exact hX'

private lemma sigmaGen_comm {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] {i j : Fin 3} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    sigmaGen (V := V) i * sigmaGen (V := V) j = sigmaGen (V := V) j * sigmaGen (V := V) i := by
  have h02 : sigmaGen (V := V) 0 * sigmaGen (V := V) 2 =
      sigmaGen (V := V) 2 * sigmaGen (V := V) 0 := by
    refine hom_mul₂_ext sigmaGen_perm_0 sigmaGen_perm_2 sigmaGen_perm_2 sigmaGen_perm_0
      (BraidGroup.transposition_mul_transposition_comm (n := 4) (i := 0) (j := 2) (by decide))
      fun X ↦ ?_
    obtain ⟨h00, h01, h02, h03⟩ := trans0_eval X; obtain ⟨h20, h21, h22, h23⟩ := trans2_eval X
    rw [sigmaGen_hom_eq pureS0 sigmaGen_perm_0 (obj4_eq_of (trans0_eval _)) rfl,
      sigmaGen_hom_eq pureS2 sigmaGen_perm_2 (obj4_eq_of (trans2_eval _)) rfl,
      sigmaGen_hom_eq pureS2 sigmaGen_perm_2 (obj4_eq_of (trans2_eval _)) rfl,
      sigmaGen_hom_eq pureS0 sigmaGen_perm_0 (obj4_eq_of (trans0_eval _)) rfl]
    simp only [Category.assoc, eqToHom_trans_assoc]; congr 1
    rw [eqToHom_pure_assoc pureS2 h00 h01 h02 h03, eqToHom_pure_assoc pureS0 h20 h21 h22 h23]
    simp only [← Category.assoc, eqToHom_trans]; congr 1
    exact pureS0_pureS2_comm (X 0) (X 1) (X 2) (X 3)
  fin_cases i <;> fin_cases j <;> simp at h
  · exact h02
  · exact h02.symm

private lemma sigmaGen_braid {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] {i j : Fin 3} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigmaGen (V := V) i * sigmaGen (V := V) j * sigmaGen (V := V) i =
      sigmaGen (V := V) j * sigmaGen (V := V) i * sigmaGen (V := V) j := by
  have h01 : sigmaGen (V := V) 0 * sigmaGen (V := V) 1 * sigmaGen (V := V) 0 =
      sigmaGen (V := V) 1 * sigmaGen (V := V) 0 * sigmaGen (V := V) 1 := by
    refine hom_mul₃_ext sigmaGen_perm_0 sigmaGen_perm_1 sigmaGen_perm_0
      sigmaGen_perm_1 sigmaGen_perm_0 sigmaGen_perm_1
      (BraidGroup.transposition_braid (n := 4) (i := 0) (j := 1) (by decide)) fun X ↦ ?_
    obtain ⟨a0, a1, a2, a3⟩ := trans0_eval X
    obtain ⟨b0, b1, b2, b3⟩ := trans1_eval (fun k ↦ X (BraidGroup.transposition 0 k))
    obtain ⟨c0, c1, c2, c3⟩ := trans1_eval X
    obtain ⟨d0, d1, d2, d3⟩ := trans0_eval (fun k ↦ X (BraidGroup.transposition 1 k))
    rw [sigmaGen_hom_eq pureS0 sigmaGen_perm_0 (obj4_eq_of (trans0_eval _)) rfl,
      sigmaGen_hom_eq pureS1 sigmaGen_perm_1 (obj4_eq_of (trans1_eval _)) rfl,
      sigmaGen_hom_eq pureS0 sigmaGen_perm_0 (obj4_eq_of (trans0_eval _)) rfl,
      sigmaGen_hom_eq pureS1 sigmaGen_perm_1 (obj4_eq_of (trans1_eval _)) rfl,
      sigmaGen_hom_eq pureS0 sigmaGen_perm_0 (obj4_eq_of (trans0_eval _)) rfl,
      sigmaGen_hom_eq pureS1 sigmaGen_perm_1 (obj4_eq_of (trans1_eval _)) rfl]
    simp only [Category.assoc, eqToHom_trans_assoc]; congr 1
    rw [eqToHom_pure_assoc pureS1 a0 a1 a2 a3, eqToHom_pure_assoc pureS0 c0 c1 c2 c3]
    simp only [eqToHom_trans_assoc]
    rw [eqToHom_pure_assoc pureS0 (a0.trans b0) (a2.trans b1) (a1.trans b2) (a3.trans b3),
      eqToHom_pure_assoc pureS1 (c1.trans d0) (c0.trans d1) (c2.trans d2) (c3.trans d3)]
    simp only [← Category.assoc, eqToHom_trans]; congr 1
    simp only [Category.assoc]; exact pureS0_pureS1_braid (X 0) (X 1) (X 2) (X 3)
  have h12 : sigmaGen (V := V) 1 * sigmaGen (V := V) 2 * sigmaGen (V := V) 1 =
      sigmaGen (V := V) 2 * sigmaGen (V := V) 1 * sigmaGen (V := V) 2 := by
    refine hom_mul₃_ext sigmaGen_perm_1 sigmaGen_perm_2 sigmaGen_perm_1
      sigmaGen_perm_2 sigmaGen_perm_1 sigmaGen_perm_2
      (BraidGroup.transposition_braid (n := 4) (i := 1) (j := 2) (by decide)) fun X ↦ ?_
    obtain ⟨a0, a1, a2, a3⟩ := trans1_eval X
    obtain ⟨b0, b1, b2, b3⟩ := trans2_eval (fun k ↦ X (BraidGroup.transposition 1 k))
    obtain ⟨c0, c1, c2, c3⟩ := trans2_eval X
    obtain ⟨d0, d1, d2, d3⟩ := trans1_eval (fun k ↦ X (BraidGroup.transposition 2 k))
    rw [sigmaGen_hom_eq pureS1 sigmaGen_perm_1 (obj4_eq_of (trans1_eval _)) rfl,
      sigmaGen_hom_eq pureS2 sigmaGen_perm_2 (obj4_eq_of (trans2_eval _)) rfl,
      sigmaGen_hom_eq pureS1 sigmaGen_perm_1 (obj4_eq_of (trans1_eval _)) rfl,
      sigmaGen_hom_eq pureS2 sigmaGen_perm_2 (obj4_eq_of (trans2_eval _)) rfl,
      sigmaGen_hom_eq pureS1 sigmaGen_perm_1 (obj4_eq_of (trans1_eval _)) rfl,
      sigmaGen_hom_eq pureS2 sigmaGen_perm_2 (obj4_eq_of (trans2_eval _)) rfl]
    simp only [Category.assoc, eqToHom_trans_assoc]; congr 1
    rw [eqToHom_pure_assoc pureS2 a0 a1 a2 a3, eqToHom_pure_assoc pureS1 c0 c1 c2 c3]
    simp only [eqToHom_trans_assoc]
    rw [eqToHom_pure_assoc pureS1 (a0.trans b0) (a1.trans b1) (a3.trans b2) (a2.trans b3),
      eqToHom_pure_assoc pureS2 (c0.trans d0) (c2.trans d1) (c1.trans d2) (c3.trans d3)]
    simp only [← Category.assoc, eqToHom_trans]; congr 1
    simp only [Category.assoc]; exact pureS1_pureS2_braid (X 0) (X 1) (X 2) (X 3)
  fin_cases i <;> fin_cases j <;> simp at h
  · exact h01
  · exact h01.symm
  · exact h12
  · exact h12.symm

/-- Canonical homomorphism `BraidGroup 4 →* BraidedPerm4 V` on 4-fold tensor products in `V`. -/
noncomputable def braidAct4 (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V] :
    BraidGroup 4 →* BraidedPerm4 V :=
  BraidGroup.lift (sigmaGen (V := V)) sigmaGen_comm sigmaGen_braid

private theorem braidAct4_sigma (V : Type v) [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] (i : Fin 3) : braidAct4 V (BraidGroup.sigma i) = sigmaGen i :=
  BraidGroup.lift_sigma (n := 4) (sigmaGen (V := V)) sigmaGen_comm sigmaGen_braid i

/-- Underlying permutation of `braidAct4 V b` equals `BraidGroup.permHom 4 b`. -/
theorem braidAct4_perm (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (b : BraidGroup 4) : (braidAct4 V b).perm = BraidGroup.permHom 4 b := by
  let permProj : BraidedPerm4 V →* Equiv.Perm (Fin 4) :=
    { toFun := BraidedPerm4.perm, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  refine DFunLike.congr_fun (BraidGroup.hom_ext (f := permProj.comp (braidAct4 V))
    (g := BraidGroup.permHom 4) fun i ↦ ?_) b
  simp only [MonoidHom.comp_apply, permProj, braidAct4_sigma, BraidGroup.permHom_sigma]
  fin_cases i <;> rfl

/-- Definitional equality between `obj4 (fun _ ↦ ProdCospan.of 1)` and `ProdCospan.of 4`. -/
theorem obj4_one_eq :
    obj4 (fun _ : Fin 4 ↦ ProdCospan.of.{v, w} 1) = ProdCospan.of.{v, w} 4 := rfl

private lemma eq_conj_eqToHom_defeq {C : Type u} [Category.{w} C] {X : C}
    (h : X = X) {g f : X ⟶ X} (hgf : g = f) : g = eqToHom h ≫ f ≫ eqToHom h.symm := by
  subst hgf; simp

private lemma eq_conj_eqToHom_of {C : Type u} [Category.{w} C] {X Y : C}
    (h₁ : X = Y) {g : X ⟶ X} {f : Y ⟶ Y} (hgf : f = eqToHom h₁.symm ≫ g ≫ eqToHom h₁) :
    g = eqToHom h₁ ≫ f ≫ eqToHom h₁.symm := by subst h₁; simp [hgf]

private lemma whiskerRight_eqToHom_cast {C : Type u} [Category.{w} C] [MonoidalCategory C]
    {X Y Z Z' : C} (f : X ⟶ Y) (h : Z = Z') :
    f ▷ Z = eqToHom (congrArg (X ⊗ ·) h) ≫ (f ▷ Z') ≫ eqToHom (congrArg (Y ⊗ ·) h.symm) := by
  subst h; simp

private lemma whiskerLeft_eqToHom_cast {C : Type u} [Category.{w} C] [MonoidalCategory C]
    {X X' Y Z : C} (h : X = X') (f : Y ⟶ Z) :
    X ◁ f = eqToHom (congrArg (· ⊗ Y) h) ≫ (X' ◁ f) ≫ eqToHom (congrArg (· ⊗ Z) h.symm) := by
  subst h; simp

private lemma prodCospan_braid11_hom :
    (β_ (ProdCospan.of.{v, w} 1) (ProdCospan.of 1)).hom =
      eqToHom (ProdCospan.of_add 1 1) ≫ braidEnd.{v, w} (BraidGroup.sigma (n := 2) 0) ≫
        eqToHom (ProdCospan.of_add 1 1).symm :=
  eq_conj_eqToHom_defeq (ProdCospan.of_add 1 1) braiding_one_one_hom

private lemma prodCospan_braid11_inv :
    (β_ (ProdCospan.of.{v, w} 1) (ProdCospan.of 1)).inv =
      eqToHom (ProdCospan.of_add 1 1) ≫ braidEnd.{v, w} (BraidGroup.sigma (n := 2) 0)⁻¹ ≫
        eqToHom (ProdCospan.of_add 1 1).symm :=
  eq_conj_eqToHom_defeq (ProdCospan.of_add 1 1) braiding_one_one_inv

private lemma prodCospan_braidEnd_natAdd (n : ℕ) {m : ℕ} (b : BraidGroup (m + 1)) :
    ProdCospan.of.{v, w} n ◁ braidEnd.{v, w} b =
      eqToHom (ProdCospan.of_add n (m + 1)) ≫ braidEnd.{v, w} (BraidGroup.natAdd n b) ≫
        eqToHom (ProdCospan.of_add n (m + 1)).symm :=
  eq_conj_eqToHom_defeq (ProdCospan.of_add n (m + 1)) (braidEnd_natAdd n b)

private lemma prodCospan_braidEnd_castAdd {n : ℕ} (m : ℕ) (b : BraidGroup (n + 1)) :
    braidEnd.{v, w} b ▷ ProdCospan.of.{v, w} m =
      eqToHom ((ProdCospan.of_add (n + 1) m).trans
          (congrArg ProdCospan.of (Nat.add_right_comm n 1 m))) ≫
        braidEnd.{v, w} (BraidGroup.castAdd m b) ≫
        eqToHom ((ProdCospan.of_add (n + 1) m).trans
          (congrArg ProdCospan.of (Nat.add_right_comm n 1 m))).symm :=
  eq_conj_eqToHom_of
    ((ProdCospan.of_add (n + 1) m).trans (congrArg ProdCospan.of (Nat.add_right_comm n 1 m)))
    (braidEnd_castAdd.{v, w} m b)

/-- On `ProdCospan.{v, w}` at `fun _ ↦ ProdCospan.of 1`, `braidAct4` equals `braidEnd`
(modulo `eqToHom` between `obj4 (fun _ ↦ ProdCospan.of 1)` and `ProdCospan.of 4`). -/
theorem braidAct4_prodCospan (b : BraidGroup 4) :
    ((braidAct4 ProdCospan.{v, w} b).hom (fun _ ↦ ProdCospan.of 1)).hom =
      eqToHom obj4_one_eq.{v, w} ≫ braidEnd.{v, w} b ≫ eqToHom obj4_one_eq.{v, w}.symm := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    fin_cases i <;> rw [braidAct4_sigma]
    · dsimp only [sigmaGen, Iso.trans_hom, eqToIso.hom, pureS0, whiskerRightIso]
      rw [prodCospan_braid11_hom, comp_whiskerRight, comp_whiskerRight, eqToHom_whiskerRight,
        eqToHom_whiskerRight, whiskerRight_eqToHom_cast _ (ProdCospan.of_add 1 1),
        prodCospan_braidEnd_castAdd 2 (BraidGroup.sigma (n := 2) 0), BraidGroup.castAdd_sigma,
        show Fin.castAdd 2 (0 : Fin 1) = (0 : Fin 3) from rfl]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]; rfl
    · dsimp only [sigmaGen, Iso.trans_hom, eqToIso.hom, pureS1, whiskerLeftIso, whiskerRightIso,
        Iso.symm_hom]
      simp only [IsStrictMonoidal.associator_hom_eq, IsStrictMonoidal.associator_inv_eq]
      rw [prodCospan_braid11_hom]
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, eqToHom_whiskerRight,
        eqToHom_whiskerLeft]
      rw [prodCospan_braidEnd_castAdd 1 (BraidGroup.sigma (n := 2) 0), BraidGroup.castAdd_sigma,
        show Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) from rfl]
      simp only [MonoidalCategory.whiskerLeft_comp, eqToHom_whiskerLeft]
      rw [prodCospan_braidEnd_natAdd 1 (BraidGroup.sigma (n := 3) 0), BraidGroup.natAdd_sigma]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]; rfl
    · dsimp only [sigmaGen, Iso.trans_hom, eqToIso.hom, pureS2, whiskerLeftIso]
      rw [prodCospan_braid11_hom, MonoidalCategory.whiskerLeft_comp,
        MonoidalCategory.whiskerLeft_comp, eqToHom_whiskerLeft, eqToHom_whiskerLeft,
        whiskerLeft_eqToHom_cast (ProdCospan.of_add 1 1) _,
        prodCospan_braidEnd_natAdd 2 (BraidGroup.sigma (n := 2) 0), BraidGroup.natAdd_sigma]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]; rfl
  | one =>
    rw [map_one, braidEnd_one]
    simp only [BraidedPerm4.hom_one, Category.id_comp, eqToHom_trans, eqToHom_refl]
  | mul b₁ b₂ ih₁ ih₂ =>
    rw [map_mul, BraidedPerm4.hom_mul, ih₁, ih₂, braidEnd_mul]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.comp_id, Category.id_comp]
  | inv b ih =>
    have h1 : ((braidAct4 ProdCospan.{v, w} (b⁻¹ * b)).hom (fun _ ↦ ProdCospan.of 1)).hom =
        𝟙 _ := by rw [inv_mul_cancel, map_one, BraidedPerm4.hom_one, eqToHom_refl]
    rw [map_mul, BraidedPerm4.hom_mul, ih] at h1
    have hmul := congrArg (· ≫ eqToHom obj4_one_eq.{v, w}) h1
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      Category.id_comp] at hmul
    calc _ = ((braidAct4 ProdCospan.{v, w} b⁻¹).hom (fun _ ↦ ProdCospan.of 1)).hom ≫
          eqToHom obj4_one_eq.{v, w} ≫ (braidEnd.{v, w} b ≫ braidEnd.{v, w} b⁻¹) ≫
          eqToHom obj4_one_eq.{v, w}.symm := by
          rw [braidEnd_comp_inv, Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]
      _ = _ := by simp only [← Category.assoc] at hmul ⊢; rw [hmul]

/-- The 4-tuple of enriched hom-objects `![a ⟶[V] b, d ⟶[V] e, b ⟶[V] c, e ⟶[V] f]`. -/
@[expose] def braidSlotObj (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    {C : Type u} [VMonoidalCategory V C] (a b c d e f : C) : Fin 4 → V :=
  ![a ⟶[V] b, d ⟶[V] e, b ⟶[V] c, e ⟶[V] f]

theorem braidSlotObj_def (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    {C : Type u} [VMonoidalCategory V C] (a b c d e f : C) :
    braidSlotObj V a b c d e f = ![a ⟶[V] b, d ⟶[V] e, b ⟶[V] c, e ⟶[V] f] := rfl

/-- Action of a 4-strand braid `γ` permuting `fun i ↦ X ((permHom 4 γ)⁻¹ i)` into `obj4 X`. -/
noncomputable def braidInputHom (V : Type v) [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] (γ : BraidGroup 4) (X : Fin 4 → V) :
    obj4 (fun i ↦ X ((BraidGroup.permHom 4 γ)⁻¹ i)) ⟶ obj4 X :=
  ((braidAct4 V γ).hom (fun i ↦ X ((BraidGroup.permHom 4 γ)⁻¹ i))).hom ≫
    eqToHom (congrArg obj4 (funext fun i ↦ by
      rw [braidAct4_perm]; exact congrArg X ((BraidGroup.permHom 4 γ).symm_apply_apply i)))

private lemma braidInputHom_cast {V : Type v} [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] (γ : BraidGroup 4) {X Y : Fin 4 → V} (h : X = Y) :
    braidInputHom V γ X =
      eqToHom (congrArg
        (fun Z : Fin 4 → V ↦ obj4 (fun i ↦ Z ((BraidGroup.permHom 4 γ)⁻¹ i))) h) ≫
        braidInputHom V γ Y ≫ eqToHom (congrArg obj4 h.symm) := by
  subst h; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private abbrev sProd (m : ULift.{u} ℕ) : SelfEnriched ProdCospan.{v, w} :=
  SelfEnriched.of (ProdCospan.of m.down)

@[instance_reducible] private noncomputable def smallSelfVMonoidal :
    VMonoidalCategory ProdCospan.{v, w} (ULift.{u} ℕ) where
  Hom m n := sProd.{v, w, u} m ⟶[ProdCospan.{v, w}] sProd.{v, w, u} n
  id m := eId ProdCospan.{v, w} (sProd m)
  comp m n p := eComp ProdCospan.{v, w} (sProd m) (sProd n) (sProd p)
  id_comp m n := EnrichedCategory.id_comp (sProd m) (sProd n)
  comp_id m n := EnrichedCategory.comp_id (sProd m) (sProd n)
  assoc m n p q := EnrichedCategory.assoc (sProd m) (sProd n) (sProd p) (sProd q)
  tensorUnit := ULift.up 0
  tensorObj m n := ULift.up (m.down + n.down)
  tensorHom a b c d := eTensorHom ProdCospan.{v, w} (sProd a) (sProd b) (sProd c) (sProd d)
  one_tensor a := ULift.ext (Nat.zero_add a.down)
  tensor_one a := ULift.ext (Nat.add_zero a.down)
  tensor_assoc a b c := ULift.ext (Nat.add_assoc a.down b.down c.down)
  left_unitality a b := (e_left_unitality ProdCospan.{v, w} (sProd a) (sProd b)).trans rfl
  right_unitality a b := (e_right_unitality ProdCospan.{v, w} (sProd a) (sProd b)).trans rfl
  tensor_id a b := e_tensor_id ProdCospan.{v, w} (sProd a) (sProd b)
  tensor_assoc_hom a b c d e f := e_tensor_assoc_hom ProdCospan.{v, w}
    (sProd a) (sProd b) (sProd c) (sProd d) (sProd e) (sProd f)
  braided_interchange a b c d e f := e_braided_interchange ProdCospan.{v, w}
    (sProd a) (sProd b) (sProd c) (sProd d) (sProd e) (sProd f)

private noncomputable abbrev sHom (a b : ULift.{u} ℕ) : ProdCospan.{v, w} :=
  @EnrichedCategory.Hom ProdCospan.{v, w} _ _ (ULift.{u} ℕ)
    smallSelfVMonoidal.toEnrichedCategory a b

private noncomputable abbrev sV (m n : ℕ) : ULift.{u} ℕ :=
  @vTensor ProdCospan.{v, w} _ _ _ (ULift.{u} ℕ) smallSelfVMonoidal
    (ULift.up.{u} m) (ULift.up.{u} n)

private abbrev sp (n : ℕ) : SelfEnriched ProdCospan.{v, w} :=
  SelfEnriched.of (ProdCospan.of.{v, w} n)

private lemma small_hom_eq (a b : ULift.{u} ℕ) :
    sHom.{v, w, u} a b = ProdCospan.of (a.down + b.down) := by
  dsimp only [sHom, smallSelfVMonoidal, EnrichedCategory.Hom]; simp [ProdCospan.leftDual_eq]

private lemma small_hom_tensor (a b c d : ULift.{u} ℕ) :
    (sHom.{v, w, u} a b ⊗ sHom.{v, w, u} c d) =
      ProdCospan.of (a.down + b.down + (c.down + d.down)) :=
  (congrArg₂ (· ⊗ ·) (small_hom_eq a b) (small_hom_eq c d)).trans (ProdCospan.of_add _ _)

private lemma small_LR_dom :
    ((sHom.{v, w, u} ⟨1⟩ ⟨0⟩ ⊗ sHom.{v, w, u} ⟨1⟩ ⟨0⟩) ⊗
      (sHom.{v, w, u} ⟨0⟩ ⟨1⟩ ⊗ sHom.{v, w, u} ⟨0⟩ ⟨1⟩)) = ProdCospan.of 4 :=
  (congrArg₂ (· ⊗ ·) (small_hom_tensor.{v, w, u} ⟨1⟩ ⟨0⟩ ⟨1⟩ ⟨0⟩)
    (small_hom_tensor.{v, w, u} ⟨0⟩ ⟨1⟩ ⟨0⟩ ⟨1⟩)).trans (ProdCospan.of_add 2 2)

private lemma small_C_cod :
    ProdCospan.of.{v, w} 4 = sHom.{v, w, u} (sV.{v, w, u} 1 1) (sV.{v, w, u} 1 1) :=
  (small_hom_eq.{v, w, u} (sV 1 1) (sV 1 1)).symm

private lemma small_tensorComp :
    ((@eTensorHom ProdCospan.{v, w} _ _ _ (ULift.{u} ℕ) smallSelfVMonoidal ⟨1⟩ ⟨1⟩ ⟨0⟩ ⟨0⟩) ⊗ₘ
      (@eTensorHom ProdCospan.{v, w} _ _ _ (ULift.{u} ℕ) smallSelfVMonoidal ⟨0⟩ ⟨0⟩ ⟨1⟩ ⟨1⟩)) ≫
      @eComp ProdCospan.{v, w} _ _ (ULift.{u} ℕ) smallSelfVMonoidal.toEnrichedCategory
        (sV.{v, w, u} 1 1) (sV.{v, w, u} 0 0) (sV.{v, w, u} 1 1) =
      eqToHom small_LR_dom.{v, w, u} ≫
        braidEnd.{v, w} (BraidGroup.sigma (0 : Fin 3))⁻¹ ≫ eqToHom small_C_cod.{v, w, u} := by
  have hL_dom : (sHom.{v, w, u} ⟨1⟩ ⟨0⟩ ⊗ sHom.{v, w, u} ⟨1⟩ ⟨0⟩) = ProdCospan.of 2 :=
    small_hom_tensor.{v, w, u} ⟨1⟩ ⟨0⟩ ⟨1⟩ ⟨0⟩
  have hL_cod : ProdCospan.of.{v, w} 2 = sHom.{v, w, u} (sV.{v, w, u} 1 1) (sV.{v, w, u} 0 0) :=
    (small_hom_eq.{v, w, u} (sV 1 1) (sV 0 0)).symm
  have hR_dom : (sHom.{v, w, u} ⟨0⟩ ⟨1⟩ ⊗ sHom.{v, w, u} ⟨0⟩ ⟨1⟩) = ProdCospan.of 2 :=
    small_hom_tensor.{v, w, u} ⟨0⟩ ⟨1⟩ ⟨0⟩ ⟨1⟩
  have hR_hom : (sHom.{v, w, u} ⟨0⟩ ⟨1⟩ ⊗ sHom.{v, w, u} ⟨0⟩ ⟨1⟩) =
      sHom.{v, w, u} (sV.{v, w, u} 0 0) (sV.{v, w, u} 1 1) :=
    hR_dom.trans (small_hom_eq.{v, w, u} (sV 0 0) (sV 1 1)).symm
  have hC_hom : (sHom.{v, w, u} (sV.{v, w, u} 1 1) (sV.{v, w, u} 0 0) ⊗
      sHom.{v, w, u} (sV.{v, w, u} 0 0) (sV.{v, w, u} 1 1)) =
      sHom.{v, w, u} (sV.{v, w, u} 1 1) (sV.{v, w, u} 1 1) :=
    (small_hom_tensor.{v, w, u} (sV 1 1) (sV 0 0) (sV 0 0) (sV 1 1)).trans
      (small_hom_eq.{v, w, u} (sV 1 1) (sV 1 1)).symm
  have hL : @eTensorHom ProdCospan.{v, w} _ _ _ (ULift.{u} ℕ) smallSelfVMonoidal ⟨1⟩ ⟨1⟩ ⟨0⟩ ⟨0⟩ =
      eqToHom hL_dom ≫ braidEnd.{v, w} (BraidGroup.sigma (n := 2) 0)⁻¹ ≫ eqToHom hL_cod := by
    change eTensorHom ProdCospan.{v, w} (sp.{v, w} 1) (sp.{v, w} 1) (sp.{v, w} 0) (sp.{v, w} 0) = _
    rw [SelfEnriched.eTensorHom_def, IsStrictMonoidal.associator_inv_eq,
      IsStrictMonoidal.associator_inv_eq, IsStrictMonoidal.associator_hom_eq]
    have hl1 : (ᘁ(sp.{v, w} 1).to : ProdCospan.{v, w}) = ProdCospan.of 1 := rfl
    have hl2 : ((ᘁ(sp.{v, w} 1).to : ProdCospan.{v, w}) ⊗ (sp.{v, w} 0).to) =
        ProdCospan.of 1 := rfl
    have hr := (Iso.eq_comp_inv (ρ_ (ProdCospan.of.{v, w} 2))).mpr
      (MonoidalCategory.rightUnitor_naturality (braidEnd.{v, w} (BraidGroup.sigma (n := 2) 0)⁻¹))
    rw [IsStrictMonoidal.rightUnitor_hom_eq, IsStrictMonoidal.rightUnitor_inv_eq] at hr
    rw [braiding_inv_eqToHom_conj_right hl1, braiding_inv_eqToHom_conj_left hl2,
      prodCospan_braid11_inv]
    simp only [comp_whiskerRight, eqToHom_whiskerRight, eqToHom_whiskerLeft, Category.assoc]
    rw [whiskerRight_eqToHom_cast _ ProdCospan.tensorUnit_eq.symm, hr]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]; rfl
  have hR : @eTensorHom ProdCospan.{v, w} _ _ _ (ULift.{u} ℕ) smallSelfVMonoidal ⟨0⟩ ⟨0⟩ ⟨1⟩ ⟨1⟩ =
      eqToHom hR_hom := by
    change eTensorHom ProdCospan.{v, w} (sp.{v, w} 0) (sp.{v, w} 0) (sp.{v, w} 1) (sp.{v, w} 1) = _
    rw [SelfEnriched.eTensorHom_def, IsStrictMonoidal.associator_inv_eq,
      IsStrictMonoidal.associator_inv_eq, IsStrictMonoidal.associator_hom_eq]
    have hl : (ᘁ(sp.{v, w} 0).to : ProdCospan.{v, w}) = 𝟙_ ProdCospan := rfl
    rw [braiding_inv_eqToHom_conj_right hl, strict_braiding_unit_right_inv]
    simp only [eqToHom_whiskerLeft, eqToHom_whiskerRight, eqToHom_trans]; rfl
  have hC : @eComp ProdCospan.{v, w} _ _ (ULift.{u} ℕ) smallSelfVMonoidal.toEnrichedCategory
        (sV.{v, w, u} 1 1) (sV.{v, w, u} 0 0) (sV.{v, w, u} 1 1) = eqToHom hC_hom := by
    change eComp ProdCospan.{v, w} (sp.{v, w} 2) (sp.{v, w} 0) (sp.{v, w} 2) = _
    rw [SelfEnriched.eComp_def, IsStrictMonoidal.associator_hom_eq,
      IsStrictMonoidal.associator_inv_eq, IsStrictMonoidal.leftUnitor_hom_eq]
    have hev : ε_ (ᘁ(sp.{v, w} 0).to : ProdCospan.{v, w}) (sp.{v, w} 0).to =
        eqToHom (show ((sp.{v, w} 0).to ⊗ (ᘁ(sp.{v, w} 0).to : ProdCospan.{v, w})) =
          𝟙_ ProdCospan from rfl) := by
      change @ExactPairing.evaluation ProdCospan.{v, w} _ _ _ (𝟙_ ProdCospan)
          (LeftRigidCategory.leftDual (𝟙_ ProdCospan)).exact = _
      rw [StrictLeftDualPairings.left_ev_one,
        show (exactPairingUnit (C := ProdCospan.{v, w})).evaluation' = (ρ_ _).hom from rfl,
        IsStrictMonoidal.rightUnitor_hom_eq, eqToHom_trans]
    rw [hev]; simp only [eqToHom_whiskerRight, eqToHom_whiskerLeft, eqToHom_trans]; rfl
  rw [hL, hR, hC, MonoidalCategory.tensorHom_def]
  simp only [comp_whiskerRight, eqToHom_whiskerRight, eqToHom_whiskerLeft, Category.assoc]
  rw [whiskerRight_eqToHom_cast _ hR_dom,
    prodCospan_braidEnd_castAdd 2 (BraidGroup.sigma (n := 2) 0)⁻¹, map_inv (BraidGroup.castAdd 2),
    BraidGroup.castAdd_sigma, show Fin.castAdd 2 (0 : Fin 1) = (0 : Fin 3) from rfl]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- **Lemma 2.6**: if two 4-strand braids `γ, γ'` with the same underlying
permutation equalize the universal `V`-monoidal tensor-and-composition diagram across all braided
categories `V` and `V`-monoidal categories `C`, then `γ = γ'`. -/
theorem equationsInBraids (γ γ' : BraidGroup 4)
    (hperm : BraidGroup.permHom 4 γ = BraidGroup.permHom 4 γ')
    (heq : ∀ (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
      (C : Type u) [VMonoidalCategory V C] (a b c d e f : C),
      braidInputHom V γ (braidSlotObj V a b c d e f) ≫
          (eTensorHom V a d b e ⊗ₘ eTensorHom V b e c f) ≫
          eComp V (vTensor V a d) (vTensor V b e) (vTensor V c f) =
        eqToHom (congrArg (fun p : Equiv.Perm (Fin 4) ↦
            obj4 (fun i ↦ braidSlotObj V a b c d e f (p⁻¹ i))) hperm) ≫
          braidInputHom V γ' (braidSlotObj V a b c d e f) ≫
          (eTensorHom V a d b e ⊗ₘ eTensorHom V b e c f) ≫
          eComp V (vTensor V a d) (vTensor V b e) (vTensor V c f)) :
    γ = γ' := by
  let _ := smallSelfVMonoidal.{v, w, u}
  have hspec := heq ProdCospan.{v, w} (ULift.{u} ℕ) ⟨1⟩ ⟨0⟩ ⟨1⟩ ⟨1⟩ ⟨0⟩ ⟨1⟩
  let slot := braidSlotObj ProdCospan.{v, w} (⟨1⟩ : ULift.{u} ℕ) ⟨0⟩ ⟨1⟩ ⟨1⟩ ⟨0⟩ ⟨1⟩
  have hslot : slot = fun _ ↦ ProdCospan.of 1 := funext fun i ↦ by fin_cases i <;> rfl
  let tL := @eTensorHom ProdCospan.{v, w} _ _ _ (ULift.{u} ℕ) smallSelfVMonoidal ⟨1⟩ ⟨1⟩ ⟨0⟩ ⟨0⟩
  let tR := @eTensorHom ProdCospan.{v, w} _ _ _ (ULift.{u} ℕ) smallSelfVMonoidal ⟨0⟩ ⟨0⟩ ⟨1⟩ ⟨1⟩
  let tC := @eComp ProdCospan.{v, w} _ _ (ULift.{u} ℕ) smallSelfVMonoidal.toEnrichedCategory
    (sV.{v, w, u} 1 1) (sV.{v, w, u} 0 0) (sV.{v, w, u} 1 1)
  have hmid : (tL ⊗ₘ tR) ≫ tC = eqToHom small_LR_dom.{v, w, u} ≫
      braidEnd.{v, w} (BraidGroup.sigma (0 : Fin 3))⁻¹ ≫ eqToHom small_C_cod.{v, w, u} :=
    small_tensorComp.{v, w, u}
  have hslot_4 : obj4 slot = ProdCospan.of 4 := (congrArg obj4 hslot).trans obj4_one_eq
  have htail : eqToHom hslot_4.symm ≫ ((tL ⊗ₘ tR) ≫ tC) =
      braidEnd.{v, w} (BraidGroup.sigma (0 : Fin 3))⁻¹ ≫ eqToHom small_C_cod.{v, w, u} := by
    have h1 : eqToHom small_LR_dom.{v, w, u}.symm ≫ ((tL ⊗ₘ tR) ≫ tC) =
        braidEnd.{v, w} (BraidGroup.sigma (0 : Fin 3))⁻¹ ≫ eqToHom small_C_cod.{v, w, u} := by
      rw [hmid, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    exact h1
  let slotEq (b : BraidGroup 4) := (congrArg (fun Z : Fin 4 → ProdCospan.{v, w} ↦
    obj4 (fun i ↦ Z ((BraidGroup.permHom 4 b)⁻¹ i))) hslot).trans obj4_one_eq.{v, w}
  have hbranch (b : BraidGroup 4) :
      braidInputHom ProdCospan.{v, w} b slot ≫ ((tL ⊗ₘ tR) ≫ tC) =
      eqToHom (slotEq b) ≫ braidEnd.{v, w} b ≫
        braidEnd.{v, w} (BraidGroup.sigma (0 : Fin 3))⁻¹ ≫ eqToHom small_C_cod.{v, w, u} := by
    have hb1 : braidInputHom ProdCospan.{v, w} b slot =
        eqToHom (slotEq b) ≫ braidEnd.{v, w} b ≫ eqToHom hslot_4.symm := by
      rw [braidInputHom_cast b hslot, braidInputHom, eqToHom_refl, Category.comp_id,
        braidAct4_prodCospan.{v, w} b]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    exact (congrArg (· ≫ _) hb1).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) htail))))
  change braidInputHom ProdCospan.{v, w} γ slot ≫ ((tL ⊗ₘ tR) ≫ tC) =
    eqToHom _ ≫ braidInputHom ProdCospan.{v, w} γ' slot ≫ ((tL ⊗ₘ tR) ≫ tC) at hspec
  rw [hbranch γ, hbranch γ'] at hspec; simp only [← Category.assoc] at hspec
  have hpp := congrArg (fun f ↦
    eqToHom (slotEq γ).symm ≫ f ≫ eqToHom small_C_cod.{v, w, u}.symm) hspec
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, Category.id_comp] at hpp
  have hcancel := congrArg (· ≫ braidEnd.{v, w} (BraidGroup.sigma (0 : Fin 3))) hpp
  simp only [Category.assoc, braidEnd_inv_comp, Category.comp_id] at hcancel
  exact braidEnd_injective 4 hcancel

/-- Evaluation of `braidAct4 V (sigma 0)` on `X : Fin 4 → V`. -/
theorem braidAct4_sigma0 {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (X : Fin 4 → V) :
    ((braidAct4 V (BraidGroup.sigma (n := 4) 0)).hom X).hom ≫
      eqToHom (congrArg (fun p : Equiv.Perm (Fin 4) ↦ obj4 fun i ↦ X (p i))
        ((braidAct4_perm V (BraidGroup.sigma 0)).trans (BraidGroup.permHom_sigma 0))) =
      eqToHom (obj4_apply X) ≫ ((β_ (X 0) (X 1)).hom ▷ (X 2 ⊗ X 3)) ≫
        eqToHom (by
          dsimp only [obj4]
          refine congrArg₂ (· ⊗ ·)
            (congrArg₂ (· ⊗ ·) (congrArg X (Fin.ext ?_)) (congrArg X (Fin.ext ?_)))
            (congrArg₂ (· ⊗ ·) (congrArg X (Fin.ext ?_)) (congrArg X (Fin.ext ?_))) <;>
          simp [BraidGroup.val_transposition_apply]) := by
  have aux : ∀ s : BraidedPerm4 V, ∀ hss : braidAct4 V (BraidGroup.sigma (n := 4) 0) = s,
      (hs : s.perm = BraidGroup.transposition (n := 4) 0) →
      ((braidAct4 V (BraidGroup.sigma (n := 4) 0)).hom X).hom ≫
        eqToHom (congrArg (fun p : Equiv.Perm (Fin 4) ↦ obj4 fun i ↦ X (p i))
          ((congrArg BraidedPerm4.perm hss).trans hs)) =
        (s.hom X).hom ≫ permCast X hs := by
    intro s hss hs; subst hss; simp [permCast]
  refine (aux (sigmaGen (V := V) 0) (braidAct4_sigma V 0) sigmaGen_perm_0).trans ?_
  simpa only [pureS0, whiskerRightIso_hom] using
    sigmaGen_hom_eq (V := V) pureS0 sigmaGen_perm_0 (obj4_eq_of (trans0_eval X)) rfl

/-- Evaluation of `braidAct4 V (sigma 1)` on `X : Fin 4 → V` as `tensorμ`. -/
theorem braidAct4_sigma1 {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (X : Fin 4 → V) :
    ((braidAct4 V (BraidGroup.sigma (n := 4) 1)).hom X).hom ≫
      eqToHom (congrArg (fun p : Equiv.Perm (Fin 4) ↦ obj4 fun i ↦ X (p i))
        ((braidAct4_perm V (BraidGroup.sigma 1)).trans (BraidGroup.permHom_sigma 1))) =
      eqToHom (obj4_apply X) ≫ tensorμ (X 0) (X 1) (X 2) (X 3) ≫
        eqToHom (by
          dsimp only [obj4]
          refine congrArg₂ (· ⊗ ·)
            (congrArg₂ (· ⊗ ·) (congrArg X (Fin.ext ?_)) (congrArg X (Fin.ext ?_)))
            (congrArg₂ (· ⊗ ·) (congrArg X (Fin.ext ?_)) (congrArg X (Fin.ext ?_))) <;>
          simp [BraidGroup.val_transposition_apply]) := by
  have aux : ∀ s : BraidedPerm4 V, ∀ hss : braidAct4 V (BraidGroup.sigma (n := 4) 1) = s,
      (hs : s.perm = BraidGroup.transposition (n := 4) 1) →
      ((braidAct4 V (BraidGroup.sigma (n := 4) 1)).hom X).hom ≫
        eqToHom (congrArg (fun p : Equiv.Perm (Fin 4) ↦ obj4 fun i ↦ X (p i))
          ((congrArg BraidedPerm4.perm hss).trans hs)) =
        (s.hom X).hom ≫ permCast X hs := by
    intro s hss hs; subst hss; simp [permCast]
  refine (aux (sigmaGen (V := V) 1) (braidAct4_sigma V 1) sigmaGen_perm_1).trans ?_
  have hp := sigmaGen_hom_eq (V := V) pureS1 sigmaGen_perm_1 (obj4_eq_of (trans1_eval X)) rfl
  dsimp only [pureS1, whiskerLeftIso, whiskerRightIso, Iso.trans_hom, Iso.symm_hom,
    tensorμ] at hp ⊢
  simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc] using hp

/-- Evaluation of `braidAct4 V (sigma 2)` on `X : Fin 4 → V`. -/
theorem braidAct4_sigma2 {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (X : Fin 4 → V) :
    ((braidAct4 V (BraidGroup.sigma (n := 4) 2)).hom X).hom ≫
      eqToHom (congrArg (fun p : Equiv.Perm (Fin 4) ↦ obj4 fun i ↦ X (p i))
        ((braidAct4_perm V (BraidGroup.sigma 2)).trans (BraidGroup.permHom_sigma 2))) =
      eqToHom (obj4_apply X) ≫ ((X 0 ⊗ X 1) ◁ (β_ (X 2) (X 3)).hom) ≫
        eqToHom (by
          dsimp only [obj4]
          refine congrArg₂ (· ⊗ ·)
            (congrArg₂ (· ⊗ ·) (congrArg X (Fin.ext ?_)) (congrArg X (Fin.ext ?_)))
            (congrArg₂ (· ⊗ ·) (congrArg X (Fin.ext ?_)) (congrArg X (Fin.ext ?_))) <;>
          simp [BraidGroup.val_transposition_apply]) := by
  have aux : ∀ s : BraidedPerm4 V, ∀ hss : braidAct4 V (BraidGroup.sigma (n := 4) 2) = s,
      (hs : s.perm = BraidGroup.transposition (n := 4) 2) →
      ((braidAct4 V (BraidGroup.sigma (n := 4) 2)).hom X).hom ≫
        eqToHom (congrArg (fun p : Equiv.Perm (Fin 4) ↦ obj4 fun i ↦ X (p i))
          ((congrArg BraidedPerm4.perm hss).trans hs)) =
        (s.hom X).hom ≫ permCast X hs := by
    intro s hss hs; subst hss; simp [permCast]
  refine (aux (sigmaGen (V := V) 2) (braidAct4_sigma V 2) sigmaGen_perm_2).trans ?_
  simpa only [pureS2, whiskerLeftIso_hom] using
    sigmaGen_hom_eq (V := V) pureS2 sigmaGen_perm_2 (obj4_eq_of (trans2_eval X)) rfl

/-- Evaluation of `braidAct4 V b⁻¹` in terms of the inverse isomorphism of `braidAct4 V b`. -/
theorem braidAct4_inv_hom {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (b : BraidGroup 4) (X : Fin 4 → V) :
    ((braidAct4 V b⁻¹).hom X).hom ≫
      eqToHom (congrArg (fun s : BraidedPerm4 V ↦ obj4 fun i ↦ X (s.perm i))
        (map_inv (braidAct4 V) b)) =
      eqToHom (congrArg obj4 (funext fun i ↦
        congrArg X ((braidAct4 V b).perm.symm_apply_apply i).symm)) ≫
        ((braidAct4 V b).hom (fun i ↦ X ((braidAct4 V b).perm⁻¹ i))).inv := by
  have h : ∀ s : BraidedPerm4 V, ∀ hss : braidAct4 V b⁻¹ = s,
      ((braidAct4 V b⁻¹).hom X).hom ≫
        eqToHom (congrArg (fun t : BraidedPerm4 V ↦ obj4 fun i ↦ X (t.perm i)) hss) =
        (s.hom X).hom := by
    intro s hss; cases hss
    rw [Subsingleton.elim (congrArg (fun t : BraidedPerm4 V ↦ obj4 fun i ↦ X (t.perm i)) rfl)
      rfl, eqToHom_refl, Category.comp_id]
  refine (h (braidAct4 V b)⁻¹ (map_inv (braidAct4 V) b)).trans ?_
  rfl

/-- Unfolding lemma for `braidInputHom` as `braidAct4` evaluated on the inverse-permuted input. -/
theorem braidInputHom_def {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (γ : BraidGroup 4) (X : Fin 4 → V) :
    braidInputHom V γ X =
      ((braidAct4 V γ).hom (fun i ↦ X ((BraidGroup.permHom 4 γ)⁻¹ i))).hom ≫
        eqToHom (congrArg obj4 (funext fun i ↦ by
          rw [braidAct4_perm]
          exact congrArg X ((BraidGroup.permHom 4 γ).symm_apply_apply i))) := by
  rfl

end BraidedActionAndEquations

end Papers.arxiv_1701_00567
