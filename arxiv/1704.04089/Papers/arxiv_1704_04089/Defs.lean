module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajeet Bajpai, Peter G. Doyle,
   "Equivariant division", arXiv:1704.04089v1, https://arxiv.org/abs/1704.04089. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Prod

import Mathlib.Basic.Finite.Defs
import Mathlib.Basic.Finite.Prod

/-!
# Core Definitions for Equivariant Division

This module formalizes the foundational definitions and basic algebraic properties from
Bajpai and Doyle, *Equivariant division* (`arXiv:1704.04089v1`), Sections 1, 2, and 6.2,
proved under standard Lean axioms:
the action of bijections on division problems `f : A × C ≃ B × C` and quotient
candidates `h : A ≃ B`, `Γ`-equivariant quotients, finitely and fully cancelling
permutation subgroups, row slice maps and parallel bijections, and full and finite
division methods with the natural left action of `Equiv.Perm C`.

## Main declarations

- `Papers.arxiv_1704_04089.equivAction`: transformed bijection
  `(α⁻¹ × γ⁻¹) ⊳ f ⊳ (β × γ)`.
- `Papers.arxiv_1704_04089.quotientAction`: transformed quotient bijection
  `α⁻¹ ⊳ h ⊳ β`.
- `Papers.arxiv_1704_04089.IsEquivariantQuotient`: `Γ`-equivariant quotient
  predicate on `h : A ≃ B` relative to `f : A × C ≃ B × C`.
- `Papers.arxiv_1704_04089.IsFullyCancelling`,
  `Papers.arxiv_1704_04089.IsFinitelyCancelling`: fully and finitely cancelling
  subgroups of `Equiv.Perm C`.
- `Papers.arxiv_1704_04089.rowMap`, `Papers.arxiv_1704_04089.IsParallel`,
  `Papers.arxiv_1704_04089.rowEquiv`: row slices and parallel bijections.
- `Papers.arxiv_1704_04089.DivisionMethod`,
  `Papers.arxiv_1704_04089.FiniteDivisionMethod`: equivariant division methods
  and their `Equiv.Perm C` actions.

## Source correspondence

- Section 1 (`equi.tex:117-155`): `equivAction`, `quotientAction`,
  `IsEquivariantQuotient`, `IsFullyCancelling`, `IsFinitelyCancelling`.
- Section 2 (`equi.tex:193-205, 247-248`): `rowMap`, `IsParallel`, `rowEquiv`.
- Section 6.2 (`equi.tex:822-853`): `DivisionMethod`, `FiniteDivisionMethod`,
  `DivisionMethod.toFiniteDivisionMethod`,
  `DivisionMethod.isEquivariantQuotient_bot`.
-/

public section

namespace Papers.arxiv_1704_04089

/-! ### Actions on bijections and quotients -/

section Actions

/-- Transformed division bijection
`f_{α,β,γ} = (α⁻¹ × γ⁻¹) ⊳ f ⊳ (β × γ) : A' × C' ≃ B' × C'`. -/
@[expose] def equivAction {A A' B B' C C' : Type*}
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C') (f : A × C ≃ B × C) :
    A' × C' ≃ B' × C' :=
  ((α.symm.prodCongr γ.symm).trans f).trans (β.prodCongr γ)

/-- Untagged definitional equality for `equivAction`. -/
theorem equivAction_def {A A' B B' C C' : Type*}
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C') (f : A × C ≃ B × C) :
    equivAction α β γ f =
      ((α.symm.prodCongr γ.symm).trans f).trans (β.prodCongr γ) :=
  rfl

/-- Evaluation rule for `equivAction`. -/
@[simp]
theorem equivAction_apply {A A' B B' C C' : Type*}
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C') (f : A × C ≃ B × C)
    (a' : A') (c' : C') :
    equivAction α β γ f (a', c') =
      (β (f (α.symm a', γ.symm c')).1, γ (f (α.symm a', γ.symm c')).2) :=
  rfl

/-- Inverse evaluation rule for `equivAction`. -/
@[simp]
theorem equivAction_symm_apply {A A' B B' C C' : Type*}
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C') (f : A × C ≃ B × C)
    (b' : B') (c' : C') :
    (equivAction α β γ f).symm (b', c') =
      (α (f.symm (β.symm b', γ.symm c')).1,
        γ (f.symm (β.symm b', γ.symm c')).2) :=
  rfl

/-- Identity equivalence acts trivially on `f`. -/
@[simp]
theorem equivAction_refl {A B C : Type*} (f : A × C ≃ B × C) :
    equivAction (Equiv.refl A) (Equiv.refl B) (Equiv.refl C) f = f := by
  ext ⟨a, c⟩ <;> rfl

/-- Identity permutation acts trivially on `f`. -/
@[simp]
theorem equivAction_one {A B C : Type*} (f : A × C ≃ B × C) :
    equivAction (1 : Equiv.Perm A) (1 : Equiv.Perm B) (1 : Equiv.Perm C) f = f :=
  equivAction_refl f

/-- Composition law for `equivAction`. -/
theorem equivAction_trans {A A' A'' B B' B'' C C' C'' : Type*}
    (α₁ : A ≃ A') (α₂ : A' ≃ A'') (β₁ : B ≃ B') (β₂ : B' ≃ B'')
    (γ₁ : C ≃ C') (γ₂ : C' ≃ C'') (f : A × C ≃ B × C) :
    equivAction α₂ β₂ γ₂ (equivAction α₁ β₁ γ₁ f) =
      equivAction (α₁.trans α₂) (β₁.trans β₂) (γ₁.trans γ₂) f := by
  ext ⟨a, c⟩ <;> simp

/-- Group action multiplication law for `equivAction`. -/
theorem equivAction_mul {A B C : Type*}
    (α₁ α₂ : Equiv.Perm A) (β₁ β₂ : Equiv.Perm B) (γ₁ γ₂ : Equiv.Perm C)
    (f : A × C ≃ B × C) :
    equivAction α₂ β₂ γ₂ (equivAction α₁ β₁ γ₁ f) =
      equivAction (α₂ * α₁) (β₂ * β₁) (γ₂ * γ₁) f := by
  ext ⟨a, c⟩
  · change β₂ (β₁ (f (α₁⁻¹ (α₂⁻¹ a), γ₁⁻¹ (γ₂⁻¹ c))).1) =
      (β₂ * β₁) (f ((α₂ * α₁)⁻¹ a, (γ₂ * γ₁)⁻¹ c)).1
    rw [mul_inv_rev, mul_inv_rev]; rfl
  · change γ₂ (γ₁ (f (α₁⁻¹ (α₂⁻¹ a), γ₁⁻¹ (γ₂⁻¹ c))).2) =
      (γ₂ * γ₁) (f ((α₂ * α₁)⁻¹ a, (γ₂ * γ₁)⁻¹ c)).2
    rw [mul_inv_rev, mul_inv_rev]; rfl

/-- Inverse of `equivAction` commutes with `Equiv.symm`. -/
theorem equivAction_symm {A A' B B' C C' : Type*}
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C') (f : A × C ≃ B × C) :
    (equivAction α β γ f).symm = equivAction β α γ f.symm := by
  ext ⟨b', c'⟩ <;> simp

/-- Transformed quotient bijection `h_{α,β} = α⁻¹ ⊳ h ⊳ β : A' ≃ B'`. -/
@[expose] def quotientAction {A A' B B' : Type*}
    (α : A ≃ A') (β : B ≃ B') (h : A ≃ B) : A' ≃ B' :=
  (α.symm.trans h).trans β

/-- Untagged definitional equality for `quotientAction`. -/
theorem quotientAction_def {A A' B B' : Type*}
    (α : A ≃ A') (β : B ≃ B') (h : A ≃ B) :
    quotientAction α β h = (α.symm.trans h).trans β :=
  rfl

/-- Evaluation rule for `quotientAction`. -/
@[simp]
theorem quotientAction_apply {A A' B B' : Type*}
    (α : A ≃ A') (β : B ≃ B') (h : A ≃ B) (a' : A') :
    quotientAction α β h a' = β (h (α.symm a')) :=
  rfl

/-- Inverse evaluation rule for `quotientAction`. -/
@[simp]
theorem quotientAction_symm_apply {A A' B B' : Type*}
    (α : A ≃ A') (β : B ≃ B') (h : A ≃ B) (b' : B') :
    (quotientAction α β h).symm b' = α (h.symm (β.symm b')) :=
  rfl

/-- Identity equivalence acts trivially on `h`. -/
@[simp]
theorem quotientAction_refl {A B : Type*} (h : A ≃ B) :
    quotientAction (Equiv.refl A) (Equiv.refl B) h = h := by
  ext a; rfl

/-- Identity permutation acts trivially on `h`. -/
@[simp]
theorem quotientAction_one {A B : Type*} (h : A ≃ B) :
    quotientAction (1 : Equiv.Perm A) (1 : Equiv.Perm B) h = h :=
  quotientAction_refl h

/-- Composition law for `quotientAction`. -/
theorem quotientAction_trans {A A' A'' B B' B'' : Type*}
    (α₁ : A ≃ A') (α₂ : A' ≃ A'') (β₁ : B ≃ B') (β₂ : B' ≃ B'')
    (h : A ≃ B) :
    quotientAction α₂ β₂ (quotientAction α₁ β₁ h) =
      quotientAction (α₁.trans α₂) (β₁.trans β₂) h := by
  ext a; simp

/-- Group action multiplication law for `quotientAction`. -/
theorem quotientAction_mul {A B : Type*}
    (α₁ α₂ : Equiv.Perm A) (β₁ β₂ : Equiv.Perm B) (h : A ≃ B) :
    quotientAction α₂ β₂ (quotientAction α₁ β₁ h) =
      quotientAction (α₂ * α₁) (β₂ * β₁) h := by
  ext a
  change β₂ (β₁ (h (α₁⁻¹ (α₂⁻¹ a)))) = (β₂ * β₁) (h ((α₂ * α₁)⁻¹ a))
  rw [mul_inv_rev]; rfl

/-- Conjugation by `equivAction` is undone by inverse equivalences. -/
theorem equivAction_symm_cancel {A A' B B' C C' : Type*}
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C') (f : A × C ≃ B × C) :
    equivAction α.symm β.symm γ.symm (equivAction α β γ f) = f := by
  ext ⟨a, c⟩ <;> simp

/-- Conjugation by `quotientAction` is undone by inverse equivalences. -/
theorem quotientAction_symm_cancel {A A' B B' : Type*}
    (α : A ≃ A') (β : B ≃ B') (h : A ≃ B) :
    quotientAction α.symm β.symm (quotientAction α β h) = h := by
  ext a; simp

end Actions

/-! ### Equivariant quotients and cancelling subgroups -/

section Cancelling

/-- A bijection `h : A ≃ B` is a `Γ`-equivariant quotient of `f : A × C ≃ B × C`
if every symmetry `(α, β, γ) ∈ Perm A × Perm B × Γ` preserving `f` also preserves `h`. -/
def IsEquivariantQuotient {A B C : Type*} (Γ : Subgroup (Equiv.Perm C))
    (f : A × C ≃ B × C) (h : A ≃ B) : Prop :=
  ∀ (α : Equiv.Perm A) (β : Equiv.Perm B) (γ : Equiv.Perm C),
    γ ∈ Γ → equivAction α β γ f = f → quotientAction α β h = h

/-- Characterization of `IsEquivariantQuotient`. -/
theorem isEquivariantQuotient_iff {A B C : Type*} (Γ : Subgroup (Equiv.Perm C))
    (f : A × C ≃ B × C) (h : A ≃ B) :
    IsEquivariantQuotient Γ f h ↔
      ∀ (α : Equiv.Perm A) (β : Equiv.Perm B) (γ : Equiv.Perm C),
        γ ∈ Γ → equivAction α β γ f = f → quotientAction α β h = h :=
  Iff.rfl

/-- An equivariant quotient for a larger subgroup is equivariant for any subgroup below it. -/
theorem IsEquivariantQuotient.mono {A B C : Type*} {Γ₁ Γ₂ : Subgroup (Equiv.Perm C)}
    (hΓ : Γ₁ ≤ Γ₂) {f : A × C ≃ B × C} {h : A ≃ B}
    (hf : IsEquivariantQuotient Γ₂ f h) : IsEquivariantQuotient Γ₁ f h :=
  fun α β γ hγ hsym ↦ hf α β γ (hΓ hγ) hsym

/-- Transport of `IsEquivariantQuotient` along equivalences on `A` and `B`. -/
theorem isEquivariantQuotient_equivAction_iff {A A' B B' C : Type*}
    (Γ : Subgroup (Equiv.Perm C)) (α : A ≃ A') (β : B ≃ B')
    (f : A × C ≃ B × C) (h : A ≃ B) :
    IsEquivariantQuotient Γ (equivAction α β (Equiv.refl C) f) (quotientAction α β h) ↔
      IsEquivariantQuotient Γ f h := by
  constructor
  · intro H σ τ γ hγ hsym
    have hsym' :
        equivAction (quotientAction α α σ) (quotientAction β β τ) γ
          (equivAction α β (Equiv.refl C) f) =
        equivAction α β (Equiv.refl C) f := by
      ext ⟨a', c⟩
      · have ha := congr_arg (fun e ↦ (e (α.symm a', c)).1) hsym
        simpa using congr_arg β ha
      · have ha := congr_arg (fun e ↦ (e (α.symm a', c)).2) hsym
        simpa using ha
    have hq := H (quotientAction α α σ) (quotientAction β β τ) γ hγ hsym'
    ext a
    have ha := congr_arg (fun e ↦ e (α a)) hq
    simpa using congr_arg β.symm ha
  · intro H σ' τ' γ hγ hsym
    have hsym' :
        equivAction (quotientAction α.symm α.symm σ')
          (quotientAction β.symm β.symm τ') γ f = f := by
      ext ⟨a, c⟩
      · have ha := congr_arg (fun e ↦ (e (α a, c)).1) hsym
        simpa using congr_arg β.symm ha
      · have ha := congr_arg (fun e ↦ (e (α a, c)).2) hsym
        simpa using ha
    have hq := H (quotientAction α.symm α.symm σ')
      (quotientAction β.symm β.symm τ') γ hγ hsym'
    ext a'
    have ha := congr_arg (fun e ↦ e (α.symm a')) hq
    simpa using congr_arg β ha

/-- A subgroup `Γ ≤ Perm C` is *fully cancelling* if every bijection
`f : A × C ≃ B × C` admits a `Γ`-equivariant quotient. -/
def IsFullyCancelling.{u, v} {C : Type*} (Γ : Subgroup (Equiv.Perm C)) : Prop :=
  ∀ {A : Type u} {B : Type v} (f : A × C ≃ B × C),
    ∃ h : A ≃ B, IsEquivariantQuotient Γ f h

/-- Unfolding lemma for `IsFullyCancelling`. -/
theorem isFullyCancelling_iff.{u, v} {C : Type*} (Γ : Subgroup (Equiv.Perm C)) :
    IsFullyCancelling.{u, v} Γ ↔
      ∀ {A : Type u} {B : Type v} (f : A × C ≃ B × C),
        ∃ h : A ≃ B, IsEquivariantQuotient Γ f h :=
  Iff.rfl

/-- A subgroup `Γ ≤ Perm C` is *finitely cancelling* if every bijection
`f : A × C ≃ B × C` between finite sets admits a `Γ`-equivariant quotient. -/
def IsFinitelyCancelling.{u, v} {C : Type*} (Γ : Subgroup (Equiv.Perm C)) : Prop :=
  ∀ {A : Type u} {B : Type v} [Finite A] [Finite B] (f : A × C ≃ B × C),
    ∃ h : A ≃ B, IsEquivariantQuotient Γ f h

/-- Unfolding lemma for `IsFinitelyCancelling`. -/
theorem isFinitelyCancelling_iff.{u, v} {C : Type*} (Γ : Subgroup (Equiv.Perm C)) :
    IsFinitelyCancelling.{u, v} Γ ↔
      ∀ {A : Type u} {B : Type v} [Finite A] [Finite B] (f : A × C ≃ B × C),
        ∃ h : A ≃ B, IsEquivariantQuotient Γ f h :=
  Iff.rfl

/-- Every fully cancelling subgroup is finitely cancelling. -/
theorem isFinitelyCancelling_of_isFullyCancelling.{u, v} {C : Type*}
    {Γ : Subgroup (Equiv.Perm C)} (h : IsFullyCancelling.{u, v} Γ) :
    IsFinitelyCancelling.{u, v} Γ :=
  fun {_ _ _ _} f ↦ h f

/-- Monotonicity of `IsFullyCancelling` under subgroup inclusion. -/
theorem isFullyCancelling_mono.{u, v} {C : Type*} {Γ₁ Γ₂ : Subgroup (Equiv.Perm C)}
    (hΓ : Γ₁ ≤ Γ₂) (h : IsFullyCancelling.{u, v} Γ₂) : IsFullyCancelling.{u, v} Γ₁ :=
  fun f ↦ let ⟨q, hq⟩ := h f; ⟨q, hq.mono hΓ⟩

/-- Monotonicity of `IsFinitelyCancelling` under subgroup inclusion. -/
theorem isFinitelyCancelling_mono.{u, v} {C : Type*} {Γ₁ Γ₂ : Subgroup (Equiv.Perm C)}
    (hΓ : Γ₁ ≤ Γ₂) (h : IsFinitelyCancelling.{u, v} Γ₂) : IsFinitelyCancelling.{u, v} Γ₁ :=
  fun f ↦ let ⟨q, hq⟩ := h f; ⟨q, hq.mono hΓ⟩

/-- `IsFinitelyCancelling` is independent of universe levels `u, v`. -/
theorem isFinitelyCancelling_ulift.{u₁, v₁, u₂, v₂} {C : Type*}
    {Γ : Subgroup (Equiv.Perm C)} (h : IsFinitelyCancelling.{u₁, v₁} Γ) :
    IsFinitelyCancelling.{u₂, v₂} Γ := by
  intro A B hA hB f
  obtain ⟨nA, ⟨eA₀⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨nB, ⟨eB₀⟩⟩ := Finite.exists_equiv_fin B
  let eA : ULift.{u₁} (Fin nA) ≃ A := Equiv.ulift.trans eA₀.symm
  let eB : ULift.{v₁} (Fin nB) ≃ B := Equiv.ulift.trans eB₀.symm
  obtain ⟨q, hq⟩ := h (equivAction eA.symm eB.symm (Equiv.refl C) f)
  refine ⟨quotientAction eA eB q, ?_⟩
  have htr := (isEquivariantQuotient_equivAction_iff Γ eA eB
    (equivAction eA.symm eB.symm (Equiv.refl C) f) q).mpr hq
  have heq : equivAction eA eB (Equiv.refl C)
      (equivAction eA.symm eB.symm (Equiv.refl C) f) = f := by
    ext ⟨a, c⟩ <;> simp
  rwa [heq] at htr

end Cancelling

/-! ### Row slices and parallel bijections -/

section Parallel

/-- The `c`-row slice map `f|_c : A → B` given by `a ↦ (f (a, c)).1`. -/
@[expose] def rowMap {A B C : Type*} (f : A × C → B × C) (c : C) (a : A) : B :=
  (f (a, c)).1

/-- Evaluation rule for `rowMap`. -/
@[simp]
theorem rowMap_apply {A B C : Type*} (f : A × C → B × C) (c : C) (a : A) :
    rowMap f c a = (f (a, c)).1 :=
  rfl

/-- Row slice transforms naturally under `equivAction`. -/
theorem rowMap_equivAction {A A' B B' C C' : Type*}
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C') (f : A × C ≃ B × C) (c' : C') :
    rowMap (equivAction α β γ f) c' =
      fun a' ↦ β (rowMap f (γ.symm c') (α.symm a')) :=
  rfl

/-- A bijection `f : A × C ≃ B × C` is *parallel* if it preserves the `C`-coordinate. -/
def IsParallel {A B C : Type*} (f : A × C ≃ B × C) : Prop :=
  ∀ a c, (f (a, c)).2 = c

/-- Unfolding lemma for `IsParallel`. -/
theorem isParallel_iff {A B C : Type*} (f : A × C ≃ B × C) :
    IsParallel f ↔ ∀ a c, (f (a, c)).2 = c :=
  Iff.rfl

/-- Each row slice of a parallel bijection is a bijection `A ≃ B`. -/
@[expose] def rowEquiv {A B C : Type*} (f : A × C ≃ B × C) (hf : IsParallel f)
    (c : C) : A ≃ B where
  toFun := rowMap f c
  invFun := rowMap f.symm c
  left_inv a := by
    have h2 : (f (a, c)).2 = c := hf a c
    have h12 : ((f (a, c)).1, c) = f (a, c) := Prod.ext rfl h2.symm
    change (f.symm ((f (a, c)).1, c)).1 = a
    rw [h12, f.symm_apply_apply]
  right_inv b := by
    rcases hsymm : f.symm (b, c) with ⟨a, c'⟩
    have hfc : f (a, c') = (b, c) := by
      rw [← hsymm, f.apply_symm_apply]
    have hc : c' = c := (hf a c').symm.trans (congr_arg Prod.snd hfc)
    have ha : (f.symm (b, c)).1 = a := congr_arg Prod.fst hsymm
    change (f ((f.symm (b, c)).1, c)).1 = b
    rw [ha, ← hc]
    exact congr_arg Prod.fst hfc

/-- Evaluation rule for `rowEquiv`. -/
@[simp]
theorem rowEquiv_apply {A B C : Type*} (f : A × C ≃ B × C) (hf : IsParallel f)
    (c : C) (a : A) :
    rowEquiv f hf c a = rowMap f c a :=
  rfl

/-- Inverse evaluation rule for `rowEquiv`. -/
@[simp]
theorem rowEquiv_symm_apply {A B C : Type*} (f : A × C ≃ B × C) (hf : IsParallel f)
    (c : C) (b : B) :
    (rowEquiv f hf c).symm b = rowMap f.symm c b :=
  rfl

/-- Action preserves parallelism. -/
theorem isParallel_equivAction {A A' B B' C C' : Type*}
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C') {f : A × C ≃ B × C}
    (hf : IsParallel f) : IsParallel (equivAction α β γ f) := by
  intro a' c'
  simp [hf (α.symm a') (γ.symm c')]

/-- Row equivalence transforms via `quotientAction` under `equivAction`. -/
theorem rowEquiv_equivAction {A A' B B' C C' : Type*}
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C') {f : A × C ≃ B × C}
    (hf : IsParallel f) (c' : C') :
    rowEquiv (equivAction α β γ f) (isParallel_equivAction α β γ hf) c' =
      quotientAction α β (rowEquiv f hf (γ.symm c')) := by
  ext a'; rfl

/-- The inverse of a parallel bijection is parallel. -/
theorem isParallel_symm {A B C : Type*} {f : A × C ≃ B × C} (hf : IsParallel f) :
    IsParallel f.symm := by
  intro b c
  rcases hsymm : f.symm (b, c) with ⟨a, c'⟩
  have hfc : f (a, c') = (b, c) := by
    rw [← hsymm, f.apply_symm_apply]
  have hc : c' = c := (hf a c').symm.trans (congr_arg Prod.snd hfc)
  exact hc

end Parallel

/-! ### Division methods and `Equiv.Perm C`-action -/

section DivisionMethods

universe u

/-- A full *division method for `C`* associates to every bijection `f : A × C ≃ B × C`
a quotient bijection `Q(f) : A ≃ B` equivariantly under arbitrary bijections
`α : A ≃ A'` and `β : B ≃ B'`. -/
@[ext]
structure DivisionMethod (C : Type*) where
  /-- The quotient bijection assigned to `f : A × C ≃ B × C`. -/
  toFun : ∀ {A B : Type u}, (A × C ≃ B × C) → (A ≃ B)
  /-- Naturality under arbitrary bijections `α : A ≃ A'` and `β : B ≃ B'`. -/
  equivariant' : ∀ {A A' B B' : Type u} (f : A × C ≃ B × C) (α : A ≃ A') (β : B ≃ B'),
    toFun (equivAction α β (Equiv.refl C) f) = quotientAction α β (toFun f)

/-- A *finite division method for `C`* associates to every bijection
`f : A × C ≃ B × C` between finite sets a quotient bijection `Q(f) : A ≃ B`
equivariantly under arbitrary bijections `α : A ≃ A'` and `β : B ≃ B'`. -/
@[ext]
structure FiniteDivisionMethod (C : Type*) where
  /-- The quotient bijection assigned to a finite bijection `f : A × C ≃ B × C`. -/
  toFun : ∀ {A B : Type u} [Finite A] [Finite B], (A × C ≃ B × C) → (A ≃ B)
  /-- Naturality under arbitrary bijections `α : A ≃ A'` and `β : B ≃ B'`. -/
  equivariant' : ∀ {A A' B B' : Type u} [Finite A] [Finite B] [Finite A'] [Finite B']
    (f : A × C ≃ B × C) (α : A ≃ A') (β : B ≃ B'),
    toFun (equivAction α β (Equiv.refl C) f) = quotientAction α β (toFun f)

/-- Naturality lemma for `DivisionMethod`. -/
@[simp]
theorem DivisionMethod.equivariant {C : Type*} (Q : DivisionMethod.{u} C)
    {A A' B B' : Type u} (f : A × C ≃ B × C) (α : A ≃ A') (β : B ≃ B') :
    Q.toFun (equivAction α β (Equiv.refl C) f) = quotientAction α β (Q.toFun f) :=
  Q.equivariant' f α β

/-- Naturality lemma for `FiniteDivisionMethod`. -/
@[simp]
theorem FiniteDivisionMethod.equivariant {C : Type*} (Q : FiniteDivisionMethod.{u} C)
    {A A' B B' : Type u} [Finite A] [Finite B] [Finite A'] [Finite B']
    (f : A × C ≃ B × C) (α : A ≃ A') (β : B ≃ B') :
    Q.toFun (equivAction α β (Equiv.refl C) f) = quotientAction α β (Q.toFun f) :=
  Q.equivariant' f α β

/-- Restricting a full division method to finite sets gives a finite division method. -/
@[expose] def DivisionMethod.toFiniteDivisionMethod {C : Type*}
    (Q : DivisionMethod.{u} C) : FiniteDivisionMethod.{u} C where
  toFun {_ _ _ _} f := Q.toFun f
  equivariant' {_ _ _ _ _ _ _ _} f α β := Q.equivariant f α β

/-- Evaluation of `DivisionMethod.toFiniteDivisionMethod`. -/
@[simp]
theorem DivisionMethod.toFiniteDivisionMethod_toFun {C : Type*}
    (Q : DivisionMethod.{u} C) {A B : Type u} [Finite A] [Finite B]
    (f : A × C ≃ B × C) :
    Q.toFiniteDivisionMethod.toFun f = Q.toFun f :=
  rfl

/-- Every full division method produces `⊥`-equivariant quotients. -/
theorem DivisionMethod.isEquivariantQuotient_bot {C : Type*}
    (Q : DivisionMethod.{u} C) {A B : Type u} (f : A × C ≃ B × C) :
    IsEquivariantQuotient (⊥ : Subgroup (Equiv.Perm C)) f (Q.toFun f) := by
  intro α β γ hγ hsym
  rw [Subgroup.mem_bot] at hγ
  subst hγ
  have hsym' : equivAction α β (Equiv.refl C) f = f := hsym
  calc
    quotientAction α β (Q.toFun f) = Q.toFun (equivAction α β (Equiv.refl C) f) :=
      (Q.equivariant f α β).symm
    _ = Q.toFun f := by rw [hsym']

/-- Every finite division method produces `⊥`-equivariant quotients. -/
theorem FiniteDivisionMethod.isEquivariantQuotient_bot {C : Type*}
    (Q : FiniteDivisionMethod.{u} C) {A B : Type u} [Finite A] [Finite B]
    (f : A × C ≃ B × C) :
    IsEquivariantQuotient (⊥ : Subgroup (Equiv.Perm C)) f (Q.toFun f) := by
  intro α β γ hγ hsym
  rw [Subgroup.mem_bot] at hγ
  subst hγ
  have hsym' : equivAction α β (Equiv.refl C) f = f := hsym
  calc
    quotientAction α β (Q.toFun f) = Q.toFun (equivAction α β (Equiv.refl C) f) :=
      (Q.equivariant f α β).symm
    _ = Q.toFun f := by rw [hsym']

/-- Left action of `Equiv.Perm C` on `DivisionMethod C` via `(γ • Q)(f) = Q(f_{1, 1, γ⁻¹})`. -/
instance instMulActionPermDivisionMethod {C : Type*} :
    MulAction (Equiv.Perm C) (DivisionMethod.{u} C) where
  smul γ Q :=
    { toFun := fun f ↦ Q.toFun (equivAction (Equiv.refl _) (Equiv.refl _) γ⁻¹ f)
      equivariant' := fun f α β ↦ by
        have hcomm :
            equivAction (Equiv.refl _) (Equiv.refl _) γ⁻¹
              (equivAction α β (Equiv.refl C) f) =
            equivAction α β (Equiv.refl C)
              (equivAction (Equiv.refl _) (Equiv.refl _) γ⁻¹ f) := by
          ext ⟨a', c⟩ <;> rfl
        rw [hcomm, Q.equivariant] }
  one_smul Q := by
    ext A B f a
    have h1 : equivAction (Equiv.refl A) (Equiv.refl B)
        ((1 : Equiv.Perm C)⁻¹ : Equiv.Perm C) f = f := by
      ext ⟨x, c⟩ <;> simp [inv_one] <;> rfl
    change (Q.toFun (equivAction (Equiv.refl A) (Equiv.refl B) (1 : Equiv.Perm C)⁻¹ f)) a =
      Q.toFun f a
    rw [h1]
  mul_smul γ₁ γ₂ Q := by
    ext A B f a
    have hmul :
        equivAction (Equiv.refl A) (Equiv.refl B) ((γ₁ * γ₂)⁻¹ : Equiv.Perm C) f =
        equivAction (Equiv.refl A) (Equiv.refl B) (γ₂⁻¹ : Equiv.Perm C)
          (equivAction (Equiv.refl A) (Equiv.refl B) (γ₁⁻¹ : Equiv.Perm C) f) := by
      ext ⟨x, c⟩
      · simp [mul_inv_rev]; rfl
      · change (γ₁ * γ₂)⁻¹ (f (x, ((γ₁ * γ₂)⁻¹ : Equiv.Perm C).symm c)).2 =
          γ₂⁻¹ (γ₁⁻¹ (f (x, (γ₁⁻¹ : Equiv.Perm C).symm ((γ₂⁻¹ : Equiv.Perm C).symm c))).2)
        have hm : ∀ z : C, (γ₁ * γ₂)⁻¹ z = γ₂⁻¹ (γ₁⁻¹ z) := by
          intro z; rw [mul_inv_rev]; rfl
        have hms : ∀ z : C, ((γ₁ * γ₂)⁻¹ : Equiv.Perm C).symm z =
            (γ₁⁻¹ : Equiv.Perm C).symm ((γ₂⁻¹ : Equiv.Perm C).symm z) := by
          intro z
          change (γ₁ * γ₂) z = γ₁ (γ₂ z)
          rfl
        rw [hms, hm]
    change Q.toFun (equivAction (Equiv.refl A) (Equiv.refl B) (γ₁ * γ₂)⁻¹ f) a =
      Q.toFun (equivAction (Equiv.refl A) (Equiv.refl B) γ₂⁻¹
        (equivAction (Equiv.refl A) (Equiv.refl B) γ₁⁻¹ f)) a
    rw [hmul]

/-- Evaluation rule for the `Equiv.Perm C`-action on `DivisionMethod C`. -/
@[simp]
theorem DivisionMethod.smul_toFun {C : Type*} (γ : Equiv.Perm C)
    (Q : DivisionMethod.{u} C) {A B : Type u} (f : A × C ≃ B × C) :
    (γ • Q).toFun f = Q.toFun (equivAction (Equiv.refl A) (Equiv.refl B) γ⁻¹ f) :=
  rfl

/-- Left action of `Equiv.Perm C` on `FiniteDivisionMethod C`. -/
instance instMulActionPermFiniteDivisionMethod {C : Type*} :
    MulAction (Equiv.Perm C) (FiniteDivisionMethod.{u} C) where
  smul γ Q :=
    { toFun := fun {_ _ _ _} f ↦
        Q.toFun (equivAction (Equiv.refl _) (Equiv.refl _) γ⁻¹ f)
      equivariant' := fun {_ _ _ _ _ _ _ _} f α β ↦ by
        have hcomm :
            equivAction (Equiv.refl _) (Equiv.refl _) γ⁻¹
              (equivAction α β (Equiv.refl C) f) =
            equivAction α β (Equiv.refl C)
              (equivAction (Equiv.refl _) (Equiv.refl _) γ⁻¹ f) := by
          ext ⟨a', c⟩ <;> rfl
        rw [hcomm, Q.equivariant] }
  one_smul Q := by
    ext A B hA hB f a
    have h1 : equivAction (Equiv.refl A) (Equiv.refl B)
        ((1 : Equiv.Perm C)⁻¹ : Equiv.Perm C) f = f := by
      ext ⟨x, c⟩ <;> simp [inv_one] <;> rfl
    change (Q.toFun (equivAction (Equiv.refl A) (Equiv.refl B) (1 : Equiv.Perm C)⁻¹ f)) a =
      Q.toFun f a
    rw [h1]
  mul_smul γ₁ γ₂ Q := by
    ext A B hA hB f a
    have hmul :
        equivAction (Equiv.refl A) (Equiv.refl B) ((γ₁ * γ₂)⁻¹ : Equiv.Perm C) f =
        equivAction (Equiv.refl A) (Equiv.refl B) (γ₂⁻¹ : Equiv.Perm C)
          (equivAction (Equiv.refl A) (Equiv.refl B) (γ₁⁻¹ : Equiv.Perm C) f) := by
      ext ⟨x, c⟩
      · simp [mul_inv_rev]; rfl
      · change (γ₁ * γ₂)⁻¹ (f (x, ((γ₁ * γ₂)⁻¹ : Equiv.Perm C).symm c)).2 =
          γ₂⁻¹ (γ₁⁻¹ (f (x, (γ₁⁻¹ : Equiv.Perm C).symm ((γ₂⁻¹ : Equiv.Perm C).symm c))).2)
        have hm : ∀ z : C, (γ₁ * γ₂)⁻¹ z = γ₂⁻¹ (γ₁⁻¹ z) := by
          intro z; rw [mul_inv_rev]; rfl
        have hms : ∀ z : C, ((γ₁ * γ₂)⁻¹ : Equiv.Perm C).symm z =
            (γ₁⁻¹ : Equiv.Perm C).symm ((γ₂⁻¹ : Equiv.Perm C).symm z) := by
          intro z
          change (γ₁ * γ₂) z = γ₁ (γ₂ z)
          rfl
        rw [hms, hm]
    change Q.toFun (equivAction (Equiv.refl A) (Equiv.refl B) (γ₁ * γ₂)⁻¹ f) a =
      Q.toFun (equivAction (Equiv.refl A) (Equiv.refl B) γ₂⁻¹
        (equivAction (Equiv.refl A) (Equiv.refl B) γ₁⁻¹ f)) a
    rw [hmul]

/-- Evaluation rule for the `Equiv.Perm C`-action on `FiniteDivisionMethod C`. -/
@[simp]
theorem FiniteDivisionMethod.smul_toFun {C : Type*} (γ : Equiv.Perm C)
    (Q : FiniteDivisionMethod.{u} C) {A B : Type u} [Finite A] [Finite B]
    (f : A × C ≃ B × C) :
    (γ • Q).toFun f = Q.toFun (equivAction (Equiv.refl A) (Equiv.refl B) γ⁻¹ f) :=
  rfl

end DivisionMethods

end Papers.arxiv_1704_04089
