module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajeet Bajpai, Peter G. Doyle,
   "Equivariant division", arXiv:1704.04089v1, https://arxiv.org/abs/1704.04089. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.RelClasses
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_1704_04089.Defs
public import Papers.arxiv_1704_04089.FinitelyCancelling
public import Papers.arxiv_1704_04089.FullyCancelling

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Division Orders, Division by Three, Parallelization, and Special Cases

This module formalizes Sections 6.2–6.4 of Bajpai and Doyle, *Equivariant division*
(`arXiv:1704.04089v1`), under standard Lean axioms:

1. **Deducing an ordering from a division method** (`equi.tex:820-1051`):
   - General row-preservation observation (`DivisionMethod.rowMap_equivAction_eq`,
     `FiniteDivisionMethod.rowMap_equivAction_eq`).
   - Action of `Equiv.Perm C` on `LinearOrder C` (`permLinearOrder`) and formal statements of
     `EquivariantOrderProblem` (Problem 1) and `EquivariantPointProblem` (Problem 2).
   - Positive solution for `Nat.card C = 3`: construction of `tripleBijection`, `S₃` symmetry
     identities, invariant `distinguishedPoint`, `equivariantPointProblem_of_card_eq_three`,
     the infinite `pairInfiniteBijection`, strict total order `canonicalOrderLt`, equivariant
     `canonicalLinearOrder`, and `equivariantOrderProblem_of_card_eq_three`.
2. **Parallelizing a bijection** (`equi.tex:1075-1090`):
   - Formal statement of `ParallelizingPreservesQuotientProblem`, its converse
     `isEquivariantQuotient_of_fpParallel`, and sufficiency under finite cancellation.
3. **Special cases** (`equi.tex:1091-1108`):
   - Necessity of `Nat.Coprime k n.factorial` (`coprime_factorial_of_cancelling_card`), and
     sufficiency for `n = 1` (`exists_equivariantQuotient_one`) and `n = 2` with `Odd k`
     (`exists_equivariantQuotient_two`).

## Main declarations

- `Papers.arxiv_1704_04089.permLinearOrder`,
  `Papers.arxiv_1704_04089.EquivariantOrderProblem`,
  `Papers.arxiv_1704_04089.EquivariantPointProblem`.
- `Papers.arxiv_1704_04089.tripleBijection`,
  `Papers.arxiv_1704_04089.distinguishedPoint`,
  `Papers.arxiv_1704_04089.equivariantPointProblem_of_card_eq_three`.
- `Papers.arxiv_1704_04089.pairInfiniteBijection`,
  `Papers.arxiv_1704_04089.canonicalOrderLt`,
  `Papers.arxiv_1704_04089.canonicalLinearOrder`,
  `Papers.arxiv_1704_04089.equivariantOrderProblem_of_card_eq_three`.
- `Papers.arxiv_1704_04089.ParallelizingPreservesQuotientProblem`.
- `Papers.arxiv_1704_04089.coprime_factorial_of_cancelling_card`,
  `Papers.arxiv_1704_04089.exists_equivariantQuotient_one`,
  `Papers.arxiv_1704_04089.exists_equivariantQuotient_two`.

## Source correspondence

- Section 6.2, Problems 1–2 (`equi.tex:870-880, 899-1049`):
  `EquivariantOrderProblem`, `EquivariantPointProblem`, `DivisionMethod.rowMap_equivAction_eq`,
  `FiniteDivisionMethod.rowMap_equivAction_eq`, `tripleBijection`, `distinguishedPoint`,
  `equivariantPointProblem_of_card_eq_three`, `pairInfiniteBijection`, `canonicalOrderLt`,
  `canonicalLinearOrder`, `equivariantOrderProblem_of_card_eq_three`.
- Section 6.3, Problem 3 (`equi.tex:266-267, 1075-1090`):
  `ParallelizingPreservesQuotientProblem`, `isEquivariantQuotient_of_fpParallel`,
  `parallelizingPreservesQuotientProblem_of_isFinitelyCancelling`,
  `parallelizingPreservesQuotientProblem_bot`.
- Section 6.4 (`equi.tex:1096-1103`): `coprime_factorial_iff_forall_prime_lt`,
  `coprime_factorial_of_cancelling_card`, `exists_equivariantQuotient_one`,
  `exists_equivariantQuotient_two`, `exists_equivariantQuotient_two_of_coprime`.
-/

public section

namespace Papers.arxiv_1704_04089

/-! ### General row preservation and `Equiv.Perm C`-action on `LinearOrder C` -/

section GeneralMethod

universe u

/-- If a full division method `Q` returns the `c`-row slice of `f`, then it returns the `c`-row
slice of `equivAction α β (Equiv.refl C) f` for all bijections `α` and `β`. -/
theorem DivisionMethod.rowMap_equivAction_eq {C : Type*} (Q : DivisionMethod.{u} C)
    {A A' B B' : Type u} (f : A × C ≃ B × C) (c : C)
    (hf : ∀ a : A, Q.toFun f a = rowMap f c a)
    (α : A ≃ A') (β : B ≃ B') (a' : A') :
    Q.toFun (equivAction α β (Equiv.refl C) f) a' =
      rowMap (equivAction α β (Equiv.refl C) f) c a' := by
  rw [Q.equivariant f α β, quotientAction_apply, hf (α.symm a')]
  rfl

/-- If a finite division method `Q` returns the `c`-row slice of `f`, then it returns the
`c`-row slice of `equivAction α β (Equiv.refl C) f` for all finite bijections `α` and `β`. -/
theorem FiniteDivisionMethod.rowMap_equivAction_eq {C : Type*} (Q : FiniteDivisionMethod.{u} C)
    {A A' B B' : Type u} [Finite A] [Finite B] [Finite A'] [Finite B']
    (f : A × C ≃ B × C) (c : C) (hf : ∀ a : A, Q.toFun f a = rowMap f c a)
    (α : A ≃ A') (β : B ≃ B') (a' : A') :
    Q.toFun (equivAction α β (Equiv.refl C) f) a' =
      rowMap (equivAction α β (Equiv.refl C) f) c a' := by
  rw [Q.equivariant f α β, quotientAction_apply, hf (α.symm a')]
  rfl

/-- Restricting a transformed full division method `γ • Q` to finite sets commutes with the
`Equiv.Perm C`-action. -/
@[simp]
theorem DivisionMethod.smul_toFiniteDivisionMethod {C : Type*} (γ : Equiv.Perm C)
    (Q : DivisionMethod.{u} C) :
    (γ • Q).toFiniteDivisionMethod = γ • Q.toFiniteDivisionMethod := by
  ext A B _ _ f a; rfl

/-- Transport of a `LinearOrder C` along a permutation `γ : Equiv.Perm C`, defined by
`x ≤ y ↔ γ⁻¹ x ≤_{ord} γ⁻¹ y`. -/
@[expose, instance_reducible]
def permLinearOrder {C : Type*} (γ : Equiv.Perm C) (ord : LinearOrder C) : LinearOrder C :=
  @LinearOrder.lift' C C ord γ.symm γ.symm.injective

/-- Definitional characterization of `permLinearOrder`. -/
theorem permLinearOrder_def {C : Type*} (γ : Equiv.Perm C) (ord : LinearOrder C) :
    permLinearOrder γ ord = @LinearOrder.lift' C C ord γ.symm γ.symm.injective :=
  rfl

/-- Order comparison (`≤`) under `permLinearOrder γ ord`. -/
@[simp]
theorem permLinearOrder_le_iff {C : Type*} (γ : Equiv.Perm C) (ord : LinearOrder C)
    (x y : C) :
    @LE.le C (permLinearOrder γ ord).toLE x y ↔ @LE.le C ord.toLE (γ⁻¹ x) (γ⁻¹ y) :=
  Iff.rfl

/-- Strict order comparison (`<`) under `permLinearOrder γ ord`. -/
@[simp]
theorem permLinearOrder_lt_iff {C : Type*} (γ : Equiv.Perm C) (ord : LinearOrder C)
    (x y : C) :
    @LT.lt C (permLinearOrder γ ord).toLT x y ↔ @LT.lt C ord.toLT (γ⁻¹ x) (γ⁻¹ y) :=
  Iff.rfl

/-- The identity permutation acts trivially under `permLinearOrder`. -/
@[simp]
theorem permLinearOrder_one {C : Type*} (ord : LinearOrder C) :
    permLinearOrder 1 ord = ord :=
  LinearOrder.ext fun _ _ ↦ Iff.rfl

/-- Composition law for `permLinearOrder` as a left action of `Equiv.Perm C`. -/
theorem permLinearOrder_mul {C : Type*} (γ₁ γ₂ : Equiv.Perm C) (ord : LinearOrder C) :
    permLinearOrder (γ₁ * γ₂) ord = permLinearOrder γ₁ (permLinearOrder γ₂ ord) :=
  LinearOrder.ext fun x y ↦ by simp only [permLinearOrder_le_iff, Equiv.Perm.inv_def]; rfl

/-- Whether there exists an `Equiv.Perm C`-equivariant map associating a `LinearOrder C` to
every full division method `DivisionMethod.{u} C`. -/
def EquivariantOrderProblem (C : Type*) : Prop :=
  ∃ F : DivisionMethod.{u} C → LinearOrder C,
    ∀ (γ : Equiv.Perm C) (Q : DivisionMethod.{u} C), F (γ • Q) = permLinearOrder γ (F Q)

/-- Unfolding lemma for `EquivariantOrderProblem`. -/
theorem equivariantOrderProblem_iff (C : Type*) :
    EquivariantOrderProblem.{u} C ↔
      ∃ F : DivisionMethod.{u} C → LinearOrder C,
        ∀ (γ : Equiv.Perm C) (Q : DivisionMethod.{u} C),
          F (γ • Q) = permLinearOrder γ (F Q) :=
  Iff.rfl

/-- Whether there exists an `Equiv.Perm C`-equivariant map associating a point in `C` to
every finite division method `FiniteDivisionMethod.{u} C`. -/
def EquivariantPointProblem (C : Type*) : Prop :=
  ∃ P : FiniteDivisionMethod.{u} C → C,
    ∀ (γ : Equiv.Perm C) (Q : FiniteDivisionMethod.{u} C), P (γ • Q) = γ (P Q)

/-- Unfolding lemma for `EquivariantPointProblem`. -/
theorem equivariantPointProblem_iff (C : Type*) :
    EquivariantPointProblem.{u} C ↔
      ∃ P : FiniteDivisionMethod.{u} C → C,
        ∀ (γ : Equiv.Perm C) (Q : FiniteDivisionMethod.{u} C), P (γ • Q) = γ (P Q) :=
  Iff.rfl

end GeneralMethod

/-! ### Division by three: distinguished basepoint -/

section DivisionByThreePoint

universe u

/-- Lift a permutation on `α` to `ULift.{u} α`. -/
@[expose] def uliftPerm {α : Type*} (σ : Equiv.Perm α) : Equiv.Perm (ULift.{u} α) :=
  (Equiv.ulift.trans σ).trans Equiv.ulift.symm

/-- Definitional characterization of `uliftPerm`. -/
theorem uliftPerm_def {α : Type*} (σ : Equiv.Perm α) :
    uliftPerm.{u} σ = (Equiv.ulift.trans σ).trans Equiv.ulift.symm :=
  rfl

/-- Evaluation rule for `uliftPerm`. -/
@[simp]
theorem uliftPerm_apply {α : Type*} (σ : Equiv.Perm α) (x : ULift.{u} α) :
    uliftPerm.{u} σ x = ⟨σ x.down⟩ :=
  rfl

/-- Inverse evaluation rule for `uliftPerm`. -/
@[simp]
theorem uliftPerm_symm_apply {α : Type*} (σ : Equiv.Perm α) (x : ULift.{u} α) :
    (uliftPerm.{u} σ).symm x = ⟨σ.symm x.down⟩ :=
  rfl

/-- The `3 × 3` division problem `f[x, y, z]` on `C` parametrized by `e : Fin 3 ≃ C`, sending
`(⟨j⟩, e i) ↦ (⟨j + i⟩, e i)`. -/
@[expose] def tripleBijection {C : Type*} (e : Fin 3 ≃ C) :
    ULift.{u} (Fin 3) × C ≃ ULift.{u} (Fin 3) × C where
  toFun p := (⟨p.1.down + e.symm p.2⟩, p.2)
  invFun p := (⟨p.1.down - e.symm p.2⟩, p.2)
  left_inv p := Prod.ext (by ext; simp) rfl
  right_inv p := Prod.ext (by ext; simp) rfl

/-- Evaluation rule for `tripleBijection`. -/
@[simp]
theorem tripleBijection_apply {C : Type*} (e : Fin 3 ≃ C) (j : Fin 3) (c : C) :
    tripleBijection.{u} e (⟨j⟩, c) = (⟨j + e.symm c⟩, c) :=
  rfl

/-- Inverse evaluation rule for `tripleBijection`. -/
@[simp]
theorem tripleBijection_symm_apply {C : Type*} (e : Fin 3 ≃ C) (k : Fin 3) (c : C) :
    (tripleBijection.{u} e).symm (⟨k⟩, c) = (⟨k - e.symm c⟩, c) :=
  rfl

/-- `tripleBijection e` is a parallel bijection. -/
theorem tripleBijection_isParallel {C : Type*} (e : Fin 3 ≃ C) :
    IsParallel (tripleBijection.{u} e) :=
  (isParallel_iff _).mpr fun _ _ ↦ rfl

/-- Row slice of `tripleBijection e` at `e i` adds `i` modulo `3`. -/
theorem rowMap_tripleBijection_apply {C : Type*} (e : Fin 3 ≃ C) (i j : Fin 3) :
    rowMap (tripleBijection.{u} e) (e i) ⟨j⟩ = ⟨j + i⟩ := by
  simp [rowMap_apply]

/-- Cyclic shift identity `f[x, y, z]_{1, (0, 1, 2)} = f[z, x, y]`. -/
theorem equivAction_one_finRotate_tripleBijection {C : Type*} (e : Fin 3 ≃ C) :
    equivAction (1 : Equiv.Perm (ULift.{u} (Fin 3))) (uliftPerm.{u} (finRotate 3))
      (1 : Equiv.Perm C) (tripleBijection.{u} e) =
      tripleBijection.{u} ((finRotate 3).symm.trans e) := by
  refine Equiv.ext fun ⟨⟨j⟩, c⟩ ↦ Prod.ext ?_ rfl
  congr 1; simp [Equiv.Perm.one_def, finRotate_apply, add_assoc]

private theorem fin3_swap12_add (j i : Fin 3) :
    Equiv.swap (1 : Fin 3) 2 (Equiv.swap (1 : Fin 3) 2 j + i) =
      j + Equiv.swap (1 : Fin 3) 2 i := by
  revert i j; decide

/-- Swap identity `f[x, y, z]_{(1, 2), (1, 2)} = f[x, z, y]`. -/
theorem equivAction_swap_tripleBijection {C : Type*} (e : Fin 3 ≃ C) :
    equivAction (uliftPerm.{u} (Equiv.swap 1 2)) (uliftPerm.{u} (Equiv.swap 1 2))
      (1 : Equiv.Perm C) (tripleBijection.{u} e) =
      tripleBijection.{u} ((Equiv.swap 1 2).trans e) := by
  refine Equiv.ext fun ⟨⟨j⟩, c⟩ ↦ Prod.ext ?_ rfl
  congr 1; simpa [Equiv.Perm.one_def] using fin3_swap12_add j (e.symm c)

/-- Rotational symmetry `f[x, y, z]_{(0, 1, 2), (0, 1, 2)} = f[x, y, z]`. -/
theorem equivAction_finRotate_tripleBijection {C : Type*} (e : Fin 3 ≃ C) :
    equivAction (uliftPerm.{u} (finRotate 3)) (uliftPerm.{u} (finRotate 3))
      (1 : Equiv.Perm C) (tripleBijection.{u} e) = tripleBijection.{u} e := by
  refine Equiv.ext fun ⟨⟨j⟩, c⟩ ↦ Prod.ext ?_ rfl
  congr 1
  simp only [equivAction_apply, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply,
    uliftPerm_symm_apply, tripleBijection_apply, uliftPerm_apply, finRotate_apply,
    finRotate_symm_apply]
  rw [add_right_comm, sub_add_cancel]

/-- Action of `γ⁻¹` on `C` shifts the parametrization of `tripleBijection` to
`e.trans γ.symm`. -/
theorem equivAction_inv_tripleBijection {C : Type*} (e : Fin 3 ≃ C) (γ : Equiv.Perm C) :
    equivAction (1 : Equiv.Perm (ULift.{u} (Fin 3))) (1 : Equiv.Perm (ULift.{u} (Fin 3)))
      γ⁻¹ (tripleBijection.{u} e) = tripleBijection.{u} (e.trans γ.symm) := by
  refine Equiv.ext fun ⟨⟨j⟩, c⟩ ↦ Prod.ext rfl ?_
  simp [Equiv.Perm.one_def, Equiv.Perm.inv_def]

private theorem fin3_commute_finRotate_eq (σ : Equiv.Perm (Fin 3))
    (hσ : ∀ j : Fin 3, finRotate 3 (σ ((finRotate 3).symm j)) = σ j) :
    ∃ i : Fin 3, ∀ j : Fin 3, σ j = j + i := by
  refine ⟨σ 0, fun j ↦ ?_⟩
  have h1 : σ 1 = 1 + σ 0 := by
    have := hσ 1
    have h01 : (finRotate 3).symm (1 : Fin 3) = 0 := by decide
    rw [h01, finRotate_apply] at this; rw [← this, add_comm]
  have h2 : σ 2 = 2 + σ 0 := by
    have := hσ 2
    have h12 : (finRotate 3).symm (2 : Fin 3) = 1 := by decide
    rw [h12, finRotate_apply, h1] at this; rw [← this, add_right_comm]; rfl
  fin_cases j <;> [simp; exact h1; exact h2]

private theorem tripleBijection_rowMap_inj {C : Type*} (e : Fin 3 ≃ C) {c₁ c₂ : C}
    (h : ∀ a : ULift.{u} (Fin 3),
      rowMap (tripleBijection.{u} e) c₁ a = rowMap (tripleBijection.{u} e) c₂ a) :
    c₁ = c₂ := by
  have h0 := congrArg ULift.down (h ⟨0⟩)
  simp only [rowMap_apply, tripleBijection_apply, zero_add] at h0
  exact e.symm.injective h0

/-- For any finite division method `Q` and `e : Fin 3 ≃ C`, `Q (tripleBijection e)` agrees
with a unique row slice of `tripleBijection e`. -/
theorem exists_unique_rowMap_tripleBijection {C : Type*}
    (Q : FiniteDivisionMethod.{u} C) (e : Fin 3 ≃ C) :
    ∃! c : C, ∀ a : ULift.{u} (Fin 3),
      Q.toFun (tripleBijection.{u} e) a = rowMap (tripleBijection.{u} e) c a := by
  have hq : quotientAction (uliftPerm.{u} (finRotate 3)) (uliftPerm.{u} (finRotate 3))
      (Q.toFun (tripleBijection.{u} e)) = Q.toFun (tripleBijection.{u} e) := by
    have h1 : (1 : Equiv.Perm C) = Equiv.refl C := rfl
    have heq := equivAction_finRotate_tripleBijection.{u} e
    rw [h1] at heq
    rw [← Q.equivariant (tripleBijection.{u} e)
      (uliftPerm.{u} (finRotate 3)) (uliftPerm.{u} (finRotate 3)), heq]
  let σ : Equiv.Perm (Fin 3) :=
    (Equiv.ulift.{u, 0}.symm.trans (Q.toFun (tripleBijection.{u} e))).trans Equiv.ulift.{u, 0}
  have hσ : ∀ j : Fin 3, finRotate 3 (σ ((finRotate 3).symm j)) = σ j := fun j ↦ by
    simpa [σ, quotientAction_apply] using congrArg (fun q ↦ (q ⟨j⟩).down) hq
  obtain ⟨i, hi⟩ := fin3_commute_finRotate_eq σ hσ
  refine ⟨e i, fun ⟨j⟩ ↦ ULift.ext (by simpa [σ] using hi j), fun c' hc' ↦ ?_⟩
  exact tripleBijection_rowMap_inj e fun ⟨j⟩ ↦
    (hc' ⟨j⟩).symm.trans (ULift.ext (by simpa [σ] using hi j))

private theorem tripleBijection_rowMap_inv_finRotate {C : Type*}
    (Q : FiniteDivisionMethod.{u} C) (e : Fin 3 ≃ C) (c : C)
    (hc : ∀ a, Q.toFun (tripleBijection.{u} e) a = rowMap (tripleBijection.{u} e) c a) :
    ∀ a, Q.toFun (tripleBijection.{u} ((finRotate 3).symm.trans e)) a =
      rowMap (tripleBijection.{u} ((finRotate 3).symm.trans e)) c a := by
  intro a
  have h1 : (1 : Equiv.Perm C) = Equiv.refl C := rfl
  have heq := equivAction_one_finRotate_tripleBijection.{u} e
  rw [h1] at heq; rw [← heq]
  exact Q.rowMap_equivAction_eq (tripleBijection.{u} e) c hc
    (1 : Equiv.Perm (ULift.{u} (Fin 3))) (uliftPerm.{u} (finRotate 3)) a

private theorem tripleBijection_rowMap_inv_swap {C : Type*}
    (Q : FiniteDivisionMethod.{u} C) (e : Fin 3 ≃ C) (c : C)
    (hc : ∀ a, Q.toFun (tripleBijection.{u} e) a = rowMap (tripleBijection.{u} e) c a) :
    ∀ a, Q.toFun (tripleBijection.{u} ((Equiv.swap 1 2).trans e)) a =
      rowMap (tripleBijection.{u} ((Equiv.swap 1 2).trans e)) c a := by
  intro a
  have h1 : (1 : Equiv.Perm C) = Equiv.refl C := rfl
  have heq := equivAction_swap_tripleBijection.{u} e
  rw [h1] at heq; rw [← heq]
  exact Q.rowMap_equivAction_eq (tripleBijection.{u} e) c hc
    (uliftPerm.{u} (Equiv.swap 1 2)) (uliftPerm.{u} (Equiv.swap 1 2)) a

private theorem perm_fin3_mem_generators (σ : Equiv.Perm (Fin 3)) :
    let r := (finRotate 3).symm
    let s := Equiv.swap (1 : Fin 3) 2
    σ = 1 ∨ σ = r ∨ σ = r.trans r ∨ σ = s ∨ σ = r.trans s ∨
      σ = (r.trans r).trans s := by
  revert σ; decide

private theorem tripleBijection_rowMap_all_equiv {C : Type*}
    (Q : FiniteDivisionMethod.{u} C) (e₁ e₂ : Fin 3 ≃ C) (c : C)
    (hc : ∀ a, Q.toFun (tripleBijection.{u} e₁) a = rowMap (tripleBijection.{u} e₁) c a) :
    ∀ a, Q.toFun (tripleBijection.{u} e₂) a = rowMap (tripleBijection.{u} e₂) c a := by
  let σ : Equiv.Perm (Fin 3) := e₂.trans e₁.symm
  have he : σ.trans e₁ = e₂ := by ext i; simp [σ]
  rw [← he]
  rcases perm_fin3_mem_generators σ with h | h | h | h | h | h
  · have he1 : (1 : Equiv.Perm (Fin 3)).trans e₁ = e₁ := by ext i; rfl
    rw [h, he1]; exact hc
  · rw [h]; exact tripleBijection_rowMap_inv_finRotate Q e₁ c hc
  · rw [h, Equiv.trans_assoc]
    exact tripleBijection_rowMap_inv_finRotate Q _ c
      (tripleBijection_rowMap_inv_finRotate Q e₁ c hc)
  · rw [h]; exact tripleBijection_rowMap_inv_swap Q e₁ c hc
  · rw [h, Equiv.trans_assoc]
    exact tripleBijection_rowMap_inv_finRotate Q _ c
      (tripleBijection_rowMap_inv_swap Q e₁ c hc)
  · rw [h, Equiv.trans_assoc, Equiv.trans_assoc]
    exact tripleBijection_rowMap_inv_finRotate Q _ c
      (tripleBijection_rowMap_inv_finRotate Q _ c
        (tripleBijection_rowMap_inv_swap Q e₁ c hc))

/-- The distinguished basepoint `distinguishedPoint hc Q : C` associated to any finite division
method `Q` when `Nat.card C = 3`. -/
noncomputable def distinguishedPoint {C : Type*} (hc : Nat.card C = 3)
    (Q : FiniteDivisionMethod.{u} C) : C :=
  let _ : Finite C := Nat.finite_of_card_ne_zero (by omega)
  let e : Fin 3 ≃ C :=
    ((Nat.equivFinOfCardPos (by omega : Nat.card C ≠ 0)).trans (finCongr hc)).symm
  (exists_unique_rowMap_tripleBijection Q e).choose

/-- For every `e : Fin 3 ≃ C`, `Q (tripleBijection e)` equals the row slice at
`distinguishedPoint hc Q`. -/
theorem distinguishedPoint_spec {C : Type*} (hc : Nat.card C = 3)
    (Q : FiniteDivisionMethod.{u} C) (e : Fin 3 ≃ C) (a : ULift.{u} (Fin 3)) :
    Q.toFun (tripleBijection.{u} e) a =
      rowMap (tripleBijection.{u} e) (distinguishedPoint hc Q) a := by
  let _ : Finite C := Nat.finite_of_card_ne_zero (by omega)
  let e₀ : Fin 3 ≃ C :=
    ((Nat.equivFinOfCardPos (by omega : Nat.card C ≠ 0)).trans (finCongr hc)).symm
  have hspec := (exists_unique_rowMap_tripleBijection Q e₀).choose_spec.1
  exact tripleBijection_rowMap_all_equiv Q e₀ e (distinguishedPoint hc Q) hspec a

/-- Uniqueness characterization of `distinguishedPoint hc Q`: any `c : C` whose row slice of
`tripleBijection e` agrees with `Q (tripleBijection e)` equals `distinguishedPoint hc Q`. -/
theorem distinguishedPoint_eq_of_rowMap {C : Type*} (hc : Nat.card C = 3)
    (Q : FiniteDivisionMethod.{u} C) (e : Fin 3 ≃ C) (c : C)
    (h : ∀ a : ULift.{u} (Fin 3),
      Q.toFun (tripleBijection.{u} e) a = rowMap (tripleBijection.{u} e) c a) :
    distinguishedPoint hc Q = c :=
  tripleBijection_rowMap_inj e fun a ↦
    (distinguishedPoint_spec hc Q e a).symm.trans (h a)

/-- Equivariance of `distinguishedPoint`:
`distinguishedPoint hc (γ • Q) = γ (distinguishedPoint hc Q)`. -/
@[simp]
theorem distinguishedPoint_smul {C : Type*} (hc : Nat.card C = 3)
    (γ : Equiv.Perm C) (Q : FiniteDivisionMethod.{u} C) :
    distinguishedPoint hc (γ • Q) = γ (distinguishedPoint hc Q) := by
  let _ : Finite C := Nat.finite_of_card_ne_zero (by omega)
  let e : Fin 3 ≃ C :=
    ((Nat.equivFinOfCardPos (by omega : Nat.card C ≠ 0)).trans (finCongr hc)).symm
  refine distinguishedPoint_eq_of_rowMap hc (γ • Q) e (γ (distinguishedPoint hc Q)) fun a ↦ ?_
  have h1 : (1 : Equiv.Perm (ULift.{u} (Fin 3))) = Equiv.refl (ULift.{u} (Fin 3)) := rfl
  rw [FiniteDivisionMethod.smul_toFun, ← h1, equivAction_inv_tripleBijection,
    distinguishedPoint_spec hc Q (e.trans γ.symm) a]
  rcases a with ⟨j⟩
  simp [rowMap_apply]

/-- Whenever `Nat.card C = 3`, `EquivariantPointProblem C` holds: there exists an
`Equiv.Perm C`-equivariant map `FiniteDivisionMethod C → C`. -/
theorem equivariantPointProblem_of_card_eq_three {C : Type*} (hc : Nat.card C = 3) :
    EquivariantPointProblem.{u} C :=
  ⟨distinguishedPoint hc, fun γ Q ↦ distinguishedPoint_smul hc γ Q⟩

end DivisionByThreePoint

/-! ### Division by three: canonical total order -/

section DivisionByThreeOrder

universe u

private theorem card_three_cover {C : Type*} (hc : Nat.card C = 3) {c₀ x y : C}
    (hx : x ≠ c₀) (hy : y ≠ c₀) (hxy : x ≠ y) (c : C) :
    c = x ∨ c = y ∨ c = c₀ := by
  let _ : Finite C := Nat.finite_of_card_ne_zero (by omega)
  let _ := Classical.decEq C
  let _ := Fintype.ofFinite C
  have hcard : Fintype.card C = 3 := (Nat.card_eq_fintype_card.symm).trans hc
  let s : Finset C := {x, y, c₀}
  have hs : s.card = 3 := by simp [s, hx, hy, hxy]
  have huniv : s = Finset.univ := Finset.eq_univ_of_card s (hs.trans hcard.symm)
  simpa [s] using (huniv ▸ Finset.mem_univ c : c ∈ s)

private theorem nat_cases_three (n : ℕ) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ ∃ k : ℕ, n = k + 3 :=
  if h0 : n = 0 then Or.inl h0
  else if h1 : n = 1 then Or.inr (Or.inl h1)
  else if h2 : n = 2 then Or.inr (Or.inr (Or.inl h2))
  else Or.inr (Or.inr (Or.inr ⟨n - 3, by omega⟩))

private def pairInfiniteToFun {C : Type*} [DecidableEq C] (c₀ x y : C) :
    ULift.{u} ℕ × C → ULift.{u} (Fin 2 ⊕ ℕ) × C
  | (⟨n⟩, c) =>
    if c = x then
      match n with
      | 0 => (⟨Sum.inl 0⟩, x)
      | 1 => (⟨Sum.inl 0⟩, y)
      | 2 => (⟨Sum.inl 0⟩, c₀)
      | k + 3 => (⟨Sum.inr k⟩, x)
    else if c = y then
      match n with
      | 0 => (⟨Sum.inl 1⟩, y)
      | 1 => (⟨Sum.inl 1⟩, x)
      | 2 => (⟨Sum.inl 1⟩, c₀)
      | k + 3 => (⟨Sum.inr k⟩, y)
    else
      (⟨Sum.inr n⟩, c)

private def pairInfiniteInvFun {C : Type*} [DecidableEq C] (x y : C) :
    ULift.{u} (Fin 2 ⊕ ℕ) × C → ULift.{u} ℕ × C
  | (⟨Sum.inl 0⟩, c) =>
    if c = x then (⟨0⟩, x) else if c = y then (⟨1⟩, x) else (⟨2⟩, x)
  | (⟨Sum.inl 1⟩, c) =>
    if c = y then (⟨0⟩, y) else if c = x then (⟨1⟩, y) else (⟨2⟩, y)
  | (⟨Sum.inr k⟩, c) =>
    if c = x then (⟨k + 3⟩, x) else if c = y then (⟨k + 3⟩, y) else (⟨k⟩, c)

/-- The infinite `3 × ℕ` division bijection `f[x, y]` for `Nat.card C = 3`, associating
`Sum.inl 0` with `x`, `Sum.inl 1` with `y`, and sending the third row `c₀` parallel to
`ULift ℕ` via `Sum.inr`. -/
noncomputable def pairInfiniteBijection {C : Type*} (hc : Nat.card C = 3)
    (c₀ x y : C) (hx : x ≠ c₀) (hy : y ≠ c₀) (hxy : x ≠ y) :
    ULift.{u} ℕ × C ≃ ULift.{u} (Fin 2 ⊕ ℕ) × C :=
  let _ := Classical.decEq C
  { toFun := pairInfiniteToFun.{u} c₀ x y
    invFun := pairInfiniteInvFun.{u} x y
    left_inv := fun ⟨⟨n⟩, c⟩ ↦ by
      rcases card_three_cover hc hx hy hxy c with rfl | rfl | rfl
      · rcases nat_cases_three n with rfl | rfl | rfl | ⟨k, rfl⟩ <;>
          simp [pairInfiniteToFun, pairInfiniteInvFun, hx.symm, hy.symm, hxy.symm]
      · rcases nat_cases_three n with rfl | rfl | rfl | ⟨k, rfl⟩ <;>
          simp [pairInfiniteToFun, pairInfiniteInvFun, hx.symm, hy.symm, hxy, hxy.symm]
      · simp [pairInfiniteToFun, pairInfiniteInvFun, hx.symm, hy.symm]
    right_inv := fun ⟨⟨z⟩, c⟩ ↦ by
      rcases z with i | k
      · fin_cases i <;>
          rcases card_three_cover hc hx hy hxy c with rfl | rfl | rfl <;>
          simp [pairInfiniteToFun, pairInfiniteInvFun, hx.symm, hy.symm, hxy, hxy.symm]
      · rcases card_three_cover hc hx hy hxy c with rfl | rfl | rfl <;>
          simp [pairInfiniteToFun, pairInfiniteInvFun, hx.symm, hy.symm, hxy.symm] }

/-- Evaluation of `pairInfiniteBijection` on row `x` at index `0`. -/
@[simp]
theorem pairInfiniteBijection_apply_fst_zero {C : Type*} (hc : Nat.card C = 3)
    (c₀ x y : C) (hx : x ≠ c₀) (hy : y ≠ c₀) (hxy : x ≠ y) :
    pairInfiniteBijection.{u} hc c₀ x y hx hy hxy (⟨0⟩, x) = (⟨Sum.inl 0⟩, x) := by
  classical
  change pairInfiniteToFun c₀ x y (⟨0⟩, x) = _
  simp [pairInfiniteToFun]

/-- Evaluation of `pairInfiniteBijection` on row `x` at index `1`. -/
@[simp]
theorem pairInfiniteBijection_apply_fst_one {C : Type*} (hc : Nat.card C = 3)
    (c₀ x y : C) (hx : x ≠ c₀) (hy : y ≠ c₀) (hxy : x ≠ y) :
    pairInfiniteBijection.{u} hc c₀ x y hx hy hxy (⟨1⟩, x) = (⟨Sum.inl 0⟩, y) := by
  classical
  change pairInfiniteToFun c₀ x y (⟨1⟩, x) = _
  simp [pairInfiniteToFun]

/-- Evaluation of `pairInfiniteBijection` on row `x` at index `2`. -/
theorem pairInfiniteBijection_apply_fst_two {C : Type*} (hc : Nat.card C = 3)
    (c₀ x y : C) (hx : x ≠ c₀) (hy : y ≠ c₀) (hxy : x ≠ y) :
    pairInfiniteBijection.{u} hc c₀ x y hx hy hxy (⟨2⟩, x) = (⟨Sum.inl 0⟩, c₀) := by
  classical
  change pairInfiniteToFun c₀ x y (⟨2⟩, x) = _
  simp [pairInfiniteToFun]

/-- Evaluation of `pairInfiniteBijection` on row `x` at index `k + 3`. -/
@[simp]
theorem pairInfiniteBijection_apply_fst_add_three {C : Type*} (hc : Nat.card C = 3)
    (c₀ x y : C) (hx : x ≠ c₀) (hy : y ≠ c₀) (hxy : x ≠ y) (k : ℕ) :
    pairInfiniteBijection.{u} hc c₀ x y hx hy hxy (⟨k + 3⟩, x) = (⟨Sum.inr k⟩, x) := by
  classical
  change pairInfiniteToFun c₀ x y (⟨k + 3⟩, x) = _
  simp [pairInfiniteToFun]

/-- Evaluation of `pairInfiniteBijection` on row `y` at index `0`. -/
@[simp]
theorem pairInfiniteBijection_apply_snd_zero {C : Type*} (hc : Nat.card C = 3)
    (c₀ x y : C) (hx : x ≠ c₀) (hy : y ≠ c₀) (hxy : x ≠ y) :
    pairInfiniteBijection.{u} hc c₀ x y hx hy hxy (⟨0⟩, y) = (⟨Sum.inl 1⟩, y) := by
  classical
  change pairInfiniteToFun c₀ x y (⟨0⟩, y) = _
  simp [pairInfiniteToFun, hxy.symm]

/-- Evaluation of `pairInfiniteBijection` on row `y` at index `1`. -/
@[simp]
theorem pairInfiniteBijection_apply_snd_one {C : Type*} (hc : Nat.card C = 3)
    (c₀ x y : C) (hx : x ≠ c₀) (hy : y ≠ c₀) (hxy : x ≠ y) :
    pairInfiniteBijection.{u} hc c₀ x y hx hy hxy (⟨1⟩, y) = (⟨Sum.inl 1⟩, x) := by
  classical
  change pairInfiniteToFun c₀ x y (⟨1⟩, y) = _
  simp [pairInfiniteToFun, hxy.symm]

/-- Evaluation of `pairInfiniteBijection` on row `y` at index `2`. -/
theorem pairInfiniteBijection_apply_snd_two {C : Type*} (hc : Nat.card C = 3)
    (c₀ x y : C) (hx : x ≠ c₀) (hy : y ≠ c₀) (hxy : x ≠ y) :
    pairInfiniteBijection.{u} hc c₀ x y hx hy hxy (⟨2⟩, y) = (⟨Sum.inl 1⟩, c₀) := by
  classical
  change pairInfiniteToFun c₀ x y (⟨2⟩, y) = _
  simp [pairInfiniteToFun, hxy.symm]

/-- Evaluation of `pairInfiniteBijection` on row `y` at index `k + 3`. -/
@[simp]
theorem pairInfiniteBijection_apply_snd_add_three {C : Type*} (hc : Nat.card C = 3)
    (c₀ x y : C) (hx : x ≠ c₀) (hy : y ≠ c₀) (hxy : x ≠ y) (k : ℕ) :
    pairInfiniteBijection.{u} hc c₀ x y hx hy hxy (⟨k + 3⟩, y) = (⟨Sum.inr k⟩, y) := by
  classical
  change pairInfiniteToFun c₀ x y (⟨k + 3⟩, y) = _
  simp [pairInfiniteToFun, hxy.symm]

/-- Evaluation of `pairInfiniteBijection` on the basepoint row `c₀`. -/
@[simp]
theorem pairInfiniteBijection_apply_base {C : Type*} (hc : Nat.card C = 3)
    (c₀ x y : C) (hx : x ≠ c₀) (hy : y ≠ c₀) (hxy : x ≠ y) (n : ℕ) :
    pairInfiniteBijection.{u} hc c₀ x y hx hy hxy (⟨n⟩, c₀) = (⟨Sum.inr n⟩, c₀) := by
  classical
  change pairInfiniteToFun c₀ x y (⟨n⟩, c₀) = _
  simp [pairInfiniteToFun, hx.symm, hy.symm]

/-- The permutation swapping columns `K = Sum.inl 0` and `Q = Sum.inl 1` in
`ULift (Fin 2 ⊕ ℕ)`. -/
@[expose] def swapKQ : Equiv.Perm (ULift.{u} (Fin 2 ⊕ ℕ)) :=
  Equiv.swap ⟨Sum.inl 0⟩ ⟨Sum.inl 1⟩

/-- Definitional characterization of `swapKQ`. -/
theorem swapKQ_def :
    swapKQ.{u} = Equiv.swap (⟨Sum.inl 0⟩ : ULift.{u} (Fin 2 ⊕ ℕ)) ⟨Sum.inl 1⟩ :=
  rfl

/-- `swapKQ` is an involution. -/
@[simp]
theorem swapKQ_symm : swapKQ.{u}.symm = swapKQ.{u} :=
  Equiv.symm_swap _ _

/-- `swapKQ` sends `K` to `Q`. -/
@[simp]
theorem swapKQ_inl_zero : swapKQ.{u} ⟨Sum.inl 0⟩ = ⟨Sum.inl 1⟩ :=
  Equiv.swap_apply_left _ _

/-- `swapKQ` sends `Q` to `K`. -/
@[simp]
theorem swapKQ_inl_one : swapKQ.{u} ⟨Sum.inl 1⟩ = ⟨Sum.inl 0⟩ :=
  Equiv.swap_apply_right _ _

/-- `swapKQ` fixes all `Sum.inr k` columns. -/
@[simp]
theorem swapKQ_inr (k : ℕ) : swapKQ.{u} ⟨Sum.inr k⟩ = ⟨Sum.inr k⟩ :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

/-- Swapping `K` and `Q` transforms `f[x, y]` into `f[y, x]`. -/
theorem equivAction_swapKQ_pairInfiniteBijection {C : Type*} (hc : Nat.card C = 3)
    (c₀ x y : C) (hx : x ≠ c₀) (hy : y ≠ c₀) (hxy : x ≠ y) :
    equivAction (1 : Equiv.Perm (ULift.{u} ℕ)) swapKQ.{u} (1 : Equiv.Perm C)
      (pairInfiniteBijection.{u} hc c₀ x y hx hy hxy) =
      pairInfiniteBijection.{u} hc c₀ y x hy hx hxy.symm := by
  refine Equiv.ext fun ⟨⟨n⟩, c⟩ ↦ Prod.ext ?_ ?_ <;>
    (rcases card_three_cover hc hx hy hxy c with rfl | rfl | rfl <;>
      rcases nat_cases_three n with rfl | rfl | rfl | ⟨k, rfl⟩ <;>
      simp [Equiv.Perm.one_def, pairInfiniteBijection, pairInfiniteToFun,
        hx.symm, hy.symm, hxy, hxy.symm])

/-- Action of `γ⁻¹` on `C` sends `f[γ x, γ y]` (relative to `γ c₀`) back to `f[x, y]`
(relative to `c₀`). -/
theorem equivAction_inv_pairInfiniteBijection {C : Type*} (hc : Nat.card C = 3)
    (γ : Equiv.Perm C) (c₀ x y : C) (hx : x ≠ c₀) (hy : y ≠ c₀) (hxy : x ≠ y)
    (hx' : γ x ≠ γ c₀ := fun h ↦ hx (γ.injective h))
    (hy' : γ y ≠ γ c₀ := fun h ↦ hy (γ.injective h))
    (hxy' : γ x ≠ γ y := fun h ↦ hxy (γ.injective h)) :
    equivAction (1 : Equiv.Perm (ULift.{u} ℕ)) (1 : Equiv.Perm (ULift.{u} (Fin 2 ⊕ ℕ)))
      γ⁻¹ (pairInfiniteBijection.{u} hc (γ c₀) (γ x) (γ y) hx' hy' hxy') =
      pairInfiniteBijection.{u} hc c₀ x y hx hy hxy := by
  refine Equiv.ext fun ⟨⟨n⟩, c⟩ ↦ Prod.ext ?_ ?_ <;>
    (rcases card_three_cover hc hx hy hxy c with rfl | rfl | rfl <;>
      rcases nat_cases_three n with rfl | rfl | rfl | ⟨k, rfl⟩ <;>
      simp [Equiv.Perm.one_def, Equiv.Perm.inv_def, pairInfiniteBijection, pairInfiniteToFun,
        hx.symm, hy.symm, hxy.symm])

/-- Strict total order relation on a 3-element type `C` induced by a full division method `Q`:
`c₀ := distinguishedPoint hc Q.toFiniteDivisionMethod` is smallest, and for distinct `x, y ≠ c₀`,
`x < y` holds iff the preimage of `K = Sum.inl 0` under `Q(f[x, y])` precedes that of
`Q = Sum.inl 1`. -/
def canonicalOrderLt {C : Type*} (hc : Nat.card C = 3)
    (Q : DivisionMethod.{u} C) (x y : C) : Prop :=
  let c₀ := distinguishedPoint hc Q.toFiniteDivisionMethod
  (x = c₀ ∧ y ≠ c₀) ∨
    ∃ (hx : x ≠ c₀) (hy : y ≠ c₀) (hxy : x ≠ y),
      ((Q.toFun (pairInfiniteBijection.{u} hc c₀ x y hx hy hxy)).symm ⟨Sum.inl 0⟩).down <
        ((Q.toFun (pairInfiniteBijection.{u} hc c₀ x y hx hy hxy)).symm ⟨Sum.inl 1⟩).down

/-- Characterization of `canonicalOrderLt`. -/
theorem canonicalOrderLt_iff {C : Type*} (hc : Nat.card C = 3)
    (Q : DivisionMethod.{u} C) (x y : C) :
    canonicalOrderLt hc Q x y ↔
      let c₀ := distinguishedPoint hc Q.toFiniteDivisionMethod
      (x = c₀ ∧ y ≠ c₀) ∨
        ∃ (hx : x ≠ c₀) (hy : y ≠ c₀) (hxy : x ≠ y),
          ((Q.toFun (pairInfiniteBijection.{u} hc c₀ x y hx hy hxy)).symm ⟨Sum.inl 0⟩).down <
            ((Q.toFun (pairInfiniteBijection.{u} hc c₀ x y hx hy hxy)).symm ⟨Sum.inl 1⟩).down :=
  Iff.rfl

private theorem canonicalOrderLt_swap_aux {C : Type*} (hc : Nat.card C = 3)
    (Q : DivisionMethod.{u} C) {x y : C}
    (hx : x ≠ distinguishedPoint hc Q.toFiniteDivisionMethod)
    (hy : y ≠ distinguishedPoint hc Q.toFiniteDivisionMethod) (hxy : x ≠ y) :
    let c₀ := distinguishedPoint hc Q.toFiniteDivisionMethod
    ((Q.toFun (pairInfiniteBijection.{u} hc c₀ y x hy hx hxy.symm)).symm ⟨Sum.inl 0⟩).down =
      ((Q.toFun (pairInfiniteBijection.{u} hc c₀ x y hx hy hxy)).symm ⟨Sum.inl 1⟩).down ∧
    ((Q.toFun (pairInfiniteBijection.{u} hc c₀ y x hy hx hxy.symm)).symm ⟨Sum.inl 1⟩).down =
      ((Q.toFun (pairInfiniteBijection.{u} hc c₀ x y hx hy hxy)).symm ⟨Sum.inl 0⟩).down := by
  let c₀ := distinguishedPoint hc Q.toFiniteDivisionMethod
  have h1 : (1 : Equiv.Perm C) = Equiv.refl C := rfl
  have heq := equivAction_swapKQ_pairInfiniteBijection.{u} hc c₀ x y hx hy hxy
  rw [h1] at heq
  have hQ := Q.equivariant (pairInfiniteBijection.{u} hc c₀ x y hx hy hxy)
    (1 : Equiv.Perm (ULift.{u} ℕ)) swapKQ.{u}
  rw [heq] at hQ
  have hsymm := congrArg Equiv.symm hQ
  exact ⟨by simpa [Equiv.Perm.one_def] using congrArg (fun e ↦ (e ⟨Sum.inl 0⟩).down) hsymm,
    by simpa [Equiv.Perm.one_def] using congrArg (fun e ↦ (e ⟨Sum.inl 1⟩).down) hsymm⟩

private theorem canonicalOrderLt_irrefl {C : Type*} (hc : Nat.card C = 3)
    (Q : DivisionMethod.{u} C) (x : C) : ¬ canonicalOrderLt hc Q x x := by
  rw [canonicalOrderLt_iff]
  rintro (⟨rfl, hne⟩ | ⟨_, _, hne, _⟩) <;> exact hne rfl

private theorem canonicalOrderLt_asymm {C : Type*} (hc : Nat.card C = 3)
    (Q : DivisionMethod.{u} C) {x y : C}
    (hxy : canonicalOrderLt hc Q x y) : ¬ canonicalOrderLt hc Q y x := by
  intro hyx
  rw [canonicalOrderLt_iff] at hxy hyx
  rcases hxy with ⟨rfl, hy⟩ | ⟨hx, hy, hne, hlt⟩
  · rcases hyx with ⟨rfl, _⟩ | ⟨_, hx', _, _⟩ <;> [exact hy rfl; exact hx' rfl]
  · rcases hyx with ⟨rfl, _⟩ | ⟨_, _, _, hlt'⟩
    · exact hy rfl
    · obtain ⟨h0, h1⟩ := canonicalOrderLt_swap_aux hc Q hx hy hne
      rw [h0, h1] at hlt'
      exact Nat.lt_asymm hlt hlt'

private theorem canonicalOrderLt_trichotomous {C : Type*} (hc : Nat.card C = 3)
    (Q : DivisionMethod.{u} C) (x y : C) :
    canonicalOrderLt hc Q x y ∨ x = y ∨ canonicalOrderLt hc Q y x := by
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · let c₀ := distinguishedPoint hc Q.toFiniteDivisionMethod
    by_cases hx : x = c₀
    · exact Or.inl ((canonicalOrderLt_iff hc Q x y).mpr
        (Or.inl ⟨hx, fun hy ↦ hxy (hx.trans hy.symm)⟩))
    · by_cases hy : y = c₀
      · exact Or.inr (Or.inr ((canonicalOrderLt_iff hc Q y x).mpr (Or.inl ⟨hy, hx⟩)))
      · let e := Q.toFun (pairInfiniteBijection.{u} hc c₀ x y hx hy hxy)
        have hne : (e.symm ⟨Sum.inl 0⟩).down ≠ (e.symm ⟨Sum.inl 1⟩).down := by
          intro heq
          have hinj := congrArg ULift.down (e.symm.injective (ULift.ext heq))
          simp at hinj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ((canonicalOrderLt_iff hc Q x y).mpr (Or.inr ⟨hx, hy, hxy, hlt⟩))
        · obtain ⟨h0, h1⟩ := canonicalOrderLt_swap_aux hc Q hx hy hxy
          exact Or.inr (Or.inr ((canonicalOrderLt_iff hc Q y x).mpr
            (Or.inr ⟨hy, hx, Ne.symm hxy, by rw [h0, h1]; exact hgt⟩)))

private theorem canonicalOrderLt_trans {C : Type*} (hc : Nat.card C = 3)
    (Q : DivisionMethod.{u} C) {x y z : C}
    (hxy : canonicalOrderLt hc Q x y) (hyz : canonicalOrderLt hc Q y z) :
    canonicalOrderLt hc Q x z := by
  let c₀ := distinguishedPoint hc Q.toFiniteDivisionMethod
  have hy_ne : y ≠ c₀ := by
    rw [canonicalOrderLt_iff] at hxy
    rcases hxy with ⟨_, hy⟩ | ⟨_, hy, _, _⟩ <;> exact hy
  have hz_ne : z ≠ c₀ := by
    rw [canonicalOrderLt_iff] at hyz
    rcases hyz with ⟨rfl, hz⟩ | ⟨_, hz, _, _⟩ <;> [exact absurd rfl hy_ne; exact hz]
  have hyz_ne : y ≠ z := fun h ↦ canonicalOrderLt_irrefl hc Q y (h ▸ hyz)
  by_cases hx : x = c₀
  · exact (canonicalOrderLt_iff hc Q x z).mpr (Or.inl ⟨hx, hz_ne⟩)
  · have hxy_ne : x ≠ y := fun h ↦ canonicalOrderLt_irrefl hc Q x (h ▸ hxy)
    rcases card_three_cover hc hx hy_ne hxy_ne z with rfl | rfl | rfl
    · exact absurd hyz (canonicalOrderLt_asymm hc Q hxy)
    · exact absurd rfl hyz_ne
    · exact absurd rfl hz_ne

/-- `canonicalOrderLt hc Q` is a strict total order on `C`. -/
theorem canonicalOrderLt_isStrictTotalOrder {C : Type*} (hc : Nat.card C = 3)
    (Q : DivisionMethod.{u} C) : IsStrictTotalOrder C (canonicalOrderLt hc Q) :=
  { irrefl := canonicalOrderLt_irrefl hc Q
    trans := fun _ _ _ ↦ canonicalOrderLt_trans hc Q
    trichotomous := fun x y hxy hyx ↦ by
      rcases canonicalOrderLt_trichotomous hc Q x y with h | h | h <;>
        [exact absurd h hxy; exact h; exact absurd h hyx] }

private theorem smul_pairInfiniteBijection_toFun {C : Type*} (hc : Nat.card C = 3)
    (γ : Equiv.Perm C) (Q : DivisionMethod.{u} C) {x y : C}
    (hx : x ≠ γ (distinguishedPoint hc Q.toFiniteDivisionMethod))
    (hy : y ≠ γ (distinguishedPoint hc Q.toFiniteDivisionMethod)) (hxy : x ≠ y)
    (hx0 : γ⁻¹ x ≠ distinguishedPoint hc Q.toFiniteDivisionMethod)
    (hy0 : γ⁻¹ y ≠ distinguishedPoint hc Q.toFiniteDivisionMethod)
    (hxy0 : γ⁻¹ x ≠ γ⁻¹ y) :
    (γ • Q).toFun
      (pairInfiniteBijection.{u} hc (γ (distinguishedPoint hc Q.toFiniteDivisionMethod))
        x y hx hy hxy) =
    Q.toFun
      (pairInfiniteBijection.{u} hc (distinguishedPoint hc Q.toFiniteDivisionMethod)
        (γ⁻¹ x) (γ⁻¹ y) hx0 hy0 hxy0) := by
  let c₀ := distinguishedPoint hc Q.toFiniteDivisionMethod
  have h1 : (1 : Equiv.Perm (ULift.{u} ℕ)) = Equiv.refl _ := rfl
  have h2 : (1 : Equiv.Perm (ULift.{u} (Fin 2 ⊕ ℕ))) = Equiv.refl _ := rfl
  have heq := equivAction_inv_pairInfiniteBijection.{u} hc γ c₀ (γ⁻¹ x) (γ⁻¹ y)
    hx0 hy0 hxy0 (by simpa using hx) (by simpa using hy) (by simpa using hxy)
  have hbi : pairInfiniteBijection.{u} hc (γ c₀) x y hx hy hxy =
      pairInfiniteBijection.{u} hc (γ c₀) (γ (γ⁻¹ x)) (γ (γ⁻¹ y))
        (by simpa using hx) (by simpa using hy) (by simpa using hxy) := by
    simp [Equiv.Perm.inv_def]
  rw [DivisionMethod.smul_toFun, hbi, ← h1, ← h2, heq]

/-- Equivariance of `canonicalOrderLt` under permutations of `C`. -/
theorem canonicalOrderLt_smul_iff {C : Type*} (hc : Nat.card C = 3)
    (γ : Equiv.Perm C) (Q : DivisionMethod.{u} C) (x y : C) :
    canonicalOrderLt hc (γ • Q) x y ↔ canonicalOrderLt hc Q (γ⁻¹ x) (γ⁻¹ y) := by
  let c₀ := distinguishedPoint hc Q.toFiniteDivisionMethod
  have hc₀ : distinguishedPoint hc (γ • Q).toFiniteDivisionMethod = γ c₀ := by
    rw [DivisionMethod.smul_toFiniteDivisionMethod, distinguishedPoint_smul]
  rw [canonicalOrderLt_iff, canonicalOrderLt_iff]
  dsimp only
  rw [hc₀]
  constructor
  · rintro (⟨rfl, hy⟩ | ⟨hx, hy, hxy, hlt⟩)
    · refine Or.inl ⟨γ.symm_apply_apply c₀, fun hy' ↦ hy ?_⟩
      calc
        y = γ (γ⁻¹ y) := (γ.apply_symm_apply y).symm
        _ = γ c₀ := congrArg γ hy'
    · have hx0 : γ⁻¹ x ≠ c₀ := fun h ↦ hx (by
        calc x = γ (γ⁻¹ x) := (γ.apply_symm_apply x).symm
          _ = γ c₀ := congrArg γ h)
      have hy0 : γ⁻¹ y ≠ c₀ := fun h ↦ hy (by
        calc y = γ (γ⁻¹ y) := (γ.apply_symm_apply y).symm
          _ = γ c₀ := congrArg γ h)
      have hxy0 : γ⁻¹ x ≠ γ⁻¹ y := fun h ↦ hxy (γ.symm.injective h)
      refine Or.inr ⟨hx0, hy0, hxy0, ?_⟩
      rwa [smul_pairInfiniteBijection_toFun hc γ Q hx hy hxy hx0 hy0 hxy0] at hlt
  · rintro (⟨hx, hy⟩ | ⟨hx0, hy0, hxy0, hlt⟩)
    · refine Or.inl ⟨?_, fun hy' ↦ hy (by simp [hy', Equiv.Perm.inv_def]; rfl)⟩
      calc
        x = γ (γ⁻¹ x) := (γ.apply_symm_apply x).symm
        _ = γ c₀ := congrArg γ hx
    · have hx : x ≠ γ c₀ := fun h ↦ hx0 (by simp [h, Equiv.Perm.inv_def]; rfl)
      have hy : y ≠ γ c₀ := fun h ↦ hy0 (by simp [h, Equiv.Perm.inv_def]; rfl)
      have hxy : x ≠ y := fun h ↦ hxy0 (congrArg (⇑γ⁻¹) h)
      refine Or.inr ⟨hx, hy, hxy, ?_⟩
      rwa [smul_pairInfiniteBijection_toFun hc γ Q hx hy hxy hx0 hy0 hxy0]

/-- The canonical `LinearOrder C` associated to any full division method `Q : DivisionMethod C`
when `Nat.card C = 3`. -/
@[expose, instance_reducible]
noncomputable def canonicalLinearOrder {C : Type*} (hc : Nat.card C = 3)
    (Q : DivisionMethod.{u} C) : LinearOrder C :=
  let _ := canonicalOrderLt_isStrictTotalOrder hc Q
  let _ := Classical.decRel (canonicalOrderLt hc Q)
  linearOrderOfSTO (canonicalOrderLt hc Q)

/-- Strict comparison under `canonicalLinearOrder hc Q` agrees with `canonicalOrderLt hc Q`. -/
@[simp]
theorem canonicalLinearOrder_lt_iff {C : Type*} (hc : Nat.card C = 3)
    (Q : DivisionMethod.{u} C) (x y : C) :
    @LT.lt C (canonicalLinearOrder hc Q).toLT x y ↔ canonicalOrderLt hc Q x y :=
  Iff.rfl

/-- Equivariance of `canonicalLinearOrder` under `Equiv.Perm C`. -/
@[simp]
theorem canonicalLinearOrder_smul {C : Type*} (hc : Nat.card C = 3)
    (γ : Equiv.Perm C) (Q : DivisionMethod.{u} C) :
    canonicalLinearOrder hc (γ • Q) = permLinearOrder γ (canonicalLinearOrder hc Q) := by
  refine LinearOrder.ext_lt fun x y ↦ ?_
  rw [canonicalLinearOrder_lt_iff, permLinearOrder_lt_iff, canonicalLinearOrder_lt_iff]
  exact canonicalOrderLt_smul_iff hc γ Q x y

/-- Whenever `Nat.card C = 3`, `EquivariantOrderProblem C` holds: there exists an
`Equiv.Perm C`-equivariant map `DivisionMethod C → LinearOrder C`. -/
theorem equivariantOrderProblem_of_card_eq_three {C : Type*} (hc : Nat.card C = 3) :
    EquivariantOrderProblem.{u} C :=
  ⟨canonicalLinearOrder hc, fun γ Q ↦ canonicalLinearOrder_smul hc γ Q⟩

/-- Every 3-element type admits an actual `DivisionMethod` and hence an induced
`canonicalLinearOrder` (non-vacuity check). -/
theorem nonempty_canonicalLinearOrder_three {C : Type*} (hc : Nat.card C = 3) :
    ∃ Q : DivisionMethod.{u} C, Nonempty { ord : LinearOrder C //
      ord = canonicalLinearOrder hc Q } := by
  let _ : Finite C := Nat.finite_of_card_ne_zero (by omega)
  let _ : Nonempty C := (Nat.card_pos_iff.mp (by omega)).1
  exact ⟨canonicalDivisionMethod.{u}, ⟨canonicalLinearOrder hc canonicalDivisionMethod, rfl⟩⟩

end DivisionByThreeOrder

/-! ### Parallelizing a bijection -/

section ParallelizingProblem

universe u v

/-- Whether every finite bijection `f : A × C ≃ B × C` admitting a `Γ`-equivariant quotient
also has a `Γ`-equivariant quotient for its Feldman–Propp parallelization `fpParallel f`. -/
def ParallelizingPreservesQuotientProblem (C : Type*) [Finite C]
    (Γ : Subgroup (Equiv.Perm C)) : Prop :=
  ∀ {A : Type u} {B : Type v} [Finite A] [Finite B] (f : A × C ≃ B × C),
    (∃ h, IsEquivariantQuotient Γ f h) →
      (∃ h', IsEquivariantQuotient Γ (fpParallel f) h')

/-- Unfolding lemma for `ParallelizingPreservesQuotientProblem`. -/
theorem parallelizingPreservesQuotientProblem_iff (C : Type*) [Finite C]
    (Γ : Subgroup (Equiv.Perm C)) :
    ParallelizingPreservesQuotientProblem.{u, v} C Γ ↔
      ∀ {A : Type u} {B : Type v} [Finite A] [Finite B] (f : A × C ≃ B × C),
        (∃ h, IsEquivariantQuotient Γ f h) →
          (∃ h', IsEquivariantQuotient Γ (fpParallel f) h') :=
  Iff.rfl

/-- Any `Γ`-equivariant quotient of the Feldman–Propp parallelization `fpParallel f` is also
a `Γ`-equivariant quotient of `f`. -/
theorem isEquivariantQuotient_of_fpParallel {A B C : Type*} [Finite A] [Finite B] [Finite C]
    {Γ : Subgroup (Equiv.Perm C)} {f : A × C ≃ B × C} {h' : A ≃ B}
    (hh' : IsEquivariantQuotient Γ (fpParallel f) h') :
    IsEquivariantQuotient Γ f h' := by
  rw [isEquivariantQuotient_iff] at hh' ⊢
  intro α β γ hγ hsym
  refine hh' α β γ hγ ?_
  rw [← fpParallel_equivAction α β γ f, hsym]

/-- If `Γ` is finitely cancelling, then `ParallelizingPreservesQuotientProblem C Γ` holds. -/
theorem parallelizingPreservesQuotientProblem_of_isFinitelyCancelling {C : Type*} [Finite C]
    {Γ : Subgroup (Equiv.Perm C)} (hΓ : IsFinitelyCancelling.{u, v} Γ) :
    ParallelizingPreservesQuotientProblem.{u, v} C Γ := by
  intro A B _ _ f _
  exact (isFinitelyCancelling_iff.{u, v} Γ).mp hΓ (fpParallel f)

/-- `ParallelizingPreservesQuotientProblem` holds trivially for `Γ = ⊥`. -/
theorem parallelizingPreservesQuotientProblem_bot {C : Type*} [Finite C] :
    ParallelizingPreservesQuotientProblem.{u, v} C ⊥ := by
  rw [parallelizingPreservesQuotientProblem_iff]
  intro A B _ _ f ⟨h, hh⟩
  by_cases hC : Nonempty C
  · exact (isFinitelyCancelling_iff.{u, v} ⊥).mp
      (isFinitelyCancelling_of_isFullyCancelling isFullyCancelling_bot) (fpParallel f)
  · have hem : IsEmpty C := not_nonempty_iff.mp hC
    refine ⟨h, (isEquivariantQuotient_iff _ _ _).mpr fun α β γ hγ _ ↦ ?_⟩
    rw [Subgroup.mem_bot] at hγ
    subst hγ
    have hsym : equivAction α β (1 : Equiv.Perm C) f = f :=
      Equiv.ext fun ⟨_, c⟩ ↦ IsEmpty.elim hem c
    exact (isEquivariantQuotient_iff _ _ _).mp hh α β 1 (Subgroup.one_mem _) hsym

end ParallelizingProblem

/-! ### Fixed-cardinality special cases -/

section SpecialCases

/-- `Nat.Coprime k n!` holds iff `k` has no prime factor `≤ n`. -/
theorem coprime_factorial_iff_forall_prime_lt {n k : ℕ} :
    Nat.Coprime k n.factorial ↔ ∀ p : ℕ, p.Prime → p ∣ k → n < p := by
  constructor
  · intro hcop p hp hpk
    by_contra hle
    have hpf : p ∣ n.factorial := hp.dvd_factorial.mpr (Nat.le_of_not_gt hle)
    have hg : p ∣ Nat.gcd k n.factorial := Nat.dvd_gcd hpk hpf
    rw [hcop] at hg
    exact hp.not_dvd_one hg
  · intro hprime
    by_contra hncop
    let p := (Nat.gcd k n.factorial).minFac
    have hp : p.Prime := Nat.minFac_prime hncop
    have hpdvd : p ∣ Nat.gcd k n.factorial := Nat.minFac_dvd _
    exact (Nat.not_lt_of_ge (hp.dvd_factorial.mp
      (hpdvd.trans (Nat.gcd_dvd_right k n.factorial))))
      (hprime p hp (hpdvd.trans (Nat.gcd_dvd_left k n.factorial)))

private def coprimeCounterexampleCore (p m q : ℕ) [NeZero p] :
    (Fin p ⊕ Fin m) × (Fin p × Fin q) ≃ (Fin p ⊕ Fin m) × (Fin p × Fin q) where
  toFun
    | (Sum.inl a, (r, s)) => (Sum.inl (a + r), (r, s))
    | (Sum.inr b, (r, s)) => (Sum.inr b, (r, s))
  invFun
    | (Sum.inl a, (r, s)) => (Sum.inl (a - r), (r, s))
    | (Sum.inr b, (r, s)) => (Sum.inr b, (r, s))
  left_inv
    | (Sum.inl a, (r, _)) => Prod.ext (congrArg Sum.inl (add_sub_cancel_right a r)) rfl
    | (Sum.inr _, _) => rfl
  right_inv
    | (Sum.inl a, (r, _)) => Prod.ext (congrArg Sum.inl (sub_add_cancel a r)) rfl
    | (Sum.inr _, _) => rfl

private theorem equivAction_coprimeCounterexampleCore (p m q : ℕ) [NeZero p] :
    let β₀ : Equiv.Perm (Fin p ⊕ Fin m) :=
      Equiv.sumCongr (Equiv.addRight (1 : Fin p)) (Equiv.refl _)
    let γ₀ : Equiv.Perm (Fin p × Fin q) :=
      Equiv.prodCongr (Equiv.addRight (1 : Fin p)) (Equiv.refl _)
    equivAction (1 : Equiv.Perm (Fin p ⊕ Fin m)) β₀ γ₀ (coprimeCounterexampleCore p m q) =
      coprimeCounterexampleCore p m q := by
  intro β₀ γ₀
  refine Equiv.ext fun x ↦ Prod.ext ?_ (Prod.ext ?_ ?_)
  · rcases x with ⟨a | b, ⟨r, s⟩⟩
    · simp only [equivAction_apply, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply, β₀,
        γ₀, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.addRight_symm,
        Equiv.coe_addRight, Equiv.sumCongr_apply, coprimeCounterexampleCore,
        Equiv.coe_fn_mk, Sum.map_inl]
      congr 1; rw [add_assoc, add_assoc, neg_add_cancel, add_zero]
    · rfl
  · rcases x with ⟨a | b, ⟨r, s⟩⟩ <;>
      · simp only [equivAction_apply, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply, β₀,
          γ₀, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.addRight_symm,
          Equiv.coe_addRight, coprimeCounterexampleCore, Equiv.coe_fn_mk]
        rw [add_assoc, neg_add_cancel, add_zero]
  · rcases x with ⟨a | b, ⟨r, s⟩⟩ <;> rfl

/-- If every bijection `Fin n × Fin k ≃ Fin n × Fin k` admits a `Perm (Fin k)`-equivariant
quotient `Fin n ≃ Fin n`, then `Nat.Coprime k n.factorial`. -/
theorem coprime_factorial_of_cancelling_card {n k : ℕ}
    (h : ∀ f : Fin n × Fin k ≃ Fin n × Fin k,
      ∃ q : Fin n ≃ Fin n, IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm (Fin k))) f q) :
    Nat.Coprime k n.factorial := by
  rw [coprime_factorial_iff_forall_prime_lt]
  intro p hp hpk
  by_contra hle
  have hpn : p ≤ n := Nat.le_of_not_gt hle
  have : NeZero p := ⟨hp.ne_zero⟩
  have hn : p + (n - p) = n := Nat.add_sub_of_le hpn
  have hk_eq : p * (k / p) = k := Nat.mul_div_cancel' hpk
  let eA : Fin n ≃ Fin p ⊕ Fin (n - p) := (finCongr hn.symm).trans finSumFinEquiv.symm
  let eC : Fin k ≃ Fin p × Fin (k / p) := (finCongr hk_eq.symm).trans finProdFinEquiv.symm
  let f₀ := coprimeCounterexampleCore p (n - p) (k / p)
  let f : Fin n × Fin k ≃ Fin n × Fin k :=
    ((eA.prodCongr eC).trans f₀).trans (eA.prodCongr eC).symm
  let β₀ : Equiv.Perm (Fin p ⊕ Fin (n - p)) :=
    Equiv.sumCongr (Equiv.addRight (1 : Fin p)) (Equiv.refl _)
  let γ₀ : Equiv.Perm (Fin p × Fin (k / p)) :=
    Equiv.prodCongr (Equiv.addRight (1 : Fin p)) (Equiv.refl _)
  let β : Equiv.Perm (Fin n) := (eA.trans β₀).trans eA.symm
  let γ : Equiv.Perm (Fin k) := (eC.trans γ₀).trans eC.symm
  have hsym : equivAction (1 : Equiv.Perm (Fin n)) β γ f = f := by
    refine Equiv.ext fun ⟨a, c⟩ ↦ Prod.ext ?_ ?_
    · have hc := congrArg (fun e ↦ (e (eA a, eC c)).1)
        (equivAction_coprimeCounterexampleCore p (n - p) (k / p))
      simpa [f, β, γ, β₀, γ₀, Equiv.Perm.one_def] using congrArg eA.symm hc
    · have hc := congrArg (fun e ↦ (e (eA a, eC c)).2)
        (equivAction_coprimeCounterexampleCore p (n - p) (k / p))
      simpa [f, β, γ, β₀, γ₀, Equiv.Perm.one_def] using congrArg eC.symm hc
  obtain ⟨q, hq⟩ := h f
  have hfix := (isEquivariantQuotient_iff _ _ _).mp hq 1 β γ (Subgroup.mem_top γ) hsym
  let x₀ : Fin n := q.symm (eA.symm (Sum.inl 0))
  have hx₀ := congrArg (fun e : Fin n ≃ Fin n ↦ e x₀) hfix
  simp only [quotientAction_apply, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply,
    x₀, Equiv.apply_symm_apply] at hx₀
  have hβ0 : β₀ (Sum.inl (0 : Fin p)) = Sum.inl (0 : Fin p) := by
    have hinj := eA.symm.injective
    simpa [β] using hinj hx₀
  have h10 : (1 : Fin p) = 0 := by simpa [β₀] using hβ0
  have hval := congrArg Fin.val h10
  simp only [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt hp.one_lt] at hval
  exact absurd hval (by decide)

/-- Every bijection `Fin 1 × Fin k ≃ Fin 1 × Fin k` admits a `Perm (Fin k)`-equivariant
quotient `Fin 1 ≃ Fin 1`. -/
theorem exists_equivariantQuotient_one {k : ℕ} (f : Fin 1 × Fin k ≃ Fin 1 × Fin k) :
    ∃ q : Fin 1 ≃ Fin 1,
      IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm (Fin k))) f q :=
  ⟨Equiv.refl (Fin 1),
    (isEquivariantQuotient_iff _ _ _).mpr fun _ _ _ _ _ ↦ Subsingleton.elim _ _⟩

private theorem coprime_factorial_two_iff_odd (k : ℕ) :
    Nat.Coprime k (Nat.factorial 2) ↔ Odd k := by
  rw [Nat.factorial_two, Nat.coprime_two_right]

private theorem fin2_perm_eq_of_sign_eq {σ₁ σ₂ : Equiv.Perm (Fin 2)}
    (h : Equiv.Perm.sign σ₁ = Equiv.Perm.sign σ₂) : σ₁ = σ₂ := by
  have hclass : ∀ σ : Equiv.Perm (Fin 2),
      (σ = 1 ∧ Equiv.Perm.sign σ = 1) ∨
      (σ = Equiv.swap 0 1 ∧ Equiv.Perm.sign σ = -1) := by
    intro σ
    by_cases h0 : σ 0 = 0
    · have h1 : σ 1 = 1 := by
        by_contra hne
        have h10 : σ 1 = 0 := by omega
        exact absurd (σ.injective (h10.trans h0.symm)) (by decide)
      have heq : σ = 1 := by
        ext x
        fin_cases x <;> [exact congrArg Fin.val h0; exact congrArg Fin.val h1]
      exact Or.inl ⟨heq, by rw [heq, Equiv.Perm.sign_one]⟩
    · have h01 : σ 0 = 1 := by omega
      have h1 : σ 1 = 0 := by
        by_contra hne
        have h11 : σ 1 = 1 := by omega
        exact absurd (σ.injective (h11.trans h01.symm)) (by decide)
      have heq : σ = Equiv.swap 0 1 := by
        ext x
        fin_cases x <;> [exact congrArg Fin.val h01; exact congrArg Fin.val h1]
      exact Or.inr ⟨heq, by rw [heq, Equiv.Perm.sign_swap (by decide)]⟩
  rcases hclass σ₁ with ⟨rfl, hs1⟩ | ⟨rfl, hs1⟩ <;>
    rcases hclass σ₂ with ⟨rfl, hs2⟩ | ⟨rfl, hs2⟩
  · rfl
  · rw [hs1, hs2] at h; exact absurd h (by decide)
  · rw [hs1, hs2] at h; exact absurd h (by decide)
  · rfl

private theorem units_pow_of_odd {k : ℕ} (hk : Odd k) (u : ℤˣ) : u ^ k = u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_pow k
  · exact hk.neg_one_pow

private theorem sign_prodCongr_fin {n k : ℕ} (α : Equiv.Perm (Fin n)) (γ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (α.prodCongr γ) =
      Equiv.Perm.sign γ ^ n * Equiv.Perm.sign α ^ k := by
  have heq : α.prodCongr γ =
      (Equiv.prodCongrRight (fun _ : Fin n ↦ γ)) *
        (Equiv.prodCongrLeft (fun _ : Fin k ↦ α)) := by
    ext ⟨a, c⟩ <;> rfl
  rw [heq, map_mul, Equiv.Perm.sign_prodCongrRight, Equiv.Perm.sign_prodCongrLeft,
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]

/-- Whenever `Odd k`, every bijection `Fin 2 × Fin k ≃ Fin 2 × Fin k` admits a
`Perm (Fin k)`-equivariant quotient `Fin 2 ≃ Fin 2`. -/
theorem exists_equivariantQuotient_two {k : ℕ} (hk : Odd k)
    (f : Fin 2 × Fin k ≃ Fin 2 × Fin k) :
    ∃ q : Fin 2 ≃ Fin 2,
      IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm (Fin k))) f q := by
  refine ⟨Equiv.refl (Fin 2), ?_⟩
  rw [isEquivariantQuotient_iff]
  intro α β γ _ hsym
  have hconj : (f.symm.trans (α.prodCongr γ)).trans f = β.prodCongr γ := by
    refine Equiv.ext fun p ↦ Prod.ext ?_ ?_
    · have h := congrArg (fun e ↦ (e (α (f.symm p).1, γ (f.symm p).2)).1) hsym
      change (f (α (f.symm p).1, γ (f.symm p).2)).1 = β p.1
      simpa using h.symm
    · have h := congrArg (fun e ↦ (e (α (f.symm p).1, γ (f.symm p).2)).2) hsym
      change (f (α (f.symm p).1, γ (f.symm p).2)).2 = γ p.2
      simpa using h.symm
  have hsign : Equiv.Perm.sign (α.prodCongr γ) = Equiv.Perm.sign (β.prodCongr γ) := by
    have hs := congrArg Equiv.Perm.sign hconj
    rwa [Equiv.Perm.sign_symm_trans_trans] at hs
  rw [sign_prodCongr_fin, sign_prodCongr_fin, Int.units_sq, one_mul, one_mul,
    units_pow_of_odd hk, units_pow_of_odd hk] at hsign
  have hαβ : α = β := fin2_perm_eq_of_sign_eq hsign
  subst hαβ
  ext a
  simp

/-- Coprime formulation of `exists_equivariantQuotient_two`: whenever
`Nat.Coprime k (Nat.factorial 2)`, every bijection `Fin 2 × Fin k ≃ Fin 2 × Fin k` admits a
`Perm (Fin k)`-equivariant quotient. -/
theorem exists_equivariantQuotient_two_of_coprime {k : ℕ}
    (hk : Nat.Coprime k (Nat.factorial 2)) (f : Fin 2 × Fin k ≃ Fin 2 × Fin k) :
    ∃ q : Fin 2 ≃ Fin 2,
      IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm (Fin k))) f q :=
  exists_equivariantQuotient_two ((coprime_factorial_two_iff_odd k).mp hk) f

end SpecialCases

end Papers.arxiv_1704_04089
