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

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Papers.arxiv_1701_00567.ProdCospan

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Rigid Structure on `ProdCospan` and Faithful Braid Group Embedding

Equip `ProdCospan.{v, w}` with a self-dual rigid monoidal structure (`Xᘁ = X = ᘁX`) and
construct the faithful embedding `braidEnd : BraidGroup n → ProdCospan.of n ⟶ ProdCospan.of n`
matching `(β_ (ProdCospan.of 1) (ProdCospan.of 1)).hom` at `BraidGroup.sigma 0`.

## Main declarations

- `Papers.arxiv_1701_00567.unitCoevRep`, `Papers.arxiv_1701_00567.unitEvRep`,
  `Papers.arxiv_1701_00567.exactPairingOne`, `Papers.arxiv_1701_00567.exactPairingSelf`,
  `Papers.arxiv_1701_00567.instRigidCategoryProdCospan`: explicit cup/cap cospans on
  `ProdCospan.of 1` and self-dual rigid structure on `ProdCospan.{v, w}`.
- `Papers.arxiv_1701_00567.braidLeft`, `Papers.arxiv_1701_00567.braidRight`,
  `Papers.arxiv_1701_00567.braidEnd`, `Papers.arxiv_1701_00567.braidAut`,
  `Papers.arxiv_1701_00567.braidAutOp`, `Papers.arxiv_1701_00567.braidEnd_injective`,
  `Papers.arxiv_1701_00567.braiding_one_one_hom`: faithful embedding of `TauCeti.BraidGroup n`
  into `ProdCospan.{v, w}` and block-braid compatibility lemmas.

## Source correspondence

- `enriched.tex`, Section 2.3 (`arXiv:1701.00567v1`), supporting
  the braided rigid tangle-like model for Lemma 2.6.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
open Monoid (Coprod)
open scoped Monoid.Coprod
open TauCeti (BraidGroup)
open TauCeti.BraidGroup (artinRep artinRep_orderedGenProd artinRep_injective orderedGenProd
  orderedGenProd_zero orderedGenProd_one orderedGenProd_succ_castSucc)

namespace Papers.arxiv_1701_00567

/-! ### 1. Rigid Self-Dual Structure on `ProdCospan` -/

section ProdCospanRigid

private lemma orderedGenProd_two : orderedGenProd 2 = FreeGroup.of 0 * FreeGroup.of 1 := by
  rw [orderedGenProd_succ_castSucc 1, orderedGenProd_one, FreeGroup.map.of]; rfl

private abbrev Q1 : Type := FreeGroup (Fin 1) ⧸ (⊥ : Subgroup (FreeGroup (Fin 1)))

private def q1Gen : Q1 := mkBot (FreeGroup.of 0)

private def q1To {G : Type} [Group G] (g : G) : Q1 →* G :=
  QuotientGroup.lift ⊥ (FreeGroup.lift fun _ ↦ g) (by simp)

@[simp] private lemma q1To_q1Gen {G : Type} [Group G] (g : G) : q1To g q1Gen = g := by
  simp [q1To, q1Gen]

private lemma q1Hom_ext {G : Type} [Group G] {φ ψ : Q1 →* G} (h : φ q1Gen = ψ q1Gen) : φ = ψ :=
  QuotientGroup.monoidHom_ext _ (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i; exact h)

private lemma q1Coprod_ext {G K : Type} [Group G] [Group K] (e : G ≃* (Q1 ∗ Q1)) {φ ψ : G →* K}
    (hL : φ (e.symm (Coprod.inl q1Gen)) = ψ (e.symm (Coprod.inl q1Gen)))
    (hR : φ (e.symm (Coprod.inr q1Gen)) = ψ (e.symm (Coprod.inr q1Gen))) : φ = ψ :=
  MonoidHom.ext fun x ↦ by
    rw [← e.symm_apply_apply x]
    exact DFunLike.congr_fun (Coprod.hom_ext (f := φ.comp e.symm.toMonoidHom)
      (g := ψ.comp e.symm.toMonoidHom) (q1Hom_ext hL) (q1Hom_ext hR)) (e x)

private lemma comp_coprod_eq_id_one {c₁ : CospanRep 1 3} {c₂ : CospanRep 3 1}
    (e₁ : c₁.Quot ≃* (Q1 ∗ Q1)) (e₂ : c₂.Quot ≃* (Q1 ∗ Q1)) (s₁R s₂L s₂R : Q1)
    (hf : ∀ i : Fin 3, Coprod.lift (MonoidHom.id Q1) (q1To s₁R) (e₁ (c₁.right (FreeGroup.of i))) =
      Coprod.lift (q1To s₂L) (q1To s₂R) (e₂ (c₂.left (FreeGroup.of i))))
    (h1R : compOf₁ c₁ c₂ (e₁.symm (Coprod.inr q1Gen)) =
      q1To (compOf₁ c₁ c₂ (e₁.symm (Coprod.inl q1Gen))) s₁R)
    (h2L : compOf₂ c₁ c₂ (e₂.symm (Coprod.inl q1Gen)) =
      q1To (compOf₁ c₁ c₂ (e₁.symm (Coprod.inl q1Gen))) s₂L)
    (h2R : compOf₂ c₁ c₂ (e₂.symm (Coprod.inr q1Gen)) =
      q1To (compOf₁ c₁ c₂ (e₁.symm (Coprod.inl q1Gen))) s₂R)
    (hL : Coprod.lift (MonoidHom.id Q1) (q1To s₁R) (e₁ (c₁.left (FreeGroup.of 0))) = q1Gen)
    (hR : Coprod.lift (q1To s₂L) (q1To s₂R) (e₂ (c₂.right (FreeGroup.of 0))) = q1Gen) :
    cospanComp (CospanHom.mk c₁) (CospanHom.mk c₂) = CospanHom.mk (idRep 1) := by
  let f₁ := (Coprod.lift (MonoidHom.id Q1) (q1To s₁R)).comp e₁.toMonoidHom
  let f₂ := (Coprod.lift (q1To s₂L) (q1To s₂R)).comp e₂.toMonoidHom
  let u := compOf₁ c₁ c₂ (e₁.symm (Coprod.inl q1Gen))
  rw [cospanComp_mk]
  refine CospanHom.sound (cospanEquiv_compRep_of_mulEquiv
    (MonoidHom.toMulEquiv (compPushoutLift f₁ f₂ (FreeGroup.ext_hom _ _ hf)) (q1To u)
      (compPushout_hom_ext
        (q1Coprod_ext e₁ (by
          dsimp; rw [compPushoutLift_of₁]
          dsimp [u, f₁]
          rw [e₁.apply_symm_apply, Coprod.lift_apply_inl, MonoidHom.id_apply]; exact q1To_q1Gen _)
          (by dsimp; rw [compPushoutLift_of₁, h1R]; simp [u, f₁]))
        (q1Coprod_ext e₂ (by dsimp; rw [compPushoutLift_of₂, h2L]; simp [u, f₂])
          (by dsimp; rw [compPushoutLift_of₂, h2R]; simp [u, f₂])))
      (q1Hom_ext (by simp [u, f₁])))
    (FreeGroup.ext_hom _ _ fun i ↦ by
      fin_cases i
      change compPushoutLift f₁ f₂ (FreeGroup.ext_hom _ _ hf)
        (compOf₁ c₁ c₂ (c₁.left (FreeGroup.of 0))) = q1Gen
      rw [compPushoutLift_of₁]; exact hL)
    (FreeGroup.ext_hom _ _ fun i ↦ by
      fin_cases i
      change compPushoutLift f₁ f₂ (FreeGroup.ext_hom _ _ hf)
        (compOf₂ c₁ c₂ (c₂.right (FreeGroup.of 0))) = q1Gen
      rw [compPushoutLift_of₂]; exact hR))

/-- Coevaluation cospan representative `0 ⟶ 2` sending `x₀ ↦ u`, `x₁ ↦ u⁻¹`. -/
def unitCoevRep : CospanRep 0 2 where
  k := 1; N := ⊥; normal := inferInstance; left := 1
  right := mkBot.comp (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 0)⁻¹])
  boundary := by simp [orderedGenProd_zero, orderedGenProd_two]

/-- Evaluation cospan representative `2 ⟶ 0` sending `x₀ ↦ u`, `x₁ ↦ u⁻¹`. -/
def unitEvRep : CospanRep 2 0 where
  k := 1; N := ⊥; normal := inferInstance
  left := mkBot.comp (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 0)⁻¹]); right := 1
  boundary := by simp [orderedGenProd_zero, orderedGenProd_two]

private lemma unitCoev_0 : unitCoevRep.right (FreeGroup.of 0) = q1Gen := by
  change mkBot (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 0)⁻¹] (FreeGroup.of 0)) = q1Gen
  simp [q1Gen]

private lemma unitCoev_1 : unitCoevRep.right (FreeGroup.of 1) = q1Gen⁻¹ := by
  change mkBot (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 0)⁻¹] (FreeGroup.of 1)) = q1Gen⁻¹
  simp [q1Gen]

private lemma unitEv_0 : unitEvRep.left (FreeGroup.of 0) = q1Gen := by
  change mkBot (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 0)⁻¹] (FreeGroup.of 0)) = q1Gen
  simp [q1Gen]

private lemma unitEv_1 : unitEvRep.left (FreeGroup.of 1) = q1Gen⁻¹ := by
  change mkBot (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 0)⁻¹] (FreeGroup.of 1)) = q1Gen⁻¹
  simp [q1Gen]

private lemma zig_one :
    cospanComp (cospanTensor (CospanHom.mk (idRep 1)) (CospanHom.mk unitCoevRep))
        (cospanTensor (m₁ := 2) (m₂ := 1) (CospanHom.mk unitEvRep) (CospanHom.mk (idRep 1))) =
      CospanHom.mk (idRep 1) := by
  let c₁ := tensorRep (idRep 1) unitCoevRep; let c₂ := tensorRep unitEvRep (idRep 1)
  let e₁ : c₁.Quot ≃* (Q1 ∗ Q1) := tensorRepCoprodIso _ _
  let e₂ : c₂.Quot ≃* (Q1 ∗ Q1) := tensorRepCoprodIso _ _
  have hr0 : c₁.right (FreeGroup.of 0) = e₁.symm (Coprod.inl q1Gen) :=
    tensorRep_right_of_castAdd (idRep 1) unitCoevRep 0
  have hr1 : c₁.right (FreeGroup.of 1) = e₁.symm (Coprod.inr q1Gen) :=
    (tensorRep_right_of_natAdd (idRep 1) unitCoevRep 0).trans (by rw [unitCoev_0]; rfl)
  have hr2 : c₁.right (FreeGroup.of 2) = e₁.symm (Coprod.inr q1Gen⁻¹) :=
    (tensorRep_right_of_natAdd (idRep 1) unitCoevRep 1).trans (by rw [unitCoev_1]; rfl)
  have hl0 : c₂.left (FreeGroup.of 0) = e₂.symm (Coprod.inl q1Gen) :=
    (tensorRep_left_of_castAdd unitEvRep (idRep 1) 0).trans (by rw [unitEv_0]; rfl)
  have hl1 : c₂.left (FreeGroup.of 1) = e₂.symm (Coprod.inl q1Gen⁻¹) :=
    (tensorRep_left_of_castAdd unitEvRep (idRep 1) 1).trans (by rw [unitEv_1]; rfl)
  have hl2 : c₂.left (FreeGroup.of 2) = e₂.symm (Coprod.inr q1Gen) :=
    tensorRep_left_of_natAdd unitEvRep (idRep 1) 0
  have h2L : compOf₂ c₁ c₂ (e₂.symm (Coprod.inl q1Gen)) =
      compOf₁ c₁ c₂ (e₁.symm (Coprod.inl q1Gen)) := by
    rw [← hr0, ← hl0]; exact (compOf₁_right_eq_compOf₂_left c₁ c₂ _).symm
  have h1R : compOf₁ c₁ c₂ (e₁.symm (Coprod.inr q1Gen)) =
      (compOf₁ c₁ c₂ (e₁.symm (Coprod.inl q1Gen)))⁻¹ := by
    rw [← hr1, compOf₁_right_eq_compOf₂_left, hl1, map_inv, map_inv, map_inv, h2L]
  have h2R : compOf₂ c₁ c₂ (e₂.symm (Coprod.inr q1Gen)) =
      compOf₁ c₁ c₂ (e₁.symm (Coprod.inl q1Gen)) := by
    rw [← hl2, ← compOf₁_right_eq_compOf₂_left, hr2, map_inv, map_inv, map_inv, h1R, inv_inv]
  refine comp_coprod_eq_id_one e₁ e₂ q1Gen⁻¹ q1Gen q1Gen
    (fun i ↦ by
      change (Coprod.lift (MonoidHom.id Q1) (q1To q1Gen⁻¹)) (e₁ (c₁.right (FreeGroup.of i))) =
        (Coprod.lift (q1To q1Gen) (q1To q1Gen)) (e₂ (c₂.left (FreeGroup.of i)))
      fin_cases i <;> simp [hr0, hr1, hr2, hl0, hl1, hl2])
    (by simpa using h1R) (by simpa using h2L) (by simpa using h2R)
    (by rw [show c₁.left (FreeGroup.of 0) = e₁.symm (Coprod.inl q1Gen) from
      tensorRep_left_of_castAdd (idRep 1) unitCoevRep 0]; simp)
    (by rw [show c₂.right (FreeGroup.of 0) = e₂.symm (Coprod.inr q1Gen) from
      tensorRep_right_of_natAdd unitEvRep (idRep 1) 0]; simp)

private lemma zag_one :
    cospanComp (cospanTensor (CospanHom.mk unitCoevRep) (CospanHom.mk (idRep 1)))
        (cospanTensor (m₁ := 1) (m₂ := 2) (CospanHom.mk (idRep 1)) (CospanHom.mk unitEvRep)) =
      CospanHom.mk (idRep 1) := by
  let c₁ := tensorRep unitCoevRep (idRep 1); let c₂ := tensorRep (idRep 1) unitEvRep
  let e₁ : c₁.Quot ≃* (Q1 ∗ Q1) := tensorRepCoprodIso _ _
  let e₂ : c₂.Quot ≃* (Q1 ∗ Q1) := tensorRepCoprodIso _ _
  have hr0 : c₁.right (FreeGroup.of 0) = e₁.symm (Coprod.inl q1Gen) :=
    (tensorRep_right_of_castAdd unitCoevRep (idRep 1) 0).trans (by rw [unitCoev_0]; rfl)
  have hr1 : c₁.right (FreeGroup.of 1) = e₁.symm (Coprod.inl q1Gen⁻¹) :=
    (tensorRep_right_of_castAdd unitCoevRep (idRep 1) 1).trans (by rw [unitCoev_1]; rfl)
  have hr2 : c₁.right (FreeGroup.of 2) = e₁.symm (Coprod.inr q1Gen) :=
    tensorRep_right_of_natAdd unitCoevRep (idRep 1) 0
  have hl0 : c₂.left (FreeGroup.of 0) = e₂.symm (Coprod.inl q1Gen) :=
    tensorRep_left_of_castAdd (idRep 1) unitEvRep 0
  have hl1 : c₂.left (FreeGroup.of 1) = e₂.symm (Coprod.inr q1Gen) :=
    (tensorRep_left_of_natAdd (idRep 1) unitEvRep 0).trans (by rw [unitEv_0]; rfl)
  have hl2 : c₂.left (FreeGroup.of 2) = e₂.symm (Coprod.inr q1Gen⁻¹) :=
    (tensorRep_left_of_natAdd (idRep 1) unitEvRep 1).trans (by rw [unitEv_1]; rfl)
  have h2L : compOf₂ c₁ c₂ (e₂.symm (Coprod.inl q1Gen)) =
      compOf₁ c₁ c₂ (e₁.symm (Coprod.inl q1Gen)) := by
    rw [← hr0, ← hl0]; exact (compOf₁_right_eq_compOf₂_left c₁ c₂ _).symm
  have h2R : compOf₂ c₁ c₂ (e₂.symm (Coprod.inr q1Gen)) =
      (compOf₁ c₁ c₂ (e₁.symm (Coprod.inl q1Gen)))⁻¹ := by
    rw [← hl1, ← compOf₁_right_eq_compOf₂_left, hr1, map_inv, map_inv, map_inv]
  have h1R : compOf₁ c₁ c₂ (e₁.symm (Coprod.inr q1Gen)) =
      compOf₁ c₁ c₂ (e₁.symm (Coprod.inl q1Gen)) := by
    rw [← hr2, compOf₁_right_eq_compOf₂_left, hl2, map_inv, map_inv, map_inv, h2R, inv_inv]
  refine comp_coprod_eq_id_one e₁ e₂ q1Gen q1Gen q1Gen⁻¹
    (fun i ↦ by
      change (Coprod.lift (MonoidHom.id Q1) (q1To q1Gen)) (e₁ (c₁.right (FreeGroup.of i))) =
        (Coprod.lift (q1To q1Gen) (q1To q1Gen⁻¹)) (e₂ (c₂.left (FreeGroup.of i)))
      fin_cases i <;> simp [hr0, hr1, hr2, hl0, hl1, hl2])
    (by simpa using h1R) (by simpa using h2L) (by simpa using h2R)
    (by rw [show c₁.left (FreeGroup.of 0) = e₁.symm (Coprod.inr q1Gen) from
      tensorRep_left_of_natAdd unitCoevRep (idRep 1) 0]; simp)
    (by rw [show c₂.right (FreeGroup.of 0) = e₂.symm (Coprod.inl q1Gen) from
      tensorRep_right_of_castAdd (idRep 1) unitEvRep 0]; simp)

section
universe v w

/-- Explicit self-dual exact pairing on `ProdCospan.of.{v, w} 1`. -/
@[expose, instance_reducible]
noncomputable def exactPairingOne :
    ExactPairing (ProdCospan.of.{v, w} 1) (ProdCospan.of.{v, w} 1) where
  coevaluation' := ProdCospan.repHom unitCoevRep
  evaluation' := ProdCospan.repHom unitEvRep
  coevaluation_evaluation' := ProdCospan.hom_ext (by
    change cospanComp (cospanTensor (CospanHom.mk (idRep 1)) (CospanHom.mk unitCoevRep))
      (cospanComp (ULift.down (𝟙 (ProdCospan.of.{v, w} 3)))
        (cospanTensor (CospanHom.mk unitEvRep) (CospanHom.mk (idRep 1)))) =
      cospanComp (ULift.down (𝟙 (ProdCospan.of.{v, w} 1)))
        (ULift.down (𝟙 (ProdCospan.of.{v, w} 1)))
    simp only [ProdCospan.id_down, ProdCospan.down_of, cospanComp_id, id_cospanComp]; exact zig_one)
  evaluation_coevaluation' := ProdCospan.hom_ext (by
    change cospanComp (cospanTensor (CospanHom.mk unitCoevRep) (CospanHom.mk (idRep 1)))
      (cospanComp (ULift.down (𝟙 (ProdCospan.of.{v, w} 3)))
        (cospanTensor (CospanHom.mk (idRep 1)) (CospanHom.mk unitEvRep))) =
      cospanComp (ULift.down (𝟙 (ProdCospan.of.{v, w} 1)))
        (ULift.down (𝟙 (ProdCospan.of.{v, w} 1)))
    simp only [ProdCospan.id_down, ProdCospan.down_of, cospanComp_id, id_cospanComp]; exact zag_one)

/-- Self-dual exact pairing on `ProdCospan.of.{v, w} n` for every `n : ℕ`. -/
@[expose, instance_reducible]
noncomputable def exactPairingSelf :
    (n : ℕ) → ExactPairing (ProdCospan.of.{v, w} n) (ProdCospan.of.{v, w} n)
  | 0 => exactPairingUnit
  | 1 => exactPairingOne
  | n + 2 =>
    @exactPairingCongrRight ProdCospan.{v, w} _ _ (ProdCospan.of.{v, w} (n + 2))
      (ProdCospan.of.{v, w} (n + 2)) (ProdCospan.of.{v, w} 1 ⊗ ProdCospan.of.{v, w} (n + 1))
      (@ExactPairing.tensor _ _ _ (ProdCospan.of.{v, w} (n + 1)) (ProdCospan.of.{v, w} 1)
        (ProdCospan.of.{v, w} (n + 1)) (ProdCospan.of.{v, w} 1)
        (exactPairingSelf (n + 1)) exactPairingOne.{v, w})
      (eqToIso (congrArg ProdCospan.of (Nat.add_comm 1 (n + 1)).symm))

/-- `ProdCospan.{v, w}` is a rigid monoidal category with self-dual objects (`Xᘁ = X = ᘁX`). -/
noncomputable instance instRigidCategoryProdCospan : RigidCategory ProdCospan.{v, w} where
  rightDual X := { rightDual := X, exact := exactPairingSelf X.down }
  leftDual Y := { leftDual := Y, exact := exactPairingSelf Y.down }

namespace ProdCospan

theorem rightDual_eq (X : ProdCospan.{v, w}) : Xᘁ = X := rfl

theorem leftDual_eq (X : ProdCospan.{v, w}) : (ᘁX : ProdCospan.{v, w}) = X := rfl

theorem coev_one_eq :
    η_ (ProdCospan.of.{v, w} 1) (ProdCospan.of.{v, w} 1)ᘁ = repHom unitCoevRep := rfl

theorem ev_one_eq :
    ε_ (ProdCospan.of.{v, w} 1) (ProdCospan.of.{v, w} 1)ᘁ = repHom unitEvRep := rfl

end ProdCospan

end

end ProdCospanRigid

/-! ### 2. Faithful Embedding of the Braid Group -/

section BraidEmbedding

/-- Left block inclusion `BraidGroup m →* BraidGroup (m + n)`. -/
def braidLeft (m n : ℕ) : BraidGroup m →* BraidGroup (m + n) :=
  BraidGroup.lift (fun i : Fin (m - 1) ↦ BraidGroup.sigma ⟨i.1, by omega⟩)
    (fun h ↦ BraidGroup.sigma_mul_sigma_comm (by simp only [] at *; omega))
    (fun h ↦ BraidGroup.sigma_braid (by simp only [] at *; omega))

/-- Right block inclusion `BraidGroup n →* BraidGroup (m + n)`. -/
def braidRight (m n : ℕ) : BraidGroup n →* BraidGroup (m + n) :=
  BraidGroup.lift (fun j : Fin (n - 1) ↦ BraidGroup.sigma ⟨m + j.1, by omega⟩)
    (fun h ↦ BraidGroup.sigma_mul_sigma_comm (by simp only [] at *; omega))
    (fun h ↦ BraidGroup.sigma_braid (by simp only [] at *; omega))

private lemma artinRep_sigma_reindex {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂)
    (hf : Function.Injective f) (i : Fin (m₁ - 1)) (j : Fin (m₂ - 1))
    (hL : f (BraidGroup.strand i) = BraidGroup.strand j)
    (hR : f (BraidGroup.strandSucc i) = BraidGroup.strandSucc j) (k : Fin m₁) :
    artinRep m₂ (BraidGroup.sigma j) (FreeGroup.of (f k)) =
      FreeGroup.map f (artinRep m₁ (BraidGroup.sigma i) (FreeGroup.of k)) := by
  by_cases hk₁ : k = BraidGroup.strand i
  · subst hk₁; rw [hL, TauCeti.BraidGroup.artinRep_sigma_strand,
      TauCeti.BraidGroup.artinRep_sigma_strand]; simp [hL, hR]
  · by_cases hk₂ : k = BraidGroup.strandSucc i
    · subst hk₂; rw [hR, TauCeti.BraidGroup.artinRep_sigma_strandSucc,
        TauCeti.BraidGroup.artinRep_sigma_strandSucc, ← hL, FreeGroup.map.of]
    · rw [TauCeti.BraidGroup.artinRep_sigma_of_ne j (fun h ↦ hk₁ (hf (h.trans hL.symm)))
        (fun h ↦ hk₂ (hf (h.trans hR.symm))),
        TauCeti.BraidGroup.artinRep_sigma_of_ne i hk₁ hk₂, FreeGroup.map.of]

private def conjAutEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) : MulAut G →* MulAut H where
  toFun α := e.symm.trans (α.trans e)
  map_one' := MulEquiv.ext fun _ ↦ by simp
  map_mul' _ _ := MulEquiv.ext fun _ ↦ by simp

private lemma artinRep_braidLeft (m n : ℕ) (b : BraidGroup m) :
    artinRep (m + n) (braidLeft m n b) =
      tensorMulEquiv (artinRep m b) (MulEquiv.refl (FreeGroup (Fin n))) := by
  let F : MulAut (FreeGroup (Fin m)) →* MulAut (FreeGroup (Fin (m + n))) :=
    { toFun := fun φ ↦ tensorMulEquiv φ (MulEquiv.refl _)
      map_one' := tensorMulEquiv_refl m n
      map_mul' := fun φ ψ ↦ (tensorMulEquiv_trans ψ φ (.refl _) (.refl _)).symm }
  refine DFunLike.congr_fun (BraidGroup.hom_ext (f := (artinRep (m + n)).comp (braidLeft m n))
    (g := F.comp (artinRep m)) fun i ↦ MulEquiv.toMonoidHom_injective (freeGroupAddElim_ext
      (FreeGroup.ext_hom _ _ fun k ↦ ?_) (FreeGroup.ext_hom _ _ fun l ↦ ?_))) b
  · simp only [MonoidHom.comp_apply, braidLeft, BraidGroup.lift_sigma]
    change artinRep (m + n) (BraidGroup.sigma ⟨i.1, _⟩) (FreeGroup.of (Fin.castAdd n k)) =
      tensorMulEquiv (artinRep m (BraidGroup.sigma i)) (.refl _) (FreeGroup.of (Fin.castAdd n k))
    rw [tensorMulEquiv_of_castAdd]
    exact artinRep_sigma_reindex (Fin.castAdd n) (fun _ _ h ↦ Fin.castAdd_inj.mp h) i
      ⟨i.1, by omega⟩ (Fin.ext (by simp [TauCeti.BraidGroup.val_strand]))
      (Fin.ext (by simp [TauCeti.BraidGroup.val_strandSucc])) k
  · simp only [MonoidHom.comp_apply, braidLeft, BraidGroup.lift_sigma]
    change artinRep (m + n) (BraidGroup.sigma ⟨i.1, _⟩) (FreeGroup.of (Fin.natAdd m l)) =
      tensorMulEquiv (artinRep m (BraidGroup.sigma i)) (.refl _) (FreeGroup.of (Fin.natAdd m l))
    rw [tensorMulEquiv_of_natAdd, MulEquiv.refl_apply, FreeGroup.map.of]
    have := i.isLt
    exact TauCeti.BraidGroup.artinRep_sigma_of_ne ⟨i.1, by omega⟩
      (Fin.ne_of_val_ne (by simp [TauCeti.BraidGroup.val_strand]; omega))
      (Fin.ne_of_val_ne (by simp [TauCeti.BraidGroup.val_strandSucc]; omega))

private lemma artinRep_braidRight (m n : ℕ) (b : BraidGroup n) :
    artinRep (m + n) (braidRight m n b) =
      tensorMulEquiv (MulEquiv.refl (FreeGroup (Fin m))) (artinRep n b) := by
  let F : MulAut (FreeGroup (Fin n)) →* MulAut (FreeGroup (Fin (m + n))) :=
    { toFun := fun φ ↦ tensorMulEquiv (MulEquiv.refl _) φ
      map_one' := tensorMulEquiv_refl m n
      map_mul' := fun φ ψ ↦ (tensorMulEquiv_trans (.refl _) (.refl _) ψ φ).symm }
  refine DFunLike.congr_fun (BraidGroup.hom_ext (f := (artinRep (m + n)).comp (braidRight m n))
    (g := F.comp (artinRep n)) fun j ↦ MulEquiv.toMonoidHom_injective (freeGroupAddElim_ext
      (FreeGroup.ext_hom _ _ fun k ↦ ?_) (FreeGroup.ext_hom _ _ fun l ↦ ?_))) b
  · simp only [MonoidHom.comp_apply, braidRight, BraidGroup.lift_sigma]
    change artinRep (m + n) (BraidGroup.sigma ⟨m + j.1, _⟩) (FreeGroup.of (Fin.castAdd n k)) =
      tensorMulEquiv (.refl _) (artinRep n (BraidGroup.sigma j)) (FreeGroup.of (Fin.castAdd n k))
    rw [tensorMulEquiv_of_castAdd, MulEquiv.refl_apply, FreeGroup.map.of]
    have := j.isLt
    exact TauCeti.BraidGroup.artinRep_sigma_of_ne ⟨m + j.1, by omega⟩
      (Fin.ne_of_val_ne (by simp [TauCeti.BraidGroup.val_strand]; omega))
      (Fin.ne_of_val_ne (by simp [TauCeti.BraidGroup.val_strandSucc]; omega))
  · simp only [MonoidHom.comp_apply, braidRight, BraidGroup.lift_sigma]
    change artinRep (m + n) (BraidGroup.sigma ⟨m + j.1, _⟩) (FreeGroup.of (Fin.natAdd m l)) =
      tensorMulEquiv (.refl _) (artinRep n (BraidGroup.sigma j)) (FreeGroup.of (Fin.natAdd m l))
    rw [tensorMulEquiv_of_natAdd]
    exact artinRep_sigma_reindex (Fin.natAdd m)
      (fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))) j ⟨m + j.1, by omega⟩
      (Fin.ext (by simp [TauCeti.BraidGroup.val_strand]))
      (Fin.ext (by simp [TauCeti.BraidGroup.val_strandSucc, Nat.add_assoc])) l

section
universe v w

/-- Embedding of `BraidGroup n` into `ProdCospan.of.{v, w} n ⟶ ProdCospan.of.{v, w} n` sending
`b` to the cospan `(artinRep n b⁻¹, id)`. -/
def braidEnd {n : ℕ} (b : BraidGroup n) : ProdCospan.of.{v, w} n ⟶ ProdCospan.of.{v, w} n :=
  ProdCospan.repHom (isoRep (artinRep n b⁻¹) (artinRep_orderedGenProd n b⁻¹))

@[simp] theorem braidEnd_one (n : ℕ) :
    braidEnd.{v, w} (1 : BraidGroup n) = 𝟙 (ProdCospan.of.{v, w} n) :=
  ProdCospan.hom_ext ((cospanHom_isoRep_eq_iff _ _ _ rfl).mpr (by rw [inv_one, map_one]; rfl))

theorem braidEnd_mul {n : ℕ} (b₁ b₂ : BraidGroup n) :
    braidEnd.{v, w} (b₁ * b₂) = braidEnd.{v, w} b₁ ≫ braidEnd.{v, w} b₂ := by
  refine ProdCospan.hom_ext ?_
  change CospanHom.mk (isoRep (artinRep n (b₁ * b₂)⁻¹) _) = cospanComp
    (CospanHom.mk (isoRep (artinRep n b₁⁻¹) _)) (CospanHom.mk (isoRep (artinRep n b₂⁻¹) _))
  rw [cospanComp_isoRep_isoRep, cospanHom_isoRep_eq_iff]; ext w; simp [mul_inv_rev]

@[simp] theorem braidEnd_inv_comp {n : ℕ} (b : BraidGroup n) :
    braidEnd.{v, w} b⁻¹ ≫ braidEnd.{v, w} b = 𝟙 (ProdCospan.of.{v, w} n) := by
  rw [← braidEnd_mul, inv_mul_cancel, braidEnd_one]

@[simp] theorem braidEnd_comp_inv {n : ℕ} (b : BraidGroup n) :
    braidEnd.{v, w} b ≫ braidEnd.{v, w} b⁻¹ = 𝟙 (ProdCospan.of.{v, w} n) := by
  rw [← braidEnd_mul, mul_inv_cancel, braidEnd_one]

/-- Isomorphism in `ProdCospan.{v, w}` associated to a braid `b : BraidGroup n`. -/
def braidEndIso {n : ℕ} (b : BraidGroup n) : ProdCospan.of.{v, w} n ≅ ProdCospan.of.{v, w} n where
  hom := braidEnd.{v, w} b; inv := braidEnd.{v, w} b⁻¹
  hom_inv_id := braidEnd_comp_inv b; inv_hom_id := braidEnd_inv_comp b

/-- Injectivity of `braidEnd : BraidGroup n → (of n ⟶ of n)`. -/
theorem braidEnd_injective (n : ℕ) : Function.Injective (braidEnd.{v, w} (n := n)) :=
  fun _ _ h ↦ inv_injective
    (artinRep_injective n ((cospanHom_isoRep_eq_iff _ _ _ _).mp (congrArg ULift.down h)))

/-- Group homomorphism `BraidGroup n →* Aut (ProdCospan.of.{v, w} n)` sending `b` to
`Aut.of (braidEndIso b⁻¹)` (matching `Aut` multiplication order). -/
def braidAut {n : ℕ} : BraidGroup n →* Aut (ProdCospan.of.{v, w} n) where
  toFun b := Aut.of (braidEndIso.{v, w} b⁻¹)
  map_one' := by ext; simp [braidEndIso]
  map_mul' _ _ := by ext; simp [braidEndIso, mul_inv_rev, braidEnd_mul]

/-- Injectivity of `braidAut : BraidGroup n →* Aut (of n)`. -/
theorem braidAut_injective (n : ℕ) : Function.Injective (braidAut.{v, w} (n := n)) :=
  fun _ _ h ↦ inv_injective (braidEnd_injective n (congrArg (fun a ↦ a.asIso.hom) h))

/-- Opposite-group homomorphism `BraidGroup n →* (Aut (ProdCospan.of.{v, w} n))ᵐᵒᵖ` preserving
left-to-right composition order. -/
def braidAutOp {n : ℕ} : BraidGroup n →* (Aut (ProdCospan.of.{v, w} n))ᵐᵒᵖ where
  toFun b := MulOpposite.op (Aut.of (braidEndIso.{v, w} b))
  map_one' := congrArg MulOpposite.op (by ext; simp [braidEndIso])
  map_mul' _ _ := (congrArg MulOpposite.op (by ext; simp [braidEndIso, braidEnd_mul])).trans
    (MulOpposite.op_mul _ _)

/-- Injectivity of `braidAutOp`. -/
theorem braidAutOp_injective (n : ℕ) : Function.Injective (braidAutOp.{v, w} (n := n)) :=
  fun _ _ h ↦ braidEnd_injective n (congrArg (fun a ↦ (MulOpposite.unop a).asIso.hom) h)

/-- Identification `(β_ (of 1) (of 1)).hom = braidEnd (sigma 0)`. -/
theorem braiding_one_one_hom :
    (β_ (ProdCospan.of.{v, w} 1) (ProdCospan.of.{v, w} 1)).hom =
      braidEnd.{v, w} (BraidGroup.sigma (0 : Fin 1)) := by
  refine ProdCospan.hom_ext ?_
  change CospanHom.mk (braidInvRep 1 1) =
    CospanHom.mk (isoRep (artinRep 2 (BraidGroup.sigma (0 : Fin 1))⁻¹) _)
  rw [braidInvRep_def, cospanHom_isoRep_eq_iff _ _ (braidBwdHom_orderedGenProd 1 1)
    (artinRep_orderedGenProd _ _)]
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun i ↦ ?_)
  have h0 : (0 : Fin 2) = BraidGroup.strand (0 : Fin 1) := Fin.ext (by simp)
  have h1 : (1 : Fin 2) = BraidGroup.strandSucc (0 : Fin 1) := Fin.ext (by simp)
  fin_cases i
  · change (braidHom 1 1).symm (FreeGroup.of (Fin.castAdd 1 0)) =
      artinRep 2 (BraidGroup.sigma (0 : Fin 1))⁻¹ (FreeGroup.of (0 : Fin 2))
    rw [braidHom_symm_of_castAdd, h0, TauCeti.BraidGroup.artinRep_inv_sigma_strand, ← h1]; rfl
  · change (braidHom 1 1).symm (FreeGroup.of (Fin.natAdd 1 0)) =
      artinRep 2 (BraidGroup.sigma (0 : Fin 1))⁻¹ (FreeGroup.of (1 : Fin 2))
    rw [braidHom_symm_of_natAdd, h1, TauCeti.BraidGroup.artinRep_inv_sigma_strandSucc,
      rightGenProd_def, orderedGenProd_one, FreeGroup.map.of, ← h0, ← h1]; rfl

/-- Identification `(β_ (of 1) (of 1)).inv = braidEnd (sigma 0)⁻¹`. -/
theorem braiding_one_one_inv :
    (β_ (ProdCospan.of.{v, w} 1) (ProdCospan.of.{v, w} 1)).inv =
      braidEnd.{v, w} (BraidGroup.sigma (0 : Fin 1))⁻¹ := by
  have h : (β_ (ProdCospan.of.{v, w} 1) (ProdCospan.of.{v, w} 1)).inv ≫
      ((β_ (ProdCospan.of.{v, w} 1) (ProdCospan.of.{v, w} 1)).hom ≫
        braidEnd.{v, w} (BraidGroup.sigma (0 : Fin 1))⁻¹) =
      (β_ (ProdCospan.of.{v, w} 1) (ProdCospan.of.{v, w} 1)).inv := by
    rw [braiding_one_one_hom, braidEnd_comp_inv]; exact Category.comp_id _
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h; exact h.symm

theorem braidEnd_sigma_ne_id {n : ℕ} (i : Fin (n - 1)) :
    braidEnd.{v, w} (BraidGroup.sigma i) ≠ 𝟙 (ProdCospan.of.{v, w} n) := by
  intro h; rw [← braidEnd_one n] at h; exact BraidGroup.sigma_ne_one i (braidEnd_injective n h)

theorem braidEnd_whiskerRight {m : ℕ} (b : BraidGroup m) (n : ℕ) :
    braidEnd.{v, w} b ▷ ProdCospan.of.{v, w} n = braidEnd.{v, w} (braidLeft m n b) := by
  refine ProdCospan.hom_ext ?_
  change cospanTensor (CospanHom.mk (isoRep (artinRep m b⁻¹) _)) (CospanHom.mk (idRep n)) =
    CospanHom.mk (isoRep (artinRep (m + n) (braidLeft m n b)⁻¹) _)
  rw [cospanTensor_isoRep_isoRep _ _ _ rfl, cospanHom_isoRep_eq_iff, ← map_inv (braidLeft m n),
    artinRep_braidLeft]

theorem braidEnd_whiskerLeft (m : ℕ) {n : ℕ} (b : BraidGroup n) :
    ProdCospan.of.{v, w} m ◁ braidEnd.{v, w} b = braidEnd.{v, w} (braidRight m n b) := by
  refine ProdCospan.hom_ext ?_
  change cospanTensor (CospanHom.mk (idRep m)) (CospanHom.mk (isoRep (artinRep n b⁻¹) _)) =
    CospanHom.mk (isoRep (artinRep (m + n) (braidRight m n b)⁻¹) _)
  rw [cospanTensor_isoRep_isoRep _ rfl _ _, cospanHom_isoRep_eq_iff, ← map_inv (braidRight m n),
    artinRep_braidRight]

theorem braidEnd_tensor {m n : ℕ} (b₁ : BraidGroup m) (b₂ : BraidGroup n) :
    braidEnd.{v, w} b₁ ⊗ₘ braidEnd.{v, w} b₂ =
      braidEnd.{v, w} (braidLeft m n b₁ * braidRight m n b₂) := by
  rw [MonoidalCategory.tensorHom_def, braidEnd_whiskerRight, braidEnd_whiskerLeft, braidEnd_mul]
  rfl

theorem braidEnd_natAdd (n : ℕ) {m : ℕ} (b : BraidGroup (m + 1)) :
    ProdCospan.of.{v, w} n ◁ braidEnd.{v, w} b = braidEnd.{v, w} (BraidGroup.natAdd n b) := by
  rw [braidEnd_whiskerLeft]; congr 1
  exact DFunLike.congr_fun (BraidGroup.hom_ext fun i ↦ by
    rw [braidRight, BraidGroup.lift_sigma, BraidGroup.natAdd_sigma]; rfl) b

private lemma artinRep_castAdd_eq {n : ℕ} (m : ℕ) (b : BraidGroup (n + 1)) :
    artinRep (n + m + 1) (BraidGroup.castAdd m b) =
      conjAutEquiv (FreeGroup.freeGroupCongr (finCongr (Nat.add_right_comm n 1 m)))
        (artinRep (n + 1 + m) (braidLeft (n + 1) m b)) := by
  let e := FreeGroup.freeGroupCongr (finCongr (Nat.add_right_comm n 1 m))
  refine DFunLike.congr_fun (BraidGroup.hom_ext
    (f := (artinRep (n + m + 1)).comp (BraidGroup.castAdd m))
    (g := (conjAutEquiv e).comp ((artinRep (n + 1 + m)).comp (braidLeft (n + 1) m)))
    fun i ↦ MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun k ↦ ?_)) b
  obtain ⟨k', rfl⟩ := (finCongr (Nat.add_right_comm n 1 m)).surjective k
  simpa [conjAutEquiv, braidLeft, e, BraidGroup.castAdd_sigma, BraidGroup.lift_sigma] using
    artinRep_sigma_reindex (finCongr (Nat.add_right_comm n 1 m)) (Equiv.injective _)
      ⟨i.1, by omega⟩ (Fin.castAdd m i) (Fin.ext (by simp)) (Fin.ext (by simp)) k'

theorem braidEnd_castAdd {n : ℕ} (m : ℕ) (b : BraidGroup (n + 1)) :
    braidEnd.{v, w} (BraidGroup.castAdd m b) =
      eqToHom (congrArg ProdCospan.of (Nat.add_right_comm n 1 m).symm) ≫
        (braidEnd.{v, w} b ▷ ProdCospan.of.{v, w} m) ≫
        eqToHom (congrArg ProdCospan.of (Nat.add_right_comm n 1 m)) := by
  rw [braidEnd_whiskerRight]; refine ProdCospan.hom_ext ?_
  change CospanHom.mk (isoRep (artinRep (n + m + 1) (BraidGroup.castAdd m b)⁻¹) _) =
    cospanComp (m := n + m + 1) (n := n + 1 + m) (p := n + m + 1)
      (eqToHom (congrArg ProdCospan.of (Nat.add_right_comm n 1 m).symm)).down
      (cospanComp (m := n + 1 + m) (n := n + 1 + m) (p := n + m + 1)
        (CospanHom.mk (isoRep (artinRep (n + 1 + m) (braidLeft (n + 1) m b)⁻¹) _))
        (eqToHom (congrArg ProdCospan.of (Nat.add_right_comm n 1 m))).down)
  rw [eqToHom_down_eq_castIsoRep (Nat.add_right_comm n 1 m).symm,
    eqToHom_down_eq_castIsoRep (Nat.add_right_comm n 1 m), cospanComp_isoRep_isoRep,
    cospanComp_isoRep_isoRep, cospanHom_isoRep_eq_iff, ← map_inv, ← map_inv,
    artinRep_castAdd_eq m b⁻¹]
  ext x; simp [conjAutEquiv]

end

end BraidEmbedding

end Papers.arxiv_1701_00567
