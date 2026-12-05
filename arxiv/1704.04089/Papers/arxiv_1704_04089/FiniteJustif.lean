module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajeet Bajpai, Peter G. Doyle,
   "Equivariant division", arXiv:1704.04089v1, https://arxiv.org/abs/1704.04089. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_1704_04089.FinitelyCancelling

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.Rat
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Logic.Equiv.Set
import TauCeti.GroupTheory.GroupAction.Burnside

/-!
# The Feldman–Propp Characterization of Finitely Cancelling Subgroups

This module formalizes the Feldman–Propp characterization in Bajpai and Doyle,
*Equivariant division* (`arXiv:1704.04089v1`): a subgroup
`Γ ≤ Equiv.Perm C` acting on a finite set `C` is finitely cancelling if and only if
`Γ` has a global fixed point in `C`.

The backward direction is already proved in `Papers.arxiv_1704_04089.FinitelyCancelling`
(`isFinitelyCancelling_of_fixedPoints_nonempty`). For the forward direction, we develop:

1. **Burnside's fixed-point isomorphism criterion**
   (`nonempty_mulActionEquiv_of_card_fixedBy_eq`): two finite `G`-sets with identical
   fixed-point cardinalities `Nat.card (MulAction.fixedPoints H X)` for every subgroup
   `H : Subgroup G` are `G`-equivariantly bijective.
2. **Rational Burnside ghost-projector construction**
   (`exists_finite_gSet_pair_fixedPoints_eq_lt_top`): for every finite group `G`, there exist
   finite `G`-sets `A₀, B₀ : Type 0` whose `H`-fixed-point cardinalities agree for all proper
   subgroups `H < ⊤`, while differing at `⊤`.
3. **Obstruction when `MulAction.fixedPoints Γ C = ∅`**
   (`not_isFinitelyCancelling_of_fixedPoints_eq_empty` and
   `isFinitelyCancelling_iff_nonempty_fixedPoints`): `A₀ × C` and `B₀ × C` have equal
   `H`-fixed-point counts for every `H ≤ Γ`, yielding a `Γ`-equivariant bijection
   `f : A₀ × C ≃ B₀ × C`, whereas no `Γ`-equivariant bijection `A₀ ≃ B₀` can exist.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1704_04089.nonempty_mulActionEquiv_of_card_fixedBy_eq`: Burnside's
  fixed-point isomorphism theorem for finite `G`-sets.
- `Papers.arxiv_1704_04089.exists_finite_gSet_pair_fixedPoints_eq_lt_top`: finite `G`-set
  pair realizing the ghost projector at `⊤`.
- `Papers.arxiv_1704_04089.not_isFinitelyCancelling_of_fixedPoints_eq_empty`: failure of
  finite cancellation when `Γ` has no global fixed point in `C`.
- `Papers.arxiv_1704_04089.isFinitelyCancelling_iff_nonempty_fixedPoints`:
  `IsFinitelyCancelling Γ ↔ (MulAction.fixedPoints Γ C).Nonempty`.

## Source correspondence

- Section 3, Theorem 4 (`equi.tex:411-419`):
  `nonempty_mulActionEquiv_of_card_fixedBy_eq`,
  `exists_finite_gSet_pair_fixedPoints_eq_lt_top`,
  `not_isFinitelyCancelling_of_fixedPoints_eq_empty`,
  `isFinitelyCancelling_iff_nonempty_fixedPoints`.

## Formalization notes

As throughout Sections 1–2, `equi.tex:118` assumes `C` is a nonempty finite set;
`isFinitelyCancelling_iff_nonempty_fixedPoints` holds for all `[Finite C]`, as both sides fail
when `C` is empty.
-/

public section

namespace Papers.arxiv_1704_04089

/-! ### Burnside's fixed-point isomorphism criterion -/

section BurnsideCriterion

private lemma card_fixedPoints_bot {G X : Type*} [Group G] [MulAction G X] :
    Nat.card (MulAction.fixedPoints (⊥ : Subgroup G) X) = Nat.card X := by
  have huniv : MulAction.fixedPoints (⊥ : Subgroup G) X = Set.univ := by
    ext x
    simp [MulAction.mem_fixedPoints, Subgroup.mk_smul]
  rw [huniv]
  exact Nat.card_congr (Equiv.Set.univ X)

private def fixedPointsEquivOfEquivariant {G X Y : Type*} [Group G]
    [MulAction G X] [MulAction G Y] (H : Subgroup G) (e : X ≃ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    MulAction.fixedPoints H X ≃ MulAction.fixedPoints H Y where
  toFun x := ⟨e x.1, fun h ↦ by rw [Subgroup.smul_def, ← he]; exact congrArg e (x.2 h)⟩
  invFun y := ⟨e.symm y.1, fun h ↦ e.injective <| by
    rw [Subgroup.smul_def, he, e.apply_symm_apply]; exact y.2 h⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

private lemma card_fixedPoints_congr {G X Y : Type*} [Group G]
    [MulAction G X] [MulAction G Y] (H : Subgroup G) (e : X ≃ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    Nat.card (MulAction.fixedPoints H X) = Nat.card (MulAction.fixedPoints H Y) :=
  Nat.card_congr (fixedPointsEquivOfEquivariant H e he)

private def quotientEquivOfEq {G : Type*} [Group G] {H₁ H₂ : Subgroup G} (h : H₁ = H₂) :
    (G ⧸ H₁) ≃ (G ⧸ H₂) where
  toFun q := Quotient.liftOn' q (fun g : G ↦ (g : G ⧸ H₂)) fun _ _ hrel ↦
    QuotientGroup.eq.mpr (by rw [← h]; exact QuotientGroup.leftRel_apply.mp hrel)
  invFun q := Quotient.liftOn' q (fun g : G ↦ (g : G ⧸ H₁)) fun _ _ hrel ↦
    QuotientGroup.eq.mpr (by rw [h]; exact QuotientGroup.leftRel_apply.mp hrel)
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl

private lemma quotientEquivOfEq_smul {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (h : H₁ = H₂) (g : G) (q : G ⧸ H₁) :
    quotientEquivOfEq h (g • q) = g • quotientEquivOfEq h q := by
  refine Quotient.inductionOn' q fun a ↦ ?_
  change quotientEquivOfEq h (g • (a : G ⧸ H₁)) = g • quotientEquivOfEq h (a : G ⧸ H₁)
  rw [MulAction.Quotient.smul_coe]
  change ((g • a : G) : G ⧸ H₂) = g • (a : G ⧸ H₂)
  rw [MulAction.Quotient.smul_coe]

private lemma orbitEquivQuotientStabilizer_symm_smul {G X : Type*} [Group G] [MulAction G X]
    (b : X) (g : G) (q : G ⧸ MulAction.stabilizer G b) :
    (MulAction.orbitEquivQuotientStabilizer G b).symm (g • q) =
      g • (MulAction.orbitEquivQuotientStabilizer G b).symm q := by
  refine Quotient.inductionOn' q fun a ↦ Subtype.ext ?_
  change ((MulAction.orbitEquivQuotientStabilizer G b).symm ((g * a : G) :
      G ⧸ MulAction.stabilizer G b) : X) =
    g • ((MulAction.orbitEquivQuotientStabilizer G b).symm (a :
      G ⧸ MulAction.stabilizer G b) : X)
  rw [MulAction.orbitEquivQuotientStabilizer_symm_apply,
    MulAction.orbitEquivQuotientStabilizer_symm_apply, mul_smul]

private lemma orbitEquivQuotientStabilizer_smul {G X : Type*} [Group G] [MulAction G X]
    (b : X) (g : G) (x : MulAction.orbit G b) :
    MulAction.orbitEquivQuotientStabilizer G b (g • x) =
      g • MulAction.orbitEquivQuotientStabilizer G b x := by
  have heq := orbitEquivQuotientStabilizer_symm_smul b g
    (MulAction.orbitEquivQuotientStabilizer G b x)
  rw [Equiv.symm_apply_apply] at heq
  exact (Equiv.eq_symm_apply _).mp heq.symm

private noncomputable def orbitEquivOfStabilizerEq {G X Y : Type*} [Group G]
    [MulAction G X] [MulAction G Y] {x₀ : X} {y₀ : Y}
    (hstab : MulAction.stabilizer G x₀ = MulAction.stabilizer G y₀) :
    MulAction.orbit G x₀ ≃ MulAction.orbit G y₀ :=
  (MulAction.orbitEquivQuotientStabilizer G x₀).trans
    ((quotientEquivOfEq hstab).trans (MulAction.orbitEquivQuotientStabilizer G y₀).symm)

private lemma orbitEquivOfStabilizerEq_smul {G X Y : Type*} [Group G]
    [MulAction G X] [MulAction G Y] {x₀ : X} {y₀ : Y}
    (hstab : MulAction.stabilizer G x₀ = MulAction.stabilizer G y₀)
    (g : G) (x : MulAction.orbit G x₀) :
    orbitEquivOfStabilizerEq hstab (g • x) = g • orbitEquivOfStabilizerEq hstab x := by
  simp only [orbitEquivOfStabilizerEq, Equiv.trans_apply]
  rw [orbitEquivQuotientStabilizer_smul, quotientEquivOfEq_smul,
    orbitEquivQuotientStabilizer_symm_smul]

@[instance_reducible]
private def orbitComplMulAction (G : Type*) {X : Type*} [Group G] [MulAction G X] (x₀ : X) :
    MulAction G ↥((MulAction.orbit G x₀)ᶜ) where
  smul g x := ⟨g • x.1, fun h ↦ x.2 (by
    have hinv := MulAction.mem_orbit_of_mem_orbit g⁻¹ h
    rwa [inv_smul_smul] at hinv)⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g₁ g₂ x := Subtype.ext (mul_smul g₁ g₂ x.1)

private noncomputable def fixedPointsOrbitSumComplEquiv {G X : Type*} [Group G] [MulAction G X]
    (x₀ : X) (K : Subgroup G) :
    let _ := orbitComplMulAction G x₀
    MulAction.fixedPoints K X ≃
      MulAction.fixedPoints K (MulAction.orbit G x₀) ⊕
        MulAction.fixedPoints K ↥((MulAction.orbit G x₀)ᶜ) := by
  classical
  let _ := orbitComplMulAction G x₀
  exact
    { toFun := fun ⟨x, hx⟩ ↦
        if h : x ∈ MulAction.orbit G x₀ then
          Sum.inl ⟨⟨x, h⟩, fun k ↦ Subtype.ext (hx k)⟩
        else
          Sum.inr ⟨⟨x, h⟩, fun k ↦ Subtype.ext (hx k)⟩
      invFun := Sum.elim
        (fun x ↦ ⟨x.1.1, fun k ↦ congrArg Subtype.val (x.2 k)⟩)
        (fun x ↦ ⟨x.1.1, fun k ↦ congrArg Subtype.val (x.2 k)⟩)
      left_inv := fun ⟨x, hx⟩ ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨⟨x, hx⟩, _⟩ | ⟨⟨x, hx⟩, _⟩
        · dsimp; rw [dite_eq_left hx]
        · dsimp; rw [dite_eq_right hx] }

private lemma stabilizer_eq_of_le_max {G X Y : Type*} [Group G] [Finite G] [Finite X]
    [MulAction G X] [MulAction G Y] (x₀ : X)
    (hcard : Nat.card (MulAction.fixedPoints (MulAction.stabilizer G x₀) X) =
      Nat.card (MulAction.fixedPoints (MulAction.stabilizer G x₀) Y))
    (hmax : ∀ y : Y,
      Nat.card (MulAction.stabilizer G y) ≤ Nat.card (MulAction.stabilizer G x₀)) :
    ∃ y₀ : Y, MulAction.stabilizer G x₀ = MulAction.stabilizer G y₀ := by
  let H := MulAction.stabilizer G x₀
  have hposX : 0 < Nat.card (MulAction.fixedPoints H X) := by
    have : Nonempty (MulAction.fixedPoints H X) := ⟨⟨x₀, fun h ↦ h.2⟩⟩
    exact Nat.card_pos
  obtain ⟨⟨y₀, hy₀⟩⟩ := (Nat.card_pos_iff.mp (hcard ▸ hposX)).1
  exact ⟨y₀, Subgroup.eq_of_le_of_card_ge (fun g hg ↦ hy₀ ⟨g, hg⟩) (hmax y₀)⟩

private lemma exists_same_stabilizer_of_card_fixedPoints_eq {G X Y : Type*} [Group G] [Finite G]
    [Finite X] [Finite Y] [Nonempty X] [MulAction G X] [MulAction G Y]
    (hcard : ∀ H : Subgroup G,
      Nat.card (MulAction.fixedPoints H X) = Nat.card (MulAction.fixedPoints H Y)) :
    ∃ (x₀ : X) (y₀ : Y), MulAction.stabilizer G x₀ = MulAction.stabilizer G y₀ := by
  classical
  have hcardY_pos : 0 < Nat.card Y := by
    rw [← card_fixedPoints_bot (G := G), ← hcard ⊥, card_fixedPoints_bot]
    exact Nat.card_pos
  have hY_ne : Nonempty Y := (Nat.card_pos_iff.mp hcardY_pos).1
  let _ : Fintype (X ⊕ Y) := Fintype.ofFinite (X ⊕ Y)
  let stabCard : X ⊕ Y → ℕ := Sum.elim
    (fun x ↦ Nat.card (MulAction.stabilizer G x))
    (fun y ↦ Nat.card (MulAction.stabilizer G y))
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image (Finset.univ : Finset (X ⊕ Y)) stabCard
    ⟨Sum.inl (Classical.arbitrary X), Finset.mem_univ _⟩
  cases z with
  | inl x₀ =>
    obtain ⟨y₀, hy₀⟩ :=
      stabilizer_eq_of_le_max x₀ (hcard _) (fun y ↦ hz (Sum.inr y) (Finset.mem_univ _))
    exact ⟨x₀, y₀, hy₀⟩
  | inr y₀ =>
    obtain ⟨x₀, hx₀⟩ :=
      stabilizer_eq_of_le_max y₀ (hcard _).symm (fun x ↦ hz (Sum.inl x) (Finset.mem_univ _))
    exact ⟨x₀, y₀, hx₀.symm⟩

private theorem nonempty_mulActionEquiv_aux {G : Type*} [Group G] [Finite G] :
    ∀ (n : ℕ) {X : Type*} {Y : Type*} [Finite X] [Finite Y]
      [MulAction G X] [MulAction G Y],
      Nat.card X ≤ n →
      (∀ H : Subgroup G,
        Nat.card (MulAction.fixedPoints H X) = Nat.card (MulAction.fixedPoints H Y)) →
      ∃ e : X ≃ Y, ∀ (g : G) (x : X), e (g • x) = g • e x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X Y _ _ _ _ hle hcard
    by_cases hX : IsEmpty X
    · have hY0 : Nat.card Y = 0 := by
        rw [← card_fixedPoints_bot (G := G), ← hcard ⊥, card_fixedPoints_bot]
        exact Nat.card_eq_zero.mpr (Or.inl hX)
      have hY : IsEmpty Y :=
        (Nat.card_eq_zero.mp hY0).elim id (fun hinf ↦ False.elim hinf.false)
      exact ⟨Equiv.equivOfIsEmpty X Y, fun _ x ↦ isEmptyElim x⟩
    · have hXne : Nonempty X := not_isEmpty_iff.mp hX
      obtain ⟨x₀, y₀, hstab⟩ := exists_same_stabilizer_of_card_fixedPoints_eq hcard
      let _ := orbitComplMulAction G x₀
      let _ := orbitComplMulAction G y₀
      let eOrb := orbitEquivOfStabilizerEq hstab
      have heOrb : ∀ (g : G) (x : MulAction.orbit G x₀), eOrb (g • x) = g • eOrb x :=
        orbitEquivOfStabilizerEq_smul hstab
      have hcompl_card : ∀ K : Subgroup G,
          Nat.card (MulAction.fixedPoints K ↥((MulAction.orbit G x₀)ᶜ)) =
            Nat.card (MulAction.fixedPoints K ↥((MulAction.orbit G y₀)ᶜ)) := by
        intro K
        have hsumX :=
          (Nat.card_congr (fixedPointsOrbitSumComplEquiv x₀ K)).trans Nat.card_sum
        have hsumY :=
          (Nat.card_congr (fixedPointsOrbitSumComplEquiv y₀ K)).trans Nat.card_sum
        have horb_eq := card_fixedPoints_congr K eOrb heOrb
        have htotal := hcard K
        omega
      have hlt_n : Nat.card ↥((MulAction.orbit G x₀)ᶜ) < n := by
        classical
        have hsum : Nat.card X =
            Nat.card ↥(MulAction.orbit G x₀) + Nat.card ↥((MulAction.orbit G x₀)ᶜ) := by
          rw [← Nat.card_sum]
          exact Nat.card_congr (Equiv.Set.sumCompl (MulAction.orbit G x₀)).symm
        have hpos : 0 < Nat.card ↥(MulAction.orbit G x₀) := by
          have : Nonempty ↥(MulAction.orbit G x₀) := ⟨⟨x₀, MulAction.mem_orbit_self x₀⟩⟩
          exact Nat.card_pos
        omega
      obtain ⟨eCompl, heCompl⟩ :=
        ih (Nat.card ↥((MulAction.orbit G x₀)ᶜ)) hlt_n le_rfl hcompl_card
      classical
      let e : X ≃ Y :=
        ((Equiv.Set.sumCompl (MulAction.orbit G x₀)).symm.trans
          (eOrb.sumCongr eCompl)).trans
          (Equiv.Set.sumCompl (MulAction.orbit G y₀))
      refine ⟨e, fun g x ↦ ?_⟩
      by_cases hx : x ∈ MulAction.orbit G x₀
      · have hgx : g • x ∈ MulAction.orbit G x₀ := MulAction.mem_orbit_of_mem_orbit g hx
        simp only [e, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hx,
          Equiv.Set.sumCompl_symm_apply_of_mem hgx, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.Set.sumCompl_apply_inl]
        have hsmul : (⟨g • x, hgx⟩ : MulAction.orbit G x₀) = g • ⟨x, hx⟩ := rfl
        rw [hsmul, heOrb]
        rfl
      · have hgx : g • x ∉ MulAction.orbit G x₀ := fun h ↦ hx (by
          have hinv := MulAction.mem_orbit_of_mem_orbit g⁻¹ h
          rwa [inv_smul_smul] at hinv)
        simp only [e, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hx,
          Equiv.Set.sumCompl_symm_apply_of_notMem hgx, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.Set.sumCompl_apply_inr]
        have hsmul : (⟨g • x, hgx⟩ : ↥((MulAction.orbit G x₀)ᶜ)) = g • ⟨x, hx⟩ := rfl
        rw [hsmul, heCompl]
        rfl

/-- **Burnside's fixed-point isomorphism criterion**: two finite `G`-sets with identical
subgroup fixed-point cardinalities for every `H : Subgroup G` are `G`-equivariantly bijective. -/
theorem nonempty_mulActionEquiv_of_card_fixedBy_eq {G : Type*} {X : Type*} {Y : Type*}
    [Group G] [Finite G] [Finite X] [Finite Y] [MulAction G X] [MulAction G Y]
    (hcard : ∀ H : Subgroup G,
      Nat.card (MulAction.fixedPoints H X) = Nat.card (MulAction.fixedPoints H Y)) :
    ∃ e : X ≃ Y, ∀ (g : G) (x : X), e (g • x) = g • e x :=
  nonempty_mulActionEquiv_aux (Nat.card X) le_rfl hcard

end BurnsideCriterion

/-! ### Rational Burnside ghost-projector construction -/

section GhostProjector

@[instance_reducible]
private noncomputable def fintypeSubgroup (G : Type*) [Group G] [Finite G] :
    Fintype (Subgroup G) :=
  let _ : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  Fintype.ofFinite (Subgroup G)

private def IsConjSubgroup {G : Type*} [Group G] (H₁ H₂ : Subgroup G) : Prop :=
  ∃ g : G, H₁.map (MulAut.conj g).toMonoidHom = H₂

private lemma isConjSubgroup_refl {G : Type*} [Group G] (H : Subgroup G) :
    IsConjSubgroup H H :=
  ⟨1, by ext x; simp⟩

private lemma isConjSubgroup_symm {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (h : IsConjSubgroup H₁ H₂) : IsConjSubgroup H₂ H₁ := by
  rcases h with ⟨g, rfl⟩
  refine ⟨g⁻¹, ?_⟩
  ext x
  simp [mul_assoc]

private lemma isConjSubgroup_trans {G : Type*} [Group G] {H₁ H₂ H₃ : Subgroup G}
    (h₁ : IsConjSubgroup H₁ H₂) (h₂ : IsConjSubgroup H₂ H₃) :
    IsConjSubgroup H₁ H₃ := by
  rcases h₁ with ⟨g₁, rfl⟩
  rcases h₂ with ⟨g₂, rfl⟩
  refine ⟨g₂ * g₁, ?_⟩
  ext x
  simp only [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mul_inv_rev, mul_assoc]

private lemma card_eq_of_isConjSubgroup {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (h : IsConjSubgroup H₁ H₂) : Nat.card H₁ = Nat.card H₂ := by
  rcases h with ⟨g, rfl⟩
  exact Nat.card_congr ((MulAut.conj g).subgroupMap H₁).toEquiv

private lemma eq_top_iff_of_isConjSubgroup {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (h : IsConjSubgroup H₁ H₂) : H₁ = ⊤ ↔ H₂ = ⊤ := by
  rcases h with ⟨g, rfl⟩
  rw [Subgroup.eq_top_iff', Subgroup.eq_top_iff']
  refine ⟨fun h1 x ↦ Subgroup.mem_map_equiv.mpr (h1 _), fun h2 x ↦ ?_⟩
  have hx := h2 (MulAut.conj g x)
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, MulAut.conj_apply] at hx
  simpa [mul_assoc] using hx

private lemma mem_fixedPoints_conj_smul {G : Type*} [Group G] {H M : Subgroup G}
    {q : G ⧸ M} (hq : q ∈ MulAction.fixedPoints H (G ⧸ M)) (g : G) :
    g • q ∈ MulAction.fixedPoints (H.map (MulAut.conj g).toMonoidHom) (G ⧸ M) := by
  rintro ⟨k, hk⟩
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply] at hk
  have hq' := hq ⟨g⁻¹ * k * g, hk⟩
  rw [Subgroup.mk_smul] at hq' ⊢
  calc
    k • (g • q) = (g * (g⁻¹ * k * g)) • q := by
      rw [← mul_smul]; congr 1; simp [mul_assoc]
    _ = g • q := by rw [mul_smul, hq']

private noncomputable def fixedPointsConjSubgroupEquiv {G : Type*} [Group G]
    (H M : Subgroup G) (g : G) :
    MulAction.fixedPoints H (G ⧸ M) ≃
      MulAction.fixedPoints (H.map (MulAut.conj g).toMonoidHom) (G ⧸ M) where
  toFun q := ⟨g • q.1, mem_fixedPoints_conj_smul q.2 g⟩
  invFun q := ⟨g⁻¹ • q.1, fun ⟨h, hh⟩ ↦ by
    have hmap : (H.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = H := by
      ext x; simp [mul_assoc]
    exact (mem_fixedPoints_conj_smul q.2 g⁻¹) ⟨h, hmap.symm ▸ hh⟩⟩
  left_inv q := Subtype.ext (inv_smul_smul g q.1)
  right_inv q := Subtype.ext (smul_inv_smul g q.1)

private lemma card_fixedPoints_conj_quotient {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (M : Subgroup G) (h : IsConjSubgroup H₁ H₂) :
    Nat.card (MulAction.fixedPoints H₁ (G ⧸ M)) =
      Nat.card (MulAction.fixedPoints H₂ (G ⧸ M)) := by
  rcases h with ⟨g, rfl⟩
  exact Nat.card_congr (fixedPointsConjSubgroupEquiv H₁ M g)

private lemma isConjSubgroup_of_mem_fixedPoints_quotient {G : Type*} [Group G]
    {H M : Subgroup G} {q : G ⧸ M} (hq : q ∈ MulAction.fixedPoints H (G ⧸ M)) :
    ∃ g : G, H.map (MulAut.conj g⁻¹).toMonoidHom ≤ M := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨g, fun k hk ↦ ?_⟩
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, inv_inv] at hk
  have hfix := hq ⟨g * k * g⁻¹, hk⟩
  rw [Subgroup.mk_smul, MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at hfix
  simpa [mul_assoc] using hfix

private lemma card_fixedPoints_quotient_eq_zero_of_lt {G : Type*} [Group G] [Finite G]
    {H M : Subgroup G} (hlt : Nat.card M < Nat.card H) :
    Nat.card (MulAction.fixedPoints H (G ⧸ M)) = 0 := by
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨q, hq⟩ ↦ ?_⟩)
  obtain ⟨g, hle⟩ := isConjSubgroup_of_mem_fixedPoints_quotient hq
  have hle_card : Nat.card (H.map (MulAut.conj g⁻¹).toMonoidHom) ≤ Nat.card M :=
    Nat.card_le_card_of_injective (Set.inclusion hle) (Set.inclusion_injective hle)
  rw [← card_eq_of_isConjSubgroup ⟨g⁻¹, rfl⟩] at hle_card
  omega

private lemma card_fixedPoints_quotient_eq_zero_of_not_isConj {G : Type*} [Group G] [Finite G]
    {H M : Subgroup G} (heq : Nat.card M = Nat.card H) (hnc : ¬ IsConjSubgroup M H) :
    Nat.card (MulAction.fixedPoints H (G ⧸ M)) = 0 := by
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨q, hq⟩ ↦ hnc ?_⟩)
  obtain ⟨g, hle⟩ := isConjSubgroup_of_mem_fixedPoints_quotient hq
  have hle_card : Nat.card M ≤ Nat.card (H.map (MulAut.conj g⁻¹).toMonoidHom) := by
    rw [← card_eq_of_isConjSubgroup ⟨g⁻¹, rfl⟩, heq]
  exact isConjSubgroup_symm ⟨g⁻¹, Subgroup.eq_of_le_of_card_ge hle hle_card⟩

private lemma card_fixedPoints_top_quotient_top {G : Type*} [Group G] :
    Nat.card (MulAction.fixedPoints (⊤ : Subgroup G) (G ⧸ (⊤ : Subgroup G))) = 1 := by
  have hsub : ∀ q₁ q₂ : G ⧸ (⊤ : Subgroup G), q₁ = q₂ := fun q₁ q₂ ↦
    Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ QuotientGroup.eq.mpr (Subgroup.mem_top _)
  have : Unique (MulAction.fixedPoints (⊤ : Subgroup G) (G ⧸ (⊤ : Subgroup G))) :=
    ⟨⟨((1 : G) : G ⧸ (⊤ : Subgroup G)), fun _ ↦ hsub _ _⟩, fun q ↦ Subtype.ext (hsub q.1 _)⟩
  exact Nat.card_unique

private noncomputable def ghostDenom {G : Type*} [Group G] [Fintype (Subgroup G)]
    (H : Subgroup G) : ℕ :=
  ∑ M : Subgroup G,
    @ite _ (IsConjSubgroup M H) (Classical.propDecidable _)
      (Nat.card (MulAction.fixedPoints H (G ⧸ M))) 0

private lemma ghostDenom_pos {G : Type*} [Group G] [Finite G] [Fintype (Subgroup G)]
    (H : Subgroup G) :
    0 < ghostDenom H := by
  classical
  let _ : Finite (G ⧸ H) := Finite.of_surjective _ QuotientGroup.mk_surjective
  have h1 : ((1 : G) : G ⧸ H) ∈ MulAction.fixedPoints H (G ⧸ H) := by
    rintro ⟨h, hh⟩
    rw [Subgroup.mk_smul, MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
    simpa using hh
  have hpos : 0 < Nat.card (MulAction.fixedPoints H (G ⧸ H)) := by
    have : Nonempty (MulAction.fixedPoints H (G ⧸ H)) := ⟨⟨((1 : G) : G ⧸ H), h1⟩⟩
    exact Nat.card_pos
  have hsum :
      ghostDenom H = Nat.card (MulAction.fixedPoints H (G ⧸ H)) +
        ∑ M ∈ Finset.univ.erase H,
          @ite _ (IsConjSubgroup M H) (Classical.propDecidable _)
            (Nat.card (MulAction.fixedPoints H (G ⧸ M))) 0 := by
    rw [ghostDenom, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ H),
      ite_eq_left_iff.mpr fun hne ↦ absurd (isConjSubgroup_refl H) hne]
  omega

private lemma ghostDenom_eq_of_isConjSubgroup {G : Type*} [Group G] [Fintype (Subgroup G)]
    {H₁ H₂ : Subgroup G} (h : IsConjSubgroup H₁ H₂) :
    ghostDenom H₁ = ghostDenom H₂ := by
  classical
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hconj : IsConjSubgroup M H₁ ↔ IsConjSubgroup M H₂ :=
    ⟨fun hm ↦ isConjSubgroup_trans hm h,
      fun hm ↦ isConjSubgroup_trans hm (isConjSubgroup_symm h)⟩
  simp only [hconj, card_fixedPoints_conj_quotient M h]

private noncomputable def ghostCoeff {G : Type*} [Group G] [Finite G] [Fintype (Subgroup G)]
    (H : Subgroup G) : ℚ :=
  @dite _ (H = ⊤) (Classical.propDecidable _)
    (fun _ ↦ 1)
    (fun _ ↦
      -(∑ M : Subgroup G,
          @dite _ (Nat.card H < Nat.card M) (Classical.propDecidable _)
            (fun hlt ↦
              have : Nat.card G - Nat.card M < Nat.card G - Nat.card H := by
                have hle : Nat.card M ≤ Nat.card G :=
                  Nat.card_le_card_of_injective (Subtype.val : M → G) Subtype.val_injective
                omega
              ghostCoeff M * (Nat.card (MulAction.fixedPoints H (G ⧸ M)) : ℚ))
            (fun _ ↦ 0)) / (ghostDenom H : ℚ))
termination_by Nat.card G - Nat.card H

private lemma ghostCoeff_top {G : Type*} [Group G] [Finite G] [Fintype (Subgroup G)] :
    ghostCoeff (⊤ : Subgroup G) = 1 := by
  rw [ghostCoeff]
  exact dite_eq_left rfl

private lemma ghostCoeff_ne_top {G : Type*} [Group G] [Finite G] [Fintype (Subgroup G)]
    {H : Subgroup G} (hH : H ≠ ⊤) :
    ghostCoeff H =
      -(∑ M : Subgroup G,
          @ite _ (Nat.card H < Nat.card M) (Classical.propDecidable _)
            (ghostCoeff M * (Nat.card (MulAction.fixedPoints H (G ⧸ M)) : ℚ)) 0) /
        (ghostDenom H : ℚ) := by
  classical
  rw [ghostCoeff, dite_eq_right hH]
  congr 2

private lemma ghostCoeff_eq_of_isConjSubgroup {G : Type*} [Group G] [Finite G]
    [Fintype (Subgroup G)] {H₁ H₂ : Subgroup G} (h : IsConjSubgroup H₁ H₂) :
    ghostCoeff H₁ = ghostCoeff H₂ := by
  classical
  by_cases h1 : H₁ = ⊤
  · have h2 : H₂ = ⊤ := (eq_top_iff_of_isConjSubgroup h).mp h1
    rw [h1, h2]
  · have h2 : H₂ ≠ ⊤ := fun h2' ↦ h1 ((eq_top_iff_of_isConjSubgroup h).mpr h2')
    rw [ghostCoeff_ne_top h1, ghostCoeff_ne_top h2, ghostDenom_eq_of_isConjSubgroup h]
    congr 2
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [card_eq_of_isConjSubgroup h, card_fixedPoints_conj_quotient M h]

private lemma sum_ghostCoeff_mul_card_fixedPoints_ne_top {G : Type*} [Group G] [Finite G]
    [Fintype (Subgroup G)] {H : Subgroup G} (hH : H ≠ ⊤) :
    ∑ M : Subgroup G, ghostCoeff M * (Nat.card (MulAction.fixedPoints H (G ⧸ M)) : ℚ) = 0 := by
  classical
  have hsplit :
      (∑ M : Subgroup G, ghostCoeff M * (Nat.card (MulAction.fixedPoints H (G ⧸ M)) : ℚ)) =
        (∑ M : Subgroup G,
          @ite _ (IsConjSubgroup M H) (Classical.propDecidable _)
            (ghostCoeff M * (Nat.card (MulAction.fixedPoints H (G ⧸ M)) : ℚ)) 0) +
        (∑ M : Subgroup G,
          @ite _ (Nat.card H < Nat.card M) (Classical.propDecidable _)
            (ghostCoeff M * (Nat.card (MulAction.fixedPoints H (G ⧸ M)) : ℚ)) 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hconj : IsConjSubgroup M H
    · have heq : Nat.card M = Nat.card H := card_eq_of_isConjSubgroup hconj
      have hnot : ¬ Nat.card H < Nat.card M := by omega
      simp [hconj, hnot]
    · by_cases hgt : Nat.card H < Nat.card M
      · simp [hconj, hgt]
      · have hzero : Nat.card (MulAction.fixedPoints H (G ⧸ M)) = 0 := by
          rcases lt_or_eq_of_le (le_of_not_gt hgt) with hlt | heq
          · exact card_fixedPoints_quotient_eq_zero_of_lt hlt
          · exact card_fixedPoints_quotient_eq_zero_of_not_isConj heq hconj
        simp [hconj, hgt, hzero]
  have hfirst :
      (∑ M : Subgroup G,
        @ite _ (IsConjSubgroup M H) (Classical.propDecidable _)
          (ghostCoeff M * (Nat.card (MulAction.fixedPoints H (G ⧸ M)) : ℚ)) 0) =
      ghostCoeff H * (ghostDenom H : ℚ) := by
    rw [ghostDenom, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    split_ifs with hconj
    · rw [ghostCoeff_eq_of_isConjSubgroup hconj]
    · simp
  have hdenom_ne : (ghostDenom H : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ghostDenom_pos H).ne'
  rw [hsplit, hfirst, ghostCoeff_ne_top hH, neg_div, neg_mul,
    div_mul_cancel₀ _ hdenom_ne, neg_add_cancel]

private lemma sum_ghostCoeff_mul_card_fixedPoints_top {G : Type*} [Group G] [Finite G]
    [Fintype (Subgroup G)] :
    ∑ M : Subgroup G,
      ghostCoeff M * (Nat.card (MulAction.fixedPoints (⊤ : Subgroup G) (G ⧸ M)) : ℚ) = 1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⊤ : Subgroup G))]
  have hrest :
      ∑ M ∈ Finset.univ.erase (⊤ : Subgroup G),
        ghostCoeff M *
          (Nat.card (MulAction.fixedPoints (⊤ : Subgroup G) (G ⧸ M)) : ℚ) = 0 := by
    refine Finset.sum_eq_zero fun M hM ↦ ?_
    have hne : M ≠ ⊤ := (Finset.mem_erase.mp hM).1
    have hle : Nat.card M ≤ Nat.card G :=
      Nat.card_le_card_of_injective (Subtype.val : M → G) Subtype.val_injective
    have hlt : Nat.card M < Nat.card (⊤ : Subgroup G) := by
      rw [Subgroup.card_top]
      refine lt_of_le_of_ne hle fun hcard ↦ hne ?_
      exact Subgroup.eq_top_of_card_eq M hcard
    rw [card_fixedPoints_quotient_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
  rw [hrest, add_zero, ghostCoeff_top, card_fixedPoints_top_quotient_top, Nat.cast_one, mul_one]

private structure GhostSpace (G : Type*) [Group G] (m : Subgroup G → ℕ) where
  subgroup : Subgroup G
  index : Fin (m subgroup)
  coset : G ⧸ subgroup

private instance instMulActionGhostSpace {G : Type*} [Group G] (m : Subgroup G → ℕ) :
    MulAction G (GhostSpace G m) where
  smul g x := ⟨x.subgroup, x.index, g • x.coset⟩
  one_smul x := by
    rcases x with ⟨K, i, q⟩
    change (⟨K, i, (1 : G) • q⟩ : GhostSpace G m) = ⟨K, i, q⟩
    rw [one_smul]
  mul_smul g₁ g₂ x := by
    rcases x with ⟨K, i, q⟩
    change (⟨K, i, (g₁ * g₂) • q⟩ : GhostSpace G m) = ⟨K, i, g₁ • g₂ • q⟩
    rw [mul_smul]

private lemma finite_ghostSpace {G : Type*} [Group G] [Finite G] (m : Subgroup G → ℕ) :
    Finite (GhostSpace G m) := by
  have _ : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have _ : ∀ K : Subgroup G, Finite (G ⧸ K) :=
    fun K ↦ Finite.of_surjective _ QuotientGroup.mk_surjective
  have _ : ∀ K : Subgroup G, Finite (Fin (m K) × (G ⧸ K)) := fun _ ↦ inferInstance
  exact Finite.of_equiv (Σ K : Subgroup G, Fin (m K) × (G ⧸ K))
    { toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2⟩
      invFun := fun x ↦ ⟨x.subgroup, x.index, x.coset⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

private def fixedPointsGhostSpaceEquiv {G : Type*} [Group G] (m : Subgroup G → ℕ)
    (H : Subgroup G) :
    MulAction.fixedPoints H (GhostSpace G m) ≃
      Σ K : Subgroup G, Fin (m K) × MulAction.fixedPoints H (G ⧸ K) where
  toFun x := ⟨x.1.subgroup, x.1.index, ⟨x.1.coset, fun h ↦ by
    rcases x with ⟨⟨K, i, q⟩, hx⟩
    have hmk := hx h
    rw [Subgroup.mk_smul] at hmk
    exact eq_of_heq (GhostSpace.mk.inj hmk).2.2⟩⟩
  invFun y := ⟨⟨y.1, y.2.1, y.2.2.1⟩, fun h ↦ by
    rw [Subgroup.mk_smul]
    exact congrArg (fun q ↦ (⟨y.1, y.2.1, q⟩ : GhostSpace G m)) (y.2.2.2 h)⟩
  left_inv x := Subtype.ext (by cases x.1; rfl)
  right_inv y := by rcases y with ⟨K, i, ⟨q, hq⟩⟩; rfl

private lemma card_fixedPoints_ghostSpace {G : Type*} [Group G] [Finite G] [Fintype (Subgroup G)]
    (m : Subgroup G → ℕ) (H : Subgroup G) :
    Nat.card (MulAction.fixedPoints H (GhostSpace G m)) =
      ∑ K : Subgroup G, m K * Nat.card (MulAction.fixedPoints H (G ⧸ K)) := by
  have _ : ∀ K : Subgroup G, Finite (G ⧸ K) :=
    fun K ↦ Finite.of_surjective _ QuotientGroup.mk_surjective
  have _ : ∀ K : Subgroup G, Finite (Fin (m K) × MulAction.fixedPoints H (G ⧸ K)) :=
    fun _ ↦ inferInstance
  rw [Nat.card_congr (fixedPointsGhostSpaceEquiv m H), Nat.card_sigma]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [Nat.card_prod, Nat.card_fin]

private structure FinActionSet {G : Type*} [Group G] {n : ℕ}
    (act : G →* Equiv.Perm (Fin n)) : Type 0 where
  val : Fin n

private instance instMulActionFinActionSet {G : Type*} [Group G] {n : ℕ}
    (act : G →* Equiv.Perm (Fin n)) : MulAction G (FinActionSet act) where
  smul g x := ⟨act g x.val⟩
  one_smul x := by
    change FinActionSet.mk (act 1 x.val) = x
    rw [map_one, Equiv.Perm.one_apply]
  mul_smul g₁ g₂ x := by
    change FinActionSet.mk (act (g₁ * g₂) x.val) = FinActionSet.mk (act g₁ (act g₂ x.val))
    rw [map_mul, Equiv.Perm.mul_apply]

private theorem actionTransferToFin {G Z : Type*} [Group G] [Finite Z] [MulAction G Z] :
    ∃ (n : ℕ) (act : G →* Equiv.Perm (Fin n)) (e : Z ≃ FinActionSet act),
      ∀ (g : G) (z : Z), e (g • z) = g • e z := by
  let _ := Fintype.ofFinite Z
  let eZ : Z ≃ Fin (Fintype.card Z) := Fintype.equivFin Z
  let act : G →* Equiv.Perm (Fin (Fintype.card Z)) :=
    { toFun := fun g ↦ (eZ.symm.trans (MulAction.toPerm g)).trans eZ
      map_one' := by
        ext i
        simp [MulAction.toPerm_apply]
      map_mul' := fun g₁ g₂ ↦ by
        ext i
        simp [MulAction.toPerm_apply, mul_smul] }
  refine ⟨Fintype.card Z, act,
    { toFun := fun z ↦ ⟨eZ z⟩
      invFun := fun x ↦ eZ.symm x.val
      left_inv := fun z ↦ eZ.symm_apply_apply z
      right_inv := fun ⟨i⟩ ↦ congrArg FinActionSet.mk (eZ.apply_symm_apply i) },
    fun g z ↦ ?_⟩
  apply congrArg FinActionSet.mk
  change eZ (g • z) = eZ (g • eZ.symm (eZ z))
  rw [eZ.symm_apply_apply]

/-- **Ghost-projector `G`-sets**: for every finite group `G`, there exist finite `G`-sets
`A₀, B₀ : Type 0` whose `H`-fixed-point cardinalities agree for all proper subgroups `H < ⊤`,
while differing at `⊤`. -/
theorem exists_finite_gSet_pair_fixedPoints_eq_lt_top (G : Type*) [Group G] [Finite G] :
    ∃ (A₀ B₀ : Type 0) (_ : Finite A₀) (_ : Finite B₀)
      (_ : MulAction G A₀) (_ : MulAction G B₀),
      (∀ H : Subgroup G, H < ⊤ →
        Nat.card (MulAction.fixedPoints H A₀) = Nat.card (MulAction.fixedPoints H B₀)) ∧
      Nat.card (MulAction.fixedPoints (⊤ : Subgroup G) A₀) ≠
        Nat.card (MulAction.fixedPoints (⊤ : Subgroup G) B₀) := by
  let _ : Fintype (Subgroup G) := fintypeSubgroup G
  let D : ℕ := ∏ K : Subgroup G, (ghostCoeff K).den
  have hD_pos : 0 < D := Finset.prod_pos fun K _ ↦ Rat.pos (ghostCoeff K)
  let d : Subgroup G → ℤ := fun K ↦ ((D / (ghostCoeff K).den : ℕ) : ℤ) * (ghostCoeff K).num
  let a : Subgroup G → ℕ := fun K ↦ (d K).toNat
  let b : Subgroup G → ℕ := fun K ↦ (-d K).toNat
  have hd_cast : ∀ K : Subgroup G, (d K : ℚ) = (D : ℚ) * ghostCoeff K := by
    intro K
    have hdvd : (ghostCoeff K).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ K)
    have hmul : D / (ghostCoeff K).den * (ghostCoeff K).den = D := Nat.div_mul_cancel hdvd
    calc
      (d K : ℚ) = ((D / (ghostCoeff K).den : ℕ) : ℚ) * ((ghostCoeff K).num : ℚ) := by
        dsimp [d]
        rw [Int.cast_mul]
        rfl
      _ = ((D / (ghostCoeff K).den : ℕ) : ℚ) * (((ghostCoeff K).den : ℚ) * ghostCoeff K) := by
        rw [Rat.den_mul_eq_num]
      _ = (((D / (ghostCoeff K).den * (ghostCoeff K).den : ℕ) : ℚ)) * ghostCoeff K := by
        rw [Nat.cast_mul, mul_assoc]
      _ = (D : ℚ) * ghostCoeff K := by rw [hmul]
  have hab_diff : ∀ K : Subgroup G, (a K : ℤ) - (b K : ℤ) = d K := fun K ↦ by
    simp only [a, b]
    omega
  let _ : Finite (GhostSpace G a) := finite_ghostSpace a
  let _ : Finite (GhostSpace G b) := finite_ghostSpace b
  obtain ⟨nA, actA, eA, heA⟩ := actionTransferToFin (G := G) (Z := GhostSpace G a)
  obtain ⟨nB, actB, eB, heB⟩ := actionTransferToFin (G := G) (Z := GhostSpace G b)
  let _ : Finite (FinActionSet actA) := Finite.of_equiv _ eA
  let _ : Finite (FinActionSet actB) := Finite.of_equiv _ eB
  have hdiff_q : ∀ H : Subgroup G,
      (Nat.card (MulAction.fixedPoints H (FinActionSet actA)) : ℚ) -
        (Nat.card (MulAction.fixedPoints H (FinActionSet actB)) : ℚ) =
      (D : ℚ) * ∑ K : Subgroup G,
        ghostCoeff K * (Nat.card (MulAction.fixedPoints H (G ⧸ K)) : ℚ) := by
    intro H
    rw [← card_fixedPoints_congr H eA heA, ← card_fixedPoints_congr H eB heB,
      card_fixedPoints_ghostSpace, card_fixedPoints_ghostSpace]
    simp only [Nat.cast_sum, Nat.cast_mul, ← Finset.sum_sub_distrib, ← sub_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hab_q : (a K : ℚ) - (b K : ℚ) = (d K : ℚ) := by exact_mod_cast hab_diff K
    rw [hab_q, hd_cast K, mul_assoc]
  refine ⟨FinActionSet actA, FinActionSet actB, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, ?_⟩
  · intro H hH
    have h0 := hdiff_q H
    rw [sum_ghostCoeff_mul_card_fixedPoints_ne_top (ne_of_lt hH), mul_zero] at h0
    exact Nat.cast_injective (R := ℚ) (sub_eq_zero.mp h0)
  · intro htop
    have hD := hdiff_q ⊤
    rw [sum_ghostCoeff_mul_card_fixedPoints_top, mul_one, htop, sub_self] at hD
    exact (Nat.cast_ne_zero.mpr hD_pos.ne') hD.symm

end GhostProjector

/-! ### Feldman–Propp characterization of finitely cancelling subgroups -/

section FeldmanProppJustification

private lemma fixedPoints_prod_eq {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (H : Subgroup G) :
    MulAction.fixedPoints H (X × Y) =
      MulAction.fixedPoints H X ×ˢ MulAction.fixedPoints H Y := by
  ext ⟨x, y⟩
  simp only [MulAction.mem_fixedPoints, Set.mem_prod]
  exact ⟨fun h ↦ ⟨fun k ↦ congrArg Prod.fst (h k), fun k ↦ congrArg Prod.snd (h k)⟩,
    fun ⟨hx, hy⟩ k ↦ by
      have hp : (x, y) ∈ MulAction.fixedBy X (k : G) ×ˢ MulAction.fixedBy Y (k : G) :=
        ⟨hx k, hy k⟩
      rwa [← TauCeti.fixedBy_prod] at hp⟩

private lemma card_fixedPoints_prod {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (H : Subgroup G) :
    Nat.card (MulAction.fixedPoints H (X × Y)) =
      Nat.card (MulAction.fixedPoints H X) * Nat.card (MulAction.fixedPoints H Y) := by
  rw [fixedPoints_prod_eq, Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod]

private lemma fixedPoints_top_eq_fixedPoints {G C : Type*} [Group G] [MulAction G C] :
    MulAction.fixedPoints (⊤ : Subgroup G) C = MulAction.fixedPoints G C := by
  ext c
  simp only [MulAction.mem_fixedPoints]
  exact ⟨fun h g ↦ h ⟨g, Subgroup.mem_top g⟩, fun h ⟨g, _⟩ ↦ h g⟩

/-- If a subgroup `Γ ≤ Equiv.Perm C` (for finite `C`) has no global fixed point in `C`,
then `Γ` is not finitely cancelling. -/
theorem not_isFinitelyCancelling_of_fixedPoints_eq_empty.{u, v} {C : Type*} [Finite C]
    {Γ : Subgroup (Equiv.Perm C)} (h : MulAction.fixedPoints Γ C = ∅) :
    ¬ IsFinitelyCancelling.{u, v} Γ := by
  have _ : Finite (Equiv.Perm C) :=
    Finite.of_injective (fun σ : Equiv.Perm C ↦ (σ : C → C)) DFunLike.coe_injective
  have _ : Finite Γ := Subtype.finite
  obtain ⟨A₀, B₀, _, _, _, _, hlt, htop⟩ :=
    exists_finite_gSet_pair_fixedPoints_eq_lt_top Γ
  have hprod_card : ∀ H : Subgroup Γ,
      Nat.card (MulAction.fixedPoints H (A₀ × C)) =
        Nat.card (MulAction.fixedPoints H (B₀ × C)) := by
    intro H
    rw [card_fixedPoints_prod, card_fixedPoints_prod]
    by_cases hH : H = ⊤
    · subst hH
      have hC_empty : IsEmpty (MulAction.fixedPoints (⊤ : Subgroup Γ) C) := by
        rw [fixedPoints_top_eq_fixedPoints, h]
        exact ⟨fun x ↦ x.2⟩
      have hcard0 : Nat.card (MulAction.fixedPoints (⊤ : Subgroup Γ) C) = 0 :=
        Nat.card_eq_zero.mpr (Or.inl hC_empty)
      rw [hcard0, mul_zero, mul_zero]
    · rw [hlt H (lt_top_iff_ne_top.mpr hH)]
  obtain ⟨f, hf⟩ := nonempty_mulActionEquiv_of_card_fixedBy_eq hprod_card
  intro hcancel
  have hcancel0 : IsFinitelyCancelling.{0, 0} Γ := isFinitelyCancelling_ulift.{u, v, 0, 0} hcancel
  rw [isFinitelyCancelling_iff] at hcancel0
  obtain ⟨q, hq⟩ := hcancel0 f
  rw [isEquivariantQuotient_iff] at hq
  have hq_equiv : ∀ (g : Γ) (a : A₀), q (g • a) = g • q a := by
    intro g a
    let α : Equiv.Perm A₀ := MulAction.toPerm g
    let β : Equiv.Perm B₀ := MulAction.toPerm g
    let γ : Equiv.Perm C := g.1
    have hact : ∀ a' c', f (α.symm a', γ.symm c') = g⁻¹ • f (a', c') := fun a' c' ↦ by
      have hpair : (α.symm a', γ.symm c') = g⁻¹ • (a', c') :=
        Prod.ext (MulAction.toPerm_symm_apply g a') rfl
      rw [hpair, hf]
    have hsym : equivAction α β γ f = f := by
      ext ⟨a', c'⟩ <;> simp only [equivAction_apply, hact] <;> exact smul_inv_smul g _
    have hquot := hq α β γ g.2 hsym
    have hval := congrArg (fun e : A₀ ≃ B₀ ↦ e (g • a)) hquot
    simpa [quotientAction_apply, α, β, MulAction.toPerm_apply, MulAction.toPerm_symm_apply,
      inv_smul_smul] using hval.symm
  exact htop (card_fixedPoints_congr (⊤ : Subgroup Γ) q hq_equiv)

/-- **Feldman–Propp theorem**: a subgroup `Γ ≤ Equiv.Perm C` acting on a finite set `C` is
finitely cancelling if and only if `Γ` has a global fixed point in `C`. -/
theorem isFinitelyCancelling_iff_nonempty_fixedPoints.{u, v} {C : Type*}
    [Finite C] (Γ : Subgroup (Equiv.Perm C)) :
    IsFinitelyCancelling.{u, v} Γ ↔ (MulAction.fixedPoints Γ C).Nonempty := by
  constructor
  · intro hcancel
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact not_isFinitelyCancelling_of_fixedPoints_eq_empty hne hcancel
  · exact isFinitelyCancelling_of_fixedPoints_nonempty

end FeldmanProppJustification

end Papers.arxiv_1704_04089
