module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajeet Bajpai, Peter G. Doyle,
   "Equivariant division", arXiv:1704.04089v1, https://arxiv.org/abs/1704.04089. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1704_04089.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fully Cancelling Subgroups and Full Division Methods

This module formalizes Section 4 of Bajpai and Doyle, *Equivariant division*
(`arXiv:1704.04089v1`), proving that a subgroup `Γ ≤ Equiv.Perm C` (for nonempty finite `C`) is
fully cancelling if and only if `Γ = ⊥`, constructing a canonical full `DivisionMethod.{u} C`
from the trivial-subgroup equivariance theorem, formalizing the explicit Section 4
counterexamples, and establishing the general prime-order cycle-shift counterexample under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1704_04089.isFullyCancelling_bot`: the trivial subgroup `⊥` is fully
  cancelling.
- `Papers.arxiv_1704_04089.canonicalDivisionMethod`: a canonical `DivisionMethod.{u} C`
  constructed via quotienting division problems by `(α, β)`-equivalence.
- `Papers.arxiv_1704_04089.swapTwoExample`, `Papers.arxiv_1704_04089.cycleThreeExample`,
  `Papers.arxiv_1704_04089.doubleSwapFourExample`: finite non-parallel counterexamples.
- `Papers.arxiv_1704_04089.swapFixedExample`,
  `Papers.arxiv_1704_04089.cycleThreeFixedExample`,
  `Papers.arxiv_1704_04089.cycleThreeTwoFixedExample`,
  `Papers.arxiv_1704_04089.doubleSwapFixedExample`: infinite counterexamples with fixed
  points.
- `Papers.arxiv_1704_04089.isFullyCancelling_eq_bot`,
  `Papers.arxiv_1704_04089.isFullyCancelling_iff_eq_bot`: a subgroup `Γ ≤ Equiv.Perm C` is
  fully cancelling if and only if `Γ = ⊥`.

## Source correspondence

- Section 4, Theorem 5 (`equi.tex:425-563`):
  `isFullyCancelling_bot`, `canonicalDivisionMethod`, explicit counterexamples
  (`equi.tex:445-555`), `isFullyCancelling_eq_bot`, and `isFullyCancelling_iff_eq_bot`.
-/

public section

namespace Papers.arxiv_1704_04089

/-! ### Trivial subgroup is fully cancelling and canonical division method -/

section Forward

private def symmGroup {A B C : Type*} (f : A × C ≃ B × C) :
    Subgroup (Equiv.Perm A × Equiv.Perm B) where
  carrier := { p | equivAction p.1 p.2 (Equiv.refl C) f = f }
  one_mem' := equivAction_refl f
  mul_mem' {p q} hp hq := by
    change equivAction (p.1 * q.1) (p.2 * q.2) (Equiv.refl C) f = f
    have h1 : (1 : Equiv.Perm C) = Equiv.refl C := rfl
    calc
      equivAction (p.1 * q.1) (p.2 * q.2) (Equiv.refl C) f
          = equivAction (p.1 * q.1) (p.2 * q.2) ((1 : Equiv.Perm C) * 1) f := by
            rw [mul_one, h1]
      _ = equivAction p.1 p.2 (1 : Equiv.Perm C) (equivAction q.1 q.2 (1 : Equiv.Perm C) f) :=
            (equivAction_mul q.1 p.1 q.2 p.2 1 1 f).symm
      _ = f := by
            have hq' : equivAction q.1 q.2 (1 : Equiv.Perm C) f = f := hq
            have hp' : equivAction p.1 p.2 (1 : Equiv.Perm C) f = f := hp
            rw [hq', hp']
  inv_mem' {p} hp := by
    change equivAction p.1⁻¹ p.2⁻¹ (Equiv.refl C) f = f
    have hinv : equivAction p.1.symm p.2.symm (Equiv.refl C).symm
        (equivAction p.1 p.2 (Equiv.refl C) f) = f :=
      equivAction_symm_cancel p.1 p.2 (Equiv.refl C) f
    rwa [hp] at hinv

private def conjRel (G : Type*) [Group G] (H₁ H₂ : Subgroup G) : Prop :=
  ∃ g : G, H₂ = H₁.map (MulAut.conj g).toMonoidHom

private def conjSetoid (G : Type*) [Group G] : Setoid (Subgroup G) where
  r := conjRel G
  iseqv :=
    { refl := fun H ↦ ⟨1, by ext x; simp⟩
      symm := fun {H₁ H₂} ⟨g, hg⟩ ↦ ⟨g⁻¹, by
        subst hg
        ext x
        simp only [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, inv_inv, mul_assoc,
          inv_mul_cancel, mul_one, inv_mul_cancel_left]⟩
      trans := fun {H₁ H₂ H₃} ⟨g₁, h₁₂⟩ ⟨g₂, h₂₃⟩ ↦ ⟨g₂ * g₁, by
        subst h₁₂ h₂₃
        ext x
        simp only [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mul_inv_rev, mul_assoc]⟩ }

private noncomputable def orbitConjClass (G : Type*) [Group G] {Z : Type*} [MulAction G Z]
    (ω : MulAction.orbitRel.Quotient G Z) : Quotient (conjSetoid G) :=
  Quotient.mk (conjSetoid G) (MulAction.stabilizer G ω.out)

private theorem orbitConjClass_mk (G : Type*) [Group G] {Z : Type*} [MulAction G Z] (z : Z) :
    orbitConjClass G (Quotient.mk'' z : MulAction.orbitRel.Quotient G Z) =
      Quotient.mk (conjSetoid G) (MulAction.stabilizer G z) := by
  have hrel : MulAction.orbitRel G Z
      ((Quotient.mk'' z : MulAction.orbitRel.Quotient G Z).out) z := by
    rw [← Quotient.eq'']
    exact Quotient.out_eq' _
  obtain ⟨g, hg⟩ := hrel
  apply Eq.symm
  apply Quotient.sound
  refine ⟨g, ?_⟩
  rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj]

private theorem equiv_symm_equivariant {G : Type*} [Group G] {X Y C : Type*}
    [MulAction G X] [MulAction G Y] (F : X × C ≃ Y × C)
    (hF : ∀ (g : G) (x : X) (c : C), F (g • x, c) = (g • (F (x, c)).1, (F (x, c)).2)) :
    ∀ (g : G) (y : Y) (c : C),
      F.symm (g • y, c) = (g • (F.symm (y, c)).1, (F.symm (y, c)).2) := by
  intro g y c
  apply F.injective
  rw [F.apply_symm_apply, hF, Prod.mk.eta, F.apply_symm_apply]

private def orbitProdEquiv {G : Type*} [Group G] {X Y C : Type*}
    [MulAction G X] [MulAction G Y] (F : X × C ≃ Y × C)
    (hF : ∀ (g : G) (x : X) (c : C), F (g • x, c) = (g • (F (x, c)).1, (F (x, c)).2)) :
    MulAction.orbitRel.Quotient G X × C ≃ MulAction.orbitRel.Quotient G Y × C where
  toFun p :=
    (Quotient.liftOn' p.1 (fun x ↦ (⟦(F (x, p.2)).1⟧ : MulAction.orbitRel.Quotient G Y))
      (fun _ x₂ ⟨g, hx⟩ ↦ by subst hx; rw [hF g x₂ p.2]
                             exact MulAction.orbitRel.Quotient.quotient_smul_eq),
      Quotient.liftOn' p.1 (fun x ↦ (F (x, p.2)).2)
        (fun _ x₂ ⟨g, hx⟩ ↦ by subst hx; rw [hF g x₂ p.2]))
  invFun q :=
    (Quotient.liftOn' q.1 (fun y ↦ (⟦(F.symm (y, q.2)).1⟧ : MulAction.orbitRel.Quotient G X))
      (fun _ y₂ ⟨g, hy⟩ ↦ by subst hy; rw [equiv_symm_equivariant F hF g y₂ q.2]
                             exact MulAction.orbitRel.Quotient.quotient_smul_eq),
      Quotient.liftOn' q.1 (fun y ↦ (F.symm (y, q.2)).2)
        (fun _ y₂ ⟨g, hy⟩ ↦ by subst hy; rw [equiv_symm_equivariant F hF g y₂ q.2]))
  left_inv p := by
    rcases p with ⟨ω, c⟩
    induction ω using Quotient.inductionOn' with | _ x =>
    simp only [Quotient.liftOn'_mk'']
    change (⟦(F.symm (F (x, c))).1⟧, (F.symm (F (x, c))).2) = (⟦x⟧, c)
    rw [F.symm_apply_apply]
  right_inv q := by
    rcases q with ⟨η, c⟩
    induction η using Quotient.inductionOn' with | _ y =>
    simp only [Quotient.liftOn'_mk'']
    change (⟦(F (F.symm (y, c))).1⟧, (F (F.symm (y, c))).2) = (⟦y⟧, c)
    rw [F.apply_symm_apply]

private theorem stabilizer_fst_eq {G : Type*} [Group G] {X Y C : Type*}
    [MulAction G X] [MulAction G Y] (F : X × C ≃ Y × C)
    (hF : ∀ (g : G) (x : X) (c : C), F (g • x, c) = (g • (F (x, c)).1, (F (x, c)).2))
    (x : X) (c : C) :
    MulAction.stabilizer G (F (x, c)).1 = MulAction.stabilizer G x := by
  ext g
  simp only [MulAction.mem_stabilizer_iff]
  constructor
  · intro hg
    have hprod : F (g • x, c) = F (x, c) := by rw [hF, hg, Prod.mk.eta]
    exact congrArg Prod.fst (F.injective hprod)
  · intro hg
    have hprod : (g • (F (x, c)).1, (F (x, c)).2) = F (x, c) := by rw [← hF, hg]
    exact congrArg Prod.fst hprod

private theorem orbitConjClass_orbitProdEquiv {G : Type*} [Group G] {X Y C : Type*}
    [MulAction G X] [MulAction G Y] (F : X × C ≃ Y × C)
    (hF : ∀ (g : G) (x : X) (c : C), F (g • x, c) = (g • (F (x, c)).1, (F (x, c)).2))
    (ω : MulAction.orbitRel.Quotient G X) (c : C) :
    orbitConjClass G (orbitProdEquiv F hF (ω, c)).1 = orbitConjClass G ω := by
  induction ω using Quotient.inductionOn' with | _ x =>
  change orbitConjClass G (Quotient.mk'' (F (x, c)).1) = orbitConjClass G (Quotient.mk'' x)
  rw [orbitConjClass_mk, orbitConjClass_mk, stabilizer_fst_eq F hF x c]

private theorem orbitConjClass_orbitProdEquiv_symm {G : Type*} [Group G] {X Y C : Type*}
    [MulAction G X] [MulAction G Y] (F : X × C ≃ Y × C)
    (hF : ∀ (g : G) (x : X) (c : C), F (g • x, c) = (g • (F (x, c)).1, (F (x, c)).2))
    (η : MulAction.orbitRel.Quotient G Y) (c : C) :
    orbitConjClass G ((orbitProdEquiv F hF).symm (η, c)).1 = orbitConjClass G η := by
  have h := orbitConjClass_orbitProdEquiv F hF ((orbitProdEquiv F hF).symm (η, c)).1
    ((orbitProdEquiv F hF).symm (η, c)).2
  rw [Prod.mk.eta, Equiv.apply_symm_apply] at h
  exact h.symm

private theorem cardinal_mul_right_cancel_nat.{u} {a b : Cardinal.{u}} {n : ℕ} (hn : 0 < n)
    (h : a * (n : Cardinal.{u}) = b * (n : Cardinal.{u})) : a = b := by
  have hn0 : (n : Cardinal.{u}) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnf : (n : Cardinal.{u}) < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
  rcases lt_or_ge a Cardinal.aleph0 with ha | ha <;>
    rcases lt_or_ge b Cardinal.aleph0 with hb | hb
  · have hnat : a.toNat * n = b.toNat * n := by
      simpa [Cardinal.toNat_mul, Cardinal.toNat_natCast] using congrArg Cardinal.toNat h
    exact (Cardinal.toNat_inj_of_lt_aleph0 ha hb).mp (Nat.mul_right_cancel hn hnat)
  · have hbc : b * (n : Cardinal.{u}) = b := Cardinal.mul_eq_left hb (hnf.le.trans hb) hn0
    have ha' : a * (n : Cardinal.{u}) < Cardinal.aleph0 := Cardinal.mul_lt_aleph0 ha hnf
    rw [h, hbc] at ha'
    exact absurd hb ha'.not_ge
  · have hac : a * (n : Cardinal.{u}) = a := Cardinal.mul_eq_left ha (hnf.le.trans ha) hn0
    have hb' : b * (n : Cardinal.{u}) < Cardinal.aleph0 := Cardinal.mul_lt_aleph0 hb hnf
    rw [← h, hac] at hb'
    exact absurd ha hb'.not_ge
  · have hac : a * (n : Cardinal.{u}) = a := Cardinal.mul_eq_left ha (hnf.le.trans ha) hn0
    have hbc : b * (n : Cardinal.{u}) = b := Cardinal.mul_eq_left hb (hnf.le.trans hb) hn0
    rw [← hac, h, hbc]

private theorem exists_orbit_equiv_preserving_conjClass.{u, v, w, t}
    {G : Type w} [Group G] {X : Type u} {Y : Type v} {C : Type t}
    [MulAction G X] [MulAction G Y] [Finite C] [Nonempty C] (F : X × C ≃ Y × C)
    (hF : ∀ (g : G) (x : X) (c : C), F (g • x, c) = (g • (F (x, c)).1, (F (x, c)).2)) :
    ∃ φ : MulAction.orbitRel.Quotient G X ≃ MulAction.orbitRel.Quotient G Y,
      ∀ ω, orbitConjClass G (φ ω) = orbitConjClass G ω := by
  classical
  let eC : C ≃ Fin (Nat.card C) := Nat.equivFinOfCardPos Nat.card_pos.ne'
  have hfib : ∀ K : Quotient (conjSetoid G),
      Nonempty ({ω : MulAction.orbitRel.Quotient G X // orbitConjClass G ω = K} ≃
        {η : MulAction.orbitRel.Quotient G Y // orbitConjClass G η = K}) := by
    intro K
    let eK : {ω : MulAction.orbitRel.Quotient G X // orbitConjClass G ω = K} × C ≃
        {η : MulAction.orbitRel.Quotient G Y // orbitConjClass G η = K} × C :=
      { toFun := fun ⟨⟨ω, hω⟩, c⟩ ↦
          (⟨(orbitProdEquiv F hF (ω, c)).1,
            (orbitConjClass_orbitProdEquiv F hF ω c).trans hω⟩,
           (orbitProdEquiv F hF (ω, c)).2)
        invFun := fun ⟨⟨η, hη⟩, c⟩ ↦
          (⟨((orbitProdEquiv F hF).symm (η, c)).1,
            (orbitConjClass_orbitProdEquiv_symm F hF η c).trans hη⟩,
           ((orbitProdEquiv F hF).symm (η, c)).2)
        left_inv := fun ⟨⟨ω, _⟩, c⟩ ↦ by
          have h := (orbitProdEquiv F hF).symm_apply_apply (ω, c)
          apply Prod.ext
          · exact Subtype.ext (congrArg Prod.fst h)
          · dsimp only; exact congrArg Prod.snd h
        right_inv := fun ⟨⟨η, _⟩, c⟩ ↦ by
          have h := (orbitProdEquiv F hF).apply_symm_apply (η, c)
          apply Prod.ext
          · exact Subtype.ext (congrArg Prod.fst h)
          · dsimp only; exact congrArg Prod.snd h }
    let eFin :
        (ULift.{v} {ω : MulAction.orbitRel.Quotient G X // orbitConjClass G ω = K} ×
          ULift.{max u v} (Fin (Nat.card C))) ≃
        (ULift.{u} {η : MulAction.orbitRel.Quotient G Y // orbitConjClass G η = K} ×
          ULift.{max u v} (Fin (Nat.card C))) :=
      (Equiv.prodCongr Equiv.ulift.{v} (Equiv.ulift.{max u v}.trans eC.symm)).trans <|
        eK.trans (Equiv.prodCongr Equiv.ulift.{u}.symm (eC.trans Equiv.ulift.{max u v}.symm))
    have hcard :
        Cardinal.lift.{v, u} (Cardinal.mk {ω : MulAction.orbitRel.Quotient G X //
            orbitConjClass G ω = K}) * (Nat.card C : Cardinal.{max u v}) =
        Cardinal.lift.{u, v} (Cardinal.mk {η : MulAction.orbitRel.Quotient G Y //
            orbitConjClass G η = K}) * (Nat.card C : Cardinal.{max u v}) := by
      simpa [Cardinal.mk_prod, Cardinal.mk_uLift, Cardinal.mk_fin,
        Cardinal.lift_natCast] using Cardinal.mk_congr eFin
    exact Cardinal.lift_mk_eq'.mp (cardinal_mul_right_cancel_nat Nat.card_pos hcard)
  let ψ : ∀ K, {ω : MulAction.orbitRel.Quotient G X // orbitConjClass G ω = K} ≃
      {η : MulAction.orbitRel.Quotient G Y // orbitConjClass G η = K} :=
    fun K ↦ Classical.choice (hfib K)
  let φ : MulAction.orbitRel.Quotient G X ≃ MulAction.orbitRel.Quotient G Y :=
    (Equiv.sigmaFiberEquiv (orbitConjClass G)).symm.trans <|
      (Equiv.sigmaCongrRight ψ).trans (Equiv.sigmaFiberEquiv (orbitConjClass G))
  refine ⟨φ, fun ω ↦ ?_⟩
  have h1 := ((Equiv.sigmaFiberEquiv (orbitConjClass G)).symm ω).2.2
  simp only [φ, Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
  exact ((ψ (orbitConjClass G ω) ⟨ω, rfl⟩).2).trans h1

private theorem exists_equivariant_orbit_equiv {G : Type*} [Group G] {X Y : Type*}
    [MulAction G X] [MulAction G Y]
    (ω : MulAction.orbitRel.Quotient G X) (η : MulAction.orbitRel.Quotient G Y)
    (hconj : orbitConjClass G η = orbitConjClass G ω) :
    ∃ e : ω.orbit ≃ η.orbit, ∀ (g : G) (x : ω.orbit), e (g • x) = g • e x := by
  classical
  have hrel : conjRel G (MulAction.stabilizer G ω.out) (MulAction.stabilizer G η.out) :=
    Quotient.exact hconj.symm
  obtain ⟨g₀, hg₀⟩ := hrel
  let y₁ : Y := g₀⁻¹ • η.out
  have hstab : MulAction.stabilizer G ω.out = MulAction.stabilizer G y₁ := by
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, hg₀]
    ext k
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv]
    simp [mul_assoc]
  have hη : η.orbit = MulAction.orbit G y₁ := by
    rw [MulAction.orbitRel.Quotient.orbit_eq_orbit_out η Quotient.out_eq',
      MulAction.orbit_eq_iff, MulAction.mem_orbit_symm]
    exact MulAction.mem_orbit η.out g₀⁻¹
  let e1 : ω.orbit ≃ G ⧸ MulAction.stabilizer G ω.out :=
    (Set.equivOfEq (MulAction.orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq')).trans
      (MulAction.orbitEquivQuotientStabilizer G ω.out)
  let e2 : G ⧸ MulAction.stabilizer G ω.out ≃ G ⧸ MulAction.stabilizer G y₁ :=
    Subgroup.quotientEquivOfEq hstab
  let e3 : G ⧸ MulAction.stabilizer G y₁ ≃ η.orbit :=
    (MulAction.orbitEquivQuotientStabilizer G y₁).symm.trans (Set.equivOfEq hη.symm)
  let e : ω.orbit ≃ η.orbit := (e1.trans e2).trans e3
  refine ⟨e, fun g x ↦ ?_⟩
  have he1 : ∀ (k : G) (u : ω.orbit), e1 (k • u) = k • e1 u := by
    intro k u
    apply (MulAction.orbitEquivQuotientStabilizer G ω.out).symm.injective
    have hl : ((MulAction.orbitEquivQuotientStabilizer G ω.out).symm (e1 (k • u)) : X) =
        k • (u : X) := by
      have h := (MulAction.orbitEquivQuotientStabilizer G ω.out).symm_apply_apply
        ((Set.equivOfEq (MulAction.orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq'))
          (k • u))
      exact congrArg Subtype.val h
    have hr : ((MulAction.orbitEquivQuotientStabilizer G ω.out).symm (k • e1 u) : X) =
        k • (u : X) := by
      change MulAction.ofQuotientStabilizer G ω.out (k • e1 u) = k • (u : X)
      rw [MulAction.ofQuotientStabilizer_smul]
      have hu := (MulAction.orbitEquivQuotientStabilizer G ω.out).symm_apply_apply
        ((Set.equivOfEq (MulAction.orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq')) u)
      have hval : MulAction.ofQuotientStabilizer G ω.out (e1 u) = (u : X) :=
        congrArg Subtype.val hu
      rw [hval]
    exact Subtype.ext (hl.trans hr.symm)
  have he2 : ∀ (k : G) (q : G ⧸ MulAction.stabilizer G ω.out), e2 (k • q) = k • e2 q := by
    intro k q; induction q using Quotient.inductionOn'; rfl
  have he3 : ∀ (k : G) (q : G ⧸ MulAction.stabilizer G y₁), e3 (k • q) = k • e3 q := by
    intro k q
    apply Subtype.ext
    change MulAction.ofQuotientStabilizer G y₁ (k • q) = k • (e3 q : Y)
    rw [MulAction.ofQuotientStabilizer_smul]; rfl
  simp only [e, Equiv.trans_apply, he1, he2, he3]

private theorem exists_equivariant_equiv_of_prod_equiv.{u, v, w, t}
    {G : Type w} [Group G] {X : Type u} {Y : Type v} {C : Type t}
    [MulAction G X] [MulAction G Y] [Finite C] [Nonempty C] (F : X × C ≃ Y × C)
    (hF : ∀ (g : G) (x : X) (c : C), F (g • x, c) = (g • (F (x, c)).1, (F (x, c)).2)) :
    ∃ h : X ≃ Y, ∀ (g : G) (x : X), h (g • x) = g • h x := by
  obtain ⟨φ, hφ⟩ := exists_orbit_equiv_preserving_conjClass.{u, v, w, t} F hF
  choose e he using fun ω ↦ exists_equivariant_orbit_equiv ω (φ ω) (hφ ω)
  let h : X ≃ Y :=
    (MulAction.selfEquivSigmaOrbits' G X).trans
      ((Equiv.sigmaCongr φ e).trans (MulAction.selfEquivSigmaOrbits' G Y).symm)
  refine ⟨h, fun g x ↦ ?_⟩
  let ω : MulAction.orbitRel.Quotient G X := Quotient.mk'' x
  let u : ω.orbit := ⟨x, MulAction.orbitRel.Quotient.mem_orbit.mpr rfl⟩
  have h1 : MulAction.selfEquivSigmaOrbits' G X x = ⟨ω, u⟩ := rfl
  have h2 : MulAction.selfEquivSigmaOrbits' G X (g • x) = ⟨ω, g • u⟩ := by
    apply (MulAction.selfEquivSigmaOrbits' G X).symm.injective
    rw [Equiv.symm_apply_apply]
    rfl
  simp only [h, Equiv.trans_apply, h1, h2, Equiv.sigmaCongr, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaCongrLeft_apply]
  rw [he ω g u]
  rfl

/-- The trivial subgroup `⊥ ≤ Equiv.Perm C` is fully cancelling for every nonempty finite `C`. -/
theorem isFullyCancelling_bot.{u, v} {C : Type*} [Finite C] [Nonempty C] :
    IsFullyCancelling.{u, v} (⊥ : Subgroup (Equiv.Perm C)) := by
  rw [isFullyCancelling_iff]
  intro A B f
  let instA : MulAction (symmGroup f) A :=
    { smul := fun p a ↦ p.1.1 a, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let instB : MulAction (symmGroup f) B :=
    { smul := fun p b ↦ p.1.2 b, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let _ := instA
  let _ := instB
  have hf : ∀ (p : symmGroup f) (a : A) (c : C),
      f (p • a, c) = (p • (f (a, c)).1, (f (a, c)).2) := by
    intro p a c
    change f (p.1.1 a, c) = (p.1.2 (f (a, c)).1, (f (a, c)).2)
    have hval := congrArg (fun e ↦ e (p.1.1 a, c)) p.2
    simpa [equivAction_apply] using hval.symm
  obtain ⟨h, hh⟩ :=
    @exists_equivariant_equiv_of_prod_equiv (symmGroup f) _ A B C instA instB _ _ f hf
  refine ⟨h, ?_⟩
  rw [isEquivariantQuotient_iff]
  intro α β γ hγ hsym
  rw [Subgroup.mem_bot] at hγ
  subst hγ
  ext a'
  have hq := hh ⟨(α, β), hsym⟩ (α.symm a')
  change h (α (α.symm a')) = β (h (α.symm a')) at hq
  rw [Equiv.apply_symm_apply] at hq
  exact hq.symm

/-- Every subgroup equal to `⊥` is fully cancelling. -/
theorem isFullyCancelling_of_eq_bot.{u, v} {C : Type*} [Finite C] [Nonempty C]
    {Γ : Subgroup (Equiv.Perm C)} (hΓ : Γ = ⊥) : IsFullyCancelling.{u, v} Γ :=
  hΓ ▸ isFullyCancelling_bot

private structure DivProb.{u} (C : Type*) where
  dom : Type u
  cod : Type u
  bij : dom × C ≃ cod × C

private def divProbRel.{u} (C : Type*) (P Q : DivProb.{u} C) : Prop :=
  ∃ (α : P.dom ≃ Q.dom) (β : P.cod ≃ Q.cod), equivAction α β (Equiv.refl C) P.bij = Q.bij

private def divProbSetoid.{u} (C : Type*) : Setoid (DivProb.{u} C) where
  r := divProbRel C
  iseqv :=
    { refl := fun P ↦ ⟨Equiv.refl _, Equiv.refl _, equivAction_refl P.bij⟩
      symm := fun {P Q} ⟨α, β, h⟩ ↦ ⟨α.symm, β.symm, by
        rw [← h]
        exact equivAction_symm_cancel α β (Equiv.refl C) P.bij⟩
      trans := fun {P Q R} ⟨α₁, β₁, h₁⟩ ⟨α₂, β₂, h₂⟩ ↦ ⟨α₁.trans α₂, β₁.trans β₂, by
        have hr : (Equiv.refl C).trans (Equiv.refl C) = Equiv.refl C := rfl
        rw [← hr, ← equivAction_trans, h₁, h₂]⟩ }

private theorem quotientAction_unique_of_bot {C A₀ B₀ A B : Type*}
    {f₀ : A₀ × C ≃ B₀ × C} {h₀ : A₀ ≃ B₀} (hh₀ : IsEquivariantQuotient ⊥ f₀ h₀)
    {f : A × C ≃ B × C} (α₁ α₂ : A₀ ≃ A) (β₁ β₂ : B₀ ≃ B)
    (h₁ : equivAction α₁ β₁ (Equiv.refl C) f₀ = f)
    (h₂ : equivAction α₂ β₂ (Equiv.refl C) f₀ = f) :
    quotientAction α₁ β₁ h₀ = quotientAction α₂ β₂ h₀ := by
  have hr : (Equiv.refl C).trans (Equiv.refl C) = Equiv.refl C := rfl
  have hsym : equivAction (α₁.trans α₂.symm) (β₁.trans β₂.symm) (Equiv.refl C) f₀ = f₀ := by
    rw [← hr, ← equivAction_trans, h₁, ← h₂]
    exact equivAction_symm_cancel α₂ β₂ (Equiv.refl C) f₀
  have hq := (isEquivariantQuotient_iff ⊥ f₀ h₀).mp hh₀
    (α₁.trans α₂.symm) (β₁.trans β₂.symm) 1 (Subgroup.one_mem _) hsym
  have hq2 := congrArg (quotientAction α₂ β₂) hq
  rw [quotientAction_trans] at hq2
  have ha : (α₁.trans α₂.symm).trans α₂ = α₁ := by ext x; simp
  have hb : (β₁.trans β₂.symm).trans β₂ = β₁ := by ext y; simp
  rwa [ha, hb] at hq2

private noncomputable def repQuotient.{u} {C : Type*} [Finite C] [Nonempty C]
    (q : Quotient (divProbSetoid.{u} C)) :
    { h : q.out.dom ≃ q.out.cod // IsEquivariantQuotient ⊥ q.out.bij h } :=
  let hex := (isFullyCancelling_iff.{u, u} ⊥).mp isFullyCancelling_bot q.out.bij
  ⟨hex.choose, hex.choose_spec⟩

private noncomputable def canonicalToFun.{u} {C : Type*} [Finite C] [Nonempty C]
    {A B : Type u} (f : A × C ≃ B × C) : A ≃ B :=
  let q : Quotient (divProbSetoid.{u} C) := Quotient.mk (divProbSetoid.{u} C) ⟨A, B, f⟩
  have hrel : divProbRel C q.out ⟨A, B, f⟩ := Quotient.exact (Quotient.out_eq' q)
  quotientAction hrel.choose hrel.choose_spec.choose (repQuotient q).1

private theorem canonicalToFun_eq.{u} {C : Type*} [Finite C] [Nonempty C]
    {A B : Type u} (f : A × C ≃ B × C) {q : Quotient (divProbSetoid.{u} C)}
    (hq : Quotient.mk (divProbSetoid.{u} C) ⟨A, B, f⟩ = q)
    (α : q.out.dom ≃ A) (β : q.out.cod ≃ B)
    (hf : equivAction α β (Equiv.refl C) q.out.bij = f) :
    canonicalToFun f = quotientAction α β (repQuotient q).1 := by
  subst hq
  let q₀ : Quotient (divProbSetoid.{u} C) := Quotient.mk (divProbSetoid.{u} C) ⟨A, B, f⟩
  have hrel : divProbRel C q₀.out ⟨A, B, f⟩ := Quotient.exact (Quotient.out_eq' q₀)
  exact quotientAction_unique_of_bot (repQuotient q₀).2
    hrel.choose α hrel.choose_spec.choose β hrel.choose_spec.choose_spec hf

/-- A canonical full `DivisionMethod.{u} C` constructed by choosing a `⊥`-equivariant quotient
on each `(α, β)`-equivalence class of division problems `A × C ≃ B × C` (`A, B : Type u`). -/
noncomputable def canonicalDivisionMethod.{u} {C : Type*} [Finite C] [Nonempty C] :
    DivisionMethod.{u} C where
  toFun {_ _} f := canonicalToFun f
  equivariant' {A A' B B'} f α β := by
    let q : Quotient (divProbSetoid.{u} C) := Quotient.mk (divProbSetoid.{u} C) ⟨A, B, f⟩
    let f' := equivAction α β (Equiv.refl C) f
    have hq' : Quotient.mk (divProbSetoid.{u} C) ⟨A', B', f'⟩ = q :=
      Quotient.sound ⟨α.symm, β.symm, equivAction_symm_cancel α β (Equiv.refl C) f⟩
    have hrel : divProbRel C q.out ⟨A, B, f⟩ := Quotient.exact (Quotient.out_eq' q)
    let α₀ : q.out.dom ≃ A := hrel.choose
    let β₀ : q.out.cod ≃ B := hrel.choose_spec.choose
    have hf₀ : equivAction α₀ β₀ (Equiv.refl C) q.out.bij = f := hrel.choose_spec.choose_spec
    have hr : (Equiv.refl C).trans (Equiv.refl C) = Equiv.refl C := rfl
    have hf' : equivAction (α₀.trans α) (β₀.trans β) (Equiv.refl C) q.out.bij = f' := by
      rw [← hr, ← equivAction_trans, hf₀]
    rw [canonicalToFun_eq f' hq' (α₀.trans α) (β₀.trans β) hf', ← quotientAction_trans]
    rfl

/-- Every nonempty finite type `C` admits a full `DivisionMethod.{u} C`. -/
theorem nonempty_divisionMethod.{u} {C : Type*} [Finite C] [Nonempty C] :
    Nonempty (DivisionMethod.{u} C) :=
  ⟨canonicalDivisionMethod⟩

end Forward

/-! ### Cycle-shift counterexample construction -/

section CounterexampleConstruction

private def cyclePermSub {C : Type*} (γ : Equiv.Perm C) :
    Equiv.Perm { c : C // γ c ≠ c } :=
  γ.subtypePerm fun _ ↦
    ⟨fun hc h ↦ hc (congrArg γ h), fun hc h ↦ hc (γ.injective h)⟩

private def cycleShiftToFun {C : Type*} {m k : ℕ} (γ : Equiv.Perm C)
    (eC : C ≃ Fin m) (eS : { c : C // γ c ≠ c } ≃ Fin k)
    (δ : { c : C // γ c ≠ c } → Equiv.Perm C) [DecidablePred (fun c : C ↦ γ c ≠ c)] :
    (Fin m ⊕ ℕ) × C → (Fin k ⊕ ℕ) × C
  | (.inl j, r) =>
      if hr : γ r ≠ r then (.inl (eS ⟨r, hr⟩), δ ⟨r, hr⟩ (eC.symm j))
      else (.inr (finSumNatEquiv m (.inl j)), r)
  | (.inr n, r) =>
      if γ r ≠ r then (.inr n, r) else (.inr (finSumNatEquiv m (.inr n)), r)

private def cycleShiftInvFun {C : Type*} {m k : ℕ} (γ : Equiv.Perm C)
    (eC : C ≃ Fin m) (eS : { c : C // γ c ≠ c } ≃ Fin k)
    (δ : { c : C // γ c ≠ c } → Equiv.Perm C) [DecidablePred (fun c : C ↦ γ c ≠ c)] :
    (Fin k ⊕ ℕ) × C → (Fin m ⊕ ℕ) × C
  | (.inl i, c) => (.inl (eC ((δ (eS.symm i)).symm c)), (eS.symm i : C))
  | (.inr n, c) => if γ c ≠ c then (.inr n, c) else ((finSumNatEquiv m).symm n, c)

/-- Bajpai–Doyle's general non-parallel counterexample bijection
`(Fin m ⊕ ℕ) × C ≃ (Fin k ⊕ ℕ) × C`, parameterized by a permutation `γ` of `C`,
equivalences `eC : C ≃ Fin m` and `eS : { c : C // γ c ≠ c } ≃ Fin k`, and cycle
shift maps `δ : { c : C // γ c ≠ c } → Equiv.Perm C`. -/
noncomputable def cycleShiftBijection {C : Type*} {m k : ℕ} (γ : Equiv.Perm C)
    (eC : C ≃ Fin m) (eS : { c : C // γ c ≠ c } ≃ Fin k)
    (δ : { c : C // γ c ≠ c } → Equiv.Perm C) :
    (Fin m ⊕ ℕ) × C ≃ (Fin k ⊕ ℕ) × C := by
  classical
  refine
    { toFun := cycleShiftToFun γ eC eS δ
      invFun := cycleShiftInvFun γ eC eS δ
      left_inv := fun ⟨x, r⟩ ↦ ?_
      right_inv := fun ⟨y, c⟩ ↦ ?_ }
  · cases x with
    | inl j =>
      by_cases hr : γ r ≠ r <;> simp [cycleShiftToFun, cycleShiftInvFun, hr]
    | inr n =>
      by_cases hr : γ r ≠ r <;> simp [cycleShiftToFun, cycleShiftInvFun, hr]
  · cases y with
    | inl i =>
      have hi : γ (eS.symm i : C) ≠ (eS.symm i : C) := (eS.symm i).2
      simp [cycleShiftToFun, cycleShiftInvFun, hi]
    | inr n =>
      by_cases hc : γ c ≠ c
      · simp [cycleShiftToFun, cycleShiftInvFun, hc]
      · cases hsum : (finSumNatEquiv m).symm n with
        | inl j =>
          have hn : (finSumNatEquiv m) (.inl j) = n := by
            rw [← hsum, Equiv.apply_symm_apply]
          simp [cycleShiftToFun, cycleShiftInvFun, hc, hsum, hn]
        | inr k' =>
          have hn : (finSumNatEquiv m) (.inr k') = n := by
            rw [← hsum, Equiv.apply_symm_apply]
          simp [cycleShiftToFun, cycleShiftInvFun, hc, hsum, hn]

private def cycleShiftBeta {C : Type*} {k : ℕ} (γ : Equiv.Perm C)
    (eS : { c : C // γ c ≠ c } ≃ Fin k) : Equiv.Perm (Fin k ⊕ ℕ) :=
  Equiv.sumCongr (quotientAction eS eS (cyclePermSub γ)) (Equiv.refl ℕ)

private theorem cycleShiftBeta_inl_ne {C : Type*} {k : ℕ} (γ : Equiv.Perm C)
    (eS : { c : C // γ c ≠ c } ≃ Fin k) (i : Fin k) :
    cycleShiftBeta γ eS (.inl i) ≠ .inl i := by
  intro h
  have h1 : quotientAction eS eS (cyclePermSub γ) i = i := Sum.inl.inj h
  rw [quotientAction_apply] at h1
  conv_rhs at h1 => rw [← eS.apply_symm_apply i]
  have h2 : cyclePermSub γ (eS.symm i) = eS.symm i := eS.injective h1
  exact (eS.symm i).2 (congrArg Subtype.val h2)

private theorem perm_inv_ne_inv {C : Type*} {γ : Equiv.Perm C} {r : C}
    (hr : γ r ≠ r) : γ (γ⁻¹ r) ≠ γ⁻¹ r := by
  intro heq
  have h1 : γ (γ⁻¹ r) = r := Equiv.apply_symm_apply γ r
  rw [h1, eq_comm] at heq
  exact hr (Equiv.Perm.inv_eq_iff_eq.mp heq).symm

private theorem perm_inv_eq_of_eq {C : Type*} {γ : Equiv.Perm C} {r : C}
    (hr : γ r = r) : γ (γ⁻¹ r) = γ⁻¹ r := by
  have hinv : γ⁻¹ r = r := Equiv.Perm.inv_eq_iff_eq.mpr hr.symm
  rw [hinv, hr]

private theorem equivAction_cycleShiftBijection {C : Type*} {m k : ℕ}
    (γ : Equiv.Perm C) (eC : C ≃ Fin m) (eS : { c : C // γ c ≠ c } ≃ Fin k)
    (δ : { c : C // γ c ≠ c } → Equiv.Perm C)
    (hδ : ∀ s : { c : C // γ c ≠ c }, δ (cyclePermSub γ s) = γ * δ s) :
    equivAction (1 : Equiv.Perm (Fin m ⊕ ℕ)) (cycleShiftBeta γ eS) γ
      (cycleShiftBijection γ eC eS δ) = cycleShiftBijection γ eC eS δ := by
  classical
  ext ⟨x, r⟩
  · change (cycleShiftBeta γ eS) ((cycleShiftBijection γ eC eS δ (x, γ⁻¹ r)).1) =
      (cycleShiftBijection γ eC eS δ (x, r)).1
    by_cases hr : γ r ≠ r
    · have hr' : γ (γ⁻¹ r) ≠ γ⁻¹ r := perm_inv_ne_inv hr
      have hs : cyclePermSub γ ⟨γ⁻¹ r, hr'⟩ = ⟨r, hr⟩ :=
        Subtype.ext (Equiv.apply_symm_apply γ r)
      cases x with
      | inl j =>
        simp only [cycleShiftBijection, Equiv.coe_fn_mk, cycleShiftToFun]
        split_ifs
        simp only [cycleShiftBeta, Equiv.sumCongr_apply, Sum.map_inl, quotientAction_apply]
        rw [Equiv.symm_apply_apply, hs]
      | inr n =>
        simp only [cycleShiftBijection, Equiv.coe_fn_mk, cycleShiftToFun]
        split_ifs
        simp [cycleShiftBeta]
    · have hreq : γ r = r := not_not.mp hr
      have hr' : ¬ (γ (γ⁻¹ r) ≠ γ⁻¹ r) := not_not.mpr (perm_inv_eq_of_eq hreq)
      have hinv : γ⁻¹ r = r := Equiv.Perm.inv_eq_iff_eq.mpr hreq.symm
      cases x <;>
        simp only [cycleShiftBijection, Equiv.coe_fn_mk, cycleShiftToFun] <;>
        split_ifs <;>
        simp_all [cycleShiftBeta]
  · change γ ((cycleShiftBijection γ eC eS δ (x, γ⁻¹ r)).2) =
      (cycleShiftBijection γ eC eS δ (x, r)).2
    by_cases hr : γ r ≠ r
    · have hr' : γ (γ⁻¹ r) ≠ γ⁻¹ r := perm_inv_ne_inv hr
      have hs : cyclePermSub γ ⟨γ⁻¹ r, hr'⟩ = ⟨r, hr⟩ :=
        Subtype.ext (Equiv.apply_symm_apply γ r)
      cases x with
      | inl j =>
        simp only [cycleShiftBijection, Equiv.coe_fn_mk, cycleShiftToFun]
        split_ifs
        have hmul := hδ ⟨γ⁻¹ r, hr'⟩
        rw [hs] at hmul
        rw [hmul, Equiv.Perm.mul_apply]
      | inr n =>
        simp only [cycleShiftBijection, Equiv.coe_fn_mk, cycleShiftToFun]
        split_ifs
        exact Equiv.apply_symm_apply γ r
    · have hreq : γ r = r := not_not.mp hr
      have hr' : ¬ (γ (γ⁻¹ r) ≠ γ⁻¹ r) := not_not.mpr (perm_inv_eq_of_eq hreq)
      have hinv : γ⁻¹ r = r := Equiv.Perm.inv_eq_iff_eq.mpr hreq.symm
      cases x <;>
        simp only [cycleShiftBijection, Equiv.coe_fn_mk, cycleShiftToFun] <;>
        split_ifs <;>
        simp_all

private theorem not_isEquivariantQuotient_cycleShiftBijection {C : Type*} {m k : ℕ}
    (γ : Equiv.Perm C) (eC : C ≃ Fin m) (eS : { c : C // γ c ≠ c } ≃ Fin k)
    {Γ : Subgroup (Equiv.Perm C)} (hγ : γ ∈ Γ)
    (hne : Nonempty { c : C // γ c ≠ c })
    (δ : { c : C // γ c ≠ c } → Equiv.Perm C)
    (hδ : ∀ s : { c : C // γ c ≠ c }, δ (cyclePermSub γ s) = γ * δ s)
    (h : (Fin m ⊕ ℕ) ≃ (Fin k ⊕ ℕ)) :
    ¬ IsEquivariantQuotient Γ (cycleShiftBijection γ eC eS δ) h := by
  intro hh
  have hsym := equivAction_cycleShiftBijection γ eC eS δ hδ
  have hq := (isEquivariantQuotient_iff Γ _ h).mp hh 1 (cycleShiftBeta γ eS) γ hγ hsym
  obtain ⟨r₀⟩ := hne
  let i₀ : Fin k := eS r₀
  let x₀ : Fin m ⊕ ℕ := h.symm (.inl i₀)
  have hx := congrArg (fun e ↦ e x₀) hq
  have h1 : (1 : Equiv.Perm (Fin m ⊕ ℕ)).symm x₀ = x₀ := rfl
  change quotientAction 1 (cycleShiftBeta γ eS) h x₀ = h x₀ at hx
  rw [quotientAction_apply, h1] at hx
  have hfix : cycleShiftBeta γ eS (.inl i₀) = .inl i₀ := by
    simpa [x₀] using hx
  exact cycleShiftBeta_inl_ne γ eS i₀ hfix

private theorem not_isFullyCancelling_of_cycleShift.{u, v} {C : Type*} {m k : ℕ}
    (γ : Equiv.Perm C) (eC : C ≃ Fin m) (eS : { c : C // γ c ≠ c } ≃ Fin k)
    {Γ : Subgroup (Equiv.Perm C)} (hγ : γ ∈ Γ)
    (hne : Nonempty { c : C // γ c ≠ c })
    (δ : { c : C // γ c ≠ c } → Equiv.Perm C)
    (hδ : ∀ s : { c : C // γ c ≠ c }, δ (cyclePermSub γ s) = γ * δ s) :
    ¬ IsFullyCancelling.{u, v} Γ := by
  intro hfc
  let f₀ := cycleShiftBijection γ eC eS δ
  let f := equivAction Equiv.ulift.symm Equiv.ulift.symm (Equiv.refl C) f₀
  obtain ⟨h, hh⟩ := (isFullyCancelling_iff.{u, v} Γ).mp hfc f
  let h₀ : (Fin m ⊕ ℕ) ≃ (Fin k ⊕ ℕ) := quotientAction Equiv.ulift Equiv.ulift h
  have hh₀ : IsEquivariantQuotient Γ f₀ h₀ := by
    have htr := (isEquivariantQuotient_equivAction_iff Γ
      Equiv.ulift.symm Equiv.ulift.symm f₀ h₀).mp
    have hq : quotientAction Equiv.ulift.symm Equiv.ulift.symm h₀ = h :=
      quotientAction_symm_cancel Equiv.ulift Equiv.ulift h
    rw [hq] at htr
    exact htr hh
  exact not_isEquivariantQuotient_cycleShiftBijection γ eC eS hγ hne δ hδ h₀ hh₀

end CounterexampleConstruction

/-! ### Explicit Section 4 examples -/

section Examples

/-- The finite non-parallel `(a, b)` bijection on `Fin 2 × Fin 2` (`Ka, Kb / Qb, Qa`). -/
def swapTwoExample : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 where
  toFun p := (p.2, if p.2 = 0 then p.1 else Equiv.swap (0 : Fin 2) 1 p.1)
  invFun q := (if q.1 = 0 then q.2 else Equiv.swap (0 : Fin 2) 1 q.2, q.1)
  left_inv := by intro ⟨a, c⟩; revert a c; decide
  right_inv := by intro ⟨b, c⟩; revert b c; decide

/-- `swapTwoExample` admits no equivariant quotient for `(a, b)`. -/
theorem not_isEquivariantQuotient_swapTwoExample (h : Fin 2 ≃ Fin 2) :
    ¬ IsEquivariantQuotient (Subgroup.zpowers (Equiv.swap (0 : Fin 2) 1))
      swapTwoExample h := by
  intro hh
  have hsym : equivAction 1 (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)
      swapTwoExample = swapTwoExample := by
    refine Equiv.ext fun ⟨a, c⟩ ↦ ?_
    revert a c; decide
  have hq := (isEquivariantQuotient_iff _ _ h).mp hh
    1 (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) (Subgroup.mem_zpowers _) hsym
  have h0 := congrArg (fun e ↦ e 0) hq
  have h1 : (1 : Equiv.Perm (Fin 2)).symm 0 = 0 := rfl
  change quotientAction 1 (Equiv.swap (0 : Fin 2) 1) h 0 = h 0 at h0
  rw [quotientAction_apply, h1] at h0
  have hne : ∀ x : Fin 2, Equiv.swap (0 : Fin 2) 1 x ≠ x := by decide
  exact hne (h 0) h0

/-- The finite non-parallel `(a, b, c)` bijection on `Fin 3 × Fin 3`. -/
def cycleThreeExample : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3 where
  toFun p := (p.2, p.2 + p.1)
  invFun q := (q.2 - q.1, q.1)
  left_inv := by intro ⟨a, c⟩; revert a c; decide
  right_inv := by intro ⟨b, c⟩; revert b c; decide

/-- `cycleThreeExample` admits no equivariant quotient for `(a, b, c)`. -/
theorem not_isEquivariantQuotient_cycleThreeExample (h : Fin 3 ≃ Fin 3) :
    ¬ IsEquivariantQuotient (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1))
      cycleThreeExample h := by
  intro hh
  let γ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  have hsym : equivAction 1 γ γ cycleThreeExample = cycleThreeExample := by
    refine Equiv.ext fun ⟨a, c⟩ ↦ ?_
    revert a c; decide
  have hq := (isEquivariantQuotient_iff _ _ h).mp hh 1 γ γ (Subgroup.mem_zpowers _) hsym
  have h0 := congrArg (fun e ↦ e 0) hq
  have h1 : (1 : Equiv.Perm (Fin 3)).symm 0 = 0 := rfl
  change quotientAction 1 γ h 0 = h 0 at h0
  rw [quotientAction_apply, h1] at h0
  have hne : ∀ x : Fin 3, γ x ≠ x := by decide
  exact hne (h 0) h0

/-- The finite non-parallel `(a, b)(c, d)` bijection on `Fin 4 × Fin 4`. -/
def doubleSwapFourExample : Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 where
  toFun p :=
    (p.2, if p.2 = 1 ∨ p.2 = 3 then
      ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 : Equiv.Perm (Fin 4)) p.1)
      else p.1)
  invFun q :=
    (if q.1 = 1 ∨ q.1 = 3 then
      ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 : Equiv.Perm (Fin 4)) q.2)
      else q.2, q.1)
  left_inv := by intro ⟨a, c⟩; revert a c; decide
  right_inv := by intro ⟨b, c⟩; revert b c; decide

/-- `doubleSwapFourExample` admits no equivariant quotient for `(a, b)(c, d)`. -/
theorem not_isEquivariantQuotient_doubleSwapFourExample (h : Fin 4 ≃ Fin 4) :
    ¬ IsEquivariantQuotient
      (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3))
      doubleSwapFourExample h := by
  intro hh
  let γ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hsym : equivAction 1 γ γ doubleSwapFourExample = doubleSwapFourExample := by
    refine Equiv.ext fun ⟨a, c⟩ ↦ ?_
    revert a c; decide
  have hq := (isEquivariantQuotient_iff _ _ h).mp hh 1 γ γ (Subgroup.mem_zpowers _) hsym
  have h0 := congrArg (fun e ↦ e 0) hq
  have h1 : (1 : Equiv.Perm (Fin 4)).symm 0 = 0 := rfl
  change quotientAction 1 γ h 0 = h 0 at h0
  rw [quotientAction_apply, h1] at h0
  have hne : ∀ x : Fin 4, γ x ≠ x := by decide
  exact hne (h 0) h0

private def finPrefixEquiv {m : ℕ} (k : ℕ) (hk : k ≤ m) (γ : Equiv.Perm (Fin m))
    (hfix : ∀ c : Fin m, γ c ≠ c ↔ c.1 < k) :
    { c : Fin m // γ c ≠ c } ≃ Fin k where
  toFun s := ⟨s.1.1, (hfix s.1).mp s.2⟩
  invFun j := ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩, (hfix _).mpr j.2⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl

/-- The `(a, b)(c)` counterexample on `(Fin 3 ⊕ ℕ) × Fin 3 ≃ (Fin 2 ⊕ ℕ) × Fin 3`. -/
noncomputable def swapFixedExample : (Fin 3 ⊕ ℕ) × Fin 3 ≃ (Fin 2 ⊕ ℕ) × Fin 3 :=
  let γ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  cycleShiftBijection γ (Equiv.refl (Fin 3))
    (finPrefixEquiv 2 (by decide) γ (by decide)) (fun s ↦ if s.1 = 0 then 1 else γ)

/-- The subgroup generated by `(a, b)(c)` on `Fin 3` is not fully cancelling. -/
theorem not_isFullyCancelling_zpowers_swapFixed.{u, v} :
    ¬ IsFullyCancelling.{u, v} (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) := by
  let γ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  refine not_isFullyCancelling_of_cycleShift γ (Equiv.refl (Fin 3))
    (finPrefixEquiv 2 (by decide) γ (by decide))
    (Subgroup.mem_zpowers γ) ⟨⟨0, by decide⟩⟩ (fun s ↦ if s.1 = 0 then 1 else γ) ?_
  rintro ⟨i, hi⟩
  refine Equiv.ext fun x ↦ ?_
  revert i hi x; decide

/-- The `(a, b, c)(d)` counterexample on `(Fin 4 ⊕ ℕ) × Fin 4 ≃ (Fin 3 ⊕ ℕ) × Fin 4`. -/
noncomputable def cycleThreeFixedExample : (Fin 4 ⊕ ℕ) × Fin 4 ≃ (Fin 3 ⊕ ℕ) × Fin 4 :=
  let γ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 0 1
  cycleShiftBijection γ (Equiv.refl (Fin 4))
    (finPrefixEquiv 3 (by decide) γ (by decide)) (fun s ↦ γ ^ s.1.1)

/-- The subgroup generated by `(a, b, c)(d)` on `Fin 4` is not fully cancelling. -/
theorem not_isFullyCancelling_zpowers_cycleThreeFixed.{u, v} :
    ¬ IsFullyCancelling.{u, v}
      (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1)) := by
  let γ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 0 1
  refine not_isFullyCancelling_of_cycleShift γ (Equiv.refl (Fin 4))
    (finPrefixEquiv 3 (by decide) γ (by decide))
    (Subgroup.mem_zpowers γ) ⟨⟨0, by decide⟩⟩ (fun s ↦ γ ^ s.1.1) ?_
  rintro ⟨i, hi⟩
  refine Equiv.ext fun x ↦ ?_
  revert i hi x; decide

/-- The `(a, b, c)(d)(e)` counterexample on `(Fin 5 ⊕ ℕ) × Fin 5 ≃ (Fin 3 ⊕ ℕ) × Fin 5`. -/
noncomputable def cycleThreeTwoFixedExample : (Fin 5 ⊕ ℕ) × Fin 5 ≃ (Fin 3 ⊕ ℕ) × Fin 5 :=
  let γ : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 0 1
  cycleShiftBijection γ (Equiv.refl (Fin 5))
    (finPrefixEquiv 3 (by decide) γ (by decide)) (fun s ↦ γ ^ s.1.1)

/-- The subgroup generated by `(a, b, c)(d)(e)` on `Fin 5` is not fully cancelling. -/
theorem not_isFullyCancelling_zpowers_cycleThreeTwoFixed.{u, v} :
    ¬ IsFullyCancelling.{u, v}
      (Subgroup.zpowers (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 0 1)) := by
  let γ : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 0 1
  refine not_isFullyCancelling_of_cycleShift γ (Equiv.refl (Fin 5))
    (finPrefixEquiv 3 (by decide) γ (by decide))
    (Subgroup.mem_zpowers γ) ⟨⟨0, by decide⟩⟩ (fun s ↦ γ ^ s.1.1) ?_
  rintro ⟨i, hi⟩
  refine Equiv.ext fun x ↦ ?_
  revert i hi x; decide

/-- The `(a, b)(c, d)(e)` counterexample on `(Fin 5 ⊕ ℕ) × Fin 5 ≃ (Fin 4 ⊕ ℕ) × Fin 5`. -/
noncomputable def doubleSwapFixedExample : (Fin 5 ⊕ ℕ) × Fin 5 ≃ (Fin 4 ⊕ ℕ) × Fin 5 :=
  let γ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
  cycleShiftBijection γ (Equiv.refl (Fin 5))
    (finPrefixEquiv 4 (by decide) γ (by decide))
    (fun s ↦ if s.1 = 0 ∨ s.1 = 2 then 1 else γ)

/-- The subgroup generated by `(a, b)(c, d)(e)` on `Fin 5` is not fully cancelling. -/
theorem not_isFullyCancelling_zpowers_doubleSwapFixed.{u, v} :
    ¬ IsFullyCancelling.{u, v}
      (Subgroup.zpowers (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3)) := by
  let γ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
  refine not_isFullyCancelling_of_cycleShift γ (Equiv.refl (Fin 5))
    (finPrefixEquiv 4 (by decide) γ (by decide))
    (Subgroup.mem_zpowers γ) ⟨⟨0, by decide⟩⟩
    (fun s ↦ if s.1 = 0 ∨ s.1 = 2 then 1 else γ) ?_
  rintro ⟨i, hi⟩
  refine Equiv.ext fun x ↦ ?_
  revert i hi x; decide

end Examples

/-! ### Converse and characterization of fully cancelling subgroups -/

section MainTheorem

private theorem exists_prime_order_mem {C : Type*} [Finite C]
    {Γ : Subgroup (Equiv.Perm C)} (hΓ : Γ ≠ ⊥) :
    ∃ γ ∈ Γ, ∃ p : ℕ, p.Prime ∧ orderOf γ = p := by
  have hne : ∃ g ∈ Γ, g ≠ 1 := by
    by_contra! h
    exact hΓ ((Subgroup.eq_bot_iff_forall Γ).mpr h)
  obtain ⟨g, hgΓ, hg1⟩ := hne
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  have hpos : 0 < orderOf g := hfin.orderOf_pos
  have hne1 : orderOf g ≠ 1 := fun h1 ↦ hg1 (orderOf_eq_one_iff.mp h1)
  let p : ℕ := (orderOf g).minFac
  have hp : p.Prime := Nat.minFac_prime hne1
  have hdvd : p ∣ orderOf g := Nat.minFac_dvd (orderOf g)
  let k : ℕ := orderOf g / p
  have hkp : k * p = orderOf g := Nat.div_mul_cancel hdvd
  have hkpos : 0 < k := by
    by_contra! hk0
    have : k = 0 := Nat.le_zero.mp hk0
    rw [this, zero_mul] at hkp
    omega
  have hkdvd : k ∣ orderOf g := ⟨p, hkp.symm⟩
  refine ⟨g ^ k, Γ.pow_mem hgΓ k, p, hp, ?_⟩
  rw [orderOf_pow g, Nat.gcd_eq_right hkdvd, ← hkp, Nat.mul_div_cancel_left p hkpos]

private theorem zpow_eq_of_apply_eq {C : Type*} {γ : Equiv.Perm C} {p : ℕ}
    (hp : p.Prime) (hord : orderOf γ = p) {r₀ : C} (hr₀ : γ r₀ ≠ r₀)
    {a b : ℤ} (hab : (γ ^ a) r₀ = (γ ^ b) r₀) : γ ^ a = γ ^ b := by
  have hdiff : (γ ^ (a - b)) r₀ = r₀ := by
    rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, hab, ← Equiv.Perm.mul_apply,
      ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  have hdvd : (p : ℤ) ∣ (a - b) := by
    by_contra hndvd
    let m : ℤ := (a - b) % (p : ℤ)
    have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
    have hm_nonneg : 0 ≤ m := Int.emod_nonneg (a - b) hp_pos.ne'
    have hm_lt : m < p := Int.emod_lt_of_pos (a - b) hp_pos
    have hm_ne : m ≠ 0 := fun hm0 ↦ hndvd (Int.dvd_of_emod_eq_zero hm0)
    let r : ℕ := m.natAbs
    have hr_pos : 0 < r := Int.natAbs_pos.mpr hm_ne
    have hr_lt : r < p := by
      have : (r : ℤ) = m := Int.natAbs_of_nonneg hm_nonneg
      omega
    have hgp : γ ^ (p : ℤ) = 1 := by
      rw [zpow_natCast, ← hord, pow_orderOf_eq_one]
    have hgr : (γ ^ r) r₀ = r₀ := by
      have hdiv : (a - b) = (p : ℤ) * ((a - b) / (p : ℤ)) + m :=
        (Int.mul_ediv_add_emod (a - b) p).symm
      have hr_cast : (r : ℤ) = m := Int.natAbs_of_nonneg hm_nonneg
      rw [← zpow_natCast, hr_cast]
      have hz : γ ^ (a - b) = γ ^ m := by
        rw [hdiv, zpow_add, zpow_mul, hgp, one_zpow, one_mul]
      rw [← hz, hdiff]
    have hcop : Nat.Coprime r p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr_pos hr_lt)).symm
    have hbez : (1 : ℤ) = r * Nat.gcdA r p + p * Nat.gcdB r p := by
      simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab r p
    have hfix1 : Function.IsFixedPt (γ ^ r) r₀ := hgr
    have hfix2 : Function.IsFixedPt ((γ ^ r) ^ Nat.gcdA r p) r₀ := hfix1.perm_zpow _
    have hfixp : Function.IsFixedPt (γ ^ p) r₀ := by
      change (γ ^ p) r₀ = r₀
      rw [← hord, pow_orderOf_eq_one, Equiv.Perm.one_apply]
    have hfix3 : Function.IsFixedPt ((γ ^ p) ^ Nat.gcdB r p) r₀ := hfixp.perm_zpow _
    have h1 : γ r₀ = r₀ := by
      calc
        γ r₀ = (γ ^ (1 : ℤ)) r₀ := by rw [zpow_one]
        _ = (γ ^ (r * Nat.gcdA r p + p * Nat.gcdB r p)) r₀ := by rw [← hbez]
        _ = ((γ ^ r) ^ Nat.gcdA r p * (γ ^ p) ^ Nat.gcdB r p) r₀ := by
              rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        _ = ((γ ^ r) ^ Nat.gcdA r p) (((γ ^ p) ^ Nat.gcdB r p) r₀) := rfl
        _ = r₀ := by rw [hfix3.eq, hfix2.eq]
    exact hr₀ h1
  obtain ⟨t, ht⟩ := hdvd
  have ha : a = b + (p : ℤ) * t := eq_add_of_sub_eq' ht
  have hgp : γ ^ (p : ℤ) = 1 := by
    rw [zpow_natCast, ← hord, pow_orderOf_eq_one]
  rw [ha, zpow_add, zpow_mul, hgp, one_zpow, mul_one]

/-- No nontrivial subgroup of `Equiv.Perm C` (for nonempty finite `C`) is fully cancelling. -/
theorem isFullyCancelling_eq_bot.{u, v} {C : Type*} [Finite C] [Nonempty C]
    {Γ : Subgroup (Equiv.Perm C)} (hΓ : IsFullyCancelling.{u, v} Γ) : Γ = ⊥ := by
  by_contra hne
  obtain ⟨γ, hγΓ, p, hp, hord⟩ := exists_prime_order_mem hne
  let S := { c : C // γ c ≠ c }
  have hγ1 : γ ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    exact hp.ne_one hord.symm
  have hSne : Nonempty S := by
    by_contra hS
    rw [not_nonempty_iff] at hS
    apply hγ1
    ext c
    by_contra hgc
    exact hS.false ⟨c, hgc⟩
  let _ : Nonempty S := hSne
  let eC : C ≃ Fin (Nat.card C) := Nat.equivFinOfCardPos Nat.card_pos.ne'
  let eS : S ≃ Fin (Nat.card S) := Nat.equivFinOfCardPos Nat.card_pos.ne'
  let st := Equiv.Perm.SameCycle.setoid γ
  let rep : S → C := fun s ↦ (Quotient.mk st s.1).out
  have hrep_sc : ∀ s : S, γ.SameCycle (rep s) s.1 := fun s ↦
    Quotient.exact (Quotient.out_eq' (Quotient.mk st s.1))
  have hrep_ne : ∀ s : S, γ (rep s) ≠ rep s := fun s ↦
    ((hrep_sc s).apply_eq_self_iff).not.mpr s.2
  let k : S → ℤ := fun s ↦ (hrep_sc s).choose
  have hk_spec : ∀ s : S, (γ ^ k s) (rep s) = s.1 := fun s ↦ (hrep_sc s).choose_spec
  let δ : S → Equiv.Perm C := fun s ↦ γ ^ k s
  have hδ : ∀ s : S, δ (cyclePermSub γ s) = γ * δ s := by
    intro s
    have hq : Quotient.mk st (cyclePermSub γ s).1 = Quotient.mk st s.1 := by
      apply Quotient.sound
      change γ.SameCycle (γ s.1) s.1
      rw [Equiv.Perm.sameCycle_apply_left]
    have hrep_eq : rep (cyclePermSub γ s) = rep s := congrArg Quotient.out hq
    have h1 : (γ ^ k (cyclePermSub γ s)) (rep s) = γ s.1 := by
      rw [← hrep_eq]
      exact hk_spec (cyclePermSub γ s)
    have h2 : (γ ^ (1 + k s)) (rep s) = γ s.1 := by
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hk_spec s]
    have hpow : γ ^ k (cyclePermSub γ s) = γ ^ (1 + k s) :=
      zpow_eq_of_apply_eq hp hord (hrep_ne s) (h1.trans h2.symm)
    change γ ^ k (cyclePermSub γ s) = γ * γ ^ k s
    rw [hpow, zpow_add, zpow_one]
  exact not_isFullyCancelling_of_cycleShift γ eC eS hγΓ hSne δ hδ hΓ

/-- A subgroup `Γ ≤ Equiv.Perm C` (for nonempty finite `C`) is fully cancelling if and only
if it is trivial (`Γ = ⊥`). -/
theorem isFullyCancelling_iff_eq_bot.{u, v} {C : Type*} [Finite C] [Nonempty C]
    (Γ : Subgroup (Equiv.Perm C)) :
    IsFullyCancelling.{u, v} Γ ↔ Γ = ⊥ :=
  ⟨isFullyCancelling_eq_bot, isFullyCancelling_of_eq_bot⟩

end MainTheorem

end Papers.arxiv_1704_04089
