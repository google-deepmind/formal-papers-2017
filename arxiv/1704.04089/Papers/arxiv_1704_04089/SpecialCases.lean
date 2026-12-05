module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajeet Bajpai, Peter G. Doyle,
   "Equivariant division", arXiv:1704.04089v1, https://arxiv.org/abs/1704.04089. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1704_04089.DivisionOrders
public import Papers.arxiv_1704_04089.FiniteJustif

import Mathlib.Algebra.Group.Prod
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Set

/-!
# Special Cases of Finite Equivariant Division (`n = 3` and `n = 8, k = 11`)

This module completes Section 6.4 (*Special cases*, `equi.tex:1091-1108`) of Bajpai and Doyle,
*Equivariant division* (`arXiv:1704.04089v1`), under standard Lean axioms:

1. **Sufficiency for `n = 3`** (`exists_equivariantQuotient_three`,
   `exists_equivariantQuotient_of_le_three`, and
   `coprime_factorial_iff_cancelling_of_le_three`):
   whenever `Nat.Coprime k (Nat.factorial 3)` (equivalently `¬ 2 ∣ k` and `¬ 3 ∣ k`), every
   bijection `f : Fin 3 × Fin k ≃ Fin 3 × Fin k` admits a `Perm (Fin k)`-equivariant quotient
   `q : Fin 3 ≃ Fin 3`. Using the finite symmetry subgroup of `f`, `p`-group fixed-point
   congruences (`IsPGroup.card_modEq_card_fixedPoints`) for `p ∈ {2, 3}`, cyclic `p`-primary
   extraction, and the subgroup structure of `Equiv.Perm (Fin 3)`, we show that the left and
   right `Fin 3` factors have equal subgroup fixed-point counts for every subgroup of the
   symmetry group, then conclude by Burnside's fixed-point isomorphism criterion
   (`nonempty_mulActionEquiv_of_card_fixedBy_eq`).
2. **John Voight's counterexample for `n = 8, k = 11`**
   (`exists_not_equivariantQuotient_eight_eleven`,
   `exists_not_equivariantQuotient_of_card_eight_eleven`, and
   `not_forall_exists_equivariantQuotient_of_coprime_factorial`):
   although `Nat.Coprime 11 (Nat.factorial 8)`, there exists a bijection
   `f : Fin 8 × Fin 11 ≃ Fin 8 × Fin 11` with no `Perm (Fin 11)`-equivariant quotient, built
   from three finite `Equiv.Perm (Fin 3)`-sets of cardinalities `8`, `8`, and `11` whose
   product actions have matching fixed-point counts on all subgroups of `Equiv.Perm (Fin 3)`
   while the two size-`8` actions have `2` versus `0` global fixed points.

## Main declarations

- `Papers.arxiv_1704_04089.exists_equivariantQuotient_three`: sufficiency of
  `Nat.Coprime k (Nat.factorial 3)` for `n = 3`.
- `Papers.arxiv_1704_04089.exists_equivariantQuotient_of_le_three`: sufficiency of
  `Nat.Coprime k n.factorial` for all `n ≤ 3`.
- `Papers.arxiv_1704_04089.coprime_factorial_iff_cancelling_of_le_three`: exact equivalence
  between `Perm (Fin k)`-equivariant division on `Fin n × Fin k` and `Nat.Coprime k n.factorial`
  for `n ≤ 3`.
- `Papers.arxiv_1704_04089.exists_not_equivariantQuotient_eight_eleven`: John Voight's
  counterexample at `n = 8, k = 11`.
- `Papers.arxiv_1704_04089.exists_not_equivariantQuotient_of_card_eight_eleven`: cardinal
  formulation of Voight's obstruction for arbitrary sets with `Nat.card A = 8`,
  `Nat.card B = 8`, and `Nat.card C = 11`.
- `Papers.arxiv_1704_04089.not_forall_exists_equivariantQuotient_of_coprime_factorial`:
  insufficiency of `Nat.Coprime k n.factorial` in general.

## Source correspondence

- Section 6.4 (`equi.tex:1096-1103`): `exists_equivariantQuotient_three`,
  `exists_equivariantQuotient_of_le_three`, `coprime_factorial_iff_cancelling_of_le_three`.
- Section 6.4 (`equi.tex:1104-1107`): `exists_not_equivariantQuotient_eight_eleven`,
  `exists_not_equivariantQuotient_of_card_eight_eleven`,
  `not_forall_exists_equivariantQuotient_of_coprime_factorial`.
-/

public section

namespace Papers.arxiv_1704_04089

/-! ### Action wrappers and fixed-point utilities -/

section PermActHelpers

private structure PermAct {G X : Type*} [Group G] (_π : G →* Equiv.Perm X) where
  ofVal ::
  val : X

private def permActEquiv {G X : Type*} [Group G] (π : G →* Equiv.Perm X) :
    PermAct π ≃ X where
  toFun := PermAct.val
  invFun := PermAct.ofVal
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv _ := rfl

private instance instFinitePermAct {G X : Type*} [Group G] [Finite X]
    (π : G →* Equiv.Perm X) : Finite (PermAct π) :=
  Finite.of_equiv X (permActEquiv π).symm

private instance instMulActionPermAct {G X : Type*} [Group G]
    (π : G →* Equiv.Perm X) : MulAction G (PermAct π) where
  smul g x := ⟨π g x.val⟩
  one_smul := fun ⟨x⟩ ↦ by
    change PermAct.ofVal ((π 1) x) = PermAct.ofVal x
    rw [map_one]
    rfl
  mul_smul g₁ g₂ := fun ⟨x⟩ ↦ by
    change PermAct.ofVal ((π (g₁ * g₂)) x) = PermAct.ofVal (π g₁ (π g₂ x))
    rw [map_mul]
    rfl

private def fixedPointsPermActEquiv {G X : Type*} [Group G]
    (π : G →* Equiv.Perm X) (H : Subgroup G) :
    MulAction.fixedPoints H (PermAct π) ≃ MulAction.fixedPoints (H.map π) X where
  toFun x := ⟨x.1.val, fun ⟨σ, hσ⟩ ↦ by
    rcases Subgroup.mem_map.mp hσ with ⟨g, hg, rfl⟩
    exact congrArg PermAct.val (x.2 ⟨g, hg⟩)⟩
  invFun y := ⟨⟨y.1⟩, fun ⟨g, hg⟩ ↦
    congrArg PermAct.ofVal (y.2 ⟨π g, Subgroup.mem_map_of_mem π hg⟩)⟩
  left_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

private lemma card_fixedPoints_permAct {G X : Type*} [Group G]
    (π : G →* Equiv.Perm X) (H : Subgroup G) :
    Nat.card (MulAction.fixedPoints H (PermAct π)) =
      Nat.card (MulAction.fixedPoints (H.map π) X) :=
  Nat.card_congr (fixedPointsPermActEquiv π H)

private lemma card_fixedPoints_prod {G X Y : Type*} [Group G]
    [MulAction G X] [MulAction G Y] (H : Subgroup G) :
    Nat.card (MulAction.fixedPoints H (X × Y)) =
      Nat.card (MulAction.fixedPoints H X) * Nat.card (MulAction.fixedPoints H Y) := by
  have heq : MulAction.fixedPoints H (X × Y) =
      MulAction.fixedPoints H X ×ˢ MulAction.fixedPoints H Y := by
    ext ⟨x, y⟩
    simp only [MulAction.mem_fixedPoints, Set.mem_prod]
    exact ⟨fun h ↦ ⟨fun k ↦ congrArg Prod.fst (h k), fun k ↦ congrArg Prod.snd (h k)⟩,
      fun ⟨hx, hy⟩ k ↦ Prod.ext (hx k) (hy k)⟩
  rw [heq, Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod]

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

/-! ### Subgroup and fixed-point classification for `Equiv.Perm (Fin 3)` -/

private lemma perm_fin3_trichotomy :
    ∀ σ : Equiv.Perm (Fin 3),
      σ = 1 ∨ (σ ≠ 1 ∧ σ ^ 2 = 1) ∨ (σ ≠ 1 ∧ σ ^ 3 = 1) := by
  decide

private lemma perm_fin3_order3_no_fixed :
    ∀ σ : Equiv.Perm (Fin 3), σ ≠ 1 → σ ^ 3 = 1 → ∀ x : Fin 3, σ x ≠ x := by
  decide

private lemma perm_fin3_mul_swaps_order3 :
    ∀ τ₁ τ₂ : Equiv.Perm (Fin 3),
      τ₁ ≠ 1 → τ₁ ^ 2 = 1 → τ₂ ≠ 1 → τ₂ ^ 2 = 1 → τ₁ ≠ τ₂ →
        τ₁ * τ₂ ≠ 1 ∧ (τ₁ * τ₂) ^ 3 = 1 := by
  decide

private lemma perm_fin3_swap_unique_fixed :
    ∀ τ : Equiv.Perm (Fin 3), τ ≠ 1 → τ ^ 2 = 1 →
      ∃ x : Fin 3, τ x = x ∧ ∀ y : Fin 3, τ y = y → y = x := by
  decide

private lemma subgroup_perm_fin3_eq_one_or_eq_of_no_order3
    {Q : Subgroup (Equiv.Perm (Fin 3))}
    (hno3 : ¬ ∃ σ ∈ Q, σ ≠ 1 ∧ σ ^ 3 = 1)
    {τ : Equiv.Perm (Fin 3)} (hτQ : τ ∈ Q) (hτ1 : τ ≠ 1) (hτ2 : τ ^ 2 = 1)
    {g : Equiv.Perm (Fin 3)} (hgQ : g ∈ Q) :
    g = 1 ∨ g = τ := by
  rcases perm_fin3_trichotomy g with rfl | ⟨hg1, hg2⟩ | ⟨hg1, hg3⟩
  · exact Or.inl rfl
  · by_cases hgt : g = τ
    · exact Or.inr hgt
    · exfalso
      exact hno3 ⟨g * τ, Q.mul_mem hgQ hτQ,
        perm_fin3_mul_swaps_order3 g τ hg1 hg2 hτ1 hτ2 hgt⟩
  · exfalso
    exact hno3 ⟨g, hgQ, hg1, hg3⟩

private lemma card_fixedPoints_fin3_of_exists_order3
    {Q : Subgroup (Equiv.Perm (Fin 3))} (h3 : ∃ σ ∈ Q, σ ≠ 1 ∧ σ ^ 3 = 1) :
    Nat.card (MulAction.fixedPoints Q (Fin 3)) = 0 := by
  rcases h3 with ⟨σ, hσQ, hσ1, hσ3⟩
  have hempty : IsEmpty (MulAction.fixedPoints Q (Fin 3)) :=
    ⟨fun ⟨x, hx⟩ ↦ perm_fin3_order3_no_fixed σ hσ1 hσ3 x (hx ⟨σ, hσQ⟩)⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

private lemma card_fixedPoints_fin3_of_forall_eq_one
    {Q : Subgroup (Equiv.Perm (Fin 3))} (h1 : ∀ σ ∈ Q, σ = 1) :
    Nat.card (MulAction.fixedPoints Q (Fin 3)) = 3 := by
  have huniv : MulAction.fixedPoints Q (Fin 3) = Set.univ := by
    ext x
    simp only [MulAction.mem_fixedPoints, Set.mem_univ, iff_true]
    intro ⟨σ, hσ⟩
    rw [Subgroup.mk_smul, h1 σ hσ, one_smul]
  rw [huniv, Nat.card_congr (Equiv.Set.univ (Fin 3)), Nat.card_fin]

private lemma card_fixedPoints_fin3_of_swap_only
    {Q : Subgroup (Equiv.Perm (Fin 3))}
    (hno3 : ¬ ∃ σ ∈ Q, σ ≠ 1 ∧ σ ^ 3 = 1)
    (hnot1 : ¬ ∀ σ ∈ Q, σ = 1) :
    Nat.card (MulAction.fixedPoints Q (Fin 3)) = 1 := by
  push Not at hnot1
  rcases hnot1 with ⟨τ, hτQ, hτ1⟩
  have hτ2 : τ ^ 2 = 1 := by
    rcases perm_fin3_trichotomy τ with rfl | ⟨_, h2⟩ | ⟨_, h3⟩
    · exact absurd rfl hτ1
    · exact h2
    · exact absurd ⟨τ, hτQ, hτ1, h3⟩ hno3
  obtain ⟨x₀, hx₀, huniq⟩ := perm_fin3_swap_unique_fixed τ hτ1 hτ2
  have heq : MulAction.fixedPoints Q (Fin 3) = {x₀} := by
    ext y
    simp only [MulAction.mem_fixedPoints, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ huniq y (hy ⟨τ, hτQ⟩), ?_⟩
    rintro rfl ⟨g, hgQ⟩
    rcases subgroup_perm_fin3_eq_one_or_eq_of_no_order3 hno3 hτQ hτ1 hτ2 hgQ with rfl | rfl
    · rfl
    · exact hx₀
  rw [heq]
  have eUnit : ({x₀} : Set (Fin 3)) ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨x₀, rfl⟩
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext hy.symm
      right_inv := fun () ↦ rfl }
  rw [Nat.card_congr eUnit, Nat.card_unique]

private lemma card_fixedPoints_fin3_eq_zero_iff (Q : Subgroup (Equiv.Perm (Fin 3))) :
    Nat.card (MulAction.fixedPoints Q (Fin 3)) = 0 ↔
      ∃ σ ∈ Q, σ ≠ 1 ∧ σ ^ 3 = 1 := by
  refine ⟨fun h0 ↦ ?_, card_fixedPoints_fin3_of_exists_order3⟩
  by_contra hno3
  by_cases h1 : ∀ σ ∈ Q, σ = 1
  · rw [card_fixedPoints_fin3_of_forall_eq_one h1] at h0
    exact absurd h0 (by decide)
  · rw [card_fixedPoints_fin3_of_swap_only hno3 h1] at h0
    exact absurd h0 (by decide)

private lemma card_fixedPoints_fin3_eq_three_iff (Q : Subgroup (Equiv.Perm (Fin 3))) :
    Nat.card (MulAction.fixedPoints Q (Fin 3)) = 3 ↔ ∀ σ ∈ Q, σ = 1 := by
  refine ⟨fun h3 ↦ ?_, card_fixedPoints_fin3_of_forall_eq_one⟩
  by_contra hnot1
  by_cases hex3 : ∃ σ ∈ Q, σ ≠ 1 ∧ σ ^ 3 = 1
  · rw [card_fixedPoints_fin3_of_exists_order3 hex3] at h3
    exact absurd h3 (by decide)
  · rw [card_fixedPoints_fin3_of_swap_only hex3 hnot1] at h3
    exact absurd h3 (by decide)

private lemma card_fixedPoints_fin3_eq_of_iff
    (Q₁ Q₂ : Subgroup (Equiv.Perm (Fin 3)))
    (h3 : (∃ σ ∈ Q₁, σ ≠ 1 ∧ σ ^ 3 = 1) ↔ (∃ σ ∈ Q₂, σ ≠ 1 ∧ σ ^ 3 = 1))
    (h1 : (∀ σ ∈ Q₁, σ = 1) ↔ (∀ σ ∈ Q₂, σ = 1)) :
    Nat.card (MulAction.fixedPoints Q₁ (Fin 3)) =
      Nat.card (MulAction.fixedPoints Q₂ (Fin 3)) := by
  by_cases hex3 : ∃ σ ∈ Q₁, σ ≠ 1 ∧ σ ^ 3 = 1
  · rw [card_fixedPoints_fin3_of_exists_order3 hex3,
      card_fixedPoints_fin3_of_exists_order3 (h3.mp hex3)]
  · by_cases hall1 : ∀ σ ∈ Q₁, σ = 1
    · rw [card_fixedPoints_fin3_of_forall_eq_one hall1,
        card_fixedPoints_fin3_of_forall_eq_one (h1.mp hall1)]
    · rw [card_fixedPoints_fin3_of_swap_only hex3 hall1,
        card_fixedPoints_fin3_of_swap_only (mt h3.mpr hex3) (mt h1.mpr hall1)]

/-! ### Sufficiency of `Nat.Coprime k (Nat.factorial 3)` for `n = 3` -/

private lemma exists_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ {n : ℕ}, 0 < n → ∃ e m : ℕ, n = p ^ e * m ∧ ¬ p ∣ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨k, rfl⟩
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hn
      have hk_lt : k < p * k := (Nat.lt_mul_iff_one_lt_left hk_pos).mpr hp.one_lt
      obtain ⟨e, m, rfl, hm⟩ := ih k hk_lt hk_pos
      exact ⟨e + 1, m, by rw [pow_succ', mul_assoc], hm⟩
    · exact ⟨0, n, by simp, hdvd⟩

private lemma exists_isPGroup_sub_with_image_prime_order
    {G X : Type*} [Group G] [Finite G] (π : G →* Equiv.Perm X)
    (H : Subgroup G) {p : ℕ} (hp : p.Prime)
    {σ : Equiv.Perm X} (hσH : σ ∈ H.map π) (hσ1 : σ ≠ 1) (hσp : σ ^ p = 1) :
    ∃ P : Subgroup G, P ≤ H ∧ IsPGroup p P ∧
      ∃ τ ∈ P.map π, τ ≠ 1 ∧ τ ^ p = 1 := by
  rcases Subgroup.mem_map.mp hσH with ⟨g, hgH, hgπ⟩
  have hord_pos : 0 < orderOf g := IsOfFinOrder.orderOf_pos (isOfFinOrder_of_finite g)
  obtain ⟨e, m, hord_eq, hm_ndvd⟩ := exists_pow_mul_not_dvd hp hord_pos
  let g' : G := g ^ m
  have hg'H : g' ∈ H := H.pow_mem hgH m
  let P : Subgroup G := Subgroup.zpowers g'
  have hPH : P ≤ H := Subgroup.zpowers_le.mpr hg'H
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hdiv : orderOf g / p ^ e = m := by
    rw [hord_eq, Nat.mul_div_cancel_left m hpe_pos]
  have hord_g' : orderOf g' = p ^ e := by
    change orderOf (g ^ m) = p ^ e
    rw [← hdiv]
    exact orderOf_pow_orderOf_div hord_pos.ne' ⟨m, hord_eq⟩
  have hcardP : Nat.card P = p ^ e := by
    rw [Nat.card_zpowers, hord_g']
  have hP_pgrp : IsPGroup p P := IsPGroup.of_card hcardP
  have hτP : π g' ∈ P.map π :=
    Subgroup.mem_map_of_mem π (Subgroup.mem_zpowers g')
  have hτ_eq : π g' = σ ^ m := by
    change π (g ^ m) = σ ^ m
    rw [map_pow, hgπ]
  have hτp : (σ ^ m) ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hσp, one_pow]
  have hτ1 : σ ^ m ≠ 1 := by
    intro hpow1
    have hd1 : orderOf σ ∣ p := orderOf_dvd_of_pow_eq_one hσp
    have hd2 : orderOf σ ∣ m := orderOf_dvd_of_pow_eq_one hpow1
    have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hm_ndvd
    have hord1 : orderOf σ = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2)
    exact hσ1 (orderOf_eq_one_iff.mp hord1)
  exact ⟨P, hPH, hP_pgrp, σ ^ m, hτ_eq ▸ hτP, hτ1, hτp⟩

private abbrev SymTriple (k : ℕ) : Type :=
  Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin k)

private def symSubgroup {k : ℕ} (f : Fin 3 × Fin k ≃ Fin 3 × Fin k) :
    Subgroup (SymTriple k) where
  carrier := { t | equivAction t.1 t.2.1 t.2.2 f = f }
  one_mem' := equivAction_one f
  mul_mem' {s t} hs ht := by
    change equivAction (s.1 * t.1) (s.2.1 * t.2.1) (s.2.2 * t.2.2) f = f
    rw [← equivAction_mul, ht, hs]
  inv_mem' {t} ht := by
    change equivAction t.1⁻¹ t.2.1⁻¹ t.2.2⁻¹ f = f
    have h := congrArg (equivAction t.1⁻¹ t.2.1⁻¹ t.2.2⁻¹) ht.symm
    rwa [equivAction_mul, inv_mul_cancel, inv_mul_cancel, inv_mul_cancel,
      equivAction_one] at h

private def symProjA {k : ℕ} (f : Fin 3 × Fin k ≃ Fin 3 × Fin k) :
    symSubgroup f →* Equiv.Perm (Fin 3) where
  toFun g := g.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

private def symProjB {k : ℕ} (f : Fin 3 × Fin k ≃ Fin 3 × Fin k) :
    symSubgroup f →* Equiv.Perm (Fin 3) where
  toFun g := g.1.2.1
  map_one' := rfl
  map_mul' _ _ := rfl

private def symProjC {k : ℕ} (f : Fin 3 × Fin k ≃ Fin 3 × Fin k) :
    symSubgroup f →* Equiv.Perm (Fin k) where
  toFun g := g.1.2.2
  map_one' := rfl
  map_mul' _ _ := rfl

private def symPermActEquiv {k : ℕ} (f : Fin 3 × Fin k ≃ Fin 3 × Fin k) :
    PermAct (symProjA f) × PermAct (symProjC f) ≃
      PermAct (symProjB f) × PermAct (symProjC f) :=
  (((permActEquiv (symProjA f)).prodCongr (permActEquiv (symProjC f))).trans f).trans
    ((permActEquiv (symProjB f)).prodCongr (permActEquiv (symProjC f))).symm

private lemma symPermActEquiv_smul {k : ℕ} (f : Fin 3 × Fin k ≃ Fin 3 × Fin k)
    (g : symSubgroup f) (x : PermAct (symProjA f) × PermAct (symProjC f)) :
    symPermActEquiv f (g • x) = g • symPermActEquiv f x := by
  rcases x with ⟨⟨a⟩, ⟨c⟩⟩
  have hsym := congrArg (fun e ↦ e (g.1.1 a, g.1.2.2 c)) g.2
  simp only [equivAction_apply, Equiv.symm_apply_apply] at hsym
  refine Prod.ext (congrArg PermAct.ofVal ?_) (congrArg PermAct.ofVal ?_)
  · exact (congrArg Prod.fst hsym).symm
  · exact (congrArg Prod.snd hsym).symm

private lemma card_fixedPoints_sym_eq_of_isPGroup {k : ℕ}
    (f : Fin 3 × Fin k ≃ Fin 3 × Fin k) {p : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k)
    (P : Subgroup (symSubgroup f)) (hP : IsPGroup p P) :
    Nat.card (MulAction.fixedPoints (P.map (symProjA f)) (Fin 3)) =
      Nat.card (MulAction.fixedPoints (P.map (symProjB f)) (Fin 3)) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hprod := card_fixedPoints_congr P (symPermActEquiv f) (symPermActEquiv_smul f)
  rw [card_fixedPoints_prod, card_fixedPoints_prod] at hprod
  have hmod := hP.card_modEq_card_fixedPoints (PermAct (symProjC f))
  have hcardC : Nat.card (PermAct (symProjC f)) = k := by
    rw [Nat.card_congr (permActEquiv (symProjC f)), Nat.card_fin]
  rw [hcardC] at hmod
  have hC_ne : Nat.card (MulAction.fixedPoints P (PermAct (symProjC f))) ≠ 0 := by
    intro h0
    rw [h0] at hmod
    exact hpk (Nat.modEq_zero_iff_dvd.mp hmod)
  have heq_act :
      Nat.card (MulAction.fixedPoints P (PermAct (symProjA f))) =
        Nat.card (MulAction.fixedPoints P (PermAct (symProjB f))) :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hC_ne) hprod
  rwa [card_fixedPoints_permAct, card_fixedPoints_permAct] at heq_act

private lemma not_dvd_two_three_of_coprime_six {k : ℕ}
    (hk : Nat.Coprime k (Nat.factorial 3)) : ¬ 2 ∣ k ∧ ¬ 3 ∣ k := by
  have hprime := coprime_factorial_iff_forall_prime_lt.mp hk
  refine ⟨fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · exact absurd (hprime 2 Nat.prime_two h2) (by decide)
  · exact absurd (hprime 3 Nat.prime_three h3) (by decide)

private lemma exists_order3_iff_of_coprime {k : ℕ}
    (hk : Nat.Coprime k (Nat.factorial 3)) (f : Fin 3 × Fin k ≃ Fin 3 × Fin k)
    (H : Subgroup (symSubgroup f)) :
    (∃ σ ∈ H.map (symProjA f), σ ≠ 1 ∧ σ ^ 3 = 1) ↔
      (∃ σ ∈ H.map (symProjB f), σ ≠ 1 ∧ σ ^ 3 = 1) := by
  obtain ⟨_, h3k⟩ := not_dvd_two_three_of_coprime_six hk
  constructor
  · rintro ⟨σ, hσH, hσ1, hσ3⟩
    obtain ⟨P, hPH, hP3, τ, hτP, hτ1, hτ3⟩ :=
      exists_isPGroup_sub_with_image_prime_order (symProjA f) H Nat.prime_three
        hσH hσ1 hσ3
    have hcard := card_fixedPoints_sym_eq_of_isPGroup f Nat.prime_three h3k P hP3
    have h0A : Nat.card (MulAction.fixedPoints (P.map (symProjA f)) (Fin 3)) = 0 :=
      card_fixedPoints_fin3_of_exists_order3 ⟨τ, hτP, hτ1, hτ3⟩
    have h0B : Nat.card (MulAction.fixedPoints (P.map (symProjB f)) (Fin 3)) = 0 :=
      hcard.symm.trans h0A
    obtain ⟨ρ, hρP, hρ1, hρ3⟩ := (card_fixedPoints_fin3_eq_zero_iff _).mp h0B
    exact ⟨ρ, Subgroup.map_mono hPH hρP, hρ1, hρ3⟩
  · rintro ⟨σ, hσH, hσ1, hσ3⟩
    obtain ⟨P, hPH, hP3, τ, hτP, hτ1, hτ3⟩ :=
      exists_isPGroup_sub_with_image_prime_order (symProjB f) H Nat.prime_three
        hσH hσ1 hσ3
    have hcard := card_fixedPoints_sym_eq_of_isPGroup f Nat.prime_three h3k P hP3
    have h0B : Nat.card (MulAction.fixedPoints (P.map (symProjB f)) (Fin 3)) = 0 :=
      card_fixedPoints_fin3_of_exists_order3 ⟨τ, hτP, hτ1, hτ3⟩
    have h0A : Nat.card (MulAction.fixedPoints (P.map (symProjA f)) (Fin 3)) = 0 :=
      hcard.trans h0B
    obtain ⟨ρ, hρP, hρ1, hρ3⟩ := (card_fixedPoints_fin3_eq_zero_iff _).mp h0A
    exact ⟨ρ, Subgroup.map_mono hPH hρP, hρ1, hρ3⟩

private lemma forall_eq_one_iff_of_coprime {k : ℕ}
    (hk : Nat.Coprime k (Nat.factorial 3)) (f : Fin 3 × Fin k ≃ Fin 3 × Fin k)
    (H : Subgroup (symSubgroup f)) :
    (∀ σ ∈ H.map (symProjA f), σ = 1) ↔ (∀ σ ∈ H.map (symProjB f), σ = 1) := by
  obtain ⟨h2k, h3k⟩ := not_dvd_two_three_of_coprime_six hk
  have step : ∀ (π₁ π₂ : symSubgroup f →* Equiv.Perm (Fin 3)),
      (∀ (p : ℕ), p.Prime → ¬ p ∣ k →
        ∀ (P : Subgroup (symSubgroup f)), IsPGroup p P →
          Nat.card (MulAction.fixedPoints (P.map π₁) (Fin 3)) =
            Nat.card (MulAction.fixedPoints (P.map π₂) (Fin 3))) →
      (∀ σ ∈ H.map π₂, σ = 1) → (∀ σ ∈ H.map π₁, σ = 1) := by
    intro π₁ π₂ hPcard hall2 σ hσH
    rcases perm_fin3_trichotomy σ with rfl | ⟨hσ1, hσ2⟩ | ⟨hσ1, hσ3⟩
    · rfl
    · exfalso
      obtain ⟨P, hPH, hP2, τ, hτP, hτ1, _⟩ :=
        exists_isPGroup_sub_with_image_prime_order π₁ H Nat.prime_two hσH hσ1 hσ2
      have hcard := hPcard 2 Nat.prime_two h2k P hP2
      have h3B : Nat.card (MulAction.fixedPoints (P.map π₂) (Fin 3)) = 3 :=
        card_fixedPoints_fin3_of_forall_eq_one
          (fun ρ hρ ↦ hall2 ρ (Subgroup.map_mono hPH hρ))
      have hallP1 := (card_fixedPoints_fin3_eq_three_iff _).mp (hcard.trans h3B)
      exact hτ1 (hallP1 τ hτP)
    · exfalso
      obtain ⟨P, hPH, hP3, τ, hτP, hτ1, _⟩ :=
        exists_isPGroup_sub_with_image_prime_order π₁ H Nat.prime_three hσH hσ1 hσ3
      have hcard := hPcard 3 Nat.prime_three h3k P hP3
      have h3B : Nat.card (MulAction.fixedPoints (P.map π₂) (Fin 3)) = 3 :=
        card_fixedPoints_fin3_of_forall_eq_one
          (fun ρ hρ ↦ hall2 ρ (Subgroup.map_mono hPH hρ))
      have hallP1 := (card_fixedPoints_fin3_eq_three_iff _).mp (hcard.trans h3B)
      exact hτ1 (hallP1 τ hτP)
  exact ⟨step (symProjB f) (symProjA f)
      (fun _ hp hpk P hP ↦ (card_fixedPoints_sym_eq_of_isPGroup f hp hpk P hP).symm),
    step (symProjA f) (symProjB f)
      (fun _ hp hpk P hP ↦ card_fixedPoints_sym_eq_of_isPGroup f hp hpk P hP)⟩

/-- Whenever `Nat.Coprime k (Nat.factorial 3)`, every bijection
`Fin 3 × Fin k ≃ Fin 3 × Fin k` admits a `Perm (Fin k)`-equivariant quotient
`Fin 3 ≃ Fin 3`. -/
theorem exists_equivariantQuotient_three {k : ℕ}
    (hk : Nat.Coprime k (Nat.factorial 3))
    (f : Fin 3 × Fin k ≃ Fin 3 × Fin k) :
    ∃ q : Fin 3 ≃ Fin 3,
      IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm (Fin k))) f q := by
  have hcard : ∀ H : Subgroup (symSubgroup f),
      Nat.card (MulAction.fixedPoints H (PermAct (symProjA f))) =
        Nat.card (MulAction.fixedPoints H (PermAct (symProjB f))) := by
    intro H
    rw [card_fixedPoints_permAct, card_fixedPoints_permAct]
    exact card_fixedPoints_fin3_eq_of_iff (H.map (symProjA f)) (H.map (symProjB f))
      (exists_order3_iff_of_coprime hk f H) (forall_eq_one_iff_of_coprime hk f H)
  obtain ⟨e, he⟩ := nonempty_mulActionEquiv_of_card_fixedBy_eq hcard
  let q : Fin 3 ≃ Fin 3 :=
    ((permActEquiv (symProjA f)).symm.trans e).trans (permActEquiv (symProjB f))
  refine ⟨q, ?_⟩
  rw [isEquivariantQuotient_iff]
  intro α β γ _ hsym
  let g : symSubgroup f := ⟨(α, β, γ), hsym⟩
  refine Equiv.ext fun a ↦ ?_
  have hsmul := congrArg PermAct.val (he g ⟨α.symm a⟩)
  change (e ⟨α (α.symm a)⟩).val = β (e ⟨α.symm a⟩).val at hsmul
  rw [Equiv.apply_symm_apply] at hsmul
  exact hsmul.symm

/-- Whenever `n ≤ 3` and `Nat.Coprime k n.factorial`, every bijection
`Fin n × Fin k ≃ Fin n × Fin k` admits a `Perm (Fin k)`-equivariant quotient. -/
theorem exists_equivariantQuotient_of_le_three {n k : ℕ} (hn : n ≤ 3)
    (hk : Nat.Coprime k n.factorial)
    (f : Fin n × Fin k ≃ Fin n × Fin k) :
    ∃ q : Fin n ≃ Fin n,
      IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm (Fin k))) f q := by
  interval_cases n
  · refine ⟨Equiv.refl (Fin 0), ?_⟩
    rw [isEquivariantQuotient_iff]
    intro _ _ _ _ _
    ext a
    exact Fin.elim0 a
  · exact exists_equivariantQuotient_one f
  · exact exists_equivariantQuotient_two_of_coprime hk f
  · exact exists_equivariantQuotient_three hk f

/-- For `n ≤ 3`, every bijection `Fin n × Fin k ≃ Fin n × Fin k` admits a
`Perm (Fin k)`-equivariant quotient if and only if `Nat.Coprime k n.factorial`. -/
theorem coprime_factorial_iff_cancelling_of_le_three {n k : ℕ}
    (hn : n ≤ 3) :
    (∀ f : Fin n × Fin k ≃ Fin n × Fin k,
      ∃ q : Fin n ≃ Fin n,
        IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm (Fin k))) f q) ↔
    Nat.Coprime k n.factorial :=
  ⟨coprime_factorial_of_cancelling_card, exists_equivariantQuotient_of_le_three hn⟩

/-! ### Transport of `Perm C`-equivariant quotients across arbitrary bijections -/

private theorem isEquivariantQuotient_top_equivAction_iff {A A' B B' C C' : Type*}
    (eA : A ≃ A') (eB : B ≃ B') (eC : C ≃ C')
    (f : A × C ≃ B × C) (q : A ≃ B) :
    IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm C'))
        (equivAction eA eB eC f) (quotientAction eA eB q) ↔
      IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm C)) f q := by
  rw [isEquivariantQuotient_iff, isEquivariantQuotient_iff]
  constructor
  · intro H α β γ _ hsym
    let α' : Equiv.Perm A' := quotientAction eA eA α
    let β' : Equiv.Perm B' := quotientAction eB eB β
    let γ' : Equiv.Perm C' := quotientAction eC eC γ
    have hsym' : equivAction α' β' γ' (equivAction eA eB eC f) =
        equivAction eA eB eC f := by
      ext ⟨a', c'⟩
      · have ha := congrArg (fun e ↦ (e (eA.symm a', eC.symm c')).1) hsym
        simpa [α', β', γ'] using congrArg eB ha
      · have hc := congrArg (fun e ↦ (e (eA.symm a', eC.symm c')).2) hsym
        simpa [α', β', γ'] using congrArg eC hc
    have hq' := H α' β' γ' (Subgroup.mem_top γ') hsym'
    ext a
    have ha := congrArg (fun e ↦ e (eA a)) hq'
    simpa [α', β'] using congrArg eB.symm ha
  · intro H α' β' γ' _ hsym'
    let α : Equiv.Perm A := quotientAction eA.symm eA.symm α'
    let β : Equiv.Perm B := quotientAction eB.symm eB.symm β'
    let γ : Equiv.Perm C := quotientAction eC.symm eC.symm γ'
    have hsym : equivAction α β γ f = f := by
      ext ⟨a, c⟩
      · have ha := congrArg (fun e ↦ (e (eA a, eC c)).1) hsym'
        simpa [α, β, γ] using congrArg eB.symm ha
      · have hc := congrArg (fun e ↦ (e (eA a, eC c)).2) hsym'
        simpa [α, β, γ] using congrArg eC.symm hc
    have hq := H α β γ (Subgroup.mem_top γ) hsym
    ext a'
    have ha := congrArg (fun e ↦ e (eA.symm a')) hq
    simpa [α, β] using congrArg eB ha

/-! ### John Voight's counterexample (`n = 8`, `k = 11`) -/

private abbrev VoightA : Type := Fin 2 ⊕ Equiv.Perm (Fin 3)

private abbrev VoightB : Type := (Fin 2 × Fin 3) ⊕ Fin 2

private abbrev VoightC : Type := Fin 3 ⊕ (Fin 4 × Fin 2)

private def signPermFun (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 2) :=
  if Equiv.Perm.sign σ = 1 then 1 else Equiv.swap 0 1

private lemma signPermFun_one : signPermFun 1 = 1 := by decide

private lemma signPermFun_mul :
    ∀ σ τ : Equiv.Perm (Fin 3),
      signPermFun (σ * τ) = signPermFun σ * signPermFun τ := by
  decide

private def signPerm : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 2) where
  toFun := signPermFun
  map_one' := signPermFun_one
  map_mul' := signPermFun_mul

private def voightHomA : Equiv.Perm (Fin 3) →* Equiv.Perm VoightA where
  toFun σ := Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.mulLeft σ)
  map_one' := by
    ext (_ | _) <;> simp
  map_mul' σ τ := by
    ext (_ | _) <;> simp [mul_assoc]

private def voightHomB : Equiv.Perm (Fin 3) →* Equiv.Perm VoightB where
  toFun σ := Equiv.sumCongr ((Equiv.refl (Fin 2)).prodCongr σ) (signPerm σ)
  map_one' := by
    ext (⟨_, _⟩ | _) <;> simp [map_one]
  map_mul' σ τ := by
    ext (⟨_, _⟩ | _) <;> simp [map_mul]

private def voightHomC : Equiv.Perm (Fin 3) →* Equiv.Perm VoightC where
  toFun σ := Equiv.sumCongr σ ((Equiv.refl (Fin 4)).prodCongr (signPerm σ))
  map_one' := by
    ext (_ | ⟨_, _⟩) <;> simp [map_one]
  map_mul' σ τ := by
    ext (_ | ⟨_, _⟩) <;> simp [map_mul]

private lemma signPerm_of_order3 :
    ∀ σ : Equiv.Perm (Fin 3), σ ≠ 1 → σ ^ 3 = 1 → signPerm σ = 1 := by
  decide

private lemma signPerm_of_order2_no_fixed :
    ∀ τ : Equiv.Perm (Fin 3), τ ≠ 1 → τ ^ 2 = 1 →
      ∀ y : Fin 2, signPerm τ y ≠ y := by
  decide

private lemma voightHomB_no_global_fixed :
    ∀ b : VoightB, ¬ ∀ g : Equiv.Perm (Fin 3), voightHomB g b = b := by
  decide

private lemma card_fixedPoints_voightC_eq_zero
    {H : Subgroup (Equiv.Perm (Fin 3))}
    (h3 : ∃ σ ∈ H, σ ≠ 1 ∧ σ ^ 3 = 1) (h2 : ∃ τ ∈ H, τ ≠ 1 ∧ τ ^ 2 = 1) :
    Nat.card (MulAction.fixedPoints H (PermAct voightHomC)) = 0 := by
  rw [card_fixedPoints_permAct]
  rcases h3 with ⟨σ, hσH, hσ1, hσ3⟩
  rcases h2 with ⟨τ, hτH, hτ1, hτ2⟩
  have hempty : IsEmpty (MulAction.fixedPoints (H.map voightHomC) VoightC) := by
    refine ⟨fun ⟨z, hz⟩ ↦ ?_⟩
    rcases z with x | ⟨i, y⟩
    · have hx := hz ⟨voightHomC σ, Subgroup.mem_map_of_mem voightHomC hσH⟩
      exact perm_fin3_order3_no_fixed σ hσ1 hσ3 x (Sum.inl.inj hx)
    · have hy := hz ⟨voightHomC τ, Subgroup.mem_map_of_mem voightHomC hτH⟩
      exact signPerm_of_order2_no_fixed τ hτ1 hτ2 y (congrArg Prod.snd (Sum.inr.inj hy))
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

private lemma card_fixedPoints_voightA_of_nontrivial
    {H : Subgroup (Equiv.Perm (Fin 3))} {g₀ : Equiv.Perm (Fin 3)}
    (hg₀H : g₀ ∈ H) (hg₀1 : g₀ ≠ 1) :
    Nat.card (MulAction.fixedPoints H (PermAct voightHomA)) = 2 := by
  rw [card_fixedPoints_permAct]
  have heq : MulAction.fixedPoints (H.map voightHomA) VoightA = Set.range Sum.inl := by
    ext z
    simp only [MulAction.mem_fixedPoints, Set.mem_range]
    constructor
    · intro hz
      rcases z with i | π
      · exact ⟨i, rfl⟩
      · exfalso
        have hfix := hz ⟨voightHomA g₀, Subgroup.mem_map_of_mem voightHomA hg₀H⟩
        have hmul : g₀ * π = π := Sum.inr.inj hfix
        exact hg₀1 (by simpa using congrArg (· * π⁻¹) hmul)
    · rintro ⟨i, rfl⟩ ⟨_, hα⟩
      rcases Subgroup.mem_map.mp hα with ⟨g, _, rfl⟩
      rfl
  rw [heq, Nat.card_congr (Equiv.ofInjective Sum.inl Sum.inl_injective).symm, Nat.card_fin]

private lemma card_fixedPoints_voightB_of_order3_only
    {H : Subgroup (Equiv.Perm (Fin 3))}
    (h3 : ∃ σ ∈ H, σ ≠ 1 ∧ σ ^ 3 = 1) (hno2 : ¬ ∃ τ ∈ H, τ ≠ 1 ∧ τ ^ 2 = 1) :
    Nat.card (MulAction.fixedPoints H (PermAct voightHomB)) = 2 := by
  rw [card_fixedPoints_permAct]
  rcases h3 with ⟨σ, hσH, hσ1, hσ3⟩
  have heq : MulAction.fixedPoints (H.map voightHomB) VoightB = Set.range Sum.inr := by
    ext z
    simp only [MulAction.mem_fixedPoints, Set.mem_range]
    constructor
    · intro hz
      rcases z with ⟨i, x⟩ | y
      · exfalso
        have hfix := hz ⟨voightHomB σ, Subgroup.mem_map_of_mem voightHomB hσH⟩
        exact perm_fin3_order3_no_fixed σ hσ1 hσ3 x (congrArg Prod.snd (Sum.inl.inj hfix))
      · exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩ ⟨_, hβ⟩
      rcases Subgroup.mem_map.mp hβ with ⟨g, hgH, rfl⟩
      rcases perm_fin3_trichotomy g with rfl | ⟨hg1, hg2⟩ | ⟨hg1, hg3⟩
      · rw [Subgroup.mk_smul, map_one, one_smul]
      · exact absurd ⟨g, hgH, hg1, hg2⟩ hno2
      · change Sum.inr (signPerm g y) = Sum.inr y
        rw [signPerm_of_order3 g hg1 hg3]
        rfl
  rw [heq, Nat.card_congr (Equiv.ofInjective Sum.inr Sum.inr_injective).symm, Nat.card_fin]

private lemma card_fixedPoints_voightB_of_swap_only
    {H : Subgroup (Equiv.Perm (Fin 3))}
    (hno3 : ¬ ∃ σ ∈ H, σ ≠ 1 ∧ σ ^ 3 = 1) (h2 : ∃ τ ∈ H, τ ≠ 1 ∧ τ ^ 2 = 1) :
    Nat.card (MulAction.fixedPoints H (PermAct voightHomB)) = 2 := by
  rw [card_fixedPoints_permAct]
  rcases h2 with ⟨τ, hτH, hτ1, hτ2⟩
  obtain ⟨x₀, hx₀, huniq⟩ := perm_fin3_swap_unique_fixed τ hτ1 hτ2
  let emb : Fin 2 → VoightB := fun i ↦ Sum.inl (i, x₀)
  have hemb_inj : Function.Injective emb := fun i₁ i₂ h ↦
    congrArg Prod.fst (Sum.inl.inj h)
  have heq : MulAction.fixedPoints (H.map voightHomB) VoightB = Set.range emb := by
    ext z
    simp only [MulAction.mem_fixedPoints, Set.mem_range]
    constructor
    · intro hz
      have hfixτ := hz ⟨voightHomB τ, Subgroup.mem_map_of_mem voightHomB hτH⟩
      rcases z with ⟨i, x⟩ | y
      · have hx : τ x = x := congrArg Prod.snd (Sum.inl.inj hfixτ)
        exact ⟨i, congrArg (fun t ↦ Sum.inl (i, t)) (huniq x hx).symm⟩
      · exfalso
        exact signPerm_of_order2_no_fixed τ hτ1 hτ2 y (Sum.inr.inj hfixτ)
    · rintro ⟨i, rfl⟩ ⟨_, hβ⟩
      rcases Subgroup.mem_map.mp hβ with ⟨g, hgH, rfl⟩
      rcases subgroup_perm_fin3_eq_one_or_eq_of_no_order3 hno3 hτH hτ1 hτ2 hgH with
        rfl | hgt
      · rw [Subgroup.mk_smul, map_one, one_smul]
      · rw [Subgroup.mk_smul, hgt]
        exact congrArg (fun t ↦ Sum.inl (i, t)) hx₀
  rw [heq, Nat.card_congr (Equiv.ofInjective emb hemb_inj).symm, Nat.card_fin]

private lemma card_fixedPoints_voight_prod_eq
    (H : Subgroup (Equiv.Perm (Fin 3))) :
    Nat.card (MulAction.fixedPoints H (PermAct voightHomA × PermAct voightHomC)) =
      Nat.card (MulAction.fixedPoints H (PermAct voightHomB × PermAct voightHomC)) := by
  rw [card_fixedPoints_prod, card_fixedPoints_prod]
  by_cases h3 : ∃ σ ∈ H, σ ≠ 1 ∧ σ ^ 3 = 1
  · by_cases h2 : ∃ τ ∈ H, τ ≠ 1 ∧ τ ^ 2 = 1
    · rw [card_fixedPoints_voightC_eq_zero h3 h2, mul_zero, mul_zero]
    · rcases h3 with ⟨σ, hσH, hσ1, hσ3⟩
      rw [card_fixedPoints_voightA_of_nontrivial hσH hσ1,
        card_fixedPoints_voightB_of_order3_only ⟨σ, hσH, hσ1, hσ3⟩ h2]
  · by_cases h2 : ∃ τ ∈ H, τ ≠ 1 ∧ τ ^ 2 = 1
    · rcases h2 with ⟨τ, hτH, hτ1, hτ2⟩
      rw [card_fixedPoints_voightA_of_nontrivial hτH hτ1,
        card_fixedPoints_voightB_of_swap_only h3 ⟨τ, hτH, hτ1, hτ2⟩]
    · have hall1 : ∀ g ∈ H, g = 1 := by
        intro g hgH
        rcases perm_fin3_trichotomy g with rfl | ⟨hg1, hg2⟩ | ⟨hg1, hg3⟩
        · rfl
        · exact absurd ⟨g, hgH, hg1, hg2⟩ h2
        · exact absurd ⟨g, hgH, hg1, hg3⟩ h3
      have hunivA : MulAction.fixedPoints (H.map voightHomA) VoightA = Set.univ := by
        ext z
        simp only [MulAction.mem_fixedPoints, Set.mem_univ, iff_true]
        intro ⟨_, hα⟩
        rcases Subgroup.mem_map.mp hα with ⟨g, hgH, rfl⟩
        rw [Subgroup.mk_smul, hall1 g hgH, map_one, one_smul]
      have hunivB : MulAction.fixedPoints (H.map voightHomB) VoightB = Set.univ := by
        ext z
        simp only [MulAction.mem_fixedPoints, Set.mem_univ, iff_true]
        intro ⟨_, hβ⟩
        rcases Subgroup.mem_map.mp hβ with ⟨g, hgH, rfl⟩
        rw [Subgroup.mk_smul, hall1 g hgH, map_one, one_smul]
      have hcardA : Fintype.card VoightA = 8 := by decide
      have hcardB : Fintype.card VoightB = 8 := by decide
      rw [card_fixedPoints_permAct voightHomA, card_fixedPoints_permAct voightHomB,
        hunivA, hunivB,
        Nat.card_congr (Equiv.Set.univ VoightA), Nat.card_congr (Equiv.Set.univ VoightB),
        Nat.card_eq_fintype_card (α := VoightA), Nat.card_eq_fintype_card (α := VoightB),
        hcardA, hcardB]

private theorem exists_voight_core_counterexample :
    ∃ f₀ : VoightA × VoightC ≃ VoightB × VoightC,
      ¬ ∃ q₀ : VoightA ≃ VoightB,
        IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm VoightC)) f₀ q₀ := by
  obtain ⟨fAct, hfAct⟩ :=
    nonempty_mulActionEquiv_of_card_fixedBy_eq card_fixedPoints_voight_prod_eq
  let f₀ : VoightA × VoightC ≃ VoightB × VoightC :=
    (((permActEquiv voightHomA).symm.prodCongr (permActEquiv voightHomC).symm).trans fAct).trans
      ((permActEquiv voightHomB).prodCongr (permActEquiv voightHomC))
  refine ⟨f₀, ?_⟩
  rintro ⟨q₀, hq₀⟩
  rw [isEquivariantQuotient_iff] at hq₀
  have hfix : ∀ g : Equiv.Perm (Fin 3),
      voightHomB g (q₀ (Sum.inl 0)) = q₀ (Sum.inl 0) := by
    intro g
    have hsym : equivAction (voightHomA g) (voightHomB g) (voightHomC g) f₀ = f₀ := by
      refine Equiv.ext fun ⟨a, c⟩ ↦ Prod.ext ?_ ?_
      · have hact := congrArg (fun p ↦ p.1.val) (hfAct g⁻¹ (⟨a⟩, ⟨c⟩))
        change (f₀ (voightHomA g⁻¹ a, voightHomC g⁻¹ c)).1 =
          voightHomB g⁻¹ (f₀ (a, c)).1 at hact
        change voightHomB g (f₀ ((voightHomA g)⁻¹ a, (voightHomC g)⁻¹ c)).1 = (f₀ (a, c)).1
        rw [← map_inv, ← map_inv, hact, ← Equiv.Perm.mul_apply, ← map_mul,
          mul_inv_cancel, map_one, Equiv.Perm.one_apply]
      · have hact := congrArg (fun p ↦ p.2.val) (hfAct g⁻¹ (⟨a⟩, ⟨c⟩))
        change (f₀ (voightHomA g⁻¹ a, voightHomC g⁻¹ c)).2 =
          voightHomC g⁻¹ (f₀ (a, c)).2 at hact
        change voightHomC g (f₀ ((voightHomA g)⁻¹ a, (voightHomC g)⁻¹ c)).2 = (f₀ (a, c)).2
        rw [← map_inv, ← map_inv, hact, ← Equiv.Perm.mul_apply, ← map_mul,
          mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    have hquot := hq₀ (voightHomA g) (voightHomB g) (voightHomC g)
      (Subgroup.mem_top _) hsym
    have heval := congrArg (fun e : VoightA ≃ VoightB ↦ e (Sum.inl 0)) hquot
    simpa [quotientAction_apply, voightHomA] using heval
  exact voightHomB_no_global_fixed (q₀ (Sum.inl 0)) hfix

/-- **John Voight's counterexample (`n = 8, k = 11`)**: although `11` is coprime to `8!`,
there exists a bijection `Fin 8 × Fin 11 ≃ Fin 8 × Fin 11` admitting no
`Perm (Fin 11)`-equivariant quotient `Fin 8 ≃ Fin 8`. -/
theorem exists_not_equivariantQuotient_eight_eleven :
    Nat.Coprime 11 (Nat.factorial 8) ∧
      ∃ f : Fin 8 × Fin 11 ≃ Fin 8 × Fin 11,
        ¬ ∃ q : Fin 8 ≃ Fin 8,
          IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm (Fin 11))) f q := by
  refine ⟨by decide, ?_⟩
  obtain ⟨f₀, hf₀⟩ := exists_voight_core_counterexample
  let eA : VoightA ≃ Fin 8 := Fintype.equivFinOfCardEq (by decide)
  let eB : VoightB ≃ Fin 8 := Fintype.equivFinOfCardEq (by decide)
  let eC : VoightC ≃ Fin 11 := Fintype.equivFinOfCardEq (by decide)
  refine ⟨equivAction eA eB eC f₀, ?_⟩
  rintro ⟨q, hq⟩
  refine hf₀ ⟨quotientAction eA.symm eB.symm q, ?_⟩
  have htr := (isEquivariantQuotient_top_equivAction_iff eA eB eC f₀
    (quotientAction eA.symm eB.symm q)).mp
  refine htr ?_
  have hcancel : quotientAction eA eB (quotientAction eA.symm eB.symm q) = q := by
    ext x
    simp
  rwa [hcancel]

/-- Cardinal formulation of John Voight's counterexample: for any sets `A`, `B`, `C` with
`Nat.card A = 8`, `Nat.card B = 8`, and `Nat.card C = 11`, there exists a bijection
`f : A × C ≃ B × C` with no `Perm C`-equivariant quotient `A ≃ B`. -/
theorem exists_not_equivariantQuotient_of_card_eight_eleven {A B C : Type*}
    (hA : Nat.card A = 8) (hB : Nat.card B = 8) (hC : Nat.card C = 11) :
    ∃ f : A × C ≃ B × C,
      ¬ ∃ q : A ≃ B, IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm C)) f q := by
  have _ : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have _ : Finite B := Nat.finite_of_card_ne_zero (by omega)
  have _ : Finite C := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨_, f₈, hf₈⟩ := exists_not_equivariantQuotient_eight_eleven
  let eA : Fin 8 ≃ A := (Finite.equivFinOfCardEq hA).symm
  let eB : Fin 8 ≃ B := (Finite.equivFinOfCardEq hB).symm
  let eC : Fin 11 ≃ C := (Finite.equivFinOfCardEq hC).symm
  refine ⟨equivAction eA eB eC f₈, ?_⟩
  rintro ⟨q, hq⟩
  refine hf₈ ⟨quotientAction eA.symm eB.symm q, ?_⟩
  have htr := (isEquivariantQuotient_top_equivAction_iff eA eB eC f₈
    (quotientAction eA.symm eB.symm q)).mp
  refine htr ?_
  have hcancel : quotientAction eA eB (quotientAction eA.symm eB.symm q) = q := by
    ext x
    simp
  rwa [hcancel]

/-- The necessary coprimality condition `Nat.Coprime k n.factorial` is not sufficient in
general for `Perm (Fin k)`-equivariant division on `Fin n × Fin k`. -/
theorem not_forall_exists_equivariantQuotient_of_coprime_factorial :
    ¬ ∀ (n k : ℕ), Nat.Coprime k n.factorial →
      ∀ f : Fin n × Fin k ≃ Fin n × Fin k,
        ∃ q : Fin n ≃ Fin n,
          IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm (Fin k))) f q := by
  intro H
  obtain ⟨hcop, f, hf⟩ := exists_not_equivariantQuotient_eight_eleven
  exact hf (H 8 11 hcop f)

end PermActHelpers

end Papers.arxiv_1704_04089
