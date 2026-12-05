module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajeet Bajpai, Peter G. Doyle,
   "Equivariant division", arXiv:1704.04089v1, https://arxiv.org/abs/1704.04089. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_1704_04089.Defs

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.GroupAction.Free

/-!
# Semiregular Subgroups and Regular Representations

This module formalizes Sections 3 and 5 of Bajpai and Doyle,
*Equivariant division* (`arXiv:1704.04089v1`), under standard Lean axioms:

1. Concrete finite counterexamples to finite cancellation (`equi.tex:286-395`):
   the cyclic `Fin n` examples (`2 ≤ n`, including `Fin 2` and `Fin 3`) and
   the Klein 4-group (`Fin 2 × Fin 2`) regular-representation and duplicated-row
   counterexamples.
2. Regular-representation analysis (`equi.tex:564-637`): characterization of
   `⊥`-equivariant quotients of `regRepBijection G` as the row slices `x ↦ x * c`,
   and failure of equivariance under any nontrivial right translation `Equiv.mulRight g`.
3. Semiregular permutations and semiregular subgroups (`equi.tex:396-409`):
   `IsSemiregularPerm`, `IsSemiregularSubgroup`, the equivalence
   `IsSemiregularSubgroup H ↔ IsCancelSMul H C`, and the obstruction
   `not_isFinitelyCancelling_of_isSemiregularSubgroup`, proved via
   `TauCeti`'s orbit decomposition `MulAction.selfEquivOrbitsQuotientProd`.

## Main declarations

- `Papers.arxiv_1704_04089.finAddBijection`,
  `Papers.arxiv_1704_04089.not_isFinitelyCancelling_top_fin`:
  cyclic `Fin n` (`2 ≤ n`) non-cancellation counterexamples.
- `Papers.arxiv_1704_04089.kleinFourSubgroup`,
  `Papers.arxiv_1704_04089.kleinTwoSubgroup`,
  `Papers.arxiv_1704_04089.not_isFinitelyCancelling_kleinFourSubgroup`,
  `Papers.arxiv_1704_04089.not_isFinitelyCancelling_kleinTwoSubgroup`:
  Klein 4-group counterexamples.
- `Papers.arxiv_1704_04089.regRepBijection`,
  `Papers.arxiv_1704_04089.isEquivariantQuotient_bot_regRepBijection_iff`,
  `Papers.arxiv_1704_04089.not_isEquivariantQuotient_of_mulRight_mem`:
  regular-representation classification and right-translation obstruction.
- `Papers.arxiv_1704_04089.IsSemiregularPerm`,
  `Papers.arxiv_1704_04089.IsSemiregularSubgroup`,
  `Papers.arxiv_1704_04089.isSemiregularSubgroup_iff_isCancelSMul`,
  `Papers.arxiv_1704_04089.not_isFinitelyCancelling_of_isSemiregularSubgroup`:
  semiregular characterization and finite cancellation obstruction.

## Source correspondence

- Section 3 (`equi.tex:286-395`): `finAddBijection`, `kleinFourSubgroup`,
  `kleinFourBijection`, `kleinTwoSubgroup`, `kleinTwoBijection`.
- Section 3, Proposition 3 (`equi.tex:396-409`): `IsSemiregularPerm`, `IsSemiregularSubgroup`,
  `not_isFinitelyCancelling_of_isSemiregularSubgroup`.
- Section 5 (`equi.tex:564-637`): `regRepBijection`,
  `eq_rowEquiv_of_isEquivariantQuotient_bot`,
  `not_isEquivariantQuotient_of_mulRight_mem`.
-/

public section

namespace Papers.arxiv_1704_04089

/-! ### Concrete finite counterexamples (Section 3) -/

section FiniteCounterexamples

/-- The cyclic regular-representation bijection `(a, c) ↦ (a + c, c)` on `Fin n × Fin n`. -/
@[expose] def finAddBijection (n : ℕ) : Fin n × Fin n ≃ Fin n × Fin n where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := by
    rcases p with ⟨⟨a, ha⟩, c⟩
    have : NeZero n := ⟨Nat.ne_zero_of_lt ha⟩
    exact Prod.ext (add_sub_cancel_right ⟨a, ha⟩ c) rfl
  right_inv p := by
    rcases p with ⟨⟨a, ha⟩, c⟩
    have : NeZero n := ⟨Nat.ne_zero_of_lt ha⟩
    exact Prod.ext (sub_add_cancel ⟨a, ha⟩ c) rfl

/-- Evaluation rule for `finAddBijection`. -/
@[simp]
theorem finAddBijection_apply (n : ℕ) (a c : Fin n) :
    finAddBijection n (a, c) = (a + c, c) :=
  rfl

/-- Inverse evaluation rule for `finAddBijection`. -/
@[simp]
theorem finAddBijection_symm_apply (n : ℕ) (b c : Fin n) :
    (finAddBijection n).symm (b, c) = (b - c, c) :=
  rfl

/-- `finAddBijection n` is a parallel bijection. -/
theorem finAddBijection_isParallel (n : ℕ) : IsParallel (finAddBijection n) :=
  (isParallel_iff _).mpr fun _ _ ↦ rfl

/-- Shifting both the target `B = Fin n` and the row parameter `C = Fin n` by `+ k`
preserves `finAddBijection n`. -/
theorem equivAction_addRight_finAddBijection (n : ℕ) [NeZero n] (k : Fin n) :
    equivAction (1 : Equiv.Perm (Fin n)) (Equiv.addRight k) (Equiv.addRight k)
      (finAddBijection n) = finAddBijection n := by
  ext ⟨a, c⟩
  · simp [Equiv.Perm.one_def, add_assoc]
  · simp

/-- If `Γ` contains a nonzero translation `Equiv.addRight k`, then `finAddBijection n` admits
no `Γ`-equivariant quotient. -/
theorem finAddBijection_not_isEquivariantQuotient (n : ℕ) [NeZero n]
    {Γ : Subgroup (Equiv.Perm (Fin n))} {k : Fin n} (hk0 : k ≠ 0)
    (hkΓ : Equiv.addRight k ∈ Γ) (h : Fin n ≃ Fin n) :
    ¬ IsEquivariantQuotient Γ (finAddBijection n) h := by
  intro hh
  have hq := (isEquivariantQuotient_iff _ _ _).mp hh 1 (Equiv.addRight k) (Equiv.addRight k)
    hkΓ (equivAction_addRight_finAddBijection n k)
  have h0 := congr_arg (fun e : Fin n ≃ Fin n ↦ e 0) hq
  simp only [quotientAction_apply, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.coe_addRight] at h0
  exact hk0 (add_left_cancel (a := h 0) (by simpa using h0))

/-- For `2 ≤ n`, `finAddBijection n` has no `Perm (Fin n)`-equivariant quotient. -/
theorem finAddBijection_not_isEquivariantQuotient_top (n : ℕ) (hn : 2 ≤ n)
    (h : Fin n ≃ Fin n) :
    ¬ IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm (Fin n))) (finAddBijection n) h := by
  have : NeZero n := ⟨by lia⟩
  have h10 : (1 : Fin n) ≠ 0 := by
    intro h1
    have hv := congr_arg Fin.val h1
    simp [Nat.mod_eq_of_lt hn] at hv
  exact finAddBijection_not_isEquivariantQuotient n h10 (Subgroup.mem_top _) h

/-- For `2 ≤ n`, the full symmetric group on `Fin n` is not finitely cancelling. -/
theorem not_isFinitelyCancelling_top_fin.{u, v} (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsFinitelyCancelling.{u, v} (⊤ : Subgroup (Equiv.Perm (Fin n))) := by
  intro hFC
  have hFC0 : IsFinitelyCancelling.{0, 0} (⊤ : Subgroup (Equiv.Perm (Fin n))) :=
    isFinitelyCancelling_ulift.{u, v, 0, 0, 0} hFC
  obtain ⟨h, hh⟩ := (isFinitelyCancelling_iff _).mp hFC0 (finAddBijection n)
  exact finAddBijection_not_isEquivariantQuotient_top n hn h hh

/-- On `Fin 2`, swapping `0` and `1` equals right addition by `1`. -/
theorem swap_zero_one_eq_addRight :
    Equiv.swap (0 : Fin 2) 1 = Equiv.addRight (1 : Fin 2) := by
  ext x
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- On `Fin 2`, the symmetry `(1, swap 0 1, swap 0 1)` preserves `finAddBijection 2`. -/
theorem equivAction_swap_finAddBijection_two :
    equivAction (1 : Equiv.Perm (Fin 2)) (Equiv.swap 0 1) (Equiv.swap 0 1)
      (finAddBijection 2) = finAddBijection 2 := by
  rw [swap_zero_one_eq_addRight]
  exact equivAction_addRight_finAddBijection 2 1

/-- Explicit `Fin 2` counterexample: `finAddBijection 2` has no `Perm (Fin 2)`-equivariant
quotient. -/
theorem finAddBijection_two_not_isEquivariantQuotient_top (h : Fin 2 ≃ Fin 2) :
    ¬ IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm (Fin 2))) (finAddBijection 2) h :=
  finAddBijection_not_isEquivariantQuotient_top 2 (le_refl 2) h

/-- The full symmetric group on `Fin 2` is not finitely cancelling. -/
theorem not_isFinitelyCancelling_top_finTwo.{u, v} :
    ¬ IsFinitelyCancelling.{u, v} (⊤ : Subgroup (Equiv.Perm (Fin 2))) :=
  not_isFinitelyCancelling_top_fin 2 (le_refl 2)

/-- Explicit `Fin 3` counterexample: `finAddBijection 3` has no `Perm (Fin 3)`-equivariant
quotient. -/
theorem finAddBijection_three_not_isEquivariantQuotient_top (h : Fin 3 ≃ Fin 3) :
    ¬ IsEquivariantQuotient (⊤ : Subgroup (Equiv.Perm (Fin 3))) (finAddBijection 3) h :=
  finAddBijection_not_isEquivariantQuotient_top 3 (by decide) h

/-- The Klein 4-group acting on `Fin 2 × Fin 2` via its regular representation, generated by
`+(1, 0)` and `+(0, 1)`. -/
@[expose] def kleinFourSubgroup : Subgroup (Equiv.Perm (Fin 2 × Fin 2)) :=
  Subgroup.closure {Equiv.addRight (1, 0), Equiv.addRight (0, 1)}

/-- Definitional characterization of `kleinFourSubgroup`. -/
theorem kleinFourSubgroup_def :
    kleinFourSubgroup = Subgroup.closure {Equiv.addRight (1, 0), Equiv.addRight (0, 1)} :=
  rfl

/-- The two-element subgroup of `kleinFourSubgroup` generated by `+(1, 0)`. -/
@[expose] def kleinTwoSubgroup : Subgroup (Equiv.Perm (Fin 2 × Fin 2)) :=
  Subgroup.closure {Equiv.addRight (1, 0)}

/-- Definitional characterization of `kleinTwoSubgroup`. -/
theorem kleinTwoSubgroup_def :
    kleinTwoSubgroup = Subgroup.closure {Equiv.addRight (1, 0)} :=
  rfl

/-- `Equiv.addRight (1, 0)` lies in `kleinTwoSubgroup`. -/
theorem addRight_one_zero_mem_kleinTwoSubgroup :
    Equiv.addRight ((1, 0) : Fin 2 × Fin 2) ∈ kleinTwoSubgroup :=
  Subgroup.subset_closure (Set.mem_singleton _)

/-- `Equiv.addRight (1, 0)` lies in `kleinFourSubgroup`. -/
theorem addRight_one_zero_mem_kleinFourSubgroup :
    Equiv.addRight ((1, 0) : Fin 2 × Fin 2) ∈ kleinFourSubgroup :=
  Subgroup.subset_closure (by simp)

/-- `Equiv.addRight (0, 1)` lies in `kleinFourSubgroup`. -/
theorem addRight_zero_one_mem_kleinFourSubgroup :
    Equiv.addRight ((0, 1) : Fin 2 × Fin 2) ∈ kleinFourSubgroup :=
  Subgroup.subset_closure (by simp)

/-- `kleinTwoSubgroup` is a subgroup of `kleinFourSubgroup`. -/
theorem kleinTwoSubgroup_le_kleinFourSubgroup : kleinTwoSubgroup ≤ kleinFourSubgroup := by
  rw [kleinTwoSubgroup_def, kleinFourSubgroup_def]
  exact Subgroup.closure_mono (by simp)

/-- The `4 × 4` regular-representation bijection `(x, y) ↦ (x + y, y)` for `C₂ × C₂`. -/
@[expose] def kleinFourBijection :
    (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2) where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := Prod.ext (add_sub_cancel_right p.1 p.2) rfl
  right_inv p := Prod.ext (sub_add_cancel p.1 p.2) rfl

/-- Evaluation rule for `kleinFourBijection`. -/
@[simp]
theorem kleinFourBijection_apply (x y : Fin 2 × Fin 2) :
    kleinFourBijection (x, y) = (x + y, y) :=
  rfl

/-- Inverse evaluation rule for `kleinFourBijection`. -/
@[simp]
theorem kleinFourBijection_symm_apply (x y : Fin 2 × Fin 2) :
    kleinFourBijection.symm (x, y) = (x - y, y) :=
  rfl

/-- `kleinFourBijection` is a parallel bijection. -/
theorem kleinFourBijection_isParallel : IsParallel kleinFourBijection :=
  (isParallel_iff _).mpr fun _ _ ↦ rfl

/-- Right translation on both `B` and `C` preserves `kleinFourBijection`. -/
theorem equivAction_addRight_kleinFourBijection (k : Fin 2 × Fin 2) :
    equivAction (1 : Equiv.Perm (Fin 2 × Fin 2)) (Equiv.addRight k) (Equiv.addRight k)
      kleinFourBijection = kleinFourBijection := by
  ext ⟨x, y⟩
  · simp [Equiv.Perm.one_def, add_assoc]
  · simp [Equiv.Perm.one_def, add_assoc]
  · simp
  · simp

/-- `kleinFourBijection` admits no `kleinFourSubgroup`-equivariant quotient. -/
theorem kleinFourBijection_not_isEquivariantQuotient
    (h : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2) :
    ¬ IsEquivariantQuotient kleinFourSubgroup kleinFourBijection h := by
  intro hh
  have hq := (isEquivariantQuotient_iff _ _ _).mp hh 1 (Equiv.addRight (1, 0))
    (Equiv.addRight (1, 0)) addRight_one_zero_mem_kleinFourSubgroup
    (equivAction_addRight_kleinFourBijection (1, 0))
  have h0 := congr_arg (fun e : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 ↦ e (0, 0)) hq
  simp only [quotientAction_apply, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.coe_addRight] at h0
  have h10 : ((1, 0) : Fin 2 × Fin 2) = (0, 0) :=
    add_left_cancel (a := h (0, 0)) (by simp [h0])
  have hf : (1 : Fin 2) = 0 := congr_arg Prod.fst h10
  exact absurd hf (by decide)

/-- The Klein 4-group on `Fin 2 × Fin 2` is not finitely cancelling. -/
theorem not_isFinitelyCancelling_kleinFourSubgroup.{u, v} :
    ¬ IsFinitelyCancelling.{u, v} kleinFourSubgroup := by
  intro hFC
  have hFC0 : IsFinitelyCancelling.{0, 0} kleinFourSubgroup :=
    isFinitelyCancelling_ulift.{u, v, 0, 0, 0} hFC
  obtain ⟨h, hh⟩ := (isFinitelyCancelling_iff _).mp hFC0 kleinFourBijection
  exact kleinFourBijection_not_isEquivariantQuotient h hh

/-- The `4 × 2` duplicated-row bijection `(a, (c₁, c₂)) ↦ (a + c₁, (c₁, c₂))` for the
two-element subgroup `kleinTwoSubgroup`. -/
@[expose] def kleinTwoBijection :
    Fin 2 × (Fin 2 × Fin 2) ≃ Fin 2 × (Fin 2 × Fin 2) where
  toFun p := (p.1 + p.2.1, p.2)
  invFun p := (p.1 - p.2.1, p.2)
  left_inv p := Prod.ext (add_sub_cancel_right p.1 p.2.1) rfl
  right_inv p := Prod.ext (sub_add_cancel p.1 p.2.1) rfl

/-- Evaluation rule for `kleinTwoBijection`. -/
@[simp]
theorem kleinTwoBijection_apply (a : Fin 2) (c : Fin 2 × Fin 2) :
    kleinTwoBijection (a, c) = (a + c.1, c) :=
  rfl

/-- Inverse evaluation rule for `kleinTwoBijection`. -/
@[simp]
theorem kleinTwoBijection_symm_apply (b : Fin 2) (c : Fin 2 × Fin 2) :
    kleinTwoBijection.symm (b, c) = (b - c.1, c) :=
  rfl

/-- `kleinTwoBijection` is a parallel bijection. -/
theorem kleinTwoBijection_isParallel : IsParallel kleinTwoBijection :=
  (isParallel_iff _).mpr fun _ _ ↦ rfl

/-- The symmetry `(1, addRight 1, addRight (1, 0))` preserves `kleinTwoBijection`. -/
theorem equivAction_kleinTwoBijection :
    equivAction (1 : Equiv.Perm (Fin 2)) (Equiv.addRight (1 : Fin 2))
      (Equiv.addRight ((1, 0) : Fin 2 × Fin 2)) kleinTwoBijection = kleinTwoBijection := by
  ext ⟨a, ⟨c₁, c₂⟩⟩
  · simp [Equiv.Perm.one_def, add_assoc]
  · simp
  · simp

/-- `kleinTwoBijection` admits no `kleinTwoSubgroup`-equivariant quotient. -/
theorem kleinTwoBijection_not_isEquivariantQuotient (h : Fin 2 ≃ Fin 2) :
    ¬ IsEquivariantQuotient kleinTwoSubgroup kleinTwoBijection h := by
  intro hh
  have hq := (isEquivariantQuotient_iff _ _ _).mp hh 1 (Equiv.addRight (1 : Fin 2))
    (Equiv.addRight ((1, 0) : Fin 2 × Fin 2)) addRight_one_zero_mem_kleinTwoSubgroup
    equivAction_kleinTwoBijection
  have h0 := congr_arg (fun e : Fin 2 ≃ Fin 2 ↦ e 0) hq
  simp only [quotientAction_apply, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.coe_addRight] at h0
  have h10 : (1 : Fin 2) = 0 := add_left_cancel (a := h 0) (by simp [h0])
  exact absurd h10 (by decide)

/-- The two-element subgroup `kleinTwoSubgroup` is not finitely cancelling. -/
theorem not_isFinitelyCancelling_kleinTwoSubgroup.{u, v} :
    ¬ IsFinitelyCancelling.{u, v} kleinTwoSubgroup := by
  intro hFC
  have hFC0 : IsFinitelyCancelling.{0, 0} kleinTwoSubgroup :=
    isFinitelyCancelling_ulift.{u, v, 0, 0, 0} hFC
  obtain ⟨h, hh⟩ := (isFinitelyCancelling_iff _).mp hFC0 kleinTwoBijection
  exact kleinTwoBijection_not_isEquivariantQuotient h hh

end FiniteCounterexamples

/-! ### Regular representation analysis (Section 5) -/

section RegularRepresentation

/-- Every row slice of a parallel bijection is a `⊥`-equivariant quotient. -/
theorem IsParallel.isEquivariantQuotient_bot_rowEquiv {A B C : Type*}
    {f : A × C ≃ B × C} (hf : IsParallel f) (c : C) :
    IsEquivariantQuotient (⊥ : Subgroup (Equiv.Perm C)) f (rowEquiv f hf c) := by
  rw [isEquivariantQuotient_iff]
  intro α β γ hγ hsym
  rw [Subgroup.mem_bot] at hγ
  subst hγ
  ext a
  have ha := congr_arg (fun e : A × C ≃ B × C ↦ (e (a, c)).1) hsym
  simpa [Equiv.Perm.one_def] using ha

/-- The regular-representation bijection `(x, y) ↦ (x * y, y)` for a group `G`. -/
@[expose] def regRepBijection (G : Type*) [Group G] : G × G ≃ G × G where
  toFun p := (p.1 * p.2, p.2)
  invFun p := (p.1 * p.2⁻¹, p.2)
  left_inv p := Prod.ext (mul_inv_cancel_right p.1 p.2) rfl
  right_inv p := Prod.ext (inv_mul_cancel_right p.1 p.2) rfl

/-- Evaluation rule for `regRepBijection`. -/
@[simp]
theorem regRepBijection_apply (G : Type*) [Group G] (x y : G) :
    regRepBijection G (x, y) = (x * y, y) :=
  rfl

/-- Inverse evaluation rule for `regRepBijection`. -/
@[simp]
theorem regRepBijection_symm_apply (G : Type*) [Group G] (x y : G) :
    (regRepBijection G).symm (x, y) = (x * y⁻¹, y) :=
  rfl

/-- `regRepBijection G` is a parallel bijection. -/
theorem regRepBijection_isParallel (G : Type*) [Group G] :
    IsParallel (regRepBijection G) :=
  (isParallel_iff _).mpr fun _ _ ↦ rfl

/-- The `c`-row slice of `regRepBijection G` is right multiplication by `c`. -/
theorem rowEquiv_regRepBijection (G : Type*) [Group G] (c : G) :
    rowEquiv (regRepBijection G) (regRepBijection_isParallel G) c = Equiv.mulRight c := by
  ext x
  simp

/-- Left multiplication by `g` on both `A = G` and `B = G` (with trivial action on `C = G`)
preserves `regRepBijection G`. -/
theorem equivAction_mulLeft_regRepBijection (G : Type*) [Group G] (g : G) :
    equivAction (Equiv.mulLeft g) (Equiv.mulLeft g) (Equiv.refl G) (regRepBijection G) =
      regRepBijection G := by
  ext ⟨x, y⟩
  · simp [mul_assoc]
  · simp

/-- Any `⊥`-equivariant quotient `h` of `regRepBijection G` agrees with the row slice at
`h 1`. -/
theorem eq_rowEquiv_of_isEquivariantQuotient_bot {G : Type*} [Group G] {h : G ≃ G}
    (hh : IsEquivariantQuotient (⊥ : Subgroup (Equiv.Perm G)) (regRepBijection G) h) :
    h = rowEquiv (regRepBijection G) (regRepBijection_isParallel G) (h 1) := by
  ext g
  have hsym := equivAction_mulLeft_regRepBijection G g
  have hq := (isEquivariantQuotient_iff _ _ _).mp hh (Equiv.mulLeft g) (Equiv.mulLeft g) 1
    (Subgroup.one_mem _) hsym
  have hg := congr_arg (fun e : G ≃ G ↦ e g) hq
  simp only [quotientAction_apply, Equiv.coe_mulLeft, Equiv.mulLeft_symm_apply,
    inv_mul_cancel] at hg
  simpa [rowEquiv_apply, rowMap_apply, regRepBijection_apply] using hg.symm

/-- Pointwise form of `eq_rowEquiv_of_isEquivariantQuotient_bot`: `h x = x * h 1`. -/
theorem apply_eq_mul_one_of_isEquivariantQuotient_bot {G : Type*} [Group G] {h : G ≃ G}
    (hh : IsEquivariantQuotient (⊥ : Subgroup (Equiv.Perm G)) (regRepBijection G) h)
    (x : G) :
    h x = x * h 1 := by
  have heq := congr_arg (fun e : G ≃ G ↦ e x)
    (eq_rowEquiv_of_isEquivariantQuotient_bot hh)
  simpa [rowEquiv_regRepBijection] using heq

/-- Every row slice of `regRepBijection G` is a `⊥`-equivariant quotient. -/
theorem regRepBijection_rowEquiv_isEquivariantQuotient_bot (G : Type*) [Group G] (c : G) :
    IsEquivariantQuotient (⊥ : Subgroup (Equiv.Perm G)) (regRepBijection G)
      (rowEquiv (regRepBijection G) (regRepBijection_isParallel G) c) :=
  (regRepBijection_isParallel G).isEquivariantQuotient_bot_rowEquiv c

/-- A bijection `h : G ≃ G` is a `⊥`-equivariant quotient of `regRepBijection G` iff it is
one of the row slices `rowEquiv (regRepBijection G) _ c`. -/
theorem isEquivariantQuotient_bot_regRepBijection_iff {G : Type*} [Group G] (h : G ≃ G) :
    IsEquivariantQuotient (⊥ : Subgroup (Equiv.Perm G)) (regRepBijection G) h ↔
      ∃ c : G, h = rowEquiv (regRepBijection G) (regRepBijection_isParallel G) c :=
  ⟨fun hh ↦ ⟨h 1, eq_rowEquiv_of_isEquivariantQuotient_bot hh⟩,
    fun ⟨c, hc⟩ ↦ hc ▸ regRepBijection_rowEquiv_isEquivariantQuotient_bot G c⟩

/-- Right multiplication by `g` on both `B = G` and `C = G` preserves `regRepBijection G`. -/
theorem equivAction_mulRight_regRepBijection (G : Type*) [Group G] (g : G) :
    equivAction (1 : Equiv.Perm G) (Equiv.mulRight g) (Equiv.mulRight g)
      (regRepBijection G) = regRepBijection G := by
  ext ⟨x, y⟩
  · simp [Equiv.Perm.one_def, mul_assoc]
  · simp

/-- If `Γ ≤ Perm G` contains a nontrivial right translation `Equiv.mulRight g`, then
`regRepBijection G` has no `Γ`-equivariant quotient. -/
theorem not_isEquivariantQuotient_of_mulRight_mem {G : Type*} [Group G]
    {Γ : Subgroup (Equiv.Perm G)} {g : G} (hg1 : g ≠ 1) (hgΓ : Equiv.mulRight g ∈ Γ)
    (h : G ≃ G) :
    ¬ IsEquivariantQuotient Γ (regRepBijection G) h := by
  intro hh
  have hq := (isEquivariantQuotient_iff _ _ _).mp hh 1 (Equiv.mulRight g) (Equiv.mulRight g)
    hgΓ (equivAction_mulRight_regRepBijection G g)
  have h1 := congr_arg (fun e : G ≃ G ↦ e 1) hq
  simp only [quotientAction_apply, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.coe_mulRight] at h1
  exact hg1 (mul_left_cancel (a := h 1) (by simpa using h1))

/-- If `Γ ≤ Perm G` contains a nontrivial right translation, then `Γ` is not fully
cancelling at universes `max u w, max v w`. -/
theorem not_isFullyCancelling_of_mulRight_mem.{u, v, w} {G : Type w} [Group G]
    {Γ : Subgroup (Equiv.Perm G)} {g : G} (hg1 : g ≠ 1) (hgΓ : Equiv.mulRight g ∈ Γ) :
    ¬ IsFullyCancelling.{max u w, max v w} Γ := by
  intro hFull
  let eA : G ≃ ULift.{u, w} G := Equiv.ulift.symm
  let eB : G ≃ ULift.{v, w} G := Equiv.ulift.symm
  obtain ⟨q, hq⟩ := (isFullyCancelling_iff _).mp hFull
    (equivAction eA eB (Equiv.refl G) (regRepBijection G))
  have heq : quotientAction eA eB (quotientAction eA.symm eB.symm q) = q := by
    ext x
    simp
  have htr := (isEquivariantQuotient_equivAction_iff Γ eA eB (regRepBijection G)
    (quotientAction eA.symm eB.symm q)).mp (by rwa [heq])
  exact not_isEquivariantQuotient_of_mulRight_mem hg1 hgΓ _ htr

/-- If `G` is finite and `Γ ≤ Perm G` contains a nontrivial right translation, then `Γ` is
not finitely cancelling. -/
theorem not_isFinitelyCancelling_of_mulRight_mem.{u, v, w} {G : Type w} [Group G]
    [Finite G] {Γ : Subgroup (Equiv.Perm G)} {g : G} (hg1 : g ≠ 1)
    (hgΓ : Equiv.mulRight g ∈ Γ) :
    ¬ IsFinitelyCancelling.{u, v} Γ := by
  intro hFC
  have hFCw : IsFinitelyCancelling.{w, w} Γ :=
    isFinitelyCancelling_ulift.{u, v, w, w, w} hFC
  obtain ⟨h, hh⟩ := (isFinitelyCancelling_iff _).mp hFCw (regRepBijection G)
  exact not_isEquivariantQuotient_of_mulRight_mem hg1 hgΓ h hh

/-- Parallel bijection `(x, c) ↦ (x * φ c, c)` twisted by a group-valued map `φ : C → G`. -/
@[expose] def mulRightTwistEquiv {G C : Type*} [Group G] (φ : C → G) : G × C ≃ G × C where
  toFun p := (p.1 * φ p.2, p.2)
  invFun p := (p.1 * (φ p.2)⁻¹, p.2)
  left_inv p := Prod.ext (mul_inv_cancel_right p.1 (φ p.2)) rfl
  right_inv p := Prod.ext (inv_mul_cancel_right p.1 (φ p.2)) rfl

/-- Evaluation rule for `mulRightTwistEquiv`. -/
@[simp]
theorem mulRightTwistEquiv_apply {G C : Type*} [Group G] (φ : C → G) (x : G) (c : C) :
    mulRightTwistEquiv φ (x, c) = (x * φ c, c) :=
  rfl

/-- Inverse evaluation rule for `mulRightTwistEquiv`. -/
@[simp]
theorem mulRightTwistEquiv_symm_apply {G C : Type*} [Group G] (φ : C → G)
    (x : G) (c : C) :
    (mulRightTwistEquiv φ).symm (x, c) = (x * (φ c)⁻¹, c) :=
  rfl

/-- `mulRightTwistEquiv φ` is a parallel bijection. -/
theorem mulRightTwistEquiv_isParallel {G C : Type*} [Group G] (φ : C → G) :
    IsParallel (mulRightTwistEquiv φ) :=
  (isParallel_iff _).mpr fun _ _ ↦ rfl

/-- If `γ : Perm C` shifts the values of `φ` on the right by `g`, then
`(1, Equiv.mulRight g, γ)` preserves `mulRightTwistEquiv φ`. -/
theorem equivAction_mulRightTwistEquiv {G C : Type*} [Group G] (φ : C → G)
    (γ : Equiv.Perm C) (g : G) (hφ : ∀ c : C, φ (γ c) = φ c * g) :
    equivAction (1 : Equiv.Perm G) (Equiv.mulRight g) γ (mulRightTwistEquiv φ) =
      mulRightTwistEquiv φ := by
  ext ⟨x, c⟩
  · have hsym : φ (γ.symm c) = φ c * g⁻¹ := by
      have h1 := hφ (γ.symm c)
      rw [γ.apply_symm_apply] at h1
      exact eq_mul_inv_of_mul_eq h1.symm
    simp [Equiv.Perm.one_def, hsym, mul_assoc]
  · simp

/-- If `γ ∈ Γ` shifts `φ` on the right by `g ≠ 1`, then `mulRightTwistEquiv φ` admits no
`Γ`-equivariant quotient. -/
theorem not_isEquivariantQuotient_mulRightTwistEquiv {G C : Type*} [Group G]
    {Γ : Subgroup (Equiv.Perm C)} (φ : C → G) (γ : Equiv.Perm C) (g : G)
    (hg1 : g ≠ 1) (hγΓ : γ ∈ Γ) (hφ : ∀ c : C, φ (γ c) = φ c * g) (h : G ≃ G) :
    ¬ IsEquivariantQuotient Γ (mulRightTwistEquiv φ) h := by
  intro hh
  have hq := (isEquivariantQuotient_iff _ _ _).mp hh 1 (Equiv.mulRight g) γ hγΓ
    (equivAction_mulRightTwistEquiv φ γ g hφ)
  have h1 := congr_arg (fun e : G ≃ G ↦ e 1) hq
  simp only [quotientAction_apply, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.coe_mulRight] at h1
  exact hg1 (mul_left_cancel (a := h 1) (by simpa using h1))

end RegularRepresentation

/-! ### Semiregular permutations and subgroups -/

section Semiregular

/-- A permutation `γ : Perm C` is *semiregular* if it is nontrivial and all of its cycles
(minimal periods) have the same length. -/
def IsSemiregularPerm {C : Type*} (γ : Equiv.Perm C) : Prop :=
  γ ≠ 1 ∧ ∀ c₁ c₂ : C, Function.minimalPeriod γ c₁ = Function.minimalPeriod γ c₂

/-- Unfolding lemma for `IsSemiregularPerm`. -/
theorem isSemiregularPerm_iff {C : Type*} (γ : Equiv.Perm C) :
    IsSemiregularPerm γ ↔
      γ ≠ 1 ∧ ∀ c₁ c₂ : C, Function.minimalPeriod γ c₁ = Function.minimalPeriod γ c₂ :=
  Iff.rfl

/-- A semiregular permutation is not the identity. -/
theorem IsSemiregularPerm.ne_one {C : Type*} {γ : Equiv.Perm C}
    (h : IsSemiregularPerm γ) : γ ≠ 1 :=
  h.1

/-- Any two points have the same minimal period under a semiregular permutation. -/
theorem IsSemiregularPerm.minimalPeriod_eq {C : Type*} {γ : Equiv.Perm C}
    (h : IsSemiregularPerm γ) (c₁ c₂ : C) :
    Function.minimalPeriod γ c₁ = Function.minimalPeriod γ c₂ :=
  h.2 c₁ c₂

/-- A semiregular permutation has no fixed points. -/
theorem IsSemiregularPerm.apply_ne {C : Type*} {γ : Equiv.Perm C}
    (h : IsSemiregularPerm γ) (c : C) : γ c ≠ c := by
  intro hc
  have hper : Function.minimalPeriod γ c = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hc
  apply h.ne_one
  ext c'
  have hc' : Function.minimalPeriod γ c' = 1 := (h.minimalPeriod_eq c' c).trans hper
  exact Function.minimalPeriod_eq_one_iff_isFixedPt.mp hc'

/-- For a semiregular permutation, the minimal period at every point equals `orderOf γ`. -/
theorem IsSemiregularPerm.minimalPeriod_eq_orderOf {C : Type*} {γ : Equiv.Perm C}
    (h : IsSemiregularPerm γ) (c : C) :
    Function.minimalPeriod (γ : C → C) c = orderOf γ := by
  apply Nat.dvd_antisymm
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    change (γ : C → C)^[orderOf γ] c = c
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
  · rw [orderOf_dvd_iff_pow_eq_one]
    ext c'
    have hdvd : Function.minimalPeriod (γ : C → C) c' ∣
        Function.minimalPeriod (γ : C → C) c := by
      rw [h.minimalPeriod_eq c' c]
    have hp := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hdvd
    simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using hp

/-- A permutation is semiregular iff it is nontrivial and every point has minimal period
`orderOf γ`. -/
theorem isSemiregularPerm_iff_minimalPeriod_eq_orderOf {C : Type*} (γ : Equiv.Perm C) :
    IsSemiregularPerm γ ↔ γ ≠ 1 ∧ ∀ c : C, Function.minimalPeriod (γ : C → C) c = orderOf γ :=
  ⟨fun h ↦ ⟨h.ne_one, h.minimalPeriod_eq_orderOf⟩,
    fun ⟨h1, hp⟩ ↦ ⟨h1, fun c₁ c₂ ↦ (hp c₁).trans (hp c₂).symm⟩⟩

/-- A subgroup `H ≤ Perm C` is *semiregular* if every nontrivial element of `H` is
semiregular. -/
def IsSemiregularSubgroup {C : Type*} (H : Subgroup (Equiv.Perm C)) : Prop :=
  ∀ g ∈ H, g ≠ 1 → IsSemiregularPerm g

/-- Unfolding lemma for `IsSemiregularSubgroup`. -/
theorem isSemiregularSubgroup_iff {C : Type*} (H : Subgroup (Equiv.Perm C)) :
    IsSemiregularSubgroup H ↔ ∀ g ∈ H, g ≠ 1 → IsSemiregularPerm g :=
  Iff.rfl

/-- Subgroups of a semiregular subgroup are semiregular. -/
theorem IsSemiregularSubgroup.mono {C : Type*} {H₁ H₂ : Subgroup (Equiv.Perm C)}
    (hH : H₁ ≤ H₂) (h : IsSemiregularSubgroup H₂) : IsSemiregularSubgroup H₁ :=
  fun g hg hne ↦ h g (hH hg) hne

/-- A subgroup `H ≤ Perm C` is semiregular iff its natural action on `C` is free
(`IsCancelSMul H C`). -/
theorem isSemiregularSubgroup_iff_isCancelSMul {C : Type*}
    {H : Subgroup (Equiv.Perm C)} :
    IsSemiregularSubgroup H ↔ IsCancelSMul H C := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  constructor
  · intro hH g c hg
    by_contra hg1
    have hcoe : (g : Equiv.Perm C) ≠ 1 := fun h ↦ hg1 (Subtype.ext h)
    exact (hH g g.2 hcoe).apply_ne c hg
  · intro hfree g hg hne
    refine ⟨hne, fun c₁ c₂ ↦ ?_⟩
    have hper : ∀ c : C, Function.minimalPeriod (g : C → C) c = orderOf g := by
      intro c
      apply Nat.dvd_antisymm
      · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
        change (g : C → C)^[orderOf g] c = c
        rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
      · rw [orderOf_dvd_iff_pow_eq_one]
        have hpow : (⟨g ^ Function.minimalPeriod (g : C → C) c,
            H.pow_mem hg _⟩ : H) • c = c := by
          change (g ^ Function.minimalPeriod (g : C → C) c) c = c
          rw [Equiv.Perm.coe_pow]
          exact Function.iterate_minimalPeriod
        exact congr_arg Subtype.val (hfree _ c hpow)
    rw [hper c₁, hper c₂]

/-- The cyclic subgroup generated by a semiregular permutation is semiregular. -/
theorem isSemiregularSubgroup_zpowers {C : Type*} {γ : Equiv.Perm C}
    (hγ : IsSemiregularPerm γ) :
    IsSemiregularSubgroup (Subgroup.zpowers γ) := by
  rw [isSemiregularSubgroup_iff_isCancelSMul, isCancelSMul_iff_eq_one_of_smul_eq]
  intro g c hgc
  rcases g with ⟨_, k, rfl⟩
  have hfix : (γ ^ k) c = c := hgc
  have hpow : γ ^ k = 1 := by
    have hm : (γ ^ k.natAbs) c = c := by
      cases k with
      | ofNat n => simpa [zpow_natCast] using hfix
      | negSucc n =>
        have hinv : ((γ ^ (n + 1))⁻¹) c = c := by simpa [zpow_negSucc] using hfix
        simpa [Int.natAbs_negSucc] using (congr_arg (γ ^ (n + 1)) hinv).symm
    have hper : Function.IsPeriodicPt (γ : C → C) k.natAbs c := by
      simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using hm
    have hord : orderOf γ ∣ k.natAbs := by
      rw [← hγ.minimalPeriod_eq_orderOf c]
      exact hper.minimalPeriod_dvd
    rw [orderOf_dvd_iff_pow_eq_one] at hord
    cases k with
    | ofNat n => simpa [zpow_natCast] using hord
    | negSucc n =>
      have h1 : γ ^ (n + 1) = 1 := by simpa [Int.natAbs_negSucc] using hord
      simp [zpow_negSucc, h1]
  exact Subtype.ext hpow

/-- The regular representation of any group `G` by left translations forms a semiregular
subgroup of `Perm G`. -/
theorem isSemiregularSubgroup_range_mulLeft (G : Type*) [Group G] :
    IsSemiregularSubgroup (MonoidHom.range (MulAction.toPermHom G G)) := by
  rw [isSemiregularSubgroup_iff_isCancelSMul, isCancelSMul_iff_eq_one_of_smul_eq]
  intro g x hxg
  rcases g with ⟨_, y, rfl⟩
  have hyx : y * x = x := hxg
  have hy1 : y = 1 := mul_right_cancel (b := x) (by simpa using hyx)
  ext z
  simp [hy1]

/-- No permutation subgroup `Γ ≤ Equiv.Perm C` on a finite type `C` containing a nontrivial
semiregular subgroup `H` is finitely cancelling. -/
theorem not_isFinitelyCancelling_of_isSemiregularSubgroup.{u, v, w} {C : Type w} [Finite C]
    {Γ H : Subgroup (Equiv.Perm C)} (hH_ne : H ≠ ⊥) (hH_le : H ≤ Γ)
    (hH_semi : IsSemiregularSubgroup H) :
    ¬ IsFinitelyCancelling.{u, v} Γ := by
  intro hFC
  have hcancel : IsCancelSMul H C := isSemiregularSubgroup_iff_isCancelSMul.mp hH_semi
  obtain ⟨g, hgH, hg1⟩ : ∃ g ∈ H, g ≠ 1 := by
    by_contra! hbot
    exact hH_ne (H.eq_bot_iff_forall.mpr hbot)
  let gH : H := ⟨g, hgH⟩
  have hgH1 : gH ≠ 1 := fun h ↦ hg1 (congr_arg Subtype.val h)
  let e : C ≃ MulAction.orbitRel.Quotient H C × H :=
    MulAction.selfEquivOrbitsQuotientProd (G := H) (X := C) IsCancelSMul.stabilizer_eq_bot
  let φ : C → H := fun c ↦ (e c).2⁻¹
  have he_smul : ∀ (k : H) (c : C), (e (k • c)).2 = k * (e c).2 := by
    intro k c
    rcases hec : e c with ⟨q, y⟩
    have hc : c = y • q.out := by
      rw [← e.symm_apply_apply c, hec, MulAction.selfEquivOrbitsQuotientProd_symm_apply]
    have hkc : k • c = e.symm (q, k * y) := by
      rw [MulAction.selfEquivOrbitsQuotientProd_symm_apply, mul_smul, ← hc]
    rw [hkc, e.apply_symm_apply]
  have hφ : ∀ c : C, φ ((gH⁻¹ : H) • c) = φ c * gH := by
    intro c
    simp [φ, he_smul gH⁻¹ c, mul_inv_rev]
  have hFCw : IsFinitelyCancelling.{w, w} Γ :=
    isFinitelyCancelling_ulift.{u, v, w, w, w} hFC
  obtain ⟨h, hh⟩ := (isFinitelyCancelling_iff _).mp hFCw (mulRightTwistEquiv φ)
  have hγΓ : (g⁻¹ : Equiv.Perm C) ∈ Γ := hH_le (H.inv_mem hgH)
  exact not_isEquivariantQuotient_mulRightTwistEquiv φ g⁻¹ gH hgH1 hγΓ hφ h hh

/-- No permutation group `Γ` on a finite type `C` containing a semiregular permutation `γ`
is finitely cancelling. -/
theorem not_isFinitelyCancelling_of_isSemiregularPerm_mem.{u, v, w} {C : Type w} [Finite C]
    {Γ : Subgroup (Equiv.Perm C)} {γ : Equiv.Perm C} (hγΓ : γ ∈ Γ)
    (hγ : IsSemiregularPerm γ) :
    ¬ IsFinitelyCancelling.{u, v} Γ := by
  refine not_isFinitelyCancelling_of_isSemiregularSubgroup (H := Subgroup.zpowers γ) ?_ ?_
    (isSemiregularSubgroup_zpowers hγ)
  · intro hbot
    have h1 : γ ∈ (⊥ : Subgroup (Equiv.Perm C)) := hbot ▸ Subgroup.mem_zpowers γ
    exact hγ.ne_one (Subgroup.mem_bot.mp h1)
  · exact Subgroup.zpowers_le.mpr hγΓ

/-- Right addition by any nonzero element of an additive group is a semiregular
permutation. -/
theorem isSemiregularPerm_addRight {G : Type*} [AddGroup G] {k : G} (hk : k ≠ 0) :
    IsSemiregularPerm (Equiv.addRight k) := by
  have hiter : ∀ (n : ℕ) (x : G), (Equiv.addRight k : G → G)^[n] x = x + n • k := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', ih]
      simp [succ_nsmul, add_assoc]
  refine ⟨?_, fun c₁ c₂ ↦ ?_⟩
  · intro h1
    have h0 := congr_arg (fun e : Equiv.Perm G ↦ e 0) h1
    simp only [Equiv.coe_addRight, zero_add, Equiv.Perm.coe_one, id_eq] at h0
    exact hk h0
  · rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    rw [Function.IsPeriodicPt, Function.IsFixedPt, hiter,
      Function.IsPeriodicPt, Function.IsFixedPt, hiter]
    simp

/-- Conjugating a semiregular permutation along an equivalence yields a semiregular
permutation. -/
theorem isSemiregularPerm_conj {C D : Type*} (e : C ≃ D) {γ : Equiv.Perm D}
    (hγ : IsSemiregularPerm γ) :
    IsSemiregularPerm ((e.trans γ).trans e.symm) := by
  have hiter : ∀ (n : ℕ) (c : C),
      (((e.trans γ).trans e.symm : C → C)^[n] c) = e.symm ((γ : D → D)^[n] (e c)) := by
    intro n
    induction n with
    | zero => intro c; simp
    | succ n ih =>
      intro c
      rw [Function.iterate_succ_apply', ih]
      simp [Function.iterate_succ_apply']
  refine ⟨?_, fun c₁ c₂ ↦ ?_⟩
  · intro h1
    apply hγ.ne_one
    ext d
    have hd := congr_arg (fun σ : Equiv.Perm C ↦ e (σ (e.symm d))) h1
    simpa using hd
  · have heq : ∀ c : C,
        Function.minimalPeriod ((e.trans γ).trans e.symm : C → C) c =
          Function.minimalPeriod (γ : D → D) (e c) := by
      intro c
      rw [Function.minimalPeriod_eq_minimalPeriod_iff]
      intro n
      rw [Function.IsPeriodicPt, Function.IsFixedPt, hiter, e.symm_apply_eq]
      rfl
    rw [heq c₁, heq c₂, hγ.minimalPeriod_eq (e c₁) (e c₂)]

/-- For any finite nontrivial type `C` (`|C| > 1`), the full symmetric group `Perm C` is not
finitely cancelling. -/
theorem not_isFinitelyCancelling_top_of_nontrivial.{u, v, w} {C : Type w} [Finite C]
    [Nontrivial C] :
    ¬ IsFinitelyCancelling.{u, v} (⊤ : Subgroup (Equiv.Perm C)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin C
  have : Nontrivial (Fin n) := e.symm.nontrivial
  have hn : 2 ≤ n := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (Fin n)
    by_contra! h
    exact hxy (Fin.ext (by lia))
  have : NeZero n := ⟨by lia⟩
  have h10 : (1 : Fin n) ≠ 0 := by
    intro h1
    have hv := congr_arg Fin.val h1
    simp [Nat.mod_eq_of_lt hn] at hv
  exact not_isFinitelyCancelling_of_isSemiregularPerm_mem (Subgroup.mem_top _)
    (isSemiregularPerm_conj e (isSemiregularPerm_addRight h10))

end Semiregular

end Papers.arxiv_1704_04089
