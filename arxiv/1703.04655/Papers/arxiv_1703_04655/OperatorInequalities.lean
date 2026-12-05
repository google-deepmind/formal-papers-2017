module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Babenko, Svitlana Konareva,
   "Inequalities of Jackson–Stechkin type for approximation of elements of Hilbert space
   (in Russian)", arXiv:1703.04655v1, https://arxiv.org/abs/1703.04655. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Operator Inequalities in a Complex Hilbert Space

This module formalizes Section 2 of Babenko and Konareva (`arXiv:1703.04655v1`), establishing sharp
inner-product and norm inequalities for commuting bounded linear operators `S, T : H →L[ℂ] H` on a
complex Hilbert space `H` such that `S` is injective on `T(H)` and `(S|_{T(H)})⁻¹ T` defines a
bounded linear operator on `H`.

## Main definitions and results

* `HasBoundedRestrictedInvComp`: injectivity of `S` on `T.range` together with the existence of a
  bounded linear operator `R : H →L[ℂ] H` satisfying `S ∘L R = T` and mapping into `T.range`.
* `restrictedInvComp`: the unique bounded operator `(S|_{T(H)})⁻¹ T : H →L[ℂ] H`.
* `AdjointRangeCondition`: the range inclusion `((S|_{T(H)})⁻¹ T)†(H) ⊆ S(T(H))`.
* `restrictedInvApply` and `extremalElement`: the restricted inverse `(S|_{T(H)})⁻¹` on `S(T(H))`
  and the extremal vector `x̃ = (S|_{T(H)})⁻¹ (((S|_{T(H)})⁻¹ T)† f)`.
* `theorem_1_ineq`, `theorem_1_sharp_inner`, `theorem_1_sharp`: Theorem 1 (sharp inner-product
  inequality and attainment at `extremalElement`).
* `corollary_1_ineq`, `corollary_1_sharp`, `corollary_1_inf_const`, `corollary_1_attained`:
  Corollary 1 (sharp operator-norm inequality, exact best constant, and attainment when the
  adjoint achieves its operator norm).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1703_04655

open scoped InnerProductSpace

/-! ### Bounded Restricted Inverse Composition -/

section RestrictedInverse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The restriction of `S` to `T.range` is injective and the composition `(S|_{T(H)})⁻¹ T`
extends to a bounded linear operator `R : H →L[ℂ] H` with values in `T.range`. -/
def HasBoundedRestrictedInvComp (S T : H →L[ℂ] H) : Prop :=
  Set.InjOn S (T.range : Set H) ∧
    ∃ R : H →L[ℂ] H, S.comp R = T ∧ ∀ x : H, R x ∈ T.range

/-- Definitional unfolding equation for `HasBoundedRestrictedInvComp`. -/
theorem hasBoundedRestrictedInvComp_def (S T : H →L[ℂ] H) :
    HasBoundedRestrictedInvComp S T =
      (Set.InjOn S (T.range : Set H) ∧
        ∃ R : H →L[ℂ] H, S.comp R = T ∧ ∀ x : H, R x ∈ T.range) := by
  rfl

/-- Characterization of `HasBoundedRestrictedInvComp`. -/
@[simp]
theorem hasBoundedRestrictedInvComp_iff (S T : H →L[ℂ] H) :
    HasBoundedRestrictedInvComp S T ↔
      Set.InjOn S (T.range : Set H) ∧
        ∃ R : H →L[ℂ] H, S.comp R = T ∧ ∀ x : H, R x ∈ T.range :=
  Iff.rfl

/-- Extract injectivity of `S` on `T.range` from `HasBoundedRestrictedInvComp`. -/
theorem HasBoundedRestrictedInvComp.injOn_range {S T : H →L[ℂ] H}
    (h : HasBoundedRestrictedInvComp S T) : Set.InjOn S (T.range : Set H) :=
  h.1

/-- Uniqueness of a bounded linear operator `R` mapping into `T.range` with `S ∘L R = T` when
`S` is injective on `T.range`. -/
theorem restrictedInvComp_unique {S T R₁ R₂ : H →L[ℂ] H}
    (hinj : Set.InjOn S (T.range : Set H))
    (h₁ : S.comp R₁ = T) (hr₁ : ∀ x : H, R₁ x ∈ T.range)
    (h₂ : S.comp R₂ = T) (hr₂ : ∀ x : H, R₂ x ∈ T.range) : R₁ = R₂ := by
  ext x
  have hEq : S (R₁ x) = S (R₂ x) := by
    have h₁x := congrArg (fun L : H →L[ℂ] H => L x) h₁
    have h₂x := congrArg (fun L : H →L[ℂ] H => L x) h₂
    exact h₁x.trans h₂x.symm
  exact hinj (hr₁ x) (hr₂ x) hEq

/-- The unique bounded linear operator `(S|_{T(H)})⁻¹ T : H →L[ℂ] H` determined by
`HasBoundedRestrictedInvComp S T`. -/
noncomputable def restrictedInvComp (S T : H →L[ℂ] H)
    (h : HasBoundedRestrictedInvComp S T) : H →L[ℂ] H :=
  Classical.choose h.2

/-- Left composition of `restrictedInvComp S T h` with `S` recovers `T`. -/
@[simp]
theorem comp_restrictedInvComp (S T : H →L[ℂ] H) (h : HasBoundedRestrictedInvComp S T) :
    S.comp (restrictedInvComp S T h) = T :=
  (Classical.choose_spec h.2).1

/-- Pointwise form of `S ∘L restrictedInvComp S T h = T`. -/
@[simp]
theorem apply_restrictedInvComp (S T : H →L[ℂ] H) (h : HasBoundedRestrictedInvComp S T) (x : H) :
    S (restrictedInvComp S T h x) = T x :=
  congrArg (fun L : H →L[ℂ] H => L x) (comp_restrictedInvComp S T h)

/-- Every value of `restrictedInvComp S T h` lies in `T.range`. -/
theorem restrictedInvComp_mem_range (S T : H →L[ℂ] H) (h : HasBoundedRestrictedInvComp S T)
    (x : H) : restrictedInvComp S T h x ∈ T.range :=
  (Classical.choose_spec h.2).2 x

/-- Any bounded operator `R` mapping into `T.range` with `S ∘L R = T` equals
`restrictedInvComp S T h`. -/
theorem restrictedInvComp_eq_of_spec {S T R : H →L[ℂ] H}
    (h : HasBoundedRestrictedInvComp S T) (hSR : S.comp R = T)
    (hR : ∀ x : H, R x ∈ T.range) : restrictedInvComp S T h = R :=
  restrictedInvComp_unique h.injOn_range (comp_restrictedInvComp S T h)
    (restrictedInvComp_mem_range S T h) hSR hR

/-- When `S` and `T` commute, evaluating `restrictedInvComp S T h` at `S x` yields `T x`. -/
@[simp]
theorem restrictedInvComp_apply_self (S T : H →L[ℂ] H) (hcomm : S.comp T = T.comp S)
    (h : HasBoundedRestrictedInvComp S T) (x : H) :
    restrictedInvComp S T h (S x) = T x := by
  have hS : S (restrictedInvComp S T h (S x)) = S (T x) := by
    rw [apply_restrictedInvComp]
    exact (congrArg (fun L : H →L[ℂ] H => L x) hcomm).symm
  exact h.injOn_range (restrictedInvComp_mem_range S T h (S x)) ⟨x, rfl⟩ hS

/-- When `S` and `T` commute, right composition of `restrictedInvComp S T h` with `S`
equals `T`. -/
theorem restrictedInvComp_comp (S T : H →L[ℂ] H) (hcomm : S.comp T = T.comp S)
    (h : HasBoundedRestrictedInvComp S T) :
    (restrictedInvComp S T h).comp S = T := by
  ext x
  exact restrictedInvComp_apply_self S T hcomm h x

private theorem existsUnique_restrictedInvApply {S T : H →L[ℂ] H}
    (h : HasBoundedRestrictedInvComp S T) {y : H} (hy : y ∈ (S.comp T).range) :
    ∃! x : H, x ∈ T.range ∧ S x = y := by
  rcases hy with ⟨u, hu⟩
  refine ⟨T u, ⟨⟨u, rfl⟩, hu⟩, ?_⟩
  rintro x ⟨hx, hSx⟩
  exact h.injOn_range hx ⟨u, rfl⟩ (hSx.trans hu.symm)

/-- The unique element `x ∈ T.range` satisfying `S x = y` for `y ∈ (S.comp T).range`,
representing `(S|_{T(H)})⁻¹ y`. -/
noncomputable def restrictedInvApply {S T : H →L[ℂ] H}
    (h : HasBoundedRestrictedInvComp S T) {y : H} (hy : y ∈ (S.comp T).range) : H :=
  Classical.choose (existsUnique_restrictedInvApply h hy).exists

/-- `restrictedInvApply h hy` belongs to `T.range`. -/
theorem restrictedInvApply_mem_range {S T : H →L[ℂ] H}
    (h : HasBoundedRestrictedInvComp S T) {y : H} (hy : y ∈ (S.comp T).range) :
    restrictedInvApply h hy ∈ T.range :=
  (Classical.choose_spec (existsUnique_restrictedInvApply h hy).exists).1

/-- Applying `S` to `restrictedInvApply h hy` recovers `y`. -/
@[simp]
theorem apply_restrictedInvApply {S T : H →L[ℂ] H}
    (h : HasBoundedRestrictedInvComp S T) {y : H} (hy : y ∈ (S.comp T).range) :
    S (restrictedInvApply h hy) = y :=
  (Classical.choose_spec (existsUnique_restrictedInvApply h hy).exists).2

/-- Uniqueness characterization of `restrictedInvApply h hy` within `T.range`. -/
theorem restrictedInvApply_eq_of_spec {S T : H →L[ℂ] H}
    (h : HasBoundedRestrictedInvComp S T) {y : H} (hy : y ∈ (S.comp T).range)
    {x : H} (hx : x ∈ T.range) (hSx : S x = y) :
    restrictedInvApply h hy = x :=
  h.injOn_range (restrictedInvApply_mem_range h hy) hx
    ((apply_restrictedInvApply h hy).trans hSx.symm)

end RestrictedInverse

/-! ### Adjoint Range Condition, Extremal Element, and Operator Inequalities -/

section HilbertInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator norm of the adjoint of `restrictedInvComp S T h` equals the operator norm of
`restrictedInvComp S T h`. -/
theorem norm_adjoint_restrictedInvComp (S T : H →L[ℂ] H)
    (h : HasBoundedRestrictedInvComp S T) :
    ‖(restrictedInvComp S T h).adjoint‖ = ‖restrictedInvComp S T h‖ :=
  ContinuousLinearMap.adjoint.norm_map (restrictedInvComp S T h)

/-- Range inclusion requiring the adjoint of `restrictedInvComp S T h` to map `H` into
`S(T(H))`. -/
def AdjointRangeCondition (S T : H →L[ℂ] H) (h : HasBoundedRestrictedInvComp S T) : Prop :=
  ∀ f : H, (restrictedInvComp S T h).adjoint f ∈ (S.comp T).range

/-- Definitional unfolding equation for `AdjointRangeCondition`. -/
theorem adjointRangeCondition_def (S T : H →L[ℂ] H) (h : HasBoundedRestrictedInvComp S T) :
    AdjointRangeCondition S T h =
      ∀ f : H, (restrictedInvComp S T h).adjoint f ∈ (S.comp T).range := by
  rfl

/-- Characterization of `AdjointRangeCondition`. -/
@[simp]
theorem adjointRangeCondition_iff (S T : H →L[ℂ] H) (h : HasBoundedRestrictedInvComp S T) :
    AdjointRangeCondition S T h ↔
      ∀ f : H, (restrictedInvComp S T h).adjoint f ∈ (S.comp T).range :=
  Iff.rfl

/-- Evaluate `AdjointRangeCondition` at a vector `f : H`. -/
theorem AdjointRangeCondition.apply {S T : H →L[ℂ] H} {h : HasBoundedRestrictedInvComp S T}
    (hcond : AdjointRangeCondition S T h) (f : H) :
    (restrictedInvComp S T h).adjoint f ∈ (S.comp T).range :=
  hcond f

/-- The extremal vector `(S|_{T(H)})⁻¹ (((S|_{T(H)})⁻¹ T)† f)` associated with `f : H` under
`AdjointRangeCondition`. -/
noncomputable def extremalElement {S T : H →L[ℂ] H}
    (h : HasBoundedRestrictedInvComp S T) (hcond : AdjointRangeCondition S T h) (f : H) : H :=
  restrictedInvApply h (hcond.apply f)

/-- Definitional unfolding equation for `extremalElement`. -/
theorem extremalElement_def {S T : H →L[ℂ] H}
    (h : HasBoundedRestrictedInvComp S T) (hcond : AdjointRangeCondition S T h) (f : H) :
    extremalElement h hcond f = restrictedInvApply h (hcond.apply f) := by
  rfl

/-- Applying `S` to `extremalElement h hcond f` yields `((S|_{T(H)})⁻¹ T)† f`. -/
@[simp]
theorem apply_extremalElement {S T : H →L[ℂ] H}
    (h : HasBoundedRestrictedInvComp S T) (hcond : AdjointRangeCondition S T h) (f : H) :
    S (extremalElement h hcond f) = (restrictedInvComp S T h).adjoint f :=
  apply_restrictedInvApply h (hcond.apply f)

/-- The extremal element lies in `T.range`. -/
theorem extremalElement_mem_range {S T : H →L[ℂ] H}
    (h : HasBoundedRestrictedInvComp S T) (hcond : AdjointRangeCondition S T h) (f : H) :
    extremalElement h hcond f ∈ T.range :=
  restrictedInvApply_mem_range h (hcond.apply f)

/-- Uniqueness characterization of `extremalElement h hcond f` within `T.range`. -/
theorem extremalElement_eq_of_spec {S T : H →L[ℂ] H}
    (h : HasBoundedRestrictedInvComp S T) (hcond : AdjointRangeCondition S T h) (f : H)
    {x : H} (hx : x ∈ T.range) (hSx : S x = (restrictedInvComp S T h).adjoint f) :
    extremalElement h hcond f = x :=
  restrictedInvApply_eq_of_spec h (hcond.apply f) hx hSx

/-! ### Inner-Product Inequality and Sharpness -/

/-- Fundamental adjoint identity rewriting `⟪T x, f⟫_ℂ` in terms of `S x` and the adjoint of
`restrictedInvComp S T h`. -/
theorem inner_apply_eq_inner_adjoint {S T : H →L[ℂ] H}
    (hcomm : S.comp T = T.comp S) (h : HasBoundedRestrictedInvComp S T) (x f : H) :
    ⟪T x, f⟫_ℂ = ⟪S x, (restrictedInvComp S T h).adjoint f⟫_ℂ := by
  rw [← restrictedInvComp_apply_self S T hcomm h x, ContinuousLinearMap.adjoint_inner_right]

/-- Sharp upper bound on `‖⟪T x, f⟫_ℂ‖` in terms of `‖S x‖` and
`‖((S|_{T(H)})⁻¹ T)† f‖`. -/
theorem theorem_1_ineq {S T : H →L[ℂ] H}
    (hcomm : S.comp T = T.comp S) (h : HasBoundedRestrictedInvComp S T) (x f : H) :
    ‖⟪T x, f⟫_ℂ‖ ≤ ‖S x‖ * ‖(restrictedInvComp S T h).adjoint f‖ := by
  rw [inner_apply_eq_inner_adjoint hcomm h x f]
  exact norm_inner_le_norm (S x) ((restrictedInvComp S T h).adjoint f)

/-- Exact complex inner-product evaluation at `extremalElement h hcond f`. -/
theorem theorem_1_sharp_inner {S T : H →L[ℂ] H}
    (hcomm : S.comp T = T.comp S) (h : HasBoundedRestrictedInvComp S T)
    (hcond : AdjointRangeCondition S T h) (f : H) :
    ⟪T (extremalElement h hcond f), f⟫_ℂ =
      ((‖S (extremalElement h hcond f)‖ * ‖(restrictedInvComp S T h).adjoint f‖ : ℝ) : ℂ) := by
  rw [inner_apply_eq_inner_adjoint hcomm h (extremalElement h hcond f) f,
    apply_extremalElement h hcond f]
  rw [inner_self_eq_norm_sq_to_K, sq]
  push_cast
  rfl

/-- Equality is attained in the inner-product inequality at `extremalElement h hcond f`. -/
theorem theorem_1_sharp {S T : H →L[ℂ] H}
    (hcomm : S.comp T = T.comp S) (h : HasBoundedRestrictedInvComp S T)
    (hcond : AdjointRangeCondition S T h) (f : H) :
    let xtilde := extremalElement h hcond f
    ‖⟪T xtilde, f⟫_ℂ‖ = ‖S xtilde‖ * ‖(restrictedInvComp S T h).adjoint f‖ := by
  dsimp only
  rw [theorem_1_sharp_inner hcomm h hcond f, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-! ### Norm Inequality and Exact Constant -/

/-- Norm inequality bounding `‖T x‖` by `‖S x‖ * ‖((S|_{T(H)})⁻¹ T)†‖`. -/
theorem corollary_1_ineq {S T : H →L[ℂ] H}
    (hcomm : S.comp T = T.comp S) (h : HasBoundedRestrictedInvComp S T) (x : H) :
    ‖T x‖ ≤ ‖S x‖ * ‖(restrictedInvComp S T h).adjoint‖ := by
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hpos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
    have h1 := theorem_1_ineq hcomm h x (T x)
    have h2 : ‖⟪T x, T x⟫_ℂ‖ = ‖T x‖ * ‖T x‖ := by
      rw [inner_self_eq_norm_sq_to_K, sq]
      norm_cast
      exact abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have h3 : ‖(restrictedInvComp S T h).adjoint (T x)‖ ≤
        ‖(restrictedInvComp S T h).adjoint‖ * ‖T x‖ :=
      (restrictedInvComp S T h).adjoint.le_opNorm (T x)
    have h4 : ‖T x‖ * ‖T x‖ ≤ (‖S x‖ * ‖(restrictedInvComp S T h).adjoint‖) * ‖T x‖ := by
      calc
        ‖T x‖ * ‖T x‖ = ‖⟪T x, T x⟫_ℂ‖ := h2.symm
        _ ≤ ‖S x‖ * ‖(restrictedInvComp S T h).adjoint (T x)‖ := h1
        _ ≤ ‖S x‖ * (‖(restrictedInvComp S T h).adjoint‖ * ‖T x‖) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = (‖S x‖ * ‖(restrictedInvComp S T h).adjoint‖) * ‖T x‖ := by
          rw [mul_assoc]
    exact le_of_mul_le_mul_right h4 hpos

/-- Sharpness of the norm inequality: under `AdjointRangeCondition`, no nonnegative constant
strictly smaller than `‖((S|_{T(H)})⁻¹ T)†‖` satisfies `‖T x‖ ≤ c * ‖S x‖` for all `x`. -/
theorem corollary_1_sharp {S T : H →L[ℂ] H}
    (hcomm : S.comp T = T.comp S) (h : HasBoundedRestrictedInvComp S T)
    (hcond : AdjointRangeCondition S T h) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c < ‖(restrictedInvComp S T h).adjoint‖) :
    ∃ x : H, c * ‖S x‖ < ‖T x‖ := by
  obtain ⟨f, hf⟩ :=
    ContinuousLinearMap.exists_mul_lt_of_lt_opNorm (restrictedInvComp S T h).adjoint hc0 hc
  have hf_pos : 0 < ‖f‖ := by
    by_contra hf0
    have hf_eq : ‖f‖ = 0 := le_antisymm (not_lt.mp hf0) (norm_nonneg f)
    have hfeq0 : f = 0 := norm_eq_zero.mp hf_eq
    simp [hfeq0] at hf
  have hRf_pos : 0 < ‖(restrictedInvComp S T h).adjoint f‖ :=
    lt_of_le_of_lt (mul_nonneg hc0 (norm_nonneg f)) hf
  refine ⟨extremalElement h hcond f, ?_⟩
  set xtilde := extremalElement h hcond f
  have hSx : ‖S xtilde‖ = ‖(restrictedInvComp S T h).adjoint f‖ := by
    rw [apply_extremalElement]
  have hSx_pos : 0 < ‖S xtilde‖ := hSx.symm ▸ hRf_pos
  have hsharp : ‖⟪T xtilde, f⟫_ℂ‖ = ‖S xtilde‖ * ‖(restrictedInvComp S T h).adjoint f‖ :=
    theorem_1_sharp hcomm h hcond f
  have hcs : ‖⟪T xtilde, f⟫_ℂ‖ ≤ ‖T xtilde‖ * ‖f‖ := norm_inner_le_norm (T xtilde) f
  have hmul : (c * ‖S xtilde‖) * ‖f‖ < ‖T xtilde‖ * ‖f‖ := by
    calc
      (c * ‖S xtilde‖) * ‖f‖ = ‖S xtilde‖ * (c * ‖f‖) := by
        rw [mul_comm c ‖S xtilde‖, mul_assoc]
      _ < ‖S xtilde‖ * ‖(restrictedInvComp S T h).adjoint f‖ :=
        mul_lt_mul_of_pos_left hf hSx_pos
      _ = ‖⟪T xtilde, f⟫_ℂ‖ := hsharp.symm
      _ ≤ ‖T xtilde‖ * ‖f‖ := hcs
  exact lt_of_mul_lt_mul_right hmul hf_pos.le

/-- The exact best constant in `‖T x‖ ≤ C * ‖S x‖` under `AdjointRangeCondition` is
`‖((S|_{T(H)})⁻¹ T)†‖`. -/
theorem corollary_1_inf_const {S T : H →L[ℂ] H}
    (hcomm : S.comp T = T.comp S) (h : HasBoundedRestrictedInvComp S T)
    (hcond : AdjointRangeCondition S T h) :
    sInf {C : ℝ | 0 ≤ C ∧ ∀ x : H, ‖T x‖ ≤ C * ‖S x‖} =
      ‖(restrictedInvComp S T h).adjoint‖ := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · refine ⟨norm_nonneg _, fun x => ?_⟩
    simpa [mul_comm] using corollary_1_ineq hcomm h x
  · rintro C ⟨hC0, hC⟩
    by_contra hlt
    obtain ⟨x, hx⟩ := corollary_1_sharp hcomm h hcond hC0 (lt_of_not_ge hlt)
    exact not_lt_of_ge (hC x) hx

/-- If a unit vector `f` attains the operator norm of `((S|_{T(H)})⁻¹ T)†`, then the norm
inequality is attained with equality at `extremalElement h hcond f`. -/
theorem corollary_1_attained {S T : H →L[ℂ] H}
    (hcomm : S.comp T = T.comp S) (h : HasBoundedRestrictedInvComp S T)
    (hcond : AdjointRangeCondition S T h) {f : H} (hf : ‖f‖ = 1)
    (hatt : ‖(restrictedInvComp S T h).adjoint f‖ = ‖(restrictedInvComp S T h).adjoint‖) :
    let xtilde := extremalElement h hcond f
    ‖T xtilde‖ = ‖S xtilde‖ * ‖(restrictedInvComp S T h).adjoint‖ := by
  dsimp only
  refine le_antisymm (corollary_1_ineq hcomm h _) ?_
  calc
    ‖S (extremalElement h hcond f)‖ * ‖(restrictedInvComp S T h).adjoint‖
        = ‖S (extremalElement h hcond f)‖ * ‖(restrictedInvComp S T h).adjoint f‖ := by
          rw [hatt]
    _ = ‖⟪T (extremalElement h hcond f), f⟫_ℂ‖ :=
          (theorem_1_sharp hcomm h hcond f).symm
    _ ≤ ‖T (extremalElement h hcond f)‖ * ‖f‖ := norm_inner_le_norm _ _
    _ = ‖T (extremalElement h hcond f)‖ := by rw [hf, mul_one]

end HilbertInequalities

end Papers.arxiv_1703_04655

end
