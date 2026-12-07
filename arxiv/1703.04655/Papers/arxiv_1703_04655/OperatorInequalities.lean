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
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Operator Inequalities in a Complex Hilbert Space

This module formalizes Section 2 of Babenko and Konareva (`arXiv:1703.04655v1`,
`main.tex:173-244`), establishing sharp inner-product and norm inequalities for commuting bounded
linear operators `S, T : H →L[ℂ] H` on a complex Hilbert space `H` such that `S` is injective on
`T(H)` and `(S|_{T(H)})⁻¹ T` defines a bounded linear operator on `H`.

## Main definitions and results

* `HasBoundedRestrictedInvComp`: injectivity of `S` on `T.range` together with the existence of a
  bounded linear operator `R : H →L[ℂ] H` satisfying `S ∘L R = T` and mapping into `T.range`.
* `restrictedInvComp`: the unique bounded operator `(S|_{T(H)})⁻¹ T : H →L[ℂ] H`.
* `AdjointRangeCondition`: the range inclusion `((S|_{T(H)})⁻¹ T)†(H) ⊆ S(T(H))`.
* `restrictedInvApply` and `extremalElement`: the restricted inverse `(S|_{T(H)})⁻¹` on `S(T(H))`
  and the extremal vector `x̃ = (S|_{T(H)})⁻¹ (((S|_{T(H)})⁻¹ T)† f)`.
* `theorem_1_ineq`, `theorem_1_sharp_inner`, `theorem_1_sharp`: Theorem 1 (`Теорема 1`,
  `main.tex:177-190`, Eqs. (5)–(7)) — sharp inner-product inequality and attainment at
  `extremalElement`.
* `corollary_1_ineq`, `corollary_1_sharp`, `corollary_1_inf_const`, `corollary_1_attained`:
  Corollary 1 (`Следствие 1`, `main.tex:219-225`, Eq. (8)) — sharp operator-norm inequality,
  exact best constant, and attainment when the adjoint achieves its operator norm.
* `diagInvSuccOp`, `not_hasBoundedRestrictedInvComp_diagInvSuccOp`,
  `not_exists_norm_bound_diagInvSuccOp`, `not_exists_inner_bound_diagInvSuccOp`: concrete
  `ℓ²(ℕ)` counterexample demonstrating that injectivity of `S` on `T(H)` alone does not suffice
  for Theorem 1 or Corollary 1 without boundedness of `(S|_{T(H)})⁻¹ T`.
* `section2_hypotheses_inhabited_l2`: concrete non-vacuity witness on `ℓ²(ℕ)`.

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

/-- **Theorem 1** (`Теорема 1`, `arXiv:1703.04655v1`, Section 2, `main.tex:177-190`, Eq. (5)):
sharp upper bound on `‖⟪T x, f⟫_ℂ‖` in terms of `‖S x‖` and `‖((S|_{T(H)})⁻¹ T)† f‖`. -/
theorem theorem_1_ineq {S T : H →L[ℂ] H}
    (hcomm : S.comp T = T.comp S) (h : HasBoundedRestrictedInvComp S T) (x f : H) :
    ‖⟪T x, f⟫_ℂ‖ ≤ ‖S x‖ * ‖(restrictedInvComp S T h).adjoint f‖ := by
  rw [inner_apply_eq_inner_adjoint hcomm h x f]
  exact norm_inner_le_norm (S x) ((restrictedInvComp S T h).adjoint f)

/-- **Theorem 1** (`Теорема 1`, `arXiv:1703.04655v1`, Section 2, `main.tex:177-190`, Eqs. (6)–(7)):
exact complex inner-product evaluation at `extremalElement h hcond f`. -/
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

/-- **Theorem 1** sharpness (`Теорема 1`, `arXiv:1703.04655v1`, Section 2, `main.tex:177-190`,
Eqs. (6)–(7)): equality is attained in `theorem_1_ineq` at `extremalElement h hcond f`. -/
theorem theorem_1_sharp {S T : H →L[ℂ] H}
    (hcomm : S.comp T = T.comp S) (h : HasBoundedRestrictedInvComp S T)
    (hcond : AdjointRangeCondition S T h) (f : H) :
    let xtilde := extremalElement h hcond f
    ‖⟪T xtilde, f⟫_ℂ‖ = ‖S xtilde‖ * ‖(restrictedInvComp S T h).adjoint f‖ := by
  dsimp only
  rw [theorem_1_sharp_inner hcomm h hcond f, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-! ### Norm Inequality and Exact Constant -/

/-- **Corollary 1** (`Следствие 1`, `arXiv:1703.04655v1`, Section 2, `main.tex:219-225`, Eq. (8)):
norm inequality bounding `‖T x‖` by `‖S x‖ * ‖((S|_{T(H)})⁻¹ T)†‖`. -/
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

/-- **Corollary 1** sharpness (`Следствие 1`, `arXiv:1703.04655v1`, Section 2,
`main.tex:219-225`, Eq. (8)): under `AdjointRangeCondition`, no nonnegative constant strictly
smaller than `‖((S|_{T(H)})⁻¹ T)†‖` satisfies `‖T x‖ ≤ c * ‖S x‖` for all `x`. -/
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

/-- **Corollary 1** best constant (`Следствие 1`, `arXiv:1703.04655v1`, Section 2,
`main.tex:219-225`, Eq. (8)): the exact best constant in `‖T x‖ ≤ C * ‖S x‖` under
`AdjointRangeCondition` is `‖((S|_{T(H)})⁻¹ T)†‖`. -/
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

/-- **Corollary 1** attainment (`Следствие 1`, `arXiv:1703.04655v1`, Section 2,
`main.tex:219-225`, Eq. (8)): if a unit vector `f` attains the operator norm of
`((S|_{T(H)})⁻¹ T)†`, then equality holds at `extremalElement h hcond f`. -/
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

/-! ### Section 2 Counterexample and Non-Vacuity on `ℓ²(ℕ)` -/

section CounterexampleAndWitness

open scoped lp ENNReal

private lemma inv_nat_succ_norm_le_one (n : ℕ) :
    ‖((n : ℂ) + 1)⁻¹‖ ≤ 1 := by
  rw [norm_inv, show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Diagonal contraction `x ↦ (n ↦ (n + 1)⁻¹ * x n)` on `ℓ²(ℕ, ℂ)`. -/
noncomputable def diagInvSuccOp :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹ * x n,
          Memℓp.mono' (lp.memℓp x) fun n ↦ by
            rw [norm_mul]
            simpa using mul_le_mul_of_nonneg_right (inv_nat_succ_norm_le_one n) (norm_nonneg (x n))⟩
      map_add' := fun x y ↦ by
        ext n
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c x ↦ by
        ext n
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        change ((n : ℂ) + 1)⁻¹ * (c * x n) = c * (((n : ℂ) + 1)⁻¹ * x n)
        ring }
    1
    (fun x ↦ by
      rw [one_mul]
      refine lp.norm_mono (by norm_num) fun n ↦ ?_
      change ‖((n : ℂ) + 1)⁻¹ * x n‖ ≤ ‖x n‖
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right (inv_nat_succ_norm_le_one n) (norm_nonneg (x n)))

/-- Pointwise evaluation of `diagInvSuccOp`. -/
@[simp]
theorem diagInvSuccOp_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    diagInvSuccOp x n = ((n : ℂ) + 1)⁻¹ * x n := by
  simp [diagInvSuccOp]

/-- `diagInvSuccOp` commutes with the identity operator on `ℓ²(ℕ, ℂ)`. -/
theorem diagInvSuccOp_comm_id :
    diagInvSuccOp.comp (ContinuousLinearMap.id ℂ _) =
      (ContinuousLinearMap.id ℂ _).comp diagInvSuccOp := by
  ext x n; simp [diagInvSuccOp_apply]

/-- `diagInvSuccOp` is injective on `id.range` (the whole space `ℓ²(ℕ, ℂ)`). -/
theorem injOn_diagInvSuccOp_range_id :
    Set.InjOn diagInvSuccOp
      ((ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).range :
        Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  intro x _ y _ hxy
  ext n
  have hn := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z n) hxy
  simp only [diagInvSuccOp_apply] at hn
  have hne : ((n : ℂ) + 1)⁻¹ ≠ 0 := by
    rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl]
    exact inv_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne')
  exact mul_left_cancel₀ hne hn

/-- `diagInvSuccOp` and `id` do NOT satisfy `HasBoundedRestrictedInvComp`: no bounded operator
`R` satisfies `diagInvSuccOp ∘L R = id`. -/
theorem not_hasBoundedRestrictedInvComp_diagInvSuccOp :
    ¬ HasBoundedRestrictedInvComp diagInvSuccOp (ContinuousLinearMap.id ℂ _) := by
  intro ⟨_, R, hSR, _⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ‖R‖
  let e : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 N (1 : ℂ)
  have he_norm : ‖e‖ = 1 := by
    simp [e, lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) N (1 : ℂ)]
  have hSR_e : diagInvSuccOp (R e) = e :=
    congrArg (fun L : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ L e) hSR
  have hN_coord := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z N) hSR_e
  simp only [diagInvSuccOp_apply] at hN_coord
  have heN : e N = (1 : ℂ) := by simp [e]
  rw [heN] at hN_coord
  have hRN : R e N = (N : ℂ) + 1 := by
    have hinv : (N : ℂ) + 1 ≠ 0 := by
      rw [show (N : ℂ) + 1 = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl]
      exact_mod_cast (by positivity : (0 : ℝ) < (N : ℝ) + 1).ne'
    calc
      R e N = ((N : ℂ) + 1) * (((N : ℂ) + 1)⁻¹ * R e N) := by
        rw [← mul_assoc, mul_inv_cancel₀ hinv, one_mul]
      _ = ((N : ℂ) + 1) * 1 := by rw [hN_coord]
      _ = (N : ℂ) + 1 := mul_one _
  have hle1 : (N : ℝ) + 1 ≤ ‖R e‖ := by
    have h1 := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (R e) N
    rw [hRN, show (N : ℂ) + 1 = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
    exact h1
  have hle2 : ‖R e‖ ≤ ‖R‖ := by
    simpa [he_norm, mul_one] using R.le_opNorm e
  linarith

/-- Counterexample to the literal Corollary 1 (`Следствие 1`, `main.tex:219-225`) without
boundedness of `(S|_{T(H)})⁻¹ T`: `diagInvSuccOp` and `T = id` commute and `diagInvSuccOp` is
injective on `T(H)`, yet no finite constant `C` bounds `‖T x‖ ≤ C * ‖S x‖`. -/
theorem not_exists_norm_bound_diagInvSuccOp :
    ¬ ∃ C : ℝ, ∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
      ‖ContinuousLinearMap.id ℂ _ x‖ ≤ C * ‖diagInvSuccOp x‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := exists_nat_gt C
  let e : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 N (1 : ℂ)
  have he_norm : ‖e‖ = 1 := by
    simp [e, lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) N (1 : ℂ)]
  have hSe : diagInvSuccOp e = lp.single 2 N (((N : ℂ) + 1)⁻¹) := by
    ext n
    by_cases hn : n = N
    · subst hn; simp [e]
    · simp [e, hn]
  have hSe_norm : ‖diagInvSuccOp e‖ = ((N : ℝ) + 1)⁻¹ := by
    rw [hSe, lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num)]
    rw [norm_inv, show (N : ℂ) + 1 = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbound := hC e
  simp only [ContinuousLinearMap.id_apply, he_norm, hSe_norm] at hbound
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hbound hpos.le
  rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at hmul
  linarith

/-- Counterexample to the literal Theorem 1 (`Теорема 1`, `main.tex:177-190`) without boundedness
of `(S|_{T(H)})⁻¹ T`: there exists `f ∈ ℓ²(ℕ, ℂ)` (`f n = (n + 1)^{-3/4}`) for which no finite
constant `M` satisfies `‖⟪T x, f⟫_ℂ‖ ≤ M * ‖S x‖` for all `x ∈ ℓ²(ℕ, ℂ)`. -/
theorem not_exists_inner_bound_diagInvSuccOp :
    ∃ f : lp (fun _ : ℕ ↦ ℂ) 2, ¬ ∃ M : ℝ, ∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
      ‖⟪ContinuousLinearMap.id ℂ _ x, f⟫_ℂ‖ ≤ M * ‖diagInvSuccOp x‖ := by
  have hsum :
      Summable (fun n : ℕ ↦ ‖((((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ)‖ ^ (2 : ℝ)) := by
    have hnat : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    have hs : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :=
      (summable_nat_add_iff 1).mpr hnat
    refine hs.congr fun n ↦ ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      ← Real.rpow_mul hpos.le, show (-(3 / 4 : ℝ)) * 2 = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg hpos.le, one_div]
    push_cast
    rfl
  have hf_mem : Memℓp (fun n : ℕ ↦ ((((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa using hsum
  refine ⟨⟨_, hf_mem⟩, ?_⟩
  rintro ⟨M, hM⟩
  let K : ℝ := max M 0
  obtain ⟨N, hN⟩ := exists_nat_gt (K ^ 4)
  let e : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 N (1 : ℂ)
  have hSe : diagInvSuccOp e = lp.single 2 N (((N : ℂ) + 1)⁻¹) := by
    ext n
    by_cases hn : n = N
    · subst hn; simp [e]
    · simp [e, hn]
  have hSe_norm : ‖diagInvSuccOp e‖ = ((N : ℝ) + 1)⁻¹ := by
    rw [hSe, lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num)]
    rw [norm_inv, show (N : ℂ) + 1 = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hinner :
      ‖⟪ContinuousLinearMap.id ℂ _ e, (⟨_, hf_mem⟩ : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ‖ =
        ((N : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := by
    simp only [ContinuousLinearMap.id_apply, e]
    rw [lp.inner_single_left (𝕜 := ℂ) N (1 : ℂ) ⟨_, hf_mem⟩]
    change ‖⟪(1 : ℂ), ((((N : ℝ) + 1) ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ)⟫_ℂ‖ = _
    simp [RCLike.inner_apply, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  have hbound := hM e
  rw [hinner, hSe_norm] at hbound
  have hmul : ((N : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ M := by
    have hstep := mul_le_mul_of_nonneg_right hbound hpos.le
    rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one,
      show ((N : ℝ) + 1) ^ (-(3 / 4 : ℝ)) * ((N : ℝ) + 1) =
        ((N : ℝ) + 1) ^ (1 / 4 : ℝ) by
        conv_lhs => arg 2; rw [← Real.rpow_one ((N : ℝ) + 1)]
        rw [← Real.rpow_add hpos]
        norm_num] at hstep
    exact hstep
  have hK : ((N : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ K := hmul.trans (le_max_left M 0)
  have hpow : (N : ℝ) + 1 ≤ K ^ 4 := by
    have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) hK (by norm_num : (0 : ℝ) ≤ 4)
    rw [← Real.rpow_mul hpos.le] at h4
    norm_num at h4
    exact h4
  linarith

/-- Non-vacuity witness on `ℓ²(ℕ, ℂ)` showing `HasBoundedRestrictedInvComp`,
`AdjointRangeCondition`, and commuting operators are jointly inhabited on a non-degenerate
infinite-dimensional Hilbert space with `S = (2 : ℂ) • id` and `T = diagInvSuccOp`. -/
theorem section2_hypotheses_inhabited_l2 :
    ∃ (S T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      S.comp T = T.comp S ∧
      ∃ (h : HasBoundedRestrictedInvComp S T), AdjointRangeCondition S T h := by
  let S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (2 : ℂ) • ContinuousLinearMap.id ℂ _
  let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := diagInvSuccOp
  let R : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := (2⁻¹ : ℂ) • diagInvSuccOp
  have hcomm : S.comp T = T.comp S := by
    ext x n; simp [S, T]
  have hSR : S.comp R = T := by
    ext x n
    simp only [S, T, R, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, diagInvSuccOp_apply]
    ring
  have hR_range : ∀ x, R x ∈ T.range := fun x ↦
    ⟨(2⁻¹ : ℂ) • x, by simp [T, R]⟩
  have hInj : Set.InjOn S (T.range : Set _) := by
    intro x _ y _ hxy
    ext n
    have hn := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z n) hxy
    simp only [S, smul_apply, ContinuousLinearMap.id_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hn
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hn
  have hhas : HasBoundedRestrictedInvComp S T := ⟨hInj, R, hSR, hR_range⟩
  refine ⟨S, T, hcomm, hhas, fun f ↦ ?_⟩
  have hreq : restrictedInvComp S T hhas = R := restrictedInvComp_eq_of_spec hhas hSR hR_range
  rw [hreq]
  have hRadj : R.adjoint = R := by
    apply ContinuousLinearMap.ext
    intro x
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1; ext n
    simp only [R, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, diagInvSuccOp_apply]
    have hconj1 : starRingEnd ℂ (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
      rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num]
      exact Complex.conj_ofReal _
    have hconj2 : starRingEnd ℂ (((n : ℂ) + 1)⁻¹) = ((n : ℂ) + 1)⁻¹ := by simp
    rw [RCLike.inner_apply, RCLike.inner_apply, map_mul, map_mul, hconj1, hconj2]
    ring
  rw [hRadj]
  refine ⟨(4⁻¹ : ℂ) • f, ?_⟩
  simp [S, T, R, smul_smul]
  norm_num

end CounterexampleAndWitness

end Papers.arxiv_1703_04655

end
