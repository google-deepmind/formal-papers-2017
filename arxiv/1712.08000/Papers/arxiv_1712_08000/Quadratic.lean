module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangjian Guo, Xiaohui Zhang, Shengxiang
   Wang, "The construction and deformation of BiHom-Novikov agebras", arXiv:1712.08000v1,
   https://arxiv.org/abs/1712.08000, DOI: https://doi.org/10.1016/j.geomphys.2018.06.011.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Papers.arxiv_1712_08000.Constructions

/-!
# Quadratic BiHom-Novikov Algebras (Section 3)

This module formalizes Section 3 of Shuangjian Guo, Xiaohui Zhang, and Shengxiang Wang,
*The construction and deformation of BiHom-Novikov algebras* (`arXiv:1712.08000v1`), over an
arbitrary commutative ring `R` on canonical `Mathlib` `LinearMap.BilinForm R A` carriers:

- **Definition 3.1** and **Definition 3.2**: `αβ`-invariant bilinear forms
  (`IsBiHomLieInvariant`), quadratic BiHom-Lie algebras (`IsQuadraticBiHomLie`), quadratic
  Hom-Lie algebras (`IsQuadraticHomLie`), quadratic BiHom-Novikov algebras
  (`IsQuadraticBiHomNovikov`), quadratic Novikov algebras (`IsQuadraticNovikov`), and the
  twisted bilinear form `twistedBilinForm B α (x, y) = B(α(x), y)`.
- **Proposition 3.3**: symmetry (`twistedBilinForm_isSymm`) and nondegeneracy
  (`twistedBilinForm_nondegenerate`) of `B_α` for general self-adjoint automorphisms `α`,
  untwisted `αβ`-invariance (`IsQuadraticBiHomNovikov.subAdjacent_isBiHomLieInvariant`), and
  quadratic BiHom-Lie structure on the sub-adjacent algebra with untwisted form `B` for arbitrary
  regular `(α, β)` satisfying `(3.3)` (`IsQuadraticBiHomNovikov.subAdjacent_isQuadraticBiHomLie`),
  as well as the `α = id` specialization (`subAdjacent_isQuadraticBiHomLie_of_id_left`) and the
  `α = β = id` specialization (`IsQuadraticNovikov.subAdjacent_isQuadraticBiHomLie`).
- **Corollary 3.4**: for an involutive quadratic Hom-Novikov algebra (`α = β`, `α² = id`) with
  self-adjoint `α`, the twisted bracket `[x, y]'' = [α(x), α(y)]` yields a quadratic Hom-Lie
  algebra `(A, [·, ·]'', id, B_α)`
  (`IsQuadraticBiHomNovikov.involutiveTwistedBracket_isQuadraticHomLie`).
- **Proposition 3.5**: for any involutive quadratic BiHom-Novikov algebra `(A, μ, α, β, B)`, the
  twisted product `x * y = μ(α(x), β(y))` makes `(A, *)` a Novikov algebra satisfying
  `B(β(x), y * z) = B(x * y, β(z))` (`IsQuadraticBiHomNovikov.twistedMul_novikov_and_inv`); when
  `β` is self-adjoint, `(A, *, B_β)` is a quadratic Novikov algebra
  (`IsQuadraticBiHomNovikov.twistedMul_isQuadraticNovikov_twistedBilinForm`), and when `β = id`,
  `(A, *, B)` is a quadratic Novikov algebra
  (`IsQuadraticBiHomNovikov.twistedMul_isQuadraticNovikov_of_id`).
- **Theorem 3.6**: for any regular quadratic BiHom-Novikov algebra `(A, μ, α, β, B)` with
  commuting automorphisms `α, β`, every commutator `[β(y), α(z)]` lies in
  `lieCenter (subAdjacentBracket μ α β)` and `HLie(A)` is 2-step nilpotent unconditionally
  (`IsQuadraticBiHomNovikov.subAdjacent_twoStepNilpotent`); moreover `[β(y), α(z)] ∈ algCenter μ`
  holds whenever `β² = id` (`commutator_mem_center_and_twoStepNilpotent_of_invol_right`), when `β`
  is self-adjoint (`commutator_mem_center_and_twoStepNilpotent_of_selfAdj_right`), or when
  `α = β = id` (`IsQuadraticNovikov.commutator_mem_center_and_twoStepNilpotent`).

## Formalization notes

- Proposition 3.3 (`main.tex:477-504`) states that `B_α` is `αβ`-invariant for `[·, ·]` for
  arbitrary `(α, β)` via `B(β(x)α(y), α²(z)) = B(α²(x), β(y)α(z))`, which fails in general when
  `α ≠ id` (even for involutive `α = β`, see `Papers/arxiv_1712_08000/Errata.lean`), whereas the
  untwisted form `B` (equal to `B_α` when `α = id`) yields a quadratic BiHom-Lie algebra
  `(A, [·, ·], α, β, B)` for arbitrary regular `(α, β)` satisfying `(3.3)`. Corollary 3.4
  (`main.tex:506-523`) similarly fails for `[u, v]' = [α(u), β(v)]` in general (e.g., when
  `α = id` and `β` is a nontrivial self-adjoint involution), and holds for
  `[u, v]'' = [α(u), α(v)]` with structure map `id` when `α = β` is a self-adjoint involution.
- Proposition 3.5 (`main.tex:525-535`, misprinted `x ⋆ y = α(x) ⋆ β(y)`) gives
  `B(β(x), y * z) = B(x * y, β(z))`, making `(A, *, B_β)` a quadratic Novikov algebra when `β`
  is self-adjoint (and `(A, *, B)` when `β = id`), whereas untwisted `B` fails invariance when
  `β ≠ id` (even with `α = β` and `(3.3)`, see `Papers/arxiv_1712_08000/Errata.lean`).
- Theorem 3.6 (`main.tex:549-565`) prints `α(x)(β(y)α(z)) - α(x)(β(y)α(z))` at `main.tex:554`;
  2-step nilpotency of `HLie(A)` holds for arbitrary commuting automorphisms `α, β`, whereas
  `[β(x), α(y)] ∈ Z(A)` can fail when `β² ≠ id` and `β` is not self-adjoint (even with `α = β`,
  see `Papers/arxiv_1712_08000/Errata.lean`).

## Source correspondence

- `main.tex` (`arXiv:1712.08000v1`):
  - Definition 3.1 (`main.tex:445-460`) — `IsBiHomLieInvariant`
  - Definition 3.2 (BiHom-Lie, `main.tex:462-467`) — `IsQuadraticBiHomLie`, `IsQuadraticHomLie`
  - Definition 3.2 (BiHom-Novikov, `main.tex:471-475`) — `IsQuadraticBiHomNovikov`,
    `IsQuadraticNovikov`
  - Proposition 3.3 (`main.tex:477-504`) — `twistedBilinForm`, `twistedBilinForm_isSymm`,
    `twistedBilinForm_nondegenerate`, `IsQuadraticBiHomNovikov.subAdjacent_isBiHomLieInvariant`,
    `IsQuadraticBiHomNovikov.subAdjacent_isQuadraticBiHomLie`,
    `IsQuadraticBiHomNovikov.subAdjacent_isQuadraticBiHomLie_of_id_left`,
    `IsQuadraticNovikov.subAdjacent_isQuadraticBiHomLie`
  - Corollary 3.4 (`main.tex:506-523`) —
    `IsQuadraticBiHomNovikov.involutiveTwistedBracket_isQuadraticHomLie`
  - Proposition 3.5 (`main.tex:525-535`) — `IsQuadraticBiHomNovikov.twistedMul_novikov_and_inv`,
    `IsQuadraticBiHomNovikov.twistedMul_isQuadraticNovikov_twistedBilinForm`,
    `IsQuadraticBiHomNovikov.twistedMul_isQuadraticNovikov_of_id`
  - Theorem 3.6 (`main.tex:549-565`) — `IsQuadraticBiHomNovikov.subAdjacent_twoStepNilpotent`,
    `IsQuadraticBiHomNovikov.commutator_mem_center_and_twoStepNilpotent_of_invol_right`,
    `IsQuadraticBiHomNovikov.commutator_mem_center_and_twoStepNilpotent_of_selfAdj_right`,
    `IsQuadraticNovikov.commutator_mem_center_and_twoStepNilpotent`
-/

public section

namespace Papers.arxiv_1712_08000

/-! ### 1. Definitions 3.1 and 3.2: Quadratic BiHom-Lie and BiHom-Novikov Algebras -/

section QuadraticDefs

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A bilinear form `B : LinearMap.BilinForm R A` is `αβ`-invariant with respect to a bilinear
bracket `[·, ·]` and linear maps `α, β` if `B([β(x), α(y)], α(z)) = B(α(x), [β(y), α(z)])`
(Definition 3.1(3)). -/
@[expose] def IsBiHomLieInvariant
    (bracket : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) (B : LinearMap.BilinForm R A) : Prop :=
  ∀ x y z : A,
    B (bracket (β x) (α y)) (α z) = B (α x) (bracket (β y) (α z))

/-- **Definition 3.2 (first part)**: a quadratic BiHom-Lie algebra `(A, [·, ·], α, β, B)` is a
BiHom-Lie algebra equipped with a symmetric, nondegenerate, `αβ`-invariant bilinear form `B`
with respect to which `α` and `β` are self-adjoint. -/
structure IsQuadraticBiHomLie (bracket : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A)
    (B : LinearMap.BilinForm R A) : Prop extends IsBiHomLie bracket α β where
  symm : B.IsSymm
  nondeg : B.Nondegenerate
  inv_bracket : IsBiHomLieInvariant bracket α β B
  self_adj_left : ∀ x y : A, B (α x) y = B x (α y)
  self_adj_right : ∀ x y : A, B (β x) y = B x (β y)

/-- A quadratic Hom-Lie algebra `(A, [·, ·], α, B)` (Corollary 3.4). -/
structure IsQuadraticHomLie (bracket : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (B : LinearMap.BilinForm R A) : Prop extends IsHomLie bracket α where
  symm : B.IsSymm
  nondeg : B.Nondegenerate
  inv_bracket : ∀ x y z : A, B (bracket (α x) (α y)) (α z) = B (α x) (bracket (α y) (α z))
  self_adj : ∀ x y : A, B (α x) y = B x (α y)

/-- When `α = β` is bijective, a quadratic BiHom-Lie algebra is a quadratic Hom-Lie algebra. -/
theorem IsQuadraticBiHomLie.toQuadraticHomLie {bracket : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticBiHomLie bracket α.toLinearMap α.toLinearMap B) :
    IsQuadraticHomLie bracket α.toLinearMap B where
  toIsHomLie := h.toIsBiHomLie.toHomLie_of_bijective
  symm := h.symm
  nondeg := h.nondeg
  inv_bracket := h.inv_bracket
  self_adj := h.self_adj_left

/-- **Definition 3.2 (second part)**: a quadratic BiHom-Novikov algebra `(A, μ, α, β, B)` is a
BiHom-Novikov algebra equipped with a symmetric, nondegenerate bilinear form `B` satisfying
`B(α(x), μ(β(y), α(z))) = B(μ(β(x), α(y)), α(z))`. -/
structure IsQuadraticBiHomNovikov (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A)
    (B : LinearMap.BilinForm R A) : Prop extends IsBiHomNovikov μ α β where
  symm : B.IsSymm
  nondeg : B.Nondegenerate
  inv_mul : ∀ x y z : A, B (α x) (μ (β y) (α z)) = B (μ (β x) (α y)) (α z)

/-- A quadratic Novikov algebra `(A, μ, B)` (Proposition 3.5). -/
structure IsQuadraticNovikov (μ : A →ₗ[R] A →ₗ[R] A) (B : LinearMap.BilinForm R A) : Prop extends
    IsNovikov μ where
  symm : B.IsSymm
  nondeg : B.Nondegenerate
  inv_mul : ∀ x y z : A, B x (μ y z) = B (μ x y) z

/-- Twisted bilinear form `B_α(x, y) = B(α(x), y)` (Proposition 3.3). -/
@[expose] def twistedBilinForm (B : LinearMap.BilinForm R A)
    (α : A →ₗ[R] A) : LinearMap.BilinForm R A :=
  B.comp α LinearMap.id

/-- Evaluation formula for `twistedBilinForm`. -/
@[simp, grind =] theorem twistedBilinForm_apply (B : LinearMap.BilinForm R A) (α : A →ₗ[R] A)
    (x y : A) :
    twistedBilinForm B α x y = B (α x) y := rfl

end QuadraticDefs

/-! ### 2. Proposition 3.3, Corollary 3.4, Proposition 3.5, and Theorem 3.6 -/

section QuadraticTheorems

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Symmetry of `B_α(x, y) = B(α(x), y)` when `B` is symmetric and `α` is self-adjoint
(Proposition 3.3). -/
theorem twistedBilinForm_isSymm {B : LinearMap.BilinForm R A} (hB : B.IsSymm)
    {α : A →ₗ[R] A} (hα : ∀ x y : A, B (α x) y = B x (α y)) :
    (twistedBilinForm B α).IsSymm :=
  ⟨fun x y ↦ by
    simp only [twistedBilinForm_apply]
    rw [hB.eq (α x) y, hα y x]⟩

/-- Nondegeneracy of `B_α(x, y) = B(α(x), y)` when `B` is nondegenerate and `α` is
bijective (Proposition 3.3). -/
theorem twistedBilinForm_nondegenerate {B : LinearMap.BilinForm R A} (hB : B.Nondegenerate)
    {α : A ≃ₗ[R] A} :
    (twistedBilinForm B α.toLinearMap).Nondegenerate :=
  ⟨fun x hx ↦ by
    apply α.injective
    rw [map_zero]
    exact hB.1 (α x) hx,
   fun y hy ↦ hB.2 y (fun w ↦ by
    simpa only [twistedBilinForm_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
      hy (α.symm w))⟩

/-- **Proposition 3.3 (untwisted `αβ`-invariance)**: for any regular quadratic BiHom-Novikov
algebra `(A, μ, α, β, B)`, the untwisted bilinear form `B` is `αβ`-invariant with respect to
the sub-adjacent BiHom-Lie bracket `[·, ·]`. -/
theorem IsQuadraticBiHomNovikov.subAdjacent_isBiHomLieInvariant
    {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticBiHomNovikov μ α.toLinearMap β.toLinearMap B) :
    IsBiHomLieInvariant (subAdjacentBracket μ α β) α.toLinearMap β.toLinearMap B := by
  intro x y z
  simp only [LinearEquiv.coe_coe, subAdjacentBracket_twisted h.toIsBiHomAlg, map_sub,
    LinearMap.sub_apply]
  have h1 := h.inv_mul x y z
  have h2 := h.inv_mul y x z
  have h3 := h.inv_mul x z y
  simp only [LinearEquiv.coe_coe] at h1 h2 h3
  rw [← h1, ← h2, h.symm.eq (α y) (μ (β x) (α z)), h3]

/-- **Proposition 3.3 (sharp repair with untwisted form `B`)**: for any regular quadratic
BiHom-Novikov algebra `(A, μ, α, β, B)` with commuting automorphisms `α, β` satisfying `(3.3)`
(`B(α(x), y) = B(x, α(y))` and `B(β(x), y) = B(x, β(y))`), `(A, [·, ·], α, β, B)` is a
quadratic BiHom-Lie algebra. -/
theorem IsQuadraticBiHomNovikov.subAdjacent_isQuadraticBiHomLie
    {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticBiHomNovikov μ α.toLinearMap β.toLinearMap B)
    (hα : ∀ x y : A, B (α x) y = B x (α y))
    (hβ : ∀ x y : A, B (β x) y = B x (β y)) :
    IsQuadraticBiHomLie (subAdjacentBracket μ α β) α.toLinearMap β.toLinearMap B where
  toIsBiHomLie :=
    ({ toIsBiHomNovikov := h.toIsBiHomNovikov } :
      IsRegularBiHomNovikov μ α β).subAdjacent_isBiHomLie
  symm := h.symm
  nondeg := h.nondeg
  inv_bracket := h.subAdjacent_isBiHomLieInvariant
  self_adj_left := hα
  self_adj_right := hβ

/-- **Proposition 3.3 (`α = id` case with `B_α = B_id = B`)**: when `α = id` and `β` is a
self-adjoint automorphism, `(A, [·, ·], id, β, B_id)` is a quadratic BiHom-Lie algebra. -/
theorem IsQuadraticBiHomNovikov.subAdjacent_isQuadraticBiHomLie_of_id_left
    {μ : A →ₗ[R] A →ₗ[R] A} {β : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticBiHomNovikov μ LinearMap.id β.toLinearMap B)
    (hβ : ∀ x y : A, B (β x) y = B x (β y)) :
    IsQuadraticBiHomLie (subAdjacentBracket μ (LinearEquiv.refl R A) β)
      LinearMap.id β.toLinearMap (twistedBilinForm B LinearMap.id) where
  toIsBiHomLie :=
    ({ toIsBiHomNovikov := h.toIsBiHomNovikov } :
      IsRegularBiHomNovikov μ (LinearEquiv.refl R A) β).subAdjacent_isBiHomLie
  symm := twistedBilinForm_isSymm h.symm (fun _ _ ↦ rfl)
  nondeg := twistedBilinForm_nondegenerate (α := LinearEquiv.refl R A) h.nondeg
  inv_bracket x y z := by
    simpa only [twistedBilinForm_apply, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe,
      LinearEquiv.refl_apply] using
      h.subAdjacent_isBiHomLieInvariant (α := LinearEquiv.refl R A) x y z
  self_adj_left := fun _ _ ↦ rfl
  self_adj_right x y := by
    simpa only [twistedBilinForm_apply, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe] using
      hβ x y

/-- **Proposition 3.3 (untwisted case `α = β = id`)**: for a quadratic Novikov algebra `(A, μ, B)`,
the sub-adjacent Lie bracket `(A, [·, ·], id, id, B)` is a quadratic BiHom-Lie algebra. -/
theorem IsQuadraticNovikov.subAdjacent_isQuadraticBiHomLie
    {μ : A →ₗ[R] A →ₗ[R] A} {B : LinearMap.BilinForm R A} (h : IsQuadraticNovikov μ B) :
    IsQuadraticBiHomLie (subAdjacentBracket μ (LinearEquiv.refl R A) (LinearEquiv.refl R A))
      LinearMap.id LinearMap.id (twistedBilinForm B LinearMap.id) := by
  have hnov : IsRegularBiHomNovikov μ (LinearEquiv.refl R A) (LinearEquiv.refl R A) :=
    { toIsBiHomNovikov := h.toIsNovikov.isBiHomNovikov_id }
  refine
    { toIsBiHomLie := hnov.subAdjacent_isBiHomLie
      symm := twistedBilinForm_isSymm h.symm (fun _ _ ↦ rfl)
      nondeg := twistedBilinForm_nondegenerate (α := LinearEquiv.refl R A) h.nondeg
      inv_bracket := fun x y z ↦ by
        simp only [twistedBilinForm_apply, subAdjacentBracket_apply, LinearEquiv.refl_symm,
          LinearEquiv.refl_apply, LinearMap.id_coe, id_eq, map_sub, LinearMap.sub_apply]
        rw [h.symm.eq (μ y x) z, h.symm.eq x (μ z y), ← h.inv_mul x y z, ← h.inv_mul z y x]
      self_adj_left := fun _ _ ↦ rfl
      self_adj_right := fun _ _ ↦ rfl }

/-- **Corollary 3.4**: for an involutive quadratic Hom-Novikov algebra `(A, μ, α, α, B)` with
`α² = id` and `B(α(x), y) = B(x, α(y))`, the twisted bracket `[x, y]'' = [α(x), α(y)]` from
Proposition 2.7 makes `(A, [·, ·]'', id, B_α)` a quadratic Hom-Lie algebra (i.e., a quadratic Lie
algebra with respect to the twisted bilinear form `B_α(x, y) = B(α(x), y)`). -/
theorem IsQuadraticBiHomNovikov.involutiveTwistedBracket_isQuadraticHomLie
    {μ : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticBiHomNovikov μ α α B) (hα_inv : ∀ x : A, α (α x) = x)
    (hself : ∀ x y : A, B (α x) y = B x (α y)) :
    IsQuadraticHomLie (involutiveTwistedBracket μ α α hα_inv hα_inv)
      LinearMap.id (twistedBilinForm B α) := by
  let αe := involutiveEquiv α hα_inv
  set br := involutiveTwistedBracket μ α α hα_inv hα_inv
  have hbr_lie :=
    IsInvolutiveBiHomNovikov.involutiveTwistedBracket_isLie
      { toIsBiHomNovikov := h.toIsBiHomNovikov
        invol_left := hα_inv
        invol_right := hα_inv }
  have hbr_def : ∀ u v : A, br u v = μ (α u) (α v) - μ (α v) (α u) := fun u v ↦ by
    simp [br, involutiveTwistedBracket_apply, subAdjacentBracket_apply, hα_inv]
  have hbr_mul : ∀ u v : A, α (br u v) = μ u v - μ v u := fun u v ↦ by
    rw [hbr_def, map_sub, ← h.map_mul_left, ← h.map_mul_left, hα_inv, hα_inv]
  have hinv0 : ∀ u v w : A, B u (μ v w) = B (μ u v) w := fun u v w ↦ by
    have hi := h.inv_mul (α u) (α v) (α w)
    rwa [hα_inv u, hα_inv v, hα_inv w] at hi
  refine
    { map_bracket := fun _ _ ↦ rfl
      skew := hbr_lie.1
      hom_jacobi := fun x y z ↦ by
        simp only [LinearMap.id_coe, id_eq]
        have hj := hbr_lie.2 x y z
        rw [hbr_lie.1 (br x y) z, hbr_lie.1 (br y z) x, hbr_lie.1 (br z x) y] at hj
        exact neg_eq_zero.mp (by rw [← hj]; abel)
      symm := twistedBilinForm_isSymm h.symm hself
      nondeg := twistedBilinForm_nondegenerate (α := αe) h.nondeg
      inv_bracket := fun x y z ↦ by
        simp only [twistedBilinForm_apply, LinearMap.id_coe, id_eq]
        rw [hself x (br y z), hbr_mul, hbr_mul]
        simp only [map_sub, LinearMap.sub_apply]
        rw [h.symm.eq (μ y x) z, h.symm.eq x (μ z y), ← hinv0 x y z, ← hinv0 z y x]
      self_adj := fun _ _ ↦ rfl }

/-- **Proposition 3.5**: for an involutive quadratic BiHom-Novikov algebra `(A, μ, α, β, B)`,
the twisted multiplication `x * y = μ(α(x), β(y))` defines a Novikov algebra `(A, *)` satisfying
the `β`-twisted invariance `B(β(x), y * z) = B(x * y, β(z))`; in particular, when `β = id`,
`(A, *, B)` is a quadratic Novikov algebra. -/
theorem IsQuadraticBiHomNovikov.twistedMul_novikov_and_inv
    {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticBiHomNovikov μ α β B)
    (hα_inv : ∀ x : A, α (α x) = x) (hβ_inv : ∀ x : A, β (β x) = x) :
    IsNovikov (twistedMul μ α β) ∧
      ∀ x y z : A, B (β x) (twistedMul μ α β y z) = B (twistedMul μ α β x y) (β z) := by
  refine ⟨IsInvolutiveBiHomNovikov.twistedMul_isNovikov
    { toIsBiHomNovikov := h.toIsBiHomNovikov
      invol_left := hα_inv
      invol_right := hβ_inv }, fun x y z ↦ ?_⟩
  simp only [twistedMul_apply]
  have hx : α (α (β x)) = β x := hα_inv (β x)
  have hy : β (β (α y)) = α y := hβ_inv (α y)
  have hz : α (α (β z)) = β z := hα_inv (β z)
  calc
    B (β x) (μ (α y) (β z))
        = B (α (α (β x))) (μ (β (β (α y))) (α (α (β z)))) := by rw [hx, hy, hz]
    _ = B (μ (β (α (β x))) (α (β (α y)))) (α (α (β z))) :=
          h.inv_mul (α (β x)) (β (α y)) (α (β z))
    _ = B (μ (α x) (β y)) (β z) := by
          rw [← h.comm_apply (β x), hβ_inv x, h.comm_apply (α y), hα_inv y, hz]

/-- **Proposition 3.5** (for `B_β(x, y) = B(β(x), y)` when `β` is a self-adjoint involution):
for an involutive quadratic BiHom-Novikov algebra `(A, μ, α, β, B)` satisfying
`B(β(x), y) = B(x, β(y))`, the twisted product `x * y = μ(α(x), β(y))` makes `(A, *, B_β)` a
quadratic Novikov algebra. -/
theorem IsQuadraticBiHomNovikov.twistedMul_isQuadraticNovikov_twistedBilinForm
    {μ : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} {β : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticBiHomNovikov μ α β.toLinearMap B)
    (hα_inv : ∀ x : A, α (α x) = x) (hβ_inv : ∀ x : A, β (β x) = x)
    (hβ_self : ∀ x y : A, B (β x) y = B x (β y)) :
    IsQuadraticNovikov (twistedMul μ α β.toLinearMap) (twistedBilinForm B β.toLinearMap) where
  toIsNovikov := (h.twistedMul_novikov_and_inv hα_inv hβ_inv).1
  symm := twistedBilinForm_isSymm h.symm hβ_self
  nondeg := twistedBilinForm_nondegenerate (α := β) h.nondeg
  inv_mul x y z := by
    simp only [twistedBilinForm_apply, LinearEquiv.coe_coe]
    calc
      B (β x) (twistedMul μ α β.toLinearMap y z)
          = B (twistedMul μ α β.toLinearMap x y) (β z) :=
            (h.twistedMul_novikov_and_inv hα_inv hβ_inv).2 x y z
      _ = B (β z) (twistedMul μ α β.toLinearMap x y) := h.symm.eq _ _
      _ = B z (β (twistedMul μ α β.toLinearMap x y)) := hβ_self _ _
      _ = B (β (twistedMul μ α β.toLinearMap x y)) z := h.symm.eq _ _

/-- Specialization of **Proposition 3.5** when `β = id`: `(A, *, B)` is a quadratic Novikov
algebra. -/
theorem IsQuadraticBiHomNovikov.twistedMul_isQuadraticNovikov_of_id
    {μ : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticBiHomNovikov μ α LinearMap.id B)
    (hα_inv : ∀ x : A, α (α x) = x) :
    IsQuadraticNovikov (twistedMul μ α LinearMap.id) B where
  toIsNovikov := (h.twistedMul_novikov_and_inv hα_inv (fun _ ↦ rfl)).1
  symm := h.symm
  nondeg := h.nondeg
  inv_mul := (h.twistedMul_novikov_and_inv hα_inv (fun _ ↦ rfl)).2

/-- **Theorem 3.6** (repaired for `α = β = id`): in any quadratic Novikov algebra `(A, μ, B)`,
every commutator `[y, z] = yz - zy` lies in the algebra center `Z(A)` and in `C(HLie(A))`, and the
sub-adjacent Lie algebra `HLie(A)` is 2-step nilpotent. -/
theorem IsQuadraticNovikov.commutator_mem_center_and_twoStepNilpotent
    {μ : A →ₗ[R] A →ₗ[R] A} {B : LinearMap.BilinForm R A} (h : IsQuadraticNovikov μ B) :
    let idE := LinearEquiv.refl R A
    (∀ y z : A, subAdjacentBracket μ idE idE y z ∈ algCenter μ) ∧
      (∀ y z : A, subAdjacentBracket μ idE idE y z ∈ lieCenter (subAdjacentBracket μ idE idE)) ∧
      (∀ x y z : A,
        subAdjacentBracket μ idE idE (subAdjacentBracket μ idE idE x y) z = 0 ∧
          subAdjacentBracket μ idE idE x (subAdjacentBracket μ idE idE y z) = 0) := by
  dsimp only
  have hleft_comm : ∀ a b c : A, μ a (μ b c) = μ b (μ a c) := by
    intro a b c
    apply sub_eq_zero.mp
    apply h.nondeg.1
    intro d
    simp only [map_sub, LinearMap.sub_apply, sub_eq_zero]
    calc
      B (μ a (μ b c)) d = B d (μ a (μ b c)) := h.symm.eq _ _
      _ = B (μ d a) (μ b c) := h.inv_mul d a (μ b c)
      _ = B (μ (μ d a) b) c := h.inv_mul (μ d a) b c
      _ = B (μ (μ d b) a) c := by rw [h.right_comm d a b]
      _ = B (μ d b) (μ a c) := (h.inv_mul (μ d b) a c).symm
      _ = B d (μ b (μ a c)) := (h.inv_mul d b (μ a c)).symm
      _ = B (μ b (μ a c)) d := h.symm.eq _ _
  have hright_ann : ∀ y z u : A,
      μ (subAdjacentBracket μ (LinearEquiv.refl R A) (LinearEquiv.refl R A) y z) u = 0 := by
    intro y z u
    have hls : μ (μ y z) u - μ y (μ z u) = μ (μ z y) u - μ z (μ y u) := by
      simpa only [LinearMap.mulAssociator_apply] using h.left_symm y z u
    rw [hleft_comm y z u] at hls
    simp only [subAdjacentBracket_apply, LinearEquiv.refl_symm, LinearEquiv.refl_apply, map_sub,
      LinearMap.sub_apply]
    exact sub_eq_zero.mpr (sub_left_inj.mp hls)
  have hleft_ann : ∀ u y z : A,
      μ u (subAdjacentBracket μ (LinearEquiv.refl R A) (LinearEquiv.refl R A) y z) = 0 := by
    intro u y z
    apply h.nondeg.2
    intro d
    calc
      B d (μ u (subAdjacentBracket μ (LinearEquiv.refl R A) (LinearEquiv.refl R A) y z))
        = B (μ d u) (subAdjacentBracket μ (LinearEquiv.refl R A) (LinearEquiv.refl R A) y z) :=
          h.inv_mul d u _
      _ = B (subAdjacentBracket μ (LinearEquiv.refl R A) (LinearEquiv.refl R A) y z) (μ d u) :=
          h.symm.eq _ _
      _ = B (μ (subAdjacentBracket μ (LinearEquiv.refl R A) (LinearEquiv.refl R A) y z) d) u :=
          h.inv_mul _ d u
      _ = 0 := by rw [hright_ann y z d, map_zero, LinearMap.zero_apply]
  have hmemZ : ∀ y z : A,
      subAdjacentBracket μ (LinearEquiv.refl R A) (LinearEquiv.refl R A) y z ∈ algCenter μ := by
    intro y z
    rw [mem_algCenter_iff]
    intro u
    exact ⟨hright_ann y z u, hleft_ann u y z⟩
  have hmemC : ∀ y z : A,
      subAdjacentBracket μ (LinearEquiv.refl R A) (LinearEquiv.refl R A) y z ∈
        lieCenter (subAdjacentBracket μ (LinearEquiv.refl R A) (LinearEquiv.refl R A)) := by
    intro y z
    rw [mem_lieCenter_iff]
    intro u
    have hc := mem_algCenter_iff.mp (hmemZ y z) u
    rw [subAdjacentBracket_apply]
    simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply]
    rw [hc.1, hc.2, sub_self]
  refine ⟨hmemZ, hmemC, fun x y z ↦ ⟨mem_lieCenter_iff.mp (hmemC x y) z, ?_⟩⟩
  have hc := mem_algCenter_iff.mp (hmemZ y z) x
  rw [subAdjacentBracket_apply]
  simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply]
  rw [hc.2, hc.1, sub_self]

private lemma quadratic_inv_mul_unshifted
    {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticBiHomNovikov μ α.toLinearMap β.toLinearMap B) (u v w : A) :
    B u (μ v w) = B (μ (β (α.symm u)) (α (β.symm v))) w := by
  have hi := h.inv_mul (α.symm u) (β.symm v) (α.symm w)
  simpa only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hi

private lemma quadratic_inv_mul_rev
    {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticBiHomNovikov μ α.toLinearMap β.toLinearMap B) (u v w : A) :
    B (μ u v) w = B (α (β.symm u)) (μ (β (α.symm v)) w) := by
  have hi := (h.inv_mul (β.symm u) (α.symm v) (α.symm w)).symm
  simpa only [LinearEquiv.coe_coe, h.toIsBiHomAlg.comm_apply, α.apply_symm_apply,
    β.apply_symm_apply] using hi

private lemma quadratic_left_comm_twisted
    {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticBiHomNovikov μ α.toLinearMap β.toLinearMap B) (a b c : A) :
    μ a (μ b c) = μ (β.symm b) (μ (β a) c) := by
  have hal := h.toIsBiHomNovikov.toIsBiHomAlg
  have hcomm : ∀ x : A, α (β x) = β (α x) := fun x ↦ hal.comm_apply x
  have hsc_l : ∀ x : A, α.symm (β x) = β (α.symm x) := fun x ↦ hal.symm_comm_left x
  have hsc_r : ∀ x : A, α (β.symm x) = β.symm (α x) := fun x ↦ hal.symm_comm_right x
  have hsc_s : ∀ x : A, α.symm (β.symm x) = β.symm (α.symm x) := fun x ↦ hal.symm_comm_symm x
  have hml : ∀ x y : A, α (μ x y) = μ (α x) (α y) := fun x y ↦ hal.map_mul_left x y
  have hmr : ∀ x y : A, β (μ x y) = μ (β x) (β y) := fun x y ↦ hal.map_mul_right x y
  have hsml : ∀ x y : A, α.symm (μ x y) = μ (α.symm x) (α.symm y) :=
    fun x y ↦ hal.symm_map_mul_left x y
  have hsmr : ∀ x y : A, β.symm (μ x y) = μ (β.symm x) (β.symm y) :=
    fun x y ↦ hal.symm_map_mul_right x y
  apply sub_eq_zero.mp
  apply h.nondeg.1
  intro d
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero]
  have h1 : β (α.symm (μ (β (α.symm d)) (α (β.symm a)))) =
      μ (β (β (α.symm (α.symm d)))) a := by
    rw [hsml, hmr, α.symm_apply_apply, hsc_l, β.apply_symm_apply]
  have h2 : μ (μ (β (β (α.symm (α.symm d)))) a) (α (β.symm b)) =
      μ (μ (β (β (α.symm (α.symm d)))) (β.symm b)) (α a) := by
    simpa only [LinearEquiv.coe_coe] using
      h.bihom_right_comm (β (β (α.symm (α.symm d)))) a (β.symm b)
  have h3 : α (β.symm (μ (β (β (α.symm (α.symm d)))) (β.symm b))) =
      μ (β (α.symm d)) (α (β.symm (β.symm b))) := by
    rw [hsmr, hml, β.symm_apply_apply, hsc_r, hcomm, α.apply_symm_apply]
  have h4 : β (α.symm (α a)) = β a := by rw [α.symm_apply_apply]
  calc
    B (μ a (μ b c)) d = B d (μ a (μ b c)) := h.symm.eq _ _
    _ = B (μ (β (α.symm d)) (α (β.symm a))) (μ b c) := quadratic_inv_mul_unshifted h d a (μ b c)
    _ = B (μ (β (α.symm (μ (β (α.symm d)) (α (β.symm a))))) (α (β.symm b))) c :=
          quadratic_inv_mul_unshifted h (μ (β (α.symm d)) (α (β.symm a))) b c
    _ = B (μ (μ (β (β (α.symm (α.symm d)))) a) (α (β.symm b))) c := by rw [h1]
    _ = B (μ (μ (β (β (α.symm (α.symm d)))) (β.symm b)) (α a)) c := by rw [h2]
    _ = B (α (β.symm (μ (β (β (α.symm (α.symm d)))) (β.symm b))))
            (μ (β (α.symm (α a))) c) := quadratic_inv_mul_rev h _ (α a) c
    _ = B (μ (β (α.symm d)) (α (β.symm (β.symm b)))) (μ (β a) c) := by rw [h3, h4]
    _ = B d (μ (β.symm b) (μ (β a) c)) :=
          (quadratic_inv_mul_unshifted h d (β.symm b) (μ (β a) c)).symm
    _ = B (μ (β.symm b) (μ (β a) c)) d := h.symm.eq _ _

/-- **Theorem 3.6 (general 2-step nilpotency)**: for any regular quadratic BiHom-Novikov algebra
`(A, μ, α, β, B)` with arbitrary commuting automorphisms `α, β`, every commutator `[β(y), α(z)]`
lies in `lieCenter (subAdjacentBracket μ α β)` and `HLie(A)` is 2-step nilpotent. -/
theorem IsQuadraticBiHomNovikov.subAdjacent_twoStepNilpotent
    {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticBiHomNovikov μ α.toLinearMap β.toLinearMap B) :
    (∀ y z : A,
      subAdjacentBracket μ α β (β y) (α z) ∈ lieCenter (subAdjacentBracket μ α β)) ∧
      (∀ x y z : A,
        subAdjacentBracket μ α β (subAdjacentBracket μ α β x y) z = 0 ∧
          subAdjacentBracket μ α β x (subAdjacentBracket μ α β y z) = 0) := by
  have hal := h.toIsBiHomNovikov.toIsBiHomAlg
  have hcomm : ∀ x : A, α (β x) = β (α x) := fun x ↦ hal.comm_apply x
  have hsc_l : ∀ x : A, α.symm (β x) = β (α.symm x) := fun x ↦ hal.symm_comm_left x
  have hsc_r : ∀ x : A, α (β.symm x) = β.symm (α x) := fun x ↦ hal.symm_comm_right x
  have hml : ∀ x y : A, α (μ x y) = μ (α x) (α y) := fun x y ↦ hal.map_mul_left x y
  have hsmr : ∀ x y : A, β.symm (μ x y) = μ (β.symm x) (β.symm y) :=
    fun x y ↦ hal.symm_map_mul_right x y
  have hpair_comm : ∀ x y z d : A,
      B d (μ (α (β x)) (μ (α y) (β.symm z))) =
        B z (μ (α (β x)) (μ (α y) (β.symm d))) := by
    have hform : ∀ x y z d : A,
        B d (μ (α (β x)) (μ (α y) (β.symm z))) =
          B (α (α x)) (μ (μ (β y) (α.symm z)) d) := by
      intro x y z d
      have h1 : α (β.symm (α (β x))) = α (α x) := by
        rw [hcomm x, β.symm_apply_apply]
      have h2 : μ (α y) (β.symm z) = α (β.symm (μ (β y) (α.symm z))) := by
        rw [hsmr, hml, β.symm_apply_apply, hsc_r, α.apply_symm_apply]
      have h3 : α (β.symm (β (α.symm d))) = d := by
        rw [β.symm_apply_apply, α.apply_symm_apply]
      have hi : B (μ (μ (β y) (α.symm z)) d) (α (α x)) =
          B (α (β.symm (μ (β y) (α.symm z)))) (μ (β (α.symm d)) (α (α x))) := by
        simpa only [h3] using quadratic_inv_mul_rev h (μ (β y) (α.symm z)) d (α (α x))
      calc
        B d (μ (α (β x)) (μ (α y) (β.symm z)))
            = B (μ (β (α.symm d)) (α (β.symm (α (β x))))) (μ (α y) (β.symm z)) :=
              quadratic_inv_mul_unshifted h d (α (β x)) (μ (α y) (β.symm z))
        _ = B (μ (β (α.symm d)) (α (α x))) (μ (α y) (β.symm z)) := by rw [h1]
        _ = B (μ (α y) (β.symm z)) (μ (β (α.symm d)) (α (α x))) := h.symm.eq _ _
        _ = B (α (β.symm (μ (β y) (α.symm z)))) (μ (β (α.symm d)) (α (α x))) := by rw [h2]
        _ = B (μ (μ (β y) (α.symm z)) d) (α (α x)) := hi.symm
        _ = B (α (α x)) (μ (μ (β y) (α.symm z)) d) := h.symm.eq _ _
    intro x y z d
    rw [hform x y z d, hform x y d z]
    have hrc : μ (μ (β y) (α.symm z)) d = μ (μ (β y) (α.symm d)) z := by
      simpa only [LinearEquiv.coe_coe, α.apply_symm_apply] using
        h.bihom_right_comm (β y) (α.symm z) (α.symm d)
    rw [hrc]
  have hbr_nilp : ∀ x y z : A,
      subAdjacentBracket μ α β (subAdjacentBracket μ α β (β x) (α y)) z = 0 := by
    intro x y z'
    obtain ⟨z, rfl⟩ := β.surjective z'
    apply h.nondeg.2
    intro d'
    obtain ⟨d, rfl⟩ := β.surjective d'
    set u := subAdjacentBracket μ α β (β x) (α y)
    have hbr_u : u = μ (β x) (α y) - μ (β y) (α x) := subAdjacentBracket_twisted hal x y
    have hls_z : μ u (β z) = μ (α (β x)) (μ (α y) z) - μ (α (β y)) (μ (α x) z) := by
      have hls := h.bihom_left_symm x y z
      simp only [LinearEquiv.coe_coe] at hls
      rw [hbr_u, map_sub, LinearMap.sub_apply]
      exact sub_eq_sub_iff_sub_eq_sub.mpr hls
    have hls_d : μ u (β d) = μ (α (β x)) (μ (α y) d) - μ (α (β y)) (μ (α x) d) := by
      have hls := h.bihom_left_symm x y d
      simp only [LinearEquiv.coe_coe] at hls
      rw [hbr_u, map_sub, LinearMap.sub_apply]
      exact sub_eq_sub_iff_sub_eq_sub.mpr hls
    have hswap_br : B (β d) (subAdjacentBracket μ α β u (β z)) =
        B (β d) (μ u (β z)) - B (β z) (μ u (β d)) := by
      rw [subAdjacentBracket_apply, map_sub]
      congr 1
      have hi := quadratic_inv_mul_unshifted h (β z) u (β d)
      have hc1 : β (α.symm (β z)) = α.symm (β (β z)) := (hsc_l (β z)).symm
      rw [hc1] at hi
      rw [h.symm.eq (β d), ← hi]
    rw [hswap_br, hls_z, hls_d]
    simp only [map_sub]
    have hx := hpair_comm x y (β z) (β d)
    have hy := hpair_comm y x (β z) (β d)
    simp only [β.symm_apply_apply] at hx hy
    rw [hx, hy, sub_self]
  have hmemC : ∀ y z : A,
      subAdjacentBracket μ α β (β y) (α z) ∈ lieCenter (subAdjacentBracket μ α β) := by
    intro y z
    rw [mem_lieCenter_iff]
    intro w
    exact hbr_nilp y z w
  refine ⟨hmemC, fun x y z ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨x₀, rfl⟩ := β.surjective x
    obtain ⟨y₀, rfl⟩ := α.surjective y
    exact hbr_nilp x₀ y₀ z
  · obtain ⟨x₀, rfl⟩ := β.surjective x
    obtain ⟨y₀, rfl⟩ := β.surjective y
    obtain ⟨z₀, rfl⟩ := α.surjective z
    obtain ⟨w, hw⟩ := α.surjective (subAdjacentBracket μ α β (β y₀) (α z₀))
    have hsub := IsRegularBiHomNovikov.subAdjacent_isBiHomLie
      { toIsBiHomNovikov := h.toIsBiHomNovikov }
    have hsk : subAdjacentBracket μ α β (β x₀) (α w) =
        -subAdjacentBracket μ α β (β w) (α x₀) := by
      simpa only [LinearEquiv.coe_coe] using hsub.bihom_skew x₀ w
    rw [← hw, hsk]
    have hnilp_w : subAdjacentBracket μ α β (β w) (α x₀) = 0 := by
      have hbw' : subAdjacentBracket μ α β (β w) (α x₀) =
          β (α.symm (subAdjacentBracket μ α β (α w) (α (β.symm (α x₀))))) := by
        have hba := hal.subAdjacent_isBiHomAlg
        have hs1 : α.symm (subAdjacentBracket μ α β (α w) (α (β.symm (α x₀)))) =
            subAdjacentBracket μ α β w (β.symm (α x₀)) := by
          have hs := hba.symm_map_mul_left (α w) (α (β.symm (α x₀)))
          simpa only [LinearEquiv.coe_coe, α.symm_apply_apply] using hs
        have hs2 : β (subAdjacentBracket μ α β w (β.symm (α x₀))) =
            subAdjacentBracket μ α β (β w) (β (β.symm (α x₀))) := by
          simpa only [LinearEquiv.coe_coe] using hba.map_mul_right w (β.symm (α x₀))
        rw [hs1, hs2, β.apply_symm_apply]
      rw [hbw', hw, hbr_nilp y₀ z₀ (α (β.symm (α x₀))), map_zero, map_zero]
    rw [hnilp_w, neg_zero]

private lemma commutator_center_of_left_mul_swap
    {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticBiHomNovikov μ α.toLinearMap β.toLinearMap B)
    (hswap : ∀ y z u : A, μ (α (β y)) (μ (α z) u) = μ (α (β z)) (μ (α y) u)) :
    (∀ y z : A, subAdjacentBracket μ α β (β y) (α z) ∈ algCenter μ) ∧
      (∀ y z : A,
        subAdjacentBracket μ α β (β y) (α z) ∈ lieCenter (subAdjacentBracket μ α β)) ∧
      (∀ x y z : A,
        subAdjacentBracket μ α β (subAdjacentBracket μ α β x y) z = 0 ∧
          subAdjacentBracket μ α β x (subAdjacentBracket μ α β y z) = 0) := by
  have hal := h.toIsBiHomNovikov.toIsBiHomAlg
  have hcomm : ∀ x : A, α (β x) = β (α x) := fun x ↦ hal.comm_apply x
  have hsc_l : ∀ x : A, α.symm (β x) = β (α.symm x) := fun x ↦ hal.symm_comm_left x
  have hright_ann : ∀ y z u : A, μ (subAdjacentBracket μ α β (β y) (α z)) u = 0 := by
    intro y z u'
    obtain ⟨u, rfl⟩ := β.surjective u'
    have hls : μ (μ (β y) (α z)) (β u) - μ (α (β y)) (μ (α z) u) =
        μ (μ (β z) (α y)) (β u) - μ (α (β z)) (μ (α y) u) := by
      simpa only [LinearEquiv.coe_coe] using h.bihom_left_symm y z u
    rw [hswap y z u] at hls
    have hmul_eq : μ (μ (β y) (α z)) (β u) = μ (μ (β z) (α y)) (β u) := sub_left_inj.mp hls
    rw [subAdjacentBracket_twisted hal, map_sub, LinearMap.sub_apply]
    exact sub_eq_zero.mpr hmul_eq
  have hleft_ann : ∀ u y z : A, μ u (subAdjacentBracket μ α β (β y) (α z)) = 0 := by
    intro u y z
    apply h.nondeg.2
    intro d
    set br := subAdjacentBracket μ α β (β y) (α z)
    have hbr_map : β (α.symm br) =
        subAdjacentBracket μ α β (β (β (α.symm y))) (α (β (α.symm z))) := by
      have hsub := hal.subAdjacent_isBiHomAlg
      dsimp only [br]
      have hs1 : α.symm (subAdjacentBracket μ α β (β y) (α z)) =
          subAdjacentBracket μ α β (α.symm (β y)) (α.symm (α z)) :=
        hsub.symm_map_mul_left (β y) (α z)
      have hs2 : β (subAdjacentBracket μ α β (α.symm (β y)) (α.symm (α z))) =
          subAdjacentBracket μ α β (β (α.symm (β y))) (β (α.symm (α z))) :=
        hsub.map_mul_right (α.symm (β y)) (α.symm (α z))
      have hz : β z = α (β (α.symm z)) := by rw [hcomm, α.apply_symm_apply]
      rw [hs1, hs2, α.symm_apply_apply, hsc_l y, hz]
    calc
      B d (μ u br) = B (μ (β (α.symm d)) (α (β.symm u))) br :=
        quadratic_inv_mul_unshifted h d u br
      _ = B br (μ (β (α.symm d)) (α (β.symm u))) := h.symm.eq _ _
      _ = B (μ (β (α.symm br)) (α (β.symm (β (α.symm d))))) (α (β.symm u)) :=
          quadratic_inv_mul_unshifted h br (β (α.symm d)) (α (β.symm u))
      _ = 0 := by
          rw [hbr_map, hright_ann (β (α.symm y)) (β (α.symm z)), map_zero, LinearMap.zero_apply]
  have hmemZ : ∀ y z : A, subAdjacentBracket μ α β (β y) (α z) ∈ algCenter μ := by
    intro y z
    rw [mem_algCenter_iff]
    intro u
    exact ⟨hright_ann y z u, hleft_ann u y z⟩
  exact ⟨hmemZ, (h.subAdjacent_twoStepNilpotent).1, (h.subAdjacent_twoStepNilpotent).2⟩

/-- **Theorem 3.6 (involutive right automorphism `β² = id`)**: for any regular quadratic
BiHom-Novikov algebra `(A, μ, α, β, B)` where `β` is an involution (`β² = id`) and `α` is an
arbitrary commuting automorphism, every commutator `[β(y), α(z)]` lies in `algCenter μ` and in
`lieCenter (subAdjacentBracket μ α β)`, and `HLie(A)` is 2-step nilpotent. -/
theorem IsQuadraticBiHomNovikov.commutator_mem_center_and_twoStepNilpotent_of_invol_right
    {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticBiHomNovikov μ α.toLinearMap β.toLinearMap B)
    (hβ_inv : ∀ x : A, β (β x) = x) :
    (∀ y z : A, subAdjacentBracket μ α β (β y) (α z) ∈ algCenter μ) ∧
      (∀ y z : A,
        subAdjacentBracket μ α β (β y) (α z) ∈ lieCenter (subAdjacentBracket μ α β)) ∧
      (∀ x y z : A,
        subAdjacentBracket μ α β (subAdjacentBracket μ α β x y) z = 0 ∧
          subAdjacentBracket μ α β x (subAdjacentBracket μ α β y z) = 0) := by
  have hal := h.toIsBiHomNovikov.toIsBiHomAlg
  refine commutator_center_of_left_mul_swap h fun y z u ↦ ?_
  have hc := quadratic_left_comm_twisted h (α (β y)) (α z) u
  have hβsymm : ∀ w : A, β.symm w = β w := fun w ↦ by
    apply β.injective
    rw [β.apply_symm_apply, hβ_inv]
  have hcomm_z : β (α z) = α (β z) := (hal.comm_apply z).symm
  have hcomm_by : β (α (β y)) = α (β (β y)) := (hal.comm_apply (β y)).symm
  rwa [hβsymm (α z), hcomm_z, hcomm_by, hβ_inv y] at hc

/-- **Theorem 3.6 (self-adjoint `β`)**: for any regular quadratic BiHom-Novikov algebra
`(A, μ, α, β, B)` with commuting automorphisms `α, β` where `β` is self-adjoint with respect to
`B` (`B(β(x), y) = B(x, β(y))`, half of `(3.3)`), every commutator `[β(y), α(z)]` lies in
`algCenter μ` and in `lieCenter (subAdjacentBracket μ α β)`, and `HLie(A)` is 2-step
nilpotent. -/
theorem IsQuadraticBiHomNovikov.commutator_mem_center_and_twoStepNilpotent_of_selfAdj_right
    {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticBiHomNovikov μ α.toLinearMap β.toLinearMap B)
    (hβ_self : ∀ x y : A, B (β x) y = B x (β y)) :
    (∀ y z : A, subAdjacentBracket μ α β (β y) (α z) ∈ algCenter μ) ∧
      (∀ y z : A,
        subAdjacentBracket μ α β (β y) (α z) ∈ lieCenter (subAdjacentBracket μ α β)) ∧
      (∀ x y z : A,
        subAdjacentBracket μ α β (subAdjacentBracket μ α β x y) z = 0 ∧
          subAdjacentBracket μ α β x (subAdjacentBracket μ α β y z) = 0) := by
  have hal := h.toIsBiHomNovikov.toIsBiHomAlg
  have hcomm : ∀ x : A, α (β x) = β (α x) := fun x ↦ hal.comm_apply x
  have hsc_l : ∀ x : A, α.symm (β x) = β (α.symm x) := fun x ↦ hal.symm_comm_left x
  have hsc_r : ∀ x : A, α (β.symm x) = β.symm (α x) := fun x ↦ hal.symm_comm_right x
  have hmr : ∀ x y : A, β (μ x y) = μ (β x) (β y) := fun x y ↦ hal.map_mul_right x y
  have hmul_sq_right : ∀ a b : A, μ a (β (β b)) = μ a b := by
    intro a b
    obtain ⟨u, hu⟩ := (α.symm.trans (β.trans β)).surjective a
    obtain ⟨v, hv⟩ := (β.symm.trans α).surjective b
    have hstep : ∀ w : A, B (μ (β (β (α.symm u))) (α (β.symm v))) w =
        B (μ (β (β (α.symm u))) (α (β v))) w := by
      intro w
      have h1 : β (α.symm (β u)) = β (β (α.symm u)) := by rw [hsc_l u]
      calc
        B (μ (β (β (α.symm u))) (α (β.symm v))) w
            = B (β u) (μ v w) := by
              rw [← h1]
              exact (quadratic_inv_mul_unshifted h (β u) v w).symm
        _ = B u (β (μ v w)) := hβ_self u (μ v w)
        _ = B u (μ (β v) (β w)) := by rw [hmr v w]
        _ = B (μ (β (α.symm u)) (α (β.symm (β v)))) (β w) :=
              quadratic_inv_mul_unshifted h u (β v) (β w)
        _ = B (β w) (μ (β (α.symm u)) (α v)) := by rw [β.symm_apply_apply, h.symm.eq]
        _ = B w (β (μ (β (α.symm u)) (α v))) := hβ_self w _
        _ = B (β (μ (β (α.symm u)) (α v))) w := h.symm.eq _ _
        _ = B (μ (β (β (α.symm u))) (β (α v))) w := by rw [hmr]
        _ = B (μ (β (β (α.symm u))) (α (β v))) w := by rw [hcomm v]
    have heq : μ (β (β (α.symm u))) (α (β.symm v)) = μ (β (β (α.symm u))) (α (β v)) :=
      sub_eq_zero.mp
        (h.nondeg.1 _ fun w ↦ by simp only [map_sub, LinearMap.sub_apply, sub_eq_zero, hstep w])
    have ha : β (β (α.symm u)) = a := by simpa only [LinearEquiv.trans_apply] using hu
    have hb : α (β.symm v) = b := by simpa only [LinearEquiv.trans_apply] using hv
    have hb2 : α (β v) = β (β b) := by
      rw [← hb, ← hcomm (β.symm v), β.apply_symm_apply, ← hcomm v]
    rw [ha, hb, hb2] at heq
    exact heq.symm
  have hmul_sq_left : ∀ a b : A, μ (β (β a)) b = μ a b := by
    intro a b
    apply sub_eq_zero.mp
    apply h.nondeg.1
    intro w
    simp only [map_sub, LinearMap.sub_apply, sub_eq_zero]
    have hc : α (β a) = β (β (α (β.symm a))) := by
      rw [← hcomm (β.symm a), β.apply_symm_apply, ← hcomm a]
    calc
      B (μ (β (β a)) b) w = B w (μ (β (β a)) b) := h.symm.eq _ _
      _ = B (μ (β (α.symm w)) (α (β.symm (β (β a))))) b :=
            quadratic_inv_mul_unshifted h w (β (β a)) b
      _ = B (μ (β (α.symm w)) (α (β a))) b := by rw [β.symm_apply_apply]
      _ = B (μ (β (α.symm w)) (β (β (α (β.symm a))))) b := by rw [hc]
      _ = B (μ (β (α.symm w)) (α (β.symm a))) b := by rw [hmul_sq_right]
      _ = B w (μ a b) := (quadratic_inv_mul_unshifted h w a b).symm
      _ = B (μ a b) w := h.symm.eq _ _
  refine commutator_center_of_left_mul_swap h fun y z u ↦ ?_
  have hc := quadratic_left_comm_twisted h (α (β y)) (α z) u
  have h1 : β.symm (α z) = α (β.symm z) := (hsc_r z).symm
  have h2 : μ (α (β.symm z)) (μ (β (α (β y))) u) = μ (α (β z)) (μ (α y) u) := by
    have ha1 : μ (β (α (β y))) u = μ (α y) u := by
      rw [hcomm y]
      exact hmul_sq_left (α y) u
    rw [ha1]
    have ha2 : β (β (α (β.symm z))) = α (β z) := by
      rw [← hcomm (β.symm z), β.apply_symm_apply, ← hcomm z]
    rw [← ha2, hmul_sq_left]
  rwa [h1, h2] at hc

end QuadraticTheorems

end Papers.arxiv_1712_08000
