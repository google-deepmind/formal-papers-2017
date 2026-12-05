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

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Core Structures and Predicates for BiHom-Novikov Algebras

This module defines the fundamental algebraic structures and predicates from Sections 1–3 of
Shuangjian Guo, Xiaohui Zhang, and Shengxiang Wang, *The construction and deformation of
BiHom-Novikov algebras* (`arXiv:1712.08000v1`), formulated over an arbitrary commutative ring `R`
on canonical `Mathlib` and `PaperLib` carriers (`LinearMap` bilinear maps, `LinearEquiv`,
`LinearMap.BilinForm`, and `LinearMap.IsLeftSymmetric`).

## Main declarations

- `Papers.arxiv_1712_08000.IsBiHomAlg`: multiplicative compatibility of two commuting
  endomorphisms `α, β : A →ₗ[R] A` with an `R`-bilinear multiplication `μ : A →ₗ[R] A →ₗ[R] A`.
- `Papers.arxiv_1712_08000.IsBiHomAssoc`, `Papers.arxiv_1712_08000.IsHomAssoc`:
  BiHom-associative and Hom-associative algebra predicates.
- `Papers.arxiv_1712_08000.IsBiHomLie`, `Papers.arxiv_1712_08000.IsHomLie`: BiHom-Lie and
  Hom-Lie algebra predicates.
- `Papers.arxiv_1712_08000.IsNovikov`, `Papers.arxiv_1712_08000.IsHomNovikov`,
  `Papers.arxiv_1712_08000.IsBiHomNovikov`: Novikov, Hom-Novikov, and BiHom-Novikov algebra
  predicates, together with specialization bridges (`IsBiHomNovikov.isNovikov_of_id`,
  `IsNovikov.isBiHomNovikov_id`, `IsBiHomNovikov.isHomNovikov_of_eq`).
- `Papers.arxiv_1712_08000.IsRegularBiHomNovikov`,
  `Papers.arxiv_1712_08000.IsInvolutiveBiHomNovikov`: regular (automorphism-twisted) and
  involutive BiHom-Novikov algebra predicates.
- `Papers.arxiv_1712_08000.IsBiHomRotaBaxterOp`: Rota–Baxter operators of weight `wt : R` on
  BiHom-algebras.
- `Papers.arxiv_1712_08000.algCenter`, `Papers.arxiv_1712_08000.lieCenter`: algebraic and
  BiHom-Lie centers as `Submodule R A`.
- `Papers.arxiv_1712_08000.swapBiHomNovikov_isRegular`,
  `Papers.arxiv_1712_08000.swapBiHomNovikov_isInvolutive`: non-trivial non-commutative
  intended-domain witnesses on `R × R`.

## Source correspondence

- `main.tex` (`arXiv:1712.08000v1`):
  - Section 1.1 (`main.tex:187-200`) — `IsBiHomAssoc`, `IsHomAssoc`
  - Section 1.2 (`main.tex:203-219`) — `IsBiHomLie`, `IsHomLie`
  - Section 1.3 (`main.tex:221-227`) — `IsHomNovikov`
  - Definition 2.1 (`main.tex:239-250`) — `IsBiHomNovikov`, `IsBiHomNovikov.isNovikov_of_id`,
    `IsNovikov.isBiHomNovikov_id`, `IsBiHomNovikov.isHomNovikov_of_eq`
  - Definition 2.4 (`main.tex:296-300`) — `IsRegularBiHomNovikov`, `IsInvolutiveBiHomNovikov`
  - Definition 2.9 (`main.tex:404-409`) — `IsBiHomRotaBaxterOp`
  - Section 3 (`main.tex:537-547`) — `algCenter`, `lieCenter`

## Formalization notes

All definitions recorded in this module match the compiled preprint directly (generalized from a
field `K` to an arbitrary commutative ring `R`); see `README.md` (`## Formalization Notes`) for
clarifications and counterexamples concerning downstream theorem hypotheses and Section 4
coboundary formulas.
-/

@[expose] public section

namespace Papers.arxiv_1712_08000

/-! ### 1. BiHom-Algebras, BiHom-Associative, and BiHom-Lie Structures -/

section BiHomCore

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-bilinear multiplication `μ : A →ₗ[R] A →ₗ[R] A` together with two commuting
multiplicative `R`-linear endomorphisms `α, β : A →ₗ[R] A` forms a *BiHom-algebra*. -/
structure IsBiHomAlg (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) : Prop where
  /-- Structure endomorphisms `α` and `β` commute: `α ∘ β = β ∘ α`. -/
  comm : α ∘ₗ β = β ∘ₗ α
  /-- `α` is multiplicative: `α (μ x y) = μ (α x) (α y)`. -/
  map_mul_left (x y : A) : α (μ x y) = μ (α x) (α y)
  /-- `β` is multiplicative: `β (μ x y) = μ (β x) (β y)`. -/
  map_mul_right (x y : A) : β (μ x y) = μ (β x) (β y)

/-- Pointwise commutativity `α (β x) = β (α x)` extracted from `IsBiHomAlg`. -/
theorem IsBiHomAlg.comm_apply {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    (h : IsBiHomAlg μ α β) (x : A) : α (β x) = β (α x) :=
  LinearMap.congr_fun h.comm x

/-- Inverse commutativity `α.symm (β x) = β (α.symm x)` for invertible structure maps. -/
theorem IsBiHomAlg.symm_comm_left {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A} {β : A →ₗ[R] A}
    (h : IsBiHomAlg μ α.toLinearMap β) (x : A) : α.symm (β x) = β (α.symm x) := by
  apply α.injective
  have hc := h.comm_apply (α.symm x)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hc ⊢
  exact hc.symm

/-- Inverse commutativity `α (β.symm x) = β.symm (α x)` for invertible structure maps. -/
theorem IsBiHomAlg.symm_comm_right {μ : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} {β : A ≃ₗ[R] A}
    (h : IsBiHomAlg μ α β.toLinearMap) (x : A) : α (β.symm x) = β.symm (α x) := by
  apply β.injective
  have hc := h.comm_apply (β.symm x)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hc ⊢
  exact hc.symm

/-- Double-inverse commutativity `α.symm (β.symm x) = β.symm (α.symm x)`. -/
theorem IsBiHomAlg.symm_comm_symm {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A}
    (h : IsBiHomAlg μ α.toLinearMap β.toLinearMap) (x : A) :
    α.symm (β.symm x) = β.symm (α.symm x) := by
  apply α.injective
  have hc := h.symm_comm_right (α.symm x)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hc ⊢
  exact hc.symm

/-- Multiplicativity of `α.symm` on `μ` when `α` is an automorphism. -/
theorem IsBiHomAlg.symm_map_mul_left {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A} {β : A →ₗ[R] A}
    (h : IsBiHomAlg μ α.toLinearMap β) (x y : A) :
    α.symm (μ x y) = μ (α.symm x) (α.symm y) := by
  apply α.injective
  have hm := h.map_mul_left (α.symm x) (α.symm y)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hm ⊢
  exact hm.symm

/-- Multiplicativity of `β.symm` on `μ` when `β` is an automorphism. -/
theorem IsBiHomAlg.symm_map_mul_right {μ : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} {β : A ≃ₗ[R] A}
    (h : IsBiHomAlg μ α β.toLinearMap) (x y : A) :
    β.symm (μ x y) = μ (β.symm x) (β.symm y) := by
  apply β.injective
  have hm := h.map_mul_right (β.symm x) (β.symm y)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hm ⊢
  exact hm.symm

/-- A *BiHom-associative algebra* `(A, μ, α, β)` satisfies BiHom-multiplicativity together with
twisted associativity `μ (α a) (μ a' a'') = μ (μ a a') (β a'')`. -/
structure IsBiHomAssoc (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) : Prop
    extends IsBiHomAlg μ α β where
  /-- BiHom-associativity identity `α(a)(a'a'') = (aa')β(a'')`. -/
  bihom_assoc (a a' a'' : A) : μ (α a) (μ a' a'') = μ (μ a a') (β a'')

/-- A *Hom-associative algebra* `(A, μ, α)` is a BiHom-associative algebra with `β = α`. -/
def IsHomAssoc (μ : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) : Prop :=
  IsBiHomAssoc μ α α

/-- Characterizing equivalence for `IsHomAssoc`. -/
@[simp, grind =] theorem isHomAssoc_iff {μ : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} :
    IsHomAssoc μ α ↔ IsBiHomAssoc μ α α := Iff.rfl

/-- A *BiHom-Lie algebra* `(L, [·, ·], α, β)` consists of commuting multiplicative endomorphisms
`α, β` and an `R`-bilinear bracket `br` satisfying BiHom-skew-symmetry and the BiHom-Jacobi
identity. -/
structure IsBiHomLie (br : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) : Prop
    extends IsBiHomAlg br α β where
  /-- BiHom-skew-symmetry `[β(a), α(a')] = -[β(a'), α(a)]`. -/
  bihom_skew (a a' : A) : br (β a) (α a') = -br (β a') (α a)
  /-- BiHom-Jacobi identity. -/
  bihom_jacobi (a a' a'' : A) :
    br (β (β a)) (br (β a') (α a'')) + br (β (β a')) (br (β a'') (α a)) +
      br (β (β a'')) (br (β a) (α a')) = 0

/-- A *Hom-Lie algebra* `(L, [·, ·], α)` satisfies multiplicativity of `α`, skew-symmetry
`[a, a'] = -[a', a]`, and the Hom-Jacobi identity `[α(a), [a', a'']] + cyclic = 0`. -/
structure IsHomLie (br : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) : Prop where
  /-- `α` is multiplicative with respect to the bracket. -/
  map_bracket (a a' : A) : α (br a a') = br (α a) (α a')
  /-- Skew-symmetry `[a, a'] = -[a', a]`. -/
  skew (a a' : A) : br a a' = -br a' a
  /-- Hom-Jacobi identity `[α(a), [a', a'']] + [α(a'), [a'', a]] + [α(a''), [a, a']] = 0`. -/
  hom_jacobi (a a' a'' : A) :
    br (α a) (br a' a'') + br (α a') (br a'' a) + br (α a'') (br a a') = 0

/-- Every Hom-Lie algebra `(L, [·, ·], α)` is a BiHom-Lie algebra `(L, [·, ·], α, α)`. -/
theorem IsHomLie.toBiHomLie {br : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
    (h : IsHomLie br α) : IsBiHomLie br α α where
  comm := rfl
  map_mul_left := h.map_bracket
  map_mul_right := h.map_bracket
  bihom_skew a a' := h.skew (α a) (α a')
  bihom_jacobi a a' a'' := by
    have hj := h.hom_jacobi (α a) (α a') (α a'')
    simpa only [← h.map_bracket] using hj

/-- Conversely, a BiHom-Lie algebra `(L, [·, ·], α, α)` with bijective `α` is a Hom-Lie algebra. -/
theorem IsBiHomLie.toHomLie_of_bijective {br : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    (h : IsBiHomLie br α.toLinearMap α.toLinearMap) : IsHomLie br α.toLinearMap where
  map_bracket := h.map_mul_left
  skew a a' := by
    simpa only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
      h.bihom_skew (α.symm a) (α.symm a')
  hom_jacobi a a' a'' := by
    have hj := h.bihom_jacobi (α.symm a) (α.symm a') (α.symm a'')
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hj
    exact hj

/-! ### 2. Novikov, Hom-Novikov, and BiHom-Novikov Algebras -/

/-- An ordinary *Novikov algebra* `(A, μ)` is a left-symmetric `R`-bilinear multiplication whose
right multiplications commute: `(xy)z = (xz)y`. -/
structure IsNovikov (μ : A →ₗ[R] A →ₗ[R] A) : Prop where
  /-- Left-symmetry `(xy)z - x(yz) = (yx)z - y(xz)`. -/
  left_symm : LinearMap.IsLeftSymmetric μ
  /-- Right-commutativity `(xy)z = (xz)y`. -/
  right_comm (x y z : A) : μ (μ x y) z = μ (μ x z) y

/-- A *Hom-Novikov algebra* `(A, μ, α)` satisfies multiplicativity of `α`, Hom-right-commutativity
`(xy)α(z) = (xz)α(y)`, and Hom-left-symmetry `(xy)α(z) - α(x)(yz) = (yx)α(z) - α(y)(xz)`. -/
structure IsHomNovikov (μ : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) : Prop where
  /-- `α` is multiplicative. -/
  map_mul (x y : A) : α (μ x y) = μ (α x) (α y)
  /-- Hom-right-commutativity `(xy)α(z) = (xz)α(y)`. -/
  hom_right_comm (x y z : A) : μ (μ x y) (α z) = μ (μ x z) (α y)
  /-- Hom-left-symmetry `(xy)α(z) - α(x)(yz) = (yx)α(z) - α(y)(xz)`. -/
  hom_left_symm (x y z : A) :
    μ (μ x y) (α z) - μ (α x) (μ y z) = μ (μ y x) (α z) - μ (α y) (μ x z)

/-- A *BiHom-Novikov algebra* `(A, μ, α, β)` (Definition 2.1) consists of a BiHom-algebra
`(A, μ, α, β)` satisfying BiHom-right-commutativity `(xy)α(z) = (xz)α(y)` and
BiHom-left-symmetry `(β(x)α(y))β(z) - αβ(x)(α(y)z) = (β(y)α(x))β(z) - αβ(y)(α(x)z)`. -/
structure IsBiHomNovikov (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) : Prop
    extends IsBiHomAlg μ α β where
  /-- Equation (2.2): BiHom-right-commutativity `(xy)α(z) = (xz)α(y)`. -/
  bihom_right_comm (x y z : A) : μ (μ x y) (α z) = μ (μ x z) (α y)
  /-- Equation (2.3): BiHom-left-symmetry. -/
  bihom_left_symm (x y z : A) :
    μ (μ (β x) (α y)) (β z) - μ (α (β x)) (μ (α y) z) =
      μ (μ (β y) (α x)) (β z) - μ (α (β y)) (μ (α x) z)

/-- Setting `α = β = LinearMap.id` in a BiHom-Novikov algebra recovers a Novikov algebra. -/
theorem IsBiHomNovikov.isNovikov_of_id {μ : A →ₗ[R] A →ₗ[R] A}
    (h : IsBiHomNovikov μ LinearMap.id LinearMap.id) : IsNovikov μ where
  left_symm x y z := by
    simpa only [LinearMap.mulAssociator_apply, LinearMap.id_apply] using h.bihom_left_symm x y z
  right_comm x y z := by
    simpa only [LinearMap.id_apply] using h.bihom_right_comm x y z

/-- Every ordinary Novikov algebra is a BiHom-Novikov algebra with `α = β = LinearMap.id`. -/
theorem IsNovikov.isBiHomNovikov_id {μ : A →ₗ[R] A →ₗ[R] A}
    (h : IsNovikov μ) : IsBiHomNovikov μ LinearMap.id LinearMap.id where
  comm := rfl
  map_mul_left _ _ := rfl
  map_mul_right _ _ := rfl
  bihom_right_comm x y z := h.right_comm x y z
  bihom_left_symm x y z := by
    simpa only [LinearMap.id_apply, LinearMap.mulAssociator_apply] using h.left_symm x y z

/-- Every Hom-Novikov algebra `(A, μ, α)` defines a BiHom-Novikov algebra `(A, μ, α, α)`. -/
theorem IsHomNovikov.isBiHomNovikov {μ : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
    (h : IsHomNovikov μ α) : IsBiHomNovikov μ α α where
  comm := rfl
  map_mul_left := h.map_mul
  map_mul_right := h.map_mul
  bihom_right_comm := h.hom_right_comm
  bihom_left_symm x y z := by
    have hls := h.hom_left_symm (α x) (α y) z
    simpa only [← h.map_mul] using hls

/-- Conversely, a BiHom-Novikov algebra `(A, μ, α, α)` with bijective `α` is a Hom-Novikov
algebra. -/
theorem IsBiHomNovikov.isHomNovikov_of_eq {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    (h : IsBiHomNovikov μ α.toLinearMap α.toLinearMap) : IsHomNovikov μ α.toLinearMap where
  map_mul := h.map_mul_left
  hom_right_comm := h.bihom_right_comm
  hom_left_symm x y z := by
    have hls := h.bihom_left_symm (α.symm x) (α.symm y) z
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hls
    exact hls

/-- A BiHom-Novikov algebra `(A, μ, α, β)` is *regular* (Definition 2.4(i)) if `α` and `β` are
`R`-linear automorphisms. -/
structure IsRegularBiHomNovikov (μ : A →ₗ[R] A →ₗ[R] A) (α β : A ≃ₗ[R] A) : Prop
    extends IsBiHomNovikov μ α.toLinearMap β.toLinearMap

/-- A BiHom-Novikov algebra `(A, μ, α, β)` is *involutive* (Definition 2.4(ii)) if `α` and `β`
are involutions: `α ∘ α = id` and `β ∘ β = id`. -/
structure IsInvolutiveBiHomNovikov (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) : Prop
    extends IsBiHomNovikov μ α β where
  /-- `α` is an involution: `α (α x) = x`. -/
  invol_left (x : A) : α (α x) = x
  /-- `β` is an involution: `β (β x) = x`. -/
  invol_right (x : A) : β (β x) = x

/-- The linear automorphism associated to an involutive linear endomorphism `α` (`α (α x) = x`). -/
def involutiveEquiv (α : A →ₗ[R] A) (hα : ∀ x : A, α (α x) = x) : A ≃ₗ[R] A where
  toFun := α
  invFun := α
  left_inv := hα
  right_inv := hα
  map_add' := α.map_add
  map_smul' := α.map_smul

@[simp, grind =] theorem involutiveEquiv_apply (α : A →ₗ[R] A) (hα : ∀ x : A, α (α x) = x) (x : A) :
    involutiveEquiv α hα x = α x := rfl

@[simp, grind =] theorem involutiveEquiv_symm_apply (α : A →ₗ[R] A) (hα : ∀ x : A, α (α x) = x)
    (x : A) : (involutiveEquiv α hα).symm x = α x := rfl

/-- Every involutive BiHom-Novikov algebra is regular via `involutiveEquiv`. -/
theorem IsInvolutiveBiHomNovikov.toRegular {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    (h : IsInvolutiveBiHomNovikov μ α β) :
    IsRegularBiHomNovikov μ (involutiveEquiv α h.invol_left) (involutiveEquiv β h.invol_right) where
  comm := h.comm
  map_mul_left := h.map_mul_left
  map_mul_right := h.map_mul_right
  bihom_right_comm := h.bihom_right_comm
  bihom_left_symm := h.bihom_left_symm

/-! ### 3. Rota–Baxter Operators and Centers -/

/-- A *Rota–Baxter operator of weight `wt : R`* (Definition 2.9) on a BiHom-algebra `(A, μ, α, β)`
is an `R`-linear endomorphism `P : A →ₗ[R] A` satisfying
`P(x) * P(y) = P(P(x) * y + x * P(y) + wt • (x * y))`. -/
structure IsBiHomRotaBaxterOp (μ : A →ₗ[R] A →ₗ[R] A) (wt : R) (P : A →ₗ[R] A) : Prop where
  /-- Rota–Baxter identity of weight `wt`. -/
  map_mul_rb (x y : A) : μ (P x) (P y) = P (μ (P x) y + μ x (P y) + wt • μ x y)

/-- Characterizing equivalence for `IsBiHomRotaBaxterOp`. -/
@[simp, grind =] theorem isBiHomRotaBaxterOp_iff {μ : A →ₗ[R] A →ₗ[R] A} {wt : R}
    {P : A →ₗ[R] A} :
    IsBiHomRotaBaxterOp μ wt P ↔
      ∀ x y : A, μ (P x) (P y) = P (μ (P x) y + μ x (P y) + wt • μ x y) :=
  ⟨fun h ↦ h.map_mul_rb, fun h ↦ ⟨h⟩⟩

/-- The center `Z(A) = {x ∈ A | ∀ y, x * y = 0 ∧ y * x = 0}` of a bilinear multiplication `μ`. -/
def algCenter (μ : A →ₗ[R] A →ₗ[R] A) : Submodule R A where
  carrier := {x : A | ∀ y : A, μ x y = 0 ∧ μ y x = 0}
  zero_mem' y := by simp
  add_mem' hx hy y := by
    refine ⟨?_, ?_⟩
    · rw [map_add, LinearMap.add_apply, (hx y).1, (hy y).1, add_zero]
    · rw [map_add, (hx y).2, (hy y).2, add_zero]
  smul_mem' r x hx y := by
    refine ⟨?_, ?_⟩
    · rw [map_smul, LinearMap.smul_apply, (hx y).1, smul_zero]
    · rw [map_smul, (hx y).2, smul_zero]

/-- Membership characterization for `algCenter`. -/
@[simp, grind =] theorem mem_algCenter_iff {μ : A →ₗ[R] A →ₗ[R] A} {x : A} :
    x ∈ algCenter μ ↔ ∀ y : A, μ x y = 0 ∧ μ y x = 0 := Iff.rfl

/-- The center `C(L) = {x ∈ L | ∀ y, [x, y] = 0}` of a bilinear bracket `br`. -/
def lieCenter (br : A →ₗ[R] A →ₗ[R] A) : Submodule R A where
  carrier := {x : A | ∀ y : A, br x y = 0}
  zero_mem' y := by simp
  add_mem' hx hy y := by rw [map_add, LinearMap.add_apply, hx y, hy y, add_zero]
  smul_mem' r x hx y := by rw [map_smul, LinearMap.smul_apply, hx y, smul_zero]

/-- Membership characterization for `lieCenter`. -/
@[simp, grind =] theorem mem_lieCenter_iff {br : A →ₗ[R] A →ₗ[R] A} {x : A} :
    x ∈ lieCenter br ↔ ∀ y : A, br x y = 0 := Iff.rfl

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section Witness

variable (R)

/-- Swap involution `(x₁, x₂) ↦ (x₂, x₁)` on `R × R`. -/
def swapEnd : (R × R) →ₗ[R] (R × R) where
  toFun p := (p.2, p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem swapEnd_apply (p : R × R) : swapEnd R p = (p.2, p.1) := rfl

/-- Twisted non-commutative multiplication `(x₁, x₂) ⋆ (y₁, y₂) = (x₂ y₁, x₁ y₂)` on `R × R`. -/
def swapTwistedMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) where
  toFun x :=
    { toFun := fun y ↦ (x.2 * y.1, x.1 * y.2)
      map_add' := fun y₁ y₂ ↦ by ext <;> simp [mul_add]
      map_smul' := fun r y ↦ by ext <;> simp [mul_left_comm] }
  map_add' x₁ x₂ := by ext <;> simp [add_mul]
  map_smul' r x := by ext <;> simp [mul_assoc]

@[simp, grind =] theorem swapTwistedMul_apply (x y : R × R) :
    swapTwistedMul R x y = (x.2 * y.1, x.1 * y.2) := rfl

/-- `swapTwistedMul R` with `α = swapEnd R` and `β = LinearMap.id` is an involutive
BiHom-Novikov algebra (non-commutative whenever `R` is nontrivial). -/
theorem swapBiHomNovikov_isInvolutive :
    IsInvolutiveBiHomNovikov (swapTwistedMul R) (swapEnd R) LinearMap.id where
  comm := by ext <;> rfl
  map_mul_left x y := by ext <;> simp [mul_comm]
  map_mul_right x y := rfl
  bihom_right_comm x y z := by ext <;> simp [mul_left_comm, mul_comm]
  bihom_left_symm x y z := by ext <;> simp [mul_left_comm, mul_comm]
  invol_left x := by ext <;> rfl
  invol_right _ := rfl

/-- `swapTwistedMul R` is a regular BiHom-Novikov algebra with distinct structure automorphisms
`α ≠ β` over any nontrivial commutative ring `R`. -/
theorem swapBiHomNovikov_isRegular :
    IsRegularBiHomNovikov (swapTwistedMul R)
      (involutiveEquiv (swapEnd R) (swapBiHomNovikov_isInvolutive R).invol_left)
      (involutiveEquiv LinearMap.id (swapBiHomNovikov_isInvolutive R).invol_right) :=
  (swapBiHomNovikov_isInvolutive R).toRegular

end Witness

end BiHomCore

end Papers.arxiv_1712_08000
