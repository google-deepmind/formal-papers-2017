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

public import PaperLib.Algebra.Lie.Frobenius.Deformation
public import Papers.arxiv_1712_08000.Constructions

/-!
# 1-Parameter Formal Deformations of BiHom-Novikov Algebras (Section 4)

This module formalizes Section 4 of Shuangjian Guo, Xiaohui Zhang, and Shengxiang Wang,
*The construction and deformation of BiHom-Novikov algebras* (`arXiv:1712.08000v1`), on canonical
`FormalSeriesModule R A` power-series modules from `PaperLib.Algebra.Lie.Frobenius.Deformation`:

- **Definition 4.1**: `n`-BiHom-cochains (`IsBiHomCochain1`, `IsBiHomCochain2`, `IsBiHomCochain3`).
- **Definition 4.2** and **Theorem 4.3**: low-degree coboundary operators `coboundary1` and
  `coboundary2`, the BiHom-circle product `biHomCircle`, closure on BiHom-cochains
  (`coboundary1_mem`, `biHomCircle_mem`, `coboundary2_mem`), and `δ²_hom ∘ δ¹_hom = 0`
  (`coboundary2_coboundary1_eq_zero`), plus 2-cocycles, 2-coboundaries, and the second cohomology
  module `SecondCohomology`.
- **Definition 4.4**: 1-parameter formal deformations (`IsFormalDeformation`) on
  `FormalSeriesModule R A`, coefficient-by-coefficient deformation equations `(4.8)–(4.9)`, the
  unnumbered circle-sum identity (`main.tex:680`), and `(4.16)–(4.17)`
  (`IsFormalDeformation.coeff_right_comm`, `IsFormalDeformation.coeff_circle_sum`,
  `IsFormalDeformation.infinitesimal_cocycle`, `IsFormalDeformation.higher_coboundary`).
- **Example 4.5** and **Theorem 4.6**: derivation-twisted infinitesimal 2-cocycle for arbitrary
  commuting `α, β` (`infinitesimalDerivation_isCocycle`, `infinitesimalDerivation_right_comm`),
  twisted 1-parameter derivation deformation (`twistedDerivationDeformationMul`,
  `twistedDerivationDeformation_isBiHomNovikov`), and untwisted `α = β = id` deformation
  (`exactDerivationDeformationMul`, `exactDerivationDeformation_isBiHomNovikov`).
- **Definition 4.7**, **Theorem 4.8**, and **Theorem 4.9**: equivalence of formal deformations
  (`FormalIsomorphism`, `AreEquivalentDeformations`), analytical rigidity (`IsAnalyticallyRigid`),
  cohomological invariance of the infinitesimal class
  (`AreEquivalentDeformations.infinitesimal_cohomologous`), and Gerstenhaber-type rigidity when
  `H²_{α,β}(A, A) = 0` (`IsRegularBiHomNovikov.analyticallyRigid_of_trivialSecondCohomology`).

## Formalization notes

- Definition 4.2 (`main.tex:587-592`) prints a spurious `α⁻¹β` twist in `δ¹_hom`,
  `+ β(x₂) * f(x₁, x₃)` instead of `- β(x₂) * f(x₁, x₃)` in `δ²_hom`, and untwisted terms
  `f(x₁, x₂) * β(x₃)` and `f(x₂, x₁) * β(x₃)`, contradicting equation `(4.16)` (`main.tex:684`;
  rewritten at `main.tex:693`) and the unnumbered degree-`1` equivalence identity in the proof of
  Theorem 4.8 (`main.tex:739`); we formalize the canonical deformation-theoretic coboundaries
  matching `(4.16)` and `main.tex:693` (see `Papers/arxiv_1712_08000/Errata.lean` for a
  counterexample to the printed formula).
- Equations `(4.8)–(4.9)` (`main.tex:638-640`) omit `∑_{i+j=n}`, `(4.17)` (`main.tex:688`) ends
  with `G_{n-1} ∘_{α,β} G_0` instead of `G_{n-1} ∘_{α,β} G_1`, and Definition 4.7 / Theorem 4.8
  (`main.tex:702, 719`) write `G_0(α⁻¹β(x), y)` instead of `G_0(x, y)`.
- Example 4.5 / Theorem 4.6 (`main.tex:654-671`): `G₁(x, y) = α(x) * β(y)` is a `2`-BiHom-cocycle
  (and satisfies `(4.10)–(4.13)`) for all commuting `α, β` and commuting derivation `D`, and the
  matching twisted perturbation `α(x) D(β(y)) + ξ α(x) β(y)` defines a BiHom-Novikov algebra for
  every scalar `ξ`, whereas literal equation `(4.15)` (`α(x) D(β(y)) + ξ x y`) holds for all `ξ`
  when `α = β = id` and fails in general when `α ≠ id` (see `Papers/arxiv_1712_08000/Errata.lean`).
-/

@[expose] public section

open scoped PowerSeries

namespace Papers.arxiv_1712_08000

section Cochains

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- **Definition 4.1 (`n = 1`)**: a `1`-BiHom-cochain `f : A →ₗ[R] A` commutes with `α` and `β`. -/
def IsBiHomCochain1 (α β : A →ₗ[R] A) (f : A →ₗ[R] A) : Prop :=
  (∀ x : A, α (f x) = f (α x)) ∧ ∀ x : A, β (f x) = f (β x)

/-- **Definition 4.1 (`n = 2`)**: a `2`-BiHom-cochain `f : A →ₗ[R] A →ₗ[R] A` commutes with `α`
and `β`. -/
def IsBiHomCochain2 (α β : A →ₗ[R] A) (f : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y : A, α (f x y) = f (α x) (α y)) ∧ ∀ x y : A, β (f x y) = f (β x) (β y)

/-- **Definition 4.1 (`n = 3`)**: a `3`-BiHom-cochain `f : A →ₗ[R] A →ₗ[R] A →ₗ[R] A` commutes with
`α` and `β`. -/
def IsBiHomCochain3 (α β : A →ₗ[R] A) (f : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y z : A, α (f x y z) = f (α x) (α y) (α z)) ∧
    ∀ x y z : A, β (f x y z) = f (β x) (β y) (β z)

/-- **Definition 4.2 (`δ¹_hom`)**: the `1`-coboundary operator
`(δ¹_hom f)(x, y) = μ(x, f(y)) + μ(f(x), y) - f(μ(x, y))`. -/
def coboundary1 (μ : A →ₗ[R] A →ₗ[R] A) (f : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦ μ x (f y) + μ (f x) y - f (μ x y)
      map_add' := fun y₁ y₂ ↦ by simp [map_add]; abel
      map_smul' := fun r y ↦ by simp [map_smul, smul_add, smul_sub] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [map_add]; abel
  map_smul' r x := LinearMap.ext fun y ↦ by simp [map_smul, smul_add, smul_sub]

@[simp] theorem coboundary1_apply (μ : A →ₗ[R] A →ₗ[R] A) (f : A →ₗ[R] A) (x y : A) :
    coboundary1 μ f x y = μ x (f y) + μ (f x) y - f (μ x y) := rfl

/-- The `BiHom`-circle product `(f ∘_{α,β} g)(x, y, z)` (`main.tex:674-676`):
`f(α(β(x)), g(α(y), z)) - f(g(β(x), α(y)), β(z)) - f(α(β(y)), g(α(x), z)) + f(g(β(y), α(x)), β(z))`.
-/
def biHomCircle (α β : A →ₗ[R] A) (f g : A →ₗ[R] A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦
            f (α (β x)) (g (α y) z) - f (g (β x) (α y)) (β z) -
              f (α (β y)) (g (α x) z) + f (g (β y) (α x)) (β z)
          map_add' := fun z₁ z₂ ↦ by simp [map_add]; abel
          map_smul' := fun r z ↦ by simp [map_smul, smul_add, smul_sub] }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by simp [map_add]; abel
      map_smul' := fun r y ↦ LinearMap.ext fun z ↦ by simp [map_smul, smul_add, smul_sub] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by simp [map_add]; abel
  map_smul' r x := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
    simp [map_smul, smul_add, smul_sub]

@[simp] theorem biHomCircle_apply (α β : A →ₗ[R] A) (f g : A →ₗ[R] A →ₗ[R] A) (x y z : A) :
    biHomCircle α β f g x y z =
      f (α (β x)) (g (α y) z) - f (g (β x) (α y)) (β z) -
        f (α (β y)) (g (α x) z) + f (g (β y) (α x)) (β z) := rfl

/-- **Definition 4.2 (`δ²_hom`)**: the `2`-coboundary operator
`δ²_hom f = μ ∘_{α,β} f + f ∘_{α,β} μ` (`main.tex:693`). -/
def coboundary2 (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) (f : A →ₗ[R] A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
  biHomCircle α β μ f + biHomCircle α β f μ

@[simp] theorem coboundary2_apply (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A)
    (f : A →ₗ[R] A →ₗ[R] A) (x y z : A) :
    coboundary2 μ α β f x y z = biHomCircle α β μ f x y z + biHomCircle α β f μ x y z := rfl

/-- `coboundary1` maps `1`-BiHom-cochains to `2`-BiHom-cochains (Definition 4.2). -/
theorem coboundary1_mem {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    (h : IsBiHomAlg μ α β) {f : A →ₗ[R] A} (hf : IsBiHomCochain1 α β f) :
    IsBiHomCochain2 α β (coboundary1 μ f) :=
  ⟨fun x y ↦ by simp [map_add, map_sub, h.map_mul_left, hf.1],
   fun x y ↦ by simp [map_add, map_sub, h.map_mul_right, hf.2]⟩

/-- `biHomCircle` maps pairs of `2`-BiHom-cochains to `3`-BiHom-cochains (`main.tex:692`). -/
theorem biHomCircle_mem {α β : A →ₗ[R] A} (hcomm : ∀ x : A, α (β x) = β (α x))
    {f g : A →ₗ[R] A →ₗ[R] A}
    (hf : IsBiHomCochain2 α β f) (hg : IsBiHomCochain2 α β g) :
    IsBiHomCochain3 α β (biHomCircle α β f g) :=
  ⟨fun x y z ↦ by simp [map_add, map_sub, hf.1, hg.1, hcomm],
   fun x y z ↦ by simp [map_add, map_sub, hf.2, hg.2, hcomm]⟩

/-- `coboundary2` maps `2`-BiHom-cochains to `3`-BiHom-cochains (Definition 4.2). -/
theorem coboundary2_mem {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    (h : IsBiHomAlg μ α β) {f : A →ₗ[R] A →ₗ[R] A} (hf : IsBiHomCochain2 α β f) :
    IsBiHomCochain3 α β (coboundary2 μ α β f) :=
  ⟨fun x y z ↦ by
     simp only [coboundary2_apply, map_add,
       (biHomCircle_mem h.comm_apply ⟨h.map_mul_left, h.map_mul_right⟩ hf).1,
       (biHomCircle_mem h.comm_apply hf ⟨h.map_mul_left, h.map_mul_right⟩).1],
   fun x y z ↦ by
     simp only [coboundary2_apply, map_add,
       (biHomCircle_mem h.comm_apply ⟨h.map_mul_left, h.map_mul_right⟩ hf).2,
       (biHomCircle_mem h.comm_apply hf ⟨h.map_mul_left, h.map_mul_right⟩).2]⟩

/-- **Theorem 4.3**: for any BiHom-Novikov algebra `(A, μ, α, β)` and every `1`-BiHom-cochain
`f ∈ C¹_{α,β}(A, A)`, `δ²_hom (δ¹_hom f) = 0`. -/
theorem coboundary2_coboundary1_eq_zero {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    (h : IsBiHomNovikov μ α β) {f : A →ₗ[R] A} (hf : IsBiHomCochain1 α β f) :
    coboundary2 μ α β (coboundary1 μ f) = 0 := by
  ext x y z
  simp only [coboundary2_apply, biHomCircle_apply, coboundary1_apply, LinearMap.zero_apply,
    map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  have h0 := congrArg f (h.bihom_left_symm x y z)
  simp only [map_sub] at h0
  have hx := h.bihom_left_symm (f x) y z
  have hy := h.bihom_left_symm x (f y) z
  have hz := h.bihom_left_symm x y (f z)
  have hcomb :
      (μ (α (β x))) ((μ (α y)) (f z)) + (μ (α (β x))) ((μ (f (α y))) z) -
          (μ (α (β x))) (f ((μ (α y)) z)) -
        ((μ ((μ (β x)) (f (α y)))) (β z) + (μ ((μ (f (β x))) (α y))) (β z) -
          (μ (f ((μ (β x)) (α y)))) (β z)) -
      ((μ (α (β y))) ((μ (α x)) (f z)) + (μ (α (β y))) ((μ (f (α x))) z) -
        (μ (α (β y))) (f ((μ (α x)) z))) +
      ((μ ((μ (β y)) (f (α x)))) (β z) + (μ ((μ (f (β y))) (α x))) (β z) -
        (μ (f ((μ (β y)) (α x)))) (β z)) +
    ((μ (α (β x))) (f ((μ (α y)) z)) + (μ (f (α (β x)))) ((μ (α y)) z) -
        f ((μ (α (β x))) ((μ (α y)) z)) -
      ((μ ((μ (β x)) (α y))) (f (β z)) + (μ (f ((μ (β x)) (α y)))) (β z) -
        f ((μ ((μ (β x)) (α y))) (β z))) -
      ((μ (α (β y))) (f ((μ (α x)) z)) + (μ (f (α (β y)))) ((μ (α x)) z) -
        f ((μ (α (β y))) ((μ (α x)) z))) +
      ((μ ((μ (β y)) (α x))) (f (β z)) + (μ (f ((μ (β y)) (α x)))) (β z) -
        f ((μ ((μ (β y)) (α x))) (β z)))) =
      -(
        (μ (μ (β (f x)) (α y)) (β z) - μ (α (β (f x))) (μ (α y) z) -
          (μ (μ (β y) (α (f x))) (β z) - μ (α (β y)) (μ (α (f x)) z))) +
        (μ (μ (β x) (α (f y))) (β z) - μ (α (β x)) (μ (α (f y)) z) -
          (μ (μ (β (f y)) (α x)) (β z) - μ (α (β (f y))) (μ (α x) z))) +
        (μ (μ (β x) (α y)) (β (f z)) - μ (α (β x)) (μ (α y) (f z)) -
          (μ (μ (β y) (α x)) (β (f z)) - μ (α (β y)) (μ (α x) (f z)))) -
        (f (μ (μ (β x) (α y)) (β z)) - f (μ (α (β x)) (μ (α y) z)) -
          (f (μ (μ (β y) (α x)) (β z)) - f (μ (α (β y)) (μ (α x) z))))) := by
    simp only [hf.1, hf.2]
    abel
  rw [hcomb, hx, hy, hz, h0]
  simp

/-- A `2`-BiHom-cocycle `f ∈ Z²_{α,β}(A, A)` (`main.tex:603`). -/
def IsBiHomCocycle2 (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) (f : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsBiHomCochain2 α β f ∧ coboundary2 μ α β f = 0

/-- A `2`-BiHom-coboundary `f ∈ B²_{α,β}(A, A)` (`main.tex:603`). -/
def IsBiHomCoboundary2 (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) (f : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∃ g : A →ₗ[R] A, IsBiHomCochain1 α β g ∧ coboundary1 μ g = f

/-- Cohomologous `2`-BiHom-cochains (`f - g ∈ B²_{α,β}(A, A)`). -/
def AreCohomologous2 (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A)
    (f g : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsBiHomCoboundary2 μ α β (f - g)

/-- Triviality of the second BiHom-cohomology
`H²_{α,β}(A, A) = Z²_{α,β}(A, A) / B²_{α,β}(A, A) = 0`. -/
def HasTrivialSecondCohomology (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) : Prop :=
  ∀ f : A →ₗ[R] A →ₗ[R] A, IsBiHomCocycle2 μ α β f → IsBiHomCoboundary2 μ α β f

/-- Every `2`-BiHom-coboundary is a `2`-BiHom-cocycle (`B²_{α,β}(A, A) ⊆ Z²_{α,β}(A, A)`). -/
theorem IsBiHomCoboundary2.toCocycle {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    (h : IsBiHomNovikov μ α β) {f : A →ₗ[R] A →ₗ[R] A} (hf : IsBiHomCoboundary2 μ α β f) :
    IsBiHomCocycle2 μ α β f := by
  rcases hf with ⟨g, hg, rfl⟩
  exact ⟨coboundary1_mem h.toIsBiHomAlg hg, coboundary2_coboundary1_eq_zero h hg⟩

/-- The `R`-submodule `Z²_{α,β}(A, A)` of `2`-BiHom-cocycles. -/
def cocycleSubmodule2 (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) :
    Submodule R (A →ₗ[R] A →ₗ[R] A) where
  carrier := {f | IsBiHomCocycle2 μ α β f}
  zero_mem' := ⟨⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩,
    by ext x y z; simp⟩
  add_mem' {f g} hf hg := ⟨⟨fun x y ↦ by simp [map_add, hf.1.1, hg.1.1],
    fun x y ↦ by simp [map_add, hf.1.2, hg.1.2]⟩,
    by
      ext x y z
      have h1 := LinearMap.ext_iff.mp (LinearMap.ext_iff.mp (LinearMap.ext_iff.mp hf.2 x) y) z
      have h2 := LinearMap.ext_iff.mp (LinearMap.ext_iff.mp (LinearMap.ext_iff.mp hg.2 x) y) z
      simp only [coboundary2_apply, biHomCircle_apply, LinearMap.add_apply, map_add,
        LinearMap.zero_apply] at h1 h2 ⊢
      calc
        _ = (μ (α (β x)) (f (α y) z) - μ (f (β x) (α y)) (β z) -
              μ (α (β y)) (f (α x) z) + μ (f (β y) (α x)) (β z) +
              (f (α (β x)) (μ (α y) z) - f (μ (β x) (α y)) (β z) -
                f (α (β y)) (μ (α x) z) + f (μ (β y) (α x)) (β z))) +
            (μ (α (β x)) (g (α y) z) - μ (g (β x) (α y)) (β z) -
              μ (α (β y)) (g (α x) z) + μ (g (β y) (α x)) (β z) +
              (g (α (β x)) (μ (α y) z) - g (μ (β x) (α y)) (β z) -
                g (α (β y)) (μ (α x) z) + g (μ (β y) (α x)) (β z))) := by abel
        _ = 0 + 0 := by rw [h1, h2]
        _ = 0 := add_zero 0⟩
  smul_mem' r {f} hf := ⟨⟨fun x y ↦ by simp [map_smul, hf.1.1],
    fun x y ↦ by simp [map_smul, hf.1.2]⟩,
    by
      ext x y z
      have h1 := LinearMap.ext_iff.mp (LinearMap.ext_iff.mp (LinearMap.ext_iff.mp hf.2 x) y) z
      simp only [coboundary2_apply, biHomCircle_apply, LinearMap.smul_apply, map_smul,
        LinearMap.zero_apply] at h1 ⊢
      calc
        _ = r • (μ (α (β x)) (f (α y) z) - μ (f (β x) (α y)) (β z) -
              μ (α (β y)) (f (α x) z) + μ (f (β y) (α x)) (β z) +
              (f (α (β x)) (μ (α y) z) - f (μ (β x) (α y)) (β z) -
                f (α (β y)) (μ (α x) z) + f (μ (β y) (α x)) (β z))) := by
              simp only [smul_add, smul_sub]
        _ = r • 0 := by rw [h1]
        _ = 0 := smul_zero r⟩

/-- The `R`-submodule `B²_{α,β}(A, A)` of `2`-BiHom-coboundaries. -/
def coboundarySubmodule2 (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) :
    Submodule R (A →ₗ[R] A →ₗ[R] A) where
  carrier := {f | IsBiHomCoboundary2 μ α β f}
  zero_mem' := ⟨0, ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩, by ext; simp⟩
  add_mem' := by
    rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
    refine ⟨g₁ + g₂, ⟨fun x ↦ by simp [map_add, hg₁.1, hg₂.1],
      fun x ↦ by simp [map_add, hg₁.2, hg₂.2]⟩, ?_⟩
    ext x y; simp [map_add]; abel
  smul_mem' := by
    rintro r _ ⟨g, hg, rfl⟩
    refine ⟨r • g, ⟨fun x ↦ by simp [map_smul, hg.1], fun x ↦ by simp [map_smul, hg.2]⟩, ?_⟩
    ext x y; simp [map_smul, smul_add, smul_sub]

/-- `B²_{α,β}(A, A) ≤ Z²_{α,β}(A, A)` as `R`-submodules (`main.tex:603-604`). -/
theorem coboundarySubmodule2_le_cocycleSubmodule2 {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    (h : IsBiHomNovikov μ α β) :
    coboundarySubmodule2 μ α β ≤ cocycleSubmodule2 μ α β :=
  fun _ hf ↦ hf.toCocycle h

/-- The second BiHom-Novikov cohomology space `H²_{α,β}(A, A) = Z²_{α,β}(A, A) / B²_{α,β}(A, A)`
(`main.tex:604`). -/
abbrev SecondCohomology (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) :=
  cocycleSubmodule2 μ α β ⧸
    (coboundarySubmodule2 μ α β).comap (cocycleSubmodule2 μ α β).subtype

end Cochains

section FormalDeformations

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Constant-coefficient `R⟦X⟧`-linear lift of an `R`-linear endomorphism `φ : A →ₗ[R] A` to
`FormalSeriesModule R A`. -/
noncomputable def constantSeriesMap (φ : A →ₗ[R] A) :
    FormalSeriesModule R A →ₗ[R⟦X⟧] FormalSeriesModule R A :=
  FormalSeriesModule.seriesLinearMap (fun n ↦ if n = 0 then φ else 0)

@[simp] theorem coeff_constantSeriesMap (φ : A →ₗ[R] A) (x : FormalSeriesModule R A) (n : ℕ) :
    (constantSeriesMap φ x).coeff n = φ (x.coeff n) := by
  rw [constantSeriesMap, FormalSeriesModule.coeff_seriesLinearMap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · simp

/-- **Definition 4.4**: a 1-parameter formal deformation of `(A, μ, α, β)` is a sequence
`G : ℕ → A →ₗ[R] A →ₗ[R] A` with `G 0 = μ` and `G i ∈ C²_{α,β}(A, A)` such that the formal
power-series multiplication `g_t = FormalSeriesModule.formalBracket G` makes
`(FormalSeriesModule R A, g_t, α, β)` a BiHom-Novikov algebra over `R⟦X⟧`. -/
structure IsFormalDeformation (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A)
    (G : ℕ → A →ₗ[R] A →ₗ[R] A) : Prop where
  zero_eq : G 0 = μ
  cochain : ∀ i : ℕ, IsBiHomCochain2 α β (G i)
  bihom_novikov :
    IsBiHomNovikov (FormalSeriesModule.formalBracket G)
      (constantSeriesMap α) (constantSeriesMap β)

/-- Coefficient-level right-commutativity `(4.8)` (`main.tex:638`) for a formal deformation:
`∑_{i+j=n} G_i(G_j(x, y), α(z)) = ∑_{i+j=n} G_i(G_j(x, z), α(y))`. -/
theorem IsFormalDeformation.coeff_right_comm {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    {G : ℕ → A →ₗ[R] A →ₗ[R] A} (hG : IsFormalDeformation μ α β G) (n : ℕ) (x y z : A) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, G ij.1 (G ij.2 x y) (α z) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, G ij.1 (G ij.2 x z) (α y) := by
  have hrc := congrArg (fun s : FormalSeriesModule R A ↦ s.coeff n)
    (hG.bihom_novikov.bihom_right_comm
      (FormalSeriesModule.inl x) (FormalSeriesModule.inl y) (FormalSeriesModule.inl z))
  simp only [FormalSeriesModule.coeff_formalBracket, coeff_constantSeriesMap,
    FormalSeriesModule.coeff_inl] at hrc
  have hsimp : ∀ u v w : A,
      (∑ pb ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ ia ∈ Finset.HasAntidiagonal.antidiagonal pb.1,
          G ia.1 ((∑ pc ∈ Finset.HasAntidiagonal.antidiagonal ia.2,
            ∑ ic ∈ Finset.HasAntidiagonal.antidiagonal pc.1,
              G ic.1 (if ic.2 = 0 then u else 0) (if pc.2 = 0 then v else 0)))
            (α (if pb.2 = 0 then w else 0))) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, G ij.1 (G ij.2 u v) (α w) := by
    intro u v w
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single n]
    · simp only [Nat.sub_self, ↓reduceIte]
      refine Finset.sum_congr rfl fun ia _ ↦ ?_
      congr 1
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single ia.2]
      · simp only [Nat.sub_self, ↓reduceIte]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single ia.2]
        · simp
        · intro k hk hkn
          have hnk : ia.2 - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
          simp [hnk]
        · simp
      · intro k hk hkn
        have hnk : ia.2 - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
        simp [hnk]
      · simp
    · intro k hk hkn
      have hnk : n - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
      simp [hnk]
    · simp
  rwa [hsimp x y z, hsimp x z y] at hrc

/-- Coefficient-level BiHom-circle equation (`main.tex:680`, unnumbered) for a formal deformation:
`∑_{i+j=n} G_i ∘_{α,β} G_j = 0`. -/
theorem IsFormalDeformation.coeff_circle_sum {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    {G : ℕ → A →ₗ[R] A →ₗ[R] A} (hG : IsFormalDeformation μ α β G) (n : ℕ) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, biHomCircle α β (G ij.1) (G ij.2) = 0 := by
  ext x y z
  simp only [LinearMap.zero_apply]
  have hls := congrArg (fun s : FormalSeriesModule R A ↦ s.coeff n)
    (hG.bihom_novikov.bihom_left_symm
      (FormalSeriesModule.inl x) (FormalSeriesModule.inl y) (FormalSeriesModule.inl z))
  simp only [FormalSeriesModule.coeff_sub, FormalSeriesModule.coeff_formalBracket,
    coeff_constantSeriesMap, FormalSeriesModule.coeff_inl] at hls
  have hleft : ∀ u v w : A,
      (∑ pb ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ ia ∈ Finset.HasAntidiagonal.antidiagonal pb.1,
          G ia.1 (if ia.2 = 0 then α (β u) else 0)
            (∑ pc ∈ Finset.HasAntidiagonal.antidiagonal pb.2,
              ∑ ic ∈ Finset.HasAntidiagonal.antidiagonal pc.1,
                G ic.1 (if ic.2 = 0 then α v else 0) (if pc.2 = 0 then w else 0))) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, G ij.1 (α (β u)) (G ij.2 (α v) w) := by
    intro u v w
    refine (Finset.sum_congr rfl fun pb _ ↦ ?_).trans rfl
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single pb.1]
    · simp only [Nat.sub_self, ↓reduceIte]
      congr 1
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single pb.2]
      · simp only [Nat.sub_self, ↓reduceIte]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single pb.2]
        · simp
        · intro k hk hkn
          have hnk : pb.2 - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
          simp [hnk]
        · simp
      · intro k hk hkn
        have hnk : pb.2 - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
        simp [hnk]
      · simp
    · intro k hk hkn
      have hnk : pb.1 - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
      simp [hnk]
    · simp
  have hright : ∀ u v w : A,
      (∑ pb ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ ia ∈ Finset.HasAntidiagonal.antidiagonal pb.1,
          G ia.1 (∑ pc ∈ Finset.HasAntidiagonal.antidiagonal ia.2,
            ∑ ic ∈ Finset.HasAntidiagonal.antidiagonal pc.1,
              G ic.1 (if ic.2 = 0 then β u else 0) (if pc.2 = 0 then α v else 0))
            (if pb.2 = 0 then β w else 0)) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, G ij.1 (G ij.2 (β u) (α v)) (β w) := by
    intro u v w
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single n]
    · simp only [Nat.sub_self, ↓reduceIte]
      refine Finset.sum_congr rfl fun ia _ ↦ ?_
      congr 1
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single ia.2]
      · simp only [Nat.sub_self, ↓reduceIte]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single ia.2]
        · simp
        · intro k hk hkn
          have hnk : ia.2 - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
          simp [hnk]
        · simp
      · intro k hk hkn
        have hnk : ia.2 - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
        simp [hnk]
      · simp
    · intro k hk hkn
      have hnk : n - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
      simp [hnk]
    · simp
  have hα_ite : ∀ (p : Prop) [Decidable p] (u : A), α (if p then u else 0) = if p then α u else 0 :=
    fun p _ u ↦ by split_ifs <;> simp
  have hβ_ite : ∀ (p : Prop) [Decidable p] (u : A), β (if p then u else 0) = if p then β u else 0 :=
    fun p _ u ↦ by split_ifs <;> simp
  simp only [hα_ite, hβ_ite] at hls
  rw [hleft x y z, hright x y z, hleft y x z, hright y x z] at hls
  simp only [LinearMap.sum_apply, biHomCircle_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hls0 := sub_eq_zero.mpr hls.symm
  calc
    _ = (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, G ij.1 (G ij.2 (β y) (α x)) (β z) -
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, G ij.1 (α (β y)) (G ij.2 (α x) z)) -
        (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, G ij.1 (G ij.2 (β x) (α y)) (β z) -
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, G ij.1 (α (β x)) (G ij.2 (α y) z)) := by
        abel
    _ = 0 := hls0

/-- **Equation `(4.16)` (`main.tex:684, 696, 699`)**: the linear term `G 1` of any 1-parameter
formal deformation is a `2`-BiHom-cocycle (`δ²_hom G₁ = 0`). -/
theorem IsFormalDeformation.infinitesimal_cocycle {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    {G : ℕ → A →ₗ[R] A →ₗ[R] A} (hG : IsFormalDeformation μ α β G) :
    IsBiHomCocycle2 μ α β (G 1) := by
  refine ⟨hG.cochain 1, ?_⟩
  have h1 := hG.coeff_circle_sum 1
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one] at h1
  simpa [hG.zero_eq, coboundary2] using h1

/-- **Equation `(4.17)` (`main.tex:688, 697`)**: for `n ≥ 2`,
`- δ²_hom G_n = ∑_{k=1}^{n-1} G_k ∘_{α,β} G_{n-k}`. -/
theorem IsFormalDeformation.higher_coboundary {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    {G : ℕ → A →ₗ[R] A →ₗ[R] A} (hG : IsFormalDeformation μ α β G) {n : ℕ} (hn : 2 ≤ n) :
    -coboundary2 μ α β (G n) =
      ∑ k ∈ Finset.Ico 1 n, biHomCircle α β (G k) (G (n - k)) := by
  have hsum := hG.coeff_circle_sum n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ (by omega : 0 < n), Nat.sub_self, Nat.sub_zero,
    hG.zero_eq] at hsum
  have hcob : coboundary2 μ α β (G n) +
      ∑ k ∈ Finset.Ico 1 n, biHomCircle α β (G k) (G (n - k)) = 0 := by
    rw [coboundary2, ← hsum]; abel
  exact neg_eq_of_add_eq_zero_right hcob

end FormalDeformations

section ExampleAndTheorem46

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Example 4.5 (`main.tex:654-659`)**: for a commutative associative `R`-algebra `A`, commuting
algebra endomorphisms `α, β : A →ₐ[R] A`, and a derivation `D : Derivation R A A` commuting with
`α` and `β`, the bilinear map `G₁(x, y) = α(x) * β(y)` is a `2`-BiHom-cocycle of the
derivation-twisted BiHom-Novikov algebra `(A, derivationTwistMul α β D, α, β)`. -/
theorem infinitesimalDerivation_isCocycle (α β : A →ₐ[R] A) (D : Derivation R A A)
    (hcomm : ∀ x : A, α (β x) = β (α x))
    (hDα : ∀ x : A, D (α x) = α (D x))
    (hDβ : ∀ x : A, D (β x) = β (D x)) :
    IsBiHomCocycle2 (derivationTwistMul α β D) α.toLinearMap β.toLinearMap
      (twistedMul (LinearMap.mul R A) α.toLinearMap β.toLinearMap) := by
  refine ⟨⟨fun x y ↦ by simp [twistedMul_apply, hcomm],
    fun x y ↦ by simp [twistedMul_apply, hcomm]⟩, ?_⟩
  ext x y z
  simp only [coboundary2_apply, biHomCircle_apply, LinearMap.zero_apply,
    derivationTwistMul_apply, twistedMul_apply, AlgHom.toLinearMap_apply, LinearMap.mul_apply',
    map_mul, Derivation.leibniz, hcomm, hDα, hDβ, smul_eq_mul]
  ring

/-- **Example 4.5 (equation `(4.12)`, `main.tex:648, 659`)**: the bilinear map
`G₁(x, y) = α(x) * β(y)` also satisfies the first-order BiHom-right-commutativity equation `(4.12)`
with respect to `derivationTwistMul α β D` for all commuting `α, β` and commuting derivation `D`.
-/
theorem infinitesimalDerivation_right_comm (α β : A →ₐ[R] A) (D : Derivation R A A)
    (hcomm : ∀ x : A, α (β x) = β (α x))
    (hDα : ∀ x : A, D (α x) = α (D x))
    (hDβ : ∀ x : A, D (β x) = β (D x)) (x y z : A) :
    let μ := derivationTwistMul α β D
    let G₁ := twistedMul (LinearMap.mul R A) α.toLinearMap β.toLinearMap
    G₁ (μ x y) (α z) + μ (G₁ x y) (α z) = G₁ (μ x z) (α y) + μ (G₁ x z) (α y) := by
  simp only [derivationTwistMul_apply, twistedMul_apply, AlgHom.toLinearMap_apply,
    LinearMap.mul_apply', map_mul, hcomm, hDα, hDβ]
  ring

/-- **Theorem 4.6 (`main.tex:669`, undeformed `α = β = id` case)**: the 1-parameter family of
multiplications `x *_{ξ} y = x * D(y) + ξ • (x * y)` on a commutative associative `R`-algebra `A`
with a derivation `D`. -/
def exactDerivationDeformationMul (D : Derivation R A A) (ξ : R) : A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦ x * D y + ξ • (x * y)
      map_add' := fun y₁ y₂ ↦ by simp [map_add, mul_add, smul_add]; abel
      map_smul' := fun r y ↦ by simp [smul_add, smul_comm r ξ] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [add_mul, smul_add]; abel
  map_smul' r x := LinearMap.ext fun y ↦ by simp [smul_add, smul_comm r ξ]

@[simp] theorem exactDerivationDeformationMul_apply (D : Derivation R A A) (ξ : R) (x y : A) :
    exactDerivationDeformationMul D ξ x y = x * D y + ξ • (x * y) := rfl

/-- **Theorem 4.6 (untwisted `α = β = id` case)**: for any commutative associative `R`-algebra `A`,
derivation `D`, and scalar `ξ ∈ R`, `(A, *_{ξ}, id, id)` is a BiHom-Novikov (hence Novikov)
algebra. -/
theorem exactDerivationDeformation_isBiHomNovikov (D : Derivation R A A) (ξ : R) :
    IsBiHomNovikov (exactDerivationDeformationMul D ξ) LinearMap.id LinearMap.id where
  comm := rfl
  map_mul_left _ _ := rfl
  map_mul_right _ _ := rfl
  bihom_left_symm x y z := by
    simp only [LinearMap.id_coe, id_eq, exactDerivationDeformationMul_apply,
      map_add, LinearMap.add_apply, Derivation.leibniz, smul_eq_mul, Algebra.smul_def]
    ring
  bihom_right_comm x y z := by
    simp only [LinearMap.id_coe, id_eq, exactDerivationDeformationMul_apply,
      map_add, LinearMap.add_apply, Algebra.smul_def]
    ring

/-- **Theorem 4.6 (repaired `(α, β)`-twisted perturbation matching Example 4.5)**: the `1`-parameter
family `x *_{ξ} y = α(x) * D(β(y)) + ξ • (α(x) * β(y))` on a commutative associative `R`-algebra
`A` with commuting algebra endomorphisms `α, β` and derivation `D`. -/
def twistedDerivationDeformationMul (α β : A →ₐ[R] A) (D : Derivation R A A) (ξ : R) :
    A →ₗ[R] A →ₗ[R] A :=
  twistedMul (exactDerivationDeformationMul D ξ) α.toLinearMap β.toLinearMap

@[simp] theorem twistedDerivationDeformationMul_apply (α β : A →ₐ[R] A) (D : Derivation R A A)
    (ξ : R) (x y : A) :
    twistedDerivationDeformationMul α β D ξ x y = α x * D (β y) + ξ • (α x * β y) := rfl

/-- **Theorem 4.6 (general commuting `α, β` twisted form)**: for any commutative associative
`R`-algebra `A`, commuting algebra endomorphisms `α, β : A →ₐ[R] A`, derivation
`D : Derivation R A A` commuting with `α` and `β`, and scalar `ξ ∈ R`, the twisted perturbation
`x *_{ξ} y = α(x) * D(β(y)) + ξ • (α(x) * β(y))` makes `(A, *_{ξ}, α, β)` a BiHom-Novikov
algebra. -/
theorem twistedDerivationDeformation_isBiHomNovikov (α β : A →ₐ[R] A) (D : Derivation R A A)
    (ξ : R) (hcomm : ∀ x : A, α (β x) = β (α x))
    (hDα : ∀ x : A, D (α x) = α (D x)) (hDβ : ∀ x : A, D (β x) = β (D x)) :
    IsBiHomNovikov (twistedDerivationDeformationMul α β D ξ) α.toLinearMap β.toLinearMap :=
  (exactDerivationDeformation_isBiHomNovikov D ξ).isNovikov_of_id.twist_isBiHomNovikov
    (LinearMap.ext hcomm)
    (fun x y ↦ by simp [exactDerivationDeformationMul_apply, hDα])
    (fun x y ↦ by simp [exactDerivationDeformationMul_apply, hDβ])

end ExampleAndTheorem46

section EquivalenceAndRigidity

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- **Definition 4.7 (formal isomorphism)**: a formal power series `φ_t = ∑_{i≥0} φ_i t^i` with
`φ_0 = id_A` and `φ_i ∈ C¹_{α,β}(A, A)` intertwining `g_t` and `g'_t`. -/
structure FormalIsomorphism (α β : A →ₗ[R] A) (G G' : ℕ → A →ₗ[R] A →ₗ[R] A)
    (φ : ℕ → A →ₗ[R] A) : Prop where
  zero_eq : φ 0 = LinearMap.id
  cochain : ∀ i : ℕ, IsBiHomCochain1 α β (φ i)
  intertwine : ∀ x y : FormalSeriesModule R A,
    FormalSeriesModule.seriesLinearMap φ (FormalSeriesModule.formalBracket G x y) =
      FormalSeriesModule.formalBracket G'
        (FormalSeriesModule.seriesLinearMap φ x) (FormalSeriesModule.seriesLinearMap φ y)

/-- **Definition 4.7 (`g_t ~ g'_t`)**: equivalence of two 1-parameter formal deformations. -/
def AreEquivalentDeformations (α β : A →ₗ[R] A) (G G' : ℕ → A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∃ φ : ℕ → A →ₗ[R] A, FormalIsomorphism α β G G' φ

/-- **Definition 4.7**: the null deformation `g_t = G_0 = μ` (`G_i = 0` for `i > 0`). -/
def nullDeformation (μ : A →ₗ[R] A →ₗ[R] A) : ℕ → A →ₗ[R] A →ₗ[R] A :=
  fun n ↦ if n = 0 then μ else 0

@[simp] theorem nullDeformation_apply (μ : A →ₗ[R] A →ₗ[R] A) (n : ℕ) :
    nullDeformation μ n = if n = 0 then μ else 0 := rfl

/-- **Definition 4.7**: a 1-parameter formal deformation `G` of `μ` is trivial if it is equivalent
to the null deformation `nullDeformation μ`. -/
def IsTrivialDeformation (α β : A →ₗ[R] A) (μ : A →ₗ[R] A →ₗ[R] A)
    (G : ℕ → A →ₗ[R] A →ₗ[R] A) : Prop :=
  AreEquivalentDeformations α β G (nullDeformation μ)

/-- **Definition 4.7**: `(A, μ, α, β)` is analytically rigid if every 1-parameter formal
deformation of `(A, μ, α, β)` is trivial. -/
def IsAnalyticallyRigid (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) : Prop :=
  ∀ G : ℕ → A →ₗ[R] A →ₗ[R] A, IsFormalDeformation μ α β G → IsTrivialDeformation α β μ G

/-- **Theorem 4.8**: if `G` and `G'` are equivalent 1-parameter formal deformations of
`(A, μ, α, β)`, then `G 1` and `G' 1` belong to the same cohomology class in `H²_{α,β}(A, A)`. -/
theorem AreEquivalentDeformations.infinitesimal_cohomologous {μ : A →ₗ[R] A →ₗ[R] A}
    {α β : A →ₗ[R] A} {G G' : ℕ → A →ₗ[R] A →ₗ[R] A}
    (hG : IsFormalDeformation μ α β G) (hG' : IsFormalDeformation μ α β G')
    (heq : AreEquivalentDeformations α β G G') :
    AreCohomologous2 μ α β (G 1) (G' 1) := by
  rcases heq with ⟨φ, hφ⟩
  refine ⟨φ 1, hφ.cochain 1, ?_⟩
  ext x y
  have h1 := congrArg (fun s : FormalSeriesModule R A ↦ s.coeff 1)
    (hφ.intertwine (FormalSeriesModule.inl x) (FormalSeriesModule.inl y))
  rw [FormalSeriesModule.coeff_seriesLinearMap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one, FormalSeriesModule.coeff_formalBracket_inl,
    FormalSeriesModule.coeff_formalBracket_inl] at h1
  simp only [Nat.sub_self, Nat.sub_zero, hφ.zero_eq, hG.zero_eq, LinearMap.id_apply] at h1
  have hrhs :
      (FormalSeriesModule.formalBracket G'
        (FormalSeriesModule.seriesLinearMap φ (FormalSeriesModule.inl x))
        (FormalSeriesModule.seriesLinearMap φ (FormalSeriesModule.inl y))).coeff 1 =
      μ (φ 1 x) y + μ x (φ 1 y) + G' 1 x y := by
    rw [FormalSeriesModule.coeff_formalBracket,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_self, Nat.sub_zero,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, FormalSeriesModule.coeff_seriesLinearMap_inl,
      hG'.zero_eq, hφ.zero_eq, LinearMap.id_apply]
    abel
  rw [hrhs] at h1
  simp only [LinearMap.sub_apply, coboundary1_apply]
  apply sub_eq_of_eq_add
  calc
    μ x (φ 1 y) + μ (φ 1 x) y
      = (μ (φ 1 x) y + μ x (φ 1 y) + G' 1 x y) - G' 1 x y := by abel
    _ = (G 1 x y + φ 1 (μ x y)) - G' 1 x y := by rw [← h1]
    _ = G 1 x y - G' 1 x y + φ 1 (μ x y) := by abel

end EquivalenceAndRigidity

end Papers.arxiv_1712_08000
