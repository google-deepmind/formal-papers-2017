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

public import Papers.arxiv_1712_08000.Defs

/-!
# Constructions and Sub-Adjacent Algebras of BiHom-Novikov Algebras

This module formalizes Section 2 of Shuangjian Guo, Xiaohui Zhang, and Shengxiang Wang, *The
construction and deformation of BiHom-Novikov algebras* (`arXiv:1712.08000v1`), covering the
sub-adjacent BiHom-Lie and Lie algebras, the correspondence between involutive BiHom-Novikov
algebras and Novikov algebras, the derivation twist construction from commutative associative
algebras, and the Rota–Baxter double multiplication construction.

## Main declarations

- `Papers.arxiv_1712_08000.subAdjacentBracket`: sub-adjacent BiHom-Lie bracket
  `[x, y] = μ x y - μ (α⁻¹ (β y)) (α (β⁻¹ x))` of a regular BiHom-Novikov algebra.
- `Papers.arxiv_1712_08000.bihomNovikov_jacobi_left`,
  `Papers.arxiv_1712_08000.bihomNovikov_jacobi_right`: cyclic twisted commutator identities
  (Proposition 2.2, equations (2.4) and (2.5)).
- `Papers.arxiv_1712_08000.IsRegularBiHomNovikov.subAdjacent_isBiHomLie`: the sub-adjacent
  BiHom-Lie algebra `(A, [·, ·], α, β)` (Corollary 2.3).
- `Papers.arxiv_1712_08000.twistedMul`,
  `Papers.arxiv_1712_08000.IsInvolutiveBiHomNovikov.twistedMul_isNovikov`,
  `Papers.arxiv_1712_08000.IsNovikov.twist_isBiHomNovikov`: correspondence between involutive
  BiHom-Novikov algebras and ordinary Novikov algebras (Propositions 2.5 and 2.6).
- `Papers.arxiv_1712_08000.untwistedBracket`,
  `Papers.arxiv_1712_08000.IsRegularBiHomNovikov.untwistedBracket_isLie`,
  `Papers.arxiv_1712_08000.IsRegularBiHomNovikov.untwistedBracketLieRing`,
  `Papers.arxiv_1712_08000.IsRegularBiHomNovikov.untwistedBracketLieAlgebra`,
  `Papers.arxiv_1712_08000.involutiveTwistedBracket`,
  `Papers.arxiv_1712_08000.IsInvolutiveBiHomNovikov.involutiveTwistedBracket_isLie`: untwisted
  sub-adjacent Lie algebra `(A, [·, ·]')` on `LinearMap.BilinLie` (Proposition 2.7).
- `Papers.arxiv_1712_08000.derivationTwistMul`,
  `Papers.arxiv_1712_08000.derivationTwist_isBiHomNovikov`: construction of BiHom-Novikov
  algebras from a commutative associative algebra with commuting morphisms and derivation
  (Theorem 2.8).
- `Papers.arxiv_1712_08000.rotaBaxterDoubleMul`,
  `Papers.arxiv_1712_08000.IsBiHomRotaBaxterOp.doubleMul_isBiHomNovikov`,
  `Papers.arxiv_1712_08000.IsBiHomRotaBaxterOp.doubleMul_isBiHomRotaBaxterOp`: Rota–Baxter
  BiHom-Novikov algebra construction (Theorem 2.10).

## Source correspondence

- `main.tex` (`arXiv:1712.08000v1`):
  - Proposition 2.2 (`main.tex:254-288`) — `bihomNovikov_jacobi_left`,
    `bihomNovikov_jacobi_right`
  - Corollary 2.3 (`main.tex:290-294`) — `subAdjacentBracket`,
    `IsRegularBiHomNovikov.subAdjacent_isBiHomLie`
  - Proposition 2.5 (`main.tex:306-326`) — `twistedMul`,
    `IsInvolutiveBiHomNovikov.twistedMul_isNovikov`
  - Proposition 2.6 (`main.tex:328-337`) — `IsNovikov.twist_isBiHomNovikov`
  - Proposition 2.7 (`main.tex:340-364`) — `untwistedBracket`,
    `IsRegularBiHomNovikov.untwistedBracket_isLie`,
    `IsRegularBiHomNovikov.untwistedBracketLieRing`,
    `IsRegularBiHomNovikov.untwistedBracketLieAlgebra`, `involutiveTwistedBracket`,
    `IsInvolutiveBiHomNovikov.involutiveTwistedBracket_isLie`
  - Theorem 2.8 (`main.tex:366-402`) — `derivationTwistMul`, `derivationTwist_isBiHomNovikov`
  - Theorem 2.10 (`main.tex:411-436`) — `rotaBaxterDoubleMul`,
    `IsBiHomRotaBaxterOp.doubleMul_isBiHomNovikov`,
    `IsBiHomRotaBaxterOp.doubleMul_isBiHomRotaBaxterOp`

## Formalization notes

- Proposition 2.2 equation `(2.5)` (`main.tex:258`) applies `α⁻¹` (without requiring `β` to be
  bijective), which we include explicitly in `bihomNovikov_jacobi_right` (`α : A ≃ₗ[R] A`,
  arbitrary `β : A →ₗ[R] A`; see `Papers/arxiv_1712_08000/Errata.lean` for a counterexample when
  `α` is not bijective), while Corollary 2.3 (`main.tex:292`) applies both `α⁻¹` and `β⁻¹`
  (`IsRegularBiHomNovikov.subAdjacent_isBiHomLie`). Proposition 2.2 (`main.tex:260`) also prints
  `[\beta(x),\alpha(y)] = \beta(x)\alpha(y) - \beta(x)\alpha(y)`.
- Theorem 2.8 (`main.tex:366, 401`) contains the typographical misprints `Dβ = βA` (for `Dβ = βD`)
  and `(A, μ, α, β)` (for `(A, ⋆, α, β)`), and its proof (`main.tex:390, 395`) omits the
  cancelling second-derivative terms `-α²β(x)α²β(y)D²(β²(z))`; the mathematical conclusion holds
  unconditionally over any non-unital commutative associative `R`-algebra (`NonUnitalCommRing A`)
  as formalized in `derivationTwist_isBiHomNovikov`.
-/

public section

namespace Papers.arxiv_1712_08000

/-! ### 1. Proposition 2.2 and Corollary 2.3: Sub-Adjacent BiHom-Lie Algebra -/

section SubAdjacentBiHomLie

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private lemma eqv_comm {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A}
    (h : IsBiHomAlg μ α.toLinearMap β.toLinearMap) (x : A) : α (β x) = β (α x) :=
  h.comm_apply x

private lemma eqv_map_mul_left {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A}
    (h : IsBiHomAlg μ α.toLinearMap β.toLinearMap) (x y : A) : α (μ x y) = μ (α x) (α y) :=
  h.map_mul_left x y

private lemma eqv_map_mul_right {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A}
    (h : IsBiHomAlg μ α.toLinearMap β.toLinearMap) (x y : A) : β (μ x y) = μ (β x) (β y) :=
  h.map_mul_right x y

private lemma eqv_symm_comm_left {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A}
    (h : IsBiHomAlg μ α.toLinearMap β.toLinearMap) (x : A) : α.symm (β x) = β (α.symm x) :=
  h.symm_comm_left x

private lemma eqv_symm_comm_right {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A}
    (h : IsBiHomAlg μ α.toLinearMap β.toLinearMap) (x : A) : α (β.symm x) = β.symm (α x) :=
  h.symm_comm_right x

/-- Sub-adjacent BiHom-Lie bracket `[x, y] = μ x y - μ (α⁻¹ (β y)) (α (β⁻¹ x))` of a regular
BiHom-algebra `(A, μ, α, β)` (Corollary 2.3). -/
@[expose]
def subAdjacentBracket (μ : A →ₗ[R] A →ₗ[R] A) (α β : A ≃ₗ[R] A) : A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦ μ x y - μ (α.symm (β y)) (α (β.symm x))
      map_add' := fun y₁ y₂ ↦ by
        simp only [map_add, LinearMap.add_apply, sub_add_sub_comm]
      map_smul' := fun r y ↦ by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub] }
  map_add' x₁ x₂ := by
    ext y
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, sub_add_sub_comm]
  map_smul' r x := by
    ext y
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      map_smul, smul_sub]

/-- Evaluation formula for `subAdjacentBracket`. -/
@[simp, grind =] theorem subAdjacentBracket_apply (μ : A →ₗ[R] A →ₗ[R] A) (α β : A ≃ₗ[R] A)
    (x y : A) :
    subAdjacentBracket μ α β x y = μ x y - μ (α.symm (β y)) (α (β.symm x)) := rfl

/-- On twisted arguments `(β x, α y)`, `subAdjacentBracket` simplifies to
`μ (β x) (α y) - μ (β y) (α x)`. -/
theorem subAdjacentBracket_twisted {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A}
    (h : IsBiHomAlg μ α.toLinearMap β.toLinearMap) (x y : A) :
    subAdjacentBracket μ α β (β x) (α y) = μ (β x) (α y) - μ (β y) (α x) := by
  simp only [subAdjacentBracket_apply]
  rw [← eqv_comm h y, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The sub-adjacent bracket of a regular BiHom-algebra is itself a BiHom-algebra. -/
theorem IsBiHomAlg.subAdjacent_isBiHomAlg {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A}
    (h : IsBiHomAlg μ α.toLinearMap β.toLinearMap) :
    IsBiHomAlg (subAdjacentBracket μ α β) α.toLinearMap β.toLinearMap where
  comm := h.comm
  map_mul_left x y := by
    simp only [subAdjacentBracket_apply, LinearEquiv.coe_coe, map_sub, eqv_map_mul_left h,
      LinearEquiv.apply_symm_apply]
    rw [eqv_symm_comm_left h, LinearEquiv.symm_apply_apply, eqv_symm_comm_right h x]
  map_mul_right x y := by
    simp only [subAdjacentBracket_apply, LinearEquiv.coe_coe, map_sub, eqv_map_mul_right h]
    rw [← eqv_symm_comm_left h (β y), ← eqv_comm h (β.symm x), LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]

/-- **Proposition 2.2 (equation (2.4))**: in any BiHom-Novikov algebra `(A, μ, α, β)`,
`[β(x), α(y)] α²(z) + [β(y), α(z)] α²(x) + [β(z), α(x)] α²(y) = 0`, where
`[β(x), α(y)] = μ (β x) (α y) - μ (β y) (α x)`. -/
theorem bihomNovikov_jacobi_left {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    (h : IsBiHomNovikov μ α β) (x y z : A) :
    μ (μ (β x) (α y) - μ (β y) (α x)) (α (α z)) +
      μ (μ (β y) (α z) - μ (β z) (α y)) (α (α x)) +
      μ (μ (β z) (α x) - μ (β x) (α z)) (α (α y)) = 0 := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [h.bihom_right_comm (β x) (α y) (α z),
    h.bihom_right_comm (β y) (α z) (α x),
    h.bihom_right_comm (β z) (α x) (α y)]
  abel

/-- **Proposition 2.2 (equation (2.5))**: in a BiHom-Novikov algebra `(A, μ, α, β)` with bijective
`α` (and arbitrary endomorphism `β`),
`β²(z) [β(x), α(y)] + β²(x) [β(y), α(z)] + β²(y) [β(z), α(x)] = 0`. -/
theorem bihomNovikov_jacobi_right {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A} {β : A →ₗ[R] A}
    (h : IsBiHomNovikov μ α.toLinearMap β) (x y z : A) :
    μ (β (β z)) (μ (β x) (α y) - μ (β y) (α x)) +
      μ (β (β x)) (μ (β y) (α z) - μ (β z) (α y)) +
      μ (β (β y)) (μ (β z) (α x) - μ (β x) (α z)) = 0 := by
  have hcomm : ∀ u : A, α (β u) = β (α u) := fun u ↦ by
    simpa only [LinearEquiv.coe_coe] using h.comm_apply u
  have hml : ∀ u v : A, α (μ u v) = μ (α u) (α v) := fun u v ↦ by
    simpa only [LinearEquiv.coe_coe] using h.map_mul_left u v
  have hmr : ∀ u v : A, β (μ u v) = μ (β u) (β v) := fun u v ↦ h.map_mul_right u v
  have hstep : ∀ u v w : A,
      μ (β (β w)) (μ (β u) (α v)) - μ (β (β u)) (μ (β w) (α v)) =
        α.symm (β (μ (μ (β w) (α u) - μ (β u) (α w)) (α (α v)))) := by
    intro u v w
    have hls := h.bihom_left_symm (α.symm (β w)) (α.symm (β u)) (α v)
    simp only [LinearEquiv.coe_coe] at hls
    have h1 : α (β (α.symm (β w))) = β (β w) := by
      rw [hcomm, LinearEquiv.apply_symm_apply]
    have h2 : α (α.symm (β u)) = β u := LinearEquiv.apply_symm_apply α (β u)
    have h3 : α (β (α.symm (β u))) = β (β u) := by
      rw [hcomm, LinearEquiv.apply_symm_apply]
    have h4 : α (α.symm (β w)) = β w := LinearEquiv.apply_symm_apply α (β w)
    rw [h1, h2, h3, h4] at hls
    have hdiff : μ (β (β w)) (μ (β u) (α v)) - μ (β (β u)) (μ (β w) (α v)) =
        μ (μ (β (α.symm (β w))) (β u)) (β (α v)) -
          μ (μ (β (α.symm (β u))) (β w)) (β (α v)) :=
      (sub_eq_sub_iff_sub_eq_sub.mp hls).symm
    rw [hdiff]
    apply α.injective
    rw [LinearEquiv.apply_symm_apply, map_sub, hml, hml, hml, hml, h1, h3, ← hcomm v,
      map_sub, LinearMap.sub_apply, map_sub, hmr, hmr, hmr, hmr, hcomm u, hcomm w,
      hcomm v, hcomm (α v)]
  have hrearr :
      μ (β (β z)) (μ (β x) (α y) - μ (β y) (α x)) +
        μ (β (β x)) (μ (β y) (α z) - μ (β z) (α y)) +
        μ (β (β y)) (μ (β z) (α x) - μ (β x) (α z)) =
      (μ (β (β z)) (μ (β x) (α y)) - μ (β (β x)) (μ (β z) (α y))) +
        (μ (β (β x)) (μ (β y) (α z)) - μ (β (β y)) (μ (β x) (α z))) +
        (μ (β (β y)) (μ (β z) (α x)) - μ (β (β z)) (μ (β y) (α x))) := by
    simp only [map_sub]; abel
  rw [hrearr, hstep x y z, hstep y z x, hstep z x y, ← map_add, ← map_add, ← map_add, ← map_add]
  have hleft := bihomNovikov_jacobi_left h z x y
  simp only [LinearEquiv.coe_coe] at hleft
  rw [hleft, map_zero, map_zero]

/-- **Corollary 2.3**: for any regular BiHom-Novikov algebra `(A, μ, α, β)`, the sub-adjacent
bracket `[x, y] = μ x y - μ (α⁻¹ (β y)) (α (β⁻¹ x))` makes `(A, [·, ·], α, β)` a BiHom-Lie
algebra. -/
theorem IsRegularBiHomNovikov.subAdjacent_isBiHomLie {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A}
    (h : IsRegularBiHomNovikov μ α β) :
    IsBiHomLie (subAdjacentBracket μ α β) α.toLinearMap β.toLinearMap where
  toIsBiHomAlg := h.toIsBiHomAlg.subAdjacent_isBiHomAlg
  bihom_skew a a' := by
    simp only [LinearEquiv.coe_coe, subAdjacentBracket_twisted h.toIsBiHomAlg]
    abel
  bihom_jacobi a a' a'' := by
    simp only [LinearEquiv.coe_coe, subAdjacentBracket_twisted h.toIsBiHomAlg]
    have hterm : ∀ u v w : A,
        subAdjacentBracket μ α β (β (β u)) (μ (β v) (α w) - μ (β w) (α v)) =
          μ (β (β u)) (μ (β v) (α w) - μ (β w) (α v)) -
            α.symm (β (μ (μ (β v) (α w) - μ (β w) (α v)) (α (α u)))) := by
      intro u v w
      rw [subAdjacentBracket_apply, LinearEquiv.symm_apply_apply]
      congr 1
      apply α.injective
      rw [LinearEquiv.apply_symm_apply, eqv_map_mul_left h.toIsBiHomAlg,
        LinearEquiv.apply_symm_apply, eqv_map_mul_right h.toIsBiHomAlg,
        eqv_comm h.toIsBiHomAlg u, eqv_comm h.toIsBiHomAlg (α u)]
    rw [hterm a a' a'', hterm a' a'' a, hterm a'' a a']
    have hsplit :
        (μ (β (β a)) (μ (β a') (α a'') - μ (β a'') (α a')) -
          α.symm (β (μ (μ (β a') (α a'') - μ (β a'') (α a')) (α (α a))))) +
        (μ (β (β a')) (μ (β a'') (α a) - μ (β a) (α a'')) -
          α.symm (β (μ (μ (β a'') (α a) - μ (β a) (α a'')) (α (α a'))))) +
        (μ (β (β a'')) (μ (β a) (α a') - μ (β a') (α a)) -
          α.symm (β (μ (μ (β a) (α a') - μ (β a') (α a)) (α (α a''))))) =
        (μ (β (β a)) (μ (β a') (α a'') - μ (β a'') (α a')) +
          μ (β (β a')) (μ (β a'') (α a) - μ (β a) (α a'')) +
          μ (β (β a'')) (μ (β a) (α a') - μ (β a') (α a))) -
        α.symm (β (μ (μ (β a') (α a'') - μ (β a'') (α a')) (α (α a)) +
          μ (μ (β a'') (α a) - μ (β a) (α a'')) (α (α a')) +
          μ (μ (β a) (α a') - μ (β a') (α a)) (α (α a'')))) := by
      simp only [map_add]; abel
    rw [hsplit]
    have hjr := bihomNovikov_jacobi_right h.toIsBiHomNovikov a' a'' a
    have hjl := bihomNovikov_jacobi_left h.toIsBiHomNovikov a' a'' a
    simp only [LinearEquiv.coe_coe] at hjr hjl
    rw [hjr, hjl, map_zero, map_zero, sub_self]

end SubAdjacentBiHomLie

/-! ### 2. Propositions 2.5, 2.6, and 2.7: Novikov Twists and Sub-Adjacent Lie Algebras -/

section TwistsAndLie

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Twisted bilinear multiplication `x ⋆ y = μ (α x) (β y)` induced by two `R`-linear
endomorphisms `α, β : A →ₗ[R] A` (Propositions 2.5 and 2.6). -/
@[expose]
def twistedMul (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦ μ (α x) (β y)
      map_add' := fun y₁ y₂ ↦ by simp only [map_add]
      map_smul' := fun r y ↦ by simp only [map_smul, RingHom.id_apply] }
  map_add' x₁ x₂ := by
    ext y
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]
  map_smul' r x := by
    ext y
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, map_smul]

/-- Evaluation formula for `twistedMul`. -/
@[simp, grind =] theorem twistedMul_apply (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A) (x y : A) :
    twistedMul μ α β x y = μ (α x) (β y) := rfl

/-- **Proposition 2.5**: if `(A, μ, α, β)` is an involutive BiHom-Novikov algebra, then
`x * y = μ (α x) (β y)` defines an ordinary Novikov algebra `(A, *)`. -/
theorem IsInvolutiveBiHomNovikov.twistedMul_isNovikov {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    (h : IsInvolutiveBiHomNovikov μ α β) :
    IsNovikov (twistedMul μ α β) where
  left_symm x y z := by
    simp only [LinearMap.mulAssociator_apply, twistedMul_apply, h.map_mul_left, h.map_mul_right,
      h.invol_left, h.invol_right]
    have hxy : α (β y) = β (α y) := h.comm_apply y
    have hyx : α (β x) = β (α x) := h.comm_apply x
    rw [hxy, hyx]
    have hls := h.bihom_left_symm (β x) (α (β (α y))) z
    simp only [h.invol_left, h.invol_right, hyx] at hls
    rw [← hxy] at hls
    simp only [h.invol_left, h.invol_right] at hls
    rw [hxy] at hls
    exact hls
  right_comm x y z := by
    simp only [twistedMul_apply, h.map_mul_left, h.invol_left]
    have hrc := h.bihom_right_comm x (α (β y)) (α (β z))
    rw [h.invol_left, h.invol_left] at hrc
    exact hrc

/-- **Proposition 2.6**: if `(A, μ)` is a Novikov algebra and `α, β : A →ₗ[R] A` are commuting
algebra endomorphisms of `(A, μ)`, then `x ⋆ y = μ (α x) (β y)` makes `(A, ⋆, α, β)` a
BiHom-Novikov algebra. -/
theorem IsNovikov.twist_isBiHomNovikov {μ : A →ₗ[R] A →ₗ[R] A} (h : IsNovikov μ)
    {α β : A →ₗ[R] A} (hcomm : α ∘ₗ β = β ∘ₗ α)
    (hα : ∀ x y : A, α (μ x y) = μ (α x) (α y))
    (hβ : ∀ x y : A, β (μ x y) = μ (β x) (β y)) :
    IsBiHomNovikov (twistedMul μ α β) α β where
  comm := hcomm
  map_mul_left x y := by
    have hc : ∀ u : A, α (β u) = β (α u) := LinearMap.congr_fun hcomm
    simp only [twistedMul_apply, hα, hc]
  map_mul_right x y := by
    have hc : ∀ u : A, α (β u) = β (α u) := LinearMap.congr_fun hcomm
    simp only [twistedMul_apply, hβ, hc]
  bihom_right_comm x y z := by
    have hc : ∀ u : A, α (β u) = β (α u) := LinearMap.congr_fun hcomm
    simp only [twistedMul_apply, hα, hc]
    exact h.right_comm (α (α x)) (β (α y)) (β (α z))
  bihom_left_symm x y z := by
    have hc : ∀ u : A, α (β u) = β (α u) := LinearMap.congr_fun hcomm
    simp only [twistedMul_apply, hα, hβ, hc]
    have hls := h.left_symm (β (α (α x))) (β (α (α y))) (β (β z))
    simpa only [LinearMap.mulAssociator_apply] using hls

/-- Untwisted sub-adjacent Lie bracket `[x, y]' = [α⁻¹ x, β⁻¹ y]` of a regular BiHom-Novikov
algebra (Proposition 2.7). -/
@[expose]
def untwistedBracket (μ : A →ₗ[R] A →ₗ[R] A) (α β : A ≃ₗ[R] A) : A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦ subAdjacentBracket μ α β (α.symm x) (β.symm y)
      map_add' := fun y₁ y₂ ↦ by simp only [map_add]
      map_smul' := fun r y ↦ by simp only [map_smul, RingHom.id_apply] }
  map_add' x₁ x₂ := by
    ext y
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]
  map_smul' r x := by
    ext y
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, map_smul]

/-- Evaluation formula for `untwistedBracket`. -/
@[simp, grind =] theorem untwistedBracket_apply (μ : A →ₗ[R] A →ₗ[R] A) (α β : A ≃ₗ[R] A)
    (x y : A) :
    untwistedBracket μ α β x y = subAdjacentBracket μ α β (α.symm x) (β.symm y) := rfl

/-- **Proposition 2.7**: for a regular BiHom-Novikov algebra `(A, μ, α, β)`, the untwisted
bracket `[x, y]' = [α⁻¹ x, β⁻¹ y]` is skew-symmetric and satisfies the ordinary Jacobi
identity. -/
theorem IsRegularBiHomNovikov.untwistedBracket_isLie {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A}
    (h : IsRegularBiHomNovikov μ α β) :
    (∀ x y : A, untwistedBracket μ α β x y = -untwistedBracket μ α β y x) ∧
      (∀ x y z : A,
        untwistedBracket μ α β (untwistedBracket μ α β x y) z +
          untwistedBracket μ α β (untwistedBracket μ α β y z) x +
          untwistedBracket μ α β (untwistedBracket μ α β z x) y = 0) := by
  have hlie := h.subAdjacent_isBiHomLie
  have hskew : ∀ x y : A, untwistedBracket μ α β x y = -untwistedBracket μ α β y x := by
    intro x y
    have hsk := hlie.bihom_skew (β.symm (α.symm x)) (β.symm (α.symm y))
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hsk
    rw [eqv_symm_comm_right h.toIsBiHomAlg (α.symm y), LinearEquiv.apply_symm_apply,
      eqv_symm_comm_right h.toIsBiHomAlg (α.symm x), LinearEquiv.apply_symm_apply] at hsk
    exact hsk
  refine ⟨hskew, ?_⟩
  intro x y z
  have hj := hlie.bihom_jacobi (β.symm (β.symm (α.symm x)))
    (β.symm (α.symm (β.symm y))) (α.symm (β.symm (β.symm z)))
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hj
  rw [← eqv_symm_comm_left h.toIsBiHomAlg (β.symm (β.symm z))] at hj
  simp only [LinearEquiv.apply_symm_apply] at hj
  rw [← eqv_symm_comm_left h.toIsBiHomAlg (β.symm z),
    ← eqv_symm_comm_left h.toIsBiHomAlg (β.symm y),
    eqv_symm_comm_right h.toIsBiHomAlg (β.symm (α.symm x)),
    eqv_symm_comm_right h.toIsBiHomAlg (α.symm x),
    eqv_symm_comm_right h.toIsBiHomAlg (α.symm (β.symm y))] at hj
  simp only [LinearEquiv.apply_symm_apply] at hj
  rw [← h.symm_comm_symm x] at hj
  have hbr : ∀ u v : A,
      β.symm (subAdjacentBracket μ α β (α.symm u) (β.symm v)) =
        subAdjacentBracket μ α β (α.symm (β.symm u)) (β.symm (β.symm v)) := by
    intro u v
    rw [h.symm_comm_symm u]
    exact hlie.symm_map_mul_right (α.symm u) (β.symm v)
  have hright :
      untwistedBracket μ α β x (untwistedBracket μ α β y z) +
        untwistedBracket μ α β y (untwistedBracket μ α β z x) +
        untwistedBracket μ α β z (untwistedBracket μ α β x y) = 0 := by
    simp only [untwistedBracket_apply]
    rw [hbr y z, hbr z x, hbr x y]
    exact hj
  rw [hskew (untwistedBracket μ α β x y) z,
    hskew (untwistedBracket μ α β y z) x,
    hskew (untwistedBracket μ α β z x) y,
    ← neg_add, ← neg_add, add_rotate, hright, neg_zero]

/-- Canonical Mathlib `LieRing` structure on `LinearMap.BilinLie (untwistedBracket μ α β)`
for any regular BiHom-Novikov algebra over any commutative ring `R` (Proposition 2.7). -/
@[expose, instance_reducible]
def IsRegularBiHomNovikov.untwistedBracketLieRing {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A}
    (h : IsRegularBiHomNovikov μ α β) :
    LieRing (LinearMap.BilinLie (untwistedBracket μ α β)) :=
  LinearMap.BilinLie.lieRing
    (fun x ↦ by
      simp only [untwistedBracket_apply, subAdjacentBracket_apply,
        LinearEquiv.apply_symm_apply]
      rw [eqv_symm_comm_right h.toIsBiHomAlg, LinearEquiv.apply_symm_apply, sub_self])
    (fun x y z ↦ by
      have hsk := (h.untwistedBracket_isLie).1
      have hj := (h.untwistedBracket_isLie).2 x y z
      rw [hsk (untwistedBracket μ α β x y) z,
        hsk (untwistedBracket μ α β y z) x,
        hsk (untwistedBracket μ α β z x) y] at hj
      exact neg_eq_zero.mp (by rw [← hj]; abel))

/-- Canonical Mathlib `LieAlgebra R` structure on `LinearMap.BilinLie (untwistedBracket μ α β)`
over any commutative ring `R` (Proposition 2.7). -/
@[expose, instance_reducible]
def IsRegularBiHomNovikov.untwistedBracketLieAlgebra {μ : A →ₗ[R] A →ₗ[R] A} {α β : A ≃ₗ[R] A}
    (h : IsRegularBiHomNovikov μ α β) :
    @LieAlgebra R (LinearMap.BilinLie (untwistedBracket μ α β)) _ h.untwistedBracketLieRing :=
  LinearMap.BilinLie.lieAlgebra _ _

/-- Twisted bracket `[x, y]'' = [α x, β y]` for an involutive BiHom-Novikov algebra
(Proposition 2.7, second assertion). -/
@[expose]
def involutiveTwistedBracket (μ : A →ₗ[R] A →ₗ[R] A) (α β : A →ₗ[R] A)
    (hα : ∀ x : A, α (α x) = x) (hβ : ∀ x : A, β (β x) = x) : A →ₗ[R] A →ₗ[R] A :=
  untwistedBracket μ (involutiveEquiv α hα) (involutiveEquiv β hβ)

/-- Evaluation formula for `involutiveTwistedBracket`. -/
@[simp, grind =] theorem involutiveTwistedBracket_apply (μ : A →ₗ[R] A →ₗ[R] A)
    (α β : A →ₗ[R] A) (hα : ∀ x : A, α (α x) = x) (hβ : ∀ x : A, β (β x) = x) (x y : A) :
    involutiveTwistedBracket μ α β hα hβ x y =
      subAdjacentBracket μ (involutiveEquiv α hα) (involutiveEquiv β hβ) (α x) (β y) := rfl

/-- **Proposition 2.7 (involutive case)**: when `α, β` are involutions,
`[x, y]'' = [α x, β y]` satisfies skew-symmetry and the Jacobi identity. -/
theorem IsInvolutiveBiHomNovikov.involutiveTwistedBracket_isLie {μ : A →ₗ[R] A →ₗ[R] A}
    {α β : A →ₗ[R] A} (h : IsInvolutiveBiHomNovikov μ α β) :
    (∀ x y : A,
      involutiveTwistedBracket μ α β h.invol_left h.invol_right x y =
        -involutiveTwistedBracket μ α β h.invol_left h.invol_right y x) ∧
    (∀ x y z : A,
      involutiveTwistedBracket μ α β h.invol_left h.invol_right
          (involutiveTwistedBracket μ α β h.invol_left h.invol_right x y) z +
        involutiveTwistedBracket μ α β h.invol_left h.invol_right
          (involutiveTwistedBracket μ α β h.invol_left h.invol_right y z) x +
        involutiveTwistedBracket μ α β h.invol_left h.invol_right
          (involutiveTwistedBracket μ α β h.invol_left h.invol_right z x) y = 0) :=
  h.toRegular.untwistedBracket_isLie

end TwistsAndLie

/-! ### 3. Theorem 2.8: Construction from Commutative Algebras with Derivations -/

section DerivationConstruction

variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]
variable [SMulCommClass R A A] [IsScalarTower R A A]

/-- Multiplication `x ⋆ y = α(x) * D(β(y))` built from two `R`-algebra endomorphisms
`α, β : A →ₙₐ[R] A` and an `R`-linear derivation `D : A →ₗ[R] A` on a non-unital commutative
associative `R`-algebra `A` (equation (2.8)). -/
@[expose]
def derivationTwistMul (α β : A →ₙₐ[R] A) (D : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦ α x * D (β y)
      map_add' := fun y₁ y₂ ↦ by simp only [map_add, mul_add]
      map_smul' := fun r y ↦ by
        simp only [map_smul, RingHom.id_apply, mul_smul_comm] }
  map_add' x₁ x₂ := by
    ext y
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, add_mul]
  map_smul' r x := by
    ext y
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      map_smul, smul_mul_assoc]

/-- Evaluation formula for `derivationTwistMul`. -/
@[simp, grind =] theorem derivationTwistMul_apply (α β : A →ₙₐ[R] A) (D : A →ₗ[R] A)
    (x y : A) :
    derivationTwistMul α β D x y = α x * D (β y) := rfl

/-- **Theorem 2.8**: if `A` is a (possibly non-unital) commutative associative `R`-algebra,
`α, β : A →ₙₐ[R] A` are commuting algebra endomorphisms, and `D : A →ₗ[R] A` is a derivation
(`D(x * y) = D(x) * y + x * D(y)`) commuting with `α` and `β`, then `(A, ⋆, α, β)` with
`x ⋆ y = α(x) * D(β(y))` is a BiHom-Novikov algebra. -/
theorem derivationTwist_isBiHomNovikov (α β : A →ₙₐ[R] A) (D : A →ₗ[R] A)
    (hD : ∀ x y : A, D (x * y) = D x * y + x * D y)
    (hcomm : ∀ x : A, α (β x) = β (α x))
    (hDα : ∀ x : A, D (α x) = α (D x))
    (hDβ : ∀ x : A, D (β x) = β (D x)) :
    IsBiHomNovikov (derivationTwistMul α β D) (α : A →ₗ[R] A) (β : A →ₗ[R] A) where
  comm := LinearMap.ext hcomm
  map_mul_left x y := by
    simp only [LinearMap.coe_ofClass, derivationTwistMul_apply, map_mul]
    rw [← hDα (β y), hcomm y]
  map_mul_right x y := by
    simp only [LinearMap.coe_ofClass, derivationTwistMul_apply, map_mul]
    rw [hcomm x, ← hDβ (β y)]
  bihom_right_comm x y z := by
    simp only [LinearMap.coe_ofClass, derivationTwistMul_apply, map_mul]
    rw [← hDα (β y), ← hDα (β z), hcomm y, hcomm z]
    ac_rfl
  bihom_left_symm x y z := by
    have hterm : ∀ u v w : A,
        derivationTwistMul α β D (derivationTwistMul α β D (β u) (α v)) (β w) -
          derivationTwistMul α β D (α (β u)) (derivationTwistMul α β D (α v) w) =
        -(α (α (β u)) * (α (α (β v)) * D (D (β (β w))))) := by
      intro u v w
      simp only [derivationTwistMul_apply, map_mul, hD, hDα, hDβ, hcomm, mul_add, mul_assoc]
      rw [sub_add_eq_sub_sub, sub_self, zero_sub]
    simp only [LinearMap.coe_ofClass]
    rw [hterm x y z, hterm y x z, mul_left_comm (α (α (β x))) (α (α (β y)))]

end DerivationConstruction

/-! ### 4. Theorem 2.10: Rota–Baxter BiHom-Novikov Algebras -/

section RotaBaxterConstruction

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Rota–Baxter double multiplication `x ∘ y = P(x) ⋆ y + x ⋆ P(y) + wt • (x ⋆ y)` of weight
`wt : R` on a BiHom-algebra `(A, ⋆, α, β)` (Theorem 2.10). -/
@[expose]
def rotaBaxterDoubleMul (μ : A →ₗ[R] A →ₗ[R] A) (wt : R) (P : A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦ μ (P x) y + μ x (P y) + wt • μ x y
      map_add' := fun y₁ y₂ ↦ by simp only [map_add, smul_add]; abel
      map_smul' := fun r y ↦ by
        simp only [map_smul, RingHom.id_apply, smul_add, smul_comm r wt] }
  map_add' x₁ x₂ := by
    ext y
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, smul_add]
    abel
  map_smul' r x := by
    ext y
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      map_smul, smul_add, smul_comm r wt]

/-- Evaluation formula for `rotaBaxterDoubleMul`. -/
@[simp, grind =] theorem rotaBaxterDoubleMul_apply (μ : A →ₗ[R] A →ₗ[R] A) (wt : R)
    (P : A →ₗ[R] A) (x y : A) :
    rotaBaxterDoubleMul μ wt P x y = μ (P x) y + μ x (P y) + wt • μ x y := rfl

/-- Under the Rota–Baxter identity, `P (x ∘ y) = P(x) ⋆ P(y)`. -/
theorem IsBiHomRotaBaxterOp.map_doubleMul {μ : A →ₗ[R] A →ₗ[R] A} {wt : R} {P : A →ₗ[R] A}
    (hP : IsBiHomRotaBaxterOp μ wt P) (x y : A) :
    P (rotaBaxterDoubleMul μ wt P x y) = μ (P x) (P y) :=
  (hP.map_mul_rb x y).symm

/-- `P` remains a Rota–Baxter operator of weight `wt` for `rotaBaxterDoubleMul μ wt P`. -/
theorem IsBiHomRotaBaxterOp.doubleMul_isBiHomRotaBaxterOp {μ : A →ₗ[R] A →ₗ[R] A} {wt : R}
    {P : A →ₗ[R] A} (hP : IsBiHomRotaBaxterOp μ wt P) :
    IsBiHomRotaBaxterOp (rotaBaxterDoubleMul μ wt P) wt P where
  map_mul_rb x y := by
    simp only [rotaBaxterDoubleMul_apply, hP.map_mul_rb, map_add, map_smul]

/-- **Theorem 2.10**: if `(A, ⋆, α, β)` is a BiHom-Novikov algebra and `P` is a Rota–Baxter
operator of weight `wt` commuting with `α` and `β`, then `(A, ∘, α, β)` with
`x ∘ y = P(x) ⋆ y + x ⋆ P(y) + wt • (x ⋆ y)` is a BiHom-Novikov algebra. -/
theorem IsBiHomRotaBaxterOp.doubleMul_isBiHomNovikov {μ : A →ₗ[R] A →ₗ[R] A} {α β : A →ₗ[R] A}
    (h : IsBiHomNovikov μ α β) {wt : R} {P : A →ₗ[R] A} (hP : IsBiHomRotaBaxterOp μ wt P)
    (hPα : P ∘ₗ α = α ∘ₗ P) (hPβ : P ∘ₗ β = β ∘ₗ P) :
    IsBiHomNovikov (rotaBaxterDoubleMul μ wt P) α β where
  comm := h.comm
  map_mul_left x y := by
    have hPαx : P (α x) = α (P x) := LinearMap.congr_fun hPα x
    have hPαy : P (α y) = α (P y) := LinearMap.congr_fun hPα y
    simp only [rotaBaxterDoubleMul_apply, map_add, map_smul, h.map_mul_left, hPαx, hPαy]
  map_mul_right x y := by
    have hPβx : P (β x) = β (P x) := LinearMap.congr_fun hPβ x
    have hPβy : P (β y) = β (P y) := LinearMap.congr_fun hPβ y
    simp only [rotaBaxterDoubleMul_apply, map_add, map_smul, h.map_mul_right, hPβx, hPβy]
  bihom_right_comm x y z := by
    have hPαy : P (α y) = α (P y) := LinearMap.congr_fun hPα y
    have hPαz : P (α z) = α (P z) := LinearMap.congr_fun hPα z
    have hside : ∀ u v : A,
        rotaBaxterDoubleMul μ wt P (rotaBaxterDoubleMul μ wt P x u) (α v) =
          μ (μ (P x) (P u)) (α v) + μ (μ (P x) u) (α (P v)) + μ (μ x (P u)) (α (P v)) +
            wt • μ (μ x u) (α (P v)) + wt • μ (μ (P x) u) (α v) + wt • μ (μ x (P u)) (α v) +
            wt • (wt • μ (μ x u) (α v)) := by
      intro u v
      have hPαv : P (α v) = α (P v) := LinearMap.congr_fun hPα v
      rw [rotaBaxterDoubleMul_apply, hP.map_doubleMul, rotaBaxterDoubleMul_apply]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hPαv, smul_add]
      abel
    rw [hside y z, hside z y,
      h.bihom_right_comm (P x) (P y) z,
      h.bihom_right_comm (P x) y (P z),
      h.bihom_right_comm x (P y) (P z),
      h.bihom_right_comm x y (P z),
      h.bihom_right_comm (P x) y z,
      h.bihom_right_comm x (P y) z,
      h.bihom_right_comm x y z]
    abel
  bihom_left_symm x y z := by
    have hPβz : P (β z) = β (P z) := LinearMap.congr_fun hPβ z
    have hexpand : ∀ u v : A,
        rotaBaxterDoubleMul μ wt P (rotaBaxterDoubleMul μ wt P (β u) (α v)) (β z) -
          rotaBaxterDoubleMul μ wt P (α (β u)) (rotaBaxterDoubleMul μ wt P (α v) z) =
        (μ (μ (β (P u)) (α (P v))) (β z) - μ (α (β (P u))) (μ (α (P v)) z)) +
          (μ (μ (β (P u)) (α v)) (β (P z)) - μ (α (β (P u))) (μ (α v) (P z))) +
          (μ (μ (β u) (α (P v))) (β (P z)) - μ (α (β u)) (μ (α (P v)) (P z))) +
          wt • (μ (μ (β (P u)) (α v)) (β z) - μ (α (β (P u))) (μ (α v) z)) +
          wt • (μ (μ (β u) (α (P v))) (β z) - μ (α (β u)) (μ (α (P v)) z)) +
          wt • (μ (μ (β u) (α v)) (β (P z)) - μ (α (β u)) (μ (α v) (P z))) +
          wt • (wt • (μ (μ (β u) (α v)) (β z) - μ (α (β u)) (μ (α v) z))) := by
      intro u v
      have hPu : P (β u) = β (P u) := LinearMap.congr_fun hPβ u
      have hPv : P (α v) = α (P v) := LinearMap.congr_fun hPα v
      have hPαβu : P (α (β u)) = α (β (P u)) :=
        (LinearMap.congr_fun hPα (β u)).trans (congrArg α (LinearMap.congr_fun hPβ u))
      rw [rotaBaxterDoubleMul_apply, hP.map_doubleMul, rotaBaxterDoubleMul_apply,
        rotaBaxterDoubleMul_apply, hP.map_doubleMul, rotaBaxterDoubleMul_apply]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hPu, hPv, hPβz,
        hPαβu, smul_add, smul_sub]
      abel
    rw [hexpand x y, hexpand y x,
      h.bihom_left_symm (P x) (P y) z,
      h.bihom_left_symm (P x) y (P z),
      h.bihom_left_symm x (P y) (P z),
      h.bihom_left_symm (P x) y z,
      h.bihom_left_symm x (P y) z,
      h.bihom_left_symm x y (P z),
      h.bihom_left_symm x y z]
    abel

end RotaBaxterConstruction

/-- Unconditional non-commutative witness for Definition 2.9 and Theorem 2.10: `LinearMap.id` is
a Rota–Baxter operator of weight `(-1 : R)` on `(R × R, swapTwistedMul R, swapEnd R, id)`
commuting with both structure maps. -/
theorem swapBiHomRotaBaxterOp (R : Type*) [CommRing R] :
    IsBiHomRotaBaxterOp (swapTwistedMul R) (-1 : R) LinearMap.id :=
  ⟨fun x y ↦ by
    simp only [LinearMap.id_apply, neg_smul, one_smul]
    abel⟩

end Papers.arxiv_1712_08000
