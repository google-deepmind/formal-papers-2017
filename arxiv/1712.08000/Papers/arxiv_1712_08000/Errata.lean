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

public import Mathlib.RingTheory.Derivation.Basic
public import Papers.arxiv_1712_08000.Constructions
public import Papers.arxiv_1712_08000.Quadratic
import Mathlib.Tactic.LinearCombination

/-!
# Counterexamples for Compiled Source Discrepancies (`arXiv:1712.08000v1`)

This module records formal counterexamples on genuine algebraic carriers over an arbitrary
commutative ring `R` demonstrating why compiled statements in
`main.tex` (`arXiv:1712.08000v1`) require the sharpened hypotheses or twisted bilinear forms
proved in `Constructions.lean`, `Quadratic.lean`, and `Deformations.lean`:

0. **Proposition 2.2, equation `(2.5)` (`main.tex:254-288`)**: on `V4 R = Fin 4 → R` with
   `μ(x, y) = (0, 0, x₀ y₁ + x₃ y₂, 0)`, non-bijective `α(x) = (0, x₁, 0, 0)`, and `β = id`,
   `(V4 R, μ, α, id)` is a BiHom-Novikov algebra (`nonBijAlpha4_isBiHomNovikov`), yet equation
   `(2.5)` fails at `(e₀, e₁, e₃)` over any nontrivial commutative ring `R`
   (`prop2_2_jacobi_right_counterexample`).
1. **Proposition 3.3 and Corollary 3.4 (`main.tex:477-523`)**: on the `6`-dimensional
   `2`-step nilpotent carrier `V6 R = Fin 6 → R` equipped with the canonical pairing
   `B(x, y) = a₁ a'₂ + a'₁ a₂ + b₁ b'₂ + b'₁ b₂ + c₁ c'₂ + c'₁ c₂` and self-adjoint
   sign-reflection involution `σ(a, b, c, a', b', c') = (-a, -b, c, -a', -b', c')` (`σ² = id`):
   - `(V6 R, mulV6 R, σ, σ, B)` (`signInvV6_isQuadraticBiHomNovikov`) satisfies all hypotheses of
     Proposition 3.3, yet `B_σ(x, y) = B(σ(x), y)` fails `σ²`-invariance for the sub-adjacent
     bracket `[·, ·]` whenever `(2 : R) ≠ 0` (`prop3_3_counterexample`);
   - `(V6 R, mulV6Cor34 R, id, σ, B)` (`cor3_4_witness_isQuadraticBiHomNovikov`, where
     `mulV6Cor34 R x y = (0, 0, 0, x₁ y₂, -x₂ y₀, x₀ y₁)`) satisfies all hypotheses of
     Corollary 3.4 (including `IsQuadraticBiHomNovikov`, involutivity, and self-adjointness of
     both `id` and `σ`), yet `[u, v]' = [u, σ(v)]` fails BiHom-skew-symmetry (hence
     `IsQuadraticBiHomLie`), `αβ`-invariance (`IsBiHomLieInvariant`), and untwisted Lie invariance
     (`IsQuadraticHomLie` with `id`) for `B_id = B` whenever `(2 : R) ≠ 0`
     (`cor3_4_counterexample`).
2. **Proposition 3.5 (`main.tex:525-535`)**: on the `2`-dimensional involutive quadratic
   BiHom-Novikov algebra `(V2 R, μ, α, α, B)` (`μ(x, y) = (-x₀ y₀ + x₁ y₁, x₀ y₁ + x₁ y₀)`,
   `α(a, b) = (a, -b)`, `B(x, y) = x₀ y₀ + x₁ y₁`) satisfying `(3.3)`, the twisted Novikov
   product `x * y = μ(α(x), α(y))` fails untwisted `B`-invariance at `(e₀, e₁, e₁)` whenever
   `(2 : R) ≠ 0` (`prop3_5_counterexample`).
3. **Theorem 3.6 (`main.tex:549-565`)**: on the `6`-dimensional regular quadratic BiHom-Novikov
   algebra `(V6 R, mulNilp6 R, scaleAut6 R, scaleAut6 R, bilinNilp6 R)` over `[CommRing R]`
   with `[Invertible (2 : R)]` and `α = β = diag(2, -1, -2, 1, -1, 2)`, the commutator
   `[α(e₀), α(e₁)]` does not lie in `algCenter (mulNilp6 R)` whenever `(6 : R) ≠ 0`
   (`thm3_6_counterexample`).
4. **Definition 4.2 and Theorem 4.3 (`main.tex:585-600`)**: for the commutative associative ring
   `R` with `α = β = id` and `f = id`, the misprinted coboundary operators `rawCoboundary1` and
   `rawCoboundary2` satisfy `rawCoboundary2 (rawCoboundary1 id) 1 1 1 = 2 ≠ 0` whenever
   `(2 : R) ≠ 0` (`thm4_3_raw_counterexample`).
5. **Theorem 4.6 (`main.tex:666-671`)**: on the commutative associative `R`-algebra `R × R`
   with coordinate swap `α`, `β = id`, `D = 0`, and `ξ = 1`, the untwisted perturbation
   `x *₁ y = α(x) D(β(y)) + x y = x y` fails BiHom-right-commutativity (`thm4_6_counterexample`).
-/

public section

namespace Papers.arxiv_1712_08000

/-! ### 0. Counterexample to Proposition 2.2, Equation `(2.5)` Without Bijectivity of `α` -/

section Section2Counterexample

variable (R : Type*) [CommRing R]

/-- Four-dimensional carrier `Fin 4 → R` for the non-regular Proposition 2.2 `(2.5)`
counterexample. -/
abbrev V4 := Fin 4 → R

/-- Multiplication `μ(x, y) = (0, 0, x₀ y₁ + x₃ y₂, 0)` on `V4 R`. -/
@[expose]
def mulV4 : V4 R →ₗ[R] V4 R →ₗ[R] V4 R where
  toFun x :=
    { toFun := fun y ↦ ![0, 0, x 0 * y 1 + x 3 * y 2, 0]
      map_add' := fun y₁ y₂ ↦ by
        ext i; fin_cases i <;> simp [mul_add]; ring
      map_smul' := fun r y ↦ by
        ext i; fin_cases i <;> simp [smul_eq_mul]; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    ext i; fin_cases i <;> simp [add_mul]; ring
  map_smul' r x := LinearMap.ext fun y ↦ by
    ext i; fin_cases i <;> simp [smul_eq_mul]; ring

@[simp] theorem mulV4_apply (x y : V4 R) :
    mulV4 R x y = ![0, 0, x 0 * y 1 + x 3 * y 2, 0] := rfl

/-- Non-bijective endomorphism `α(x) = (0, x₁, 0, 0)` on `V4 R`. -/
@[expose]
def nonBijAlpha4 : V4 R →ₗ[R] V4 R where
  toFun x := ![0, x 1, 0, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

@[simp] theorem nonBijAlpha4_apply (x : V4 R) :
    nonBijAlpha4 R x = ![0, x 1, 0, 0] := rfl

/-- `(V4 R, mulV4 R, nonBijAlpha4 R, id)` is a non-regular BiHom-Novikov algebra over any
commutative ring `R`. -/
theorem nonBijAlpha4_isBiHomNovikov :
    IsBiHomNovikov (mulV4 R) (nonBijAlpha4 R) LinearMap.id where
  comm := rfl
  map_mul_left x y := by
    ext i; fin_cases i <;> simp
  map_mul_right _ _ := rfl
  bihom_right_comm x y z := by
    ext i; fin_cases i <;> simp
  bihom_left_symm x y z := by
    ext i; fin_cases i <;> simp

/-- **Counterexample to Proposition 2.2, equation `(2.5)` (`main.tex:258`) without bijective `α`**:
on the BiHom-Novikov algebra `(V4 R, mulV4 R, nonBijAlpha4 R, id)`, the left-hand side of `(2.5)`
at `(e₀, e₁, e₃)` evaluates to `e₂ ≠ 0` over any nontrivial commutative ring `R`. -/
theorem prop2_2_jacobi_right_counterexample [Nontrivial R] :
    let μ := mulV4 R
    let α := nonBijAlpha4 R
    let β : V4 R →ₗ[R] V4 R := LinearMap.id
    let x : V4 R := ![1, 0, 0, 0]
    let y : V4 R := ![0, 1, 0, 0]
    let z : V4 R := ![0, 0, 0, 1]
    μ (β (β z)) (μ (β x) (α y) - μ (β y) (α x)) +
      μ (β (β x)) (μ (β y) (α z) - μ (β z) (α y)) +
      μ (β (β y)) (μ (β z) (α x) - μ (β x) (α z)) ≠ 0 := by
  dsimp only
  intro h
  have h2 := congrFun h 2
  simp at h2

end Section2Counterexample

/-! ### 1. Counterexamples to Proposition 3.3 and Corollary 3.4 -/

section Section3Counterexample

variable (R : Type*) [CommRing R]

/-- Six-dimensional carrier `Fin 6 → R` with coordinates `(a, b, c, a', b', c')`. -/
abbrev V6 := Fin 6 → R

/-- `2`-step nilpotent multiplication `(x * y) = (0, 0, 0, b₁ c₂, c₁ a₂, a₁ b₂)` on `V6 R`. -/
@[expose]
def mulV6 : V6 R →ₗ[R] V6 R →ₗ[R] V6 R where
  toFun x :=
    { toFun := fun y ↦ ![0, 0, 0, x 1 * y 2, x 2 * y 0, x 0 * y 1]
      map_add' := fun y₁ y₂ ↦ by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r y ↦ by
        ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    ext i; fin_cases i <;> simp [add_mul]
  map_smul' r x := LinearMap.ext fun y ↦ by
    ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

@[simp] theorem mulV6_apply (x y : V6 R) :
    mulV6 R x y = ![0, 0, 0, x 1 * y 2, x 2 * y 0, x 0 * y 1] := rfl

/-- Canonical hyperbolic pairing `B(x, y) = a₁ a'₂ + a'₁ a₂ + b₁ b'₂ + b'₁ b₂ + c₁ c'₂ + c'₁ c₂`
on `V6 R`. -/
@[expose]
def bilinV6 : LinearMap.BilinForm R (V6 R) where
  toFun x :=
    { toFun := fun y ↦ x 0 * y 3 + x 3 * y 0 + x 1 * y 4 + x 4 * y 1 + x 2 * y 5 + x 5 * y 2
      map_add' := fun y₁ y₂ ↦ by simp [mul_add]; ring
      map_smul' := fun r y ↦ by simp [smul_eq_mul]; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [add_mul]; ring
  map_smul' r x := LinearMap.ext fun y ↦ by simp [smul_eq_mul]; ring

@[simp] theorem bilinV6_apply (x y : V6 R) :
    bilinV6 R x y = x 0 * y 3 + x 3 * y 0 + x 1 * y 4 + x 4 * y 1 + x 2 * y 5 + x 5 * y 2 := rfl

/-- `bilinV6 R` is symmetric. -/
theorem bilinV6_isSymm : (bilinV6 R).IsSymm :=
  ⟨fun x y ↦ by simp only [bilinV6_apply]; ring⟩

/-- `bilinV6 R` is nondegenerate over any commutative ring `R`. -/
theorem bilinV6_nondegenerate : (bilinV6 R).Nondegenerate := by
  have hzero : ∀ x : V6 R, (∀ y : V6 R, bilinV6 R x y = 0) → x = 0 := by
    intro x hx
    ext i
    fin_cases i
    · simpa using hx ![0, 0, 0, 1, 0, 0]
    · simpa using hx ![0, 0, 0, 0, 1, 0]
    · simpa using hx ![0, 0, 0, 0, 0, 1]
    · simpa using hx ![1, 0, 0, 0, 0, 0]
    · simpa using hx ![0, 1, 0, 0, 0, 0]
    · simpa using hx ![0, 0, 1, 0, 0, 0]
  exact ⟨hzero, fun y hy ↦ hzero y fun x ↦ by
    rw [(bilinV6_isSymm R).eq y x]
    exact hy x⟩

/-- Sign-reflection involution `α(a, b, c, a', b', c') = (-a, -b, c, -a', -b', c')` on `V6 R`. -/
@[expose]
def signInvV6 : V6 R ≃ₗ[R] V6 R where
  toFun x := ![-x 0, -x 1, x 2, -x 3, -x 4, x 5]
  invFun x := ![-x 0, -x 1, x 2, -x 3, -x 4, x 5]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp

@[simp] theorem signInvV6_apply (x : V6 R) :
    signInvV6 R x = ![-x 0, -x 1, x 2, -x 3, -x 4, x 5] := rfl

@[simp] theorem signInvV6_symm_apply (x : V6 R) :
    (signInvV6 R).symm x = ![-x 0, -x 1, x 2, -x 3, -x 4, x 5] := rfl

/-- `signInvV6 R` is an algebra automorphism of `(V6 R, mulV6 R)`. -/
theorem signInvV6_mul (x y : V6 R) :
    signInvV6 R (mulV6 R x y) = mulV6 R (signInvV6 R x) (signInvV6 R y) := by
  ext i; fin_cases i <;> simp [mulV6_apply, signInvV6_apply]

/-- `signInvV6 R` is self-adjoint with respect to `bilinV6 R`. -/
theorem signInvV6_selfAdj (x y : V6 R) :
    bilinV6 R (signInvV6 R x) y = bilinV6 R x (signInvV6 R y) := by
  simp [bilinV6_apply, signInvV6_apply]

/-- `(V6 R, mulV6 R, signInvV6 R, signInvV6 R, bilinV6 R)` is an involutive quadratic
BiHom-Novikov algebra over any commutative ring `R`. -/
theorem signInvV6_isQuadraticBiHomNovikov :
    IsQuadraticBiHomNovikov (mulV6 R) (signInvV6 R).toLinearMap
      (signInvV6 R).toLinearMap (bilinV6 R) where
  comm := rfl
  map_mul_left := signInvV6_mul R
  map_mul_right := signInvV6_mul R
  bihom_right_comm x y z := by
    ext i; fin_cases i <;> simp [mulV6_apply]
  bihom_left_symm x y z := by
    ext i; fin_cases i <;> simp [mulV6_apply]
  symm := bilinV6_isSymm R
  nondeg := bilinV6_nondegenerate R
  inv_mul x y z := by
    simp [bilinV6_apply, mulV6_apply, signInvV6_apply]
    ring

/-- **Counterexample to Proposition 3.3 (`main.tex:477-504`)**: on the involutive quadratic
BiHom-Novikov algebra `(V6 R, μ, α, α, B)` with self-adjoint involution `α = β`, the twisted
bilinear form `B_α(x, y) = B(α(x), y)` fails `αβ`-invariance for the sub-adjacent BiHom-Lie
bracket `[·, ·]` whenever `(2 : R) ≠ 0`. -/
theorem prop3_3_counterexample (h2 : (2 : R) ≠ 0) :
    ¬ IsBiHomLieInvariant (subAdjacentBracket (mulV6 R) (signInvV6 R) (signInvV6 R))
        (signInvV6 R).toLinearMap (signInvV6 R).toLinearMap
        (twistedBilinForm (bilinV6 R) (signInvV6 R).toLinearMap) := by
  intro hinv
  let x : V6 R := ![1, 0, 0, 0, 0, 0]
  let y : V6 R := ![0, 1, 0, 0, 0, 0]
  let z : V6 R := ![0, 0, 1, 0, 0, 0]
  have h := hinv x y z
  simp [twistedBilinForm_apply, subAdjacentBracket_apply, bilinV6_apply, mulV6_apply,
    signInvV6_apply, signInvV6_symm_apply, x, y, z] at h
  apply h2
  linear_combination h

/-- Literal twisted bracket `[u, v]' = [α(u), β(v)]` from Corollary 3.4 (`main.tex:506`). -/
@[expose]
def rawTwistedBracket {A : Type*} [AddCommGroup A] [Module R A]
    (μ : A →ₗ[R] A →ₗ[R] A) (α β : A ≃ₗ[R] A) : A →ₗ[R] A →ₗ[R] A where
  toFun u :=
    { toFun := fun v ↦ subAdjacentBracket μ α β (α u) (β v)
      map_add' := fun v₁ v₂ ↦ by simp [map_add]
      map_smul' := fun r v ↦ by simp [map_smul] }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by simp [map_add]
  map_smul' r u := LinearMap.ext fun v ↦ by simp [map_smul]

@[simp] theorem rawTwistedBracket_apply {A : Type*} [AddCommGroup A] [Module R A]
    (μ : A →ₗ[R] A →ₗ[R] A) (α β : A ≃ₗ[R] A) (u v : A) :
    rawTwistedBracket R μ α β u v = subAdjacentBracket μ α β (α u) (β v) := rfl

/-- `2`-step nilpotent multiplication `(x * y) = (0, 0, 0, x₁ y₂, -x₂ y₀, x₀ y₁)` on `V6 R`
witnessing the Corollary 3.4 counterexample with `α = id` and `β = signInvV6 R`. -/
@[expose]
def mulV6Cor34 : V6 R →ₗ[R] V6 R →ₗ[R] V6 R where
  toFun x :=
    { toFun := fun y ↦ ![0, 0, 0, x 1 * y 2, -(x 2 * y 0), x 0 * y 1]
      map_add' := fun y₁ y₂ ↦ by
        ext i; fin_cases i <;> simp [mul_add, add_comm]
      map_smul' := fun r y ↦ by
        ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    ext i; fin_cases i <;> simp [add_mul, add_comm]
  map_smul' r x := LinearMap.ext fun y ↦ by
    ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

@[simp] theorem mulV6Cor34_apply (x y : V6 R) :
    mulV6Cor34 R x y = ![0, 0, 0, x 1 * y 2, -(x 2 * y 0), x 0 * y 1] := rfl

/-- `(V6 R, mulV6Cor34 R, id, signInvV6 R, bilinV6 R)` is an involutive quadratic
BiHom-Novikov algebra with self-adjoint involutions `α = id` and `β = signInvV6 R` over any
commutative ring `R`. -/
theorem cor3_4_witness_isQuadraticBiHomNovikov :
    IsQuadraticBiHomNovikov (mulV6Cor34 R) (LinearEquiv.refl R (V6 R)).toLinearMap
      (signInvV6 R).toLinearMap (bilinV6 R) where
  comm := rfl
  map_mul_left _ _ := rfl
  map_mul_right x y := by
    ext i; fin_cases i <;> simp [mulV6Cor34_apply, signInvV6_apply]
  bihom_right_comm x y z := by
    ext i; fin_cases i <;> simp [mulV6Cor34_apply]
  bihom_left_symm x y z := by
    ext i; fin_cases i <;> simp [mulV6Cor34_apply, signInvV6_apply]
  symm := bilinV6_isSymm R
  nondeg := bilinV6_nondegenerate R
  inv_mul x y z := by
    simp only [LinearEquiv.refl_toLinearMap, LinearMap.id_apply, LinearEquiv.coe_coe,
      bilinV6_apply, mulV6Cor34_apply, signInvV6_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring

/-- **Counterexample to Corollary 3.4 (`main.tex:506-523`)**: on the involutive quadratic
BiHom-Novikov algebra `(V6 R, mulV6Cor34 R, id, signInvV6 R, bilinV6 R)` with self-adjoint
involutions `α = id` and `β = signInvV6 R`, the twisted bracket `[u, v]' = [α(u), β(v)]` fails
BiHom-skew-symmetry (hence `IsQuadraticBiHomLie`) at `(e₀, e₂)` and fails both
`αβ`-invariance (`IsBiHomLieInvariant`) and ordinary Lie invariance (`IsQuadraticHomLie` with
`id`) for `B_α = B` at `(e₀, e₁, e₂)` whenever `(2 : R) ≠ 0`. -/
theorem cor3_4_counterexample (h2 : (2 : R) ≠ 0) :
    ¬ IsQuadraticBiHomLie
        (rawTwistedBracket R (mulV6Cor34 R) (LinearEquiv.refl R (V6 R)) (signInvV6 R))
        (LinearEquiv.refl R (V6 R)).toLinearMap (signInvV6 R).toLinearMap
        (twistedBilinForm (bilinV6 R) (LinearEquiv.refl R (V6 R)).toLinearMap) ∧
      ¬ IsBiHomLieInvariant
        (rawTwistedBracket R (mulV6Cor34 R) (LinearEquiv.refl R (V6 R)) (signInvV6 R))
        (LinearEquiv.refl R (V6 R)).toLinearMap (signInvV6 R).toLinearMap
        (twistedBilinForm (bilinV6 R) (LinearEquiv.refl R (V6 R)).toLinearMap) ∧
      ¬ IsQuadraticHomLie
        (rawTwistedBracket R (mulV6Cor34 R) (LinearEquiv.refl R (V6 R)) (signInvV6 R))
        LinearMap.id
        (twistedBilinForm (bilinV6 R) (LinearEquiv.refl R (V6 R)).toLinearMap) := by
  let x : V6 R := ![1, 0, 0, 0, 0, 0]
  let y : V6 R := ![0, 1, 0, 0, 0, 0]
  let z : V6 R := ![0, 0, 1, 0, 0, 0]
  refine ⟨?_, ?_, ?_⟩
  · intro hlie
    have hsk := congr_fun (hlie.bihom_skew x z) 4
    simp [rawTwistedBracket_apply, subAdjacentBracket_apply, mulV6Cor34_apply,
      signInvV6_apply, signInvV6_symm_apply, x, z] at hsk
    apply h2
    linear_combination hsk
  · intro hinv
    have h := hinv x y z
    simp [twistedBilinForm_apply, rawTwistedBracket_apply, subAdjacentBracket_apply,
      bilinV6_apply, mulV6Cor34_apply, signInvV6_apply, signInvV6_symm_apply, x, y, z] at h
    apply h2
    linear_combination h
  · intro hhom
    have h := hhom.inv_bracket x y z
    simp [twistedBilinForm_apply, rawTwistedBracket_apply, subAdjacentBracket_apply,
      bilinV6_apply, mulV6Cor34_apply, signInvV6_apply, signInvV6_symm_apply, x, y, z] at h
    apply h2
    linear_combination -h

end Section3Counterexample

/-! ### 2. Counterexample to Proposition 3.5 -/

section Prop35Counterexample

variable (R : Type*) [CommRing R]

/-- Two-dimensional carrier `Fin 2 → R` for Proposition 3.5 counterexample. -/
abbrev V2 := Fin 2 → R

/-- Multiplication `μ(x, y) = (-x₀ y₀ + x₁ y₁, x₀ y₁ + x₁ y₀)` on `V2 R`. -/
@[expose]
def mulV2 : V2 R →ₗ[R] V2 R →ₗ[R] V2 R where
  toFun x :=
    { toFun := fun y ↦ ![-x 0 * y 0 + x 1 * y 1, x 0 * y 1 + x 1 * y 0]
      map_add' := fun y₁ y₂ ↦ by
        ext i; fin_cases i <;> simp [mul_add] <;> ring
      map_smul' := fun r y ↦ by
        ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    ext i; fin_cases i <;> simp [add_mul] <;> ring
  map_smul' r x := LinearMap.ext fun y ↦ by
    ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

@[simp] theorem mulV2_apply (x y : V2 R) :
    mulV2 R x y = ![-x 0 * y 0 + x 1 * y 1, x 0 * y 1 + x 1 * y 0] := rfl

/-- Standard dot pairing `B(x, y) = x₀ y₀ + x₁ y₁` on `V2 R`. -/
@[expose]
def bilinV2 : LinearMap.BilinForm R (V2 R) where
  toFun x :=
    { toFun := fun y ↦ x 0 * y 0 + x 1 * y 1
      map_add' := fun y₁ y₂ ↦ by simp [mul_add]; ring
      map_smul' := fun r y ↦ by simp [smul_eq_mul]; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [add_mul]; ring
  map_smul' r x := LinearMap.ext fun y ↦ by simp [smul_eq_mul]; ring

@[simp] theorem bilinV2_apply (x y : V2 R) :
    bilinV2 R x y = x 0 * y 0 + x 1 * y 1 := rfl

/-- `bilinV2 R` is symmetric. -/
theorem bilinV2_isSymm : (bilinV2 R).IsSymm :=
  ⟨fun x y ↦ by simp only [bilinV2_apply]; ring⟩

/-- `bilinV2 R` is nondegenerate over any commutative ring `R`. -/
theorem bilinV2_nondegenerate : (bilinV2 R).Nondegenerate := by
  have hzero : ∀ x : V2 R, (∀ y : V2 R, bilinV2 R x y = 0) → x = 0 := by
    intro x hx
    ext i
    fin_cases i
    · simpa using hx ![1, 0]
    · simpa using hx ![0, 1]
  exact ⟨hzero, fun y hy ↦ hzero y fun x ↦ by
    rw [(bilinV2_isSymm R).eq y x]
    exact hy x⟩

/-- Sign-conjugation involution `α(a, b) = (a, -b)` on `V2 R`. -/
@[expose]
def conjInvV2 : V2 R ≃ₗ[R] V2 R where
  toFun x := ![x 0, -x 1]
  invFun x := ![x 0, -x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' r x := by ext i; fin_cases i <;> simp

@[simp] theorem conjInvV2_apply (x : V2 R) :
    conjInvV2 R x = ![x 0, -x 1] := rfl

/-- `conjInvV2 R` is an algebra automorphism of `(V2 R, mulV2 R)`. -/
theorem conjInvV2_mul (x y : V2 R) :
    conjInvV2 R (mulV2 R x y) = mulV2 R (conjInvV2 R x) (conjInvV2 R y) := by
  ext i; fin_cases i <;> simp [mulV2_apply, conjInvV2_apply]; ring

/-- `conjInvV2 R` is self-adjoint with respect to `bilinV2 R` (condition `(3.3)`). -/
theorem conjInvV2_selfAdj (x y : V2 R) :
    bilinV2 R (conjInvV2 R x) y = bilinV2 R x (conjInvV2 R y) := by
  simp [bilinV2_apply, conjInvV2_apply]

/-- `(V2 R, mulV2 R, conjInvV2 R, conjInvV2 R, bilinV2 R)` is an involutive quadratic
BiHom-Novikov algebra satisfying `(3.3)`. -/
theorem conjInvV2_isQuadraticBiHomNovikov :
    IsQuadraticBiHomNovikov (mulV2 R) (conjInvV2 R).toLinearMap
      (conjInvV2 R).toLinearMap (bilinV2 R) where
  comm := rfl
  map_mul_left := conjInvV2_mul R
  map_mul_right := conjInvV2_mul R
  bihom_right_comm x y z := by
    ext i; fin_cases i <;> simp [mulV2_apply, conjInvV2_apply] <;> ring
  bihom_left_symm x y z := by
    ext i; fin_cases i <;> simp [mulV2_apply, conjInvV2_apply] <;> ring
  symm := bilinV2_isSymm R
  nondeg := bilinV2_nondegenerate R
  inv_mul x y z := by
    simp [bilinV2_apply, mulV2_apply, conjInvV2_apply]
    ring

/-- Unconditional joint-hypothesis witness of `IsQuadraticNovikov` via Proposition 3.5 on
`(V2 R, mulV2 R, conjInvV2 R, conjInvV2 R, bilinV2 R)`. -/
theorem conjInvV2_twistedMul_isQuadraticNovikov :
    IsQuadraticNovikov
      (twistedMul (mulV2 R) (conjInvV2 R).toLinearMap (conjInvV2 R).toLinearMap)
      (twistedBilinForm (bilinV2 R) (conjInvV2 R).toLinearMap) :=
  (conjInvV2_isQuadraticBiHomNovikov R).twistedMul_isQuadraticNovikov_twistedBilinForm
    (conjInvV2 R).left_inv (conjInvV2 R).left_inv (conjInvV2_selfAdj R)

/-- **Counterexample to untwisted Proposition 3.5 (`main.tex:525-535`)**: on the involutive
quadratic BiHom-Novikov algebra `(V2 R, mulV2 R, α, α, B)` with self-adjoint involution `α = β`,
the twisted Novikov product `x * y = μ(α(x), α(y))` fails untwisted `B`-invariance
`IsQuadraticNovikov (twistedMul μ α α) B` whenever `(2 : R) ≠ 0`. -/
theorem prop3_5_counterexample (h2 : (2 : R) ≠ 0) :
    ¬ IsQuadraticNovikov
        (twistedMul (mulV2 R) (conjInvV2 R).toLinearMap (conjInvV2 R).toLinearMap)
        (bilinV2 R) := by
  intro hq
  have hinv := hq.inv_mul ![1, 0] ![0, 1] ![0, 1]
  simp [twistedMul_apply, bilinV2_apply, mulV2_apply, conjInvV2_apply] at hinv
  apply h2
  linear_combination hinv

end Prop35Counterexample

/-! ### 3. Counterexample to Theorem 3.6 (`[β(x), α(y)] ∈ Z(A)`) -/

section Thm36Counterexample

variable (R : Type*) [CommRing R]

/-- `3`-step nilpotent multiplication on `V6 R` realizing a regular quadratic Hom-Novikov
algebra with non-central commutators when `(6 : R) ≠ 0`. -/
@[expose]
def mulNilp6 : V6 R →ₗ[R] V6 R →ₗ[R] V6 R where
  toFun x :=
    { toFun := fun y ↦
        ![0, 0, -x 0 * y 1 + 2 * x 1 * y 0, x 1 * y 1, -x 1 * y 3 + 2 * x 3 * y 1,
          2 * x 0 * y 3 + x 1 * y 2 + x 2 * y 1 - x 3 * y 0]
      map_add' := fun y₁ y₂ ↦ by
        ext i; fin_cases i <;> simp [mul_add] <;> ring
      map_smul' := fun r y ↦ by
        ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    ext i; fin_cases i <;> simp [add_mul] <;> ring
  map_smul' r x := LinearMap.ext fun y ↦ by
    ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

@[simp] theorem mulNilp6_apply (x y : V6 R) :
    mulNilp6 R x y =
      ![0, 0, -x 0 * y 1 + 2 * x 1 * y 0, x 1 * y 1, -x 1 * y 3 + 2 * x 3 * y 1,
        2 * x 0 * y 3 + x 1 * y 2 + x 2 * y 1 - x 3 * y 0] := rfl

/-- Symmetric pairing `B(x, y) = x₀ y₄ + x₄ y₀ + x₁ y₅ + x₅ y₁ + x₂ y₃ + x₃ y₂` on `V6 R`. -/
@[expose]
def bilinNilp6 : LinearMap.BilinForm R (V6 R) where
  toFun x :=
    { toFun := fun y ↦ x 0 * y 4 + x 4 * y 0 + x 1 * y 5 + x 5 * y 1 + x 2 * y 3 + x 3 * y 2
      map_add' := fun y₁ y₂ ↦ by simp [mul_add]; ring
      map_smul' := fun r y ↦ by simp [smul_eq_mul]; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [add_mul]; ring
  map_smul' r x := LinearMap.ext fun y ↦ by simp [smul_eq_mul]; ring

@[simp] theorem bilinNilp6_apply (x y : V6 R) :
    bilinNilp6 R x y =
      x 0 * y 4 + x 4 * y 0 + x 1 * y 5 + x 5 * y 1 + x 2 * y 3 + x 3 * y 2 := rfl

/-- `bilinNilp6 R` is symmetric. -/
theorem bilinNilp6_isSymm : (bilinNilp6 R).IsSymm :=
  ⟨fun x y ↦ by simp only [bilinNilp6_apply]; ring⟩

/-- `bilinNilp6 R` is nondegenerate over any commutative ring `R`. -/
theorem bilinNilp6_nondegenerate : (bilinNilp6 R).Nondegenerate := by
  have hzero : ∀ x : V6 R, (∀ y : V6 R, bilinNilp6 R x y = 0) → x = 0 := by
    intro x hx
    ext i
    fin_cases i
    · simpa using hx ![0, 0, 0, 0, 1, 0]
    · simpa using hx ![0, 0, 0, 0, 0, 1]
    · simpa using hx ![0, 0, 0, 1, 0, 0]
    · simpa using hx ![0, 0, 1, 0, 0, 0]
    · simpa using hx ![1, 0, 0, 0, 0, 0]
    · simpa using hx ![0, 1, 0, 0, 0, 0]
  exact ⟨hzero, fun y hy ↦ hzero y fun x ↦ by
    rw [(bilinNilp6_isSymm R).eq y x]
    exact hy x⟩

/-- Diagonal automorphism `diag(2, -1, -2, 1, -1, 2)` on `V6 R` when `2` is invertible. -/
@[expose]
def scaleAut6 [Invertible (2 : R)] : V6 R ≃ₗ[R] V6 R where
  toFun x := ![2 * x 0, -x 1, -2 * x 2, x 3, -x 4, 2 * x 5]
  invFun x := ![⅟2 * x 0, -x 1, -⅟2 * x 2, x 3, -x 4, ⅟2 * x 5]
  left_inv x := by
    ext i; fin_cases i <;> simp [← mul_assoc]
  right_inv x := by
    ext i; fin_cases i <;> simp [← mul_assoc]
  map_add' x y := by
    ext i; fin_cases i <;> simp [mul_add] <;> ring
  map_smul' r x := by
    ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

@[simp] theorem scaleAut6_apply [Invertible (2 : R)] (x : V6 R) :
    scaleAut6 R x = ![2 * x 0, -x 1, -2 * x 2, x 3, -x 4, 2 * x 5] := rfl

@[simp] theorem scaleAut6_symm_apply [Invertible (2 : R)] (x : V6 R) :
    (scaleAut6 R).symm x = ![⅟2 * x 0, -x 1, -⅟2 * x 2, x 3, -x 4, ⅟2 * x 5] := rfl

/-- `(V6 R, mulNilp6 R, scaleAut6 R, scaleAut6 R, bilinNilp6 R)` is a regular quadratic
BiHom-Novikov (in fact Hom-Novikov) algebra over any commutative ring `R` with invertible `2`. -/
theorem scaleAut6_isQuadraticBiHomNovikov [Invertible (2 : R)] :
    IsQuadraticBiHomNovikov (mulNilp6 R) (scaleAut6 R).toLinearMap
      (scaleAut6 R).toLinearMap (bilinNilp6 R) where
  comm := rfl
  map_mul_left x y := by
    ext i; fin_cases i <;> simp [mulNilp6_apply, scaleAut6_apply] <;> ring
  map_mul_right x y := by
    ext i; fin_cases i <;> simp [mulNilp6_apply, scaleAut6_apply] <;> ring
  bihom_right_comm x y z := by
    ext i; fin_cases i <;> simp [mulNilp6_apply, scaleAut6_apply] <;> ring
  bihom_left_symm x y z := by
    ext i; fin_cases i <;> simp [mulNilp6_apply, scaleAut6_apply] <;> ring
  symm := bilinNilp6_isSymm R
  nondeg := bilinNilp6_nondegenerate R
  inv_mul x y z := by
    simp [bilinNilp6_apply, mulNilp6_apply, scaleAut6_apply]
    ring

/-- **Counterexample to Theorem 3.6 (`[β(x), α(y)] ∈ Z(A)` at `main.tex:549`)**: on the
regular quadratic BiHom-Novikov (and Hom-Novikov, `α = β`) algebra
`(V6 R, mulNilp6 R, scaleAut6 R, scaleAut6 R, bilinNilp6 R)`, the commutator `[α(e₀), α(e₁)]`
does not lie in `algCenter (mulNilp6 R)` whenever `(6 : R) ≠ 0`. -/
theorem thm3_6_counterexample [Invertible (2 : R)] (h6 : (6 : R) ≠ 0) :
    subAdjacentBracket (mulNilp6 R) (scaleAut6 R) (scaleAut6 R)
        (scaleAut6 R ![1, 0, 0, 0, 0, 0]) (scaleAut6 R ![0, 1, 0, 0, 0, 0]) ∉
      algCenter (mulNilp6 R) := by
  intro hmem
  have hmul := (mem_algCenter_iff.mp hmem ![0, 1, 0, 0, 0, 0]).1
  have h5 := congr_fun hmul 5
  simp [subAdjacentBracket_apply, mulNilp6_apply, scaleAut6_apply, scaleAut6_symm_apply] at h5
  apply h6
  linear_combination h5

end Thm36Counterexample

/-! ### 4. Counterexamples to Definition 4.2, Theorem 4.3, and Theorem 4.6 -/

section Section4Counterexamples

private lemma apply_mul_left {R : Type*} [CommRing R] (g : R →ₗ[R] R) (r y : R) :
    g (r * y) = r * g y := by
  simpa only [smul_eq_mul] using g.map_smul r y

private lemma equiv_apply_mul_left {R : Type*} [CommRing R] (e : R ≃ₗ[R] R) (r y : R) :
    e (r * y) = r * e y := by
  simpa only [smul_eq_mul] using e.map_smul r y

private lemma bilin_mul_left {R : Type*} [CommRing R] (m : R →ₗ[R] R →ₗ[R] R) (r x y : R) :
    m (r * x) y = r * m x y := by
  have h : m (r • x) y = (r • m x) y := by rw [m.map_smul]
  simpa only [LinearMap.smul_apply, smul_eq_mul] using h

variable (R : Type*) [CommRing R]

/-- Literal `1`-coboundary formula printed in Definition 4.2 (`main.tex:587`). -/
@[expose]
def rawCoboundary1 (μ : R →ₗ[R] R →ₗ[R] R) (α β : R ≃ₗ[R] R) (f : R →ₗ[R] R) :
    R →ₗ[R] R →ₗ[R] R where
  toFun x₁ :=
    { toFun := fun x₂ ↦ μ x₁ (f x₂) + μ (f x₁) x₂ - f (μ (α.symm (β x₁)) x₂)
      map_add' := fun y₁ y₂ ↦ by simp [map_add]; abel
      map_smul' := fun r y ↦ by
        simp [smul_eq_mul, apply_mul_left]; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [map_add]; abel
  map_smul' r x := LinearMap.ext fun y ↦ by
    simp [smul_eq_mul, apply_mul_left, equiv_apply_mul_left, bilin_mul_left]; ring

/-- Evaluation formula for `rawCoboundary1`. -/
@[simp] theorem rawCoboundary1_apply (μ : R →ₗ[R] R →ₗ[R] R) (α β : R ≃ₗ[R] R)
    (f : R →ₗ[R] R) (x₁ x₂ : R) :
    rawCoboundary1 R μ α β f x₁ x₂ =
      μ x₁ (f x₂) + μ (f x₁) x₂ - f (μ (α.symm (β x₁)) x₂) := rfl

/-- Literal `2`-coboundary formula printed in Definition 4.2 (`main.tex:588-592`). -/
@[expose]
def rawCoboundary2 (μ : R →ₗ[R] R →ₗ[R] R) (α β : R ≃ₗ[R] R) (f : R →ₗ[R] R →ₗ[R] R) :
    R →ₗ[R] R →ₗ[R] R →ₗ[R] R where
  toFun x₁ :=
    { toFun := fun x₂ ↦
        { toFun := fun x₃ ↦
            f (β x₁) (μ (α.symm (β x₂)) x₃) - f (μ (α.symm (β x₁)) x₂) (β x₃) -
              f (β x₂) (μ (α.symm (β x₁)) x₃) + f (μ (α.symm (β x₂)) x₁) (β x₃) +
              μ (β x₁) (f x₂ x₃) - μ (f x₁ x₂) (β x₃) +
              μ (β x₂) (f x₁ x₃) + μ (f x₂ x₁) (β x₃)
          map_add' := fun z₁ z₂ ↦ by simp [map_add]; abel
          map_smul' := fun r z ↦ by
            simp [smul_eq_mul, apply_mul_left, equiv_apply_mul_left]; ring }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by simp [map_add]; abel
      map_smul' := fun r y ↦ LinearMap.ext fun z ↦ by
        simp [smul_eq_mul, apply_mul_left, equiv_apply_mul_left, bilin_mul_left]; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by simp [map_add]; abel
  map_smul' := fun r x ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
    simp [smul_eq_mul, apply_mul_left, equiv_apply_mul_left, bilin_mul_left]; ring

/-- Evaluation formula for `rawCoboundary2`. -/
@[simp] theorem rawCoboundary2_apply (μ : R →ₗ[R] R →ₗ[R] R) (α β : R ≃ₗ[R] R)
    (f : R →ₗ[R] R →ₗ[R] R) (x₁ x₂ x₃ : R) :
    rawCoboundary2 R μ α β f x₁ x₂ x₃ =
      f (β x₁) (μ (α.symm (β x₂)) x₃) - f (μ (α.symm (β x₁)) x₂) (β x₃) -
        f (β x₂) (μ (α.symm (β x₁)) x₃) + f (μ (α.symm (β x₂)) x₁) (β x₃) +
        μ (β x₁) (f x₂ x₃) - μ (f x₁ x₂) (β x₃) +
        μ (β x₂) (f x₁ x₃) + μ (f x₂ x₁) (β x₃) := rfl

/-- **Counterexample to Definition 4.2 / Theorem 4.3 (`main.tex:585-600`)**: for the commutative
ring `R` with `α = β = id` and `1`-cochain `f = id`, `rawCoboundary2 (rawCoboundary1 id) 1 1 1 = 2`,
so `δ²_hom ∘ δ¹_hom ≠ 0` whenever `(2 : R) ≠ 0`. -/
theorem thm4_3_raw_counterexample (h2 : (2 : R) ≠ 0) :
    let idE := LinearEquiv.refl R R
    rawCoboundary2 R (LinearMap.mul R R) idE idE
        (rawCoboundary1 R (LinearMap.mul R R) idE idE LinearMap.id) 1 1 1 ≠ 0 := by
  dsimp only
  simp only [rawCoboundary2, rawCoboundary1, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.refl_apply, LinearEquiv.refl_symm, LinearMap.mul_apply', LinearMap.id_apply,
    mul_one]
  ring_nf
  exact h2

/-- Coordinate-swap `R`-algebra automorphism `(a, b) ↦ (b, a)` of `R × R`. -/
@[expose]
def swapAlgHom : (R × R) →ₐ[R] (R × R) where
  toFun p := (p.2, p.1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem swapAlgHom_apply (p : R × R) : swapAlgHom R p = (p.2, p.1) := rfl

/-- Literal bilinear multiplication `x *_{ξ} y = α(x) D(β(y)) + ξ • (x * y)` printed in
Theorem 4.6 (`main.tex:669`). -/
@[expose]
def rawDerivationDeformationMul {A : Type*} [CommRing A] [Algebra R A]
    (α β : A →ₐ[R] A) (D : Derivation R A A) (ξ : R) : A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦ α x * D (β y) + ξ • (x * y)
      map_add' := fun y₁ y₂ ↦ by simp [map_add, mul_add, smul_add]; abel
      map_smul' := fun r y ↦ by simp [smul_add, smul_comm r ξ] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [add_mul, smul_add]; abel
  map_smul' r x := LinearMap.ext fun y ↦ by simp [smul_add, smul_comm r ξ]

@[simp] theorem rawDerivationDeformationMul_apply {A : Type*} [CommRing A] [Algebra R A]
    (α β : A →ₐ[R] A) (D : Derivation R A A) (ξ : R) (x y : A) :
    rawDerivationDeformationMul R α β D ξ x y = α x * D (β y) + ξ • (x * y) := rfl

/-- **Counterexample to Theorem 4.6 (`main.tex:666-671`)**: on the commutative associative
`R`-algebra `R × R` with `α = swapAlgHom R`, `β = id`, `D = 0`, and `ξ = 1`, the operation
`x *₁ y = α(x) D(β(y)) + 1 • (x * y) = x * y` fails BiHom-right-commutativity `(2.2)` at
`x = (1, 0), y = (1, 0), z = (0, 1)` over any nontrivial commutative ring `R`. -/
theorem thm4_6_counterexample [Nontrivial R] :
    ¬ IsBiHomNovikov
        (rawDerivationDeformationMul R (swapAlgHom R) (AlgHom.id R (R × R)) 0 1)
        (swapAlgHom R).toLinearMap (AlgHom.id R (R × R)).toLinearMap := by
  intro hnov
  have hrc := hnov.bihom_right_comm ((1, 0) : R × R) (1, 0) (0, 1)
  simp only [rawDerivationDeformationMul_apply, AlgHom.toLinearMap_apply, swapAlgHom_apply,
    zero_apply, mul_zero, zero_add, one_smul, Prod.mk_mul_mk, mul_one,
    Prod.mk.injEq, and_true] at hrc
  exact one_ne_zero hrc

end Section4Counterexamples

end Papers.arxiv_1712_08000
