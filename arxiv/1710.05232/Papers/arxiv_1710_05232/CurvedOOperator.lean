module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshui Ma, Abdenacer Makhlouf, Sergei
   Silvestrov, "Curved O-operator systems", arXiv:1710.05232v2,
   https://arxiv.org/abs/1710.05232v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_05232.Preliminaries
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Curved $\mathcal{O}$-Operator Systems, Specializations, and Bimodule-Map Criterion

This module formalizes Section 3.1 (except the 2-dimensional families of Example 3.4, placed in
`TwoDimExamples.lean`) of Tianshui Ma, Abdenacer Makhlouf, and Sergei Silvestrov, *Curved
$\mathcal{O}$-operator systems* (`arXiv:1710.05232v2`, *Comm. Algebra* 52(12) (2024), 5186–5202).
It develops associative bimodule homomorphisms and pullback bimodules, curved $\mathcal{O}$-operator
systems in bilinear, tensor-product, and bundled forms together with their morphisms, all seven
specializations of Example 3.2 (including the one-sided systems of Example 3.2(d)),
$\sigma$-twisted $\mathcal{O}$-operator algebras (Example 3.3), the bimodule-map orthogonality
criterion (Proposition 3.5), and concrete counterexamples and witnesses.

## Main declarations

- `IsBimoduleHom`, `BimoduleHom`, `pullbackBimodule`: associative $A$-bimodule homomorphisms and
  restriction of scalars along non-unital algebra homomorphisms.
- `IsCurvedOOperator`, `IsTensorCurvedOOperator`, `CurvedOOperator`, `fstCurvature`,
  `sndCurvature`: curved $\mathcal{O}$-operator pairs $(R, S, \omega)$ in bilinear, tensor-product,
  and bundled forms, together with induced projected curvatures $\omega_1 = R \circ \omega$ and
  $\omega_2 = S \circ \omega$ (Definition 3.1, Equations (6)–(7)).
- `IsCurvedOOperatorHom`, `CurvedOOperatorHom`, `IsStrictCurvedOOperatorHom`: morphisms of curved
  $\mathcal{O}$-operator systems and comparison with the four-equation condition.
- `IsOOperatorPair`, `IsCurvedRotaBaxterPair`, `IsWeightedOOperator`, `IsReynoldsOperator`,
  `reynoldsCurv`, `IsTDOperator`, `tdCurv`, `nijenhuisCurv`, `isOOperatorPair_zero_right_iff`,
  `isOOperatorPair_zero_left_iff`: all seven canonical specializations in Example 3.2(a)–(g)
  (including Equations (8)–(9)).
- `IsSigmaTwistedOOperator`, `IsSigmaTwistedOOperator.isOOperatorPair`: $\sigma$-twisted
  $\mathcal{O}$-operator algebras (Example 3.3, Equation (10)).
- `isOOperatorPair_iff_mul_eq_zero_of_isBimoduleHom`: bimodule-map characterization of
  $\mathcal{O}$-operator systems via $R(x) S(y) = 0$ (Proposition 3.5, Equation (11)).

## Source correspondence

- `CurvedOoperatorSystemsSubmCARev3.tex` (Section 3.1):
  - Definition 3.1, Equations (6)–(7): `IsCurvedOOperator`, `IsTensorCurvedOOperator`,
    `CurvedOOperator`, `fstCurvature`, `sndCurvature`, `IsCurvedOOperatorHom`,
    `CurvedOOperatorHom`, `IsStrictCurvedOOperatorHom`.
  - Example 3.2(a)–(g), Equations (8)–(9): `isCurvedOOperator_zero_curv_iff`,
    `isOOperatorPair_self_iff`, `isCurvedOOperator_adjoint_iff`,
    `isCurvedOOperator_adjoint_smul_mul_iff`, `isCurvedOOperator_same_smul_iff`,
    `isOOperatorPair_zero_right_iff`, `isOOperatorPair_zero_left_iff`,
    `isCurvedOOperator_reynoldsCurv_iff`, `isCurvedOOperator_tdCurv_iff`,
    `isCurvedOOperator_nijenhuisCurv_iff`.
  - Example 3.3, Equation (10): `IsSigmaTwistedOOperator`,
    `IsSigmaTwistedOOperator.isOOperatorPair`, `sigmaTwisted_prodSwap_witness`.
  - Proposition 3.5, Equation (11): `isOOperatorPair_iff_mul_eq_zero_of_isBimoduleHom`,
    `bimoduleHom_prod_witness`.

## Formalization notes

- In Definition 3.1, the displayed morphism conditions require all four equations
  $f \circ R = P \circ g$, $f \circ R = T \circ g$, $f \circ S = P \circ g$, and
  $f \circ S = T \circ g$, forcing $f \circ R = f \circ S$ so $(\mathrm{id}_A, \mathrm{id}_M)$
  fails whenever $R \ne S$. Both `IsCurvedOOperatorHom` ($f \circ R = P \circ g$,
  $f \circ S = T \circ g$) and `IsStrictCurvedOOperatorHom` are formalized (separated in
  `TwoDimExamples.lean` by `ex23_id_hom_not_strict`).
- In Example 3.2(d), Equation (9) prints $R(x) R(y) = R(x \triangleright R(y))$ with a left-action
  arrow; `isOOperatorPair_zero_left_iff` uses the well-typed right action $x \triangleleft R(y)$.
- In Example 3.2(e), Uchino's Reynolds identity $R(x) R(y) = R(R(x) y + x R(y) - R(x) R(y))$
  arises from the unprojected curvature $\omega(x, y) = -(R(x) R(y))$ (`reynoldsCurv`), whereas
  setting $\omega_1(x, y) = -(R(x) R(y))$ yields $2 R(x) R(y) = R(R(x) y + x R(y))$
  (`projected_reynolds_eq_iff`, separated by `reynolds_projected_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_1710_05232

open scoped TensorProduct

section BimoduleMorphisms

variable {K A B V W U : Type*} [CommSemiring K]
  [NonUnitalSemiring A] [Module K A]
  [NonUnitalSemiring B] [Module K B]
  [AddCommMonoid V] [Module K V]
  [AddCommMonoid W] [Module K W]
  [AddCommMonoid U] [Module K U]

/-- An $A$-bimodule homomorphism from $(V, \triangleright_V, \triangleleft_V)$ to
$(W, \triangleright_W, \triangleleft_W)$ is a $K$-linear map $f : V \to_K W$ preserving both the
left and right $A$-actions. -/
def IsBimoduleHom (B₁ : AssocBimodule K A V) (B₂ : AssocBimodule K A W)
    (f : V →ₗ[K] W) : Prop :=
  (∀ (a : A) (x : V), f (B₁.lsmul a x) = B₂.lsmul a (f x)) ∧
    (∀ (x : V) (a : A), f (B₁.rsmul x a) = B₂.rsmul (f x) a)

lemma isBimoduleHom_def (B₁ : AssocBimodule K A V) (B₂ : AssocBimodule K A W)
    (f : V →ₗ[K] W) :
    IsBimoduleHom B₁ B₂ f =
      ((∀ (a : A) (x : V), f (B₁.lsmul a x) = B₂.lsmul a (f x)) ∧
        (∀ (x : V) (a : A), f (B₁.rsmul x a) = B₂.rsmul (f x) a)) := rfl

/-- Characterization of an associative $A$-bimodule map. -/
@[simp, grind =]
lemma isBimoduleHom_iff (B₁ : AssocBimodule K A V) (B₂ : AssocBimodule K A W)
    (f : V →ₗ[K] W) :
    IsBimoduleHom B₁ B₂ f ↔
      (∀ (a : A) (x : V), f (B₁.lsmul a x) = B₂.lsmul a (f x)) ∧
        (∀ (x : V) (a : A), f (B₁.rsmul x a) = B₂.rsmul (f x) a) := Iff.rfl

namespace IsBimoduleHom

lemma map_lsmul {B₁ : AssocBimodule K A V} {B₂ : AssocBimodule K A W}
    {f : V →ₗ[K] W} (hf : IsBimoduleHom B₁ B₂ f) (a : A) (x : V) :
    f (B₁.lsmul a x) = B₂.lsmul a (f x) := hf.1 a x

lemma map_rsmul {B₁ : AssocBimodule K A V} {B₂ : AssocBimodule K A W}
    {f : V →ₗ[K] W} (hf : IsBimoduleHom B₁ B₂ f) (x : V) (a : A) :
    f (B₁.rsmul x a) = B₂.rsmul (f x) a := hf.2 x a

/-- Composition of two $A$-bimodule maps is an $A$-bimodule map. -/
theorem comp {B₁ : AssocBimodule K A V} {B₂ : AssocBimodule K A W}
    {B₃ : AssocBimodule K A U} {g : W →ₗ[K] U} {f : V →ₗ[K] W}
    (hg : IsBimoduleHom B₂ B₃ g) (hf : IsBimoduleHom B₁ B₂ f) :
    IsBimoduleHom B₁ B₃ (g.comp f) :=
  ⟨fun a x ↦ by simp only [LinearMap.comp_apply, hf.map_lsmul, hg.map_lsmul],
   fun x a ↦ by simp only [LinearMap.comp_apply, hf.map_rsmul, hg.map_rsmul]⟩

end IsBimoduleHom

/-- The identity linear map on an $A$-bimodule is an $A$-bimodule map. -/
lemma isBimoduleHom_id (B₁ : AssocBimodule K A V) :
    IsBimoduleHom B₁ B₁ (LinearMap.id : V →ₗ[K] V) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The zero linear map between two $A$-bimodules is an $A$-bimodule map. -/
lemma isBimoduleHom_zero (B₁ : AssocBimodule K A V) (B₂ : AssocBimodule K A W) :
    IsBimoduleHom B₁ B₂ (0 : V →ₗ[K] W) :=
  ⟨fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero],
   fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero]⟩

/-- Bundled homomorphism of associative $A$-bimodules from `B₁` to `B₂`. -/
@[ext]
structure BimoduleHom (B₁ : AssocBimodule K A V) (B₂ : AssocBimodule K A W)
    extends V →ₗ[K] W where
  /-- Compatibility with left action: $f(a \triangleright_V x) = a \triangleright_W f(x)$. -/
  map_lsmul' : ∀ (a : A) (x : V), toFun (B₁.lsmul a x) = B₂.lsmul a (toFun x)
  /-- Compatibility with right action: $f(x \triangleleft_V a) = f(x) \triangleleft_W a$. -/
  map_rsmul' : ∀ (x : V) (a : A), toFun (B₁.rsmul x a) = B₂.rsmul (toFun x) a

namespace BimoduleHom

variable {B₁ : AssocBimodule K A V} {B₂ : AssocBimodule K A W}
  {B₃ : AssocBimodule K A U}

lemma toLinearMap_injective :
    Function.Injective (toLinearMap : BimoduleHom B₁ B₂ → V →ₗ[K] W)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- `FunLike` instance for bundled $A$-bimodule homomorphisms. -/
instance instFunLike : FunLike (BimoduleHom B₁ B₂) V W where
  coe f := f.toFun
  coe_injective _ _ h := toLinearMap_injective (LinearMap.ext (congr_fun h))
/-- `LinearMapClass` instance for bundled $A$-bimodule homomorphisms over $K$. -/
instance instLinearMapClass : LinearMapClass (BimoduleHom B₁ B₂) K V W where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'
/-- Coercion of a bundled $A$-bimodule homomorphism to its underlying $K$-linear map. -/
instance instCoeOutLinearMap : CoeOut (BimoduleHom B₁ B₂) (V →ₗ[K] W) := ⟨toLinearMap⟩

@[simp, grind =] lemma coe_toLinearMap (f : BimoduleHom B₁ B₂) : ⇑f.toLinearMap = ⇑f := rfl
@[simp, grind =] lemma toLinearMap_apply (f : BimoduleHom B₁ B₂) (x : V) :
    f.toLinearMap x = f x := rfl
@[simp, grind =] lemma mk_apply (f : V →ₗ[K] W)
    (hl : ∀ a x, f (B₁.lsmul a x) = B₂.lsmul a (f x))
    (hr : ∀ x a, f (B₁.rsmul x a) = B₂.rsmul (f x) a) (x : V) :
    (⟨f, hl, hr⟩ : BimoduleHom B₁ B₂) x = f x := rfl
@[simp, grind =] lemma map_lsmul (f : BimoduleHom B₁ B₂) (a : A) (x : V) :
    f (B₁.lsmul a x) = B₂.lsmul a (f x) := f.map_lsmul' a x
@[simp, grind =] lemma map_rsmul (f : BimoduleHom B₁ B₂) (x : V) (a : A) :
    f (B₁.rsmul x a) = B₂.rsmul (f x) a := f.map_rsmul' x a

/-- Every bundled `BimoduleHom` satisfies `IsBimoduleHom`. -/
theorem isBimoduleHom (f : BimoduleHom B₁ B₂) : IsBimoduleHom B₁ B₂ f.toLinearMap :=
  ⟨f.map_lsmul', f.map_rsmul'⟩

/-- Construct a bundled `BimoduleHom` from a linear map satisfying `IsBimoduleHom`. -/
def ofIsBimoduleHom (f : V →ₗ[K] W) (hf : IsBimoduleHom B₁ B₂ f) : BimoduleHom B₁ B₂ :=
  ⟨f, hf.1, hf.2⟩
lemma ofIsBimoduleHom_def (f : V →ₗ[K] W) (hf : IsBimoduleHom B₁ B₂ f) :
    ofIsBimoduleHom f hf = ⟨f, hf.1, hf.2⟩ := rfl
@[simp, grind =] lemma ofIsBimoduleHom_apply (f : V →ₗ[K] W) (hf : IsBimoduleHom B₁ B₂ f)
    (x : V) : ofIsBimoduleHom f hf x = f x := rfl
@[simp, grind =] lemma toLinearMap_ofIsBimoduleHom (f : V →ₗ[K] W) (hf : IsBimoduleHom B₁ B₂ f) :
    (ofIsBimoduleHom f hf).toLinearMap = f := rfl

/-- The zero $A$-bimodule homomorphism. -/
instance instZero : Zero (BimoduleHom B₁ B₂) := ⟨ofIsBimoduleHom 0 (isBimoduleHom_zero B₁ B₂)⟩
@[simp, grind =] lemma zero_apply (x : V) : (0 : BimoduleHom B₁ B₂) x = 0 := rfl
@[simp, grind =] lemma toLinearMap_zero : (0 : BimoduleHom B₁ B₂).toLinearMap = 0 := rfl

/-- The identity $A$-bimodule homomorphism on `B₁`. -/
def id (B₁ : AssocBimodule K A V) : BimoduleHom B₁ B₁ :=
  ofIsBimoduleHom LinearMap.id (isBimoduleHom_id B₁)
lemma id_def (B₁ : AssocBimodule K A V) :
    id B₁ = ofIsBimoduleHom LinearMap.id (isBimoduleHom_id B₁) := rfl
@[simp, grind =] lemma id_apply (B₁ : AssocBimodule K A V) (x : V) : id B₁ x = x := rfl
@[simp, grind =] lemma toLinearMap_id (B₁ : AssocBimodule K A V) :
    (id B₁).toLinearMap = LinearMap.id := rfl

/-- Composition of bundled $A$-bimodule homomorphisms. -/
def comp (g : BimoduleHom B₂ B₃) (f : BimoduleHom B₁ B₂) : BimoduleHom B₁ B₃ :=
  ofIsBimoduleHom (g.toLinearMap.comp f.toLinearMap) (g.isBimoduleHom.comp f.isBimoduleHom)
lemma comp_def (g : BimoduleHom B₂ B₃) (f : BimoduleHom B₁ B₂) :
    g.comp f = ofIsBimoduleHom (g.toLinearMap.comp f.toLinearMap)
      (g.isBimoduleHom.comp f.isBimoduleHom) := rfl
@[simp, grind =] lemma comp_apply (g : BimoduleHom B₂ B₃) (f : BimoduleHom B₁ B₂) (x : V) :
    (g.comp f) x = g (f x) := rfl
@[simp, grind =] lemma toLinearMap_comp (g : BimoduleHom B₂ B₃) (f : BimoduleHom B₁ B₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

/-- Composition of bundled $A$-bimodule homomorphisms is associative. -/
theorem comp_assoc {X : Type*} [AddCommMonoid X] [Module K X] {B₄ : AssocBimodule K A X}
    (h : BimoduleHom B₃ B₄) (g : BimoduleHom B₂ B₃) (f : BimoduleHom B₁ B₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
/-- Left identity law for composition of bundled $A$-bimodule homomorphisms. -/
@[simp, grind =] theorem id_comp (f : BimoduleHom B₁ B₂) : (id B₂).comp f = f := by
  apply toLinearMap_injective; rfl
/-- Right identity law for composition of bundled $A$-bimodule homomorphisms. -/
@[simp, grind =] theorem comp_id (f : BimoduleHom B₁ B₂) : f.comp (id B₁) = f := by
  apply toLinearMap_injective; rfl

end BimoduleHom

/-- Restriction of scalars of an associative $B$-bimodule along a non-unital $K$-algebra
homomorphism $f : A \to B$, giving an $A$-bimodule structure on $W$. -/
def pullbackBimodule (f : A →ₙₐ[K] B) (BW : AssocBimodule K B W) :
    AssocBimodule K A W where
  lsmul := BW.lsmul.comp (f : A →ₗ[K] B)
  rsmul := BW.rsmul.compl₂ (f : A →ₗ[K] B)
  lsmul_mul' a a' w := by
    simp only [LinearMap.comp_apply, LinearMap.coe_ofClass, map_mul, BW.lsmul_mul]
  rsmul_lsmul' a w a' := by
    simp only [LinearMap.compl₂_apply, LinearMap.coe_ofClass, LinearMap.comp_apply,
      BW.rsmul_lsmul]
  rsmul_mul' w a a' := by
    simp only [LinearMap.compl₂_apply, LinearMap.coe_ofClass, map_mul, BW.rsmul_mul]

lemma pullbackBimodule_def (f : A →ₙₐ[K] B) (BW : AssocBimodule K B W) :
    pullbackBimodule f BW =
      ⟨BW.lsmul.comp (f : A →ₗ[K] B), BW.rsmul.compl₂ (f : A →ₗ[K] B),
        (pullbackBimodule f BW).lsmul_mul', (pullbackBimodule f BW).rsmul_lsmul',
        (pullbackBimodule f BW).rsmul_mul'⟩ := rfl
@[simp, grind =] lemma pullbackBimodule_lsmul_apply (f : A →ₙₐ[K] B)
    (BW : AssocBimodule K B W) (a : A) (w : W) :
    (pullbackBimodule f BW).lsmul a w = BW.lsmul (f a) w := rfl
@[simp, grind =] lemma pullbackBimodule_rsmul_apply (f : A →ₙₐ[K] B)
    (BW : AssocBimodule K B W) (w : W) (a : A) :
    (pullbackBimodule f BW).rsmul w a = BW.rsmul w (f a) := rfl
@[simp, grind =] theorem pullbackBimodule_id (BV : AssocBimodule K A V) :
    pullbackBimodule (NonUnitalAlgHom.id K A) BV = BV := by ext a v <;> rfl
theorem pullbackBimodule_comp {C : Type*} [NonUnitalSemiring C] [Module K C]
    (f₁ : A →ₙₐ[K] B) (f₂ : B →ₙₐ[K] C) (BC : AssocBimodule K C U) :
    pullbackBimodule (f₂.comp f₁) BC = pullbackBimodule f₁ (pullbackBimodule f₂ BC) := by
  ext a u <;> rfl

/-- Composition of a bimodule map into a pullback along $f_1$ with a bimodule map into a pullback
along $f_2$ is a bimodule map into the pullback along $f_2 \circ f_1$. -/
theorem IsBimoduleHom.comp_pullback {C : Type*} [NonUnitalSemiring C] [Module K C]
    {B₁ : AssocBimodule K A V} {B₂ : AssocBimodule K B W}
    {B₃ : AssocBimodule K C U} {f₁ : A →ₙₐ[K] B} {f₂ : B →ₙₐ[K] C}
    {g₁ : V →ₗ[K] W} {g₂ : W →ₗ[K] U}
    (hg₂ : IsBimoduleHom B₂ (pullbackBimodule f₂ B₃) g₂)
    (hg₁ : IsBimoduleHom B₁ (pullbackBimodule f₁ B₂) g₁) :
    IsBimoduleHom B₁ (pullbackBimodule (f₂.comp f₁) B₃) (g₂.comp g₁) := by
  refine ⟨fun a x ↦ ?_, fun x a ↦ ?_⟩
  · simp only [LinearMap.comp_apply, pullbackBimodule_lsmul_apply, NonUnitalAlgHom.comp_apply]
    rw [hg₁.map_lsmul, pullbackBimodule_lsmul_apply, hg₂.map_lsmul, pullbackBimodule_lsmul_apply]
  · simp only [LinearMap.comp_apply, pullbackBimodule_rsmul_apply, NonUnitalAlgHom.comp_apply]
    rw [hg₁.map_rsmul, pullbackBimodule_rsmul_apply, hg₂.map_rsmul, pullbackBimodule_rsmul_apply]

end BimoduleMorphisms

section CurvedOOperators

variable {K A V : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [AddCommMonoid V] [Module K V]

/-- Given an associative $A$-bimodule $(V, \triangleright, \triangleleft)$, two $K$-linear maps
$R, S : V \to_K A$, and a $K$-bilinear curvature $\omega : V \to_K V \to_K V$, the pair
$(R, S, \omega)$ is a curved $\mathcal{O}$-operator system if for all $x, y \in V$,
$R(x) R(y) = R(R(x) \triangleright y + x \triangleleft S(y) + \omega(x, y))$ and
$S(x) S(y) = S(R(x) \triangleright y + x \triangleleft S(y) + \omega(x, y))$
(Definition 3.1, Equations (6)–(7)). -/
def IsCurvedOOperator (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (ω : V →ₗ[K] V →ₗ[K] V) : Prop :=
  (∀ x y : V, R x * R y = R (B.lsmul (R x) y + B.rsmul x (S y) + ω x y)) ∧
    (∀ x y : V, S x * S y = S (B.lsmul (R x) y + B.rsmul x (S y) + ω x y))

lemma isCurvedOOperator_def (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (ω : V →ₗ[K] V →ₗ[K] V) :
    IsCurvedOOperator B R S ω =
      ((∀ x y : V, R x * R y = R (B.lsmul (R x) y + B.rsmul x (S y) + ω x y)) ∧
        (∀ x y : V, S x * S y = S (B.lsmul (R x) y + B.rsmul x (S y) + ω x y))) := rfl

/-- Definitional characterization of `IsCurvedOOperator`. -/
@[simp, grind =] lemma isCurvedOOperator_iff (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (ω : V →ₗ[K] V →ₗ[K] V) :
    IsCurvedOOperator B R S ω ↔
      (∀ x y : V, R x * R y = R (B.lsmul (R x) y + B.rsmul x (S y) + ω x y)) ∧
        (∀ x y : V, S x * S y = S (B.lsmul (R x) y + B.rsmul x (S y) + ω x y)) := Iff.rfl

/-- First projected curvature $\omega_1(x, y) = R(\omega(x, y))$ associated to $R$ and $\omega$. -/
def fstCurvature (R : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V) : V →ₗ[K] V →ₗ[K] A := ω.compr₂ R
lemma fstCurvature_def (R : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V) :
    fstCurvature R ω = ω.compr₂ R := rfl
@[simp, grind =] lemma fstCurvature_apply (R : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V) (x y : V) :
    fstCurvature R ω x y = R (ω x y) := rfl

/-- Second projected curvature $\omega_2(x, y) = S(\omega(x, y))$ associated to $S$ and $\omega$. -/
def sndCurvature (S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V) : V →ₗ[K] V →ₗ[K] A := ω.compr₂ S
lemma sndCurvature_def (S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V) :
    sndCurvature S ω = ω.compr₂ S := rfl
@[simp, grind =] lemma sndCurvature_apply (S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V) (x y : V) :
    sndCurvature S ω x y = S (ω x y) := rfl

namespace IsCurvedOOperator

lemma map_mul_left {B : AssocBimodule K A V} {R S : V →ₗ[K] A} {ω : V →ₗ[K] V →ₗ[K] V}
    (h : IsCurvedOOperator B R S ω) (x y : V) :
    R x * R y = R (B.lsmul (R x) y + B.rsmul x (S y) + ω x y) := h.1 x y
lemma map_mul_right {B : AssocBimodule K A V} {R S : V →ₗ[K] A} {ω : V →ₗ[K] V →ₗ[K] V}
    (h : IsCurvedOOperator B R S ω) (x y : V) :
    S x * S y = S (B.lsmul (R x) y + B.rsmul x (S y) + ω x y) := h.2 x y

/-- Projected form of the left operator identity:
$R(x) R(y) = R(R(x) \triangleright y + x \triangleleft S(y)) + \omega_1(x, y)$. -/
theorem map_mul_left_eq_add_fstCurvature {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    {ω : V →ₗ[K] V →ₗ[K] V} (h : IsCurvedOOperator B R S ω) (x y : V) :
    R x * R y = R (B.lsmul (R x) y + B.rsmul x (S y)) + fstCurvature R ω x y := by
  rw [h.map_mul_left x y, map_add, fstCurvature_apply]

/-- Projected form of the right operator identity:
$S(x) S(y) = S(R(x) \triangleright y + x \triangleleft S(y)) + \omega_2(x, y)$. -/
theorem map_mul_right_eq_add_sndCurvature {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    {ω : V →ₗ[K] V →ₗ[K] V} (h : IsCurvedOOperator B R S ω) (x y : V) :
    S x * S y = S (B.lsmul (R x) y + B.rsmul x (S y)) + sndCurvature S ω x y := by
  rw [h.map_mul_right x y, map_add, sndCurvature_apply]

end IsCurvedOOperator

/-- Tensor-product formulation of curved $\mathcal{O}$-operator systems for a linear curvature map
$\omega_T : V \otimes_K V \to_K V$. -/
def IsTensorCurvedOOperator (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (ωT : V ⊗[K] V →ₗ[K] V) : Prop :=
  (∀ x y : V, R x * R y = R (B.lsmul (R x) y + B.rsmul x (S y) + ωT (x ⊗ₜ[K] y))) ∧
    (∀ x y : V, S x * S y = S (B.lsmul (R x) y + B.rsmul x (S y) + ωT (x ⊗ₜ[K] y)))

lemma isTensorCurvedOOperator_def (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (ωT : V ⊗[K] V →ₗ[K] V) :
    IsTensorCurvedOOperator B R S ωT =
      ((∀ x y : V, R x * R y = R (B.lsmul (R x) y + B.rsmul x (S y) + ωT (x ⊗ₜ[K] y))) ∧
        (∀ x y : V, S x * S y = S (B.lsmul (R x) y + B.rsmul x (S y) + ωT (x ⊗ₜ[K] y)))) := rfl

@[simp, grind =] lemma isTensorCurvedOOperator_iff (B : AssocBimodule K A V)
    (R S : V →ₗ[K] A) (ωT : V ⊗[K] V →ₗ[K] V) :
    IsTensorCurvedOOperator B R S ωT ↔
      (∀ x y : V, R x * R y = R (B.lsmul (R x) y + B.rsmul x (S y) + ωT (x ⊗ₜ[K] y))) ∧
        (∀ x y : V, S x * S y = S (B.lsmul (R x) y + B.rsmul x (S y) + ωT (x ⊗ₜ[K] y))) := Iff.rfl

/-- Equivalence between bilinear curvature `ω` and its tensor-product lift
`TensorProduct.lift ω`. -/
@[grind =]
theorem isTensorCurvedOOperator_lift_iff (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (ω : V →ₗ[K] V →ₗ[K] V) :
    IsTensorCurvedOOperator B R S (TensorProduct.lift ω) ↔ IsCurvedOOperator B R S ω := by
  simp only [isTensorCurvedOOperator_iff, isCurvedOOperator_iff, TensorProduct.lift.tmul]

/-- Equivalence between tensor curvature `ωT` and its curried bilinear map
`TensorProduct.curry ωT`. -/
@[grind =]
theorem isCurvedOOperator_curry_iff (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (ωT : V ⊗[K] V →ₗ[K] V) :
    IsCurvedOOperator B R S (TensorProduct.curry ωT) ↔ IsTensorCurvedOOperator B R S ωT := by
  simp only [isCurvedOOperator_iff, isTensorCurvedOOperator_iff, TensorProduct.curry_apply]

end CurvedOOperators

/-- Bundled curved $\mathcal{O}$-operator pair `(fstOp, sndOp, curv)` associated to an associative
$A$-bimodule `B`. -/
@[ext]
structure CurvedOOperator (K A V : Type*) [CommSemiring K] [NonUnitalSemiring A] [Module K A]
    [AddCommMonoid V] [Module K V] (B : AssocBimodule K A V) where
  /-- First linear operator $R : V \to_K A$. -/
  fstOp : V →ₗ[K] A
  /-- Second linear operator $S : V \to_K A$. -/
  sndOp : V →ₗ[K] A
  /-- Bilinear curvature map $\omega : V \to_K V \to_K V$. -/
  curv : V →ₗ[K] V →ₗ[K] V
  /-- First defining identity
  $R(x) R(y) = R(R(x) \triangleright y + x \triangleleft S(y) + \omega(x, y))$. -/
  fstOp_mul_fstOp' : ∀ x y : V,
    fstOp x * fstOp y = fstOp (B.lsmul (fstOp x) y + B.rsmul x (sndOp y) + curv x y)
  /-- Second defining identity
  $S(x) S(y) = S(R(x) \triangleright y + x \triangleleft S(y) + \omega(x, y))$. -/
  sndOp_mul_sndOp' : ∀ x y : V,
    sndOp x * sndOp y = sndOp (B.lsmul (fstOp x) y + B.rsmul x (sndOp y) + curv x y)

section CurvedOOperators

variable {K A V : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [AddCommMonoid V] [Module K V]

namespace CurvedOOperator

variable {B : AssocBimodule K A V}

lemma fstOp_mul_fstOp (O : CurvedOOperator K A V B) (x y : V) :
    O.fstOp x * O.fstOp y =
      O.fstOp (B.lsmul (O.fstOp x) y + B.rsmul x (O.sndOp y) + O.curv x y) :=
  O.fstOp_mul_fstOp' x y
lemma sndOp_mul_sndOp (O : CurvedOOperator K A V B) (x y : V) :
    O.sndOp x * O.sndOp y =
      O.sndOp (B.lsmul (O.fstOp x) y + B.rsmul x (O.sndOp y) + O.curv x y) :=
  O.sndOp_mul_sndOp' x y

/-- Every bundled `CurvedOOperator` satisfies `IsCurvedOOperator`. -/
theorem isCurvedOOperator (O : CurvedOOperator K A V B) :
    IsCurvedOOperator B O.fstOp O.sndOp O.curv := ⟨O.fstOp_mul_fstOp', O.sndOp_mul_sndOp'⟩

/-- Construct a bundled `CurvedOOperator` from `(R, S, ω)` satisfying `IsCurvedOOperator`. -/
def ofIsCurvedOOperator {B : AssocBimodule K A V} (R S : V →ₗ[K] A)
    (ω : V →ₗ[K] V →ₗ[K] V) (h : IsCurvedOOperator B R S ω) : CurvedOOperator K A V B :=
  ⟨R, S, ω, h.1, h.2⟩
lemma ofIsCurvedOOperator_def (R S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V)
    (h : IsCurvedOOperator B R S ω) : ofIsCurvedOOperator R S ω h = ⟨R, S, ω, h.1, h.2⟩ := rfl
@[simp, grind =] lemma ofIsCurvedOOperator_fstOp (R S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V)
    (h : IsCurvedOOperator B R S ω) : (ofIsCurvedOOperator R S ω h).fstOp = R := rfl
@[simp, grind =] lemma ofIsCurvedOOperator_sndOp (R S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V)
    (h : IsCurvedOOperator B R S ω) : (ofIsCurvedOOperator R S ω h).sndOp = S := rfl
@[simp, grind =] lemma ofIsCurvedOOperator_curv (R S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V)
    (h : IsCurvedOOperator B R S ω) : (ofIsCurvedOOperator R S ω h).curv = ω := rfl

/-- The trivial curved $\mathcal{O}$-operator with zero operators and zero curvature. -/
instance instZero : Zero (CurvedOOperator K A V B) :=
  ⟨⟨0, 0, 0, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
@[simp, grind =] lemma zero_fstOp : (0 : CurvedOOperator K A V B).fstOp = 0 := rfl
@[simp, grind =] lemma zero_sndOp : (0 : CurvedOOperator K A V B).sndOp = 0 := rfl
@[simp, grind =] lemma zero_curv : (0 : CurvedOOperator K A V B).curv = 0 := rfl

end CurvedOOperator

section CurvedOOperatorMorphisms

variable {B_alg C_alg : Type*} [NonUnitalSemiring B_alg] [Module K B_alg]
  [NonUnitalSemiring C_alg] [Module K C_alg]
  {W U : Type*} [AddCommMonoid W] [Module K W] [AddCommMonoid U] [Module K U]

/-- A morphism of curved $\mathcal{O}$-operator pairs from $(A, V, R, S, \omega)$ to
$(B, W, P, T, \nu)$ consists of a non-unital $K$-algebra map $f : A \to B$ and an $A$-bimodule
map $g : V \to W$ (with $W$ viewed via $f$) intertwining the operators ($f \circ R = P \circ g$ and
$f \circ S = T \circ g$) and the curvatures ($g(\omega(x, y)) = \nu(g(x), g(y))$). -/
def IsCurvedOOperatorHom (B₁ : AssocBimodule K A V) (B₂ : AssocBimodule K B_alg W)
    (R S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V)
    (P T : W →ₗ[K] B_alg) (ν : W →ₗ[K] W →ₗ[K] W)
    (f : A →ₙₐ[K] B_alg) (g : V →ₗ[K] W) : Prop :=
  IsBimoduleHom B₁ (pullbackBimodule f B₂) g ∧
    (f : A →ₗ[K] B_alg) ∘ₗ R = P ∘ₗ g ∧
    (f : A →ₗ[K] B_alg) ∘ₗ S = T ∘ₗ g ∧
    (∀ x y : V, g (ω x y) = ν (g x) (g y))

lemma isCurvedOOperatorHom_def (B₁ : AssocBimodule K A V)
    (B₂ : AssocBimodule K B_alg W) (R S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V)
    (P T : W →ₗ[K] B_alg) (ν : W →ₗ[K] W →ₗ[K] W) (f : A →ₙₐ[K] B_alg) (g : V →ₗ[K] W) :
    IsCurvedOOperatorHom B₁ B₂ R S ω P T ν f g =
      (IsBimoduleHom B₁ (pullbackBimodule f B₂) g ∧
        (f : A →ₗ[K] B_alg) ∘ₗ R = P ∘ₗ g ∧ (f : A →ₗ[K] B_alg) ∘ₗ S = T ∘ₗ g ∧
        (∀ x y : V, g (ω x y) = ν (g x) (g y))) := rfl
@[simp, grind =] lemma isCurvedOOperatorHom_iff (B₁ : AssocBimodule K A V)
    (B₂ : AssocBimodule K B_alg W) (R S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V)
    (P T : W →ₗ[K] B_alg) (ν : W →ₗ[K] W →ₗ[K] W) (f : A →ₙₐ[K] B_alg) (g : V →ₗ[K] W) :
    IsCurvedOOperatorHom B₁ B₂ R S ω P T ν f g ↔
      IsBimoduleHom B₁ (pullbackBimodule f B₂) g ∧
        (f : A →ₗ[K] B_alg) ∘ₗ R = P ∘ₗ g ∧ (f : A →ₗ[K] B_alg) ∘ₗ S = T ∘ₗ g ∧
        (∀ x y : V, g (ω x y) = ν (g x) (g y)) := Iff.rfl

/-- Tensor-product characterization of curvature intertwining in `IsCurvedOOperatorHom`:
$g \circ \mathrm{lift}(\omega) = \mathrm{lift}(\nu) \circ (g \otimes g)$. -/
theorem isCurvedOOperatorHom_tensor_iff (B₁ : AssocBimodule K A V)
    (B₂ : AssocBimodule K B_alg W) (R S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V)
    (P T : W →ₗ[K] B_alg) (ν : W →ₗ[K] W →ₗ[K] W) (f : A →ₙₐ[K] B_alg) (g : V →ₗ[K] W) :
    IsCurvedOOperatorHom B₁ B₂ R S ω P T ν f g ↔
      IsBimoduleHom B₁ (pullbackBimodule f B₂) g ∧
        (f : A →ₗ[K] B_alg) ∘ₗ R = P ∘ₗ g ∧
        (f : A →ₗ[K] B_alg) ∘ₗ S = T ∘ₗ g ∧
        g ∘ₗ TensorProduct.lift ω = TensorProduct.lift ν ∘ₗ TensorProduct.map g g := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hω
    refine TensorProduct.ext' fun x y ↦ ?_
    simpa only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul] using hω x y
  · intro h x y
    simpa only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul] using
      DFunLike.congr_fun h (x ⊗ₜ[K] y)

/-- The identity pair $(\mathrm{id}_A, \mathrm{id}_V)$ is a curved $\mathcal{O}$-operator
morphism. -/
lemma isCurvedOOperatorHom_id (B₁ : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (ω : V →ₗ[K] V →ₗ[K] V) :
    IsCurvedOOperatorHom B₁ B₁ R S ω R S ω (NonUnitalAlgHom.id K A) LinearMap.id :=
  ⟨by rw [pullbackBimodule_id]; exact isBimoduleHom_id B₁,
   by ext x; rfl, by ext x; rfl, fun _ _ ↦ rfl⟩

/-- The zero pair $(0, 0)$ is a curved $\mathcal{O}$-operator morphism. -/
lemma isCurvedOOperatorHom_zero (B₁ : AssocBimodule K A V)
    (B₂ : AssocBimodule K B_alg W) (R S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V)
    (P T : W →ₗ[K] B_alg) (ν : W →ₗ[K] W →ₗ[K] W) :
    IsCurvedOOperatorHom B₁ B₂ R S ω P T ν (0 : A →ₙₐ[K] B_alg) (0 : V →ₗ[K] W) :=
  ⟨isBimoduleHom_zero B₁ (pullbackBimodule 0 B₂),
   by ext x; simp, by ext x; simp, fun _ _ ↦ by simp⟩

/-- Composition of curved $\mathcal{O}$-operator morphisms. -/
theorem IsCurvedOOperatorHom.comp {B₁ : AssocBimodule K A V}
    {B₂ : AssocBimodule K B_alg W} {B₃ : AssocBimodule K C_alg U}
    {R S : V →ₗ[K] A} {ω : V →ₗ[K] V →ₗ[K] V}
    {P T : W →ₗ[K] B_alg} {ν : W →ₗ[K] W →ₗ[K] W}
    {Q M : U →ₗ[K] C_alg} {η : U →ₗ[K] U →ₗ[K] U}
    {f₁ : A →ₙₐ[K] B_alg} {g₁ : V →ₗ[K] W} {f₂ : B_alg →ₙₐ[K] C_alg} {g₂ : W →ₗ[K] U}
    (h₂ : IsCurvedOOperatorHom B₂ B₃ P T ν Q M η f₂ g₂)
    (h₁ : IsCurvedOOperatorHom B₁ B₂ R S ω P T ν f₁ g₁) :
    IsCurvedOOperatorHom B₁ B₃ R S ω Q M η (f₂.comp f₁) (g₂.comp g₁) := by
  refine ⟨h₂.1.comp_pullback h₁.1, ?_, ?_, fun x y ↦ ?_⟩
  · ext x; simpa only [LinearMap.comp_apply, LinearMap.coe_ofClass, NonUnitalAlgHom.comp_apply]
      using (congrArg f₂ (DFunLike.congr_fun h₁.2.1 x)).trans (DFunLike.congr_fun h₂.2.1 (g₁ x))
  · ext x; simpa only [LinearMap.comp_apply, LinearMap.coe_ofClass, NonUnitalAlgHom.comp_apply]
      using (congrArg f₂ (DFunLike.congr_fun h₁.2.2.1 x)).trans (DFunLike.congr_fun h₂.2.2.1 (g₁ x))
  · simp only [LinearMap.comp_apply]; rw [h₁.2.2.2 x y, h₂.2.2.2 (g₁ x) (g₁ y)]

/-- Bundled morphism of curved $\mathcal{O}$-operator systems between two `CurvedOOperator`s. -/
@[ext]
structure CurvedOOperatorHom {B₁ : AssocBimodule K A V}
    {B₂ : AssocBimodule K B_alg W}
    (O₁ : CurvedOOperator K A V B₁) (O₂ : CurvedOOperator K B_alg W B₂) where
  /-- Algebra homomorphism $f : A \to B$. -/
  toAlgHom : A →ₙₐ[K] B_alg
  /-- Linear map $g : V \to_K W$. -/
  toLinearMap : V →ₗ[K] W
  /-- $g$ is an $A$-bimodule map into $W$ viewed via $f$. -/
  isBimoduleHom' : IsBimoduleHom B₁ (pullbackBimodule toAlgHom B₂) toLinearMap
  /-- Intertwining of the first operators: $f \circ R = P \circ g$. -/
  comp_fstOp' : (toAlgHom : A →ₗ[K] B_alg) ∘ₗ O₁.fstOp = O₂.fstOp ∘ₗ toLinearMap
  /-- Intertwining of the second operators: $f \circ S = T \circ g$. -/
  comp_sndOp' : (toAlgHom : A →ₗ[K] B_alg) ∘ₗ O₁.sndOp = O₂.sndOp ∘ₗ toLinearMap
  /-- Compatibility of curvatures: $g(\omega(x, y)) = \nu(g(x), g(y))$. -/
  map_curv' : ∀ x y : V, toLinearMap (O₁.curv x y) = O₂.curv (toLinearMap x) (toLinearMap y)

namespace CurvedOOperatorHom

variable {B₁ : AssocBimodule K A V} {B₂ : AssocBimodule K B_alg W}
  {B₃ : AssocBimodule K C_alg U} {O₁ : CurvedOOperator K A V B₁}
  {O₂ : CurvedOOperator K B_alg W B₂} {O₃ : CurvedOOperator K C_alg U B₃}

theorem isCurvedOOperatorHom (φ : CurvedOOperatorHom O₁ O₂) :
    IsCurvedOOperatorHom B₁ B₂ O₁.fstOp O₁.sndOp O₁.curv O₂.fstOp O₂.sndOp O₂.curv
      φ.toAlgHom φ.toLinearMap := ⟨φ.isBimoduleHom', φ.comp_fstOp', φ.comp_sndOp', φ.map_curv'⟩

/-- Construct a bundled `CurvedOOperatorHom` from `(f, g)` satisfying `IsCurvedOOperatorHom`. -/
def ofIsCurvedOOperatorHom (f : A →ₙₐ[K] B_alg) (g : V →ₗ[K] W)
    (h : IsCurvedOOperatorHom B₁ B₂ O₁.fstOp O₁.sndOp O₁.curv O₂.fstOp O₂.sndOp O₂.curv f g) :
    CurvedOOperatorHom O₁ O₂ := ⟨f, g, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The zero morphism between curved $\mathcal{O}$-operator systems. -/
instance instZero : Zero (CurvedOOperatorHom O₁ O₂) where
  zero := ofIsCurvedOOperatorHom 0 0
    (isCurvedOOperatorHom_zero B₁ B₂ O₁.fstOp O₁.sndOp O₁.curv O₂.fstOp O₂.sndOp O₂.curv)
@[simp, grind =] lemma zero_toAlgHom : (0 : CurvedOOperatorHom O₁ O₂).toAlgHom = 0 := rfl
@[simp, grind =] lemma zero_toLinearMap : (0 : CurvedOOperatorHom O₁ O₂).toLinearMap = 0 := rfl

/-- The identity morphism on a curved $\mathcal{O}$-operator system. -/
def id (O₁ : CurvedOOperator K A V B₁) : CurvedOOperatorHom O₁ O₁ :=
  ofIsCurvedOOperatorHom (NonUnitalAlgHom.id K A) LinearMap.id
    (isCurvedOOperatorHom_id B₁ O₁.fstOp O₁.sndOp O₁.curv)
@[simp, grind =] lemma id_toAlgHom : (id O₁).toAlgHom = NonUnitalAlgHom.id K A := rfl
@[simp, grind =] lemma id_toLinearMap : (id O₁).toLinearMap = LinearMap.id := rfl

/-- Composition of bundled curved $\mathcal{O}$-operator morphisms. -/
def comp (ψ : CurvedOOperatorHom O₂ O₃) (φ : CurvedOOperatorHom O₁ O₂) :
    CurvedOOperatorHom O₁ O₃ :=
  ofIsCurvedOOperatorHom (ψ.toAlgHom.comp φ.toAlgHom) (ψ.toLinearMap.comp φ.toLinearMap)
    (ψ.isCurvedOOperatorHom.comp φ.isCurvedOOperatorHom)
@[simp, grind =] lemma comp_toAlgHom (ψ : CurvedOOperatorHom O₂ O₃)
    (φ : CurvedOOperatorHom O₁ O₂) : (ψ.comp φ).toAlgHom = ψ.toAlgHom.comp φ.toAlgHom := rfl
@[simp, grind =] lemma comp_toLinearMap (ψ : CurvedOOperatorHom O₂ O₃)
    (φ : CurvedOOperatorHom O₁ O₂) :
    (ψ.comp φ).toLinearMap = ψ.toLinearMap.comp φ.toLinearMap := rfl

/-- Associativity of composition for curved $\mathcal{O}$-operator morphisms. -/
theorem comp_assoc {D_alg : Type*} [NonUnitalSemiring D_alg] [Module K D_alg]
    {X : Type*} [AddCommMonoid X] [Module K X] {B₄ : AssocBimodule K D_alg X}
    {O₄ : CurvedOOperator K D_alg X B₄} (χ : CurvedOOperatorHom O₃ O₄)
    (ψ : CurvedOOperatorHom O₂ O₃) (φ : CurvedOOperatorHom O₁ O₂) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext <;> rfl
@[simp, grind =] theorem id_comp (φ : CurvedOOperatorHom O₁ O₂) : (id O₂).comp φ = φ := by
  ext <;> rfl
@[simp, grind =] theorem comp_id (φ : CurvedOOperatorHom O₁ O₂) : φ.comp (id O₁) = φ := by
  ext <;> rfl

end CurvedOOperatorHom

/-- Literal four-equation morphism predicate including both direct and cross intertwining
$f \circ R = P \circ g$, $f \circ R = T \circ g$, $f \circ S = P \circ g$, and
$f \circ S = T \circ g$. -/
def IsStrictCurvedOOperatorHom (B₁ : AssocBimodule K A V)
    (B₂ : AssocBimodule K B_alg W) (R S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V)
    (P T : W →ₗ[K] B_alg) (ν : W →ₗ[K] W →ₗ[K] W) (f : A →ₙₐ[K] B_alg) (g : V →ₗ[K] W) :
    Prop :=
  IsBimoduleHom B₁ (pullbackBimodule f B₂) g ∧
    (f : A →ₗ[K] B_alg) ∘ₗ R = P ∘ₗ g ∧ (f : A →ₗ[K] B_alg) ∘ₗ R = T ∘ₗ g ∧
    (f : A →ₗ[K] B_alg) ∘ₗ S = P ∘ₗ g ∧ (f : A →ₗ[K] B_alg) ∘ₗ S = T ∘ₗ g ∧
    (∀ x y : V, g (ω x y) = ν (g x) (g y))

lemma isStrictCurvedOOperatorHom_def (B₁ : AssocBimodule K A V)
    (B₂ : AssocBimodule K B_alg W) (R S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V)
    (P T : W →ₗ[K] B_alg) (ν : W →ₗ[K] W →ₗ[K] W) (f : A →ₙₐ[K] B_alg) (g : V →ₗ[K] W) :
    IsStrictCurvedOOperatorHom B₁ B₂ R S ω P T ν f g =
      (IsBimoduleHom B₁ (pullbackBimodule f B₂) g ∧
        (f : A →ₗ[K] B_alg) ∘ₗ R = P ∘ₗ g ∧ (f : A →ₗ[K] B_alg) ∘ₗ R = T ∘ₗ g ∧
        (f : A →ₗ[K] B_alg) ∘ₗ S = P ∘ₗ g ∧ (f : A →ₗ[K] B_alg) ∘ₗ S = T ∘ₗ g ∧
        (∀ x y : V, g (ω x y) = ν (g x) (g y))) := rfl
@[simp, grind =] lemma isStrictCurvedOOperatorHom_iff (B₁ : AssocBimodule K A V)
    (B₂ : AssocBimodule K B_alg W) (R S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V)
    (P T : W →ₗ[K] B_alg) (ν : W →ₗ[K] W →ₗ[K] W) (f : A →ₙₐ[K] B_alg) (g : V →ₗ[K] W) :
    IsStrictCurvedOOperatorHom B₁ B₂ R S ω P T ν f g ↔
      IsBimoduleHom B₁ (pullbackBimodule f B₂) g ∧
        (f : A →ₗ[K] B_alg) ∘ₗ R = P ∘ₗ g ∧ (f : A →ₗ[K] B_alg) ∘ₗ R = T ∘ₗ g ∧
        (f : A →ₗ[K] B_alg) ∘ₗ S = P ∘ₗ g ∧ (f : A →ₗ[K] B_alg) ∘ₗ S = T ∘ₗ g ∧
        (∀ x y : V, g (ω x y) = ν (g x) (g y)) := Iff.rfl

/-- Every strict four-equation morphism is a curved $\mathcal{O}$-operator morphism. -/
theorem IsStrictCurvedOOperatorHom.isCurvedOOperatorHom {B₁ : AssocBimodule K A V}
    {B₂ : AssocBimodule K B_alg W} {R S : V →ₗ[K] A} {ω : V →ₗ[K] V →ₗ[K] V}
    {P T : W →ₗ[K] B_alg} {ν : W →ₗ[K] W →ₗ[K] W} {f : A →ₙₐ[K] B_alg} {g : V →ₗ[K] W}
    (h : IsStrictCurvedOOperatorHom B₁ B₂ R S ω P T ν f g) :
    IsCurvedOOperatorHom B₁ B₂ R S ω P T ν f g := ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- The identity pair $(\mathrm{id}_A, \mathrm{id}_V)$ satisfies `IsStrictCurvedOOperatorHom` if
and only if $R = S$. -/
theorem isStrictCurvedOOperatorHom_id_iff_eq (B₁ : AssocBimodule K A V)
    (R S : V →ₗ[K] A) (ω : V →ₗ[K] V →ₗ[K] V) :
    IsStrictCurvedOOperatorHom B₁ B₁ R S ω R S ω (NonUnitalAlgHom.id K A) LinearMap.id ↔ R = S := by
  have hid : (NonUnitalAlgHom.id K A : A →ₗ[K] A) = LinearMap.id := by ext x; rfl
  simp only [isStrictCurvedOOperatorHom_iff, pullbackBimodule_id, hid,
    LinearMap.id_comp, LinearMap.comp_id, true_and, isBimoduleHom_id]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.symm, fun _ _ ↦ rfl⟩⟩

end CurvedOOperatorMorphisms
end CurvedOOperators

section Specializations

section SemiringSpecializations

variable {K A V : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [AddCommMonoid V] [Module K V]

/-- An (uncurved) $\mathcal{O}$-operator system $(R, S)$ associated to an associative $A$-bimodule
$B$ satisfies $R(x) R(y) = R(R(x) \triangleright y + x \triangleleft S(y))$ and
$S(x) S(y) = S(R(x) \triangleright y + x \triangleleft S(y))$ for all $x, y \in V$. -/
def IsOOperatorPair (B : AssocBimodule K A V) (R S : V →ₗ[K] A) : Prop :=
  (∀ x y : V, R x * R y = R (B.lsmul (R x) y + B.rsmul x (S y))) ∧
    (∀ x y : V, S x * S y = S (B.lsmul (R x) y + B.rsmul x (S y)))

lemma isOOperatorPair_def (B : AssocBimodule K A V) (R S : V →ₗ[K] A) :
    IsOOperatorPair B R S =
      ((∀ x y : V, R x * R y = R (B.lsmul (R x) y + B.rsmul x (S y))) ∧
        (∀ x y : V, S x * S y = S (B.lsmul (R x) y + B.rsmul x (S y)))) := rfl
@[simp, grind =] lemma isOOperatorPair_iff (B : AssocBimodule K A V) (R S : V →ₗ[K] A) :
    IsOOperatorPair B R S ↔
      (∀ x y : V, R x * R y = R (B.lsmul (R x) y + B.rsmul x (S y))) ∧
        (∀ x y : V, S x * S y = S (B.lsmul (R x) y + B.rsmul x (S y))) := Iff.rfl

/-- A curved $\mathcal{O}$-operator system with vanishing curvature $\omega = 0$ is an uncurved
$\mathcal{O}$-operator system. -/
@[simp high, grind =]
theorem isCurvedOOperator_zero_curv_iff (B : AssocBimodule K A V) (R S : V →ₗ[K] A) :
    IsCurvedOOperator B R S 0 ↔ IsOOperatorPair B R S := by
  simp only [isCurvedOOperator_iff, isOOperatorPair_iff, LinearMap.zero_apply, add_zero]

/-- Example 3.2(b): when $R = S$, an uncurved $\mathcal{O}$-operator system $(R, R)$ is a relative
Rota–Baxter ($\mathcal{O}$-) operator `IsRelRotaBaxterOperator`. -/
theorem isOOperatorPair_self_iff (B : AssocBimodule K A V) (R : V →ₗ[K] A) :
    IsOOperatorPair B R R ↔ IsRelRotaBaxterOperator B R := by
  simp only [isOOperatorPair_iff, isRelRotaBaxterOperator_iff, and_self]

/-- Example 3.2(d), Equation (8): $(A, M, R, 0)$ is an $\mathcal{O}$-operator system if and only if
$R(x) R(y) = R(R(x) \triangleright y)$ for all $x, y \in M$. -/
theorem isOOperatorPair_zero_right_iff (B : AssocBimodule K A V) (R : V →ₗ[K] A) :
    IsOOperatorPair B R 0 ↔ ∀ x y : V, R x * R y = R (B.lsmul (R x) y) := by
  simp only [isOOperatorPair_iff, LinearMap.zero_apply, map_zero, add_zero, zero_mul,
    forall_const, and_true]

/-- Example 3.2(d), Equation (9): $(A, M, 0, R)$ is an $\mathcal{O}$-operator system if and only if
$R(x) R(y) = R(x \triangleleft R(y))$ for all $x, y \in M$. -/
theorem isOOperatorPair_zero_left_iff (B : AssocBimodule K A V) (R : V →ₗ[K] A) :
    IsOOperatorPair B 0 R ↔ ∀ x y : V, R x * R y = R (B.rsmul x (R y)) := by
  simp only [isOOperatorPair_iff, LinearMap.zero_apply, map_zero, zero_add, zero_mul,
    forall_const, true_and]

/-- Example 3.3, Equation (10): a linear map $R : V \to_K A$ is a $\sigma$-twisted
$\mathcal{O}$-operator for a non-unital $K$-algebra endomorphism $\sigma : A \to A$ if
$R(x) R(y) = R(R(x) \triangleright y + x \triangleleft \sigma(R(y)))$ for all $x, y \in V$. -/
def IsSigmaTwistedOOperator (B : AssocBimodule K A V) (σ : A →ₙₐ[K] A) (R : V →ₗ[K] A) : Prop :=
  ∀ x y : V, R x * R y = R (B.lsmul (R x) y + B.rsmul x (σ (R y)))

lemma isSigmaTwistedOOperator_def (B : AssocBimodule K A V) (σ : A →ₙₐ[K] A) (R : V →ₗ[K] A) :
    IsSigmaTwistedOOperator B σ R =
      ∀ x y : V, R x * R y = R (B.lsmul (R x) y + B.rsmul x (σ (R y))) := rfl

@[simp, grind =]
lemma isSigmaTwistedOOperator_iff (B : AssocBimodule K A V) (σ : A →ₙₐ[K] A) (R : V →ₗ[K] A) :
    IsSigmaTwistedOOperator B σ R ↔
      ∀ x y : V, R x * R y = R (B.lsmul (R x) y + B.rsmul x (σ (R y))) := Iff.rfl

/-- Example 3.3: if $(A, M, R)$ is a $\sigma$-twisted $\mathcal{O}$-operator algebra with
$R^\sigma = \sigma \circ R$, then $(A, M, R, R^\sigma)$ is an $\mathcal{O}$-operator system. -/
theorem IsSigmaTwistedOOperator.isOOperatorPair {B : AssocBimodule K A V} {σ : A →ₙₐ[K] A}
    {R : V →ₗ[K] A} (h : IsSigmaTwistedOOperator B σ R) :
    IsOOperatorPair B R ((σ : A →ₗ[K] A) ∘ₗ R) := by
  refine ⟨fun x y ↦ h x y, fun x y ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.coe_ofClass]
  rw [← map_mul, h x y]

/-- A curved Rota–Baxter system $(A, R, S, \omega)$ on an associative $K$-algebra $A$ satisfies
$R(a) R(b) = R(R(a) b + a S(b) + \omega(a, b))$ and
$S(a) S(b) = S(R(a) b + a S(b) + \omega(a, b))$ for all $a, b \in A$. -/
def IsCurvedRotaBaxterPair (R S : A →ₗ[K] A) (ω : A →ₗ[K] A →ₗ[K] A) : Prop :=
  (∀ a b : A, R a * R b = R (R a * b + a * S b + ω a b)) ∧
    (∀ a b : A, S a * S b = S (R a * b + a * S b + ω a b))

lemma isCurvedRotaBaxterPair_def (R S : A →ₗ[K] A) (ω : A →ₗ[K] A →ₗ[K] A) :
    IsCurvedRotaBaxterPair R S ω =
      ((∀ a b : A, R a * R b = R (R a * b + a * S b + ω a b)) ∧
        (∀ a b : A, S a * S b = S (R a * b + a * S b + ω a b))) := rfl
@[simp, grind =] lemma isCurvedRotaBaxterPair_iff (R S : A →ₗ[K] A) (ω : A →ₗ[K] A →ₗ[K] A) :
    IsCurvedRotaBaxterPair R S ω ↔
      (∀ a b : A, R a * R b = R (R a * b + a * S b + ω a b)) ∧
        (∀ a b : A, S a * S b = S (R a * b + a * S b + ω a b)) := Iff.rfl

/-- Example 3.2(a): on the adjoint $A$-bimodule, a curved $\mathcal{O}$-operator system
$(A, A, R, S, \omega)$ is a curved Rota–Baxter system. -/
theorem isCurvedOOperator_adjoint_iff [IsScalarTower K A A] [SMulCommClass K A A]
    (R S : A →ₗ[K] A) (ω : A →ₗ[K] A →ₗ[K] A) :
    IsCurvedOOperator (AssocBimodule.adjoint K A) R S ω ↔ IsCurvedRotaBaxterPair R S ω := by
  simp only [isCurvedOOperator_iff, isCurvedRotaBaxterPair_iff,
    AssocBimodule.adjoint_lsmul_apply, AssocBimodule.adjoint_rsmul_apply]

/-- Example 3.2(b): on the adjoint $A$-bimodule with $R = S$ and $\omega(a, b) = w \cdot (a b)$, a
curved $\mathcal{O}$-operator system is a Rota–Baxter operator of weight $w$. -/
theorem isCurvedOOperator_adjoint_smul_mul_iff [IsScalarTower K A A] [SMulCommClass K A A]
    (w : K) (R : A →ₗ[K] A) :
    IsCurvedOOperator (AssocBimodule.adjoint K A) R R (w • LinearMap.mul K A) ↔
      IsRotaBaxterOperator w R := by
  simp only [isCurvedOOperator_iff, isRotaBaxterOperator_iff,
    AssocBimodule.adjoint_lsmul_apply, AssocBimodule.adjoint_rsmul_apply,
    LinearMap.smul_apply, LinearMap.mul_apply', and_self]

/-- Example 3.2(c): a weighted $\mathcal{O}$-operator of weight $w \in K$ with respect to an
$A$-bimodule $B$ and $K$-bilinear multiplication `mulV` on $V$. -/
def IsWeightedOOperator (B : AssocBimodule K A V) (mulV : V →ₗ[K] V →ₗ[K] V)
    (w : K) (R : V →ₗ[K] A) : Prop :=
  ∀ x y : V, R x * R y = R (B.lsmul (R x) y + B.rsmul x (R y) + w • mulV x y)

lemma isWeightedOOperator_def (B : AssocBimodule K A V) (mulV : V →ₗ[K] V →ₗ[K] V)
    (w : K) (R : V →ₗ[K] A) :
    IsWeightedOOperator B mulV w R =
      ∀ x y : V, R x * R y = R (B.lsmul (R x) y + B.rsmul x (R y) + w • mulV x y) := rfl
@[simp, grind =] lemma isWeightedOOperator_iff (B : AssocBimodule K A V)
    (mulV : V →ₗ[K] V →ₗ[K] V) (w : K) (R : V →ₗ[K] A) :
    IsWeightedOOperator B mulV w R ↔
      ∀ x y : V, R x * R y = R (B.lsmul (R x) y + B.rsmul x (R y) + w • mulV x y) := Iff.rfl

/-- Example 3.2(c): with $R = S$ and $\omega = w \cdot \mathrm{mul}_V$, a curved
$\mathcal{O}$-operator system is a weighted $\mathcal{O}$-operator of weight $w$. -/
theorem isCurvedOOperator_same_smul_iff (B : AssocBimodule K A V)
    (mulV : V →ₗ[K] V →ₗ[K] V) (w : K) (R : V →ₗ[K] A) :
    IsCurvedOOperator B R R (w • mulV) ↔ IsWeightedOOperator B mulV w R := by
  simp only [isCurvedOOperator_iff, isWeightedOOperator_iff, LinearMap.smul_apply, and_self]

/-- At weight $w = 0$, a weighted $\mathcal{O}$-operator reduces to a relative Rota–Baxter
($\mathcal{O}$-) operator. -/
theorem isWeightedOOperator_zero_iff (B : AssocBimodule K A V)
    (mulV : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] A) :
    IsWeightedOOperator B mulV (0 : K) R ↔ IsRelRotaBaxterOperator B R := by
  simp only [isWeightedOOperator_iff, isRelRotaBaxterOperator_iff, zero_smul, add_zero]

end SemiringSpecializations

section BimoduleMapCriterion

variable {K A V : Type*} [CommSemiring K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [AddCommMonoid V] [Module K V]

/-- Proposition 3.5, Equation (11): if $R, S : M \to A$ are $A$-bimodule maps from
$(M, \triangleright, \triangleleft)$ to the adjoint bimodule $(A, \cdot_\ell, \cdot_r)$, then
$(A, M, R, S)$ is an $\mathcal{O}$-operator system if and only if $R(x) S(y) = 0$ for all
$x, y \in M$. -/
theorem isOOperatorPair_iff_mul_eq_zero_of_isBimoduleHom {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} (hR : IsBimoduleHom B (AssocBimodule.adjoint K A) R)
    (hS : IsBimoduleHom B (AssocBimodule.adjoint K A) S) :
    IsOOperatorPair B R S ↔ ∀ x y : V, R x * S y = 0 := by
  have h1 : ∀ x y : V,
      R x * R y = R (B.lsmul (R x) y + B.rsmul x (S y)) ↔ R x * S y = 0 := fun x y ↦ by
    rw [map_add, hR.map_lsmul, hR.map_rsmul, AssocBimodule.adjoint_lsmul_apply,
      AssocBimodule.adjoint_rsmul_apply]
    exact ⟨fun h ↦ add_left_cancel (h.symm.trans (add_zero _).symm),
      fun h ↦ by rw [h, add_zero]⟩
  have h2 : ∀ x y : V,
      S x * S y = S (B.lsmul (R x) y + B.rsmul x (S y)) ↔ R x * S y = 0 := fun x y ↦ by
    rw [map_add, hS.map_lsmul, hS.map_rsmul, AssocBimodule.adjoint_lsmul_apply,
      AssocBimodule.adjoint_rsmul_apply]
    exact ⟨fun h ↦ add_right_cancel (h.symm.trans (zero_add _).symm),
      fun h ↦ by rw [h, zero_add]⟩
  simp only [isOOperatorPair_iff, h1, h2, and_self]

end BimoduleMapCriterion

section RingSpecializations

variable {K A : Type*} [CommRing K] [NonUnitalRing A] [Module K A]

/-- Example 3.2(e): a Reynolds operator on an associative algebra $A$ is a $K$-linear endomorphism
$R : A \to_K A$ satisfying $R(x) R(y) = R(R(x) y + x R(y) - R(x) R(y))$ for all $x, y \in A$. -/
def IsReynoldsOperator (R : A →ₗ[K] A) : Prop :=
  ∀ x y : A, R x * R y = R (R x * y + x * R y - R x * R y)

lemma isReynoldsOperator_def (R : A →ₗ[K] A) :
    IsReynoldsOperator R = ∀ x y : A, R x * R y = R (R x * y + x * R y - R x * R y) := rfl
@[simp, grind =] lemma isReynoldsOperator_iff (R : A →ₗ[K] A) :
    IsReynoldsOperator R ↔ ∀ x y : A, R x * R y = R (R x * y + x * R y - R x * R y) := Iff.rfl

/-- Bilinear curvature $\omega(x, y) = -(R(x) R(y))$ realizing Reynolds operators as curved
$\mathcal{O}$-operator systems on the adjoint bimodule. -/
def reynoldsCurv [IsScalarTower K A A] [SMulCommClass K A A] (R : A →ₗ[K] A) :
    A →ₗ[K] A →ₗ[K] A := -((LinearMap.mul K A).comp R).compl₂ R

lemma reynoldsCurv_def [IsScalarTower K A A] [SMulCommClass K A A] (R : A →ₗ[K] A) :
    reynoldsCurv R = -((LinearMap.mul K A).comp R).compl₂ R := rfl
@[simp, grind =] lemma reynoldsCurv_apply [IsScalarTower K A A] [SMulCommClass K A A]
    (R : A →ₗ[K] A) (x y : A) : reynoldsCurv R x y = -(R x * R y) := rfl

/-- Example 3.2(e): on the adjoint $A$-bimodule with $R = S$ and $\omega(x, y) = -(R(x) R(y))$, a
curved $\mathcal{O}$-operator system is a Reynolds operator. -/
theorem isCurvedOOperator_reynoldsCurv_iff [IsScalarTower K A A] [SMulCommClass K A A]
    (R : A →ₗ[K] A) :
    IsCurvedOOperator (AssocBimodule.adjoint K A) R R (reynoldsCurv R) ↔
      IsReynoldsOperator R := by
  simp only [isCurvedOOperator_iff, isReynoldsOperator_iff,
    AssocBimodule.adjoint_lsmul_apply, AssocBimodule.adjoint_rsmul_apply,
    reynoldsCurv_apply, ← sub_eq_add_neg, and_self]

/-- Comparison with the projected-curvature reading $\omega_1(x, y) = -(R(x) R(y))$: the projected
equation $R(x) R(y) = R(R(x) y + x R(y)) + \omega_1(x, y)$ holds if and only if
$2 \cdot (R(x) R(y)) = R(R(x) y + x R(y))$. -/
theorem projected_reynolds_eq_iff (R : A →ₗ[K] A) (x y : A) :
    R x * R y = R (R x * y + x * R y) + (-(R x * R y)) ↔
      (2 : ℕ) • (R x * R y) = R (R x * y + x * R y) := by
  rw [← sub_eq_add_neg, eq_sub_iff_add_eq, two_nsmul, eq_comm]

/-- Bilinear curvature $\omega(x, y) = -R(x y)$ realizing associative Nijenhuis operators as
curved $\mathcal{O}$-operator systems on the adjoint bimodule. -/
def nijenhuisCurv [IsScalarTower K A A] [SMulCommClass K A A] (R : A →ₗ[K] A) :
    A →ₗ[K] A →ₗ[K] A := -((LinearMap.mul K A).compr₂ R)

lemma nijenhuisCurv_def [IsScalarTower K A A] [SMulCommClass K A A] (R : A →ₗ[K] A) :
    nijenhuisCurv R = -((LinearMap.mul K A).compr₂ R) := rfl
@[simp, grind =] lemma nijenhuisCurv_apply [IsScalarTower K A A] [SMulCommClass K A A]
    (R : A →ₗ[K] A) (x y : A) : nijenhuisCurv R x y = -R (x * y) := rfl

/-- Example 3.2(g): on the adjoint $A$-bimodule with $R = S$ and $\omega(x, y) = -R(x y)$, a curved
$\mathcal{O}$-operator system is an associative Nijenhuis operator `IsNijenhuisOp`. -/
theorem isCurvedOOperator_nijenhuisCurv_iff [IsScalarTower K A A] [SMulCommClass K A A]
    (R : A →ₗ[K] A) :
    IsCurvedOOperator (AssocBimodule.adjoint K A) R R (nijenhuisCurv R) ↔
      IsNijenhuisOp R := by
  simp only [isCurvedOOperator_iff, isNijenhuisOp_iff,
    AssocBimodule.adjoint_lsmul_apply, AssocBimodule.adjoint_rsmul_apply,
    nijenhuisCurv_apply, ← sub_eq_add_neg, and_self]

end RingSpecializations

section UnitalRingSpecializations

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- Example 3.2(f): Leroux's TD-operator on a unital associative $K$-algebra $A$ is a $K$-linear
endomorphism $R : A \to_K A$ satisfying $R(a) R(b) = R(R(a) b + a R(b) - a R(1) b)$. -/
def IsTDOperator (R : A →ₗ[K] A) : Prop :=
  ∀ a b : A, R a * R b = R (R a * b + a * R b - a * R 1 * b)

lemma isTDOperator_def (R : A →ₗ[K] A) :
    IsTDOperator R = ∀ a b : A, R a * R b = R (R a * b + a * R b - a * R 1 * b) := rfl
@[simp, grind =] lemma isTDOperator_iff (R : A →ₗ[K] A) :
    IsTDOperator R ↔ ∀ a b : A, R a * R b = R (R a * b + a * R b - a * R 1 * b) := Iff.rfl

/-- Bilinear curvature $\omega(a, b) = -(a R(1) b)$ realizing Leroux's TD-operators as curved
$\mathcal{O}$-operator systems on the adjoint bimodule. -/
def tdCurv (R : A →ₗ[K] A) : A →ₗ[K] A →ₗ[K] A :=
  -((LinearMap.mul K A).comp (LinearMap.mulRight K (R 1)))

lemma tdCurv_def (R : A →ₗ[K] A) :
    tdCurv R = -((LinearMap.mul K A).comp (LinearMap.mulRight K (R 1))) := rfl
@[simp, grind =] lemma tdCurv_apply (R : A →ₗ[K] A) (a b : A) :
    tdCurv R a b = -(a * R 1 * b) := rfl

/-- Example 3.2(f): on the adjoint $A$-bimodule of a unital algebra $A$, with $R = S$ and
$\omega(a, b) = -(a R(1) b)$, a curved $\mathcal{O}$-operator system is a TD-operator. -/
theorem isCurvedOOperator_tdCurv_iff (R : A →ₗ[K] A) :
    IsCurvedOOperator (AssocBimodule.adjoint K A) R R (tdCurv R) ↔ IsTDOperator R := by
  simp only [isCurvedOOperator_iff, isTDOperator_iff,
    AssocBimodule.adjoint_lsmul_apply, AssocBimodule.adjoint_rsmul_apply,
    tdCurv_apply, ← sub_eq_add_neg, and_self]

end UnitalRingSpecializations

end Specializations

section WitnessesAndCounterexamples

/-- Nontrivial witness for Example 3.3: on $K \times K$ with the coordinate-swap automorphism
$\sigma(x, y) = (y, x)$ and $R(x, y) = (x, 0)$, $(K \times K, K \times K, R)$ is a
$\sigma$-twisted $\mathcal{O}$-operator algebra with $\sigma \ne \mathrm{id}$ and
$R^\sigma \ne R$, yielding an $\mathcal{O}$-operator system $(R, R^\sigma)$. -/
theorem sigmaTwisted_prodSwap_witness (K : Type*) [CommRing K] [Nontrivial K] :
    let σ : (K × K) →ₙₐ[K] (K × K) :=
      { toFun := fun p ↦ (p.2, p.1)
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let R : (K × K) →ₗ[K] (K × K) :=
      { toFun := fun p ↦ (p.1, 0)
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
    IsSigmaTwistedOOperator (AssocBimodule.adjoint K (K × K)) σ R ∧
      IsOOperatorPair (AssocBimodule.adjoint K (K × K)) R ((σ : (K × K) →ₗ[K] (K × K)) ∘ₗ R) ∧
      σ ≠ NonUnitalAlgHom.id K (K × K) ∧ ((σ : (K × K) →ₗ[K] (K × K)) ∘ₗ R) ≠ R := by
  intro σ R
  have htw : IsSigmaTwistedOOperator (AssocBimodule.adjoint K (K × K)) σ R :=
    fun x y ↦ by ext <;> simp [σ, R]
  refine ⟨htw, htw.isOOperatorPair, ?_, ?_⟩
  · intro h
    have h1 := congrArg Prod.fst (DFunLike.congr_fun h (1, 0))
    simp [σ] at h1
  · intro h
    have h1 := congrArg Prod.fst (DFunLike.congr_fun h (1, 0))
    simp [σ, R] at h1

/-- Nontrivial witness for Proposition 3.5: on $K \times K$, the orthogonal coordinate projections
$R(x, y) = (x, 0)$ and $S(x, y) = (0, y)$ are nonzero bimodule maps with $R(x) S(y) = 0$, hence form
an $\mathcal{O}$-operator system with $R \ne 0$, $S \ne 0$, and $R \ne S$. -/
theorem bimoduleHom_prod_witness (K : Type*) [CommRing K] [Nontrivial K] :
    let R : (K × K) →ₗ[K] (K × K) :=
      { toFun := fun p ↦ (p.1, 0)
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
    let S : (K × K) →ₗ[K] (K × K) :=
      { toFun := fun p ↦ (0, p.2)
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
    IsBimoduleHom (AssocBimodule.adjoint K (K × K)) (AssocBimodule.adjoint K (K × K)) R ∧
      IsBimoduleHom (AssocBimodule.adjoint K (K × K)) (AssocBimodule.adjoint K (K × K)) S ∧
      IsOOperatorPair (AssocBimodule.adjoint K (K × K)) R S ∧ R ≠ 0 ∧ S ≠ 0 ∧ R ≠ S := by
  intro R S
  have hR : IsBimoduleHom (AssocBimodule.adjoint K (K × K)) (AssocBimodule.adjoint K (K × K)) R :=
    ⟨fun _ _ ↦ by ext <;> simp [R], fun _ _ ↦ by ext <;> simp [R]⟩
  have hS : IsBimoduleHom (AssocBimodule.adjoint K (K × K)) (AssocBimodule.adjoint K (K × K)) S :=
    ⟨fun _ _ ↦ by ext <;> simp [S], fun _ _ ↦ by ext <;> simp [S]⟩
  refine ⟨hR, hS, (isOOperatorPair_iff_mul_eq_zero_of_isBimoduleHom hR hS).mpr
    (fun _ _ ↦ by ext <;> simp [R, S]), ?_, ?_, ?_⟩
  · intro h; simpa [R] using congrArg Prod.fst (DFunLike.congr_fun h (1, 0))
  · intro h; simpa [S] using congrArg Prod.snd (DFunLike.congr_fun h (0, 1))
  · intro h; simpa [R, S] using congrArg Prod.fst (DFunLike.congr_fun h (1, 0))

/-- Counterexample for the projected-curvature Reynolds formula over any field $K$: on $M_2(K)$,
the $K$-linear operator $R(X) = X_{0,1} E_{1,1}$ is a Reynolds operator satisfying
$R(X) R(Y) = R(R(X) Y + X R(Y) - R(X) R(Y))$, yet violates
$R(X) R(Y) = R(R(X) Y + X R(Y)) - R(X) R(Y)$ at $(E_{0,1}, E_{0,1})$. -/
theorem reynolds_projected_counterexample (K : Type*) [Field K] :
    ∃ (R : Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K), IsReynoldsOperator R ∧
      ∃ X Y : Matrix (Fin 2) (Fin 2) K, R X * R Y ≠ R (R X * Y + X * R Y) + (-(R X * R Y)) := by
  let e11 : K → Matrix (Fin 2) (Fin 2) K := fun a ↦
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then a else 0
  let e01 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let R : Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
    { toFun := fun X ↦ e11 (X 0 1)
      map_add' := fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [e11]
      map_smul' := fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [e11] }
  refine ⟨R, fun X Y ↦ ?_, e01, e01, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [R, e11, Matrix.mul_apply]
  · intro h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 1) h
    simp [R, e11, e01, Matrix.mul_apply] at h11

/-- Separation witness for the unprojected weight term in Definition 2.1, Equation (1): over any
field $K$, the zero linear operator $R = 0 : K \to_K K$ is a Rota–Baxter operator of weight $1$
(and equivalently a curved $\mathcal{O}$-operator system on the adjoint bimodule with curvature
$\omega(a, b) = 1 \cdot (a b)$), yet at $(1, 1)$ violates the unprojected equation
$R(a) R(b) = R(a R(b)) + R(R(a) b) + 1 \cdot (a b)$. -/
theorem rotaBaxter_unprojected_weight_counterexample (K : Type*) [Field K] :
    IsRotaBaxterOperator (1 : K) (0 : K →ₗ[K] K) ∧
      IsCurvedOOperator (AssocBimodule.adjoint K K) (0 : K →ₗ[K] K) (0 : K →ₗ[K] K)
        ((1 : K) • LinearMap.mul K K) ∧
      ∃ a b : K, (0 : K →ₗ[K] K) a * (0 : K →ₗ[K] K) b ≠
        (0 : K →ₗ[K] K) (a * (0 : K →ₗ[K] K) b) + (0 : K →ₗ[K] K) ((0 : K →ₗ[K] K) a * b) +
          (1 : K) • (a * b) := by
  refine ⟨isRotaBaxterOperator_zero (1 : K), ?_, 1, 1, ?_⟩
  · exact (isCurvedOOperator_adjoint_smul_mul_iff (1 : K) (0 : K →ₗ[K] K)).mpr
      (isRotaBaxterOperator_zero (1 : K))
  · simp

end WitnessesAndCounterexamples

end Papers.arxiv_1710_05232
