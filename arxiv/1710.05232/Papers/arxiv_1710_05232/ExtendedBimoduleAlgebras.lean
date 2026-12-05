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

public import Papers.arxiv_1710_05232.CurvedOOperator
public import Papers.arxiv_1710_05232.TwoDimExamples
public import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring

/-!
# Extended Bimodule Algebras, Associative Deformed Products, and Balanced Maps

Formalization of Section 3.2 of Tianshui Ma, Abdenacer Makhlouf, and Sergei Silvestrov, *Curved
$\mathcal{O}$-operator systems* (`arXiv:1710.05232v2`, *Comm. Algebra* 52(12) (2024), 5186–5202):
associative $A$-bimodule algebras and extended $A$-bimodule algebras, associativity criteria for
the deformed product $x \star y = R(x) \triangleright y + x \triangleleft S(y) + x \circ y$ and
its single-operator and uncurved specializations, symmetrizers and antisymmetrizers, balanced
linear maps of arbitrary mass $k$, and nontrivial joint realizations.

## Main declarations

- `IsBimoduleAlgebra`, `IsExtBimoduleAlgebra`: associative $A$-bimodule algebras and extended
  $A$-bimodule algebras $(V, \circ, \triangleright, \triangleleft, R, S)$ together with
  single-operator and difference-annihilation characterizations (Definition 3.6, Remark 3.7).
- `extStarMul`, `singleStarMul`, `IsExtBimoduleAlgebra.isAssociative_extStarMul_iff`,
  `extStarMulNonUnitalRing`, `isAssociative_extStarMul_of_isCurvedOOperator`,
  `IsBimoduleAlgebra.isAssociative_singleStarMul_iff`,
  `IsBimoduleAlgebra.isAssociative_singleStarMul_smul_iff`: deformed associative products and
  criteria (Theorem 3.8, Corollary 3.9, Remark 3.10, Proposition 3.11, Remark 3.12).
- `symmetrizerOp`, `antisymmetrizerOp`, `ringChar_ne_two_iff`,
  `symmetrizerOp_add_antisymmetrizerOp`, `symmetrizerOp_sub_antisymmetrizerOp`,
  `IsBalancedOpOfMass`, `IsBalancedOp`, `extStarMul_eq_singleStarMul_symmetrizer_of_isBalancedOp`,
  `isAssociative_extStarMul_iff_of_isBalancedOp`: symmetrizers, antisymmetrizers, balanced linear
  maps of mass $k$, and the symmetrizer reduction (Definitions 3.13–3.14, Corollary 3.15).
- `uncurvedDiamondMul`, `uncurvedOdotMul`,
  `IsCurvedOOperator.isAssociative_uncurvedDiamondMul_iff`,
  `IsOOperatorPair.isAssociative_uncurvedDiamondMul`,
  `IsWeightedOOperator.isAssociative_uncurvedOdotMul_iff`: uncurved product associativity criteria
  (Proposition 3.16, Corollary 3.17, Remark 3.18).
- `isExtBimoduleAlgebra_ex23_1`, `realizeMulV`, `realizeR`, `realizeS`,
  `realize_joint_bimoduleAlgebra`, `skewMulV`, `skewBimodule`, `realize_balanced_symmetrizer`:
  nontrivial joint non-vacuity and balanced-antisymmetrizer witnesses.

## Source correspondence

- `CurvedOoperatorSystemsSubmCARev3.tex` (Section 3.2):
  - Definition 3.6, Equation (12): `IsExtBimoduleAlgebra`, `IsBimoduleAlgebra`.
  - Remark 3.7(a)–(c), Equation (13): `isExtBimoduleAlgebra_zero`,
    `IsBimoduleAlgebra.isExtBimoduleAlgebra_self`, `isExtBimoduleAlgebra_self_iff_of_surjective`,
    `IsBimoduleAlgebra.mul_sub_lsmul_eq_zero_iff`,
    `IsBimoduleAlgebra.isExtBimoduleAlgebra_iff_sub_lsmul`,
    `IsBimoduleAlgebra.isExtBimoduleAlgebra_iff_rsmul_sub`.
  - Theorem 3.8, Equations (14)–(15): `extStarMul`,
    `IsExtBimoduleAlgebra.isAssociative_extStarMul_iff`.
  - Corollary 3.9 & Remark 3.10: `isAssociative_extStarMul_of_isCurvedOOperator`,
    `IsOOperatorPair.isAssociative_uncurvedDiamondMul`.
  - Proposition 3.11 & Remark 3.12, Equations (16)–(17): `singleStarMul`,
    `IsBimoduleAlgebra.isAssociative_singleStarMul_iff`,
    `IsBimoduleAlgebra.isAssociative_singleStarMul_smul_iff`.
  - Definition 3.13, Equation (18): `symmetrizerOp`, `antisymmetrizerOp`, `ringChar_ne_two_iff`,
    `symmetrizerOp_add_antisymmetrizerOp`, `symmetrizerOp_sub_antisymmetrizerOp`.
  - Definition 3.14, Equation (19): `IsBalancedOpOfMass`, `IsBalancedOp`,
    `isBalancedOpOfMass_one_iff`.
  - Corollary 3.15: `extStarMul_eq_singleStarMul_symmetrizer_of_isBalancedOp`,
    `isAssociative_extStarMul_iff_of_isBalancedOp`.
  - Proposition 3.16, Equations (20)–(21): `uncurvedDiamondMul`,
    `IsCurvedOOperator.isAssociative_uncurvedDiamondMul_iff`.
  - Corollary 3.17 & Remark 3.18, Equations (22)–(23): `uncurvedOdotMul`,
    `IsWeightedOOperator.isAssociative_uncurvedOdotMul_iff`.
-/

@[expose] public section

namespace Papers.arxiv_1710_05232

/-! ### 1. Bimodule Algebras and Extended Bimodule Algebras -/

section BimoduleAlgebras

section Semiring

variable {K A V : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [AddCommMonoid V] [Module K V]

/-- Predicate asserting that $(V, \circ, \triangleright, \triangleleft)$ is an associative
$A$-bimodule algebra: `mulV` is an associative $K$-bilinear multiplication on $V$ compatible with
the associative $A$-bimodule `B` via $a \triangleright (y \circ z) = (a \triangleright y) \circ z$,
$(x \circ y) \triangleleft a = x \circ (y \triangleleft a)$, and
$x \circ (a \triangleright z) = (x \triangleleft a) \circ z$. -/
def IsBimoduleAlgebra (B : AssocBimodule K A V) (mulV : V →ₗ[K] V →ₗ[K] V) : Prop :=
  (∀ x y z : V, mulV (mulV x y) z = mulV x (mulV y z)) ∧
    (∀ (a : A) (y z : V), B.lsmul a (mulV y z) = mulV (B.lsmul a y) z) ∧
    (∀ (x y : V) (a : A), B.rsmul (mulV x y) a = mulV x (B.rsmul y a)) ∧
    (∀ (x : V) (a : A) (z : V), mulV x (B.lsmul a z) = mulV (B.rsmul x a) z)

lemma isBimoduleAlgebra_def (B : AssocBimodule K A V) (mulV : V →ₗ[K] V →ₗ[K] V) :
    IsBimoduleAlgebra B mulV =
      ((∀ x y z : V, mulV (mulV x y) z = mulV x (mulV y z)) ∧
        (∀ (a : A) (y z : V), B.lsmul a (mulV y z) = mulV (B.lsmul a y) z) ∧
        (∀ (x y : V) (a : A), B.rsmul (mulV x y) a = mulV x (B.rsmul y a)) ∧
        (∀ (x : V) (a : A) (z : V), mulV x (B.lsmul a z) = mulV (B.rsmul x a) z)) := rfl

@[simp, grind =]
lemma isBimoduleAlgebra_iff (B : AssocBimodule K A V) (mulV : V →ₗ[K] V →ₗ[K] V) :
    IsBimoduleAlgebra B mulV ↔
      (∀ x y z : V, mulV (mulV x y) z = mulV x (mulV y z)) ∧
        (∀ (a : A) (y z : V), B.lsmul a (mulV y z) = mulV (B.lsmul a y) z) ∧
        (∀ (x y : V) (a : A), B.rsmul (mulV x y) a = mulV x (B.rsmul y a)) ∧
        (∀ (x : V) (a : A) (z : V), mulV x (B.lsmul a z) = mulV (B.rsmul x a) z) := Iff.rfl

namespace IsBimoduleAlgebra
lemma mul_assoc {B : AssocBimodule K A V} {mulV : V →ₗ[K] V →ₗ[K] V}
    (h : IsBimoduleAlgebra B mulV) (x y z : V) : mulV (mulV x y) z = mulV x (mulV y z) := h.1 x y z
lemma lsmul_mul {B : AssocBimodule K A V} {mulV : V →ₗ[K] V →ₗ[K] V}
    (h : IsBimoduleAlgebra B mulV) (a : A) (y z : V) :
    B.lsmul a (mulV y z) = mulV (B.lsmul a y) z := h.2.1 a y z
lemma rsmul_mul {B : AssocBimodule K A V} {mulV : V →ₗ[K] V →ₗ[K] V}
    (h : IsBimoduleAlgebra B mulV) (x y : V) (a : A) :
    B.rsmul (mulV x y) a = mulV x (B.rsmul y a) := h.2.2.1 x y a
lemma mul_lsmul {B : AssocBimodule K A V} {mulV : V →ₗ[K] V →ₗ[K] V}
    (h : IsBimoduleAlgebra B mulV) (x : V) (a : A) (z : V) :
    mulV x (B.lsmul a z) = mulV (B.rsmul x a) z := h.2.2.2 x a z

/-- Scaling the multiplication of an $A$-bimodule algebra by $w \in K$ preserves
`IsBimoduleAlgebra`. -/
theorem smul {B : AssocBimodule K A V} {mulV : V →ₗ[K] V →ₗ[K] V}
    (h : IsBimoduleAlgebra B mulV) (w : K) : IsBimoduleAlgebra B (w • mulV) := by
  refine ⟨fun x y z ↦ ?_, fun a y z ↦ ?_, fun x y a ↦ ?_, fun x a z ↦ ?_⟩
  · simp only [LinearMap.smul_apply, map_smul, h.mul_assoc]
  · simp only [LinearMap.smul_apply, map_smul, h.lsmul_mul]
  · simp only [LinearMap.smul_apply, map_smul, h.rsmul_mul]
  · simp only [LinearMap.smul_apply, h.mul_lsmul]
end IsBimoduleAlgebra

/-- The zero multiplication on any associative $A$-bimodule forms an $A$-bimodule algebra. -/
lemma isBimoduleAlgebra_zero (B : AssocBimodule K A V) :
    IsBimoduleAlgebra B (0 : V →ₗ[K] V →ₗ[K] V) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩

/-- Characterization of `IsBimoduleAlgebra` when `V` is already a `NonUnitalSemiring` with
multiplication `LinearMap.mul K V`. -/
@[grind =] theorem isBimoduleAlgebra_mul_iff {V' : Type*} [NonUnitalSemiring V'] [Module K V']
    [IsScalarTower K V' V'] [SMulCommClass K V' V'] (B : AssocBimodule K A V') :
    IsBimoduleAlgebra B (LinearMap.mul K V') ↔
      (∀ (a : A) (y z : V'), B.lsmul a (y * z) = B.lsmul a y * z) ∧
        (∀ (x y : V') (a : A), B.rsmul (x * y) a = x * B.rsmul y a) ∧
        (∀ (x : V') (a : A) (z : V'), x * B.lsmul a z = B.rsmul x a * z) := by
  simp only [isBimoduleAlgebra_iff, LinearMap.mul_apply', _root_.mul_assoc,
    forall_const, true_and]

/-- Definition 3.6, Equation (12): predicate asserting that
$(V, \circ, \triangleright, \triangleleft, R, S)$ is an extended $A$-bimodule algebra:
`mulV` is associative and satisfies
$R(x) \triangleright (y \circ z) = (R(x) \triangleright y) \circ z$,
$(x \circ y) \triangleleft S(z) = x \circ (y \triangleleft S(z))$, and
$x \circ (R(y) \triangleright z) = (x \triangleleft S(y)) \circ z$. -/
def IsExtBimoduleAlgebra (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) : Prop :=
  (∀ x y z : V, mulV (mulV x y) z = mulV x (mulV y z)) ∧
    (∀ x y z : V, B.lsmul (R x) (mulV y z) = mulV (B.lsmul (R x) y) z) ∧
    (∀ x y z : V, B.rsmul (mulV x y) (S z) = mulV x (B.rsmul y (S z))) ∧
    (∀ x y z : V, mulV x (B.lsmul (R y) z) = mulV (B.rsmul x (S y)) z)

lemma isExtBimoduleAlgebra_def (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) :
    IsExtBimoduleAlgebra B R S mulV =
      ((∀ x y z : V, mulV (mulV x y) z = mulV x (mulV y z)) ∧
        (∀ x y z : V, B.lsmul (R x) (mulV y z) = mulV (B.lsmul (R x) y) z) ∧
        (∀ x y z : V, B.rsmul (mulV x y) (S z) = mulV x (B.rsmul y (S z))) ∧
        (∀ x y z : V, mulV x (B.lsmul (R y) z) = mulV (B.rsmul x (S y)) z)) := rfl

@[simp, grind =] lemma isExtBimoduleAlgebra_iff (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) :
    IsExtBimoduleAlgebra B R S mulV ↔
      (∀ x y z : V, mulV (mulV x y) z = mulV x (mulV y z)) ∧
        (∀ x y z : V, B.lsmul (R x) (mulV y z) = mulV (B.lsmul (R x) y) z) ∧
        (∀ x y z : V, B.rsmul (mulV x y) (S z) = mulV x (B.rsmul y (S z))) ∧
        (∀ x y z : V, mulV x (B.lsmul (R y) z) = mulV (B.rsmul x (S y)) z) := Iff.rfl

namespace IsExtBimoduleAlgebra
lemma mul_assoc {B : AssocBimodule K A V} {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (h : IsExtBimoduleAlgebra B R S mulV) (x y z : V) : mulV (mulV x y) z = mulV x (mulV y z) :=
  h.1 x y z
lemma lsmul_mul {B : AssocBimodule K A V} {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (h : IsExtBimoduleAlgebra B R S mulV) (x y z : V) :
    B.lsmul (R x) (mulV y z) = mulV (B.lsmul (R x) y) z := h.2.1 x y z
lemma rsmul_mul {B : AssocBimodule K A V} {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (h : IsExtBimoduleAlgebra B R S mulV) (x y z : V) :
    B.rsmul (mulV x y) (S z) = mulV x (B.rsmul y (S z)) := h.2.2.1 x y z
lemma mul_lsmul {B : AssocBimodule K A V} {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (h : IsExtBimoduleAlgebra B R S mulV) (x y z : V) :
    mulV x (B.lsmul (R y) z) = mulV (B.rsmul x (S y)) z := h.2.2.2 x y z

/-- Scaling the multiplication of an extended $A$-bimodule algebra by $w \in K$ preserves
`IsExtBimoduleAlgebra`. -/
theorem smul {B : AssocBimodule K A V} {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (h : IsExtBimoduleAlgebra B R S mulV) (w : K) :
    IsExtBimoduleAlgebra B R S (w • mulV) := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.smul_apply, map_smul, h.mul_assoc]
  · simp only [LinearMap.smul_apply, map_smul, h.lsmul_mul]
  · simp only [LinearMap.smul_apply, map_smul, h.rsmul_mul]
  · simp only [LinearMap.smul_apply, h.mul_lsmul]
end IsExtBimoduleAlgebra

/-- Remark 3.7(a): the zero multiplication on $V$ is an extended $A$-bimodule algebra for any
$(R, S)$. -/
lemma isExtBimoduleAlgebra_zero (B : AssocBimodule K A V) (R S : V →ₗ[K] A) :
    IsExtBimoduleAlgebra B R S (0 : V →ₗ[K] V →ₗ[K] V) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩

/-- Characterization of `IsExtBimoduleAlgebra` when `V` is already a `NonUnitalSemiring` with
multiplication `LinearMap.mul K V`. -/
@[grind =]
theorem isExtBimoduleAlgebra_mul_iff {V' : Type*} [NonUnitalSemiring V'] [Module K V']
    [IsScalarTower K V' V'] [SMulCommClass K V' V'] (B : AssocBimodule K A V')
    (R S : V' →ₗ[K] A) :
    IsExtBimoduleAlgebra B R S (LinearMap.mul K V') ↔
      (∀ x y z : V', B.lsmul (R x) (y * z) = B.lsmul (R x) y * z) ∧
        (∀ x y z : V', B.rsmul (x * y) (S z) = x * B.rsmul y (S z)) ∧
        (∀ x y z : V', x * B.lsmul (R y) z = B.rsmul x (S y) * z) := by
  simp only [isExtBimoduleAlgebra_iff, LinearMap.mul_apply', _root_.mul_assoc,
    forall_const, true_and]

/-- Every $A$-bimodule algebra is an extended $A$-bimodule algebra with respect to any equal pair
$(R, R)$. -/
theorem IsBimoduleAlgebra.isExtBimoduleAlgebra_self {B : AssocBimodule K A V}
    {mulV : V →ₗ[K] V →ₗ[K] V} (h : IsBimoduleAlgebra B mulV) (R : V →ₗ[K] A) :
    IsExtBimoduleAlgebra B R R mulV :=
  ⟨h.mul_assoc, fun x y z ↦ h.lsmul_mul (R x) y z, fun x y z ↦ h.rsmul_mul x y (R z),
    fun x y z ↦ h.mul_lsmul x (R y) z⟩

/-- Scaling the multiplication of an $A$-bimodule algebra by $w \in K$ yields an extended
$A$-bimodule algebra for $(R, R)$. -/
theorem IsBimoduleAlgebra.isExtBimoduleAlgebra_smul_self {B : AssocBimodule K A V}
    {mulV : V →ₗ[K] V →ₗ[K] V} (h : IsBimoduleAlgebra B mulV) (R : V →ₗ[K] A) (w : K) :
    IsExtBimoduleAlgebra B R R (w • mulV) :=
  (h.smul w).isExtBimoduleAlgebra_self R

/-- When $R : V \to_K A$ is surjective, $(V, \circ, \triangleright, \triangleleft)$ is an extended
$A$-bimodule algebra with respect to $(R, R)$ if and only if it is an $A$-bimodule algebra. -/
theorem isExtBimoduleAlgebra_self_iff_of_surjective {B : AssocBimodule K A V}
    {R : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V} (hR : Function.Surjective R) :
    IsExtBimoduleAlgebra B R R mulV ↔ IsBimoduleAlgebra B mulV := by
  refine ⟨fun h ↦ ⟨h.mul_assoc, fun a y z ↦ ?_, fun x y a ↦ ?_, fun x a z ↦ ?_⟩,
    fun h ↦ h.isExtBimoduleAlgebra_self R⟩
  · obtain ⟨x, rfl⟩ := hR a; exact h.lsmul_mul x y z
  · obtain ⟨z, rfl⟩ := hR a; exact h.rsmul_mul x y z
  · obtain ⟨y, rfl⟩ := hR a; exact h.mul_lsmul x y z

end Semiring

section Ring

variable {K A V : Type*} [CommRing K] [NonUnitalRing A] [Module K A]
  [AddCommGroup V] [Module K V]

/-- Remark 3.7(b), Equation (13): for an $A$-bimodule algebra, the two difference-annihilation
conditions $x \circ ((R - S)(y) \triangleright z) = 0$ and
$(x \triangleleft (R - S)(y)) \circ z = 0$ are equivalent. -/
theorem IsBimoduleAlgebra.mul_sub_lsmul_eq_zero_iff {B : AssocBimodule K A V}
    {mulV : V →ₗ[K] V →ₗ[K] V} (hBA : IsBimoduleAlgebra B mulV) (R S : V →ₗ[K] A) :
    (∀ x y z : V, mulV x (B.lsmul ((R - S) y) z) = 0) ↔
      (∀ x y z : V, mulV (B.rsmul x ((R - S) y)) z = 0) := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [← hBA.mul_lsmul x ((R - S) y) z]; exact h x y z
  · rw [hBA.mul_lsmul x ((R - S) y) z]; exact h x y z

/-- Remark 3.7(b), Equation (13): an $A$-bimodule algebra
$(V, \circ, \triangleright, \triangleleft)$ is an extended $A$-bimodule algebra with respect to
$(R, S)$ if and only if $x \circ ((R - S)(y) \triangleright z) = 0$ for all $x, y, z \in V$. -/
theorem IsBimoduleAlgebra.isExtBimoduleAlgebra_iff_sub_lsmul {B : AssocBimodule K A V}
    {mulV : V →ₗ[K] V →ₗ[K] V} (hBA : IsBimoduleAlgebra B mulV) (R S : V →ₗ[K] A) :
    IsExtBimoduleAlgebra B R S mulV ↔
      ∀ x y z : V, mulV x (B.lsmul ((R - S) y) z) = 0 := by
  refine ⟨fun hExt x y z ↦ ?_, fun h ↦ ?_⟩
  · simp only [LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
    rw [sub_eq_zero, hExt.mul_lsmul x y z, hBA.mul_lsmul x (S y) z]
  · refine ⟨hBA.mul_assoc, fun x y z ↦ hBA.lsmul_mul (R x) y z,
      fun x y z ↦ hBA.rsmul_mul x y (S z), fun x y z ↦ ?_⟩
    have hz := h x y z
    simp only [LinearMap.sub_apply, map_sub, LinearMap.sub_apply, sub_eq_zero] at hz
    rw [hz, hBA.mul_lsmul x (S y) z]

/-- Remark 3.7(b), Equation (13): an $A$-bimodule algebra
$(V, \circ, \triangleright, \triangleleft)$ is an extended $A$-bimodule algebra with respect to
$(R, S)$ if and only if $(x \triangleleft (R - S)(y)) \circ z = 0$ for all $x, y, z \in V$. -/
theorem IsBimoduleAlgebra.isExtBimoduleAlgebra_iff_rsmul_sub {B : AssocBimodule K A V}
    {mulV : V →ₗ[K] V →ₗ[K] V} (hBA : IsBimoduleAlgebra B mulV) (R S : V →ₗ[K] A) :
    IsExtBimoduleAlgebra B R S mulV ↔
      ∀ x y z : V, mulV (B.rsmul x ((R - S) y)) z = 0 := by
  rw [hBA.isExtBimoduleAlgebra_iff_sub_lsmul R S, hBA.mul_sub_lsmul_eq_zero_iff R S]

end Ring

end BimoduleAlgebras

/-! ### 2. Associative Deformed Products, Symmetrizers, and Balanced Maps -/

section DeformedAssociativeProducts

section StarOperations
variable {K A V : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [AddCommMonoid V] [Module K V]

/-- Deformed product $x \star y = R(x) \triangleright y + x \triangleleft S(y) + x \circ y$
(Theorem 3.8, Equation (14)). -/
def extStarMul (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) : V →ₗ[K] V →ₗ[K] V :=
  B.lsmul.comp R + B.rsmul.compl₂ S + mulV
lemma extStarMul_def (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) : extStarMul B R S mulV = B.lsmul.comp R + B.rsmul.compl₂ S + mulV :=
  rfl
@[simp, grind =] lemma extStarMul_apply (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) (x y : V) :
    extStarMul B R S mulV x y = B.lsmul (R x) y + B.rsmul x (S y) + mulV x y := rfl

/-- Single-operator deformed product $x \star_R y = R(x) \triangleright y + x \triangleleft R(y)
+ x \circ y$ (Proposition 3.11, Equation (16)). -/
def singleStarMul (B : AssocBimodule K A V) (R : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) : V →ₗ[K] V →ₗ[K] V :=
  extStarMul B R R mulV
lemma singleStarMul_def (B : AssocBimodule K A V) (R : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) : singleStarMul B R mulV = extStarMul B R R mulV := rfl
@[simp, grind =] lemma singleStarMul_apply (B : AssocBimodule K A V) (R : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) (x y : V) :
    singleStarMul B R mulV x y = B.lsmul (R x) y + B.rsmul x (R y) + mulV x y := rfl

/-- Uncurved deformed product $x \diamond y = R(x) \triangleright y + x \triangleleft S(y)$
(Proposition 3.16, Equation (20); Corollary 3.25, Equation (31)). -/
def uncurvedDiamondMul (B : AssocBimodule K A V) (R S : V →ₗ[K] A) :
    V →ₗ[K] V →ₗ[K] V :=
  B.lsmul.comp R + B.rsmul.compl₂ S
lemma uncurvedDiamondMul_def (B : AssocBimodule K A V) (R S : V →ₗ[K] A) :
    uncurvedDiamondMul B R S = B.lsmul.comp R + B.rsmul.compl₂ S := rfl
@[simp, grind =] lemma uncurvedDiamondMul_apply (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (x y : V) : uncurvedDiamondMul B R S x y = B.lsmul (R x) y + B.rsmul x (S y) := rfl

/-- Single-operator uncurved product $x \odot y = R(x) \triangleright y + x \triangleleft R(y)$
(Corollary 3.17, Equation (22)). -/
def uncurvedOdotMul (B : AssocBimodule K A V) (R : V →ₗ[K] A) : V →ₗ[K] V →ₗ[K] V :=
  uncurvedDiamondMul B R R
lemma uncurvedOdotMul_def (B : AssocBimodule K A V) (R : V →ₗ[K] A) :
    uncurvedOdotMul B R = uncurvedDiamondMul B R R := rfl
@[simp, grind =] lemma uncurvedOdotMul_apply (B : AssocBimodule K A V) (R : V →ₗ[K] A)
    (x y : V) : uncurvedOdotMul B R x y = B.lsmul (R x) y + B.rsmul x (R y) := rfl
end StarOperations

section RingAssociativity

variable {K A V : Type*} [CommRing K] [NonUnitalRing A] [Module K A]
  [AddCommGroup V] [Module K V]

/-- Theorem 3.8, Equations (14)–(15): given an extended $A$-bimodule algebra
$(V, \circ, \triangleright, \triangleleft, R, S)$, the deformed product
$x \star y = R(x) \triangleright y + x \triangleleft S(y) + x \circ y$ is associative if and only if
$(R(x) R(y) - R(x \star y)) \triangleright z = x \triangleleft (S(y) S(z) - S(y \star z))$
for all $x, y, z \in V$. -/
theorem IsExtBimoduleAlgebra.isAssociative_extStarMul_iff {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (hExt : IsExtBimoduleAlgebra B R S mulV) :
    IsAssociative (extStarMul B R S mulV) ↔
      ∀ x y z : V, B.lsmul (R x * R y - R (extStarMul B R S mulV x y)) z =
        B.rsmul x (S y * S z - S (extStarMul B R S mulV y z)) := by
  have hdiff : ∀ x y z : V,
      extStarMul B R S mulV (extStarMul B R S mulV x y) z -
        extStarMul B R S mulV x (extStarMul B R S mulV y z) =
      B.rsmul x (S y * S z - S (extStarMul B R S mulV y z)) -
        B.lsmul (R x * R y - R (extStarMul B R S mulV x y)) z := by
    intro x y z
    simp only [extStarMul_apply, map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply,
      B.lsmul_mul, B.rsmul_mul, B.rsmul_lsmul, hExt.lsmul_mul, hExt.rsmul_mul, hExt.mul_lsmul,
      hExt.mul_assoc]
    abel
  rw [isAssociative_def]
  refine ⟨fun hass x y z ↦ (sub_eq_zero.mp ?_).symm, fun h x y z ↦ sub_eq_zero.mp ?_⟩
  · rw [← hdiff x y z, hass x y z, sub_self]
  · rw [hdiff x y z, h x y z, sub_self]

/-- Non-unital associative ring structure on `BilinAlg (extStarMul B R S mulV)` when
`extStarMul B R S mulV` is associative. -/
@[instance_reducible]
def extStarMulNonUnitalRing {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    {mulV : V →ₗ[K] V →ₗ[K] V} (h : IsAssociative (extStarMul B R S mulV)) :
    NonUnitalRing (BilinAlg (extStarMul B R S mulV)) :=
  BilinAlg.nonUnitalRing h

/-- Corollary 3.9: if $(A, V, R, S, \circ)$ is a curved $\mathcal{O}$-operator system on an
extended $A$-bimodule algebra $(V, \circ, \triangleright, \triangleleft, R, S)$, then
$(V, \star)$ is an associative algebra. -/
theorem isAssociative_extStarMul_of_isCurvedOOperator {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (hExt : IsExtBimoduleAlgebra B R S mulV) (hCurv : IsCurvedOOperator B R S mulV) :
    IsAssociative (extStarMul B R S mulV) := by
  rw [hExt.isAssociative_extStarMul_iff]
  intro x y z
  simp only [extStarMul_apply, ← hCurv.map_mul_left x y, ← hCurv.map_mul_right y z,
    sub_self, map_zero, LinearMap.zero_apply]

/-- Proposition 3.11, Equations (16)–(17): for an $A$-bimodule algebra
$(V, \circ, \triangleright, \triangleleft)$ and a linear map $R : V \to_K A$,
$x \star_R y = R(x) \triangleright y + x \triangleleft R(y) + x \circ y$ is associative if and only
if $(R(x) R(y) - R(x \star_R y)) \triangleright z = x \triangleleft (R(y) R(z) - R(y \star_R z))$.
-/
theorem IsBimoduleAlgebra.isAssociative_singleStarMul_iff {B : AssocBimodule K A V}
    {mulV : V →ₗ[K] V →ₗ[K] V} (hBA : IsBimoduleAlgebra B mulV) (R : V →ₗ[K] A) :
    IsAssociative (singleStarMul B R mulV) ↔
      ∀ x y z : V, B.lsmul (R x * R y - R (singleStarMul B R mulV x y)) z =
        B.rsmul x (R y * R z - R (singleStarMul B R mulV y z)) :=
  (hBA.isExtBimoduleAlgebra_self R).isAssociative_extStarMul_iff

/-- Remark 3.12: weighted variant of Proposition 3.11 replacing `mulV` with `w • mulV`. -/
theorem IsBimoduleAlgebra.isAssociative_singleStarMul_smul_iff {B : AssocBimodule K A V}
    {mulV : V →ₗ[K] V →ₗ[K] V} (hBA : IsBimoduleAlgebra B mulV) (w : K) (R : V →ₗ[K] A) :
    IsAssociative (singleStarMul B R (w • mulV)) ↔
      ∀ x y z : V, B.lsmul (R x * R y - R (singleStarMul B R (w • mulV) x y)) z =
        B.rsmul x (R y * R z - R (singleStarMul B R (w • mulV) y z)) :=
  (hBA.smul w).isAssociative_singleStarMul_iff R

/-- Proposition 3.16, Equations (20)–(21): for a curved $\mathcal{O}$-operator system
$(A, V, R, S, \omega)$, the uncurved operation $x \diamond y = R(x) \triangleright y +
x \triangleleft S(y)$ is associative if and only if
$R(\omega(x, y)) \triangleright z = x \triangleleft S(\omega(y, z))$ for all $x, y, z \in V$. -/
theorem IsCurvedOOperator.isAssociative_uncurvedDiamondMul_iff {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} {ω : V →ₗ[K] V →ₗ[K] V} (hCurv : IsCurvedOOperator B R S ω) :
    IsAssociative (uncurvedDiamondMul B R S) ↔
      ∀ x y z : V, B.lsmul (fstCurvature R ω x y) z = B.rsmul x (sndCurvature S ω y z) := by
  have hL : ∀ x y : V, R (B.lsmul (R x) y + B.rsmul x (S y)) =
      R x * R y - fstCurvature R ω x y := fun x y ↦
    eq_sub_of_add_eq (hCurv.map_mul_left_eq_add_fstCurvature x y).symm
  have hR : ∀ x y : V, S (B.lsmul (R x) y + B.rsmul x (S y)) =
      S x * S y - sndCurvature S ω x y := fun x y ↦
    eq_sub_of_add_eq (hCurv.map_mul_right_eq_add_sndCurvature x y).symm
  have hdiff : ∀ x y z : V,
      uncurvedDiamondMul B R S (uncurvedDiamondMul B R S x y) z -
        uncurvedDiamondMul B R S x (uncurvedDiamondMul B R S y z) =
      B.rsmul x (sndCurvature S ω y z) - B.lsmul (fstCurvature R ω x y) z := by
    intro x y z
    simp only [uncurvedDiamondMul_apply]
    rw [hL x y, hR y z]
    simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply,
      B.lsmul_mul, B.rsmul_mul, B.rsmul_lsmul]
    abel
  rw [isAssociative_def]
  refine ⟨fun hass x y z ↦ (sub_eq_zero.mp ?_).symm, fun h x y z ↦ sub_eq_zero.mp ?_⟩
  · rw [← hdiff x y z, hass x y z, sub_self]
  · rw [hdiff x y z, h x y z, sub_self]

/-- Remark 3.10: for an uncurved $\mathcal{O}$-operator system $(R, S)$, `uncurvedDiamondMul B R S`
is associative unconditionally. -/
theorem IsOOperatorPair.isAssociative_uncurvedDiamondMul {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} (hPair : IsOOperatorPair B R S) :
    IsAssociative (uncurvedDiamondMul B R S) := by
  rw [((isCurvedOOperator_zero_curv_iff B R S).mpr hPair).isAssociative_uncurvedDiamondMul_iff]
  intro x y z; simp

/-- Corollary 3.17, Equations (22)–(23): for a weighted $\mathcal{O}$-operator $R$ of weight $w$,
the uncurved product $x \odot y = R(x) \triangleright y + x \triangleleft R(y)$ is associative if
and only if $w \cdot (R(x \circ y) \triangleright z) = w \cdot (x \triangleleft R(y \circ z))$
for all $x, y, z \in V$. -/
theorem IsWeightedOOperator.isAssociative_uncurvedOdotMul_iff {B : AssocBimodule K A V}
    {mulV : V →ₗ[K] V →ₗ[K] V} {w : K} {R : V →ₗ[K] A}
    (hR : IsWeightedOOperator B mulV w R) :
    IsAssociative (uncurvedOdotMul B R) ↔
      ∀ x y z : V, w • B.lsmul (R (mulV x y)) z = w • B.rsmul x (R (mulV y z)) := by
  have hCurv := (isCurvedOOperator_same_smul_iff B mulV w R).mpr hR
  simpa only [uncurvedOdotMul_def, fstCurvature_apply, sndCurvature_apply, LinearMap.smul_apply,
    map_smul] using hCurv.isAssociative_uncurvedDiamondMul_iff

end RingAssociativity

section SymmetrizerAntisymmetrizer
variable {K A V : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup V] [Module K V]

/-- Definition 3.13, Equation (18): symmetrizer $\alpha = \frac{1}{2}(R + S)$ of $R, S$. -/
def symmetrizerOp (R S : V →ₗ[K] A) : V →ₗ[K] A := (2 : K)⁻¹ • (R + S)
lemma symmetrizerOp_def (R S : V →ₗ[K] A) : symmetrizerOp R S = (2 : K)⁻¹ • (R + S) := rfl
@[simp, grind =] lemma symmetrizerOp_apply (R S : V →ₗ[K] A) (x : V) :
    symmetrizerOp R S x = (2 : K)⁻¹ • (R x + S x) := rfl

/-- Definition 3.13, Equation (18): antisymmetrizer $\beta = \frac{1}{2}(R - S)$ of $R, S$. -/
def antisymmetrizerOp (R S : V →ₗ[K] A) : V →ₗ[K] A := (2 : K)⁻¹ • (R - S)
lemma antisymmetrizerOp_def (R S : V →ₗ[K] A) : antisymmetrizerOp R S = (2 : K)⁻¹ • (R - S) := rfl
@[simp, grind =] lemma antisymmetrizerOp_apply (R S : V →ₗ[K] A) (x : V) :
    antisymmetrizerOp R S x = (2 : K)⁻¹ • (R x - S x) := rfl

variable (K) in
/-- Over a field $K$, $\mathrm{char}(K) \ne 2$ holds if and only if $(2 : K) \ne 0$. -/
theorem ringChar_ne_two_iff : ringChar K ≠ 2 ↔ (2 : K) ≠ 0 := by
  rw [ne_eq, ne_eq, not_iff_not]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := CharP.cast_eq_zero_iff K (ringChar K) 2; rw [h, Nat.cast_ofNat] at this
    exact this.mpr dvd_rfl
  · have hdvd : ringChar K ∣ 2 :=
      (CharP.cast_eq_zero_iff K (ringChar K) 2).mp (by simpa only [Nat.cast_ofNat] using h)
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
    · exact le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp.two_le
    · rw [h0, zero_dvd_iff] at hdvd; omega

/-- Helper deriving `NeZero (2 : K)` from `ringChar K ≠ 2` over a field $K$. -/
lemma neZero_two_of_ringChar_ne_two (hchar : ringChar K ≠ 2) : NeZero (2 : K) :=
  ⟨(ringChar_ne_two_iff K).mp hchar⟩

/-- Decomposition $R = \alpha + \beta$ when $\mathrm{char}(K) \ne 2$. -/
theorem symmetrizerOp_add_antisymmetrizerOp [NeZero (2 : K)] (R S : V →ₗ[K] A) :
    symmetrizerOp R S + antisymmetrizerOp R S = R := by
  ext x; simp only [LinearMap.add_apply, symmetrizerOp_apply, antisymmetrizerOp_apply, ← smul_add]
  have hsum : (R x + S x) + (R x - S x) = (2 : K) • R x := by rw [two_smul]; abel
  rw [hsum, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Decomposition $S = \alpha - \beta$ when $\mathrm{char}(K) \ne 2$. -/
theorem symmetrizerOp_sub_antisymmetrizerOp [NeZero (2 : K)] (R S : V →ₗ[K] A) :
    symmetrizerOp R S - antisymmetrizerOp R S = S := by
  ext x; simp only [LinearMap.sub_apply, symmetrizerOp_apply, antisymmetrizerOp_apply, ← smul_sub]
  have hsub : (R x + S x) - (R x - S x) = (2 : K) • S x := by rw [two_smul]; abel
  rw [hsub, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
end SymmetrizerAntisymmetrizer

section BalancedMaps

section MassBalanced
variable {K A V : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [AddCommMonoid V] [Module K V]

/-- Definition 3.14, Equation (19): a linear map $\beta : V \to_K A$ is a balanced linear map of
mass $k \in K$ if $k \cdot (\beta(x) \triangleright y) = k \cdot (x \triangleleft \beta(y))$ for
all $x, y \in V$. -/
def IsBalancedOpOfMass (B : AssocBimodule K A V) (k : K) (β : V →ₗ[K] A) : Prop :=
  ∀ x y : V, k • B.lsmul (β x) y = k • B.rsmul x (β y)

lemma isBalancedOpOfMass_def (B : AssocBimodule K A V) (k : K) (β : V →ₗ[K] A) :
    IsBalancedOpOfMass B k β = ∀ x y : V, k • B.lsmul (β x) y = k • B.rsmul x (β y) := rfl
@[simp, grind =] lemma isBalancedOpOfMass_iff (B : AssocBimodule K A V) (k : K) (β : V →ₗ[K] A) :
    IsBalancedOpOfMass B k β ↔ ∀ x y : V, k • B.lsmul (β x) y = k • B.rsmul x (β y) := Iff.rfl

/-- A linear map $\beta : V \to_K A$ is balanced (of mass $1$) with respect to `B` if
$\beta(x) \triangleright y = x \triangleleft \beta(y)$ for all $x, y \in V$. -/
def IsBalancedOp (B : AssocBimodule K A V) (β : V →ₗ[K] A) : Prop :=
  ∀ x y : V, B.lsmul (β x) y = B.rsmul x (β y)
lemma isBalancedOp_def (B : AssocBimodule K A V) (β : V →ₗ[K] A) :
    IsBalancedOp B β = ∀ x y : V, B.lsmul (β x) y = B.rsmul x (β y) := rfl
@[simp, grind =] lemma isBalancedOp_iff (B : AssocBimodule K A V) (β : V →ₗ[K] A) :
    IsBalancedOp B β ↔ ∀ x y : V, B.lsmul (β x) y = B.rsmul x (β y) := Iff.rfl

/-- Balanced linear maps of mass $1$ coincide with `IsBalancedOp`. -/
@[simp, grind =]
theorem isBalancedOpOfMass_one_iff (B : AssocBimodule K A V) (β : V →ₗ[K] A) :
    IsBalancedOpOfMass B (1 : K) β ↔ IsBalancedOp B β := by
  simp only [isBalancedOpOfMass_iff, isBalancedOp_iff, one_smul]

end MassBalanced

section BalancedSymmetrizer
variable {K A V : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [AddCommGroup V] [Module K V]

/-- If the antisymmetrizer $\beta = \frac{1}{2}(R - S)$ is balanced in characteristic $\ne 2$,
then `extStarMul B R S mulV` coincides with `singleStarMul B (symmetrizerOp R S) mulV`. -/
theorem extStarMul_eq_singleStarMul_symmetrizer_of_isBalancedOp [NeZero (2 : K)]
    {B : AssocBimodule K A V} {R S : V →ₗ[K] A} (mulV : V →ₗ[K] V →ₗ[K] V)
    (hbal : IsBalancedOp B (antisymmetrizerOp R S)) :
    extStarMul B R S mulV = singleStarMul B (symmetrizerOp R S) mulV := by
  ext x y; simp only [extStarMul_apply, singleStarMul_apply]
  have hR : R x = symmetrizerOp R S x + antisymmetrizerOp R S x := by
    rw [← LinearMap.add_apply, symmetrizerOp_add_antisymmetrizerOp]
  have hS : S y = symmetrizerOp R S y - antisymmetrizerOp R S y := by
    rw [← LinearMap.sub_apply, symmetrizerOp_sub_antisymmetrizerOp]
  rw [hR, hS, map_add, LinearMap.add_apply, map_sub, hbal x y]; abel

/-- Corollary 3.15: over a field $K$ with $\mathrm{char}(K) \ne 2$, if
$(V, \circ, \triangleright, \triangleleft)$ is an $A$-bimodule algebra and the antisymmetrizer
$\beta = \frac{1}{2}(R - S)$ is balanced of mass $1$, then `extStarMul B R S mulV` is associative
if and only if `symmetrizerOp R S` satisfies Proposition 3.11 (Equation (17)). -/
theorem isAssociative_extStarMul_iff_of_isBalancedOp [NeZero (2 : K)]
    {B : AssocBimodule K A V} {mulV : V →ₗ[K] V →ₗ[K] V}
    (hBA : IsBimoduleAlgebra B mulV) {R S : V →ₗ[K] A}
    (hbal : IsBalancedOp B (antisymmetrizerOp R S)) :
    IsAssociative (extStarMul B R S mulV) ↔
      ∀ x y z : V, B.lsmul (symmetrizerOp R S x * symmetrizerOp R S y -
          symmetrizerOp R S (singleStarMul B (symmetrizerOp R S) mulV x y)) z =
        B.rsmul x (symmetrizerOp R S y * symmetrizerOp R S z -
          symmetrizerOp R S (singleStarMul B (symmetrizerOp R S) mulV y z)) := by
  rw [extStarMul_eq_singleStarMul_symmetrizer_of_isBalancedOp mulV hbal]
  exact hBA.isAssociative_singleStarMul_iff (symmetrizerOp R S)

end BalancedSymmetrizer
end BalancedMaps

end DeformedAssociativeProducts

/-! ### 3. Joint Non-Vacuity and Balanced-Symmetrizer Realizations -/

section Realizations

/-- The first curved $\mathcal{O}$-operator family on `ex23Bimodule₁ K` equips
`p • LinearMap.mul K K` with an extended `(TwoDimAlg K)`-bimodule algebra structure. -/
theorem isExtBimoduleAlgebra_ex23_1 {K : Type*} [CommRing K] (p : K) :
    IsExtBimoduleAlgebra (ex23Bimodule₁ K) 0 (scaleAlgMap (p • TwoDimAlg.e₁ K))
      (p • LinearMap.mul K K) := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;>
    simp [mul_assoc]
  ring

/-- Coordinatewise first-component associative multiplication on $K \times K$, realizing a
nontrivial $A$-bimodule algebra over `AssocBimodule.adjoint K (K × K)`. -/
def realizeMulV (K : Type*) [CommRing K] : (K × K) →ₗ[K] (K × K) →ₗ[K] (K × K) :=
  LinearMap.mk₂ K (fun x y ↦ (x.1 * y.1, 0))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])

/-- Left operator $R(x_1, x_2) = (-x_1, 0)$ on $K \times K$. -/
def realizeR (K : Type*) [CommRing K] : (K × K) →ₗ[K] (K × K) where
  toFun x := (-x.1, 0)
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp [mul_neg]

@[simp, grind =] lemma realizeR_apply (K : Type*) [CommRing K] (x : K × K) :
    realizeR K x = (-x.1, 0) := rfl

/-- Right operator $S(x_1, x_2) = (-x_1, x_2)$ on $K \times K$. -/
def realizeS (K : Type*) [CommRing K] : (K × K) →ₗ[K] (K × K) where
  toFun x := (-x.1, x.2)
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp [mul_neg]

@[simp, grind =] lemma realizeS_apply (K : Type*) [CommRing K] (x : K × K) :
    realizeS K x = (-x.1, x.2) := rfl

/-- Joint non-vacuity witness: over any nontrivial commutative ring $K$, `realizeMulV K`,
`realizeR K`, `realizeS K` simultaneously satisfy `IsBimoduleAlgebra`, `IsExtBimoduleAlgebra`,
and `IsCurvedOOperator` on `AssocBimodule.adjoint K (K × K)`, with `R ≠ S`, `mulV ≠ 0`,
and `¬ IsOOperatorPair`. -/
theorem realize_joint_bimoduleAlgebra {K : Type*} [CommRing K] [Nontrivial K] :
    IsBimoduleAlgebra (AssocBimodule.adjoint K (K × K)) (realizeMulV K) ∧
      IsExtBimoduleAlgebra (AssocBimodule.adjoint K (K × K)) (realizeR K) (realizeS K)
        (realizeMulV K) ∧
      IsCurvedOOperator (AssocBimodule.adjoint K (K × K)) (realizeR K) (realizeS K)
        (realizeMulV K) ∧
      realizeR K ≠ realizeS K ∧ realizeMulV K ≠ 0 ∧
      ¬ IsOOperatorPair (AssocBimodule.adjoint K (K × K)) (realizeR K) (realizeS K) := by
  refine ⟨⟨fun _ _ _ ↦ by ext <;> simp [realizeMulV, mul_assoc],
      fun _ _ _ ↦ by ext <;> simp [realizeMulV, mul_assoc],
      fun _ _ _ ↦ by ext <;> simp [realizeMulV, mul_assoc],
      fun _ _ _ ↦ by ext <;> simp [realizeMulV, mul_assoc]⟩,
    ⟨fun _ _ _ ↦ by ext <;> simp [realizeMulV, mul_assoc],
      fun _ _ _ ↦ by ext <;> simp [realizeMulV, mul_assoc],
      fun _ _ _ ↦ by ext <;> simp [realizeMulV, mul_assoc],
      fun _ _ _ ↦ by ext <;> simp [realizeMulV, mul_assoc]⟩,
    ⟨fun _ _ ↦ by ext <;> simp [realizeMulV],
      fun _ _ ↦ by ext <;> simp [realizeMulV]⟩, ?_, ?_, ?_⟩
  · intro h; have h1 := congrArg Prod.snd (DFunLike.congr_fun h (0, 1))
    simp at h1
  · intro h; have h1 := congrArg Prod.fst (DFunLike.congr_fun (DFunLike.congr_fun h (1, 0)) (1, 0))
    simp [realizeMulV] at h1
  · rintro ⟨hL, _⟩; have h1 := congrArg Prod.fst (hL (1, 0) (1, 0))
    simp at h1

/-- Non-commutative associative multiplication $(x_1, x_2) \circ (y_1, y_2) = (x_1 y_1, x_1 y_2)$
on $K \times K$. -/
def skewMulV (K : Type*) [CommRing K] : (K × K) →ₗ[K] (K × K) →ₗ[K] (K × K) :=
  LinearMap.mk₂ K (fun x y ↦ (x.1 * y.1, x.1 * y.2))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])

@[simp, grind =] lemma skewMulV_apply (K : Type*) [CommRing K] (x y : K × K) :
    skewMulV K x y = (x.1 * y.1, x.1 * y.2) := rfl

/-- Skew $K \times K$-bimodule with left action via $a_1$ and right action via $a_2$. -/
def skewBimodule (K : Type*) [CommRing K] : AssocBimodule K (K × K) (K × K) where
  lsmul := skewMulV K
  rsmul := LinearMap.mk₂ K (fun v a ↦ (v.1 * a.2, v.2 * a.2))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])
  lsmul_mul' _ _ _ := by ext <;> simp [mul_assoc]
  rsmul_lsmul' _ _ _ := by ext <;> simp [mul_assoc]
  rsmul_mul' _ _ _ := by ext <;> simp [mul_assoc]

@[simp, grind =] lemma skewBimodule_lsmul_apply (K : Type*) [CommRing K] (a v : K × K) :
    (skewBimodule K).lsmul a v = (a.1 * v.1, a.1 * v.2) := rfl
@[simp, grind =] lemma skewBimodule_rsmul_apply (K : Type*) [CommRing K] (v a : K × K) :
    (skewBimodule K).rsmul v a = (v.1 * a.2, v.2 * a.2) := rfl

/-- Balanced-antisymmetrizer witness for `symmetrizerOp`: over any field $K$ with
$\mathrm{char}(K) \ne 2$, `antisymmetrizerOp (realizeR K) (realizeS K)` is nonzero and balanced
on `AssocBimodule.adjoint K (K × K)`. -/
theorem realize_balanced_symmetrizer {K : Type*} [Field K] [NeZero (2 : K)] :
    IsBalancedOp (AssocBimodule.adjoint K (K × K))
        (antisymmetrizerOp (realizeR K) (realizeS K)) ∧
      antisymmetrizerOp (realizeR K) (realizeS K) ≠ 0 := by
  refine ⟨fun x y ↦ by ext <;> simp; ring, fun h ↦ ?_⟩
  have h1 := congrArg Prod.snd (DFunLike.congr_fun h (0, 1))
  simp [two_ne_zero] at h1

end Realizations

end Papers.arxiv_1710_05232
