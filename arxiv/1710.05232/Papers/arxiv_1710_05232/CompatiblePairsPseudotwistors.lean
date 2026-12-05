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
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Algebra.Ring.Center
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Associative Compatible Pairs, Double Curved Rota–Baxter Systems, and Weak Pseudotwistors

Formalization of Section 5 of Tianshui Ma, Abdenacer Makhlouf, and Sergei Silvestrov, *Curved
$\mathcal{O}$-operator systems* (`arXiv:1710.05232v2`, *Comm. Algebra* 52(12) (2024), 5186–5202):
totally compatible associative dialgebras (associative compatible pairs), generalized Rota–Baxter
algebras and their induced splittings, double curved Rota–Baxter systems, double curved weak
pseudotwistors, and the pre-Lie associator-symmetry criterion with 2D realizations and
counterexamples.

## Main declarations

- `IsAssocCompatiblePair`, `IsTensorAssocCompatiblePair`, `isTensorAssocCompatiblePair_lift_iff`:
  bilinear and tensor formulations of totally compatible associative dialgebras $(\mu, \nu)$
  (Definition 5.1, Remark 5.2).
- `IsGenRotaBaxterOp`, `GenRotaBaxterAlgebra`, `isGenRotaBaxterOp_smul_mul_iff`,
  `isGenRotaBaxterOp_mul_iff`: generalized Rota–Baxter operators and algebras (Definition 5.3,
  Remark 5.4).
- `CompatTwoDimAlg`, `compatNu`, `isAssocCompatiblePair_compatMu_compatNu`, `compatOp1`–
  `compatOp11`: 2D associative algebra, compatible $\nu$, and eleven operator families
  (Example 5.5).
- `genRBPrec`, `genRBSucc`, `genRBPreLie`, `genRBTridendPrec`, `genRBTotalMul`,
  `genRBUncurvedMul`, `isDendriformPair_genRB`, `isLeftSymmetric_genRBPreLie`,
  `isTridendriformTriple_genRB`, `genRBTotalMul_assoc`, `isAssociative_genRBUncurvedMul_iff`,
  `isAssociative_genRBUncurvedMul_iff_exists_central`: induced splittings and uncurved criteria
  (Proposition 5.6, Remark 5.7).
- `IsDoubleCurvedRotaBaxter`, `IsTensorDoubleCurvedRotaBaxter`, `DoubleCurvedRotaBaxterAlgebra`,
  `doubleCurvedMul`, `IsDoubleCurvedRotaBaxter.isAssociative_doubleCurvedMul_iff`,
  `isDoubleCurvedRotaBaxter_ex310_comp`, `not_isDoubleCurvedRotaBaxter_ex310_raw`: double curved
  Rota–Baxter systems and the 2D realization (Definition 5.8, Corollary 5.9, Example 5.10).
- `IsDoubleCurvedWeakPseudotwistorWith`, `IsDoubleCurvedWeakPseudotwistor`, `pseudotwistorMul`,
  `rbTwistor`, `rbWeakCompanion`: double curved weak pseudotwistors and associativity of
  $\mu \circ T$ (Definition 5.11, Proposition 5.12, Proposition 5.13).
- `doubleCurvedPreLieOp`, `IsDoubleCurvedRotaBaxter.isLeftSymmetric_doubleCurvedPreLieOp_iff`,
  `IsDoubleCurvedRotaBaxter.isLeftSymmetric_doubleCurvedPreLieOp_iff_center_of_eq`,
  `not_isLeftSymmetric_ceLeft`, `not_forall_ceRight_curv_mem_center`: sharp pre-Lie criterion,
  single-curvature specialization, and center-condition counterexamples (Corollary 5.14).

## Source correspondence

- `CurvedOoperatorSystemsSubmCARev3.tex` (Section 5):
  - Definition 5.1 & Remark 5.2, Equations (49)–(50):
    `IsAssocCompatiblePair`, `IsTensorAssocCompatiblePair`, `isTensorAssocCompatiblePair_lift_iff`,
    `isAssocCompatiblePair_self`, `IsAssocCompatiblePair.bimodule_laws`,
    `IsAssocCompatiblePair.bimoduleAlgebra_laws`, `IsAssocCompatiblePair.extBimoduleAlgebra_laws`.
  - Definition 5.3, Equation (51), Remark 5.4, & Example 5.5:
    `IsGenRotaBaxterOp`, `GenRotaBaxterAlgebra`, `isGenRotaBaxterOp_smul_mul_iff`,
    `isGenRotaBaxterOp_mul_iff`, `CompatTwoDimAlg`, `compatNu`, `compatOp1`–`compatOp11`.
  - Proposition 5.6 & Remark 5.7: `isDendriformPair_genRB`, `isLeftSymmetric_genRBPreLie`,
    `isTridendriformTriple_genRB`, `genRBTotalMul_assoc`, `isAssociative_genRBTotalMul`,
    `isDendriformPair_rotaBaxter`, `isTridendriformTriple_rotaBaxter`,
    `isLeftSymmetric_rotaBaxter`, `isAssociative_rotaBaxter`,
    `isAssociative_genRBUncurvedMul_iff`, `isAssociative_genRBUncurvedMul_iff_exists_central`.
  - Definition 5.8, Equations (52)–(53), Corollary 5.9, Equations (54)–(55), & Example 5.10:
    `IsDoubleCurvedRotaBaxter`, `IsTensorDoubleCurvedRotaBaxter`, `DoubleCurvedRotaBaxterAlgebra`,
    `doubleCurvedMul`, `IsDoubleCurvedRotaBaxter.isAssociative_doubleCurvedMul_iff`, `ex310R`,
    `ex310S`, `ex310ω₁`, `ex310ω₂`, `isDoubleCurvedRotaBaxter_ex310_comp`,
    `not_isDoubleCurvedRotaBaxter_ex310_raw`.
  - Definition 5.11, Equations (56)–(57), Proposition 5.12, & Proposition 5.13:
    `IsDoubleCurvedWeakPseudotwistorWith`, `IsDoubleCurvedWeakPseudotwistor`, `pseudotwistorMul`,
    `IsDoubleCurvedWeakPseudotwistorWith.isAssociative_pseudotwistorMul`, `rbTwistor`,
    `rbWeakCompanion`, `IsDoubleCurvedRotaBaxter.isDoubleCurvedWeakPseudotwistorWith`.
  - Corollary 5.14: `doubleCurvedPreLieOp`,
    `IsDoubleCurvedRotaBaxter.mulAssociator_sub_swap_doubleCurvedPreLieOp`,
    `IsDoubleCurvedRotaBaxter.isLeftSymmetric_doubleCurvedPreLieOp_iff`,
    `IsDoubleCurvedRotaBaxter.isLeftSymmetric_doubleCurvedPreLieOp_iff_center_of_eq`,
    `not_isLeftSymmetric_ceLeft`, `not_forall_ceRight_curv_mem_center`.

## Formalization notes

- In Example 5.10, the displayed formulas satisfy Equations (52)–(53) with projected curvatures
  $R \circ \omega_1$ and $S \circ \omega_2$ rather than unprojected $+\omega_1(a \otimes b)$ and
  $+\omega_2(a \otimes b)$; `not_isDoubleCurvedRotaBaxter_ex310_raw` shows the unprojected
  condition fails at $(e_2, e_1)$ over any nontrivial commutative ring.
- For Corollary 5.14, `doubleCurvedPreLieOp R S` is left-symmetric iff
  $(\omega_1(x, y) - \omega_1(y, x)) z = z (\omega_2(x, y) - \omega_2(y, x))$ for all $x, y, z$,
  specializing to $\omega_1(a, b) - \omega_2(b, a) \in Z(A)$ when $\omega_1 = \omega_2$. When
  $\omega_1 \ne \omega_2$, both implications of the center equivalence fail over any field $K$
  (`not_isLeftSymmetric_ceLeft`, `not_forall_ceRight_curv_mem_center`).
-/

@[expose] public section

namespace Papers.arxiv_1710_05232

open scoped TensorProduct

/-! ### 1. Associative Compatible Pairs -/

section AssocCompatiblePairs
variable {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]

/-- Two $K$-bilinear products $\mu, \nu$ on $V$ form an associative compatible pair if both are
associative and $(x y) \diamond z = x (y \diamond z) = (x \diamond y) z = x \diamond (y z)$. -/
def IsAssocCompatiblePair (μ ν : V →ₗ[K] V →ₗ[K] V) : Prop :=
  (∀ x y z : V, μ (μ x y) z = μ x (μ y z)) ∧ (∀ x y z : V, ν (ν x y) z = ν x (ν y z)) ∧
    (∀ x y z : V, ν (μ x y) z = μ x (ν y z)) ∧ (∀ x y z : V, μ x (ν y z) = μ (ν x y) z) ∧
    (∀ x y z : V, μ (ν x y) z = ν x (μ y z))
lemma isAssocCompatiblePair_def (μ ν : V →ₗ[K] V →ₗ[K] V) :
    IsAssocCompatiblePair μ ν =
      ((∀ x y z : V, μ (μ x y) z = μ x (μ y z)) ∧ (∀ x y z : V, ν (ν x y) z = ν x (ν y z)) ∧
        (∀ x y z : V, ν (μ x y) z = μ x (ν y z)) ∧ (∀ x y z : V, μ x (ν y z) = μ (ν x y) z) ∧
        (∀ x y z : V, μ (ν x y) z = ν x (μ y z))) := rfl
@[simp, grind =] lemma isAssocCompatiblePair_iff (μ ν : V →ₗ[K] V →ₗ[K] V) :
    IsAssocCompatiblePair μ ν ↔
      (∀ x y z : V, μ (μ x y) z = μ x (μ y z)) ∧ (∀ x y z : V, ν (ν x y) z = ν x (ν y z)) ∧
        (∀ x y z : V, ν (μ x y) z = μ x (ν y z)) ∧ (∀ x y z : V, μ x (ν y z) = μ (ν x y) z) ∧
        (∀ x y z : V, μ (ν x y) z = ν x (μ y z)) := Iff.rfl

namespace IsAssocCompatiblePair
variable {μ ν : V →ₗ[K] V →ₗ[K] V}

lemma fst_assoc (h : IsAssocCompatiblePair μ ν) (x y z : V) : μ (μ x y) z = μ x (μ y z) :=
  h.1 x y z
lemma snd_assoc (h : IsAssocCompatiblePair μ ν) (x y z : V) : ν (ν x y) z = ν x (ν y z) :=
  h.2.1 x y z
lemma snd_fst_eq_fst_snd (h : IsAssocCompatiblePair μ ν) (x y z : V) :
    ν (μ x y) z = μ x (ν y z) := h.2.2.1 x y z
lemma fst_snd_eq_fst_snd' (h : IsAssocCompatiblePair μ ν) (x y z : V) :
    μ x (ν y z) = μ (ν x y) z := h.2.2.2.1 x y z
lemma fst_snd'_eq_snd_fst' (h : IsAssocCompatiblePair μ ν) (x y z : V) :
    μ (ν x y) z = ν x (μ y z) := h.2.2.2.2 x y z
lemma snd_fst_eq_fst_snd' (h : IsAssocCompatiblePair μ ν) (x y z : V) :
    ν (μ x y) z = μ (ν x y) z := (h.snd_fst_eq_fst_snd x y z).trans (h.fst_snd_eq_fst_snd' x y z)
lemma snd_fst_eq_snd_fst' (h : IsAssocCompatiblePair μ ν) (x y z : V) :
    ν (μ x y) z = ν x (μ y z) := (h.snd_fst_eq_fst_snd' x y z).trans (h.fst_snd'_eq_snd_fst' x y z)
lemma fst_snd_eq_snd_fst' (h : IsAssocCompatiblePair μ ν) (x y z : V) :
    μ x (ν y z) = ν x (μ y z) := (h.fst_snd_eq_fst_snd' x y z).trans (h.fst_snd'_eq_snd_fst' x y z)

theorem symm (h : IsAssocCompatiblePair μ ν) : IsAssocCompatiblePair ν μ :=
  ⟨h.snd_assoc, h.fst_assoc, h.fst_snd'_eq_snd_fst',
    fun x y z ↦ (h.snd_fst_eq_snd_fst' x y z).symm, h.snd_fst_eq_fst_snd⟩

theorem smul_right (h : IsAssocCompatiblePair μ ν) (r : K) : IsAssocCompatiblePair μ (r • ν) := by
  refine ⟨h.fst_assoc, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;>
    simp only [LinearMap.smul_apply, map_smul]
  · rw [h.snd_assoc]
  · rw [h.snd_fst_eq_fst_snd]
  · rw [h.fst_snd_eq_fst_snd']
  · rw [h.fst_snd'_eq_snd_fst']

theorem smul_left (h : IsAssocCompatiblePair μ ν) (r : K) : IsAssocCompatiblePair (r • μ) ν :=
  (h.symm.smul_right r).symm

theorem bimodule_laws (h : IsAssocCompatiblePair μ ν) :
    (∀ a a' m : V, μ (μ a a') m = μ a (μ a' m)) ∧
      (∀ a m a' : V, μ (μ a m) a' = μ a (μ m a')) ∧
      (∀ m a a' : V, μ (μ m a) a' = μ m (μ a a')) := ⟨h.fst_assoc, h.fst_assoc, h.fst_assoc⟩

theorem bimoduleAlgebra_laws (h : IsAssocCompatiblePair μ ν) :
    (∀ x y z : V, μ x (ν y z) = ν (μ x y) z) ∧
      (∀ x y z : V, μ (ν x y) z = ν x (μ y z)) ∧ (∀ x y z : V, ν x (μ y z) = ν (μ x y) z) :=
  ⟨fun x y z ↦ (h.snd_fst_eq_fst_snd x y z).symm, h.fst_snd'_eq_snd_fst',
    fun x y z ↦ (h.snd_fst_eq_snd_fst' x y z).symm⟩

theorem extBimoduleAlgebra_laws (h : IsAssocCompatiblePair μ ν) (P : V →ₗ[K] V) :
    (∀ x y z : V, μ (P x) (ν y z) = ν (μ (P x) y) z) ∧
      (∀ x y z : V, μ (ν x y) (P z) = ν x (μ y (P z))) ∧
      (∀ x y z : V, ν x (μ (P y) z) = ν (μ x (P y)) z) :=
  ⟨fun x y z ↦ (h.snd_fst_eq_fst_snd (P x) y z).symm,
    fun x y z ↦ h.fst_snd'_eq_snd_fst' x y (P z),
    fun x y z ↦ (h.snd_fst_eq_snd_fst' x (P y) z).symm⟩
end IsAssocCompatiblePair

/-- Tensor-product formulation of an associative compatible pair $\mu_T, \nu_T : V \otimes_K V
\to_K V$. -/
def IsTensorAssocCompatiblePair (μT νT : V ⊗[K] V →ₗ[K] V) : Prop :=
  (μT ∘ₗ TensorProduct.map μT LinearMap.id = μT ∘ₗ TensorProduct.map LinearMap.id μT ∘ₗ
      (TensorProduct.assoc K V V V).toLinearMap) ∧
    (νT ∘ₗ TensorProduct.map νT LinearMap.id = νT ∘ₗ TensorProduct.map LinearMap.id νT ∘ₗ
      (TensorProduct.assoc K V V V).toLinearMap) ∧
    (νT ∘ₗ TensorProduct.map μT LinearMap.id = μT ∘ₗ TensorProduct.map LinearMap.id νT ∘ₗ
      (TensorProduct.assoc K V V V).toLinearMap) ∧
    (μT ∘ₗ TensorProduct.map LinearMap.id νT ∘ₗ (TensorProduct.assoc K V V V).toLinearMap =
      μT ∘ₗ TensorProduct.map νT LinearMap.id) ∧
    (μT ∘ₗ TensorProduct.map νT LinearMap.id = νT ∘ₗ TensorProduct.map LinearMap.id μT ∘ₗ
      (TensorProduct.assoc K V V V).toLinearMap)
lemma isTensorAssocCompatiblePair_def (μT νT : V ⊗[K] V →ₗ[K] V) :
    IsTensorAssocCompatiblePair μT νT =
      ((μT ∘ₗ TensorProduct.map μT LinearMap.id = μT ∘ₗ TensorProduct.map LinearMap.id μT ∘ₗ
          (TensorProduct.assoc K V V V).toLinearMap) ∧
        (νT ∘ₗ TensorProduct.map νT LinearMap.id = νT ∘ₗ TensorProduct.map LinearMap.id νT ∘ₗ
          (TensorProduct.assoc K V V V).toLinearMap) ∧
        (νT ∘ₗ TensorProduct.map μT LinearMap.id = μT ∘ₗ TensorProduct.map LinearMap.id νT ∘ₗ
          (TensorProduct.assoc K V V V).toLinearMap) ∧
        (μT ∘ₗ TensorProduct.map LinearMap.id νT ∘ₗ (TensorProduct.assoc K V V V).toLinearMap =
          μT ∘ₗ TensorProduct.map νT LinearMap.id) ∧
        (μT ∘ₗ TensorProduct.map νT LinearMap.id = νT ∘ₗ TensorProduct.map LinearMap.id μT ∘ₗ
          (TensorProduct.assoc K V V V).toLinearMap)) := rfl
@[simp, grind =] lemma isTensorAssocCompatiblePair_iff (μT νT : V ⊗[K] V →ₗ[K] V) :
    IsTensorAssocCompatiblePair μT νT ↔
      (μT ∘ₗ TensorProduct.map μT LinearMap.id = μT ∘ₗ TensorProduct.map LinearMap.id μT ∘ₗ
          (TensorProduct.assoc K V V V).toLinearMap) ∧
        (νT ∘ₗ TensorProduct.map νT LinearMap.id = νT ∘ₗ TensorProduct.map LinearMap.id νT ∘ₗ
          (TensorProduct.assoc K V V V).toLinearMap) ∧
        (νT ∘ₗ TensorProduct.map μT LinearMap.id = μT ∘ₗ TensorProduct.map LinearMap.id νT ∘ₗ
          (TensorProduct.assoc K V V V).toLinearMap) ∧
        (μT ∘ₗ TensorProduct.map LinearMap.id νT ∘ₗ (TensorProduct.assoc K V V V).toLinearMap =
          μT ∘ₗ TensorProduct.map νT LinearMap.id) ∧
        (μT ∘ₗ TensorProduct.map νT LinearMap.id = νT ∘ₗ TensorProduct.map LinearMap.id μT ∘ₗ
          (TensorProduct.assoc K V V V).toLinearMap) := Iff.rfl

private lemma comp_assoc_eq_iff {f g : V ⊗[K] V →ₗ[K] V} {h₁ h₂ : V →ₗ[K] V →ₗ[K] V}
    (hf : f = TensorProduct.lift h₁) (hg : g = TensorProduct.lift h₂) :
    (f ∘ₗ TensorProduct.map g LinearMap.id =
        g ∘ₗ TensorProduct.map LinearMap.id f ∘ₗ (TensorProduct.assoc K V V V).toLinearMap) ↔
      ∀ x y z : V, h₁ (h₂ x y) z = h₂ x (h₁ y z) := by
  subst hf hg
  refine ⟨fun h x y z ↦ ?_, fun h ↦ TensorProduct.ext_threefold fun x y z ↦ ?_⟩
  · have hx := LinearMap.congr_fun h ((x ⊗ₜ[K] y) ⊗ₜ[K] z)
    simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
      LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul] using hx
  · simp only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
      LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, h x y z]

/-- Equivalence between tensor-product and bilinear formulations of associative compatible pairs.
-/
theorem isTensorAssocCompatiblePair_lift_iff (μ ν : V →ₗ[K] V →ₗ[K] V) :
    IsTensorAssocCompatiblePair (TensorProduct.lift μ) (TensorProduct.lift ν) ↔
      IsAssocCompatiblePair μ ν := by
  rw [isTensorAssocCompatiblePair_iff, isAssocCompatiblePair_iff]
  refine and_congr (comp_assoc_eq_iff rfl rfl) <| and_congr (comp_assoc_eq_iff rfl rfl) <|
    and_congr (comp_assoc_eq_iff rfl rfl) <| and_congr ?_ (comp_assoc_eq_iff rfl rfl)
  refine ⟨fun h x y z ↦ ?_, fun h ↦ TensorProduct.ext_threefold fun x y z ↦ ?_⟩
  · have hx := LinearMap.congr_fun h ((x ⊗ₜ[K] y) ⊗ₜ[K] z)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lift.tmul] using hx
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lift.tmul, h x y z]

section AssociativeAlgebraCompatible
variable (K) {A : Type*} [NonUnitalSemiring A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

theorem isAssocCompatiblePair_self :
    IsAssocCompatiblePair (LinearMap.mul K A) (LinearMap.mul K A) :=
  ⟨fun _ _ _ ↦ mul_assoc _ _ _, fun _ _ _ ↦ mul_assoc _ _ _, fun _ _ _ ↦ mul_assoc _ _ _,
    fun _ _ _ ↦ (mul_assoc _ _ _).symm, fun _ _ _ ↦ mul_assoc _ _ _⟩

theorem isAssocCompatiblePair_mul_smul (w : K) :
    IsAssocCompatiblePair (LinearMap.mul K A) (w • LinearMap.mul K A) :=
  (isAssocCompatiblePair_self K).smul_right w
end AssociativeAlgebraCompatible
end AssocCompatiblePairs

/-! ### 2. Generalized Rota–Baxter Algebras and 2-Dimensional Examples -/

section GeneralizedRotaBaxter
section Predicates
variable {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]

/-- Predicate asserting that $R : V \to_K V$ is a generalized Rota–Baxter operator with respect to
$\mu$ and $\nu$: $\mu(R(x), R(y)) = R(\mu(R(x), y) + \mu(x, R(y)) + \nu(x, y))$. -/
def IsGenRotaBaxterOp (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) : Prop :=
  ∀ x y : V, μ (R x) (R y) = R (μ (R x) y + μ x (R y) + ν x y)
lemma isGenRotaBaxterOp_def (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) :
    IsGenRotaBaxterOp μ ν R =
      ∀ x y : V, μ (R x) (R y) = R (μ (R x) y + μ x (R y) + ν x y) := rfl
@[simp, grind =] lemma isGenRotaBaxterOp_iff (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) :
    IsGenRotaBaxterOp μ ν R ↔
      ∀ x y : V, μ (R x) (R y) = R (μ (R x) y + μ x (R y) + ν x y) := Iff.rfl
lemma isGenRotaBaxterOp_zero (μ ν : V →ₗ[K] V →ₗ[K] V) :
    IsGenRotaBaxterOp μ ν (0 : V →ₗ[K] V) :=
  fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, zero_add]
end Predicates

/-- Bundled generalized Rota–Baxter algebra $(V, \mu, \nu, R)$ over a commutative semiring $K$. -/
@[ext] structure GenRotaBaxterAlgebra (K V : Type*) [CommSemiring K] [AddCommMonoid V]
    [Module K V] where
  /-- Primary bilinear product $\mu : V \to_K V \to_K V$. -/
  mul : V →ₗ[K] V →ₗ[K] V
  /-- Secondary bilinear curvature product $\nu : V \to_K V \to_K V$. -/
  curv : V →ₗ[K] V →ₗ[K] V
  /-- Generalized Rota–Baxter linear operator $R : V \to_K V$. -/
  op : V →ₗ[K] V
  /-- Generalized Rota–Baxter identity
  $\mu(R(x), R(y)) = R(\mu(R(x), y) + \mu(x, R(y)) + \nu(x, y))$. -/
  map_mul_map' : ∀ x y : V, mul (op x) (op y) = op (mul (op x) y + mul x (op y) + curv x y)

namespace GenRotaBaxterAlgebra
variable {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
lemma map_mul_map (G : GenRotaBaxterAlgebra K V) (x y : V) :
    G.mul (G.op x) (G.op y) = G.op (G.mul (G.op x) y + G.mul x (G.op y) + G.curv x y) :=
  G.map_mul_map' x y
theorem isGenRotaBaxterOp (G : GenRotaBaxterAlgebra K V) : IsGenRotaBaxterOp G.mul G.curv G.op :=
  G.map_mul_map'
/-- Bundle a triple $(\mu, \nu, R)$ satisfying `IsGenRotaBaxterOp` into `GenRotaBaxterAlgebra`. -/
def ofIsGenRotaBaxterOp (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V)
    (hR : IsGenRotaBaxterOp μ ν R) : GenRotaBaxterAlgebra K V := ⟨μ, ν, R, hR⟩
lemma ofIsGenRotaBaxterOp_def (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V)
    (hR : IsGenRotaBaxterOp μ ν R) : ofIsGenRotaBaxterOp μ ν R hR = ⟨μ, ν, R, hR⟩ := rfl
@[simp, grind =] lemma ofIsGenRotaBaxterOp_mul (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V)
    (hR : IsGenRotaBaxterOp μ ν R) : (ofIsGenRotaBaxterOp μ ν R hR).mul = μ := rfl
@[simp, grind =] lemma ofIsGenRotaBaxterOp_curv (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V)
    (hR : IsGenRotaBaxterOp μ ν R) : (ofIsGenRotaBaxterOp μ ν R hR).curv = ν := rfl
@[simp, grind =] lemma ofIsGenRotaBaxterOp_op (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V)
    (hR : IsGenRotaBaxterOp μ ν R) : (ofIsGenRotaBaxterOp μ ν R hR).op = R := rfl
/-- Trivial zero generalized Rota–Baxter algebra. -/
instance instZero : Zero (GenRotaBaxterAlgebra K V) :=
  ⟨ofIsGenRotaBaxterOp 0 0 0 (isGenRotaBaxterOp_zero 0 0)⟩
/-- Default `Inhabited` instance via the zero generalized Rota–Baxter algebra. -/
instance instInhabited : Inhabited (GenRotaBaxterAlgebra K V) := ⟨0⟩
end GenRotaBaxterAlgebra

section AssocBridge
variable {K A : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

theorem isGenRotaBaxterOp_smul_mul_iff (w : K) (R : A →ₗ[K] A) :
    IsGenRotaBaxterOp (LinearMap.mul K A) (w • LinearMap.mul K A) R ↔
      IsRotaBaxterOperator w R := by
  simp only [isGenRotaBaxterOp_iff, isRotaBaxterOperator_iff, LinearMap.mul_apply',
    LinearMap.smul_apply]

theorem isGenRotaBaxterOp_mul_iff (ν : A →ₗ[K] A →ₗ[K] A) (R : A →ₗ[K] A) :
    IsGenRotaBaxterOp (LinearMap.mul K A) ν R ↔
      ∀ x y : A, R x * R y = R (R x * y + x * R y) + R (ν x y) := by
  simp only [isGenRotaBaxterOp_iff, LinearMap.mul_apply', map_add]
end AssocBridge
end GeneralizedRotaBaxter

section ExampleTwoDimCompat

/-- Two-dimensional commutative unital associative $K$-algebra with basis $\{e_1, e_2\}$ and
$e_1^2 = e_1$, $e_1 e_2 = e_2 e_1 = e_2^2 = e_2$. -/
@[ext] structure CompatTwoDimAlg (K : Type*) where
  /-- Coordinate along $e_1$. -/
  fst : K
  /-- Coordinate along $e_2$. -/
  snd : K

namespace CompatTwoDimAlg
section Ring
variable {K : Type*} [CommRing K]

instance instZero : Zero (CompatTwoDimAlg K) := ⟨⟨0, 0⟩⟩
instance instInhabited : Inhabited (CompatTwoDimAlg K) := ⟨0⟩
instance instOne : One (CompatTwoDimAlg K) := ⟨⟨1, 0⟩⟩
instance instAdd : Add (CompatTwoDimAlg K) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (CompatTwoDimAlg K) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (CompatTwoDimAlg K) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance instSMulNat : SMul ℕ (CompatTwoDimAlg K) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
instance instSMulInt : SMul ℤ (CompatTwoDimAlg K) := ⟨fun z x ↦ ⟨z • x.fst, z • x.snd⟩⟩
instance instSMul : SMul K (CompatTwoDimAlg K) := ⟨fun r x ↦ ⟨r * x.fst, r * x.snd⟩⟩
instance instMul : Mul (CompatTwoDimAlg K) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst + x.snd * y.snd⟩⟩
instance instNatCast : NatCast (CompatTwoDimAlg K) := ⟨fun n ↦ ⟨n, 0⟩⟩
instance instIntCast : IntCast (CompatTwoDimAlg K) := ⟨fun z ↦ ⟨z, 0⟩⟩

@[simp, grind =] lemma zero_fst : (0 : CompatTwoDimAlg K).fst = 0 := rfl
@[simp, grind =] lemma zero_snd : (0 : CompatTwoDimAlg K).snd = 0 := rfl
@[simp, grind =] lemma one_fst : (1 : CompatTwoDimAlg K).fst = 1 := rfl
@[simp, grind =] lemma one_snd : (1 : CompatTwoDimAlg K).snd = 0 := rfl
@[simp, grind =] lemma add_fst (x y : CompatTwoDimAlg K) : (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] lemma add_snd (x y : CompatTwoDimAlg K) : (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] lemma neg_fst (x : CompatTwoDimAlg K) : (-x).fst = -x.fst := rfl
@[simp, grind =] lemma neg_snd (x : CompatTwoDimAlg K) : (-x).snd = -x.snd := rfl
@[simp, grind =] lemma sub_fst (x y : CompatTwoDimAlg K) : (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] lemma sub_snd (x y : CompatTwoDimAlg K) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma nsmul_fst (n : ℕ) (x : CompatTwoDimAlg K) : (n • x).fst = n • x.fst := rfl
@[simp] lemma nsmul_snd (n : ℕ) (x : CompatTwoDimAlg K) : (n • x).snd = n • x.snd := rfl
@[simp] lemma zsmul_fst (z : ℤ) (x : CompatTwoDimAlg K) : (z • x).fst = z • x.fst := rfl
@[simp] lemma zsmul_snd (z : ℤ) (x : CompatTwoDimAlg K) : (z • x).snd = z • x.snd := rfl
@[simp, grind =] lemma smul_fst (r : K) (x : CompatTwoDimAlg K) : (r • x).fst = r * x.fst := rfl
@[simp, grind =] lemma smul_snd (r : K) (x : CompatTwoDimAlg K) : (r • x).snd = r * x.snd := rfl
@[simp, grind =] lemma mul_fst (x y : CompatTwoDimAlg K) : (x * y).fst = x.fst * y.fst := rfl
@[simp, grind =] lemma mul_snd (x y : CompatTwoDimAlg K) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst + x.snd * y.snd := rfl
@[simp] lemma natCast_fst (n : ℕ) : (n : CompatTwoDimAlg K).fst = n := rfl
@[simp] lemma natCast_snd (n : ℕ) : (n : CompatTwoDimAlg K).snd = 0 := rfl
@[simp] lemma intCast_fst (z : ℤ) : (z : CompatTwoDimAlg K).fst = z := rfl
@[simp] lemma intCast_snd (z : ℤ) : (z : CompatTwoDimAlg K).snd = 0 := rfl

instance instCommRing : CommRing (CompatTwoDimAlg K) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> simp [add_smul]
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' _ _ := by ext <;> simp [add_smul]
  zsmul_neg' _ _ := by ext <;> simp <;> ring
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

instance instModule : Module K (CompatTwoDimAlg K) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

instance instAlgebra : Algebra K (CompatTwoDimAlg K) :=
  Algebra.ofModule (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)

variable (K) in
/-- First basis vector $e_1$ of `CompatTwoDimAlg K`. -/
def e₁ : CompatTwoDimAlg K := ⟨1, 0⟩
variable (K) in
/-- Second basis vector $e_2$ of `CompatTwoDimAlg K`. -/
def e₂ : CompatTwoDimAlg K := ⟨0, 1⟩

@[simp, grind =] lemma e₁_fst : (e₁ K).fst = 1 := rfl
@[simp, grind =] lemma e₁_snd : (e₁ K).snd = 0 := rfl
@[simp, grind =] lemma e₂_fst : (e₂ K).fst = 0 := rfl
@[simp, grind =] lemma e₂_snd : (e₂ K).snd = 1 := rfl
lemma e₁_mul_e₁ : e₁ K * e₁ K = e₁ K := by ext <;> simp
lemma e₁_mul_e₂ : e₁ K * e₂ K = e₂ K := by ext <;> simp
lemma e₂_mul_e₁ : e₂ K * e₁ K = e₂ K := by ext <;> simp
lemma e₂_mul_e₂ : e₂ K * e₂ K = e₂ K := by ext <;> simp
lemma basis_repr (x : CompatTwoDimAlg K) : x = x.fst • e₁ K + x.snd • e₂ K := by ext <;> simp
lemma basis_linearIndependent {c₁ c₂ : K} (h : c₁ • e₁ K + c₂ • e₂ K = 0) :
    c₁ = 0 ∧ c₂ = 0 := ⟨by simpa using congrArg fst h, by simpa using congrArg snd h⟩

/-- Linear endomorphism of `CompatTwoDimAlg K` determined by the images of $e_1$ and $e_2$. -/
def linearOfBasis (v₁ v₂ : CompatTwoDimAlg K) : CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K where
  toFun x := x.fst • v₁ + x.snd • v₂
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

@[simp, grind =] lemma linearOfBasis_apply (v₁ v₂ x : CompatTwoDimAlg K) :
    linearOfBasis v₁ v₂ x = x.fst • v₁ + x.snd • v₂ := rfl
lemma linearOfBasis_e₁ (v₁ v₂ : CompatTwoDimAlg K) : linearOfBasis v₁ v₂ (e₁ K) = v₁ := by
  ext <;> simp
lemma linearOfBasis_e₂ (v₁ v₂ : CompatTwoDimAlg K) : linearOfBasis v₁ v₂ (e₂ K) = v₂ := by
  ext <;> simp

/-- Bilinear map on `CompatTwoDimAlg K` determined by its values on the four basis pairs. -/
def bilinOfBasis (v₁₁ v₁₂ v₂₁ v₂₂ : CompatTwoDimAlg K) :
    CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  LinearMap.mk₂ K
    (fun x y ↦ (x.fst * y.fst) • v₁₁ + (x.fst * y.snd) • v₁₂ +
      (x.snd * y.fst) • v₂₁ + (x.snd * y.snd) • v₂₂)
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)

@[simp, grind =] lemma bilinOfBasis_apply (v₁₁ v₁₂ v₂₁ v₂₂ x y : CompatTwoDimAlg K) :
    bilinOfBasis v₁₁ v₁₂ v₂₁ v₂₂ x y =
      (x.fst * y.fst) • v₁₁ + (x.fst * y.snd) • v₁₂ +
        (x.snd * y.fst) • v₂₁ + (x.snd * y.snd) • v₂₂ := rfl
end Ring
end CompatTwoDimAlg

section Example35Operators
variable {K : Type*} [CommRing K]

/-- Compatible multiplication $\diamond$ on `CompatTwoDimAlg K` with parameters $a, b \in K$. -/
def compatNu (a b : K) :
    CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.bilinOfBasis ((a - b) • CompatTwoDimAlg.e₁ K + b • CompatTwoDimAlg.e₂ K)
    (a • CompatTwoDimAlg.e₂ K) (a • CompatTwoDimAlg.e₂ K) (a • CompatTwoDimAlg.e₂ K)

@[simp, grind =] lemma compatNu_apply (a b : K) (x y : CompatTwoDimAlg K) :
    compatNu a b x y =
      (x.fst * y.fst) • ((a - b) • CompatTwoDimAlg.e₁ K + b • CompatTwoDimAlg.e₂ K) +
        (x.fst * y.snd) • (a • CompatTwoDimAlg.e₂ K) +
        (x.snd * y.fst) • (a • CompatTwoDimAlg.e₂ K) +
        (x.snd * y.snd) • (a • CompatTwoDimAlg.e₂ K) := rfl
lemma compatNu_e₁_e₁ (a b : K) : compatNu a b (CompatTwoDimAlg.e₁ K) (CompatTwoDimAlg.e₁ K) =
    (a - b) • CompatTwoDimAlg.e₁ K + b • CompatTwoDimAlg.e₂ K := by ext <;> simp
lemma compatNu_e₁_e₂ (a b : K) : compatNu a b (CompatTwoDimAlg.e₁ K) (CompatTwoDimAlg.e₂ K) =
    a • CompatTwoDimAlg.e₂ K := by ext <;> simp
lemma compatNu_e₂_e₁ (a b : K) : compatNu a b (CompatTwoDimAlg.e₂ K) (CompatTwoDimAlg.e₁ K) =
    a • CompatTwoDimAlg.e₂ K := by ext <;> simp
lemma compatNu_e₂_e₂ (a b : K) : compatNu a b (CompatTwoDimAlg.e₂ K) (CompatTwoDimAlg.e₂ K) =
    a • CompatTwoDimAlg.e₂ K := by ext <;> simp

/-- `(LinearMap.mul K (CompatTwoDimAlg K), compatNu a b)` is an associative compatible pair. -/
theorem isAssocCompatiblePair_compatMu_compatNu (a b : K) :
    IsAssocCompatiblePair (LinearMap.mul K (CompatTwoDimAlg K)) (compatNu a b) := by
  refine ⟨fun x y z ↦ mul_assoc x y z, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_,
    fun x y z ↦ ?_⟩ <;> ext <;> simp <;> ring

/-- First generalized Rota–Baxter operator family: $R(e_1) = (b - a) e_1$, $R(e_2) = 0$. -/
def compatOp1 (a b : K) : CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.linearOfBasis ((b - a) • CompatTwoDimAlg.e₁ K) 0
/-- Second generalized Rota–Baxter operator family: $R(e_1) = -a e_1$, $R(e_2) = -a e_1$. -/
def compatOp2 (a : K) : CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.linearOfBasis (-a • CompatTwoDimAlg.e₁ K) (-a • CompatTwoDimAlg.e₁ K)
/-- Third generalized Rota–Baxter operator family: $R(e_1) = -b e_2$, $R(e_2) = -a e_2$. -/
def compatOp3 (a b : K) : CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.linearOfBasis (-b • CompatTwoDimAlg.e₂ K) (-a • CompatTwoDimAlg.e₂ K)
/-- Fourth generalized Rota–Baxter operator family:
$R(e_1) = b(e_1 - e_2)$, $R(e_2) = a(e_1 - e_2)$. -/
def compatOp4 (a b : K) : CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.linearOfBasis (b • (CompatTwoDimAlg.e₁ K - CompatTwoDimAlg.e₂ K))
    (a • (CompatTwoDimAlg.e₁ K - CompatTwoDimAlg.e₂ K))
/-- Fifth generalized Rota–Baxter operator family:
$R(e_1) = (b - a) e_1 - b e_2$, $R(e_2) = -a e_2$. -/
def compatOp5 (a b : K) : CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.linearOfBasis ((b - a) • CompatTwoDimAlg.e₁ K - b • CompatTwoDimAlg.e₂ K)
    (-a • CompatTwoDimAlg.e₂ K)
/-- Sixth generalized Rota–Baxter operator family: $R(e_1) = -a e_2$, $R(e_2) = -a e_2$. -/
def compatOp6 (a : K) : CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.linearOfBasis (-a • CompatTwoDimAlg.e₂ K) (-a • CompatTwoDimAlg.e₂ K)
/-- Seventh generalized Rota–Baxter operator family:
$R(e_1) = (b - a) e_1 - a e_2$, $R(e_2) = -a e_2$. -/
def compatOp7 (a b : K) : CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.linearOfBasis ((b - a) • CompatTwoDimAlg.e₁ K - a • CompatTwoDimAlg.e₂ K)
    (-a • CompatTwoDimAlg.e₂ K)
/-- Eighth generalized Rota–Baxter operator family:
$R(e_1) = a(e_1 - e_2)$, $R(e_2) = a(e_1 - e_2)$. -/
def compatOp8 (a : K) : CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.linearOfBasis (a • (CompatTwoDimAlg.e₁ K - CompatTwoDimAlg.e₂ K))
    (a • (CompatTwoDimAlg.e₁ K - CompatTwoDimAlg.e₂ K))
/-- Ninth generalized Rota–Baxter operator family: $R(e_1) = (a - b) e_2$, $R(e_2) = 0$. -/
def compatOp9 (a b : K) : CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.linearOfBasis ((a - b) • CompatTwoDimAlg.e₂ K) 0
/-- Tenth generalized Rota–Baxter operator family:
$R(e_1) = (b - 2a) e_1 + (a - b) e_2$, $R(e_2) = -a e_1$. -/
def compatOp10 (a b : K) : CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.linearOfBasis
    ((b - 2 * a) • CompatTwoDimAlg.e₁ K + (a - b) • CompatTwoDimAlg.e₂ K)
    (-a • CompatTwoDimAlg.e₁ K)
/-- Eleventh generalized Rota–Baxter operator family:
$R(e_1) = (b - a) e_1 + (a - b) e_2$, $R(e_2) = 0$. -/
def compatOp11 (a b : K) : CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.linearOfBasis
    ((b - a) • CompatTwoDimAlg.e₁ K + (a - b) • CompatTwoDimAlg.e₂ K) 0

theorem isGenRotaBaxterOp_compatOp1 (a b : K) :
    IsGenRotaBaxterOp (LinearMap.mul K (CompatTwoDimAlg K)) (compatNu a b) (compatOp1 a b) := by
  intro x y; ext <;> simp [compatOp1]; ring
theorem isGenRotaBaxterOp_compatOp2 (a b : K) :
    IsGenRotaBaxterOp (LinearMap.mul K (CompatTwoDimAlg K)) (compatNu a b) (compatOp2 a) := by
  intro x y; ext <;> simp [compatOp2]; ring
theorem isGenRotaBaxterOp_compatOp3 (a b : K) :
    IsGenRotaBaxterOp (LinearMap.mul K (CompatTwoDimAlg K)) (compatNu a b) (compatOp3 a b) := by
  intro x y; ext <;> simp [compatOp3]; ring
theorem isGenRotaBaxterOp_compatOp4 (a b : K) :
    IsGenRotaBaxterOp (LinearMap.mul K (CompatTwoDimAlg K)) (compatNu a b) (compatOp4 a b) := by
  intro x y; ext <;> simp [compatOp4] <;> ring
theorem isGenRotaBaxterOp_compatOp5 (a b : K) :
    IsGenRotaBaxterOp (LinearMap.mul K (CompatTwoDimAlg K)) (compatNu a b) (compatOp5 a b) := by
  intro x y; ext <;> simp [compatOp5] <;> ring
theorem isGenRotaBaxterOp_compatOp6 (a b : K) :
    IsGenRotaBaxterOp (LinearMap.mul K (CompatTwoDimAlg K)) (compatNu a b) (compatOp6 a) := by
  intro x y; ext <;> simp [compatOp6]; ring
theorem isGenRotaBaxterOp_compatOp7 (a b : K) :
    IsGenRotaBaxterOp (LinearMap.mul K (CompatTwoDimAlg K)) (compatNu a b) (compatOp7 a b) := by
  intro x y; ext <;> simp [compatOp7] <;> ring
theorem isGenRotaBaxterOp_compatOp8 (a b : K) :
    IsGenRotaBaxterOp (LinearMap.mul K (CompatTwoDimAlg K)) (compatNu a b) (compatOp8 a) := by
  intro x y; ext <;> simp [compatOp8] <;> ring
theorem isGenRotaBaxterOp_compatOp9 (a b : K) :
    IsGenRotaBaxterOp (LinearMap.mul K (CompatTwoDimAlg K)) (compatNu a b) (compatOp9 a b) := by
  intro x y; ext <;> simp [compatOp9]; ring
theorem isGenRotaBaxterOp_compatOp10 (a b : K) :
    IsGenRotaBaxterOp (LinearMap.mul K (CompatTwoDimAlg K)) (compatNu a b) (compatOp10 a b) := by
  intro x y; ext <;> simp [compatOp10] <;> ring
theorem isGenRotaBaxterOp_compatOp11 (a b : K) :
    IsGenRotaBaxterOp (LinearMap.mul K (CompatTwoDimAlg K)) (compatNu a b) (compatOp11 a b) := by
  intro x y; ext <;> simp [compatOp11] <;> ring
end Example35Operators
end ExampleTwoDimCompat

/-! ### 3. Induced Dendriform, Pre-Lie, Tridendriform, and Associative Algebras -/

section GenRBSplittings

section Semiring
variable {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]

/-- Left dendriform operation $x \prec y = \mu(x, R(y)) + \nu(x, y)$. -/
def genRBPrec (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) : V →ₗ[K] V →ₗ[K] V :=
  μ.compl₂ R + ν
lemma genRBPrec_def (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) :
    genRBPrec μ ν R = μ.compl₂ R + ν := rfl
@[simp, grind =] lemma genRBPrec_apply (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) (x y : V) :
    genRBPrec μ ν R x y = μ x (R y) + ν x y := rfl

/-- Right (tri)dendriform operation $x \succ y = \mu(R(x), y)$. -/
def genRBSucc (μ : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) : V →ₗ[K] V →ₗ[K] V := μ.comp R
lemma genRBSucc_def (μ : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) : genRBSucc μ R = μ.comp R := rfl
@[simp, grind =] lemma genRBSucc_apply (μ : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) (x y : V) :
    genRBSucc μ R x y = μ (R x) y := rfl

/-- Left tridendriform operation $x \prec y = \mu(x, R(y))$. -/
def genRBTridendPrec (μ : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) : V →ₗ[K] V →ₗ[K] V := μ.compl₂ R
lemma genRBTridendPrec_def (μ : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) :
    genRBTridendPrec μ R = μ.compl₂ R := rfl
@[simp, grind =] lemma genRBTridendPrec_apply (μ : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V)
    (x y : V) : genRBTridendPrec μ R x y = μ x (R y) := rfl

/-- Total deformed product $x \ast y = \mu(R(x), y) + \mu(x, R(y)) + \nu(x, y)$. -/
def genRBTotalMul (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) : V →ₗ[K] V →ₗ[K] V :=
  genRBSucc μ R + genRBTridendPrec μ R + ν
lemma genRBTotalMul_def (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) :
    genRBTotalMul μ ν R = genRBSucc μ R + genRBTridendPrec μ R + ν := rfl
@[simp, grind =] lemma genRBTotalMul_apply (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) (x y : V) :
    genRBTotalMul μ ν R x y = μ (R x) y + μ x (R y) + ν x y := rfl

theorem op_genRBTotalMul {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hR : IsGenRotaBaxterOp μ ν R) (x y : V) : R (genRBTotalMul μ ν R x y) = μ (R x) (R y) :=
  (hR x y).symm

/-- Given an associative compatible pair $(\mu, \nu)$ and a generalized Rota–Baxter operator $R$,
$(\mu(x, R(y)), \mu(R(x), y), \nu(x, y))$ satisfies the seven tridendriform identities. -/
theorem isTridendriformTriple_genRB {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) :
    IsTridendriformTriple (genRBTridendPrec μ R) (genRBSucc μ R) ν := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_,
    fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [genRBTridendPrec_apply, genRBSucc_apply]
    rw [hcompat.fst_assoc x (R y) (R z), hR y z]; congr 1; ac_rfl
  · simp only [genRBTridendPrec_apply, genRBSucc_apply, hcompat.fst_assoc]
  · simp only [genRBTridendPrec_apply, genRBSucc_apply]
    rw [← hcompat.fst_assoc (R x) (R y) z, hR x y]; congr 2; ac_rfl
  · simp only [genRBSucc_apply, hcompat.snd_fst_eq_fst_snd]
  · simp only [genRBTridendPrec_apply, genRBSucc_apply, hcompat.snd_fst_eq_snd_fst']
  · simp only [genRBTridendPrec_apply, hcompat.fst_snd'_eq_snd_fst']
  · exact hcompat.snd_assoc x y z

/-- Bundled `TridendriformAlgebra K V` induced by `(μ, ν, R)`. -/
def genRBTridendAlgebra {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) :
    TridendriformAlgebra K V :=
  TridendriformAlgebra.ofIsTridendriformTriple (genRBTridendPrec μ R) (genRBSucc μ R) ν
    (isTridendriformTriple_genRB hcompat hR)

@[simp, grind =] lemma genRBTridendAlgebra_prec {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) :
    (genRBTridendAlgebra hcompat hR).prec = genRBTridendPrec μ R := rfl
@[simp, grind =] lemma genRBTridendAlgebra_succ {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) :
    (genRBTridendAlgebra hcompat hR).succ = genRBSucc μ R := rfl
@[simp, grind =] lemma genRBTridendAlgebra_dot {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) :
    (genRBTridendAlgebra hcompat hR).dot = ν := rfl

/-- Given an associative compatible pair $(\mu, \nu)$ and a generalized Rota–Baxter operator $R$,
$(\mu(x, R(y)) + \nu(x, y), \mu(R(x), y))$ satisfies Loday's three dendriform identities. -/
theorem isDendriformPair_genRB {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) :
    IsDendriformPair (genRBPrec μ ν R) (genRBSucc μ R) :=
  (isTridendriformTriple_genRB hcompat hR).leftDendriform

/-- Bundled `DendriformAlgebra K V` induced by `(μ, ν, R)`. -/
def genRBDendriformAlgebra {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) :
    DendriformAlgebra K V :=
  DendriformAlgebra.ofIsDendriformPair (genRBPrec μ ν R) (genRBSucc μ R)
    (isDendriformPair_genRB hcompat hR)

@[simp, grind =] lemma genRBDendriformAlgebra_prec {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) :
    (genRBDendriformAlgebra hcompat hR).prec = genRBPrec μ ν R := rfl
@[simp, grind =] lemma genRBDendriformAlgebra_succ {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) :
    (genRBDendriformAlgebra hcompat hR).succ = genRBSucc μ R := rfl

theorem genRBDendriformAlgebra_totalMul_assoc {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) (x y z : V) :
    (genRBDendriformAlgebra hcompat hR).totalMul
        ((genRBDendriformAlgebra hcompat hR).totalMul x y) z =
      (genRBDendriformAlgebra hcompat hR).totalMul x
        ((genRBDendriformAlgebra hcompat hR).totalMul y z) :=
  (genRBDendriformAlgebra hcompat hR).totalMul_assoc x y z

/-- Associativity of the total deformed product `genRBTotalMul μ ν R`. -/
theorem genRBTotalMul_assoc {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) (x y z : V) :
    genRBTotalMul μ ν R (genRBTotalMul μ ν R x y) z =
      genRBTotalMul μ ν R x (genRBTotalMul μ ν R y z) := by
  have hass := (genRBTridendAlgebra hcompat hR).totalMul_assoc x y z
  simpa only [TridendriformAlgebra.totalMul_apply, genRBTridendAlgebra_prec,
    genRBTridendAlgebra_succ, genRBTridendAlgebra_dot, genRBTridendPrec_apply, genRBSucc_apply,
    genRBTotalMul_apply, add_comm, add_assoc, add_left_comm] using hass
end Semiring

section Ring
variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Pre-Lie product $x \circ y = \mu(R(x), y) - \mu(y, R(x)) + \nu(x, y)$. -/
def genRBPreLie (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) : V →ₗ[K] V →ₗ[K] V :=
  genRBSucc μ R - (genRBTridendPrec μ R).flip + ν
lemma genRBPreLie_def (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) :
    genRBPreLie μ ν R = genRBSucc μ R - (genRBTridendPrec μ R).flip + ν := rfl
@[simp, grind =] lemma genRBPreLie_apply (μ ν : V →ₗ[K] V →ₗ[K] V) (R : V →ₗ[K] V) (x y : V) :
    genRBPreLie μ ν R x y = μ (R x) y - μ y (R x) + ν x y := rfl

lemma toRightDendriform_preLie_eq_genRBPreLie {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) :
    (genRBTridendAlgebra hcompat hR).toRightDendriform.preLie = genRBPreLie μ ν R := by
  ext x y
  simp only [DendriformAlgebra.preLie_apply, TridendriformAlgebra.toRightDendriform_succ_apply,
    TridendriformAlgebra.toRightDendriform_prec_apply, genRBTridendAlgebra_succ,
    genRBTridendAlgebra_dot, genRBTridendAlgebra_prec, genRBSucc_apply, genRBTridendPrec_apply,
    genRBPreLie_apply]
  abel

/-- Given an associative compatible pair $(\mu, \nu)$ and a generalized Rota–Baxter operator $R$,
$x \circ y = \mu(R(x), y) - \mu(y, R(x)) + \nu(x, y)$ is left-symmetric. -/
theorem isLeftSymmetric_genRBPreLie {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) :
    IsLeftSymmetric (genRBPreLie μ ν R) := by
  rw [← toRightDendriform_preLie_eq_genRBPreLie hcompat hR]
  intro x y z; exact (genRBTridendAlgebra hcompat hR).toRightDendriform.preLie_assoc_symm x y z

/-- `LeftPreLieRing` structure induced on `BilinAlg (genRBPreLie μ ν R)`. -/
@[instance_reducible]
def genRBPreLieRing {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) :
    LeftPreLieRing (BilinAlg (genRBPreLie μ ν R)) :=
  BilinAlg.leftPreLieRing (isLeftSymmetric_genRBPreLie hcompat hR)

/-- `LeftPreLieAlgebra` structure over $K$ induced on `BilinAlg (genRBPreLie μ ν R)`. -/
@[instance_reducible]
def genRBPreLieAlgebra {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) :
    @LeftPreLieAlgebra K _ (BilinAlg (genRBPreLie μ ν R))
      (genRBPreLieRing hcompat hR) :=
  BilinAlg.leftPreLieAlgebra (isLeftSymmetric_genRBPreLie hcompat hR)

theorem isAssociative_genRBTotalMul {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) :
    IsAssociative (genRBTotalMul μ ν R) := genRBTotalMul_assoc hcompat hR

/-- `NonUnitalRing` structure induced on `BilinAlg (genRBTotalMul μ ν R)`. -/
@[instance_reducible]
def genRBTotalMul_nonUnitalRing {μ ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hcompat : IsAssocCompatiblePair μ ν) (hR : IsGenRotaBaxterOp μ ν R) :
    NonUnitalRing (BilinAlg (genRBTotalMul μ ν R)) :=
  BilinAlg.nonUnitalRing (isAssociative_genRBTotalMul hcompat hR)
end Ring

section RotaBaxterAndUncurved

section SemiringSpecialization
variable {K A : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

theorem isDendriformPair_rotaBaxter {w : K} {R : A →ₗ[K] A} (hR : IsRotaBaxterOperator w R) :
    IsDendriformPair (genRBPrec (LinearMap.mul K A) (w • LinearMap.mul K A) R)
      (genRBSucc (LinearMap.mul K A) R) :=
  isDendriformPair_genRB (isAssocCompatiblePair_mul_smul K w)
    ((isGenRotaBaxterOp_smul_mul_iff w R).mpr hR)

theorem isTridendriformTriple_rotaBaxter {w : K} {R : A →ₗ[K] A}
    (hR : IsRotaBaxterOperator w R) :
    IsTridendriformTriple (genRBTridendPrec (LinearMap.mul K A) R)
      (genRBSucc (LinearMap.mul K A) R) (w • LinearMap.mul K A) :=
  isTridendriformTriple_genRB (isAssocCompatiblePair_mul_smul K w)
    ((isGenRotaBaxterOp_smul_mul_iff w R).mpr hR)
end SemiringSpecialization

section RingSpecialization
variable {K V : Type*} [CommRing K] [NonUnitalRing V] [Module K V]
  [IsScalarTower K V V] [SMulCommClass K V V]

theorem isLeftSymmetric_rotaBaxter {w : K} {R : V →ₗ[K] V} (hR : IsRotaBaxterOperator w R) :
    IsLeftSymmetric (genRBPreLie (LinearMap.mul K V) (w • LinearMap.mul K V) R) :=
  isLeftSymmetric_genRBPreLie (isAssocCompatiblePair_mul_smul K w)
    ((isGenRotaBaxterOp_smul_mul_iff w R).mpr hR)

theorem isAssociative_rotaBaxter {w : K} {R : V →ₗ[K] V} (hR : IsRotaBaxterOperator w R) :
    IsAssociative (genRBTotalMul (LinearMap.mul K V) (w • LinearMap.mul K V) R) :=
  isAssociative_genRBTotalMul (isAssocCompatiblePair_mul_smul K w)
    ((isGenRotaBaxterOp_smul_mul_iff w R).mpr hR)

/-- Uncurved product $x \ast_0 y = R(x) y + x R(y)$ on an associative $K$-algebra $V$. -/
def genRBUncurvedMul (R : V →ₗ[K] V) : V →ₗ[K] V →ₗ[K] V :=
  genRBSucc (LinearMap.mul K V) R + genRBTridendPrec (LinearMap.mul K V) R
lemma genRBUncurvedMul_def (R : V →ₗ[K] V) :
    genRBUncurvedMul R = genRBSucc (LinearMap.mul K V) R + genRBTridendPrec (LinearMap.mul K V) R :=
  rfl
@[simp, grind =] lemma genRBUncurvedMul_apply (R : V →ₗ[K] V) (x y : V) :
    genRBUncurvedMul R x y = R x * y + x * R y := rfl

/-- For a generalized Rota–Baxter algebra $(V, \mu, \nu, R)$ with $V$ associative,
$x \ast_0 y = R(x) y + x R(y)$ is associative iff $x R(\nu(y, z)) = R(\nu(x, y)) z$. -/
theorem isAssociative_genRBUncurvedMul_iff {ν : V →ₗ[K] V →ₗ[K] V} {R : V →ₗ[K] V}
    (hR : IsGenRotaBaxterOp (LinearMap.mul K V) ν R) :
    IsAssociative (genRBUncurvedMul R) ↔
      ∀ x y z : V, x * R (ν y z) = R (ν x y) * z := by
  have hmul : ∀ a b : V, R (R a * b + a * R b) = R a * R b - R (ν a b) := fun a b ↦
    eq_sub_of_add_eq ((isGenRotaBaxterOp_mul_iff ν R).mp hR a b).symm
  have hdiff : ∀ x y z : V,
      genRBUncurvedMul R (genRBUncurvedMul R x y) z -
        genRBUncurvedMul R x (genRBUncurvedMul R y z) = x * R (ν y z) - R (ν x y) * z := by
    intro x y z
    simp only [genRBUncurvedMul_apply, hmul, sub_mul, mul_sub, add_mul, mul_add, mul_assoc]; abel
  rw [isAssociative_def]
  refine ⟨fun h x y z ↦ sub_eq_zero.mp ?_, fun h x y z ↦ sub_eq_zero.mp ?_⟩
  · rw [← hdiff x y z, h x y z, sub_self]
  · rw [hdiff x y z, h x y z, sub_self]
end RingSpecialization

section UnitalSpecialization
variable {K V : Type*} [CommRing K] [Ring V] [Algebra K V]

/-- Over a unital associative $K$-algebra $V$, $x \ast_0 y = R(x) y + x R(y)$ is associative iff
there exists $\kappa \in Z(V)$ such that $R(\nu(x, y)) = \kappa x y$ for all $x, y \in V$. -/
theorem isAssociative_genRBUncurvedMul_iff_exists_central {ν : V →ₗ[K] V →ₗ[K] V}
    {R : V →ₗ[K] V} (hR : IsGenRotaBaxterOp (LinearMap.mul K V) ν R) :
    IsAssociative (genRBUncurvedMul R) ↔
      ∃ κ ∈ Set.center V, ∀ x y : V, R (ν x y) = κ * x * y := by
  rw [isAssociative_genRBUncurvedMul_iff hR]
  refine ⟨fun h ↦ ?_, fun ⟨κ, hκ, hrepr⟩ x y z ↦ ?_⟩
  · refine ⟨R (ν 1 1), ?_, fun x y ↦ ?_⟩
    · rw [Set.mem_center_iff, isMulCentral_iff]
      refine ⟨fun x ↦ ?_, fun b c ↦ (mul_assoc _ b c).symm, fun a b ↦ mul_assoc a b _⟩
      rw [commute_iff_eq]
      have h₁ : R (ν 1 1) * x = R (ν 1 x) := by simpa only [one_mul] using (h 1 1 x).symm
      have h₂ : x * R (ν 1 1) = R (ν x 1) := by simpa only [mul_one] using h x 1 1
      have h₃ : R (ν 1 x) = R (ν x 1) := by simpa only [one_mul, mul_one] using (h 1 x 1).symm
      rw [h₁, h₂, h₃]
    · have h₁ : R (ν x y) = R (ν 1 x) * y := by simpa only [one_mul] using h 1 x y
      have h₂ : R (ν 1 1) * x = R (ν 1 x) := by simpa only [one_mul] using (h 1 1 x).symm
      rw [h₁, h₂]
  · simp only [hrepr, mul_assoc]; rw [← mul_assoc x κ (y * z), ← (hκ.comm x).eq, mul_assoc]
end UnitalSpecialization

end RotaBaxterAndUncurved
end GenRBSplittings

/-! ### 4. Double Curved Rota–Baxter Systems and Example 3.10 -/

section DoubleCurvedRotaBaxter

section DefsAndCor
section Predicates
variable {K A : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]

/-- Predicate for a double curved Rota–Baxter system $(A, R, S, \omega_1, \omega_2)$. -/
def IsDoubleCurvedRotaBaxter (R S : A →ₗ[K] A) (ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A) : Prop :=
  (∀ a b : A, R a * R b = R (R a * b + a * S b) + ω₁ a b) ∧
    (∀ a b : A, S a * S b = S (R a * b + a * S b) + ω₂ a b)
lemma isDoubleCurvedRotaBaxter_def (R S : A →ₗ[K] A) (ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A) :
    IsDoubleCurvedRotaBaxter R S ω₁ ω₂ =
      ((∀ a b : A, R a * R b = R (R a * b + a * S b) + ω₁ a b) ∧
        (∀ a b : A, S a * S b = S (R a * b + a * S b) + ω₂ a b)) := rfl
@[simp, grind =] lemma isDoubleCurvedRotaBaxter_iff (R S : A →ₗ[K] A)
    (ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A) :
    IsDoubleCurvedRotaBaxter R S ω₁ ω₂ ↔
      (∀ a b : A, R a * R b = R (R a * b + a * S b) + ω₁ a b) ∧
        (∀ a b : A, S a * S b = S (R a * b + a * S b) + ω₂ a b) := Iff.rfl
lemma IsDoubleCurvedRotaBaxter.map_mul_fst {R S : A →ₗ[K] A} {ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A}
    (h : IsDoubleCurvedRotaBaxter R S ω₁ ω₂) (a b : A) :
    R a * R b = R (R a * b + a * S b) + ω₁ a b := h.1 a b
lemma IsDoubleCurvedRotaBaxter.map_mul_snd {R S : A →ₗ[K] A} {ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A}
    (h : IsDoubleCurvedRotaBaxter R S ω₁ ω₂) (a b : A) :
    S a * S b = S (R a * b + a * S b) + ω₂ a b := h.2 a b
lemma isDoubleCurvedRotaBaxter_zero :
    IsDoubleCurvedRotaBaxter (0 : A →ₗ[K] A) 0 (0 : A →ₗ[K] A →ₗ[K] A) 0 :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Equivalence between generalized Rota–Baxter operators and double curved systems with $S = R$
and $\omega_1 = \omega_2 = R \circ \nu$. -/
theorem isGenRotaBaxterOp_iff_isDoubleCurvedRotaBaxter
    [IsScalarTower K A A] [SMulCommClass K A A] (ν : A →ₗ[K] A →ₗ[K] A) (R : A →ₗ[K] A) :
    IsGenRotaBaxterOp (LinearMap.mul K A) ν R ↔
      IsDoubleCurvedRotaBaxter R R (ν.compr₂ R) (ν.compr₂ R) := by
  rw [isGenRotaBaxterOp_mul_iff, isDoubleCurvedRotaBaxter_iff]
  simp only [LinearMap.compr₂_apply, and_self]

/-- Tensor-product formulation of `IsDoubleCurvedRotaBaxter`. -/
def IsTensorDoubleCurvedRotaBaxter (R S : A →ₗ[K] A) (ω₁T ω₂T : A ⊗[K] A →ₗ[K] A) : Prop :=
  (∀ a b : A, R a * R b = R (R a * b + a * S b) + ω₁T (a ⊗ₜ[K] b)) ∧
    (∀ a b : A, S a * S b = S (R a * b + a * S b) + ω₂T (a ⊗ₜ[K] b))
lemma isTensorDoubleCurvedRotaBaxter_def (R S : A →ₗ[K] A) (ω₁T ω₂T : A ⊗[K] A →ₗ[K] A) :
    IsTensorDoubleCurvedRotaBaxter R S ω₁T ω₂T =
      ((∀ a b : A, R a * R b = R (R a * b + a * S b) + ω₁T (a ⊗ₜ[K] b)) ∧
        (∀ a b : A, S a * S b = S (R a * b + a * S b) + ω₂T (a ⊗ₜ[K] b))) := rfl
@[simp, grind =] lemma isTensorDoubleCurvedRotaBaxter_iff (R S : A →ₗ[K] A)
    (ω₁T ω₂T : A ⊗[K] A →ₗ[K] A) :
    IsTensorDoubleCurvedRotaBaxter R S ω₁T ω₂T ↔
      (∀ a b : A, R a * R b = R (R a * b + a * S b) + ω₁T (a ⊗ₜ[K] b)) ∧
        (∀ a b : A, S a * S b = S (R a * b + a * S b) + ω₂T (a ⊗ₜ[K] b)) := Iff.rfl

theorem isTensorDoubleCurvedRotaBaxter_lift_iff (R S : A →ₗ[K] A) (ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A) :
    IsTensorDoubleCurvedRotaBaxter R S (TensorProduct.lift ω₁) (TensorProduct.lift ω₂) ↔
      IsDoubleCurvedRotaBaxter R S ω₁ ω₂ := by
  simp only [isTensorDoubleCurvedRotaBaxter_iff, isDoubleCurvedRotaBaxter_iff,
    TensorProduct.lift.tmul]
end Predicates

/-- Bundled double curved Rota–Baxter algebra $(A, R, S, \omega_1, \omega_2)$. -/
@[ext] structure DoubleCurvedRotaBaxterAlgebra (K A : Type*) [CommSemiring K]
    [NonUnitalSemiring A] [Module K A] where
  /-- Left linear operator $R : A \to_K A$. -/
  opLeft : A →ₗ[K] A
  /-- Right linear operator $S : A \to_K A$. -/
  opRight : A →ₗ[K] A
  /-- First bilinear curvature $\omega_1 : A \to_K A \to_K A$. -/
  curvLeft : A →ₗ[K] A →ₗ[K] A
  /-- Second bilinear curvature $\omega_2 : A \to_K A \to_K A$. -/
  curvRight : A →ₗ[K] A →ₗ[K] A
  /-- First double curved identity $R(a) R(b) = R(R(a) b + a S(b)) + \omega_1(a, b)$. -/
  opLeft_mul_opLeft' :
    ∀ a b : A, opLeft a * opLeft b = opLeft (opLeft a * b + a * opRight b) + curvLeft a b
  /-- Second double curved identity $S(a) S(b) = S(R(a) b + a S(b)) + \omega_2(a, b)$. -/
  opRight_mul_opRight' :
    ∀ a b : A, opRight a * opRight b = opRight (opLeft a * b + a * opRight b) + curvRight a b

namespace DoubleCurvedRotaBaxterAlgebra
variable {K A : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
theorem isDoubleCurvedRotaBaxter (D : DoubleCurvedRotaBaxterAlgebra K A) :
    IsDoubleCurvedRotaBaxter D.opLeft D.opRight D.curvLeft D.curvRight :=
  ⟨D.opLeft_mul_opLeft', D.opRight_mul_opRight'⟩
/-- Bundle $(R, S, \omega_1, \omega_2)$ satisfying `IsDoubleCurvedRotaBaxter`. -/
def ofIsDoubleCurvedRotaBaxter (R S : A →ₗ[K] A) (ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A)
    (h : IsDoubleCurvedRotaBaxter R S ω₁ ω₂) : DoubleCurvedRotaBaxterAlgebra K A :=
  ⟨R, S, ω₁, ω₂, h.1, h.2⟩
lemma ofIsDoubleCurvedRotaBaxter_def (R S : A →ₗ[K] A) (ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A)
    (h : IsDoubleCurvedRotaBaxter R S ω₁ ω₂) :
    ofIsDoubleCurvedRotaBaxter R S ω₁ ω₂ h = ⟨R, S, ω₁, ω₂, h.1, h.2⟩ := rfl
@[simp, grind =] lemma ofIsDoubleCurvedRotaBaxter_opLeft (R S : A →ₗ[K] A)
    (ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A) (h : IsDoubleCurvedRotaBaxter R S ω₁ ω₂) :
    (ofIsDoubleCurvedRotaBaxter R S ω₁ ω₂ h).opLeft = R := rfl
@[simp, grind =] lemma ofIsDoubleCurvedRotaBaxter_opRight (R S : A →ₗ[K] A)
    (ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A) (h : IsDoubleCurvedRotaBaxter R S ω₁ ω₂) :
    (ofIsDoubleCurvedRotaBaxter R S ω₁ ω₂ h).opRight = S := rfl
@[simp, grind =] lemma ofIsDoubleCurvedRotaBaxter_curvLeft (R S : A →ₗ[K] A)
    (ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A) (h : IsDoubleCurvedRotaBaxter R S ω₁ ω₂) :
    (ofIsDoubleCurvedRotaBaxter R S ω₁ ω₂ h).curvLeft = ω₁ := rfl
@[simp, grind =] lemma ofIsDoubleCurvedRotaBaxter_curvRight (R S : A →ₗ[K] A)
    (ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A) (h : IsDoubleCurvedRotaBaxter R S ω₁ ω₂) :
    (ofIsDoubleCurvedRotaBaxter R S ω₁ ω₂ h).curvRight = ω₂ := rfl
/-- Trivial zero double curved Rota–Baxter algebra. -/
instance instZero : Zero (DoubleCurvedRotaBaxterAlgebra K A) :=
  ⟨ofIsDoubleCurvedRotaBaxter 0 0 0 0 isDoubleCurvedRotaBaxter_zero⟩
/-- Default `Inhabited` instance via the zero double curved Rota–Baxter algebra. -/
instance instInhabited : Inhabited (DoubleCurvedRotaBaxterAlgebra K A) := ⟨0⟩
end DoubleCurvedRotaBaxterAlgebra

variable {K A : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Induced deformed product $a \ast b = R(a) b + a S(b)$ associated to $R, S : A \to_K A$. -/
def doubleCurvedMul (R S : A →ₗ[K] A) : A →ₗ[K] A →ₗ[K] A :=
  (LinearMap.mul K A).comp R + (LinearMap.mul K A).compl₂ S
lemma doubleCurvedMul_def (R S : A →ₗ[K] A) :
    doubleCurvedMul R S = (LinearMap.mul K A).comp R + (LinearMap.mul K A).compl₂ S := rfl
@[simp, grind =] lemma doubleCurvedMul_apply (R S : A →ₗ[K] A) (a b : A) :
    doubleCurvedMul R S a b = R a * b + a * S b := rfl
end DefsAndCor

section DoubleCurvedAssoc
variable {K A : Type*} [CommRing K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- For a double curved Rota–Baxter system $(A, R, S, \omega_1, \omega_2)$,
$a \ast b = R(a) b + a S(b)$ is associative iff $\omega_1(a, b) c = a \omega_2(b, c)$. -/
theorem IsDoubleCurvedRotaBaxter.isAssociative_doubleCurvedMul_iff
    {R S : A →ₗ[K] A} {ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A} (h : IsDoubleCurvedRotaBaxter R S ω₁ ω₂) :
    IsAssociative (doubleCurvedMul R S) ↔ ∀ a b c : A, ω₁ a b * c = a * ω₂ b c := by
  have h₁ : ∀ x y : A, R (R x * y + x * S y) = R x * R y - ω₁ x y := fun x y ↦
    eq_sub_of_add_eq (h.map_mul_fst x y).symm
  have h₂ : ∀ x y : A, S (R x * y + x * S y) = S x * S y - ω₂ x y := fun x y ↦
    eq_sub_of_add_eq (h.map_mul_snd x y).symm
  have hdiff : ∀ a b c : A,
      doubleCurvedMul R S (doubleCurvedMul R S a b) c -
        doubleCurvedMul R S a (doubleCurvedMul R S b c) = a * ω₂ b c - ω₁ a b * c := by
    intro a b c
    simp only [doubleCurvedMul_apply, h₁, h₂, sub_mul, mul_sub, add_mul, mul_add, mul_assoc]; abel
  rw [isAssociative_def]
  refine ⟨fun hass a b c ↦ (sub_eq_zero.mp ?_).symm, fun hcurv a b c ↦ sub_eq_zero.mp ?_⟩
  · rw [← hdiff a b c, hass a b c, sub_self]
  · rw [hdiff a b c, hcurv a b c, sub_self]
end DoubleCurvedAssoc

section Example310
variable {K : Type*} [CommRing K]

/-- First operator $R(e_1) = -c_{1,1}^2 e_2$, $R(e_2) = -e_2$ in the 2D double curved family. -/
def ex310R (c₁₁₂ : K) : CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.linearOfBasis (-c₁₁₂ • CompatTwoDimAlg.e₂ K) (-CompatTwoDimAlg.e₂ K)
/-- Second operator $S(e_1) = 0$, $S(e_2) = (c_{1,1}^2 - c_{1,2}^2) e_2$ in the 2D family. -/
def ex310S (c₁₁₂ c₁₂₂ : K) : CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.linearOfBasis 0 ((c₁₁₂ - c₁₂₂) • CompatTwoDimAlg.e₂ K)
/-- First bilinear map $\omega_1$ in the 2D double curved Rota–Baxter family. -/
def ex310ω₁ (c₁₁₂ c₁₂₂ b₂₁₁ b₂₂₁ : K) :
    CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.bilinOfBasis
    ((c₁₁₂ * (1 - c₁₁₂)) • CompatTwoDimAlg.e₂ K) ((c₁₂₂ - c₁₁₂) • CompatTwoDimAlg.e₂ K)
    (b₂₁₁ • CompatTwoDimAlg.e₁ K + (1 - c₁₁₂ - b₂₁₁ * c₁₁₂) • CompatTwoDimAlg.e₂ K)
    (b₂₂₁ • CompatTwoDimAlg.e₁ K + (c₁₂₂ - c₁₁₂ - b₂₂₁ * c₁₁₂) • CompatTwoDimAlg.e₂ K)
/-- Second bilinear map $\omega_2$ in the 2D double curved Rota–Baxter family. -/
def ex310ω₂ (c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂ : K) :
    CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K →ₗ[K] CompatTwoDimAlg K :=
  CompatTwoDimAlg.bilinOfBasis
    (c₁₁₁ • CompatTwoDimAlg.e₁ K + c₁₁₂ • CompatTwoDimAlg.e₂ K)
    (c₁₂₁ • CompatTwoDimAlg.e₁ K + c₁₂₂ • CompatTwoDimAlg.e₂ K)
    (CompatTwoDimAlg.e₁ K + CompatTwoDimAlg.e₂ K) (CompatTwoDimAlg.e₂ K)

lemma ex310R_e₁ (c₁₁₂ : K) :
    ex310R c₁₁₂ (CompatTwoDimAlg.e₁ K) = -c₁₁₂ • CompatTwoDimAlg.e₂ K := by ext <;> simp [ex310R]
lemma ex310R_e₂ (c₁₁₂ : K) :
    ex310R c₁₁₂ (CompatTwoDimAlg.e₂ K) = -CompatTwoDimAlg.e₂ K := by ext <;> simp [ex310R]
lemma ex310S_e₁ (c₁₁₂ c₁₂₂ : K) : ex310S c₁₁₂ c₁₂₂ (CompatTwoDimAlg.e₁ K) = 0 := by
  ext <;> simp [ex310S]
lemma ex310S_e₂ (c₁₁₂ c₁₂₂ : K) :
    ex310S c₁₁₂ c₁₂₂ (CompatTwoDimAlg.e₂ K) = (c₁₁₂ - c₁₂₂) • CompatTwoDimAlg.e₂ K := by
  ext <;> simp [ex310S]
lemma ex310ω₂_e₂_e₁ (c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂ : K) :
    ex310ω₂ c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂ (CompatTwoDimAlg.e₂ K) (CompatTwoDimAlg.e₁ K) =
      CompatTwoDimAlg.e₁ K + CompatTwoDimAlg.e₂ K := by ext <;> simp [ex310ω₂]

/-- Under the projected curvatures $R \circ \omega_1$ and $S \circ \omega_2$,
$(A, R, S, R \circ \omega_1, S \circ \omega_2)$ forms a double curved Rota–Baxter system. -/
theorem isDoubleCurvedRotaBaxter_ex310_comp (c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂ b₂₁₁ b₂₂₁ : K) :
    IsDoubleCurvedRotaBaxter (ex310R c₁₁₂) (ex310S c₁₁₂ c₁₂₂)
      ((ex310ω₁ c₁₁₂ c₁₂₂ b₂₁₁ b₂₂₁).compr₂ (ex310R c₁₁₂))
      ((ex310ω₂ c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂).compr₂ (ex310S c₁₁₂ c₁₂₂)) := by
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩ <;>
    ext <;> simp [ex310R, ex310S, ex310ω₁, ex310ω₂] <;> ring

/-- Bundled `DoubleCurvedRotaBaxterAlgebra` realizing the 2D parametrized family. -/
def ex310DoubleCurvedAlgebra (c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂ b₂₁₁ b₂₂₁ : K) :
    DoubleCurvedRotaBaxterAlgebra K (CompatTwoDimAlg K) :=
  DoubleCurvedRotaBaxterAlgebra.ofIsDoubleCurvedRotaBaxter (ex310R c₁₁₂) (ex310S c₁₁₂ c₁₂₂)
    ((ex310ω₁ c₁₁₂ c₁₂₂ b₂₁₁ b₂₂₁).compr₂ (ex310R c₁₁₂))
    ((ex310ω₂ c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂).compr₂ (ex310S c₁₁₂ c₁₂₂))
    (isDoubleCurvedRotaBaxter_ex310_comp c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂ b₂₁₁ b₂₂₁)

theorem ex310DoubleCurvedAlgebra_isDoubleCurved (c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂ b₂₁₁ b₂₂₁ : K) :
    IsDoubleCurvedRotaBaxter
      (ex310DoubleCurvedAlgebra c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂ b₂₁₁ b₂₂₁).opLeft
      (ex310DoubleCurvedAlgebra c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂ b₂₁₁ b₂₂₁).opRight
      (ex310DoubleCurvedAlgebra c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂ b₂₁₁ b₂₂₁).curvLeft
      (ex310DoubleCurvedAlgebra c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂ b₂₁₁ b₂₂₁).curvRight :=
  (ex310DoubleCurvedAlgebra c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂ b₂₁₁ b₂₂₁).isDoubleCurvedRotaBaxter

/-- Over any nontrivial commutative ring $K$, the unprojected maps fail `IsDoubleCurvedRotaBaxter`
at $(e_2, e_1)$. -/
theorem not_isDoubleCurvedRotaBaxter_ex310_raw [Nontrivial K]
    (c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂ b₂₁₁ b₂₂₁ : K) :
    ¬ IsDoubleCurvedRotaBaxter (ex310R c₁₁₂) (ex310S c₁₁₂ c₁₂₂)
      (ex310ω₁ c₁₁₂ c₁₂₂ b₂₁₁ b₂₂₁) (ex310ω₂ c₁₁₁ c₁₁₂ c₁₂₁ c₁₂₂) := by
  intro h
  have hs := congrArg CompatTwoDimAlg.fst
    (h.map_mul_snd (CompatTwoDimAlg.e₂ K) (CompatTwoDimAlg.e₁ K))
  simp only [CompatTwoDimAlg.mul_fst, CompatTwoDimAlg.add_fst, ex310R_e₂, ex310ω₂_e₂_e₁,
    CompatTwoDimAlg.smul_fst, CompatTwoDimAlg.e₂_fst, CompatTwoDimAlg.e₁_fst, mul_zero,
    add_zero, CompatTwoDimAlg.zero_fst, ex310S, CompatTwoDimAlg.linearOfBasis_apply,
    zero_add] at hs
  exact zero_ne_one hs
end Example310

end DoubleCurvedRotaBaxter

/-! ### 5. Double Curved Weak Pseudotwistors -/

section WeakPseudotwistors

section TwistorMaps
variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

/-- Pseudotwistor map $T(a \otimes b) = R(a) \otimes b + a \otimes S(b)$. -/
def rbTwistor (R S : A →ₗ[K] A) : A ⊗[K] A →ₗ[K] A ⊗[K] A :=
  TensorProduct.map R LinearMap.id + TensorProduct.map LinearMap.id S
lemma rbTwistor_def (R S : A →ₗ[K] A) :
    rbTwistor R S = TensorProduct.map R LinearMap.id + TensorProduct.map LinearMap.id S := rfl
@[simp, grind =] lemma rbTwistor_tmul (R S : A →ₗ[K] A) (a b : A) :
    rbTwistor R S (a ⊗ₜ[K] b) = R a ⊗ₜ[K] b + a ⊗ₜ[K] S b := rfl

/-- Weak companion $\mathcal{T}(a \otimes b \otimes c) =
R(a) \otimes R(b) \otimes c + R(a) \otimes b \otimes S(c) + a \otimes S(b) \otimes S(c)$. -/
def rbWeakCompanion (R S : A →ₗ[K] A) : (A ⊗[K] A) ⊗[K] A →ₗ[K] (A ⊗[K] A) ⊗[K] A :=
  TensorProduct.map (TensorProduct.map R R) LinearMap.id +
    TensorProduct.map (TensorProduct.map R LinearMap.id) S +
    TensorProduct.map (TensorProduct.map LinearMap.id S) S
lemma rbWeakCompanion_def (R S : A →ₗ[K] A) :
    rbWeakCompanion R S = TensorProduct.map (TensorProduct.map R R) LinearMap.id +
      TensorProduct.map (TensorProduct.map R LinearMap.id) S +
      TensorProduct.map (TensorProduct.map LinearMap.id S) S := rfl
@[simp, grind =] lemma rbWeakCompanion_tmul (R S : A →ₗ[K] A) (a b c : A) :
    rbWeakCompanion R S ((a ⊗ₜ[K] b) ⊗ₜ[K] c) =
      (R a ⊗ₜ[K] R b) ⊗ₜ[K] c + (R a ⊗ₜ[K] b) ⊗ₜ[K] S c + (a ⊗ₜ[K] S b) ⊗ₜ[K] S c := rfl
end TwistorMaps

section PseudotwistorTheory
variable {K A : Type*} [CommRing K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

variable (K A) in
/-- Multiplication on $A$ lifted to the tensor square $\mu_T : A \otimes_K A \to_K A$. -/
def mulTensor : A ⊗[K] A →ₗ[K] A := TensorProduct.lift (LinearMap.mul K A)
@[simp, grind =] lemma mulTensor_tmul (a b : A) : mulTensor K A (a ⊗ₜ[K] b) = a * b := rfl

lemma mulTensor_assoc :
    mulTensor K A ∘ₗ TensorProduct.map (mulTensor K A) LinearMap.id =
      mulTensor K A ∘ₗ TensorProduct.map LinearMap.id (mulTensor K A) ∘ₗ
        (TensorProduct.assoc K A A A).toLinearMap := by
  refine TensorProduct.ext_threefold fun a b c ↦ ?_
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, mulTensor_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.assoc_tmul, mul_assoc]

/-- Predicate asserting that $T : A \otimes_K A \to_K A \otimes_K A$ is a double curved weak
pseudotwistor with explicit companion $\mathcal{T}$ and curvatures $\omega_{1T}, \omega_{2T}$. -/
def IsDoubleCurvedWeakPseudotwistorWith
    (T : A ⊗[K] A →ₗ[K] A ⊗[K] A) (compT : (A ⊗[K] A) ⊗[K] A →ₗ[K] (A ⊗[K] A) ⊗[K] A)
    (ω₁T ω₂T : A ⊗[K] A →ₗ[K] A) : Prop :=
  (T ∘ₗ (TensorProduct.map LinearMap.id (mulTensor K A) ∘ₗ
        (TensorProduct.assoc K A A A).toLinearMap) ∘ₗ
      ((TensorProduct.assoc K A A A).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id T ∘ₗ (TensorProduct.assoc K A A A).toLinearMap) =
      (TensorProduct.map LinearMap.id (mulTensor K A) ∘ₗ
        (TensorProduct.assoc K A A A).toLinearMap) ∘ₗ compT -
        TensorProduct.map LinearMap.id ω₂T ∘ₗ (TensorProduct.assoc K A A A).toLinearMap) ∧
    (T ∘ₗ TensorProduct.map (mulTensor K A) LinearMap.id ∘ₗ TensorProduct.map T LinearMap.id =
      TensorProduct.map (mulTensor K A) LinearMap.id ∘ₗ compT -
        TensorProduct.map ω₁T LinearMap.id) ∧
    (mulTensor K A ∘ₗ TensorProduct.map LinearMap.id ω₂T ∘ₗ
        (TensorProduct.assoc K A A A).toLinearMap =
      mulTensor K A ∘ₗ TensorProduct.map ω₁T LinearMap.id)

lemma isDoubleCurvedWeakPseudotwistorWith_def
    (T : A ⊗[K] A →ₗ[K] A ⊗[K] A) (compT : (A ⊗[K] A) ⊗[K] A →ₗ[K] (A ⊗[K] A) ⊗[K] A)
    (ω₁T ω₂T : A ⊗[K] A →ₗ[K] A) :
    IsDoubleCurvedWeakPseudotwistorWith T compT ω₁T ω₂T =
      ((T ∘ₗ (TensorProduct.map LinearMap.id (mulTensor K A) ∘ₗ
            (TensorProduct.assoc K A A A).toLinearMap) ∘ₗ
          ((TensorProduct.assoc K A A A).symm.toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id T ∘ₗ (TensorProduct.assoc K A A A).toLinearMap) =
          (TensorProduct.map LinearMap.id (mulTensor K A) ∘ₗ
            (TensorProduct.assoc K A A A).toLinearMap) ∘ₗ compT -
            TensorProduct.map LinearMap.id ω₂T ∘ₗ (TensorProduct.assoc K A A A).toLinearMap) ∧
        (T ∘ₗ TensorProduct.map (mulTensor K A) LinearMap.id ∘ₗ TensorProduct.map T LinearMap.id =
          TensorProduct.map (mulTensor K A) LinearMap.id ∘ₗ compT -
            TensorProduct.map ω₁T LinearMap.id) ∧
        (mulTensor K A ∘ₗ TensorProduct.map LinearMap.id ω₂T ∘ₗ
            (TensorProduct.assoc K A A A).toLinearMap =
          mulTensor K A ∘ₗ TensorProduct.map ω₁T LinearMap.id)) := rfl

/-- Existential predicate asserting $T$ is a double curved weak pseudotwistor. -/
def IsDoubleCurvedWeakPseudotwistor (T : A ⊗[K] A →ₗ[K] A ⊗[K] A) : Prop :=
  ∃ compT ω₁T ω₂T, IsDoubleCurvedWeakPseudotwistorWith T compT ω₁T ω₂T
lemma isDoubleCurvedWeakPseudotwistor_def (T : A ⊗[K] A →ₗ[K] A ⊗[K] A) :
    IsDoubleCurvedWeakPseudotwistor T =
      ∃ compT ω₁T ω₂T, IsDoubleCurvedWeakPseudotwistorWith T compT ω₁T ω₂T := rfl
@[simp, grind =] lemma isDoubleCurvedWeakPseudotwistor_iff (T : A ⊗[K] A →ₗ[K] A ⊗[K] A) :
    IsDoubleCurvedWeakPseudotwistor T ↔
      ∃ compT ω₁T ω₂T, IsDoubleCurvedWeakPseudotwistorWith T compT ω₁T ω₂T := Iff.rfl

/-- Bilinear multiplication $\mu \circ T$ on $A$ induced by $T : A \otimes_K A \to_K A \otimes_K A$.
-/
def pseudotwistorMul (T : A ⊗[K] A →ₗ[K] A ⊗[K] A) : A →ₗ[K] A →ₗ[K] A :=
  LinearMap.mk₂ K (fun a b ↦ mulTensor K A (T (a ⊗ₜ[K] b)))
    (fun _ _ _ ↦ by simp only [TensorProduct.add_tmul, map_add])
    (fun _ _ _ ↦ by simp only [← TensorProduct.smul_tmul', map_smul])
    (fun _ _ _ ↦ by simp only [TensorProduct.tmul_add, map_add])
    (fun _ _ _ ↦ by simp only [TensorProduct.tmul_smul, map_smul])
lemma pseudotwistorMul_def (T : A ⊗[K] A →ₗ[K] A ⊗[K] A) :
    pseudotwistorMul T = LinearMap.mk₂ K (fun a b ↦ mulTensor K A (T (a ⊗ₜ[K] b)))
      (fun _ _ _ ↦ by simp only [TensorProduct.add_tmul, map_add])
      (fun _ _ _ ↦ by simp only [← TensorProduct.smul_tmul', map_smul])
      (fun _ _ _ ↦ by simp only [TensorProduct.tmul_add, map_add])
      (fun _ _ _ ↦ by simp only [TensorProduct.tmul_smul, map_smul]) := rfl
@[simp, grind =] lemma pseudotwistorMul_apply (T : A ⊗[K] A →ₗ[K] A ⊗[K] A) (a b : A) :
    pseudotwistorMul T a b = mulTensor K A (T (a ⊗ₜ[K] b)) := rfl
lemma lift_pseudotwistorMul (T : A ⊗[K] A →ₗ[K] A ⊗[K] A) :
    TensorProduct.lift (pseudotwistorMul T) = mulTensor K A ∘ₗ T :=
  TensorProduct.ext' fun _ _ ↦ rfl

private lemma comp_id_tensor_mul_comp_T (T : A ⊗[K] A →ₗ[K] A ⊗[K] A) :
    TensorProduct.map (LinearMap.id : A →ₗ[K] A) (mulTensor K A) ∘ₗ
        (TensorProduct.assoc K A A A).toLinearMap ∘ₗ
        (TensorProduct.assoc K A A A).symm.toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.id : A →ₗ[K] A) T ∘ₗ
        (TensorProduct.assoc K A A A).toLinearMap =
      TensorProduct.map (LinearMap.id : A →ₗ[K] A) (mulTensor K A ∘ₗ T) ∘ₗ
        (TensorProduct.assoc K A A A).toLinearMap := by
  refine TensorProduct.ext_threefold fun a b c ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]

private lemma map_mul_comp_map_T (T : A ⊗[K] A →ₗ[K] A ⊗[K] A) :
    TensorProduct.map (mulTensor K A) (LinearMap.id : A →ₗ[K] A) ∘ₗ
        TensorProduct.map T (LinearMap.id : A →ₗ[K] A) =
      TensorProduct.map (mulTensor K A ∘ₗ T) (LinearMap.id : A →ₗ[K] A) := by
  rw [← TensorProduct.map_comp, LinearMap.id_comp]

/-- Tensor-level associativity of $\mu_T \circ T$ for a double curved weak pseudotwistor. -/
theorem IsDoubleCurvedWeakPseudotwistorWith.tensorMul_assoc
    {T : A ⊗[K] A →ₗ[K] A ⊗[K] A} {compT : (A ⊗[K] A) ⊗[K] A →ₗ[K] (A ⊗[K] A) ⊗[K] A}
    {ω₁T ω₂T : A ⊗[K] A →ₗ[K] A} (h : IsDoubleCurvedWeakPseudotwistorWith T compT ω₁T ω₂T) :
    (mulTensor K A ∘ₗ T) ∘ₗ TensorProduct.map (mulTensor K A ∘ₗ T) LinearMap.id =
      (mulTensor K A ∘ₗ T) ∘ₗ TensorProduct.map LinearMap.id (mulTensor K A ∘ₗ T) ∘ₗ
        (TensorProduct.assoc K A A A).toLinearMap := by
  rcases h with ⟨hleft, hright, hcurv⟩
  calc
    (mulTensor K A ∘ₗ T) ∘ₗ TensorProduct.map (mulTensor K A ∘ₗ T) LinearMap.id
        = mulTensor K A ∘ₗ (T ∘ₗ TensorProduct.map (mulTensor K A) LinearMap.id ∘ₗ
            TensorProduct.map T LinearMap.id) := by
          rw [← map_mul_comp_map_T]; simp only [LinearMap.comp_assoc]
    _ = (mulTensor K A ∘ₗ TensorProduct.map (mulTensor K A) LinearMap.id) ∘ₗ compT -
          mulTensor K A ∘ₗ TensorProduct.map ω₁T LinearMap.id := by
          rw [hright]; simp only [LinearMap.comp_sub, LinearMap.comp_assoc]
    _ = mulTensor K A ∘ₗ ((TensorProduct.map LinearMap.id (mulTensor K A) ∘ₗ
              (TensorProduct.assoc K A A A).toLinearMap) ∘ₗ compT -
            TensorProduct.map LinearMap.id ω₂T ∘ₗ (TensorProduct.assoc K A A A).toLinearMap) := by
          rw [mulTensor_assoc, ← hcurv]; simp only [LinearMap.comp_sub, LinearMap.comp_assoc]
    _ = (mulTensor K A ∘ₗ T) ∘ₗ TensorProduct.map LinearMap.id (mulTensor K A ∘ₗ T) ∘ₗ
          (TensorProduct.assoc K A A A).toLinearMap := by
          rw [← hleft]; simp only [LinearMap.comp_assoc, comp_id_tensor_mul_comp_T]

theorem IsDoubleCurvedWeakPseudotwistorWith.isAssociative_pseudotwistorMul
    {T : A ⊗[K] A →ₗ[K] A ⊗[K] A} {compT : (A ⊗[K] A) ⊗[K] A →ₗ[K] (A ⊗[K] A) ⊗[K] A}
    {ω₁T ω₂T : A ⊗[K] A →ₗ[K] A} (h : IsDoubleCurvedWeakPseudotwistorWith T compT ω₁T ω₂T) :
    IsAssociative (pseudotwistorMul T) := by
  intro a b c
  have hass := LinearMap.congr_fun h.tensorMul_assoc ((a ⊗ₜ[K] b) ⊗ₜ[K] c)
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.assoc_tmul, pseudotwistorMul_apply] using hass

theorem IsDoubleCurvedWeakPseudotwistor.isAssociative_pseudotwistorMul
    {T : A ⊗[K] A →ₗ[K] A ⊗[K] A} (h : IsDoubleCurvedWeakPseudotwistor T) :
    IsAssociative (pseudotwistorMul T) := by
  rcases h with ⟨compT, ω₁T, ω₂T, hw⟩; exact hw.isAssociative_pseudotwistorMul

theorem pseudotwistorMul_rbTwistor (R S : A →ₗ[K] A) :
    pseudotwistorMul (rbTwistor R S) = doubleCurvedMul R S := by
  ext a b
  simp only [pseudotwistorMul_apply, rbTwistor_tmul, map_add, mulTensor_tmul, doubleCurvedMul_apply]

/-- Every double curved Rota–Baxter system $(A, R, S, \omega_1, \omega_2)$ satisfying
$\omega_1(a, b) c = a \omega_2(b, c)$ defines a double curved weak pseudotwistor `rbTwistor R S`.
-/
theorem IsDoubleCurvedRotaBaxter.isDoubleCurvedWeakPseudotwistorWith
    {R S : A →ₗ[K] A} {ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A}
    (hRB : IsDoubleCurvedRotaBaxter R S ω₁ ω₂) (hcurv : ∀ a b c : A, ω₁ a b * c = a * ω₂ b c) :
    IsDoubleCurvedWeakPseudotwistorWith (rbTwistor R S) (rbWeakCompanion R S)
      (TensorProduct.lift ω₁) (TensorProduct.lift ω₂) := by
  refine ⟨TensorProduct.ext_threefold fun a b c ↦ ?_,
    TensorProduct.ext_threefold fun a b c ↦ ?_, TensorProduct.ext_threefold fun a b c ↦ ?_⟩
  · have hs : S (R b * c) + S (b * S c) = S b * S c - ω₂ b c := by
      rw [← map_add]; exact eq_sub_of_add_eq (hRB.map_mul_snd b c).symm
    have hS : a ⊗ₜ[K] S (R b * c) + a ⊗ₜ[K] S (b * S c) =
        a ⊗ₜ[K] (S b * S c) - a ⊗ₜ[K] ω₂ b c := by
      rw [← TensorProduct.tmul_add, hs, TensorProduct.tmul_sub]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply, rbTwistor_tmul,
      LinearEquiv.apply_symm_apply, TensorProduct.tmul_add, map_add, mulTensor_tmul,
      rbWeakCompanion_tmul, TensorProduct.lift.tmul]
    rw [add_add_add_comm, hS]; abel
  · have hr : R (R a * b) + R (a * S b) = R a * R b - ω₁ a b := by
      rw [← map_add]; exact eq_sub_of_add_eq (hRB.map_mul_fst a b).symm
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, rbTwistor_tmul, map_add, mulTensor_tmul, rbWeakCompanion_tmul,
      TensorProduct.lift.tmul]
    rw [hr, TensorProduct.sub_tmul, TensorProduct.add_tmul]; abel
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lift.tmul, mulTensor_tmul]
    exact (hcurv a b c).symm

theorem IsDoubleCurvedRotaBaxter.isDoubleCurvedWeakPseudotwistor
    {R S : A →ₗ[K] A} {ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A}
    (hRB : IsDoubleCurvedRotaBaxter R S ω₁ ω₂) (hcurv : ∀ a b c : A, ω₁ a b * c = a * ω₂ b c) :
    IsDoubleCurvedWeakPseudotwistor (rbTwistor R S) :=
  ⟨rbWeakCompanion R S, TensorProduct.lift ω₁, TensorProduct.lift ω₂,
    hRB.isDoubleCurvedWeakPseudotwistorWith hcurv⟩

end PseudotwistorTheory

end WeakPseudotwistors

/-! ### 6. Double Curved Pre-Lie Criterion and Counterexamples -/

section DoubleCurvedPreLie

section PreLieCriterion
variable {K A : Type*} [CommRing K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Induced pre-Lie candidate $a \circ b = R(a) b - b S(a)$. -/
def doubleCurvedPreLieOp (R S : A →ₗ[K] A) : A →ₗ[K] A →ₗ[K] A :=
  (LinearMap.mul K A).comp R - (LinearMap.mul K A).flip.comp S
lemma doubleCurvedPreLieOp_def (R S : A →ₗ[K] A) :
    doubleCurvedPreLieOp R S = (LinearMap.mul K A).comp R - (LinearMap.mul K A).flip.comp S := rfl
@[simp, grind =] lemma doubleCurvedPreLieOp_apply (R S : A →ₗ[K] A) (a b : A) :
    doubleCurvedPreLieOp R S a b = R a * b - b * S a := rfl

/-- Exact associator-symmetry defect of `doubleCurvedPreLieOp R S`. -/
theorem IsDoubleCurvedRotaBaxter.mulAssociator_sub_swap_doubleCurvedPreLieOp
    {R S : A →ₗ[K] A} {ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A}
    (h : IsDoubleCurvedRotaBaxter R S ω₁ ω₂) (x y z : A) :
    mulAssociator (doubleCurvedPreLieOp R S) x y z -
        mulAssociator (doubleCurvedPreLieOp R S) y x z =
      (ω₁ y x - ω₁ x y) * z + z * (ω₂ x y - ω₂ y x) := by
  have hR₁ : R (R x * y) + R (x * S y) = R x * R y - ω₁ x y := by
    rw [← map_add]; exact eq_sub_of_add_eq (h.map_mul_fst x y).symm
  have hR₂ : R (R y * x) + R (y * S x) = R y * R x - ω₁ y x := by
    rw [← map_add]; exact eq_sub_of_add_eq (h.map_mul_fst y x).symm
  have hS₁ : S (R x * y) + S (x * S y) = S x * S y - ω₂ x y := by
    rw [← map_add]; exact eq_sub_of_add_eq (h.map_mul_snd x y).symm
  have hS₂ : S (R y * x) + S (y * S x) = S y * S x - ω₂ y x := by
    rw [← map_add]; exact eq_sub_of_add_eq (h.map_mul_snd y x).symm
  have hexpand :
      mulAssociator (doubleCurvedPreLieOp R S) x y z -
          mulAssociator (doubleCurvedPreLieOp R S) y x z =
        ((R (R x * y) + R (x * S y) - R x * R y) -
            (R (R y * x) + R (y * S x) - R y * R x)) * z +
          z * ((S (R y * x) + S (y * S x) - S y * S x) -
            (S (R x * y) + S (x * S y) - S x * S y)) := by
    simp only [mulAssociator_apply, doubleCurvedPreLieOp_apply, map_sub,
      LinearMap.sub_apply, sub_mul, mul_sub, add_mul, mul_add, mul_assoc]; abel
  rw [hexpand, hR₁, hR₂, hS₁, hS₂]; simp only [sub_mul, mul_sub]; abel

/-- Sharp characterization of left-symmetry for `doubleCurvedPreLieOp R S`. -/
theorem IsDoubleCurvedRotaBaxter.isLeftSymmetric_doubleCurvedPreLieOp_iff
    {R S : A →ₗ[K] A} {ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A} (h : IsDoubleCurvedRotaBaxter R S ω₁ ω₂) :
    IsLeftSymmetric (doubleCurvedPreLieOp R S) ↔
      ∀ x y z : A, (ω₁ x y - ω₁ y x) * z = z * (ω₂ x y - ω₂ y x) := by
  rw [isLeftSymmetric_def]
  refine ⟨fun hls x y z ↦ ?_, fun hcurv x y z ↦ ?_⟩
  · have hd := h.mulAssociator_sub_swap_doubleCurvedPreLieOp x y z
    rw [hls x y z, sub_self] at hd
    have hneg : -((ω₁ x y - ω₁ y x) * z) + z * (ω₂ x y - ω₂ y x) = 0 := by
      have : ω₁ y x - ω₁ x y = -(ω₁ x y - ω₁ y x) := by abel
      rw [this, neg_mul] at hd; exact hd.symm
    exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hneg]; abel)
  · apply sub_eq_zero.mp
    rw [h.mulAssociator_sub_swap_doubleCurvedPreLieOp x y z]
    have : (ω₁ y x - ω₁ x y) * z = -(z * (ω₂ x y - ω₂ y x)) := by
      rw [← hcurv x y z, ← neg_mul]; congr 1; abel
    rw [this, neg_add_cancel]

/-- `LeftPreLieRing` structure induced on `BilinAlg (doubleCurvedPreLieOp R S)`. -/
@[instance_reducible]
def IsDoubleCurvedRotaBaxter.doubleCurvedPreLieRing
    {R S : A →ₗ[K] A} {ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A} (h : IsDoubleCurvedRotaBaxter R S ω₁ ω₂)
    (hcurv : ∀ x y z : A, (ω₁ x y - ω₁ y x) * z = z * (ω₂ x y - ω₂ y x)) :
    LeftPreLieRing (BilinAlg (doubleCurvedPreLieOp R S)) :=
  BilinAlg.leftPreLieRing (h.isLeftSymmetric_doubleCurvedPreLieOp_iff.mpr hcurv)

/-- `LeftPreLieAlgebra` structure over $K$ induced on `BilinAlg (doubleCurvedPreLieOp R S)`. -/
@[instance_reducible]
def IsDoubleCurvedRotaBaxter.doubleCurvedPreLieAlgebra
    {R S : A →ₗ[K] A} {ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A} (h : IsDoubleCurvedRotaBaxter R S ω₁ ω₂)
    (hcurv : ∀ x y z : A, (ω₁ x y - ω₁ y x) * z = z * (ω₂ x y - ω₂ y x)) :
    @LeftPreLieAlgebra K _ (BilinAlg (doubleCurvedPreLieOp R S))
      (h.doubleCurvedPreLieRing hcurv) :=
  BilinAlg.leftPreLieAlgebra (h.isLeftSymmetric_doubleCurvedPreLieOp_iff.mpr hcurv)

/-- In the single-curvature case ($\omega_1 = \omega_2$), `doubleCurvedPreLieOp R S` is
left-symmetric iff $\omega_1(a, b) - \omega_2(b, a) \in Z(A)$ for all $a, b \in A$. -/
theorem IsDoubleCurvedRotaBaxter.isLeftSymmetric_doubleCurvedPreLieOp_iff_center_of_eq
    {R S : A →ₗ[K] A} {ω₁ ω₂ : A →ₗ[K] A →ₗ[K] A} (h : IsDoubleCurvedRotaBaxter R S ω₁ ω₂)
    (heq : ω₁ = ω₂) :
    IsLeftSymmetric (doubleCurvedPreLieOp R S) ↔
      ∀ a b : A, ω₁ a b - ω₂ b a ∈ Set.center A := by
  subst heq; rw [h.isLeftSymmetric_doubleCurvedPreLieOp_iff]
  refine ⟨fun hcomm a b ↦ ?_, fun hcent x y z ↦ ((hcent x y).comm z).eq⟩
  rw [Set.mem_center_iff, isMulCentral_iff]
  exact ⟨fun z ↦ by rw [commute_iff_eq]; exact hcomm a b z,
    fun b' c' ↦ (mul_assoc _ b' c').symm, fun a' b' ↦ mul_assoc a' b' _⟩
end PreLieCriterion

section Counterexamples
variable (K : Type*) [Field K]

/-- Left operator $R(x_1, x_2) = (x_1 + x_2, 0)$ on $K \times K$ for the reverse-direction
counterexample. -/
def ceLeftR : (K × K) →ₗ[K] (K × K) where
  toFun x := (x.1 + x.2, 0)
  map_add' _ _ := by ext <;> simp; ring
  map_smul' _ _ := by ext <;> simp; ring
/-- Zero right operator $S = 0$ on $K \times K$ for the reverse-direction counterexample. -/
def ceLeftS : (K × K) →ₗ[K] (K × K) := 0
/-- First curvature $\omega_1(x, y) = ((x_1 + x_2) y_2, 0)$ on $K \times K$. -/
def ceLeftω₁ : (K × K) →ₗ[K] (K × K) →ₗ[K] (K × K) :=
  LinearMap.mk₂ K (fun x y : K × K ↦ ((x.1 + x.2) * y.2, (0 : K)))
    (fun _ _ _ ↦ by ext <;> simp; ring) (fun _ _ _ ↦ by ext <;> simp; ring)
    (fun _ _ _ ↦ by ext <;> simp; ring) (fun _ _ _ ↦ by ext <;> simp; ring)
/-- Zero second curvature $\omega_2 = 0$ on $K \times K$. -/
def ceLeftω₂ : (K × K) →ₗ[K] (K × K) →ₗ[K] (K × K) := 0

lemma isDoubleCurvedRotaBaxter_ceLeft :
    IsDoubleCurvedRotaBaxter (ceLeftR K) (ceLeftS K) (ceLeftω₁ K) (ceLeftω₂ K) := by
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩ <;> ext <;> simp [ceLeftR, ceLeftS, ceLeftω₁, ceLeftω₂]; ring

theorem ceLeft_curv_mem_center (a b : K × K) :
    ceLeftω₁ K a b - ceLeftω₂ K b a ∈ Set.center (K × K) := by
  rw [Set.mem_center_iff, isMulCentral_iff]
  exact ⟨fun z ↦ by rw [commute_iff_eq]; exact mul_comm _ z,
    fun b' c' ↦ (mul_assoc _ b' c').symm, fun a' b' ↦ mul_assoc a' b' _⟩

/-- Over any field $K$, the $K \times K$ system has $\omega_1(a, b) - \omega_2(b, a) \in Z$ yet
`doubleCurvedPreLieOp` is not left-symmetric. -/
theorem not_isLeftSymmetric_ceLeft :
    ¬ IsLeftSymmetric (doubleCurvedPreLieOp (ceLeftR K) (ceLeftS K)) := by
  rw [(isDoubleCurvedRotaBaxter_ceLeft K).isLeftSymmetric_doubleCurvedPreLieOp_iff]
  intro h
  have h1 := congrArg Prod.fst (h (1, 0) (0, 1) (1, 0))
  simp only [ceLeftω₁, ceLeftω₂, LinearMap.mk₂_apply, LinearMap.zero_apply, sub_zero,
    Prod.fst_mul, Prod.fst_zero, mul_zero] at h1
  norm_num at h1

/-- Scalar multiple $a E_{1,1}$ of the $(1, 1)$ matrix unit in $M_2(K)$. -/
def matUnit11 (a : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then a else 0
private def matUnit01 (a : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then a else 0
private lemma matUnit11_mul_matUnit11 (a b : K) :
    matUnit11 K a * matUnit11 K b = matUnit11 K (a * b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, matUnit11]
private lemma matUnit11_mul_zero_entry (a : K) (Y : Matrix (Fin 2) (Fin 2) K) :
    (matUnit11 K a * Y) 0 1 = 0 := by simp [Matrix.mul_apply, matUnit11]

/-- Left operator $R(X) = X_{0,1} E_{1,1}$ on $M_2(K)$ for the forward-direction counterexample. -/
def ceRightR : Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K where
  toFun X := matUnit11 K (X 0 1)
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp [matUnit11]
  map_smul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp [matUnit11]
/-- Zero right operator $S = 0$ on $M_2(K)$ for the forward-direction counterexample. -/
def ceRightS : Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K := 0
/-- Symmetric non-central first curvature $\omega_1(X, Y) = X_{0,1} Y_{0,1} E_{1,1}$ on $M_2(K)$. -/
def ceRightω₁ :
    Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
  LinearMap.mk₂ K (fun X Y ↦ matUnit11 K (X 0 1 * Y 0 1))
    (fun _ _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [matUnit11, add_mul])
    (fun _ _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [matUnit11, mul_assoc])
    (fun _ _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [matUnit11, mul_add])
    (fun _ _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [matUnit11, mul_left_comm])
/-- Zero second curvature $\omega_2 = 0$ on $M_2(K)$. -/
def ceRightω₂ :
    Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K := 0

lemma isDoubleCurvedRotaBaxter_ceRight :
    IsDoubleCurvedRotaBaxter (ceRightR K) (ceRightS K) (ceRightω₁ K) (ceRightω₂ K) := by
  refine ⟨fun X Y ↦ ?_, fun X Y ↦ ?_⟩
  · simp only [ceRightS, LinearMap.zero_apply, mul_zero, add_zero]
    have hzero : ceRightR K (ceRightR K X * Y) = 0 := by
      change matUnit11 K ((matUnit11 K (X 0 1) * Y) 0 1) = 0
      rw [matUnit11_mul_zero_entry]; ext i j; fin_cases i <;> fin_cases j <;> simp [matUnit11]
    rw [hzero, zero_add]; exact matUnit11_mul_matUnit11 K (X 0 1) (Y 0 1)
  · simp [ceRightS, ceRightω₂]

/-- Over any field $K$, the $M_2(K)$ system induces a left-symmetric `doubleCurvedPreLieOp`. -/
theorem isLeftSymmetric_ceRight :
    IsLeftSymmetric (doubleCurvedPreLieOp (ceRightR K) (ceRightS K)) := by
  rw [(isDoubleCurvedRotaBaxter_ceRight K).isLeftSymmetric_doubleCurvedPreLieOp_iff]
  intro X Y Z
  have hsym : ceRightω₁ K X Y = ceRightω₁ K Y X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ceRightω₁, matUnit11, mul_comm]
  simp only [hsym, sub_self, zero_mul, ceRightω₂, LinearMap.zero_apply, mul_zero]

/-- Over any field $K$, the $M_2(K)$ system has $\omega_1(E_{0,1}, E_{0,1}) -
\omega_2(E_{0,1}, E_{0,1}) = E_{1,1} \notin Z(M_2(K))$ even though `doubleCurvedPreLieOp` is
left-symmetric. -/
theorem not_forall_ceRight_curv_mem_center :
    ¬ ∀ a b : Matrix (Fin 2) (Fin 2) K,
      ceRightω₁ K a b - ceRightω₂ K b a ∈ Set.center (Matrix (Fin 2) (Fin 2) K) := by
  intro h
  have hcomm := ((h (matUnit01 K 1) (matUnit01 K 1)).comm (matUnit01 K 1)).eq
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) hcomm
  simp only [ceRightω₁, ceRightω₂, LinearMap.mk₂_apply, LinearMap.zero_apply, sub_zero,
    matUnit01, matUnit11, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two] at hentry
  norm_num at hentry
end Counterexamples

end DoubleCurvedPreLie

end Papers.arxiv_1710_05232
