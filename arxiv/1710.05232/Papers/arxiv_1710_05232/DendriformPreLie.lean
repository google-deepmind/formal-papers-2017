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

public import Papers.arxiv_1710_05232.ExtendedBimoduleAlgebras

/-!
# (Tri)Dendriform Systems and Induced Associative and Pre-Lie Algebras

Formalization of Section 3.3 of Tianshui Ma, Abdenacer Makhlouf, and Sergei Silvestrov, *Curved
$\mathcal{O}$-operator systems* (`arXiv:1710.05232v2`, *Comm. Algebra* 52(12) (2024), 5186–5202):
dendriform and tridendriform systems, their induced bimodules over the total associative algebra,
constructions from curved, weighted, and uncurved $\mathcal{O}$-operator systems (including the
non-degenerate/faithful converse of Proposition 3.24, the bimodule and homomorphism conclusions of
Corollary 3.25, and the pre-Lie algebras of Corollary 3.26), tridendriform-to-dendriform folding
(Lemma 3.29), and curved pre-Lie algebras with separation witnesses.

## Main declarations

- `IsDendriformBimodule`, `DendriformBimodule`, `DendriformBimodule.toDendriformAlgebra`,
  `DendriformBimodule.toAssocBimodule`: dendriform systems and their induced dendriform algebra and
  total-multiplication bimodule (Definition 3.19, Remark 3.20).
- `curvedDendPrecA`, `curvedDendSuccA`, `curvedDendGtrdot`, `curvedDendLessdot`,
  `isDendriformBimodule_of_isCurvedOOperator`, `curvedDendriformBimodule`,
  `isDendriformBimodule_curved_iff`, `IsWeightedOOperator.isDendriformBimodule`: dendriform systems
  induced by curved and weighted $\mathcal{O}$-operator systems (Theorem 3.21, Remark 3.22,
  Corollary 3.23).
- `IsOOperatorPair.isDendriformBimodule`,
  `isOOperatorPair_of_isDendriformBimodule_of_nonDegenerate`,
  `isOOperatorPair_of_isDendriformBimodule_of_faithful`, `isDendriformBimodule_oOperator_iff`:
  uncurved $\mathcal{O}$-operator dendriform systems and converse under non-degeneracy of $A$ or
  faithfulness of $M$ (Proposition 3.24).
- `IsOOperatorPair.uncurvedDiamond_nonUnitalRing`, `IsOOperatorPair.uncurvedDiamondBimodule`,
  `IsOOperatorPair.fstAlgHom`, `IsOOperatorPair.sndAlgHom`: associative algebra $(M, \star')$,
  $(M, \star')$-bimodule $(A, \diamond_\ell, \diamond_r)$, and algebra homomorphisms $R, S$
  (Corollary 3.25).
- `oOperatorPreLieOp`, `IsOOperatorPair.isLeftSymmetric_oOperatorPreLie`,
  `IsOOperatorPair.oOperatorPreLieRing`, `IsOOperatorPair.oOperatorPreLieAlgebra`: pre-Lie algebra
  induced by an uncurved $\mathcal{O}$-operator system (Corollary 3.26).
- `IsTridendriformBimodule`, `TridendriformBimodule`,
  `TridendriformBimodule.toTridendriformAlgebra`,
  `TridendriformBimodule.toLeftDendriformBimodule`, `curvedTridendLessdot`,
  `isTridendriformBimodule_of_isCurvedOOperator`, `isTridendriformBimodule_curved_iff`,
  `IsWeightedOOperator.isTridendriformBimodule`: tridendriform systems, folding to dendriform
  systems, and realizations from curved and weighted $\mathcal{O}$-operators (Definition 3.27,
  Remark 3.28, Lemma 3.29, Theorem 3.30, Corollary 3.31).
- `curvedPreLieOp`, `isLeftSymmetric_curvedPreLieOp`, `curvedPreLieRing`, `curvedPreLieAlgebra`,
  `skew_extBimoduleAlgebra_separation`: curved pre-Lie algebra generalizing Corollary 3.26 and
  separation witness.

## Source correspondence

- `CurvedOoperatorSystemsSubmCARev3.tex` (Section 3.3):
  - Definition 3.19, Equations (24)–(29): `IsDendriformBimodule`, `DendriformBimodule`.
  - Remark 3.20(a)–(d): `DendriformBimodule.toDendriformAlgebra`,
    `DendriformBimodule.toAssocBimodule`, `DendriformBimodule.totalMul_assoc`.
  - Theorem 3.21, Equation (30): `curvedDendPrecA`, `curvedDendSuccA`, `curvedDendGtrdot`,
    `curvedDendLessdot`, `isDendriformBimodule_of_isCurvedOOperator`, `curvedDendriformBimodule`,
    `curvedDendriformBimodule_totalMul_eq_extStarMul`.
  - Remark 3.22: `isDendriformBimodule_curved_iff`, `isDendriformBimodule_curved_iff_rsmul`.
  - Corollary 3.23: `IsWeightedOOperator.isDendriformBimodule`,
    `IsWeightedOOperator.dendriformBimodule`.
  - Proposition 3.24(a)–(b): `IsOOperatorPair.isDendriformBimodule`,
    `isOOperatorPair_of_isDendriformBimodule_of_nonDegenerate`,
    `isOOperatorPair_of_isDendriformBimodule_of_faithful`, `isDendriformBimodule_oOperator_iff`.
  - Corollary 3.25, Equations (31)–(32): `IsOOperatorPair.uncurvedDiamond_nonUnitalRing`,
    `IsOOperatorPair.uncurvedDiamondBimodule`, `IsOOperatorPair.fstAlgHom`,
    `IsOOperatorPair.sndAlgHom`.
  - Corollary 3.26, Equation (33): `oOperatorPreLieOp`,
    `IsOOperatorPair.isLeftSymmetric_oOperatorPreLie`, `IsOOperatorPair.oOperatorPreLieRing`,
    `IsOOperatorPair.oOperatorPreLieAlgebra`.
  - Definition 3.27, Equations (34)–(41): `IsTridendriformBimodule`, `TridendriformBimodule`.
  - Remark 3.28: `TridendriformBimodule.toTridendriformAlgebra`,
    `IsDendriformBimodule.isTridendriformBimodule_zero_dot`.
  - Lemma 3.29, Equation (42): `IsTridendriformBimodule.isDendriformBimodule_add_left`,
    `TridendriformBimodule.toLeftDendriformBimodule`.
  - Theorem 3.30, Equation (43): `curvedTridendLessdot`,
    `isTridendriformBimodule_of_isCurvedOOperator`, `curvedTridendriformBimodule`,
    `isTridendriformBimodule_curved_iff`, `isTridendriformBimodule_curved_iff_rsmul`.
  - Corollary 3.31: `IsWeightedOOperator.isTridendriformBimodule`,
    `IsWeightedOOperator.tridendriformBimodule`.
-/

@[expose] public section

namespace Papers.arxiv_1710_05232

/-! ### 1. Dendriform Systems -/

section DendriformSystems

section Definitions

variable {K A V : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]
  [AddCommMonoid V] [Module K V]

/-- Definition 3.19, Equations (24)–(29): predicate asserting that
$(V, A, \lessdot, \gtrdot, \prec, \succ)$ is a dendriform system, with dendriform algebra
$(V, \lessdot, \gtrdot)$ and bimodule operations `precA : A → V → A` and `succA : V → A → A`. -/
def IsDendriformBimodule (precA : A →ₗ[K] V →ₗ[K] A) (succA : V →ₗ[K] A →ₗ[K] A)
    (lessdot gtrdot : V →ₗ[K] V →ₗ[K] V) : Prop :=
  (∀ (a : A) (x y : V), precA (precA a x) y = precA a (gtrdot x y + lessdot x y)) ∧
    (∀ (a : A) (x y : V), succA x (precA a y) = precA (succA x a) y) ∧
    (∀ (a : A) (x y : V), succA x (succA y a) = succA (gtrdot x y + lessdot x y) a) ∧
    (∀ x y z : V, lessdot (lessdot x y) z = lessdot x (gtrdot y z + lessdot y z)) ∧
    (∀ x y z : V, gtrdot x (lessdot y z) = lessdot (gtrdot x y) z) ∧
    (∀ x y z : V, gtrdot x (gtrdot y z) = gtrdot (gtrdot x y + lessdot x y) z)

lemma isDendriformBimodule_def (precA : A →ₗ[K] V →ₗ[K] A) (succA : V →ₗ[K] A →ₗ[K] A)
    (lessdot gtrdot : V →ₗ[K] V →ₗ[K] V) :
    IsDendriformBimodule precA succA lessdot gtrdot =
      ((∀ (a : A) (x y : V), precA (precA a x) y = precA a (gtrdot x y + lessdot x y)) ∧
        (∀ (a : A) (x y : V), succA x (precA a y) = precA (succA x a) y) ∧
        (∀ (a : A) (x y : V), succA x (succA y a) = succA (gtrdot x y + lessdot x y) a) ∧
        (∀ x y z : V, lessdot (lessdot x y) z = lessdot x (gtrdot y z + lessdot y z)) ∧
        (∀ x y z : V, gtrdot x (lessdot y z) = lessdot (gtrdot x y) z) ∧
        (∀ x y z : V, gtrdot x (gtrdot y z) = gtrdot (gtrdot x y + lessdot x y) z)) := rfl

@[simp, grind =]
lemma isDendriformBimodule_iff (precA : A →ₗ[K] V →ₗ[K] A) (succA : V →ₗ[K] A →ₗ[K] A)
    (lessdot gtrdot : V →ₗ[K] V →ₗ[K] V) :
    IsDendriformBimodule precA succA lessdot gtrdot ↔
      (∀ (a : A) (x y : V), precA (precA a x) y = precA a (gtrdot x y + lessdot x y)) ∧
        (∀ (a : A) (x y : V), succA x (precA a y) = precA (succA x a) y) ∧
        (∀ (a : A) (x y : V), succA x (succA y a) = succA (gtrdot x y + lessdot x y) a) ∧
        (∀ x y z : V, lessdot (lessdot x y) z = lessdot x (gtrdot y z + lessdot y z)) ∧
        (∀ x y z : V, gtrdot x (lessdot y z) = lessdot (gtrdot x y) z) ∧
        (∀ x y z : V, gtrdot x (gtrdot y z) = gtrdot (gtrdot x y + lessdot x y) z) := Iff.rfl

namespace IsDendriformBimodule

lemma precA_precA {precA : A →ₗ[K] V →ₗ[K] A} {succA : V →ₗ[K] A →ₗ[K] A}
    {lessdot gtrdot : V →ₗ[K] V →ₗ[K] V} (h : IsDendriformBimodule precA succA lessdot gtrdot)
    (a : A) (x y : V) : precA (precA a x) y = precA a (gtrdot x y + lessdot x y) := h.1 a x y
lemma succA_precA {precA : A →ₗ[K] V →ₗ[K] A} {succA : V →ₗ[K] A →ₗ[K] A}
    {lessdot gtrdot : V →ₗ[K] V →ₗ[K] V} (h : IsDendriformBimodule precA succA lessdot gtrdot)
    (a : A) (x y : V) : succA x (precA a y) = precA (succA x a) y := h.2.1 a x y
lemma succA_succA {precA : A →ₗ[K] V →ₗ[K] A} {succA : V →ₗ[K] A →ₗ[K] A}
    {lessdot gtrdot : V →ₗ[K] V →ₗ[K] V} (h : IsDendriformBimodule precA succA lessdot gtrdot)
    (a : A) (x y : V) : succA x (succA y a) = succA (gtrdot x y + lessdot x y) a := h.2.2.1 a x y
lemma lessdot_lessdot {precA : A →ₗ[K] V →ₗ[K] A} {succA : V →ₗ[K] A →ₗ[K] A}
    {lessdot gtrdot : V →ₗ[K] V →ₗ[K] V} (h : IsDendriformBimodule precA succA lessdot gtrdot)
    (x y z : V) : lessdot (lessdot x y) z = lessdot x (gtrdot y z + lessdot y z) := h.2.2.2.1 x y z
lemma gtrdot_lessdot {precA : A →ₗ[K] V →ₗ[K] A} {succA : V →ₗ[K] A →ₗ[K] A}
    {lessdot gtrdot : V →ₗ[K] V →ₗ[K] V} (h : IsDendriformBimodule precA succA lessdot gtrdot)
    (x y z : V) : gtrdot x (lessdot y z) = lessdot (gtrdot x y) z := h.2.2.2.2.1 x y z
lemma gtrdot_gtrdot {precA : A →ₗ[K] V →ₗ[K] A} {succA : V →ₗ[K] A →ₗ[K] A}
    {lessdot gtrdot : V →ₗ[K] V →ₗ[K] V} (h : IsDendriformBimodule precA succA lessdot gtrdot)
    (x y z : V) : gtrdot x (gtrdot y z) = gtrdot (gtrdot x y + lessdot x y) z := h.2.2.2.2.2 x y z

/-- Scaling all four operations of a dendriform system by $c \in K$ yields a dendriform system. -/
theorem smul {precA : A →ₗ[K] V →ₗ[K] A} {succA : V →ₗ[K] A →ₗ[K] A}
    {lessdot gtrdot : V →ₗ[K] V →ₗ[K] V} (h : IsDendriformBimodule precA succA lessdot gtrdot)
    (c : K) :
    IsDendriformBimodule (c • precA) (c • succA) (c • lessdot) (c • gtrdot) := by
  refine ⟨fun a x y ↦ ?_, fun a x y ↦ ?_, fun a x y ↦ ?_, fun x y z ↦ ?_,
    fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;>
    simp only [LinearMap.smul_apply, map_smul, ← smul_add, h.precA_precA, h.succA_precA,
      h.succA_succA, h.lessdot_lessdot, h.gtrdot_lessdot, h.gtrdot_gtrdot]

/-- The operations `(lessdot, gtrdot)` on $V$ in a dendriform system form a Loday dendriform
pair `IsDendriformPair lessdot gtrdot`. -/
theorem isDendriformPair {precA : A →ₗ[K] V →ₗ[K] A} {succA : V →ₗ[K] A →ₗ[K] A}
    {lessdot gtrdot : V →ₗ[K] V →ₗ[K] V} (h : IsDendriformBimodule precA succA lessdot gtrdot) :
    IsDendriformPair lessdot gtrdot := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ (h.gtrdot_lessdot x y z).symm, fun x y z ↦ ?_⟩
  · rw [h.lessdot_lessdot, add_comm]
  · rw [h.gtrdot_gtrdot, add_comm]

end IsDendriformBimodule

/-- The zero operations on $(A, V)$ form a dendriform system. -/
lemma isDendriformBimodule_zero :
    IsDendriformBimodule (0 : A →ₗ[K] V →ₗ[K] A) (0 : V →ₗ[K] A →ₗ[K] A)
      (0 : V →ₗ[K] V →ₗ[K] V) (0 : V →ₗ[K] V →ₗ[K] V) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

end Definitions

/-- Bundled dendriform system $(V, A, \lessdot, \gtrdot, \prec, \succ)$ over a commutative
semiring $K$. -/
@[ext]
structure DendriformBimodule (K A V : Type*) [CommSemiring K] [AddCommMonoid A] [Module K A]
    [AddCommMonoid V] [Module K V] where
  /-- Right action on $A$: $\prec : A \to_K V \to_K A$. -/
  precA : A →ₗ[K] V →ₗ[K] A
  /-- Left action on $A$: $\succ : V \to_K A \to_K A$. -/
  succA : V →ₗ[K] A →ₗ[K] A
  /-- Left dendriform operation on $V$: $\lessdot : V \to_K V \to_K V$. -/
  lessdot : V →ₗ[K] V →ₗ[K] V
  /-- Right dendriform operation on $V$: $\gtrdot : V \to_K V \to_K V$. -/
  gtrdot : V →ₗ[K] V →ₗ[K] V
  /-- Axiom $(a \prec x) \prec y = a \prec (x \gtrdot y + x \lessdot y)$. -/
  precA_precA' : ∀ (a : A) (x y : V), precA (precA a x) y = precA a (gtrdot x y + lessdot x y)
  /-- Axiom $x \succ (a \prec y) = (x \succ a) \prec y$. -/
  succA_precA' : ∀ (a : A) (x y : V), succA x (precA a y) = precA (succA x a) y
  /-- Axiom $x \succ (y \succ a) = (x \gtrdot y + x \lessdot y) \succ a$. -/
  succA_succA' : ∀ (a : A) (x y : V), succA x (succA y a) = succA (gtrdot x y + lessdot x y) a
  /-- Axiom $(x \lessdot y) \lessdot z = x \lessdot (y \gtrdot z + y \lessdot z)$. -/
  lessdot_lessdot' : ∀ x y z : V, lessdot (lessdot x y) z = lessdot x (gtrdot y z + lessdot y z)
  /-- Axiom $x \gtrdot (y \lessdot z) = (x \gtrdot y) \lessdot z$. -/
  gtrdot_lessdot' : ∀ x y z : V, gtrdot x (lessdot y z) = lessdot (gtrdot x y) z
  /-- Axiom $x \gtrdot (y \gtrdot z) = (x \gtrdot y + x \lessdot y) \gtrdot z$. -/
  gtrdot_gtrdot' : ∀ x y z : V, gtrdot x (gtrdot y z) = gtrdot (gtrdot x y + lessdot x y) z

namespace DendriformBimodule
variable {K A V : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]
  [AddCommMonoid V] [Module K V]

theorem isDendriformBimodule (D : DendriformBimodule K A V) :
    IsDendriformBimodule D.precA D.succA D.lessdot D.gtrdot :=
  ⟨D.precA_precA', D.succA_precA', D.succA_succA',
    D.lessdot_lessdot', D.gtrdot_lessdot', D.gtrdot_gtrdot'⟩

def ofIsDendriformBimodule (precA : A →ₗ[K] V →ₗ[K] A) (succA : V →ₗ[K] A →ₗ[K] A)
    (lessdot gtrdot : V →ₗ[K] V →ₗ[K] V) (h : IsDendriformBimodule precA succA lessdot gtrdot) :
    DendriformBimodule K A V :=
  ⟨precA, succA, lessdot, gtrdot, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
lemma ofIsDendriformBimodule_def (precA : A →ₗ[K] V →ₗ[K] A) (succA : V →ₗ[K] A →ₗ[K] A)
    (lessdot gtrdot : V →ₗ[K] V →ₗ[K] V) (h : IsDendriformBimodule precA succA lessdot gtrdot) :
    ofIsDendriformBimodule precA succA lessdot gtrdot h =
      ⟨precA, succA, lessdot, gtrdot, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2⟩ := rfl
@[simp, grind =] lemma ofIsDendriformBimodule_precA (precA : A →ₗ[K] V →ₗ[K] A)
    (succA : V →ₗ[K] A →ₗ[K] A) (lessdot gtrdot : V →ₗ[K] V →ₗ[K] V)
    (h : IsDendriformBimodule precA succA lessdot gtrdot) :
    (ofIsDendriformBimodule precA succA lessdot gtrdot h).precA = precA := rfl
@[simp, grind =] lemma ofIsDendriformBimodule_succA (precA : A →ₗ[K] V →ₗ[K] A)
    (succA : V →ₗ[K] A →ₗ[K] A) (lessdot gtrdot : V →ₗ[K] V →ₗ[K] V)
    (h : IsDendriformBimodule precA succA lessdot gtrdot) :
    (ofIsDendriformBimodule precA succA lessdot gtrdot h).succA = succA := rfl
@[simp, grind =] lemma ofIsDendriformBimodule_lessdot (precA : A →ₗ[K] V →ₗ[K] A)
    (succA : V →ₗ[K] A →ₗ[K] A) (lessdot gtrdot : V →ₗ[K] V →ₗ[K] V)
    (h : IsDendriformBimodule precA succA lessdot gtrdot) :
    (ofIsDendriformBimodule precA succA lessdot gtrdot h).lessdot = lessdot := rfl
@[simp, grind =] lemma ofIsDendriformBimodule_gtrdot (precA : A →ₗ[K] V →ₗ[K] A)
    (succA : V →ₗ[K] A →ₗ[K] A) (lessdot gtrdot : V →ₗ[K] V →ₗ[K] V)
    (h : IsDendriformBimodule precA succA lessdot gtrdot) :
    (ofIsDendriformBimodule precA succA lessdot gtrdot h).gtrdot = gtrdot := rfl

instance instZero : Zero (DendriformBimodule K A V) where
  zero := ofIsDendriformBimodule 0 0 0 0 isDendriformBimodule_zero
instance instInhabited : Inhabited (DendriformBimodule K A V) where default := 0
@[simp, grind =] lemma zero_precA : (0 : DendriformBimodule K A V).precA = 0 := rfl
@[simp, grind =] lemma zero_succA : (0 : DendriformBimodule K A V).succA = 0 := rfl
@[simp, grind =] lemma zero_lessdot : (0 : DendriformBimodule K A V).lessdot = 0 := rfl
@[simp, grind =] lemma zero_gtrdot : (0 : DendriformBimodule K A V).gtrdot = 0 := rfl

instance instMulAction : MulAction K (DendriformBimodule K A V) where
  smul c D := ofIsDendriformBimodule (c • D.precA) (c • D.succA) (c • D.lessdot) (c • D.gtrdot)
    (D.isDendriformBimodule.smul c)
  one_smul D := by ext <;> exact one_smul K _
  mul_smul c₁ c₂ D := by ext <;> exact mul_smul c₁ c₂ _
@[simp, grind =] lemma smul_precA (c : K) (D : DendriformBimodule K A V) :
    (c • D).precA = c • D.precA := rfl
@[simp, grind =] lemma smul_succA (c : K) (D : DendriformBimodule K A V) :
    (c • D).succA = c • D.succA := rfl
@[simp, grind =] lemma smul_lessdot (c : K) (D : DendriformBimodule K A V) :
    (c • D).lessdot = c • D.lessdot := rfl
@[simp, grind =] lemma smul_gtrdot (c : K) (D : DendriformBimodule K A V) :
    (c • D).gtrdot = c • D.gtrdot := rfl

/-- The underlying `DendriformAlgebra K V` induced by `(D.lessdot, D.gtrdot)`. -/
def toDendriformAlgebra (D : DendriformBimodule K A V) : DendriformAlgebra K V :=
  DendriformAlgebra.ofIsDendriformPair D.lessdot D.gtrdot D.isDendriformBimodule.isDendriformPair
lemma toDendriformAlgebra_def (D : DendriformBimodule K A V) :
    D.toDendriformAlgebra = DendriformAlgebra.ofIsDendriformPair D.lessdot D.gtrdot
      D.isDendriformBimodule.isDendriformPair := rfl
@[simp, grind =] lemma toDendriformAlgebra_prec (D : DendriformBimodule K A V) :
    D.toDendriformAlgebra.prec = D.lessdot := rfl
@[simp, grind =] lemma toDendriformAlgebra_succ (D : DendriformBimodule K A V) :
    D.toDendriformAlgebra.succ = D.gtrdot := rfl

/-- The total multiplication `x ⋆ y = x ⋖ y + x ⋗ y` on `V` is associative. -/
theorem totalMul_assoc (D : DendriformBimodule K A V) (x y z : V) :
    D.toDendriformAlgebra.totalMul (D.toDendriformAlgebra.totalMul x y) z =
      D.toDendriformAlgebra.totalMul x (D.toDendriformAlgebra.totalMul y z) :=
  D.toDendriformAlgebra.totalMul_assoc x y z

/-- Remark 3.20(b): every dendriform system `D` turns `A` into an associative bimodule over the
total associative algebra `D.toDendriformAlgebra.Assoc` via `succA` and `precA`. -/
def toAssocBimodule (D : DendriformBimodule K A V) :
    AssocBimodule K D.toDendriformAlgebra.Assoc A where
  lsmul := LinearMap.mk₂ K (fun x a ↦ D.succA x.val a)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  rsmul := LinearMap.mk₂ K (fun a x ↦ D.precA a x.val)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  lsmul_mul' x y a := by
    change D.succA (D.lessdot x.val y.val + D.gtrdot x.val y.val) a =
      D.succA x.val (D.succA y.val a)
    rw [add_comm, D.succA_succA']
  rsmul_lsmul' x a y := (D.succA_precA' a x.val y.val).symm
  rsmul_mul' a x y := by
    change D.precA (D.precA a x.val) y.val =
      D.precA a (D.lessdot x.val y.val + D.gtrdot x.val y.val)
    rw [add_comm, D.precA_precA']

@[simp, grind =] lemma toAssocBimodule_lsmul (D : DendriformBimodule K A V)
    (x : D.toDendriformAlgebra.Assoc) (a : A) :
    D.toAssocBimodule.lsmul x a = D.succA x.val a := rfl
@[simp, grind =] lemma toAssocBimodule_rsmul (D : DendriformBimodule K A V)
    (a : A) (x : D.toDendriformAlgebra.Assoc) :
    D.toAssocBimodule.rsmul a x = D.precA a x.val := rfl

end DendriformBimodule

section CurvedDendriformOps
variable {K A V : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [AddCommMonoid V] [Module K V]

/-- Right dendriform operation $x \gtrdot y = R(x) \triangleright y$ on $V$. -/
def curvedDendGtrdot (B : AssocBimodule K A V) (R : V →ₗ[K] A) : V →ₗ[K] V →ₗ[K] V :=
  B.lsmul.comp R
lemma curvedDendGtrdot_def (B : AssocBimodule K A V) (R : V →ₗ[K] A) :
    curvedDendGtrdot B R = B.lsmul.comp R := rfl
@[simp, grind =] lemma curvedDendGtrdot_apply (B : AssocBimodule K A V) (R : V →ₗ[K] A)
    (x y : V) : curvedDendGtrdot B R x y = B.lsmul (R x) y := rfl

/-- Left dendriform operation $x \lessdot y = x \triangleleft S(y) + x \circ y$ on $V$. -/
def curvedDendLessdot (B : AssocBimodule K A V) (S : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) : V →ₗ[K] V →ₗ[K] V :=
  B.rsmul.compl₂ S + mulV
lemma curvedDendLessdot_def (B : AssocBimodule K A V) (S : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) : curvedDendLessdot B S mulV = B.rsmul.compl₂ S + mulV := rfl
@[simp, grind =] lemma curvedDendLessdot_apply (B : AssocBimodule K A V) (S : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) (x y : V) :
    curvedDendLessdot B S mulV x y = B.rsmul x (S y) + mulV x y := rfl

/-- Left tridendriform / uncurved dendriform operation $x \lessdot y = x \triangleleft S(y)$
on $V$. -/
def curvedTridendLessdot (B : AssocBimodule K A V) (S : V →ₗ[K] A) :
    V →ₗ[K] V →ₗ[K] V := B.rsmul.compl₂ S
lemma curvedTridendLessdot_def (B : AssocBimodule K A V) (S : V →ₗ[K] A) :
    curvedTridendLessdot B S = B.rsmul.compl₂ S := rfl
@[simp, grind =] lemma curvedTridendLessdot_apply (B : AssocBimodule K A V) (S : V →ₗ[K] A)
    (x y : V) : curvedTridendLessdot B S x y = B.rsmul x (S y) := rfl
lemma curvedTridendLessdot_add_eq (B : AssocBimodule K A V) (S : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) :
    curvedTridendLessdot B S + mulV = curvedDendLessdot B S mulV := rfl
lemma curvedDendLessdot_zero (B : AssocBimodule K A V) (S : V →ₗ[K] A) :
    curvedDendLessdot B S 0 = curvedTridendLessdot B S := by ext x y; simp
end CurvedDendriformOps

section CurvedDendriformSemiring
variable {K A V : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [AddCommMonoid V] [Module K V]

/-- Left mixed dendriform operation $a \prec x = a S(x)$ induced by $S : V \to_K A$. -/
def curvedDendPrecA (S : V →ₗ[K] A) : A →ₗ[K] V →ₗ[K] A := (LinearMap.mul K A).compl₂ S
lemma curvedDendPrecA_def (S : V →ₗ[K] A) :
    curvedDendPrecA S = (LinearMap.mul K A).compl₂ S := rfl
@[simp, grind =] lemma curvedDendPrecA_apply (S : V →ₗ[K] A) (a : A) (x : V) :
    curvedDendPrecA S a x = a * S x := rfl

/-- Right mixed dendriform operation $x \succ a = R(x) a$ induced by $R : V \to_K A$. -/
def curvedDendSuccA (R : V →ₗ[K] A) : V →ₗ[K] A →ₗ[K] A := (LinearMap.mul K A).comp R
lemma curvedDendSuccA_def (R : V →ₗ[K] A) :
    curvedDendSuccA R = (LinearMap.mul K A).comp R := rfl
@[simp, grind =] lemma curvedDendSuccA_apply (R : V →ₗ[K] A) (x : V) (a : A) :
    curvedDendSuccA R x a = R x * a := rfl

/-- Theorem 3.21, Equation (30): a curved $\mathcal{O}$-operator system $(A, V, R, S, \circ)$ on
an extended $A$-bimodule algebra $(V, \circ, \triangleright, \triangleleft, R, S)$ induces a
dendriform system $(V, A, \lessdot, \gtrdot, \prec, \succ)$ via $x \succ a = R(x) a$,
$a \prec x = a S(x)$, $x \gtrdot y = R(x) \triangleright y$, and
$x \lessdot y = x \triangleleft S(y) + x \circ y$. -/
theorem isDendriformBimodule_of_isCurvedOOperator {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (hExt : IsExtBimoduleAlgebra B R S mulV) (hCurv : IsCurvedOOperator B R S mulV) :
    IsDendriformBimodule (curvedDendPrecA S) (curvedDendSuccA R)
      (curvedDendLessdot B S mulV) (curvedDendGtrdot B R) := by
  refine ⟨fun a x y ↦ ?_, fun a x y ↦ ?_, fun a x y ↦ ?_, fun x y z ↦ ?_,
    fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [curvedDendPrecA_apply, curvedDendGtrdot_apply, curvedDendLessdot_apply,
      _root_.mul_assoc, hCurv.map_mul_right x y, add_assoc]
  · simp only [curvedDendSuccA_apply, curvedDendPrecA_apply, _root_.mul_assoc]
  · simp only [curvedDendSuccA_apply, curvedDendGtrdot_apply, curvedDendLessdot_apply,
      ← _root_.mul_assoc, hCurv.map_mul_left x y, add_assoc]
  · simp only [curvedDendLessdot_apply, curvedDendGtrdot_apply, map_add, LinearMap.add_apply,
      B.rsmul_mul, hExt.rsmul_mul, hExt.mul_lsmul, hExt.mul_assoc, hCurv.map_mul_right y z]
    ac_rfl
  · simp only [curvedDendGtrdot_apply, curvedDendLessdot_apply, map_add, B.rsmul_lsmul,
      hExt.lsmul_mul]
  · simp only [curvedDendGtrdot_apply, curvedDendLessdot_apply]
    rw [← B.lsmul_mul, hCurv.map_mul_left x y, add_assoc]

/-- Bundled `DendriformBimodule` induced by a curved $\mathcal{O}$-operator system on an extended
$A$-bimodule algebra. -/
def curvedDendriformBimodule {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (hExt : IsExtBimoduleAlgebra B R S mulV) (hCurv : IsCurvedOOperator B R S mulV) :
    DendriformBimodule K A V :=
  DendriformBimodule.ofIsDendriformBimodule (curvedDendPrecA S) (curvedDendSuccA R)
    (curvedDendLessdot B S mulV) (curvedDendGtrdot B R)
    (isDendriformBimodule_of_isCurvedOOperator hExt hCurv)

/-- For a curved $\mathcal{O}$-operator system on an extended $A$-bimodule algebra, the total
multiplication of the induced dendriform algebra coincides with `extStarMul B R S mulV`. -/
theorem curvedDendriformBimodule_totalMul_eq_extStarMul {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    {mulV : V →ₗ[K] V →ₗ[K] V} (hExt : IsExtBimoduleAlgebra B R S mulV)
    (hCurv : IsCurvedOOperator B R S mulV) :
    (curvedDendriformBimodule hExt hCurv).toDendriformAlgebra.totalMul =
      extStarMul B R S mulV := by
  ext x y
  simp only [DendriformAlgebra.totalMul_apply, DendriformBimodule.toDendriformAlgebra_prec,
    DendriformBimodule.toDendriformAlgebra_succ, curvedDendriformBimodule,
    DendriformBimodule.ofIsDendriformBimodule_lessdot,
    DendriformBimodule.ofIsDendriformBimodule_gtrdot, curvedDendLessdot_apply,
    curvedDendGtrdot_apply, extStarMul_apply]
  abel

/-- Corollary 3.23: a weighted $\mathcal{O}$-operator $R$ of weight $w \in K$ associated to an
$A$-bimodule algebra $(V, \circ, \triangleright, \triangleleft)$ induces a dendriform system. -/
theorem IsWeightedOOperator.isDendriformBimodule {B : AssocBimodule K A V}
    {mulV : V →ₗ[K] V →ₗ[K] V} (hBA : IsBimoduleAlgebra B mulV) {w : K} {R : V →ₗ[K] A}
    (hR : IsWeightedOOperator B mulV w R) :
    IsDendriformBimodule (curvedDendPrecA R) (curvedDendSuccA R)
      (curvedDendLessdot B R (w • mulV)) (curvedDendGtrdot B R) :=
  isDendriformBimodule_of_isCurvedOOperator (hBA.isExtBimoduleAlgebra_smul_self R w)
    ((isCurvedOOperator_same_smul_iff B mulV w R).mpr hR)

/-- Bundled `DendriformBimodule` induced by a weighted $\mathcal{O}$-operator of weight $w$. -/
def IsWeightedOOperator.dendriformBimodule {B : AssocBimodule K A V}
    {mulV : V →ₗ[K] V →ₗ[K] V} (hBA : IsBimoduleAlgebra B mulV) {w : K} {R : V →ₗ[K] A}
    (hR : IsWeightedOOperator B mulV w R) : DendriformBimodule K A V :=
  DendriformBimodule.ofIsDendriformBimodule (curvedDendPrecA R) (curvedDendSuccA R)
    (curvedDendLessdot B R (w • mulV)) (curvedDendGtrdot B R) (hR.isDendriformBimodule hBA)

/-- Proposition 3.24(a): an uncurved $\mathcal{O}$-operator system $(A, M, R, S)$ induces a
dendriform system $(M, A, \lessdot, \gtrdot, \prec, \succ)$ with $x \succ a = R(x) a$,
$a \prec x = a S(x)$, $x \gtrdot y = R(x) \triangleright y$, and
$x \lessdot y = x \triangleleft S(y)$. -/
theorem IsOOperatorPair.isDendriformBimodule {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    (hPair : IsOOperatorPair B R S) :
    IsDendriformBimodule (curvedDendPrecA S) (curvedDendSuccA R)
      (curvedTridendLessdot B S) (curvedDendGtrdot B R) := by
  rw [← curvedDendLessdot_zero B S]
  exact isDendriformBimodule_of_isCurvedOOperator (isExtBimoduleAlgebra_zero B R S)
    ((isCurvedOOperator_zero_curv_iff B R S).mpr hPair)

end CurvedDendriformSemiring

section CurvedDendriformRing

variable {K A V : Type*} [CommRing K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [AddCommGroup V] [Module K V]

/-- Remark 3.22 (right-action form): given an $A$-bimodule algebra
$(V, \circ, \triangleright, \triangleleft)$ and a curved $\mathcal{O}$-operator system
$(A, V, R, S, \circ)$, the induced operations form a dendriform system if and only if
$(x \triangleleft (R - S)(y)) \circ z = 0$ for all $x, y, z \in V$. -/
theorem isDendriformBimodule_curved_iff_rsmul {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (hBA : IsBimoduleAlgebra B mulV) (hCurv : IsCurvedOOperator B R S mulV) :
    IsDendriformBimodule (curvedDendPrecA S) (curvedDendSuccA R)
        (curvedDendLessdot B S mulV) (curvedDendGtrdot B R) ↔
      ∀ x y z : V, mulV (B.rsmul x ((R - S) y)) z = 0 := by
  refine ⟨fun hDend x y z ↦ ?_, fun hAnn ↦ ?_⟩
  · have hll := hDend.lessdot_lessdot x y z
    simp only [curvedDendLessdot_apply, curvedDendGtrdot_apply, map_add, LinearMap.add_apply,
      B.rsmul_mul, hBA.rsmul_mul, hBA.mul_lsmul, hBA.mul_assoc, hCurv.map_mul_right y z] at hll
    have h0 : mulV (B.rsmul x (S y)) z - mulV (B.rsmul x (R y)) z = 0 := by
      have hsub := sub_eq_zero.mpr hll; rw [← hsub]; abel
    simp only [LinearMap.sub_apply, map_sub]; rw [← neg_sub, h0, neg_zero]
  · exact isDendriformBimodule_of_isCurvedOOperator
      ((hBA.isExtBimoduleAlgebra_iff_rsmul_sub R S).mpr hAnn) hCurv

/-- Remark 3.22: given an $A$-bimodule algebra $(V, \circ, \triangleright, \triangleleft)$ and a
curved $\mathcal{O}$-operator system $(A, V, R, S, \circ)$, the induced operations form a
dendriform system if and only if $x \circ ((R - S)(y) \triangleright z) = 0$ for all
$x, y, z \in V$. -/
theorem isDendriformBimodule_curved_iff {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (hBA : IsBimoduleAlgebra B mulV) (hCurv : IsCurvedOOperator B R S mulV) :
    IsDendriformBimodule (curvedDendPrecA S) (curvedDendSuccA R)
        (curvedDendLessdot B S mulV) (curvedDendGtrdot B R) ↔
      ∀ x y z : V, mulV x (B.lsmul ((R - S) y) z) = 0 := by
  rw [isDendriformBimodule_curved_iff_rsmul hBA hCurv, ← hBA.mul_sub_lsmul_eq_zero_iff R S]

/-- Proposition 3.24(b), non-degenerate algebra case: if $A$ is non-degenerate and the uncurved
operations form a dendriform system, then $(A, M, R, S)$ is an $\mathcal{O}$-operator system. -/
theorem isOOperatorPair_of_isDendriformBimodule_of_nonDegenerate {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} (hnd : IsNonDegenerateAlg A)
    (hDend : IsDendriformBimodule (curvedDendPrecA S) (curvedDendSuccA R)
      (curvedTridendLessdot B S) (curvedDendGtrdot B R)) :
    IsOOperatorPair B R S := by
  refine ⟨fun x y ↦ sub_eq_zero.mp (hnd.1 _ fun a ↦ ?_),
    fun x y ↦ sub_eq_zero.mp (hnd.2 _ fun a ↦ ?_)⟩
  · have h := hDend.succA_succA a x y
    simp only [curvedDendSuccA_apply, curvedDendGtrdot_apply, curvedTridendLessdot_apply,
      ← _root_.mul_assoc] at h
    rw [sub_mul, h, sub_self]
  · have h := hDend.precA_precA a x y
    simp only [curvedDendPrecA_apply, curvedDendGtrdot_apply, curvedTridendLessdot_apply,
      _root_.mul_assoc] at h
    rw [mul_sub, h, sub_self]

/-- Proposition 3.24(b), faithful bimodule case: if `B` is faithful and the uncurved operations
form a dendriform system, then $(A, M, R, S)$ is an $\mathcal{O}$-operator system. -/
theorem isOOperatorPair_of_isDendriformBimodule_of_faithful {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} (hfaith : B.IsFaithful)
    (hDend : IsDendriformBimodule (curvedDendPrecA S) (curvedDendSuccA R)
      (curvedTridendLessdot B S) (curvedDendGtrdot B R)) :
    IsOOperatorPair B R S := by
  refine ⟨fun x y ↦ sub_eq_zero.mp (hfaith.1 _ fun z ↦ ?_),
    fun x y ↦ sub_eq_zero.mp (hfaith.2 _ fun z ↦ ?_)⟩
  · have h := hDend.gtrdot_gtrdot x y z
    simp only [curvedDendGtrdot_apply, curvedTridendLessdot_apply, ← B.lsmul_mul] at h
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  · have h := hDend.lessdot_lessdot z x y
    simp only [curvedTridendLessdot_apply, curvedDendGtrdot_apply, B.rsmul_mul] at h
    rw [map_sub, h, sub_self]

/-- Proposition 3.24(a)–(b): if $A$ is non-degenerate or `B` is faithful, then the uncurved
operations form a dendriform system if and only if $(A, M, R, S)$ is an $\mathcal{O}$-operator
system. -/
theorem isDendriformBimodule_oOperator_iff {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    (h : IsNonDegenerateAlg A ∨ B.IsFaithful) :
    IsDendriformBimodule (curvedDendPrecA S) (curvedDendSuccA R)
        (curvedTridendLessdot B S) (curvedDendGtrdot B R) ↔
      IsOOperatorPair B R S := by
  refine ⟨fun hDend ↦ ?_, fun hPair ↦ hPair.isDendriformBimodule⟩
  rcases h with hnd | hfaith
  · exact isOOperatorPair_of_isDendriformBimodule_of_nonDegenerate hnd hDend
  · exact isOOperatorPair_of_isDendriformBimodule_of_faithful hfaith hDend

/-- Corollary 3.25 (associativity, Equation (31)): for an uncurved $\mathcal{O}$-operator system
$(A, M, R, S)$, `BilinAlg (uncurvedDiamondMul B R S)` is a non-unital associative ring. -/
@[instance_reducible]
def IsOOperatorPair.uncurvedDiamond_nonUnitalRing {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    (hPair : IsOOperatorPair B R S) : NonUnitalRing (BilinAlg (uncurvedDiamondMul B R S)) :=
  BilinAlg.nonUnitalRing hPair.isAssociative_uncurvedDiamondMul

/-- Corollary 3.25 (bimodule structure, Equation (32)): for an uncurved $\mathcal{O}$-operator
system $(A, M, R, S)$, $(A, \diamond_\ell, \diamond_r)$ with $x \diamond_\ell a = R(x) a$ and
$a \diamond_r x = a S(x)$ is an associative bimodule over $(M, \star')$. -/
def IsOOperatorPair.uncurvedDiamondBimodule {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    (hPair : IsOOperatorPair B R S) :
    @AssocBimodule K (BilinAlg (uncurvedDiamondMul B R S)) A _
      hPair.uncurvedDiamond_nonUnitalRing.toNonUnitalSemiring _ _ _ :=
  let _ := hPair.uncurvedDiamond_nonUnitalRing
  { lsmul := LinearMap.mk₂ K (fun x a ↦ R x.val * a)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [smul_mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_smul_comm])
    rsmul := LinearMap.mk₂ K (fun a x ↦ a * S x.val)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [smul_mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_smul_comm])
    lsmul_mul' := fun x y a ↦ by
      change R (B.lsmul (R x.val) y.val + B.rsmul x.val (S y.val)) * a = R x.val * (R y.val * a)
      rw [← hPair.1 x.val y.val, _root_.mul_assoc]
    rsmul_lsmul' := fun x a y ↦ by
      change R x.val * a * S y.val = R x.val * (a * S y.val)
      exact _root_.mul_assoc _ _ _
    rsmul_mul' := fun a x y ↦ by
      change a * S x.val * S y.val = a * S (B.lsmul (R x.val) y.val + B.rsmul x.val (S y.val))
      rw [← hPair.2 x.val y.val, _root_.mul_assoc] }

/-- Corollary 3.25 (algebra map $R$): for an uncurved $\mathcal{O}$-operator system
$(A, M, R, S)$, $R : (M, \star') \to A$ is a non-unital $K$-algebra homomorphism. -/
def IsOOperatorPair.fstAlgHom {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    (hPair : IsOOperatorPair B R S) :
    BilinAlg (uncurvedDiamondMul B R S) →ₙₐ[K] A where
  toFun x := R x.val
  map_zero' := map_zero R
  map_add' x y := map_add R x.val y.val
  map_smul' c x := map_smul R c x.val
  map_mul' x y := (hPair.1 x.val y.val).symm

/-- Corollary 3.25 (algebra map $S$): for an uncurved $\mathcal{O}$-operator system
$(A, M, R, S)$, $S : (M, \star') \to A$ is a non-unital $K$-algebra homomorphism. -/
def IsOOperatorPair.sndAlgHom {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    (hPair : IsOOperatorPair B R S) :
    BilinAlg (uncurvedDiamondMul B R S) →ₙₐ[K] A where
  toFun x := S x.val
  map_zero' := map_zero S
  map_add' x y := map_add S x.val y.val
  map_smul' c x := map_smul S c x.val
  map_mul' x y := (hPair.2 x.val y.val).symm

omit [IsScalarTower K A A] [SMulCommClass K A A] in
@[simp, grind =] lemma IsOOperatorPair.fstAlgHom_apply {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    (hPair : IsOOperatorPair B R S) (x : BilinAlg (uncurvedDiamondMul B R S)) :
    hPair.fstAlgHom x = R x.val := rfl
omit [IsScalarTower K A A] [SMulCommClass K A A] in
@[simp, grind =] lemma IsOOperatorPair.sndAlgHom_apply {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    (hPair : IsOOperatorPair B R S) (x : BilinAlg (uncurvedDiamondMul B R S)) :
    hPair.sndAlgHom x = S x.val := rfl

end CurvedDendriformRing

end DendriformSystems

/-! ### 2. Tridendriform Systems -/

section TridendriformSystems

section Definitions

variable {K A V : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]
  [AddCommMonoid V] [Module K V]

/-- Definition 3.27, Equations (34)–(41): predicate asserting that
$(V, A, \lessdot, \gtrdot, \cdot, \prec, \succ)$ is a tridendriform system. -/
def IsTridendriformBimodule (precA : A →ₗ[K] V →ₗ[K] A) (succA : V →ₗ[K] A →ₗ[K] A)
    (lessdot gtrdot dotV : V →ₗ[K] V →ₗ[K] V) : Prop :=
  (∀ (a : A) (x y : V), precA (precA a x) y = precA a (lessdot x y + gtrdot x y + dotV x y)) ∧
    (∀ (a : A) (x y : V), succA x (precA a y) = precA (succA x a) y) ∧
    (∀ (a : A) (x y : V), succA x (succA y a) = succA (lessdot x y + gtrdot x y + dotV x y) a) ∧
    (∀ x y z : V, lessdot (lessdot x y) z = lessdot x (lessdot y z + gtrdot y z + dotV y z)) ∧
    (∀ x y z : V, gtrdot x (lessdot y z) = lessdot (gtrdot x y) z) ∧
    (∀ x y z : V, gtrdot x (gtrdot y z) = gtrdot (lessdot x y + gtrdot x y + dotV x y) z) ∧
    (∀ x y z : V, dotV (lessdot x y) z = dotV x (gtrdot y z)) ∧
    (∀ x y z : V, dotV (gtrdot x y) z = gtrdot x (dotV y z)) ∧
    (∀ x y z : V, lessdot (dotV x y) z = dotV x (lessdot y z)) ∧
    (∀ x y z : V, dotV (dotV x y) z = dotV x (dotV y z))

lemma isTridendriformBimodule_def (precA : A →ₗ[K] V →ₗ[K] A) (succA : V →ₗ[K] A →ₗ[K] A)
    (lessdot gtrdot dotV : V →ₗ[K] V →ₗ[K] V) :
    IsTridendriformBimodule precA succA lessdot gtrdot dotV =
      ((∀ (a : A) (x y : V), precA (precA a x) y = precA a (lessdot x y + gtrdot x y + dotV x y)) ∧
        (∀ (a : A) (x y : V), succA x (precA a y) = precA (succA x a) y) ∧
        (∀ (a : A) (x y : V), succA x (succA y a) = succA (lessdot x y + gtrdot x y + dotV x y) a) ∧
        (∀ x y z : V, lessdot (lessdot x y) z = lessdot x (lessdot y z + gtrdot y z + dotV y z)) ∧
        (∀ x y z : V, gtrdot x (lessdot y z) = lessdot (gtrdot x y) z) ∧
        (∀ x y z : V, gtrdot x (gtrdot y z) = gtrdot (lessdot x y + gtrdot x y + dotV x y) z) ∧
        (∀ x y z : V, dotV (lessdot x y) z = dotV x (gtrdot y z)) ∧
        (∀ x y z : V, dotV (gtrdot x y) z = gtrdot x (dotV y z)) ∧
        (∀ x y z : V, lessdot (dotV x y) z = dotV x (lessdot y z)) ∧
        (∀ x y z : V, dotV (dotV x y) z = dotV x (dotV y z))) := rfl

@[simp, grind =] lemma isTridendriformBimodule_iff (precA : A →ₗ[K] V →ₗ[K] A)
    (succA : V →ₗ[K] A →ₗ[K] A) (lessdot gtrdot dotV : V →ₗ[K] V →ₗ[K] V) :
    IsTridendriformBimodule precA succA lessdot gtrdot dotV ↔
      (∀ (a : A) (x y : V), precA (precA a x) y = precA a (lessdot x y + gtrdot x y + dotV x y)) ∧
        (∀ (a : A) (x y : V), succA x (precA a y) = precA (succA x a) y) ∧
        (∀ (a : A) (x y : V), succA x (succA y a) = succA (lessdot x y + gtrdot x y + dotV x y) a) ∧
        (∀ x y z : V, lessdot (lessdot x y) z = lessdot x (lessdot y z + gtrdot y z + dotV y z)) ∧
        (∀ x y z : V, gtrdot x (lessdot y z) = lessdot (gtrdot x y) z) ∧
        (∀ x y z : V, gtrdot x (gtrdot y z) = gtrdot (lessdot x y + gtrdot x y + dotV x y) z) ∧
        (∀ x y z : V, dotV (lessdot x y) z = dotV x (gtrdot y z)) ∧
        (∀ x y z : V, dotV (gtrdot x y) z = gtrdot x (dotV y z)) ∧
        (∀ x y z : V, lessdot (dotV x y) z = dotV x (lessdot y z)) ∧
        (∀ x y z : V, dotV (dotV x y) z = dotV x (dotV y z)) := Iff.rfl

namespace IsTridendriformBimodule

lemma dotV_lessdot {precA : A →ₗ[K] V →ₗ[K] A} {succA : V →ₗ[K] A →ₗ[K] A}
    {lessdot gtrdot dotV : V →ₗ[K] V →ₗ[K] V}
    (h : IsTridendriformBimodule precA succA lessdot gtrdot dotV) (x y z : V) :
    dotV (lessdot x y) z = dotV x (gtrdot y z) := h.2.2.2.2.2.2.1 x y z

theorem isTridendriformTriple {precA : A →ₗ[K] V →ₗ[K] A} {succA : V →ₗ[K] A →ₗ[K] A}
    {lessdot gtrdot dotV : V →ₗ[K] V →ₗ[K] V}
    (h : IsTridendriformBimodule precA succA lessdot gtrdot dotV) :
    IsTridendriformTriple lessdot gtrdot dotV :=
  ⟨h.2.2.2.1, fun x y z ↦ (h.2.2.2.2.1 x y z).symm, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- Lemma 3.29, Equation (42): folding `(lessdot, gtrdot, dotV)` into `(lessdot + dotV, gtrdot)`
turns any tridendriform system into a dendriform system. -/
theorem isDendriformBimodule_add_left {precA : A →ₗ[K] V →ₗ[K] A} {succA : V →ₗ[K] A →ₗ[K] A}
    {lessdot gtrdot dotV : V →ₗ[K] V →ₗ[K] V}
    (h : IsTridendriformBimodule precA succA lessdot gtrdot dotV) :
    IsDendriformBimodule precA succA (lessdot + dotV) gtrdot := by
  have hTri := h.isTridendriformTriple.leftDendriform
  refine ⟨fun a x y ↦ ?_, h.2.1, fun a x y ↦ ?_, fun x y z ↦ ?_,
    fun x y z ↦ (hTri.2.1 x y z).symm, fun x y z ↦ ?_⟩
  · rw [h.1 a x y]; congr 1; rw [add_assoc, add_comm (gtrdot x y), ← add_assoc]
    exact add_comm _ _
  · rw [h.2.2.1 a x y]; congr 2; rw [add_assoc, add_comm (gtrdot x y), ← add_assoc]
    exact add_comm _ _
  · rw [hTri.1 x y z]; congr 1; exact add_comm _ _
  · rw [hTri.2.2 x y z]; congr 2; exact add_comm _ _

theorem smul {precA : A →ₗ[K] V →ₗ[K] A} {succA : V →ₗ[K] A →ₗ[K] A}
    {lessdot gtrdot dotV : V →ₗ[K] V →ₗ[K] V}
    (h : IsTridendriformBimodule precA succA lessdot gtrdot dotV) (c : K) :
    IsTridendriformBimodule (c • precA) (c • succA) (c • lessdot) (c • gtrdot) (c • dotV) := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩
  refine ⟨fun a x y ↦ ?_, fun a x y ↦ ?_, fun a x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_,
    fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;>
    simp only [LinearMap.smul_apply, map_smul, ← smul_add, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀]

end IsTridendriformBimodule

lemma isTridendriformBimodule_zero :
    IsTridendriformBimodule (0 : A →ₗ[K] V →ₗ[K] A) (0 : V →ₗ[K] A →ₗ[K] A)
      (0 : V →ₗ[K] V →ₗ[K] V) (0 : V →ₗ[K] V →ₗ[K] V) (0 : V →ₗ[K] V →ₗ[K] V) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Remark 3.28(c): every dendriform system extends to a tridendriform system with `dotV = 0`. -/
theorem IsDendriformBimodule.isTridendriformBimodule_zero_dot {precA : A →ₗ[K] V →ₗ[K] A}
    {succA : V →ₗ[K] A →ₗ[K] A} {lessdot gtrdot : V →ₗ[K] V →ₗ[K] V}
    (h : IsDendriformBimodule precA succA lessdot gtrdot) :
    IsTridendriformBimodule precA succA lessdot gtrdot 0 := by
  have hTri := h.isDendriformPair.isTridendriformTriple_zero_dot
  refine ⟨fun a x y ↦ ?_, h.succA_precA, fun a x y ↦ ?_, hTri.1, fun x y z ↦ (hTri.2.1 x y z).symm,
    hTri.2.2.1, hTri.2.2.2.2.1, hTri.2.2.2.1, hTri.2.2.2.2.2.1, hTri.2.2.2.2.2.2⟩
  · simp only [LinearMap.zero_apply, add_zero]; rw [h.precA_precA, add_comm]
  · simp only [LinearMap.zero_apply, add_zero]; rw [h.succA_succA, add_comm]

end Definitions

/-- Bundled tridendriform system $(V, A, \lessdot, \gtrdot, \cdot, \prec, \succ)$ over a
commutative semiring $K$. -/
@[ext]
structure TridendriformBimodule (K A V : Type*) [CommSemiring K] [AddCommMonoid A] [Module K A]
    [AddCommMonoid V] [Module K V] where
  /-- Right action on $A$: $\prec : A \to_K V \to_K A$. -/
  precA : A →ₗ[K] V →ₗ[K] A
  /-- Left action on $A$: $\succ : V \to_K A \to_K A$. -/
  succA : V →ₗ[K] A →ₗ[K] A
  /-- Left operation on $V$: $\lessdot : V \to_K V \to_K V$. -/
  lessdot : V →ₗ[K] V →ₗ[K] V
  /-- Right operation on $V$: $\gtrdot : V \to_K V \to_K V$. -/
  gtrdot : V →ₗ[K] V →ₗ[K] V
  /-- Middle operation on $V$: $\cdot : V \to_K V \to_K V$. -/
  dotV : V →ₗ[K] V →ₗ[K] V
  /-- Axiom $(a \prec x) \prec y = a \prec (x \lessdot y + x \gtrdot y + x \cdot y)$. -/
  precA_precA' : ∀ (a : A) (x y : V),
    precA (precA a x) y = precA a (lessdot x y + gtrdot x y + dotV x y)
  /-- Axiom $x \succ (a \prec y) = (x \succ a) \prec y$. -/
  succA_precA' : ∀ (a : A) (x y : V), succA x (precA a y) = precA (succA x a) y
  /-- Axiom $x \succ (y \succ a) = (x \lessdot y + x \gtrdot y + x \cdot y) \succ a$. -/
  succA_succA' : ∀ (a : A) (x y : V),
    succA x (succA y a) = succA (lessdot x y + gtrdot x y + dotV x y) a
  /-- Axiom $(x \lessdot y) \lessdot z = x \lessdot (y \lessdot z + y \gtrdot z + y \cdot z)$. -/
  lessdot_lessdot' : ∀ x y z : V,
    lessdot (lessdot x y) z = lessdot x (lessdot y z + gtrdot y z + dotV y z)
  /-- Axiom $x \gtrdot (y \lessdot z) = (x \gtrdot y) \lessdot z$. -/
  gtrdot_lessdot' : ∀ x y z : V, gtrdot x (lessdot y z) = lessdot (gtrdot x y) z
  /-- Axiom $x \gtrdot (y \gtrdot z) = (x \lessdot y + x \gtrdot y + x \cdot y) \gtrdot z$. -/
  gtrdot_gtrdot' : ∀ x y z : V,
    gtrdot x (gtrdot y z) = gtrdot (lessdot x y + gtrdot x y + dotV x y) z
  /-- Axiom $(x \lessdot y) \cdot z = x \cdot (y \gtrdot z)$. -/
  dotV_lessdot' : ∀ x y z : V, dotV (lessdot x y) z = dotV x (gtrdot y z)
  /-- Axiom $(x \gtrdot y) \cdot z = x \gtrdot (y \cdot z)$. -/
  dotV_gtrdot' : ∀ x y z : V, dotV (gtrdot x y) z = gtrdot x (dotV y z)
  /-- Axiom $(x \cdot y) \lessdot z = x \cdot (y \lessdot z)$. -/
  lessdot_dotV' : ∀ x y z : V, lessdot (dotV x y) z = dotV x (lessdot y z)
  /-- Associativity $(x \cdot y) \cdot z = x \cdot (y \cdot z)$. -/
  dotV_dotV' : ∀ x y z : V, dotV (dotV x y) z = dotV x (dotV y z)

namespace TridendriformBimodule
variable {K A V : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]
  [AddCommMonoid V] [Module K V]

theorem isTridendriformBimodule (T : TridendriformBimodule K A V) :
    IsTridendriformBimodule T.precA T.succA T.lessdot T.gtrdot T.dotV :=
  ⟨T.precA_precA', T.succA_precA', T.succA_succA', T.lessdot_lessdot', T.gtrdot_lessdot',
    T.gtrdot_gtrdot', T.dotV_lessdot', T.dotV_gtrdot', T.lessdot_dotV', T.dotV_dotV'⟩

def ofIsTridendriformBimodule (precA : A →ₗ[K] V →ₗ[K] A) (succA : V →ₗ[K] A →ₗ[K] A)
    (lessdot gtrdot dotV : V →ₗ[K] V →ₗ[K] V)
    (h : IsTridendriformBimodule precA succA lessdot gtrdot dotV) :
    TridendriformBimodule K A V :=
  ⟨precA, succA, lessdot, gtrdot, dotV, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2⟩

instance instZero : Zero (TridendriformBimodule K A V) where
  zero := ofIsTridendriformBimodule 0 0 0 0 0 isTridendriformBimodule_zero
instance instInhabited : Inhabited (TridendriformBimodule K A V) where default := 0

def toTridendriformAlgebra (T : TridendriformBimodule K A V) : TridendriformAlgebra K V :=
  TridendriformAlgebra.ofIsTridendriformTriple T.lessdot T.gtrdot T.dotV
    T.isTridendriformBimodule.isTridendriformTriple
@[simp, grind =] lemma toTridendriformAlgebra_prec (T : TridendriformBimodule K A V) :
    T.toTridendriformAlgebra.prec = T.lessdot := rfl
@[simp, grind =] lemma toTridendriformAlgebra_succ (T : TridendriformBimodule K A V) :
    T.toTridendriformAlgebra.succ = T.gtrdot := rfl
@[simp, grind =] lemma toTridendriformAlgebra_dot (T : TridendriformBimodule K A V) :
    T.toTridendriformAlgebra.dot = T.dotV := rfl

/-- Lemma 3.29: left dendriform folding `DendriformBimodule` of a `TridendriformBimodule`. -/
def toLeftDendriformBimodule (T : TridendriformBimodule K A V) : DendriformBimodule K A V :=
  DendriformBimodule.ofIsDendriformBimodule T.precA T.succA (T.lessdot + T.dotV) T.gtrdot
    T.isTridendriformBimodule.isDendriformBimodule_add_left
@[simp, grind =] lemma toLeftDendriformBimodule_precA (T : TridendriformBimodule K A V) :
    T.toLeftDendriformBimodule.precA = T.precA := rfl
@[simp, grind =] lemma toLeftDendriformBimodule_succA (T : TridendriformBimodule K A V) :
    T.toLeftDendriformBimodule.succA = T.succA := rfl
@[simp, grind =] lemma toLeftDendriformBimodule_lessdot (T : TridendriformBimodule K A V) :
    T.toLeftDendriformBimodule.lessdot = T.lessdot + T.dotV := rfl
@[simp, grind =] lemma toLeftDendriformBimodule_gtrdot (T : TridendriformBimodule K A V) :
    T.toLeftDendriformBimodule.gtrdot = T.gtrdot := rfl
end TridendriformBimodule

section CurvedTridendriformSemiring

variable {K A V : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [AddCommMonoid V] [Module K V]

/-- Theorem 3.30, Equation (43): a curved $\mathcal{O}$-operator system $(A, V, R, S, \circ)$ on
an extended $A$-bimodule algebra $(V, \circ, \triangleright, \triangleleft, R, S)$ induces a
tridendriform system $(V, A, \lessdot, \gtrdot, \cdot, \prec, \succ)$ via $x \succ a = R(x) a$,
$a \prec x = a S(x)$, $x \gtrdot y = R(x) \triangleright y$, $x \lessdot y = x \triangleleft S(y)$,
and $x \cdot y = x \circ y$. -/
theorem isTridendriformBimodule_of_isCurvedOOperator {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (hExt : IsExtBimoduleAlgebra B R S mulV) (hCurv : IsCurvedOOperator B R S mulV) :
    IsTridendriformBimodule (curvedDendPrecA S) (curvedDendSuccA R)
      (curvedTridendLessdot B S) (curvedDendGtrdot B R) mulV := by
  refine ⟨fun a x y ↦ ?_, fun a x y ↦ ?_, fun a x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_,
    fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [curvedDendPrecA_apply, curvedTridendLessdot_apply, curvedDendGtrdot_apply,
      _root_.mul_assoc, hCurv.map_mul_right x y]
    rw [add_comm (B.lsmul (R x) y) (B.rsmul x (S y))]
  · simp only [curvedDendSuccA_apply, curvedDendPrecA_apply, _root_.mul_assoc]
  · simp only [curvedDendSuccA_apply, curvedTridendLessdot_apply, curvedDendGtrdot_apply,
      ← _root_.mul_assoc, hCurv.map_mul_left x y]
    rw [add_comm (B.lsmul (R x) y) (B.rsmul x (S y))]
  · simp only [curvedTridendLessdot_apply, curvedDendGtrdot_apply]
    rw [B.rsmul_mul, hCurv.map_mul_right y z, add_comm (B.lsmul (R y) z) (B.rsmul y (S z))]
  · simp only [curvedDendGtrdot_apply, curvedTridendLessdot_apply, B.rsmul_lsmul]
  · simp only [curvedDendGtrdot_apply, curvedTridendLessdot_apply]
    rw [← B.lsmul_mul, hCurv.map_mul_left x y, add_comm (B.lsmul (R x) y) (B.rsmul x (S y))]
  · exact (hExt.mul_lsmul x y z).symm
  · exact (hExt.lsmul_mul x y z).symm
  · exact hExt.rsmul_mul x y z
  · exact hExt.mul_assoc x y z

def curvedTridendriformBimodule {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (hExt : IsExtBimoduleAlgebra B R S mulV) (hCurv : IsCurvedOOperator B R S mulV) :
    TridendriformBimodule K A V :=
  TridendriformBimodule.ofIsTridendriformBimodule (curvedDendPrecA S) (curvedDendSuccA R)
    (curvedTridendLessdot B S) (curvedDendGtrdot B R) mulV
    (isTridendriformBimodule_of_isCurvedOOperator hExt hCurv)

/-- Corollary 3.31: a weighted $\mathcal{O}$-operator $R$ of weight $w \in K$ associated to an
$A$-bimodule algebra $(V, \circ, \triangleright, \triangleleft)$ induces a tridendriform system. -/
theorem IsWeightedOOperator.isTridendriformBimodule {B : AssocBimodule K A V}
    {mulV : V →ₗ[K] V →ₗ[K] V} (hBA : IsBimoduleAlgebra B mulV) {w : K} {R : V →ₗ[K] A}
    (hR : IsWeightedOOperator B mulV w R) :
    IsTridendriformBimodule (curvedDendPrecA R) (curvedDendSuccA R)
      (curvedTridendLessdot B R) (curvedDendGtrdot B R) (w • mulV) :=
  isTridendriformBimodule_of_isCurvedOOperator (hBA.isExtBimoduleAlgebra_smul_self R w)
    ((isCurvedOOperator_same_smul_iff B mulV w R).mpr hR)

def IsWeightedOOperator.tridendriformBimodule {B : AssocBimodule K A V}
    {mulV : V →ₗ[K] V →ₗ[K] V} (hBA : IsBimoduleAlgebra B mulV) {w : K} {R : V →ₗ[K] A}
    (hR : IsWeightedOOperator B mulV w R) : TridendriformBimodule K A V :=
  TridendriformBimodule.ofIsTridendriformBimodule (curvedDendPrecA R) (curvedDendSuccA R)
    (curvedTridendLessdot B R) (curvedDendGtrdot B R) (w • mulV)
    (hR.isTridendriformBimodule hBA)

end CurvedTridendriformSemiring

section CurvedTridendriformRing

variable {K A V : Type*} [CommRing K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [AddCommGroup V] [Module K V]

theorem isTridendriformBimodule_curved_iff_rsmul {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (hBA : IsBimoduleAlgebra B mulV) (hCurv : IsCurvedOOperator B R S mulV) :
    IsTridendriformBimodule (curvedDendPrecA S) (curvedDendSuccA R)
        (curvedTridendLessdot B S) (curvedDendGtrdot B R) mulV ↔
      ∀ x y z : V, mulV (B.rsmul x ((R - S) y)) z = 0 := by
  refine ⟨fun hTri ↦ (isDendriformBimodule_curved_iff_rsmul hBA hCurv).mp ?_, fun hAnn ↦ ?_⟩
  · simpa only [curvedTridendLessdot_add_eq] using hTri.isDendriformBimodule_add_left
  · exact isTridendriformBimodule_of_isCurvedOOperator
      ((hBA.isExtBimoduleAlgebra_iff_rsmul_sub R S).mpr hAnn) hCurv

theorem isTridendriformBimodule_curved_iff {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (hBA : IsBimoduleAlgebra B mulV) (hCurv : IsCurvedOOperator B R S mulV) :
    IsTridendriformBimodule (curvedDendPrecA S) (curvedDendSuccA R)
        (curvedTridendLessdot B S) (curvedDendGtrdot B R) mulV ↔
      ∀ x y z : V, mulV x (B.lsmul ((R - S) y) z) = 0 := by
  rw [isTridendriformBimodule_curved_iff_rsmul hBA hCurv, ← hBA.mul_sub_lsmul_eq_zero_iff R S]

end CurvedTridendriformRing

end TridendriformSystems

/-! ### 3. Induced Pre-Lie Algebras (Uncurved Corollary 3.26 and Curved Generalization) -/

section PreLieAlgebras

section PreLieTheory
variable {K A V : Type*} [CommRing K] [NonUnitalRing A] [Module K A]
  [AddCommGroup V] [Module K V]

/-- Curved pre-Lie product $x \blacklozenge y = R(x) \triangleright y - y \triangleleft S(x)
+ x \circ y$ on $V$. -/
def curvedPreLieOp (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) : V →ₗ[K] V →ₗ[K] V :=
  B.lsmul.comp R - (B.rsmul.compl₂ S).flip + mulV
lemma curvedPreLieOp_def (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) :
    curvedPreLieOp B R S mulV = B.lsmul.comp R - (B.rsmul.compl₂ S).flip + mulV := rfl
@[simp, grind =] lemma curvedPreLieOp_apply (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (mulV : V →ₗ[K] V →ₗ[K] V) (x y : V) :
    curvedPreLieOp B R S mulV x y = B.lsmul (R x) y - B.rsmul y (S x) + mulV x y := rfl

/-- Corollary 3.26, Equation (33): uncurved pre-Lie product
$x \ast y = R(x) \triangleright y - y \triangleleft S(x)$ on $V$. -/
def oOperatorPreLieOp (B : AssocBimodule K A V) (R S : V →ₗ[K] A) : V →ₗ[K] V →ₗ[K] V :=
  B.lsmul.comp R - (B.rsmul.compl₂ S).flip
lemma oOperatorPreLieOp_def (B : AssocBimodule K A V) (R S : V →ₗ[K] A) :
    oOperatorPreLieOp B R S = B.lsmul.comp R - (B.rsmul.compl₂ S).flip := rfl
@[simp, grind =] lemma oOperatorPreLieOp_apply (B : AssocBimodule K A V) (R S : V →ₗ[K] A)
    (x y : V) : oOperatorPreLieOp B R S x y = B.lsmul (R x) y - B.rsmul y (S x) := rfl

lemma curvedPreLieOp_zero (B : AssocBimodule K A V) (R S : V →ₗ[K] A) :
    curvedPreLieOp B R S 0 = oOperatorPreLieOp B R S := by ext x y; simp

private lemma isTridendriformTriple_curved {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (hExt : IsExtBimoduleAlgebra B R S mulV) (hCurv : IsCurvedOOperator B R S mulV) :
    IsTridendriformTriple (curvedTridendLessdot B S) (curvedDendGtrdot B R) mulV := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ B.rsmul_lsmul (R x) y (S z), fun x y z ↦ ?_,
    fun x y z ↦ (hExt.lsmul_mul x y z).symm, fun x y z ↦ (hExt.mul_lsmul x y z).symm,
    fun x y z ↦ hExt.rsmul_mul x y z, fun x y z ↦ hExt.mul_assoc x y z⟩
  · simp only [curvedTridendLessdot_apply, curvedDendGtrdot_apply]
    rw [B.rsmul_mul, hCurv.map_mul_right y z, add_comm (B.lsmul (R y) z) (B.rsmul y (S z))]
  · simp only [curvedDendGtrdot_apply, curvedTridendLessdot_apply]
    rw [← B.lsmul_mul, hCurv.map_mul_left x y, add_comm (B.lsmul (R x) y) (B.rsmul x (S y))]

/-- A curved $\mathcal{O}$-operator system $(A, V, R, S, \circ)$ on an extended $A$-bimodule
algebra $(V, \circ, \triangleright, \triangleleft, R, S)$ induces a left pre-Lie product
$x \blacklozenge y = R(x) \triangleright y - y \triangleleft S(x) + x \circ y$ on $V$. -/
theorem isLeftSymmetric_curvedPreLieOp {B : AssocBimodule K A V}
    {R S : V →ₗ[K] A} {mulV : V →ₗ[K] V →ₗ[K] V}
    (hExt : IsExtBimoduleAlgebra B R S mulV) (hCurv : IsCurvedOOperator B R S mulV) :
    IsLeftSymmetric (curvedPreLieOp B R S mulV) := by
  let T := TridendriformAlgebra.ofIsTridendriformTriple (curvedTridendLessdot B S)
    (curvedDendGtrdot B R) mulV (isTridendriformTriple_curved hExt hCurv)
  have hpre : T.toRightDendriform.preLie = curvedPreLieOp B R S mulV := by
    ext x y
    simp only [DendriformAlgebra.preLie_apply, TridendriformAlgebra.toRightDendriform_succ_apply,
      TridendriformAlgebra.toRightDendriform_prec_apply, T,
      TridendriformAlgebra.ofIsTridendriformTriple_succ,
      TridendriformAlgebra.ofIsTridendriformTriple_dot,
      TridendriformAlgebra.ofIsTridendriformTriple_prec, curvedDendGtrdot_apply,
      curvedTridendLessdot_apply, curvedPreLieOp_apply]
    abel
  rw [← hpre]; intro x y z; exact T.toRightDendriform.preLie_assoc_symm x y z

/-- Left pre-Lie ring structure on `BilinAlg (curvedPreLieOp B R S mulV)`. -/
@[instance_reducible] def curvedPreLieRing {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    {mulV : V →ₗ[K] V →ₗ[K] V} (hExt : IsExtBimoduleAlgebra B R S mulV)
    (hCurv : IsCurvedOOperator B R S mulV) :
    LeftPreLieRing (BilinAlg (curvedPreLieOp B R S mulV)) :=
  BilinAlg.leftPreLieRing (isLeftSymmetric_curvedPreLieOp hExt hCurv)

/-- Left pre-Lie algebra structure over $K$ on `BilinAlg (curvedPreLieOp B R S mulV)`. -/
@[instance_reducible] def curvedPreLieAlgebra {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    {mulV : V →ₗ[K] V →ₗ[K] V} (hExt : IsExtBimoduleAlgebra B R S mulV)
    (hCurv : IsCurvedOOperator B R S mulV) :
    @LeftPreLieAlgebra K _ (BilinAlg (curvedPreLieOp B R S mulV))
      (curvedPreLieRing hExt hCurv) :=
  BilinAlg.leftPreLieAlgebra (isLeftSymmetric_curvedPreLieOp hExt hCurv)

theorem curvedPreLieAlgebra_smul_mul {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    {mulV : V →ₗ[K] V →ₗ[K] V} (hExt : IsExtBimoduleAlgebra B R S mulV)
    (hCurv : IsCurvedOOperator B R S mulV) (c : K)
    (x y : BilinAlg (curvedPreLieOp B R S mulV)) :
    let _ := curvedPreLieRing hExt hCurv; let _ := curvedPreLieAlgebra hExt hCurv
    (c • x) * y = c • (x * y) := smul_mul_assoc c x y

/-- Corollary 3.26, Equation (33): an uncurved $\mathcal{O}$-operator system $(A, M, R, S)$
induces a left pre-Lie product $x \ast y = R(x) \triangleright y - y \triangleleft S(x)$ on $M$. -/
theorem IsOOperatorPair.isLeftSymmetric_oOperatorPreLie {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    (hPair : IsOOperatorPair B R S) :
    IsLeftSymmetric (oOperatorPreLieOp B R S) := by
  rw [← curvedPreLieOp_zero]
  exact isLeftSymmetric_curvedPreLieOp (isExtBimoduleAlgebra_zero B R S)
    ((isCurvedOOperator_zero_curv_iff B R S).mpr hPair)

/-- Corollary 3.26: Mathlib `LeftPreLieRing` structure on `BilinAlg (oOperatorPreLieOp B R S)`. -/
@[instance_reducible]
def IsOOperatorPair.oOperatorPreLieRing {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    (hPair : IsOOperatorPair B R S) : LeftPreLieRing (BilinAlg (oOperatorPreLieOp B R S)) :=
  BilinAlg.leftPreLieRing hPair.isLeftSymmetric_oOperatorPreLie

/-- Corollary 3.26: Mathlib `LeftPreLieAlgebra K` on `BilinAlg (oOperatorPreLieOp B R S)`. -/
@[instance_reducible]
def IsOOperatorPair.oOperatorPreLieAlgebra {B : AssocBimodule K A V} {R S : V →ₗ[K] A}
    (hPair : IsOOperatorPair B R S) :
    @LeftPreLieAlgebra K _ (BilinAlg (oOperatorPreLieOp B R S)) hPair.oOperatorPreLieRing :=
  BilinAlg.leftPreLieAlgebra hPair.isLeftSymmetric_oOperatorPreLie

end PreLieTheory

section SeparationWitness

/-- Separation and non-commutativity witness: `(skewBimodule K, (-x₁, 0), (0, -x₁), skewMulV K)`
is an extended $(K \times K)$-bimodule algebra and curved $\mathcal{O}$-operator system whose
induced left pre-Lie product is non-commutative, while `IsBimoduleAlgebra` fails. -/
theorem skew_extBimoduleAlgebra_separation {K : Type*} [CommRing K] [Nontrivial K] :
    let R : (K × K) →ₗ[K] (K × K) := realizeR K
    let S : (K × K) →ₗ[K] (K × K) :=
      { toFun := fun x ↦ (0, -x.1), map_add' := fun _ _ ↦ by ext <;> simp [add_comm],
        map_smul' := fun _ _ ↦ by ext <;> simp [mul_neg] }
    IsExtBimoduleAlgebra (skewBimodule K) R S (skewMulV K) ∧
      ¬ IsBimoduleAlgebra (skewBimodule K) (skewMulV K) ∧
      IsCurvedOOperator (skewBimodule K) R S (skewMulV K) ∧
      curvedPreLieOp (skewBimodule K) R S (skewMulV K) (1, 0) (0, 1) ≠
        curvedPreLieOp (skewBimodule K) R S (skewMulV K) (0, 1) (1, 0) := by
  intro R S
  refine ⟨⟨fun _ _ _ ↦ by ext <;> simp [mul_assoc],
      fun _ _ _ ↦ by ext <;> simp [R, mul_assoc],
      fun _ _ _ ↦ by ext <;> simp [S, mul_assoc],
      fun _ _ _ ↦ by ext <;> simp [R, S, mul_assoc]⟩,
    ?_, ⟨fun _ _ ↦ by ext <;> simp [R, S],
      fun _ _ ↦ by ext <;> simp [R, S]⟩, ?_⟩
  · intro hBA
    have h1 := congrArg Prod.fst (hBA.mul_lsmul (1, 0) (1, 0) (1, 0))
    simp at h1
  · intro hcomm
    have h1 := congrArg Prod.snd hcomm
    simp [curvedPreLieOp, R, S] at h1

end SeparationWitness

end PreLieAlgebras

end Papers.arxiv_1710_05232
