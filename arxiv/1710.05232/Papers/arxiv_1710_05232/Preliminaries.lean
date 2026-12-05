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

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.NonAssoc.PreLie.Basic
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Ring.Opposite

/-!
# Algebraic Preliminaries for Curved $\mathcal{O}$-Operator Systems

Self-contained algebraic foundations on top of Mathlib for Section 2 of Tianshui Ma, Abdenacer
Makhlouf, and Sergei Silvestrov, *Curved $\mathcal{O}$-operator systems* (`arXiv:1710.05232v2`,
*Comm. Algebra* 52(12) (2024), 5186–5202): Rota–Baxter operators of arbitrary weight, associative
bimodules (including faithfulness, non-degeneracy, and the adjoint bimodule), relative
Rota–Baxter ($\mathcal{O}$-) operators, associative Nijenhuis operators, bilinear associativity
and left-symmetry bridged to Mathlib's `NonUnitalRing`, `LeftPreLieRing`, and `LeftPreLieAlgebra`,
and Loday–Ronco dendriform and tridendriform algebras.

## Main declarations

- `IsRotaBaxterOperator`, `RotaBaxterOperator`: weight-$w$ Rota–Baxter operators on non-unital
  associative algebras (Definition 2.1, Equation (1)).
- `IsBimodulePair`, `AssocBimodule`, `AssocBimodule.adjoint`, `AssocBimodule.ofModule`,
  `AssocBimodule.IsFaithful`, `IsNonDegenerateAlg`: associative $A$-bimodules, faithfulness,
  non-degenerate associative algebras, and Mathlib two-sided module bridge (Definition 2.2,
  Equation (2)).
- `IsRelRotaBaxterOperator`, `RelRotaBaxterOperator`, `IsNijenhuisOp`: relative Rota–Baxter
  ($\mathcal{O}$-) operators and associative Nijenhuis operators.
- `mulAssociator`, `IsAssociative`, `IsLeftSymmetric`, `BilinAlg`, `BilinAlg.nonUnitalRing`,
  `BilinAlg.leftPreLieRing`, `BilinAlg.leftPreLieAlgebra`: bilinear multiplication predicates and
  canonical bridges to Mathlib algebra typeclasses (Definition 2.3, Equation (3)).
- `IsDendriformPair`, `DendriformAlgebra`, `IsTridendriformTriple`, `TridendriformAlgebra`:
  Loday dendriform and Loday–Ronco tridendriform algebras, total associativity, foldings, and
  induced left pre-Lie products.

## Source correspondence

- `CurvedOoperatorSystemsSubmCARev3.tex` (Section 2):
  - Definition 2.1, Equation (1): `IsRotaBaxterOperator`, `RotaBaxterOperator`.
  - Definition 2.2, Equation (2): `IsBimodulePair`, `AssocBimodule`, `AssocBimodule.IsFaithful`.
  - Definition 2.3, Equation (3): `mulAssociator`, `IsLeftSymmetric`, `BilinAlg.leftPreLieRing`,
    `BilinAlg.leftPreLieAlgebra`.
  - Standard dendriform and tridendriform definitions used in Sections 3.3 and 5:
    `IsDendriformPair`, `DendriformAlgebra`, `IsTridendriformTriple`, `TridendriformAlgebra`.
-/

@[expose] public section

namespace Papers.arxiv_1710_05232

/-! ### 1. Rota–Baxter Operators -/

section RotaBaxterOperators

section RotaBaxterPredicates

variable {K A : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]

/-- A $K$-linear endomorphism $P : A \to_K A$ of a (not necessarily unital) associative $K$-algebra
is a Rota–Baxter operator of weight $w \in K$ if
$P(x) P(y) = P(P(x) y + x P(y) + w \cdot (x y))$ for all $x, y \in A$. -/
def IsRotaBaxterOperator (w : K) (P : A →ₗ[K] A) : Prop :=
  ∀ x y : A, P x * P y = P (P x * y + x * P y + w • (x * y))

lemma isRotaBaxterOperator_def (w : K) (P : A →ₗ[K] A) :
    IsRotaBaxterOperator w P =
      ∀ x y : A, P x * P y = P (P x * y + x * P y + w • (x * y)) := rfl

@[simp, grind =]
lemma isRotaBaxterOperator_iff (w : K) (P : A →ₗ[K] A) :
    IsRotaBaxterOperator w P ↔
      ∀ x y : A, P x * P y = P (P x * y + x * P y + w • (x * y)) := Iff.rfl

/-- Characterization of weight-$0$ Rota–Baxter operators:
$P(x) P(y) = P(P(x) y + x P(y))$. -/
@[grind =]
theorem isRotaBaxterOperator_zero_weight_iff (P : A →ₗ[K] A) :
    IsRotaBaxterOperator (0 : K) P ↔ ∀ x y : A, P x * P y = P (P x * y + x * P y) := by
  simp only [isRotaBaxterOperator_iff, zero_smul, add_zero]

/-- The zero linear map is a Rota–Baxter operator of every weight $w \in K$. -/
lemma isRotaBaxterOperator_zero (w : K) : IsRotaBaxterOperator w (0 : A →ₗ[K] A) :=
  fun _ _ ↦ by simp only [LinearMap.zero_apply, zero_mul]

end RotaBaxterPredicates

/-- Bundled Rota–Baxter operator of weight $w \in K$ on a non-unital associative $K$-algebra. -/
structure RotaBaxterOperator {K : Type*} (w : K) (A : Type*)
    [CommSemiring K] [NonUnitalSemiring A] [Module K A] extends A →ₗ[K] A where
  /-- Weight-$w$ Rota–Baxter identity $P(x) P(y) = P(P(x) y + x P(y) + w \cdot (x y))$. -/
  map_mul_map' : ∀ x y : A, toFun x * toFun y = toFun (toFun x * y + x * toFun y + w • (x * y))

namespace RotaBaxterOperator

variable {K A : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A] {w : K}

lemma toLinearMap_injective :
    Function.Injective (toLinearMap : RotaBaxterOperator w A → A →ₗ[K] A)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance instFunLike : FunLike (RotaBaxterOperator w A) A A where
  coe P := P.toFun
  coe_injective _ _ h := toLinearMap_injective (LinearMap.ext (congr_fun h))

instance instLinearMapClass : LinearMapClass (RotaBaxterOperator w A) K A A where
  map_add P := P.map_add'
  map_smulₛₗ P := P.map_smul'

instance instCoeOutLinearMap : CoeOut (RotaBaxterOperator w A) (A →ₗ[K] A) := ⟨toLinearMap⟩

@[ext]
theorem ext {P Q : RotaBaxterOperator w A} (h : ∀ x : A, P x = Q x) : P = Q :=
  DFunLike.ext P Q h

@[simp, grind =] lemma coe_toLinearMap (P : RotaBaxterOperator w A) : ⇑P.toLinearMap = ⇑P := rfl
@[simp, grind =] lemma toLinearMap_apply (P : RotaBaxterOperator w A) (x : A) :
    P.toLinearMap x = P x := rfl

lemma map_mul_map (P : RotaBaxterOperator w A) (x y : A) :
    P x * P y = P (P x * y + x * P y + w • (x * y)) := P.map_mul_map' x y

theorem isRotaBaxterOperator (P : RotaBaxterOperator w A) :
    IsRotaBaxterOperator w P.toLinearMap := P.map_mul_map'

def ofIsRotaBaxterOperator (P : A →ₗ[K] A) (hP : IsRotaBaxterOperator w P) :
    RotaBaxterOperator w A := ⟨P, hP⟩

instance instZero : Zero (RotaBaxterOperator w A) := ⟨⟨0, isRotaBaxterOperator_zero w⟩⟩
@[simp, grind =] lemma zero_apply (x : A) : (0 : RotaBaxterOperator w A) x = 0 := rfl

end RotaBaxterOperator

end RotaBaxterOperators

/-! ### 2. Associative Bimodules, Faithfulness, Non-Degeneracy, and Relative Operators -/

section AssociativeBimodules

section BimodulePairPredicates

variable {K A M : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [AddCommMonoid M] [Module K M]

/-- Predicate asserting that $K$-bilinear maps $\triangleright : A \to_K M \to_K M$ and
$\triangleleft : M \to_K A \to_K M$ form an associative $A$-bimodule structure on $M$. -/
def IsBimodulePair (l : A →ₗ[K] M →ₗ[K] M) (r : M →ₗ[K] A →ₗ[K] M) : Prop :=
  (∀ (a a' : A) (m : M), l (a * a') m = l a (l a' m)) ∧
    (∀ (a : A) (m : M) (a' : A), r (l a m) a' = l a (r m a')) ∧
    (∀ (m : M) (a a' : A), r (r m a) a' = r m (a * a'))

lemma isBimodulePair_def (l : A →ₗ[K] M →ₗ[K] M) (r : M →ₗ[K] A →ₗ[K] M) :
    IsBimodulePair l r =
      ((∀ (a a' : A) (m : M), l (a * a') m = l a (l a' m)) ∧
        (∀ (a : A) (m : M) (a' : A), r (l a m) a' = l a (r m a')) ∧
        (∀ (m : M) (a a' : A), r (r m a) a' = r m (a * a'))) := rfl

@[simp, grind =]
lemma isBimodulePair_iff (l : A →ₗ[K] M →ₗ[K] M) (r : M →ₗ[K] A →ₗ[K] M) :
    IsBimodulePair l r ↔
      (∀ (a a' : A) (m : M), l (a * a') m = l a (l a' m)) ∧
        (∀ (a : A) (m : M) (a' : A), r (l a m) a' = l a (r m a')) ∧
        (∀ (m : M) (a a' : A), r (r m a) a' = r m (a * a')) := Iff.rfl

end BimodulePairPredicates

lemma isBimodulePair_zero (K A M : Type*) [CommSemiring K] [NonUnitalSemiring A] [Module K A]
    [AddCommMonoid M] [Module K M] :
    IsBimodulePair (0 : A →ₗ[K] M →ₗ[K] M) (0 : M →ₗ[K] A →ₗ[K] M) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem isBimodulePair_adjoint (K A : Type*) [CommSemiring K] [NonUnitalSemiring A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] :
    IsBimodulePair (LinearMap.mul K A) (LinearMap.mul K A) :=
  ⟨fun a a' m ↦ mul_assoc a a' m, fun a m a' ↦ mul_assoc a m a', fun m a a' ↦ mul_assoc m a a'⟩

/-- Bundled associative $A$-bimodule structure on a $K$-module $M$ over a (not necessarily unital)
associative $K$-algebra $A$. -/
@[ext]
structure AssocBimodule (K A M : Type*) [CommSemiring K] [NonUnitalSemiring A] [Module K A]
    [AddCommMonoid M] [Module K M] where
  /-- Left $K$-bilinear action $(a, m) \mapsto a \triangleright m$. -/
  lsmul : A →ₗ[K] M →ₗ[K] M
  /-- Right $K$-bilinear action $(m, a) \mapsto m \triangleleft a$. -/
  rsmul : M →ₗ[K] A →ₗ[K] M
  /-- Left associativity $(a a') \triangleright m = a \triangleright (a' \triangleright m)$. -/
  lsmul_mul' : ∀ (a a' : A) (m : M), lsmul (a * a') m = lsmul a (lsmul a' m)
  /-- Middle associativity $(a \triangleright m) \triangleleft a' = a \triangleright
  (m \triangleleft a')$. -/
  rsmul_lsmul' : ∀ (a : A) (m : M) (a' : A), rsmul (lsmul a m) a' = lsmul a (rsmul m a')
  /-- Right associativity $(m \triangleleft a) \triangleleft a' = m \triangleleft (a a')$. -/
  rsmul_mul' : ∀ (m : M) (a a' : A), rsmul (rsmul m a) a' = rsmul m (a * a')

namespace AssocBimodule

section Basic

variable {K A M : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [AddCommMonoid M] [Module K M]

lemma lsmul_mul (B : AssocBimodule K A M) (a a' : A) (m : M) :
    B.lsmul (a * a') m = B.lsmul a (B.lsmul a' m) := B.lsmul_mul' a a' m
lemma rsmul_lsmul (B : AssocBimodule K A M) (a : A) (m : M) (a' : A) :
    B.rsmul (B.lsmul a m) a' = B.lsmul a (B.rsmul m a') := B.rsmul_lsmul' a m a'
lemma rsmul_mul (B : AssocBimodule K A M) (m : M) (a a' : A) :
    B.rsmul (B.rsmul m a) a' = B.rsmul m (a * a') := B.rsmul_mul' m a a'

theorem isBimodulePair (B : AssocBimodule K A M) : IsBimodulePair B.lsmul B.rsmul :=
  ⟨B.lsmul_mul', B.rsmul_lsmul', B.rsmul_mul'⟩

def ofIsBimodulePair (l : A →ₗ[K] M →ₗ[K] M) (r : M →ₗ[K] A →ₗ[K] M)
    (h : IsBimodulePair l r) : AssocBimodule K A M := ⟨l, r, h.1, h.2.1, h.2.2⟩

lemma ofIsBimodulePair_def (l : A →ₗ[K] M →ₗ[K] M) (r : M →ₗ[K] A →ₗ[K] M)
    (h : IsBimodulePair l r) : ofIsBimodulePair l r h = ⟨l, r, h.1, h.2.1, h.2.2⟩ := rfl
@[simp, grind =] lemma ofIsBimodulePair_lsmul (l : A →ₗ[K] M →ₗ[K] M) (r : M →ₗ[K] A →ₗ[K] M)
    (h : IsBimodulePair l r) : (ofIsBimodulePair l r h).lsmul = l := rfl
@[simp, grind =] lemma ofIsBimodulePair_rsmul (l : A →ₗ[K] M →ₗ[K] M) (r : M →ₗ[K] A →ₗ[K] M)
    (h : IsBimodulePair l r) : (ofIsBimodulePair l r h).rsmul = r := rfl

instance instZero : Zero (AssocBimodule K A M) :=
  ⟨ofIsBimodulePair 0 0 (isBimodulePair_zero K A M)⟩

@[simp, grind =] lemma zero_lsmul : (0 : AssocBimodule K A M).lsmul = 0 := rfl
@[simp, grind =] lemma zero_rsmul : (0 : AssocBimodule K A M).rsmul = 0 := rfl

variable (K A) in
/-- The regular (adjoint) associative $A$-bimodule structure on $A$, given by left and right
multiplication in $A$. -/
def adjoint [IsScalarTower K A A] [SMulCommClass K A A] : AssocBimodule K A A :=
  ofIsBimodulePair (LinearMap.mul K A) (LinearMap.mul K A) (isBimodulePair_adjoint K A)

variable (K A) in
lemma adjoint_def [IsScalarTower K A A] [SMulCommClass K A A] :
    adjoint K A =
      ofIsBimodulePair (LinearMap.mul K A) (LinearMap.mul K A) (isBimodulePair_adjoint K A) := rfl
@[simp, grind =] lemma adjoint_lsmul_apply [IsScalarTower K A A] [SMulCommClass K A A] (a b : A) :
    (adjoint K A).lsmul a b = a * b := rfl
@[simp, grind =] lemma adjoint_rsmul_apply [IsScalarTower K A A] [SMulCommClass K A A] (a b : A) :
    (adjoint K A).rsmul a b = a * b := rfl

/-- An $A$-bimodule $(M, \triangleright, \triangleleft)$ is faithful if $a \triangleright M = 0$
implies $a = 0$ and simultaneously $M \triangleleft a = 0$ implies $a = 0$ (Definition 2.2). -/
def IsFaithful (B : AssocBimodule K A M) : Prop :=
  (∀ a : A, (∀ x : M, B.lsmul a x = 0) → a = 0) ∧
    (∀ a : A, (∀ x : M, B.rsmul x a = 0) → a = 0)

lemma isFaithful_def (B : AssocBimodule K A M) :
    B.IsFaithful =
      ((∀ a : A, (∀ x : M, B.lsmul a x = 0) → a = 0) ∧
        (∀ a : A, (∀ x : M, B.rsmul x a = 0) → a = 0)) := rfl

@[simp, grind =]
lemma isFaithful_iff (B : AssocBimodule K A M) :
    B.IsFaithful ↔
      (∀ a : A, (∀ x : M, B.lsmul a x = 0) → a = 0) ∧
        (∀ a : A, (∀ x : M, B.rsmul x a = 0) → a = 0) := Iff.rfl

end Basic

/-- Canonical associative $A$-bimodule associated to Mathlib's two-sided module classes over a
unital $K$-algebra $A$. -/
def ofModule (K A M : Type*) [CommSemiring K] [Semiring A] [Algebra K A]
    [AddCommMonoid M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower K A M] [IsScalarTower K Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] :
    AssocBimodule K A M where
  lsmul := LinearMap.mk₂ K (· • ·) add_smul smul_assoc smul_add
    (fun r a m ↦ (smul_comm r a m).symm)
  rsmul := LinearMap.mk₂ K (fun m a ↦ MulOpposite.op a • m)
    (fun m₁ m₂ a ↦ smul_add (MulOpposite.op a) m₁ m₂)
    (fun r m a ↦ (smul_comm r (MulOpposite.op a) m).symm)
    (fun m a b ↦ (MulOpposite.op_add a b).symm ▸ add_smul (MulOpposite.op a) (MulOpposite.op b) m)
    (fun r m a ↦ (MulOpposite.op_smul r a).symm ▸ smul_assoc r (MulOpposite.op a) m)
  lsmul_mul' a a' m := mul_smul a a' m
  rsmul_lsmul' a m a' := (smul_comm a (MulOpposite.op a') m).symm
  rsmul_mul' m a a' := (mul_smul (MulOpposite.op a') (MulOpposite.op a) m).symm

@[simp, grind =]
theorem ofModule_self_eq_adjoint (K A : Type*) [CommSemiring K] [Semiring A] [Algebra K A] :
    ofModule K A A = adjoint K A := by ext a b <;> rfl

end AssocBimodule

/-- An associative algebra $A$ is non-degenerate if both its left and right annihilators vanish:
$(\forall b, a b = 0) \implies a = 0$ and $(\forall b, b a = 0) \implies a = 0$. -/
def IsNonDegenerateAlg (A : Type*) [NonUnitalNonAssocSemiring A] : Prop :=
  (∀ a : A, (∀ b : A, a * b = 0) → a = 0) ∧ (∀ a : A, (∀ b : A, b * a = 0) → a = 0)

lemma isNonDegenerateAlg_def (A : Type*) [NonUnitalNonAssocSemiring A] :
    IsNonDegenerateAlg A =
      ((∀ a : A, (∀ b : A, a * b = 0) → a = 0) ∧ (∀ a : A, (∀ b : A, b * a = 0) → a = 0)) := rfl

@[simp, grind =]
lemma isNonDegenerateAlg_iff (A : Type*) [NonUnitalNonAssocSemiring A] :
    IsNonDegenerateAlg A ↔
      (∀ a : A, (∀ b : A, a * b = 0) → a = 0) ∧ (∀ a : A, (∀ b : A, b * a = 0) → a = 0) := Iff.rfl

/-- An associative algebra $A$ is non-degenerate if and only if its adjoint bimodule is faithful. -/
theorem isNonDegenerateAlg_iff_isFaithful_adjoint (K A : Type*) [CommSemiring K]
    [NonUnitalSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    IsNonDegenerateAlg A ↔ (AssocBimodule.adjoint K A).IsFaithful := Iff.rfl

/-- Every unital semiring is non-degenerate. -/
theorem isNonDegenerateAlg_of_semiring (A : Type*) [Semiring A] : IsNonDegenerateAlg A :=
  ⟨fun a h ↦ by simpa only [mul_one] using h 1, fun a h ↦ by simpa only [one_mul] using h 1⟩

section RelRotaBaxterPredicates

variable {K A M : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [AddCommMonoid M] [Module K M]

/-- A relative Rota–Baxter ($\mathcal{O}$-) operator from an associative $A$-bimodule `B` to `A`
is a $K$-linear map $T : M \to_K A$ satisfying
$T(m) T(m') = T(T(m) \triangleright m' + m \triangleleft T(m'))$ for all $m, m' \in M$. -/
def IsRelRotaBaxterOperator (B : AssocBimodule K A M) (T : M →ₗ[K] A) : Prop :=
  ∀ m m' : M, T m * T m' = T (B.lsmul (T m) m' + B.rsmul m (T m'))

lemma isRelRotaBaxterOperator_def (B : AssocBimodule K A M) (T : M →ₗ[K] A) :
    IsRelRotaBaxterOperator B T =
      ∀ m m' : M, T m * T m' = T (B.lsmul (T m) m' + B.rsmul m (T m')) := rfl

@[simp, grind =]
lemma isRelRotaBaxterOperator_iff (B : AssocBimodule K A M) (T : M →ₗ[K] A) :
    IsRelRotaBaxterOperator B T ↔
      ∀ m m' : M, T m * T m' = T (B.lsmul (T m) m' + B.rsmul m (T m')) := Iff.rfl

lemma isRelRotaBaxterOperator_zero (B : AssocBimodule K A M) :
    IsRelRotaBaxterOperator B (0 : M →ₗ[K] A) :=
  fun _ _ ↦ by simp only [LinearMap.zero_apply, zero_mul]

@[grind =]
theorem isRelRotaBaxterOperator_adjoint_iff [IsScalarTower K A A] [SMulCommClass K A A]
    (P : A →ₗ[K] A) :
    IsRelRotaBaxterOperator (AssocBimodule.adjoint K A) P ↔ IsRotaBaxterOperator (0 : K) P :=
  (isRotaBaxterOperator_zero_weight_iff P).symm

end RelRotaBaxterPredicates

/-- Bundled relative Rota–Baxter ($\mathcal{O}$-) operator associated to `B`. -/
structure RelRotaBaxterOperator {K A M : Type*} [CommSemiring K] [NonUnitalSemiring A]
    [Module K A] [AddCommMonoid M] [Module K M] (B : AssocBimodule K A M) extends M →ₗ[K] A where
  /-- The $\mathcal{O}$-operator identity
  $T(m) T(m') = T(T(m) \triangleright m' + m \triangleleft T(m'))$. -/
  map_mul_map' : ∀ m m' : M,
    toFun m * toFun m' = toFun (B.lsmul (toFun m) m' + B.rsmul m (toFun m'))

end AssociativeBimodules

/-! ### 3. Associative Nijenhuis Operators -/

section NijenhuisOperators

variable {K A : Type*} [Semiring K] [NonUnitalNonAssocRing A] [Module K A]

/-- An associative Nijenhuis operator on a ring $A$ is a $K$-linear endomorphism $N : A \to_K A$
satisfying $N(x) N(y) = N(N(x) y + x N(y) - N(x y))$ for all $x, y \in A$. -/
def IsNijenhuisOp (N : A →ₗ[K] A) : Prop :=
  ∀ x y : A, N x * N y = N (N x * y + x * N y - N (x * y))

lemma isNijenhuisOp_def (N : A →ₗ[K] A) :
    IsNijenhuisOp N = ∀ x y : A, N x * N y = N (N x * y + x * N y - N (x * y)) := rfl

@[simp, grind =]
lemma isNijenhuisOp_iff (N : A →ₗ[K] A) :
    IsNijenhuisOp N ↔ ∀ x y : A, N x * N y = N (N x * y + x * N y - N (x * y)) := Iff.rfl

end NijenhuisOperators

/-! ### 4. Bilinear Associativity, Left-Symmetry, and Mathlib Bridges -/

section BilinearAlgebras

variable {K U : Type*} [CommRing K] [AddCommGroup U] [Module K U]

/-- Associator $(u \cdot v) \cdot w - u \cdot (v \cdot w)$ of a $K$-bilinear multiplication
`mul : U →ₗ[K] U →ₗ[K] U`. -/
def mulAssociator (mul : U →ₗ[K] U →ₗ[K] U) (u v w : U) : U :=
  mul (mul u v) w - mul u (mul v w)

lemma mulAssociator_def (mul : U →ₗ[K] U →ₗ[K] U) (u v w : U) :
    mulAssociator mul u v w = mul (mul u v) w - mul u (mul v w) := rfl

@[simp, grind =]
lemma mulAssociator_apply (mul : U →ₗ[K] U →ₗ[K] U) (u v w : U) :
    mulAssociator mul u v w = mul (mul u v) w - mul u (mul v w) := rfl

/-- Associativity of a $K$-bilinear multiplication `mul`. -/
def IsAssociative (mul : U →ₗ[K] U →ₗ[K] U) : Prop :=
  ∀ u v w : U, mul (mul u v) w = mul u (mul v w)

lemma isAssociative_def (mul : U →ₗ[K] U →ₗ[K] U) :
    IsAssociative mul ↔ ∀ u v w : U, mul (mul u v) w = mul u (mul v w) := Iff.rfl

@[simp, grind =]
lemma isAssociative_iff (mul : U →ₗ[K] U →ₗ[K] U) :
    IsAssociative mul ↔ ∀ u v w : U, mul (mul u v) w = mul u (mul v w) := Iff.rfl

/-- Left-symmetry (left pre-Lie identity, Definition 2.3, Equation (3)):
$(u \cdot v) \cdot w - u \cdot (v \cdot w) = (v \cdot u) \cdot w - v \cdot (u \cdot w)$. -/
def IsLeftSymmetric (mul : U →ₗ[K] U →ₗ[K] U) : Prop :=
  ∀ u v w : U, mulAssociator mul u v w = mulAssociator mul v u w

lemma isLeftSymmetric_def (mul : U →ₗ[K] U →ₗ[K] U) :
    IsLeftSymmetric mul ↔ ∀ u v w : U, mulAssociator mul u v w = mulAssociator mul v u w :=
  Iff.rfl

@[simp, grind =]
lemma isLeftSymmetric_iff (mul : U →ₗ[K] U →ₗ[K] U) :
    IsLeftSymmetric mul ↔
      ∀ u v w : U, mul (mul u v) w - mul u (mul v w) = mul (mul v u) w - mul v (mul u w) :=
  Iff.rfl

/-- Type wrapper equipping a $K$-module `U` with a $K$-bilinear multiplication `mul` as a
`NonUnitalNonAssocRing`, bridging to Mathlib's `NonUnitalRing`, `LeftPreLieRing`, and
`LeftPreLieAlgebra`. -/
@[ext]
structure BilinAlg (mul : U →ₗ[K] U →ₗ[K] U) where
  /-- Underlying vector in `U`. -/
  val : U

namespace BilinAlg

variable {mul : U →ₗ[K] U →ₗ[K] U}

instance : Zero (BilinAlg mul) := ⟨⟨0⟩⟩
instance : Inhabited (BilinAlg mul) := ⟨0⟩
instance : Add (BilinAlg mul) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (BilinAlg mul) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (BilinAlg mul) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ (BilinAlg mul) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ (BilinAlg mul) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
instance : SMul K (BilinAlg mul) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance : Mul (BilinAlg mul) := ⟨fun x y ↦ ⟨mul x.val y.val⟩⟩

@[simp, grind =] lemma zero_val : (0 : BilinAlg mul).val = 0 := rfl
@[simp, grind =] lemma add_val (x y : BilinAlg mul) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] lemma neg_val (x : BilinAlg mul) : (-x).val = -x.val := rfl
@[simp, grind =] lemma sub_val (x y : BilinAlg mul) : (x - y).val = x.val - y.val := rfl
@[simp] lemma nsmul_val (n : ℕ) (x : BilinAlg mul) : (n • x).val = n • x.val := rfl
@[simp] lemma zsmul_val (z : ℤ) (x : BilinAlg mul) : (z • x).val = z • x.val := rfl
@[simp, grind =] lemma smul_val (r : K) (x : BilinAlg mul) : (r • x).val = r • x.val := rfl
@[simp, grind =] lemma mul_val (x y : BilinAlg mul) : (x * y).val = mul x.val y.val := rfl

instance instAddCommGroup : AddCommGroup (BilinAlg mul) where
  add_assoc x y z := by ext; simp [add_assoc]
  zero_add x := by ext; simp
  add_zero x := by ext; simp
  nsmul n x := n • x
  nsmul_zero x := by ext; simp
  nsmul_succ n x := by ext; simp [add_smul]
  zsmul z x := z • x
  zsmul_zero' x := by ext; simp
  zsmul_succ' n x := by ext; simp [add_smul]
  zsmul_neg' n x := by ext; simp [Nat.succ_eq_add_one, add_smul]
  neg_add_cancel x := by ext; simp
  add_comm x y := by ext; simp [add_comm]
  sub_eq_add_neg x y := by ext; simp [sub_eq_add_neg]

instance instModule : Module K (BilinAlg mul) where
  one_smul x := by ext; simp
  mul_smul r s x := by ext; simp [mul_smul]
  smul_zero r := by ext; simp
  smul_add r x y := by ext; simp
  add_smul r s x := by ext; simp [add_smul]
  zero_smul x := by ext; simp

instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (BilinAlg mul) where
  left_distrib x y z := by ext; simp
  right_distrib x y z := by ext; simp
  zero_mul x := by ext; simp
  mul_zero x := by ext; simp

instance instIsScalarTower : IsScalarTower K (BilinAlg mul) (BilinAlg mul) :=
  ⟨fun _ _ _ ↦ by ext; simp⟩

instance instSMulCommClass : SMulCommClass K (BilinAlg mul) (BilinAlg mul) :=
  ⟨fun _ _ _ ↦ by ext; simp⟩

/-- A left-symmetric bilinear product makes `BilinAlg mul` a Mathlib `LeftPreLieRing`. -/
@[instance_reducible]
def leftPreLieRing (h : IsLeftSymmetric mul) : LeftPreLieRing (BilinAlg mul) where
  assoc_symm' x y z := by
    ext; simp only [associator_apply, sub_val, mul_val]; exact h x.val y.val z.val

/-- A left-symmetric bilinear product makes `BilinAlg mul` a Mathlib `LeftPreLieAlgebra K`. -/
@[instance_reducible]
def leftPreLieAlgebra (h : IsLeftSymmetric mul) :
    @LeftPreLieAlgebra K _ (BilinAlg mul) (leftPreLieRing h) :=
  @LeftPreLieAlgebra.mk K _ (BilinAlg mul) (leftPreLieRing h) _ _ _

/-- An associative bilinear product makes `BilinAlg mul` a Mathlib `NonUnitalRing`. -/
@[instance_reducible]
def nonUnitalRing (h : IsAssociative mul) : NonUnitalRing (BilinAlg mul) where
  mul_assoc x y z := by ext; simp only [mul_val]; exact h x.val y.val z.val

end BilinAlg

end BilinearAlgebras

/-! ### 5. Loday Dendriform and Loday–Ronco Tridendriform Algebras -/

section DendriformAndTridendriform

section DendriformPredicates

variable {K A : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]

/-- Loday's three dendriform identities for $K$-bilinear operations $(\prec, \succ)$ on $A$. -/
def IsDendriformPair (prec succ : A →ₗ[K] A →ₗ[K] A) : Prop :=
  (∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z)) ∧
    (∀ x y z : A, prec (succ x y) z = succ x (prec y z)) ∧
    (∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y) z)

lemma isDendriformPair_def (prec succ : A →ₗ[K] A →ₗ[K] A) :
    IsDendriformPair prec succ =
      ((∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z)) ∧
        (∀ x y z : A, prec (succ x y) z = succ x (prec y z)) ∧
        (∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y) z)) := rfl

@[simp, grind =]
lemma isDendriformPair_iff (prec succ : A →ₗ[K] A →ₗ[K] A) :
    IsDendriformPair prec succ ↔
      (∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z)) ∧
        (∀ x y z : A, prec (succ x y) z = succ x (prec y z)) ∧
        (∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y) z) := Iff.rfl

theorem isDendriformPair_zero :
    IsDendriformPair (0 : A →ₗ[K] A →ₗ[K] A) (0 : A →ₗ[K] A →ₗ[K] A) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

end DendriformPredicates

/-- Bundled Loday dendriform algebra structure on a $K$-module $A$. -/
@[ext]
structure DendriformAlgebra (K A : Type*) [CommSemiring K] [AddCommMonoid A] [Module K A] where
  /-- Left dendriform operation $\prec$. -/
  prec : A →ₗ[K] A →ₗ[K] A
  /-- Right dendriform operation $\succ$. -/
  succ : A →ₗ[K] A →ₗ[K] A
  /-- $(x \prec y) \prec z = x \prec (y \prec z + y \succ z)$. -/
  prec_prec' : ∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z)
  /-- $(x \succ y) \prec z = x \succ (y \prec z)$. -/
  prec_succ' : ∀ x y z : A, prec (succ x y) z = succ x (prec y z)
  /-- $x \succ (y \succ z) = (x \prec y + x \succ y) \succ z$. -/
  succ_succ' : ∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y) z

namespace DendriformAlgebra

variable {K A : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]

lemma prec_prec (D : DendriformAlgebra K A) (x y z : A) :
    D.prec (D.prec x y) z = D.prec x (D.prec y z + D.succ y z) := D.prec_prec' x y z
lemma prec_succ (D : DendriformAlgebra K A) (x y z : A) :
    D.prec (D.succ x y) z = D.succ x (D.prec y z) := D.prec_succ' x y z
lemma succ_succ (D : DendriformAlgebra K A) (x y z : A) :
    D.succ x (D.succ y z) = D.succ (D.prec x y + D.succ x y) z := D.succ_succ' x y z

theorem isDendriformPair (D : DendriformAlgebra K A) : IsDendriformPair D.prec D.succ :=
  ⟨D.prec_prec', D.prec_succ', D.succ_succ'⟩

def ofIsDendriformPair (prec succ : A →ₗ[K] A →ₗ[K] A) (h : IsDendriformPair prec succ) :
    DendriformAlgebra K A := ⟨prec, succ, h.1, h.2.1, h.2.2⟩

@[simp, grind =] lemma ofIsDendriformPair_prec (prec succ : A →ₗ[K] A →ₗ[K] A)
    (h : IsDendriformPair prec succ) : (ofIsDendriformPair prec succ h).prec = prec := rfl
@[simp, grind =] lemma ofIsDendriformPair_succ (prec succ : A →ₗ[K] A →ₗ[K] A)
    (h : IsDendriformPair prec succ) : (ofIsDendriformPair prec succ h).succ = succ := rfl

instance instZero : Zero (DendriformAlgebra K A) := ⟨ofIsDendriformPair 0 0 isDendriformPair_zero⟩
instance instInhabited : Inhabited (DendriformAlgebra K A) := ⟨0⟩

/-- Total multiplication $x \star y = x \prec y + x \succ y$ of a dendriform algebra. -/
def totalMul (D : DendriformAlgebra K A) : A →ₗ[K] A →ₗ[K] A := D.prec + D.succ

lemma totalMul_def (D : DendriformAlgebra K A) : D.totalMul = D.prec + D.succ := rfl
@[simp, grind =] lemma totalMul_apply (D : DendriformAlgebra K A) (x y : A) :
    D.totalMul x y = D.prec x y + D.succ x y := rfl

/-- Loday's total associativity theorem: `D.totalMul` is associative. -/
theorem totalMul_assoc (D : DendriformAlgebra K A) (x y z : A) :
    D.totalMul (D.totalMul x y) z = D.totalMul x (D.totalMul y z) := by
  simp only [totalMul_apply, map_add, LinearMap.add_apply]
  rw [D.prec_prec x y z, D.prec_succ x y z, D.succ_succ x y z]
  simp only [map_add, LinearMap.add_apply]
  abel

/-- Wrapper equipping `A` with the associative `NonUnitalSemiring` multiplication `D.totalMul`. -/
@[ext]
structure Assoc (D : DendriformAlgebra K A) where
  /-- Underlying element of `A`. -/
  val : A

namespace Assoc

variable {D : DendriformAlgebra K A}

lemma val_injective : Function.Injective (val : D.Assoc → A) := fun _ _ ↦ Assoc.ext

instance : Zero D.Assoc := ⟨⟨0⟩⟩
instance : Inhabited D.Assoc := ⟨0⟩
instance : Add D.Assoc := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance {S : Type*} [SMul S A] : SMul S D.Assoc := ⟨fun s x ↦ ⟨s • x.val⟩⟩
instance : Mul D.Assoc := ⟨fun x y ↦ ⟨D.totalMul x.val y.val⟩⟩

@[simp, grind =] lemma zero_val : (0 : D.Assoc).val = 0 := rfl
@[simp, grind =] lemma add_val (x y : D.Assoc) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] lemma smul_val {S : Type*} [SMul S A] (s : S) (x : D.Assoc) :
    (s • x).val = s • x.val := rfl
@[simp, grind =] lemma mul_val (x y : D.Assoc) : (x * y).val = D.totalMul x.val y.val := rfl

instance instAddCommMonoid : AddCommMonoid D.Assoc :=
  val_injective.addCommMonoid val rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance instNonUnitalSemiring : NonUnitalSemiring D.Assoc where
  __ := instAddCommMonoid
  mul := (· * ·)
  left_distrib x y z := Assoc.ext (map_add (D.totalMul x.val) y.val z.val)
  right_distrib x y z := Assoc.ext (D.totalMul.map_add₂ x.val y.val z.val)
  zero_mul x := Assoc.ext (D.totalMul.map_zero₂ x.val)
  mul_zero x := Assoc.ext (map_zero (D.totalMul x.val))
  mul_assoc x y z := Assoc.ext (D.totalMul_assoc x.val y.val z.val)

instance instModule : Module K D.Assoc where
  one_smul x := Assoc.ext (one_smul K x.val)
  mul_smul r s x := Assoc.ext (mul_smul r s x.val)
  smul_zero r := Assoc.ext (smul_zero r)
  smul_add r x y := Assoc.ext (smul_add r x.val y.val)
  add_smul r s x := Assoc.ext (add_smul r s x.val)
  zero_smul x := Assoc.ext (zero_smul K x.val)

instance instIsScalarTower : IsScalarTower K D.Assoc D.Assoc where
  smul_assoc r x y := Assoc.ext (D.totalMul.map_smul₂ r x.val y.val)

instance instSMulCommClass : SMulCommClass K D.Assoc D.Assoc where
  smul_comm r x y := Assoc.ext ((D.totalMul x.val).map_smul r y.val).symm

end Assoc

end DendriformAlgebra

section TridendriformPredicates

variable {K A : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]

/-- Loday–Ronco's seven tridendriform identities for $(\prec, \succ, \cdot)$ on $A$. -/
def IsTridendriformTriple (prec succ dot : A →ₗ[K] A →ₗ[K] A) : Prop :=
  (∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z + dot y z)) ∧
    (∀ x y z : A, prec (succ x y) z = succ x (prec y z)) ∧
    (∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y + dot x y) z) ∧
    (∀ x y z : A, dot (succ x y) z = succ x (dot y z)) ∧
    (∀ x y z : A, dot (prec x y) z = dot x (succ y z)) ∧
    (∀ x y z : A, prec (dot x y) z = dot x (prec y z)) ∧
    (∀ x y z : A, dot (dot x y) z = dot x (dot y z))

lemma isTridendriformTriple_def (prec succ dot : A →ₗ[K] A →ₗ[K] A) :
    IsTridendriformTriple prec succ dot =
      ((∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z + dot y z)) ∧
        (∀ x y z : A, prec (succ x y) z = succ x (prec y z)) ∧
        (∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y + dot x y) z) ∧
        (∀ x y z : A, dot (succ x y) z = succ x (dot y z)) ∧
        (∀ x y z : A, dot (prec x y) z = dot x (succ y z)) ∧
        (∀ x y z : A, prec (dot x y) z = dot x (prec y z)) ∧
        (∀ x y z : A, dot (dot x y) z = dot x (dot y z))) := rfl

@[simp, grind =]
lemma isTridendriformTriple_iff (prec succ dot : A →ₗ[K] A →ₗ[K] A) :
    IsTridendriformTriple prec succ dot ↔
      (∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z + dot y z)) ∧
        (∀ x y z : A, prec (succ x y) z = succ x (prec y z)) ∧
        (∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y + dot x y) z) ∧
        (∀ x y z : A, dot (succ x y) z = succ x (dot y z)) ∧
        (∀ x y z : A, dot (prec x y) z = dot x (succ y z)) ∧
        (∀ x y z : A, prec (dot x y) z = dot x (prec y z)) ∧
        (∀ x y z : A, dot (dot x y) z = dot x (dot y z)) := Iff.rfl

theorem isTridendriformTriple_zero :
    IsTridendriformTriple (0 : A →ₗ[K] A →ₗ[K] A) 0 0 :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem IsTridendriformTriple.leftDendriform {prec succ dot : A →ₗ[K] A →ₗ[K] A}
    (h : IsTridendriformTriple prec succ dot) : IsDendriformPair (prec + dot) succ := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.add_apply, map_add]
    rw [h₁ x y z, h₆ x y z, h₅ x y z, h₇ x y z]; simp only [map_add]; abel
  · simp only [LinearMap.add_apply, map_add, h₂ x y z, h₄ x y z]
  · rw [h₃ x y z]; simp only [LinearMap.add_apply, map_add]; abel

theorem IsTridendriformTriple.rightDendriform {prec succ dot : A →ₗ[K] A →ₗ[K] A}
    (h : IsTridendriformTriple prec succ dot) : IsDendriformPair prec (succ + dot) := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [h₁ x y z]; simp only [LinearMap.add_apply, map_add]; abel
  · simp only [LinearMap.add_apply, map_add, h₂ x y z, h₆ x y z]
  · simp only [LinearMap.add_apply, map_add]
    rw [h₃ x y z, ← h₄ x y z, ← h₅ x y z, ← h₇ x y z]
    simp only [map_add, LinearMap.add_apply]; abel

theorem IsDendriformPair.isTridendriformTriple_zero_dot {prec succ : A →ₗ[K] A →ₗ[K] A}
    (h : IsDendriformPair prec succ) : IsTridendriformTriple prec succ 0 := by
  rcases h with ⟨h₁, h₂, h₃⟩
  refine ⟨fun x y z ↦ ?_, h₂, fun x y z ↦ ?_, fun x _ _ ↦ ?_,
    fun _ _ _ ↦ rfl, fun _ _ z ↦ ?_, fun _ _ _ ↦ rfl⟩
  · simp only [LinearMap.zero_apply, add_zero, h₁ x y z]
  · simp only [LinearMap.zero_apply, add_zero, h₃ x y z]
  · simp only [LinearMap.zero_apply, map_zero]
  · simp only [LinearMap.zero_apply, prec.map_zero₂ z]

end TridendriformPredicates

/-- Bundled Loday–Ronco tridendriform algebra structure on a $K$-module $A$. -/
@[ext]
structure TridendriformAlgebra (K A : Type*) [CommSemiring K] [AddCommMonoid A] [Module K A] where
  /-- Left tridendriform operation $\prec$. -/
  prec : A →ₗ[K] A →ₗ[K] A
  /-- Right tridendriform operation $\succ$. -/
  succ : A →ₗ[K] A →ₗ[K] A
  /-- Middle associative operation $\cdot$. -/
  dot : A →ₗ[K] A →ₗ[K] A
  /-- $(x \prec y) \prec z = x \prec (y \prec z + y \succ z + y \cdot z)$. -/
  prec_prec' : ∀ x y z : A, prec (prec x y) z = prec x (prec y z + succ y z + dot y z)
  /-- $(x \succ y) \prec z = x \succ (y \prec z)$. -/
  prec_succ' : ∀ x y z : A, prec (succ x y) z = succ x (prec y z)
  /-- $x \succ (y \succ z) = (x \prec y + x \succ y + x \cdot y) \succ z$. -/
  succ_succ' : ∀ x y z : A, succ x (succ y z) = succ (prec x y + succ x y + dot x y) z
  /-- $(x \succ y) \cdot z = x \succ (y \cdot z)$. -/
  dot_succ' : ∀ x y z : A, dot (succ x y) z = succ x (dot y z)
  /-- $(x \prec y) \cdot z = x \cdot (y \succ z)$. -/
  dot_prec' : ∀ x y z : A, dot (prec x y) z = dot x (succ y z)
  /-- $(x \cdot y) \prec z = x \cdot (y \prec z)$. -/
  prec_dot' : ∀ x y z : A, prec (dot x y) z = dot x (prec y z)
  /-- $(x \cdot y) \cdot z = x \cdot (y \cdot z)$. -/
  dot_dot' : ∀ x y z : A, dot (dot x y) z = dot x (dot y z)

namespace TridendriformAlgebra

variable {K A : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]

theorem isTridendriformTriple (T : TridendriformAlgebra K A) :
    IsTridendriformTriple T.prec T.succ T.dot :=
  ⟨T.prec_prec', T.prec_succ', T.succ_succ', T.dot_succ', T.dot_prec', T.prec_dot', T.dot_dot'⟩

def ofIsTridendriformTriple (prec succ dot : A →ₗ[K] A →ₗ[K] A)
    (h : IsTridendriformTriple prec succ dot) : TridendriformAlgebra K A :=
  ⟨prec, succ, dot, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

@[simp, grind =] lemma ofIsTridendriformTriple_prec (prec succ dot : A →ₗ[K] A →ₗ[K] A)
    (h : IsTridendriformTriple prec succ dot) :
    (ofIsTridendriformTriple prec succ dot h).prec = prec := rfl
@[simp, grind =] lemma ofIsTridendriformTriple_succ (prec succ dot : A →ₗ[K] A →ₗ[K] A)
    (h : IsTridendriformTriple prec succ dot) :
    (ofIsTridendriformTriple prec succ dot h).succ = succ := rfl
@[simp, grind =] lemma ofIsTridendriformTriple_dot (prec succ dot : A →ₗ[K] A →ₗ[K] A)
    (h : IsTridendriformTriple prec succ dot) :
    (ofIsTridendriformTriple prec succ dot h).dot = dot := rfl

instance instZero : Zero (TridendriformAlgebra K A) :=
  ⟨ofIsTridendriformTriple 0 0 0 isTridendriformTriple_zero⟩
instance instInhabited : Inhabited (TridendriformAlgebra K A) := ⟨0⟩

/-- Total multiplication $x \star' y = x \prec y + x \succ y + x \cdot y$. -/
def totalMul (T : TridendriformAlgebra K A) : A →ₗ[K] A →ₗ[K] A := T.prec + T.succ + T.dot

@[simp, grind =] lemma totalMul_apply (T : TridendriformAlgebra K A) (x y : A) :
    T.totalMul x y = T.prec x y + T.succ x y + T.dot x y := rfl

/-- Left dendriform folding `(T.prec + T.dot, T.succ)` of a tridendriform algebra. -/
def toLeftDendriform (T : TridendriformAlgebra K A) : DendriformAlgebra K A :=
  DendriformAlgebra.ofIsDendriformPair (T.prec + T.dot) T.succ
    T.isTridendriformTriple.leftDendriform

@[simp, grind =] lemma toLeftDendriform_prec_apply (T : TridendriformAlgebra K A) (x y : A) :
    T.toLeftDendriform.prec x y = T.prec x y + T.dot x y := rfl
@[simp, grind =] lemma toLeftDendriform_succ_apply (T : TridendriformAlgebra K A) (x y : A) :
    T.toLeftDendriform.succ x y = T.succ x y := rfl

/-- Right dendriform folding `(T.prec, T.succ + T.dot)` of a tridendriform algebra. -/
def toRightDendriform (T : TridendriformAlgebra K A) : DendriformAlgebra K A :=
  DendriformAlgebra.ofIsDendriformPair T.prec (T.succ + T.dot)
    T.isTridendriformTriple.rightDendriform

@[simp, grind =] lemma toRightDendriform_prec_apply (T : TridendriformAlgebra K A) (x y : A) :
    T.toRightDendriform.prec x y = T.prec x y := rfl
@[simp, grind =] lemma toRightDendriform_succ_apply (T : TridendriformAlgebra K A) (x y : A) :
    T.toRightDendriform.succ x y = T.succ x y + T.dot x y := rfl

lemma toLeftDendriform_totalMul (T : TridendriformAlgebra K A) :
    T.toLeftDendriform.totalMul = T.totalMul := by
  ext x y
  simp only [DendriformAlgebra.totalMul_apply, toLeftDendriform_prec_apply,
    toLeftDendriform_succ_apply, totalMul_apply]; abel

/-- Loday–Ronco total associativity theorem: `T.totalMul` is associative. -/
theorem totalMul_assoc (T : TridendriformAlgebra K A) (x y z : A) :
    T.totalMul (T.totalMul x y) z = T.totalMul x (T.totalMul y z) := by
  rw [← T.toLeftDendriform_totalMul]; exact T.toLeftDendriform.totalMul_assoc x y z

end TridendriformAlgebra

section Ring

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

/-- Induced left pre-Lie product $x \ast y = x \succ y - y \prec x$ of a dendriform algebra. -/
def DendriformAlgebra.preLie (D : DendriformAlgebra K A) : A →ₗ[K] A →ₗ[K] A :=
  D.succ - D.prec.flip

lemma DendriformAlgebra.preLie_def (D : DendriformAlgebra K A) :
    D.preLie = D.succ - D.prec.flip := rfl

@[simp, grind =]
lemma DendriformAlgebra.preLie_apply (D : DendriformAlgebra K A) (x y : A) :
    D.preLie x y = D.succ x y - D.prec y x := rfl

/-- Left-symmetry of `D.preLie` for any dendriform algebra over a commutative ring. -/
theorem DendriformAlgebra.preLie_assoc_symm (D : DendriformAlgebra K A) (x y z : A) :
    D.preLie (D.preLie x y) z - D.preLie x (D.preLie y z) =
      D.preLie (D.preLie y x) z - D.preLie y (D.preLie x z) := by
  simp only [preLie_apply, map_sub, LinearMap.sub_apply]
  rw [D.succ_succ x y z, D.succ_succ y x z, D.prec_prec z y x, D.prec_prec z x y,
    D.prec_succ y z x, D.prec_succ x z y]
  simp only [map_add, LinearMap.add_apply]; abel

end Ring

end DendriformAndTridendriform

end Papers.arxiv_1710_05232
