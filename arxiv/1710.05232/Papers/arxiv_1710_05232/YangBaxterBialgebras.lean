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
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# $\mathcal{O}$-Operator Systems, Associative Yang–Baxter Pairs, and Covariant Bialgebras

Formalization of Definition 2.4 and Section 4 of Tianshui Ma, Abdenacer Makhlouf, and Sergei
Silvestrov, *Curved $\mathcal{O}$-operator systems* (`arXiv:1710.05232v2`, *Comm. Algebra* 52(12)
(2024), 5186–5202): dual bimodules $(M^*, \blacktriangleright, \blacktriangleleft)$ and
$(A^*, \bullet_\ell, \bullet_r)$, the tensor-to-operator maps $r, r^t : M^* \to M$ and
skew-symmetry, associative Yang–Baxter pairs and the Frobenius–separability equation, the
characterization of associative Yang–Baxter pairs as $\mathcal{O}$-operator systems on the dual
adjoint bimodule (Theorem 4.1, Corollary 4.2), Brzeziński's coboundary covariant bialgebra
construction and its equivalence with skew-symmetric $\mathcal{O}$-operator systems
(Corollary 4.3), and nontrivial concrete witnesses and separation examples.

All tensor-dual equivalence theorems hold over any commutative ring $K$ and any free $K$-module
algebra $A$ (`[Module.Free K A]`), which is satisfied automatically by every vector space (finite-
or infinite-dimensional) over any field $K$.

## Main declarations

- `tensorToMap`, `tensorToMapTranspose`, `IsSkewSymmetricTensor`,
  `isSkewSymmetricTensor_iff_tensorToMap_eq_neg_transpose`: induced dual linear maps
  $r, r^t : M^* \to M$ and skew-symmetry $r = -r^t$ (Equation (44)).
- `dualBimodule`, `dualAdjointBimodule`: dual $A$-bimodule $(M^*, \blacktriangleright,
  \blacktriangleleft)$ and dual adjoint bimodule $(A^*, \bullet_\ell, \bullet_r)$
  (Equations (45) and (48)).
- `mul13_12`, `mul12_23`, `mul23_13`, `aybPairFst`, `aybPairSnd`, `IsAssocYangBaxterPair`,
  `IsAssocYangBaxter`, `IsFrobeniusSeparability`: associative Yang–Baxter pairs, the associative
  Yang–Baxter equation, and the Frobenius–separability equation (Definition 2.4, Equations (4)–(5)).
- `isAssocYangBaxterPair_iff_dual_eqs`, `isAssocYangBaxterPair_iff_isOOperatorPair`:
  Theorem 4.1(a)–(b) (Equations (46)–(47)).
- `isAssocYangBaxter_iff_isRelRotaBaxterOperator`,
  `isFrobeniusSeparability_iff_isOOperatorPair_zero`: Corollary 4.2(a)–(b).
- `coboundaryMap`, `IsCovariantBialgebra`, `IsAssocYangBaxterPair.isCovariantBialgebra`,
  `IsQuasitriangularCovariantBialgebra`, `isOOperatorPair_iff_isQuasitriangularCovariantBialgebra`:
  Brzeziński's covariant bialgebra construction and Corollary 4.3.
- `NonCommTwoDimAlg`, `HeisenbergThreeDimAlg`, `DualEpsAlg`, `nonCommTwoDim_ayb_witness`,
  `heisenberg_fs_and_aybPair_witness`, `dualEps_covariantBialgebra_not_quasitriangular`:
  nontrivial witnesses for AYBE, FS equation, distinct AYB pairs, and separation between covariant
  and quasitriangular covariant bialgebras.

## Source correspondence

- `CurvedOoperatorSystemsSubmCARev3.tex` (Section 2 & Section 4):
  - Definition 2.4, Equations (4)–(5): `aybPairFst`, `aybPairSnd`, `IsAssocYangBaxterPair`,
    `IsAssocYangBaxter`.
  - Equations (44)–(45), (48): `tensorToMap`, `tensorToMapTranspose`, `IsSkewSymmetricTensor`,
    `dualBimodule`, `dualAdjointBimodule`.
  - Theorem 4.1(a)–(b), Equations (46)–(47): `isAssocYangBaxterPair_iff_dual_eqs`,
    `isAssocYangBaxterPair_iff_isOOperatorPair`.
  - Corollary 4.2(a)–(b): `isAssocYangBaxter_iff_isRelRotaBaxterOperator`,
    `isFrobeniusSeparability_iff_isOOperatorPair_zero`.
  - Corollary 4.3: `coboundaryMap`, `IsCovariantBialgebra`,
    `IsAssocYangBaxterPair.isCovariantBialgebra`, `IsQuasitriangularCovariantBialgebra`,
    `isOOperatorPair_iff_isQuasitriangularCovariantBialgebra`.
-/

@[expose] public section

namespace Papers.arxiv_1710_05232

open scoped TensorProduct

/-! ### 1. Tensor-to-Operator Maps, Dual Pairings, and Free-Module Non-Degeneracy -/

section TensorDualMaps

variable {K M : Type*} [CommSemiring K] [AddCommMonoid M] [Module K M]

/-- Equation (44): linear map $r : M^* \to M$, $r(f) = r^1 \langle f, r^2 \rangle$, associated to
a 2-tensor $r \in M \otimes_K M$. -/
def tensorToMap : M ⊗[K] M →ₗ[K] Module.Dual K M →ₗ[K] M :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun m₁ m₂ ↦ (LinearMap.lsmul K M).flip m₁ ∘ₗ Module.Dual.eval K M m₂)
    (fun _ _ _ ↦ by ext f; simp)
    (fun _ _ _ ↦ by ext f; simp [smul_smul])
    (fun _ _ _ ↦ by ext f; simp)
    (fun _ _ _ ↦ by ext f; simp [mul_smul])

lemma tensorToMap_def :
    (tensorToMap : M ⊗[K] M →ₗ[K] Module.Dual K M →ₗ[K] M) =
      TensorProduct.lift (LinearMap.mk₂ K
        (fun m₁ m₂ ↦ (LinearMap.lsmul K M).flip m₁ ∘ₗ Module.Dual.eval K M m₂)
        (fun _ _ _ ↦ by ext f; simp)
        (fun _ _ _ ↦ by ext f; simp [smul_smul])
        (fun _ _ _ ↦ by ext f; simp)
        (fun _ _ _ ↦ by ext f; simp [mul_smul])) := rfl

@[simp, grind =]
lemma tensorToMap_tmul_apply (m₁ m₂ : M) (f : Module.Dual K M) :
    tensorToMap (m₁ ⊗ₜ[K] m₂) f = f m₂ • m₁ := rfl

/-- Equation (44): transposed linear map $r^t : M^* \to M$,
$r^t(f) = \langle f, r^1 \rangle r^2$, associated to a 2-tensor $r \in M \otimes_K M$. -/
def tensorToMapTranspose : M ⊗[K] M →ₗ[K] Module.Dual K M →ₗ[K] M :=
  tensorToMap ∘ₗ (TensorProduct.comm K M M).toLinearMap

lemma tensorToMapTranspose_def :
    (tensorToMapTranspose : M ⊗[K] M →ₗ[K] Module.Dual K M →ₗ[K] M) =
      tensorToMap ∘ₗ (TensorProduct.comm K M M).toLinearMap := rfl

@[simp, grind =]
lemma tensorToMapTranspose_tmul_apply (m₁ m₂ : M) (f : Module.Dual K M) :
    tensorToMapTranspose (m₁ ⊗ₜ[K] m₂) f = f m₁ • m₂ := rfl

lemma tensorToMapTranspose_eq_tensorToMap_comm (r : M ⊗[K] M) :
    tensorToMapTranspose r = tensorToMap (TensorProduct.comm K M M r) := rfl

/-- Canonical pairing $\langle f \otimes g, m_1 \otimes m_2 \rangle = f(m_1) g(m_2)$ on
$M \otimes_K M$. -/
def doubleDualPairing (f g : Module.Dual K M) : M ⊗[K] M →ₗ[K] K :=
  TensorProduct.lift <| LinearMap.mk₂ K (fun m₁ m₂ ↦ f m₁ * g m₂)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])

@[simp, grind =]
lemma doubleDualPairing_tmul (f g : Module.Dual K M) (m₁ m₂ : M) :
    doubleDualPairing f g (m₁ ⊗ₜ[K] m₂) = f m₁ * g m₂ := rfl

theorem doubleDualPairing_eq_apply_tensorToMap (f g : Module.Dual K M) (r : M ⊗[K] M) :
    doubleDualPairing f g r = f (tensorToMap r g) := by
  induction r using TensorProduct.inductionOn with
  | tmul m₁ m₂ => simp [mul_comm]
  | add x y ihx ihy => simp [ihx, ihy]

theorem doubleDualPairing_eq_apply_tensorToMapTranspose (f g : Module.Dual K M) (r : M ⊗[K] M) :
    doubleDualPairing f g r = g (tensorToMapTranspose r f) := by
  induction r using TensorProduct.inductionOn with
  | tmul m₁ m₂ => simp
  | add x y ihx ihy => simp [ihx, ihy]

/-- Canonical triple pairing $\langle f \otimes g \otimes h, (m_1 \otimes m_2) \otimes m_3 \rangle
= f(m_1) g(m_2) h(m_3)$ on $(M \otimes_K M) \otimes_K M$. -/
def tripleDualPairing (f g h : Module.Dual K M) : (M ⊗[K] M) ⊗[K] M →ₗ[K] K :=
  TensorProduct.lift <| LinearMap.mk₂ K (fun xy z ↦ doubleDualPairing f g xy * h z)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])

@[simp, grind =]
lemma tripleDualPairing_tmul (f g h : Module.Dual K M) (m₁ m₂ m₃ : M) :
    tripleDualPairing f g h ((m₁ ⊗ₜ[K] m₂) ⊗ₜ[K] m₃) = f m₁ * g m₂ * h m₃ := rfl

section FreeNonDegeneracy

variable [Module.Free K M]

/-- On any free $K$-module $M$, dual functionals separate points. -/
theorem eq_zero_of_forall_dual_eq_zero {m : M} (h : ∀ f : Module.Dual K M, f m = 0) : m = 0 := by
  let b := Module.Free.chooseBasis K M
  apply b.repr.injective
  ext i
  simpa only [Module.Basis.coord_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] using
    h (b.coord i)

/-- On any free $K$-module $M$, `doubleDualPairing` is non-degenerate on $M \otimes_K M$. -/
theorem eq_zero_of_forall_doubleDualPairing_eq_zero {r : M ⊗[K] M}
    (h : ∀ f g : Module.Dual K M, doubleDualPairing f g r = 0) : r = 0 := by
  let b := Module.Free.chooseBasis K M
  let b2 := b.tensorProduct b
  have hrepr : ∀ (t : M ⊗[K] M) i j,
      b2.repr t (i, j) = doubleDualPairing (b.coord i) (b.coord j) t := by
    intro t i j
    induction t using TensorProduct.inductionOn with
    | tmul m₁ m₂ =>
      simp only [b2, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
        doubleDualPairing_tmul, Module.Basis.coord_apply, mul_comm]
    | add x y ihx ihy => simp [ihx, ihy]
  apply b2.repr.injective
  ext ⟨i, j⟩
  rw [hrepr r i j, h (b.coord i) (b.coord j), map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- On any free $K$-module $M$, `tripleDualPairing` is non-degenerate on
$(M \otimes_K M) \otimes_K M$. -/
theorem eq_zero_of_forall_tripleDualPairing_eq_zero {t : (M ⊗[K] M) ⊗[K] M}
    (h : ∀ f g h' : Module.Dual K M, tripleDualPairing f g h' t = 0) : t = 0 := by
  let b := Module.Free.chooseBasis K M
  let b3 := (b.tensorProduct b).tensorProduct b
  have hrepr : ∀ (u : (M ⊗[K] M) ⊗[K] M) i j k,
      b3.repr u ((i, j), k) = tripleDualPairing (b.coord i) (b.coord j) (b.coord k) u := by
    intro u i j k
    induction u using TensorProduct.inductionOn with
    | tmul xy z =>
      induction xy using TensorProduct.inductionOn with
      | tmul x y =>
        simp only [b3, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
          tripleDualPairing_tmul, Module.Basis.coord_apply]
        ring
      | add x y ihx ihy =>
        simp only [TensorProduct.add_tmul, map_add, Finsupp.coe_add, Pi.add_apply, ihx, ihy]
    | add x y ihx ihy => simp [ihx, ihy]
  apply b3.repr.injective
  ext ⟨⟨i, j⟩, k⟩
  rw [hrepr t i j k, h (b.coord i) (b.coord j) (b.coord k), map_zero, Finsupp.coe_zero,
    Pi.zero_apply]

end FreeNonDegeneracy

end TensorDualMaps

section SkewSymmetric

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]

/-- A 2-tensor $r \in M \otimes_K M$ is skew-symmetric if $\tau(r) = -r$, where $\tau$ is the
tensor-flip isomorphism `TensorProduct.comm K M M`. -/
def IsSkewSymmetricTensor (r : M ⊗[K] M) : Prop :=
  TensorProduct.comm K M M r = -r

lemma isSkewSymmetricTensor_def (r : M ⊗[K] M) :
    IsSkewSymmetricTensor r = (TensorProduct.comm K M M r = -r) := rfl

@[simp, grind =]
lemma isSkewSymmetricTensor_iff (r : M ⊗[K] M) :
    IsSkewSymmetricTensor r ↔ TensorProduct.comm K M M r = -r := Iff.rfl

lemma isSkewSymmetricTensor_zero : IsSkewSymmetricTensor (0 : M ⊗[K] M) := by simp

lemma isSkewSymmetricTensor_tmul_sub (x y : M) :
    IsSkewSymmetricTensor (x ⊗ₜ[K] y - y ⊗ₜ[K] x) := by
  simp only [isSkewSymmetricTensor_iff, map_sub, TensorProduct.comm_tmul, neg_sub]

/-- If $r \in M \otimes_K M$ is skew-symmetric, then $r^t = -r$ as linear maps $M^* \to M$. -/
theorem IsSkewSymmetricTensor.tensorToMapTranspose_eq_neg {r : M ⊗[K] M}
    (hr : IsSkewSymmetricTensor r) :
    tensorToMapTranspose r = -tensorToMap r := by
  rw [tensorToMapTranspose_eq_tensorToMap_comm, hr, map_neg]

/-- On any free $K$-module $M$, `tensorToMap` is injective. -/
theorem tensorToMap_injective [Module.Free K M] :
    Function.Injective (tensorToMap : M ⊗[K] M →ₗ[K] Module.Dual K M →ₗ[K] M) := by
  intro r s h
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_doubleDualPairing_eq_zero
  intro f g
  rw [doubleDualPairing_eq_apply_tensorToMap, map_sub, LinearMap.sub_apply, h, sub_self, map_zero]

/-- On any free $K$-module $M$, $r \in M \otimes_K M$ is skew-symmetric if and only if
$r = -r^t$ as linear maps $M^* \to M$ (Section 4, Equation (44)). -/
theorem isSkewSymmetricTensor_iff_tensorToMap_eq_neg_transpose [Module.Free K M] (r : M ⊗[K] M) :
    IsSkewSymmetricTensor r ↔ tensorToMap r = -tensorToMapTranspose r := by
  refine ⟨fun hr ↦ by rw [hr.tensorToMapTranspose_eq_neg, neg_neg], fun h ↦ ?_⟩
  apply tensorToMap_injective
  rw [← tensorToMapTranspose_eq_tensorToMap_comm, map_neg, h, neg_neg]

end SkewSymmetric

/-! ### 2. Dual Bimodules and Associative Yang–Baxter Pairs -/

section DualBimodules

variable {K A M : Type*} [CommSemiring K] [NonUnitalSemiring A] [Module K A]
  [AddCommMonoid M] [Module K M]

/-- Equation (45): dual $A$-bimodule $(M^*, \blacktriangleright, \blacktriangleleft)$ of an
associative $A$-bimodule $(M, \triangleright, \triangleleft)$, defined by
$\langle a \blacktriangleright f, x \rangle = \langle f, x \triangleleft a \rangle$ and
$\langle f \blacktriangleleft a, x \rangle = \langle f, a \triangleright x \rangle$. -/
def dualBimodule (B : AssocBimodule K A M) : AssocBimodule K A (Module.Dual K M) where
  lsmul := LinearMap.mk₂ K (fun a f ↦ f.comp (B.rsmul.flip a))
    (fun _ _ _ ↦ by ext x; simp) (fun _ _ _ ↦ by ext x; simp)
    (fun _ _ _ ↦ by ext x; simp) (fun _ _ _ ↦ by ext x; simp)
  rsmul := LinearMap.mk₂ K (fun f a ↦ f.comp (B.lsmul a))
    (fun _ _ _ ↦ by ext x; simp) (fun _ _ _ ↦ by ext x; simp)
    (fun _ _ _ ↦ by ext x; simp) (fun _ _ _ ↦ by ext x; simp)
  lsmul_mul' a a' f := by ext x; simp [B.rsmul_mul]
  rsmul_lsmul' a f a' := by ext x; simp [B.rsmul_lsmul]
  rsmul_mul' f a a' := by ext x; simp [B.lsmul_mul]

@[simp, grind =] lemma dualBimodule_lsmul_apply (B : AssocBimodule K A M) (a : A)
    (f : Module.Dual K M) (x : M) :
    (dualBimodule B).lsmul a f x = f (B.rsmul x a) := rfl

@[simp, grind =] lemma dualBimodule_rsmul_apply (B : AssocBimodule K A M)
    (f : Module.Dual K M) (a : A) (x : M) :
    (dualBimodule B).rsmul f a x = f (B.lsmul a x) := rfl

variable (K A) in
/-- Equation (48): dual adjoint $A$-bimodule $(A^*, \bullet_\ell, \bullet_r)$ with
$\langle a \bullet_\ell f, b \rangle = \langle f, b a \rangle$ and
$\langle f \bullet_r a, b \rangle = \langle f, a b \rangle$. -/
def dualAdjointBimodule [IsScalarTower K A A] [SMulCommClass K A A] :
    AssocBimodule K A (Module.Dual K A) :=
  dualBimodule (AssocBimodule.adjoint K A)

@[simp, grind =] lemma dualAdjointBimodule_lsmul_apply [IsScalarTower K A A] [SMulCommClass K A A]
    (a : A) (f : Module.Dual K A) (b : A) :
    (dualAdjointBimodule K A).lsmul a f b = f (b * a) := rfl

@[simp, grind =] lemma dualAdjointBimodule_rsmul_apply [IsScalarTower K A A] [SMulCommClass K A A]
    (f : Module.Dual K A) (a : A) (b : A) :
    (dualAdjointBimodule K A).rsmul f a b = f (a * b) := rfl

end DualBimodules

section AYBPairs

variable {K A : Type*} [CommRing K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Triple tensor product $r_{13} s_{12} = (r^1 s^1 \otimes s^2) \otimes r^2$. -/
def mul13_12 : A ⊗[K] A →ₗ[K] A ⊗[K] A →ₗ[K] (A ⊗[K] A) ⊗[K] A :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun r₁ r₂ ↦ TensorProduct.lift <| LinearMap.mk₂ K
      (fun s₁ s₂ ↦ ((r₁ * s₁) ⊗ₜ[K] s₂) ⊗ₜ[K] r₂)
      (fun _ _ _ ↦ by simp [mul_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [mul_smul_comm, TensorProduct.smul_tmul'])
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [add_mul, TensorProduct.add_tmul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [smul_mul_assoc, TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.tmul_add])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.tmul_smul])

/-- Triple tensor product $r_{12} s_{23} = (r^1 \otimes r^2 s^1) \otimes s^2$. -/
def mul12_23 : A ⊗[K] A →ₗ[K] A ⊗[K] A →ₗ[K] (A ⊗[K] A) ⊗[K] A :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun r₁ r₂ ↦ TensorProduct.lift <| LinearMap.mk₂ K
      (fun s₁ s₂ ↦ (r₁ ⊗ₜ[K] (r₂ * s₁)) ⊗ₜ[K] s₂)
      (fun _ _ _ ↦ by simp [mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [mul_smul_comm, TensorProduct.tmul_smul, TensorProduct.smul_tmul'])
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul]))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.add_tmul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [add_mul, TensorProduct.tmul_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [smul_mul_assoc, TensorProduct.tmul_smul, TensorProduct.smul_tmul'])

/-- Triple tensor product $s_{23} r_{13} = (r^1 \otimes s^1) \otimes s^2 r^2$. -/
def mul23_13 : A ⊗[K] A →ₗ[K] A ⊗[K] A →ₗ[K] (A ⊗[K] A) ⊗[K] A :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun s₁ s₂ ↦ TensorProduct.lift <| LinearMap.mk₂ K
      (fun r₁ r₂ ↦ (r₁ ⊗ₜ[K] s₁) ⊗ₜ[K] (s₂ * r₂))
      (fun _ _ _ ↦ by simp [TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul'])
      (fun _ _ _ ↦ by simp [mul_add, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [mul_smul_comm, TensorProduct.tmul_smul]))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [TensorProduct.tmul_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [add_mul, TensorProduct.tmul_add])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [smul_mul_assoc, TensorProduct.tmul_smul])

@[simp, grind =] lemma mul13_12_tmul (r₁ r₂ s₁ s₂ : A) :
    mul13_12 (r₁ ⊗ₜ[K] r₂) (s₁ ⊗ₜ[K] s₂) = ((r₁ * s₁) ⊗ₜ[K] s₂) ⊗ₜ[K] r₂ := rfl
@[simp, grind =] lemma mul12_23_tmul (r₁ r₂ s₁ s₂ : A) :
    mul12_23 (r₁ ⊗ₜ[K] r₂) (s₁ ⊗ₜ[K] s₂) = (r₁ ⊗ₜ[K] (r₂ * s₁)) ⊗ₜ[K] s₂ := rfl
@[simp, grind =] lemma mul23_13_tmul (s₁ s₂ r₁ r₂ : A) :
    mul23_13 (s₁ ⊗ₜ[K] s₂) (r₁ ⊗ₜ[K] r₂) = (r₁ ⊗ₜ[K] s₁) ⊗ₜ[K] (s₂ * r₂) := rfl

/-- First associative Yang–Baxter pair defect $r_{13} r_{12} - r_{12} r_{23} + s_{23} r_{13}$
(Definition 2.4, Equation (4)). -/
def aybPairFst (r s : A ⊗[K] A) : (A ⊗[K] A) ⊗[K] A :=
  mul13_12 r r - mul12_23 r r + mul23_13 s r

/-- Second associative Yang–Baxter pair defect $s_{13} r_{12} - s_{12} s_{23} + s_{23} s_{13}$
(Definition 2.4, Equation (5)). -/
def aybPairSnd (r s : A ⊗[K] A) : (A ⊗[K] A) ⊗[K] A :=
  mul13_12 s r - mul12_23 s s + mul23_13 s s

lemma aybPairFst_def (r s : A ⊗[K] A) :
    aybPairFst r s = mul13_12 r r - mul12_23 r r + mul23_13 s r := rfl
lemma aybPairSnd_def (r s : A ⊗[K] A) :
    aybPairSnd r s = mul13_12 s r - mul12_23 s s + mul23_13 s s := rfl

/-- Definition 2.4, Equations (4)–(5): $(r, s)$ is an associative Yang–Baxter pair if
$r_{13} r_{12} - r_{12} r_{23} + s_{23} r_{13} = 0$ and
$s_{13} r_{12} - s_{12} s_{23} + s_{23} s_{13} = 0$. -/
def IsAssocYangBaxterPair (r s : A ⊗[K] A) : Prop :=
  aybPairFst r s = 0 ∧ aybPairSnd r s = 0

lemma isAssocYangBaxterPair_def (r s : A ⊗[K] A) :
    IsAssocYangBaxterPair r s = (aybPairFst r s = 0 ∧ aybPairSnd r s = 0) := rfl
@[simp, grind =] lemma isAssocYangBaxterPair_iff (r s : A ⊗[K] A) :
    IsAssocYangBaxterPair r s ↔ aybPairFst r s = 0 ∧ aybPairSnd r s = 0 := Iff.rfl

/-- Aguiar's associative Yang–Baxter equation: $r_{13} r_{12} - r_{12} r_{23} + r_{23} r_{13} = 0$.
-/
def IsAssocYangBaxter (r : A ⊗[K] A) : Prop := aybPairFst r r = 0

lemma isAssocYangBaxter_def (r : A ⊗[K] A) : IsAssocYangBaxter r = (aybPairFst r r = 0) := rfl
@[simp, grind =] lemma isAssocYangBaxter_iff (r : A ⊗[K] A) :
    IsAssocYangBaxter r ↔ aybPairFst r r = 0 := Iff.rfl

theorem isAssocYangBaxterPair_self_iff (r : A ⊗[K] A) :
    IsAssocYangBaxterPair r r ↔ IsAssocYangBaxter r := by
  simp only [isAssocYangBaxterPair_iff, isAssocYangBaxter_iff, aybPairFst, aybPairSnd, and_self]

/-- Corollary 4.2(b): the Frobenius–separability (FS) equation
$r_{12} r_{23} = r_{23} r_{13} = r_{13} r_{12}$. -/
def IsFrobeniusSeparability (r : A ⊗[K] A) : Prop :=
  mul12_23 r r = mul23_13 r r ∧ mul23_13 r r = mul13_12 r r

lemma isFrobeniusSeparability_def (r : A ⊗[K] A) :
    IsFrobeniusSeparability r = (mul12_23 r r = mul23_13 r r ∧ mul23_13 r r = mul13_12 r r) := rfl
@[simp, grind =] lemma isFrobeniusSeparability_iff (r : A ⊗[K] A) :
    IsFrobeniusSeparability r ↔ mul12_23 r r = mul23_13 r r ∧ mul23_13 r r = mul13_12 r r := Iff.rfl

theorem isFrobeniusSeparability_iff_aybPair_zero (r : A ⊗[K] A) :
    IsFrobeniusSeparability r ↔ IsAssocYangBaxterPair r 0 ∧ IsAssocYangBaxterPair 0 r := by
  simp only [isFrobeniusSeparability_iff, isAssocYangBaxterPair_iff, aybPairFst, aybPairSnd,
    map_zero, LinearMap.zero_apply, add_zero, zero_sub, sub_zero, and_true, true_and,
    sub_eq_zero, neg_add_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(h1.trans h2).symm, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h2.symm.trans h1.symm⟩⟩

/-! ### 3. Triple Dual Pairing Identities and Theorems 4.1 & 4.2 -/

lemma tripleDualPairing_mul13_12 (a' b' c' : Module.Dual K A) (r s : A ⊗[K] A) :
    tripleDualPairing a' b' c' (mul13_12 r s) = a' (tensorToMap r c' * tensorToMap s b') := by
  induction r using TensorProduct.inductionOn with
  | tmul r₁ r₂ =>
    induction s using TensorProduct.inductionOn with
    | tmul s₁ s₂ =>
      simp only [mul13_12_tmul, tripleDualPairing_tmul, tensorToMap_tmul_apply, smul_mul_assoc,
        mul_smul_comm, map_smul, smul_eq_mul]
      ring
    | add x y ihx ihy => simp [mul_add, ihx, ihy]
  | add x y ihx ihy => simp [add_mul, ihx, ihy]

lemma tripleDualPairing_mul12_23_left (a' b' c' : Module.Dual K A) (r s : A ⊗[K] A) :
    tripleDualPairing a' b' c' (mul12_23 r s) =
      a' (tensorToMap r ((dualAdjointBimodule K A).lsmul (tensorToMap s c') b')) := by
  induction r using TensorProduct.inductionOn with
  | tmul r₁ r₂ =>
    induction s using TensorProduct.inductionOn with
    | tmul s₁ s₂ =>
      simp only [mul12_23_tmul, tripleDualPairing_tmul, tensorToMap_tmul_apply,
        map_smul, LinearMap.smul_apply, dualAdjointBimodule_lsmul_apply, smul_eq_mul]
      ring
    | add x y ihx ihy => simp [ihx, ihy, add_mul]
  | add x y ihx ihy => simp [ihx, ihy]

lemma tripleDualPairing_mul23_13_left (a' b' c' : Module.Dual K A) (s r : A ⊗[K] A) :
    tripleDualPairing a' b' c' (mul23_13 s r) =
      a' (tensorToMap r ((dualAdjointBimodule K A).rsmul c' (tensorToMapTranspose s b'))) := by
  induction s using TensorProduct.inductionOn with
  | tmul s₁ s₂ =>
    induction r using TensorProduct.inductionOn with
    | tmul r₁ r₂ =>
      simp only [mul23_13_tmul, tripleDualPairing_tmul, tensorToMap_tmul_apply,
        tensorToMapTranspose_tmul_apply, map_smul,
        dualAdjointBimodule_rsmul_apply, smul_eq_mul]
      ring
    | add x y ihx ihy => simp [ihx, ihy]
  | add x y ihx ihy => simp [ihx, ihy]

lemma tripleDualPairing_mul13_12_right (a' b' c' : Module.Dual K A) (s r : A ⊗[K] A) :
    tripleDualPairing a' b' c' (mul13_12 s r) =
      c' (tensorToMapTranspose s ((dualAdjointBimodule K A).lsmul (tensorToMap r b') a')) := by
  induction s using TensorProduct.inductionOn with
  | tmul s₁ s₂ =>
    induction r using TensorProduct.inductionOn with
    | tmul r₁ r₂ =>
      simp only [mul13_12_tmul, tripleDualPairing_tmul, tensorToMap_tmul_apply,
        tensorToMapTranspose_tmul_apply, map_smul, LinearMap.smul_apply,
        dualAdjointBimodule_lsmul_apply, smul_eq_mul]
      ring
    | add x y ihx ihy => simp [ihx, ihy, add_mul]
  | add x y ihx ihy => simp [ihx, ihy]

lemma tripleDualPairing_mul12_23_right (a' b' c' : Module.Dual K A) (s t : A ⊗[K] A) :
    tripleDualPairing a' b' c' (mul12_23 s t) =
      c' (tensorToMapTranspose t
        ((dualAdjointBimodule K A).rsmul b' (tensorToMapTranspose s a'))) := by
  induction s using TensorProduct.inductionOn with
  | tmul s₁ s₂ =>
    induction t using TensorProduct.inductionOn with
    | tmul t₁ t₂ =>
      simp only [mul12_23_tmul, tripleDualPairing_tmul, tensorToMapTranspose_tmul_apply,
        map_smul, dualAdjointBimodule_rsmul_apply, smul_eq_mul]
      ring
    | add x y ihx ihy => simp [ihx, ihy]
  | add x y ihx ihy => simp [ihx, ihy]

lemma tripleDualPairing_mul23_13_right (a' b' c' : Module.Dual K A) (s t : A ⊗[K] A) :
    tripleDualPairing a' b' c' (mul23_13 s t) =
      c' (tensorToMapTranspose s b' * tensorToMapTranspose t a') := by
  induction s using TensorProduct.inductionOn with
  | tmul s₁ s₂ =>
    induction t using TensorProduct.inductionOn with
    | tmul t₁ t₂ =>
      simp only [mul23_13_tmul, tripleDualPairing_tmul, tensorToMapTranspose_tmul_apply,
        smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
      ring
    | add x y ihx ihy => simp [mul_add, ihx, ihy]
  | add x y ihx ihy => simp [add_mul, ihx, ihy]

theorem tripleDualPairing_aybPairFst (a' b' c' : Module.Dual K A) (r s : A ⊗[K] A) :
    tripleDualPairing a' b' c' (aybPairFst r s) =
      a' (tensorToMap r c' * tensorToMap r b' -
        tensorToMap r ((dualAdjointBimodule K A).lsmul (tensorToMap r c') b') +
        tensorToMap r ((dualAdjointBimodule K A).rsmul c' (tensorToMapTranspose s b'))) := by
  simp only [aybPairFst, map_add, map_sub, tripleDualPairing_mul13_12,
    tripleDualPairing_mul12_23_left, tripleDualPairing_mul23_13_left]

theorem tripleDualPairing_aybPairSnd (a' b' c' : Module.Dual K A) (r s : A ⊗[K] A) :
    tripleDualPairing a' b' c' (aybPairSnd r s) =
      c' (tensorToMapTranspose s ((dualAdjointBimodule K A).lsmul (tensorToMap r b') a') -
        tensorToMapTranspose s ((dualAdjointBimodule K A).rsmul b' (tensorToMapTranspose s a')) +
        tensorToMapTranspose s b' * tensorToMapTranspose s a') := by
  simp only [aybPairSnd, map_add, map_sub, tripleDualPairing_mul13_12_right,
    tripleDualPairing_mul12_23_right, tripleDualPairing_mul23_13_right]

/-- Theorem 4.1(a), Equations (46)–(47): over any free $K$-module algebra $A$ (in particular any
associative algebra over a field $K$), $(r, s)$ is an associative Yang–Baxter pair if and only if
$r(a^*) r(b^*) = r(r(a^*) \bullet_\ell b^*) - r(a^* \bullet_r s^t(b^*))$ and
$s^t(a^*) s^t(b^*) = -s^t(r(a^*) \bullet_\ell b^*) + s^t(a^* \bullet_r s^t(b^*))$ for all
$a^*, b^* \in A^*$. -/
theorem isAssocYangBaxterPair_iff_dual_eqs [Module.Free K A] (r s : A ⊗[K] A) :
    IsAssocYangBaxterPair r s ↔
      (∀ f g : Module.Dual K A,
        tensorToMap r f * tensorToMap r g =
          tensorToMap r ((dualAdjointBimodule K A).lsmul (tensorToMap r f) g) -
            tensorToMap r ((dualAdjointBimodule K A).rsmul f (tensorToMapTranspose s g))) ∧
      (∀ f g : Module.Dual K A,
        tensorToMapTranspose s f * tensorToMapTranspose s g =
          -tensorToMapTranspose s ((dualAdjointBimodule K A).lsmul (tensorToMap r f) g) +
            tensorToMapTranspose s
              ((dualAdjointBimodule K A).rsmul f (tensorToMapTranspose s g))) := by
  rw [isAssocYangBaxterPair_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro h f g
      have h0 : tensorToMap r f * tensorToMap r g -
          tensorToMap r ((dualAdjointBimodule K A).lsmul (tensorToMap r f) g) +
          tensorToMap r ((dualAdjointBimodule K A).rsmul f (tensorToMapTranspose s g)) = 0 := by
        apply eq_zero_of_forall_dual_eq_zero (K := K)
        intro a'
        rw [← tripleDualPairing_aybPairFst a' g f r s, h, map_zero]
      exact eq_of_sub_eq_zero (by rw [← h0]; abel)
    · intro h
      apply eq_zero_of_forall_tripleDualPairing_eq_zero
      intro a' b' c'
      rw [tripleDualPairing_aybPairFst, h c' b']
      have hzero : tensorToMap r ((dualAdjointBimodule K A).lsmul (tensorToMap r c') b') -
          tensorToMap r ((dualAdjointBimodule K A).rsmul c' (tensorToMapTranspose s b')) -
          tensorToMap r ((dualAdjointBimodule K A).lsmul (tensorToMap r c') b') +
          tensorToMap r ((dualAdjointBimodule K A).rsmul c' (tensorToMapTranspose s b')) = 0 := by
        abel
      rw [hzero, map_zero]
  · constructor
    · intro h f g
      have h0 : tensorToMapTranspose s ((dualAdjointBimodule K A).lsmul (tensorToMap r f) g) -
          tensorToMapTranspose s ((dualAdjointBimodule K A).rsmul f (tensorToMapTranspose s g)) +
          tensorToMapTranspose s f * tensorToMapTranspose s g = 0 := by
        apply eq_zero_of_forall_dual_eq_zero (K := K)
        intro c'
        rw [← tripleDualPairing_aybPairSnd g f c' r s, h, map_zero]
      exact eq_of_sub_eq_zero (by rw [← h0]; abel)
    · intro h
      apply eq_zero_of_forall_tripleDualPairing_eq_zero
      intro a' b' c'
      rw [tripleDualPairing_aybPairSnd, h b' a']
      have hzero :
          tensorToMapTranspose s ((dualAdjointBimodule K A).lsmul (tensorToMap r b') a') -
          tensorToMapTranspose s ((dualAdjointBimodule K A).rsmul b' (tensorToMapTranspose s a')) +
          (-tensorToMapTranspose s ((dualAdjointBimodule K A).lsmul (tensorToMap r b') a') +
            tensorToMapTranspose s
              ((dualAdjointBimodule K A).rsmul b' (tensorToMapTranspose s a'))) = 0 := by abel
      rw [hzero, map_zero]

/-- Theorem 4.1(b): if $r, s \in A \otimes_K A$ are skew-symmetric, then $(r, s)$ is an associative
Yang–Baxter pair if and only if $(A, A^*, r, s)$ is an $\mathcal{O}$-operator system associated to
the dual adjoint bimodule $(A^*, \bullet_\ell, \bullet_r)$. -/
theorem isAssocYangBaxterPair_iff_isOOperatorPair [Module.Free K A] {r s : A ⊗[K] A}
    (_hr : IsSkewSymmetricTensor r) (hs : IsSkewSymmetricTensor s) :
    IsAssocYangBaxterPair r s ↔
      IsOOperatorPair (dualAdjointBimodule K A) (tensorToMap r) (tensorToMap s) := by
  rw [isAssocYangBaxterPair_iff_dual_eqs, isOOperatorPair_iff]
  have hst : tensorToMapTranspose s = -tensorToMap s := hs.tensorToMapTranspose_eq_neg
  simp only [hst, LinearMap.neg_apply, map_neg, neg_mul, mul_neg, neg_neg, sub_neg_eq_add,
    map_add]

/-- Corollary 4.2(a): if $r \in A \otimes_K A$ is skew-symmetric, then $r$ solves the associative
Yang–Baxter equation if and only if $r : A^* \to A$ is an $\mathcal{O}$-operator associated to
$(A^*, \bullet_\ell, \bullet_r)$. -/
theorem isAssocYangBaxter_iff_isRelRotaBaxterOperator [Module.Free K A] {r : A ⊗[K] A}
    (hr : IsSkewSymmetricTensor r) :
    IsAssocYangBaxter r ↔
      IsRelRotaBaxterOperator (dualAdjointBimodule K A) (tensorToMap r) := by
  rw [← isAssocYangBaxterPair_self_iff, isAssocYangBaxterPair_iff_isOOperatorPair hr hr,
    isOOperatorPair_self_iff]

/-- Corollary 4.2(b): if $r \in A \otimes_K A$ is skew-symmetric, then $r$ solves the
Frobenius–separability equation $r_{12} r_{23} = r_{23} r_{13} = r_{13} r_{12}$ if and only if
both $(A, A^*, r, 0)$ and $(A, A^*, 0, r)$ are $\mathcal{O}$-operator systems associated to
$(A^*, \bullet_\ell, \bullet_r)$. -/
theorem isFrobeniusSeparability_iff_isOOperatorPair_zero [Module.Free K A] {r : A ⊗[K] A}
    (hr : IsSkewSymmetricTensor r) :
    IsFrobeniusSeparability r ↔
      IsOOperatorPair (dualAdjointBimodule K A) (tensorToMap r) 0 ∧
        IsOOperatorPair (dualAdjointBimodule K A) 0 (tensorToMap r) := by
  rw [isFrobeniusSeparability_iff_aybPair_zero,
    isAssocYangBaxterPair_iff_isOOperatorPair hr isSkewSymmetricTensor_zero,
    isAssocYangBaxterPair_iff_isOOperatorPair isSkewSymmetricTensor_zero hr, map_zero]

end AYBPairs

/-! ### 4. Brzeziński's Covariant Bialgebras and Corollary 4.3 -/

section CovariantBialgebras

variable {K A : Type*} [CommRing K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Left action of $a \in A$ on $A \otimes_K A$: $a \cdot (x \otimes y) = (a x) \otimes y$. -/
def leftActTensor (a : A) : A ⊗[K] A →ₗ[K] A ⊗[K] A :=
  TensorProduct.map (LinearMap.mulLeft K a) LinearMap.id

/-- Right action of $a \in A$ on $A \otimes_K A$: $(x \otimes y) \cdot a = x \otimes (y a)$. -/
def rightActTensor (a : A) : A ⊗[K] A →ₗ[K] A ⊗[K] A :=
  TensorProduct.map LinearMap.id (LinearMap.mulRight K a)

omit [IsScalarTower K A A] in
@[simp, grind =] lemma leftActTensor_tmul (a x y : A) :
    leftActTensor (K := K) a (x ⊗ₜ[K] y) = (a * x) ⊗ₜ[K] y := rfl
omit [SMulCommClass K A A] in
@[simp, grind =] lemma rightActTensor_tmul (a x y : A) :
    rightActTensor (K := K) a (x ⊗ₜ[K] y) = x ⊗ₜ[K] (y * a) := rfl

/-- Left action of $a \in A$ on $(A \otimes_K A) \otimes_K A$:
$a \cdot ((x \otimes y) \otimes z) = ((a x) \otimes y) \otimes z$. -/
def leftActTensor3 (a : A) : (A ⊗[K] A) ⊗[K] A →ₗ[K] (A ⊗[K] A) ⊗[K] A :=
  TensorProduct.map (leftActTensor a) LinearMap.id

/-- Right action of $a \in A$ on $(A \otimes_K A) \otimes_K A$:
$((x \otimes y) \otimes z) \cdot a = (x \otimes y) \otimes (z a)$. -/
def rightActTensor3 (a : A) : (A ⊗[K] A) ⊗[K] A →ₗ[K] (A ⊗[K] A) ⊗[K] A :=
  TensorProduct.map LinearMap.id (LinearMap.mulRight K a)

omit [IsScalarTower K A A] in
@[simp, grind =] lemma leftActTensor3_tmul (a x y z : A) :
    leftActTensor3 (K := K) a ((x ⊗ₜ[K] y) ⊗ₜ[K] z) = ((a * x) ⊗ₜ[K] y) ⊗ₜ[K] z := rfl
omit [SMulCommClass K A A] in
@[simp, grind =] lemma rightActTensor3_tmul (a x y z : A) :
    rightActTensor3 (K := K) a ((x ⊗ₜ[K] y) ⊗ₜ[K] z) = (x ⊗ₜ[K] y) ⊗ₜ[K] (z * a) := rfl

/-- Coboundary map $\Delta_{r, s}(a) = a \cdot r^1 \otimes r^2 - s^1 \otimes s^2 \cdot a$
(Corollary 4.3; Brzeziński [Br1, Prop. 3.15]). Specializing $s = r$ yields $\delta_r$. -/
def coboundaryMap (r s : A ⊗[K] A) : A →ₗ[K] A ⊗[K] A where
  toFun a := leftActTensor a r - rightActTensor a s
  map_add' a b := by
    have hl : ∀ t : A ⊗[K] A, leftActTensor (a + b) t = leftActTensor a t + leftActTensor b t := by
      intro t; induction t using TensorProduct.inductionOn with
      | tmul x y => simp [add_mul, TensorProduct.add_tmul]
      | add x y ihx ihy => simp only [map_add, ihx, ihy]; abel
    have hr : ∀ t : A ⊗[K] A,
        rightActTensor (a + b) t = rightActTensor a t + rightActTensor b t := by
      intro t; induction t using TensorProduct.inductionOn with
      | tmul x y => simp [mul_add, TensorProduct.tmul_add]
      | add x y ihx ihy => simp only [map_add, ihx, ihy]; abel
    rw [hl, hr]; abel
  map_smul' c a := by
    have hl : ∀ t : A ⊗[K] A, leftActTensor (c • a) t = c • leftActTensor a t := by
      intro t; induction t using TensorProduct.inductionOn with
      | tmul x y => simp [smul_mul_assoc, TensorProduct.smul_tmul']
      | add x y ihx ihy => simp [ihx, ihy]
    have hr : ∀ t : A ⊗[K] A, rightActTensor (c • a) t = c • rightActTensor a t := by
      intro t; induction t using TensorProduct.inductionOn with
      | tmul x y => simp [mul_smul_comm, TensorProduct.tmul_smul]
      | add x y ihx ihy => simp [ihx, ihy]
    simp only [RingHom.id_apply, hl, hr, smul_sub]

@[simp, grind =] lemma coboundaryMap_apply (r s : A ⊗[K] A) (a : A) :
    coboundaryMap r s a = leftActTensor a r - rightActTensor a s := rfl

/-- Brzeziński's covariant bialgebra axioms for $(A, \delta_1, \delta_2, \Delta)$ [Br1, Def. 3.1]:
coassociativity of $\Delta$, right/left $\Delta$-comodule axioms for $\delta_1, \delta_2$,
derivation laws for $\delta_1, \delta_2$, and left/right covariance of $\Delta$. -/
def IsCovariantBialgebra (δ₁ δ₂ Δ : A →ₗ[K] A ⊗[K] A) : Prop :=
  (TensorProduct.map Δ LinearMap.id ∘ₗ Δ =
      (TensorProduct.assoc K A A A).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id Δ ∘ₗ Δ) ∧
    (TensorProduct.map δ₁ LinearMap.id ∘ₗ δ₁ =
      (TensorProduct.assoc K A A A).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id Δ ∘ₗ δ₁) ∧
    (TensorProduct.map Δ LinearMap.id ∘ₗ δ₂ =
      (TensorProduct.assoc K A A A).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id δ₂ ∘ₗ δ₂) ∧
    (∀ a b : A, δ₁ (a * b) = leftActTensor a (δ₁ b) + rightActTensor b (δ₁ a)) ∧
    (∀ a b : A, δ₂ (a * b) = leftActTensor a (δ₂ b) + rightActTensor b (δ₂ a)) ∧
    (∀ a b : A, Δ (a * b) = leftActTensor a (δ₁ b) + rightActTensor b (Δ a)) ∧
    (∀ a b : A, Δ (a * b) = leftActTensor a (Δ b) + rightActTensor b (δ₂ a))

omit [IsScalarTower K A A] in
private lemma leftActTensor_mul (a b : A) (t : A ⊗[K] A) :
    leftActTensor (a * b) t = leftActTensor a (leftActTensor b t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add x y ihx ihy => simp [ihx, ihy]

omit [SMulCommClass K A A] in
private lemma rightActTensor_mul (a b : A) (t : A ⊗[K] A) :
    rightActTensor (a * b) t = rightActTensor b (rightActTensor a t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add x y ihx ihy => simp [ihx, ihy]

private lemma leftActTensor_rightActTensor (a b : A) (t : A ⊗[K] A) :
    leftActTensor a (rightActTensor b t) = rightActTensor b (leftActTensor a t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y ihx ihy => simp [ihx, ihy]

/-- Universal covariance law for coboundary maps:
$\Delta_{r, t}(a b) = a \cdot \Delta_{r, s}(b) + \Delta_{s, t}(a) \cdot b$. -/
theorem coboundaryMap_mul (r s t : A ⊗[K] A) (a b : A) :
    coboundaryMap r t (a * b) =
      leftActTensor a (coboundaryMap r s b) + rightActTensor b (coboundaryMap s t a) := by
  simp only [coboundaryMap_apply, map_sub, leftActTensor_mul, rightActTensor_mul,
    leftActTensor_rightActTensor]
  abel

/-- Helper fixing the first two tensor slots in `midActTensor3`. -/
private def midActRight (a v₁ v₂ : A) : A ⊗[K] A →ₗ[K] (A ⊗[K] A) ⊗[K] A :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun w₁ w₂ ↦ (v₁ ⊗ₜ[K] (v₂ * a * w₁)) ⊗ₜ[K] w₂)
    (fun _ _ _ ↦ by simp [mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ by simp [mul_smul_comm, TensorProduct.tmul_smul, TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ by simp [TensorProduct.tmul_add])
    (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul])

omit [IsScalarTower K A A] in
@[simp] private lemma midActRight_tmul (a v₁ v₂ w₁ w₂ : A) :
    midActRight a v₁ v₂ (w₁ ⊗ₜ[K] w₂) = (v₁ ⊗ₜ[K] (v₂ * a * w₁)) ⊗ₜ[K] w₂ := rfl

/-- Middle-insertion bilinear operator
$(v_1 \otimes v_2, w_1 \otimes w_2) \mapsto (v_1 \otimes (v_2 a w_1)) \otimes w_2$. -/
private def midActTensor3 (a : A) : A ⊗[K] A →ₗ[K] A ⊗[K] A →ₗ[K] (A ⊗[K] A) ⊗[K] A :=
  TensorProduct.lift <| LinearMap.mk₂ K (midActRight a)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.add_tmul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [add_mul, TensorProduct.tmul_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [smul_mul_assoc, TensorProduct.tmul_smul, TensorProduct.smul_tmul'])

@[simp] private lemma midActTensor3_tmul (a v₁ v₂ w₁ w₂ : A) :
    midActTensor3 a (v₁ ⊗ₜ[K] v₂) (w₁ ⊗ₜ[K] w₂) = (v₁ ⊗ₜ[K] (v₂ * a * w₁)) ⊗ₜ[K] w₂ := rfl

private lemma map_coboundary_left_leftAct (u v w : A ⊗[K] A) (a : A) :
    TensorProduct.map (coboundaryMap u v) LinearMap.id (leftActTensor a w) =
      leftActTensor3 a (mul13_12 w u) - midActTensor3 a v w := by
  induction w using TensorProduct.inductionOn with
  | tmul w₁ w₂ =>
    simp only [leftActTensor_tmul, TensorProduct.map_tmul, coboundaryMap_apply, LinearMap.id_apply,
      TensorProduct.sub_tmul]
    congr 1
    · induction u using TensorProduct.inductionOn with
      | tmul u₁ u₂ => simp [mul_assoc]
      | add x y ihx ihy =>
        simp only [map_add, TensorProduct.add_tmul] at ihx ihy ⊢; rw [ihx, ihy]
    · induction v using TensorProduct.inductionOn with
      | tmul v₁ v₂ => simp [mul_assoc]
      | add x y ihx ihy =>
        simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul] at ihx ihy ⊢; rw [ihx, ihy]
  | add x y ihx ihy =>
    simp only [map_add, LinearMap.add_apply] at ihx ihy ⊢; rw [ihx, ihy]; abel

private lemma map_coboundary_left_rightAct (u v z : A ⊗[K] A) (a : A) :
    TensorProduct.map (coboundaryMap u v) LinearMap.id (rightActTensor a z) =
      rightActTensor3 a (mul13_12 z u) - rightActTensor3 a (mul12_23 v z) := by
  induction z using TensorProduct.inductionOn with
  | tmul z₁ z₂ =>
    simp only [rightActTensor_tmul, TensorProduct.map_tmul, coboundaryMap_apply, LinearMap.id_apply,
      TensorProduct.sub_tmul]
    congr 1
    · induction u using TensorProduct.inductionOn with
      | tmul u₁ u₂ => simp
      | add x y ihx ihy =>
        simp only [map_add, TensorProduct.add_tmul] at ihx ihy ⊢; rw [ihx, ihy]
    · induction v using TensorProduct.inductionOn with
      | tmul v₁ v₂ => simp
      | add x y ihx ihy =>
        simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul] at ihx ihy ⊢; rw [ihx, ihy]
  | add x y ihx ihy =>
    simp only [map_add, LinearMap.add_apply] at ihx ihy ⊢; rw [ihx, ihy]; abel

private lemma assoc_symm_map_coboundary_right_leftAct (u v w : A ⊗[K] A) (a : A) :
    (TensorProduct.assoc K A A A).symm
        (TensorProduct.map LinearMap.id (coboundaryMap u v) (leftActTensor a w)) =
      leftActTensor3 a (mul12_23 w u) - leftActTensor3 a (mul23_13 v w) := by
  induction w using TensorProduct.inductionOn with
  | tmul w₁ w₂ =>
    simp only [leftActTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply, coboundaryMap_apply,
      TensorProduct.tmul_sub, map_sub]
    congr 1
    · induction u using TensorProduct.inductionOn with
      | tmul u₁ u₂ => simp
      | add x y ihx ihy =>
        simp only [map_add, TensorProduct.tmul_add] at ihx ihy ⊢; rw [ihx, ihy]
    · induction v using TensorProduct.inductionOn with
      | tmul v₁ v₂ => simp
      | add x y ihx ihy =>
        simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply] at ihx ihy ⊢; rw [ihx, ihy]
  | add x y ihx ihy =>
    simp only [map_add, LinearMap.add_apply] at ihx ihy ⊢; rw [ihx, ihy]; abel

private lemma assoc_symm_map_coboundary_right_rightAct (u v z : A ⊗[K] A) (a : A) :
    (TensorProduct.assoc K A A A).symm
        (TensorProduct.map LinearMap.id (coboundaryMap u v) (rightActTensor a z)) =
      midActTensor3 a z u - rightActTensor3 a (mul23_13 v z) := by
  induction z using TensorProduct.inductionOn with
  | tmul z₁ z₂ =>
    simp only [rightActTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply, coboundaryMap_apply,
      TensorProduct.tmul_sub, map_sub]
    congr 1
    · induction u using TensorProduct.inductionOn with
      | tmul u₁ u₂ => simp [mul_assoc]
      | add x y ihx ihy =>
        simp only [map_add, TensorProduct.tmul_add] at ihx ihy ⊢; rw [ihx, ihy]
    · induction v using TensorProduct.inductionOn with
      | tmul v₁ v₂ => simp [mul_assoc]
      | add x y ihx ihy =>
        simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply] at ihx ihy ⊢; rw [ihx, ihy]
  | add x y ihx ihy =>
    simp only [map_add, LinearMap.add_apply] at ihx ihy ⊢; rw [ihx, ihy]; abel

/-- Exact coassociativity defect of $\Delta = \Delta_{r, s}$:
$(\Delta \otimes \mathrm{id})(\Delta a) - \alpha^{-1}((\mathrm{id} \otimes \Delta)(\Delta a))
= a \cdot \mathrm{aybPairFst}(r, s) - \mathrm{aybPairSnd}(r, s) \cdot a$. -/
theorem coboundary_coassoc_defect (r s : A ⊗[K] A) (a : A) :
    TensorProduct.map (coboundaryMap r s) LinearMap.id (coboundaryMap r s a) -
      (TensorProduct.assoc K A A A).symm
        (TensorProduct.map LinearMap.id (coboundaryMap r s) (coboundaryMap r s a)) =
      leftActTensor3 a (aybPairFst r s) - rightActTensor3 a (aybPairSnd r s) := by
  simp only [coboundaryMap_apply, map_sub, aybPairFst, aybPairSnd, map_add,
    map_coboundary_left_leftAct, map_coboundary_left_rightAct,
    assoc_symm_map_coboundary_right_leftAct, assoc_symm_map_coboundary_right_rightAct]
  abel

/-- Exact right-comodule defect of $\delta_r = \Delta_{r, r}$ with respect to $\Delta$:
$(\delta_r \otimes \mathrm{id})(\delta_r a) - \alpha^{-1}((\mathrm{id} \otimes \Delta)(\delta_r a))
= a \cdot \mathrm{aybPairFst}(r, s) - \mathrm{aybPairFst}(r, s) \cdot a$. -/
theorem coboundary_fst_comodule_defect (r s : A ⊗[K] A) (a : A) :
    TensorProduct.map (coboundaryMap r r) LinearMap.id (coboundaryMap r r a) -
      (TensorProduct.assoc K A A A).symm
        (TensorProduct.map LinearMap.id (coboundaryMap r s) (coboundaryMap r r a)) =
      leftActTensor3 a (aybPairFst r s) - rightActTensor3 a (aybPairFst r s) := by
  simp only [coboundaryMap_apply, map_sub, aybPairFst, map_add,
    map_coboundary_left_leftAct, map_coboundary_left_rightAct,
    assoc_symm_map_coboundary_right_leftAct, assoc_symm_map_coboundary_right_rightAct]
  abel

/-- Exact left-comodule defect of $\delta_s = \Delta_{s, s}$ with respect to $\Delta$:
$(\Delta \otimes \mathrm{id})(\delta_s a) - \alpha^{-1}((\mathrm{id} \otimes \delta_s)(\delta_s a))
= a \cdot \mathrm{aybPairSnd}(r, s) - \mathrm{aybPairSnd}(r, s) \cdot a$. -/
theorem coboundary_snd_comodule_defect (r s : A ⊗[K] A) (a : A) :
    TensorProduct.map (coboundaryMap r s) LinearMap.id (coboundaryMap s s a) -
      (TensorProduct.assoc K A A A).symm
        (TensorProduct.map LinearMap.id (coboundaryMap s s) (coboundaryMap s s a)) =
      leftActTensor3 a (aybPairSnd r s) - rightActTensor3 a (aybPairSnd r s) := by
  simp only [coboundaryMap_apply, map_sub, aybPairSnd, map_add,
    map_coboundary_left_leftAct, map_coboundary_left_rightAct,
    assoc_symm_map_coboundary_right_leftAct, assoc_symm_map_coboundary_right_rightAct]
  abel

/-- Brzeziński [Br1, Proposition 3.15 & Corollary 3.17]: every associative Yang–Baxter pair
$(r, s)$ equips $A$ with a covariant bialgebra structure $(\delta_r, \delta_s, \Delta)$. -/
theorem IsAssocYangBaxterPair.isCovariantBialgebra {r s : A ⊗[K] A}
    (h : IsAssocYangBaxterPair r s) :
    IsCovariantBialgebra (coboundaryMap r r) (coboundaryMap s s) (coboundaryMap r s) := by
  refine ⟨?_, ?_, ?_, fun a b ↦ coboundaryMap_mul r r r a b,
    fun a b ↦ coboundaryMap_mul s s s a b, fun a b ↦ coboundaryMap_mul r r s a b,
    fun a b ↦ coboundaryMap_mul r s s a b⟩
  · ext a; apply sub_eq_zero.mp
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, h.1, h.2, map_zero, sub_self] using
      coboundary_coassoc_defect r s a
  · ext a; apply sub_eq_zero.mp
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, h.1, map_zero, sub_self] using
      coboundary_fst_comodule_defect r s a
  · ext a; apply sub_eq_zero.mp
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, h.2, map_zero, sub_self] using
      coboundary_snd_comodule_defect r s a

/-- A quasitriangular covariant bialgebra structure on $A$ determined by $(r, s) \in
(A \otimes_K A)^2$ (Brzeziński [Br1, Cor. 3.17]; Section 4, Corollary 4.3): the coboundary maps
$(\delta_r, \delta_s, \Delta)$ form a covariant bialgebra and $(r, s)$ is an associative
Yang–Baxter pair. -/
def IsQuasitriangularCovariantBialgebra (r s : A ⊗[K] A) : Prop :=
  IsCovariantBialgebra (coboundaryMap r r) (coboundaryMap s s) (coboundaryMap r s) ∧
    IsAssocYangBaxterPair r s

lemma isQuasitriangularCovariantBialgebra_def (r s : A ⊗[K] A) :
    IsQuasitriangularCovariantBialgebra r s =
      (IsCovariantBialgebra (coboundaryMap r r) (coboundaryMap s s) (coboundaryMap r s) ∧
        IsAssocYangBaxterPair r s) := rfl

theorem isQuasitriangularCovariantBialgebra_iff_isAssocYangBaxterPair (r s : A ⊗[K] A) :
    IsQuasitriangularCovariantBialgebra r s ↔ IsAssocYangBaxterPair r s :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.isCovariantBialgebra, h⟩⟩

/-- Corollary 4.3: for skew-symmetric $r, s \in A \otimes_K A$ over any free $K$-module algebra
$A$ (in particular any associative algebra over a field $K$), $(A, A^*, r, s)$ is an
$\mathcal{O}$-operator system associated to $(A^*, \bullet_\ell, \bullet_r)$ if and only if
$(A, \delta_r, \delta_s, \Delta)$ is a quasitriangular covariant bialgebra. -/
theorem isOOperatorPair_iff_isQuasitriangularCovariantBialgebra [Module.Free K A] {r s : A ⊗[K] A}
    (hr : IsSkewSymmetricTensor r) (hs : IsSkewSymmetricTensor s) :
    IsOOperatorPair (dualAdjointBimodule K A) (tensorToMap r) (tensorToMap s) ↔
      IsQuasitriangularCovariantBialgebra r s := by
  rw [isQuasitriangularCovariantBialgebra_iff_isAssocYangBaxterPair,
    isAssocYangBaxterPair_iff_isOOperatorPair hr hs]

end CovariantBialgebras

/-! ### 5. Concrete Witnesses and Separation Examples -/

section ConcreteWitnesses

/-- Two-dimensional non-commutative associative $K$-algebra with basis $\{e_0, e_1\}$ and
multiplication $e_0^2 = e_0$, $e_0 e_1 = e_1$, $e_1 e_0 = e_1^2 = 0$. -/
@[ext]
structure NonCommTwoDimAlg (K : Type*) where
  /-- Coefficient of $e_0$. -/
  a : K
  /-- Coefficient of $e_1$. -/
  b : K

namespace NonCommTwoDimAlg
variable {K : Type*} [CommRing K]

instance : Zero (NonCommTwoDimAlg K) := ⟨⟨0, 0⟩⟩
instance : Inhabited (NonCommTwoDimAlg K) := ⟨0⟩
instance : Add (NonCommTwoDimAlg K) := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg (NonCommTwoDimAlg K) := ⟨fun x ↦ ⟨-x.a, -x.b⟩⟩
instance : Sub (NonCommTwoDimAlg K) := ⟨fun x y ↦ ⟨x.a - y.a, x.b - y.b⟩⟩
instance : SMul ℕ (NonCommTwoDimAlg K) := ⟨fun n x ↦ ⟨n • x.a, n • x.b⟩⟩
instance : SMul ℤ (NonCommTwoDimAlg K) := ⟨fun z x ↦ ⟨z • x.a, z • x.b⟩⟩
instance : SMul K (NonCommTwoDimAlg K) := ⟨fun c x ↦ ⟨c * x.a, c * x.b⟩⟩
instance : Mul (NonCommTwoDimAlg K) := ⟨fun x y ↦ ⟨x.a * y.a, x.a * y.b⟩⟩

@[simp] lemma zero_a : (0 : NonCommTwoDimAlg K).a = 0 := rfl
@[simp] lemma zero_b : (0 : NonCommTwoDimAlg K).b = 0 := rfl
@[simp] lemma add_a (x y : NonCommTwoDimAlg K) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : NonCommTwoDimAlg K) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : NonCommTwoDimAlg K) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : NonCommTwoDimAlg K) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : NonCommTwoDimAlg K) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : NonCommTwoDimAlg K) : (x - y).b = x.b - y.b := rfl
@[simp] lemma nsmul_a (n : ℕ) (x : NonCommTwoDimAlg K) : (n • x).a = n • x.a := rfl
@[simp] lemma nsmul_b (n : ℕ) (x : NonCommTwoDimAlg K) : (n • x).b = n • x.b := rfl
@[simp] lemma zsmul_a (z : ℤ) (x : NonCommTwoDimAlg K) : (z • x).a = z • x.a := rfl
@[simp] lemma zsmul_b (z : ℤ) (x : NonCommTwoDimAlg K) : (z • x).b = z • x.b := rfl
@[simp] lemma smul_a (c : K) (x : NonCommTwoDimAlg K) : (c • x).a = c * x.a := rfl
@[simp] lemma smul_b (c : K) (x : NonCommTwoDimAlg K) : (c • x).b = c * x.b := rfl
@[simp] lemma mul_a (x y : NonCommTwoDimAlg K) : (x * y).a = x.a * y.a := rfl
@[simp] lemma mul_b (x y : NonCommTwoDimAlg K) : (x * y).b = x.a * y.b := rfl

instance instNonUnitalRing : NonUnitalRing (NonCommTwoDimAlg K) where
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
  left_distrib _ _ _ := by ext <;> simp [mul_add]
  right_distrib _ _ _ := by ext <;> simp [add_mul]
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp [mul_assoc]

instance instModule : Module K (NonCommTwoDimAlg K) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

instance : IsScalarTower K (NonCommTwoDimAlg K) (NonCommTwoDimAlg K) :=
  ⟨fun _ _ _ ↦ by ext <;> simp [mul_assoc]⟩
instance : SMulCommClass K (NonCommTwoDimAlg K) (NonCommTwoDimAlg K) :=
  ⟨fun _ _ _ ↦ by ext <;> simp [mul_left_comm]⟩

variable (K) in
def e₀ : NonCommTwoDimAlg K := ⟨1, 0⟩
variable (K) in
def e₁ : NonCommTwoDimAlg K := ⟨0, 1⟩

@[simp] lemma e₀_mul_e₀ : e₀ K * e₀ K = e₀ K := by ext <;> simp [e₀]
@[simp] lemma e₀_mul_e₁ : e₀ K * e₁ K = e₁ K := by ext <;> simp [e₀, e₁]
@[simp] lemma e₁_mul_e₀ : e₁ K * e₀ K = 0 := by ext <;> simp [e₀, e₁]
@[simp] lemma e₁_mul_e₁ : e₁ K * e₁ K = 0 := by ext <;> simp [e₁]

variable (K) in
/-- First coordinate functional on `NonCommTwoDimAlg K`. -/
def f₀ : Module.Dual K (NonCommTwoDimAlg K) where
  toFun x := x.a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (K) in
/-- Second coordinate functional on `NonCommTwoDimAlg K`. -/
def f₁ : Module.Dual K (NonCommTwoDimAlg K) where
  toFun x := x.b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (K) in
/-- Standard 2-element basis of `NonCommTwoDimAlg K`. -/
noncomputable def stdBasis : Module.Basis (Fin 2) K (NonCommTwoDimAlg K) :=
  Module.Basis.ofEquivFun
    { toFun := fun x i ↦ if i = 0 then x.a else x.b
      invFun := fun v ↦ ⟨v 0, v 1⟩
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun v ↦ by funext i; fin_cases i <;> simp
      map_add' := fun _ _ ↦ by funext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> simp }

instance instFree : Module.Free K (NonCommTwoDimAlg K) :=
  Module.Free.of_basis (stdBasis K)

end NonCommTwoDimAlg

/-- Nontrivial witness for Theorem 4.1, Corollary 4.2(a), and Corollary 4.3: on
`NonCommTwoDimAlg K` over any nontrivial commutative ring $K$, $r = e_1 \otimes e_0 - e_0 \otimes
e_1$ is nonzero, skew-symmetric, solves the associative Yang–Baxter equation, induces a nonzero
$\mathcal{O}$-operator on the dual adjoint bimodule, and gives a quasitriangular covariant
bialgebra with $\delta_r \ne 0$. -/
theorem nonCommTwoDim_ayb_witness (K : Type*) [CommRing K] [Nontrivial K] :
    let r : NonCommTwoDimAlg K ⊗[K] NonCommTwoDimAlg K :=
      NonCommTwoDimAlg.e₁ K ⊗ₜ[K] NonCommTwoDimAlg.e₀ K -
        NonCommTwoDimAlg.e₀ K ⊗ₜ[K] NonCommTwoDimAlg.e₁ K
    IsSkewSymmetricTensor r ∧ r ≠ 0 ∧ IsAssocYangBaxter r ∧
      IsRelRotaBaxterOperator (dualAdjointBimodule K (NonCommTwoDimAlg K)) (tensorToMap r) ∧
      IsQuasitriangularCovariantBialgebra r r ∧ coboundaryMap r r ≠ 0 := by
  intro r
  have hskew : IsSkewSymmetricTensor r := isSkewSymmetricTensor_tmul_sub _ _
  have hr_ne : r ≠ 0 := by
    intro h
    have hp := congrArg (doubleDualPairing (NonCommTwoDimAlg.f₁ K) (NonCommTwoDimAlg.f₀ K)) h
    simp [r, NonCommTwoDimAlg.f₀, NonCommTwoDimAlg.f₁, NonCommTwoDimAlg.e₀,
      NonCommTwoDimAlg.e₁] at hp
  have hayb : IsAssocYangBaxter r := by
    simp only [isAssocYangBaxter_iff, aybPairFst, r, map_sub, LinearMap.sub_apply,
      mul13_12_tmul, mul12_23_tmul, mul23_13_tmul, NonCommTwoDimAlg.e₀_mul_e₀,
      NonCommTwoDimAlg.e₀_mul_e₁, NonCommTwoDimAlg.e₁_mul_e₀, NonCommTwoDimAlg.e₁_mul_e₁,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    abel
  have hrel :
      IsRelRotaBaxterOperator (dualAdjointBimodule K (NonCommTwoDimAlg K)) (tensorToMap r) :=
    (isAssocYangBaxter_iff_isRelRotaBaxterOperator hskew).mp hayb
  have hqt : IsQuasitriangularCovariantBialgebra r r :=
    (isQuasitriangularCovariantBialgebra_iff_isAssocYangBaxterPair r r).mpr
      ((isAssocYangBaxterPair_self_iff r).mpr hayb)
  have hδ_ne : coboundaryMap r r ≠ 0 := by
    intro h
    have hv := congrArg (doubleDualPairing (NonCommTwoDimAlg.f₀ K) (NonCommTwoDimAlg.f₁ K))
      (DFunLike.congr_fun h (NonCommTwoDimAlg.e₀ K))
    simp [r, NonCommTwoDimAlg.f₀, NonCommTwoDimAlg.f₁, NonCommTwoDimAlg.e₀,
      NonCommTwoDimAlg.e₁] at hv
  exact ⟨hskew, hr_ne, hayb, hrel, hqt, hδ_ne⟩

/-- Three-dimensional nilpotent Heisenberg algebra with basis $\{e_0, e_1, e_2\}$ and sole nonzero
basis product $e_0 e_1 = e_2$. -/
@[ext]
structure HeisenbergThreeDimAlg (K : Type*) where
  /-- Coefficient of $e_0$. -/
  x : K
  /-- Coefficient of $e_1$. -/
  y : K
  /-- Coefficient of $e_2$. -/
  z : K

namespace HeisenbergThreeDimAlg
variable {K : Type*} [CommRing K]

instance : Zero (HeisenbergThreeDimAlg K) := ⟨⟨0, 0, 0⟩⟩
instance : Inhabited (HeisenbergThreeDimAlg K) := ⟨0⟩
instance : Add (HeisenbergThreeDimAlg K) := ⟨fun u v ↦ ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩⟩
instance : Neg (HeisenbergThreeDimAlg K) := ⟨fun u ↦ ⟨-u.x, -u.y, -u.z⟩⟩
instance : Sub (HeisenbergThreeDimAlg K) := ⟨fun u v ↦ ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩⟩
instance : SMul ℕ (HeisenbergThreeDimAlg K) := ⟨fun n u ↦ ⟨n • u.x, n • u.y, n • u.z⟩⟩
instance : SMul ℤ (HeisenbergThreeDimAlg K) := ⟨fun m u ↦ ⟨m • u.x, m • u.y, m • u.z⟩⟩
instance : SMul K (HeisenbergThreeDimAlg K) := ⟨fun c u ↦ ⟨c * u.x, c * u.y, c * u.z⟩⟩
instance : Mul (HeisenbergThreeDimAlg K) := ⟨fun u v ↦ ⟨0, 0, u.x * v.y⟩⟩

@[simp] lemma zero_x : (0 : HeisenbergThreeDimAlg K).x = 0 := rfl
@[simp] lemma zero_y : (0 : HeisenbergThreeDimAlg K).y = 0 := rfl
@[simp] lemma zero_z : (0 : HeisenbergThreeDimAlg K).z = 0 := rfl
@[simp] lemma add_x (u v : HeisenbergThreeDimAlg K) : (u + v).x = u.x + v.x := rfl
@[simp] lemma add_y (u v : HeisenbergThreeDimAlg K) : (u + v).y = u.y + v.y := rfl
@[simp] lemma add_z (u v : HeisenbergThreeDimAlg K) : (u + v).z = u.z + v.z := rfl
@[simp] lemma neg_x (u : HeisenbergThreeDimAlg K) : (-u).x = -u.x := rfl
@[simp] lemma neg_y (u : HeisenbergThreeDimAlg K) : (-u).y = -u.y := rfl
@[simp] lemma neg_z (u : HeisenbergThreeDimAlg K) : (-u).z = -u.z := rfl
@[simp] lemma sub_x (u v : HeisenbergThreeDimAlg K) : (u - v).x = u.x - v.x := rfl
@[simp] lemma sub_y (u v : HeisenbergThreeDimAlg K) : (u - v).y = u.y - v.y := rfl
@[simp] lemma sub_z (u v : HeisenbergThreeDimAlg K) : (u - v).z = u.z - v.z := rfl
@[simp] lemma nsmul_x (n : ℕ) (u : HeisenbergThreeDimAlg K) : (n • u).x = n • u.x := rfl
@[simp] lemma nsmul_y (n : ℕ) (u : HeisenbergThreeDimAlg K) : (n • u).y = n • u.y := rfl
@[simp] lemma nsmul_z (n : ℕ) (u : HeisenbergThreeDimAlg K) : (n • u).z = n • u.z := rfl
@[simp] lemma zsmul_x (m : ℤ) (u : HeisenbergThreeDimAlg K) : (m • u).x = m • u.x := rfl
@[simp] lemma zsmul_y (m : ℤ) (u : HeisenbergThreeDimAlg K) : (m • u).y = m • u.y := rfl
@[simp] lemma zsmul_z (m : ℤ) (u : HeisenbergThreeDimAlg K) : (m • u).z = m • u.z := rfl
@[simp] lemma smul_x (c : K) (u : HeisenbergThreeDimAlg K) : (c • u).x = c * u.x := rfl
@[simp] lemma smul_y (c : K) (u : HeisenbergThreeDimAlg K) : (c • u).y = c * u.y := rfl
@[simp] lemma smul_z (c : K) (u : HeisenbergThreeDimAlg K) : (c • u).z = c * u.z := rfl
@[simp] lemma mul_x (u v : HeisenbergThreeDimAlg K) : (u * v).x = 0 := rfl
@[simp] lemma mul_y (u v : HeisenbergThreeDimAlg K) : (u * v).y = 0 := rfl
@[simp] lemma mul_z (u v : HeisenbergThreeDimAlg K) : (u * v).z = u.x * v.y := rfl

instance instNonUnitalRing : NonUnitalRing (HeisenbergThreeDimAlg K) where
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
  left_distrib _ _ _ := by ext <;> simp [mul_add]
  right_distrib _ _ _ := by ext <;> simp [add_mul]
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp

instance instModule : Module K (HeisenbergThreeDimAlg K) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

instance : IsScalarTower K (HeisenbergThreeDimAlg K) (HeisenbergThreeDimAlg K) :=
  ⟨fun _ _ _ ↦ by ext <;> simp [mul_assoc]⟩
instance : SMulCommClass K (HeisenbergThreeDimAlg K) (HeisenbergThreeDimAlg K) :=
  ⟨fun _ _ _ ↦ by ext <;> simp [mul_left_comm]⟩

variable (K) in
def e₀ : HeisenbergThreeDimAlg K := ⟨1, 0, 0⟩
variable (K) in
def e₁ : HeisenbergThreeDimAlg K := ⟨0, 1, 0⟩
variable (K) in
def e₂ : HeisenbergThreeDimAlg K := ⟨0, 0, 1⟩

@[simp] lemma e₀_mul_e₀ : e₀ K * e₀ K = 0 := by ext <;> simp [e₀]
@[simp] lemma e₀_mul_e₁ : e₀ K * e₁ K = e₂ K := by ext <;> simp [e₀, e₁, e₂]
@[simp] lemma e₀_mul_e₂ : e₀ K * e₂ K = 0 := by ext <;> simp [e₀, e₂]
@[simp] lemma e₁_mul_e₀ : e₁ K * e₀ K = 0 := by ext <;> simp [e₀, e₁]
@[simp] lemma e₁_mul_e₁ : e₁ K * e₁ K = 0 := by ext <;> simp [e₁]
@[simp] lemma e₁_mul_e₂ : e₁ K * e₂ K = 0 := by ext <;> simp [e₁, e₂]
@[simp] lemma e₂_mul_e₀ : e₂ K * e₀ K = 0 := by ext <;> simp [e₀, e₂]
@[simp] lemma e₂_mul_e₁ : e₂ K * e₁ K = 0 := by ext <;> simp [e₁, e₂]
@[simp] lemma e₂_mul_e₂ : e₂ K * e₂ K = 0 := by ext <;> simp [e₂]

variable (K) in
def f₀ : Module.Dual K (HeisenbergThreeDimAlg K) :=
  { toFun := fun u ↦ u.x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
variable (K) in
def f₁ : Module.Dual K (HeisenbergThreeDimAlg K) :=
  { toFun := fun u ↦ u.y, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
variable (K) in
def f₂ : Module.Dual K (HeisenbergThreeDimAlg K) :=
  { toFun := fun u ↦ u.z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

variable (K) in
noncomputable def stdBasis : Module.Basis (Fin 3) K (HeisenbergThreeDimAlg K) :=
  Module.Basis.ofEquivFun
    { toFun := fun u i ↦ if i = 0 then u.x else if i = 1 then u.y else u.z
      invFun := fun v ↦ ⟨v 0, v 1, v 2⟩
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun v ↦ by funext i; fin_cases i <;> simp
      map_add' := fun _ _ ↦ by funext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> simp }

instance instFree : Module.Free K (HeisenbergThreeDimAlg K) :=
  Module.Free.of_basis (stdBasis K)

end HeisenbergThreeDimAlg

/-- Nontrivial witness for Theorem 4.1(b), Corollary 4.2(b), and Corollary 4.3 with distinct
nonzero skew-symmetric tensors: on `HeisenbergThreeDimAlg K`, $r = e_2 \otimes e_0 - e_0 \otimes
e_2$ and $s = e_2 \otimes e_1 - e_1 \otimes e_2$ are nonzero skew-symmetric tensors with $r \ne s$,
both solve the Frobenius–separability equation, $(r, s)$ is an associative Yang–Baxter pair, and
both $\delta_r \ne 0$ and $\delta_s \ne 0$. -/
theorem heisenberg_fs_and_aybPair_witness (K : Type*) [CommRing K] [Nontrivial K] :
    let r : HeisenbergThreeDimAlg K ⊗[K] HeisenbergThreeDimAlg K :=
      HeisenbergThreeDimAlg.e₂ K ⊗ₜ[K] HeisenbergThreeDimAlg.e₀ K -
        HeisenbergThreeDimAlg.e₀ K ⊗ₜ[K] HeisenbergThreeDimAlg.e₂ K
    let s : HeisenbergThreeDimAlg K ⊗[K] HeisenbergThreeDimAlg K :=
      HeisenbergThreeDimAlg.e₂ K ⊗ₜ[K] HeisenbergThreeDimAlg.e₁ K -
        HeisenbergThreeDimAlg.e₁ K ⊗ₜ[K] HeisenbergThreeDimAlg.e₂ K
    IsSkewSymmetricTensor r ∧ IsSkewSymmetricTensor s ∧ r ≠ 0 ∧ s ≠ 0 ∧ r ≠ s ∧
      IsFrobeniusSeparability r ∧ IsAssocYangBaxterPair r s ∧
      IsOOperatorPair (dualAdjointBimodule K (HeisenbergThreeDimAlg K))
        (tensorToMap r) (tensorToMap s) ∧
      IsQuasitriangularCovariantBialgebra r s ∧
      coboundaryMap r r ≠ 0 ∧ coboundaryMap s s ≠ 0 := by
  intro r s
  have hsr : IsSkewSymmetricTensor r := isSkewSymmetricTensor_tmul_sub _ _
  have hss : IsSkewSymmetricTensor s := isSkewSymmetricTensor_tmul_sub _ _
  have hr_ne : r ≠ 0 := by
    intro h
    have hp := congrArg
      (doubleDualPairing (HeisenbergThreeDimAlg.f₂ K) (HeisenbergThreeDimAlg.f₀ K)) h
    simp [r, HeisenbergThreeDimAlg.f₀, HeisenbergThreeDimAlg.f₂, HeisenbergThreeDimAlg.e₀,
      HeisenbergThreeDimAlg.e₂] at hp
  have hs_ne : s ≠ 0 := by
    intro h
    have hp := congrArg
      (doubleDualPairing (HeisenbergThreeDimAlg.f₂ K) (HeisenbergThreeDimAlg.f₁ K)) h
    simp [s, HeisenbergThreeDimAlg.f₁, HeisenbergThreeDimAlg.f₂, HeisenbergThreeDimAlg.e₁,
      HeisenbergThreeDimAlg.e₂] at hp
  have hrs_ne : r ≠ s := by
    intro h
    have hp := congrArg
      (doubleDualPairing (HeisenbergThreeDimAlg.f₂ K) (HeisenbergThreeDimAlg.f₀ K)) h
    simp [r, s, HeisenbergThreeDimAlg.f₀, HeisenbergThreeDimAlg.f₂, HeisenbergThreeDimAlg.e₀,
      HeisenbergThreeDimAlg.e₁, HeisenbergThreeDimAlg.e₂] at hp
  have hfs : IsFrobeniusSeparability r := by
    simp [isFrobeniusSeparability_iff, r]
  have hayb : IsAssocYangBaxterPair r s := by
    simp [isAssocYangBaxterPair_iff, aybPairFst, aybPairSnd, r, s]
  have hoo : IsOOperatorPair (dualAdjointBimodule K (HeisenbergThreeDimAlg K))
      (tensorToMap r) (tensorToMap s) :=
    (isAssocYangBaxterPair_iff_isOOperatorPair hsr hss).mp hayb
  have hqt : IsQuasitriangularCovariantBialgebra r s :=
    (isOOperatorPair_iff_isQuasitriangularCovariantBialgebra hsr hss).mp hoo
  have hδr : coboundaryMap r r ≠ 0 := by
    intro h
    have hv := congrArg
      (doubleDualPairing (HeisenbergThreeDimAlg.f₂ K) (HeisenbergThreeDimAlg.f₂ K))
      (DFunLike.congr_fun h (HeisenbergThreeDimAlg.e₁ K))
    simp [r, HeisenbergThreeDimAlg.f₂, HeisenbergThreeDimAlg.e₀, HeisenbergThreeDimAlg.e₁,
      HeisenbergThreeDimAlg.e₂] at hv
  have hδs : coboundaryMap s s ≠ 0 := by
    intro h
    have hv := congrArg
      (doubleDualPairing (HeisenbergThreeDimAlg.f₂ K) (HeisenbergThreeDimAlg.f₂ K))
      (DFunLike.congr_fun h (HeisenbergThreeDimAlg.e₀ K))
    simp [s, HeisenbergThreeDimAlg.f₂, HeisenbergThreeDimAlg.e₀, HeisenbergThreeDimAlg.e₁,
      HeisenbergThreeDimAlg.e₂] at hv
  exact ⟨hsr, hss, hr_ne, hs_ne, hrs_ne, hfs, hayb, hoo, hqt, hδr, hδs⟩

/-- Commutative dual-number algebra $K[\varepsilon]/(\varepsilon^2)$ used to separate covariant
bialgebras from quasitriangular covariant bialgebras (Corollary 4.3). -/
@[ext]
structure DualEpsAlg (K : Type*) where
  /-- Constant coefficient (along $1$). -/
  c₀ : K
  /-- Dual coefficient (along $\varepsilon$). -/
  c₁ : K

namespace DualEpsAlg
variable {K : Type*} [CommRing K]

instance : Zero (DualEpsAlg K) := ⟨⟨0, 0⟩⟩
instance : Inhabited (DualEpsAlg K) := ⟨0⟩
instance : Add (DualEpsAlg K) := ⟨fun u v ↦ ⟨u.c₀ + v.c₀, u.c₁ + v.c₁⟩⟩
instance : Neg (DualEpsAlg K) := ⟨fun u ↦ ⟨-u.c₀, -u.c₁⟩⟩
instance : Sub (DualEpsAlg K) := ⟨fun u v ↦ ⟨u.c₀ - v.c₀, u.c₁ - v.c₁⟩⟩
instance : SMul ℕ (DualEpsAlg K) := ⟨fun n u ↦ ⟨n • u.c₀, n • u.c₁⟩⟩
instance : SMul ℤ (DualEpsAlg K) := ⟨fun z u ↦ ⟨z • u.c₀, z • u.c₁⟩⟩
instance : SMul K (DualEpsAlg K) := ⟨fun c u ↦ ⟨c * u.c₀, c * u.c₁⟩⟩
instance : Mul (DualEpsAlg K) := ⟨fun u v ↦ ⟨u.c₀ * v.c₀, u.c₀ * v.c₁ + u.c₁ * v.c₀⟩⟩

@[simp] lemma zero_c₀ : (0 : DualEpsAlg K).c₀ = 0 := rfl
@[simp] lemma zero_c₁ : (0 : DualEpsAlg K).c₁ = 0 := rfl
@[simp] lemma add_c₀ (u v : DualEpsAlg K) : (u + v).c₀ = u.c₀ + v.c₀ := rfl
@[simp] lemma add_c₁ (u v : DualEpsAlg K) : (u + v).c₁ = u.c₁ + v.c₁ := rfl
@[simp] lemma neg_c₀ (u : DualEpsAlg K) : (-u).c₀ = -u.c₀ := rfl
@[simp] lemma neg_c₁ (u : DualEpsAlg K) : (-u).c₁ = -u.c₁ := rfl
@[simp] lemma sub_c₀ (u v : DualEpsAlg K) : (u - v).c₀ = u.c₀ - v.c₀ := rfl
@[simp] lemma sub_c₁ (u v : DualEpsAlg K) : (u - v).c₁ = u.c₁ - v.c₁ := rfl
@[simp] lemma nsmul_c₀ (n : ℕ) (u : DualEpsAlg K) : (n • u).c₀ = n • u.c₀ := rfl
@[simp] lemma nsmul_c₁ (n : ℕ) (u : DualEpsAlg K) : (n • u).c₁ = n • u.c₁ := rfl
@[simp] lemma zsmul_c₀ (z : ℤ) (u : DualEpsAlg K) : (z • u).c₀ = z • u.c₀ := rfl
@[simp] lemma zsmul_c₁ (z : ℤ) (u : DualEpsAlg K) : (z • u).c₁ = z • u.c₁ := rfl
@[simp] lemma smul_c₀ (c : K) (u : DualEpsAlg K) : (c • u).c₀ = c * u.c₀ := rfl
@[simp] lemma smul_c₁ (c : K) (u : DualEpsAlg K) : (c • u).c₁ = c * u.c₁ := rfl
@[simp] lemma mul_c₀ (u v : DualEpsAlg K) : (u * v).c₀ = u.c₀ * v.c₀ := rfl
@[simp] lemma mul_c₁ (u v : DualEpsAlg K) : (u * v).c₁ = u.c₀ * v.c₁ + u.c₁ * v.c₀ := rfl

instance instNonUnitalRing : NonUnitalRing (DualEpsAlg K) where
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
  left_distrib _ _ _ := by ext <;> simp [mul_add]; ring
  right_distrib _ _ _ := by ext <;> simp [add_mul]; ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring

instance instModule : Module K (DualEpsAlg K) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

instance : IsScalarTower K (DualEpsAlg K) (DualEpsAlg K) :=
  ⟨fun _ _ _ ↦ by ext <;> simp <;> ring⟩
instance : SMulCommClass K (DualEpsAlg K) (DualEpsAlg K) :=
  ⟨fun _ _ _ ↦ by ext <;> simp <;> ring⟩

variable (K) in
def e₀ : DualEpsAlg K := ⟨1, 0⟩
variable (K) in
def e₁ : DualEpsAlg K := ⟨0, 1⟩

@[simp] lemma e₀_mul_e₀ : e₀ K * e₀ K = e₀ K := by ext <;> simp [e₀]
@[simp] lemma e₀_mul_e₁ : e₀ K * e₁ K = e₁ K := by ext <;> simp [e₀, e₁]
@[simp] lemma e₁_mul_e₀ : e₁ K * e₀ K = e₁ K := by ext <;> simp [e₀, e₁]
@[simp] lemma e₁_mul_e₁ : e₁ K * e₁ K = 0 := by ext <;> simp [e₁]

lemma eq_smul_e₀_add_smul_e₁ (u : DualEpsAlg K) : u = u.c₀ • e₀ K + u.c₁ • e₁ K := by
  ext <;> simp [e₀, e₁]

variable (K) in
def f₀ : Module.Dual K (DualEpsAlg K) :=
  { toFun := fun u ↦ u.c₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
variable (K) in
def f₁ : Module.Dual K (DualEpsAlg K) :=
  { toFun := fun u ↦ u.c₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

variable (K) in
noncomputable def stdBasis : Module.Basis (Fin 2) K (DualEpsAlg K) :=
  Module.Basis.ofEquivFun
    { toFun := fun u i ↦ if i = 0 then u.c₀ else u.c₁
      invFun := fun v ↦ ⟨v 0, v 1⟩
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun v ↦ by funext i; fin_cases i <;> simp
      map_add' := fun _ _ ↦ by funext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> simp }

instance instFree : Module.Free K (DualEpsAlg K) :=
  Module.Free.of_basis (stdBasis K)

end DualEpsAlg

/-- Separation witness for Corollary 4.3: on $K[\varepsilon]/(\varepsilon^2)$ over any nontrivial
commutative ring $K$, $r = 1 \otimes \varepsilon - \varepsilon \otimes 1$ is skew-symmetric and
induces a covariant bialgebra $(A, \delta_r, \delta_r, \delta_r)$, yet fails the associative
Yang–Baxter equation (hence fails `IsQuasitriangularCovariantBialgebra` and `IsOOperatorPair`). -/
theorem dualEps_covariantBialgebra_not_quasitriangular (K : Type*) [CommRing K] [Nontrivial K] :
    let r : DualEpsAlg K ⊗[K] DualEpsAlg K :=
      DualEpsAlg.e₀ K ⊗ₜ[K] DualEpsAlg.e₁ K - DualEpsAlg.e₁ K ⊗ₜ[K] DualEpsAlg.e₀ K
    IsSkewSymmetricTensor r ∧
      IsCovariantBialgebra (coboundaryMap r r) (coboundaryMap r r) (coboundaryMap r r) ∧
      ¬ IsAssocYangBaxterPair r r ∧
      ¬ IsQuasitriangularCovariantBialgebra r r ∧
      ¬ IsOOperatorPair (dualAdjointBimodule K (DualEpsAlg K)) (tensorToMap r) (tensorToMap r) := by
  intro r
  have hskew : IsSkewSymmetricTensor r := isSkewSymmetricTensor_tmul_sub _ _
  have hayb_eq : aybPairFst r r =
      -((DualEpsAlg.e₀ K ⊗ₜ[K] DualEpsAlg.e₁ K) ⊗ₜ[K] DualEpsAlg.e₁ K +
        (DualEpsAlg.e₁ K ⊗ₜ[K] DualEpsAlg.e₀ K) ⊗ₜ[K] DualEpsAlg.e₁ K +
        (DualEpsAlg.e₁ K ⊗ₜ[K] DualEpsAlg.e₁ K) ⊗ₜ[K] DualEpsAlg.e₀ K) := by
    simp only [aybPairFst, r, map_sub, LinearMap.sub_apply, mul13_12_tmul, mul12_23_tmul,
      mul23_13_tmul, DualEpsAlg.e₀_mul_e₀, DualEpsAlg.e₀_mul_e₁, DualEpsAlg.e₁_mul_e₀,
      DualEpsAlg.e₁_mul_e₁, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    abel
  have hcomm_act : ∀ a : DualEpsAlg K,
      leftActTensor3 a (aybPairFst r r) = rightActTensor3 a (aybPairFst r r) := by
    intro a
    rw [hayb_eq, DualEpsAlg.eq_smul_e₀_add_smul_e₁ a]
    have hmul : ∀ u : DualEpsAlg K,
        (a.c₀ • DualEpsAlg.e₀ K + a.c₁ • DualEpsAlg.e₁ K) * u =
          a.c₀ • (DualEpsAlg.e₀ K * u) + a.c₁ • (DualEpsAlg.e₁ K * u) := by
      intro u; simp [add_mul, smul_mul_assoc]
    have hmul' : ∀ u : DualEpsAlg K,
        u * (a.c₀ • DualEpsAlg.e₀ K + a.c₁ • DualEpsAlg.e₁ K) =
          a.c₀ • (u * DualEpsAlg.e₀ K) + a.c₁ • (u * DualEpsAlg.e₁ K) := by
      intro u; simp [mul_add, mul_smul_comm]
    simp only [map_neg, map_add, leftActTensor3_tmul, rightActTensor3_tmul, hmul, hmul',
      DualEpsAlg.e₀_mul_e₀, DualEpsAlg.e₀_mul_e₁, DualEpsAlg.e₁_mul_e₀, DualEpsAlg.e₁_mul_e₁,
      smul_zero, add_zero, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    abel
  have hcoassoc :
      TensorProduct.map (coboundaryMap r r) LinearMap.id ∘ₗ coboundaryMap r r =
        (TensorProduct.assoc K (DualEpsAlg K) (DualEpsAlg K) (DualEpsAlg K)).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (coboundaryMap r r) ∘ₗ coboundaryMap r r := by
    ext a; apply sub_eq_zero.mp
    have hdef := coboundary_coassoc_defect r r a
    have hsame : aybPairSnd r r = aybPairFst r r := rfl
    rw [hsame, hcomm_act a, sub_self] at hdef
    exact hdef
  have hcov : IsCovariantBialgebra (coboundaryMap r r) (coboundaryMap r r) (coboundaryMap r r) :=
    ⟨hcoassoc, hcoassoc, hcoassoc, fun a b ↦ coboundaryMap_mul r r r a b,
      fun a b ↦ coboundaryMap_mul r r r a b, fun a b ↦ coboundaryMap_mul r r r a b,
      fun a b ↦ coboundaryMap_mul r r r a b⟩
  have hnot_ayb : ¬ IsAssocYangBaxterPair r r := by
    intro h
    have hp := congrArg
      (tripleDualPairing (DualEpsAlg.f₀ K) (DualEpsAlg.f₁ K) (DualEpsAlg.f₁ K)) h.1
    rw [hayb_eq] at hp
    simp [DualEpsAlg.f₀, DualEpsAlg.f₁, DualEpsAlg.e₀, DualEpsAlg.e₁] at hp
  have hnot_qt : ¬ IsQuasitriangularCovariantBialgebra r r := fun h ↦ hnot_ayb h.2
  have hnot_oo : ¬ IsOOperatorPair (dualAdjointBimodule K (DualEpsAlg K))
      (tensorToMap r) (tensorToMap r) :=
    fun h ↦ hnot_ayb ((isAssocYangBaxterPair_iff_isOOperatorPair hskew hskew).mpr h)
  exact ⟨hskew, hcov, hnot_ayb, hnot_qt, hnot_oo⟩

end ConcreteWitnesses

end Papers.arxiv_1710_05232
