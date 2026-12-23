/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengwei Liu, Kim Morrison, David
   Penneys, "Lifting shadings on symmetrically self-dual subfactor planar algebras",
   arXiv:1709.05023 (v1), https://arxiv.org/abs/1709.05023. Original paper copyright (c) 2017
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
module

public import Papers.arxiv_1709_05023.PlanarTangle
public import PaperLib.LinearAlgebra.PiTensorProduct.Braid
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Algebra.Star.Basic

/-!
# Planar algebras, duals and re-shading

An unshaded (respectively shaded) planar algebra is an algebra over the operad of unshaded
(respectively shaded) planar tangles: a family of modules `P_c`, one for each colour, together
with a multilinear map `Z(T) : ⨂ᵢ P_{cᵢ} → P_{c₀}` for each tangle `T`, compatible with identity
tangles, relabelling of input disks and composition of tangles. This module sets up algebras over
a `ColoredOperad`, specialises them to a `PlanarTangleSystem`, and formalizes Definitions 1.3 and
1.4 of Liu, Morrison and Penneys, *Lifting shadings on symmetrically self-dual subfactor planar
algebras* (`arXiv:1709.05023v1`).

As in Remark 1.2, `P.Space n` for an unshaded planar algebra `P` is the space of boxes with `n`
strands, whereas `P.Space (n, ±)` for a shaded planar algebra is the space of boxes with `2 * n`
strands.

## Main definitions

* `ColoredOperad.Algebra R O`: an algebra over the coloured operad `O` in `R`-modules, with
  isomorphisms `ColoredOperad.Algebra.Iso` and restriction `ColoredOperad.Algebra.pullback` along
  a morphism of operads.
* `UnshadedPlanarAlgebra R T`, `ShadedPlanarAlgebra R T`: algebras over the unshaded and the
  shaded tangles of a `PlanarTangleSystem` `T` (Notation 1.1).
* `ShadedPlanarAlgebra.dual`: the dual planar algebra, obtained by reversing the shading
  (Definition 1.3). It is the restriction of `P` along `S ↦ S^op`.
* `SelfDuality P`, `SelfDuality.IsInvolutive`, `SymmetricSelfDuality P`: an isomorphism
  `Φ : P ≅ P.dual`, the condition `Φ² = id`, and the two bundled together (Definition 1.3).
* `UnshadedPlanarAlgebra.reShade`: the shaded planar algebra `P_{n,±} = P_{2n}` obtained from an
  unshaded planar algebra by re-shading (Definition 1.4). It is the restriction of `P` along
  `S ↦ S^un`. Switching the shading is the symmetric self-duality
  `UnshadedPlanarAlgebra.reShadeSymmetricSelfDuality`.
* `ShadedPlanarStarAlgebra R T`, `StarSelfDuality P`: shaded planar algebras with a conjugate
  linear involution on each box space, and their `∗`-self-dualities, as used in Section 3.
  `StarSelfDuality.square` is `Ψ²`, as a `∗`-automorphism of `P`.

## Implementation notes

The box spaces form a family `Space : C → Type _` indexed by colours, and the colours of a
composite tangle are only propositionally equal to those of its constituents. Elements are
therefore moved between equal colours with `P.cast h` (an abbreviation for
`LinearEquiv.castIndex R P.Space h`). Any two such transports with the same source and target are
equal, and `castIndex_trans_apply` merges consecutive ones; the lemmas `cast_Z_congr`,
`cast_Z_unit`, `cast_Z_reindex` and `cast_Z_partialComp` state the algebra laws with an arbitrary
transport on the output so that they can be used as rewrite rules.
-/

namespace Papers.arxiv_1709_05023

public section

open CategoryTheory.Operad

universe c c' u v v' w

/-! ### Transport along equalities of colours -/

section CastIndex

variable {R : Type*} [Semiring R] {α β : Type*}

/-- Transport along `a = a` is the identity. -/
lemma castIndex_rfl_apply (M : α → Type*) [∀ a, AddCommMonoid (M a)] [∀ a, Module R (M a)]
    {a : α} (h : a = a) (x : M a) :
    LinearEquiv.castIndex R M h x = x := rfl

/-- Consecutive transports compose. -/
lemma castIndex_trans_apply (M : α → Type*) [∀ a, AddCommMonoid (M a)] [∀ a, Module R (M a)]
    {a b c : α} (h₁ : a = b) (h₂ : b = c) (x : M a) :
    LinearEquiv.castIndex R M h₂ (LinearEquiv.castIndex R M h₁ x) =
      LinearEquiv.castIndex R M (h₁.trans h₂) x := by
  subst h₁ h₂
  rfl

/-- Transport in a reindexed family `M ∘ f` is transport in `M`. -/
lemma castIndex_comp_fun (f : α → β) (M : β → Type*)
    [∀ b, AddCommMonoid (M b)] [∀ b, Module R (M b)] {a₁ a₂ : α} (h : a₁ = a₂) (x : M (f a₁)) :
    LinearEquiv.castIndex R (fun a => M (f a)) h x =
      LinearEquiv.castIndex R M (congrArg f h) x := by
  subst h
  rfl

/-- A family of linear equivalences commutes with transport. -/
lemma linearEquiv_family_castIndex {M N : α → Type*}
    [∀ a, AddCommMonoid (M a)] [∀ a, Module R (M a)]
    [∀ a, AddCommMonoid (N a)] [∀ a, Module R (N a)]
    (f : ∀ a, M a ≃ₗ[R] N a) {a b : α} (h : a = b) (x : M a) :
    f b (LinearEquiv.castIndex R M h x) = LinearEquiv.castIndex R N h (f a x) := by
  subst h
  rfl

end CastIndex

/-! ### Algebras over a coloured operad -/

namespace ColoredOperad

/-- An algebra over the coloured operad `O` in modules over a commutative ring `R`: a module
`Space c` for each colour `c`, and for each operation `θ` a multilinear map
`Z θ : ∏ᵢ Space (inColor θ i) → Space (outColor θ)`, compatible with identities, relabelling of
inputs and partial composition. -/
structure Algebra (R : Type u) [CommRing R] {C : Type c} (O : ColoredOperad.{c, v} C) :
    Type (max c u v (w + 1)) where
  /-- The module attached to a colour. -/
  Space : C → Type w
  /-- Each `Space c` is an additive commutative group. -/
  instAddCommGroup : ∀ c, AddCommGroup (Space c)
  /-- Each `Space c` is an `R`-module. -/
  instModule : ∀ c, Module R (Space c)
  /-- The action (the partition function, for planar tangles) of an operation. -/
  Z : {I : Type} → [Finite I] → (θ : O.Op I) →
    MultilinearMap (RingHom.id R) (fun i : I => Space (O.inColor θ i)) (Space (O.outColor θ))
  /-- Identity operations act as the identity. -/
  Z_unit : ∀ (c : C) (x : ∀ u : PUnit, Space (O.inColor (O.unit c) u)),
    LinearEquiv.castIndex R Space (O.outColor_unit c) (Z (O.unit c) x) =
      LinearEquiv.castIndex R Space (O.inColor_unit c PUnit.unit) (x PUnit.unit)
  /-- The action is compatible with relabelling of inputs. -/
  Z_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (θ : O.Op I)
    (x : ∀ i' : I', Space (O.inColor (O.reindex e θ) i')),
    LinearEquiv.castIndex R Space (O.outColor_reindex e θ) (Z (O.reindex e θ) x) =
      Z θ (fun i => LinearEquiv.castIndex R Space
        (by rw [O.inColor_reindex, e.apply_symm_apply]) (x (e.symm i)))
  /-- The action of a composite `θ ∘_{i₀} φ` is the composite of the actions:
  `Z(θ ∘_{i₀} φ) = Z(θ) ∘_{i₀} Z(φ)`. -/
  Z_partialComp : ∀ {I J : Type} [Finite I] [Finite J] (i₀ : I) (θ : O.Op I) (φ : O.Op J)
    (h : O.outColor φ = O.inColor θ i₀)
    (x : ∀ p : GraftIndex I i₀ J, Space (O.inColor (O.partialComp i₀ θ φ h) p)),
    LinearEquiv.castIndex R Space (O.outColor_partialComp i₀ θ φ h)
      (Z (O.partialComp i₀ θ φ h) x) =
      Z θ (fun i => by
        classical
        exact if hi : i = i₀ then
          LinearEquiv.castIndex R Space (by rw [hi, h])
            (Z φ (fun j => LinearEquiv.castIndex R Space
              (O.inColor_partialComp_inr i₀ θ φ h j) (x (Sum.inr j))))
        else
          LinearEquiv.castIndex R Space
            (O.inColor_partialComp_inl i₀ θ φ h ⟨i, hi⟩) (x (Sum.inl ⟨i, hi⟩)))

attribute [instance] Algebra.instAddCommGroup Algebra.instModule

namespace Algebra

variable {R : Type u} [CommRing R] {C : Type c} {O : ColoredOperad.{c, v} C}

section Laws

variable (P : Algebra.{c, u, v, w} R O) {I J : Type} [Finite I] [Finite J]

/-- Transport between the spaces of two equal colours. -/
protected abbrev cast {a b : C} (h : a = b) : P.Space a ≃ₗ[R] P.Space b :=
  LinearEquiv.castIndex R P.Space h

/-- Two evaluations of the same operation agree as soon as their inputs agree. -/
theorem cast_Z_ext {θ : O.Op I} {x y : ∀ i, P.Space (O.inColor θ i)} (hxy : ∀ i, x i = y i)
    {a : C} (h₁ h₂ : O.outColor θ = a) :
    P.cast h₁ (P.Z θ x) = P.cast h₂ (P.Z θ y) := by
  rw [funext hxy]

/-- Evaluation of an operation, transported along an equality of operations. -/
theorem cast_Z_congr {θ₁ θ₂ : O.Op I} (hθ : θ₁ = θ₂) (x : ∀ i, P.Space (O.inColor θ₁ i))
    {a : C} (h : O.outColor θ₁ = a) :
    P.cast h (P.Z θ₁ x) =
      P.cast (hθ ▸ h) (P.Z θ₂ fun i => P.cast (by rw [hθ]) (x i)) := by
  subst hθ
  rfl

/-- `Z_unit` with an arbitrary transport on the output. -/
theorem cast_Z_unit (c : C) (x : ∀ u : PUnit, P.Space (O.inColor (O.unit c) u))
    {a : C} (h : O.outColor (O.unit c) = a) :
    P.cast h (P.Z (O.unit c) x) =
      P.cast ((O.inColor_unit c PUnit.unit).trans ((O.outColor_unit c).symm.trans h))
        (x PUnit.unit) := by
  have key := congrArg (P.cast ((O.outColor_unit c).symm.trans h)) (P.Z_unit c x)
  simpa only [castIndex_trans_apply] using key

/-- `Z_reindex` with an arbitrary transport on the output. -/
theorem cast_Z_reindex {I' : Type} [Finite I'] (e : I' ≃ I) (θ : O.Op I)
    (x : ∀ i' : I', P.Space (O.inColor (O.reindex e θ) i'))
    {a : C} (h : O.outColor (O.reindex e θ) = a) :
    P.cast h (P.Z (O.reindex e θ) x) =
      P.cast ((O.outColor_reindex e θ).symm.trans h)
        (P.Z θ fun i => P.cast (by rw [O.inColor_reindex, e.apply_symm_apply]) (x (e.symm i))) := by
  have key := congrArg (P.cast ((O.outColor_reindex e θ).symm.trans h)) (P.Z_reindex e θ x)
  simpa only [castIndex_trans_apply] using key

/-- `Z_partialComp` with an arbitrary transport on the output. -/
theorem cast_Z_partialComp (i₀ : I) (θ : O.Op I) (φ : O.Op J)
    (hφ : O.outColor φ = O.inColor θ i₀)
    (x : ∀ p : GraftIndex I i₀ J, P.Space (O.inColor (O.partialComp i₀ θ φ hφ) p))
    {a : C} (h : O.outColor (O.partialComp i₀ θ φ hφ) = a) :
    P.cast h (P.Z (O.partialComp i₀ θ φ hφ) x) =
      P.cast ((O.outColor_partialComp i₀ θ φ hφ).symm.trans h)
        (P.Z θ fun i => by
          classical
          exact if hi : i = i₀ then
            P.cast (by rw [hi, hφ])
              (P.Z φ fun j => P.cast (O.inColor_partialComp_inr i₀ θ φ hφ j) (x (Sum.inr j)))
          else P.cast (O.inColor_partialComp_inl i₀ θ φ hφ ⟨i, hi⟩) (x (Sum.inl ⟨i, hi⟩))) := by
  have key := congrArg (P.cast ((O.outColor_partialComp i₀ θ φ hφ).symm.trans h))
    (P.Z_partialComp i₀ θ φ hφ x)
  simpa only [castIndex_trans_apply] using key

/-- The linear map `P_a → P_b` given by a unary operation `θ` with input colour `a` and output
colour `b`. -/
def unaryMap (θ : O.Op PUnit) {a b : C} (hin : O.inColor θ PUnit.unit = a)
    (hout : O.outColor θ = b) : P.Space a →ₗ[R] P.Space b :=
  (P.cast hout).toLinearMap ∘ₗ
    (MultilinearMap.ofSubsingleton (RingHom.id R) (P.Space a) (P.Space (O.outColor θ))
      PUnit.unit).symm ((P.Z θ).compLinearMap fun _ => (P.cast hin.symm).toLinearMap)

lemma unaryMap_apply (θ : O.Op PUnit) {a b : C} (hin : O.inColor θ PUnit.unit = a)
    (hout : O.outColor θ = b) (x : P.Space a) :
    P.unaryMap θ hin hout x = P.cast hout (P.Z θ fun _ => P.cast hin.symm x) := by
  rfl

end Laws

/-- An isomorphism of algebras over a coloured operad: a linear equivalence in each colour,
intertwining the actions of all operations. -/
structure Iso (P Q : Algebra.{c, u, v, w} R O) : Type (max c u v w) where
  /-- The linear equivalence in each colour. -/
  toLinearEquiv : ∀ c : C, P.Space c ≃ₗ[R] Q.Space c
  /-- The equivalences intertwine the action of every operation. -/
  map_Z : ∀ {I : Type} [Finite I] (θ : O.Op I) (x : ∀ i : I, P.Space (O.inColor θ i)),
    toLinearEquiv (O.outColor θ) (P.Z θ x) =
      Q.Z θ (fun i => toLinearEquiv (O.inColor θ i) (x i))

namespace Iso

variable {P Q : Algebra.{c, u, v, w} R O}

instance : CoeFun (Iso P Q) fun _ => ∀ c : C, P.Space c ≃ₗ[R] Q.Space c :=
  ⟨Iso.toLinearEquiv⟩

/-- An isomorphism of algebras commutes with transport between equal colours. -/
lemma map_cast (α : Iso P Q) {a b : C} (h : a = b) (x : P.Space a) :
    α b (P.cast h x) = Q.cast h (α a x) :=
  linearEquiv_family_castIndex α.toLinearEquiv h x

end Iso

/-- Restriction of an algebra `P` over `O'` along a morphism of coloured operads `F : O → O'`
covering `f` on colours: the space of colour `c` is `P.Space (f c)`, and an operation `θ` acts as
`F.map θ`. -/
@[expose, reducible] def pullback {C' : Type c'} {O' : ColoredOperad.{c', v'} C'} {f : C → C'}
    (P : Algebra.{c', u, v', w} R O') (F : O.Hom O' f) : Algebra.{c, u, v, w} R O where
  Space c := P.Space (f c)
  instAddCommGroup c := P.instAddCommGroup (f c)
  instModule c := P.instModule (f c)
  Z θ :=
    (P.cast (F.outColor_map θ)).toLinearMap.compMultilinearMap
      ((P.Z (F.map θ)).compLinearMap fun i => (P.cast (F.inColor_map θ i).symm).toLinearMap)
  Z_unit c x := by
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      LinearEquiv.coe_toLinearMap]
    rw [castIndex_comp_fun f P.Space, castIndex_trans_apply, P.cast_Z_congr (F.map_unit c),
      P.cast_Z_unit]
    simp only [castIndex_comp_fun f P.Space, castIndex_trans_apply]
  Z_reindex e θ x := by
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      LinearEquiv.coe_toLinearMap]
    rw [castIndex_comp_fun f P.Space, castIndex_trans_apply, P.cast_Z_congr (F.map_reindex e θ),
      P.cast_Z_reindex]
    refine P.cast_Z_ext (fun i => ?_) _ _
    simp only [castIndex_comp_fun f P.Space, castIndex_trans_apply]
  Z_partialComp i₀ θ φ h x := by
    classical
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      LinearEquiv.coe_toLinearMap]
    rw [castIndex_comp_fun f P.Space, castIndex_trans_apply,
      P.cast_Z_congr (F.map_partialComp i₀ θ φ h), P.cast_Z_partialComp]
    refine P.cast_Z_ext (fun i => ?_) _ _
    by_cases hi : i = i₀ <;>
      simp only [hi, ↓reduceDIte, castIndex_comp_fun f P.Space, castIndex_trans_apply]

/-- The action of an operation on a restricted algebra. -/
lemma pullback_Z_apply {C' : Type c'} {O' : ColoredOperad.{c', v'} C'} {f : C → C'}
    (P : Algebra.{c', u, v', w} R O') (F : O.Hom O' f) {I : Type} [Finite I] (θ : O.Op I)
    (x : ∀ i, P.Space (f (O.inColor θ i))) :
    (P.pullback F).Z θ x =
      P.cast (F.outColor_map θ)
        (P.Z (F.map θ) fun i => P.cast (F.inColor_map θ i).symm (x i)) :=
  rfl

end Algebra

end ColoredOperad

/-! ### Unshaded and shaded planar algebras -/

/-- An unshaded planar algebra over a commutative ring `R` (Notation 1.1): an algebra over the
operad of unshaded planar tangles of `T`. `P.Space n` is the space of boxes with `n` strands, and
`P.Z U` is the partition function of an unshaded tangle `U`. -/
abbrev UnshadedPlanarAlgebra (R : Type u) [CommRing R] (T : PlanarTangleSystem.{v}) :
    Type (max u v (w + 1)) :=
  ColoredOperad.Algebra.{0, u, v, w} R T.unshaded

/-- A shaded planar algebra over a commutative ring `R` (Notation 1.1): an algebra over the
operad of shaded planar tangles of `T`. `P.Space (n, ±)` is the space of boxes with `2 * n`
strands whose distinguished interval lies in a `±` region (Remark 1.2), and `P.Z S` is the
partition function of a shaded tangle `S`. -/
abbrev ShadedPlanarAlgebra (R : Type u) [CommRing R] (T : PlanarTangleSystem.{v}) :
    Type (max u v (w + 1)) :=
  ColoredOperad.Algebra.{0, u, v, w} R T.shaded

namespace UnshadedPlanarAlgebra

variable {R : Type u} [CommRing R] {T : PlanarTangleSystem.{v}}

/-- An isomorphism of unshaded planar algebras. -/
abbrev Iso (P Q : UnshadedPlanarAlgebra.{u, v, w} R T) : Type (max u v w) :=
  ColoredOperad.Algebra.Iso P Q

/-- An unshaded planar algebra is *even-supported* if `P_{2n+1} = (0)` for all `n ≥ 0`, as
required in Definition 1.4. These are the `ℤ/2`-graded unshaded planar algebras of
Definition 1.7. -/
@[expose] def IsEvenSupported (P : UnshadedPlanarAlgebra.{u, v, w} R T) : Prop :=
  ∀ n : ℕ, Subsingleton (P.Space (2 * n + 1))

/-- The box spaces of odd degree of an even-supported unshaded planar algebra are zero. -/
lemma subsingleton_of_odd {P : UnshadedPlanarAlgebra.{u, v, w} R T} (hP : P.IsEvenSupported)
    {n : ℕ} (hn : Odd n) : Subsingleton (P.Space n) := by
  obtain ⟨k, rfl⟩ := hn
  exact hP k

/-- In an even-supported unshaded planar algebra, any multilinear map with the source and target
of the partition function of a tangle `U` vanishes unless every disk of `U` has an even number of
boundary points: otherwise one of the box spaces involved is zero. -/
lemma IsEvenSupported.eq_zero_of_not_isEven {P : UnshadedPlanarAlgebra.{u, v, w} R T}
    (hP : P.IsEvenSupported) {I : Type} [Finite I] {U : T.unshaded.Op I} (hU : ¬ IsEvenTangle U)
    (f : MultilinearMap (RingHom.id R) (fun i : I => P.Space (T.unshaded.inColor U i))
      (P.Space (T.unshaded.outColor U)))
    (x : ∀ i : I, P.Space (T.unshaded.inColor U i)) : f x = 0 := by
  by_cases hout : Even (T.unshaded.outColor U)
  · obtain ⟨i, hi⟩ : ∃ i, ¬ Even (T.unshaded.inColor U i) := by
      by_contra hall
      exact hU ⟨hout, fun i => not_not.mp (not_exists.mp hall i)⟩
    have := subsingleton_of_odd hP (Nat.not_even_iff_odd.mp hi)
    exact f.map_coord_zero i (Subsingleton.elim _ _)
  · have := subsingleton_of_odd hP (Nat.not_even_iff_odd.mp hout)
    exact Subsingleton.elim _ _

end UnshadedPlanarAlgebra

namespace ShadedPlanarAlgebra

variable {R : Type u} [CommRing R] {T : PlanarTangleSystem.{v}}

/-- An isomorphism of shaded planar algebras. -/
abbrev Iso (P Q : ShadedPlanarAlgebra.{u, v, w} R T) : Type (max u v w) :=
  ColoredOperad.Algebra.Iso P Q

/-- **Definition 1.3.** The dual planar algebra of a shaded planar algebra `P`, obtained by
reversing the shading: `P.dual.Space (n, ±) = P.Space (n, ∓)`, and a shaded tangle `S` acts as
`S^op` does on `P`. -/
@[expose, reducible] def dual (P : ShadedPlanarAlgebra.{u, v, w} R T) :
    ShadedPlanarAlgebra.{u, v, w} R T :=
  P.pullback T.opHom

/-- The partition function of the dual planar algebra: `S` acts as `S^op`. -/
lemma dual_Z_apply (P : ShadedPlanarAlgebra.{u, v, w} R T) {I : Type} [Finite I]
    (S : T.shaded.Op I) (x : ∀ i : I, P.dual.Space (T.shaded.inColor S i)) :
    P.dual.Z S x =
      P.cast (T.outColor_op S) (P.Z (T.op S) fun i => P.cast (T.inColor_op S i).symm (x i)) :=
  rfl

/-- Transport in the dual planar algebra is transport in `P`. -/
lemma dual_cast (P : ShadedPlanarAlgebra.{u, v, w} R T) {c₁ c₂ : ℕ × Shading} (h : c₁ = c₂)
    (x : P.dual.Space c₁) :
    P.dual.cast h x = P.cast (congrArg Shading.flipColor h) x :=
  castIndex_comp_fun Shading.flipColor P.Space h x

end ShadedPlanarAlgebra

/-! ### Definition 1.3: self-duality and symmetric self-duality -/

/-- **Definition 1.3.** A shaded planar algebra `P` is *self-dual* if there is an isomorphism of
shaded planar algebras `Φ : P ≅ P.dual`; such a `Φ` is a self-duality. Its components are
`(Φ_+, Φ_-) : (P_+, P_-) → (P_-, P_+)`, and `Φ.map_Z` says that `Φ ∘ Z(S) = Z(S^op) ∘ (⨂ Φ)`. -/
abbrev SelfDuality {R : Type u} [CommRing R] {T : PlanarTangleSystem.{v}}
    (P : ShadedPlanarAlgebra.{u, v, w} R T) :=
  ShadedPlanarAlgebra.Iso P P.dual

namespace SelfDuality

variable {R : Type u} [CommRing R] {T : PlanarTangleSystem.{v}}
  {P : ShadedPlanarAlgebra.{u, v, w} R T}

/-- **Definition 1.3.** The condition `Φ² = id_P` on a self-duality `Φ : P ≅ P.dual`. -/
@[expose] def IsInvolutive (Φ : SelfDuality P) : Prop :=
  ∀ (n : ℕ) (s : Shading) (x : P.Space (n, s)),
    Φ (n, s.flip) (Φ (n, s) x) = P.cast (by simp) x

/-- **Definition 1.3.** `Φ² = id` is equivalent to `Φ_∓ ∘ Φ_± = id_{P_±}`. -/
theorem isInvolutive_iff (Φ : SelfDuality P) :
    Φ.IsInvolutive ↔
      (∀ (n : ℕ) (x : P.Space (n, Shading.unshaded)),
        Φ (n, Shading.shaded) (Φ (n, Shading.unshaded) x) = x) ∧
      (∀ (n : ℕ) (x : P.Space (n, Shading.shaded)),
        Φ (n, Shading.unshaded) (Φ (n, Shading.shaded) x) = x) :=
  ⟨fun h => ⟨fun n x => h n .unshaded x, fun n x => h n .shaded x⟩,
    fun h n s x => by cases s <;> [exact h.left n x; exact h.right n x]⟩

/-- A self-duality commutes with transport between equal colours. -/
theorem map_cast' (Φ : SelfDuality P) {a b : ℕ × Shading} (h : a = b) (x : P.Space a) :
    Φ b (P.cast h x) = P.cast (congrArg Shading.flipColor h) (Φ a x) := by
  subst h
  rfl

/-- The intertwining property of a self-duality, stated in `P` alone:
`Φ ∘ Z(S) = Z(S^op) ∘ (⨂ Φ)`. -/
theorem map_Z_op (Φ : SelfDuality P) {I : Type} [Finite I]
    (S : T.shaded.Op I) (x : ∀ i : I, P.Space (T.shaded.inColor S i)) :
    Φ (T.shaded.outColor S) (P.Z S x) =
      P.cast (T.outColor_op S)
        (P.Z (T.op S) fun i => P.cast (T.inColor_op S i).symm (Φ (T.shaded.inColor S i) (x i))) :=
  Φ.map_Z S x

end SelfDuality

/-- **Definition 1.3.** A *symmetric self-duality* of a shaded planar algebra `P`: an isomorphism
`Φ : P ≅ P.dual` with `Φ² = id_P`. A shaded planar algebra with a symmetric self-duality is
called symmetrically self-dual. -/
structure SymmetricSelfDuality {R : Type u} [CommRing R] {T : PlanarTangleSystem.{v}}
    (P : ShadedPlanarAlgebra.{u, v, w} R T) extends ShadedPlanarAlgebra.Iso P P.dual where
  /-- `Φ² = id_P`. -/
  involutive : SelfDuality.IsInvolutive toIso

namespace SymmetricSelfDuality

variable {R : Type u} [CommRing R] {T : PlanarTangleSystem.{v}}
  {P : ShadedPlanarAlgebra.{u, v, w} R T}

instance : CoeFun (SymmetricSelfDuality P) fun _ => ∀ c : ℕ × Shading, P.Space c ≃ₗ[R]
    P.dual.Space c :=
  ⟨fun Φ => Φ.toLinearEquiv⟩

/-- A symmetric self-duality commutes with transport between equal colours. -/
theorem map_cast (Φ : SymmetricSelfDuality P) {a b : ℕ × Shading} (h : a = b) (x : P.Space a) :
    Φ b (P.cast h x) = P.cast (congrArg Shading.flipColor h) (Φ a x) :=
  SelfDuality.map_cast' Φ.toIso h x

/-- The intertwining property of a symmetric self-duality, stated in `P` alone:
`Φ ∘ Z(S) = Z(S^op) ∘ (⨂ Φ)`. -/
theorem map_Z_op (Φ : SymmetricSelfDuality P) {I : Type} [Finite I]
    (S : T.shaded.Op I) (x : ∀ i : I, P.Space (T.shaded.inColor S i)) :
    Φ (T.shaded.outColor S) (P.Z S x) =
      P.cast (T.outColor_op S)
        (P.Z (T.op S) fun i => P.cast (T.inColor_op S i).symm (Φ (T.shaded.inColor S i) (x i))) :=
  Φ.map_Z S x

/-- The component `Φ_+ : P_{n,+} → P_{n,-}` of a symmetric self-duality. -/
@[expose] def phiPlus (Φ : SymmetricSelfDuality P) (n : ℕ) :
    P.Space (n, Shading.unshaded) ≃ₗ[R] P.Space (n, Shading.shaded) :=
  Φ (n, Shading.unshaded)

/-- The component `Φ_- : P_{n,-} → P_{n,+}` of a symmetric self-duality. -/
@[expose] def phiMinus (Φ : SymmetricSelfDuality P) (n : ℕ) :
    P.Space (n, Shading.shaded) ≃ₗ[R] P.Space (n, Shading.unshaded) :=
  Φ (n, Shading.shaded)

/-- `Φ_- ∘ Φ_+ = id`. -/
@[simp]
lemma phiMinus_phiPlus (Φ : SymmetricSelfDuality P) (n : ℕ)
    (x : P.Space (n, Shading.unshaded)) :
    Φ.phiMinus n (Φ.phiPlus n x) = x :=
  Φ.involutive n Shading.unshaded x

/-- `Φ_+ ∘ Φ_- = id`. -/
@[simp]
lemma phiPlus_phiMinus (Φ : SymmetricSelfDuality P) (n : ℕ)
    (x : P.Space (n, Shading.shaded)) :
    Φ.phiPlus n (Φ.phiMinus n x) = x :=
  Φ.involutive n Shading.shaded x

end SymmetricSelfDuality

/-! ### Definition 1.4: re-shading an unshaded planar algebra -/

namespace UnshadedPlanarAlgebra

variable {R : Type u} [CommRing R] {T : PlanarTangleSystem.{v}}

/-- **Definition 1.4.** The shaded planar algebra obtained from an unshaded planar algebra `P` by
re-shading: `P.reShade.Space (n, ±) = P.Space (2 * n)`, and a shaded tangle `S` acts as the
unshaded tangle `S^un` obtained by forgetting its shading.

The paper assumes `P_{2n+1} = (0)`; the construction does not need this, and the hypothesis
appears as `IsEvenSupported` where it is used. -/
@[expose, reducible] def reShade (P : UnshadedPlanarAlgebra.{u, v, w} R T) :
    ShadedPlanarAlgebra.{u, v, w} R T :=
  P.pullback T.forgetHom

/-- The partition function of the re-shaded planar algebra: `S` acts as `S^un`. -/
lemma reShade_Z_apply (P : UnshadedPlanarAlgebra.{u, v, w} R T) {I : Type} [Finite I]
    (S : T.shaded.Op I) (x : ∀ i : I, P.reShade.Space (T.shaded.inColor S i)) :
    P.reShade.Z S x =
      P.cast (T.outColor_forget S)
        (P.Z (T.forget S) fun i => P.cast (T.inColor_forget S i).symm (x i)) :=
  rfl

/-- Transport in the re-shaded planar algebra is transport in `P`. -/
lemma reShade_cast (P : UnshadedPlanarAlgebra.{u, v, w} R T) {c₁ c₂ : ℕ × Shading} (h : c₁ = c₂)
    (x : P.reShade.Space c₁) :
    P.reShade.cast h x = P.cast (congrArg (fun c : ℕ × Shading => 2 * c.fst) h) x :=
  castIndex_comp_fun (fun c : ℕ × Shading => 2 * c.fst) P.Space h x

/-- **Definition 1.4.** Switching the shading on `P.reShade` is a symmetric self-duality, since
the action of a shaded tangle on `P.reShade` only depends on the underlying unshaded tangle. -/
@[expose] def reShadeSymmetricSelfDuality (P : UnshadedPlanarAlgebra.{u, v, w} R T) :
    SymmetricSelfDuality P.reShade where
  toLinearEquiv c := LinearEquiv.refl R (P.Space (2 * c.fst))
  map_Z S x := by
    -- `x`, regarded as a family of boxes of the dual planar algebra
    let y : ∀ i, P.reShade.dual.Space (T.shaded.inColor S i) := x
    -- the map is the identity in every colour, and the dual acts through `S^op`
    change P.reShade.Z S x = P.reShade.cast (T.outColor_op S)
      (P.reShade.Z (T.op S) fun i => P.reShade.cast (T.inColor_op S i).symm (y i))
    rw [reShade_Z_apply, reShade_Z_apply, reShade_cast, castIndex_trans_apply,
      P.cast_Z_congr (T.forget_op S)]
    refine P.cast_Z_ext (fun i => ?_) _ _
    rw [reShade_cast, castIndex_trans_apply, castIndex_trans_apply]
    rfl
  involutive n s x := by cases s <;> rfl

end UnshadedPlanarAlgebra

/-! ### Shaded planar `∗`-algebras -/

/-- A shaded planar `∗`-algebra over a commutative `∗`-ring `R`: a shaded planar algebra with a
conjugate linear involution `starOp` on each box space. -/
structure ShadedPlanarStarAlgebra (R : Type u) [CommRing R] [StarRing R]
    (T : PlanarTangleSystem.{v}) extends
    toShadedPlanarAlgebra : ShadedPlanarAlgebra.{u, v, w} R T where
  /-- The involution `x ↦ x^*` on each box space `P_{n,±}`. -/
  starOp : ∀ c : ℕ × Shading, Space c → Space c
  /-- `(x^*)^* = x`. -/
  starOp_involutive : ∀ c x, starOp c (starOp c x) = x
  /-- `(x + y)^* = x^* + y^*`. -/
  starOp_add : ∀ c x y, starOp c (x + y) = starOp c x + starOp c y
  /-- `(r • x)^* = star r • x^*`. -/
  starOp_smul : ∀ c (r : R) x, starOp c (r • x) = star r • starOp c x

namespace ShadedPlanarStarAlgebra

variable {R : Type u} [CommRing R] [StarRing R] {T : PlanarTangleSystem.{v}}

/-- The involution commutes with transport between equal colours. -/
lemma starOp_castIndex (P : ShadedPlanarStarAlgebra.{u, v, w} R T) {c₁ c₂ : ℕ × Shading}
    (h : c₁ = c₂) (x : P.Space c₁) :
    P.starOp c₂ (P.cast h x) = P.cast h (P.starOp c₁ x) := by
  subst h
  rfl

/-- The dual of a shaded planar `∗`-algebra: reverse the shading, keeping the involutions. -/
@[expose, reducible] def dual (P : ShadedPlanarStarAlgebra.{u, v, w} R T) :
    ShadedPlanarStarAlgebra.{u, v, w} R T where
  toShadedPlanarAlgebra := ShadedPlanarAlgebra.dual P.toShadedPlanarAlgebra
  starOp c := P.starOp (Shading.flipColor c)
  starOp_involutive c := P.starOp_involutive (Shading.flipColor c)
  starOp_add c := P.starOp_add (Shading.flipColor c)
  starOp_smul c := P.starOp_smul (Shading.flipColor c)

/-- A `∗`-isomorphism of shaded planar `∗`-algebras: an isomorphism of shaded planar algebras
commuting with the involutions. -/
structure Iso (P Q : ShadedPlanarStarAlgebra.{u, v, w} R T)
    extends ShadedPlanarAlgebra.Iso P.toShadedPlanarAlgebra Q.toShadedPlanarAlgebra where
  /-- `Φ(x^*) = Φ(x)^*`. -/
  map_star : ∀ c (x : P.Space c), toLinearEquiv c (P.starOp c x) = Q.starOp c (toLinearEquiv c x)

namespace Iso

variable {P Q : ShadedPlanarStarAlgebra.{u, v, w} R T}

instance : CoeFun (Iso P Q) fun _ => ∀ c : ℕ × Shading, P.Space c ≃ₗ[R] Q.Space c :=
  ⟨fun α => α.toLinearEquiv⟩

/-- Two `∗`-isomorphisms are equal if they agree on every box space. -/
@[ext]
theorem ext {α β : Iso P Q} (h : ∀ c x, α c x = β c x) : α = β := by
  obtain ⟨⟨a, _⟩, _⟩ := α
  obtain ⟨⟨b, _⟩, _⟩ := β
  obtain rfl : a = b := funext fun c => LinearEquiv.ext (h c)
  rfl

/-- The identity `∗`-automorphism. -/
@[expose] def refl (P : ShadedPlanarStarAlgebra.{u, v, w} R T) : Iso P P where
  toLinearEquiv c := LinearEquiv.refl R (P.Space c)
  map_Z _ _ := rfl
  map_star _ _ := rfl

end Iso

end ShadedPlanarStarAlgebra

/-- A `∗`-self-duality of a shaded planar `∗`-algebra `P`: a `∗`-isomorphism `Ψ : P ≅ P.dual`
(written `Φ : P^A_• → \overline{P^A}_•` in Section 3). -/
abbrev StarSelfDuality {R : Type u} [CommRing R] [StarRing R] {T : PlanarTangleSystem.{v}}
    (P : ShadedPlanarStarAlgebra.{u, v, w} R T) :=
  ShadedPlanarStarAlgebra.Iso P P.dual

namespace StarSelfDuality

variable {R : Type u} [CommRing R] [StarRing R] {T : PlanarTangleSystem.{v}}
  {P : ShadedPlanarStarAlgebra.{u, v, w} R T}

/-- The component of `Ψ²` on the box space of colour `c`. -/
def squareEquiv (Ψ : StarSelfDuality P) (c : ℕ × Shading) : P.Space c ≃ₗ[R] P.Space c :=
  (Ψ c).trans ((Ψ (Shading.flipColor c)).trans (P.cast (Shading.flipColor_flipColor c)))

lemma squareEquiv_apply (Ψ : StarSelfDuality P) (c : ℕ × Shading) (x : P.Space c) :
    Ψ.squareEquiv c x =
      P.cast (Shading.flipColor_flipColor c) (Ψ (Shading.flipColor c) (Ψ c x)) := by
  rfl

/-- `Ψ` commutes with transport between equal colours. -/
private lemma map_cast (Ψ : StarSelfDuality P) {a b : ℕ × Shading} (h : a = b) (x : P.Space a) :
    Ψ b (P.cast h x) = P.cast (congrArg Shading.flipColor h) (Ψ a x) :=
  SelfDuality.map_cast' Ψ.toIso h x

/-- The intertwining property of `Ψ`, stated in `P` alone: `Ψ ∘ Z(S) = Z(S^op) ∘ (⨂ Ψ)`. -/
private lemma map_Z_op (Ψ : StarSelfDuality P) {I : Type} [Finite I] (S : T.shaded.Op I)
    (x : ∀ i, P.Space (T.shaded.inColor S i)) :
    Ψ (T.shaded.outColor S) (P.Z S x) =
      P.cast (T.outColor_op S)
        (P.Z (T.op S) fun i => P.cast (T.inColor_op S i).symm (Ψ (T.shaded.inColor S i) (x i))) :=
  Ψ.map_Z S x

/-- `Ψ` commutes with the involutions. -/
private lemma map_starOp (Ψ : StarSelfDuality P) (c : ℕ × Shading) (x : P.Space c) :
    Ψ c (P.starOp c x) = P.starOp (Shading.flipColor c) (Ψ c x) :=
  Ψ.map_star c x

/-- The square `Ψ² : P ≅ P` of a `∗`-self-duality `Ψ : P ≅ P.dual`, a `∗`-automorphism of `P`. -/
def square (Ψ : StarSelfDuality P) : ShadedPlanarStarAlgebra.Iso P P where
  toLinearEquiv := Ψ.squareEquiv
  map_Z S x := by
    rw [squareEquiv_apply, Ψ.map_Z_op, Ψ.map_cast, Ψ.map_Z_op, castIndex_trans_apply,
      castIndex_trans_apply, P.cast_Z_congr (T.op_op S)]
    refine (P.cast_Z_ext (fun i => ?_) _ rfl).trans (castIndex_rfl_apply _ _ _)
    simp only [squareEquiv_apply, Ψ.map_cast, castIndex_trans_apply]
  map_star c x := by
    rw [squareEquiv_apply, squareEquiv_apply, Ψ.map_starOp, Ψ.map_starOp, P.starOp_castIndex]

@[simp]
lemma square_toLinearEquiv (Ψ : StarSelfDuality P) (c : ℕ × Shading) (x : P.Space c) :
    Ψ.square c x = P.cast (Shading.flipColor_flipColor c) (Ψ (Shading.flipColor c) (Ψ c x)) := by
  rfl

/-- `Ψ² = id` as a `∗`-automorphism of `P` if and only if the underlying self-duality satisfies
`Φ² = id` in the sense of Definition 1.3. -/
theorem square_eq_refl_iff (Ψ : StarSelfDuality P) :
    Ψ.square = ShadedPlanarStarAlgebra.Iso.refl P ↔ SelfDuality.IsInvolutive Ψ.toIso := by
  refine ⟨fun h n s x => ?_, fun h => ShadedPlanarStarAlgebra.Iso.ext ?_⟩
  · have hns := congrArg (fun α : ShadedPlanarStarAlgebra.Iso P P => α (n, s) x) h
    cases s <;> exact hns
  · rintro ⟨n, s⟩ x
    cases s <;> exact h n _ x

end StarSelfDuality

end

end Papers.arxiv_1709_05023
