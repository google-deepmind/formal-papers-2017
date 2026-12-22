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

public import PaperLib.CategoryTheory.Operad.PartialComposition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity

/-!
# Planar tangles as coloured operads

Section 1 of Liu, Morrison and Penneys, *Lifting shadings on symmetrically self-dual subfactor
planar algebras* (`arXiv:1709.05023v1`), works with two operads of planar tangles, unshaded and
shaded, and three operations relating them (Notation 1.1, Remark 1.2, Notation 1.5 and
Definition 1.6):

* reversing the shading of a shaded tangle, `S ↦ S^op`;
* forgetting the shading of a shaded tangle, `S ↦ S^un`;
* checkerboard shading an unshaded tangle `U` all of whose disks have an even number of boundary
  points, `U ↦ sh(U)`, so that the distinguished interval of the output disk is unshaded.

This module packages exactly that data as an abstract interface, `PlanarTangleSystem`, and derives
the composition rule for `sh` stated in Definition 1.6. Tangles are not built topologically here;
`ConcreteWitness.lean` and `TwoBoxModel.lean` construct models of the interface.

## Main definitions

* `Shading`: the two shadings `+` (`Shading.unshaded`) and `-` (`Shading.shaded`) of a region.
* `ColoredOperad C`: a symmetric operad with colours in `C`, presented by partial compositions
  `θ ∘_i φ` indexed by `CategoryTheory.Operad.GraftIndex` from
  `PaperLib.CategoryTheory.Operad.PartialComposition`. (It is the many-coloured counterpart of the
  operads of that module, in the spirit of `CategoryTheory.SymmetricMulticategory` from
  `PaperLib.CategoryTheory.Operad.Multicategory`.)
* `ColoredOperad.Hom O O' f`: a morphism of coloured operads over a map of colours `f`.
* `IsEvenTangle U`: every disk of the unshaded tangle `U` has an even number of boundary points.
* `PlanarTangleSystem`: unshaded tangles (coloured by the number `k` of boundary points of a disk)
  and shaded tangles (coloured by `(n, ±)`, for a disk with `2 * n` boundary points whose
  distinguished interval lies in a `±` region), together with `op`, `forget` and `sh`.
* `PlanarTangleSystem.inSign`, `PlanarTangleSystem.outSign`: the signs `±_i(S)` of Notation 1.5.

## Main results

* `PlanarTangleSystem.sh_forget_of_unshaded`, `PlanarTangleSystem.sh_forget_of_shaded`:
  `sh(S^un)` is `S` or `S^op` according to the sign `±_0(S)` of the output disk.
* `PlanarTangleSystem.sh_partialComp_unshaded`, `PlanarTangleSystem.sh_partialComp_shaded`:
  Definition 1.6, `sh(U ∘_i V) = sh(U) ∘_i sh(V)` if `±_i(sh U) = +` and
  `sh(U ∘_i V) = sh(U) ∘_i sh(V)^op` if `±_i(sh U) = -`.
* `PlanarTangleSystem.sh_unit`, `PlanarTangleSystem.sh_reindex`: `sh` preserves identity tangles
  and relabelling of input disks.
-/

namespace Papers.arxiv_1709_05023

public section

open CategoryTheory.Operad

/-- The two checkerboard shadings of a region in a shaded planar tangle:
`unshaded` (`+`) and `shaded` (`-`). -/
inductive Shading : Type
  | unshaded
  | shaded
  deriving DecidableEq, Repr

namespace Shading

/-- Reverse the shading: `+` becomes `-` and `-` becomes `+`. -/
@[expose] def flip : Shading → Shading
  | unshaded => shaded
  | shaded => unshaded

@[simp]
lemma flip_unshaded : flip unshaded = shaded := rfl

@[simp]
lemma flip_shaded : flip shaded = unshaded := rfl

@[simp]
lemma flip_flip (s : Shading) : s.flip.flip = s := by
  cases s <;> rfl

lemma flip_injective : Function.Injective flip := by
  intro a b h
  cases a <;> cases b <;> simp_all

lemma flip_ne_self (s : Shading) : s.flip ≠ s := by
  cases s <;> simp

/-- Reverse the shading component of a shaded tangle color `(n, s) : ℕ × Shading`. -/
@[expose] def flipColor (c : ℕ × Shading) : ℕ × Shading :=
  (c.fst, c.snd.flip)

@[simp]
lemma flipColor_fst (c : ℕ × Shading) : (flipColor c).fst = c.fst := rfl

@[simp]
lemma flipColor_snd (c : ℕ × Shading) : (flipColor c).snd = c.snd.flip := rfl

@[simp]
lemma flipColor_mk (n : ℕ) (s : Shading) : flipColor (n, s) = (n, s.flip) := rfl

@[simp]
lemma flipColor_flipColor (c : ℕ × Shading) : flipColor (flipColor c) = c := by
  rcases c with ⟨n, s⟩
  simp [flipColor]

end Shading

universe u v

/-- A colored symmetric partial-composition operad with color type `C`, indexed by finite input
sets `I : Type` (`[Finite I]`). Operations carry explicit input and output colors `inColor` and
`outColor`, avoiding dependent index casts on operations. -/
structure ColoredOperad (C : Type u) : Type (max u (v + 1)) where
  /-- Operations with input disk index set `I`. -/
  Op : (I : Type) → [Finite I] → Type v
  /-- Color of each input disk `i : I`. -/
  inColor : {I : Type} → [Finite I] → Op I → I → C
  /-- Color of the output disk. -/
  outColor : {I : Type} → [Finite I] → Op I → C
  /-- Identity operation on a single input disk of color `c`. -/
  unit : C → Op PUnit
  /-- Input color of the identity operation `unit c` is `c`. -/
  inColor_unit : ∀ (c : C) (u : PUnit), inColor (unit c) u = c
  /-- Output color of the identity operation `unit c` is `c`. -/
  outColor_unit : ∀ (c : C), outColor (unit c) = c
  /-- Contravariant reindexing of input disks along a bijection `e : I' ≃ I`. -/
  reindex : {I I' : Type} → [Finite I] → [Finite I'] → (I' ≃ I) → Op I → Op I'
  /-- Input colors under reindexing. -/
  inColor_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (θ : Op I) (i' : I'),
    inColor (reindex e θ) i' = inColor θ (e i')
  /-- Output color is preserved under reindexing. -/
  outColor_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (θ : Op I),
    outColor (reindex e θ) = outColor θ
  /-- Partial composition `θ ∘_{i₀} φ` inserting `φ` into input disk `i₀` of `θ`. -/
  partialComp : {I J : Type} → [Finite I] → [Finite J] →
    (i₀ : I) → (θ : Op I) → (φ : Op J) → outColor φ = inColor θ i₀ → Op (GraftIndex I i₀ J)
  /-- Input color on an outer remaining slot `i ≠ i₀`. -/
  inColor_partialComp_inl : ∀ {I J : Type} [Finite I] [Finite J] (i₀ : I) (θ : Op I) (φ : Op J)
    (h : outColor φ = inColor θ i₀) (r : { i : I // i ≠ i₀ }),
    inColor (partialComp i₀ θ φ h) (Sum.inl r) = inColor θ r.val
  /-- Input color on a grafted inner slot `j : J`. -/
  inColor_partialComp_inr : ∀ {I J : Type} [Finite I] [Finite J] (i₀ : I) (θ : Op I) (φ : Op J)
    (h : outColor φ = inColor θ i₀) (j : J),
    inColor (partialComp i₀ θ φ h) (Sum.inr j) = inColor φ j
  /-- Output color of a partial composition is the output color of the outer operation. -/
  outColor_partialComp : ∀ {I J : Type} [Finite I] [Finite J] (i₀ : I) (θ : Op I) (φ : Op J)
    (h : outColor φ = inColor θ i₀),
    outColor (partialComp i₀ θ φ h) = outColor θ
  /-- Reindexing along `Equiv.refl` is the identity. -/
  reindex_refl : ∀ {I : Type} [Finite I] (θ : Op I), reindex (Equiv.refl I) θ = θ
  /-- Reindexing composes contravariantly. -/
  reindex_trans : ∀ {I₁ I₂ I₃ : Type} [Finite I₁] [Finite I₂] [Finite I₃]
    (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) (θ : Op I₃),
    reindex (e₁.trans e₂) θ = reindex e₁ (reindex e₂ θ)
  /-- Left unitality of partial composition. -/
  unit_partialComp : ∀ {J : Type} [Finite J] (φ : Op J),
    partialComp PUnit.unit (unit (outColor φ)) φ (by rw [inColor_unit]) =
      reindex (punitGraftEquiv J) φ
  /-- Right unitality of partial composition. -/
  partialComp_unit : ∀ {I : Type} [Finite I] (θ : Op I) (i₀ : I),
    partialComp i₀ θ (unit (inColor θ i₀)) (outColor_unit _) =
      reindex (graftPUnitEquiv I i₀) θ
  /-- Simultaneous outer and inner equivariance of partial composition. -/
  partialComp_reindex : ∀ {I I' J J' : Type} [Finite I] [Finite I'] [Finite J] [Finite J']
    (σ : I' ≃ I) (θ : Op I) {i₀' : I'} {i₀ : I} (hσ : σ i₀' = i₀)
    (τ : J' ≃ J) (φ : Op J) (h : outColor φ = inColor θ i₀),
    partialComp i₀' (reindex σ θ) (reindex τ φ)
        (by rw [outColor_reindex, inColor_reindex, hσ]; exact h) =
      reindex (graftReindex σ hσ τ) (partialComp i₀ θ φ h)
  /-- Sequential associativity of partial composition. -/
  partialComp_assoc : ∀ {I J K : Type} [Finite I] [Finite J] [Finite K]
    (θ : Op I) (i₀ : I) (φ : Op J) (j₀ : J) (ψ : Op K)
    (h₁ : outColor φ = inColor θ i₀) (h₂ : outColor ψ = inColor φ j₀),
    partialComp (Sum.inr j₀) (partialComp i₀ θ φ h₁) ψ
        (by rw [inColor_partialComp_inr]; exact h₂) =
      reindex (graftAssocEquiv I i₀ J j₀ K)
        (partialComp i₀ θ (partialComp j₀ φ ψ h₂) (by rw [outColor_partialComp]; exact h₁))
  /-- Parallel commutativity of partial composition at distinct slots `i₁ ≠ i₂`. -/
  partialComp_comm : ∀ {I J₁ J₂ : Type} [Finite I] [Finite J₁] [Finite J₂]
    (θ : Op I) {i₁ i₂ : I} (hne : i₁ ≠ i₂) (φ₁ : Op J₁) (φ₂ : Op J₂)
    (h₁ : outColor φ₁ = inColor θ i₁) (h₂ : outColor φ₂ = inColor θ i₂),
    partialComp (Sum.inl ⟨i₂, hne.symm⟩) (partialComp i₁ θ φ₁ h₁) φ₂
        (by rw [inColor_partialComp_inl]; exact h₂) =
      reindex (graftCommEquiv hne J₁ J₂)
        (partialComp (Sum.inl ⟨i₁, hne⟩) (partialComp i₂ θ φ₂ h₂) φ₁
          (by rw [inColor_partialComp_inl]; exact h₁))

attribute [simp] ColoredOperad.inColor_unit ColoredOperad.outColor_unit
  ColoredOperad.inColor_reindex ColoredOperad.outColor_reindex
  ColoredOperad.inColor_partialComp_inl ColoredOperad.inColor_partialComp_inr
  ColoredOperad.outColor_partialComp ColoredOperad.reindex_refl

/-- Predicate that an unshaded tangle has an even number of boundary points on its output disk
and on every input disk (Definition 1.6). -/
@[expose] def IsEvenTangle {O : ColoredOperad.{0, v} ℕ} {I : Type} [Finite I] (U : O.Op I) :
    Prop :=
  Even (O.outColor U) ∧ ∀ i : I, Even (O.inColor U i)

namespace IsEvenTangle

variable {O : ColoredOperad.{0, v} ℕ} {I J : Type} [Finite I] [Finite J]

/-- A unary tangle whose input and output disks have an even number of boundary points is
even. -/
theorem of_unary {F : O.Op PUnit} {k l : ℕ} (hin : O.inColor F PUnit.unit = 2 * k)
    (hout : O.outColor F = 2 * l) : IsEvenTangle F :=
  ⟨by rw [hout]; exact even_two_mul l, fun _ => by rw [hin]; exact even_two_mul k⟩

/-- The identity tangle on `n` strands is even exactly when `n` is. -/
theorem unit_iff {n : ℕ} : IsEvenTangle (O.unit n) ↔ Even n := by
  simp [IsEvenTangle]

/-- Relabelling the input disks does not affect evenness. -/
theorem reindex_iff {I' : Type} [Finite I'] (e : I' ≃ I) (U : O.Op I) :
    IsEvenTangle (O.reindex e U) ↔ IsEvenTangle U := by
  simp [IsEvenTangle, e.forall_congr_left]

/-- A composite of even tangles is even. -/
theorem partialComp {U : O.Op I} {V : O.Op J} (hU : IsEvenTangle U) (hV : IsEvenTangle V)
    (i₀ : I) (h : O.outColor V = O.inColor U i₀) : IsEvenTangle (O.partialComp i₀ U V h) :=
  ⟨by simpa using hU.left, by rintro (r | j) <;> simp [hU.right, hV.right]⟩

/-- The output disk of an even tangle `U` has `2 * (n / 2)` boundary points, where `n` is the
output colour of `U`. -/
theorem outColor_eq {U : O.Op I} (hU : IsEvenTangle U) :
    O.outColor U = 2 * (O.outColor U / 2) :=
  (Nat.two_mul_div_two_of_even hU.left).symm

end IsEvenTangle

/-- A coupled system of unshaded and shaded planar tangle operads as in Notation 1.1, Remark 1.2,
Notation 1.5, and Definition 1.6 of Liu-Morrison-Penneys (`arXiv:1709.05023v1`).

- `unshaded` is the `ℕ`-colored operad of unshaded planar tangles (color `k` = `k` boundary
  points), where every tangle has an even total number of boundary points across all disks
  (since strands pair up boundary points).
- `shaded` is the `(ℕ × Shading)`-colored operad of shaded planar tangles (color `(k, ±)` = `2k`
  boundary points with distinguished interval shading `±`).
- `op` reverses the checkerboard shading of a shaded tangle (`S ↦ S^op`).
- `forget` forgets the checkerboard shading of a shaded tangle (`S ↦ S^un`).
- `sh` assigns to every even unshaded tangle `U` its unique checkerboard shading whose output
  distinguished interval is unshaded (`+`). -/
structure PlanarTangleSystem : Type (v + 1) where
  /-- The `ℕ`-colored operad of unshaded planar tangles. -/
  unshaded : ColoredOperad.{0, v} ℕ
  /-- Topological parity law: the sum of boundary-point counts over all disks of any unshaded
  planar tangle is even. -/
  even_sum : ∀ {I : Type} [Fintype I] (U : unshaded.Op I),
    Even (unshaded.outColor U + ∑ i : I, unshaded.inColor U i)
  /-- The `(ℕ × Shading)`-colored operad of shaded planar tangles. -/
  shaded : ColoredOperad.{0, v} (ℕ × Shading)
  /-- Shading reversal `S ↦ S^op` on shaded planar tangles (Notation 1.1). -/
  op : {I : Type} → [Finite I] → shaded.Op I → shaded.Op I
  /-- Input colors under shading reversal flip only the shading component. -/
  inColor_op : ∀ {I : Type} [Finite I] (S : shaded.Op I) (i : I),
    shaded.inColor (op S) i = Shading.flipColor (shaded.inColor S i)
  /-- Output color under shading reversal flips only the shading component. -/
  outColor_op : ∀ {I : Type} [Finite I] (S : shaded.Op I),
    shaded.outColor (op S) = Shading.flipColor (shaded.outColor S)
  /-- Shading reversal is an involution. -/
  op_op : ∀ {I : Type} [Finite I] (S : shaded.Op I), op (op S) = S
  /-- Shading reversal on identity tangles. -/
  op_unit : ∀ (c : ℕ × Shading), op (shaded.unit c) = shaded.unit (Shading.flipColor c)
  /-- Shading reversal commutes with input reindexing. -/
  op_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (S : shaded.Op I),
    op (shaded.reindex e S) = shaded.reindex e (op S)
  /-- Shading reversal commutes with partial composition. -/
  op_partialComp : ∀ {I J : Type} [Finite I] [Finite J] (i₀ : I)
    (S : shaded.Op I) (T : shaded.Op J) (h : shaded.outColor T = shaded.inColor S i₀),
    op (shaded.partialComp i₀ S T h) =
      shaded.partialComp i₀ (op S) (op T) (by rw [outColor_op, inColor_op, h])
  /-- Forgetting the shading of a shaded tangle gives an unshaded tangle `S^un` (Notation 1.1). -/
  forget : {I : Type} → [Finite I] → shaded.Op I → unshaded.Op I
  /-- A shaded input disk of color `(n, ±)` has `2 * n` boundary points (Remark 1.2). -/
  inColor_forget : ∀ {I : Type} [Finite I] (S : shaded.Op I) (i : I),
    unshaded.inColor (forget S) i = 2 * (shaded.inColor S i).fst
  /-- A shaded output disk of color `(n, ±)` has `2 * n` boundary points (Remark 1.2). -/
  outColor_forget : ∀ {I : Type} [Finite I] (S : shaded.Op I),
    unshaded.outColor (forget S) = 2 * (shaded.outColor S).fst
  /-- Reversing the shading does not change the underlying unshaded tangle. -/
  forget_op : ∀ {I : Type} [Finite I] (S : shaded.Op I), forget (op S) = forget S
  /-- Forgetting shading sends shaded identity tangles to unshaded identity tangles. -/
  forget_unit : ∀ (c : ℕ × Shading), forget (shaded.unit c) = unshaded.unit (2 * c.fst)
  /-- Forgetting shading commutes with input reindexing. -/
  forget_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (S : shaded.Op I),
    forget (shaded.reindex e S) = unshaded.reindex e (forget S)
  /-- Forgetting shading commutes with partial composition. -/
  forget_partialComp : ∀ {I J : Type} [Finite I] [Finite J] (i₀ : I)
    (S : shaded.Op I) (T : shaded.Op J) (h : shaded.outColor T = shaded.inColor S i₀),
    forget (shaded.partialComp i₀ S T h) =
      unshaded.partialComp i₀ (forget S) (forget T) (by rw [outColor_forget, inColor_forget, h])
  /-- Checkerboard shading `sh(U)` of an even unshaded tangle `U` with unshaded (`+`) output
  distinguished interval (Definition 1.6). -/
  sh : {I : Type} → [Finite I] → (U : unshaded.Op I) → IsEvenTangle U → shaded.Op I
  /-- Forgetting the checkerboard shading recovers the original unshaded tangle `U`. -/
  forget_sh : ∀ {I : Type} [Finite I] (U : unshaded.Op I) (hU : IsEvenTangle U),
    forget (sh U hU) = U
  /-- The output distinguished interval of `sh(U)` is unshaded (`+`). -/
  outSign_sh : ∀ {I : Type} [Finite I] (U : unshaded.Op I) (hU : IsEvenTangle U),
    (shaded.outColor (sh U hU)).snd = Shading.unshaded
  /-- Uniqueness of checkerboard shading: two shaded tangles with the same underlying unshaded
  tangle and the same output distinguished-interval shading are equal. -/
  shaded_ext_of_forget : ∀ {I : Type} [Finite I] {S₁ S₂ : shaded.Op I},
    forget S₁ = forget S₂ → (shaded.outColor S₁).snd = (shaded.outColor S₂).snd → S₁ = S₂

attribute [simp] PlanarTangleSystem.inColor_op PlanarTangleSystem.outColor_op
  PlanarTangleSystem.op_op PlanarTangleSystem.op_unit PlanarTangleSystem.op_reindex
  PlanarTangleSystem.inColor_forget PlanarTangleSystem.outColor_forget
  PlanarTangleSystem.forget_op PlanarTangleSystem.forget_unit PlanarTangleSystem.forget_reindex
  PlanarTangleSystem.forget_sh

namespace ColoredOperad

universe u' v'

variable {C : Type u} {C' : Type u'}

/-- Partial composition only depends on the operations being composed, not on the proof that
their colours match. -/
theorem partialComp_congr (O : ColoredOperad.{u, v} C) {I J : Type} [Finite I] [Finite J] (i₀ : I)
    {θ₁ θ₂ : O.Op I} {φ₁ φ₂ : O.Op J}
    (hθ : θ₁ = θ₂) (hφ : φ₁ = φ₂)
    (h₁ : O.outColor φ₁ = O.inColor θ₁ i₀) (h₂ : O.outColor φ₂ = O.inColor θ₂ i₀) :
    O.partialComp i₀ θ₁ φ₁ h₁ = O.partialComp i₀ θ₂ φ₂ h₂ := by
  subst hθ hφ
  rfl

/-- A morphism of coloured operads `O → O'` covering a map of colours `f : C → C'`: a map of
operations compatible with colours, identities, relabelling and partial composition. -/
structure Hom (O : ColoredOperad.{u, v} C) (O' : ColoredOperad.{u', v'} C') (f : C → C') where
  /-- The map on operations. -/
  map : {I : Type} → [Finite I] → O.Op I → O'.Op I
  /-- Input colours are transported by `f`. -/
  inColor_map : ∀ {I : Type} [Finite I] (θ : O.Op I) (i : I),
    O'.inColor (map θ) i = f (O.inColor θ i)
  /-- The output colour is transported by `f`. -/
  outColor_map : ∀ {I : Type} [Finite I] (θ : O.Op I), O'.outColor (map θ) = f (O.outColor θ)
  /-- Identities are preserved. -/
  map_unit : ∀ c : C, map (O.unit c) = O'.unit (f c)
  /-- Relabelling of inputs is preserved. -/
  map_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (θ : O.Op I),
    map (O.reindex e θ) = O'.reindex e (map θ)
  /-- Partial composition is preserved. -/
  map_partialComp : ∀ {I J : Type} [Finite I] [Finite J] (i₀ : I) (θ : O.Op I) (φ : O.Op J)
    (h : O.outColor φ = O.inColor θ i₀),
    map (O.partialComp i₀ θ φ h) =
      O'.partialComp i₀ (map θ) (map φ) (by rw [outColor_map, inColor_map, h])

end ColoredOperad

namespace PlanarTangleSystem

variable (T : PlanarTangleSystem.{v}) {I J : Type} [Finite I] [Finite J]

/-! ### Notation 1.5: the signs `±_i(S)` -/

/-- Half the number of boundary points of the input disk `D_i(S)` of a shaded tangle `S`. -/
abbrev inHalfCount (S : T.shaded.Op I) (i : I) : ℕ :=
  (T.shaded.inColor S i).fst

/-- **Notation 1.5.** The sign `±_i(S)`: the shading of the region meeting the distinguished
interval of the input disk `D_i(S)` of a shaded tangle `S`. -/
abbrev inSign (S : T.shaded.Op I) (i : I) : Shading :=
  (T.shaded.inColor S i).snd

/-- Half the number of boundary points of the output disk `D_0(S)` of a shaded tangle `S`. -/
abbrev outHalfCount (S : T.shaded.Op I) : ℕ :=
  (T.shaded.outColor S).fst

/-- **Notation 1.5.** The sign `±_0(S)`: the shading of the region meeting the distinguished
interval of the output disk `D_0(S)` of a shaded tangle `S`. -/
abbrev outSign (S : T.shaded.Op I) : Shading :=
  (T.shaded.outColor S).snd

/-! ### Shading reversal and forgetting the shading as operad morphisms -/

/-- Shading reversal `S ↦ S^op` is an endomorphism of the shaded tangle operad covering
`Shading.flipColor`. -/
@[expose] def opHom : T.shaded.Hom T.shaded Shading.flipColor where
  map := T.op
  inColor_map := T.inColor_op
  outColor_map := T.outColor_op
  map_unit := T.op_unit
  map_reindex := T.op_reindex
  map_partialComp := T.op_partialComp

/-- Forgetting the shading `S ↦ S^un` is a morphism from the shaded to the unshaded tangle operad,
sending the colour `(n, ±)` to `2 * n`. -/
@[expose] def forgetHom : T.shaded.Hom T.unshaded fun c => 2 * c.fst where
  map := T.forget
  inColor_map := T.inColor_forget
  outColor_map := T.outColor_forget
  map_unit := T.forget_unit
  map_reindex := T.forget_reindex
  map_partialComp := T.forget_partialComp

/-! ### Parity -/

/-- Forgetting the shading of a shaded tangle gives a tangle with an even number of boundary
points on every disk (Definition 1.4). -/
theorem forget_isEven (S : T.shaded.Op I) : IsEvenTangle (T.forget S) :=
  ⟨by simp, fun i => by simp⟩

/-- If every disk of `U ∘_i V` has an even number of boundary points, then so does every disk of
`V`. The output disk of `V` is not a disk of the composite; its parity comes from `even_sum`. -/
theorem isEven_right_of_partialComp (i₀ : I) (U : T.unshaded.Op I) (V : T.unshaded.Op J)
    (h : T.unshaded.outColor V = T.unshaded.inColor U i₀)
    (hUV : IsEvenTangle (T.unshaded.partialComp i₀ U V h)) :
    IsEvenTangle V := by
  have hin : ∀ j : J, Even (T.unshaded.inColor V j) := fun j => by
    simpa using hUV.right (Sum.inr j)
  have := Fintype.ofFinite J
  have hsum : Even (∑ j : J, T.unshaded.inColor V j) :=
    Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero fun j _ => hin j
  exact ⟨(Nat.even_add.mp (T.even_sum V)).mpr hsum, hin⟩

/-- If every disk of `U ∘_i V` has an even number of boundary points, then so does every disk of
`U`. -/
theorem isEven_left_of_partialComp (i₀ : I) (U : T.unshaded.Op I) (V : T.unshaded.Op J)
    (h : T.unshaded.outColor V = T.unshaded.inColor U i₀)
    (hUV : IsEvenTangle (T.unshaded.partialComp i₀ U V h)) :
    IsEvenTangle U := by
  refine ⟨by simpa using hUV.left, fun i => ?_⟩
  by_cases hi : i = i₀
  · rw [hi, ← h]
    exact (T.isEven_right_of_partialComp i₀ U V h hUV).left
  · simpa using hUV.right (Sum.inl ⟨i, hi⟩)

/-! ### Definition 1.6: the checkerboard shading `sh(U)` -/

/-- The input disk `D_i(sh U)` has half as many boundary points as `D_i(U)`. -/
@[simp]
theorem inHalfCount_sh (U : T.unshaded.Op I) (hU : IsEvenTangle U) (i : I) :
    (T.shaded.inColor (T.sh U hU) i).fst = T.unshaded.inColor U i / 2 := by
  have h := T.inColor_forget (T.sh U hU) i
  rw [T.forget_sh] at h
  omega

/-- The input disk `D_i(U)` has twice as many boundary points as the half-count of
`D_i(sh U)`. -/
theorem inColor_eq_two_mul_sh (U : T.unshaded.Op I) (hU : IsEvenTangle U) (i : I) :
    T.unshaded.inColor U i = 2 * (T.shaded.inColor (T.sh U hU) i).fst := by
  have h := T.inColor_forget (T.sh U hU) i
  rwa [T.forget_sh] at h

/-- The output disk `D_0(sh U)` has half as many boundary points as `D_0(U)`. -/
theorem outHalfCount_sh (U : T.unshaded.Op I) (hU : IsEvenTangle U) :
    (T.shaded.outColor (T.sh U hU)).fst = T.unshaded.outColor U / 2 := by
  have h := T.outColor_forget (T.sh U hU)
  rw [T.forget_sh] at h
  omega

/-- The output colour of `sh(U)`: half the boundary points of `D_0(U)`, with sign `+`. -/
@[simp]
theorem outColor_sh (U : T.unshaded.Op I) (hU : IsEvenTangle U) :
    T.shaded.outColor (T.sh U hU) = (T.unshaded.outColor U / 2, Shading.unshaded) :=
  Prod.ext (T.outHalfCount_sh U hU) (T.outSign_sh U hU)

/-- If `±_0(S) = +`, then `sh(S^un) = S`. -/
theorem sh_forget_of_unshaded (S : T.shaded.Op I) (hS : T.outSign S = Shading.unshaded) :
    T.sh (T.forget S) (T.forget_isEven S) = S :=
  T.shaded_ext_of_forget (by simp) (by simpa [outSign] using hS.symm)

/-- If `±_0(S) = -`, then `sh(S^un) = S^op`. -/
theorem sh_forget_of_shaded (S : T.shaded.Op I) (hS : T.outSign S = Shading.shaded) :
    T.sh (T.forget S) (T.forget_isEven S) = T.op S :=
  T.shaded_ext_of_forget (by simp) (by simp [show (T.shaded.outColor S).snd = _ from hS])

/-- The checkerboard shading of the identity tangle on `2 * n` strands is the shaded identity
tangle of colour `(n, +)`. -/
theorem sh_unit (n : ℕ) (h : IsEvenTangle (T.unshaded.unit (2 * n))) :
    T.sh (T.unshaded.unit (2 * n)) h = T.shaded.unit (n, Shading.unshaded) :=
  T.shaded_ext_of_forget (by simp) (by simp)

/-- Checkerboard shading commutes with relabelling the input disks. -/
theorem sh_reindex {I' : Type} [Finite I'] (e : I' ≃ I)
    (U : T.unshaded.Op I) (hU : IsEvenTangle U)
    (hUe : IsEvenTangle (T.unshaded.reindex e U)) :
    T.sh (T.unshaded.reindex e U) hUe = T.shaded.reindex e (T.sh U hU) :=
  T.shaded_ext_of_forget (by simp) (by simp)

/-- **Definition 1.6, first case.** If `±_i(sh U) = +`, then
`sh(U ∘_i V) = sh(U) ∘_i sh(V)`. -/
theorem sh_partialComp_unshaded (i₀ : I) (U : T.unshaded.Op I) (V : T.unshaded.Op J)
    (h : T.unshaded.outColor V = T.unshaded.inColor U i₀)
    (hUV : IsEvenTangle (T.unshaded.partialComp i₀ U V h))
    (hU : IsEvenTangle U) (hV : IsEvenTangle V)
    (hSign : T.inSign (T.sh U hU) i₀ = Shading.unshaded) :
    T.sh (T.unshaded.partialComp i₀ U V h) hUV =
      T.shaded.partialComp i₀ (T.sh U hU) (T.sh V hV)
        (Prod.ext (by simp [h]) (by simpa [inSign] using hSign.symm)) := by
  refine T.shaded_ext_of_forget ?_ (by simp)
  rw [T.forget_sh, T.forget_partialComp]
  exact T.unshaded.partialComp_congr i₀ (T.forget_sh U hU).symm (T.forget_sh V hV).symm _ _

/-- **Definition 1.6, second case.** If `±_i(sh U) = -`, then
`sh(U ∘_i V) = sh(U) ∘_i sh(V)^op`. -/
theorem sh_partialComp_shaded (i₀ : I) (U : T.unshaded.Op I) (V : T.unshaded.Op J)
    (h : T.unshaded.outColor V = T.unshaded.inColor U i₀)
    (hUV : IsEvenTangle (T.unshaded.partialComp i₀ U V h))
    (hU : IsEvenTangle U) (hV : IsEvenTangle V)
    (hSign : T.inSign (T.sh U hU) i₀ = Shading.shaded) :
    T.sh (T.unshaded.partialComp i₀ U V h) hUV =
      T.shaded.partialComp i₀ (T.sh U hU) (T.op (T.sh V hV))
        (Prod.ext (by simp [h]) (by simpa [inSign] using hSign.symm)) := by
  refine T.shaded_ext_of_forget ?_ (by simp)
  rw [T.forget_sh, T.forget_partialComp]
  exact T.unshaded.partialComp_congr i₀ (T.forget_sh U hU).symm (by simp) _ _

end PlanarTangleSystem

end

end Papers.arxiv_1709_05023
