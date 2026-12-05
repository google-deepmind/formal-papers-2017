module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hans-Jürgen Bandelt and Maurice Pouzet,
"A syntactic approach to the MacNeille completion of $\Lambda^{\ast}$, the free monoid over an
ordered alphabet $\Lambda$", arXiv:1712.08516 (v1), https://arxiv.org/abs/1712.08516.
Original paper copyright (c) 2017 Hans-Jürgen Bandelt and Maurice Pouzet, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Order.Extension.ForestPoset
public import PaperLib.Order.Lattice.MacNeilleCompletion
public import PaperLib.Order.UpperLower.CompactPoset
public import PaperLib.Order.WellQuasiOrder.Higman
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# The Free Ordered Monoid $\Lambda^{\ast}$, Polarities, Poset Classes, and Syntactic Rules

Foundational carriers, Higman word order, MacNeille upper polarities, poset classes, syntactic
stability rules, syntactic closure operator, and concrete benchmark alphabets for Hans-Jürgen
Bandelt and Maurice Pouzet, *A syntactic approach to the MacNeille completion of $\Lambda^{\ast}$,
the free monoid over an ordered alphabet $\Lambda$* (`arXiv:1712.08516v1`).

## Main declarations

- `FreeOrderedMonoid`, `FreeOrderedMonoid.ofList`, `FreeOrderedMonoid.toList`,
  `FreeOrderedMonoid.ofFreeMonoid`, `FreeOrderedMonoid.of`, `FreeOrderedMonoid.length`,
  `FreeOrderedMonoid.rec`, `FreeOrderedMonoid.inductionOn`, `FreeOrderedMonoid.ofOrderEmbedding`,
  `FreeOrderedMonoid.liftOrderMonoid`, `FreeOrderedMonoid.liftOrderMonoidEquiv`,
  `FreeOrderedMonoid.IsPrefix`, `FreeOrderedMonoid.IsSuffix`: the free ordered monoid
  $\Lambda^{\ast}$, its Higman order, universal property, and prefix/suffix predicates.
- `FreeOrderedMonoid.macNeilleUpperClosure`, `FreeOrderedMonoid.IsMacNeilleClosedUpper`,
  `FreeOrderedMonoid.closedUnion`, `FreeOrderedMonoid.dedekindCutOrderIsoClosedUpper`,
  `FreeOrderedMonoid.normalCutOrderIsoClosedUpper`: MacNeille upper closure $X^{\nabla\Delta}$,
  closed upper sets, closed unions, and completion/polarity isomorphisms.
- `IsFGLowerSet`, `IsNonemptyFGLowerSet`, `IsFGUpperSet`,
  `AreIncompatible`, `AreCompatible`, `AreIncomparable`, `IsOrderedTree`,
  `IsConditionalMeetSemilattice`, `IsConditionalLattice`,
  `IsDisjointUnionOfChains`, `isDualForestPoset_iff_incompatible_of_incomparable`,
  `isDisjointUnionOfChains_iff_exists_sigma_linearOrder`: order-theoretic alphabet classes.
- `FreeOrderedMonoid.IsCancellationStable`, `FreeOrderedMonoid.IsReductionStable`,
  `FreeOrderedMonoid.IsPermutationStable`, `FreeOrderedMonoid.IsMeetStable`,
  `FreeOrderedMonoid.IsPermutoReductionStable`, `FreeOrderedMonoid.IsExtendedMeetStable`,
  `FreeOrderedMonoid.IsSyntacticallyStable`, `FreeOrderedMonoid.IsCompoundStable`,
  `FreeOrderedMonoid.syntacticClosure`, `FreeOrderedMonoid.leftQuotient`: syntactic rules,
  syntactic closure $[Y]$, and front-letter quotients $W_\delta$.
- `SignAlphabet`, `ThreeLetterVPoset`: concrete finite benchmark alphabets from Sections 1, 2, 4,
  and 5.

## Source correspondence

- `arXiv:1712.08516v1`, Section 2 (lines 369–410, 471–473): `FreeOrderedMonoid`,
  `FreeOrderedMonoid.le_iff_exists_orderEmbedding`, `FreeOrderedMonoid.liftOrderMonoidEquiv`,
  `FreeOrderedMonoid.IsPrefix`, `FreeOrderedMonoid.IsSuffix`,
  `FreeOrderedMonoid.macNeilleUpperClosure`, `FreeOrderedMonoid.IsMacNeilleClosedUpper`,
  `FreeOrderedMonoid.closedUnion`, `FreeOrderedMonoid.dedekindCutOrderIsoClosedUpper`.
- `arXiv:1712.08516v1`, Section 3 (lines 508–535, 630–635, 699–702): `IsFGLowerSet`,
  `IsNonemptyFGLowerSet`, `IsFGUpperSet`, `IsOrderedTree`,
  `isDualForestPoset_iff_incompatible_of_incomparable`, `AreCompatible`,
  `AreIncompatible`, `IsConditionalLattice`.
- `arXiv:1712.08516v1`, Section 4 (lines 726–804, 855–858, 885–901, 986):
  `FreeOrderedMonoid.IsCancellationStable`, `FreeOrderedMonoid.IsReductionStable`,
  `FreeOrderedMonoid.IsPermutationStable`, `FreeOrderedMonoid.IsMeetStable`,
  `FreeOrderedMonoid.IsPermutoReductionStable`, `FreeOrderedMonoid.IsExtendedMeetStable`,
  `IsConditionalMeetSemilattice`, `FreeOrderedMonoid.IsCompoundStable`,
  `FreeOrderedMonoid.IsSyntacticallyStable`, `FreeOrderedMonoid.syntacticClosure`,
  `FreeOrderedMonoid.leftQuotient`, `IsDisjointUnionOfChains`, `SignAlphabet`,
  `ThreeLetterVPoset`.

-/

@[expose] public section

namespace Papers.arxiv_1712_08516

open scoped Pointwise

/-! ### 1. The free ordered monoid $\Lambda^{\ast}$ and its word API -/

/-- The free ordered monoid $\Lambda^{\ast}$ of finite words over an alphabet `Λ`, carrying the
concatenation monoid structure of `FreeMonoid Λ` and, whenever `Λ` is preordered or partially
ordered, the Higman scattered dominated-subword order (`Order.DominatedSubword (· ≤ ·)`). -/
def FreeOrderedMonoid (Λ : Type*) : Type _ := FreeMonoid Λ

namespace FreeOrderedMonoid

section AlgebraicAPI
variable {Λ : Type*}

/-- Concatenation cancellative monoid structure on `FreeOrderedMonoid Λ`, with empty word `1`. -/
instance instCancelMonoid : CancelMonoid (FreeOrderedMonoid Λ) :=
  inferInstanceAs (CancelMonoid (FreeMonoid Λ))

/-- Default inhabitant of `FreeOrderedMonoid Λ`, given by the empty word `1`. -/
instance instInhabited : Inhabited (FreeOrderedMonoid Λ) := ⟨1⟩

/-- Over an empty alphabet `Λ`, `FreeOrderedMonoid Λ` consists solely of the empty word `1`. -/
instance instUnique [IsEmpty Λ] : Unique (FreeOrderedMonoid Λ) :=
  inferInstanceAs (Unique (FreeMonoid Λ))

/-- Bundled equivalence converting a list `List Λ` into a word in `FreeOrderedMonoid Λ`. -/
def ofList : List Λ ≃ FreeOrderedMonoid Λ where
  toFun := FreeMonoid.ofList
  invFun := FreeMonoid.toList
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bundled equivalence extracting the underlying letter list `List Λ` of a word. -/
def toList : FreeOrderedMonoid Λ ≃ List Λ := ofList.symm

/-- Canonical multiplicative equivalence between `FreeMonoid Λ` and `FreeOrderedMonoid Λ`. -/
def ofFreeMonoid : FreeMonoid Λ ≃* FreeOrderedMonoid Λ := MulEquiv.refl (FreeMonoid Λ)

@[simp, grind =] theorem ofList_symm : (@ofList Λ).symm = toList := rfl
@[simp, grind =] theorem toList_symm : (@toList Λ).symm = ofList := rfl
@[simp, grind =] theorem toList_ofList (l : List Λ) : toList (ofList l) = l := rfl
@[simp, grind =] theorem ofList_toList (u : FreeOrderedMonoid Λ) : ofList (toList u) = u := rfl

/-- Two words in `FreeOrderedMonoid Λ` are equal iff their underlying letter lists are equal. -/
@[ext] theorem ext {u v : FreeOrderedMonoid Λ} (h : u.toList = v.toList) : u = v :=
  toList.injective h

@[grind =] theorem toList_inj {u v : FreeOrderedMonoid Λ} : u.toList = v.toList ↔ u = v :=
  toList.apply_eq_iff_eq

/-- Decidable equality on `FreeOrderedMonoid Λ` induced from `DecidableEq Λ` via `toList`. -/
instance instDecidableEq [DecidableEq Λ] : DecidableEq (FreeOrderedMonoid Λ) :=
  toList.decidableEq

@[simp, grind =] theorem toList_ofFreeMonoid (x : FreeMonoid Λ) :
    (ofFreeMonoid x).toList = x.toList := rfl
@[simp, grind =] theorem toList_ofFreeMonoid_symm (u : FreeOrderedMonoid Λ) :
    (ofFreeMonoid.symm u).toList = u.toList := rfl
@[simp, grind =] theorem toList_one : (1 : FreeOrderedMonoid Λ).toList = [] := rfl
@[simp, grind =] theorem ofList_nil : ofList ([] : List Λ) = 1 := rfl
@[simp, grind =] theorem toList_mul (u v : FreeOrderedMonoid Λ) :
    (u * v).toList = u.toList ++ v.toList := rfl
@[simp, grind =] theorem ofList_append (xs ys : List Λ) :
    ofList (xs ++ ys) = ofList xs * ofList ys := rfl

/-- Embedding of a single letter `a : Λ` as a word of length `1` in `FreeOrderedMonoid Λ`. -/
def of (a : Λ) : FreeOrderedMonoid Λ := ofList [a]

theorem of_def (a : Λ) : of a = ofList [a] := rfl
@[simp, grind =] theorem toList_of (a : Λ) : (of a).toList = [a] := rfl
@[grind =] theorem ofList_singleton (a : Λ) : ofList [a] = of a := rfl
@[simp, grind =] theorem ofList_cons (a : Λ) (xs : List Λ) :
    ofList (a :: xs) = of a * ofList xs := rfl
@[grind =] theorem toList_of_mul (a : Λ) (u : FreeOrderedMonoid Λ) :
    (of a * u).toList = a :: u.toList := rfl
@[grind =] theorem toList_mul_of (u : FreeOrderedMonoid Λ) (a : Λ) :
    (u * of a).toList = u.toList ++ [a] := rfl

/-- The singleton-word embedding `FreeOrderedMonoid.of` is injective. -/
theorem of_injective : Function.Injective (@of Λ) := FreeMonoid.of_injective

@[simp, grind =] theorem of_inj {a b : Λ} : of a = of b ↔ a = b := of_injective.eq_iff
@[simp] theorem of_ne_one (a : Λ) : of a ≠ 1 := FreeMonoid.of_ne_one a
@[simp] theorem one_ne_of (a : Λ) : 1 ≠ of a := FreeMonoid.one_ne_of a

/-- Over a nonempty alphabet `Λ`, `FreeOrderedMonoid Λ` is nontrivial. -/
instance instNontrivial [Nonempty Λ] : Nontrivial (FreeOrderedMonoid Λ) :=
  let ⟨a⟩ := ‹Nonempty Λ›; ⟨1, of a, one_ne_of a⟩

@[simp, grind =] theorem mul_eq_one {u v : FreeOrderedMonoid Λ} : u * v = 1 ↔ u = 1 ∧ v = 1 := by
  simp only [← toList_inj, toList_mul, toList_one, List.append_eq_nil_iff]

/-- The length (number of letters) of a word `u : FreeOrderedMonoid Λ`. -/
def length (u : FreeOrderedMonoid Λ) : ℕ := u.toList.length
theorem length_def (u : FreeOrderedMonoid Λ) : u.length = u.toList.length := rfl
@[simp, grind =] theorem length_ofList (l : List Λ) : (ofList l).length = l.length := rfl
@[simp, grind =] theorem length_one : (1 : FreeOrderedMonoid Λ).length = 0 := rfl
@[simp, grind =] theorem length_of (a : Λ) : (of a).length = 1 := rfl
@[simp, grind =] theorem length_mul (u v : FreeOrderedMonoid Λ) :
    (u * v).length = u.length + v.length := List.length_append
@[simp, grind =] theorem length_eq_zero_iff {u : FreeOrderedMonoid Λ} : u.length = 0 ↔ u = 1 := by
  rw [length_def, List.length_eq_zero_iff, ← toList_one, toList_inj]

theorem length_eq_one_iff {u : FreeOrderedMonoid Λ} : u.length = 1 ↔ ∃ a : Λ, u = of a := by
  rw [length_def, List.length_eq_one_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ext (ha.trans (toList_of a).symm)⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, ha ▸ toList_of a⟩⟩

/-- Left-cons structural recursor on `FreeOrderedMonoid Λ` with cases `1` and `of a * u`. -/
@[elab_as_elim, induction_eliminator]
def rec {motive : FreeOrderedMonoid Λ → Sort*} (one : motive 1)
    (of_mul : ∀ (a : Λ) (u : FreeOrderedMonoid Λ), motive u → motive (of a * u))
    (u : FreeOrderedMonoid Λ) : motive u :=
  FreeMonoid.mulRecOn u one of_mul

@[simp, grind =] theorem rec_one {motive : FreeOrderedMonoid Λ → Sort*} (one : motive 1)
    (of_mul : ∀ (a : Λ) (u : FreeOrderedMonoid Λ), motive u → motive (of a * u)) :
    @rec Λ motive one of_mul 1 = one := rfl

@[simp, grind =] theorem rec_of_mul {motive : FreeOrderedMonoid Λ → Sort*} (one : motive 1)
    (of_mul : ∀ (a : Λ) (u : FreeOrderedMonoid Λ), motive u → motive (of a * u))
    (a : Λ) (u : FreeOrderedMonoid Λ) :
    @rec Λ motive one of_mul (of a * u) = of_mul a u (@rec Λ motive one of_mul u) := rfl

/-- Left-cons induction principle on `FreeOrderedMonoid Λ` with cases `1` and `of a * u`. -/
@[elab_as_elim]
theorem inductionOn {motive : FreeOrderedMonoid Λ → Prop} (u : FreeOrderedMonoid Λ)
    (one : motive 1)
    (of_mul : ∀ (a : Λ) (u : FreeOrderedMonoid Λ), motive u → motive (of a * u)) :
    motive u :=
  rec one of_mul u

/-- Right-snoc induction principle on `FreeOrderedMonoid Λ` with cases `1` and `u * of a`. -/
@[elab_as_elim]
theorem inductionOnRight {motive : FreeOrderedMonoid Λ → Prop} (u : FreeOrderedMonoid Λ)
    (one : motive 1)
    (mul_of : ∀ (u : FreeOrderedMonoid Λ) (a : Λ), motive u → motive (u * of a)) :
    motive u := by
  have h : motive (ofList u.toList) := by
    induction u.toList using List.reverseRecOn with
    | nil => exact one
    | append_singleton xs a ih =>
      rw [ofList_append, ofList_singleton]; exact mul_of (ofList xs) a ih
  simpa only [ofList_toList] using h

end AlgebraicAPI

section MonoidHomExt
variable {Λ M : Type*} [Monoid M]

/-- Two monoid homomorphisms out of `FreeOrderedMonoid Λ` agreeing on `of a` are equal. -/
@[ext] theorem hom_ext {φ ψ : FreeOrderedMonoid Λ →* M} (h : ∀ a : Λ, φ (of a) = ψ (of a)) :
    φ = ψ :=
  FreeMonoid.hom_eq h

end MonoidHomExt

/-! ### 2. Higman subword order, Cohn's universal property, prefixes, and suffixes -/

/-- Computable decision procedure for `Order.DominatedSubword r u v` when `DecidableRel r`. -/
def decideDominatedSubword {α : Type*} (r : α → α → Prop) [DecidableRel r] :
    ∀ (u v : List α), Decidable (Order.DominatedSubword r u v)
  | [], v => isTrue (Order.dominatedSubword_nil_left r v)
  | _ :: _, [] => isFalse (by simp)
  | a :: u, b :: v =>
    let _ := decideDominatedSubword r u v
    let _ := decideDominatedSubword r (a :: u) v
    decidable_of_iff (r a b ∧ Order.DominatedSubword r u v ∨ Order.DominatedSubword r (a :: u) v)
      Order.dominatedSubword_cons_cons_iff.symm

section HigmanPreorder
variable {Λ : Type*} [Preorder Λ]

/-- The Higman scattered dominated-subword `Preorder` on `FreeOrderedMonoid Λ` induced by
`Order.DominatedSubword (· ≤ ·)` on underlying letter lists. -/
instance instPreorder : Preorder (FreeOrderedMonoid Λ) where
  le u v := Order.DominatedSubword (· ≤ ·) u.toList v.toList
  le_refl u := Order.DominatedSubword.refl u.toList
  le_trans _ _ _ huv hvw := huv.trans hvw

/-- Computable `DecidableLE` instance on `FreeOrderedMonoid Λ` when `[DecidableLE Λ]`. -/
instance instDecidableLE [DecidableLE Λ] : DecidableLE (FreeOrderedMonoid Λ) :=
  fun u v ↦ decideDominatedSubword (· ≤ ·) u.toList v.toList

/-- Characterization of `u ≤ v` in `FreeOrderedMonoid Λ` via `Order.DominatedSubword`. -/
theorem le_iff_dominatedSubword {u v : FreeOrderedMonoid Λ} :
    u ≤ v ↔ Order.DominatedSubword (· ≤ ·) u.toList v.toList := Iff.rfl

@[simp, grind =] theorem ofList_le_ofList {xs ys : List Λ} :
    ofList xs ≤ ofList ys ↔ Order.DominatedSubword (· ≤ ·) xs ys := Iff.rfl

/-- `OrderBot` structure on `FreeOrderedMonoid Λ` with bottom element equal to `1`. -/
instance instOrderBot : OrderBot (FreeOrderedMonoid Λ) where
  bot := 1
  bot_le u := Order.dominatedSubword_nil_left (· ≤ ·) u.toList

theorem bot_eq_one : (⊥ : FreeOrderedMonoid Λ) = 1 := rfl
@[simp, grind .] theorem one_le (u : FreeOrderedMonoid Λ) : 1 ≤ u :=
  Order.dominatedSubword_nil_left (· ≤ ·) u.toList

@[simp, grind =] theorem le_one_iff {u : FreeOrderedMonoid Λ} : u ≤ 1 ↔ u = 1 := by
  rw [le_iff_dominatedSubword, toList_one, Order.dominatedSubword_nil_right_iff, ← toList_one,
    toList_inj]

/-- Left multiplication in `FreeOrderedMonoid Λ` is monotone with respect to the Higman order. -/
instance instMulLeftMono : MulLeftMono (FreeOrderedMonoid Λ) where
  elim w _ _ huv := (Order.DominatedSubword.refl w.toList).append huv

/-- Right multiplication in `FreeOrderedMonoid Λ` is monotone with respect to the Higman order. -/
instance instMulRightMono : MulRightMono (FreeOrderedMonoid Λ) where
  elim w _ _ huv := huv.append (Order.DominatedSubword.refl w.toList)

/-- Concatenation in `FreeOrderedMonoid Λ` is monotone in both arguments. -/
protected theorem mul_le_mul' {u₁ v₁ u₂ v₂ : FreeOrderedMonoid Λ} (h₁ : u₁ ≤ v₁) (h₂ : u₂ ≤ v₂) :
    u₁ * u₂ ≤ v₁ * v₂ :=
  h₁.append h₂

/-- Prepending any prefix `v` on the left yields `u ≤ v * u`. -/
theorem le_mul_left (u v : FreeOrderedMonoid Λ) : u ≤ v * u := by
  simpa only [one_mul] using FreeOrderedMonoid.mul_le_mul' (one_le v) (le_refl u)

/-- Appending any suffix `v` on the right yields `u ≤ u * v`. -/
theorem le_mul_right (u v : FreeOrderedMonoid Λ) : u ≤ u * v := by
  simpa only [mul_one] using FreeOrderedMonoid.mul_le_mul' (le_refl u) (one_le v)

@[simp, grind =] theorem of_le_of_iff {a b : Λ} : of a ≤ of b ↔ a ≤ b := by
  rw [le_iff_dominatedSubword, toList_of, toList_of, Order.dominatedSubword_singleton_left_iff]
  simp only [List.mem_singleton, exists_eq_left]

@[simp, grind =] theorem of_lt_of_iff {a b : Λ} : of a < of b ↔ a < b := by
  simp only [lt_iff_le_not_ge, of_le_of_iff]

/-- Order embedding `Λ ↪o FreeOrderedMonoid Λ` sending each letter `a` to `of a`. -/
def ofOrderEmbedding : Λ ↪o FreeOrderedMonoid Λ where
  toEmbedding := ⟨of, of_injective⟩
  map_rel_iff' := of_le_of_iff

@[simp, grind =] theorem ofOrderEmbedding_apply (a : Λ) : ofOrderEmbedding a = of a := rfl

/-- `of a ≤ w` holds iff `a` lies below some letter occurring in `w`. -/
theorem of_le_iff {a : Λ} {w : FreeOrderedMonoid Λ} :
    of a ≤ w ↔ ∃ b ∈ w.toList, a ≤ b := by
  rw [le_iff_dominatedSubword, toList_of, Order.dominatedSubword_singleton_left_iff]

/-- `w ≤ of b` holds iff `w = 1` or `w = of a` for some letter `a ≤ b`. -/
theorem le_of_iff {w : FreeOrderedMonoid Λ} {b : Λ} :
    w ≤ of b ↔ w = 1 ∨ ∃ a : Λ, w = of a ∧ a ≤ b := by
  induction w using FreeOrderedMonoid.inductionOn with
  | one => simp only [one_le, true_or]
  | of_mul a u _ =>
    rw [le_iff_dominatedSubword, toList_of_mul, toList_of, Order.dominatedSubword_cons_cons_iff,
      Order.dominatedSubword_nil_right_iff, Order.dominatedSubword_nil_right_iff]
    constructor
    · rintro (⟨hab, hu⟩ | hnil)
      · have hu1 : u = 1 := ext (hu.trans toList_one.symm)
        exact Or.inr ⟨a, by simp [hu1], hab⟩
      · exact (List.cons_ne_nil a u.toList hnil).elim
    · rintro (h1 | ⟨a', hw, ha'b⟩)
      · exact (of_ne_one a (mul_eq_one.mp h1).1).elim
      · have hcons : a :: u.toList = [a'] := by
          simpa only [toList_of_mul, toList_of] using congrArg toList hw
        obtain ⟨rfl, hu⟩ := List.cons.inj hcons
        exact Or.inl ⟨ha'b, hu⟩

/-- Left head-tail recurrence for the Higman order on nonempty words `of a * u` and `of b * v`. -/
@[simp, grind =] theorem of_mul_le_of_mul_iff {a b : Λ} {u v : FreeOrderedMonoid Λ} :
    of a * u ≤ of b * v ↔ a ≤ b ∧ u ≤ v ∨ of a * u ≤ v := by
  rw [le_iff_dominatedSubword, toList_of_mul, toList_of_mul, Order.dominatedSubword_cons_cons_iff]
  rfl

/-- Right snoc recurrence for the Higman order on nonempty words `u * of a` and `v * of b`. -/
@[simp, grind =] theorem mul_of_le_mul_of_iff {a b : Λ} {u v : FreeOrderedMonoid Λ} :
    u * of a ≤ v * of b ↔ u ≤ v ∧ a ≤ b ∨ u * of a ≤ v := by
  rw [le_iff_dominatedSubword, ← Order.dominatedSubword_reverse_iff, toList_mul_of, toList_mul_of,
    List.reverse_append, List.reverse_append, List.reverse_singleton, List.reverse_singleton,
    List.singleton_append, List.singleton_append, Order.dominatedSubword_cons_cons_iff,
    Order.dominatedSubword_reverse_iff, ← List.singleton_append, ← List.reverse_singleton,
    ← List.reverse_append, Order.dominatedSubword_reverse_iff, and_comm (a := a ≤ b)]
  rfl

/-- Decomposition of `w ≤ x * y` into factorizations `w = w₁ * w₂` with `w₁ ≤ x` and `w₂ ≤ y`. -/
theorem le_mul_iff {w x y : FreeOrderedMonoid Λ} :
    w ≤ x * y ↔ ∃ w₁ w₂ : FreeOrderedMonoid Λ, w = w₁ * w₂ ∧ w₁ ≤ x ∧ w₂ ≤ y := by
  constructor
  · induction x using FreeOrderedMonoid.inductionOn generalizing w with
    | one => intro hw; exact ⟨1, w, (one_mul w).symm, le_rfl, by simpa only [one_mul] using hw⟩
    | of_mul b x ih =>
      induction w using FreeOrderedMonoid.inductionOn with
      | one => intro _; exact ⟨1, 1, (mul_one 1).symm, one_le _, one_le _⟩
      | of_mul a w _ =>
        rw [mul_assoc, of_mul_le_of_mul_iff]
        rintro (⟨hab, hw⟩ | hw)
        · obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := ih hw
          exact ⟨of a * w₁, w₂, (mul_assoc _ _ _).symm,
            FreeOrderedMonoid.mul_le_mul' (of_le_of_iff.mpr hab) hw₁, hw₂⟩
        · obtain ⟨w₁, w₂, hw_eq, hw₁, hw₂⟩ := ih hw
          exact ⟨w₁, w₂, hw_eq, hw₁.trans (le_mul_left x (of b)), hw₂⟩
  · rintro ⟨w₁, w₂, rfl, hw₁, hw₂⟩; exact FreeOrderedMonoid.mul_le_mul' hw₁ hw₂

/-- Decomposition of `u₁ * u₂ ≤ z` into factorizations `z = z₁ * z₂` with `u₁ ≤ z₁` and
`u₂ ≤ z₂`. -/
theorem mul_le_iff {u₁ u₂ z : FreeOrderedMonoid Λ} :
    u₁ * u₂ ≤ z ↔ ∃ z₁ z₂ : FreeOrderedMonoid Λ, z = z₁ * z₂ ∧ u₁ ≤ z₁ ∧ u₂ ≤ z₂ := by
  constructor
  · induction z using FreeOrderedMonoid.inductionOn generalizing u₁ with
    | one =>
      rw [le_one_iff, mul_eq_one]; rintro ⟨rfl, rfl⟩
      exact ⟨1, 1, (mul_one 1).symm, le_rfl, le_rfl⟩
    | of_mul b z ih =>
      induction u₁ using FreeOrderedMonoid.inductionOn with
      | one => rw [one_mul]; intro hu₂; exact ⟨1, of b * z, (one_mul _).symm, le_rfl, hu₂⟩
      | of_mul a u₁ _ =>
        rw [mul_assoc, of_mul_le_of_mul_iff]
        rintro (⟨hab, h⟩ | h)
        · obtain ⟨z₁, z₂, rfl, hz₁, hz₂⟩ := ih h
          exact ⟨of b * z₁, z₂, (mul_assoc _ _ _).symm,
            FreeOrderedMonoid.mul_le_mul' (of_le_of_iff.mpr hab) hz₁, hz₂⟩
        · rw [← mul_assoc] at h
          obtain ⟨z₁, z₂, rfl, hz₁, hz₂⟩ := ih h
          exact ⟨of b * z₁, z₂, (mul_assoc _ _ _).symm,
            hz₁.trans (le_mul_left z₁ (of b)), hz₂⟩
  · rintro ⟨z₁, z₂, rfl, hz₁, hz₂⟩; exact FreeOrderedMonoid.mul_le_mul' hz₁ hz₂

/-- Order-embedding characterization of the Higman order on `FreeOrderedMonoid Λ`: `u ≤ v` holds
iff there exists `e : Fin u.length ↪o Fin v.length` with `u.toList.get i ≤ v.toList.get (e i)`. -/
theorem le_iff_exists_orderEmbedding {u v : FreeOrderedMonoid Λ} :
    u ≤ v ↔
      ∃ e : Fin u.length ↪o Fin v.length, ∀ i : Fin u.length, u.toList.get i ≤ v.toList.get (e i) :=
  Order.dominatedSubword_iff_exists_orderEmbedding

/-- Word length is monotone with respect to the Higman order on `FreeOrderedMonoid Λ`. -/
theorem length_le_of_le {u v : FreeOrderedMonoid Λ} (h : u ≤ v) : u.length ≤ v.length :=
  h.length_le

/-- Equal-length dominated words satisfy `List.Forall₂ (· ≤ ·) u.toList v.toList`. -/
theorem forall₂_of_le_of_length_le {u v : FreeOrderedMonoid Λ} (h : u ≤ v)
    (hlen : v.length ≤ u.length) :
    List.Forall₂ (· ≤ ·) u.toList v.toList :=
  h.forall₂_of_length_le hlen

/-- If `u ≤ v` and `u.length < v.length`, then `u < v` strictly in `FreeOrderedMonoid Λ`. -/
theorem lt_of_le_of_length_lt {u v : FreeOrderedMonoid Λ} (h : u ≤ v)
    (hlen : u.length < v.length) :
    u < v :=
  lt_of_le_not_ge h fun hvu ↦ Nat.not_le.mpr hlen (length_le_of_le hvu)

end HigmanPreorder

section HigmanPartialOrder
variable {Λ : Type*} [PartialOrder Λ]

/-- The Higman scattered dominated-subword `PartialOrder` on `FreeOrderedMonoid Λ`. -/
instance instPartialOrder : PartialOrder (FreeOrderedMonoid Λ) :=
  { instPreorder with
    le_antisymm := fun _ _ huv hvu ↦ ext (Order.DominatedSubword.antisymm huv hvu) }

end HigmanPartialOrder

section CohnUniversalProperty
variable {Λ M : Type*} [Preorder Λ] [Monoid M] [Preorder M]

/-- Monoid homomorphism `FreeOrderedMonoid Λ →* M` extending an order-preserving map
`f : Λ →o M`. -/
def liftOrderMonoid (f : Λ →o M) : FreeOrderedMonoid Λ →* M := FreeMonoid.lift f

theorem liftOrderMonoid_def (f : Λ →o M) (u : FreeOrderedMonoid Λ) :
    liftOrderMonoid f u = (u.toList.map f).prod :=
  FreeMonoid.lift_apply f u

@[simp, grind =] theorem liftOrderMonoid_of (f : Λ →o M) (a : Λ) :
    liftOrderMonoid f (of a) = f a := rfl

@[simp, grind =] theorem liftOrderMonoid_ofList (f : Λ →o M) (l : List Λ) :
    liftOrderMonoid f (ofList l) = (l.map f).prod :=
  FreeMonoid.lift_ofList f l

/-- Uniqueness in Cohn's universal property for `FreeOrderedMonoid Λ`. -/
theorem liftOrderMonoid_unique {f : Λ →o M} {φ : FreeOrderedMonoid Λ →* M}
    (hφ : ∀ a : Λ, φ (of a) = f a) :
    φ = liftOrderMonoid f :=
  hom_ext hφ

/-- Monotonicity of `liftOrderMonoid f` into any ordered monoid `M` satisfying `∀ m : M, 1 ≤ m`. -/
theorem liftOrderMonoid_mono [MulLeftMono M] [MulRightMono M] (h1 : ∀ m : M, 1 ≤ m)
    (f : Λ →o M) :
    Monotone (liftOrderMonoid f) := by
  have haux : ∀ {xs ys : List Λ}, Order.DominatedSubword (· ≤ ·) xs ys →
      (xs.map f).prod ≤ (ys.map f).prod := by
    intro xs ys h
    induction h with
    | nil => exact le_rfl
    | cons_right b _ ih =>
      simpa only [List.map_cons, List.prod_cons, one_mul] using mul_le_mul' (h1 (f b)) ih
    | cons₂ hab _ ih =>
      simpa only [List.map_cons, List.prod_cons] using mul_le_mul' (f.monotone hab) ih
  intro u v huv
  rw [liftOrderMonoid_def, liftOrderMonoid_def]
  exact haux huv

/-- **Cohn's universal property of the free ordered monoid**: for an ordered monoid `M` with least
element `1`, order-preserving maps `Λ →o M` correspond bijectively to monotone monoid homomorphisms
`FreeOrderedMonoid Λ →* M`. -/
def liftOrderMonoidEquiv [MulLeftMono M] [MulRightMono M] (h1 : ∀ m : M, 1 ≤ m) :
    (Λ →o M) ≃ {φ : FreeOrderedMonoid Λ →* M // Monotone φ} where
  toFun f := ⟨liftOrderMonoid f, liftOrderMonoid_mono h1 f⟩
  invFun φ := ⟨fun a ↦ φ.1 (of a), fun _ _ hab ↦ φ.2 (of_le_of_iff.mpr hab)⟩
  left_inv f := OrderHom.ext _ _ (funext fun a ↦ liftOrderMonoid_of f a)
  right_inv _ := Subtype.ext (hom_ext fun a ↦ liftOrderMonoid_of _ a)

@[simp, grind =] theorem val_liftOrderMonoidEquiv_apply [MulLeftMono M] [MulRightMono M]
    (h1 : ∀ m : M, 1 ≤ m) (f : Λ →o M) :
    (liftOrderMonoidEquiv h1 f).val = liftOrderMonoid f := rfl

@[simp, grind =] theorem liftOrderMonoidEquiv_symm_apply [MulLeftMono M] [MulRightMono M]
    (h1 : ∀ m : M, 1 ≤ m) (φ : {φ : FreeOrderedMonoid Λ →* M // Monotone φ}) (a : Λ) :
    (liftOrderMonoidEquiv h1).symm φ a = φ.1 (of a) := rfl

end CohnUniversalProperty

section PrefixSuffix
variable {Λ : Type*}

/-- A word `u` is a prefix of `w` in `FreeOrderedMonoid Λ` if `u * s = w` for some word `s`. -/
def IsPrefix (u w : FreeOrderedMonoid Λ) : Prop := ∃ s : FreeOrderedMonoid Λ, u * s = w

theorem isPrefix_def (u w : FreeOrderedMonoid Λ) :
    IsPrefix u w = (∃ s : FreeOrderedMonoid Λ, u * s = w) := rfl
@[grind =] theorem isPrefix_iff {u w : FreeOrderedMonoid Λ} :
    IsPrefix u w ↔ ∃ s : FreeOrderedMonoid Λ, u * s = w := Iff.rfl

theorem isPrefix_iff_toList {u w : FreeOrderedMonoid Λ} :
    IsPrefix u w ↔ u.toList <+: w.toList :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨s.toList, by rw [← toList_mul, hs]⟩,
    fun ⟨s, hs⟩ ↦ ⟨ofList s, ext (by rw [toList_mul, toList_ofList, hs])⟩⟩

/-- A word `v` is a suffix of `w` in `FreeOrderedMonoid Λ` if `p * v = w` for some word `p`. -/
def IsSuffix (v w : FreeOrderedMonoid Λ) : Prop := ∃ p : FreeOrderedMonoid Λ, p * v = w

theorem isSuffix_def (v w : FreeOrderedMonoid Λ) :
    IsSuffix v w = (∃ p : FreeOrderedMonoid Λ, p * v = w) := rfl
@[grind =] theorem isSuffix_iff {v w : FreeOrderedMonoid Λ} :
    IsSuffix v w ↔ ∃ p : FreeOrderedMonoid Λ, p * v = w := Iff.rfl

theorem isSuffix_iff_toList {v w : FreeOrderedMonoid Λ} :
    IsSuffix v w ↔ v.toList <:+ w.toList :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p.toList, by rw [← toList_mul, hp]⟩,
    fun ⟨p, hp⟩ ↦ ⟨ofList p, ext (by rw [toList_mul, toList_ofList, hp])⟩⟩

@[simp, grind .] theorem isPrefix_one (w : FreeOrderedMonoid Λ) : IsPrefix 1 w := ⟨w, one_mul w⟩
@[simp, grind =] theorem isPrefix_one_right_iff {u : FreeOrderedMonoid Λ} :
    IsPrefix u 1 ↔ u = 1 :=
  ⟨fun ⟨_, hs⟩ ↦ (mul_eq_one.mp hs).1, fun h ↦ h ▸ isPrefix_one 1⟩

@[simp, grind .] theorem isSuffix_one (w : FreeOrderedMonoid Λ) : IsSuffix 1 w := ⟨w, mul_one w⟩
@[simp, grind =] theorem isSuffix_one_right_iff {v : FreeOrderedMonoid Λ} :
    IsSuffix v 1 ↔ v = 1 :=
  ⟨fun ⟨_, hp⟩ ↦ (mul_eq_one.mp hp).2, fun h ↦ h ▸ isSuffix_one 1⟩

@[simp, grind .] theorem isPrefix_refl (w : FreeOrderedMonoid Λ) : IsPrefix w w := ⟨1, mul_one w⟩
@[simp, grind .] theorem isSuffix_refl (w : FreeOrderedMonoid Λ) : IsSuffix w w := ⟨1, one_mul w⟩

/-- Every prefix `u` of `w` has length at most `w.length`. -/
theorem IsPrefix.length_le {u w : FreeOrderedMonoid Λ} (h : IsPrefix u w) :
    u.length ≤ w.length := by
  obtain ⟨s, rfl⟩ := h; simp only [length_mul, Nat.le_add_right]

/-- Every suffix `v` of `w` has length at most `w.length`. -/
theorem IsSuffix.length_le {v w : FreeOrderedMonoid Λ} (h : IsSuffix v w) :
    v.length ≤ w.length := by
  obtain ⟨p, rfl⟩ := h; simp only [length_mul, Nat.le_add_left]

/-- Every prefix `u` of `w` lies below `w` in the Higman order. -/
theorem IsPrefix.le [Preorder Λ] {u w : FreeOrderedMonoid Λ} (h : IsPrefix u w) : u ≤ w := by
  obtain ⟨s, rfl⟩ := h; exact le_mul_right u s

/-- Every suffix `v` of `w` lies below `w` in the Higman order. -/
theorem IsSuffix.le [Preorder Λ] {v w : FreeOrderedMonoid Λ} (h : IsSuffix v w) : v ≤ w := by
  obtain ⟨p, rfl⟩ := h; exact le_mul_left v p

end PrefixSuffix

/-! ### 3. MacNeille upper closure, closed upper sets, and Dedekind cuts -/

section MacNeilleUpperPreorder
variable {Λ : Type*} [Preorder Λ]

/-- The MacNeille upper closure $X^{\nabla\Delta} = \mathrm{upperBounds}(\mathrm{lowerBounds}(X))$
of a set of words `X : Set (FreeOrderedMonoid Λ)`. -/
def macNeilleUpperClosure (X : Set (FreeOrderedMonoid Λ)) : Set (FreeOrderedMonoid Λ) :=
  upperBounds (lowerBounds X)
theorem macNeilleUpperClosure_def (X : Set (FreeOrderedMonoid Λ)) :
    macNeilleUpperClosure X = upperBounds (lowerBounds X) := rfl
@[simp, grind =] theorem mem_macNeilleUpperClosure_iff {X : Set (FreeOrderedMonoid Λ)}
    {w : FreeOrderedMonoid Λ} :
    w ∈ macNeilleUpperClosure X ↔ ∀ l ∈ lowerBounds X, l ≤ w := Iff.rfl

/-- A set of words `Y : Set (FreeOrderedMonoid Λ)` is a MacNeille closed upper set if
$Y^{\nabla\Delta} = Y$ (`upperBounds (lowerBounds Y) = Y`). -/
def IsMacNeilleClosedUpper (Y : Set (FreeOrderedMonoid Λ)) : Prop :=
  upperBounds (lowerBounds Y) = Y
theorem isMacNeilleClosedUpper_def (Y : Set (FreeOrderedMonoid Λ)) :
    IsMacNeilleClosedUpper Y = (upperBounds (lowerBounds Y) = Y) := rfl
@[simp, grind =] theorem isMacNeilleClosedUpper_iff {Y : Set (FreeOrderedMonoid Λ)} :
    IsMacNeilleClosedUpper Y ↔ upperBounds (lowerBounds Y) = Y := Iff.rfl
theorem isMacNeilleClosedUpper_iff_macNeilleUpperClosure_eq {Y : Set (FreeOrderedMonoid Λ)} :
    IsMacNeilleClosedUpper Y ↔ macNeilleUpperClosure Y = Y := Iff.rfl

/-- The closed union $\bigsqcup_{i \in I} Z_i = (\bigcup_{i \in I} Z_i)^{\nabla\Delta}$ of an
indexed family of sets of words `Z : I → Set (FreeOrderedMonoid Λ)`. -/
def closedUnion {I : Type*} (Z : I → Set (FreeOrderedMonoid Λ)) : Set (FreeOrderedMonoid Λ) :=
  macNeilleUpperClosure (⋃ i, Z i)
theorem closedUnion_def {I : Type*} (Z : I → Set (FreeOrderedMonoid Λ)) :
    closedUnion Z = macNeilleUpperClosure (⋃ i, Z i) := rfl
@[simp, grind =] theorem mem_closedUnion_iff {I : Type*} {Z : I → Set (FreeOrderedMonoid Λ)}
    {w : FreeOrderedMonoid Λ} :
    w ∈ closedUnion Z ↔ ∀ l ∈ lowerBounds (⋃ i, Z i), l ≤ w := Iff.rfl

/-- Extensiveness of the MacNeille upper closure: $X \subseteq X^{\nabla\Delta}$. -/
theorem subset_macNeilleUpperClosure (X : Set (FreeOrderedMonoid Λ)) :
    X ⊆ macNeilleUpperClosure X :=
  subset_upperBounds_lowerBounds X

/-- Monotonicity of the MacNeille upper closure:
$X \subseteq Y \implies X^{\nabla\Delta} \subseteq Y^{\nabla\Delta}$. -/
theorem macNeilleUpperClosure_mono {X Y : Set (FreeOrderedMonoid Λ)} (h : X ⊆ Y) :
    macNeilleUpperClosure X ⊆ macNeilleUpperClosure Y :=
  upperBounds_mono_set (lowerBounds_mono_set h)

/-- Triple polarity identity $(X^{\nabla\Delta})^\nabla = X^\nabla$. -/
@[simp, grind =] theorem lowerBounds_macNeilleUpperClosure (X : Set (FreeOrderedMonoid Λ)) :
    lowerBounds (macNeilleUpperClosure X) = lowerBounds X :=
  Set.Subset.antisymm (lowerBounds_mono_set (subset_macNeilleUpperClosure X))
    (subset_lowerBounds_upperBounds (lowerBounds X))

/-- Idempotence of the MacNeille upper closure:
$(X^{\nabla\Delta})^{\nabla\Delta} = X^{\nabla\Delta}$. -/
@[simp, grind =] theorem macNeilleUpperClosure_idem (X : Set (FreeOrderedMonoid Λ)) :
    macNeilleUpperClosure (macNeilleUpperClosure X) = macNeilleUpperClosure X :=
  congrArg upperBounds (lowerBounds_macNeilleUpperClosure X)

/-- Every MacNeille upper closure `macNeilleUpperClosure X` is a MacNeille closed upper set. -/
theorem isMacNeilleClosedUpper_macNeilleUpperClosure (X : Set (FreeOrderedMonoid Λ)) :
    IsMacNeilleClosedUpper (macNeilleUpperClosure X) :=
  macNeilleUpperClosure_idem X

@[simp, grind =] theorem macNeilleUpperClosure_univ :
    macNeilleUpperClosure (Set.univ : Set (FreeOrderedMonoid Λ)) = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_macNeilleUpperClosure Set.univ)

/-- `Y` is a MacNeille closed upper set iff `Y = upperBounds X` for some `X`. -/
theorem isMacNeilleClosedUpper_iff_exists_upperBounds {Y : Set (FreeOrderedMonoid Λ)} :
    IsMacNeilleClosedUpper Y ↔ ∃ X : Set (FreeOrderedMonoid Λ), Y = upperBounds X := by
  refine ⟨fun h ↦ ⟨lowerBounds Y, h.symm⟩, ?_⟩
  rintro ⟨X, rfl⟩
  exact Set.Subset.antisymm (upperBounds_mono_set (subset_lowerBounds_upperBounds X))
    (subset_upperBounds_lowerBounds (upperBounds X))

/-- Every MacNeille closed upper set is an upper set (`IsUpperSet`). -/
theorem IsMacNeilleClosedUpper.isUpperSet {Y : Set (FreeOrderedMonoid Λ)}
    (hY : IsMacNeilleClosedUpper Y) :
    IsUpperSet Y := by
  rw [← hY]
  exact fun _ _ hab ha _ hc ↦ (ha hc).trans hab

/-- The universal set `Set.univ` is a MacNeille closed upper set. -/
theorem isMacNeilleClosedUpper_univ :
    IsMacNeilleClosedUpper (Set.univ : Set (FreeOrderedMonoid Λ)) :=
  macNeilleUpperClosure_univ

/-- MacNeille closed upper sets are closed under binary intersection. -/
theorem IsMacNeilleClosedUpper.inter {Y₁ Y₂ : Set (FreeOrderedMonoid Λ)}
    (h₁ : IsMacNeilleClosedUpper Y₁) (h₂ : IsMacNeilleClosedUpper Y₂) :
    IsMacNeilleClosedUpper (Y₁ ∩ Y₂) := by
  have h₁' : macNeilleUpperClosure Y₁ = Y₁ := h₁
  have h₂' : macNeilleUpperClosure Y₂ = Y₂ := h₂
  exact Set.Subset.antisymm
    (fun _ hw ↦ ⟨(h₁' ▸ macNeilleUpperClosure_mono Set.inter_subset_left) hw,
      (h₂' ▸ macNeilleUpperClosure_mono Set.inter_subset_right) hw⟩)
    (subset_macNeilleUpperClosure (Y₁ ∩ Y₂))

/-- MacNeille closed upper sets are closed under arbitrary indexed intersections. -/
theorem IsMacNeilleClosedUpper.iInter {I : Type*} {Z : I → Set (FreeOrderedMonoid Λ)}
    (hZ : ∀ i, IsMacNeilleClosedUpper (Z i)) :
    IsMacNeilleClosedUpper (⋂ i, Z i) := by
  have hZ' : ∀ i, macNeilleUpperClosure (Z i) = Z i := hZ
  exact Set.Subset.antisymm
    (Set.subset_iInter fun i ↦ hZ' i ▸ macNeilleUpperClosure_mono (Set.iInter_subset Z i))
    (subset_macNeilleUpperClosure (⋂ i, Z i))

/-- Every closed union `closedUnion Z` is a MacNeille closed upper set. -/
theorem isMacNeilleClosedUpper_closedUnion {I : Type*} (Z : I → Set (FreeOrderedMonoid Λ)) :
    IsMacNeilleClosedUpper (closedUnion Z) :=
  isMacNeilleClosedUpper_macNeilleUpperClosure (⋃ i, Z i)

end MacNeilleUpperPreorder

section MacNeilleUpperPartialOrder
variable {Λ : Type*} [PartialOrder Λ]

/-- The MacNeille upper closure of `{x}` in `FreeOrderedMonoid Λ` is `Set.Ici x`. -/
@[simp, grind =] theorem macNeilleUpperClosure_singleton (x : FreeOrderedMonoid Λ) :
    macNeilleUpperClosure ({x} : Set (FreeOrderedMonoid Λ)) = Set.Ici x := by
  rw [macNeilleUpperClosure_def, lowerBounds_singleton, isGreatest_Iic.upperBounds_eq]

/-- Over a nonempty alphabet `Λ`, the MacNeille upper closure of `∅` in `FreeOrderedMonoid Λ` is
`∅`. -/
@[simp, grind =] theorem macNeilleUpperClosure_empty_of_nonempty [Nonempty Λ] :
    macNeilleUpperClosure (∅ : Set (FreeOrderedMonoid Λ)) = ∅ := by
  obtain ⟨a⟩ := ‹Nonempty Λ›
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hw
  have hle : ofList (List.replicate (w.length + 1) a) ≤ w :=
    hw (by simp : ofList (List.replicate (w.length + 1) a) ∈ lowerBounds ∅)
  have hlen := length_le_of_le hle
  simp only [length_ofList, List.length_replicate] at hlen
  omega

/-- Over a nonempty alphabet `Λ`, `∅` is a MacNeille closed upper set in `FreeOrderedMonoid Λ`. -/
theorem isMacNeilleClosedUpper_empty [Nonempty Λ] :
    IsMacNeilleClosedUpper (∅ : Set (FreeOrderedMonoid Λ)) :=
  macNeilleUpperClosure_empty_of_nonempty

/-- Every principal upper set `Set.Ici x` in `FreeOrderedMonoid Λ` is MacNeille closed. -/
theorem isMacNeilleClosedUpper_Ici (x : FreeOrderedMonoid Λ) :
    IsMacNeilleClosedUpper (Set.Ici x) := by
  rw [← macNeilleUpperClosure_singleton x]
  exact isMacNeilleClosedUpper_macNeilleUpperClosure {x}

/-- The right set `A.right` of any `A : DedekindCut (FreeOrderedMonoid Λ)` is a MacNeille closed
upper set. -/
theorem isMacNeilleClosedUpper_right (A : DedekindCut (FreeOrderedMonoid Λ)) :
    IsMacNeilleClosedUpper A.right := by
  rw [isMacNeilleClosedUpper_iff, A.lowerBounds_right, A.upperBounds_left]

/-- Canonical order isomorphism between `DedekindCut (FreeOrderedMonoid Λ)` and the subtype of
MacNeille closed upper sets ordered by reverse inclusion (`ᵒᵈ`), sending `A` to
`OrderDual.toDual ⟨A.right, ...⟩`. -/
def dedekindCutOrderIsoClosedUpper :
    DedekindCut (FreeOrderedMonoid Λ) ≃o
      ({Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y})ᵒᵈ where
  toFun A := OrderDual.toDual ⟨A.right, isMacNeilleClosedUpper_right A⟩
  invFun Y :=
    { extent := lowerBounds (OrderDual.ofDual Y).1
      intent := (OrderDual.ofDual Y).1
      upperPolar_extent := (OrderDual.ofDual Y).2
      lowerPolar_intent := rfl }
  left_inv _ := DedekindCut.ext' rfl
  right_inv _ := rfl
  map_rel_iff' := DedekindCut.right_subset_right_iff

theorem dedekindCutOrderIsoClosedUpper_def (A : DedekindCut (FreeOrderedMonoid Λ)) :
    dedekindCutOrderIsoClosedUpper A =
      OrderDual.toDual ⟨A.right, isMacNeilleClosedUpper_right A⟩ := rfl

@[simp, grind =] theorem coe_ofDual_dedekindCutOrderIsoClosedUpper_apply
    (A : DedekindCut (FreeOrderedMonoid Λ)) :
    ((OrderDual.ofDual (dedekindCutOrderIsoClosedUpper A) :
        {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
      Set (FreeOrderedMonoid Λ)) = A.right := rfl

@[simp, grind =] theorem right_dedekindCutOrderIsoClosedUpper_symm_apply
    (Y : ({Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y})ᵒᵈ) :
    (dedekindCutOrderIsoClosedUpper.symm Y).right =
      ((OrderDual.ofDual Y : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
        Set (FreeOrderedMonoid Λ)) := rfl

@[simp, grind =] theorem left_dedekindCutOrderIsoClosedUpper_symm_apply
    (Y : ({Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y})ᵒᵈ) :
    (dedekindCutOrderIsoClosedUpper.symm Y).left =
      lowerBounds
        ((OrderDual.ofDual Y : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
          Set (FreeOrderedMonoid Λ)) := rfl

/-- For any MacNeille closed upper set `Y`, its lower cone `lowerBounds Y` is a normal cut
(`Order.IsNormalCut`). -/
theorem IsMacNeilleClosedUpper.isNormalCut_lowerBounds {Y : Set (FreeOrderedMonoid Λ)}
    (hY : IsMacNeilleClosedUpper Y) :
    Order.IsNormalCut (lowerBounds Y) := by
  rw [Order.isNormalCut_iff, hY]

/-- Canonical Galois polarity order isomorphism between MacNeille closed lower sets
(`Order.IsNormalCut`) ordered by inclusion and MacNeille closed upper sets
(`IsMacNeilleClosedUpper`) ordered by reverse inclusion (`arXiv:1712.08516v1`, Section 2,
lines 405–407). -/
def normalCutOrderIsoClosedUpper :
    {S : Set (FreeOrderedMonoid Λ) // Order.IsNormalCut S} ≃o
      ({Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y})ᵒᵈ :=
  (DedekindCut.normalCutOrderIso (FreeOrderedMonoid Λ)).symm.trans dedekindCutOrderIsoClosedUpper

theorem normalCutOrderIsoClosedUpper_def :
    normalCutOrderIsoClosedUpper (Λ := Λ) =
      (DedekindCut.normalCutOrderIso (FreeOrderedMonoid Λ)).symm.trans
        dedekindCutOrderIsoClosedUpper := rfl

@[simp, grind =] theorem coe_ofDual_normalCutOrderIsoClosedUpper_apply
    (S : {S : Set (FreeOrderedMonoid Λ) // Order.IsNormalCut S}) :
    ((OrderDual.ofDual (normalCutOrderIsoClosedUpper S) :
        {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
      Set (FreeOrderedMonoid Λ)) = upperBounds (S : Set (FreeOrderedMonoid Λ)) := rfl

@[simp, grind =] theorem coe_normalCutOrderIsoClosedUpper_symm_apply
    (Y : ({Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y})ᵒᵈ) :
    (normalCutOrderIsoClosedUpper.symm Y : Set (FreeOrderedMonoid Λ)) =
      lowerBounds
        ((OrderDual.ofDual Y : {Y : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper Y}) :
          Set (FreeOrderedMonoid Λ)) := rfl

end MacNeilleUpperPartialOrder

end FreeOrderedMonoid

/-! ### 4. Poset predicates and alphabet classes -/

section PosetClasses

open Order (IsForestPoset IsDualForestPoset isForestPoset_iff isDualForestPoset_iff)

universe u

section LE
variable {P : Type*} [LE P]

/-- Two elements `a, b : P` are incomparable (`AreIncomparable a b`) if neither `a ≤ b` nor
`b ≤ a` holds. -/
def AreIncomparable (a b : P) : Prop := ¬ a ≤ b ∧ ¬ b ≤ a
theorem areIncomparable_def (a b : P) : AreIncomparable a b = (¬ a ≤ b ∧ ¬ b ≤ a) := rfl
@[simp, grind =] theorem areIncomparable_iff {a b : P} :
    AreIncomparable a b ↔ ¬ a ≤ b ∧ ¬ b ≤ a := Iff.rfl
theorem AreIncomparable.symm {a b : P} (h : AreIncomparable a b) : AreIncomparable b a :=
  ⟨h.2, h.1⟩

variable (P) in
/-- A type `P` equipped with `≤` is an ordered tree (`IsOrderedTree P`) if every principal
lower set is a chain (`Order.IsForestPoset P`) and `P` is downward-directed. -/
def IsOrderedTree : Prop :=
  IsForestPoset P ∧ IsDirected P (Function.swap (· ≤ ·))
variable (P) in
theorem isOrderedTree_def :
    IsOrderedTree P = (IsForestPoset P ∧ IsDirected P (Function.swap (· ≤ ·))) := rfl
@[simp, grind =] theorem isOrderedTree_iff :
    IsOrderedTree P ↔ IsForestPoset P ∧ IsDirected P (Function.swap (· ≤ ·)) := Iff.rfl

end LE

section Preorder
variable {P : Type*} [Preorder P]

/-- A subset `S : Set P` of a preordered set `P` is a finitely generated lower set if
`S = lowerClosure (F : Set P)` for some `F : Finset P`. -/
def IsFGLowerSet (S : Set P) : Prop := ∃ F : Finset P, (lowerClosure (F : Set P) : Set P) = S
theorem isFGLowerSet_def (S : Set P) :
    IsFGLowerSet S = ∃ F : Finset P, (lowerClosure (F : Set P) : Set P) = S := rfl
@[simp, grind =] theorem isFGLowerSet_iff {S : Set P} :
    IsFGLowerSet S ↔ ∃ F : Finset P, (lowerClosure (F : Set P) : Set P) = S := Iff.rfl
theorem IsFGLowerSet.isLowerSet {S : Set P} (hS : IsFGLowerSet S) : IsLowerSet S := by
  rcases hS with ⟨F, rfl⟩; exact (lowerClosure (F : Set P)).lower

/-- A subset `S : Set P` of a preordered set `P` is a nonempty finitely generated lower set if
`S = lowerClosure (F : Set P)` for some nonempty `F : Finset P`. -/
def IsNonemptyFGLowerSet (S : Set P) : Prop :=
  ∃ F : Finset P, F.Nonempty ∧ (lowerClosure (F : Set P) : Set P) = S
theorem isNonemptyFGLowerSet_def (S : Set P) :
    IsNonemptyFGLowerSet S =
      ∃ F : Finset P, F.Nonempty ∧ (lowerClosure (F : Set P) : Set P) = S := rfl
@[simp, grind =] theorem isNonemptyFGLowerSet_iff {S : Set P} :
    IsNonemptyFGLowerSet S ↔
      ∃ F : Finset P, F.Nonempty ∧ (lowerClosure (F : Set P) : Set P) = S := Iff.rfl
theorem IsNonemptyFGLowerSet.isFGLowerSet {S : Set P} (hS : IsNonemptyFGLowerSet S) :
    IsFGLowerSet S :=
  let ⟨F, _, hF⟩ := hS; ⟨F, hF⟩

/-- A subset `S : Set P` of a preordered set `P` is a finitely generated upper set if
`S = upperClosure (F : Set P)` for some `F : Finset P`. -/
def IsFGUpperSet (S : Set P) : Prop := ∃ F : Finset P, (upperClosure (F : Set P) : Set P) = S
theorem isFGUpperSet_def (S : Set P) :
    IsFGUpperSet S = ∃ F : Finset P, (upperClosure (F : Set P) : Set P) = S := rfl
@[simp, grind =] theorem isFGUpperSet_iff {S : Set P} :
    IsFGUpperSet S ↔ ∃ F : Finset P, (upperClosure (F : Set P) : Set P) = S := Iff.rfl
theorem IsFGUpperSet.isUpperSet {S : Set P} (hS : IsFGUpperSet S) : IsUpperSet S := by
  rcases hS with ⟨F, rfl⟩; exact (upperClosure (F : Set P)).upper

/-- Two elements `a, b : P` are incompatible (`AreIncompatible a b`) if `{a, b}` has no
common lower bound in `P` (`¬ BddBelow ({a, b} : Set P)`). -/
def AreIncompatible (a b : P) : Prop := ¬ BddBelow ({a, b} : Set P)
theorem areIncompatible_def (a b : P) : AreIncompatible a b = ¬ BddBelow ({a, b} : Set P) := rfl
@[simp, grind =] theorem areIncompatible_iff {a b : P} :
    AreIncompatible a b ↔ ¬ BddBelow ({a, b} : Set P) := Iff.rfl
theorem AreIncompatible.symm {a b : P} (h : AreIncompatible a b) : AreIncompatible b a := by
  rwa [areIncompatible_iff, Set.pair_comm]
theorem AreIncompatible.areIncomparable {a b : P} (h : AreIncompatible a b) :
    AreIncomparable a b :=
  ⟨fun hab ↦ h ⟨a, by simp [hab]⟩, fun hba ↦ h ⟨b, by simp [hba]⟩⟩

/-- Two elements `a, b : P` are compatible (`AreCompatible a b`) if `{a, b}` has a common
lower bound in `P` (`BddBelow ({a, b} : Set P)`). -/
def AreCompatible (a b : P) : Prop := BddBelow ({a, b} : Set P)
theorem areCompatible_def (a b : P) : AreCompatible a b = BddBelow ({a, b} : Set P) := rfl
@[simp, grind =] theorem areCompatible_iff {a b : P} :
    AreCompatible a b ↔ BddBelow ({a, b} : Set P) := Iff.rfl
theorem AreCompatible.symm {a b : P} (h : AreCompatible a b) : AreCompatible b a := by
  rwa [areCompatible_iff, Set.pair_comm]
theorem AreIncomparable.ne {a b : P} (h : AreIncomparable a b) : a ≠ b :=
  fun hab ↦ h.1 hab.le

/-- **Characterization of dual forest posets via incompatibility**: a preordered set `P` is a dual
forest (`Order.IsDualForestPoset P`) iff any two incomparable elements are incompatible. -/
theorem isDualForestPoset_iff_incompatible_of_incomparable :
    IsDualForestPoset P ↔ ∀ ⦃a b : P⦄, AreIncomparable a b → AreIncompatible a b := by
  rw [isDualForestPoset_iff]
  constructor
  · rintro hP a b ⟨hnab, hnba⟩ ⟨c, hc⟩
    exact (hP (hc (Set.mem_insert a {b})) (hc (Set.mem_insert_of_mem a rfl))).elim hnab hnba
  · intro h c a b hca hcb
    by_contra hncmp
    push Not at hncmp
    exact h hncmp ⟨c, by rintro x (rfl | rfl) <;> assumption⟩

end Preorder

section PartialOrder
variable {P : Type u} [PartialOrder P]

variable (P) in
/-- A partially ordered set `P` is a conditional meet-semilattice if every pair `{a, b}` bounded
below in `P` admits a greatest lower bound (`IsGLB ({a, b} : Set P) m`). -/
def IsConditionalMeetSemilattice : Prop :=
  ∀ ⦃a b : P⦄, BddBelow ({a, b} : Set P) → ∃ m : P, IsGLB ({a, b} : Set P) m
variable (P) in
theorem isConditionalMeetSemilattice_def :
    IsConditionalMeetSemilattice P =
      ∀ ⦃a b : P⦄, BddBelow ({a, b} : Set P) → ∃ m : P, IsGLB ({a, b} : Set P) m := rfl
@[simp, grind =] theorem isConditionalMeetSemilattice_iff :
    IsConditionalMeetSemilattice P ↔
      ∀ ⦃a b : P⦄, BddBelow ({a, b} : Set P) → ∃ m : P, IsGLB ({a, b} : Set P) m := Iff.rfl

variable (P) in
/-- A partially ordered set `P` is a conditional lattice if every pair bounded below has a meet
and every pair bounded above has a join. -/
def IsConditionalLattice : Prop :=
  IsConditionalMeetSemilattice P ∧
    ∀ ⦃a b : P⦄, BddAbove ({a, b} : Set P) → ∃ j : P, IsLUB ({a, b} : Set P) j
variable (P) in
theorem isConditionalLattice_def :
    IsConditionalLattice P =
      (IsConditionalMeetSemilattice P ∧
        ∀ ⦃a b : P⦄, BddAbove ({a, b} : Set P) → ∃ j : P, IsLUB ({a, b} : Set P) j) := rfl
@[simp, grind =] theorem isConditionalLattice_iff :
    IsConditionalLattice P ↔
      IsConditionalMeetSemilattice P ∧
        ∀ ⦃a b : P⦄, BddAbove ({a, b} : Set P) → ∃ j : P, IsLUB ({a, b} : Set P) j := Iff.rfl
theorem IsConditionalLattice.isConditionalMeetSemilattice (h : IsConditionalLattice P) :
    IsConditionalMeetSemilattice P := h.1

variable (P) in
/-- A partially ordered set `P` is a disjoint union of chains if `P` is simultaneously a forest
poset and a dual forest poset. -/
def IsDisjointUnionOfChains : Prop :=
  IsForestPoset P ∧ IsDualForestPoset P
variable (P) in
theorem isDisjointUnionOfChains_def :
    IsDisjointUnionOfChains P = (IsForestPoset P ∧ IsDualForestPoset P) := rfl
@[simp, grind =] theorem isDisjointUnionOfChains_iff :
    IsDisjointUnionOfChains P ↔ IsForestPoset P ∧ IsDualForestPoset P := Iff.rfl

private def chainComponentSetoid {Q : Type u} [PartialOrder Q] (hF : IsForestPoset Q)
    (hDF : IsDualForestPoset Q) : Setoid Q where
  r x y := x ≤ y ∨ y ≤ x
  iseqv :=
    { refl := fun _ ↦ Or.inl le_rfl
      symm := Or.symm
      trans := fun {x y z} hxy hyz ↦ by
        rw [isForestPoset_iff] at hF; rw [isDualForestPoset_iff] at hDF
        rcases hxy with hxy | hyx <;> rcases hyz with hyz | hzy
        · exact Or.inl (hxy.trans hyz)
        · exact hF hxy hzy
        · exact hDF hyx hyz
        · exact Or.inr (hzy.trans hyx) }

/-- **Component characterization of disjoint unions of chains**: `IsDisjointUnionOfChains P`
holds iff `P` is order-isomorphic to an indexed disjoint union `Σ i, C i` of linear orders. -/
theorem isDisjointUnionOfChains_iff_exists_sigma_linearOrder :
    IsDisjointUnionOfChains P ↔
      ∃ (ι : Type u) (C : ι → Type u) (_ : ∀ i, LinearOrder (C i)), Nonempty (P ≃o Σ i, C i) := by
  constructor
  · rintro ⟨hF, hDF⟩
    classical
    let s := chainComponentSetoid hF hDF
    let ι : Type u := Quotient s
    let C : ι → Type u := fun i ↦ {x : P // Quotient.mk s x = i}
    let instLin : ∀ i : ι, LinearOrder (C i) := fun i ↦
      { (inferInstance : PartialOrder (C i)) with
        le_total := fun a b ↦ Quotient.exact (a.2.trans b.2.symm)
        toDecidableLE := Classical.decRel _
        toDecidableEq := Classical.decEq _
        toDecidableLT := Classical.decRel _ }
    have hproj : ∀ {i₁ i₂ : ι} {a : C i₁} {b : C i₂},
        (⟨i₁, a⟩ : Σ i, C i) ≤ ⟨i₂, b⟩ → a.1 ≤ b.1 := by
      rintro _ _ _ _ ⟨_, _, _, hle⟩; exact hle
    have hmk : ∀ {x y : P} (i₁ i₂ : ι) (hx : Quotient.mk s x = i₁) (hy : Quotient.mk s y = i₂),
        i₁ = i₂ → x ≤ y → (⟨i₁, ⟨x, hx⟩⟩ : Σ i, C i) ≤ ⟨i₂, ⟨y, hy⟩⟩ := by
      rintro _ _ i _ hx hy rfl hle; exact Sigma.mk_le_mk_iff.mpr hle
    refine ⟨ι, C, instLin, ⟨?_⟩⟩
    exact
      { toFun := fun x ↦ ⟨Quotient.mk s x, ⟨x, rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨_, hx⟩⟩ ↦ by subst hx; rfl
        map_rel_iff' := fun {x y} ↦
          ⟨hproj, fun h ↦ hmk _ _ rfl rfl (Quotient.sound (Or.inl h)) h⟩ }
  · rintro ⟨ι, C, hLin, ⟨e⟩⟩
    exact ⟨e.isForestPoset_iff.mpr (IsForestPoset.sigma fun i ↦ IsForestPoset.of_linearOrder (C i)),
      e.isDualForestPoset_iff.mpr
        (IsDualForestPoset.sigma fun i ↦ IsDualForestPoset.of_linearOrder (C i))⟩

end PartialOrder

end PosetClasses

/-! ### 5. Syntactic rules, syntactic closure $[Y]$, and front-letter quotients $W_\delta$ -/

namespace FreeOrderedMonoid

section SyntacticRulesPreorder
variable {Λ : Type*} [Preorder Λ]

/-- **Cancellation rule**: whenever `α, β : Λ` are incompatible and both `y * of α * z ∈ Z` and
`y * of β * z ∈ Z`, the word `y * z` belongs to `Z`. -/
def IsCancellationStable (Z : Set (FreeOrderedMonoid Λ)) : Prop :=
  ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃α β : Λ⦄,
    AreIncompatible α β → y * of α * z ∈ Z → y * of β * z ∈ Z → y * z ∈ Z
theorem isCancellationStable_def (Z : Set (FreeOrderedMonoid Λ)) :
    IsCancellationStable Z = ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃α β : Λ⦄,
      AreIncompatible α β → y * of α * z ∈ Z → y * of β * z ∈ Z → y * z ∈ Z := rfl
@[simp, grind =] theorem isCancellationStable_iff {Z : Set (FreeOrderedMonoid Λ)} :
    IsCancellationStable Z ↔ ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃α β : Λ⦄,
      AreIncompatible α β → y * of α * z ∈ Z → y * of β * z ∈ Z → y * z ∈ Z := Iff.rfl

/-- **Reduction rule**: whenever `α < γ` in `Λ` and both `y * of α * of α * z ∈ Z` and
`y * of γ * z ∈ Z`, then `y * of α * z ∈ Z`. -/
def IsReductionStable (Z : Set (FreeOrderedMonoid Λ)) : Prop :=
  ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃α γ : Λ⦄,
    α < γ → y * of α * of α * z ∈ Z → y * of γ * z ∈ Z → y * of α * z ∈ Z
theorem isReductionStable_def (Z : Set (FreeOrderedMonoid Λ)) :
    IsReductionStable Z = ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃α γ : Λ⦄,
      α < γ → y * of α * of α * z ∈ Z → y * of γ * z ∈ Z → y * of α * z ∈ Z := rfl
@[simp, grind =] theorem isReductionStable_iff {Z : Set (FreeOrderedMonoid Λ)} :
    IsReductionStable Z ↔ ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃α γ : Λ⦄,
      α < γ → y * of α * of α * z ∈ Z → y * of γ * z ∈ Z → y * of α * z ∈ Z := Iff.rfl

/-- **Permutation rule**: whenever `α, β : Λ` are incomparable, `α ≤ γ`, `β ≤ γ`,
`y * of α * of β * z ∈ Z`, and `y * of γ * z ∈ Z`, then `y * of β * of α * z ∈ Z`. -/
def IsPermutationStable (Z : Set (FreeOrderedMonoid Λ)) : Prop :=
  ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃α β γ : Λ⦄,
    AreIncomparable α β → α ≤ γ → β ≤ γ →
      y * of α * of β * z ∈ Z → y * of γ * z ∈ Z → y * of β * of α * z ∈ Z
theorem isPermutationStable_def (Z : Set (FreeOrderedMonoid Λ)) :
    IsPermutationStable Z = ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃α β γ : Λ⦄,
      AreIncomparable α β → α ≤ γ → β ≤ γ →
        y * of α * of β * z ∈ Z → y * of γ * z ∈ Z → y * of β * of α * z ∈ Z := rfl
@[simp, grind =] theorem isPermutationStable_iff {Z : Set (FreeOrderedMonoid Λ)} :
    IsPermutationStable Z ↔ ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃α β γ : Λ⦄,
      AreIncomparable α β → α ≤ γ → β ≤ γ →
        y * of α * of β * z ∈ Z → y * of γ * z ∈ Z → y * of β * of α * z ∈ Z := Iff.rfl

/-- **Meet rule**: whenever `α, β : Λ` are incomparable with meet `m` in `Λ` and both
`y * of α * z ∈ Z` and `y * of β * z ∈ Z`, then `y * of m * z ∈ Z`. -/
def IsMeetStable (Z : Set (FreeOrderedMonoid Λ)) : Prop :=
  ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃α β m : Λ⦄,
    AreIncomparable α β → IsGLB ({α, β} : Set Λ) m →
      y * of α * z ∈ Z → y * of β * z ∈ Z → y * of m * z ∈ Z
theorem isMeetStable_def (Z : Set (FreeOrderedMonoid Λ)) :
    IsMeetStable Z = ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃α β m : Λ⦄,
      AreIncomparable α β → IsGLB ({α, β} : Set Λ) m →
        y * of α * z ∈ Z → y * of β * z ∈ Z → y * of m * z ∈ Z := rfl
@[simp, grind =] theorem isMeetStable_iff {Z : Set (FreeOrderedMonoid Λ)} :
    IsMeetStable Z ↔ ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃α β m : Λ⦄,
      AreIncomparable α β → IsGLB ({α, β} : Set Λ) m →
        y * of α * z ∈ Z → y * of β * z ∈ Z → y * of m * z ∈ Z := Iff.rfl

/-- **Permuto-reduction rule**: whenever `α, β : Λ` are incomparable, `α ≤ γ`, `β ≤ γ`,
`y * of α * of β * z ∈ Z`, and `y * of γ * z ∈ Z`, both `y * of β * of α * z ∈ Z` and
`y * of δ * z ∈ Z` for all `δ : Λ` with `α < δ` and `β < δ`. -/
def IsPermutoReductionStable (Z : Set (FreeOrderedMonoid Λ)) : Prop :=
  ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃α β γ : Λ⦄,
    AreIncomparable α β → α ≤ γ → β ≤ γ →
      y * of α * of β * z ∈ Z → y * of γ * z ∈ Z →
      y * of β * of α * z ∈ Z ∧ ∀ δ : Λ, α < δ → β < δ → y * of δ * z ∈ Z
theorem isPermutoReductionStable_def (Z : Set (FreeOrderedMonoid Λ)) :
    IsPermutoReductionStable Z = ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃α β γ : Λ⦄,
      AreIncomparable α β → α ≤ γ → β ≤ γ →
        y * of α * of β * z ∈ Z → y * of γ * z ∈ Z →
        y * of β * of α * z ∈ Z ∧ ∀ δ : Λ, α < δ → β < δ → y * of δ * z ∈ Z := rfl
@[simp, grind =] theorem isPermutoReductionStable_iff {Z : Set (FreeOrderedMonoid Λ)} :
    IsPermutoReductionStable Z ↔ ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃α β γ : Λ⦄,
      AreIncomparable α β → α ≤ γ → β ≤ γ →
        y * of α * of β * z ∈ Z → y * of γ * z ∈ Z →
        y * of β * of α * z ∈ Z ∧ ∀ δ : Λ, α < δ → β < δ → y * of δ * z ∈ Z := Iff.rfl

/-- **Extended meet rule**: whenever `α, β : Λ` are incomparable, `{of α, of β}` has meet `w` in
`FreeOrderedMonoid Λ`, and `y * of α * z, y * of β * z ∈ Z`, then `y * w * z ∈ Z`. -/
def IsExtendedMeetStable (Z : Set (FreeOrderedMonoid Λ)) : Prop :=
  ∀ ⦃y z w : FreeOrderedMonoid Λ⦄ ⦃α β : Λ⦄,
    AreIncomparable α β → IsGLB ({of α, of β} : Set (FreeOrderedMonoid Λ)) w →
      y * of α * z ∈ Z → y * of β * z ∈ Z → y * w * z ∈ Z
theorem isExtendedMeetStable_def (Z : Set (FreeOrderedMonoid Λ)) :
    IsExtendedMeetStable Z = ∀ ⦃y z w : FreeOrderedMonoid Λ⦄ ⦃α β : Λ⦄,
      AreIncomparable α β → IsGLB ({of α, of β} : Set (FreeOrderedMonoid Λ)) w →
        y * of α * z ∈ Z → y * of β * z ∈ Z → y * w * z ∈ Z := rfl
@[simp, grind =] theorem isExtendedMeetStable_iff {Z : Set (FreeOrderedMonoid Λ)} :
    IsExtendedMeetStable Z ↔ ∀ ⦃y z w : FreeOrderedMonoid Λ⦄ ⦃α β : Λ⦄,
      AreIncomparable α β → IsGLB ({of α, of β} : Set (FreeOrderedMonoid Λ)) w →
        y * of α * z ∈ Z → y * of β * z ∈ Z → y * w * z ∈ Z := Iff.rfl

/-- A set `Z : Set (FreeOrderedMonoid Λ)` is syntactically stable if it satisfies cancellation,
reduction, permutation, and meet stability. -/
def IsSyntacticallyStable (Z : Set (FreeOrderedMonoid Λ)) : Prop :=
  IsCancellationStable Z ∧ IsReductionStable Z ∧ IsPermutationStable Z ∧ IsMeetStable Z
theorem isSyntacticallyStable_def (Z : Set (FreeOrderedMonoid Λ)) :
    IsSyntacticallyStable Z =
      (IsCancellationStable Z ∧ IsReductionStable Z ∧ IsPermutationStable Z ∧ IsMeetStable Z) := rfl
@[simp, grind =] theorem isSyntacticallyStable_iff {Z : Set (FreeOrderedMonoid Λ)} :
    IsSyntacticallyStable Z ↔
      IsCancellationStable Z ∧ IsReductionStable Z ∧ IsPermutationStable Z ∧ IsMeetStable Z :=
  Iff.rfl

theorem IsSyntacticallyStable.isCancellationStable {Z : Set (FreeOrderedMonoid Λ)}
    (h : IsSyntacticallyStable Z) : IsCancellationStable Z := h.1
theorem IsSyntacticallyStable.isReductionStable {Z : Set (FreeOrderedMonoid Λ)}
    (h : IsSyntacticallyStable Z) : IsReductionStable Z := h.2.1
theorem IsSyntacticallyStable.isPermutationStable {Z : Set (FreeOrderedMonoid Λ)}
    (h : IsSyntacticallyStable Z) : IsPermutationStable Z := h.2.2.1
theorem IsSyntacticallyStable.isMeetStable {Z : Set (FreeOrderedMonoid Λ)}
    (h : IsSyntacticallyStable Z) : IsMeetStable Z := h.2.2.2

/-- The syntactic closure `[Y]` (`FreeOrderedMonoid.syntacticClosure Y`): the smallest
syntactically stable upper set containing `Y`. -/
def syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) : Set (FreeOrderedMonoid Λ) :=
  ⋂₀ {Z : Set (FreeOrderedMonoid Λ) | Y ⊆ Z ∧ IsUpperSet Z ∧ IsSyntacticallyStable Z}

theorem syntacticClosure_def (Y : Set (FreeOrderedMonoid Λ)) :
    syntacticClosure Y =
      ⋂₀ {Z : Set (FreeOrderedMonoid Λ) | Y ⊆ Z ∧ IsUpperSet Z ∧ IsSyntacticallyStable Z} := rfl

@[simp, grind =] theorem mem_syntacticClosure_iff {Y : Set (FreeOrderedMonoid Λ)}
    {w : FreeOrderedMonoid Λ} :
    w ∈ syntacticClosure Y ↔
      ∀ Z : Set (FreeOrderedMonoid Λ), Y ⊆ Z → IsUpperSet Z → IsSyntacticallyStable Z → w ∈ Z := by
  simp only [syntacticClosure_def, Set.mem_sInter, Set.mem_ofPred_eq, and_imp]

/-- Extensiveness of syntactic closure: `Y ⊆ syntacticClosure Y`. -/
theorem subset_syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) : Y ⊆ syntacticClosure Y :=
  fun _ hw _ ⟨hYZ, _, _⟩ ↦ hYZ hw

/-- The syntactic closure `syntacticClosure Y` is an upper set. -/
theorem isUpperSet_syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) :
    IsUpperSet (syntacticClosure Y) :=
  isUpperSet_sInter fun _ ⟨_, hU, _⟩ ↦ hU

/-- The syntactic closure `syntacticClosure Y` is syntactically stable. -/
theorem isSyntacticallyStable_syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) :
    IsSyntacticallyStable (syntacticClosure Y) :=
  ⟨fun _ _ _ _ hinc hα hβ Z hZ ↦ hZ.2.2.1 hinc (hα Z hZ) (hβ Z hZ),
   fun _ _ _ _ hlt hαα hγ Z hZ ↦ hZ.2.2.2.1 hlt (hαα Z hZ) (hγ Z hZ),
   fun _ _ _ _ _ hinc hαγ hβγ hαβ hγ Z hZ ↦ hZ.2.2.2.2.1 hinc hαγ hβγ (hαβ Z hZ) (hγ Z hZ),
   fun _ _ _ _ _ hinc hm hα hβ Z hZ ↦ hZ.2.2.2.2.2 hinc hm (hα Z hZ) (hβ Z hZ)⟩

/-- Minimality of `syntacticClosure Y`: if `Z` is a syntactically stable upper set containing `Y`,
then `syntacticClosure Y ⊆ Z`. -/
theorem syntacticClosure_minimal {Y Z : Set (FreeOrderedMonoid Λ)} (hYZ : Y ⊆ Z)
    (hU : IsUpperSet Z) (hS : IsSyntacticallyStable Z) :
    syntacticClosure Y ⊆ Z :=
  Set.sInter_subset_of_mem ⟨hYZ, hU, hS⟩

/-- Monotonicity of `syntacticClosure`: `X ⊆ Y → syntacticClosure X ⊆ syntacticClosure Y`. -/
theorem syntacticClosure_mono {X Y : Set (FreeOrderedMonoid Λ)} (h : X ⊆ Y) :
    syntacticClosure X ⊆ syntacticClosure Y :=
  syntacticClosure_minimal (h.trans (subset_syntacticClosure Y))
    (isUpperSet_syntacticClosure Y) (isSyntacticallyStable_syntacticClosure Y)

/-- Idempotence of `syntacticClosure`: `[[Y]] = [Y]`. -/
@[simp, grind =] theorem syntacticClosure_idem (Y : Set (FreeOrderedMonoid Λ)) :
    syntacticClosure (syntacticClosure Y) = syntacticClosure Y :=
  Set.Subset.antisymm
    (syntacticClosure_minimal Set.Subset.rfl
      (isUpperSet_syntacticClosure Y) (isSyntacticallyStable_syntacticClosure Y))
    (subset_syntacticClosure (syntacticClosure Y))

/-- Fixed-point characterization: `syntacticClosure Z = Z ↔ IsUpperSet Z ∧ IsSyntacticallyStable Z`.
-/
theorem syntacticClosure_eq_self_iff {Z : Set (FreeOrderedMonoid Λ)} :
    syntacticClosure Z = Z ↔ IsUpperSet Z ∧ IsSyntacticallyStable Z :=
  ⟨fun h ↦ h ▸ ⟨isUpperSet_syntacticClosure Z, isSyntacticallyStable_syntacticClosure Z⟩,
    fun ⟨hU, hS⟩ ↦ Set.Subset.antisymm (syntacticClosure_minimal Set.Subset.rfl hU hS)
      (subset_syntacticClosure Z)⟩

end SyntacticRulesPreorder

section CompoundRule
variable {Λ : Type*} [PartialOrder Λ]

/-- **Compound rule**: whenever `αs ≠ []` satisfies `∀ α ∈ αs, ¬ β ≤ α` and both
`y * ofList αs * z ∈ Z` and `y * of β * z ∈ Z`, every duplicate-free list `t : List Λ` enumerating
`Order.maximalElements {m : Λ | ∃ α ∈ αs, IsGLB ({α, β} : Set Λ) m}` satisfies
`y * ofList t * z ∈ Z`. -/
def IsCompoundStable (Z : Set (FreeOrderedMonoid Λ)) : Prop :=
  ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃αs : List Λ⦄ ⦃β : Λ⦄,
    αs ≠ [] → (∀ α ∈ αs, ¬ β ≤ α) →
      y * ofList αs * z ∈ Z → y * of β * z ∈ Z →
      ∀ t : List Λ, t.Nodup →
        {m : Λ | m ∈ t} = Order.maximalElements {m : Λ | ∃ α ∈ αs, IsGLB ({α, β} : Set Λ) m} →
        y * ofList t * z ∈ Z

theorem isCompoundStable_def (Z : Set (FreeOrderedMonoid Λ)) :
    IsCompoundStable Z =
      ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃αs : List Λ⦄ ⦃β : Λ⦄,
        αs ≠ [] → (∀ α ∈ αs, ¬ β ≤ α) →
          y * ofList αs * z ∈ Z → y * of β * z ∈ Z →
          ∀ t : List Λ, t.Nodup →
            {m : Λ | m ∈ t} =
              Order.maximalElements {m : Λ | ∃ α ∈ αs, IsGLB ({α, β} : Set Λ) m} →
            y * ofList t * z ∈ Z := rfl

@[simp, grind =] theorem isCompoundStable_iff {Z : Set (FreeOrderedMonoid Λ)} :
    IsCompoundStable Z ↔
      ∀ ⦃y z : FreeOrderedMonoid Λ⦄ ⦃αs : List Λ⦄ ⦃β : Λ⦄,
        αs ≠ [] → (∀ α ∈ αs, ¬ β ≤ α) →
          y * ofList αs * z ∈ Z → y * of β * z ∈ Z →
          ∀ t : List Λ, t.Nodup →
            {m : Λ | m ∈ t} =
              Order.maximalElements {m : Λ | ∃ α ∈ αs, IsGLB ({α, β} : Set Λ) m} →
            y * ofList t * z ∈ Z := Iff.rfl

end CompoundRule

section LeftQuotient
variable {Λ : Type*}

/-- Left letter quotient $W_\delta = \{x \in \Lambda^{\ast} \mid \delta x \in W\}$ of a word set
`W : Set (FreeOrderedMonoid Λ)` by a front letter `δ : Λ`. -/
def leftQuotient (δ : Λ) (W : Set (FreeOrderedMonoid Λ)) : Set (FreeOrderedMonoid Λ) :=
  {x | of δ * x ∈ W}

theorem leftQuotient_def (δ : Λ) (W : Set (FreeOrderedMonoid Λ)) :
    leftQuotient δ W = {x | of δ * x ∈ W} := rfl
@[simp, grind =] theorem mem_leftQuotient_iff {δ : Λ} {W : Set (FreeOrderedMonoid Λ)}
    {x : FreeOrderedMonoid Λ} :
    x ∈ leftQuotient δ W ↔ of δ * x ∈ W := Iff.rfl

section Preorder
variable [Preorder Λ]

/-- Left letter quotient preserves upper sets. -/
theorem isUpperSet_leftQuotient {W : Set (FreeOrderedMonoid Λ)} (hW : IsUpperSet W)
    (δ : Λ) :
    IsUpperSet (leftQuotient δ W) :=
  fun _ _ hxy hx ↦ hW (FreeOrderedMonoid.mul_le_mul' le_rfl hxy) hx

/-- For any upper set `W` in `FreeOrderedMonoid Λ`, `Set.Ici (of δ) * leftQuotient δ W ⊆ W`. -/
theorem ici_of_mul_leftQuotient_subset {W : Set (FreeOrderedMonoid Λ)} (hW : IsUpperSet W)
    (δ : Λ) :
    Set.Ici (of δ) * leftQuotient δ W ⊆ W := by
  rintro _ ⟨u, hu, x, hx, rfl⟩
  exact hW (FreeOrderedMonoid.mul_le_mul' hu le_rfl) hx

/-- Pointwise product of two upper sets in `FreeOrderedMonoid Λ` is an upper set. -/
theorem isUpperSet_mul {U V : Set (FreeOrderedMonoid Λ)} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    IsUpperSet (U * V) := by
  rintro _ w hle ⟨u, hu, v, hv, rfl⟩
  obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := mul_le_iff.mp hle
  exact ⟨w₁, hU hw₁ hu, w₂, hV hw₂ hv, rfl⟩

/-- Left letter quotient preserves cancellation stability. -/
theorem IsCancellationStable.leftQuotient {W : Set (FreeOrderedMonoid Λ)}
    (hW : IsCancellationStable W) (δ : Λ) :
    IsCancellationStable (leftQuotient δ W) := by
  intro y z α β hinc hα hβ
  rw [mem_leftQuotient_iff] at hα hβ ⊢
  rw [← mul_assoc]
  exact hW hinc (by simpa only [mul_assoc] using hα) (by simpa only [mul_assoc] using hβ)

/-- Left letter quotient preserves reduction stability. -/
theorem IsReductionStable.leftQuotient {W : Set (FreeOrderedMonoid Λ)} (hW : IsReductionStable W)
    (δ : Λ) :
    IsReductionStable (leftQuotient δ W) := by
  intro y z α γ hlt hαα hγ
  rw [mem_leftQuotient_iff] at hαα hγ ⊢
  simpa only [mul_assoc] using
    hW (y := of δ * y) (z := z) hlt (by simpa only [mul_assoc] using hαα)
      (by simpa only [mul_assoc] using hγ)

/-- Left letter quotient preserves permutation stability. -/
theorem IsPermutationStable.leftQuotient {W : Set (FreeOrderedMonoid Λ)}
    (hW : IsPermutationStable W) (δ : Λ) :
    IsPermutationStable (leftQuotient δ W) := by
  intro y z α β γ hinc hαγ hβγ hαβ hγ
  rw [mem_leftQuotient_iff] at hαβ hγ ⊢
  simpa only [mul_assoc] using
    hW (y := of δ * y) (z := z) hinc hαγ hβγ (by simpa only [mul_assoc] using hαβ)
      (by simpa only [mul_assoc] using hγ)

/-- Left letter quotient preserves meet stability. -/
theorem IsMeetStable.leftQuotient {W : Set (FreeOrderedMonoid Λ)} (hW : IsMeetStable W)
    (δ : Λ) :
    IsMeetStable (leftQuotient δ W) := by
  intro y z α β m hinc hm hα hβ
  rw [mem_leftQuotient_iff] at hα hβ ⊢
  simpa only [mul_assoc] using
    hW (y := of δ * y) (z := z) hinc hm (by simpa only [mul_assoc] using hα)
      (by simpa only [mul_assoc] using hβ)

/-- Left letter quotient preserves full syntactic stability. -/
theorem IsSyntacticallyStable.leftQuotient {W : Set (FreeOrderedMonoid Λ)}
    (hW : IsSyntacticallyStable W) (δ : Λ) :
    IsSyntacticallyStable (leftQuotient δ W) :=
  ⟨hW.1.leftQuotient δ, hW.2.1.leftQuotient δ, hW.2.2.1.leftQuotient δ, hW.2.2.2.leftQuotient δ⟩

end Preorder
end LeftQuotient

end FreeOrderedMonoid

/-! ### 6. Concrete benchmark alphabets (`SignAlphabet` and `ThreeLetterVPoset`) -/

/-- The two-letter sign alphabet $\{+,-\}$ coding forward and backward arcs of oriented graphs
(Sections 1, 2, and 5 of `arXiv:1712.08516v1`), ordered as a two-element antichain. -/
inductive SignAlphabet : Type
  /-- The positive sign letter $+$. -/
  | plus
  /-- The negative sign letter $-$. -/
  | minus
  deriving DecidableEq

namespace SignAlphabet

/-- Explicit `Fintype` structure on `SignAlphabet` with elements `{plus, minus}`. -/
instance instFintype : Fintype SignAlphabet where
  elems := {.plus, .minus}
  complete := by rintro (_ | _) <;> simp

@[simp, grind =] theorem card : Fintype.card SignAlphabet = 2 := rfl

/-- Discrete `PartialOrder` on `SignAlphabet` (`a ≤ b ↔ a = b`), making `+` and `-` incomparable. -/
instance instPartialOrder : PartialOrder SignAlphabet where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

@[simp, grind =] theorem le_iff {a b : SignAlphabet} : a ≤ b ↔ a = b := Iff.rfl

@[simp] theorem not_lt (a b : SignAlphabet) : ¬ a < b := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]
  rintro ⟨rfl, hne⟩; exact hne rfl

/-- Computable `DecidableLE` instance on `SignAlphabet`. -/
instance instDecidableLE : DecidableLE SignAlphabet :=
  fun a b ↦ inferInstanceAs (Decidable (a = b))

/-- Computable `DecidableLT` instance on `SignAlphabet`. -/
instance instDecidableLT : DecidableLT SignAlphabet :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

/-- `SignAlphabet` has two distinct letters `plus ≠ minus`. -/
instance instNontrivial : Nontrivial SignAlphabet := ⟨plus, minus, by decide⟩

/-- `SignAlphabet` is well-founded with respect to `<`. -/
instance instWellFoundedLT : WellFoundedLT SignAlphabet :=
  WellFounded.intro fun a ↦ Acc.intro a fun b hba ↦ (not_lt b a hba).elim

/-- `SignAlphabet` is a dual forest poset. -/
theorem isDualForestPoset : Order.IsDualForestPoset SignAlphabet := by
  rw [Order.isDualForestPoset_iff]
  rintro x y y' rfl rfl; exact Or.inl le_rfl

/-- All elements of `SignAlphabet` form an antichain (`IsAntichain (· ≤ ·) Set.univ`). -/
theorem isAntichain_univ : IsAntichain (· ≤ ·) (Set.univ : Set SignAlphabet) :=
  fun _ _ _ _ hne hle ↦ hne hle

/-- The letters `plus` and `minus` in `SignAlphabet` are incompatible. -/
theorem areIncompatible_plus_minus : AreIncompatible plus minus := by
  rintro ⟨c, hc⟩
  have h1 : c = plus := hc (Set.mem_insert plus {minus})
  have h2 : c = minus := hc (Set.mem_insert_of_mem plus rfl)
  exact absurd (h1.symm.trans h2) (by decide)

/-- Concrete Section 2 benchmark (`arXiv:1712.08516v1`, lines 420–421): in
`FreeOrderedMonoid SignAlphabet`, `{of plus, of minus}^{\nabla\Delta} = Set.univ`. -/
theorem macNeilleUpperClosure_plus_minus_eq_univ :
    FreeOrderedMonoid.macNeilleUpperClosure
        ({FreeOrderedMonoid.of plus, FreeOrderedMonoid.of minus} :
          Set (FreeOrderedMonoid SignAlphabet)) =
      Set.univ := by
  refine Set.eq_univ_of_forall fun w l hl ↦ ?_
  have hl_plus : l ≤ FreeOrderedMonoid.of plus := hl (Set.mem_insert _ _)
  have hl_minus : l ≤ FreeOrderedMonoid.of minus := hl (Set.mem_insert_of_mem _ rfl)
  rcases FreeOrderedMonoid.le_of_iff.mp hl_plus with rfl | ⟨a, rfl, ha⟩
  · exact FreeOrderedMonoid.one_le w
  · rcases FreeOrderedMonoid.le_of_iff.mp hl_minus with h1 | ⟨b, hab, hb⟩
    · exact (FreeOrderedMonoid.of_ne_one a h1).elim
    · have hab' : a = b := FreeOrderedMonoid.of_inj.mp hab
      rw [le_iff] at ha hb
      exact absurd (ha.symm.trans (hab'.trans hb)) (by decide)

end SignAlphabet

/-- The three-letter $\vee$-poset alphabet $\{\nu, \lambda, \mu\}$ with $\nu < \lambda$,
$\nu < \mu$, and $\lambda, \mu$ incomparable (Section 1 Figure 2 and Section 4 Conjecture, lines
1029–1032 of `arXiv:1712.08516v1`). -/
inductive ThreeLetterVPoset : Type
  /-- The bottom letter $\nu = \lambda \wedge \mu$. -/
  | nu
  /-- The left maximal letter $\lambda$. -/
  | lam
  /-- The right maximal letter $\mu$. -/
  | mu
  deriving DecidableEq

namespace ThreeLetterVPoset

/-- Explicit `Fintype` structure on `ThreeLetterVPoset` with elements `{nu, lam, mu}`. -/
instance instFintype : Fintype ThreeLetterVPoset where
  elems := {nu, lam, mu}
  complete := by rintro (_ | _ | _) <;> simp

@[simp, grind =] theorem card : Fintype.card ThreeLetterVPoset = 3 := rfl

/-- `PartialOrder` on `ThreeLetterVPoset` defined by `a ≤ b ↔ a = b ∨ a = nu`. -/
instance instPartialOrder : PartialOrder ThreeLetterVPoset where
  le a b := a = b ∨ a = nu
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hab hbc := by
    rcases hab with rfl | rfl
    · exact hbc
    · exact Or.inr rfl
  le_antisymm _ _ hab hba := by
    rcases hab with rfl | rfl <;> rcases hba with h | h <;> first | rfl | exact h.symm

@[simp, grind =] theorem le_iff {a b : ThreeLetterVPoset} : a ≤ b ↔ a = b ∨ a = nu := Iff.rfl

/-- Computable `DecidableLE` instance on `ThreeLetterVPoset`. -/
instance instDecidableLE : DecidableLE ThreeLetterVPoset :=
  fun a b ↦ inferInstanceAs (Decidable (a = b ∨ a = nu))

/-- Computable `DecidableLT` instance on `ThreeLetterVPoset`. -/
instance instDecidableLT : DecidableLT ThreeLetterVPoset :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

/-- `ThreeLetterVPoset` is nontrivial (`lam ≠ mu`). -/
instance instNontrivial : Nontrivial ThreeLetterVPoset := ⟨lam, mu, by decide⟩

/-- `ThreeLetterVPoset` is well-founded with respect to `<`. -/
instance instWellFoundedLT : WellFoundedLT ThreeLetterVPoset :=
  have hnu : Acc (· < ·) nu := Acc.intro nu fun b hb ↦ by rcases b <;> exact absurd hb (by decide)
  WellFounded.intro fun a ↦ by
    rcases a with _ | _ | _
    · exact hnu
    · exact Acc.intro lam fun b hb ↦ by
        rcases b <;> first | exact hnu | exact absurd hb (by decide)
    · exact Acc.intro mu fun b hb ↦ by
        rcases b <;> first | exact hnu | exact absurd hb (by decide)

@[simp, grind .] theorem nu_lt_lam : nu < lam := by decide
@[simp, grind .] theorem nu_lt_mu : nu < mu := by decide
theorem areIncomparable_lam_mu : AreIncomparable lam mu := ⟨by decide, by decide⟩

/-- In `ThreeLetterVPoset`, `nu` is the greatest lower bound (`IsGLB`) of `{lam, mu}`. -/
theorem isGLB_lam_mu : IsGLB ({lam, mu} : Set ThreeLetterVPoset) nu := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases hx with rfl | rfl <;> decide
  · have h1 : x ≤ lam := hx (Set.mem_insert lam {mu})
    have h2 : x ≤ mu := hx (Set.mem_insert_of_mem lam rfl)
    rcases x <;> first | decide | exact absurd h1 (by decide) | exact absurd h2 (by decide)

/-- In `ThreeLetterVPoset`, `{lam, mu}` has no upper bound (`¬ BddAbove {lam, mu}`). -/
theorem not_bddAbove_lam_mu : ¬ BddAbove ({lam, mu} : Set ThreeLetterVPoset) := by
  rintro ⟨u, hu⟩
  have h1 : lam ≤ u := hu (Set.mem_insert lam {mu})
  have h2 : mu ≤ u := hu (Set.mem_insert_of_mem lam rfl)
  rcases u <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide)

/-- `ThreeLetterVPoset` is a conditional lattice. -/
theorem isConditionalLattice : IsConditionalLattice ThreeLetterVPoset := by
  refine ⟨fun a b _ ↦ ?_, fun a b ⟨u, hu⟩ ↦ ?_⟩
  · by_cases hab : a ≤ b
    · exact ⟨a, isGLB_iff_le_iff.mpr fun x ↦
        ⟨fun hxa y hy ↦ hy.elim (fun h ↦ h ▸ hxa) (fun h ↦ h.symm ▸ hxa.trans hab),
          fun hx ↦ hx (Set.mem_insert a {b})⟩⟩
    · by_cases hba : b ≤ a
      · exact ⟨b, isGLB_iff_le_iff.mpr fun x ↦
          ⟨fun hxb y hy ↦ hy.elim (fun h ↦ h ▸ hxb.trans hba) (fun h ↦ h.symm ▸ hxb),
            fun hx ↦ hx (Set.mem_insert_of_mem a rfl)⟩⟩
      · refine ⟨nu, ?_⟩
        rcases a <;> rcases b <;>
          first | exact (hab (by decide)).elim | exact (hba (by decide)).elim |
            exact isGLB_lam_mu | simpa only [Set.pair_comm] using isGLB_lam_mu
  · have ha : a ≤ u := hu (Set.mem_insert a {b})
    have hb : b ≤ u := hu (Set.mem_insert_of_mem a rfl)
    have hcmp : a ≤ b ∨ b ≤ a := by
      rcases a <;> rcases b <;> rcases u <;>
        first | exact Or.inl (by decide) | exact Or.inr (by decide) |
          exact absurd ha (by decide) | exact absurd hb (by decide)
    rcases hcmp with hab | hba
    · exact ⟨b, isLUB_iff_le_iff.mpr fun x ↦
        ⟨fun hbx y hy ↦ hy.elim (fun h ↦ h ▸ hab.trans hbx) (fun h ↦ h.symm ▸ hbx),
          fun hx ↦ hx (Set.mem_insert_of_mem a rfl)⟩⟩
    · exact ⟨a, isLUB_iff_le_iff.mpr fun x ↦
        ⟨fun hax y hy ↦ hy.elim (fun h ↦ h ▸ hax) (fun h ↦ h.symm ▸ hba.trans hax),
          fun hx ↦ hx (Set.mem_insert a {b})⟩⟩

end ThreeLetterVPoset

end Papers.arxiv_1712_08516
