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

public import Papers.arxiv_1709_05023.LiftShading
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Prod

/-!
# A model of planar tangles, and Theorem A in an example

`PlanarTangle.lean` axiomatizes the operads of unshaded and shaded planar tangles as a
`PlanarTangleSystem`, and `LiftShading.lean` proves Theorem A of Liu, Morrison and Penneys,
*Lifting shadings on symmetrically self-dual subfactor planar algebras* (`arXiv:1709.05023v1`),
for every such system. This module shows that the interface and the hypotheses of Theorem A are
satisfiable, in an example where the conclusions can be computed.

## The cabling model

`cableTangleSystem` is a `PlanarTangleSystem` whose tangles are cablings with rotations. A tangle
with input disks indexed by `I` consists of

* the number of boundary points of each input disk (`inColor`, or `inHalf` for shaded tangles);
  the output disk carries all of the strands, so its number of boundary points is the sum;
* a linear order `lt` on `I`, the order in which the input disks are placed along the output
  disk. Composition splices orders (`graftLt`), and because of the order, relabelling the input
  disks of a tangle changes it (`cableUnshaded_reindex_swap_ne`);
* an integer `shift i` for each input disk, the number of clicks by which it is rotated. Rotation
  counts add under composition, and are not reduced modulo the number of strands, so the model
  is framed: a full rotation is not the identity. A disk with no strands cannot be rotated
  (`shift_zero_of_out_zero`).

An odd rotation exchanges the two shadings of a disk (`shiftSign`). For `k ≥ 1`,
`cableOneClickRotation k hk` is the one-click rotation of Example 1.8 on `2 * k` strands.

## The planar algebra

`swapShadedPlanarAlgebra` is a shaded planar algebra over `cableTangleSystem` with every box
space equal to the algebra `ℂ × ℂ`: a tangle multiplies its inputs, after exchanging the two
coordinates of each input which is rotated by an odd number of clicks. It has two symmetric
self-dualities, the exchange of coordinates `swapSymSelfDuality` and the identity
`idSymSelfDuality`.

## Main result

* `theorem_A_and_example_1_8_nonvacuous`: Theorem A applies to `swapSymSelfDuality`, whose
  component `Φ_+` is not the identity, and in the lift of `idSymSelfDuality` the one-click
  rotation of Example 1.8 acts on `Q_{2k} = ℂ × ℂ` by exchanging the coordinates.
-/

namespace Papers.arxiv_1709_05023

public section

open CategoryTheory.Operad

/-- The total number of strands of a composite: replacing `f i₀` by a family with sum `f i₀`
does not change the sum. -/
lemma finsum_graft {I J : Type} [Finite I] [Finite J] (i₀ : I)
    (f : I → ℕ) (g : J → ℕ) (h : ∑ᶠ j, g j = f i₀) :
    ∑ᶠ p : GraftIndex I i₀ J, Sum.elim (fun r : { i : I // i ≠ i₀ } => f r.val) g p =
      ∑ᶠ i, f i := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype J := Fintype.ofFinite J
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← finsum_eq_sum_of_fintype g, h]
  rw [Fintype.sum_eq_add_sum_subtype_ne f i₀, add_comm]

/-- A product over the inputs of a composite tangle, grouped by the inputs of the outer
tangle. -/
private lemma finprod_graft {M : Type*} [CommMonoid M] {I J : Type} [Finite I] [Finite J]
    (i₀ : I) (f : I → M) (g : J → M) :
    ∏ᶠ p : GraftIndex I i₀ J, Sum.elim (fun r : { i : I // i ≠ i₀ } => f r.val) g p =
      ∏ᶠ i : I, (by classical exact if i = i₀ then ∏ᶠ j, g j else f i) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype J := Fintype.ofFinite J
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← finprod_eq_prod_of_fintype g]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀, mul_comm]
  simp only [↓reduceIte]
  congr 1
  exact Fintype.prod_congr _ _ fun r => by simp only [r.property, ↓reduceIte]

/-- Splicing of strict linear orders: the order on `GraftIndex I i₀ J` obtained from `ltI` by
replacing `i₀` with a copy of `J` ordered by `ltJ`. -/
@[expose] def graftLt {I J : Type} (i₀ : I) (ltI : Set (I × I)) (ltJ : Set (J × J)) :
    Set (GraftIndex I i₀ J × GraftIndex I i₀ J) :=
  { pq | match pq.fst, pq.snd with
    | Sum.inl a, Sum.inl b => (a.val, b.val) ∈ ltI
    | Sum.inl a, Sum.inr _ => (a.val, i₀) ∈ ltI
    | Sum.inr _, Sum.inl b => (i₀, b.val) ∈ ltI
    | Sum.inr j₁, Sum.inr j₂ => (j₁, j₂) ∈ ltJ }

lemma graftLt_irrefl {I J : Type} {i₀ : I} {ltI : Set (I × I)} {ltJ : Set (J × J)}
    (hI : ∀ a, (a, a) ∉ ltI) (hJ : ∀ j, (j, j) ∉ ltJ) :
    ∀ p : GraftIndex I i₀ J, (p, p) ∉ graftLt i₀ ltI ltJ
  | Sum.inl a => hI a.val
  | Sum.inr j => hJ j

lemma graftLt_trans {I J : Type} (i₀ : I) (ltI : Set (I × I)) (ltJ : Set (J × J))
    (hI_irrefl : ∀ a, (a, a) ∉ ltI)
    (hI : ∀ a b c, (a, b) ∈ ltI → (b, c) ∈ ltI → (a, c) ∈ ltI)
    (hJ : ∀ a b c, (a, b) ∈ ltJ → (b, c) ∈ ltJ → (a, c) ∈ ltJ)
    {p q r : GraftIndex I i₀ J}
    (hpq : (p, q) ∈ graftLt i₀ ltI ltJ) (hqr : (q, r) ∈ graftLt i₀ ltI ltJ) :
    (p, r) ∈ graftLt i₀ ltI ltJ := by
  rcases p with a | j₁ <;> rcases q with b | j₂ <;> rcases r with c | j₃
  · exact hI _ _ _ hpq hqr
  · exact hI _ _ _ hpq hqr
  · exact hI _ _ _ hpq hqr
  · exact hpq
  · exact hI _ _ _ hpq hqr
  · exact False.elim (hI_irrefl i₀ (hI _ _ _ hpq hqr))
  · exact hqr
  · exact hJ _ _ _ hpq hqr

lemma graftLt_total {I J : Type} {i₀ : I} {ltI : Set (I × I)} {ltJ : Set (J × J)}
    (hI : ∀ a b, (a, b) ∈ ltI ∨ a = b ∨ (b, a) ∈ ltI)
    (hJ : ∀ a b, (a, b) ∈ ltJ ∨ a = b ∨ (b, a) ∈ ltJ) :
    ∀ p q : GraftIndex I i₀ J,
      (p, q) ∈ graftLt i₀ ltI ltJ ∨ p = q ∨ (q, p) ∈ graftLt i₀ ltI ltJ
  | Sum.inl a, Sum.inl b => by
      rcases hI a.val b.val with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (congrArg Sum.inl (Subtype.ext h)))
      · exact Or.inr (Or.inr h)
  | Sum.inl a, Sum.inr _ => by
      rcases hI a.val i₀ with h | h | h
      · exact Or.inl h
      · exact False.elim (a.property h)
      · exact Or.inr (Or.inr h)
  | Sum.inr _, Sum.inl b => by
      rcases hI i₀ b.val with h | h | h
      · exact Or.inl h
      · exact False.elim (b.property h.symm)
      · exact Or.inr (Or.inr h)
  | Sum.inr j₁, Sum.inr j₂ => by
      rcases hJ j₁ j₂ with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (congrArg Sum.inr h))
      · exact Or.inr (Or.inr h)

private lemma graftLt_assoc {I J K : Type} (i₀ : I) (j₀ : J)
    (ltI : Set (I × I)) (ltJ : Set (J × J)) (ltK : Set (K × K)) :
    graftLt (Sum.inr j₀) (graftLt i₀ ltI ltJ) ltK =
      { pq | (graftAssocEquiv I i₀ J j₀ K pq.fst, graftAssocEquiv I i₀ J j₀ K pq.snd) ∈
        graftLt i₀ ltI (graftLt j₀ ltJ ltK) } := by
  ext ⟨p, q⟩
  rcases p with ⟨⟨i₁, hi₁⟩ | j₁, hj₁⟩ | k₁ <;> rcases q with ⟨⟨i₂, hi₂⟩ | j₂, hj₂⟩ | k₂ <;> rfl

private lemma graftLt_comm {I J₁ J₂ : Type} {i₁ i₂ : I} (hne : i₁ ≠ i₂)
    (ltI : Set (I × I)) (ltJ₁ : Set (J₁ × J₁)) (ltJ₂ : Set (J₂ × J₂)) :
    graftLt (Sum.inl ⟨i₂, hne.symm⟩) (graftLt i₁ ltI ltJ₁) ltJ₂ =
      { pq | (graftCommEquiv hne J₁ J₂ pq.fst, graftCommEquiv hne J₁ J₂ pq.snd) ∈
        graftLt (Sum.inl ⟨i₁, hne⟩) (graftLt i₂ ltI ltJ₂) ltJ₁ } := by
  ext ⟨p, q⟩
  rcases p with ⟨⟨a, ha⟩ | j₁, hpa⟩ | j₂ <;> rcases q with ⟨⟨b, hb⟩ | k₁, hqb⟩ | k₂ <;> rfl

/-- An unshaded cabling tangle with input disks indexed by `I`: the `inColor i` strands of the
input disk `i` run straight to the output disk, where the input disks are placed in the order
`lt`, and the disk `i` is rotated by `shift i` clicks. -/
@[ext]
structure CableUnshadedOp (I : Type) : Type where
  /-- Number of boundary points on each input disk. -/
  inColor : I → ℕ
  /-- The number of clicks by which each input disk is rotated. -/
  shift : I → ℤ
  /-- The strict linear order of the input disks along the output disk. -/
  lt : Set (I × I)
  /-- Irreflexivity of `lt`. -/
  lt_irrefl : ∀ i, (i, i) ∉ lt
  /-- Transitivity of `lt`. -/
  lt_trans : ∀ {a b c}, (a, b) ∈ lt → (b, c) ∈ lt → (a, c) ∈ lt
  /-- Trichotomy of `lt`. -/
  lt_total : ∀ a b, (a, b) ∈ lt ∨ a = b ∨ (b, a) ∈ lt
  /-- A tangle with no strands has no rotations. -/
  shift_zero_of_out_zero : (∀ i, inColor i = 0) → ∀ i, shift i = 0

/-- A shaded cabling tangle with input disks indexed by `I`: as `CableUnshadedOp`, with
`2 * inHalf i` strands at the input disk `i` and a shading `outSign` of the output disk. -/
@[ext]
structure CableShadedOp (I : Type) : Type where
  /-- Half the number of boundary points on each input disk. -/
  inHalf : I → ℕ
  /-- The number of clicks by which each input disk is rotated. -/
  shift : I → ℤ
  /-- The shading of the distinguished interval of the output disk. -/
  outSign : Shading
  /-- The strict linear order of the input disks along the output disk. -/
  lt : Set (I × I)
  /-- Irreflexivity of `lt`. -/
  lt_irrefl : ∀ i, (i, i) ∉ lt
  /-- Transitivity of `lt`. -/
  lt_trans : ∀ {a b c}, (a, b) ∈ lt → (b, c) ∈ lt → (a, c) ∈ lt
  /-- Trichotomy of `lt`. -/
  lt_total : ∀ a b, (a, b) ∈ lt ∨ a = b ∨ (b, a) ∈ lt
  /-- A tangle with no strands has no rotations. -/
  shift_zero_of_out_zero : (∀ i, inHalf i = 0) → ∀ i, shift i = 0

/-- The shading of an input disk rotated by `r` clicks, when the output disk has shading `s₀`. -/
def shiftSign (s₀ : Shading) (r : ℤ) : Shading :=
  if r % 2 = 0 then s₀ else s₀.flip

lemma shiftSign_zero (s₀ : Shading) : shiftSign s₀ 0 = s₀ := by
  simp [shiftSign]

lemma shiftSign_flip (s₀ : Shading) (r : ℤ) :
    shiftSign s₀.flip r = (shiftSign s₀ r).flip := by
  unfold shiftSign
  split_ifs <;> simp

lemma shiftSign_add (s₀ : Shading) (r₁ r₂ : ℤ) :
    shiftSign (shiftSign s₀ r₁) r₂ = shiftSign s₀ (r₁ + r₂) := by
  unfold shiftSign
  have hmod : (r₁ + r₂) % 2 = (r₁ % 2 + r₂ % 2) % 2 := Int.add_emod r₁ r₂ 2
  have h1 : r₁ % 2 = 0 ∨ r₁ % 2 = 1 := Int.emod_two_eq_zero_or_one r₁
  have h2 : r₂ % 2 = 0 ∨ r₂ % 2 = 1 := Int.emod_two_eq_zero_or_one r₂
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2, hmod]

/-- Composition of unshaded cabling tangles: orders are spliced and rotations add. -/
@[expose] def CableUnshadedOp.partialComp {I J : Type} [Finite J] (i₀ : I)
    (U : CableUnshadedOp I) (V : CableUnshadedOp J) (h : ∑ᶠ j, V.inColor j = U.inColor i₀) :
    CableUnshadedOp (GraftIndex I i₀ J) where
  inColor := Sum.elim (fun r => U.inColor r.val) V.inColor
  shift := Sum.elim (fun r => U.shift r.val) (fun j => U.shift i₀ + V.shift j)
  lt := graftLt i₀ U.lt V.lt
  lt_irrefl := graftLt_irrefl U.lt_irrefl V.lt_irrefl
  lt_trans := fun h1 h2 => graftLt_trans i₀ U.lt V.lt U.lt_irrefl (fun _ _ _ => U.lt_trans)
    (fun _ _ _ => V.lt_trans) h1 h2
  lt_total := graftLt_total U.lt_total V.lt_total
  shift_zero_of_out_zero := fun hz p => by
    have hVz : ∀ j : J, V.inColor j = 0 := fun j => hz (Sum.inr j)
    have hVi₀ : U.inColor i₀ = 0 := by
      rw [← h]
      let _ : Fintype J := Fintype.ofFinite J
      rw [finsum_eq_sum_of_fintype]
      exact Finset.sum_eq_zero fun j _ => hVz j
    have hUz : ∀ i : I, U.inColor i = 0 := fun i => by
      by_cases hi : i = i₀
      · exact hi ▸ hVi₀
      · exact hz (Sum.inl ⟨i, hi⟩)
    rcases p with ⟨i, hi⟩ | j
    · exact U.shift_zero_of_out_zero hUz i
    · simp only [Sum.elim_inr, U.shift_zero_of_out_zero hUz i₀,
        V.shift_zero_of_out_zero hVz j, add_zero]

/-- The coloured operad of unshaded cabling tangles. -/
@[expose] noncomputable def cableUnshadedOperad : ColoredOperad.{0, 0} ℕ where
  Op I _ := CableUnshadedOp I
  inColor U := U.inColor
  outColor U := ∑ᶠ i, U.inColor i
  unit n :=
    { inColor := fun _ => n
      shift := fun _ => 0
      lt := ∅
      lt_irrefl := fun _ h => h
      lt_trans := fun h => False.elim h
      lt_total := fun a b => Or.inr (Or.inl (Subsingleton.elim a b))
      shift_zero_of_out_zero := fun _ _ => rfl }
  inColor_unit _ _ := rfl
  outColor_unit n := by
    -- Unfold `outColor (unit n)` as a `finsum` over `PUnit`.
    change ∑ᶠ _ : PUnit, n = n
    rw [finsum_eq_sum_of_fintype]
    simp
  reindex e U :=
    { inColor := U.inColor ∘ e
      shift := U.shift ∘ e
      lt := { pq | (e pq.fst, e pq.snd) ∈ U.lt }
      lt_irrefl := fun a => U.lt_irrefl (e a)
      lt_trans := fun h1 h2 => U.lt_trans h1 h2
      lt_total := fun a b => by
        rcases U.lt_total (e a) (e b) with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (e.injective h))
        · exact Or.inr (Or.inr h)
      shift_zero_of_out_zero := fun hz a =>
        U.shift_zero_of_out_zero (fun i => by simpa using hz (e.symm i)) (e a) }
  inColor_reindex _ _ _ := rfl
  outColor_reindex e U := finsum_comp_equiv e
  partialComp i₀ U V h := CableUnshadedOp.partialComp i₀ U V h
  inColor_partialComp_inl _ _ _ _ _ := rfl
  inColor_partialComp_inr _ _ _ _ _ := rfl
  outColor_partialComp i₀ U V h := finsum_graft i₀ U.inColor V.inColor h
  reindex_refl _ := rfl
  reindex_trans _ _ _ := rfl
  unit_partialComp φ := by
    apply CableUnshadedOp.ext
    · funext p
      rcases p with ⟨u, hu⟩ | j
      · exact False.elim (hu (Subsingleton.elim u PUnit.unit))
      · rfl
    · funext p
      rcases p with ⟨u, hu⟩ | j
      · exact False.elim (hu (Subsingleton.elim u PUnit.unit))
      · exact zero_add (φ.shift j)
    · ext ⟨p, q⟩
      rcases p with ⟨u, hu⟩ | j₁
      · exact False.elim (hu (Subsingleton.elim u PUnit.unit))
      · rcases q with ⟨u, hu⟩ | j₂
        · exact False.elim (hu (Subsingleton.elim u PUnit.unit))
        · rfl
  partialComp_unit θ i₀ := by
    apply CableUnshadedOp.ext
    · funext p; rcases p with ⟨i, hi⟩ | u <;> rfl
    · funext p
      rcases p with ⟨i, hi⟩ | u
      · rfl
      · exact add_zero (θ.shift i₀)
    · ext ⟨p, q⟩
      rcases p with ⟨i₁, hi₁⟩ | u₁ <;> rcases q with ⟨i₂, hi₂⟩ | u₂
      · rfl
      · rfl
      · rfl
      · exact ⟨False.elim, θ.lt_irrefl i₀⟩
  partialComp_reindex := by
    intro _ _ _ _ _ _ _ _ σ θ i₀' i₀ hσ τ φ _
    apply CableUnshadedOp.ext
    · funext p; rcases p with ⟨i', hi'⟩ | j' <;> rfl
    · funext p
      rcases p with ⟨i', hi'⟩ | j'
      · rfl
      · simp [CableUnshadedOp.partialComp, hσ]
    · ext ⟨p, q⟩
      rcases p with ⟨i₁', hi₁'⟩ | j₁' <;> rcases q with ⟨i₂', hi₂'⟩ | j₂' <;>
        simp [CableUnshadedOp.partialComp, graftLt, graftReindex, hσ]
  partialComp_assoc θ i₀ φ j₀ ψ _ _ := by
    apply CableUnshadedOp.ext
    · funext p; rcases p with ⟨⟨i, hi⟩ | j, hj⟩ | k <;> rfl
    · funext p
      rcases p with ⟨⟨i, hi⟩ | j, hj⟩ | k
      · rfl
      · rfl
      · exact add_assoc (θ.shift i₀) (φ.shift j₀) (ψ.shift k)
    · exact graftLt_assoc i₀ j₀ θ.lt φ.lt ψ.lt
  partialComp_comm := by
    intro _ _ _ _ _ _ θ i₁ i₂ hne φ₁ φ₂ _ _
    apply CableUnshadedOp.ext
    · funext p; rcases p with ⟨⟨i, hi⟩ | j₁, hj⟩ | j₂ <;> rfl
    · funext p; rcases p with ⟨⟨i, hi⟩ | j₁, hj⟩ | j₂ <;> rfl
    · exact graftLt_comm hne θ.lt φ₁.lt φ₂.lt

/-- Relabelling the input disks of a cabling tangle can change it: exchanging the two input
disks of a tangle with two identical inputs reverses their order `lt`. -/
theorem cableUnshaded_reindex_swap_ne (n : ℕ) :
    let U : cableUnshadedOperad.Op (Fin 2) :=
      { inColor := fun _ => n
        shift := fun _ => 0
        lt := { pq | pq.fst < pq.snd }
        lt_irrefl := fun i (h : i < i) => lt_irrefl i h
        lt_trans := fun {a b c} (h1 : a < b) (h2 : b < c) => lt_trans h1 h2
        lt_total := fun a b => lt_trichotomy a b
        shift_zero_of_out_zero := fun _ _ => rfl }
    cableUnshadedOperad.reindex (Equiv.swap (0 : Fin 2) 1) U ≠ U := by
  intro U heq
  have hlt := congrArg (fun V : CableUnshadedOp (Fin 2) => ((0 : Fin 2), (1 : Fin 2)) ∈ V.lt) heq
  have h01 : (0 : Fin 2) < 1 := by decide
  have h10 : (1 : Fin 2) < 0 := hlt.mpr h01
  exact (by decide : ¬ ((1 : Fin 2) < 0)) h10

/-- Composition of shaded cabling tangles: orders are spliced and rotations add. -/
@[expose] def CableShadedOp.partialComp {I J : Type} [Finite J] (i₀ : I)
    (S : CableShadedOp I) (T : CableShadedOp J)
    (h : (∑ᶠ j, T.inHalf j, T.outSign) = (S.inHalf i₀, shiftSign S.outSign (S.shift i₀))) :
    CableShadedOp (GraftIndex I i₀ J) where
  inHalf := Sum.elim (fun r => S.inHalf r.val) T.inHalf
  shift := Sum.elim (fun r => S.shift r.val) (fun j => S.shift i₀ + T.shift j)
  outSign := S.outSign
  lt := graftLt i₀ S.lt T.lt
  lt_irrefl := graftLt_irrefl S.lt_irrefl T.lt_irrefl
  lt_trans := fun h1 h2 => graftLt_trans i₀ S.lt T.lt S.lt_irrefl (fun _ _ _ => S.lt_trans)
    (fun _ _ _ => T.lt_trans) h1 h2
  lt_total := graftLt_total S.lt_total T.lt_total
  shift_zero_of_out_zero := fun hz p => by
    have hTz : ∀ j : J, T.inHalf j = 0 := fun j => hz (Sum.inr j)
    have hTi₀ : S.inHalf i₀ = 0 := by
      have hfst : ∑ᶠ j, T.inHalf j = S.inHalf i₀ := congrArg Prod.fst h
      rw [← hfst]
      let _ : Fintype J := Fintype.ofFinite J
      rw [finsum_eq_sum_of_fintype]
      exact Finset.sum_eq_zero fun j _ => hTz j
    have hSz : ∀ i : I, S.inHalf i = 0 := fun i => by
      by_cases hi : i = i₀
      · exact hi ▸ hTi₀
      · exact hz (Sum.inl ⟨i, hi⟩)
    rcases p with ⟨i, hi⟩ | j
    · exact S.shift_zero_of_out_zero hSz i
    · simp only [Sum.elim_inr, S.shift_zero_of_out_zero hSz i₀,
        T.shift_zero_of_out_zero hTz j, add_zero]

/-- The coloured operad of shaded cabling tangles. -/
@[expose] noncomputable def cableShadedOperad : ColoredOperad.{0, 0} (ℕ × Shading) where
  Op I _ := CableShadedOp I
  inColor S i := (S.inHalf i, shiftSign S.outSign (S.shift i))
  outColor S := (∑ᶠ i, S.inHalf i, S.outSign)
  unit c :=
    { inHalf := fun _ => c.fst
      shift := fun _ => 0
      outSign := c.snd
      lt := ∅
      lt_irrefl := fun _ h => h
      lt_trans := fun h => False.elim h
      lt_total := fun a b => Or.inr (Or.inl (Subsingleton.elim a b))
      shift_zero_of_out_zero := fun _ _ => rfl }
  inColor_unit c _ := Prod.ext rfl (shiftSign_zero c.snd)
  outColor_unit c :=
    Prod.ext (by
      -- Unfold the first coordinate of `outColor (unit c)` as a `finsum` over `PUnit`.
      change ∑ᶠ _ : PUnit, c.fst = c.fst
      rw [finsum_eq_sum_of_fintype]
      simp) rfl
  reindex e S :=
    { inHalf := S.inHalf ∘ e
      shift := S.shift ∘ e
      outSign := S.outSign
      lt := { pq | (e pq.fst, e pq.snd) ∈ S.lt }
      lt_irrefl := fun a => S.lt_irrefl (e a)
      lt_trans := fun h1 h2 => S.lt_trans h1 h2
      lt_total := fun a b => by
        rcases S.lt_total (e a) (e b) with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (e.injective h))
        · exact Or.inr (Or.inr h)
      shift_zero_of_out_zero := fun hz a =>
        S.shift_zero_of_out_zero (fun i => by simpa using hz (e.symm i)) (e a) }
  inColor_reindex _ _ _ := rfl
  outColor_reindex e S := Prod.ext (finsum_comp_equiv e) rfl
  partialComp i₀ S T h := CableShadedOp.partialComp i₀ S T h
  inColor_partialComp_inl _ _ _ _ _ := rfl
  inColor_partialComp_inr i₀ S T h j := by
    have hsign : T.outSign = shiftSign S.outSign (S.shift i₀) := congrArg Prod.snd h
    exact Prod.ext rfl (by
      -- Unfold `shiftSign` on the grafted slot `Sum.inr j`.
      change shiftSign S.outSign (S.shift i₀ + T.shift j) = shiftSign T.outSign (T.shift j)
      rw [← shiftSign_add, ← hsign])
  outColor_partialComp i₀ S T h :=
    Prod.ext (finsum_graft i₀ S.inHalf T.inHalf (congrArg Prod.fst h)) rfl
  reindex_refl _ := rfl
  reindex_trans _ _ _ := rfl
  unit_partialComp φ := by
    apply CableShadedOp.ext
    · funext p
      rcases p with ⟨u, hu⟩ | j
      · exact False.elim (hu (Subsingleton.elim u PUnit.unit))
      · rfl
    · funext p
      rcases p with ⟨u, hu⟩ | j
      · exact False.elim (hu (Subsingleton.elim u PUnit.unit))
      · exact zero_add (φ.shift j)
    · rfl
    · ext ⟨p, q⟩
      rcases p with ⟨u, hu⟩ | j₁
      · exact False.elim (hu (Subsingleton.elim u PUnit.unit))
      · rcases q with ⟨u, hu⟩ | j₂
        · exact False.elim (hu (Subsingleton.elim u PUnit.unit))
        · rfl
  partialComp_unit θ i₀ := by
    apply CableShadedOp.ext
    · funext p; rcases p with ⟨i, hi⟩ | u <;> rfl
    · funext p
      rcases p with ⟨i, hi⟩ | u
      · rfl
      · exact add_zero (θ.shift i₀)
    · rfl
    · ext ⟨p, q⟩
      rcases p with ⟨i₁, hi₁⟩ | u₁ <;> rcases q with ⟨i₂, hi₂⟩ | u₂
      · rfl
      · rfl
      · rfl
      · exact ⟨False.elim, θ.lt_irrefl i₀⟩
  partialComp_reindex := by
    intro _ _ _ _ _ _ _ _ σ θ i₀' i₀ hσ τ φ _
    apply CableShadedOp.ext
    · funext p; rcases p with ⟨i', hi'⟩ | j' <;> rfl
    · funext p
      rcases p with ⟨i', hi'⟩ | j'
      · rfl
      · simp [CableShadedOp.partialComp, hσ]
    · rfl
    · ext ⟨p, q⟩
      rcases p with ⟨i₁', hi₁'⟩ | j₁' <;> rcases q with ⟨i₂', hi₂'⟩ | j₂' <;>
        simp [CableShadedOp.partialComp, graftLt, graftReindex, hσ]
  partialComp_assoc θ i₀ φ j₀ ψ _ _ := by
    apply CableShadedOp.ext
    · funext p; rcases p with ⟨⟨i, hi⟩ | j, hj⟩ | k <;> rfl
    · funext p
      rcases p with ⟨⟨i, hi⟩ | j, hj⟩ | k
      · rfl
      · rfl
      · exact add_assoc (θ.shift i₀) (φ.shift j₀) (ψ.shift k)
    · rfl
    · exact graftLt_assoc i₀ j₀ θ.lt φ.lt ψ.lt
  partialComp_comm := by
    intro _ _ _ _ _ _ θ i₁ i₂ hne φ₁ φ₂ _ _
    apply CableShadedOp.ext
    · funext p; rcases p with ⟨⟨i, hi⟩ | j₁, hj⟩ | j₂ <;> rfl
    · funext p; rcases p with ⟨⟨i, hi⟩ | j₁, hj⟩ | j₂ <;> rfl
    · rfl
    · exact graftLt_comm hne θ.lt φ₁.lt φ₂.lt

/-- The `PlanarTangleSystem` of cabling tangles with rotations. -/
@[expose] noncomputable def cableTangleSystem : PlanarTangleSystem.{0} where
  unshaded := cableUnshadedOperad
  even_sum U := by
    -- Unfold `outColor U` to `finsum U.inColor` and evaluate on `[Fintype I]`.
    change Even ((∑ᶠ i, U.inColor i) + ∑ i, U.inColor i)
    rw [finsum_eq_sum_of_fintype]
    exact ⟨∑ i, U.inColor i, rfl⟩
  shaded := cableShadedOperad
  op S :=
    { inHalf := S.inHalf
      shift := S.shift
      outSign := S.outSign.flip
      lt := S.lt
      lt_irrefl := S.lt_irrefl
      lt_trans := S.lt_trans
      lt_total := S.lt_total
      shift_zero_of_out_zero := S.shift_zero_of_out_zero }
  inColor_op S i := Prod.ext rfl (shiftSign_flip S.outSign (S.shift i))
  outColor_op _ := rfl
  op_op S := by
    apply CableShadedOp.ext <;> simp
  op_unit _ := rfl
  op_reindex _ _ := rfl
  op_partialComp _ _ _ _ := rfl
  forget S :=
    { inColor := fun i => 2 * S.inHalf i
      shift := S.shift
      lt := S.lt
      lt_irrefl := S.lt_irrefl
      lt_trans := S.lt_trans
      lt_total := S.lt_total
      shift_zero_of_out_zero := fun hz =>
        S.shift_zero_of_out_zero fun i => by have := hz i; omega }
  inColor_forget _ _ := rfl
  outColor_forget {I} _ S := by
    -- Unfold both `outColor` fields to `finsum` and rewrite via `Fintype.ofFinite`.
    change ∑ᶠ i, 2 * S.inHalf i = 2 * ∑ᶠ i, S.inHalf i
    let _ : Fintype I := Fintype.ofFinite I
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  forget_op _ := rfl
  forget_unit _ := rfl
  forget_reindex _ _ := rfl
  forget_partialComp i₀ S T _ := by
    apply CableUnshadedOp.ext
    · funext p; rcases p with ⟨i, hi⟩ | j <;> rfl
    · funext p; rcases p with ⟨i, hi⟩ | j <;> rfl
    · rfl
  sh U hU :=
    { inHalf := fun i => U.inColor i / 2
      shift := U.shift
      outSign := Shading.unshaded
      lt := U.lt
      lt_irrefl := U.lt_irrefl
      lt_trans := U.lt_trans
      lt_total := U.lt_total
      shift_zero_of_out_zero := fun hz =>
        U.shift_zero_of_out_zero fun i => by
          rcases hU.right i with ⟨m, hm⟩
          dsimp only [cableUnshadedOperad] at hm
          have h0 := hz i
          omega }
  forget_sh U hU := by
    apply CableUnshadedOp.ext
    · funext i; exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (hU.right i))
    · rfl
    · rfl
  outSign_sh _ _ := rfl
  shaded_ext_of_forget hforget hsign := by
    apply CableShadedOp.ext
    · funext i
      have hi := congrArg (fun U : CableUnshadedOp _ => U.inColor i) hforget
      -- Unfold `(forget S).inColor i` as `2 * S.inHalf i`.
      change 2 * _ = 2 * _ at hi
      omega
    · funext i
      exact congrArg (fun U : CableUnshadedOp _ => U.shift i) hforget
    · exact hsign
    · exact congrArg (fun U : CableUnshadedOp _ => U.lt) hforget

/-- The one-click rotation `F` of Example 1.8 on `2 * k` strands, for `k ≥ 1`. -/
def cableOneClickRotation (k : ℕ) (hk : 1 ≤ k) : cableTangleSystem.unshaded.Op PUnit where
  inColor := fun _ => 2 * k
  shift := fun _ => 1
  lt := ∅
  lt_irrefl := fun _ h => h
  lt_trans := fun h => False.elim h
  lt_total := fun a b => Or.inr (Or.inl (Subsingleton.elim a b))
  shift_zero_of_out_zero := fun hz _ => by
    have h0 := hz PUnit.unit
    omega

lemma cableOneClickRotation_inColor (k : ℕ) (hk : 1 ≤ k) :
    cableTangleSystem.unshaded.inColor (cableOneClickRotation k hk) PUnit.unit = 2 * k := by
  rfl

lemma cableOneClickRotation_outColor (k : ℕ) (hk : 1 ≤ k) :
    cableTangleSystem.unshaded.outColor (cableOneClickRotation k hk) = 2 * k := by
  -- Unfold `outColor` of `cableOneClickRotation` as a `finsum` over `PUnit`.
  change ∑ᶠ _ : PUnit, 2 * k = 2 * k
  rw [finsum_eq_sum_of_fintype]
  simp

lemma cableOneClickRotation_shSign (k : ℕ) (hk : 1 ≤ k) :
    cableTangleSystem.inSign
      (cableTangleSystem.sh (cableOneClickRotation k hk)
        ⟨by rw [cableOneClickRotation_outColor]; exact even_two_mul k,
         fun u => by cases u; exact even_two_mul k⟩)
      PUnit.unit = Shading.shaded := by
  -- Evaluate `inSign (sh (cableOneClickRotation k hk))` via `shiftSign`.
  change shiftSign Shading.unshaded 1 = Shading.shaded
  simp [shiftSign]

/-- The action of a rotation by `r` clicks on `ℂ × ℂ`: the exchange of coordinates if `r` is odd,
and the identity if `r` is even. -/
def shiftAction (r : ℤ) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
  if r % 2 = 0 then LinearMap.id else (LinearEquiv.prodComm ℂ ℂ ℂ).toLinearMap

lemma shiftAction_zero (x : ℂ × ℂ) : shiftAction 0 x = x := by
  simp [shiftAction]

lemma shiftAction_mul (r : ℤ) (x y : ℂ × ℂ) :
    shiftAction r (x * y) = shiftAction r x * shiftAction r y := by
  unfold shiftAction
  split_ifs <;> rfl

lemma shiftAction_one (r : ℤ) : shiftAction r 1 = 1 := by
  unfold shiftAction
  split_ifs <;> rfl

lemma shiftAction_finprod {I : Type} [Finite I] (r : ℤ) (f : I → ℂ × ℂ) :
    shiftAction r (∏ᶠ i, f i) = ∏ᶠ i, shiftAction r (f i) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  refine Finset.induction_on (Finset.univ : Finset I) (by simp [shiftAction_one])
    fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha, shiftAction_mul, ih]

lemma shiftAction_add (r₁ r₂ : ℤ) (x : ℂ × ℂ) :
    shiftAction r₁ (shiftAction r₂ x) = shiftAction (r₁ + r₂) x := by
  unfold shiftAction
  have hmod : (r₁ + r₂) % 2 = (r₁ % 2 + r₂ % 2) % 2 := Int.add_emod r₁ r₂ 2
  have h1 : r₁ % 2 = 0 ∨ r₁ % 2 = 1 := Int.emod_two_eq_zero_or_one r₁
  have h2 : r₂ % 2 = 0 ∨ r₂ % 2 = 1 := Int.emod_two_eq_zero_or_one r₂
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2, hmod]

lemma prodComm_finprod {I : Type} [Finite I] (f : I → ℂ × ℂ) :
    LinearEquiv.prodComm ℂ ℂ ℂ (∏ᶠ i, f i) = ∏ᶠ i, LinearEquiv.prodComm ℂ ℂ ℂ (f i) := by
  have h := shiftAction_finprod 1 f
  simpa [shiftAction] using h

lemma prodComm_shiftAction (r : ℤ) (x : ℂ × ℂ) :
    LinearEquiv.prodComm ℂ ℂ ℂ (shiftAction r x) =
      shiftAction r (LinearEquiv.prodComm ℂ ℂ ℂ x) := by
  unfold shiftAction
  split_ifs <;> rfl

/-- The action of a shaded cabling tangle on `ℂ × ℂ`: the product of the rotated inputs. -/
noncomputable def swapZ {I : Type} [Finite I] (S : CableShadedOp I) :
    MultilinearMap (RingHom.id ℂ) (fun _ : I => ℂ × ℂ) (ℂ × ℂ) where
  toFun x := ∏ᶠ i, shiftAction (S.shift i) (x i)
  map_update_add' x i a b := by
    let _ : Fintype I := Fintype.ofFinite I
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, map_add]
    have hrest : ∀ c : ℂ × ℂ,
        (∏ j ∈ Finset.univ.erase i, shiftAction (S.shift j) (Function.update x i c j)) =
          ∏ j ∈ Finset.univ.erase i, shiftAction (S.shift j) (x j) := fun c => by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest (a + b), hrest a, hrest b, add_mul]
  map_update_smul' x i r a := by
    let _ : Fintype I := Fintype.ofFinite I
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, map_smul, RingHom.id_apply]
    have hrest : ∀ c : ℂ × ℂ,
        (∏ j ∈ Finset.univ.erase i, shiftAction (S.shift j) (Function.update x i c j)) =
          ∏ j ∈ Finset.univ.erase i, shiftAction (S.shift j) (x j) := fun c => by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest (r • a), hrest a, smul_mul_assoc]

private lemma castIndex_const {α : Type*} {a b : α} (h : a = b) (x : ℂ × ℂ) :
    LinearEquiv.castIndex ℂ (fun _ : α => ℂ × ℂ) h x = x := by
  subst h; rfl

/-- A shaded planar algebra over `cableTangleSystem`, with every box space equal to `ℂ × ℂ`;
a tangle multiplies its rotated inputs. -/
@[expose] noncomputable def swapShadedPlanarAlgebra :
    ShadedPlanarAlgebra ℂ cableTangleSystem where
  Space _ := ℂ × ℂ
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  Z {I} _ S := swapZ (I := I) S
  Z_unit c x := by
    simp only [castIndex_const]
    -- Unfold `swapZ (unit c)` as a `finprod` over `PUnit`.
    change ∏ᶠ u : PUnit, shiftAction 0 (x u) = x PUnit.unit
    rw [finprod_eq_prod_of_fintype]
    simp [shiftAction_zero]
  Z_reindex {I I'} _ _ e S x := by
    simp only [castIndex_const]
    let S' : CableShadedOp I := S
    -- Unfold both `swapZ` applications to `finprod`.
    change ∏ᶠ i', shiftAction (S'.shift (e i')) (x i') =
      ∏ᶠ i, shiftAction (S'.shift i) (x (e.symm i))
    rw [← finprod_comp_equiv e (f := fun i => shiftAction (S'.shift i) (x (e.symm i)))]
    congr 1
    funext i'
    simp
  Z_partialComp {I J} _ _ i₀ S T h x := by
    classical
    simp only [castIndex_const]
    let S' : CableShadedOp I := S
    let T' : CableShadedOp J := T
    let f : I → ℂ × ℂ := fun i =>
      if hi : i = i₀ then 1 else shiftAction (S'.shift i) (x (Sum.inl ⟨i, hi⟩))
    let g : J → ℂ × ℂ := fun j => shiftAction (S'.shift i₀ + T'.shift j) (x (Sum.inr j))
    have hlhs :
        (swapZ (cableTangleSystem.shaded.partialComp i₀ S T h)) x =
          ∏ᶠ p : GraftIndex I i₀ J, Sum.elim (fun r : { i // i ≠ i₀ } => f r.val) g p := by
      -- Unfold `swapZ` on the composite tangle as a `finprod`.
      change ∏ᶠ p, _ = _
      congr 1
      funext p
      rcases p with ⟨i, hi⟩ | j
      · simp only [Sum.elim_inl, f, hi, ↓reduceDIte]; rfl
      · rfl
    rw [hlhs, finprod_graft i₀ f g]
    -- Match the two `finprod`s pointwise over `i : I`.
    change ∏ᶠ i, _ = ∏ᶠ i, _
    congr 1
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceDIte, ↓reduceIte]
      -- Unfold `swapZ T` inside `shiftAction (S'.shift i)`.
      change ∏ᶠ j, g j =
        shiftAction (S'.shift i) (∏ᶠ j, shiftAction (T'.shift j) (x (.inr j)))
      rw [shiftAction_finprod]
      congr 1
      funext j
      exact (shiftAction_add _ _ _).symm
    · simp only [hi, ↓reduceDIte, ↓reduceIte, f]; rfl

private lemma castIndex_swapSpace {c₁ c₂ : ℕ × Shading} (h : c₁ = c₂) (x : ℂ × ℂ) :
    LinearEquiv.castIndex ℂ swapShadedPlanarAlgebra.Space h x = x := by
  subst h; rfl

/-- The symmetric self-duality of `swapShadedPlanarAlgebra` exchanging the coordinates,
`(a, b) ↦ (b, a)`. -/
noncomputable def swapSymSelfDuality :
    SymmetricSelfDuality swapShadedPlanarAlgebra where
  toLinearEquiv _ := LinearEquiv.prodComm ℂ ℂ ℂ
  map_Z {I} _ S x := by
    let S' : CableShadedOp I := S
    refine Eq.trans ?_ (castIndex_swapSpace _ _).symm
    -- Unfold `swapShadedPlanarAlgebra.Z` on `S` and `op S` as `finprod`s.
    change LinearEquiv.prodComm ℂ ℂ ℂ (∏ᶠ i, shiftAction (S'.shift i) (x i)) =
      ∏ᶠ i, shiftAction (S'.shift i)
        (LinearEquiv.castIndex ℂ swapShadedPlanarAlgebra.Space _
          (LinearEquiv.prodComm ℂ ℂ ℂ (x i)))
    rw [prodComm_finprod]
    congr 1
    funext i
    exact (prodComm_shiftAction (S'.shift i) (x i)).trans
      (congrArg (shiftAction (S'.shift i)) (castIndex_swapSpace _ _).symm)
  involutive n s x := by
    cases s <;> rfl

/-- The identity, as a symmetric self-duality of `swapShadedPlanarAlgebra`. In its lift the
one-click rotation acts by exchanging the coordinates. -/
noncomputable def idSymSelfDuality :
    SymmetricSelfDuality swapShadedPlanarAlgebra where
  toLinearEquiv _ := LinearEquiv.refl ℂ (ℂ × ℂ)
  map_Z {I} _ S x := by
    let S' : CableShadedOp I := S
    refine Eq.trans ?_ (castIndex_swapSpace _ _).symm
    -- Unfold `swapShadedPlanarAlgebra.Z` on `S` and `op S` as `finprod`s.
    change LinearEquiv.refl ℂ (ℂ × ℂ) (∏ᶠ i, shiftAction (S'.shift i) (x i)) =
      ∏ᶠ i, shiftAction (S'.shift i)
        (LinearEquiv.castIndex ℂ swapShadedPlanarAlgebra.Space _
          (LinearEquiv.refl ℂ (ℂ × ℂ) (x i)))
    simp only [LinearEquiv.refl_apply]
    congr 1
    funext i
    refine congrArg (shiftAction (S'.shift i)) ?_
    rw [castIndex_swapSpace]
    rfl
  involutive n s x := by
    cases s <;> rfl

/-- **Theorem A and Example 1.8 are not vacuous.** The symmetric self-duality
`swapSymSelfDuality` of `swapShadedPlanarAlgebra` has `Φ_+ ≠ id`, and Theorem A applies to it: its
lift is supported in even degrees and re-shades to `swapShadedPlanarAlgebra`. In the lift of
`idSymSelfDuality`, the one-click rotation `F` of Example 1.8 on `2 * k` strands, `k ≥ 1`, acts
on `Q_{2k} = ℂ × ℂ` by `(1, 0) ↦ (0, 1)`. -/
theorem theorem_A_and_example_1_8_nonvacuous (k : ℕ) (hk : 1 ≤ k) :
    swapSymSelfDuality.phiPlus k (1, 0) = (0, 1) ∧
    swapSymSelfDuality.phiPlus k (1, 0) ≠ (1, 0) ∧
    swapSymSelfDuality.lift.IsEvenSupported ∧
    Nonempty (ShadedPlanarAlgebra.Iso swapSymSelfDuality.lift.reShade swapShadedPlanarAlgebra) ∧
    SymmetricSelfDuality.liftSpaceTwoMulEquiv swapShadedPlanarAlgebra k
      (idSymSelfDuality.lift.unaryMap (cableOneClickRotation k hk)
        (cableOneClickRotation_inColor k hk) (cableOneClickRotation_outColor k hk)
        ((SymmetricSelfDuality.liftSpaceTwoMulEquiv swapShadedPlanarAlgebra k).symm (1, 0))) =
      (0, 1) := by
  refine ⟨rfl, ?_, swapSymSelfDuality.lift_isEvenSupported,
    ⟨swapSymSelfDuality.reShadeLiftIso⟩, ?_⟩
  · intro h
    have h1 : (0 : ℂ) = 1 := congrArg Prod.fst h
    exact zero_ne_one h1
  · have hex := example_1_8 swapShadedPlanarAlgebra idSymSelfDuality k
      (cableOneClickRotation k hk)
      (cableOneClickRotation_inColor k hk) (cableOneClickRotation_outColor k hk)
      (cableOneClickRotation_shSign k hk)
    refine (hex.left (1, 0)).trans ?_
    rw [ColoredOperad.Algebra.unaryMap_apply]
    refine (castIndex_swapSpace _ _).trans ?_
    -- Evaluate `swapZ` on the 1-click rotation tangle `sh (cableOneClickRotation k hk)`.
    change ∏ᶠ _ : PUnit,
      shiftAction 1 (LinearEquiv.castIndex ℂ swapShadedPlanarAlgebra.Space _
        (idSymSelfDuality.phiPlus k (1, 0))) = (0, 1)
    rw [finprod_eq_prod_of_fintype]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton]
    refine (congrArg (shiftAction 1) (castIndex_swapSpace _ _)).trans ?_
    -- Evaluate `idSymSelfDuality.phiPlus k (1, 0) = (1, 0)` under `shiftAction 1`.
    change shiftAction 1 (1, 0) = (0, 1)
    simp [shiftAction]

end

end Papers.arxiv_1709_05023
