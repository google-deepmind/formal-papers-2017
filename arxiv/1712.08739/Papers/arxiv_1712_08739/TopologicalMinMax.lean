module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Goubault-Larrecq, Maurice Pouzet, "A
   few characterizations of topological spaces with no infinite discrete subspace",
   arXiv:1712.08739v6, https://arxiv.org/abs/1712.08739. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.Topology.Separation.Hausdorff
public import «Papers».arxiv_1712_08739.MainTheorem
public import «Papers».arxiv_1712_08739.Posets

import Mathlib.Data.Fintype.Card
import Mathlib.Order.Zorn

/-!
# Topological Min-Max Theorem and Relative Hausdorffness (Sec. 3.5)

This module formalizes Remark 12 and Proposition 13 of Goubault-Larrecq and Pouzet
(`arXiv:1712.08739v6`), Section 3.5:

1. **Relative Hausdorffness and Remark 12 (`\label{rem:relH}`)**:
   - `IsRelativelyHausdorff`, `isRelativelyHausdorff_univ_iff_t2Space`,
     `isRelativelyHausdorff_withUpperSet_iff_isUpIndependent`, `IsRelativelyHausdorff.t2Space`.
   - The adjoined-top construction `AdjoinTop X` (`X^⊤`), showing that `X` embeds as a Hausdorff
     subspace of `AdjoinTop X` which is relatively Hausdorff in `AdjoinTop X` if and only if
     `Subsingleton X` (`remark12_hausdorff_not_relativelyHausdorff`).
2. **Hyperconnectedness and Proposition 13 (`\label{prop:ET:top}`, Min-max)**:
   - `IsHyperconnected`, `isHyperconnected_iff_irreducibleSpace`,
     `isHyperconnected_iff_isIrreducible`, and `NoInfiniteRelativelyHausdorff`.
   - Observations 1–8 (`exists_pairwiseDisjoint_open_of_isRelativelyHausdorff`,
     `exists_isRelativelyHausdorff_of_pairwiseDisjoint_open`, `IsIrreducible.isHyperconnected`,
     `IsHyperconnected.isIrreducible_closure`, `exists_isHyperconnected_isOpen_subset`,
     `exists_maximal_sieve_and_minimal_cover`,
     `IsMinimalIrreducibleClosedCover.eq_of_isMinimalIrreducibleClosedCover`,
     `exists_isRelativelyHausdorff_of_isMinimalIrreducibleClosedCover`).
   - `topological_minmax`: if `NoInfiniteRelativelyHausdorff X`, then cardinalities of relatively
     Hausdorff subsets are bounded above and the four min-max quantities `(a)`–`(d)` exist and are
     equal.
   - `erdos_tarski_minmax_of_topological_minmax`: deduction of Remark 11 (`\label{rem:ET}`) from
     Proposition 13 on `Topology.WithUpperSet P`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_1712_08739

public section

open Set Topology TopologicalSpace

/-! ### Relative Hausdorffness and Remark 12 (`\label{rem:relH}`) -/

section RelativeHausdorff

/-- A subset `L` of a topological space `X` is *relatively Hausdorff* (in `X`) if any two distinct
points of `L` admit disjoint open neighborhoods in the ambient space `X`. -/
def IsRelativelyHausdorff {X : Type*} [TopologicalSpace X] (L : Set X) : Prop :=
  L.Pairwise fun x y ↦ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V

/-- Unfolding lemma for `IsRelativelyHausdorff`. -/
theorem isRelativelyHausdorff_def {X : Type*} [TopologicalSpace X] (L : Set X) :
    IsRelativelyHausdorff L ↔
      L.Pairwise fun x y ↦ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V :=
  Iff.rfl

@[simp]
theorem isRelativelyHausdorff_empty {X : Type*} [TopologicalSpace X] :
    IsRelativelyHausdorff (∅ : Set X) := by
  intro x hx
  exact False.elim hx

theorem IsRelativelyHausdorff.mono {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hB : IsRelativelyHausdorff B) (hAB : A ⊆ B) : IsRelativelyHausdorff A :=
  Set.Pairwise.mono hAB hB

/-- `Set.univ` is relatively Hausdorff in `X` if and only if `X` is Hausdorff (`T2Space X`). -/
theorem isRelativelyHausdorff_univ_iff_t2Space (X : Type*) [TopologicalSpace X] :
    IsRelativelyHausdorff (Set.univ : Set X) ↔ T2Space X := by
  rw [t2Space_iff, isRelativelyHausdorff_def]
  constructor
  · intro h x y hne
    exact h (mem_univ x) (mem_univ y) hne
  · intro h x _ y _ hne
    exact h hne

/-- First sentence of Remark 12 (`\label{rem:relH}`): every relatively Hausdorff subset `L` of a
topological space `X` is Hausdorff in the subspace topology. -/
theorem IsRelativelyHausdorff.t2Space {X : Type*} [TopologicalSpace X] {L : Set X}
    (hL : IsRelativelyHausdorff L) : T2Space L := by
  rw [t2Space_iff]
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (Subtype.ext h)
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := hL hx hy hxy
  refine ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V,
    hUo.preimage continuous_subtype_val, hVo.preimage continuous_subtype_val, hxU, hyV, ?_⟩
  exact hUV.preimage Subtype.val

/-- In a poset `P` with its Alexandroff topology `Topology.WithUpperSet P`, a subset `L` is
relatively Hausdorff if and only if its underlying set in `P` is up-independent (Section 3.5). -/
theorem isRelativelyHausdorff_withUpperSet_iff_isUpIndependent {P : Type*} [PartialOrder P]
    (L : Set (Topology.WithUpperSet P)) :
    IsRelativelyHausdorff L ↔ IsUpIndependent (Topology.WithUpperSet.toUpperSet ⁻¹' L) := by
  constructor
  · intro hL
    rw [isUpIndependent_def]
    intro x hx y hy hxy ⟨z, hxz, hyz⟩
    have hne : Topology.WithUpperSet.toUpperSet x ≠ Topology.WithUpperSet.toUpperSet y :=
      fun heq ↦ hxy (Topology.WithUpperSet.toUpperSet.injective heq)
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := hL hx hy hne
    have hUup : IsUpperSet U := Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hUo
    have hVup : IsUpperSet V := Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hVo
    have hzU : Topology.WithUpperSet.toUpperSet z ∈ U :=
      hUup (Topology.WithUpperSet.toUpperSet_le_iff.mpr hxz) hxU
    have hzV : Topology.WithUpperSet.toUpperSet z ∈ V :=
      hVup (Topology.WithUpperSet.toUpperSet_le_iff.mpr hyz) hyV
    exact disjoint_left.mp hUV hzU hzV
  · intro hup a ha b hb hab
    rw [isUpIndependent_def] at hup
    refine ⟨Set.Ici a, Set.Ici b,
      Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici a),
      Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici b),
      le_rfl, le_rfl, ?_⟩
    rw [disjoint_left]
    intro c hac hbc
    have hne : Topology.WithUpperSet.ofUpperSet a ≠ Topology.WithUpperSet.ofUpperSet b :=
      fun heq ↦ hab (Topology.WithUpperSet.ofUpperSet.injective heq)
    exact hup (by simpa using ha) (by simpa using hb) hne
      ⟨Topology.WithUpperSet.ofUpperSet c,
        Topology.WithUpperSet.ofUpperSet_le_iff.mpr hac,
        Topology.WithUpperSet.ofUpperSet_le_iff.mpr hbc⟩

/-- Remark 12 (`\label{rem:relH}`) construction `X^⊤`: adjoin a new point `top` to a type `X`. -/
inductive AdjoinTop (X : Type*) : Type _
  | /-- Embedding of an element of `X`. -/ of (x : X)
  | /-- The adjoined top point `⊤`. -/ top

namespace AdjoinTop

theorem of_injective {X : Type*} : Function.Injective (AdjoinTop.of : X → AdjoinTop X) :=
  fun _ _ h ↦ by cases h; rfl

theorem of_ne_top {X : Type*} (x : X) : AdjoinTop.of x ≠ AdjoinTop.top :=
  fun h ↦ by cases h

theorem top_notMem_range_of {X : Type*} :
    AdjoinTop.top ∉ Set.range (AdjoinTop.of : X → AdjoinTop X) := by
  rintro ⟨x, hx⟩
  exact of_ne_top x hx

end AdjoinTop

/-- The topology on `AdjoinTop X` (`X^⊤`, Remark 12 `\label{rem:relH}`): the open sets are `∅`
together with all sets of the form `(AdjoinTop.of '' U) ∪ {AdjoinTop.top}` for `U` open in `X`. -/
instance instTopologicalSpaceAdjoinTop (X : Type*) [TopologicalSpace X] :
    TopologicalSpace (AdjoinTop X) where
  IsOpen W := W = ∅ ∨ ∃ U : Set X, IsOpen U ∧ W = (AdjoinTop.of '' U) ∪ {AdjoinTop.top}
  isOpen_univ := Or.inr ⟨Set.univ, isOpen_univ, by
    ext z
    cases z with
    | of x => simp
    | top => simp⟩
  isOpen_inter W₁ W₂ h₁ h₂ := by
    rcases h₁ with rfl | ⟨U₁, hU₁, rfl⟩
    · exact Or.inl (empty_inter W₂)
    · rcases h₂ with rfl | ⟨U₂, hU₂, rfl⟩
      · exact Or.inl (inter_empty _)
      · refine Or.inr ⟨U₁ ∩ U₂, hU₁.inter hU₂, ?_⟩
        ext z
        cases z with
        | of x => simp [AdjoinTop.of_injective.eq_iff, AdjoinTop.of_ne_top]
        | top => simp [AdjoinTop.of_ne_top]
  isOpen_sUnion ℱ hℱ := by
    by_cases hall : ∀ W ∈ ℱ, W = ∅
    · left
      ext z
      simp only [mem_sUnion, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro W hW hzW
      rw [hall W hW] at hzW
      exact hzW
    · push Not at hall
      obtain ⟨W₀, hW₀ℱ, hW₀ne⟩ := hall
      have htop_mem : AdjoinTop.top ∈ ⋃₀ ℱ := by
        rcases hℱ W₀ hW₀ℱ with h0 | ⟨_, _, hW₀eq⟩
        · exact False.elim (hW₀ne.ne_empty h0)
        · exact mem_sUnion.mpr ⟨W₀, hW₀ℱ, hW₀eq.symm ▸ Or.inr rfl⟩
      refine Or.inr ⟨AdjoinTop.of ⁻¹' (⋃₀ ℱ), ?_, ?_⟩
      · rw [preimage_sUnion]
        refine isOpen_biUnion fun W hW ↦ ?_
        rcases hℱ W hW with rfl | ⟨U, hU, rfl⟩
        · simp
        · convert hU
          ext x
          simp [AdjoinTop.of_injective.eq_iff, AdjoinTop.of_ne_top]
      · ext z
        cases z with
        | of x => simp [AdjoinTop.of_injective.eq_iff, AdjoinTop.of_ne_top]
        | top => simp [htop_mem, AdjoinTop.of_ne_top]

theorem isOpen_adjoinTop_iff {X : Type*} [TopologicalSpace X] (W : Set (AdjoinTop X)) :
    IsOpen W ↔ W = ∅ ∨ ∃ U : Set X, IsOpen U ∧ W = (AdjoinTop.of '' U) ∪ {AdjoinTop.top} :=
  Iff.rfl

/-- `AdjoinTop.of : X → AdjoinTop X` is a topological embedding. -/
theorem isEmbedding_adjoinTop_of (X : Type*) [TopologicalSpace X] :
    Topology.IsEmbedding (AdjoinTop.of : X → AdjoinTop X) := by
  refine ⟨⟨?_⟩, AdjoinTop.of_injective⟩
  ext U
  rw [isOpen_induced_iff]
  constructor
  · intro hU
    refine ⟨(AdjoinTop.of '' U) ∪ {AdjoinTop.top}, Or.inr ⟨U, hU, rfl⟩, ?_⟩
    ext x
    simp [AdjoinTop.of_injective.eq_iff, AdjoinTop.of_ne_top]
  · rintro ⟨W, hW, rfl⟩
    rcases (isOpen_adjoinTop_iff W).mp hW with rfl | ⟨V, hV, rfl⟩
    · simp
    · convert hV
      ext x
      simp [AdjoinTop.of_injective.eq_iff, AdjoinTop.of_ne_top]

/-- In Remark 12 (`\label{rem:relH}`), if `X` is Hausdorff then `Set.range AdjoinTop.of` is
Hausdorff in the subspace topology inherited from `AdjoinTop X`. -/
theorem t2Space_range_adjoinTop_of (X : Type*) [TopologicalSpace X] [T2Space X] :
    T2Space (Set.range (AdjoinTop.of : X → AdjoinTop X)) := by
  let e : X ≃ₜ Set.range (AdjoinTop.of : X → AdjoinTop X) :=
    (isEmbedding_adjoinTop_of X).toHomeomorph
  exact e.symm.isEmbedding.t2Space

/-- In Remark 12 (`\label{rem:relH}`), `Set.range AdjoinTop.of` is relatively Hausdorff in
`AdjoinTop X` if and only if `Subsingleton X` (`X` has at most one element). -/
theorem isRelativelyHausdorff_range_adjoinTop_of_iff (X : Type*) [TopologicalSpace X] :
    IsRelativelyHausdorff (Set.range (AdjoinTop.of : X → AdjoinTop X)) ↔ Subsingleton X := by
  constructor
  · intro hrh
    refine ⟨fun x y ↦ ?_⟩
    by_contra hxy
    have hne : AdjoinTop.of x ≠ AdjoinTop.of y := fun h ↦ hxy (AdjoinTop.of_injective h)
    obtain ⟨W₁, W₂, hW₁, hW₂, hxW₁, hyW₂, hdisj⟩ :=
      hrh (mem_range_self x) (mem_range_self y) hne
    have htop₁ : AdjoinTop.top ∈ W₁ := by
      rcases (isOpen_adjoinTop_iff W₁).mp hW₁ with rfl | ⟨_, _, rfl⟩
      · exact False.elim hxW₁
      · exact Or.inr rfl
    have htop₂ : AdjoinTop.top ∈ W₂ := by
      rcases (isOpen_adjoinTop_iff W₂).mp hW₂ with rfl | ⟨_, _, rfl⟩
      · exact False.elim hyW₂
      · exact Or.inr rfl
    exact disjoint_left.mp hdisj htop₁ htop₂
  · intro hsub
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    exact False.elim (hne (congrArg AdjoinTop.of (Subsingleton.elim x y)))

/-- Remark 12 (`\label{rem:relH}`): for any Hausdorff space `X` with at least two points
(`[Nontrivial X]`), `Set.range AdjoinTop.of` is Hausdorff in the subspace topology from
`AdjoinTop X`, yet is not relatively Hausdorff in `AdjoinTop X`. -/
theorem remark12_hausdorff_not_relativelyHausdorff (X : Type*) [TopologicalSpace X]
    [T2Space X] [Nontrivial X] :
    T2Space (Set.range (AdjoinTop.of : X → AdjoinTop X)) ∧
      ¬ IsRelativelyHausdorff (Set.range (AdjoinTop.of : X → AdjoinTop X)) := by
  refine ⟨t2Space_range_adjoinTop_of X, fun hrh ↦ ?_⟩
  have hsub : Subsingleton X := (isRelativelyHausdorff_range_adjoinTop_of_iff X).mp hrh
  exact not_subsingleton X hsub

end RelativeHausdorff

/-! ### Hyperconnected Subspaces and Proposition 13 (`\label{prop:ET:top}`, Min-max) -/

section TopologicalMinMax

/-- A subspace `S` of a topological space `X` is *hyperconnected* if it is nonempty and any two
nonempty open subsets of `S` (in the subspace topology) intersect. -/
def IsHyperconnected {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  S.Nonempty ∧
    ∀ U V : Set S, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty → (U ∩ V).Nonempty

/-- Unfolding lemma for `IsHyperconnected`. -/
theorem isHyperconnected_def {X : Type*} [TopologicalSpace X] (S : Set X) :
    IsHyperconnected S ↔
      S.Nonempty ∧
        ∀ U V : Set S, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty → (U ∩ V).Nonempty :=
  Iff.rfl

/-- `IsHyperconnected S` is equivalent to `IrreducibleSpace S`. -/
theorem isHyperconnected_iff_irreducibleSpace {X : Type*} [TopologicalSpace X] (S : Set X) :
    IsHyperconnected S ↔ IrreducibleSpace S := by
  constructor
  · rintro ⟨hSne, hpair⟩
    exact
      { isPreirreducible_univ := fun U V hU hV ⟨x, _, hxU⟩ ⟨y, _, hyV⟩ ↦
          let ⟨z, hzU, hzV⟩ := hpair U V hU hV ⟨x, hxU⟩ ⟨y, hyV⟩
          ⟨z, trivial, hzU, hzV⟩
        toNonempty := hSne.to_subtype }
  · intro hIrr
    exact ⟨Set.nonempty_coe_sort.mp hIrr.toNonempty,
      fun _ _ hU hV hUne hVne ↦ nonempty_preirreducible_inter hU hV hUne hVne⟩

/-- `IsHyperconnected S` is equivalent to Mathlib's `IsIrreducible S`. -/
theorem isHyperconnected_iff_isIrreducible {X : Type*} [TopologicalSpace X] (S : Set X) :
    IsHyperconnected S ↔ IsIrreducible S :=
  (isHyperconnected_iff_irreducibleSpace S).trans isIrreducible_iff_irreducibleSpace.symm

/-- In `Topology.WithUpperSet P`, a subspace `Q` is hyperconnected in the induced topology if and
only if its underlying set in `P` is nonempty and up-directed (`DirectedOn (· ≤ ·)`). -/
theorem isHyperconnected_withUpperSet_iff_nonempty_directedOn {P : Type*} [PartialOrder P]
    (Q : Set (Topology.WithUpperSet P)) :
    IsHyperconnected Q ↔
      (Topology.WithUpperSet.toUpperSet ⁻¹' Q).Nonempty ∧
        DirectedOn (· ≤ ·) (Topology.WithUpperSet.toUpperSet ⁻¹' Q) :=
  (isHyperconnected_iff_isIrreducible Q).trans (isIrreducible_withUpperSet_iff_directed Q)

/-- Hypothesis of Proposition 13 (`\label{prop:ET:top}`): `X` has no infinite relatively Hausdorff
subset. -/
def NoInfiniteRelativelyHausdorff (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ L : Set X, IsRelativelyHausdorff L → L.Finite

/-- Unfolding lemma for `NoInfiniteRelativelyHausdorff`. -/
theorem noInfiniteRelativelyHausdorff_def (X : Type*) [TopologicalSpace X] :
    NoInfiniteRelativelyHausdorff X ↔ ∀ L : Set X, IsRelativelyHausdorff L → L.Finite :=
  Iff.rfl

/-- Observation 1 of Proposition 13 (`\label{prop:ET:top}`): given a finite relatively Hausdorff
subset `s : Finset X`, there exist `s.card` pairwise disjoint nonempty open subsets of `X`. -/
theorem exists_pairwiseDisjoint_open_of_isRelativelyHausdorff {X : Type*} [TopologicalSpace X]
    {s : Finset X} (hs : IsRelativelyHausdorff (s : Set X)) :
    ∃ 𝒰 : Finset (Set X),
      (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) ∧ (𝒰 : Set (Set X)).PairwiseDisjoint id ∧
      𝒰.card = s.card := by
  classical
  have hsep : ∀ x y : X, x ∈ s → y ∈ s → x ≠ y →
      ∃ p : Set X × Set X, IsOpen p.1 ∧ IsOpen p.2 ∧ x ∈ p.1 ∧ y ∈ p.2 ∧ Disjoint p.1 p.2 := by
    intro x y hx hy hne
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := hs hx hy hne
    exact ⟨⟨U, V⟩, hUo, hVo, hxU, hyV, hUV⟩
  let sepU : X → X → Set X := fun x y ↦
    if h : x ∈ s ∧ y ∈ s ∧ x ≠ y then (hsep x y h.1 h.2.1 h.2.2).choose.1 else Set.univ
  let sepV : X → X → Set X := fun x y ↦
    if h : x ∈ s ∧ y ∈ s ∧ x ≠ y then (hsep x y h.1 h.2.1 h.2.2).choose.2 else Set.univ
  let W : X → Set X := fun x ↦ ⋂ y ∈ s.erase x, (sepU x y ∩ sepV y x)
  have hW_open : ∀ x ∈ s, IsOpen (W x) := by
    intro x hx
    refine (s.erase x).finite_toSet.isOpen_biInter fun y hy ↦ ?_
    obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
    have h1 : IsOpen (sepU x y) := by
      dsimp only [sepU]
      split_ifs with hcond
      · exact (hsep x y hx hys hyx.symm).choose_spec.1
      · exact False.elim (hcond ⟨hx, hys, hyx.symm⟩)
    have h2 : IsOpen (sepV y x) := by
      dsimp only [sepV]
      split_ifs with hcond
      · exact (hsep y x hys hx hyx).choose_spec.2.1
      · exact False.elim (hcond ⟨hys, hx, hyx⟩)
    exact h1.inter h2
  have hW_mem : ∀ x ∈ s, x ∈ W x := by
    intro x hx
    refine mem_iInter₂.mpr fun y hy ↦ ?_
    obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
    refine ⟨?_, ?_⟩
    · dsimp only [sepU]
      split_ifs with hcond
      · exact (hsep x y hx hys hyx.symm).choose_spec.2.2.1
      · exact False.elim (hcond ⟨hx, hys, hyx.symm⟩)
    · dsimp only [sepV]
      split_ifs with hcond
      · exact (hsep y x hys hx hyx).choose_spec.2.2.2.1
      · exact False.elim (hcond ⟨hys, hx, hyx⟩)
  have hW_disj : ∀ {x y : X}, x ∈ s → y ∈ s → x ≠ y → Disjoint (W x) (W y) := by
    intro x y hx hy hxy
    rw [disjoint_left]
    intro z hzx hzy
    have hz1 : z ∈ sepU x y :=
      (mem_iInter₂.mp hzx y (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)).1
    have hz2 : z ∈ sepV x y :=
      (mem_iInter₂.mp hzy x (Finset.mem_erase.mpr ⟨hxy, hx⟩)).2
    dsimp only [sepU, sepV] at hz1 hz2
    split_ifs at hz1 hz2 with hcond
    · exact disjoint_left.mp (hsep x y hx hy hxy).choose_spec.2.2.2.2 hz1 hz2
    · exact False.elim (hcond ⟨hx, hy, hxy⟩)
  have hW_inj : Set.InjOn W (s : Set X) := by
    intro x hx y hy hxy
    by_contra hne
    exact disjoint_left.mp (hW_disj hx hy hne) (hW_mem x hx) (hxy ▸ hW_mem x hx)
  refine ⟨s.image W, ?_, ?_, Finset.card_image_of_injOn hW_inj⟩
  · intro U hU
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨hW_open x hx, ⟨x, hW_mem x hx⟩⟩
  · intro U hU V hV hne
    rw [Finset.mem_coe, Finset.mem_image] at hU hV
    obtain ⟨x, hx, rfl⟩ := hU
    obtain ⟨y, hy, rfl⟩ := hV
    exact hW_disj hx hy (fun h ↦ hne (congrArg W h))

/-- Observation 2 of Proposition 13 (`\label{prop:ET:top}`): given `𝒰 : Finset (Set X)` of
pairwise disjoint nonempty open subsets of `X`, picking one point from each yields a relatively
Hausdorff subset of cardinality `𝒰.card`. -/
theorem exists_isRelativelyHausdorff_of_pairwiseDisjoint_open {X : Type*} [TopologicalSpace X]
    {𝒰 : Finset (Set X)} (h𝒰 : ∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty)
    (hdisj : (𝒰 : Set (Set X)).PairwiseDisjoint id) :
    ∃ s : Finset X, IsRelativelyHausdorff (s : Set X) ∧ s.card = 𝒰.card := by
  classical
  let pt : { U : Set X // U ∈ 𝒰 } → X := fun U ↦ (h𝒰 U.1 U.2).2.choose
  have hpt_mem : ∀ U : { U : Set X // U ∈ 𝒰 }, pt U ∈ U.1 := fun U ↦ (h𝒰 U.1 U.2).2.choose_spec
  have hpt_inj : Function.Injective pt := by
    intro U V hUV
    by_contra hne
    have hne' : U.1 ≠ V.1 := fun h ↦ hne (Subtype.ext h)
    exact disjoint_left.mp (hdisj U.2 V.2 hne') (hpt_mem U) (hUV ▸ hpt_mem V)
  refine ⟨𝒰.attach.image pt, ?_, ?_⟩
  · rintro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨U, -, rfl⟩ := hx
    obtain ⟨V, -, rfl⟩ := hy
    have hUV : U.1 ≠ V.1 := fun h ↦ hne (congrArg pt (Subtype.ext h))
    exact ⟨U.1, V.1, (h𝒰 U.1 U.2).1, (h𝒰 V.1 V.2).1, hpt_mem U, hpt_mem V, hdisj U.2 V.2 hUV⟩
  · rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_attach]

/-- A topological space is *semi-irreducible* (A.H. Stone, Section 3.1) if every collection of
pairwise disjoint nonempty open subsets is finite. -/
def IsSemiIrreducible (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → 𝒰.PairwiseDisjoint id → 𝒰.Finite

/-- Infinite counterpart of Observation 2: under `NoInfiniteRelativelyHausdorff X`, every family
of pairwise disjoint nonempty open subsets of `X` is finite (`IsSemiIrreducible X`). -/
theorem finite_of_pairwiseDisjoint_open_of_noInfiniteRelativelyHausdorff {X : Type*}
    [TopologicalSpace X] (hX : NoInfiniteRelativelyHausdorff X) {𝒮 : Set (Set X)}
    (h𝒮 : ∀ U ∈ 𝒮, IsOpen U ∧ U.Nonempty) (hdisj : 𝒮.PairwiseDisjoint id) :
    𝒮.Finite := by
  let pt : 𝒮 → X := fun U ↦ (h𝒮 U.1 U.2).2.choose
  have hpt_mem : ∀ U : 𝒮, pt U ∈ U.1 := fun U ↦ (h𝒮 U.1 U.2).2.choose_spec
  have hpt_inj : Function.Injective pt := by
    intro U V hUV
    by_contra hne
    have hne' : U.1 ≠ V.1 := fun h ↦ hne (Subtype.ext h)
    exact disjoint_left.mp (hdisj U.2 V.2 hne') (hpt_mem U) (hUV ▸ hpt_mem V)
  have hrh : IsRelativelyHausdorff (Set.range pt) := by
    rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩ hne
    have hUV : U.1 ≠ V.1 := fun h ↦ hne (congrArg pt (Subtype.ext h))
    exact ⟨U.1, V.1, (h𝒮 U.1 U.2).1, (h𝒮 V.1 V.2).1, hpt_mem U, hpt_mem V, hdisj U.2 V.2 hUV⟩
  have hfin : (Set.range pt).Finite := hX _ hrh
  let _ : Finite (Set.range pt) := hfin.to_subtype
  let _ : Finite 𝒮 :=
    Finite.of_injective (fun U : 𝒮 ↦ (⟨pt U, mem_range_self U⟩ : Set.range pt))
      (fun U V h ↦ hpt_inj (congrArg Subtype.val h))
  exact Set.finite_coe_iff.mp inferInstance

/-- Observation 3 of Proposition 13 (`\label{prop:ET:top}`): every irreducible (closed) subset of
`X` is hyperconnected. -/
theorem IsIrreducible.isHyperconnected {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsIrreducible C) : IsHyperconnected C :=
  (isHyperconnected_iff_isIrreducible C).mpr hC

/-- Observation 4 of Proposition 13 (`\label{prop:ET:top}`): the closure of every hyperconnected
subspace is irreducible closed. -/
theorem IsHyperconnected.isIrreducible_closure {X : Type*} [TopologicalSpace X] {H : Set X}
    (hH : IsHyperconnected H) : IsClosed (closure H) ∧ IsIrreducible (closure H) :=
  ⟨isClosed_closure, ((isHyperconnected_iff_isIrreducible H).mp hH).closure⟩

private theorem exists_isHyperconnected_isOpen_subset_of_isSemiIrreducible {X : Type*}
    [TopologicalSpace X] (hX : IsSemiIrreducible X) {U : Set X} (hUo : IsOpen U)
    (hUne : U.Nonempty) :
    ∃ V : Set X, IsOpen V ∧ IsHyperconnected V ∧ V ⊆ U := by
  by_contra! hbad0
  let IsBad : Set X → Prop := fun V ↦
    IsOpen V ∧ V.Nonempty ∧ ∀ W : Set X, IsOpen W → W ⊆ V → ¬ IsHyperconnected W
  have hUbad : IsBad U := ⟨hUo, hUne, fun W hWo hWU hWhyp ↦ hbad0 W hWo hWhyp hWU⟩
  have hsplit : ∀ V : { W : Set X // IsBad W },
      ∃ p : { W : Set X // IsBad W } × { W : Set X // IsBad W },
        p.1.1 ⊆ V.1 ∧ p.2.1 ⊆ V.1 ∧ Disjoint p.1.1 p.2.1 := by
    rintro ⟨V, hVo, hVne, hVno⟩
    have hnot_hyp : ¬ IsHyperconnected V := hVno V hVo Subset.rfl
    rw [isHyperconnected_def] at hnot_hyp
    push Not at hnot_hyp
    obtain ⟨W₁, W₂, hW₁o, hW₂o, hW₁ne, hW₂ne, hemp⟩ := hnot_hyp hVne
    obtain ⟨U₁, hU₁o, rfl⟩ := isOpen_induced_iff.mp hW₁o
    obtain ⟨U₂, hU₂o, rfl⟩ := isOpen_induced_iff.mp hW₂o
    let V₁ : Set X := V ∩ U₁
    let V₂ : Set X := V ∩ U₂
    have hV₁o : IsOpen V₁ := hVo.inter hU₁o
    have hV₂o : IsOpen V₂ := hVo.inter hU₂o
    have hV₁ne : V₁.Nonempty := by
      obtain ⟨⟨x, hxV⟩, hxU₁⟩ := hW₁ne
      exact ⟨x, hxV, hxU₁⟩
    have hV₂ne : V₂.Nonempty := by
      obtain ⟨⟨x, hxV⟩, hxU₂⟩ := hW₂ne
      exact ⟨x, hxV, hxU₂⟩
    have hV₁bad : IsBad V₁ :=
      ⟨hV₁o, hV₁ne, fun W hWo hWV₁ ↦ hVno W hWo (hWV₁.trans inter_subset_left)⟩
    have hV₂bad : IsBad V₂ :=
      ⟨hV₂o, hV₂ne, fun W hWo hWV₂ ↦ hVno W hWo (hWV₂.trans inter_subset_left)⟩
    refine ⟨⟨⟨V₁, hV₁bad⟩, ⟨V₂, hV₂bad⟩⟩, inter_subset_left, inter_subset_left, ?_⟩
    rw [disjoint_left]
    intro x ⟨hxV, hxU₁⟩ ⟨_, hxU₂⟩
    have hmem : (⟨x, hxV⟩ : V) ∈
        ((Subtype.val : V → X) ⁻¹' U₁) ∩ ((Subtype.val : V → X) ⁻¹' U₂) := ⟨hxU₁, hxU₂⟩
    rw [hemp] at hmem
    exact hmem
  let g : List Bool → { W : Set X // IsBad W } := fun s ↦
    List.rec ⟨U, hUbad⟩ (fun b _ ih ↦
      match b with
      | false => (hsplit ih).choose.1
      | true => (hsplit ih).choose.2) s
  let f : List Bool → { W : Set X // IsBad W } := fun s ↦ g s.reverse
  have hf_false : ∀ s : List Bool, f (s ++ [false]) = (hsplit (f s)).choose.1 := by
    intro s
    simp [f, g]
  have hf_true : ∀ s : List Bool, f (s ++ [true]) = (hsplit (f s)).choose.2 := by
    intro s
    simp [f, g]
  have hf_disj : ∀ s : List Bool, Disjoint (f (s ++ [false])).1 (f (s ++ [true])).1 := by
    intro s
    rw [hf_false, hf_true]
    exact (hsplit (f s)).choose_spec.2.2
  have hf_sub : ∀ s t : List Bool, (f (s ++ t)).1 ⊆ (f s).1 := by
    intro s t
    induction t using List.reverseRecOn with
    | nil => simp
    | append_singleton t b ih =>
      rw [← List.append_assoc]
      cases b with
      | false =>
        rw [hf_false]
        exact (hsplit (f (s ++ t))).choose_spec.1.trans ih
      | true =>
        rw [hf_true]
        exact (hsplit (f (s ++ t))).choose_spec.2.1.trans ih
  let Vseq : ℕ → Set X := fun n ↦ (f (List.replicate n false ++ [true])).1
  have hVseq_open : ∀ n : ℕ, IsOpen (Vseq n) := fun n ↦ (f _).2.1
  have hVseq_ne : ∀ n : ℕ, (Vseq n).Nonempty := fun n ↦ (f _).2.2.1
  have hVseq_disj : ∀ {n m : ℕ}, n < m → Disjoint (Vseq n) (Vseq m) := by
    intro n m hnm
    have hsplit_list : List.replicate m false ++ [true] =
        (List.replicate n false ++ [false]) ++
          (List.replicate (m - n - 1) false ++ [true]) := by
      have hm : m = n + 1 + (m - n - 1) := by omega
      conv_lhs => rw [hm]
      rw [List.replicate_add, List.replicate_add]
      simp [List.append_assoc]
    have hsub : Vseq m ⊆ (f (List.replicate n false ++ [false])).1 := by
      dsimp only [Vseq]
      rw [hsplit_list]
      exact hf_sub _ _
    exact (hf_disj (List.replicate n false)).symm.mono_right hsub
  have hVseq_inj : Function.Injective Vseq := by
    intro n m hnm
    by_contra hne
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · obtain ⟨x, hx⟩ := hVseq_ne n
      exact disjoint_left.mp (hVseq_disj hlt) hx (hnm ▸ hx)
    · exact hne rfl
    · obtain ⟨x, hx⟩ := hVseq_ne m
      exact disjoint_left.mp (hVseq_disj hgt) hx (hnm.symm ▸ hx)
  have hfin : (Set.range Vseq).Finite := hX (Set.range Vseq)
    (by rintro _ ⟨n, rfl⟩; exact ⟨hVseq_open n, hVseq_ne n⟩)
    (by
      rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hne
      rcases lt_trichotomy n m with hlt | rfl | hgt
      · exact hVseq_disj hlt
      · exact False.elim (hne rfl)
      · exact (hVseq_disj hgt).symm)
  exact Set.infinite_range_of_injective hVseq_inj hfin

/-- Observation 5 of Proposition 13 (`\label{prop:ET:top}`): in a space with no infinite
relatively Hausdorff subset, every nonempty open subset `U` contains a hyperconnected open
subset. -/
theorem exists_isHyperconnected_isOpen_subset {X : Type*} [TopologicalSpace X]
    (hX : NoInfiniteRelativelyHausdorff X) {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ V : Set X, IsOpen V ∧ IsHyperconnected V ∧ V ⊆ U :=
  exists_isHyperconnected_isOpen_subset_of_isSemiIrreducible
    (fun _ h𝒮 hdisj ↦ finite_of_pairwiseDisjoint_open_of_noInfiniteRelativelyHausdorff hX h𝒮 hdisj)
    hUo hUne

/-- A *sieve* (Proposition 13, Observation 6) is a collection of pairwise disjoint hyperconnected
open subsets of `X`. -/
def IsSieve {X : Type*} [TopologicalSpace X] (S : Set (Set X)) : Prop :=
  (∀ U ∈ S, IsOpen U ∧ IsHyperconnected U) ∧ S.PairwiseDisjoint id

/-- Unfolding lemma for `IsSieve`. -/
theorem isSieve_def {X : Type*} [TopologicalSpace X] (S : Set (Set X)) :
    IsSieve S ↔ (∀ U ∈ S, IsOpen U ∧ IsHyperconnected U) ∧ S.PairwiseDisjoint id :=
  Iff.rfl

/-- A *minimal finite cover by irreducible closed subsets* (Proposition 13, Observations 6–8). -/
def IsMinimalIrreducibleClosedCover {X : Type*} [TopologicalSpace X] (𝒞 : Finset (Set X)) : Prop :=
  (∀ C ∈ 𝒞, IsClosed C ∧ IsIrreducible C) ∧
  (Set.univ : Set X) = ⋃ C ∈ 𝒞, C ∧
  ∀ C ∈ 𝒞, ¬ (C ⊆ ⋃ D ∈ 𝒞.erase C, D)

/-- Unfolding lemma for `IsMinimalIrreducibleClosedCover`. -/
theorem isMinimalIrreducibleClosedCover_def {X : Type*} [TopologicalSpace X]
    (𝒞 : Finset (Set X)) :
    IsMinimalIrreducibleClosedCover 𝒞 ↔
      (∀ C ∈ 𝒞, IsClosed C ∧ IsIrreducible C) ∧
      (Set.univ : Set X) = ⋃ C ∈ 𝒞, C ∧
      ∀ C ∈ 𝒞, ¬ (C ⊆ ⋃ D ∈ 𝒞.erase C, D) :=
  Iff.rfl

private theorem closure_biUnion_finset_minmax {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → Set X) :
    closure (⋃ i ∈ s, f i) = ⋃ i ∈ s, closure (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    rw [closure_union, ih]

private theorem exists_maximal_sieve_and_minimal_cover_of_isSemiIrreducible {X : Type*}
    [TopologicalSpace X] (hX : IsSemiIrreducible X) {S₀ : Set (Set X)} (hS₀ : IsSieve S₀) :
    ∃ (S_max : Finset (Set X)) (𝒞 : Finset (Set X)),
      S₀ ⊆ (S_max : Set (Set X)) ∧
      IsSieve (S_max : Set (Set X)) ∧
      IsMinimalIrreducibleClosedCover 𝒞 ∧
      𝒞.card = S_max.card := by
  classical
  have hchain : ∀ c ⊆ { S : Set (Set X) | IsSieve S }, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ ub ∈ { S : Set (Set X) | IsSieve S }, ∀ S ∈ c, S ⊆ ub := by
    intro c hcS hc _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun S hSc ↦ subset_sUnion_of_mem hSc⟩
    · rintro U ⟨S, hSc, hUS⟩
      exact (hcS hSc).1 U hUS
    · rintro U ⟨S₁, hS₁, hU₁⟩ V ⟨S₂, hS₂, hV₂⟩ hne
      rcases hc.total hS₁ hS₂ with h12 | h21
      · exact (hcS hS₂).2 (h12 hU₁) hV₂ hne
      · exact (hcS hS₁).2 hU₁ (h21 hV₂) hne
  obtain ⟨S, hS₀S, hSmax⟩ := zorn_subset_nonempty { S : Set (Set X) | IsSieve S } hchain S₀ hS₀
  have hS_sieve : IsSieve S := hSmax.prop
  have hS_fin : S.Finite :=
    hX S (fun U hU ↦ ⟨(hS_sieve.1 U hU).1, (hS_sieve.1 U hU).2.1⟩) hS_sieve.2
  have hdense : closure (⋃₀ S) = Set.univ := by
    apply Subset.antisymm (subset_univ _)
    by_contra hnot
    have hne : (closure (⋃₀ S))ᶜ.Nonempty := by
      rw [nonempty_compl]
      intro heq
      exact hnot (heq ▸ Subset.rfl)
    obtain ⟨V, hVo, hVhyp, hVsub⟩ :=
      exists_isHyperconnected_isOpen_subset_of_isSemiIrreducible hX
        isClosed_closure.isOpen_compl hne
    have hV_disj : ∀ U ∈ S, Disjoint V U := by
      intro U hU
      rw [disjoint_left]
      intro x hxV hxU
      exact hVsub hxV (subset_closure (mem_sUnion_of_mem hxU hU))
    have hV_notMem : V ∉ S := by
      intro hVS
      obtain ⟨x, hxV⟩ := hVhyp.1
      exact disjoint_left.mp (hV_disj V hVS) hxV hxV
    have hins_sieve : IsSieve (insert V S) := by
      refine ⟨?_, ?_⟩
      · intro W hW
        rcases mem_insert_iff.mp hW with rfl | hWS
        · exact ⟨hVo, hVhyp⟩
        · exact hS_sieve.1 W hWS
      · intro W₁ hW₁ W₂ hW₂ hne'
        rcases mem_insert_iff.mp hW₁ with rfl | hW₁S
        · rcases mem_insert_iff.mp hW₂ with rfl | hW₂S
          · exact False.elim (hne' rfl)
          · exact hV_disj W₂ hW₂S
        · rcases mem_insert_iff.mp hW₂ with rfl | hW₂S
          · exact (hV_disj W₁ hW₁S).symm
          · exact hS_sieve.2 hW₁S hW₂S hne'
    have heq : insert V S = S := (hSmax.eq_of_subset hins_sieve (subset_insert V S)).symm
    exact hV_notMem (heq ▸ mem_insert V S)
  let Sf : Finset (Set X) := hS_fin.toFinset
  have hSf_coe : (Sf : Set (Set X)) = S := hS_fin.coe_toFinset
  have hdisj_cl : ∀ {U V : Set X}, U ∈ S → V ∈ S → U ≠ V → Disjoint U (closure V) := by
    intro U V hU hV hne
    rw [disjoint_left]
    intro x hxU hxclV
    obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.mp hxclV U (hS_sieve.1 U hU).1 hxU
    exact disjoint_left.mp (hS_sieve.2 hU hV hne) hyU hyV
  have hcl_inj : Set.InjOn closure (Sf : Set (Set X)) := by
    intro U hU V hV heq
    rw [hSf_coe] at hU hV
    by_contra hne
    obtain ⟨x, hxU⟩ := (hS_sieve.1 U hU).2.1
    exact disjoint_left.mp (hdisj_cl hU hV hne) hxU (heq ▸ subset_closure hxU)
  let 𝒞 : Finset (Set X) := Sf.image closure
  refine ⟨Sf, 𝒞, hSf_coe.symm ▸ hS₀S, hSf_coe.symm ▸ hS_sieve, ⟨?_, ?_, ?_⟩,
    Finset.card_image_of_injOn hcl_inj⟩
  · intro C hC
    obtain ⟨U, hUSf, rfl⟩ := Finset.mem_image.mp hC
    exact (hS_sieve.1 U (hS_fin.mem_toFinset.mp hUSf)).2.isIrreducible_closure
  · have hsU : ⋃₀ S = ⋃ U ∈ Sf, U := by
      rw [← hSf_coe]
      ext x
      simp
    rw [← hdense, hsU, closure_biUnion_finset_minmax]
    ext x
    simp [𝒞]
  · intro C hC hsub
    obtain ⟨U, hUSf, rfl⟩ := Finset.mem_image.mp hC
    have hUS : U ∈ S := hS_fin.mem_toFinset.mp hUSf
    obtain ⟨x, hxU⟩ := (hS_sieve.1 U hUS).2.1
    have hx_union := hsub (subset_closure hxU)
    rw [mem_iUnion₂] at hx_union
    obtain ⟨D, hD_erase, hxD⟩ := hx_union
    obtain ⟨hD_ne, hD_𝒞⟩ := Finset.mem_erase.mp hD_erase
    obtain ⟨V, hVSf, rfl⟩ := Finset.mem_image.mp hD_𝒞
    have hUV : U ≠ V := fun h ↦ hD_ne (congrArg closure h.symm)
    exact disjoint_left.mp (hdisj_cl hUS (hS_fin.mem_toFinset.mp hVSf) hUV) hxU hxD

/-- Observation 6 of Proposition 13 (`\label{prop:ET:top}`): under `NoInfiniteRelativelyHausdorff`,
every sieve `S₀` extends to a finite maximal sieve `S_max` whose closures form a minimal finite
cover of `X` by irreducible closed subsets of cardinality `S_max.card`. -/
theorem exists_maximal_sieve_and_minimal_cover {X : Type*} [TopologicalSpace X]
    (hX : NoInfiniteRelativelyHausdorff X) {S₀ : Set (Set X)} (hS₀ : IsSieve S₀) :
    ∃ (S_max : Finset (Set X)) (𝒞 : Finset (Set X)),
      S₀ ⊆ (S_max : Set (Set X)) ∧
      IsSieve (S_max : Set (Set X)) ∧
      IsMinimalIrreducibleClosedCover 𝒞 ∧
      𝒞.card = S_max.card :=
  exists_maximal_sieve_and_minimal_cover_of_isSemiIrreducible
    (fun _ h𝒮 hdisj ↦ finite_of_pairwiseDisjoint_open_of_noInfiniteRelativelyHausdorff hX h𝒮 hdisj)
    hS₀

/-- Observation 7 of Proposition 13 (`\label{prop:ET:top}`): any two minimal finite covers of `X`
by irreducible closed subsets are identical (and in particular have the same cardinality). -/
theorem IsMinimalIrreducibleClosedCover.eq_of_isMinimalIrreducibleClosedCover
    {X : Type*} [TopologicalSpace X] {𝒞₁ 𝒞₂ : Finset (Set X)}
    (h₁ : IsMinimalIrreducibleClosedCover 𝒞₁) (h₂ : IsMinimalIrreducibleClosedCover 𝒞₂) :
    𝒞₁ = 𝒞₂ := by
  have hsub : ∀ {𝒜 ℬ : Finset (Set X)},
      IsMinimalIrreducibleClosedCover 𝒜 → IsMinimalIrreducibleClosedCover ℬ → 𝒜 ⊆ ℬ := by
    intro 𝒜 ℬ h𝒜 hℬ C hC𝒜
    have hC_sub_ℬ : C ⊆ ⋃₀ (ℬ : Set (Set X)) := by
      intro x _
      have hx : x ∈ (Set.univ : Set X) := trivial
      rw [hℬ.2.1, mem_iUnion₂] at hx
      obtain ⟨D, hDℬ, hxD⟩ := hx
      exact mem_sUnion.mpr ⟨D, Finset.mem_coe.mpr hDℬ, hxD⟩
    obtain ⟨D, hDℬ, hCD⟩ :=
      (isIrreducible_iff_sUnion_isClosed.mp (h𝒜.1 C hC𝒜).2) ℬ (fun D hD ↦ (hℬ.1 D hD).1) hC_sub_ℬ
    have hD_sub_𝒜 : D ⊆ ⋃₀ (𝒜 : Set (Set X)) := by
      intro x _
      have hx : x ∈ (Set.univ : Set X) := trivial
      rw [h𝒜.2.1, mem_iUnion₂] at hx
      obtain ⟨C', hC'𝒜, hxC'⟩ := hx
      exact mem_sUnion.mpr ⟨C', Finset.mem_coe.mpr hC'𝒜, hxC'⟩
    obtain ⟨C', hC'𝒜, hDC'⟩ :=
      (isIrreducible_iff_sUnion_isClosed.mp (hℬ.1 D hDℬ).2) 𝒜 (fun C' hC' ↦ (h𝒜.1 C' hC').1)
        hD_sub_𝒜
    have hCC' : C' = C := by
      by_contra hne
      apply h𝒜.2.2 C hC𝒜
      intro x hxC
      exact mem_iUnion₂.mpr ⟨C', Finset.mem_erase.mpr ⟨hne, hC'𝒜⟩, hDC' (hCD hxC)⟩
    rw [hCC'] at hDC'
    have hCD_eq : C = D := Subset.antisymm hCD hDC'
    exact hCD_eq ▸ hDℬ
  exact Finset.Subset.antisymm (hsub h₁ h₂) (hsub h₂ h₁)

theorem IsMinimalIrreducibleClosedCover.card_eq
    {X : Type*} [TopologicalSpace X] {𝒞₁ 𝒞₂ : Finset (Set X)}
    (h₁ : IsMinimalIrreducibleClosedCover 𝒞₁) (h₂ : IsMinimalIrreducibleClosedCover 𝒞₂) :
    𝒞₁.card = 𝒞₂.card :=
  congrArg Finset.card (h₁.eq_of_isMinimalIrreducibleClosedCover h₂)

/-- Every finite cover of `X` by irreducible closed subsets can be trimmed to a minimal finite
cover of no larger cardinality. -/
private theorem exists_minimal_subcover_of_irreducible_closed_cover
    {X : Type*} [TopologicalSpace X] (𝒞 : Finset (Set X))
    (h𝒞_ir : ∀ C ∈ 𝒞, IsClosed C ∧ IsIrreducible C)
    (h𝒞_cov : (Set.univ : Set X) = ⋃ C ∈ 𝒞, C) :
    ∃ 𝒞' : Finset (Set X), IsMinimalIrreducibleClosedCover 𝒞' ∧ 𝒞'.card ≤ 𝒞.card := by
  classical
  induction hcard : 𝒞.card using Nat.strong_induction_on generalizing 𝒞 with
  | ind n ih =>
    by_cases hmin : ∀ C ∈ 𝒞, ¬ (C ⊆ ⋃ D ∈ 𝒞.erase C, D)
    · exact ⟨𝒞, ⟨h𝒞_ir, h𝒞_cov, hmin⟩, hcard.le⟩
    · push Not at hmin
      obtain ⟨C, hC𝒞, hCsub⟩ := hmin
      have hcard_lt : (𝒞.erase C).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hC𝒞
      have hcov' : (Set.univ : Set X) = ⋃ D ∈ 𝒞.erase C, D := by
        apply Subset.antisymm _ (subset_univ _)
        intro x _
        have hx : x ∈ ⋃ D ∈ 𝒞, D := h𝒞_cov ▸ trivial
        rw [mem_iUnion₂] at hx
        obtain ⟨D, hD𝒞, hxD⟩ := hx
        by_cases hDC : D = C
        · subst hDC
          exact hCsub hxD
        · exact mem_iUnion₂.mpr ⟨D, Finset.mem_erase.mpr ⟨hDC, hD𝒞⟩, hxD⟩
      obtain ⟨𝒞', h𝒞'min, h𝒞'le⟩ := ih (𝒞.erase C).card hcard_lt (𝒞.erase C)
        (fun D hD ↦ h𝒞_ir D (Finset.mem_of_mem_erase hD)) hcov' rfl
      exact ⟨𝒞', h𝒞'min, h𝒞'le.trans (Finset.card_erase_le.trans hcard.le)⟩

/-- Observation 8 of Proposition 13 (`\label{prop:ET:top}`): given any minimal finite cover `𝒞` of
`X` by irreducible closed subsets, there exists a relatively Hausdorff subset of `X` of
cardinality `𝒞.card`. -/
theorem exists_isRelativelyHausdorff_of_isMinimalIrreducibleClosedCover
    {X : Type*} [TopologicalSpace X] {𝒞 : Finset (Set X)}
    (h𝒞 : IsMinimalIrreducibleClosedCover 𝒞) :
    ∃ s : Finset X, IsRelativelyHausdorff (s : Set X) ∧ s.card = 𝒞.card := by
  classical
  have hex : ∀ C : { D : Set X // D ∈ 𝒞 }, ∃ x : X, x ∈ C.1 ∧ x ∉ ⋃ D ∈ 𝒞.erase C.1, D := by
    intro C
    exact not_subset.mp (h𝒞.2.2 C.1 C.2)
  let pt : { D : Set X // D ∈ 𝒞 } → X := fun C ↦ (hex C).choose
  let U : { D : Set X // D ∈ 𝒞 } → Set X := fun C ↦ (⋃ D ∈ 𝒞.erase C.1, D)ᶜ
  have hU_open : ∀ C : { D : Set X // D ∈ 𝒞 }, IsOpen (U C) := fun C ↦
    ((𝒞.erase C.1).finite_toSet.isClosed_biUnion fun D hD ↦
      (h𝒞.1 D (Finset.mem_of_mem_erase hD)).1).isOpen_compl
  have hpt_U : ∀ C : { D : Set X // D ∈ 𝒞 }, pt C ∈ U C := fun C ↦ (hex C).choose_spec.2
  have hU_sub : ∀ C : { D : Set X // D ∈ 𝒞 }, U C ⊆ C.1 := by
    intro C x hxU
    have hx : x ∈ ⋃ D ∈ 𝒞, D := h𝒞.2.1 ▸ trivial
    rw [mem_iUnion₂] at hx
    obtain ⟨D, hD𝒞, hxD⟩ := hx
    by_cases hDC : D = C.1
    · exact hDC ▸ hxD
    · exact False.elim (hxU (mem_iUnion₂.mpr ⟨D, Finset.mem_erase.mpr ⟨hDC, hD𝒞⟩, hxD⟩))
  have hU_disj : ∀ {C₁ C₂ : { D : Set X // D ∈ 𝒞 }}, C₁ ≠ C₂ → Disjoint (U C₁) (U C₂) := by
    intro C₁ C₂ hne
    have hne' : C₁.1 ≠ C₂.1 := fun h ↦ hne (Subtype.ext h)
    rw [disjoint_left]
    intro x hx₁ hx₂
    exact hx₂ (mem_iUnion₂.mpr ⟨C₁.1, Finset.mem_erase.mpr ⟨hne', C₁.2⟩, hU_sub C₁ hx₁⟩)
  have hpt_inj : Function.Injective pt := by
    intro C₁ C₂ heq
    by_contra hne
    exact disjoint_left.mp (hU_disj hne) (hpt_U C₁) (heq ▸ hpt_U C₂)
  refine ⟨𝒞.attach.image pt, ?_, ?_⟩
  · rintro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨C₁, -, rfl⟩ := hx
    obtain ⟨C₂, -, rfl⟩ := hy
    have hCne : C₁ ≠ C₂ := fun h ↦ hne (congrArg pt h)
    exact ⟨U C₁, U C₂, hU_open C₁, hU_open C₂, hpt_U C₁, hpt_U C₂, hU_disj hCne⟩
  · rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_attach]

/-- **Proposition 13 (`\label{prop:ET:top}`, Min-max)**: in a topological space `X` with no
infinite relatively Hausdorff subset, there is a finite upper bound on the cardinalities of
relatively Hausdorff subsets, and the following four numbers exist and are equal:
`(a)` the maximum cardinality of relatively Hausdorff subsets of `X`;
`(b)` the maximum number of pairwise disjoint nonempty open subsets of `X`;
`(c)` the least number of irreducible closed subsets whose union is `X`;
`(d)` the least number of hyperconnected subspaces of `X` whose union is `X`. -/
theorem topological_minmax {X : Type*} [TopologicalSpace X]
    (hX : NoInfiniteRelativelyHausdorff X) :
    let S_rh : Set ℕ := { k : ℕ | ∃ s : Finset X, IsRelativelyHausdorff (s : Set X) ∧ s.card = k }
    let S_open : Set ℕ := { k : ℕ | ∃ 𝒰 : Finset (Set X),
      (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) ∧ (𝒰 : Set (Set X)).PairwiseDisjoint id ∧ 𝒰.card = k }
    let S_irred : Set ℕ := { k : ℕ | ∃ 𝒞 : Finset (Set X),
      𝒞.card = k ∧ (∀ C ∈ 𝒞, IsClosed C ∧ IsIrreducible C) ∧ (Set.univ : Set X) = ⋃ C ∈ 𝒞, C }
    let S_hyp : Set ℕ := { k : ℕ | ∃ ℋ : Finset (Set X),
      ℋ.card = k ∧ (∀ H ∈ ℋ, IsHyperconnected H) ∧ (Set.univ : Set X) = ⋃ H ∈ ℋ, H }
    (∃ B : ℕ, ∀ s : Finset X, IsRelativelyHausdorff (s : Set X) → s.card ≤ B) ∧
    S_rh.Nonempty ∧ BddAbove S_rh ∧
    S_open.Nonempty ∧ BddAbove S_open ∧
    S_irred.Nonempty ∧ S_hyp.Nonempty ∧
    sSup S_rh = sSup S_open ∧
    sSup S_open = sInf S_irred ∧
    sInf S_irred = sInf S_hyp := by
  classical
  dsimp only
  let S_rh : Set ℕ := { k : ℕ | ∃ s : Finset X, IsRelativelyHausdorff (s : Set X) ∧ s.card = k }
  let S_open : Set ℕ := { k : ℕ | ∃ 𝒰 : Finset (Set X),
    (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) ∧ (𝒰 : Set (Set X)).PairwiseDisjoint id ∧ 𝒰.card = k }
  let S_irred : Set ℕ := { k : ℕ | ∃ 𝒞 : Finset (Set X),
    𝒞.card = k ∧ (∀ C ∈ 𝒞, IsClosed C ∧ IsIrreducible C) ∧ (Set.univ : Set X) = ⋃ C ∈ 𝒞, C }
  let S_hyp : Set ℕ := { k : ℕ | ∃ ℋ : Finset (Set X),
    ℋ.card = k ∧ (∀ H ∈ ℋ, IsHyperconnected H) ∧ (Set.univ : Set X) = ⋃ H ∈ ℋ, H }
  -- Step 1: Observations 1 and 2 show `S_rh = S_open`.
  have hS_eq : S_rh = S_open := by
    ext k
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨𝒰, h𝒰, hdisj, hcard⟩ := exists_pairwiseDisjoint_open_of_isRelativelyHausdorff hs
      exact ⟨𝒰, h𝒰, hdisj, hcard⟩
    · rintro ⟨𝒰, h𝒰, hdisj, rfl⟩
      obtain ⟨s, hs, hcard⟩ := exists_isRelativelyHausdorff_of_pairwiseDisjoint_open h𝒰 hdisj
      exact ⟨s, hs, hcard⟩
  -- Step 2: Obtain a reference minimal irreducible closed cover `𝒞₀` from a maximal sieve.
  have hempty_sieve : IsSieve (∅ : Set (Set X)) :=
    ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩
  obtain ⟨_, 𝒞₀, _, _, h𝒞₀_min, _⟩ := exists_maximal_sieve_and_minimal_cover hX hempty_sieve
  let n₀ : ℕ := 𝒞₀.card
  -- Step 3: Every relatively Hausdorff finite set has cardinality `≤ n₀`.
  have hbound : ∀ s : Finset X, IsRelativelyHausdorff (s : Set X) → s.card ≤ n₀ := by
    intro s hs
    obtain ⟨𝒰, h𝒰, hdisj, hcard⟩ := exists_pairwiseDisjoint_open_of_isRelativelyHausdorff hs
    let shrink : { U : Set X // U ∈ 𝒰 } → Set X := fun U ↦
      (exists_isHyperconnected_isOpen_subset hX (h𝒰 U.1 U.2).1 (h𝒰 U.1 U.2).2).choose
    have hshrink_open : ∀ U : { U : Set X // U ∈ 𝒰 }, IsOpen (shrink U) := fun U ↦
      (exists_isHyperconnected_isOpen_subset hX (h𝒰 U.1 U.2).1 (h𝒰 U.1 U.2).2).choose_spec.1
    have hshrink_hyp : ∀ U : { U : Set X // U ∈ 𝒰 }, IsHyperconnected (shrink U) := fun U ↦
      (exists_isHyperconnected_isOpen_subset hX (h𝒰 U.1 U.2).1 (h𝒰 U.1 U.2).2).choose_spec.2.1
    have hshrink_sub : ∀ U : { U : Set X // U ∈ 𝒰 }, shrink U ⊆ U.1 := fun U ↦
      (exists_isHyperconnected_isOpen_subset hX (h𝒰 U.1 U.2).1 (h𝒰 U.1 U.2).2).choose_spec.2.2
    have hshrink_inj : Function.Injective shrink := by
      intro U V heq
      by_contra hne
      have hne' : U.1 ≠ V.1 := fun h ↦ hne (Subtype.ext h)
      obtain ⟨x, hx⟩ := (hshrink_hyp U).1
      exact disjoint_left.mp (hdisj U.2 V.2 hne') (hshrink_sub U hx) (hshrink_sub V (heq ▸ hx))
    let 𝒱 : Finset (Set X) := 𝒰.attach.image shrink
    have h𝒱_sieve : IsSieve (𝒱 : Set (Set X)) := by
      refine ⟨?_, ?_⟩
      · intro W hW
        rw [Finset.mem_coe, Finset.mem_image] at hW
        obtain ⟨U, -, rfl⟩ := hW
        exact ⟨hshrink_open U, hshrink_hyp U⟩
      · rintro _ hW₁ _ hW₂ hne
        rw [Finset.mem_coe, Finset.mem_image] at hW₁ hW₂
        obtain ⟨U, -, rfl⟩ := hW₁
        obtain ⟨V, -, rfl⟩ := hW₂
        have hUV : U.1 ≠ V.1 := fun h ↦ hne (congrArg shrink (Subtype.ext h))
        exact (hdisj U.2 V.2 hUV).mono (hshrink_sub U) (hshrink_sub V)
    obtain ⟨S_max, 𝒞', h𝒱_sub, _, h𝒞'_min, h𝒞'_card⟩ :=
      exists_maximal_sieve_and_minimal_cover hX h𝒱_sieve
    have h𝒱_le : 𝒱.card ≤ S_max.card := Finset.card_le_card (Finset.coe_subset.mp h𝒱_sub)
    have h𝒱_eq : 𝒱.card = s.card := by
      rw [Finset.card_image_of_injective _ hshrink_inj, Finset.card_attach, hcard]
    calc
      s.card = 𝒱.card := h𝒱_eq.symm
      _ ≤ S_max.card := h𝒱_le
      _ = 𝒞'.card := h𝒞'_card.symm
      _ = n₀ := h𝒞'_min.card_eq h𝒞₀_min
  -- Step 4: Nonemptiness, boundedness, and exact value `n₀` for all four quantities.
  have hS_rh_ne : S_rh.Nonempty := ⟨0, ∅, by simp, rfl⟩
  have hS_rh_bdd : BddAbove S_rh := ⟨n₀, fun _ ⟨s, hs, h⟩ ↦ h ▸ hbound s hs⟩
  have hS_open_ne : S_open.Nonempty := hS_eq ▸ hS_rh_ne
  have hS_open_bdd : BddAbove S_open := hS_eq ▸ hS_rh_bdd
  have hS_irred_ne : S_irred.Nonempty := ⟨n₀, 𝒞₀, rfl, h𝒞₀_min.1, h𝒞₀_min.2.1⟩
  have hS_hyp_ne : S_hyp.Nonempty :=
    ⟨n₀, 𝒞₀, rfl, fun C hC ↦ IsIrreducible.isHyperconnected (h𝒞₀_min.1 C hC).2, h𝒞₀_min.2.1⟩
  -- Observation 8 gives `n₀ ∈ S_rh`, hence `sSup S_rh = n₀`.
  obtain ⟨s₀, hs₀_rh, hs₀_card⟩ :=
    exists_isRelativelyHausdorff_of_isMinimalIrreducibleClosedCover h𝒞₀_min
  have hsSup_rh : sSup S_rh = n₀ := by
    apply le_antisymm
    · exact csSup_le hS_rh_ne fun _ ⟨s, hs, h⟩ ↦ h ▸ hbound s hs
    · exact le_csSup hS_rh_bdd ⟨s₀, hs₀_rh, hs₀_card⟩
  -- Observation 7 + trimming gives `sInf S_irred = n₀`.
  have hsInf_irred : sInf S_irred = n₀ := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨𝒞₀, rfl, h𝒞₀_min.1, h𝒞₀_min.2.1⟩
    · refine le_csInf hS_irred_ne ?_
      rintro k ⟨𝒞, rfl, h𝒞_ir, h𝒞_cov⟩
      obtain ⟨𝒞', h𝒞'_min, h𝒞'_le⟩ :=
        exists_minimal_subcover_of_irreducible_closed_cover 𝒞 h𝒞_ir h𝒞_cov
      change 𝒞₀.card ≤ 𝒞.card
      rw [← h𝒞'_min.card_eq h𝒞₀_min]
      exact h𝒞'_le
  -- Observations 3 and 4 give `sInf S_hyp = n₀`.
  have hsInf_hyp : sInf S_hyp = n₀ := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨𝒞₀, rfl,
        fun C hC ↦ IsIrreducible.isHyperconnected (h𝒞₀_min.1 C hC).2, h𝒞₀_min.2.1⟩
    · refine le_csInf hS_hyp_ne ?_
      rintro k ⟨ℋ, rfl, hℋ_hyp, hℋ_cov⟩
      let 𝒞_ℋ : Finset (Set X) := ℋ.image closure
      have h𝒞_ℋ_mem : 𝒞_ℋ.card ∈ S_irred := by
        refine ⟨𝒞_ℋ, rfl, ?_, ?_⟩
        · intro C hC
          obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hC
          exact (hℋ_hyp H hH).isIrreducible_closure
        · apply Subset.antisymm _ (subset_univ _)
          intro x _
          have hx : x ∈ ⋃ H ∈ ℋ, H := hℋ_cov ▸ trivial
          rw [mem_iUnion₂] at hx
          obtain ⟨H, hH, hxH⟩ := hx
          exact mem_iUnion₂.mpr ⟨closure H, Finset.mem_image_of_mem closure hH, subset_closure hxH⟩
      calc
        n₀ = sInf S_irred := hsInf_irred.symm
        _ ≤ 𝒞_ℋ.card := Nat.sInf_le h𝒞_ℋ_mem
        _ ≤ ℋ.card := Finset.card_image_le
  refine ⟨⟨n₀, hbound⟩, hS_rh_ne, hS_rh_bdd, hS_open_ne, hS_open_bdd, hS_irred_ne, hS_hyp_ne,
    ?_, ?_, ?_⟩
  · change sSup S_rh = sSup S_open
    rw [hS_eq]
  · change sSup S_open = sInf S_irred
    rw [← hS_eq, hsSup_rh, hsInf_irred]
  · change sInf S_irred = sInf S_hyp
    rw [hsInf_irred, hsInf_hyp]

/-- Specialization of Proposition 13 (`topological_minmax`) to the Alexandroff space
`Topology.WithUpperSet P` recovers Remark 11 (`\label{rem:ET}`, Erdős–Tarski min-max for posets):
items `(a)` and `(c)` of Proposition 13 equate the maximum size of an up-independent set with the
least number of order ideals covering `P`, squeezing the least number of consistent sets covering
`P` to the same value. -/
theorem erdos_tarski_minmax_of_topological_minmax {P : Type*} [PartialOrder P]
    (hup : NoInfiniteUpIndependent P) :
    (∃ B : ℕ, ∀ s : Finset P, IsUpIndependent (s : Set P) → s.card ≤ B) ∧
    sSup { k : ℕ | ∃ s : Finset P, IsUpIndependent (s : Set P) ∧ s.card = k } =
      sInf { k : ℕ | ∃ s : Finset (Order.Ideal P),
        s.card = k ∧ (Set.univ : Set P) = ⋃ I ∈ s, (I : Set P) } ∧
    sInf { k : ℕ | ∃ s : Finset (Order.Ideal P),
        s.card = k ∧ (Set.univ : Set P) = ⋃ I ∈ s, (I : Set P) } =
      sInf { k : ℕ | ∃ s : Finset (Set P),
        s.card = k ∧ (∀ C ∈ s, IsConsistent C) ∧ (Set.univ : Set P) = ⋃ C ∈ s, C } := by
  classical
  have hno_rh : NoInfiniteRelativelyHausdorff (Topology.WithUpperSet P) := by
    intro L hL
    have hL_up : IsUpIndependent (Topology.WithUpperSet.toUpperSet ⁻¹' L) :=
      (isRelativelyHausdorff_withUpperSet_iff_isUpIndependent L).mp hL
    have hfin := (noInfiniteUpIndependent_def P ▸ hup) _ hL_up
    have himg : Topology.WithUpperSet.toUpperSet '' (Topology.WithUpperSet.toUpperSet ⁻¹' L) = L :=
      image_preimage_eq L Topology.WithUpperSet.toUpperSet.surjective
    exact himg ▸ hfin.image _
  have htop := topological_minmax hno_rh
  let S_up : Set ℕ := { k : ℕ | ∃ s : Finset P, IsUpIndependent (s : Set P) ∧ s.card = k }
  let S_id : Set ℕ := { k : ℕ | ∃ s : Finset (Order.Ideal P),
    s.card = k ∧ (Set.univ : Set P) = ⋃ I ∈ s, (I : Set P) }
  let S_cons : Set ℕ := { k : ℕ | ∃ s : Finset (Set P),
    s.card = k ∧ (∀ C ∈ s, IsConsistent C) ∧ (Set.univ : Set P) = ⋃ C ∈ s, C }
  let S_rh : Set ℕ := { k : ℕ | ∃ s : Finset (Topology.WithUpperSet P),
    IsRelativelyHausdorff (s : Set (Topology.WithUpperSet P)) ∧ s.card = k }
  let S_irred : Set ℕ := { k : ℕ | ∃ 𝒞 : Finset (Set (Topology.WithUpperSet P)),
    𝒞.card = k ∧ (∀ C ∈ 𝒞, IsClosed C ∧ IsIrreducible C) ∧
    (Set.univ : Set (Topology.WithUpperSet P)) = ⋃ C ∈ 𝒞, C }
  have hSup_eq : S_up = S_rh := by
    ext k
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s.image Topology.WithUpperSet.toUpperSet, ?_,
        Finset.card_image_of_injective s Topology.WithUpperSet.toUpperSet.injective⟩
      rw [isRelativelyHausdorff_withUpperSet_iff_isUpIndependent, Finset.coe_image,
        preimage_image_eq _ Topology.WithUpperSet.toUpperSet.injective]
      exact hs
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s.image Topology.WithUpperSet.ofUpperSet, ?_,
        Finset.card_image_of_injective s Topology.WithUpperSet.ofUpperSet.injective⟩
      have hpre : (s.image Topology.WithUpperSet.ofUpperSet : Set P) =
          Topology.WithUpperSet.toUpperSet ⁻¹' (s : Set (Topology.WithUpperSet P)) := by
        ext x
        simp
      rw [hpre]
      exact (isRelativelyHausdorff_withUpperSet_iff_isUpIndependent _).mp hs
  have hSid_eq : S_id = S_irred := by
    ext k
    constructor
    · rintro ⟨s, rfl, hcov⟩
      let toSet : Order.Ideal P → Set (Topology.WithUpperSet P) := fun I ↦
        Topology.WithUpperSet.toUpperSet '' (I : Set P)
      have htoSet_inj : Function.Injective toSet := fun I J h ↦ by
        apply Order.Ideal.ext
        exact Set.image_injective.mpr Topology.WithUpperSet.toUpperSet.injective h
      refine ⟨s.image toSet, Finset.card_image_of_injective s htoSet_inj, ?_, ?_⟩
      · intro C hC
        obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hC
        have hpre : Topology.WithUpperSet.toUpperSet ⁻¹' toSet I = (I : Set P) :=
          preimage_image_eq _ Topology.WithUpperSet.toUpperSet.injective
        refine ⟨(isClosed_withUpperSet_iff _).mpr (hpre.symm ▸ I.lower),
          (isIrreducible_withUpperSet_iff_directed _).mpr (hpre.symm ▸ ⟨I.nonempty, I.directed⟩)⟩
      · apply Subset.antisymm _ (subset_univ _)
        intro a _
        have hx : Topology.WithUpperSet.ofUpperSet a ∈ ⋃ I ∈ s, (I : Set P) := hcov ▸ trivial
        rw [mem_iUnion₂] at hx
        obtain ⟨I, hIs, hxI⟩ := hx
        exact mem_iUnion₂.mpr ⟨toSet I, Finset.mem_image_of_mem toSet hIs,
          ⟨Topology.WithUpperSet.ofUpperSet a, hxI, by simp⟩⟩
    · rintro ⟨𝒞, rfl, h𝒞_ir, h𝒞_cov⟩
      let mkId : { C : Set (Topology.WithUpperSet P) // C ∈ 𝒞 } → Order.Ideal P := fun C ↦
        { carrier := Topology.WithUpperSet.toUpperSet ⁻¹' C.1
          lower' := (isClosed_withUpperSet_iff C.1).mp (h𝒞_ir C.1 C.2).1
          nonempty' := ((isIrreducible_withUpperSet_iff_directed C.1).mp (h𝒞_ir C.1 C.2).2).1
          directed' := ((isIrreducible_withUpperSet_iff_directed C.1).mp (h𝒞_ir C.1 C.2).2).2 }
      have hmkId_inj : Function.Injective mkId := by
        intro C₁ C₂ h
        apply Subtype.ext
        have hcoe : (mkId C₁ : Set P) = (mkId C₂ : Set P) := congrArg SetLike.coe h
        ext a
        exact Set.ext_iff.mp hcoe (Topology.WithUpperSet.ofUpperSet a)
      refine ⟨𝒞.attach.image mkId, by rw [Finset.card_image_of_injective _ hmkId_inj,
        Finset.card_attach], ?_⟩
      apply Subset.antisymm _ (subset_univ _)
      intro x _
      have hx : Topology.WithUpperSet.toUpperSet x ∈ ⋃ C ∈ 𝒞, C := h𝒞_cov ▸ trivial
      rw [mem_iUnion₂] at hx
      obtain ⟨C, hC𝒞, hxC⟩ := hx
      exact mem_iUnion₂.mpr ⟨mkId ⟨C, hC𝒞⟩,
        Finset.mem_image_of_mem mkId (Finset.mem_attach 𝒞 ⟨C, hC𝒞⟩), hxC⟩
  have hup_eq_id : sSup S_up = sInf S_id := by
    rw [hSup_eq, hSid_eq]
    exact htop.2.2.2.2.2.2.2.1.trans htop.2.2.2.2.2.2.2.2.1
  have hS_up_ne : S_up.Nonempty := hSup_eq.symm ▸ htop.2.1
  have hS_id_ne : S_id.Nonempty := hSid_eq.symm ▸ htop.2.2.2.2.2.1
  have hS_cons_ne : S_cons.Nonempty := by
    obtain ⟨k, s, rfl, hs_cov⟩ := hS_id_ne
    refine ⟨(s.image fun I : Order.Ideal P ↦ (I : Set P)).card,
      s.image fun I : Order.Ideal P ↦ (I : Set P), rfl, ?_, ?_⟩
    · intro C hC
      obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hC
      exact isConsistent_ideal I
    · rw [hs_cov]
      ext x
      simp
  have hle_cons : sSup S_up ≤ sInf S_cons := by
    refine le_csInf hS_cons_ne ?_
    rintro m ⟨𝒞, rfl, h𝒞_cons, h𝒞_cov⟩
    refine csSup_le hS_up_ne ?_
    rintro k ⟨s, hs_up, rfl⟩
    have hexC : ∀ x ∈ s, ∃ C ∈ 𝒞, x ∈ C := by
      intro x _
      have hx : x ∈ ⋃ C ∈ 𝒞, C := h𝒞_cov ▸ trivial
      simpa [mem_iUnion₂] using hx
    let f : P → Set P := fun x ↦ if hx : x ∈ s then (hexC x hx).choose else ∅
    refine Finset.card_le_card_of_injOn (f := f) ?_ ?_
    · intro x hx
      have hx' : x ∈ s := Finset.mem_coe.mp hx
      simpa only [f, hx', ↓reduceDIte] using Finset.mem_coe.mpr (hexC x hx').choose_spec.1
    · intro x hx y hy hxy
      have hx' : x ∈ s := Finset.mem_coe.mp hx
      have hy' : y ∈ s := Finset.mem_coe.mp hy
      have hfx_mem : x ∈ f x := by
        simpa only [f, hx', ↓reduceDIte] using (hexC x hx').choose_spec.2
      have hfy_mem : y ∈ f x := by
        rw [hxy]
        simpa only [f, hy', ↓reduceDIte] using (hexC y hy').choose_spec.2
      have hfxC : f x ∈ 𝒞 := by
        simpa only [f, hx', ↓reduceDIte] using (hexC x hx').choose_spec.1
      rw [isUpIndependent_def] at hs_up
      have hcons : IsConsistent (f x) := h𝒞_cons _ hfxC
      rw [isConsistent_def] at hcons
      by_contra hne
      exact hs_up hx hy hne (hcons x hfx_mem y hfy_mem)
  have hcons_le_id : sInf S_cons ≤ sInf S_id := by
    refine le_csInf hS_id_ne ?_
    rintro m ⟨u, rfl, hu_cov⟩
    let 𝒞_u : Finset (Set P) := u.image fun I : Order.Ideal P ↦ (I : Set P)
    have hmem : 𝒞_u.card ∈ S_cons := by
      refine ⟨𝒞_u, rfl, ?_, ?_⟩
      · intro C hC
        obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hC
        exact isConsistent_ideal I
      · rw [hu_cov]
        ext x
        simp [𝒞_u]
    exact (Nat.sInf_le hmem).trans Finset.card_image_le
  refine ⟨?_, hup_eq_id, le_antisymm (hup_eq_id ▸ hle_cons) hcons_le_id⟩
  obtain ⟨B, hB⟩ := htop.1
  refine ⟨B, fun s hs ↦ ?_⟩
  have hmem : s.card ∈ S_rh := hSup_eq ▸ ⟨s, hs, rfl⟩
  obtain ⟨t, ht, hcard⟩ := hmem
  exact hcard ▸ hB t ht

/-- Every semi-irreducible space (in which every family of pairwise disjoint nonempty open sets is
finite) admits a finite cover by irreducible closed subsets (used for A.H. Stone's `(vi) → (ii)`).
-/
theorem exists_finite_irreducible_closed_cover_of_semiIrreducible {X : Type*} [TopologicalSpace X]
    (hX : ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → 𝒰.PairwiseDisjoint id → 𝒰.Finite) :
    ∃ 𝒞 : Finset (Set X),
      (∀ C ∈ 𝒞, IsClosed C ∧ IsIrreducible C) ∧ (Set.univ : Set X) = ⋃ C ∈ 𝒞, C := by
  have hempty : IsSieve (∅ : Set (Set X)) := ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩
  obtain ⟨_, 𝒞, _, _, h𝒞_min, _⟩ :=
    exists_maximal_sieve_and_minimal_cover_of_isSemiIrreducible hX hempty
  exact ⟨𝒞, h𝒞_min.1, h𝒞_min.2.1⟩

end TopologicalMinMax

end

end Papers.arxiv_1712_08739
