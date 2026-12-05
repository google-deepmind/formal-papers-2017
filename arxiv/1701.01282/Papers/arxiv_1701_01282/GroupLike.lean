module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjan Kumar Bhuniya, Kalyan Hansda, "On
   completely regular and Clifford ordered semigroups", arXiv:1701.01282,
   https://arxiv.org/abs/1701.01282. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1701_01282.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Positive.Field

/-!
# Group-Like Ordered Semigroups

This module formalizes Section 3 ("Group like ordered semigroups") of Bhuniya and Hansda,
*On completely regular and Clifford ordered semigroups* (`arXiv:1701.01282v1`):

- Group-as-$t$-simple semigroup remarks (`isGroupSemigroup_of_group`,
  `isGroupSemigroup_iff_isLeftSimple_and_isRightSimple`, `isGroupSemigroup_iff_exists_group`).
- Proposition 3.1 (`prop_3_1`, `prop_3_1_groupLike`): $F$ is a group iff $P_f(F)$ is $t$-simple
  (equivalently, group-like).
- Regularity of group-like and $t$-simple ordered semigroups
  (`isRegularOrderedSemigroup_of_isGroupLikeOrderedSemigroup`,
  `isRegularOrderedSemigroup_of_isTSimpleOrderedSemigroup`) and equivalence with being both left
  and right group-like (`isGroupLikeOrderedSemigroup_iff_isLeftGroupLike_and_isRightGroupLike`).
- Proposition 3.4 (`isLeftGroup_iff_isLeftSimple_and_regular`,
  `isRegularOrderedSemigroup_finiteSubsets_iff`, `prop_3_4`): $F$ is a left group iff $P_f(F)$ is
  left group-like.
- Theorem 3.5 (`thm_3_5_part1`, `thm_3_5_part2`, `thm_3_5`,
  `isRightGroupLikeOrderedSemigroup_iff_mem_downClosure`): downward-closure characterizations of
  group-like, left group-like, and right group-like ordered semigroups.
- Ordered idempotents arising from regular witnesses
  (`mul_mem_orderedIdempotents_of_le_mul_mul`, `mul_mem_orderedIdempotents_right_of_le_mul_mul`,
  `mul_mem_orderedIdempotents_and_of_le_mul_mul`).
- Lemma 3.7 (`lemma_3_7_part1`, `lemma_3_7_part2`, `lemma_3_7_part3`, `lemma_3_7`): ideal
  intersection identities in a regular ordered semigroup.
- Example 3.8 (`example_3_8`): $(\mathbb{R}^+, \cdot, \leq)$ is a group-like ordered semigroup in
  which every real $a \geq 1$ (in particular every positive integer) is an ordered idempotent.
- Theorem 3.9 (`thm_3_9`): a regular ordered semigroup is group-like iff all ordered idempotents
  are $\mathcal{H}$-related.
- Theorem 3.10 (`thm_3_10`, `isInverseOrderedSemigroup_iff_orderedIdempotents_hComm`,
  `isInverseOrderedSemigroup_iff_orderedIdempotents_areHCommutative`,
  `isInverseOrderedSemigroup_of_isHCommutative`): characterization of inverse ordered semigroups
  via $\mathcal{H}$-commutativity of ordered idempotents.
-/

public section

namespace Papers.arxiv_1701_01282

open PaperLib PaperLib.OrderedSemigroup

section GroupSemigroupsAndFiniteSubsets

/-- Every group satisfies the semigroup $t$-simplicity condition `IsGroupSemigroup`. -/
theorem isGroupSemigroup_of_group (G : Type*) [Group G] : IsGroupSemigroup G := by
  intro a b
  exact ⟨⟨a * b⁻¹, by simp⟩, ⟨b⁻¹ * a, by simp⟩⟩

/-- A semigroup satisfies `IsGroupSemigroup` if and only if it is both left simple and right
simple ($t$-simple). -/
theorem isGroupSemigroup_iff_isLeftSimple_and_isRightSimple (F : Type*) [Semigroup F] :
    IsGroupSemigroup F ↔ Semigroup.IsLeftSimple F ∧ Semigroup.IsRightSimple F := by
  rw [isGroupSemigroup_iff, Semigroup.isLeftSimple_iff_forall_exists_mul,
    Semigroup.isRightSimple_iff_forall_exists_mul]
  constructor
  · intro h
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · obtain ⟨x, hx⟩ := (h b a).1
      exact ⟨x, hx.symm⟩
    · obtain ⟨y, hy⟩ := (h b a).2
      exact ⟨y, hy.symm⟩
  · rintro ⟨hL, hR⟩ a b
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := hL b a
      exact ⟨x, hx.symm⟩
    · obtain ⟨y, hy⟩ := hR b a
      exact ⟨y, hy.symm⟩

/-- A nonempty semigroup satisfies `IsGroupSemigroup` if and only if its multiplication underlies a
`Group` structure. -/
theorem isGroupSemigroup_iff_exists_group (F : Type*) [instS : Semigroup F] [Nonempty F] :
    IsGroupSemigroup F ↔ ∃ g : Group F, g.toSemigroup = instS := by
  constructor
  · intro h
    obtain ⟨a₀⟩ := ‹Nonempty F›
    obtain ⟨e, heL⟩ := (h a₀ a₀).1
    obtain ⟨e', heR⟩ := (h a₀ a₀).2
    have hmul_left : ∀ b : F, e * b = b := by
      intro b
      obtain ⟨y, rfl⟩ := (h b a₀).2
      rw [← mul_assoc, ← heL]
    have hmul_right : ∀ b : F, b * e' = b := by
      intro b
      obtain ⟨x, rfl⟩ := (h b a₀).1
      rw [mul_assoc, ← heR]
    have hee' : e = e' := by
      calc
        e = e * e' := (hmul_right e).symm
        _ = e' := hmul_left e'
    have hmul_right_e : ∀ b : F, b * e = b := by
      intro b
      rw [hee']
      exact hmul_right b
    classical
    let invFn : F → F := fun a ↦ Classical.choose (h e a).1
    have hinv_left : ∀ a : F, invFn a * a = e := fun a ↦
      (Classical.choose_spec (h e a).1).symm
    let g : Group F :=
      { toSemigroup := instS
        one := e
        one_mul := hmul_left
        mul_one := hmul_right_e
        inv := invFn
        inv_mul_cancel := hinv_left }
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact @isGroupSemigroup_of_group F g

private theorem isLeftSimple_iff_finiteSubsets_exists_le_mul (F : Type*) [Semigroup F] :
    Semigroup.IsLeftSimple F ↔
      ∀ A B : FiniteSubsets F, ∃ X : FiniteSubsets F, A ≤ X * B := by
  rw [Semigroup.isLeftSimple_iff_forall_exists_mul]
  constructor
  · intro hL A B
    classical
    let Xset : Finset F :=
      A.1.biUnion fun a ↦ B.1.image fun b ↦ Classical.choose (hL b a)
    have hXne : Xset.Nonempty := by
      obtain ⟨a, ha⟩ := A.2
      obtain ⟨b, hb⟩ := B.2
      exact ⟨Classical.choose (hL b a),
        Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩⟩
    refine ⟨⟨Xset, hXne⟩, fun a ha ↦ ?_⟩
    obtain ⟨b, hb⟩ := B.2
    refine FiniteSubsets.mem_mul_iff.mpr ⟨Classical.choose (hL b a), ?_, b, hb,
      Classical.choose_spec (hL b a)⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
  · intro h a b
    obtain ⟨X, hX⟩ := h (FiniteSubsets.singleton b) (FiniteSubsets.singleton a)
    have hb : b ∈ (X * FiniteSubsets.singleton a).1 :=
      hX (FiniteSubsets.mem_singleton_iff.mpr rfl)
    rcases FiniteSubsets.mem_mul_iff.mp hb with ⟨x, _, a', ha', hx⟩
    rw [FiniteSubsets.mem_singleton_iff.mp ha'] at hx
    exact ⟨x, hx⟩

private theorem isRightSimple_iff_finiteSubsets_exists_le_mul (F : Type*) [Semigroup F] :
    Semigroup.IsRightSimple F ↔
      ∀ A B : FiniteSubsets F, ∃ Y : FiniteSubsets F, A ≤ B * Y := by
  rw [Semigroup.isRightSimple_iff_forall_exists_mul]
  constructor
  · intro hR A B
    classical
    let Yset : Finset F :=
      A.1.biUnion fun a ↦ B.1.image fun b ↦ Classical.choose (hR b a)
    have hYne : Yset.Nonempty := by
      obtain ⟨a, ha⟩ := A.2
      obtain ⟨b, hb⟩ := B.2
      exact ⟨Classical.choose (hR b a),
        Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩⟩
    refine ⟨⟨Yset, hYne⟩, fun a ha ↦ ?_⟩
    obtain ⟨b, hb⟩ := B.2
    refine FiniteSubsets.mem_mul_iff.mpr ⟨b, hb, Classical.choose (hR b a), ?_,
      Classical.choose_spec (hR b a)⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
  · intro h a b
    obtain ⟨Y, hY⟩ := h (FiniteSubsets.singleton b) (FiniteSubsets.singleton a)
    have hb : b ∈ (FiniteSubsets.singleton a * Y).1 :=
      hY (FiniteSubsets.mem_singleton_iff.mpr rfl)
    rcases FiniteSubsets.mem_mul_iff.mp hb with ⟨a', ha', y, _, hy⟩
    rw [FiniteSubsets.mem_singleton_iff.mp ha'] at hy
    exact ⟨y, hy⟩

/-- **Proposition 3.1**: A semigroup $F$ is a group (`IsGroupSemigroup F`) if and only if the
ordered semigroup $P_f(F)$ of nonempty finite subsets of $F$ is $t$-simple. -/
theorem prop_3_1 (F : Type*) [Semigroup F] :
    IsGroupSemigroup F ↔ IsTSimpleOrderedSemigroup (FiniteSubsets F) := by
  rw [isGroupSemigroup_iff_isLeftSimple_and_isRightSimple, isTSimpleOrderedSemigroup_iff,
    isLeftSimpleOrderedSemigroup_iff_forall_exists_le_mul,
    isRightSimpleOrderedSemigroup_iff_forall_exists_le_mul,
    isLeftSimple_iff_finiteSubsets_exists_le_mul,
    isRightSimple_iff_finiteSubsets_exists_le_mul]

/-- Corollary of Proposition 3.1: a semigroup $F$ is a group if and only if $P_f(F)$ is a
group-like ordered semigroup. -/
theorem prop_3_1_groupLike (F : Type*) [Semigroup F] :
    IsGroupSemigroup F ↔ IsGroupLikeOrderedSemigroup (FiniteSubsets F) :=
  (prop_3_1 F).trans isTSimpleOrderedSemigroup_iff_isGroupLikeOrderedSemigroup

end GroupSemigroupsAndFiniteSubsets

section GroupLikeAndLeftGroupLike

/-- Every group-like ordered semigroup is regular. -/
theorem isRegularOrderedSemigroup_of_isGroupLikeOrderedSemigroup (S : Type*) [Semigroup S]
    [PartialOrder S] [MulLeftMono S] [MulRightMono S] [IsGroupLikeOrderedSemigroup S] :
    IsRegularOrderedSemigroup S where
  orderedRegular a := by
    obtain ⟨_, t, _, hat⟩ := IsGroupLikeOrderedSemigroup.exists_le_mul a a
    obtain ⟨x, _, htx, _⟩ := IsGroupLikeOrderedSemigroup.exists_le_mul t a
    refine ⟨x, ?_⟩
    calc
      a ≤ a * t := hat
      _ ≤ a * (x * a) := mul_le_mul_right htx a
      _ = a * x * a := (mul_assoc a x a).symm

/-- Every $t$-simple ordered semigroup is regular. -/
theorem isRegularOrderedSemigroup_of_isTSimpleOrderedSemigroup (S : Type*) [Semigroup S]
    [PartialOrder S] [MulLeftMono S] [MulRightMono S] (hS : IsTSimpleOrderedSemigroup S) :
    IsRegularOrderedSemigroup S := by
  have hG : IsGroupLikeOrderedSemigroup S :=
    isTSimpleOrderedSemigroup_iff_isGroupLikeOrderedSemigroup.mp hS
  exact isRegularOrderedSemigroup_of_isGroupLikeOrderedSemigroup S

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

/-- An ordered semigroup $S$ is group-like if and only if it is both left group-like and right
group-like. -/
theorem isGroupLikeOrderedSemigroup_iff_isLeftGroupLike_and_isRightGroupLike :
    IsGroupLikeOrderedSemigroup S ↔
      IsLeftGroupLikeOrderedSemigroup S ∧ IsRightGroupLikeOrderedSemigroup S := by
  constructor
  · intro hG
    have hreg : IsRegularOrderedSemigroup S :=
      isRegularOrderedSemigroup_of_isGroupLikeOrderedSemigroup S
    refine ⟨{ toIsRegularOrderedSemigroup := hreg, exists_le_mul := ?_ },
      { toIsRegularOrderedSemigroup := hreg, exists_le_mul := ?_ }⟩
    · intro a b
      obtain ⟨x, _, hx, _⟩ := hG.exists_le_mul a b
      exact ⟨x, hx⟩
    · intro a b
      obtain ⟨_, y, _, hy⟩ := hG.exists_le_mul a b
      exact ⟨y, hy⟩
  · rintro ⟨hL, hR⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, hx⟩ := hL.exists_le_mul a b
    obtain ⟨y, hy⟩ := hR.exists_le_mul a b
    exact ⟨x, y, hx, hy⟩

/-- A semigroup $F$ is a left group if and only if it is both left simple and regular. -/
theorem isLeftGroup_iff_isLeftSimple_and_regular (F : Type*) [Semigroup F] :
    Semigroup.IsLeftGroup F ↔ Semigroup.IsLeftSimple F ∧ ∀ a : F, ∃ x : F, a * x * a = a := by
  rw [Semigroup.isLeftGroup_iff]
  constructor
  · rintro ⟨hL, hRC⟩
    refine ⟨hL, fun a ↦ ?_⟩
    have hL' := Semigroup.isLeftSimple_iff_forall_exists_mul.mp hL
    obtain ⟨e, he⟩ := hL' a a
    have hre : ∀ b : F, b * e = b := by
      intro b
      apply hRC.mul_right_cancel a
      dsimp only
      rw [mul_assoc, he]
    obtain ⟨x, hx⟩ := hL' a e
    refine ⟨x, ?_⟩
    rw [mul_assoc, hx, hre a]
  · rintro ⟨hL, hreg⟩
    refine ⟨hL, ⟨fun c a b hac ↦ ?_⟩⟩
    dsimp only at hac
    have hL' := Semigroup.isLeftSimple_iff_forall_exists_mul.mp hL
    obtain ⟨x, hx⟩ := hreg c
    let e : F := c * x
    have he : e * e = e := by
      calc
        (c * x) * (c * x) = (c * x * c) * x := by simp only [mul_assoc]
        _ = c * x := by rw [hx]
    have hre : ∀ s : F, s * e = s := by
      intro s
      obtain ⟨u, rfl⟩ := hL' e s
      rw [mul_assoc, he]
    calc
      a = a * e := (hre a).symm
      _ = (a * c) * x := (mul_assoc a c x).symm
      _ = (b * c) * x := by rw [hac]
      _ = b * e := mul_assoc b c x
      _ = b := hre b

/-- The ordered semigroup $P_f(F)$ is regular if and only if the semigroup $F$ is regular. -/
theorem isRegularOrderedSemigroup_finiteSubsets_iff (F : Type*) [Semigroup F] :
    IsRegularOrderedSemigroup (FiniteSubsets F) ↔ ∀ a : F, ∃ x : F, a * x * a = a := by
  constructor
  · intro hreg a
    obtain ⟨X, hX⟩ := hreg.orderedRegular (FiniteSubsets.singleton a)
    have ha : a ∈ (FiniteSubsets.singleton a * X * FiniteSubsets.singleton a).1 :=
      hX (FiniteSubsets.mem_singleton_iff.mpr rfl)
    rcases FiniteSubsets.mem_mul_iff.mp ha with ⟨_, h1, a₂, ha₂, hmul⟩
    rcases FiniteSubsets.mem_mul_iff.mp h1 with ⟨a₁, ha₁, x, _, rfl⟩
    rw [FiniteSubsets.mem_singleton_iff.mp ha₁, FiniteSubsets.mem_singleton_iff.mp ha₂] at hmul
    exact ⟨x, hmul⟩
  · intro hreg
    refine ⟨fun A ↦ ?_⟩
    classical
    let Xset : Finset F := A.1.image fun a ↦ Classical.choose (hreg a)
    have hXne : Xset.Nonempty := A.2.image _
    refine ⟨⟨Xset, hXne⟩, fun a ha ↦ ?_⟩
    refine FiniteSubsets.mem_mul_iff.mpr ⟨a * Classical.choose (hreg a), ?_, a, ha,
      Classical.choose_spec (hreg a)⟩
    exact FiniteSubsets.mem_mul_iff.mpr
      ⟨a, ha, Classical.choose (hreg a), Finset.mem_image.mpr ⟨a, ha, rfl⟩, rfl⟩

/-- **Proposition 3.4**: A semigroup $F$ is a left group if and only if the ordered semigroup
$P_f(F)$ of nonempty finite subsets of $F$ is a left group-like ordered semigroup. -/
theorem prop_3_4 (F : Type*) [Semigroup F] :
    Semigroup.IsLeftGroup F ↔ IsLeftGroupLikeOrderedSemigroup (FiniteSubsets F) := by
  rw [isLeftGroup_iff_isLeftSimple_and_regular, isLeftSimple_iff_finiteSubsets_exists_le_mul,
    ← isRegularOrderedSemigroup_finiteSubsets_iff]
  constructor
  · rintro ⟨hL, hreg⟩
    exact { toIsRegularOrderedSemigroup := hreg, exists_le_mul := hL }
  · intro h
    exact ⟨h.exists_le_mul, h.toIsRegularOrderedSemigroup⟩

/-- **Theorem 3.5(1)**: An ordered semigroup $S$ is group-like if and only if
$a \in (b S b]$ for all $a, b \in S$. -/
theorem thm_3_5_part1 :
    IsGroupLikeOrderedSemigroup S ↔
      ∀ a b : S, a ∈ downClosure {z : S | ∃ s : S, z = b * s * b} := by
  constructor
  · intro hG a b
    obtain ⟨t, _, hat, _⟩ := hG.exists_le_mul a b
    obtain ⟨_, x, _, htx⟩ := hG.exists_le_mul t b
    refine mem_downClosure_iff.mpr ⟨b * x * b, ⟨x, rfl⟩, ?_⟩
    calc
      a ≤ t * b := hat
      _ ≤ (b * x) * b := mul_le_mul_left htx b
  · intro h
    refine ⟨fun a b ↦ ?_⟩
    rcases mem_downClosure_iff.mp (h a b) with ⟨_, ⟨s, rfl⟩, hs⟩
    exact ⟨b * s, s * b, hs, by simpa only [mul_assoc] using hs⟩

/-- **Theorem 3.5(2)**: An ordered semigroup $S$ is left group-like if and only if
$a \in (a S b]$ for all $a, b \in S$. -/
theorem thm_3_5_part2 :
    IsLeftGroupLikeOrderedSemigroup S ↔
      ∀ a b : S, a ∈ downClosure {z : S | ∃ s : S, z = a * s * b} := by
  constructor
  · intro hL a b
    obtain ⟨t, hat⟩ := hL.toIsRegularOrderedSemigroup.orderedRegular a
    obtain ⟨x, hax⟩ := hL.exists_le_mul a b
    refine mem_downClosure_iff.mpr ⟨a * (t * x) * b, ⟨t * x, rfl⟩, ?_⟩
    calc
      a ≤ a * t * a := hat
      _ ≤ (a * t) * (x * b) := mul_le_mul_right hax (a * t)
      _ = a * (t * x) * b := by simp only [mul_assoc]
  · intro h
    have hreg : IsRegularOrderedSemigroup S :=
      ⟨fun a ↦ by
        rcases mem_downClosure_iff.mp (h a a) with ⟨_, ⟨s, rfl⟩, hs⟩
        exact ⟨s, hs⟩⟩
    refine { toIsRegularOrderedSemigroup := hreg, exists_le_mul := fun a b ↦ ?_ }
    rcases mem_downClosure_iff.mp (h a b) with ⟨_, ⟨s, rfl⟩, hs⟩
    exact ⟨a * s, hs⟩

/-- **Theorem 3.5**: Combined downward-closure characterizations of group-like and left
group-like ordered semigroups. -/
theorem thm_3_5 :
    (IsGroupLikeOrderedSemigroup S ↔
      ∀ a b : S, a ∈ downClosure {z : S | ∃ s : S, z = b * s * b}) ∧
    (IsLeftGroupLikeOrderedSemigroup S ↔
      ∀ a b : S, a ∈ downClosure {z : S | ∃ s : S, z = a * s * b}) :=
  ⟨thm_3_5_part1, thm_3_5_part2⟩

/-- Dual of Theorem 3.5(2): an ordered semigroup $S$ is right group-like if and only if
$a \in (b S a]$ for all $a, b \in S$. -/
theorem isRightGroupLikeOrderedSemigroup_iff_mem_downClosure :
    IsRightGroupLikeOrderedSemigroup S ↔
      ∀ a b : S, a ∈ downClosure {z : S | ∃ s : S, z = b * s * a} := by
  constructor
  · intro hR a b
    obtain ⟨t, hat⟩ := hR.toIsRegularOrderedSemigroup.orderedRegular a
    obtain ⟨y, hay⟩ := hR.exists_le_mul a b
    refine mem_downClosure_iff.mpr ⟨b * (y * t) * a, ⟨y * t, rfl⟩, ?_⟩
    calc
      a ≤ a * t * a := hat
      _ ≤ (b * y) * t * a := mul_le_mul_left (mul_le_mul_left hay t) a
      _ = b * (y * t) * a := by simp only [mul_assoc]
  · intro h
    have hreg : IsRegularOrderedSemigroup S :=
      ⟨fun a ↦ by
        rcases mem_downClosure_iff.mp (h a a) with ⟨_, ⟨s, rfl⟩, hs⟩
        exact ⟨s, hs⟩⟩
    refine { toIsRegularOrderedSemigroup := hreg, exists_le_mul := fun a b ↦ ?_ }
    rcases mem_downClosure_iff.mp (h a b) with ⟨_, ⟨s, rfl⟩, hs⟩
    exact ⟨s * a, by simpa only [mul_assoc] using hs⟩

end GroupLikeAndLeftGroupLike

section OrderedIdempotentsAndIdeals

/-- If $a \leq a x a$ in an ordered semigroup, then $a x$ is an ordered idempotent. -/
theorem mul_mem_orderedIdempotents_of_le_mul_mul {S : Type*} [Semigroup S] [Preorder S]
    [MulRightMono S] {a x : S} (h : a ≤ a * x * a) :
    a * x ∈ orderedIdempotents S := by
  rw [mem_orderedIdempotents_iff, isOrderedIdempotent_iff]
  calc
    a * x ≤ (a * x * a) * x := mul_le_mul_left h x
    _ = (a * x) * (a * x) := mul_assoc (a * x) a x

/-- If $a \leq a x a$ in an ordered semigroup, then $x a$ is an ordered idempotent. -/
theorem mul_mem_orderedIdempotents_right_of_le_mul_mul {S : Type*} [Semigroup S] [Preorder S]
    [MulLeftMono S] {a x : S} (h : a ≤ a * x * a) :
    x * a ∈ orderedIdempotents S := by
  rw [mem_orderedIdempotents_iff, isOrderedIdempotent_iff]
  calc
    x * a ≤ x * (a * x * a) := mul_le_mul_right h x
    _ = (x * a) * (x * a) := by simp only [mul_assoc]

/-- If $a \leq a x a$ in an ordered semigroup, then both $a x$ and $x a$ are ordered
idempotents. -/
theorem mul_mem_orderedIdempotents_and_of_le_mul_mul {S : Type*} [Semigroup S] [Preorder S]
    [MulLeftMono S] [MulRightMono S] {a x : S} (h : a ≤ a * x * a) :
    a * x ∈ orderedIdempotents S ∧ x * a ∈ orderedIdempotents S :=
  ⟨mul_mem_orderedIdempotents_of_le_mul_mul h, mul_mem_orderedIdempotents_right_of_le_mul_mul h⟩

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]
  [IsRegularOrderedSemigroup S]

/-- **Lemma 3.7(1)**: For any left ideal $L$ of a regular ordered semigroup $S$ and any $e \in S$
(in particular any ordered idempotent $e \in E_\leq(S)$), $L \cap (e S] = (e L]$. -/
theorem lemma_3_7_part1 {L : Set S} (hL : IsLeftSemigroupIdeal L) (e : S) :
    L ∩ downClosure {z : S | ∃ s : S, z = e * s} = downClosure {z : S | ∃ l ∈ L, z = e * l} := by
  ext y
  simp only [Set.mem_inter_iff, mem_downClosure_iff]
  constructor
  · rintro ⟨hyL, _, ⟨s, rfl⟩, hyes⟩
    obtain ⟨z, hyz⟩ := IsRegularOrderedSemigroup.orderedRegular y
    have hszy : (s * z) * y ∈ L := hL.2.1 (s * z) y hyL
    refine ⟨e * ((s * z) * y), ⟨(s * z) * y, hszy, rfl⟩, ?_⟩
    calc
      y ≤ y * z * y := hyz
      _ ≤ (e * s) * z * y := mul_le_mul_left (mul_le_mul_left hyes z) y
      _ = e * ((s * z) * y) := by simp only [mul_assoc]
  · rintro ⟨_, ⟨l, hlL, rfl⟩, hyel⟩
    exact ⟨hL.2.2 hyel (hL.2.1 e l hlL), e * l, ⟨l, rfl⟩, hyel⟩

/-- **Lemma 3.7(2)**: For any right ideal $R$ of a regular ordered semigroup $S$ and any $e \in S$
(in particular any ordered idempotent $e \in E_\leq(S)$), $R \cap (S e] = (R e]$. -/
theorem lemma_3_7_part2 {R : Set S} (hR : IsRightSemigroupIdeal R) (e : S) :
    R ∩ downClosure {z : S | ∃ s : S, z = s * e} = downClosure {z : S | ∃ r ∈ R, z = r * e} := by
  ext y
  simp only [Set.mem_inter_iff, mem_downClosure_iff]
  constructor
  · rintro ⟨hyR, _, ⟨s, rfl⟩, hyse⟩
    obtain ⟨z, hyz⟩ := IsRegularOrderedSemigroup.orderedRegular y
    have hyzs : y * (z * s) ∈ R := hR.2.1 y hyR (z * s)
    refine ⟨(y * (z * s)) * e, ⟨y * (z * s), hyzs, rfl⟩, ?_⟩
    calc
      y ≤ y * z * y := hyz
      _ ≤ (y * z) * (s * e) := mul_le_mul_right hyse (y * z)
      _ = (y * (z * s)) * e := by simp only [mul_assoc]
  · rintro ⟨_, ⟨r, hrR, rfl⟩, hyre⟩
    exact ⟨hR.2.2 hyre (hR.2.1 r hrR e), r * e, ⟨r, rfl⟩, hyre⟩

/-- **Lemma 3.7(3)**: In a regular ordered semigroup $S$, for any $e, f \in S$ (in particular any
ordered idempotents $e, f \in E_\leq(S)$), $(S f] \cap (e S] = (e S f]$. -/
theorem lemma_3_7_part3 (e f : S) :
    downClosure {z : S | ∃ s : S, z = s * f} ∩ downClosure {z : S | ∃ s : S, z = e * s} =
      downClosure {z : S | ∃ s : S, z = e * s * f} := by
  ext x
  simp only [Set.mem_inter_iff, mem_downClosure_iff]
  constructor
  · rintro ⟨⟨_, ⟨s, rfl⟩, hxsf⟩, ⟨_, ⟨t, rfl⟩, hxet⟩⟩
    obtain ⟨w, hxw⟩ := IsRegularOrderedSemigroup.orderedRegular x
    refine ⟨e * (t * w * s) * f, ⟨t * w * s, rfl⟩, ?_⟩
    calc
      x ≤ x * w * x := hxw
      _ ≤ (e * t) * w * (s * f) :=
        mul_le_mul' (mul_le_mul_left hxet w) hxsf
      _ = e * (t * w * s) * f := by simp only [mul_assoc]
  · rintro ⟨_, ⟨s, rfl⟩, hxesf⟩
    exact ⟨⟨(e * s) * f, ⟨e * s, rfl⟩, hxesf⟩,
      ⟨e * (s * f), ⟨s * f, rfl⟩, by simpa only [mul_assoc] using hxesf⟩⟩

/-- **Lemma 3.7**: Combined ideal intersection identities for ordered idempotents in a regular
ordered semigroup. -/
theorem lemma_3_7 {L R : Set S} (hL : IsLeftSemigroupIdeal L) (hR : IsRightSemigroupIdeal R) :
    ∀ e ∈ orderedIdempotents S, ∀ f ∈ orderedIdempotents S,
      L ∩ downClosure {z : S | ∃ s : S, z = e * s} =
        downClosure {z : S | ∃ l ∈ L, z = e * l} ∧
      R ∩ downClosure {z : S | ∃ s : S, z = s * e} =
        downClosure {z : S | ∃ r ∈ R, z = r * e} ∧
      downClosure {z : S | ∃ s : S, z = s * f} ∩
        downClosure {z : S | ∃ s : S, z = e * s} =
        downClosure {z : S | ∃ s : S, z = e * s * f} :=
  fun e _ f _ ↦ ⟨lemma_3_7_part1 hL e, lemma_3_7_part2 hR e, lemma_3_7_part3 e f⟩

end OrderedIdempotentsAndIdeals

section Example38

/-- **Example 3.8**: The positive real numbers $(\mathbb{R}^+, \cdot, \leq)$ form a group-like
ordered semigroup in which every element $a \geq 1$ (and in particular every positive integer) is
an ordered idempotent, so there are infinitely many ordered idempotents. -/
theorem example_3_8 :
    IsGroupLikeOrderedSemigroup {x : ℝ // 0 < x} ∧
      (∀ a : {x : ℝ // 0 < x}, (1 : ℝ) ≤ a.1 → a ∈ orderedIdempotents {x : ℝ // 0 < x}) ∧
      (∀ (n : ℕ) (hn : 0 < n),
        (⟨(n : ℝ), Nat.cast_pos.mpr hn⟩ : {x : ℝ // 0 < x}) ∈
          orderedIdempotents {x : ℝ // 0 < x}) ∧
      (orderedIdempotents {x : ℝ // 0 < x}).Infinite := by
  have h1 : ∀ a : {x : ℝ // 0 < x}, (1 : ℝ) ≤ a.1 →
      a ∈ orderedIdempotents {x : ℝ // 0 < x} := by
    intro a ha
    rw [mem_orderedIdempotents_iff, isOrderedIdempotent_iff]
    change a.1 ≤ a.1 * a.1
    calc
      a.1 = a.1 * 1 := (mul_one a.1).symm
      _ ≤ a.1 * a.1 := mul_le_mul_of_nonneg_left ha a.2.le
  have hnat : ∀ (n : ℕ) (hn : 0 < n),
      (⟨(n : ℝ), Nat.cast_pos.mpr hn⟩ : {x : ℝ // 0 < x}) ∈
        orderedIdempotents {x : ℝ // 0 < x} := by
    intro n hn
    exact h1 _ (Nat.one_le_cast.mpr hn)
  have hinf : (orderedIdempotents {x : ℝ // 0 < x}).Infinite := by
    let f : ℕ → {x : ℝ // 0 < x} := fun n ↦ ⟨(n + 1 : ℕ), Nat.cast_pos.mpr (Nat.succ_pos n)⟩
    refine Set.infinite_of_injective_forall_mem ?_ fun n ↦ hnat (n + 1) (Nat.succ_pos n)
    intro m n hmn
    have hval : ((m + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := congrArg Subtype.val hmn
    have hnat_eq : m + 1 = n + 1 := Nat.cast_injective hval
    exact Nat.succ.inj hnat_eq
  exact ⟨inferInstance, h1, hnat, hinf⟩

end Example38

section GreenHCharacterizations

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]
  [IsRegularOrderedSemigroup S]

/-- **Theorem 3.9**: A regular ordered semigroup $S$ is group-like if and only if all ordered
idempotents of $S$ are $\mathcal{H}$-related. -/
theorem thm_3_9 :
    IsGroupLikeOrderedSemigroup S ↔
      ∀ e ∈ orderedIdempotents S, ∀ f ∈ orderedIdempotents S, greenH e f := by
  constructor
  · intro hG e _ f _
    rw [greenH_iff, greenL_iff_exists_le, greenR_iff_exists_le]
    obtain ⟨x₁, y₁, hx₁, hy₁⟩ := hG.exists_le_mul e f
    obtain ⟨x₂, y₂, hx₂, hy₂⟩ := hG.exists_le_mul f e
    exact ⟨⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩, ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩⟩
  · intro hH
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨s, has⟩ := IsRegularOrderedSemigroup.orderedRegular a
    obtain ⟨t, hbt⟩ := IsRegularOrderedSemigroup.orderedRegular b
    have has_idem : a * s ∈ orderedIdempotents S :=
      mul_mem_orderedIdempotents_of_le_mul_mul has
    have hsa_idem : s * a ∈ orderedIdempotents S :=
      mul_mem_orderedIdempotents_right_of_le_mul_mul has
    have hbt_idem : b * t ∈ orderedIdempotents S :=
      mul_mem_orderedIdempotents_of_le_mul_mul hbt
    have htb_idem : t * b ∈ orderedIdempotents S :=
      mul_mem_orderedIdempotents_right_of_le_mul_mul hbt
    have hR : greenR (a * s) (b * t) := (greenH_iff.mp (hH (a * s) has_idem (b * t) hbt_idem)).2
    have hL : greenL (s * a) (t * b) := (greenH_iff.mp (hH (s * a) hsa_idem (t * b) htb_idem)).1
    obtain ⟨⟨u, hu⟩, _⟩ := (greenR_iff_exists_le (a * s) (b * t)).mp hR
    obtain ⟨⟨v, hv⟩, _⟩ := (greenL_iff_exists_le (s * a) (t * b)).mp hL
    refine ⟨a * v * t, t * u * a, ?_, ?_⟩
    · calc
        a ≤ a * s * a := has
        _ = a * (s * a) := mul_assoc a s a
        _ ≤ a * (v * (t * b)) := mul_le_mul_right hv a
        _ = (a * v * t) * b := by simp only [mul_assoc]
    · calc
        a ≤ a * s * a := has
        _ ≤ ((b * t) * u) * a := mul_le_mul_left hu a
        _ = b * (t * u * a) := by simp only [mul_assoc]

omit [IsRegularOrderedSemigroup S] in
private theorem exists_le_mul_left_of_orderedInverses {a u v : S}
    (hcomm : ∀ e ∈ orderedIdempotents S, ∀ f ∈ orderedIdempotents S, ∃ x : S, e * f ≤ f * x * e)
    (hu : u ∈ orderedInverses a) (hv : v ∈ orderedInverses a) :
    ∃ t : S, u ≤ t * v := by
  rw [mem_orderedInverses_iff] at hu hv
  have hav : a * v ∈ orderedIdempotents S := hv.mul_mem_orderedIdempotents_left
  have hau : a * u ∈ orderedIdempotents S := hu.mul_mem_orderedIdempotents_left
  obtain ⟨x, hx⟩ := hcomm (a * v) hav (a * u) hau
  refine ⟨u * a * u * x * a, ?_⟩
  calc
    u ≤ u * a * u := hu.2
    _ ≤ u * (a * v * a) * u := mul_le_mul_left (mul_le_mul_right hv.1 u) u
    _ = u * ((a * v) * (a * u)) := by simp only [mul_assoc]
    _ ≤ u * ((a * u) * x * (a * v)) := mul_le_mul_right hx u
    _ = (u * a * u * x * a) * v := by simp only [mul_assoc]

omit [IsRegularOrderedSemigroup S] in
private theorem exists_le_mul_right_of_orderedInverses {a u v : S}
    (hcomm : ∀ e ∈ orderedIdempotents S, ∀ f ∈ orderedIdempotents S, ∃ x : S, e * f ≤ f * x * e)
    (hu : u ∈ orderedInverses a) (hv : v ∈ orderedInverses a) :
    ∃ t : S, u ≤ v * t := by
  rw [mem_orderedInverses_iff] at hu hv
  have hua : u * a ∈ orderedIdempotents S := hu.mul_mem_orderedIdempotents_right
  have hva : v * a ∈ orderedIdempotents S := hv.mul_mem_orderedIdempotents_right
  obtain ⟨x, hx⟩ := hcomm (u * a) hua (v * a) hva
  refine ⟨a * x * u * a * u, ?_⟩
  calc
    u ≤ u * a * u := hu.2
    _ ≤ u * (a * v * a) * u := mul_le_mul_left (mul_le_mul_right hv.1 u) u
    _ = ((u * a) * (v * a)) * u := by simp only [mul_assoc]
    _ ≤ ((v * a) * x * (u * a)) * u := mul_le_mul_left hx u
    _ = v * (a * x * u * a * u) := by simp only [mul_assoc]

/-- **Theorem 3.10**: In a regular ordered semigroup $S$, any two ordered inverses of an element
are $\mathcal{H}$-related if and only if for all ordered idempotents $e, f \in E_\leq(S)$ there
exists $x \in S$ such that $e f \leq f x e$. -/
theorem thm_3_10 :
    (∀ a : S, ∀ a' ∈ orderedInverses a, ∀ a'' ∈ orderedInverses a, greenH a' a'') ↔
      ∀ e ∈ orderedIdempotents S, ∀ f ∈ orderedIdempotents S, ∃ x : S, e * f ≤ f * x * e := by
  constructor
  · intro hH e he f hf
    rw [mem_orderedIdempotents_iff, isOrderedIdempotent_iff] at he hf
    obtain ⟨x, hx⟩ := orderedInverses_nonempty (e * f)
    rw [mem_orderedInverses_iff, isOrderedInverse_iff] at hx
    rcases hx with ⟨hefx, hxef⟩
    have hfxe_idem : f * x * e ≤ (f * x * e) * (f * x * e) := by
      calc
        f * x * e = f * x * e := rfl
        _ ≤ f * (x * (e * f) * x) * e := mul_le_mul_left (mul_le_mul_right hxef f) e
        _ = (f * x * e) * (f * x * e) := by simp only [mul_assoc]
    have hfxe_inv : f * x * e ∈ orderedInverses (f * x * e) := by
      rw [mem_orderedInverses_iff, isOrderedInverse_iff]
      have h3 : f * x * e ≤ (f * x * e) * (f * x * e) * (f * x * e) :=
        hfxe_idem.trans (mul_le_mul_left hfxe_idem (f * x * e))
      exact ⟨h3, h3⟩
    have hef_inv : e * f ∈ orderedInverses (f * x * e) := by
      rw [mem_orderedInverses_iff, isOrderedInverse_iff]
      constructor
      · calc
          f * x * e ≤ (f * x * e) * (f * x * e) := hfxe_idem
          _ = f * x * (e * f) * (x * e) := by simp only [mul_assoc]
          _ ≤ f * x * ((e * e) * (f * f)) * (x * e) :=
            mul_le_mul_left (mul_le_mul_right (mul_le_mul' he hf) (f * x)) (x * e)
          _ = (f * x * e) * (e * f) * (f * x * e) := by simp only [mul_assoc]
      · calc
          e * f ≤ (e * f) * x * (e * f) := hefx
          _ = e * f * (x * e) * f := by simp only [mul_assoc]
          _ ≤ e * (f * f) * (x * (e * e)) * f :=
            mul_le_mul_left
              (mul_le_mul' (mul_le_mul_right hf e) (mul_le_mul_right he x)) f
          _ = (e * f) * (f * x * e) * (e * f) := by simp only [mul_assoc]
    have hrel : greenH (e * f) (f * x * e) := hH (f * x * e) (e * f) hef_inv (f * x * e) hfxe_inv
    obtain ⟨⟨u, hu⟩, _⟩ := (greenR_iff_exists_le (e * f) (f * x * e)).mp (greenH_iff.mp hrel).2
    obtain ⟨⟨v, hv⟩, _⟩ := (greenL_iff_exists_le (e * f) (f * x * e)).mp (greenH_iff.mp hrel).1
    refine ⟨x * e * u * x * v * f * x, ?_⟩
    calc
      e * f ≤ (e * f) * x * (e * f) := hefx
      _ ≤ ((f * x * e) * u) * x * (v * (f * x * e)) :=
        mul_le_mul' (mul_le_mul_left hu x) hv
      _ = f * (x * e * u * x * v * f * x) * e := by simp only [mul_assoc]
  · intro hcomm a a' ha' a'' ha''
    rw [greenH_iff, greenL_iff_exists_le, greenR_iff_exists_le]
    exact ⟨⟨exists_le_mul_left_of_orderedInverses hcomm ha' ha'',
        exists_le_mul_left_of_orderedInverses hcomm ha'' ha'⟩,
      ⟨exists_le_mul_right_of_orderedInverses hcomm ha' ha'',
        exists_le_mul_right_of_orderedInverses hcomm ha'' ha'⟩⟩

/-- Corollary of Theorem 3.10: a regular ordered semigroup $S$ is an inverse ordered semigroup if
and only if for all ordered idempotents $e, f \in E_\leq(S)$ there exists $x \in S$ with
$e f \leq f x e$. -/
theorem isInverseOrderedSemigroup_iff_orderedIdempotents_hComm :
    IsInverseOrderedSemigroup S ↔
      ∀ e ∈ orderedIdempotents S, ∀ f ∈ orderedIdempotents S, ∃ x : S, e * f ≤ f * x * e := by
  rw [← thm_3_10]
  constructor
  · intro hInv a a' ha' a'' ha''
    exact hInv.greenH_of_mem_orderedInverses ha' ha''
  · intro h
    exact { toIsRegularOrderedSemigroup := inferInstance
            greenH_of_mem_orderedInverses := fun ha' ha'' ↦ h _ _ ha' _ ha'' }

/-- Equivalent formulation of `isInverseOrderedSemigroup_iff_orderedIdempotents_hComm` in terms of
`AreHCommutative`. -/
theorem isInverseOrderedSemigroup_iff_orderedIdempotents_areHCommutative :
    IsInverseOrderedSemigroup S ↔
      ∀ e ∈ orderedIdempotents S, ∀ f ∈ orderedIdempotents S, AreHCommutative e f :=
  isInverseOrderedSemigroup_iff_orderedIdempotents_hComm

/-- Every $\mathcal{H}$-commutative regular ordered semigroup is an inverse ordered semigroup. -/
theorem isInverseOrderedSemigroup_of_isHCommutative [IsHCommutativeOrderedSemigroup S] :
    IsInverseOrderedSemigroup S :=
  isInverseOrderedSemigroup_iff_orderedIdempotents_areHCommutative.mpr fun e _ f _ ↦
    IsHCommutativeOrderedSemigroup.hComm e f

end GreenHCharacterizations

end Papers.arxiv_1701_01282
