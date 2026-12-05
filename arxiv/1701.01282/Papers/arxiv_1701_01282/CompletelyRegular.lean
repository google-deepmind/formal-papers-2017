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
public import Mathlib.Data.List.TFAE

/-!
# Completely Regular Ordered Semigroups

This module formalizes Section 4.1 and the first part of Section 4.2 of Bhuniya and Hansda,
*On completely regular and Clifford ordered semigroups* (`arXiv:1701.01282v1`):

- **Theorem 4.2** (`thm_4_2`): In an $\mathcal{H}$-commutative ordered semigroup, regularity and
  complete regularity are equivalent.
- **Proposition 4.3** (`prop_4_3`): For a semigroup $F$, $P_f(F)$ is a completely regular ordered
  semigroup if and only if $F$ is a completely regular semigroup.
- Every group-like ordered semigroup is completely regular
  (`isCompletelyRegularOrderedSemigroup_of_isGroupLikeOrderedSemigroup`).
- **Lemma 4.4** (`lemma_4_4`) and **Theorem 4.5** (`thm_4_5`): Downward-closure characterizations
  of completely regular ordered semigroups.
- **Theorem 4.6** (`thm_4_6`) and `exists_orderedInverse_greenH_of_completelyRegular`:
  Characterization of complete regularity via $\mathcal{H}$-commuting ordered inverses.
- **Lemma 4.7** (`lemma_4_7_mul_mem`, `lemma_4_7_exists_h`, `lemma_4_7`): Every
  $\mathcal{H}$-class of a completely regular ordered semigroup is an ordered subsemigroup
  containing an ordered inverse $h$ of each element $a$ with $a \leq a h a$, $a \leq a^2 h$, and
  $a \leq h a^2$.
- **Theorem 4.8** (`isGroupLikeSubsemigroup_greenHClass`,
  `isCompletelyRegular_of_union_groupLike`, `thm_4_8`): An ordered semigroup is completely regular
  if and only if every $\mathcal{H}$-class is a group-like ordered subsemigroup, if and only if it
  is a union of group-like ordered subsemigroups.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1701_01282

open PaperLib PaperLib.OrderedSemigroup

section Characterizations

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

/-- **Theorem 4.2**: An $\mathcal{H}$-commutative ordered semigroup $S$ is regular if and only if
it is completely regular. -/
theorem thm_4_2 [IsHCommutativeOrderedSemigroup S] :
    IsRegularOrderedSemigroup S ↔ IsCompletelyRegularOrderedSemigroup S := by
  constructor
  · intro hReg
    refine ⟨fun a ↦ ?_⟩
    obtain ⟨x, hx⟩ := hReg.orderedRegular a
    obtain ⟨x', hx'⟩ := IsHCommutativeOrderedSemigroup.hComm x a
    obtain ⟨y', hy'⟩ := IsHCommutativeOrderedSemigroup.hComm a x
    refine ⟨x' * x * x * x * y', ?_⟩
    have h1 : a ≤ a * (x * a) * x * (a * x) * a := by
      calc
        a ≤ a * x * a := hx
        _ ≤ (a * x * a) * x * (a * x * a) :=
          mul_le_mul' (mul_le_mul_left hx x) hx
        _ = a * (x * a) * x * (a * x) * a := by simp only [mul_assoc]
    calc
      a ≤ a * (x * a) * x * (a * x) * a := h1
      _ ≤ a * (a * x' * x) * x * (x * y' * a) * a := by
        refine mul_le_mul_left ?_ a
        exact mul_le_mul' (mul_le_mul_left (mul_le_mul_right hx' a) x) hy'
      _ = a * a * (x' * x * x * x * y') * (a * a) := by simp only [mul_assoc]
  · intro hCR
    exact IsCompletelyRegularOrderedSemigroup.toIsRegularOrderedSemigroup S

/-- **Proposition 4.3**: For a semigroup $F$, the ordered semigroup $P_f(F)$ of nonempty finite
subsets of $F$ is a completely regular ordered semigroup if and only if $F$ is a completely
regular semigroup. -/
theorem prop_4_3 {F : Type*} [Semigroup F] :
    IsCompletelyRegularOrderedSemigroup (FiniteSubsets F) ↔ IsCompletelyRegularSemigroup F := by
  constructor
  · intro hCR a
    obtain ⟨X, hX⟩ := hCR.completelyRegular (FiniteSubsets.singleton a)
    have ha_mem : a ∈ (FiniteSubsets.singleton a).1 := Finset.mem_singleton_self a
    have hmem := hX ha_mem
    rw [FiniteSubsets.singleton_mul_singleton] at hmem
    rcases FiniteSubsets.mem_mul_iff.mp hmem with ⟨u, hu, v, hv, huv⟩
    rcases FiniteSubsets.mem_mul_iff.mp hu with ⟨w, hw, x, hx, hwx⟩
    have hv_eq : v = a * a := FiniteSubsets.mem_singleton_iff.mp hv
    have hw_eq : w = a * a := FiniteSubsets.mem_singleton_iff.mp hw
    refine ⟨x, ?_⟩
    calc
      a = u * v := huv.symm
      _ = w * x * v := by rw [hwx]
      _ = a * a * x * (a * a) := by rw [hw_eq, hv_eq]
  · intro hCR
    classical
    refine ⟨fun A ↦ ?_⟩
    let s : F → F := fun a ↦ Classical.choose (hCR a)
    have hs : ∀ a : F, a = a * a * s a * (a * a) := fun a ↦ Classical.choose_spec (hCR a)
    let X : FiniteSubsets F := ⟨A.1.image s, A.2.image s⟩
    refine ⟨X, fun a ha ↦ ?_⟩
    have haa : a * a ∈ (A * A).1 := FiniteSubsets.mem_mul_iff.mpr ⟨a, ha, a, ha, rfl⟩
    have hsa : s a ∈ X.1 := Finset.mem_image_of_mem s ha
    have hleft : a * a * s a ∈ (A * A * X).1 :=
      FiniteSubsets.mem_mul_iff.mpr ⟨a * a, haa, s a, hsa, rfl⟩
    have hfull : a * a * s a * (a * a) ∈ (A * A * X * (A * A)).1 :=
      FiniteSubsets.mem_mul_iff.mpr ⟨a * a * s a, hleft, a * a, haa, rfl⟩
    rwa [← hs a] at hfull

/-- Every group-like ordered semigroup is a completely regular ordered semigroup. -/
theorem isCompletelyRegularOrderedSemigroup_of_isGroupLikeOrderedSemigroup
    [IsGroupLikeOrderedSemigroup S] :
    IsCompletelyRegularOrderedSemigroup S := by
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨s, _, hs, _⟩ := IsGroupLikeOrderedSemigroup.exists_le_mul a (a * a)
  obtain ⟨_, t, _, ht⟩ := IsGroupLikeOrderedSemigroup.exists_le_mul s (a * a)
  exact ⟨t, hs.trans (mul_le_mul_left ht (a * a))⟩

/-- **Lemma 4.4**: In a completely regular ordered semigroup $S$, for every $a \in S$ there exists
$x \in S$ such that $a \leq a x a^2$ and $a \leq a^2 x a$. -/
theorem lemma_4_4 [IsCompletelyRegularOrderedSemigroup S] (a : S) :
    ∃ x : S, a ≤ a * x * (a * a) ∧ a ≤ (a * a) * x * a := by
  obtain ⟨t, ht⟩ := IsCompletelyRegularOrderedSemigroup.completelyRegular a
  refine ⟨a * t * (a * a) * t * a, ?_, ?_⟩
  · calc
      a ≤ a * a * t * (a * a) := ht
      _ = (a * a * t) * a * a := by simp only [mul_assoc]
      _ ≤ (a * a * t) * (a * a * t * (a * a)) * a :=
        mul_le_mul_left (mul_le_mul_right ht (a * a * t)) a
      _ = a * (a * t * (a * a) * t * a) * (a * a) := by simp only [mul_assoc]
  · calc
      a ≤ a * a * t * (a * a) := ht
      _ = a * a * (t * (a * a)) := by simp only [mul_assoc]
      _ ≤ a * (a * a * t * (a * a)) * (t * (a * a)) :=
        mul_le_mul_left (mul_le_mul_right ht a) (t * (a * a))
      _ = (a * a) * (a * t * (a * a) * t * a) * a := by simp only [mul_assoc]

/-- **Theorem 4.5**: Equivalent downward-closure characterizations of completely regular ordered
semigroups. -/
theorem thm_4_5 :
    List.TFAE
      [ IsCompletelyRegularOrderedSemigroup S,
        ∀ a : S,
          a ∈ downClosure {z : S | ∃ s : S, z = (a * a) * s * a} ∩
            downClosure {z : S | ∃ s : S, z = a * s * (a * a)},
        ∀ a : S,
          a ∈ downClosure {z : S | ∃ s : S, z = (a * a) * s * a} ∩
            downClosure {z : S | ∃ s : S, z = s * (a * a)},
        ∀ a : S,
          a ∈ downClosure {z : S | ∃ s : S, z = a * s * (a * a)} ∩
            downClosure {z : S | ∃ s : S, z = (a * a) * s},
        IsRegularOrderedSemigroup S ∧
          ∀ a : S,
            a ∈ downClosure {z : S | ∃ s : S, z = (a * a) * s} ∩
              downClosure {z : S | ∃ s : S, z = s * (a * a)} ] := by
  tfae_have 1 → 2 := by
    intro hCR a
    obtain ⟨x, hx₁, hx₂⟩ := lemma_4_4 a
    exact ⟨⟨(a * a) * x * a, ⟨x, rfl⟩, hx₂⟩, ⟨a * x * (a * a), ⟨x, rfl⟩, hx₁⟩⟩
  tfae_have 2 → 3 := by
    intro h a
    rcases h a with ⟨hL, _, ⟨s, rfl⟩, hR⟩
    refine ⟨hL, (a * s) * (a * a), ⟨a * s, rfl⟩, ?_⟩
    simpa only [mul_assoc] using hR
  tfae_have 2 → 4 := by
    intro h a
    rcases h a with ⟨⟨_, ⟨s, rfl⟩, hL⟩, hR⟩
    refine ⟨hR, (a * a) * (s * a), ⟨s * a, rfl⟩, ?_⟩
    simpa only [mul_assoc] using hL
  tfae_have 3 → 5 := by
    intro h
    refine ⟨⟨fun a ↦ ?_⟩, fun a ↦ ?_⟩
    · rcases (h a).1 with ⟨_, ⟨s, rfl⟩, hL⟩
      exact ⟨a * s, by simpa only [mul_assoc] using hL⟩
    · rcases h a with ⟨⟨_, ⟨s, rfl⟩, hL⟩, hR⟩
      exact ⟨⟨(a * a) * (s * a), ⟨s * a, rfl⟩, by simpa only [mul_assoc] using hL⟩, hR⟩
  tfae_have 4 → 5 := by
    intro h
    refine ⟨⟨fun a ↦ ?_⟩, fun a ↦ ?_⟩
    · rcases (h a).1 with ⟨_, ⟨s, rfl⟩, hR⟩
      exact ⟨s * a, by simpa only [mul_assoc] using hR⟩
    · rcases h a with ⟨⟨_, ⟨s, rfl⟩, hR⟩, hL⟩
      exact ⟨hL, ⟨(a * s) * (a * a), ⟨a * s, rfl⟩, by simpa only [mul_assoc] using hR⟩⟩
  tfae_have 5 → 1 := by
    rintro ⟨hReg, h⟩
    refine ⟨fun a ↦ ?_⟩
    obtain ⟨z, hz⟩ := hReg.orderedRegular a
    rcases (h a).1 with ⟨_, ⟨x, rfl⟩, hx⟩
    rcases (h a).2 with ⟨_, ⟨y, rfl⟩, hy⟩
    refine ⟨x * z * y, ?_⟩
    calc
      a ≤ a * z * a := hz
      _ ≤ ((a * a) * x) * z * (y * (a * a)) := mul_le_mul' (mul_le_mul_left hx z) hy
      _ = a * a * (x * z * y) * (a * a) := by simp only [mul_assoc]
  tfae_finish

private theorem mul_le_expansion_left {a t : S} (ht : a ≤ a * a * t * (a * a)) :
    a ≤ a * a * a * t * (a * a) * t * (a * a) := by
  calc
    a ≤ a * a * t * (a * a) := ht
    _ = a * a * (t * (a * a)) := by simp only [mul_assoc]
    _ ≤ a * (a * a * t * (a * a)) * (t * (a * a)) :=
      mul_le_mul_left (mul_le_mul_right ht a) (t * (a * a))
    _ = a * a * a * t * (a * a) * t * (a * a) := by simp only [mul_assoc]

private theorem mul_le_expansion_right {a t : S} (ht : a ≤ a * a * t * (a * a)) :
    a ≤ a * a * t * (a * a) * t * (a * a * a) := by
  calc
    a ≤ a * a * t * (a * a) := ht
    _ = (a * a * t) * a * a := by simp only [mul_assoc]
    _ ≤ (a * a * t) * (a * a * t * (a * a)) * a :=
      mul_le_mul_left (mul_le_mul_right ht (a * a * t)) a
    _ = a * a * t * (a * a) * t * (a * a * a) := by simp only [mul_assoc]

private theorem exists_orderedInverse_full_of_completelyRegular
    [IsCompletelyRegularOrderedSemigroup S] (a : S) :
    ∃ a' ∈ orderedInverses a,
      greenH a a' ∧
        a ≤ a * a' * a ∧
        a ≤ (a * a) * a' ∧
        a ≤ a' * (a * a) ∧
        ∃ u v : S, a * a' ≤ a' * u * a ∧ a' * a ≤ a * v * a' := by
  obtain ⟨t, ht⟩ := IsCompletelyRegularOrderedSemigroup.completelyRegular a
  let a' : S := a * a * t * (a * a) * t * (a * a) * t * (a * a)
  have h1 : a ≤ a * a * a * t * (a * a) * t * (a * a) := mul_le_expansion_left ht
  have ha_mid : a ≤ a * a' * a := by
    calc
      a ≤ a * a * a * t * (a * a) * t * (a * a) := h1
      _ = (a * a * a * t * (a * a) * t) * a * a := by simp only [mul_assoc]
      _ ≤ (a * a * a * t * (a * a) * t) * (a * a * t * (a * a)) * a :=
        mul_le_mul_left (mul_le_mul_right ht _) a
      _ = a * a' * a := by simp only [a', mul_assoc]
  have ha_left : a ≤ (a * a) * a' := by
    calc
      a ≤ a * a * a * t * (a * a) * t * (a * a) := h1
      _ = (a * a) * a * (t * (a * a) * t * (a * a)) := by simp only [mul_assoc]
      _ ≤ (a * a) * (a * a * t * (a * a)) * (t * (a * a) * t * (a * a)) :=
        mul_le_mul_left (mul_le_mul_right ht (a * a)) _
      _ = (a * a) * a' := by simp only [a', mul_assoc]
  have ha_right : a ≤ a' * (a * a) := by
    calc
      a ≤ a * a * t * (a * a) * t * (a * a * a) := mul_le_expansion_right ht
      _ = (a * a * t * (a * a) * t) * a * (a * a) := by simp only [mul_assoc]
      _ ≤ (a * a * t * (a * a) * t) * (a * a * t * (a * a)) * (a * a) :=
        mul_le_mul_left (mul_le_mul_right ht _) (a * a)
      _ = a' * (a * a) := by simp only [a', mul_assoc]
  have ha'_inv : a' ≤ a' * a * a' := by
    calc
      a' = (a * a * t * (a * a) * t * (a * a) * t * a) * a := by simp only [a', mul_assoc]
      _ ≤ (a * a * t * (a * a) * t * (a * a) * t * a) * ((a * a) * a') :=
        mul_le_mul_right ha_left _
      _ = a' * a * a' := by simp only [a', mul_assoc]
  have hmem : a' ∈ orderedInverses a := ⟨ha_mid, ha'_inv⟩
  have hL : greenL a a' := by
    rw [greenL_iff_exists_le]
    refine ⟨⟨a * a, ha_left⟩, ⟨a * a * t * (a * a) * t * (a * a) * t * a, ?_⟩⟩
    simp only [a', mul_assoc, le_rfl]
  have hR : greenR a a' := by
    rw [greenR_iff_exists_le]
    refine ⟨⟨a * a, ha_right⟩, ⟨a * t * (a * a) * t * (a * a) * t * (a * a), ?_⟩⟩
    simp only [a', mul_assoc, le_rfl]
  have hu : a * a' ≤ a' * (a * a * (a * a * t * (a * a) * t * (a * a) * t * a)) * a := by
    calc
      a * a' ≤ (a' * (a * a)) * a' := mul_le_mul_left ha_right a'
      _ = a' * (a * a * (a * a * t * (a * a) * t * (a * a) * t * a)) * a := by
        simp only [a', mul_assoc]
  have hv : a' * a ≤ a * (a * t * (a * a) * t * (a * a) * t * (a * a) * (a * a)) * a' := by
    calc
      a' * a ≤ a' * ((a * a) * a') := mul_le_mul_right ha_left a'
      _ = a * (a * t * (a * a) * t * (a * a) * t * (a * a) * (a * a)) * a' := by
        simp only [a', mul_assoc]
  exact ⟨a', hmem, ⟨hL, hR⟩, ha_mid, ha_left, ha_right,
    a * a * (a * a * t * (a * a) * t * (a * a) * t * a),
    a * t * (a * a) * t * (a * a) * t * (a * a) * (a * a), hu, hv⟩

/-- In a completely regular ordered semigroup $S$, every element $a \in S$ possesses an ordered
inverse $a' \in V_\leq(a)$ in the same $\mathcal{H}$-class as $a$ satisfying $a \leq a a' a$,
$a \leq a^2 a'$, and $a \leq a' a^2$. -/
theorem exists_orderedInverse_greenH_of_completelyRegular
    [IsCompletelyRegularOrderedSemigroup S] (a : S) :
    ∃ a' ∈ orderedInverses a,
      greenH a a' ∧ a ≤ a * a' * a ∧ a ≤ (a * a) * a' ∧ a ≤ a' * (a * a) := by
  obtain ⟨a', hmem, hH, hmid, hleft, hright, _⟩ :=
    exists_orderedInverse_full_of_completelyRegular a
  exact ⟨a', hmem, hH, hmid, hleft, hright⟩

/-- **Theorem 4.6**: An ordered semigroup $S$ is completely regular if and only if every element
$a \in S$ admits an ordered inverse $a' \in V_\leq(a)$ together with $u, v \in S$ such that
$a a' \leq a' u a$ and $a' a \leq a v a'$. -/
theorem thm_4_6 :
    IsCompletelyRegularOrderedSemigroup S ↔
      ∀ a : S, ∃ a' ∈ orderedInverses a, ∃ u v : S,
        a * a' ≤ a' * u * a ∧ a' * a ≤ a * v * a' := by
  constructor
  · intro hCR a
    obtain ⟨a', hmem, _, _, _, _, u, v, hu, hv⟩ :=
      exists_orderedInverse_full_of_completelyRegular a
    exact ⟨a', hmem, u, v, hu, hv⟩
  · intro h
    refine ⟨fun a ↦ ?_⟩
    obtain ⟨a', ⟨ha, _⟩, u, v, hu, hv⟩ := h a
    refine ⟨v * a' * a' * a' * u, ?_⟩
    have h1 : a ≤ a * (a' * a) * a' * (a * a') * a := by
      calc
        a ≤ a * a' * a := ha
        _ ≤ (a * a' * a) * a' * (a * a' * a) :=
          mul_le_mul' (mul_le_mul_left ha a') ha
        _ = a * (a' * a) * a' * (a * a') * a := by simp only [mul_assoc]
    calc
      a ≤ a * (a' * a) * a' * (a * a') * a := h1
      _ ≤ a * (a * v * a') * a' * (a' * u * a) * a := by
        refine mul_le_mul_left ?_ a
        exact mul_le_mul' (mul_le_mul_left (mul_le_mul_right hv a) a') hu
      _ = a * a * (v * a' * a' * a' * u) * (a * a) := by simp only [mul_assoc]

end Characterizations

section StructureOfCompletelyRegular

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

/-- First part of **Lemma 4.7**: In a completely regular ordered semigroup $S$, every
$\mathcal{H}$-class is closed under multiplication (hence an ordered subsemigroup). -/
theorem lemma_4_7_mul_mem [IsCompletelyRegularOrderedSemigroup S] (c : S) :
    ∀ ⦃a b : S⦄, a ∈ relClass greenH c → b ∈ relClass greenH c → a * b ∈ relClass greenH c := by
  intro a b ha hb
  have hab : greenH a b := greenH_trans (greenH_symm ha) hb
  obtain ⟨⟨_, _⟩, ⟨y, hy⟩⟩ := (greenL_iff_exists_le a b).mp hab.1
  obtain ⟨⟨u, hu⟩, ⟨_, _⟩⟩ := (greenR_iff_exists_le a b).mp hab.2
  have hCR := (thm_4_6 (S := S)).mp inferInstance
  obtain ⟨b', ⟨hb_inv, _⟩, x₁, _, hx₁, _⟩ := hCR b
  obtain ⟨a', ⟨ha_inv, _⟩, _, x₂, _, hx₂⟩ := hCR a
  have hLab : greenL (a * b) b := by
    rw [greenL_iff_exists_le]
    refine ⟨⟨a, le_rfl⟩, ⟨b' * x₁ * y, ?_⟩⟩
    calc
      b ≤ b * b' * b := hb_inv
      _ ≤ (b' * x₁ * b) * b := mul_le_mul_left hx₁ b
      _ ≤ (b' * x₁ * (y * a)) * b :=
        mul_le_mul_left (mul_le_mul_right hy (b' * x₁)) b
      _ = (b' * x₁ * y) * (a * b) := by simp only [mul_assoc]
  have hRab : greenR (a * b) a := by
    rw [greenR_iff_exists_le]
    refine ⟨⟨b, le_rfl⟩, ⟨u * x₂ * a', ?_⟩⟩
    calc
      a ≤ a * a' * a := ha_inv
      _ = a * (a' * a) := mul_assoc a a' a
      _ ≤ a * (a * x₂ * a') := mul_le_mul_right hx₂ a
      _ ≤ a * ((b * u) * x₂ * a') :=
        mul_le_mul_right (mul_le_mul_left (mul_le_mul_left hu x₂) a') a
      _ = (a * b) * (u * x₂ * a') := by simp only [mul_assoc]
  exact ⟨greenL_trans hb.1 (greenL_symm hLab), greenR_trans ha.2 (greenR_symm hRab)⟩

/-- Second part of **Lemma 4.7** (strengthened with `h ∈ orderedInverses a`): For every element
$a$ in an $\mathcal{H}$-class $H$ of a completely regular ordered semigroup $S$, there exists
$h \in H \cap V_\leq(a)$ such that $a \leq a h a$, $a \leq a^2 h$, and $a \leq h a^2$. -/
theorem lemma_4_7_exists_h [IsCompletelyRegularOrderedSemigroup S] (c : S) :
    ∀ ⦃a : S⦄, a ∈ relClass greenH c →
      ∃ h ∈ relClass greenH c,
        h ∈ orderedInverses a ∧ a ≤ a * h * a ∧ a ≤ (a * a) * h ∧ a ≤ h * (a * a) := by
  intro a ha
  obtain ⟨h, hmem, hH, hmid, hleft, hright⟩ :=
    exists_orderedInverse_greenH_of_completelyRegular a
  exact ⟨h, greenH_trans ha hH, hmem, hmid, hleft, hright⟩

/-- **Lemma 4.7**: In a completely regular ordered semigroup $S$, every $\mathcal{H}$-class $H$ is
an ordered subsemigroup of $S$, and for every $a \in H$ there exists $h \in H$ such that
$a \leq a h a$, $a \leq a^2 h$, and $a \leq h a^2$. -/
theorem lemma_4_7 [IsCompletelyRegularOrderedSemigroup S] (c : S) :
    (∀ ⦃a b : S⦄, a ∈ relClass greenH c → b ∈ relClass greenH c → a * b ∈ relClass greenH c) ∧
      ∀ ⦃a : S⦄, a ∈ relClass greenH c →
        ∃ h ∈ relClass greenH c, a ≤ a * h * a ∧ a ≤ (a * a) * h ∧ a ≤ h * (a * a) := by
  refine ⟨lemma_4_7_mul_mem c, fun a ha ↦ ?_⟩
  obtain ⟨h, hh, _, hmid, hleft, hright⟩ := lemma_4_7_exists_h c ha
  exact ⟨h, hh, hmid, hleft, hright⟩

/-- Direction $(1) \Rightarrow (2)$ of **Theorem 4.8**: In a completely regular ordered semigroup,
every $\mathcal{H}$-class is a group-like ordered subsemigroup. -/
theorem isGroupLikeSubsemigroup_greenHClass [IsCompletelyRegularOrderedSemigroup S] (c : S) :
    IsGroupLikeSubsemigroup (relClass greenH c) := by
  refine ⟨⟨c, greenH_refl c⟩, lemma_4_7_mul_mem c, fun a b ha hb ↦ ?_⟩
  have hab : greenH a b := greenH_trans (greenH_symm ha) hb
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := (greenL_iff_exists_le a b).mp hab.1
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := (greenR_iff_exists_le a b).mp hab.2
  obtain ⟨t, ht⟩ := IsCompletelyRegularOrderedSemigroup.completelyRegular a
  obtain ⟨s, hs⟩ := IsCompletelyRegularOrderedSemigroup.completelyRegular b
  have ha_left3 : a ≤ a * a * a * t * (a * a) * t * (a * a) := mul_le_expansion_left ht
  have ha_right3 : a ≤ a * a * t * (a * a) * t * (a * a * a) := mul_le_expansion_right ht
  have hb_left3 : b ≤ b * b * b * s * (b * b) * s * (b * b) := mul_le_expansion_left hs
  have hb_right3 : b ≤ b * b * s * (b * b) * s * (b * b * b) := mul_le_expansion_right hs
  constructor
  · let h : S := a * a * t * (a * a) * t * (a * a) * x * (b * b) * s * (b * b) * s * (b * b)
    have ha_le : a ≤ h * b := by
      calc
        a ≤ a * a * t * (a * a) * t * (a * a * a) := ha_right3
        _ = (a * a * t * (a * a) * t * (a * a)) * a := by simp only [mul_assoc]
        _ ≤ (a * a * t * (a * a) * t * (a * a)) * (x * b) := mul_le_mul_right hx _
        _ = (a * a * t * (a * a) * t * (a * a) * x) * b := by simp only [mul_assoc]
        _ ≤ (a * a * t * (a * a) * t * (a * a) * x) * (b * b * s * (b * b) * s * (b * b * b)) :=
          mul_le_mul_right hb_right3 _
        _ = h * b := by simp only [h, mul_assoc]
    have hR : greenR h a := by
      rw [greenR_iff_exists_le]
      refine ⟨⟨a * t * (a * a) * t * (a * a) * x * (b * b) * s * (b * b) * s * (b * b), ?_⟩,
        ⟨b, ha_le⟩⟩
      simp only [h, mul_assoc, le_rfl]
    have hL : greenL h b := by
      rw [greenL_iff_exists_le]
      refine ⟨⟨a * a * t * (a * a) * t * (a * a) * x * (b * b) * s * (b * b) * s * b, ?_⟩,
        ⟨b * y, ?_⟩⟩
      · simp only [h, mul_assoc, le_rfl]
      · calc
          b ≤ b * b * b * s * (b * b) * s * (b * b) := hb_left3
          _ = b * b * (b * s * (b * b) * s * (b * b)) := by simp only [mul_assoc]
          _ ≤ b * (y * a) * (b * s * (b * b) * s * (b * b)) :=
            mul_le_mul_left (mul_le_mul_right hy b) _
          _ = (b * y) * a * (b * s * (b * b) * s * (b * b)) := by simp only [mul_assoc]
          _ ≤ (b * y) * (a * a * t * (a * a) * t * (a * a * a)) *
              (b * s * (b * b) * s * (b * b)) :=
            mul_le_mul_left (mul_le_mul_right ha_right3 (b * y)) _
          _ = (b * y * (a * a * t * (a * a) * t * (a * a))) * a *
              (b * s * (b * b) * s * (b * b)) := by simp only [mul_assoc]
          _ ≤ (b * y * (a * a * t * (a * a) * t * (a * a))) * (x * b) *
              (b * s * (b * b) * s * (b * b)) :=
            mul_le_mul_left (mul_le_mul_right hx _) _
          _ = (b * y) * h := by simp only [h, mul_assoc]
    exact ⟨h, ⟨greenL_trans hb.1 (greenL_symm hL), greenR_trans ha.2 (greenR_symm hR)⟩, ha_le⟩
  · let h' : S := b * b * s * (b * b) * s * (b * b) * u * (a * a) * t * (a * a) * t * (a * a)
    have ha_le : a ≤ b * h' := by
      calc
        a ≤ a * a * a * t * (a * a) * t * (a * a) := ha_left3
        _ = a * (a * a * t * (a * a) * t * (a * a)) := by simp only [mul_assoc]
        _ ≤ (b * u) * (a * a * t * (a * a) * t * (a * a)) := mul_le_mul_left hu _
        _ = b * (u * (a * a * t * (a * a) * t * (a * a))) := by simp only [mul_assoc]
        _ ≤ (b * b * b * s * (b * b) * s * (b * b)) *
            (u * (a * a * t * (a * a) * t * (a * a))) := mul_le_mul_left hb_left3 _
        _ = b * h' := by simp only [h', mul_assoc]
    have hL : greenL h' a := by
      rw [greenL_iff_exists_le]
      refine ⟨⟨b * b * s * (b * b) * s * (b * b) * u * (a * a) * t * (a * a) * t * a, ?_⟩,
        ⟨b, ha_le⟩⟩
      simp only [h', mul_assoc, le_rfl]
    have hR : greenR h' b := by
      rw [greenR_iff_exists_le]
      refine ⟨⟨b * s * (b * b) * s * (b * b) * u * (a * a) * t * (a * a) * t * (a * a), ?_⟩,
        ⟨v * b, ?_⟩⟩
      · simp only [h', mul_assoc, le_rfl]
      · calc
          b ≤ b * b * s * (b * b) * s * (b * b * b) := hb_right3
          _ = (b * b * s * (b * b) * s * b) * b * b := by simp only [mul_assoc]
          _ ≤ (b * b * s * (b * b) * s * b) * (a * v) * b :=
            mul_le_mul_left (mul_le_mul_right hv _) b
          _ = (b * b * s * (b * b) * s * b) * a * (v * b) := by simp only [mul_assoc]
          _ ≤ (b * b * s * (b * b) * s * b) *
              (a * a * a * t * (a * a) * t * (a * a)) * (v * b) :=
            mul_le_mul_left (mul_le_mul_right ha_left3 _) (v * b)
          _ = (b * b * s * (b * b) * s * b) * a *
              (a * a * t * (a * a) * t * (a * a) * (v * b)) := by simp only [mul_assoc]
          _ ≤ (b * b * s * (b * b) * s * b) * (b * u) *
              (a * a * t * (a * a) * t * (a * a) * (v * b)) :=
            mul_le_mul_left (mul_le_mul_right hu _) _
          _ = h' * (v * b) := by simp only [h', mul_assoc]
    exact ⟨h', ⟨greenL_trans ha.1 (greenL_symm hL), greenR_trans hb.2 (greenR_symm hR)⟩, ha_le⟩

/-- Direction $(3) \Rightarrow (1)$ of **Theorem 4.8**: An ordered semigroup that is a union of
group-like ordered subsemigroups is completely regular. -/
theorem isCompletelyRegular_of_union_groupLike (ℱ : Set (Set S))
    (hℱ : ∀ G ∈ ℱ, IsGroupLikeSubsemigroup G) (huniv : ⋃₀ ℱ = Set.univ) :
    IsCompletelyRegularOrderedSemigroup S := by
  refine ⟨fun a ↦ ?_⟩
  have ha_univ : a ∈ ⋃₀ ℱ := by
    rw [huniv]
    trivial
  rcases ha_univ with ⟨G, hG, haG⟩
  obtain ⟨_, hmul, hgl⟩ := hℱ G hG
  have ha2G : a * a ∈ G := hmul haG haG
  obtain ⟨⟨s, hsG, hs⟩, _⟩ := hgl haG ha2G
  obtain ⟨_, ⟨t, htG, ht⟩⟩ := hgl hsG ha2G
  exact ⟨t, hs.trans (mul_le_mul_left ht (a * a))⟩

/-- **Theorem 4.8**: An ordered semigroup $S$ is completely regular if and only if each
$\mathcal{H}$-class is a group-like ordered subsemigroup, if and only if $S$ is a union of
group-like ordered subsemigroups. -/
theorem thm_4_8 :
    List.TFAE
      [ IsCompletelyRegularOrderedSemigroup S,
        ∀ c : S, IsGroupLikeSubsemigroup (relClass greenH c),
        ∃ ℱ : Set (Set S), (∀ G ∈ ℱ, IsGroupLikeSubsemigroup G) ∧ ⋃₀ ℱ = Set.univ ] := by
  tfae_have 1 → 2 := by
    intro hCR c
    exact isGroupLikeSubsemigroup_greenHClass (S := S) c
  tfae_have 2 → 3 := by
    intro h
    refine ⟨Set.range (fun c : S ↦ relClass greenH c), ?_, ?_⟩
    · rintro _ ⟨c, rfl⟩
      exact h c
    · ext a
      simp only [Set.mem_sUnion, Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨relClass greenH a, ⟨a, rfl⟩, greenH_refl a⟩
  tfae_have 3 → 1 := by
    rintro ⟨ℱ, hℱ, huniv⟩
    exact isCompletelyRegular_of_union_groupLike ℱ hℱ huniv
  tfae_finish

end StructureOfCompletelyRegular

end Papers.arxiv_1701_01282
