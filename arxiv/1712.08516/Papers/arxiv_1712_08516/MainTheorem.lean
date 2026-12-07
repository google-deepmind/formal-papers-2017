module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hans-Jürgen Bandelt and Maurice Pouzet,
"A syntactic approach to the MacNeille completion of $\Lambda^{\ast}$, the free monoid over an
ordered alphabet $\Lambda$", arXiv:1712.08516 (v2), https://arxiv.org/abs/1712.08516.
Original paper copyright (c) 2017 Hans-Jürgen Bandelt and Maurice Pouzet, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1712_08516.ClosedLowerSets
public import Papers.arxiv_1712_08516.SyntacticRules

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Syntactic Characterization of MacNeille Closed Upper Sets of $\Lambda^{\ast}$

Formalization of the main syntactic closure and characterization theorem in Section 4 (*Closed upper
sets*, lines 860–973) of Hans-Jürgen Bandelt and Maurice Pouzet, *A syntactic approach to the
MacNeille completion of $\Lambda^{\ast}$, the free monoid over an ordered alphabet $\Lambda$*
(`arXiv:1712.08516v2`), establishing:

1. **Coincidence of MacNeille and syntactic upper closures on finite nonempty word sets**: when the
   partially ordered alphabet $\Lambda$ is a conditional meet-semilattice in which every pair of
   elements bounded below has an upper bound, the syntactic closure $[Y]$ of any finite nonempty
   subset $Y \subseteq \Lambda^{\ast}$ is MacNeille closed, so $Y^{\nabla\Delta} = [Y]$.
2. **Syntactic characterization of all MacNeille closed upper sets**: if, in addition, $\Lambda$ is
   well-founded, then a nonempty subset $Z \subseteq \Lambda^{\ast}$ (and, over a nonempty alphabet
   $\Lambda$, an arbitrary subset $Z \subseteq \Lambda^{\ast}$) is a MacNeille closed upper set if
   and only if $Z$ is an upper set stable under the cancellation, reduction, permutation, and meet
   rules.

## Main declarations

- `FreeOrderedMonoid.isMacNeilleClosedUpper_syntacticClosure_finset`,
  `FreeOrderedMonoid.isMacNeilleClosedUpper_syntacticClosure_of_finite`,
  `FreeOrderedMonoid.macNeilleUpperClosure_eq_syntacticClosure_finset`,
  `FreeOrderedMonoid.macNeilleUpperClosure_eq_syntacticClosure`: MacNeille closedness of $[Y]$ and
  the identity $Y^{\nabla\Delta} = [Y]$ for finite nonempty word sets $Y \subseteq \Lambda^{\ast}$.
- `FreeOrderedMonoid.isMacNeilleClosedUpper_iff_isSyntacticallyStable_of_nonempty`,
  `FreeOrderedMonoid.isMacNeilleClosedUpper_iff_isSyntacticallyStable`: characterization of
  MacNeille closed upper sets of $\Lambda^{\ast}$ as syntactically stable upper sets when $\Lambda$
  is well-founded.

## Source correspondence

- `arXiv:1712.08516v2`, Section 4, Theorem 4.4 (lines 860–973):
  `FreeOrderedMonoid.isMacNeilleClosedUpper_syntacticClosure_finset`,
  `FreeOrderedMonoid.isMacNeilleClosedUpper_syntacticClosure_of_finite`,
  `FreeOrderedMonoid.macNeilleUpperClosure_eq_syntacticClosure_finset`,
  `FreeOrderedMonoid.macNeilleUpperClosure_eq_syntacticClosure`,
  `FreeOrderedMonoid.isMacNeilleClosedUpper_iff_isSyntacticallyStable_of_nonempty`,
  `FreeOrderedMonoid.isMacNeilleClosedUpper_iff_isSyntacticallyStable`.

-/

@[expose] public section

namespace Papers.arxiv_1712_08516

open scoped Pointwise

namespace FreeOrderedMonoid

/-! ### 1. Finite bounded-below meets and upper bounds in the alphabet -/

section FiniteAlphabetBounds
variable {Λ : Type*} [PartialOrder Λ]

private lemma isGLB_pair_left_of_le {a b : Λ} (h : a ≤ b) : IsGLB ({a, b} : Set Λ) a :=
  ⟨by rintro x (rfl | rfl); exacts [le_rfl, h], fun c hc ↦ hc (Set.mem_insert a {b})⟩

private lemma isGLB_pair_right_of_le {a b : Λ} (h : b ≤ a) : IsGLB ({a, b} : Set Λ) b :=
  ⟨by rintro x (rfl | rfl); exacts [h, le_rfl], fun c hc ↦ hc (Set.mem_insert_of_mem a rfl)⟩

private lemma exists_isGLB_finset_of_bddBelow (hMeet : IsConditionalMeetSemilattice Λ)
    {S : Finset Λ} (hS_ne : S.Nonempty) (hS_bdd : BddBelow (S : Set Λ)) :
    ∃ m : Λ, IsGLB (S : Set Λ) m := by
  classical
  induction hS_ne using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.coe_singleton] using ⟨a, isGLB_singleton⟩
  | cons a s ha hs_ne ih =>
    rw [Finset.coe_cons] at hS_bdd ⊢
    obtain ⟨m₀, hm₀⟩ := ih (hS_bdd.mono (Set.subset_insert a (s : Set Λ)))
    obtain ⟨c, hc⟩ := hS_bdd
    have hca : c ≤ a := hc (Set.mem_insert a _)
    have hcm₀ : c ≤ m₀ := hm₀.2 fun x hx ↦ hc (Set.mem_insert_of_mem a hx)
    have hbdd_pair : BddBelow ({a, m₀} : Set Λ) :=
      ⟨c, by rintro x (rfl | rfl); exacts [hca, hcm₀]⟩
    obtain ⟨m, hm⟩ := isConditionalMeetSemilattice_iff.mp hMeet hbdd_pair
    refine ⟨m, ⟨?_, fun l hl ↦ ?_⟩⟩
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with hxa | hxs
      · exact hxa ▸ hm.1 (Set.mem_insert a {m₀})
      · exact (hm.1 (Set.mem_insert_of_mem a rfl)).trans (hm₀.1 hxs)
    · have hla : l ≤ a := hl (Set.mem_insert a _)
      have hlm₀ : l ≤ m₀ := hm₀.2 fun x hx ↦ hl (Set.mem_insert_of_mem a hx)
      exact hm.2 fun x hx ↦ by
        rcases Set.mem_insert_iff.mp hx with hxa | hxm₀
        · exact hxa ▸ hla
        · exact (Set.mem_singleton_iff.mp hxm₀) ▸ hlm₀

private lemma of_glb_mul_mem_of_forall_mem (hMeet : IsConditionalMeetSemilattice Λ)
    {Z : Set (FreeOrderedMonoid Λ)} (hZ_meet : IsMeetStable Z)
    {S : Finset Λ} (hS_ne : S.Nonempty) {m : Λ} (hm : IsGLB (S : Set Λ) m)
    {x : FreeOrderedMonoid Λ} (hx : ∀ s ∈ S, of s * x ∈ Z) :
    of m * x ∈ Z := by
  classical
  induction hS_ne using Finset.Nonempty.cons_induction generalizing m with
  | singleton a =>
    rw [Finset.coe_singleton] at hm
    have hma : m = a := hm.unique isGLB_singleton
    exact hma ▸ hx a (Finset.mem_singleton_self a)
  | cons a s ha hs_ne ih =>
    rw [Finset.coe_cons] at hm
    have hs_bdd : BddBelow (s : Set Λ) :=
      ⟨m, fun b hb ↦ hm.1 (Set.mem_insert_of_mem a hb)⟩
    obtain ⟨m₀, hm₀⟩ := exists_isGLB_finset_of_bddBelow hMeet hs_ne hs_bdd
    have hm₀_mem : of m₀ * x ∈ Z := ih hm₀ fun b hb ↦ hx b (Finset.mem_cons_of_mem hb)
    have ha_mem : of a * x ∈ Z := hx a (Finset.mem_cons_self a s)
    have hm_pair : IsGLB ({a, m₀} : Set Λ) m := by
      refine ⟨?_, fun l hl ↦ hm.2 ?_⟩
      · intro b hb
        rcases Set.mem_insert_iff.mp hb with hba | hbm₀
        · exact hba ▸ hm.1 (Set.mem_insert a _)
        · rw [Set.mem_singleton_iff.mp hbm₀]
          exact hm₀.2 fun c hc ↦ hm.1 (Set.mem_insert_of_mem a hc)
      · intro b hb
        rcases Set.mem_insert_iff.mp hb with hba | hbs
        · exact hba ▸ hl (Set.mem_insert a {m₀})
        · exact (hl (Set.mem_insert_of_mem a rfl)).trans (hm₀.1 hbs)
    by_cases ham₀ : a ≤ m₀
    · exact (hm_pair.unique (isGLB_pair_left_of_le ham₀)) ▸ ha_mem
    · by_cases hm₀a : m₀ ≤ a
      · exact (hm_pair.unique (isGLB_pair_right_of_le hm₀a)) ▸ hm₀_mem
      · have hinc : AreIncomparable a m₀ := areIncomparable_iff.mpr ⟨ham₀, hm₀a⟩
        have ha1 : 1 * of a * x ∈ Z := by simpa only [one_mul] using ha_mem
        have hm₀1 : 1 * of m₀ * x ∈ Z := by simpa only [one_mul] using hm₀_mem
        simpa only [one_mul] using isMeetStable_iff.mp hZ_meet hinc hm_pair ha1 hm₀1

private lemma exists_glb_and_incompatible_of_not_bddBelow
    (hMeet : IsConditionalMeetSemilattice Λ)
    {K : Finset Λ} (hK_ne : K.Nonempty) (hK_nbdd : ¬ BddBelow (K : Set Λ)) :
    ∃ (S : Finset Λ) (m μ : Λ),
      S.Nonempty ∧ S ⊆ K ∧ IsGLB (S : Set Λ) m ∧ μ ∈ K ∧ AreIncompatible m μ := by
  classical
  let B : Finset (Finset Λ) := K.powerset.filter fun S ↦ S.Nonempty ∧ BddBelow (S : Set Λ)
  obtain ⟨δ₀, hδ₀⟩ := hK_ne
  have hB_ne : B.Nonempty :=
    ⟨{δ₀}, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hδ₀),
        Finset.singleton_nonempty δ₀, δ₀,
        fun x hx ↦ (Finset.mem_singleton.mp (Finset.mem_coe.mp hx)).symm.le⟩⟩
  obtain ⟨S, hSB, hS_max⟩ := B.exists_maximal hB_ne
  obtain ⟨hSK_pow, hS_ne, hS_bdd⟩ := Finset.mem_filter.mp hSB
  have hSK : S ⊆ K := Finset.mem_powerset.mp hSK_pow
  obtain ⟨m, hm⟩ := exists_isGLB_finset_of_bddBelow hMeet hS_ne hS_bdd
  have hdiff_ne : (K \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact fun hKS ↦ hK_nbdd (le_antisymm hSK hKS ▸ hS_bdd)
  obtain ⟨μ, hμ_diff⟩ := hdiff_ne
  obtain ⟨hμK, hμnS⟩ := Finset.mem_sdiff.mp hμ_diff
  refine ⟨S, m, μ, hS_ne, hSK, hm, hμK, areIncompatible_iff.mpr fun ⟨c, hc⟩ ↦ ?_⟩
  have hcm : c ≤ m := hc (Set.mem_insert m {μ})
  have hcμ : c ≤ μ := hc (Set.mem_insert_of_mem m rfl)
  have hins_B : insert μ S ∈ B := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hμK hSK),
        Finset.insert_nonempty μ S, c, ?_⟩
    rw [Finset.coe_insert]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hxμ | hxS
    · exact hxμ ▸ hcμ
    · exact hcm.trans (hm.1 hxS)
  exact hμnS (hS_max hins_B (Finset.subset_insert μ S) (Finset.mem_insert_self μ S))

private lemma exists_upperBound_finset
    (hUpper : ∀ ⦃a b : Λ⦄, BddBelow ({a, b} : Set Λ) → BddAbove ({a, b} : Set Λ))
    {K : Finset Λ} (hK_ne : K.Nonempty) {α : Λ} (hα : α ∈ lowerBounds (K : Set Λ)) :
    ∃ β : Λ, β ∈ upperBounds (K : Set Λ) := by
  classical
  induction hK_ne using Finset.Nonempty.cons_induction with
  | singleton δ =>
    exact ⟨δ, fun x hx ↦ (Finset.mem_singleton.mp (Finset.mem_coe.mp hx)).le⟩
  | cons δ s hδ hs_ne ih =>
    rw [Finset.coe_cons] at hα ⊢
    obtain ⟨β₀, hβ₀⟩ := ih fun x hx ↦ hα (Set.mem_insert_of_mem δ hx)
    obtain ⟨s₀, hs₀⟩ := hs_ne
    have hαδ : α ≤ δ := hα (Set.mem_insert δ _)
    have hαβ₀ : α ≤ β₀ := (hα (Set.mem_insert_of_mem δ hs₀)).trans (hβ₀ hs₀)
    obtain ⟨β, hβ⟩ := hUpper ⟨α, fun x hx ↦ by
      rcases Set.mem_insert_iff.mp hx with hxδ | hxβ₀
      · exact hxδ ▸ hαδ
      · exact (Set.mem_singleton_iff.mp hxβ₀) ▸ hαβ₀⟩
    refine ⟨β, fun x hx ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hx with hxδ | hxs
    · exact hxδ ▸ hβ (Set.mem_insert δ {β₀})
    · exact (hβ₀ hxs).trans (hβ (Set.mem_insert_of_mem δ rfl))

end FiniteAlphabetBounds

/-! ### 2. Front-letter stripping, word tails, and Case 3 compound-rule step -/

section WordStrippingAndCompoundStep

private lemma sum_image_le_sum {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (g : β → ℕ) :
    ∑ b ∈ s.image f, g b ≤ ∑ a ∈ s, g (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hfa : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hfa]
      exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert hfa]
      exact Nat.add_le_add_left ih (g (f a))

private def totalLength {Λ : Type*} (Y : Finset (FreeOrderedMonoid Λ)) : ℕ :=
  ∑ y ∈ Y, y.length

private def frontLetters {Λ : Type*} [DecidableEq Λ]
    (Y : Finset (FreeOrderedMonoid Λ)) : Finset Λ :=
  Y.biUnion fun y ↦ (y.toList.take 1).toFinset

private lemma mem_frontLetters_iff {Λ : Type*} [DecidableEq Λ]
    {Y : Finset (FreeOrderedMonoid Λ)} {δ : Λ} :
    δ ∈ frontLetters Y ↔ ∃ x : FreeOrderedMonoid Λ, of δ * x ∈ Y := by
  simp only [frontLetters, Finset.mem_biUnion, List.mem_toFinset]
  constructor
  · rintro ⟨y, hy, hδ⟩
    induction y using FreeOrderedMonoid.inductionOn with
    | one => simp at hδ
    | of_mul a x _ =>
      rw [toList_of_mul, List.take_succ_cons, List.take_zero, List.mem_singleton] at hδ
      exact ⟨x, hδ ▸ hy⟩
  · rintro ⟨x, hx⟩
    refine ⟨of δ * x, hx, ?_⟩
    rw [toList_of_mul, List.take_succ_cons, List.take_zero, List.mem_singleton]

private def stripFront {Λ : Type*} [DecidableEq Λ] (δ : Λ)
    (u : FreeOrderedMonoid Λ) : FreeOrderedMonoid Λ :=
  FreeOrderedMonoid.rec 1 (fun a x _ ↦ if a = δ then x else of a * x) u

@[simp]
private lemma stripFront_one {Λ : Type*} [DecidableEq Λ] (δ : Λ) :
    stripFront δ (1 : FreeOrderedMonoid Λ) = 1 := rfl

@[simp]
private lemma stripFront_of_mul {Λ : Type*} [DecidableEq Λ] (δ a : Λ)
    (x : FreeOrderedMonoid Λ) :
    stripFront δ (of a * x) = if a = δ then x else of a * x := rfl

private lemma stripFront_le {Λ : Type*} [Preorder Λ] [DecidableEq Λ] (δ : Λ)
    (u : FreeOrderedMonoid Λ) :
    stripFront δ u ≤ u := by
  induction u using FreeOrderedMonoid.inductionOn with
  | one => exact le_rfl
  | of_mul a x _ =>
    rw [stripFront_of_mul]
    split_ifs
    · exact le_mul_left x (of a)
    · exact le_rfl

private lemma le_of_mul_stripFront {Λ : Type*} [Preorder Λ] [DecidableEq Λ] (δ : Λ)
    (u : FreeOrderedMonoid Λ) :
    u ≤ of δ * stripFront δ u := by
  induction u using FreeOrderedMonoid.inductionOn with
  | one => exact one_le _
  | of_mul a x _ =>
    rw [stripFront_of_mul]
    split_ifs with h
    · exact h ▸ le_rfl
    · exact le_mul_left (of a * x) (of δ)

private def tailWord {Λ : Type*} (u : FreeOrderedMonoid Λ) : FreeOrderedMonoid Λ :=
  FreeOrderedMonoid.rec 1 (fun _ x _ ↦ x) u

@[simp]
private lemma tailWord_one {Λ : Type*} : tailWord (1 : FreeOrderedMonoid Λ) = 1 := rfl

@[simp]
private lemma tailWord_of_mul {Λ : Type*} (a : Λ) (x : FreeOrderedMonoid Λ) :
    tailWord (of a * x) = x := rfl

private lemma tailWord_length_le {Λ : Type*} (u : FreeOrderedMonoid Λ) :
    (tailWord u).length ≤ u.length := by
  induction u using FreeOrderedMonoid.inductionOn with
  | one => exact le_rfl
  | of_mul a x _ =>
    simp only [tailWord_of_mul, length_mul, length_of, Nat.le_add_left]

private lemma totalLength_image_tailWord_lt {Λ : Type*} [DecidableEq Λ]
    {Y : Finset (FreeOrderedMonoid Λ)} (hY : Y.Nonempty) (hY_ne_one : ∀ y ∈ Y, y ≠ 1) :
    totalLength (Y.image tailWord) < totalLength Y := by
  obtain ⟨y₀, hy₀⟩ := hY
  calc
    totalLength (Y.image tailWord)
      ≤ ∑ y ∈ Y, (tailWord y).length := sum_image_le_sum Y tailWord length
    _ < ∑ y ∈ Y, y.length := by
        refine Finset.sum_lt_sum (fun y _ ↦ tailWord_length_le y) ⟨y₀, hy₀, ?_⟩
        induction y₀ using FreeOrderedMonoid.inductionOn with
        | one => exact (hY_ne_one 1 hy₀ rfl).elim
        | of_mul a x _ =>
          simp only [tailWord_of_mul, length_mul, length_of]
          omega

section PartialOrderHelpers
variable {Λ : Type*} [PartialOrder Λ]

private lemma totalLength_image_stripFront_lt [DecidableEq Λ]
    {Y : Finset (FreeOrderedMonoid Λ)} {δ : Λ} (hδ : δ ∈ frontLetters Y) :
    totalLength (Y.image (stripFront δ)) < totalLength Y := by
  obtain ⟨x₀, hx₀⟩ := mem_frontLetters_iff.mp hδ
  calc
    totalLength (Y.image (stripFront δ))
      ≤ ∑ y ∈ Y, (stripFront δ y).length := sum_image_le_sum Y (stripFront δ) length
    _ < ∑ y ∈ Y, y.length := by
        refine Finset.sum_lt_sum (fun y _ ↦ length_le_of_le (stripFront_le δ y))
          ⟨of δ * x₀, hx₀, ?_⟩
        simp only [stripFront_of_mul, ↓reduceIte, length_mul, length_of]
        omega

private lemma syntacticClosure_image_stripFront_inclusions [DecidableEq Λ]
    (Y : Finset (FreeOrderedMonoid Λ)) (δ : Λ) :
    syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) ⊆
        syntacticClosure ((Y.image (stripFront δ) : Finset _) : Set (FreeOrderedMonoid Λ)) ∧
      syntacticClosure ((Y.image (stripFront δ) : Finset _) : Set (FreeOrderedMonoid Λ)) ⊆
        leftQuotient δ (syntacticClosure (Y : Set (FreeOrderedMonoid Λ))) := by
  let Z := syntacticClosure (Y : Set (FreeOrderedMonoid Λ))
  let Yδ := Y.image (stripFront δ)
  have hZ_up : IsUpperSet Z := isUpperSet_syntacticClosure _
  have hZ_syn : IsSyntacticallyStable Z := isSyntacticallyStable_syntacticClosure _
  refine ⟨syntacticClosure_minimal (fun y hy ↦ ?_)
      (isUpperSet_syntacticClosure _) (isSyntacticallyStable_syntacticClosure _),
    syntacticClosure_minimal ?_ (isUpperSet_leftQuotient hZ_up δ) (hZ_syn.leftQuotient δ)⟩
  · have hmem : stripFront δ y ∈ (Yδ : Set (FreeOrderedMonoid Λ)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem (stripFront δ) (Finset.mem_coe.mp hy))
    exact isUpperSet_syntacticClosure _ (stripFront_le δ y) (subset_syntacticClosure _ hmem)
  · intro v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [mem_leftQuotient_iff]
    exact hZ_up (le_of_mul_stripFront δ y) (subset_syntacticClosure _ (Finset.mem_coe.mpr hy))

private lemma exists_nodup_le_of_forall_exists_isGLB
    (ws : List Λ) (β : Λ) (M : Set Λ)
    (hcov : ∀ m ∈ M, ∃ ξ ∈ ws, IsGLB ({ξ, β} : Set Λ) m) :
    ∃ t : List Λ, t.Nodup ∧ {x : Λ | x ∈ t} = M ∧ ofList t ≤ ofList ws := by
  classical
  induction ws generalizing M with
  | nil =>
    have hM_empty : M = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun m hm ↦ by
        obtain ⟨_, hξ, _⟩ := hcov m hm
        exact List.not_mem_nil hξ
    refine ⟨[], List.nodup_nil, ?_, le_rfl⟩
    rw [hM_empty]
    ext x
    simp
  | cons ξ rest ih =>
    by_cases hex : ∃ m ∈ M, IsGLB ({ξ, β} : Set Λ) m
    · obtain ⟨m, hmM, hm_glb⟩ := hex
      have hcov' : ∀ m' ∈ M \ {m}, ∃ ξ' ∈ rest, IsGLB ({ξ', β} : Set Λ) m' := by
        intro m' hm'
        obtain ⟨hm'M, hm'ne⟩ := Set.mem_sdiff_singleton.mp hm'
        obtain ⟨ξ', hξ', hm'_glb⟩ := hcov m' hm'M
        rcases List.mem_cons.mp hξ' with hξ'_eq | hξ'_rest
        · exact (hm'ne ((hξ'_eq ▸ hm'_glb).unique hm_glb)).elim
        · exact ⟨ξ', hξ'_rest, hm'_glb⟩
      obtain ⟨t', ht'_nodup, ht'_set, ht'_le⟩ := ih (M \ {m}) hcov'
      have hm_notin : m ∉ t' := fun hmt ↦ by
        have hmem : m ∈ M \ {m} := ht'_set ▸ hmt
        exact (Set.mem_sdiff_singleton.mp hmem).2 rfl
      have hmξ : m ≤ ξ := hm_glb.1 (Set.mem_insert ξ {β})
      refine ⟨m :: t', List.nodup_cons.mpr ⟨hm_notin, ht'_nodup⟩, ?_, ?_⟩
      · calc
          {x : Λ | x ∈ m :: t'} = insert m {x : Λ | x ∈ t'} := by ext x; simp
          _ = insert m (M \ {m}) := by rw [ht'_set]
          _ = M := Set.insert_sdiff_self_of_mem hmM
      · rw [ofList_cons, ofList_cons]
        exact FreeOrderedMonoid.mul_le_mul' (of_le_of_iff.mpr hmξ) ht'_le
    · have hcov' : ∀ m' ∈ M, ∃ ξ' ∈ rest, IsGLB ({ξ', β} : Set Λ) m' := by
        intro m' hm'M
        obtain ⟨ξ', hξ', hm'_glb⟩ := hcov m' hm'M
        rcases List.mem_cons.mp hξ' with rfl | hξ'_rest
        · exact (hex ⟨m', hm'M, hm'_glb⟩).elim
        · exact ⟨ξ', hξ'_rest, hm'_glb⟩
      obtain ⟨t', ht'_nodup, ht'_set, ht'_le⟩ := ih M hcov'
      refine ⟨t', ht'_nodup, ht'_set, ?_⟩
      rw [ofList_cons]
      exact ht'_le.trans (le_mul_left (ofList rest) (of ξ))

private lemma mem_of_mem_leftQuotient_and_ici_mul_leftQuotient
    (hMeet : IsConditionalMeetSemilattice Λ)
    {Z : Set (FreeOrderedMonoid Λ)} (hZ_up : IsUpperSet Z) (hZ_syn : IsSyntacticallyStable Z)
    {α β : Λ} (hαβ : α < β) {x : FreeOrderedMonoid Λ}
    (hxα : x ∈ leftQuotient α Z) (hxβ : x ∈ Set.Ici (of α) * leftQuotient β Z) :
    x ∈ Z := by
  have hαx : of α * x ∈ Z := mem_leftQuotient_iff.mp hxα
  obtain ⟨w, hwα, r, hrβ, rfl⟩ := hxβ
  have hwα' : of α ≤ w := Set.mem_Ici.mp hwα
  have hrβ' : of β * r ∈ Z := mem_leftQuotient_iff.mp hrβ
  by_cases hβw : of β ≤ w
  · exact hZ_up (FreeOrderedMonoid.mul_le_mul' hβw le_rfl) hrβ'
  · have hnβ_ws : ∀ ξ ∈ w.toList, ¬ β ≤ ξ := fun ξ hξ hβξ ↦
      hβw (of_le_iff.mpr ⟨ξ, hξ, hβξ⟩)
    have hnβ_cons : ∀ ξ ∈ α :: w.toList, ¬ β ≤ ξ := by
      intro ξ hξ
      rcases List.mem_cons.mp hξ with rfl | hξ_ws
      · exact not_le_of_gt hαβ
      · exact hnβ_ws ξ hξ_ws
    obtain ⟨γ, hγ_ws, hαγ⟩ := of_le_iff.mp hwα'
    have hbdd_γβ : BddBelow ({γ, β} : Set Λ) :=
      ⟨α, by rintro d (rfl | rfl); exacts [hαγ, hαβ.le]⟩
    obtain ⟨m_γ, hm_γ⟩ := isConditionalMeetSemilattice_iff.mp hMeet hbdd_γβ
    have hα_mγ : α ≤ m_γ := hm_γ.2 (by rintro d (rfl | rfl); exacts [hαγ, hαβ.le])
    let S_meets : Set Λ := {m : Λ | ∃ ξ ∈ α :: w.toList, IsGLB ({ξ, β} : Set Λ) m}
    let M : Set Λ := Order.maximalElements S_meets
    have hcov : ∀ m ∈ M, ∃ ξ ∈ w.toList, IsGLB ({ξ, β} : Set Λ) m := by
      intro m hmM
      obtain ⟨⟨ξ, hξ, hm_glb⟩, hm_max⟩ := Order.mem_maximalElements_iff.mp hmM
      rcases List.mem_cons.mp hξ with hξ_eq | hξ_ws
      · have hm_eq_α : m = α := (hξ_eq ▸ hm_glb).unique (isGLB_pair_left_of_le hαβ.le)
        have hmγ_S : m_γ ∈ S_meets := ⟨γ, List.mem_cons_of_mem α hγ_ws, hm_γ⟩
        have hmγ_eq : m_γ = m := hm_max m_γ hmγ_S (hm_eq_α ▸ hα_mγ)
        exact ⟨γ, hγ_ws, hmγ_eq ▸ hm_γ⟩
      · exact ⟨ξ, hξ_ws, hm_glb⟩
    obtain ⟨t, ht_nodup, ht_set, ht_le⟩ :=
      exists_nodup_le_of_forall_exists_isGLB w.toList β M hcov
    have ht_le_w : ofList t ≤ w := by simpa only [ofList_toList] using ht_le
    have hComp : IsCompoundStable Z :=
      (isSyntacticallyStable_iff_isCompoundStable hMeet hZ_up).mp hZ_syn
    have h1_mem : 1 * ofList (α :: w.toList) * r ∈ Z := by
      simpa only [one_mul, ofList_cons, ofList_toList, mul_assoc] using hαx
    have h2_mem : 1 * of β * r ∈ Z := by simpa only [one_mul] using hrβ'
    have ht_mem : ofList t * r ∈ Z := by
      simpa only [one_mul] using
        isCompoundStable_iff.mp hComp (List.cons_ne_nil α w.toList) hnβ_cons h1_mem h2_mem
          t ht_nodup ht_set
    exact hZ_up (FreeOrderedMonoid.mul_le_mul' ht_le_w le_rfl) ht_mem

end PartialOrderHelpers

end WordStrippingAndCompoundStep

/-! ### 3. Inductive proof of MacNeille closedness of $[Y]$ -/

section InductiveCases
variable {Λ : Type*} [PartialOrder Λ]

private lemma isMacNeilleClosedUpper_case_singleton [DecidableEq Λ]
    {Y : Finset (FreeOrderedMonoid Λ)} (hY_ne_one : ∀ y ∈ Y, y ≠ 1) {δ : Λ}
    (hK : frontLetters Y = {δ})
    (hClosed_δ :
      IsMacNeilleClosedUpper
        (syntacticClosure ((Y.image (stripFront δ) : Finset _) : Set (FreeOrderedMonoid Λ)))) :
    IsMacNeilleClosedUpper (syntacticClosure (Y : Set (FreeOrderedMonoid Λ))) := by
  let Cδ : Set (FreeOrderedMonoid Λ) :=
    syntacticClosure ((Y.image (stripFront δ) : Finset _) : Set (FreeOrderedMonoid Λ))
  have hClosed_prod : IsMacNeilleClosedUpper (Set.Ici (of δ) * Cδ) :=
    (isMacNeilleClosedUpper_Ici (of δ)).mul hClosed_δ
  have hY_sub : (Y : Set (FreeOrderedMonoid Λ)) ⊆ Set.Ici (of δ) * Cδ := by
    intro y hy
    have hy' : y ∈ Y := Finset.mem_coe.mp hy
    induction y using FreeOrderedMonoid.inductionOn with
    | one => exact (hY_ne_one 1 hy' rfl).elim
    | of_mul a x _ =>
      have haK : a ∈ frontLetters Y := mem_frontLetters_iff.mpr ⟨x, hy'⟩
      have haδ : a = δ := Finset.mem_singleton.mp (hK ▸ haK)
      subst haδ
      have hx_mem : x ∈ ((Y.image (stripFront a) : Finset _) : Set (FreeOrderedMonoid Λ)) := by
        refine Finset.mem_coe.mpr ?_
        simpa only [stripFront_of_mul, ↓reduceIte] using Finset.mem_image_of_mem (stripFront a) hy'
      exact ⟨of a, Set.mem_Ici.mpr le_rfl, x, subset_syntacticClosure _ hx_mem, rfl⟩
  have hZ_sub : syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) ⊆ Set.Ici (of δ) * Cδ :=
    syntacticClosure_minimal hY_sub hClosed_prod.isUpperSet hClosed_prod.isSyntacticallyStable
  have hprod_sub : Set.Ici (of δ) * Cδ ⊆ syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) := by
    have hCδ_sub := (syntacticClosure_image_stripFront_inclusions Y δ).2
    exact (Set.mul_subset_mul_left hCδ_sub).trans
      (ici_of_mul_leftQuotient_subset (isUpperSet_syntacticClosure _) δ)
  rw [Set.Subset.antisymm hZ_sub hprod_sub]
  exact hClosed_prod

private lemma isMacNeilleClosedUpper_case_not_bddBelow [DecidableEq Λ]
    (hMeet : IsConditionalMeetSemilattice Λ)
    {Y : Finset (FreeOrderedMonoid Λ)} (hK_ne : (frontLetters Y).Nonempty)
    (hK_nbdd : ¬ BddBelow ((frontLetters Y : Finset Λ) : Set Λ))
    (hClosed_all : ∀ δ ∈ frontLetters Y,
      IsMacNeilleClosedUpper
        (syntacticClosure ((Y.image (stripFront δ) : Finset _) : Set (FreeOrderedMonoid Λ)))) :
    IsMacNeilleClosedUpper (syntacticClosure (Y : Set (FreeOrderedMonoid Λ))) := by
  let K := frontLetters Y
  let C (d : K) : Set (FreeOrderedMonoid Λ) :=
    syntacticClosure ((Y.image (stripFront d.1) : Finset _) : Set (FreeOrderedMonoid Λ))
  have hClosed_inter : IsMacNeilleClosedUpper (⋂ d : K, C d) :=
    IsMacNeilleClosedUpper.iInter fun d ↦ hClosed_all d.1 d.2
  have hZ_sub : syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) ⊆ ⋂ d : K, C d :=
    Set.subset_iInter fun d ↦ (syntacticClosure_image_stripFront_inclusions Y d.1).1
  obtain ⟨S, m, μ, hS_ne, hSK, hm, hμK, hincmp⟩ :=
    exists_glb_and_incompatible_of_not_bddBelow hMeet hK_ne hK_nbdd
  have hinter_sub : (⋂ d : K, C d) ⊆ syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) := by
    intro x hx
    have hx_quot : ∀ δ ∈ K, of δ * x ∈ syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) :=
      fun δ hδ ↦ mem_leftQuotient_iff.mp
        ((syntacticClosure_image_stripFront_inclusions Y δ).2 (Set.mem_iInter.mp hx ⟨δ, hδ⟩))
    have hZ_syn := isSyntacticallyStable_syntacticClosure (Y : Set (FreeOrderedMonoid Λ))
    have hm_mem : 1 * of m * x ∈ syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) := by
      simpa only [one_mul] using
        of_glb_mul_mem_of_forall_mem hMeet hZ_syn.isMeetStable hS_ne hm
          fun s hs ↦ hx_quot s (hSK hs)
    have hμ_mem : 1 * of μ * x ∈ syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) := by
      simpa only [one_mul] using hx_quot μ hμK
    simpa only [one_mul] using
      isCancellationStable_iff.mp hZ_syn.isCancellationStable hincmp hm_mem hμ_mem
  rw [Set.Subset.antisymm hZ_sub hinter_sub]
  exact hClosed_inter

private lemma coe_subset_ici_mul_syntacticClosure_tailWord [DecidableEq Λ]
    {Y : Finset (FreeOrderedMonoid Λ)} (hY_ne_one : ∀ y ∈ Y, y ≠ 1)
    {α : Λ} (hα : α ∈ lowerBounds ((frontLetters Y : Finset Λ) : Set Λ)) :
    (Y : Set (FreeOrderedMonoid Λ)) ⊆
      Set.Ici (of α) *
        syntacticClosure ((Y.image tailWord : Finset _) : Set (FreeOrderedMonoid Λ)) := by
  intro y hy
  have hy' : y ∈ Y := Finset.mem_coe.mp hy
  induction y using FreeOrderedMonoid.inductionOn with
  | one => exact (hY_ne_one 1 hy' rfl).elim
  | of_mul δ x _ =>
    have hδK : δ ∈ ((frontLetters Y : Finset Λ) : Set Λ) :=
      Finset.mem_coe.mpr (mem_frontLetters_iff.mpr ⟨x, hy'⟩)
    have hxYK : x ∈ ((Y.image tailWord : Finset _) : Set (FreeOrderedMonoid Λ)) := by
      refine Finset.mem_coe.mpr ?_
      simpa only [tailWord_of_mul] using Finset.mem_image_of_mem tailWord hy'
    exact ⟨of δ, Set.mem_Ici.mpr (of_le_of_iff.mpr (hα hδK)),
      x, subset_syntacticClosure _ hxYK, rfl⟩

private lemma image_tailWord_subset_leftQuotient [DecidableEq Λ]
    {Y : Finset (FreeOrderedMonoid Λ)} (hY_ne_one : ∀ y ∈ Y, y ≠ 1)
    {β : Λ} (hβ : β ∈ upperBounds ((frontLetters Y : Finset Λ) : Set Λ)) :
    ((Y.image tailWord : Finset _) : Set (FreeOrderedMonoid Λ)) ⊆
      leftQuotient β (syntacticClosure (Y : Set (FreeOrderedMonoid Λ))) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  induction y using FreeOrderedMonoid.inductionOn with
  | one => exact (hY_ne_one 1 hy rfl).elim
  | of_mul δ x' _ =>
    have hδK : δ ∈ ((frontLetters Y : Finset Λ) : Set Λ) :=
      Finset.mem_coe.mpr (mem_frontLetters_iff.mpr ⟨x', hy⟩)
    rw [tailWord_of_mul, mem_leftQuotient_iff]
    exact isUpperSet_syntacticClosure _
      (FreeOrderedMonoid.mul_le_mul' (of_le_of_iff.mpr (hβ hδK)) le_rfl)
      (subset_syntacticClosure _ (Finset.mem_coe.mpr hy))

private lemma isMacNeilleClosedUpper_of_subset_iff
    {A B : Set (FreeOrderedMonoid Λ)} (h₁ : A ⊆ B) (h₂ : B ⊆ A)
    (hB : IsMacNeilleClosedUpper B) :
    IsMacNeilleClosedUpper A :=
  Set.Subset.antisymm h₁ h₂ ▸ hB

private lemma isMacNeilleClosedUpper_case_bddBelow [DecidableEq Λ]
    (hMeet : IsConditionalMeetSemilattice Λ)
    (hUpper : ∀ ⦃a b : Λ⦄, BddBelow ({a, b} : Set Λ) → BddAbove ({a, b} : Set Λ))
    {Y : Finset (FreeOrderedMonoid Λ)} (hY_ne_one : ∀ y ∈ Y, y ≠ 1)
    (hK_ne : (frontLetters Y).Nonempty) (hK_card : 1 < (frontLetters Y).card)
    (hK_bdd : BddBelow ((frontLetters Y : Finset Λ) : Set Λ))
    (hClosed_all : ∀ δ ∈ frontLetters Y,
      IsMacNeilleClosedUpper
        (syntacticClosure ((Y.image (stripFront δ) : Finset _) : Set (FreeOrderedMonoid Λ))))
    (hClosed_tail :
      IsMacNeilleClosedUpper
        (syntacticClosure ((Y.image tailWord : Finset _) : Set (FreeOrderedMonoid Λ)))) :
    IsMacNeilleClosedUpper (syntacticClosure (Y : Set (FreeOrderedMonoid Λ))) := by
  obtain ⟨α, hα⟩ := exists_isGLB_finset_of_bddBelow hMeet hK_ne hK_bdd
  obtain ⟨β, hβ⟩ := exists_upperBound_finset hUpper hK_ne hα.1
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hδ_ne⟩ := Finset.one_lt_card.mp hK_card
  have hδ₁' : δ₁ ∈ ((frontLetters Y : Finset Λ) : Set Λ) := Finset.mem_coe.mpr hδ₁
  have hδ₂' : δ₂ ∈ ((frontLetters Y : Finset Λ) : Set Λ) := Finset.mem_coe.mpr hδ₂
  have hαβ : α < β := by
    refine lt_of_le_of_ne ((hα.1 hδ₁').trans (hβ hδ₁')) fun heq ↦ hδ_ne ?_
    have h₁ : δ₁ = α := le_antisymm (heq ▸ hβ hδ₁') (hα.1 hδ₁')
    have h₂ : δ₂ = α := le_antisymm (heq ▸ hβ hδ₂') (hα.1 hδ₂')
    exact h₁.trans h₂.symm
  have hClosed_prod :
      IsMacNeilleClosedUpper
        (Set.Ici (of α) *
          syntacticClosure ((Y.image tailWord : Finset _) : Set (FreeOrderedMonoid Λ))) :=
    (isMacNeilleClosedUpper_Ici (of α)).mul hClosed_tail
  have hClosed_inter :
      IsMacNeilleClosedUpper
        (⋂ d : frontLetters Y,
          syntacticClosure ((Y.image (stripFront d.1) : Finset _) : Set (FreeOrderedMonoid Λ))) :=
    IsMacNeilleClosedUpper.iInter fun d ↦ hClosed_all d.1 d.2
  have hZ_up := isUpperSet_syntacticClosure (Y : Set (FreeOrderedMonoid Λ))
  have hZ_syn := isSyntacticallyStable_syntacticClosure (Y : Set (FreeOrderedMonoid Λ))
  have htail_quot :
      syntacticClosure ((Y.image tailWord : Finset _) : Set (FreeOrderedMonoid Λ)) ⊆
        leftQuotient β (syntacticClosure (Y : Set (FreeOrderedMonoid Λ))) :=
    syntacticClosure_minimal (image_tailWord_subset_leftQuotient hY_ne_one hβ)
      (isUpperSet_leftQuotient hZ_up β) (hZ_syn.leftQuotient β)
  refine isMacNeilleClosedUpper_of_subset_iff ?_ ?_ (hClosed_inter.inter hClosed_prod)
  · exact Set.subset_inter
      (Set.subset_iInter fun d ↦ (syntacticClosure_image_stripFront_inclusions Y d.1).1)
      (syntacticClosure_minimal (coe_subset_ici_mul_syntacticClosure_tailWord hY_ne_one hα.1)
        hClosed_prod.isUpperSet hClosed_prod.isSyntacticallyStable)
  · rintro x ⟨hx_inter, u, hu, v, hv, rfl⟩
    have hxα : u * v ∈ leftQuotient α (syntacticClosure (Y : Set (FreeOrderedMonoid Λ))) := by
      rw [mem_leftQuotient_iff]
      refine of_glb_mul_mem_of_forall_mem hMeet hZ_syn.isMeetStable hK_ne hα fun δ hδ ↦ ?_
      exact mem_leftQuotient_iff.mp
        ((syntacticClosure_image_stripFront_inclusions Y δ).2 (Set.mem_iInter.mp hx_inter ⟨δ, hδ⟩))
    exact mem_of_mem_leftQuotient_and_ici_mul_leftQuotient hMeet hZ_up hZ_syn hαβ hxα
      ⟨u, hu, v, htail_quot hv, rfl⟩

private lemma isMacNeilleClosedUpper_syntacticClosure_of_totalLength
    (hMeet : IsConditionalMeetSemilattice Λ)
    (hUpper : ∀ ⦃a b : Λ⦄, BddBelow ({a, b} : Set Λ) → BddAbove ({a, b} : Set Λ)) :
    ∀ (n : ℕ) {Y : Finset (FreeOrderedMonoid Λ)},
      Y.Nonempty → totalLength Y = n →
      IsMacNeilleClosedUpper (syntacticClosure (Y : Set (FreeOrderedMonoid Λ))) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y hY hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hall_zero : ∀ y ∈ Y, y = 1 := fun y hy ↦
        length_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hn y hy)
      have ⟨y₀, hy₀⟩ := hY
      have h1_mem : (1 : FreeOrderedMonoid Λ) ∈ syntacticClosure (Y : Set _) :=
        subset_syntacticClosure _ (Finset.mem_coe.mpr (hall_zero y₀ hy₀ ▸ hy₀))
      have huniv : syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) = Set.univ :=
        Set.eq_univ_of_forall fun w ↦ isUpperSet_syntacticClosure _ (one_le w) h1_mem
      exact huniv ▸ isMacNeilleClosedUpper_univ
    · by_cases hAnti : IsAntichain (· ≤ ·) (Y : Set (FreeOrderedMonoid Λ))
      · have hY_ne_one : ∀ y ∈ Y, y ≠ 1 := by
          rintro y hy rfl
          have hall_one : ∀ z ∈ Y, z = 1 := fun z hz ↦ by
            by_contra hne
            exact hAnti (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hz) (Ne.symm hne) (one_le z)
          have hsum_zero : totalLength Y = 0 :=
            Finset.sum_eq_zero fun z hz ↦ by simp [hall_one z hz]
          omega
        have ⟨y₀, hy₀⟩ := hY
        have hK_ne : (frontLetters Y).Nonempty := by
          induction y₀ using FreeOrderedMonoid.inductionOn with
          | one => exact (hY_ne_one 1 hy₀ rfl).elim
          | of_mul δ x _ => exact ⟨δ, mem_frontLetters_iff.mpr ⟨x, hy₀⟩⟩
        have hClosed_all : ∀ δ ∈ frontLetters Y,
            IsMacNeilleClosedUpper
              (syntacticClosure
                ((Y.image (stripFront δ) : Finset _) : Set (FreeOrderedMonoid Λ))) := fun δ hδ ↦
          ih _ (hn ▸ totalLength_image_stripFront_lt hδ) (hY.image _) rfl
        rcases le_or_gt (frontLetters Y).card 1 with hcard_le | hcard_gt
        · have hcard_eq : (frontLetters Y).card = 1 :=
            le_antisymm hcard_le (Finset.card_pos.mpr hK_ne)
          obtain ⟨δ, hδ⟩ := Finset.card_eq_one.mp hcard_eq
          exact isMacNeilleClosedUpper_case_singleton hY_ne_one hδ
            (hClosed_all δ (hδ ▸ Finset.mem_singleton_self δ))
        · by_cases hbdd : BddBelow ((frontLetters Y : Finset Λ) : Set Λ)
          · have hClosed_tail :
                IsMacNeilleClosedUpper
                  (syntacticClosure ((Y.image tailWord : Finset _) : Set (FreeOrderedMonoid Λ))) :=
              ih _ (hn ▸ totalLength_image_tailWord_lt hY hY_ne_one) (hY.image _) rfl
            exact isMacNeilleClosedUpper_case_bddBelow hMeet hUpper hY_ne_one hK_ne hcard_gt hbdd
              hClosed_all hClosed_tail
          · exact isMacNeilleClosedUpper_case_not_bddBelow hMeet hK_ne hbdd hClosed_all
      · have hex_pair : ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ x ≤ y := by
          by_contra! hall
          exact hAnti fun x hx y hy hne ↦
            hall x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hne
        obtain ⟨x, hx, y, hy, hxy_ne, hxy_le⟩ := hex_pair
        have hy_ne_one : y ≠ 1 := fun hy1 ↦ hxy_ne ((le_one_iff.mp (hy1 ▸ hxy_le)).trans hy1.symm)
        have hy_pos : 0 < y.length := Nat.pos_of_ne_zero (mt length_eq_zero_iff.mp hy_ne_one)
        let X : Finset (FreeOrderedMonoid Λ) := Y.erase y
        have hX_ne : X.Nonempty := ⟨x, Finset.mem_erase.mpr ⟨hxy_ne, hx⟩⟩
        have hX_lt : totalLength X < n := by
          have hadd : totalLength X + y.length = totalLength Y := Finset.sum_erase_add Y length hy
          omega
        have hClosure_eq :
            syntacticClosure (X : Set (FreeOrderedMonoid Λ)) =
              syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) := by
          refine Set.Subset.antisymm (syntacticClosure_mono (Finset.erase_subset y Y))
            (syntacticClosure_minimal ?_ (isUpperSet_syntacticClosure _)
              (isSyntacticallyStable_syntacticClosure _))
          intro w hw
          by_cases hwy : w = y
          · subst hwy
            have hxX : x ∈ (X : Set (FreeOrderedMonoid Λ)) :=
              Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxy_ne, hx⟩)
            exact isUpperSet_syntacticClosure _ hxy_le (subset_syntacticClosure _ hxX)
          · exact subset_syntacticClosure _
              (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwy, Finset.mem_coe.mp hw⟩))
        exact hClosure_eq ▸ ih (totalLength X) hX_lt hX_ne rfl

end InductiveCases

/-! ### 4. Main theorem on closed and syntactically stable upper sets -/

section MainTheorem
variable {Λ : Type*} [PartialOrder Λ]

/-- Over a conditional meet-semilattice `Λ` in which every bounded-below pair is bounded above, the
syntactic closure `syntacticClosure (Y : Set (FreeOrderedMonoid Λ))` of any nonempty finite word
set `Y : Finset (FreeOrderedMonoid Λ)` is a MacNeille closed upper set. -/
theorem isMacNeilleClosedUpper_syntacticClosure_finset
    (hMeet : IsConditionalMeetSemilattice Λ)
    (hUpper : ∀ ⦃a b : Λ⦄, BddBelow ({a, b} : Set Λ) → BddAbove ({a, b} : Set Λ))
    {Y : Finset (FreeOrderedMonoid Λ)} (hY : Y.Nonempty) :
    IsMacNeilleClosedUpper (syntacticClosure (Y : Set (FreeOrderedMonoid Λ))) :=
  isMacNeilleClosedUpper_syntacticClosure_of_totalLength hMeet hUpper (totalLength Y) hY rfl

/-- Over a conditional meet-semilattice `Λ` in which every bounded-below pair is bounded above, the
syntactic closure `syntacticClosure Y` of any finite nonempty subset
`Y : Set (FreeOrderedMonoid Λ)` is a MacNeille closed upper set. -/
theorem isMacNeilleClosedUpper_syntacticClosure_of_finite
    (hMeet : IsConditionalMeetSemilattice Λ)
    (hUpper : ∀ ⦃a b : Λ⦄, BddBelow ({a, b} : Set Λ) → BddAbove ({a, b} : Set Λ))
    {Y : Set (FreeOrderedMonoid Λ)} (hY_fin : Y.Finite) (hY_ne : Y.Nonempty) :
    IsMacNeilleClosedUpper (syntacticClosure Y) := by
  have hfin_ne : hY_fin.toFinset.Nonempty := hY_fin.toFinset_nonempty.mpr hY_ne
  simpa only [Set.Finite.coe_toFinset] using
    isMacNeilleClosedUpper_syntacticClosure_finset hMeet hUpper hfin_ne

/-- Over a conditional meet-semilattice `Λ` in which every bounded-below pair has an upper bound,
the MacNeille upper closure and the syntactic closure of any nonempty finite word set
`Y : Finset (FreeOrderedMonoid Λ)` coincide: $Y^{\nabla\Delta} = [Y]$. -/
theorem macNeilleUpperClosure_eq_syntacticClosure_finset
    (hMeet : IsConditionalMeetSemilattice Λ)
    (hUpper : ∀ ⦃a b : Λ⦄, BddBelow ({a, b} : Set Λ) → BddAbove ({a, b} : Set Λ))
    {Y : Finset (FreeOrderedMonoid Λ)} (hY : Y.Nonempty) :
    macNeilleUpperClosure (Y : Set (FreeOrderedMonoid Λ)) =
      syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) := by
  have hClosed := isMacNeilleClosedUpper_syntacticClosure_finset hMeet hUpper hY
  refine Set.Subset.antisymm ?_ (syntacticClosure_subset_macNeilleUpperClosure _)
  calc
    macNeilleUpperClosure (Y : Set (FreeOrderedMonoid Λ))
      ⊆ macNeilleUpperClosure (syntacticClosure (Y : Set (FreeOrderedMonoid Λ))) :=
        macNeilleUpperClosure_mono (subset_syntacticClosure _)
    _ = syntacticClosure (Y : Set (FreeOrderedMonoid Λ)) :=
        isMacNeilleClosedUpper_iff_macNeilleUpperClosure_eq.mp hClosed

/-- Over a conditional meet-semilattice `Λ` in which every bounded-below pair has an upper bound,
the MacNeille upper closure and the syntactic closure of any finite nonempty subset
`Y : Set (FreeOrderedMonoid Λ)` coincide: $Y^{\nabla\Delta} = [Y]$. -/
theorem macNeilleUpperClosure_eq_syntacticClosure
    (hMeet : IsConditionalMeetSemilattice Λ)
    (hUpper : ∀ ⦃a b : Λ⦄, BddBelow ({a, b} : Set Λ) → BddAbove ({a, b} : Set Λ))
    {Y : Set (FreeOrderedMonoid Λ)} (hY_fin : Y.Finite) (hY_ne : Y.Nonempty) :
    macNeilleUpperClosure Y = syntacticClosure Y := by
  have hfin_ne : hY_fin.toFinset.Nonempty := hY_fin.toFinset_nonempty.mpr hY_ne
  simpa only [Set.Finite.coe_toFinset] using
    macNeilleUpperClosure_eq_syntacticClosure_finset hMeet hUpper hfin_ne

/-- Over a well-founded conditional meet-semilattice `Λ` in which every bounded-below pair has an
upper bound, a nonempty subset `Z : Set (FreeOrderedMonoid Λ)` is a MacNeille closed upper set if
and only if `Z` is an upper set stable under cancellation, reduction, permutation, and meet. -/
theorem isMacNeilleClosedUpper_iff_isSyntacticallyStable_of_nonempty [WellFoundedLT Λ]
    (hMeet : IsConditionalMeetSemilattice Λ)
    (hUpper : ∀ ⦃a b : Λ⦄, BddBelow ({a, b} : Set Λ) → BddAbove ({a, b} : Set Λ))
    {Z : Set (FreeOrderedMonoid Λ)} (hZ_ne : Z.Nonempty) :
    IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsSyntacticallyStable Z := by
  refine ⟨fun hZ ↦ ⟨hZ.isUpperSet, hZ.isSyntacticallyStable⟩, ?_⟩
  rintro ⟨hZ_up, hZ_syn⟩
  classical
  have hwfD : WellFoundedLT (DedekindCut (FreeOrderedMonoid Λ)) :=
    (closedLower_isFGLowerSet_and_wellFoundedLT_of_isConditionalMeetSemilattice hMeet).2
  have hwf_dual : WellFoundedLT ({U : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper U})ᵒᵈ :=
    dedekindCutOrderIsoClosedUpper.symm.toOrderEmbedding.wellFoundedLT
  rw [wellFoundedLT_dual_iff] at hwf_dual
  obtain ⟨z₀, hz₀⟩ := hZ_ne
  let P_up : {U : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper U} → Prop :=
    fun U ↦ ∃ F : Finset (FreeOrderedMonoid Λ),
      F.Nonempty ∧ (F : Set (FreeOrderedMonoid Λ)) ⊆ Z ∧
        U.1 = macNeilleUpperClosure (F : Set (FreeOrderedMonoid Λ))
  have hP_ne : ∃ U, P_up U :=
    ⟨⟨macNeilleUpperClosure (({z₀} : Finset (FreeOrderedMonoid Λ)) : Set (FreeOrderedMonoid Λ)),
      isMacNeilleClosedUpper_macNeilleUpperClosure _⟩,
      {z₀}, Finset.singleton_nonempty z₀, by simp [hz₀], rfl⟩
  obtain ⟨U_max, ⟨⟨F₀, hF₀_ne, hF₀_sub, hU_eq⟩, hmax⟩⟩ := exists_maximal_of_wellFoundedGT P_up hP_ne
  have hZ_eq : Z = U_max.1 := by
    refine Set.Subset.antisymm (fun z hz ↦ ?_) ?_
    · let F' : Finset (FreeOrderedMonoid Λ) := insert z F₀
      have hF'_ne : F'.Nonempty := Finset.insert_nonempty z F₀
      have hF'_sub : (F' : Set (FreeOrderedMonoid Λ)) ⊆ Z := by
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hz, hF₀_sub⟩
      let U' : {U : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper U} :=
        ⟨macNeilleUpperClosure (F' : Set (FreeOrderedMonoid Λ)),
          isMacNeilleClosedUpper_macNeilleUpperClosure _⟩
      have hle : U_max ≤ U' := by
        change U_max.1 ⊆ U'.1
        rw [hU_eq]
        exact macNeilleUpperClosure_mono (Finset.subset_insert z F₀)
      have hge : macNeilleUpperClosure (F' : Set (FreeOrderedMonoid Λ)) ⊆ U_max.1 :=
        hmax ⟨F', hF'_ne, hF'_sub, rfl⟩ hle
      exact hge (subset_macNeilleUpperClosure (F' : Set (FreeOrderedMonoid Λ))
        (Finset.mem_coe.mpr (Finset.mem_insert_self z F₀)))
    · rw [hU_eq, macNeilleUpperClosure_eq_syntacticClosure_finset hMeet hUpper hF₀_ne]
      exact syntacticClosure_minimal hF₀_sub hZ_up hZ_syn
  exact hZ_eq ▸ U_max.2

/-- Over a nonempty well-founded conditional meet-semilattice `Λ` in which every bounded-below pair
has an upper bound, the MacNeille closed upper sets of `FreeOrderedMonoid Λ` are precisely the
syntactically stable upper sets. -/
theorem isMacNeilleClosedUpper_iff_isSyntacticallyStable [Nonempty Λ] [WellFoundedLT Λ]
    (hMeet : IsConditionalMeetSemilattice Λ)
    (hUpper : ∀ ⦃a b : Λ⦄, BddBelow ({a, b} : Set Λ) → BddAbove ({a, b} : Set Λ))
    (Z : Set (FreeOrderedMonoid Λ)) :
    IsMacNeilleClosedUpper Z ↔ IsUpperSet Z ∧ IsSyntacticallyStable Z := by
  refine ⟨fun hZ ↦ ⟨hZ.isUpperSet, hZ.isSyntacticallyStable⟩, fun hZ ↦ ?_⟩
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · exact isMacNeilleClosedUpper_empty
  · exact (isMacNeilleClosedUpper_iff_isSyntacticallyStable_of_nonempty hMeet hUpper hZ_ne).mpr hZ

end MainTheorem

end FreeOrderedMonoid

end Papers.arxiv_1712_08516
