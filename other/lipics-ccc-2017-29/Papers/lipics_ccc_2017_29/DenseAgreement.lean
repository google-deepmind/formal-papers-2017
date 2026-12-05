module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irit Dinur, Inbal Livni Navon,
   "Exponentially Small Soundness for the Direct Product Z-Test", lipics-ccc-2017-29, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.29. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Papers.lipics_ccc_2017_29.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2017_29.SubsetConcentration

/-!
# Agreement Theorem in the Dense Case (`lipics-ccc-2017-29`)

Formalizes Section 5.3 (Claims 50, 51, 53, and Theorem 48) of Dinur and Livni Navon,
*Exponentially Small Soundness for the Direct Product Z-Test* (LIPIcs CCC 2017, DOI
`10.4230/LIPIcs.CCC.2017.29`), under standard Lean axioms, building on the weighted fixed-size
subset Chernoff bound (`claim52_strong`) and subset coverage bound (`claim54_subtype`) in
`Papers.«lipics-ccc-2017-29».SubsetConcentration`.

## Main results

- **Claim 50**: `claim50` — high-degree vertices in the strong-edge graph have density at least
  `ν / 2`.
- **Claim 51**: `claim51_strong` and `claim51` — almost-transitivity of strong and weak edges
  under bounded metric distances.
- **Claim 53**: `claim53` — existence of a high-degree vertex whose strong neighborhood is an
  almost-clique in the weak-edge graph.
- **Theorem 48**: `theorem48_with_clique` (returning the strong neighborhood `C`, the agreeing
  subset `C_good ⊆ C`, and the coordinatewise image property for `g`) and `theorem48`.
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

/-! ### Basic Properties of Dense Differences and Subset Cardinalities -/

private lemma card_kSubsets_eq_powersetCard (k s : ℕ) :
    Fintype.card {S : Finset (Fin k) // S.card = s} =
      ((Finset.univ : Finset (Fin k)).powersetCard s).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext S
  simp [Finset.mem_powersetCard]

private lemma card_kSubsets_pos {k s : ℕ} (hs : s ≤ k) :
    (0 : ℝ) < (Fintype.card {S : Finset (Fin k) // S.card = s} : ℝ) := by
  have hmem : Finset.univ.image (Fin.castLE hs) ∈
      (Finset.univ : Finset (Fin k)).powersetCard s := by
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hs), Finset.card_fin]
  rw [card_kSubsets_eq_powersetCard]
  exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩

private lemma denseDiff_nonneg {k : ℕ} {α : Type*} {dist : α → α → ℝ}
    (hdist_nn : ∀ x y, 0 ≤ dist x y)
    {S₁ S₂ : Finset (Fin k)} (f₁ : S₁ → α) (f₂ : S₂ → α) :
    0 ≤ denseDiff dist f₁ f₂ := by
  rw [denseDiff_eq]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ hdist_nn _ _) (Nat.cast_nonneg _)

private lemma denseDiff_le_one {k : ℕ} {α : Type*} {dist : α → α → ℝ}
    (hdist_le : ∀ x y, dist x y ≤ 1)
    {S₁ S₂ : Finset (Fin k)} (f₁ : S₁ → α) (f₂ : S₂ → α) :
    denseDiff dist f₁ f₂ ≤ 1 := by
  rw [denseDiff_eq]
  rcases Nat.eq_zero_or_pos (S₁ ∩ S₂).card with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    calc ∑ i ∈ (S₁ ∩ S₂).attach,
          dist (f₁ ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
            (f₂ ⟨i.1, (Finset.mem_inter.mp i.2).2⟩)
        ≤ ∑ _i ∈ (S₁ ∩ S₂).attach, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hdist_le _ _
      _ = ((S₁ ∩ S₂).card : ℝ) := by simp

private lemma denseDiff_comm {k : ℕ} {α : Type*} {dist : α → α → ℝ}
    (hdist_symm : ∀ x y, dist x y = dist y x)
    {S₁ S₂ : Finset (Fin k)} (f₁ : S₁ → α) (f₂ : S₂ → α) :
    denseDiff dist f₁ f₂ = denseDiff dist f₂ f₁ := by
  rw [denseDiff_eq, denseDiff_eq]
  congr 1
  · refine Finset.sum_bij (fun i _ ↦ ⟨i.1, Finset.inter_comm S₁ S₂ ▸ i.2⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun i₁ _ i₂ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
      (fun i _ ↦ ⟨⟨i.1, Finset.inter_comm S₂ S₁ ▸ i.2⟩, Finset.mem_attach _ _, by ext; rfl⟩)
      (fun i _ ↦ hdist_symm _ _)
  · rw [Finset.inter_comm]

private lemma isStrongEdge_iff' {k s : ℕ} {α : Type*} {dist : α → α → ℝ}
    (F : ∀ S : {S : Finset (Fin k) // S.card = s}, S.1 → α) (thresh : ℝ)
    (S₁ S₂ : {S : Finset (Fin k) // S.card = s}) :
    IsStrongEdge dist F thresh S₁ S₂ ↔ denseDiff dist (F S₁) (F S₂) < thresh := Iff.rfl

private lemma isStrongEdge_comm {k s : ℕ} {α : Type*} {dist : α → α → ℝ}
    (hdist_symm : ∀ x y, dist x y = dist y x)
    (F : ∀ S : {S : Finset (Fin k) // S.card = s}, S.1 → α) (thresh : ℝ)
    (S₁ S₂ : {S : Finset (Fin k) // S.card = s}) :
    IsStrongEdge dist F thresh S₁ S₂ ↔ IsStrongEdge dist F thresh S₂ S₁ := by
  simp only [isStrongEdge_iff', denseDiff_comm hdist_symm]

private lemma denseDiffGlobal_nonneg {k : ℕ} {α : Type*} {dist : α → α → ℝ}
    (hdist_nn : ∀ x y, 0 ≤ dist x y)
    {S : Finset (Fin k)} (fS : S → α) (g : Fin k → α) :
    0 ≤ denseDiffGlobal dist fS g := by
  rw [denseDiffGlobal_eq]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ hdist_nn _ _) (Nat.cast_nonneg _)

private lemma denseDiffGlobal_le_one {k : ℕ} {α : Type*} {dist : α → α → ℝ}
    (hdist_le : ∀ x y, dist x y ≤ 1)
    {S : Finset (Fin k)} (fS : S → α) (g : Fin k → α) :
    denseDiffGlobal dist fS g ≤ 1 := by
  rw [denseDiffGlobal_eq]
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    calc ∑ i ∈ S.attach, dist (fS i) (g i.1)
        ≤ ∑ _i ∈ S.attach, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hdist_le _ _
      _ = (S.card : ℝ) := by simp

private lemma inter_card_ge_four_fifths {k : ℕ}
    (S₁ S₂ : {S : Finset (Fin k) // S.card = k - k / 10}) :
    (4 / 5 : ℝ) * (k : ℝ) ≤ ((S₁.1 ∩ S₂.1).card : ℝ) := by
  have hunion : (S₁.1 ∪ S₂.1).card ≤ k := by
    calc (S₁.1 ∪ S₂.1).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
      _ = k := Finset.card_fin k
  have hadd := Finset.card_union_add_card_inter S₁.1 S₂.1
  rw [S₁.2, S₂.2] at hadd
  have h4k : 4 * k ≤ 5 * (S₁.1 ∩ S₂.1).card := by omega
  have hreal : (4 * k : ℝ) ≤ 5 * ((S₁.1 ∩ S₂.1).card : ℝ) := by exact_mod_cast h4k
  linarith

private lemma sum_filter_attach_eq_sum_dite {ι : Type*}
    (C : Finset ι) (P : ι → Prop) [DecidablePred P] (f : ∀ x : ι, P x → ℝ) :
    ∑ x ∈ (C.filter P).attach, f x.1 (Finset.mem_filter.mp x.2).2 =
      ∑ x ∈ C, if hx : P x then f x hx else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not C P]
  have hzero : ∑ x ∈ C.filter (fun x ↦ ¬ P x), (if hx : P x then f x hx else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun x hx ↦ ⟨x, hx⟩) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨x, hx⟩ _ ↦ ⟨x, hx, rfl⟩)
    (fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2])

private lemma sum_attach_eq_sum_dite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f : ∀ i ∈ S, ℝ) :
    ∑ i ∈ S.attach, f i.1 i.2 = ∑ i : ι, if hi : i ∈ S then f i hi else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ S)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ S),
      (if hi : i ∈ S then f i hi else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨i, hi⟩ _ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])

/-! ### Claim 50: High-Degree Vertices in the Strong-Edge Graph -/

/-- Claim 50: if `ν ≤ denseAgree dist F thresh`, then the set of vertices whose strong-edge degree
is at least `ν / 2` has uniform measure at least `ν / 2`. -/
theorem claim50 {k s : ℕ} {α : Type*} (dist : α → α → ℝ)
    (F : ∀ S : {S : Finset (Fin k) // S.card = s}, S.1 → α) (thresh ν : ℝ)
    (hagree : ν ≤ denseAgree dist F thresh) :
    ν / 2 ≤ uniformProb (fun S : {S : Finset (Fin k) // S.card = s} ↦
      ν / 2 ≤ uniformProb (IsStrongEdge dist F thresh S)) := by
  classical
  let V := {S : Finset (Fin k) // S.card = s}
  let deg : V → ℝ := fun S ↦ uniformProb (IsStrongEdge dist F thresh S)
  let Shigh : Finset V := Finset.univ.filter fun S ↦ ν / 2 ≤ deg S
  rcases le_or_gt ν 0 with hν0 | hν_pos
  · exact le_trans (by linarith) (uniformProb_nonneg _)
  · have hN_pos_nat : 0 < Fintype.card V := by
      by_contra h0
      push Not at h0
      have hcard0 : Fintype.card V = 0 := Nat.le_zero.mp h0
      have hda0 : denseAgree dist F thresh = 0 := by
        rw [denseAgree_eq, uniformProb_eq]
        simp [V, hcard0]
      linarith
    have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hN_pos_nat
    have hda_eq : denseAgree dist F thresh = (∑ S₁ : V, deg S₁) / (Fintype.card V : ℝ) := by
      rw [denseAgree_eq, uniformProb_eq, Fintype.card_prod]
      have hcard_pairs :
          ((Finset.univ.filter fun p : V × V ↦ denseDiff dist (F p.1) (F p.2) < thresh).card :
            ℝ) =
          ∑ S₁ : V,
            ((Finset.univ.filter fun S₂ : V ↦ IsStrongEdge dist F thresh S₁ S₂).card : ℝ) := by
        have hnat :
            (Finset.univ.filter fun p : V × V ↦ denseDiff dist (F p.1) (F p.2) < thresh).card =
            ∑ S₁ : V, (Finset.univ.filter fun S₂ : V ↦ IsStrongEdge dist F thresh S₁ S₂).card := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
          rw [Finset.card_filter]
          rfl
        exact_mod_cast hnat
      rw [hcard_pairs, Nat.cast_mul, ← div_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
      exact (uniformProb_eq (IsStrongEdge dist F thresh S₁)).symm
    have hsum_le : ∑ S₁ : V, deg S₁ ≤
        (Shigh.card : ℝ) + ((Fintype.card V - Shigh.card : ℕ) : ℝ) * (ν / 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (fun S ↦ ν / 2 ≤ deg S)]
      have h1 : ∑ S₁ ∈ Shigh, deg S₁ ≤ (Shigh.card : ℝ) := by
        calc ∑ S₁ ∈ Shigh, deg S₁
            ≤ ∑ _S₁ ∈ Shigh, (1 : ℝ) := Finset.sum_le_sum fun S₁ _ ↦ uniformProb_le_one _
          _ = (Shigh.card : ℝ) := by simp
      have h2 : ∑ S₁ ∈ Finset.univ.filter (fun S : V ↦ ¬ ν / 2 ≤ deg S), deg S₁ ≤
          ((Fintype.card V - Shigh.card : ℕ) : ℝ) * (ν / 2) := by
        have hcard_not : (Finset.univ.filter (fun S : V ↦ ¬ ν / 2 ≤ deg S)).card =
            Fintype.card V - Shigh.card := by
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
            (fun S ↦ ν / 2 ≤ deg S)
          rw [Finset.card_univ] at htot
          change Shigh.card + _ = Fintype.card V at htot
          omega
        calc ∑ S₁ ∈ Finset.univ.filter (fun S : V ↦ ¬ ν / 2 ≤ deg S), deg S₁
            ≤ ∑ _S₁ ∈ Finset.univ.filter (fun S : V ↦ ¬ ν / 2 ≤ deg S), (ν / 2) := by
              refine Finset.sum_le_sum fun S₁ hS₁ ↦ ?_
              have hlt := (Finset.mem_filter.mp hS₁).2
              linarith
          _ = ((Fintype.card V - Shigh.card : ℕ) : ℝ) * (ν / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_not]
      exact add_le_add h1 h2
    have hp_eq : uniformProb (fun S : V ↦ ν / 2 ≤ deg S) =
        (Shigh.card : ℝ) / (Fintype.card V : ℝ) :=
      uniformProb_eq _
    rw [hp_eq]
    have hSh_le : Shigh.card ≤ Fintype.card V := Finset.card_le_univ _
    have hcast : ((Fintype.card V - Shigh.card : ℕ) : ℝ) =
        (Fintype.card V : ℝ) - (Shigh.card : ℝ) :=
      Nat.cast_sub hSh_le
    rw [hcast] at hsum_le
    have hmul : ν * (Fintype.card V : ℝ) ≤ ∑ S₁ : V, deg S₁ := by
      have h1 : ν ≤ (∑ S₁ : V, deg S₁) / (Fintype.card V : ℝ) := hagree.trans_eq hda_eq
      exact (le_div_iff₀ hN_pos).mp h1
    have hfinal : (ν / 2) * (Fintype.card V : ℝ) ≤ (Shigh.card : ℝ) := by
      nlinarith
    exact (le_div_iff₀ hN_pos).mpr hfinal

/-! ### Claim 51: Almost-Transitivity of Strong and Weak Edges -/

private lemma claim51_fixed_pair {k : ℕ} {thresh : ℝ} (hthresh : 0 ≤ thresh)
    {α : Type*} (dist : α → α → ℝ)
    (hdist_nn : ∀ x y, 0 ≤ dist x y) (hdist_le : ∀ x y, dist x y ≤ 1)
    (hdist_symm : ∀ x y, dist x y = dist y x)
    (hdist_tri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (F : ∀ S : {S : Finset (Fin k) // S.card = k - k / 10}, S.1 → α)
    (S₁ S₂ : {S : Finset (Fin k) // S.card = k - k / 10})
    (hnw : ¬ IsWeakEdge dist F thresh S₁ S₂) :
    uniformProb (fun S : {S : Finset (Fin k) // S.card = k - k / 10} ↦
        IsStrongEdge dist F thresh S S₁ ∧ IsStrongEdge dist F thresh S S₂) ≤
      2 * Real.exp (-16 * thresh ^ 2 * (k : ℝ)) := by
  classical
  let V := {S : Finset (Fin k) // S.card = k - k / 10}
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    exact (uniformProb_le_one _).trans (by norm_num)
  · rcases eq_or_lt_of_le hthresh with rfl | hthresh_pos
    · have hemp : Finset.univ.filter (fun S : V ↦
          IsStrongEdge dist F 0 S S₁ ∧ IsStrongEdge dist F 0 S S₂) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S _ h
        have hnn := denseDiff_nonneg hdist_nn (F S) (F S₁)
        exact not_lt.mpr hnn h.1
      rw [uniformProb_eq, hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
    · let D : Finset (Fin k) := S₁.1 ∩ S₂.1
      let d : Fin k → ℝ := fun i ↦
        if hi : i ∈ D then
          dist (F S₁ ⟨i, (Finset.mem_inter.mp hi).1⟩) (F S₂ ⟨i, (Finset.mem_inter.mp hi).2⟩)
        else 0
      have hd0 : ∀ i ∈ D, 0 ≤ d i := fun i hi ↦ by simp [d, hi, hdist_nn]
      have hd1 : ∀ i ∈ D, d i ≤ 1 := fun i hi ↦ by simp [d, hi, hdist_le]
      have hD_card : (4 / 5 : ℝ) * (k : ℝ) ≤ (D.card : ℝ) := inter_card_ge_four_fifths S₁ S₂
      have hD_pos : (0 : ℝ) < (D.card : ℝ) := by
        have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
        linarith
      have hsum_D : 48 * thresh * (k : ℝ) ≤ ∑ i ∈ D, d i := by
        have hge : 60 * thresh ≤ denseDiff dist (F S₁) (F S₂) := not_lt.mp hnw
        rw [denseDiff_eq, le_div_iff₀ hD_pos] at hge
        have hsum_eq : ∑ i ∈ D.attach,
            dist (F S₁ ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
              (F S₂ ⟨i.1, (Finset.mem_inter.mp i.2).2⟩) = ∑ i ∈ D, d i := by
          refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ i.2)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
            (fun i _ ↦ by simp only [d, i.2, ↓reduceDIte])
        rw [hsum_eq] at hge
        nlinarith
      have hsum_strict : 4 * (2 * thresh) * (k : ℝ) < ∑ i ∈ D, d i := by
        have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
        nlinarith
      have hstrong_imp : ∀ S : V,
          IsStrongEdge dist F thresh S S₁ → IsStrongEdge dist F thresh S S₂ →
          ∑ i ∈ S.1 ∩ D, d i ≤ (2 * thresh) * (k : ℝ) := by
        intro S h1 h2
        have hS1_pos : (0 : ℝ) < ((S.1 ∩ S₁.1).card : ℝ) := by
          have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
          linarith [inter_card_ge_four_fifths S S₁]
        have hS2_pos : (0 : ℝ) < ((S.1 ∩ S₂.1).card : ℝ) := by
          have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
          linarith [inter_card_ge_four_fifths S S₂]
        have hS1_le_k : ((S.1 ∩ S₁.1).card : ℝ) ≤ (k : ℝ) := by
          have : (S.1 ∩ S₁.1).card ≤ k := by
            calc (S.1 ∩ S₁.1).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
              _ = k := Finset.card_fin k
          exact_mod_cast this
        have hS2_le_k : ((S.1 ∩ S₂.1).card : ℝ) ≤ (k : ℝ) := by
          have : (S.1 ∩ S₂.1).card ≤ k := by
            calc (S.1 ∩ S₂.1).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
              _ = k := Finset.card_fin k
          exact_mod_cast this
        have hsum1 : ∑ i ∈ (S.1 ∩ S₁.1).attach,
            dist (F S ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
              (F S₁ ⟨i.1, (Finset.mem_inter.mp i.2).2⟩) < thresh * (k : ℝ) := by
          have hlt := h1
          rw [isStrongEdge_iff', denseDiff_eq, div_lt_iff₀ hS1_pos] at hlt
          nlinarith
        have hsum2 : ∑ i ∈ (S.1 ∩ S₂.1).attach,
            dist (F S ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
              (F S₂ ⟨i.1, (Finset.mem_inter.mp i.2).2⟩) < thresh * (k : ℝ) := by
          have hlt := h2
          rw [isStrongEdge_iff', denseDiff_eq, div_lt_iff₀ hS2_pos] at hlt
          nlinarith
        let d1 : Fin k → ℝ := fun i ↦
          if hi : i ∈ S.1 ∩ S₁.1 then
            dist (F S ⟨i, (Finset.mem_inter.mp hi).1⟩) (F S₁ ⟨i, (Finset.mem_inter.mp hi).2⟩)
          else 0
        let d2 : Fin k → ℝ := fun i ↦
          if hi : i ∈ S.1 ∩ S₂.1 then
            dist (F S ⟨i, (Finset.mem_inter.mp hi).1⟩) (F S₂ ⟨i, (Finset.mem_inter.mp hi).2⟩)
          else 0
        have hd1_eq : ∑ i ∈ S.1 ∩ S₁.1, d1 i = ∑ i ∈ (S.1 ∩ S₁.1).attach,
            dist (F S ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
              (F S₁ ⟨i.1, (Finset.mem_inter.mp i.2).2⟩) := by
          symm
          refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ i.2)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
            (fun i _ ↦ by simp only [d1, i.2, ↓reduceDIte])
        have hd2_eq : ∑ i ∈ S.1 ∩ S₂.1, d2 i = ∑ i ∈ (S.1 ∩ S₂.1).attach,
            dist (F S ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
              (F S₂ ⟨i.1, (Finset.mem_inter.mp i.2).2⟩) := by
          symm
          refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ i.2)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
            (fun i _ ↦ by simp only [d2, i.2, ↓reduceDIte])
        have htri_sum : ∑ i ∈ S.1 ∩ D, d i ≤ ∑ i ∈ S.1 ∩ D, d1 i + ∑ i ∈ S.1 ∩ D, d2 i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨hiS, hiD⟩ := Finset.mem_inter.mp hi
          obtain ⟨hi1, hi2⟩ := Finset.mem_inter.mp hiD
          have hmem1 : i ∈ S.1 ∩ S₁.1 := Finset.mem_inter.mpr ⟨hiS, hi1⟩
          have hmem2 : i ∈ S.1 ∩ S₂.1 := Finset.mem_inter.mpr ⟨hiS, hi2⟩
          simp only [d, d1, d2, hiD, hmem1, hmem2, ↓reduceDIte]
          rw [hdist_symm (F S ⟨i, hiS⟩) (F S₁ ⟨i, hi1⟩)]
          exact hdist_tri _ _ _
        have hsub1 : S.1 ∩ D ⊆ S.1 ∩ S₁.1 := fun i hi ↦
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,
            (Finset.mem_inter.mp (Finset.mem_inter.mp hi).2).1⟩
        have hsub2 : S.1 ∩ D ⊆ S.1 ∩ S₂.1 := fun i hi ↦
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,
            (Finset.mem_inter.mp (Finset.mem_inter.mp hi).2).2⟩
        have hle1 : ∑ i ∈ S.1 ∩ D, d1 i ≤ ∑ i ∈ S.1 ∩ S₁.1, d1 i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun i _ _ ↦ by
            dsimp [d1]; split_ifs
            exact hdist_nn _ _
        have hle2 : ∑ i ∈ S.1 ∩ D, d2 i ≤ ∑ i ∈ S.1 ∩ S₂.1, d2 i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun i _ _ ↦ by
            dsimp [d2]; split_ifs
            exact hdist_nn _ _
        linarith
      have hcard_le : (Finset.univ.filter fun S : V ↦
          IsStrongEdge dist F thresh S S₁ ∧ IsStrongEdge dist F thresh S S₂).card ≤
          (((Finset.univ : Finset (Fin k)).powersetCard (k - k / 10)).filter fun S ↦
            ∑ i ∈ S ∩ D, d i ≤ (2 * thresh) * (k : ℝ)).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
        · intro S hS
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hS).2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩, hstrong_imp S h1 h2⟩)
        · intro S _ T _ h; exact Subtype.ext h
      rw [uniformProb_eq, card_kSubsets_eq_powersetCard]
      calc ((Finset.univ.filter fun S : V ↦
              IsStrongEdge dist F thresh S S₁ ∧ IsStrongEdge dist F thresh S S₂).card : ℝ) /
            (((Finset.univ : Finset (Fin k)).powersetCard (k - k / 10)).card : ℝ)
          ≤ ((((Finset.univ : Finset (Fin k)).powersetCard (k - k / 10)).filter fun S ↦
                ∑ i ∈ S ∩ D, d i ≤ (2 * thresh) * (k : ℝ)).card : ℝ) /
              (((Finset.univ : Finset (Fin k)).powersetCard (k - k / 10)).card : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
        _ ≤ 2 * Real.exp (-16 * (2 * thresh) ^ 2 * (k : ℝ)) :=
            claim52_strong (by linarith) D d hd0 hd1 hsum_strict
        _ ≤ 2 * Real.exp (-16 * thresh ^ 2 * (k : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            nlinarith [sq_nonneg thresh, Nat.cast_nonneg (α := ℝ) k]

/-- Claim 51 (stronger exponent): for uniform independent `S, S₁, S₂` of size `k - k / 10`,
`Pr[S - S₁ ∧ S - S₂ ∧ S₁ ≁ S₂] ≤ 2 * exp (-16 * thresh ^ 2 * k)`. -/
theorem claim51_strong {k : ℕ} {thresh : ℝ} (hthresh : 0 ≤ thresh)
    {α : Type*} (dist : α → α → ℝ)
    (hdist_nn : ∀ x y, 0 ≤ dist x y) (hdist_le : ∀ x y, dist x y ≤ 1)
    (hdist_symm : ∀ x y, dist x y = dist y x)
    (hdist_tri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (F : ∀ S : {S : Finset (Fin k) // S.card = k - k / 10}, S.1 → α) :
    uniformProb (fun t : {S : Finset (Fin k) // S.card = k - k / 10} ×
        {S : Finset (Fin k) // S.card = k - k / 10} ×
        {S : Finset (Fin k) // S.card = k - k / 10} ↦
      IsStrongEdge dist F thresh t.1 t.2.1 ∧
      IsStrongEdge dist F thresh t.1 t.2.2 ∧
      ¬ IsWeakEdge dist F thresh t.2.1 t.2.2) ≤
      2 * Real.exp (-16 * thresh ^ 2 * (k : ℝ)) := by
  classical
  let V := {S : Finset (Fin k) // S.card = k - k / 10}
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := card_kSubsets_pos (Nat.sub_le k (k / 10))
  rw [uniformProb_eq, Fintype.card_prod, Fintype.card_prod]
  have hcount :
      ((Finset.univ.filter fun t : V × V × V ↦
          IsStrongEdge dist F thresh t.1 t.2.1 ∧
          IsStrongEdge dist F thresh t.1 t.2.2 ∧
          ¬ IsWeakEdge dist F thresh t.2.1 t.2.2).card : ℝ) =
      ∑ p : V × V,
        if IsWeakEdge dist F thresh p.1 p.2 then 0
        else ((Finset.univ.filter fun S : V ↦
          IsStrongEdge dist F thresh S p.1 ∧ IsStrongEdge dist F thresh S p.2).card : ℝ) := by
    have hnat :
        (Finset.univ.filter fun t : V × V × V ↦
          IsStrongEdge dist F thresh t.1 t.2.1 ∧
          IsStrongEdge dist F thresh t.1 t.2.2 ∧
          ¬ IsWeakEdge dist F thresh t.2.1 t.2.2).card =
        ∑ p : V × V,
          if IsWeakEdge dist F thresh p.1 p.2 then 0
          else (Finset.univ.filter fun S : V ↦
            IsStrongEdge dist F thresh S p.1 ∧ IsStrongEdge dist F thresh S p.2).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hw : IsWeakEdge dist F thresh p.1 p.2
      · simp [hw]
      · simp only [hw, ↓reduceIte, Finset.card_filter, not_false_eq_true, and_true]
    exact_mod_cast hnat
  have hsum_le :
      (∑ p : V × V,
        if IsWeakEdge dist F thresh p.1 p.2 then 0
        else ((Finset.univ.filter fun S : V ↦
          IsStrongEdge dist F thresh S p.1 ∧ IsStrongEdge dist F thresh S p.2).card : ℝ)) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) *
        (2 * Real.exp (-16 * thresh ^ 2 * (k : ℝ))) := by
    calc ∑ p : V × V,
          (if IsWeakEdge dist F thresh p.1 p.2 then 0
          else ((Finset.univ.filter fun S : V ↦
            IsStrongEdge dist F thresh S p.1 ∧ IsStrongEdge dist F thresh S p.2).card : ℝ))
        ≤ ∑ _p : V × V,
            (Fintype.card V : ℝ) * (2 * Real.exp (-16 * thresh ^ 2 * (k : ℝ))) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          split_ifs with hw
          · positivity
          · have hb := claim51_fixed_pair hthresh dist hdist_nn hdist_le hdist_symm hdist_tri F
              p.1 p.2 hw
            rw [uniformProb_eq, div_le_iff₀ hN_pos] at hb
            linarith
      _ = (Fintype.card (V × V) : ℝ) *
            ((Fintype.card V : ℝ) * (2 * Real.exp (-16 * thresh ^ 2 * (k : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) *
            (2 * Real.exp (-16 * thresh ^ 2 * (k : ℝ))) := by
          rw [Fintype.card_prod, Nat.cast_mul]; ring
  rw [hcount]
  push_cast
  have hden_pos : (0 : ℝ) < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) :=
    by positivity
  exact (div_le_iff₀ hden_pos).mpr (by linarith)

/-- Claim 51: for uniform independent `S, S₁, S₂` of size `k - k / 10`,
`Pr[S - S₁ ∧ S - S₂ ∧ S₁ ≁ S₂] ≤ 2 * exp (-thresh ^ 2 * k)`. -/
theorem claim51 {k : ℕ} {thresh : ℝ} (hthresh : 0 ≤ thresh)
    {α : Type*} (dist : α → α → ℝ)
    (hdist_nn : ∀ x y, 0 ≤ dist x y) (hdist_le : ∀ x y, dist x y ≤ 1)
    (hdist_symm : ∀ x y, dist x y = dist y x)
    (hdist_tri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (F : ∀ S : {S : Finset (Fin k) // S.card = k - k / 10}, S.1 → α) :
    uniformProb (fun t : {S : Finset (Fin k) // S.card = k - k / 10} ×
        {S : Finset (Fin k) // S.card = k - k / 10} ×
        {S : Finset (Fin k) // S.card = k - k / 10} ↦
      IsStrongEdge dist F thresh t.1 t.2.1 ∧
      IsStrongEdge dist F thresh t.1 t.2.2 ∧
      ¬ IsWeakEdge dist F thresh t.2.1 t.2.2) ≤
      2 * Real.exp (-thresh ^ 2 * (k : ℝ)) := by
  refine (claim51_strong hthresh dist hdist_nn hdist_le hdist_symm hdist_tri F).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  nlinarith [sq_nonneg thresh, Nat.cast_nonneg (α := ℝ) k]

/-! ### Claim 53: Almost-Clique Strong Neighborhood -/

/-- Claim 53: when `16 * exp (-15 * thresh ^ 2 * k) < thresh`, `exp (-thresh ^ 2 * k / 3) < ν`,
and `ν ≤ denseAgree dist F thresh`, there exists a high-degree vertex `S₀` whose strong
neighborhood `C` satisfies `Pr_{S₁, S₂ ∈ C}[S₁ ~ S₂] ≥ 1 - thresh`. -/
theorem claim53 {k : ℕ} {thresh ν : ℝ} (hthresh : 0 < thresh)
    (hk : 16 * Real.exp (-15 * thresh ^ 2 * (k : ℝ)) < thresh)
    {α : Type*} (dist : α → α → ℝ)
    (hdist_nn : ∀ x y, 0 ≤ dist x y) (hdist_le : ∀ x y, dist x y ≤ 1)
    (hdist_symm : ∀ x y, dist x y = dist y x)
    (hdist_tri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (F : ∀ S : {S : Finset (Fin k) // S.card = k - k / 10}, S.1 → α)
    (hν_lb : Real.exp (-thresh ^ 2 * (k : ℝ) / 3) < ν)
    (hagree : ν ≤ denseAgree dist F thresh) :
    ∃ S₀ : {S : Finset (Fin k) // S.card = k - k / 10},
      ν / 2 ≤ uniformProb (IsStrongEdge dist F thresh S₀) ∧
      let C := cfilter Finset.univ (fun S : {S : Finset (Fin k) // S.card = k - k / 10} ↦
        IsStrongEdge dist F thresh S S₀)
      1 - thresh ≤
        ((cfilter (C ×ˢ C) (fun p ↦ IsWeakEdge dist F thresh p.1 p.2)).card : ℝ) /
          ((C ×ˢ C).card : ℝ) := by
  classical
  let V := {S : Finset (Fin k) // S.card = k - k / 10}
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := card_kSubsets_pos (Nat.sub_le k (k / 10))
  have hν_pos : 0 < ν := lt_trans (Real.exp_pos _) hν_lb
  let Shigh : Finset V := Finset.univ.filter fun S₀ ↦
    ν / 2 ≤ uniformProb (IsStrongEdge dist F thresh S₀)
  have hShigh_card : (ν / 2) * (Fintype.card V : ℝ) ≤ (Shigh.card : ℝ) := by
    have h50 := claim50 dist F thresh ν hagree
    rw [uniformProb_eq] at h50
    exact (le_div_iff₀ hN_pos).mp h50
  have hShigh_ne : Shigh.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : (Shigh.card : ℝ) = 0 := by simp [hemp]
    have hpos : 0 < (ν / 2) * (Fintype.card V : ℝ) := by positivity
    linarith
  let nbr : V → Finset V := fun S₀ ↦
    Finset.univ.filter fun S ↦ IsStrongEdge dist F thresh S S₀
  have hnbr_card_ge : ∀ S₀ ∈ Shigh, (ν / 2) * (Fintype.card V : ℝ) ≤ ((nbr S₀).card : ℝ) := by
    intro S₀ hS₀
    have hdeg := (Finset.mem_filter.mp hS₀).2
    rw [uniformProb_eq, le_div_iff₀ hN_pos] at hdeg
    have hsym : nbr S₀ = Finset.univ.filter fun S : V ↦ IsStrongEdge dist F thresh S₀ S := by
      ext S
      simp [nbr, isStrongEdge_comm hdist_symm]
    rwa [hsym]
  let badPairs : V → Finset (V × V) := fun S₀ ↦
    (nbr S₀ ×ˢ nbr S₀).filter fun p ↦ ¬ IsWeakEdge dist F thresh p.1 p.2
  have hsum_denom : (ν / 2) ^ 3 * (Fintype.card V : ℝ) ^ 3 ≤
      ∑ S₀ ∈ Shigh, ((nbr S₀ ×ˢ nbr S₀).card : ℝ) := by
    calc (ν / 2) ^ 3 * (Fintype.card V : ℝ) ^ 3
        ≤ (Shigh.card : ℝ) * ((ν / 2) * (Fintype.card V : ℝ)) ^ 2 := by
          have h1 : (ν / 2) ^ 3 * (Fintype.card V : ℝ) ^ 3 =
              ((ν / 2) * (Fintype.card V : ℝ)) * ((ν / 2) * (Fintype.card V : ℝ)) ^ 2 := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right hShigh_card (sq_nonneg _)
      _ = ∑ _S₀ ∈ Shigh, ((ν / 2) * (Fintype.card V : ℝ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S₀ ∈ Shigh, ((nbr S₀ ×ˢ nbr S₀).card : ℝ) := by
          refine Finset.sum_le_sum fun S₀ hS₀ ↦ ?_
          rw [Finset.card_product, Nat.cast_mul, ← sq]
          exact pow_le_pow_left₀ (by positivity) (hnbr_card_ge S₀ hS₀) 2
  have hsum_bad : ∑ S₀ ∈ Shigh, ((badPairs S₀).card : ℝ) ≤
      2 * Real.exp (-16 * thresh ^ 2 * (k : ℝ)) * (Fintype.card V : ℝ) ^ 3 := by
    have hsub : ∑ S₀ ∈ Shigh, ((badPairs S₀).card : ℝ) ≤
        ∑ S₀ : V, ((badPairs S₀).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
    have htot_eq : ∑ S₀ : V, ((badPairs S₀).card : ℝ) =
        ((Finset.univ.filter fun t : V × V × V ↦
          IsStrongEdge dist F thresh t.1 t.2.1 ∧
          IsStrongEdge dist F thresh t.1 t.2.2 ∧
          ¬ IsWeakEdge dist F thresh t.2.1 t.2.2).card : ℝ) := by
      have hnat : ∑ S₀ : V, (badPairs S₀).card =
          (Finset.univ.filter fun t : V × V × V ↦
            IsStrongEdge dist F thresh t.1 t.2.1 ∧
            IsStrongEdge dist F thresh t.1 t.2.2 ∧
            ¬ IsWeakEdge dist F thresh t.2.1 t.2.2).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun S₀ _ ↦ ?_
        have hbad_eq : badPairs S₀ = Finset.univ.filter fun p : V × V ↦
            IsStrongEdge dist F thresh S₀ p.1 ∧
            IsStrongEdge dist F thresh S₀ p.2 ∧
            ¬ IsWeakEdge dist F thresh p.1 p.2 := by
          ext p
          simp [badPairs, nbr, Finset.mem_product, isStrongEdge_comm hdist_symm, and_assoc]
        rw [hbad_eq, Finset.card_filter]
      exact_mod_cast hnat
    have h51 := claim51_strong hthresh.le dist hdist_nn hdist_le hdist_symm hdist_tri F
    rw [uniformProb_eq, Fintype.card_prod, Fintype.card_prod] at h51
    push_cast at h51
    have hden_pos : (0 : ℝ) < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))
      :=
      by positivity
    have h51' := (div_le_iff₀ hden_pos).mp h51
    rw [htot_eq] at hsub
    nlinarith
  have hex : ∃ S₀ ∈ Shigh, ((badPairs S₀).card : ℝ) ≤ thresh * ((nbr S₀ ×ˢ nbr S₀).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : thresh * ∑ S₀ ∈ Shigh, ((nbr S₀ ×ˢ nbr S₀).card : ℝ) <
        ∑ S₀ ∈ Shigh, ((badPairs S₀).card : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_lt_sum_of_nonempty hShigh_ne hall
    have hN3_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 3 := by positivity
    have h2 : thresh * (ν / 2) ^ 3 < 2 * Real.exp (-16 * thresh ^ 2 * (k : ℝ)) := by
      nlinarith
    have hpow3 : Real.exp (-thresh ^ 2 * (k : ℝ)) < ν ^ 3 := by
      have hcube : (Real.exp (-thresh ^ 2 * (k : ℝ) / 3)) ^ 3 < ν ^ 3 :=
        pow_lt_pow_left₀ hν_lb (Real.exp_pos _).le (by norm_num)
      have hexp3 : (Real.exp (-thresh ^ 2 * (k : ℝ) / 3)) ^ 3 =
          Real.exp (-thresh ^ 2 * (k : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1; ring
      rwa [hexp3] at hcube
    have h3 : thresh * (Real.exp (-thresh ^ 2 * (k : ℝ)) / 8) <
        2 * Real.exp (-16 * thresh ^ 2 * (k : ℝ)) := by
      nlinarith
    have hsplit : Real.exp (-16 * thresh ^ 2 * (k : ℝ)) =
        Real.exp (-15 * thresh ^ 2 * (k : ℝ)) * Real.exp (-thresh ^ 2 * (k : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit] at h3
    have hexp_pos : 0 < Real.exp (-thresh ^ 2 * (k : ℝ)) := Real.exp_pos _
    have h4 : thresh < 16 * Real.exp (-15 * thresh ^ 2 * (k : ℝ)) := by nlinarith
    linarith
  obtain ⟨S₀, hS₀_mem, hS₀_bad⟩ := hex
  refine ⟨S₀, (Finset.mem_filter.mp hS₀_mem).2, ?_⟩
  have hC_eq : cfilter Finset.univ (fun S : V ↦ IsStrongEdge dist F thresh S S₀) = nbr S₀ :=
    cfilter_eq_filter _ _
  have hC_pos : (0 : ℝ) < ((nbr S₀).card : ℝ) :=
    lt_of_lt_of_le (by positivity) (hnbr_card_ge S₀ hS₀_mem)
  have hCC_pos : (0 : ℝ) < ((nbr S₀ ×ˢ nbr S₀).card : ℝ) := by
    rw [Finset.card_product, Nat.cast_mul]; positivity
  dsimp only
  rw [hC_eq, cfilter_eq_filter, le_div_iff₀ hCC_pos]
  have hpart : (((nbr S₀ ×ˢ nbr S₀).filter fun p ↦ IsWeakEdge dist F thresh p.1 p.2).card : ℝ) +
      ((badPairs S₀).card : ℝ) = ((nbr S₀ ×ˢ nbr S₀).card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := nbr S₀ ×ˢ nbr S₀)
      (fun p ↦ IsWeakEdge dist F thresh p.1 p.2)
  linarith

/-! ### Theorem 48: Dense Agreement Theorem -/

private lemma sum_denseDiffGlobal_eq {k s : ℕ} {α : Type*} (dist : α → α → ℝ)
    (F : ∀ S : {S : Finset (Fin k) // S.card = s}, S.1 → α)
    (C : Finset {S : Finset (Fin k) // S.card = s}) (g : Fin k → α) :
    ∑ S ∈ C, denseDiffGlobal dist (F S) g =
      (∑ i : Fin k, ∑ S ∈ (C.filter fun S ↦ i ∈ S.1).attach,
        dist (F S.1 ⟨i, (Finset.mem_filter.mp S.2).2⟩) (g i)) / (s : ℝ) := by
  have h1 : ∀ S ∈ C, denseDiffGlobal dist (F S) g =
      (∑ i : Fin k, if hi : i ∈ S.1 then dist (F S ⟨i, hi⟩) (g i) else 0) / (s : ℝ) := by
    intro S _
    rw [denseDiffGlobal_eq, S.2]
    congr 1
    exact sum_attach_eq_sum_dite S.1 (fun i hi ↦ dist (F S ⟨i, hi⟩) (g i))
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (sum_filter_attach_eq_sum_dite C (fun S ↦ i ∈ S.1)
    (fun S hi ↦ dist (F S ⟨i, hi⟩) (g i))).symm

private lemma sum_inter_dist_eq {k s : ℕ} {α : Type*} (dist : α → α → ℝ)
    (F : ∀ S : {S : Finset (Fin k) // S.card = s}, S.1 → α)
    (C : Finset {S : Finset (Fin k) // S.card = s}) :
    ∑ S₁ ∈ C, ∑ S₂ ∈ C, ∑ i ∈ (S₁.1 ∩ S₂.1).attach,
        dist (F S₁ ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
          (F S₂ ⟨i.1, (Finset.mem_inter.mp i.2).2⟩) =
      ∑ i : Fin k, ∑ S₁ ∈ (C.filter fun S ↦ i ∈ S.1).attach,
        ∑ S₂ ∈ (C.filter fun S ↦ i ∈ S.1).attach,
          dist (F S₁.1 ⟨i, (Finset.mem_filter.mp S₁.2).2⟩)
            (F S₂.1 ⟨i, (Finset.mem_filter.mp S₂.2).2⟩) := by
  have hinner : ∀ S₁ S₂ : {S : Finset (Fin k) // S.card = s},
      ∑ i ∈ (S₁.1 ∩ S₂.1).attach,
          dist (F S₁ ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
            (F S₂ ⟨i.1, (Finset.mem_inter.mp i.2).2⟩) =
        ∑ i : Fin k, if h1 : i ∈ S₁.1 then
          if h2 : i ∈ S₂.1 then dist (F S₁ ⟨i, h1⟩) (F S₂ ⟨i, h2⟩) else 0 else 0 := by
    intro S₁ S₂
    rw [sum_attach_eq_sum_dite (S₁.1 ∩ S₂.1) (fun i hi ↦
      dist (F S₁ ⟨i, (Finset.mem_inter.mp hi).1⟩) (F S₂ ⟨i, (Finset.mem_inter.mp hi).2⟩))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : i ∈ S₁.1 <;> by_cases h2 : i ∈ S₂.1 <;> simp [Finset.mem_inter, h1, h2]
  simp_rw [hinner]
  calc ∑ S₁ ∈ C, ∑ S₂ ∈ C, ∑ i : Fin k,
          (if h1 : i ∈ S₁.1 then
            if h2 : i ∈ S₂.1 then dist (F S₁ ⟨i, h1⟩) (F S₂ ⟨i, h2⟩) else 0 else 0)
      = ∑ S₁ ∈ C, ∑ i : Fin k, ∑ S₂ ∈ C,
          (if h1 : i ∈ S₁.1 then
            if h2 : i ∈ S₂.1 then dist (F S₁ ⟨i, h1⟩) (F S₂ ⟨i, h2⟩) else 0 else 0) := by
        refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin k, ∑ S₁ ∈ C, ∑ S₂ ∈ C,
          (if h1 : i ∈ S₁.1 then
            if h2 : i ∈ S₂.1 then dist (F S₁ ⟨i, h1⟩) (F S₂ ⟨i, h2⟩) else 0 else 0) :=
        Finset.sum_comm
    _ = ∑ i : Fin k, ∑ S₁ ∈ (C.filter fun S ↦ i ∈ S.1).attach,
          ∑ S₂ ∈ (C.filter fun S ↦ i ∈ S.1).attach,
            dist (F S₁.1 ⟨i, (Finset.mem_filter.mp S₁.2).2⟩)
              (F S₂.1 ⟨i, (Finset.mem_filter.mp S₂.2).2⟩) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        let rhsFun : ∀ S₁ : {S : Finset (Fin k) // S.card = s}, i ∈ S₁.1 → ℝ := fun S₁ h1 ↦
          ∑ S₂ ∈ (C.filter fun S ↦ i ∈ S.1).attach,
            dist (F S₁ ⟨i, h1⟩) (F S₂.1 ⟨i, (Finset.mem_filter.mp S₂.2).2⟩)
        have hstep1 : ∀ S₁ : {S : Finset (Fin k) // S.card = s},
            (∑ S₂ ∈ C, if h1 : i ∈ S₁.1 then
              if h2 : i ∈ S₂.1 then dist (F S₁ ⟨i, h1⟩) (F S₂ ⟨i, h2⟩) else 0 else 0) =
            if h1 : i ∈ S₁.1 then rhsFun S₁ h1 else 0 := by
          intro S₁
          by_cases h1 : i ∈ S₁.1
          · trans (∑ S₂ ∈ C, if h2 : i ∈ S₂.1 then dist (F S₁ ⟨i, h1⟩) (F S₂ ⟨i, h2⟩) else 0)
            · exact Finset.sum_congr rfl fun S₂ _ ↦ dite_eq_left h1
            · rw [dite_eq_left h1]
              exact (sum_filter_attach_eq_sum_dite C (fun S ↦ i ∈ S.1)
                (fun S₂ h2 ↦ dist (F S₁ ⟨i, h1⟩) (F S₂ ⟨i, h2⟩))).symm
          · rw [dite_eq_right h1]
            exact Finset.sum_eq_zero fun S₂ _ ↦ dite_eq_right h1
        rw [Finset.sum_congr rfl fun S₁ _ ↦ hstep1 S₁]
        exact (sum_filter_attach_eq_sum_dite C (fun S ↦ i ∈ S.1) rhsFun).symm

/-- Build the global minimizer `g : Fin k → α` on a clique `C`, returning `g`, its image property,
and the coordinatewise inequality (32). -/
private lemma exists_clique_minimizer {k s : ℕ} {α : Type*} [Nonempty α] (dist : α → α → ℝ)
    (F : ∀ S : {S : Finset (Fin k) // S.card = s}, S.1 → α)
    (C : Finset {S : Finset (Fin k) // S.card = s}) :
    ∃ g : Fin k → α,
      (∀ i : Fin k, (∃ S ∈ C, i ∈ S.1) → ∃ S ∈ C, ∃ hi : i ∈ S.1, g i = F S ⟨i, hi⟩) ∧
      (∀ i : Fin k,
        let Ci := C.filter fun S ↦ i ∈ S.1
        (Ci.card : ℝ) *
            (∑ S ∈ Ci.attach, dist (F S.1 ⟨i, (Finset.mem_filter.mp S.2).2⟩) (g i)) ≤
          ∑ S₁ ∈ Ci.attach, ∑ S₂ ∈ Ci.attach,
            dist (F S₁.1 ⟨i, (Finset.mem_filter.mp S₁.2).2⟩)
              (F S₂.1 ⟨i, (Finset.mem_filter.mp S₂.2).2⟩)) := by
  have hcoord : ∀ i : Fin k,
      let Ci := C.filter fun S ↦ i ∈ S.1
      ∃ a : α,
        ((∃ S ∈ C, i ∈ S.1) → ∃ S ∈ C, ∃ hi : i ∈ S.1, a = F S ⟨i, hi⟩) ∧
        (Ci.card : ℝ) *
            (∑ S ∈ Ci.attach, dist (F S.1 ⟨i, (Finset.mem_filter.mp S.2).2⟩) a) ≤
          ∑ S₁ ∈ Ci.attach, ∑ S₂ ∈ Ci.attach,
            dist (F S₁.1 ⟨i, (Finset.mem_filter.mp S₁.2).2⟩)
              (F S₂.1 ⟨i, (Finset.mem_filter.mp S₂.2).2⟩) := by
    intro i
    let Ci := C.filter fun S ↦ i ∈ S.1
    by_cases hne : Ci.Nonempty
    · have hne_att : Ci.attach.Nonempty := hne.attach
      let obj : {S // S ∈ Ci} → ℝ := fun S' ↦
        ∑ S ∈ Ci.attach, dist (F S.1 ⟨i, (Finset.mem_filter.mp S.2).2⟩)
          (F S'.1 ⟨i, (Finset.mem_filter.mp S'.2).2⟩)
      obtain ⟨Smin, _, hmin⟩ := Finset.exists_min_image Ci.attach obj hne_att
      refine ⟨F Smin.1 ⟨i, (Finset.mem_filter.mp Smin.2).2⟩, ?_, ?_⟩
      · intro _
        exact ⟨Smin.1, (Finset.mem_filter.mp Smin.2).1, (Finset.mem_filter.mp Smin.2).2, rfl⟩
      · calc (Ci.card : ℝ) *
              (∑ S ∈ Ci.attach, dist (F S.1 ⟨i, (Finset.mem_filter.mp S.2).2⟩)
                (F Smin.1 ⟨i, (Finset.mem_filter.mp Smin.2).2⟩))
            = ∑ _S' ∈ Ci.attach, obj Smin := by
              rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          _ ≤ ∑ S' ∈ Ci.attach, obj S' :=
              Finset.sum_le_sum fun S' hS' ↦ hmin S' hS'
          _ = ∑ S₁ ∈ Ci.attach, ∑ S₂ ∈ Ci.attach,
                dist (F S₁.1 ⟨i, (Finset.mem_filter.mp S₁.2).2⟩)
                  (F S₂.1 ⟨i, (Finset.mem_filter.mp S₂.2).2⟩) := by
              rw [Finset.sum_comm]
    · refine ⟨Classical.arbitrary α, ?_, ?_⟩
      · rintro ⟨S, hSC, hiS⟩
        exact absurd ⟨S, Finset.mem_filter.mpr ⟨hSC, hiS⟩⟩ hne
      · have hemp : C.filter (fun S ↦ i ∈ S.1) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hzero : ∀ (t : Finset {S : Finset (Fin k) // S.card = s}),
            t = ∅ → ∀ fn : {x // x ∈ t} → ℝ, (∑ x ∈ t.attach, fn x) = 0 := by
          rintro t rfl _fn; simp
        rw [Finset.card_eq_zero.mpr hemp, Nat.cast_zero, zero_mul,
          hzero (C.filter fun S ↦ i ∈ S.1) hemp _]
  choose g hg_img hg_le using hcoord
  exact ⟨g, hg_img, hg_le⟩

private lemma sum_denseDiff_clique_le {k s : ℕ} {thresh : ℝ} (hthresh : 0 ≤ thresh)
    {α : Type*} (dist : α → α → ℝ) (hdist_le : ∀ x y, dist x y ≤ 1)
    (F : ∀ S : {S : Finset (Fin k) // S.card = s}, S.1 → α)
    (C : Finset {S : Finset (Fin k) // S.card = s}) (hC_pos : (0 : ℝ) < (C.card : ℝ))
    (hclique : 1 - thresh ≤
      ((cfilter (C ×ˢ C) (fun p ↦ IsWeakEdge dist F thresh p.1 p.2)).card : ℝ) /
        ((C ×ˢ C).card : ℝ)) :
    ∑ S₁ ∈ C, ∑ S₂ ∈ C, denseDiff dist (F S₁) (F S₂) ≤ 61 * thresh * (C.card : ℝ) ^ 2 := by
  classical
  have hCC_pos : (0 : ℝ) < ((C ×ˢ C).card : ℝ) := by
    rw [Finset.card_product, Nat.cast_mul]; positivity
  let W := (C ×ˢ C).filter fun p ↦ IsWeakEdge dist F thresh p.1 p.2
  let NW := (C ×ˢ C).filter fun p ↦ ¬ IsWeakEdge dist F thresh p.1 p.2
  have hW_ge : (1 - thresh) * ((C ×ˢ C).card : ℝ) ≤ (W.card : ℝ) := by
    have hcl : 1 - thresh ≤ (W.card : ℝ) / ((C ×ˢ C).card : ℝ) := by
      simpa [W, cfilter_eq_filter] using hclique
    exact (le_div_iff₀ hCC_pos).mp hcl
  have hpart : (W.card : ℝ) + (NW.card : ℝ) = ((C ×ˢ C).card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := C ×ˢ C)
      (fun p ↦ IsWeakEdge dist F thresh p.1 p.2)
  have hNW_le : (NW.card : ℝ) ≤ thresh * ((C ×ˢ C).card : ℝ) := by linarith
  have hW_le : (W.card : ℝ) ≤ ((C ×ˢ C).card : ℝ) := by
    exact_mod_cast Finset.card_filter_le (C ×ˢ C) _
  have hCC_eq : ((C ×ˢ C).card : ℝ) = (C.card : ℝ) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul, sq]
  calc ∑ S₁ ∈ C, ∑ S₂ ∈ C, denseDiff dist (F S₁) (F S₂)
      = ∑ p ∈ C ×ˢ C, denseDiff dist (F p.1) (F p.2) := (Finset.sum_product' _ _ _).symm
    _ = ∑ p ∈ W, denseDiff dist (F p.1) (F p.2) + ∑ p ∈ NW, denseDiff dist (F p.1) (F p.2) :=
        (Finset.sum_filter_add_sum_filter_not (C ×ˢ C) _ _).symm
    _ ≤ (W.card : ℝ) * (60 * thresh) + (NW.card : ℝ) * 1 := by
        refine add_le_add ?_ ?_
        · calc ∑ p ∈ W, denseDiff dist (F p.1) (F p.2)
              ≤ ∑ _p ∈ W, (60 * thresh) := Finset.sum_le_sum fun p hp ↦
                (Finset.mem_filter.mp hp).2.le
            _ = (W.card : ℝ) * (60 * thresh) := by rw [Finset.sum_const, nsmul_eq_mul]
        · calc ∑ p ∈ NW, denseDiff dist (F p.1) (F p.2)
              ≤ ∑ _p ∈ NW, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦
                denseDiff_le_one hdist_le _ _
            _ = (NW.card : ℝ) * 1 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 61 * thresh * (C.card : ℝ) ^ 2 := by rw [hCC_eq] at hW_le hNW_le; nlinarith

private lemma sum_pairSum_le {k : ℕ} {thresh : ℝ} (hk1 : 1 ≤ k)
    {α : Type*} (dist : α → α → ℝ) (hdist_nn : ∀ x y, 0 ≤ dist x y)
    (F : ∀ S : {S : Finset (Fin k) // S.card = k - k / 10}, S.1 → α)
    (C : Finset {S : Finset (Fin k) // S.card = k - k / 10})
    (hsum_diff : ∑ S₁ ∈ C, ∑ S₂ ∈ C, denseDiff dist (F S₁) (F S₂) ≤
      61 * thresh * (C.card : ℝ) ^ 2) :
    ∑ i : Fin k, ∑ S₁ ∈ (C.filter fun S ↦ i ∈ S.1).attach,
        ∑ S₂ ∈ (C.filter fun S ↦ i ∈ S.1).attach,
          dist (F S₁.1 ⟨i, (Finset.mem_filter.mp S₁.2).2⟩)
            (F S₂.1 ⟨i, (Finset.mem_filter.mp S₂.2).2⟩) ≤
      61 * thresh * ((k - k / 10 : ℕ) : ℝ) * (C.card : ℝ) ^ 2 := by
  let s : ℕ := k - k / 10
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : k ≠ 0))
  rw [← sum_inter_dist_eq dist F C]
  have hterm : ∀ S₁ ∈ C, ∀ S₂ ∈ C,
      ∑ i ∈ (S₁.1 ∩ S₂.1).attach,
        dist (F S₁ ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
          (F S₂ ⟨i.1, (Finset.mem_inter.mp i.2).2⟩) ≤
      (s : ℝ) * denseDiff dist (F S₁) (F S₂) := by
    intro S₁ _ S₂ _
    have hinter_pos : (0 : ℝ) < ((S₁.1 ∩ S₂.1).card : ℝ) := by
      linarith [inter_card_ge_four_fifths S₁ S₂]
    have hinter_le : ((S₁.1 ∩ S₂.1).card : ℝ) ≤ (s : ℝ) := by
      have : (S₁.1 ∩ S₂.1).card ≤ S₁.1.card := Finset.card_le_card Finset.inter_subset_left
      rw [S₁.2] at this
      exact_mod_cast this
    rw [denseDiff_eq, mul_div_assoc', le_div_iff₀ hinter_pos]
    have hnn : 0 ≤ ∑ i ∈ (S₁.1 ∩ S₂.1).attach,
        dist (F S₁ ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
          (F S₂ ⟨i.1, (Finset.mem_inter.mp i.2).2⟩) :=
      Finset.sum_nonneg fun _ _ ↦ hdist_nn _ _
    nlinarith
  calc ∑ S₁ ∈ C, ∑ S₂ ∈ C, ∑ i ∈ (S₁.1 ∩ S₂.1).attach,
          dist (F S₁ ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
            (F S₂ ⟨i.1, (Finset.mem_inter.mp i.2).2⟩)
      ≤ ∑ S₁ ∈ C, ∑ S₂ ∈ C, (s : ℝ) * denseDiff dist (F S₁) (F S₂) :=
        Finset.sum_le_sum fun S₁ h1 ↦ Finset.sum_le_sum fun S₂ h2 ↦ hterm S₁ h1 S₂ h2
    _ = (s : ℝ) * ∑ S₁ ∈ C, ∑ S₂ ∈ C, denseDiff dist (F S₁) (F S₂) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ 61 * thresh * (s : ℝ) * (C.card : ℝ) ^ 2 := by nlinarith

private lemma sum_denseDiffGlobal_clique_le {k : ℕ} {thresh : ℝ}
    (hthresh : 0 < thresh) (hk1 : 1 ≤ k)
    {α : Type*} (dist : α → α → ℝ)
    (hdist_nn : ∀ x y, 0 ≤ dist x y) (hdist_le : ∀ x y, dist x y ≤ 1)
    (F : ∀ S : {S : Finset (Fin k) // S.card = k - k / 10}, S.1 → α)
    (C : Finset {S : Finset (Fin k) // S.card = k - k / 10})
    (hC_pos : (0 : ℝ) < (C.card : ℝ)) (g : Fin k → α)
    (hg_32 : ∀ i : Fin k,
      let Ci := C.filter fun S ↦ i ∈ S.1
      (Ci.card : ℝ) *
          (∑ S ∈ Ci.attach, dist (F S.1 ⟨i, (Finset.mem_filter.mp S.2).2⟩) (g i)) ≤
        ∑ S₁ ∈ Ci.attach, ∑ S₂ ∈ Ci.attach,
          dist (F S₁.1 ⟨i, (Finset.mem_filter.mp S₁.2).2⟩)
            (F S₂.1 ⟨i, (Finset.mem_filter.mp S₂.2).2⟩))
    (hsum_pair : ∑ i : Fin k, ∑ S₁ ∈ (C.filter fun S ↦ i ∈ S.1).attach,
        ∑ S₂ ∈ (C.filter fun S ↦ i ∈ S.1).attach,
          dist (F S₁.1 ⟨i, (Finset.mem_filter.mp S₁.2).2⟩)
            (F S₂.1 ⟨i, (Finset.mem_filter.mp S₂.2).2⟩) ≤
      61 * thresh * ((k - k / 10 : ℕ) : ℝ) * (C.card : ℝ) ^ 2)
    (hD_card : ((Finset.univ.filter fun i : Fin k ↦
        ((C.filter fun S ↦ i ∈ S.1).card : ℝ) / (C.card : ℝ) ≤ 1 / 2).card : ℝ) ≤
      4 * thresh * (k : ℝ)) :
    ∑ S ∈ C, denseDiffGlobal dist (F S) g ≤ 150 * thresh * (C.card : ℝ) := by
  let s : ℕ := k - k / 10
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : k ≠ 0))
  have hs_ge : (9 / 10 : ℝ) * (k : ℝ) ≤ (s : ℝ) := by
    have hnat : 9 * k ≤ 10 * s := by omega
    have hreal : (9 * k : ℝ) ≤ 10 * (s : ℝ) := by exact_mod_cast hnat
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  let gSum : Fin k → ℝ := fun i ↦
    ∑ S ∈ (C.filter fun S ↦ i ∈ S.1).attach,
      dist (F S.1 ⟨i, (Finset.mem_filter.mp S.2).2⟩) (g i)
  let pairSum : Fin k → ℝ := fun i ↦
    ∑ S₁ ∈ (C.filter fun S ↦ i ∈ S.1).attach,
      ∑ S₂ ∈ (C.filter fun S ↦ i ∈ S.1).attach,
        dist (F S₁.1 ⟨i, (Finset.mem_filter.mp S₁.2).2⟩)
          (F S₂.1 ⟨i, (Finset.mem_filter.mp S₂.2).2⟩)
  let D : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦
    ((C.filter fun S ↦ i ∈ S.1).card : ℝ) / (C.card : ℝ) ≤ 1 / 2
  let Dc : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦
    ¬ ((C.filter fun S ↦ i ∈ S.1).card : ℝ) / (C.card : ℝ) ≤ 1 / 2
  have hsum_gD : ∑ i ∈ D, gSum i ≤ 5 * thresh * (s : ℝ) * (C.card : ℝ) := by
    have hle1 : ∑ i ∈ D, gSum i ≤ (D.card : ℝ) * (C.card : ℝ) := by
      calc ∑ i ∈ D, gSum i
          ≤ ∑ _i ∈ D, (C.card : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc gSum i ≤ ∑ _S ∈ (C.filter fun S ↦ i ∈ S.1).attach, (1 : ℝ) :=
                  Finset.sum_le_sum fun _ _ ↦ hdist_le _ _
              _ = ((C.filter fun S ↦ i ∈ S.1).card : ℝ) := by simp
              _ ≤ (C.card : ℝ) := by exact_mod_cast Finset.card_filter_le C _
        _ = (D.card : ℝ) * (C.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : (D.card : ℝ) ≤ 5 * thresh * (s : ℝ) := by nlinarith
    nlinarith
  have hsum_gDc : ∑ i ∈ Dc, gSum i ≤ 122 * thresh * (s : ℝ) * (C.card : ℝ) := by
    have hterm : ∀ i ∈ Dc, gSum i ≤ (2 / (C.card : ℝ)) * pairSum i := by
      intro i hi
      have hgt : (1 / 2 : ℝ) < ((C.filter fun S ↦ i ∈ S.1).card : ℝ) / (C.card : ℝ) :=
        not_le.mp (Finset.mem_filter.mp hi).2
      have hCi_gt : (C.card : ℝ) / 2 < ((C.filter fun S ↦ i ∈ S.1).card : ℝ) := by
        have := (lt_div_iff₀ hC_pos).mp hgt
        linarith
      have hgi_nn : 0 ≤ gSum i := Finset.sum_nonneg fun _ _ ↦ hdist_nn _ _
      have h32 : ((C.filter fun S ↦ i ∈ S.1).card : ℝ) * gSum i ≤ pairSum i := hg_32 i
      have hmul : ((C.card : ℝ) / 2) * gSum i ≤ pairSum i := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hC_pos]
      linarith
    have hpair_nn : ∀ i : Fin k, 0 ≤ pairSum i := fun i ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hdist_nn _ _
    have hsum_Dc_le : ∑ i ∈ Dc, pairSum i ≤ ∑ i : Fin k, pairSum i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hpair_nn i
    have hmul_le : (2 / (C.card : ℝ)) * ∑ i ∈ Dc, pairSum i ≤
        (2 / (C.card : ℝ)) * (61 * thresh * (s : ℝ) * (C.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (hsum_Dc_le.trans hsum_pair) (by positivity)
    have hsimp : (2 / (C.card : ℝ)) * (61 * thresh * (s : ℝ) * (C.card : ℝ) ^ 2) =
        122 * thresh * (s : ℝ) * (C.card : ℝ) := by
      field_simp [hC_pos.ne']
      ring
    calc ∑ i ∈ Dc, gSum i
        ≤ ∑ i ∈ Dc, (2 / (C.card : ℝ)) * pairSum i := Finset.sum_le_sum hterm
      _ = (2 / (C.card : ℝ)) * ∑ i ∈ Dc, pairSum i := (Finset.mul_sum _ _ _).symm
      _ ≤ 122 * thresh * (s : ℝ) * (C.card : ℝ) := hsimp ▸ hmul_le
  rw [sum_denseDiffGlobal_eq dist F C g, div_le_iff₀ hs_pos]
  have hsplit : ∑ i : Fin k, gSum i = ∑ i ∈ D, gSum i + ∑ i ∈ Dc, gSum i :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ gSum).symm
  change ∑ i : Fin k, gSum i ≤ _
  rw [hsplit]
  have h150 : (150 : ℝ) * thresh * (C.card : ℝ) * (s : ℝ) =
      150 * thresh * (s : ℝ) * (C.card : ℝ) := by ring
  rw [h150]
  have hprod_nn : 0 ≤ thresh * (s : ℝ) * (C.card : ℝ) := by positivity
  linarith

/-- Core Case-B bound for Theorem 48 (`0 < thresh < 1 / 300`): given a strong neighborhood `C`
from Claim 53, constructs `g` and `C_good ⊆ C` with `|C_good| ≥ |C| / 2`. -/
private lemma theorem48_small_thresh {k : ℕ} {thresh ν : ℝ}
    (hthresh : 0 < thresh) (hthresh_lt : thresh < 1 / 300)
    (hk1 : 1 ≤ k) (hk24 : 24 ≤ thresh * (k : ℝ))
    (hk16 : 16 * Real.exp (-15 * thresh ^ 2 * (k : ℝ)) < thresh)
    {α : Type*} [Nonempty α] (dist : α → α → ℝ)
    (hdist_nn : ∀ x y, 0 ≤ dist x y) (hdist_le : ∀ x y, dist x y ≤ 1)
    (hdist_symm : ∀ x y, dist x y = dist y x)
    (hdist_tri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (F : ∀ S : {S : Finset (Fin k) // S.card = k - k / 10}, S.1 → α)
    (hν_lb : Real.exp (-thresh ^ 2 * (k : ℝ) / 3) < ν)
    (hagree : ν ≤ denseAgree dist F thresh) :
    ∃ (S₀ : {S : Finset (Fin k) // S.card = k - k / 10})
      (g : Fin k → α)
      (C_good : Finset {S : Finset (Fin k) // S.card = k - k / 10}),
      let C := cfilter Finset.univ (fun S : {S : Finset (Fin k) // S.card = k - k / 10} ↦
        IsStrongEdge dist F thresh S S₀)
      (ν / 2) * (Fintype.card {S : Finset (Fin k) // S.card = k - k / 10} : ℝ) ≤ (C.card : ℝ) ∧
      C_good ⊆ C ∧
      (∀ S ∈ C_good, denseDiffGlobal dist (F S) g ≤ 300 * thresh) ∧
      (ν / 4) * (Fintype.card {S : Finset (Fin k) // S.card = k - k / 10} : ℝ) ≤
        (C_good.card : ℝ) ∧
      (∀ i : Fin k, (∃ S ∈ C, i ∈ S.1) → ∃ S ∈ C, ∃ hi : i ∈ S.1, g i = F S ⟨i, hi⟩) := by
  let V := {S : Finset (Fin k) // S.card = k - k / 10}
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := card_kSubsets_pos (Nat.sub_le k (k / 10))
  have hν_pos : 0 < ν := lt_trans (Real.exp_pos _) hν_lb
  obtain ⟨S₀, hS₀_deg, hS₀_clique⟩ :=
    claim53 hthresh hk16 dist hdist_nn hdist_le hdist_symm hdist_tri F hν_lb hagree
  let C : Finset V := cfilter Finset.univ (fun S : V ↦ IsStrongEdge dist F thresh S S₀)
  have hC_card : (ν / 2) * (Fintype.card V : ℝ) ≤ (C.card : ℝ) := by
    classical
    rw [uniformProb_eq, le_div_iff₀ hN_pos] at hS₀_deg
    have hsym : C = Finset.univ.filter fun S : V ↦ IsStrongEdge dist F thresh S₀ S := by
      dsimp only [C]
      rw [cfilter_eq_filter]
      ext S
      simp [isStrongEdge_comm hdist_symm]
    rwa [hsym]
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := lt_of_lt_of_le (by positivity) hC_card
  have hsum_diff : ∑ S₁ ∈ C, ∑ S₂ ∈ C, denseDiff dist (F S₁) (F S₂) ≤
      61 * thresh * (C.card : ℝ) ^ 2 :=
    sum_denseDiff_clique_le hthresh.le dist hdist_le F C hC_pos hS₀_clique
  have hsum_pair := sum_pairSum_le hk1 dist hdist_nn F C hsum_diff
  obtain ⟨g, hg_img, hg_32⟩ := exists_clique_minimizer dist F C
  have hν_54 : Real.exp (-thresh * (k : ℝ) / 150) < ν := by
    refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hν_lb
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hD_card := claim54_subtype hthresh hk24 hν_54 C hC_card
  have hsum_global := sum_denseDiffGlobal_clique_le hthresh hk1 dist hdist_nn hdist_le F C hC_pos
    g hg_32 hsum_pair hD_card
  classical
  let C_good : Finset V := C.filter fun S ↦ denseDiffGlobal dist (F S) g ≤ 300 * thresh
  let C_bad : Finset V := C.filter fun S ↦ ¬ denseDiffGlobal dist (F S) g ≤ 300 * thresh
  have hmarkov : (C.card : ℝ) / 2 ≤ (C_good.card : ℝ) := by
    have hpart : (C_good.card : ℝ) + (C_bad.card : ℝ) = (C.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := C)
        (fun S ↦ denseDiffGlobal dist (F S) g ≤ 300 * thresh)
    have hbad : 300 * thresh * (C_bad.card : ℝ) ≤ ∑ S ∈ C, denseDiffGlobal dist (F S) g := by
      calc 300 * thresh * (C_bad.card : ℝ)
          = ∑ _S ∈ C_bad, (300 * thresh) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ S ∈ C_bad, denseDiffGlobal dist (F S) g := by
            refine Finset.sum_le_sum fun S hS ↦ (not_le.mp (Finset.mem_filter.mp hS).2).le
        _ ≤ ∑ S ∈ C, denseDiffGlobal dist (F S) g :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ ↦
              denseDiffGlobal_nonneg hdist_nn _ _
    nlinarith
  refine ⟨S₀, g, C_good, hC_card, Finset.filter_subset _ _, ?_, ?_, hg_img⟩
  · intro S hS
    exact (Finset.mem_filter.mp hS).2
  · linarith

/-- Strengthened Theorem 48 returning the strong-neighborhood clique `C = {S | S - S₀}` of density
at least `ν / 2`, a subset `C_good ⊆ C` of density at least `ν / 4` on which
`denseDiffGlobal dist (F S) g ≤ 300 * thresh`, and the image guarantee that `g i` lies in
`{F S ⟨i, hi⟩ | S ∈ C, i ∈ S}` whenever that set is nonempty. -/
theorem theorem48_with_clique :
    ∀ thresh ∈ Set.Ioo (0 : ℝ) 1, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∀ {α : Type*} [Nonempty α] (dist : α → α → ℝ),
        (∀ x y, 0 ≤ dist x y) → (∀ x y, dist x y ≤ 1) →
        (∀ x y, dist x y = dist y x) → (∀ x y z, dist x z ≤ dist x y + dist y z) →
        ∀ (F : ∀ S : {S : Finset (Fin k) // S.card = k - k / 10}, S.1 → α) (ν : ℝ),
          Real.exp (-thresh ^ 2 * (k : ℝ) / 3) < ν →
          ν ≤ denseAgree dist F thresh →
          ∃ (S₀ : {S : Finset (Fin k) // S.card = k - k / 10})
            (g : Fin k → α)
            (C_good : Finset {S : Finset (Fin k) // S.card = k - k / 10}),
            let C := cfilter Finset.univ (fun S : {S : Finset (Fin k) // S.card = k - k / 10} ↦
              IsStrongEdge dist F thresh S S₀)
            (ν / 2) * (Fintype.card {S : Finset (Fin k) // S.card = k - k / 10} : ℝ) ≤
              (C.card : ℝ) ∧
            C_good ⊆ C ∧
            (∀ S ∈ C_good, denseDiffGlobal dist (F S) g ≤ 300 * thresh) ∧
            (ν / 4) * (Fintype.card {S : Finset (Fin k) // S.card = k - k / 10} : ℝ) ≤
              (C_good.card : ℝ) ∧
            (∀ i : Fin k, (∃ S ∈ C, i ∈ S.1) → ∃ S ∈ C, ∃ hi : i ∈ S.1, g i = F S ⟨i, hi⟩) := by
  intro thresh ⟨hthresh0, _⟩
  refine ⟨max 1 (max (Nat.ceil (24 / thresh)) (Nat.ceil (16 / (15 * thresh ^ 3)))), ?_⟩
  intro k hk α _ dist hdist_nn hdist_le hdist_symm hdist_tri F ν hν_lb hagree
  by_cases hlarge : (1 / 300 : ℝ) ≤ thresh
  · classical
    let V := {S : Finset (Fin k) // S.card = k - k / 10}
    have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := card_kSubsets_pos (Nat.sub_le k (k / 10))
    have hν_pos : 0 < ν := lt_trans (Real.exp_pos _) hν_lb
    have h50 := claim50 dist F thresh ν hagree
    rw [uniformProb_eq, le_div_iff₀ hN_pos] at h50
    have hShigh_ne : (Finset.univ.filter fun S₀ : V ↦
        ν / 2 ≤ uniformProb (IsStrongEdge dist F thresh S₀)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h0 : ((Finset.univ.filter fun S₀ : V ↦
          ν / 2 ≤ uniformProb (IsStrongEdge dist F thresh S₀)).card : ℝ) = 0 := by simp [hemp]
      have hpos : 0 < (ν / 2) * (Fintype.card V : ℝ) := by positivity
      linarith
    obtain ⟨S₀, hS₀_mem⟩ := hShigh_ne
    let C : Finset V := cfilter Finset.univ (fun S : V ↦ IsStrongEdge dist F thresh S S₀)
    have hC_card : (ν / 2) * (Fintype.card V : ℝ) ≤ (C.card : ℝ) := by
      have hdeg := (Finset.mem_filter.mp hS₀_mem).2
      rw [uniformProb_eq, le_div_iff₀ hN_pos] at hdeg
      have hsym : C = Finset.univ.filter fun S : V ↦ IsStrongEdge dist F thresh S₀ S := by
        dsimp only [C]
        rw [cfilter_eq_filter]
        ext S
        simp [isStrongEdge_comm hdist_symm]
      rwa [hsym]
    obtain ⟨g, hg_img, _⟩ := exists_clique_minimizer dist F C
    refine ⟨S₀, g, C, hC_card, Finset.Subset.rfl, ?_, ?_, hg_img⟩
    · intro S _
      exact (denseDiffGlobal_le_one hdist_le (F S) g).trans (by linarith)
    · linarith
  · push Not at hlarge
    have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
    have hk24_nat : Nat.ceil (24 / thresh) ≤ k :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    have hk24 : 24 ≤ thresh * (k : ℝ) := by
      have hceil : (24 / thresh : ℝ) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hk24_nat)
      have hmul := (div_le_iff₀ hthresh0).mp hceil
      linarith
    have hk16_nat : Nat.ceil (16 / (15 * thresh ^ 3)) ≤ k :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    have hk16 : 16 * Real.exp (-15 * thresh ^ 2 * (k : ℝ)) < thresh := by
      have hceil : (16 / (15 * thresh ^ 3) : ℝ) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hk16_nat)
      have hden_pos : 0 < 15 * thresh ^ 3 := by positivity
      have hmul : 16 ≤ 15 * thresh ^ 3 * (k : ℝ) := by
        have := (div_le_iff₀ hden_pos).mp hceil
        linarith
      have hexp : 15 * thresh ^ 2 * (k : ℝ) < Real.exp (15 * thresh ^ 2 * (k : ℝ)) := by
        linarith [Real.add_one_le_exp (15 * thresh ^ 2 * (k : ℝ))]
      have hprod : 16 < thresh * Real.exp (15 * thresh ^ 2 * (k : ℝ)) := by nlinarith
      have hneg : Real.exp (-15 * thresh ^ 2 * (k : ℝ)) =
          (Real.exp (15 * thresh ^ 2 * (k : ℝ)))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hneg, mul_inv_lt_iff₀ (Real.exp_pos _)]
      exact hprod
    exact theorem48_small_thresh hthresh0 hlarge hk1 hk24 hk16 dist hdist_nn hdist_le
      hdist_symm hdist_tri F hν_lb hagree

/-- Theorem 48 (Agreement Theorem in the Dense Case): for every `thresh ∈ (0, 1)`, for all
sufficiently large `k`, every collection `F` of local functions on `(k - k / 10)`-subsets with
`denseAgree dist F thresh > ν > exp (-thresh ^ 2 * k / 3)` admits a global function
`g : Fin k → α` that is `300 * thresh`-close to at least a `ν / 4` fraction of the local
functions. -/
theorem theorem48 :
    ∀ thresh ∈ Set.Ioo (0 : ℝ) 1, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∀ {α : Type*} [Nonempty α] (dist : α → α → ℝ),
        (∀ x y, 0 ≤ dist x y) → (∀ x y, dist x y ≤ 1) →
        (∀ x y, dist x y = dist y x) → (∀ x y z, dist x z ≤ dist x y + dist y z) →
        ∀ (F : ∀ S : {S : Finset (Fin k) // S.card = k - k / 10}, S.1 → α) (ν : ℝ),
          Real.exp (-thresh ^ 2 * (k : ℝ) / 3) < ν →
          ν < denseAgree dist F thresh →
          ∃ g : Fin k → α,
            ν / 4 ≤ uniformProb (fun S : {S : Finset (Fin k) // S.card = k - k / 10} ↦
              denseDiffGlobal dist (F S) g ≤ 300 * thresh) := by
  intro thresh hthresh
  obtain ⟨k₀, hk₀⟩ := theorem48_with_clique thresh hthresh
  refine ⟨k₀, fun k hk α _ dist hnn hle hsymm htri F ν hν_lb hagree ↦ ?_⟩
  classical
  obtain ⟨S₀, g, C_good, _, _, hgood_diff, hgood_card, _⟩ :=
    hk₀ k hk dist hnn hle hsymm htri F ν hν_lb hagree.le
  refine ⟨g, ?_⟩
  have hN_pos : (0 : ℝ) < (Fintype.card {S : Finset (Fin k) // S.card = k - k / 10} : ℝ) :=
    card_kSubsets_pos (Nat.sub_le k (k / 10))
  rw [uniformProb_eq, le_div_iff₀ hN_pos]
  have hsub : C_good ⊆ Finset.univ.filter (fun S : {S : Finset (Fin k) // S.card = k - k / 10} ↦
      denseDiffGlobal dist (F S) g ≤ 300 * thresh) := by
    intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood_diff S hS⟩
  have hcard_le : (C_good.card : ℝ) ≤
      ((Finset.univ.filter fun S : {S : Finset (Fin k) // S.card = k - k / 10} ↦
        denseDiffGlobal dist (F S) g ≤ 300 * thresh).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hgood_card.trans hcard_le

end Papers.lipics_ccc_2017_29

end
