module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Christian Ikenmeyer, Jeroen
   Zuiddam, "On Algebraic Branching Programs of Small Width", lipics-ccc-2017-20, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.20. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2017_20.FibonacciCompleteness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed Form of Generalized Fibonacci Polynomials and Planarity of Width-2 ABPs

This module formalizes the two remarks at the end of Section 3.2 of Bringmann, Ikenmeyer, and
Zuiddam (LIPIcs CCC 2017, doi:10.4230/LIPIcs.CCC.2017.20) on standard Lean axioms:

- `fibPoly_eq_sum_supportingSets`: `F_n(x_0, ..., x_{n-1})` equals the sum of `∏_{i ∈ S} x_i`
  over all supporting sets `S`.
- `cycFibPoly_eq_sum_validCyclicPairStarts` (sharp repair of the cyclic closed-form remark),
  `cycFibPoly_ne_sum_cyclicSupportingSets_even` (counterexample for even `n`), and
  `cycFibPoly_eq_sum_cyclicSupportingSets_of_odd` (the set-sum formula holds for all odd `n`).
- `IsPlanarLayer`, `qMat_mul_qMat_planar`, and `exists_planar_width_two_ABP` (planarity remark).
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### 1. Remark: Closed Form via Supporting Sets and Cyclic Matchings -/

section ClosedFormSupportingSets

/-- A set `S ⊆ Fin n` is a *supporting set* if `Sᶜ` can be covered by a disjoint union of
adjacent pairs `{i, i + 1}` (`i.val + 1 < n`). Equivalently, `A` is a valid set of left
endpoints of removed pairs (`∀ a ∈ A, ∃ ha : a.val + 1 < n, ⟨a.val + 1, ha⟩ ∉ A`) and
`S = Finset.univ \ (A ∪ A.map succ)`. -/
@[expose]
def IsValidPairStarts (n : ℕ) (A : Finset (Fin n)) : Prop :=
  ∀ a ∈ A, ∃ ha : a.val + 1 < n, ⟨a.val + 1, ha⟩ ∉ A

instance instDecidableIsValidPairStarts (n : ℕ) (A : Finset (Fin n)) :
    Decidable (IsValidPairStarts n A) :=
  decidable_of_iff
    (∀ a ∈ A, ∃ b : Fin n, b.val = a.val + 1 ∧ b ∉ A)
    ⟨fun h a ha ↦ by
      obtain ⟨b, hbv, hbn⟩ := h a ha
      have hlt : a.val + 1 < n := hbv ▸ b.isLt
      exact ⟨hlt, by rwa [show (⟨a.val + 1, hlt⟩ : Fin n) = b from Fin.ext hbv.symm]⟩,
     fun h a ha ↦ by
      obtain ⟨hlt, hn⟩ := h a ha
      exact ⟨⟨a.val + 1, hlt⟩, rfl, hn⟩⟩

/-- Union of the adjacent pairs `{a, a + 1}` indexed by starting positions `a ∈ A`. -/
@[expose]
def pairUnion (n : ℕ) (A : Finset (Fin n)) : Finset (Fin n) :=
  A ∪ A.biUnion fun a ↦ if ha : a.val + 1 < n then {⟨a.val + 1, ha⟩} else ∅

/-- A subset `S ⊆ Fin n` is a supporting set if it arises by removing a disjoint union of
adjacent pairs from `Fin n`. -/
@[expose]
def IsSupportingSet (n : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ A : Finset (Fin n), IsValidPairStarts n A ∧ S = Finset.univ \ pairUnion n A

instance instDecidableIsSupportingSet (n : ℕ) (S : Finset (Fin n)) :
    Decidable (IsSupportingSet n S) :=
  Fintype.decidableExistsFintype

private lemma isSupportingSet_zero (S : Finset (Fin 0)) : IsSupportingSet 0 S ↔ S = ∅ := by
  refine ⟨fun _ ↦ Subsingleton.elim _ _, fun h ↦ ⟨∅, fun a ↦ a.elim0, ?_⟩⟩
  rw [h]; ext x; exact x.elim0

private lemma isSupportingSet_one (S : Finset (Fin 1)) : IsSupportingSet 1 S ↔ S = {0} := by
  refine ⟨fun ⟨A, hA, hS⟩ ↦ ?_, fun h ↦ ⟨∅, fun a ha ↦ (Finset.notMem_empty _ ha).elim, ?_⟩⟩
  · have hA0 : A = ∅ := Finset.eq_empty_of_forall_notMem fun a ha ↦ by
      obtain ⟨ha1, _⟩ := hA a ha; omega
    rw [hA0] at hS; rw [hS]; ext x; fin_cases x; simp [pairUnion]
  · ext x; fin_cases x; simp [pairUnion, h]

private lemma mem_pairUnion_iff {n : ℕ} {A : Finset (Fin n)} {x : Fin n} :
    x ∈ pairUnion n A ↔ x ∈ A ∨ ∃ a ∈ A, a.val + 1 = x.val := by
  simp only [pairUnion, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (hx | ⟨a, ha, h⟩)
    · exact Or.inl hx
    · split_ifs at h with ha_lt
      · exact Or.inr ⟨a, ha, congrArg Fin.val (Finset.mem_singleton.mp h).symm⟩
      · simp at h
  · rintro (hx | ⟨a, ha, heq⟩)
    · exact Or.inl hx
    · right
      have ha_lt : a.val + 1 < n := by omega
      have hx_eq : (⟨a.val + 1, ha_lt⟩ : Fin n) = x := Fin.ext heq
      refine ⟨a, ha, ?_⟩
      rw [← hx_eq]
      simp [ha_lt]

private lemma pairUnion_injective (n : ℕ) {A₁ A₂ : Finset (Fin n)}
    (h1 : IsValidPairStarts n A₁) (h2 : IsValidPairStarts n A₂)
    (hpu : pairUnion n A₁ = pairUnion n A₂) : A₁ = A₂ := by
  have hind : ∀ m : ℕ, ∀ hm : m < n, (⟨m, hm⟩ ∈ A₁ ↔ ⟨m, hm⟩ ∈ A₂) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro hm
      have hpu_m : ⟨m, hm⟩ ∈ pairUnion n A₁ ↔ ⟨m, hm⟩ ∈ pairUnion n A₂ := by rw [hpu]
      rcases m with _ | m'
      · simp only [mem_pairUnion_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          exists_false, or_false] at hpu_m
        exact hpu_m
      · have hprev := ihm m' (by omega) (by omega)
        have hpred : ∀ (B : Finset (Fin n)),
            ⟨m' + 1, hm⟩ ∈ pairUnion n B ↔
              ⟨m' + 1, hm⟩ ∈ B ∨ ⟨m', by omega⟩ ∈ B := fun B ↦ by
          rw [mem_pairUnion_iff]
          constructor
          · rintro (h | ⟨a, ha, heq⟩)
            · exact Or.inl h
            · have ha_eq : a = ⟨m', by omega⟩ := Fin.ext (by simp at heq; omega)
              exact Or.inr (ha_eq ▸ ha)
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr ⟨⟨m', by omega⟩, h, rfl⟩
        rw [hpred A₁, hpred A₂] at hpu_m
        by_cases hm'_in : (⟨m', by omega⟩ : Fin n) ∈ A₁
        · have hm'_in2 : (⟨m', by omega⟩ : Fin n) ∈ A₂ := hprev.mp hm'_in
          have hnot1 : (⟨m' + 1, hm⟩ : Fin n) ∉ A₁ := by
            obtain ⟨_, hn⟩ := h1 _ hm'_in; convert hn
          have hnot2 : (⟨m' + 1, hm⟩ : Fin n) ∉ A₂ := by
            obtain ⟨_, hn⟩ := h2 _ hm'_in2; convert hn
          simp [hnot1, hnot2]
        · have hm'_n2 : (⟨m', by omega⟩ : Fin n) ∉ A₂ := by rwa [← hprev]
          simpa [hm'_in, hm'_n2] using hpu_m
  ext x; exact hind x.val x.isLt

/-- **Remark (Closed form for `F_n`)**: `fibPoly F n` equals `∑_{S supporting} ∏_{i ∈ S} X i`. -/
theorem fibPoly_eq_sum_supportingSets (F : Type*) [CommSemiring F] (n : ℕ) :
    fibPoly F n =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (IsSupportingSet n),
        ∏ i ∈ S, MvPolynomial.X i := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [fibPoly_zero]
      have hfilt : (Finset.univ : Finset (Finset (Fin 0))).filter (IsSupportingSet 0) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          isSupportingSet_zero]
      rw [hfilt, Finset.sum_singleton, Finset.prod_empty]
    | 1 =>
      simp only [fibPoly_one]
      have hfilt : (Finset.univ : Finset (Finset (Fin 1))).filter (IsSupportingSet 1) = {{0}} := by
        ext S; simp [isSupportingSet_one]
      rw [hfilt, Finset.sum_singleton, Finset.prod_singleton]
    | k + 2 =>
      rw [fibPoly_succ_succ, ih (k + 1) (by omega), ih k (by omega), map_sum, map_sum,
        Finset.mul_sum]
      let allS := (Finset.univ : Finset (Finset (Fin (k + 2)))).filter (IsSupportingSet (k + 2))
      let inLast := allS.filter (fun S ↦ Fin.last (k + 1) ∈ S)
      let notInLast := allS.filter (fun S ↦ Fin.last (k + 1) ∉ S)
      have hsplit : ∑ S ∈ allS, (∏ i ∈ S, MvPolynomial.X i : MvPolynomial (Fin (k + 2)) F) =
          (∑ S ∈ inLast, ∏ i ∈ S, MvPolynomial.X i) +
            ∑ S ∈ notInLast, ∏ i ∈ S, MvPolynomial.X i := by
        rw [← Finset.sum_filter_add_sum_filter_not allS (fun S ↦ Fin.last (k + 1) ∈ S)]
      rw [hsplit]; congr 1
      · refine Finset.sum_bij (fun S _ ↦ insert (Fin.last (k + 1)) (S.map Fin.castSuccEmb))
          (fun S hS ↦ ?_) (fun S₁ _ S₂ _ heq ↦ ?_) (fun S hS ↦ ?_) (fun S _ ↦ ?_)
        · obtain ⟨A, hA, rfl⟩ := (Finset.mem_filter.mp hS).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_insert_self _ _⟩
          refine ⟨A.map Fin.castSuccEmb, fun a ha ↦ ?_, ?_⟩
          · obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha
            obtain ⟨ha₀_lt, ha₀_nmem⟩ := hA a₀ ha₀
            refine ⟨by simp; omega, fun hmem ↦ ?_⟩
            obtain ⟨b₀, hb₀, hb_eq⟩ := Finset.mem_map.mp hmem
            have hb_val : b₀ = ⟨a₀.val + 1, ha₀_lt⟩ := Fin.ext (by
              simpa using congrArg Fin.val hb_eq)
            exact ha₀_nmem (hb_val ▸ hb₀)
          · ext x; induction x using Fin.lastCases with
            | cast x =>
              simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map,
                Finset.mem_sdiff, Finset.mem_univ, true_and, Fin.castSuccEmb_apply,
                Fin.castSucc_inj, exists_eq_right, mem_pairUnion_iff]
              apply not_congr
              constructor
              · rintro (hxA | ⟨a₀, ha₀, heq⟩)
                · exact Or.inl hxA
                · exact Or.inr ⟨Fin.castSucc a₀, ⟨a₀, ha₀, rfl⟩, by simpa using heq⟩
              · rintro (hxA | ⟨a, ⟨a₀, ha₀, rfl⟩, heq⟩)
                · exact Or.inl hxA
                · exact Or.inr ⟨a₀, ha₀, by simpa using heq⟩
            | last =>
              simp only [Finset.mem_insert_self, Finset.mem_sdiff, Finset.mem_univ, true_and,
                mem_pairUnion_iff, Finset.mem_map, Fin.castSuccEmb_apply, true_iff]
              rintro (⟨a₀, _, ha⟩ | ⟨a, ⟨a₀, ha₀, rfl⟩, heq⟩)
              · exact Fin.castSucc_ne_last a₀ ha
              · obtain ⟨ha₀_lt, _⟩ := hA a₀ ha₀
                simp at heq; omega
        · ext x
          have hmem : Fin.castSucc x ∈ insert (Fin.last (k + 1)) (S₁.map Fin.castSuccEmb) ↔
              Fin.castSucc x ∈ insert (Fin.last (k + 1)) (S₂.map Fin.castSuccEmb) := by
            rw [heq]
          simpa [Fin.castSucc_ne_last] using hmem
        · obtain ⟨hS_all, hlast⟩ := Finset.mem_filter.mp hS
          obtain ⟨A, hA, rfl⟩ := (Finset.mem_filter.mp hS_all).2
          have hlast_not : Fin.last (k + 1) ∉ pairUnion (k + 2) A := by simpa using hlast
          have hA_not_k : (⟨k, by omega⟩ : Fin (k + 2)) ∉ A := fun h ↦ by
            apply hlast_not
            exact mem_pairUnion_iff.mpr (Or.inr ⟨⟨k, by omega⟩, h, rfl⟩)
          let A₀ : Finset (Fin (k + 1)) := A.preimage Fin.castSucc
            fun _ _ _ _ h ↦ Fin.castSucc_injective _ h
          refine ⟨Finset.univ \ pairUnion (k + 1) A₀,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨A₀, fun a ha ↦ ?_, rfl⟩⟩, ?_⟩
          · have ha' : Fin.castSucc a ∈ A := Finset.mem_preimage.mp ha
            obtain ⟨hlt, hn⟩ := hA _ ha'
            have hne_k : Fin.castSucc a ≠ ⟨k, by omega⟩ := fun h ↦ hA_not_k (h ▸ ha')
            have hlt₀ : a.val + 1 < k + 1 := by
              have := Fin.val_ne_of_ne hne_k; simp at this; omega
            exact ⟨hlt₀, fun hmem ↦ hn (by simpa [A₀] using Finset.mem_preimage.mp hmem)⟩
          · ext x; induction x using Fin.lastCases with
            | cast x =>
              simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map,
                Finset.mem_sdiff, Finset.mem_univ, true_and, Fin.castSuccEmb_apply,
                Fin.castSucc_inj, exists_eq_right, mem_pairUnion_iff]
              apply not_congr
              constructor
              · rintro (hx | ⟨a, ha, heq⟩)
                · exact Or.inl (Finset.mem_preimage.mp hx)
                · exact Or.inr ⟨Fin.castSucc a, Finset.mem_preimage.mp ha, by simpa using heq⟩
              · rintro (hx | ⟨a, ha, heq⟩)
                · exact Or.inl (Finset.mem_preimage.mpr hx)
                · have ha_lt : a.val < k + 1 := by simp at heq; omega
                  exact Or.inr ⟨⟨a.val, ha_lt⟩, Finset.mem_preimage.mpr
                    (by rw [show Fin.castSucc ⟨a.val, ha_lt⟩ = a from Fin.ext rfl]; exact ha), heq⟩
            | last => simp [hlast_not]
        · rw [Finset.prod_insert (by simp [Fin.castSucc_ne_last]), map_prod, Finset.prod_map]
          simp [Fin.castSuccEmb_apply]
      · let castK : Fin k ↪ Fin (k + 2) := ⟨Fin.castLE (by omega), fun _ _ h ↦
          Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hcastK_val : ∀ z : Fin k, (castK z).val = z.val := fun _ ↦ rfl
        refine Finset.sum_bij (fun S _ ↦ S.map castK)
          (fun S hS ↦ ?_) (fun S₁ _ S₂ _ heq ↦ Finset.map_injective castK heq)
          (fun S hS ↦ ?_) (fun S _ ↦ ?_)
        · obtain ⟨A, hA, rfl⟩ := (Finset.mem_filter.mp hS).2
          let A' : Finset (Fin (k + 2)) := insert ⟨k, by omega⟩ (A.map castK)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨A', fun a ha ↦ ?_, ?_⟩⟩, ?_⟩
          · rcases Finset.mem_insert.mp ha with rfl | ha'
            · refine ⟨by dsimp; omega, fun hmem ↦ ?_⟩
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · have := congrArg Fin.val h1; dsimp at this; omega
              · obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h2
                have := congrArg Fin.val hb; rw [hcastK_val] at this; dsimp at this; omega
            · obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha'
              obtain ⟨ha₀_lt, ha₀_nmem⟩ := hA a₀ ha₀
              refine ⟨by rw [hcastK_val]; omega, fun hmem ↦ ?_⟩
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · have h1v := congrArg Fin.val h1; dsimp only at h1v
                rw [hcastK_val] at h1v; omega
              · obtain ⟨b, hb, hb_eq⟩ := Finset.mem_map.mp h2
                have hb_val : b = ⟨a₀.val + 1, ha₀_lt⟩ := Fin.ext (by
                  have hbv := congrArg Fin.val hb_eq; dsimp only at hbv
                  rw [hcastK_val, hcastK_val] at hbv; exact hbv)
                exact ha₀_nmem (hb_val ▸ hb)
          · ext x
            simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
              mem_pairUnion_iff]
            by_cases hx_lt : x.val < k
            · let x₀ : Fin k := ⟨x.val, hx_lt⟩
              have hcast : castK x₀ = x := Fin.ext rfl
              constructor
              · rintro ⟨y, hy, hyx⟩
                have hy_eq : y = x₀ := castK.injective (hyx.trans hcast.symm)
                subst hy_eq
                intro hmem; apply hy
                rcases hmem with hxA' | ⟨a, ha, heq⟩
                · rcases Finset.mem_insert.mp hxA' with h1 | h2
                  · have := congrArg Fin.val h1; dsimp [x₀] at this; omega
                  · obtain ⟨a₀, ha₀, ha_eq⟩ := Finset.mem_map.mp h2
                    exact Or.inl ((castK.injective (ha_eq.trans hcast.symm)) ▸ ha₀)
                · rcases Finset.mem_insert.mp ha with rfl | ha'
                  · dsimp at heq; omega
                  · obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha'
                    exact Or.inr ⟨a₀, ha₀, by rw [hcastK_val] at heq; exact heq⟩
              · intro hx
                refine ⟨x₀, fun hmem ↦ hx ?_, hcast⟩
                rcases hmem with hxA | ⟨a₀, ha₀, heq⟩
                · exact Or.inl (Finset.mem_insert_of_mem
                    (Finset.mem_map.mpr ⟨x₀, hxA, hcast⟩))
                · exact Or.inr ⟨castK a₀, Finset.mem_insert_of_mem
                    (Finset.mem_map.mpr ⟨a₀, ha₀, rfl⟩), by rw [hcastK_val]; exact heq⟩
            · constructor
              · rintro ⟨y, _, hyx⟩
                have := congrArg Fin.val hyx; rw [hcastK_val] at this; omega
              · intro hx
                exfalso; apply hx
                have hcases : x.val = k ∨ x.val = k + 1 := by omega
                rcases hcases with hk | hk1
                · exact Or.inl ((Fin.ext hk.symm : (⟨k, by omega⟩ : Fin (k + 2)) = x) ▸
                    Finset.mem_insert_self _ _)
                · exact Or.inr ⟨⟨k, by omega⟩, Finset.mem_insert_self _ _, by dsimp; omega⟩
          · simp only [Finset.mem_map, not_exists, not_and]
            intro y _ hy
            have := congrArg Fin.val hy; rw [hcastK_val] at this; simp [Fin.last] at this; omega
        · obtain ⟨hS_all, hnotlast⟩ := Finset.mem_filter.mp hS
          obtain ⟨A, hA, rfl⟩ := (Finset.mem_filter.mp hS_all).2
          have hlast_in : Fin.last (k + 1) ∈ pairUnion (k + 2) A := by
            by_contra hnot; exact hnotlast (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
          have hk_in : (⟨k, by omega⟩ : Fin (k + 2)) ∈ A := by
            rcases mem_pairUnion_iff.mp hlast_in with h1 | ⟨a, ha, heq⟩
            · obtain ⟨hlt, _⟩ := hA _ h1; simp [Fin.last] at hlt
            · have ha_eq : a = ⟨k, by omega⟩ := Fin.ext (by simp [Fin.last] at heq; omega)
              exact ha_eq ▸ ha
          have hk_pred_not : ∀ a ∈ A, a.val + 1 ≠ k := fun a ha heq ↦ by
            obtain ⟨hlt, hnot⟩ := hA a ha
            exact hnot ((Fin.ext heq : (⟨a.val + 1, hlt⟩ : Fin (k + 2)) = ⟨k, by omega⟩) ▸ hk_in)
          let A₀ : Finset (Fin k) := A.preimage castK (fun _ _ _ _ h ↦ castK.injective h)
          refine ⟨Finset.univ \ pairUnion k A₀,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨A₀, fun a ha ↦ ?_, rfl⟩⟩, ?_⟩
          · have ha' : castK a ∈ A := Finset.mem_preimage.mp ha
            obtain ⟨hlt, hn⟩ := hA _ ha'
            have hne := hk_pred_not _ ha'
            have ha_lt : a.val + 1 < k := by rw [hcastK_val] at hlt hne; omega
            exact ⟨ha_lt, fun hmem ↦ hn (by
              have hmem' := Finset.mem_preimage.mp hmem
              have heq_w : castK ⟨a.val + 1, ha_lt⟩ = ⟨(castK a).val + 1, hlt⟩ :=
                Fin.ext (by dsimp; rw [hcastK_val, hcastK_val])
              exact heq_w ▸ hmem')⟩
          · ext x
            simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
              mem_pairUnion_iff]
            by_cases hx_lt : x.val < k
            · let x₀ : Fin k := ⟨x.val, hx_lt⟩
              have hcast : castK x₀ = x := Fin.ext rfl
              constructor
              · rintro ⟨y, hy, hyx⟩ hmem
                have hy_eq : y = x₀ := castK.injective (hyx.trans hcast.symm)
                subst hy_eq
                apply hy
                rcases hmem with hx | ⟨a, ha, heq⟩
                · exact Or.inl (Finset.mem_preimage.mpr (hcast.symm ▸ hx))
                · have hx₀ : x₀.val = x.val := rfl
                  have ha_lt : a.val < k := by omega
                  have hca : castK ⟨a.val, ha_lt⟩ = a := Fin.ext (hcastK_val _)
                  exact Or.inr ⟨⟨a.val, ha_lt⟩, Finset.mem_preimage.mpr (hca.symm ▸ ha), heq⟩
              · intro hx
                refine ⟨x₀, fun hmem ↦ hx ?_, hcast⟩
                rcases hmem with hxA | ⟨a, ha, heq⟩
                · exact Or.inl (hcast ▸ Finset.mem_preimage.mp hxA)
                · exact Or.inr ⟨castK a, Finset.mem_preimage.mp ha, by rw [hcastK_val]; exact heq⟩
            · constructor
              · rintro ⟨y, _, hyx⟩
                have := congrArg Fin.val hyx; rw [hcastK_val] at this; omega
              · intro hx
                exfalso; apply hx
                have hcases : x.val = k ∨ x.val = k + 1 := by omega
                rcases hcases with h1 | h2
                · exact Or.inl ((Fin.ext h1.symm : (⟨k, by omega⟩ : Fin (k + 2)) = x) ▸ hk_in)
                · exact Or.inr ⟨⟨k, by omega⟩, hk_in, by dsimp; omega⟩
        · rw [map_prod, Finset.prod_map]
          simp only [MvPolynomial.rename_X]
          rfl

/-- A cyclic pair start set `A ⊆ Fin n` (`1 < n`) specifies disjoint cyclicly adjacent pairs
`{a, (a + 1) % n}`. -/
@[expose]
def IsValidCyclicPairStarts (n : ℕ) (A : Finset (Fin n)) : Prop :=
  ∀ a ∈ A, ∃ hn : 1 < n, ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∉ A

instance instDecidableIsValidCyclicPairStarts (n : ℕ) (A : Finset (Fin n)) :
    Decidable (IsValidCyclicPairStarts n A) :=
  decidable_of_iff
    (∀ a ∈ A, 1 < n ∧ ∃ b : Fin n, b.val = (a.val + 1) % n ∧ b ∉ A)
    ⟨fun h a ha ↦ by
      obtain ⟨hlt, b, hbv, hbn⟩ := h a ha
      refine ⟨hlt, ?_⟩
      rwa [show (⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b from
        Fin.ext hbv.symm],
     fun h a ha ↦ by
      obtain ⟨hlt, hn⟩ := h a ha
      exact ⟨hlt, ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩, rfl, hn⟩⟩

/-- Union of the cyclically adjacent pairs `{a, (a + 1) mod n}` for `a ∈ A`. -/
@[expose]
def cyclicPairUnion (n : ℕ) (A : Finset (Fin n)) : Finset (Fin n) :=
  A ∪ A.biUnion fun a ↦
    if hn : 0 < n then {⟨(a.val + 1) % n, Nat.mod_lt _ hn⟩} else ∅

/-- A subset `S ⊆ Fin n` is a cyclic supporting set if it arises by removing a disjoint union
of cyclically adjacent pairs from `Fin n`. -/
@[expose]
def IsCyclicSupportingSet (n : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ A : Finset (Fin n), IsValidCyclicPairStarts n A ∧ S = Finset.univ \ cyclicPairUnion n A

instance instDecidableIsCyclicSupportingSet (n : ℕ) (S : Finset (Fin n)) :
    Decidable (IsCyclicSupportingSet n S) :=
  Fintype.decidableExistsFintype

private lemma mem_cyclicPairUnion_iff {n : ℕ} (hn : 0 < n) {A : Finset (Fin n)} {x : Fin n} :
    x ∈ cyclicPairUnion n A ↔ x ∈ A ∨ ∃ a ∈ A, (a.val + 1) % n = x.val := by
  simp only [cyclicPairUnion, Finset.mem_union, Finset.mem_biUnion, hn, ↓reduceDIte,
    Finset.mem_singleton]
  constructor
  · rintro (hx | ⟨a, ha, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (hx | ⟨a, ha, heq⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨a, ha, Fin.ext heq.symm⟩

private noncomputable def supportingWitness {n : ℕ} {S : Finset (Fin n)}
    (hS : IsSupportingSet n S) : Finset (Fin n) :=
  Classical.choose hS

private lemma supportingWitness_spec {n : ℕ} {S : Finset (Fin n)}
    (hS : IsSupportingSet n S) :
    IsValidPairStarts n (supportingWitness hS) ∧
      S = Finset.univ \ pairUnion n (supportingWitness hS) :=
  Classical.choose_spec hS

private lemma matMap_mul_sp {A B H : Type*} [Semiring A] [Semiring B]
    [FunLike H A B] [RingHomClass H A B] {k : ℕ} (φ : H)
    (M N : Matrix (Fin k) (Fin k) A) :
    (M * N).map φ = M.map φ * N.map φ :=
  Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, map_sum, map_mul]

/-- **Sharp repair of Remark (Closed form for `C_n`, valid for all `n ≥ 1`)**: summing over
valid cyclic pair matchings `A` (which counts `∅` twice when `n ≥ 2` is even, since `C_n` has
two cyclic dimer covers) gives `cycFibPoly F n` for every `n ≥ 1`. -/
theorem cycFibPoly_eq_sum_validCyclicPairStarts (F : Type*) [CommSemiring F]
    {n : ℕ} (hn : 1 ≤ n) :
    cycFibPoly F n =
      ∑ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (IsValidCyclicPairStarts n),
        ∏ i ∈ Finset.univ \ cyclicPairUnion n A, MvPolynomial.X i := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      simp only [cycFibPoly_eq_trace, fibMatList_eq, List.ofFn_succ, List.ofFn_zero,
        List.prod_cons, List.prod_nil, Matrix.mul_one, Matrix.trace_fin_two,
        QMat_zero_zero, QMat_one_one, add_zero]
      have hfilt : (Finset.univ : Finset (Finset (Fin 1))).filter
          (IsValidCyclicPairStarts 1) = {∅} := by
        ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun h ↦ Finset.eq_empty_of_forall_notMem fun a ha ↦ by
          obtain ⟨h1, _⟩ := h a ha; omega, fun h a ha ↦ by rw [h] at ha; cases ha⟩
      rw [hfilt, Finset.sum_singleton]
      have hset : (Finset.univ : Finset (Fin 1)) \ cyclicPairUnion 1 ∅ = {0} := by
        ext x; fin_cases x; simp [cyclicPairUnion]
      rw [hset, Finset.prod_singleton]; rfl
    | succ k =>
      have htrace_rec : cycFibPoly F (k + 2) =
          fibPoly F (k + 2) +
            MvPolynomial.rename (fun i : Fin k ↦ ⟨i.val + 1, by omega⟩) (fibPoly F k) := by
        rw [cycFibPoly_eq_trace, Matrix.trace_fin_two, (fibMatList_prod_col0 F (k + 2)).1]
        congr 1
        let mid : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (k + 2)) F) :=
          (fibMatList F k |>.map (Matrix.map ·
            (MvPolynomial.rename fun i : Fin k ↦ ⟨i.val + 1, by omega⟩))).prod
        have hmid_eq : (fibMatList F (k + 2)).prod =
            QMat (MvPolynomial.X (Fin.last (k + 1))) * mid * QMat (MvPolynomial.X 0) := by
          have hlist : fibMatList F (k + 2) =
              QMat (MvPolynomial.X (Fin.last (k + 1))) ::
                ((fibMatList F k).map (Matrix.map ·
                  (MvPolynomial.rename fun i : Fin k ↦ ⟨i.val + 1, by omega⟩)) ++
                [QMat (MvPolynomial.X 0)]) := by
            rw [fibMatList_eq, List.ofFn_succ, List.ofFn_succ', fibMatList_eq, List.map_ofFn]
            simp only [List.concat_eq_append, List.cons.injEq, Fin.rev_zero, Fin.succ_last,
              Fin.rev_last, true_and]
            refine congrArg (· ++ [QMat (MvPolynomial.X 0)])
              (congrArg List.ofFn (funext fun i ↦ ?_))
            have hidx : i.castSucc.succ.rev = ⟨i.rev.val + 1, by omega⟩ := by
              ext; simp [Fin.rev]; omega
            dsimp only [Function.comp_def]
            rw [QMat_map _ (map_zero _) (map_one _), MvPolynomial.rename_X, hidx]
          rw [hlist, List.prod_cons, List.prod_append, List.prod_singleton, Matrix.mul_assoc]
        have hmid_00 : mid 0 0 =
            MvPolynomial.rename (fun i : Fin k ↦ ⟨i.val + 1, by omega⟩) (fibPoly F k) := by
          have hmap : mid = ((fibMatList F k).prod).map
              (MvPolynomial.rename fun i : Fin k ↦ ⟨i.val + 1, by omega⟩) := by
            dsimp only [mid]
            generalize fibMatList F k = L
            induction L with
            | nil => exact Matrix.ext fun a b ↦ by fin_cases a <;> fin_cases b <;> simp
            | cons M Ms ih => simp only [List.map_cons, List.prod_cons, ih, matMap_mul_sp]
          rw [hmap, Matrix.map_apply, (fibMatList_prod_col0 F k).1]
        rw [hmid_eq]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, QMat_zero_one, QMat_one_zero, QMat_one_one,
          zero_mul, mul_zero, one_mul, mul_one, add_zero]
        exact hmid_00
      rw [htrace_rec, fibPoly_eq_sum_supportingSets F (k + 2),
        fibPoly_eq_sum_supportingSets F k, map_sum]
      let allA := (Finset.univ : Finset (Finset (Fin (k + 2)))).filter
        (IsValidCyclicPairStarts (k + 2))
      rw [← Finset.sum_filter_add_sum_filter_not allA (fun A ↦ Fin.last (k + 1) ∉ A)]
      congr 1
      · let chooseA : ∀ S ∈ (Finset.univ : Finset (Finset (Fin (k + 2)))).filter
            (IsSupportingSet (k + 2)), Finset (Fin (k + 2)) :=
          fun S hS ↦ supportingWitness (Finset.mem_filter.mp hS).2
        refine Finset.sum_bij chooseA (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
          (fun A hA ↦ ?_) (fun S hS ↦ ?_)
        · obtain ⟨hA_val, _⟩ := supportingWitness_spec (Finset.mem_filter.mp hS).2
          have hlast_not : Fin.last (k + 1) ∉ chooseA S hS := fun h ↦ by
            obtain ⟨hlt, _⟩ := hA_val _ h; simp [Fin.last] at hlt
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha ↦ ?_⟩,
            hlast_not⟩
          obtain ⟨hlt, hnot⟩ := hA_val a ha
          refine ⟨by omega, ?_⟩
          have hmod : (a.val + 1) % (k + 2) = a.val + 1 := Nat.mod_eq_of_lt hlt
          simpa [hmod] using hnot
        · have h1 := (supportingWitness_spec (Finset.mem_filter.mp hS₁).2).2
          have h2 := (supportingWitness_spec (Finset.mem_filter.mp hS₂).2).2
          rw [h1, h2]; change Finset.univ \ pairUnion (k + 2) (chooseA S₁ hS₁) =
            Finset.univ \ pairUnion (k + 2) (chooseA S₂ hS₂); rw [heq]
        · obtain ⟨hA_all, hlast_not⟩ := Finset.mem_filter.mp hA
          have hA_cyc := (Finset.mem_filter.mp hA_all).2
          have hA_val : IsValidPairStarts (k + 2) A := fun a ha ↦ by
            obtain ⟨_, hnot⟩ := hA_cyc a ha
            have ha_ne : a ≠ Fin.last (k + 1) := fun heq ↦ hlast_not (heq ▸ ha)
            have ha_lt : a.val + 1 < k + 2 := by
              have := a.isLt; have := Fin.val_ne_of_ne ha_ne; simp [Fin.last] at this; omega
            have hmod : (a.val + 1) % (k + 2) = a.val + 1 := Nat.mod_eq_of_lt ha_lt
            exact ⟨ha_lt, by simpa [hmod] using hnot⟩
          let S := Finset.univ \ pairUnion (k + 2) A
          have hS_mem : S ∈ (Finset.univ : Finset (Finset (Fin (k + 2)))).filter
              (IsSupportingSet (k + 2)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨A, hA_val, rfl⟩⟩
          refine ⟨S, hS_mem, ?_⟩
          have hspec := supportingWitness_spec (Finset.mem_filter.mp hS_mem).2
          have hs_eq : pairUnion (k + 2) (supportingWitness (Finset.mem_filter.mp hS_mem).2) =
              pairUnion (k + 2) A := by
            have hcompl := congrArg (Finset.univ \ ·) hspec.2
            have hs1 : Finset.univ \ (Finset.univ \ pairUnion (k + 2)
                (supportingWitness (Finset.mem_filter.mp hS_mem).2)) =
                pairUnion (k + 2) (supportingWitness (Finset.mem_filter.mp hS_mem).2) := by
              ext x; simp
            have hs2 : Finset.univ \ (Finset.univ \ pairUnion (k + 2) A) =
                pairUnion (k + 2) A := by ext x; simp
            simpa [S, hs1, hs2] using hcompl.symm
          exact pairUnion_injective (k + 2) hspec.1 hA_val hs_eq
        · obtain ⟨hA_val, hS_eq⟩ := supportingWitness_spec (Finset.mem_filter.mp hS).2
          let A := supportingWitness (Finset.mem_filter.mp hS).2
          have hpu : pairUnion (k + 2) A = cyclicPairUnion (k + 2) A := by
            ext x
            rw [mem_pairUnion_iff, mem_cyclicPairUnion_iff (by omega)]
            refine or_congr_right (exists_congr fun a ↦ and_congr_right fun ha ↦ ?_)
            obtain ⟨hlt, _⟩ := hA_val a ha
            rw [Nat.mod_eq_of_lt hlt]
          change _ = ∏ i ∈ Finset.univ \ cyclicPairUnion (k + 2) A, MvPolynomial.X i
          rw [hS_eq, hpu]
      · let shiftK : Fin k ↪ Fin (k + 2) := ⟨fun i ↦ ⟨i.val + 1, by omega⟩, fun _ _ h ↦
          Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hshiftK_val : ∀ z : Fin k, (shiftK z).val = z.val + 1 := fun _ ↦ rfl
        let mapA : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (IsSupportingSet k),
            Finset (Fin (k + 2)) := fun S hS ↦
          insert (Fin.last (k + 1)) ((supportingWitness (Finset.mem_filter.mp hS).2).map shiftK)
        refine Finset.sum_bij mapA (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
          (fun A hA ↦ ?_) (fun S hS ↦ ?_)
        · obtain ⟨hA₀, _⟩ := supportingWitness_spec (Finset.mem_filter.mp hS).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha ↦ ?_⟩,
            by simp [mapA]⟩
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · refine ⟨by omega, fun hmem ↦ ?_⟩
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · have := congrArg Fin.val h1; simp [Fin.last] at this
            · obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h2
              have := congrArg Fin.val hb; rw [hshiftK_val] at this
              simp [Fin.last, Nat.mod_self] at this
          · obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha'
            obtain ⟨ha₀_lt, ha₀_nmem⟩ := hA₀ a₀ ha₀
            refine ⟨by omega, fun hmem ↦ ?_⟩
            have hmod : ((shiftK a₀).val + 1) % (k + 2) = a₀.val + 2 :=
              Nat.mod_eq_of_lt (by rw [hshiftK_val]; omega)
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · have h1v := congrArg Fin.val h1; dsimp only at h1v
              rw [hmod] at h1v; simp [Fin.last] at h1v; omega
            · obtain ⟨b, hb, hb_eq⟩ := Finset.mem_map.mp h2
              have hb_val : b = ⟨a₀.val + 1, ha₀_lt⟩ := Fin.ext (by
                have hbv := congrArg Fin.val hb_eq; dsimp only at hbv
                rw [hshiftK_val, hmod] at hbv; dsimp; omega)
              exact ha₀_nmem (hb_val ▸ hb)
        · have h1 := (supportingWitness_spec (Finset.mem_filter.mp hS₁).2).2
          have h2 := (supportingWitness_spec (Finset.mem_filter.mp hS₂).2).2
          have hA_eq : (supportingWitness (Finset.mem_filter.mp hS₁).2).map shiftK =
              (supportingWitness (Finset.mem_filter.mp hS₂).2).map shiftK := by
            ext x
            by_cases hx : x = Fin.last (k + 1)
            · subst hx
              simp only [Finset.mem_map]
              constructor <;> (rintro ⟨a, _, ha⟩; have := congrArg Fin.val ha
                               rw [hshiftK_val] at this; simp [Fin.last] at this; omega)
            · have hmem : x ∈ mapA S₁ hS₁ ↔ x ∈ mapA S₂ hS₂ := by rw [heq]
              simpa [mapA, hx] using hmem
          rw [h1, h2, Finset.map_injective shiftK hA_eq]
        · obtain ⟨hA_all, hlast_in⟩ := Finset.mem_filter.mp hA
          simp only [not_not] at hlast_in
          have hA_cyc := (Finset.mem_filter.mp hA_all).2
          have h0_not : (0 : Fin (k + 2)) ∉ A := by
            obtain ⟨_, hn⟩ := hA_cyc (Fin.last (k + 1)) hlast_in
            have hmod : ((Fin.last (k + 1)).val + 1) % (k + 2) = 0 := by
              simp [Fin.last, Nat.mod_self]
            simpa [hmod, Fin.ext_iff] using hn
          have hk_not : (⟨k, by omega⟩ : Fin (k + 2)) ∉ A := fun hk_in ↦ by
            obtain ⟨_, hn⟩ := hA_cyc ⟨k, by omega⟩ hk_in
            have hmod : (k + 1) % (k + 2) = k + 1 := Nat.mod_eq_of_lt (by omega)
            have hlast_eq : (⟨((⟨k, by omega⟩ : Fin (k + 2)).val + 1) % (k + 2),
                Nat.mod_lt _ (by omega)⟩ : Fin (k + 2)) = Fin.last (k + 1) :=
              Fin.ext (by dsimp; rw [hmod])
            exact hn (hlast_eq ▸ hlast_in)
          let A₀ : Finset (Fin k) := A.preimage shiftK (fun _ _ _ _ h ↦ shiftK.injective h)
          have hA₀_val : IsValidPairStarts k A₀ := fun a₀ ha₀ ↦ by
            have ha' : shiftK a₀ ∈ A := Finset.mem_preimage.mp ha₀
            have ha_ne_k : shiftK a₀ ≠ ⟨k, by omega⟩ := fun h ↦ hk_not (h ▸ ha')
            have ha₀_lt : a₀.val + 1 < k := by
              have := Fin.val_ne_of_ne ha_ne_k; rw [hshiftK_val] at this; dsimp at this
              have := a₀.isLt; omega
            obtain ⟨_, hn⟩ := hA_cyc (shiftK a₀) ha'
            have hmod : ((shiftK a₀).val + 1) % (k + 2) = a₀.val + 2 :=
              Nat.mod_eq_of_lt (by rw [hshiftK_val]; omega)
            refine ⟨ha₀_lt, fun hmem ↦ hn ?_⟩
            have hmem' := Finset.mem_preimage.mp hmem
            have heq_w : shiftK ⟨a₀.val + 1, ha₀_lt⟩ =
                ⟨((shiftK a₀).val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext (by rw [hshiftK_val]; dsimp; rw [hmod])
            exact heq_w ▸ hmem'
          let S := Finset.univ \ pairUnion k A₀
          have hS_mem : S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (IsSupportingSet k) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨A₀, hA₀_val, rfl⟩⟩
          refine ⟨S, hS_mem, ?_⟩
          have hspec := supportingWitness_spec (Finset.mem_filter.mp hS_mem).2
          have hs_eq : pairUnion k (supportingWitness (Finset.mem_filter.mp hS_mem).2) =
              pairUnion k A₀ := by
            have hcompl := congrArg (Finset.univ \ ·) hspec.2
            have hs1 : Finset.univ \ (Finset.univ \ pairUnion k
                (supportingWitness (Finset.mem_filter.mp hS_mem).2)) =
                pairUnion k (supportingWitness (Finset.mem_filter.mp hS_mem).2) := by
              ext x; simp
            have hs2 : Finset.univ \ (Finset.univ \ pairUnion k A₀) = pairUnion k A₀ := by
              ext x; simp
            simpa [S, hs1, hs2] using hcompl.symm
          have hch_eq : supportingWitness (Finset.mem_filter.mp hS_mem).2 = A₀ :=
            pairUnion_injective k hspec.1 hA₀_val hs_eq
          dsimp only [mapA]
          rw [hch_eq]
          ext x
          simp only [Finset.mem_insert, Finset.mem_map]
          constructor
          · rintro (rfl | ⟨a₀, ha₀, rfl⟩)
            · exact hlast_in
            · exact Finset.mem_preimage.mp ha₀
          · intro hx
            by_cases hx_last : x = Fin.last (k + 1)
            · exact Or.inl hx_last
            · right
              have hx_ne0 : x.val ≠ 0 :=
                fun h ↦ h0_not ((Fin.ext h.symm : (0 : Fin (k + 2)) = x) ▸ hx)
              have hx_lt : x.val - 1 < k := by
                have := x.isLt; have := Fin.val_ne_of_ne hx_last; simp [Fin.last] at this; omega
              have hsh : shiftK ⟨x.val - 1, hx_lt⟩ = x :=
                Fin.ext (by rw [hshiftK_val]; dsimp; omega)
              exact ⟨⟨x.val - 1, hx_lt⟩, Finset.mem_preimage.mpr (hsh.symm ▸ hx), hsh⟩
        · obtain ⟨hA₀, hS_eq⟩ := supportingWitness_spec (Finset.mem_filter.mp hS).2
          have hset : (Finset.univ : Finset (Fin (k + 2))) \
              cyclicPairUnion (k + 2) (mapA S hS) = S.map shiftK := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
              mem_cyclicPairUnion_iff (by omega : 0 < k + 2), Finset.mem_insert,
              Finset.mem_map, mapA]
            constructor
            · intro hx_not
              have hx_ne_last : x ≠ Fin.last (k + 1) := fun h ↦ hx_not (Or.inl (Or.inl h))
              have hx_ne0 : x.val ≠ 0 := fun h ↦ by
                apply hx_not; right; refine ⟨Fin.last (k + 1), Or.inl rfl, ?_⟩
                simp [Fin.last, Nat.mod_self, h]
              have hx_lt : x.val - 1 < k := by
                have := x.isLt; have := Fin.val_ne_of_ne hx_ne_last
                simp [Fin.last] at this; omega
              refine ⟨⟨x.val - 1, hx_lt⟩, ?_, by ext; rw [hshiftK_val]; dsimp; omega⟩
              rw [hS_eq, Finset.mem_sdiff]
              refine ⟨Finset.mem_univ _, fun hmem ↦ hx_not ?_⟩
              rw [mem_pairUnion_iff] at hmem
              rcases hmem with h1 | ⟨a₀, ha₀, heq⟩
              · exact Or.inl (Or.inr ⟨⟨x.val - 1, hx_lt⟩, h1,
                  by ext; rw [hshiftK_val]; dsimp; omega⟩)
              · right; refine ⟨shiftK a₀, Or.inr ⟨a₀, ha₀, rfl⟩, ?_⟩
                have hmod : ((shiftK a₀).val + 1) % (k + 2) = a₀.val + 2 :=
                  Nat.mod_eq_of_lt (by rw [hshiftK_val]; omega)
                rw [hmod]; dsimp at heq; omega
            · rintro ⟨y, hy, rfl⟩ hmem
              rw [hS_eq, Finset.mem_sdiff] at hy
              apply hy.2; rw [mem_pairUnion_iff]
              rcases hmem with (hx_eq | ⟨a₀, ha₀, heq⟩) | ⟨a, (rfl | ⟨a₀, ha₀, rfl⟩), heq⟩
              · have := congrArg Fin.val hx_eq; rw [hshiftK_val] at this
                simp [Fin.last] at this; omega
              · exact Or.inl ((shiftK.injective heq) ▸ ha₀)
              · simp [Fin.last, Nat.mod_self] at heq
              · obtain ⟨ha₀_lt, _⟩ := hA₀ a₀ ha₀
                have hmod : ((shiftK a₀).val + 1) % (k + 2) = a₀.val + 2 :=
                  Nat.mod_eq_of_lt (by rw [hshiftK_val]; omega)
                rw [hmod, hshiftK_val] at heq
                exact Or.inr ⟨a₀, ha₀, by omega⟩
          rw [hset, map_prod, Finset.prod_map]
          simp only [MvPolynomial.rename_X]
          rfl

private lemma cyclicPairUnion_eq_card_two_mul {n : ℕ} {A : Finset (Fin n)}
    (hA : IsValidCyclicPairStarts n A) :
    (cyclicPairUnion n A).card = 2 * A.card := by
  by_cases h0 : A = ∅
  · subst h0; simp [cyclicPairUnion]
  obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  obtain ⟨hn, _⟩ := hA a₀ ha₀
  let succEmb : Fin n ↪ Fin n :=
    ⟨fun a ↦ ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩, fun a b heq ↦ by
      ext
      have := congrArg Fin.val heq
      dsimp at this
      have ha_lt := a.isLt; have hb_lt := b.isLt
      by_cases ha1 : a.val + 1 < n <;> by_cases hb1 : b.val + 1 < n
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at this; omega
      · have hb_eq : b.val + 1 = n := by omega
        rw [Nat.mod_eq_of_lt ha1, hb_eq, Nat.mod_self] at this; omega
      · have ha_eq : a.val + 1 = n := by omega
        rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb1] at this; omega
      · omega⟩
  have hpu : cyclicPairUnion n A = A ∪ A.map succEmb := by
    ext x
    rw [mem_cyclicPairUnion_iff (by omega : 0 < n), Finset.mem_union, Finset.mem_map]
    refine or_congr_right ⟨fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, Fin.ext heq⟩,
      fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, congrArg Fin.val heq⟩⟩
  have hdisj : Disjoint A (A.map succEmb) := by
    rw [Finset.disjoint_left]
    intro x hxA hxmap
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxmap
    obtain ⟨_, hnot⟩ := hA a ha
    exact hnot hxA
  rw [hpu, Finset.card_union_of_disjoint hdisj, Finset.card_map, two_mul]

/-- **Counterexample to the cyclic set-sum remark for even `n`**: for every `k : ℕ`,
`C_{2k}` has constant term `2`, whereas the sum over cyclic supporting sets has constant term `1`,
so the two polynomials are unequal over every left-cancellative nontrivial commutative semiring. -/
theorem cycFibPoly_ne_sum_cyclicSupportingSets_even (F : Type*)
    [CommSemiring F] [IsLeftCancelAdd F] [Nontrivial F] (k : ℕ) :
    cycFibPoly F (2 * k) ≠
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (2 * k)))).filter (IsCyclicSupportingSet (2 * k)),
        ∏ i ∈ S, MvPolynomial.X i := by
  intro heq
  have hlhs : (cycFibPoly F (2 * k)).eval (0 : Fin (2 * k) → F) = 2 := by
    rw [cycFibPoly_eq_trace, Matrix.trace_fin_two, map_add]
    have hmat_ev : ((fibMatList F (2 * k)).prod).map (MvPolynomial.eval (0 : Fin (2 * k) → F)) =
        ((!![0, (1 : F); 1, 0] : Matrix (Fin 2) (Fin 2) F)) ^ (2 * k) := by
      have hmap : ((fibMatList F (2 * k)).prod).map (MvPolynomial.eval (0 : Fin (2 * k) → F)) =
          ((fibMatList F (2 * k)).map (Matrix.map ·
            (MvPolynomial.eval (0 : Fin (2 * k) → F)))).prod := by
        generalize fibMatList F (2 * k) = L
        induction L with
        | nil => exact Matrix.ext fun a b ↦ by fin_cases a <;> fin_cases b <;> simp
        | cons M Ms ih => simp only [List.map_cons, List.prod_cons, matMap_mul_sp, ← ih]
      rw [hmap, fibMatList_eq, List.map_ofFn]
      have hconst : (List.ofFn fun _ : Fin (2 * k) ↦
          (!![0, (1 : F); 1, 0] : Matrix (Fin 2) (Fin 2) F)).prod =
          (!![0, (1 : F); 1, 0] : Matrix (Fin 2) (Fin 2) F) ^ (2 * k) := by
        simp [List.ofFn_const, List.prod_replicate]
      rw [← hconst]; congr 1
      refine congrArg List.ofFn (funext fun i ↦ ?_)
      dsimp only [Function.comp_def]
      rw [QMat_map _ (map_zero _) (map_one _), MvPolynomial.eval_X]
      ext a b; fin_cases a <;> fin_cases b <;> simp
    have hsq : (!![0, (1 : F); 1, 0] : Matrix (Fin 2) (Fin 2) F) ^ 2 = 1 := by
      rw [sq]; exact Matrix.ext fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
    have hpow : (!![0, (1 : F); 1, 0] : Matrix (Fin 2) (Fin 2) F) ^ (2 * k) = 1 := by
      rw [pow_mul, hsq, one_pow]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 0) (hmat_ev.trans hpow)
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 1 1) (hmat_ev.trans hpow)
    simp only [Matrix.map_apply, Matrix.one_apply_eq] at h00 h11
    rw [h00, h11, one_add_one_eq_two]
  have hsupp0 : IsCyclicSupportingSet (2 * k) ∅ := by
    cases k with
    | zero =>
      refine ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim,
        (Finset.eq_empty_of_forall_notMem fun x _ ↦ x.elim0).symm⟩
    | succ m =>
      let A : Finset (Fin (2 * (m + 1))) :=
        (Finset.univ : Finset (Fin (m + 1))).image fun j ↦ ⟨2 * j.val, by omega⟩
      refine ⟨A, fun a ha ↦ ?_, ?_⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
        refine ⟨by omega, fun hmem ↦ ?_⟩
        obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem
        have := congrArg Fin.val hj'
        dsimp at this
        have hlt : 2 * j.val + 1 < 2 * (m + 1) := by omega
        rw [Nat.mod_eq_of_lt hlt] at this; omega
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty,
          cyclicPairUnion, Finset.mem_union, Finset.mem_biUnion, false_iff, not_not]
        by_cases hev : x.val % 2 = 0
        · left
          refine Finset.mem_image.mpr ⟨⟨x.val / 2, by omega⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp; omega
        · right
          refine ⟨⟨2 * (x.val / 2), by omega⟩, Finset.mem_image.mpr
            ⟨⟨x.val / 2, by omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩
          have hpos : 0 < 2 * (m + 1) := by omega
          have hmod : (2 * (x.val / 2) + 1) % (2 * (m + 1)) = 2 * (x.val / 2) + 1 :=
            Nat.mod_eq_of_lt (by omega)
          simp [hpos, hmod, Fin.ext_iff]; omega
  have hrhs : (∑ S ∈ (Finset.univ : Finset (Finset (Fin (2 * k)))).filter
      (IsCyclicSupportingSet (2 * k)),
        ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin (2 * k)) F)).eval
      (0 : Fin (2 * k) → F) = 1 := by
    rw [map_sum, Finset.sum_eq_single (∅ : Finset (Fin (2 * k)))]
    · simp
    · intro S _ hSne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
      rw [map_prod]
      exact Finset.prod_eq_zero hx (by simp)
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp0⟩) hnot
  have h21 : (2 : F) = 1 := by
    have := congrArg (MvPolynomial.eval (0 : Fin (2 * k) → F)) heq
    rwa [hlhs, hrhs] at this
  have h10 : (1 : F) = 0 := by
    have : (1 : F) + 1 = 1 + 0 := by simpa [one_add_one_eq_two] using h21
    exact add_left_cancel this
  exact one_ne_zero h10

/-- **Sharp repair of Remark (Closed form for `C_n`, odd `n`)**: when `n` is odd,
`cycFibPoly F n` equals the sum of `∏_{i ∈ S} X i` over all cyclic supporting sets `S`. -/
theorem cycFibPoly_eq_sum_cyclicSupportingSets_of_odd (F : Type*) [CommSemiring F]
    {n : ℕ} (hn : n % 2 = 1) :
    cycFibPoly F n =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (IsCyclicSupportingSet n),
        ∏ i ∈ S, MvPolynomial.X i := by
  have hn1 : 1 ≤ n := by omega
  rw [cycFibPoly_eq_sum_validCyclicPairStarts F hn1]
  refine Finset.sum_bij (fun A _ ↦ Finset.univ \ cyclicPairUnion n A)
    (fun A hA ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (⟨A, (Finset.mem_filter.mp hA).2, rfl⟩ : IsCyclicSupportingSet n _)⟩)
    (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_)
    (fun S hS ↦ ?_)
    (fun _ _ ↦ rfl)
  · have h1 := (Finset.mem_filter.mp hA₁).2
    have h2 := (Finset.mem_filter.mp hA₂).2
    have hcu : cyclicPairUnion n A₁ = cyclicPairUnion n A₂ := by
      have hcompl := congrArg (Finset.univ \ ·) heq
      have hs1 : Finset.univ \ (Finset.univ \ cyclicPairUnion n A₁) = cyclicPairUnion n A₁ := by
        ext x; simp
      have hs2 : Finset.univ \ (Finset.univ \ cyclicPairUnion n A₂) = cyclicPairUnion n A₂ := by
        ext x; simp
      simpa [hs1, hs2] using hcompl
    have hcard : (cyclicPairUnion n A₁).card < n := by
      have hle : (cyclicPairUnion n A₁).card ≤ n :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      rw [cyclicPairUnion_eq_card_two_mul h1] at hle ⊢
      omega
    have hex : ∃ r : Fin n, r ∉ cyclicPairUnion n A₁ := by
      by_contra hall; push Not at hall
      have huniv : cyclicPairUnion n A₁ = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard; omega
    obtain ⟨r, hr1⟩ := hex
    have hr2 : r ∉ cyclicPairUnion n A₂ := hcu ▸ hr1
    have hind : ∀ d : ℕ, d < n →
        ((⟨(r.val + d) % n, Nat.mod_lt _ (by omega)⟩ ∈ A₁) ↔
          (⟨(r.val + d) % n, Nat.mod_lt _ (by omega)⟩ ∈ A₂)) := by
      intro d; induction d with
      | zero =>
        intro _
        have hr_eq : (⟨(r.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = r := by
          ext; simp [Nat.mod_eq_of_lt r.isLt]
        rw [hr_eq]
        exact ⟨fun h ↦ absurd (Finset.mem_union_left _ h) hr1,
          fun h ↦ absurd (Finset.mem_union_left _ h) hr2⟩
      | succ d ihd =>
        intro hd
        have hprev := ihd (by omega)
        let x : Fin n := ⟨(r.val + d) % n, Nat.mod_lt _ (by omega)⟩
        let y : Fin n := ⟨(r.val + (d + 1)) % n, Nat.mod_lt _ (by omega)⟩
        have hxy : ((x.val + 1) % n) = y.val := by
          dsimp [x, y]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        have hmem_cu : ∀ B : Finset (Fin n),
            y ∈ cyclicPairUnion n B ↔ y ∈ B ∨ x ∈ B := fun B ↦ by
          rw [mem_cyclicPairUnion_iff (by omega : 0 < n)]
          constructor
          · rintro (h | ⟨a, ha, ha_val⟩)
            · exact Or.inl h
            · have ha_eq : a = x := by
                ext
                have hmod_eq : (a.val + 1) % n = (x.val + 1) % n := by rw [ha_val, hxy]
                have ha_lt := a.isLt; have hx_lt := x.isLt
                by_cases ha1 : a.val + 1 < n <;> by_cases hx1 : x.val + 1 < n
                · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hx1] at hmod_eq; omega
                · have hx_eq : x.val + 1 = n := by omega
                  rw [Nat.mod_eq_of_lt ha1, hx_eq, Nat.mod_self] at hmod_eq; omega
                · have ha_eq' : a.val + 1 = n := by omega
                  rw [ha_eq', Nat.mod_self, Nat.mod_eq_of_lt hx1] at hmod_eq; omega
                · omega
              exact Or.inr (ha_eq ▸ ha)
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr ⟨x, h, hxy⟩
        have hy_cu : y ∈ cyclicPairUnion n A₁ ↔ y ∈ cyclicPairUnion n A₂ := by rw [hcu]
        rw [hmem_cu A₁, hmem_cu A₂] at hy_cu
        by_cases hx1 : x ∈ A₁
        · have hx2 : x ∈ A₂ := hprev.mp hx1
          have hy1 : y ∉ A₁ := by
            obtain ⟨_, hn1'⟩ := h1 x hx1
            have hy_eq : y = ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hxy.symm
            rw [hy_eq]; exact hn1'
          have hy2 : y ∉ A₂ := by
            obtain ⟨_, hn2'⟩ := h2 x hx2
            have hy_eq : y = ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hxy.symm
            rw [hy_eq]; exact hn2'
          exact ⟨fun h ↦ absurd h hy1, fun h ↦ absurd h hy2⟩
        · have hx2 : x ∉ A₂ := by rwa [← hprev]
          simpa [hx1, hx2] using hy_cu
    ext z
    let d := (z.val + n - r.val) % n
    have hd_lt : d < n := Nat.mod_lt _ (by omega)
    have hzd : (⟨(r.val + d) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = z := by
      ext; dsimp [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hz_lt := z.isLt; have hr_lt := r.isLt
      have hsub : r.val + (z.val + n - r.val) = z.val + n := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hz_lt]
    simpa [hzd] using hind d hd_lt
  · obtain ⟨A, hA, rfl⟩ := (Finset.mem_filter.mp hS).2
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, rfl⟩

end ClosedFormSupportingSets

/-! ### 2. Remark: Planarity of Width-2 Primitive Q-Matrix ABPs -/

section Planarity

/-- A layer matrix `M` over `Fin 2` has *no crossing edges* (`IsPlanarLayer M`) if `M 0 1 = 0`
or `M 1 0 = 0`. -/
@[expose]
def IsPlanarLayer {R : Type*} [Zero R] (M : Matrix (Fin 2) (Fin 2) R) : Prop :=
  M 0 1 = 0 ∨ M 1 0 = 0

/-- The permutation matrix `S = !![0, 1; 1, 0]` (`S * S = 1`). -/
@[expose]
def swapAffineForm (F σ : Type*) [Zero F] [One F] :
    Matrix (Fin 2) (Fin 2) (AffineForm F σ) :=
  !![0, affineConst 1; affineConst 1, 0]

private lemma swapMat_sq {R : Type*} [Semiring R] :
    (!![0, (1 : R); 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 1; 1, 0] = 1 :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- **Remark (Planarity)**: `Q(x) * Q(y) = (Q(x) * S) * (S * Q(y))`, where `Q(x) * S` is upper
triangular and `S * Q(y)` is lower triangular (so both are planar). -/
theorem qMat_mul_qMat_planar {R : Type*} [CommSemiring R] (x y : R) :
    QMat x * QMat y = !![1, x; 0, 1] * !![1, 0; y, 1] ∧
      IsPlanarLayer (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) R) ∧
      IsPlanarLayer (!![1, 0; y, 1] : Matrix (Fin 2) (Fin 2) R) := by
  refine ⟨Matrix.ext fun i j ↦ ?_, Or.inr rfl, Or.inl rfl⟩
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, add_comm]

/-- Any sequence of `Q(ℓ_i)` layers can be rewritten into a width-2 ABP with the same value
(`evalPoly`) in which every layer matrix is planar (`IsPlanarLayer (B.layers l)`). -/
noncomputable def planarizeQMatList {F σ : Type*} [Zero F] [One F] :
    List (AffineForm F σ) → List (Matrix (Fin 2) (Fin 2) (AffineForm F σ))
  | [] => []
  | [ℓ] => [!![affineConst 1, ℓ; 0, affineConst 1]]
  | ℓ₁ :: ℓ₂ :: rest =>
    !![affineConst 1, ℓ₁; 0, affineConst 1] :: !![affineConst 1, 0; ℓ₂, affineConst 1] ::
      planarizeQMatList rest

theorem planarizeQMatList_length {F σ : Type*} [Zero F] [One F] (L : List (AffineForm F σ)) :
    (planarizeQMatList L).length = L.length := by
  match L with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest =>
    simp only [planarizeQMatList, List.length_cons, planarizeQMatList_length rest]

theorem planarizeQMatList_isPlanar {F σ : Type*} [Zero F] [One F]
    (L : List (AffineForm F σ)) :
    ∀ M ∈ planarizeQMatList L, IsPlanarLayer M := by
  match L with
  | [] => intro _ h; cases h
  | [ℓ] =>
    intro M hM; rw [List.mem_singleton.mp hM]; exact Or.inr rfl
  | ℓ₁ :: ℓ₂ :: rest =>
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM'
    · exact Or.inr rfl
    · rcases List.mem_cons.mp hM' with rfl | hM''
      · exact Or.inl rfl
      · exact planarizeQMatList_isPlanar rest M hM''

theorem planarizeQMatList_prod {F σ : Type*} [CommSemiring F] (L : List (AffineForm F σ)) :
    ((planarizeQMatList L).map LayeredABP.layerMatrix).prod =
      (L.map fun ℓ ↦ QMat ℓ.toMvPolynomial).prod *
        if L.length % 2 = 0 then 1 else !![0, 1; 1, 0] := by
  match L with
  | [] => simp [planarizeQMatList]
  | [ℓ] =>
    simp only [planarizeQMatList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Matrix.mul_one, List.length_singleton, Nat.one_mod]
    ext i j; fin_cases i <;> fin_cases j <;> simp [LayeredABP.layerMatrix_apply, Matrix.mul_apply]
  | ℓ₁ :: ℓ₂ :: rest =>
    have ih := planarizeQMatList_prod rest
    have hlen : (ℓ₁ :: ℓ₂ :: rest).length % 2 = rest.length % 2 := by
      rw [List.length_cons, List.length_cons, Nat.add_assoc, Nat.add_mod_right]
    simp only [planarizeQMatList, List.map_cons, List.prod_cons, ih, hlen]
    have hpair : LayeredABP.layerMatrix !![affineConst 1, ℓ₁; 0, affineConst 1] *
        LayeredABP.layerMatrix !![affineConst 1, 0; ℓ₂, affineConst 1] =
        QMat ℓ₁.toMvPolynomial * QMat ℓ₂.toMvPolynomial := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [LayeredABP.layerMatrix_apply, Matrix.mul_apply, add_comm]
    rw [← Matrix.mul_assoc, hpair]
    simp only [Matrix.mul_assoc]

/-- Rewriting `(src) Q(ℓ_1) ⋯ Q(ℓ_k) (snk)` into a planar width-2 `LayeredABP` with identical
`evalPoly` and every layer matrix satisfying `IsPlanarLayer`. -/
theorem exists_planar_width_two_ABP {F σ : Type*} [CommSemiring F]
    (src snk : Fin 2 → AffineForm F σ) (L : List (AffineForm F σ)) :
    ∃ B : LayeredABP F σ 2,
      B.length = L.length ∧
      (∀ l, IsPlanarLayer (B.layers l)) ∧
      B.evalPoly = (fun i ↦ (src i).toMvPolynomial) ⬝ᵥ
        ((L.map fun ℓ ↦ QMat ℓ.toMvPolynomial).prod.mulVec (fun j ↦ (snk j).toMvPolynomial)) := by
  let Ms := planarizeQMatList L
  let snk' : Fin 2 → AffineForm F σ :=
    if L.length % 2 = 0 then snk else ![snk 1, snk 0]
  let B : LayeredABP F σ 2 :=
    { length := Ms.length, src := src, layers := fun l ↦ Ms.get l, snk := snk' }
  refine ⟨B, planarizeQMatList_length L, fun l ↦ planarizeQMatList_isPlanar L _ (List.get_mem _ _),
    ?_⟩
  rw [B.evalPoly_eq]
  have hget : LayeredABP.matProd (fun l : Fin Ms.length ↦ LayeredABP.layerMatrix (Ms.get l)) =
      (Ms.map LayeredABP.layerMatrix).prod := by
    clear snk' B
    induction Ms with
    | nil => exact LayeredABP.matProd_zero _
    | cons A As ih =>
      rw [LayeredABP.matProd_succ, List.map_cons, List.prod_cons]
      exact congrArg (_ * ·) ih
  dsimp only [B]
  rw [hget, planarizeQMatList_prod]
  split_ifs with hmod
  · simp [snk', hmod]
  · simp only [snk', hmod, ↓reduceIte]
    rw [← Matrix.mulVec_mulVec]
    congr 1; congr 1
    ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Planarity

end Papers.lipics_ccc_2017_20
