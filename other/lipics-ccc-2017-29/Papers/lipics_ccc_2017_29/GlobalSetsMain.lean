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
public import Mathlib.Data.Finset.Powerset
public import Papers.lipics_ccc_2017_29.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2017_29.GlobalSets
import Papers.lipics_ccc_2017_29.LocalConsistency
import Papers.lipics_ccc_2017_29.RestrictedStructure
import Papers.lipics_ccc_2017_29.SubsetConcentration

/-!
# Section 4: Restricted and Global Structure for Functions Over Sets (`lipics-ccc-2017-29`)

Formalizes Section 4 (Lemma 37 and Theorem 5) of Dinur and Livni Navon,
*Exponentially Small Soundness for the Direct Product Z-Test* (LIPIcs CCC 2017, DOI
`10.4230/LIPIcs.CCC.2017.29`), under standard Lean axioms.

## Main definitions

- `disjointSetPairs`, `goodSetPairs`, `dpSetPairs`: finite collections of disjoint set pairs
  `(W, X)` (`|W| = t`, `|X| = k - t`), good pairs (Definition 35), and DP pairs (Definition 36).

## Main results

- `lemma37`: Restricted Global Structure for Sets (Lemma 37).
- `theorem5`: Global Structure for Sets (Theorem 5).
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

/-! ### 1. Disjoint Set Pairs, Good Pairs, and DP Pairs -/

/-- All ordered disjoint pairs `(W, X)` of subsets of `Fin N` with `|W| = t` and `|X| = k - t`. -/
@[expose] def disjointSetPairs (N k t : ℕ) : Finset (Finset (Fin N) × Finset (Fin N)) :=
  (((Finset.univ : Finset (Fin N)).powersetCard t) ×ˢ
    ((Finset.univ : Finset (Fin N)).powersetCard (k - t))).filter fun p ↦ Disjoint p.2 p.1

/-- Good pairs `(W, X)` in `disjointSetPairs N k t` (Definition 35). -/
def goodSetPairs {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k) (ε η : ℝ) :
    Finset {p // p ∈ disjointSetPairs N k t} :=
  cfilter (disjointSetPairs N k t).attach fun p ↦
    have hm := Finset.mem_filter.mp p.2
    have hW : p.1.1.card = t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
    have hX : p.1.2.card = k - t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).2).2
    IsGoodPair ht f ε η p.1.1 p.1.2 hW hX hm.2

/-- DP pairs `(W, X)` in `disjointSetPairs N k t` with threshold `3 * α * k` (Definition 36). -/
def dpSetPairs {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k) (ε η α : ℝ) :
    Finset {p // p ∈ disjointSetPairs N k t} :=
  cfilter (disjointSetPairs N k t).attach fun p ↦
    have hm := Finset.mem_filter.mp p.2
    have hW : p.1.1.card = t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
    have hX : p.1.2.card = k - t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).2).2
    IsDPPair ht f ε η α p.1.1 p.1.2 hW hX hm.2

theorem mem_goodSetPairs {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k) (ε η : ℝ)
    (p : {p // p ∈ disjointSetPairs N k t}) :
    p ∈ goodSetPairs ht f ε η ↔
      have hm := Finset.mem_filter.mp p.2
      have hW : p.1.1.card = t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
      have hX : p.1.2.card = k - t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).2).2
      IsGoodPair ht f ε η p.1.1 p.1.2 hW hX hm.2 := by
  unfold goodSetPairs; simp [mem_cfilter]

theorem mem_dpSetPairs {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k) (ε η α : ℝ)
    (p : {p // p ∈ disjointSetPairs N k t}) :
    p ∈ dpSetPairs ht f ε η α ↔
      have hm := Finset.mem_filter.mp p.2
      have hW : p.1.1.card = t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
      have hX : p.1.2.card = k - t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).2).2
      IsDPPair ht f ε η α p.1.1 p.1.2 hW hX hm.2 := by
  unfold dpSetPairs; simp [mem_cfilter]

theorem dpSetPairs_subset_goodSetPairs {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (ε η α : ℝ) : dpSetPairs ht f ε η α ⊆ goodSetPairs ht f ε η := fun p hp ↦
  (mem_goodSetPairs ht f ε η p).mpr ((isDPPair_iff _ _ _ _ _ _ _ _ _ _).mp
    ((mem_dpSetPairs ht f ε η α p).mp hp)).1

private lemma disjointSetPairs_card (N k t : ℕ) :
    (disjointSetPairs N k t).card = N.choose t * (N - t).choose (k - t) := by
  classical
  set wSets := (Finset.univ : Finset (Fin N)).powersetCard t
  have hmaps : ∀ p ∈ disjointSetPairs N k t, p.1 ∈ wSets := fun p hp ↦
    (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ W ∈ wSets,
      ((disjointSetPairs N k t).filter fun p ↦ p.1 = W).card = (N - t).choose (k - t) := by
    intro W hW
    have hbij : ((disjointSetPairs N k t).filter fun p ↦ p.1 = W).card =
        (Wᶜ.powersetCard (k - t)).card :=
      Finset.card_bij (fun p _ ↦ p.2)
        (fun p hp ↦ by
          obtain ⟨hpm, hp1⟩ := Finset.mem_filter.mp hp
          obtain ⟨hprod, hdisj⟩ := Finset.mem_filter.mp hpm
          exact Finset.mem_powersetCard.mpr
            ⟨Finset.subset_compl_iff_disjoint_right.mpr (hp1 ▸ hdisj),
              (Finset.mem_powersetCard.mp (Finset.mem_product.mp hprod).2).2⟩)
        (fun _ hp₁ _ hp₂ heq ↦
          Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq)
        (fun X hX ↦ by
          obtain ⟨hXsub, hXc⟩ := Finset.mem_powersetCard.mp hX
          exact ⟨(W, X), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hW, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hXc⟩⟩,
            Finset.subset_compl_iff_disjoint_right.mp hXsub⟩, rfl⟩, rfl⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hW).2]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma avg_disjointSetPairs_eq {N k t : ℕ}
    (F : ∀ W X : Finset (Fin N), W.card = t → X.card = k - t → Disjoint X W → ℝ) :
    (∑ p ∈ (disjointSetPairs N k t).attach,
      have hm := Finset.mem_filter.mp p.2
      have hW : p.1.1.card = t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
      have hX : p.1.2.card = k - t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).2).2
      F p.1.1 p.1.2 hW hX hm.2) / ((disjointSetPairs N k t).card : ℝ) =
    (∑ W ∈ ((Finset.univ : Finset (Fin N)).powersetCard t).attach,
      have hW : W.1.card = t := (Finset.mem_powersetCard.mp W.2).2
      (∑ X ∈ (W.1ᶜ.powersetCard (k - t)).attach,
        let hXmem := Finset.mem_powersetCard.mp X.2
        have hXW : Disjoint X.1 W.1 := Finset.disjoint_left.mpr fun _ ha ↦
          Finset.mem_compl.mp (hXmem.1 ha)
        F W.1 X.1 hW hXmem.2 hXW) / ((W.1ᶜ.powersetCard (k - t)).card : ℝ)) /
      (((Finset.univ : Finset (Fin N)).powersetCard t).card : ℝ) := by
  classical
  set wSets := (Finset.univ : Finset (Fin N)).powersetCard t
  have hsum : (∑ p ∈ (disjointSetPairs N k t).attach,
      have hm := Finset.mem_filter.mp p.2
      have hW : p.1.1.card = t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
      have hX : p.1.2.card = k - t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).2).2
      F p.1.1 p.1.2 hW hX hm.2) =
    ∑ W ∈ wSets.attach, have hW : W.1.card = t := (Finset.mem_powersetCard.mp W.2).2
      ∑ X ∈ (W.1ᶜ.powersetCard (k - t)).attach,
        let hXmem := Finset.mem_powersetCard.mp X.2
        have hXW : Disjoint X.1 W.1 := Finset.disjoint_left.mpr fun _ ha ↦
          Finset.mem_compl.mp (hXmem.1 ha)
        F W.1 X.1 hW hXmem.2 hXW := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : {p // p ∈ disjointSetPairs N k t} ↦ p.1.1)
      (t := wSets) (fun p _ ↦ (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1),
      ← Finset.sum_attach wSets]
    refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_bij
      (fun p hp ↦ ⟨p.1.2, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_compl_iff_disjoint_right.mpr
          ((Finset.mem_filter.mp hp).2 ▸ (Finset.mem_filter.mp p.2).2),
          (Finset.mem_powersetCard.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp p.2).1).2).2⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ hp₁ _ hp₂ heq ↦ Subtype.ext (Prod.ext
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
        (congrArg Subtype.val heq)))
      (fun X _ ↦ by
        have hXm := Finset.mem_powersetCard.mp X.2
        have hXW : Disjoint X.1 W.1 := Finset.disjoint_left.mpr fun _ ha ↦
          Finset.mem_compl.mp (hXm.1 ha)
        refine ⟨⟨(W.1, X.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨W.2,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hXm.2⟩⟩, hXW⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, Subtype.ext rfl⟩)
      (fun p hp ↦ by
        have hp1 : p.1.1 = W.1 := (Finset.mem_filter.mp hp).2
        cases p with | mk q hq => cases q with | mk W' X' => dsimp only at hp1 ⊢; subst hp1; rfl)
  rw [hsum, disjointSetPairs_card, Nat.cast_mul]
  have hw : wSets.card = N.choose t := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hx : ∀ W ∈ wSets.attach, (W.1ᶜ.powersetCard (k - t)).card = (N - t).choose (k - t) :=
    fun W _ ↦ by rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
      (Finset.mem_powersetCard.mp W.2).2]
  rw [hw]
  conv_rhs =>
    rw [Finset.sum_congr rfl fun W hW ↦ by rw [hx W hW], ← Finset.sum_div, div_div, mul_comm]

private lemma goodSetPairs_density_ge {N M k t : ℕ} (ht : t ≤ k) (hkN : k ≤ N)
    (f : SetFun N M k) {η : ℝ} (hη : η ≤ 1) :
    let ε := alphaZSet t ht f
    ε / 2 ≤ ((goodSetPairs ht f ε η).card : ℝ) / ((disjointSetPairs N k t).card : ℝ) := by
  classical
  intro ε
  have hε_nn : 0 ≤ ε := by
    rw [show ε = alphaZSet t ht f from rfl, alphaZSet_eq]
    refine div_nonneg (Finset.sum_nonneg fun W _ ↦ div_nonneg (Finset.sum_nonneg fun X _ ↦ ?_)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    rw [zSetPassGivenWX_eq]
    refine div_nonneg (Finset.sum_nonneg fun Y _ ↦ ?_) (Nat.cast_nonneg _)
    rw [cite_eq_ite]; split_ifs <;> positivity
  have htot_pos : (0 : ℝ) < ((disjointSetPairs N k t).card : ℝ) := by
    rw [disjointSetPairs_card]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (ht.trans hkN))
      (Nat.choose_pos (Nat.sub_le_sub_right hkN t))
  let G := goodSetPairs ht f ε η
  have hitem3 : ε ≤ (∑ p ∈ (disjointSetPairs N k t).attach,
      have hm := Finset.mem_filter.mp p.2
      have hW : p.1.1.card = t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
      have hX : p.1.2.card = k - t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).2).2
      setAgreementFrac ht f p.1.1 p.1.2 hW hX hm.2) / ((disjointSetPairs N k t).card : ℝ) := by
    rw [avg_disjointSetPairs_eq, ← setTestItem3PassProb_eq]
    exact alphaZSet_le_setTestItem3PassProb t ht f
  have hsum_le : (∑ p ∈ (disjointSetPairs N k t).attach,
      have hm := Finset.mem_filter.mp p.2
      have hW : p.1.1.card = t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
      have hX : p.1.2.card = k - t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).2).2
      setAgreementFrac ht f p.1.1 p.1.2 hW hX hm.2) ≤
      (G.card : ℝ) + ((disjointSetPairs N k t).card : ℝ) * (ε / 2) := by
    calc _ ≤ ∑ p ∈ (disjointSetPairs N k t).attach, ((if p ∈ G then (1 : ℝ) else 0) + ε / 2) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          split_ifs with hp
          · exact (setAgreementFrac_le_one ht f _ _ _ _ _).trans (by linarith)
          · have hng : ¬ IsGoodPair ht f ε η p.1.1 p.1.2 _ _ _ :=
              mt (mem_goodSetPairs ht f ε η p).mpr hp
            rw [isGoodPair_iff_setAgreementFrac, not_lt] at hng
            nlinarith
      _ = (G.card : ℝ) + ((disjointSetPairs N k t).card : ℝ) * (ε / 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
            ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (fun p _ ↦ Finset.mem_attach _ p)]
          simp
  have hdiv := (div_le_div_of_nonneg_right hsum_le htot_pos.le).trans_eq (by
    rw [add_div, mul_div_cancel_left₀ _ htot_pos.ne'])
  linarith

/-! ### 2. From an Excellent Tuple Lift to a DP Set Pair -/

private lemma excellent_lift_is_dp_pair {N M k : ℕ} (hk : 50 ≤ k) (hM : 0 < M) (hN : 0 < N)
    (f : SetFun N M k) {ε ε' η lam : ℝ} (hlam : 0 < lam) (hlam_lt : lam < 1 / 3)
    (hαk : (10 ^ 8 : ℝ) ≤ (lam / 24000) * (k : ℝ))
    (hα_exp : Real.exp (-(lam / 24000) * (k : ℝ) / 10 ^ 6) ≤ lam / 24000)
    (hε'_lb : Real.exp (-(lam / 24000) * (k : ℝ) / 10 ^ 7) < ε')
    (hperm_half : Real.exp (-(lam * (k : ℝ)) / 900) ≤ 1 / 2)
    (hdp_eps2 : Real.exp (-(lam / 24000) * (k : ℝ) / (2 * 10 ^ 7)) ≤ ε ^ 2)
    {W X : Finset (Fin N)} (hW : W.card = k / 10) (hX : X.card = k - k / 10) (hXW : Disjoint X W)
    (hgood : IsGoodPair (Nat.div_le_self k 10) f ε η W X hW hX hXW)
    {A : Finset (Fin k)} (hA : A.card = k / 10)
    {x : Fin k → Fin N} (hx : x ∈ liftTuples A W X)
    (hexc : IsExcellentRestriction (setFunLift f) ε' (lam / 24000)
      (mkRestriction (setFunLift f) A hA x)) :
    IsDPPair (Nat.div_le_self k 10) f ε η lam W X hW hX hXW := by
  classical
  have ht : k / 10 ≤ k := Nat.div_le_self k 10
  have ht_pos : 0 < k / 10 := by omega
  have hM_ne : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨hx_inj, hW_eq, hX_eq⟩ := mem_liftTuples.mp hx
  let τ := mkRestriction (setFunLift f) A hA x
  let lam_dp : ℝ := lam / 15
  have hα_eq : lam_dp / 1600 = lam / 24000 := by dsimp [lam_dp]; ring
  have hdp_τ := @excellent_is_dp_exp k N (M + 1) (k / 10) (by omega) le_rfl hN
    (inferInstance : NeZero (M + 1)) (setFunLift f) ε' lam_dp (by positivity)
    (by rw [hα_eq]; exact hαk) (by rw [hα_eq]; exact hα_exp) (by rw [hα_eq]; exact hε'_lb)
    τ (by rw [hα_eq]; exact hexc)
  let gτ := candidateProductFun (setFunLift f) τ
  let g : Fin N → Fin M := fun a ↦
    argmaxWeight (fun β : Fin M ↦
      ((Finset.univ.filter fun i : (Aᶜ : Finset (Fin k)) ↦ gτ i a = β.castAdd 1).card : ℝ))
  rw [isDPPair_iff_goodYSets]
  refine ⟨hgood, g, ?_⟩
  let goodY := goodYSets ht f W X hW hX hXW
  let badY := cfilter goodY fun Y ↦
    let hYmem := Finset.mem_powersetCard.mp Y.2
    have hY : Y.1.card = k - k / 10 := hYmem.2
    have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦
      Finset.mem_compl.mp (hYmem.1 ha)
    have hYWc : (Y.1 ∪ W).card = k := by rw [Finset.card_union_of_disjoint hYW, hY, hW]; omega
    3 * lam * (k : ℝ) <
      ((Y.1.attach.filter fun a ↦
        setFunAt f hYWc (Finset.mem_union_left W a.2) ≠ g a.1).card : ℝ)
  change (badY.card : ℝ) / (goodY.card : ℝ) ≤ 2 * ε ^ 2
  by_cases hgoodY0 : goodY.card = 0
  · rw [hgoodY0, Nat.cast_zero, div_zero]; positivity
  have hAc_card : Fintype.card (Aᶜ : Finset (Fin k)) = k - k / 10 := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hA]
  have hbad_half : ∀ (a : Fin N) (β : Fin M), β ≠ g a →
      Fintype.card (Aᶜ : Finset (Fin k)) ≤
        2 * (Finset.univ.filter fun i : (Aᶜ : Finset (Fin k)) ↦ gτ i a ≠ β.castAdd 1).card := by
    intro a β hne
    let wt : Fin M → ℝ := fun γ ↦
      ((Finset.univ.filter fun i : (Aᶜ : Finset (Fin k)) ↦ gτ i a = γ.castAdd 1).card : ℝ)
    have hsum_le : ∑ γ : Fin M, wt γ ≤ (Fintype.card (Aᶜ : Finset (Fin k)) : ℝ) := by
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M))
          (fun γ : Fin M ↦ Finset.univ.filter fun i : (Aᶜ : Finset (Fin k)) ↦
            gτ i a = γ.castAdd 1) :=
        fun _ _ _ _ hne' ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
          hne' (Fin.castAdd_injective M 1 ((Finset.mem_filter.mp h1).2.symm.trans
            (Finset.mem_filter.mp h2).2))
      have hnat : ∑ γ : Fin M,
          (Finset.univ.filter fun i : (Aᶜ : Finset (Fin k)) ↦ gτ i a = γ.castAdd 1).card ≤
          Fintype.card (Aᶜ : Finset (Fin k)) := by
        rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_univ _
      dsimp only [wt]; exact_mod_cast hnat
    have hle := weight_le_half_sum_of_ne_argmax (wt := wt) (fun _ ↦ by positivity) hne
    have hpart : (Finset.univ.filter fun i : (Aᶜ : Finset (Fin k)) ↦ gτ i a = β.castAdd 1).card +
        (Finset.univ.filter fun i : (Aᶜ : Finset (Fin k)) ↦ gτ i a ≠ β.castAdd 1).card =
        Fintype.card (Aᶜ : Finset (Fin k)) := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have hpart_r : wt β + ((Finset.univ.filter fun i : (Aᶜ : Finset (Fin k)) ↦
        gτ i a ≠ β.castAdd 1).card : ℝ) = (Fintype.card (Aᶜ : Finset (Fin k)) : ℝ) := by
      dsimp only [wt]; exact_mod_cast hpart
    have h2 : (Fintype.card (Aᶜ : Finset (Fin k)) : ℝ) ≤
        2 * ((Finset.univ.filter fun i : (Aᶜ : Finset (Fin k)) ↦
          gτ i a ≠ β.castAdd 1).card : ℝ) := by linarith
    exact_mod_cast h2
  let m : ℕ := Nat.floor (3 * lam_dp * (k : ℝ)) + 1
  have hm_gt : 3 * lam_dp * (k : ℝ) < (m : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one (3 * lam_dp * (k : ℝ))
  have h10m : 10 * m ≤ Fintype.card (Aᶜ : Finset (Fin k)) := by
    have hfl : (Nat.floor (3 * lam_dp * (k : ℝ)) : ℝ) ≤ 3 * lam_dp * (k : ℝ) :=
      Nat.floor_le (by positivity)
    have hsub_r : ((k - k / 10 : ℕ) : ℝ) = (k : ℝ) - ((k / 10 : ℕ) : ℝ) := Nat.cast_sub ht
    have hdiv_r : ((k / 10 : ℕ) : ℝ) ≤ (k : ℝ) / 10 :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr (by exact_mod_cast Nat.div_mul_le_self k 10)
    have hm_cast : (m : ℝ) = (Nat.floor (3 * lam_dp * (k : ℝ)) : ℝ) + 1 := by simp [m]
    rw [hAc_card]; dsimp only [lam_dp] at hfl
    exact_mod_cast (by nlinarith : (10 * m : ℝ) ≤ ((k - k / 10 : ℕ) : ℝ))
  let wOfPerm : ∀ (Y : Finset (Fin N)), (Y ≃ (Aᶜ : Finset (Fin k))) →
      ((Aᶜ : Finset (Fin k)) → Fin N) := fun _ π i ↦ (π.symm i).1
  have hwOfPerm_img : ∀ (Y : Finset (Fin N)) (π : Y ≃ (Aᶜ : Finset (Fin k))),
      Finset.univ.image (wOfPerm Y π) = Y := fun Y π ↦ by
    ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, wOfPerm]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (π.symm i).2, fun ha ↦ ⟨π ⟨a, ha⟩, by simp⟩⟩
  have hwOfPerm_inj : ∀ (Y : Finset (Fin N)), Function.Injective (wOfPerm Y) := fun _ _ _ h ↦
    Equiv.symm_bijective.1 (Equiv.ext fun i ↦ Subtype.ext (congrFun h i))
  let badW := cfilter (consistentStrings (setFunLift f) τ) fun w ↦
    notApproxEq (lam_dp * (k : ℝ)) (restrictedFun (setFunLift f) τ w) (fun i ↦ gτ i (w i))
  have hfiber_lb : ∀ Y ∈ badY,
      ((1 - Real.exp (-(m : ℝ) / 180)) * ((k - k / 10).factorial : ℝ)) ≤
        ((badW.filter fun w ↦ Finset.univ.image w = Y.1).card : ℝ) := by
    intro Y hYbad
    obtain ⟨hYgood, hYgt⟩ := mem_cfilter.mp hYbad
    have hYmem := Finset.mem_powersetCard.mp Y.2
    have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦
      Finset.mem_compl.mp (hYmem.1 ha)
    have hYWc : (Y.1 ∪ W).card = k := by
      rw [Finset.card_union_of_disjoint hYW, hYmem.2, hW]; omega
    let Bfull : Finset Y.1 := Y.1.attach.filter fun a ↦
      setFunAt f hYWc (Finset.mem_union_left W a.2) ≠ g a.1
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq (Nat.floor_lt (by positivity) |>.mpr
      (by dsimp only [lam_dp]; linarith : 3 * lam_dp * (k : ℝ) < (Bfull.card : ℝ)))
    let Bad : Y.1 → Finset (Aᶜ : Finset (Fin k)) := fun a ↦
      Finset.univ.filter fun i ↦
        gτ i a.1 ≠ (setFunAt f hYWc (Finset.mem_union_left W a.2)).castAdd 1
    have hcard_eq : Fintype.card Y.1 = Fintype.card (Aᶜ : Finset (Fin k)) := by
      rw [Fintype.card_coe, hYmem.2, hAc_card]
    have hch := perm_bad_locations_chernoff hcard_eq B (by rw [hBcard]; exact h10m) Bad
      (fun a ha ↦ hbad_half a.1 _ (Finset.mem_filter.mp (hBsub ha)).2)
    rw [hBcard, uniformProb_eq] at hch
    have hcard_perm : Fintype.card (Y.1 ≃ (Aᶜ : Finset (Fin k))) = (k - k / 10).factorial := by
      rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq hcard_eq) (Equiv.refl _)),
        Fintype.card_perm, hAc_card]
    let goodP := Finset.univ.filter fun π : Y.1 ≃ (Aᶜ : Finset (Fin k)) ↦
      (m : ℝ) / 3 < ((B.filter fun a ↦ π a ∈ Bad a).card : ℝ)
    have hgoodP_lb : (1 - Real.exp (-(m : ℝ) / 180)) * ((k - k / 10).factorial : ℝ) ≤
        (goodP.card : ℝ) := by
      rw [hcard_perm] at hch
      have hfac_pos : (0 : ℝ) < ((k - k / 10).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (k - k / 10)
      have hle' := (div_le_iff₀ hfac_pos).mp hch
      have hpart : goodP.card + (Finset.univ.filter fun π : Y.1 ≃ (Aᶜ : Finset (Fin k)) ↦
          ((B.filter fun a ↦ π a ∈ Bad a).card : ℝ) ≤ (m : ℝ) / 3).card =
          (k - k / 10).factorial := by
        have h1 : goodP = Finset.univ.filter fun π : Y.1 ≃ (Aᶜ : Finset (Fin k)) ↦
            ¬ (((B.filter fun a ↦ π a ∈ Bad a).card : ℝ) ≤ (m : ℝ) / 3) := by
          ext π; simp [goodP]
        rw [h1, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, hcard_perm]
      have hpart_r : (goodP.card : ℝ) + ((Finset.univ.filter fun π : Y.1 ≃ (Aᶜ : Finset (Fin k)) ↦
          ((B.filter fun a ↦ π a ∈ Bad a).card : ℝ) ≤ (m : ℝ) / 3).card : ℝ) =
          ((k - k / 10).factorial : ℝ) := by exact_mod_cast hpart
      linarith
    have hsub_fib : goodP.image (wOfPerm Y.1) ⊆ badW.filter fun w ↦ Finset.univ.image w = Y.1 := by
      intro w hw_img
      obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hw_img
      have hπ_gt : (m : ℝ) / 3 < ((B.filter fun a ↦ π a ∈ Bad a).card : ℝ) :=
        (Finset.mem_filter.mp hπ).2
      have hw_img_eq := hwOfPerm_img Y.1 π
      have hr_inj : Function.Injective (restrictTuple A x) := fun _ _ h ↦ Subtype.ext (hx_inj h)
      have h2 : Function.Injective (glueTuple A (restrictTuple A x) (wOfPerm Y.1 π)) :=
        (glueTuple_inj_iff hr_inj _).mpr ⟨fun _ _ h ↦ π.symm.injective (Subtype.ext h),
          fun i j heq ↦ Finset.disjoint_left.mp hYW
            (hw_img_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
            (heq ▸ hW_eq ▸ Finset.mem_image_of_mem (restrictTuple A x) (Finset.mem_univ j))⟩
      have hw_cs : wOfPerm Y.1 π ∈ consistentStrings (setFunLift f) τ := by
        rw [mem_consistentStrings_setFunLift_iff ht ht_pos f hA hx_inj hW hX hXW hW_eq hX_eq]
        exact ⟨h2, by simpa only [hw_img_eq] using (mem_goodYSets ht f W X hW hX hXW Y).mp hYgood⟩
      have himg2 : Finset.univ.image (glueTuple A (restrictTuple A x) (wOfPerm Y.1 π)) =
          Y.1 ∪ W := by rw [image_glueTuple, hw_img_eq, hW_eq]
      have hdist_ge : (B.filter fun a ↦ π a ∈ Bad a).card ≤
          hammingDist (restrictedFun (setFunLift f) τ (wOfPerm Y.1 π))
            (fun i ↦ gτ i (wOfPerm Y.1 π i)) := by
        unfold hammingDist
        refine Finset.card_le_card_of_injOn (fun a ↦ π a) (fun a ha ↦ ?_)
          (fun _ _ _ _ h ↦ π.injective h)
        have hne_g := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change setFunLift f (glueTuple A (restrictTuple A x) (wOfPerm Y.1 π)) (π a).1 ≠
          gτ (π a) (wOfPerm Y.1 π (π a))
        rw [setFunLift_of_inj f h2 himg2 hYWc]
        have hgw : glueTuple A (restrictTuple A x) (wOfPerm Y.1 π) (π a).1 = a.1 :=
          (dite_eq_right (Finset.mem_compl.mp (π a).2)).trans (by simp [wOfPerm])
        have hcongr : ∀ {b₁ b₂ : Fin N} (_hb : b₁ = b₂) (hb₁ : b₁ ∈ Y.1 ∪ W)
            (hb₂ : b₂ ∈ Y.1 ∪ W), setFunAt f hYWc hb₁ = setFunAt f hYWc hb₂ := by
          rintro b _ rfl _ _; rfl
        rw [congrArg (Fin.castAdd 1) (hcongr hgw _ (Finset.mem_union_left W a.2))]
        simpa [wOfPerm] using hne_g.symm
      have hna : notApproxEq (lam_dp * (k : ℝ))
          (restrictedFun (setFunLift f) τ (wOfPerm Y.1 π))
          (fun i ↦ gτ i (wOfPerm Y.1 π i)) := by
        change lam_dp * (k : ℝ) <
          (hammingDist (restrictedFun (setFunLift f) τ (wOfPerm Y.1 π))
            (fun i ↦ gτ i (wOfPerm Y.1 π i)) : ℝ)
        have hdist_r : ((B.filter fun a ↦ π a ∈ Bad a).card : ℝ) ≤
            (hammingDist (restrictedFun (setFunLift f) τ (wOfPerm Y.1 π))
              (fun i ↦ gτ i (wOfPerm Y.1 π i)) : ℝ) := by exact_mod_cast hdist_ge
        linarith
      exact Finset.mem_filter.mpr ⟨mem_cfilter.mpr ⟨hw_cs, hna⟩, hw_img_eq⟩
    exact hgoodP_lb.trans (by
      exact_mod_cast (Finset.card_image_of_injective _ (hwOfPerm_inj Y.1)).symm.le.trans
        (Finset.card_le_card hsub_fib))
  have hsum_fib_le : (∑ Y ∈ badY, ((badW.filter fun w ↦ Finset.univ.image w = Y.1).card : ℝ)) ≤
      (badW.card : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (badY : Set {S // S ∈ Wᶜ.powersetCard (k - k / 10)})
        (fun Y ↦ badW.filter fun w ↦ Finset.univ.image w = Y.1) := fun _ _ _ _ hne ↦
      Finset.disjoint_left.mpr fun _ hw1 hw2 ↦
        hne (Subtype.ext ((Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2))
    exact_mod_cast (Finset.card_biUnion hdisj ▸
      Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _))
  have hbadY_mul : (badY.card : ℝ) * ((1 - Real.exp (-(m : ℝ) / 180)) *
      ((k - k / 10).factorial : ℝ)) ≤ (badW.card : ℝ) := by
    calc _ = ∑ _Y ∈ badY, ((1 - Real.exp (-(m : ℝ) / 180)) * ((k - k / 10).factorial : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := (Finset.sum_le_sum hfiber_lb).trans hsum_fib_le
  have hcs_card : ((consistentStrings (setFunLift f) τ).card : ℝ) =
      ((k - k / 10).factorial : ℝ) * (goodY.card : ℝ) := by
    exact_mod_cast card_consistentStrings_setFunLift ht ht_pos f hA hx_inj hW hX hXW hW_eq hX_eq
  have hfac_pos : (0 : ℝ) < ((k - k / 10).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k - k / 10)
  have hgoodY_pos : (0 : ℝ) < (goodY.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hgoodY0
  have h1m_ge : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(m : ℝ) / 180) := by
    have : Real.exp (-(m : ℝ) / 180) ≤ Real.exp (-(lam * (k : ℝ)) / 900) :=
      Real.exp_le_exp.mpr (by dsimp only [lam_dp] at hm_gt; linarith)
    linarith
  have hratio : ((badY.card : ℝ) / (goodY.card : ℝ)) * (1 / 2) ≤
      (badW.card : ℝ) / ((consistentStrings (setFunLift f) τ).card : ℝ) := by
    rw [hcs_card, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h1m_ge hfac_pos.le) (Nat.cast_nonneg badY.card)
    nlinarith
  rw [hα_eq] at hdp_τ
  linarith [hratio.trans (hdp_τ.trans hdp_eps2)]

/-! ### 3. Lemma 37: Restricted Global Structure for Sets -/

private lemma poly_le_exp_three {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 6 ≤ Real.exp x := by
  have h3 : x ^ 3 / 6 ≤ ∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ) := by
    simpa [Nat.factorial] using Finset.single_le_sum
      (f := fun i ↦ x ^ i / (i.factorial : ℝ)) (fun _ _ ↦ by positivity)
      (by decide : 3 ∈ Finset.range 4)
  exact h3.trans (Real.sum_le_exp_of_nonneg hx 4)

private lemma lemma37_explicit :
    let δ : ℝ := 1 / (10 ^ 13 : ℝ)
    ∀ lam > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ N M : ℕ, 0 < M →
      (k : ℝ) ^ 2 * Real.exp (10 * δ * lam * (k : ℝ)) < (N : ℝ) →
      ∀ f : SetFun N M k,
        let ε := alphaZSet (k / 10) (Nat.div_le_self k 10) f
        Real.exp (-δ * lam * (k : ℝ)) < ε →
        ∀ η : ℝ, 1 - (k : ℝ) ^ 2 / (N : ℝ) ≤ η → η ≤ 1 →
          (1 - ε ^ 2 - (k : ℝ) ^ 2 / (N : ℝ)) *
              ((goodSetPairs (Nat.div_le_self k 10) f ε η).card : ℝ) ≤
            ((dpSetPairs (Nat.div_le_self k 10) f ε η lam).card : ℝ) := by
  classical
  intro δ lam hlam
  set α : ℝ := lam / 24000
  have hα : 0 < α := by positivity
  let k₀ : ℕ := max 100 (max (Nat.ceil ((10 ^ 21 : ℝ) / lam ^ 3))
    (Nat.ceil ((10 ^ 14 : ℝ) / lam)))
  refine ⟨k₀, fun k hk N M hM hN_gt f hε η hη_lo hη_hi ↦ ?_⟩
  set ε := alphaZSet (k / 10) (Nat.div_le_self k 10) f
  have ht : k / 10 ≤ k := Nat.div_le_self k 10
  have ht_pos : 0 < k / 10 := by omega
  have hk_100 : 100 ≤ k := le_trans (le_max_left _ _) hk
  have hε_pos : 0 < ε := (Real.exp_pos _).trans hε
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt
  have hN_pos : 0 < N := by exact_mod_cast hN_pos_r
  have hk2_lt_N : (k : ℝ) ^ 2 < (N : ℝ) := by
    have := Real.one_le_exp (by positivity : 0 ≤ 10 * δ * lam * (k : ℝ))
    nlinarith [sq_nonneg (k : ℝ)]
  have hkN : k ≤ N := by
    have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : 1 ≤ k)]
    exact_mod_cast (this.trans_lt hk2_lt_N).le
  by_cases hlam_big : (1 / 3 : ℝ) ≤ lam
  · have hall : dpSetPairs ht f ε η lam = goodSetPairs ht f ε η := by
      ext p; rw [mem_dpSetPairs, mem_goodSetPairs, isDPPair_iff_goodYSets]
      refine ⟨fun h ↦ h.1, fun hg ↦ ⟨hg, fun _ ↦ ⟨0, hM⟩, ?_⟩⟩
      rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun Y hY ↦ by
        have hlt := (mem_cfilter.mp hY).2
        have hYmem := Finset.mem_powersetCard.mp Y.2
        have hYW : Disjoint Y.1 p.1.1 := Finset.disjoint_left.mpr fun _ ha ↦
          Finset.mem_compl.mp (hYmem.1 ha)
        have hW : p.1.1.card = k / 10 :=
          (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1).2
        have hYWc : (Y.1 ∪ p.1.1).card = k := by
          rw [Finset.card_union_of_disjoint hYW, hYmem.2, hW]; omega
        let P : Y.1 → Prop := fun a ↦ setFunAt f hYWc (Finset.mem_union_left p.1.1 a.2) ≠ ⟨0, hM⟩
        have h1 : (Y.1.attach.filter P).card ≤ Y.1.card := by
          simpa using Finset.card_filter_le Y.1.attach P
        have hcle : ((Y.1.attach.filter P).card : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast h1.trans (by rw [hYmem.2]; omega)
        nlinarith), Nat.cast_zero, zero_div]
      positivity
    rw [hall]
    have : 0 ≤ ε ^ 2 + (k : ℝ) ^ 2 / (N : ℝ) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) (goodSetPairs ht f ε η).card]
  push Not at hlam_big
  have hlk_ge : (10 ^ 14 : ℝ) ≤ lam * (k : ℝ) := ((div_le_iff₀ hlam).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _)
      (le_max_right _ _)) hk)))).trans_eq (mul_comm _ _)
  have hl3k_ge : (10 ^ 21 : ℝ) ≤ lam ^ 3 * (k : ℝ) := ((div_le_iff₀ (pow_pos hlam 3)).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _)
      (le_max_right _ _)) hk)))).trans_eq (mul_comm _ _)
  have hαk : (10 ^ 8 : ℝ) ≤ α * (k : ℝ) := by dsimp [α]; linarith
  have hk2N_lt : (k : ℝ) ^ 2 / (N : ℝ) < Real.exp (-10 * δ * lam * (k : ℝ)) := by
    rw [div_lt_iff₀ hN_pos_r]
    have h2 : Real.exp (10 * δ * lam * (k : ℝ)) * Real.exp (-10 * δ * lam * (k : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have h1 := mul_lt_mul_of_pos_right hN_gt (Real.exp_pos (-10 * δ * lam * (k : ℝ)))
    rw [mul_assoc, h2, mul_one] at h1; linarith
  have hk2N_small : (k : ℝ) ^ 2 / (N : ℝ) ≤ 1 / 100 := hk2N_lt.le.trans (by
    rw [show -10 * δ * lam * (k : ℝ) = -(10 * δ * lam * (k : ℝ)) by ring, Real.exp_neg,
      inv_eq_one_div, one_div_le_one_div (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (10 * δ * lam * (k : ℝ)); dsimp only [δ] at this ⊢; linarith)
  have hp1_le : nonInjProb k N ≤ 1 / 200 := by
    linarith [nonInjProb_le k N, show (k : ℝ) ^ 2 / (2 * (N : ℝ)) =
      ((k : ℝ) ^ 2 / (N : ℝ)) / 2 by ring]
  have hp2_le : nonInjCondProbVal k N (k / 10) ≤ 1 / 200 := by
    linarith [nonInjCondProbVal_le ht hkN,
      show (k : ℝ) ^ 2 / (2 * (N : ℝ)) = ((k : ℝ) ^ 2 / (N : ℝ)) / 2 by ring]
  let ε' : ℝ := (1 - (k : ℝ) ^ 2 / (N : ℝ)) * (1 - nonInjCondProbVal k N (k / 10)) * ε
  have hε'_lb : Real.exp (-α * (k : ℝ) / 10 ^ 7) < ε' := by
    have hgap : (2 : ℝ) * Real.exp (-α * (k : ℝ) / 10 ^ 7) ≤ Real.exp (-δ * lam * (k : ℝ)) :=
      mul_exp_le_of_add_one (by dsimp [α, δ]; linarith)
    have hprod : (1 / 2 : ℝ) ≤
      (1 - (k : ℝ) ^ 2 / (N : ℝ)) * (1 - nonInjCondProbVal k N (k / 10)) := by
      nlinarith
    have hhalf : ε / 2 ≤ ε' := by dsimp only [ε']; nlinarith
    calc Real.exp (-α * (k : ℝ) / 10 ^ 7)
        ≤ Real.exp (-δ * lam * (k : ℝ)) / 2 := by linarith
      _ < ε / 2 := div_lt_div_of_pos_right hε (by norm_num : (0 : ℝ) < 2)
      _ ≤ ε' := hhalf
  have hα_exp : Real.exp (-α * (k : ℝ) / 10 ^ 6) ≤ α := by
    have hlam2 : lam ^ 3 ≤ lam ^ 2 := by nlinarith
    have hlam2k : (10 ^ 21 : ℝ) ≤ lam ^ 2 * (k : ℝ) := by
      have : lam ^ 3 * (k : ℝ) ≤ lam ^ 2 * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hlam2 (by positivity)
      linarith
    have h1 : 1 / α ≤ α * (k : ℝ) / 10 ^ 6 := by
      rw [div_le_iff₀ hα]
      have : α * (k : ℝ) / 10 ^ 6 * α = lam ^ 2 * (k : ℝ) / (24000 ^ 2 * 10 ^ 6) := by
        dsimp [α]; ring
      rw [this]; linarith
    have h2 : 1 / α ≤ Real.exp (α * (k : ℝ) / 10 ^ 6) :=
      h1.trans (by linarith [Real.add_one_le_exp (α * (k : ℝ) / 10 ^ 6)])
    rw [show -α * (k : ℝ) / 10 ^ 6 = -(α * (k : ℝ) / 10 ^ 6) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_iff₀ (Real.exp_pos _)]
    have h3 := mul_le_mul_of_nonneg_left h2 hα.le; rwa [mul_one_div_cancel hα.ne'] at h3
  have hperm_half : Real.exp (-(lam * (k : ℝ)) / 900) ≤ 1 / 2 := by
    rw [show -(lam * (k : ℝ)) / 900 = -(lam * (k : ℝ) / 900) by ring, Real.exp_neg, inv_eq_one_div,
      one_div_le_one_div (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (lam * (k : ℝ) / 900)]
  have hdp_eps2 : Real.exp (-α * (k : ℝ) / (2 * 10 ^ 7)) ≤ ε ^ 2 := by
    have hpow : (Real.exp (-δ * lam * (k : ℝ))) ^ 2 = Real.exp (-2 * δ * lam * (k : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    exact (Real.exp_le_exp.mpr (by dsimp [α, δ]; linarith)).trans
      (hpow ▸ pow_le_pow_left₀ (Real.exp_pos _).le hε.le 2)
  let badG := (goodSetPairs ht f ε η).filter fun p ↦ p ∉ dpSetPairs ht f ε η lam
  have hprob_lb : ∀ (A : Finset (Fin k)) (hA : A.card = k / 10),
      ((badG.card : ℝ) * (((k / 10).factorial * (k - k / 10).factorial : ℕ) : ℝ)) / (N : ℝ) ^ k ≤
        uniformProb (fun x : Fin k → Fin N ↦
          IsGoodRestriction (setFunLift f) ε' (mkRestriction (setFunLift f) A hA x) ∧
            ¬ IsExcellentRestriction (setFunLift f) ε' α (mkRestriction (setFunLift f) A hA x))
              := by
    intro A hA
    rw [uniformProb_eq, show (Fintype.card (Fin k →
      Fin N) : ℝ) = (N : ℝ) ^ k by simp [Fintype.card_fin]]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hdisj : Set.PairwiseDisjoint (badG : Set {p // p ∈ disjointSetPairs N k (k / 10)})
        (fun p ↦ liftTuples A p.1.1 p.1.2) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨_, hW1, hX1⟩ := mem_liftTuples.mp h1; obtain ⟨_, hW2, hX2⟩ := mem_liftTuples.mp h2
        exact hne (Subtype.ext (Prod.ext (hW1.symm.trans hW2) (hX1.symm.trans hX2)))
    have hsub : badG.biUnion (fun p ↦ liftTuples A p.1.1 p.1.2) ⊆
        Finset.univ.filter (fun x : Fin k → Fin N ↦
          IsGoodRestriction (setFunLift f) ε' (mkRestriction (setFunLift f) A hA x) ∧
            ¬ IsExcellentRestriction (setFunLift f) ε' α (mkRestriction (setFunLift f) A hA x))
              := by
      intro x hx
      obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hp_good, hp_ndp⟩ := Finset.mem_filter.mp hp
      have hgood_p := (mem_goodSetPairs ht f ε η p).mp hp_good
      obtain ⟨hx_inj, hW_eq, hX_eq⟩ := mem_liftTuples.mp hxp
      have hm := Finset.mem_filter.mp p.2
      have hW := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
      have hX := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun hexc ↦
        hp_ndp ((mem_dpSetPairs ht f ε η lam p).mpr (excellent_lift_is_dp_pair (by omega) hM
          hN_pos f hlam hlam_big hαk hα_exp hε'_lb hperm_half hdp_eps2 hW hX hm.2 hgood_p hA
          hxp hexc))⟩
      rw [isGoodRestriction_iff, claim64 ht ht_pos hkN f hA hx_inj hW hX hm.2 hW_eq hX_eq]
      rw [isGoodPair_iff_setAgreementFrac] at hgood_p
      have h1 : (ε / 2) * (1 - (k : ℝ) ^ 2 / (N : ℝ)) <
          setAgreementFrac ht f p.1.1 p.1.2 hW hX hm.2 :=
        (mul_le_mul_of_nonneg_left hη_lo (by positivity)).trans_lt hgood_p
      have h2 := mul_le_mul_of_nonneg_left h1.le
        (by linarith : 0 ≤ 1 - nonInjCondProbVal k N (k / 10))
      dsimp only [ε']; linarith
    have hnat : badG.card * ((k / 10).factorial * (k - k / 10).factorial) ≤
        (Finset.univ.filter (fun x : Fin k → Fin N ↦
          IsGoodRestriction (setFunLift f) ε' (mkRestriction (setFunLift f) A hA x) ∧
            ¬ IsExcellentRestriction (setFunLift f) ε' α
              (mkRestriction (setFunLift f) A hA x))).card := by
      calc badG.card * ((k / 10).factorial * (k - k / 10).factorial)
          = ∑ p ∈ badG, (liftTuples A p.1.1 p.1.2).card := by
            rw [Finset.sum_congr rfl fun p _ ↦ by
              have hm := Finset.mem_filter.mp p.2
              exact card_liftTuples hA (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
                (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).2).2 hm.2,
              Finset.sum_const, smul_eq_mul]
        _ = (badG.biUnion (fun p ↦ liftTuples A p.1.1 p.1.2)).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ _ := Finset.card_le_card hsub
    exact_mod_cast hnat
  have htot_pos : (0 : ℝ) < ((disjointSetPairs N k (k / 10)).card : ℝ) := by
    rw [disjointSetPairs_card]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (ht.trans hkN))
      (Nat.choose_pos (Nat.sub_le_sub_right hkN (k / 10)))
  have hbad_frac_le :
      ((badG.card : ℝ) / ((disjointSetPairs N k (k / 10)).card : ℝ)) * (1 - nonInjProb k N) ≤
        (k : ℝ) ^ 2 * Real.exp (-α * (k : ℝ) / 60) := by
    have hsets_pos :
        (0 : ℝ) < (((Finset.univ : Finset (Fin k)).powersetCard (k / 10)).card : ℝ) := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.choose_pos ht
    have hdesc : ((disjointSetPairs N k (k / 10)).card : ℝ) *
        (((k / 10).factorial * (k - k / 10).factorial : ℕ) : ℝ) = (N.descFactorial k : ℝ) := by
      have hnat : (disjointSetPairs N k (k / 10)).card *
          ((k / 10).factorial * (k - k / 10).factorial) = N.descFactorial k := by
        rw [disjointSetPairs_card]
        calc N.choose (k / 10) * (N - k / 10).choose (k - k / 10) *
              ((k / 10).factorial * (k - k / 10).factorial)
            = (N.choose (k / 10) * (k / 10).factorial) *
                ((N - k / 10).choose (k - k / 10) * (k - k / 10).factorial) := by ring
          _ = N.descFactorial (k / 10) * (N - k / 10).descFactorial (k - k / 10) := by
                rw [choose_mul_factorial_eq_descFactorial, choose_mul_factorial_eq_descFactorial]
          _ = N.descFactorial k := descFactorial_split ht
      exact_mod_cast hnat
    have hlhs_eq :
        ((badG.card : ℝ) / ((disjointSetPairs N k (k / 10)).card : ℝ)) * (1 - nonInjProb k N) =
          ((badG.card : ℝ) * (((k / 10).factorial * (k - k / 10).factorial : ℕ) : ℝ)) /
            (N : ℝ) ^ k := by
      rw [one_sub_nonInjProb_eq k N hN_pos]
      have hNpow : (N : ℝ) ^ k ≠ 0 := by positivity
      field_simp [htot_pos.ne', hNpow]; rw [← hdesc]; ring
    rw [hlhs_eq]
    refine (?_ : _ ≤ restrictionDistProb (k / 10) (setFunLift f) _).trans
      (corollary24_exp (by omega : 20 ≤ k) hN_pos (setFunLift f) (ε := ε') hα.le)
    rw [restrictionDistProb_eq]
    calc _ = (∑ _A ∈ ((Finset.univ : Finset (Fin k)).powersetCard (k / 10)).attach, _) /
            (((Finset.univ : Finset (Fin k)).powersetCard (k / 10)).card : ℝ) := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hsets_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (Finset.sum_le_sum fun A _ ↦
          hprob_lb A.1 (Finset.mem_powersetCard.mp A.2).2) hsets_pos.le
  have hpoly_exp : 4 * (k : ℝ) ^ 2 * Real.exp (-α * (k : ℝ) / 60) ≤ ε ^ 3 := by
    have h4k2 : 4 * (k : ℝ) ^ 2 ≤ Real.exp (α * (k : ℝ) / 120) :=
      (by
        have hrew : (α * (k : ℝ) / 120) ^ 3 / 6 =
            ((lam ^ 3 * (k : ℝ)) / (6 * (24000 * 120) ^ 3)) * (k : ℝ) ^ 2 := by dsimp [α]; ring
        rw [hrew]; have : (4 : ℝ) ≤ (lam ^ 3 * (k : ℝ)) / (6 * (24000 * 120) ^ 3) := by
          rw [le_div_iff₀ (by norm_num)]; linarith
        nlinarith [sq_nonneg (k : ℝ)] : 4 * (k : ℝ) ^ 2 ≤ (α * (k : ℝ) / 120) ^ 3 / 6).trans
        (poly_le_exp_three (by positivity))
    have hpow : (Real.exp (-δ * lam * (k : ℝ))) ^ 3 = Real.exp (-3 * δ * lam * (k : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc 4 * (k : ℝ) ^ 2 * Real.exp (-α * (k : ℝ) / 60)
        ≤ Real.exp (α * (k : ℝ) / 120) * Real.exp (-α * (k : ℝ) / 60) :=
          mul_le_mul_of_nonneg_right h4k2 (Real.exp_pos _).le
      _ = Real.exp (-α * (k : ℝ) / 120) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-3 * δ * lam * (k : ℝ)) := Real.exp_le_exp.mpr (by dsimp [α, δ]; linarith)
      _ ≤ ε ^ 3 := hpow ▸ pow_le_pow_left₀ (Real.exp_pos _).le hε.le 3
  have hbad_le : (badG.card : ℝ) ≤ ε ^ 2 * ((goodSetPairs ht f ε η).card : ℝ) := by
    have h1 : ((badG.card : ℝ) / ((disjointSetPairs N k (k / 10)).card : ℝ)) * (1 / 2) ≤
        (k : ℝ) ^ 2 * Real.exp (-α * (k : ℝ) / 60) :=
      (mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) ≤ 1 - nonInjProb k N)
        (by positivity)).trans hbad_frac_le
    have hgood_dens := goodSetPairs_density_ge (t := k / 10) ht hkN f hη_hi
    have h2 : (badG.card : ℝ) / ((disjointSetPairs N k (k / 10)).card : ℝ) ≤
        ε ^ 2 * (((goodSetPairs ht f ε η).card : ℝ) /
          ((disjointSetPairs N k (k / 10)).card : ℝ)) :=
      (by linarith : (badG.card : ℝ) / ((disjointSetPairs N k (k / 10)).card : ℝ) ≤
        ε ^ 2 * (ε / 2)).trans (mul_le_mul_of_nonneg_left hgood_dens (sq_nonneg ε))
    rwa [← mul_div_assoc, div_le_div_iff_of_pos_right htot_pos] at h2
  have hsplit : ((dpSetPairs ht f ε η lam).card : ℝ) + (badG.card : ℝ) =
      ((goodSetPairs ht f ε η).card : ℝ) := by
    have h1 : dpSetPairs ht f ε η lam =
        (goodSetPairs ht f ε η).filter (fun p ↦ p ∈ dpSetPairs ht f ε η lam) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨dpSetPairs_subset_goodSetPairs ht f ε η lam h, h⟩, fun h ↦ h.2⟩
    exact_mod_cast (by conv_lhs => rw [h1]; exact Finset.card_filter_add_card_filter_not _)
  have hk2_nn : 0 ≤ ((k : ℝ) ^ 2 / (N : ℝ)) * ((goodSetPairs ht f ε η).card : ℝ) := by positivity
  linarith

/-- Lemma 37 (Restricted Global Structure for Sets, `paper.md` line 1078): there exists `δ > 0`
such that for every `λ > 0`, all sufficiently large `k`, and `N > k^2 * exp(10 δ λ k)`, if
`ε = alphaZSet (k / 10) _ f > exp(-δ λ k)` and `η ∈ [1 - k^2 / N, 1]`, then at least a
`(1 - ε^2 - k^2 / N)` fraction of good pairs `(W, X)` are DP pairs with threshold `3 λ k`. -/
theorem lemma37 :
    ∃ δ > 0, ∀ lam > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ N M : ℕ, 0 < M →
      (k : ℝ) ^ 2 * Real.exp (10 * δ * lam * (k : ℝ)) < (N : ℝ) →
      ∀ f : SetFun N M k,
        let ε := alphaZSet (k / 10) (Nat.div_le_self k 10) f
        Real.exp (-δ * lam * (k : ℝ)) < ε →
        ∀ η : ℝ, 1 - (k : ℝ) ^ 2 / (N : ℝ) ≤ η → η ≤ 1 →
          (1 - ε ^ 2 - (k : ℝ) ^ 2 / (N : ℝ)) *
              ((goodSetPairs (Nat.div_le_self k 10) f ε η).card : ℝ) ≤
            ((dpSetPairs (Nat.div_le_self k 10) f ε η lam).card : ℝ) :=
  ⟨1 / (10 ^ 13 : ℝ), by positivity, lemma37_explicit⟩

/-! ### 4. Theorem 5: Global Structure for Sets -/

private lemma exists_dpPair_high_pass {N M k t : ℕ} (ht : t ≤ k) (hkN : k ≤ N)
    (f : SetFun N M k) {α : ℝ}
    (hε_pos : 0 < alphaZSet t ht f) (hε_lt : alphaZSet t ht f < 1 / 4)
    (hk2N : (k : ℝ) ^ 2 / (N : ℝ) < alphaZSet t ht f / 4)
    (hdp_frac : (1 - (alphaZSet t ht f) ^ 2 - (k : ℝ) ^ 2 / (N : ℝ)) *
        ((goodSetPairs ht f (alphaZSet t ht f) 1).card : ℝ) ≤
      ((dpSetPairs ht f (alphaZSet t ht f) 1 α).card : ℝ)) :
    let ε := alphaZSet t ht f
    ∃ p ∈ dpSetPairs ht f ε 1 α,
      have hm := Finset.mem_filter.mp p.2
      have hW : p.1.1.card = t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
      have hX : p.1.2.card = k - t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).2).2
      ε - ε ^ 2 - (k : ℝ) ^ 2 / (N : ℝ) ≤ zSetPassGivenWX ht f p.1.1 p.1.2 hW hX hm.2 := by
  classical
  intro ε
  let G := goodSetPairs ht f ε 1; let D := dpSetPairs ht f ε 1 α
  have htot_pos : (0 : ℝ) < ((disjointSetPairs N k t).card : ℝ) := by
    rw [disjointSetPairs_card]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (ht.trans hkN))
      (Nat.choose_pos (Nat.sub_le_sub_right hkN t))
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := (div_pos_iff_of_pos_right htot_pos).mp
    (lt_of_lt_of_le (by linarith) (goodSetPairs_density_ge ht hkN f le_rfl))
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := lt_of_lt_of_le (mul_pos (by nlinarith) hG_pos) hdp_frac
  have hD_ne : D.Nonempty := Finset.card_pos.mp (by exact_mod_cast hD_pos)
  have hD_sub_G : D ⊆ G := dpSetPairs_subset_goodSetPairs ht f ε 1 α
  have hD_le_G : (D.card : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast Finset.card_le_card hD_sub_G
  have hG_sub_att : G ⊆ (disjointSetPairs N k t).attach := fun p _ ↦ Finset.mem_attach _ p
  have hG_le_tot : (G.card : ℝ) ≤ ((disjointSetPairs N k t).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hG_sub_att).trans_eq Finset.card_attach
  let Z : {p // p ∈ disjointSetPairs N k t} → ℝ := fun p ↦
    have hm := Finset.mem_filter.mp p.2
    zSetPassGivenWX ht f p.1.1 p.1.2
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).2).2 hm.2
  have hsum_all : ∑ p ∈ (disjointSetPairs N k t).attach, Z p =
      ε * ((disjointSetPairs N k t).card : ℝ) := by
    have h : alphaZSet t ht f = (∑ p ∈ (disjointSetPairs N k t).attach, Z p) /
        ((disjointSetPairs N k t).card : ℝ) := by rw [alphaZSet_eq, avg_disjointSetPairs_eq]
    exact (div_eq_iff htot_pos.ne').mp h.symm
  have hsum_ub : ∑ p ∈ (disjointSetPairs N k t).attach, Z p ≤
      (∑ p ∈ D, Z p) + ((G.card : ℝ) - (D.card : ℝ)) +
        (((disjointSetPairs N k t).card : ℝ) - (G.card : ℝ)) * (ε / 2) := by
    have h1 : ∑ p ∈ G \ D, Z p ≤ (G.card : ℝ) - (D.card : ℝ) := by
      calc _ ≤ ∑ _p ∈ G \ D, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦
              (zSetPassGivenWX_le_setAgreementFrac ht f _ _ _ _ _).trans
                (setAgreementFrac_le_one ht f _ _ _ _ _)
        _ = ((G \ D).card : ℝ) := by simp
        _ = (G.card : ℝ) - (D.card : ℝ) := by
              rw [Finset.card_sdiff_of_subset hD_sub_G, Nat.cast_sub (Finset.card_le_card hD_sub_G)]
    have h2 : ∑ p ∈ (disjointSetPairs N k t).attach \ G, Z p ≤
        (((disjointSetPairs N k t).card : ℝ) - (G.card : ℝ)) * (ε / 2) := by
      calc _ ≤ ∑ _p ∈ (disjointSetPairs N k t).attach \ G, (ε / 2) :=
            Finset.sum_le_sum fun p hp ↦ by
              have hng := mt (mem_goodSetPairs ht f ε 1 p).mpr (Finset.mem_sdiff.mp hp).2
              rw [isGoodPair_iff_setAgreementFrac, not_lt, mul_one] at hng
              exact (zSetPassGivenWX_le_setAgreementFrac ht f _ _ _ _ _).trans hng
        _ = (((disjointSetPairs N k t).attach \ G).card : ℝ) * (ε / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (((disjointSetPairs N k t).card : ℝ) - (G.card : ℝ)) * (ε / 2) := by
              rw [Finset.card_sdiff_of_subset hG_sub_att,
                Nat.cast_sub (Finset.card_le_card hG_sub_att), Finset.card_attach]
    have hsplit : ∑ p ∈ (disjointSetPairs N k t).attach, Z p =
        (∑ p ∈ D, Z p) + (∑ p ∈ G \ D, Z p) + ∑ p ∈ (disjointSetPairs N k t).attach \ G, Z p := by
      conv_lhs =>
        rw [← Finset.union_sdiff_of_subset hG_sub_att, Finset.sum_union Finset.disjoint_sdiff]
      conv_lhs =>
        arg 1; rw [← Finset.union_sdiff_of_subset hD_sub_G, Finset.sum_union Finset.disjoint_sdiff]
    linarith
  have hsum_D_ge : (ε - ε ^ 2 - (k : ℝ) ^ 2 / (N : ℝ)) * (D.card : ℝ) ≤ ∑ p ∈ D, Z p := by
    have hG_ge : (ε - ε ^ 2 - (k : ℝ) ^ 2 / (N : ℝ)) * (G.card : ℝ) ≤ ∑ p ∈ D, Z p := by nlinarith
    exact (mul_le_mul_of_nonneg_left hD_le_G (by nlinarith)).trans hG_ge
  by_contra hno; push Not at hno
  have hlt : ∑ p ∈ D, Z p < ∑ _p ∈ D, (ε - ε ^ 2 - (k : ℝ) ^ 2 / (N : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hD_ne fun p hp ↦ lt_of_not_ge (hno p hp)
  rw [Finset.sum_const, nsmul_eq_mul] at hlt; linarith

/-- Bijective double counting between `(S, Y)` (`|S| = k`, `Y ⊆ S`, `|Y| = k - t`) and
`(Y, V)` (`|Y| = k - t`, `|V| = t`, `Y ∩ V = ∅`). -/
private lemma sum_ksubset_powersetCard_eq {N k t : ℕ} (ht : t ≤ k)
    (P : Finset (Fin N) → Finset (Fin N) → Prop) :
    (∑ S : KSubset N k, (cfilter (S.1.powersetCard (k - t)) fun Y ↦ P Y (S.1 \ Y)).card) =
    ∑ Y ∈ (Finset.univ : Finset (Fin N)).powersetCard (k - t),
      (cfilter (Yᶜ.powersetCard t) fun V ↦ P Y V).card := by
  classical
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  refine Finset.card_bij (fun q _ ↦ ⟨q.2, q.1.1 \ q.2⟩)
    (fun q hq ↦ by
      obtain ⟨hYpc, hP⟩ := mem_cfilter.mp (Finset.mem_sigma.mp hq).2
      obtain ⟨hYsub, hYc⟩ := Finset.mem_powersetCard.mp hYpc
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hYc⟩,
        mem_cfilter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_compl_iff_disjoint_right.mpr disjoint_sdiff_self_left,
            by rw [Finset.card_sdiff_of_subset hYsub, q.1.2, hYc]; omega⟩, hP⟩⟩)
    (fun q₁ hq₁ q₂ hq₂ heq ↦ by
      have hsub1 := (Finset.mem_powersetCard.mp (mem_cfilter.mp (Finset.mem_sigma.mp hq₁).2).1).1
      have hsub2 := (Finset.mem_powersetCard.mp (mem_cfilter.mp (Finset.mem_sigma.mp hq₂).2).1).1
      have hYeq : q₁.2 = q₂.2 := congrArg Sigma.fst heq
      have hVeq : q₁.1.1 \ q₁.2 = q₂.1.1 \ q₂.2 := by
        cases q₁; cases q₂; dsimp only at hYeq heq; subst hYeq
        exact eq_of_heq (Sigma.ext_iff.mp heq).2
      have hSeq : q₁.1 = q₂.1 := Subtype.ext (by
        rw [← Finset.union_sdiff_of_subset hsub1, ← Finset.union_sdiff_of_subset hsub2, hVeq, hYeq])
      cases q₁; cases q₂; dsimp only at hSeq hYeq; subst hSeq hYeq; rfl)
    (fun r hr ↦ by
      obtain ⟨hYpc, hVcf⟩ := Finset.mem_sigma.mp hr
      obtain ⟨hVpc, hP⟩ := mem_cfilter.mp hVcf
      have hYV : Disjoint r.1 r.2 := Finset.disjoint_right.mpr fun _ ha ↦
        Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hVpc).1 ha)
      have hSc : (r.1 ∪ r.2).card = k := by
        rw [Finset.card_union_of_disjoint hYV, (Finset.mem_powersetCard.mp hYpc).2,
          (Finset.mem_powersetCard.mp hVpc).2]; omega
      have hsdiff : (r.1 ∪ r.2) \ r.1 = r.2 := Finset.union_sdiff_cancel_left hYV
      exact ⟨⟨⟨r.1 ∪ r.2, hSc⟩, r.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        mem_cfilter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left,
          (Finset.mem_powersetCard.mp hYpc).2⟩, by rwa [hsdiff]⟩⟩,
        Sigma.ext rfl (heq_of_eq hsdiff)⟩)

private lemma bad_set_sub_tail {N M k t : ℕ} (hk : 0 < k) (h10t : 10 * t ≤ k)
    (f : SetFun N M k) (g : Fin N → Fin M) (S : KSubset N k) {α : ℝ}
    (hSbad : ¬ setApproxEq (5 * α * (k : ℝ)) f g S) :
    let D : Finset (Fin N) := (S.1.attach.filter fun a ↦ f S a ≠ g a.1).image Subtype.val
    (((S.1.powersetCard (k - t)).filter fun Y ↦
        ((Y ∩ D).card : ℝ) ≤ 3 * α * (k : ℝ)).card : ℝ) /
      ((S.1.powersetCard (k - t)).card : ℝ) ≤ Real.exp (-(5 * α * (k : ℝ)) / 30) := by
  classical
  intro D
  have ht : t ≤ k := by omega
  have hDsub : D ⊆ S.1 := fun _ ha ↦ by obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha; exact b.2
  have hDcard_gt : 5 * α * (k : ℝ) < (D.card : ℝ) := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact lt_of_not_ge hSbad
  let e : S.1 ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, S.2])
  let D' : Finset (Fin k) := (Finset.univ.filter fun a : S.1 ↦ a.1 ∈ D).image e
  have hD'_card : D'.card = D.card := by
    rw [Finset.card_image_of_injective _ e.injective]
    exact Finset.card_bij (fun a _ ↦ a.1) (fun _ ha ↦ (Finset.mem_filter.mp ha).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun a ha ↦ ⟨⟨a, hDsub ha⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
  let mapY : Finset (Fin N) → Finset (Fin k) :=
    fun Y ↦ (Finset.univ.filter fun a : S.1 ↦ a.1 ∈ S.1 \ Y).image e
  have hcard_num : ((S.1.powersetCard (k - t)).filter fun Y ↦
      ((Y ∩ D).card : ℝ) ≤ 3 * α * (k : ℝ)).card ≤
      (((Finset.univ : Finset (Fin k)).powersetCard t).filter fun A ↦
        (1 / 3 : ℝ) * (D'.card : ℝ) ≤ ((A ∩ D').card : ℝ)).card := by
    refine Finset.card_le_card_of_injOn mapY (fun Y hY ↦ ?_) (fun Y₁ hY₁ Y₂ hY₂ heq ↦ ?_)
    · obtain ⟨hYpc, hYle⟩ := Finset.mem_filter.mp hY
      obtain ⟨hYsub, hYc⟩ := Finset.mem_powersetCard.mp hYpc
      have hcardA : (mapY Y).card = t := by
        rw [Finset.card_image_of_injective _ e.injective]
        have hbij : (Finset.univ.filter fun a : S.1 ↦ a.1 ∈ S.1 \ Y).card = (S.1 \ Y).card :=
          Finset.card_bij (fun a _ ↦ a.1) (fun _ ha ↦ (Finset.mem_filter.mp ha).2)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun a ha ↦ ⟨⟨a, (Finset.mem_sdiff.mp ha).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
        rw [hbij, Finset.card_sdiff_of_subset hYsub, S.2, hYc]; omega
      have hinter_eq : (mapY Y ∩ D').card = ((S.1 \ Y) ∩ D).card :=
        Finset.card_bij (fun i _ ↦ (e.symm i).1)
          (fun i hi ↦ by
            obtain ⟨hi1, hi2⟩ := Finset.mem_inter.mp hi
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi1
            obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hi2
            have hab := e.injective hbe.symm; subst hab; simp only [Equiv.symm_apply_apply]
            exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩)
          (fun _ _ _ _ h ↦ e.symm.injective (Subtype.ext h))
          (fun a ha ↦ by
            obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
            exact ⟨e ⟨a, hDsub ha2⟩, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
              ⟨⟨a, hDsub ha2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩, rfl⟩,
              Finset.mem_image.mpr ⟨⟨a, hDsub ha2⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ha2⟩, rfl⟩⟩, by simp⟩)
      have hsplitD : ((Y ∩ D).card : ℝ) + (((S.1 \ Y) ∩ D).card : ℝ) = (D.card : ℝ) := by
        have hunion : (Y ∩ D) ∪ ((S.1 \ Y) ∩ D) = D := by
          ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          exact ⟨fun h ↦ h.elim And.right And.right, fun h ↦ by
            by_cases hy : a ∈ Y
            · exact Or.inl ⟨hy, h⟩
            · exact Or.inr ⟨⟨hDsub h, hy⟩, h⟩⟩
        have hdisj : Disjoint (Y ∩ D) ((S.1 \ Y) ∩ D) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
        exact_mod_cast (Finset.card_union_of_disjoint hdisj ▸ congrArg Finset.card hunion)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardA⟩, ?_⟩
      rw [hinter_eq, hD'_card]; linarith
    · have hsub1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY₁).1).1
      have hsub2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY₂).1).1
      ext a
      by_cases haS : a ∈ S.1
      · have hiff : a ∈ S.1 \ Y₁ ↔ a ∈ S.1 \ Y₂ := by
          have h1 : e ⟨a, haS⟩ ∈ mapY Y₁ ↔ e ⟨a, haS⟩ ∈ mapY Y₂ := by rw [heq]
          simp only [mapY, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1
          constructor
          · intro h; obtain ⟨b, hb, hbe⟩ := h1.mp ⟨⟨a, haS⟩, h, rfl⟩
            have := e.injective hbe; subst this; exact hb
          · intro h; obtain ⟨b, hb, hbe⟩ := h1.mpr ⟨⟨a, haS⟩, h, rfl⟩
            have := e.injective hbe; subst this; exact hb
        simp only [Finset.mem_sdiff, haS, true_and] at hiff; tauto
      · exact ⟨fun h ↦ absurd (hsub1 h) haS, fun h ↦ absurd (hsub2 h) haS⟩
  have hcard_den : (S.1.powersetCard (k - t)).card =
      ((Finset.univ : Finset (Fin k)).powersetCard t).card := by
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      S.2, Nat.choose_symm ht]
  rw [hcard_den]
  calc _ ≤ ((((Finset.univ : Finset (Fin k)).powersetCard t).filter fun A ↦
          (1 / 3 : ℝ) * (D'.card : ℝ) ≤ ((A ∩ D').card : ℝ)).card : ℝ) / _ :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard_num) (Nat.cast_nonneg _)
    _ ≤ Real.exp (-(1 / 30 : ℝ) * (D'.card : ℝ)) := claim11_upper_third hk h10t D'
    _ ≤ Real.exp (-(5 * α * (k : ℝ)) / 30) := Real.exp_le_exp.mpr (by rw [hD'_card]; linarith)

private lemma choose_mul_choose_eq {N k t : ℕ} (ht : t ≤ k) (hkN : k ≤ N) :
    N.choose k * k.choose (k - t) = N.choose (k - t) * (N - (k - t)).choose t := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos
    (Nat.mul_pos (Nat.factorial_pos (k - t)) (Nat.factorial_pos t)) (Nat.factorial_pos (N - k)))
  have hc1 := Nat.choose_mul_factorial_mul_factorial hkN
  have hc2 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le k t)
  rw [show k - (k - t) = t by omega] at hc2
  have hc3 := Nat.choose_mul_factorial_mul_factorial ((Nat.sub_le k t).trans hkN)
  have hc4 := Nat.choose_mul_factorial_mul_factorial (show t ≤ N - (k - t) by omega)
  rw [show N - (k - t) - t = N - k by omega] at hc4
  calc N.choose k * k.choose (k - t) * ((k - t).factorial * t.factorial * (N - k).factorial)
      = N.choose k * (k.choose (k - t) * (k - t).factorial * t.factorial) * (N - k).factorial := by
          ring
    _ = N.factorial := by rw [hc2, hc1]
    _ = N.choose (k - t) * (k - t).factorial *
          ((N - (k - t)).choose t * t.factorial * (N - k).factorial) := by rw [← hc3, ← hc4]
    _ = _ := by ring

private lemma choose_sub_div_choose_ge {N k t : ℕ} (ht : t ≤ k) (hkN : k ≤ N) :
    1 - (k : ℝ) ^ 2 / (2 * (N : ℝ)) ≤
      (((N - t).choose (k - t) : ℕ) : ℝ) / ((N.choose (k - t) : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | _hN
  · have : k = 0 := by omega
    have : t = 0 := by omega
    subst_vars; norm_num
  · have hch_pos : (0 : ℝ) < (N.choose (k - t) : ℝ) := by
      exact_mod_cast Nat.choose_pos ((Nat.sub_le k t).trans hkN)
    have hdesc_pos : (0 : ℝ) < (N.descFactorial (k - t) : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr ((Nat.sub_le k t).trans hkN)
    have h1 : (((N - t).choose (k - t) : ℕ) : ℝ) * ((k - t).factorial : ℝ) =
        (((N - t).descFactorial (k - t) : ℕ) : ℝ) := by
      exact_mod_cast choose_mul_factorial_eq_descFactorial (N - t) (k - t)
    have h2 : ((N.choose (k - t) : ℕ) : ℝ) * ((k - t).factorial : ℝ) =
        ((N.descFactorial (k - t) : ℕ) : ℝ) := by
      exact_mod_cast choose_mul_factorial_eq_descFactorial N (k - t)
    have hratio : (((N - t).choose (k - t) : ℕ) : ℝ) / ((N.choose (k - t) : ℕ) : ℝ) =
        (((N - t).descFactorial (k - t) : ℕ) : ℝ) / ((N.descFactorial (k - t) : ℕ) : ℝ) := by
      rw [div_eq_div_iff hch_pos.ne' hdesc_pos.ne', ← h2]
      calc (((N - t).choose (k - t) : ℕ) : ℝ) * ((N.choose (k - t) : ℝ) * ((k - t).factorial : ℝ))
          = ((((N - t).choose (k - t) : ℕ) : ℝ) * ((k - t).factorial : ℝ)) *
              (N.choose (k - t) : ℝ) := by ring
        _ = _ := by rw [h1]
    rw [hratio]
    calc 1 - (k : ℝ) ^ 2 / (2 * (N : ℝ)) ≤ 1 - nonInjCondProbVal k N t := by
            linarith [nonInjCondProbVal_le ht hkN]
      _ = (((N - t).descFactorial (k - t) : ℕ) : ℝ) / (N : ℝ) ^ (k - t) :=
            one_sub_nonInjCondProbVal_eq k N t
      _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hdesc_pos
            (by exact_mod_cast Nat.descFactorial_le_pow N (k - t))

private def passSYPred {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W)
    (Y V : Finset (Fin N)) : Prop :=
  ∃ (hYc : Y.card = k - t) (hVc : V.card = t) (hYW : Disjoint Y W) (hYV : Disjoint Y V),
    setAgreeOnW ht f W X Y hW hX hYc hXW hYW ∧ setAgreeOnY ht f W Y V hW hYc hVc hYW hYV

private lemma zSetPassGivenWX_eq_passCount {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) :
    zSetPassGivenWX ht f W X hW hX hXW =
      ((∑ S : KSubset N k, (cfilter (S.1.powersetCard (k - t)) fun Y ↦
          passSYPred ht f W X hW hX hXW Y (S.1 \ Y)).card : ℕ) : ℝ) /
        ((((N - t).choose (k - t) : ℕ) : ℝ) * (((N - (k - t)).choose t : ℕ) : ℝ)) := by
  classical
  have hPC : (∑ S : KSubset N k, (cfilter (S.1.powersetCard (k - t)) fun Y ↦
        passSYPred ht f W X hW hX hXW Y (S.1 \ Y)).card) =
      ∑ Y ∈ (Wᶜ.powersetCard (k - t)).attach,
        cite (setAgreeOnW ht f W X Y.1 hW hX (Finset.mem_powersetCard.mp Y.2).2 hXW
            (Finset.disjoint_left.mpr fun _ ha ↦
              Finset.mem_compl.mp ((Finset.mem_powersetCard.mp Y.2).1 ha)))
          (cfilter (Y.1ᶜ.powersetCard t).attach fun V ↦
            setAgreeOnY ht f W Y.1 V.1 hW (Finset.mem_powersetCard.mp Y.2).2
              (Finset.mem_powersetCard.mp V.2).2
              (Finset.disjoint_left.mpr fun _ ha ↦
                Finset.mem_compl.mp ((Finset.mem_powersetCard.mp Y.2).1 ha))
              (Finset.disjoint_right.mpr fun _ ha ↦
                Finset.mem_compl.mp ((Finset.mem_powersetCard.mp V.2).1 ha))).card 0 := by
    rw [sum_ksubset_powersetCard_eq ht (passSYPred ht f W X hW hX hXW)]
    rw [← Finset.sum_subset (Finset.powersetCard_mono (Finset.subset_univ Wᶜ)) fun Y _ hnot ↦ by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro V hV
      obtain ⟨_, hYc, _, hYW, _, _, _⟩ := mem_cfilter.mp hV
      exact hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_compl_iff_disjoint_right.mpr hYW,
        hYc⟩),
      ← Finset.sum_attach (Wᶜ.powersetCard (k - t))]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have hYp := Finset.mem_powersetCard.mp Y.2
    have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦ Finset.mem_compl.mp (hYp.1 ha)
    rw [cite_eq_ite]
    split_ifs with hWag
    · refine Finset.card_bij (fun V hV ↦ ⟨V, (mem_cfilter.mp hV).1⟩)
        (fun V hV ↦ by
          obtain ⟨_, _, _, _, _, _, hYag⟩ := mem_cfilter.mp hV
          exact mem_cfilter.mpr ⟨Finset.mem_attach _ _, hYag⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun V hV ↦ ⟨V.1, mem_cfilter.mpr ⟨V.2, hYp.2, (Finset.mem_powersetCard.mp V.2).2,
          hYW, Finset.disjoint_right.mpr fun _ ha ↦
            Finset.mem_compl.mp ((Finset.mem_powersetCard.mp V.2).1 ha), hWag,
          (mem_cfilter.mp hV).2⟩, Subtype.ext rfl⟩)
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro V hV; obtain ⟨_, _, _, _, _, hWag', _⟩ := mem_cfilter.mp hV; exact hWag hWag'
  rw [zSetPassGivenWX_eq, hPC]
  dsimp only
  have hyc : (Wᶜ.powersetCard (k - t)).card = (N - t).choose (k - t) := by
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hW]
  have hvc : ∀ Y : {S // S ∈ Wᶜ.powersetCard (k - t)},
      (Y.1ᶜ.powersetCard t).card = (N - (k - t)).choose t := fun Y ↦ by
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
      (Finset.mem_powersetCard.mp Y.2).2]
  rw [hyc, mul_comm ((N - t).choose (k - t) : ℝ), ← div_div, Nat.cast_sum]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  rw [cite_eq_ite, cite_eq_ite, hvc Y]
  split_ifs
  · rfl
  · rw [Nat.cast_zero, zero_div]

private lemma passCount_ub_of_dp {N M k t : ℕ} (hk : 0 < k) (ht : t ≤ k) (h10t : 10 * t ≤ k)
    (f : SetFun N M k) (g : Fin N → Fin M) {lam : ℝ}
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) :
    let G := goodYSets ht f W X hW hX hXW
    let badG := cfilter G fun Y ↦
      let hYmem := Finset.mem_powersetCard.mp Y.2
      have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦
        Finset.mem_compl.mp (hYmem.1 ha)
      have hYWc : (Y.1 ∪ W).card = k := by
        rw [Finset.card_union_of_disjoint hYW, hYmem.2, hW]; omega
      3 * (lam / 5) * (k : ℝ) < ((Y.1.attach.filter fun a ↦
        setFunAt f hYWc (Finset.mem_union_left W a.2) ≠ g a.1).card : ℝ)
    ((∑ S : KSubset N k, (cfilter (S.1.powersetCard (k - t)) fun Y ↦
        passSYPred ht f W X hW hX hXW Y (S.1 \ Y)).card : ℕ) : ℝ) ≤
      ((cfilter (Finset.univ : Finset (KSubset N k)) fun S ↦
          setApproxEq (lam * (k : ℝ)) f g S).card : ℝ) * (k.choose (k - t) : ℝ) +
      (badG.card : ℝ) * ((N - (k - t)).choose t : ℝ) +
      (N.choose k : ℝ) * (k.choose (k - t) : ℝ) * Real.exp (-lam * (k : ℝ) / 30) := by
  classical
  intro G badG
  have hcardK : Fintype.card (KSubset N k) = N.choose k := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun S : Finset (Fin N) ↦ S.card = k) =
        (Finset.univ : Finset (Fin N)).powersetCard k := by ext S; simp
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let GoodS := Finset.univ.filter fun S : KSubset N k ↦ setApproxEq (lam * (k : ℝ)) f g S
  let BadS := Finset.univ.filter fun S : KSubset N k ↦ ¬ setApproxEq (lam * (k : ℝ)) f g S
  have hGoodS_eq : cfilter (Finset.univ : Finset (KSubset N k))
      (fun S ↦ setApproxEq (lam * (k : ℝ)) f g S) = GoodS := cfilter_eq_filter _ _
  let badGImg : Finset (Finset (Fin N)) := badG.image Subtype.val
  have hE1_sum : (∑ S : KSubset N k,
      (cfilter (S.1.powersetCard (k - t)) fun Y ↦ Y ∈ badGImg).card) =
      badG.card * (N - (k - t)).choose t := by
    rw [sum_ksubset_powersetCard_eq ht (fun Y _ ↦ Y ∈ badGImg)]
    have hsub : badGImg ⊆ (Finset.univ : Finset (Fin N)).powersetCard (k - t) := fun Y hY ↦ by
      obtain ⟨Y', _, rfl⟩ := Finset.mem_image.mp hY
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp Y'.2).2⟩
    rw [← Finset.sum_subset hsub fun Y _ hnot ↦ by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro V hV; exact hnot (mem_cfilter.mp hV).2]
    have hterm : ∀ Y ∈ badGImg, (cfilter (Yᶜ.powersetCard t) fun _ ↦ Y ∈ badGImg).card =
        (N - (k - t)).choose t := fun Y hY ↦ by
      have hf : (cfilter (Yᶜ.powersetCard t) fun _ ↦ Y ∈ badGImg) = Yᶜ.powersetCard t := by
        ext V; simp only [mem_cfilter, hY, and_true]
      rw [hf, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
        (Finset.mem_powersetCard.mp (hsub hY)).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hS_bound : ∀ S : KSubset N k,
      (cfilter (S.1.powersetCard (k - t)) fun Y ↦ passSYPred ht f W X hW hX hXW Y (S.1 \ Y)).card ≤
        if setApproxEq (lam * (k : ℝ)) f g S then k.choose (k - t)
        else (cfilter (S.1.powersetCard (k - t)) fun Y ↦ Y ∈ badGImg).card +
          ((S.1.powersetCard (k - t)).filter fun Y ↦
            ((Y ∩ (S.1.attach.filter fun a ↦ f S a ≠ g a.1).image Subtype.val).card : ℝ) ≤
              3 * (lam / 5) * (k : ℝ)).card := by
    intro S; split_ifs with hSg
    · exact (cfilter_card_le _ _).trans_eq (by rw [Finset.card_powersetCard, S.2])
    · refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro Y hY
      obtain ⟨hYpc, hYc, _, hYW, _, hWag, hYag⟩ := mem_cfilter.mp hY
      have hYsub := (Finset.mem_powersetCard.mp hYpc).1
      by_cases hsmall : ((Y ∩ (S.1.attach.filter fun a ↦ f S a ≠
        g a.1).image Subtype.val).card : ℝ) ≤
          3 * (lam / 5) * (k : ℝ)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hYpc, hsmall⟩)
      · push Not at hsmall
        have hYmem : Y ∈ Wᶜ.powersetCard (k - t) :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_compl_iff_disjoint_right.mpr hYW, hYc⟩
        refine Finset.mem_union_left _ (mem_cfilter.mpr ⟨hYpc, Finset.mem_image.mpr
          ⟨⟨Y, hYmem⟩, mem_cfilter.mpr ⟨(mem_goodYSets ht f W X hW hX hXW ⟨Y, hYmem⟩).mpr hWag,
            ?_⟩, rfl⟩⟩)
        have hYWc : (Y ∪ W).card = k := by rw [Finset.card_union_of_disjoint hYW, hYc, hW]; omega
        have hUV : Y ∪ (S.1 \ Y) = S.1 := Finset.union_sdiff_of_subset hYsub
        rw [setAgreeOnY_iff] at hYag
        have hcongrS : ∀ {S₁ S₂ : Finset (Fin N)} (_hS : S₁ = S₂) (h1 : S₁.card = k)
            (h2 : S₂.card = k) (a : Fin N) (ha1 : a ∈ S₁) (ha2 : a ∈ S₂),
            setFunAt f h1 ha1 = setFunAt f h2 ha2 := by
          rintro _ _ rfl _ _ _ _ _; rfl
        have hval_eq : ∀ a (haY : a ∈ Y),
            setFunAt f hYWc (Finset.mem_union_left W haY) = f S ⟨a, hYsub haY⟩ := fun a haY ↦
          (hYag a haY).trans (hcongrS hUV _ S.2 a _ (hYsub haY))
        have hcard_eq : (Y ∩ (S.1.attach.filter fun a ↦ f S a ≠ g a.1).image Subtype.val).card =
            (Y.attach.filter fun a ↦
              setFunAt f hYWc (Finset.mem_union_left W a.2) ≠ g a.1).card :=
          Finset.card_bij (fun a ha ↦ ⟨a, (Finset.mem_inter.mp ha).1⟩)
            (fun a ha ↦ by
              obtain ⟨haY, haD⟩ := Finset.mem_inter.mp ha
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp haD
              refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
              rw [hval_eq b.1 haY]; exact (Finset.mem_filter.mp hb).2)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun a ha ↦ ⟨a.1, Finset.mem_inter.mpr ⟨a.2, Finset.mem_image.mpr ⟨⟨a.1, hYsub a.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
                hval_eq a.1 a.2 ▸ (Finset.mem_filter.mp ha).2⟩, rfl⟩⟩, Subtype.ext rfl⟩)
        dsimp only; rwa [← hcard_eq]
  have hE2_le : (∑ S ∈ BadS, (((S.1.powersetCard (k - t)).filter fun Y ↦
      ((Y ∩ (S.1.attach.filter fun a ↦ f S a ≠ g a.1).image Subtype.val).card : ℝ) ≤
        3 * (lam / 5) * (k : ℝ)).card : ℝ)) ≤
      (N.choose k : ℝ) * (k.choose (k - t) : ℝ) * Real.exp (-lam * (k : ℝ) / 30) := by
    have hterm : ∀ S ∈ BadS, (((S.1.powersetCard (k - t)).filter fun Y ↦
        ((Y ∩ (S.1.attach.filter fun a ↦ f S a ≠ g a.1).image Subtype.val).card : ℝ) ≤
          3 * (lam / 5) * (k : ℝ)).card : ℝ) ≤
        (k.choose (k - t) : ℝ) * Real.exp (-lam * (k : ℝ) / 30) := by
      intro S hS
      have hSbad : ¬ setApproxEq (5 * (lam / 5) * (k : ℝ)) f g S := by
        rw [show 5 * (lam / 5) * (k : ℝ) = lam * (k : ℝ) by ring]
        exact (Finset.mem_filter.mp hS).2
      have htail := bad_set_sub_tail hk h10t f g S hSbad
      rw [Finset.card_powersetCard, S.2,
        show -(5 * (lam / 5) * (k : ℝ)) / 30 = -lam * (k : ℝ) / 30 by ring] at htail
      exact ((div_le_iff₀ (by exact_mod_cast Nat.choose_pos (Nat.sub_le k t))).mp htail).trans_eq
        (mul_comm _ _)
    calc _ ≤ ∑ _S ∈ BadS, ((k.choose (k - t) : ℝ) * Real.exp (-lam * (k : ℝ) / 30)) :=
          Finset.sum_le_sum hterm
      _ = (BadS.card : ℝ) * ((k.choose (k - t) : ℝ) * Real.exp (-lam * (k : ℝ) / 30)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have hB : (BadS.card : ℝ) ≤ (N.choose k : ℝ) := by
            exact_mod_cast (Finset.card_le_univ BadS).trans_eq hcardK
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (k.choose (k - t)))
            (Real.exp_pos (-lam * (k : ℝ) / 30)).le]
  have hcast : ((∑ S : KSubset N k, (cfilter (S.1.powersetCard (k - t)) fun Y ↦
        passSYPred ht f W X hW hX hXW Y (S.1 \ Y)).card : ℕ) : ℝ) ≤
      (∑ _S ∈ GoodS, (k.choose (k - t) : ℝ)) +
      (∑ S ∈ BadS, ((cfilter (S.1.powersetCard (k - t)) fun Y ↦ Y ∈ badGImg).card : ℝ)) +
      (∑ S ∈ BadS, (((S.1.powersetCard (k - t)).filter fun Y ↦
        ((Y ∩ (S.1.attach.filter fun a ↦ f S a ≠ g a.1).image Subtype.val).card : ℝ) ≤
          3 * (lam / 5) * (k : ℝ)).card : ℝ)) := by
    rw [Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun S : KSubset N k ↦ setApproxEq (lam * (k : ℝ)) f g S), add_assoc]
    refine add_le_add (Finset.sum_le_sum fun S hS ↦ ?_) ?_
    · have h1 := hS_bound S
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hS).2 h] at h1
      exact_mod_cast h1
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S hS ↦ ?_
      have h1 := hS_bound S
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hS).2] at h1
      exact_mod_cast h1
  have hE1_le : (∑ S ∈ BadS, ((cfilter (S.1.powersetCard (k - t)) fun Y ↦ Y ∈ badGImg).card : ℝ)) ≤
      (badG.card : ℝ) * ((N - (k - t)).choose t : ℝ) := by
    calc _ ≤ ∑ S : KSubset N k, ((cfilter (S.1.powersetCard (k -
      t)) fun Y ↦ Y ∈ badGImg).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ BadS) fun _ _ _ ↦ by positivity
      _ = _ := by exact_mod_cast hE1_sum
  rw [Finset.sum_const, nsmul_eq_mul] at hcast
  rw [hGoodS_eq]
  linarith

/-- Theorem 5 (Global Structure for Sets, `paper.md` line 1043): there exists `c > 0` such that
for every `λ > 0`, all sufficiently large `k`, and `N > k^2 * exp(10 c λ k)`, if
`ε = alphaZSet (k / 10) _ f > exp(-c λ k)`, then there exists a global function `g : Fin N → Fin M`
with `Pr_{S ∈ binom([N], k)}[f(S) ≈_{λ k} g(S)] ≥ ε - 4 ε^2`. -/
theorem theorem5 :
    ∃ c > 0, ∀ lam > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ N M : ℕ, 0 < M →
      (k : ℝ) ^ 2 * Real.exp (10 * c * lam * (k : ℝ)) < (N : ℝ) →
      ∀ f : SetFun N M k,
        let ε := alphaZSet (k / 10) (Nat.div_le_self k 10) f
        Real.exp (-c * lam * (k : ℝ)) < ε →
        ∃ g : Fin N → Fin M,
          ε - 4 * ε ^ 2 ≤
            uniformProb (fun S : KSubset N k ↦ setApproxEq (lam * (k : ℝ)) f g S) := by
  classical
  set δ : ℝ := 1 / (10 ^ 13 : ℝ)
  set c : ℝ := δ / 5
  refine ⟨c, by positivity, fun lam hlam ↦ ?_⟩
  have hc_pos : 0 < c := by positivity
  obtain ⟨k₁, hk₁⟩ := lemma37_explicit (lam / 5) (by positivity)
  let k₀ : ℕ := max k₁ (max 200 (Nat.ceil ((100 : ℝ) / (c * lam)) + 1))
  refine ⟨k₀, fun k hk N M hM hN_gt f hε ↦ ?_⟩
  set ε := alphaZSet (k / 10) (Nat.div_le_self k 10) f
  set t := k / 10
  have ht : t ≤ k := Nat.div_le_self k 10
  have h10t : 10 * t ≤ k := Nat.mul_div_le k 10
  have hk_200 : 200 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hε_pos : 0 < ε := (Real.exp_pos _).trans hε
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt
  have hk2_lt_N : (k : ℝ) ^ 2 < (N : ℝ) := by
    nlinarith [sq_nonneg (k : ℝ), Real.one_le_exp (by positivity : 0 ≤ 10 * c * lam * (k : ℝ))]
  have hkN : k ≤ N := by
    have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : 1 ≤ k)]
    exact_mod_cast (this.trans_lt hk2_lt_N).le
  have hcardK : Fintype.card (KSubset N k) = N.choose k := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun S : Finset (Fin N) ↦ S.card = k) =
        (Finset.univ : Finset (Fin N)).powersetCard k := by ext S; simp
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  by_cases hε_big : (1 / 4 : ℝ) ≤ ε
  · exact ⟨fun _ ↦ ⟨0, hM⟩, (by nlinarith : ε - 4 * ε ^ 2 ≤ 0).trans (uniformProb_nonneg _)⟩
  push Not at hε_big
  by_cases hlam_big : (1 : ℝ) ≤ lam
  · refine ⟨fun _ ↦ ⟨0, hM⟩, ?_⟩
    rw [uniformProb_eq, hcardK]
    have hall : (Finset.univ.filter fun S : KSubset N k ↦
        setApproxEq (lam * (k : ℝ)) f (fun _ ↦ ⟨0, hM⟩) S) = Finset.univ := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      change ((S.1.attach.filter fun a ↦ f S a ≠ ⟨0, hM⟩).card : ℝ) ≤ lam * (k : ℝ)
      have h1 : (S.1.attach.filter fun a ↦ f S a ≠ ⟨0, hM⟩).card ≤ k := by
        simpa [Finset.card_attach, S.2] using
          Finset.card_filter_le S.1.attach (fun a ↦ f S a ≠ ⟨0, hM⟩)
      have h1r : ((S.1.attach.filter fun a ↦ f S a ≠ ⟨0, hM⟩).card : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast h1
      nlinarith
    rw [hall, Finset.card_univ, hcardK, div_self (by exact_mod_cast (Nat.choose_pos hkN).ne')]
    nlinarith
  push Not at hlam_big
  have hclk : (100 : ℝ) ≤ c * lam * (k : ℝ) := ((div_le_iff₀ (mul_pos hc_pos hlam)).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _)
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk))))).trans_eq (mul_comm _ _)
  have hk2N_lt_eps10 : (k : ℝ) ^ 2 / (N : ℝ) < ε ^ 10 := by
    have hk2N_lt_exp : (k : ℝ) ^ 2 / (N : ℝ) < Real.exp (-10 * c * lam * (k : ℝ)) := by
      rw [div_lt_iff₀ hN_pos_r]
      have h2 : Real.exp (10 * c * lam * (k : ℝ)) * Real.exp (-10 * c * lam * (k : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      have h1 := mul_lt_mul_of_pos_right hN_gt (Real.exp_pos (-10 * c * lam * (k : ℝ)))
      rw [mul_assoc, h2, mul_one] at h1; linarith
    have hpow : (Real.exp (-c * lam * (k : ℝ))) ^ 10 = Real.exp (-10 * c * lam * (k : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    exact hk2N_lt_exp.trans (hpow ▸ pow_lt_pow_left₀ hε (Real.exp_pos _).le (by norm_num))
  have hk2N_lt_q : (k : ℝ) ^ 2 / (N : ℝ) < ε / 4 := by
    have hε9 : ε ^ 9 ≤ 1 / 4 := (pow_le_pow_left₀ hε_pos.le hε_big.le 9).trans (by norm_num)
    calc (k : ℝ) ^ 2 / (N : ℝ) < ε ^ 10 := hk2N_lt_eps10
      _ = ε * ε ^ 9 := by ring
      _ ≤ ε * (1 / 4) := mul_le_mul_of_nonneg_left hε9 hε_pos.le
      _ = ε / 4 := by ring
  have hN_gt' : (k : ℝ) ^ 2 * Real.exp (10 * (1 / (10 ^ 13 : ℝ)) * (lam / 5) * (k : ℝ)) < (N : ℝ)
    := by
    convert hN_gt using 3; dsimp only [c, δ]; ring
  have hε' : Real.exp (-(1 / (10 ^ 13 : ℝ)) * (lam / 5) * (k : ℝ)) < ε := by
    convert hε using 2; dsimp only [c, δ]; ring
  have hdp_frac := hk₁ k (le_trans (le_max_left _ _) hk) N M hM hN_gt' f hε' 1
    (by linarith [show 0 ≤ (k : ℝ) ^ 2 / (N : ℝ) by positivity]) le_rfl
  obtain ⟨p, hp_dp, hpass_ge⟩ := exists_dpPair_high_pass ht hkN f hε_pos hε_big hk2N_lt_q hdp_frac
  obtain ⟨_, g, hg_dp⟩ := (isDPPair_iff_goodYSets _ _ _ _ _ _ _ _ _ _).mp
    ((mem_dpSetPairs ht f ε 1 (lam / 5) p).mp hp_dp)
  refine ⟨g, ?_⟩
  let W := p.1.1; let X := p.1.2; have hm := Finset.mem_filter.mp p.2
  have hW : W.card = t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
  have hX : X.card = k - t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).2).2
  have hXW : Disjoint X W := hm.2
  let G := goodYSets ht f W X hW hX hXW
  let badG := cfilter G fun Y ↦
    let hYmem := Finset.mem_powersetCard.mp Y.2
    have hYW : Disjoint Y.1 W :=
      Finset.disjoint_left.mpr fun _ ha ↦ Finset.mem_compl.mp (hYmem.1 ha)
    have hYWc : (Y.1 ∪ W).card = k := by rw [Finset.card_union_of_disjoint hYW, hYmem.2, hW]; omega
    3 * (lam / 5) * (k : ℝ) < ((Y.1.attach.filter fun a ↦
      setFunAt f hYWc (Finset.mem_union_left W a.2) ≠ g a.1).card : ℝ)
  have hbadG_le : (badG.card : ℝ) ≤ 2 * ε ^ 2 * (G.card : ℝ) := by
    by_cases hG0 : G.card = 0
    · rw [Nat.eq_zero_of_le_zero ((cfilter_card_le G _).trans_eq hG0), hG0]; simp
    · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hG0)).mp hg_dp
  let PassCount : ℕ :=
    ∑ S : KSubset N k, (cfilter (S.1.powersetCard (k - t)) fun Y ↦
      passSYPred ht f W X hW hX hXW Y (S.1 \ Y)).card
  have hz_eq : zSetPassGivenWX ht f W X hW hX hXW =
      (PassCount : ℝ) / ((((N - t).choose (k - t) : ℕ) : ℝ) *
        (((N - (k - t)).choose t : ℕ) : ℝ)) := zSetPassGivenWX_eq_passCount ht f W X hW hX hXW
  have hden_pos : (0 : ℝ) < (N.choose k : ℝ) * (k.choose (k - t) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hkN) (Nat.choose_pos (Nat.sub_le k t))
  have hch_id : (N.choose k : ℝ) * (k.choose (k - t) : ℝ) =
      (N.choose (k - t) : ℝ) * ((N - (k - t)).choose t : ℝ) := by
    exact_mod_cast choose_mul_choose_eq ht hkN
  have hPass_lb : zSetPassGivenWX ht f W X hW hX hXW - (k : ℝ) ^ 2 / (2 * (N : ℝ)) ≤
      (PassCount : ℝ) / ((N.choose k : ℝ) * (k.choose (k - t) : ℝ)) := by
    have hpass_eq : (PassCount : ℝ) / ((N.choose k : ℝ) * (k.choose (k - t) : ℝ)) =
        (((N - t).choose (k - t) : ℕ) : ℝ) / ((N.choose (k - t) : ℕ) : ℝ) *
          zSetPassGivenWX ht f W X hW hX hXW := by
      rw [hz_eq, hch_id]
      have h1 : (0 : ℝ) < ((N - t).choose (k - t) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hkN t)
      have h2 : (0 : ℝ) < ((N - (k - t)).choose t : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : t ≤ N - (k - t))
      have h3 : (0 : ℝ) < (N.choose (k - t) : ℝ) := by
        exact_mod_cast Nat.choose_pos ((Nat.sub_le k t).trans hkN)
      field_simp [h1.ne', h2.ne', h3.ne']
    rw [hpass_eq]
    have hz_nn : 0 ≤ zSetPassGivenWX ht f W X hW hX hXW := by
      rw [hz_eq]; exact div_nonneg (Nat.cast_nonneg _) (by positivity)
    have hz_le1 : zSetPassGivenWX ht f W X hW hX hXW ≤ 1 :=
      (zSetPassGivenWX_le_setAgreementFrac ht f W X hW hX hXW).trans
        (setAgreementFrac_le_one ht f W X hW hX hXW)
    have h1 := mul_le_mul_of_nonneg_right (choose_sub_div_choose_ge ht hkN) hz_nn
    have hk2_nn : 0 ≤ (k : ℝ) ^ 2 / (2 * (N : ℝ)) := by positivity
    nlinarith
  have hPass_ub := passCount_ub_of_dp (by omega : 0 < k) ht h10t f g (lam := lam) W X hW hX hXW
  have hPass_ub_div :
      (PassCount : ℝ) / ((N.choose k : ℝ) * (k.choose (k - t) : ℝ)) ≤
        uniformProb (fun S : KSubset N k ↦ setApproxEq (lam * (k : ℝ)) f g S) +
          2 * ε ^ 2 + Real.exp (-lam * (k : ℝ) / 30) := by
    have hdiv := div_le_div_of_nonneg_right hPass_ub hden_pos.le
    have hterm1 : ((cfilter (Finset.univ : Finset (KSubset N k)) fun S ↦
          setApproxEq (lam * (k : ℝ)) f g S).card : ℝ) * (k.choose (k - t) : ℝ) /
        ((N.choose k : ℝ) * (k.choose (k - t) : ℝ)) =
        uniformProb (fun S : KSubset N k ↦ setApproxEq (lam * (k : ℝ)) f g S) := by
      rw [cfilter_eq_filter, uniformProb_eq, hcardK]
      have hkt_pos : (0 : ℝ) < (k.choose (k - t) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.sub_le k t)
      exact mul_div_mul_right _ _ hkt_pos.ne'
    have hterm2 : (badG.card : ℝ) * ((N - (k - t)).choose t : ℝ) /
        ((N.choose k : ℝ) * (k.choose (k - t) : ℝ)) ≤ 2 * ε ^ 2 := by
      rw [hch_id]
      have h2 : (0 : ℝ) < ((N - (k - t)).choose t : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : t ≤ N - (k - t))
      have h3 : (0 : ℝ) < (N.choose (k - t) : ℝ) := by
        exact_mod_cast Nat.choose_pos ((Nat.sub_le k t).trans hkN)
      rw [mul_div_mul_right _ _ h2.ne', div_le_iff₀ h3]
      have hG_le : (G.card : ℝ) ≤ (N.choose (k - t) : ℝ) := by
        have h1 : G.card ≤ N.choose (k - t) :=
          (goodYSets_card_le ht f W X hW hX hXW).trans (by
            rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hW]
            exact Nat.choose_le_choose (k - t) (Nat.sub_le N t))
        exact_mod_cast h1
      nlinarith [sq_nonneg ε]
    rw [add_div, add_div, hterm1, mul_div_cancel_left₀ _ hden_pos.ne'] at hdiv
    linarith only [hdiv, hterm2]
  have herr_k2 : (3 / 2 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ)) ≤ (1 / 2 : ℝ) * ε ^ 2 := by
    have hε8 : (3 / 2 : ℝ) * ε ^ 8 ≤ 1 / 2 := by
      linarith [(pow_le_pow_left₀ hε_pos.le hε_big.le 8 : ε ^ 8 ≤ (1 / 4 : ℝ) ^ 8),
        show (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ 8 ≤ 1 / 2 by norm_num]
    calc (3 / 2 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ))
        ≤ (3 / 2 : ℝ) * ε ^ 10 := by linarith only [hk2N_lt_eps10]
      _ = ((3 / 2 : ℝ) * ε ^ 8) * ε ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * ε ^ 2 := mul_le_mul_of_nonneg_right hε8 (sq_nonneg ε)
  have herr_exp : Real.exp (-lam * (k : ℝ) / 30) ≤ (1 / 2 : ℝ) * ε ^ 2 := by
    have hpow : (Real.exp (-c * lam * (k : ℝ))) ^ 2 = Real.exp (-2 * c * lam * (k : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hgap : (2 : ℝ) * Real.exp (-lam * (k : ℝ) / 30) ≤ Real.exp (-2 * c * lam * (k : ℝ)) :=
      mul_exp_le_of_add_one (by dsimp only [c, δ] at hclk ⊢; linarith)
    have h2 : Real.exp (-2 * c * lam * (k : ℝ)) ≤ ε ^ 2 :=
      hpow ▸ pow_le_pow_left₀ (Real.exp_pos _).le hε.le 2
    have h3 : (2 : ℝ) * Real.exp (-lam * (k : ℝ) / 30) ≤ ε ^ 2 := hgap.trans h2
    linarith only [h3]
  have hk2_half : (k : ℝ) ^ 2 / (2 * (N : ℝ)) = ((k : ℝ) ^ 2 / (N : ℝ)) / 2 := by ring
  have hpass_ge' : ε - ε ^ 2 - (k : ℝ) ^ 2 / (N : ℝ) ≤ zSetPassGivenWX ht f W X hW hX hXW :=
    hpass_ge
  linarith only [hpass_ge', hPass_lb, hPass_ub_div, herr_k2, herr_exp, hk2_half]

end Papers.lipics_ccc_2017_29

end
