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
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2017_29.DenseAgreement
import Papers.lipics_ccc_2017_29.SubsetConcentration
import Papers.lipics_ccc_2017_29.TupleConsistency

/-!
# Global Structure for Tuples (`lipics-ccc-2017-29`)

Formalizes Section 5.4 (Claims 56 and 57) and Theorem 1 (Main Theorem: Global Structure for
Tuples) of Dinur and Livni Navon, *Exponentially Small Soundness for the Direct Product Z-Test*
(LIPIcs CCC 2017, DOI `10.4230/LIPIcs.CCC.2017.29`), under standard Lean axioms.

## Main results

- `claim56`: for each `A ∈ A*`, the global consistency set `consistentInputsGlobal lam' δ f A gA g`
  has density at least `ε / 8`.
- `claim57`: any `z` belonging to `consistentInputsGlobal lam' δ f A gA g` for more than an `ε / 16`
  fraction of `A ∈ A*` satisfies `approxEq (3 * δ * k) (f z) (evalDirectProduct g z)`.
- `theorem1_uniform`, `theorem1`: exponential-small soundness global structure theorem for Test 1
  (`alphaZ (k / 10) f`).
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

private lemma approxEq_iff' {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ℝ) (x y : ι → α) :
    approxEq t x y ↔ ((Finset.univ.filter fun i ↦ x i ≠ y i).card : ℝ) ≤ t := Iff.rfl

private lemma notApproxEq_iff' {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ℝ) (x y : ι → α) :
    notApproxEq t x y ↔ t < ((Finset.univ.filter fun i ↦ x i ≠ y i).card : ℝ) := Iff.rfl

/-! ### Claims 56 and 57 (Section 5.4) -/

/-- Claim 56: if `g` agrees with `gA` on `Aᶜ` up to average coordinatewise Hamming distance `δ`,
`consistentInputs lam' f A gA` has density `≥ ε / 4`, and `exp (-δ * k / 3) ≤ ε / 8`, then
`consistentInputsGlobal lam' δ f A gA g` has density `≥ ε / 8`. -/
theorem claim56 {k N M : ℕ} (hk : 0 < k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε lam' δ : ℝ} (hδ : 0 < δ)
    (A : Finset (Fin k)) (hA : A.card = k / 10)
    (gA : (Aᶜ : Finset (Fin k)) → Fin N → Fin M) (g : Fin k → Fin N → Fin M)
    (hclose : (∑ i ∈ (Aᶜ : Finset (Fin k)).attach,
        ((Finset.univ.filter fun u : Fin N ↦ gA i u ≠ g i.1 u).card : ℝ) / (N : ℝ)) /
      ((Aᶜ : Finset (Fin k)).card : ℝ) ≤ δ)
    (hdens : ε / 4 ≤ ((consistentInputs lam' f A gA).card : ℝ) / (N : ℝ) ^ k)
    (hexp : Real.exp (-δ * (k : ℝ) / 3) ≤ ε / 8) :
    ε / 8 ≤ ((consistentInputsGlobal lam' δ f A gA g).card : ℝ) / (N : ℝ) ^ k := by
  classical
  have hAc_pos : (0 : ℝ) < ((Aᶜ : Finset (Fin k)).card : ℝ) := by
    have hc : Aᶜ.card = k - k / 10 := by rw [Finset.card_compl, Fintype.card_fin, hA]
    exact_mod_cast (by omega : 0 < Aᶜ.card)
  have hAc_le : ((Aᶜ : Finset (Fin k)).card : ℝ) ≤ (k : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ Aᶜ)
  let B : (Aᶜ : Finset (Fin k)) → Fin N → Prop := fun i u ↦ gA i u ≠ g i.1 u
  have hmean_le :
      ∑ i : (Aᶜ : Finset (Fin k)),
        ((Finset.univ.filter fun u : Fin N ↦ B i u).card : ℝ) / (N : ℝ) ≤ δ * (k : ℝ) := by
    have hsum_eq :
        (∑ i ∈ (Aᶜ : Finset (Fin k)).attach,
          ((Finset.univ.filter fun u : Fin N ↦ gA i u ≠ g i.1 u).card : ℝ) / (N : ℝ)) =
        ∑ i : (Aᶜ : Finset (Fin k)),
          ((Finset.univ.filter fun u : Fin N ↦ B i u).card : ℝ) / (N : ℝ) := by
      rw [← Finset.univ_eq_attach]
    rw [← hsum_eq]
    exact ((div_le_iff₀ hAc_pos).mp hclose).trans (mul_le_mul_of_nonneg_left hAc_le hδ.le)
  have hchern := uniformProb_prod_chernoff_upper hN B (δ := 1) (μ₀ := δ * (k : ℝ))
    one_pos le_rfl hmean_le
  have hrew1 : (1 + (1 : ℝ)) * (δ * (k : ℝ)) = 2 * δ * (k : ℝ) := by ring
  have hrew2 : -(1 : ℝ) ^ 2 * (δ * (k : ℝ)) / 3 = -δ * (k : ℝ) / 3 := by ring
  rw [hrew1, hrew2] at hchern
  let badW := Finset.univ.filter fun w : (Aᶜ : Finset (Fin k)) → Fin N ↦
    2 * δ * (k : ℝ) ≤ ((Finset.univ.filter fun i : (Aᶜ : Finset (Fin k)) ↦ B i (w i)).card : ℝ)
  let badZ := Finset.univ.filter fun z : Fin k → Fin N ↦
    notApproxEq (2 * δ * (k : ℝ)) (fun i : (Aᶜ : Finset (Fin k)) ↦ gA i (z i.1))
      (fun i : (Aᶜ : Finset (Fin k)) ↦ g i.1 (z i.1))
  have hbadZ_sub : badZ ⊆ ((Finset.univ : Finset (A → Fin N)) ×ˢ badW).image
      (fun p ↦ glueTuple A p.1 p.2) := by
    intro z hz; rw [Finset.mem_image]
    refine ⟨(restrictTuple A z, restrictTuple Aᶜ z), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, glueTuple_restrictTuple A z⟩
    have hna := (Finset.mem_filter.mp hz).2
    rw [notApproxEq_iff'] at hna; exact hna.le
  have hbadZ_card : (badZ.card : ℝ) ≤ (N : ℝ) ^ A.card * (badW.card : ℝ) := by
    have hnat := (Finset.card_le_card hbadZ_sub).trans Finset.card_image_le
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe] at hnat
    exact_mod_cast hnat
  have hbadW_card : (badW.card : ℝ) ≤ Real.exp (-δ * (k : ℝ) / 3) * (N : ℝ) ^ Aᶜ.card := by
    rw [uniformProb_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hchern
    push_cast at hchern; exact (div_le_iff₀ (by positivity)).mp hchern
  have hpow_k : (N : ℝ) ^ A.card * (N : ℝ) ^ Aᶜ.card = (N : ℝ) ^ k := by
    rw [← pow_add, Finset.card_add_card_compl, Fintype.card_fin]
  have hbadZ_prob : (badZ.card : ℝ) / (N : ℝ) ^ k ≤ ε / 8 := by
    calc (badZ.card : ℝ) / (N : ℝ) ^ k
        ≤ ((N : ℝ) ^ A.card * (badW.card : ℝ)) / (N : ℝ) ^ k :=
          div_le_div_of_nonneg_right hbadZ_card (by positivity)
      _ ≤ ((N : ℝ) ^ A.card * (Real.exp (-δ * (k : ℝ) / 3) * (N : ℝ) ^ Aᶜ.card)) /
            (N : ℝ) ^ k :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbadW_card (by positivity))
            (by positivity)
      _ = Real.exp (-δ * (k : ℝ) / 3) *
            (((N : ℝ) ^ A.card * (N : ℝ) ^ Aᶜ.card) / (N : ℝ) ^ k) := by ring
      _ = Real.exp (-δ * (k : ℝ) / 3) := by rw [hpow_k, div_self (by positivity), mul_one]
      _ ≤ ε / 8 := hexp
  have hsub_union :
      consistentInputs lam' f A gA ⊆ consistentInputsGlobal lam' δ f A gA g ∪ badZ := by
    intro z hz
    by_cases happrox : approxEq (2 * δ * (k : ℝ))
        (fun i : (Aᶜ : Finset (Fin k)) ↦ gA i (z i.1))
        (fun i : (Aᶜ : Finset (Fin k)) ↦ g i.1 (z i.1))
    · exact Finset.mem_union_left _
        ((mem_consistentInputsGlobal _ _ _ _ _ _ _).mpr ⟨hz, happrox⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (notApproxEq_iff_not _ _ _).mpr happrox⟩)
  have hcard_le : ((consistentInputs lam' f A gA).card : ℝ) ≤
      ((consistentInputsGlobal lam' δ f A gA g).card : ℝ) + (badZ.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
  have hdiv_le : ((consistentInputs lam' f A gA).card : ℝ) / (N : ℝ) ^ k ≤
      ((consistentInputsGlobal lam' δ f A gA g).card : ℝ) / (N : ℝ) ^ k +
        (badZ.card : ℝ) / (N : ℝ) ^ k := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hcard_le (by positivity)
  linarith

/-- Claim 57: if `A_star` has density `≥ ε^4 / 2048` among `(k / 10)`-subsets and `z` is in
`consistentInputsGlobal lam' δ f A (gA A) g` for strictly more than an `ε / 16` fraction of
`A ∈ A_star`, where `20 * lam' ≤ δ / 4` and `exp (-(9 / 40) * δ * k) ≤ (ε / 16) * (ε^4 / 2048)`,
then `approxEq (3 * δ * k) (f z) (evalDirectProduct g z)`. -/
theorem claim57 {k N M : ℕ} (hk : 0 < k)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε lam' δ : ℝ}
    (hlam' : 0 ≤ lam') (hlam_le : 20 * lam' ≤ δ / 4)
    (A_star : Finset (Finset (Fin k)))
    (hA_card : ∀ A ∈ A_star, A.card = k / 10)
    (hA_dens : ε ^ 4 / 2048 ≤
      (A_star.card : ℝ) / (((Finset.univ : Finset (Fin k)).powersetCard (k / 10)).card : ℝ))
    (gA : (A : Finset (Fin k)) → (Aᶜ : Finset (Fin k)) → Fin N → Fin M)
    (g : Fin k → Fin N → Fin M) (z : Fin k → Fin N)
    (hz : (ε / 16) * (A_star.card : ℝ) <
      ((cfilter A_star fun A ↦ z ∈ consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ))
    (hexp : Real.exp (-(9 / 40 : ℝ) * δ * (k : ℝ)) ≤ (ε / 16) * (ε ^ 4 / 2048)) :
    approxEq (3 * δ * (k : ℝ)) (f z) (evalDirectProduct g z) := by
  classical
  by_contra hnot
  have hδ : 0 ≤ δ := by linarith
  have hε : 0 ≤ ε := by
    by_contra hneg; push Not at hneg
    have h5 : (ε / 16) * (ε ^ 4 / 2048) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith [Real.exp_pos (-(9 / 40 : ℝ) * δ * (k : ℝ))]
  let D : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ f z i ≠ evalDirectProduct g z i
  have hD_gt : 3 * δ * (k : ℝ) < (D.card : ℝ) := by
    rwa [← notApproxEq_iff_not, notApproxEq_iff'] at hnot
  let sets := (Finset.univ : Finset (Fin k)).powersetCard (k / 10)
  have hsets_ne : sets.Nonempty := by
    have hle : k / 10 ≤ (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq hle; exact ⟨A, Finset.mem_powersetCard.mpr hA⟩
  have hsets_pos : (0 : ℝ) < (sets.card : ℝ) := by exact_mod_cast hsets_ne.card_pos
  have hgood_sub :
      cfilter A_star (fun A ↦ z ∈ consistentInputsGlobal lam' δ f A (gA A) g) ⊆
        sets.filter (fun A ↦ (1 / 4 : ℝ) * (D.card : ℝ) ≤ ((A ∩ D).card : ℝ)) := by
    intro A hA; obtain ⟨hA_star, hzA⟩ := mem_cfilter.mp hA
    have hz_pair := (mem_consistentInputsGlobal _ _ _ _ _ _ _).mp hzA
    have h1 : approxEq (20 * lam' * (k : ℝ)) (restrictTuple Aᶜ (f z))
        (fun i : (Aᶜ : Finset (Fin k)) ↦ gA A i (z i.1)) :=
      (mem_consistentInputs _ _ _ _ _).mp hz_pair.1
    have h2 : approxEq (2 * δ * (k : ℝ))
        (fun i : (Aᶜ : Finset (Fin k)) ↦ gA A i (z i.1))
        (fun i : (Aᶜ : Finset (Fin k)) ↦ g i.1 (z i.1)) := hz_pair.2
    have hcomb := approxEq_trans h1 h2; rw [approxEq_iff'] at hcomb
    have hAcD : (Aᶜ ∩ D).card =
        (Finset.univ.filter fun i : (Aᶜ : Finset (Fin k)) ↦
          restrictTuple Aᶜ (f z) i ≠ g i.1 (z i.1)).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_inter.mp hi).1⟩)
        (fun _ hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨i, hiAc⟩ hi ↦ ⟨i, Finset.mem_inter.mpr
          ⟨hiAc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩⟩, rfl⟩)
    have hAcD_le : ((Aᶜ ∩ D).card : ℝ) ≤ (2 * δ + 20 * lam') * (k : ℝ) := by
      rw [hAcD]; linarith
    have hsplit : (A ∩ D).card + (Aᶜ ∩ D).card = D.card := by
      have hdisj : Disjoint (A ∩ D) (Aᶜ ∩ D) := by
        rw [Finset.disjoint_left]; intro i h1' h2'
        exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2').1) (Finset.mem_inter.mp h1').1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    have hAD_ge : (1 / 4 : ℝ) * (D.card : ℝ) ≤ ((A ∩ D).card : ℝ) := by
      have hsplit_r : ((A ∩ D).card : ℝ) + ((Aᶜ ∩ D).card : ℝ) = (D.card : ℝ) := by
        exact_mod_cast hsplit
      nlinarith
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA_card A hA_star⟩, hAD_ge⟩
  have h11 := claim11_upper_quarter hk (by omega : 10 * (k / 10) ≤ k) D
  have hfrac_lt : (ε / 16) * (ε ^ 4 / 2048) <
      ((sets.filter fun A ↦ (1 / 4 : ℝ) * (D.card : ℝ) ≤ ((A ∩ D).card : ℝ)).card : ℝ) /
        (sets.card : ℝ) := by
    have hstep1 : (ε / 16) * (A_star.card : ℝ) / (sets.card : ℝ) <
        ((cfilter A_star fun A ↦ z ∈ consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ) /
          (sets.card : ℝ) := div_lt_div_of_pos_right hz hsets_pos
    have hstep2 : (ε / 16) * (ε ^ 4 / 2048) ≤ (ε / 16) * ((A_star.card : ℝ) / (sets.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hA_dens (by positivity)
    have hstep3 :
        ((cfilter A_star fun A ↦ z ∈ consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ) /
          (sets.card : ℝ) ≤
        ((sets.filter fun A ↦ (1 / 4 : ℝ) * (D.card : ℝ) ≤ ((A ∩ D).card : ℝ)).card : ℝ) /
          (sets.card : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hgood_sub) hsets_pos.le
    linarith [show (ε / 16) * ((A_star.card : ℝ) / (sets.card : ℝ)) =
      (ε / 16) * (A_star.card : ℝ) / (sets.card : ℝ) by ring]
  have hexp_le : Real.exp (-(3 / 40 : ℝ) * (D.card : ℝ)) ≤ Real.exp (-(9 / 40 : ℝ) * δ * (k : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

/-! ### Helper Definitions & Lemmas for Theorem 1 -/

private lemma choose_ge_ten_pow (k : ℕ) : 10 ^ (k / 10) ≤ Nat.choose k (k / 10) := by
  let t : ℕ := k / 10
  have hprod : t.factorial * 10 ^ t ≤ k.descFactorial t := by
    have h1 : k.descFactorial t = ∏ j ∈ Finset.range t, (k - j) :=
      Nat.descFactorial_eq_prod_range k t
    have h2 : t.factorial = ∏ j ∈ Finset.range t, (t - j) := by
      have hdesc := Nat.descFactorial_eq_prod_range t t; rwa [Nat.descFactorial_self] at hdesc
    have h3 : (10 : ℕ) ^ t = ∏ _j ∈ Finset.range t, 10 := by
      rw [Finset.prod_const, Finset.card_range]
    rw [h1, h2, h3, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun j hj ↦ ?_
    have hj_lt : j < t := Finset.mem_range.mp hj
    omega
  have hch := Nat.descFactorial_eq_factorial_mul_choose k t
  have htf : 0 < t.factorial := Nat.factorial_pos t
  nlinarith

private def complSubsetEquiv (k : ℕ) :
    {S : Finset (Fin k) // S.card = k - k / 10} ≃
      {A : Finset (Fin k) // A.card = k / 10} where
  toFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  invFun A := ⟨A.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, A.2]⟩
  left_inv S := Subtype.ext (compl_compl S.1)
  right_inv A := Subtype.ext (compl_compl A.1)

private lemma card_sType_eq (k : ℕ) :
    Fintype.card {S : Finset (Fin k) // S.card = k - k / 10} =
      ((Finset.univ : Finset (Fin k)).powersetCard (k / 10)).card := by
  rw [Fintype.card_congr (complSubsetEquiv k), ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun A ↦ ⟨A.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2⟩⟩
      invFun := fun A ↦ ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

private lemma gA_congr {k N M : ℕ}
    (gA : (A : Finset (Fin k)) → (Aᶜ : Finset (Fin k)) → Fin N → Fin M)
    {B A : Finset (Fin k)} (h : B = A) (i : (Bᶜ : Finset (Fin k))) :
    gA B i = gA A ⟨i.1, h ▸ i.2⟩ := by
  subst h; rfl

private def tupleDist (k N M : ℕ) :
    ((Fin N → Fin M) ⊕ {S : Finset (Fin k) // S.card = k - k / 10}) →
    ((Fin N → Fin M) ⊕ {S : Finset (Fin k) // S.card = k - k / 10}) → ℝ
  | Sum.inl φ₁, Sum.inl φ₂ =>
      ((Finset.univ.filter fun u : Fin N ↦ φ₁ u ≠ φ₂ u).card : ℝ) / (N : ℝ)
  | a, b => by
      classical
      exact if a = b then 0 else 1

private lemma tupleDist_inl_inl (k N M : ℕ) (φ₁ φ₂ : Fin N → Fin M) :
    tupleDist k N M (Sum.inl φ₁) (Sum.inl φ₂) =
      ((Finset.univ.filter fun u : Fin N ↦ φ₁ u ≠ φ₂ u).card : ℝ) / (N : ℝ) := rfl

private lemma tupleDist_inl_inr (k N M : ℕ) (φ : Fin N → Fin M)
    (s : {S : Finset (Fin k) // S.card = k - k / 10}) :
    tupleDist k N M (Sum.inl φ) (Sum.inr s) = 1 := by simp [tupleDist]

private lemma tupleDist_inr_inl (k N M : ℕ)
    (s : {S : Finset (Fin k) // S.card = k - k / 10}) (φ : Fin N → Fin M) :
    tupleDist k N M (Sum.inr s) (Sum.inl φ) = 1 := by simp [tupleDist]

private lemma tupleDist_inr_inr (k N M : ℕ)
    (s₁ s₂ : {S : Finset (Fin k) // S.card = k - k / 10}) :
    tupleDist k N M (Sum.inr s₁) (Sum.inr s₂) = if s₁ = s₂ then 0 else 1 := by
  classical
  dsimp [tupleDist]
  by_cases h : s₁ = s₂
  · subst h; simp
  · have h' : ¬ ((Sum.inr s₁ : (Fin N → Fin M) ⊕ {S : Finset (Fin k) // S.card = k - k / 10}) =
        Sum.inr s₂) := by simpa using h
    rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (h' heq)),
      ite_eq_right_iff.mpr (fun heq ↦ False.elim (h heq))]

private lemma metric_tupleDist_props {k N M : ℕ} :
    (∀ x y, 0 ≤ tupleDist k N M x y) ∧ (∀ x y, tupleDist k N M x y ≤ 1) ∧
      (∀ x y, tupleDist k N M x y = tupleDist k N M y x) ∧
      (∀ x y z, tupleDist k N M x z ≤ tupleDist k N M x y + tupleDist k N M y z) := by
  classical
  have hle1 : ∀ a b, tupleDist k N M a b ≤ 1 := fun a b ↦ by
    rcases a with φ₁ | s₁ <;> rcases b with φ₂ | s₂
    · rw [tupleDist_inl_inl]
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
    · rw [tupleDist_inl_inr]
    · rw [tupleDist_inr_inl]
    · rw [tupleDist_inr_inr]; split_ifs <;> norm_num
  have hnn : ∀ a b, 0 ≤ tupleDist k N M a b := fun a b ↦ by
    rcases a with φ₁ | s₁ <;> rcases b with φ₂ | s₂
    · rw [tupleDist_inl_inl]; positivity
    · rw [tupleDist_inl_inr]; norm_num
    · rw [tupleDist_inr_inl]; norm_num
    · rw [tupleDist_inr_inr]; split_ifs <;> norm_num
  refine ⟨hnn, hle1, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rcases x with φ₁ | s₁ <;> rcases y with φ₂ | s₂
    · simp only [tupleDist_inl_inl]
      have hc : (Finset.univ.filter fun u : Fin N ↦ φ₁ u ≠ φ₂ u) =
          Finset.univ.filter fun u : Fin N ↦ φ₂ u ≠ φ₁ u := by ext u; simp [ne_comm]
      rw [hc]
    · rw [tupleDist_inl_inr, tupleDist_inr_inl]
    · rw [tupleDist_inr_inl, tupleDist_inl_inr]
    · simp only [tupleDist_inr_inr, eq_comm]
  · have htri_inl : ∀ φ₁ φ₂ φ₃ : Fin N → Fin M,
        tupleDist k N M (Sum.inl φ₁) (Sum.inl φ₃) ≤
          tupleDist k N M (Sum.inl φ₁) (Sum.inl φ₂) +
            tupleDist k N M (Sum.inl φ₂) (Sum.inl φ₃) := fun φ₁ φ₂ φ₃ ↦ by
      simp only [tupleDist_inl_inl]
      have hsub : (Finset.univ.filter fun u : Fin N ↦ φ₁ u ≠ φ₃ u) ⊆
          (Finset.univ.filter fun u : Fin N ↦ φ₁ u ≠ φ₂ u) ∪
            (Finset.univ.filter fun u : Fin N ↦ φ₂ u ≠ φ₃ u) := by
        intro u hu; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_contra hnot; push Not at hnot
        exact (Finset.mem_filter.mp hu).2
          ((hnot.1 (Finset.mem_univ _)).trans (hnot.2 (Finset.mem_univ _)))
      have hcard : ((Finset.univ.filter fun u : Fin N ↦ φ₁ u ≠ φ₃ u).card : ℝ) ≤
          ((Finset.univ.filter fun u : Fin N ↦ φ₁ u ≠ φ₂ u).card : ℝ) +
            ((Finset.univ.filter fun u : Fin N ↦ φ₂ u ≠ φ₃ u).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [← add_div]; exact div_le_div_of_nonneg_right hcard (by positivity)
    rcases x with φ₁ | s₁ <;> rcases y with φ₂ | s₂ <;> rcases z with φ₃ | s₃
    · exact htri_inl φ₁ φ₂ φ₃
    · rw [tupleDist_inl_inr, tupleDist_inl_inr]; linarith [hnn (Sum.inl φ₁) (Sum.inl φ₂)]
    · rw [tupleDist_inl_inr, tupleDist_inr_inl]; linarith [hle1 (Sum.inl φ₁) (Sum.inl φ₃)]
    · rw [tupleDist_inl_inr, tupleDist_inl_inr]; linarith [hnn (Sum.inr s₂ : (Fin N →
      Fin M) ⊕ _) (Sum.inr s₃)]
    · rw [tupleDist_inr_inl, tupleDist_inr_inl]; linarith [hnn (Sum.inl φ₂) (Sum.inl φ₃)]
    · by_cases h13 : s₁ = s₃
      · subst h13; rw [tupleDist_inr_inr, ite_eq_left rfl]
        linarith [hnn (Sum.inr s₁ : (Fin N →
          Fin M) ⊕ _) (Sum.inl φ₂), hnn (Sum.inl φ₂) (Sum.inr s₁)]
      · simp only [tupleDist_inr_inr, tupleDist_inr_inl, h13, ↓reduceIte]
        linarith [hnn (Sum.inl φ₂) (Sum.inr s₃)]
    · rw [tupleDist_inr_inl, tupleDist_inr_inl]; linarith [hnn (Sum.inr s₁ : (Fin N →
      Fin M) ⊕ _) (Sum.inr s₂)]
    · by_cases h13 : s₁ = s₃
      · subst h13; rw [tupleDist_inr_inr, ite_eq_left rfl]
        linarith [hnn (Sum.inr s₁ : (Fin N → Fin M) ⊕ _) (Sum.inr s₂),
          hnn (Sum.inr s₂ : (Fin N → Fin M) ⊕ _) (Sum.inr s₁)]
      · have hne : s₁ ≠ s₂ ∨ s₂ ≠ s₃ := by
          by_contra h; push Not at h; exact h13 (h.1.trans h.2)
        simp only [tupleDist_inr_inr, h13, ↓reduceIte]
        rcases hne with h12 | h23
        · simp only [h12, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [h23, ↓reduceIte]; split_ifs <;> norm_num

private lemma nonEmpty_sType_inter {k : ℕ} (hk : 20 ≤ k)
    (S₁ S₂ : {S : Finset (Fin k) // S.card = k - k / 10}) : (S₁.1 ∩ S₂.1).Nonempty := by
  have h1 : S₁.1ᶜ.card = k / 10 := by rw [Finset.card_compl, Fintype.card_fin, S₁.2]; omega
  have h2 : S₂.1ᶜ.card = k / 10 := by rw [Finset.card_compl, Fintype.card_fin, S₂.2]; omega
  have hle : (S₁.1ᶜ ∪ S₂.1ᶜ).card ≤ k / 10 + k / 10 := (Finset.card_union_le _ _).trans (by omega)
  have hpos : 0 < (S₁.1 ∩ S₂.1).card := by
    have hc : S₁.1 ∩ S₂.1 = (S₁.1ᶜ ∪ S₂.1ᶜ)ᶜ := by ext i; simp
    rw [hc, Finset.card_compl, Fintype.card_fin]; omega
  exact Finset.card_pos.mp hpos

private lemma tupleDist_agree_lb {k N M : ℕ} (hk : 20 ≤ k)
    {ε lam' thresh : ℝ} (hthresh : 60 * lam' < thresh)
    (Ax : Finset (Finset (Fin k))) (hAx_card : ∀ A ∈ Ax, A.card = k / 10)
    (gA : (A : Finset (Fin k)) → (Aᶜ : Finset (Fin k)) → Fin N → Fin M)
    (hAx_dens : ε / 4 ≤ (Ax.card : ℝ) /
      (((Finset.univ : Finset (Fin k)).powersetCard (k / 10)).card : ℝ))
    (hAx_pair : ε ^ 2 / 32 ≤
      ((cfilter (Ax.attach ×ˢ Ax.attach) fun p : {A // A ∈ Ax} × {A // A ∈ Ax} ↦
        ConsistentProductFuns lam' p.1.1 p.2.1 (gA p.1.1) (gA p.2.1)).card : ℝ) /
      ((Ax.attach ×ˢ Ax.attach).card : ℝ))
    (hε_pos : 0 < ε) :
    let F : ∀ S : {S : Finset (Fin k) // S.card = k - k / 10}, S.1 →
        ((Fin N → Fin M) ⊕ {S : Finset (Fin k) // S.card = k - k / 10}) :=
      fun S i ↦ if S.1ᶜ ∈ Ax then Sum.inl (gA S.1ᶜ ⟨i.1, by simp [i.2]⟩) else Sum.inr S
    ε ^ 4 / 512 ≤ denseAgree (tupleDist k N M) F thresh := by
  classical
  intro F
  let sets := (Finset.univ : Finset (Fin k)).powersetCard (k / 10)
  have hsets_pos : (0 : ℝ) < (sets.card : ℝ) := by
    have hle : k / 10 ≤ (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq hle
    exact_mod_cast Finset.card_pos.mpr ⟨A, Finset.mem_powersetCard.mpr hA⟩
  have he_card : (Fintype.card {S : Finset (Fin k) // S.card = k - k / 10} : ℝ) =
      (sets.card : ℝ) := by exact_mod_cast card_sType_eq k
  let goodAx := cfilter (Ax.attach ×ˢ Ax.attach) fun p : {A // A ∈ Ax} × {A // A ∈ Ax} ↦
    ConsistentProductFuns lam' p.1.1 p.2.1 (gA p.1.1) (gA p.2.1)
  let φ : ({A // A ∈ Ax} × {A // A ∈ Ax}) →
      {S : Finset (Fin k) // S.card = k - k / 10} ×
        {S : Finset (Fin k) // S.card = k - k / 10} := fun p ↦
    (⟨p.1.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, hAx_card p.1.1 p.1.2]⟩,
     ⟨p.2.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, hAx_card p.2.1 p.2.2]⟩)
  have hφ_inj : ∀ p₁ ∈ goodAx, ∀ p₂ ∈ goodAx, φ p₁ = φ p₂ → p₁ = p₂ := by
    intro p₁ _ p₂ _ h
    exact Prod.ext (Subtype.ext (compl_inj_iff.mp (congrArg (fun q ↦ q.1.1) h)))
      (Subtype.ext (compl_inj_iff.mp (congrArg (fun q ↦ q.2.1) h)))
  have hgood_le : goodAx.card ≤
      (Finset.univ.filter fun p : {S : Finset (Fin k) // S.card = k - k / 10} ×
          {S : Finset (Fin k) // S.card = k - k / 10} ↦
        denseDiff (tupleDist k N M) (F p.1) (F p.2) < thresh).card := by
    refine Finset.card_le_card_of_injOn φ ?_ hφ_inj
    intro p hp
    have hcons := (mem_cfilter.mp hp).2
    rw [consistentProductFuns_iff] at hcons
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    rw [denseDiff_eq]
    have hS_inter : (φ p).1.1 ∩ (φ p).2.1 = (p.1.1 ∪ p.2.1)ᶜ := by ext i; simp [φ]
    have hsum_eq :
        (∑ i ∈ ((φ p).1.1 ∩ (φ p).2.1).attach,
          tupleDist k N M (F (φ p).1 ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
            (F (φ p).2 ⟨i.1, (Finset.mem_inter.mp i.2).2⟩)) =
        ∑ i ∈ (p.1.1 ∪ p.2.1)ᶜ.attach,
          ((Finset.univ.filter fun u : Fin N ↦
            gA p.1.1 ⟨i.1, Finset.mem_compl.mpr fun h ↦
              (Finset.mem_compl.mp i.2) (Finset.mem_union_left p.2.1 h)⟩ u ≠
            gA p.2.1 ⟨i.1, Finset.mem_compl.mpr fun h ↦
              (Finset.mem_compl.mp i.2) (Finset.mem_union_right p.1.1 h)⟩ u).card : ℝ) /
            (N : ℝ) := by
      refine Finset.sum_bij (fun i _ ↦ ⟨i.1, hS_inter ▸ i.2⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun i _ ↦ ⟨⟨i.1, hS_inter.symm ▸ i.2⟩, Finset.mem_attach _ _, rfl⟩) ?_
      intro i _
      have h1m : (φ p).1.1ᶜ ∈ Ax := by simp [φ, p.1.2]
      have h2m : (φ p).2.1ᶜ ∈ Ax := by simp [φ, p.2.2]
      have hF1 : F (φ p).1 ⟨i.1, (Finset.mem_inter.mp i.2).1⟩ =
          Sum.inl (gA p.1.1 ⟨i.1, Finset.mem_compl.mpr fun h ↦
            (Finset.mem_compl.mp (hS_inter ▸ i.2)) (Finset.mem_union_left p.2.1 h)⟩) := by
        dsimp [F]; rw [ite_eq_left h1m]
        exact congrArg Sum.inl (gA_congr gA (by dsimp [φ]; exact compl_compl _) _)
      have hF2 : F (φ p).2 ⟨i.1, (Finset.mem_inter.mp i.2).2⟩ =
          Sum.inl (gA p.2.1 ⟨i.1, Finset.mem_compl.mpr fun h ↦
            (Finset.mem_compl.mp (hS_inter ▸ i.2)) (Finset.mem_union_right p.1.1 h)⟩) := by
        dsimp [F]; rw [ite_eq_left h2m]
        exact congrArg Sum.inl (gA_congr gA (by dsimp [φ]; exact compl_compl _) _)
      rw [hF1, hF2, tupleDist_inl_inl]
    rw [hsum_eq, hS_inter]
    exact hcons.trans_lt hthresh
  rw [denseAgree_eq, uniformProb_eq, Fintype.card_prod, Nat.cast_mul, he_card]
  have hcard_prod : ((Ax.attach ×ˢ Ax.attach).card : ℝ) = (Ax.card : ℝ) ^ 2 := by
    rw [Finset.card_product, Finset.card_attach, Nat.cast_mul, sq]
  rw [hcard_prod] at hAx_pair
  have hgood_real : (goodAx.card : ℝ) ≤
      ((Finset.univ.filter fun p : {S : Finset (Fin k) // S.card = k - k / 10} ×
          {S : Finset (Fin k) // S.card = k - k / 10} ↦
        denseDiff (tupleDist k N M) (F p.1) (F p.2) < thresh).card : ℝ) := by
    exact_mod_cast hgood_le
  have hmul_dens : (ε ^ 2 / 32) * (ε / 4) ^ 2 ≤
      ((goodAx.card : ℝ) / (Ax.card : ℝ) ^ 2) * ((Ax.card : ℝ) / (sets.card : ℝ)) ^ 2 :=
    mul_le_mul hAx_pair (pow_le_pow_left₀ (by positivity) hAx_dens 2) (by positivity)
      (by positivity)
  have hAx_pos : (0 : ℝ) < (Ax.card : ℝ) := by
    by_contra h0; push Not at h0
    have : (Ax.card : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
    rw [this, zero_div] at hAx_dens; linarith
  have hcancel : ((goodAx.card : ℝ) / (Ax.card : ℝ) ^ 2) *
        ((Ax.card : ℝ) / (sets.card : ℝ)) ^ 2 =
      (goodAx.card : ℝ) / ((sets.card : ℝ) * (sets.card : ℝ)) := by
    field_simp [hAx_pos.ne', hsets_pos.ne']
  calc ε ^ 4 / 512 = (ε ^ 2 / 32) * (ε / 4) ^ 2 := by ring
    _ ≤ (goodAx.card : ℝ) / ((sets.card : ℝ) * (sets.card : ℝ)) := by rwa [hcancel] at hmul_dens
    _ ≤ ((Finset.univ.filter fun p : {S : Finset (Fin k) // S.card = k - k / 10} ×
          {S : Finset (Fin k) // S.card = k - k / 10} ↦
          denseDiff (tupleDist k N M) (F p.1) (F p.2) < thresh).card : ℝ) /
          ((sets.card : ℝ) * (sets.card : ℝ)) :=
        div_le_div_of_nonneg_right hgood_real (mul_pos hsets_pos hsets_pos).le

private lemma tupleDist_clique_in_Ax {k N M : ℕ} (hk : 20 ≤ k) {thresh : ℝ} (hthresh1 : thresh < 1)
    (Ax : Finset (Finset (Fin k)))
    (gA : (A : Finset (Fin k)) → (Aᶜ : Finset (Fin k)) → Fin N → Fin M)
    (S₀ : {S : Finset (Fin k) // S.card = k - k / 10})
    (hC_gt1 : 1 < ((cfilter (Finset.univ : Finset {S : Finset (Fin k) // S.card = k - k / 10})
      (fun S ↦ IsStrongEdge (tupleDist k N M)
        (fun S i ↦ if S.1ᶜ ∈ Ax then Sum.inl (gA S.1ᶜ ⟨i.1, by simp [i.2]⟩) else Sum.inr S)
        thresh S S₀)).card : ℝ)) :
    let F : ∀ S : {S : Finset (Fin k) // S.card = k - k / 10}, S.1 →
        ((Fin N → Fin M) ⊕ {S : Finset (Fin k) // S.card = k - k / 10}) :=
      fun S i ↦ if S.1ᶜ ∈ Ax then Sum.inl (gA S.1ᶜ ⟨i.1, by simp [i.2]⟩) else Sum.inr S
    ∀ S ∈ cfilter (Finset.univ : Finset {S : Finset (Fin k) // S.card = k - k / 10})
      (fun S ↦ IsStrongEdge (tupleDist k N M) F thresh S S₀), S.1ᶜ ∈ Ax := by
  classical
  intro F
  let C := cfilter (Finset.univ : Finset {S : Finset (Fin k) // S.card = k - k / 10})
    (fun S ↦ IsStrongEdge (tupleDist k N M) F thresh S S₀)
  have hstrong_mem : ∀ S₁ S₂ : {S : Finset (Fin k) // S.card = k - k / 10},
      S₁ ≠ S₂ → IsStrongEdge (tupleDist k N M) F thresh S₁ S₂ →
      S₁.1ᶜ ∈ Ax ∧ S₂.1ᶜ ∈ Ax := fun S₁ S₂ hne hstr ↦ by
    by_contra hnot; rw [not_and_or] at hnot
    have hdist1 : ∀ i ∈ S₁.1 ∩ S₂.1,
        ∀ h1 : i ∈ S₁.1, ∀ h2 : i ∈ S₂.1,
          tupleDist k N M (F S₁ ⟨i, h1⟩) (F S₂ ⟨i, h2⟩) = 1 := fun i _ h1 h2 ↦ by
      rcases hnot with hn1 | hn2
      · have hF1 : F S₁ ⟨i, h1⟩ = Sum.inr S₁ := by dsimp [F]; rw [ite_eq_right hn1]
        rw [hF1]
        by_cases h2m : S₂.1ᶜ ∈ Ax
        · have hF2 : F S₂ ⟨i, h2⟩ = Sum.inl (gA S₂.1ᶜ ⟨i, by simp [h2]⟩) := by
            dsimp [F]; rw [ite_eq_left h2m]
          rw [hF2, tupleDist_inr_inl]
        · have hF2 : F S₂ ⟨i, h2⟩ = Sum.inr S₂ := by dsimp [F]; rw [ite_eq_right h2m]
          rw [hF2, tupleDist_inr_inr, ite_eq_right hne]
      · have hF2 : F S₂ ⟨i, h2⟩ = Sum.inr S₂ := by dsimp [F]; rw [ite_eq_right hn2]
        rw [hF2]
        by_cases h1m : S₁.1ᶜ ∈ Ax
        · have hF1 : F S₁ ⟨i, h1⟩ = Sum.inl (gA S₁.1ᶜ ⟨i, by simp [h1]⟩) := by
            dsimp [F]; rw [ite_eq_left h1m]
          rw [hF1, tupleDist_inl_inr]
        · have hF1 : F S₁ ⟨i, h1⟩ = Sum.inr S₁ := by dsimp [F]; rw [ite_eq_right h1m]
          rw [hF1, tupleDist_inr_inr, ite_eq_right hne]
    have hdiff1 : denseDiff (tupleDist k N M) (F S₁) (F S₂) = 1 := by
      rw [denseDiff_eq]
      have hpos : (0 : ℝ) < ((S₁.1 ∩ S₂.1).card : ℝ) :=
        by exact_mod_cast (nonEmpty_sType_inter hk S₁ S₂).card_pos
      have hsum1 : ∑ i ∈ (S₁.1 ∩ S₂.1).attach,
          tupleDist k N M (F S₁ ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
            (F S₂ ⟨i.1, (Finset.mem_inter.mp i.2).2⟩) = ((S₁.1 ∩ S₂.1).card : ℝ) := by
        have h1 : ∀ i ∈ (S₁.1 ∩ S₂.1).attach,
            tupleDist k N M (F S₁ ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
              (F S₂ ⟨i.1, (Finset.mem_inter.mp i.2).2⟩) = 1 := fun i _ ↦ hdist1 i.1 i.2 _ _
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one]
      rw [hsum1, div_self hpos.ne']
    change denseDiff (tupleDist k N M) (F S₁) (F S₂) < thresh at hstr
    linarith
  have htwo : ∃ S₁ ∈ C, ∃ S₂ ∈ C, S₁ ≠ S₂ := Finset.one_lt_card.mp (by exact_mod_cast hC_gt1)
  obtain ⟨S₁, hS₁, S₂, hS₂, hne⟩ := htwo
  have hS₀_mem : S₀.1ᶜ ∈ Ax := by
    by_cases h1 : S₁ = S₀
    · exact (hstrong_mem S₂ S₀ (fun h ↦ hne (h1.trans h.symm)) (mem_cfilter.mp hS₂).2).2
    · exact (hstrong_mem S₁ S₀ h1 (mem_cfilter.mp hS₁).2).2
  intro S hS
  by_cases hSS₀ : S = S₀
  · rwa [hSS₀]
  · exact (hstrong_mem S S₀ hSS₀ (mem_cfilter.mp hS).2).1

private lemma tupleDist_C_gt_one {k : ℕ} {c₁ lam ε : ℝ} (hc₁ : 0 < c₁)
    (hlam0 : 0 ≤ lam) (hgap_c : 0 < 1 / 5 - 4 * c₁)
    (hlam1 : lam ≤ 1) (hk_gc : Nat.ceil ((1026 : ℝ) / (1 / 5 - 4 * c₁)) ≤ k)
    (hε : Real.exp (-c₁ * lam ^ 2 * (k : ℝ)) ≤ ε)
    {C_card : ℕ}
    (hC_lb : (ε ^ 4 / 512) / 2 *
      (Fintype.card {S : Finset (Fin k) // S.card = k - k / 10} : ℝ) ≤ (C_card : ℝ)) :
    1 < (C_card : ℝ) := by
  have hcho : Real.exp (2 * ((k / 10 : ℕ) : ℝ)) ≤
      (Fintype.card {S : Finset (Fin k) // S.card = k - k / 10} : ℝ) := by
    have hcard_st : Fintype.card {S : Finset (Fin k) // S.card = k - k / 10} =
        Nat.choose k (k / 10) := by
      rw [card_sType_eq k, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard_st]
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp 2 < 10 := by
      have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; nlinarith [Real.exp_pos 1]
    have hpow_le : (Real.exp 2) ^ (k / 10) ≤ (10 : ℝ) ^ (k / 10) :=
      pow_le_pow_left₀ (Real.exp_pos 2).le he2.le (k / 10)
    have h10 : ((10 : ℝ) ^ (k / 10)) ≤ (Nat.choose k (k / 10) : ℝ) := by
      exact_mod_cast choose_ge_ten_pow k
    calc Real.exp (2 * ((k / 10 : ℕ) : ℝ))
        = (Real.exp 2) ^ (k / 10) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (Nat.choose k (k / 10) : ℝ) := hpow_le.trans h10
  have hdiv_ge : (k : ℝ) / 5 - 2 ≤ 2 * ((k / 10 : ℕ) : ℝ) := by
    have hnat : k ≤ 10 * (k / 10) + 9 := by omega
    have hr : (k : ℝ) ≤ 10 * ((k / 10 : ℕ) : ℝ) + 9 := by exact_mod_cast hnat
    linarith
  have h1024 : (1024 : ℝ) < Real.exp ((1 / 5 - 4 * c₁) * (k : ℝ) - 2) := by
    have hc : (1026 : ℝ) / (1 / 5 - 4 * c₁) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk_gc)
    have h2 : (1026 : ℝ) ≤ (k : ℝ) * (1 / 5 - 4 * c₁) := (div_le_iff₀ hgap_c).mp hc
    linarith [Real.add_one_le_exp ((1 / 5 - 4 * c₁) * (k : ℝ) - 2)]
  have hν2_ge : (1 / 1024 : ℝ) * Real.exp (-4 * c₁ * (k : ℝ)) ≤ (ε ^ 4 / 512) / 2 := by
    have hlam2 : lam ^ 2 ≤ 1 := by nlinarith
    have hle_exp : -4 * c₁ * (k : ℝ) ≤ -4 * c₁ * lam ^ 2 * (k : ℝ) := by
      have h1 : 4 * c₁ * lam ^ 2 * (k : ℝ) ≤ 4 * c₁ * 1 * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam2 (by linarith))
          (Nat.cast_nonneg k)
      linarith
    have h4 : Real.exp (-4 * c₁ * (k : ℝ)) ≤ ε ^ 4 := by
      calc Real.exp (-4 * c₁ * (k : ℝ))
          ≤ Real.exp (-4 * c₁ * lam ^ 2 * (k : ℝ)) := Real.exp_le_exp.mpr hle_exp
        _ = (Real.exp (-c₁ * lam ^ 2 * (k : ℝ))) ^ 4 := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ ε ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le hε 4
    linarith
  have hcomb : Real.exp ((1 / 5 - 4 * c₁) * (k : ℝ) - 2) ≤
      Real.exp (-4 * c₁ * (k : ℝ)) * Real.exp (2 * ((k / 10 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  have hmul := mul_le_mul hν2_ge hcho (Real.exp_pos _).le (by positivity)
  linarith

private lemma tupleDist_apply_claim56 {k N M : ℕ} (hk : 20 ≤ k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε lam' thresh δ : ℝ} (hδ : 0 < δ)
    (Ax : Finset (Finset (Fin k)))
    (gA : (A : Finset (Fin k)) → (Aᶜ : Finset (Fin k)) → Fin N → Fin M)
    (hgA_dens : ∀ A ∈ Ax, ε / 4 ≤ ((consistentInputs lam' f A (gA A)).card : ℝ) / (N : ℝ) ^ k)
    (S₀ : {S : Finset (Fin k) // S.card = k - k / 10})
    (g_raw : Fin k → ((Fin N → Fin M) ⊕ {S : Finset (Fin k) // S.card = k - k / 10}))
    (C_good : Finset {S : Finset (Fin k) // S.card = k - k / 10})
    (hCg_sub : C_good ⊆ cfilter (Finset.univ : Finset {S : Finset (Fin k) // S.card = k - k / 10})
      (fun S ↦ IsStrongEdge (tupleDist k N M)
        (fun S (i : S.1) ↦ if S.1ᶜ ∈ Ax then Sum.inl (gA S.1ᶜ ⟨i.1, by simp [i.2]⟩) else Sum.inr S)
        thresh S S₀))
    (hCg_close : ∀ S ∈ C_good, denseDiffGlobal (tupleDist k N M)
      (fun i : S.1 ↦ if S.1ᶜ ∈ Ax then Sum.inl (gA S.1ᶜ ⟨i.1, by simp [i.2]⟩) else Sum.inr S)
      g_raw ≤ δ)
    (hcov : ∀ i : Fin k,
      (∃ S ∈ cfilter (Finset.univ : Finset {S : Finset (Fin k) // S.card = k - k / 10})
        (fun S ↦ IsStrongEdge (tupleDist k N M)
          (fun S (i : S.1) ↦
            if S.1ᶜ ∈ Ax then Sum.inl (gA S.1ᶜ ⟨i.1, by simp [i.2]⟩) else Sum.inr S)
          thresh S S₀), i ∈ S.1) →
      ∃ S ∈ cfilter (Finset.univ : Finset {S : Finset (Fin k) // S.card = k - k / 10})
        (fun S ↦ IsStrongEdge (tupleDist k N M)
          (fun S (i : S.1) ↦
            if S.1ᶜ ∈ Ax then Sum.inl (gA S.1ᶜ ⟨i.1, by simp [i.2]⟩) else Sum.inr S)
          thresh S S₀),
        ∃ hi : i ∈ S.1,
          g_raw i = if S.1ᶜ ∈ Ax then Sum.inl (gA S.1ᶜ ⟨i, by simp [hi]⟩) else Sum.inr S)
    (hS_in_Ax : ∀ S ∈ cfilter (Finset.univ : Finset {S : Finset (Fin k) // S.card = k - k / 10})
      (fun S ↦ IsStrongEdge (tupleDist k N M)
        (fun S (i : S.1) ↦ if S.1ᶜ ∈ Ax then Sum.inl (gA S.1ᶜ ⟨i.1, by simp [i.2]⟩) else Sum.inr S)
        thresh S S₀), S.1ᶜ ∈ Ax)
    (h56_exp : Real.exp (-δ * (k : ℝ) / 3) ≤ ε / 8)
    (g : Fin k → Fin N → Fin M) (hg_def : ∀ i : Fin k, ∀ φ, g_raw i = Sum.inl φ → g i = φ) :
    ∀ A ∈ C_good.image (fun S ↦ S.1ᶜ),
      ε / 8 ≤ ((consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ) / (N : ℝ) ^ k := by
  classical
  let F : ∀ S : {S : Finset (Fin k) // S.card = k - k / 10}, S.1 →
      ((Fin N → Fin M) ⊕ {S : Finset (Fin k) // S.card = k - k / 10}) :=
    fun S i ↦ if S.1ᶜ ∈ Ax then Sum.inl (gA S.1ᶜ ⟨i.1, by simp [i.2]⟩) else Sum.inr S
  let C := cfilter (Finset.univ : Finset {S : Finset (Fin k) // S.card = k - k / 10})
    (fun S ↦ IsStrongEdge (tupleDist k N M) F thresh S S₀)
  intro A hA_mem
  obtain ⟨S, hS_good, rfl⟩ := Finset.mem_image.mp hA_mem
  have hS_C : S ∈ C := hCg_sub hS_good
  have hS_Ax : S.1ᶜ ∈ Ax := hS_in_Ax S hS_C
  have hA_card : S.1ᶜ.card = k / 10 := by
    rw [Finset.card_compl, Fintype.card_fin, S.2]; omega
  have hclose_raw := hCg_close S hS_good
  rw [denseDiffGlobal_eq] at hclose_raw
  have hsum_eq :
      (∑ i ∈ (S.1ᶜᶜ : Finset (Fin k)).attach,
        ((Finset.univ.filter fun u : Fin N ↦ gA S.1ᶜ i u ≠ g i.1 u).card : ℝ) / (N : ℝ)) /
      ((S.1ᶜᶜ : Finset (Fin k)).card : ℝ) =
      (∑ i ∈ S.1.attach, tupleDist k N M (F S i) (g_raw i.1)) / (S.1.card : ℝ) := by
    have hcard : (S.1ᶜᶜ : Finset (Fin k)).card = S.1.card := by rw [compl_compl]
    rw [hcard]; congr 1
    refine Finset.sum_bij (fun i _ ↦ ⟨i.1,
      not_not.mp (mt Finset.mem_compl.mpr (Finset.mem_compl.mp i.2))⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
      (fun i _ ↦ ⟨⟨i.1, Finset.mem_compl.mpr fun h ↦ Finset.mem_compl.mp h i.2⟩,
        Finset.mem_attach _ _, rfl⟩) ?_
    intro i _
    have hF : F S ⟨i.1, not_not.mp (mt Finset.mem_compl.mpr (Finset.mem_compl.mp i.2))⟩ =
        Sum.inl (gA S.1ᶜ i) := by
      dsimp [F]; rw [ite_eq_left hS_Ax]
    obtain ⟨S', hS'_C, hi', hgr⟩ :=
      hcov i.1 ⟨S, hS_C, not_not.mp (mt Finset.mem_compl.mpr (Finset.mem_compl.mp i.2))⟩
    have hS'_Ax : S'.1ᶜ ∈ Ax := hS_in_Ax S' hS'_C
    have hgr_inl : g_raw i.1 = Sum.inl (g i.1) := by
      have hgr' : g_raw i.1 = Sum.inl (gA S'.1ᶜ ⟨i.1, by simp [hi']⟩) := by
        simpa [hS'_Ax] using hgr
      rw [hgr', hg_def i.1 _ hgr']
    rw [hF, hgr_inl, tupleDist_inl_inl]
  have hclose :
      (∑ i ∈ (S.1ᶜᶜ : Finset (Fin k)).attach,
        ((Finset.univ.filter fun u : Fin N ↦ gA S.1ᶜ i u ≠ g i.1 u).card : ℝ) / (N : ℝ)) /
      ((S.1ᶜᶜ : Finset (Fin k)).card : ℝ) ≤ δ := hsum_eq.symm ▸ hclose_raw
  exact claim56 (by omega) hN f hδ S.1ᶜ hA_card (gA S.1ᶜ) g hclose (hgA_dens S.1ᶜ hS_Ax) h56_exp

private lemma tupleDist_avg_goodZ {k N M : ℕ} (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε lam lam' δ : ℝ}
    (hε_pos : 0 < ε) (A_star : Finset (Finset (Fin k)))
    (hA_dens : ε ^ 4 / 2048 ≤
      (A_star.card : ℝ) / (((Finset.univ : Finset (Fin k)).powersetCard (k / 10)).card : ℝ))
    (gA : (A : Finset (Fin k)) → (Aᶜ : Finset (Fin k)) → Fin N → Fin M)
    (g : Fin k → Fin N → Fin M)
    (h56 : ∀ A ∈ A_star,
      ε / 8 ≤ ((consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ) / (N : ℝ) ^ k)
    (h57 : ∀ z : Fin k → Fin N,
      (ε / 16) * (A_star.card : ℝ) <
        ((cfilter A_star fun A ↦ z ∈ consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ) →
      approxEq (lam * (k : ℝ)) (f z) (evalDirectProduct g z)) :
    (1 / 16 : ℝ) * ε ≤
      uniformProb (fun z ↦ approxEq (lam * (k : ℝ)) (f z) (evalDirectProduct g z)) := by
  classical
  let goodZ := Finset.univ.filter fun z : Fin k → Fin N ↦
    (ε / 16) * (A_star.card : ℝ) <
      ((cfilter A_star fun A ↦ z ∈ consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ)
  let badZ := Finset.univ.filter fun z : Fin k → Fin N ↦
    ¬ (ε / 16) * (A_star.card : ℝ) <
      ((cfilter A_star fun A ↦ z ∈ consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ)
  have hA_star_pos : (0 : ℝ) < (A_star.card : ℝ) := by
    by_contra h0; push Not at h0
    have : (A_star.card : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
    rw [this, zero_div] at hA_dens
    have : (0 : ℝ) < ε ^ 4 / 2048 := by positivity
    linarith
  have hsum_swap :
      ∑ A ∈ A_star, ((consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ) =
      ∑ z : Fin k → Fin N,
        ((cfilter A_star fun A ↦ z ∈ consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ) := by
    have hnat : ∑ A ∈ A_star, (consistentInputsGlobal lam' δ f A (gA A) g).card =
        ∑ z : Fin k → Fin N,
          (cfilter A_star fun A ↦ z ∈ consistentInputsGlobal lam' δ f A (gA A) g).card := by
      have h1 : ∀ A, (consistentInputsGlobal lam' δ f A (gA A) g).card =
          ∑ z : Fin k → Fin N, if z ∈ consistentInputsGlobal lam' δ f A (gA A) g then 1 else 0 :=
        fun A ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext z; simp
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [cfilter_eq_filter, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    exact_mod_cast hnat
  have hsum_lb : (ε / 8) * (A_star.card : ℝ) * (N : ℝ) ^ k ≤
      ∑ z : Fin k → Fin N,
        ((cfilter A_star fun A ↦ z ∈ consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ) := by
    rw [← hsum_swap]
    calc (ε / 8) * (A_star.card : ℝ) * (N : ℝ) ^ k
        = ∑ _A ∈ A_star, ((ε / 8) * (N : ℝ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ A ∈ A_star, ((consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ) :=
          Finset.sum_le_sum fun A hA ↦
            (le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ k)).mp (h56 A hA)
  have hsum_ub :
      ∑ z : Fin k → Fin N,
        ((cfilter A_star fun A ↦ z ∈ consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ) ≤
      (goodZ.card : ℝ) * (A_star.card : ℝ) + (N : ℝ) ^ k * ((ε / 16) * (A_star.card : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z : Fin k → Fin N ↦ (ε / 16) * (A_star.card : ℝ) <
        ((cfilter A_star fun A ↦ z ∈ consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ))]
    refine add_le_add ?_ ?_
    · calc ∑ z ∈ goodZ,
            ((cfilter A_star fun A ↦ z ∈ consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ)
          ≤ ∑ _z ∈ goodZ, (A_star.card : ℝ) := Finset.sum_le_sum fun _ _ ↦ by
            rw [cfilter_eq_filter]; exact_mod_cast Finset.card_filter_le A_star _
        _ = (goodZ.card : ℝ) * (A_star.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    · calc ∑ z ∈ badZ,
            ((cfilter A_star fun A ↦ z ∈ consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ)
          ≤ ∑ _z ∈ badZ, ((ε / 16) * (A_star.card : ℝ)) :=
            Finset.sum_le_sum fun z hz ↦ not_lt.mp (Finset.mem_filter.mp hz).2
        _ = (badZ.card : ℝ) * ((ε / 16) * (A_star.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) ^ k * ((ε / 16) * (A_star.card : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : badZ.card ≤ Fintype.card (Fin k → Fin N) := Finset.card_le_univ _
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle; exact_mod_cast hle
  have hgoodZ_ge : (ε / 16) * (N : ℝ) ^ k * (A_star.card : ℝ) ≤
      (goodZ.card : ℝ) * (A_star.card : ℝ) := by linarith
  have hgoodZ_prob : (1 / 16 : ℝ) * ε ≤ (goodZ.card : ℝ) / (N : ℝ) ^ k := by
    have h1 := le_of_mul_le_mul_right hgoodZ_ge hA_star_pos
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsub_app : goodZ ⊆ Finset.univ.filter fun z : Fin k → Fin N ↦
      approxEq (lam * (k : ℝ)) (f z) (evalDirectProduct g z) :=
    fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h57 z (Finset.mem_filter.mp hz).2⟩
  have hprob_le : (goodZ.card : ℝ) / (N : ℝ) ^ k ≤
      uniformProb (fun z ↦ approxEq (lam * (k : ℝ)) (f z) (evalDirectProduct g z)) := by
    rw [uniformProb_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_app)
      (by positivity)
  exact hgoodZ_prob.trans hprob_le

/-- Main Theorem (Theorem 1, uniform in `N, M > 0`): there exist absolute constants `c₁, c₂ > 0`
such that for all `lam > 0`, for sufficiently large `k`, any `f : (Fin k → Fin N) → (Fin k → Fin M)`
passing Test 1 with probability `ε ≥ exp (-c₁ * lam^2 * k)` is `(c₂ * ε, lam)`-close to a
direct product function. -/
theorem theorem1_uniform :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ lam > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ N M : ℕ, 0 < N → 0 < M →
        ∀ f : (Fin k → Fin N) → (Fin k → Fin M),
          let ε := alphaZ (k / 10) f
          Real.exp (-c₁ * lam ^ 2 * (k : ℝ)) ≤ ε →
          ∃ g : Fin k → Fin N → Fin M,
            c₂ * ε ≤
              uniformProb (fun x ↦ approxEq (lam * (k : ℝ)) (f x) (evalDirectProduct g x)) := by
  classical
  obtain ⟨δ₄₀, hδ₄₀, hclaim40⟩ := claim40
  refine ⟨min (1 / 10 ^ 17) (δ₄₀ / 60000), 1 / 16, by positivity, by norm_num, fun lam hlam ↦ ?_⟩
  let c₁ : ℝ := min (1 / 10 ^ 17) (δ₄₀ / 60000)
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_17 : c₁ ≤ 1 / 10 ^ 17 := min_le_left _ _
  have hc₁_40 : c₁ ≤ δ₄₀ / 60000 := min_le_right _ _
  by_cases hlam_ge : 1 ≤ lam
  · refine ⟨1, fun k _hk N M hN hM f _ ↦ ?_⟩
    let g : Fin k → Fin N → Fin M := fun _ _ ↦ ⟨0, hM⟩
    refine ⟨g, ?_⟩
    have hprob1 :
        uniformProb (fun x ↦ approxEq (lam * (k : ℝ)) (f x) (evalDirectProduct g x)) = 1 := by
      rw [uniformProb_eq]
      have hall : (Finset.univ.filter fun x : Fin k → Fin N ↦
          approxEq (lam * (k : ℝ)) (f x) (evalDirectProduct g x)) = Finset.univ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, approxEq_iff']
        have hc : ((Finset.univ.filter fun i : Fin k ↦ f x i ≠ evalDirectProduct g x i).card : ℝ) ≤
            (k : ℝ) := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
        exact hc.trans (le_mul_of_one_le_left (Nat.cast_nonneg k) hlam_ge)
      rw [hall, Finset.card_univ, div_self]; rw [Fintype.card_fun, Fintype.card_fin]; positivity
    rw [hprob1]
    have hε_le : alphaZ (k / 10) f ≤ 1 := alphaZ_le_one hN (by omega : 2 * (k / 10) ≤ k) f
    linarith
  · push Not at hlam_ge
    let lam' : ℝ := lam / 60000; have hlam' : 0 < lam' := by positivity
    let thresh : ℝ := 61 * lam'
    have hthresh_mem : thresh ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, by dsimp [thresh, lam']; linarith⟩
    obtain ⟨k₀_40, hk40⟩ := hclaim40 lam' hlam'
    obtain ⟨k₀_48, hk48⟩ := theorem48_with_clique thresh hthresh_mem
    have hc₁_lam : c₁ * lam ^ 2 ≤ (1 / 10 ^ 17) * lam := by
      have h1 : c₁ * lam ^ 2 ≤ c₁ * lam := mul_le_mul_of_nonneg_left (by nlinarith) hc₁_pos.le
      have h2 : c₁ * lam ≤ (1 / 10 ^ 17) * lam := mul_le_mul_of_nonneg_right hc₁_17 hlam.le
      linarith
    let gap48 : ℝ := thresh ^ 2 / 3 - 4 * c₁ * lam ^ 2
    have hgap48 : 0 < gap48 := by
      have h1 : c₁ * lam ^ 2 ≤ (1 / 10 ^ 17) * lam ^ 2 :=
        mul_le_mul_of_nonneg_right hc₁_17 (sq_nonneg lam)
      have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
      dsimp [gap48, thresh, lam']; nlinarith
    let gap_c : ℝ := 1 / 5 - 4 * c₁
    have hgap_c : 0 < gap_c := by dsimp [gap_c]; linarith [hc₁_17]
    let δ : ℝ := 300 * thresh; have hδ_pos : 0 < δ := by positivity
    let gap56 : ℝ := δ / 3 - c₁ * lam ^ 2
    have hgap56 : 0 < gap56 := by dsimp [gap56, δ, thresh, lam']; nlinarith
    let gap57 : ℝ := (9 / 40 : ℝ) * δ - 5 * c₁ * lam ^ 2
    have hgap57 : 0 < gap57 := by dsimp [gap57, δ, thresh, lam']; nlinarith
    let k₀ : ℕ := max 20 (max k₀_40 (max k₀_48 (max (Nat.ceil (512 / gap48))
      (max (Nat.ceil ((1026 : ℝ) / gap_c))
        (max (Nat.ceil (8 / gap56)) (Nat.ceil (32768 / gap57)))))))
    refine ⟨k₀, fun k hk N M hN hM f hε ↦ ?_⟩
    have hk20 : 20 ≤ k := le_trans (le_max_left _ _) hk
    have hk_40 : k₀_40 ≤ k := by omega
    have hk_48 : k₀_48 ≤ k := by omega
    have hk_g48 : Nat.ceil (512 / gap48) ≤ k := by omega
    have hk_gc : Nat.ceil ((1026 : ℝ) / gap_c) ≤ k := by omega
    have hk_g56 : Nat.ceil (8 / gap56) ≤ k := by omega
    have hk_g57 : Nat.ceil (32768 / gap57) ≤ k := by omega
    let ε : ℝ := alphaZ (k / 10) f
    have hε_pos : 0 < ε := lt_of_lt_of_le (Real.exp_pos _) hε
    have hε40 : Real.exp (-δ₄₀ * lam' * (k : ℝ)) ≤ ε := by
      have h1 : c₁ * lam ^ 2 ≤ c₁ * lam := mul_le_mul_of_nonneg_left (by nlinarith) hc₁_pos.le
      have h2 : c₁ * lam ≤ (δ₄₀ / 60000) * lam := mul_le_mul_of_nonneg_right hc₁_40 hlam.le
      have h3 : -δ₄₀ * lam' * (k : ℝ) ≤ -c₁ * lam ^ 2 * (k : ℝ) := by
        dsimp [lam']; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact (Real.exp_le_exp.mpr h3).trans hε
    obtain ⟨x, gA_dep, hAx_dens, hgA_dens, hAx_pair⟩ := hk40 k hk_40 N M hN hM f hε40
    let Ax := goodTupleSets (k / 10) f ε (lam' / 1600) x
    have hAx_card : ∀ A ∈ Ax, A.card = k / 10 :=
      fun A hA ↦ ((mem_goodTupleSets _ _ _ _ _ _).mp hA).1
    let gA : (A : Finset (Fin k)) → (Aᶜ : Finset (Fin k)) → Fin N → Fin M :=
      fun A i ↦ if h : A ∈ Ax then gA_dep A h i else fun _ ↦ ⟨0, hM⟩
    have hgA_eq : ∀ A (hA : A ∈ Ax), gA A = gA_dep A hA := fun A hA ↦ by
      funext i u; dsimp [gA]; rw [dite_eq_left hA]
    have hgA_dens' : ∀ A ∈ Ax, ε / 4 ≤
      ((consistentInputs lam' f A (gA A)).card : ℝ) / (N : ℝ) ^ k :=
      fun A hA ↦ by rw [hgA_eq A hA]; exact hgA_dens A hA
    have hAx_pair' : ε ^ 2 / 32 ≤
        ((cfilter (Ax.attach ×ˢ Ax.attach) fun p : {A // A ∈ Ax} × {A // A ∈ Ax} ↦
          ConsistentProductFuns lam' p.1.1 p.2.1 (gA p.1.1) (gA p.2.1)).card : ℝ) /
        ((Ax.attach ×ˢ Ax.attach).card : ℝ) := by
      refine hAx_pair.trans_eq ?_
      congr 2; simp only [cfilter_eq_filter]; congr 1; ext p; simp [hgA_eq]
    let SType := {S : Finset (Fin k) // S.card = k - k / 10}
    let α := (Fin N → Fin M) ⊕ SType
    have hnonempty : Nonempty α := ⟨Sum.inl (fun _ ↦ ⟨0, hM⟩)⟩
    obtain ⟨hd_nn, hd_le, hd_symm, hd_tri⟩ := metric_tupleDist_props (k := k) (N := N) (M := M)
    let F : ∀ S : SType, S.1 → α :=
      fun S i ↦ if S.1ᶜ ∈ Ax then Sum.inl (gA S.1ᶜ ⟨i.1, by simp [i.2]⟩) else Sum.inr S
    let ν : ℝ := ε ^ 4 / 512
    have hν_lb : Real.exp (-thresh ^ 2 * (k : ℝ) / 3) < ν := by
      have h1 : (512 : ℝ) < Real.exp (gap48 * (k : ℝ)) := by
        have hc : 512 / gap48 ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk_g48)
        linarith [(div_le_iff₀ hgap48).mp hc, Real.add_one_le_exp (gap48 * (k : ℝ))]
      have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-thresh ^ 2 * (k : ℝ) / 3))
      have hcomb : Real.exp (gap48 * (k : ℝ)) * Real.exp (-thresh ^ 2 * (k : ℝ) / 3) =
          (Real.exp (-c₁ * lam ^ 2 * (k : ℝ))) ^ 4 := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; dsimp [gap48]; ring
      rw [hcomb] at h2
      have hpow4 : (Real.exp (-c₁ * lam ^ 2 * (k : ℝ))) ^ 4 ≤ ε ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hε 4
      dsimp [ν]; linarith
    have hagree : ν ≤ denseAgree (tupleDist k N M) F thresh :=
      tupleDist_agree_lb hk20 (by dsimp [thresh]; linarith) Ax hAx_card gA hAx_dens
        hAx_pair' hε_pos
    obtain ⟨S₀, g_raw, C_good, hC_lb, hCg_sub, hCg_close, hCg_lb, hcov⟩ :=
      hk48 k hk_48 (tupleDist k N M) hd_nn hd_le hd_symm hd_tri F ν hν_lb hagree
    let C := cfilter (Finset.univ : Finset SType)
      (fun S ↦ IsStrongEdge (tupleDist k N M) F thresh S S₀)
    have hC_gt1 : 1 < (C.card : ℝ) :=
      tupleDist_C_gt_one hc₁_pos hlam.le hgap_c hlam_ge.le hk_gc hε hC_lb
    have hS_in_Ax : ∀ S ∈ C, S.1ᶜ ∈ Ax :=
      tupleDist_clique_in_Ax hk20 hthresh_mem.2 Ax gA S₀ hC_gt1
    let g : Fin k → Fin N → Fin M := fun i ↦ match g_raw i with
      | Sum.inl φ => φ
      | Sum.inr _ => fun _ ↦ ⟨0, hM⟩
    let A_star : Finset (Finset (Fin k)) := C_good.image (fun S ↦ S.1ᶜ)
    have hA_star_card : A_star.card = C_good.card :=
      Finset.card_image_of_injective C_good (fun S₁ S₂ h ↦ Subtype.ext (compl_inj_iff.mp h))
    have hA_star_dens : ε ^ 4 / 2048 ≤
        (A_star.card : ℝ) / (((Finset.univ : Finset (Fin k)).powersetCard (k / 10)).card : ℝ) := by
      have hsets_pos : (0 : ℝ) <
          (((Finset.univ : Finset (Fin k)).powersetCard (k / 10)).card : ℝ) := by
        have hle : k / 10 ≤ (Finset.univ : Finset (Fin k)).card := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq hle
        exact_mod_cast Finset.card_pos.mpr ⟨A, Finset.mem_powersetCard.mpr hA⟩
      have hst_eq : ((Finset.univ : Finset (Fin k)).powersetCard (k / 10)).card =
          Fintype.card SType := (card_sType_eq k).symm
      have hst_pos : (0 : ℝ) < (Fintype.card SType : ℝ) := by exact_mod_cast hst_eq ▸ hsets_pos
      rw [hA_star_card, hst_eq, le_div_iff₀ hst_pos]
      calc ε ^ 4 / 2048 * (Fintype.card SType : ℝ)
          = ν / 4 * (Fintype.card SType : ℝ) := by dsimp [ν]; ring
        _ ≤ (C_good.card : ℝ) := hCg_lb
    have h56_exp : Real.exp (-δ * (k : ℝ) / 3) ≤ ε / 8 := by
      have hc : 8 / gap56 ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk_g56)
      have hgap : (8 : ℝ) ≤ Real.exp (gap56 * (k : ℝ)) := by
        linarith [(div_le_iff₀ hgap56).mp hc, Real.add_one_le_exp (gap56 * (k : ℝ))]
      have hmul := mul_le_mul_of_nonneg_right hgap (Real.exp_pos (-δ * (k : ℝ) / 3)).le
      have hcomb : Real.exp (gap56 * (k : ℝ)) * Real.exp (-δ * (k : ℝ) / 3) =
          Real.exp (-c₁ * lam ^ 2 * (k : ℝ)) := by rw [← Real.exp_add]; congr 1; dsimp [gap56]; ring
      have hε' : Real.exp (-c₁ * lam ^ 2 * (k : ℝ)) ≤ ε := hε
      rw [hcomb] at hmul; linarith
    have h56 : ∀ A ∈ A_star, ε / 8 ≤ ((consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ) /
        (N : ℝ) ^ k :=
      tupleDist_apply_claim56 hk20 hN f hδ_pos Ax gA hgA_dens' S₀ g_raw C_good hCg_sub hCg_close
        hcov hS_in_Ax h56_exp g (fun i φ h ↦ by simp [g, h])
    have h57_exp : Real.exp (-(9 / 40 : ℝ) * δ * (k : ℝ)) ≤ (ε / 16) * (ε ^ 4 / 2048) := by
      have hc : 32768 / gap57 ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk_g57)
      have hgap : (32768 : ℝ) ≤ Real.exp (gap57 * (k : ℝ)) := by
        linarith [(div_le_iff₀ hgap57).mp hc, Real.add_one_le_exp (gap57 * (k : ℝ))]
      have hmul := mul_le_mul_of_nonneg_right hgap (Real.exp_pos (-(9 / 40 : ℝ) * δ * (k : ℝ))).le
      have hcomb : Real.exp (gap57 * (k : ℝ)) * Real.exp (-(9 / 40 : ℝ) * δ * (k : ℝ)) =
          (Real.exp (-c₁ * lam ^ 2 * (k : ℝ))) ^ 5 := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; dsimp [gap57]; ring
      rw [hcomb] at hmul
      have hpow5 : (Real.exp (-c₁ * lam ^ 2 * (k : ℝ))) ^ 5 ≤ ε ^ 5 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hε 5
      nlinarith
    have hA_star_card_each : ∀ A ∈ A_star, A.card = k / 10 := by
      intro A hA_mem; obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hA_mem
      rw [Finset.card_compl, Fintype.card_fin, S.2]; omega
    have hlam_le : 20 * lam' ≤ δ / 4 := by dsimp [δ, thresh]; linarith
    have h57 : ∀ z : Fin k → Fin N,
        (ε / 16) * (A_star.card : ℝ) <
          ((cfilter A_star fun A ↦ z ∈ consistentInputsGlobal lam' δ f A (gA A) g).card : ℝ) →
        approxEq (lam * (k : ℝ)) (f z) (evalDirectProduct g z) := by
      intro z hz
      have h3 := claim57 (by omega) f hlam'.le hlam_le A_star hA_star_card_each
        hA_star_dens gA g z hz h57_exp
      rw [approxEq_iff'] at h3 ⊢
      have hle_lam : 3 * δ * (k : ℝ) ≤ lam * (k : ℝ) := by
        have h3δ : 3 * δ ≤ lam := by dsimp [δ, thresh, lam']; linarith
        exact mul_le_mul_of_nonneg_right h3δ (Nat.cast_nonneg k)
      exact h3.trans hle_lam
    exact ⟨g, tupleDist_avg_goodZ hN f hε_pos A_star hA_star_dens gA g h56 h57⟩

/-- Main Theorem (Theorem 1): for any finite alphabets `Fin N, Fin M` (`1 < N, 1 < M`),
there exist `c₁, c₂ > 0` such that for all `lam > 0` and sufficiently large `k`, if
`alphaZ (k / 10) f` is at least `exp (-c₁ * lam^2 * k)`, then `f` is `(c₂ * ε, lam)`-close to a
direct product function. -/
theorem theorem1 :
    ∀ N M : ℕ, 1 < N → 1 < M →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ lam > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀,
          ∀ f : (Fin k → Fin N) → (Fin k → Fin M),
            let ε := alphaZ (k / 10) f
            Real.exp (-c₁ * lam ^ 2 * (k : ℝ)) ≤ ε →
            ∃ g : Fin k → Fin N → Fin M,
              IsEpsDeltaClose (c₂ * ε) lam f (evalDirectProduct g) := by
  intro N M hN hM
  obtain ⟨c₁, c₂, hc₁, hc₂, hthm⟩ := theorem1_uniform
  refine ⟨c₁, c₂, hc₁, hc₂, fun lam hlam ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hthm lam hlam
  refine ⟨k₀, fun k hk f hε ↦ ?_⟩
  obtain ⟨g, hg⟩ := hk₀ k hk N M (by omega) (by omega) f hε
  exact ⟨g, (isEpsDeltaClose_iff _ _ _ _).mpr hg⟩

end Papers.lipics_ccc_2017_29

end
