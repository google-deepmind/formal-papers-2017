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

public import Papers.lipics_ccc_2017_29.Claim14RHC
public import Papers.lipics_ccc_2017_29.Concentration
public import Papers.lipics_ccc_2017_29.Defs
public import Papers.lipics_ccc_2017_29.DenseAgreement
public import Papers.lipics_ccc_2017_29.Examples
public import Papers.lipics_ccc_2017_29.GlobalSets
public import Papers.lipics_ccc_2017_29.GlobalSetsMain
public import Papers.lipics_ccc_2017_29.GlobalTuples
public import Papers.lipics_ccc_2017_29.LocalAgreement
public import Papers.lipics_ccc_2017_29.LocalAveraging
public import Papers.lipics_ccc_2017_29.LocalConsistency
public import Papers.lipics_ccc_2017_29.LowerBounds
public import Papers.lipics_ccc_2017_29.RestrictedCoupling
public import Papers.lipics_ccc_2017_29.RestrictedStructure
public import Papers.lipics_ccc_2017_29.ReverseHypercontractivity
public import Papers.lipics_ccc_2017_29.SetLowerBounds
public import Papers.lipics_ccc_2017_29.SubsetConcentration
public import Papers.lipics_ccc_2017_29.TupleConsistency

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponentially Small Soundness for the Direct Product Z-Test (`lipics-ccc-2017-29`)

Umbrella module re-exporting the full Lean 4 formalization of:
Irit Dinur and Inbal Livni Navon, *Exponentially Small Soundness for the Direct Product Z-Test*,
LIPIcs CCC 2017, DOI `10.4230/LIPIcs.CCC.2017.29`, verified strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

Also records non-vacuity witnesses (`nonvacuity_tuple_direct_product`,
`nonvacuity_set_direct_product`, `nonvacuity_dense_agreement`) verifying that all main theorem
hypotheses (`theorem1`, `theorem5`, `theorem21`, `theorem48`, `lemma37`, `claim40`, `claim59`,
`claim60`) are jointly satisfiable on nontrivial finite domains.

## Main results

- **Section 1 & 5 (Main Global Structure for Tuples)**: `theorem1_uniform`, `theorem1`.
- **Section 1 & 4 (Global Structure for Sets)**: `theorem5`, `lemma37`.
- **Section 1 & 3 (Restricted Global Structure)**: `theorem21_with_exponential_error`, `theorem21`,
  `corollary24`, `lemma26`, `lemma27`, `lemma28`, `lemma29`.
- **Section 5.2 & 5.3 (Tuple Consistency & Dense Agreement)**: `claim40`, `claim41`, `claim43`,
  `claim44`, `claim45`, `theorem48_with_clique`, `theorem48`, `claim50`, `claim51`, `claim53`,
  `claim56`, `claim57`.
- **Section 6 & 1 (Lower Bounds & Examples)**: `claim59`, `claim60`,
  `example2_random_function_expected_alphaZ`, `example3_noisy_direct_product`,
  `example4_localized_dp_alphaV_lower`.
- **Appendix A & B**: `two_set_reverse_hypercontractivity`, `claim14`, `corollary15`, `claim16`,
  `claim11_upper`, `claim11_lower`, `claim52`, `claim54`, `claim63`, `claim64`.
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

/-! ### Non-Vacuity Witnesses for Main Theorem Hypotheses -/

private lemma mem_disjointPairs' {k t₁ t₂ : ℕ} {p : Finset (Fin k) × Finset (Fin k)} :
    p ∈ disjointPairs k t₁ t₂ ↔ p.1.card = t₁ ∧ p.2.card = t₂ ∧ Disjoint p.1 p.2 := by
  change p ∈ ((Finset.univ : Finset (Fin k)).powersetCard t₁ ×ˢ
    (Finset.univ : Finset (Fin k)).powersetCard t₂).filter (fun q ↦ Disjoint q.1 q.2) ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  tauto

/-- Non-vacuity witness for `theorem1`, `theorem1_uniform`, and `theorem21`:
for nontrivial alphabets (`N = 2, M = 2`) and any `k ≥ 10`, the constant direct product function
passes Test 1 (`alphaZ`) and Test 2 (`alphaV`) with probability `1`. -/
theorem nonvacuity_tuple_direct_product (k : ℕ) (hk : 10 ≤ k) :
    let f : (Fin k → Fin 2) → (Fin k → Fin 2) := fun _ _ ↦ 0
    alphaZ (k / 10) f = 1 ∧ alphaV (k / 10) f = 1 := by
  classical
  dsimp only
  have ht : k / 10 ≤ k := Nat.div_le_self k 10
  have h2t : k / 10 + k / 10 ≤ k := by omega
  have hsets_pos : (0 : ℝ) < (((Finset.univ : Finset (Fin k)).powersetCard (k / 10)).card : ℝ) :=
    by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
       exact_mod_cast Nat.choose_pos ht
  have hpairs_pos : (0 : ℝ) < ((disjointPairs k (k / 10) (k / 10)).card : ℝ) := by
    let A : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 < k / 10
    let B : Finset (Fin k) :=
      Finset.univ.filter fun i : Fin k ↦ k / 10 ≤ i.1 ∧ i.1 < 2 * (k / 10)
    have hA : A.card = k / 10 := by
      have e : A ≃ Fin (k / 10) :=
        { toFun := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
          invFun := fun j ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
    have hB : B.card = k / 10 := by
      have e : B ≃ Fin (k / 10) :=
        { toFun := fun i ↦ ⟨i.1.1 - k / 10, by
            have := (Finset.mem_filter.mp i.2).2; omega⟩
          invFun := fun j ↦ ⟨⟨k / 10 + j.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _,
              by simpa only [Nat.two_mul] using Nat.add_lt_add_left j.2 (k / 10)⟩⟩
          left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (by
            have := (Finset.mem_filter.mp hi).2; simp only; omega))
          right_inv := fun j ↦ Fin.ext (by simp) }
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro i hiA hiB
      have h1 := (Finset.mem_filter.mp hiA).2
      have h2 := (Finset.mem_filter.mp hiB).2
      omega
    exact_mod_cast Finset.card_pos.mpr ⟨(A, B), mem_disjointPairs'.mpr ⟨hA, hB, hdisj⟩⟩
  have hconst_V : alphaV (k / 10) (fun (_ : Fin k → Fin 2) (_ : Fin k) ↦ (0 : Fin 2)) = 1 := by
    rw [alphaV_eq]
    have hterm : ∀ A ∈ (Finset.univ : Finset (Fin k)).powersetCard (k / 10),
        ((∑ _r : A → Fin 2,
          ((Finset.univ : Finset (((Aᶜ : Finset (Fin k)) → Fin 2) ×
              ((Aᶜ : Finset (Fin k)) → Fin 2))).filter
            (fun _ ↦ (restrictTuple A fun _ ↦ (0 : Fin 2)) =
              restrictTuple A fun _ ↦ (0 : Fin 2))).card : ℕ) : ℝ) /
          ((2 : ℝ) ^ (k / 10) * (2 : ℝ) ^ (k - k / 10) * (2 : ℝ) ^ (k - k / 10)) = 1 := by
      intro A hAmem
      have hAc : A.card = k / 10 := (Finset.mem_powersetCard.mp hAmem).2
      simp only [Finset.filter_true, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hAc, Finset.sum_const, smul_eq_mul]
      push_cast
      rw [show (2 : ℝ) ^ (k / 10) * ((2 : ℝ) ^ (k - k / 10) * (2 : ℝ) ^ (k - k / 10)) =
        (2 : ℝ) ^ (k / 10) * (2 : ℝ) ^ (k - k / 10) * (2 : ℝ) ^ (k - k / 10) by ring]
      exact div_self (by positivity)
    rw [Finset.sum_congr rfl fun A hA ↦ by simpa using hterm A hA, Finset.sum_const, nsmul_eq_mul,
      mul_one, div_self hsets_pos.ne']
  have hconst_Z : alphaZ (k / 10) (fun (_ : Fin k → Fin 2) (_ : Fin k) ↦ (0 : Fin 2)) = 1 := by
    change alphaZTwo (k / 10) (k / 10) (fun (_ : Fin k → Fin 2) (_ : Fin k) ↦ (0 : Fin 2)) = 1
    rw [alphaZTwo_eq]
    have hterm : ∀ p ∈ disjointPairs k (k / 10) (k / 10),
        uniformAvg (fun x : Fin k → Fin 2 ↦
          zTestPassGivenABX p.1 p.2 (fun (_ : Fin k → Fin 2) (_ : Fin k) ↦ (0 : Fin 2)) x) = 1 := by
      intro p _
      have hz : ∀ x : Fin k → Fin 2,
          zTestPassGivenABX p.1 p.2 (fun _ _ ↦ (0 : Fin 2)) x = 1 := fun x ↦ by
        rw [zTestPassGivenABX_eq]
        simp only [↓reduceIte, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
          Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Finset.sum_const, smul_eq_mul]
        push_cast; exact div_self (by positivity)
      rw [uniformAvg_eq_div_univ]
      simp only [hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [div_self]; rw [Fintype.card_fun, Fintype.card_fin]; positivity
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_self hpairs_pos.ne']
  exact ⟨hconst_Z, hconst_V⟩

/-- Non-vacuity witness for `theorem5` and `lemma37`: for `10 ≤ k ≤ N`, the constant set function
`f(S)_a = 0` passes Test 3 / Test 4 (`alphaZSet (k / 10)`) with probability `1`. -/
theorem nonvacuity_set_direct_product {N k : ℕ} (hk : 10 ≤ k) (hkN : k ≤ N) :
    alphaZSet (k / 10) (Nat.div_le_self k 10) (fun (_ : KSubset N k) _ ↦ (0 : Fin 2)) = 1 := by
  have ht : k / 10 ≤ k := Nat.div_le_self k 10
  rw [alphaZSet_eq]
  have hw_pos : (0 : ℝ) < (((Finset.univ : Finset (Fin N)).powersetCard (k / 10)).card : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.choose_pos (ht.trans hkN)
  dsimp only
  refine (div_eq_one_iff_eq hw_pos.ne').mpr ?_
  calc ∑ W ∈ ((Finset.univ : Finset (Fin N)).powersetCard (k / 10)).attach,
        (∑ X ∈ (W.1ᶜ.powersetCard (k - k / 10)).attach,
          zSetPassGivenWX ht (fun (_ : KSubset N k) _ ↦ (0 : Fin 2)) W.1 X.1
            (Finset.mem_powersetCard.mp W.2).2 (Finset.mem_powersetCard.mp X.2).2
            (Finset.disjoint_left.mpr fun _ ha ↦
              Finset.mem_compl.mp ((Finset.mem_powersetCard.mp X.2).1 ha))) /
          ((W.1ᶜ.powersetCard (k - k / 10)).card : ℝ)
      = ∑ _W ∈ ((Finset.univ : Finset (Fin N)).powersetCard (k / 10)).attach, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun W _ ↦ ?_
        have hW : W.1.card = k / 10 := (Finset.mem_powersetCard.mp W.2).2
        have hx_pos : (0 : ℝ) < ((W.1ᶜ.powersetCard (k - k / 10)).card : ℝ) := by
          rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hW]
          exact_mod_cast Nat.choose_pos (by omega : k - k / 10 ≤ N - k / 10)
        refine (div_eq_one_iff_eq hx_pos.ne').mpr ?_
        calc ∑ X ∈ (W.1ᶜ.powersetCard (k - k / 10)).attach,
              zSetPassGivenWX ht (fun (_ : KSubset N k) _ ↦ (0 : Fin 2)) W.1 X.1 hW
                (Finset.mem_powersetCard.mp X.2).2
                (Finset.disjoint_left.mpr fun _ ha ↦
                  Finset.mem_compl.mp ((Finset.mem_powersetCard.mp X.2).1 ha))
            = ∑ _X ∈ (W.1ᶜ.powersetCard (k - k / 10)).attach, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun X _ ↦ ?_
              have hX : X.1.card = k - k / 10 := (Finset.mem_powersetCard.mp X.2).2
              have hXW : Disjoint X.1 W.1 :=
                Finset.disjoint_left.mpr fun _ ha ↦
                  Finset.mem_compl.mp ((Finset.mem_powersetCard.mp X.2).1 ha)
              rw [zSetPassGivenWX_eq]
              dsimp only
              refine (div_eq_one_iff_eq hx_pos.ne').mpr ?_
              calc ∑ Y ∈ (W.1ᶜ.powersetCard (k - k / 10)).attach,
                    cite (setAgreeOnW ht (fun (_ : KSubset N k) _ ↦ (0 : Fin 2)) W.1 X.1 Y.1 hW
                        hX (Finset.mem_powersetCard.mp Y.2).2 hXW
                        (Finset.disjoint_left.mpr fun _ ha ↦
                          Finset.mem_compl.mp ((Finset.mem_powersetCard.mp Y.2).1 ha)))
                      (((cfilter (Y.1ᶜ.powersetCard (k / 10)).attach
                        fun V : {S // S ∈ Y.1ᶜ.powersetCard (k / 10)} ↦
                          setAgreeOnY ht (fun (_ : KSubset N k) _ ↦ (0 : Fin 2)) W.1 Y.1 V.1 hW
                            (Finset.mem_powersetCard.mp Y.2).2
                            (Finset.mem_powersetCard.mp V.2).2
                            (Finset.disjoint_left.mpr fun _ ha ↦
                              Finset.mem_compl.mp ((Finset.mem_powersetCard.mp Y.2).1 ha))
                            (Finset.disjoint_right.mpr fun _ ha ↦
                              Finset.mem_compl.mp ((Finset.mem_powersetCard.mp V.2).1 ha))).card :
                        ℝ) / ((Y.1ᶜ.powersetCard (k / 10)).card : ℝ))
                      0
                  = ∑ _Y ∈ (W.1ᶜ.powersetCard (k - k / 10)).attach, (1 : ℝ) := by
                    refine Finset.sum_congr rfl fun Y _ ↦ ?_
                    have hY : Y.1.card = k - k / 10 := (Finset.mem_powersetCard.mp Y.2).2
                    have hYW : Disjoint Y.1 W.1 :=
                      Finset.disjoint_left.mpr fun _ ha ↦
                        Finset.mem_compl.mp ((Finset.mem_powersetCard.mp Y.2).1 ha)
                    have hagW : setAgreeOnW ht (fun (_ : KSubset N k) _ ↦ (0 : Fin 2)) W.1 X.1
                        Y.1 hW hX hY hXW hYW :=
                      (setAgreeOnW_iff _ _ _ _ _ _ _ _ _ _).mpr fun _ _ ↦ rfl
                    classical
                    rw [cite_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd hagW h]
                    have hv_pos : (0 : ℝ) < ((Y.1ᶜ.powersetCard (k / 10)).card : ℝ) := by
                      rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hY]
                      exact_mod_cast Nat.choose_pos (by omega : k / 10 ≤ N - (k - k / 10))
                    have hcfilt : (cfilter (Y.1ᶜ.powersetCard (k / 10)).attach
                        fun V : {S // S ∈ Y.1ᶜ.powersetCard (k / 10)} ↦
                          setAgreeOnY ht (fun (_ : KSubset N k) _ ↦ (0 : Fin 2)) W.1 Y.1 V.1 hW hY
                            (Finset.mem_powersetCard.mp V.2).2 hYW
                            (Finset.disjoint_right.mpr fun _ ha ↦
                              Finset.mem_compl.mp ((Finset.mem_powersetCard.mp V.2).1 ha))) =
                        (Y.1ᶜ.powersetCard (k / 10)).attach := by
                      ext V; simp only [mem_cfilter, Finset.mem_attach, true_and, iff_true]
                      exact (setAgreeOnY_iff _ _ _ _ _ _ _ _ _ _).mpr fun _ _ ↦ rfl
                    rw [hcfilt, Finset.card_attach, div_self hv_pos.ne']
                _ = ((W.1ᶜ.powersetCard (k - k / 10)).card : ℝ) := by simp
          _ = ((W.1ᶜ.powersetCard (k - k / 10)).card : ℝ) := by simp
    _ = (((Finset.univ : Finset (Fin N)).powersetCard (k / 10)).card : ℝ) := by simp

/-- Non-vacuity witness for `theorem48`, `theorem48_with_clique`, `claim50`, `claim51`, and
`claim53`: for any `k` and `thresh > 0`, the constant family of local functions on `Fin 2` with
indicator distance has `denseAgree = 1`. -/
theorem nonvacuity_dense_agreement (k : ℕ) {thresh : ℝ} (hthresh : 0 < thresh) :
    denseAgree (fun a b : Fin 2 ↦ if a = b then (0 : ℝ) else 1)
      (fun (_ : {S : Finset (Fin k) // S.card = k - k / 10}) _ ↦ (0 : Fin 2)) thresh = 1 := by
  classical
  rw [denseAgree_eq, uniformProb_eq]
  have hpos : 0 < Fintype.card ({S : Finset (Fin k) // S.card = k - k / 10} ×
      {S : Finset (Fin k) // S.card = k - k / 10}) := by
    have hle : k - k / 10 ≤ (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq hle
    exact Fintype.card_pos_iff.mpr ⟨(⟨S, hS.2⟩, ⟨S, hS.2⟩)⟩
  have hall : (Finset.univ.filter fun p : {S : Finset (Fin k) // S.card = k - k / 10} ×
        {S : Finset (Fin k) // S.card = k - k / 10} ↦
      denseDiff (fun a b : Fin 2 ↦ if a = b then (0 : ℝ) else 1)
        (fun _ : p.1.1 ↦ (0 : Fin 2)) (fun _ : p.2.1 ↦ (0 : Fin 2)) < thresh) =
      Finset.univ := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, denseDiff_eq]
    simpa [zero_div] using hthresh
  rw [hall, Finset.card_univ, div_self (by exact_mod_cast hpos.ne')]

end Papers.lipics_ccc_2017_29

end
