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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.lipics_ccc_2017_29.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2017_29.Examples

/-!
# Lower Bounds (`lipics-ccc-2017-29`)

Formalizes the deterministic balanced master family and Section 6 lower bound (Claim 59) for
Dinur and Livni Navon, *Exponentially Small Soundness for the Direct Product Z-Test*
(LIPIcs CCC 2017, DOI `10.4230/LIPIcs.CCC.2017.29`).

## Main results

- `balancedMaster`, `balancedMaster_ne_zero`, `balancedMaster_fiber_card_le`,
  `balanced_implies_far_tuples`, `balanced_implies_far_sets`: deterministic balanced master
  family and the union-bound reduction from balancedness to `(ε, δ)`-farness.
- `alphaZTwo_comm`: symmetry `alphaZTwo t₁ t₂ f = alphaZTwo t₂ t₁ f` of Test 5.
- `claim59`: exponential-small soundness lower bound for Test 5 (`alphaZTwo`).
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

private lemma uniformAvg_def' {Ω : Type*} [Fintype Ω] (φ : Ω → ℝ) :
    uniformAvg φ = (∑ x : Ω, φ x) / (Fintype.card Ω : ℝ) := rfl

private lemma mem_disjointPairs' {k t₁ t₂ : ℕ} {p : Finset (Fin k) × Finset (Fin k)} :
    p ∈ disjointPairs k t₁ t₂ ↔ p.1.card = t₁ ∧ p.2.card = t₂ ∧ Disjoint p.1 p.2 := by
  change p ∈ (((Finset.univ : Finset (Fin k)).powersetCard t₁) ×ˢ
    ((Finset.univ : Finset (Fin k)).powersetCard t₂)).filter (fun p ↦ Disjoint p.1 p.2) ↔ _
  simp [Finset.mem_powersetCard, and_assoc]

private lemma glueTuple_eq_of_mem {k : ℕ} {α : Type*} (A : Finset (Fin k)) (x : Fin k → α)
    (w : (Aᶜ : Finset (Fin k)) → α) {j : Fin k} (hj : j ∈ A) :
    glueTuple A (restrictTuple A x) w j = x j :=
  congrFun (restrictTuple_glueTuple_left A (restrictTuple A x) w) ⟨j, hj⟩

/-! ### Deterministic Balanced Master Family -/

/-- Deterministic balanced map `Fin N → Fin M` taking values in `Fin M \ {0}`. -/
@[expose] def balancedMaster (N M : ℕ) (hM : 2 ≤ M) (b : Fin N) : Fin M :=
  ⟨1 + b.1 % (M - 1), by have := Nat.mod_lt b.1 (by omega : 0 < M - 1); omega⟩

theorem balancedMaster_ne_zero (N M : ℕ) (hM : 2 ≤ M) (b : Fin N) :
    balancedMaster N M hM b ≠ ⟨0, by omega⟩ := by
  intro h; have h1 := congrArg Fin.val h; simp [balancedMaster] at h1

theorem balancedMaster_fiber_card_le {N M : ℕ} (hM : 3 ≤ M) (hN : M ≤ N) (a : Fin M) :
    ((Finset.univ.filter fun b : Fin N ↦ balancedMaster N M (by omega) b = a).card : ℝ) ≤
      2 * (N : ℝ) / (M : ℝ) := by
  let q : ℕ := (N - 1) / (M - 1)
  have hcard_le :
      (Finset.univ.filter fun b : Fin N ↦ balancedMaster N M (by omega) b = a).card ≤ q + 1 := by
    refine (Finset.card_le_card_of_injOn (fun b ↦ b.1 / (M - 1)) ?_ ?_).trans_eq
      (Finset.card_range (q + 1))
    · intro b _; rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.div_le_div_right (by omega)
    · intro b₁ hb₁ b₂ hb₂ hdiv
      have h1 := (Finset.mem_filter.mp hb₁).2
      have h2 := (Finset.mem_filter.mp hb₂).2
      have hmod : b₁.1 % (M - 1) = b₂.1 % (M - 1) := by
        have hv := congrArg Fin.val (h1.trans h2.symm); simp only [balancedMaster] at hv; omega
      dsimp only at hdiv; ext
      rw [← Nat.div_add_mod b₁.1 (M - 1), ← Nat.div_add_mod b₂.1 (M - 1), hdiv, hmod]
  have hq1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hqm : q * (M - 1) ≤ N - 1 := Nat.div_mul_le_self (N - 1) (M - 1)
  have hnat : (q + 1) * M ≤ 2 * N := by
    have hmul : 0 ≤ ((q : ℤ) - 1) * ((M : ℤ) - 2) := mul_nonneg (by omega) (by omega)
    have hqmZ : (q : ℤ) * ((M : ℤ) - 1) ≤ (N : ℤ) - 1 := by
      have h' : ((q * (M - 1) : ℕ) : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by exact_mod_cast hqm
      rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h'
    zify; linarith
  have h1 :
      ((Finset.univ.filter fun b : Fin N ↦ balancedMaster N M (by omega) b = a).card : ℝ) *
        (M : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (M : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  have h2 : ((q + 1 : ℕ) : ℝ) * (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hnat
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))).mpr (h1.trans h2)

private lemma nat_lt_of_le_mul_div {d k ℓ : ℕ} (hk : 0 < k) {δ : ℝ}
    (h1 : (d : ℝ) ≤ δ * (k : ℝ)) (h2 : δ ≤ ((ℓ : ℝ) - 1) / (k : ℝ)) : d < ℓ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hle : (d : ℝ) ≤ (ℓ : ℝ) - 1 :=
    h1.trans ((mul_le_mul_of_nonneg_right h2 hkpos.le).trans_eq (div_mul_cancel₀ _ hkpos.ne'))
  have hℓpos : 0 < ℓ := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hle
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; norm_num at hle; linarith
  have hreal : (d : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hℓpos]; simpa using hle
  have hnat : d ≤ ℓ - 1 := by exact_mod_cast hreal
  omega

private lemma far_tuples_eff {k N M M' ℓ : ℕ} (hk : 0 < k) (hN : 0 < N) (hM : 0 < M)
    {eps δ : ℝ} (heps : 2 * (k : ℝ) ^ 2 / (M' : ℝ) < eps)
    (hδ : δ ≤ ((ℓ : ℝ) - 1) / (k : ℝ))
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    (hsupp : ∀ x : Fin k → Fin N,
      ℓ ≤ (Finset.univ.filter fun i : Fin k ↦ f x i ≠ ⟨0, hM⟩).card)
    (hbal : ∀ (i : Fin k) (b : Fin N) (a : Fin M), a ≠ ⟨0, hM⟩ →
      ((Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ f x i = a).card : ℝ) ≤
        (2 * (k : ℝ) / (M' : ℝ)) * (N : ℝ) ^ (k - 1)) :
    IsEpsDeltaFar eps δ f := by
  classical
  rw [isEpsDeltaFar_iff]; intro g hclose
  rw [isEpsDeltaClose_iff, uniformProb_eq] at hclose
  set F : Finset (Fin k → Fin N) :=
    Finset.univ.filter fun x ↦ approxEq (δ * (k : ℝ)) (f x) (evalDirectProduct g x)
  have hF_sub : F ⊆ (Finset.univ : Finset (Fin k)).biUnion fun i ↦
      (Finset.univ : Finset (Fin N)).biUnion fun b ↦
        if g i b ≠ ⟨0, hM⟩ then Finset.univ.filter (fun x ↦ x i = b ∧ f x i = g i b) else ∅ := by
    intro x hx
    have hlt := nat_lt_of_le_mul_div hk (Finset.mem_filter.mp hx).2 hδ
    have hnot : ¬ (Finset.univ.filter fun i : Fin k ↦ f x i ≠ ⟨0, hM⟩) ⊆
        (Finset.univ.filter fun i : Fin k ↦ f x i ≠ evalDirectProduct g x i) := by
      intro hs; have := (hsupp x).trans (Finset.card_le_card hs)
      change _ < ℓ at hlt; simp only [hammingDist] at hlt; omega
    obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp hnot
    have hfx_ne : f x i ≠ ⟨0, hM⟩ := (Finset.mem_filter.mp hi1).2
    have hfx_eq : f x i = g i (x i) := by
      by_contra hne; exact hi2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    have hg_ne : g i (x i) ≠ ⟨0, hM⟩ := by rwa [← hfx_eq]
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_biUnion.mpr ⟨x i, Finset.mem_univ _, ?_⟩⟩
    split_ifs; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl, hfx_eq⟩
  have hF_card : (F.card : ℝ) ≤
      ∑ i : Fin k, ∑ b : Fin N,
        if g i b ≠ ⟨0, hM⟩ then
          ((Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ f x i = g i b).card : ℝ)
        else 0 := by
    have h2 : (F.card : ℝ) ≤ ∑ i : Fin k, ∑ b : Fin N,
        ((if g i b ≠ ⟨0, hM⟩ then
          Finset.univ.filter (fun x : Fin k → Fin N ↦ x i = b ∧ f x i = g i b)
          else ∅).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hF_sub).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
    refine h2.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
    split_ifs <;> simp
  have hF_bound : (F.card : ℝ) ≤
      ((k : ℝ) * (N : ℝ)) * ((2 * (k : ℝ) / (M' : ℝ)) * (N : ℝ) ^ (k - 1)) :=
    calc (F.card : ℝ)
        ≤ ∑ _i : Fin k, ∑ _b : Fin N, (2 * (k : ℝ) / (M' : ℝ)) * (N : ℝ) ^ (k - 1) :=
          hF_card.trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun b _ ↦ by
            split_ifs with hne
            · exact hbal i b (g i b) hne
            · positivity)
      _ = ((k : ℝ) * (N : ℝ)) * ((2 * (k : ℝ) / (M' : ℝ)) * (N : ℝ) ^ (k - 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hprob_le : (F.card : ℝ) / (Fintype.card (Fin k → Fin N) : ℝ) ≤
      2 * (k : ℝ) ^ 2 / (M' : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast
    rw [div_le_iff₀ (by positivity)]
    calc (F.card : ℝ)
        ≤ ((k : ℝ) * (N : ℝ)) * ((2 * (k : ℝ) / (M' : ℝ)) * (N : ℝ) ^ (k - 1)) := hF_bound
      _ = (2 * (k : ℝ) ^ 2 / (M' : ℝ)) * ((N : ℝ) * (N : ℝ) ^ (k - 1)) := by ring
      _ = (2 * (k : ℝ) ^ 2 / (M' : ℝ)) * (N : ℝ) ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
  linarith

theorem balanced_implies_far_tuples {k N M ℓ : ℕ} (hk : 0 < k) (hN : 0 < N) (hM : 0 < M)
    {eps δ : ℝ} (heps : 2 * (k : ℝ) ^ 2 / (M : ℝ) < eps)
    (hδ : δ ≤ ((ℓ : ℝ) - 1) / (k : ℝ))
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    (hsupp : ∀ x : Fin k → Fin N,
      ℓ ≤ (Finset.univ.filter fun i : Fin k ↦ f x i ≠ ⟨0, hM⟩).card)
    (hbal : ∀ (i : Fin k) (b : Fin N) (a : Fin M), a ≠ ⟨0, hM⟩ →
      ((Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ f x i = a).card : ℝ) ≤
        (2 * (k : ℝ) / (M : ℝ)) * (N : ℝ) ^ (k - 1)) :
    IsEpsDeltaFar eps δ f :=
  far_tuples_eff hk hN hM heps hδ f hsupp hbal

private lemma kSubset_card {N k : ℕ} :
    Fintype.card (KSubset N k) = Nat.choose N k := by
  let e : KSubset N k ≃ ((Finset.univ : Finset (Fin N)).powersetCard k) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma mul_choose_eq_choose_pred {N k : ℕ} (hk : 0 < k) (hkN : k ≤ N) :
    k * Nat.choose N k = N * Nat.choose (N - 1) (k - 1) := by
  cases N with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ m => simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq n m).symm

private lemma far_sets_eff {N M M' k ℓ : ℕ} (hk : 0 < k) (hkN : k ≤ N) (hM : 0 < M)
    {eps δ : ℝ} (heps : 2 * (k : ℝ) ^ 2 / (M' : ℝ) < eps)
    (hδ : δ ≤ ((ℓ : ℝ) - 1) / (k : ℝ))
    (f : SetFun N M k)
    (hsupp : ∀ S : KSubset N k,
      ℓ ≤ (S.1.attach.filter fun a ↦ f S a ≠ ⟨0, hM⟩).card)
    (hbal : ∀ (b : Fin N) (a : Fin M), a ≠ ⟨0, hM⟩ →
      ((Finset.univ.filter fun S : KSubset N k ↦ ∃ hb : b ∈ S.1, f S ⟨b, hb⟩ = a).card : ℝ) ≤
        (2 * (k : ℝ) / (M' : ℝ)) * (Nat.choose (N - 1) (k - 1) : ℝ)) :
    IsSetEpsDeltaFar eps δ f := by
  classical
  rw [isSetEpsDeltaFar_iff]; intro g hclose
  rw [isSetEpsDeltaClose_iff, uniformProb_eq] at hclose
  set F : Finset (KSubset N k) :=
    Finset.univ.filter fun S ↦ setApproxEq (δ * (k : ℝ)) f g S
  have hF_sub : F ⊆ (Finset.univ : Finset (Fin N)).biUnion fun b ↦
      if g b ≠ ⟨0, hM⟩ then
        Finset.univ.filter (fun S : KSubset N k ↦ ∃ hb : b ∈ S.1, f S ⟨b, hb⟩ = g b)
      else ∅ := by
    intro S hS
    have hlt := nat_lt_of_le_mul_div hk (Finset.mem_filter.mp hS).2 hδ
    have hnot : ¬ (S.1.attach.filter fun a ↦ f S a ≠ ⟨0, hM⟩) ⊆
        (S.1.attach.filter fun a ↦ f S a ≠ g a.1) := by
      intro hs; have := (hsupp S).trans (Finset.card_le_card hs); omega
    obtain ⟨a, ha1, ha2⟩ := Finset.not_subset.mp hnot
    have hfa_ne : f S a ≠ ⟨0, hM⟩ := (Finset.mem_filter.mp ha1).2
    have hfa_eq : f S a = g a.1 := by
      by_contra hne; exact ha2 (Finset.mem_filter.mpr ⟨Finset.mem_attach _ a, hne⟩)
    have hg_ne : g a.1 ≠ ⟨0, hM⟩ := by rwa [← hfa_eq]
    refine Finset.mem_biUnion.mpr ⟨a.1, Finset.mem_univ a.1, ?_⟩
    split_ifs; exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, a.2, hfa_eq⟩
  have hF_card : (F.card : ℝ) ≤
      ∑ b : Fin N,
        if g b ≠ ⟨0, hM⟩ then
          ((Finset.univ.filter fun S : KSubset N k ↦ ∃ hb : b ∈ S.1, f S ⟨b, hb⟩ = g b).card :
            ℝ)
        else 0 := by
    have hreal : (F.card : ℝ) ≤ ∑ b : Fin N,
        ((if g b ≠ ⟨0, hM⟩ then
          Finset.univ.filter (fun S : KSubset N k ↦ ∃ hb : b ∈ S.1, f S ⟨b, hb⟩ = g b)
        else ∅).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hF_sub).trans Finset.card_biUnion_le
    refine hreal.trans_eq (Finset.sum_congr rfl fun b _ ↦ ?_)
    split_ifs <;> simp
  have hF_bound : (F.card : ℝ) ≤
      (N : ℝ) * ((2 * (k : ℝ) / (M' : ℝ)) * (Nat.choose (N - 1) (k - 1) : ℝ)) :=
    calc (F.card : ℝ)
        ≤ ∑ _b : Fin N, (2 * (k : ℝ) / (M' : ℝ)) * (Nat.choose (N - 1) (k - 1) : ℝ) :=
          hF_card.trans (Finset.sum_le_sum fun b _ ↦ by
            split_ifs with hne
            · exact hbal b (g b) hne
            · positivity)
      _ = (N : ℝ) * ((2 * (k : ℝ) / (M' : ℝ)) * (Nat.choose (N - 1) (k - 1) : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hch_pos : (0 : ℝ) < (Nat.choose N k : ℝ) := by exact_mod_cast Nat.choose_pos hkN
  have hmul_ch : (k : ℝ) * (Nat.choose N k : ℝ) =
      (N : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ) := by
    exact_mod_cast mul_choose_eq_choose_pred hk hkN
  have hprob_le : (F.card : ℝ) / (Fintype.card (KSubset N k) : ℝ) ≤
      2 * (k : ℝ) ^ 2 / (M' : ℝ) := by
    rw [kSubset_card, div_le_iff₀ hch_pos]
    calc (F.card : ℝ)
        ≤ (N : ℝ) * ((2 * (k : ℝ) / (M' : ℝ)) * (Nat.choose (N - 1) (k - 1) : ℝ)) := hF_bound
      _ = (2 * (k : ℝ) / (M' : ℝ)) * ((N : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ)) := by ring
      _ = (2 * (k : ℝ) / (M' : ℝ)) * ((k : ℝ) * (Nat.choose N k : ℝ)) := by rw [hmul_ch]
      _ = (2 * (k : ℝ) ^ 2 / (M' : ℝ)) * (Nat.choose N k : ℝ) := by ring
  linarith

theorem balanced_implies_far_sets {N M k ℓ : ℕ} (hk : 0 < k) (hkN : k ≤ N) (hM : 0 < M)
    {eps δ : ℝ} (heps : 2 * (k : ℝ) ^ 2 / (M : ℝ) < eps)
    (hδ : δ ≤ ((ℓ : ℝ) - 1) / (k : ℝ))
    (f : SetFun N M k)
    (hsupp : ∀ S : KSubset N k,
      ℓ ≤ (S.1.attach.filter fun a ↦ f S a ≠ ⟨0, hM⟩).card)
    (hbal : ∀ (b : Fin N) (a : Fin M), a ≠ ⟨0, hM⟩ →
      ((Finset.univ.filter fun S : KSubset N k ↦ ∃ hb : b ∈ S.1, f S ⟨b, hb⟩ = a).card : ℝ) ≤
        (2 * (k : ℝ) / (M : ℝ)) * (Nat.choose (N - 1) (k - 1) : ℝ)) :
    IsSetEpsDeltaFar eps δ f :=
  far_sets_eff hk hkN hM heps hδ f hsupp hbal

/-! ### Symmetry of Test 5 and Shared Combinatorial/Analytic Helpers -/

private lemma uniformAvg_zTestPassGivenABX_eq {k N M : ℕ} (A B : Finset (Fin k))
    (f : (Fin k → Fin N) → (Fin k → Fin M)) :
    uniformAvg (fun x ↦ zTestPassGivenABX A B f x) =
      (∑ x : Fin k → Fin N, ∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
        ∑ u : (Bᶜ : Finset (Fin k)) → Fin N,
          let y := glueTuple A (restrictTuple A x) w
          let z := glueTuple B (restrictTuple B y) u
          if restrictTuple A (f x) = restrictTuple A (f y) ∧
              restrictTuple B (f z) = restrictTuple B (f y)
          then (1 : ℝ) else 0) /
        ((N : ℝ) ^ k * (N : ℝ) ^ (k - A.card) * (N : ℝ) ^ (k - B.card)) := by
  have hnum : ∀ x : Fin k → Fin N,
      ((∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
        let y := glueTuple A (restrictTuple A x) w
        if restrictTuple A (f x) = restrictTuple A (f y) then
          ((Finset.univ : Finset ((Bᶜ : Finset (Fin k)) → Fin N)).filter
            (fun u ↦ restrictTuple B (f (glueTuple B (restrictTuple B y) u)) =
              restrictTuple B (f y))).card
        else 0 : ℕ) : ℝ) =
      ∑ w : (Aᶜ : Finset (Fin k)) → Fin N, ∑ u : (Bᶜ : Finset (Fin k)) → Fin N,
        let y := glueTuple A (restrictTuple A x) w
        let z := glueTuple B (restrictTuple B y) u
        if restrictTuple A (f x) = restrictTuple A (f y) ∧
            restrictTuple B (f z) = restrictTuple B (f y)
        then (1 : ℝ) else 0 := by
    intro x; rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; dsimp only
    by_cases hA : restrictTuple A (f x) = restrictTuple A (f (glueTuple A (restrictTuple A x) w))
    · simp only [hA, ↓reduceIte, true_and, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
    · simp only [hA, ↓reduceIte, false_and, Finset.sum_const_zero, Nat.cast_zero]
  rw [uniformAvg_def']; simp_rw [zTestPassGivenABX_eq]
  rw [← Finset.sum_div, div_div, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp_rw [hnum]
  rw [show ((N : ℝ) ^ (k - A.card) * (N : ℝ) ^ (k - B.card)) * ((N ^ k : ℕ) : ℝ) =
      (N : ℝ) ^ k * (N : ℝ) ^ (k - A.card) * (N : ℝ) ^ (k - B.card) by push_cast; ring]

/-- Symmetry of Test 5 (`alphaZTwo t₁ t₂ f = alphaZTwo t₂ t₁ f`). -/
theorem alphaZTwo_comm {k N M : ℕ} (t₁ t₂ : ℕ)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) :
    alphaZTwo t₁ t₂ f = alphaZTwo t₂ t₁ f := by
  classical
  have hAB : ∀ A B : Finset (Fin k),
      uniformAvg (fun x ↦ zTestPassGivenABX A B f x) =
        uniformAvg (fun x ↦ zTestPassGivenABX B A f x) := by
    intro A B; rw [uniformAvg_zTestPassGivenABX_eq, uniformAvg_zTestPassGivenABX_eq]
    rw [show (N : ℝ) ^ k * (N : ℝ) ^ (k - A.card) * (N : ℝ) ^ (k - B.card) =
        (N : ℝ) ^ k * (N : ℝ) ^ (k - B.card) * (N : ℝ) ^ (k - A.card) by ring]
    congr 1
    let P (C D : Finset (Fin k))
        (p : (Fin k → Fin N) × ((Cᶜ : Finset (Fin k)) → Fin N) ×
          ((Dᶜ : Finset (Fin k)) → Fin N)) : Prop :=
      let y := glueTuple C (restrictTuple C p.1) p.2.1
      let z := glueTuple D (restrictTuple D y) p.2.2
      restrictTuple C (f p.1) = restrictTuple C (f y) ∧
        restrictTuple D (f z) = restrictTuple D (f y)
    let swapMap (C D : Finset (Fin k))
        (p : (Fin k → Fin N) × ((Cᶜ : Finset (Fin k)) → Fin N) ×
          ((Dᶜ : Finset (Fin k)) → Fin N)) :
        (Fin k → Fin N) × ((Dᶜ : Finset (Fin k)) → Fin N) ×
          ((Cᶜ : Finset (Fin k)) → Fin N) :=
      let y := glueTuple C (restrictTuple C p.1) p.2.1
      (glueTuple D (restrictTuple D y) p.2.2, restrictTuple Dᶜ y, restrictTuple Cᶜ p.1)
    have hswap_prop : ∀ C D p, P C D p → P D C (swapMap C D p) := by
      intro C D ⟨x, w, u⟩ hp; dsimp only [P, swapMap] at hp ⊢
      rw [show glueTuple D (restrictTuple D (glueTuple D (restrictTuple D
          (glueTuple C (restrictTuple C x) w)) u))
          (restrictTuple Dᶜ (glueTuple C (restrictTuple C x) w)) =
          glueTuple C (restrictTuple C x) w by
        rw [restrictTuple_glueTuple_left, glueTuple_restrictTuple]]
      rw [show glueTuple C (restrictTuple C (glueTuple C (restrictTuple C x) w))
          (restrictTuple Cᶜ x) = x by
        rw [restrictTuple_glueTuple_left, glueTuple_restrictTuple]]
      exact ⟨hp.2, hp.1⟩
    have hswap_inv : ∀ C D p, swapMap D C (swapMap C D p) = p := by
      intro C D ⟨x, w, u⟩; dsimp only [swapMap]
      rw [show glueTuple D (restrictTuple D (glueTuple D (restrictTuple D
          (glueTuple C (restrictTuple C x) w)) u))
          (restrictTuple Dᶜ (glueTuple C (restrictTuple C x) w)) =
          glueTuple C (restrictTuple C x) w by
        rw [restrictTuple_glueTuple_left, glueTuple_restrictTuple]]
      rw [show glueTuple C (restrictTuple C (glueTuple C (restrictTuple C x) w))
          (restrictTuple Cᶜ x) = x by
        rw [restrictTuple_glueTuple_left, glueTuple_restrictTuple],
        restrictTuple_glueTuple_right, restrictTuple_glueTuple_right]
    let e : {p // P A B p} ≃ {q // P B A q} :=
      { toFun := fun ⟨p, hp⟩ ↦ ⟨swapMap A B p, hswap_prop A B p hp⟩
        invFun := fun ⟨q, hq⟩ ↦ ⟨swapMap B A q, hswap_prop B A q hq⟩
        left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (hswap_inv A B p)
        right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (hswap_inv B A q) }
    have hsum : ∀ (C D : Finset (Fin k)),
        (∑ x : Fin k → Fin N, ∑ w : (Cᶜ : Finset (Fin k)) → Fin N,
          ∑ u : (Dᶜ : Finset (Fin k)) → Fin N,
            if P C D ⟨x, w, u⟩ then (1 : ℝ) else 0) =
          (Fintype.card {p // P C D p} : ℝ) := by
      intro C D; rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type]
    rw [hsum A B, hsum B A, Fintype.card_congr e]
  rw [alphaZTwo_eq, alphaZTwo_eq]
  have hswap_mem : ∀ {a b : ℕ} {p : Finset (Fin k) × Finset (Fin k)},
      p ∈ disjointPairs k a b → (p.2, p.1) ∈ disjointPairs k b a := by
    intro a b p hp
    rw [mem_disjointPairs'] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  have hsum_pairs :
      ∑ p ∈ disjointPairs k t₁ t₂, uniformAvg (fun x ↦ zTestPassGivenABX p.1 p.2 f x) =
        ∑ p ∈ disjointPairs k t₂ t₁, uniformAvg (fun x ↦ zTestPassGivenABX p.1 p.2 f x) :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun _ hp ↦ hswap_mem hp)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1), hswap_mem hp, rfl⟩) (fun p _ ↦ hAB p.1 p.2)
  have hcard_pairs : (disjointPairs k t₁ t₂).card = (disjointPairs k t₂ t₁).card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun _ hp ↦ hswap_mem hp)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1), hswap_mem hp, rfl⟩)
  rw [hsum_pairs, hcard_pairs]

private lemma exists_le_of_le_uniformAvg {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {φ : Ω → ℝ} {c : ℝ} (hc : c ≤ uniformAvg φ) : ∃ x : Ω, c ≤ φ x := by
  by_contra h; push Not at h
  obtain ⟨x₀, hx₀⟩ := Finset.univ_nonempty (α := Ω)
  have hlt := Finset.sum_lt_sum (fun x _ ↦ (h x).le) ⟨x₀, hx₀, h x₀⟩
  have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  rw [uniformAvg_def', le_div_iff₀ hcard] at hc
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt; linarith

private def intervalEmb (N a len : ℕ) (h : a + len ≤ N) : Fin len ↪ Fin N :=
  ⟨fun j ↦ ⟨a + j.1, by omega⟩,
   fun _ _ hj ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val hj))⟩

private def intervalFinset (N a len : ℕ) (h : a + len ≤ N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin len)).map (intervalEmb N a len h)

private lemma intervalFinset_card {N a len : ℕ} (h : a + len ≤ N) :
    (intervalFinset N a len h).card = len := by
  rw [intervalFinset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma mem_intervalFinset {N a len : ℕ} (h : a + len ≤ N) {i : Fin N} :
    i ∈ intervalFinset N a len h → a ≤ i.1 ∧ i.1 < a + len := by
  intro hi; simp only [intervalFinset, Finset.mem_map, Finset.mem_univ, true_and] at hi
  obtain ⟨j, hj⟩ := hi; have hv : a + j.1 = i.1 := congrArg Fin.val hj; omega

private lemma disjoint_intervalFinset {N a₁ l₁ a₂ l₂ : ℕ}
    (h₁ : a₁ + l₁ ≤ N) (h₂ : a₂ + l₂ ≤ N) (hsep : a₁ + l₁ ≤ a₂) :
    Disjoint (intervalFinset N a₁ l₁ h₁) (intervalFinset N a₂ l₂ h₂) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  have p1 := mem_intervalFinset h₁ hi1; have p2 := mem_intervalFinset h₂ hi2; omega

private lemma disjointPairs_nonempty {k t₁ t₂ : ℕ} (h : t₁ + t₂ ≤ k) :
    (disjointPairs k t₁ t₂).Nonempty := by
  refine ⟨(intervalFinset k 0 t₁ (by omega), intervalFinset k t₁ t₂ h), ?_⟩
  rw [mem_disjointPairs']
  exact ⟨intervalFinset_card _, intervalFinset_card _, disjoint_intervalFinset _ _ (by omega)⟩

private lemma descFactorial_eq_prod_range (n m : ℕ) :
    Nat.descFactorial n m = ∏ r ∈ Finset.range m, (n - r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.descFactorial_succ, ih, Finset.prod_range_succ, mul_comm]

private lemma prod_range_le_prod_range {ℓ : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ r < ℓ, 0 ≤ f r) (hfg : ∀ r < ℓ, f r ≤ g r) :
    ∏ r ∈ Finset.range ℓ, f r ≤ ∏ r ∈ Finset.range ℓ, g r := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul (ih (fun r hr ↦ hf r (Nat.lt_succ_of_lt hr))
      (fun r hr ↦ hfg r (Nat.lt_succ_of_lt hr))) (hfg n (Nat.lt_succ_self n))
      (hf n (Nat.lt_succ_self n)) (Finset.prod_nonneg fun r hr ↦
        (hf r (Nat.lt_succ_of_lt (Finset.mem_range.mp hr))).trans
          (hfg r (Nat.lt_succ_of_lt (Finset.mem_range.mp hr))))

private lemma descFactorial_div_ge {m k ℓ : ℕ} (hmk : m ≤ k) (hℓ : ℓ ≤ m)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ r < ℓ, c * (k : ℝ) ≤ ((m - r : ℕ) : ℝ)) :
    c ^ ℓ ≤ (Nat.descFactorial m ℓ : ℝ) / (Nat.descFactorial k ℓ : ℝ) := by
  have hden_pos : (0 : ℝ) < (Nat.descFactorial k ℓ : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (hℓ.trans hmk)
  rw [le_div_iff₀ hden_pos, descFactorial_eq_prod_range, descFactorial_eq_prod_range]; push_cast
  calc c ^ ℓ * ∏ r ∈ Finset.range ℓ, ((k - r : ℕ) : ℝ)
      = ∏ r ∈ Finset.range ℓ, (c * ((k - r : ℕ) : ℝ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ ≤ ∏ r ∈ Finset.range ℓ, ((m - r : ℕ) : ℝ) :=
        prod_range_le_prod_range (fun _ _ ↦ mul_nonneg hc0 (Nat.cast_nonneg _)) fun r hr ↦
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le k r) hc0).trans (hc r hr)

private lemma choose_div_ge {m k ℓ : ℕ} (hmk : m ≤ k) (hℓ : ℓ ≤ m)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ r < ℓ, c * (k : ℝ) ≤ ((m - r : ℕ) : ℝ)) :
    c ^ ℓ ≤ (Nat.choose m ℓ : ℝ) / (Nat.choose k ℓ : ℝ) := by
  have hfac_pos : (0 : ℝ) < ((Nat.factorial ℓ : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
  have hm : (Nat.descFactorial m ℓ : ℝ) = (Nat.factorial ℓ : ℝ) * (Nat.choose m ℓ : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m ℓ
  have hk' : (Nat.descFactorial k ℓ : ℝ) = (Nat.factorial ℓ : ℝ) * (Nat.choose k ℓ : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k ℓ
  have h := descFactorial_div_ge hmk hℓ hc0 hc
  rwa [hm, hk', mul_div_mul_left _ _ hfac_pos.ne'] at h

private lemma log_le_two_sqrt {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
    conv_lhs => rw [← Real.sq_sqrt hkpos.le]
    rw [Real.log_pow]; norm_num
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hkpos)]

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]

private lemma log_three_gt_one : 1 < Real.log 3 := by
  have h1 : (9 / 10 : ℝ) < Real.exp (-1 / 10) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 10 : ℝ) ≠ 0)]
  have h2 : Real.exp (1 / 10) < 10 / 9 := by
    rw [show Real.exp (-1 / 10) = (Real.exp (1 / 10))⁻¹ by rw [← Real.exp_neg]; ring_nf,
      lt_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1; linarith
  have hpow := pow_lt_pow_left₀ h2 (Real.exp_pos _).le (by norm_num : 10 ≠ 0)
  rw [← Real.exp_nat_mul] at hpow
  have h3 : Real.exp 1 < 3 := by
    have : (10 / 9 : ℝ) ^ 10 < 3 := by norm_num
    linarith
  rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h3

private lemma log_lt_nat_of_lt_two_pow {x : ℝ} (hx : 0 < x) {n : ℕ} (h : x < (2 : ℝ) ^ n) :
    Real.log x < (n : ℝ) := by
  rw [← Real.log_exp (n : ℝ)]
  refine Real.log_lt_log hx ?_
  have hpow := pow_le_pow_left₀ (by norm_num) two_lt_exp_one.le n
  have hexp : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  linarith

private lemma card_fun_filter_forall {D C : Type*} [Fintype D] [DecidableEq D]
    [Fintype C] [DecidableEq C] (hC : 0 < Fintype.card C) (S : Finset D) (G : Finset C) :
    ((Finset.univ.filter fun c : D → C ↦ ∀ d ∈ S, c d ∈ G).card : ℝ) /
        (Fintype.card (D → C) : ℝ) =
      ((G.card : ℝ) / (Fintype.card C : ℝ)) ^ S.card := by
  let P : (S → C) → Prop := fun p ↦ ∀ d : S, p d ∈ G
  have hfilt : (Finset.univ.filter fun c : D → C ↦ ∀ d ∈ S, c d ∈ G) =
      Finset.univ.filter fun c : D → C ↦ P (fun d : S ↦ c d.1) := by
    ext c; simp [P]
  have hPcard : (Finset.univ.filter P).card = G.card ^ S.card := by
    let e : {p : S → C // P p} ≃ (S → G) :=
      { toFun := fun ⟨p, hp⟩ d ↦ ⟨p d, hp d⟩
        invFun := fun q ↦ ⟨fun d ↦ (q d).1, fun d ↦ (q d).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_coe]
  rw [hfilt, card_fun_subtype_on hC S P, hPcard]; push_cast; rw [div_pow]

private lemma card_fun_filter_match {D C : Type*} [Fintype D] [DecidableEq D]
    [Fintype C] [DecidableEq C] (hC : 0 < Fintype.card C) {x y z : D}
    (hzx : z ≠ x) (hzy : z ≠ y) (G₁ G₃ : Finset C) :
    ((G₁.card : ℝ) * (G₃.card : ℝ)) / (Fintype.card C : ℝ) ^ 3 ≤
      ((Finset.univ.filter fun c : D → C ↦ c x ∈ G₁ ∧ c y = c x ∧ c z ∈ G₃).card : ℝ) /
        (Fintype.card (D → C) : ℝ) := by
  by_cases hxy : x = y
  · let S : Finset D := {x, z}
    have hxS : x ∈ S := Finset.mem_insert_self _ _
    have hzS : z ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    let P : (S → C) → Prop := fun p ↦ p ⟨x, hxS⟩ ∈ G₁ ∧ p ⟨z, hzS⟩ ∈ G₃
    have hfilt : (Finset.univ.filter fun c : D → C ↦ c x ∈ G₁ ∧ c y = c x ∧ c z ∈ G₃) =
        Finset.univ.filter fun c : D → C ↦ P (fun d : S ↦ c d.1) := by ext c; simp [P, hxy]
    let eP : {p : S → C // P p} ≃ G₁ × G₃ :=
      { toFun := fun ⟨p, hp⟩ ↦ (⟨p ⟨x, hxS⟩, hp.1⟩, ⟨p ⟨z, hzS⟩, hp.2⟩)
        invFun := fun ⟨a₁, a₃⟩ ↦
          ⟨fun d ↦ if d.1 = x then a₁.1 else a₃.1, ⟨by simp, by simp [hzx]⟩⟩
        left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (funext fun ⟨d, hd⟩ ↦ by
          rcases (by simpa [S] using hd : d = x ∨ d = z) with rfl | rfl <;> simp [hzx])
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp [hzx])) }
    have hPc : (Finset.univ.filter P).card = G₁.card * G₃.card := by
      rw [← Fintype.card_subtype, Fintype.card_congr eP, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_coe]
    rw [hfilt, card_fun_subtype_on hC S P, hPc, Finset.card_pair hzx.symm]; push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1C : (1 : ℝ) ≤ (Fintype.card C : ℝ) := by exact_mod_cast hC
    calc (G₁.card : ℝ) * (G₃.card : ℝ) * (Fintype.card C : ℝ) ^ 2
        = ((G₁.card : ℝ) * (G₃.card : ℝ) * 1) * (Fintype.card C : ℝ) ^ 2 := by ring
      _ ≤ ((G₁.card : ℝ) * (G₃.card : ℝ) * (Fintype.card C : ℝ)) * (Fintype.card C : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1C (by positivity)) (by positivity)
      _ = (G₁.card : ℝ) * (G₃.card : ℝ) * (Fintype.card C : ℝ) ^ 3 := by ring
  · let S : Finset D := {x, y, z}
    have hxS : x ∈ S := Finset.mem_insert_self _ _
    have hyS : y ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hzS : z ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    let P : (S → C) → Prop :=
      fun p ↦ p ⟨x, hxS⟩ ∈ G₁ ∧ p ⟨y, hyS⟩ = p ⟨x, hxS⟩ ∧ p ⟨z, hzS⟩ ∈ G₃
    let eP : {p : S → C // P p} ≃ G₁ × G₃ :=
      { toFun := fun ⟨p, hp⟩ ↦ (⟨p ⟨x, hxS⟩, hp.1⟩, ⟨p ⟨z, hzS⟩, hp.2.2⟩)
        invFun := fun ⟨a₁, a₃⟩ ↦ ⟨fun d ↦ if d.1 = z then a₃.1 else a₁.1,
          ⟨by simp [hzx.symm], by simp [hzx.symm, hzy.symm], by simp⟩⟩
        left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (funext fun ⟨d, hd⟩ ↦ by
          rcases (by simpa [S] using hd : d = x ∨ d = y ∨ d = z) with rfl | rfl | rfl
          · simp [hzx.symm]
          · simp [hzy.symm, hp.2.1]
          · simp)
        right_inv := fun ⟨_, _⟩ ↦
          Prod.ext (Subtype.ext (by simp [hzx.symm])) (Subtype.ext (by simp)) }
    have hSc : S.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]), Finset.card_pair (Ne.symm hzy)]
    have hPc : (Finset.univ.filter P).card = G₁.card * G₃.card := by
      rw [← Fintype.card_subtype, Fintype.card_congr eP, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_coe]
    rw [show (Finset.univ.filter fun c : D → C ↦ c x ∈ G₁ ∧ c y = c x ∧ c z ∈ G₃) =
        Finset.univ.filter fun c : D → C ↦ P (fun d : S ↦ c d.1) from rfl,
      card_fun_subtype_on hC S P, hPc, hSc]
    push_cast; exact le_rfl

private lemma tuple_erase_fiber_card_le {k N M M' : ℕ} (hk : 2 ≤ k) (hM : 0 < M)
    (hM' : 3 ≤ M') (hM'N : M' ≤ N) (hM'M : M' ≤ M) (f : (Fin k → Fin N) → (Fin k → Fin M))
    (hf : ∀ x i, f x i = ⟨0, hM⟩ ∨
      ∃ j ≠ i, f x i = Fin.castLE hM'M (balancedMaster N M' (by omega) (x j)))
    (i : Fin k) (b : Fin N) (a : Fin M) (ha : a ≠ ⟨0, hM⟩) :
    ((Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ f x i = a).card : ℝ) ≤
      (2 * (k : ℝ) / (M' : ℝ)) * (N : ℝ) ^ (k - 1) := by
  classical
  have hNpos : 0 < N := by omega
  by_cases haM' : a.1 < M'
  · let a' : Fin M' := ⟨a.1, haM'⟩
    let Fiber : Finset (Fin N) :=
      Finset.univ.filter fun u : Fin N ↦ balancedMaster N M' (by omega) u = a'
    have hsub : (Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ f x i = a) ⊆
        (Finset.univ.erase i).biUnion fun j ↦
          Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ x j ∈ Fiber := by
      intro x hx; obtain ⟨hxi, hfx⟩ := (Finset.mem_filter.mp hx).2
      rcases hf x i with h0 | ⟨j, hji, hbm⟩
      · exact (ha (hfx.symm.trans h0)).elim
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxi, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.ext (by simpa [a'] using congrArg Fin.val (hbm.symm.trans hfx))⟩⟩⟩
    have hpair_card : ∀ j ∈ Finset.univ.erase i,
        ((Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ x j ∈ Fiber).card : ℝ) =
          (Fiber.card : ℝ) * (N : ℝ) ^ (k - 2) := by
      intro j hj; have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      let S : Finset (Fin k) := {i, j}
      have hiS : i ∈ S := Finset.mem_insert_self _ _
      have hjS : j ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      let P : (S → Fin N) → Prop := fun p ↦ p ⟨i, hiS⟩ = b ∧ p ⟨j, hjS⟩ ∈ Fiber
      let eP : {p : S → Fin N // P p} ≃ Fiber :=
        { toFun := fun ⟨p, hp⟩ ↦ ⟨p ⟨j, hjS⟩, hp.2⟩
          invFun := fun u ↦ ⟨fun d ↦ if d.1 = i then b else u.1, ⟨by simp, by simp [hji]⟩⟩
          left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (funext fun ⟨d, hd⟩ ↦ by
            rcases (by simpa [S] using hd : d = i ∨ d = j) with rfl | rfl
            · simp [hp.1]
            · simp [hji])
          right_inv := fun _ ↦ Subtype.ext (by simp [hji]) }
      have hPcard : (Finset.univ.filter P).card = Fiber.card := by
        rw [← Fintype.card_subtype, Fintype.card_congr eP, Fintype.card_coe]
      have hsub_on := card_fun_subtype_on (by rw [Fintype.card_fin]; exact hNpos) S P
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hPcard, Finset.card_pair hji.symm]
        at hsub_on
      have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      have hNk_pos : (0 : ℝ) < ((N ^ k : ℕ) : ℝ) := by positivity
      rw [div_eq_div_iff hNk_pos.ne' hN2_pos.ne'] at hsub_on
      refine mul_right_cancel₀ hN2_pos.ne' ?_
      have hNk_eq : ((N ^ k : ℕ) : ℝ) = (N : ℝ) ^ (k - 2) * (N : ℝ) ^ 2 := by
        push_cast; rw [← pow_add, Nat.sub_add_cancel hk]
      calc ((Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ x j ∈ Fiber).card : ℝ) *
              (N : ℝ) ^ 2
          = (Fiber.card : ℝ) * ((N ^ k : ℕ) : ℝ) := by exact_mod_cast hsub_on
        _ = ((Fiber.card : ℝ) * (N : ℝ) ^ (k - 2)) * (N : ℝ) ^ 2 := by rw [hNk_eq]; ring
    have hfib : (Fiber.card : ℝ) ≤ 2 * (N : ℝ) / (M' : ℝ) :=
      balancedMaster_fiber_card_le hM' hM'N a'
    have hsum_le : ((Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ f x i = a).card : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * ((2 * (N : ℝ) / (M' : ℝ)) * (N : ℝ) ^ (k - 2)) :=
      calc ((Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ f x i = a).card : ℝ)
          ≤ ∑ j ∈ Finset.univ.erase i,
              ((Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ x j ∈ Fiber).card : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ = ∑ _j ∈ Finset.univ.erase i, (Fiber.card : ℝ) * (N : ℝ) ^ (k - 2) :=
              Finset.sum_congr rfl fun j hj ↦ hpair_card j hj
        _ ≤ ∑ _j ∈ Finset.univ.erase i, (2 * (N : ℝ) / (M' : ℝ)) * (N : ℝ) ^ (k - 2) :=
              Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right hfib (by positivity)
        _ = ((k - 1 : ℕ) : ℝ) * ((2 * (N : ℝ) / (M' : ℝ)) * (N : ℝ) ^ (k - 2)) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ((Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ f x i = a).card : ℝ)
        ≤ ((k - 1 : ℕ) : ℝ) * ((2 * (N : ℝ) / (M' : ℝ)) * (N : ℝ) ^ (k - 2)) := hsum_le
      _ = ((k - 1 : ℕ) : ℝ) * ((2 / (M' : ℝ)) * ((N : ℝ) * (N : ℝ) ^ (k - 2))) := by ring
      _ = ((k - 1 : ℕ) : ℝ) * ((2 / (M' : ℝ)) * (N : ℝ) ^ (k - 1)) := by
          rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
      _ ≤ (k : ℝ) * ((2 / (M' : ℝ)) * (N : ℝ) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) (by positivity)
      _ = (2 * (k : ℝ) / (M' : ℝ)) * (N : ℝ) ^ (k - 1) := by ring
  · have hemp : Finset.univ.filter (fun x : Fin k → Fin N ↦ x i = b ∧ f x i = a) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨_, hfx⟩; rcases hf x i with h0 | ⟨j, _, hbm⟩
      · exact ha (hfx.symm.trans h0)
      · have hv : (Fin.castLE hM'M (balancedMaster N M' (by omega) (x j))).1 = a.1 :=
          congrArg Fin.val (hbm.symm.trans hfx)
        simp only [Fin.val_castLE] at hv; exact haM' (hv ▸ (balancedMaster N M' (by omega) (x j)).2)
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity

private lemma avg_alphaZTwo_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω] {k N M t₁ t₂ : ℕ}
    (hN : 0 < N) (ht12 : t₁ + t₂ ≤ k)
    (mkF : Ω → (Fin k → Fin N) → (Fin k → Fin M)) {c₀ : ℝ}
    (hbound : ∀ p ∈ disjointPairs k t₁ t₂,
      ∀ (x : Fin k → Fin N) (w : (p.1ᶜ : Finset (Fin k)) → Fin N),
        c₀ * (Fintype.card Ω : ℝ) * (N : ℝ) ^ (k - p.2.card) ≤
          ∑ u : (p.2ᶜ : Finset (Fin k)) → Fin N, ∑ c : Ω,
            let y := glueTuple p.1 (restrictTuple p.1 x) w
            let z := glueTuple p.2 (restrictTuple p.2 y) u
            if restrictTuple p.1 (mkF c x) = restrictTuple p.1 (mkF c y) ∧
                restrictTuple p.2 (mkF c z) = restrictTuple p.2 (mkF c y)
            then (1 : ℝ) else 0) :
    c₀ ≤ uniformAvg (fun c : Ω ↦ alphaZTwo t₁ t₂ (mkF c)) := by
  let pairs := disjointPairs k t₁ t₂
  have hpairs_pos : (0 : ℝ) < (pairs.card : ℝ) := by
    exact_mod_cast (disjointPairs_nonempty ht12).card_pos
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  rw [uniformAvg_def']; simp_rw [alphaZTwo_eq, uniformAvg_zTestPassGivenABX_eq]
  rw [← Finset.sum_div, div_div, Finset.sum_comm, le_div_iff₀ (mul_pos hpairs_pos hΩ_pos)]
  calc c₀ * ((pairs.card : ℝ) * (Fintype.card Ω : ℝ))
      = ∑ _p ∈ pairs, (c₀ * (Fintype.card Ω : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ p ∈ pairs, ∑ c : Ω,
          (∑ x : Fin k → Fin N, ∑ w : (p.1ᶜ : Finset (Fin k)) → Fin N,
            ∑ u : (p.2ᶜ : Finset (Fin k)) → Fin N,
              let y := glueTuple p.1 (restrictTuple p.1 x) w
              let z := glueTuple p.2 (restrictTuple p.2 y) u
              if restrictTuple p.1 (mkF c x) = restrictTuple p.1 (mkF c y) ∧
                  restrictTuple p.2 (mkF c z) = restrictTuple p.2 (mkF c y)
              then (1 : ℝ) else 0) /
            ((N : ℝ) ^ k * (N : ℝ) ^ (k - p.1.card) * (N : ℝ) ^ (k - p.2.card)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hden_pos : (0 : ℝ) <
            (N : ℝ) ^ k * (N : ℝ) ^ (k - p.1.card) * (N : ℝ) ^ (k - p.2.card) := by positivity
        rw [← Finset.sum_div, le_div_iff₀ hden_pos]
        have hswap : (∑ c : Ω, ∑ x : Fin k → Fin N, ∑ w : (p.1ᶜ : Finset (Fin k)) → Fin N,
              ∑ u : (p.2ᶜ : Finset (Fin k)) → Fin N,
                let y := glueTuple p.1 (restrictTuple p.1 x) w
                let z := glueTuple p.2 (restrictTuple p.2 y) u
                if restrictTuple p.1 (mkF c x) = restrictTuple p.1 (mkF c y) ∧
                    restrictTuple p.2 (mkF c z) = restrictTuple p.2 (mkF c y)
                then (1 : ℝ) else 0) =
            ∑ x : Fin k → Fin N, ∑ w : (p.1ᶜ : Finset (Fin k)) → Fin N,
              ∑ u : (p.2ᶜ : Finset (Fin k)) → Fin N, ∑ c : Ω,
                let y := glueTuple p.1 (restrictTuple p.1 x) w
                let z := glueTuple p.2 (restrictTuple p.2 y) u
                if restrictTuple p.1 (mkF c x) = restrictTuple p.1 (mkF c y) ∧
                    restrictTuple p.2 (mkF c z) = restrictTuple p.2 (mkF c y)
                then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [hswap]
        have hcx : Fintype.card (Fin k → Fin N) = N ^ k := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        have hcw : Fintype.card ((p.1ᶜ : Finset (Fin k)) → Fin N) = N ^ (k - p.1.card) := by
          rw [Fintype.card_fun, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
            Fintype.card_fin]
        calc c₀ * (Fintype.card Ω : ℝ) *
                ((N : ℝ) ^ k * (N : ℝ) ^ (k - p.1.card) * (N : ℝ) ^ (k - p.2.card))
            = ∑ _x : Fin k → Fin N, ∑ _w : (p.1ᶜ : Finset (Fin k)) → Fin N,
                (c₀ * (Fintype.card Ω : ℝ) * (N : ℝ) ^ (k - p.2.card)) := by
              simp_rw [Finset.sum_const, Finset.card_univ, hcx, hcw, nsmul_eq_mul, Nat.cast_pow]
              ring
          _ ≤ _ := Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun w _ ↦ hbound p hp x w

private lemma far_tuples_of_alphaZTwo {k N M M' ℓ t₁ t₂ : ℕ} {δ β c₀ : ℝ}
    (hk : 0 < k) (hN : 0 < N) (hM : 0 < M)
    (heps : 2 * (k : ℝ) ^ 2 / (M' : ℝ) < Real.exp (-2 * δ * (k : ℝ)))
    (hδ_exp : Real.exp (-δ * (k : ℝ)) ≤ c₀)
    (hδ_log : β / Real.log (k : ℝ) ≤ ((ℓ : ℝ) - 1) / (k : ℝ))
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (hc₀ : c₀ ≤ alphaZTwo t₁ t₂ f)
    (hsupp : ∀ x, ℓ ≤ (Finset.univ.filter fun i ↦ f x i ≠ ⟨0, hM⟩).card)
    (hbal : ∀ i b a, a ≠ ⟨0, hM⟩ →
      ((Finset.univ.filter fun x ↦ x i = b ∧ f x i = a).card : ℝ) ≤
        (2 * (k : ℝ) / (M' : ℝ)) * (N : ℝ) ^ (k - 1)) :
    Real.exp (-δ * (k : ℝ)) ≤ alphaZTwo t₁ t₂ f ∧
      IsEpsDeltaFar ((alphaZTwo t₁ t₂ f) ^ 2) (β / Real.log (k : ℝ)) f := by
  have hsq : Real.exp (-2 * δ * (k : ℝ)) ≤ (alphaZTwo t₁ t₂ f) ^ 2 := by
    rw [show Real.exp (-2 * δ * (k : ℝ)) = Real.exp (-δ * (k : ℝ)) ^ 2 by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (hδ_exp.trans hc₀) 2
  exact ⟨hδ_exp.trans hc₀, far_tuples_eff hk hN hM (heps.trans_le hsq) hδ_log f hsupp hbal⟩

private lemma emb_heq {α β : Type*} {S₁ S₂ : Finset β} (hS : S₁ = S₂)
    (a : α ↪ S₁) (b : α ↪ S₂) (h : ∀ x, (a x).1 = (b x).1) : HEq a b := by
  subst hS; exact heq_of_eq (DFunLike.ext a b fun x ↦ Subtype.ext (h x))

private lemma card_emb_split_first {k ℓ : ℕ} (A : Finset (Fin k)) :
    (Finset.univ.filter fun π : Fin (ℓ + ℓ) ↪ Fin k ↦
      ∀ r : Fin ℓ, π (Fin.castAdd ℓ r) ∈ A).card =
      Nat.descFactorial A.card ℓ * Nat.descFactorial (k - ℓ) ℓ := by
  classical
  let restSet (π₁ : Fin ℓ ↪ A) : Finset (Fin k) :=
    ((Finset.univ : Finset (Fin ℓ)).image fun r ↦ (π₁ r).1)ᶜ
  have hrest_card : ∀ π₁ : Fin ℓ ↪ A, (restSet π₁).card = k - ℓ := fun π₁ ↦ by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _
      (fun _ _ h ↦ π₁.injective (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]
  let toF (p : {π : Fin (ℓ + ℓ) ↪ Fin k // ∀ r : Fin ℓ, π (Fin.castAdd ℓ r) ∈ A}) :
      Σ (π₁ : Fin ℓ ↪ A), (Fin ℓ ↪ restSet π₁) :=
    ⟨⟨fun r ↦ ⟨p.1 (Fin.castAdd ℓ r), p.2 r⟩, fun _ _ h ↦ Fin.ext (by
      have hv := congrArg Fin.val (p.1.injective (congrArg Subtype.val h))
      simp only [Fin.val_castAdd] at hv; omega)⟩,
     ⟨fun r ↦ ⟨p.1 (Fin.natAdd ℓ r), by
        simp only [restSet, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
          not_exists]
        intro r' hr'; have hv := congrArg Fin.val (p.1.injective hr')
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega⟩,
      fun _ _ h ↦ Fin.ext (by
        have hv := congrArg Fin.val (p.1.injective (congrArg Subtype.val h))
        simp only [Fin.val_natAdd] at hv; omega)⟩⟩
  let invF (q : Σ (π₁ : Fin ℓ ↪ A), (Fin ℓ ↪ restSet π₁)) :
      {π : Fin (ℓ + ℓ) ↪ Fin k // ∀ r : Fin ℓ, π (Fin.castAdd ℓ r) ∈ A} :=
    ⟨⟨fun idx ↦ if h : idx.1 < ℓ then (q.1 ⟨idx.1, h⟩).1 else (q.2 ⟨idx.1 - ℓ, by omega⟩).1,
      fun i₁ i₂ heq ↦ by
        by_cases h1 : i₁.1 < ℓ <;> by_cases h2 : i₂.1 < ℓ <;>
          simp only [h1, h2, ↓reduceDIte] at heq
        · exact Fin.ext (by simpa using congrArg Fin.val (q.1.injective (Subtype.ext heq)))
        · have hm := (q.2 ⟨i₂.1 - ℓ, by omega⟩).2
          simp only [restSet, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
            not_exists] at hm; exact (hm ⟨i₁.1, h1⟩ heq).elim
        · have hm := (q.2 ⟨i₁.1 - ℓ, by omega⟩).2
          simp only [restSet, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
            not_exists] at hm; exact (hm ⟨i₂.1, h2⟩ heq.symm).elim
        · have hv := congrArg Fin.val (q.2.injective (Subtype.ext heq))
          dsimp only at hv
          exact Fin.ext (by omega)⟩,
     fun r ↦ by
       have hlt : (Fin.castAdd ℓ r).1 < ℓ := r.2
       change (if h : (Fin.castAdd ℓ r).1 < ℓ then (q.1 ⟨(Fin.castAdd ℓ r).1, h⟩).1
         else (q.2 ⟨(Fin.castAdd ℓ r).1 - ℓ, by omega⟩).1) ∈ A
       simp only [hlt, ↓reduceDIte]
       exact (q.1 ⟨(Fin.castAdd ℓ r).1, hlt⟩).2⟩
  let e : {π : Fin (ℓ + ℓ) ↪ Fin k // ∀ r : Fin ℓ, π (Fin.castAdd ℓ r) ∈ A} ≃
      Σ (π₁ : Fin ℓ ↪ A), (Fin ℓ ↪ restSet π₁) :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨π, _⟩ ↦ by
        apply Subtype.ext; ext idx; dsimp only [toF, invF]
        by_cases h : idx.1 < ℓ
        · simp [h, Fin.castAdd]
        · change (if h : idx.1 < ℓ then (π (Fin.castAdd ℓ ⟨idx.1, h⟩))
            else (π (Fin.natAdd ℓ ⟨idx.1 - ℓ, by omega⟩))).1 = (π idx).1
          simp only [h, ↓reduceDIte]; congr 2; ext; simp; omega
      right_inv := fun ⟨π₁, π₂⟩ ↦ by
        have h1 : (toF (invF ⟨π₁, π₂⟩)).1 = π₁ := by
          refine Function.Embedding.ext fun r ↦ Subtype.ext ?_
          change (if h : (Fin.castAdd ℓ r).1 < ℓ then (π₁ ⟨(Fin.castAdd ℓ r).1, h⟩).1
            else (π₂ ⟨(Fin.castAdd ℓ r).1 - ℓ, by omega⟩).1) = (π₁ r).1
          have hlt : (Fin.castAdd ℓ r).1 < ℓ := r.2
          simp only [hlt, ↓reduceDIte]
          rfl
        refine Sigma.ext h1 (emb_heq (congrArg restSet h1) _ _ fun r ↦ ?_)
        change (if h : (Fin.natAdd ℓ r).1 < ℓ then (π₁ ⟨(Fin.natAdd ℓ r).1, h⟩).1
          else (π₂ ⟨(Fin.natAdd ℓ r).1 - ℓ, by omega⟩).1) = (π₂ r).1
        have hlt : ¬ (Fin.natAdd ℓ r).1 < ℓ := by simp
        simp only [hlt, ↓reduceDIte]
        exact congrArg (fun idx ↦ (π₂ idx).1) (Fin.ext (by simp)) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [Fintype.card_embedding_eq, Fintype.card_coe, hrest_card, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe,
    Fintype.card_fin, smul_eq_mul]

/-! ### Claim 59 (Lower Bound for Test 5) -/

private lemma claim59_case1 {k N M M' t₁ t₂ ℓ : ℕ} {δ β : ℝ}
    (hk : 10 * ℓ ≤ k) (hℓ : 2 ≤ ℓ) (ht1 : 5 * t₁ ≤ 2 * k) (ht2 : t₂ ≤ t₁) (ht12 : t₁ + t₂ ≤ k)
    (hM' : 3 ≤ M') (hM'N : M' ≤ N) (hM'M : M' ≤ M)
    (heps : 2 * (k : ℝ) ^ 2 / (M' : ℝ) < Real.exp (-2 * δ * (k : ℝ)))
    (hδ_exp : Real.exp (-δ * (k : ℝ)) ≤ (1 / 10 : ℝ) ^ (3 * ℓ))
    (hδ_log : β / Real.log (k : ℝ) ≤ ((ℓ : ℝ) - 1) / (k : ℝ)) :
    ∃ f : (Fin k → Fin N) → (Fin k → Fin M),
      Real.exp (-δ * (k : ℝ)) ≤ alphaZTwo t₁ t₂ f ∧
      IsEpsDeltaFar ((alphaZTwo t₁ t₂ f) ^ 2) (β / Real.log (k : ℝ)) f := by
  classical
  have hkpos : 0 < k := by omega
  have hNpos : 0 < N := by omega
  have hMpos : 0 < M := by omega
  let Choice := {I : Finset (Fin k) // I.card = ℓ}
  have hChoice_ne : Nonempty Choice := ⟨⟨intervalFinset k 0 ℓ (by omega), intervalFinset_card _⟩⟩
  let master : Choice → Fin k := fun I ↦
    I.1ᶜ.min' (Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega))
  have hmaster_not_mem : ∀ I : Choice, master I ∉ I.1 := fun I ↦
    Finset.mem_compl.mp (Finset.min'_mem I.1ᶜ _)
  let mkF : ((Fin k → Fin N) → Choice) → (Fin k → Fin N) → (Fin k → Fin M) := fun c x i ↦
    if i ∈ (c x).1 then Fin.castLE hM'M (balancedMaster N M' (by omega) (x (master (c x))))
    else ⟨0, hMpos⟩
  let Ω := (Fin k → Fin N) → Choice
  have hChoice_card : Fintype.card Choice = Nat.choose k ℓ := by
    let e : Choice ≃ ((Finset.univ : Finset (Fin k)).powersetCard ℓ) :=
      { toFun := fun I ↦ ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩⟩
        invFun := fun I ↦ ⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hChoice_pos : 0 < Fintype.card Choice := Fintype.card_pos
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have havg : (1 / 10 : ℝ) ^ (3 * ℓ) ≤ uniformAvg (fun c : Ω ↦ alphaZTwo t₁ t₂ (mkF c)) := by
    refine avg_alphaZTwo_ge hNpos ht12 mkF fun p hp x w ↦ ?_
    have hp' := Finset.mem_filter.mp hp
    have hA : p.1.card = t₁ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp'.1).1).2
    have hB : p.2.card = t₂ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp'.1).2).2
    let C := (p.1 ∪ p.2)ᶜ
    have hC_card : k ≤ 5 * C.card := by
      have := (Finset.card_union_le p.1 p.2).trans (by omega : p.1.card + p.2.card ≤ t₁ + t₂)
      have := Finset.card_compl C; rw [compl_compl, Fintype.card_fin] at this; omega
    let Good : Finset Choice := Finset.univ.filter fun I : Choice ↦ I.1 ⊆ C
    have hGood_card : Good.card = Nat.choose C.card ℓ := by
      let e : {I : Choice // I ∈ Good} ≃ C.powersetCard ℓ :=
        { toFun := fun ⟨I, hI⟩ ↦ ⟨I.1, Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hI).2,
          I.2⟩⟩
          invFun := fun I ↦ ⟨⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp I.2).1⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard]
    have hratio : (1 / 10 : ℝ) ^ ℓ ≤ (Good.card : ℝ) / (Fintype.card Choice : ℝ) := by
      rw [hGood_card, hChoice_card]
      refine choose_div_ge (Finset.card_le_univ C |>.trans_eq (Fintype.card_fin k))
        (by omega) (by norm_num) fun r _ ↦ ?_
      have : (k : ℝ) ≤ 10 * ((C.card - r : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k ≤ 10 * (C.card - r))
      linarith
    have hratio_le_one : (Good.card : ℝ) / (Fintype.card Choice : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hChoice_pos)]; exact_mod_cast Finset.card_le_univ Good
    have hinner : ∀ u : (p.2ᶜ : Finset (Fin k)) → Fin N,
        (1 / 10 : ℝ) ^ (3 * ℓ) * (Fintype.card Ω : ℝ) ≤
          ∑ c : Ω,
            let y := glueTuple p.1 (restrictTuple p.1 x) w
            let z := glueTuple p.2 (restrictTuple p.2 y) u
            if restrictTuple p.1 (mkF c x) = restrictTuple p.1 (mkF c y) ∧
                restrictTuple p.2 (mkF c z) = restrictTuple p.2 (mkF c y)
            then (1 : ℝ) else 0 := by
      intro u
      let y := glueTuple p.1 (restrictTuple p.1 x) w
      let z := glueTuple p.2 (restrictTuple p.2 y) u
      let S : Finset (Fin k → Fin N) := {x, y, z}
      let G := Finset.univ.filter fun c : Ω ↦ ∀ v ∈ S, c v ∈ Good
      have hS_le : S.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
      have hG_card : (1 / 10 : ℝ) ^ (3 * ℓ) * (Fintype.card Ω : ℝ) ≤ (G.card : ℝ) := by
        rw [← le_div_iff₀ hΩ_pos, card_fun_filter_forall hChoice_pos S Good]
        calc (1 / 10 : ℝ) ^ (3 * ℓ) = ((1 / 10 : ℝ) ^ ℓ) ^ 3 := by rw [← pow_mul, mul_comm ℓ 3]
          _ ≤ ((Good.card : ℝ) / (Fintype.card Choice : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hratio 3
          _ ≤ ((Good.card : ℝ) / (Fintype.card Choice : ℝ)) ^ S.card :=
              pow_le_pow_of_le_one (by positivity) hratio_le_one hS_le
      refine hG_card.trans ?_
      calc (G.card : ℝ) = ∑ _c ∈ G, (1 : ℝ) := by simp
        _ ≤ ∑ c ∈ G, if restrictTuple p.1 (mkF c x) = restrictTuple p.1 (mkF c y) ∧
                restrictTuple p.2 (mkF c z) = restrictTuple p.2 (mkF c y) then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun c hc ↦ ?_
            have hcS := (Finset.mem_filter.mp hc).2
            have hxC := (Finset.mem_filter.mp (hcS x (by simp [S]))).2
            have hyC := (Finset.mem_filter.mp (hcS y (by simp [S]))).2
            have hzC := (Finset.mem_filter.mp (hcS z (by simp [S]))).2
            have hpass : restrictTuple p.1 (mkF c x) = restrictTuple p.1 (mkF c y) ∧
                restrictTuple p.2 (mkF c z) = restrictTuple p.2 (mkF c y) := by
              constructor <;> funext ⟨i, hi⟩
              · have hx1 : i ∉ (c x).1 := fun h ↦
                  (Finset.mem_compl.mp (hxC h)) (Finset.mem_union_left _ hi)
                have hy1 : i ∉ (c y).1 := fun h ↦
                  (Finset.mem_compl.mp (hyC h)) (Finset.mem_union_left _ hi)
                change mkF c x i = mkF c y i
                simp [mkF, hx1, hy1]
              · have hz1 : i ∉ (c z).1 := fun h ↦
                  (Finset.mem_compl.mp (hzC h)) (Finset.mem_union_right _ hi)
                have hy1 : i ∉ (c y).1 := fun h ↦
                  (Finset.mem_compl.mp (hyC h)) (Finset.mem_union_right _ hi)
                change mkF c z i = mkF c y i
                simp [mkF, hz1, hy1]
            simp [hpass]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
              (fun _ _ _ ↦ by split_ifs <;> norm_num)
    have hcu : Fintype.card ((p.2ᶜ : Finset (Fin k)) → Fin N) = N ^ (k - p.2.card) := by
      rw [Fintype.card_fun, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin]
    calc (1 / 10 : ℝ) ^ (3 * ℓ) * (Fintype.card Ω : ℝ) * (N : ℝ) ^ (k - p.2.card)
        = ∑ _u : (p.2ᶜ : Finset (Fin k)) → Fin N,
            ((1 / 10 : ℝ) ^ (3 * ℓ) * (Fintype.card Ω : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, hcu, nsmul_eq_mul, Nat.cast_pow]; ring
      _ ≤ _ := Finset.sum_le_sum fun u _ ↦ hinner u
  obtain ⟨c, hc⟩ := exists_le_of_le_uniformAvg havg
  refine ⟨mkF c, far_tuples_of_alphaZTwo hkpos hNpos hMpos heps hδ_exp hδ_log (mkF c) hc
    (fun x ↦ ?_) ?_⟩
  · have hset : (Finset.univ.filter fun i : Fin k ↦ mkF c x i ≠ ⟨0, hMpos⟩) = (c x).1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkF]
      split_ifs with hi
      · exact ⟨fun _ ↦ hi, fun _ h0 ↦ balancedMaster_ne_zero N M' (by omega) _
          (Fin.ext (by simpa using congrArg Fin.val h0))⟩
      · simp [hi]
    rw [hset, (c x).2]
  · refine tuple_erase_fiber_card_le (by omega) hMpos hM' hM'N hM'M (mkF c) fun x i ↦ ?_
    by_cases hi : i ∈ (c x).1
    · exact Or.inr ⟨master (c x), fun h ↦ hmaster_not_mem (c x) (h ▸ hi), by simp [mkF, hi]⟩
    · exact Or.inl (by simp [mkF, hi])

private lemma claim59_case2 {k N M M' t₁ t₂ ℓ : ℕ} {δ β : ℝ}
    (hk : 10 * ℓ ≤ k) (hℓ : 2 ≤ ℓ) (ht1 : 2 * k < 5 * t₁) (ht2 : 2 * t₂ ≤ k)
    (ht12 : t₁ + t₂ ≤ k) (hN : 4 ≤ N) (hM' : 3 ≤ M') (hM'N : M' ≤ N) (hM'M : M' ≤ M)
    (heps : 2 * (k : ℝ) ^ 2 / (M' : ℝ) < Real.exp (-2 * δ * (k : ℝ)))
    (hδ_exp : Real.exp (-δ * (k : ℝ)) ≤
      (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (2 * ℓ) * (k : ℝ) ^ (-(2 * (ℓ : ℕ) : ℤ)) *
        (3 / 10 : ℝ) ^ ℓ)
    (hδ_log : β / Real.log (k : ℝ) ≤ ((ℓ : ℝ) - 1) / (k : ℝ)) :
    ∃ f : (Fin k → Fin N) → (Fin k → Fin M),
      Real.exp (-δ * (k : ℝ)) ≤ alphaZTwo t₁ t₂ f ∧
      IsEpsDeltaFar ((alphaZTwo t₁ t₂ f) ^ 2) (β / Real.log (k : ℝ)) f := by
  classical
  have hkpos : 0 < k := by omega
  have hNpos : 0 < N := by omega
  have hMpos : 0 < M := by omega
  let Choice := Fin (ℓ + ℓ) ↪ Fin k
  have hChoice_ne : Nonempty Choice := ⟨Fin.castLEEmb (by omega : ℓ + ℓ ≤ k)⟩
  let mkF : ((Fin k → Fin N) → Choice) → (Fin k → Fin N) → (Fin k → Fin M) := fun c x i ↦
    if h : ∃ r : Fin ℓ, (c x) (Fin.castAdd ℓ r) = i then
      Fin.castLE hM'M (balancedMaster N M' (by omega)
        (x ((c x) (Fin.natAdd ℓ (Classical.choose h)))))
    else ⟨0, hMpos⟩
  let Ω := (Fin k → Fin N) → Choice
  have hChoice_card : Fintype.card Choice = Nat.descFactorial k (ℓ + ℓ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hChoice_pos : 0 < Fintype.card Choice := Fintype.card_pos
  have hC_posR : (0 : ℝ) < (Fintype.card Choice : ℝ) := by exact_mod_cast hChoice_pos
  have hChoice_le_pow : (Fintype.card Choice : ℝ) ≤ (k : ℝ) ^ (2 * ℓ) := by
    rw [hChoice_card, descFactorial_eq_prod_range, show ℓ + ℓ = 2 * ℓ by omega]; push_cast
    calc ∏ r ∈ Finset.range (2 * ℓ), ((k - r : ℕ) : ℝ)
        ≤ ∏ _r ∈ Finset.range (2 * ℓ), (k : ℝ) :=
          prod_range_le_prod_range (fun _ _ ↦ Nat.cast_nonneg _)
            (fun r _ ↦ by exact_mod_cast Nat.sub_le k r)
      _ = (k : ℝ) ^ (2 * ℓ) := by rw [Finset.prod_const, Finset.card_range]
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have havg : (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (2 * ℓ) * (k : ℝ) ^ (-(2 * (ℓ : ℕ) : ℤ)) *
      (3 / 10 : ℝ) ^ ℓ ≤ uniformAvg (fun c : Ω ↦ alphaZTwo t₁ t₂ (mkF c)) := by
    refine avg_alphaZTwo_ge hNpos ht12 mkF fun p hp x w ↦ ?_
    have hp' := Finset.mem_filter.mp hp
    have hAB : Disjoint p.1 p.2 := hp'.2
    have hA : p.1.card = t₁ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp'.1).1).2
    have hB : p.2.card = t₂ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp'.1).2).2
    let G₁ := Finset.univ.filter fun π : Choice ↦ ∀ r : Fin (ℓ + ℓ), π r ∈ p.1
    let G₃ := Finset.univ.filter fun π : Choice ↦ ∀ r : Fin ℓ, π (Fin.castAdd ℓ r) ∈ p.2ᶜ
    have hG1 : (1 / 5 : ℝ) ^ (2 * ℓ) ≤ (G₁.card : ℝ) / (Fintype.card Choice : ℝ) := by
      let e : {π : Choice // ∀ r : Fin (ℓ + ℓ), π r ∈ p.1} ≃ (Fin (ℓ + ℓ) ↪ p.1) :=
        { toFun := fun ⟨π, hπ⟩ ↦ ⟨fun r ↦ ⟨π r, hπ r⟩,
          fun _ _ h ↦ π.injective (congrArg Subtype.val h)⟩
          invFun := fun π' ↦ ⟨⟨fun r ↦ (π' r).1, fun _ _ h ↦ π'.injective (Subtype.ext h)⟩,
            fun r ↦ (π' r).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [show G₁.card = Nat.descFactorial t₁ (ℓ + ℓ) by
          rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq,
            Fintype.card_coe, Fintype.card_fin, hA],
        hChoice_card, show ℓ + ℓ = 2 * ℓ by omega]
      refine descFactorial_div_ge (hA ▸ Finset.card_le_univ p.1 |>.trans_eq (Fintype.card_fin k))
        (by omega) (by norm_num) fun r _ ↦ ?_
      have : (k : ℝ) ≤ 5 * ((t₁ - r : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 5 * (t₁ - r))
      linarith
    have hG3 : (3 / 10 : ℝ) ^ ℓ ≤ (G₃.card : ℝ) / (Fintype.card Choice : ℝ) := by
      have hnum : G₃.card = Nat.descFactorial p.2ᶜ.card ℓ * Nat.descFactorial (k - ℓ) ℓ :=
        card_emb_split_first p.2ᶜ
      have hden : Fintype.card Choice = Nat.descFactorial k ℓ * Nat.descFactorial (k - ℓ) ℓ := by
        have h := card_emb_split_first (ℓ := ℓ) (Finset.univ : Finset (Fin k))
        have hfilt : (Finset.univ.filter fun π : Choice ↦
            ∀ r : Fin ℓ, π (Fin.castAdd ℓ r) ∈ (Finset.univ : Finset (Fin k))) = Finset.univ := by
          ext; simp
        rwa [hfilt, Finset.card_univ, Finset.card_univ, Fintype.card_fin] at h
      rw [hnum, hden]; push_cast
      have hkl : (0 : ℝ) < (Nat.descFactorial (k - ℓ) ℓ : ℝ) := by
        exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
      rw [mul_div_mul_right _ _ hkl.ne']
      have hBc : p.2ᶜ.card = k - t₂ := by rw [Finset.card_compl, Fintype.card_fin, hB]
      refine descFactorial_div_ge (Finset.card_le_univ p.2ᶜ |>.trans_eq (Fintype.card_fin k))
        (by omega) (by norm_num) fun r _ ↦ ?_
      have : 3 * (k : ℝ) ≤ 10 * ((p.2ᶜ.card - r : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 * k ≤ 10 * (p.2ᶜ.card - r))
      linarith
    have hprob_ge : (1 / 5 : ℝ) ^ (2 * ℓ) * (k : ℝ) ^ (-(2 * (ℓ : ℕ) : ℤ)) *
        (3 / 10 : ℝ) ^ ℓ ≤ ((G₁.card : ℝ) * (G₃.card : ℝ)) / (Fintype.card Choice : ℝ) ^ 3 := by
      rw [show (k : ℝ) ^ (-(2 * (ℓ : ℕ) : ℤ)) = 1 / (k : ℝ) ^ (2 * ℓ) by
        rw [zpow_neg, one_div]; norm_cast]
      calc (1 / 5 : ℝ) ^ (2 * ℓ) * (1 / (k : ℝ) ^ (2 * ℓ)) * (3 / 10 : ℝ) ^ ℓ
          ≤ ((G₁.card : ℝ) / (Fintype.card Choice : ℝ)) * (1 / (Fintype.card Choice : ℝ)) *
              ((G₃.card : ℝ) / (Fintype.card Choice : ℝ)) :=
            mul_le_mul (mul_le_mul hG1 (one_div_le_one_div_of_le hC_posR hChoice_le_pow)
              (by positivity) (by positivity)) hG3 (by positivity) (by positivity)
        _ = ((G₁.card : ℝ) * (G₃.card : ℝ)) / (Fintype.card Choice : ℝ) ^ 3 := by ring
    let y := glueTuple p.1 (restrictTuple p.1 x) w
    let bad := Finset.univ.filter fun u : (p.2ᶜ : Finset (Fin k)) → Fin N ↦
      glueTuple p.2 (restrictTuple p.2 y) u = x ∨ glueTuple p.2 (restrictTuple p.2 y) u = y
    have hbad_le : bad.card ≤ 2 := by
      refine (Finset.card_le_card (t := {restrictTuple p.2ᶜ x, restrictTuple p.2ᶜ y})
        fun u hu ↦ ?_).trans Finset.card_le_two
      rcases (Finset.mem_filter.mp hu).2 with h | h
      · rw [← h, restrictTuple_glueTuple_right]; exact Finset.mem_insert_self _ _
      · rw [← h, restrictTuple_glueTuple_right]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    let U := Finset.univ.filter fun u : (p.2ᶜ : Finset (Fin k)) → Fin N ↦
      glueTuple p.2 (restrictTuple p.2 y) u ≠ x ∧ glueTuple p.2 (restrictTuple p.2 y) u ≠ y
    have hU_card : (1 / 2 : ℝ) * (N : ℝ) ^ (k - p.2.card) ≤ (U.card : ℝ) := by
      rw [show U = badᶜ by ext u; simp [U, bad, not_or], Finset.card_compl, Fintype.card_fun,
        Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin]
      have hpow4 : 4 ≤ N ^ (k - p.2.card) :=
        le_trans hN (Nat.le_self_pow (by omega : k - p.2.card ≠ 0) N)
      have hreal : (N : ℝ) ^ (k - p.2.card) ≤
          2 * ((N ^ (k - p.2.card) - bad.card : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N ^ (k - p.2.card) ≤ 2 * (N ^ (k - p.2.card) - bad.card))
      linarith
    have hterm : ∀ u ∈ U,
        (1 / 5 : ℝ) ^ (2 * ℓ) * (k : ℝ) ^ (-(2 * (ℓ : ℕ) : ℤ)) * (3 / 10 : ℝ) ^ ℓ *
            (Fintype.card Ω : ℝ) ≤
          ∑ c : Ω, let z := glueTuple p.2 (restrictTuple p.2 y) u
            if restrictTuple p.1 (mkF c x) = restrictTuple p.1 (mkF c y) ∧
                restrictTuple p.2 (mkF c z) = restrictTuple p.2 (mkF c y)
            then (1 : ℝ) else 0 := by
      intro u hu; obtain ⟨hzx, hzy⟩ := (Finset.mem_filter.mp hu).2
      let z := glueTuple p.2 (restrictTuple p.2 y) u
      let G := Finset.univ.filter fun c : Ω ↦ c x ∈ G₁ ∧ c y = c x ∧ c z ∈ G₃
      have hG_le : (1 / 5 : ℝ) ^ (2 * ℓ) * (k : ℝ) ^ (-(2 * (ℓ : ℕ) : ℤ)) *
          (3 / 10 : ℝ) ^ ℓ * (Fintype.card Ω : ℝ) ≤ (G.card : ℝ) := by
        rw [← le_div_iff₀ hΩ_pos]
        exact hprob_ge.trans (card_fun_filter_match hChoice_pos hzx hzy G₁ G₃)
      refine hG_le.trans ?_
      calc (G.card : ℝ) = ∑ _c ∈ G, (1 : ℝ) := by simp
        _ ≤ ∑ c ∈ G, if restrictTuple p.1 (mkF c x) = restrictTuple p.1 (mkF c y) ∧
                restrictTuple p.2 (mkF c z) = restrictTuple p.2 (mkF c y) then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun c hc ↦ ?_
            obtain ⟨hc1, hc2, hc3⟩ := (Finset.mem_filter.mp hc).2
            have hc1' := (Finset.mem_filter.mp hc1).2
            have hc3' := (Finset.mem_filter.mp hc3).2
            have hpass : restrictTuple p.1 (mkF c x) = restrictTuple p.1 (mkF c y) ∧
                restrictTuple p.2 (mkF c z) = restrictTuple p.2 (mkF c y) := by
              constructor <;> funext ⟨i, hi⟩
              · change mkF c x i = mkF c y i
                simp only [mkF, hc2]; split_ifs with hex
                · dsimp only [y]; rw [glueTuple_eq_of_mem p.1 x w (hc1' _)]
                · rfl
              · have hni_y : ¬ ∃ r : Fin ℓ, (c y) (Fin.castAdd ℓ r) = i := by
                  rintro ⟨r, hr⟩; exact Finset.disjoint_left.mp hAB (hr ▸ hc2 ▸ hc1' _) hi
                have hni_z : ¬ ∃ r : Fin ℓ, (c z) (Fin.castAdd ℓ r) = i := by
                  rintro ⟨r, hr⟩; exact Finset.mem_compl.mp (hr ▸ hc3' r) hi
                change mkF c z i = mkF c y i
                simp [mkF, hni_y, hni_z]
            simp [hpass]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
              (fun _ _ _ ↦ by split_ifs <;> norm_num)
    calc (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (2 * ℓ) * (k : ℝ) ^ (-(2 * (ℓ : ℕ) : ℤ)) *
            (3 / 10 : ℝ) ^ ℓ * (Fintype.card Ω : ℝ) * (N : ℝ) ^ (k - p.2.card)
        = (1 / 2 : ℝ) * (N : ℝ) ^ (k - p.2.card) *
            ((1 / 5 : ℝ) ^ (2 * ℓ) * (k : ℝ) ^ (-(2 * (ℓ : ℕ) : ℤ)) * (3 / 10 : ℝ) ^ ℓ *
              (Fintype.card Ω : ℝ)) := by ring
      _ ≤ (U.card : ℝ) * _ := mul_le_mul_of_nonneg_right hU_card (by positivity)
      _ = ∑ _u ∈ U, _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ U, ∑ c : Ω, _ := Finset.sum_le_sum hterm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
            (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp only; split_ifs <;> norm_num)
  obtain ⟨c, hc⟩ := exists_le_of_le_uniformAvg havg
  refine ⟨mkF c, far_tuples_of_alphaZTwo hkpos hNpos hMpos heps hδ_exp hδ_log (mkF c) hc
    (fun x ↦ ?_) ?_⟩
  · let S : Finset (Fin k) :=
      (Finset.univ : Finset (Fin ℓ)).image fun r ↦ (c x) (Fin.castAdd ℓ r)
    have hSc : S.card = ℓ := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val ((c x).injective h); simp only [Fin.val_castAdd] at this; omega)),
        Finset.card_univ, Fintype.card_fin]
    refine hSc ▸ Finset.card_le_card fun i hi ↦ ?_
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hi
    have hex : ∃ r' : Fin ℓ, (c x) (Fin.castAdd ℓ r') = i := ⟨r, hr⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    simp only [mkF, hex, ↓reduceDIte]
    exact fun h0 ↦ balancedMaster_ne_zero N M' (by omega) _
      (Fin.ext (by simpa using congrArg Fin.val h0))
  · refine tuple_erase_fiber_card_le (by omega) hMpos hM' hM'N hM'M (mkF c) fun x i ↦ ?_
    by_cases hex : ∃ r : Fin ℓ, (c x) (Fin.castAdd ℓ r) = i
    · refine Or.inr ⟨(c x) (Fin.natAdd ℓ (Classical.choose hex)), fun heq ↦ ?_, by
        simp only [mkF, hex, ↓reduceDIte]⟩
      have hv := congrArg Fin.val ((c x).injective (heq.trans (Classical.choose_spec hex).symm))
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
    · exact Or.inl (by simp only [mkF, hex, ↓reduceDIte])

/-- Section 6, Claim 59: Lower bound for Test 5 (`Z(t₁, t₂)`). For every `δ > 0`, there exist
`β > 0` and `k₀` such that for all `k ≥ k₀` and `t₁ + t₂ ≤ k`, for all sufficiently large `N, M`
there is `f : [N]^k → [M]^k` with `alphaZTwo t₁ t₂ f ≥ exp (-δ k)` that is
`(alphaZTwo(t₁, t₂, f)^2, β / log k)`-far from every direct product function. -/
theorem claim59 {δ : ℝ} (hδ : 0 < δ) :
    ∃ β > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t₁ t₂ : ℕ, t₁ + t₂ ≤ k →
      ∃ N₀ M₀ : ℕ, ∀ N ≥ N₀, ∀ M ≥ M₀,
        ∃ f : (Fin k → Fin N) → (Fin k → Fin M),
          Real.exp (-δ * (k : ℝ)) ≤ alphaZTwo t₁ t₂ f ∧
          IsEpsDeltaFar ((alphaZTwo t₁ t₂ f) ^ 2) (β / Real.log (k : ℝ)) f := by
  let β : ℝ := min (1 / 20) (δ / 24)
  have hβpos : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ1 : β ≤ 1 / 20 := min_le_left _ _
  have hβ2 : β ≤ δ / 24 := min_le_right _ _
  let k₀ : ℕ := max 40 (max (Nat.ceil (72 / δ) + 1) (Nat.ceil ((32 / δ) ^ 2) + 1))
  refine ⟨β, hβpos, k₀, fun k hk t₁ t₂ ht12 ↦ ?_⟩
  let M₀ : ℕ := Nat.ceil (2 * (k : ℝ) ^ 2 * Real.exp (2 * δ * (k : ℝ))) + 4
  refine ⟨M₀, M₀, fun N hN M hM ↦ ?_⟩
  let M' : ℕ := min M N
  have hM'_ge : M₀ ≤ M' := le_min hM hN
  have hM'3 : 3 ≤ M' := by omega
  have hN4 : 4 ≤ N := by omega
  have hM'N : M' ≤ N := min_le_right M N
  have hM'M : M' ≤ M := min_le_left M N
  have hk40 : 40 ≤ k := le_trans (le_max_left _ _) hk
  have hlog_gt1 : 1 < Real.log (k : ℝ) :=
    log_three_gt_one.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ k)))
  have hlog_pos : 0 < Real.log (k : ℝ) := zero_lt_one.trans hlog_gt1
  let ℓ : ℕ := Nat.floor (β * (k : ℝ) / Real.log (k : ℝ)) + 2
  have hℓ2 : 2 ≤ ℓ := by omega
  have hℓ_le_real : (ℓ : ℝ) ≤ β * (k : ℝ) / Real.log (k : ℝ) + 2 := by
    have := Nat.floor_le (by positivity : 0 ≤ β * (k : ℝ) / Real.log (k : ℝ))
    simp only [ℓ, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hℓ_k : (ℓ : ℝ) ≤ β * (k : ℝ) + 2 := by
    have : β * (k : ℝ) / Real.log (k : ℝ) ≤ β * (k : ℝ) := div_le_self (by positivity) hlog_gt1.le
    linarith
  have hℓ_le_k : 10 * ℓ ≤ k := by
    have : β * (k : ℝ) ≤ (1 / 20) * (k : ℝ) := mul_le_mul_of_nonneg_right hβ1 (Nat.cast_nonneg k)
    have : (40 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk40
    exact_mod_cast (by linarith : (10 * ℓ : ℝ) ≤ (k : ℝ))
  have hδ_log : β / Real.log (k : ℝ) ≤ ((ℓ : ℝ) - 1) / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hfl := Nat.lt_floor_add_one (β * (k : ℝ) / Real.log (k : ℝ))
    have h1 : β * (k : ℝ) / Real.log (k : ℝ) ≤ (ℓ : ℝ) - 1 := by
      simp only [ℓ, Nat.cast_add, Nat.cast_ofNat]; linarith
    rw [div_le_div_iff₀ hlog_pos hk_pos]; rw [div_le_iff₀ hlog_pos] at h1; nlinarith
  have heps : 2 * (k : ℝ) ^ 2 / (M' : ℝ) < Real.exp (-2 * δ * (k : ℝ)) := by
    have hexp_pos : 0 < Real.exp (2 * δ * (k : ℝ)) := Real.exp_pos _
    have hceil : 2 * (k : ℝ) ^ 2 * Real.exp (2 * δ * (k : ℝ)) < (M₀ : ℝ) := by
      have := Nat.le_ceil (2 * (k : ℝ) ^ 2 * Real.exp (2 * δ * (k : ℝ)))
      simp only [M₀, Nat.cast_add, Nat.cast_ofNat]; linarith
    have hM'pos : (0 : ℝ) < (M' : ℝ) := by positivity
    have hlt := hceil.trans_le (by exact_mod_cast hM'_ge : (M₀ : ℝ) ≤ (M' : ℝ))
    rw [div_lt_iff₀ hM'pos, show Real.exp (-2 * δ * (k : ℝ)) = (Real.exp (2 * δ * (k : ℝ)))⁻¹ by
      rw [← Real.exp_neg]; ring_nf, inv_mul_eq_div, lt_div_iff₀ hexp_pos]
    exact hlt
  have hk_ceil1 : 72 / δ ≤ (k : ℝ) :=
    (Nat.le_ceil (72 / δ)).trans (by exact_mod_cast (show Nat.ceil (72 / δ) ≤ k by omega))
  have hk_ceil2 : (32 / δ) ^ 2 ≤ (k : ℝ) :=
    (Nat.le_ceil ((32 / δ) ^ 2)).trans (by exact_mod_cast (show Nat.ceil ((32 / δ) ^ 2) ≤
      k by omega))
  have hlog_k_bound : 4 * Real.log (k : ℝ) ≤ (δ / 4) * (k : ℝ) := by
    have hsq := log_le_two_sqrt (by omega : 1 ≤ k)
    have hs : 32 / δ ≤ Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 / δ)]; exact Real.sqrt_le_sqrt hk_ceil2
    have h32 : 32 ≤ δ * Real.sqrt (k : ℝ) := by rw [div_le_iff₀ hδ] at hs; linarith
    have hmul := mul_le_mul_of_nonneg_right h32 (Real.sqrt_nonneg (k : ℝ))
    rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg k)] at hmul; nlinarith
  have h72 : 72 ≤ δ * (k : ℝ) := by rw [div_le_iff₀ hδ] at hk_ceil1; linarith
  have hcase1_exp : Real.exp (-δ * (k : ℝ)) ≤ (1 / 10 : ℝ) ^ (3 * ℓ) := by
    rw [show (1 / 10 : ℝ) ^ (3 * ℓ) = Real.exp (-(3 * (ℓ : ℝ) * Real.log 10)) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
        Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
      congr 1; push_cast; ring]
    apply Real.exp_le_exp.mpr
    have hlog10 : Real.log 10 < 4 := by
      simpa using log_lt_nat_of_lt_two_pow (by norm_num) (by norm_num : (10 : ℝ) < 2 ^ 4)
    have h3 : 3 * (ℓ : ℝ) * Real.log 10 ≤ 12 * β * (k : ℝ) + 24 := by nlinarith
    have h4 : 12 * β * (k : ℝ) ≤ (δ / 2) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
    linarith
  have hcase2_exp : Real.exp (-δ * (k : ℝ)) ≤
      (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (2 * ℓ) * (k : ℝ) ^ (-(2 * (ℓ : ℕ) : ℤ)) *
        (3 / 10 : ℝ) ^ ℓ := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [show (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (2 * ℓ) * (k : ℝ) ^ (-(2 * (ℓ : ℕ) : ℤ)) *
          (3 / 10 : ℝ) ^ ℓ =
        Real.exp (-(Real.log 2 + 2 * (ℓ : ℝ) * Real.log 5 + 2 * (ℓ : ℝ) * Real.log (k : ℝ) +
          (ℓ : ℝ) * Real.log (10 / 3))) by
      have h12 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      have h15 : (1 / 5 : ℝ) ^ (2 * ℓ) = Real.exp (-(2 * (ℓ : ℝ) * Real.log 5)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
          Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
        congr 1; push_cast; ring
      have hkk : (k : ℝ) ^ (-(2 * (ℓ : ℕ) : ℤ)) =
          Real.exp (-(2 * (ℓ : ℝ) * Real.log (k : ℝ))) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos hk_pos]; congr 1; push_cast; ring
      have h310 : (3 / 10 : ℝ) ^ ℓ = Real.exp (-((ℓ : ℝ) * Real.log (10 / 3))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
          show Real.log (3 / 10) = -Real.log (10 / 3) by rw [← Real.log_inv (10 / 3)]; norm_num]
        congr 1; ring
      rw [h12, h15, hkk, h310, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring]
    apply Real.exp_le_exp.mpr
    have hl2 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (by norm_num) two_lt_exp_one
    have hl5 : Real.log 5 < 3 := by
      simpa using log_lt_nat_of_lt_two_pow (by norm_num) (by norm_num : (5 : ℝ) < 2 ^ 3)
    have hl103 : Real.log (10 / 3) < 2 := by
      simpa using log_lt_nat_of_lt_two_pow (by norm_num) (by norm_num : (10 / 3 : ℝ) < 2 ^ 2)
    have hlog_prod : 2 * (ℓ : ℝ) * Real.log (k : ℝ) ≤ 2 * β * (k : ℝ) + 4 * Real.log (k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hℓ_le_real hlog_pos.le
      have h2 : (β * (k : ℝ) / Real.log (k : ℝ) + 2) * Real.log (k : ℝ) =
          β * (k : ℝ) + 2 * Real.log (k : ℝ) := by field_simp [hlog_pos.ne']
      linarith
    have hconst : Real.log 2 + 2 * (ℓ : ℝ) * Real.log 5 + (ℓ : ℝ) * Real.log (10 / 3) ≤
        8 * β * (k : ℝ) + 17 := by
      have : 2 * (ℓ : ℝ) * Real.log 5 + (ℓ : ℝ) * Real.log (10 / 3) ≤ 8 * (ℓ : ℝ) := by nlinarith
      linarith
    have h10β : 10 * β * (k : ℝ) ≤ (δ / 2) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
    linarith
  have hord : ∀ a b : ℕ, b ≤ a → a + b ≤ k →
      ∃ f : (Fin k → Fin N) → (Fin k → Fin M),
        Real.exp (-δ * (k : ℝ)) ≤ alphaZTwo a b f ∧
        IsEpsDeltaFar ((alphaZTwo a b f) ^ 2) (β / Real.log (k : ℝ)) f := by
    intro a b hba hab
    by_cases hsmall : 5 * a ≤ 2 * k
    · exact claim59_case1 hℓ_le_k hℓ2 hsmall hba hab hM'3 hM'N hM'M heps hcase1_exp hδ_log
    · push Not at hsmall
      exact claim59_case2 hℓ_le_k hℓ2 hsmall (by omega) hab hN4 hM'3 hM'N hM'M heps hcase2_exp
        hδ_log
  by_cases hswap : t₂ ≤ t₁
  · exact hord t₁ t₂ hswap ht12
  · push Not at hswap
    obtain ⟨f, hf1, hf2⟩ := hord t₂ t₁ hswap.le (by omega)
    exact ⟨f, by rwa [alphaZTwo_comm t₁ t₂ f], by rwa [alphaZTwo_comm t₁ t₂ f]⟩

end Papers.lipics_ccc_2017_29

end
