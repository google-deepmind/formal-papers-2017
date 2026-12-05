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
import Papers.lipics_ccc_2017_29.LowerBounds

/-!
# Set Lower Bounds and Noisy Direct Product Example (`lipics-ccc-2017-29`)

Formalizes Section 6 Claim 60 (lower bound for Test 6, the Triangle test on sets) and
Section 1 Example 3 (noisy direct product lower bound for Test 1) from Dinur and Livni Navon,
*Exponentially Small Soundness for the Direct Product Z-Test* (LIPIcs CCC 2017,
DOI `10.4230/LIPIcs.CCC.2017.29`), under standard Lean axioms.

## Main results

- `claim60`: exponential-small soundness lower bound for Test 6 (`alphaTriangleSet`).
- `example3_noisy_direct_product`: noisy direct product lower bound for Test 1 (`alphaZ`)
  showing approximate equality is necessary (Section 1, Example 3).
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

/-! ### Shared Elementary Combinatorial and Analytic Helpers -/

private lemma uniformAvg_def' {Ω : Type*} [Fintype Ω] (φ : Ω → ℝ) :
    uniformAvg φ = (∑ x : Ω, φ x) / (Fintype.card Ω : ℝ) := rfl

private lemma exists_le_of_le_uniformAvg {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {φ : Ω → ℝ} {c : ℝ} (hc : c ≤ uniformAvg φ) : ∃ x : Ω, c ≤ φ x := by
  by_contra h; push Not at h
  obtain ⟨x₀, hx₀⟩ := Finset.univ_nonempty (α := Ω)
  have hlt := Finset.sum_lt_sum (fun x _ ↦ (h x).le) ⟨x₀, hx₀, h x₀⟩
  rw [uniformAvg_def', le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := Ω))] at hc
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt; linarith

private def intervalFinset (N a len : ℕ) (h : a + len ≤ N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin len)).map
    ⟨fun j ↦ ⟨a + j.1, by omega⟩, fun _ _ hj ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val hj))⟩

private lemma intervalFinset_card {N a len : ℕ} (h : a + len ≤ N) :
    (intervalFinset N a len h).card = len := by simp [intervalFinset]

private lemma disjoint_intervalFinset {N a₁ l₁ a₂ l₂ : ℕ}
    (h₁ : a₁ + l₁ ≤ N) (h₂ : a₂ + l₂ ≤ N) (hsep : a₁ + l₁ ≤ a₂) :
    Disjoint (intervalFinset N a₁ l₁ h₁) (intervalFinset N a₂ l₂ h₂) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  obtain ⟨j₁, _, hj₁⟩ := Finset.mem_map.mp hi1; obtain ⟨j₂, _, hj₂⟩ := Finset.mem_map.mp hi2
  have : a₁ + j₁.1 = i.1 := congrArg Fin.val hj₁; have : a₂ + j₂.1 = i.1 := congrArg Fin.val hj₂
  omega

private lemma descFactorial_eq_prod_range (n m : ℕ) :
    Nat.descFactorial n m = ∏ r ∈ Finset.range m, (n - r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.descFactorial_succ, ih, Finset.prod_range_succ, mul_comm]

private lemma descFactorial_le_pow (n m : ℕ) : Nat.descFactorial n m ≤ n ^ m :=
  (descFactorial_eq_prod_range n m).trans_le <|
    (Finset.prod_le_prod fun r _ ↦ Nat.sub_le n r).trans_eq (by simp)

private lemma choose_div_ge {m k ℓ : ℕ} (hmk : m ≤ k) (hℓ : ℓ ≤ m)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ r < ℓ, c * (k : ℝ) ≤ ((m - r : ℕ) : ℝ)) :
    c ^ ℓ ≤ (Nat.choose m ℓ : ℝ) / (Nat.choose k ℓ : ℝ) := by
  have hfac : (0 : ℝ) < ((Nat.factorial ℓ : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
  have hm : (Nat.descFactorial m ℓ : ℝ) = (Nat.factorial ℓ : ℝ) * (Nat.choose m ℓ : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m ℓ
  have hk' : (Nat.descFactorial k ℓ : ℝ) = (Nat.factorial ℓ : ℝ) * (Nat.choose k ℓ : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k ℓ
  have hdesc : c ^ ℓ ≤ (Nat.descFactorial m ℓ : ℝ) / (Nat.descFactorial k ℓ : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast Nat.descFactorial_pos.mpr (hℓ.trans hmk)),
      descFactorial_eq_prod_range, descFactorial_eq_prod_range]; push_cast
    rw [show c ^ ℓ * ∏ r ∈ Finset.range ℓ, ((k - r : ℕ) : ℝ) =
        ∏ r ∈ Finset.range ℓ, (c * ((k - r : ℕ) : ℝ)) by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg hc0 (Nat.cast_nonneg _)) fun r hr ↦
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le k r) hc0).trans
        (hc r (Finset.mem_range.mp hr))
  rwa [hm, hk', mul_div_mul_left _ _ hfac.ne'] at hdesc

private lemma log_le_two_sqrt {k : ℕ} (hk : 1 ≤ k) : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
    rw [show (k : ℝ) = Real.sqrt (k : ℝ) ^ 2 from (Real.sq_sqrt hkpos.le).symm, Real.log_pow]
    norm_num
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hkpos)]

private lemma log_three_gt_one : 1 < Real.log 3 := by
  have h1 : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
  have h2 : Real.exp (1 / 6) < 6 / 5 := by
    rw [show Real.exp (-1 / 6) = (Real.exp (1 / 6))⁻¹ by rw [← Real.exp_neg]; ring_nf,
      lt_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1; linarith
  have hpow := pow_lt_pow_left₀ h2 (Real.exp_pos _).le (by norm_num : 6 ≠ 0)
  rw [← Real.exp_nat_mul, show (6 : ℕ) * (1 / 6 : ℝ) = 1 by norm_num] at hpow
  rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1)
    (by linarith [show (6 / 5 : ℝ) ^ 6 < 3 by norm_num])

/-! ### Codomain Lifting Helpers (`Fin M' → Fin M`) -/

private def projFin {M' M : ℕ} (hM' : 0 < M') (y : Fin M) : Fin M' :=
  if h : y.1 < M' then ⟨y.1, h⟩ else ⟨0, hM'⟩

private lemma castLE_ne_of_projFin_ne {M' M : ℕ} (hM' : 0 < M') (hM'M : M' ≤ M)
    {x : Fin M'} {y : Fin M} (h : x ≠ projFin hM' y) : Fin.castLE hM'M x ≠ y := by
  intro heq; apply h
  have hlt : y.1 < M' := (congrArg Fin.val heq).symm ▸ x.2
  simp only [projFin, hlt, ↓reduceDIte]; exact Fin.ext (by simpa using congrArg Fin.val heq)

private lemma liftSetFun_alphaTriangleSet {N M' M k : ℕ} (hM'M : M' ≤ M)
    (hk : 2 * (k / 2) = k) (f' : SetFun N M' k) :
    alphaTriangleSet hk (fun S a ↦ Fin.castLE hM'M (f' S a)) = alphaTriangleSet hk f' := by
  classical
  have hsf : ∀ (S : Finset (Fin N)) (hS : S.card = k) (a : Fin N) (ha : a ∈ S),
      setFunAt (fun S a ↦ Fin.castLE hM'M (f' S a)) hS ha = Fin.castLE hM'M (setFunAt f' hS ha) :=
    fun _ _ _ _ ↦ rfl
  rw [alphaTriangleSet_eq, alphaTriangleSet_eq]; simp_rw [cfilter_eq_filter]; congr 1
  exact_mod_cast congrArg Finset.card (Finset.filter_congr fun t _ ↦ by
    simp only [triangleTriplePasses_iff, hsf, (Fin.castLE_injective hM'M).eq_iff])

private lemma liftSetFun_isSetEpsDeltaFar {N M' M k : ℕ} (hM' : 0 < M') (hM'M : M' ≤ M)
    {eps δ : ℝ} {f' : SetFun N M' k} (hfar : IsSetEpsDeltaFar eps δ f') :
    IsSetEpsDeltaFar eps δ (fun S a ↦ Fin.castLE hM'M (f' S a)) := by
  classical
  rw [isSetEpsDeltaFar_iff] at hfar ⊢; intro g hclose
  apply hfar (fun b ↦ projFin hM' (g b))
  rw [isSetEpsDeltaClose_iff, uniformProb_eq] at hclose ⊢
  refine hclose.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact_mod_cast Finset.card_le_card fun S hS ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, le_trans ?_ (Finset.mem_filter.mp hS).2⟩
    exact_mod_cast Finset.card_le_card fun a ha ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_attach _ a, castLE_ne_of_projFin_ne hM' hM'M (Finset.mem_filter.mp ha).2⟩

private lemma liftTupleFun_alphaZ {k N M' M t : ℕ} (hM'M : M' ≤ M)
    (f' : (Fin k → Fin N) → (Fin k → Fin M')) :
    alphaZ t (fun x i ↦ Fin.castLE hM'M (f' x i)) = alphaZ t f' := by
  classical
  have hres : ∀ (A : Finset (Fin k)) (u v : Fin k → Fin N),
      restrictTuple A (fun i ↦ Fin.castLE hM'M (f' u i)) =
        restrictTuple A (fun i ↦ Fin.castLE hM'M (f' v i)) ↔
      restrictTuple A (f' u) = restrictTuple A (f' v) := fun A u v ↦
    ⟨fun h ↦ funext fun i ↦ Fin.castLE_injective hM'M (congrFun h i),
     fun h ↦ funext fun i ↦ congrArg (Fin.castLE hM'M) (congrFun h i)⟩
  change alphaZTwo t t _ = alphaZTwo t t _; simp only [alphaZTwo_eq]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_; simp only [uniformAvg_def']; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_; simp only [zTestPassGivenABX_eq]; congr 2
  refine Finset.sum_congr rfl fun w _ ↦ ?_; simp only [hres]

private lemma liftTupleFun_isEpsDeltaFar {k N M' M : ℕ} (hM' : 0 < M') (hM'M : M' ≤ M)
    {eps δ : ℝ} {f' : (Fin k → Fin N) → (Fin k → Fin M')} (hfar : IsEpsDeltaFar eps δ f') :
    IsEpsDeltaFar eps δ (fun x i ↦ Fin.castLE hM'M (f' x i)) := by
  classical
  rw [isEpsDeltaFar_iff] at hfar ⊢; intro g hclose
  apply hfar (fun i b ↦ projFin hM' (g i b))
  rw [isEpsDeltaClose_iff, uniformProb_eq] at hclose ⊢
  refine hclose.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact_mod_cast Finset.card_le_card fun x hx ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_trans ?_ (Finset.mem_filter.mp hx).2⟩
    exact_mod_cast Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, castLE_ne_of_projFin_ne hM' hM'M (Finset.mem_filter.mp hi).2⟩

/-! ### Section 6, Claim 60 (Lower Bound for Test 6: Triangle Test on Sets) -/

private lemma card_pi_filter_three {D : Type*} [Fintype D] [DecidableEq D]
    {C : D → Type*} [∀ d, Fintype (C d)] [∀ d, DecidableEq (C d)]
    {d₁ d₂ d₃ : D} (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃)
    (v₁ : C d₁) (v₂ : C d₂) (v₃ : C d₃) :
    (Finset.univ.filter fun c : ∀ d, C d ↦ c d₁ = v₁ ∧ c d₂ = v₂ ∧ c d₃ = v₃).card *
        (Fintype.card (C d₁) * Fintype.card (C d₂) * Fintype.card (C d₃)) =
      Fintype.card (∀ d, C d) := by
  let e : {c : ∀ d, C d // c d₁ = v₁ ∧ c d₂ = v₂ ∧ c d₃ = v₃} × (C d₁ × C d₂ × C d₃) ≃
      (∀ d, C d) :=
    { toFun := fun ⟨⟨c, _⟩, u₁, u₂, u₃⟩ d ↦
        if h1 : d = d₁ then h1 ▸ u₁ else if h2 : d = d₂ then h2 ▸ u₂
        else if h3 : d = d₃ then h3 ▸ u₃ else c d
      invFun := fun f ↦
        (⟨fun d ↦ if h1 : d = d₁ then h1 ▸ v₁ else if h2 : d = d₂ then h2 ▸ v₂
            else if h3 : d = d₃ then h3 ▸ v₃ else f d,
          ⟨by simp, by simp [h12.symm], by simp [h13.symm, h23.symm]⟩⟩, f d₁, f d₂, f d₃)
      left_inv := fun ⟨⟨c, hc1, hc2, hc3⟩, u₁, u₂, u₃⟩ ↦
        Prod.ext (Subtype.ext (funext fun d ↦ by
          dsimp only; split_ifs <;> subst_vars <;> simp_all))
          (Prod.ext (by simp) (Prod.ext (by simp [h12.symm]) (by simp [h13.symm, h23.symm])))
      right_inv := fun f ↦ funext fun d ↦ by dsimp only; split_ifs <;> subst_vars <;> rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_subtype] at hc
  simpa [mul_assoc] using hc

private lemma card_kSubset_mem_two {N k : ℕ} (hk : 2 ≤ k) {b u : Fin N} (hbu : b ≠ u) :
    (Finset.univ.filter fun S : KSubset N k ↦ b ∈ S.1 ∧ u ∈ S.1).card =
      Nat.choose (N - 2) (k - 2) := by
  let P : Finset (Fin N) := {b, u}
  have hPc : P.card = 2 := Finset.card_pair hbu
  let e : {S : KSubset N k // b ∈ S.1 ∧ u ∈ S.1} ≃ (Pᶜ.powersetCard (k - 2)) :=
    { toFun := fun ⟨S, hb, hu⟩ ↦ ⟨S.1 \ P, Finset.mem_powersetCard.mpr ⟨fun _ hx ↦
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, by
          have hsub : P ⊆ S.1 := by intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
                                    · exact hb
                                    · rwa [Finset.mem_singleton.mp h]
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, S.2, hPc]⟩⟩
      invFun := fun T ↦
        let hTm := Finset.mem_powersetCard.mp T.2
        have hdisj : Disjoint P T.1 :=
          Finset.disjoint_right.mpr fun _ hx ↦ Finset.mem_compl.mp (hTm.1 hx)
        ⟨⟨P ∪ T.1, by rw [Finset.card_union_of_disjoint hdisj, hPc, hTm.2]; omega⟩,
          Finset.mem_union_left T.1 (Finset.mem_insert_self b _),
          Finset.mem_union_left T.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))⟩
      left_inv := fun ⟨S, hb,
        hu⟩ ↦ Subtype.ext (Subtype.ext (Finset.union_sdiff_of_subset fun x hx ↦
        by rcases Finset.mem_insert.mp hx with rfl | h
           · exact hb
           · rwa [Finset.mem_singleton.mp h]))
      right_inv := fun T ↦ Subtype.ext (Finset.union_sdiff_cancel_left
        (Finset.disjoint_right.mpr fun _ hx ↦
          Finset.mem_compl.mp ((Finset.mem_powersetCard.mp T.2).1 hx))) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_compl, Fintype.card_fin, hPc]

private lemma set_erase_fiber_card_le {N M' k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N)
    (hM' : 3 ≤ M') (hM'N : M' ≤ N) (f : SetFun N M' k)
    (hf : ∀ (S : KSubset N k) (a : S.1), f S a = ⟨0, by omega⟩ ∨
      ∃ u ∈ S.1, u ≠ a.1 ∧ f S a = balancedMaster N M' (by omega) u)
    (b : Fin N) (a : Fin M') (ha : a ≠ ⟨0, by omega⟩) :
    ((Finset.univ.filter fun S : KSubset N k ↦ ∃ hb : b ∈ S.1, f S ⟨b, hb⟩ = a).card : ℝ) ≤
      (2 * (k : ℝ) / (M' : ℝ)) * (Nat.choose (N - 1) (k - 1) : ℝ) := by
  classical
  let Fiber : Finset (Fin N) :=
    Finset.univ.filter fun u : Fin N ↦ balancedMaster N M' (by omega) u = a
  have hsub : (Finset.univ.filter fun S : KSubset N k ↦ ∃ hb : b ∈ S.1, f S ⟨b, hb⟩ = a) ⊆
      (Fiber.erase b).biUnion fun u ↦
        Finset.univ.filter fun S : KSubset N k ↦ b ∈ S.1 ∧ u ∈ S.1 := by
    intro S hS; obtain ⟨hb, hfb⟩ := (Finset.mem_filter.mp hS).2
    rcases hf S ⟨b, hb⟩ with h0 | ⟨u, huS, hub, hbm⟩
    · exact (ha (hfb.symm.trans h0)).elim
    · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨hub, Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, hbm.symm.trans hfb⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hb,
          huS⟩⟩
  have hcard_nat :
      (Finset.univ.filter fun S : KSubset N k ↦ ∃ hb : b ∈ S.1, f S ⟨b, hb⟩ = a).card ≤
        Fiber.card * Nat.choose (N - 2) (k - 2) :=
    ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans <|
      (by rw [Finset.sum_congr rfl fun u hu ↦ card_kSubset_mem_two hk
            (Finset.mem_erase.mp hu).1.symm, Finset.sum_const, smul_eq_mul] :
        _ = (Fiber.erase b).card * Nat.choose (N - 2) (k - 2)).trans_le
        (Nat.mul_le_mul_right _ Finset.card_erase_le)
  have hch_nat : N * Nat.choose (N - 2) (k - 2) ≤ k * Nat.choose (N - 1) (k - 1) := by
    have hid := Nat.add_one_mul_choose_eq (N - 2) (k - 2)
    rw [show N - 2 + 1 = N - 1 by omega, show k - 2 + 1 = k - 1 by omega] at hid
    have hNk : N * (k - 1) ≤ k * (N - 1) := by
      zify [show 1 ≤ k by omega, show 1 ≤ N by omega]; nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < N - 1)
    have h1 := Nat.mul_le_mul_right (Nat.choose (N - 1) (k - 1)) hNk
    nlinarith
  have hfib := balancedMaster_fiber_card_le hM' hM'N a
  have hch_le : (N : ℝ) * (Nat.choose (N - 2) (k - 2) : ℝ) ≤
      (k : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ) := by exact_mod_cast hch_nat
  calc ((Finset.univ.filter fun S : KSubset N k ↦ ∃ hb : b ∈ S.1, f S ⟨b, hb⟩ = a).card : ℝ)
      ≤ (Fiber.card : ℝ) * (Nat.choose (N - 2) (k - 2) : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ (2 * (N : ℝ) / (M' : ℝ)) * (Nat.choose (N - 2) (k - 2) : ℝ) :=
        mul_le_mul_of_nonneg_right hfib (Nat.cast_nonneg _)
    _ ≤ (2 * (k : ℝ) / (M' : ℝ)) * (Nat.choose (N - 1) (k - 1) : ℝ) := by
        convert mul_le_mul_of_nonneg_left hch_le (by positivity : 0 ≤ 2 / (M' : ℝ)) using 1 <;> ring

private def pairEmb {N ℓ : ℕ} {A B : Finset (Fin N)} (hAB : Disjoint A B)
    (eA : (Fin ℓ × Bool) ↪ A) (eB : (Fin ℓ × Bool) ↪ B) :
    ((Fin ℓ ⊕ Fin ℓ) × Bool) ↪ (A ∪ B : Finset (Fin N)) where
  toFun
    | (Sum.inl j, b) => ⟨(eA (j, b)).1, Finset.mem_union_left B (eA (j, b)).2⟩
    | (Sum.inr j, b) => ⟨(eB (j, b)).1, Finset.mem_union_right A (eB (j, b)).2⟩
  inj' p₁ p₂ h := by
    have hv := congrArg (Subtype.val : (A ∪ B : Finset (Fin N)) → Fin N) h
    rcases p₁ with ⟨j₁ | j₁, b₁⟩ <;> rcases p₂ with ⟨j₂ | j₂, b₂⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eA.injective (Subtype.ext hv)); rfl
    · exact (Finset.disjoint_left.mp hAB (eA (j₁, b₁)).2 (hv ▸ (eB (j₂, b₂)).2)).elim
    · exact (Finset.disjoint_right.mp hAB (eB (j₁, b₁)).2 (hv ▸ (eA (j₂, b₂)).2)).elim
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eB.injective (Subtype.ext hv)); rfl

private def evalHalf {N M' ℓ : ℕ} (hM'2 : 2 ≤ M') {A : Finset (Fin N)}
    (eA : (Fin ℓ × Bool) ↪ A) (a : Fin N) : Fin M' :=
  if h : ∃ j : Fin ℓ, (eA (j, false)).1 = a then
    balancedMaster N M' hM'2 (eA (Classical.choose h, true)).1
  else ⟨0, by omega⟩

private lemma card_le_sum_ite {Ω : Type*} [Fintype Ω] (G : Finset Ω) (P : Ω → Prop)
    [DecidablePred P] (hP : ∀ c ∈ G, P c) :
    (G.card : ℝ) ≤ ∑ c : Ω, if P c then (1 : ℝ) else 0 :=
  (by simp : (G.card : ℝ) = ∑ _c ∈ G, (1 : ℝ)).trans_le <|
    (Finset.sum_le_sum fun c hc ↦ by simp [hP c hc]).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
        fun _ _ _ ↦ by split_ifs <;> norm_num)

private lemma eval_pairEmb_left {N M' ℓ : ℕ} (hM'2 : 2 ≤ M') {A B : Finset (Fin N)}
    (hAB : Disjoint A B) (eA : (Fin ℓ × Bool) ↪ A) (eB : (Fin ℓ × Bool) ↪ B)
    {a : Fin N} (ha : a ∈ A) :
    (if h : ∃ r : Fin ℓ ⊕ Fin ℓ, pairEmb hAB eA eB (r, false) = ⟨a, Finset.mem_union_left B ha⟩
     then balancedMaster N M' hM'2 (pairEmb hAB eA eB (Classical.choose h, true)).1
     else ⟨0, by omega⟩) = evalHalf hM'2 eA a := by
  classical
  unfold evalHalf
  by_cases hA : ∃ j : Fin ℓ, (eA (j, false)).1 = a
  · obtain ⟨j, hj⟩ := hA
    have hA' : ∃ j : Fin ℓ, (eA (j, false)).1 = a := ⟨j, hj⟩
    have hABex : ∃ r, pairEmb hAB eA eB (r, false) = ⟨a, Finset.mem_union_left B ha⟩ :=
      ⟨Sum.inl j, Subtype.ext hj⟩
    simp only [hABex, hA', ↓reduceDIte]
    have heq : pairEmb hAB eA eB (Classical.choose hABex, false) =
        pairEmb hAB eA eB (Sum.inl (Classical.choose hA'), false) :=
      (Classical.choose_spec hABex).trans (Subtype.ext (Classical.choose_spec hA')).symm
    rw [(Prod.mk.inj ((pairEmb hAB eA eB).injective heq)).1]; rfl
  · have hno : ¬ ∃ r, pairEmb hAB eA eB (r, false) = ⟨a, Finset.mem_union_left B ha⟩ := by
      rintro ⟨j | j, hr⟩
      · exact hA ⟨j, congrArg Subtype.val hr⟩
      · exact Finset.disjoint_left.mp hAB ha
          ((by exact congrArg Subtype.val hr : (eB (j, false)).1 = a) ▸ (eB (j, false)).2)
    simp only [hno, hA, ↓reduceDIte]

private lemma eval_pairEmb_right {N M' ℓ : ℕ} (hM'2 : 2 ≤ M') {A B : Finset (Fin N)}
    (hAB : Disjoint A B) (eA : (Fin ℓ × Bool) ↪ A) (eB : (Fin ℓ × Bool) ↪ B)
    {b : Fin N} (hb : b ∈ B) :
    (if h : ∃ r : Fin ℓ ⊕ Fin ℓ, pairEmb hAB eA eB (r, false) = ⟨b, Finset.mem_union_right A hb⟩
     then balancedMaster N M' hM'2 (pairEmb hAB eA eB (Classical.choose h, true)).1
     else ⟨0, by omega⟩) = evalHalf hM'2 eB b := by
  classical
  unfold evalHalf
  by_cases hB : ∃ j : Fin ℓ, (eB (j, false)).1 = b
  · obtain ⟨j, hj⟩ := hB
    have hB' : ∃ j : Fin ℓ, (eB (j, false)).1 = b := ⟨j, hj⟩
    have hABex : ∃ r, pairEmb hAB eA eB (r, false) = ⟨b, Finset.mem_union_right A hb⟩ :=
      ⟨Sum.inr j, Subtype.ext hj⟩
    simp only [hABex, hB', ↓reduceDIte]
    have heq : pairEmb hAB eA eB (Classical.choose hABex, false) =
        pairEmb hAB eA eB (Sum.inr (Classical.choose hB'), false) :=
      (Classical.choose_spec hABex).trans (Subtype.ext (Classical.choose_spec hB')).symm
    rw [(Prod.mk.inj ((pairEmb hAB eA eB).injective heq)).1]; rfl
  · have hno : ¬ ∃ r, pairEmb hAB eA eB (r, false) = ⟨b, Finset.mem_union_right A hb⟩ := by
      rintro ⟨j | j, hr⟩
      · exact Finset.disjoint_right.mp hAB hb
          ((by exact congrArg Subtype.val hr : (eA (j, false)).1 = b) ▸ (eA (j, false)).2)
      · exact hB ⟨j, congrArg Subtype.val hr⟩
    simp only [hno, hB, ↓reduceDIte]

private def embOfCard {α : Type*} [Fintype α] {N : ℕ} (S : Finset (Fin N))
    (h : Fintype.card α ≤ S.card) : α ↪ S :=
  (Fintype.equivFin α).toEmbedding.trans
    ((Fin.castLEEmb (by rw [Fintype.card_coe]; exact h)).trans
      (Fintype.equivFin S).symm.toEmbedding)

private lemma union_ne_of_disjoint_nonempty {N : ℕ} {A B C D : Finset (Fin N)}
    (hB : B.Nonempty) (hBC : Disjoint B C) (hBD : Disjoint B D) : A ∪ B ≠ C ∪ D := by
  intro h; obtain ⟨b, hb⟩ := hB
  rcases Finset.mem_union.mp (h ▸ Finset.mem_union_right A hb) with hc | hd
  · exact Finset.disjoint_left.mp hBC hb hc
  · exact Finset.disjoint_left.mp hBD hb hd

private lemma claim60_core {N M' k ℓ : ℕ} {δ β : ℝ}
    (hk_even : 2 * (k / 2) = k) (hℓ : 2 ≤ ℓ) (h4ℓ : 4 * ℓ ≤ k)
    (hN2k : 2 * k ≤ N) (hM' : 3 ≤ M') (hM'N : M' ≤ N)
    (heps : 2 * (k : ℝ) ^ 2 / (M' : ℝ) < Real.exp (-2 * δ * (k : ℝ)))
    (hδ_exp : Real.exp (-δ * (k : ℝ)) < (k : ℝ) ^ (-(12 * (ℓ : ℕ) : ℤ)))
    (hδ_log : β / Real.log (k : ℝ) ≤ ((ℓ : ℝ) - 1) / (k : ℝ)) :
    ∃ f' : SetFun N M' k,
      Real.exp (-δ * (k : ℝ)) < alphaTriangleSet hk_even f' ∧
      IsSetEpsDeltaFar ((alphaTriangleSet hk_even f') ^ 2) (β / Real.log (k : ℝ)) f' := by
  classical
  have hkpos : 0 < k := by omega
  have hM'pos : 0 < M' := by omega
  have hM'2 : 2 ≤ M' := by omega
  let Choice : KSubset N k → Type := fun S ↦ ((Fin ℓ ⊕ Fin ℓ) × Bool) ↪ S.1
  have hdom : Fintype.card ((Fin ℓ ⊕ Fin ℓ) × Bool) = 4 * ℓ := by
    simp [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; omega
  have hChoice_le : ∀ S : KSubset N k, Fintype.card (Choice S) ≤ k ^ (4 * ℓ) := fun S ↦ by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, S.2, hdom]; exact descFactorial_le_pow _ _
  let Ω := ∀ S : KSubset N k, Choice S
  have : Nonempty Ω := ⟨fun S ↦ embOfCard S.1 (by rw [hdom, S.2]; omega)⟩
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  let mkF : Ω → SetFun N M' k := fun c S a ↦
    if h : ∃ r : Fin ℓ ⊕ Fin ℓ, (c S) (r, false) = a then
      balancedMaster N M' hM'2 ((c S) (Classical.choose h, true)).1
    else ⟨0, hM'pos⟩
  let m := k / 2; let triples := disjointTriples N m
  have htriples_pos : (0 : ℝ) < (triples.card : ℝ) := by
    have h0 : 0 + m ≤ N := by omega
    have h1 : m + m ≤ N := by omega
    have h2 : 2 * m + m ≤ N := by omega
    have hm : ∀ a (ha : a + m ≤ N), intervalFinset N a m ha ∈
        (Finset.univ : Finset (Fin N)).powersetCard m := fun a ha ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, intervalFinset_card ha⟩
    have hne : triples.Nonempty := ⟨(intervalFinset N 0 m h0, intervalFinset N m m h1,
      intervalFinset N (2 * m) m h2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm 0 h0,
        Finset.mem_product.mpr ⟨hm m h1, hm (2 * m) h2⟩⟩, disjoint_intervalFinset h0 h1 (by omega),
        disjoint_intervalFinset h0 h2 (by omega), disjoint_intervalFinset h1 h2 (by omega)⟩⟩
    exact_mod_cast hne.card_pos
  let pass (c : Ω) (t : {p // p ∈ triples}) : Prop :=
    let hm := Finset.mem_filter.mp t.2
    triangleTriplePasses hk_even (mkF c) t.1.1 t.1.2.1 t.1.2.2
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hm.1).2).1).2
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hm.1).2).2).2
      hm.2.1 hm.2.2.1 hm.2.2.2
  have havg : (k : ℝ) ^ (-(12 * (ℓ : ℕ) : ℤ)) ≤
      uniformAvg (fun c : Ω ↦ alphaTriangleSet hk_even (mkF c)) := by
    rw [uniformAvg_def']; simp_rw [alphaTriangleSet_eq]
    rw [← Finset.sum_div, div_div, le_div_iff₀ (mul_pos htriples_pos hΩ_pos)]
    change _ ≤ ∑ c : Ω, ((cfilter triples.attach (pass c)).card : ℝ)
    simp_rw [cfilter_eq_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    rw [Finset.sum_comm]
    refine (by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring :
      _ = ∑ _t ∈ triples.attach, ((k : ℝ) ^ (-(12 * (ℓ : ℕ) : ℤ)) * (Fintype.card Ω : ℝ))).trans_le
      (Finset.sum_le_sum fun t _ ↦ ?_)
    set W := t.1.1; set X := t.1.2.1; set Y := t.1.2.2
    have hm := Finset.mem_filter.mp t.2
    have hW : W.card = m := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
    have hX : X.card = m :=
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hm.1).2).1).2
    have hY : Y.card = m :=
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hm.1).2).2).2
    have hWX := hm.2.1; have hWY := hm.2.2.1; have hXY := hm.2.2.2
    let S₁ : KSubset N k := ⟨X ∪ W, by rw [Finset.card_union_of_disjoint hWX.symm, hX, hW]; omega⟩
    let S₂ : KSubset N k := ⟨X ∪ Y, by rw [Finset.card_union_of_disjoint hXY, hX, hY]; omega⟩
    let S₃ : KSubset N k := ⟨Y ∪ W, by rw [Finset.card_union_of_disjoint hWY.symm, hY, hW]; omega⟩
    have h12 : S₁ ≠ S₂ := fun h ↦ union_ne_of_disjoint_nonempty
      (Finset.card_pos.mp (by omega : 0 < W.card)) hWX hWY (congrArg Subtype.val h)
    have h13 : S₁ ≠ S₃ := fun h ↦ union_ne_of_disjoint_nonempty
      (Finset.card_pos.mp (by omega : 0 < X.card)) hXY hWX.symm
      (by have hv : X ∪ W = Y ∪ W := congrArg Subtype.val h; rwa [Finset.union_comm])
    have h23 : S₂ ≠ S₃ := fun h ↦ union_ne_of_disjoint_nonempty
      (Finset.card_pos.mp (by omega : 0 < X.card)) hXY hWX.symm
      (by have hv : X ∪ Y = Y ∪ W := congrArg Subtype.val h; rwa [Finset.union_comm])
    have hhalf : Fintype.card (Fin ℓ × Bool) = 2 * ℓ := by
      simp [Fintype.card_prod, Fintype.card_fin]; omega
    let embX := embOfCard (α := Fin ℓ × Bool) X (by rw [hhalf, hX]; omega)
    let embY := embOfCard (α := Fin ℓ × Bool) Y (by rw [hhalf, hY]; omega)
    let embW := embOfCard (α := Fin ℓ × Bool) W (by rw [hhalf, hW]; omega)
    let c₁ : Choice S₁ := pairEmb hWX.symm embX embW
    let c₂ : Choice S₂ := pairEmb hXY embX embY
    let c₃ : Choice S₃ := pairEmb hWY.symm embY embW
    let G := Finset.univ.filter fun c : Ω ↦ c S₁ = c₁ ∧ c S₂ = c₂ ∧ c S₃ = c₃
    have hG_ge : (k : ℝ) ^ (-(12 * (ℓ : ℕ) : ℤ)) * (Fintype.card Ω : ℝ) ≤ (G.card : ℝ) := by
      have hG_real : (G.card : ℝ) * ((Fintype.card (Choice S₁) : ℝ) *
          (Fintype.card (Choice S₂) : ℝ) * (Fintype.card (Choice S₃) : ℝ)) =
          (Fintype.card Ω : ℝ) := by exact_mod_cast card_pi_filter_three h12 h13 h23 c₁ c₂ c₃
      have hprod_le : (Fintype.card (Choice S₁) : ℝ) * (Fintype.card (Choice S₂) : ℝ) *
          (Fintype.card (Choice S₃) : ℝ) ≤ (k : ℝ) ^ (12 * ℓ) := by
        exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul (hChoice_le S₁) (hChoice_le S₂))
          (hChoice_le S₃)).trans_eq (by rw [← pow_add, ← pow_add]; congr 1; omega)
      rw [show (k : ℝ) ^ (-(12 * (ℓ : ℕ) : ℤ)) = ((k : ℝ) ^ (12 * ℓ))⁻¹ by
        rw [zpow_neg]; norm_cast, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      exact hG_real.symm.trans_le (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _))
    refine hG_ge.trans (card_le_sum_ite G (fun c ↦ pass c t) fun c hc ↦ ?_)
    obtain ⟨hc1, hc2, hc3⟩ := (Finset.mem_filter.mp hc).2
    rw [show pass c t ↔ triangleTriplePasses hk_even (mkF c) W X Y hW hX hY hWX hWY hXY from
      Iff.rfl, triangleTriplePasses_iff]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · change mkF c S₁ ⟨a, _⟩ = mkF c S₃ ⟨a, _⟩; simp only [mkF, hc1, hc3]
      rw [eval_pairEmb_right hM'2 hWX.symm embX embW ha,
        eval_pairEmb_right hM'2 hWY.symm embY embW ha]
    · change mkF c S₂ ⟨a, _⟩ = mkF c S₃ ⟨a, _⟩; simp only [mkF, hc2, hc3]
      rw [eval_pairEmb_right hM'2 hXY embX embY ha, eval_pairEmb_left hM'2 hWY.symm embY embW ha]
    · change mkF c S₁ ⟨a, _⟩ = mkF c S₂ ⟨a, _⟩; simp only [mkF, hc1, hc2]
      rw [eval_pairEmb_left hM'2 hWX.symm embX embW ha, eval_pairEmb_left hM'2 hXY embX embY ha]
  obtain ⟨c, hc⟩ := exists_le_of_le_uniformAvg havg
  have halt : Real.exp (-δ * (k : ℝ)) < alphaTriangleSet hk_even (mkF c) := hδ_exp.trans_le hc
  have hsq : Real.exp (-2 * δ * (k : ℝ)) < (alphaTriangleSet hk_even (mkF c)) ^ 2 := by
    rw [show Real.exp (-2 * δ * (k : ℝ)) = Real.exp (-δ * (k : ℝ)) ^ 2 by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_lt_pow_left₀ halt (Real.exp_pos _).le (by norm_num)
  refine ⟨mkF c, halt, balanced_implies_far_sets hkpos (by omega) hM'pos
    (heps.trans hsq) hδ_log (mkF c) (fun S ↦ ?_) ?_⟩
  · let T : Finset S.1 := (Finset.univ : Finset (Fin ℓ ⊕ Fin ℓ)).image fun r ↦ (c S) (r, false)
    have hTc : T.card = ℓ + ℓ := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj ((c S).injective h)).1),
        Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    have hle := Finset.card_le_card (s := T)
      (t := S.1.attach.filter fun a ↦ mkF c S a ≠ ⟨0, hM'pos⟩) fun a ha ↦ by
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ a, ?_⟩
      have hex : ∃ r' : Fin ℓ ⊕ Fin ℓ, (c S) (r', false) = a := ⟨r, hr⟩
      simp only [mkF, hex, ↓reduceDIte]; exact balancedMaster_ne_zero N M' hM'2 _
    omega
  · refine set_erase_fiber_card_le (by omega) (by omega) hM' hM'N (mkF c) fun S a ↦ ?_
    by_cases hex : ∃ r : Fin ℓ ⊕ Fin ℓ, (c S) (r, false) = a
    · refine Or.inr ⟨((c S) (Classical.choose hex, true)).1,
        ((c S) (Classical.choose hex, true)).2, fun heq ↦ ?_, by simp only [mkF, hex, ↓reduceDIte]⟩
      exact Bool.noConfusion
        (Prod.mk.inj ((c S).injective ((Subtype.ext heq).trans (Classical.choose_spec hex).symm))).2
    · exact Or.inl (by simp only [mkF, hex, ↓reduceDIte])

/-- Section 6, Claim 60: Lower bound for Test 6 (the Triangle test `alphaTriangleSet` on sets
for even `k`). For every `δ > 0`, there exist `β > 0` and `k₀` such that for all even `k ≥ k₀`
and all sufficiently large `N, M`, there is `f : SetFun N M k` with
`Real.exp (-δ * k) < alphaTriangleSet hk f` that is
`((alphaTriangleSet hk f) ^ 2, β / Real.log k)`-far from every global function. -/
theorem claim60 {δ : ℝ} (hδ : 0 < δ) :
    ∃ β > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ hk : 2 * (k / 2) = k,
      ∃ N₀ M₀ : ℕ, ∀ N ≥ N₀, ∀ M ≥ M₀,
        ∃ f : SetFun N M k,
          Real.exp (-δ * (k : ℝ)) < alphaTriangleSet hk f ∧
          IsSetEpsDeltaFar ((alphaTriangleSet hk f) ^ 2) (β / Real.log (k : ℝ)) f := by
  let β : ℝ := min (1 / 40) (δ / 24)
  have hβ1 : β ≤ 1 / 40 := min_le_left _ _
  have hβ2 : β ≤ δ / 24 := min_le_right _ _
  refine ⟨β, lt_min (by norm_num) (by positivity), max 80 (Nat.ceil ((96 / δ) ^ 2) + 1),
    fun k hk hk_even ↦ ?_⟩
  let M₀ : ℕ := max (2 * k) (Nat.ceil (2 * (k : ℝ) ^ 2 * Real.exp (2 * δ * (k : ℝ))) + 4)
  refine ⟨M₀, M₀, fun N hN M hM ↦ ?_⟩
  let M' : ℕ := min M N
  have hM'_ge : M₀ ≤ M' := le_min hM hN
  have hM'3 : 3 ≤ M' := by omega
  have hM'N : M' ≤ N := min_le_right M N
  have hM'M : M' ≤ M := min_le_left M N
  have hk80 : 80 ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_gt1 : 1 < Real.log (k : ℝ) :=
    log_three_gt_one.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ k)))
  have hlog_pos : 0 < Real.log (k : ℝ) := zero_lt_one.trans hlog_gt1
  let ℓ : ℕ := Nat.floor (β * (k : ℝ) / Real.log (k : ℝ)) + 2
  have hℓ_le_real : (ℓ : ℝ) ≤ β * (k : ℝ) / Real.log (k : ℝ) + 2 := by
    have := Nat.floor_le (by positivity : 0 ≤ β * (k : ℝ) / Real.log (k : ℝ))
    simp only [ℓ, Nat.cast_add, Nat.cast_ofNat]; linarith
  have h4ℓ : 4 * ℓ ≤ k := by
    have : β * (k : ℝ) / Real.log (k : ℝ) ≤ β * (k : ℝ) := div_le_self (by positivity) hlog_gt1.le
    have : β * (k : ℝ) ≤ (1 / 40) * (k : ℝ) := mul_le_mul_of_nonneg_right hβ1 hk_pos.le
    have : (80 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk80
    exact_mod_cast (by linarith : (4 * ℓ : ℝ) ≤ (k : ℝ))
  have hδ_log : β / Real.log (k : ℝ) ≤ ((ℓ : ℝ) - 1) / (k : ℝ) := by
    have hfl := Nat.lt_floor_add_one (β * (k : ℝ) / Real.log (k : ℝ))
    have h1 : β * (k : ℝ) / Real.log (k : ℝ) ≤ (ℓ : ℝ) - 1 := by
      simp only [ℓ, Nat.cast_add, Nat.cast_ofNat]; linarith
    rw [div_le_div_iff₀ hlog_pos hk_pos]; rw [div_le_iff₀ hlog_pos] at h1; nlinarith
  have heps : 2 * (k : ℝ) ^ 2 / (M' : ℝ) < Real.exp (-2 * δ * (k : ℝ)) := by
    have hlt : 2 * (k : ℝ) ^ 2 * Real.exp (2 * δ * (k : ℝ)) < (M' : ℝ) := by
      have h1 := Nat.le_ceil (2 * (k : ℝ) ^ 2 * Real.exp (2 * δ * (k : ℝ)))
      have h2 : (Nat.ceil (2 * (k : ℝ) ^ 2 * Real.exp (2 * δ * (k : ℝ))) : ℝ) + 4 ≤ (M' : ℝ) := by
        exact_mod_cast (le_max_right (2 * k) _).trans hM'_ge
      linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (M' : ℝ)),
      show Real.exp (-2 * δ * (k : ℝ)) = (Real.exp (2 * δ * (k : ℝ)))⁻¹ by
        rw [← Real.exp_neg]; ring_nf, inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos _)]
    exact hlt
  have hδ_exp : Real.exp (-δ * (k : ℝ)) < (k : ℝ) ^ (-(12 * (ℓ : ℕ) : ℤ)) := by
    rw [show (k : ℝ) ^ (-(12 * (ℓ : ℕ) : ℤ)) = Real.exp (-(12 * (ℓ : ℝ) * Real.log (k : ℝ))) by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hk_pos]; congr 1; push_cast; ring]
    apply Real.exp_lt_exp.mpr
    have hk_ceil : (96 / δ) ^ 2 < (k : ℝ) := by
      have h1 := Nat.le_ceil ((96 / δ) ^ 2)
      have h2 : (Nat.ceil ((96 / δ) ^ 2) : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast le_trans (le_max_right 80 _) hk
      linarith
    have h96 : 96 < δ * Real.sqrt (k : ℝ) := by
      have hsq : 96 / δ < Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 96 / δ)]
        exact Real.sqrt_lt_sqrt (by positivity) hk_ceil
      rwa [div_lt_iff₀ hδ, mul_comm] at hsq
    have h96k : 96 * Real.sqrt (k : ℝ) < δ * (k : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right h96 (Real.sqrt_pos.mpr hk_pos)
      rwa [mul_assoc, Real.mul_self_sqrt hk_pos.le] at hmul
    have hlog_lt : 24 * Real.log (k : ℝ) < (δ / 2) * (k : ℝ) := by
      have := log_le_two_sqrt (by omega : 1 ≤ k); linarith
    have hlog_prod : 12 * (ℓ : ℝ) * Real.log (k : ℝ) ≤
        12 * β * (k : ℝ) + 24 * Real.log (k : ℝ) := by
      have := mul_le_mul_of_nonneg_right hℓ_le_real hlog_pos.le
      have : (β * (k : ℝ) / Real.log (k : ℝ) + 2) * Real.log (k : ℝ) =
          β * (k : ℝ) + 2 * Real.log (k : ℝ) := by field_simp [hlog_pos.ne']
      linarith
    have : 12 * β * (k : ℝ) ≤ (δ / 2) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
    linarith
  obtain ⟨f', hf'1, hf'2⟩ :=
    claim60_core hk_even (by omega) h4ℓ (by omega) hM'3 hM'N heps hδ_exp hδ_log
  exact ⟨fun S a ↦ Fin.castLE hM'M (f' S a), by rwa [liftSetFun_alphaTriangleSet hM'M hk_even f'],
    by rw [liftSetFun_alphaTriangleSet hM'M hk_even f']
       exact liftSetFun_isSetEpsDeltaFar (by omega) hM'M hf'2⟩

/-! ### Section 1, Example 3 (Noisy Direct Product Lower Bound for Test 1) -/

private lemma card_fun_filter_forall' {D C : Type*} [Fintype D] [DecidableEq D]
    [Fintype C] [DecidableEq C] (hC : 0 < Fintype.card C) (S : Finset D) (G : Finset C) :
    ((Finset.univ.filter fun c : D → C ↦ ∀ d ∈ S, c d ∈ G).card : ℝ) /
        (Fintype.card (D → C) : ℝ) = ((G.card : ℝ) / (Fintype.card C : ℝ)) ^ S.card := by
  let P : (S → C) → Prop := fun p ↦ ∀ d : S, p d ∈ G
  let e : {p : S → C // P p} ≃ (S → G) := ⟨fun ⟨p, hp⟩ d ↦ ⟨p d, hp d⟩,
    fun q ↦ ⟨fun d ↦ (q d).1, fun d ↦ (q d).2⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [show (Finset.univ.filter fun c : D → C ↦ ∀ d ∈ S, c d ∈ G) =
      Finset.univ.filter fun c : D → C ↦ P (fun d : S ↦ c d.1) by ext c; simp [P],
    card_fun_subtype_on hC S P, show (Finset.univ.filter P).card = G.card ^ S.card by
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_coe]]; push_cast; rw [div_pow]

private lemma tuple_erase_fiber_card_le' {k N M' : ℕ} (hk : 2 ≤ k) (hM' : 3 ≤ M') (hM'N : M' ≤ N)
    (f : (Fin k → Fin N) → (Fin k → Fin M'))
    (hf : ∀ x i, f x i = ⟨0, by omega⟩ ∨
      ∃ j ≠ i, f x i = balancedMaster N M' (by omega) (x j))
    (i : Fin k) (b : Fin N) (a : Fin M') (ha : a ≠ ⟨0, by omega⟩) :
    ((Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ f x i = a).card : ℝ) ≤
      (2 * (k : ℝ) / (M' : ℝ)) * (N : ℝ) ^ (k - 1) := by
  classical
  let Fiber : Finset (Fin N) :=
    Finset.univ.filter fun u : Fin N ↦ balancedMaster N M' (by omega) u = a
  have hsub : (Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ f x i = a) ⊆
      (Finset.univ.erase i).biUnion fun j ↦
        Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ x j ∈ Fiber := by
    intro x hx; obtain ⟨hxi, hfx⟩ := (Finset.mem_filter.mp hx).2
    rcases hf x i with h0 | ⟨j, hji, hbm⟩
    · exact (ha (hfx.symm.trans h0)).elim
    · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxi,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbm.symm.trans hfx⟩⟩⟩
  have hpair_card : ∀ j ∈ Finset.univ.erase i,
      ((Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ x j ∈ Fiber).card : ℝ) =
        (Fiber.card : ℝ) * (N : ℝ) ^ (k - 2) := by
    intro j hj; have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    let S : Finset (Fin k) := {i, j}
    let e : {x : Fin k → Fin N // x i = b ∧ x j ∈ Fiber} ≃
        Fiber × ((Sᶜ : Finset (Fin k)) → Fin N) :=
      { toFun := fun ⟨x, _, hxj⟩ ↦ (⟨x j, hxj⟩, fun m ↦ x m.1)
        invFun := fun ⟨u, w⟩ ↦ ⟨fun m ↦ if h1 : m = i then b else if h2 : m = j then u.1
            else w ⟨m, Finset.mem_compl.mpr (by simp [S, h1, h2])⟩, by simp, by simp [hji]⟩
        left_inv := fun ⟨x, hxi, _⟩ ↦ Subtype.ext (funext fun m ↦ by
          dsimp only; split_ifs <;> subst_vars <;> simp_all)
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subtype.ext (by simp [hji])) (funext fun ⟨m, hm⟩ ↦ by
          have : m ≠ i ∧ m ≠ j := by simpa [S, not_or] using Finset.mem_compl.mp hm
          simp [this.1, this.2]) }
    exact_mod_cast (by
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fun, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin,
        Finset.card_pair hji.symm] :
      (Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ x j ∈ Fiber).card =
        Fiber.card * N ^ (k - 2))
  have hfib := balancedMaster_fiber_card_le hM' hM'N a
  calc ((Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ f x i = a).card : ℝ)
      ≤ ∑ j ∈ Finset.univ.erase i,
          ((Finset.univ.filter fun x : Fin k → Fin N ↦ x i = b ∧ x j ∈ Fiber).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ((k - 1 : ℕ) : ℝ) * ((Fiber.card : ℝ) * (N : ℝ) ^ (k - 2)) := by
          rw [Finset.sum_congr rfl hpair_card, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
    _ ≤ ((k - 1 : ℕ) : ℝ) * ((2 / (M' : ℝ)) * (N : ℝ) ^ (k - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc (Fiber.card : ℝ) * (N : ℝ) ^ (k - 2)
              ≤ (2 * (N : ℝ) / (M' : ℝ)) * (N : ℝ) ^ (k - 2) :=
                mul_le_mul_of_nonneg_right hfib (by positivity)
            _ = (2 / (M' : ℝ)) * (N : ℝ) ^ (k - 1) := by
                rw [show (N : ℝ) ^ (k - 1) = (N : ℝ) * (N : ℝ) ^ (k - 2) by
                  rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]]; ring
    _ ≤ (2 * (k : ℝ) / (M' : ℝ)) * (N : ℝ) ^ (k - 1) := by
          convert mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1 :
            ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ))
            (by positivity : 0 ≤ (2 / (M' : ℝ)) * (N : ℝ) ^ (k - 1)) using 1; ring

private lemma uniformAvg_zTestPassGivenABX_eq' {k N M : ℕ} (A B : Finset (Fin k))
    (f : (Fin k → Fin N) → (Fin k → Fin M)) :
    uniformAvg (fun x ↦ zTestPassGivenABX A B f x) =
      (∑ x : Fin k → Fin N, ∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
        ∑ u : (Bᶜ : Finset (Fin k)) → Fin N,
          let y := glueTuple A (restrictTuple A x) w
          if restrictTuple A (f x) = restrictTuple A (f y) ∧
              restrictTuple B (f (glueTuple B (restrictTuple B y) u)) = restrictTuple B (f y)
          then (1 : ℝ) else 0) /
        ((N : ℝ) ^ k * (N : ℝ) ^ (k - A.card) * (N : ℝ) ^ (k - B.card)) := by
  rw [uniformAvg_def']; simp_rw [zTestPassGivenABX_eq]
  rw [← Finset.sum_div, div_div, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    show ((N : ℝ) ^ (k - A.card) * (N : ℝ) ^ (k - B.card)) * ((N ^ k : ℕ) : ℝ) =
      (N : ℝ) ^ k * (N : ℝ) ^ (k - A.card) * (N : ℝ) ^ (k - B.card) by push_cast; ring]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hA : restrictTuple A (f x) = restrictTuple A (f (glueTuple A (restrictTuple A x) w)) <;>
    simp only [hA, ↓reduceIte, true_and, false_and, Finset.card_filter, Finset.sum_const_zero,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma example3_core {k N M' ℓ : ℕ} {c lam δ : ℝ}
    (hk : 5 * ℓ ≤ k) (hℓ : 2 ≤ ℓ) (hM' : 3 ≤ M') (hM'N : M' ≤ N) (hc : 0 < c)
    (heps : 2 * (k : ℝ) ^ 2 / (M' : ℝ) < c * Real.exp (-δ * lam * (k : ℝ)))
    (hδ_exp : Real.exp (-δ * lam * (k : ℝ)) ≤ (1 / 2 : ℝ) ^ (3 * ℓ))
    (hlam_le : lam ≤ ((ℓ : ℝ) - 1) / (k : ℝ)) :
    ∃ f' : (Fin k → Fin N) → (Fin k → Fin M'),
      Real.exp (-δ * lam * (k : ℝ)) ≤ alphaZ (k / 10) f' ∧
      IsEpsDeltaFar (c * alphaZ (k / 10) f') lam f' := by
  classical
  have hkpos : 0 < k := by omega
  have hNpos : 0 < N := by omega
  have hM'pos : 0 < M' := by omega
  let t := k / 10
  let Choice := {I : Finset (Fin k) // I ∈ (Finset.univ : Finset (Fin k)).powersetCard ℓ}
  have hChoice_card : Fintype.card Choice = Nat.choose k ℓ := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hChoice_pos : 0 < Fintype.card Choice := by
    rw [hChoice_card]; exact Nat.choose_pos (by omega)
  have : Nonempty Choice := Fintype.card_pos_iff.mp hChoice_pos
  let master : Choice → Fin k := fun I ↦ I.1ᶜ.min' (Finset.card_pos.mp (by
    rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp I.2).2]; omega))
  let mkF : ((Fin k → Fin N) → Choice) → (Fin k → Fin N) → (Fin k → Fin M') := fun ch x i ↦
    if i ∈ (ch x).1 then balancedMaster N M' (by omega) (x (master (ch x))) else ⟨0, hM'pos⟩
  let Ω := (Fin k → Fin N) → Choice
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  let pairs := disjointPairs k t t
  have hpairs_pos : (0 : ℝ) < (pairs.card : ℝ) := by
    have h0 : 0 + t ≤ k := by omega
    have h1 : t + t ≤ k := by omega
    have hne : pairs.Nonempty := ⟨(intervalFinset k 0 t h0, intervalFinset k t t h1),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, intervalFinset_card h0⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, intervalFinset_card h1⟩⟩,
        disjoint_intervalFinset h0 h1 (by omega)⟩⟩
    exact_mod_cast hne.card_pos
  let pass (p : Finset (Fin k) × Finset (Fin k)) (ch : Ω) (x : Fin k → Fin N)
      (w : (p.1ᶜ : Finset (Fin k)) → Fin N) (u : (p.2ᶜ : Finset (Fin k)) → Fin N) : Prop :=
    let y := glueTuple p.1 (restrictTuple p.1 x) w
    restrictTuple p.1 (mkF ch x) = restrictTuple p.1 (mkF ch y) ∧
      restrictTuple p.2 (mkF ch (glueTuple p.2 (restrictTuple p.2 y) u)) =
        restrictTuple p.2 (mkF ch y)
  have havg : (1 / 2 : ℝ) ^ (3 * ℓ) ≤ uniformAvg (fun ch : Ω ↦ alphaZ t (mkF ch)) := by
    change _ ≤ uniformAvg (fun ch : Ω ↦ alphaZTwo t t (mkF ch))
    rw [uniformAvg_def']; simp_rw [alphaZTwo_eq, uniformAvg_zTestPassGivenABX_eq']
    rw [← Finset.sum_div, div_div, Finset.sum_comm, le_div_iff₀ (mul_pos hpairs_pos hΩ_pos)]
    refine (by rw [Finset.sum_const, nsmul_eq_mul]; ring :
      _ = ∑ _p ∈ pairs, ((1 / 2 : ℝ) ^ (3 * ℓ) * (Fintype.card Ω : ℝ))).trans_le
      (Finset.sum_le_sum fun p hp ↦ ?_)
    have hp' := Finset.mem_filter.mp hp
    have hA : p.1.card = t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp'.1).1).2
    have hB : p.2.card = t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp'.1).2).2
    let C := (p.1 ∪ p.2)ᶜ
    have hC_card : 4 * k ≤ 5 * C.card := by
      have := (Finset.card_union_le p.1 p.2).trans (by omega : p.1.card + p.2.card ≤ t + t)
      have := Finset.card_compl C; rw [compl_compl, Fintype.card_fin] at this; omega
    let Good : Finset Choice := Finset.univ.filter fun I : Choice ↦ I.1 ⊆ C
    have hGood_card : Good.card = Nat.choose C.card ℓ := by
      let e : {I : Choice // I ∈ Good} ≃ C.powersetCard ℓ :=
        { toFun := fun ⟨I, hI⟩ ↦ ⟨I.1, Finset.mem_powersetCard.mpr
            ⟨(Finset.mem_filter.mp hI).2, (Finset.mem_powersetCard.mp I.2).2⟩⟩
          invFun := fun I ↦ ⟨⟨I.1, Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp I.2).2⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp I.2).1⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard]
    have hratio : (1 / 2 : ℝ) ^ ℓ ≤ (Good.card : ℝ) / (Fintype.card Choice : ℝ) := by
      rw [hGood_card, hChoice_card]
      refine choose_div_ge (Finset.card_le_univ C |>.trans_eq (Fintype.card_fin k))
        (by omega) (by norm_num) fun r hr ↦ by
        have : (k : ℝ) ≤ 2 * ((C.card - r : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k ≤ 2 * (C.card - r))
        linarith
    have hratio_le : (Good.card : ℝ) / (Fintype.card Choice : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hChoice_pos)]; exact_mod_cast Finset.card_le_univ Good
    rw [← Finset.sum_div, le_div_iff₀ (by positivity)]
    have hswap : (∑ ch : Ω, ∑ x : Fin k → Fin N, ∑ w : (p.1ᶜ : Finset (Fin k)) → Fin N,
          ∑ u : (p.2ᶜ : Finset (Fin k)) → Fin N, if pass p ch x w u then (1 : ℝ) else 0) =
        ∑ x : Fin k → Fin N, ∑ w : (p.1ᶜ : Finset (Fin k)) → Fin N,
          ∑ u : (p.2ᶜ : Finset (Fin k)) → Fin N,
            ∑ ch : Ω, if pass p ch x w u then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    refine (by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
        Finset.card_compl, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]; ring :
      _ = ∑ _x : Fin k → Fin N, ∑ _w : (p.1ᶜ : Finset (Fin k)) → Fin N,
          ∑ _u : (p.2ᶜ : Finset (Fin k)) → Fin N,
            ((1 / 2 : ℝ) ^ (3 * ℓ) * (Fintype.card Ω : ℝ))).trans_le
      (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun u _ ↦ ?_)
    let y := glueTuple p.1 (restrictTuple p.1 x) w
    let z := glueTuple p.2 (restrictTuple p.2 y) u
    let S : Finset (Fin k → Fin N) := {x, y, z}
    let G := Finset.univ.filter fun ch : Ω ↦ ∀ v ∈ S, ch v ∈ Good
    have hS_le : S.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    have hG_card : (1 / 2 : ℝ) ^ (3 * ℓ) * (Fintype.card Ω : ℝ) ≤ (G.card : ℝ) := by
      rw [← le_div_iff₀ hΩ_pos, card_fun_filter_forall' hChoice_pos S Good]
      exact (by rw [← pow_mul, mul_comm ℓ 3] : (1 / 2 : ℝ) ^ (3 * ℓ) = _).trans_le <|
        (pow_le_pow_left₀ (by positivity) hratio 3).trans
          (pow_le_pow_of_le_one (by positivity) hratio_le hS_le)
    refine hG_card.trans (card_le_sum_ite G (fun ch ↦ pass p ch x w u) fun ch hch ↦ ?_)
    have hcS := (Finset.mem_filter.mp hch).2
    have hni : ∀ v ∈ S, ∀ i ∈ p.1 ∪ p.2, i ∉ (ch v).1 := fun v hv i hi hmem ↦
      Finset.mem_compl.mp ((Finset.mem_filter.mp (hcS v hv)).2 hmem) hi
    constructor <;> funext ⟨i, hi⟩
    · change mkF ch x i = mkF ch y i
      simp [mkF, hni x (by simp [S]) i (Finset.mem_union_left _ hi),
        hni y (by simp [S]) i (Finset.mem_union_left _ hi)]
    · change mkF ch z i = mkF ch y i
      simp [mkF, hni z (by simp [S]) i (Finset.mem_union_right _ hi),
        hni y (by simp [S]) i (Finset.mem_union_right _ hi)]
  obtain ⟨ch, hch⟩ := exists_le_of_le_uniformAvg havg
  have hα : Real.exp (-δ * lam * (k : ℝ)) ≤ alphaZ t (mkF ch) := hδ_exp.trans hch
  refine ⟨mkF ch, hα, balanced_implies_far_tuples hkpos hNpos hM'pos
    (heps.trans_le (mul_le_mul_of_nonneg_left hα hc.le)) hlam_le (mkF ch) (fun x ↦ ?_) ?_⟩
  · have hset : (Finset.univ.filter fun i : Fin k ↦ mkF ch x i ≠ ⟨0, hM'pos⟩) = (ch x).1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkF]
      split_ifs with hi
      · exact ⟨fun _ ↦ hi, fun _ ↦ balancedMaster_ne_zero N M' (by omega) _⟩
      · simp [hi]
    rw [hset, (Finset.mem_powersetCard.mp (ch x).2).2]
  · refine tuple_erase_fiber_card_le' (by omega) hM' hM'N (mkF ch) fun x i ↦ ?_
    by_cases hi : i ∈ (ch x).1
    · exact Or.inr ⟨master (ch x), fun h ↦
        Finset.mem_compl.mp (Finset.min'_mem (ch x).1ᶜ _) (h ▸ hi), by simp [mkF, hi]⟩
    · exact Or.inl (by simp [mkF, hi])

/-- Section 1, Example 3 (noisy direct product function): For every `lam ∈ (0, 1 / 10)` and
`c > 0`, there exist `δ > 0` and `k₀` such that for all `k ≥ k₀` and all sufficiently large
`N, M`, there is `f : (Fin k → Fin N) → (Fin k → Fin M)` with
`Real.exp (-δ * lam * k) ≤ alphaZ (k / 10) f` that is
`(c * alphaZ (k / 10) f, lam)`-far from every direct product function. -/
theorem example3_noisy_direct_product {lam c : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 10) (hc : 0 < c) :
    ∃ δ > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ N₀ M₀ : ℕ, ∀ N ≥ N₀, ∀ M ≥ M₀,
        ∃ f : (Fin k → Fin N) → (Fin k → Fin M),
          Real.exp (-δ * lam * (k : ℝ)) ≤ alphaZ (k / 10) f ∧
          IsEpsDeltaFar (c * alphaZ (k / 10) f) lam f := by
  let δ : ℝ := 4
  refine ⟨δ, by norm_num, max 40 (Nat.ceil (6 / lam) + 1), fun k hk ↦ ?_⟩
  let M₀ : ℕ := Nat.ceil (2 * (k : ℝ) ^ 2 * Real.exp (δ * lam * (k : ℝ)) / c) + 4
  refine ⟨M₀, M₀, fun N hN M hM ↦ ?_⟩
  let M' : ℕ := min M N
  have hM'_ge : M₀ ≤ M' := le_min hM hN
  have hM'3 : 3 ≤ M' := by omega
  have hM'N : M' ≤ N := min_le_right M N
  have hM'M : M' ≤ M := min_le_left M N
  have hk40 : 40 ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h6_le : 6 ≤ lam * (k : ℝ) := by
    have h2 : Nat.ceil (6 / lam) + 1 ≤ k := le_trans (le_max_right 40 _) hk
    have h3 : 6 / lam ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (6 / lam) ≤ k))
    rw [div_le_iff₀ hlam0] at h3; linarith
  let ℓ : ℕ := Nat.floor (lam * (k : ℝ)) + 2
  have hℓ_ge : 2 ≤ ℓ := by omega
  have hℓ_le : (ℓ : ℝ) ≤ lam * (k : ℝ) + 2 := by
    have := Nat.floor_le (by positivity : 0 ≤ lam * (k : ℝ))
    simp only [ℓ, Nat.cast_add, Nat.cast_ofNat]; linarith
  have h5ℓ : 5 * ℓ ≤ k := by
    have : lam * (k : ℝ) ≤ (1 / 10) * (k : ℝ) := mul_le_mul_of_nonneg_right hlam1.le hk_pos.le
    have : (40 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk40
    exact_mod_cast (by linarith : (5 * ℓ : ℝ) ≤ (k : ℝ))
  have hlam_le : lam ≤ ((ℓ : ℝ) - 1) / (k : ℝ) := by
    have := Nat.lt_floor_add_one (lam * (k : ℝ))
    have : lam * (k : ℝ) ≤ (ℓ : ℝ) - 1 := by
      simp only [ℓ, Nat.cast_add, Nat.cast_ofNat]; linarith
    rw [le_div_iff₀ hk_pos]; linarith
  have heps : 2 * (k : ℝ) ^ 2 / (M' : ℝ) < c * Real.exp (-δ * lam * (k : ℝ)) := by
    have hlt : 2 * (k : ℝ) ^ 2 * Real.exp (δ * lam * (k : ℝ)) / c < (M' : ℝ) := by
      have := Nat.le_ceil (2 * (k : ℝ) ^ 2 * Real.exp (δ * lam * (k : ℝ)) / c)
      have : (M₀ : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM'_ge
      simp only [M₀, Nat.cast_add, Nat.cast_ofNat] at this; linarith
    rw [div_lt_iff₀ hc] at hlt
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (M' : ℝ)),
      show c * Real.exp (-δ * lam * (k : ℝ)) * (M' : ℝ) =
        (c * (M' : ℝ)) / Real.exp (δ * lam * (k : ℝ)) by
        rw [show -δ * lam * (k : ℝ) = -(δ * lam * (k : ℝ)) by ring, Real.exp_neg,
          ← div_eq_mul_inv]; ring, lt_div_iff₀ (Real.exp_pos _)]; linarith
  have hδ_exp : Real.exp (-δ * lam * (k : ℝ)) ≤ (1 / 2 : ℝ) ^ (3 * ℓ) := by
    rw [show (1 / 2 : ℝ) ^ (3 * ℓ) = Real.exp (-(3 * (ℓ : ℝ) * Real.log 2)) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
        Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]; congr 1; push_cast; ring]
    apply Real.exp_le_exp.mpr
    have hl2 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num) (by linarith [Real.add_one_lt_exp one_ne_zero])
    have : 3 * (ℓ : ℝ) * Real.log 2 ≤ 3 * (ℓ : ℝ) := by nlinarith
    linarith [show δ = 4 from rfl]
  obtain ⟨f', hf'1, hf'2⟩ := example3_core h5ℓ hℓ_ge hM'3 hM'N hc heps hδ_exp hlam_le
  exact ⟨fun x i ↦ Fin.castLE hM'M (f' x i), by rwa [liftTupleFun_alphaZ hM'M f'],
    by rw [liftTupleFun_alphaZ hM'M f']; exact liftTupleFun_isEpsDeltaFar (by omega) hM'M hf'2⟩

end Papers.lipics_ccc_2017_29

end
