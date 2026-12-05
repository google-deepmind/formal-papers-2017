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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Papers.lipics_ccc_2017_29.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B: Reduction from Functions Over Sets to Tuples (`lipics-ccc-2017-29`)

Formalizes Appendix B (Definitions 61–62, collision bounds `p₁`, `p₂`, Claims 63–64, and lifting
bijections) of Dinur and Livni Navon, *Exponentially Small Soundness for the Direct Product Z-Test*
(LIPIcs CCC 2017, DOI `10.4230/LIPIcs.CCC.2017.29`), under standard Lean axioms.

## Main definitions

- `hasUniqueCoords`, `nonInjProb`, `nonInjCondProb`, `nonInjCondProbVal`: uniqueness predicate
  `U(x)` and collision probabilities `p₁`, `p₂`.
- `setFunLiftOption`, `setFunLift`: lifted tuple functions `f'` from a set function `f`
  (Definition 61).
- `setAgreementFrac`, `setTestItem3PassProb`, `alphaVOption`: conditional set agreement fraction,
  Item 3 acceptance probability, and `⊥`-rejecting V-test acceptance probability (Definition 62).

## Main results

- `nonInjProb_le`, `nonInjCondProb_le`, `nonInjCondProbVal_le`: `p₁, p₂ ≤ k^2 / (2 N)`.
- `alphaZSet_le_setTestItem3PassProb`: Test 4 acceptance is bounded by Item 3 acceptance.
- `claim63`, `alphaV_setFunLift_ge`: exact reduction of the `⊥`-rejecting V-test on `f'` to Item 3
  of Test 4 (Claim 63).
- `claim64`: conditional consistency density of `f'` in terms of set agreement (Claim 64).
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

private lemma glueTuple_of_mem' {k : ℕ} {α : Type*} {A : Finset (Fin k)}
    {r : A → α} {w : (Aᶜ : Finset (Fin k)) → α} {i : Fin k} (hi : i ∈ A) :
    glueTuple A r w i = r ⟨i, hi⟩ := dite_eq_left hi

private lemma glueTuple_of_not_mem' {k : ℕ} {α : Type*} {A : Finset (Fin k)}
    {r : A → α} {w : (Aᶜ : Finset (Fin k)) → α} {i : Fin k} (hi : i ∉ A) :
    glueTuple A r w i = w ⟨i, Finset.mem_compl.mpr hi⟩ := dite_eq_right hi

private lemma restrictTuple_apply' {k : ℕ} {α : Type*} (A : Finset (Fin k)) (x : Fin k → α)
    (j : A) : restrictTuple A x j = x j.1 := rfl

private lemma setFunAt_congr {N M k : ℕ} (f : SetFun N M k) {S₁ S₂ : Finset (Fin N)}
    (hS : S₁ = S₂) (hS₁ : S₁.card = k) (hS₂ : S₂.card = k) {a₁ a₂ : Fin N}
    (ha : a₁ = a₂) (ha₁ : a₁ ∈ S₁) (ha₂ : a₂ ∈ S₂) :
    setFunAt f hS₁ ha₁ = setFunAt f hS₂ ha₂ := by
  subst hS; subst ha; rfl

/-! ### 1. Appendix B: Unique Coordinates and Collision Probabilities (`p₁`, `p₂`) -/

/-- Coordinate-uniqueness predicate `U(x) = 1` (`x : Fin k → Fin N` is injective). -/
@[expose] def hasUniqueCoords {k N : ℕ} (x : Fin k → Fin N) : Prop :=
  Function.Injective x

/-- Probability `p₁ = Pr_{x ∈ [N]^k}[U(x) = 0]` that a uniform tuple has repeated coordinates. -/
def nonInjProb (k N : ℕ) : ℝ :=
  uniformProb (fun x : Fin k → Fin N ↦ ¬ Function.Injective x)

/-- Conditional probability `p₂ = Pr_w[U(r, w) = 0]` given `r : A → Fin N`. -/
def nonInjCondProb {k N : ℕ} (A : Finset (Fin k)) (r : A → Fin N) : ℝ :=
  uniformProb (fun w : (Aᶜ : Finset (Fin k)) → Fin N ↦ ¬ Function.Injective (glueTuple A r w))

/-- Closed-form value of `p₂` for `|A| = t` and injective `r`. -/
def nonInjCondProbVal (k N t : ℕ) : ℝ :=
  1 - (Nat.descFactorial (N - t) (k - t) : ℝ) / (N : ℝ) ^ (k - t)

theorem nonInjProb_eq (k N : ℕ) :
    nonInjProb k N = uniformProb (fun x : Fin k → Fin N ↦ ¬ Function.Injective x) := by
  unfold nonInjProb; rfl

theorem nonInjCondProb_eq {k N : ℕ} (A : Finset (Fin k)) (r : A → Fin N) :
    nonInjCondProb A r =
      uniformProb (fun w : (Aᶜ : Finset (Fin k)) → Fin N ↦
        ¬ Function.Injective (glueTuple A r w)) := by
  unfold nonInjCondProb; rfl

theorem nonInjProb_nonneg (k N : ℕ) : 0 ≤ nonInjProb k N :=
  uniformProb_nonneg _

theorem nonInjProb_le_one (k N : ℕ) : nonInjProb k N ≤ 1 :=
  uniformProb_le_one _

theorem nonInjCondProb_nonneg {k N : ℕ} (A : Finset (Fin k)) (r : A → Fin N) :
    0 ≤ nonInjCondProb A r :=
  uniformProb_nonneg _

theorem nonInjCondProb_le_one {k N : ℕ} (A : Finset (Fin k)) (r : A → Fin N) :
    nonInjCondProb A r ≤ 1 :=
  uniformProb_le_one _

private lemma descFactorial_one_sub_le (N t m : ℕ) (hN : 0 < N) (htm : t + m ≤ N) :
    1 - ((N - t).descFactorial m : ℝ) / (N : ℝ) ^ m ≤
      (∑ i ∈ Finset.range m, ((t + i : ℕ) : ℝ)) / (N : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have htm' : t + m ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hih := ih htm'
    set a : ℝ := ((N - t).descFactorial m : ℝ) / (N : ℝ) ^ m
    have ha_le : a ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hle : (N - t).descFactorial m ≤ N ^ m :=
        (Nat.descFactorial_le_pow (N - t) m).trans (Nat.pow_le_pow_left (Nat.sub_le N t) _)
      exact_mod_cast hle
    have hstep : ((N - t).descFactorial (m + 1) : ℝ) / (N : ℝ) ^ (m + 1) =
        (1 - ((t + m : ℕ) : ℝ) / (N : ℝ)) * a := by
      rw [Nat.descFactorial_succ, pow_succ, Nat.cast_mul]
      have hsub : ((N - t - m : ℕ) : ℝ) = (N : ℝ) - ((t + m : ℕ) : ℝ) := by
        have h1 : N - t - m = N - (t + m) := Nat.sub_sub N t m
        rw [h1, Nat.cast_sub htm']
      rw [hsub]; dsimp only [a]; field_simp [hN_pos.ne']
    have hmul : (((t + m : ℕ) : ℝ) / (N : ℝ)) * a ≤ ((t + m : ℕ) : ℝ) / (N : ℝ) := by
      have hnn : 0 ≤ ((t + m : ℕ) : ℝ) / (N : ℝ) := by positivity
      nlinarith
    rw [Finset.sum_range_succ, add_div, hstep]
    linarith

private lemma two_mul_sum_range_add_le (t m : ℕ) :
    2 * (∑ i ∈ Finset.range m, (t + i)) ≤ (t + m) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsq : (t + (m + 1)) ^ 2 = (t + m) ^ 2 + 2 * (t + m) + 1 := by ring
    omega

private lemma one_sub_descFactorial_div_le (k N t : ℕ) (ht : t ≤ k) (hN : 0 < N) :
    1 - ((N - t).descFactorial (k - t) : ℝ) / (N : ℝ) ^ (k - t) ≤
      (k : ℝ) ^ 2 / (2 * (N : ℝ)) := by
  by_cases hkN : k ≤ N
  · have h1 := descFactorial_one_sub_le N t (k - t) hN (by omega)
    have h2 : (∑ i ∈ Finset.range (k - t), ((t + i : ℕ) : ℝ)) ≤ (k : ℝ) ^ 2 / 2 := by
      have hnat : 2 * (∑ i ∈ Finset.range (k - t), (t + i)) ≤ k ^ 2 := by
        have h := two_mul_sum_range_add_le t (k - t)
        rwa [Nat.add_sub_of_le ht] at h
      have hcast : 2 * (∑ i ∈ Finset.range (k - t), ((t + i : ℕ) : ℝ)) ≤ (k : ℝ) ^ 2 := by
        exact_mod_cast hnat
      linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    calc 1 - ((N - t).descFactorial (k - t) : ℝ) / (N : ℝ) ^ (k - t)
        ≤ (∑ i ∈ Finset.range (k - t), ((t + i : ℕ) : ℝ)) / (N : ℝ) := h1
      _ ≤ ((k : ℝ) ^ 2 / 2) / (N : ℝ) := div_le_div_of_nonneg_right h2 hN_pos.le
      _ = (k : ℝ) ^ 2 / (2 * (N : ℝ)) := by ring
  · have hle1 : 1 - ((N - t).descFactorial (k - t) : ℝ) / (N : ℝ) ^ (k - t) ≤ 1 := by
      have hnn : 0 ≤ ((N - t).descFactorial (k - t) : ℝ) / (N : ℝ) ^ (k - t) := by positivity
      linarith
    have hone_le : (1 : ℝ) ≤ (k : ℝ) ^ 2 / (2 * (N : ℝ)) := by
      rw [one_le_div (by positivity)]
      have hnat : 2 * N ≤ k ^ 2 := by nlinarith
      exact_mod_cast hnat
    exact hle1.trans hone_le

theorem glueTuple_inj_iff {k N : ℕ} {A : Finset (Fin k)}
    {r : A → Fin N} (hr : Function.Injective r) (w : (Aᶜ : Finset (Fin k)) → Fin N) :
    Function.Injective (glueTuple A r w) ↔
      Function.Injective w ∧ ∀ i : (Aᶜ : Finset (Fin k)), ∀ j : A, w i ≠ r j := by
  constructor
  · intro h
    refine ⟨fun i₁ i₂ heq ↦ ?_, fun i j heq ↦ ?_⟩
    · have h1 := @h i₁.1 i₂.1 (by
        rw [glueTuple_of_not_mem' (Finset.mem_compl.mp i₁.2),
          glueTuple_of_not_mem' (Finset.mem_compl.mp i₂.2)]
        exact heq)
      exact Subtype.ext h1
    · have h1 := @h i.1 j.1 (by
        rw [glueTuple_of_not_mem' (Finset.mem_compl.mp i.2), glueTuple_of_mem' j.2]
        exact heq)
      exact Finset.mem_compl.mp i.2 (h1 ▸ j.2)
  · rintro ⟨hw, hdisj⟩ i₁ i₂ heq
    by_cases h1 : i₁ ∈ A <;> by_cases h2 : i₂ ∈ A
    · rw [glueTuple_of_mem' h1, glueTuple_of_mem' h2] at heq
      exact congrArg Subtype.val (hr heq)
    · rw [glueTuple_of_mem' h1, glueTuple_of_not_mem' h2] at heq
      exact absurd heq.symm (hdisj ⟨i₂, Finset.mem_compl.mpr h2⟩ ⟨i₁, h1⟩)
    · rw [glueTuple_of_not_mem' h1, glueTuple_of_mem' h2] at heq
      exact absurd heq (hdisj ⟨i₁, Finset.mem_compl.mpr h1⟩ ⟨i₂, h2⟩)
    · rw [glueTuple_of_not_mem' h1, glueTuple_of_not_mem' h2] at heq
      exact congrArg Subtype.val (hw heq)

private lemma card_inj_tuples (k N : ℕ) :
    (Finset.univ.filter fun x : Fin k → Fin N ↦ Function.Injective x).card =
      Nat.descFactorial N k := by
  rw [← Fintype.card_subtype]
  let e : {x : Fin k → Fin N // Function.Injective x} ≃ (Fin k ↪ Fin N) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun f ↦ ⟨f, f.injective⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

theorem one_sub_nonInjProb_eq (k N : ℕ) (hN : 0 < N) :
    1 - nonInjProb k N = (Nat.descFactorial N k : ℝ) / (N : ℝ) ^ k := by
  classical
  have hcardX : (Fintype.card (Fin k → Fin N) : ℝ) = (N : ℝ) ^ k := by
    simp [Fintype.card_fin]
  have hpart :
      (Finset.univ.filter fun x : Fin k → Fin N ↦ Function.Injective x).card +
        (Finset.univ.filter fun x : Fin k → Fin N ↦ ¬ Function.Injective x).card = N ^ k := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  rw [nonInjProb_eq, uniformProb_eq, hcardX]
  have hpos : (N : ℝ) ^ k ≠ 0 := by positivity
  have hnat : ((Finset.univ.filter fun x : Fin k → Fin N ↦ Function.Injective x).card : ℝ) +
      ((Finset.univ.filter fun x : Fin k → Fin N ↦ ¬ Function.Injective x).card : ℝ) =
      (N : ℝ) ^ k := by exact_mod_cast hpart
  rw [card_inj_tuples] at hnat
  field_simp [hpos]
  linarith

private lemma card_inj_glueTuple {k N t : ℕ} {A : Finset (Fin k)} (hA : A.card = t)
    {r : A → Fin N} (hr : Function.Injective r) :
    (Finset.univ.filter fun w : (Aᶜ : Finset (Fin k)) → Fin N ↦
        Function.Injective (glueTuple A r w)).card =
      Nat.descFactorial (N - t) (k - t) := by
  classical
  let W : Finset (Fin N) := Finset.univ.image r
  have hW_card : W.card = t := by
    rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_coe, hA]
  have hWc_card : Fintype.card (Wᶜ : Finset (Fin N)) = N - t := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hW_card]
  have hAc_card : Fintype.card (Aᶜ : Finset (Fin k)) = k - t := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hA]
  let e : {w : (Aᶜ : Finset (Fin k)) → Fin N // Function.Injective (glueTuple A r w)} ≃
      ((Aᶜ : Finset (Fin k)) ↪ (Wᶜ : Finset (Fin N))) :=
    { toFun := fun ⟨w, hw⟩ ↦
        { toFun := fun i ↦ ⟨w i, by
            rw [Finset.mem_compl]
            intro hmem
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
            exact ((glueTuple_inj_iff hr w).mp hw).2 i j hj.symm⟩
          inj' := fun i₁ i₂ h ↦
            ((glueTuple_inj_iff hr w).mp hw).1 (congrArg Subtype.val h) }
      invFun := fun f ↦
        ⟨fun i ↦ (f i).1, (glueTuple_inj_iff hr _).mpr ⟨
          fun i₁ i₂ h ↦ f.injective (Subtype.ext h),
          fun i j heq ↦ Finset.mem_compl.mp (f i).2
            (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq, hAc_card, hWc_card]

private lemma one_sub_nonInjCondProb_eq {k N t : ℕ} (hN : 0 < N)
    {A : Finset (Fin k)} (hA : A.card = t) {r : A → Fin N} (hr : Function.Injective r) :
    1 - nonInjCondProb A r = (Nat.descFactorial (N - t) (k - t) : ℝ) / (N : ℝ) ^ (k - t) := by
  classical
  have hAc_card : Fintype.card (Aᶜ : Finset (Fin k)) = k - t := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hA]
  have hcardW : (Fintype.card ((Aᶜ : Finset (Fin k)) → Fin N) : ℝ) = (N : ℝ) ^ (k - t) := by
    rw [Fintype.card_fun, Fintype.card_fin, hAc_card]; push_cast; rfl
  have hpart :
      (Finset.univ.filter fun w : (Aᶜ : Finset (Fin k)) → Fin N ↦
        Function.Injective (glueTuple A r w)).card +
      (Finset.univ.filter fun w : (Aᶜ : Finset (Fin k)) → Fin N ↦
        ¬ Function.Injective (glueTuple A r w)).card = N ^ (k - t) := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, hAc_card]
  rw [nonInjCondProb_eq, uniformProb_eq, hcardW]
  have hpos : (N : ℝ) ^ (k - t) ≠ 0 := by positivity
  have hnat :
      ((Finset.univ.filter fun w : (Aᶜ : Finset (Fin k)) → Fin N ↦
        Function.Injective (glueTuple A r w)).card : ℝ) +
      ((Finset.univ.filter fun w : (Aᶜ : Finset (Fin k)) → Fin N ↦
        ¬ Function.Injective (glueTuple A r w)).card : ℝ) = (N : ℝ) ^ (k - t) := by
    exact_mod_cast hpart
  rw [card_inj_glueTuple hA hr] at hnat
  field_simp [hpos]
  linarith

theorem nonInjCondProb_eq_val {k N t : ℕ} (hN : 0 < N)
    {A : Finset (Fin k)} (hA : A.card = t) {r : A → Fin N} (hr : Function.Injective r) :
    nonInjCondProb A r = nonInjCondProbVal k N t := by
  have h1 := one_sub_nonInjCondProb_eq hN hA hr
  unfold nonInjCondProbVal
  linarith

theorem one_sub_nonInjCondProbVal_eq (k N t : ℕ) :
    1 - nonInjCondProbVal k N t =
      (Nat.descFactorial (N - t) (k - t) : ℝ) / (N : ℝ) ^ (k - t) := by
  unfold nonInjCondProbVal; ring

theorem nonInjCondProbVal_nonneg (k N t : ℕ) : 0 ≤ nonInjCondProbVal k N t := by
  unfold nonInjCondProbVal
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · cases k - t <;> norm_num
  · rw [sub_nonneg, div_le_one (by positivity)]
    have hle : Nat.descFactorial (N - t) (k - t) ≤ N ^ (k - t) :=
      (Nat.descFactorial_le_pow (N - t) (k - t)).trans
        (Nat.pow_le_pow_left (Nat.sub_le N t) _)
    exact_mod_cast hle

/-- Upper bound `p₁ ≤ k^2 / (2 N)` (`paper.md` line 2100). -/
theorem nonInjProb_le (k N : ℕ) :
    nonInjProb k N ≤ (k : ℝ) ^ 2 / (2 * (N : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : (Finset.univ.filter fun x : Fin 0 → Fin 0 ↦ ¬ Function.Injective x) = ∅ := by
        ext x; simp [Function.Injective]
      rw [nonInjProb_eq, uniformProb_eq, h0, Finset.card_empty, Nat.cast_zero, zero_div]
      norm_num
    · have hcard : Fintype.card (Fin k → Fin 0) = 0 := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, zero_pow hk.ne']
      rw [nonInjProb_eq, uniformProb_eq, hcard, Nat.cast_zero, div_zero]; simp
  · have h1 := one_sub_nonInjProb_eq k N hN
    have h2 := one_sub_descFactorial_div_le k N 0 (Nat.zero_le k) hN
    simp only [Nat.sub_zero] at h2
    linarith

/-- Upper bound `p₂ ≤ k^2 / (2 N)` (`paper.md` line 2106). -/
theorem nonInjCondProb_le {k N : ℕ} (A : Finset (Fin k)) {r : A → Fin N}
    (hr : Function.Injective r) :
    nonInjCondProb A r ≤ (k : ℝ) ^ 2 / (2 * (N : ℝ)) := by
  classical
  have hAc_card : Fintype.card (Aᶜ : Finset (Fin k)) = k - A.card := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rcases Nat.eq_zero_or_pos (k - A.card) with hkc | hkc
    · have hsub : (Finset.univ.filter fun w : (Aᶜ : Finset (Fin k)) → Fin 0 ↦
          ¬ Function.Injective (glueTuple A r w)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        apply (Finset.mem_filter.mp hw).2
        rw [glueTuple_inj_iff hr]
        have he : IsEmpty (Aᶜ : Finset (Fin k)) := Fintype.card_eq_zero_iff.mp (hAc_card.trans hkc)
        exact ⟨fun i ↦ he.elim i, fun i ↦ he.elim i⟩
      rw [nonInjCondProb_eq, uniformProb_eq, hsub, Finset.card_empty, Nat.cast_zero, zero_div]
      norm_num
    · have hcard : Fintype.card ((Aᶜ : Finset (Fin k)) → Fin 0) = 0 := by
        rw [Fintype.card_fun, Fintype.card_fin, hAc_card, zero_pow hkc.ne']
      rw [nonInjCondProb_eq, uniformProb_eq, hcard, Nat.cast_zero, div_zero]; simp
  · have h1 := one_sub_nonInjCondProb_eq hN rfl hr
    have h2 := one_sub_descFactorial_div_le k N A.card (by
      simpa [Fintype.card_fin] using Finset.card_le_univ A) hN
    linarith

theorem nonInjCondProbVal_le {k N t : ℕ} (ht : t ≤ k) (hkN : k ≤ N) :
    nonInjCondProbVal k N t ≤ (k : ℝ) ^ 2 / (2 * (N : ℝ)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have ht0 : t = 0 := by omega
    have hk0 : k = 0 := by omega
    subst ht0 hk0; unfold nonInjCondProbVal; norm_num
  · unfold nonInjCondProbVal
    exact one_sub_descFactorial_div_le k N t ht hN

/-! ### 2. Definition 61: Lifted Tuple Functions `f'` -/

/-- Lifted optional tuple function `f' : [N]^k → Option ([M]^k)` from a set function `f`
(Definition 61): returns `some` with the values of `f` on the image set when `x` has unique
coordinates, and `none` (`⊥`) otherwise. -/
@[expose] def setFunLiftOption {N M k : ℕ} (f : SetFun N M k)
    (x : Fin k → Fin N) : Option (Fin k → Fin M) :=
  @dite _ (Function.Injective x) (Classical.propDecidable _)
    (fun hx ↦
      have hcard : (Finset.univ.image x).card = k := by
        rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
      some (fun i ↦ setFunAt f hcard (Finset.mem_image_of_mem x (Finset.mem_univ i))))
    (fun _ ↦ none)

/-- Lifted tuple function `f' : [N]^k → [M + 1]^k` from a set function `f` (Definition 61):
maps injective tuples into `Fin M ↪ Fin (M + 1)` via `Fin.castAdd 1`, and non-injective tuples
to the distinguished `⊥` symbol `⟨M, Nat.lt_succ_self M⟩`. -/
@[expose] def setFunLift {N M k : ℕ} (f : SetFun N M k)
    (x : Fin k → Fin N) : Fin k → Fin (M + 1) :=
  @dite _ (Function.Injective x) (Classical.propDecidable _)
    (fun hx ↦
      have hcard : (Finset.univ.image x).card = k := by
        rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
      fun i ↦ (setFunAt f hcard (Finset.mem_image_of_mem x (Finset.mem_univ i))).castAdd 1)
    (fun _ _ ↦ ⟨M, Nat.lt_succ_self M⟩)

theorem setFunLiftOption_of_inj {N M k : ℕ} (f : SetFun N M k) {x : Fin k → Fin N}
    (hx : Function.Injective x) {S : Finset (Fin N)} (hS : Finset.univ.image x = S)
    (hSc : S.card = k) :
    setFunLiftOption f x =
      some (fun i ↦ setFunAt f hSc (hS ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))) := by
  unfold setFunLiftOption
  rw [dite_eq_left hx]
  dsimp only
  congr 1; funext i
  exact setFunAt_congr f hS _ hSc rfl _ _

theorem setFunLiftOption_of_not_inj {N M k : ℕ} (f : SetFun N M k) {x : Fin k → Fin N}
    (hx : ¬ Function.Injective x) :
    setFunLiftOption f x = none := by
  unfold setFunLiftOption
  exact dite_eq_right hx

theorem setFunLift_of_inj {N M k : ℕ} (f : SetFun N M k) {x : Fin k → Fin N}
    (hx : Function.Injective x) {S : Finset (Fin N)} (hS : Finset.univ.image x = S)
    (hSc : S.card = k) (i : Fin k) :
    setFunLift f x i =
      (setFunAt f hSc (hS ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))).castAdd 1 := by
  unfold setFunLift
  rw [dite_eq_left hx]
  exact congrArg (Fin.castAdd 1) (setFunAt_congr f hS _ hSc rfl _ _)

theorem setFunLift_of_not_inj {N M k : ℕ} (f : SetFun N M k) {x : Fin k → Fin N}
    (hx : ¬ Function.Injective x) (i : Fin k) :
    setFunLift f x i = ⟨M, Nat.lt_succ_self M⟩ := by
  unfold setFunLift
  rw [dite_eq_right hx]

theorem image_glueTuple {k N : ℕ} (A : Finset (Fin k))
    (r : A → Fin N) (w : (Aᶜ : Finset (Fin k)) → Fin N) :
    Finset.univ.image (glueTuple A r w) = Finset.univ.image w ∪ Finset.univ.image r := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ A
    · exact Or.inr ⟨⟨i, hi⟩, (glueTuple_of_mem' hi).symm⟩
    · exact Or.inl ⟨⟨i, Finset.mem_compl.mpr hi⟩, (glueTuple_of_not_mem' hi).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨i.1, glueTuple_of_not_mem' (Finset.mem_compl.mp i.2)⟩
    · exact ⟨j.1, glueTuple_of_mem' j.2⟩

theorem inj_glueTuple_images {k N t : ℕ} {A : Finset (Fin k)} (hA : A.card = t)
    {r : A → Fin N} {w : (Aᶜ : Finset (Fin k)) → Fin N}
    (h : Function.Injective (glueTuple A r w)) :
    Function.Injective r ∧ Function.Injective w ∧
      (Finset.univ.image r).card = t ∧
      (Finset.univ.image w).card = k - t ∧
      Disjoint (Finset.univ.image w) (Finset.univ.image r) := by
  have hr : Function.Injective r := fun i₁ i₂ heq ↦ by
    have h1 := @h i₁.1 i₂.1 (by rw [glueTuple_of_mem' i₁.2, glueTuple_of_mem' i₂.2]; exact heq)
    exact Subtype.ext h1
  obtain ⟨hw, hdisj⟩ := (glueTuple_inj_iff hr w).mp h
  refine ⟨hr, hw, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_coe, hA]
  · rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_coe,
      Finset.card_compl, Fintype.card_fin, hA]
  · rw [Finset.disjoint_left]
    intro a haw har
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haw
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp har
    exact hdisj i j hj.symm

private lemma restrictTuple_setFunLiftOption_eq_iff {N M k t : ℕ} (ht : t ≤ k)
    (f : SetFun N M k) {A : Finset (Fin k)}
    {r : A → Fin N} {w₁ w₂ : (Aᶜ : Finset (Fin k)) → Fin N}
    (h1 : Function.Injective (glueTuple A r w₁))
    (h2 : Function.Injective (glueTuple A r w₂))
    {W X Y : Finset (Fin N)} (hW : W.card = t) (hX : X.card = k - t) (hY : Y.card = k - t)
    (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (hW_eq : Finset.univ.image r = W) (hX_eq : Finset.univ.image w₁ = X)
    (hY_eq : Finset.univ.image w₂ = Y) :
    (∃ fx fy : Fin k → Fin M,
        setFunLiftOption f (glueTuple A r w₁) = some fx ∧
        setFunLiftOption f (glueTuple A r w₂) = some fy ∧
        restrictTuple A fx = restrictTuple A fy) ↔
      setAgreeOnW ht f W X Y hW hX hY hXW hYW := by
  have hXWc : (X ∪ W).card = k := by rw [Finset.card_union_of_disjoint hXW, hX, hW]; omega
  have hYWc : (Y ∪ W).card = k := by rw [Finset.card_union_of_disjoint hYW, hY, hW]; omega
  have himg1 : Finset.univ.image (glueTuple A r w₁) = X ∪ W := by
    rw [image_glueTuple, hX_eq, hW_eq]
  have himg2 : Finset.univ.image (glueTuple A r w₂) = Y ∪ W := by
    rw [image_glueTuple, hY_eq, hW_eq]
  rw [setFunLiftOption_of_inj f h1 himg1 hXWc, setFunLiftOption_of_inj f h2 himg2 hYWc,
    setAgreeOnW_iff]
  dsimp only
  constructor
  · rintro ⟨fx, fy, hfx, hfy, hreq⟩ a haW
    have hfx' := Option.some.inj hfx
    have hfy' := Option.some.inj hfy
    subst hfx'; subst hfy'
    have haW' : a ∈ Finset.univ.image r := hW_eq.symm ▸ haW
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp haW'
    have hval := congrFun hreq j
    rw [restrictTuple_apply', restrictTuple_apply'] at hval
    have hj1 : glueTuple A r w₁ j.1 = r j := glueTuple_of_mem' j.2
    have hj2 : glueTuple A r w₂ j.1 = r j := glueTuple_of_mem' j.2
    calc setFunAt f _ (Finset.mem_union_right X haW)
        = setFunAt f hXWc (himg1 ▸ Finset.mem_image_of_mem (glueTuple A r w₁)
            (Finset.mem_univ j.1)) := setFunAt_congr f rfl _ hXWc hj1.symm _ _
      _ = setFunAt f hYWc (himg2 ▸ Finset.mem_image_of_mem (glueTuple A r w₂)
            (Finset.mem_univ j.1)) := hval
      _ = setFunAt f _ (Finset.mem_union_right Y haW) :=
            setFunAt_congr f rfl hYWc _ hj2 _ _
  · intro hagree
    refine ⟨_, _, rfl, rfl, funext fun j ↦ ?_⟩
    rw [restrictTuple_apply', restrictTuple_apply']
    have hj1 : glueTuple A r w₁ j.1 = r j := glueTuple_of_mem' j.2
    have hj2 : glueTuple A r w₂ j.1 = r j := glueTuple_of_mem' j.2
    have hrj : r j ∈ W := hW_eq ▸ Finset.mem_image_of_mem r (Finset.mem_univ j)
    calc setFunAt f hXWc (himg1 ▸ Finset.mem_image_of_mem (glueTuple A r w₁)
            (Finset.mem_univ j.1))
        = setFunAt f _ (Finset.mem_union_right X hrj) :=
            setFunAt_congr f rfl hXWc _ hj1 _ _
      _ = setFunAt f _ (Finset.mem_union_right Y hrj) := hagree (r j) hrj
      _ = setFunAt f hYWc (himg2 ▸ Finset.mem_image_of_mem (glueTuple A r w₂)
            (Finset.mem_univ j.1)) := setFunAt_congr f rfl _ hYWc hj2.symm _ _

private lemma card_inj_with_image {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (S : Finset α) (hS : S.card = Fintype.card ι) :
    (Finset.univ.filter fun f : ι → α ↦ Function.Injective f ∧ Finset.univ.image f = S).card =
      (Fintype.card ι).factorial := by
  classical
  let e : {f : ι → α // Function.Injective f ∧ Finset.univ.image f = S} ≃ (ι ≃ S) :=
    { toFun := fun ⟨f, hinj, himg⟩ ↦
        Equiv.ofBijective
          (fun i ↦ ⟨f i, himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
          ⟨fun i₁ i₂ h ↦ hinj (congrArg Subtype.val h), fun ⟨a, ha⟩ ↦ by
            rw [← himg, Finset.mem_image] at ha
            obtain ⟨i, _, hi⟩ := ha; exact ⟨i, Subtype.ext hi⟩⟩
      invFun := fun g ↦
        ⟨fun i ↦ (g i).1, fun i₁ i₂ h ↦ g.injective (Subtype.ext h), by
          ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (g i).2, fun ha ↦ ⟨g.symm ⟨a, ha⟩, by simp⟩⟩⟩
      left_inv := fun ⟨_, _, _⟩ ↦ by ext i; rfl
      right_inv := fun _ ↦ by ext i; rfl }
  have hcardS : Fintype.card S = Fintype.card ι := by rw [Fintype.card_coe, hS]
  let e2 : (ι ≃ S) ≃ Equiv.Perm ι := Equiv.equivCongr (Equiv.refl ι) (Fintype.equivOfCardEq hcardS)
  rw [← Fintype.card_subtype, Fintype.card_congr (e.trans e2), Fintype.card_perm]

theorem choose_mul_factorial_eq_descFactorial (n m : ℕ) :
    n.choose m * m.factorial = n.descFactorial m := by
  by_cases hmn : m ≤ n
  · apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n - m))
    calc n.choose m * m.factorial * (n - m).factorial
        = n.factorial := Nat.choose_mul_factorial_mul_factorial hmn
      _ = (n - m).factorial * n.descFactorial m := (Nat.factorial_mul_descFactorial hmn).symm
      _ = n.descFactorial m * (n - m).factorial := mul_comm _ _
  · push Not at hmn
    rw [Nat.choose_eq_zero_of_lt hmn, zero_mul, Nat.descFactorial_eq_zero_iff_lt.mpr hmn]

theorem descFactorial_split {N k t : ℕ} (ht : t ≤ k) :
    N.descFactorial t * (N - t).descFactorial (k - t) = N.descFactorial k := by
  suffices ∀ a b : ℕ, N.descFactorial a * (N - a).descFactorial b = N.descFactorial (a + b) by
    simpa [Nat.add_sub_of_le ht] using this t (k - t)
  intro a b
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.descFactorial_succ, Nat.add_succ, Nat.descFactorial_succ, ← ih, Nat.sub_sub]
    ring

/-! ### 3. Definition 62 & Claim 63: Set-to-Tuple V-Test Reduction -/

/-- Set `V_{W, X}` of `Y ∈ Wᶜ.powersetCard (k - t)` satisfying `f(X ∪ W)_W = f(Y ∪ W)_W`. -/
def goodYSets {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) :
    Finset {S // S ∈ Wᶜ.powersetCard (k - t)} :=
  cfilter (Wᶜ.powersetCard (k - t)).attach fun Y ↦
    let hYmem := Finset.mem_powersetCard.mp Y.2
    have hY : Y.1.card = k - t := hYmem.2
    have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦
      Finset.mem_compl.mp (hYmem.1 ha)
    setAgreeOnW ht f W X Y.1 hW hX hY hXW hYW

theorem mem_goodYSets {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W)
    (Y : {S // S ∈ Wᶜ.powersetCard (k - t)}) :
    Y ∈ goodYSets ht f W X hW hX hXW ↔
      let hYmem := Finset.mem_powersetCard.mp Y.2
      have hY : Y.1.card = k - t := hYmem.2
      have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦
        Finset.mem_compl.mp (hYmem.1 ha)
      setAgreeOnW ht f W X Y.1 hW hX hY hXW hYW := by
  unfold goodYSets
  simp [mem_cfilter]

theorem goodYSets_card_le {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) :
    (goodYSets ht f W X hW hX hXW).card ≤ (Wᶜ.powersetCard (k - t)).card := by
  unfold goodYSets
  exact (cfilter_card_le _ _).trans_eq Finset.card_attach

theorem isDPPair_iff_goodYSets {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (ε η α : ℝ) (W X : Finset (Fin N))
    (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) :
    IsDPPair ht f ε η α W X hW hX hXW ↔
      IsGoodPair ht f ε η W X hW hX hXW ∧
      ∃ g : Fin N → Fin M,
        ((cfilter (goodYSets ht f W X hW hX hXW) fun Y ↦
          let hYmem := Finset.mem_powersetCard.mp Y.2
          have hY : Y.1.card = k - t := hYmem.2
          have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦
            Finset.mem_compl.mp (hYmem.1 ha)
          have hYWc : (Y.1 ∪ W).card = k := by
            rw [Finset.card_union_of_disjoint hYW, hY, hW]; omega
          3 * α * (k : ℝ) <
            ((Y.1.attach.filter fun a ↦
              setFunAt f hYWc (Finset.mem_union_left W a.2) ≠ g a.1).card : ℝ)).card : ℝ) /
          ((goodYSets ht f W X hW hX hXW).card : ℝ) ≤ 2 * ε ^ 2 := by
  rw [isDPPair_iff]; unfold goodYSets; rfl

/-- Conditional Item-3 agreement fraction `Pr_Y[f(X ∪ W)_W = f(Y ∪ W)_W | Y ∩ W = ∅]`. -/
def setAgreementFrac {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) : ℝ :=
  ((goodYSets ht f W X hW hX hXW).card : ℝ) / ((Wᶜ.powersetCard (k - t)).card : ℝ)

theorem setAgreementFrac_eq {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) :
    setAgreementFrac ht f W X hW hX hXW =
      ((goodYSets ht f W X hW hX hXW).card : ℝ) / ((Wᶜ.powersetCard (k - t)).card : ℝ) := by
  unfold setAgreementFrac; rfl

theorem isGoodPair_iff_setAgreementFrac {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (ε η : ℝ) (W X : Finset (Fin N))
    (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) :
    IsGoodPair ht f ε η W X hW hX hXW ↔ (ε / 2) * η < setAgreementFrac ht f W X hW hX hXW := by
  rw [isGoodPair_iff, setAgreementFrac_eq]
  unfold goodYSets; rfl

theorem setAgreementFrac_nonneg {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) :
    0 ≤ setAgreementFrac ht f W X hW hX hXW := by
  rw [setAgreementFrac_eq]; positivity

theorem setAgreementFrac_le_one {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) :
    setAgreementFrac ht f W X hW hX hXW ≤ 1 := by
  rw [setAgreementFrac_eq]
  by_cases h0 : (Wᶜ.powersetCard (k - t)).card = 0
  · rw [h0, Nat.cast_zero, div_zero]; norm_num
  · rw [div_le_one (by positivity)]
    have hle : (goodYSets ht f W X hW hX hXW).card ≤ (Wᶜ.powersetCard (k - t)).attach.card := by
      unfold goodYSets; exact cfilter_card_le _ _
    rw [Finset.card_attach] at hle
    exact_mod_cast hle

theorem zSetPassGivenWX_le_setAgreementFrac {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) :
    zSetPassGivenWX ht f W X hW hX hXW ≤ setAgreementFrac ht f W X hW hX hXW := by
  classical
  rw [zSetPassGivenWX_eq, setAgreementFrac_eq]
  unfold goodYSets
  set ySets := Wᶜ.powersetCard (k - t)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  let P : {S // S ∈ ySets} → Prop := fun Y ↦
    let hYmem := Finset.mem_powersetCard.mp Y.2
    have hY : Y.1.card = k - t := hYmem.2
    have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦
      Finset.mem_compl.mp (hYmem.1 ha)
    setAgreeOnW ht f W X Y.1 hW hX hY hXW hYW
  calc _ ≤ ∑ Y ∈ ySets.attach, if P Y then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun Y _ ↦ ?_
        rw [cite_eq_ite]
        split_ifs
        · by_cases h0 : (Y.1ᶜ.powersetCard t).card = 0
          · dsimp only; rw [h0, Nat.cast_zero, div_zero]; norm_num
          · dsimp only; rw [div_le_one (by positivity)]
            exact_mod_cast (cfilter_card_le _ _).trans_eq (Finset.card_attach)
        · exact le_rfl
    _ = ((cfilter ySets.attach P).card : ℝ) := by rw [cfilter_eq_filter, Finset.sum_boole]

/-- Probability that `f` passes Item 3 of Test 4 (Definition 62). -/
def setTestItem3PassProb {N M k : ℕ} (t : ℕ) (ht : t ≤ k) (f : SetFun N M k) : ℝ :=
  let wSets := (Finset.univ : Finset (Fin N)).powersetCard t
  (∑ W ∈ wSets.attach,
    have hW : W.1.card = t := (Finset.mem_powersetCard.mp W.2).2
    let xSets := W.1ᶜ.powersetCard (k - t)
    (∑ X ∈ xSets.attach,
      let hXmem := Finset.mem_powersetCard.mp X.2
      have hX : X.1.card = k - t := hXmem.2
      have hXW : Disjoint X.1 W.1 := Finset.disjoint_left.mpr fun _ ha ↦
        Finset.mem_compl.mp (hXmem.1 ha)
      setAgreementFrac ht f W.1 X.1 hW hX hXW) / (xSets.card : ℝ)) / (wSets.card : ℝ)

theorem setTestItem3PassProb_eq {N M k : ℕ} (t : ℕ) (ht : t ≤ k) (f : SetFun N M k) :
    setTestItem3PassProb t ht f =
      let wSets := (Finset.univ : Finset (Fin N)).powersetCard t
      (∑ W ∈ wSets.attach,
        have hW : W.1.card = t := (Finset.mem_powersetCard.mp W.2).2
        let xSets := W.1ᶜ.powersetCard (k - t)
        (∑ X ∈ xSets.attach,
          let hXmem := Finset.mem_powersetCard.mp X.2
          have hX : X.1.card = k - t := hXmem.2
          have hXW : Disjoint X.1 W.1 := Finset.disjoint_left.mpr fun _ ha ↦
            Finset.mem_compl.mp (hXmem.1 ha)
          setAgreementFrac ht f W.1 X.1 hW hX hXW) / (xSets.card : ℝ)) / (wSets.card : ℝ) := by
  unfold setTestItem3PassProb; rfl

/-- Test 4 acceptance probability is at most Item 3 acceptance probability. -/
theorem alphaZSet_le_setTestItem3PassProb {N M k : ℕ} (t : ℕ) (ht : t ≤ k) (f : SetFun N M k) :
    alphaZSet t ht f ≤ setTestItem3PassProb t ht f := by
  rw [alphaZSet_eq, setTestItem3PassProb_eq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun W _ ↦
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun X _ ↦
      zSetPassGivenWX_le_setAgreementFrac ht f W.1 X.1 _ _ _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

/-- `⊥`-rejecting V-test acceptance probability on `fOpt : [N]^k → Option ([M]^k)`. -/
def alphaVOption {k N M : ℕ} (t : ℕ)
    (fOpt : (Fin k → Fin N) → Option (Fin k → Fin M)) : ℝ :=
  let sets := (Finset.univ : Finset (Fin k)).powersetCard t
  (∑ A ∈ sets,
    let passCount : ℕ :=
      ∑ r : A → Fin N,
        (cfilter (Finset.univ : Finset (((Aᶜ : Finset (Fin k)) → Fin N) ×
            ((Aᶜ : Finset (Fin k)) → Fin N)))
          (fun p ↦ ∃ fx fy : Fin k → Fin M,
            fOpt (glueTuple A r p.1) = some fx ∧
            fOpt (glueTuple A r p.2) = some fy ∧
            restrictTuple A fx = restrictTuple A fy)).card
    (passCount : ℝ) / ((N : ℝ) ^ t * (N : ℝ) ^ (k - t) * (N : ℝ) ^ (k - t))) /
    (sets.card : ℝ)

theorem alphaVOption_eq {k N M : ℕ} (t : ℕ)
    (fOpt : (Fin k → Fin N) → Option (Fin k → Fin M)) :
    alphaVOption t fOpt =
      let sets := (Finset.univ : Finset (Fin k)).powersetCard t
      (∑ A ∈ sets,
        ((∑ r : A → Fin N,
          (cfilter (Finset.univ : Finset (((Aᶜ : Finset (Fin k)) → Fin N) ×
              ((Aᶜ : Finset (Fin k)) → Fin N)))
            (fun p ↦ ∃ fx fy : Fin k → Fin M,
              fOpt (glueTuple A r p.1) = some fx ∧
              fOpt (glueTuple A r p.2) = some fy ∧
              restrictTuple A fx = restrictTuple A fy)).card : ℕ) : ℝ) /
          ((N : ℝ) ^ t * (N : ℝ) ^ (k - t) * (N : ℝ) ^ (k - t))) /
        (sets.card : ℝ) := by
  unfold alphaVOption; rfl

private lemma card_agree_w_given_r_w1 {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    {A : Finset (Fin k)} (hA : A.card = t)
    {r : A → Fin N} {w₁ : (Aᶜ : Finset (Fin k)) → Fin N}
    (h1 : Function.Injective (glueTuple A r w₁))
    {W X : Finset (Fin N)} (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W)
    (hW_eq : Finset.univ.image r = W) (hX_eq : Finset.univ.image w₁ = X) :
    (Finset.univ.filter fun w₂ : (Aᶜ : Finset (Fin k)) → Fin N ↦
        Function.Injective (glueTuple A r w₂) ∧
        (∃ fx fy : Fin k → Fin M,
          setFunLiftOption f (glueTuple A r w₁) = some fx ∧
          setFunLiftOption f (glueTuple A r w₂) = some fy ∧
          restrictTuple A fx = restrictTuple A fy)).card =
      (k - t).factorial * (goodYSets ht f W X hW hX hXW).card := by
  classical
  have hr : Function.Injective r := (inj_glueTuple_images hA h1).1
  let goodY := goodYSets ht f W X hW hX hXW
  let S_w := Finset.univ.filter fun w₂ : (Aᶜ : Finset (Fin k)) → Fin N ↦
    Function.Injective (glueTuple A r w₂) ∧
    (∃ fx fy : Fin k → Fin M,
      setFunLiftOption f (glueTuple A r w₁) = some fx ∧
      setFunLiftOption f (glueTuple A r w₂) = some fy ∧
      restrictTuple A fx = restrictTuple A fy)
  have hmaps : ∀ w₂ ∈ S_w, Finset.univ.image w₂ ∈ goodY.image Subtype.val := by
    intro w₂ hw₂
    obtain ⟨h2, hopt⟩ := (Finset.mem_filter.mp hw₂).2
    obtain ⟨_, _, _, hYcard, hYW⟩ := inj_glueTuple_images hA h2
    rw [hW_eq] at hYW
    have hYmem : Finset.univ.image w₂ ∈ Wᶜ.powersetCard (k - t) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_compl_iff_disjoint_right.mpr hYW, hYcard⟩
    have hag := (restrictTuple_setFunLiftOption_eq_iff ht f h1 h2 hW hX hYcard hXW hYW
      hW_eq hX_eq rfl).mp hopt
    exact Finset.mem_image.mpr ⟨⟨Finset.univ.image w₂, hYmem⟩,
      (mem_goodYSets ht f W X hW hX hXW _).mpr hag, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hAc_card : Fintype.card (Aᶜ : Finset (Fin k)) = k - t := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hA]
  have hfiber : ∀ Y ∈ goodY.image Subtype.val,
      (S_w.filter fun w₂ ↦ Finset.univ.image w₂ = Y).card = (k - t).factorial := by
    intro Y hYimg
    obtain ⟨⟨Y', hY'mem⟩, hY'good, rfl⟩ := Finset.mem_image.mp hYimg
    have hY'p := Finset.mem_powersetCard.mp hY'mem
    have hY'card : Y'.card = k - t := hY'p.2
    have hY'W : Disjoint Y' W := Finset.disjoint_left.mpr fun _ ha ↦ Finset.mem_compl.mp (hY'p.1 ha)
    have hY'ag := (mem_goodYSets ht f W X hW hX hXW ⟨Y', hY'mem⟩).mp hY'good
    have heq : (S_w.filter fun w₂ ↦ Finset.univ.image w₂ = Y') =
        Finset.univ.filter fun w₂ : (Aᶜ : Finset (Fin k)) → Fin N ↦
          Function.Injective w₂ ∧ Finset.univ.image w₂ = Y' := by
      ext w₂; simp only [S_w, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h2, _⟩, himg⟩; exact ⟨((glueTuple_inj_iff hr w₂).mp h2).1, himg⟩
      · rintro ⟨hw₂, himg⟩
        have h2 : Function.Injective (glueTuple A r w₂) :=
          (glueTuple_inj_iff hr w₂).mpr ⟨hw₂, fun i j heq ↦
            Finset.disjoint_left.mp hY'W (himg ▸ Finset.mem_image_of_mem w₂ (Finset.mem_univ i))
              (heq ▸ hW_eq ▸ Finset.mem_image_of_mem r (Finset.mem_univ j))⟩
        exact ⟨⟨h2, (restrictTuple_setFunLiftOption_eq_iff ht f h1 h2 hW hX hY'card hXW hY'W
          hW_eq hX_eq himg).mpr hY'ag⟩, himg⟩
    rw [heq, card_inj_with_image Y' (by rw [hY'card, hAc_card]), hAc_card]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
    Finset.card_image_of_injective _ Subtype.val_injective, mul_comm]

private lemma claim63_zero {M : ℕ} (f : SetFun 0 M 0) :
    alphaVOption 0 (setFunLiftOption f) =
      (1 - nonInjProb 0 0) * (1 - nonInjCondProbVal 0 0 0) * setTestItem3PassProb 0 le_rfl f := by
  classical
  have hni0 : nonInjProb 0 0 = 0 := by
    have h0 : (Finset.univ.filter fun x : Fin 0 → Fin 0 ↦ ¬ Function.Injective x) = ∅ := by
      ext x; simp [Function.Injective]
    rw [nonInjProb_eq, uniformProb_eq, h0, Finset.card_empty, Nat.cast_zero, zero_div]
  have hval0 : nonInjCondProbVal 0 0 0 = 0 := by unfold nonInjCondProbVal; norm_num
  have hpc0 : ((Finset.univ : Finset (Fin 0)).powersetCard 0) = {∅} := by decide
  have hpc0c : ((∅ : Finset (Fin 0))ᶜ.powersetCard 0) = {∅} := by decide
  have hlhs : alphaVOption 0 (setFunLiftOption f) = 1 := by
    rw [alphaVOption_eq]; dsimp only
    rw [hpc0, Finset.sum_singleton, Finset.card_singleton]
    let r0 : (∅ : Finset (Fin 0)) → Fin 0 := fun i ↦ False.elim (Finset.notMem_empty _ i.2)
    have hc : (∑ r : (∅ : Finset (Fin 0)) → Fin 0,
        (cfilter (Finset.univ : Finset (((∅ᶜ : Finset (Fin 0)) → Fin 0) ×
            ((∅ᶜ : Finset (Fin 0)) → Fin 0)))
          (fun p ↦ ∃ fx fy : Fin 0 → Fin M,
            setFunLiftOption f (glueTuple ∅ r p.1) = some fx ∧
            setFunLiftOption f (glueTuple ∅ r p.2) = some fy ∧
            restrictTuple ∅ fx = restrictTuple ∅ fy)).card) = 1 := by
      rw [Finset.sum_eq_single r0
        (fun _ _ hne ↦ absurd (funext fun i ↦ False.elim (Finset.notMem_empty _ i.2)) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h), cfilter_eq_filter]
      have hf : (Finset.univ.filter fun p : (((∅ᶜ : Finset (Fin 0)) → Fin 0) ×
            ((∅ᶜ : Finset (Fin 0)) → Fin 0)) ↦
          ∃ fx fy : Fin 0 → Fin M,
            setFunLiftOption f (glueTuple ∅ r0 p.1) = some fx ∧
            setFunLiftOption f (glueTuple ∅ r0 p.2) = some fy ∧
            restrictTuple ∅ fx = restrictTuple ∅ fy) = Finset.univ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨_, _,
          setFunLiftOption_of_inj f (fun i ↦ i.elim0) (S := ∅) (by ext a; exact a.elim0) rfl,
          setFunLiftOption_of_inj f (fun i ↦ i.elim0) (S := ∅) (by ext a; exact a.elim0) rfl,
          funext fun i ↦ False.elim (Finset.notMem_empty _ i.2)⟩
      rw [hf, Finset.card_univ]; simp
    rw [hc]; norm_num
  have hrhs : setTestItem3PassProb 0 le_rfl f = 1 := by
    rw [setTestItem3PassProb_eq]; dsimp only; simp only [Nat.sub_self]
    have hinner : ∀ W ∈ ((Finset.univ : Finset (Fin 0)).powersetCard 0).attach,
        (∑ X ∈ (W.1ᶜ.powersetCard 0).attach,
          setAgreementFrac le_rfl f W.1 X.1 (Finset.mem_powersetCard.mp W.2).2
            (Finset.mem_powersetCard.mp X.2).2
            (Finset.disjoint_left.mpr fun _ ha ↦
              Finset.mem_compl.mp ((Finset.mem_powersetCard.mp X.2).1 ha))) /
          ((W.1ᶜ.powersetCard 0).card : ℝ) = 1 := by
      intro W _
      have hW0 : W.1 = ∅ := Finset.mem_singleton.mp (hpc0 ▸ W.2)
      have h1 : ∀ X ∈ (W.1ᶜ.powersetCard 0).attach,
          setAgreementFrac le_rfl f W.1 X.1 (Finset.mem_powersetCard.mp W.2).2
            (Finset.mem_powersetCard.mp X.2).2
            (Finset.disjoint_left.mpr fun _ ha ↦
              Finset.mem_compl.mp ((Finset.mem_powersetCard.mp X.2).1 ha)) = 1 := by
        intro X _; rw [setAgreementFrac_eq]
        have hfilt : goodYSets le_rfl f W.1 X.1 (Finset.mem_powersetCard.mp W.2).2
            (Finset.mem_powersetCard.mp X.2).2
            (Finset.disjoint_left.mpr fun _ ha ↦
              Finset.mem_compl.mp ((Finset.mem_powersetCard.mp X.2).1 ha)) =
            (W.1ᶜ.powersetCard 0).attach := by
          ext Y; simp only [mem_goodYSets, Finset.mem_attach, iff_true, setAgreeOnW_iff]
          intro a ha; exact False.elim (Finset.notMem_empty a (hW0 ▸ ha))
        rw [hfilt, Finset.card_attach, hW0, hpc0c, Finset.card_singleton]; norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one,
        hW0, hpc0c, Finset.card_singleton]; norm_num
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one,
      hpc0, Finset.card_singleton]; norm_num
  rw [hni0, hval0, hlhs, hrhs]; norm_num

private lemma claim63_pass_count {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    {A : Finset (Fin k)} (hA : A.card = t) :
    (∑ r : A → Fin N,
      (cfilter (Finset.univ : Finset (((Aᶜ : Finset (Fin k)) → Fin N) ×
          ((Aᶜ : Finset (Fin k)) → Fin N)))
        (fun p ↦ ∃ fx fy : Fin k → Fin M,
          setFunLiftOption f (glueTuple A r p.1) = some fx ∧
          setFunLiftOption f (glueTuple A r p.2) = some fy ∧
          restrictTuple A fx = restrictTuple A fy)).card) =
      t.factorial * (k - t).factorial * (k - t).factorial *
        ∑ W ∈ ((Finset.univ : Finset (Fin N)).powersetCard t).attach,
          have hW : W.1.card = t := (Finset.mem_powersetCard.mp W.2).2
          ∑ X ∈ (W.1ᶜ.powersetCard (k - t)).attach,
            let hXmem := Finset.mem_powersetCard.mp X.2
            have hXW : Disjoint X.1 W.1 := Finset.disjoint_left.mpr fun _ ha ↦
              Finset.mem_compl.mp (hXmem.1 ha)
            (goodYSets ht f W.1 X.1 hW hXmem.2 hXW).card := by
  classical
  set wSets := (Finset.univ : Finset (Fin N)).powersetCard t
  have hA_fc : Fintype.card A = t := by rw [Fintype.card_coe, hA]
  have hAc_fc : Fintype.card (Aᶜ : Finset (Fin k)) = k - t := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hA]
  let inner : (A → Fin N) → ((Aᶜ : Finset (Fin k)) → Fin N) → ℕ := fun r w₁ ↦
    if Function.Injective (glueTuple A r w₁) then
      (Finset.univ.filter fun w₂ : (Aᶜ : Finset (Fin k)) → Fin N ↦
        Function.Injective (glueTuple A r w₂) ∧
        (∃ fx fy : Fin k → Fin M,
          setFunLiftOption f (glueTuple A r w₁) = some fx ∧
          setFunLiftOption f (glueTuple A r w₂) = some fy ∧
          restrictTuple A fx = restrictTuple A fy)).card
    else 0
  have hsplit_r : ∀ r : A → Fin N,
      (cfilter (Finset.univ : Finset (((Aᶜ : Finset (Fin k)) → Fin N) ×
          ((Aᶜ : Finset (Fin k)) → Fin N)))
        (fun p ↦ ∃ fx fy : Fin k → Fin M,
          setFunLiftOption f (glueTuple A r p.1) = some fx ∧
          setFunLiftOption f (glueTuple A r p.2) = some fy ∧
          restrictTuple A fx = restrictTuple A fy)).card =
      ∑ w₁ : (Aᶜ : Finset (Fin k)) → Fin N, inner r w₁ := by
    intro r
    rw [cfilter_eq_filter, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
    dsimp only [inner]
    by_cases h1 : Function.Injective (glueTuple A r w₁)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), Finset.card_filter]
      refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
      by_cases h2 : Function.Injective (glueTuple A r w₂)
      · simp [h2]
      · simp [h2, setFunLiftOption_of_not_inj f h2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      exact Finset.sum_eq_zero fun w₂ _ ↦ by simp [setFunLiftOption_of_not_inj f h1]
  simp_rw [hsplit_r]
  let injR := Finset.univ.filter fun r : A → Fin N ↦ Function.Injective r
  rw [← Finset.sum_subset (Finset.subset_univ injR) fun r _ hr ↦ by
    have hnr : ¬ Function.Injective r := fun h ↦
      hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact Finset.sum_eq_zero fun w₁ _ ↦ by
      have h1 : ¬ Function.Injective (glueTuple A r w₁) := fun h ↦
        hnr (inj_glueTuple_images hA h).1
      simp [inner, h1]]
  have hmaps_r : ∀ r ∈ injR, Finset.univ.image r ∈ wSets := fun r hr ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hr).2, Finset.card_univ, hA_fc]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_r, ← Finset.sum_attach wSets, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  have hW : W.1.card = t := (Finset.mem_powersetCard.mp W.2).2
  set xSets := W.1ᶜ.powersetCard (k - t)
  have hsum_r : ∀ r ∈ injR.filter (fun r ↦ Finset.univ.image r = W.1),
      (∑ w₁, inner r w₁) = (k - t).factorial * (k - t).factorial *
        ∑ X ∈ xSets.attach,
          let hXmem := Finset.mem_powersetCard.mp X.2
          have hXW : Disjoint X.1 W.1 := Finset.disjoint_left.mpr fun _ ha ↦
            Finset.mem_compl.mp (hXmem.1 ha)
          (goodYSets ht f W.1 X.1 hW hXmem.2 hXW).card := by
    intro r hr
    obtain ⟨hr_inj_mem, hW_eq⟩ := Finset.mem_filter.mp hr
    have hr_inj : Function.Injective r := (Finset.mem_filter.mp hr_inj_mem).2
    let injW := Finset.univ.filter fun w₁ : (Aᶜ : Finset (Fin k)) → Fin N ↦
      Function.Injective (glueTuple A r w₁)
    rw [← Finset.sum_subset (Finset.subset_univ injW) fun w₁ _ hw₁ ↦ by
      have hni : ¬ Function.Injective (glueTuple A r w₁) := fun h ↦
        hw₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [inner, hni]]
    have hmaps_w : ∀ w₁ ∈ injW, Finset.univ.image w₁ ∈ xSets := by
      intro w₁ hw₁
      obtain ⟨_, _, _, hXcard, hXW⟩ := inj_glueTuple_images hA (Finset.mem_filter.mp hw₁).2
      rw [hW_eq] at hXW
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_compl_iff_disjoint_right.mpr hXW, hXcard⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_w, ← Finset.sum_attach xSets, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    have hXmem := Finset.mem_powersetCard.mp X.2
    have hXW : Disjoint X.1 W.1 := Finset.disjoint_left.mpr fun _ ha ↦
      Finset.mem_compl.mp (hXmem.1 ha)
    have hconst : ∀ w₁ ∈ injW.filter (fun w₁ ↦ Finset.univ.image w₁ = X.1),
        inner r w₁ = (k - t).factorial * (goodYSets ht f W.1 X.1 hW hXmem.2 hXW).card := by
      intro w₁ hw₁
      obtain ⟨hw₁_inj, hX_eq⟩ := Finset.mem_filter.mp hw₁
      have h1 := (Finset.mem_filter.mp hw₁_inj).2
      dsimp only [inner]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      exact card_agree_w_given_r_w1 ht f hA h1 hW hXmem.2 hXW hW_eq hX_eq
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hfilt_w : injW.filter (fun w₁ ↦ Finset.univ.image w₁ = X.1) =
        Finset.univ.filter fun w₁ : (Aᶜ : Finset (Fin k)) → Fin N ↦
          Function.Injective w₁ ∧ Finset.univ.image w₁ = X.1 := by
      ext w₁; simp only [injW, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, himg⟩ ↦ ⟨((glueTuple_inj_iff hr_inj w₁).mp h1).1, himg⟩,
        fun ⟨hw₁, himg⟩ ↦ ⟨(glueTuple_inj_iff hr_inj w₁).mpr ⟨hw₁, fun i j heq ↦
          Finset.disjoint_left.mp hXW (himg ▸ Finset.mem_image_of_mem w₁ (Finset.mem_univ i))
            (heq ▸ hW_eq ▸ Finset.mem_image_of_mem r (Finset.mem_univ j))⟩, himg⟩⟩
    rw [hfilt_w, card_inj_with_image X.1 (by rw [hXmem.2, hAc_fc]), hAc_fc, mul_assoc]
  rw [Finset.sum_congr rfl hsum_r, Finset.sum_const, smul_eq_mul]
  have hfilt_r : injR.filter (fun r ↦ Finset.univ.image r = W.1) =
      Finset.univ.filter fun r : A → Fin N ↦
        Function.Injective r ∧ Finset.univ.image r = W.1 := by
    ext r; simp only [injR, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt_r, card_inj_with_image W.1 (by rw [hW, hA_fc]), hA_fc]; ring

/-- Claim 63 (`paper.md` line 2109): the `⊥`-rejecting V-test acceptance probability of
`setFunLiftOption f` equals `(1 - p₁) * (1 - p₂) * Pr[f passes Item 3 of Test 4]`. -/
theorem claim63 {N M k t : ℕ} (ht : t ≤ k) (hkN : k ≤ N) (f : SetFun N M k) :
    alphaVOption t (setFunLiftOption f) =
      (1 - nonInjProb k N) * (1 - nonInjCondProbVal k N t) * setTestItem3PassProb t ht f := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hk0 : k = 0 := by omega
    have ht0 : t = 0 := by omega
    subst hk0 ht0; exact claim63_zero f
  · set wSets := (Finset.univ : Finset (Fin N)).powersetCard t
    let totalTriples : ℕ :=
      ∑ W ∈ wSets.attach,
        have hW : W.1.card = t := (Finset.mem_powersetCard.mp W.2).2
        ∑ X ∈ (W.1ᶜ.powersetCard (k - t)).attach,
          let hXmem := Finset.mem_powersetCard.mp X.2
          have hXW : Disjoint X.1 W.1 := Finset.disjoint_left.mpr fun _ ha ↦
            Finset.mem_compl.mp (hXmem.1 ha)
          (goodYSets ht f W.1 X.1 hW hXmem.2 hXW).card
    have hrhs_eq :
        setTestItem3PassProb t ht f =
          (totalTriples : ℝ) /
            ((N.choose t : ℝ) * ((N - t).choose (k - t) : ℝ) * ((N - t).choose (k - t) : ℝ)) := by
      rw [setTestItem3PassProb_eq]; dsimp only
      have hw_card : wSets.card = N.choose t := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hx_card : ∀ W ∈ wSets.attach,
          (W.1ᶜ.powersetCard (k - t)).card = (N - t).choose (k - t) := by
        intro W _; rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
          (Finset.mem_powersetCard.mp W.2).2]
      have hinner : ∀ W ∈ wSets.attach,
          (∑ X ∈ (W.1ᶜ.powersetCard (k - t)).attach,
            setAgreementFrac ht f W.1 X.1 (Finset.mem_powersetCard.mp W.2).2
              (Finset.mem_powersetCard.mp X.2).2
              (Finset.disjoint_left.mpr fun _ ha ↦
                Finset.mem_compl.mp ((Finset.mem_powersetCard.mp X.2).1 ha))) /
            ((W.1ᶜ.powersetCard (k - t)).card : ℝ) =
          ((∑ X ∈ (W.1ᶜ.powersetCard (k - t)).attach,
            (goodYSets ht f W.1 X.1 (Finset.mem_powersetCard.mp W.2).2
              (Finset.mem_powersetCard.mp X.2).2
              (Finset.disjoint_left.mpr fun _ ha ↦
                Finset.mem_compl.mp ((Finset.mem_powersetCard.mp X.2).1 ha))).card : ℕ) : ℝ) /
            (((N - t).choose (k - t) : ℝ) * ((N - t).choose (k - t) : ℝ)) := by
        intro W hWm
        simp_rw [setAgreementFrac_eq, hx_card W hWm, ← Finset.sum_div, div_div, Nat.cast_sum]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, div_div, hw_card]
      have hcast : ((totalTriples : ℕ) : ℝ) =
          ∑ W ∈ wSets.attach,
            ((∑ X ∈ (W.1ᶜ.powersetCard (k - t)).attach,
              (goodYSets ht f W.1 X.1 (Finset.mem_powersetCard.mp W.2).2
                (Finset.mem_powersetCard.mp X.2).2
                (Finset.disjoint_left.mpr fun _ ha ↦
                  Finset.mem_compl.mp ((Finset.mem_powersetCard.mp X.2).1 ha))).card : ℕ) : ℝ) := by
        simp [totalTriples]
      rw [← hcast]; ring
    rw [alphaVOption_eq, hrhs_eq, one_sub_nonInjProb_eq k N hN, one_sub_nonInjCondProbVal_eq]
    dsimp only
    have hsets_pos : (0 : ℝ) < (((Finset.univ : Finset (Fin k)).powersetCard t).card : ℝ) := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.choose_pos ht
    rw [Finset.sum_congr rfl fun A hA ↦ by
        rw [claim63_pass_count ht f (Finset.mem_powersetCard.mp hA).2],
      Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hsets_pos.ne']
    have hch1 : (0 : ℝ) < (N.choose t : ℝ) := by exact_mod_cast Nat.choose_pos (ht.trans hkN)
    have hch2 : (0 : ℝ) < ((N - t).choose (k - t) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hkN t)
    have hNpow1 : (N : ℝ) ^ k ≠ 0 := by positivity
    have hNpow2 : (N : ℝ) ^ (k - t) ≠ 0 := by positivity
    have hpow_eq : (N : ℝ) ^ t * (N : ℝ) ^ (k - t) = (N : ℝ) ^ k := by
      rw [← pow_add, Nat.add_sub_of_le ht]
    rw [hpow_eq]
    have hdesc_id : (N.choose t : ℝ) * (t.factorial : ℝ) *
        (((N - t).choose (k - t) : ℝ) * ((k - t).factorial : ℝ)) = (N.descFactorial k : ℝ) := by
      exact_mod_cast (by rw [choose_mul_factorial_eq_descFactorial,
        choose_mul_factorial_eq_descFactorial, descFactorial_split ht])
    have hdesc_id2 : ((N - t).choose (k - t) : ℝ) * ((k - t).factorial : ℝ) =
        ((N - t).descFactorial (k - t) : ℝ) := by
      exact_mod_cast choose_mul_factorial_eq_descFactorial (N - t) (k - t)
    change ((t.factorial * (k - t).factorial * (k - t).factorial * totalTriples : ℕ) : ℝ) / _ = _
    simp only [Nat.cast_mul]
    field_simp [hNpow1, hNpow2, hch1.ne', hch2.ne']
    rw [← hdesc_id, ← hdesc_id2]; ring

/-- The `⊥`-rejecting V-test acceptance probability of `setFunLiftOption f` is at most the
standard V-test acceptance probability of `setFunLift f`. -/
theorem alphaV_setFunLift_ge {N M k t : ℕ} (f : SetFun N M k) :
    alphaVOption t (setFunLiftOption f) ≤ alphaV t (setFunLift f) := by
  classical
  rw [alphaVOption_eq, alphaV_eq]; dsimp only
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun A _ ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.sum_le_sum fun r _ ↦ ?_))
      (by positivity)) (Nat.cast_nonneg _)
  rw [cfilter_eq_filter]
  refine Finset.card_le_card fun p hp ↦ ?_
  obtain ⟨fx, fy, hfx, hfy, hreq⟩ := (Finset.mem_filter.mp hp).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have h1 : Function.Injective (glueTuple A r p.1) := by
    by_contra h; rw [setFunLiftOption_of_not_inj f h] at hfx; cases hfx
  have h2 : Function.Injective (glueTuple A r p.2) := by
    by_contra h; rw [setFunLiftOption_of_not_inj f h] at hfy; cases hfy
  have hc1 : (Finset.univ.image (glueTuple A r p.1)).card = k := by
    rw [Finset.card_image_of_injective _ h1, Finset.card_univ, Fintype.card_fin]
  have hc2 : (Finset.univ.image (glueTuple A r p.2)).card = k := by
    rw [Finset.card_image_of_injective _ h2, Finset.card_univ, Fintype.card_fin]
  rw [setFunLiftOption_of_inj f h1 rfl hc1] at hfx
  rw [setFunLiftOption_of_inj f h2 rfl hc2] at hfy
  have hfx' := Option.some.inj hfx
  have hfy' := Option.some.inj hfy
  funext j; rw [restrictTuple_apply', restrictTuple_apply']
  rw [setFunLift_of_inj f h1 rfl hc1, setFunLift_of_inj f h2 rfl hc2]
  have hv := congrFun hreq j
  rw [restrictTuple_apply', restrictTuple_apply'] at hv
  rw [← hfx', ← hfy'] at hv
  exact congrArg (Fin.castAdd 1) hv

/-! ### 4. Claim 64 and Lifting Bijections for Section 4 -/

/-- For `0 < t`, membership in `consistentStrings (setFunLift f) τ` (for an injective lift `x`)
automatically forces `glueTuple A (restrictTuple A x) w` to be injective and to satisfy
`setAgreeOnW`. -/
theorem mem_consistentStrings_setFunLift_iff {N M k t : ℕ} (ht : t ≤ k) (ht_pos : 0 < t)
    (f : SetFun N M k) {A : Finset (Fin k)} (hA : A.card = t)
    {x : Fin k → Fin N} (hx : Function.Injective x)
    {W X : Finset (Fin N)} (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W)
    (hW_eq : Finset.univ.image (restrictTuple A x) = W)
    (hX_eq : Finset.univ.image (restrictTuple Aᶜ x) = X)
    (w : (Aᶜ : Finset (Fin k)) → Fin N) :
    w ∈ consistentStrings (setFunLift f) (mkRestriction (setFunLift f) A hA x) ↔
      ∃ h2 : Function.Injective (glueTuple A (restrictTuple A x) w),
        have himg := inj_glueTuple_images hA h2
        setAgreeOnW ht f W X (Finset.univ.image w) hW hX himg.2.2.2.1 hXW
          (hW_eq ▸ himg.2.2.2.2) := by
  have hmem_cs :
      w ∈ consistentStrings (setFunLift f) (mkRestriction (setFunLift f) A hA x) ↔
        restrictTuple A (setFunLift f (glueTuple A (restrictTuple A x) w)) =
          restrictTuple A (setFunLift f x) :=
    mem_consistentStrings (setFunLift f) (mkRestriction (setFunLift f) A hA x) w
  rw [hmem_cs]
  have hx_eq : glueTuple A (restrictTuple A x) (restrictTuple Aᶜ x) = x :=
    glueTuple_restrictTuple A x
  have h1 : Function.Injective (glueTuple A (restrictTuple A x) (restrictTuple Aᶜ x)) :=
    hx_eq.symm ▸ hx
  constructor
  · intro heq
    have h2 : Function.Injective (glueTuple A (restrictTuple A x) w) := by
      by_contra hni
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (hA.symm ▸ ht_pos)
      have hval := congrFun heq ⟨i₀, hi₀⟩
      rw [restrictTuple_apply', restrictTuple_apply'] at hval
      rw [setFunLift_of_not_inj f hni] at hval
      have hcardx : (Finset.univ.image x).card = k := by
        rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
      rw [setFunLift_of_inj f hx rfl hcardx] at hval
      have hlt : ((setFunAt f hcardx
          (Finset.mem_image_of_mem x (Finset.mem_univ i₀))).castAdd 1).1 < M :=
        (setFunAt f hcardx _).2
      have hval' : M = ((setFunAt f hcardx _).castAdd 1).1 := congrArg Fin.val hval
      omega
    refine ⟨h2, ?_⟩
    have himg := inj_glueTuple_images hA h2
    refine (restrictTuple_setFunLiftOption_eq_iff ht f h1 h2 hW hX himg.2.2.2.1 hXW
      (hW_eq ▸ himg.2.2.2.2) hW_eq hX_eq rfl).mp ?_
    have hc1 : (Finset.univ.image
        (glueTuple A (restrictTuple A x) (restrictTuple Aᶜ x))).card = k := by
      rw [Finset.card_image_of_injective _ h1, Finset.card_univ, Fintype.card_fin]
    have hc2 : (Finset.univ.image (glueTuple A (restrictTuple A x) w)).card = k := by
      rw [Finset.card_image_of_injective _ h2, Finset.card_univ, Fintype.card_fin]
    refine ⟨_, _, setFunLiftOption_of_inj f h1 rfl hc1, setFunLiftOption_of_inj f h2 rfl hc2,
      funext fun j ↦ ?_⟩
    have hv := congrFun heq j
    rw [restrictTuple_apply', restrictTuple_apply'] at hv ⊢
    have hlhs := setFunLift_of_inj f h2 rfl hc2 j.1
    have hrhs : setFunLift f x j.1 =
        (setFunAt f hc1 (Finset.mem_image_of_mem _ (Finset.mem_univ j.1))).castAdd 1 :=
      (congrArg (fun y ↦ setFunLift f y j.1) hx_eq).symm.trans (setFunLift_of_inj f h1 rfl hc1 j.1)
    rw [hlhs, hrhs] at hv
    exact Fin.castAdd_injective M 1 hv.symm
  · rintro ⟨h2, hagree⟩
    have himg := inj_glueTuple_images hA h2
    obtain ⟨fx, fy, hfx, hfy, hreq⟩ :=
      (restrictTuple_setFunLiftOption_eq_iff ht f h1 h2 hW hX himg.2.2.2.1 hXW
        (hW_eq ▸ himg.2.2.2.2) hW_eq hX_eq rfl).mpr hagree
    have hc1 : (Finset.univ.image
        (glueTuple A (restrictTuple A x) (restrictTuple Aᶜ x))).card = k := by
      rw [Finset.card_image_of_injective _ h1, Finset.card_univ, Fintype.card_fin]
    have hc2 : (Finset.univ.image (glueTuple A (restrictTuple A x) w)).card = k := by
      rw [Finset.card_image_of_injective _ h2, Finset.card_univ, Fintype.card_fin]
    rw [setFunLiftOption_of_inj f h1 rfl hc1] at hfx
    rw [setFunLiftOption_of_inj f h2 rfl hc2] at hfy
    have hfx' := Option.some.inj hfx
    have hfy' := Option.some.inj hfy
    funext j; rw [restrictTuple_apply', restrictTuple_apply']
    have hlhs := setFunLift_of_inj f h2 rfl hc2 j.1
    have hrhs : setFunLift f x j.1 =
        (setFunAt f hc1 (Finset.mem_image_of_mem _ (Finset.mem_univ j.1))).castAdd 1 :=
      (congrArg (fun y ↦ setFunLift f y j.1) hx_eq).symm.trans (setFunLift_of_inj f h1 rfl hc1 j.1)
    rw [hlhs, hrhs]
    have hv := congrFun hreq j
    rw [restrictTuple_apply', restrictTuple_apply'] at hv
    rw [← hfx', ← hfy'] at hv
    exact congrArg (Fin.castAdd 1) hv.symm

/-- Exact cardinality of `consistentStrings (setFunLift f) τ` for an injective lift `x` of
`(W, X)` when `0 < t`. -/
theorem card_consistentStrings_setFunLift {N M k t : ℕ} (ht : t ≤ k) (ht_pos : 0 < t)
    (f : SetFun N M k) {A : Finset (Fin k)} (hA : A.card = t)
    {x : Fin k → Fin N} (hx : Function.Injective x)
    {W X : Finset (Fin N)} (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W)
    (hW_eq : Finset.univ.image (restrictTuple A x) = W)
    (hX_eq : Finset.univ.image (restrictTuple Aᶜ x) = X) :
    (consistentStrings (setFunLift f) (mkRestriction (setFunLift f) A hA x)).card =
      (k - t).factorial * (goodYSets ht f W X hW hX hXW).card := by
  classical
  have hx_eq : glueTuple A (restrictTuple A x) (restrictTuple Aᶜ x) = x :=
    glueTuple_restrictTuple A x
  have h1 : Function.Injective (glueTuple A (restrictTuple A x) (restrictTuple Aᶜ x)) :=
    hx_eq.symm ▸ hx
  have hbij : (consistentStrings (setFunLift f) (mkRestriction (setFunLift f) A hA x)).card =
      (Finset.univ.filter fun w : (Aᶜ : Finset (Fin k)) → Fin N ↦
        Function.Injective (glueTuple A (restrictTuple A x) w) ∧
        (∃ fx fy : Fin k → Fin M,
          setFunLiftOption f (glueTuple A (restrictTuple A x) (restrictTuple Aᶜ x)) = some fx ∧
          setFunLiftOption f (glueTuple A (restrictTuple A x) w) = some fy ∧
          restrictTuple A fx = restrictTuple A fy)).card := by
    refine Finset.card_bij (fun w _ ↦ w) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro w hw
      obtain ⟨h2, hag⟩ :=
        (mem_consistentStrings_setFunLift_iff ht ht_pos f hA hx hW hX hXW hW_eq hX_eq w).mp hw
      have himg := inj_glueTuple_images hA h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2,
        (restrictTuple_setFunLiftOption_eq_iff ht f h1 h2 hW hX himg.2.2.2.1 hXW
          (hW_eq ▸ himg.2.2.2.2) hW_eq hX_eq rfl).mpr hag⟩
    · intro w hw
      obtain ⟨h2, hopt⟩ := (Finset.mem_filter.mp hw).2
      have himg := inj_glueTuple_images hA h2
      refine ⟨w, (mem_consistentStrings_setFunLift_iff ht ht_pos f hA hx hW hX hXW
        hW_eq hX_eq w).mpr ⟨h2, (restrictTuple_setFunLiftOption_eq_iff ht f h1 h2 hW hX
          himg.2.2.2.1 hXW (hW_eq ▸ himg.2.2.2.2) hW_eq hX_eq rfl).mp hopt⟩, rfl⟩
  rw [hbij]
  exact card_agree_w_given_r_w1 ht f hA h1 hW hX hXW hW_eq hX_eq

/-- Claim 64 (`paper.md` line 2134): for `0 < t ≤ k ≤ N` and any injective tuple `x` lifting
disjoint `(W, X)` on `(A, Aᶜ)`, the consistency density of `mkRestriction (setFunLift f) A hA x`
equals `(1 - p₂) * Pr_{Y ∩ W = ∅}[f(X ∪ W)_W = f(Y ∪ W)_W]`. -/
theorem claim64 {N M k t : ℕ} (ht : t ≤ k) (ht_pos : 0 < t) (hkN : k ≤ N)
    (f : SetFun N M k) {A : Finset (Fin k)} (hA : A.card = t)
    {x : Fin k → Fin N} (hx : Function.Injective x)
    {W X : Finset (Fin N)} (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W)
    (hW_eq : Finset.univ.image (restrictTuple A x) = W)
    (hX_eq : Finset.univ.image (restrictTuple Aᶜ x) = X) :
    consistentDensity (setFunLift f) (mkRestriction (setFunLift f) A hA x) =
      (1 - nonInjCondProbVal k N t) * setAgreementFrac ht f W X hW hX hXW := by
  rw [consistentDensity_eq, card_consistentStrings_setFunLift ht ht_pos f hA hx hW hX hXW
      hW_eq hX_eq, one_sub_nonInjCondProbVal_eq, setAgreementFrac_eq]
  have hy_card : (Wᶜ.powersetCard (k - t)).card = (N - t).choose (k - t) := by
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hW]
  have hch_pos : (0 : ℝ) < ((N - t).choose (k - t) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hkN t)
  have hN_pos : 0 < N := by omega
  have hNpow : (N : ℝ) ^ (k - t) ≠ 0 := by positivity
  have hdesc_id : ((N - t).choose (k - t) : ℝ) * ((k - t).factorial : ℝ) =
      ((N - t).descFactorial (k - t) : ℝ) := by
    exact_mod_cast choose_mul_factorial_eq_descFactorial (N - t) (k - t)
  rw [hy_card]; push_cast
  field_simp [hNpow, hch_pos.ne']
  rw [← hdesc_id]; ring

/-- Set of injective tuples `x : Fin k → Fin N` lifting `(W, X)` on `(A, Aᶜ)`. -/
def liftTuples {k N : ℕ} (A : Finset (Fin k)) (W X : Finset (Fin N)) : Finset (Fin k → Fin N) :=
  cfilter Finset.univ fun x ↦
    Function.Injective x ∧
      Finset.univ.image (restrictTuple A x) = W ∧
      Finset.univ.image (restrictTuple Aᶜ x) = X

theorem mem_liftTuples {k N : ℕ} {A : Finset (Fin k)} {W X : Finset (Fin N)}
    {x : Fin k → Fin N} :
    x ∈ liftTuples A W X ↔
      Function.Injective x ∧
        Finset.univ.image (restrictTuple A x) = W ∧
        Finset.univ.image (restrictTuple Aᶜ x) = X := by
  simp [liftTuples]

/-- Exact fiber size of `liftTuples A W X`: `t! * (k - t)!`. -/
theorem card_liftTuples {k N t : ℕ} {A : Finset (Fin k)} (hA : A.card = t)
    {W X : Finset (Fin N)} (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) :
    (liftTuples A W X).card = t.factorial * (k - t).factorial := by
  classical
  have hA_fc : Fintype.card A = t := by rw [Fintype.card_coe, hA]
  have hAc_fc : Fintype.card (Aᶜ : Finset (Fin k)) = k - t := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hA]
  let S₁ := Finset.univ.filter fun r : A → Fin N ↦ Function.Injective r ∧ Finset.univ.image r = W
  let S₂ := Finset.univ.filter fun w : (Aᶜ : Finset (Fin k)) → Fin N ↦
    Function.Injective w ∧ Finset.univ.image w = X
  have hbij : (liftTuples A W X).card = (S₁ ×ˢ S₂).card := by
    refine Finset.card_bij (fun x _ ↦ (restrictTuple A x, restrictTuple Aᶜ x)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hinj, hWeq, hXeq⟩ := mem_liftTuples.mp hx
      have h1 : Function.Injective (glueTuple A (restrictTuple A x) (restrictTuple Aᶜ x)) := by
        rwa [glueTuple_restrictTuple]
      obtain ⟨hr, hw, _, _, _⟩ := inj_glueTuple_images hA h1
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hWeq⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hXeq⟩⟩
    · intro x₁ _ x₂ _ heq
      have h1 : restrictTuple A x₁ = restrictTuple A x₂ := congrArg Prod.fst heq
      have h2 : restrictTuple Aᶜ x₁ = restrictTuple Aᶜ x₂ := congrArg Prod.snd heq
      rw [← glueTuple_restrictTuple A x₁, ← glueTuple_restrictTuple A x₂, h1, h2]
    · rintro ⟨r, w⟩ hmem
      obtain ⟨hr_mem, hw_mem⟩ := Finset.mem_product.mp hmem
      obtain ⟨hr, hWeq⟩ := (Finset.mem_filter.mp hr_mem).2
      obtain ⟨hw, hXeq⟩ := (Finset.mem_filter.mp hw_mem).2
      refine ⟨glueTuple A r w, mem_liftTuples.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · refine (glueTuple_inj_iff hr w).mpr ⟨hw, fun i j heq ↦
          Finset.disjoint_left.mp hXW (hXeq ▸ Finset.mem_image_of_mem w (Finset.mem_univ i))
            (heq ▸ hWeq ▸ Finset.mem_image_of_mem r (Finset.mem_univ j))⟩
      · rwa [restrictTuple_glueTuple_left]
      · rwa [restrictTuple_glueTuple_right]
      · simp
  rw [hbij, Finset.card_product,
    card_inj_with_image W (by rw [hW, hA_fc]),
    card_inj_with_image X (by rw [hX, hAc_fc]), hA_fc, hAc_fc]

end Papers.lipics_ccc_2017_29

end
