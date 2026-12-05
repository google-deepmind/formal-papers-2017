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
public import PaperLib.Analysis.BooleanFunction.ProductMarkov
public import Papers.lipics_ccc_2017_29.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Analysis.BooleanFunction.ReverseHypercontractivity

/-!
# Reverse Hypercontractivity for Direct Product Testing (`lipics-ccc-2017-29`)

Bridges the paper's `ρ`-correlated distribution `rhoCorrWeight` (Definition 13) to the finite
product Markov semigroup in `PaperLib.Analysis.BooleanFunction.ProductMarkov`, and derives
two-set reverse hypercontractivity and lonely-set bounds under standard Lean axioms from
`BooleanFunction.mos_reverse_hypercontractivity`. The two-exponent Claim 14, Corollary 15,
and Claim 16 theorems are proved unconditionally in `Claim14RHC.lean`.

## Main results

- `sum_rhoCorrWeight_J_eq_prodMarkovKernel`, `uniformAvg_rhoCorrProb_eq_prodMarkovExpect`,
  `uniformAvg_rhoCorrProb_symm`: exact identification of the `ρ`-correlated noise distribution
  with the uniform product Markov kernel at time `t = log (1 / ρ)`.
- `reverse_holder_prodMarkovExpect`: reverse Hölder inequality for `prodMarkovPowerNorm` with
  exponents `r ∈ (0, 1)` and `r' = r / (r - 1) < 0`.
- `two_set_reverse_hypercontractivity`, `two_set_rhc_three_fourths`, `two_set_rhc_half`,
  `lonely_set_measure_le`: two-set reverse hypercontractivity and lonely-set measure bounds
  on `[N]^k` under standard Lean axioms (zero megatheorems).
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

/-! ### Bridge Between `rhoCorrWeight` and `BooleanFunction.prodMarkovKernel` -/

lemma uniformAvg_eq_div_univ {Ω : Type*} [Fintype Ω] (φ : Ω → ℝ) :
    uniformAvg φ = (∑ x : Ω, φ x) / (Fintype.card Ω : ℝ) := rfl

private lemma uniform_prod_eq_inv_card {ι : Type*} [Fintype ι] {N : ℕ} :
    (∏ _i : ι, ((1 : ℝ) / (N : ℝ))) = 1 / (N : ℝ) ^ Fintype.card ι := by
  rw [Finset.prod_const, Finset.card_univ, div_pow, one_pow]

/-- Summing `rhoCorrWeight ρ y x J` over all coordinate subsets `J` recovers the product Markov
transition kernel `BooleanFunction.prodMarkovKernel` for the uniform measure on `Fin N` at time
`t = log (1 / ρ)`. -/
theorem sum_rhoCorrWeight_J_eq_prodMarkovKernel {ι : Type*} [Fintype ι] {N : ℕ}
    {ρ : ℝ} (hρ0 : 0 < ρ) (y x : ι → Fin N) :
    ∑ J : Finset ι, rhoCorrWeight ρ y x J =
      BooleanFunction.prodMarkovKernel (fun _ (_ : Fin N) ↦ (1 : ℝ) / (N : ℝ))
        (Real.log (1 / ρ)) y x := by
  classical
  rw [BooleanFunction.prodMarkovKernel_def]
  have hexp : Real.exp (-Real.log (1 / ρ)) = ρ := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hρ0]
  simp_rw [hexp, mul_one_div]
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hright :
      ∏ _i ∈ Jᶜ, (1 - ρ) / (N : ℝ) =
        (1 - ρ) ^ (Fintype.card ι - J.card) / (N : ℝ) ^ (Fintype.card ι - J.card) := by
    rw [Finset.prod_const, Finset.card_compl, div_pow]
  have hleft :
      ∏ i ∈ J, ρ * (if x i = y i then (1 : ℝ) else 0) =
        if ∀ i ∈ J, x i = y i then ρ ^ J.card else 0 := by
    by_cases h : ∀ i ∈ J, x i = y i
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]
      calc ∏ i ∈ J, ρ * (if x i = y i then (1 : ℝ) else 0)
          = ∏ _i ∈ J, ρ := Finset.prod_congr rfl fun i hi ↦ by
            rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (h i hi)), mul_one]
        _ = ρ ^ J.card := Finset.prod_const ρ
    · rw [ite_eq_right_iff.mpr fun hy ↦ False.elim (h hy)]
      push Not at h
      obtain ⟨i₀, hi₀, hne⟩ := h
      exact Finset.prod_eq_zero hi₀ (by rw [ite_eq_right_iff.mpr fun hy ↦ False.elim (hne hy),
        mul_zero])
  rw [hleft, hright, rhoCorrWeight_eq]
  split_ifs <;> simp [mul_div_assoc]

/-- The uniform average of `1_A(x) * Pr_{(y, J) ~ N_ρ(x)}[y ∈ B]` equals the product Markov
inner product `E_μ[1_A * T_{log(1/ρ)} 1_B]`. -/
theorem uniformAvg_rhoCorrProb_eq_prodMarkovExpect {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {ρ : ℝ} (hρ0 : 0 < ρ) (A B : Finset (ι → Fin N)) :
    uniformAvg (fun x ↦ if x ∈ A then rhoCorrProb ρ x (fun y _ ↦ y ∈ B) else 0) =
      BooleanFunction.prodMarkovExpect (fun _ (_ : Fin N) ↦ (1 : ℝ) / (N : ℝ))
        (fun x ↦ (if x ∈ A then (1 : ℝ) else 0) *
          BooleanFunction.prodMarkovOp (fun _ (_ : Fin N) ↦ (1 : ℝ) / (N : ℝ))
            (Real.log (1 / ρ)) (fun y ↦ if y ∈ B then (1 : ℝ) else 0) x) := by
  let μ : ι → Fin N → ℝ := fun _ _ ↦ (1 : ℝ) / (N : ℝ)
  have hprob : ∀ x : ι → Fin N,
      rhoCorrProb ρ x (fun y _ ↦ y ∈ B) =
        BooleanFunction.prodMarkovOp μ (Real.log (1 / ρ))
          (fun y ↦ if y ∈ B then (1 : ℝ) else 0) x := fun x ↦ by
    rw [rhoCorrProb_eq, Finset.sum_comm, BooleanFunction.prodMarkovOp_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ B
    · simp only [hy, reduceIte, mul_one]
      exact sum_rhoCorrWeight_J_eq_prodMarkovKernel hρ0 x y
    · simp only [hy, reduceIte, mul_zero, Finset.sum_const_zero]
  rw [BooleanFunction.prodMarkovExpect_def, uniformAvg_eq_div_univ]
  have hcard : (Fintype.card (ι → Fin N) : ℝ) = (N : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    rfl
  rw [hcard, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [uniform_prod_eq_inv_card, one_div, mul_comm]
  congr 1
  by_cases hx : x ∈ A
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hx),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hx), one_mul, hprob x]
  · rw [ite_eq_right_iff.mpr fun hy ↦ False.elim (hx hy),
      ite_eq_right_iff.mpr fun hy ↦ False.elim (hx hy), zero_mul]

/-- Symmetry of the `ρ`-correlated two-set probability `Pr[x ∈ A, y ∈ B] = Pr[x ∈ B, y ∈ A]`. -/
theorem uniformAvg_rhoCorrProb_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {ρ : ℝ} (hρ0 : 0 < ρ) (A B : Finset (ι → Fin N)) :
    uniformAvg (fun x ↦ if x ∈ A then rhoCorrProb ρ x (fun y _ ↦ y ∈ B) else 0) =
      uniformAvg (fun x ↦ if x ∈ B then rhoCorrProb ρ x (fun y _ ↦ y ∈ A) else 0) := by
  let μ : ι → Fin N → ℝ := fun _ _ ↦ (1 : ℝ) / (N : ℝ)
  rw [uniformAvg_rhoCorrProb_eq_prodMarkovExpect hρ0 A B,
    uniformAvg_rhoCorrProb_eq_prodMarkovExpect hρ0 B A]
  simp only [BooleanFunction.prodMarkovExpect_def, BooleanFunction.prodMarkovOp_def,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hker :
      BooleanFunction.prodMarkovKernel μ (Real.log (1 / ρ)) y x =
        BooleanFunction.prodMarkovKernel μ (Real.log (1 / ρ)) x y := by
    simp only [BooleanFunction.prodMarkovKernel_def, μ]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases h : x i = y i
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h),
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h.symm)]
    · rw [ite_eq_right_iff.mpr fun hy ↦ False.elim (h hy),
        ite_eq_right_iff.mpr fun hy ↦ False.elim (h hy.symm)]
  rw [hker]
  ring

private lemma prodMarkovExpect_indicator_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (A : Finset (ι → Fin N)) :
    BooleanFunction.prodMarkovExpect (fun _ (_ : Fin N) ↦ (1 : ℝ) / (N : ℝ))
      (fun x ↦ if x ∈ A then (1 : ℝ) else 0) =
      (A.card : ℝ) / (N : ℝ) ^ Fintype.card ι := by
  rw [BooleanFunction.prodMarkovExpect_def]
  simp_rw [uniform_prod_eq_inv_card]
  rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    one_div, inv_mul_eq_div]

lemma uniformAvg_rhoCorrProb_univ_right {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) (ρ : ℝ) (A : Finset (ι → Fin N)) :
    uniformAvg (fun x ↦ if x ∈ A then rhoCorrProb ρ x (fun y _ ↦ y ∈ Finset.univ) else 0) =
      (A.card : ℝ) / (N : ℝ) ^ Fintype.card ι := by
  have h1 : ∀ x : ι → Fin N, rhoCorrProb ρ x (fun y _ ↦ y ∈ Finset.univ) = 1 := fun x ↦ by
    rw [rhoCorrProb_eq]
    simp_rw [Finset.mem_univ, reduceIte]
    exact sum_rhoCorrWeight hN ρ x
  rw [uniformAvg_eq_div_univ]
  simp_rw [h1]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Fintype.card_fun, Fintype.card_fin]
  push_cast
  rfl

/-! ### Reverse Hölder Inequality and Two-Set Reverse Hypercontractivity -/

/-- Reverse Hölder inequality for `prodMarkovPowerNorm` on a finite product probability space:
for strictly positive `f, g` and `r ∈ (0, 1)` with conjugate negative exponent `r' = r / (r - 1)`,
`‖f‖_r * ‖g‖_{r'} ≤ E_μ[f * g]`. -/
theorem reverse_holder_prodMarkovExpect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (hμ : ∀ i y, 0 ≤ μ i y) (hμ_sum : ∀ i, ∑ y, μ i y = 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f g : ((i : ι) → Ω i) → ℝ} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    BooleanFunction.prodMarkovPowerNorm μ r f *
      BooleanFunction.prodMarkovPowerNorm μ (r / (r - 1)) g ≤
      BooleanFunction.prodMarkovExpect μ (fun x ↦ f x * g x) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hr'_ne : r / (r - 1) ≠ 0 := div_ne_zero hr0.ne' (sub_ne_zero.mpr hr1.ne)
  rw [BooleanFunction.prodMarkovPowerNorm_of_ne_zero μ hr0.ne',
    BooleanFunction.prodMarkovPowerNorm_of_ne_zero μ hr'_ne]
  let w : ((i : ι) → Ω i) → ℝ := fun x ↦ ∏ i : ι, μ i (x i)
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ Finset.prod_nonneg fun i _ ↦ hμ i (x i)
  let p : ℝ := 1 / r
  let q : ℝ := 1 / (1 - r)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp [p]
      exact one_lt_one_div hr0 hr1
    · dsimp [p, q]
      simp
  let u : ((i : ι) → Ω i) → ℝ := fun x ↦ (w x * (f x * g x)) ^ r
  let v : ((i : ι) → Ω i) → ℝ := fun x ↦ w x ^ (1 - r) * g x ^ (-r)
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦
    Real.rpow_nonneg (mul_nonneg (hw_nn x) (mul_pos (hf x) (hg x)).le) r
  have hv_nn : ∀ x, 0 ≤ v x := fun x ↦
    mul_nonneg (Real.rpow_nonneg (hw_nn x) (1 - r)) (Real.rpow_pos_of_pos (hg x) (-r)).le
  have huv : ∀ x, u x * v x = w x * f x ^ r := fun x ↦ by
    dsimp [u, v]
    rw [Real.mul_rpow (hw_nn x) (mul_pos (hf x) (hg x)).le,
      Real.mul_rpow (hf x).le (hg x).le]
    have hwg : w x ^ r * w x ^ (1 - r) = w x := by
      rcases eq_or_lt_of_le (hw_nn x) with h0 | hpos
      · rw [← h0, Real.zero_rpow hr0.ne', Real.zero_rpow h1r.ne', mul_zero]
      · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
    have hgg : g x ^ r * g x ^ (-r) = 1 := by
      rw [← Real.rpow_add (hg x), add_neg_cancel, Real.rpow_zero]
    calc w x ^ r * (f x ^ r * g x ^ r) * (w x ^ (1 - r) * g x ^ (-r))
        = (w x ^ r * w x ^ (1 - r)) * f x ^ r * (g x ^ r * g x ^ (-r)) := by ring
      _ = w x * f x ^ r := by rw [hwg, hgg, mul_one]
  have hup : ∀ x, u x ^ p = w x * (f x * g x) := fun x ↦ by
    dsimp [u, p]
    rw [← Real.rpow_mul (mul_nonneg (hw_nn x) (mul_pos (hf x) (hg x)).le),
      mul_one_div_cancel hr0.ne', Real.rpow_one]
  have hvq : ∀ x, v x ^ q = w x * g x ^ (r / (r - 1)) := fun x ↦ by
    dsimp [v, q]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw_nn x) (1 - r))
        (Real.rpow_pos_of_pos (hg x) (-r)).le,
      ← Real.rpow_mul (hw_nn x), ← Real.rpow_mul (hg x).le,
      mul_one_div_cancel h1r.ne', Real.rpow_one]
    congr 2
    have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
    field_simp [h1r.ne', hsub]
    ring
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (fun x _ ↦ hu_nn x) (fun x _ ↦ hv_nn x)
  simp_rw [huv, hup, hvq] at hholder
  have h1p : 1 / p = r := by dsimp [p]; rw [one_div_one_div]
  have h1q : 1 / q = 1 - r := by dsimp [q]; rw [one_div_one_div]
  rw [h1p, h1q] at hholder
  change BooleanFunction.prodMarkovExpect μ (fun x ↦ f x ^ r) ≤
    BooleanFunction.prodMarkovExpect μ (fun x ↦ f x * g x) ^ r *
      BooleanFunction.prodMarkovExpect μ (fun x ↦ g x ^ (r / (r - 1))) ^ (1 - r) at hholder
  have hEf_pos : 0 < BooleanFunction.prodMarkovExpect μ (fun x ↦ f x ^ r) :=
    BooleanFunction.prodMarkovExpect_pos_of_pos hμ hμ_sum fun x ↦
      Real.rpow_pos_of_pos (hf x) r
  have hEfg_pos : 0 < BooleanFunction.prodMarkovExpect μ (fun x ↦ f x * g x) :=
    BooleanFunction.prodMarkovExpect_pos_of_pos hμ hμ_sum fun x ↦ mul_pos (hf x) (hg x)
  have hEg_pos : 0 < BooleanFunction.prodMarkovExpect μ (fun x ↦ g x ^ (r / (r - 1))) :=
    BooleanFunction.prodMarkovExpect_pos_of_pos hμ hμ_sum fun x ↦
      Real.rpow_pos_of_pos (hg x) (r / (r - 1))
  have hpow := Real.rpow_le_rpow hEf_pos.le hholder (one_div_pos.mpr hr0).le
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hEfg_pos r).le
      (Real.rpow_pos_of_pos hEg_pos (1 - r)).le,
    ← Real.rpow_mul hEfg_pos.le, ← Real.rpow_mul hEg_pos.le,
    mul_one_div_cancel hr0.ne', Real.rpow_one] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow
    (Real.rpow_pos_of_pos hEg_pos (1 / (r / (r - 1)))).le
  refine hmul.trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hEg_pos]
  have hexp_zero : (1 - r) * (1 / r) + 1 / (r / (r - 1)) = 0 := by
    have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
    field_simp [hr0.ne', hsub]
    ring
  rw [hexp_zero, Real.rpow_zero, mul_one]

private lemma prodMarkovOp_add_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    {μ : ∀ i, Ω i → ℝ} (hμ_sum : ∀ i, ∑ y, μ i y = 1) (t : ℝ)
    (g : ((i : ι) → Ω i) → ℝ) (c : ℝ) (x : (i : ι) → Ω i) :
    BooleanFunction.prodMarkovOp μ t (fun y ↦ g y + c) x =
      BooleanFunction.prodMarkovOp μ t g x + c := by
  simp only [BooleanFunction.prodMarkovOp_def, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, BooleanFunction.sum_prodMarkovKernel_right hμ_sum t x, one_mul]

private lemma prodMarkovExpect_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    {μ : ∀ i, Ω i → ℝ} (hμ_sum : ∀ i, ∑ y, μ i y = 1) (c : ℝ) :
    BooleanFunction.prodMarkovExpect μ (fun _ ↦ c) = c := by
  rw [BooleanFunction.prodMarkovExpect_def, ← Finset.sum_mul]
  have hsum : (∑ x : (i : ι) → Ω i, ∏ i : ι, μ i (x i)) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ ↦ hμ_sum i
  rw [hsum, one_mul]

lemma two_set_rpow_of_prodMarkov {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) {ρ r s : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s)
    (A B : Finset (ι → Fin N))
    (hrhc : let μ : ι → Fin N → ℝ := fun _ _ ↦ (1 : ℝ) / (N : ℝ)
      ∀ g : (ι → Fin N) → ℝ, (∀ y, 0 < g y) →
        BooleanFunction.prodMarkovPowerNorm μ s g ≤
          BooleanFunction.prodMarkovPowerNorm μ (r / (r - 1))
            (BooleanFunction.prodMarkovOp μ (Real.log (1 / ρ)) g)) :
    ((A.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ (1 / r) *
      ((B.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ (1 / s) ≤
      uniformAvg (fun x ↦ if x ∈ A then rhoCorrProb ρ x (fun y _ ↦ y ∈ B) else 0) := by
  let μ : ι → Fin N → ℝ := fun _ _ ↦ (1 : ℝ) / (N : ℝ)
  have hμ : ∀ i y, 0 ≤ μ i y := fun _ _ ↦ by dsimp [μ]; positivity
  have hμ_sum : ∀ i, ∑ y : Fin N, μ i y = 1 := fun _ ↦ by
    dsimp [μ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne')]
  rw [uniformAvg_rhoCorrProb_eq_prodMarkovExpect hρ0 A B]
  let t : ℝ := Real.log (1 / ρ)
  let r' : ℝ := r / (r - 1)
  have ht_nn : 0 ≤ t := Real.log_nonneg ((one_le_div hρ0).mpr hρ1)
  let indA : (ι → Fin N) → ℝ := fun x ↦ if x ∈ A then 1 else 0
  let indB : (ι → Fin N) → ℝ := fun y ↦ if y ∈ B then 1 else 0
  have hstep : ∀ δ : ℝ, 0 < δ →
      ((A.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ (1 / r) *
        ((B.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ (1 / s) ≤
        BooleanFunction.prodMarkovExpect μ
          (fun x ↦ indA x * BooleanFunction.prodMarkovOp μ t indB x) +
          δ * (2 + δ) := fun δ hδ ↦ by
    let f : (ι → Fin N) → ℝ := fun x ↦ indA x + δ
    let g : (ι → Fin N) → ℝ := fun y ↦ indB y + δ
    have hf_pos : ∀ x, 0 < f x := fun x ↦ by dsimp [f, indA]; split_ifs <;> linarith
    have hg_pos : ∀ y, 0 < g y := fun y ↦ by dsimp [g, indB]; split_ifs <;> linarith
    have hTg_pos : ∀ x, 0 < BooleanFunction.prodMarkovOp μ t g x :=
      BooleanFunction.prodMarkovOp_pos hμ hμ_sum ht_nn hg_pos
    have hrhc_g := hrhc g hg_pos
    have hholder :
        BooleanFunction.prodMarkovPowerNorm μ r f *
          BooleanFunction.prodMarkovPowerNorm μ r' (BooleanFunction.prodMarkovOp μ t g) ≤
          BooleanFunction.prodMarkovExpect μ
            (fun x ↦ f x * BooleanFunction.prodMarkovOp μ t g x) :=
      reverse_holder_prodMarkovExpect hμ hμ_sum hr0 hr1 hf_pos hTg_pos
    have hf_norm_nn : 0 ≤ BooleanFunction.prodMarkovPowerNorm μ r f := by
      rw [BooleanFunction.prodMarkovPowerNorm_of_ne_zero μ hr0.ne']
      exact Real.rpow_nonneg
        (BooleanFunction.prodMarkovExpect_pos_of_pos hμ hμ_sum
          (fun x ↦ Real.rpow_pos_of_pos (hf_pos x) r)).le _
    have hA_le : ((A.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ (1 / r) ≤
        BooleanFunction.prodMarkovPowerNorm μ r f := by
      rw [BooleanFunction.prodMarkovPowerNorm_of_ne_zero μ hr0.ne',
        ← prodMarkovExpect_indicator_uniform A]
      refine Real.rpow_le_rpow ?_ ?_ (one_div_pos.mpr hr0).le
      · rw [prodMarkovExpect_indicator_uniform A]; positivity
      · simp only [BooleanFunction.prodMarkovExpect_def]
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun i _ ↦ hμ i (x i))
        by_cases hx : x ∈ A
        · simp only [hx, reduceIte, f, indA]
          simpa using Real.rpow_le_rpow zero_le_one (show (1 : ℝ) ≤ 1 + δ by linarith) hr0.le
        · simp only [hx, reduceIte, f, indA, zero_add]
          exact (Real.rpow_pos_of_pos hδ r).le
    have hB_le : ((B.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ (1 / s) ≤
        BooleanFunction.prodMarkovPowerNorm μ s g := by
      rw [BooleanFunction.prodMarkovPowerNorm_of_ne_zero μ hs0.ne',
        ← prodMarkovExpect_indicator_uniform B]
      refine Real.rpow_le_rpow ?_ ?_ (one_div_pos.mpr hs0).le
      · rw [prodMarkovExpect_indicator_uniform B]; positivity
      · simp only [BooleanFunction.prodMarkovExpect_def]
        refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun i _ ↦ hμ i (y i))
        by_cases hy : y ∈ B
        · simp only [hy, reduceIte, g, indB]
          simpa using Real.rpow_le_rpow zero_le_one (show (1 : ℝ) ≤ 1 + δ by linarith) hs0.le
        · simp only [hy, reduceIte, g, indB, zero_add]
          exact (Real.rpow_pos_of_pos hδ s).le
    have hexpand :
        BooleanFunction.prodMarkovExpect μ
          (fun x ↦ f x * BooleanFunction.prodMarkovOp μ t g x) ≤
          BooleanFunction.prodMarkovExpect μ
            (fun x ↦ indA x * BooleanFunction.prodMarkovOp μ t indB x) +
            δ * (2 + δ) := by
      have hpoint : ∀ x,
          f x * BooleanFunction.prodMarkovOp μ t g x =
            indA x * BooleanFunction.prodMarkovOp μ t indB x +
              δ * indA x + δ * BooleanFunction.prodMarkovOp μ t indB x + δ * δ := fun x ↦ by
        dsimp [f, g]; rw [prodMarkovOp_add_const hμ_sum t indB δ x]; ring
      have hle_pt : ∀ x,
          f x * BooleanFunction.prodMarkovOp μ t g x ≤
            indA x * BooleanFunction.prodMarkovOp μ t indB x + δ * (2 + δ) := fun x ↦ by
        rw [hpoint x]
        have hindA_le : indA x ≤ 1 := by dsimp [indA]; split_ifs <;> linarith
        have hTindB_le : BooleanFunction.prodMarkovOp μ t indB x ≤ 1 := by
          rw [BooleanFunction.prodMarkovOp_def]
          calc ∑ y : ι → Fin N, BooleanFunction.prodMarkovKernel μ t x y * indB y
              ≤ ∑ y : ι → Fin N, BooleanFunction.prodMarkovKernel μ t x y * 1 := by
                refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_
                  (BooleanFunction.prodMarkovKernel_nonneg hμ ht_nn x y)
                dsimp [indB]; split_ifs <;> linarith
            _ = 1 := by
                simp_rw [mul_one]
                exact BooleanFunction.sum_prodMarkovKernel_right hμ_sum t x
        nlinarith
      calc BooleanFunction.prodMarkovExpect μ
              (fun x ↦ f x * BooleanFunction.prodMarkovOp μ t g x)
          ≤ BooleanFunction.prodMarkovExpect μ
              (fun x ↦ indA x * BooleanFunction.prodMarkovOp μ t indB x + δ * (2 + δ)) := by
            simp only [BooleanFunction.prodMarkovExpect_def]
            exact Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (hle_pt x) (Finset.prod_nonneg fun i _ ↦ hμ i (x i))
        _ = BooleanFunction.prodMarkovExpect μ
              (fun x ↦ indA x * BooleanFunction.prodMarkovOp μ t indB x) +
              BooleanFunction.prodMarkovExpect μ (fun _ ↦ δ * (2 + δ)) := by
            simp only [BooleanFunction.prodMarkovExpect_def, mul_add, Finset.sum_add_distrib]
        _ = BooleanFunction.prodMarkovExpect μ
              (fun x ↦ indA x * BooleanFunction.prodMarkovOp μ t indB x) + δ * (2 + δ) := by
            rw [prodMarkovExpect_const hμ_sum]
    calc ((A.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ (1 / r) *
            ((B.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ (1 / s)
        ≤ BooleanFunction.prodMarkovPowerNorm μ r f *
            BooleanFunction.prodMarkovPowerNorm μ s g :=
          mul_le_mul hA_le hB_le (by positivity) hf_norm_nn
      _ ≤ BooleanFunction.prodMarkovPowerNorm μ r f *
            BooleanFunction.prodMarkovPowerNorm μ r' (BooleanFunction.prodMarkovOp μ t g) :=
          mul_le_mul_of_nonneg_left hrhc_g hf_norm_nn
      _ ≤ BooleanFunction.prodMarkovExpect μ
            (fun x ↦ f x * BooleanFunction.prodMarkovOp μ t g x) := hholder
      _ ≤ BooleanFunction.prodMarkovExpect μ
            (fun x ↦ indA x * BooleanFunction.prodMarkovOp μ t indB x) + δ * (2 + δ) := hexpand
  refine le_of_forall_pos_le_add fun ε _ ↦ ?_
  set δ : ℝ := min 1 (ε / 3)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / 3 := min_le_right _ _
  have hsmall : δ * (2 + δ) ≤ ε := by nlinarith
  exact (hstep δ hδ_pos).trans (by linarith)

/-- Two-set reverse hypercontractivity on `[N]^k` under standard Lean axioms, deduced directly
from `BooleanFunction.mos_reverse_hypercontractivity` and `reverse_holder_prodMarkovExpect`. -/
theorem two_set_reverse_hypercontractivity {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) {ρ r s : ℝ} (hρ0 : 0 < ρ)
    (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hρrs : ρ ≤ (1 - r) * (1 - s)) (A B : Finset (ι → Fin N)) :
    ((A.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ (1 / r) *
      ((B.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ (1 / s) ≤
      uniformAvg (fun x ↦ if x ∈ A then rhoCorrProb ρ x (fun y _ ↦ y ∈ B) else 0) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hρ1 : ρ ≤ 1 := hρrs.trans (by nlinarith)
  let r' : ℝ := r / (r - 1)
  have hr'_neg : r' < 0 := div_neg_of_pos_of_neg hr0 (sub_neg.mpr hr1)
  have hr's : r' ≤ s := hr'_neg.le.trans hs0.le
  have ht_ge : Real.log ((1 - r') / (1 - s)) ≤ Real.log (1 / ρ) := by
    have h1r' : 1 - r' = 1 / (1 - r) := by
      dsimp [r']; field_simp [h1r.ne', (sub_ne_zero.mpr hr1.ne)]; ring
    rw [h1r', div_div]
    exact Real.log_le_log (one_div_pos.mpr (mul_pos h1r h1s))
      (one_div_le_one_div_of_le hρ0 hρrs)
  refine two_set_rpow_of_prodMarkov hN hρ0 hρ1 hr0 hr1 hs0 A B fun g hg ↦ ?_
  let μ : ι → Fin N → ℝ := fun _ _ ↦ (1 : ℝ) / (N : ℝ)
  have hμ : ∀ i y, 0 ≤ μ i y := fun _ _ ↦ by dsimp [μ]; positivity
  have hμ_sum : ∀ i, ∑ y : Fin N, μ i y = 1 := fun _ ↦ by
    dsimp [μ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne')]
  exact BooleanFunction.mos_reverse_hypercontractivity hμ hμ_sum hr's hs1 ht_ge hg

/-! ### Specializations at `ρ = 3 / 4` and `ρ = 1 / 2` and Lonely-Set Bound -/

/-- Two-set reverse hypercontractivity at `ρ = 3 / 4` with integer exponent `8`
(since `(1 - 1 / 8)^2 = 49 / 64 ≥ 3 / 4`). -/
theorem two_set_rhc_three_fourths {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) (A B : Finset (ι → Fin N)) :
    ((A.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ 8 *
      ((B.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ 8 ≤
      uniformAvg (fun x ↦ if x ∈ A then rhoCorrProb (3 / 4) x (fun y _ ↦ y ∈ B) else 0) := by
  have h := two_set_reverse_hypercontractivity hN (ρ := 3 / 4) (r := 1 / 8) (s := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) A B
  have h8 : (1 : ℝ) / (1 / 8 : ℝ) = (8 : ℕ) := by norm_num
  rw [h8, Real.rpow_natCast, Real.rpow_natCast] at h
  exact h

/-- Two-set reverse hypercontractivity at `ρ = 1 / 2` with integer exponent `4`
(since `(1 - 1 / 4)^2 = 9 / 16 ≥ 1 / 2`). -/
theorem two_set_rhc_half {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) (A B : Finset (ι → Fin N)) :
    ((A.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ 4 *
      ((B.card : ℝ) / (N : ℝ) ^ Fintype.card ι) ^ 4 ≤
      uniformAvg (fun x ↦ if x ∈ A then rhoCorrProb (1 / 2) x (fun y _ ↦ y ∈ B) else 0) := by
  have h := two_set_reverse_hypercontractivity hN (ρ := 1 / 2) (r := 1 / 4) (s := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) A B
  have h4 : (1 : ℝ) / (1 / 4 : ℝ) = (4 : ℕ) := by norm_num
  rw [h4, Real.rpow_natCast, Real.rpow_natCast] at h
  exact h

lemma uniformAvg_rhoCorrProb_le_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (G L : Finset (ι → Fin N)) {η : ℝ}
    (hL : ∀ w ∈ L, rhoCorrProb ρ w (fun v _ ↦ v ∈ G) ≤ η) :
    uniformAvg (fun w ↦ if w ∈ L then rhoCorrProb ρ w (fun v _ ↦ v ∈ G) else 0) ≤
      ((L.card : ℝ) / (N : ℝ) ^ Fintype.card ι) * η := by
  rw [uniformAvg_eq_div_univ]
  have hcard : (Fintype.card (ι → Fin N) : ℝ) = (N : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  rw [hcard, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ∑ w : ι → Fin N, (if w ∈ L then rhoCorrProb ρ w (fun v _ ↦ v ∈ G) else 0)
      ≤ ∑ w : ι → Fin N, (if w ∈ L then η else 0) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        by_cases hw : w ∈ L
        · simp only [hw, reduceIte]; exact hL w hw
        · simp only [hw, reduceIte, le_rfl]
    _ = (L.card : ℝ) * η := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- Lonely-set measure bound for any subset `L` of vertices whose `3/4`-correlated hit rate into
`G` is at most `η`: `μ(L) ≤ ν ^ (-8 / 7) * η ^ (1 / 7)`. -/
theorem lonely_set_measure_le_of_subset {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) {G L : Finset (ι → Fin N)} {ν η : ℝ}
    (hν : (G.card : ℝ) / (N : ℝ) ^ Fintype.card ι = ν) (hν_pos : 0 < ν)
    (hη : 0 ≤ η)
    (hL : ∀ w ∈ L, rhoCorrProb (3 / 4) w (fun v _ ↦ v ∈ G) ≤ η) :
    (L.card : ℝ) / (N : ℝ) ^ Fintype.card ι ≤ ν ^ (-(8 : ℝ) / 7) * η ^ ((1 : ℝ) / 7) := by
  set μL : ℝ := (L.card : ℝ) / (N : ℝ) ^ Fintype.card ι
  rcases eq_or_lt_of_le (by positivity : 0 ≤ μL) with h0 | hμL_pos
  · rw [← h0]; exact mul_nonneg (Real.rpow_pos_of_pos hν_pos _).le (Real.rpow_nonneg hη _)
  · have hlow := two_set_rhc_three_fourths hN L G
    rw [hν] at hlow
    have hcomb : μL ^ 8 * ν ^ 8 ≤ μL * η :=
      hlow.trans (uniformAvg_rhoCorrProb_le_mul (3 / 4) G L hL)
    have hpow7 : μL ^ 7 * ν ^ 8 ≤ η := by
      have hfactor : μL * (μL ^ 7 * ν ^ 8) ≤ μL * η := by
        calc μL * (μL ^ 7 * ν ^ 8) = μL ^ 8 * ν ^ 8 := by ring
          _ ≤ μL * η := hcomb
      exact le_of_mul_le_mul_left hfactor hμL_pos
    have hle_div : μL ^ (7 : ℝ) ≤ ν ^ (-(8 : ℝ)) * η := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.rpow_neg hν_pos.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        inv_mul_eq_div, le_div_iff₀ (pow_pos hν_pos 8)]
      exact hpow7
    have hrpow := Real.rpow_le_rpow (by positivity) hle_div (by norm_num : (0 : ℝ) ≤ 1 / 7)
    rw [← Real.rpow_mul hμL_pos.le, show (7 : ℝ) * (1 / 7) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (Real.rpow_pos_of_pos hν_pos _).le hη,
      ← Real.rpow_mul hν_pos.le, show (-(8 : ℝ)) * (1 / 7) = -(8 : ℝ) / 7 by norm_num] at hrpow
    exact hrpow

/-- Unconditional 0-megatheorem lonely-set bound (`μ(L) ≤ ν ^ (-8 / 7) * η ^ (1 / 7)` from
`two_set_rhc_three_fourths`). See also `Claim14RHC.claim16` for the sharp
`ν ^ (-11 / 9) * η ^ (2 / 9)` bound. -/
theorem lonely_set_measure_le {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) (G : Finset (ι → Fin N)) {ν η : ℝ}
    (hν : (G.card : ℝ) / (N : ℝ) ^ Fintype.card ι = ν) (hν_pos : 0 < ν)
    (hη : 0 ≤ η) :
    ((cfilter Finset.univ fun w : ι → Fin N ↦
        rhoCorrProb (3 / 4) w (fun v _ ↦ v ∈ G) ≤ η).card : ℝ) /
        (N : ℝ) ^ Fintype.card ι ≤
      ν ^ (-(8 : ℝ) / 7) * η ^ ((1 : ℝ) / 7) :=
  lonely_set_measure_le_of_subset hN hν hν_pos hη fun _ hw ↦ (mem_cfilter.mp hw).2

end Papers.lipics_ccc_2017_29

end

