module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Casale, "A note on integrating
   products of linear forms over the unit simplex", arXiv:1704.05867 (v5),
   https://arxiv.org/abs/1704.05867. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_1704_05867.Defs

/-!
# Simplex Integral of Products of Linear Forms and Normalizing Constant Equivalence

This module formalizes Section 1 (`7359967.tex:53–75`, Eqs. 1 and 3)
of Giuliano Casale, *A note on integrating products of linear forms over the unit simplex*
(`arXiv:1704.05867v5`).

## Main declarations

* `Papers.arxiv_1704_05867.isClosed_unitSimplex`,
  `Papers.arxiv_1704_05867.isCompact_unitSimplex`, and
  `Papers.arxiv_1704_05867.measurableSet_unitSimplex`: topological and measurability
  properties of the unit simplex $\Delta \subset \mathbb{R}^n$.
* `Papers.arxiv_1704_05867.continuous_consSimplex`,
  `Papers.arxiv_1704_05867.measurable_consSimplex`, and
  `Papers.arxiv_1704_05867.consSimplex_mem_unitSimplex`: continuity, measurability, and
  simplex invariance of the inductive slice map `consSimplex`.
* `Papers.arxiv_1704_05867.simplexMeasure_restrict_unitSimplex` and
  `Papers.arxiv_1704_05867.instIsFiniteMeasureSimplexMeasure`: support and finiteness of
  the integral Lebesgue measure $dm$ on $\Delta$.
* `Papers.arxiv_1704_05867.integral_Icc_pow_mul_one_sub_pow`: the one-dimensional polynomial
  Beta integral $\int_0^1 t^a (1 - t)^b \, dt = \frac{a! b!}{(a + b + 1)!}$.
* `Papers.arxiv_1704_05867.integral_unitSimplex_prod_pow`: the Dirichlet monomial integral
  $\int_\Delta \prod_{i=1}^n x_i^{k_i} \, dm =
  \frac{\prod_{i=1}^n k_i!}{(\sum_{i=1}^n k_i + n - 1)!}$.
* `Papers.arxiv_1704_05867.integral_unitSimplex_one`: the total measure
  $\int_\Delta 1 \, dm = \frac{1}{(n - 1)!}$ for $n \ge 1$.
* `Papers.arxiv_1704_05867.prod_sum_mul_pow_eq_sum_stateSpace`: multinomial expansion of
  $\prod_{j=1}^d (\sum_{i=1}^n \theta_{ij} x_i)^{N_j}$ over the closed queueing network state
  space $\mathcal{S}$.
* `Papers.arxiv_1704_05867.simplexIntegral_eq_normalizingConstant` and
  `Papers.arxiv_1704_05867.normalizingConstant_eq_simplexIntegral`: Equation (3)
  (`7359967.tex:72`), establishing
  $J(\boldsymbol{\theta}, \boldsymbol{N}) =
  \frac{N_1! \cdots N_d!}{(N + n - 1)!} G(\boldsymbol{\theta}, \boldsymbol{N})$.

## Source correspondence

* `7359967.tex:53–59` (Eq. 1): `isClosed_unitSimplex`, `isCompact_unitSimplex`,
  `measurableSet_unitSimplex`, `continuous_consSimplex`, `measurable_consSimplex`,
  `consSimplex_mem_unitSimplex`, `simplexMeasure_restrict_unitSimplex`,
  `integral_unitSimplex_prod_pow`, `integral_unitSimplex_one`.
* `7359967.tex:69–75` (Eq. 3): `prod_sum_mul_pow_eq_sum_stateSpace`,
  `simplexIntegral_eq_normalizingConstant`, `normalizingConstant_eq_simplexIntegral`.
-/

public section

namespace Papers.arxiv_1704_05867

open Finset MeasureTheory
open scoped Nat ENNReal

/-! ### Section 1: Properties of `unitSimplex` and `simplexMeasure` (`7359967.tex:53–59`) -/

/-- Every coordinate $x_i$ of a point $\boldsymbol{x} \in \Delta_n$ satisfies $0 \le x_i \le 1$. -/
theorem coord_mem_Icc_of_mem_unitSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ unitSimplex n) (i : Fin n) :
    x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mem_unitSimplex_iff] at hx
  refine ⟨hx.1 i, ?_⟩
  rw [← hx.2]
  exact Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)

/-- The unit simplex $\Delta_n$ is contained in the unit hypercube $[0, 1]^n$. -/
theorem unitSimplex_subset_pi_Icc (n : ℕ) :
    unitSimplex n ⊆ Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
  intro x hx i _
  exact coord_mem_Icc_of_mem_unitSimplex hx i

/-- The unit simplex $\Delta_n \subset \mathbb{R}^n$ is a closed subset of $\mathbb{R}^n$. -/
theorem isClosed_unitSimplex (n : ℕ) : IsClosed (unitSimplex n) := by
  have h : unitSimplex n =
      (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i}) ∩ {x : Fin n → ℝ | ∑ i : Fin n, x i = 1} := by
    ext x
    simp [unitSimplex_def]
  rw [h]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_eq (by fun_prop) continuous_const

/-- The unit simplex $\Delta_n \subset \mathbb{R}^n$ is compact. -/
theorem isCompact_unitSimplex (n : ℕ) : IsCompact (unitSimplex n) :=
  IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (isClosed_unitSimplex n) (unitSimplex_subset_pi_Icc n)

/-- The unit simplex $\Delta_n \subset \mathbb{R}^n$ is a Borel measurable set. -/
theorem measurableSet_unitSimplex (n : ℕ) : MeasurableSet (unitSimplex n) :=
  (isClosed_unitSimplex n).measurableSet

/-- The inductive simplex slice map `consSimplex` is continuous. -/
theorem continuous_consSimplex {n : ℕ} : Continuous (consSimplex (n := n)) := by
  rw [continuous_pi_iff]
  intro i
  refine Fin.cases ?_ ?_ i
  · change Continuous fun p : ℝ × (Fin n → ℝ) ↦ consSimplex p 0
    simp only [consSimplex_zero]
    exact continuous_fst
  · intro j
    change Continuous fun p : ℝ × (Fin n → ℝ) ↦ consSimplex p j.succ
    simp only [consSimplex_succ]
    fun_prop

/-- The inductive simplex slice map `consSimplex` is Borel measurable. -/
theorem measurable_consSimplex {n : ℕ} : Measurable (consSimplex (n := n)) :=
  continuous_consSimplex.measurable

/-- For $t \in [0, 1]$ and $y \in \Delta_n$, the slice point
`consSimplex (t, y) = (t, (1 - t) y_1, \dots, (1 - t) y_n)` lies in $\Delta_{n+1}$. -/
theorem consSimplex_mem_unitSimplex {n : ℕ} {t : ℝ} {y : Fin n → ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ unitSimplex n) :
    consSimplex (t, y) ∈ unitSimplex (n + 1) := by
  rw [mem_unitSimplex_iff] at hy ⊢
  rcases ht with ⟨ht0, ht1⟩
  rcases hy with ⟨hy0, hysum⟩
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · simpa using ht0
    · intro j
      simp only [consSimplex_succ]
      exact mul_nonneg (sub_nonneg.mpr ht1) (hy0 j)
  · rw [Fin.sum_univ_succ, consSimplex_zero]
    simp only [consSimplex_succ, ← Finset.mul_sum, hysum, mul_one, add_sub_cancel]

/-- The constant vector $1 \in \mathbb{R}^1$ belongs to the $1$-dimensional unit simplex
$\Delta_1$. -/
theorem const_one_mem_unitSimplex_one : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ unitSimplex 1 := by
  rw [mem_unitSimplex_iff]
  exact ⟨fun _ ↦ zero_le_one, by simp⟩

/-- Auxiliary 1D slice measure $(1 - t)^n \, dt$ on $[0, 1]$ used in the inductive definition of
`simplexMeasure`. -/
private noncomputable def simplexSliceMeasure (n : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun t ↦ ENNReal.ofReal ((1 - t) ^ n))

private theorem simplexMeasure_succ_succ_eq (n : ℕ) :
    simplexMeasure (n + 2) =
      Measure.map consSimplex
        ((simplexSliceMeasure n).prod (simplexMeasure (n + 1))) := by
  rw [simplexMeasure_succ_succ, simplexSliceMeasure]

private theorem measurable_ofReal_one_sub_pow (n : ℕ) :
    Measurable fun t : ℝ ↦ ENNReal.ofReal ((1 - t) ^ n) :=
  ((continuous_const.sub continuous_id).pow n).measurable.ennreal_ofReal

private theorem simplexSliceMeasure_compl_Icc (n : ℕ) :
    simplexSliceMeasure n (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [simplexSliceMeasure, withDensity_apply _ measurableSet_Icc.compl]
  have hrestr : (volume.restrict (Set.Icc (0 : ℝ) 1)).restrict (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
      Measure.restrict_empty]
  rw [hrestr, lintegral_zero_measure]

private instance instIsFiniteMeasureSimplexSliceMeasure (n : ℕ) :
    IsFiniteMeasure (simplexSliceMeasure n) := by
  constructor
  rw [simplexSliceMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle :
      ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ n) ≤
        ∫⁻ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ≥0∞) := by
    refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    exact pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1)
  refine lt_of_le_of_lt hle ?_
  simp [Real.volume_Icc]

/-- The simplex measure `simplexMeasure n` is a finite measure on $\mathbb{R}^n$ for every
$n \in \mathbb{N}$. -/
instance instIsFiniteMeasureSimplexMeasure (n : ℕ) : IsFiniteMeasure (simplexMeasure n) := by
  induction n with
  | zero =>
    rw [simplexMeasure_zero]
    infer_instance
  | succ m ih =>
    cases m with
    | zero =>
      rw [simplexMeasure_one]
      infer_instance
    | succ k =>
      rw [simplexMeasure_succ_succ_eq]
      have : IsFiniteMeasure (simplexMeasure (k + 1)) := ih
      exact Measure.isFiniteMeasure_map _ _

/-- The complement of the unit simplex $\Delta_n$ has measure zero under `simplexMeasure n`. -/
theorem simplexMeasure_compl_unitSimplex (n : ℕ) :
    simplexMeasure n (unitSimplex n)ᶜ = 0 := by
  induction n with
  | zero =>
    simp [simplexMeasure_zero]
  | succ m ih =>
    cases m with
    | zero =>
      rw [simplexMeasure_one, Measure.dirac_apply' _ (measurableSet_unitSimplex 1).compl]
      have hnot : (fun _ : Fin 1 ↦ (1 : ℝ)) ∉ (unitSimplex 1)ᶜ :=
        Set.notMem_compl_iff.mpr const_one_mem_unitSimplex_one
      exact Set.indicator_of_notMem hnot _
    | succ k =>
      have : IsFiniteMeasure (simplexMeasure (k + 1)) := instIsFiniteMeasureSimplexMeasure (k + 1)
      rw [simplexMeasure_succ_succ_eq,
        Measure.map_apply measurable_consSimplex (measurableSet_unitSimplex (k + 2)).compl]
      have hsub :
          consSimplex ⁻¹' (unitSimplex (k + 2))ᶜ ⊆
            ((Set.Icc (0 : ℝ) 1)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (unitSimplex (k + 1))ᶜ) := by
        intro p hp
        simp only [Set.mem_preimage, Set.mem_compl_iff] at hp
        by_contra hnot
        simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true,
          true_and, not_or, not_not] at hnot
        exact hp (consSimplex_mem_unitSimplex hnot.1 hnot.2)
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod, simplexSliceMeasure_compl_Icc, zero_mul]
      · rw [Measure.prod_prod, ih, mul_zero]

/-- Almost every point under `simplexMeasure n` belongs to `unitSimplex n`. -/
theorem ae_mem_unitSimplex (n : ℕ) :
    ∀ᵐ x ∂(simplexMeasure n), x ∈ unitSimplex n := by
  rw [ae_iff]
  exact simplexMeasure_compl_unitSimplex n

/-- The simplex measure `simplexMeasure n` is supported on `unitSimplex n`, so restricting
`simplexMeasure n` to `unitSimplex n` leaves it unchanged. -/
@[simp]
theorem simplexMeasure_restrict_unitSimplex (n : ℕ) :
    (simplexMeasure n).restrict (unitSimplex n) = simplexMeasure n :=
  Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSimplex n)

/-! ### Section 2: 1D Beta Integral and Inductive Simplex Monomial Integral -/

/-- The integral of $t^a$ over $[0, 1]$ equals $\frac{1}{a + 1}$. -/
theorem integral_Icc_pow (a : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) 1, t ^ a = 1 / ((a + 1 : ℕ) : ℝ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

private theorem integrableOn_Icc_pow_mul_one_sub_pow (a b : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ a * (1 - t) ^ b) (Set.Icc (0 : ℝ) 1) volume :=
  Continuous.integrableOn_Icc (by fun_prop)

private theorem beta_step_algebra (a b : ℕ) :
    ((a.factorial : ℝ) * (b.factorial : ℝ)) / (((a + b + 1).factorial : ℝ)) -
      (((a + 1).factorial : ℝ) * (b.factorial : ℝ)) / (((a + 1 + b + 1).factorial : ℝ)) =
    ((a.factorial : ℝ) * ((b + 1).factorial : ℝ)) / (((a + (b + 1) + 1).factorial : ℝ)) := by
  have h1 : a + 1 + b + 1 = (a + b + 1) + 1 := by omega
  have h2 : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
  rw [h1, h2]
  set m := a + b + 1
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ m, Nat.factorial_succ a, Nat.factorial_succ b]
  push_cast
  have hdiv :
      ((a.factorial : ℝ) * (b.factorial : ℝ)) / (m.factorial : ℝ) =
        (((m : ℝ) + 1) * (a.factorial : ℝ) * (b.factorial : ℝ)) /
          (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
    rw [mul_assoc ((m : ℝ) + 1), mul_div_mul_left _ _ hm1]
  rw [hdiv, ← sub_div]
  congr 1
  have hm_def : (m : ℝ) = (a : ℝ) + (b : ℝ) + 1 := by
    dsimp [m]
    push_cast
    ring
  rw [hm_def]
  ring

/-- The one-dimensional polynomial Beta integral on $[0, 1]$:
$\int_0^1 t^a (1 - t)^b \, dt = \frac{a! \, b!}{(a + b + 1)!}$. -/
theorem integral_Icc_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) 1, t ^ a * (1 - t) ^ b =
      ((a.factorial : ℝ) * (b.factorial : ℝ)) / (((a + b + 1).factorial : ℝ)) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero, integral_Icc_pow]
    have ha : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    rw [Nat.factorial_succ, Nat.cast_mul, ← mul_div_mul_right (1 : ℝ) _ ha, one_mul]
  | succ b ih =>
    have hfun :
        (fun t : ℝ ↦ t ^ a * (1 - t) ^ (b + 1)) =
          fun t : ℝ ↦ t ^ a * (1 - t) ^ b - t ^ (a + 1) * (1 - t) ^ b := by
      ext t
      ring
    rw [hfun, integral_sub (integrableOn_Icc_pow_mul_one_sub_pow a b)
      (integrableOn_Icc_pow_mul_one_sub_pow (a + 1) b), ih a, ih (a + 1)]
    exact beta_step_algebra a b

private theorem integral_simplexSliceMeasure_pow_mul_one_sub_pow (n a b : ℕ) :
    ∫ t, t ^ a * (1 - t) ^ b ∂(simplexSliceMeasure n) =
      ((a.factorial : ℝ) * ((b + n).factorial : ℝ)) / (((a + (b + n) + 1).factorial : ℝ)) := by
  rw [simplexSliceMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_one_sub_pow n)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr :
      ∫ t in Set.Icc (0 : ℝ) 1,
        (ENNReal.ofReal ((1 - t) ^ n)).toReal • (t ^ a * (1 - t) ^ b) =
      ∫ t in Set.Icc (0 : ℝ) 1, t ^ a * (1 - t) ^ (b + n) := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hnonneg : 0 ≤ (1 - t) ^ n := pow_nonneg (sub_nonneg.mpr ht.2) n
    simp only [ENNReal.toReal_ofReal hnonneg, smul_eq_mul, pow_add]
    ring
  rw [hcongr, integral_Icc_pow_mul_one_sub_pow]

private theorem continuous_prod_pow {n : ℕ} (k : Fin n → ℕ) :
    Continuous fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ k i := by
  fun_prop

private theorem norm_prod_pow_le_one_of_mem_unitSimplex {n : ℕ} (k : Fin n → ℕ)
    {x : Fin n → ℝ} (hx : x ∈ unitSimplex n) :
    ‖∏ i : Fin n, x i ^ k i‖ ≤ 1 := by
  have h0 : 0 ≤ ∏ i : Fin n, x i ^ k i :=
    Finset.prod_nonneg fun i _ ↦ pow_nonneg (coord_mem_Icc_of_mem_unitSimplex hx i).1 (k i)
  have h1 : ∏ i : Fin n, x i ^ k i ≤ 1 := by
    refine Finset.prod_le_one₀ ?_ ?_
    · intro i _
      exact pow_nonneg (coord_mem_Icc_of_mem_unitSimplex hx i).1 (k i)
    · intro i _
      exact pow_le_one₀ (coord_mem_Icc_of_mem_unitSimplex hx i).1
        (coord_mem_Icc_of_mem_unitSimplex hx i).2
  rw [Real.norm_of_nonneg h0]
  exact h1

/-- Any monomial $\prod_{i=1}^n x_i^{k_i}$ is integrable on the unit simplex $\Delta_n$ with
respect to `simplexMeasure n`. -/
theorem integrableOn_unitSimplex_prod_pow {n : ℕ} (k : Fin n → ℕ) :
    IntegrableOn (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ k i)
      (unitSimplex n) (simplexMeasure n) := by
  rw [IntegrableOn, simplexMeasure_restrict_unitSimplex]
  refine MeasureTheory.Integrable.of_bound (continuous_prod_pow k).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_unitSimplex n] with x hx
  exact norm_prod_pow_le_one_of_mem_unitSimplex k hx

private theorem prod_consSimplex_pow {n : ℕ} (k : Fin (n + 1) → ℕ) (p : ℝ × (Fin n → ℝ)) :
    (∏ i : Fin (n + 1), consSimplex p i ^ k i) =
      (p.1 ^ k 0 * (1 - p.1) ^ (∑ i : Fin n, k i.succ)) *
        (∏ i : Fin n, p.2 i ^ k i.succ) := by
  rw [Fin.prod_univ_succ, consSimplex_zero]
  simp only [consSimplex_succ, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

private theorem integral_simplexMeasure_prod_pow :
    ∀ (n : ℕ) [NeZero n] (k : Fin n → ℕ),
      ∫ x, (∏ i : Fin n, x i ^ k i) ∂(simplexMeasure n) =
        (∏ i : Fin n, ((k i).factorial : ℝ)) /
          ((((∑ i : Fin n, k i) + n - 1).factorial : ℝ))
  | 0, h, _ => False.elim (h.out rfl)
  | 1, _, k => by
    rw [simplexMeasure_one, integral_dirac]
    simp only [Fin.prod_univ_one, Fin.sum_univ_one, one_pow, add_tsub_cancel_right]
    exact (div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k 0)))).symm
  | n + 2, _, k => by
    have ih := integral_simplexMeasure_prod_pow (n + 1) (fun i : Fin (n + 1) ↦ k i.succ)
    rw [simplexMeasure_succ_succ_eq]
    rw [integral_map measurable_consSimplex.aemeasurable
      (continuous_prod_pow k).aestronglyMeasurable]
    simp_rw [prod_consSimplex_pow k]
    rw [MeasureTheory.integral_prod_mul
      (fun t : ℝ ↦ t ^ k 0 * (1 - t) ^ (∑ i : Fin (n + 1), k i.succ))
      (fun y : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), y i ^ k i.succ)]
    rw [integral_simplexSliceMeasure_pow_mul_one_sub_pow n (k 0) (∑ i : Fin (n + 1), k i.succ),
      ih]
    set S := ∑ i : Fin (n + 1), k i.succ
    have hsum : (∑ i : Fin (n + 2), k i) + (n + 2) - 1 = k 0 + (S + n) + 1 := by
      rw [Fin.sum_univ_succ]
      dsimp [S]
      omega
    have hsub : S + (n + 1) - 1 = S + n := by omega
    rw [hsum, hsub, Fin.prod_univ_succ (fun i : Fin (n + 2) ↦ ((k i).factorial : ℝ))]
    have hSn : (((S + n).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (S + n))
    rw [div_mul_div_comm, mul_assoc ((k 0).factorial : ℝ),
      mul_comm (((S + n).factorial : ℝ)), ← mul_assoc ((k 0).factorial : ℝ),
      mul_div_mul_right _ _ hSn]

/-- The Dirichlet / simplex monomial integral formula (`7359967.tex:53–59`): for $n \ge 1$ and any
multi-index $\boldsymbol{k} \in \mathbb{N}^n$,
$\int_{\Delta_n} \prod_{i=1}^n x_i^{k_i} \, dm =
\frac{\prod_{i=1}^n k_i!}{(\sum_{i=1}^n k_i + n - 1)!}$. -/
theorem integral_unitSimplex_prod_pow {n : ℕ} [NeZero n] (k : Fin n → ℕ) :
    ∫ x in unitSimplex n, (∏ i : Fin n, x i ^ k i) ∂(simplexMeasure n) =
      (∏ i : Fin n, ((k i).factorial : ℝ)) /
        ((((∑ i : Fin n, k i) + n - 1).factorial : ℝ)) := by
  rw [simplexMeasure_restrict_unitSimplex]
  exact integral_simplexMeasure_prod_pow n k

/-- The total integral of $1$ over the unit simplex $\Delta_n$ for $n \ge 1$ equals
$\frac{1}{(n - 1)!}$. -/
theorem integral_unitSimplex_one (n : ℕ) [NeZero n] :
    ∫ _ in unitSimplex n, (1 : ℝ) ∂(simplexMeasure n) =
      1 / (((n - 1).factorial : ℝ)) := by
  have h := integral_unitSimplex_prod_pow (fun _ : Fin n ↦ 0)
  simpa using h

/-! ### Section 3: Multinomial Expansion and Proof of Equation (3) (Eq. 3) -/

private theorem prod_multinomial_eq_prod_factorial_div {n d : ℕ} {N : Fin d → ℕ}
    {k : Fin n → Fin d → ℕ} (hk : k ∈ stateSpace n N) :
    (∏ j : Fin d, (Nat.multinomial Finset.univ (fun i : Fin n ↦ k i j) : ℝ)) =
      (∏ j : Fin d, ((N j).factorial : ℝ)) /
        (∏ i : Fin n, ∏ j : Fin d, ((k i j).factorial : ℝ)) := by
  have hfactor :
      ∀ j : Fin d,
        (Nat.multinomial Finset.univ (fun i : Fin n ↦ k i j) : ℝ) =
          ((N j).factorial : ℝ) / (∏ i : Fin n, ((k i j).factorial : ℝ)) := by
    intro j
    have hspec := Nat.multinomial_spec Finset.univ (fun i : Fin n ↦ k i j)
    rw [(mem_stateSpace_iff.mp hk) j] at hspec
    have hne : (∏ i : Fin n, ((k i j).factorial : ℝ)) ≠ 0 := by
      rw [← Nat.cast_prod]
      exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero _)
    rw [eq_div_iff hne, mul_comm, ← Nat.cast_prod, ← Nat.cast_mul, hspec]
  calc
    (∏ j : Fin d, (Nat.multinomial Finset.univ (fun i : Fin n ↦ k i j) : ℝ))
      = ∏ j : Fin d, (((N j).factorial : ℝ) / (∏ i : Fin n, ((k i j).factorial : ℝ))) := by
        refine Finset.prod_congr rfl fun j _ ↦ hfactor j
    _ = (∏ j : Fin d, ((N j).factorial : ℝ)) /
          (∏ j : Fin d, ∏ i : Fin n, ((k i j).factorial : ℝ)) := by
        rw [Finset.prod_div_distrib]
    _ = (∏ j : Fin d, ((N j).factorial : ℝ)) /
          (∏ i : Fin n, ∏ j : Fin d, ((k i j).factorial : ℝ)) := by
        rw [Finset.prod_comm]

private theorem prod_linear_term_eq {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (x : Fin n → ℝ) (k : Fin n → Fin d → ℕ) :
    (∏ j : Fin d, ∏ i : Fin n, (θ i j * x i) ^ k i j) =
      (∏ i : Fin n, ∏ l : Fin d, θ i l ^ k i l) *
        (∏ i : Fin n, x i ^ stationLoad k i) := by
  rw [Finset.prod_comm]
  simp only [mul_pow, Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum, stationLoad_def]

/-- Multinomial expansion of a product of powers of linear forms
$\prod_{j=1}^d (\sum_{i=1}^n \theta_{ij} x_i)^{N_j}$ over the closed queueing network state space
$\mathcal{S}$ (`7359967.tex:58, 72, 371`). -/
theorem prod_sum_mul_pow_eq_sum_stateSpace {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) (x : Fin n → ℝ) :
    (∏ j : Fin d, (∑ i : Fin n, θ i j * x i) ^ N j) =
      (∏ j : Fin d, ((N j).factorial : ℝ)) *
        ∑ k ∈ stateSpace n N,
          (∏ i : Fin n,
            ((∏ l : Fin d, θ i l ^ k i l) / (∏ j : Fin d, ((k i j).factorial : ℝ)))) *
            (∏ i : Fin n, x i ^ stationLoad k i) := by
  have hexp :
      (∏ j : Fin d, (∑ i : Fin n, θ i j * x i) ^ N j) =
        ∏ j : Fin d,
          ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) (N j),
            (Nat.multinomial Finset.univ m : ℝ) * ∏ i : Fin n, (θ i j * x i) ^ m i := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i ↦ θ i j * x i) (N j)
  rw [hexp, Finset.prod_univ_sum, stateSpace_def, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  set k : Fin n → Fin d → ℕ := (Equiv.piComm (fun (_ : Fin d) (_ : Fin n) ↦ ℕ)).toEmbedding f
  have hk : k ∈ stateSpace n N := by
    rw [stateSpace_def]
    exact Finset.mem_map_of_mem _ hf
  have hfk : ∀ j : Fin d, f j = fun i : Fin n ↦ k i j := fun _ ↦ rfl
  simp only [Finset.prod_mul_distrib, hfk]
  rw [prod_multinomial_eq_prod_factorial_div hk, prod_linear_term_eq θ x k, Finset.prod_div_distrib]
  ring

private theorem stateWeight_eq_prod_coeff_mul_prod_stationLoad_factorial {n d : ℕ}
    (θ : Matrix (Fin n) (Fin d) ℝ) (k : Fin n → Fin d → ℕ) :
    (∏ i : Fin n,
      ((∏ l : Fin d, θ i l ^ k i l) / (∏ j : Fin d, ((k i j).factorial : ℝ)))) *
      (∏ i : Fin n, ((stationLoad k i).factorial : ℝ)) =
    stateWeight θ k := by
  rw [stateWeight_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

/-- Equation (3) (`7359967.tex:72`): for $n \ge 1$ variables, the simplex integral
$J(\boldsymbol{\theta}, \boldsymbol{N})$ of a product of powers of linear forms equals the
normalizing constant $G(\boldsymbol{\theta}, \boldsymbol{N})$ of the corresponding product-form
closed queueing network up to the factorial factor $\frac{N_1! \cdots N_d!}{(N + n - 1)!}$. -/
theorem simplexIntegral_eq_normalizingConstant {n d : ℕ} [NeZero n]
    (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ) :
    simplexIntegral θ N =
      ((∏ j : Fin d, ((N j).factorial : ℝ)) / (((totalPop N + n - 1).factorial : ℝ))) *
        normalizingConstant θ N := by
  rw [simplexIntegral_def]
  simp_rw [prod_sum_mul_pow_eq_sum_stateSpace θ N]
  rw [integral_const_mul,
    MeasureTheory.integral_finsetSum _
      (fun k _ ↦ (integrableOn_unitSimplex_prod_pow (stationLoad k)).const_mul _)]
  have hsum :
      ∑ k ∈ stateSpace n N,
        ∫ x in unitSimplex n,
          (∏ i : Fin n,
            ((∏ l : Fin d, θ i l ^ k i l) / (∏ j : Fin d, ((k i j).factorial : ℝ)))) *
            (∏ i : Fin n, x i ^ stationLoad k i) ∂(simplexMeasure n) =
      ∑ k ∈ stateSpace n N,
        (1 / (((totalPop N + n - 1).factorial : ℝ))) * stateWeight θ k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_const_mul, integral_unitSimplex_prod_pow (stationLoad k),
      sum_stationLoad_eq_totalPop hk]
    rw [mul_div_assoc', stateWeight_eq_prod_coeff_mul_prod_stationLoad_factorial θ k,
      one_div_mul_eq_div]
  rw [hsum, ← Finset.mul_sum, ← normalizingConstant_def]
  ring

/-- Inverse form of Equation (3) (`7359967.tex:72`), expressing the queueing
network normalizing constant $G(\boldsymbol{\theta}, \boldsymbol{N})$ in terms of the simplex
integral $J(\boldsymbol{\theta}, \boldsymbol{N})$. -/
theorem normalizingConstant_eq_simplexIntegral {n d : ℕ} [NeZero n]
    (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ) :
    normalizingConstant θ N =
      ((((totalPop N + n - 1).factorial : ℝ)) / (∏ j : Fin d, ((N j).factorial : ℝ))) *
        simplexIntegral θ N := by
  rw [simplexIntegral_eq_normalizingConstant]
  have hN : (∏ j : Fin d, ((N j).factorial : ℝ)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero _)
  have htot : (((totalPop N + n - 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← mul_assoc, div_mul_div_comm, mul_comm (((totalPop N + n - 1).factorial : ℝ)),
    div_self (mul_ne_zero hN htot), one_mul]

/-- For $\boldsymbol{N} = \boldsymbol{0}$ and $n \ge 1$, the simplex integral
$J(\boldsymbol{\theta}, \boldsymbol{0})$ equals $\frac{1}{(n - 1)!}$. -/
@[simp]
theorem simplexIntegral_zero_right {n d : ℕ} [NeZero n] (θ : Matrix (Fin n) (Fin d) ℝ) :
    simplexIntegral θ (0 : Fin d → ℕ) = 1 / (((n - 1).factorial : ℝ)) := by
  rw [simplexIntegral_eq_normalizingConstant]
  simp

/-- For nonnegative coefficients $\theta_{ij} \ge 0$ and $n \ge 1$, the simplex integral
$J(\boldsymbol{\theta}, \boldsymbol{N})$ is nonnegative (`7359967.tex:76`). -/
theorem simplexIntegral_nonneg {n d : ℕ} [NeZero n] {θ : Matrix (Fin n) (Fin d) ℝ}
    (hθ : ∀ i j, 0 ≤ θ i j) (N : Fin d → ℕ) :
    0 ≤ simplexIntegral θ N := by
  rw [simplexIntegral_eq_normalizingConstant]
  refine mul_nonneg (div_nonneg ?_ (Nat.cast_nonneg _)) (normalizingConstant_nonneg hθ N)
  exact Finset.prod_nonneg fun j _ ↦ Nat.cast_nonneg _

/-- For strictly positive coefficients $\theta_{ij} > 0$ and $n \ge 1$, the simplex integral
$J(\boldsymbol{\theta}, \boldsymbol{N})$ is strictly positive. -/
theorem simplexIntegral_pos {n d : ℕ} [NeZero n] {θ : Matrix (Fin n) (Fin d) ℝ}
    (hθ : ∀ i j, 0 < θ i j) (N : Fin d → ℕ) :
    0 < simplexIntegral θ N := by
  rw [simplexIntegral_eq_normalizingConstant]
  refine mul_pos (div_pos ?_ ?_) (normalizingConstant_pos hθ N)
  · refine Finset.prod_pos fun j _ ↦ ?_
    exact Nat.cast_pos.mpr (Nat.factorial_pos (N j))
  · exact Nat.cast_pos.mpr (Nat.factorial_pos _)

end Papers.arxiv_1704_05867
