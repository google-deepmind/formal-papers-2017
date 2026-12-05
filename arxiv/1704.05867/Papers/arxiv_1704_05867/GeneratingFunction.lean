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

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Papers.arxiv_1704_05867.Defs

/-!
# Formal and Analytic Generating Function Expansions for Normalizing Constants

This module formalizes the generating function identities in Section 1 (Eq. 2,
`7359967.tex:60–74`) of Giuliano Casale, *A note on integrating products of linear forms over the
unit simplex* (`arXiv:1704.05867v5`):

## Main results

* `Papers.arxiv_1704_05867.constantCoeff_stationFactor`,
  `Papers.arxiv_1704_05867.isUnit_stationFactor`,
  `Papers.arxiv_1704_05867.constantCoeff_prod_stationFactor`,
  `Papers.arxiv_1704_05867.isUnit_prod_stationFactor`:
  each station factor $1 - \sum_{j=1}^d \theta_{ij} X_j$ and their product over all stations have
  constant coefficient $1$ and are units in `MvPowerSeries (Fin d) ℝ`.
* `Papers.arxiv_1704_05867.coeff_inv_stationFactor` and
  `Papers.arxiv_1704_05867.coeff_inv_stationFactor_eq_factorial_div`:
  the formal power series expansion of $(1 - \sum_{j=1}^d \theta_{ij} X_j)^{-1}$ has coefficient
  $\frac{(\sum_j s_j)!}{\prod_j s_j!} \prod_{j=1}^d \theta_{ij}^{s_j}$ at exponent $s$.
* `Papers.arxiv_1704_05867.coeff_generatingSeries_eq_normalizingConstant`:
  the coefficient of $z_1^{N_1} \cdots z_d^{N_d}$ in the formal power series expansion of
  $T(z_1, \dots, z_d) = \prod_{i=1}^n (1 - \sum_{j=1}^d z_j \theta_{ij})^{-1}$ (Eq. 2)
  equals the closed queueing network normalizing constant $G(\boldsymbol{\theta}, \boldsymbol{N})$
  (Eq. 14).
* `Papers.arxiv_1704_05867.generatingSeries_mul_last_stationFactor` and
  `Papers.arxiv_1704_05867.generatingSeries_appendStation`:
  one-step station factor identities connecting $n$-station and $(n+1)$-station generating series.
* `Papers.arxiv_1704_05867.station_geom_sum_mul`,
  `Papers.arxiv_1704_05867.station_linear_form_pow_eq_sum_piAntidiag`,
  `Papers.arxiv_1704_05867.inv_one_sub_station_linear_form_eq_tsum`,
  `Papers.arxiv_1704_05867.inv_one_sub_station_linear_form_eq_tsum_of_sum_abs_lt_one`, and
  `Papers.arxiv_1704_05867.generatingFunction_eq_prod_tsum`:
  analytic geometric and multinomial series expansions of $T(z_1, \dots, z_d)$ on the convergence
  domain $\forall i, |\sum_{j=1}^d z_j \theta_{ij}| < 1$.
-/

public section

namespace Papers.arxiv_1704_05867

open Finset
open scoped Nat

/-! ### 1. Invertibility and Power Series Expansion of Station Factors -/

/-- Each station linear factor $1 - \sum_{j=1}^d \theta_{ij} X_j$ has constant coefficient $1$. -/
@[simp]
theorem constantCoeff_stationFactor {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    MvPowerSeries.constantCoeff (stationFactor θ i) = 1 := by
  simp [stationFactor_def]

/-- Each station linear factor $1 - \sum_{j=1}^d \theta_{ij} X_j$ has non-zero constant
coefficient. -/
theorem constantCoeff_stationFactor_ne_zero {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    MvPowerSeries.constantCoeff (stationFactor θ i) ≠ 0 := by
  simp

/-- Each station linear factor $1 - \sum_{j=1}^d \theta_{ij} X_j$ is a unit in the multivariate
formal power series ring `MvPowerSeries (Fin d) ℝ`. -/
theorem isUnit_stationFactor {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    IsUnit (stationFactor θ i) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_stationFactor]
  exact isUnit_one

/-- The product $\prod_{i=1}^n (1 - \sum_{j=1}^d \theta_{ij} X_j)$ over all stations has
constant coefficient $1$. -/
theorem constantCoeff_prod_stationFactor {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) :
    MvPowerSeries.constantCoeff (∏ i : Fin n, stationFactor θ i) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun i _ ↦ constantCoeff_stationFactor θ i

/-- The product $\prod_{i=1}^n (1 - \sum_{j=1}^d \theta_{ij} X_j)$ over all stations has non-zero
constant coefficient. -/
theorem constantCoeff_prod_stationFactor_ne_zero {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) :
    MvPowerSeries.constantCoeff (∏ i : Fin n, stationFactor θ i) ≠ 0 := by
  simp

/-- The product $\prod_{i=1}^n (1 - \sum_{j=1}^d \theta_{ij} X_j)$ over all stations is a unit
in `MvPowerSeries (Fin d) ℝ`. -/
theorem isUnit_prod_stationFactor {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) :
    IsUnit (∏ i : Fin n, stationFactor θ i) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_prod_stationFactor]
  exact isUnit_one

/-- The formal power series expansion of $(1 - \sum_{j=1}^d \theta_{ij} X_j)^{-1}$ for station $i$,
whose coefficient at exponent $s \in \mathbb{N}^d$ is
$\frac{(\sum_j s_j)!}{\prod_j s_j!} \prod_{j=1}^d \theta_{ij}^{s_j}$ (`7359967.tex:63`). -/
noncomputable def stationInvSeries {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    MvPowerSeries (Fin d) ℝ :=
  fun s ↦ (Nat.multinomial Finset.univ (fun j ↦ s j) : ℝ) * ∏ j : Fin d, θ i j ^ s j

theorem stationInvSeries_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    stationInvSeries θ i =
      fun s ↦ (Nat.multinomial Finset.univ (fun j ↦ s j) : ℝ) * ∏ j : Fin d, θ i j ^ s j := by
  rfl

@[simp]
theorem coeff_stationInvSeries {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n)
    (s : Fin d →₀ ℕ) :
    MvPowerSeries.coeff s (stationInvSeries θ i) =
      (Nat.multinomial Finset.univ (fun j ↦ s j) : ℝ) * ∏ j : Fin d, θ i j ^ s j := by
  rfl

@[simp]
theorem constantCoeff_stationInvSeries {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    MvPowerSeries.constantCoeff (stationInvSeries θ i) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_stationInvSeries]
  simp [Nat.multinomial]

private theorem single_one_le_iff {d : ℕ} (s : Fin d →₀ ℕ) (j : Fin d) :
    Finsupp.single j (1 : ℕ) ≤ s ↔ 1 ≤ s j := by
  rw [Finsupp.le_def]
  refine ⟨fun h ↦ by simpa using h j, fun hj l ↦ ?_⟩
  by_cases hlj : l = j
  · subst hlj; simpa using hj
  · rw [Finsupp.single_eq_of_ne hlj]; exact Nat.zero_le _

private theorem prod_factorial_mul_multinomial_sub_single {d : ℕ} (s : Fin d →₀ ℕ) (j : Fin d) :
    (∏ l : Fin d, (s l)!) *
        (if 1 ≤ s j then
          Nat.multinomial Finset.univ (fun l ↦ (s - Finsupp.single j (1 : ℕ)) l)
        else 0) =
      s j * (∑ l : Fin d, s l - 1)! := by
  split_ifs with hj
  · have hj_ne : s j ≠ 0 := Nat.one_le_iff_ne_zero.mp hj
    have hprod :
        ∏ l : Fin d, (s l)! = s j * ∏ l : Fin d, ((s - Finsupp.single j (1 : ℕ)) l)! := by
      rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ (s l)!) (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ
          (fun l ↦ ((s - Finsupp.single j (1 : ℕ)) l)!) (Finset.mem_univ j)]
      have hsub_j : (s - Finsupp.single j (1 : ℕ)) j = s j - 1 := by simp
      have hfac_j : (s j)! = s j * ((s - Finsupp.single j (1 : ℕ)) j)! := by
        rw [hsub_j, Nat.mul_factorial_pred hj_ne]
      have hrest :
          ∏ l ∈ Finset.univ.erase j, (s l)! =
            ∏ l ∈ Finset.univ.erase j, ((s - Finsupp.single j (1 : ℕ)) l)! := by
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hl)]
      rw [hfac_j, hrest, mul_assoc]
    have hsum : ∑ l : Fin d, (s - Finsupp.single j (1 : ℕ)) l = ∑ l : Fin d, s l - 1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun l ↦ (s - Finsupp.single j (1 : ℕ)) l)
        (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (fun l ↦ s l) (Finset.mem_univ j)]
      have hsub_j : (s - Finsupp.single j (1 : ℕ)) j = s j - 1 := by simp
      have hrest :
          ∑ l ∈ Finset.univ.erase j, (s - Finsupp.single j (1 : ℕ)) l =
            ∑ l ∈ Finset.univ.erase j, s l := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hl)]
      rw [hsub_j, hrest, Nat.sub_add_comm hj]
    rw [hprod, mul_assoc,
      Nat.multinomial_spec Finset.univ (fun l ↦ (s - Finsupp.single j (1 : ℕ)) l), hsum]
  · simp [Nat.lt_one_iff.mp (not_le.mp hj)]

private theorem sum_multinomial_sub_single_eq {d : ℕ} {s : Fin d →₀ ℕ} (hs : s ≠ 0) :
    (∑ j : Fin d,
        if 1 ≤ s j then
          Nat.multinomial Finset.univ (fun l ↦ (s - Finsupp.single j (1 : ℕ)) l)
        else 0) =
      Nat.multinomial Finset.univ (fun l ↦ s l) := by
  have hsum_ne : ∑ l : Fin d, s l ≠ 0 := by
    intro hzero
    apply hs
    ext l
    rw [Finset.sum_eq_zero_iff] at hzero
    exact hzero l (Finset.mem_univ l)
  have hprod_pos : 0 < ∏ l : Fin d, (s l)! :=
    Finset.prod_pos fun l _ ↦ Nat.factorial_pos (s l)
  apply Nat.eq_of_mul_eq_mul_left hprod_pos
  rw [Finset.mul_sum]
  simp_rw [prod_factorial_mul_multinomial_sub_single]
  rw [← Finset.sum_mul, Nat.mul_factorial_pred hsum_ne,
    ← Nat.multinomial_spec Finset.univ (fun l ↦ s l)]

private theorem mul_prod_pow_sub_single {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n)
    {s : Fin d →₀ ℕ} {j : Fin d} (hj : 1 ≤ s j) :
    θ i j * (∏ l : Fin d, θ i l ^ (s - Finsupp.single j (1 : ℕ)) l) =
      ∏ l : Fin d, θ i l ^ s l := by
  rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ θ i l ^ (s - Finsupp.single j (1 : ℕ)) l)
    (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun l ↦ θ i l ^ s l) (Finset.mem_univ j)]
  have hpow : θ i j * θ i j ^ (s - Finsupp.single j (1 : ℕ)) j = θ i j ^ s j := by
    have hsub : (s - Finsupp.single j (1 : ℕ)) j = s j - 1 := by simp
    rw [hsub, ← pow_succ', Nat.sub_add_cancel hj]
  have hrest :
      ∏ l ∈ Finset.univ.erase j, θ i l ^ (s - Finsupp.single j (1 : ℕ)) l =
        ∏ l ∈ Finset.univ.erase j, θ i l ^ s l := by
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hl)]
  rw [← mul_assoc, hpow, hrest]

private theorem coeff_C_mul_X_mul_stationInvSeries {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (i : Fin n) (j : Fin d) (s : Fin d →₀ ℕ) :
    MvPowerSeries.coeff s
        (MvPowerSeries.C (θ i j) * MvPowerSeries.X j * stationInvSeries θ i) =
      ((if 1 ≤ s j then
          Nat.multinomial Finset.univ (fun l ↦ (s - Finsupp.single j (1 : ℕ)) l)
        else 0 : ℕ) : ℝ) * ∏ l : Fin d, θ i l ^ s l := by
  rw [mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.X_def,
    MvPowerSeries.coeff_monomial_mul]
  simp only [single_one_le_iff]
  split_ifs with hj
  · rw [one_mul, coeff_stationInvSeries, mul_left_comm (θ i j), mul_prod_pow_sub_single θ i hj]
  · simp

/-- Multiplying the station factor $1 - \sum_{j=1}^d \theta_{ij} X_j$ by `stationInvSeries θ i`
yields $1$ in `MvPowerSeries (Fin d) ℝ`. -/
theorem stationFactor_mul_stationInvSeries {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    stationFactor θ i * stationInvSeries θ i = 1 := by
  ext s
  rw [stationFactor_def, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum]
  simp_rw [coeff_C_mul_X_mul_stationInvSeries, ← Finset.sum_mul, ← Nat.cast_sum]
  by_cases hs : s = 0
  · subst hs; simp [MvPowerSeries.coeff_one, Nat.multinomial]
  · rw [sum_multinomial_sub_single_eq hs, coeff_stationInvSeries, sub_self,
      MvPowerSeries.coeff_one, ite_eq_right hs]

/-- Multiplying `stationInvSeries θ i` by the station factor $1 - \sum_{j=1}^d \theta_{ij} X_j$
yields $1$ in `MvPowerSeries (Fin d) ℝ`. -/
theorem stationInvSeries_mul_stationFactor {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    stationInvSeries θ i * stationFactor θ i = 1 := by
  rw [mul_comm, stationFactor_mul_stationInvSeries]

/-- The formal power series inverse of `stationFactor θ i` equals `stationInvSeries θ i`. -/
theorem inv_stationFactor_eq_stationInvSeries {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (i : Fin n) :
    (stationFactor θ i)⁻¹ = stationInvSeries θ i := by
  rw [MvPowerSeries.inv_eq_iff_mul_eq_one (constantCoeff_stationFactor_ne_zero θ i)]
  exact stationInvSeries_mul_stationFactor θ i

/-- Formal geometric/multinomial power series expansion of $(1 - \sum_{j=1}^d \theta_{ij} X_j)^{-1}$
in terms of `Nat.multinomial` (`7359967.tex:63`). -/
@[simp]
theorem coeff_inv_stationFactor {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n)
    (s : Fin d →₀ ℕ) :
    MvPowerSeries.coeff s (stationFactor θ i)⁻¹ =
      (Nat.multinomial Finset.univ (fun j ↦ s j) : ℝ) * ∏ j : Fin d, θ i j ^ s j := by
  rw [inv_stationFactor_eq_stationInvSeries, coeff_stationInvSeries]

/-- Formal geometric/multinomial power series expansion of $(1 - \sum_{j=1}^d \theta_{ij} X_j)^{-1}$
in factorial ratio form (`7359967.tex:63, 371`). -/
theorem coeff_inv_stationFactor_eq_factorial_div {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (i : Fin n) (s : Fin d →₀ ℕ) :
    MvPowerSeries.coeff s (stationFactor θ i)⁻¹ =
      ((∑ j : Fin d, s j).factorial : ℝ) / (∏ j : Fin d, ((s j).factorial : ℝ)) *
        ∏ j : Fin d, θ i j ^ s j := by
  rw [coeff_inv_stationFactor]
  congr 1
  have hspec : (∏ j : Fin d, (s j)!) * Nat.multinomial Finset.univ (fun j ↦ s j) =
      (∑ j : Fin d, s j)! := Nat.multinomial_spec Finset.univ (fun j ↦ s j)
  have hpos : (∏ j : Fin d, ((s j)! : ℝ)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero _)
  rw [eq_div_iff hpos, mul_comm, ← Nat.cast_prod, ← Nat.cast_mul, hspec]

/-! ### 2. Formal Generating Series of the Normalizing Constant (Eq. 2) -/

/-- The formal generating series $T(X_1, \dots, X_d)$ factors as the product of the inverse station
factors $\prod_{i=1}^n (1 - \sum_{j=1}^d \theta_{ij} X_j)^{-1}$. -/
theorem generatingSeries_eq_prod_inv_stationFactor {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) :
    generatingSeries θ = ∏ i : Fin n, (stationFactor θ i)⁻¹ := by
  rw [generatingSeries_def,
    MvPowerSeries.inv_eq_iff_mul_eq_one (constantCoeff_prod_stationFactor_ne_zero θ)]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  exact MvPowerSeries.inv_mul_cancel (stationFactor θ i) (constantCoeff_stationFactor_ne_zero θ i)

/-- The formal generating series $T(X_1, \dots, X_d)$ equals the product
$\prod_{i=1}^n \mathrm{stationInvSeries}(\boldsymbol{\theta}, i)$. -/
theorem generatingSeries_eq_prod_stationInvSeries {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) :
    generatingSeries θ = ∏ i : Fin n, stationInvSeries θ i := by
  rw [generatingSeries_eq_prod_inv_stationFactor]
  exact Finset.prod_congr rfl fun i _ ↦ inv_stationFactor_eq_stationInvSeries θ i

@[simp]
theorem constantCoeff_generatingSeries {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) :
    MvPowerSeries.constantCoeff (generatingSeries θ) = 1 := by
  rw [generatingSeries_def, MvPowerSeries.constantCoeff_inv, constantCoeff_prod_stationFactor,
    inv_one]

@[simp]
theorem generatingSeries_zero_stations {d : ℕ} (θ : Matrix (Fin 0) (Fin d) ℝ) :
    generatingSeries θ = 1 := by
  simp [generatingSeries_eq_prod_inv_stationFactor]

/-- Station factor of a matrix with its last station dropped. -/
@[simp]
theorem stationFactor_dropLastStation {n d : ℕ} (θ : Matrix (Fin (n + 1)) (Fin d) ℝ) (i : Fin n) :
    stationFactor (dropLastStation θ) i = stationFactor θ i.castSucc := by
  simp [stationFactor_def]

/-- Station factor of `appendStation θ row` at an existing station index `i.castSucc`. -/
@[simp]
theorem stationFactor_appendStation_castSucc {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (row : Fin d → ℝ) (i : Fin n) :
    stationFactor (appendStation θ row) i.castSucc = stationFactor θ i := by
  simp [stationFactor_def]

/-- Station factor of `appendStation θ row` at the newly appended station `Fin.last n`. -/
@[simp]
theorem stationFactor_appendStation_last {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (row : Fin d → ℝ) :
    stationFactor (appendStation θ row) (Fin.last n) =
      1 - ∑ j : Fin d, MvPowerSeries.C (row j) * MvPowerSeries.X j := by
  simp [stationFactor_def]

/-- Decomposition of the $(n+1)$-station generating series into the $n$-station generating series
and the inverse of the last station factor (`7359967.tex:63, 89`). -/
theorem generatingSeries_eq_dropLastStation_mul_inv {n d : ℕ}
    (θ : Matrix (Fin (n + 1)) (Fin d) ℝ) :
    generatingSeries θ =
      generatingSeries (dropLastStation θ) * (stationFactor θ (Fin.last n))⁻¹ := by
  rw [generatingSeries_eq_prod_inv_stationFactor, Fin.prod_univ_castSucc,
    generatingSeries_eq_prod_inv_stationFactor]
  simp

/-- Multiplying the $(n+1)$-station generating series by the last station factor
$1 - \sum_{j=1}^d \theta_{n+1,j} X_j$ recovers the $n$-station generating series for
$\boldsymbol{\theta} - \theta_{n+1}$ (`7359967.tex:63, 89`). -/
theorem generatingSeries_mul_last_stationFactor {n d : ℕ}
    (θ : Matrix (Fin (n + 1)) (Fin d) ℝ) :
    generatingSeries θ * stationFactor θ (Fin.last n) =
      generatingSeries (dropLastStation θ) := by
  rw [generatingSeries_eq_dropLastStation_mul_inv, mul_assoc,
    MvPowerSeries.inv_mul_cancel _ (constantCoeff_stationFactor_ne_zero θ (Fin.last n)), mul_one]

/-- Appending a station with service demand row `row` multiplies `generatingSeries θ` by
$(1 - \sum_{j=1}^d \mathrm{row}_j X_j)^{-1}$ (`7359967.tex:63, 78`). -/
theorem generatingSeries_appendStation {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (row : Fin d → ℝ) :
    generatingSeries (appendStation θ row) =
      generatingSeries θ *
        (1 - ∑ j : Fin d, MvPowerSeries.C (row j) * MvPowerSeries.X j)⁻¹ := by
  rw [generatingSeries_eq_dropLastStation_mul_inv (appendStation θ row),
    dropLastStation_appendStation, stationFactor_appendStation_last]

/-- Duplicating station $i$ multiplies `generatingSeries θ` by
$(1 - \sum_{j=1}^d \theta_{ij} X_j)^{-1}$ (`7359967.tex:63, 97`). -/
theorem generatingSeries_dupStation {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    generatingSeries (dupStation θ i) = generatingSeries θ * (stationFactor θ i)⁻¹ := by
  rw [dupStation_def, generatingSeries_appendStation, ← stationFactor_def]

/-- **Generating Function Theorem (Eq. 2, `7359967.tex:60–68`)**:
For any exponent $s \in \mathbb{N}^d$, the coefficient of $\prod_{j=1}^d X_j^{s_j}$ in the formal
power series `generatingSeries θ` equals the normalizing constant $G(\boldsymbol{\theta}, s)$ of
state probabilities for the corresponding product-form closed queueing network (Eq. 14). -/
theorem coeff_generatingSeries {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (s : Fin d →₀ ℕ) :
    MvPowerSeries.coeff s (generatingSeries θ) = normalizingConstant θ (fun j ↦ s j) := by
  rw [generatingSeries_eq_prod_stationInvSeries, MvPowerSeries.coeff_prod,
    normalizingConstant_def]
  refine Finset.sum_bij (fun l _ ↦ fun i j ↦ l i j) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_finsuppAntidiag] at hl
    rw [mem_stateSpace_iff]
    intro j
    have hj : (∑ i : Fin n, l i) j = s j := by rw [hl.1]
    rwa [Finset.sum_apply'] at hj
  · intro l₁ _ l₂ _ h
    ext i j
    exact congrFun (congrFun h i) j
  · intro k hk
    let l : Fin n →₀ (Fin d →₀ ℕ) :=
      Finsupp.equivFunOnFinite.symm (fun i ↦ Finsupp.equivFunOnFinite.symm (k i))
    have hl_apply : ∀ i j, l i j = k i j := fun _ _ ↦ rfl
    refine ⟨l, ?_, by ext i j; exact hl_apply i j⟩
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    ext j
    rw [Finset.sum_apply']
    exact (mem_stateSpace_iff.mp hk) j
  · intro l _
    rw [stateWeight_eq_prod_multinomial]
    rfl

/-- **Generating Function Theorem for Population Vectors (Eq. 2, `7359967.tex:60–68`)**:
The coefficient of $X_1^{N_1} \cdots X_d^{N_d}$ in `generatingSeries θ` equals the closed queueing
network normalizing constant $G(\boldsymbol{\theta}, \boldsymbol{N})$. -/
theorem coeff_generatingSeries_eq_normalizingConstant {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm N) (generatingSeries θ) =
      normalizingConstant θ N :=
  coeff_generatingSeries θ (Finsupp.equivFunOnFinite.symm N)

/-- In the single-class case $d = 1$, the $N$-th coefficient of `generatingSeries` equals
`normalizingConstantOne θ N`. -/
theorem coeff_generatingSeries_oneClass {n : ℕ} (θ : Fin n → ℝ) (N : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (oneClassPop N))
        (generatingSeries (oneClassMatrix θ)) =
      normalizingConstantOne θ N := by
  rw [coeff_generatingSeries_eq_normalizingConstant, normalizingConstantOne_def]

/-! ### 3. Analytic Generating Function Identities (`generatingFunction`, `7359967.tex:63`) -/

@[simp]
theorem generatingFunction_zero {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) :
    generatingFunction θ 0 = 1 := by
  simp [generatingFunction_def]

@[simp]
theorem generatingFunction_zero_stations {d : ℕ} (θ : Matrix (Fin 0) (Fin d) ℝ) (z : Fin d → ℝ) :
    generatingFunction θ z = 1 := by
  simp [generatingFunction_def]

/-- Appending a station with row `row` multiplies the analytic generating function
$T(z_1, \dots, z_d)$ by $(1 - \sum_{j=1}^d z_j \mathrm{row}_j)^{-1}$ (`7359967.tex:63`). -/
theorem generatingFunction_appendStation {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (row : Fin d → ℝ) (z : Fin d → ℝ) :
    generatingFunction (appendStation θ row) z =
      generatingFunction θ z * (1 - ∑ j : Fin d, z j * row j)⁻¹ := by
  simp only [generatingFunction_def, one_div, Fin.prod_univ_castSucc, appendStation_castSucc,
    appendStation_last, mul_inv_rev]
  ring

/-- Decomposition of the $(n+1)$-station analytic generating function in terms of
`dropLastStation θ` and the last station factor (`7359967.tex:63`). -/
theorem generatingFunction_eq_dropLastStation_mul_inv {n d : ℕ}
    (θ : Matrix (Fin (n + 1)) (Fin d) ℝ) (z : Fin d → ℝ) :
    generatingFunction θ z =
      generatingFunction (dropLastStation θ) z *
        (1 - ∑ j : Fin d, z j * θ (Fin.last n) j)⁻¹ := by
  conv_lhs => rw [← appendStation_dropLastStation θ]
  rw [generatingFunction_appendStation]

/-- Multiplying the $(n+1)$-station analytic generating function by the last station factor
$1 - \sum_{j=1}^d z_j \theta_{n+1,j}$ recovers `generatingFunction (dropLastStation θ) z` whenever
the last station factor is non-zero. -/
theorem generatingFunction_mul_last {n d : ℕ} (θ : Matrix (Fin (n + 1)) (Fin d) ℝ)
    (z : Fin d → ℝ) (hz : 1 - ∑ j : Fin d, z j * θ (Fin.last n) j ≠ 0) :
    generatingFunction θ z * (1 - ∑ j : Fin d, z j * θ (Fin.last n) j) =
      generatingFunction (dropLastStation θ) z := by
  rw [generatingFunction_eq_dropLastStation_mul_inv, mul_assoc, inv_mul_cancel₀ hz, mul_one]

/-- Truncated geometric series identity for the $i$-th station factor
$1 - \sum_{j=1}^d z_j \theta_{ij}$ (`7359967.tex:63`). -/
theorem station_geom_sum_mul {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (z : Fin d → ℝ)
    (i : Fin n) (M : ℕ) :
    (1 - ∑ j : Fin d, z j * θ i j) * (∑ m ∈ Finset.range M, (∑ j : Fin d, z j * θ i j) ^ m) =
      1 - (∑ j : Fin d, z j * θ i j) ^ M :=
  mul_neg_geom_sum (∑ j : Fin d, z j * θ i j) M

/-- Multinomial expansion of the $m$-th power of the station linear form
$\sum_{j=1}^d z_j \theta_{ij}$ (`7359967.tex:63`). -/
theorem station_linear_form_pow_eq_sum_piAntidiag {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin d → ℝ) (i : Fin n) (m : ℕ) :
    (∑ j : Fin d, z j * θ i j) ^ m =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) m,
        (Nat.multinomial Finset.univ k : ℝ) * ∏ j : Fin d, (z j * θ i j) ^ k j :=
  Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun j ↦ z j * θ i j) m

/-- Multinomial expansion of $(\sum_{j=1}^d z_j \theta_{ij})^m$ separating the station demand
weights from the monomials $\prod_{j=1}^d z_j^{k_j}$ (`7359967.tex:63, 371`). -/
theorem station_linear_form_pow_eq_sum_coeff_mul_monomial {n d : ℕ}
    (θ : Matrix (Fin n) (Fin d) ℝ) (z : Fin d → ℝ) (i : Fin n) (m : ℕ) :
    (∑ j : Fin d, z j * θ i j) ^ m =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) m,
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ j : Fin d, θ i j ^ k j) *
          ∏ j : Fin d, z j ^ k j := by
  rw [station_linear_form_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  ring

/-- When $|\sum_{j=1}^d z_j \theta_{ij}| < 1$, the $i$-th station factor has the convergent
geometric series expansion $(1 - \sum_{j=1}^d z_j \theta_{ij})^{-1} =
\sum_{m=0}^\infty (\sum_{j=1}^d z_j \theta_{ij})^m$ (`7359967.tex:63`). -/
theorem inv_one_sub_station_linear_form_eq_tsum {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin d → ℝ) (i : Fin n) (hz : |∑ j : Fin d, z j * θ i j| < 1) :
    (1 - ∑ j : Fin d, z j * θ i j)⁻¹ = ∑' m : ℕ, (∑ j : Fin d, z j * θ i j) ^ m :=
  (tsum_geometric_of_abs_lt_one hz).symm

/-- Under the absolute convergence condition $\sum_{j=1}^d |z_j \theta_{ij}| < 1$, the $i$-th
station factor expands as the convergent geometric series
$\sum_{m=0}^\infty (\sum_{j=1}^d z_j \theta_{ij})^m$ (`7359967.tex:63`). -/
theorem inv_one_sub_station_linear_form_eq_tsum_of_sum_abs_lt_one {n d : ℕ}
    (θ : Matrix (Fin n) (Fin d) ℝ) (z : Fin d → ℝ) (i : Fin n)
    (hz : ∑ j : Fin d, |z j * θ i j| < 1) :
    (1 - ∑ j : Fin d, z j * θ i j)⁻¹ = ∑' m : ℕ, (∑ j : Fin d, z j * θ i j) ^ m :=
  inv_one_sub_station_linear_form_eq_tsum θ z i
    (lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) hz)

/-- On the convergence domain $\forall i, |\sum_{j=1}^d z_j \theta_{ij}| < 1$, the analytic
generating function $T(z_1, \dots, z_d)$ is strictly positive (`7359967.tex:63`). -/
theorem generatingFunction_pos_of_abs_sum_lt_one {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin d → ℝ) (hz : ∀ i : Fin n, |∑ j : Fin d, z j * θ i j| < 1) :
    0 < generatingFunction θ z := by
  rw [generatingFunction_def, one_div, inv_pos]
  exact Finset.prod_pos fun i _ ↦ by linarith [(abs_lt.mp (hz i)).2]

/-- On the convergence domain $\forall i, |\sum_{j=1}^d z_j \theta_{ij}| < 1$, the analytic
generating function $T(z_1, \dots, z_d)$ is non-zero (`7359967.tex:63`). -/
theorem generatingFunction_ne_zero_of_abs_sum_lt_one {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin d → ℝ) (hz : ∀ i : Fin n, |∑ j : Fin d, z j * θ i j| < 1) :
    generatingFunction θ z ≠ 0 :=
  (generatingFunction_pos_of_abs_sum_lt_one θ z hz).ne'

/-- On the absolute convergence domain $\forall i, \sum_{j=1}^d |z_j \theta_{ij}| < 1$, the
analytic generating function $T(z_1, \dots, z_d)$ is non-zero (`7359967.tex:63`). -/
theorem generatingFunction_ne_zero_of_sum_abs_lt_one {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin d → ℝ) (hz : ∀ i : Fin n, ∑ j : Fin d, |z j * θ i j| < 1) :
    generatingFunction θ z ≠ 0 :=
  generatingFunction_ne_zero_of_abs_sum_lt_one θ z fun i ↦
    lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) (hz i)

/-- On the convergence domain $\forall i, |\sum_{j=1}^d z_j \theta_{ij}| < 1$, the analytic
generating function $T(z_1, \dots, z_d)$ equals the product over all stations of their convergent
geometric series $\prod_{i=1}^n \sum_{m=0}^\infty (\sum_{j=1}^d z_j \theta_{ij})^m$
(`7359967.tex:63`). -/
theorem generatingFunction_eq_prod_tsum {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin d → ℝ) (hz : ∀ i : Fin n, |∑ j : Fin d, z j * θ i j| < 1) :
    generatingFunction θ z =
      ∏ i : Fin n, ∑' m : ℕ, (∑ j : Fin d, z j * θ i j) ^ m := by
  rw [generatingFunction_def, one_div, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ inv_one_sub_station_linear_form_eq_tsum θ z i (hz i)

/-- The scaled Taylor coefficient
$\frac{N_1! \cdots N_d!}{(N + n - 1)!} [X_1^{N_1} \cdots X_d^{N_d}] T(X_1, \dots, X_d)$
of `generatingSeries θ` equals
$\frac{N_1! \cdots N_d!}{(N + n - 1)!} G(\boldsymbol{\theta}, \boldsymbol{N})$
(Eqs. 2–3, `7359967.tex:60–74`). -/
theorem scaled_coeff_generatingSeries_eq_scaled_normalizingConstant {n d : ℕ}
    (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ) :
    ((∏ j : Fin d, ((N j)! : ℝ)) / ((totalPop N + n - 1)! : ℝ)) *
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm N) (generatingSeries θ) =
      ((∏ j : Fin d, ((N j)! : ℝ)) / ((totalPop N + n - 1)! : ℝ)) *
        normalizingConstant θ N := by
  rw [coeff_generatingSeries_eq_normalizingConstant]

end Papers.arxiv_1704_05867
