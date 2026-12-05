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

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Definitions for Integrating Products of Linear Forms over the Unit Simplex

This module defines the core mathematical objects of Giuliano Casale,
*A note on integrating products of linear forms over the unit simplex* (`arXiv:1704.05867v5`):

## Main declarations

* `Papers.arxiv_1704_05867.stateSpace`: the closed queueing network state space
  $\mathcal{S} = \{\boldsymbol{k} \in \mathbb{N}^{n \times d} \mid
  \forall j, \sum_{i=1}^n k_{ij} = N_j\}$.
* `Papers.arxiv_1704_05867.stationLoad`: the total number of jobs $k_i = \sum_{j=1}^d k_{ij}$
  present at station $i$.
* `Papers.arxiv_1704_05867.serviceRate`: the class-$j$ processing rate
  $\mu_{ij} = \theta_{ij}^{-1} k_i^{-1}$ at station $i$.
* `Papers.arxiv_1704_05867.stateWeight`: the unnormalized product-form equilibrium weight
  $\prod_{i=1}^n \frac{k_i!}{\prod_{j=1}^d k_{ij}!} \prod_{l=1}^d \theta_{il}^{k_{il}}$.
* `Papers.arxiv_1704_05867.normalizingConstant`: the normalizing constant
  $G(\boldsymbol{\theta}, \boldsymbol{N})$ of state probabilities (Eq. 14).
* `Papers.arxiv_1704_05867.stationaryProb`: the equilibrium state probability distribution
  $\mathbb{P}(\boldsymbol{k})$ (Eq. 13).
* `Papers.arxiv_1704_05867.unitSimplex`: the unit simplex
  $\Delta = \{\boldsymbol{x} \in \mathbb{R}^n \mid x_i \ge 0, \sum_{i=1}^n x_i = 1\}$.
* `Papers.arxiv_1704_05867.simplexMeasure`: the integral Lebesgue measure $dm$ on $\Delta$.
* `Papers.arxiv_1704_05867.simplexIntegral`: the simplex integral
  $J(\boldsymbol{\theta}, \boldsymbol{N})$ of a product of powers of linear forms (Eq. 1).
* `Papers.arxiv_1704_05867.generatingFunction` and `Papers.arxiv_1704_05867.generatingSeries`:
  the rational generating function $T(z_1, \dots, z_d)$ and its formal power series expansion
  (Eq. 2).

## Source correspondence

* `7359967.tex:53–59` (Eq. 1): `unitSimplex`, `simplexMeasure`, `simplexIntegral`.
* `7359967.tex:60–64` (Eq. 2): `generatingFunction`, `generatingSeries`.
* `7359967.tex:78`: `decPop`, `dropLastStation`, `appendStation`, `dupStation`.
* `7359967.tex:126`: `oneClassMatrix`, `oneClassPop`, `normalizingConstantOne`.
* `7359967.tex:357–372` (Eqs. 13–14): `stateSpace`, `stationLoad`,
  `serviceRate`, `stateWeight`, `normalizingConstant`, `stationaryProb`,
  `sum_stationaryProb_eq_one`.
-/

public section

namespace Papers.arxiv_1704_05867

open Finset MeasureTheory
open scoped Nat ENNReal

/-! ### Closed Queueing Network State Space and Normalizing Constant (Appendix A) -/

/-- The total population $N = \sum_{j=1}^d N_j$ across all $d$ job classes (`7359967.tex:53`). -/
def totalPop {d : ℕ} (N : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, N j

theorem totalPop_def {d : ℕ} (N : Fin d → ℕ) : totalPop N = ∑ j : Fin d, N j := by rfl

@[simp]
theorem totalPop_zero (d : ℕ) : totalPop (0 : Fin d → ℕ) = 0 := by
  simp [totalPop]

/-- The total number of jobs $k_i = \sum_{j=1}^d k_{ij}$ simultaneously present at station $i$
(`7359967.tex:357`). -/
def stationLoad {n d : ℕ} (k : Fin n → Fin d → ℕ) (i : Fin n) : ℕ :=
  ∑ j : Fin d, k i j

theorem stationLoad_def {n d : ℕ} (k : Fin n → Fin d → ℕ) (i : Fin n) :
    stationLoad k i = ∑ j : Fin d, k i j := by rfl

@[simp]
theorem stationLoad_zero {n d : ℕ} (i : Fin n) :
    stationLoad (0 : Fin n → Fin d → ℕ) i = 0 := by
  simp [stationLoad]

/-- The processing rate $\mu_{ij} = \theta_{ij}^{-1} k_i^{-1}$ of a class-$j$ job at station $i$
when $k_i$ total jobs are present at station $i$ (`7359967.tex:357`). -/
noncomputable def serviceRate {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (k : Fin n → Fin d → ℕ) (i : Fin n) (j : Fin d) : ℝ :=
  (θ i j)⁻¹ * (stationLoad k i : ℝ)⁻¹

theorem serviceRate_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (k : Fin n → Fin d → ℕ) (i : Fin n) (j : Fin d) :
    serviceRate θ k i j = (θ i j)⁻¹ * (stationLoad k i : ℝ)⁻¹ := by rfl

/-- As noted in Appendix A (`7359967.tex:357`), for positive service demand $\theta_{ij} > 0$,
a larger positive number of jobs at station $i$ yields a smaller processing rate $\mu_{ij}$. -/
theorem serviceRate_le_of_stationLoad_le {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (k₁ k₂ : Fin n → Fin d → ℕ) (i : Fin n) (j : Fin d)
    (hθ : 0 < θ i j) (hk₁ : 0 < stationLoad k₁ i)
    (hle : stationLoad k₁ i ≤ stationLoad k₂ i) :
    serviceRate θ k₂ i j ≤ serviceRate θ k₁ i j := by
  rw [serviceRate_def, serviceRate_def]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hθ.le)
  exact inv_anti₀ (Nat.cast_pos.mpr hk₁) (Nat.cast_le.mpr hle)

/-- Strict monotonicity of the processing rate $\mu_{ij}$ with respect to the station population
$k_i$ (`7359967.tex:357`). -/
theorem serviceRate_lt_of_stationLoad_lt {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (k₁ k₂ : Fin n → Fin d → ℕ) (i : Fin n) (j : Fin d)
    (hθ : 0 < θ i j) (hk₁ : 0 < stationLoad k₁ i)
    (hlt : stationLoad k₁ i < stationLoad k₂ i) :
    serviceRate θ k₂ i j < serviceRate θ k₁ i j := by
  rw [serviceRate_def, serviceRate_def]
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hθ)
  exact inv_strictAnti₀ (Nat.cast_pos.mpr hk₁) (Nat.cast_lt.mpr hlt)

/-- The finite state space
$\mathcal{S} = \{\boldsymbol{k} \in \mathbb{N}^{n \times d} \mid
\forall j, \sum_{i=1}^n k_{ij} = N_j\}$
of a closed queueing network with $n$ stations and class population vector $\boldsymbol{N}$
(`7359967.tex:365–367`). -/
def stateSpace (n : ℕ) {d : ℕ} (N : Fin d → ℕ) : Finset (Fin n → Fin d → ℕ) :=
  (Fintype.piFinset fun j : Fin d ↦
    Finset.piAntidiag (Finset.univ : Finset (Fin n)) (N j)).map
    (Equiv.piComm (fun (_ : Fin d) (_ : Fin n) ↦ ℕ)).toEmbedding

theorem stateSpace_def (n : ℕ) {d : ℕ} (N : Fin d → ℕ) :
    stateSpace n N =
      (Fintype.piFinset fun j : Fin d ↦
        Finset.piAntidiag (Finset.univ : Finset (Fin n)) (N j)).map
        (Equiv.piComm (fun (_ : Fin d) (_ : Fin n) ↦ ℕ)).toEmbedding := by rfl

@[simp]
theorem mem_stateSpace_iff {n d : ℕ} {N : Fin d → ℕ} {k : Fin n → Fin d → ℕ} :
    k ∈ stateSpace n N ↔ ∀ j : Fin d, ∑ i : Fin n, k i j = N j := by
  rw [stateSpace_def, Finset.mem_map_equiv]
  simp [Fintype.mem_piFinset, Finset.mem_piAntidiag, Equiv.piComm_symm, Equiv.piComm_apply]

/-- For any state $\boldsymbol{k} \in \mathcal{S}$, the sum of station populations
$\sum_{i=1}^n k_i$ equals the total job population $N = \sum_{j=1}^d N_j$. -/
theorem sum_stationLoad_eq_totalPop {n d : ℕ} {N : Fin d → ℕ} {k : Fin n → Fin d → ℕ}
    (hk : k ∈ stateSpace n N) :
    ∑ i : Fin n, stationLoad k i = totalPop N := by
  simp only [stationLoad_def, totalPop_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (mem_stateSpace_iff.mp hk) j

@[simp]
theorem stateSpace_zero (n d : ℕ) :
    stateSpace n (0 : Fin d → ℕ) = {0} := by
  ext k
  rw [Finset.mem_singleton, mem_stateSpace_iff]
  constructor
  · intro hk
    ext i j
    have hsum := hk j
    rw [Pi.zero_apply, Finset.sum_eq_zero_iff] at hsum
    exact hsum i (Finset.mem_univ i)
  · rintro rfl j
    simp

theorem stateSpace_zero_stations_eq_empty {d : ℕ} {N : Fin d → ℕ} (hN : N ≠ 0) :
    stateSpace 0 N = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rw [mem_stateSpace_iff] at hk
  apply hN
  ext j
  simpa using (hk j).symm

/-- The unnormalized product-form equilibrium weight of a state $\boldsymbol{k}$,
$\prod_{i=1}^n \frac{k_i!}{\prod_{j=1}^d k_{ij}!} \prod_{l=1}^d \theta_{il}^{k_{il}}$
(`7359967.tex:362, 371`). -/
noncomputable def stateWeight {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (k : Fin n → Fin d → ℕ) : ℝ :=
  ∏ i : Fin n, (((stationLoad k i).factorial : ℝ) /
    (∏ j : Fin d, ((k i j).factorial : ℝ))) * ∏ l : Fin d, θ i l ^ k i l

theorem stateWeight_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (k : Fin n → Fin d → ℕ) :
    stateWeight θ k =
      ∏ i : Fin n, (((stationLoad k i).factorial : ℝ) /
        (∏ j : Fin d, ((k i j).factorial : ℝ))) * ∏ l : Fin d, θ i l ^ k i l := by rfl

/-- The factorial ratio $\frac{k_i!}{\prod_{j=1}^d k_{ij}!}$ at each station $i$ equals the
multinomial coefficient `Nat.multinomial Finset.univ (k i)`. -/
theorem factorial_div_prod_factorial_eq_multinomial {n d : ℕ}
    (k : Fin n → Fin d → ℕ) (i : Fin n) :
    ((stationLoad k i).factorial : ℝ) / (∏ j : Fin d, ((k i j).factorial : ℝ)) =
      (Nat.multinomial Finset.univ (k i) : ℝ) := by
  have hspec : (∏ j : Fin d, (k i j)!) * Nat.multinomial Finset.univ (k i) =
      (stationLoad k i)! := Nat.multinomial_spec Finset.univ (k i)
  have hpos : (∏ j : Fin d, ((k i j)! : ℝ)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero _)
  rw [div_eq_iff hpos, mul_comm, ← Nat.cast_prod, ← Nat.cast_mul, hspec]

/-- Reformulation of `stateWeight` in terms of `Nat.multinomial`. -/
theorem stateWeight_eq_prod_multinomial {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (k : Fin n → Fin d → ℕ) :
    stateWeight θ k =
      ∏ i : Fin n, (Nat.multinomial Finset.univ (k i) : ℝ) * ∏ l : Fin d, θ i l ^ k i l := by
  rw [stateWeight_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [factorial_div_prod_factorial_eq_multinomial]

@[simp]
theorem stateWeight_zero {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) :
    stateWeight θ (0 : Fin n → Fin d → ℕ) = 1 := by
  rw [stateWeight_eq_prod_multinomial]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [Nat.multinomial]

theorem stateWeight_nonneg {n d : ℕ} {θ : Matrix (Fin n) (Fin d) ℝ}
    (hθ : ∀ i j, 0 ≤ θ i j) (k : Fin n → Fin d → ℕ) :
    0 ≤ stateWeight θ k := by
  rw [stateWeight_eq_prod_multinomial]
  refine Finset.prod_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
  exact Finset.prod_nonneg fun l _ ↦ pow_nonneg (hθ i l) _

theorem stateWeight_pos {n d : ℕ} {θ : Matrix (Fin n) (Fin d) ℝ}
    (hθ : ∀ i j, 0 < θ i j) (k : Fin n → Fin d → ℕ) :
    0 < stateWeight θ k := by
  rw [stateWeight_eq_prod_multinomial]
  refine Finset.prod_pos fun i _ ↦ mul_pos ?_ ?_
  · exact Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ (k i))
  · exact Finset.prod_pos fun l _ ↦ pow_pos (hθ i l) _

/-- The normalizing constant
$G(\boldsymbol{\theta}, \boldsymbol{N}) = \sum_{\boldsymbol{k} \in \mathcal{S}}
\prod_{i=1}^n \frac{k_i!}{\prod_{j=1}^d k_{ij}!} \prod_{l=1}^d \theta_{il}^{k_{il}}$
of state probabilities for a product-form closed queueing network
(Eq. 14, `7359967.tex:371`). -/
noncomputable def normalizingConstant {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) : ℝ :=
  ∑ k ∈ stateSpace n N, stateWeight θ k

theorem normalizingConstant_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ) :
    normalizingConstant θ N = ∑ k ∈ stateSpace n N, stateWeight θ k := by rfl

/-- Termination condition $G(\cdot, \boldsymbol{0}) = 1$ (`7359967.tex:91`). -/
@[simp]
theorem normalizingConstant_zero_right {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) :
    normalizingConstant θ (0 : Fin d → ℕ) = 1 := by
  simp [normalizingConstant_def]

/-- Termination condition $G(\emptyset, \boldsymbol{N}) = 0$ for
$\boldsymbol{N} \neq \boldsymbol{0}$ (`7359967.tex:91`). -/
theorem normalizingConstant_zero_stations_of_ne_zero {d : ℕ}
    (θ : Matrix (Fin 0) (Fin d) ℝ) {N : Fin d → ℕ} (hN : N ≠ 0) :
    normalizingConstant θ N = 0 := by
  rw [normalizingConstant_def, stateSpace_zero_stations_eq_empty hN, Finset.sum_empty]

theorem normalizingConstant_nonneg {n d : ℕ} {θ : Matrix (Fin n) (Fin d) ℝ}
    (hθ : ∀ i j, 0 ≤ θ i j) (N : Fin d → ℕ) :
    0 ≤ normalizingConstant θ N :=
  Finset.sum_nonneg fun k _ ↦ stateWeight_nonneg hθ k

/-- When $n \ge 1$, the state space $\mathcal{S}(n, \boldsymbol{N})$ is nonempty (witnessed by
placing all jobs at station $0$). -/
theorem stateSpace_nonempty (n : ℕ) [NeZero n] {d : ℕ} (N : Fin d → ℕ) :
    (stateSpace n N).Nonempty := by
  refine ⟨fun i j ↦ if i = 0 then N j else 0, ?_⟩
  rw [mem_stateSpace_iff]
  intro j
  simp

/-- Under positive processing times $\theta_{ij} > 0$ and $n \ge 1$ stations, the normalizing
constant $G(\boldsymbol{\theta}, \boldsymbol{N})$ is strictly positive. -/
theorem normalizingConstant_pos {n d : ℕ} [NeZero n] {θ : Matrix (Fin n) (Fin d) ℝ}
    (hθ : ∀ i j, 0 < θ i j) (N : Fin d → ℕ) :
    0 < normalizingConstant θ N := by
  rw [normalizingConstant_def]
  exact Finset.sum_pos (fun k _ ↦ stateWeight_pos hθ k) (stateSpace_nonempty n N)

/-- The joint equilibrium stationary probability distribution
$\mathbb{P}(\boldsymbol{k}) = \frac{1}{G(\boldsymbol{\theta}, \boldsymbol{N})}
\prod_{i=1}^n \frac{k_i!}{\prod_{j=1}^d k_{ij}!} \prod_{l=1}^d \theta_{il}^{k_{il}}$
of a product-form closed queueing network (Eq. 13, `7359967.tex:362`). -/
noncomputable def stationaryProb {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) (k : Fin n → Fin d → ℕ) : ℝ :=
  (normalizingConstant θ N)⁻¹ * stateWeight θ k

theorem stationaryProb_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) (k : Fin n → Fin d → ℕ) :
    stationaryProb θ N k = (normalizingConstant θ N)⁻¹ * stateWeight θ k := by rfl

theorem stationaryProb_nonneg {n d : ℕ} {θ : Matrix (Fin n) (Fin d) ℝ}
    (hθ : ∀ i j, 0 ≤ θ i j) (N : Fin d → ℕ) (k : Fin n → Fin d → ℕ) :
    0 ≤ stationaryProb θ N k :=
  mul_nonneg (inv_nonneg.mpr (normalizingConstant_nonneg hθ N)) (stateWeight_nonneg hθ k)

/-- The stationary probabilities sum to $1$ over the state space $\mathcal{S}$ whenever
$G(\boldsymbol{\theta}, \boldsymbol{N}) \neq 0$ (`7359967.tex:368`). -/
theorem sum_stationaryProb_eq_one {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) (hG : normalizingConstant θ N ≠ 0) :
    ∑ k ∈ stateSpace n N, stationaryProb θ N k = 1 := by
  simp only [stationaryProb_def, ← Finset.mul_sum, ← normalizingConstant_def]
  exact inv_mul_cancel₀ hG

/-! ### Vector and Matrix Modifications (`7359967.tex:78`) -/

/-- The population vector $\boldsymbol{N} - \boldsymbol{1}_j$ obtained by decreasing the $j$-th
entry $N_j$ by one unit (`7359967.tex:78`). -/
def decPop {d : ℕ} (N : Fin d → ℕ) (j : Fin d) : Fin d → ℕ :=
  Function.update N j (N j - 1)

theorem decPop_def {d : ℕ} (N : Fin d → ℕ) (j : Fin d) :
    decPop N j = Function.update N j (N j - 1) := by rfl

@[simp]
theorem decPop_self {d : ℕ} (N : Fin d → ℕ) (j : Fin d) :
    decPop N j j = N j - 1 := by
  simp [decPop]

@[simp]
theorem decPop_of_ne {d : ℕ} (N : Fin d → ℕ) {j l : Fin d} (h : l ≠ j) :
    decPop N j l = N l := by
  simp [decPop, h]

/-- The matrix $\boldsymbol{\theta} - \theta_n \in \mathbb{R}^{n \times d}$ obtained from
$\boldsymbol{\theta} \in \mathbb{R}^{(n+1) \times d}$ by removing the last row
(`7359967.tex:78, 89`). -/
def dropLastStation {n d : ℕ} (θ : Matrix (Fin (n + 1)) (Fin d) ℝ) :
    Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ θ i.castSucc j

theorem dropLastStation_def {n d : ℕ} (θ : Matrix (Fin (n + 1)) (Fin d) ℝ) :
    dropLastStation θ = Matrix.of fun i j ↦ θ i.castSucc j := by rfl

@[simp]
theorem dropLastStation_apply {n d : ℕ} (θ : Matrix (Fin (n + 1)) (Fin d) ℝ)
    (i : Fin n) (j : Fin d) :
    dropLastStation θ i j = θ i.castSucc j := by rfl

/-- The matrix $\boldsymbol{\theta} + r \in \mathbb{R}^{(n+1) \times d}$ obtained by appending a
new row $r \in \mathbb{R}^d$ to $\boldsymbol{\theta} \in \mathbb{R}^{n \times d}$
(`7359967.tex:78`). -/
def appendStation {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (row : Fin d → ℝ) :
    Matrix (Fin (n + 1)) (Fin d) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (row j) (fun i₀ ↦ θ i₀ j) i

theorem appendStation_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (row : Fin d → ℝ) :
    appendStation θ row = Matrix.of fun i j ↦ Fin.lastCases (row j) (fun i₀ ↦ θ i₀ j) i := by rfl

@[simp]
theorem appendStation_castSucc {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (row : Fin d → ℝ)
    (i : Fin n) (j : Fin d) :
    appendStation θ row i.castSucc j = θ i j := by
  simp [appendStation]

@[simp]
theorem appendStation_last {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (row : Fin d → ℝ)
    (j : Fin d) :
    appendStation θ row (Fin.last n) j = row j := by
  simp [appendStation]

@[simp]
theorem dropLastStation_appendStation {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (row : Fin d → ℝ) :
    dropLastStation (appendStation θ row) = θ := by
  ext i j
  simp

@[simp]
theorem appendStation_dropLastStation {n d : ℕ} (θ : Matrix (Fin (n + 1)) (Fin d) ℝ) :
    appendStation (dropLastStation θ) (θ (Fin.last n)) = θ := by
  ext i j
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro i₀
    simp

/-- The matrix $\boldsymbol{\theta} + \theta_i \in \mathbb{R}^{(n+1) \times d}$ obtained by
appending a duplicate of the $i$-th row of $\boldsymbol{\theta}$ (`7359967.tex:78, 97`). -/
def dupStation {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    Matrix (Fin (n + 1)) (Fin d) ℝ :=
  appendStation θ (θ i)

theorem dupStation_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    dupStation θ i = appendStation θ (θ i) := by rfl

/-! ### Unit Simplex, Simplex Measure, and Simplex Integral (Section 1) -/

/-- The unit simplex
$\Delta = \{\boldsymbol{x} \in \mathbb{R}^n \mid x_i \ge 0, \sum_{i=1}^n x_i = 1\}$
(`7359967.tex:53`). -/
def unitSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  { x | (∀ i : Fin n, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1 }

theorem unitSimplex_def (n : ℕ) :
    unitSimplex n = { x | (∀ i : Fin n, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1 } := by rfl

@[simp]
theorem mem_unitSimplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitSimplex n ↔ (∀ i : Fin n, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1 :=
  Iff.rfl

/-- Inductive simplex slice map $(t, y) \mapsto (t, (1 - t) y_1, \dots, (1 - t) y_n)$
sending $[0, 1] \times \Delta_n$ onto $\Delta_{n+1}$. -/
def consSimplex {n : ℕ} (p : ℝ × (Fin n → ℝ)) : Fin (n + 1) → ℝ :=
  Fin.cons p.1 ((1 - p.1) • p.2)

theorem consSimplex_def {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    consSimplex p = Fin.cons p.1 ((1 - p.1) • p.2) := by rfl

@[simp]
theorem consSimplex_zero {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    consSimplex p 0 = p.1 := by
  simp [consSimplex]

@[simp]
theorem consSimplex_succ {n : ℕ} (p : ℝ × (Fin n → ℝ)) (i : Fin n) :
    consSimplex p i.succ = (1 - p.1) * p.2 i := by
  simp [consSimplex]

/-- The integral Lebesgue measure $dm$ on the unit simplex $\Delta \subset \mathbb{R}^n$
(`7359967.tex:53`), normalized so that $\int_\Delta 1 \, dm = \frac{1}{(n-1)!}$ for $n \ge 1$. -/
noncomputable def simplexMeasure : (n : ℕ) → Measure (Fin n → ℝ)
  | 0 => 0
  | 1 => Measure.dirac (fun _ ↦ (1 : ℝ))
  | n + 2 =>
    Measure.map consSimplex
      (((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        (fun t ↦ ENNReal.ofReal ((1 - t) ^ n))).prod (simplexMeasure (n + 1)))

@[simp]
theorem simplexMeasure_zero : simplexMeasure 0 = 0 := by rfl

@[simp]
theorem simplexMeasure_one :
    simplexMeasure 1 = Measure.dirac (fun _ ↦ (1 : ℝ)) := by rfl

theorem simplexMeasure_succ_succ (n : ℕ) :
    simplexMeasure (n + 2) =
      Measure.map consSimplex
        (((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
          (fun t ↦ ENNReal.ofReal ((1 - t) ^ n))).prod (simplexMeasure (n + 1))) := by rfl

/-- The simplex integral
$J(\boldsymbol{\theta}, \boldsymbol{N}) = \int_\Delta
\prod_{j=1}^d \left(\sum_{i=1}^n \theta_{ij} x_i\right)^{N_j} dm$
(Eq. 1, `7359967.tex:58`). -/
noncomputable def simplexIntegral {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) : ℝ :=
  ∫ x in unitSimplex n, (∏ j : Fin d, (∑ i : Fin n, θ i j * x i) ^ N j) ∂(simplexMeasure n)

theorem simplexIntegral_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ) :
    simplexIntegral θ N =
      ∫ x in unitSimplex n,
        (∏ j : Fin d, (∑ i : Fin n, θ i j * x i) ^ N j) ∂(simplexMeasure n) := by rfl

/-! ### Generating Function and Formal Power Series (Section 1, Eq. 2) -/

/-- The rational generating function
$T(z_1, \dots, z_d) = \frac{1}{\prod_{i=1}^n (1 - \sum_{j=1}^d z_j \theta_{ij})}$
(Eq. 2, `7359967.tex:63`). -/
noncomputable def generatingFunction {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin d → ℝ) : ℝ :=
  1 / ∏ i : Fin n, (1 - ∑ j : Fin d, z j * θ i j)

theorem generatingFunction_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (z : Fin d → ℝ) :
    generatingFunction θ z = 1 / ∏ i : Fin n, (1 - ∑ j : Fin d, z j * θ i j) := by rfl

/-- The linear factor $1 - \sum_{j=1}^d \theta_{ij} X_j$ for station $i$ in the multivariate
formal power series ring `MvPowerSeries (Fin d) ℝ` (`7359967.tex:63`). -/
noncomputable def stationFactor {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    MvPowerSeries (Fin d) ℝ :=
  1 - ∑ j : Fin d, MvPowerSeries.C (θ i j) * MvPowerSeries.X j

theorem stationFactor_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    stationFactor θ i =
      1 - ∑ j : Fin d, MvPowerSeries.C (θ i j) * MvPowerSeries.X j := by rfl

/-- The formal power series expansion of
$T(z_1, \dots, z_d) = \left(\prod_{i=1}^n (1 - \sum_{j=1}^d z_j \theta_{ij})\right)^{-1}$
in `MvPowerSeries (Fin d) ℝ` (Eq. 2, `7359967.tex:60–64`). -/
noncomputable def generatingSeries {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) :
    MvPowerSeries (Fin d) ℝ :=
  (∏ i : Fin n, stationFactor θ i)⁻¹

theorem generatingSeries_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) :
    generatingSeries θ = (∏ i : Fin n, stationFactor θ i)⁻¹ := by rfl

/-! ### Single-Class ($d = 1$) Specialization (Section 2.2.1) -/

/-- Single-column coefficient matrix associated with a $1$-class parameter vector
$\boldsymbol{\theta} = (\theta_1, \dots, \theta_n)$ (`7359967.tex:126`). -/
def oneClassMatrix {n : ℕ} (θ : Fin n → ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ θ i

theorem oneClassMatrix_def {n : ℕ} (θ : Fin n → ℝ) :
    oneClassMatrix θ = Matrix.of fun i _ ↦ θ i := by rfl

@[simp]
theorem oneClassMatrix_apply {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) (j : Fin 1) :
    oneClassMatrix θ i j = θ i := by rfl

/-- Single-class population vector $(N)$ (`7359967.tex:126`). -/
def oneClassPop (N : ℕ) : Fin 1 → ℕ :=
  fun _ ↦ N

theorem oneClassPop_def (N : ℕ) : oneClassPop N = fun _ ↦ N := by rfl

@[simp]
theorem oneClassPop_apply (N : ℕ) (j : Fin 1) : oneClassPop N j = N := by rfl

/-- The single-class ($d = 1$) normalizing constant $G(\boldsymbol{\theta}, N)$
(`7359967.tex:126–137`). -/
noncomputable def normalizingConstantOne {n : ℕ} (θ : Fin n → ℝ) (N : ℕ) : ℝ :=
  normalizingConstant (oneClassMatrix θ) (oneClassPop N)

theorem normalizingConstantOne_def {n : ℕ} (θ : Fin n → ℝ) (N : ℕ) :
    normalizingConstantOne θ N =
      normalizingConstant (oneClassMatrix θ) (oneClassPop N) := by rfl

/-- In the single-class case $d = 1$, the normalizing constant $G(\boldsymbol{\theta}, N)$ reduces
to the homogeneous complete symmetric polynomial
$\sum_{k_1 + \cdots + k_n = N} \prod_{i=1}^n \theta_i^{k_i}$. -/
theorem normalizingConstantOne_eq_sum_piAntidiag {n : ℕ} (θ : Fin n → ℝ) (N : ℕ) :
    normalizingConstantOne θ N =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) N, ∏ i : Fin n, θ i ^ k i := by
  rw [normalizingConstantOne_def, normalizingConstant_def, stateSpace_def, Finset.sum_map]
  refine Finset.sum_bij (fun f _ ↦ f 0) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    simpa using hf 0
  · intro f₁ _ f₂ _ h
    ext j i
    fin_cases j
    exact congrFun h i
  · intro k hk
    refine ⟨fun _ ↦ k, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro j
    fin_cases j
    simpa using hk
  · intro f _
    change stateWeight (oneClassMatrix θ) (Function.swap f) = ∏ i : Fin n, θ i ^ f 0 i
    rw [stateWeight_eq_prod_multinomial]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmult :
        Nat.multinomial (Finset.univ : Finset (Fin 1)) (Function.swap f i) = 1 := by
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
      rw [huniv, Nat.multinomial_singleton]
    rw [hmult, Nat.cast_one, one_mul, Fin.prod_univ_one, oneClassMatrix_apply]

end Papers.arxiv_1704_05867
