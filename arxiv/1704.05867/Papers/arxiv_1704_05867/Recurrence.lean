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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_1704_05867.Defs

/-!
# Recurrence Relations for Normalizing Constants (Section 2.1)

This module formalizes Section 2.1 of Giuliano Casale,
*A note on integrating products of linear forms over the unit simplex* (`arXiv:1704.05867v5`),
covering the exact recursive algorithms for the queueing-network normalizing constant
$G(\boldsymbol{\theta}, \boldsymbol{N})$:

1. **Section 2.1.1 — Convolution Algorithm (Eq. 4, `7359967.tex:85–91`)**:
   - `normalizingConstantDec`: the decremented normalizing constant
     $G(\boldsymbol{\theta}, \boldsymbol{N} - \boldsymbol{1}_j)$ with the termination rule
     $G(\cdot, \boldsymbol{N} - \boldsymbol{1}_j) = 0$ when $N_j = 0$.
   - `normalizingConstant_convolution` and `normalizingConstant_convolution_filter`:
     the multi-class Convolution Algorithm recurrence
     $G(\boldsymbol{\theta}, \boldsymbol{N}) = G(\boldsymbol{\theta} - \theta_n, \boldsymbol{N})
     + \sum_{j=1}^d \theta_{nj} G(\boldsymbol{\theta}, \boldsymbol{N} - \boldsymbol{1}_j)$.
   - `normalizingConstantOne_buzen`: Buzen's single-class ($d = 1$) convolution recurrence.

2. **Section 2.1.2 — Recurrence by Chain Algorithm (RECAL) (Eq. 5, `7359967.tex:93–99`)**:
   - `mul_normalizingConstant_eq_recal_sum` and `mul_normalizingConstant_eq_recal_sum_dec`:
     the polynomial RECAL identity
     $N_r G(\boldsymbol{\theta}, \boldsymbol{N})
     = \sum_{i=1}^n \theta_{ir}
       G(\boldsymbol{\theta} + \theta_i, \boldsymbol{N} - \boldsymbol{1}_r)$.
   - `normalizingConstant_recal` and `normalizingConstant_recal_last`:
     the RECAL recurrence (Eq. 5).

3. **Section 2.1.3 — Method of Moments (Eq. 6, `7359967.tex:101–110`)**:
   - `normalizingConstant_dupStation_sub_self` and `mom_basis_convolution_recal`:
     the joint Convolution–RECAL system on the station-duplication basis.
   - `momBasis1`, `momMatrixA1`, `momMatrixB1`, `momMatrixA1_mulVec_momBasis1`:
     the explicit $(n+1) \times (n+1)$ Method of Moments matrix recurrence for $d = 1$.
   - `mom_step_solve` and `mom_unique_of_isUnit_det`:
     the general multi-class Method of Moments linear system step and $N$-step uniqueness.
   - `normalizingConstant_dupStation_eq_of_row_eq`:
     coincidence of duplicated-station normalizing constants when two station rows coincide.
-/

public section

namespace Papers.arxiv_1704_05867

open Finset Matrix
open scoped Nat

/-! ### Section 2.1.1: Convolution Algorithm (Eq. 4, `7359967.tex:85–91`) -/

/-- The decremented normalizing constant $G(\boldsymbol{\theta}, \boldsymbol{N} - \boldsymbol{1}_j)$
incorporating the boundary termination condition
$G(\cdot, \boldsymbol{N} - \boldsymbol{1}_j) = 0$ if $N_j = 0$ (`7359967.tex:89–91`). -/
noncomputable def normalizingConstantDec {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) (j : Fin d) : ℝ :=
  if N j = 0 then 0 else normalizingConstant θ (decPop N j)

theorem normalizingConstantDec_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) (j : Fin d) :
    normalizingConstantDec θ N j =
      if N j = 0 then 0 else normalizingConstant θ (decPop N j) := by rfl

@[simp]
theorem normalizingConstantDec_of_eq_zero {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) (j : Fin d) (h : N j = 0) :
    normalizingConstantDec θ N j = 0 := by
  simp [normalizingConstantDec, h]

@[simp]
theorem normalizingConstantDec_of_pos {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) (j : Fin d) (h : 0 < N j) :
    normalizingConstantDec θ N j = normalizingConstant θ (decPop N j) := by
  simp [normalizingConstantDec, h.ne']

theorem normalizingConstantDec_of_ne_zero {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) (j : Fin d) (h : N j ≠ 0) :
    normalizingConstantDec θ N j = normalizingConstant θ (decPop N j) := by
  simp [normalizingConstantDec, h]

@[simp]
private theorem dropLastStation_row {n d : ℕ} (θ : Matrix (Fin (n + 1)) (Fin d) ℝ) (i : Fin n) :
    dropLastStation θ i = θ i.castSucc := by ext j; simp

@[simp]
private theorem dupStation_castSucc {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i l : Fin n) :
    dupStation θ i l.castSucc = θ l := by ext j; simp [dupStation_def]

@[simp]
private theorem dupStation_last {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    dupStation θ i (Fin.last n) = θ i := by ext j; simp [dupStation_def]

/-- Single-station factor $\frac{m!}{\prod_{l=1}^d m_l!} \prod_{l=1}^d \text{row}_l^{m_l}$. -/
private noncomputable def stationWeight {d : ℕ} (row : Fin d → ℝ) (m : Fin d → ℕ) : ℝ :=
  (Nat.multinomial Finset.univ m : ℝ) * ∏ l : Fin d, row l ^ m l

private theorem stateWeight_eq_prod_stationWeight {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (k : Fin n → Fin d → ℕ) :
    stateWeight θ k = ∏ i : Fin n, stationWeight (θ i) (k i) := by
  rw [stateWeight_eq_prod_multinomial]; rfl

@[simp]
private theorem stationWeight_zero {d : ℕ} (row : Fin d → ℝ) :
    stationWeight row 0 = 1 := by
  simp [stationWeight, Nat.multinomial]

private theorem sum_decPop {d : ℕ} (m : Fin d → ℕ) (j : Fin d) (hj : 0 < m j) :
    ∑ l : Fin d, decPop m j l = (∑ l : Fin d, m l) - 1 := by
  have h1 : ∑ l : Fin d, m l = m j + ∑ l ∈ Finset.univ.erase j, m l :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have h2 : ∑ l : Fin d, decPop m j l = (m j - 1) + ∑ l ∈ Finset.univ.erase j, m l := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), decPop_self]
    congr 1
    exact Finset.sum_congr rfl fun l hl ↦ decPop_of_ne m (Finset.ne_of_mem_erase hl)
  omega

private theorem prod_factorial_eq_mul_decPop {d : ℕ} (m : Fin d → ℕ) (j : Fin d) (hj : 0 < m j) :
    ∏ l : Fin d, (m l)! = m j * ∏ l : Fin d, (decPop m j l)! := by
  rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ (m l)!) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun l ↦ (decPop m j l)!) (Finset.mem_univ j),
    decPop_self, ← mul_assoc, Nat.mul_factorial_pred hj.ne']
  congr 1
  exact Finset.prod_congr rfl fun l hl ↦ by rw [decPop_of_ne m (Finset.ne_of_mem_erase hl)]

/-- Fundamental multinomial absorption identity: for $m_j > 0$,
$(\sum_l m_l) \binom{\sum_l m_l - 1}{m - 1_j} = m_j \binom{\sum_l m_l}{m}$. -/
private theorem sum_load_mul_multinomial_decPop {d : ℕ} (m : Fin d → ℕ) (j : Fin d)
    (hj : 0 < m j) :
    (∑ l : Fin d, m l) * Nat.multinomial Finset.univ (decPop m j) =
      m j * Nat.multinomial Finset.univ m := by
  have hpos : 0 < ∏ l : Fin d, (m l)! := Finset.prod_pos fun l _ ↦ Nat.factorial_pos (m l)
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  have hspec1 := Nat.multinomial_spec Finset.univ m
  have hspec2 := Nat.multinomial_spec Finset.univ (decPop m j)
  rw [sum_decPop m j hj] at hspec2
  have hsum_pos : 0 < ∑ l : Fin d, m l :=
    lt_of_lt_of_le hj (Finset.single_le_sum (fun l _ ↦ Nat.zero_le (m l)) (Finset.mem_univ j))
  calc
    (∏ l : Fin d, (m l)!) * ((∑ l : Fin d, m l) * Nat.multinomial Finset.univ (decPop m j))
      = m j * ((∑ l : Fin d, m l) *
          ((∏ l : Fin d, (decPop m j l)!) * Nat.multinomial Finset.univ (decPop m j))) := by
        rw [prod_factorial_eq_mul_decPop m j hj]; ring
    _ = m j * (∑ l : Fin d, m l)! := by rw [hspec2, Nat.mul_factorial_pred hsum_pos.ne']
    _ = (∏ l : Fin d, (m l)!) * (m j * Nat.multinomial Finset.univ m) := by rw [← hspec1]; ring

/-- Pascal's recurrence for multinomial coefficients, bundled with the $m = 0$ base case. -/
private theorem multinomial_eq_ite_add_sum_decPop {d : ℕ} (m : Fin d → ℕ) :
    Nat.multinomial Finset.univ m =
      (if m = 0 then 1 else 0) +
        ∑ j : Fin d, if 0 < m j then Nat.multinomial Finset.univ (decPop m j) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [Nat.multinomial]
  · simp only [hm, ↓reduceIte, zero_add]
    have hsum_pos : 0 < ∑ l : Fin d, m l := by
      by_contra hle
      exact hm (funext fun j ↦ (Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (not_lt.mp hle)))
        j (Finset.mem_univ j))
    apply Nat.eq_of_mul_eq_mul_left hsum_pos
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 0 < m j
    · simp only [hj, ↓reduceIte, sum_load_mul_multinomial_decPop m j hj]
    · simp [Nat.eq_zero_of_le_zero (not_lt.mp hj)]

private theorem prod_pow_eq_mul_decPop {d : ℕ} (row : Fin d → ℝ) (m : Fin d → ℕ)
    (j : Fin d) (hj : 0 < m j) :
    (∏ l : Fin d, row l ^ m l) = row j * ∏ l : Fin d, row l ^ decPop m j l := by
  rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ row l ^ m l) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun l ↦ row l ^ decPop m j l) (Finset.mem_univ j),
    decPop_self, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj]
  congr 1
  exact Finset.prod_congr rfl fun l hl ↦ by rw [decPop_of_ne m (Finset.ne_of_mem_erase hl)]

private theorem stationWeight_eq_ite_add_sum_decPop {d : ℕ} (row : Fin d → ℝ) (m : Fin d → ℕ) :
    stationWeight row m =
      (if m = 0 then 1 else 0) +
        ∑ j : Fin d, if 0 < m j then row j * stationWeight row (decPop m j) else 0 := by
  rw [stationWeight, multinomial_eq_ite_add_sum_decPop m]
  push_cast
  rw [add_mul, Finset.sum_mul]
  congr 1
  · by_cases hm : m = 0
    · subst hm; simp
    · simp [hm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 0 < m j
    · simp only [hj, ↓reduceIte, prod_pow_eq_mul_decPop row m j hj, stationWeight]; ring
    · simp [hj]

private def decLastStation {n d : ℕ} (k : Fin (n + 1) → Fin d → ℕ) (j : Fin d) :
    Fin (n + 1) → Fin d → ℕ :=
  Function.update k (Fin.last n) (decPop (k (Fin.last n)) j)

private def incLastStation {n d : ℕ} (k : Fin (n + 1) → Fin d → ℕ) (j : Fin d) :
    Fin (n + 1) → Fin d → ℕ :=
  Function.update k (Fin.last n) (Function.update (k (Fin.last n)) j (k (Fin.last n) j + 1))

private theorem stateWeight_succ_decomp {n d : ℕ} (θ : Matrix (Fin (n + 1)) (Fin d) ℝ)
    (k : Fin (n + 1) → Fin d → ℕ) :
    stateWeight θ k =
      (if k (Fin.last n) = 0 then
        stateWeight (dropLastStation θ) (fun i ↦ k i.castSucc) else 0) +
      ∑ j : Fin d, if 0 < k (Fin.last n) j then
        θ (Fin.last n) j * stateWeight θ (decLastStation k j) else 0 := by
  have hsplit : stateWeight θ k =
      stateWeight (dropLastStation θ) (fun i ↦ k i.castSucc) *
        stationWeight (θ (Fin.last n)) (k (Fin.last n)) := by
    simp [stateWeight_eq_prod_stationWeight, Fin.prod_univ_castSucc]
  rw [hsplit, stationWeight_eq_ite_add_sum_decPop (θ (Fin.last n)) (k (Fin.last n)),
    mul_add, Finset.mul_sum]
  congr 1
  · by_cases h0 : k (Fin.last n) = 0 <;> simp [h0]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 0 < k (Fin.last n) j
    · simp only [hj, ↓reduceIte]
      have hdec : stateWeight θ (decLastStation k j) =
          stateWeight (dropLastStation θ) (fun i ↦ k i.castSucc) *
            stationWeight (θ (Fin.last n)) (decPop (k (Fin.last n)) j) := by
        simp [stateWeight_eq_prod_stationWeight, Fin.prod_univ_castSucc,
          decLastStation, Fin.castSucc_ne_last]
      rw [hdec]; ring
    · simp [hj]

private theorem sum_last_eq_zero_stateWeight {n d : ℕ} (θ : Matrix (Fin (n + 1)) (Fin d) ℝ)
    (N : Fin d → ℕ) :
    (∑ k ∈ stateSpace (n + 1) N,
      if k (Fin.last n) = 0 then
        stateWeight (dropLastStation θ) (fun i ↦ k i.castSucc) else 0) =
      normalizingConstant (dropLastStation θ) N := by
  rw [← Finset.sum_filter, normalizingConstant_def]
  refine Finset.sum_bij (fun k _ i ↦ k i.castSucc) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rw [Finset.mem_filter, mem_stateSpace_iff] at hk
    rw [mem_stateSpace_iff]
    intro j
    have hj := hk.1 j
    rw [Fin.sum_univ_castSucc, hk.2, Pi.zero_apply, add_zero] at hj
    exact hj
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_filter] at hk₁ hk₂
    ext i j
    refine Fin.lastCases (by rw [hk₁.2, hk₂.2]) (fun i₀ ↦ congrFun (congrFun h i₀) j) i
  · intro k₀ hk₀
    refine ⟨Fin.lastCases 0 k₀, ?_, by ext i j; simp⟩
    rw [Finset.mem_filter, mem_stateSpace_iff]
    refine ⟨fun j ↦ ?_, by simp⟩
    rw [Fin.sum_univ_castSucc]
    simpa using (mem_stateSpace_iff.mp hk₀) j

private theorem sum_last_pos_stateWeight {n d : ℕ} (θ : Matrix (Fin (n + 1)) (Fin d) ℝ)
    (N : Fin d → ℕ) (j : Fin d) :
    (∑ k ∈ stateSpace (n + 1) N,
      if 0 < k (Fin.last n) j then
        θ (Fin.last n) j * stateWeight θ (decLastStation k j) else 0) =
      θ (Fin.last n) j * normalizingConstantDec θ N j := by
  by_cases hNj : N j = 0
  · rw [normalizingConstantDec_of_eq_zero θ N j hNj, mul_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hle : k (Fin.last n) j ≤ N j := by
      rw [← (mem_stateSpace_iff.mp hk) j]
      exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le (k i j)) (Finset.mem_univ (Fin.last n))
    simp [Nat.eq_zero_of_le_zero (hNj ▸ hle)]
  · have hpos : 0 < N j := Nat.pos_of_ne_zero hNj
    rw [normalizingConstantDec_of_pos θ N j hpos, normalizingConstant_def,
      ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ decLastStation k j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      rw [Finset.mem_filter, mem_stateSpace_iff] at hk
      rw [mem_stateSpace_iff]
      intro l
      have hl := hk.1 l
      rw [Fin.sum_univ_castSucc] at hl ⊢
      have hcast : (∑ i : Fin n, decLastStation k j i.castSucc l) =
          ∑ i : Fin n, k i.castSucc l :=
        Finset.sum_congr rfl fun i _ ↦ by simp [decLastStation, Fin.castSucc_ne_last]
      rw [hcast]
      by_cases hlj : l = j
      · subst hlj
        simp only [decLastStation, Function.update_self, decPop_self]
        have := hk.2; omega
      · simpa [decLastStation, decPop_of_ne _ hlj] using hl
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_filter] at hk₁ hk₂
      ext i l
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · have hlast := congrFun (congrFun h (Fin.last n)) l
        simp only [decLastStation, Function.update_self] at hlast
        by_cases hlj : l = j
        · subst hlj
          simp only [decPop_self] at hlast
          have := hk₁.2; have := hk₂.2; omega
        · simpa [decPop_of_ne _ hlj] using hlast
      · simpa [decLastStation, Fin.castSucc_ne_last] using congrFun (congrFun h i₀.castSucc) l
    · intro k' hk'
      refine ⟨incLastStation k' j, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_stateSpace_iff]
        refine ⟨fun l ↦ ?_, by simp [incLastStation]⟩
        have hl := (mem_stateSpace_iff.mp hk') l
        rw [Fin.sum_univ_castSucc] at hl ⊢
        have hcast : (∑ i : Fin n, incLastStation k' j i.castSucc l) =
            ∑ i : Fin n, k' i.castSucc l :=
          Finset.sum_congr rfl fun i _ ↦ by simp [incLastStation, Fin.castSucc_ne_last]
        rw [hcast]
        by_cases hlj : l = j
        · subst hlj
          simp only [incLastStation, Function.update_self]
          simp only [decPop_self] at hl; omega
        · simp only [incLastStation, Function.update_self, Function.update_of_ne hlj]
          simpa [decPop_of_ne _ hlj] using hl
      · ext i l
        refine Fin.lastCases ?_ (fun i₀ ↦ by simp [decLastStation, incLastStation,
          Fin.castSucc_ne_last]) i
        by_cases hlj : l = j
        · subst hlj; simp [decLastStation, incLastStation, decPop_def]
        · simp [decLastStation, incLastStation, decPop_def]

/-- **Convolution Algorithm Recurrence** (Eq. 4, `7359967.tex:89`,
Reiser–Kobayashi [ReiK75b]):
$$G(\boldsymbol{\theta}, \boldsymbol{N}) = G(\boldsymbol{\theta} - \theta_n, \boldsymbol{N})
  + \sum_{j=1}^d \theta_{nj} G(\boldsymbol{\theta}, \boldsymbol{N} - \boldsymbol{1}_j)$$
with the boundary convention $G(\cdot, \boldsymbol{N} - \boldsymbol{1}_j) = 0$ when $N_j = 0$. -/
theorem normalizingConstant_convolution {n d : ℕ} (θ : Matrix (Fin (n + 1)) (Fin d) ℝ)
    (N : Fin d → ℕ) :
    normalizingConstant θ N =
      normalizingConstant (dropLastStation θ) N +
        ∑ j : Fin d, θ (Fin.last n) j * normalizingConstantDec θ N j := by
  rw [normalizingConstant_def]
  have hsum :
      (∑ k ∈ stateSpace (n + 1) N, stateWeight θ k) =
        (∑ k ∈ stateSpace (n + 1) N,
          if k (Fin.last n) = 0 then
            stateWeight (dropLastStation θ) (fun i ↦ k i.castSucc) else 0) +
        ∑ j : Fin d, ∑ k ∈ stateSpace (n + 1) N,
          if 0 < k (Fin.last n) j then
            θ (Fin.last n) j * stateWeight θ (decLastStation k j) else 0 := by
    rw [← Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ stateWeight_succ_decomp θ k
  rw [hsum, sum_last_eq_zero_stateWeight]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ sum_last_pos_stateWeight θ N j

/-- Filtered form of the Convolution Algorithm recurrence (Eq. 4, `7359967.tex:89`),
summing only over classes $j$ with $N_j > 0$. -/
theorem normalizingConstant_convolution_filter {n d : ℕ} (θ : Matrix (Fin (n + 1)) (Fin d) ℝ)
    (N : Fin d → ℕ) :
    normalizingConstant θ N =
      normalizingConstant (dropLastStation θ) N +
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ 0 < N j),
          θ (Fin.last n) j * normalizingConstant θ (decPop N j) := by
  rw [normalizingConstant_convolution, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : 0 < N j
  · simp [hj]
  · simp [Nat.eq_zero_of_le_zero (not_lt.mp hj)]

/-- **Buzen's Single-Class Convolution Recurrence** (`7359967.tex:86`, Buzen [Buz73]):
for $d = 1$,
$G(\boldsymbol{\theta}, N + 1)
= G(\boldsymbol{\theta} - \theta_n, N + 1) + \theta_n G(\boldsymbol{\theta}, N)$. -/
theorem normalizingConstantOne_buzen {n : ℕ} (θ : Fin (n + 1) → ℝ) (N : ℕ) :
    normalizingConstantOne θ (N + 1) =
      normalizingConstantOne (fun i : Fin n ↦ θ i.castSucc) (N + 1) +
        θ (Fin.last n) * normalizingConstantOne θ N := by
  rw [normalizingConstantOne_def, normalizingConstant_convolution, Fin.sum_univ_one]
  have hdrop : dropLastStation (oneClassMatrix θ) =
      oneClassMatrix (fun i : Fin n ↦ θ i.castSucc) := by ext i j; simp
  have hpos : 0 < oneClassPop (N + 1) 0 := by simp
  have hdec : decPop (oneClassPop (N + 1)) 0 = oneClassPop N := by
    ext j; fin_cases j; simp
  rw [hdrop, normalizingConstantOne_def, normalizingConstantDec_of_pos _ _ 0 hpos,
    hdec, oneClassMatrix_apply, normalizingConstantOne_def]

/-! ### Section 2.1.2: Recurrence by Chain Algorithm (RECAL)
(Eq. 5, `7359967.tex:93–99`) -/

/-- The discrete box $\{a \in \mathbb{N}^d \mid \forall j, a_j \le m_j\}$ of sub-vectors of $m$. -/
private def subBox {d : ℕ} (m : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun j : Fin d ↦ Finset.range (m j + 1)

private theorem mem_subBox_iff {d : ℕ} {m a : Fin d → ℕ} :
    a ∈ subBox m ↔ ∀ j : Fin d, a j ≤ m j := by
  simp [subBox, Fintype.mem_piFinset]

@[simp]
private theorem zero_mem_subBox {d : ℕ} (m : Fin d → ℕ) :
    (0 : Fin d → ℕ) ∈ subBox m :=
  mem_subBox_iff.mpr fun j ↦ Nat.zero_le (m j)

@[simp]
private theorem subBox_zero (d : ℕ) :
    subBox (0 : Fin d → ℕ) = {0} := by
  ext a
  rw [Finset.mem_singleton, mem_subBox_iff]
  exact ⟨fun ha ↦ funext fun j ↦ Nat.eq_zero_of_le_zero (ha j),
    by rintro rfl _; exact le_rfl⟩

private theorem sum_subBox_ite_zero {d : ℕ} (m : Fin d → ℕ) :
    (∑ a ∈ subBox m,
      (if a = 0 then 1 else 0) * Nat.multinomial Finset.univ (fun l ↦ m l - a l)) =
      Nat.multinomial Finset.univ m := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro a _ ha; simp [ha]
  · intro h0; exact False.elim (h0 (zero_mem_subBox m))

private theorem sum_subBox_pos_eq_subBox_decPop {d : ℕ} (m : Fin d → ℕ) (j : Fin d) :
    (∑ a ∈ subBox m,
      (if 0 < a j then Nat.multinomial Finset.univ (decPop a j) else 0) *
        Nat.multinomial Finset.univ (fun l ↦ m l - a l)) =
      if 0 < m j then
        ∑ b ∈ subBox (decPop m j),
          Nat.multinomial Finset.univ b *
            Nat.multinomial Finset.univ (fun l ↦ decPop m j l - b l)
      else 0 := by
  by_cases hj : 0 < m j
  · simp only [hj, ↓reduceIte, ite_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun a _ ↦ decPop a j) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, mem_subBox_iff] at ha
      rw [mem_subBox_iff]
      intro l
      by_cases hlj : l = j
      · subst hlj; simp only [decPop_self]; exact Nat.sub_le_sub_right (ha.1 l) 1
      · simpa [decPop_of_ne _ hlj] using ha.1 l
    · intro a₁ ha₁ a₂ ha₂ h
      rw [Finset.mem_filter] at ha₁ ha₂
      ext l
      have hl := congrFun h l
      by_cases hlj : l = j
      · subst hlj; simp only [decPop_self] at hl; have := ha₁.2; have := ha₂.2; omega
      · simpa [decPop_of_ne _ hlj] using hl
    · intro b hb
      rw [mem_subBox_iff] at hb
      refine ⟨Function.update b j (b j + 1), ?_, ?_⟩
      · rw [Finset.mem_filter, mem_subBox_iff]
        refine ⟨fun l ↦ ?_, by simp⟩
        by_cases hlj : l = j
        · subst hlj
          have hbj := hb l
          simp only [decPop_self] at hbj
          simp only [Function.update_self]; omega
        · simpa [Function.update_of_ne hlj, decPop_of_ne _ hlj] using hb l
      · ext l
        by_cases hlj : l = j
        · subst hlj; simp
        · simp [hlj]
    · intro a ha
      rw [Finset.mem_filter, mem_subBox_iff] at ha
      congr 2
      ext l
      by_cases hlj : l = j
      · subst hlj; simp only [decPop_self]; have := ha.1 l; have := ha.2; omega
      · simp [decPop_of_ne _ hlj]
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [mem_subBox_iff] at ha
    simp [Nat.eq_zero_of_le_zero (le_trans (ha j) (not_lt.mp hj))]

/-- One-station multinomial convolution identity: splitting a station of total load
$M = \sum_j m_j$ into two identical stations multiplies the multinomial weight by $M + 1$. -/
private theorem sum_subBox_multinomial_mul {d : ℕ} (m : Fin d → ℕ) :
    (∑ a ∈ subBox m,
      Nat.multinomial Finset.univ a * Nat.multinomial Finset.univ (fun j ↦ m j - a j)) =
      ((∑ j : Fin d, m j) + 1) * Nat.multinomial Finset.univ m := by
  suffices h : ∀ (M : ℕ) (m : Fin d → ℕ), ∑ j : Fin d, m j = M →
      (∑ a ∈ subBox m,
        Nat.multinomial Finset.univ a * Nat.multinomial Finset.univ (fun j ↦ m j - a j)) =
        (M + 1) * Nat.multinomial Finset.univ m from h (∑ j : Fin d, m j) m rfl
  intro M
  induction M with
  | zero =>
    intro m hm
    have hm0 : m = 0 := funext fun j ↦ (Finset.sum_eq_zero_iff.mp hm) j (Finset.mem_univ j)
    subst hm0; simp [Nat.multinomial]
  | succ M ih =>
    intro m hm
    have hstep :
        (∑ a ∈ subBox m,
          Nat.multinomial Finset.univ a * Nat.multinomial Finset.univ (fun j ↦ m j - a j)) =
        (∑ a ∈ subBox m,
          (if a = 0 then 1 else 0) * Nat.multinomial Finset.univ (fun j ↦ m j - a j)) +
        ∑ j : Fin d, ∑ a ∈ subBox m,
          (if 0 < a j then Nat.multinomial Finset.univ (decPop a j) else 0) *
            Nat.multinomial Finset.univ (fun l ↦ m l - a l) := by
      rw [← Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_mul, ← add_mul, ← multinomial_eq_ite_add_sum_decPop a]
    rw [hstep, sum_subBox_ite_zero]
    have hcongr :
        (∑ j : Fin d, ∑ a ∈ subBox m,
          (if 0 < a j then Nat.multinomial Finset.univ (decPop a j) else 0) *
            Nat.multinomial Finset.univ (fun l ↦ m l - a l)) =
        ∑ j : Fin d,
          if 0 < m j then (M + 1) * Nat.multinomial Finset.univ (decPop m j) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_subBox_pos_eq_subBox_decPop m j]
      by_cases hj : 0 < m j
      · simp only [hj, ↓reduceIte]
        exact ih (decPop m j) (by rw [sum_decPop m j hj, hm, Nat.add_sub_cancel])
      · simp [hj]
    have hm_ne : m ≠ 0 := by rintro rfl; simp at hm
    have hpascal := multinomial_eq_ite_add_sum_decPop m
    simp only [hm_ne, ↓reduceIte, zero_add] at hpascal
    have hpull :
        (∑ j : Fin d,
          if 0 < m j then (M + 1) * Nat.multinomial Finset.univ (decPop m j) else 0) =
        (M + 1) * Nat.multinomial Finset.univ m := by
      rw [hpascal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : 0 < m j <;> simp [hj]
    rw [hcongr, hpull]; ring

private theorem mul_stationWeight_eq_sum_subBox {d : ℕ} (row : Fin d → ℝ) (m : Fin d → ℕ)
    (r : Fin d) (hr : 0 < m r) :
    (m r : ℝ) * stationWeight row m =
      row r * ∑ a ∈ subBox (decPop m r),
        stationWeight row a * stationWeight row (fun j ↦ decPop m r j - a j) := by
  have habs : m r * Nat.multinomial Finset.univ m =
      ((∑ l : Fin d, decPop m r l) + 1) * Nat.multinomial Finset.univ (decPop m r) := by
    have h1 := (sum_load_mul_multinomial_decPop m r hr).symm
    have h2 := sum_decPop m r hr
    have hpos : 0 < ∑ l : Fin d, m l :=
      lt_of_lt_of_le hr (Finset.single_le_sum (fun l _ ↦ Nat.zero_le (m l)) (Finset.mem_univ r))
    have h3 : (∑ l : Fin d, decPop m r l) + 1 = ∑ l : Fin d, m l := by omega
    rw [h3, h1]
  have hconv : (m r : ℝ) * (Nat.multinomial Finset.univ m : ℝ) =
      ∑ a ∈ subBox (decPop m r),
        (Nat.multinomial Finset.univ a : ℝ) *
          (Nat.multinomial Finset.univ (fun j ↦ decPop m r j - a j) : ℝ) := by
    exact_mod_cast habs.trans (sum_subBox_multinomial_mul (decPop m r)).symm
  rw [stationWeight, ← mul_assoc, hconv, prod_pow_eq_mul_decPop row m r hr,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [mem_subBox_iff] at ha
  have hpow_split :
      (∏ l : Fin d, row l ^ decPop m r l) =
        (∏ l : Fin d, row l ^ a l) * ∏ l : Fin d, row l ^ (decPop m r l - a l) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ ↦ by rw [← pow_add, Nat.add_sub_of_le (ha l)]
  rw [hpow_split, stationWeight, stationWeight]; ring

private def splitState {n d : ℕ} (i : Fin n) (r : Fin d)
    (k : Fin n → Fin d → ℕ) (a : Fin d → ℕ) : Fin (n + 1) → Fin d → ℕ :=
  Fin.lastCases (fun j ↦ decPop (k i) r j - a j) (Function.update k i a)

private def mergeState {n d : ℕ} (i : Fin n) (r : Fin d)
    (k' : Fin (n + 1) → Fin d → ℕ) : Fin n → Fin d → ℕ :=
  Function.update (fun l ↦ k' l.castSucc) i
    (fun j ↦ k' i.castSucc j + k' (Fin.last n) j + if j = r then 1 else 0)

private theorem mul_stateWeight_eq_sum_splitState {n d : ℕ}
    (θ : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) (r : Fin d)
    (k : Fin n → Fin d → ℕ) (hk : 0 < k i r) :
    (k i r : ℝ) * stateWeight θ k =
      ∑ a ∈ subBox (decPop (k i) r),
        θ i r * stateWeight (dupStation θ i) (splitState i r k a) := by
  rw [stateWeight_eq_prod_stationWeight,
    ← Finset.mul_prod_erase Finset.univ (fun l ↦ stationWeight (θ l) (k l)) (Finset.mem_univ i),
    ← mul_assoc, mul_stationWeight_eq_sum_subBox (θ i) (k i) r hk,
    mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hdup : stateWeight (dupStation θ i) (splitState i r k a) =
      stationWeight (θ i) a *
        stationWeight (θ i) (fun j ↦ decPop (k i) r j - a j) *
        ∏ l ∈ Finset.univ.erase i, stationWeight (θ l) (k l) := by
    rw [stateWeight_eq_prod_stationWeight, Fin.prod_univ_castSucc]
    simp only [dupStation_last, dupStation_castSucc, splitState,
      Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun l : Fin n ↦ stationWeight (θ l) (Function.update k i a l)) (Finset.mem_univ i),
      Function.update_self]
    have herase :
        (∏ l ∈ Finset.univ.erase i, stationWeight (θ l) (Function.update k i a l)) =
          ∏ l ∈ Finset.univ.erase i, stationWeight (θ l) (k l) :=
      Finset.prod_congr rfl fun l hl ↦ by simp [Finset.ne_of_mem_erase hl]
    rw [herase]; ring
  rw [hdup]

private theorem mul_normalizingConstant_dupStation_decPop {n d : ℕ}
    (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ) (r : Fin d) (hr : 0 < N r) (i : Fin n) :
    θ i r * normalizingConstant (dupStation θ i) (decPop N r) =
      ∑ k ∈ stateSpace n N, (k i r : ℝ) * stateWeight θ k := by
  have hfilter :
      (∑ k ∈ stateSpace n N, (k i r : ℝ) * stateWeight θ k) =
        ∑ k ∈ (stateSpace n N).filter (fun k ↦ 0 < k i r),
          (k i r : ℝ) * stateWeight θ k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : 0 < k i r
    · simp [hk]
    · simp [Nat.eq_zero_of_le_zero (not_lt.mp hk)]
  have hsigma :
      (∑ p ∈ ((stateSpace n N).filter (fun k ↦ 0 < k i r)).sigma
        (fun k ↦ subBox (decPop (k i) r)),
        θ i r * stateWeight (dupStation θ i) (splitState i r p.1 p.2)) =
      ∑ k ∈ (stateSpace n N).filter (fun k ↦ 0 < k i r),
        (k i r : ℝ) * stateWeight θ k := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun k hk ↦
      (mul_stateWeight_eq_sum_splitState θ i r k (Finset.mem_filter.mp hk).2).symm
  rw [hfilter, ← hsigma, normalizingConstant_def, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun p _ ↦ splitState i r p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_filter, mem_stateSpace_iff, mem_subBox_iff] at hp
    rw [mem_stateSpace_iff]
    intro j
    rw [Fin.sum_univ_castSucc]
    simp only [splitState, Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [← Finset.add_sum_erase Finset.univ (fun l ↦ Function.update p.1 i p.2 l j)
      (Finset.mem_univ i), Function.update_self]
    have herase :
        (∑ l ∈ Finset.univ.erase i, Function.update p.1 i p.2 l j) =
          ∑ l ∈ Finset.univ.erase i, p.1 l j :=
      Finset.sum_congr rfl fun l hl ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [herase]
    have hsum_p := hp.1.1 j
    rw [← Finset.add_sum_erase Finset.univ (fun l ↦ p.1 l j) (Finset.mem_univ i)] at hsum_p
    have hle := hp.2 j
    by_cases hjr : j = r
    · subst hjr; simp only [decPop_self] at hle ⊢; have := hp.1.2; omega
    · simp only [decPop_of_ne _ hjr] at hle ⊢; omega
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_sigma, Finset.mem_filter, mem_subBox_iff] at hp₁ hp₂
    have ha : p₁.2 = p₂.2 := funext fun j ↦ by
      simpa [splitState] using congrFun (congrFun h i.castSucc) j
    have hk : p₁.1 = p₂.1 := by
      ext l j
      by_cases hli : l = i
      · subst hli
        have hlast := congrFun (congrFun h (Fin.last n)) j
        simp only [splitState, Fin.lastCases_last, ha] at hlast
        have hle₁ := hp₁.2 j; have hle₂ := hp₂.2 j; rw [ha] at hle₁
        by_cases hjr : j = r
        · subst hjr
          simp only [decPop_self] at hlast hle₁ hle₂
          have := hp₁.1.2; have := hp₂.1.2; omega
        · simp only [decPop_of_ne _ hjr] at hlast hle₁ hle₂; omega
      · simpa [splitState, hli] using congrFun (congrFun h l.castSucc) j
    exact Sigma.ext hk (heq_of_eq ha)
  · intro k' hk'
    rw [mem_stateSpace_iff] at hk'
    refine ⟨⟨mergeState i r k', k' i.castSucc⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_filter, mem_stateSpace_iff, mem_subBox_iff]
      refine ⟨⟨fun j ↦ ?_, by simp [mergeState]⟩, fun j ↦ ?_⟩
      · have hj := hk' j
        rw [Fin.sum_univ_castSucc, ← Finset.add_sum_erase Finset.univ
          (fun l : Fin n ↦ k' l.castSucc j) (Finset.mem_univ i)] at hj
        rw [← Finset.add_sum_erase Finset.univ
          (fun l : Fin n ↦ mergeState i r k' l j) (Finset.mem_univ i)]
        have herase :
            (∑ l ∈ Finset.univ.erase i, mergeState i r k' l j) =
              ∑ l ∈ Finset.univ.erase i, k' l.castSucc j :=
          Finset.sum_congr rfl fun l hl ↦ by simp [mergeState, Finset.ne_of_mem_erase hl]
        rw [herase]
        simp only [mergeState, Function.update_self]
        by_cases hjr : j = r
        · subst hjr; simp only [decPop_self] at hj; simp only [↓reduceIte]; omega
        · simp only [decPop_of_ne _ hjr] at hj; simp only [hjr, ↓reduceIte]; omega
      · simp only [mergeState, Function.update_self]
        by_cases hjr : j = r
        · subst hjr; simp
        · simp [hjr]
    · ext l j
      refine Fin.lastCases ?_ (fun l₀ ↦ ?_) l
      · simp only [splitState, Fin.lastCases_last, mergeState, Function.update_self]
        by_cases hjr : j = r
        · subst hjr; simp
        · simp [hjr]
      · by_cases hli : l₀ = i
        · subst hli; simp [splitState]
        · simp [splitState, mergeState]

/-- **Polynomial RECAL Identity** (Eq. 5, `7359967.tex:97`, Conway–Georganas [ConG86]):
for any class $r$ with $N_r > 0$,
$$N_r G(\boldsymbol{\theta}, \boldsymbol{N})
  = \sum_{i=1}^n \theta_{ir} G(\boldsymbol{\theta} + \theta_i, \boldsymbol{N} - \boldsymbol{1}_r).$$
-/
theorem mul_normalizingConstant_eq_recal_sum {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) (r : Fin d) (hr : 0 < N r) :
    (N r : ℝ) * normalizingConstant θ N =
      ∑ i : Fin n, θ i r * normalizingConstant (dupStation θ i) (decPop N r) := by
  have hcongr :
      (∑ i : Fin n, θ i r * normalizingConstant (dupStation θ i) (decPop N r)) =
        ∑ i : Fin n, ∑ k ∈ stateSpace n N, (k i r : ℝ) * stateWeight θ k :=
    Finset.sum_congr rfl fun i _ ↦ mul_normalizingConstant_dupStation_decPop θ N r hr i
  rw [hcongr, Finset.sum_comm, normalizingConstant_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, (mem_stateSpace_iff.mp hk) r]

/-- Totalized polynomial RECAL identity valid for all population vectors
$\boldsymbol{N} \in \mathbb{N}^d$ (including $N_r = 0$). -/
theorem mul_normalizingConstant_eq_recal_sum_dec {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) (r : Fin d) :
    (N r : ℝ) * normalizingConstant θ N =
      ∑ i : Fin n, θ i r * normalizingConstantDec (dupStation θ i) N r := by
  by_cases hr : N r = 0
  · simp [hr]
  · have hpos : 0 < N r := Nat.pos_of_ne_zero hr
    rw [mul_normalizingConstant_eq_recal_sum θ N r hpos]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [normalizingConstantDec_of_pos _ N r hpos]

/-- **Recurrence by Chain Algorithm (RECAL)** (Eq. 5, `7359967.tex:97`,
Conway–Georganas [ConG86]): for any class $r$ with $N_r > 0$,
$$G(\boldsymbol{\theta}, \boldsymbol{N})
  = N_r^{-1} \sum_{i=1}^n \theta_{ir}
    G(\boldsymbol{\theta} + \theta_i, \boldsymbol{N} - \boldsymbol{1}_r).$$ -/
theorem normalizingConstant_recal {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) (r : Fin d) (hr : 0 < N r) :
    normalizingConstant θ N =
      (N r : ℝ)⁻¹ * ∑ i : Fin n, θ i r * normalizingConstant (dupStation θ i) (decPop N r) := by
  rw [← mul_normalizingConstant_eq_recal_sum θ N r hr,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hr.ne')]

/-- Equation (5) (Eq. 5, `7359967.tex:97`) specialized to the last class $d$. -/
theorem normalizingConstant_recal_last {n d : ℕ} (θ : Matrix (Fin n) (Fin (d + 1)) ℝ)
    (N : Fin (d + 1) → ℕ) (hr : 0 < N (Fin.last d)) :
    normalizingConstant θ N =
      (N (Fin.last d) : ℝ)⁻¹ *
        ∑ i : Fin n,
          θ i (Fin.last d) * normalizingConstant (dupStation θ i) (decPop N (Fin.last d)) :=
  normalizingConstant_recal θ N (Fin.last d) hr

/-! ### Section 2.1.3: Method of Moments (Eq. 6, `7359967.tex:101–110`) -/

/-- Applying the Convolution Algorithm recurrence (Eq. 4) to a duplicated-station
matrix $\boldsymbol{\theta} + \theta_i$ expresses the difference
$G(\boldsymbol{\theta} + \theta_i, \boldsymbol{N}) - G(\boldsymbol{\theta}, \boldsymbol{N})$
in terms of the decremented basis values
$G(\boldsymbol{\theta} + \theta_i, \boldsymbol{N} - \boldsymbol{1}_j)$ (`7359967.tex:102`). -/
theorem normalizingConstant_dupStation_sub_self {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) (i : Fin n) :
    normalizingConstant (dupStation θ i) N - normalizingConstant θ N =
      ∑ j : Fin d, θ i j * normalizingConstantDec (dupStation θ i) N j := by
  have hconv := normalizingConstant_convolution (dupStation θ i) N
  have hdrop : dropLastStation (dupStation θ i) = θ := by
    rw [dupStation_def, dropLastStation_appendStation]
  rw [hconv, hdrop, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dupStation_last]

/-- Joint Convolution–RECAL linear system on the basis
$(G(\boldsymbol{\theta}, \boldsymbol{N}),
  (G(\boldsymbol{\theta} + \theta_i, \boldsymbol{N}))_{i=1}^n)$
underlying the Method of Moments (Eq. 6, `7359967.tex:102–106`). -/
theorem mom_basis_convolution_recal {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) :
    (∀ i : Fin n,
      normalizingConstant (dupStation θ i) N - normalizingConstant θ N =
        ∑ j : Fin d, θ i j * normalizingConstantDec (dupStation θ i) N j) ∧
    (∀ r : Fin d,
      (N r : ℝ) * normalizingConstant θ N =
        ∑ i : Fin n, θ i r * normalizingConstantDec (dupStation θ i) N r) :=
  ⟨normalizingConstant_dupStation_sub_self θ N, mul_normalizingConstant_eq_recal_sum_dec θ N⟩

private theorem oneClassMatrix_snoc_eq_dupStation {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) :
    oneClassMatrix (Fin.snoc θ (θ i)) = dupStation (oneClassMatrix θ) i := by
  ext k j
  refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
  · simp
  · simp

/-- Single-class ($d = 1$) RECAL recurrence:
$(N + 1) G(\boldsymbol{\theta}, N + 1)
= \sum_{i=1}^n \theta_i G(\boldsymbol{\theta} + \theta_i, N)$. -/
theorem mul_normalizingConstantOne_eq_recal_sum {n : ℕ} (θ : Fin n → ℝ) (N : ℕ) :
    ((N + 1 : ℕ) : ℝ) * normalizingConstantOne θ (N + 1) =
      ∑ i : Fin n, θ i * normalizingConstantOne (Fin.snoc θ (θ i)) N := by
  have hpos : 0 < oneClassPop (N + 1) 0 := by simp
  have hrecal := mul_normalizingConstant_eq_recal_sum (oneClassMatrix θ) (oneClassPop (N + 1))
    0 hpos
  have hdec : decPop (oneClassPop (N + 1)) 0 = oneClassPop N := by
    ext j; fin_cases j; simp
  rw [normalizingConstantOne_def]
  simpa [hdec, normalizingConstantOne_def, oneClassMatrix_snoc_eq_dupStation] using hrecal

/-- Single-class ($d = 1$) duplicated-station Convolution identity:
$G(\boldsymbol{\theta} + \theta_i, N + 1) - G(\boldsymbol{\theta}, N + 1)
= \theta_i G(\boldsymbol{\theta} + \theta_i, N)$. -/
theorem normalizingConstantOne_snoc_sub_self {n : ℕ} (θ : Fin n → ℝ) (N : ℕ) (i : Fin n) :
    normalizingConstantOne (Fin.snoc θ (θ i)) (N + 1) - normalizingConstantOne θ (N + 1) =
      θ i * normalizingConstantOne (Fin.snoc θ (θ i)) N := by
  have hbuzen := normalizingConstantOne_buzen (Fin.snoc θ (θ i)) N
  have hinit : (fun k : Fin n ↦ (Fin.snoc θ (θ i) : Fin (n + 1) → ℝ) k.castSucc) = θ := by
    ext k; simp
  rw [hinit, Fin.snoc_last] at hbuzen
  linarith

/-- The single-class Method of Moments basis vector
$\boldsymbol{g}(N) = (G(\boldsymbol{\theta}, N),
  G(\boldsymbol{\theta} + \theta_1, N), \dots, G(\boldsymbol{\theta} + \theta_n, N))^\top
  \in \mathbb{R}^{n+1}$ (`7359967.tex:102–106`). -/
noncomputable def momBasis1 {n : ℕ} (θ : Fin n → ℝ) (N : ℕ) : Fin (n + 1) → ℝ :=
  Fin.cons (normalizingConstantOne θ N)
    (fun i : Fin n ↦ normalizingConstantOne (Fin.snoc θ (θ i)) N)

@[simp]
theorem momBasis1_zero_idx {n : ℕ} (θ : Fin n → ℝ) (N : ℕ) :
    momBasis1 θ N 0 = normalizingConstantOne θ N := by
  simp [momBasis1]

@[simp]
theorem momBasis1_succ {n : ℕ} (θ : Fin n → ℝ) (N : ℕ) (i : Fin n) :
    momBasis1 θ N i.succ = normalizingConstantOne (Fin.snoc θ (θ i)) N := by
  simp [momBasis1]

/-- At population $N = 0$, the Method of Moments basis vector $\boldsymbol{g}(0)$ is identically $1$
from the termination condition $G(\cdot, 0) = 1$ (`7359967.tex:91, 107`). -/
@[simp]
theorem momBasis1_at_zero {n : ℕ} (θ : Fin n → ℝ) (k : Fin (n + 1)) :
    momBasis1 θ 0 k = 1 := by
  have h0 : oneClassPop 0 = 0 := by ext j; simp
  refine Fin.cases ?_ ?_ k
  · simp [momBasis1, normalizingConstantOne_def, h0]
  · intro i; simp [momBasis1, normalizingConstantOne_def, h0]

/-- Left-hand $(n+1) \times (n+1)$ matrix $\boldsymbol{A}(\boldsymbol{\theta}, N)$ of the
single-class Method of Moments system (Eq. 6, `7359967.tex:105`), combining the
RECAL equation with the $\theta_j$-weighted sum of Convolution equations in row $0$ and the
scaled Convolution equations in rows $1, \dots, n$. -/
def momMatrixA1 {n : ℕ} (θ : Fin n → ℝ) (N : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Fin.cases
    (Fin.cons ((N : ℝ) - ∑ j : Fin n, θ j) θ)
    (fun i : Fin n ↦ Fin.cons (-(N : ℝ)) (fun j : Fin n ↦ if j = i then (N : ℝ) else 0)))

/-- Right-hand $(n+1) \times (n+1)$ matrix $\boldsymbol{B}(\boldsymbol{\theta}, N)$ of the
single-class Method of Moments system (Eq. 6, `7359967.tex:105`). -/
def momMatrixB1 {n : ℕ} (θ : Fin n → ℝ) (N : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Fin.cases
    (Fin.cons (0 : ℝ) (fun j : Fin n ↦ θ j * (1 + θ j)))
    (fun i : Fin n ↦ Fin.cons (0 : ℝ) (fun j : Fin n ↦ if j = i then (N : ℝ) * θ i else 0)))

/-- **Single-Class Method of Moments Matrix Recurrence** (Eq. 6, `7359967.tex:105`):
$$\boldsymbol{A}(\boldsymbol{\theta}, N + 1)\,\boldsymbol{g}(N + 1)
  = \boldsymbol{B}(\boldsymbol{\theta}, N + 1)\,\boldsymbol{g}(N).$$ -/
theorem momMatrixA1_mulVec_momBasis1 {n : ℕ} (θ : Fin n → ℝ) (N : ℕ) :
    momMatrixA1 θ (N + 1) *ᵥ momBasis1 θ (N + 1) =
      momMatrixB1 θ (N + 1) *ᵥ momBasis1 θ N := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp only [mulVec, dotProduct, Fin.sum_univ_succ, momMatrixA1, momMatrixB1,
      Matrix.of_apply, Fin.cases_zero, Fin.cons_zero, Fin.cons_succ,
      momBasis1_zero_idx, momBasis1_succ, zero_mul, zero_add]
    have hsplit :
        (((N + 1 : ℕ) : ℝ) - ∑ j : Fin n, θ j) * normalizingConstantOne θ (N + 1) +
          ∑ j : Fin n, θ j * normalizingConstantOne (Fin.snoc θ (θ j)) (N + 1) =
        ((N + 1 : ℕ) : ℝ) * normalizingConstantOne θ (N + 1) +
          ∑ j : Fin n, θ j *
            (normalizingConstantOne (Fin.snoc θ (θ j)) (N + 1) -
              normalizingConstantOne θ (N + 1)) := by
      have hsub :
          (∑ j : Fin n, θ j *
            (normalizingConstantOne (Fin.snoc θ (θ j)) (N + 1) -
              normalizingConstantOne θ (N + 1))) =
          (∑ j : Fin n, θ j * normalizingConstantOne (Fin.snoc θ (θ j)) (N + 1)) -
            (∑ j : Fin n, θ j) * normalizingConstantOne θ (N + 1) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub]; ring
    rw [hsplit, mul_normalizingConstantOne_eq_recal_sum θ N, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [normalizingConstantOne_snoc_sub_self θ N j]; ring
  · intro i
    simp only [mulVec, dotProduct, Fin.sum_univ_succ, momMatrixA1, momMatrixB1,
      Matrix.of_apply, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ,
      momBasis1_zero_idx, momBasis1_succ, zero_mul, zero_add, ite_mul]
    rw [Finset.sum_ite_eq' Finset.univ i, Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hconv := normalizingConstantOne_snoc_sub_self θ N i
    calc
      -((N + 1 : ℕ) : ℝ) * normalizingConstantOne θ (N + 1) +
          ((N + 1 : ℕ) : ℝ) * normalizingConstantOne (Fin.snoc θ (θ i)) (N + 1)
        = ((N + 1 : ℕ) : ℝ) *
            (normalizingConstantOne (Fin.snoc θ (θ i)) (N + 1) -
              normalizingConstantOne θ (N + 1)) := by ring
      _ = ((N + 1 : ℕ) : ℝ) * θ i * normalizingConstantOne (Fin.snoc θ (θ i)) N := by
        rw [hconv]; ring

/-- **General Method of Moments Linear System Step** (Eq. 6, `7359967.tex:105–107`):
whenever the coefficient matrix $\boldsymbol{A}(\boldsymbol{\theta}, \boldsymbol{N})$ is
invertible (`IsUnit (A N j).det`), the basis vector $\boldsymbol{g}(\boldsymbol{N})$ is
uniquely obtained from $\boldsymbol{g}(\boldsymbol{N} - \boldsymbol{1}_j)$ by solving the linear
system $\boldsymbol{A}(\boldsymbol{\theta}, \boldsymbol{N})\boldsymbol{g}(\boldsymbol{N})
= \boldsymbol{B}(\boldsymbol{\theta}, \boldsymbol{N})
\boldsymbol{g}(\boldsymbol{N} - \boldsymbol{1}_j)$. -/
theorem mom_step_solve {d m : ℕ}
    (A B : (Fin d → ℕ) → Fin d → Matrix (Fin m) (Fin m) ℝ)
    (g : (Fin d → ℕ) → (Fin m → ℝ))
    (N : Fin d → ℕ) (j : Fin d)
    (hrec : A N j *ᵥ g N = B N j *ᵥ g (decPop N j))
    (hA : IsUnit (A N j).det) :
    g N = ((A N j)⁻¹ * B N j) *ᵥ g (decPop N j) := by
  rw [← Matrix.mulVec_mulVec, ← hrec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul (A N j) hA, Matrix.one_mulVec]

/-- **$N$-Step Uniqueness of the Method of Moments Recursion** (`7359967.tex:105–109`):
if $\boldsymbol{A}(\boldsymbol{\theta}, \boldsymbol{N})$ is invertible at every step with
$N_j > 0$, then the basis vector family $\boldsymbol{g}(\boldsymbol{N})$ is uniquely determined
for every population vector $\boldsymbol{N} \in \mathbb{N}^d$ by the initial vector
$\boldsymbol{g}(\boldsymbol{0})$ after $N = \sum_{j=1}^d N_j$ recursion steps. -/
theorem mom_unique_of_isUnit_det {d m : ℕ}
    (A B : (Fin d → ℕ) → Fin d → Matrix (Fin m) (Fin m) ℝ)
    (g₁ g₂ : (Fin d → ℕ) → (Fin m → ℝ))
    (hrec₁ : ∀ N j, 0 < N j → A N j *ᵥ g₁ N = B N j *ᵥ g₁ (decPop N j))
    (hrec₂ : ∀ N j, 0 < N j → A N j *ᵥ g₂ N = B N j *ᵥ g₂ (decPop N j))
    (hA : ∀ N j, 0 < N j → IsUnit (A N j).det)
    (h0 : g₁ 0 = g₂ 0) :
    ∀ N : Fin d → ℕ, g₁ N = g₂ N := by
  suffices h : ∀ (M : ℕ) (N : Fin d → ℕ), totalPop N = M → g₁ N = g₂ N from
    fun N ↦ h (totalPop N) N rfl
  intro M
  induction M with
  | zero =>
    intro N hM
    rw [totalPop_def] at hM
    have hN0 : N = 0 := funext fun j ↦ (Finset.sum_eq_zero_iff.mp hM) j (Finset.mem_univ j)
    rw [hN0, h0]
  | succ M ih =>
    intro N hM
    have hex : ∃ j : Fin d, 0 < N j := by
      by_contra hall
      have hN0 : totalPop N = 0 := by
        rw [totalPop_def]
        exact Finset.sum_eq_zero fun j _ ↦
          Nat.eq_zero_of_le_zero (not_lt.mp (not_exists.mp hall j))
      omega
    rcases hex with ⟨j, hj⟩
    have htot : totalPop (decPop N j) = M := by
      have hsum := sum_decPop N j hj
      rw [← totalPop_def, ← totalPop_def, hM] at hsum
      omega
    rw [mom_step_solve A B g₁ N j (hrec₁ N j hj) (hA N j hj),
      mom_step_solve A B g₂ N j (hrec₂ N j hj) (hA N j hj),
      ih (decPop N j) htot]

/-- **Row-Coincidence Degeneracy of the Duplicated-Station Basis** (`7359967.tex:107`,
"A necessary condition for invertibility is that $\theta_{ir} \neq \theta_{jr}$"):
if two stations $i$ and $j$ have identical service-demand rows ($\theta_i = \theta_j$),
then their duplicated-station matrices $\boldsymbol{\theta} + \theta_i$ and
$\boldsymbol{\theta} + \theta_j$ and corresponding normalizing constants coincide for all
population vectors $\boldsymbol{N}$. -/
theorem dupStation_eq_of_row_eq {n d : ℕ} {θ : Matrix (Fin n) (Fin d) ℝ}
    {i j : Fin n} (h : θ i = θ j) :
    dupStation θ i = dupStation θ j := by
  rw [dupStation_def, dupStation_def, h]

theorem normalizingConstant_dupStation_eq_of_row_eq {n d : ℕ}
    {θ : Matrix (Fin n) (Fin d) ℝ} {i j : Fin n} (h : θ i = θ j) (N : Fin d → ℕ) :
    normalizingConstant (dupStation θ i) N = normalizingConstant (dupStation θ j) N := by
  rw [dupStation_eq_of_row_eq h]

theorem momBasis1_succ_eq_of_eq {n : ℕ} {θ : Fin n → ℝ} {i j : Fin n}
    (h : θ i = θ j) (N : ℕ) :
    momBasis1 θ N i.succ = momBasis1 θ N j.succ := by
  simp [momBasis1, h]

end Papers.arxiv_1704_05867
