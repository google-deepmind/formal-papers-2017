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

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_1704_05867.Defs
import Mathlib.Algebra.Polynomial.Div
import Papers.arxiv_1704_05867.Recurrence

/-!
# Explicit Single-Class ($d = 1$) Formulas for Normalizing Constants (Section 2.2.1)

This module formalizes Section 2.2.1 (Case $d = 1$, `7359967.tex:124–138`) of Giuliano Casale,
*A note on integrating products of linear forms over the unit simplex* (`arXiv:1704.05867v5`),
under standard Lean axioms:

## Main results

1. **Permutation invariance and head-drop Buzen recurrence**:
   - `Papers.arxiv_1704_05867.normalizingConstantOne_comp_equiv`: permutation invariance of the
     single-class normalizing constant $G(\boldsymbol{\theta}, N)$.
   - `Papers.arxiv_1704_05867.normalizingConstantOne_buzen_tail`: head-drop form of Buzen's
     recurrence.

2. **Divided difference and Koenigsberg formula (Eq. 7, `7359967.tex:127–132`)**:
   - `Papers.arxiv_1704_05867.dividedDifference` and
     `Papers.arxiv_1704_05867.dividedDifference_eq_sum`: recursive divided difference
     $[\theta_1, \dots, \theta_n] f$ and its symmetric Lagrange sum representation.
   - `Papers.arxiv_1704_05867.normalizingConstantOne_eq_dividedDifference`:
     $G(\boldsymbol{\theta}, N) = [\theta_1, \dots, \theta_n] x^{N+n-1}$.
   - `Papers.arxiv_1704_05867.normalizingConstantOne_eq_koenigsberg`: Koenigsberg's formula
     (Eq. 7) with denominator $\prod_{k \neq i} (\theta_i - \theta_k)$.

3. **Multiplicity expansion and Bertozzi–McKenna confluent formula
   (Eq. 8, `7359967.tex:132–137`)**:
   - `Papers.arxiv_1704_05867.expandWithMult`: canonical multiplicity-expanded parameter vector.
   - `Papers.arxiv_1704_05867.coeff_one_sub_pow_inv` and
     `Papers.arxiv_1704_05867.coeff_prod_one_sub_pow_inv_eq_normalizingConstantOne`:
     univariate power-series representation of $G(\boldsymbol{\theta}, N)$ with multiplicities.
   - `Papers.arxiv_1704_05867.bertozziMcKennaRHS`,
     `Papers.arxiv_1704_05867.normalizingConstantOne_eq_bertozziMcKenna`, and
     `Papers.arxiv_1704_05867.bertozziMcKennaRHS_all_one_eq_koenigsberg`:
     complete algebraic proof of the Bertozzi–McKenna formula Eq. (8) for arbitrary multiplicities
     and its specialization to the Koenigsberg formula when all $m_j = 1$.
-/

public section

namespace Papers.arxiv_1704_05867

open Finset
open scoped Nat

/-! ### 1. Permutation Invariance and Divided Difference (Eq. 7) -/

/-- The single-class normalizing constant $G(\boldsymbol{\theta}, N)$ is invariant under any
permutation of the station indices. -/
theorem normalizingConstantOne_comp_equiv {n : ℕ} (θ : Fin n → ℝ) (e : Fin n ≃ Fin n) (N : ℕ) :
    normalizingConstantOne (θ ∘ e) N = normalizingConstantOne θ N := by
  rw [normalizingConstantOne_eq_sum_piAntidiag, normalizingConstantOne_eq_sum_piAntidiag]
  refine Finset.sum_bij (fun k _ i ↦ k (e.symm i)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_piAntidiag] at hk ⊢
    exact ⟨(Equiv.sum_comp e.symm k).trans hk.1, fun _ _ ↦ Finset.mem_univ _⟩
  · intro k₁ _ k₂ _ h
    ext i
    simpa using congrFun h (e i)
  · intro k' hk'
    refine ⟨fun i ↦ k' (e i), ?_, by ext i; simp⟩
    rw [Finset.mem_piAntidiag] at hk' ⊢
    exact ⟨(Equiv.sum_comp e k').trans hk'.1, fun _ _ ↦ Finset.mem_univ _⟩
  · intro k _
    have hcomp := Equiv.prod_comp e.symm (fun i ↦ (θ ∘ e) i ^ k i)
    simpa [Function.comp_apply] using hcomp.symm

/-- Cyclic shift on `Fin (n + 1)` mapping `Fin.last n ↦ 0` and `i.castSucc ↦ i.succ`. -/
private def shiftLastToZero (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun := Fin.lastCases 0 Fin.succ
  invFun := Fin.cases (Fin.last n) Fin.castSucc
  left_inv i := by refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> simp
  right_inv i := by refine Fin.cases ?_ (fun i₀ ↦ ?_) i <;> simp

/-- Head-drop form of Buzen's single-class recurrence:
$G(\boldsymbol{\theta}, N + 1) = G(\mathrm{tail}(\boldsymbol{\theta}), N + 1)
+ \theta_0 G(\boldsymbol{\theta}, N)$. -/
theorem normalizingConstantOne_buzen_tail {n : ℕ} (θ : Fin (n + 1) → ℝ) (N : ℕ) :
    normalizingConstantOne θ (N + 1) =
      normalizingConstantOne (Fin.tail θ) (N + 1) + θ 0 * normalizingConstantOne θ N := by
  have h := normalizingConstantOne_buzen (θ ∘ shiftLastToZero n) N
  rw [normalizingConstantOne_comp_equiv θ (shiftLastToZero n) (N + 1),
    normalizingConstantOne_comp_equiv θ (shiftLastToZero n) N] at h
  have hlast : (θ ∘ shiftLastToZero n) (Fin.last n) = θ 0 := by
    simp [shiftLastToZero]
  have hinit : (fun i : Fin n ↦ (θ ∘ shiftLastToZero n) i.castSucc) = Fin.tail θ := by
    ext i
    simp [shiftLastToZero, Fin.tail]
  rw [hlast, hinit] at h
  exact h

/-- Recursive divided difference $[\theta_0, \dots, \theta_n] f$ on $n + 1$ nodes
(`7359967.tex:132`). -/
noncomputable def dividedDifference : {n : ℕ} → (Fin (n + 1) → ℝ) → (ℝ → ℝ) → ℝ
  | 0, θ, f => f (θ 0)
  | _ + 1, θ, f =>
      (dividedDifference (Fin.tail θ) f - dividedDifference (Fin.init θ) f) /
        (θ (Fin.last _) - θ 0)

@[simp]
theorem dividedDifference_zero (θ : Fin 1 → ℝ) (f : ℝ → ℝ) :
    dividedDifference θ f = f (θ 0) := by rfl

theorem dividedDifference_succ {n : ℕ} (θ : Fin (n + 2) → ℝ) (f : ℝ → ℝ) :
    dividedDifference θ f =
      (dividedDifference (Fin.tail θ) f - dividedDifference (Fin.init θ) f) /
        (θ (Fin.last (n + 1)) - θ 0) := by rfl

private theorem sum_tail_lagrange {n : ℕ} (θ : Fin (n + 2) → ℝ) (hθ : Function.Injective θ)
    (f : ℝ → ℝ) :
    (∑ i : Fin (n + 1),
      f (Fin.tail θ i) / ∏ k ∈ Finset.univ.erase i, (Fin.tail θ i - Fin.tail θ k)) =
    ∑ i : Fin (n + 2),
      (θ i - θ 0) * (f (θ i) / ∏ k ∈ Finset.univ.erase i, (θ i - θ k)) := by
  symm
  rw [Fin.sum_univ_succ, sub_self, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : θ i.succ - θ 0 ≠ 0 := sub_ne_zero.mpr (hθ.ne (Fin.succ_ne_zero i))
  have hprod :
      (∏ k ∈ (Finset.univ : Finset (Fin (n + 2))).erase i.succ, (θ i.succ - θ k)) =
        (θ i.succ - θ 0) *
          ∏ k ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, (θ i.succ - θ k.succ) := by
    have h0mem : (0 : Fin (n + 2)) ∈ (Finset.univ : Finset (Fin (n + 2))).erase i.succ :=
      Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ h0mem]
    congr 1
    refine (Finset.prod_bij (fun k _ ↦ k.succ) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro k hk
      rw [Finset.mem_erase, Finset.mem_erase]
      exact ⟨Fin.succ_ne_zero k, (Fin.succ_injective _).ne (Finset.ne_of_mem_erase hk),
        Finset.mem_univ _⟩
    · intro k₁ _ k₂ _ h; exact Fin.succ_injective _ h
    · intro k hk
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk.1
      exact ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ hk.2.1 (congrArg Fin.succ h), Finset.mem_univ _⟩, rfl⟩
  rw [hprod]
  simp only [Fin.tail]
  field_simp [hne]

private theorem sum_init_lagrange {n : ℕ} (θ : Fin (n + 2) → ℝ) (hθ : Function.Injective θ)
    (f : ℝ → ℝ) :
    (∑ i : Fin (n + 1),
      f (Fin.init θ i) / ∏ k ∈ Finset.univ.erase i, (Fin.init θ i - Fin.init θ k)) =
    ∑ i : Fin (n + 2),
      (θ i - θ (Fin.last (n + 1))) *
        (f (θ i) / ∏ k ∈ Finset.univ.erase i, (θ i - θ k)) := by
  symm
  rw [Fin.sum_univ_castSucc, sub_self, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : θ i.castSucc - θ (Fin.last (n + 1)) ≠ 0 :=
    sub_ne_zero.mpr (hθ.ne (Fin.castSucc_ne_last i))
  have hprod :
      (∏ k ∈ (Finset.univ : Finset (Fin (n + 2))).erase i.castSucc, (θ i.castSucc - θ k)) =
        (θ i.castSucc - θ (Fin.last (n + 1))) *
          ∏ k ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, (θ i.castSucc - θ k.castSucc) := by
    have hmem : Fin.last (n + 1) ∈ (Finset.univ : Finset (Fin (n + 2))).erase i.castSucc :=
      Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hmem]
    congr 1
    refine (Finset.prod_bij (fun k _ ↦ k.castSucc) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro k hk
      rw [Finset.mem_erase, Finset.mem_erase]
      exact ⟨Fin.castSucc_ne_last k, Fin.castSucc_injective _ |>.ne (Finset.ne_of_mem_erase hk),
        Finset.mem_univ _⟩
    · intro k₁ _ k₂ _ h; exact Fin.castSucc_injective _ h
    · intro k hk
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk.1
      exact ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ hk.2.1 (congrArg Fin.castSucc h),
        Finset.mem_univ _⟩, rfl⟩
  rw [hprod]
  simp only [Fin.init]
  field_simp [hne]

/-- Symmetric Lagrange sum formula for the divided difference on distinct nodes
(`7359967.tex:130–132`). -/
theorem dividedDifference_eq_sum {n : ℕ} (θ : Fin (n + 1) → ℝ) (hθ : Function.Injective θ)
    (f : ℝ → ℝ) :
    dividedDifference θ f =
      ∑ i : Fin (n + 1), f (θ i) / ∏ k ∈ Finset.univ.erase i, (θ i - θ k) := by
  induction n with
  | zero =>
    rw [dividedDifference_zero, Fin.sum_univ_one]
    have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
      ext k; fin_cases k; simp
    rw [herase, Finset.prod_empty, div_one]
  | succ n ih =>
    rw [dividedDifference_succ]
    have htail : Function.Injective (Fin.tail θ) := hθ.comp (Fin.succ_injective _)
    have hinit : Function.Injective (Fin.init θ) := hθ.comp (Fin.castSucc_injective _)
    rw [ih (Fin.tail θ) htail, ih (Fin.init θ) hinit,
      sum_tail_lagrange θ hθ f, sum_init_lagrange θ hθ f, ← Finset.sum_sub_distrib]
    have hsub :
        (∑ i : Fin (n + 2),
          ((θ i - θ 0) * (f (θ i) / ∏ k ∈ Finset.univ.erase i, (θ i - θ k)) -
            (θ i - θ (Fin.last (n + 1))) *
              (f (θ i) / ∏ k ∈ Finset.univ.erase i, (θ i - θ k)))) =
        (θ (Fin.last (n + 1)) - θ 0) *
          ∑ i : Fin (n + 2), f (θ i) / ∏ k ∈ Finset.univ.erase i, (θ i - θ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hne : θ (Fin.last (n + 1)) - θ 0 ≠ 0 :=
      sub_ne_zero.mpr (hθ.ne (Fin.last_pos.ne'))
    rw [hsub, mul_div_cancel_left₀ _ hne]

/-- The single-class normalizing constant equals the divided difference of $x^{N + n}$ on the
nodes $\theta_0, \dots, \theta_n$ (`7359967.tex:132`). -/
theorem normalizingConstantOne_eq_dividedDifference {n : ℕ} (θ : Fin (n + 1) → ℝ)
    (hθ : Function.Injective θ) (N : ℕ) :
    normalizingConstantOne θ N = dividedDifference θ (fun x ↦ x ^ (N + n)) := by
  induction n generalizing N with
  | zero =>
    simp only [dividedDifference_zero, Nat.add_zero]
    rw [normalizingConstantOne_eq_sum_piAntidiag]
    have hpi :
        Finset.piAntidiag (Finset.univ : Finset (Fin 1)) N = {fun _ ↦ N} := by
      ext k
      rw [Finset.mem_piAntidiag, Finset.mem_singleton]
      constructor
      · intro hk
        ext i; fin_cases i
        simpa using hk.1
      · rintro rfl
        simp
    rw [hpi, Finset.sum_singleton, Fin.prod_univ_one]
  | succ n ih =>
    rw [dividedDifference_succ]
    have htail : Function.Injective (Fin.tail θ) := hθ.comp (Fin.succ_injective _)
    have hinit : Function.Injective (Fin.init θ) := hθ.comp (Fin.castSucc_injective _)
    have hexp : N + (n + 1) = (N + 1) + n := by omega
    rw [hexp, ← ih (Fin.tail θ) htail (N + 1), ← ih (Fin.init θ) hinit (N + 1)]
    have h1 := normalizingConstantOne_buzen θ N
    have h2 := normalizingConstantOne_buzen_tail θ N
    have hdiff :
        normalizingConstantOne (Fin.tail θ) (N + 1) -
          normalizingConstantOne (Fin.init θ) (N + 1) =
        (θ (Fin.last (n + 1)) - θ 0) * normalizingConstantOne θ N := by
      have hinit_eq : (fun i : Fin (n + 1) ↦ θ i.castSucc) = Fin.init θ := rfl
      rw [hinit_eq] at h1
      linarith
    have hne : θ (Fin.last (n + 1)) - θ 0 ≠ 0 :=
      sub_ne_zero.mpr (hθ.ne (Fin.last_pos.ne'))
    rw [hdiff, mul_div_cancel_left₀ _ hne]

/-- **Koenigsberg Formula** (Eq. 7, `7359967.tex:127–132`, Koenigsberg [Koe58]):
for $n \ge 1$ distinct single-class coefficients $\theta_1, \dots, \theta_n$,
$$G(\boldsymbol{\theta}, N) = \sum_{i=1}^n \frac{\theta_i^{N+n-1}}{\prod_{k \neq i}
(\theta_i - \theta_k)}.$$ -/
theorem normalizingConstantOne_eq_koenigsberg {n : ℕ} [NeZero n] (θ : Fin n → ℝ)
    (hθ : Function.Injective θ) (N : ℕ) :
    normalizingConstantOne θ N =
      ∑ i : Fin n, θ i ^ (N + n - 1) / ∏ k ∈ Finset.univ.erase i, (θ i - θ k) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    have hsub : N + (m + 1) - 1 = N + m := by omega
    rw [normalizingConstantOne_eq_dividedDifference θ hθ N, dividedDifference_eq_sum θ hθ]
    simp only [hsub]

/-! ### 2. Multiplicity Expansion and Univariate Power Series -/

/-- Canonical multiplicity-expanded vector of length $\sum_{j=1}^{n'} m_j$ repeating each
$\theta_j$ exactly $m_j$ times (`7359967.tex:137`). -/
noncomputable def expandWithMult {n' : ℕ} (θ : Fin n' → ℝ) (m : Fin n' → ℕ) :
    Fin (∑ j : Fin n', m j) → ℝ :=
  fun i ↦
    θ ((Fintype.equivFinOfCardEq
      (by rw [Fintype.card_sigma]; simp : Fintype.card (Σ j : Fin n', Fin (m j)) =
        ∑ j : Fin n', m j)).symm i).1

/-- Every entry of `expandWithMult θ m` equals `θ j` for some `j`. -/
theorem expandWithMult_mem {n' : ℕ} (θ : Fin n' → ℝ) (m : Fin n' → ℕ)
    (i : Fin (∑ j : Fin n', m j)) :
    ∃ j : Fin n', expandWithMult θ m i = θ j :=
  ⟨_, rfl⟩

/-- When `θ` is injective, the fiber of `expandWithMult θ m` over `θ j` has cardinality `m j`. -/
theorem expandWithMult_card_filter {n' : ℕ} (θ : Fin n' → ℝ) (hθ : Function.Injective θ)
    (m : Fin n' → ℕ) (j : Fin n') :
    (Finset.univ.filter fun i ↦ expandWithMult θ m i = θ j).card = m j := by
  let e : (Σ l : Fin n', Fin (m l)) ≃ Fin (∑ l : Fin n', m l) :=
    Fintype.equivFinOfCardEq
      (by rw [Fintype.card_sigma]; simp : Fintype.card (Σ l : Fin n', Fin (m l)) =
        ∑ l : Fin n', m l)
  change (Finset.univ.filter fun i ↦ θ (e.symm i).1 = θ j).card = m j
  rw [← Fintype.card_fin (m j)]
  refine (Finset.card_bij (fun (k : Fin (m j)) _ ↦ e ⟨j, k⟩) ?_ ?_ ?_).symm
  · intro k _; simp [Finset.mem_filter]
  · intro k₁ _ k₂ _ h
    have h' := e.injective h
    exact eq_of_heq (Sigma.mk.inj h').2
  · intro i hi
    have h1 : (e.symm i).1 = j := hθ (Finset.mem_filter.mp hi).2
    cases hpair : e.symm i with
    | mk l k =>
      rw [hpair] at h1
      subst h1
      refine ⟨k, Finset.mem_univ k, ?_⟩
      rw [← hpair, e.apply_symm_apply]

/-- Auxiliary power series $\sum_{N=0}^\infty \binom{N + m}{m} a^N X^N$. -/
private noncomputable def negBinomSeries (a : ℝ) (m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun N ↦ (Nat.choose (N + m) m : ℝ) * a ^ N

private theorem one_sub_C_mul_X_mul_negBinomSeries_zero (a : ℝ) :
    (1 - PowerSeries.C a * PowerSeries.X) * negBinomSeries a 0 = 1 := by
  ext N
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  cases N with
  | zero =>
    simp [negBinomSeries, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ N =>
    simp [negBinomSeries, PowerSeries.coeff_succ_X_mul, pow_succ']

private theorem one_sub_C_mul_X_mul_negBinomSeries_succ (a : ℝ) (m : ℕ) :
    (1 - PowerSeries.C a * PowerSeries.X) * negBinomSeries a (m + 1) =
      negBinomSeries a m := by
  ext N
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  cases N with
  | zero =>
    simp [negBinomSeries, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ N =>
    simp only [PowerSeries.coeff_succ_X_mul, negBinomSeries, PowerSeries.coeff_mk]
    have hpascal :
        Nat.choose (N + 1 + (m + 1)) (m + 1) =
          Nat.choose (N + (m + 1)) m + Nat.choose (N + (m + 1)) (m + 1) := by
      have h1 : N + 1 + (m + 1) = (N + (m + 1)) + 1 := by omega
      rw [h1, Nat.choose_succ_succ]
    have hcast :
        (Nat.choose (N + 1 + (m + 1)) (m + 1) : ℝ) - (Nat.choose (N + (m + 1)) (m + 1) : ℝ) =
          (Nat.choose (N + 1 + m) m : ℝ) := by
      have h2 : N + (m + 1) = N + 1 + m := by omega
      rw [hpascal, h2]; push_cast; ring
    calc
      (Nat.choose (N + 1 + (m + 1)) (m + 1) : ℝ) * a ^ (N + 1) -
          a * ((Nat.choose (N + (m + 1)) (m + 1) : ℝ) * a ^ N)
        = ((Nat.choose (N + 1 + (m + 1)) (m + 1) : ℝ) -
            (Nat.choose (N + (m + 1)) (m + 1) : ℝ)) * a ^ (N + 1) := by
          rw [pow_succ']; ring
      _ = (Nat.choose (N + 1 + m) m : ℝ) * a ^ (N + 1) := by rw [hcast]

private theorem one_sub_C_mul_X_pow_mul_negBinomSeries (a : ℝ) (m : ℕ) :
    (1 - PowerSeries.C a * PowerSeries.X) ^ (m + 1) * negBinomSeries a m = 1 := by
  induction m with
  | zero =>
    simpa using one_sub_C_mul_X_mul_negBinomSeries_zero a
  | succ m ih =>
    rw [pow_succ, mul_assoc, one_sub_C_mul_X_mul_negBinomSeries_succ, ih]

/-- Negative binomial power-series coefficient: for $m > 0$,
$[X^N] (1 - a X)^{-m} = \binom{N + m - 1}{m - 1} a^N$. -/
theorem coeff_one_sub_pow_inv (a : ℝ) {m : ℕ} (hm : 0 < m) (N : ℕ) :
    PowerSeries.coeff N ((1 - PowerSeries.C a * PowerSeries.X) ^ m)⁻¹ =
      (Nat.choose (N + m - 1) (m - 1) : ℝ) * a ^ N := by
  cases m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ k =>
    have hconst :
        PowerSeries.constantCoeff ((1 - PowerSeries.C a * PowerSeries.X) ^ (k + 1)) ≠ 0 := by
      simp
    have hinv :
        ((1 - PowerSeries.C a * PowerSeries.X) ^ (k + 1))⁻¹ = negBinomSeries a k := by
      rw [PowerSeries.inv_eq_iff_mul_eq_one hconst, mul_comm]
      exact one_sub_C_mul_X_pow_mul_negBinomSeries a k
    rw [hinv, negBinomSeries, PowerSeries.coeff_mk]
    have h1 : N + (k + 1) - 1 = N + k := by omega
    have h2 : k + 1 - 1 = k := by omega
    rw [h1, h2]

/-- Negative binomial power-series coefficient for $(1 + a X)^{-m}$ ($m > 0$):
$[X^N] (1 + a X)^{-m} = (-1)^N \binom{m + N - 1}{N} a^N$. -/
theorem coeff_one_add_pow_inv (a : ℝ) {m : ℕ} (hm : 0 < m) (N : ℕ) :
    PowerSeries.coeff N ((1 + PowerSeries.C a * PowerSeries.X) ^ m)⁻¹ =
      (-1 : ℝ) ^ N * (Nat.choose (m + N - 1) N : ℝ) * a ^ N := by
  have heq : (1 + PowerSeries.C a * PowerSeries.X : PowerSeries ℝ) =
      1 - PowerSeries.C (-a) * PowerSeries.X := by
    simp [sub_eq_add_neg]
  rw [heq, coeff_one_sub_pow_inv (-a) hm N]
  have hchoose : Nat.choose (N + m - 1) (m - 1) = Nat.choose (m + N - 1) N := by
    have hle : m - 1 ≤ N + m - 1 := by omega
    have hsub : N + m - 1 - (m - 1) = N := by omega
    have hcomm : N + m - 1 = m + N - 1 := by omega
    rw [← Nat.choose_symm hle, hsub, hcomm]
  rw [hchoose, neg_eq_neg_one_mul, mul_pow]
  ring

private theorem inv_prod_one_sub_mul_last {n : ℕ} (θ : Fin (n + 1) → ℝ) :
    (∏ i : Fin (n + 1), (1 - PowerSeries.C (θ i) * PowerSeries.X))⁻¹ *
        (1 - PowerSeries.C (θ (Fin.last n)) * PowerSeries.X) =
      (∏ i : Fin n, (1 - PowerSeries.C (θ i.castSucc) * PowerSeries.X))⁻¹ := by
  have hc_all :
      PowerSeries.constantCoeff
        (∏ i : Fin (n + 1), (1 - PowerSeries.C (θ i) * PowerSeries.X)) ≠ 0 := by
    simp
  have hc_init :
      PowerSeries.constantCoeff
        (∏ i : Fin n, (1 - PowerSeries.C (θ i.castSucc) * PowerSeries.X)) ≠ 0 := by
    simp
  symm
  rw [PowerSeries.inv_eq_iff_mul_eq_one hc_init]
  calc
    (∏ i : Fin (n + 1), (1 - PowerSeries.C (θ i) * PowerSeries.X))⁻¹ *
        (1 - PowerSeries.C (θ (Fin.last n)) * PowerSeries.X) *
        (∏ i : Fin n, (1 - PowerSeries.C (θ i.castSucc) * PowerSeries.X))
      = (∏ i : Fin (n + 1), (1 - PowerSeries.C (θ i) * PowerSeries.X))⁻¹ *
          ((∏ i : Fin n, (1 - PowerSeries.C (θ i.castSucc) * PowerSeries.X)) *
            (1 - PowerSeries.C (θ (Fin.last n)) * PowerSeries.X)) := by ring
    _ = (∏ i : Fin (n + 1), (1 - PowerSeries.C (θ i) * PowerSeries.X))⁻¹ *
          (∏ i : Fin (n + 1), (1 - PowerSeries.C (θ i) * PowerSeries.X)) := by
        rw [Fin.prod_univ_castSucc]
    _ = 1 := PowerSeries.inv_mul_cancel _ hc_all

/-- Univariate generating-series identity for the single-class normalizing constant:
$G(\boldsymbol{\theta}, N) = [X^N] \prod_{i=1}^n (1 - \theta_i X)^{-1}$. -/
theorem normalizingConstantOne_eq_coeff_prod_inv {n : ℕ} (θ : Fin n → ℝ) (N : ℕ) :
    normalizingConstantOne θ N =
      PowerSeries.coeff N (∏ i : Fin n, (1 - PowerSeries.C (θ i) * PowerSeries.X))⁻¹ := by
  induction n generalizing N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, inv_one, PowerSeries.coeff_one]
    cases N with
    | zero =>
      simp only [↓reduceIte, normalizingConstantOne_def]
      have h0 : oneClassPop 0 = (0 : Fin 1 → ℕ) := by ext j; simp
      rw [h0, normalizingConstant_zero_right]
    | succ N =>
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero N)), normalizingConstantOne_def]
      apply normalizingConstant_zero_stations_of_ne_zero
      intro h
      have h0 := congrFun h 0
      simp at h0
  | succ n ih =>
    induction N with
    | zero =>
      have h0 : oneClassPop 0 = (0 : Fin 1 → ℕ) := by ext j; simp
      rw [normalizingConstantOne_def, h0, normalizingConstant_zero_right,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
      simp
    | succ N ihN =>
      have hmul := congrArg (PowerSeries.coeff (N + 1)) (inv_prod_one_sub_mul_last θ)
      rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm _ (PowerSeries.C _),
        mul_assoc, PowerSeries.coeff_C_mul, mul_comm _ PowerSeries.X,
        PowerSeries.coeff_succ_X_mul] at hmul
      rw [normalizingConstantOne_buzen, ih (fun i ↦ θ i.castSucc) (N + 1), ihN]
      linarith

private theorem prod_eq_prod_pow_of_fibers {M : Type*} [CommMonoid M] {n' n : ℕ}
    (θ : Fin n' → ℝ) (m : Fin n' → ℕ) (θ_full : Fin n → ℝ)
    (hθ : Function.Injective θ)
    (hmem : ∀ i, ∃ j, θ_full i = θ j)
    (hcard : ∀ j, (Finset.univ.filter fun i ↦ θ_full i = θ j).card = m j)
    (f : ℝ → M) :
    ∏ i : Fin n, f (θ_full i) = ∏ j : Fin n', f (θ j) ^ m j := by
  let fib : Fin n' → Finset (Fin n) := fun j ↦ Finset.univ.filter fun i ↦ θ_full i = θ j
  have huniv : Finset.univ.biUnion fib = (Finset.univ : Finset (Fin n)) := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fib, Finset.mem_filter, iff_true]
    obtain ⟨j, hj⟩ := hmem i
    exact ⟨j, hj⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n')) fib := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have e1 := (Finset.mem_filter.mp hi₁).2
    have e2 := (Finset.mem_filter.mp hi₂).2
    exact hne (hθ (e1.symm.trans e2))
  rw [← huniv, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hcongr : (∏ i ∈ fib j, f (θ_full i)) = ∏ _ ∈ fib j, f (θ j) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hcongr, Finset.prod_const, hcard j]

/-- Multiplicity-grouped generating series identity for $G(\boldsymbol{\theta}_{\mathrm{full}}, N)$:
$$[X^N] \left(\prod_{j=1}^{n'} (1 - \theta_j X)^{m_j}\right)^{-1}
= G(\boldsymbol{\theta}_{\mathrm{full}}, N).$$ -/
theorem coeff_prod_one_sub_pow_inv_eq_normalizingConstantOne {n' n : ℕ}
    (θ : Fin n' → ℝ) (m : Fin n' → ℕ) (θ_full : Fin n → ℝ) (N : ℕ)
    (hθ : Function.Injective θ)
    (hmem : ∀ i, ∃ j, θ_full i = θ j)
    (hcard : ∀ j, (Finset.univ.filter fun i ↦ θ_full i = θ j).card = m j) :
    PowerSeries.coeff N (∏ j : Fin n', (1 - PowerSeries.C (θ j) * PowerSeries.X) ^ m j)⁻¹ =
      normalizingConstantOne θ_full N := by
  rw [normalizingConstantOne_eq_coeff_prod_inv,
    prod_eq_prod_pow_of_fibers θ m θ_full hθ hmem hcard
      (fun a : ℝ ↦ (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℝ))]

/-! ### 3. Bertozzi–McKenna Confluent Formula (Eq. 8, `7359967.tex:135`) -/

/-- The right-hand side of the Bertozzi–McKenna confluent formula (Eq. 8,
`7359967.tex:135`) for distinct nodes $\theta_1, \dots, \theta_{n'}$ with multiplicities
$m_1, \dots, m_{n'}$. -/
noncomputable def bertozziMcKennaRHS {n' : ℕ} (θ : Fin n' → ℝ) (m : Fin n' → ℕ) (N : ℕ) : ℝ :=
  ∑ j : Fin n',
    (-1 : ℝ) ^ (m j - 1) * θ j ^ (N + (∑ l : Fin n', m l) - m j) *
      ∑ r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n')) (m j - 1),
        (-1 : ℝ) ^ r j * (Nat.choose (N + r j) (r j) : ℝ) *
          ∏ k ∈ Finset.univ.erase j,
            (Nat.choose (m k + r k - 1) (r k) : ℝ) *
              (θ k ^ r k / (θ j - θ k) ^ (m k + r k))

theorem bertozziMcKennaRHS_def {n' : ℕ} (θ : Fin n' → ℝ) (m : Fin n' → ℕ) (N : ℕ) :
    bertozziMcKennaRHS θ m N =
      ∑ j : Fin n',
        (-1 : ℝ) ^ (m j - 1) * θ j ^ (N + (∑ l : Fin n', m l) - m j) *
          ∑ r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n')) (m j - 1),
            (-1 : ℝ) ^ r j * (Nat.choose (N + r j) (r j) : ℝ) *
              ∏ k ∈ Finset.univ.erase j,
                (Nat.choose (m k + r k - 1) (r k) : ℝ) *
                  (θ k ^ r k / (θ j - θ k) ^ (m k + r k)) := by rfl

/-- Partial-fraction expansion coefficient $c_{j,s}$ in the local coordinate
$u = 1 - \theta_j X$. -/
private noncomputable def bmkCoeff {n' : ℕ} (θ : Fin n' → ℝ) (m : Fin n' → ℕ)
    (j : Fin n') (s : ℕ) : ℝ :=
  (-1 : ℝ) ^ s * θ j ^ ((∑ l : Fin n', m l) - m j) *
    ∑ r ∈ Finset.piAntidiag (Finset.univ.erase j) s,
      ∏ k ∈ Finset.univ.erase j,
        (Nat.choose (m k + r k - 1) (r k) : ℝ) *
          (θ k ^ r k / (θ j - θ k) ^ (m k + r k))

private theorem coeff_prod_powerSeries {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → PowerSeries ℝ) (s : ℕ) :
    PowerSeries.coeff s (∏ k ∈ S, f k) =
      ∑ r ∈ Finset.piAntidiag S s, ∏ k ∈ S, PowerSeries.coeff (r k) (f k) := by
  classical
  induction S using Finset.induction_on generalizing s with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one, Finset.piAntidiag_empty]
    cases s <;> simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul, Finset.piAntidiag_insert ha,
      Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ih p.2, Finset.mul_sum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hra : r a = 0 := by
          by_contra hne; exact ha ((Finset.mem_piAntidiag.mp hr).2 a hne)
        rw [Finset.prod_insert ha]
        simp only [↓reduceIte, hra, zero_add]
        congr 1
        exact Finset.prod_congr rfl fun k hk ↦ by
          have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
          simp [hka]
      · intro r₁ _ r₂ _ h
        ext k
        have hk := congrFun h k
        dsimp only at hk
        omega
    · intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      rcases Finset.mem_image.mp hr₁ with ⟨r₁, hr₁', rfl⟩
      rcases Finset.mem_image.mp hr₂ with ⟨r₂, hr₂', h⟩
      have hr₁a : r₁ a = 0 := by
        by_contra h0; exact ha ((Finset.mem_piAntidiag.mp hr₁').2 a h0)
      have hr₂a : r₂ a = 0 := by
        by_contra h0; exact ha ((Finset.mem_piAntidiag.mp hr₂').2 a h0)
      have ha1 : p₁.1 = p₂.1 := by
        have := congrFun h a
        simp [hr₁a, hr₂a] at this
        exact this.symm
      have hp1 := Finset.mem_antidiagonal.mp hp₁
      have hp2 := Finset.mem_antidiagonal.mp hp₂
      exact hne (Prod.ext ha1 (by omega))

private theorem inv_prod_powerSeries {α : Type*} (S : Finset α) (f : α → PowerSeries ℝ)
    (hf : ∀ k ∈ S, PowerSeries.constantCoeff (f k) ≠ 0) :
    (∏ k ∈ S, f k)⁻¹ = ∏ k ∈ S, (f k)⁻¹ := by
  have hc : PowerSeries.constantCoeff (∏ k ∈ S, f k) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr hf
  rw [PowerSeries.inv_eq_iff_mul_eq_one hc, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k hk ↦ PowerSeries.inv_mul_cancel (f k) (hf k hk)

private theorem bmk_inv_local_coeff {n' : ℕ} (θ : Fin n' → ℝ) (m : Fin n' → ℕ)
    (hθ : Function.Injective θ) (hθ0 : ∀ j, θ j ≠ 0) (hm : ∀ j, 0 < m j)
    (j : Fin n') (s : ℕ) :
    PowerSeries.coeff s
      (∏ k ∈ Finset.univ.erase j,
        (PowerSeries.C ((θ j - θ k) / θ j) *
          (1 + PowerSeries.C (θ k / (θ j - θ k)) * PowerSeries.X)) ^ m k)⁻¹ =
      bmkCoeff θ m j s := by
  have hfactor :
      ∀ k ∈ Finset.univ.erase j,
        PowerSeries.constantCoeff
          ((PowerSeries.C ((θ j - θ k) / θ j) *
            (1 + PowerSeries.C (θ k / (θ j - θ k)) * PowerSeries.X)) ^ m k) ≠ 0 := by
    intro k hk
    have hkj : θ j - θ k ≠ 0 := sub_ne_zero.mpr (hθ.ne (Finset.ne_of_mem_erase hk).symm)
    simp [div_ne_zero hkj (hθ0 j)]
  rw [inv_prod_powerSeries _ _ hfactor]
  have hinv_each :
      ∀ k ∈ Finset.univ.erase j,
        ((PowerSeries.C ((θ j - θ k) / θ j) *
          (1 + PowerSeries.C (θ k / (θ j - θ k)) * PowerSeries.X)) ^ m k)⁻¹ =
        PowerSeries.C ((θ j / (θ j - θ k)) ^ m k) *
          ((1 + PowerSeries.C (θ k / (θ j - θ k)) * PowerSeries.X) ^ m k)⁻¹ := by
    intro k hk
    have hkj : θ j - θ k ≠ 0 := sub_ne_zero.mpr (hθ.ne (Finset.ne_of_mem_erase hk).symm)
    have hconst2 :
        PowerSeries.constantCoeff
          ((1 + PowerSeries.C (θ k / (θ j - θ k)) * PowerSeries.X) ^ m k) ≠ 0 := by simp
    rw [PowerSeries.inv_eq_iff_mul_eq_one (hfactor k hk), mul_pow]
    calc
      PowerSeries.C ((θ j / (θ j - θ k)) ^ m k) *
          ((1 + PowerSeries.C (θ k / (θ j - θ k)) * PowerSeries.X) ^ m k)⁻¹ *
          (PowerSeries.C ((θ j - θ k) / θ j) ^ m k *
            (1 + PowerSeries.C (θ k / (θ j - θ k)) * PowerSeries.X) ^ m k)
        = (PowerSeries.C ((θ j / (θ j - θ k)) ^ m k) *
              PowerSeries.C (((θ j - θ k) / θ j) ^ m k)) *
            (((1 + PowerSeries.C (θ k / (θ j - θ k)) * PowerSeries.X) ^ m k)⁻¹ *
              (1 + PowerSeries.C (θ k / (θ j - θ k)) * PowerSeries.X) ^ m k) := by
          rw [← map_pow]; ring
      _ = 1 := by
          rw [← map_mul, ← mul_pow, div_mul_div_cancel₀ hkj, div_self (hθ0 j), one_pow, map_one,
            PowerSeries.inv_mul_cancel _ hconst2, one_mul]
  rw [Finset.prod_congr rfl hinv_each, coeff_prod_powerSeries, bmkCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_sum : ∑ k ∈ Finset.univ.erase j, r k = s := (Finset.mem_piAntidiag.mp hr).1
  have hm_sum : ∑ k ∈ Finset.univ.erase j, m k = (∑ l : Fin n', m l) - m j := by
    have h := Finset.add_sum_erase Finset.univ m (Finset.mem_univ j)
    omega
  have hterm :
      (∏ k ∈ Finset.univ.erase j,
        PowerSeries.coeff (r k)
          (PowerSeries.C ((θ j / (θ j - θ k)) ^ m k) *
            ((1 + PowerSeries.C (θ k / (θ j - θ k)) * PowerSeries.X) ^ m k)⁻¹)) =
      ∏ k ∈ Finset.univ.erase j,
        ((-1 : ℝ) ^ r k * θ j ^ m k) *
          ((Nat.choose (m k + r k - 1) (r k) : ℝ) *
            (θ k ^ r k / (θ j - θ k) ^ (m k + r k))) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, coeff_one_add_pow_inv _ (hm k) (r k), div_pow, div_pow, pow_add]
    ring
  rw [hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hr_sum, hm_sum]

private theorem linear_factor_degree {a : ℝ} (ha : a ≠ 0) :
    (1 - Polynomial.C a * Polynomial.X).degree = 1 := by
  have heq : (1 - Polynomial.C a * Polynomial.X : Polynomial ℝ) =
      Polynomial.C (-a) * Polynomial.X + Polynomial.C 1 := by
    simp [sub_eq_add_neg, add_comm]
  have h1 : (Polynomial.C (-a) * Polynomial.X).degree = 1 := by
    rw [Polynomial.degree_C_mul_X (neg_ne_zero.mpr ha)]
  have h2 : (Polynomial.C (1 : ℝ)).degree < (Polynomial.C (-a) * Polynomial.X).degree := by
    rw [h1, Polynomial.degree_C one_ne_zero]; exact zero_lt_one
  rw [heq, Polynomial.degree_add_eq_left_of_degree_lt h2, h1]

private theorem linear_factor_coprime {a b : ℝ} (hab : a ≠ b) :
    IsCoprime (1 - Polynomial.C a * Polynomial.X) (1 - Polynomial.C b * Polynomial.X) := by
  refine ⟨Polynomial.C ((b - a)⁻¹ * b), Polynomial.C (-((b - a)⁻¹ * a)), ?_⟩
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc
    Polynomial.C ((b - a)⁻¹ * b) * (1 - Polynomial.C a * Polynomial.X) +
        Polynomial.C (-((b - a)⁻¹ * a)) * (1 - Polynomial.C b * Polynomial.X)
      = Polynomial.C ((b - a)⁻¹ * (b - a)) +
          Polynomial.C ((b - a)⁻¹ * (a * b - b * a)) * Polynomial.X := by
        simp only [map_sub, map_mul, map_neg, mul_sub, mul_one]
        ring
    _ = 1 := by
        rw [inv_mul_cancel₀ hne, mul_comm a b, sub_self, mul_zero, map_zero, zero_mul, add_zero,
          map_one]

private theorem bmk_poly_identity {n' : ℕ} [NeZero n'] (θ : Fin n' → ℝ) (m : Fin n' → ℕ)
    (hθ : Function.Injective θ) (hθ0 : ∀ j, θ j ≠ 0) (hm : ∀ j, 0 < m j) :
    (∑ j : Fin n',
      (∑ s ∈ Finset.range (m j),
        Polynomial.C (bmkCoeff θ m j s) * (1 - Polynomial.C (θ j) * Polynomial.X) ^ s) *
      ∏ k ∈ Finset.univ.erase j, (1 - Polynomial.C (θ k) * Polynomial.X) ^ m k) = 1 := by
  let L : Fin n' → Polynomial ℝ := fun j ↦ 1 - Polynomial.C (θ j) * Polynomial.X
  let Q : Fin n' → Polynomial ℝ := fun j ↦
    ∑ s ∈ Finset.range (m j), Polynomial.C (bmkCoeff θ m j s) * L j ^ s
  let P : Polynomial ℝ := ∏ j : Fin n', L j ^ m j
  let R : Polynomial ℝ := ∑ j : Fin n', Q j * ∏ k ∈ Finset.univ.erase j, L k ^ m k
  change R = 1
  have hdegL : ∀ j : Fin n', (L j).degree = 1 := fun j ↦ linear_factor_degree (hθ0 j)
  have hdegP : P.degree = ((∑ j : Fin n', m j : ℕ) : WithBot ℕ) := by
    simp only [P, Polynomial.degree_prod, Polynomial.degree_pow, hdegL, nsmul_eq_mul, mul_one,
      Nat.cast_sum]
  have hsum_pos : 0 < ∑ j : Fin n', m j :=
    lt_of_lt_of_le (hm 0) (Finset.single_le_sum (fun l _ ↦ Nat.zero_le (m l)) (Finset.mem_univ 0))
  have hdegR : R.degree < ((∑ j : Fin n', m j : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j _
    have hdegQ : (Q j).degree ≤ ((m j - 1 : ℕ) : WithBot ℕ) := by
      refine le_trans (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_le_iff]
      intro s hs
      have hslt : s < m j := Finset.mem_range.mp hs
      calc
        (Polynomial.C (bmkCoeff θ m j s) * L j ^ s).degree
          ≤ (Polynomial.C (bmkCoeff θ m j s)).degree + (L j ^ s).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ (0 : WithBot ℕ) + (s : WithBot ℕ) := by
            rw [Polynomial.degree_pow, hdegL j, nsmul_eq_mul, mul_one]
            gcongr
            exact Polynomial.degree_C_le
        _ = (s : WithBot ℕ) := zero_add _
        _ ≤ ((m j - 1 : ℕ) : WithBot ℕ) := Nat.cast_le.mpr (by omega)
    have hdegE : (∏ k ∈ Finset.univ.erase j, L k ^ m k).degree =
        ((∑ k ∈ Finset.univ.erase j, m k : ℕ) : WithBot ℕ) := by
      simp only [Polynomial.degree_prod, Polynomial.degree_pow, hdegL, nsmul_eq_mul, mul_one,
        Nat.cast_sum]
    calc
      (Q j * ∏ k ∈ Finset.univ.erase j, L k ^ m k).degree
        ≤ (Q j).degree + (∏ k ∈ Finset.univ.erase j, L k ^ m k).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ ((m j - 1 : ℕ) : WithBot ℕ) + ((∑ k ∈ Finset.univ.erase j, m k : ℕ) : WithBot ℕ) := by
          rw [hdegE]; gcongr
      _ = (((m j - 1) + ∑ k ∈ Finset.univ.erase j, m k : ℕ) : WithBot ℕ) := by norm_cast
      _ < ((∑ l : Fin n', m l : ℕ) : WithBot ℕ) := by
          apply Nat.cast_lt.mpr
          have h := Finset.add_sum_erase Finset.univ m (Finset.mem_univ j)
          have hmj := hm j
          omega
  have hdegSub : (R - 1).degree < P.degree := by
    rw [hdegP]
    refine lt_of_le_of_lt (Polynomial.degree_sub_le R 1) ?_
    exact max_lt hdegR (by rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr hsum_pos)
  have hdvdP : P ∣ R - 1 := by
    apply Finset.prod_dvd_of_coprime
    · intro j _ k _ hjk
      exact (linear_factor_coprime (hθ.ne hjk)).pow
    · intro j _
      have hsplit : R - 1 =
          (Q j * ∏ k ∈ Finset.univ.erase j, L k ^ m k - 1) +
            ∑ l ∈ Finset.univ.erase j, Q l * ∏ k ∈ Finset.univ.erase l, L k ^ m k := by
        have h := Finset.add_sum_erase Finset.univ
          (fun l ↦ Q l * ∏ k ∈ Finset.univ.erase l, L k ^ m k) (Finset.mem_univ j)
        change R - 1 = _
        dsimp only [R]
        rw [← h]; ring
      rw [hsplit]
      refine dvd_add ?_ (Finset.dvd_sum fun l hl ↦ dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr
          ⟨(Finset.ne_of_mem_erase hl).symm, Finset.mem_univ j⟩)) _)
      let p : Polynomial ℝ := Polynomial.C (θ j)⁻¹ * (1 - Polynomial.X)
      have hpL : (L j).comp p = Polynomial.X := by
        simp only [L, p, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
          Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ (hθ0 j), map_one, one_mul, sub_sub_cancel]
      have hLp : p.comp (L j) = Polynomial.X := by
        simp only [L, p, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
          Polynomial.one_comp, Polynomial.X_comp, sub_sub_cancel, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ (hθ0 j), map_one, one_mul]
      let H : Polynomial ℝ := Q j * (∏ k ∈ Finset.univ.erase j, L k ^ m k) - 1
      suffices hX : Polynomial.X ^ m j ∣ H.comp p by
        rcases hX with ⟨T, hT⟩
        refine ⟨T.comp (L j), ?_⟩
        have hcomp := congrArg (fun f ↦ f.comp (L j)) hT
        rw [Polynomial.comp_assoc, hLp, Polynomial.comp_X, Polynomial.mul_comp,
          Polynomial.pow_comp, Polynomial.X_comp] at hcomp
        exact hcomp
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      have hQcomp : (Q j).comp p =
          ∑ s ∈ Finset.range (m j), Polynomial.C (bmkCoeff θ m j s) * Polynomial.X ^ s := by
        simp only [Q, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, hpL]
      have hLkcomp : ∀ k ∈ Finset.univ.erase j,
          (L k).comp p =
            Polynomial.C ((θ j - θ k) / θ j) *
              (1 + Polynomial.C (θ k / (θ j - θ k)) * Polynomial.X) := by
        intro k hk
        have hkj : θ j - θ k ≠ 0 := sub_ne_zero.mpr (hθ.ne (Finset.ne_of_mem_erase hk).symm)
        have hj0 := hθ0 j
        simp only [L, p, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
          Polynomial.C_comp, Polynomial.X_comp]
        rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_sub, mul_one, ← mul_assoc, ← map_mul]
        have h1 : (θ j - θ k) / θ j = 1 - θ k * (θ j)⁻¹ := by field_simp [hj0]
        have h2 : (θ j - θ k) / θ j * (θ k / (θ j - θ k)) = θ k * (θ j)⁻¹ := by
          field_simp [hj0, hkj]
        rw [h2, h1, map_sub, map_one]; ring
      have hHcomp : H.comp p =
          (∑ s ∈ Finset.range (m j), Polynomial.C (bmkCoeff θ m j s) * Polynomial.X ^ s) *
            (∏ k ∈ Finset.univ.erase j,
              (Polynomial.C ((θ j - θ k) / θ j) *
                (1 + Polynomial.C (θ k / (θ j - θ k)) * Polynomial.X)) ^ m k) - 1 := by
        simp only [H, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
          Polynomial.prod_comp, Polynomial.pow_comp, hQcomp]
        congr 2
        exact Finset.prod_congr rfl fun k hk ↦ by rw [hLkcomp k hk]
      let G : PowerSeries ℝ :=
        ∏ k ∈ Finset.univ.erase j,
          (PowerSeries.C ((θ j - θ k) / θ j) *
            (1 + PowerSeries.C (θ k / (θ j - θ k)) * PowerSeries.X)) ^ m k
      let Qs : PowerSeries ℝ :=
        ∑ s ∈ Finset.range (m j), PowerSeries.C (bmkCoeff θ m j s) * PowerSeries.X ^ s
      have hcoe : ((H.comp p : Polynomial ℝ) : PowerSeries ℝ) = Qs * G - 1 := by
        change Polynomial.coeToPowerSeries.ringHom (H.comp p) = Qs * G - 1
        rw [hHcomp]
        simp only [map_sub, map_one, map_mul, map_sum, map_prod, map_pow, map_add,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X, Qs, G]
      rw [← Polynomial.coeff_coe, hcoe, map_sub, PowerSeries.coeff_mul]
      have hGconst : PowerSeries.constantCoeff G ≠ 0 := by
        simp only [G, map_prod, map_pow, map_mul, PowerSeries.constantCoeff_C, map_add,
          PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, mul_zero, add_zero, mul_one]
        refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ pow_ne_zero _ ?_
        exact div_ne_zero (sub_ne_zero.mpr (hθ.ne (Finset.ne_of_mem_erase hk).symm)) (hθ0 j)
      have hQcoeff : ∀ s < m j, PowerSeries.coeff s Qs = PowerSeries.coeff s G⁻¹ := by
        intro s hs
        rw [bmk_inv_local_coeff θ m hθ hθ0 hm j s]
        simp only [Qs, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ hts; simp [Ne.symm hts]
        · intro hs'; exact False.elim (hs' (Finset.mem_range.mpr hs))
      have hconv :
          (∑ a ∈ Finset.antidiagonal d, PowerSeries.coeff a.1 Qs * PowerSeries.coeff a.2 G) =
            PowerSeries.coeff d (G⁻¹ * G) := by
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha1 : a.1 < m j := by have := Finset.mem_antidiagonal.mp ha; omega
        rw [hQcoeff a.1 ha1]
      rw [hconv, PowerSeries.inv_mul_cancel G hGconst, sub_self]
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvdP hdegSub)

private theorem coeff_prod_one_sub_pow_inv_eq_bertozziMcKenna_of_ne_zero {n' : ℕ} [NeZero n']
    (θ : Fin n' → ℝ) (m : Fin n' → ℕ) (N : ℕ)
    (hθ : Function.Injective θ) (hθ0 : ∀ j, θ j ≠ 0) (hm : ∀ j, 0 < m j) :
    PowerSeries.coeff N (∏ j : Fin n', (1 - PowerSeries.C (θ j) * PowerSeries.X) ^ m j)⁻¹ =
      bertozziMcKennaRHS θ m N := by
  let L : Fin n' → PowerSeries ℝ := fun j ↦ 1 - PowerSeries.C (θ j) * PowerSeries.X
  let P : PowerSeries ℝ := ∏ j : Fin n', L j ^ m j
  have hPconst : PowerSeries.constantCoeff P ≠ 0 := by simp [P, L]
  have hpoly := congrArg Polynomial.coeToPowerSeries.ringHom (bmk_poly_identity θ m hθ hθ0 hm)
  simp only [map_sum, map_mul, map_prod, map_pow, map_sub, map_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at hpoly
  have hdecomp :
      P⁻¹ = ∑ j : Fin n',
        ∑ s ∈ Finset.range (m j),
          PowerSeries.C (bmkCoeff θ m j s) * (L j ^ (m j - s))⁻¹ := by
    calc
      P⁻¹ = 1 * P⁻¹ := (one_mul _).symm
      _ = (∑ j : Fin n',
            (∑ s ∈ Finset.range (m j), PowerSeries.C (bmkCoeff θ m j s) * L j ^ s) *
              (∏ k ∈ Finset.univ.erase j, L k ^ m k)) * P⁻¹ := by rw [← hpoly]
      _ = ∑ j : Fin n',
            ∑ s ∈ Finset.range (m j),
              PowerSeries.C (bmkCoeff θ m j s) *
                (L j ^ s * ((∏ k ∈ Finset.univ.erase j, L k ^ m k) * P⁻¹)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j : Fin n',
            ∑ s ∈ Finset.range (m j),
              PowerSeries.C (bmkCoeff θ m j s) * (L j ^ (m j - s))⁻¹ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
          congr 1
          have hslt : s < m j := Finset.mem_range.mp hs
          have hconst_sub : PowerSeries.constantCoeff (L j ^ (m j - s)) ≠ 0 := by simp [L]
          symm
          rw [PowerSeries.inv_eq_iff_mul_eq_one hconst_sub]
          have hPsplit : P = L j ^ s * L j ^ (m j - s) * ∏ k ∈ Finset.univ.erase j, L k ^ m k := by
            rw [← pow_add, Nat.add_sub_of_le hslt.le]
            exact (Finset.mul_prod_erase Finset.univ (fun k ↦ L k ^ m k) (Finset.mem_univ j)).symm
          calc
            L j ^ s * ((∏ k ∈ Finset.univ.erase j, L k ^ m k) * P⁻¹) * L j ^ (m j - s)
              = (L j ^ s * L j ^ (m j - s) * ∏ k ∈ Finset.univ.erase j, L k ^ m k) * P⁻¹ := by ring
            _ = P * P⁻¹ := by rw [← hPsplit]
            _ = 1 := PowerSeries.mul_inv_cancel P hPconst
  change PowerSeries.coeff N P⁻¹ = bertozziMcKennaRHS θ m N
  rw [hdecomp, map_sum, bertozziMcKennaRHS_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  let inner (s : ℕ) (r : Fin n' → ℕ) : ℝ :=
    ((-1 : ℝ) ^ (m j - 1) * θ j ^ (N + (∑ l : Fin n', m l) - m j)) *
      ((-1 : ℝ) ^ (m j - 1 - s) * (Nat.choose (N + (m j - 1 - s)) (m j - 1 - s) : ℝ) *
        ∏ k ∈ Finset.univ.erase j,
          (Nat.choose (m k + r k - 1) (r k) : ℝ) * (θ k ^ r k / (θ j - θ k) ^ (m k + r k)))
  have hinner :
      (∑ s ∈ Finset.range (m j),
        PowerSeries.coeff N (PowerSeries.C (bmkCoeff θ m j s) * (L j ^ (m j - s))⁻¹)) =
      ∑ s ∈ Finset.range (m j), ∑ r ∈ Finset.piAntidiag (Finset.univ.erase j) s, inner s r := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hslt : s < m j := Finset.mem_range.mp hs
    have hpos : 0 < m j - s := by omega
    rw [PowerSeries.coeff_C_mul, coeff_one_sub_pow_inv (θ j) hpos N, bmkCoeff,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsub1 : m j - s - 1 = m j - 1 - s := by omega
    have hsub2 : N + (m j - s) - 1 = N + (m j - 1 - s) := by omega
    have hsign : (-1 : ℝ) ^ s = (-1 : ℝ) ^ (m j - 1) * (-1 : ℝ) ^ (m j - 1 - s) := by
      have hadd : s + (m j - 1 - s) = m j - 1 := by omega
      have hsq : (-1 : ℝ) ^ (m j - 1 - s) * (-1 : ℝ) ^ (m j - 1 - s) = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (-1 : ℝ) ^ s = (-1 : ℝ) ^ s * ((-1 : ℝ) ^ (m j - 1 - s) * (-1 : ℝ) ^ (m j - 1 - s)) := by
          rw [hsq, mul_one]
        _ = ((-1 : ℝ) ^ s * (-1 : ℝ) ^ (m j - 1 - s)) * (-1 : ℝ) ^ (m j - 1 - s) := by ring
        _ = (-1 : ℝ) ^ (m j - 1) * (-1 : ℝ) ^ (m j - 1 - s) := by rw [← pow_add, hadd]
    have hpow : θ j ^ ((∑ l : Fin n', m l) - m j) * θ j ^ N =
        θ j ^ (N + (∑ l : Fin n', m l) - m j) := by
      have hle : m j ≤ ∑ l : Fin n', m l :=
        Finset.single_le_sum (fun l _ ↦ Nat.zero_le (m l)) (Finset.mem_univ j)
      rw [← pow_add, show (∑ l : Fin n', m l) - m j + N = N + (∑ l : Fin n', m l) - m j by omega]
    dsimp only [inner]
    rw [hsub1, hsub2, hsign, ← hpow]
    ring
  rw [hinner, Finset.mul_sum]
  have hsigma :
      (∑ s ∈ Finset.range (m j), ∑ r ∈ Finset.piAntidiag (Finset.univ.erase j) s, inner s r) =
      ∑ p ∈ (Finset.range (m j)).sigma (fun s ↦ Finset.piAntidiag (Finset.univ.erase j) s),
        inner p.1 p.2 := by
    rw [Finset.sum_sigma]
  rw [hsigma]
  refine Finset.sum_bij (fun p _ ↦ Function.update p.2 j (m j - 1 - p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have hslt : p.1 < m j := Finset.mem_range.mp hp.1
    have hr := Finset.mem_piAntidiag.mp hp.2
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    have hrest :
        (∑ k ∈ Finset.univ.erase j, Function.update p.2 j (m j - 1 - p.1) k) =
          ∑ k ∈ Finset.univ.erase j, p.2 k :=
      Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
    rw [hrest, hr.1]; omega
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_sigma] at hp₁ hp₂
    have hs1 : p₁.1 < m j := Finset.mem_range.mp hp₁.1
    have hs2 : p₂.1 < m j := Finset.mem_range.mp hp₂.1
    have hj := congrFun h j
    simp only [Function.update_self] at hj
    have heq1 : p₁.1 = p₂.1 := by omega
    refine Sigma.ext heq1 (heq_of_eq ?_)
    ext k
    by_cases hkj : k = j
    · subst hkj
      have h1 : p₁.2 k = 0 := by
        by_contra hne; exact (Finset.notMem_erase k _) ((Finset.mem_piAntidiag.mp hp₁.2).2 k hne)
      have h2 : p₂.2 k = 0 := by
        by_contra hne; exact (Finset.notMem_erase k _) ((Finset.mem_piAntidiag.mp hp₂.2).2 k hne)
      rw [h1, h2]
    · simpa [Function.update_of_ne hkj] using congrFun h k
  · intro r hr
    have hrsum : ∑ k : Fin n', r k = m j - 1 := (Finset.mem_piAntidiag.mp hr).1
    have hrj_le : r j ≤ m j - 1 := by
      rw [← hrsum]
      exact Finset.single_le_sum (fun k _ ↦ Nat.zero_le (r k)) (Finset.mem_univ j)
    refine ⟨⟨m j - 1 - r j, Function.update r j 0⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag]
      dsimp only
      refine ⟨by have := hm j; omega, ?_, fun k hk ↦ ?_⟩
      · have hsplit := Finset.add_sum_erase Finset.univ r (Finset.mem_univ j)
        have hrest :
            (∑ k ∈ Finset.univ.erase j, Function.update r j 0 k) =
              ∑ k ∈ Finset.univ.erase j, r k :=
          Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
        rw [hrest]; omega
      · exact Finset.mem_erase.mpr ⟨fun h ↦ hk (by subst h; simp), Finset.mem_univ k⟩
    · ext k
      by_cases hkj : k = j
      · subst hkj; simp; omega
      · simp [hkj]
  · intro p _
    dsimp only [inner]
    simp only [Function.update_self]
    congr 2
    exact Finset.prod_congr rfl fun k hk ↦ by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private theorem sum_erase_succAbove {M : Type*} [AddCommMonoid M] {n : ℕ}
    (j₀ : Fin (n + 1)) (f : Fin (n + 1) → M) :
    ∑ l ∈ Finset.univ.erase j₀, f l = ∑ k : Fin n, f (j₀.succAbove k) :=
  (Finset.sum_bij (fun k _ ↦ j₀.succAbove k)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne j₀ k, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
    (fun _ hl ↦ let ⟨k, hk⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hl)
      ⟨k, Finset.mem_univ k, hk⟩)
    (fun _ _ ↦ rfl)).symm

private theorem prod_erase_succAbove {M : Type*} [CommMonoid M] {n : ℕ}
    (j₀ : Fin (n + 1)) (f : Fin (n + 1) → M) :
    ∏ l ∈ Finset.univ.erase j₀, f l = ∏ k : Fin n, f (j₀.succAbove k) :=
  (Finset.prod_bij (fun k _ ↦ j₀.succAbove k)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne j₀ k, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
    (fun _ hl ↦ let ⟨k, hk⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hl)
      ⟨k, Finset.mem_univ k, hk⟩)
    (fun _ _ ↦ rfl)).symm

private theorem bertozziMcKennaRHS_drop_zero {n' : ℕ} (θ : Fin (n' + 2) → ℝ)
    (m : Fin (n' + 2) → ℕ) (N : ℕ) (hθ : Function.Injective θ) (hm : ∀ j, 0 < m j)
    (j₀ : Fin (n' + 2)) (hj₀ : θ j₀ = 0) :
    bertozziMcKennaRHS θ m N =
      bertozziMcKennaRHS (fun j : Fin (n' + 1) ↦ θ (j₀.succAbove j))
        (fun j : Fin (n' + 1) ↦ m (j₀.succAbove j)) N := by
  have hsum_m :
      ∑ l : Fin (n' + 2), m l = m j₀ + ∑ l : Fin (n' + 1), m (j₀.succAbove l) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), sum_erase_succAbove]
  rw [bertozziMcKennaRHS_def, bertozziMcKennaRHS_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hexp_pos : 0 < N + (∑ l : Fin (n' + 2), m l) - m j₀ := by
    have hpos1 : 0 < ∑ l : Fin (n' + 1), m (j₀.succAbove l) :=
      lt_of_lt_of_le (hm (j₀.succAbove 0))
        (Finset.single_le_sum (f := fun l : Fin (n' + 1) ↦ m (j₀.succAbove l))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0))
    omega
  rw [hj₀, zero_pow hexp_pos.ne', mul_zero, zero_mul, zero_add, sum_erase_succAbove]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hθj_ne : θ (j₀.succAbove j) ≠ 0 := by rw [← hj₀]; exact hθ.ne (Fin.succAbove_ne j₀ j)
  have hj₀_mem : j₀ ∈ (Finset.univ : Finset (Fin (n' + 2))).erase (j₀.succAbove j) :=
    Finset.mem_erase.mpr ⟨(Fin.succAbove_ne j₀ j).symm, Finset.mem_univ j₀⟩
  let g (r : Fin (n' + 2) → ℕ) : ℝ :=
    (-1 : ℝ) ^ r (j₀.succAbove j) *
      (Nat.choose (N + r (j₀.succAbove j)) (r (j₀.succAbove j)) : ℝ) *
      ∏ k ∈ Finset.univ.erase (j₀.succAbove j),
        (Nat.choose (m k + r k - 1) (r k) : ℝ) *
          (θ k ^ r k / (θ (j₀.succAbove j) - θ k) ^ (m k + r k))
  let g' (r : Fin (n' + 1) → ℕ) : ℝ :=
    (-1 : ℝ) ^ r j * (Nat.choose (N + r j) (r j) : ℝ) *
      ∏ k ∈ Finset.univ.erase j,
        (Nat.choose (m (j₀.succAbove k) + r k - 1) (r k) : ℝ) *
          (θ (j₀.succAbove k) ^ r k /
            (θ (j₀.succAbove j) - θ (j₀.succAbove k)) ^ (m (j₀.succAbove k) + r k))
  have hfilter :
      (∑ r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n' + 2))) (m (j₀.succAbove j) - 1),
        g r) =
      (θ (j₀.succAbove j) ^ m j₀)⁻¹ *
        ∑ r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n' + 1))) (m (j₀.succAbove j) - 1),
          g' r := by
    have honly0 :
        (∑ r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n' + 2))) (m (j₀.succAbove j) - 1),
          g r) =
        ∑ r ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (n' + 2)))
            (m (j₀.succAbove j) - 1)).filter (fun r ↦ r j₀ = 0), g r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hr0
      · rfl
      · dsimp only [g]
        rw [← Finset.mul_prod_erase _ _ hj₀_mem, hj₀, zero_pow hr0, zero_div, mul_zero,
          zero_mul, mul_zero]
    rw [honly0, Finset.mul_sum]
    refine Finset.sum_bij (fun r _ k ↦ r (j₀.succAbove k)) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_piAntidiag] at hr
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      have hsum_r := Finset.add_sum_erase Finset.univ r (Finset.mem_univ j₀)
      rw [hr.2, zero_add, sum_erase_succAbove] at hsum_r
      exact hsum_r.trans hr.1.1
    · intro r₁ hr₁ r₂ hr₂ h
      rw [Finset.mem_filter] at hr₁ hr₂
      ext l
      by_cases hl : l = j₀
      · subst hl; rw [hr₁.2, hr₂.2]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl
        exact congrFun h k
    · intro r' hr'
      let r2 : Fin (n' + 2) → ℕ := fun l ↦
        if h : l = j₀ then 0 else r' (Classical.choose (Fin.exists_succAbove_eq h))
      have hr2_j0 : r2 j₀ = 0 := by simp [r2]
      have hr2_succ : ∀ k : Fin (n' + 1), r2 (j₀.succAbove k) = r' k := by
        intro k
        have hne : j₀.succAbove k ≠ j₀ := Fin.succAbove_ne j₀ k
        simp only [r2, hne, ↓reduceDIte]
        congr 1
        exact Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))
      have hr2_sum : ∑ l : Fin (n' + 2), r2 l = m (j₀.succAbove j) - 1 := by
        rw [← Finset.add_sum_erase Finset.univ r2 (Finset.mem_univ j₀), hr2_j0, zero_add,
          sum_erase_succAbove]
        simp_rw [hr2_succ]
        exact (Finset.mem_piAntidiag.mp hr').1
      refine ⟨r2, ?_, funext hr2_succ⟩
      rw [Finset.mem_filter, Finset.mem_piAntidiag]
      exact ⟨⟨hr2_sum, fun _ _ ↦ Finset.mem_univ _⟩, hr2_j0⟩
    · intro r hr
      have hr0 : r j₀ = 0 := (Finset.mem_filter.mp hr).2
      dsimp only [g, g']
      rw [← Finset.mul_prod_erase _ _ hj₀_mem, hr0, hj₀]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, sub_zero, add_zero, one_mul,
        one_div]
      have hprod_eq :
          (∏ k ∈ (Finset.univ.erase (j₀.succAbove j)).erase j₀,
            (Nat.choose (m k + r k - 1) (r k) : ℝ) *
              (θ k ^ r k / (θ (j₀.succAbove j) - θ k) ^ (m k + r k))) =
          ∏ k ∈ Finset.univ.erase j,
            (Nat.choose (m (j₀.succAbove k) + r (j₀.succAbove k) - 1) (r (j₀.succAbove k)) : ℝ) *
              (θ (j₀.succAbove k) ^ r (j₀.succAbove k) /
                (θ (j₀.succAbove j) - θ (j₀.succAbove k)) ^
                  (m (j₀.succAbove k) + r (j₀.succAbove k))) := by
        refine (Finset.prod_bij (fun k _ ↦ j₀.succAbove k) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
        · intro k hk
          rw [Finset.mem_erase, Finset.mem_erase]
          exact ⟨Fin.succAbove_ne j₀ k,
            Fin.succAbove_right_injective.ne (Finset.ne_of_mem_erase hk), Finset.mem_univ _⟩
        · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
        · intro l hl
          rw [Finset.mem_erase, Finset.mem_erase] at hl
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl.1
          exact ⟨k, Finset.mem_erase.mpr
            ⟨fun h ↦ hl.2.1 (congrArg j₀.succAbove h), Finset.mem_univ k⟩, rfl⟩
      rw [hprod_eq]; ring
  change (-1 : ℝ) ^ (m (j₀.succAbove j) - 1) *
      θ (j₀.succAbove j) ^ (N + (∑ l : Fin (n' + 2), m l) - m (j₀.succAbove j)) *
      (∑ r ∈ Finset.piAntidiag Finset.univ (m (j₀.succAbove j) - 1), g r) =
    (-1 : ℝ) ^ (m (j₀.succAbove j) - 1) *
      θ (j₀.succAbove j) ^ (N + (∑ l : Fin (n' + 1), m (j₀.succAbove l)) - m (j₀.succAbove j)) *
      (∑ r ∈ Finset.piAntidiag Finset.univ (m (j₀.succAbove j) - 1), g' r)
  rw [hfilter]
  have hpow_cancel :
      θ (j₀.succAbove j) ^ (N + (∑ l : Fin (n' + 2), m l) - m (j₀.succAbove j)) *
          (θ (j₀.succAbove j) ^ m j₀)⁻¹ =
        θ (j₀.succAbove j) ^
          (N + (∑ l : Fin (n' + 1), m (j₀.succAbove l)) - m (j₀.succAbove j)) := by
    have hle : m (j₀.succAbove j) ≤ ∑ l : Fin (n' + 1), m (j₀.succAbove l) :=
      Finset.single_le_sum (f := fun l : Fin (n' + 1) ↦ m (j₀.succAbove l))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hexp :
        N + (∑ l : Fin (n' + 2), m l) - m (j₀.succAbove j) =
          (N + (∑ l : Fin (n' + 1), m (j₀.succAbove l)) - m (j₀.succAbove j)) + m j₀ := by
      omega
    rw [hexp, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ hθj_ne)]
  rw [← hpow_cancel]; ring

/-- The fiber cardinalities of a parameter vector $\boldsymbol{\theta}_{\mathrm{full}}$ over
distinct values $\theta_1, \dots, \theta_{n'}$ automatically sum to $n$. -/
theorem sum_mult_eq_of_fibers {n' n : ℕ} (θ : Fin n' → ℝ) (m : Fin n' → ℕ)
    (θ_full : Fin n → ℝ) (hθ : Function.Injective θ)
    (hmem : ∀ i, ∃ j, θ_full i = θ j)
    (hcard : ∀ j, (Finset.univ.filter fun i ↦ θ_full i = θ j).card = m j) :
    ∑ j : Fin n', m j = n := by
  let fib : Fin n' → Finset (Fin n) := fun j ↦ Finset.univ.filter fun i ↦ θ_full i = θ j
  have huniv : Finset.univ.biUnion fib = (Finset.univ : Finset (Fin n)) := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fib, Finset.mem_filter, iff_true]
    exact hmem i
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n')) fib := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact hne (hθ ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2))
  calc
    ∑ j : Fin n', m j = ∑ j : Fin n', (fib j).card := Finset.sum_congr rfl fun j _ ↦ (hcard j).symm
    _ = (Finset.univ.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ = n := by rw [huniv, Finset.card_fin]

/-- **Bertozzi–McKenna Confluent Formula** (Eq. 8, `7359967.tex:133–137`,
Bertozzi–McKenna [BerM93]): for $n' \ge 1$ distinct single-class parameters
$\theta_1, \dots, \theta_{n'}$ with positive multiplicities $m_1, \dots, m_{n'}$ (summing to $n$),
and any parameter vector $\boldsymbol{\theta}_{\mathrm{full}} \in \mathbb{R}^n$ with these
fiber multiplicities,
$$G(\boldsymbol{\theta}_{\mathrm{full}}, N) = \sum_{j=1}^{n'} (-1)^{m_j - 1} \theta_j^{N+n-m_j}
\sum_{\substack{\boldsymbol{r} \ge 0 \\ \sum r = m_j - 1}} (-1)^{r_j} \binom{N + r_j}{r_j}
\prod_{k \neq j} \binom{m_k + r_k - 1}{r_k}
\frac{\theta_k^{r_k}}{(\theta_j - \theta_k)^{m_k + r_k}}.$$ -/
theorem normalizingConstantOne_eq_bertozziMcKenna {n' n : ℕ} [NeZero n']
    (θ : Fin n' → ℝ) (m : Fin n' → ℕ) (θ_full : Fin n → ℝ) (N : ℕ)
    (hθ : Function.Injective θ)
    (hm : ∀ j, 0 < m j)
    (hmem : ∀ i, ∃ j, θ_full i = θ j)
    (hcard : ∀ j, (Finset.univ.filter fun i ↦ θ_full i = θ j).card = m j) :
    normalizingConstantOne θ_full N = bertozziMcKennaRHS θ m N := by
  rw [← coeff_prod_one_sub_pow_inv_eq_normalizingConstantOne θ m θ_full N hθ hmem hcard]
  by_cases hθ0 : ∀ j : Fin n', θ j ≠ 0
  · exact coeff_prod_one_sub_pow_inv_eq_bertozziMcKenna_of_ne_zero θ m N hθ hθ0 hm
  · push Not at hθ0
    rcases hθ0 with ⟨j₀, hj₀⟩
    match n', ‹NeZero n'›, θ, m, hθ, hm, j₀, hj₀ with
    | 0, _, _, _, _, _, _, _ => exact absurd rfl (NeZero.ne 0)
    | 1, _, θ, m, _, hm, j₀, hj₀ =>
      have hj₀' : θ 0 = 0 := by fin_cases j₀; exact hj₀
      have hfactor :
          (∏ j : Fin 1, (1 - PowerSeries.C (θ j) * PowerSeries.X) ^ m j) = 1 := by
        rw [Fin.prod_univ_one, hj₀']; simp
      rw [hfactor, inv_one, PowerSeries.coeff_one, bertozziMcKennaRHS_def, Fin.sum_univ_one,
        Fin.sum_univ_one, hj₀']
      have hpi :
          Finset.piAntidiag (Finset.univ : Finset (Fin 1)) (m 0 - 1) = {fun _ ↦ m 0 - 1} := by
        ext r
        rw [Finset.mem_piAntidiag, Finset.mem_singleton]
        exact ⟨fun hr ↦ funext fun k ↦ by fin_cases k; simpa using hr.1,
          by rintro rfl; simp⟩
      have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
        ext k; fin_cases k; simp
      rw [hpi, Finset.sum_singleton, herase, Finset.prod_empty, mul_one, Nat.add_sub_cancel]
      have hsign : (-1 : ℝ) ^ (m 0 - 1) * (-1 : ℝ) ^ (m 0 - 1) = 1 := by
        rw [← mul_pow]; norm_num
      cases N with
      | zero =>
        simp only [↓reduceIte, pow_zero, mul_one, zero_add, Nat.choose_self, Nat.cast_one]
        linarith [hsign]
      | succ N =>
        simp [pow_succ]
    | k + 2, _, θ, m, hθ, hm, j₀, hj₀ =>
      let θ' : Fin (k + 1) → ℝ := fun j ↦ θ (j₀.succAbove j)
      let m' : Fin (k + 1) → ℕ := fun j ↦ m (j₀.succAbove j)
      have hθ' : Function.Injective θ' := hθ.comp Fin.succAbove_right_injective
      have hθ'0 : ∀ j : Fin (k + 1), θ' j ≠ 0 := fun j ↦ by
        rw [← hj₀]; exact hθ.ne (Fin.succAbove_ne j₀ j)
      have hm' : ∀ j : Fin (k + 1), 0 < m' j := fun j ↦ hm (j₀.succAbove j)
      have hprod_drop :
          (∏ j : Fin (k + 2), (1 - PowerSeries.C (θ j) * PowerSeries.X) ^ m j) =
            ∏ j : Fin (k + 1), (1 - PowerSeries.C (θ' j) * PowerSeries.X) ^ m' j := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), hj₀,
          map_zero, zero_mul, sub_zero, one_pow, one_mul, prod_erase_succAbove]
      rw [hprod_drop, bertozziMcKennaRHS_drop_zero θ m N hθ hm j₀ hj₀]
      exact coeff_prod_one_sub_pow_inv_eq_bertozziMcKenna_of_ne_zero θ' m' N hθ' hθ'0 hm'

/-- Bertozzi–McKenna confluent formula applied to the canonical multiplicity expansion
`expandWithMult θ m`. -/
theorem normalizingConstantOne_expandWithMult_eq_bertozziMcKenna {n' : ℕ} [NeZero n']
    (θ : Fin n' → ℝ) (m : Fin n' → ℕ) (N : ℕ)
    (hθ : Function.Injective θ) (hm : ∀ j, 0 < m j) :
    normalizingConstantOne (expandWithMult θ m) N = bertozziMcKennaRHS θ m N :=
  normalizingConstantOne_eq_bertozziMcKenna θ m (expandWithMult θ m) N hθ hm
    (expandWithMult_mem θ m) (expandWithMult_card_filter θ hθ m)

/-- When every multiplicity $m_j$ equals $1$, the Bertozzi–McKenna formula (Eq. 8)
reduces identically to Koenigsberg's formula (Eq. 7). -/
theorem bertozziMcKennaRHS_all_one_eq_koenigsberg {n' : ℕ} (θ : Fin n' → ℝ) (m : Fin n' → ℕ)
    (hm : ∀ j, m j = 1) (N : ℕ) :
    bertozziMcKennaRHS θ m N =
      ∑ j : Fin n', θ j ^ (N + n' - 1) / ∏ k ∈ Finset.univ.erase j, (θ j - θ k) := by
  rw [bertozziMcKennaRHS_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : ∑ l : Fin n', m l = n' := by simp [hm]
  rw [hsum, hm j, Nat.sub_self, pow_zero, one_mul, Finset.piAntidiag_zero,
    Finset.sum_singleton]
  simp only [Pi.zero_apply, pow_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    one_div]
  have hprod :
      (∏ k ∈ Finset.univ.erase j, ((θ j - θ k) ^ m k)⁻¹) =
        (∏ k ∈ Finset.univ.erase j, (θ j - θ k))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [hm k, pow_one]
  rw [hprod, div_eq_mul_inv]

end Papers.arxiv_1704_05867
