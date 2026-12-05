module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijin Pan, Cunhua Pan, Zhaohui Yang, Ming
   Chen, "Resource Allocation for D2D Communications Underlaying a NOMA-Based Cellular Network",
   arXiv:1710.05149 (v1), https://arxiv.org/abs/1710.05149. Original paper copyright (c) 2017
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_05149.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SIC Decoding Order Equivalence and Closed-Form Optimal CU Power Control

Formalization of Section II (SIC decoding order preservation conditions) and Section III.A
(closed-form optimal transmit power control for NOMA cellular users) of `arXiv:1710.05149v1`:

1. **SIC decoding order equivalence (`(2) ↔ (3) ↔ (4)`)**:
   - `cuSinr_decode_ge_of_ratio_le` and `cuSinr_decode_ge_iff`: equivalence between the SIC
     decoding SINR condition $\mathrm{SINR}^n_{i \to j} \ge \mathrm{SINR}^n_{j \to j}$ and the
     normalized interference-plus-noise ratio inequality `(3)`.
   - `sicPairwiseCond_iff_sicAdjacentCond`: equivalence between the $\frac{M(M-1)}{2}$ pairwise
     SIC constraints `(3)` and the $M - 1$ adjacent SIC constraints `(4)`.
   - `sicAdjacentCond_imp_cuSinr_decode_ge` and `sicAdjacentCond_imp_cuRate_decode_ge`:
     guaranteeing successful decoding of every weaker CU $j \le i$ at CU $i$.
2. **Closed-form optimal CU power control (`(14)`–`(19)`)**:
   - `optCuPowerOfInterf_nonneg` and `optCuPower_nonneg`: nonnegativity of closed-form CU powers.
   - `optCuPowerOfInterf_last` and `optCuPowerOfInterf_rec`: recursive optimality equations
     `(14)` and `(15)`.
   - `optCuPowerSuffixSum_rec` and `optCuPowerSuffixSum_eq`: suffix-sum recurrence `(16)` and
     explicit closed form `(18)`.
   - `optCuPower_cuSinr_eq` and `optCuPower_cuRate_eq`: equality in the CU minimum rate
     constraints `(9)`.
   - `optCuPower_le_of_cuRate_ge`, `sum_optCuPower_le_of_cuRate_ge`, `d2dSinr_le_optCuPower`,
     `d2dRate_le_optCuPower`, and `p1Objective_le_optCuPower`: componentwise and total CU power
     minimality and resulting monotonicity of D2D SINRs, D2D rates, and the $\mathcal{P}1$
     objective.
   - `optCuPowerAssigned_eq_optCuPower`, `optCuPowerAssigned_sum_eq`, and
     `sum_optCuPower_eq_of_unassigned`: specialization to exclusive D2D subchannel assignment
     and unassigned subchannels.

## Main declarations

- `Papers.arxiv_1710_05149.NomaD2dSystem.cuSinr_decode_ge_iff`
- `Papers.arxiv_1710_05149.NomaD2dSystem.sicPairwiseCond_iff_sicAdjacentCond`
- `Papers.arxiv_1710_05149.NomaD2dSystem.sicAdjacentCond_imp_cuSinr_decode_ge`
- `Papers.arxiv_1710_05149.NomaD2dSystem.sicAdjacentCond_imp_cuRate_decode_ge`
- `Papers.arxiv_1710_05149.NomaD2dSystem.optCuPowerOfInterf_last`
- `Papers.arxiv_1710_05149.NomaD2dSystem.optCuPowerOfInterf_rec`
- `Papers.arxiv_1710_05149.NomaD2dSystem.optCuPowerSuffixSum_rec`
- `Papers.arxiv_1710_05149.NomaD2dSystem.optCuPowerSuffixSum_eq`
- `Papers.arxiv_1710_05149.NomaD2dSystem.optCuPower_cuRate_eq`
- `Papers.arxiv_1710_05149.NomaD2dSystem.optCuPower_le_of_cuRate_ge`
- `Papers.arxiv_1710_05149.NomaD2dSystem.p1Objective_le_optCuPower`
- `Papers.arxiv_1710_05149.NomaD2dSystem.optCuPowerAssigned_eq_optCuPower`
- `Papers.arxiv_1710_05149.NomaD2dSystem.optCuPowerAssigned_sum_eq`

## Source correspondence

Corresponds to `Final_2017_09_27_NOMA_D2D_Uderlay_RA_Onecolumn.tex`
(`arXiv:1710.05149v1`, Sections II and III.A):
- Eqs. `(2)`–`(5)`:
  `cuSinr_decode_ge_iff`, `sicPairwiseCond_iff_sicAdjacentCond`,
  `sicAdjacentCond_imp_cuSinr_decode_ge`, `sicAdjacentCond_imp_cuRate_decode_ge`.
- Eqs. `(14)`–`(19)`:
  `optCuPowerOfInterf_last`, `optCuPowerOfInterf_rec`, `optCuPowerSuffixSum_rec`,
  `optCuPowerSuffixSum_eq`, `optCuPower_cuRate_eq`, `optCuPower_le_of_cuRate_ge`,
  `optCuPowerAssigned_eq_optCuPower`, `optCuPowerAssigned_sum_eq`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1710_05149.NomaD2dSystem

variable {N M K : ℕ}

/-! ### 1. Positivity & Logarithmic Helpers -/

private lemma rpow_two_sub_one_pos {x : ℝ} (hx : 0 < x) : 0 < (2 : ℝ) ^ x - 1 := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ x := Real.one_lt_rpow (by norm_num) hx
  linarith

private lemma logb_two_one_add_rpow_two_sub_one (x : ℝ) :
    Real.logb 2 (1 + ((2 : ℝ) ^ x - 1)) = x := by
  have h1 : 1 + ((2 : ℝ) ^ x - 1) = (2 : ℝ) ^ x := by ring
  rw [h1, Real.logb_rpow (by norm_num) (by norm_num)]

private lemma le_logb_two_one_add_iff {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    x ≤ Real.logb 2 (1 + s) ↔ (2 : ℝ) ^ x - 1 ≤ s := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  constructor <;> intro h <;> linarith

/-- Co-channel D2D interference `scInterf α q n i` is nonnegative whenever `α` and `q` are
nonnegative. -/
theorem scInterf_nonneg (sys : NomaD2dSystem N M K) {α q : Fin N → Fin K → ℝ} {n : Fin N}
    (hα : ∀ k, 0 ≤ α n k) (hq : ∀ k, 0 ≤ q n k) (i : Fin M) :
    0 ≤ sys.scInterf α q n i := by
  rw [scInterf_def]
  exact Finset.sum_nonneg fun k _ ↦ by
    have hk1 := hα k
    have hk2 := hq k
    have hk3 := sys.d2dToCuGain_nonneg n k i
    positivity

/-! ### 2. SIC Decoding Order Equivalence (`(2) ↔ (3) ↔ (4)`) -/

/-- Forward direction of Eq. `(2) ↔ (3)` allowing `p n j = 0`: if CU `i` has no larger normalized
interference-plus-noise ratio than CU `j`, then CU `i` achieves at least CU `j`'s SINR when
decoding `s^n_j`. -/
theorem cuSinr_decode_ge_of_ratio_le (sys : NomaD2dSystem N M K)
    {p : Fin N → Fin M → ℝ} {α q : Fin N → Fin K → ℝ} {n : Fin N} {i j : Fin M}
    (hpj : 0 ≤ p n j) (hpt : ∀ t, j < t → 0 ≤ p n t)
    (hα : ∀ k, 0 ≤ α n k) (hq : ∀ k, 0 ≤ q n k)
    (hratio :
      (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) / sys.cuGain n i ≤
        (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower) /
          sys.cuGain n j) :
    sys.cuSinr p α q n j j ≤ sys.cuSinr p α q n i j := by
  rw [cuSinr_def, cuSinr_def]
  have hi : 0 < sys.cuGain n i := sys.cuGain_pos n i
  have hj : 0 < sys.cuGain n j := sys.cuGain_pos n j
  have hS : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t :=
    Finset.sum_nonneg fun t ht ↦ hpt t (Finset.mem_filter.mp ht).2
  have hIi : 0 ≤ ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i := by
    simpa [scInterf_def] using sys.scInterf_nonneg hα hq i
  have hIj : 0 ≤ ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j := by
    simpa [scInterf_def] using sys.scInterf_nonneg hα hq j
  have hσ : 0 < sys.noisePower := sys.noisePower_pos
  have hDi : 0 < sys.cuGain n i * ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t +
      ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower := by positivity
  have hDj : 0 < sys.cuGain n j * ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t +
      ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower := by positivity
  rw [div_le_div_iff₀ hDj hDi]
  rw [div_le_div_iff₀ hi hj] at hratio
  have hdiff :
      p n j * sys.cuGain n i *
          (sys.cuGain n j * ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t +
            ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower) -
        p n j * sys.cuGain n j *
          (sys.cuGain n i * ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t +
            ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) =
      p n j *
        ((∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower) * sys.cuGain n i -
          (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) *
            sys.cuGain n j) := by ring
  have hnonneg :
      0 ≤ p n j *
        ((∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower) * sys.cuGain n i -
          (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) *
            sys.cuGain n j) :=
    mul_nonneg hpj (sub_nonneg.mpr hratio)
  linarith

/-- Equivalence `(2) ↔ (3)` for SIC decoding order preservation: when CU `j` has positive
transmit power `0 < p n j`, CU `i` achieves at least CU `j`'s SINR when decoding `s^n_j` if and
only if `(∑ k, α n k * q n k * |h^n_{k,i}|^2 + σ^2) / |h^n_i|^2 ≤ (∑ k, α n k * q n k *
|h^n_{k,j}|^2 + σ^2) / |h^n_j|^2`. -/
theorem cuSinr_decode_ge_iff (sys : NomaD2dSystem N M K)
    {p : Fin N → Fin M → ℝ} {α q : Fin N → Fin K → ℝ} {n : Fin N} {i j : Fin M}
    (hpj : 0 < p n j) (hpt : ∀ t, j < t → 0 ≤ p n t)
    (hα : ∀ k, 0 ≤ α n k) (hq : ∀ k, 0 ≤ q n k) :
    sys.cuSinr p α q n j j ≤ sys.cuSinr p α q n i j ↔
      (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) / sys.cuGain n i ≤
        (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower) /
          sys.cuGain n j := by
  refine ⟨fun hsinr ↦ ?_, sys.cuSinr_decode_ge_of_ratio_le hpj.le hpt hα hq⟩
  rw [cuSinr_def, cuSinr_def] at hsinr
  have hi : 0 < sys.cuGain n i := sys.cuGain_pos n i
  have hj : 0 < sys.cuGain n j := sys.cuGain_pos n j
  have hS : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t :=
    Finset.sum_nonneg fun t ht ↦ hpt t (Finset.mem_filter.mp ht).2
  have hIi : 0 ≤ ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i := by
    simpa [scInterf_def] using sys.scInterf_nonneg hα hq i
  have hIj : 0 ≤ ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j := by
    simpa [scInterf_def] using sys.scInterf_nonneg hα hq j
  have hσ : 0 < sys.noisePower := sys.noisePower_pos
  have hDi : 0 < sys.cuGain n i * ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t +
      ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower := by positivity
  have hDj : 0 < sys.cuGain n j * ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t +
      ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower := by positivity
  rw [div_le_div_iff₀ hDj hDi] at hsinr
  rw [div_le_div_iff₀ hi hj]
  have hdiff :
      p n j * sys.cuGain n i *
          (sys.cuGain n j * ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t +
            ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower) -
        p n j * sys.cuGain n j *
          (sys.cuGain n i * ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t +
            ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) =
      p n j *
        ((∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower) * sys.cuGain n i -
          (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) *
            sys.cuGain n j) := by ring
  have hprod :
      0 ≤ p n j *
        ((∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower) * sys.cuGain n i -
          (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) *
            sys.cuGain n j) := by linarith
  have hsub :
      0 ≤ (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower) * sys.cuGain n i -
        (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) * sys.cuGain n j :=
    nonneg_of_mul_nonneg_right hprod hpj
  linarith

/-- Equivalence `(3) ↔ (4)` between all $\frac{M(M-1)}{2}$ pairwise SIC decoding order
constraints `SicPairwiseCond` and the $M - 1$ adjacent SIC constraints `SicAdjacentCond`. -/
theorem sicPairwiseCond_iff_sicAdjacentCond (sys : NomaD2dSystem N M K)
    (α q : Fin N → Fin K → ℝ) :
    sys.SicPairwiseCond α q ↔ sys.SicAdjacentCond α q := by
  rw [sicPairwiseCond_iff, sicAdjacentCond_iff]
  refine ⟨fun h n i hi ↦ h n ⟨i.1 + 1, hi⟩ i (Nat.lt_succ_self i.1), fun h n i j hij ↦ ?_⟩
  have hstep : ∀ m : ℕ, j.1 ≤ m → ∀ (hm : m < M),
      (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k ⟨m, hm⟩ + sys.noisePower) /
          sys.cuGain n ⟨m, hm⟩ ≤
        (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower) /
          sys.cuGain n j := by
    intro m hjm
    induction m, hjm using Nat.le_induction with
    | base =>
      intro hm
      have heq : (⟨j.1, hm⟩ : Fin M) = j := Fin.ext rfl
      rw [heq]
    | succ m _ ih =>
      intro hm1
      have hm : m < M := Nat.lt_of_succ_lt hm1
      exact le_trans (h n ⟨m, hm⟩ hm1) (ih hm)
  exact hstep i.1 (Nat.le_of_lt hij) i.2

/-- Under the adjacent SIC decoding condition `SicAdjacentCond α q`, every stronger CU `i ≥ j`
achieves at least CU `j`'s SINR when decoding CU `j`'s signal. -/
theorem sicAdjacentCond_imp_cuSinr_decode_ge (sys : NomaD2dSystem N M K)
    {p : Fin N → Fin M → ℝ} {α q : Fin N → Fin K → ℝ} {n : Fin N}
    (hadj : sys.SicAdjacentCond α q) (hp : ∀ t, 0 ≤ p n t)
    (hα : ∀ k, 0 ≤ α n k) (hq : ∀ k, 0 ≤ q n k) {i j : Fin M} (hij : j ≤ i) :
    sys.cuSinr p α q n j j ≤ sys.cuSinr p α q n i j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hpair := (sys.sicPairwiseCond_iff_sicAdjacentCond α q).mpr hadj
    exact sys.cuSinr_decode_ge_of_ratio_le (hp j) (fun t _ ↦ hp t) hα hq (hpair n i j hlt)

/-- Under the adjacent SIC decoding condition `SicAdjacentCond α q`, every stronger CU `i ≥ j`
achieves at least CU `j`'s achievable rate when decoding CU `j`'s signal (Eq. `(5)`). -/
theorem sicAdjacentCond_imp_cuRate_decode_ge (sys : NomaD2dSystem N M K)
    {p : Fin N → Fin M → ℝ} {α q : Fin N → Fin K → ℝ} {n : Fin N}
    (hadj : sys.SicAdjacentCond α q) (hp : ∀ t, 0 ≤ p n t)
    (hα : ∀ k, 0 ≤ α n k) (hq : ∀ k, 0 ≤ q n k) {i j : Fin M} (hij : j ≤ i) :
    sys.cuRate p α q n j j ≤ sys.cuRate p α q n i j := by
  rw [cuRate_def, cuRate_def]
  have hsinr : sys.cuSinr p α q n j j ≤ sys.cuSinr p α q n i j :=
    sys.sicAdjacentCond_imp_cuSinr_decode_ge hadj hp hα hq hij
  have hnonneg : 0 ≤ sys.cuSinr p α q n j j := by
    rw [cuSinr_def]
    have hnum : 0 ≤ p n j * sys.cuGain n j := mul_nonneg (hp j) (sys.cuGain_pos n j).le
    have hS : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t :=
      Finset.sum_nonneg fun t _ ↦ hp t
    have hI : 0 ≤ ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j := by
      simpa [scInterf_def] using sys.scInterf_nonneg hα hq j
    have hcj : 0 < sys.cuGain n j := sys.cuGain_pos n j
    have hσ : 0 < sys.noisePower := sys.noisePower_pos
    have hden : 0 < sys.cuGain n j * ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t +
        ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower := by positivity
    exact div_nonneg hnum hden.le
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-! ### 3. Closed-Form Optimal CU Power Control (`(14)`–`(19)`) -/

/-- Telescoping product-sum identity for powers of two used to pass between the explicit form
`(19)` and the recursive form `(15)` of `optCuPowerOfInterf`. -/
private lemma sum_rpow_two_sub_one_mul_suffix (g : Fin M → ℝ) (a b : Fin M) (hab : a ≤ b) :
    1 + ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ a ≤ t ∧ t < b),
      ((2 : ℝ) ^ g t - 1) *
        (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ t < l ∧ l < b), g l) =
      (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ a ≤ l ∧ l < b), g l) := by
  have hmain : ∀ k : ℕ, k ≤ b.1 → ∀ (hk : k < M),
      1 + ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ (⟨k, hk⟩ : Fin M) ≤ t ∧ t < b),
        ((2 : ℝ) ^ g t - 1) *
          (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ t < l ∧ l < b), g l) =
        (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ (⟨k, hk⟩ : Fin M) ≤ l ∧ l < b),
          g l) := by
    intro k hkb
    induction hkb using Nat.decreasingInduction with
    | self =>
      intro hk
      have h1 : Finset.univ.filter (fun t : Fin M ↦ (⟨b.1, hk⟩ : Fin M) ≤ t ∧ t < b) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and, not_lt]
        intro hbt
        exact hbt
      rw [h1, Finset.sum_empty, Finset.sum_empty, Real.rpow_zero, add_zero]
    | of_succ k hkb ih =>
      intro hk
      have hk1 : k + 1 < M := Nat.lt_of_le_of_lt hkb b.2
      let x : Fin M := ⟨k, hk⟩
      let x1 : Fin M := ⟨k + 1, hk1⟩
      have hmemx : x ∈ Finset.univ.filter (fun t : Fin M ↦ x ≤ t ∧ t < b) := by
        simp only [Finset.mem_filter, Finset.mem_univ, le_refl, true_and, x]
        exact hkb
      have herase :
          (Finset.univ.filter (fun t : Fin M ↦ x ≤ t ∧ t < b)).erase x =
            Finset.univ.filter (fun t : Fin M ↦ x1 ≤ t ∧ t < b) := by
        ext t
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ne_iff_vne,
          Fin.le_def, Fin.lt_def, x, x1]
        omega
      have hexp :
          Finset.univ.filter (fun l : Fin M ↦ x < l ∧ l < b) =
            Finset.univ.filter (fun l : Fin M ↦ x1 ≤ l ∧ l < b) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, x, x1]
        omega
      have herase_exp :
          (Finset.univ.filter (fun l : Fin M ↦ x ≤ l ∧ l < b)).erase x =
            Finset.univ.filter (fun l : Fin M ↦ x1 ≤ l ∧ l < b) := by
        ext l
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ne_iff_vne,
          Fin.le_def, Fin.lt_def, x, x1]
        omega
      have hsum_split := Finset.add_sum_erase
        (Finset.univ.filter (fun t : Fin M ↦ x ≤ t ∧ t < b))
        (fun t : Fin M ↦ ((2 : ℝ) ^ g t - 1) *
          (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ t < l ∧ l < b), g l))
        hmemx
      rw [herase] at hsum_split
      have hexp_split := Finset.add_sum_erase
        (Finset.univ.filter (fun l : Fin M ↦ x ≤ l ∧ l < b)) g hmemx
      rw [herase_exp] at hexp_split
      have hih := ih hk1
      calc
        1 + ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ x ≤ t ∧ t < b),
              ((2 : ℝ) ^ g t - 1) *
                (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ t < l ∧ l < b), g l)
          = ((2 : ℝ) ^ g x - 1) *
              (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ x < l ∧ l < b), g l) +
              (1 + ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ x1 ≤ t ∧ t < b),
                ((2 : ℝ) ^ g t - 1) *
                  (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ t < l ∧ l < b), g l)) := by
              linarith [hsum_split]
        _ = ((2 : ℝ) ^ g x - 1) *
              (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ x1 ≤ l ∧ l < b), g l) +
              (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ x1 ≤ l ∧ l < b), g l) := by
              rw [hexp, hih]
        _ = (2 : ℝ) ^ g x *
              (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ x1 ≤ l ∧ l < b), g l) := by
              ring
        _ = (2 : ℝ) ^ (g x +
              ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ x1 ≤ l ∧ l < b), g l) := by
              rw [← Real.rpow_add (by norm_num)]
        _ = (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ x ≤ l ∧ l < b), g l) := by
              rw [hexp_split]
  exact hmain a.1 hab a.2

/-- Nonnegativity of `optCuPowerOfInterf interf n i` for any nonnegative interference profile. -/
theorem optCuPowerOfInterf_nonneg (sys : NomaD2dSystem N M K)
    {interf : Fin M → ℝ} (hinterf : ∀ j, 0 ≤ interf j) (n : Fin N) (i : Fin M) :
    0 ≤ sys.optCuPowerOfInterf interf n i := by
  rw [optCuPowerOfInterf_def]
  have h1 : 0 < (2 : ℝ) ^ sys.minCuRate n i - 1 := rpow_two_sub_one_pos (sys.minCuRate_pos n i)
  have h2 : 0 ≤ (interf i + sys.noisePower) / sys.cuGain n i := by
    have := hinterf i
    have := sys.noisePower_pos
    have := sys.cuGain_pos n i
    positivity
  have h3 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j),
      (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ i < l ∧ l < j), sys.minCuRate n l) *
        ((2 : ℝ) ^ sys.minCuRate n j - 1) *
        ((interf j + sys.noisePower) / sys.cuGain n j) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hj1 : 0 < (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ i < l ∧ l < j),
      sys.minCuRate n l) := Real.rpow_pos_of_pos (by norm_num) _
    have hj2 : 0 < (2 : ℝ) ^ sys.minCuRate n j - 1 := rpow_two_sub_one_pos (sys.minCuRate_pos n j)
    have hj3 : 0 ≤ (interf j + sys.noisePower) / sys.cuGain n j := by
      have := hinterf j
      have := sys.noisePower_pos
      have := sys.cuGain_pos n j
      positivity
    positivity
  positivity

/-- Nonnegativity of `optCuPower α q n i` whenever `α` and `q` are nonnegative. -/
theorem optCuPower_nonneg (sys : NomaD2dSystem N M K)
    {α q : Fin N → Fin K → ℝ} {n : Fin N}
    (hα : ∀ k, 0 ≤ α n k) (hq : ∀ k, 0 ≤ q n k) (i : Fin M) :
    0 ≤ sys.optCuPower α q n i := by
  rw [optCuPower_def]
  exact sys.optCuPowerOfInterf_nonneg (sys.scInterf_nonneg hα hq) n i

/-- Closed-form optimal transmit power `p^*_M` for the strongest CU `M - 1` (Eq. `(14)`). -/
theorem optCuPowerOfInterf_last (sys : NomaD2dSystem N M K)
    (interf : Fin M → ℝ) (n : Fin N) (hM : 0 < M) :
    sys.optCuPowerOfInterf interf n ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ =
      ((2 : ℝ) ^ sys.minCuRate n ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ - 1) *
        ((interf ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ + sys.noisePower) /
          sys.cuGain n ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) := by
  rw [optCuPowerOfInterf_def]
  have hempty :
      Finset.univ.filter (fun j : Fin M ↦ (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M) < j) =
        ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      Fin.lt_def]
    omega
  rw [hempty, Finset.sum_empty, add_zero]

/-- Universal recursive identity for `optCuPowerOfInterf` holding for every CU `i : Fin M`
(combining Eqs. `(14)` and `(15)`). -/
theorem optCuPowerOfInterf_eq_mul_denom (sys : NomaD2dSystem N M K)
    (interf : Fin M → ℝ) (n : Fin N) (i : Fin M) :
    sys.optCuPowerOfInterf interf n i =
      ((2 : ℝ) ^ sys.minCuRate n i - 1) *
        ((interf i + sys.noisePower) / sys.cuGain n i +
          ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i < t),
            sys.optCuPowerOfInterf interf n t) := by
  rw [optCuPowerOfInterf_def]
  congr 2
  let term : Fin M → ℝ := fun j ↦ (interf j + sys.noisePower) / sys.cuGain n j
  let w : Fin M → ℝ := fun j ↦ (2 : ℝ) ^ sys.minCuRate n j - 1
  let expSum : Fin M → Fin M → ℝ := fun a b ↦
    (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ a < l ∧ l < b), sys.minCuRate n l)
  have hrhs :
      ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i < t), sys.optCuPowerOfInterf interf n t =
        (∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i < t), w t * term t) +
          ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i < t),
            ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ t < j),
              w t * (expSum t j * w j * term j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [optCuPowerOfInterf_def, mul_add, Finset.mul_sum]
  have hswap :
      ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i < t),
        ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ t < j),
          w t * (expSum t j * w j * term j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j),
        (∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i < t ∧ t < j), w t * expSum t j) *
          (w j * term j) := by
    simp only [Finset.sum_filter, Finset.sum_mul]
    calc
      (∑ t : Fin M, if i < t then ∑ j : Fin M, if t < j then w t * (expSum t j * w j * term j)
          else 0 else 0)
        = ∑ t : Fin M, ∑ j : Fin M,
            if i < t then (if t < j then w t * (expSum t j * w j * term j) else 0) else 0 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ j : Fin M, ∑ t : Fin M,
            if i < t then (if t < j then w t * (expSum t j * w j * term j) else 0) else 0 :=
          Finset.sum_comm
      _ = ∑ j : Fin M,
            if i < j then ∑ t : Fin M,
              (if i < t ∧ t < j then w t * expSum t j else 0) * (w j * term j) else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i < j
          · simp only [hij, ↓reduceIte]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            by_cases hit : i < t <;> by_cases htj : t < j
            · simp only [hit, htj, and_self, ↓reduceIte]; ring
            · simp only [hit, htj, and_false, ↓reduceIte, zero_mul]
            · simp only [hit, htj, false_and, ↓reduceIte, zero_mul]
            · simp only [hit, htj, and_self, ↓reduceIte, zero_mul]
          · simp only [hij, ↓reduceIte]
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            by_cases hit : i < t
            · by_cases htj : t < j
              · exact absurd (lt_trans hit htj) hij
              · simp only [hit, htj, ↓reduceIte]
            · simp only [hit, ↓reduceIte]
  rw [hrhs, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hi1 : i.1 + 1 < M := Nat.lt_of_le_of_lt hij j.2
  let i1 : Fin M := ⟨i.1 + 1, hi1⟩
  have hle : i1 ≤ j := Nat.lt_iff_add_one_le.mp hij
  have htset :
      Finset.univ.filter (fun t : Fin M ↦ i < t ∧ t < j) =
        Finset.univ.filter (fun t : Fin M ↦ i1 ≤ t ∧ t < j) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, i1]
    omega
  have htel := sum_rpow_two_sub_one_mul_suffix (sys.minCuRate n) i1 j hle
  have htel' :
      1 + ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i < t ∧ t < j), w t * expSum t j =
        expSum i j := by
    dsimp only [w, expSum]
    rw [htset]
    exact htel
  calc
    expSum i j * w j * term j
      = (1 + ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i < t ∧ t < j), w t * expSum t j) *
          (w j * term j) := by
        rw [htel']
        ring
    _ = w j * term j +
          (∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i < t ∧ t < j), w t * expSum t j) *
            (w j * term j) := by ring

/-- Recursive optimal transmit power relation `p^*_i` for CU `i ∈ {1, ..., M - 1}` (Eq. `(15)`). -/
theorem optCuPowerOfInterf_rec (sys : NomaD2dSystem N M K)
    (interf : Fin M → ℝ) (n : Fin N) (i : Fin M) (_hi : i.1 + 1 < M) :
    sys.optCuPowerOfInterf interf n i =
      ((2 : ℝ) ^ sys.minCuRate n i - 1) *
        ((interf i + sys.noisePower) / sys.cuGain n i +
          ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i < t),
            sys.optCuPowerOfInterf interf n t) :=
  sys.optCuPowerOfInterf_eq_mul_denom interf n i

/-- Difference formula `p^*_i = S_i - S_{i+1}` relating individual optimal CU power to the
suffix sums `optCuPowerSuffixSum` (line 221 of `arXiv:1710.05149v1`). -/
theorem optCuPowerOfInterf_eq_sub_suffixSum (sys : NomaD2dSystem N M K)
    (interf : Fin M → ℝ) (n : Fin N) (i : Fin M) (hi : i.1 + 1 < M) :
    sys.optCuPowerOfInterf interf n i =
      sys.optCuPowerSuffixSum interf n i -
        sys.optCuPowerSuffixSum interf n ⟨i.1 + 1, hi⟩ := by
  rw [optCuPowerSuffixSum_def, optCuPowerSuffixSum_def]
  have hmem : i ∈ Finset.univ.filter (fun t : Fin M ↦ i ≤ t) := by simp
  have herase :
      (Finset.univ.filter (fun t : Fin M ↦ i ≤ t)).erase i =
        Finset.univ.filter (fun t : Fin M ↦ i < t) := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
    exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨ne_of_lt hlt, le_of_lt hlt⟩⟩
  have hsucc :
      Finset.univ.filter (fun t : Fin M ↦ (⟨i.1 + 1, hi⟩ : Fin M) ≤ t) =
        Finset.univ.filter (fun t : Fin M ↦ i < t) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]
    omega
  have hsplit := Finset.add_sum_erase
    (Finset.univ.filter (fun t : Fin M ↦ i ≤ t)) (sys.optCuPowerOfInterf interf n) hmem
  rw [herase] at hsplit
  rw [hsucc, ← hsplit]
  ring

/-- Suffix-sum recurrence `S_i = (2^{γ_i} - 1)(interf_i + σ^2)/|h_i|^2 + 2^{γ_i} S_{i+1}`
(Eq. `(16)`). -/
theorem optCuPowerSuffixSum_rec (sys : NomaD2dSystem N M K)
    (interf : Fin M → ℝ) (n : Fin N) (i : Fin M) (hi : i.1 + 1 < M) :
    sys.optCuPowerSuffixSum interf n i =
      ((2 : ℝ) ^ sys.minCuRate n i - 1) * ((interf i + sys.noisePower) / sys.cuGain n i) +
        (2 : ℝ) ^ sys.minCuRate n i * sys.optCuPowerSuffixSum interf n ⟨i.1 + 1, hi⟩ := by
  have hdiff := sys.optCuPowerOfInterf_eq_sub_suffixSum interf n i hi
  have hrec := sys.optCuPowerOfInterf_rec interf n i hi
  have hsucc :
      Finset.univ.filter (fun t : Fin M ↦ i < t) =
        Finset.univ.filter (fun t : Fin M ↦ (⟨i.1 + 1, hi⟩ : Fin M) ≤ t) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
    omega
  rw [hsucc, ← optCuPowerSuffixSum_def] at hrec
  linarith

/-- Explicit closed-form suffix sum `S_i = \sum_{t \ge i} p^*_t` (Eq. `(18)`). -/
theorem optCuPowerSuffixSum_eq (sys : NomaD2dSystem N M K)
    (interf : Fin M → ℝ) (n : Fin N) (i : Fin M) :
    sys.optCuPowerSuffixSum interf n i =
      ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i ≤ t),
        (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ i ≤ l ∧ l < t), sys.minCuRate n l) *
          ((2 : ℝ) ^ sys.minCuRate n t - 1) *
          ((interf t + sys.noisePower) / sys.cuGain n t) := by
  have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hmain : ∀ k : ℕ, k ≤ M - 1 → ∀ (hk : k < M),
      sys.optCuPowerSuffixSum interf n ⟨k, hk⟩ =
        ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ (⟨k, hk⟩ : Fin M) ≤ t),
          (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter
              (fun l : Fin M ↦ (⟨k, hk⟩ : Fin M) ≤ l ∧ l < t), sys.minCuRate n l) *
            ((2 : ℝ) ^ sys.minCuRate n t - 1) *
            ((interf t + sys.noisePower) / sys.cuGain n t) := by
    intro k hkM
    induction hkM using Nat.decreasingInduction with
    | self =>
      intro hk
      let last : Fin M := ⟨M - 1, hk⟩
      have hset : Finset.univ.filter (fun t : Fin M ↦ last ≤ t) = {last} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
          Fin.le_def, last]
        omega
      have hempty : Finset.univ.filter (fun l : Fin M ↦ last ≤ l ∧ l < last) = ∅ := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and, not_lt]
        exact fun h ↦ h
      rw [optCuPowerSuffixSum_def, hset, Finset.sum_singleton, Finset.sum_singleton, hempty,
        Finset.sum_empty, Real.rpow_zero, one_mul]
      exact sys.optCuPowerOfInterf_last interf n hM
    | of_succ k hkM ih =>
      intro hk
      have hk1 : k + 1 < M := by omega
      let x : Fin M := ⟨k, hk⟩
      let x1 : Fin M := ⟨k + 1, hk1⟩
      have hmem : x ∈ Finset.univ.filter (fun t : Fin M ↦ x ≤ t) := by simp
      have herase :
          (Finset.univ.filter (fun t : Fin M ↦ x ≤ t)).erase x =
            Finset.univ.filter (fun t : Fin M ↦ x1 ≤ t) := by
        ext t
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ne_iff_vne,
          Fin.le_def, x, x1]
        omega
      have hempty_x : Finset.univ.filter (fun l : Fin M ↦ x ≤ l ∧ l < x) = ∅ := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and, not_lt]
        exact fun h ↦ h
      have hsplit := Finset.add_sum_erase
        (Finset.univ.filter (fun t : Fin M ↦ x ≤ t))
        (fun t : Fin M ↦
          (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ x ≤ l ∧ l < t), sys.minCuRate n l) *
            ((2 : ℝ) ^ sys.minCuRate n t - 1) *
            ((interf t + sys.noisePower) / sys.cuGain n t))
        hmem
      rw [herase] at hsplit
      rw [sys.optCuPowerSuffixSum_rec interf n x hk1, ih hk1, ← hsplit, hempty_x,
        Finset.sum_empty, Real.rpow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hx1t : x1 ≤ t := (Finset.mem_filter.mp ht).2
      have hxt : x < t := by
        simp only [Fin.lt_def, Fin.le_def, x, x1] at hx1t ⊢
        omega
      have hmem_l : x ∈ Finset.univ.filter (fun l : Fin M ↦ x ≤ l ∧ l < t) := by
        simp [hxt]
      have herase_l :
          (Finset.univ.filter (fun l : Fin M ↦ x ≤ l ∧ l < t)).erase x =
            Finset.univ.filter (fun l : Fin M ↦ x1 ≤ l ∧ l < t) := by
        ext l
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ne_iff_vne,
          Fin.le_def, Fin.lt_def, x, x1]
        omega
      have hl_split := Finset.add_sum_erase
        (Finset.univ.filter (fun l : Fin M ↦ x ≤ l ∧ l < t)) (sys.minCuRate n) hmem_l
      rw [herase_l] at hl_split
      rw [← hl_split, Real.rpow_add (by norm_num)]
      ring
  exact hmain i.1 (Nat.le_sub_one_of_lt i.2) i.2

/-- Total optimal CU transmit power on subchannel `n` expressed via the cumulative rate weights
`gammaWeight` (Eq. `(20)` setup). -/
theorem sum_optCuPowerOfInterf_eq (sys : NomaD2dSystem N M K)
    (interf : Fin M → ℝ) (n : Fin N) :
    ∑ i : Fin M, sys.optCuPowerOfInterf interf n i =
      ∑ j : Fin M,
        sys.gammaWeight n j * ((interf j + sys.noisePower) / sys.cuGain n j) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · let z : Fin M := ⟨0, hM⟩
    have huniv : Finset.univ.filter (fun t : Fin M ↦ z ≤ t) = Finset.univ := by
      ext t
      simp [Fin.le_def, z]
    have hsum_eq :
        ∑ i : Fin M, sys.optCuPowerOfInterf interf n i = sys.optCuPowerSuffixSum interf n z := by
      rw [optCuPowerSuffixSum_def, huniv]
    rw [hsum_eq, sys.optCuPowerSuffixSum_eq interf n z, huniv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlset :
        Finset.univ.filter (fun l : Fin M ↦ z ≤ l ∧ l < j) =
          Finset.univ.filter (fun l : Fin M ↦ l < j) := by
      ext l
      simp [Fin.le_def, z]
    rw [hlset, gammaWeight_def]

/-- Under `optCuPower α q`, every CU `i` achieves exact target SINR `2^{γ^n_i} - 1`. -/
theorem optCuPower_cuSinr_eq (sys : NomaD2dSystem N M K)
    {α q : Fin N → Fin K → ℝ}
    (hα : ∀ n k, 0 ≤ α n k) (hq : ∀ n k, 0 ≤ q n k) (n : Fin N) (i : Fin M) :
    sys.cuSinr (sys.optCuPower α q) α q n i i = (2 : ℝ) ^ sys.minCuRate n i - 1 := by
  rw [cuSinr_def]
  have hci : 0 < sys.cuGain n i := sys.cuGain_pos n i
  have hS : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i < t), sys.optCuPower α q n t :=
    Finset.sum_nonneg fun t _ ↦ sys.optCuPower_nonneg (hα n) (hq n) t
  have hI : 0 ≤ ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i := by
    simpa [scInterf_def] using sys.scInterf_nonneg (hα n) (hq n) i
  have hσ : 0 < sys.noisePower := sys.noisePower_pos
  have hden :
      0 < sys.cuGain n i *
        ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i < t), sys.optCuPower α q n t +
        ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower := by positivity
  have hp :
      sys.optCuPower α q n i =
        ((2 : ℝ) ^ sys.minCuRate n i - 1) *
          ((sys.scInterf α q n i + sys.noisePower) / sys.cuGain n i +
            ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i < t), sys.optCuPower α q n t) := by
    rw [optCuPower_def]
    exact sys.optCuPowerOfInterf_eq_mul_denom (sys.scInterf α q n) n i
  rw [hp, scInterf_def]
  field_simp [hci.ne', hden.ne']
  ring

/-- Under `optCuPower α q`, every CU `i` satisfies its minimum rate requirement `(9)` with
equality: `R^n_{i → i} = γ^n_i`. -/
theorem optCuPower_cuRate_eq (sys : NomaD2dSystem N M K)
    {α q : Fin N → Fin K → ℝ}
    (hα : ∀ n k, 0 ≤ α n k) (hq : ∀ n k, 0 ≤ q n k) (n : Fin N) (i : Fin M) :
    sys.cuRate (sys.optCuPower α q) α q n i i = sys.minCuRate n i := by
  rw [cuRate_def, sys.optCuPower_cuSinr_eq hα hq n i,
    logb_two_one_add_rpow_two_sub_one]

/-- Componentwise minimality of `optCuPower α q`: any nonnegative CU power vector `p`
satisfying the minimum rate constraints `(9)` satisfies `optCuPower α q n i ≤ p n i` for all
`i : Fin M`. -/
theorem optCuPower_le_of_cuRate_ge (sys : NomaD2dSystem N M K)
    {p : Fin N → Fin M → ℝ} {α q : Fin N → Fin K → ℝ} {n : Fin N}
    (hp : ∀ i, 0 ≤ p n i) (hα : ∀ k, 0 ≤ α n k) (hq : ∀ k, 0 ≤ q n k)
    (hrate : ∀ i, sys.minCuRate n i ≤ sys.cuRate p α q n i i) (i : Fin M) :
    sys.optCuPower α q n i ≤ p n i := by
  have hmain : ∀ m : ℕ, m ≤ M → ∀ (j : Fin M), m ≤ j.1 → sys.optCuPower α q n j ≤ p n j := by
    intro m hmM
    induction hmM using Nat.decreasingInduction with
    | self =>
      intro j hjM
      omega
    | of_succ m hmM ih =>
      intro j hmj
      rcases Nat.eq_or_lt_of_le hmj with hjm | hgt
      · have hci : 0 < sys.cuGain n j := sys.cuGain_pos n j
        have hS : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t :=
          Finset.sum_nonneg fun t _ ↦ hp t
        have hI : 0 ≤ ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j := by
          simpa [scInterf_def] using sys.scInterf_nonneg hα hq j
        have hσ : 0 < sys.noisePower := sys.noisePower_pos
        have hden :
            0 < sys.cuGain n j * ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t +
              ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower := by positivity
        have hsinr_nonneg : 0 ≤ sys.cuSinr p α q n j j := by
          rw [cuSinr_def]
          exact div_nonneg (mul_nonneg (hp j) hci.le) hden.le
        have hrate_j := hrate j
        rw [cuRate_def, le_logb_two_one_add_iff hsinr_nonneg, cuSinr_def,
          le_div_iff₀ hden] at hrate_j
        have hgamma_nonneg : 0 ≤ (2 : ℝ) ^ sys.minCuRate n j - 1 :=
          (rpow_two_sub_one_pos (sys.minCuRate_pos n j)).le
        have hsum_le :
            ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), sys.optCuPower α q n t ≤
              ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t := by
          refine Finset.sum_le_sum fun t ht ↦ ih t ?_
          have hjt : j < t := (Finset.mem_filter.mp ht).2
          simp only [Fin.lt_def] at hjt
          omega
        have hopt :
            sys.optCuPower α q n j =
              ((2 : ℝ) ^ sys.minCuRate n j - 1) *
                ((sys.scInterf α q n j + sys.noisePower) / sys.cuGain n j +
                  ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t),
                    sys.optCuPower α q n t) := by
          rw [optCuPower_def]
          exact sys.optCuPowerOfInterf_eq_mul_denom (sys.scInterf α q n) n j
        have hbound :
            ((2 : ℝ) ^ sys.minCuRate n j - 1) *
              ((sys.scInterf α q n j + sys.noisePower) / sys.cuGain n j +
                ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t) ≤ p n j := by
          rw [← mul_le_mul_iff_of_pos_right hci, scInterf_def]
          have hrewrite :
              ((2 : ℝ) ^ sys.minCuRate n j - 1) *
                  ((∑ r : Fin K, α n r * q n r * sys.d2dToCuGain n r j + sys.noisePower) /
                      sys.cuGain n j +
                    ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t) *
                  sys.cuGain n j =
                ((2 : ℝ) ^ sys.minCuRate n j - 1) *
                  (sys.cuGain n j * ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t +
                    ∑ r : Fin K, α n r * q n r * sys.d2dToCuGain n r j + sys.noisePower) := by
            field_simp [hci.ne']
            ring
          rw [hrewrite]
          exact hrate_j
        calc
          sys.optCuPower α q n j
            = ((2 : ℝ) ^ sys.minCuRate n j - 1) *
                ((sys.scInterf α q n j + sys.noisePower) / sys.cuGain n j +
                  ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t),
                    sys.optCuPower α q n t) := hopt
          _ ≤ ((2 : ℝ) ^ sys.minCuRate n j - 1) *
                ((sys.scInterf α q n j + sys.noisePower) / sys.cuGain n j +
                  ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t) := by
                gcongr
          _ ≤ p n j := hbound
      · exact ih j hgt
  exact hmain 0 (Nat.zero_le M) i (Nat.zero_le i.1)

/-- Total CU transmit power on subchannel `n` is minimized by `optCuPower α q` among all
rate-feasible nonnegative CU power allocations. -/
theorem sum_optCuPower_le_of_cuRate_ge (sys : NomaD2dSystem N M K)
    {p : Fin N → Fin M → ℝ} {α q : Fin N → Fin K → ℝ} {n : Fin N}
    (hp : ∀ i, 0 ≤ p n i) (hα : ∀ k, 0 ≤ α n k) (hq : ∀ k, 0 ≤ q n k)
    (hrate : ∀ i, sys.minCuRate n i ≤ sys.cuRate p α q n i i) :
    ∑ i : Fin M, sys.optCuPower α q n i ≤ ∑ i : Fin M, p n i :=
  Finset.sum_le_sum fun i _ ↦ sys.optCuPower_le_of_cuRate_ge hp hα hq hrate i

/-- Replacing any rate-feasible CU power allocation `p` by `optCuPower α q` cannot decrease the
SINR of any D2D pair `k` on subchannel `n`. -/
theorem d2dSinr_le_optCuPower (sys : NomaD2dSystem N M K)
    {p : Fin N → Fin M → ℝ} {α q : Fin N → Fin K → ℝ} {n : Fin N}
    (hp : ∀ i, 0 ≤ p n i) (hα : ∀ k', 0 ≤ α n k') (hq : ∀ k', 0 ≤ q n k')
    (hrate : ∀ i, sys.minCuRate n i ≤ sys.cuRate p α q n i i) (k : Fin K) :
    sys.d2dSinr p q n k ≤ sys.d2dSinr (sys.optCuPower α q) q n k := by
  rw [d2dSinr_def, d2dSinr_def]
  have hnum : 0 ≤ q n k * sys.d2dGain n k := mul_nonneg (hq k) (sys.d2dGain_pos n k).le
  have hsum_opt : 0 ≤ ∑ i : Fin M, sys.optCuPower α q n i :=
    Finset.sum_nonneg fun i _ ↦ sys.optCuPower_nonneg hα hq i
  have hsum_le : ∑ i : Fin M, sys.optCuPower α q n i ≤ ∑ i : Fin M, p n i :=
    sys.sum_optCuPower_le_of_cuRate_ge hp hα hq hrate
  have hbg : 0 ≤ sys.bsToD2dGain n k := sys.bsToD2dGain_nonneg n k
  have hσ : 0 < sys.noisePower := sys.noisePower_pos
  have hden_opt : 0 < sys.bsToD2dGain n k * ∑ i : Fin M, sys.optCuPower α q n i +
      sys.noisePower := by positivity
  exact div_le_div_of_nonneg_left hnum hden_opt (by gcongr)

/-- Replacing any rate-feasible CU power allocation `p` by `optCuPower α q` cannot decrease the
achievable rate of any D2D pair `k` on subchannel `n`. -/
theorem d2dRate_le_optCuPower (sys : NomaD2dSystem N M K)
    {p : Fin N → Fin M → ℝ} {α q : Fin N → Fin K → ℝ} {n : Fin N}
    (hp : ∀ i, 0 ≤ p n i) (hα : ∀ k', 0 ≤ α n k') (hq : ∀ k', 0 ≤ q n k')
    (hrate : ∀ i, sys.minCuRate n i ≤ sys.cuRate p α q n i i) (k : Fin K) :
    sys.d2dRate p q n k ≤ sys.d2dRate (sys.optCuPower α q) q n k := by
  rw [d2dRate_def, d2dRate_def]
  have hsinr : sys.d2dSinr p q n k ≤ sys.d2dSinr (sys.optCuPower α q) q n k :=
    sys.d2dSinr_le_optCuPower hp hα hq hrate k
  have hnonneg : 0 ≤ sys.d2dSinr p q n k := by
    rw [d2dSinr_def]
    have hnum : 0 ≤ q n k * sys.d2dGain n k := mul_nonneg (hq k) (sys.d2dGain_pos n k).le
    have hsum : 0 ≤ ∑ i : Fin M, p n i := Finset.sum_nonneg fun i _ ↦ hp i
    have hbg : 0 ≤ sys.bsToD2dGain n k := sys.bsToD2dGain_nonneg n k
    have hσ : 0 < sys.noisePower := sys.noisePower_pos
    have hden : 0 < sys.bsToD2dGain n k * ∑ i : Fin M, p n i + sys.noisePower := by positivity
    exact div_nonneg hnum hden.le
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- Replacing any rate-feasible CU power allocation `p` by `optCuPower α q` cannot decrease the
total D2D sum-rate objective `p1Objective` of problem $\mathcal{P}1$. -/
theorem p1Objective_le_optCuPower (sys : NomaD2dSystem N M K)
    {p : Fin N → Fin M → ℝ} {α q : Fin N → Fin K → ℝ}
    (hp : ∀ n i, 0 ≤ p n i) (hα : ∀ n k, 0 ≤ α n k) (hq : ∀ n k, 0 ≤ q n k)
    (hrate : ∀ n i, sys.minCuRate n i ≤ sys.cuRate p α q n i i) :
    sys.p1Objective p α q ≤ sys.p1Objective (sys.optCuPower α q) α q := by
  rw [p1Objective_def, p1Objective_def]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (sys.d2dRate_le_optCuPower (hp n) (hα n) (hq n) (hrate n) k) (hα n k)

/-! ### 4. Exclusive Subchannel Assignment & Unassigned Subchannel Formulas -/

/-- When subchannel `n` is assigned exclusively to D2D pair `k`, the co-channel D2D interference
at CU `i` simplifies to `q^n_k |h^n_{k,i}|^2`. -/
theorem scInterf_eq_of_assigned (sys : NomaD2dSystem N M K)
    {α q : Fin N → Fin K → ℝ} {n : Fin N} {k : Fin K}
    (hk : α n k = 1) (hk' : ∀ k' ≠ k, α n k' = 0) (i : Fin M) :
    sys.scInterf α q n i = q n k * sys.d2dToCuGain n k i := by
  rw [scInterf_def, Finset.sum_eq_single k]
  · rw [hk, one_mul]
  · intro k' _ hne
    rw [hk' k' hne, zero_mul, zero_mul]
  · intro hnotmem
    exact absurd (Finset.mem_univ k) hnotmem

/-- When no D2D pair is assigned to subchannel `n`, the co-channel D2D interference at CU `i`
vanishes. -/
theorem scInterf_eq_zero_of_unassigned (sys : NomaD2dSystem N M K)
    {α q : Fin N → Fin K → ℝ} {n : Fin N}
    (hunassigned : ∀ k, α n k = 0) (i : Fin M) :
    sys.scInterf α q n i = 0 := by
  rw [scInterf_def]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [hunassigned k, zero_mul, zero_mul]

/-- When subchannel `n` is assigned exclusively to D2D pair `k`, `optCuPower α q n i` coincides
with `optCuPowerAssigned n k (q n k) i` (Eqs. `(14)` and `(19)`). -/
theorem optCuPowerAssigned_eq_optCuPower (sys : NomaD2dSystem N M K)
    {α q : Fin N → Fin K → ℝ} {n : Fin N} {k : Fin K}
    (hk : α n k = 1) (hk' : ∀ k' ≠ k, α n k' = 0) (i : Fin M) :
    sys.optCuPower α q n i = sys.optCuPowerAssigned n k (q n k) i := by
  rw [optCuPower_def, optCuPowerOfInterf_def, optCuPowerAssigned_def]
  have hterm : ∀ j : Fin M,
      (sys.scInterf α q n j + sys.noisePower) / sys.cuGain n j =
        q n k * sys.xiCoeff n k j + sys.deltaCoeff n j := by
    intro j
    rw [sys.scInterf_eq_of_assigned hk hk' j, xiCoeff_def, deltaCoeff_def]
    ring
  rw [hterm i]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hterm j]

/-- Total optimal CU power on subchannel `n` when assigned exclusively to D2D pair `k` with
power `q_k` (Eq. `(20)` left-hand side). -/
theorem optCuPowerAssigned_sum_eq (sys : NomaD2dSystem N M K)
    (n : Fin N) (k : Fin K) (q_k : ℝ) :
    ∑ i : Fin M, sys.optCuPowerAssigned n k q_k i =
      ∑ j : Fin M, sys.gammaWeight n j * (q_k * sys.xiCoeff n k j + sys.deltaCoeff n j) := by
  let interf : Fin M → ℝ := fun j ↦ q_k * sys.d2dToCuGain n k j
  have hterm : ∀ j : Fin M,
      (interf j + sys.noisePower) / sys.cuGain n j =
        q_k * sys.xiCoeff n k j + sys.deltaCoeff n j := by
    intro j
    dsimp only [interf]
    rw [xiCoeff_def, deltaCoeff_def]
    ring
  have heq : ∀ i : Fin M,
      sys.optCuPowerAssigned n k q_k i = sys.optCuPowerOfInterf interf n i := by
    intro i
    rw [optCuPowerAssigned_def, optCuPowerOfInterf_def, hterm i]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hterm j]
  simp_rw [heq, sys.sum_optCuPowerOfInterf_eq interf n, hterm]

/-- Total optimal CU power on subchannel `n` when no D2D pair is assigned to `n`. -/
theorem sum_optCuPower_eq_of_unassigned (sys : NomaD2dSystem N M K)
    {α q : Fin N → Fin K → ℝ} {n : Fin N}
    (hunassigned : ∀ k, α n k = 0) :
    ∑ i : Fin M, sys.optCuPower α q n i =
      ∑ j : Fin M, sys.gammaWeight n j * sys.deltaCoeff n j := by
  simp_rw [optCuPower_def]
  rw [sys.sum_optCuPowerOfInterf_eq (sys.scInterf α q n) n]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sys.scInterf_eq_zero_of_unassigned hunassigned j, zero_add, deltaCoeff_def]

end Papers.arxiv_1710_05149.NomaD2dSystem

end
