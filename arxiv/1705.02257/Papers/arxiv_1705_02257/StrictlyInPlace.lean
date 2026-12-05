module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Axtmann, Sascha Witt, Daniel
   Ferizovic, Peter Sanders, "In-place Parallel Super Scalar Samplesort (IPS$^4$o)",
   arXiv:1705.02257, https://arxiv.org/abs/1705.02257. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1705_02257.Defs
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From Almost In-Place to Strictly In-Place: Recursion Elimination

This module formalizes Section 4.6 (*From Almost In-Place to Strictly In-Place*,
`main.tex:479-495`) of Axtmann, Witt, Ferizovic, and Sanders, *In-place Parallel Super Scalar
Samplesort (IPS$^4$o)* (`arXiv:1705.02257`):

* **Bucket-marking & `searchNextLargest` (`main.tex:483-486`)**: By storing the maximum element
  of each bucket in its first entry `A[i]`, the predicate `m ↦ A[i] < A[m]` becomes monotone on
  `[i + 1, n)` even though individual buckets are unsorted. Exponential search followed by binary
  search (`searchNextLargest`) therefore finds the exact boundary `j` of the current bucket in
  `O(log (j - i))` element comparisons (returning `n` in 0-based indexing, corresponding to `n + 1`
  in 1-based pseudocode, for the last bucket).
* **Constant-space iterative sorting loop (`main.tex:488-495`)**: Formalizes the `while i < n`
  loop maintaining only two scalar boundary indices `(i, j)` (zero recursion stack), proving
  termination, permutation preservation, and full sortedness on arbitrary `[LinearOrder α]` inputs
  (including duplicate keys).

## Main definitions

* `Papers.arxiv_1705_02257.binarySearchFirstGt`, `expBracket`, `searchNextLargest`:
  exponential + binary search for the next bucket boundary, returning `(index, comparisons)`.
* `Papers.arxiv_1705_02257.markBucketMax`, `partitionMarked`, `IsMarkedBuckets`,
  `strictlyInPlaceLoop`, `strictlyInPlaceSort`: bucket-maximum marking and constant-space
  iterative strictly-in-place samplesort.

## Main results

* `Papers.arxiv_1705_02257.searchNextLargest_spec`: exact recovery of the bucket boundary `j`
  together with the logarithmic comparison bound `≤ 2 * Nat.log 2 (j - i) + 4`.
* `Papers.arxiv_1705_02257.strictlyInPlaceSort_correct`: full correctness (sortedness and
  permutation preservation) of constant-space recursion elimination on arbitrary inputs.
-/

public section

namespace Papers.arxiv_1705_02257

/-! ### Exponential + Binary Search (`searchNextLargest`, `main.tex:484-486`) -/

/-- Binary search on `[lo, hi]` for the smallest index `m ∈ [lo, hi]` satisfying `pivot < A m`
(returning `hi` if no index `< hi` satisfies `pivot < A m`), returning `(index, comparisons)`. -/
@[expose] def binarySearchFirstGt {α : Type*} [LT α] [DecidableLT α] {n : ℕ} (A : Fin n → α)
    (pivot : α) (lo hi : ℕ) (hhi : hi ≤ n) : ℕ × ℕ :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    have hmid_lt : mid < n := by omega
    if pivot < A ⟨mid, hmid_lt⟩ then
      let res := binarySearchFirstGt A pivot lo mid (by omega)
      (res.1, res.2 + 1)
    else
      let res := binarySearchFirstGt A pivot (mid + 1) hi hhi
      (res.1, res.2 + 1)
  else
    (lo, 0)
termination_by hi - lo

/-- Exactness of `binarySearchFirstGt`: whenever `pivot < A m` switches from `false` to `true` at
`j ∈ [lo, hi]`, binary search returns `j`. -/
theorem binarySearchFirstGt_eq {α : Type*} [LinearOrder α] {n : ℕ} (A : Fin n → α) (pivot : α) :
    ∀ (d lo hi j : ℕ) (hhi : hi ≤ n), hi - lo = d → lo ≤ j → j ≤ hi →
      (∀ (m : Fin n), lo ≤ m.1 → m.1 < j → A m ≤ pivot) →
      (∀ (m : Fin n), j ≤ m.1 → m.1 < hi → pivot < A m) →
      (binarySearchFirstGt A pivot lo hi hhi).1 = j := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro lo hi j hhi hd hloj hjhi hle hgt
    unfold binarySearchFirstGt
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      set mid := lo + (hi - lo) / 2
      have hmid_lt : mid < n := by omega
      by_cases hcmp : pivot < A ⟨mid, hmid_lt⟩
      · have hstep : (if pivot < A ⟨mid, hmid_lt⟩ then
            let res := binarySearchFirstGt A pivot lo mid (by omega)
            (res.1, res.2 + 1)
          else
            let res := binarySearchFirstGt A pivot (mid + 1) hi hhi
            (res.1, res.2 + 1)).1 = (binarySearchFirstGt A pivot lo mid (by omega)).1 := by
          simp [hcmp]
        change (if pivot < A ⟨mid, hmid_lt⟩ then
            let res := binarySearchFirstGt A pivot lo mid (by omega)
            (res.1, res.2 + 1)
          else
            let res := binarySearchFirstGt A pivot (mid + 1) hi hhi
            (res.1, res.2 + 1)).1 = j
        rw [hstep]
        have hj_le_mid : j ≤ mid := by
          by_contra h
          have hltm : mid < j := lt_of_not_ge h
          have := hle ⟨mid, hmid_lt⟩ (by dsimp only; omega) hltm
          exact not_lt_of_ge this hcmp
        exact ih (mid - lo) (by omega) lo mid j (by omega) rfl hloj hj_le_mid hle
          (fun m hm1 hm2 ↦ hgt m hm1 (by omega))
      · have hstep : (if pivot < A ⟨mid, hmid_lt⟩ then
            let res := binarySearchFirstGt A pivot lo mid (by omega)
            (res.1, res.2 + 1)
          else
            let res := binarySearchFirstGt A pivot (mid + 1) hi hhi
            (res.1, res.2 + 1)).1 = (binarySearchFirstGt A pivot (mid + 1) hi hhi).1 := by
          simp [hcmp]
        change (if pivot < A ⟨mid, hmid_lt⟩ then
            let res := binarySearchFirstGt A pivot lo mid (by omega)
            (res.1, res.2 + 1)
          else
            let res := binarySearchFirstGt A pivot (mid + 1) hi hhi
            (res.1, res.2 + 1)).1 = j
        rw [hstep]
        have hmid_lt_j : mid < j := by
          by_contra h
          have hle_m : j ≤ mid := le_of_not_gt h
          have := hgt ⟨mid, hmid_lt⟩ (by dsimp only; omega) (by dsimp only; omega)
          exact hcmp this
        exact ih (hi - (mid + 1)) (by omega) (mid + 1) hi j hhi rfl (by omega) hjhi
          (fun m hm1 hm2 ↦ hle m (by omega) hm2) hgt
    · simp only [hlt, ↓reduceDIte]
      omega

/-- Comparison count bound for `binarySearchFirstGt`: at most `Nat.log 2 (hi - lo) + 1`
comparisons whenever `lo < hi` (and `0` when `hi ≤ lo`). -/
theorem binarySearchFirstGt_comps_le {α : Type*} [LT α] [DecidableLT α] {n : ℕ}
    (A : Fin n → α) (pivot : α) :
    ∀ (d lo hi : ℕ) (hhi : hi ≤ n), hi - lo = d →
      (binarySearchFirstGt A pivot lo hi hhi).2 ≤
        if lo < hi then Nat.log 2 (hi - lo) + 1 else 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro lo hi hhi hd
    unfold binarySearchFirstGt
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      set mid := lo + (hi - lo) / 2
      have hmid_lt : mid < n := by omega
      by_cases hcmp : pivot < A ⟨mid, hmid_lt⟩
      · have hstep : (if pivot < A ⟨mid, hmid_lt⟩ then
            let res := binarySearchFirstGt A pivot lo mid (by omega)
            (res.1, res.2 + 1)
          else
            let res := binarySearchFirstGt A pivot (mid + 1) hi hhi
            (res.1, res.2 + 1)).2 = (binarySearchFirstGt A pivot lo mid (by omega)).2 + 1 := by
          simp [hcmp]
        change (if pivot < A ⟨mid, hmid_lt⟩ then
            let res := binarySearchFirstGt A pivot lo mid (by omega)
            (res.1, res.2 + 1)
          else
            let res := binarySearchFirstGt A pivot (mid + 1) hi hhi
            (res.1, res.2 + 1)).2 ≤ Nat.log 2 (hi - lo) + 1
        rw [hstep]
        have hsub := ih (mid - lo) (by omega) lo mid (by omega) rfl
        by_cases hlt' : lo < mid
        · simp only [hlt', ↓reduceIte] at hsub
          have hhalf : mid - lo ≤ (hi - lo) / 2 := by omega
          have hlog_le : Nat.log 2 (mid - lo) ≤ Nat.log 2 ((hi - lo) / 2) :=
            Nat.log_mono_right hhalf
          have hlog_div : Nat.log 2 ((hi - lo) / 2) + 1 = Nat.log 2 (hi - lo) := by
            have hge2 : 2 ≤ hi - lo := by omega
            have hlog := Nat.log_div_base 2 (hi - lo)
            have hpos : 1 ≤ Nat.log 2 (hi - lo) :=
              (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by simpa using hge2)
            omega
          omega
        · simp only [hlt', ↓reduceIte] at hsub
          omega
      · have hstep : (if pivot < A ⟨mid, hmid_lt⟩ then
            let res := binarySearchFirstGt A pivot lo mid (by omega)
            (res.1, res.2 + 1)
          else
            let res := binarySearchFirstGt A pivot (mid + 1) hi hhi
            (res.1, res.2 + 1)).2 = (binarySearchFirstGt A pivot (mid + 1) hi hhi).2 + 1 := by
          simp [hcmp]
        change (if pivot < A ⟨mid, hmid_lt⟩ then
            let res := binarySearchFirstGt A pivot lo mid (by omega)
            (res.1, res.2 + 1)
          else
            let res := binarySearchFirstGt A pivot (mid + 1) hi hhi
            (res.1, res.2 + 1)).2 ≤ Nat.log 2 (hi - lo) + 1
        rw [hstep]
        have hsub := ih (hi - (mid + 1)) (by omega) (mid + 1) hi hhi rfl
        by_cases hlt' : mid + 1 < hi
        · simp only [hlt', ↓reduceIte] at hsub
          have hhalf : hi - (mid + 1) ≤ (hi - lo) / 2 := by omega
          have hlog_le : Nat.log 2 (hi - (mid + 1)) ≤ Nat.log 2 ((hi - lo) / 2) :=
            Nat.log_mono_right hhalf
          have hlog_div : Nat.log 2 ((hi - lo) / 2) + 1 = Nat.log 2 (hi - lo) := by
            have hge2 : 2 ≤ hi - lo := by omega
            have hlog := Nat.log_div_base 2 (hi - lo)
            have hpos : 1 ≤ Nat.log 2 (hi - lo) :=
              (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by simpa using hge2)
            omega
          omega
        · simp only [hlt', ↓reduceIte] at hsub
          omega
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      exact le_rfl

/-- Exponential bracketing phase starting at `base = i + 1` with step `step = 2 ^ k`: doubles
`step` until `base + step ≥ n` or `pivot < A[base + step - 1]`, returning `(lo, hi, comps)`. -/
@[expose] def expBracket {α : Type*} [LT α] [DecidableLT α] {n : ℕ} (A : Fin n → α) (pivot : α)
    (base prevStep step : ℕ) (hstep : 0 < step) : ℕ × ℕ × ℕ :=
  if hlt : base + step ≤ n then
    have hidx : base + step - 1 < n := by omega
    if pivot < A ⟨base + step - 1, hidx⟩ then
      (base + prevStep, base + step, 1)
    else
      if base + step = n then
        (n, n, 1)
      else
        let res := expBracket A pivot base step (2 * step) (by omega)
        (res.1, res.2.1, res.2.2 + 1)
  else
    (base + prevStep, n, 0)
termination_by n - (base + step)

/-- Complete exponential + binary search `searchNextLargest` (`main.tex:484-486`): given `i < n`,
searches `A[i+1..n-1]` for the first index `j` with `A[i] < A[j]`, returning `(j, comps)` with
`j = n` if no larger element exists. -/
@[expose] def searchNextLargest {α : Type*} [LT α] [DecidableLT α] {n : ℕ} (A : Fin n → α)
    (i : ℕ) (hi : i < n) : ℕ × ℕ :=
  let pivot := A ⟨i, hi⟩
  let bracket := expBracket A pivot (i + 1) 0 1 (by decide)
  let lo := bracket.1
  let hiB := min bracket.2.1 n
  let bs := binarySearchFirstGt A pivot lo hiB (Nat.min_le_right _ _)
  (bs.1, bracket.2.2 + bs.2)

private theorem expBracket_pow_spec {α : Type*} [LinearOrder α] {n : ℕ} (A : Fin n → α)
    (pivot : α) (base j : ℕ) (hjb : base ≤ j) (hjn : j ≤ n)
    (hle : ∀ (m : Fin n), base ≤ m.1 → m.1 < j → A m ≤ pivot)
    (hgt : ∀ (m : Fin n), j ≤ m.1 → pivot < A m) :
    ∀ (rem k : ℕ),
      let step := 2 ^ k
      let prevStep := if k = 0 then 0 else 2 ^ (k - 1)
      n - (base + step) = rem →
      prevStep ≤ j - base →
      let res := expBracket A pivot base prevStep step (Nat.pow_pos (by decide))
      base ≤ res.1 ∧ res.1 ≤ j ∧ j ≤ res.2.1 ∧ res.2.1 ≤ n ∧
      res.2.1 - res.1 ≤ max 1 (2 * (j - base)) ∧
      res.2.2 ≤ Nat.log 2 (max 1 (j - base)) + 2 - k := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro k
    dsimp only
    intro hrem hprev
    unfold expBracket
    by_cases hlt : base + 2 ^ k ≤ n
    · simp only [hlt, ↓reduceDIte]
      have hidx : base + 2 ^ k - 1 < n := by
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        omega
      by_cases hcmp : pivot < A ⟨base + 2 ^ k - 1, hidx⟩
      · simp only [hcmp, ↓reduceIte]
        have hj_le : j ≤ base + 2 ^ k - 1 := by
          by_contra h
          have hltm : base + 2 ^ k - 1 < j := lt_of_not_ge h
          have hge_b : base ≤ (⟨base + 2 ^ k - 1, hidx⟩ : Fin n).1 := by
            have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
            dsimp only; omega
          exact not_lt_of_ge (hle ⟨base + 2 ^ k - 1, hidx⟩ hge_b hltm) hcmp
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte, pow_zero, add_zero] at hprev ⊢
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        · simp only [hk0, ↓reduceIte] at hprev ⊢
          have hpow_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
            have hk1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk1, pow_succ]
            ring
          have hlog_ge : k - 1 ≤ Nat.log 2 (max 1 (j - base)) := by
            have h1 : 2 ^ (k - 1) ≤ max 1 (j - base) := le_trans hprev (le_max_right _ _)
            exact (Nat.le_log_iff_pow_le (by decide) (by omega)).2 h1
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · simp only [hcmp, ↓reduceIte]
        by_cases heqn : base + 2 ^ k = n
        · simp only [heqn, ↓reduceIte]
          have hj_eq : j = n := by
            by_contra hne
            have hjlt : j ≤ (⟨base + 2 ^ k - 1, hidx⟩ : Fin n).1 := by dsimp only; omega
            exact hcmp (hgt ⟨base + 2 ^ k - 1, hidx⟩ hjlt)
          have hlog_ge : k ≤ Nat.log 2 (max 1 (j - base)) := by
            have h1 : 2 ^ k ≤ max 1 (j - base) := by omega
            exact (Nat.le_log_iff_pow_le (by decide) (by omega)).2 h1
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        · simp only [heqn, ↓reduceIte]
          have hstep_le_j : 2 ^ k ≤ j - base := by
            by_contra h
            have hjle : j ≤ (⟨base + 2 ^ k - 1, hidx⟩ : Fin n).1 := by dsimp only; omega
            exact hcmp (hgt ⟨base + 2 ^ k - 1, hidx⟩ hjle)
          have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
          have hrem_lt : n - (base + 2 ^ (k + 1)) < rem := by
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
            omega
          have hrec := ih (n - (base + 2 ^ (k + 1))) hrem_lt (k + 1) rfl (by simpa using hstep_le_j)
          have hpow_succ : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
          have heq_call : expBracket A pivot base (2 ^ k) (2 * 2 ^ k) (by omega) =
              expBracket A pivot base (if k + 1 = 0 then 0 else 2 ^ (k + 1 - 1)) (2 ^ (k + 1))
                (Nat.pow_pos (by decide)) := by
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            congr 1
          rw [heq_call]
          have hlog_ge : k ≤ Nat.log 2 (max 1 (j - base)) := by
            have h1 : 2 ^ k ≤ max 1 (j - base) := le_trans hstep_le_j (le_max_right _ _)
            exact (Nat.le_log_iff_pow_le (by decide) (by omega)).2 h1
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
          have hrc := hrec.2.2.2.2.2
          omega
    · simp only [hlt, ↓reduceDIte]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, add_zero] at hprev ⊢
        refine ⟨by omega, by omega, by omega, le_rfl, by omega, by omega⟩
      · simp only [hk0, ↓reduceIte] at hprev ⊢
        have hpow_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, pow_succ]
          ring
        refine ⟨by omega, by omega, by omega, le_rfl, by omega, by omega⟩

/-- **Exactness and Logarithmic Complexity of `searchNextLargest` (`main.tex:483-486`)**:
If `A[i]` is the maximum of the current bucket `[i, j)` (`i < j ≤ n`) and every element in `[j, n)`
is strictly larger than `A[i]`, then:
1. `(searchNextLargest A i hi).1 = j` (exact bucket boundary; equals `n` for the last bucket).
2. `(searchNextLargest A i hi).2 ≤ 2 * Nat.log 2 (j - i) + 4` (logarithmic in bucket size `j - i`).
-/
theorem searchNextLargest_spec {α : Type*} [LinearOrder α] {n : ℕ} (A : Fin n → α)
    {i j : ℕ} (hi : i < n) (hij : i < j) (hjn : j ≤ n)
    (hmax : ∀ (m : Fin n), i ≤ m.1 → m.1 < j → A m ≤ A ⟨i, hi⟩)
    (hsep : ∀ (m : Fin n), j ≤ m.1 → A ⟨i, hi⟩ < A m) :
    (searchNextLargest A i hi).1 = j ∧
    (searchNextLargest A i hi).2 ≤ 2 * Nat.log 2 (j - i) + 4 := by
  unfold searchNextLargest
  dsimp only
  have hbr := expBracket_pow_spec A (A ⟨i, hi⟩) (i + 1) j (by omega) hjn
    (fun m hm1 hm2 ↦ hmax m (by omega) hm2) hsep (n - (i + 1 + 1)) 0 rfl (by simp)
  simp only [↓reduceIte, pow_zero, Nat.sub_zero] at hbr
  set bracket := expBracket A (A ⟨i, hi⟩) (i + 1) 0 1 (by decide)
  have hbr_ge : i + 1 ≤ bracket.1 := hbr.1
  have hbr_le : bracket.1 ≤ j := hbr.2.1
  have hbr_j : j ≤ bracket.2.1 := hbr.2.2.1
  have hbr_n : bracket.2.1 ≤ n := hbr.2.2.2.1
  have hbr_span : bracket.2.1 - bracket.1 ≤ max 1 (2 * (j - (i + 1))) := hbr.2.2.2.2.1
  have hbr_c : bracket.2.2 ≤ Nat.log 2 (max 1 (j - (i + 1))) + 2 := hbr.2.2.2.2.2
  have hmin_eq : min bracket.2.1 n = bracket.2.1 := Nat.min_eq_left hbr_n
  have hbs_eq : (binarySearchFirstGt A (A ⟨i, hi⟩) bracket.1 (min bracket.2.1 n)
      (Nat.min_le_right _ _)).1 = j := by
    refine binarySearchFirstGt_eq A (A ⟨i, hi⟩) (min bracket.2.1 n - bracket.1)
      bracket.1 (min bracket.2.1 n) j (Nat.min_le_right _ _) rfl hbr_le (by omega)
      (fun m hm1 hm2 ↦ hmax m (by omega) hm2) (fun m hm1 _ ↦ hsep m hm1)
  have hbs_comps := binarySearchFirstGt_comps_le A (A ⟨i, hi⟩)
    (min bracket.2.1 n - bracket.1) bracket.1 (min bracket.2.1 n) (Nat.min_le_right _ _) rfl
  refine ⟨hbs_eq, ?_⟩
  change bracket.2.2 + (binarySearchFirstGt A (A ⟨i, hi⟩) bracket.1 (min bracket.2.1 n)
    (Nat.min_le_right _ _)).2 ≤ 2 * Nat.log 2 (j - i) + 4
  have hmax_le : max 1 (j - (i + 1)) ≤ j - i := by omega
  have hlog1 : Nat.log 2 (max 1 (j - (i + 1))) ≤ Nat.log 2 (j - i) := Nat.log_mono_right hmax_le
  have hspan : min bracket.2.1 n - bracket.1 ≤ 2 * (j - i) := by
    rw [hmin_eq]
    omega
  have hlog2 : Nat.log 2 (min bracket.2.1 n - bracket.1) ≤ Nat.log 2 (j - i) + 1 := by
    have h1 := Nat.log_mono_right (b := 2) hspan
    have h2 : Nat.log 2 (2 * (j - i)) = Nat.log 2 (j - i) + 1 := by
      rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
    omega
  by_cases hlt : bracket.1 < min bracket.2.1 n
  · simp only [hlt, ↓reduceIte] at hbs_comps
    omega
  · simp only [hlt, ↓reduceIte] at hbs_comps
    omega

/-! ### Section 4.6: Constant-Space Iterative Sorting Loop (`main.tex:488-495`) -/

/-- Place the maximum element of a non-empty list in its first entry (`main.tex:483`). -/
@[expose] def markBucketMax {α : Type*} [LinearOrder α] : List α → List α
  | [] => []
  | x :: xs =>
    let m := (x :: xs).foldl max x
    m :: (x :: xs).erase m

theorem foldl_max_ge_init {α : Type*} [LinearOrder α] (L : List α) (a : α) :
    a ≤ L.foldl max a := by
  induction L generalizing a with
  | nil => exact le_rfl
  | cons b tl ih =>
    exact (le_max_left a b).trans (ih (max a b))

theorem foldl_max_ge_mem {α : Type*} [LinearOrder α] (L : List α) (a x : α)
    (hx : x ∈ L) : x ≤ L.foldl max a := by
  induction L generalizing a with
  | nil => simp at hx
  | cons b tl ih =>
    rcases List.mem_cons.1 hx with rfl | htl
    · exact (le_max_right a x).trans (foldl_max_ge_init tl (max a x))
    · exact ih (max a b) htl

theorem foldl_max_mem {α : Type*} [LinearOrder α] (L : List α) (a : α) :
    L.foldl max a = a ∨ L.foldl max a ∈ L := by
  induction L generalizing a with
  | nil => exact Or.inl rfl
  | cons b tl ih =>
    rcases ih (max a b) with h | h
    · rw [List.foldl_cons, h]
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; exact Or.inr List.mem_cons_self
      · rw [max_eq_left hba]; exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem b h)

/-- `markBucketMax L` is a permutation of `L`. -/
theorem markBucketMax_perm {α : Type*} [LinearOrder α] (L : List α) :
    (markBucketMax L).Perm L := by
  cases L with
  | nil => exact List.Perm.refl []
  | cons x xs =>
    unfold markBucketMax
    dsimp only
    have hmem : (x :: xs).foldl max x ∈ x :: xs := by
      rcases foldl_max_mem (x :: xs) x with h | h
      · rw [h]; exact List.mem_cons_self
      · exact h
    exact (List.perm_cons_erase hmem).symm

/-- `markBucketMax` preserves non-emptiness and places the bucket maximum at the head
(`main.tex:483`). -/
theorem markBucketMax_spec {α : Type*} [LinearOrder α] {L : List α} (hL : L ≠ []) :
    ∃ hne : markBucketMax L ≠ [], ∀ y ∈ markBucketMax L, y ≤ (markBucketMax L).head hne := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons x xs =>
    refine ⟨by simp [markBucketMax], ?_⟩
    intro y hy
    have hmem : y ∈ x :: xs := (markBucketMax_perm (x :: xs)).subset hy
    simpa [markBucketMax] using foldl_max_ge_mem (x :: xs) x y hmem

/-- Strict bucket partition of `B` into `{e < m}` and `{e = m}` (where `m = max B`), with each
non-empty resulting sub-bucket marked by storing its maximum at its first entry (`main.tex:483`).
-/
@[expose] def partitionMarked {α : Type*} [LinearOrder α] (B : List α) : List α :=
  match B with
  | [] => []
  | x :: xs =>
    let m := (x :: xs).foldl max x
    let ltPart := (x :: xs).filter (fun e ↦ decide (e < m))
    let eqPart := (x :: xs).filter (fun e ↦ decide (e = m))
    markBucketMax ltPart ++ markBucketMax eqPart

/-- `partitionMarked B` is a permutation of `B`. -/
theorem partitionMarked_perm {α : Type*} [LinearOrder α] (B : List α) :
    (partitionMarked B).Perm B := by
  cases B with
  | nil => exact List.Perm.refl []
  | cons x xs =>
    unfold partitionMarked
    dsimp only
    set m := (x :: xs).foldl max x
    have hlt_perm := markBucketMax_perm ((x :: xs).filter (fun e ↦ decide (e < m)))
    have heq_perm := markBucketMax_perm ((x :: xs).filter (fun e ↦ decide (e = m)))
    refine (hlt_perm.append heq_perm).trans ?_
    have hpart : ∀ (L : List α), (∀ e ∈ L, e ≤ m) →
        (L.filter (fun e ↦ decide (e < m)) ++ L.filter (fun e ↦ decide (e = m))).Perm L := by
      intro L
      induction L with
      | nil => intro _; exact List.Perm.refl []
      | cons a tl ih =>
        intro hle
        have ha : a ≤ m := hle a List.mem_cons_self
        have htl : ∀ e ∈ tl, e ≤ m := fun e he ↦ hle e (List.mem_cons_of_mem a he)
        rcases lt_or_eq_of_le ha with halt | rfl
        · have hne : ¬ (a = m) := ne_of_lt halt
          simp only [List.filter_cons, decide_eq_true_eq, halt, ↓reduceIte, hne, List.cons_append]
          exact List.Perm.cons a (ih htl)
        · simp only [List.filter_cons, decide_eq_true_eq, lt_irrefl, ↓reduceIte]
          exact List.perm_middle.trans (List.Perm.cons m (ih htl))
    exact hpart (x :: xs) (fun e he ↦ foldl_max_ge_mem (x :: xs) x e he)

/-- List wrapper for `searchNextLargest` returning the boundary index `j ∈ (i, L.length]`. -/
@[expose] def listSearchNextLargest {α : Type*} [LT α] [DecidableLT α] (L : List α)
    (i : ℕ) (hi : i < L.length) : ℕ :=
  (searchNextLargest (fun p : Fin L.length ↦ L[p.1]'p.2) i hi).1

/-- Marked-bucket decomposition predicate: every bucket `B ∈ bs` is non-empty with its maximum
stored in `B.head`, and every element of an earlier bucket is strictly smaller than every element
of every later bucket (`main.tex:483-486`). -/
@[expose] def IsMarkedBuckets {α : Type*} [LinearOrder α] (bs : List (List α)) : Prop :=
  (∀ B ∈ bs, ∃ hne : B ≠ [], ∀ x ∈ B, x ≤ B.head hne) ∧
  bs.Pairwise (fun B₁ B₂ ↦ ∀ x ∈ B₁, ∀ y ∈ B₂, x < y)

/-- Invariant of the constant-space iterative sorting loop (`main.tex:488-495`) at cursor `i`:
the prefix `L.take i` is sorted and `≤` every element of `L.drop i`, and the suffix `L.drop i`
is the flattening of a marked-bucket sequence `bs`. -/
structure StrictlyInPlaceInv {α : Type*} [LinearOrder α] (orig L : List α) (i : ℕ) : Prop where
  /-- Current array is a permutation of the original input. -/
  perm : L.Perm orig
  /-- Cursor stays within bounds `i ≤ L.length`. -/
  i_le : i ≤ L.length
  /-- Prefix `[0, i)` is sorted. -/
  prefix_sorted : (L.take i).Pairwise (· ≤ ·)
  /-- Every element in `[0, i)` is `≤` every element in `[i, n)`. -/
  prefix_le_suffix : ∀ x ∈ L.take i, ∀ y ∈ L.drop i, x ≤ y
  /-- Suffix `[i, n)` is partitioned into non-empty strictly-separated max-marked buckets. -/
  suffix_marked : ∃ bs : List (List α), L.drop i = bs.flatten ∧ IsMarkedBuckets bs

theorem searchNextLargest_of_marked {α : Type*} [LinearOrder α] {L : List α} {i : ℕ}
    (hi : i < L.length) {B : List α} {rest : List (List α)}
    (hdrop : L.drop i = (B :: rest).flatten) (hmb : IsMarkedBuckets (B :: rest)) :
    listSearchNextLargest L i hi = i + B.length := by
  have ⟨hB_ne, hB_max⟩ := hmb.1 B List.mem_cons_self
  have hB_pos : 0 < B.length := List.length_pos_of_ne_nil hB_ne
  have hdrop_len : (L.drop i).length = B.length + rest.flatten.length := by
    rw [hdrop, List.flatten_cons, List.length_append]
  have hjn : i + B.length ≤ L.length := by
    rw [List.length_drop] at hdrop_len
    omega
  have hhead_eq : L[i]'hi = B.head hB_ne := by
    have h0 : 0 < (L.drop i).length := by omega
    have h1 : (L.drop i)[0]'h0 = L[i]'hi := by simp
    have h2 : (L.drop i)[0]'h0 =
        (B ++ rest.flatten)[0]'(by rwa [← List.flatten_cons, ← hdrop]) := by
      simp [hdrop]
    rw [← h1, h2, List.getElem_append_left hB_pos, List.head_eq_getElem_zero]
  have hspec := searchNextLargest_spec (fun p : Fin L.length ↦ L[p.1]'p.2) hi (by omega) hjn
    (fun m hm1 hm2 ↦ by
      have hm_drop : m.1 - i < (L.drop i).length := by rw [List.length_drop]; omega
      have hget1 : L[m.1]'m.2 = (L.drop i)[m.1 - i]'hm_drop := by
        simp [Nat.add_sub_of_le hm1]
      have hget2 : (L.drop i)[m.1 - i]'hm_drop =
          (B ++ rest.flatten)[m.1 - i]'(by rwa [← List.flatten_cons, ← hdrop]) := by
        simp [hdrop]
      have hmem : L[m.1]'m.2 ∈ B := by
        rw [hget1, hget2, List.getElem_append_left (by omega)]
        exact List.getElem_mem (by omega)
      rw [hhead_eq]
      exact hB_max _ hmem)
    (fun m hm1 ↦ by
      have hm_drop : m.1 - i < (L.drop i).length := by rw [List.length_drop]; omega
      have hget1 : L[m.1]'m.2 = (L.drop i)[m.1 - i]'hm_drop := by
        simp [Nat.add_sub_of_le (by omega : i ≤ m.1)]
      have hget2 : (L.drop i)[m.1 - i]'hm_drop =
          (B ++ rest.flatten)[m.1 - i]'(by rwa [← List.flatten_cons, ← hdrop]) := by
        simp [hdrop]
      have hmem_rest : L[m.1]'m.2 ∈ rest.flatten := by
        rw [hget1, hget2, List.getElem_append_right (by omega)]
        exact List.getElem_mem (by
          have hlen : (B ++ rest.flatten).length = B.length + rest.flatten.length :=
            List.length_append
          omega)
      rcases List.mem_flatten.1 hmem_rest with ⟨B₂, hB₂_mem, hmem_B₂⟩
      have hpw := (List.pairwise_cons.1 hmb.2).1 B₂ hB₂_mem
      rw [hhead_eq]
      exact hpw (B.head hB_ne) (List.head_mem hB_ne) _ hmem_B₂)
  exact hspec.1

theorem slice_eq_of_marked {α : Type*} {L : List α} {i : ℕ}
    {B : List α} {rest : List (List α)}
    (hdrop : L.drop i = (B :: rest).flatten) :
    (L.drop i).take B.length = B ∧ (L.drop i).drop B.length = rest.flatten := by
  rw [hdrop, List.flatten_cons]
  exact ⟨List.take_left, List.drop_left⟩

theorem replace_slice_perm {α : Type*} (L B' : List α) (i len : ℕ)
    (hperm : B'.Perm ((L.drop i).take len)) :
    (L.take i ++ B' ++ (L.drop i).drop len).Perm L := by
  have hsplit : L = L.take i ++ (L.drop i).take len ++ (L.drop i).drop len := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  conv_rhs => rw [hsplit]
  exact ((List.Perm.append_left (L.take i) hperm).append_right ((L.drop i).drop len))

/-- Constant-space iterative loop of Section 4.6 (`main.tex:488-495`):
maintains ONLY the current array `L` and scalar cursor `i` (with next bucket boundary `j`
recovered on the fly via `listSearchNextLargest`), using base-case threshold `n₀ ≥ 1`:
* If `j - i < n₀` (or all elements in `[i, j)` are equal), sort `[i, j)` in-place via `mergeSort`
  and advance `i := j`.
* Otherwise, partition `[i, j)` via `partitionMarked` into strictly separated marked sub-buckets
  and keep `i` fixed (shrinking the active bucket size `j - i`). -/
@[expose] def strictlyInPlaceLoop {α : Type*} [LinearOrder α] (n₀ : ℕ) (orig : List α)
    (L : List α) (i j : ℕ) (hinv : StrictlyInPlaceInv orig L i)
    (hj_eq : ∀ hi : i < L.length, j = listSearchNextLargest L i hi) :
    { out : List α // out.Perm orig ∧ out.Pairwise (· ≤ ·) } :=
  if hi : i < L.length then
    let len := j - i
    let B := (L.drop i).take len
    let after := (L.drop i).drop len
    have hspec_bs : ∃ (B₀ : List α) (rest : List (List α)),
        L.drop i = (B₀ :: rest).flatten ∧ IsMarkedBuckets (B₀ :: rest) ∧
        j = i + B₀.length ∧ B = B₀ ∧ after = rest.flatten := by
      rcases hinv.suffix_marked with ⟨bs, hflat, hmb⟩
      cases bs with
      | nil =>
        have hlen := congrArg List.length hflat
        simp only [List.length_drop, List.flatten_nil, List.length_nil] at hlen
        omega
      | cons B₀ rest =>
        have hjB := searchNextLargest_of_marked hi hflat hmb
        have hjeq' : j = i + B₀.length := (hj_eq hi).trans hjB
        have hlen_eq : len = B₀.length := by omega
        have ⟨hB_eq, hafter_eq⟩ := slice_eq_of_marked hflat
        refine ⟨B₀, rest, hflat, hmb, hjeq', ?_, ?_⟩
        · simpa [B, hlen_eq] using hB_eq
        · simpa [after, hlen_eq] using hafter_eq
    have hB_ne : B ≠ [] := by
      rcases hspec_bs with ⟨B₀, _, _, hmb, _, hBeq, _⟩
      rw [hBeq]
      exact (hmb.1 B₀ List.mem_cons_self).1
    have hB_pos : 0 < B.length := List.length_pos_of_ne_nil hB_ne
    have hlen_eq_B : len = B.length := by
      rcases hspec_bs with ⟨B₀, _, _, _, hjB, hBeq, _⟩
      rw [hBeq]; omega
    let m := B.head hB_ne
    if hbase : len < n₀ ∨ B.all (fun e ↦ decide (e = m)) then
      -- Base case (or single-value equality bucket): sort `[i, j)` and advance `i := j`
      let Bsorted := B.mergeSort (· ≤ ·)
      let L' := L.take i ++ Bsorted ++ after
      have hlen_Bsorted : Bsorted.length = B.length := (List.mergeSort_perm B (· ≤ ·)).length_eq
      have hL'_perm_L : L'.Perm L :=
        replace_slice_perm L Bsorted i len (List.mergeSort_perm B (· ≤ ·))
      have hL'_len : L'.length = L.length := hL'_perm_L.length_eq
      have hL'_take : L'.take j = L.take i ++ Bsorted := by
        have h1 : (L.take i ++ Bsorted).length = j := by
          rw [List.length_append, List.length_take, Nat.min_eq_left hinv.i_le, hlen_Bsorted]
          omega
        change ((L.take i ++ Bsorted) ++ after).take j = L.take i ++ Bsorted
        rw [← h1]
        exact List.take_left
      have hL'_drop : L'.drop j = after := by
        have h1 : (L.take i ++ Bsorted).length = j := by
          rw [List.length_append, List.length_take, Nat.min_eq_left hinv.i_le, hlen_Bsorted]
          omega
        change ((L.take i ++ Bsorted) ++ after).drop j = after
        rw [← h1]
        exact List.drop_left
      have hinv' : StrictlyInPlaceInv orig L' j := by
        rcases hspec_bs with ⟨B₀, rest, hflat, hmb, hjB, hBeq, hafter_eq⟩
        have hj_le : j ≤ L'.length := by
          rw [hL'_len]
          have hdl := congrArg List.length hflat
          rw [List.length_drop, List.flatten_cons, List.length_append] at hdl
          omega
        refine ⟨hL'_perm_L.trans hinv.perm, hj_le, ?_, ?_, ?_⟩
        · rw [hL'_take, List.pairwise_append]
          refine ⟨hinv.prefix_sorted, List.pairwise_mergeSort' (· ≤ ·) B, ?_⟩
          intro x hx y hy
          have hyB : y ∈ B := (List.mergeSort_perm B (· ≤ ·)).subset hy
          have hyDrop : y ∈ L.drop i := by
            rw [hflat, List.flatten_cons, ← hBeq]
            exact List.mem_append_left _ hyB
          exact hinv.prefix_le_suffix x hx y hyDrop
        · intro x hx y hy
          rw [hL'_take] at hx
          rw [hL'_drop, hafter_eq] at hy
          rcases List.mem_append.1 hx with hx1 | hx2
          · have hyDrop : y ∈ L.drop i := by
              rw [hflat, List.flatten_cons]
              exact List.mem_append_right _ hy
            exact hinv.prefix_le_suffix x hx1 y hyDrop
          · have hxB : x ∈ B₀ := hBeq ▸ (List.mergeSort_perm B (· ≤ ·)).subset hx2
            rcases List.mem_flatten.1 hy with ⟨B₂, hB₂, hyB₂⟩
            exact le_of_lt ((List.pairwise_cons.1 hmb.2).1 B₂ hB₂ x hxB y hyB₂)
        · refine ⟨rest, by rw [hL'_drop, hafter_eq], ?_⟩
          exact ⟨fun C hC ↦ hmb.1 C (List.mem_cons_of_mem B₀ hC), (List.pairwise_cons.1 hmb.2).2⟩
      let j' := if hjlt : j < L'.length then listSearchNextLargest L' j hjlt else L'.length
      have hj'_eq : ∀ hjlt : j < L'.length, j' = listSearchNextLargest L' j hjlt := by
        intro hjlt; simp [j', hjlt]
      have hmeas : (L'.length + 1) * (L'.length - j) + (j' - j) <
          (L.length + 1) * (L.length - i) + (j - i) := by
        have hj'_le : j' ≤ L'.length := by
          dsimp only [j']
          split_ifs with hjlt
          · rcases hinv'.suffix_marked with ⟨bs', hflat', hmb'⟩
            cases bs' with
            | nil =>
              have hlen := congrArg List.length hflat'
              simp only [List.length_drop, List.flatten_nil, List.length_nil] at hlen
              omega
            | cons B₁ rest₁ =>
              rw [searchNextLargest_of_marked hjlt hflat' hmb']
              have hlen : (L'.drop j).length = B₁.length + rest₁.flatten.length := by
                rw [hflat', List.flatten_cons, List.length_append]
              rw [List.length_drop] at hlen
              omega
          · exact le_rfl
        have hstep1 : L.length - j + 1 ≤ L.length - i := by
          have : j ≤ L.length := by rw [← hL'_len]; exact hinv'.i_le
          omega
        have hmul : (L.length + 1) * (L.length - j) + (L.length + 1) ≤
            (L.length + 1) * (L.length - i) := by
          calc
            (L.length + 1) * (L.length - j) + (L.length + 1)
                = (L.length + 1) * (L.length - j + 1) := by ring
            _ ≤ (L.length + 1) * (L.length - i) := Nat.mul_le_mul_left _ hstep1
        rw [hL'_len]
        omega
      strictlyInPlaceLoop n₀ orig L' j j' hinv' hj'_eq
    else
      -- Partition case: split `B` into non-empty `markBucketMax ltPart` and `markBucketMax eqPart`
      let Bpart := partitionMarked B
      let L' := L.take i ++ Bpart ++ after
      have hlen_Bpart : Bpart.length = B.length := (partitionMarked_perm B).length_eq
      have hL'_perm_L : L'.Perm L := replace_slice_perm L Bpart i len (partitionMarked_perm B)
      have hL'_len : L'.length = L.length := hL'_perm_L.length_eq
      have hL'_take : L'.take i = L.take i := by
        have h1 : (L.take i).length = i := by
          rw [List.length_take, Nat.min_eq_left hinv.i_le]
        change (L.take i ++ Bpart ++ after).take i = L.take i
        rw [List.append_assoc]
        exact List.take_left' h1
      have hL'_drop : L'.drop i = Bpart ++ after := by
        have h1 : (L.take i).length = i := by
          rw [List.length_take, Nat.min_eq_left hinv.i_le]
        change (L.take i ++ Bpart ++ after).drop i = Bpart ++ after
        rw [List.append_assoc]
        exact List.drop_left' h1
      have hsplit_B : ∃ (B₁ B₂ : List α) (rest : List (List α)),
          L'.drop i = (B₁ :: B₂ :: rest).flatten ∧
          IsMarkedBuckets (B₁ :: B₂ :: rest) ∧
          B₁.length < B.length := by
        rcases hspec_bs with ⟨B₀, rest, hflat, hmb, _, hBeq, hafter_eq⟩
        cases hBcons : B with
        | nil => exact (hB_ne hBcons).elim
        | cons x xs =>
          have hhead_x : m = x := by simp [m, hBcons]
          have hB_max_all : ∀ y ∈ x :: xs, y ≤ x := by
            have ⟨hB₀_ne, hB₀_max⟩ := hmb.1 B₀ List.mem_cons_self
            have hhead_eq : B₀.head hB₀_ne = x := by
              have : B.head hB_ne = B₀.head hB₀_ne := by simp [hBeq]
              rw [← this, ← hhead_x]
            intro y hy
            rw [← hhead_eq]
            exact hB₀_max y (by rw [← hBeq, hBcons]; exact hy)
          have hfold_eq : (x :: xs).foldl max x = x :=
            le_antisymm (by
              rcases foldl_max_mem (x :: xs) x with h | h
              · exact le_of_eq h
              · exact hB_max_all _ h) (foldl_max_ge_init (x :: xs) x)
          set ltPart := (x :: xs).filter (fun e ↦ decide (e < x))
          set eqPart := (x :: xs).filter (fun e ↦ decide (e = x))
          have hBpart_eq : Bpart = markBucketMax ltPart ++ markBucketMax eqPart := by
            simp [Bpart, partitionMarked, hBcons, hfold_eq, ltPart, eqPart]
          have hlt_ne : ltPart ≠ [] := by
            intro hnil
            apply hbase
            right
            rw [List.all_eq_true]
            intro e he
            rw [decide_eq_true_eq, hhead_x]
            have he_le : e ≤ x := hB_max_all e (hBcons ▸ he)
            rcases lt_or_eq_of_le he_le with hlt | heq
            · have hmem : e ∈ ltPart :=
                List.mem_filter.2 ⟨hBcons ▸ he, decide_eq_true hlt⟩
              rw [hnil] at hmem
              simp at hmem
            · exact heq
          have heq_ne : eqPart ≠ [] := by
            intro hnil
            have hmem : x ∈ eqPart :=
              List.mem_filter.2 ⟨List.mem_cons_self, decide_eq_true rfl⟩
            rw [hnil] at hmem
            simp at hmem
          have hB₁_spec := markBucketMax_spec hlt_ne
          have hB₂_spec := markBucketMax_spec heq_ne
          have hlen_lt : (markBucketMax ltPart).length < (x :: xs).length := by
            have htot : (partitionMarked B).length = B.length := (partitionMarked_perm B).length_eq
            rw [show partitionMarked B = Bpart from rfl, hBpart_eq, List.length_append,
              hBcons] at htot
            have hpos2 : 0 < (markBucketMax eqPart).length :=
              List.length_pos_of_ne_nil hB₂_spec.1
            omega
          refine ⟨markBucketMax ltPart, markBucketMax eqPart, rest, ?_, ?_, hlen_lt⟩
          · rw [hL'_drop, hBpart_eq, hafter_eq]
            simp [List.flatten_cons, List.append_assoc]
          · refine ⟨?_, ?_⟩
            · intro C hC
              rcases List.mem_cons.1 hC with rfl | hC'
              · exact hB₁_spec
              · rcases List.mem_cons.1 hC' with rfl | hC''
                · exact hB₂_spec
                · exact hmb.1 C (List.mem_cons_of_mem B₀ hC'')
            · rw [List.pairwise_cons, List.pairwise_cons]
              refine ⟨?_, ?_, (List.pairwise_cons.1 hmb.2).2⟩
              · intro C hC a ha b hb
                have ha_lt : a < x := by
                  have hmem := (markBucketMax_perm ltPart).subset ha
                  exact of_decide_eq_true (List.mem_filter.1 hmem).2
                rcases List.mem_cons.1 hC with rfl | hCrest
                · have hb_eq : b = x := by
                    have hmem := (markBucketMax_perm eqPart).subset hb
                    exact of_decide_eq_true (List.mem_filter.1 hmem).2
                  rw [hb_eq]; exact ha_lt
                · have haB₀ : a ∈ B₀ := by
                    have hmem := (markBucketMax_perm ltPart).subset ha
                    rw [← hBeq, hBcons]
                    exact (List.mem_filter.1 hmem).1
                  exact (List.pairwise_cons.1 hmb.2).1 C hCrest a haB₀ b hb
              · intro C hCrest a ha b hb
                have haB₀ : a ∈ B₀ := by
                  have hmem := (markBucketMax_perm eqPart).subset ha
                  rw [← hBeq, hBcons]
                  exact (List.mem_filter.1 hmem).1
                exact (List.pairwise_cons.1 hmb.2).1 C hCrest a haB₀ b hb
      have hinv' : StrictlyInPlaceInv orig L' i := by
        rcases hsplit_B with ⟨B₁, B₂, rest, hflat', hmb', _⟩
        refine ⟨hL'_perm_L.trans hinv.perm, by omega, by rw [hL'_take]; exact hinv.prefix_sorted,
          ?_, ⟨B₁ :: B₂ :: rest, hflat', hmb'⟩⟩
        intro x hx y hy
        rw [hL'_take] at hx
        rw [hL'_drop] at hy
        have hyDrop : y ∈ L.drop i := by
          rcases List.mem_append.1 hy with hy1 | hy2
          · have hyB : y ∈ B := (partitionMarked_perm B).subset hy1
            rcases hspec_bs with ⟨B₀, rest', hflat, _, _, hBeq, _⟩
            rw [hflat, List.flatten_cons, ← hBeq]
            exact List.mem_append_left _ hyB
          · rcases hspec_bs with ⟨B₀, rest', hflat, _, _, _, hafter_eq⟩
            rw [hflat, List.flatten_cons, ← hafter_eq]
            exact List.mem_append_right _ hy2
        exact hinv.prefix_le_suffix x hx y hyDrop
      have hi' : i < L'.length := by omega
      let j' := listSearchNextLargest L' i hi'
      have hj'_lt : j' < j := by
        rcases hsplit_B with ⟨B₁, B₂, rest, hflat', hmb', hlen_lt⟩
        have hj'eq : j' = i + B₁.length := searchNextLargest_of_marked hi' hflat' hmb'
        omega
      have hmeas : (L'.length + 1) * (L'.length - i) + (j' - i) <
          (L.length + 1) * (L.length - i) + (j - i) := by
        rw [hL'_len]
        omega
      strictlyInPlaceLoop n₀ orig L' i j' hinv' (fun _ ↦ rfl)
  else
    have hi_eq : i = L.length := by
      have := hinv.i_le
      omega
    have hsorted : L.Pairwise (· ≤ ·) := by
      have htake : L.take i = L := by rw [hi_eq]; exact List.take_length
      rw [← htake]
      exact hinv.prefix_sorted
    ⟨L, hinv.perm, hsorted⟩
termination_by (L.length + 1) * (L.length - i) + (j - i)
decreasing_by all_goals exact hmeas

/-- **Strictly In-Place Sequential IS$^4$o (`main.tex:488-495`)**:
Marks the maximum element of the input array at index `0` and invokes the constant-space
iterative `while i < n` loop `strictlyInPlaceLoop` with base-case threshold `n₀`, using `O(1)`
auxiliary control state `(i, j)` independent of `n`. -/
@[expose] def strictlyInPlaceSort {α : Type*} [LinearOrder α] (n₀ : ℕ) (A : List α) : List α :=
  let L₀ := markBucketMax A
  have hinv₀ : StrictlyInPlaceInv A L₀ 0 := by
    refine ⟨markBucketMax_perm A, Nat.zero_le _, by simp, by simp, ?_⟩
    cases hA : A with
    | nil =>
      refine ⟨[], by simp [L₀, hA, markBucketMax], ⟨fun _ h ↦ by simp at h, List.Pairwise.nil⟩⟩
    | cons x xs =>
      refine ⟨[L₀], by simp, ⟨?_, List.pairwise_singleton _ _⟩⟩
      intro B hB
      simp only [List.mem_singleton] at hB
      subst hB
      exact markBucketMax_spec (by simp [hA])
  let j₀ := if h0 : 0 < L₀.length then listSearchNextLargest L₀ 0 h0 else 0
  (strictlyInPlaceLoop n₀ A L₀ 0 j₀ hinv₀ (fun h0 ↦ by simp [j₀, h0])).1

/-- **Correctness of Strictly In-Place Recursion Elimination (`main.tex:479-495`)**:
For any base-case threshold `n₀` and arbitrary input list `A : List α` over any linear order,
`strictlyInPlaceSort n₀ A` returns a sorted permutation of `A`. -/
theorem strictlyInPlaceSort_correct {α : Type*} [LinearOrder α] (n₀ : ℕ) (A : List α) :
    (strictlyInPlaceSort n₀ A).Perm A ∧ (strictlyInPlaceSort n₀ A).Pairwise (· ≤ ·) := by
  unfold strictlyInPlaceSort
  exact (strictlyInPlaceLoop n₀ A (markBucketMax A) 0 _ _ _).2

end Papers.arxiv_1705_02257
