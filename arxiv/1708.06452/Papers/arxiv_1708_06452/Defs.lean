module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Studies on the Pea
   Pattern Sequence", arXiv:1708.06452 (v9), https://arxiv.org/abs/1708.06452. Original paper
   copyright (c) 2017–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Dynamics.FixedPoints.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Pea Pattern Sequence: Core Definitions and Basic API

This module defines the Pea Pattern dynamical system `𝒫_k : Σ_k^* → Σ_k^*` on words over the
base-`k` alphabet `Σ_k = Fin k`, together with its base-`k` digit encoding, active-digit
decomposition, exact length and digit-count formulas, support monotonicity, attractor length
thresholds `⌊2 k^2 / (k - 1)⌋`, `⌈2 k^2 / (k - 1)⌉`, `⌊3 k^2 / (k - 1)⌋`, and
`⌈3 k^2 / (k - 1)⌉` (`α_k`), and the paper's base-10 example `x₀ = 123 → 14233221`.

## Main declarations

- `Papers.arxiv_1708_06452.baseDigits`: big-endian base-`k` digits of a natural number as a word
  in `List (Fin k)`.
- `Papers.arxiv_1708_06452.peaBlock`: single-symbol Pea Pattern block `(c)_k ‖ b`.
- `Papers.arxiv_1708_06452.peaFromCounts`: Pea Pattern word generated from a multiplicity vector
  `Fin k → ℕ`.
- `Papers.arxiv_1708_06452.peaPattern`: the Pea Pattern transformation `𝒫_k : List (Fin k) →
  List (Fin k)`.
- `Papers.arxiv_1708_06452.activeDigits` and `activeDigitSet`: the symbols occurring in a word,
  in strictly descending order and as a `Finset (Fin k)`.
- `Papers.arxiv_1708_06452.lengthBoundFloor` and `lengthBoundCeil`: integer floor and ceiling of
  the sharp trap `2 k^2 / (k - 1)` for `2 ≤ k`.
- `Papers.arxiv_1708_06452.alphaBoundFloor` and `alphaBoundCeil`: integer floor and ceiling of
  the paper's threshold `α_k = 3 k^2 / (k - 1)` for `2 ≤ k`.

## Source correspondence

- `main.tex` (`arXiv:1708.06452v9`), Section 3 (Preliminaries),
  lines 34–42 (alphabet, words, `|x|_i`, `|x|`, definition of `𝒫_k`, and base-10 example
  `123 → 131211 → 131241 → 14233221`), and lines 68–69 (`α_k = 3 k^2 / (k - 1)`).
-/

public section

namespace Papers.arxiv_1708_06452

/-! ### Big-endian base-`k` digits -/

/-- Big-endian base-`k` digit word of `n : ℕ` over the alphabet `Fin k` (with `[]` for `n = 0` or
`k = 0`). For `2 ≤ k` and `n > 0`, every digit satisfies `d.val < k`, the leading digit is nonzero,
and the base-`k` value equals `n`. -/
@[expose] def baseDigits (k n : ℕ) : List (Fin k) :=
  match k with
  | 0 => []
  | k' + 1 => (Nat.digits (k' + 1) n).reverse.map (Fin.ofNat (k' + 1))

lemma baseDigits_def (k n : ℕ) :
    baseDigits k n = match k with
      | 0 => []
      | k' + 1 => (Nat.digits (k' + 1) n).reverse.map (Fin.ofNat (k' + 1)) := by
  rfl

lemma baseDigits_succ (k n : ℕ) :
    baseDigits (k + 1) n = (Nat.digits (k + 1) n).reverse.map (Fin.ofNat (k + 1)) := by
  rfl

@[simp] lemma baseDigits_zero_base (n : ℕ) : baseDigits 0 n = [] := by rfl

@[simp] lemma baseDigits_zero (k : ℕ) : baseDigits k 0 = [] := by
  cases k <;> simp [baseDigits]

lemma length_baseDigits_eq_length_digits {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (baseDigits k n).length = (Nat.digits k n).length := by
  rcases k with _ | k'
  · omega
  · simp [baseDigits]

lemma length_digits_eq_log_add_one {k n : ℕ} (hk : 2 ≤ k) (hn : n ≠ 0) :
    (Nat.digits k n).length = Nat.log k n + 1 := by
  have hk1 : 1 < k := by omega
  apply le_antisymm
  · rw [Nat.digits_length_le_iff hk1]
    exact Nat.lt_pow_succ_log_self hk1 n
  · by_contra hlt
    have hle : (Nat.digits k n).length ≤ Nat.log k n := by omega
    have hpow := (Nat.digits_length_le_iff hk1 n).mp hle
    exact absurd hpow (not_lt.mpr (Nat.pow_log_le_self k hn))

lemma length_baseDigits {k n : ℕ} (hk : 2 ≤ k) (hn : n ≠ 0) :
    (baseDigits k n).length = Nat.log k n + 1 := by
  rw [length_baseDigits_eq_length_digits (by omega), length_digits_eq_log_add_one hk hn]

lemma baseDigits_eq_nil_iff {k n : ℕ} (hk : 1 ≤ k) :
    baseDigits k n = [] ↔ n = 0 := by
  rcases k with _ | k'
  · omega
  · simp [baseDigits, Nat.digits_eq_nil_iff_eq_zero]

lemma baseDigits_ne_nil_iff {k n : ℕ} (hk : 1 ≤ k) :
    baseDigits k n ≠ [] ↔ n ≠ 0 :=
  not_congr (baseDigits_eq_nil_iff hk)

lemma map_val_baseDigits {k n : ℕ} (hk : 2 ≤ k) :
    (baseDigits k n).map Fin.val = (Nat.digits k n).reverse := by
  rcases k with _ | k'
  · omega
  · rw [baseDigits_succ, List.map_map]
    have hlt : ∀ d ∈ (Nat.digits (k' + 1) n).reverse, (Fin.val ∘ Fin.ofNat (k' + 1)) d = d := by
      intro d hd
      have hmem : d ∈ Nat.digits (k' + 1) n := List.mem_reverse.mp hd
      have hdk : d < k' + 1 := Nat.digits_lt_base (by omega) hmem
      simp [Nat.mod_eq_of_lt hdk]
    simpa only [List.map_id'] using List.map_congr_left hlt

lemma ofDigits_reverse_baseDigits {k n : ℕ} (hk : 2 ≤ k) :
    Nat.ofDigits k ((baseDigits k n).map Fin.val).reverse = n := by
  rw [map_val_baseDigits hk, List.reverse_reverse, Nat.ofDigits_digits]

lemma head_baseDigits_val_ne_zero {k n : ℕ} (hk : 2 ≤ k) (hn : n ≠ 0)
    (hne : baseDigits k n ≠ []) :
    ((baseDigits k n).head hne).val ≠ 0 := by
  rcases k with _ | k'
  · omega
  · have hdn : Nat.digits (k' + 1) n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    have hlast : (Nat.digits (k' + 1) n).getLast hdn ≠ 0 :=
      Nat.getLast_digit_ne_zero (k' + 1) hn
    have hlt : (Nat.digits (k' + 1) n).getLast hdn < k' + 1 :=
      Nat.digits_lt_base (by omega) (List.getLast_mem hdn)
    have hhead : ((baseDigits (k' + 1) n).head hne).val =
        (Nat.digits (k' + 1) n).getLast hdn := by
      simp [baseDigits_succ, List.head_reverse, Nat.mod_eq_of_lt hlt]
    rw [hhead]
    exact hlast

lemma baseDigits_of_lt {k n : ℕ} (hk : 2 ≤ k) (hn0 : n ≠ 0) (hnk : n < k) :
    baseDigits k n = [⟨n, hnk⟩] := by
  rcases k with _ | k'
  · omega
  · rw [baseDigits_succ, Nat.digits_of_lt (k' + 1) n hn0 hnk]
    simp [Fin.ext_iff, Nat.mod_eq_of_lt hnk]

lemma baseDigits_two_digit {k n : ℕ} (hk : 2 ≤ k) (hlo : k ≤ n) (hhi : n < k * k) :
    baseDigits k n = [⟨n / k, (Nat.div_lt_iff_lt_mul (by omega)).mpr hhi⟩,
      ⟨n % k, Nat.mod_lt n (by omega)⟩] := by
  rcases k with _ | k'
  · omega
  · have hdiv_pos : n / (k' + 1) ≠ 0 := by
      have : 1 ≤ n / (k' + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    have hdiv_lt : n / (k' + 1) < k' + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hhi
    have hmod_lt : n % (k' + 1) < k' + 1 := Nat.mod_lt n (by omega)
    rw [baseDigits_succ, Nat.digits_of_two_le_of_pos hk (by omega),
      Nat.digits_of_lt (k' + 1) (n / (k' + 1)) hdiv_pos hdiv_lt]
    simp [Fin.ext_iff, Nat.mod_eq_of_lt hdiv_lt, Nat.mod_eq_of_lt hmod_lt]

lemma count_baseDigits_eq {k n : ℕ} (hk : 2 ≤ k) (d : Fin k) :
    (baseDigits k n).count d = (Nat.digits k n).count d.val := by
  have hmap : ((baseDigits k n).map Fin.val).count d.val = (baseDigits k n).count d :=
    List.count_map_of_injective (baseDigits k n) Fin.val Fin.val_injective d
  rw [← hmap, map_val_baseDigits hk, List.count_reverse]

/-! ### Pea Pattern blocks and transformation -/

/-- The Pea Pattern block for a single digit `b : Fin k` with multiplicity `c`:
empty when `c = 0`, and otherwise `(c)_k ‖ b` (big-endian base-`k` digits of `c` followed by `b`).
-/
@[expose] def peaBlock (k : ℕ) (b : Fin k) (c : ℕ) : List (Fin k) :=
  if c = 0 then [] else baseDigits k c ++ [b]

lemma peaBlock_def (k : ℕ) (b : Fin k) (c : ℕ) :
    peaBlock k b c = if c = 0 then [] else baseDigits k c ++ [b] := by
  rfl

@[simp] lemma peaBlock_zero (k : ℕ) (b : Fin k) : peaBlock k b 0 = [] := by
  simp [peaBlock]

lemma peaBlock_of_ne_zero {k c : ℕ} (b : Fin k) (hc : c ≠ 0) :
    peaBlock k b c = baseDigits k c ++ [b] := by
  simp [peaBlock, hc]

lemma length_peaBlock_of_ne_zero {k c : ℕ} (hk : 2 ≤ k) (b : Fin k) (hc : c ≠ 0) :
    (peaBlock k b c).length = Nat.log k c + 2 := by
  rw [peaBlock_of_ne_zero b hc, List.length_append, length_baseDigits hk hc, List.length_singleton]

lemma length_peaBlock {k c : ℕ} (hk : 2 ≤ k) (b : Fin k) :
    (peaBlock k b c).length = if c = 0 then 0 else Nat.log k c + 2 := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [hc, length_peaBlock_of_ne_zero hk b hc]

lemma mem_peaBlock_self {k c : ℕ} (b : Fin k) (hc : c ≠ 0) : b ∈ peaBlock k b c := by
  rw [peaBlock_of_ne_zero b hc]
  simp

lemma count_peaBlock {k c : ℕ} (b d : Fin k) :
    (peaBlock k b c).count d =
      if c = 0 then 0 else (baseDigits k c).count d + if b = d then 1 else 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [peaBlock_of_ne_zero b hc, List.count_append, List.count_singleton]
    by_cases hbd : b = d
    · simp [hc, hbd]
    · simp [hc, hbd]

/-- The Pea Pattern word generated from a multiplicity function `c : Fin k → ℕ`, concatenating
the nonempty blocks `(c b)_k ‖ b` in strictly descending order `k - 1 > k - 2 > ... > 0`. -/
@[expose] def peaFromCounts (k : ℕ) (c : Fin k → ℕ) : List (Fin k) :=
  (List.finRange k).reverse.flatMap (fun b ↦ peaBlock k b (c b))

lemma peaFromCounts_def (k : ℕ) (c : Fin k → ℕ) :
    peaFromCounts k c = (List.finRange k).reverse.flatMap (fun b ↦ peaBlock k b (c b)) := by
  rfl

/-- The Pea Pattern transformation `𝒫_k : Σ_k^* → Σ_k^*`, mapping a word `x : List (Fin k)` to
the concatenation of `(|x|_b)_k ‖ b` over all digits `b ∈ Fin k` occurring in `x` in strictly
descending order `b₁ > b₂ > ... > b_r`. -/
@[expose] def peaPattern (k : ℕ) (x : List (Fin k)) : List (Fin k) :=
  peaFromCounts k (fun b ↦ x.count b)

lemma peaPattern_def (k : ℕ) (x : List (Fin k)) :
    peaPattern k x = peaFromCounts k (fun b ↦ x.count b) := by
  rfl

lemma peaPattern_eq_of_count_eq {k : ℕ} {x y : List (Fin k)}
    (h : ∀ b : Fin k, x.count b = y.count b) :
    peaPattern k x = peaPattern k y := by
  rw [peaPattern_def, peaPattern_def]
  congr 1
  funext b
  exact h b

@[simp] lemma peaFromCounts_zero (k : ℕ) : peaFromCounts k (fun _ ↦ 0) = [] := by
  rw [peaFromCounts_def, List.flatMap_eq_nil_iff]
  intro b _
  exact peaBlock_zero k b

@[simp] lemma peaPattern_nil (k : ℕ) : peaPattern k [] = [] := by
  rw [peaPattern_def]
  simp

private lemma list_sum_map_finRange_reverse {k : ℕ} (f : Fin k → ℕ) :
    ((List.finRange k).reverse.map f).sum = ∑ b : Fin k, f b := by
  rw [List.map_reverse, List.sum_reverse]
  have hnodup : (List.finRange k).Nodup := List.nodup_finRange k
  have htoFinset : (List.finRange k).toFinset = Finset.univ := by
    ext b
    simp
  rw [← htoFinset, ← List.sum_toFinset _ hnodup]

lemma length_peaFromCounts {k : ℕ} (hk : 2 ≤ k) (c : Fin k → ℕ) :
    (peaFromCounts k c).length = ∑ b : Fin k, if c b = 0 then 0 else Nat.log k (c b) + 2 := by
  rw [peaFromCounts_def, List.length_flatMap, list_sum_map_finRange_reverse]
  congr 1
  funext b
  exact length_peaBlock hk b

lemma count_peaFromCounts {k : ℕ} (c : Fin k → ℕ) (d : Fin k) :
    (peaFromCounts k c).count d =
      (if c d = 0 then 0 else 1) +
        ∑ b : Fin k, if c b = 0 then 0 else (baseDigits k (c b)).count d := by
  rw [peaFromCounts_def, List.count_flatMap, list_sum_map_finRange_reverse]
  have hsplit :
      (∑ b : Fin k, (peaBlock k b (c b)).count d) =
        (∑ b : Fin k, if c b = 0 then 0 else (baseDigits k (c b)).count d) +
          ∑ b : Fin k, if c b = 0 then 0 else if b = d then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [count_peaBlock]
    split_ifs <;> omega
  dsimp only [Function.comp_apply]
  rw [hsplit, add_comm]
  congr 1
  rw [Finset.sum_eq_single d]
  · split_ifs <;> simp_all
  · intro b _ hbd
    split_ifs <;> simp_all
  · intro h
    exact absurd (Finset.mem_univ d) h

lemma mem_peaFromCounts_of_ne_zero {k : ℕ} {c : Fin k → ℕ} {b : Fin k} (hb : c b ≠ 0) :
    b ∈ peaFromCounts k c := by
  rw [peaFromCounts_def, List.mem_flatMap]
  exact ⟨b, List.mem_reverse.mpr (List.mem_finRange b), mem_peaBlock_self b hb⟩

lemma peaFromCounts_eq_nil_iff {k : ℕ} {c : Fin k → ℕ} :
    peaFromCounts k c = [] ↔ ∀ b : Fin k, c b = 0 := by
  constructor
  · intro h b
    by_contra hb
    have hmem := mem_peaFromCounts_of_ne_zero hb
    rw [h] at hmem
    exact List.not_mem_nil hmem
  · intro h
    have hc : c = fun _ ↦ 0 := funext h
    rw [hc, peaFromCounts_zero]

lemma peaPattern_eq_nil_iff {k : ℕ} {x : List (Fin k)} :
    peaPattern k x = [] ↔ x = [] := by
  rw [peaPattern_def, peaFromCounts_eq_nil_iff]
  constructor
  · intro h
    cases x with
    | nil => rfl
    | cons a xs =>
      have ha : (a :: xs).count a = 0 := h a
      simp at ha
  · intro hx b
    simp [hx]

lemma peaPattern_ne_nil {k : ℕ} {x : List (Fin k)} (hx : x ≠ []) :
    peaPattern k x ≠ [] :=
  mt peaPattern_eq_nil_iff.mp hx

lemma peaPattern_iterate_ne_nil {k : ℕ} {x : List (Fin k)} (hx : x ≠ []) (n : ℕ) :
    (peaPattern k)^[n] x ≠ [] := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact peaPattern_ne_nil ih

/-! ### Active digits and descending block decomposition -/

/-- The distinct digits occurring in `x : List (Fin k)`, listed in strictly descending order
`b₁ > b₂ > ... > b_r`. -/
def activeDigits (k : ℕ) (x : List (Fin k)) : List (Fin k) :=
  (List.finRange k).reverse.filter (fun b ↦ x.count b ≠ 0)

lemma activeDigits_def (k : ℕ) (x : List (Fin k)) :
    activeDigits k x = (List.finRange k).reverse.filter (fun b ↦ x.count b ≠ 0) := by
  rfl

/-- The `Finset` of distinct digits occurring in `x : List (Fin k)`. -/
def activeDigitSet {k : ℕ} (x : List (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter (fun b ↦ x.count b ≠ 0)

lemma activeDigitSet_def {k : ℕ} (x : List (Fin k)) :
    activeDigitSet x = Finset.univ.filter (fun b ↦ x.count b ≠ 0) := by
  rfl

@[simp] lemma mem_activeDigitSet {k : ℕ} {x : List (Fin k)} {b : Fin k} :
    b ∈ activeDigitSet x ↔ x.count b ≠ 0 := by
  simp [activeDigitSet_def]

lemma mem_activeDigitSet_iff_mem {k : ℕ} {x : List (Fin k)} {b : Fin k} :
    b ∈ activeDigitSet x ↔ b ∈ x := by
  rw [mem_activeDigitSet, ne_eq, List.count_eq_zero, not_not]

@[simp] lemma mem_activeDigits {k : ℕ} {x : List (Fin k)} {b : Fin k} :
    b ∈ activeDigits k x ↔ x.count b ≠ 0 := by
  simp [activeDigits_def, List.mem_finRange]

lemma activeDigits_nodup (k : ℕ) (x : List (Fin k)) : (activeDigits k x).Nodup := by
  rw [activeDigits_def]
  exact (List.nodup_reverse.mpr (List.nodup_finRange k)).filter _

lemma activeDigits_pairwise_gt (k : ℕ) (x : List (Fin k)) :
    (activeDigits k x).Pairwise (· > ·) := by
  rw [activeDigits_def]
  apply List.Pairwise.filter
  rw [List.pairwise_reverse]
  have hlt : (List.finRange k).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [Fin.lt_def, hij]
  exact hlt

lemma activeDigits_toFinset {k : ℕ} (x : List (Fin k)) :
    (activeDigits k x).toFinset = activeDigitSet x := by
  ext b
  simp [mem_activeDigits, mem_activeDigitSet]

lemma length_activeDigits {k : ℕ} (x : List (Fin k)) :
    (activeDigits k x).length = (activeDigitSet x).card := by
  rw [← activeDigits_toFinset, List.toFinset_card_of_nodup (activeDigits_nodup k x)]

lemma card_activeDigitSet_le {k : ℕ} (x : List (Fin k)) :
    (activeDigitSet x).card ≤ k := by
  calc (activeDigitSet x).card ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_univ _
    _ = k := by simp

lemma activeDigitSet_nonempty_iff {k : ℕ} {x : List (Fin k)} :
    (activeDigitSet x).Nonempty ↔ x ≠ [] := by
  constructor
  · rintro ⟨b, hb⟩ hnil
    rw [hnil, mem_activeDigitSet] at hb
    simp at hb
  · intro hx
    cases x with
    | nil => exact absurd rfl hx
    | cons a xs =>
      exact ⟨a, by rw [mem_activeDigitSet_iff_mem]; simp⟩

lemma sum_count_eq_length {k : ℕ} (x : List (Fin k)) :
    ∑ b : Fin k, x.count b = x.length := by
  induction x with
  | nil => simp
  | cons a xs ih =>
    have hsplit : (∑ b : Fin k, (a :: xs).count b) =
        (∑ b : Fin k, xs.count b) + ∑ b : Fin k, if a = b then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [List.count_cons]
      by_cases hab : a = b
      · simp [hab]
      · simp [hab]
    rw [hsplit, ih, List.length_cons]
    simp

lemma sum_count_activeDigitSet {k : ℕ} (x : List (Fin k)) :
    ∑ b ∈ activeDigitSet x, x.count b = x.length := by
  rw [← sum_count_eq_length x, activeDigitSet_def]
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro b _ hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb
  exact hb

lemma card_activeDigitSet_le_length {k : ℕ} (x : List (Fin k)) :
    (activeDigitSet x).card ≤ x.length := by
  rw [← sum_count_activeDigitSet x]
  calc (activeDigitSet x).card = ∑ _b ∈ activeDigitSet x, 1 := by simp
    _ ≤ ∑ b ∈ activeDigitSet x, x.count b := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        rw [mem_activeDigitSet] at hb
        omega

lemma peaPattern_eq_flatMap_activeDigits (k : ℕ) (x : List (Fin k)) :
    peaPattern k x = (activeDigits k x).flatMap (fun b ↦ baseDigits k (x.count b) ++ [b]) := by
  rw [peaPattern_def, peaFromCounts_def, activeDigits_def]
  induction (List.finRange k).reverse with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.filter_cons]
    by_cases hb : x.count b = 0
    · simp [hb, peaBlock_zero, ih]
    · simp [hb, peaBlock_of_ne_zero b hb, List.flatMap_cons, ih]

lemma length_peaPattern {k : ℕ} (hk : 2 ≤ k) (x : List (Fin k)) :
    (peaPattern k x).length = ∑ b ∈ activeDigitSet x, (Nat.log k (x.count b) + 2) := by
  rw [peaPattern_def, length_peaFromCounts hk, activeDigitSet_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : x.count b = 0 <;> simp [h]

lemma length_peaPattern_eq_sum_add_two_mul_card {k : ℕ} (hk : 2 ≤ k) (x : List (Fin k)) :
    (peaPattern k x).length =
      (∑ b ∈ activeDigitSet x, Nat.log k (x.count b)) + 2 * (activeDigitSet x).card := by
  rw [length_peaPattern hk, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]

lemma count_peaPattern {k : ℕ} (x : List (Fin k)) (d : Fin k) :
    (peaPattern k x).count d =
      (if x.count d = 0 then 0 else 1) +
        ∑ b ∈ activeDigitSet x, (baseDigits k (x.count b)).count d := by
  rw [peaPattern_def, count_peaFromCounts, activeDigitSet_def, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : x.count b = 0 <;> simp [h]

lemma mem_peaPattern_of_mem {k : ℕ} {x : List (Fin k)} {b : Fin k} (hb : b ∈ x) :
    b ∈ peaPattern k x := by
  rw [peaPattern_def]
  exact mem_peaFromCounts_of_ne_zero (Nat.ne_of_gt (List.count_pos_iff.mpr hb))

lemma activeDigitSet_subset_peaPattern {k : ℕ} (x : List (Fin k)) :
    activeDigitSet x ⊆ activeDigitSet (peaPattern k x) := by
  intro b hb
  rw [mem_activeDigitSet_iff_mem] at hb ⊢
  exact mem_peaPattern_of_mem hb

lemma activeDigitSet_subset_iterate {k : ℕ} (x : List (Fin k)) (n : ℕ) :
    activeDigitSet x ⊆ activeDigitSet ((peaPattern k)^[n] x) := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.Subset.trans ih (activeDigitSet_subset_peaPattern _)

/-! ### Attractor length thresholds `⌊2k^2 / (k - 1)⌋` and `⌈2k^2 / (k - 1)⌉` -/

/-- Integer floor `⌊2 k^2 / (k - 1)⌋`, which equals the invariant length threshold for `𝒫_k`
when `2 ≤ k`. -/
@[expose] def lengthBoundFloor (k : ℕ) : ℕ :=
  (2 * k ^ 2) / (k - 1)

lemma lengthBoundFloor_def (k : ℕ) : lengthBoundFloor k = (2 * k ^ 2) / (k - 1) := by rfl

/-- Integer ceiling `⌈2 k^2 / (k - 1)⌉` for `2 ≤ k`, matching the paper's bound
`⌈2 k^2 / (k - 1)⌉`. -/
@[expose] def lengthBoundCeil (k : ℕ) : ℕ :=
  (2 * k ^ 2 + k - 2) / (k - 1)

lemma lengthBoundCeil_def (k : ℕ) : lengthBoundCeil k = (2 * k ^ 2 + k - 2) / (k - 1) := by rfl

lemma lengthBoundFloor_le_lengthBoundCeil {k : ℕ} (hk : 2 ≤ k) :
    lengthBoundFloor k ≤ lengthBoundCeil k := by
  rw [lengthBoundFloor_def, lengthBoundCeil_def]
  exact Nat.div_le_div_right (by omega)

lemma lengthBoundFloor_mul_le (k : ℕ) :
    (k - 1) * lengthBoundFloor k ≤ 2 * k ^ 2 := by
  rw [lengthBoundFloor_def, mul_comm]
  exact Nat.div_mul_le_self (2 * k ^ 2) (k - 1)

lemma le_lengthBoundFloor_iff {k n : ℕ} (hk : 2 ≤ k) :
    n ≤ lengthBoundFloor k ↔ (k - 1) * n ≤ 2 * k ^ 2 := by
  rw [lengthBoundFloor_def, Nat.le_div_iff_mul_le (by omega), mul_comm]

lemma lengthBoundFloor_lt_iff {k n : ℕ} (hk : 2 ≤ k) :
    lengthBoundFloor k < n ↔ 2 * k ^ 2 < (k - 1) * n := by
  rw [← not_le, ← not_le, le_lengthBoundFloor_iff hk]

lemma lengthBoundCeil_two : lengthBoundCeil 2 = 8 := by rfl
lemma lengthBoundCeil_three : lengthBoundCeil 3 = 9 := by rfl
lemma lengthBoundCeil_four : lengthBoundCeil 4 = 11 := by rfl
lemma lengthBoundCeil_five : lengthBoundCeil 5 = 13 := by rfl
lemma lengthBoundCeil_six : lengthBoundCeil 6 = 15 := by rfl

lemma lengthBoundFloor_two : lengthBoundFloor 2 = 8 := by rfl
lemma lengthBoundFloor_three : lengthBoundFloor 3 = 9 := by rfl
lemma lengthBoundFloor_four : lengthBoundFloor 4 = 10 := by rfl
lemma lengthBoundFloor_five : lengthBoundFloor 5 = 12 := by rfl
lemma lengthBoundFloor_six : lengthBoundFloor 6 = 14 := by rfl

/-- Integer floor `⌊3 k^2 / (k - 1)⌋` of the paper's threshold `α_k = 3 k^2 / (k - 1)`. -/
@[expose] def alphaBoundFloor (k : ℕ) : ℕ :=
  (3 * k ^ 2) / (k - 1)

lemma alphaBoundFloor_def (k : ℕ) : alphaBoundFloor k = (3 * k ^ 2) / (k - 1) := by rfl

/-- Integer ceiling `⌈3 k^2 / (k - 1)⌉` (`⌈α_k⌉`) for `2 ≤ k`, matching `α_k` in the paper. -/
@[expose] def alphaBoundCeil (k : ℕ) : ℕ :=
  (3 * k ^ 2 + k - 2) / (k - 1)

lemma alphaBoundCeil_def (k : ℕ) : alphaBoundCeil k = (3 * k ^ 2 + k - 2) / (k - 1) := by rfl

lemma alphaBoundFloor_le_alphaBoundCeil {k : ℕ} (hk : 2 ≤ k) :
    alphaBoundFloor k ≤ alphaBoundCeil k := by
  rw [alphaBoundFloor_def, alphaBoundCeil_def]
  exact Nat.div_le_div_right (by omega)

lemma lengthBoundFloor_le_alphaBoundFloor (k : ℕ) :
    lengthBoundFloor k ≤ alphaBoundFloor k := by
  rw [lengthBoundFloor_def, alphaBoundFloor_def]
  exact Nat.div_le_div_right (by omega)

lemma lengthBoundCeil_le_alphaBoundCeil {k : ℕ} (hk : 2 ≤ k) :
    lengthBoundCeil k ≤ alphaBoundCeil k := by
  rw [lengthBoundCeil_def, alphaBoundCeil_def]
  exact Nat.div_le_div_right (by omega)

/-! ### Paper's base-10 example (`x₀ = 123 → 14233221`) -/

/-- First step of the paper's base-10 example: `𝒫₁₀(123) = 131211`. -/
theorem example_base10_step1 :
    peaPattern 10 ([1, 2, 3] : List (Fin 10)) = [1, 3, 1, 2, 1, 1] := by
  decide

/-- Second step of the paper's base-10 example: `𝒫₁₀(131211) = 131241`. -/
theorem example_base10_step2 :
    peaPattern 10 ([1, 3, 1, 2, 1, 1] : List (Fin 10)) = [1, 3, 1, 2, 4, 1] := by
  decide

/-- Convergence of the paper's base-10 example `x₀ = 123` to the fixed point `14233221` after six
iterations of `𝒫₁₀`. -/
theorem example_base10_converges :
    (peaPattern 10)^[6] ([1, 2, 3] : List (Fin 10)) = [1, 4, 2, 3, 3, 2, 2, 1] ∧
      Function.IsFixedPt (peaPattern 10) ([1, 4, 2, 3, 3, 2, 2, 1] : List (Fin 10)) := by
  decide

end Papers.arxiv_1708_06452
