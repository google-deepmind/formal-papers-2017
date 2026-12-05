module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Shou, "Symbol Invariant of Partition
   and the Construction", arXiv:1708.07084, https://arxiv.org/abs/1708.07084. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   the package README.md.
-/

public import Papers.arxiv_1708_07084.EquivalenceAndOps

/-!
# Row-by-Row Symbol Construction: Column-Addition Lemmas

This module formalizes the Section 3.1 column-addition lemmas of `arXiv:1708.07084v2`: the general
even-column and equal-tail lemmas (Lemmas 3.1 and 3.3), the odd-column lemma
(Lemma 3.4), the two-step odd-column pair rule, and the single-row base formula
(Eq. (3.40)). Type-specific specializations (Lemmas 3.7, 3.9, 3.11, 3.13, 3.15, and 3.17),
row-contribution tables, and closed formulas live in `SeriesColumnLemmas.lean` and
`ClosedFormula.lean`.

## Main declarations

- **Column-addition and tail operations**:
  `Papers.arxiv_1708_07084.addOnesColList`,
  `Papers.arxiv_1708_07084.eq_replicate_append_drop_of_const_prefix`,
  `Papers.arxiv_1708_07084.rawSymbol_length_ge_of_const_prefix`,
  `Papers.arxiv_1708_07084.incTailList`,
  `Papers.arxiv_1708_07084.rightAdd_unitTopBlock_eq`,
  `Papers.arxiv_1708_07084.rightAdd_unitBotBlock_eq`.
- **Core column-addition lemmas (Lemmas 3.1, 3.3, 3.4, Eq. (3.40))**:
  `Papers.arxiv_1708_07084.lemma_Lsy`, `Papers.arxiv_1708_07084.lemma_Lsysy`,
  `Papers.arxiv_1708_07084.lemma_Lo`,
  `Papers.arxiv_1708_07084.rawSymbol_addOnes_oddPair`,
  `Papers.arxiv_1708_07084.rawSymbol_replicate_one`.

## Source correspondence

- `main.tex` (Bao Shou, *Symbol Invariant of Partition and the
  Construction*, `arXiv:1708.07084v2`, CC0 1.0):
  - Section 3.1 (lines 811–1030, Lemmas 3.1, 3.3, and 3.4).
  - Section 3.2 base case (lines 1154–1157, Eq. (3.40)).

## Formalization notes

See `README.md` (`## Formalization Notes`) for verified counterexamples and repairs of Eq. (3.22)
in Lemma 3.4 and the type-specific lemmas in `SeriesColumnLemmas.lean`.
-/

@[expose] public section

namespace Papers.arxiv_1708_07084

open Nat.Partition

/-! ### 1. Column addition `addOnesColList` and tail-increment `incTailList` -/

/-- Increment the first `s` entries of a part list `xs` by `1`, appending `1`s if `xs` is
shorter than `s` (corresponding to adding a transposed row `1^s` to the Young diagram). -/
def addOnesColList : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | s + 1, [] => List.replicate (s + 1) 1
  | s + 1, x :: xs => (x + 1) :: addOnesColList s xs

@[simp]
theorem addOnesColList_zero (xs : List ℕ) : addOnesColList 0 xs = xs := rfl

@[simp]
theorem addOnesColList_succ_nil (s : ℕ) :
    addOnesColList (s + 1) [] = List.replicate (s + 1) 1 := rfl

@[simp]
theorem addOnesColList_succ_cons (s x : ℕ) (xs : List ℕ) :
    addOnesColList (s + 1) (x :: xs) = (x + 1) :: addOnesColList s xs := rfl

/-- Adding `s` ones to `List.replicate s v ++ tail` produces `List.replicate s (v + 1) ++ tail`. -/
@[simp]
theorem addOnesColList_replicate_append (s v : ℕ) (tail : List ℕ) :
    addOnesColList s (List.replicate s v ++ tail) = List.replicate s (v + 1) ++ tail := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [List.replicate_succ, List.cons_append, addOnesColList_succ_cons, ih,
      List.replicate_succ, List.cons_append]

/-- Length of `addOnesColList s xs` when `s ≤ xs.length`. -/
theorem addOnesColList_length_of_le {s : ℕ} {xs : List ℕ} (hs : s ≤ xs.length) :
    (addOnesColList s xs).length = xs.length := by
  induction s generalizing xs with
  | zero => rfl
  | succ s ih =>
    cases xs with
    | nil => simp at hs
    | cons x xs =>
      simp only [addOnesColList_succ_cons, List.length_cons]
      exact congrArg (· + 1) (ih (by simpa using hs))

/-- Entrywise formula for `addOnesColList s xs` at index `r < xs.length` when `s ≤ xs.length`. -/
theorem addOnesColList_getElem_of_le {s : ℕ} {xs : List ℕ} (hs : s ≤ xs.length)
    {r : ℕ} (hr : r < xs.length) :
    (addOnesColList s xs)[r]'(by rw [addOnesColList_length_of_le hs]; exact hr) =
      xs[r] + if r < s then 1 else 0 := by
  induction s generalizing xs r with
  | zero => simp
  | succ s ih =>
    cases xs with
    | nil => simp at hs
    | cons x xs =>
      cases r with
      | zero => simp
      | succ r =>
        simp only [addOnesColList_succ_cons, List.getElem_cons_succ, Nat.succ_lt_succ_iff]
        exact ih (by simpa using hs) (by simpa using hr)

/-- Adding `s` ones (`s ≤ xs.length`) preserves `SortedGE`. -/
theorem addOnesColList_sortedGE {s : ℕ} {xs : List ℕ} (hsort : xs.SortedGE)
    (hs : s ≤ xs.length) : (addOnesColList s xs).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hlen : (addOnesColList s xs).length = xs.length := addOnesColList_length_of_le hs
  have hi' : i < xs.length := hlen ▸ hi
  have hj' : j < xs.length := hlen ▸ hj
  rw [addOnesColList_getElem_of_le hs hi', addOnesColList_getElem_of_le hs hj']
  have hle := (List.pairwise_iff_getElem.mp hsort.pairwise) i j hi' hj' hij
  split_ifs <;> omega

/-- Splitting a list `xs` with a constant prefix of length `a`: if `∀ i < a, i < xs.length ∧
xs.getD i 0 = xs.headD 0`, then `xs = List.replicate s (xs.headD 0) ++ xs.drop s` for every
`s ≤ a`. -/
theorem eq_replicate_append_drop_of_const_prefix {xs : List ℕ} {a s : ℕ}
    (ha : ∀ i < a, i < xs.length ∧ xs.getD i 0 = xs.headD 0) (hs : s ≤ a) :
    xs = List.replicate s (xs.headD 0) ++ xs.drop s := by
  cases s with
  | zero => simp
  | succ s =>
    have hlen : s + 1 ≤ xs.length := (ha s (by omega)).1
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
    rcases lt_or_ge i (s + 1) with hi | hi
    · rw [List.getElem_append_left (by simpa using hi), List.getElem_replicate]
      have hai := (ha i (by omega)).2
      rwa [List.getD_eq_getElem xs 0 hi1] at hai
    · rw [List.getElem_append_right (by simpa using hi), List.getElem_drop]
      simp only [List.length_replicate]
      congr 1
      omega

/-- Increment the last `k` entries of a list `l` by `1`. -/
def incTailList (k : ℕ) (l : List ℕ) : List ℕ :=
  l.take (l.length - k) ++ (l.drop (l.length - k)).map (· + 1)

theorem incTailList_def (k : ℕ) (l : List ℕ) :
    incTailList k l = l.take (l.length - k) ++ (l.drop (l.length - k)).map (· + 1) := rfl

@[simp]
theorem incTailList_zero (l : List ℕ) : incTailList 0 l = l := by
  simp [incTailList]

@[simp]
theorem incTailList_length (k : ℕ) (l : List ℕ) : (incTailList k l).length = l.length := by
  simp [incTailList]

/-- Adding `unitTopBlock` of width `k ≤ s.top.length` increments the last `k` entries of `s.top`
and leaves `s.bot` unchanged. -/
theorem rightAdd_unitTopBlock_eq {s : PartitionSymbol} {k : ℕ} (hk : k ≤ s.top.length) :
    s + unitTopBlock s.top.length s.bot.length k = ⟨incTailList k s.top, s.bot⟩ := by
  ext1
  · simp only [add_top, unitTopBlock_top, rightAddList_def, padLeftList_length,
      List.length_replicate]
    rw [max_eq_left hk, max_self, padLeftList_of_le le_rfl,
      padLeftList_of_le (by simp), padLeftList_def, List.length_replicate, incTailList_def]
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
    rw [List.getElem_zipWith]
    have htake : (s.top.take (s.top.length - k)).length = s.top.length - k := by simp
    rcases lt_or_ge i (s.top.length - k) with hi | hi
    · rw [List.getElem_append_left (by rw [List.length_replicate]; exact hi),
        List.getElem_replicate, add_zero,
        List.getElem_append_left (by rw [htake]; exact hi), List.getElem_take]
    · rw [List.getElem_append_right (by rw [List.length_replicate]; exact hi),
        List.getElem_replicate, List.getElem_append_right (by rw [htake]; exact hi)]
      have hidx : s.top.length - k + (i - (s.top.take (s.top.length - k)).length) = i := by
        rw [htake]; omega
      simp only [List.getElem_map, List.getElem_drop, hidx]
  · simp only [add_bot, unitTopBlock_bot, rightAddList_replicate_zero_right,
      padLeftList_of_le le_rfl]

/-- Adding `unitBotBlock` of width `k ≤ s.bot.length` leaves `s.top` unchanged and increments the
last `k` entries of `s.bot`. -/
theorem rightAdd_unitBotBlock_eq {s : PartitionSymbol} {k : ℕ} (hk : k ≤ s.bot.length) :
    s + unitBotBlock s.top.length s.bot.length k = ⟨s.top, incTailList k s.bot⟩ := by
  ext1
  · simp only [add_top, unitBotBlock_top, rightAddList_replicate_zero_right,
      padLeftList_of_le le_rfl]
  · simp only [add_bot, unitBotBlock_bot, rightAddList_def, padLeftList_length,
      List.length_replicate]
    rw [max_eq_left hk, max_self, padLeftList_of_le le_rfl,
      padLeftList_of_le (by simp), padLeftList_def, List.length_replicate, incTailList_def]
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
    rw [List.getElem_zipWith]
    have htake : (s.bot.take (s.bot.length - k)).length = s.bot.length - k := by simp
    rcases lt_or_ge i (s.bot.length - k) with hi | hi
    · rw [List.getElem_append_left (by rw [List.length_replicate]; exact hi),
        List.getElem_replicate, add_zero,
        List.getElem_append_left (by rw [htake]; exact hi), List.getElem_take]
    · rw [List.getElem_append_right (by rw [List.length_replicate]; exact hi),
        List.getElem_replicate, List.getElem_append_right (by rw [htake]; exact hi)]
      have hidx : s.bot.length - k + (i - (s.bot.take (s.bot.length - k)).length) = i := by
        rw [htake]; omega
      simp only [List.getElem_map, List.getElem_drop, hidx]

/-! ### 2. Interval-shift helpers for `shiftedSeq`, `rawOdds`, and `rawEvens` -/

private def rangeFrom (k n : ℕ) : List ℕ :=
  (List.range n).map (k + ·)

private def oddsRange (k n : ℕ) : List ℕ :=
  (rangeFrom k n).filter (fun x ↦ x % 2 == 1)

private def evensRange (k n : ℕ) : List ℕ :=
  (rangeFrom k n).filter (fun x ↦ x % 2 == 0)

private lemma rangeFrom_zero (k : ℕ) : rangeFrom k 0 = [] := rfl

private lemma rangeFrom_succ (k n : ℕ) :
    rangeFrom k (n + 1) = rangeFrom k n ++ [k + n] := by
  simp [rangeFrom, List.range_succ, List.map_append]

private lemma rangeFrom_succ_cons (k n : ℕ) :
    rangeFrom k (n + 1) = k :: rangeFrom (k + 1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rangeFrom_succ, ih, List.cons_append, rangeFrom_succ]
    simp [Nat.add_assoc, Nat.add_comm 1 n]

private lemma rangeFrom_add (k a b : ℕ) :
    rangeFrom k (a + b) = rangeFrom k a ++ rangeFrom (k + a) b := by
  induction b with
  | zero => simp [rangeFrom_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, rangeFrom_succ, ih, rangeFrom_succ, List.append_assoc,
      Nat.add_assoc]

private lemma shiftedSeq_replicate_append (s v : ℕ) (tail : List ℕ) :
    shiftedSeq (List.replicate s v ++ tail) =
      (rangeFrom (tail.length + v) s).reverse ++ shiftedSeq tail := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [List.replicate_succ, List.cons_append, shiftedSeq_cons, List.length_append,
      List.length_replicate, ih, rangeFrom_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.cons_append]
    exact congrArg (· :: _) (by omega)

private lemma rawOdds_replicate_append (s v : ℕ) (tail : List ℕ) :
    rawOdds (List.replicate s v ++ tail) = rawOdds tail ++ oddsRange (tail.length + v) s := by
  rw [rawOdds_def, shiftedSeq_replicate_append, List.reverse_append, List.reverse_reverse,
    List.filter_append, ← rawOdds_def, oddsRange]

private lemma rawEvens_replicate_append (s v : ℕ) (tail : List ℕ) :
    rawEvens (List.replicate s v ++ tail) = rawEvens tail ++ evensRange (tail.length + v) s := by
  rw [rawEvens_def, shiftedSeq_replicate_append, List.reverse_append, List.reverse_reverse,
    List.filter_append, ← rawEvens_def, evensRange]

private lemma oddsRange_succ (k n : ℕ) :
    oddsRange k (n + 1) =
      if (k + n) % 2 = 1 then oddsRange k n ++ [k + n] else oddsRange k n := by
  rw [oddsRange, rangeFrom_succ, List.filter_append, ← oddsRange]
  split_ifs with h
  · simp [h]
  · simp [show (k + n) % 2 = 0 by omega]

private lemma evensRange_succ (k n : ℕ) :
    evensRange k (n + 1) =
      if (k + n) % 2 = 0 then evensRange k n ++ [k + n] else evensRange k n := by
  rw [evensRange, rangeFrom_succ, List.filter_append, ← evensRange]
  split_ifs with h
  · simp [h]
  · simp [show (k + n) % 2 = 1 by omega]

private lemma oddsRange_add (k a b : ℕ) :
    oddsRange k (a + b) = oddsRange k a ++ oddsRange (k + a) b := by
  rw [oddsRange, rangeFrom_add, List.filter_append, ← oddsRange, ← oddsRange]

private lemma evensRange_add (k a b : ℕ) :
    evensRange k (a + b) = evensRange k a ++ evensRange (k + a) b := by
  rw [evensRange, rangeFrom_add, List.filter_append, ← evensRange, ← evensRange]

private lemma oddsRange_add_two (k n : ℕ) :
    oddsRange (k + 2) n = (oddsRange k n).map (· + 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [oddsRange_succ, oddsRange_succ, ih]
    have hm : (k + 2 + n) % 2 = (k + n) % 2 := by omega
    rw [hm]
    split_ifs <;> simp [add_right_comm]

private lemma evensRange_add_two (k n : ℕ) :
    evensRange (k + 2) n = (evensRange k n).map (· + 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evensRange_succ, evensRange_succ, ih]
    have hm : (k + 2 + n) % 2 = (k + n) % 2 := by omega
    rw [hm]
    split_ifs <;> simp [add_right_comm]

private lemma oddsRange_even_len (k b : ℕ) : (oddsRange k (2 * b)).length = b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.mul_add, Nat.mul_one, oddsRange_succ, oddsRange_succ]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have h1 : (k + 2 * b) % 2 ≠ 1 := by omega
      have h2 : (k + (2 * b + 1)) % 2 = 1 := by omega
      rw [ite_eq_right h1, ite_eq_left h2, List.length_append, List.length_singleton, ih]
    · have h1 : (k + 2 * b) % 2 = 1 := by omega
      have h2 : (k + (2 * b + 1)) % 2 ≠ 1 := by omega
      rw [ite_eq_left h1, ite_eq_right h2, List.length_append, List.length_singleton, ih]

private lemma evensRange_even_len (k b : ℕ) : (evensRange k (2 * b)).length = b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.mul_add, Nat.mul_one, evensRange_succ, evensRange_succ]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have h1 : (k + 2 * b) % 2 = 0 := by omega
      have h2 : (k + (2 * b + 1)) % 2 ≠ 0 := by omega
      rw [ite_eq_left h1, ite_eq_right h2, List.length_append, List.length_singleton, ih]
    · have h1 : (k + 2 * b) % 2 ≠ 0 := by omega
      have h2 : (k + (2 * b + 1)) % 2 = 0 := by omega
      rw [ite_eq_right h1, ite_eq_left h2, List.length_append, List.length_singleton, ih]

private lemma oddsRange_succ_even_of_even {k b : ℕ} (hk : k % 2 = 0) :
    oddsRange (k + 1) (2 * b) = oddsRange k (2 * b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.mul_add, Nat.mul_one, oddsRange_succ, oddsRange_succ, oddsRange_succ, oddsRange_succ,
      ih]
    have h1 : (k + 1 + 2 * b) % 2 = 1 := by omega
    have h2 : (k + 1 + (2 * b + 1)) % 2 ≠ 1 := by omega
    have h3 : (k + 2 * b) % 2 ≠ 1 := by omega
    have h4 : (k + (2 * b + 1)) % 2 = 1 := by omega
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
    simp [Nat.add_assoc, Nat.add_comm 1 (2 * b)]

private lemma evensRange_succ_even_of_even {k b : ℕ} (hk : k % 2 = 0) :
    evensRange (k + 1) (2 * b) = (evensRange k (2 * b)).map (· + 2) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.mul_add, Nat.mul_one, evensRange_succ, evensRange_succ, evensRange_succ,
      evensRange_succ, ih]
    have h1 : (k + 1 + 2 * b) % 2 ≠ 0 := by omega
    have h2 : (k + 1 + (2 * b + 1)) % 2 = 0 := by omega
    have h3 : (k + 2 * b) % 2 = 0 := by omega
    have h4 : (k + (2 * b + 1)) % 2 ≠ 0 := by omega
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4, List.map_append,
      List.map_singleton]
    simp [Nat.add_assoc]
    omega

private lemma evensRange_succ_even_of_odd {k b : ℕ} (hk : k % 2 = 1) :
    evensRange (k + 1) (2 * b) = evensRange k (2 * b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.mul_add, Nat.mul_one, evensRange_succ, evensRange_succ, evensRange_succ,
      evensRange_succ, ih]
    have h1 : (k + 1 + 2 * b) % 2 = 0 := by omega
    have h2 : (k + 1 + (2 * b + 1)) % 2 ≠ 0 := by omega
    have h3 : (k + 2 * b) % 2 ≠ 0 := by omega
    have h4 : (k + (2 * b + 1)) % 2 = 0 := by omega
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
    simp [Nat.add_assoc, Nat.add_comm 1 (2 * b)]

private lemma oddsRange_succ_even_of_odd {k b : ℕ} (hk : k % 2 = 1) :
    oddsRange (k + 1) (2 * b) = (oddsRange k (2 * b)).map (· + 2) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.mul_add, Nat.mul_one, oddsRange_succ, oddsRange_succ, oddsRange_succ, oddsRange_succ,
      ih]
    have h1 : (k + 1 + 2 * b) % 2 ≠ 1 := by omega
    have h2 : (k + 1 + (2 * b + 1)) % 2 = 1 := by omega
    have h3 : (k + 2 * b) % 2 = 1 := by omega
    have h4 : (k + (2 * b + 1)) % 2 ≠ 1 := by omega
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4, List.map_append,
      List.map_singleton]
    simp [Nat.add_assoc]
    omega

private lemma oddsRange_getElem_of_odd {k n j : ℕ} (hk : k % 2 = 1)
    (hj : j < (oddsRange k n).length) :
    (oddsRange k n)[j] = k + 2 * j := by
  induction n generalizing j with
  | zero => simp [oddsRange, rangeFrom] at hj
  | succ n ih =>
    rcases Nat.mod_two_eq_zero_or_one (k + n) with hn | hn
    · have hsub : oddsRange k (n + 1) = oddsRange k n := by
        rw [oddsRange_succ, ite_eq_right (by omega)]
      simp only [hsub] at hj ⊢
      exact ih hj
    · have hsub : oddsRange k (n + 1) = oddsRange k n ++ [k + n] := by
        rw [oddsRange_succ, ite_eq_left hn]
      simp only [hsub] at hj ⊢
      rw [List.length_append, List.length_singleton] at hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · rw [List.getElem_append_left hj']
        exact ih hj'
      · rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        have hlen : n = 2 * (oddsRange k n).length := by
          rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [hm, show m + m = 2 * m by omega, oddsRange_even_len]
          · exfalso; omega
        omega

private lemma oddsRange_eq_getElem {k n j : ℕ} (hj : j < (oddsRange k n).length) :
    (oddsRange k n)[j] = (if k % 2 = 1 then k else k + 1) + 2 * j := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · simp only [show k % 2 ≠ 1 by omega, ↓reduceIte]
    rcases n with _ | n
    · simp [oddsRange, rangeFrom] at hj
    · have h0 : oddsRange k (n + 1) = oddsRange (k + 1) n := by
        rw [oddsRange, oddsRange, rangeFrom_succ_cons, List.filter_cons_of_neg (by simp; omega)]
      have hj' : j < (oddsRange (k + 1) n).length := by simpa [h0] using hj
      have hg := oddsRange_getElem_of_odd (k := k + 1) (n := n) (by omega) hj'
      simpa [h0] using hg
  · simp only [hk, ↓reduceIte]
    exact oddsRange_getElem_of_odd hk hj

private lemma evensRange_getElem_of_even {k n j : ℕ} (hk : k % 2 = 0)
    (hj : j < (evensRange k n).length) :
    (evensRange k n)[j] = k + 2 * j := by
  induction n generalizing j with
  | zero => simp [evensRange, rangeFrom] at hj
  | succ n ih =>
    rcases Nat.mod_two_eq_zero_or_one (k + n) with hn | hn
    · have hsub : evensRange k (n + 1) = evensRange k n ++ [k + n] := by
        rw [evensRange_succ, ite_eq_left hn]
      simp only [hsub] at hj ⊢
      rw [List.length_append, List.length_singleton] at hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · rw [List.getElem_append_left hj']
        exact ih hj'
      · rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        have hlen : n = 2 * (evensRange k n).length := by
          rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [hm, show m + m = 2 * m by omega, evensRange_even_len]
          · exfalso; omega
        omega
    · have hsub : evensRange k (n + 1) = evensRange k n := by
        rw [evensRange_succ, ite_eq_right (by omega)]
      simp only [hsub] at hj ⊢
      exact ih hj

private lemma evensRange_eq_getElem {k n j : ℕ} (hj : j < (evensRange k n).length) :
    (evensRange k n)[j] = (if k % 2 = 0 then k else k + 1) + 2 * j := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · simp only [hk, ↓reduceIte]
    exact evensRange_getElem_of_even hk hj
  · simp only [show k % 2 ≠ 0 by omega, ↓reduceIte]
    rcases n with _ | n
    · simp [evensRange, rangeFrom] at hj
    · have h0 : evensRange k (n + 1) = evensRange (k + 1) n := by
        rw [evensRange, evensRange, rangeFrom_succ_cons, List.filter_cons_of_neg (by simp; omega)]
      have hj' : j < (evensRange (k + 1) n).length := by simpa [h0] using hj
      have hg := evensRange_getElem_of_even (k := k + 1) (n := n) (by omega) hj'
      simpa [h0] using hg

private lemma rawAlpha_append_map_add_two {p q : List ℕ}
    (hq1 : ∀ x ∈ q, 1 ≤ x)
    (hguard : ∀ i, p.length ≤ i → ∀ hi : i < p.length + q.length,
      i ≤ ((p ++ q)[i]'(by rw [List.length_append]; exact hi) - 1) / 2) :
    (p ++ q.map (· + 2)).mapIdx (fun i x ↦ (x - 1) / 2 - i) =
      incTailList q.length ((p ++ q).mapIdx (fun i x ↦ (x - 1) / 2 - i)) := by
  rw [incTailList_def]
  have htake : ((p ++ q).mapIdx (fun i x ↦ (x - 1) / 2 - i)).length - q.length = p.length := by
    simp
  have htlen : (((p ++ q).mapIdx (fun i x ↦ (x - 1) / 2 - i)).take
      (((p ++ q).mapIdx (fun i x ↦ (x - 1) / 2 - i)).length - q.length)).length = p.length := by
    simp
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  simp only [List.length_mapIdx, List.length_append, List.length_map] at hi1
  rw [List.getElem_mapIdx]
  rcases lt_or_ge i p.length with hi | hi
  · rw [List.getElem_append_left hi, List.getElem_append_left (by rw [htlen]; exact hi),
      List.getElem_take, List.getElem_mapIdx, List.getElem_append_left hi]
  · rw [List.getElem_append_right hi, List.getElem_map,
      List.getElem_append_right (by rw [htlen]; exact hi), List.getElem_map, List.getElem_drop]
    have hidx_eq : ((p ++ q).mapIdx (fun i x ↦ (x - 1) / 2 - i)).length - q.length +
        (i - (((p ++ q).mapIdx (fun i x ↦ (x - 1) / 2 - i)).take
          (((p ++ q).mapIdx (fun i x ↦ (x - 1) / 2 - i)).length - q.length)).length) = i := by
      simp only [htake, List.length_take]
      omega
    simp only [hidx_eq, List.getElem_mapIdx, List.getElem_append_right hi]
    have hx1 : 1 ≤ q[i - p.length]'(by omega) := hq1 _ (List.getElem_mem (by omega))
    have hg := hguard i hi (by omega)
    rw [List.getElem_append_right hi] at hg
    omega

private lemma rawBeta_append_map_add_two {p q : List ℕ}
    (hguard : ∀ i, p.length ≤ i → ∀ hi : i < p.length + q.length,
      i ≤ ((p ++ q)[i]'(by rw [List.length_append]; exact hi)) / 2) :
    (p ++ q.map (· + 2)).mapIdx (fun i x ↦ x / 2 - i) =
      incTailList q.length ((p ++ q).mapIdx (fun i x ↦ x / 2 - i)) := by
  rw [incTailList_def]
  have htake : ((p ++ q).mapIdx (fun i x ↦ x / 2 - i)).length - q.length = p.length := by
    simp
  have htlen : (((p ++ q).mapIdx (fun i x ↦ x / 2 - i)).take
      (((p ++ q).mapIdx (fun i x ↦ x / 2 - i)).length - q.length)).length = p.length := by
    simp
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  simp only [List.length_mapIdx, List.length_append, List.length_map] at hi1
  rw [List.getElem_mapIdx]
  rcases lt_or_ge i p.length with hi | hi
  · rw [List.getElem_append_left hi, List.getElem_append_left (by rw [htlen]; exact hi),
      List.getElem_take, List.getElem_mapIdx, List.getElem_append_left hi]
  · rw [List.getElem_append_right hi, List.getElem_map,
      List.getElem_append_right (by rw [htlen]; exact hi), List.getElem_map, List.getElem_drop]
    have hidx_eq : ((p ++ q).mapIdx (fun i x ↦ x / 2 - i)).length - q.length +
        (i - (((p ++ q).mapIdx (fun i x ↦ x / 2 - i)).take
          (((p ++ q).mapIdx (fun i x ↦ x / 2 - i)).length - q.length)).length) = i := by
      simp only [htake, List.length_take]
      omega
    simp only [hidx_eq, List.getElem_mapIdx, List.getElem_append_right hi]
    have hg := hguard i hi (by omega)
    rw [List.getElem_append_right hi] at hg
    omega

/-- Lower bound on both row lengths of `rawSymbol xs` when `xs` starts with `a ≥ 2 * b` equal
entries. -/
theorem rawSymbol_length_ge_of_const_prefix {xs : List ℕ} {b a : ℕ}
    (hba : 2 * b ≤ a) (hpref : ∀ i < a, i < xs.length ∧ xs.getD i 0 = xs.headD 0) :
    b ≤ (rawSymbol xs).top.length ∧ b ≤ (rawSymbol xs).bot.length := by
  have hxs := eq_replicate_append_drop_of_const_prefix hpref hba
  set v := xs.headD 0
  set tail := xs.drop (2 * b)
  have ho_eq : rawOdds xs = rawOdds tail ++ oddsRange (tail.length + v) (2 * b) := by
    conv_lhs => rw [hxs]
    exact rawOdds_replicate_append (2 * b) v tail
  have he_eq : rawEvens xs = rawEvens tail ++ evensRange (tail.length + v) (2 * b) := by
    conv_lhs => rw [hxs]
    exact rawEvens_replicate_append (2 * b) v tail
  constructor
  · rw [rawSymbol_top, rawAlpha_length, ho_eq, List.length_append, oddsRange_even_len]
    omega
  · rw [rawSymbol_bot, rawBeta_length, he_eq, List.length_append, evensRange_even_len]
    omega

/-! ### 3. Core column-addition lemmas (Lemmas 3.1, 3.3, and 3.4) -/

/-- **Even-column symbol update**:
if the first `2 * b` parts of a weakly decreasing list `xs` are equal (`λ₁ = ... = λ_{2b}`),
adding `1^{2b}` increments the last `b` entries of the top row when `xs.length + xs.headD 0` is
odd, and increments the last `b` entries of the bottom row when `xs.length + xs.headD 0` is even. -/
theorem lemma_Lsy {xs : List ℕ} (hsort : xs.SortedGE) (b : ℕ)
    (hpref : ∀ i < 2 * b, i < xs.length ∧ xs.getD i 0 = xs.headD 0) :
    (b ≤ (rawSymbol xs).top.length ∧ b ≤ (rawSymbol xs).bot.length) ∧
      if (xs.length + xs.headD 0) % 2 = 1 then
        rawSymbol (addOnesColList (2 * b) xs) =
          rawSymbol xs + unitTopBlock (rawSymbol xs).top.length (rawSymbol xs).bot.length b
      else
        rawSymbol (addOnesColList (2 * b) xs) =
          rawSymbol xs + unitBotBlock (rawSymbol xs).top.length (rawSymbol xs).bot.length b := by
  have hxs := eq_replicate_append_drop_of_const_prefix hpref le_rfl
  set v := xs.headD 0
  set tail := xs.drop (2 * b)
  have hlen : xs.length = 2 * b + tail.length := by
    conv_lhs => rw [hxs]
    simp [tail]
  have hmod : (tail.length + v) % 2 = (xs.length + xs.headD 0) % 2 := by
    rw [hlen]; omega
  have ho_eq : rawOdds xs = rawOdds tail ++ oddsRange (tail.length + v) (2 * b) := by
    conv_lhs => rw [hxs]
    exact rawOdds_replicate_append (2 * b) v tail
  have he_eq : rawEvens xs = rawEvens tail ++ evensRange (tail.length + v) (2 * b) := by
    conv_lhs => rw [hxs]
    exact rawEvens_replicate_append (2 * b) v tail
  have hblen1 : b ≤ (rawSymbol xs).top.length := by
    rw [rawSymbol_top, rawAlpha_length, ho_eq, List.length_append, oddsRange_even_len]
    omega
  have hblen2 : b ≤ (rawSymbol xs).bot.length := by
    rw [rawSymbol_bot, rawBeta_length, he_eq, List.length_append, evensRange_even_len]
    omega
  refine ⟨⟨hblen1, hblen2⟩, ?_⟩
  have hadd : addOnesColList (2 * b) xs = List.replicate (2 * b) (v + 1) ++ tail := by
    conv_lhs => rw [hxs]
    exact addOnesColList_replicate_append (2 * b) v tail
  have ho_new : rawOdds (addOnesColList (2 * b) xs) =
      rawOdds tail ++ oddsRange (tail.length + (v + 1)) (2 * b) := by
    rw [hadd]
    exact rawOdds_replicate_append (2 * b) (v + 1) tail
  have he_new : rawEvens (addOnesColList (2 * b) xs) =
      rawEvens tail ++ evensRange (tail.length + (v + 1)) (2 * b) := by
    rw [hadd]
    exact rawEvens_replicate_append (2 * b) (v + 1) tail
  split_ifs with hp
  · have hodd_k : (tail.length + v) % 2 = 1 := by omega
    rw [rightAdd_unitTopBlock_eq hblen1, rawSymbol_def]
    ext1
    · rw [rawSymbol_top, rawAlpha_def, ho_new, show tail.length + (v + 1) =
        tail.length + v + 1 by omega, oddsRange_succ_even_of_odd hodd_k]
      have hguard : ∀ i, (rawOdds tail).length ≤ i →
          ∀ hi2 : i < (rawOdds tail).length + (oddsRange (tail.length + v) (2 * b)).length,
            i ≤ (((rawOdds tail ++ oddsRange (tail.length + v) (2 * b))[i]'(by
              rw [List.length_append]; exact hi2)) - 1) / 2 := by
        intro i _ hi2
        have hi' : i < (rawOdds xs).length := by rw [ho_eq, List.length_append]; exact hi2
        simpa [ho_eq] using le_div_two_of_rawOdds hsort hi'
      have hq1 : ∀ x ∈ oddsRange (tail.length + v) (2 * b), 1 ≤ x := by
        intro x hx
        rw [oddsRange, List.mem_filter] at hx
        have := beq_iff_eq.mp hx.2
        omega
      rw [rawAlpha_append_map_add_two hq1 hguard, oddsRange_even_len, ← ho_eq, ← rawAlpha_def]
    · simp [rawSymbol_bot, rawBeta_def, he_new, show tail.length + (v + 1) =
        tail.length + v + 1 by omega, evensRange_succ_even_of_odd hodd_k, he_eq]
  · have hev_k : (tail.length + v) % 2 = 0 := by omega
    rw [rightAdd_unitBotBlock_eq hblen2, rawSymbol_def]
    ext1
    · simp [rawSymbol_top, rawAlpha_def, ho_new, show tail.length + (v + 1) =
        tail.length + v + 1 by omega, oddsRange_succ_even_of_even hev_k, ho_eq]
    · rw [rawSymbol_bot, rawBeta_def, he_new, show tail.length + (v + 1) =
        tail.length + v + 1 by omega, evensRange_succ_even_of_even hev_k]
      have hguard : ∀ i, (rawEvens tail).length ≤ i →
          ∀ hi2 : i < (rawEvens tail).length + (evensRange (tail.length + v) (2 * b)).length,
            i ≤ ((rawEvens tail ++ evensRange (tail.length + v) (2 * b))[i]'(by
              rw [List.length_append]; exact hi2)) / 2 := by
        intro i _ hi2
        have hi' : i < (rawEvens xs).length := by rw [he_eq, List.length_append]; exact hi2
        simpa [he_eq] using le_div_two_of_rawEvens hsort hi'
      rw [rawBeta_append_map_add_two hguard, evensRange_even_len, ← he_eq, ← rawBeta_def]

/-- **Equal-tail structure of symbols**:
if the first `a` parts of a weakly decreasing list `xs` are equal, with `2 * b ≤ a` and `2 ≤ a`,
then the last `b` entries of `(rawSymbol xs).top` are all equal, the last `b` entries of
`(rawSymbol xs).bot` are all equal, and the rightmost entries satisfy
`β_last = α_last - t + 1` when `xs.length + xs.headD 0` is odd, or `β_last = α_last - t` when
`xs.length + xs.headD 0` is even, where `t = (rawSymbol xs).bot.length -
(rawSymbol xs).top.length`. -/
theorem lemma_Lsysy {xs : List ℕ} (hsort : xs.SortedGE) (b a : ℕ)
    (hba : 2 * b ≤ a) (ha2 : 2 ≤ a)
    (hpref : ∀ i < a, i < xs.length ∧ xs.getD i 0 = xs.headD 0) :
    let s := rawSymbol xs
    (1 ≤ s.top.length ∧ 1 ≤ s.bot.length) ∧
      (∀ (i : ℕ) (hi : i < b), s.top[s.top.length - 1 - i]'(by
          have h : b ≤ s.top.length := (rawSymbol_length_ge_of_const_prefix hba hpref).1
          omega) =
        s.top[s.top.length - 1]'(by
          have h : b ≤ s.top.length := (rawSymbol_length_ge_of_const_prefix hba hpref).1
          omega)) ∧
      (∀ (i : ℕ) (hi : i < b), s.bot[s.bot.length - 1 - i]'(by
          have h : b ≤ s.bot.length := (rawSymbol_length_ge_of_const_prefix hba hpref).2
          omega) =
        s.bot[s.bot.length - 1]'(by
          have h : b ≤ s.bot.length := (rawSymbol_length_ge_of_const_prefix hba hpref).2
          omega)) ∧
      let t : ℤ := (s.bot.length : ℤ) - s.top.length
      if (xs.length + xs.headD 0) % 2 = 1 then
        (s.bot[s.bot.length - 1]'(by
            have h : 1 ≤ s.bot.length :=
              (rawSymbol_length_ge_of_const_prefix (by omega : 2 * 1 ≤ a) hpref).2
            omega) : ℤ) =
          s.top[s.top.length - 1]'(by
            have h : 1 ≤ s.top.length :=
              (rawSymbol_length_ge_of_const_prefix (by omega : 2 * 1 ≤ a) hpref).1
            omega) - t + 1
      else
        (s.bot[s.bot.length - 1]'(by
            have h : 1 ≤ s.bot.length :=
              (rawSymbol_length_ge_of_const_prefix (by omega : 2 * 1 ≤ a) hpref).2
            omega) : ℤ) =
          s.top[s.top.length - 1]'(by
            have h : 1 ≤ s.top.length :=
              (rawSymbol_length_ge_of_const_prefix (by omega : 2 * 1 ≤ a) hpref).1
            omega) - t := by
  have h1 := rawSymbol_length_ge_of_const_prefix (by omega : 2 * 1 ≤ a) hpref
  have hb := rawSymbol_length_ge_of_const_prefix hba hpref
  have htop1 : 1 ≤ (rawSymbol xs).top.length := h1.1
  have hbot1 : 1 ≤ (rawSymbol xs).bot.length := h1.2
  dsimp only
  refine ⟨⟨htop1, hbot1⟩, ?_, ?_, ?_⟩
  · intro i hi
    have hxs := eq_replicate_append_drop_of_const_prefix hpref hba
    set v := xs.headD 0
    set tail := xs.drop (2 * b)
    have ho_eq : rawOdds xs = rawOdds tail ++ oddsRange (tail.length + v) (2 * b) := by
      conv_lhs => rw [hxs]; exact rawOdds_replicate_append (2 * b) v tail
    have hob : (oddsRange (tail.length + v) (2 * b)).length = b := oddsRange_even_len _ _
    simp only [rawSymbol_top, rawAlpha_def, ho_eq, List.length_mapIdx, List.getElem_mapIdx]
    have hlen_o : (rawOdds tail ++ oddsRange (tail.length + v) (2 * b)).length =
        (rawOdds tail).length + b := by rw [List.length_append, hob]
    have hidx1 : (rawOdds tail).length ≤ (rawOdds xs).length - 1 - i := by
      rw [ho_eq, List.length_append, hob]; omega
    have hidx2 : (rawOdds tail).length ≤ (rawOdds xs).length - 1 := by
      rw [ho_eq, List.length_append, hob]; omega
    have hg1 := oddsRange_eq_getElem (k := tail.length + v) (n := 2 * b)
      (j := ((rawOdds xs).length - 1 - i) - (rawOdds tail).length)
      (by rw [ho_eq, List.length_append, hob]; omega)
    have hg2 := oddsRange_eq_getElem (k := tail.length + v) (n := 2 * b)
      (j := ((rawOdds xs).length - 1) - (rawOdds tail).length)
      (by rw [ho_eq, List.length_append, hob]; omega)
    have hdiv1 := le_div_two_of_rawOdds hsort (i := (rawOdds xs).length - 1 - i) (by
      have hlen : (rawOdds xs).length = (rawSymbol xs).top.length := by simp
      omega)
    have hdiv2 := le_div_two_of_rawOdds hsort (i := (rawOdds xs).length - 1) (by
      have hlen : (rawOdds xs).length = (rawSymbol xs).top.length := by simp
      omega)
    simp only [ho_eq] at hdiv1 hdiv2 hg1 hg2
    simp only [hlen_o] at hdiv1 hdiv2 hg1 hg2 ⊢
    rw [List.getElem_append_right (by omega), hg1, List.getElem_append_right (by omega), hg2]
    set base := if (tail.length + v) % 2 = 1 then tail.length + v else tail.length + v + 1
    have hbase : base % 2 = 1 := by
      dsimp [base]; split_ifs with h <;> omega
    omega
  · intro i hi
    have hxs := eq_replicate_append_drop_of_const_prefix hpref hba
    set v := xs.headD 0
    set tail := xs.drop (2 * b)
    have he_eq : rawEvens xs = rawEvens tail ++ evensRange (tail.length + v) (2 * b) := by
      conv_lhs => rw [hxs]; exact rawEvens_replicate_append (2 * b) v tail
    have heb : (evensRange (tail.length + v) (2 * b)).length = b := evensRange_even_len _ _
    simp only [rawSymbol_bot, rawBeta_def, he_eq, List.length_mapIdx, List.getElem_mapIdx]
    have hlen_e : (rawEvens tail ++ evensRange (tail.length + v) (2 * b)).length =
        (rawEvens tail).length + b := by rw [List.length_append, heb]
    have hidx1 : (rawEvens tail).length ≤ (rawEvens xs).length - 1 - i := by
      rw [he_eq, List.length_append, heb]; omega
    have hidx2 : (rawEvens tail).length ≤ (rawEvens xs).length - 1 := by
      rw [he_eq, List.length_append, heb]; omega
    have hg1 := evensRange_eq_getElem (k := tail.length + v) (n := 2 * b)
      (j := ((rawEvens xs).length - 1 - i) - (rawEvens tail).length)
      (by rw [he_eq, List.length_append, heb]; omega)
    have hg2 := evensRange_eq_getElem (k := tail.length + v) (n := 2 * b)
      (j := ((rawEvens xs).length - 1) - (rawEvens tail).length)
      (by rw [he_eq, List.length_append, heb]; omega)
    have hdiv1 := le_div_two_of_rawEvens hsort (i := (rawEvens xs).length - 1 - i) (by
      have hlen : (rawEvens xs).length = (rawSymbol xs).bot.length := by simp
      omega)
    have hdiv2 := le_div_two_of_rawEvens hsort (i := (rawEvens xs).length - 1) (by
      have hlen : (rawEvens xs).length = (rawSymbol xs).bot.length := by simp
      omega)
    simp only [he_eq] at hdiv1 hdiv2 hg1 hg2
    simp only [hlen_e] at hdiv1 hdiv2 hg1 hg2 ⊢
    rw [List.getElem_append_right (by omega), hg1, List.getElem_append_right (by omega), hg2]
    set base := if (tail.length + v) % 2 = 0 then tail.length + v else tail.length + v + 1
    have hbase : base % 2 = 0 := by
      dsimp [base]; split_ifs with h <;> omega
    omega
  · have hxs := eq_replicate_append_drop_of_const_prefix hpref ha2
    set v := xs.headD 0
    set tail := xs.drop 2
    have hlen : xs.length = 2 + tail.length := by
      conv_lhs => rw [hxs]
      simp [tail]; omega
    have ho_eq : rawOdds xs = rawOdds tail ++ oddsRange (tail.length + v) 2 := by
      conv_lhs => rw [hxs]; exact rawOdds_replicate_append 2 v tail
    have he_eq : rawEvens xs = rawEvens tail ++ evensRange (tail.length + v) 2 := by
      conv_lhs => rw [hxs]; exact rawEvens_replicate_append 2 v tail
    have ho1 : (oddsRange (tail.length + v) 2).length = 1 := oddsRange_even_len _ 1
    have he1 : (evensRange (tail.length + v) 2).length = 1 := evensRange_even_len _ 1
    have hdiv_o := le_div_two_of_rawOdds hsort (i := (rawOdds xs).length - 1) (by
      have hl : (rawOdds xs).length = (rawSymbol xs).top.length := by simp
      omega)
    have hdiv_e := le_div_two_of_rawEvens hsort (i := (rawEvens xs).length - 1) (by
      have hl : (rawEvens xs).length = (rawSymbol xs).bot.length := by simp
      omega)
    have hgo := oddsRange_eq_getElem (k := tail.length + v) (n := 2) (j := 0) (by omega)
    have hge := evensRange_eq_getElem (k := tail.length + v) (n := 2) (j := 0) (by omega)
    simp only [rawSymbol_top, rawSymbol_bot, rawAlpha_def, rawBeta_def, List.length_mapIdx,
      List.getElem_mapIdx] at hdiv_o hdiv_e ⊢
    simp only [ho_eq, he_eq, List.length_append, ho1, he1] at hdiv_o hdiv_e ⊢
    have heo : (rawOdds tail ++ oddsRange (tail.length + v) 2)[(rawOdds tail).length + 1 - 1]'(by
        rw [List.length_append, ho1]; omega) =
        (oddsRange (tail.length + v) 2)[0]'(by omega) := by
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    have hee : (rawEvens tail ++ evensRange (tail.length + v) 2)[(rawEvens tail).length + 1 - 1]'(by
        rw [List.length_append, he1]; omega) =
        (evensRange (tail.length + v) 2)[0]'(by omega) := by
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    rw [heo, hgo] at hdiv_o ⊢
    rw [hee, hge] at hdiv_e ⊢
    by_cases hp : (xs.length + v) % 2 = 1
    · have hk_odd : (tail.length + v) % 2 = 1 := by omega
      simp only [hp, hk_odd, one_ne_zero, Nat.mul_zero, Nat.add_zero, ↓reduceIte]
        at hdiv_o hdiv_e ⊢
      omega
    · have hk_even : (tail.length + v) % 2 = 0 := by omega
      simp only [hp, hk_even, zero_ne_one, Nat.mul_zero, Nat.add_zero, ↓reduceIte]
        at hdiv_o hdiv_e ⊢
      omega

private lemma mapIdx_append_singleton {α β : Type*} (l : List α) (a : α) (f : ℕ → α → β) :
    (l ++ [a]).mapIdx f = l.mapIdx f ++ [f l.length a] := by
  induction l generalizing f with
  | nil => rfl
  | cons b t ih => simp [List.mapIdx_cons, ih]

/-- **Odd-column symbol update**:
when `λ₁ = ... = λ_a` with `2 * b + 1 < a`, adding `1^{2b+1}` either appends `α_last` to the
top row, drops `β_last` from the bottom row and increments the last `b` remaining bottom entries
(when `xs.length + xs.headD 0` is odd), or drops `α_last` from the top row, increments the last
`b` remaining top entries and appends `β_last` to the bottom row (when `xs.length + xs.headD 0`
is even). -/
theorem lemma_Lo {xs : List ℕ} (hsort : xs.SortedGE) (b a : ℕ)
    (hba : 2 * b + 1 < a)
    (hpref : ∀ i < a, i < xs.length ∧ xs.getD i 0 = xs.headD 0) :
    let s := rawSymbol xs
    (1 ≤ s.top.length ∧ 1 ≤ s.bot.length ∧ b + 1 ≤ s.top.length ∧ b + 1 ≤ s.bot.length) ∧
      if (xs.length + xs.headD 0) % 2 = 1 then
        rawSymbol (addOnesColList (2 * b + 1) xs) =
          ⟨s.top ++ [s.top[s.top.length - 1]'(by
              have h : b + 1 ≤ s.top.length :=
                (rawSymbol_length_ge_of_const_prefix (by omega : 2 * (b + 1) ≤ a) hpref).1
              omega)],
            incTailList b s.bot.dropLast⟩
      else
        rawSymbol (addOnesColList (2 * b + 1) xs) =
          ⟨incTailList b s.top.dropLast,
            s.bot ++ [s.bot[s.bot.length - 1]'(by
              have h : b + 1 ≤ s.bot.length :=
                (rawSymbol_length_ge_of_const_prefix (by omega : 2 * (b + 1) ≤ a) hpref).2
              omega)]⟩ := by
  have hb1 := rawSymbol_length_ge_of_const_prefix (by omega : 2 * (b + 1) ≤ a) hpref
  have hlen_top : b + 1 ≤ (rawSymbol xs).top.length := hb1.1
  have hlen_bot : b + 1 ≤ (rawSymbol xs).bot.length := hb1.2
  have hxs := eq_replicate_append_drop_of_const_prefix hpref (show 2 * b + 1 ≤ a by omega)
  have hxs2 := eq_replicate_append_drop_of_const_prefix hpref (show 2 * b + 2 ≤ a by omega)
  set v := xs.headD 0
  set tail := xs.drop (2 * b + 1)
  have htail_head : tail = v :: xs.drop (2 * b + 2) := by
    have h1 := hxs.symm.trans hxs2
    have heq : List.replicate (2 * b + 1) v ++ tail =
        List.replicate (2 * b + 1) v ++ (v :: xs.drop (2 * b + 2)) := by
      rw [h1, show 2 * b + 2 = (2 * b + 1) + 1 by omega, List.replicate_add, List.replicate_one,
        List.append_assoc, List.singleton_append]
    exact List.append_cancel_left heq
  set tail' := xs.drop (2 * b + 2)
  have htail_pos : 1 ≤ tail.length := by rw [htail_head]; simp
  have hlen : xs.length = 2 * b + 1 + tail.length := by
    conv_lhs => rw [hxs]
    simp [tail]
  have ho_eq : rawOdds xs = rawOdds tail ++ oddsRange (tail.length + v) (2 * b + 1) := by
    conv_lhs => rw [hxs]; exact rawOdds_replicate_append (2 * b + 1) v tail
  have he_eq : rawEvens xs = rawEvens tail ++ evensRange (tail.length + v) (2 * b + 1) := by
    conv_lhs => rw [hxs]; exact rawEvens_replicate_append (2 * b + 1) v tail
  have hadd : addOnesColList (2 * b + 1) xs = List.replicate (2 * b + 1) (v + 1) ++ tail := by
    conv_lhs => rw [hxs]; exact addOnesColList_replicate_append (2 * b + 1) v tail
  have ho_new : rawOdds (addOnesColList (2 * b + 1) xs) =
      rawOdds tail ++ oddsRange (tail.length + (v + 1)) (2 * b + 1) := by
    rw [hadd]; exact rawOdds_replicate_append (2 * b + 1) (v + 1) tail
  have he_new : rawEvens (addOnesColList (2 * b + 1) xs) =
      rawEvens tail ++ evensRange (tail.length + (v + 1)) (2 * b + 1) := by
    rw [hadd]; exact rawEvens_replicate_append (2 * b + 1) (v + 1) tail
  dsimp only
  refine ⟨⟨by omega, by omega, hlen_top, hlen_bot⟩, ?_⟩
  split_ifs with hp
  · have hk_even : (tail.length + v) % 2 = 0 := by rw [hlen] at hp; omega
    have hk_ne_odd : (tail.length + v) % 2 ≠ 1 := by omega
    have ho_old_eq : oddsRange (tail.length + v) (2 * b + 1) =
        oddsRange (tail.length + v) (2 * b) := by
      rw [oddsRange_succ, ite_eq_right (by omega)]
    have ho_new_eq : oddsRange (tail.length + (v + 1)) (2 * b + 1) =
        oddsRange (tail.length + v) (2 * b) ++ [tail.length + v + 2 * b + 1] := by
      rw [show tail.length + (v + 1) = tail.length + v + 1 by omega, oddsRange_succ,
        ite_eq_left (by omega), oddsRange_succ_even_of_even hk_even]
      congr 2; omega
    have he_old_eq : evensRange (tail.length + v) (2 * b + 1) =
        evensRange (tail.length + v) (2 * b) ++ [tail.length + v + 2 * b] := by
      rw [evensRange_succ, ite_eq_left (by omega)]
    have he_new_eq : evensRange (tail.length + (v + 1)) (2 * b + 1) =
        (evensRange (tail.length + v) (2 * b)).map (· + 2) := by
      rw [show tail.length + (v + 1) = tail.length + v + 1 by omega, evensRange_succ,
        ite_eq_right (by omega), evensRange_succ_even_of_even hk_even]
    ext1
    · conv_lhs =>
        rw [rawSymbol_top, rawAlpha_def, ho_new, ho_new_eq, ← List.append_assoc,
          ← ho_old_eq, ← ho_eq, mapIdx_append_singleton, ← rawAlpha_def, ← rawSymbol_top]
      congr 2
      have hlen_o : (rawOdds xs).length = (rawOdds tail).length + b := by
        rw [ho_eq, ho_old_eq, List.length_append, oddsRange_even_len]
      have ho_pos : 0 < (rawOdds xs).length := by
        have hl : (rawOdds xs).length = (rawSymbol xs).top.length := by simp
        omega
      have h_last_val : (rawOdds xs)[(rawOdds xs).length - 1] =
          tail.length + v + 2 * b - 1 := by
        rcases b with _ | b
        · have ho_tail : rawOdds tail = rawOdds tail' ++ [tail'.length + v] := by
            rw [htail_head, rawOdds_def, shiftedSeq_cons, List.reverse_cons, List.filter_append,
              ← rawOdds_def]
            have hmod1 : (v + tail'.length) % 2 = 1 := by
              rw [htail_head, List.length_cons] at hk_even; omega
            simp [hmod1, Nat.add_comm]
          have ho0 : oddsRange (tail.length + v) 0 = [] := rfl
          have hxs_o : rawOdds xs = rawOdds tail' ++ [tail'.length + v] := by
            simpa [ho_eq, ho_old_eq, ho0] using ho_tail
          simp_rw [hxs_o]
          rw [List.getElem_append_right (by simp)]
          have hsub : (rawOdds tail' ++ [tail'.length + v]).length - 1 -
              (rawOdds tail').length = 0 := by simp
          simp only [hsub, List.getElem_singleton]
          rw [htail_head, List.length_cons]
          omega
        · have hob := oddsRange_even_len (tail.length + v) (b + 1)
          have hge := oddsRange_eq_getElem (k := tail.length + v) (n := 2 * (b + 1)) (j := b)
            (by rw [hob]; omega)
          have hlen_eq : (rawOdds tail ++ oddsRange (tail.length + v) (2 * (b + 1))).length =
              (rawOdds tail).length + (b + 1) := by rw [List.length_append, hob]
          simp only [ho_eq, ho_old_eq]
          rw [List.getElem_append_right (by rw [hlen_eq]; omega)]
          have hsub : (rawOdds tail ++ oddsRange (tail.length + v) (2 * (b + 1))).length - 1 -
              (rawOdds tail).length = b := by rw [hlen_eq]; omega
          simp only [hsub, hge, ite_eq_right hk_ne_odd]
          omega
      have hdiv := le_div_two_of_rawOdds hsort (i := (rawOdds xs).length - 1) (by omega)
      simp only [rawSymbol_top, rawAlpha_def, List.length_mapIdx, List.getElem_mapIdx]
      rw [h_last_val] at hdiv ⊢
      omega
    · have hxs_bot : (rawSymbol xs).bot.dropLast =
          ((rawEvens tail ++ evensRange (tail.length + v) (2 * b)).mapIdx
            (fun i x ↦ x / 2 - i)) := by
        rw [rawSymbol_bot, rawBeta_def, he_eq, he_old_eq, ← List.append_assoc,
          mapIdx_append_singleton, List.dropLast_concat]
      rw [rawSymbol_bot, rawBeta_def, he_new, he_new_eq, hxs_bot]
      have hguard : ∀ i, (rawEvens tail).length ≤ i →
          ∀ hi2 : i < (rawEvens tail).length + (evensRange (tail.length + v) (2 * b)).length,
            i ≤ ((rawEvens tail ++ evensRange (tail.length + v) (2 * b))[i]'(by
              rw [List.length_append]; exact hi2)) / 2 := by
        intro i _ hi2
        have hi' : i < (rawEvens xs).length := by
          rw [he_eq, he_old_eq, List.length_append, List.length_append, List.length_singleton]
          omega
        have hle := le_div_two_of_rawEvens hsort hi'
        simp only [he_eq, he_old_eq, ← List.append_assoc,
          List.getElem_append_left (by rw [List.length_append]; exact hi2)] at hle
        exact hle
      rw [rawBeta_append_map_add_two hguard, evensRange_even_len]
  · have hk_odd : (tail.length + v) % 2 = 1 := by rw [hlen] at hp; omega
    have hk_ne_even : (tail.length + v) % 2 ≠ 0 := by omega
    have ho_old_eq : oddsRange (tail.length + v) (2 * b + 1) =
        oddsRange (tail.length + v) (2 * b) ++ [tail.length + v + 2 * b] := by
      rw [oddsRange_succ, ite_eq_left (by omega)]
    have ho_new_eq : oddsRange (tail.length + (v + 1)) (2 * b + 1) =
        (oddsRange (tail.length + v) (2 * b)).map (· + 2) := by
      rw [show tail.length + (v + 1) = tail.length + v + 1 by omega, oddsRange_succ,
        ite_eq_right (by omega), oddsRange_succ_even_of_odd hk_odd]
    have he_old_eq : evensRange (tail.length + v) (2 * b + 1) =
        evensRange (tail.length + v) (2 * b) := by
      rw [evensRange_succ, ite_eq_right (by omega)]
    have he_new_eq : evensRange (tail.length + (v + 1)) (2 * b + 1) =
        evensRange (tail.length + v) (2 * b) ++ [tail.length + v + 2 * b + 1] := by
      rw [show tail.length + (v + 1) = tail.length + v + 1 by omega, evensRange_succ,
        ite_eq_left (by omega), evensRange_succ_even_of_odd hk_odd]
      congr 2; omega
    ext1
    · have hxs_top : (rawSymbol xs).top.dropLast =
          ((rawOdds tail ++ oddsRange (tail.length + v) (2 * b)).mapIdx
            (fun i x ↦ (x - 1) / 2 - i)) := by
        rw [rawSymbol_top, rawAlpha_def, ho_eq, ho_old_eq, ← List.append_assoc,
          mapIdx_append_singleton, List.dropLast_concat]
      rw [rawSymbol_top, rawAlpha_def, ho_new, ho_new_eq, hxs_top]
      have hguard : ∀ i, (rawOdds tail).length ≤ i →
          ∀ hi2 : i < (rawOdds tail).length + (oddsRange (tail.length + v) (2 * b)).length,
            i ≤ (((rawOdds tail ++ oddsRange (tail.length + v) (2 * b))[i]'(by
              rw [List.length_append]; exact hi2)) - 1) / 2 := by
        intro i _ hi2
        have hi' : i < (rawOdds xs).length := by
          rw [ho_eq, ho_old_eq, List.length_append, List.length_append, List.length_singleton]
          omega
        have hle := le_div_two_of_rawOdds hsort hi'
        simp only [ho_eq, ho_old_eq, ← List.append_assoc,
          List.getElem_append_left (by rw [List.length_append]; exact hi2)] at hle
        exact hle
      have hq1 : ∀ x ∈ oddsRange (tail.length + v) (2 * b), 1 ≤ x := by
        intro x hx
        rw [oddsRange, List.mem_filter] at hx
        have := beq_iff_eq.mp hx.2
        omega
      rw [rawAlpha_append_map_add_two hq1 hguard, oddsRange_even_len]
    · conv_lhs =>
        rw [rawSymbol_bot, rawBeta_def, he_new, he_new_eq, ← List.append_assoc,
          ← he_old_eq, ← he_eq, mapIdx_append_singleton, ← rawBeta_def, ← rawSymbol_bot]
      congr 2
      have hlen_e : (rawEvens xs).length = (rawEvens tail).length + b := by
        rw [he_eq, he_old_eq, List.length_append, evensRange_even_len]
      have he_pos : 0 < (rawEvens xs).length := by
        have hl : (rawEvens xs).length = (rawSymbol xs).bot.length := by simp
        omega
      have h_last_val : (rawEvens xs)[(rawEvens xs).length - 1] =
          tail.length + v + 2 * b - 1 := by
        rcases b with _ | b
        · have he_tail : rawEvens tail = rawEvens tail' ++ [tail'.length + v] := by
            rw [htail_head, rawEvens_def, shiftedSeq_cons, List.reverse_cons, List.filter_append,
              ← rawEvens_def]
            have hmod0 : (v + tail'.length) % 2 = 0 := by
              rw [htail_head, List.length_cons] at hk_odd; omega
            simp [hmod0, Nat.add_comm]
          have he0 : evensRange (tail.length + v) 0 = [] := rfl
          have hxs_e : rawEvens xs = rawEvens tail' ++ [tail'.length + v] := by
            simpa [he_eq, he_old_eq, he0] using he_tail
          simp_rw [hxs_e]
          rw [List.getElem_append_right (by simp)]
          have hsub : (rawEvens tail' ++ [tail'.length + v]).length - 1 -
              (rawEvens tail').length = 0 := by simp
          simp only [hsub, List.getElem_singleton]
          rw [htail_head, List.length_cons]
          omega
        · have heb := evensRange_even_len (tail.length + v) (b + 1)
          have hge := evensRange_eq_getElem (k := tail.length + v) (n := 2 * (b + 1)) (j := b)
            (by rw [heb]; omega)
          have hlen_eq : (rawEvens tail ++ evensRange (tail.length + v) (2 * (b + 1))).length =
              (rawEvens tail).length + (b + 1) := by rw [List.length_append, heb]
          simp only [he_eq, he_old_eq]
          rw [List.getElem_append_right (by rw [hlen_eq]; omega)]
          have hsub : (rawEvens tail ++ evensRange (tail.length + v) (2 * (b + 1))).length - 1 -
              (rawEvens tail).length = b := by rw [hlen_eq]; omega
          simp only [hsub, hge, ite_eq_right hk_ne_even]
          omega
      have hdiv := le_div_two_of_rawEvens hsort (i := (rawEvens xs).length - 1) (by omega)
      simp only [rawSymbol_bot, rawBeta_def, List.length_mapIdx, List.getElem_mapIdx]
      rw [h_last_val] at hdiv ⊢
      omega

/-- **Two-step odd-column pair rule**: when `(xs.length + xs.headD 0) % 2 = 0`, adding a pair of
odd columns `1^{2b+1} + 1^{2c+1}` (`c ≤ b` and `2b + 1 ≤ a`) increments the last `b + 1` entries
of the top row and the last `c` entries of the bottom row. -/
theorem rawSymbol_addOnes_oddPair {xs : List ℕ} (hsort : xs.SortedGE)
    (heven : (xs.length + xs.headD 0) % 2 = 0) {b c : ℕ} (hcb : c ≤ b)
    (hpref : ∀ i < 2 * b + 1, i < xs.length ∧ xs.getD i 0 = xs.headD 0) :
    (b + 1 ≤ (rawSymbol xs).top.length ∧ c ≤ (rawSymbol xs).bot.length) ∧
      rawSymbol (addOnesColList (2 * c + 1) (addOnesColList (2 * b + 1) xs)) =
        rawSymbol xs +
          unitTopBlock (rawSymbol xs).top.length (rawSymbol xs).bot.length (b + 1) +
          unitBotBlock (rawSymbol xs).top.length (rawSymbol xs).bot.length c := by
  have hxs := eq_replicate_append_drop_of_const_prefix hpref le_rfl
  set v := xs.headD 0
  set tail := xs.drop (2 * b + 1)
  have hlen : xs.length = 2 * b + 1 + tail.length := by
    conv_lhs => rw [hxs]
    simp [tail]
  have hk_odd : (tail.length + v) % 2 = 1 := by rw [hlen] at heven; omega
  set d := b - c
  have hbc : 2 * b + 1 = (2 * c + 1) + 2 * d := by omega
  have hadd1 : addOnesColList (2 * b + 1) xs = List.replicate (2 * b + 1) (v + 1) ++ tail := by
    conv_lhs => rw [hxs]; exact addOnesColList_replicate_append (2 * b + 1) v tail
  have hadd2 : addOnesColList (2 * c + 1) (addOnesColList (2 * b + 1) xs) =
      List.replicate (2 * c + 1) (v + 2) ++ List.replicate (2 * d) (v + 1) ++ tail := by
    rw [hadd1, hbc, List.replicate_add, List.append_assoc, addOnesColList_replicate_append,
      List.append_assoc]
  have ho_eq : rawOdds xs = rawOdds tail ++ oddsRange (tail.length + v) (2 * b + 1) := by
    conv_lhs => rw [hxs]; exact rawOdds_replicate_append (2 * b + 1) v tail
  have he_eq : rawEvens xs = rawEvens tail ++ evensRange (tail.length + v) (2 * b + 1) := by
    conv_lhs => rw [hxs]; exact rawEvens_replicate_append (2 * b + 1) v tail
  have hodd_block : (oddsRange (tail.length + v) (2 * b + 1)).length = b + 1 := by
    rw [oddsRange_succ, ite_eq_left (by omega), List.length_append, List.length_singleton,
      oddsRange_even_len]
  have heven_block : (evensRange (tail.length + v) (2 * b + 1)).length = b := by
    rw [evensRange_succ, ite_eq_right (by omega), evensRange_even_len]
  have hlen_top : b + 1 ≤ (rawSymbol xs).top.length := by
    rw [rawSymbol_top, rawAlpha_length, ho_eq, List.length_append, hodd_block]; omega
  have hlen_bot : c ≤ (rawSymbol xs).bot.length := by
    rw [rawSymbol_bot, rawBeta_length, he_eq, List.length_append, heven_block]; omega
  refine ⟨⟨hlen_top, hlen_bot⟩, ?_⟩
  have hsh_new :
      shiftedSeq (addOnesColList (2 * c + 1) (addOnesColList (2 * b + 1) xs)) =
        (rangeFrom (tail.length + 2 * d + (v + 2)) (2 * c + 1)).reverse ++
          ((rangeFrom (tail.length + (v + 1)) (2 * d)).reverse ++ shiftedSeq tail) := by
    rw [hadd2, List.append_assoc, shiftedSeq_replicate_append, List.length_append,
      List.length_replicate, shiftedSeq_replicate_append]
    simp only [Nat.add_comm (2 * d) tail.length]
  have ho_new :
      rawOdds (addOnesColList (2 * c + 1) (addOnesColList (2 * b + 1) xs)) =
        rawOdds tail ++ (oddsRange (tail.length + v) (2 * b + 1)).map (· + 2) := by
    rw [rawOdds_def, hsh_new, List.reverse_append, List.reverse_append, List.reverse_reverse,
      List.reverse_reverse, List.filter_append, List.filter_append, ← rawOdds_def,
      ← oddsRange, ← oddsRange, List.append_assoc]
    congr 1
    rw [show tail.length + (v + 1) = tail.length + v + 1 by omega,
      oddsRange_succ_even_of_odd hk_odd,
      show tail.length + 2 * d + (v + 2) = (tail.length + v + 2 * d) + 2 by omega,
      oddsRange_add_two, ← List.map_append, ← oddsRange_add, show 2 * d + (2 * c + 1) =
        2 * b + 1 by omega]
  have he_new :
      rawEvens (addOnesColList (2 * c + 1) (addOnesColList (2 * b + 1) xs)) =
        (rawEvens tail ++ evensRange (tail.length + v) (2 * d)) ++
          (evensRange (tail.length + v + 2 * d) (2 * c + 1)).map (· + 2) := by
    rw [rawEvens_def, hsh_new, List.reverse_append, List.reverse_append, List.reverse_reverse,
      List.reverse_reverse, List.filter_append, List.filter_append, ← rawEvens_def,
      ← evensRange, ← evensRange]
    congr 1
    · congr 1
      rw [show tail.length + (v + 1) = tail.length + v + 1 by omega,
        evensRange_succ_even_of_odd hk_odd]
    · rw [show tail.length + 2 * d + (v + 2) = (tail.length + v + 2 * d) + 2 by omega,
        evensRange_add_two]
  have he_split : rawEvens xs =
      (rawEvens tail ++ evensRange (tail.length + v) (2 * d)) ++
        evensRange (tail.length + v + 2 * d) (2 * c + 1) := by
    rw [he_eq, show 2 * b + 1 = 2 * d + (2 * c + 1) by omega, evensRange_add, ← List.append_assoc]
  have hec_len : (evensRange (tail.length + v + 2 * d) (2 * c + 1)).length = c := by
    rw [evensRange_succ, ite_eq_right (by omega), evensRange_even_len]
  have htop_step := rightAdd_unitTopBlock_eq (s := rawSymbol xs) hlen_top
  have hbot_step := rightAdd_unitBotBlock_eq
    (s := ⟨incTailList (b + 1) (rawSymbol xs).top, (rawSymbol xs).bot⟩)
    (by simpa using hlen_bot)
  simp only [incTailList_length] at hbot_step
  rw [htop_step, hbot_step]
  rw [rawSymbol_def]
  ext1
  · rw [rawSymbol_top, rawAlpha_def, ho_new]
    have hguard : ∀ i, (rawOdds tail).length ≤ i →
        ∀ hi2 : i < (rawOdds tail).length + (oddsRange (tail.length + v) (2 * b + 1)).length,
          i ≤ (((rawOdds tail ++ oddsRange (tail.length + v) (2 * b + 1))[i]'(by
            rw [List.length_append]; exact hi2)) - 1) / 2 := by
      intro i _ hi2
      have hi' : i < (rawOdds xs).length := by rw [ho_eq, List.length_append]; exact hi2
      simpa [ho_eq] using le_div_two_of_rawOdds hsort hi'
    have hq1 : ∀ x ∈ oddsRange (tail.length + v) (2 * b + 1), 1 ≤ x := by
      intro x hx
      rw [oddsRange, List.mem_filter] at hx
      have := beq_iff_eq.mp hx.2
      omega
    rw [rawAlpha_append_map_add_two hq1 hguard, hodd_block, ← ho_eq, ← rawAlpha_def]
  · rw [rawSymbol_bot, rawBeta_def, he_new]
    have hguard : ∀ i, (rawEvens tail ++ evensRange (tail.length + v) (2 * d)).length ≤ i →
        ∀ hi2 : i < (rawEvens tail ++ evensRange (tail.length + v) (2 * d)).length +
          (evensRange (tail.length + v + 2 * d) (2 * c + 1)).length,
          i ≤ ((rawEvens tail ++ evensRange (tail.length + v) (2 * d) ++
            evensRange (tail.length + v + 2 * d) (2 * c + 1))[i]'(by
            rw [List.length_append]; exact hi2)) / 2 := by
      intro i _ hi2
      have hi' : i < (rawEvens xs).length := by rw [he_split, List.length_append]; exact hi2
      simpa [he_split] using le_div_two_of_rawEvens hsort hi'
    rw [rawBeta_append_map_add_two hguard, hec_len, ← he_split, ← rawBeta_def]

/-- **Base single-row formula**:
the raw symbol of `List.replicate (2 * b + 1) 1` (the first column `1^{2b+1}` in type $B_n$)
equals `unitBotBlock (b + 1) b b = ⟨List.replicate (b + 1) 0, List.replicate b 1⟩`. -/
theorem rawSymbol_replicate_one (b : ℕ) :
    rawSymbol (List.replicate (2 * b + 1) 1) = unitBotBlock (b + 1) b b := by
  have ho_eq : rawOdds (List.replicate (2 * b + 1) 1) = oddsRange 1 (2 * b + 1) := by
    simpa [rawOdds_def, shiftedSeq_nil] using rawOdds_replicate_append (2 * b + 1) 1 []
  have he_eq : rawEvens (List.replicate (2 * b + 1) 1) = evensRange 1 (2 * b + 1) := by
    simpa [rawEvens_def, shiftedSeq_nil] using rawEvens_replicate_append (2 * b + 1) 1 []
  have hod_len : (oddsRange 1 (2 * b + 1)).length = b + 1 := by
    rw [oddsRange_succ, ite_eq_left (by omega), List.length_append, List.length_singleton,
      oddsRange_even_len]
  have hev_len : (evensRange 1 (2 * b + 1)).length = b := by
    rw [evensRange_succ, ite_eq_right (by omega), evensRange_even_len]
  rw [unitBotBlock_def, padLeftList_of_le (by simp)]
  ext1
  · rw [rawSymbol_top, rawAlpha_def, ho_eq]
    refine List.ext_getElem (by simp [hod_len]) fun i hi1 hi2 ↦ ?_
    simp only [List.length_mapIdx, hod_len] at hi1
    rw [List.getElem_mapIdx, List.getElem_replicate,
      oddsRange_getElem_of_odd (k := 1) (by decide) (by rw [hod_len]; exact hi1)]
    omega
  · rw [rawSymbol_bot, rawBeta_def, he_eq]
    refine List.ext_getElem (by simp [hev_len]) fun i hi1 hi2 ↦ ?_
    simp only [List.length_mapIdx, hev_len] at hi1
    rw [List.getElem_mapIdx, List.getElem_replicate,
      evensRange_eq_getElem (k := 1) (n := 2 * b + 1) (by rw [hev_len]; exact hi1)]
    simp only [show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte]
    omega

end Papers.arxiv_1708_07084
