module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Shou, "Symbol Invariant of Partition
   and the Construction", arXiv:1708.07084, https://arxiv.org/abs/1708.07084. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   the package README.md.
-/

public import PaperLib.RepresentationTheory.NilpotentOrbit.DegreeSeesaw

/-!
# Partition Symbols, Right-Aligned Addition, and Type-$D$ Rigidity

This module develops the foundational partition and symbol infrastructure for the construction of
the Springer correspondence symbol invariant in classical Lie types $B_n$, $C_n$, and $D_n$.

## Main declarations

- **Classical series and type-$D$ rigidity**:
  `Papers.arxiv_1708_07084.ClassicalSeries`, `Papers.arxiv_1708_07084.seriesOffset`,
  `Papers.arxiv_1708_07084.IsRigidTypeD`,
  `Papers.arxiv_1708_07084.instDecidableIsRigidTypeD`,
  `Papers.arxiv_1708_07084.IsRigidSpecialTypeD`,
  `Papers.arxiv_1708_07084.instDecidableIsRigidSpecialTypeD`,
  `Papers.arxiv_1708_07084.odd_length_of_isEvenPartEvenMult`,
  `Papers.arxiv_1708_07084.even_length_of_isEvenPartEvenMult`,
  `Papers.arxiv_1708_07084.one_mem_parts_of_no_gaps`,
  `Papers.arxiv_1708_07084.getLast?_sort_eq_some_one_of_no_gaps`,
  `Papers.arxiv_1708_07084.one_mem_parts_of_isRigidTypeD`,
  `Papers.arxiv_1708_07084.conjugate_sort_getD_eq_card_filter_lt`,
  `Papers.arxiv_1708_07084.card_filter_lt_eq_sum_count`.
- **Partition symbols, equivalence, addition, and unit blocks**:
  `Papers.arxiv_1708_07084.PartitionSymbol`, `Papers.arxiv_1708_07084.trimZerosList`,
  `Papers.arxiv_1708_07084.trimZeros`, `Papers.arxiv_1708_07084.SymbolEquiv`,
  `Papers.arxiv_1708_07084.symbolEquiv_equivalence`, `Papers.arxiv_1708_07084.padLeftList`,
  `Papers.arxiv_1708_07084.rightAddList`, `Papers.arxiv_1708_07084.rightAdd`,
  `Papers.arxiv_1708_07084.instAddPartitionSymbol`,
  `Papers.arxiv_1708_07084.trimZeros_rightAdd`,
  `Papers.arxiv_1708_07084.unitTopBlock`, `Papers.arxiv_1708_07084.unitBotBlock`.
- **Shifted sequences and raw symbols**:
  `Papers.arxiv_1708_07084.shiftedSeq`, `Papers.arxiv_1708_07084.rawOdds`,
  `Papers.arxiv_1708_07084.rawEvens`, `Papers.arxiv_1708_07084.rawAlpha`,
  `Papers.arxiv_1708_07084.rawBeta`, `Papers.arxiv_1708_07084.rawSymbol`,
  `Papers.arxiv_1708_07084.rawAlpha_sortedLE`, `Papers.arxiv_1708_07084.rawBeta_sortedLE`,
  `Papers.arxiv_1708_07084.rawSymbol_snoc_zero`,
  `Papers.arxiv_1708_07084.rawSymbol_replicate_zero`.

## Source correspondence

- `main.tex` (Bao Shou, *Symbol Invariant of Partition and the
  Construction*, `arXiv:1708.07084v2`, CC0 1.0):
  - Section 2.1 (lines 362–370): classical types, rigidity in type $D_n$, parity of partition
    length, and part `1` in rigid partitions.
  - Section 2.1–2.2 (lines 374–449, 557–602, Eqs. (2.2), (2.8)–(2.17)): shifted sequence
    `shiftedSeq`, raw symbol `rawSymbol`, equivalence up to leading zeros `SymbolEquiv`, and
    behavior under appending a trailing zero (`rawSymbol_snoc_zero`).
  - Section 1 and Section 3 (lines 306–340, 808, 1394–1437, Propositions 1 and 8, Eqs. (1.1),
    (3.60)): right-aligned addition on symbols, unit row-contribution blocks, series offset
    $t \in \{-1, 0, 1\}$, and partial sums of part multiplicities.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1708_07084

open Nat.Partition

/-! ### 1. Classical series, type-$D$ rigidity, and column-length bridges -/

/-- The three non-$A$ classical Lie algebra series $B_n$, $C_n$, and $D_n$ carrying partition
symbols. -/
inductive ClassicalSeries
  /-- Type $B_n$ ($\mathfrak{so}_{2n+1}$). -/
  | B
  /-- Type $C_n$ ($\mathfrak{sp}_{2n}$). -/
  | C
  /-- Type $D_n$ ($\mathfrak{so}_{2n}$). -/
  | D
  deriving DecidableEq, Repr

/-- The series offset $t \in \{-1, 0, 1\}$ distinguishing types $B_n$, $C_n$, and $D_n$ in the
unified symbol formulas (`t = -1` for $B_n$, `t = 0` for $C_n$, `t = 1` for $D_n$). -/
def seriesOffset : ClassicalSeries → ℤ
  | .B => -1
  | .C => 0
  | .D => 1

theorem seriesOffset_def (g : ClassicalSeries) :
    seriesOffset g = match g with | .B => -1 | .C => 0 | .D => 1 := by
  cases g <;> rfl

@[simp]
theorem seriesOffset_B : seriesOffset .B = -1 := rfl

@[simp]
theorem seriesOffset_C : seriesOffset .C = 0 := rfl

@[simp]
theorem seriesOffset_D : seriesOffset .D = 1 := rfl

/-- A partition `μ` of `2 * n` is **rigid of type $D_n$** if every even part occurs with even
multiplicity, adjacent sorted parts differ by at most `1` (no gaps), and no odd part has
multiplicity `2`. -/
def IsRigidTypeD {n : ℕ} (μ : (2 * n).Partition) : Prop :=
  μ.IsEvenPartEvenMult ∧
    (∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ∧
    (∀ a : ℕ, Odd a → μ.parts.count a ≠ 2)

/-- Unfolding lemma for `IsRigidTypeD`. -/
theorem isRigidTypeD_def {n : ℕ} (μ : (2 * n).Partition) :
    IsRigidTypeD μ ↔
      μ.IsEvenPartEvenMult ∧
        (∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ∧
        (∀ a : ℕ, Odd a → μ.parts.count a ≠ 2) :=
  Iff.rfl

/-- Bounded characterization of `IsRigidTypeD` over `Fin (2 * n + 1)`. -/
theorem isRigidTypeD_iff_forall_fin {n : ℕ} (μ : (2 * n).Partition) :
    IsRigidTypeD μ ↔
      μ.IsEvenPartEvenMult ∧
        (∀ i : Fin (2 * n + 1),
          (μ.parts.sort (· ≥ ·)).getD i 0 ≤
            (μ.parts.sort (· ≥ ·)).getD ((i : ℕ) + 1) 0 + 1) ∧
        (∀ a : Fin (2 * n + 1), Odd (a : ℕ) → μ.parts.count (a : ℕ) ≠ 2) := by
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun i ↦ h2 i, fun a ha ↦ h3 a ha⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  refine ⟨h1, fun i ↦ ?_, fun a ha ↦ ?_⟩
  · rcases lt_or_ge i (2 * n + 1) with hi | hi
    · exact h2 ⟨i, hi⟩
    · have hlen : (μ.parts.sort (· ≥ ·)).length ≤ i := by
        rw [Multiset.length_sort]
        exact μ.card_parts_le.trans (by omega)
      rw [List.getD_eq_default _ _ hlen]
      exact Nat.zero_le _
  · rcases lt_or_ge a (2 * n + 1) with ha_lt | ha_ge
    · exact h3 ⟨a, ha_lt⟩ ha
    · have hnot : a ∉ μ.parts := fun hm ↦ by
        have hle := Nat.Partition.le_of_mem_parts hm
        omega
      rw [Multiset.count_eq_zero.mpr hnot]
      omega

/-- Decidable instance for `IsRigidTypeD`. -/
instance instDecidableIsRigidTypeD {n : ℕ} (μ : (2 * n).Partition) :
    Decidable (IsRigidTypeD μ) :=
  decidable_of_iff _ (isRigidTypeD_iff_forall_fin μ).symm

/-- A partition `μ` of `2 * n` is **rigid special of type $D_n$** if it is both rigid of type
$D_n$ and special of type $D_n$. -/
def IsRigidSpecialTypeD {n : ℕ} (μ : (2 * n).Partition) : Prop :=
  IsRigidTypeD μ ∧ μ.IsSpecialTypeD

/-- Unfolding lemma for `IsRigidSpecialTypeD`. -/
theorem isRigidSpecialTypeD_def {n : ℕ} (μ : (2 * n).Partition) :
    IsRigidSpecialTypeD μ ↔ IsRigidTypeD μ ∧ μ.IsSpecialTypeD :=
  Iff.rfl

/-- Decidable instance for `IsRigidSpecialTypeD`. -/
instance instDecidableIsRigidSpecialTypeD {n : ℕ} (μ : (2 * n).Partition) :
    Decidable (IsRigidSpecialTypeD μ) :=
  decidable_of_iff
    (IsRigidTypeD μ ∧ μ.IsEvenPartEvenMult ∧ μ.conjugate.IsOddPartEvenMult)
    (by rw [isRigidSpecialTypeD_def, isSpecialTypeD_def])

/-- Every orthogonal partition `ν` of `2 * n + 1` has an odd number of parts. -/
theorem odd_length_of_isEvenPartEvenMult {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsEvenPartEvenMult) : Odd (ν.parts.sort (· ≥ ·)).length :=
  Nat.odd_iff.mpr (length_sort_parts_odd_of_isEvenPartEvenMult ν hν)

/-- Every orthogonal partition `μ` of `2 * n` has an even number of parts. -/
theorem even_length_of_isEvenPartEvenMult {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsEvenPartEvenMult) : Even (μ.parts.sort (· ≥ ·)).length :=
  Nat.even_iff.mpr (length_sort_parts_even_of_isEvenPartEvenMult μ hμ)

/-- For `1 ≤ n`, a partition of `n` with no gaps has last sorted part `1`. -/
theorem getLast?_sort_eq_some_one_of_no_gaps {n : ℕ} (hn : 1 ≤ n) {μ : n.Partition}
    (hgap : ∀ i : ℕ,
      (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) :
    (μ.parts.sort (· ≥ ·)).getLast? = some 1 := by
  set l := μ.parts.sort (· ≥ ·)
  have hne : l ≠ [] := by
    intro hnil
    have hsum : l.sum = n := μ.sum_sort_parts
    rw [hnil, List.sum_nil] at hsum
    omega
  have hlen : 0 < l.length := List.length_pos_iff.mpr hne
  have hstep := hgap (l.length - 1)
  have hsub : l.length - 1 + 1 = l.length := Nat.sub_add_cancel hlen
  rw [hsub, List.getD_eq_default l 0 le_rfl, zero_add,
    List.getD_eq_getElem l 0 (Nat.sub_lt hlen Nat.one_pos)] at hstep
  have hpos : 0 < l[l.length - 1] :=
    μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _))
  have hone : l[l.length - 1] = 1 := by omega
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem, hone]

/-- For `1 ≤ n`, any partition of `n` with no gaps contains `1` as a part. -/
theorem one_mem_parts_of_no_gaps {n : ℕ} (hn : 1 ≤ n) {μ : n.Partition}
    (hgap : ∀ i : ℕ,
      (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) :
    1 ∈ μ.parts := by
  have hlast := getLast?_sort_eq_some_one_of_no_gaps hn hgap
  exact (Multiset.mem_sort (· ≥ ·)).mp (List.mem_of_getLast? hlast)

/-- For `1 ≤ n`, every rigid type-$D_n$ partition contains `1` as a part. -/
theorem one_mem_parts_of_isRigidTypeD {n : ℕ} (hn : 1 ≤ n) {μ : (2 * n).Partition}
    (hμ : IsRigidTypeD μ) : 1 ∈ μ.parts :=
  one_mem_parts_of_no_gaps (by omega) hμ.2.1

/-- The `i`-th sorted part of the conjugate partition `μ.conjugate` (padded by `0`) equals the
number of parts of `μ` strictly greater than `i`. -/
theorem conjugate_sort_getD_eq_card_filter_lt {n : ℕ} (μ : n.Partition) (i : ℕ) :
    (μ.conjugate.parts.sort (· ≥ ·)).getD i 0 = (μ.parts.filter (i < ·)).card := by
  rw [← YoungDiagram.rowLen_ofPartition, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofPartition]

/-- The number of parts of `μ` strictly greater than `i` equals the sum of part multiplicities
over `k ∈ [i + 1, μ₁]`. -/
theorem card_filter_lt_eq_sum_count {n : ℕ} (μ : n.Partition) (i : ℕ) :
    (μ.parts.filter (i < ·)).card =
      ∑ k ∈ Finset.Icc (i + 1) ((μ.parts.sort (· ≥ ·)).getD 0 0), μ.parts.count k := by
  set s := μ.parts.filter (i < ·)
  set m := (μ.parts.sort (· ≥ ·)).getD 0 0
  have hsub : s.toFinset ⊆ Finset.Icc (i + 1) m := by
    intro k hk
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at hk
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hk.1)
    have hsort : (μ.parts.sort (· ≥ ·)).SortedGE :=
      (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
    have hj0 : (μ.parts.sort (· ≥ ·))[j] ≤ m := by
      have h0 : 0 < (μ.parts.sort (· ≥ ·)).length := Nat.zero_lt_of_lt hj
      rw [show m = (μ.parts.sort (· ≥ ·))[0] from List.getD_eq_getElem _ 0 h0]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hsort.pairwise) 0 j h0 hj hjpos
    exact Finset.mem_Icc.mpr ⟨hk.2, hj0⟩
  rw [← Multiset.toFinset_sum_count_eq s]
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (Finset.sum_subset hsub fun k hk hkn ↦ ?_)
  · rw [Multiset.mem_toFinset, Multiset.mem_filter] at hk
    rw [Multiset.count_filter, ite_eq_left hk.2]
  · rw [Multiset.mem_toFinset, Multiset.mem_filter] at hkn
    have hik : i < k := (Finset.mem_Icc.mp hk).1
    exact Multiset.count_eq_zero.mpr fun hm ↦ hkn ⟨hm, hik⟩

/-! ### 2. `PartitionSymbol`, `SymbolEquiv`, right-aligned addition, and unit blocks -/

/-- A two-row symbol `⟨top, bot⟩` attached to a partition in classical Lie theory, with entries
ordered from left to right. -/
@[ext]
structure PartitionSymbol where
  /-- Top row of the symbol. -/
  top : List ℕ
  /-- Bottom row of the symbol. -/
  bot : List ℕ
  deriving DecidableEq, Repr

/-- Strip leading zeros from a list of natural numbers. -/
def trimZerosList (xs : List ℕ) : List ℕ :=
  xs.dropWhile (· == 0)

theorem trimZerosList_def (xs : List ℕ) : trimZerosList xs = xs.dropWhile (· == 0) :=
  rfl

@[simp]
theorem trimZerosList_nil : trimZerosList [] = [] := rfl

@[simp]
theorem trimZerosList_cons_zero (xs : List ℕ) : trimZerosList (0 :: xs) = trimZerosList xs := by
  simp [trimZerosList]

@[simp]
theorem trimZerosList_cons_ne_zero {x : ℕ} (hx : x ≠ 0) (xs : List ℕ) :
    trimZerosList (x :: xs) = x :: xs := by
  simp [trimZerosList, List.dropWhile_cons_of_neg, hx]

@[simp]
theorem trimZerosList_replicate_zero_append (k : ℕ) (xs : List ℕ) :
    trimZerosList (List.replicate k 0 ++ xs) = trimZerosList xs := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, trimZerosList_cons_zero, ih]

@[simp]
theorem trimZerosList_replicate_zero (k : ℕ) :
    trimZerosList (List.replicate k 0) = [] := by
  simpa using trimZerosList_replicate_zero_append k []

private lemma trimZerosList_eq_nil_or_cons (xs : List ℕ) :
    trimZerosList xs = [] ∨ ∃ a t, a ≠ 0 ∧ trimZerosList xs = a :: t := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx
      simpa [trimZerosList_cons_zero] using ih
    · exact Or.inr ⟨x, xs, hx, trimZerosList_cons_ne_zero hx xs⟩

private lemma exists_replicate_zero_append_trimZerosList (xs : List ℕ) :
    ∃ k : ℕ, xs = List.replicate k 0 ++ trimZerosList xs := by
  induction xs with
  | nil => exact ⟨0, rfl⟩
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [List.replicate_succ, List.cons_append, trimZerosList_cons_zero, ← hk]
    · exact ⟨0, by simp [hx]⟩

@[simp]
theorem trimZerosList_trimZerosList (xs : List ℕ) :
    trimZerosList (trimZerosList xs) = trimZerosList xs := by
  rcases trimZerosList_eq_nil_or_cons xs with h | ⟨a, t, ha, h⟩
  · simp [h]
  · rw [h, trimZerosList_cons_ne_zero ha]

/-- Strip leading zeros from both rows of a `PartitionSymbol`. -/
def trimZeros (s : PartitionSymbol) : PartitionSymbol :=
  ⟨trimZerosList s.top, trimZerosList s.bot⟩

theorem trimZeros_def (s : PartitionSymbol) :
    trimZeros s = ⟨trimZerosList s.top, trimZerosList s.bot⟩ :=
  rfl

@[simp]
theorem trimZeros_top (s : PartitionSymbol) : (trimZeros s).top = trimZerosList s.top := rfl

@[simp]
theorem trimZeros_bot (s : PartitionSymbol) : (trimZeros s).bot = trimZerosList s.bot := rfl

@[simp]
theorem trimZeros_trimZeros (s : PartitionSymbol) :
    trimZeros (trimZeros s) = trimZeros s := by
  ext <;> simp

/-- Two symbols are equivalent if they agree after stripping leading zeros from each row. -/
def SymbolEquiv (s₁ s₂ : PartitionSymbol) : Prop :=
  trimZeros s₁ = trimZeros s₂

theorem symbolEquiv_def (s₁ s₂ : PartitionSymbol) :
    SymbolEquiv s₁ s₂ ↔ trimZeros s₁ = trimZeros s₂ :=
  Iff.rfl

/-- Row-wise characterization of `SymbolEquiv`. -/
theorem symbolEquiv_iff (s₁ s₂ : PartitionSymbol) :
    SymbolEquiv s₁ s₂ ↔
      trimZerosList s₁.top = trimZerosList s₂.top ∧
        trimZerosList s₁.bot = trimZerosList s₂.bot := by
  rw [symbolEquiv_def, PartitionSymbol.ext_iff, trimZeros_top, trimZeros_bot,
    trimZeros_top, trimZeros_bot]

@[refl]
theorem symbolEquiv_refl (s : PartitionSymbol) : SymbolEquiv s s := rfl

@[symm]
theorem symbolEquiv_symm {s₁ s₂ : PartitionSymbol} (h : SymbolEquiv s₁ s₂) :
    SymbolEquiv s₂ s₁ :=
  h.symm

@[trans]
theorem symbolEquiv_trans {s₁ s₂ s₃ : PartitionSymbol}
    (h₁₂ : SymbolEquiv s₁ s₂) (h₂₃ : SymbolEquiv s₂ s₃) : SymbolEquiv s₁ s₃ :=
  h₁₂.trans h₂₃

/-- `SymbolEquiv` is an equivalence relation on `PartitionSymbol`. -/
theorem symbolEquiv_equivalence : Equivalence SymbolEquiv :=
  ⟨symbolEquiv_refl, @symbolEquiv_symm, @symbolEquiv_trans⟩

/-- Prepending `0` to the top row preserves `SymbolEquiv`. -/
theorem symbolEquiv_cons_zero_top (s : PartitionSymbol) :
    SymbolEquiv ⟨0 :: s.top, s.bot⟩ s := by
  simp [symbolEquiv_iff]

/-- Prepending `0` to the bottom row preserves `SymbolEquiv`. -/
theorem symbolEquiv_cons_zero_bot (s : PartitionSymbol) :
    SymbolEquiv ⟨s.top, 0 :: s.bot⟩ s := by
  simp [symbolEquiv_iff]

/-- Left-pad a list with zeros on the left to reach at least length `k`. -/
def padLeftList (k : ℕ) (xs : List ℕ) : List ℕ :=
  List.replicate (k - xs.length) 0 ++ xs

theorem padLeftList_def (k : ℕ) (xs : List ℕ) :
    padLeftList k xs = List.replicate (k - xs.length) 0 ++ xs :=
  rfl

@[simp]
theorem padLeftList_length (k : ℕ) (xs : List ℕ) :
    (padLeftList k xs).length = max k xs.length := by
  simp [padLeftList]
  omega

/-- Left-padding to a length `k ≤ xs.length` leaves `xs` unchanged. -/
theorem padLeftList_of_le {k : ℕ} {xs : List ℕ} (hk : k ≤ xs.length) :
    padLeftList k xs = xs := by
  simp [padLeftList, Nat.sub_eq_zero_of_le hk]

@[simp]
theorem padLeftList_zero (xs : List ℕ) : padLeftList 0 xs = xs :=
  padLeftList_of_le (Nat.zero_le _)

@[simp]
theorem trimZerosList_padLeftList (k : ℕ) (xs : List ℕ) :
    trimZerosList (padLeftList k xs) = trimZerosList xs := by
  rw [padLeftList_def, trimZerosList_replicate_zero_append]

/-- Left-padding both rows of a symbol preserves `SymbolEquiv`. -/
theorem symbolEquiv_padLeft (s : PartitionSymbol) (k₁ k₂ : ℕ) :
    SymbolEquiv ⟨padLeftList k₁ s.top, padLeftList k₂ s.bot⟩ s := by
  simp [symbolEquiv_iff]

/-- Add two lists entrywise after right-aligning them by left-padding with zeros. -/
def rightAddList (xs ys : List ℕ) : List ℕ :=
  List.zipWith (· + ·)
    (padLeftList (max xs.length ys.length) xs)
    (padLeftList (max xs.length ys.length) ys)

theorem rightAddList_def (xs ys : List ℕ) :
    rightAddList xs ys =
      List.zipWith (· + ·)
        (padLeftList (max xs.length ys.length) xs)
        (padLeftList (max xs.length ys.length) ys) :=
  rfl

@[simp]
theorem rightAddList_length (xs ys : List ℕ) :
    (rightAddList xs ys).length = max xs.length ys.length := by
  rw [rightAddList_def, List.length_zipWith, padLeftList_length, padLeftList_length]
  omega

private lemma padLeftList_reverse (k : ℕ) (xs : List ℕ) :
    (padLeftList k xs).reverse = xs.reverse ++ List.replicate (k - xs.length) 0 := by
  rw [padLeftList_def, List.reverse_append, List.reverse_replicate]

private lemma padLeftList_reverse_getD {k : ℕ} {xs : List ℕ} (hk : xs.length ≤ k) (r : ℕ) :
    (padLeftList k xs).reverse.getD r 0 = xs.reverse.getD r 0 := by
  rw [padLeftList_reverse]
  rcases lt_or_ge r xs.length with hr | hr
  · rw [List.getD_eq_getElem _ _ (by simp; omega),
      List.getD_eq_getElem xs.reverse 0 (by simp; omega),
      List.getElem_append_left (by simp; omega)]
  · rw [List.getD_eq_default xs.reverse 0 (by simp; omega)]
    rcases lt_or_ge r k with hrk | hrk
    · rw [List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_replicate]
    · rw [List.getD_eq_default _ _ (by simp; omega)]

private lemma rightAddList_reverse_getD (xs ys : List ℕ) (r : ℕ) :
    (rightAddList xs ys).reverse.getD r 0 = xs.reverse.getD r 0 + ys.reverse.getD r 0 := by
  set M := max xs.length ys.length
  set A := padLeftList M xs
  set B := padLeftList M ys
  have hlenA : A.length = M := by simp [A, M]
  have hlenB : B.length = M := by simp [B, M]
  have hlenR : (rightAddList xs ys).length = M := rightAddList_length xs ys
  rcases lt_or_ge r M with hr | hr
  · have hr_rev : r < (rightAddList xs ys).reverse.length := by simp [hlenR, hr]
    have hrA : r < A.reverse.length := by simp [hlenA, hr]
    have hrB : r < B.reverse.length := by simp [hlenB, hr]
    rw [List.getD_eq_getElem _ _ hr_rev, List.getElem_reverse]
    have hidxA : M - 1 - r < A.length := by rw [hlenA]; omega
    have hidxB : M - 1 - r < B.length := by rw [hlenB]; omega
    have hidxR : (rightAddList xs ys).length - 1 - r = M - 1 - r := by rw [hlenR]
    simp only [hidxR]
    have hzip : (rightAddList xs ys)[M - 1 - r]'(by rw [hlenR]; omega) =
        A[M - 1 - r]'hidxA + B[M - 1 - r]'hidxB := by
      simp only [rightAddList_def, A, B, M]
      rw [List.getElem_zipWith]
    rw [hzip]
    have hrevA : A[M - 1 - r]'hidxA = A.reverse.getD r 0 := by
      rw [List.getD_eq_getElem A.reverse 0 hrA, List.getElem_reverse]
      congr 1; rw [hlenA]
    have hrevB : B[M - 1 - r]'hidxB = B.reverse.getD r 0 := by
      rw [List.getD_eq_getElem B.reverse 0 hrB, List.getElem_reverse]
      congr 1; rw [hlenB]
    rw [hrevA, hrevB,
      padLeftList_reverse_getD (le_max_left xs.length ys.length) r,
      padLeftList_reverse_getD (le_max_right xs.length ys.length) r]
  · rw [List.getD_eq_default (rightAddList xs ys).reverse 0 (by simp [hlenR, hr]),
      List.getD_eq_default xs.reverse 0 (by simp; omega),
      List.getD_eq_default ys.reverse 0 (by simp; omega)]

private lemma list_eq_of_length_eq_of_reverse_getD {u v : List ℕ}
    (hlen : u.length = v.length) (hget : ∀ r : ℕ, u.reverse.getD r 0 = v.reverse.getD r 0) :
    u = v := by
  apply List.reverse_injective
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
  have h := hget i
  rwa [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at h

/-- Right-aligned list addition is commutative. -/
theorem rightAddList_comm (xs ys : List ℕ) : rightAddList xs ys = rightAddList ys xs := by
  apply list_eq_of_length_eq_of_reverse_getD
  · simp [max_comm]
  · intro r
    rw [rightAddList_reverse_getD, rightAddList_reverse_getD, Nat.add_comm]

/-- Right-aligned list addition is associative. -/
theorem rightAddList_assoc (xs ys zs : List ℕ) :
    rightAddList (rightAddList xs ys) zs = rightAddList xs (rightAddList ys zs) := by
  apply list_eq_of_length_eq_of_reverse_getD
  · simp [max_assoc]
  · intro r
    simp only [rightAddList_reverse_getD, Nat.add_assoc]

@[simp]
theorem rightAddList_nil_left (xs : List ℕ) : rightAddList [] xs = xs := by
  apply list_eq_of_length_eq_of_reverse_getD
  · simp
  · intro r
    rw [rightAddList_reverse_getD]
    simp

@[simp]
theorem rightAddList_nil_right (xs : List ℕ) : rightAddList xs [] = xs := by
  rw [rightAddList_comm, rightAddList_nil_left]

/-- Adding `k` zeros on the left right-aligns `xs` by left-padding to length `max k xs.length`. -/
theorem rightAddList_replicate_zero_left (k : ℕ) (xs : List ℕ) :
    rightAddList (List.replicate k 0) xs = padLeftList k xs := by
  apply list_eq_of_length_eq_of_reverse_getD
  · simp
  · intro r
    rw [rightAddList_reverse_getD, List.reverse_replicate]
    have hz : (List.replicate k 0).getD r 0 = 0 := by
      rcases lt_or_ge r k with hr | hr
      · rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_replicate]
      · rw [List.getD_eq_default _ _ (by simp [hr])]
    rw [hz, zero_add]
    rcases le_total xs.length k with hk | hk
    · exact (padLeftList_reverse_getD hk r).symm
    · rw [padLeftList_of_le hk]

/-- Adding `k` zeros on the right right-aligns `xs` by left-padding to length `max k xs.length`. -/
theorem rightAddList_replicate_zero_right (xs : List ℕ) (k : ℕ) :
    rightAddList xs (List.replicate k 0) = padLeftList k xs := by
  rw [rightAddList_comm, rightAddList_replicate_zero_left]

private lemma padLeftList_replicate_zero_append {M k : ℕ} {xs : List ℕ}
    (hle : k + xs.length ≤ M) :
    padLeftList M (List.replicate k 0 ++ xs) = padLeftList M xs := by
  rw [padLeftList_def, padLeftList_def, List.length_append, List.length_replicate,
    ← List.append_assoc, ← List.replicate_add]
  congr 2
  omega

private lemma padLeftList_split {M m : ℕ} {xs : List ℕ} (hm : xs.length ≤ m) (hM : m ≤ M) :
    padLeftList M xs = List.replicate (M - m) 0 ++ padLeftList m xs := by
  rw [padLeftList_def, padLeftList_def, ← List.append_assoc, ← List.replicate_add]
  congr 2
  omega

private lemma zipWith_add_replicate_zero_append (r : ℕ) (a b : List ℕ) :
    List.zipWith (· + ·) (List.replicate r 0 ++ a) (List.replicate r 0 ++ b) =
      List.replicate r 0 ++ List.zipWith (· + ·) a b := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.replicate_succ, List.zipWith_cons_cons, ih]

private lemma trimZerosList_rightAddList_of_trimmed {xs ys : List ℕ}
    (hxs : xs = [] ∨ ∃ a t, a ≠ 0 ∧ xs = a :: t)
    (hys : ys = [] ∨ ∃ b u, b ≠ 0 ∧ ys = b :: u) :
    trimZerosList (rightAddList xs ys) = rightAddList xs ys := by
  rcases hxs with rfl | ⟨a, t, ha, rfl⟩
  · rcases hys with rfl | ⟨b, u, hb, rfl⟩
    · simp
    · simp [hb]
  · rcases hys with rfl | ⟨b, u, hb, rfl⟩
    · simp [ha]
    · rcases le_total (a :: t).length (b :: u).length with hlen | hlen
      · have hmax : max (a :: t).length (b :: u).length = (b :: u).length := max_eq_right hlen
        have hp2 : padLeftList (max (a :: t).length (b :: u).length) (b :: u) = b :: u :=
          padLeftList_of_le (by omega)
        have hlen1 : (padLeftList (max (a :: t).length (b :: u).length) (a :: t)).length =
            (b :: u).length := by
          simp only [padLeftList_length]
          omega
        cases h1 : padLeftList (max (a :: t).length (b :: u).length) (a :: t) with
        | nil => rw [h1] at hlen1; simp at hlen1
        | cons c v =>
          have hadd : rightAddList (a :: t) (b :: u) = (c + b) :: List.zipWith (· + ·) v u := by
            rw [rightAddList_def, h1, hp2, List.zipWith_cons_cons]
          rw [hadd, trimZerosList_cons_ne_zero (by omega)]
      · have hmax : max (a :: t).length (b :: u).length = (a :: t).length := max_eq_left hlen
        have hp1 : padLeftList (max (a :: t).length (b :: u).length) (a :: t) = a :: t :=
          padLeftList_of_le (by omega)
        have hlen2 : (padLeftList (max (a :: t).length (b :: u).length) (b :: u)).length =
            (a :: t).length := by
          simp only [padLeftList_length]
          omega
        cases h2 : padLeftList (max (a :: t).length (b :: u).length) (b :: u) with
        | nil => rw [h2] at hlen2; simp at hlen2
        | cons c v =>
          have hadd : rightAddList (a :: t) (b :: u) = (a + c) :: List.zipWith (· + ·) t v := by
            rw [rightAddList_def, hp1, h2, List.zipWith_cons_cons]
          rw [hadd, trimZerosList_cons_ne_zero (by omega)]

/-- Trimming leading zeros commutes with right-aligned addition on `List ℕ`. -/
theorem trimZerosList_rightAddList (xs ys : List ℕ) :
    trimZerosList (rightAddList xs ys) = rightAddList (trimZerosList xs) (trimZerosList ys) := by
  obtain ⟨kx, hkx⟩ := exists_replicate_zero_append_trimZerosList xs
  obtain ⟨ky, hky⟩ := exists_replicate_zero_append_trimZerosList ys
  set xs' := trimZerosList xs
  set ys' := trimZerosList ys
  set M := max xs.length ys.length
  set m := max xs'.length ys'.length
  have hkx_len : kx + xs'.length ≤ M := by
    have := congrArg List.length hkx
    simp only [List.length_append, List.length_replicate] at this
    omega
  have hky_len : ky + ys'.length ≤ M := by
    have := congrArg List.length hky
    simp only [List.length_append, List.length_replicate] at this
    omega
  have hmM : m ≤ M := by omega
  have hpadX : padLeftList M xs = List.replicate (M - m) 0 ++ padLeftList m xs' := by
    conv_lhs => rw [hkx]
    rw [padLeftList_replicate_zero_append hkx_len,
      padLeftList_split (le_max_left xs'.length ys'.length) hmM]
  have hpadY : padLeftList M ys = List.replicate (M - m) 0 ++ padLeftList m ys' := by
    conv_lhs => rw [hky]
    rw [padLeftList_replicate_zero_append hky_len,
      padLeftList_split (le_max_right xs'.length ys'.length) hmM]
  have hadd : rightAddList xs ys = List.replicate (M - m) 0 ++ rightAddList xs' ys' := by
    rw [rightAddList_def, hpadX, hpadY, zipWith_add_replicate_zero_append]
    rfl
  rw [hadd, trimZerosList_replicate_zero_append]
  exact trimZerosList_rightAddList_of_trimmed
    (trimZerosList_eq_nil_or_cons xs) (trimZerosList_eq_nil_or_cons ys)

/-- Right-aligned entrywise addition of two `PartitionSymbol`s. -/
def rightAdd (s₁ s₂ : PartitionSymbol) : PartitionSymbol :=
  ⟨rightAddList s₁.top s₂.top, rightAddList s₁.bot s₂.bot⟩

theorem rightAdd_def (s₁ s₂ : PartitionSymbol) :
    rightAdd s₁ s₂ = ⟨rightAddList s₁.top s₂.top, rightAddList s₁.bot s₂.bot⟩ :=
  rfl

/-- Right-aligned `+` operation on `PartitionSymbol`. -/
instance instAddPartitionSymbol : Add PartitionSymbol where
  add := rightAdd

theorem add_eq_rightAdd (s₁ s₂ : PartitionSymbol) : s₁ + s₂ = rightAdd s₁ s₂ := rfl

@[simp]
theorem add_top (s₁ s₂ : PartitionSymbol) : (s₁ + s₂).top = rightAddList s₁.top s₂.top := rfl

@[simp]
theorem add_bot (s₁ s₂ : PartitionSymbol) : (s₁ + s₂).bot = rightAddList s₁.bot s₂.bot := rfl

/-- Row lengths of `s₁ + s₂` are the pointwise maxima of the row lengths of `s₁` and `s₂`. -/
theorem rightAdd_length (s₁ s₂ : PartitionSymbol) :
    (s₁ + s₂).top.length = max s₁.top.length s₂.top.length ∧
      (s₁ + s₂).bot.length = max s₁.bot.length s₂.bot.length := by
  simp

/-- Right-aligned addition of symbols is commutative. -/
theorem rightAdd_comm (s₁ s₂ : PartitionSymbol) : s₁ + s₂ = s₂ + s₁ := by
  ext <;> simp [rightAddList_comm]

/-- Right-aligned addition of symbols is associative. -/
theorem rightAdd_assoc (s₁ s₂ s₃ : PartitionSymbol) : s₁ + s₂ + s₃ = s₁ + (s₂ + s₃) := by
  ext <;> simp [rightAddList_assoc]

@[simp]
theorem rightAdd_empty_left (s : PartitionSymbol) : (⟨[], []⟩ : PartitionSymbol) + s = s := by
  ext <;> simp

@[simp]
theorem rightAdd_empty_right (s : PartitionSymbol) : s + (⟨[], []⟩ : PartitionSymbol) = s := by
  ext <;> simp

/-- Adding a zero block on the left pads each row of `s` on the left to at least `k₁, k₂`. -/
theorem rightAdd_replicate_zero_left (k₁ k₂ : ℕ) (s : PartitionSymbol) :
    (⟨List.replicate k₁ 0, List.replicate k₂ 0⟩ : PartitionSymbol) + s =
      ⟨padLeftList k₁ s.top, padLeftList k₂ s.bot⟩ := by
  ext <;> simp [rightAddList_replicate_zero_left]

/-- Adding a zero block on the right pads each row of `s` on the left to at least `k₁, k₂`. -/
theorem rightAdd_replicate_zero_right (s : PartitionSymbol) (k₁ k₂ : ℕ) :
    s + (⟨List.replicate k₁ 0, List.replicate k₂ 0⟩ : PartitionSymbol) =
      ⟨padLeftList k₁ s.top, padLeftList k₂ s.bot⟩ := by
  rw [rightAdd_comm, rightAdd_replicate_zero_left]

/-- Trimming leading zeros commutes with right-aligned addition on `PartitionSymbol`. -/
theorem trimZeros_rightAdd (s₁ s₂ : PartitionSymbol) :
    trimZeros (s₁ + s₂) = trimZeros s₁ + trimZeros s₂ := by
  ext <;> simp [trimZerosList_rightAddList]

/-- Right-aligned addition respects `SymbolEquiv`. -/
theorem symbolEquiv_add {s₁ s₂ t₁ t₂ : PartitionSymbol}
    (h₁ : SymbolEquiv s₁ t₁) (h₂ : SymbolEquiv s₂ t₂) :
    SymbolEquiv (s₁ + s₂) (t₁ + t₂) := by
  rw [symbolEquiv_def, trimZeros_rightAdd, trimZeros_rightAdd,
    (symbolEquiv_def s₁ t₁).mp h₁, (symbolEquiv_def s₂ t₂).mp h₂]

/-- Unit top-row block with `L` ones right-aligned in a top row of length `max topLen L` and
`botLen` zeros in the bottom row. -/
def unitTopBlock (topLen botLen L : ℕ) : PartitionSymbol :=
  ⟨padLeftList topLen (List.replicate L 1), List.replicate botLen 0⟩

theorem unitTopBlock_def (topLen botLen L : ℕ) :
    unitTopBlock topLen botLen L =
      ⟨padLeftList topLen (List.replicate L 1), List.replicate botLen 0⟩ :=
  rfl

@[simp]
theorem unitTopBlock_top (topLen botLen L : ℕ) :
    (unitTopBlock topLen botLen L).top = padLeftList topLen (List.replicate L 1) :=
  rfl

@[simp]
theorem unitTopBlock_bot (topLen botLen L : ℕ) :
    (unitTopBlock topLen botLen L).bot = List.replicate botLen 0 :=
  rfl

/-- Top-row length of `unitTopBlock` when `L ≤ topLen`. -/
theorem unitTopBlock_top_length {topLen botLen L : ℕ} (hL : L ≤ topLen) :
    (unitTopBlock topLen botLen L).top.length = topLen := by
  simp [max_eq_left hL]

/-- Bottom-row length of `unitTopBlock`. -/
theorem unitTopBlock_bot_length (topLen botLen L : ℕ) :
    (unitTopBlock topLen botLen L).bot.length = botLen := by
  simp

/-- Unit bottom-row block with `topLen` zeros in the top row and `L` ones right-aligned in a
bottom row of length `max botLen L`. -/
def unitBotBlock (topLen botLen L : ℕ) : PartitionSymbol :=
  ⟨List.replicate topLen 0, padLeftList botLen (List.replicate L 1)⟩

theorem unitBotBlock_def (topLen botLen L : ℕ) :
    unitBotBlock topLen botLen L =
      ⟨List.replicate topLen 0, padLeftList botLen (List.replicate L 1)⟩ :=
  rfl

@[simp]
theorem unitBotBlock_top (topLen botLen L : ℕ) :
    (unitBotBlock topLen botLen L).top = List.replicate topLen 0 :=
  rfl

@[simp]
theorem unitBotBlock_bot (topLen botLen L : ℕ) :
    (unitBotBlock topLen botLen L).bot = padLeftList botLen (List.replicate L 1) :=
  rfl

/-- Top-row length of `unitBotBlock`. -/
theorem unitBotBlock_top_length (topLen botLen L : ℕ) :
    (unitBotBlock topLen botLen L).top.length = topLen := by
  simp

/-- Bottom-row length of `unitBotBlock` when `L ≤ botLen`. -/
theorem unitBotBlock_bot_length {topLen botLen L : ℕ} (hL : L ≤ botLen) :
    (unitBotBlock topLen botLen L).bot.length = botLen := by
  simp [max_eq_left hL]

/-! ### 3. Shifted sequence `shiftedSeq` and `rawSymbol` -/

/-- The shifted part sequence sending a list `[λ₁, ..., λₗ]` to
`[λ₁ + (l - 1), λ₂ + (l - 2), ..., λₗ + 0]`. -/
def shiftedSeq : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x + xs.length) :: shiftedSeq xs

@[simp]
theorem shiftedSeq_nil : shiftedSeq [] = [] := rfl

@[simp]
theorem shiftedSeq_cons (x : ℕ) (xs : List ℕ) :
    shiftedSeq (x :: xs) = (x + xs.length) :: shiftedSeq xs :=
  rfl

@[simp]
theorem shiftedSeq_length (xs : List ℕ) : (shiftedSeq xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Elementwise formula for `shiftedSeq`: `shiftedSeq xs[i] = xs[i] + (xs.length - 1 - i)`. -/
theorem shiftedSeq_getElem (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (shiftedSeq xs)[i]'(by simpa using hi) = xs[i] + (xs.length - 1 - i) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp only [shiftedSeq_cons, List.getElem_cons_succ, List.length_cons]
      rw [ih hi']
      omega

/-- For a weakly decreasing list `xs`, `shiftedSeq xs` is strictly decreasing. -/
theorem shiftedSeq_strictAnti {xs : List ℕ} (hxs : xs.SortedGE) :
    (shiftedSeq xs).Pairwise (· > ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i < xs.length := by simpa using hi
  have hj' : j < xs.length := by simpa using hj
  rw [shiftedSeq_getElem xs hi', shiftedSeq_getElem xs hj']
  have hle : xs[j] ≤ xs[i] := (List.pairwise_iff_getElem.mp hxs.pairwise) i j hi' hj' hij
  omega

/-- Appending a trailing `0` increments every entry of `shiftedSeq` by `1` and appends `0`. -/
theorem shiftedSeq_snoc_zero (xs : List ℕ) :
    shiftedSeq (xs ++ [0]) = (shiftedSeq xs).map (· + 1) ++ [0] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, shiftedSeq_cons, List.length_append, List.length_singleton,
      List.map_cons, ih, add_assoc]

/-- The odd entries of `(shiftedSeq xs).reverse`, in increasing order when `xs` is sorted. -/
def rawOdds (xs : List ℕ) : List ℕ :=
  (shiftedSeq xs).reverse.filter (fun x ↦ x % 2 == 1)

theorem rawOdds_def (xs : List ℕ) :
    rawOdds xs = (shiftedSeq xs).reverse.filter (fun x ↦ x % 2 == 1) :=
  rfl

/-- The even entries of `(shiftedSeq xs).reverse`, in increasing order when `xs` is sorted. -/
def rawEvens (xs : List ℕ) : List ℕ :=
  (shiftedSeq xs).reverse.filter (fun x ↦ x % 2 == 0)

theorem rawEvens_def (xs : List ℕ) :
    rawEvens xs = (shiftedSeq xs).reverse.filter (fun x ↦ x % 2 == 0) :=
  rfl

/-- Top-row entries `α_i = f_i - i` (0-indexed, where `2f_i + 1` are `rawOdds xs`). -/
def rawAlpha (xs : List ℕ) : List ℕ :=
  (rawOdds xs).mapIdx (fun i x ↦ (x - 1) / 2 - i)

theorem rawAlpha_def (xs : List ℕ) :
    rawAlpha xs = (rawOdds xs).mapIdx (fun i x ↦ (x - 1) / 2 - i) :=
  rfl

/-- Bottom-row entries `β_i = g_i - i` (0-indexed, where `2g_i` are `rawEvens xs`). -/
def rawBeta (xs : List ℕ) : List ℕ :=
  (rawEvens xs).mapIdx (fun i x ↦ x / 2 - i)

theorem rawBeta_def (xs : List ℕ) :
    rawBeta xs = (rawEvens xs).mapIdx (fun i x ↦ x / 2 - i) :=
  rfl

/-- The raw symbol `⟨rawAlpha xs, rawBeta xs⟩` associated to a list `xs`. -/
def rawSymbol (xs : List ℕ) : PartitionSymbol :=
  ⟨rawAlpha xs, rawBeta xs⟩

theorem rawSymbol_def (xs : List ℕ) : rawSymbol xs = ⟨rawAlpha xs, rawBeta xs⟩ := rfl

@[simp]
theorem rawSymbol_top (xs : List ℕ) : (rawSymbol xs).top = rawAlpha xs := rfl

@[simp]
theorem rawSymbol_bot (xs : List ℕ) : (rawSymbol xs).bot = rawBeta xs := rfl

@[simp]
theorem rawAlpha_length (xs : List ℕ) : (rawAlpha xs).length = (rawOdds xs).length := by
  simp [rawAlpha]

@[simp]
theorem rawBeta_length (xs : List ℕ) : (rawBeta xs).length = (rawEvens xs).length := by
  simp [rawBeta]

@[simp]
theorem rawAlpha_nil : rawAlpha [] = [] := rfl

@[simp]
theorem rawBeta_nil : rawBeta [] = [] := rfl

@[simp]
theorem rawSymbol_nil : rawSymbol [] = ⟨[], []⟩ := rfl

/-- The total number of entries in `rawAlpha xs` and `rawBeta xs` equals `xs.length`. -/
theorem rawAlpha_length_add_rawBeta_length (xs : List ℕ) :
    (rawAlpha xs).length + (rawBeta xs).length = xs.length := by
  rw [rawAlpha_length, rawBeta_length, rawOdds_def, rawEvens_def]
  have hpart : ∀ l : List ℕ,
      (l.filter (fun x ↦ x % 2 == 1)).length +
        (l.filter (fun x ↦ x % 2 == 0)).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        simp [ha] <;> omega
  rw [hpart, List.length_reverse, shiftedSeq_length]

private lemma mem_rawOdds_mod_two {xs : List ℕ} {x : ℕ} (hx : x ∈ rawOdds xs) :
    x % 2 = 1 := by
  rw [rawOdds_def, List.mem_filter] at hx
  exact beq_iff_eq.mp hx.2

private lemma mem_rawEvens_mod_two {xs : List ℕ} {x : ℕ} (hx : x ∈ rawEvens xs) :
    x % 2 = 0 := by
  rw [rawEvens_def, List.mem_filter] at hx
  exact beq_iff_eq.mp hx.2

/-- When `xs` is weakly decreasing, `rawOdds xs` is strictly increasing. -/
theorem rawOdds_pairwise_lt {xs : List ℕ} (hxs : xs.SortedGE) :
    (rawOdds xs).Pairwise (· < ·) := by
  rw [rawOdds_def]
  refine List.Pairwise.filter _ ?_
  simpa using List.pairwise_reverse.mpr (shiftedSeq_strictAnti hxs)

/-- When `xs` is weakly decreasing, `rawEvens xs` is strictly increasing. -/
theorem rawEvens_pairwise_lt {xs : List ℕ} (hxs : xs.SortedGE) :
    (rawEvens xs).Pairwise (· < ·) := by
  rw [rawEvens_def]
  refine List.Pairwise.filter _ ?_
  simpa using List.pairwise_reverse.mpr (shiftedSeq_strictAnti hxs)

private lemma step_add_le_of_pairwise_lt_odd {l : List ℕ} (hl : l.Pairwise (· < ·))
    (hodd : ∀ x ∈ l, x % 2 = 1) {i d : ℕ} (hid : i + d < l.length) :
    (l[i] - 1) / 2 + d ≤ (l[i + d] - 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (by omega)
    have hlt : l[i + d] < l[i + (d + 1)] :=
      (List.pairwise_iff_getElem.mp hl) (i + d) (i + (d + 1)) (by omega) hid (by omega)
    have h1 := hodd _ (List.getElem_mem (by omega : i + d < l.length))
    have h2 := hodd _ (List.getElem_mem hid)
    omega

private lemma step_add_le_of_pairwise_lt_even {l : List ℕ} (hl : l.Pairwise (· < ·))
    (heven : ∀ x ∈ l, x % 2 = 0) {i d : ℕ} (hid : i + d < l.length) :
    l[i] / 2 + d ≤ l[i + d] / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (by omega)
    have hlt : l[i + d] < l[i + (d + 1)] :=
      (List.pairwise_iff_getElem.mp hl) (i + d) (i + (d + 1)) (by omega) hid (by omega)
    have h1 := heven _ (List.getElem_mem (by omega : i + d < l.length))
    have h2 := heven _ (List.getElem_mem hid)
    omega

/-- Nonnegativity guard for `rawAlpha`: `i ≤ ((rawOdds xs)[i] - 1) / 2` when `xs` is sorted. -/
theorem le_div_two_of_rawOdds {xs : List ℕ} (hxs : xs.SortedGE) {i : ℕ}
    (hi : i < (rawOdds xs).length) : i ≤ ((rawOdds xs)[i] - 1) / 2 := by
  have hstep := step_add_le_of_pairwise_lt_odd (rawOdds_pairwise_lt hxs)
    (fun _ hx ↦ mem_rawOdds_mod_two hx) (i := 0) (d := i) (by simpa using hi)
  simp only [Nat.zero_add] at hstep
  omega

/-- Nonnegativity guard for `rawBeta`: `i ≤ (rawEvens xs)[i] / 2` when `xs` is sorted. -/
theorem le_div_two_of_rawEvens {xs : List ℕ} (hxs : xs.SortedGE) {i : ℕ}
    (hi : i < (rawEvens xs).length) : i ≤ (rawEvens xs)[i] / 2 := by
  have hstep := step_add_le_of_pairwise_lt_even (rawEvens_pairwise_lt hxs)
    (fun _ hx ↦ mem_rawEvens_mod_two hx) (i := 0) (d := i) (by simpa using hi)
  simp only [Nat.zero_add] at hstep
  omega

/-- When `xs` is weakly decreasing, `rawAlpha xs` is weakly increasing. -/
theorem rawAlpha_sortedLE {xs : List ℕ} (hxs : xs.SortedGE) :
    (rawAlpha xs).Pairwise (· ≤ ·) := by
  rw [rawAlpha_def, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i < (rawOdds xs).length := by simpa using hi
  have hj' : j < (rawOdds xs).length := by simpa using hj
  rw [List.getElem_mapIdx, List.getElem_mapIdx]
  have hstep := step_add_le_of_pairwise_lt_odd (rawOdds_pairwise_lt hxs)
    (fun _ hx ↦ mem_rawOdds_mod_two hx) (i := i) (d := j - i)
    (by simpa [Nat.add_sub_of_le hij.le] using hj')
  simp only [Nat.add_sub_of_le hij.le] at hstep
  omega

/-- When `xs` is weakly decreasing, `rawBeta xs` is weakly increasing. -/
theorem rawBeta_sortedLE {xs : List ℕ} (hxs : xs.SortedGE) :
    (rawBeta xs).Pairwise (· ≤ ·) := by
  rw [rawBeta_def, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i < (rawEvens xs).length := by simpa using hi
  have hj' : j < (rawEvens xs).length := by simpa using hj
  rw [List.getElem_mapIdx, List.getElem_mapIdx]
  have hstep := step_add_le_of_pairwise_lt_even (rawEvens_pairwise_lt hxs)
    (fun _ hx ↦ mem_rawEvens_mod_two hx) (i := i) (d := j - i)
    (by simpa [Nat.add_sub_of_le hij.le] using hj')
  simp only [Nat.add_sub_of_le hij.le] at hstep
  omega

private lemma rawOdds_snoc_zero (xs : List ℕ) :
    rawOdds (xs ++ [0]) = (rawEvens xs).map (· + 1) := by
  have hpred : ((fun x ↦ x % 2 == 1) ∘ (· + 1)) = (fun x ↦ x % 2 == 0) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, beq_iff_eq]
    omega
  rw [rawOdds_def, shiftedSeq_snoc_zero, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, ← List.map_reverse,
    List.filter_cons_of_neg (by decide), List.filter_map, hpred, rawEvens_def]

private lemma rawEvens_snoc_zero (xs : List ℕ) :
    rawEvens (xs ++ [0]) = 0 :: (rawOdds xs).map (· + 1) := by
  have hpred : ((fun x ↦ x % 2 == 0) ∘ (· + 1)) = (fun x ↦ x % 2 == 1) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, beq_iff_eq]
    omega
  rw [rawEvens_def, shiftedSeq_snoc_zero, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, ← List.map_reverse,
    List.filter_cons_of_pos (by decide), List.filter_map, hpred, rawOdds_def]

/-- Appending `0` swaps the rows of `rawSymbol` and prepends `0` to the bottom row
(corresponding to the shifted-sequence swap formula). -/
theorem rawSymbol_snoc_zero (xs : List ℕ) :
    rawSymbol (xs ++ [0]) = ⟨(rawSymbol xs).bot, 0 :: (rawSymbol xs).top⟩ := by
  ext1
  · simp only [rawSymbol_top, rawSymbol_bot, rawAlpha_def, rawBeta_def, rawOdds_snoc_zero]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp [List.getElem_mapIdx, List.getElem_map]
  · simp only [rawSymbol_top, rawSymbol_bot, rawBeta_def, rawAlpha_def, rawEvens_snoc_zero]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < (rawOdds xs).length := by simpa using hi2
      have hodd : (rawOdds xs)[i] % 2 = 1 := mem_rawOdds_mod_two (List.getElem_mem hi')
      simp only [List.getElem_mapIdx, List.getElem_cons_succ, List.getElem_map]
      omega

/-- Explicit formula for the raw symbol of an all-zero list `List.replicate L 0`. -/
theorem rawSymbol_replicate_zero (L : ℕ) :
    rawSymbol (List.replicate L 0) =
      ⟨List.replicate (L / 2) 0, List.replicate ((L + 1) / 2) 0⟩ := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.replicate_succ', rawSymbol_snoc_zero, ih]
    ext
    · simp
    · rw [show (L + 1 + 1) / 2 = L / 2 + 1 by omega, List.replicate_succ]

end Papers.arxiv_1708_07084
