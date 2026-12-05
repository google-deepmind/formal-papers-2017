module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Shou, "Symbol Invariant of Partition
   and the Construction", arXiv:1708.07084, https://arxiv.org/abs/1708.07084. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   the package README.md.
-/

public import Papers.arxiv_1708_07084.RigidityAndDuality

/-!
# Column-List Partition Constructors and Rigidity Criteria

This module establishes the bridge between sorted transposed column-length lists and `Nat.Partition`
together with necessary and sufficient column-level characterizations of rigidity and specialness in
classical types $B_n$, $C_n$, and $D_n$, supporting the dual bijections $X_S$ and $Y_S$ and the
surface-operator splittings of Section 4 of `arXiv:1708.07084v2`.

## Main declarations

- **Column-list partition bridge**:
  `Papers.arxiv_1708_07084.partitionOfCols`,
  `Papers.arxiv_1708_07084.partitionOfCols_conjugate`,
  `Papers.arxiv_1708_07084.partitionOfCols_conjugate_sort`,
  `Papers.arxiv_1708_07084.conjRowLen_partitionOfCols`,
  `Papers.arxiv_1708_07084.head_partitionOfCols`,
  `Papers.arxiv_1708_07084.count_succ_partitionOfCols`,
  `Papers.arxiv_1708_07084.partition_eq_of_conjRowLen_eq`.
- **No-gaps and column-level rigidity characterizations**:
  `Papers.arxiv_1708_07084.mem_parts_of_no_gaps`,
  `Papers.arxiv_1708_07084.no_gaps_conj_pairwise_gt`,
  `Papers.arxiv_1708_07084.partitionOfCols_isRigidSpecialTypeB`,
  `Papers.arxiv_1708_07084.partitionOfCols_isRigidSpecialTypeC`,
  `Papers.arxiv_1708_07084.partitionOfCols_isRigidTypeC_oddCols`,
  `Papers.arxiv_1708_07084.partitionOfCols_isRigidSpecialTypeD`,
  `Papers.arxiv_1708_07084.rigidSpecialB_col_props`,
  `Papers.arxiv_1708_07084.rigidSpecialC_col_props`,
  `Papers.arxiv_1708_07084.rigidTypeC_oddCols_col_props`,
  `Papers.arxiv_1708_07084.rigidSpecialD_col_props`.

## Source correspondence

- `main.tex` (Bao Shou, *Symbol Invariant of Partition and the
  Construction*, `arXiv:1708.07084v2`, CC0 1.0):
  - Section 2.1 (lines 362–370): rigid and special partition criteria translated to columns.
  - Section 4.1–4.2 (lines 1532–1621): column-list characterizations of rigid special $B_n$,
    $C_n$, $D_n$ and odd-column rigid $C_n$ partitions.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1708_07084

open Nat.Partition

/-! ### 1. Column-list partition constructor and transposed-row helpers -/

/-- Construct a partition of `n` from a list `S` of column lengths summing to `n`. -/
def partitionOfCols {n : ℕ} (S : List ℕ) (hsum : S.sum = n) : n.Partition :=
  (ofList S hsum).conjugate

theorem partitionOfCols_def {n : ℕ} (S : List ℕ) (hsum : S.sum = n) :
    partitionOfCols S hsum = (ofList S hsum).conjugate := rfl

/-- Conjugate of `partitionOfCols S hsum` equals `ofList S hsum`. -/
@[simp]
theorem partitionOfCols_conjugate {n : ℕ} (S : List ℕ) (hsum : S.sum = n) :
    (partitionOfCols S hsum).conjugate = ofList S hsum :=
  Nat.Partition.conjugate_conjugate _

/-- Sorted parts of `(partitionOfCols S hsum).conjugate` equal `S` when `S` is positive and
decreasing. -/
theorem partitionOfCols_conjugate_sort {n : ℕ} {S : List ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hsort : S.SortedGE) (hsum : S.sum = n) :
    ((partitionOfCols S hsum).conjugate.parts.sort (· ≥ ·)) = S := by
  rw [partitionOfCols_conjugate]
  exact sort_ofList_of_sortedGE_pos S hpos hsort hsum

/-- Transposed row lengths of `partitionOfCols S hsum` recover `S.getD j 0`. -/
theorem conjRowLen_partitionOfCols {n : ℕ} {S : List ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hsort : S.SortedGE) (hsum : S.sum = n) (j : ℕ) :
    conjRowLen (partitionOfCols S hsum) j = S.getD j 0 := by
  rw [conjRowLen_def, partitionOfCols_conjugate_sort hpos hsort hsum]

/-- Largest part of `partitionOfCols S hsum` equals `S.length`. -/
theorem head_partitionOfCols {n : ℕ} {S : List ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hsort : S.SortedGE) (hsum : S.sum = n) :
    ((partitionOfCols S hsum).parts.sort (· ≥ ·)).getD 0 0 = S.length := by
  rw [← conjugate_sort_length_eq_head, partitionOfCols_conjugate_sort hpos hsort hsum]

/-- Part multiplicity of `k + 1` in `partitionOfCols S hsum` equals `S.getD k 0 - S.getD (k + 1) 0`.
-/
theorem count_succ_partitionOfCols {n : ℕ} {S : List ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hsort : S.SortedGE) (hsum : S.sum = n) (k : ℕ) :
    (partitionOfCols S hsum).parts.count (k + 1) = S.getD k 0 - S.getD (k + 1) 0 := by
  have h := count_conjugate_succ (ofList S hsum) k
  rwa [sort_ofList_of_sortedGE_pos S hpos hsort hsum] at h

/-- Strict decreasing list `Pairwise (· > ·)` is also `SortedGE`. -/
theorem sortedGE_of_pairwise_gt {S : List ℕ} (hgt : S.Pairwise (· > ·)) : S.SortedGE := by
  rw [List.sortedGE_iff_pairwise]
  exact hgt.imp fun h ↦ h.le

/-- Any two elements at indices `i < j` of a `Pairwise (· > ·)` list satisfy `S[j] < S[i]`. -/
theorem pairwise_gt_getD_lt {S : List ℕ} (hgt : S.Pairwise (· > ·)) {i j : ℕ}
    (hij : i < j) (hj : j < S.length) : S.getD j 0 < S.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (hij.trans hj), List.getD_eq_getElem _ _ hj]
  exact (List.pairwise_iff_getElem.mp hgt) i j (hij.trans hj) hj hij

/-- A list is strictly decreasing (`Pairwise (· > ·)`) if every adjacent pair strictly decreases. -/
theorem pairwise_gt_of_succ_lt {L : List ℕ}
    (h : ∀ (i : ℕ) (hi1 : i + 1 < L.length), L[i + 1]'hi1 < L[i]'(Nat.lt_of_succ_lt hi1)) :
    L.Pairwise (· > ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hind : ∀ d : ℕ, ∀ hd : i + 1 + d < L.length, L[i + 1 + d]'hd < L[i]'hi := by
    intro d
    induction d with
    | zero =>
      intro hd
      exact h i hd
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := h (i + 1 + d) hd
      simp only [show i + 1 + (d + 1) = i + 1 + d + 1 by omega]
      exact h2.trans h1
  have hj_eq : j = i + 1 + (j - i - 1) := by omega
  have hres := hind (j - i - 1) (by omega)
  simp only [← hj_eq] at hres
  exact hres

/-- Sum of an odd-all list has the same parity as its length. -/
theorem list_sum_mod_two_of_odd {S : List ℕ} (hodd : ∀ x ∈ S, Odd x) :
    S.sum % 2 = S.length % 2 := by
  induction S with
  | nil => rfl
  | cons a t ih =>
    have ha := Nat.odd_iff.mp (hodd a List.mem_cons_self)
    have ht := ih fun x hx ↦ hodd x (List.mem_cons_of_mem _ hx)
    simp only [List.sum_cons, List.length_cons]
    omega

/-- Sum of an even-all list is even. -/
theorem list_sum_even_of_even {S : List ℕ} (hev : ∀ x ∈ S, Even x) : Even S.sum := by
  induction S with
  | nil => exact Even.zero
  | cons a t ih =>
    rw [List.sum_cons]
    exact (hev a List.mem_cons_self).add (ih fun x hx ↦ hev x (List.mem_cons_of_mem _ hx))

/-- Two partitions of `n` agree iff all their transposed row lengths `conjRowLen` agree. -/
theorem partition_eq_of_conjRowLen_eq {n : ℕ} {μ ν : n.Partition}
    (h : ∀ j : ℕ, conjRowLen μ j = conjRowLen ν j) : μ = ν := by
  have hconj : μ.conjugate.parts = ν.conjugate.parts := by
    have hsort : μ.conjugate.parts.sort (· ≥ ·) = ν.conjugate.parts.sort (· ≥ ·) := by
      have hlen : (μ.conjugate.parts.sort (· ≥ ·)).length =
          (ν.conjugate.parts.sort (· ≥ ·)).length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmem : (ν.conjugate.parts.sort (· ≥ ·))[(ν.conjugate.parts.sort (· ≥ ·)).length -
              1]'(Nat.sub_lt (by omega) Nat.one_pos) ∈ ν.conjugate.parts :=
            (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
          have hpos := ν.conjugate.parts_pos hmem
          have hm1 := h ((ν.conjugate.parts.sort (· ≥ ·)).length - 1)
          rw [conjRowLen_def, List.getD_eq_default _ _ (by omega),
            conjRowLen_def, List.getD_eq_getElem _ _ (Nat.sub_lt (by omega) Nat.one_pos)] at hm1
          omega
        · have hmem : (μ.conjugate.parts.sort (· ≥ ·))[(μ.conjugate.parts.sort (· ≥ ·)).length -
              1]'(Nat.sub_lt (by omega) Nat.one_pos) ∈ μ.conjugate.parts :=
            (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
          have hpos := μ.conjugate.parts_pos hmem
          have hm1 := h ((μ.conjugate.parts.sort (· ≥ ·)).length - 1)
          rw [conjRowLen_def, List.getD_eq_getElem _ _ (Nat.sub_lt (by omega) Nat.one_pos),
            conjRowLen_def, List.getD_eq_default _ _ (by omega)] at hm1
          omega
      refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
      have hi := h i
      rwa [conjRowLen_def, List.getD_eq_getElem _ _ hi1,
        conjRowLen_def, List.getD_eq_getElem _ _ hi2] at hi
    have hcoe : ((μ.conjugate.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) =
        ((ν.conjugate.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) :=
      congrArg (fun l : List ℕ ↦ (l : Multiset ℕ)) hsort
    rwa [Multiset.sort_eq, Multiset.sort_eq] at hcoe
  rw [← μ.conjugate_conjugate, ← ν.conjugate_conjugate]
  congr 1
  exact Nat.Partition.ext hconj

/-! ### 2. Column-list criteria for rigid and rigid special partitions -/

private lemma partitionOfCols_mem_parts_le {n : ℕ} {S : List ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hgt : S.Pairwise (· > ·)) (hsum : S.sum = n) :
    ∀ a : ℕ, 1 ≤ a → a ≤ S.length → a ∈ (partitionOfCols S hsum).parts := by
  have hsort : S.SortedGE := sortedGE_of_pairwise_gt hgt
  intro a ha1 ham
  rcases a with _ | k
  · omega
  · refine Multiset.count_pos.mp ?_
    rw [count_succ_partitionOfCols hpos hsort hsum k]
    rcases lt_or_ge (k + 1) S.length with h1 | h1
    · have hlt := pairwise_gt_getD_lt hgt (show k < k + 1 by omega) h1
      omega
    · rw [List.getD_eq_default _ _ h1, List.getD_eq_getElem _ _ (by omega)]
      have := hpos _ (List.getElem_mem (by omega : k < S.length))
      omega

private lemma partitionOfCols_no_gaps {n : ℕ} {S : List ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hgt : S.Pairwise (· > ·)) (hsum : S.sum = n) :
    ∀ i : ℕ,
      ((partitionOfCols S hsum).parts.sort (· ≥ ·)).getD i 0 ≤
        ((partitionOfCols S hsum).parts.sort (· ≥ ·)).getD (i + 1) 0 + 1 := by
  have hsort : S.SortedGE := sortedGE_of_pairwise_gt hgt
  have hmem_all := partitionOfCols_mem_parts_le hpos hgt hsum
  intro i
  have hsortP : ((partitionOfCols S hsum).parts.sort (· ≥ ·)).SortedGE :=
    (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE
  rcases lt_or_ge i ((partitionOfCols S hsum).parts.sort (· ≥ ·)).length with hi | hi
  · set a := ((partitionOfCols S hsum).parts.sort (· ≥ ·))[i]
    have ha_pos : 0 < a :=
      (partitionOfCols S hsum).parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))
    have ha_le : a ≤ S.length := by
      have h0 : 0 < ((partitionOfCols S hsum).parts.sort (· ≥ ·)).length := Nat.zero_lt_of_lt hi
      have := (List.pairwise_iff_getElem.mp hsortP.pairwise) 0 i h0 hi
      rw [← head_partitionOfCols hpos hsort hsum, List.getD_eq_getElem _ _ h0]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact le_rfl
      · exact this hi0
    rw [List.getD_eq_getElem _ _ hi]
    rcases eq_or_lt_of_le (show 1 ≤ a from ha_pos) with ha1 | ha2
    · change a ≤ ((partitionOfCols S hsum).parts.sort (· ≥ ·)).getD (i + 1) 0 + 1
      rw [← ha1]
      omega
    · by_contra hbad
      have hnot : a - 1 ∉ (partitionOfCols S hsum).parts := by
        intro hmem
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hmem)
        have hj_le : j ≤ i ∨ i + 1 ≤ j := by omega
        rcases hj_le with hji | hij
        · have hle : a ≤ a - 1 := by
            have := (List.pairwise_iff_getElem.mp hsortP.pairwise) j i hj hi
            rcases eq_or_lt_of_le hji with rfl | hj_lt
            · omega
            · rw [hj_eq] at this; exact this hj_lt
          omega
        · have hij' : ((partitionOfCols S hsum).parts.sort (· ≥ ·)).getD j 0 ≤
              ((partitionOfCols S hsum).parts.sort (· ≥ ·)).getD (i + 1) 0 := by
            rcases eq_or_lt_of_le hij with rfl | hij_lt
            · exact le_rfl
            · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
              exact (List.pairwise_iff_getElem.mp hsortP.pairwise) (i + 1) j (by omega) hj hij_lt
          rw [List.getD_eq_getElem _ _ hj, hj_eq] at hij'
          omega
      exact hnot (hmem_all (a - 1) (by omega) (by omega))
  · rw [List.getD_eq_default _ _ hi]; exact Nat.zero_le _

private lemma partitionOfCols_count_eq_zero_of_gt {n : ℕ} {S : List ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hsort : S.SortedGE) (hsum : S.sum = n) {a : ℕ} (ha : S.length < a) :
    (partitionOfCols S hsum).parts.count a = 0 := by
  have hnot : a ∉ (partitionOfCols S hsum).parts := fun hm ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hm)
    have hsortP := (Multiset.pairwise_sort (partitionOfCols S hsum).parts (· ≥ ·)).sortedGE
    have h0 : 0 < ((partitionOfCols S hsum).parts.sort (· ≥ ·)).length := Nat.zero_lt_of_lt hj
    have hle : ((partitionOfCols S hsum).parts.sort (· ≥ ·))[j] ≤
        ((partitionOfCols S hsum).parts.sort (· ≥ ·)).getD 0 0 := by
      rw [List.getD_eq_getElem _ _ h0]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hsortP.pairwise) 0 j h0 hj hj0
    rw [head_partitionOfCols hpos hsort hsum] at hle
    omega
  exact Multiset.count_eq_zero.mpr hnot

/-- Column-list criterion for `IsRigidSpecialTypeB`. -/
theorem partitionOfCols_isRigidSpecialTypeB {n : ℕ} {S : List ℕ} (hgt : S.Pairwise (· > ·))
    (hodd : ∀ x ∈ S, Odd x)
    (hgap4 : ∀ p : ℕ, 2 * p + 1 < S.length → 4 ≤ S.getD (2 * p) 0 - S.getD (2 * p + 1) 0)
    (hsum : S.sum = 2 * n + 1) :
    (partitionOfCols S hsum).IsRigidSpecialTypeB := by
  have hpos : ∀ x ∈ S, 0 < x := fun x hx ↦ (hodd x hx).pos
  have hsort : S.SortedGE := sortedGE_of_pairwise_gt hgt
  have hlen_odd : Odd S.length := by
    have hm := list_sum_mod_two_of_odd hodd
    rw [hsum] at hm
    exact Nat.odd_iff.mpr (by omega)
  rw [isRigidSpecialTypeB_iff, head_partitionOfCols hpos hsort hsum]
  refine ⟨hlen_odd, ?_, fun a ha1 ham ↦ ?_⟩
  · have hlen_pos : 0 < S.length := hlen_odd.pos
    rw [← Nat.sub_add_cancel hlen_pos, count_succ_partitionOfCols hpos hsort hsum (S.length - 1),
      Nat.sub_add_cancel hlen_pos, List.getD_eq_default _ _ le_rfl, Nat.sub_zero,
      List.getD_eq_getElem _ _ (Nat.sub_lt hlen_pos Nat.one_pos)]
    exact hodd _ (List.getElem_mem _)
  · rcases a with _ | k
    · omega
    · rw [count_succ_partitionOfCols hpos hsort hsum k]
      have hk1 : k + 1 < S.length := ham
      have hdiff_pos : 1 ≤ S.getD k 0 - S.getD (k + 1) 0 := by
        have hlt := pairwise_gt_getD_lt hgt (show k < k + 1 by omega) hk1
        omega
      have hk_odd : Odd (S.getD k 0) := by
        rw [List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk1)]
        exact hodd _ (List.getElem_mem _)
      have hk1_odd : Odd (S.getD (k + 1) 0) := by
        rw [List.getD_eq_getElem _ _ hk1]
        exact hodd _ (List.getElem_mem _)
      obtain ⟨u, hu⟩ := hk_odd
      obtain ⟨v, hv⟩ := hk1_odd
      have hev : Even (S.getD k 0 - S.getD (k + 1) 0) := Nat.even_iff.mpr (by omega)
      refine ⟨hev, by omega, fun hao ↦ ?_⟩
      obtain ⟨p, hp⟩ : ∃ p, k = 2 * p := ⟨k / 2, by obtain ⟨r, hr⟩ := hao; omega⟩
      subst hp
      exact hgap4 p hk1

/-- Column-list criterion for `IsRigidSpecialTypeC`. -/
theorem partitionOfCols_isRigidSpecialTypeC {n : ℕ} {S : List ℕ} (hgt : S.Pairwise (· > ·))
    (hpos : ∀ x ∈ S, 0 < x) (hev : ∀ x ∈ S, Even x)
    (hgap4 : ∀ p : ℕ, 2 * p + 2 ≤ S.length → 4 ≤ S.getD (2 * p + 1) 0 - S.getD (2 * p + 2) 0)
    (hsum : S.sum = 2 * n) :
    (partitionOfCols S hsum).IsRigidSpecialTypeC := by
  have hsort : S.SortedGE := sortedGE_of_pairwise_gt hgt
  rw [isRigidSpecialTypeC_iff, head_partitionOfCols hpos hsort hsum]
  intro a ha1 ham
  rcases a with _ | k
  · omega
  · rw [count_succ_partitionOfCols hpos hsort hsum k]
    have hlt_len : k < S.length := by omega
    have hk_ev : Even (S.getD k 0) := by
      rw [List.getD_eq_getElem _ _ hlt_len]
      exact hev _ (List.getElem_mem _)
    have hk1_ev : Even (S.getD (k + 1) 0) := by
      rcases lt_or_ge (k + 1) S.length with h1 | h1
      · rw [List.getD_eq_getElem _ _ h1]
        exact hev _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ h1]
        exact Even.zero
    have hdiff_pos : 1 ≤ S.getD k 0 - S.getD (k + 1) 0 := by
      rcases lt_or_ge (k + 1) S.length with h1 | h1
      · have hlt := pairwise_gt_getD_lt hgt (show k < k + 1 by omega) h1
        omega
      · rw [List.getD_eq_default _ _ h1, List.getD_eq_getElem _ _ hlt_len]
        have := hpos _ (List.getElem_mem hlt_len)
        omega
    obtain ⟨u, hu⟩ := hk_ev
    obtain ⟨v, hv⟩ := hk1_ev
    have hev_diff : Even (S.getD k 0 - S.getD (k + 1) 0) := Nat.even_iff.mpr (by omega)
    refine ⟨hev_diff, by omega, fun hae ↦ ?_⟩
    obtain ⟨p, hp⟩ : ∃ p, k = 2 * p + 1 := ⟨(k - 1) / 2, by obtain ⟨r, hr⟩ := hae; omega⟩
    subst hp
    exact hgap4 p ham

/-- Column-list criterion for `IsRigidTypeC ∧ HasOnlyOddCols`. -/
theorem partitionOfCols_isRigidTypeC_oddCols {n : ℕ} {S : List ℕ} (hgt : S.Pairwise (· > ·))
    (hodd : ∀ x ∈ S, Odd x)
    (hgap4 : ∀ p : ℕ, 2 * p + 2 < S.length → 4 ≤ S.getD (2 * p + 1) 0 - S.getD (2 * p + 2) 0)
    (hsum : S.sum = 2 * n) :
    (partitionOfCols S hsum).IsRigidTypeC ∧ HasOnlyOddCols (partitionOfCols S hsum) := by
  have hpos : ∀ x ∈ S, 0 < x := fun x hx ↦ (hodd x hx).pos
  have hsort : S.SortedGE := sortedGE_of_pairwise_gt hgt
  have hlen_ev : Even S.length := by
    have hm := list_sum_mod_two_of_odd hodd
    rw [hsum] at hm
    exact Nat.even_iff.mpr (by omega)
  have hno_gaps := partitionOfCols_no_gaps hpos hgt hsum
  have hodd_mult : (partitionOfCols S hsum).IsOddPartEvenMult := by
    intro a hao
    by_cases ha : a ≤ S.length
    · rcases a with _ | k
      · exact absurd hao (by decide)
      · rw [count_succ_partitionOfCols hpos hsort hsum k]
        have hk_odd : Odd (S.getD k 0) := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact hodd _ (List.getElem_mem _)
        rcases lt_or_ge (k + 1) S.length with h1 | h1
        · have hk1_odd : Odd (S.getD (k + 1) 0) := by
            rw [List.getD_eq_getElem _ _ h1]
            exact hodd _ (List.getElem_mem _)
          obtain ⟨u, hu⟩ := hk_odd
          obtain ⟨v, hv⟩ := hk1_odd
          exact Nat.even_iff.mpr (by omega)
        · obtain ⟨r, hr⟩ := hlen_ev
          have hk_eq : k + 1 = S.length := by omega
          obtain ⟨q, hq⟩ := hao
          omega
    · rw [partitionOfCols_count_eq_zero_of_gt hpos hsort hsum (by omega)]
      exact Even.zero
  have hne2 : ∀ a, Even a → (partitionOfCols S hsum).parts.count a ≠ 2 := by
    intro a hae
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · rw [Multiset.count_eq_zero.mpr (fun hm ↦ by
        have := (partitionOfCols S hsum).parts_pos hm; omega)]
      decide
    · by_cases ham : a ≤ S.length
      · obtain ⟨p, hp⟩ : ∃ p, a = 2 * p + 2 := ⟨(a - 2) / 2, by obtain ⟨r, hr⟩ := hae; omega⟩
        subst hp
        rw [count_succ_partitionOfCols hpos hsort hsum (2 * p + 1),
          show 2 * p + 1 + 1 = 2 * p + 2 by omega]
        rcases eq_or_lt_of_le ham with hlast | hlt
        · rw [hlast, List.getD_eq_default _ _ le_rfl, Nat.sub_zero,
            show 2 * p + 1 = S.length - 1 by omega,
            List.getD_eq_getElem _ _ (by omega)]
          obtain ⟨q, hq⟩ := hodd _ (List.getElem_mem (by omega : S.length - 1 < S.length))
          omega
        · have := hgap4 p hlt
          omega
      · rw [partitionOfCols_count_eq_zero_of_gt hpos hsort hsum (by omega)]
        decide
  refine ⟨⟨hodd_mult, hno_gaps, hne2⟩, ?_⟩
  rw [hasOnlyOddCols_iff_conjugate_parts_odd, partitionOfCols_conjugate]
  intro a ha
  rw [ofList_parts_of_pos _ hpos] at ha
  exact hodd a (Multiset.mem_coe.mp ha)

/-- Column-list criterion for `IsRigidSpecialTypeD`. -/
theorem partitionOfCols_isRigidSpecialTypeD {n : ℕ} {S : List ℕ} (hgt : S.Pairwise (· > ·))
    (hpos : ∀ x ∈ S, 0 < x) (hev : ∀ x ∈ S, Even x)
    (hgap4 : ∀ p : ℕ, 2 * p + 1 ≤ S.length → 4 ≤ S.getD (2 * p) 0 - S.getD (2 * p + 1) 0)
    (hsum : S.sum = 2 * n) :
    IsRigidSpecialTypeD (partitionOfCols S hsum) := by
  have hsort : S.SortedGE := sortedGE_of_pairwise_gt hgt
  have hev_mult : (partitionOfCols S hsum).IsEvenPartEvenMult := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [Nat.Partition.count_parts_zero]; exact Even.zero
    · rcases le_or_gt k S.length with hkm | hkm
      · rcases k with _ | j
        · omega
        · rw [count_succ_partitionOfCols hpos hsort hsum j]
          have hj_ev : Even (S.getD j 0) := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact hev _ (List.getElem_mem _)
          rcases lt_or_ge (j + 1) S.length with h1 | h1
          · have hj1_ev : Even (S.getD (j + 1) 0) := by
              rw [List.getD_eq_getElem _ _ h1]
              exact hev _ (List.getElem_mem _)
            obtain ⟨u, hu⟩ := hj_ev
            obtain ⟨v, hv⟩ := hj1_ev
            exact Nat.even_iff.mpr (by omega)
          · rw [List.getD_eq_default _ _ h1, Nat.sub_zero]
            exact hj_ev
      · rw [partitionOfCols_count_eq_zero_of_gt hpos hsort hsum hkm]
        exact Even.zero
  have hsp : (partitionOfCols S hsum).IsSpecialTypeD := by
    rw [isSpecialTypeD_def]
    refine ⟨hev_mult, fun k hk ↦ ?_⟩
    have hnot : k ∉ (partitionOfCols S hsum).conjugate.parts := fun hm ↦ by
      rw [partitionOfCols_conjugate, ofList_parts_of_pos _ hpos] at hm
      exact (Nat.not_even_iff_odd.mpr hk) (hev k (Multiset.mem_coe.mp hm))
    rw [Multiset.count_eq_zero.mpr hnot]
    exact Even.zero
  have hno_gaps := partitionOfCols_no_gaps hpos hgt hsum
  have hne2 : ∀ a, Odd a → (partitionOfCols S hsum).parts.count a ≠ 2 := by
    intro a hao
    by_cases ham : a ≤ S.length
    · obtain ⟨p, hp⟩ : ∃ p, a = 2 * p + 1 := ⟨(a - 1) / 2, by obtain ⟨r, hr⟩ := hao; omega⟩
      subst hp
      rw [count_succ_partitionOfCols hpos hsort hsum (2 * p)]
      have := hgap4 p ham
      omega
    · rw [partitionOfCols_count_eq_zero_of_gt hpos hsort hsum (by omega)]
      decide
  exact ⟨⟨hev_mult, hno_gaps, hne2⟩, hsp⟩

/-! ### 3. Forward column-list properties for classical rigid and rigid special partitions -/

/-- Every integer `1 ≤ a ≤ μ₁` occurs as a part of `μ` when `μ` has no gaps. -/
theorem mem_parts_of_no_gaps {n : ℕ} {μ : n.Partition}
    (hgap : ∀ i : ℕ,
      (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) :
    ∀ a : ℕ, 1 ≤ a → a ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 → a ∈ μ.parts := by
  set l := μ.parts.sort (· ≥ ·)
  intro a ha1 hale
  have hex : ∃ i, l.getD i 0 ≤ a := ⟨l.length, by rw [List.getD_eq_default _ _ le_rfl]; omega⟩
  classical
  let i := Nat.find hex
  have hi_le : l.getD i 0 ≤ a := Nat.find_spec hex
  have heq : l.getD i 0 = a := by
    by_cases hi0 : i = 0
    · have hi_le' : l.getD 0 0 ≤ a := by simpa [hi0] using hi_le
      have h0 : l.getD i 0 = l.getD 0 0 := by rw [hi0]
      omega
    · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
      have hprev : a < l.getD (i - 1) 0 := not_le.mp (Nat.find_min hex (by omega))
      have hs := hgap (i - 1)
      rw [Nat.sub_add_cancel hipos] at hs
      omega
  have hleni : i < l.length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (not_lt.mp hge)] at heq
    omega
  rw [← heq, List.getD_eq_getElem _ _ hleni]
  exact (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hleni)

/-- When `μ` has no gaps, its sorted column lengths `μ.conjugate.parts.sort (· ≥ ·)` are strictly
decreasing (`Pairwise (· > ·)`). -/
theorem no_gaps_conj_pairwise_gt {n : ℕ} {μ : n.Partition}
    (hgap : ∀ i : ℕ,
      (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) :
    (μ.conjugate.parts.sort (· ≥ ·)).Pairwise (· > ·) := by
  have hmem := mem_parts_of_no_gaps hgap
  apply pairwise_gt_of_succ_lt
  intro i hi
  have hi' : i + 1 ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 := by
    rw [← conjugate_sort_length_eq_head]
    exact hi.le
  have hrec := conjRowLen_eq_count_add_succ μ i
  have hpos_cnt : 0 < μ.parts.count (i + 1) :=
    Multiset.count_pos.mpr (hmem (i + 1) (by omega) hi')
  rw [conjRowLen_def, conjRowLen_def, List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ hi] at hrec
  omega

/-- Column-list properties of a rigid special type-$B_n$ partition. -/
theorem rigidSpecialB_col_props {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsRigidSpecialTypeB) :
    let S := ν.conjugate.parts.sort (· ≥ ·)
    S.Pairwise (· > ·) ∧ (∀ x ∈ S, Odd x) ∧ Odd S.length ∧
      (∀ p : ℕ, 2 * p + 1 < S.length → 4 ≤ S.getD (2 * p) 0 - S.getD (2 * p + 1) 0) := by
  obtain ⟨hm_odd, _, hblk⟩ := (isRigidSpecialTypeB_iff ν).mp hν
  set S := ν.conjugate.parts.sort (· ≥ ·)
  have hodd_cols : ∀ x ∈ S, Odd x := fun x hx ↦
    (hasOnlyOddCols_iff_conjugate_parts_odd ν).mp (isRigidSpecialTypeB_hasOnlyOddCols hν) x
      ((Multiset.mem_sort (· ≥ ·)).mp hx)
  have hlen : S.length = (ν.parts.sort (· ≥ ·)).getD 0 0 := conjugate_sort_length_eq_head ν
  have hgt : S.Pairwise (· > ·) := no_gaps_conj_pairwise_gt hν.1.2.1
  refine ⟨hgt, hodd_cols, by rwa [hlen], fun p hp ↦ ?_⟩
  have h4 := (hblk (2 * p + 1) (by omega) (by rw [← hlen]; exact hp)).2.2 ⟨p, by omega⟩
  have hrec := conjRowLen_eq_count_add_succ ν (2 * p)
  change (ν.conjugate.parts.sort (· ≥ ·)).getD (2 * p) 0 =
    ν.parts.count (2 * p + 1) + (ν.conjugate.parts.sort (· ≥ ·)).getD (2 * p + 1) 0 at hrec
  change 4 ≤ (ν.conjugate.parts.sort (· ≥ ·)).getD (2 * p) 0 -
    (ν.conjugate.parts.sort (· ≥ ·)).getD (2 * p + 1) 0
  omega

/-- Column-list properties of a rigid special type-$C_n$ partition. -/
theorem rigidSpecialC_col_props {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRigidSpecialTypeC) :
    let S := μ.conjugate.parts.sort (· ≥ ·)
    S.Pairwise (· > ·) ∧ (∀ x ∈ S, 0 < x) ∧ (∀ x ∈ S, Even x) ∧
      (∀ p : ℕ, 2 * p + 2 ≤ S.length → 4 ≤ S.getD (2 * p + 1) 0 - S.getD (2 * p + 2) 0) := by
  have hblk := (isRigidSpecialTypeC_iff μ).mp hμ
  set S := μ.conjugate.parts.sort (· ≥ ·)
  have hev_cols : ∀ x ∈ S, Even x := fun x hx ↦
    (hasOnlyEvenCols_iff_conjugate_parts_even μ).mp (isRigidSpecialTypeC_hasOnlyEvenCols hμ) x
      ((Multiset.mem_sort (· ≥ ·)).mp hx)
  have hpos_cols : ∀ x ∈ S, 0 < x := fun x hx ↦
    μ.conjugate.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
  have hlen : S.length = (μ.parts.sort (· ≥ ·)).getD 0 0 := conjugate_sort_length_eq_head μ
  have hgt : S.Pairwise (· > ·) := no_gaps_conj_pairwise_gt hμ.1.2.1
  refine ⟨hgt, hpos_cols, hev_cols, fun p hp ↦ ?_⟩
  have h4 := (hblk (2 * p + 2) (by omega) (by rw [← hlen]; exact hp)).2.2 ⟨p + 1, by omega⟩
  have hrec := conjRowLen_eq_count_add_succ μ (2 * p + 1)
  rw [show 2 * p + 1 + 1 = 2 * p + 2 by omega] at hrec
  change (μ.conjugate.parts.sort (· ≥ ·)).getD (2 * p + 1) 0 =
    μ.parts.count (2 * p + 2) + (μ.conjugate.parts.sort (· ≥ ·)).getD (2 * p + 2) 0 at hrec
  change 4 ≤ (μ.conjugate.parts.sort (· ≥ ·)).getD (2 * p + 1) 0 -
    (μ.conjugate.parts.sort (· ≥ ·)).getD (2 * p + 2) 0
  omega

/-- Column-list properties of a rigid type-$C_n$ partition with only odd columns. -/
theorem rigidTypeC_oddCols_col_props {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRigidTypeC) (hodd : HasOnlyOddCols μ) :
    let S := μ.conjugate.parts.sort (· ≥ ·)
    S.Pairwise (· > ·) ∧ (∀ x ∈ S, Odd x) ∧ Even S.length ∧
      (∀ p : ℕ, 2 * p + 2 < S.length → 4 ≤ S.getD (2 * p + 1) 0 - S.getD (2 * p + 2) 0) := by
  set S := μ.conjugate.parts.sort (· ≥ ·)
  have hodd_cols : ∀ x ∈ S, Odd x := fun x hx ↦
    (hasOnlyOddCols_iff_conjugate_parts_odd μ).mp hodd x ((Multiset.mem_sort (· ≥ ·)).mp hx)
  have hsum : S.sum = 2 * n := μ.conjugate.sum_sort_parts
  have hlen_ev : Even S.length := by
    have hm := list_sum_mod_two_of_odd hodd_cols
    rw [hsum] at hm
    exact Nat.even_iff.mpr (by omega)
  have hgt : S.Pairwise (· > ·) := no_gaps_conj_pairwise_gt hμ.2.1
  refine ⟨hgt, hodd_cols, hlen_ev, fun p hp ↦ ?_⟩
  have hrec := conjRowLen_eq_count_add_succ μ (2 * p + 1)
  rw [show 2 * p + 1 + 1 = 2 * p + 2 by omega] at hrec
  change (μ.conjugate.parts.sort (· ≥ ·)).getD (2 * p + 1) 0 =
    μ.parts.count (2 * p + 2) + (μ.conjugate.parts.sort (· ≥ ·)).getD (2 * p + 2) 0 at hrec
  have h1 : Odd (S.getD (2 * p + 1) 0) := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hodd_cols _ (List.getElem_mem _)
  have h2 : Odd (S.getD (2 * p + 2) 0) := by
    rw [List.getD_eq_getElem _ _ hp]
    exact hodd_cols _ (List.getElem_mem _)
  have hlt := pairwise_gt_getD_lt hgt (by omega : 2 * p + 1 < 2 * p + 2) hp
  have hne2 : μ.parts.count (2 * p + 2) ≠ 2 := hμ.2.2 (2 * p + 2) ⟨p + 1, by omega⟩
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  change 4 ≤ S.getD (2 * p + 1) 0 - S.getD (2 * p + 2) 0
  dsimp only [S] at hu hv hlt ⊢
  omega

/-- Column-list properties of a rigid special type-$D_n$ partition. -/
theorem rigidSpecialD_col_props {n : ℕ} {μ : (2 * n).Partition}
    (hμ : IsRigidSpecialTypeD μ) :
    let S := μ.conjugate.parts.sort (· ≥ ·)
    S.Pairwise (· > ·) ∧ (∀ x ∈ S, 0 < x) ∧ (∀ x ∈ S, Even x) ∧
      (∀ p : ℕ, 2 * p + 1 ≤ S.length → 4 ≤ S.getD (2 * p) 0 - S.getD (2 * p + 1) 0) := by
  set S := μ.conjugate.parts.sort (· ≥ ·)
  have hev_cols : ∀ x ∈ S, Even x := fun x hx ↦
    (hasOnlyEvenCols_iff_conjugate_parts_even μ).mp (isRigidSpecialTypeD_hasOnlyEvenCols hμ) x
      ((Multiset.mem_sort (· ≥ ·)).mp hx)
  have hpos_cols : ∀ x ∈ S, 0 < x := fun x hx ↦
    μ.conjugate.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
  have hgt : S.Pairwise (· > ·) := no_gaps_conj_pairwise_gt hμ.1.2.1
  refine ⟨hgt, hpos_cols, hev_cols, fun p hp ↦ ?_⟩
  have hrec := conjRowLen_eq_count_add_succ μ (2 * p)
  change (μ.conjugate.parts.sort (· ≥ ·)).getD (2 * p) 0 =
    μ.parts.count (2 * p + 1) + (μ.conjugate.parts.sort (· ≥ ·)).getD (2 * p + 1) 0 at hrec
  have h1 : Even (S.getD (2 * p) 0) := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hev_cols _ (List.getElem_mem _)
  have h2 : Even (S.getD (2 * p + 1) 0) := by
    rcases lt_or_eq_of_le hp with hlt | heq
    · rw [List.getD_eq_getElem _ _ hlt]
      exact hev_cols _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]
      exact Even.zero
  have hpos_diff : 1 ≤ S.getD (2 * p) 0 - S.getD (2 * p + 1) 0 := by
    rcases lt_or_eq_of_le hp with hlt | heq
    · have := pairwise_gt_getD_lt hgt (show 2 * p < 2 * p + 1 by omega) hlt
      omega
    · rw [List.getD_eq_default _ _ heq.ge, List.getD_eq_getElem _ _ (by omega)]
      have := hpos_cols _ (List.getElem_mem (by omega : 2 * p < S.length))
      omega
  have hne2 : μ.parts.count (2 * p + 1) ≠ 2 := hμ.1.2.2 (2 * p + 1) ⟨p, by omega⟩
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  change 4 ≤ S.getD (2 * p) 0 - S.getD (2 * p + 1) 0
  dsimp only [S] at hu hv hpos_diff ⊢
  omega

end Papers.arxiv_1708_07084
