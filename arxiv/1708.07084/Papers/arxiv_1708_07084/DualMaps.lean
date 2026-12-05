module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Shou, "Symbol Invariant of Partition
   and the Construction", arXiv:1708.07084, https://arxiv.org/abs/1708.07084. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   the package README.md.
-/

public import Papers.arxiv_1708_07084.ColumnShifts

/-!
# The Bijection $X_S$ and Springer Duality

This module constructs the symbol-preserving bijection $X_S$ between rigid special partitions of
types $B_n$ and $C_n$ (Section 4.1 of `arXiv:1708.07084v2`), establishes its part-multiplicity
formula and symbol-invariance theorems, and identifies $X_S$ and $X_S^{-1}$ with `springerDualInv`
and `springerDual`.

## Main declarations

- **Forward and inverse maps $X_S$ / $X_S^{-1}$**:
  `Papers.arxiv_1708_07084.xsCols_props`, `Papers.arxiv_1708_07084.mapXS`,
  `Papers.arxiv_1708_07084.mapXS_isRigidSpecialTypeC`,
  `Papers.arxiv_1708_07084.conjRowLen_mapXS`, `Papers.arxiv_1708_07084.mapXS_congr`,
  `Papers.arxiv_1708_07084.xsInvCols_props`, `Papers.arxiv_1708_07084.mapXSInv`,
  `Papers.arxiv_1708_07084.mapXSInv_isRigidSpecialTypeB`,
  `Papers.arxiv_1708_07084.conjRowLen_mapXSInv`, `Papers.arxiv_1708_07084.mapXSInv_congr`.
- **Bijection, multiplicities, and symbol invariance**:
  `Papers.arxiv_1708_07084.mapXS_leftInverse`, `Papers.arxiv_1708_07084.mapXS_rightInverse`,
  `Papers.arxiv_1708_07084.equivXS`, `Papers.arxiv_1708_07084.mapXS_count`,
  `Papers.arxiv_1708_07084.symbolEquiv_mapXS`,
  `Papers.arxiv_1708_07084.symbolEquiv_mapXSInv`.
- **Identification with Springer duality**:
  `Papers.arxiv_1708_07084.mapXS_eq_springerDualInv`,
  `Papers.arxiv_1708_07084.mapXSInv_eq_springerDual`.

## Source correspondence

- `main.tex` (Bao Shou, *Symbol Invariant of Partition and the
  Construction*, `arXiv:1708.07084v2`, CC0 1.0):
  - Section 4.1 (Eq. (4.7), lines 1535–1540): bijection $X_S$ between rigid special type-$B_n$
    partitions and rigid special type-$C_n$ partitions, and identification with $p_C$ collapse and
    $p^B$ expansion (Springer duality).

## Formalization notes

See `README.md` (`## Formalization Notes`) for minor exponent typos in the displayed formula for
$X_S$ (`main.tex:1536–1539`).
-/

@[expose] public section

namespace Papers.arxiv_1708_07084

open Nat.Partition

/-! ### 1. Forward map $X_S$ (`IsRigidSpecialTypeB` to `IsRigidSpecialTypeC`) -/

/-- Column-list properties of `mapXS`. -/
theorem xsCols_props {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidSpecialTypeB) :
    let S := ν.conjugate.parts.sort (· ≥ ·)
    let T := (S.mapIdx xsColFn).filter (0 < ·)
    T.Pairwise (· > ·) ∧ (∀ x ∈ T, 0 < x) ∧ (∀ x ∈ T, Even x) ∧ T.sum = 2 * n ∧
      (∀ p : ℕ, 2 * p + 2 ≤ T.length → 4 ≤ T.getD (2 * p + 1) 0 - T.getD (2 * p + 2) 0) := by
  obtain ⟨hgt, hodd, hlen_odd, hgap4⟩ := rigidSpecialB_col_props hν
  set S := ν.conjugate.parts.sort (· ≥ ·)
  set T := (S.mapIdx xsColFn).filter (0 < ·)
  have hposS : ∀ x ∈ S, 0 < x := fun x hx ↦ (hodd x hx).pos
  have hS_sum : S.sum = 2 * n + 1 := ν.conjugate.sum_sort_parts
  have hM_gt : (S.mapIdx xsColFn).Pairwise (· > ·) := xsColFn_pairwise_gt hgt hgap4
  have hT_gt : T.Pairwise (· > ·) := hM_gt.filter _
  have hT_pos : ∀ x ∈ T, 0 < x := fun x hx ↦ by
    simpa [T, List.mem_filter] using (List.mem_filter.mp hx).2
  have hT_ev : ∀ x ∈ T, Even x := fun x hx ↦ by
    have hm : x ∈ S.mapIdx xsColFn := (List.mem_filter.mp hx).1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have hiS : i < S.length := by simpa only [List.length_mapIdx] using hi
    simp only [List.getElem_mapIdx]
    obtain ⟨k, hk⟩ := hodd S[i] (List.getElem_mem hiS)
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [xsColFn_even h]; exact Nat.even_iff.mpr (by omega)
    · rw [xsColFn_odd h]; exact Nat.even_iff.mpr (by omega)
  have hT_sum : T.sum = 2 * n := by
    have h1 := sum_mapIdx_xsColFn hposS
    have h2 : S.length % 2 = 1 := Nat.odd_iff.mp hlen_odd
    rw [hS_sum, ite_eq_left h2] at h1
    have h3 := sum_filter_pos_eq_sum (S.mapIdx xsColFn)
    change T.sum = (S.mapIdx xsColFn).sum at h3
    omega
  refine ⟨hT_gt, hT_pos, hT_ev, hT_sum, fun p hp ↦ ?_⟩
  have hlen_le : T.length ≤ S.length := by
    have h1 := List.length_filter_le (fun x ↦ decide (0 < x)) (S.mapIdx xsColFn)
    simpa only [List.length_mapIdx] using h1
  have hlt_S : 2 * p + 2 < S.length := by
    change 2 * p + 2 ≤ T.length at hp
    obtain ⟨k, hk⟩ := hlen_odd
    omega
  have hg1 := getD_filter_pos_of_pairwise_gt hM_gt (2 * p + 1)
  have hg2 := getD_filter_pos_of_pairwise_gt hM_gt (2 * p + 2)
  change T.getD (2 * p + 1) 0 = (S.mapIdx xsColFn).getD (2 * p + 1) 0 at hg1
  change T.getD (2 * p + 2) 0 = (S.mapIdx xsColFn).getD (2 * p + 2) 0 at hg2
  rw [hg1, hg2, getD_mapIdx_xsColFn (by omega), getD_mapIdx_xsColFn hlt_S,
    xsColFn_odd (by omega), xsColFn_even (by omega)]
  have hlt := pairwise_gt_getD_lt hgt (by omega : 2 * p + 1 < 2 * p + 2) hlt_S
  rw [List.getD_eq_getElem S 0 hlt_S, List.getD_eq_getElem S 0 (by omega)] at hlt
  obtain ⟨u, hu⟩ := hodd S[2 * p + 1] (List.getElem_mem _)
  obtain ⟨v, hv⟩ := hodd S[2 * p + 2] (List.getElem_mem _)
  omega

/-- Forward bijection $X_S$: maps a rigid special type-$B_n$ partition `ν` to a rigid special
type-$C_n$ partition by alternating `-1, +1` column-length shifts. -/
def mapXS {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidSpecialTypeB) :
    (2 * n).Partition :=
  partitionOfCols _ (xsCols_props hν).2.2.2.1

/-- `mapXS hν` is rigid special of type $C_n$. -/
theorem mapXS_isRigidSpecialTypeC {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsRigidSpecialTypeB) : (mapXS hν).IsRigidSpecialTypeC := by
  have hd := xsCols_props hν
  exact partitionOfCols_isRigidSpecialTypeC hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.2 hd.2.2.2.1

/-- Transposed row lengths of `mapXS hν` equal `(S.mapIdx xsColFn).getD j 0`. -/
theorem conjRowLen_mapXS {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidSpecialTypeB)
    (j : ℕ) :
    conjRowLen (mapXS hν) j = ((ν.conjugate.parts.sort (· ≥ ·)).mapIdx xsColFn).getD j 0 := by
  have hd := xsCols_props hν
  obtain ⟨hgt, _, _, hgap4⟩ := rigidSpecialB_col_props hν
  rw [mapXS, conjRowLen_partitionOfCols hd.2.1 (sortedGE_of_pairwise_gt hd.1)]
  exact getD_filter_pos_of_pairwise_gt (xsColFn_pairwise_gt hgt hgap4) j

/-- Proof-irrelevance congruence for `mapXS`. -/
theorem mapXS_congr {n : ℕ} {ν₁ ν₂ : (2 * n + 1).Partition} (heq : ν₁ = ν₂)
    (h1 : ν₁.IsRigidSpecialTypeB) (h2 : ν₂.IsRigidSpecialTypeB) :
    mapXS h1 = mapXS h2 := by
  subst heq
  rfl

/-! ### 2. Inverse map $X_S^{-1}$ (`IsRigidSpecialTypeC` to `IsRigidSpecialTypeB`) -/

/-- Column-list properties of `mapXSInv`. -/
theorem xsInvCols_props {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidSpecialTypeC) :
    let S := μ.conjugate.parts.sort (· ≥ ·)
    let P := if S.length % 2 = 0 then S ++ [0] else S
    let T := P.mapIdx xsInvColFn
    T.Pairwise (· > ·) ∧ (∀ x ∈ T, Odd x) ∧ T.sum = 2 * n + 1 ∧
      (∀ p : ℕ, 2 * p + 1 < T.length → 4 ≤ T.getD (2 * p) 0 - T.getD (2 * p + 1) 0) := by
  obtain ⟨hgt, hpos, hev, hgap4⟩ := rigidSpecialC_col_props hμ
  set S := μ.conjugate.parts.sort (· ≥ ·)
  set P := if S.length % 2 = 0 then S ++ [0] else S
  set T := P.mapIdx xsInvColFn
  have hS_sum : S.sum = 2 * n := μ.conjugate.sum_sort_parts
  have hP_len_odd : P.length % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · have hP : P = S ++ [0] := ite_eq_left hs
      rw [hP, List.length_append, List.length_singleton]
      omega
    · have hP : P = S := ite_eq_right (by omega)
      rw [hP]
      omega
  have hP_gt : P.Pairwise (· > ·) := by
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · have hP : P = S ++ [0] := ite_eq_left hs
      rw [hP, List.pairwise_append]
      exact ⟨hgt, List.pairwise_singleton _ _, fun a ha b hb ↦ by
        rw [List.mem_singleton.mp hb]; exact hpos a ha⟩
    · have hP : P = S := ite_eq_right (by omega)
      rwa [hP]
  have hP_gap4 : ∀ p : ℕ, 2 * p + 2 < P.length →
      4 ≤ P.getD (2 * p + 1) 0 - P.getD (2 * p + 2) 0 := by
    intro p hp
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · have hP : P = S ++ [0] := ite_eq_left hs
      rw [hP] at hp ⊢
      have hp_le : 2 * p + 2 ≤ S.length := by
        rw [List.length_append, List.length_singleton] at hp; omega
      have hg1 : (S ++ [0]).getD (2 * p + 1) 0 = S.getD (2 * p + 1) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem S 0 (by omega),
          List.getElem_append_left (by omega)]
      have hg2 : (S ++ [0]).getD (2 * p + 2) 0 = S.getD (2 * p + 2) 0 := by
        rcases lt_or_eq_of_le hp_le with hlt | heq
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem S 0 hlt,
            List.getElem_append_left hlt]
        · rw [List.getD_eq_getElem (S ++ [0]) 0 (by simp; omega),
            List.getD_eq_default S 0 heq.ge, List.getElem_append_right (by omega)]
          have hlen_sub : 2 * p + 2 - S.length = 0 := by omega
          simp [hlen_sub]
      rw [hg1, hg2]
      exact hgap4 p hp_le
    · have hP : P = S := ite_eq_right (by omega)
      rw [hP] at hp ⊢
      exact hgap4 p hp.le
  have hT_gt : T.Pairwise (· > ·) := xsInvColFn_pairwise_gt hP_gt hP_gap4
  have hP_ev : ∀ i : ℕ, Even (P.getD i 0) := by
    intro i
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · have hP : P = S ++ [0] := ite_eq_left hs
      rw [hP]
      rcases lt_or_ge i S.length with hlt | hge
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt]
        exact hev _ (List.getElem_mem hlt)
      · rcases eq_or_lt_of_le hge with rfl | hgt_i
        · rw [List.getD_eq_getElem (S ++ [0]) 0 (by simp), List.getElem_append_right le_rfl]
          simp [Even.zero]
        · rw [List.getD_eq_default (S ++ [0]) 0 (by simp; omega)]
          exact Even.zero
    · have hP : P = S := ite_eq_right (by omega)
      rw [hP]
      rcases lt_or_ge i S.length with hlt | hge
      · rw [List.getD_eq_getElem S 0 hlt]; exact hev _ (List.getElem_mem hlt)
      · rw [List.getD_eq_default S 0 hge]; exact Even.zero
  have hP_odd_pos : ∀ i : ℕ, i < P.length → i % 2 = 1 → 1 ≤ P.getD i 0 := by
    intro i hi hodd_i
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · have hP : P = S ++ [0] := ite_eq_left hs
      rw [hP] at hi ⊢
      rcases lt_or_ge i S.length with hlt | hge
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt]
        exact hpos _ (List.getElem_mem hlt)
      · rw [List.length_append, List.length_singleton] at hi
        omega
    · have hP : P = S := ite_eq_right (by omega)
      rw [hP] at hi ⊢
      rw [List.getD_eq_getElem S 0 hi]
      exact hpos _ (List.getElem_mem hi)
  have hT_odd : ∀ x ∈ T, Odd x := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hiP : i < P.length := by simpa only [T, List.length_mapIdx] using hi
    simp only [T, List.getElem_mapIdx]
    obtain ⟨k, hk⟩ := hP_ev i
    rw [List.getD_eq_getElem P 0 hiP] at hk
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [xsInvColFn_even h]; exact Nat.odd_iff.mpr (by omega)
    · have hi_pos := hP_odd_pos i hiP h
      rw [List.getD_eq_getElem P 0 hiP] at hi_pos
      rw [xsInvColFn_odd h]
      exact Nat.odd_iff.mpr (by omega)
  have hP_sum : P.sum = 2 * n := by
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · rw [show P = S ++ [0] from ite_eq_left hs, List.sum_append, List.sum_singleton,
        Nat.add_zero, hS_sum]
    · rw [show P = S from ite_eq_right (by omega), hS_sum]
  have hT_sum : T.sum = 2 * n + 1 := by
    have hpar : ∀ (i : ℕ) (hi : i < P.length), i % 2 = 1 → 1 ≤ P[i]'hi := fun i hi hodd_i ↦ by
      have hp' := hP_odd_pos i hi hodd_i
      rwa [List.getD_eq_getElem P 0 hi] at hp'
    have h1 := sum_mapIdx_xsInvColFn hpar
    rw [hP_sum, ite_eq_left hP_len_odd] at h1
    change (T.sum : ℤ) = (2 * n : ℕ) + 1 at h1
    omega
  refine ⟨hT_gt, hT_odd, hT_sum, fun p hp ↦ ?_⟩
  have hlenT : T.length = P.length := by simp [T]
  rw [hlenT] at hp
  change 4 ≤ (P.mapIdx xsInvColFn).getD (2 * p) 0 - (P.mapIdx xsInvColFn).getD (2 * p + 1) 0
  rw [getD_mapIdx_xsInvColFn (by omega), getD_mapIdx_xsInvColFn hp,
    xsInvColFn_even (by omega), xsInvColFn_odd (by omega)]
  have hlt := pairwise_gt_getD_lt hP_gt (show 2 * p < 2 * p + 1 by omega) hp
  obtain ⟨u, hu⟩ := hP_ev (2 * p)
  obtain ⟨v, hv⟩ := hP_ev (2 * p + 1)
  have hpos_odd := hP_odd_pos (2 * p + 1) hp (by omega)
  rw [List.getD_eq_getElem P 0 (n := 2 * p) (by omega)] at hu hlt
  rw [List.getD_eq_getElem P 0 (n := 2 * p + 1) hp] at hv hlt hpos_odd
  omega

/-- Inverse bijection $X_S^{-1}$: maps a rigid special type-$C_n$ partition `μ` to a rigid
special type-$B_n$ partition by alternating `+1, -1` column-length shifts (after padding `[0]` if
`μ₁` is even). -/
def mapXSInv {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidSpecialTypeC) :
    (2 * n + 1).Partition :=
  partitionOfCols _ (xsInvCols_props hμ).2.2.1

/-- `mapXSInv hμ` is rigid special of type $B_n$. -/
theorem mapXSInv_isRigidSpecialTypeB {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRigidSpecialTypeC) : (mapXSInv hμ).IsRigidSpecialTypeB := by
  have hd := xsInvCols_props hμ
  exact partitionOfCols_isRigidSpecialTypeB hd.1 hd.2.1 hd.2.2.2 hd.2.2.1

/-- Transposed row lengths of `mapXSInv hμ`. -/
theorem conjRowLen_mapXSInv {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidSpecialTypeC)
    (j : ℕ) :
    conjRowLen (mapXSInv hμ) j =
      (let S := μ.conjugate.parts.sort (· ≥ ·)
       let P := if S.length % 2 = 0 then S ++ [0] else S
       (P.mapIdx xsInvColFn).getD j 0) := by
  have hd := xsInvCols_props hμ
  have hpos : ∀ x ∈ ((let S := μ.conjugate.parts.sort (· ≥ ·)
      let P := if S.length % 2 = 0 then S ++ [0] else S
      P.mapIdx xsInvColFn)), 0 < x := fun x hx ↦ (hd.2.1 x hx).pos
  rw [mapXSInv, conjRowLen_partitionOfCols hpos (sortedGE_of_pairwise_gt hd.1)]

/-- Proof-irrelevance congruence for `mapXSInv`. -/
theorem mapXSInv_congr {n : ℕ} {μ₁ μ₂ : (2 * n).Partition} (heq : μ₁ = μ₂)
    (h1 : μ₁.IsRigidSpecialTypeC) (h2 : μ₂.IsRigidSpecialTypeC) :
    mapXSInv h1 = mapXSInv h2 := by
  subst heq
  rfl

/-! ### 3. Bijection $X_S$, part multiplicities, and symbol invariance -/

/-- Left inverse: `mapXSInv (mapXS_isRigidSpecialTypeC hν) = ν`. -/
theorem mapXS_leftInverse {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidSpecialTypeB) :
    mapXSInv (mapXS_isRigidSpecialTypeC hν) = ν := by
  apply partition_eq_of_conjRowLen_eq
  intro j
  have hμ := mapXS_isRigidSpecialTypeC hν
  obtain ⟨hgt, hodd, hlen_odd, hgap4⟩ := rigidSpecialB_col_props hν
  set S := ν.conjugate.parts.sort (· ≥ ·)
  have hd := xsCols_props hν
  have hS'_sort :
      (mapXS hν).conjugate.parts.sort (· ≥ ·) = (S.mapIdx xsColFn).filter (0 < ·) := by
    rw [mapXS, partitionOfCols_conjugate]
    exact sort_ofList_of_sortedGE_pos _ hd.2.1 (sortedGE_of_pairwise_gt hd.1) hd.2.2.2.1
  have hP_eq :
      (let S' := (mapXS hν).conjugate.parts.sort (· ≥ ·)
       if S'.length % 2 = 0 then S' ++ [0] else S') = S.mapIdx xsColFn := by
    rw [hS'_sort]
    rcases filter_pos_of_pairwise_gt (xsColFn_pairwise_gt hgt hgap4) with
        h1 | ⟨pr, hpr_eq, hpr_pos⟩
    · rw [h1]
      have hlen : (S.mapIdx xsColFn).length % 2 = 1 := by
        rw [List.length_mapIdx]
        exact Nat.odd_iff.mp hlen_odd
      rw [ite_eq_right (by omega)]
    · rw [hpr_eq, filter_pos_prefix_eq hpr_pos]
      have hlen_m : (S.mapIdx xsColFn).length % 2 = 1 := by
        rw [List.length_mapIdx]
        exact Nat.odd_iff.mp hlen_odd
      have hlen_pr : pr.length % 2 = 0 := by
        have hlen_eq := congrArg List.length hpr_eq
        simp only [List.length_append, List.length_singleton] at hlen_eq
        omega
      rw [ite_eq_left hlen_pr, ← hpr_eq]
  have hmap_back : (S.mapIdx xsColFn).mapIdx xsInvColFn = S := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_mapIdx]
    have hpos_i : 1 ≤ S[i]'hi2 := (hodd S[i] (List.getElem_mem hi2)).pos
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [xsColFn_even h, xsInvColFn_even h]; omega
    · rw [xsColFn_odd h, xsInvColFn_odd h]; omega
  rw [conjRowLen_mapXSInv hμ j]
  dsimp only
  rw [hP_eq, hmap_back, conjRowLen_def]

/-- Right inverse: `mapXS (mapXSInv_isRigidSpecialTypeB hμ) = μ`. -/
theorem mapXS_rightInverse {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidSpecialTypeC) :
    mapXS (mapXSInv_isRigidSpecialTypeB hμ) = μ := by
  apply partition_eq_of_conjRowLen_eq
  intro j
  have hν := mapXSInv_isRigidSpecialTypeB hμ
  obtain ⟨hgt, hpos, hev, hgap4⟩ := rigidSpecialC_col_props hμ
  set S := μ.conjugate.parts.sort (· ≥ ·)
  set P := if S.length % 2 = 0 then S ++ [0] else S
  have hd := xsInvCols_props hμ
  have hposT : ∀ x ∈ P.mapIdx xsInvColFn, 0 < x := fun x hx ↦ (hd.2.1 x hx).pos
  have hT_sort : (mapXSInv hμ).conjugate.parts.sort (· ≥ ·) = P.mapIdx xsInvColFn := by
    rw [mapXSInv, partitionOfCols_conjugate]
    exact sort_ofList_of_sortedGE_pos _ hposT (sortedGE_of_pairwise_gt hd.1) hd.2.2.1
  have hmap_back : (P.mapIdx xsInvColFn).mapIdx xsColFn = P := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    have hiP : i < P.length := by simpa only [List.length_mapIdx] using hi2
    simp only [List.getElem_mapIdx]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [xsInvColFn_even h, xsColFn_even h]; omega
    · have hi_pos : 1 ≤ P.getD i 0 := by
        rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
        · have hP : P = S ++ [0] := ite_eq_left hs
          rw [hP] at hiP ⊢
          rcases lt_or_ge i S.length with hlt | hge
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt]
            exact hpos _ (List.getElem_mem hlt)
          · rw [List.length_append, List.length_singleton] at hiP
            omega
        · have hP : P = S := ite_eq_right (by omega)
          rw [hP] at hiP ⊢
          rw [List.getD_eq_getElem S 0 hiP]
          exact hpos _ (List.getElem_mem hiP)
      rw [List.getD_eq_getElem P 0 hiP] at hi_pos
      rw [xsInvColFn_odd h, xsColFn_odd h]; omega
  have hfilt : P.filter (0 < ·) = S := by
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · rw [show P = S ++ [0] from ite_eq_left hs]
      exact filter_pos_prefix_eq hpos
    · rw [show P = S from ite_eq_right (by omega)]
      exact List.filter_eq_self.mpr (fun x hx ↦ decide_eq_true (hpos x hx))
  have hP_gt : P.Pairwise (· > ·) := by
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · rw [show P = S ++ [0] from ite_eq_left hs, List.pairwise_append]
      exact ⟨hgt, List.pairwise_singleton _ _, fun a ha b hb ↦ by
        rw [List.mem_singleton.mp hb]; exact hpos a ha⟩
    · rw [show P = S from ite_eq_right (by omega)]
      exact hgt
  rw [conjRowLen_mapXS hν j, hT_sort, hmap_back, ← getD_filter_pos_of_pairwise_gt hP_gt j,
    hfilt, conjRowLen_def]

/-- Bundled bijection $X_S$ between rigid special partitions of types $B_n$ and $C_n$. -/
def equivXS (n : ℕ) :
    {ν : (2 * n + 1).Partition // ν.IsRigidSpecialTypeB} ≃
      {μ : (2 * n).Partition // μ.IsRigidSpecialTypeC} where
  toFun ν := ⟨mapXS ν.2, mapXS_isRigidSpecialTypeC ν.2⟩
  invFun μ := ⟨mapXSInv μ.2, mapXSInv_isRigidSpecialTypeB μ.2⟩
  left_inv ν := Subtype.ext (mapXS_leftInverse ν.2)
  right_inv μ := Subtype.ext (mapXS_rightInverse μ.2)

@[simp]
theorem equivXS_apply {n : ℕ} (ν : {ν : (2 * n + 1).Partition // ν.IsRigidSpecialTypeB}) :
    (equivXS n ν).1 = mapXS ν.2 := rfl

@[simp]
theorem equivXS_symm_apply {n : ℕ} (μ : {μ : (2 * n).Partition // μ.IsRigidSpecialTypeC}) :
    ((equivXS n).symm μ).1 = mapXSInv μ.2 := rfl

/-- Exact multiplicity formula for `mapXS hν`: for odd part `k = 2 * p + 1` strictly below `m`,
multiplicity drops by `2`; for the largest part `m = ν₁`, multiplicity drops by `1`; for even
part `k = 2 * p + 2`, multiplicity increases by `2`. -/
theorem mapXS_count {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidSpecialTypeB) :
    let m := (ν.parts.sort (· ≥ ·)).getD 0 0
    (∀ p : ℕ, 2 * p + 1 < m → (mapXS hν).parts.count (2 * p + 1) = ν.parts.count (2 * p + 1) - 2) ∧
      (mapXS hν).parts.count m = ν.parts.count m - 1 ∧
      (∀ p : ℕ, 2 * p + 2 ≤ m →
        (mapXS hν).parts.count (2 * p + 2) = ν.parts.count (2 * p + 2) + 2) := by
  obtain ⟨hgt, hodd, hlen_odd, _⟩ := rigidSpecialB_col_props hν
  set S := ν.conjugate.parts.sort (· ≥ ·)
  have hm_eq : (ν.parts.sort (· ≥ ·)).getD 0 0 = S.length := (conjugate_sort_length_eq_head ν).symm
  have hrec : ∀ k : ℕ,
      (mapXS hν).parts.count (k + 1) = conjRowLen (mapXS hν) k - conjRowLen (mapXS hν) (k + 1) ∧
        ν.parts.count (k + 1) = conjRowLen ν k - conjRowLen ν (k + 1) := fun k ↦ by
    have h1 := conjRowLen_eq_count_add_succ (mapXS hν) k
    have h2 := conjRowLen_eq_count_add_succ ν k
    omega
  dsimp only
  rw [hm_eq]
  refine ⟨fun p hp ↦ ?_, ?_, fun p hp ↦ ?_⟩
  · have hm1 := hrec (2 * p)
    rw [conjRowLen_mapXS hν, conjRowLen_mapXS hν, conjRowLen_def, conjRowLen_def] at hm1
    have hp1 : 2 * p + 1 < S.length := hp
    have hp0 : 2 * p < S.length := by omega
    rw [getD_mapIdx_xsColFn (S := S) hp0, getD_mapIdx_xsColFn (S := S) hp1,
      List.getD_eq_getElem S 0 hp0, List.getD_eq_getElem S 0 hp1,
      xsColFn_even (by omega), xsColFn_odd (by omega)] at hm1
    have hlt := pairwise_gt_getD_lt hgt (show 2 * p < 2 * p + 1 by omega) hp1
    rw [List.getD_eq_getElem S 0 hp1, List.getD_eq_getElem S 0 hp0] at hlt
    omega
  · have hm_pos : 1 ≤ S.length := hlen_odd.pos
    have hm1 := hrec (S.length - 1)
    rw [Nat.sub_add_cancel hm_pos, conjRowLen_mapXS hν, conjRowLen_mapXS hν,
      conjRowLen_def, conjRowLen_def] at hm1
    have hlast_even : (S.length - 1) % 2 = 0 := by obtain ⟨k, hk⟩ := hlen_odd; omega
    rw [getD_mapIdx_xsColFn (S := S) (by omega), getD_mapIdx_xsColFn_ge (S := S) (by omega),
      List.getD_eq_getElem S 0 (by omega), List.getD_eq_default S 0 (by omega),
      xsColFn_even hlast_even] at hm1
    omega
  · have hlt_S : 2 * p + 2 < S.length := by obtain ⟨k, hk⟩ := hlen_odd; omega
    have hm1 := hrec (2 * p + 1)
    rw [show 2 * p + 1 + 1 = 2 * p + 2 by omega, conjRowLen_mapXS hν, conjRowLen_mapXS hν,
      conjRowLen_def, conjRowLen_def] at hm1
    rw [getD_mapIdx_xsColFn (S := S) (by omega), getD_mapIdx_xsColFn (S := S) hlt_S,
      List.getD_eq_getElem S 0 (by omega), List.getD_eq_getElem S 0 hlt_S,
      xsColFn_odd (by omega), xsColFn_even (by omega)] at hm1
    have hlt := pairwise_gt_getD_lt hgt (show 2 * p + 1 < 2 * p + 2 by omega) hlt_S
    rw [List.getD_eq_getElem S 0 hlt_S, List.getD_eq_getElem S 0 (by omega)] at hlt
    have hpos2 := (hodd _ (List.getElem_mem hlt_S)).pos
    omega

/-- Symbol invariance under $X_S$: `symbolB ν` and `symbolC (mapXS hν)` agree up to leading
zeros. -/
theorem symbolEquiv_mapXS {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidSpecialTypeB) :
    SymbolEquiv (symbolB ν) (symbolC (mapXS hν)) := by
  have hμ := mapXS_isRigidSpecialTypeC hν
  obtain ⟨hgt, hodd, hlen_odd, _⟩ := rigidSpecialB_col_props hν
  set S := ν.conjugate.parts.sort (· ≥ ·)
  have hM : ((mapXS hν).parts.sort (· ≥ ·)).getD 0 0 ≤ S.length := by
    rw [← conjugate_sort_length_eq_head]
    have hd := xsCols_props hν
    have hsort :
        (mapXS hν).conjugate.parts.sort (· ≥ ·) = (S.mapIdx xsColFn).filter (0 < ·) := by
      rw [mapXS, partitionOfCols_conjugate]
      exact sort_ofList_of_sortedGE_pos _ hd.2.1 (sortedGE_of_pairwise_gt hd.1) hd.2.2.2.1
    rw [hsort]
    have hle := List.length_filter_le (fun x ↦ decide (0 < x)) (S.mapIdx xsColFn)
    simpa only [List.length_mapIdx] using hle
  have hm_eq : (ν.parts.sort (· ≥ ·)).getD 0 0 = S.length := (conjugate_sort_length_eq_head ν).symm
  rw [symbolB_def, symbolC_def]
  refine symbolEquiv_of_closedSymbol_bits_eq .B .C (symbolB_eq_closedSymbol hν.1.1)
    (symbolC_eq_closedSymbol hμ.1.1) fun r ↦ ?_
  have hs1 : ∑ j ∈ Finset.range ((ν.parts.sort (· ≥ ·)).getD 0 0),
      rcTopBit .B (j + 1) (conjRowLen ν j) r =
      ∑ j ∈ Finset.range S.length, rcTopBit .B (j + 1) (conjRowLen ν j) r := by
    rw [hm_eq]
  have hs2 : ∑ j ∈ Finset.range ((ν.parts.sort (· ≥ ·)).getD 0 0),
      rcBotBit .B (j + 1) (conjRowLen ν j) r =
      ∑ j ∈ Finset.range S.length, rcBotBit .B (j + 1) (conjRowLen ν j) r := by
    rw [hm_eq]
  have hzero1 : ∀ j ∈ Finset.range S.length,
      j ∉ Finset.range (((mapXS hν).parts.sort (· ≥ ·)).getD 0 0) →
      rcTopBit .B (j + 1) (conjRowLen ν j) r = 0 ∧
        rcBotBit .B (j + 1) (conjRowLen ν j) r = 0 := by
    intro j hj hnj
    rw [Finset.mem_range] at hj hnj
    have h0 : conjRowLen (mapXS hν) j = 0 := conjRowLen_eq_zero_of_max_le _ (by omega)
    have hS_eq : S[j] = conjRowLen ν j := by
      rw [conjRowLen_def, List.getD_eq_getElem S 0 hj]
    rw [conjRowLen_mapXS hν, getD_mapIdx_xsColFn hj, hS_eq] at h0
    have hj_even : j % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one j with he | ho
      · exact he
      · rw [xsColFn_odd ho] at h0; omega
    have hSj1 : conjRowLen ν j = 1 := by
      rw [xsColFn_even hj_even] at h0
      have hpos : 1 ≤ conjRowLen ν j := by
        rw [← hS_eq]
        exact (hodd _ (List.getElem_mem hj)).pos
      omega
    rw [hSj1, rcTopBit_def, rcBotBit_def, colOffsetParity_B]
    have hc : (j + 1) % 2 = 1 := by omega
    simp only [hc]
    constructor <;> split_ifs <;> omega
  have hext : ∀ j ∈ Finset.range (((mapXS hν).parts.sort (· ≥ ·)).getD 0 0),
      rcTopBit .B (j + 1) (conjRowLen ν j) r =
        rcTopBit .C (j + 1) (conjRowLen (mapXS hν) j) r ∧
      rcBotBit .B (j + 1) (conjRowLen ν j) r =
        rcBotBit .C (j + 1) (conjRowLen (mapXS hν) j) r := by
    intro j hj
    have hjS : j < S.length := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hM
    have hS_eq : S[j] = conjRowLen ν j := by
      rw [conjRowLen_def, List.getD_eq_getElem S 0 hjS]
    rw [conjRowLen_mapXS hν, getD_mapIdx_xsColFn hjS, hS_eq]
    have hodd_j : Odd (conjRowLen ν j) := by
      rw [← hS_eq]
      exact hodd _ (List.getElem_mem hjS)
    have hr := rcBits_xsCol_B_to_C j (conjRowLen ν j) r hodd_j
    exact ⟨hr.1.symm, hr.2.symm⟩
  have hsub :
      Finset.range (((mapXS hν).parts.sort (· ≥ ·)).getD 0 0) ⊆ Finset.range S.length :=
    Finset.range_mono hM
  rw [hs1, hs2]
  constructor
  · rw [← Finset.sum_subset hsub fun j hj hnj ↦ (hzero1 j hj hnj).1]
    exact Finset.sum_congr rfl fun j hj ↦ (hext j hj).1
  · rw [← Finset.sum_subset hsub fun j hj hnj ↦ (hzero1 j hj hnj).2]
    exact Finset.sum_congr rfl fun j hj ↦ (hext j hj).2

/-- Symbol invariance under $X_S^{-1}$: `symbolC μ` and `symbolB (mapXSInv hμ)` agree up to
leading zeros. -/
theorem symbolEquiv_mapXSInv {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidSpecialTypeC) :
    SymbolEquiv (symbolC μ) (symbolB (mapXSInv hμ)) := by
  have heq := symbolEquiv_mapXS (mapXSInv_isRigidSpecialTypeB hμ)
  rw [mapXS_rightInverse hμ] at heq
  exact heq.symm

/-! ### 4. Identification of $X_S$ and $X_S^{-1}$ with Springer duality -/

/-- Identification of $X_S$ with inverse Springer duality: `mapXS hν = ν.springerDualInv`. -/
theorem mapXS_eq_springerDualInv {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsRigidSpecialTypeB) : mapXS hν = ν.springerDualInv := by
  apply partition_eq_of_conjRowLen_eq
  refine conjRowLen_eq_of_forall_getD_lt fun i j ↦ ?_
  rw [springerDualInv_getD hν.2 i, ← lt_conjRowLen_iff_lt_getD (mapXS hν) i j,
    conjRowLen_mapXS hν j]
  set e : ℕ → ℕ := fun k ↦ (ν.parts.sort (· ≥ ·)).getD k 0
  set S := ν.conjugate.parts.sort (· ≥ ·)
  obtain ⟨_, hodd, _, _⟩ := rigidSpecialB_col_props hν
  have he_anti : Antitone e := fun a b hab ↦ by
    rcases lt_or_ge b (ν.parts.sort (· ≥ ·)).length with hb | hb
    · have ha : a < (ν.parts.sort (· ≥ ·)).length := Nat.lt_of_le_of_lt hab hb
      rw [show e a = (ν.parts.sort (· ≥ ·))[a]'ha from List.getD_eq_getElem _ _ ha,
        show e b = (ν.parts.sort (· ≥ ·))[b]'hb from List.getD_eq_getElem _ _ hb]
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp
          (Multiset.pairwise_sort ν.parts (· ≥ ·))) a b ha hb hlt
    · rw [show e b = 0 from List.getD_eq_default _ _ hb]
      exact Nat.zero_le _
  have hm_eq : e 0 = S.length := (conjugate_sort_length_eq_head ν).symm
  rcases le_or_gt S.length j with hj | hj
  · rw [getD_mapIdx_xsColFn_ge hj]
    have hei : e i ≤ j := (he_anti (Nat.zero_le i)).trans (by rw [hm_eq]; exact hj)
    refine ⟨fun h ↦ absurd h (Nat.not_lt_zero i), fun h ↦ ?_⟩
    exfalso
    rw [springerDualInvFun_def] at h
    split_ifs at h with he0 hi0 heq heq'
    · omega
    · omega
    · omega
    · have he0' : e (i - 1) ≤ S.length := by rw [← hm_eq]; exact he_anti (Nat.zero_le (i - 1))
      have he_le : e i ≤ e (i - 1) := he_anti (Nat.sub_le i 1)
      omega
    · have he0' : e (i - 1) ≤ S.length := by rw [← hm_eq]; exact he_anti (Nat.zero_le (i - 1))
      have he_le : e i ≤ e (i - 1) := he_anti (Nat.sub_le i 1)
      omega
  · rw [getD_mapIdx_xsColFn hj]
    have hlt_S : ∀ k : ℕ, k < S[j] ↔ j < e k := fun k ↦ by
      have h1 := lt_conjRowLen_iff_lt_getD ν k j
      rwa [conjRowLen_def, List.getD_eq_getElem S 0 hj] at h1
    have hSj_odd : Odd S[j] := hodd _ (List.getElem_mem hj)
    have hSj_pos : 1 ≤ S[j] := hSj_odd.pos
    have h_prev : j + 1 ≤ e (S[j] - 1) := (hlt_S (S[j] - 1)).mp (by omega)
    have h_curr : e S[j] ≤ j := not_lt.mp fun h ↦ (lt_irrefl S[j]) ((hlt_S S[j]).mpr h)
    have h_gap : e (S[j] - 1) ≤ e S[j] + 1 := by
      have hg := hν.1.2.1 (S[j] - 1)
      rwa [Nat.sub_add_cancel hSj_pos] at hg
    have he_prev : e (S[j] - 1) = j + 1 := by omega
    have he_curr : e S[j] = j := by omega
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · rw [xsColFn_even hj0]
      have hparity : (S[j] - 1) % 2 = 0 := by obtain ⟨k, hk⟩ := hSj_odd; omega
      constructor <;> intro h
      · have hge : j + 1 ≤ e i := (hlt_S i).mp (by omega)
        have hge1 : j + 1 ≤ e (i + 1) := (hlt_S (i + 1)).mp (by omega)
        have hle1 : e (i + 1) ≤ e i := he_anti (Nat.le_succ i)
        rw [springerDualInvFun_def]
        split_ifs <;> omega
      · rcases lt_or_ge i (S[j] - 1) with hi_lt | hi_ge
        · exact hi_lt
        · exfalso
          rcases eq_or_lt_of_le hi_ge with hi_eq | hi_gt
          · have h1 : e i = j + 1 := by rw [← hi_eq, he_prev]
            have h2 : e (i + 1) = j := by
              rw [← hi_eq, Nat.sub_add_cancel hSj_pos, he_curr]
            rw [springerDualInvFun_def, ite_eq_right (by omega : ¬ e i % 2 = 0),
              ite_eq_left (by omega : i % 2 = 0), ite_eq_right (by omega : ¬ e i = e (i + 1))] at h
            omega
          · have hle_j : e i ≤ j := (he_anti (by omega : S[j] ≤ i)).trans he_curr.le
            rw [springerDualInvFun_def] at h
            split_ifs at h <;> omega
    · rw [xsColFn_odd hj1]
      have hparity : S[j] % 2 = 1 := Nat.odd_iff.mp hSj_odd
      constructor <;> intro h
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hi_lt | hi_eq
        · have hge : j + 1 ≤ e i := (hlt_S i).mp hi_lt
          rw [springerDualInvFun_def]
          split_ifs <;> omega
        · rw [springerDualInvFun_def, hi_eq, ite_eq_right (by rw [he_curr]; omega),
            ite_eq_right (by omega : ¬ S[j] % 2 = 0),
            ite_eq_right (by rw [he_prev, he_curr]; omega), he_curr]
          omega
      · by_contra hi_ge
        have hS_le : S[j] ≤ i - 1 := by omega
        have hm1_le : e (i - 1) ≤ j := (he_anti hS_le).trans he_curr.le
        have hle_j : e i ≤ e (i - 1) := he_anti (Nat.sub_le i 1)
        rw [springerDualInvFun_def] at h
        split_ifs at h <;> omega

/-- Identification of $X_S^{-1}$ with Springer duality: `mapXSInv hμ = μ.springerDual`. -/
theorem mapXSInv_eq_springerDual {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRigidSpecialTypeC) : mapXSInv hμ = μ.springerDual := by
  have hB := springerDual_isRigidSpecialTypeB hμ
  have h1 := (mapXS_eq_springerDualInv hB).trans (springerDual_leftInverse hμ.2)
  exact (mapXSInv_congr h1 (mapXS_isRigidSpecialTypeC hB) hμ).symm.trans (mapXS_leftInverse hB)

end Papers.arxiv_1708_07084
