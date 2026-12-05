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
# The Bijection $Y_S$ Between Odd-Column Type-$C_n$ and Rigid Special Type-$D_n$ Partitions

This module constructs the symbol-preserving bijection $Y_S$ between rigid partitions of type
$C_n$ with only odd columns and rigid special partitions of type $D_n$ (Section 4.1 of
`arXiv:1708.07084v2`), together with its inverse $Y_S^{-1}$, exact part-multiplicity formula,
and symbol-invariance theorems.

## Main declarations

- **Forward and inverse maps $Y_S$ / $Y_S^{-1}$**:
  `Papers.arxiv_1708_07084.ysCols_props`, `Papers.arxiv_1708_07084.mapYS`,
  `Papers.arxiv_1708_07084.mapYS_isRigidSpecialTypeD`,
  `Papers.arxiv_1708_07084.conjRowLen_mapYS`, `Papers.arxiv_1708_07084.mapYS_congr`,
  `Papers.arxiv_1708_07084.ysInvCols_props`, `Papers.arxiv_1708_07084.mapYSInv`,
  `Papers.arxiv_1708_07084.mapYSInv_isRigidTypeC_oddCols`,
  `Papers.arxiv_1708_07084.conjRowLen_mapYSInv`, `Papers.arxiv_1708_07084.mapYSInv_congr`.
- **Bijection, multiplicities, and symbol invariance**:
  `Papers.arxiv_1708_07084.mapYS_leftInverse`, `Papers.arxiv_1708_07084.mapYS_rightInverse`,
  `Papers.arxiv_1708_07084.equivYS`, `Papers.arxiv_1708_07084.mapYS_count`,
  `Papers.arxiv_1708_07084.symbolEquiv_mapYS`,
  `Papers.arxiv_1708_07084.symbolEquiv_mapYSInv`.

## Source correspondence

- `main.tex` (Bao Shou, *Symbol Invariant of Partition and the
  Construction*, `arXiv:1708.07084v2`, CC0 1.0):
  - Section 4.1 (Eq. (4.8), lines 1543–1548): bijection $Y_S$ between rigid odd-column type-$C_n$
    partitions and rigid special type-$D_n$ partitions ($p_D$ collapse / $p^C$ expansion).

## Formalization notes

See `README.md` (`## Formalization Notes`) for the clarification that the domain of $Y_S$ consists
of rigid (not special) type-$C_n$ partitions with only odd columns when $n ≥ 1$, as well as minor
typos in `main.tex:1544–1548`.
-/

@[expose] public section

namespace Papers.arxiv_1708_07084

open Nat.Partition

/-! ### 1. Column-sum helper and forward map $Y_S$ -/

/-- Sum of `S.mapIdx xsColFn` when every even-indexed entry of `S` is at least `1`. -/
theorem sum_mapIdx_xsColFn_of_even_pos {S : List ℕ}
    (hpos : ∀ (i : ℕ) (hi : i < S.length), i % 2 = 0 → 1 ≤ S[i]'hi) :
    ((S.mapIdx xsColFn).sum : ℤ) = (S.sum : ℤ) - if S.length % 2 = 1 then 1 else 0 := by
  have haux : ∀ k : ℕ, ∀ L : List ℕ,
      (∀ (i : ℕ) (hi : i < L.length), (k + i) % 2 = 0 → 1 ≤ L[i]'hi) →
      ((L.mapIdx (fun i x ↦ xsColFn (k + i) x)).sum : ℤ) =
        (L.sum : ℤ) + if L.length % 2 = 0 then 0 else if k % 2 = 0 then -1 else 1 := by
    intro k L
    induction L generalizing k with
    | nil => intro _; simp
    | cons a t ih =>
      intro hL
      have ht := ih (k + 1) (fun i hi hpar ↦ by
        have := hL (i + 1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi)
          (by omega)
        simpa only [List.getElem_cons_succ] using this)
      simp only [List.mapIdx_cons, Nat.add_zero, List.sum_cons, List.length_cons, Nat.cast_add]
      have hshift : t.mapIdx (fun i x ↦ xsColFn (k + (i + 1)) x) =
          t.mapIdx (fun i x ↦ xsColFn (k + 1 + i) x) := by
        congr 1; funext i x; congr 1; omega
      rw [hshift, ht]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        rcases Nat.mod_two_eq_zero_or_one t.length with htl | htl
      · have ha : 1 ≤ a := by
          have := hL 0 (by simp) (by simpa only [Nat.add_zero] using hk)
          simpa only [List.getElem_cons_zero] using this
        have htl1 : (t.length + 1) % 2 = 1 := by omega
        rw [xsColFn_even hk, ite_eq_right (by omega : ¬ (t.length + 1) % 2 = 0),
          ite_eq_left hk, ite_eq_left htl]
        omega
      · have ha : 1 ≤ a := by
          have := hL 0 (by simp) (by simpa only [Nat.add_zero] using hk)
          simpa only [List.getElem_cons_zero] using this
        have htl1 : (t.length + 1) % 2 = 0 := by omega
        rw [xsColFn_even hk, ite_eq_left htl1, ite_eq_right (by omega : ¬ t.length % 2 = 0),
          ite_eq_right (by omega : ¬ (k + 1) % 2 = 0)]
        omega
      · have hk1 : (k + 1) % 2 = 0 := by omega
        have htl1 : (t.length + 1) % 2 = 1 := by omega
        rw [xsColFn_odd hk, ite_eq_right (by omega : ¬ (t.length + 1) % 2 = 0),
          ite_eq_right (by omega : ¬ k % 2 = 0), ite_eq_left htl]
        omega
      · have hk1 : (k + 1) % 2 = 0 := by omega
        have htl1 : (t.length + 1) % 2 = 0 := by omega
        rw [xsColFn_odd hk, ite_eq_left htl1, ite_eq_right (by omega : ¬ t.length % 2 = 0),
          ite_eq_left hk1]
        omega
  have h0 := haux 0 S (fun i hi hp ↦ hpos i hi (by simpa only [Nat.zero_add] using hp))
  simp only [Nat.zero_add, Nat.zero_mod, ↓reduceIte] at h0
  change ((S.mapIdx xsColFn).sum : ℤ) =
      (S.sum : ℤ) + if S.length % 2 = 0 then 0 else -1 at h0
  rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
  · rw [ite_eq_left hs] at h0
    rw [ite_eq_right (by omega : ¬ S.length % 2 = 1)]
    omega
  · rw [ite_eq_right (by omega : ¬ S.length % 2 = 0)] at h0
    rw [ite_eq_left hs]
    omega

/-- Column-list properties of `mapYS`. -/
theorem ysCols_props {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC)
    (hodd : HasOnlyOddCols μ) :
    let S := μ.conjugate.parts.sort (· ≥ ·)
    let T := (S.mapIdx xsInvColFn).filter (0 < ·)
    T.Pairwise (· > ·) ∧ (∀ x ∈ T, 0 < x) ∧ (∀ x ∈ T, Even x) ∧ T.sum = 2 * n ∧
      (∀ p : ℕ, 2 * p + 1 ≤ T.length → 4 ≤ T.getD (2 * p) 0 - T.getD (2 * p + 1) 0) := by
  obtain ⟨hgt, hoddS, hlen_ev, hgap4⟩ := rigidTypeC_oddCols_col_props hμ hodd
  set S := μ.conjugate.parts.sort (· ≥ ·)
  set T := (S.mapIdx xsInvColFn).filter (0 < ·)
  have hS_sum : S.sum = 2 * n := μ.conjugate.sum_sort_parts
  have hM_gt : (S.mapIdx xsInvColFn).Pairwise (· > ·) := xsInvColFn_pairwise_gt hgt hgap4
  have hT_gt : T.Pairwise (· > ·) := hM_gt.filter _
  have hT_pos : ∀ x ∈ T, 0 < x := fun x hx ↦ by
    simpa [T, List.mem_filter] using (List.mem_filter.mp hx).2
  have hT_ev : ∀ x ∈ T, Even x := fun x hx ↦ by
    have hm : x ∈ S.mapIdx xsInvColFn := (List.mem_filter.mp hx).1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have hiS : i < S.length := by simpa only [List.length_mapIdx] using hi
    simp only [List.getElem_mapIdx]
    obtain ⟨k, hk⟩ := hoddS S[i] (List.getElem_mem hiS)
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [xsInvColFn_even h]; exact Nat.even_iff.mpr (by omega)
    · rw [xsInvColFn_odd h]; exact Nat.even_iff.mpr (by omega)
  have hT_sum : T.sum = 2 * n := by
    have hpar : ∀ (i : ℕ) (hi : i < S.length), i % 2 = 1 → 1 ≤ S[i]'hi := fun i hi _ ↦
      (hoddS _ (List.getElem_mem hi)).pos
    have h1 := sum_mapIdx_xsInvColFn hpar
    have h2 : S.length % 2 = 0 := Nat.even_iff.mp hlen_ev
    rw [hS_sum, ite_eq_right (by omega : ¬ S.length % 2 = 1)] at h1
    have h3 := sum_filter_pos_eq_sum (S.mapIdx xsInvColFn)
    change T.sum = (S.mapIdx xsInvColFn).sum at h3
    omega
  refine ⟨hT_gt, hT_pos, hT_ev, hT_sum, fun p hp ↦ ?_⟩
  have hlen_le : T.length ≤ S.length := by
    have h1 := List.length_filter_le (fun x ↦ decide (0 < x)) (S.mapIdx xsInvColFn)
    simpa only [List.length_mapIdx] using h1
  have hlt_S : 2 * p + 1 < S.length := by
    change 2 * p + 1 ≤ T.length at hp
    obtain ⟨k, hk⟩ := hlen_ev
    omega
  have hg1 := getD_filter_pos_of_pairwise_gt hM_gt (2 * p)
  have hg2 := getD_filter_pos_of_pairwise_gt hM_gt (2 * p + 1)
  change T.getD (2 * p) 0 = (S.mapIdx xsInvColFn).getD (2 * p) 0 at hg1
  change T.getD (2 * p + 1) 0 = (S.mapIdx xsInvColFn).getD (2 * p + 1) 0 at hg2
  rw [hg1, hg2, getD_mapIdx_xsInvColFn (by omega), getD_mapIdx_xsInvColFn hlt_S,
    xsInvColFn_even (by omega), xsInvColFn_odd (by omega)]
  have hlt := pairwise_gt_getD_lt hgt (show 2 * p < 2 * p + 1 by omega) hlt_S
  rw [List.getD_eq_getElem S 0 hlt_S, List.getD_eq_getElem S 0 (by omega)] at hlt
  obtain ⟨u, hu⟩ := hoddS S[2 * p] (List.getElem_mem _)
  obtain ⟨v, hv⟩ := hoddS S[2 * p + 1] (List.getElem_mem _)
  omega

/-- Forward bijection $Y_S$: maps a rigid type-$C_n$ partition `μ` with only odd columns to a
rigid special type-$D_n$ partition by alternating `+1, -1` column-length shifts. -/
def mapYS {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) (hodd : HasOnlyOddCols μ) :
    (2 * n).Partition :=
  partitionOfCols _ (ysCols_props hμ hodd).2.2.2.1

/-- `mapYS hμ hodd` is rigid special of type $D_n$. -/
theorem mapYS_isRigidSpecialTypeD {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC)
    (hodd : HasOnlyOddCols μ) : IsRigidSpecialTypeD (mapYS hμ hodd) := by
  have hd := ysCols_props hμ hodd
  exact partitionOfCols_isRigidSpecialTypeD hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.2 hd.2.2.2.1

/-- Transposed row lengths of `mapYS hμ hodd` equal `(S.mapIdx xsInvColFn).getD j 0`. -/
theorem conjRowLen_mapYS {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC)
    (hodd : HasOnlyOddCols μ) (j : ℕ) :
    conjRowLen (mapYS hμ hodd) j =
      ((μ.conjugate.parts.sort (· ≥ ·)).mapIdx xsInvColFn).getD j 0 := by
  have hd := ysCols_props hμ hodd
  obtain ⟨hgt, _, _, hgap4⟩ := rigidTypeC_oddCols_col_props hμ hodd
  rw [mapYS, conjRowLen_partitionOfCols hd.2.1 (sortedGE_of_pairwise_gt hd.1)]
  exact getD_filter_pos_of_pairwise_gt (xsInvColFn_pairwise_gt hgt hgap4) j

/-- Proof-irrelevance congruence for `mapYS`. -/
theorem mapYS_congr {n : ℕ} {μ₁ μ₂ : (2 * n).Partition} (heq : μ₁ = μ₂)
    (h1 : μ₁.IsRigidTypeC) (ho1 : HasOnlyOddCols μ₁)
    (h2 : μ₂.IsRigidTypeC) (ho2 : HasOnlyOddCols μ₂) :
    mapYS h1 ho1 = mapYS h2 ho2 := by
  subst heq
  rfl

/-! ### 2. Inverse map $Y_S^{-1}$ -/

/-- Column-list properties of `mapYSInv`. -/
theorem ysInvCols_props {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidSpecialTypeD μ) :
    let S := μ.conjugate.parts.sort (· ≥ ·)
    let P := if S.length % 2 = 1 then S ++ [0] else S
    let T := P.mapIdx xsColFn
    T.Pairwise (· > ·) ∧ (∀ x ∈ T, Odd x) ∧ T.sum = 2 * n ∧
      (∀ p : ℕ, 2 * p + 2 < T.length → 4 ≤ T.getD (2 * p + 1) 0 - T.getD (2 * p + 2) 0) := by
  obtain ⟨hgt, hpos, hev, hgap4⟩ := rigidSpecialD_col_props hμ
  set S := μ.conjugate.parts.sort (· ≥ ·)
  set P := if S.length % 2 = 1 then S ++ [0] else S
  set T := P.mapIdx xsColFn
  have hS_sum : S.sum = 2 * n := μ.conjugate.sum_sort_parts
  have hP_len_even : P.length % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · have hP : P = S := ite_eq_right (by omega)
      rw [hP, hs]
    · have hP : P = S ++ [0] := ite_eq_left hs
      rw [hP, List.length_append, List.length_singleton]
      omega
  have hP_gt : P.Pairwise (· > ·) := by
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · have hP : P = S := ite_eq_right (by omega)
      rwa [hP]
    · have hP : P = S ++ [0] := ite_eq_left hs
      rw [hP, List.pairwise_append]
      exact ⟨hgt, List.pairwise_singleton _ _, fun a ha b hb ↦ by
        rw [List.mem_singleton.mp hb]; exact hpos a ha⟩
  have hP_gap4 : ∀ p : ℕ, 2 * p + 1 < P.length →
      4 ≤ P.getD (2 * p) 0 - P.getD (2 * p + 1) 0 := by
    intro p hp
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · have hP : P = S := ite_eq_right (by omega)
      rw [hP] at hp ⊢
      exact hgap4 p hp.le
    · have hP : P = S ++ [0] := ite_eq_left hs
      rw [hP] at hp ⊢
      have hp_le : 2 * p + 1 ≤ S.length := by
        rw [List.length_append, List.length_singleton] at hp; omega
      have hg1 : (S ++ [0]).getD (2 * p) 0 = S.getD (2 * p) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem S 0 (by omega),
          List.getElem_append_left (by omega)]
      have hg2 : (S ++ [0]).getD (2 * p + 1) 0 = S.getD (2 * p + 1) 0 := by
        rcases lt_or_eq_of_le hp_le with hlt | heq
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem S 0 hlt,
            List.getElem_append_left hlt]
        · rw [List.getD_eq_getElem (S ++ [0]) 0 (by simp; omega),
            List.getD_eq_default S 0 heq.ge, List.getElem_append_right (by omega)]
          have hlen_sub : 2 * p + 1 - S.length = 0 := by omega
          simp [hlen_sub]
      rw [hg1, hg2]
      exact hgap4 p hp_le
  have hT_gt : T.Pairwise (· > ·) := xsColFn_pairwise_gt hP_gt hP_gap4
  have hP_ev : ∀ i : ℕ, Even (P.getD i 0) := by
    intro i
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · have hP : P = S := ite_eq_right (by omega)
      rw [hP]
      rcases lt_or_ge i S.length with hlt | hge
      · rw [List.getD_eq_getElem S 0 hlt]; exact hev _ (List.getElem_mem hlt)
      · rw [List.getD_eq_default S 0 hge]; exact Even.zero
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
  have hP_even_pos : ∀ i : ℕ, i < P.length → i % 2 = 0 → 1 ≤ P.getD i 0 := by
    intro i hi hev_i
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · have hP : P = S := ite_eq_right (by omega)
      rw [hP] at hi ⊢
      rw [List.getD_eq_getElem S 0 hi]
      exact hpos _ (List.getElem_mem hi)
    · have hP : P = S ++ [0] := ite_eq_left hs
      rw [hP] at hi ⊢
      rcases lt_or_ge i S.length with hlt | hge
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt]
        exact hpos _ (List.getElem_mem hlt)
      · rw [List.length_append, List.length_singleton] at hi
        omega
  have hT_odd : ∀ x ∈ T, Odd x := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hiP : i < P.length := by simpa only [T, List.length_mapIdx] using hi
    simp only [T, List.getElem_mapIdx]
    obtain ⟨k, hk⟩ := hP_ev i
    rw [List.getD_eq_getElem P 0 hiP] at hk
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have hi_pos := hP_even_pos i hiP h
      rw [List.getD_eq_getElem P 0 hiP] at hi_pos
      rw [xsColFn_even h]
      exact Nat.odd_iff.mpr (by omega)
    · rw [xsColFn_odd h]; exact Nat.odd_iff.mpr (by omega)
  have hP_sum : P.sum = 2 * n := by
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · rw [show P = S from ite_eq_right (by omega), hS_sum]
    · rw [show P = S ++ [0] from ite_eq_left hs, List.sum_append, List.sum_singleton,
        Nat.add_zero, hS_sum]
  have hT_sum : T.sum = 2 * n := by
    have hpar : ∀ (i : ℕ) (hi : i < P.length), i % 2 = 0 → 1 ≤ P[i]'hi := fun i hi hev_i ↦ by
      have hp' := hP_even_pos i hi hev_i
      rwa [List.getD_eq_getElem P 0 hi] at hp'
    have h1 := sum_mapIdx_xsColFn_of_even_pos hpar
    rw [hP_sum, ite_eq_right (by omega : ¬ P.length % 2 = 1)] at h1
    change (T.sum : ℤ) = (2 * n : ℕ) - 0 at h1
    omega
  refine ⟨hT_gt, hT_odd, hT_sum, fun p hp ↦ ?_⟩
  have hlenT : T.length = P.length := by simp [T]
  rw [hlenT] at hp
  change 4 ≤ (P.mapIdx xsColFn).getD (2 * p + 1) 0 - (P.mapIdx xsColFn).getD (2 * p + 2) 0
  rw [getD_mapIdx_xsColFn (by omega), getD_mapIdx_xsColFn hp,
    xsColFn_odd (by omega), xsColFn_even (by omega)]
  have hlt := pairwise_gt_getD_lt hP_gt (show 2 * p + 1 < 2 * p + 2 by omega) hp
  obtain ⟨u, hu⟩ := hP_ev (2 * p + 1)
  obtain ⟨v, hv⟩ := hP_ev (2 * p + 2)
  have hpos_ev := hP_even_pos (2 * p + 2) hp (by omega)
  rw [List.getD_eq_getElem P 0 (n := 2 * p + 1) (by omega)] at hu hlt
  rw [List.getD_eq_getElem P 0 (n := 2 * p + 2) hp] at hv hlt hpos_ev
  omega

/-- Inverse bijection $Y_S^{-1}$: maps a rigid special type-$D_n$ partition `μ` to a rigid
type-$C_n$ partition with only odd columns by alternating `-1, +1` column-length shifts. -/
def mapYSInv {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidSpecialTypeD μ) :
    (2 * n).Partition :=
  partitionOfCols _ (ysInvCols_props hμ).2.2.1

/-- `mapYSInv hμ` is rigid of type $C_n$ and has only odd columns. -/
theorem mapYSInv_isRigidTypeC_oddCols {n : ℕ} {μ : (2 * n).Partition}
    (hμ : IsRigidSpecialTypeD μ) :
    (mapYSInv hμ).IsRigidTypeC ∧ HasOnlyOddCols (mapYSInv hμ) := by
  have hd := ysInvCols_props hμ
  exact partitionOfCols_isRigidTypeC_oddCols hd.1 hd.2.1 hd.2.2.2 hd.2.2.1

/-- Transposed row lengths of `mapYSInv hμ`. -/
theorem conjRowLen_mapYSInv {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidSpecialTypeD μ)
    (j : ℕ) :
    conjRowLen (mapYSInv hμ) j =
      (let S := μ.conjugate.parts.sort (· ≥ ·)
       let P := if S.length % 2 = 1 then S ++ [0] else S
       (P.mapIdx xsColFn).getD j 0) := by
  have hd := ysInvCols_props hμ
  have hpos : ∀ x ∈ ((let S := μ.conjugate.parts.sort (· ≥ ·)
      let P := if S.length % 2 = 1 then S ++ [0] else S
      P.mapIdx xsColFn)), 0 < x := fun x hx ↦ (hd.2.1 x hx).pos
  rw [mapYSInv, conjRowLen_partitionOfCols hpos (sortedGE_of_pairwise_gt hd.1)]

/-- Proof-irrelevance congruence for `mapYSInv`. -/
theorem mapYSInv_congr {n : ℕ} {μ₁ μ₂ : (2 * n).Partition} (heq : μ₁ = μ₂)
    (h1 : IsRigidSpecialTypeD μ₁) (h2 : IsRigidSpecialTypeD μ₂) :
    mapYSInv h1 = mapYSInv h2 := by
  subst heq
  rfl

/-! ### 3. Bijection $Y_S$, part multiplicities, and symbol invariance -/

/-- Left inverse: `mapYSInv (mapYS_isRigidSpecialTypeD hμ hodd) = μ`. -/
theorem mapYS_leftInverse {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC)
    (hodd : HasOnlyOddCols μ) :
    mapYSInv (mapYS_isRigidSpecialTypeD hμ hodd) = μ := by
  apply partition_eq_of_conjRowLen_eq
  intro j
  have hD := mapYS_isRigidSpecialTypeD hμ hodd
  obtain ⟨hgt, hoddS, hlen_ev, hgap4⟩ := rigidTypeC_oddCols_col_props hμ hodd
  set S := μ.conjugate.parts.sort (· ≥ ·)
  have hd := ysCols_props hμ hodd
  have hS'_sort :
      (mapYS hμ hodd).conjugate.parts.sort (· ≥ ·) = (S.mapIdx xsInvColFn).filter (0 < ·) := by
    rw [mapYS, partitionOfCols_conjugate]
    exact sort_ofList_of_sortedGE_pos _ hd.2.1 (sortedGE_of_pairwise_gt hd.1) hd.2.2.2.1
  have hP_eq :
      (let S' := (mapYS hμ hodd).conjugate.parts.sort (· ≥ ·)
       if S'.length % 2 = 1 then S' ++ [0] else S') = S.mapIdx xsInvColFn := by
    rw [hS'_sort]
    rcases filter_pos_of_pairwise_gt (xsInvColFn_pairwise_gt hgt hgap4) with
        h1 | ⟨pr, hpr_eq, hpr_pos⟩
    · rw [h1]
      have hlen : (S.mapIdx xsInvColFn).length % 2 = 0 := by
        rw [List.length_mapIdx]
        exact Nat.even_iff.mp hlen_ev
      rw [ite_eq_right (by omega)]
    · rw [hpr_eq, filter_pos_prefix_eq hpr_pos]
      have hlen_m : (S.mapIdx xsInvColFn).length % 2 = 0 := by
        rw [List.length_mapIdx]
        exact Nat.even_iff.mp hlen_ev
      have hlen_pr : pr.length % 2 = 1 := by
        have hlen_eq := congrArg List.length hpr_eq
        simp only [List.length_append, List.length_singleton] at hlen_eq
        omega
      rw [ite_eq_left hlen_pr, ← hpr_eq]
  have hmap_back : (S.mapIdx xsInvColFn).mapIdx xsColFn = S := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_mapIdx]
    have hpos_i : 1 ≤ S[i]'hi2 := (hoddS S[i] (List.getElem_mem hi2)).pos
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [xsInvColFn_even h, xsColFn_even h]; omega
    · rw [xsInvColFn_odd h, xsColFn_odd h]; omega
  rw [conjRowLen_mapYSInv hD j]
  dsimp only
  rw [hP_eq, hmap_back, conjRowLen_def]

/-- Right inverse: `mapYS hC hodd = ν` when `hC` and `hodd` come from `mapYSInv hν`. -/
theorem mapYS_rightInverse {n : ℕ} {ν : (2 * n).Partition} (hν : IsRigidSpecialTypeD ν) :
    mapYS (mapYSInv_isRigidTypeC_oddCols hν).1 (mapYSInv_isRigidTypeC_oddCols hν).2 = ν := by
  apply partition_eq_of_conjRowLen_eq
  intro j
  have hC := mapYSInv_isRigidTypeC_oddCols hν
  obtain ⟨hgt, hpos, hev, hgap4⟩ := rigidSpecialD_col_props hν
  set S := ν.conjugate.parts.sort (· ≥ ·)
  set P := if S.length % 2 = 1 then S ++ [0] else S
  have hd := ysInvCols_props hν
  have hposT : ∀ x ∈ P.mapIdx xsColFn, 0 < x := fun x hx ↦ (hd.2.1 x hx).pos
  have hT_sort : (mapYSInv hν).conjugate.parts.sort (· ≥ ·) = P.mapIdx xsColFn := by
    rw [mapYSInv, partitionOfCols_conjugate]
    exact sort_ofList_of_sortedGE_pos _ hposT (sortedGE_of_pairwise_gt hd.1) hd.2.2.1
  have hmap_back : (P.mapIdx xsColFn).mapIdx xsInvColFn = P := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    have hiP : i < P.length := by simpa only [List.length_mapIdx] using hi2
    simp only [List.getElem_mapIdx]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have hi_pos : 1 ≤ P.getD i 0 := by
        rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
        · have hP : P = S := ite_eq_right (by omega)
          rw [hP] at hiP ⊢
          rw [List.getD_eq_getElem S 0 hiP]
          exact hpos _ (List.getElem_mem hiP)
        · have hP : P = S ++ [0] := ite_eq_left hs
          rw [hP] at hiP ⊢
          rcases lt_or_ge i S.length with hlt | hge
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt]
            exact hpos _ (List.getElem_mem hlt)
          · rw [List.length_append, List.length_singleton] at hiP
            omega
      rw [List.getD_eq_getElem P 0 hiP] at hi_pos
      rw [xsColFn_even h, xsInvColFn_even h]; omega
    · rw [xsColFn_odd h, xsInvColFn_odd h]; omega
  have hfilt : P.filter (0 < ·) = S := by
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · rw [show P = S from ite_eq_right (by omega)]
      exact List.filter_eq_self.mpr (fun x hx ↦ decide_eq_true (hpos x hx))
    · rw [show P = S ++ [0] from ite_eq_left hs]
      exact filter_pos_prefix_eq hpos
  have hP_gt : P.Pairwise (· > ·) := by
    rcases Nat.mod_two_eq_zero_or_one S.length with hs | hs
    · rw [show P = S from ite_eq_right (by omega)]
      exact hgt
    · rw [show P = S ++ [0] from ite_eq_left hs, List.pairwise_append]
      exact ⟨hgt, List.pairwise_singleton _ _, fun a ha b hb ↦ by
        rw [List.mem_singleton.mp hb]; exact hpos a ha⟩
  rw [conjRowLen_mapYS hC.1 hC.2 j, hT_sort, hmap_back,
    ← getD_filter_pos_of_pairwise_gt hP_gt j, hfilt, conjRowLen_def]

/-- Bundled bijection $Y_S$ between rigid odd-column type-$C_n$ partitions and rigid special
type-$D_n$ partitions. -/
def equivYS (n : ℕ) :
    {μ : (2 * n).Partition // μ.IsRigidTypeC ∧ HasOnlyOddCols μ} ≃
      {ν : (2 * n).Partition // IsRigidSpecialTypeD ν} where
  toFun μ := ⟨mapYS μ.2.1 μ.2.2, mapYS_isRigidSpecialTypeD μ.2.1 μ.2.2⟩
  invFun ν := ⟨mapYSInv ν.2, mapYSInv_isRigidTypeC_oddCols ν.2⟩
  left_inv μ := Subtype.ext (mapYS_leftInverse μ.2.1 μ.2.2)
  right_inv ν := Subtype.ext (mapYS_rightInverse ν.2)

@[simp]
theorem equivYS_apply {n : ℕ}
    (μ : {μ : (2 * n).Partition // μ.IsRigidTypeC ∧ HasOnlyOddCols μ}) :
    (equivYS n μ).1 = mapYS μ.2.1 μ.2.2 := rfl

@[simp]
theorem equivYS_symm_apply {n : ℕ}
    (ν : {ν : (2 * n).Partition // IsRigidSpecialTypeD ν}) :
    ((equivYS n).symm ν).1 = mapYSInv ν.2 := rfl

/-- Exact multiplicity formula for `mapYS hμ hodd`: odd parts `< m` increase by `2`, even parts
`< m` decrease by `2`, and the even largest part `m = μ₁` (when `2 ≤ m`) decreases by `1`. -/
theorem mapYS_count {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC)
    (hodd : HasOnlyOddCols μ) :
    let m := (μ.parts.sort (· ≥ ·)).getD 0 0
    (∀ p : ℕ, 2 * p + 1 < m →
        (mapYS hμ hodd).parts.count (2 * p + 1) = μ.parts.count (2 * p + 1) + 2) ∧
      (∀ p : ℕ, 2 * p + 2 < m →
        (mapYS hμ hodd).parts.count (2 * p + 2) = μ.parts.count (2 * p + 2) - 2) ∧
      (2 ≤ m → (mapYS hμ hodd).parts.count m = μ.parts.count m - 1) := by
  obtain ⟨hgt, hoddS, hlen_ev, _⟩ := rigidTypeC_oddCols_col_props hμ hodd
  set S := μ.conjugate.parts.sort (· ≥ ·)
  have hm_eq : (μ.parts.sort (· ≥ ·)).getD 0 0 = S.length := (conjugate_sort_length_eq_head μ).symm
  have hrec : ∀ k : ℕ,
      (mapYS hμ hodd).parts.count (k + 1) =
          conjRowLen (mapYS hμ hodd) k - conjRowLen (mapYS hμ hodd) (k + 1) ∧
        μ.parts.count (k + 1) = conjRowLen μ k - conjRowLen μ (k + 1) := fun k ↦ by
    have h1 := conjRowLen_eq_count_add_succ (mapYS hμ hodd) k
    have h2 := conjRowLen_eq_count_add_succ μ k
    omega
  dsimp only
  rw [hm_eq]
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun hm2 ↦ ?_⟩
  · have hp1 : 2 * p + 1 < S.length := hp
    have hp0 : 2 * p < S.length := by omega
    have hm1 := hrec (2 * p)
    rw [conjRowLen_mapYS hμ hodd, conjRowLen_mapYS hμ hodd, conjRowLen_def, conjRowLen_def] at hm1
    rw [getD_mapIdx_xsInvColFn (S := S) hp0, getD_mapIdx_xsInvColFn (S := S) hp1,
      List.getD_eq_getElem S 0 hp0, List.getD_eq_getElem S 0 hp1,
      xsInvColFn_even (by omega), xsInvColFn_odd (by omega)] at hm1
    have hlt := pairwise_gt_getD_lt hgt (show 2 * p < 2 * p + 1 by omega) hp1
    rw [List.getD_eq_getElem S 0 hp1, List.getD_eq_getElem S 0 hp0] at hlt
    have hpos1 := (hoddS _ (List.getElem_mem hp1)).pos
    omega
  · have hp2 : 2 * p + 2 < S.length := hp
    have hp1 : 2 * p + 1 < S.length := by omega
    have hm1 := hrec (2 * p + 1)
    rw [show 2 * p + 1 + 1 = 2 * p + 2 by omega,
      conjRowLen_mapYS hμ hodd, conjRowLen_mapYS hμ hodd, conjRowLen_def, conjRowLen_def] at hm1
    rw [getD_mapIdx_xsInvColFn (S := S) hp1, getD_mapIdx_xsInvColFn (S := S) hp2,
      List.getD_eq_getElem S 0 hp1, List.getD_eq_getElem S 0 hp2,
      xsInvColFn_odd (by omega), xsInvColFn_even (by omega)] at hm1
    have hlt := pairwise_gt_getD_lt hgt (show 2 * p + 1 < 2 * p + 2 by omega) hp2
    rw [List.getD_eq_getElem S 0 hp2, List.getD_eq_getElem S 0 hp1] at hlt
    omega
  · have hm1 := hrec (S.length - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ S.length),
      conjRowLen_mapYS hμ hodd, conjRowLen_mapYS hμ hodd, conjRowLen_def, conjRowLen_def] at hm1
    have hlast_odd : (S.length - 1) % 2 = 1 := by obtain ⟨k, hk⟩ := hlen_ev; omega
    rw [getD_mapIdx_xsInvColFn (S := S) (by omega), getD_mapIdx_xsInvColFn_ge (S := S) le_rfl,
      List.getD_eq_getElem S 0 (by omega), List.getD_eq_default S 0 le_rfl,
      xsInvColFn_odd hlast_odd] at hm1
    have hpos_last := (hoddS _ (List.getElem_mem (by omega : S.length - 1 < S.length))).pos
    omega

/-- Symbol invariance under $Y_S$: `symbolC μ` and `symbolD (mapYS hμ hodd)` agree up to leading
zeros. -/
theorem symbolEquiv_mapYS {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC)
    (hodd : HasOnlyOddCols μ) :
    SymbolEquiv (symbolC μ) (symbolD (mapYS hμ hodd)) := by
  have hD := mapYS_isRigidSpecialTypeD hμ hodd
  obtain ⟨hgt, hoddS, hlen_ev, hgap4⟩ := rigidTypeC_oddCols_col_props hμ hodd
  set S := μ.conjugate.parts.sort (· ≥ ·)
  have hM : ((mapYS hμ hodd).parts.sort (· ≥ ·)).getD 0 0 ≤ S.length := by
    rw [← conjugate_sort_length_eq_head]
    have hd := ysCols_props hμ hodd
    have hsort :
        (mapYS hμ hodd).conjugate.parts.sort (· ≥ ·) = (S.mapIdx xsInvColFn).filter (0 < ·) := by
      rw [mapYS, partitionOfCols_conjugate]
      exact sort_ofList_of_sortedGE_pos _ hd.2.1 (sortedGE_of_pairwise_gt hd.1) hd.2.2.2.1
    rw [hsort]
    have hle := List.length_filter_le (fun x ↦ decide (0 < x)) (S.mapIdx xsInvColFn)
    simpa only [List.length_mapIdx] using hle
  have hm_eq : (μ.parts.sort (· ≥ ·)).getD 0 0 = S.length := (conjugate_sort_length_eq_head μ).symm
  rw [symbolC_def, symbolD_def]
  refine symbolEquiv_of_closedSymbol_bits_eq .C .D (symbolC_eq_closedSymbol hμ.1)
    (symbolD_eq_closedSymbol hD.1.1) fun r ↦ ?_
  have hs1 : ∑ j ∈ Finset.range ((μ.parts.sort (· ≥ ·)).getD 0 0),
      rcTopBit .C (j + 1) (conjRowLen μ j) r =
      ∑ j ∈ Finset.range S.length, rcTopBit .C (j + 1) (conjRowLen μ j) r := by
    rw [hm_eq]
  have hs2 : ∑ j ∈ Finset.range ((μ.parts.sort (· ≥ ·)).getD 0 0),
      rcBotBit .C (j + 1) (conjRowLen μ j) r =
      ∑ j ∈ Finset.range S.length, rcBotBit .C (j + 1) (conjRowLen μ j) r := by
    rw [hm_eq]
  have hzero1 : ∀ j ∈ Finset.range S.length,
      j ∉ Finset.range (((mapYS hμ hodd).parts.sort (· ≥ ·)).getD 0 0) →
      rcTopBit .C (j + 1) (conjRowLen μ j) r = 0 ∧
        rcBotBit .C (j + 1) (conjRowLen μ j) r = 0 := by
    intro j hj hnj
    rw [Finset.mem_range] at hj hnj
    have h0 : conjRowLen (mapYS hμ hodd) j = 0 := conjRowLen_eq_zero_of_max_le _ (by omega)
    have hS_eq : S[j] = conjRowLen μ j := by
      rw [conjRowLen_def, List.getD_eq_getElem S 0 hj]
    rw [conjRowLen_mapYS hμ hodd, getD_mapIdx_xsInvColFn hj, hS_eq] at h0
    have hj_odd : j % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one j with he | ho
      · rw [xsInvColFn_even he] at h0; omega
      · exact ho
    have hSj1 : conjRowLen μ j = 1 := by
      rw [xsInvColFn_odd hj_odd] at h0
      have hpos : 1 ≤ conjRowLen μ j := by
        rw [← hS_eq]
        exact (hoddS _ (List.getElem_mem hj)).pos
      omega
    rw [hSj1, rcTopBit_def, rcBotBit_def, colOffsetParity_C]
    have hc : (j + 1 + 1) % 2 = 1 := by omega
    simp only [hc]
    constructor <;> split_ifs <;> omega
  have hext : ∀ j ∈ Finset.range (((mapYS hμ hodd).parts.sort (· ≥ ·)).getD 0 0),
      rcTopBit .C (j + 1) (conjRowLen μ j) r =
        rcTopBit .D (j + 1) (conjRowLen (mapYS hμ hodd) j) r ∧
      rcBotBit .C (j + 1) (conjRowLen μ j) r =
        rcBotBit .D (j + 1) (conjRowLen (mapYS hμ hodd) j) r := by
    intro j hj
    have hjS : j < S.length := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hM
    have hS_eq : S[j] = conjRowLen μ j := by
      rw [conjRowLen_def, List.getD_eq_getElem S 0 hjS]
    rw [conjRowLen_mapYS hμ hodd, getD_mapIdx_xsInvColFn hjS, hS_eq]
    have hodd_j : Odd (conjRowLen μ j) := by
      rw [← hS_eq]
      exact hoddS _ (List.getElem_mem hjS)
    have hr := rcBits_xsInvCol_C_to_D j (conjRowLen μ j) r hodd_j
    exact ⟨hr.1.symm, hr.2.symm⟩
  have hsub :
      Finset.range (((mapYS hμ hodd).parts.sort (· ≥ ·)).getD 0 0) ⊆ Finset.range S.length :=
    Finset.range_mono hM
  rw [hs1, hs2]
  constructor
  · rw [← Finset.sum_subset hsub fun j hj hnj ↦ (hzero1 j hj hnj).1]
    exact Finset.sum_congr rfl fun j hj ↦ (hext j hj).1
  · rw [← Finset.sum_subset hsub fun j hj hnj ↦ (hzero1 j hj hnj).2]
    exact Finset.sum_congr rfl fun j hj ↦ (hext j hj).2

/-- Symbol invariance under $Y_S^{-1}$: `symbolD ν` and `symbolC (mapYSInv hν)` agree up to
leading zeros. -/
theorem symbolEquiv_mapYSInv {n : ℕ} {ν : (2 * n).Partition} (hν : IsRigidSpecialTypeD ν) :
    SymbolEquiv (symbolD ν) (symbolC (mapYSInv hν)) := by
  have hC := mapYSInv_isRigidTypeC_oddCols hν
  have heq := symbolEquiv_mapYS hC.1 hC.2
  rw [mapYS_rightInverse hν] at heq
  exact heq.symm

end Papers.arxiv_1708_07084
