/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import «Papers».arxiv_1711_03463.RigidPartitions

/-!
# Conjugate-Row Characterizations of Classical Rigidity

This module establishes length-parity theorems in $\mathcal{P}_1$, the gapless/conjugate-row
characterizations of classical rigidity in types $B_n$, $C_n$, and $D_n$, and the block-multiplicity
normal form and sharpness witnesses in type $D_n$, supporting Section 2.1 (Propositions 2.1–2.3) of
Chuanzhong Li and Bao Shou, *Rigid Surface Operator and Symbol Invariant of Partitions*
(`arXiv:1711.03463v3`).

## Main declarations

- `Papers.arxiv_1711_03463.odd_card_parts_of_isEvenPartEvenMult`,
  `Papers.arxiv_1711_03463.even_card_parts_of_isEvenPartEvenMult`
- `Papers.arxiv_1711_03463.noGaps_iff_conjRows_chain`
- `Papers.arxiv_1711_03463.isRigidTypeB_iff_conjRows`,
  `Papers.arxiv_1711_03463.isRigidTypeD_iff_conjRows`,
  `Papers.arxiv_1711_03463.isRigidTypeC_iff_conjRows`
- `Papers.arxiv_1711_03463.even_conjRow_last_of_isRigidTypeB`,
  `Papers.arxiv_1711_03463.even_conjRow_last_of_isRigidTypeD`,
  `Papers.arxiv_1711_03463.even_conjRow_last_of_isRigidTypeC`
- `Papers.arxiv_1711_03463.isSpecialTypeD_iff_pairedParity`,
  `Papers.arxiv_1711_03463.isRigidSpecialTypeD_iff`,
  `Papers.arxiv_1711_03463.exists_isRigidTypeD_and_not`

## Source correspondence

- `arXiv:1711.03463v3` (`Rigid_surface_operators_and_Symbol_Invariant_of_Partitions.tex`):
  - Section 2.1 (Propositions 2.1–2.3, L370–378) ↔ `isRigidTypeB_iff_conjRows`,
    `isRigidTypeC_iff_conjRows`, `isRigidTypeD_iff_conjRows`
-/

public section

open Nat.Partition

namespace Papers.arxiv_1711_03463

private lemma getD_eq_getElem_rcr {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD, hi]

private lemma getD_eq_zero_of_le_rcr {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getD, List.getElem?_eq_none hi]

private lemma getD_sort_anti_rcr {N : ℕ} (μ : N.Partition) :
    Antitone (fun i : ℕ ↦ (μ.parts.sort (· ≥ ·)).getD i 0) := by
  intro i j hij
  dsimp only
  rw [← YoungDiagram.rowLen_ofPartition, ← YoungDiagram.rowLen_ofPartition]
  exact (YoungDiagram.ofPartition μ).rowLen_anti i j hij

/-! ### 4. Length parities and conjugate-row characterizations of classical rigidity -/

private lemma multiset_sum_eq_sum_toFinset_count_mul (s : Multiset ℕ) :
    s.sum = ∑ k ∈ s.toFinset, s.count k * k := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases ha : a ∈ t
    · have hto : (a ::ₘ t).toFinset = t.toFinset := by ext x; simp [ha]
      rw [Multiset.sum_cons, hto, ih,
        ← Finset.add_sum_erase t.toFinset (fun k ↦ (a ::ₘ t).count k * k)
          (Multiset.mem_toFinset.mpr ha),
        ← Finset.add_sum_erase t.toFinset (fun k ↦ t.count k * k)
          (Multiset.mem_toFinset.mpr ha),
        Multiset.count_cons_self]
      have hrest : ∑ x ∈ t.toFinset.erase a, (a ::ₘ t).count x * x =
          ∑ x ∈ t.toFinset.erase a, t.count x * x :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
      rw [hrest, Nat.succ_mul]
      omega
    · rw [Multiset.sum_cons, Multiset.toFinset_cons, Finset.sum_insert (by simpa using ha), ih]
      simp only [Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha, zero_add, one_mul]
      have hrest : ∑ x ∈ t.toFinset, (a ::ₘ t).count x * x =
          ∑ x ∈ t.toFinset, t.count x * x :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hne : x ≠ a := fun hxa ↦ ha (hxa ▸ Multiset.mem_toFinset.mp hx)
          rw [Multiset.count_cons_of_ne hne]
      rw [hrest]

private lemma card_parts_mod_two_of_isEvenPartEvenMult {N : ℕ} {ξ : N.Partition}
    (h : ξ.IsEvenPartEvenMult) : ξ.parts.card % 2 = N % 2 := by
  have hcard : ξ.parts.card = ∑ k ∈ ξ.parts.toFinset, ξ.parts.count k :=
    (Multiset.toFinset_sum_count_eq ξ.parts).symm
  have hsum : N = ∑ k ∈ ξ.parts.toFinset, ξ.parts.count k * k :=
    ξ.parts_sum.symm.trans (multiset_sum_eq_sum_toFinset_count_mul ξ.parts)
  rw [hcard, Finset.sum_nat_mod]
  conv_rhs => rw [hsum, Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.even_or_odd k with hk | hk
  · have hce : ξ.parts.count k % 2 = 0 := Nat.even_iff.mp (h k hk)
    have hke : k % 2 = 0 := Nat.even_iff.mp hk
    rw [Nat.mul_mod, hke, mul_zero, Nat.zero_mod, hce]
  · have hko : k % 2 = 1 := Nat.odd_iff.mp hk
    rw [Nat.mul_mod, hko, mul_one, Nat.mod_mod]

/-- Every partition `ν` of `2 * n + 1` in $\mathcal{P}_1(2n + 1)$ has an odd number of positive
parts. -/
theorem odd_card_parts_of_isEvenPartEvenMult {n : ℕ} {ν : (2 * n + 1).Partition}
    (h : ν.IsEvenPartEvenMult) : Odd ν.parts.card := by
  rw [Nat.odd_iff, card_parts_mod_two_of_isEvenPartEvenMult h]
  omega

/-- Every partition `μ` of `2 * n` in $\mathcal{P}_1(2n)$ has an even number of positive parts. -/
theorem even_card_parts_of_isEvenPartEvenMult {n : ℕ} {μ : (2 * n).Partition}
    (h : μ.IsEvenPartEvenMult) : Even μ.parts.card := by
  rw [Nat.even_iff, card_parts_mod_two_of_isEvenPartEvenMult h]
  omega

private lemma noGaps_iff_forall_mem_rtd {N : ℕ} (μ : N.Partition) :
    (∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ↔
      ∀ a : ℕ, 1 ≤ a → a ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 → a ∈ μ.parts := by
  set l := μ.parts.sort (· ≥ ·)
  have hanti : ∀ {i j}, i ≤ j → l.getD j 0 ≤ l.getD i 0 := fun hij ↦ getD_sort_anti_rcr μ hij
  constructor
  · intro hstep a ha1 hale
    have hex : ∃ i, l.getD i 0 ≤ a := ⟨l.length, by rw [getD_eq_zero_of_le_rcr le_rfl]; omega⟩
    classical
    let i := Nat.find hex
    have hi_le : l.getD i 0 ≤ a := Nat.find_spec hex
    have hmem_of_pos : ∀ j, 0 < l.getD j 0 → l.getD j 0 ∈ μ.parts := fun j hjpos ↦ by
      have hjl : j < l.length := by
        by_contra hge
        rw [getD_eq_zero_of_le_rcr (not_lt.mp hge)] at hjpos
        omega
      rw [getD_eq_getElem_rcr hjl]
      exact (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hjl)
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · have h0 : l.getD 0 0 = a := by rw [hi0] at hi_le; omega
      rw [← h0]
      exact hmem_of_pos 0 (by omega)
    · have hprev : a < l.getD (i - 1) 0 := not_le.mp (Nat.find_min hex (by omega))
      have hs : l.getD (i - 1) 0 ≤ l.getD (i - 1 + 1) 0 + 1 := hstep (i - 1)
      rw [Nat.sub_add_cancel hipos] at hs
      have heq : l.getD i 0 = a := by omega
      rw [← heq]
      exact hmem_of_pos i (by omega)
  · intro hmem i
    by_contra hgt
    set a := l.getD i 0 - 1
    have ha1 : 1 ≤ a := by omega
    have hale : a ≤ l.getD 0 0 := by
      have h0 := hanti (Nat.zero_le i)
      omega
    obtain ⟨j, hj, hlj⟩ :=
      List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr (hmem a ha1 hale))
    have hlj' : l.getD j 0 = a := by rw [getD_eq_getElem_rcr hj, hlj]
    by_cases hji : j ≤ i
    · have h1 := hanti hji; omega
    · have h1 := hanti (show i + 1 ≤ j by omega); omega

/-- A partition `μ` has no gaps of size `≥ 2` between consecutive sorted parts (including against
the trailing zero) if and only if its conjugate-row list `conjRows μ` is strictly decreasing. -/
theorem noGaps_iff_conjRows_chain {N : ℕ} (μ : N.Partition) :
    (∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ↔
      (conjRows μ).IsChain (· > ·) := by
  rw [noGaps_iff_forall_mem_rtd, ← length_conjRows_eq_head_sort, List.isChain_iff_getElem]
  constructor
  · intro h k hk
    have hmem : k + 1 ∈ μ.parts := h (k + 1) (Nat.succ_pos k) (by omega)
    have hcnt : 0 < μ.parts.count (k + 1) := Multiset.count_pos.mpr hmem
    rw [count_succ_eq_conjRow_sub, conjRow_eq_getElem μ (by omega),
      conjRow_eq_getElem μ hk] at hcnt
    omega
  · intro h a ha1 hale
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha1
    rw [← Multiset.count_pos, count_succ_eq_conjRow_sub]
    rcases lt_or_eq_of_le hale with hlt | heq
    · have hgt : (conjRows μ)[k]'(by omega) > (conjRows μ)[k + 1]'(hlt) := h k hlt
      rw [conjRow_eq_getElem μ (by omega), conjRow_eq_getElem μ hlt]
      omega
    · have hklt : k < (conjRows μ).length := by omega
      have hpos : 0 < (conjRows μ)[k]'hklt := conjRows_pos μ (List.getElem_mem hklt)
      rw [conjRow_eq_getElem μ hklt, heq, conjRow_length]
      omega

/-- Characterization of `IsEvenPartEvenMult` via paired parities of `0`-indexed conjugate rows:
`conjRow μ (2 * k + 1) % 2 = conjRow μ (2 * k + 2) % 2` for all `k`. -/
theorem isEvenPartEvenMult_iff_conjRow_mod_two {N : ℕ} (μ : N.Partition) :
    μ.IsEvenPartEvenMult ↔ ∀ k : ℕ, conjRow μ (2 * k + 1) % 2 = conjRow μ (2 * k + 2) % 2 := by
  have h := isEvenPartEvenMult_conjugate_iff μ.conjugate
  rw [Nat.Partition.conjugate_conjugate] at h
  rw [h]
  constructor
  · intro hj k
    have hk := hj (k + 1) (Nat.succ_pos k)
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by omega] at hk
    exact hk
  · intro hk j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
    exact hk k

/-- Characterization of `IsOddPartEvenMult` via paired parities of `0`-indexed conjugate rows:
`conjRow μ (2 * k) % 2 = conjRow μ (2 * k + 1) % 2` for all `k`. -/
theorem isOddPartEvenMult_iff_conjRow_mod_two {N : ℕ} (μ : N.Partition) :
    μ.IsOddPartEvenMult ↔ ∀ k : ℕ, conjRow μ (2 * k) % 2 = conjRow μ (2 * k + 1) % 2 := by
  have h := isOddPartEvenMult_conjugate_iff μ.conjugate
  rwa [Nat.Partition.conjugate_conjugate] at h

private lemma forall_odd_count_ne_two_iff_conjRow {N : ℕ} (μ : N.Partition) :
    (∀ a : ℕ, Odd a → μ.parts.count a ≠ 2) ↔
      ∀ k : ℕ, conjRow μ (2 * k) - conjRow μ (2 * k + 1) ≠ 2 := by
  constructor
  · intro h k
    rw [← count_succ_eq_conjRow_sub]
    exact h (2 * k + 1) ⟨k, rfl⟩
  · intro h a ha
    obtain ⟨k, rfl⟩ := ha
    rw [count_succ_eq_conjRow_sub]
    exact h k

private lemma forall_even_count_ne_two_iff_conjRow {N : ℕ} (μ : N.Partition) :
    (∀ a : ℕ, Even a → μ.parts.count a ≠ 2) ↔
      ∀ k : ℕ, conjRow μ (2 * k + 1) - conjRow μ (2 * k + 2) ≠ 2 := by
  constructor
  · intro h k
    have hcnt := count_succ_eq_conjRow_sub μ (2 * k + 1)
    rw [← hcnt]
    exact h (2 * k + 2) ⟨k + 1, by omega⟩
  · intro h a ha
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · rw [count_parts_zero]; decide
    · obtain ⟨m, rfl⟩ := ha
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
      rw [show k + 1 + (k + 1) = (2 * k + 1) + 1 by omega, count_succ_eq_conjRow_sub]
      exact h k

/-- **Conjugate-row characterization of type-$B_n$ rigid partitions**:
`ν` is rigid of type $B_n$ if and only if `conjRows ν` is strictly decreasing, `conjRow ν 0` is
odd, `conjRow ν (2 * k + 1) ≡ conjRow ν (2 * k + 2) (mod 2)` for all `k`, and
`conjRow ν (2 * k) - conjRow ν (2 * k + 1) ≠ 2` for all `k`. -/
theorem isRigidTypeB_iff_conjRows {n : ℕ} (ν : (2 * n + 1).Partition) :
    ν.IsRigidTypeB ↔
      (conjRows ν).IsChain (· > ·) ∧
      Odd (conjRow ν 0) ∧
      (∀ k : ℕ, conjRow ν (2 * k + 1) % 2 = conjRow ν (2 * k + 2) % 2) ∧
      (∀ k : ℕ, conjRow ν (2 * k) - conjRow ν (2 * k + 1) ≠ 2) := by
  rw [isRigidTypeB_def, noGaps_iff_conjRows_chain, forall_odd_count_ne_two_iff_conjRow]
  constructor
  · rintro ⟨hev, hchain, hne2⟩
    refine ⟨hchain, ?_, (isEvenPartEvenMult_iff_conjRow_mod_two ν).mp hev, hne2⟩
    rw [conjRow_zero_eq_card]
    exact odd_card_parts_of_isEvenPartEvenMult hev
  · rintro ⟨hchain, _, hpar, hne2⟩
    exact ⟨(isEvenPartEvenMult_iff_conjRow_mod_two ν).mpr hpar, hchain, hne2⟩

/-- **Conjugate-row characterization of type-$D_n$ rigid partitions**:
`μ` is rigid of type $D_n$ if and only if `conjRows μ` is strictly decreasing, `conjRow μ 0` is
even, `conjRow μ (2 * k + 1) ≡ conjRow μ (2 * k + 2) (mod 2)` for all `k`, and
`conjRow μ (2 * k) - conjRow μ (2 * k + 1) ≠ 2` for all `k`. -/
theorem isRigidTypeD_iff_conjRows {n : ℕ} (μ : (2 * n).Partition) :
    IsRigidTypeD μ ↔
      (conjRows μ).IsChain (· > ·) ∧
      Even (conjRow μ 0) ∧
      (∀ k : ℕ, conjRow μ (2 * k + 1) % 2 = conjRow μ (2 * k + 2) % 2) ∧
      (∀ k : ℕ, conjRow μ (2 * k) - conjRow μ (2 * k + 1) ≠ 2) := by
  rw [isRigidTypeD_def, noGaps_iff_conjRows_chain, forall_odd_count_ne_two_iff_conjRow]
  constructor
  · rintro ⟨hev, hchain, hne2⟩
    refine ⟨hchain, ?_, (isEvenPartEvenMult_iff_conjRow_mod_two μ).mp hev, hne2⟩
    rw [conjRow_zero_eq_card]
    exact even_card_parts_of_isEvenPartEvenMult hev
  · rintro ⟨hchain, _, hpar, hne2⟩
    exact ⟨(isEvenPartEvenMult_iff_conjRow_mod_two μ).mpr hpar, hchain, hne2⟩

/-- **Conjugate-row characterization of type-$C_n$ rigid partitions**:
`μ` is rigid of type $C_n$ if and only if `conjRows μ` is strictly decreasing,
`conjRow μ (2 * k) ≡ conjRow μ (2 * k + 1) (mod 2)` for all `k`, and
`conjRow μ (2 * k + 1) - conjRow μ (2 * k + 2) ≠ 2` for all `k`. -/
theorem isRigidTypeC_iff_conjRows {n : ℕ} (μ : (2 * n).Partition) :
    μ.IsRigidTypeC ↔
      (conjRows μ).IsChain (· > ·) ∧
      (∀ k : ℕ, conjRow μ (2 * k) % 2 = conjRow μ (2 * k + 1) % 2) ∧
      (∀ k : ℕ, conjRow μ (2 * k + 1) - conjRow μ (2 * k + 2) ≠ 2) := by
  rw [isRigidTypeC_def, noGaps_iff_conjRows_chain, isOddPartEvenMult_iff_conjRow_mod_two,
    forall_even_count_ne_two_iff_conjRow]
  tauto

/-- If `μ ∈ P_1(N)` has a positive even number `m` of conjugate rows, then its last positive
conjugate row `conjRow μ (m - 1)` is even. -/
theorem even_conjRow_last_of_isEvenPartEvenMult {N : ℕ} {μ : N.Partition}
    (h : μ.IsEvenPartEvenMult) (hpos : 0 < (conjRows μ).length)
    (heven : Even (conjRows μ).length) :
    Even (conjRow μ ((conjRows μ).length - 1)) := by
  obtain ⟨r, hr⟩ := heven
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
  have hpar := (isEvenPartEvenMult_iff_conjRow_mod_two μ).mp h k
  have h1 : (conjRows μ).length - 1 = 2 * k + 1 := by omega
  have h2 : (conjRows μ).length = 2 * k + 2 := by omega
  rw [Nat.even_iff, h1, hpar, ← h2, conjRow_length]

/-- For a rigid type-$B_n$ partition `ν`, if `m = (conjRows ν).length` is even, then the last
positive conjugate row `conjRow ν (m - 1)` is even. -/
theorem even_conjRow_last_of_isRigidTypeB {n : ℕ} {ν : (2 * n + 1).Partition}
    (h : ν.IsRigidTypeB) (heven : Even (conjRows ν).length) :
    Even (conjRow ν ((conjRows ν).length - 1)) :=
  even_conjRow_last_of_isEvenPartEvenMult ((isRigidTypeB_def ν).mp h).1
    (length_conjRows_pos_odd ν) heven

/-- For a rigid type-$D_n$ partition `μ`, if `m = (conjRows μ).length` is positive and even, then
the last positive conjugate row `conjRow μ (m - 1)` is even. -/
theorem even_conjRow_last_of_isRigidTypeD {n : ℕ} {μ : (2 * n).Partition}
    (h : IsRigidTypeD μ) (hpos : 0 < (conjRows μ).length) (heven : Even (conjRows μ).length) :
    Even (conjRow μ ((conjRows μ).length - 1)) :=
  even_conjRow_last_of_isEvenPartEvenMult h.1 hpos heven

/-- If `μ ∈ P_{-1}(N)` has an odd number `m` of conjugate rows, then its last positive conjugate
row `conjRow μ (m - 1)` is even. -/
theorem even_conjRow_last_of_isOddPartEvenMult {N : ℕ} {μ : N.Partition}
    (h : μ.IsOddPartEvenMult) (hodd : Odd (conjRows μ).length) :
    Even (conjRow μ ((conjRows μ).length - 1)) := by
  obtain ⟨k, hk⟩ := hodd
  have hpar := (isOddPartEvenMult_iff_conjRow_mod_two μ).mp h k
  have h1 : (conjRows μ).length - 1 = 2 * k := by omega
  have h2 : (conjRows μ).length = 2 * k + 1 := by omega
  rw [Nat.even_iff, h1, hpar, ← h2, conjRow_length]

/-- For a rigid type-$C_n$ partition `μ`, if `m = (conjRows μ).length` is odd, then the last
positive conjugate row `conjRow μ (m - 1)` is even. -/
theorem even_conjRow_last_of_isRigidTypeC {n : ℕ} {μ : (2 * n).Partition}
    (h : μ.IsRigidTypeC) (hodd : Odd (conjRows μ).length) :
    Even (conjRow μ ((conjRows μ).length - 1)) :=
  even_conjRow_last_of_isOddPartEvenMult ((isRigidTypeC_def μ).mp h).1 hodd

/-! ### 5. Type-$D_n$ paired-parity criterion, rigid-special normal form, and witnesses -/

/-- Paired-parity characterization of special partitions in type $D_n$: `μ` is special of type
$D_n$ if and only if `μ ∈ P_1(2n)` and `d_{2j} ≡ d_{2j+1} (mod 2)` for all `j`. -/
theorem isSpecialTypeD_iff_pairedParity {n : ℕ} (μ : (2 * n).Partition) :
    μ.IsSpecialTypeD ↔
      μ.IsEvenPartEvenMult ∧
        ∀ j : ℕ,
          (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 =
            (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 := by
  rw [isSpecialTypeD_def, isOddPartEvenMult_conjugate_iff]

/-- **Block-multiplicity normal form of rigid special partitions in type $D_n$**:
a partition `μ` of `2 * n` is rigid special of type $D_n$ if and only if every integer `a` with
`1 ≤ a ≤ d_0` occurs with even multiplicity `≥ 2`, and with multiplicity `≥ 4` whenever `a` is
odd. -/
theorem isRigidSpecialTypeD_iff {n : ℕ} (μ : (2 * n).Partition) :
    IsRigidSpecialTypeD μ ↔
      ∀ a : ℕ, 1 ≤ a → a ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 →
        Even (μ.parts.count a) ∧ 2 ≤ μ.parts.count a ∧ (Odd a → 4 ≤ μ.parts.count a) := by
  set l := μ.parts.sort (· ≥ ·)
  set k := l.getD 0 0
  have hanti : ∀ {i j}, i ≤ j → l.getD j 0 ≤ l.getD i 0 := fun hij ↦ getD_sort_anti_rcr μ hij
  have hle_head : ∀ {a}, a ∈ μ.parts → a ≤ k := fun {a} ha ↦ by
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr ha)
    have h0 := hanti (Nat.zero_le i)
    rwa [getD_eq_getElem_rcr hi, heq] at h0
  constructor
  · rintro ⟨⟨_, hstep, hne2⟩, hsp⟩ a ha1 hak
    have hpair := ((isSpecialTypeD_iff_pairedParity μ).mp hsp).2
    have hmem : a ∈ μ.parts := (noGaps_iff_forall_mem_rtd μ).mp hstep a ha1 hak
    have hev_conj : ∀ b : ℕ, Even (conjRow μ b) := fun b ↦ by
      rcases Nat.even_or_odd (conjRow μ b) with he | ⟨j, hj⟩
      · exact he
      · exfalso
        have hgt : b < l.getD (2 * j) 0 := (lt_conjRow_iff μ (2 * j) b).mp (by omega)
        have hle : l.getD (2 * j + 1) 0 ≤ b :=
          not_lt.mp fun hc ↦ by have := (lt_conjRow_iff μ (2 * j + 1) b).mpr hc; omega
        have hp : l.getD (2 * j) 0 % 2 = l.getD (2 * j + 1) 0 % 2 := hpair j
        have hs : l.getD (2 * j) 0 ≤ l.getD (2 * j + 1) 0 + 1 := hstep (2 * j)
        omega
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha1
    have hev : Even (μ.parts.count (b + 1)) := by
      rw [count_succ_eq_conjRow_sub]
      obtain ⟨r₁, hr₁⟩ := hev_conj b
      obtain ⟨r₂, hr₂⟩ := hev_conj (b + 1)
      have hmono : conjRow μ (b + 1) ≤ conjRow μ b := conjRow_anti μ (Nat.le_succ b)
      exact ⟨r₁ - r₂, by omega⟩
    have hpos : 0 < μ.parts.count (b + 1) := Multiset.count_pos.mpr hmem
    have h2 : 2 ≤ μ.parts.count (b + 1) := by obtain ⟨m, hm⟩ := hev; omega
    refine ⟨hev, h2, fun hao ↦ ?_⟩
    have hne := hne2 (b + 1) hao
    obtain ⟨m, hm⟩ := hev
    omega
  · intro hblk
    have hmem_all : ∀ a, 1 ≤ a → a ≤ k → a ∈ μ.parts := fun a ha1 hak ↦
      Multiset.count_pos.mp (by have := (hblk a ha1 hak).2.1; omega)
    have hstep : ∀ i, l.getD i 0 ≤ l.getD (i + 1) 0 + 1 :=
      (noGaps_iff_forall_mem_rtd μ).mpr hmem_all
    have hcount_even : ∀ a, 1 ≤ a → Even (μ.parts.count a) := fun a ha1 ↦ by
      by_cases hak : a ≤ k
      · exact (hblk a ha1 hak).1
      · rw [Multiset.count_eq_zero.mpr (fun hm ↦ hak (hle_head hm))]
        exact Even.zero
    have heven_mult : μ.IsEvenPartEvenMult := fun a hae ↦ by
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · rw [count_parts_zero]; exact Even.zero
      · exact hcount_even a hapos
    have hne2 : ∀ a, Odd a → μ.parts.count a ≠ 2 := fun a hao ↦ by
      have ha1 : 1 ≤ a := by obtain ⟨m, rfl⟩ := hao; omega
      by_cases hak : a ≤ k
      · have := (hblk a ha1 hak).2.2 hao; omega
      · rw [Multiset.count_eq_zero.mpr (fun hm ↦ hak (hle_head hm))]; decide
    have hev_conj : ∀ b : ℕ, Even (conjRow μ b) := by
      intro b
      induction ht : k - b generalizing b with
      | zero =>
        have hkb : (conjRows μ).length ≤ b := by
          rw [length_conjRows_eq_head_sort]
          change k ≤ b
          omega
        rw [conjRow_eq_zero_of_le μ hkb]
        exact Even.zero
      | succ t ih =>
        have hev1 : Even (conjRow μ (b + 1)) := ih (b + 1) (by omega)
        have hevc : Even (μ.parts.count (b + 1)) := hcount_even (b + 1) (Nat.succ_pos b)
        have hcnt := count_succ_eq_conjRow_sub μ b
        have hmono : conjRow μ (b + 1) ≤ conjRow μ b := conjRow_anti μ (Nat.le_succ b)
        obtain ⟨r₁, hr₁⟩ := hev1
        obtain ⟨r₂, hr₂⟩ := hevc
        exact ⟨r₁ + r₂, by omega⟩
    have hpair : ∀ j, l.getD (2 * j) 0 % 2 = l.getD (2 * j + 1) 0 % 2 := fun j ↦ by
      set b := l.getD (2 * j + 1) 0
      have hnot1 : ¬ (2 * j + 1 < conjRow μ b) := fun hc ↦
        (lt_irrefl b) ((lt_conjRow_iff μ (2 * j + 1) b).mp hc)
      obtain ⟨r, hr⟩ := hev_conj b
      have hnot0 : ¬ (2 * j < conjRow μ b) := by omega
      have hle0 : l.getD (2 * j) 0 ≤ b :=
        not_lt.mp fun hc ↦ hnot0 ((lt_conjRow_iff μ (2 * j) b).mpr hc)
      rw [le_antisymm hle0 (hanti (Nat.le_succ (2 * j)))]
    exact ⟨⟨heven_mult, hstep, hne2⟩, (isSpecialTypeD_iff_pairedParity μ).mpr ⟨heven_mult, hpair⟩⟩

private lemma isRigidTypeD_ofList_iff {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = 2 * n) :
    IsRigidTypeD (ofList l hsum) ↔
      (∀ k : Fin (2 * n + 1), Even (k : ℕ) → Even (l.count (k : ℕ))) ∧
      (∀ i : Fin (2 * n + 1), l.getD (i : ℕ) 0 ≤ l.getD ((i : ℕ) + 1) 0 + 1) ∧
      (∀ a : Fin (2 * n + 1), Odd (a : ℕ) → l.count (a : ℕ) ≠ 2) := by
  rw [isRigidTypeD_def, isEvenPartEvenMult_iff_forall_fin, noGaps_iff_forall_fin,
    forall_odd_count_ne_two_iff_forall_fin, sort_ofList_of_sortedGE_pos l hpos hsort hsum,
    ofList_parts_of_pos l hpos hsum]
  simp [Multiset.coe_count]

private lemma isSpecialTypeD_ofList_iff {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsort : l.SortedGE) (hsum : l.sum = 2 * n) :
    (ofList l hsum).IsSpecialTypeD ↔
      (∀ k : Fin (2 * n + 1), Even (k : ℕ) → Even (l.count (k : ℕ))) ∧
      (∀ j : Fin (2 * n + 1), l.getD (2 * (j : ℕ)) 0 % 2 = l.getD (2 * (j : ℕ) + 1) 0 % 2) := by
  rw [isSpecialTypeD_iff_pairedParity, isEvenPartEvenMult_iff_forall_fin,
    sort_ofList_of_sortedGE_pos l hpos hsort hsum, ofList_parts_of_pos l hpos hsum]
  simp only [Multiset.coe_count]
  refine and_congr_right' ⟨fun h j ↦ h j, fun h j ↦ ?_⟩
  rcases le_or_gt j (2 * n) with hle | hgt
  · exact h ⟨j, Nat.lt_succ_of_le hle⟩
  · have hlen : l.length ≤ 2 * n := by
      have hc : l.length = (ofList l hsum).parts.card := by
        rw [ofList_parts_of_pos l hpos hsum, Multiset.coe_card]
      rw [hc]
      exact card_parts_le _
    rw [getD_eq_zero_of_le_rcr (by omega), getD_eq_zero_of_le_rcr (by omega)]

/-- **Non-vacuity and sharpness witnesses in type $D_4$ ($\mathfrak{so}_8$)**:
in rank `n = 4` (`2 * 4 = 8`), there simultaneously exist
1. a rigid non-special partition (`[3, 2, 2, 1]`),
2. a rigid-special partition (`[2, 2, 1, 1, 1, 1]`), and
3. a special non-rigid partition (`[3, 3, 1, 1]`). -/
theorem exists_isRigidTypeD_and_not :
    (∃ μ : (2 * 4).Partition, IsRigidTypeD μ ∧ ¬ μ.IsSpecialTypeD) ∧
    (∃ μ : (2 * 4).Partition, IsRigidSpecialTypeD μ) ∧
    (∃ μ : (2 * 4).Partition, μ.IsSpecialTypeD ∧ ¬ IsRigidTypeD μ) := by
  have hs1 : ([3, 2, 2, 1] : List ℕ).SortedGE := by simp [List.sortedGE_iff_pairwise]
  have hs2 : ([2, 2, 1, 1, 1, 1] : List ℕ).SortedGE := by simp [List.sortedGE_iff_pairwise]
  have hs3 : ([3, 3, 1, 1] : List ℕ).SortedGE := by simp [List.sortedGE_iff_pairwise]
  refine ⟨⟨ofList [3, 2, 2, 1] rfl, ?_⟩, ⟨ofList [2, 2, 1, 1, 1, 1] rfl, ?_⟩,
    ⟨ofList [3, 3, 1, 1] rfl, ?_⟩⟩
  · rw [isRigidTypeD_ofList_iff [3, 2, 2, 1] (by decide) hs1 rfl,
      isSpecialTypeD_ofList_iff [3, 2, 2, 1] (by decide) hs1 rfl]
    decide
  · rw [isRigidSpecialTypeD_def,
      isRigidTypeD_ofList_iff [2, 2, 1, 1, 1, 1] (by decide) hs2 rfl,
      isSpecialTypeD_ofList_iff [2, 2, 1, 1, 1, 1] (by decide) hs2 rfl]
    decide
  · rw [isSpecialTypeD_ofList_iff [3, 3, 1, 1] (by decide) hs3 rfl,
      isRigidTypeD_ofList_iff [3, 3, 1, 1] (by decide) hs3 rfl]
    decide


end Papers.arxiv_1711_03463
