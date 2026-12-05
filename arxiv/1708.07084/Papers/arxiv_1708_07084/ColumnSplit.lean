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
# Odd/Even Column Splitting and Symbol Splitting Identities

This module develops the column-parity decomposition of Young diagrams into their odd-column and
even-column subpartitions (`splitOddPart{B,C,D}`, `splitEvenPart{B,C,D}`), establishes rigidity
and specialness preservation across classical types $B_n$, $C_n$, and $D_n$, and proves the
symbol-splitting identities of Section 4.2 of `arXiv:1708.07084v2` (Eqs. (4.13) and (4.14)).

## Main declarations

- **Column-list parity filters and paired-parity structure**:
  `Papers.arxiv_1708_07084.oddColsList`, `Papers.arxiv_1708_07084.evenColsList`,
  `Papers.arxiv_1708_07084.oddColsList_sum_add_evenColsList_sum`,
  `Papers.arxiv_1708_07084.IsPairedCols`.
- **Rank helpers and column-parity subpartitions**:
  `Papers.arxiv_1708_07084.splitOddRankB`, `Papers.arxiv_1708_07084.splitOddPartB`,
  `Papers.arxiv_1708_07084.splitEvenPartB`,
  `Papers.arxiv_1708_07084.splitOddRankC`, `Papers.arxiv_1708_07084.splitOddPartC`,
  `Papers.arxiv_1708_07084.splitEvenPartC`,
  `Papers.arxiv_1708_07084.splitOddRankD`, `Papers.arxiv_1708_07084.splitOddPartD`,
  `Papers.arxiv_1708_07084.splitEvenPartD`.
- **Rigidity/specialness preservation and symbol-splitting identities**:
  `Papers.arxiv_1708_07084.splitOddPartB_isRigidSpecialTypeB`,
  `Papers.arxiv_1708_07084.splitEvenPartB_isRigidSpecialTypeC`,
  `Papers.arxiv_1708_07084.splitOddPartC_isRigidTypeC_oddCols`,
  `Papers.arxiv_1708_07084.splitEvenPartC_isRigidSpecialTypeC`,
  `Papers.arxiv_1708_07084.splitOddPartD_isRigidTypeC_oddCols`,
  `Papers.arxiv_1708_07084.splitEvenPartD_isRigidSpecialTypeD`,
  `Papers.arxiv_1708_07084.symbolB_split_equiv`,
  `Papers.arxiv_1708_07084.symbolC_split_equiv`,
  `Papers.arxiv_1708_07084.symbolD_split_equiv`.

## Source correspondence

- `main.tex` (Bao Shou, *Symbol Invariant of Partition and the
  Construction*, `arXiv:1708.07084v2`, CC0 1.0):
  - Section 4.2 (lines 1571–1600, column-parity splitting $\lambda_{\mathrm{odd}}$,
    $\lambda_{\mathrm{even}}$, and symbol identities Eqs. (4.13) and (4.14)).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1708_07084

open Nat.Partition

/-! ### 1. Odd and even column-length filters and `IsPairedCols` -/

/-- Filter odd column heights from a list `S`. -/
def oddColsList (S : List ℕ) : List ℕ :=
  S.filter (fun x ↦ decide (x % 2 = 1))

theorem oddColsList_def (S : List ℕ) :
    oddColsList S = S.filter (fun x ↦ decide (x % 2 = 1)) := rfl

/-- Filter even column heights from a list `S`. -/
def evenColsList (S : List ℕ) : List ℕ :=
  S.filter (fun x ↦ decide (x % 2 = 0))

theorem evenColsList_def (S : List ℕ) :
    evenColsList S = S.filter (fun x ↦ decide (x % 2 = 0)) := rfl

@[simp]
theorem oddColsList_nil : oddColsList [] = [] := rfl

@[simp]
theorem evenColsList_nil : evenColsList [] = [] := rfl

theorem oddColsList_cons_odd {a : ℕ} (ha : a % 2 = 1) (t : List ℕ) :
    oddColsList (a :: t) = a :: oddColsList t := by
  simp [oddColsList, ha]

theorem oddColsList_cons_even {a : ℕ} (ha : a % 2 = 0) (t : List ℕ) :
    oddColsList (a :: t) = oddColsList t := by
  simp [oddColsList, ha]

theorem evenColsList_cons_even {a : ℕ} (ha : a % 2 = 0) (t : List ℕ) :
    evenColsList (a :: t) = a :: evenColsList t := by
  simp [evenColsList, ha]

theorem evenColsList_cons_odd {a : ℕ} (ha : a % 2 = 1) (t : List ℕ) :
    evenColsList (a :: t) = evenColsList t := by
  simp [evenColsList, ha]

theorem mem_oddColsList_iff {S : List ℕ} {x : ℕ} :
    x ∈ oddColsList S ↔ x ∈ S ∧ Odd x := by
  simp [oddColsList, Nat.odd_iff]

theorem mem_evenColsList_iff {S : List ℕ} {x : ℕ} :
    x ∈ evenColsList S ↔ x ∈ S ∧ Even x := by
  simp [evenColsList, Nat.even_iff]

theorem oddColsList_pairwise_gt {S : List ℕ} (hgt : S.Pairwise (· > ·)) :
    (oddColsList S).Pairwise (· > ·) :=
  hgt.filter _

theorem evenColsList_pairwise_gt {S : List ℕ} (hgt : S.Pairwise (· > ·)) :
    (evenColsList S).Pairwise (· > ·) :=
  hgt.filter _

/-- The sum of odd columns and even columns recovers the total box count `S.sum`. -/
theorem oddColsList_sum_add_evenColsList_sum (S : List ℕ) :
    (oddColsList S).sum + (evenColsList S).sum = S.sum := by
  induction S with
  | nil => simp
  | cons a t ih =>
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · rw [oddColsList_cons_even ha, evenColsList_cons_even ha, List.sum_cons, List.sum_cons]
      omega
    · rw [oddColsList_cons_odd ha, evenColsList_cons_odd ha, List.sum_cons, List.sum_cons]
      omega

/-- Paired-parity column lists (adjacent pairs share parity; an optional final singleton is even).
-/
inductive IsPairedCols : List ℕ → Prop
  | nil : IsPairedCols []
  | single_even (a : ℕ) (ha : a % 2 = 0) : IsPairedCols [a]
  | pair (a b : ℕ) (hab : a % 2 = b % 2) (t : List ℕ) (ht : IsPairedCols t) :
      IsPairedCols (a :: b :: t)

/-- Equivalence between `IsPairedCols L` and explicit adjacent-pair/trailing-singleton parity
conditions. -/
theorem isPairedCols_iff_props (L : List ℕ) :
    IsPairedCols L ↔
      (∀ j : ℕ, 2 * j + 1 < L.length → L.getD (2 * j) 0 % 2 = L.getD (2 * j + 1) 0 % 2) ∧
      (L.length % 2 = 1 → L.getD (L.length - 1) 0 % 2 = 0) := by
  constructor
  · intro h
    induction h with
    | nil => simp
    | single_even a ha =>
      refine ⟨fun j hj ↦ by simp at hj, fun _ ↦ by simpa using ha⟩
    | pair a b hab t ht ih =>
      refine ⟨fun j hj ↦ ?_, fun hlen ↦ ?_⟩
      · rcases j with _ | j
        · simpa using hab
        · have hj' : 2 * j + 1 < t.length := by simp at hj; omega
          have hg1 : (a :: b :: t).getD (2 * (j + 1)) 0 = t.getD (2 * j) 0 := by
            rw [show 2 * (j + 1) = 2 * j + 2 by omega]
            rfl
          have hg2 : (a :: b :: t).getD (2 * (j + 1) + 1) 0 = t.getD (2 * j + 1) 0 := by
            rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega]
            rfl
          rw [hg1, hg2]
          exact ih.1 j hj'
      · have hlen_t : t.length % 2 = 1 := by simp at hlen; omega
        have hpos_t : 1 ≤ t.length := by omega
        have ht_last := ih.2 hlen_t
        have hg : (a :: b :: t).getD ((a :: b :: t).length - 1) 0 = t.getD (t.length - 1) 0 := by
          simp only [List.length_cons]
          rw [show t.length + 1 + 1 - 1 = (t.length - 1) + 2 by omega]
          rfl
        rwa [hg]
  · intro ⟨hpair, hlast⟩
    have haux : ∀ n : ℕ, ∀ M : List ℕ, M.length = n →
        (∀ j : ℕ, 2 * j + 1 < M.length → M.getD (2 * j) 0 % 2 = M.getD (2 * j + 1) 0 % 2) →
        (M.length % 2 = 1 → M.getD (M.length - 1) 0 % 2 = 0) →
        IsPairedCols M := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro M hlen hp hl
        match M with
        | [] => exact .nil
        | [a] =>
          have ha : a % 2 = 0 := by simpa using hl (by simp)
          exact .single_even a ha
        | a :: b :: t =>
          have hab : a % 2 = b % 2 := by simpa using hp 0 (by simp)
          refine .pair a b hab t (ih t.length (by simp [← hlen]) t rfl ?_ ?_)
          · intro j hj
            have h' := hp (j + 1) (by simp; omega)
            have hg1 : (a :: b :: t).getD (2 * (j + 1)) 0 = t.getD (2 * j) 0 := by
              rw [show 2 * (j + 1) = 2 * j + 2 by omega]
              rfl
            have hg2 : (a :: b :: t).getD (2 * (j + 1) + 1) 0 = t.getD (2 * j + 1) 0 := by
              rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega]
              rfl
            rwa [hg1, hg2] at h'
          · intro hlen_t
            have h' := hl (by simp; omega)
            have hpos_t : 1 ≤ t.length := by omega
            have hg : (a :: b :: t).getD ((a :: b :: t).length - 1) 0 =
                t.getD (t.length - 1) 0 := by
              simp only [List.length_cons]
              rw [show t.length + 1 + 1 - 1 = (t.length - 1) + 2 by omega]
              rfl
            rwa [hg] at h'
    exact haux L.length L rfl hpair hlast

private lemma isPairedCols_oddCols_even_len {L : List ℕ} (h : IsPairedCols L) :
    Even (oddColsList L).length := by
  induction h with
  | nil => simp
  | single_even a ha => simp [oddColsList_cons_even ha]
  | pair a b hab t ht ih =>
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · have hb : b % 2 = 0 := by omega
      rw [oddColsList_cons_even ha, oddColsList_cons_even hb]
      exact ih
    · have hb : b % 2 = 1 := by omega
      rw [oddColsList_cons_odd ha, oddColsList_cons_odd hb, List.length_cons, List.length_cons]
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, by omega⟩

private lemma isPairedCols_oddCols_sum_even {L : List ℕ} (h : IsPairedCols L) :
    Even (oddColsList L).sum := by
  have hm := list_sum_mod_two_of_odd (S := oddColsList L) fun _ hx ↦ (mem_oddColsList_iff.mp hx).2
  obtain ⟨k, hk⟩ := isPairedCols_oddCols_even_len h
  exact Nat.even_iff.mpr (by omega)

private lemma isPairedCols_evenCols_sum_even (L : List ℕ) : Even (evenColsList L).sum :=
  list_sum_even_of_even fun _ hx ↦ (mem_evenColsList_iff.mp hx).2

private lemma rcBits_eq_of_colOffsetParity_eq {g₁ g₂ : ClassicalSeries} {i₁ i₂ : ℕ}
    (hc : colOffsetParity g₁ i₁ = colOffsetParity g₂ i₂) (S r : ℕ) :
    rcTopBit g₁ i₁ S r = rcTopBit g₂ i₂ S r ∧
      rcBotBit g₁ i₁ S r = rcBotBit g₂ i₂ S r := by
  rw [rcTopBit_def, rcTopBit_def, rcBotBit_def, rcBotBit_def, hc]
  exact ⟨rfl, rfl⟩

private lemma colOffsetParity_add_two (g : ClassicalSeries) (i : ℕ) :
    colOffsetParity g (i + 2) = colOffsetParity g i := by
  have hlt := colOffsetParity_lt_two g i
  rw [show i + 2 = (i + 1) + 1 by omega, colOffsetParity_succ, colOffsetParity_succ]
  omega

private lemma sum_range_rcBits_cons_cons (g : ClassicalSeries) (j₀ a b : ℕ) (t : List ℕ)
    (r : ℕ) :
    ∑ j ∈ Finset.range (a :: b :: t).length, rcTopBit g (j₀ + j) ((a :: b :: t).getD j 0) r =
        rcTopBit g j₀ a r + rcTopBit g (j₀ + 1) b r +
          ∑ j ∈ Finset.range t.length, rcTopBit g ((j₀ + 2) + j) (t.getD j 0) r ∧
      ∑ j ∈ Finset.range (a :: b :: t).length, rcBotBit g (j₀ + j) ((a :: b :: t).getD j 0) r =
        rcBotBit g j₀ a r + rcBotBit g (j₀ + 1) b r +
          ∑ j ∈ Finset.range t.length, rcBotBit g ((j₀ + 2) + j) (t.getD j 0) r := by
  simp only [List.length_cons]
  rw [show t.length + 1 + 1 = (t.length + 1) + 1 by omega]
  constructor
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hs : ∑ x ∈ Finset.range t.length,
        rcTopBit g (j₀ + (x + 1 + 1)) ((a :: b :: t).getD (x + 1 + 1) 0) r =
        ∑ j ∈ Finset.range t.length, rcTopBit g ((j₀ + 2) + j) (t.getD j 0) r := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hg : (a :: b :: t).getD (j + 1 + 1) 0 = t.getD j 0 := rfl
      rw [hg, show j₀ + (j + 1 + 1) = (j₀ + 2) + j by omega]
    rw [hs]
    simp only [Nat.add_zero, Nat.zero_add]
    have h0 : (a :: b :: t).getD 0 0 = a := rfl
    have h1 : (a :: b :: t).getD 1 0 = b := rfl
    rw [h0, h1]
    omega
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hs : ∑ x ∈ Finset.range t.length,
        rcBotBit g (j₀ + (x + 1 + 1)) ((a :: b :: t).getD (x + 1 + 1) 0) r =
        ∑ j ∈ Finset.range t.length, rcBotBit g ((j₀ + 2) + j) (t.getD j 0) r := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hg : (a :: b :: t).getD (j + 1 + 1) 0 = t.getD j 0 := rfl
      rw [hg, show j₀ + (j + 1 + 1) = (j₀ + 2) + j by omega]
    rw [hs]
    simp only [Nat.add_zero, Nat.zero_add]
    have h0 : (a :: b :: t).getD 0 0 = a := rfl
    have h1 : (a :: b :: t).getD 1 0 = b := rfl
    rw [h0, h1]
    omega

private lemma isPairedCols_rcBits_split {L : List ℕ} (h : IsPairedCols L)
    (g gOdd gEven : ClassicalSeries) (j₀ ko ke r : ℕ)
    (ho : colOffsetParity gOdd ko = colOffsetParity g j₀)
    (he : colOffsetParity gEven ke = colOffsetParity g j₀) :
    ∑ j ∈ Finset.range L.length, rcTopBit g (j₀ + j) (L.getD j 0) r =
        (∑ k ∈ Finset.range (oddColsList L).length,
          rcTopBit gOdd (ko + k) ((oddColsList L).getD k 0) r) +
        (∑ k ∈ Finset.range (evenColsList L).length,
          rcTopBit gEven (ke + k) ((evenColsList L).getD k 0) r) ∧
      ∑ j ∈ Finset.range L.length, rcBotBit g (j₀ + j) (L.getD j 0) r =
        (∑ k ∈ Finset.range (oddColsList L).length,
          rcBotBit gOdd (ko + k) ((oddColsList L).getD k 0) r) +
        (∑ k ∈ Finset.range (evenColsList L).length,
          rcBotBit gEven (ke + k) ((evenColsList L).getD k 0) r) := by
  induction h generalizing j₀ ko ke with
  | nil => simp
  | single_even a ha =>
    rw [oddColsList_cons_even ha, evenColsList_cons_even ha, oddColsList_nil, evenColsList_nil]
    have hb := rcBits_eq_of_colOffsetParity_eq he a r
    simp [hb.1, hb.2]
  | pair a b hab t ht ih =>
    have hc2 : colOffsetParity g (j₀ + 2) = colOffsetParity g j₀ := colOffsetParity_add_two g j₀
    have hcons := sum_range_rcBits_cons_cons g j₀ a b t r
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · have hb : b % 2 = 0 := by omega
      rw [oddColsList_cons_even ha, oddColsList_cons_even hb,
        evenColsList_cons_even ha, evenColsList_cons_even hb]
      have hce2 : colOffsetParity gEven (ke + 2) = colOffsetParity g (j₀ + 2) := by
        rw [colOffsetParity_add_two, hc2, he]
      have hco2 : colOffsetParity gOdd ko = colOffsetParity g (j₀ + 2) := by rw [hc2, ho]
      have ih' := ih (j₀ + 2) ko (ke + 2) hco2 hce2
      have hce_sum := sum_range_rcBits_cons_cons gEven ke a b (evenColsList t) r
      have hb0 := rcBits_eq_of_colOffsetParity_eq he a r
      have hc1 : colOffsetParity gEven (ke + 1) = colOffsetParity g (j₀ + 1) := by
        rw [colOffsetParity_succ, colOffsetParity_succ, he]
      have hb1 := rcBits_eq_of_colOffsetParity_eq hc1 b r
      omega
    · have hb : b % 2 = 1 := by omega
      rw [oddColsList_cons_odd ha, oddColsList_cons_odd hb,
        evenColsList_cons_odd ha, evenColsList_cons_odd hb]
      have hco2 : colOffsetParity gOdd (ko + 2) = colOffsetParity g (j₀ + 2) := by
        rw [colOffsetParity_add_two, hc2, ho]
      have hce2 : colOffsetParity gEven ke = colOffsetParity g (j₀ + 2) := by rw [hc2, he]
      have ih' := ih (j₀ + 2) (ko + 2) ke hco2 hce2
      have hco_sum := sum_range_rcBits_cons_cons gOdd ko a b (oddColsList t) r
      have hb0 := rcBits_eq_of_colOffsetParity_eq ho a r
      have hc1 : colOffsetParity gOdd (ko + 1) = colOffsetParity g (j₀ + 1) := by
        rw [colOffsetParity_succ, colOffsetParity_succ, ho]
      have hb1 := rcBits_eq_of_colOffsetParity_eq hc1 b r
      omega

private lemma head_oddColsList_ge_of_cons_pair {a x y : ℕ} {u : List ℕ}
    (hgt : (a :: x :: y :: u).Pairwise (· > ·)) (hx : x % 2 = 0) (hy : y % 2 = 0)
    (hx_lt : 2 * 0 < (oddColsList u).length) :
    4 ≤ a - (oddColsList u).getD 0 0 := by
  have hmem : (oddColsList u).getD 0 0 ∈ oddColsList u := by
    rw [List.getD_eq_getElem _ _ hx_lt]
    exact List.getElem_mem _
  have hm_u : (oddColsList u).getD 0 0 ∈ u := (mem_oddColsList_iff.mp hmem).1
  have ho_c : Odd ((oddColsList u).getD 0 0) := (mem_oddColsList_iff.mp hmem).2
  have ho_c' : (oddColsList u).getD 0 0 % 2 = 1 := Nat.odd_iff.mp ho_c
  have h1 : a > x := (List.pairwise_cons.mp hgt).1 x List.mem_cons_self
  have h2 : x > y := (List.pairwise_cons.mp (List.pairwise_cons.mp hgt).2).1 y List.mem_cons_self
  have h3 : y > (oddColsList u).getD 0 0 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp hgt).2).2).1 _ hm_u
  omega

private lemma head_evenColsList_ge_of_cons_pair {a x y : ℕ} {u : List ℕ}
    (hgt : (a :: x :: y :: u).Pairwise (· > ·)) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hx_lt : 0 < (evenColsList u).length) :
    4 ≤ a - (evenColsList u).getD 0 0 := by
  have hmem : (evenColsList u).getD 0 0 ∈ evenColsList u := by
    rw [List.getD_eq_getElem _ _ hx_lt]
    exact List.getElem_mem _
  have hm_u : (evenColsList u).getD 0 0 ∈ u := (mem_evenColsList_iff.mp hmem).1
  have he_c : Even ((evenColsList u).getD 0 0) := (mem_evenColsList_iff.mp hmem).2
  have he_c' : (evenColsList u).getD 0 0 % 2 = 0 := Nat.even_iff.mp he_c
  have h1 : a > x := (List.pairwise_cons.mp hgt).1 x List.mem_cons_self
  have h2 : x > y := (List.pairwise_cons.mp (List.pairwise_cons.mp hgt).2).1 y List.mem_cons_self
  have h3 : y > (evenColsList u).getD 0 0 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp hgt).2).2).1 _ hm_u
  omega

private lemma isPairedCols_oddCols_gap4 {L : List ℕ} (h : IsPairedCols L)
    (hgt : L.Pairwise (· > ·))
    (hcross : ∀ p : ℕ, 2 * p + 2 < L.length →
      L.getD (2 * p + 1) 0 % 2 = 1 → L.getD (2 * p + 2) 0 % 2 = 1 →
      4 ≤ L.getD (2 * p + 1) 0 - L.getD (2 * p + 2) 0) :
    ∀ p : ℕ, 2 * p + 2 < (oddColsList L).length →
      4 ≤ (oddColsList L).getD (2 * p + 1) 0 - (oddColsList L).getD (2 * p + 2) 0 := by
  induction h with
  | nil => intro p hp; simp at hp
  | single_even a ha =>
    intro p hp
    rw [oddColsList_cons_even ha, oddColsList_nil] at hp
    simp at hp
  | pair a b hab t ht ih =>
    have hgt_t : t.Pairwise (· > ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp hgt).2).2
    have hcross_t : ∀ p : ℕ, 2 * p + 2 < t.length →
        t.getD (2 * p + 1) 0 % 2 = 1 → t.getD (2 * p + 2) 0 % 2 = 1 →
        4 ≤ t.getD (2 * p + 1) 0 - t.getD (2 * p + 2) 0 := by
      intro p hp h1 h2
      have h' := hcross (p + 1) (by simp only [List.length_cons]; omega)
      have hg1 : (a :: b :: t).getD (2 * (p + 1) + 1) 0 = t.getD (2 * p + 1) 0 := by
        rw [show 2 * (p + 1) + 1 = 2 * p + 3 by omega]; rfl
      have hg2 : (a :: b :: t).getD (2 * (p + 1) + 2) 0 = t.getD (2 * p + 2) 0 := by
        rw [show 2 * (p + 1) + 2 = 2 * p + 4 by omega]; rfl
      rw [hg1, hg2] at h'
      exact h' h1 h2
    have ih' := ih hgt_t hcross_t
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · have hb : b % 2 = 0 := by omega
      rw [oddColsList_cons_even ha, oddColsList_cons_even hb]
      exact ih'
    · have hb : b % 2 = 1 := by omega
      rw [oddColsList_cons_odd ha, oddColsList_cons_odd hb]
      intro p hp
      rcases p with _ | p
      · have hg1 : (a :: b :: oddColsList t).getD (2 * 0 + 1) 0 = b := rfl
        have hg2 : (a :: b :: oddColsList t).getD (2 * 0 + 2) 0 =
            (oddColsList t).getD 0 0 := rfl
        rw [hg1, hg2]
        have hlt_o : 0 < (oddColsList t).length := by simp at hp; omega
        cases ht with
        | nil => simp at hlt_o
        | single_even x hx =>
          rw [oddColsList_cons_even hx, oddColsList_nil] at hlt_o
          simp at hlt_o
        | pair x y hxy u hu =>
          rcases Nat.mod_two_eq_zero_or_one x with hx | hx
          · have hy : y % 2 = 0 := by omega
            rw [oddColsList_cons_even hx, oddColsList_cons_even hy]
            exact head_oddColsList_ge_of_cons_pair (List.pairwise_cons.mp hgt).2 hx hy
              (by rw [oddColsList_cons_even hx, oddColsList_cons_even hy] at hlt_o; exact hlt_o)
          · rw [oddColsList_cons_odd hx]
            have h0 := hcross 0 (by simp) hb hx
            simpa using h0
      · have hg1 : (a :: b :: oddColsList t).getD (2 * (p + 1) + 1) 0 =
            (oddColsList t).getD (2 * p + 1) 0 := by
          rw [show 2 * (p + 1) + 1 = 2 * p + 3 by omega]; rfl
        have hg2 : (a :: b :: oddColsList t).getD (2 * (p + 1) + 2) 0 =
            (oddColsList t).getD (2 * p + 2) 0 := by
          rw [show 2 * (p + 1) + 2 = 2 * p + 4 by omega]; rfl
        rw [hg1, hg2]
        exact ih' p (by simp only [List.length_cons] at hp; omega)

private lemma isPairedCols_evenCols_gap4 {L : List ℕ} (h : IsPairedCols L)
    (hgt : L.Pairwise (· > ·)) (hpos : ∀ x ∈ L, 0 < x)
    (hcross : ∀ p : ℕ, 2 * p + 2 < L.length →
      L.getD (2 * p + 1) 0 % 2 = 0 → L.getD (2 * p + 2) 0 % 2 = 0 →
      4 ≤ L.getD (2 * p + 1) 0 - L.getD (2 * p + 2) 0)
    (hlast : L.length % 2 = 0 → ∀ p : ℕ, 2 * p + 2 = L.length →
      L.getD (2 * p + 1) 0 % 2 = 0 → 4 ≤ L.getD (2 * p + 1) 0) :
    ∀ p : ℕ, 2 * p + 2 ≤ (evenColsList L).length →
      4 ≤ (evenColsList L).getD (2 * p + 1) 0 - (evenColsList L).getD (2 * p + 2) 0 := by
  induction h with
  | nil => intro p hp; simp at hp
  | single_even a ha =>
    intro p hp
    rw [evenColsList_cons_even ha, evenColsList_nil] at hp
    simp only [List.length_cons, List.length_nil] at hp
    omega
  | pair a b hab t ht ih =>
    have hgt_t : t.Pairwise (· > ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp hgt).2).2
    have hpos_t : ∀ x ∈ t, 0 < x := fun x hx ↦
      hpos x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    have hcross_t : ∀ p : ℕ, 2 * p + 2 < t.length →
        t.getD (2 * p + 1) 0 % 2 = 0 → t.getD (2 * p + 2) 0 % 2 = 0 →
        4 ≤ t.getD (2 * p + 1) 0 - t.getD (2 * p + 2) 0 := by
      intro p hp h1 h2
      have h' := hcross (p + 1) (by simp only [List.length_cons]; omega)
      have hg1 : (a :: b :: t).getD (2 * (p + 1) + 1) 0 = t.getD (2 * p + 1) 0 := by
        rw [show 2 * (p + 1) + 1 = 2 * p + 3 by omega]; rfl
      have hg2 : (a :: b :: t).getD (2 * (p + 1) + 2) 0 = t.getD (2 * p + 2) 0 := by
        rw [show 2 * (p + 1) + 2 = 2 * p + 4 by omega]; rfl
      rw [hg1, hg2] at h'
      exact h' h1 h2
    have hlast_t : t.length % 2 = 0 → ∀ p : ℕ, 2 * p + 2 = t.length →
        t.getD (2 * p + 1) 0 % 2 = 0 → 4 ≤ t.getD (2 * p + 1) 0 := by
      intro hlen_t p hp h1
      have h' := hlast (by simp only [List.length_cons]; omega) (p + 1)
        (by simp only [List.length_cons]; omega)
      have hg1 : (a :: b :: t).getD (2 * (p + 1) + 1) 0 = t.getD (2 * p + 1) 0 := by
        rw [show 2 * (p + 1) + 1 = 2 * p + 3 by omega]; rfl
      rw [hg1] at h'
      exact h' h1
    have ih' := ih hgt_t hpos_t hcross_t hlast_t
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · have hb : b % 2 = 0 := by omega
      rw [evenColsList_cons_even ha, evenColsList_cons_even hb]
      intro p hp
      rcases p with _ | p
      · have hg1 : (a :: b :: evenColsList t).getD (2 * 0 + 1) 0 = b := rfl
        have hg2 : (a :: b :: evenColsList t).getD (2 * 0 + 2) 0 =
            (evenColsList t).getD 0 0 := rfl
        rw [hg1, hg2]
        rcases Nat.eq_zero_or_pos (evenColsList t).length with hlen0 | hlen_pos
        · have hnil : evenColsList t = [] := List.eq_nil_of_length_eq_zero hlen0
          rw [hnil]
          simp only [List.getD_nil, Nat.sub_zero]
          cases ht with
          | nil => exact hlast (by simp) 0 rfl (by simpa using hb)
          | single_even x hx =>
            rw [evenColsList_cons_even hx] at hnil
            simp at hnil
          | pair x y hxy u hu =>
            have hx : x % 2 = 1 := by
              by_contra hx0
              have hx' : x % 2 = 0 := by omega
              rw [evenColsList_cons_even hx'] at hnil
              simp at hnil
            have hy : y % 2 = 1 := by omega
            have h1 : b > x := (List.pairwise_cons.mp (List.pairwise_cons.mp hgt).2).1 x
              List.mem_cons_self
            have h2 : x > y := (List.pairwise_cons.mp (List.pairwise_cons.mp
              (List.pairwise_cons.mp hgt).2).2).1 y List.mem_cons_self
            have hy_pos : 0 < y := hpos y (by simp)
            omega
        · cases ht with
          | nil => simp at hlen_pos
          | single_even x hx =>
            rw [evenColsList_cons_even hx, evenColsList_nil]
            have h0 := hcross 0 (by simp) hb hx
            simpa using h0
          | pair x y hxy u hu =>
            rcases Nat.mod_two_eq_zero_or_one x with hx | hx
            · have hy : y % 2 = 0 := by omega
              rw [evenColsList_cons_even hx, evenColsList_cons_even hy]
              have h0 := hcross 0 (by simp) hb hx
              simpa using h0
            · have hy : y % 2 = 1 := by omega
              rw [evenColsList_cons_odd hx, evenColsList_cons_odd hy]
              exact head_evenColsList_ge_of_cons_pair (List.pairwise_cons.mp hgt).2 hx hy
                (by rw [evenColsList_cons_odd hx, evenColsList_cons_odd hy] at hlen_pos
                    exact hlen_pos)
      · have hg1 : (a :: b :: evenColsList t).getD (2 * (p + 1) + 1) 0 =
            (evenColsList t).getD (2 * p + 1) 0 := by
          rw [show 2 * (p + 1) + 1 = 2 * p + 3 by omega]; rfl
        have hg2 : (a :: b :: evenColsList t).getD (2 * (p + 1) + 2) 0 =
            (evenColsList t).getD (2 * p + 2) 0 := by
          rw [show 2 * (p + 1) + 2 = 2 * p + 4 by omega]; rfl
        rw [hg1, hg2]
        exact ih' p (by simp only [List.length_cons] at hp; omega)
    · have hb : b % 2 = 1 := by omega
      rw [evenColsList_cons_odd ha, evenColsList_cons_odd hb]
      exact ih'

/-! ### 2. Column-parity splitting in type $B_n$ (`splitOddPartB`, `splitEvenPartB`, Eq. (4.13)) -/

/-- Odd-column rank `k` of a partition `ν` of `2 * n + 1`: `splitOddPartB` is a partition of
`2 * splitOddRankB ν + 1`. -/
def splitOddRankB {n : ℕ} (ν : (2 * n + 1).Partition) : ℕ :=
  ((oddColsList (ν.conjugate.parts.sort (· ≥ ·))).sum - 1) / 2

theorem splitOddRankB_def {n : ℕ} (ν : (2 * n + 1).Partition) :
    splitOddRankB ν = ((oddColsList (ν.conjugate.parts.sort (· ≥ ·))).sum - 1) / 2 := rfl

/-- Column-list properties for the odd/even column decomposition in type $B_n$. -/
theorem splitB_cols_props {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    let S := ν.conjugate.parts.sort (· ≥ ·)
    let O := oddColsList S
    let E := evenColsList S
    (1 ≤ S.length ∧ Odd (S.getD 0 0) ∧ IsPairedCols S.tail) ∧
      O.Pairwise (· > ·) ∧ (∀ x ∈ O, Odd x) ∧
      O.sum = 2 * splitOddRankB ν + 1 ∧
      (∀ p : ℕ, 2 * p + 1 < O.length → 4 ≤ O.getD (2 * p) 0 - O.getD (2 * p + 1) 0) ∧
      E.Pairwise (· > ·) ∧ (∀ x ∈ E, 0 < x) ∧ (∀ x ∈ E, Even x) ∧
      E.sum = 2 * (n - splitOddRankB ν) ∧
      (∀ p : ℕ, 2 * p + 2 ≤ E.length → 4 ≤ E.getD (2 * p + 1) 0 - E.getD (2 * p + 2) 0) := by
  dsimp only
  set S := ν.conjugate.parts.sort (· ≥ ·) with hS_def
  set O := oddColsList S with hO_def
  set E := evenColsList S with hE_def
  have hS_sum : S.sum = 2 * n + 1 := by rw [hS_def]; exact ν.conjugate.sum_sort_parts
  have hgt : S.Pairwise (· > ·) := by rw [hS_def]; exact no_gaps_conj_pairwise_gt hν.2.1
  have hpos : ∀ x ∈ S, 0 < x := fun x hx ↦
    ν.conjugate.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (hS_def ▸ hx))
  have hm_eq : S.length = (ν.parts.sort (· ≥ ·)).getD 0 0 := by
    rw [hS_def]; exact conjugate_sort_length_eq_head ν
  have hS_ne : S ≠ [] := fun hnil ↦ by rw [hnil, List.sum_nil] at hS_sum; omega
  have hS_pos : 1 ≤ S.length := List.length_pos_iff.mpr hS_ne
  obtain ⟨hodd0, hpairB, hlastB⟩ := prop_Pb hν.1
  have h0_odd : Odd (S.getD 0 0) := by rwa [conjRowLen_def, ← hS_def] at hodd0
  cases hS : S with
  | nil => exact absurd hS hS_ne
  | cons a t =>
    have ha_odd : a % 2 = 1 := by
      rw [hS] at h0_odd
      exact Nat.odd_iff.mp h0_odd
    have ht_paired : IsPairedCols t := by
      rw [isPairedCols_iff_props]
      refine ⟨fun j hj ↦ ?_, fun hlen ↦ ?_⟩
      · have hb := hpairB j
        have hg1 : conjRowLen ν (2 * j + 1) = t.getD (2 * j) 0 := by
          rw [conjRowLen_def, ← hS_def, hS]; rfl
        have hg2 : conjRowLen ν (2 * j + 2) = t.getD (2 * j + 1) 0 := by
          rw [conjRowLen_def, ← hS_def, hS]; rfl
        rwa [hg1, hg2] at hb
      · have hlen_S_ev : Even ((ν.parts.sort (· ≥ ·)).getD 0 0) := by
          rw [← hm_eq, hS, List.length_cons]
          exact Nat.even_iff.mpr (by omega)
        have hm1 : 1 ≤ (ν.parts.sort (· ≥ ·)).getD 0 0 := by rw [← hm_eq]; exact hS_pos
        have hl := hlastB hm1 hlen_S_ev
        have hg : conjRowLen ν ((ν.parts.sort (· ≥ ·)).getD 0 0 - 1) = t.getD (t.length - 1) 0 := by
          rw [conjRowLen_def, ← hS_def, ← hm_eq, hS]
          have hsub : (a :: t).length - 1 = (t.length - 1) + 1 := by
            simp only [List.length_cons]; omega
          rw [hsub]; rfl
        rw [hg] at hl
        exact Nat.even_iff.mp hl
    have hO_eq : O = a :: oddColsList t := by
      rw [hO_def, hS, oddColsList_cons_odd ha_odd]
    have hE_eq : E = evenColsList t := by
      rw [hE_def, hS, evenColsList_cons_odd ha_odd]
    have hO_sum_odd : Odd O.sum := by
      rw [hO_eq, List.sum_cons]
      obtain ⟨k, hk⟩ := isPairedCols_oddCols_sum_even ht_paired
      exact Nat.odd_iff.mpr (by omega)
    have hO_sum_eq : O.sum = 2 * splitOddRankB ν + 1 := by
      rw [splitOddRankB_def, ← hS_def, ← hO_def]
      obtain ⟨k, hk⟩ := hO_sum_odd
      omega
    have hE_sum_eq : E.sum = 2 * (n - splitOddRankB ν) := by
      have htot := oddColsList_sum_add_evenColsList_sum S
      rw [← hO_def, ← hE_def] at htot
      omega
    have hgt_t : t.Pairwise (· > ·) := (List.pairwise_cons.mp (hS ▸ hgt)).2
    have hpos_t : ∀ x ∈ t, 0 < x := fun x hx ↦ hpos x (hS ▸ List.mem_cons_of_mem _ hx)
    have hcross_t : ∀ p : ℕ, 2 * p + 2 < t.length →
        t.getD (2 * p + 1) 0 % 2 = t.getD (2 * p + 2) 0 % 2 →
        4 ≤ t.getD (2 * p + 1) 0 - t.getD (2 * p + 2) 0 := by
      intro p hp hpar
      have hrec := conjRowLen_eq_count_add_succ ν (2 * p + 2)
      rw [show 2 * p + 2 + 1 = 2 * p + 3 by omega, conjRowLen_def, conjRowLen_def,
        ← hS_def, hS] at hrec
      have hg1 : (a :: t).getD (2 * p + 2) 0 = t.getD (2 * p + 1) 0 := by
        rw [show 2 * p + 2 = (2 * p + 1) + 1 by omega]; rfl
      have hg2 : (a :: t).getD (2 * p + 3) 0 = t.getD (2 * p + 2) 0 := by
        rw [show 2 * p + 3 = (2 * p + 2) + 1 by omega]; rfl
      rw [hg1, hg2] at hrec
      have hlt := pairwise_gt_getD_lt hgt_t (show 2 * p + 1 < 2 * p + 2 by omega) hp
      have hne2 : ν.parts.count (2 * p + 3) ≠ 2 := hν.2.2 (2 * p + 3) ⟨p + 1, by omega⟩
      omega
    have hlast_t : t.length % 2 = 0 → ∀ p : ℕ, 2 * p + 2 = t.length →
        t.getD (2 * p + 1) 0 % 2 = 0 → 4 ≤ t.getD (2 * p + 1) 0 := by
      intro _ p hp hev
      have hrec := conjRowLen_eq_count_add_succ ν (2 * p + 2)
      have h0 : conjRowLen ν (2 * p + 2 + 1) = 0 := by
        rw [conjRowLen_def, ← hS_def, hS,
          show 2 * p + 2 + 1 = (a :: t).length by simp only [List.length_cons]; omega]
        exact List.getD_eq_default (a :: t) 0 le_rfl
      rw [h0, add_zero, conjRowLen_def, ← hS_def, hS] at hrec
      have hg : (a :: t).getD (2 * p + 2) 0 = t.getD (2 * p + 1) 0 := by
        rw [show 2 * p + 2 = (2 * p + 1) + 1 by omega]; rfl
      rw [hg] at hrec
      have hne2 : ν.parts.count (2 * p + 2 + 1) ≠ 2 := hν.2.2 (2 * p + 3) ⟨p + 1, by omega⟩
      have hpos_v : 0 < t.getD (2 * p + 1) 0 := by
        rw [List.getD_eq_getElem t 0 (by omega)]
        exact hpos_t _ (List.getElem_mem _)
      omega
    have hO_gap : ∀ p : ℕ, 2 * p + 1 < O.length →
        4 ≤ O.getD (2 * p) 0 - O.getD (2 * p + 1) 0 := by
      rw [hO_eq]
      intro p hp
      rcases p with _ | p
      · have hg1 : (a :: oddColsList t).getD 0 0 = a := rfl
        have hg2 : (a :: oddColsList t).getD 1 0 = (oddColsList t).getD 0 0 := rfl
        rw [hg1, hg2]
        have hlt_o : 0 < (oddColsList t).length := by simp at hp; omega
        cases ht_paired with
        | nil => simp at hlt_o
        | single_even x hx =>
          rw [oddColsList_cons_even hx, oddColsList_nil] at hlt_o; simp at hlt_o
        | pair x y hxy u hu =>
          rcases Nat.mod_two_eq_zero_or_one x with hx | hx
          · have hy : y % 2 = 0 := by omega
            rw [oddColsList_cons_even hx, oddColsList_cons_even hy]
            have hgt' : (a :: x :: y :: u).Pairwise (· > ·) := hS ▸ hgt
            exact head_oddColsList_ge_of_cons_pair hgt' hx hy
              (by rw [oddColsList_cons_even hx, oddColsList_cons_even hy] at hlt_o; exact hlt_o)
          · rw [oddColsList_cons_odd hx]
            have hrec := conjRowLen_eq_count_add_succ ν 0
            rw [conjRowLen_def, conjRowLen_def, ← hS_def, hS] at hrec
            have hgt' : (a :: x :: y :: u).Pairwise (· > ·) := hS ▸ hgt
            have hlt0 : x < a := (List.pairwise_cons.mp hgt').1 x List.mem_cons_self
            have hS0 : (a :: x :: y :: u).getD 0 0 = a := rfl
            have hS1 : (a :: x :: y :: u).getD 1 0 = x := rfl
            rw [Nat.zero_add, hS0, hS1] at hrec
            have hne2 : ν.parts.count 1 ≠ 2 := hν.2.2 1 ⟨0, by omega⟩
            have hg0' : (x :: oddColsList (y :: u)).getD 0 0 = x := rfl
            rw [hg0']
            omega
      · have hg1 : (a :: oddColsList t).getD (2 * (p + 1)) 0 =
            (oddColsList t).getD (2 * p + 1) 0 := by
          rw [show 2 * (p + 1) = 2 * p + 2 by omega]; rfl
        have hg2 : (a :: oddColsList t).getD (2 * (p + 1) + 1) 0 =
            (oddColsList t).getD (2 * p + 2) 0 := by
          rw [show 2 * (p + 1) + 1 = 2 * p + 3 by omega]; rfl
        rw [hg1, hg2]
        exact isPairedCols_oddCols_gap4 ht_paired hgt_t
          (fun q hq h1 h2 ↦ hcross_t q hq (by omega)) p (by simp at hp; omega)
    have hE_gap : ∀ p : ℕ, 2 * p + 2 ≤ E.length →
        4 ≤ E.getD (2 * p + 1) 0 - E.getD (2 * p + 2) 0 := by
      rw [hE_eq]
      exact isPairedCols_evenCols_gap4 ht_paired hgt_t hpos_t
        (fun q hq h1 h2 ↦ hcross_t q hq (by omega)) hlast_t
    have hgtS : S.Pairwise (· > ·) := hgt
    rw [← hS]
    exact ⟨⟨hS_pos, h0_odd, by rw [hS]; exact ht_paired⟩,
      oddColsList_pairwise_gt hgtS, fun x hx ↦ (mem_oddColsList_iff.mp hx).2, hO_sum_eq, hO_gap,
      evenColsList_pairwise_gt hgtS, fun x hx ↦ hpos x (mem_evenColsList_iff.mp hx).1,
      fun x hx ↦ (mem_evenColsList_iff.mp hx).2, hE_sum_eq, hE_gap⟩

/-- The odd-column subpartition $\lambda_{\mathrm{odd}}$ of a rigid type-$B_n$
partition `ν`. -/
def splitOddPartB {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    (2 * splitOddRankB ν + 1).Partition :=
  partitionOfCols _ (splitB_cols_props hν).2.2.2.1

/-- The even-column subpartition $\lambda_{\mathrm{even}}$ of a rigid type-$B_n$ partition `ν`. -/
def splitEvenPartB {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    (2 * (n - splitOddRankB ν)).Partition :=
  partitionOfCols _ (splitB_cols_props hν).2.2.2.2.2.2.2.2.1

theorem splitOddRankB_le {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    splitOddRankB ν ≤ n := by
  have hd := splitB_cols_props hν
  have htot := oddColsList_sum_add_evenColsList_sum (ν.conjugate.parts.sort (· ≥ ·))
  have hsum := ν.conjugate.sum_sort_parts
  dsimp only at hd
  omega

/-- `splitOddPartB hν` is rigid special of type $B_k$. -/
theorem splitOddPartB_isRigidSpecialTypeB {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsRigidTypeB) : (splitOddPartB hν).IsRigidSpecialTypeB := by
  have hd := splitB_cols_props hν
  exact partitionOfCols_isRigidSpecialTypeB hd.2.1 hd.2.2.1 hd.2.2.2.2.1 hd.2.2.2.1

/-- `splitEvenPartB hν` is rigid special of type $C_{n - k}$. -/
theorem splitEvenPartB_isRigidSpecialTypeC {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsRigidTypeB) : (splitEvenPartB hν).IsRigidSpecialTypeC := by
  have hd := splitB_cols_props hν
  exact partitionOfCols_isRigidSpecialTypeC hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1
    hd.2.2.2.2.2.2.2.2.2 hd.2.2.2.2.2.2.2.2.1

theorem conjRowLen_splitOddPartB {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB)
    (j : ℕ) :
    conjRowLen (splitOddPartB hν) j =
      (oddColsList (ν.conjugate.parts.sort (· ≥ ·))).getD j 0 := by
  have hd := splitB_cols_props hν
  have hpos : ∀ x ∈ oddColsList (ν.conjugate.parts.sort (· ≥ ·)), 0 < x := fun x hx ↦
    (hd.2.2.1 x hx).pos
  rw [splitOddPartB, conjRowLen_partitionOfCols hpos (sortedGE_of_pairwise_gt hd.2.1)]

theorem conjRowLen_splitEvenPartB {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB)
    (j : ℕ) :
    conjRowLen (splitEvenPartB hν) j =
      (evenColsList (ν.conjugate.parts.sort (· ≥ ·))).getD j 0 := by
  have hd := splitB_cols_props hν
  rw [splitEvenPartB, conjRowLen_partitionOfCols hd.2.2.2.2.2.2.1
    (sortedGE_of_pairwise_gt hd.2.2.2.2.2.1)]

/-- Symbol-splitting identity in type $B_n$: the type-$B_n$ symbol of `ν` equals the sum of the
type-$B_k$ symbol of `splitOddPartB hν` and the type-$C_{n-k}$ symbol of `splitEvenPartB hν` up to
leading zeros. -/
theorem symbolB_split_equiv {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    SymbolEquiv (symbolB ν) (symbolB (splitOddPartB hν) + symbolC (splitEvenPartB hν)) := by
  have hB := splitOddPartB_isRigidSpecialTypeB hν
  have hC := splitEvenPartB_isRigidSpecialTypeC hν
  have hd := splitB_cols_props hν
  set S := ν.conjugate.parts.sort (· ≥ ·)
  rw [symbolEquiv_iff_reverse_getD]
  intro r
  rw [(symbolB_reverse_getD hν.1 r).1, (symbolB_reverse_getD hν.1 r).2,
    (reverse_getD_add _ _ r).1, (reverse_getD_add _ _ r).2,
    (symbolB_reverse_getD hB.1.1 r).1, (symbolB_reverse_getD hB.1.1 r).2,
    (symbolC_reverse_getD hC.1.1 r).1, (symbolC_reverse_getD hC.1.1 r).2]
  have hmS : (ν.parts.sort (· ≥ ·)).getD 0 0 = S.length := (conjugate_sort_length_eq_head ν).symm
  have hmO : ((splitOddPartB hν).parts.sort (· ≥ ·)).getD 0 0 = (oddColsList S).length := by
    rw [← conjugate_sort_length_eq_head, splitOddPartB, partitionOfCols_conjugate]
    rw [sort_ofList_of_sortedGE_pos _ (fun x hx ↦ (hd.2.2.1 x hx).pos)
      (sortedGE_of_pairwise_gt hd.2.1)]
  have hmE : ((splitEvenPartB hν).parts.sort (· ≥ ·)).getD 0 0 = (evenColsList S).length := by
    rw [← conjugate_sort_length_eq_head, splitEvenPartB, partitionOfCols_conjugate]
    rw [sort_ofList_of_sortedGE_pos _ hd.2.2.2.2.2.2.1
      (sortedGE_of_pairwise_gt hd.2.2.2.2.2.1)]
  rw [hmS, hmO, hmE]
  have hcongS : ∀ (f : ℕ → ℕ → ℕ),
      ∑ j ∈ Finset.range S.length, f (j + 1) (conjRowLen ν j) =
        ∑ j ∈ Finset.range S.length, f (j + 1) (S.getD j 0) := fun _ ↦ rfl
  have hcongO : ∀ (f : ℕ → ℕ → ℕ),
      ∑ j ∈ Finset.range (oddColsList S).length, f (j + 1) (conjRowLen (splitOddPartB hν) j) =
        ∑ j ∈ Finset.range (oddColsList S).length, f (j + 1) ((oddColsList S).getD j 0) :=
    fun f ↦ Finset.sum_congr rfl fun j _ ↦ by rw [conjRowLen_splitOddPartB hν j]
  have hcongE : ∀ (f : ℕ → ℕ → ℕ),
      ∑ j ∈ Finset.range (evenColsList S).length, f (j + 1) (conjRowLen (splitEvenPartB hν) j) =
        ∑ j ∈ Finset.range (evenColsList S).length, f (j + 1) ((evenColsList S).getD j 0) :=
    fun f ↦ Finset.sum_congr rfl fun j _ ↦ by rw [conjRowLen_splitEvenPartB hν j]
  rw [hcongS (fun i x ↦ rcTopBit .B i x r), hcongS (fun i x ↦ rcBotBit .B i x r),
    hcongO (fun i x ↦ rcTopBit .B i x r), hcongO (fun i x ↦ rcBotBit .B i x r),
    hcongE (fun i x ↦ rcTopBit .C i x r), hcongE (fun i x ↦ rcBotBit .C i x r)]
  cases hS : S with
  | nil =>
    have := hd.1
    change 1 ≤ S.length ∧ _ at this
    rw [hS] at this
    simp at this
  | cons a t =>
    have ha_odd : a % 2 = 1 := by
      have := hd.1.2.1
      change Odd (S.getD 0 0) at this
      rw [hS] at this
      exact Nat.odd_iff.mp (by simpa using this)
    have ht_p : IsPairedCols t := by
      have := hd.1.2.2
      change IsPairedCols S.tail at this
      simpa [hS] using this
    have hO_eq : oddColsList (a :: t) = a :: oddColsList t := oddColsList_cons_odd ha_odd t
    have hE_eq : evenColsList (a :: t) = evenColsList t := evenColsList_cons_odd ha_odd t
    rw [hO_eq, hE_eq]
    have hsplit := isPairedCols_rcBits_split ht_p .B .B .C 2 2 1 r
      rfl (by simp [colOffsetParity_B, colOffsetParity_C])
    have hsumS : ∀ f : ℕ → ℕ → ℕ,
        ∑ j ∈ Finset.range (a :: t).length, f (j + 1) ((a :: t).getD j 0) =
          f 1 a + ∑ j ∈ Finset.range t.length, f (2 + j) (t.getD j 0) := fun f ↦ by
      rw [List.length_cons, Finset.sum_range_succ']
      have h0 : (a :: t).getD 0 0 = a := rfl
      rw [h0, Nat.zero_add, add_comm]
      refine congrArg (f 1 a + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hg : (a :: t).getD (j + 1) 0 = t.getD j 0 := rfl
      rw [hg, show j + 1 + 1 = 2 + j by omega]
    have hsumO : ∀ f : ℕ → ℕ → ℕ,
        ∑ j ∈ Finset.range (a :: oddColsList t).length,
            f (j + 1) ((a :: oddColsList t).getD j 0) =
          f 1 a + ∑ j ∈ Finset.range (oddColsList t).length,
            f (2 + j) ((oddColsList t).getD j 0) := fun f ↦ by
      rw [List.length_cons, Finset.sum_range_succ']
      have h0 : (a :: oddColsList t).getD 0 0 = a := rfl
      rw [h0, Nat.zero_add, add_comm]
      refine congrArg (f 1 a + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hg : (a :: oddColsList t).getD (j + 1) 0 = (oddColsList t).getD j 0 := rfl
      rw [hg, show j + 1 + 1 = 2 + j by omega]
    have hsumE : ∀ f : ℕ → ℕ → ℕ,
        ∑ j ∈ Finset.range (evenColsList t).length, f (j + 1) ((evenColsList t).getD j 0) =
          ∑ j ∈ Finset.range (evenColsList t).length, f (1 + j) ((evenColsList t).getD j 0) :=
      fun f ↦ Finset.sum_congr rfl fun j _ ↦ by rw [show j + 1 = 1 + j by omega]
    rw [hsumS (fun i x ↦ rcTopBit .B i x r), hsumS (fun i x ↦ rcBotBit .B i x r),
      hsumO (fun i x ↦ rcTopBit .B i x r), hsumO (fun i x ↦ rcBotBit .B i x r),
      hsumE (fun i x ↦ rcTopBit .C i x r), hsumE (fun i x ↦ rcBotBit .C i x r)]
    omega

/-! ### 3. Column-parity splitting in type $C_n$ (`splitOddPartC`, `splitEvenPartC`) -/

/-- Odd-column rank `k` of a partition `μ` of `2 * n`: `splitOddPartC` is a partition of
`2 * splitOddRankC μ`. -/
def splitOddRankC {n : ℕ} (μ : (2 * n).Partition) : ℕ :=
  (oddColsList (μ.conjugate.parts.sort (· ≥ ·))).sum / 2

theorem splitOddRankC_def {n : ℕ} (μ : (2 * n).Partition) :
    splitOddRankC μ = (oddColsList (μ.conjugate.parts.sort (· ≥ ·))).sum / 2 := rfl

/-- Column-list properties for the odd/even column decomposition in type $C_n$. -/
theorem splitC_cols_props {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    let S := μ.conjugate.parts.sort (· ≥ ·)
    let O := oddColsList S
    let E := evenColsList S
    IsPairedCols S ∧
      O.Pairwise (· > ·) ∧ (∀ x ∈ O, Odd x) ∧
      O.sum = 2 * splitOddRankC μ ∧
      (∀ p : ℕ, 2 * p + 2 < O.length → 4 ≤ O.getD (2 * p + 1) 0 - O.getD (2 * p + 2) 0) ∧
      E.Pairwise (· > ·) ∧ (∀ x ∈ E, 0 < x) ∧ (∀ x ∈ E, Even x) ∧
      E.sum = 2 * (n - splitOddRankC μ) ∧
      (∀ p : ℕ, 2 * p + 2 ≤ E.length → 4 ≤ E.getD (2 * p + 1) 0 - E.getD (2 * p + 2) 0) := by
  dsimp only
  set S := μ.conjugate.parts.sort (· ≥ ·) with hS_def
  set O := oddColsList S with hO_def
  set E := evenColsList S with hE_def
  have hS_sum : S.sum = 2 * n := by rw [hS_def]; exact μ.conjugate.sum_sort_parts
  have hgt : S.Pairwise (· > ·) := by rw [hS_def]; exact no_gaps_conj_pairwise_gt hμ.2.1
  have hpos : ∀ x ∈ S, 0 < x := fun x hx ↦
    μ.conjugate.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (hS_def ▸ hx))
  have hm_eq : S.length = (μ.parts.sort (· ≥ ·)).getD 0 0 := by
    rw [hS_def]; exact conjugate_sort_length_eq_head μ
  obtain ⟨hpairC, hlastC⟩ := prop_Pc hμ.1
  have hS_paired : IsPairedCols S := by
    rw [isPairedCols_iff_props]
    refine ⟨fun j _ ↦ ?_, fun hlen ↦ ?_⟩
    · have hp := hpairC j
      rwa [conjRowLen_def, conjRowLen_def, ← hS_def] at hp
    · have hm_odd : Odd ((μ.parts.sort (· ≥ ·)).getD 0 0) := by
        rw [← hm_eq]; exact Nat.odd_iff.mpr hlen
      have hl := hlastC hm_odd
      rw [conjRowLen_def, ← hS_def, ← hm_eq] at hl
      exact Nat.even_iff.mp hl
  have hO_sum_even : Even O.sum := isPairedCols_oddCols_sum_even hS_paired
  have hO_sum_eq : O.sum = 2 * splitOddRankC μ := by
    rw [splitOddRankC_def, ← hS_def, ← hO_def]
    obtain ⟨k, hk⟩ := hO_sum_even
    omega
  have hE_sum_eq : E.sum = 2 * (n - splitOddRankC μ) := by
    have htot := oddColsList_sum_add_evenColsList_sum S
    rw [← hO_def, ← hE_def] at htot
    omega
  have hcross : ∀ p : ℕ, 2 * p + 2 < S.length →
      S.getD (2 * p + 1) 0 % 2 = S.getD (2 * p + 2) 0 % 2 →
      4 ≤ S.getD (2 * p + 1) 0 - S.getD (2 * p + 2) 0 := by
    intro p hp hpar
    have hrec := conjRowLen_eq_count_add_succ μ (2 * p + 1)
    rw [show 2 * p + 1 + 1 = 2 * p + 2 by omega, conjRowLen_def, conjRowLen_def, ← hS_def] at hrec
    have hlt := pairwise_gt_getD_lt hgt (show 2 * p + 1 < 2 * p + 2 by omega) hp
    have hne2 : μ.parts.count (2 * p + 2) ≠ 2 := hμ.2.2 (2 * p + 2) ⟨p + 1, by omega⟩
    omega
  have hlast_S : S.length % 2 = 0 → ∀ p : ℕ, 2 * p + 2 = S.length →
      S.getD (2 * p + 1) 0 % 2 = 0 → 4 ≤ S.getD (2 * p + 1) 0 := by
    intro _ p hp hev
    have hrec := conjRowLen_eq_count_add_succ μ (2 * p + 1)
    have h0 : conjRowLen μ (2 * p + 1 + 1) = 0 := by
      rw [conjRowLen_def, ← hS_def, show 2 * p + 1 + 1 = S.length by omega]
      exact List.getD_eq_default S 0 le_rfl
    rw [show 2 * p + 1 + 1 = 2 * p + 2 by omega, show 2 * p + 1 + 1 = 2 * p + 2 by omega] at *
    rw [h0, add_zero, conjRowLen_def, ← hS_def] at hrec
    have hne2 : μ.parts.count (2 * p + 2) ≠ 2 := hμ.2.2 (2 * p + 2) ⟨p + 1, by omega⟩
    have hpos_v : 0 < S.getD (2 * p + 1) 0 := by
      rw [List.getD_eq_getElem S 0 (by omega)]
      exact hpos _ (List.getElem_mem _)
    omega
  refine ⟨hS_paired, oddColsList_pairwise_gt hgt, fun x hx ↦ (mem_oddColsList_iff.mp hx).2,
    hO_sum_eq, isPairedCols_oddCols_gap4 hS_paired hgt (fun q hq h1 h2 ↦ hcross q hq (by omega)),
    evenColsList_pairwise_gt hgt, fun x hx ↦ hpos x (mem_evenColsList_iff.mp hx).1,
    fun x hx ↦ (mem_evenColsList_iff.mp hx).2, hE_sum_eq,
    isPairedCols_evenCols_gap4 hS_paired hgt hpos (fun q hq h1 h2 ↦ hcross q hq (by omega)) hlast_S⟩

/-- The odd-column subpartition $\lambda_{\mathrm{odd}}$ of a rigid type-$C_n$
partition `μ`. -/
def splitOddPartC {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    (2 * splitOddRankC μ).Partition :=
  partitionOfCols _ (splitC_cols_props hμ).2.2.2.1

/-- The even-column subpartition $\lambda_{\mathrm{even}}$ of a rigid type-$C_n$ partition `μ`. -/
def splitEvenPartC {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    (2 * (n - splitOddRankC μ)).Partition :=
  partitionOfCols _ (splitC_cols_props hμ).2.2.2.2.2.2.2.2.1

theorem splitOddRankC_le {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    splitOddRankC μ ≤ n := by
  have hd := splitC_cols_props hμ
  have htot := oddColsList_sum_add_evenColsList_sum (μ.conjugate.parts.sort (· ≥ ·))
  have hsum := μ.conjugate.sum_sort_parts
  omega

/-- `splitOddPartC hμ` is rigid of type $C_k$ with only odd columns. -/
theorem splitOddPartC_isRigidTypeC_oddCols {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    (splitOddPartC hμ).IsRigidTypeC ∧ HasOnlyOddCols (splitOddPartC hμ) := by
  have hd := splitC_cols_props hμ
  exact partitionOfCols_isRigidTypeC_oddCols hd.2.1 hd.2.2.1 hd.2.2.2.2.1 hd.2.2.2.1

/-- `splitEvenPartC hμ` is rigid special of type $C_{n - k}$. -/
theorem splitEvenPartC_isRigidSpecialTypeC {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    (splitEvenPartC hμ).IsRigidSpecialTypeC := by
  have hd := splitC_cols_props hμ
  exact partitionOfCols_isRigidSpecialTypeC hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1
    hd.2.2.2.2.2.2.2.2.2 hd.2.2.2.2.2.2.2.2.1

theorem conjRowLen_splitOddPartC {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) (j : ℕ) :
    conjRowLen (splitOddPartC hμ) j =
      (oddColsList (μ.conjugate.parts.sort (· ≥ ·))).getD j 0 := by
  have hd := splitC_cols_props hμ
  have hpos : ∀ x ∈ oddColsList (μ.conjugate.parts.sort (· ≥ ·)), 0 < x := fun x hx ↦
    (hd.2.2.1 x hx).pos
  rw [splitOddPartC, conjRowLen_partitionOfCols hpos (sortedGE_of_pairwise_gt hd.2.1)]

theorem conjRowLen_splitEvenPartC {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) (j : ℕ) :
    conjRowLen (splitEvenPartC hμ) j =
      (evenColsList (μ.conjugate.parts.sort (· ≥ ·))).getD j 0 := by
  have hd := splitC_cols_props hμ
  rw [splitEvenPartC, conjRowLen_partitionOfCols hd.2.2.2.2.2.2.1
    (sortedGE_of_pairwise_gt hd.2.2.2.2.2.1)]

/-- Symbol-splitting identity in type $C_n$: the type-$C_n$ symbol of `μ` equals the sum of the
type-$C_k$ symbol of `splitOddPartC hμ` and the type-$C_{n-k}$ symbol of `splitEvenPartC hμ` up to
leading zeros. -/
theorem symbolC_split_equiv {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRigidTypeC) :
    SymbolEquiv (symbolC μ) (symbolC (splitOddPartC hμ) + symbolC (splitEvenPartC hμ)) := by
  have hO := splitOddPartC_isRigidTypeC_oddCols hμ
  have hE := splitEvenPartC_isRigidSpecialTypeC hμ
  have hd := splitC_cols_props hμ
  set S := μ.conjugate.parts.sort (· ≥ ·)
  rw [symbolEquiv_iff_reverse_getD]
  intro r
  rw [(symbolC_reverse_getD hμ.1 r).1, (symbolC_reverse_getD hμ.1 r).2,
    (reverse_getD_add _ _ r).1, (reverse_getD_add _ _ r).2,
    (symbolC_reverse_getD hO.1.1 r).1, (symbolC_reverse_getD hO.1.1 r).2,
    (symbolC_reverse_getD hE.1.1 r).1, (symbolC_reverse_getD hE.1.1 r).2]
  have hmS : (μ.parts.sort (· ≥ ·)).getD 0 0 = S.length := (conjugate_sort_length_eq_head μ).symm
  have hmO : ((splitOddPartC hμ).parts.sort (· ≥ ·)).getD 0 0 = (oddColsList S).length := by
    rw [← conjugate_sort_length_eq_head, splitOddPartC, partitionOfCols_conjugate]
    rw [sort_ofList_of_sortedGE_pos _ (fun x hx ↦ (hd.2.2.1 x hx).pos)
      (sortedGE_of_pairwise_gt hd.2.1)]
  have hmE : ((splitEvenPartC hμ).parts.sort (· ≥ ·)).getD 0 0 = (evenColsList S).length := by
    rw [← conjugate_sort_length_eq_head, splitEvenPartC, partitionOfCols_conjugate]
    rw [sort_ofList_of_sortedGE_pos _ hd.2.2.2.2.2.2.1
      (sortedGE_of_pairwise_gt hd.2.2.2.2.2.1)]
  rw [hmS, hmO, hmE]
  have hcongS : ∀ (f : ℕ → ℕ → ℕ),
      ∑ j ∈ Finset.range S.length, f (j + 1) (conjRowLen μ j) =
        ∑ j ∈ Finset.range S.length, f (1 + j) (S.getD j 0) := fun f ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [show j + 1 = 1 + j by omega]; rfl
  have hcongO : ∀ (f : ℕ → ℕ → ℕ),
      ∑ j ∈ Finset.range (oddColsList S).length, f (j + 1) (conjRowLen (splitOddPartC hμ) j) =
        ∑ j ∈ Finset.range (oddColsList S).length, f (1 + j) ((oddColsList S).getD j 0) :=
    fun f ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [show j + 1 = 1 + j by omega, conjRowLen_splitOddPartC hμ j]
  have hcongE : ∀ (f : ℕ → ℕ → ℕ),
      ∑ j ∈ Finset.range (evenColsList S).length, f (j + 1) (conjRowLen (splitEvenPartC hμ) j) =
        ∑ j ∈ Finset.range (evenColsList S).length, f (1 + j) ((evenColsList S).getD j 0) :=
    fun f ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [show j + 1 = 1 + j by omega, conjRowLen_splitEvenPartC hμ j]
  rw [hcongS (fun i x ↦ rcTopBit .C i x r), hcongS (fun i x ↦ rcBotBit .C i x r),
    hcongO (fun i x ↦ rcTopBit .C i x r), hcongO (fun i x ↦ rcBotBit .C i x r),
    hcongE (fun i x ↦ rcTopBit .C i x r), hcongE (fun i x ↦ rcBotBit .C i x r)]
  exact isPairedCols_rcBits_split hd.1 .C .C .C 1 1 1 r rfl rfl

/-! ### 4. Column-parity splitting in type $D_n$ (`splitOddPartD`, `splitEvenPartD`, Eq. (4.14)) -/

/-- Odd-column rank `k` of a partition `μ` of `2 * n`: `splitOddPartD` is a partition of
`2 * splitOddRankD μ`. -/
def splitOddRankD {n : ℕ} (μ : (2 * n).Partition) : ℕ :=
  (oddColsList (μ.conjugate.parts.sort (· ≥ ·))).sum / 2

theorem splitOddRankD_def {n : ℕ} (μ : (2 * n).Partition) :
    splitOddRankD μ = (oddColsList (μ.conjugate.parts.sort (· ≥ ·))).sum / 2 := rfl

/-- Column-list properties for the odd/even column decomposition in type $D_n$. -/
theorem splitD_cols_props {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    let S := μ.conjugate.parts.sort (· ≥ ·)
    let O := oddColsList S
    let E := evenColsList S
    (S = [] ∨ ∃ a t, S = a :: t ∧ Even a ∧ IsPairedCols t) ∧
      O.Pairwise (· > ·) ∧ (∀ x ∈ O, Odd x) ∧
      O.sum = 2 * splitOddRankD μ ∧
      (∀ p : ℕ, 2 * p + 2 < O.length → 4 ≤ O.getD (2 * p + 1) 0 - O.getD (2 * p + 2) 0) ∧
      E.Pairwise (· > ·) ∧ (∀ x ∈ E, 0 < x) ∧ (∀ x ∈ E, Even x) ∧
      E.sum = 2 * (n - splitOddRankD μ) ∧
      (∀ p : ℕ, 2 * p + 1 ≤ E.length → 4 ≤ E.getD (2 * p) 0 - E.getD (2 * p + 1) 0) := by
  dsimp only
  set S := μ.conjugate.parts.sort (· ≥ ·) with hS_def
  set O := oddColsList S with hO_def
  set E := evenColsList S with hE_def
  have hS_sum : S.sum = 2 * n := by rw [hS_def]; exact μ.conjugate.sum_sort_parts
  have hgt : S.Pairwise (· > ·) := by rw [hS_def]; exact no_gaps_conj_pairwise_gt hμ.2.1
  have hpos : ∀ x ∈ S, 0 < x := fun x hx ↦
    μ.conjugate.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (hS_def ▸ hx))
  have hm_eq : S.length = (μ.parts.sort (· ≥ ·)).getD 0 0 := by
    rw [hS_def]; exact conjugate_sort_length_eq_head μ
  obtain ⟨hev0, hpairD, hlastD⟩ := prop_Pd hμ.1
  cases hS : S with
  | nil =>
    have hn0 : n = 0 := by rw [hS, List.sum_nil] at hS_sum; omega
    subst hn0
    have h0r : splitOddRankD μ = 0 := by rw [splitOddRankD_def, ← hS_def, hS]; rfl
    have hO0 : O = [] := by rw [hO_def, hS]; rfl
    have hE0 : E = [] := by rw [hE_def, hS]; rfl
    rw [hO0, hE0, h0r]
    exact ⟨Or.inl rfl, .nil, by simp, rfl, by simp, .nil, by simp, by simp, rfl,
      fun p hp ↦ by simp at hp⟩
  | cons a t =>
    have ha_even : a % 2 = 0 := by
      rw [conjRowLen_def, ← hS_def, hS] at hev0
      exact Nat.even_iff.mp (by simpa using hev0)
    have hS_pos : 1 ≤ S.length := by rw [hS]; simp
    have ht_paired : IsPairedCols t := by
      rw [isPairedCols_iff_props]
      refine ⟨fun j hj ↦ ?_, fun hlen ↦ ?_⟩
      · have hd := hpairD j
        have hg1 : conjRowLen μ (2 * j + 1) = t.getD (2 * j) 0 := by
          rw [conjRowLen_def, ← hS_def, hS]; rfl
        have hg2 : conjRowLen μ (2 * j + 2) = t.getD (2 * j + 1) 0 := by
          rw [conjRowLen_def, ← hS_def, hS]; rfl
        rwa [hg1, hg2] at hd
      · have hlen_S_ev : Even ((μ.parts.sort (· ≥ ·)).getD 0 0) := by
          rw [← hm_eq, hS, List.length_cons]
          exact Nat.even_iff.mpr (by omega)
        have hm1 : 1 ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 := by rw [← hm_eq]; exact hS_pos
        have hl := hlastD hm1 hlen_S_ev
        have hg : conjRowLen μ ((μ.parts.sort (· ≥ ·)).getD 0 0 - 1) = t.getD (t.length - 1) 0 := by
          rw [conjRowLen_def, ← hS_def, ← hm_eq, hS]
          have hsub : (a :: t).length - 1 = (t.length - 1) + 1 := by
            simp only [List.length_cons]; omega
          rw [hsub]; rfl
        rw [hg] at hl
        exact Nat.even_iff.mp hl
    have hO_eq : O = oddColsList t := by
      rw [hO_def, hS, oddColsList_cons_even ha_even]
    have hE_eq : E = a :: evenColsList t := by
      rw [hE_def, hS, evenColsList_cons_even ha_even]
    have hO_sum_even : Even O.sum := by
      rw [hO_eq]
      exact isPairedCols_oddCols_sum_even ht_paired
    have hO_sum_eq : O.sum = 2 * splitOddRankD μ := by
      rw [splitOddRankD_def, ← hS_def, ← hO_def]
      obtain ⟨k, hk⟩ := hO_sum_even
      omega
    have hE_sum_eq : E.sum = 2 * (n - splitOddRankD μ) := by
      have htot := oddColsList_sum_add_evenColsList_sum S
      rw [← hO_def, ← hE_def] at htot
      omega
    have hgt_t : t.Pairwise (· > ·) := (List.pairwise_cons.mp (hS ▸ hgt)).2
    have hpos_t : ∀ x ∈ t, 0 < x := fun x hx ↦ hpos x (hS ▸ List.mem_cons_of_mem _ hx)
    have hcross_t : ∀ p : ℕ, 2 * p + 2 < t.length →
        t.getD (2 * p + 1) 0 % 2 = t.getD (2 * p + 2) 0 % 2 →
        4 ≤ t.getD (2 * p + 1) 0 - t.getD (2 * p + 2) 0 := by
      intro p hp hpar
      have hrec := conjRowLen_eq_count_add_succ μ (2 * p + 2)
      rw [show 2 * p + 2 + 1 = 2 * p + 3 by omega, conjRowLen_def, conjRowLen_def,
        ← hS_def, hS] at hrec
      have hg1 : (a :: t).getD (2 * p + 2) 0 = t.getD (2 * p + 1) 0 := by
        rw [show 2 * p + 2 = (2 * p + 1) + 1 by omega]; rfl
      have hg2 : (a :: t).getD (2 * p + 3) 0 = t.getD (2 * p + 2) 0 := by
        rw [show 2 * p + 3 = (2 * p + 2) + 1 by omega]; rfl
      rw [hg1, hg2] at hrec
      have hlt := pairwise_gt_getD_lt hgt_t (show 2 * p + 1 < 2 * p + 2 by omega) hp
      have hne2 : μ.parts.count (2 * p + 3) ≠ 2 := hμ.2.2 (2 * p + 3) ⟨p + 1, by omega⟩
      omega
    have hlast_t : t.length % 2 = 0 → ∀ p : ℕ, 2 * p + 2 = t.length →
        t.getD (2 * p + 1) 0 % 2 = 0 → 4 ≤ t.getD (2 * p + 1) 0 := by
      intro _ p hp hev
      have hrec := conjRowLen_eq_count_add_succ μ (2 * p + 2)
      have h0 : conjRowLen μ (2 * p + 2 + 1) = 0 := by
        rw [conjRowLen_def, ← hS_def, hS,
          show 2 * p + 2 + 1 = (a :: t).length by simp only [List.length_cons]; omega]
        exact List.getD_eq_default (a :: t) 0 le_rfl
      rw [h0, add_zero, conjRowLen_def, ← hS_def, hS] at hrec
      have hg : (a :: t).getD (2 * p + 2) 0 = t.getD (2 * p + 1) 0 := by
        rw [show 2 * p + 2 = (2 * p + 1) + 1 by omega]; rfl
      rw [hg] at hrec
      have hne2 : μ.parts.count (2 * p + 2 + 1) ≠ 2 := hμ.2.2 (2 * p + 3) ⟨p + 1, by omega⟩
      have hpos_v : 0 < t.getD (2 * p + 1) 0 := by
        rw [List.getD_eq_getElem t 0 (by omega)]
        exact hpos_t _ (List.getElem_mem _)
      omega
    have hO_gap : ∀ p : ℕ, 2 * p + 2 < O.length →
        4 ≤ O.getD (2 * p + 1) 0 - O.getD (2 * p + 2) 0 := by
      rw [hO_eq]
      exact isPairedCols_oddCols_gap4 ht_paired hgt_t (fun q hq h1 h2 ↦ hcross_t q hq (by omega))
    have hE_tail_gap := isPairedCols_evenCols_gap4 ht_paired hgt_t hpos_t
      (fun q hq h1 h2 ↦ hcross_t q hq (by omega)) hlast_t
    have hE_gap : ∀ p : ℕ, 2 * p + 1 ≤ E.length →
        4 ≤ E.getD (2 * p) 0 - E.getD (2 * p + 1) 0 := by
      rw [hE_eq]
      intro p hp
      rcases p with _ | p
      · have hg0 : (a :: evenColsList t).getD 0 0 = a := rfl
        have hg1 : (a :: evenColsList t).getD 1 0 = (evenColsList t).getD 0 0 := rfl
        rw [hg0, hg1]
        rcases Nat.eq_zero_or_pos (evenColsList t).length with hlen0 | hlen_pos
        · have hnil : evenColsList t = [] := List.eq_nil_of_length_eq_zero hlen0
          rw [hnil, List.getD_nil, Nat.sub_zero]
          cases ht_paired with
          | nil =>
            have hrec := conjRowLen_eq_count_add_succ μ 0
            have h0 : conjRowLen μ (0 + 1) = 0 := by
              rw [conjRowLen_def, ← hS_def, hS]
              exact List.getD_eq_default [a] 0 le_rfl
            rw [h0, add_zero, conjRowLen_def, ← hS_def, hS] at hrec
            have hne2 : μ.parts.count 1 ≠ 2 := hμ.2.2 1 ⟨0, by omega⟩
            have ha_pos : 0 < a := hpos a (hS ▸ List.mem_cons_self)
            have hrec_a : a = μ.parts.count 1 := by simpa using hrec
            omega
          | single_even x hx =>
            rw [evenColsList_cons_even hx] at hnil
            simp at hnil
          | pair x y hxy u hu =>
            have hx : x % 2 = 1 := by
              by_contra hx0
              have hx' : x % 2 = 0 := by omega
              rw [evenColsList_cons_even hx'] at hnil
              simp at hnil
            have hgt' : (a :: x :: y :: u).Pairwise (· > ·) := hS ▸ hgt
            have h1 : a > x := (List.pairwise_cons.mp hgt').1 x List.mem_cons_self
            have h2 : x > y := (List.pairwise_cons.mp (List.pairwise_cons.mp hgt').2).1 y
              List.mem_cons_self
            have hy_pos : 0 < y := hpos y (hS ▸ by simp)
            omega
        · cases ht_paired with
          | nil => simp at hlen_pos
          | single_even x hx =>
            rw [evenColsList_cons_even hx, evenColsList_nil]
            have hrec := conjRowLen_eq_count_add_succ μ 0
            rw [conjRowLen_def, conjRowLen_def, ← hS_def, hS] at hrec
            have hgt' : [a, x].Pairwise (· > ·) := hS ▸ hgt
            have hlt0 : x < a := (List.pairwise_cons.mp hgt').1 x List.mem_cons_self
            have hS0 : [a, x].getD 0 0 = a := rfl
            have hS1 : [a, x].getD 1 0 = x := rfl
            rw [Nat.zero_add, hS0, hS1] at hrec
            have hne2 : μ.parts.count 1 ≠ 2 := hμ.2.2 1 ⟨0, by omega⟩
            have hg0' : [x].getD 0 0 = x := rfl
            rw [hg0']
            omega
          | pair x y hxy u hu =>
            rcases Nat.mod_two_eq_zero_or_one x with hx | hx
            · have hy : y % 2 = 0 := by omega
              rw [evenColsList_cons_even hx, evenColsList_cons_even hy]
              have hrec := conjRowLen_eq_count_add_succ μ 0
              rw [conjRowLen_def, conjRowLen_def, ← hS_def, hS] at hrec
              have hgt' : (a :: x :: y :: u).Pairwise (· > ·) := hS ▸ hgt
              have hlt0 : x < a := (List.pairwise_cons.mp hgt').1 x List.mem_cons_self
              have hS0 : (a :: x :: y :: u).getD 0 0 = a := rfl
              have hS1 : (a :: x :: y :: u).getD 1 0 = x := rfl
              rw [Nat.zero_add, hS0, hS1] at hrec
              have hne2 : μ.parts.count 1 ≠ 2 := hμ.2.2 1 ⟨0, by omega⟩
              have hg0' : (x :: y :: evenColsList u).getD 0 0 = x := rfl
              rw [hg0']
              omega
            · have hy : y % 2 = 1 := by omega
              rw [evenColsList_cons_odd hx, evenColsList_cons_odd hy]
              have hgt' : (a :: x :: y :: u).Pairwise (· > ·) := hS ▸ hgt
              exact head_evenColsList_ge_of_cons_pair hgt' hx hy
                (by rw [evenColsList_cons_odd hx, evenColsList_cons_odd hy] at hlen_pos
                    exact hlen_pos)
      · have hg0 : (a :: evenColsList t).getD (2 * (p + 1)) 0 =
            (evenColsList t).getD (2 * p + 1) 0 := by
          rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega]; rfl
        have hg1 : (a :: evenColsList t).getD (2 * (p + 1) + 1) 0 =
            (evenColsList t).getD (2 * p + 2) 0 := by
          rw [show 2 * (p + 1) + 1 = (2 * p + 2) + 1 by omega]; rfl
        rw [hg0, hg1]
        exact hE_tail_gap p (by simp only [List.length_cons] at hp; omega)
    rw [← hS]
    exact ⟨Or.inr ⟨a, t, hS, Nat.even_iff.mpr ha_even, ht_paired⟩,
      oddColsList_pairwise_gt hgt, fun x hx ↦ (mem_oddColsList_iff.mp hx).2, hO_sum_eq, hO_gap,
      evenColsList_pairwise_gt hgt, fun x hx ↦ hpos x (mem_evenColsList_iff.mp hx).1,
      fun x hx ↦ (mem_evenColsList_iff.mp hx).2, hE_sum_eq, hE_gap⟩

/-- The odd-column subpartition $\lambda_{\mathrm{odd}}$ of a rigid type-$D_n$
partition `μ`. -/
def splitOddPartD {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    (2 * splitOddRankD μ).Partition :=
  partitionOfCols _ (splitD_cols_props hμ).2.2.2.1

/-- The even-column subpartition $\lambda_{\mathrm{even}}$ of a rigid type-$D_n$ partition `μ`. -/
def splitEvenPartD {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    (2 * (n - splitOddRankD μ)).Partition :=
  partitionOfCols _ (splitD_cols_props hμ).2.2.2.2.2.2.2.2.1

theorem splitOddRankD_le {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    splitOddRankD μ ≤ n := by
  have hd := splitD_cols_props hμ
  have htot := oddColsList_sum_add_evenColsList_sum (μ.conjugate.parts.sort (· ≥ ·))
  have hsum := μ.conjugate.sum_sort_parts
  dsimp only at hd
  omega

/-- `splitOddPartD hμ` is rigid of type $C_k$ with only odd columns. -/
theorem splitOddPartD_isRigidTypeC_oddCols {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    (splitOddPartD hμ).IsRigidTypeC ∧ HasOnlyOddCols (splitOddPartD hμ) := by
  have hd := splitD_cols_props hμ
  exact partitionOfCols_isRigidTypeC_oddCols hd.2.1 hd.2.2.1 hd.2.2.2.2.1 hd.2.2.2.1

/-- `splitEvenPartD hμ` is rigid special of type $D_{n - k}$. -/
theorem splitEvenPartD_isRigidSpecialTypeD {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    IsRigidSpecialTypeD (splitEvenPartD hμ) := by
  have hd := splitD_cols_props hμ
  exact partitionOfCols_isRigidSpecialTypeD hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1
    hd.2.2.2.2.2.2.2.2.2 hd.2.2.2.2.2.2.2.2.1

theorem conjRowLen_splitOddPartD {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) (j : ℕ) :
    conjRowLen (splitOddPartD hμ) j =
      (oddColsList (μ.conjugate.parts.sort (· ≥ ·))).getD j 0 := by
  have hd := splitD_cols_props hμ
  have hpos : ∀ x ∈ oddColsList (μ.conjugate.parts.sort (· ≥ ·)), 0 < x := fun x hx ↦
    (hd.2.2.1 x hx).pos
  rw [splitOddPartD, conjRowLen_partitionOfCols hpos (sortedGE_of_pairwise_gt hd.2.1)]

theorem conjRowLen_splitEvenPartD {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) (j : ℕ) :
    conjRowLen (splitEvenPartD hμ) j =
      (evenColsList (μ.conjugate.parts.sort (· ≥ ·))).getD j 0 := by
  have hd := splitD_cols_props hμ
  rw [splitEvenPartD, conjRowLen_partitionOfCols hd.2.2.2.2.2.2.1
    (sortedGE_of_pairwise_gt hd.2.2.2.2.2.1)]

/-- Symbol-splitting identity in type $D_n$: the type-$D_n$ symbol of `μ` equals the sum of the
type-$D_{n-k}$ symbol of `splitEvenPartD hμ` and the type-$C_k$ symbol of `splitOddPartD hμ` up to
leading zeros. -/
theorem symbolD_split_equiv {n : ℕ} {μ : (2 * n).Partition} (hμ : IsRigidTypeD μ) :
    SymbolEquiv (symbolD μ) (symbolD (splitEvenPartD hμ) + symbolC (splitOddPartD hμ)) := by
  have hO := splitOddPartD_isRigidTypeC_oddCols hμ
  have hE := splitEvenPartD_isRigidSpecialTypeD hμ
  have hd := splitD_cols_props hμ
  set S := μ.conjugate.parts.sort (· ≥ ·)
  rw [symbolEquiv_iff_reverse_getD]
  intro r
  rw [(symbolD_reverse_getD hμ.1 r).1, (symbolD_reverse_getD hμ.1 r).2,
    (reverse_getD_add _ _ r).1, (reverse_getD_add _ _ r).2,
    (symbolD_reverse_getD hE.1.1 r).1, (symbolD_reverse_getD hE.1.1 r).2,
    (symbolC_reverse_getD hO.1.1 r).1, (symbolC_reverse_getD hO.1.1 r).2]
  have hmS : (μ.parts.sort (· ≥ ·)).getD 0 0 = S.length := (conjugate_sort_length_eq_head μ).symm
  have hmO : ((splitOddPartD hμ).parts.sort (· ≥ ·)).getD 0 0 = (oddColsList S).length := by
    rw [← conjugate_sort_length_eq_head, splitOddPartD, partitionOfCols_conjugate]
    rw [sort_ofList_of_sortedGE_pos _ (fun x hx ↦ (hd.2.2.1 x hx).pos)
      (sortedGE_of_pairwise_gt hd.2.1)]
  have hmE : ((splitEvenPartD hμ).parts.sort (· ≥ ·)).getD 0 0 = (evenColsList S).length := by
    rw [← conjugate_sort_length_eq_head, splitEvenPartD, partitionOfCols_conjugate]
    rw [sort_ofList_of_sortedGE_pos _ hd.2.2.2.2.2.2.1
      (sortedGE_of_pairwise_gt hd.2.2.2.2.2.1)]
  rw [hmS, hmE, hmO]
  have hcongS : ∀ (f : ℕ → ℕ → ℕ),
      ∑ j ∈ Finset.range S.length, f (j + 1) (conjRowLen μ j) =
        ∑ j ∈ Finset.range S.length, f (j + 1) (S.getD j 0) := fun _ ↦ rfl
  have hcongO : ∀ (f : ℕ → ℕ → ℕ),
      ∑ j ∈ Finset.range (oddColsList S).length, f (j + 1) (conjRowLen (splitOddPartD hμ) j) =
        ∑ j ∈ Finset.range (oddColsList S).length, f (j + 1) ((oddColsList S).getD j 0) :=
    fun f ↦ Finset.sum_congr rfl fun j _ ↦ by rw [conjRowLen_splitOddPartD hμ j]
  have hcongE : ∀ (f : ℕ → ℕ → ℕ),
      ∑ j ∈ Finset.range (evenColsList S).length, f (j + 1) (conjRowLen (splitEvenPartD hμ) j) =
        ∑ j ∈ Finset.range (evenColsList S).length, f (j + 1) ((evenColsList S).getD j 0) :=
    fun f ↦ Finset.sum_congr rfl fun j _ ↦ by rw [conjRowLen_splitEvenPartD hμ j]
  rw [hcongS (fun i x ↦ rcTopBit .D i x r), hcongS (fun i x ↦ rcBotBit .D i x r),
    hcongE (fun i x ↦ rcTopBit .D i x r), hcongE (fun i x ↦ rcBotBit .D i x r),
    hcongO (fun i x ↦ rcTopBit .C i x r), hcongO (fun i x ↦ rcBotBit .C i x r)]
  rcases hd.1 with hnil | ⟨a, t, hS_eq, ha_even, ht_p⟩
  · change S = [] at hnil
    simp [hnil]
  · have ha0 : a % 2 = 0 := Nat.even_iff.mp ha_even
    have hS_eq' : S = a :: t := hS_eq
    rw [hS_eq']
    have hE_eq : evenColsList (a :: t) = a :: evenColsList t := evenColsList_cons_even ha0 t
    rw [oddColsList_cons_even ha0, hE_eq]
    have hsplit := isPairedCols_rcBits_split ht_p .D .C .D 2 1 2 r
      (by simp [colOffsetParity_D, colOffsetParity_C]) rfl
    have hsumS : ∀ f : ℕ → ℕ → ℕ,
        ∑ j ∈ Finset.range (a :: t).length, f (j + 1) ((a :: t).getD j 0) =
          f 1 a + ∑ j ∈ Finset.range t.length, f (2 + j) (t.getD j 0) := fun f ↦ by
      rw [List.length_cons, Finset.sum_range_succ']
      have h0 : (a :: t).getD 0 0 = a := rfl
      rw [h0, Nat.zero_add, add_comm]
      refine congrArg (f 1 a + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hg : (a :: t).getD (j + 1) 0 = t.getD j 0 := rfl
      rw [hg, show j + 1 + 1 = 2 + j by omega]
    have hsumE : ∀ f : ℕ → ℕ → ℕ,
        ∑ j ∈ Finset.range (a :: evenColsList t).length,
            f (j + 1) ((a :: evenColsList t).getD j 0) =
          f 1 a + ∑ j ∈ Finset.range (evenColsList t).length,
            f (2 + j) ((evenColsList t).getD j 0) := fun f ↦ by
      rw [List.length_cons, Finset.sum_range_succ']
      have h0 : (a :: evenColsList t).getD 0 0 = a := rfl
      rw [h0, Nat.zero_add, add_comm]
      refine congrArg (f 1 a + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hg : (a :: evenColsList t).getD (j + 1) 0 = (evenColsList t).getD j 0 := rfl
      rw [hg, show j + 1 + 1 = 2 + j by omega]
    have hsumO : ∀ f : ℕ → ℕ → ℕ,
        ∑ j ∈ Finset.range (oddColsList t).length, f (j + 1) ((oddColsList t).getD j 0) =
          ∑ j ∈ Finset.range (oddColsList t).length, f (1 + j) ((oddColsList t).getD j 0) :=
      fun f ↦ Finset.sum_congr rfl fun j _ ↦ by rw [show j + 1 = 1 + j by omega]
    rw [hsumS (fun i x ↦ rcTopBit .D i x r), hsumS (fun i x ↦ rcBotBit .D i x r),
      hsumE (fun i x ↦ rcTopBit .D i x r), hsumE (fun i x ↦ rcBotBit .D i x r),
      hsumO (fun i x ↦ rcTopBit .C i x r), hsumO (fun i x ↦ rcBotBit .C i x r)]
    omega

end Papers.arxiv_1708_07084

