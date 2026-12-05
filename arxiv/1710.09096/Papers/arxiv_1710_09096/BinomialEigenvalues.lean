module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bahman Ahmadi, M.H. Shirdareh Haghighi,
   Ahmad Mokhtar, "Perfect quantum state transfer on the Johnson scheme", arXiv:1710.09096v2,
   https://arxiv.org/abs/1710.09096v2, DOI: https://doi.org/10.1016/j.laa.2019.09.021. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_09096.LucasBinomial

import TauCeti.Data.Nat.Choose.Lucas

/-!
# Parity Sums and Modulo-4 Middle Eigenvalue Differences in $J(2k, k, i)$

Formalization of the second half of the combinatorial and spectral lemmas in Section 3 of Bahman
Ahmadi, M. H. Shirdareh Haghighi, and Ahmad Mokhtar, *Perfect quantum state transfer on the
Johnson scheme* (`arXiv:1710.09096v2`, `main.tex`, lines 427--480),
building on `Papers.arxiv_1710_09096.LucasBinomial`:

1. **Even-indexed binomial square-sum parity** (Lemma 3.14): when $1 \le i < k$,
   $\binom{k}{i}$ and $\binom{k - 1}{i}$ are odd, and $k$ is even, the restricted square sum
   $S = \sum_{\ell \text{ even}} \binom{k - i}{\ell}\binom{i - 2}{k - i - 2 - \ell}^2$ is odd.
2. **Even-$k$ modulo-$4$ eigenvalue difference** (Lemma 3.15):
   $\lambda_{k - i + 2} - \lambda_{k - i} \equiv 2 \pmod{4}$ when $k$ is even and both
   $\binom{k}{i}$ and $\binom{k - 1}{i}$ are odd.
3. **Odd-$k$ modulo-$4$ eigenvalue difference** (Lemma 3.16):
   $\lambda_{k - i + 1} - \lambda_{k - i - 1} \equiv 2 \pmod{4}$ when $k$, $\binom{k}{i}$, and
   $\binom{k - 1}{i}$ are all odd.

## Main declarations

* `Papers.arxiv_1710_09096.odd_sum_even_choose_sq`
* `Papers.arxiv_1710_09096.generalizedJohnsonEigenvalue_sub_modEq_two_of_even`
* `Papers.arxiv_1710_09096.generalizedJohnsonEigenvalue_sub_modEq_two_of_odd`

## Source correspondence

`main.tex` (`arXiv:1710.09096v2`, Section 3, lines 427--480):
* Lemma 3.14 (lines 427--444): `odd_sum_even_choose_sq`.
* Lemma 3.15 (lines 446--473):
  `generalizedJohnsonEigenvalue_sub_modEq_two_of_even`.
* Lemma 3.16 (lines 476--479):
  `generalizedJohnsonEigenvalue_sub_modEq_two_of_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1710_09096

/-! ### 1. Even-Indexed Binomial Square-Sum Parity and Even-`k` Eigenvalue Difference -/

private lemma two_le_of_one_le_of_even {n : ℕ} (hn : 1 ≤ n) (he : Even n) : 2 ≤ n := by
  obtain ⟨m, rfl⟩ := he; omega

private lemma two_le_sub_of_lt_of_even {i k : ℕ} (hik : i < k) (hk : Even k) (hi : Even i) :
    2 ≤ k - i := by
  obtain ⟨a, rfl⟩ := hk; obtain ⟨b, rfl⟩ := hi; omega

private lemma even_of_even_choose_odd {a b : ℕ} (ha : Even a) (hodd : Odd (a.choose b)) :
    Even b := by
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  exact (Nat.not_even_iff_odd.mpr hodd) (even_choose_of_even_of_odd ha hnot)

private lemma int_modEq_sum {α : Type*} {m : ℤ} (s : Finset α) {f g : α → ℤ}
    (h : ∀ x ∈ s, f x ≡ g x [ZMOD m]) :
    (∑ x ∈ s, f x) ≡ (∑ x ∈ s, g x) [ZMOD m] := by
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun x hx ↦ Int.modEq_iff_dvd.mp (h x hx)

private lemma sum_modEq_filter_even {m : ℤ} (n : ℕ) (f : ℕ → ℤ)
    (hodd : ∀ l ∈ Finset.range n, Odd l → m ∣ f l) :
    (∑ l ∈ Finset.range n, f l) ≡ (∑ l ∈ (Finset.range n).filter Even, f l) [ZMOD m] := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) Even f]
  have hz : (∑ l ∈ (Finset.range n).filter (fun l ↦ ¬Even l), f l) ≡ 0 [ZMOD m] := by
    rw [Int.modEq_zero_iff_dvd]
    exact Finset.dvd_sum fun l hl ↦
      hodd l (Finset.mem_filter.mp hl).1 (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hl).2)
  simpa using (Int.ModEq.refl (∑ l ∈ (Finset.range n).filter Even, f l)).add hz

private lemma int_sq_modEq_two (x : ℤ) : x ^ 2 ≡ x [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  rcases Int.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t - 2 * t ^ 2, by ring⟩
  · exact ⟨-2 * t ^ 2 - t, by ring⟩

private lemma int_odd_iff_of_modEq_two {x y : ℤ} (h : x ≡ y [ZMOD 2]) : Odd x ↔ Odd y := by
  rw [Int.odd_iff, Int.odd_iff, show x % 2 = y % 2 from h]

private lemma two_mul_modEq_two_of_odd {x : ℤ} (hx : Odd x) : 2 * x ≡ 2 [ZMOD 4] := by
  obtain ⟨t, rfl⟩ := hx
  rw [Int.modEq_iff_dvd]; exact ⟨-t, by ring⟩

/-- When `1 ≤ i`, `i < k`, `Odd (k.choose i)`, `Odd ((k - 1).choose i)`, and `Even k`, the
even-indexed binomial square sum is odd. -/
theorem odd_sum_even_choose_sq {k i : ℕ} (hi : 1 ≤ i) (hik : i < k)
    (hk_odd : Odd (k.choose i)) (hk1_odd : Odd ((k - 1).choose i)) (hk_even : Even k) :
    Odd (∑ l ∈ (Finset.range (k - i - 2 + 1)).filter Even,
      ((k - i).choose l : ℤ) * ((i - 2).choose (k - i - 2 - l) : ℤ) ^ 2) := by
  have hi_even : Even i := even_of_even_choose_odd hk_even hk_odd
  have hi2 : 2 ≤ i := two_le_of_one_le_of_even hi hi_even
  have hki2 : 2 ≤ k - i := two_le_sub_of_lt_of_even hik hk_even hi_even
  set a := k - i
  set b := i - 2
  have ha_even : Even a := by
    obtain ⟨u, rfl⟩ := hk_even; obtain ⟨v, rfl⟩ := hi_even; exact ⟨u - v, by omega⟩
  have hs1 :
      (∑ l ∈ (Finset.range (a - 2 + 1)).filter Even,
          (a.choose l : ℤ) * (b.choose (a - 2 - l) : ℤ) ^ 2) =
      ∑ l ∈ (Finset.range (a + 1)).filter Even,
        (a.choose l : ℤ) * signedChoose (b : ℕ) (((a - 2 : ℕ) : ℤ) - (l : ℤ)) ^ 2 := by
    calc
      (∑ l ∈ (Finset.range (a - 2 + 1)).filter Even,
          (a.choose l : ℤ) * (b.choose (a - 2 - l) : ℤ) ^ 2) =
        ∑ l ∈ (Finset.range (a - 2 + 1)).filter Even,
          (a.choose l : ℤ) * signedChoose (b : ℕ) (((a - 2 : ℕ) : ℤ) - (l : ℤ)) ^ 2 :=
        Finset.sum_congr rfl fun l hl ↦ by
          have hle : l ≤ a - 2 :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
          rw [show ((a - 2 : ℕ) : ℤ) - (l : ℤ) = ((a - 2 - l : ℕ) : ℤ) by omega,
            signedChoose_natCast_natCast]
      _ = ∑ l ∈ (Finset.range (a + 1)).filter Even,
          (a.choose l : ℤ) * signedChoose (b : ℕ) (((a - 2 : ℕ) : ℤ) - (l : ℤ)) ^ 2 := by
        refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.range_mono (by omega))) ?_
        intro l hl hnot
        rw [Finset.mem_filter, Finset.mem_range] at hl hnot
        simp only [hl.2, and_true, not_lt] at hnot
        rw [signedChoose_of_lt_zero_right (by omega : ((a - 2 : ℕ) : ℤ) - (l : ℤ) < 0)]
        simp
  have hs2 :
      (∑ l ∈ (Finset.range (a + 1)).filter Even,
          (a.choose l : ℤ) * signedChoose (b : ℕ) (((a - 2 : ℕ) : ℤ) - (l : ℤ)) ^ 2) ≡
      ((k - 2).choose i : ℤ) [ZMOD 2] := by
    have hdrop := (sum_modEq_filter_even (m := 2) (a + 1)
      (fun l ↦ (a.choose l : ℤ) * signedChoose (b : ℕ) (((a - 2 : ℕ) : ℤ) - (l : ℤ)) ^ 2)
      fun l _ hl_odd ↦ by
        obtain ⟨c, hc⟩ := even_choose_of_even_of_odd ha_even hl_odd
        exact ⟨(c : ℤ) * signedChoose (b : ℕ) (((a - 2 : ℕ) : ℤ) - (l : ℤ)) ^ 2,
          by rw [hc]; push_cast; ring⟩).symm
    have hsq := int_modEq_sum (Finset.range (a + 1)) fun l _ ↦
      Int.ModEq.mul_left (a.choose l : ℤ)
        (int_sq_modEq_two (signedChoose (b : ℕ) (((a - 2 : ℕ) : ℤ) - (l : ℤ))))
    rw [vandermonde_signedChoose a b (a - 2),
      show a + b = k - 2 by omega,
      ← Nat.choose_symm (by omega : a - 2 ≤ k - 2),
      show k - 2 - (a - 2) = i by omega] at hsq
    exact hdrop.trans hsq
  rw [hs1, int_odd_iff_of_modEq_two hs2, Int.odd_natCast]
  have hpas : (k - 1).choose i = (k - 2).choose (i - 1) + (k - 2).choose i := by
    have hk4 : k - 1 = (k - 2) + 1 := by omega
    have hi1 : i = (i - 1) + 1 := by omega
    conv_lhs => rw [hk4, hi1]
    rw [Nat.choose_succ_succ, show (i - 1).succ = i by omega]
  have hk2_even : Even (k - 2) := by obtain ⟨m, rfl⟩ := hk_even; exact ⟨m - 1, by omega⟩
  have hi1_odd : Odd (i - 1) := by obtain ⟨m, rfl⟩ := hi_even; exact ⟨m - 1, by omega⟩
  obtain ⟨c, hc⟩ := even_choose_of_even_of_odd hk2_even hi1_odd
  obtain ⟨d, hd⟩ := hk1_odd
  exact ⟨d - c, by omega⟩

/-- When `1 ≤ i`, `i < k`, `Odd (k.choose i)`, `Odd ((k - 1).choose i)`, and `Even k`, the middle
eigenvalue difference satisfies `λ_{k - i + 2} - λ_{k - i} ≡ 2 [ZMOD 4]`. -/
theorem generalizedJohnsonEigenvalue_sub_modEq_two_of_even {k i : ℕ} (hi : 1 ≤ i) (hik : i < k)
    (hk_odd : Odd (k.choose i)) (hk1_odd : Odd ((k - 1).choose i)) (hk_even : Even k) :
    AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i (k - i + 2) -
        AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i (k - i) ≡ 2 [ZMOD 4] := by
  have hi_even : Even i := even_of_even_choose_odd hk_even hk_odd
  have hi2 : 2 ≤ i := two_le_of_one_le_of_even hi hi_even
  have hki2 : 2 ≤ k - i := two_le_sub_of_lt_of_even hik hk_even hi_even
  set a := k - i
  set b := i - 2
  have ha_even : Even a := by
    obtain ⟨u, rfl⟩ := hk_even; obtain ⟨v, rfl⟩ := hi_even; exact ⟨u - v, by omega⟩
  have hb_even : Even b := by obtain ⟨v, rfl⟩ := hi_even; exact ⟨v - 1, by omega⟩
  have hb2_even : Even (b + 2) := by rw [show b + 2 = i by omega]; exact hi_even
  rw [generalizedJohnsonEigenvalue_two_mul_eq_sum_nat,
    generalizedJohnsonEigenvalue_two_mul_eq_sum_nat,
    show k - (k - i + 2) = b by omega, show k - (k - i) = b + 2 by omega,
    ← Finset.sum_sub_distrib]
  let term := fun l : ℕ ↦
    (-1 : ℤ) ^ l * ((a + 2).choose l : ℤ) * (b.choose (a - l) : ℤ) ^ 2 -
      (-1 : ℤ) ^ l * (a.choose l : ℤ) * ((b + 2).choose (a - l) : ℤ) ^ 2
  have hdrop := sum_modEq_filter_even (m := 4) (a + 1) term fun l hl hl_odd ↦ by
    have hla : l ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hal_odd : Odd (a - l) := by
      obtain ⟨u, hu⟩ := ha_even; obtain ⟨v, hv⟩ := hl_odd; exact ⟨u - v - 1, by omega⟩
    obtain ⟨c1, hc1⟩ := even_choose_of_even_of_odd hb_even hal_odd
    obtain ⟨c2, hc2⟩ := even_choose_of_even_of_odd hb2_even hal_odd
    refine ⟨(-1 : ℤ) ^ l * ((a + 2).choose l : ℤ) * (c1 : ℤ) ^ 2 -
      (-1 : ℤ) ^ l * (a.choose l : ℤ) * (c2 : ℤ) ^ 2, ?_⟩
    dsimp [term]; rw [hc1, hc2]; push_cast; ring
  have heven_mod :
      (∑ l ∈ (Finset.range (a + 1)).filter Even, term l) ≡
      (∑ l ∈ (Finset.range (a + 1)).filter Even,
        ((a.choose l : ℤ) * signedChoose (b : ℕ) (((a - l : ℕ) : ℤ) - 2) ^ 2 +
          signedChoose (a : ℕ) ((l : ℤ) - 2) * (b.choose (a - l) : ℤ) ^ 2)) [ZMOD 4] := by
    refine int_modEq_sum _ fun l hl ↦ ?_
    have hmem := Finset.mem_filter.mp hl
    have hla : l ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    have hl_even : Even l := hmem.2
    have ha2_eq : ((a + 2).choose l : ℤ) =
        (a.choose l : ℤ) + 2 * signedChoose (a : ℕ) ((l : ℤ) - 1) +
          signedChoose (a : ℕ) ((l : ℤ) - 2) := by
      simpa [← signedChoose_natCast_natCast, add_comm] using
        signedChoose_add_two_left (Nat.cast_nonneg a) (l : ℤ)
    have hb2_eq : ((b + 2).choose (a - l) : ℤ) =
        (b.choose (a - l) : ℤ) + 2 * signedChoose (b : ℕ) (((a - l : ℕ) : ℤ) - 1) +
          signedChoose (b : ℕ) (((a - l : ℕ) : ℤ) - 2) := by
      simpa [← signedChoose_natCast_natCast, add_comm] using
        signedChoose_add_two_left (Nat.cast_nonneg b) ((a - l : ℕ) : ℤ)
    have hal1_even : Even (signedChoose (a : ℕ) ((l : ℤ) - 1)) := by
      rcases eq_or_ne l 0 with rfl | hl0
      · simp
      · have hl1_odd : Odd (l - 1) := by obtain ⟨u, rfl⟩ := hl_even; exact ⟨u - 1, by omega⟩
        rw [show (l : ℤ) - 1 = ((l - 1 : ℕ) : ℤ) by omega, signedChoose_natCast_natCast,
          Int.even_natCast]
        exact even_choose_of_even_of_odd ha_even hl1_odd
    have htriple : Even ((a.choose l : ℤ) * ((b + 2).choose (a - l) : ℤ) *
        signedChoose (b : ℕ) (((a - l : ℕ) : ℤ) - 2)) := by
      have ht := even_triple_signedChoose_of_odd_choose hi hk_odd hla
      have hi_sub : (i : ℤ) - 2 = (b : ℤ) := by omega
      have harg : (k : ℤ) - (i : ℤ) - (l : ℤ) - 2 = ((a - l : ℕ) : ℤ) - 2 := by omega
      have hb2_i : b + 2 = i := by omega
      simpa [hb2_i, hi_sub, harg] using ht
    obtain ⟨q1, hq1⟩ := hal1_even
    obtain ⟨q2, hq2⟩ := htriple
    rw [Int.modEq_iff_dvd]
    dsimp [term]
    rw [hl_even.neg_one_pow, one_mul, one_mul]
    set B := (b.choose (a - l) : ℤ)
    set Y := signedChoose (b : ℕ) (((a - l : ℕ) : ℤ) - 1)
    set Z := signedChoose (b : ℕ) (((a - l : ℕ) : ℤ) - 2)
    have hsq_id : B ^ 2 - ((b + 2).choose (a - l) : ℤ) ^ 2 =
        -2 * ((b + 2).choose (a - l) : ℤ) * Z + Z ^ 2 - 4 * Y * (B + Y) := by
      rw [hb2_eq]; ring
    have hlin :
        ((a.choose l : ℤ) * Z ^ 2 + signedChoose (a : ℕ) ((l : ℤ) - 2) * B ^ 2) -
          (((a + 2).choose l : ℤ) * B ^ 2 -
            (a.choose l : ℤ) * ((b + 2).choose (a - l) : ℤ) ^ 2) =
        -((a.choose l : ℤ) * (B ^ 2 - ((b + 2).choose (a - l) : ℤ) ^ 2 - Z ^ 2) +
          2 * signedChoose (a : ℕ) ((l : ℤ) - 1) * B ^ 2) := by
      rw [ha2_eq]; ring
    rw [hlin, hsq_id]
    have hlin2 :
        -((a.choose l : ℤ) * (-2 * ((b + 2).choose (a - l) : ℤ) * Z + Z ^ 2 - 4 * Y * (B + Y) -
          Z ^ 2) + 2 * signedChoose (a : ℕ) ((l : ℤ) - 1) * B ^ 2) =
        2 * ((a.choose l : ℤ) * ((b + 2).choose (a - l) : ℤ) * Z) +
          4 * ((a.choose l : ℤ) * Y * (B + Y)) -
          2 * signedChoose (a : ℕ) ((l : ℤ) - 1) * B ^ 2 := by ring
    rw [hlin2, hq1, hq2]
    exact ⟨q2 + (a.choose l : ℤ) * Y * (B + Y) - q1 * B ^ 2, by ring⟩
  let S := ∑ l ∈ (Finset.range (a - 2 + 1)).filter Even,
    (a.choose l : ℤ) * (b.choose (a - 2 - l) : ℤ) ^ 2
  have hS1 :
      (∑ l ∈ (Finset.range (a + 1)).filter Even,
        (a.choose l : ℤ) * signedChoose (b : ℕ) (((a - l : ℕ) : ℤ) - 2) ^ 2) = S := by
    symm
    calc
      S = ∑ l ∈ (Finset.range (a - 2 + 1)).filter Even,
          (a.choose l : ℤ) * signedChoose (b : ℕ) (((a - l : ℕ) : ℤ) - 2) ^ 2 :=
        Finset.sum_congr rfl fun l hl ↦ by
          have hle : l ≤ a - 2 :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
          rw [show ((a - l : ℕ) : ℤ) - 2 = ((a - 2 - l : ℕ) : ℤ) by omega,
            signedChoose_natCast_natCast]
      _ = ∑ l ∈ (Finset.range (a + 1)).filter Even,
          (a.choose l : ℤ) * signedChoose (b : ℕ) (((a - l : ℕ) : ℤ) - 2) ^ 2 := by
        refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.range_mono (by omega))) ?_
        intro l hl hnot
        rw [Finset.mem_filter, Finset.mem_range] at hl hnot
        simp only [hl.2, and_true, not_lt] at hnot
        obtain ⟨u, hu⟩ := ha_even
        obtain ⟨v, rfl⟩ := hl.2
        rw [signedChoose_of_lt_zero_right (by omega : ((a - (v + v) : ℕ) : ℤ) - 2 < 0)]
        simp
  have hS2 :
      (∑ l ∈ (Finset.range (a + 1)).filter Even,
        signedChoose (a : ℕ) ((l : ℤ) - 2) * (b.choose (a - l) : ℤ) ^ 2) = S := by
    have h0_mem : 0 ∈ (Finset.range (a + 1)).filter Even :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos a), ⟨0, rfl⟩⟩
    rw [← Finset.add_sum_erase _ _ h0_mem,
      show ((0 : ℕ) : ℤ) - 2 = -2 by ring,
      signedChoose_of_lt_zero_right (by omega : (-2 : ℤ) < 0), zero_mul, zero_add]
    symm
    refine Finset.sum_nbij (fun l ↦ l + 2) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_filter, Finset.mem_range] at hl
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      obtain ⟨v, rfl⟩ := hl.2
      exact ⟨by omega, by omega, ⟨v + 1, by ring⟩⟩
    · intro l1 _ l2 _ h; dsimp only at h; omega
    · intro l hl
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hl
      obtain ⟨v, rfl⟩ := hl.2.2
      refine ⟨v + v - 2, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, ⟨v - 1, by omega⟩⟩
      · dsimp only; omega
    · intro l _
      rw [show ((l + 2 : ℕ) : ℤ) - 2 = (l : ℤ) by push_cast; ring,
        signedChoose_natCast_natCast, show a - (l + 2) = a - 2 - l by omega]
  rw [Finset.sum_add_distrib, hS1, hS2, ← two_mul] at heven_mod
  exact (hdrop.trans heven_mod).trans
    (two_mul_modEq_two_of_odd (odd_sum_even_choose_sq hi hik hk_odd hk1_odd hk_even))

/-! ### 2. Odd-`k` Middle Eigenvalue Difference -/

private def oddCaseParitySum (u v : ℕ) : ℤ :=
  ((u + v).choose v : ℤ) +
    ∑ t ∈ Finset.range (u + 1),
      (u.choose t : ℤ) * (v.choose (u - t) : ℤ) *
        signedChoose (v : ℕ) (((u - t : ℕ) : ℤ) - 1)

private lemma choose_two_mul_add_one_two_mul_add_one_modEq (a b : ℕ) :
    (2 * a + 1).choose (2 * b + 1) ≡ a.choose b [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
    (n := 2 * a + 1) (k := 2 * b + 1)
  simpa [show (2 * a + 1) % 2 = 1 by omega, show (2 * b + 1) % 2 = 1 by omega,
    show (2 * a + 1) / 2 = a by omega, show (2 * b + 1) / 2 = b by omega] using h

private lemma choose_two_mul_add_one_two_mul_modEq (a b : ℕ) :
    (2 * a + 1).choose (2 * b) ≡ a.choose b [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Choose.choose_mul_add_mul_modEq_choose_nat (p := 2) (a := a) (b := b) (c := 1) one_lt_two

private lemma choose_two_mul_two_mul_modEq (a b : ℕ) :
    (2 * a).choose (2 * b) ≡ a.choose b [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Choose.choose_mul_mul_modEq_choose_nat (p := 2) (a := a) (b := b)

private lemma signedChoose_two_mul_add_one_two_mul_sub_one_modEq (v d : ℕ) :
    signedChoose (2 * v + 1 : ℕ) (((2 * d : ℕ) : ℤ) - 1) ≡
      signedChoose (v : ℕ) ((d : ℤ) - 1) [ZMOD 2] := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [show ((2 * d : ℕ) : ℤ) - 1 = ((2 * (d - 1) + 1 : ℕ) : ℤ) by omega,
      show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) by omega,
      signedChoose_natCast_natCast, signedChoose_natCast_natCast]
    exact mod_cast choose_two_mul_add_one_two_mul_add_one_modEq v (d - 1)

private lemma sum_range_two_mul_eq (n : ℕ) (f : ℕ → ℤ) :
    ∑ t ∈ Finset.range (2 * n), f t = ∑ t₁ ∈ Finset.range n, (f (2 * t₁) + f (2 * t₁ + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma sum_range_two_mul_succ_filter_even (u : ℕ) (f : ℕ → ℤ) :
    ∑ t ∈ (Finset.range (2 * u + 1)).filter Even, f t =
      ∑ t₁ ∈ Finset.range (u + 1), f (2 * t₁) := by
  symm
  refine Finset.sum_nbij (fun t₁ ↦ 2 * t₁) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t₁ ht₁
    rw [Finset.mem_range] at ht₁
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ⟨t₁, by ring⟩⟩
  · intro t₁ _ t₂ _ h; dsimp only at h; omega
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨t₁, rfl⟩ := ht.2
    refine ⟨t₁, ?_, by dsimp only; ring⟩
    rw [Finset.mem_coe, Finset.mem_range]; omega

private lemma odd_oddCaseParitySum :
    ∀ v u : ℕ, Odd ((u + v + 1).choose (v + 1)) → Odd (oddCaseParitySum u v) := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro u hodd
    rcases Nat.even_or_odd v with ⟨v₁, rfl⟩ | ⟨v₁, rfl⟩
    · rw [show v₁ + v₁ = 2 * v₁ by ring] at hodd ⊢
      have hu_even : Even u := by
        by_contra hu_not
        obtain ⟨u₁, rfl⟩ := Nat.not_even_iff_odd.mp hu_not
        exact (Nat.not_even_iff_odd.mpr hodd)
          (even_choose_of_even_of_odd ⟨u₁ + v₁ + 1, by ring⟩ ⟨v₁, rfl⟩)
      obtain ⟨u₁, rfl⟩ := hu_even
      rw [show u₁ + u₁ = 2 * u₁ by ring] at hodd ⊢
      have htop_mod := choose_two_mul_add_one_two_mul_add_one_modEq (u₁ + v₁) v₁
      have huv_odd : Odd ((u₁ + v₁).choose v₁) := by
        rw [Nat.odd_iff, ← htop_mod]
        exact Nat.odd_iff.mp
          (by simpa [show 2 * u₁ + 2 * v₁ + 1 = 2 * (u₁ + v₁) + 1 by ring] using hodd)
      have hfirst_odd : Odd (((2 * u₁ + 2 * v₁).choose (2 * v₁) : ℤ)) := by
        rw [Int.odd_natCast, Nat.odd_iff, show 2 * u₁ + 2 * v₁ = 2 * (u₁ + v₁) by ring,
          show (2 * (u₁ + v₁)).choose (2 * v₁) % 2 = (u₁ + v₁).choose v₁ % 2 from
            choose_two_mul_two_mul_modEq (u₁ + v₁) v₁]
        exact Nat.odd_iff.mp huv_odd
      have hsum_even :
          Even (∑ t ∈ Finset.range (2 * u₁ + 1),
            ((2 * u₁).choose t : ℤ) * ((2 * v₁).choose (2 * u₁ - t) : ℤ) *
              signedChoose (2 * v₁ : ℕ) (((2 * u₁ - t : ℕ) : ℤ) - 1)) := by
        rw [even_iff_two_dvd]
        refine Finset.dvd_sum fun t _ ↦ ?_
        let d := 2 * u₁ - t
        change 2 ∣ ((2 * u₁).choose t : ℤ) * ((2 * v₁).choose d : ℤ) *
          signedChoose (2 * v₁ : ℕ) ((d : ℤ) - 1)
        rcases eq_or_ne d 0 with hd0 | hd0
        · rw [hd0]; simp
        · rcases Nat.even_or_odd d with hd_even | hd_odd
          · have hd1_odd : Odd (d - 1) := by obtain ⟨r, hr⟩ := hd_even; exact ⟨r - 1, by omega⟩
            obtain ⟨c, hc⟩ := even_choose_of_even_of_odd (a := 2 * v₁) ⟨v₁, by ring⟩ hd1_odd
            rw [show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) by omega, signedChoose_natCast_natCast, hc]
            exact ⟨((2 * u₁).choose t : ℤ) * ((2 * v₁).choose d : ℤ) * (c : ℤ),
              by push_cast; ring⟩
          · obtain ⟨c, hc⟩ := even_choose_of_even_of_odd (a := 2 * v₁) ⟨v₁, by ring⟩ hd_odd
            rw [hc]
            exact ⟨((2 * u₁).choose t : ℤ) * (c : ℤ) *
              signedChoose (2 * v₁ : ℕ) ((d : ℤ) - 1), by push_cast; ring⟩
      unfold oddCaseParitySum
      obtain ⟨a, ha⟩ := hfirst_odd; obtain ⟨b, hb⟩ := hsum_even
      exact ⟨a + b, by linarith⟩
    · rcases Nat.even_or_odd u with ⟨u₁, rfl⟩ | ⟨u₁, rfl⟩
      · rw [show u₁ + u₁ = 2 * u₁ by ring] at hodd ⊢
        have hih_odd : Odd ((u₁ + v₁ + 1).choose (v₁ + 1)) := by
          have hmod := choose_two_mul_two_mul_modEq (u₁ + v₁ + 1) (v₁ + 1)
          rw [Nat.odd_iff, ← hmod]
          exact Nat.odd_iff.mp
            (by simpa [show 2 * u₁ + (2 * v₁ + 1) + 1 = 2 * (u₁ + v₁ + 1) by ring,
              show 2 * v₁ + 1 + 1 = 2 * (v₁ + 1) by ring] using hodd)
        suffices hcong :
            oddCaseParitySum (2 * u₁) (2 * v₁ + 1) ≡ oddCaseParitySum u₁ v₁ [ZMOD 2] by
          exact (int_odd_iff_of_modEq_two hcong).mpr (ih v₁ (by omega) u₁ hih_odd)
        unfold oddCaseParitySum
        have hc1 : (((2 * u₁ + (2 * v₁ + 1)).choose (2 * v₁ + 1) : ℕ) : ℤ) ≡
            ((u₁ + v₁).choose v₁ : ℤ) [ZMOD 2] := by
          rw [show 2 * u₁ + (2 * v₁ + 1) = 2 * (u₁ + v₁) + 1 by ring]
          exact mod_cast choose_two_mul_add_one_two_mul_add_one_modEq (u₁ + v₁) v₁
        let g := fun t : ℕ ↦ ((2 * u₁).choose t : ℤ) *
          ((2 * v₁ + 1).choose (2 * u₁ - t) : ℤ) *
            signedChoose (2 * v₁ + 1 : ℕ) (((2 * u₁ - t : ℕ) : ℤ) - 1)
        have hdrop := sum_modEq_filter_even (m := 2) (2 * u₁ + 1) g fun t _ ht_odd ↦ by
          obtain ⟨c, hc⟩ := even_choose_of_even_of_odd (a := 2 * u₁) ⟨u₁, by ring⟩ ht_odd
          dsimp [g]; rw [hc]
          exact ⟨(c : ℤ) * ((2 * v₁ + 1).choose (2 * u₁ - t) : ℤ) *
            signedChoose (2 * v₁ + 1 : ℕ) (((2 * u₁ - t : ℕ) : ℤ) - 1), by push_cast; ring⟩
        have heven_t :
            (∑ t ∈ (Finset.range (2 * u₁ + 1)).filter Even, g t) ≡
            (∑ t₁ ∈ Finset.range (u₁ + 1),
              (u₁.choose t₁ : ℤ) * (v₁.choose (u₁ - t₁) : ℤ) *
                signedChoose (v₁ : ℕ) (((u₁ - t₁ : ℕ) : ℤ) - 1)) [ZMOD 2] := by
          rw [sum_range_two_mul_succ_filter_even]
          refine int_modEq_sum _ fun t₁ ht₁ ↦ ?_
          have ht₁_le : t₁ ≤ u₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
          dsimp [g]
          rw [show 2 * u₁ - 2 * t₁ = 2 * (u₁ - t₁) by omega]
          have hm1 : (((2 * u₁).choose (2 * t₁) : ℕ) : ℤ) ≡ (u₁.choose t₁ : ℤ) [ZMOD 2] :=
            mod_cast choose_two_mul_two_mul_modEq u₁ t₁
          have hm2 : (((2 * v₁ + 1).choose (2 * (u₁ - t₁)) : ℕ) : ℤ) ≡
              (v₁.choose (u₁ - t₁) : ℤ) [ZMOD 2] :=
            mod_cast choose_two_mul_add_one_two_mul_modEq v₁ (u₁ - t₁)
          exact (hm1.mul hm2).mul
            (signedChoose_two_mul_add_one_two_mul_sub_one_modEq v₁ (u₁ - t₁))
        exact hc1.add (hdrop.trans heven_t)
      · have hih_odd : Odd ((u₁ + v₁ + 1).choose (v₁ + 1)) := by
          have hmod := choose_two_mul_add_one_two_mul_modEq (u₁ + v₁ + 1) (v₁ + 1)
          rw [Nat.odd_iff, ← hmod]
          exact Nat.odd_iff.mp
            (by simpa [show 2 * u₁ + 1 + (2 * v₁ + 1) + 1 = 2 * (u₁ + v₁ + 1) + 1 by ring,
              show 2 * v₁ + 1 + 1 = 2 * (v₁ + 1) by ring] using hodd)
        suffices hcong :
            oddCaseParitySum (2 * u₁ + 1) (2 * v₁ + 1) ≡ oddCaseParitySum u₁ v₁ [ZMOD 2] by
          exact (int_odd_iff_of_modEq_two hcong).mpr (ih v₁ (by omega) u₁ hih_odd)
        unfold oddCaseParitySum
        have hc1 : (((2 * u₁ + 1 + (2 * v₁ + 1)).choose (2 * v₁ + 1) : ℕ) : ℤ) ≡ 0 [ZMOD 2] := by
          rw [Int.modEq_zero_iff_dvd]
          obtain ⟨c, hc⟩ := even_choose_of_even_of_odd
            (a := 2 * u₁ + 1 + (2 * v₁ + 1)) ⟨u₁ + v₁ + 1, by ring⟩ ⟨v₁, rfl⟩
          exact ⟨c, by rw [hc]; push_cast; ring⟩
        let g := fun t : ℕ ↦ ((2 * u₁ + 1).choose t : ℤ) *
          ((2 * v₁ + 1).choose (2 * u₁ + 1 - t) : ℤ) *
            signedChoose (2 * v₁ + 1 : ℕ) (((2 * u₁ + 1 - t : ℕ) : ℤ) - 1)
        change (((2 * u₁ + 1 + (2 * v₁ + 1)).choose (2 * v₁ + 1) : ℕ) : ℤ) +
          (∑ t ∈ Finset.range (2 * u₁ + 1 + 1), g t) ≡ _ [ZMOD 2]
        rw [show 2 * u₁ + 1 + 1 = 2 * (u₁ + 1) by ring, sum_range_two_mul_eq (u₁ + 1) g,
          Finset.sum_add_distrib]
        have heven_part :
            (∑ t₁ ∈ Finset.range (u₁ + 1), g (2 * t₁)) ≡
              ((u₁ + v₁).choose v₁ : ℤ) [ZMOD 2] := by
          have hterm_mod :
              (∑ t₁ ∈ Finset.range (u₁ + 1), g (2 * t₁)) ≡
              (∑ t₁ ∈ Finset.range (u₁ + 1),
                (u₁.choose t₁ : ℤ) * signedChoose (v₁ : ℕ) ((u₁ : ℤ) - (t₁ : ℤ))) [ZMOD 2] := by
            refine int_modEq_sum _ fun t₁ ht₁ ↦ ?_
            have ht₁_le : t₁ ≤ u₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
            dsimp only [g]
            rw [show 2 * u₁ + 1 - 2 * t₁ = 2 * (u₁ - t₁) + 1 by omega,
              show ((2 * (u₁ - t₁) + 1 : ℕ) : ℤ) - 1 = ((2 * (u₁ - t₁) : ℕ) : ℤ) by omega,
              signedChoose_natCast_natCast,
              show (u₁ : ℤ) - (t₁ : ℤ) = ((u₁ - t₁ : ℕ) : ℤ) by omega,
              signedChoose_natCast_natCast]
            have hm1 : (((2 * u₁ + 1).choose (2 * t₁) : ℕ) : ℤ) ≡ (u₁.choose t₁ : ℤ) [ZMOD 2] :=
              mod_cast choose_two_mul_add_one_two_mul_modEq u₁ t₁
            have hm2 : (((2 * v₁ + 1).choose (2 * (u₁ - t₁) + 1) : ℕ) : ℤ) ≡
                (v₁.choose (u₁ - t₁) : ℤ) [ZMOD 2] :=
              mod_cast choose_two_mul_add_one_two_mul_add_one_modEq v₁ (u₁ - t₁)
            have hm3 : (((2 * v₁ + 1).choose (2 * (u₁ - t₁)) : ℕ) : ℤ) ≡
                (v₁.choose (u₁ - t₁) : ℤ) [ZMOD 2] :=
              mod_cast choose_two_mul_add_one_two_mul_modEq v₁ (u₁ - t₁)
            refine ((hm1.mul hm2).mul hm3).trans ?_
            rw [mul_assoc, ← sq]
            exact Int.ModEq.mul_left _ (int_sq_modEq_two _)
          rw [vandermonde_signedChoose u₁ v₁ u₁,
            ← Nat.choose_symm (Nat.le_add_right u₁ v₁), Nat.add_sub_cancel_left] at hterm_mod
          exact hterm_mod
        have hodd_part :
            (∑ t₁ ∈ Finset.range (u₁ + 1), g (2 * t₁ + 1)) ≡
            (∑ t₁ ∈ Finset.range (u₁ + 1),
              (u₁.choose t₁ : ℤ) * (v₁.choose (u₁ - t₁) : ℤ) *
                signedChoose (v₁ : ℕ) (((u₁ - t₁ : ℕ) : ℤ) - 1)) [ZMOD 2] := by
          refine int_modEq_sum _ fun t₁ ht₁ ↦ ?_
          have ht₁_le : t₁ ≤ u₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
          dsimp [g]
          rw [show 2 * u₁ + 1 - (2 * t₁ + 1) = 2 * (u₁ - t₁) by omega]
          have hm1 : (((2 * u₁ + 1).choose (2 * t₁ + 1) : ℕ) : ℤ) ≡ (u₁.choose t₁ : ℤ) [ZMOD 2] :=
            mod_cast choose_two_mul_add_one_two_mul_add_one_modEq u₁ t₁
          have hm2 : (((2 * v₁ + 1).choose (2 * (u₁ - t₁)) : ℕ) : ℤ) ≡
              (v₁.choose (u₁ - t₁) : ℤ) [ZMOD 2] :=
            mod_cast choose_two_mul_add_one_two_mul_modEq v₁ (u₁ - t₁)
          exact (hm1.mul hm2).mul
            (signedChoose_two_mul_add_one_two_mul_sub_one_modEq v₁ (u₁ - t₁))
        simpa [zero_add] using hc1.add (heven_part.add hodd_part)

private lemma even_pred_of_odd_of_lt {i k : ℕ} (hik : i < k) (hk : Odd k) : Even (k - 1) := by
  obtain ⟨K, rfl⟩ := hk; exact ⟨K, by omega⟩

private lemma neg_one_pow_two_mul_modEq_four (l : ℕ) (x : ℤ) :
    (-1 : ℤ) ^ l * (2 * x) ≡ 2 * x [ZMOD 4] := by
  rw [Int.modEq_iff_dvd]
  rcases Nat.even_or_odd l with hl | hl
  · rw [hl.neg_one_pow, one_mul, sub_self]; exact dvd_zero 4
  · rw [hl.neg_one_pow]; exact ⟨x, by ring⟩

private lemma neg_two_mul_modEq_four (x : ℤ) : -(2 * x) ≡ 2 * x [ZMOD 4] := by
  rw [Int.modEq_iff_dvd]; exact ⟨x, by ring⟩

/-- When `1 ≤ i`, `i < k`, `Odd (k.choose i)`, `Odd ((k - 1).choose i)`, and `Odd k`, the middle
eigenvalue difference satisfies `λ_{k - i + 1} - λ_{k - i - 1} ≡ 2 [ZMOD 4]`. -/
theorem generalizedJohnsonEigenvalue_sub_modEq_two_of_odd {k i : ℕ} (hi : 1 ≤ i) (hik : i < k)
    (hk_odd : Odd (k.choose i)) (hk1_odd : Odd ((k - 1).choose i)) (hk_parity : Odd k) :
    AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i (k - i + 1) -
        AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i (k - i - 1) ≡ 2 [ZMOD 4] := by
  have hk1_even : Even (k - 1) := even_pred_of_odd_of_lt hik hk_parity
  have hi_even : Even i := even_of_even_choose_odd hk1_even hk1_odd
  have hi2 : 2 ≤ i := two_le_of_one_le_of_even hi hi_even
  let I := i / 2
  let K := (k - 1) / 2
  have hi_eq : i = 2 * I := by obtain ⟨m, hm⟩ := hi_even; omega
  have hk_eq : k = 2 * K + 1 := by obtain ⟨m, hm⟩ := hk_parity; omega
  have hI1 : 1 ≤ I := by omega
  have hIK : I ≤ K := by omega
  let u := K - I
  let v := I - 1
  have huv_odd : Odd ((u + v + 1).choose (v + 1)) := by
    rw [show u + v + 1 = K by omega, show v + 1 = I by omega]
    have hmod := choose_two_mul_add_one_two_mul_modEq K I
    rw [Nat.odd_iff, ← hmod, ← hk_eq, ← hi_eq]
    exact Nat.odd_iff.mp hk_odd
  let a := 2 * u
  let b := 2 * v + 1
  rw [generalizedJohnsonEigenvalue_two_mul_eq_sum_nat,
    generalizedJohnsonEigenvalue_two_mul_eq_sum_nat,
    show k - (k - i + 1) = b by omega, show k - (k - i - 1) = b + 2 by omega,
    show k - i + 1 = a + 2 by omega, show k - i - 1 = a by omega,
    show k - i = a + 1 by omega, ← Finset.sum_sub_distrib]
  have hrew :
      (∑ l ∈ Finset.range (a + 1 + 1),
        ((-1 : ℤ) ^ l * ((a + 2).choose l : ℤ) * (b.choose (a + 1 - l) : ℤ) ^ 2 -
          (-1 : ℤ) ^ l * (a.choose l : ℤ) * ((b + 2).choose (a + 1 - l) : ℤ) ^ 2)) =
      ∑ l ∈ Finset.range (a + 2),
        ((-1 : ℤ) ^ l * signedChoose ((a : ℤ) + 2) (l : ℤ) *
            signedChoose (b : ℕ) ((a : ℤ) + 1 - (l : ℤ)) ^ 2 -
          (-1 : ℤ) ^ l * signedChoose (a : ℕ) (l : ℤ) *
            signedChoose ((b : ℤ) + 2) ((a : ℤ) + 1 - (l : ℤ)) ^ 2) :=
    Finset.sum_congr rfl fun l hl ↦ by
      have hla1 : l ≤ a + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [show (a : ℤ) + 1 - (l : ℤ) = ((a + 1 - l : ℕ) : ℤ) by omega,
        show (a : ℤ) + 2 = ((a + 2 : ℕ) : ℤ) by push_cast; rfl,
        show (b : ℤ) + 2 = ((b + 2 : ℕ) : ℤ) by push_cast; rfl,
        signedChoose_natCast_natCast, signedChoose_natCast_natCast,
        signedChoose_natCast_natCast, signedChoose_natCast_natCast]
  rw [hrew]
  have hstep1 :
      (∑ l ∈ Finset.range (a + 2),
        ((-1 : ℤ) ^ l * signedChoose ((a : ℤ) + 2) (l : ℤ) *
            signedChoose (b : ℕ) ((a : ℤ) + 1 - (l : ℤ)) ^ 2 -
          (-1 : ℤ) ^ l * signedChoose (a : ℕ) (l : ℤ) *
            signedChoose ((b : ℤ) + 2) ((a : ℤ) + 1 - (l : ℤ)) ^ 2)) ≡
      (∑ l ∈ Finset.range (a + 2),
        (2 * (signedChoose (a : ℕ) ((l : ℤ) - 1) *
            signedChoose (b : ℕ) ((a : ℤ) + 1 - (l : ℤ)) ^ 2 +
            signedChoose (a : ℕ) (l : ℤ) * signedChoose (b : ℕ) ((a : ℤ) + 1 - (l : ℤ)) *
              signedChoose (b : ℕ) ((a : ℤ) - 1 - (l : ℤ))) +
          ((-1 : ℤ) ^ l * signedChoose (a : ℕ) ((l : ℤ) - 2) *
              signedChoose (b : ℕ) ((a : ℤ) + 1 - (l : ℤ)) ^ 2 -
            (-1 : ℤ) ^ l * signedChoose (a : ℕ) (l : ℤ) *
              signedChoose (b : ℕ) ((a : ℤ) - 1 - (l : ℤ)) ^ 2))) [ZMOD 4] := by
    refine int_modEq_sum _ fun l _ ↦ ?_
    set m : ℤ := (a : ℤ) + 1 - (l : ℤ)
    have hm2 : m - 2 = (a : ℤ) - 1 - (l : ℤ) := by dsimp [m]; ring
    have ha_pas := signedChoose_add_two_left (Nat.cast_nonneg a) (l : ℤ)
    have hb_pas := signedChoose_add_two_left (Nat.cast_nonneg b) m
    set A0 := signedChoose (a : ℕ) (l : ℤ)
    set A1 := signedChoose (a : ℕ) ((l : ℤ) - 1)
    set A2 := signedChoose (a : ℕ) ((l : ℤ) - 2)
    set B0 := signedChoose (b : ℕ) m
    set B1 := signedChoose (b : ℕ) (m - 1)
    set B2 := signedChoose (b : ℕ) (m - 2)
    have hb_sq : signedChoose ((b : ℤ) + 2) m ^ 2 ≡ B0 ^ 2 + 2 * B0 * B2 + B2 ^ 2 [ZMOD 4] := by
      rw [hb_pas, Int.modEq_iff_dvd]; exact ⟨-B1 * (B0 + B1 + B2), by ring⟩
    have hlhs :
        (-1 : ℤ) ^ l * signedChoose ((a : ℤ) + 2) (l : ℤ) * B0 ^ 2 -
          (-1 : ℤ) ^ l * A0 * signedChoose ((b : ℤ) + 2) m ^ 2 ≡
        (-1 : ℤ) ^ l * (A0 + 2 * A1 + A2) * B0 ^ 2 -
          (-1 : ℤ) ^ l * A0 * (B0 ^ 2 + 2 * B0 * B2 + B2 ^ 2) [ZMOD 4] := by
      rw [ha_pas]; exact (Int.ModEq.refl _).sub (Int.ModEq.mul_left _ hb_sq)
    have halg :
        (-1 : ℤ) ^ l * (A0 + 2 * A1 + A2) * B0 ^ 2 -
          (-1 : ℤ) ^ l * A0 * (B0 ^ 2 + 2 * B0 * B2 + B2 ^ 2) =
        (-1 : ℤ) ^ l * (2 * (A1 * B0 ^ 2)) + -((-1 : ℤ) ^ l * (2 * (A0 * B0 * B2))) +
          ((-1 : ℤ) ^ l * A2 * B0 ^ 2 - (-1 : ℤ) ^ l * A0 * B2 ^ 2) := by ring
    have hrhs :
        2 * (A1 * B0 ^ 2) + 2 * (A0 * B0 * B2) +
          ((-1 : ℤ) ^ l * A2 * B0 ^ 2 - (-1 : ℤ) ^ l * A0 * B2 ^ 2) =
        2 * (A1 * B0 ^ 2 + A0 * B0 * B2) +
          ((-1 : ℤ) ^ l * A2 * B0 ^ 2 - (-1 : ℤ) ^ l * A0 * B2 ^ 2) := by ring
    have hsign1 := neg_one_pow_two_mul_modEq_four l (A1 * B0 ^ 2)
    have hsign2 :
        -((-1 : ℤ) ^ l * (2 * (A0 * B0 * B2))) ≡ 2 * (A0 * B0 * B2) [ZMOD 4] :=
      (neg_one_pow_two_mul_modEq_four l (A0 * B0 * B2)).neg.trans
        (neg_two_mul_modEq_four (A0 * B0 * B2))
    rw [← hm2]
    change (-1 : ℤ) ^ l * signedChoose ((a : ℤ) + 2) (l : ℤ) * B0 ^ 2 -
        (-1 : ℤ) ^ l * A0 * signedChoose ((b : ℤ) + 2) m ^ 2 ≡
      2 * (A1 * B0 ^ 2 + A0 * B0 * B2) +
        ((-1 : ℤ) ^ l * A2 * B0 ^ 2 - (-1 : ℤ) ^ l * A0 * B2 ^ 2) [ZMOD 4]
    refine hlhs.trans ?_
    rw [halg, ← hrhs]
    exact (hsign1.add hsign2).add (Int.ModEq.refl _)
  have htel :
      (∑ l ∈ Finset.range (a + 2),
        ((-1 : ℤ) ^ l * signedChoose (a : ℕ) ((l : ℤ) - 2) *
            signedChoose (b : ℕ) ((a : ℤ) + 1 - (l : ℤ)) ^ 2 -
          (-1 : ℤ) ^ l * signedChoose (a : ℕ) (l : ℤ) *
            signedChoose (b : ℕ) ((a : ℤ) - 1 - (l : ℤ)) ^ 2)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have hleft :
        (∑ l ∈ Finset.range (a + 2),
          (-1 : ℤ) ^ l * signedChoose (a : ℕ) ((l : ℤ) - 2) *
            signedChoose (b : ℕ) ((a : ℤ) + 1 - (l : ℤ)) ^ 2) =
        ∑ r ∈ Finset.range a,
          (-1 : ℤ) ^ r * signedChoose (a : ℕ) (r : ℤ) *
            signedChoose (b : ℕ) ((a : ℤ) - 1 - (r : ℤ)) ^ 2 := by
      rw [show a + 2 = a + 1 + 1 from rfl, Finset.sum_range_succ', Finset.sum_range_succ',
        show ((0 : ℕ) : ℤ) - 2 = -2 by ring, show ((0 + 1 : ℕ) : ℤ) - 2 = -1 by ring,
        signedChoose_of_lt_zero_right (by omega : (-2 : ℤ) < 0),
        signedChoose_of_lt_zero_right (by omega : (-1 : ℤ) < 0)]
      simp only [mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show (-1 : ℤ) ^ (r + 1 + 1) = (-1 : ℤ) ^ r by rw [pow_succ, pow_succ]; ring,
        show ((r + 1 + 1 : ℕ) : ℤ) - 2 = (r : ℤ) by push_cast; ring,
        show (a : ℤ) + 1 - ((r + 1 + 1 : ℕ) : ℤ) = (a : ℤ) - 1 - (r : ℤ) by push_cast; ring]
    have hright :
        (∑ l ∈ Finset.range (a + 2),
          (-1 : ℤ) ^ l * signedChoose (a : ℕ) (l : ℤ) *
            signedChoose (b : ℕ) ((a : ℤ) - 1 - (l : ℤ)) ^ 2) =
        ∑ r ∈ Finset.range a,
          (-1 : ℤ) ^ r * signedChoose (a : ℕ) (r : ℤ) *
            signedChoose (b : ℕ) ((a : ℤ) - 1 - (r : ℤ)) ^ 2 := by
      rw [show a + 2 = a + 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
        show (a : ℤ) - 1 - ((a + 1 : ℕ) : ℤ) = -2 by push_cast; ring,
        show (a : ℤ) - 1 - (a : ℤ) = -1 by ring,
        signedChoose_of_lt_zero_right (by omega : (-2 : ℤ) < 0),
        signedChoose_of_lt_zero_right (by omega : (-1 : ℤ) < 0)]
      simp
    rw [hleft, hright]
  rw [Finset.sum_add_distrib, htel, add_zero, ← Finset.mul_sum] at hstep1
  refine hstep1.trans (two_mul_modEq_two_of_odd ?_)
  rw [Finset.sum_add_distrib]
  have hm1 :
      (∑ l ∈ Finset.range (a + 2),
        signedChoose (a : ℕ) ((l : ℤ) - 1) * signedChoose (b : ℕ) ((a : ℤ) + 1 - (l : ℤ)) ^ 2) ≡
      ((u + v).choose v : ℤ) [ZMOD 2] := by
    rw [show a + 2 = (a + 1) + 1 from rfl, Finset.sum_range_succ',
      show ((0 : ℕ) : ℤ) - 1 = -1 by ring,
      signedChoose_of_lt_zero_right (by omega : (-1 : ℤ) < 0), zero_mul, add_zero]
    have hsq_drop :
        (∑ r ∈ Finset.range (a + 1),
          signedChoose (a : ℕ) (((r + 1 : ℕ) : ℤ) - 1) *
            signedChoose (b : ℕ) ((a : ℤ) + 1 - ((r + 1 : ℕ) : ℤ)) ^ 2) ≡
        (∑ r ∈ Finset.range (a + 1),
          (a.choose r : ℤ) * signedChoose (b : ℕ) ((a : ℤ) - (r : ℤ))) [ZMOD 2] :=
      int_modEq_sum _ fun r _ ↦ by
        rw [show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by push_cast; ring,
          show (a : ℤ) + 1 - ((r + 1 : ℕ) : ℤ) = (a : ℤ) - (r : ℤ) by push_cast; ring,
          signedChoose_natCast_natCast]
        exact Int.ModEq.mul_left _ (int_sq_modEq_two _)
    rw [vandermonde_signedChoose a b a] at hsq_drop
    refine hsq_drop.trans ?_
    have hchoose : (a + b).choose a ≡ (u + v).choose v [MOD 2] := by
      rw [show a + b = 2 * (u + v) + 1 by dsimp [a, b]; ring, show a = 2 * u from rfl]
      refine (choose_two_mul_add_one_two_mul_modEq (u + v) u).trans ?_
      rw [← Nat.choose_symm (Nat.le_add_right u v), Nat.add_sub_cancel_left]
    exact mod_cast hchoose
  have hm2 :
      (∑ l ∈ Finset.range (a + 2),
        signedChoose (a : ℕ) (l : ℤ) * signedChoose (b : ℕ) ((a : ℤ) + 1 - (l : ℤ)) *
          signedChoose (b : ℕ) ((a : ℤ) - 1 - (l : ℤ))) ≡
      (∑ t ∈ Finset.range (u + 1),
        (u.choose t : ℤ) * (v.choose (u - t) : ℤ) *
          signedChoose (v : ℕ) (((u - t : ℕ) : ℤ) - 1)) [ZMOD 2] := by
    rw [show a + 2 = (a + 1) + 1 from rfl, Finset.sum_range_succ,
      signedChoose_natCast_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a),
      Nat.cast_zero, zero_mul, zero_mul, add_zero]
    let f := fun l : ℕ ↦ signedChoose (a : ℕ) (l : ℤ) *
      signedChoose (b : ℕ) ((a : ℤ) + 1 - (l : ℤ)) *
      signedChoose (b : ℕ) ((a : ℤ) - 1 - (l : ℤ))
    have ha_even : Even a := ⟨u, by dsimp [a]; ring⟩
    have hdrop := sum_modEq_filter_even (m := 2) (a + 1) f fun l _ hl_odd ↦ by
      obtain ⟨c, hc⟩ := even_choose_of_even_of_odd ha_even hl_odd
      dsimp [f]; rw [signedChoose_natCast_natCast, hc]
      exact ⟨(c : ℤ) * signedChoose (b : ℕ) ((a : ℤ) + 1 - (l : ℤ)) *
        signedChoose (b : ℕ) ((a : ℤ) - 1 - (l : ℤ)), by push_cast; ring⟩
    have heven_l :
        (∑ l ∈ (Finset.range (a + 1)).filter Even, f l) ≡
        (∑ t ∈ Finset.range (u + 1),
          (u.choose t : ℤ) * (v.choose (u - t) : ℤ) *
            signedChoose (v : ℕ) (((u - t : ℕ) : ℤ) - 1)) [ZMOD 2] := by
      rw [show a = 2 * u from rfl, sum_range_two_mul_succ_filter_even]
      refine int_modEq_sum _ fun t ht ↦ ?_
      have htu : t ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      dsimp only [f, a, b]
      have harg1 : ((2 * u : ℕ) : ℤ) + 1 - ((2 * t : ℕ) : ℤ) =
          ((2 * (u - t) + 1 : ℕ) : ℤ) := by omega
      have harg2 : ((2 * u : ℕ) : ℤ) - 1 - ((2 * t : ℕ) : ℤ) =
          ((2 * (u - t) : ℕ) : ℤ) - 1 := by omega
      rw [signedChoose_natCast_natCast, harg1, signedChoose_natCast_natCast, harg2]
      have hc1 : (((2 * u).choose (2 * t) : ℕ) : ℤ) ≡ (u.choose t : ℤ) [ZMOD 2] :=
        mod_cast choose_two_mul_two_mul_modEq u t
      have hc2 : (((2 * v + 1).choose (2 * (u - t) + 1) : ℕ) : ℤ) ≡
          (v.choose (u - t) : ℤ) [ZMOD 2] :=
        mod_cast choose_two_mul_add_one_two_mul_add_one_modEq v (u - t)
      exact (hc1.mul hc2).mul (signedChoose_two_mul_add_one_two_mul_sub_one_modEq v (u - t))
    exact hdrop.trans heven_l
  exact (int_odd_iff_of_modEq_two (hm1.add hm2)).mpr (odd_oddCaseParitySum v u huv_odd)

end Papers.arxiv_1710_09096
