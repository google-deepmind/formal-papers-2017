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

public import PaperLib.Combinatorics.AssociationScheme.JohnsonScheme

import TauCeti.Data.Nat.Choose.Lucas

/-!
# Lucas's Theorem, Signed Binomial Identities, and Middle-Slice Johnson Eigenvalues

Formalization of the first half of the combinatorial and spectral lemmas in Section 3 of Bahman
Ahmadi, M. H. Shirdareh Haghighi, and Ahmad Mokhtar, *Perfect quantum state transfer on the
Johnson scheme* (`arXiv:1710.09096v2`, `main.tex`, lines 273--425):

1. **Signed integer binomial coefficients** (`signedChoose`), vanishing at negative arguments and
   satisfying Pascal's identity, symmetry, and two-step Pascal expansion across $\mathbb{Z}$.
2. **Middle-slice generalized Johnson eigenvalues** (Lemma 3.4, Eqs. (4)--(10)): closed-form sums
   for $J(2k, k, i)$, direct connection to the scheme idempotent action and graph adjacency
   spectrum, middle-slice valency $v_i = \binom{k}{i}^2$, and special evaluations at
   $j \in \{0, 1, k - 1, k, i, i + 1\}$.
3. **Lucas's theorem and binary digit dominance** (Theorem 3.7, Theorem 3.8, Corollary 3.9,
   Lemma 3.10): base-$p$ Lucas congruence, `BinaryDigitLe`, parity of $\binom{a}{b}$, and
   non-carry bit disjointness when $\binom{k}{i}$ is odd.
4. **Consecutive eigenvalue congruence** (Lemma 3.11 core step):
   $\lambda_i - \lambda_{i+1} \equiv 2 \pmod{4}$ whenever $i < k$ and $\binom{k}{i}$ is odd.
5. **Triple binomial parity and Vandermonde convolution** (Lemma 3.13, Eq. (11)): parity of
   $\binom{k-i}{\ell}\binom{i}{k-i-\ell}\binom{i-2}{k-i-\ell-2}$ and Vandermonde's identity for
   `signedChoose`.

## Main declarations

* **Signed integer binomial coefficients** (`Papers.arxiv_1710_09096`):
  `signedChoose`, `signedChoose_def`, `signedChoose_natCast_natCast`,
  `signedChoose_of_lt_zero_right`, `signedChoose_of_lt_zero_left`, `signedChoose_of_lt`,
  `signedChoose_add_one_left`, `signedChoose_symm`, `signedChoose_add_two_left`.
* **Middle-slice generalized Johnson eigenvalues**:
  `generalizedJohnsonEigenvalue_two_mul_eq_sum_nat`,
  `generalizedJohnsonEigenvalue_two_mul_eq_sum`,
  `johnsonSchemeAdj_two_mul_mul_idempotent`,
  `mem_spectrumMultiset_middleGeneralizedJohnsonGraph_iff`,
  `valency_johnsonSchemeAdj_two_mul`,
  `generalizedJohnsonEigenvalue_two_mul_zero`, `generalizedJohnsonEigenvalue_two_mul_one`,
  `generalizedJohnsonEigenvalue_two_mul_zero_sub_one`,
  `generalizedJohnsonEigenvalue_two_mul_self_right`,
  `generalizedJohnsonEigenvalue_two_mul_pred`,
  `generalizedJohnsonEigenvalue_two_mul_self_sub_pred`,
  `generalizedJohnsonEigenvalue_two_mul_index`,
  `generalizedJohnsonEigenvalue_two_mul_succ_index`.
* **Lucas's theorem, binary digit dominance, and parity lemmas**:
  `lucas_choose_modEq_prod_baseDigits`, `BinaryDigitLe`, `binaryDigitLe_def`,
  `binaryDigitLe_iff_testBit`, `odd_choose_iff_binaryDigitLe`,
  `even_choose_of_even_of_odd`, `even_choose_or_even_sub_choose_of_odd_choose`.
* **Consecutive eigenvalue congruence, triple binomial parity, and Vandermonde**:
  `generalizedJohnsonEigenvalue_index_sub_succ_modEq_two`,
  `even_triple_signedChoose_of_odd_choose`, `vandermonde_signedChoose`.

## Source correspondence

`main.tex` (`arXiv:1710.09096v2`, Section 3, lines 273--425):
* Lemma 3.4 (line 274) and line 291:
  `generalizedJohnsonEigenvalue_two_mul_eq_sum_nat`,
  `generalizedJohnsonEigenvalue_two_mul_eq_sum`,
  `johnsonSchemeAdj_two_mul_mul_idempotent`,
  `mem_spectrumMultiset_middleGeneralizedJohnsonGraph_iff`,
  `valency_johnsonSchemeAdj_two_mul`.
* Eqs. (4)--(10) (lines 283--320):
  `generalizedJohnsonEigenvalue_two_mul_zero`, `generalizedJohnsonEigenvalue_two_mul_one`,
  `generalizedJohnsonEigenvalue_two_mul_zero_sub_one`,
  `generalizedJohnsonEigenvalue_two_mul_self_right`,
  `generalizedJohnsonEigenvalue_two_mul_pred`,
  `generalizedJohnsonEigenvalue_two_mul_self_sub_pred`,
  `generalizedJohnsonEigenvalue_two_mul_index`,
  `generalizedJohnsonEigenvalue_two_mul_succ_index`.
* Theorem 3.7, Theorem 3.8, Corollary 3.9, and Lemma 3.10 (lines 326--347):
  `lucas_choose_modEq_prod_baseDigits`, `BinaryDigitLe`, `odd_choose_iff_binaryDigitLe`,
  `even_choose_of_even_of_odd`, `even_choose_or_even_sub_choose_of_odd_choose`.
* Lemma 3.11 core congruence (lines 358--378):
  `generalizedJohnsonEigenvalue_index_sub_succ_modEq_two`.
* Lemma 3.13 and Eq. (11) (lines 406--424):
  `even_triple_signedChoose_of_odd_choose`, `vandermonde_signedChoose`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1710_09096

/-! ### 1. Signed Integer Binomial Coefficients -/

/-- Signed integer binomial coefficient $\binom{a}{b} \in \mathbb{Z}$, vanishing whenever $a < 0$
or $b < 0$ and agreeing with `(a.toNat.choose b.toNat : ℤ)` for $a, b \ge 0$. -/
def signedChoose (a b : ℤ) : ℤ :=
  if a < 0 ∨ b < 0 then 0 else (a.toNat.choose b.toNat : ℤ)

/-- Definitional unfolding of `signedChoose`. -/
theorem signedChoose_def (a b : ℤ) :
    signedChoose a b = if a < 0 ∨ b < 0 then 0 else (a.toNat.choose b.toNat : ℤ) := by
  unfold signedChoose; rfl

/-- On natural-number casts, `signedChoose` agrees with `(a.choose b : ℤ)`. -/
@[simp, grind =]
theorem signedChoose_natCast_natCast (a b : ℕ) :
    signedChoose (a : ℤ) (b : ℤ) = (a.choose b : ℤ) := by
  simp [signedChoose_def]

/-- `signedChoose a b` vanishes whenever the lower index satisfies `b < 0`. -/
@[simp, grind =]
theorem signedChoose_of_lt_zero_right {a b : ℤ} (hb : b < 0) : signedChoose a b = 0 := by
  simp [signedChoose_def, hb]

/-- `signedChoose a b` vanishes whenever the upper index satisfies `a < 0`. -/
@[simp, grind =]
theorem signedChoose_of_lt_zero_left {a b : ℤ} (ha : a < 0) : signedChoose a b = 0 := by
  simp [signedChoose_def, ha]

/-- For `0 ≤ a` and `a < b`, `signedChoose a b = 0`. -/
theorem signedChoose_of_lt {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) : signedChoose a b = 0 := by
  have hb0 : 0 < b := lt_of_le_of_lt ha hab
  rw [signedChoose_def, ite_eq_right_iff.mpr fun h ↦
    absurd h (not_or.mpr ⟨not_lt.mpr ha, not_lt.mpr (le_of_lt hb0)⟩)]
  exact mod_cast Nat.choose_eq_zero_of_lt ((Int.toNat_lt_toNat hb0).mpr hab)

/-- Pascal's identity for `signedChoose` at arbitrary integer lower index `b : ℤ` when `0 ≤ a`. -/
theorem signedChoose_add_one_left {a : ℤ} (ha : 0 ≤ a) (b : ℤ) :
    signedChoose (a + 1) b = signedChoose a b + signedChoose a (b - 1) := by
  lift a to ℕ using ha
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [hb, show b - 1 < 0 by omega]
  · rw [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; rfl,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, signedChoose_natCast_natCast,
      signedChoose_natCast_natCast]
    simp
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ b - 1)
    rw [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; rfl,
      show b = ((m + 1 : ℕ) : ℤ) by omega, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
      signedChoose_natCast_natCast, signedChoose_natCast_natCast, signedChoose_natCast_natCast]
    push_cast [Nat.choose_succ_succ]
    ring

/-- Symmetry of `signedChoose` when `0 ≤ a`. -/
theorem signedChoose_symm {a : ℤ} (ha : 0 ≤ a) (b : ℤ) :
    signedChoose a b = signedChoose a (a - b) := by
  lift a to ℕ using ha
  rcases lt_or_ge b 0 with hb | hb
  · rw [signedChoose_of_lt_zero_right hb,
      signedChoose_of_lt (Nat.cast_nonneg a) (by omega : (a : ℤ) < (a : ℤ) - b)]
  · rcases lt_or_ge (a : ℤ) b with hab | hab
    · rw [signedChoose_of_lt (Nat.cast_nonneg a) hab,
        signedChoose_of_lt_zero_right (by omega : (a : ℤ) - b < 0)]
    · lift b to ℕ using hb
      rw [show (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) by omega,
        signedChoose_natCast_natCast, signedChoose_natCast_natCast,
        Nat.choose_symm (Nat.cast_le.mp hab)]

/-- Two-step Pascal identity for `signedChoose` when `0 ≤ a`. -/
theorem signedChoose_add_two_left {a : ℤ} (ha : 0 ≤ a) (b : ℤ) :
    signedChoose (a + 2) b =
      signedChoose a b + 2 * signedChoose a (b - 1) + signedChoose a (b - 2) := by
  rw [show a + 2 = (a + 1) + 1 by ring, signedChoose_add_one_left (by omega : 0 ≤ a + 1),
    signedChoose_add_one_left ha, signedChoose_add_one_left ha, show b - 1 - 1 = b - 2 by ring]
  ring

/-! ### 2. Middle-Slice Generalized Johnson Eigenvalues -/

/-- Natural-number binomial sum formula for the middle-slice generalized Johnson eigenvalue
`AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j`. -/
theorem generalizedJohnsonEigenvalue_two_mul_eq_sum_nat (k i j : ℕ) :
    AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j =
      ∑ l ∈ Finset.range (k - i + 1),
        (-1 : ℤ) ^ l * (j.choose l : ℤ) * ((k - j).choose (k - i - l) : ℤ) ^ 2 := by
  rw [AssociationScheme.generalizedJohnsonEigenvalue_def,
    AssociationScheme.eberleinEigenvalue_def, show 2 * k - k - j = k - j by omega]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Signed-binomial sum formula for `AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j`
when `i ≤ k` and `j ≤ k`. -/
theorem generalizedJohnsonEigenvalue_two_mul_eq_sum {k i j : ℕ} (hik : i ≤ k) (hjk : j ≤ k) :
    AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j =
      ∑ l ∈ Finset.range (k - i + 1),
        (-1 : ℤ) ^ l * (j.choose l : ℤ) *
          signedChoose (k - j : ℕ) ((i : ℤ) - (j : ℤ) + (l : ℤ)) ^ 2 := by
  rw [generalizedJohnsonEigenvalue_two_mul_eq_sum_nat]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hsym := signedChoose_symm (Nat.cast_nonneg (k - j)) ((k - i - l : ℕ) : ℤ)
  rw [signedChoose_natCast_natCast] at hsym
  rw [hsym, show ((k - j : ℕ) : ℤ) - ((k - i - l : ℕ) : ℤ) = (i : ℤ) - (j : ℤ) + (l : ℤ) by
    rw [Int.ofNat_sub hjk, Int.ofNat_sub hlk, Int.ofNat_sub hik]; ring]

/-- In the middle-slice Johnson scheme (`Fintype.card V = 2 * k`), for every `i ≤ k` and
`j : Fin (k + 1)`, the `(k - i)`-th relation matrix acts on the `j`-th harmonic idempotent with
eigenvalue $\sum_{\ell = 0}^{k - i} (-1)^\ell \binom{j}{\ell}\binom{k - j}{i - j + \ell}^2$. -/
theorem johnsonSchemeAdj_two_mul_mul_idempotent
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ} (hn : Fintype.card V = 2 * k)
    (hik : i ≤ k) (j : Fin (k + 1)) :
    AssociationScheme.johnsonSchemeAdj V k ⟨k - i, Nat.lt_succ_of_le (Nat.sub_le k i)⟩ *
        AssociationScheme.johnsonSchemeIdempotent V k j =
      ((∑ l ∈ Finset.range (k - i + 1),
        (-1 : ℤ) ^ l * (j.1.choose l : ℤ) *
          signedChoose (k - j.1 : ℕ) ((i : ℤ) - (j.1 : ℤ) + (l : ℤ)) ^ 2 : ℤ) : ℂ) •
        AssociationScheme.johnsonSchemeIdempotent V k j := by
  have h2k : 2 * k ≤ Fintype.card V := by omega
  rw [AssociationScheme.johnsonSchemeAdj_mul_idempotent h2k _ j, hn,
    ← AssociationScheme.generalizedJohnsonEigenvalue_def,
    generalizedJohnsonEigenvalue_two_mul_eq_sum hik (Nat.lt_succ_iff.mp j.isLt)]

/-- For `Fintype.card V = 2 * k` and `i < k`, the real adjacency eigenvalues of
`SimpleGraph.generalizedJohnsonGraph V k i` are precisely the alternating signed-binomial square
sums $\sum_{\ell = 0}^{k - i} (-1)^\ell \binom{j}{\ell}\binom{k - j}{i - j + \ell}^2$ for
`j : Fin (k + 1)`. -/
theorem mem_spectrumMultiset_middleGeneralizedJohnsonGraph_iff
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ} (hn : Fintype.card V = 2 * k)
    (hik : i < k) (θ : ℝ) :
    θ ∈ (SimpleGraph.generalizedJohnsonGraph V k i).spectrumMultiset ↔
      ∃ j : Fin (k + 1),
        θ = ((∑ l ∈ Finset.range (k - i + 1),
          (-1 : ℤ) ^ l * (j.1.choose l : ℤ) *
            signedChoose (k - j.1 : ℕ) ((i : ℤ) - (j.1 : ℤ) + (l : ℤ)) ^ 2 : ℤ) : ℝ) := by
  have h2k : 2 * k ≤ Fintype.card V := by omega
  rw [SimpleGraph.mem_spectrumMultiset_generalizedJohnsonGraph_iff h2k hik θ]
  refine exists_congr fun j ↦ ?_
  rw [hn, generalizedJohnsonEigenvalue_two_mul_eq_sum hik.le (Nat.lt_succ_iff.mp j.isLt)]

/-- In the middle-slice Johnson scheme (`Fintype.card V = 2 * k`), for every `i ≤ k`, the valency
of the `(k - i)`-th scheme relation equals `(k.choose i) ^ 2`. -/
theorem valency_johnsonSchemeAdj_two_mul
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ} (hn : Fintype.card V = 2 * k)
    (hik : i ≤ k) :
    AssociationScheme.valency (AssociationScheme.johnsonSchemeAdj V k)
        ⟨k - i, Nat.lt_succ_of_le (Nat.sub_le k i)⟩ =
      (k.choose i) ^ 2 := by
  have h2k : 2 * k ≤ Fintype.card V := by omega
  rw [AssociationScheme.valency_johnsonSchemeAdj h2k]
  dsimp only
  rw [hn, Nat.sub_sub_self hik, show 2 * k - k = k by omega, Nat.choose_symm hik, sq]

/-- Valency eigenvalue at `j = 0`: for `i ≤ k`,
`AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i 0 = (k.choose i : ℤ) ^ 2`. -/
theorem generalizedJohnsonEigenvalue_two_mul_zero {k i : ℕ} (hik : i ≤ k) :
    AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i 0 = (k.choose i : ℤ) ^ 2 := by
  rw [AssociationScheme.generalizedJohnsonEigenvalue_def,
    AssociationScheme.eberleinEigenvalue_zero_right (Nat.sub_le k i),
    show 2 * k - k = k by omega, Nat.sub_sub_self hik, Nat.choose_symm hik, sq]

private lemma choose_cast_eq_pred_add_signedChoose {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    (k.choose i : ℤ) = ((k - 1).choose i : ℤ) + signedChoose (k - 1 : ℕ) ((i : ℤ) - 1) := by
  have hk1 : ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) := by rw [Int.ofNat_sub hk]; ring
  have h := signedChoose_add_one_left (Nat.cast_nonneg (k - 1)) (i : ℤ)
  rwa [hk1, signedChoose_natCast_natCast, signedChoose_natCast_natCast] at h

/-- First harmonic eigenvalue at `j = 1` for `1 ≤ k` and `i ≤ k`. -/
theorem generalizedJohnsonEigenvalue_two_mul_one {k i : ℕ} (hk : 1 ≤ k) (hik : i ≤ k) :
    AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i 1 =
      (k.choose i : ℤ) ^ 2 - 2 * (k.choose i : ℤ) * ((k - 1).choose i : ℤ) := by
  rw [generalizedJohnsonEigenvalue_two_mul_eq_sum hik hk]
  have hpas := choose_cast_eq_pred_add_signedChoose hk i
  rcases eq_or_lt_of_le hik with rfl | hlt
  · have hzero : (i - 1).choose i = 0 := Nat.choose_eq_zero_of_lt (Nat.sub_lt hk zero_lt_one)
    have hsub : (i : ℤ) - (1 : ℤ) + (0 : ℤ) = ((i - 1 : ℕ) : ℤ) := by
      rw [Int.ofNat_sub hk]; ring
    simp [hzero, hsub]
  · obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [hm, Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range m,
        (-1 : ℤ) ^ (x + 1 + 1) * ((1 : ℕ).choose (x + 1 + 1) : ℤ) *
          signedChoose (k - 1 : ℕ) ((i : ℤ) - ((1 : ℕ) : ℤ) + ((x + 1 + 1 : ℕ) : ℤ)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [Nat.choose_eq_zero_of_lt (by omega : 1 < x + 1 + 1)]
    rw [hrest, hpas]
    simp only [zero_add, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero,
      add_zero, pow_one, Nat.choose_self,
      show (i : ℤ) - 1 + 1 = (i : ℤ) by ring, signedChoose_natCast_natCast]
    ring

/-- Difference between the `j = 0` and `j = 1` eigenvalues of `J(2k, k, i)` for `1 ≤ k` and
`i ≤ k`. -/
theorem generalizedJohnsonEigenvalue_two_mul_zero_sub_one {k i : ℕ} (hk : 1 ≤ k) (hik : i ≤ k) :
    AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i 0 -
        AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i 1 =
      2 * (k.choose i : ℤ) * ((k - 1).choose i : ℤ) := by
  rw [generalizedJohnsonEigenvalue_two_mul_zero hik,
    generalizedJohnsonEigenvalue_two_mul_one hk hik]
  ring

/-- Top harmonic eigenvalue at `j = k`: for `i ≤ k`,
`AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i k = (-1) ^ (k - i) * k.choose i`. -/
theorem generalizedJohnsonEigenvalue_two_mul_self_right {k i : ℕ} (hik : i ≤ k) :
    AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i k =
      (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) := by
  rw [generalizedJohnsonEigenvalue_two_mul_eq_sum_nat, Finset.sum_eq_single (k - i)]
  · simp [Nat.choose_symm hik]
  · intro l hl hne
    have hlt : l < k - i := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hne
    simp [Nat.choose_eq_zero_of_lt (by omega : 0 < k - i - l)]
  · intro hmem
    exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self (k - i))))

/-- Penultimate harmonic eigenvalue at `j = k - 1` for `1 ≤ k` and `i ≤ k`. -/
theorem generalizedJohnsonEigenvalue_two_mul_pred {k i : ℕ} (hk : 1 ≤ k) (hik : i ≤ k) :
    AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i (k - 1) =
      (-1 : ℤ) ^ (k - i) * ((k.choose i : ℤ) - 2 * ((k - 1).choose i : ℤ)) := by
  rw [generalizedJohnsonEigenvalue_two_mul_eq_sum_nat, show k - (k - 1) = 1 by omega]
  have hpas := choose_cast_eq_pred_add_signedChoose hk i
  rcases eq_or_lt_of_le hik with rfl | hlt
  · simp [Nat.choose_eq_zero_of_lt (Nat.sub_lt hk zero_lt_one)]
  · obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [hm, Finset.sum_range_succ, Finset.sum_range_succ]
    have hrest : ∑ l ∈ Finset.range m,
        (-1 : ℤ) ^ l * ((k - 1).choose l : ℤ) * ((1 : ℕ).choose (m + 1 - l) : ℤ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        have hlm : l < m := Finset.mem_range.mp hl
        simp [Nat.choose_eq_zero_of_lt (by omega : 1 < m + 1 - l)]
    have hcm : ((k - 1).choose m : ℤ) = ((k - 1).choose i : ℤ) := by
      rw [← Nat.choose_symm (by omega : i ≤ k - 1), show k - 1 - i = m by omega]
    have hcm1 : (((k - 1).choose (m + 1) : ℕ) : ℤ) = signedChoose (k - 1 : ℕ) ((i : ℤ) - 1) := by
      rw [← signedChoose_natCast_natCast, signedChoose_symm (Nat.cast_nonneg (k - 1))]
      congr 1; rw [Int.ofNat_sub hk]; omega
    rw [hrest, zero_add, Nat.sub_self, show m + 1 - m = 1 by omega, Nat.choose_zero_right,
      Nat.choose_self, hcm, hcm1, hpas, pow_succ]
    ring

/-- Difference between the `j = k` and `j = k - 1` eigenvalues of `J(2k, k, i)` for `1 ≤ k` and
`i ≤ k`. -/
theorem generalizedJohnsonEigenvalue_two_mul_self_sub_pred {k i : ℕ} (hk : 1 ≤ k) (hik : i ≤ k) :
    AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i k -
        AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i (k - 1) =
      2 * (-1 : ℤ) ^ (k - i) * ((k - 1).choose i : ℤ) := by
  rw [generalizedJohnsonEigenvalue_two_mul_self_right hik,
    generalizedJohnsonEigenvalue_two_mul_pred hk hik]
  ring

/-- Eigenvalue formula at `j = i` for `J(2k, k, i)` when `i ≤ k`. -/
theorem generalizedJohnsonEigenvalue_two_mul_index {k i : ℕ} (hik : i ≤ k) :
    AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i i =
      ∑ l ∈ Finset.range (k - i + 1),
        (-1 : ℤ) ^ l * (i.choose l : ℤ) * ((k - i).choose l : ℤ) ^ 2 := by
  rw [generalizedJohnsonEigenvalue_two_mul_eq_sum hik hik]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sub_self, zero_add, signedChoose_natCast_natCast]

/-- Eigenvalue formula at `j = i + 1` for `J(2k, k, i)` when `i < k`. -/
theorem generalizedJohnsonEigenvalue_two_mul_succ_index {k i : ℕ} (hik : i < k) :
    AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i (i + 1) =
      ∑ l ∈ Finset.range (k - i + 1),
        (-1 : ℤ) ^ l * ((i + 1).choose l : ℤ) *
          signedChoose (k - i - 1 : ℕ) ((l : ℤ) - 1) ^ 2 := by
  rw [generalizedJohnsonEigenvalue_two_mul_eq_sum (Nat.le_of_lt hik) hik]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Nat.sub_add_eq k i 1, show (i : ℤ) - ((i + 1 : ℕ) : ℤ) + (l : ℤ) = (l : ℤ) - 1 by
    push_cast; ring]

/-! ### 3. Lucas's Theorem, Binary Digit Dominance, and Parity Lemmas -/

private lemma sum_baseDigits_lt_pow {p : ℕ} (hp : 1 ≤ p) (f : ℕ → ℕ) :
    ∀ m : ℕ, (∀ l ∈ Finset.range m, f l < p) →
      (∑ l ∈ Finset.range m, f l * p ^ l) < p ^ m
  | 0, _ => by simp
  | m + 1, hf => by
    rw [Finset.sum_range_succ, pow_succ']
    have hlow := sum_baseDigits_lt_pow hp f m
      (fun l hl ↦
        hf l (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hl) (Nat.lt_succ_self m))))
    have htop : f m ≤ p - 1 :=
      Nat.le_sub_one_of_lt (hf m (Finset.mem_range.mpr (Nat.lt_succ_self m)))
    have hmul : f m * p ^ m ≤ (p - 1) * p ^ m := Nat.mul_le_mul_right (p ^ m) htop
    have hsplit : p * p ^ m = p ^ m + (p - 1) * p ^ m := by
      calc p * p ^ m = (1 + (p - 1)) * p ^ m := by rw [Nat.add_sub_of_le hp]
        _ = p ^ m + (p - 1) * p ^ m := by ring
    omega

private lemma sum_baseDigits_div_pow_mod {p : ℕ} (hp : 1 < p) (f : ℕ → ℕ) :
    ∀ m : ℕ, (∀ l ∈ Finset.range m, f l < p) →
      ∀ k ∈ Finset.range m, ((∑ l ∈ Finset.range m, f l * p ^ l) / p ^ k) % p = f k
  | 0, _, k, hk => absurd (Finset.mem_range.mp hk) (Nat.not_lt_zero k)
  | m + 1, hf, k, hk => by
    have hlow_f : ∀ l ∈ Finset.range m, f l < p := fun l hl ↦
      hf l (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hl) (Nat.lt_succ_self m)))
    have hpk_pos : 0 < p ^ k := pow_pos (lt_trans zero_lt_one hp) k
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with hkm | rfl
    · rw [Finset.sum_range_succ]
      have hpow : p ^ m = p ^ k * (p * p ^ (m - k - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hterm : f m * p ^ m = p ^ k * (p * (f m * p ^ (m - k - 1))) := by rw [hpow]; ring
      rw [hterm, Nat.add_mul_div_left _ _ hpk_pos, Nat.add_mul_mod_self_left]
      exact sum_baseDigits_div_pow_mod hp f m hlow_f k (Finset.mem_range.mpr hkm)
    · rw [Finset.sum_range_succ]
      have hlow := sum_baseDigits_lt_pow (le_of_lt hp) f k hlow_f
      rw [Nat.add_mul_div_right _ _ hpk_pos, Nat.div_eq_of_lt hlow, zero_add]
      exact Nat.mod_eq_of_lt (hf k hk)

/-- Lucas's congruence for base-`p` expansions of length `r + 1` with prime modulus `p`. -/
theorem lucas_choose_modEq_prod_baseDigits {p r : ℕ} (hp : p.Prime) (aDigit bDigit : ℕ → ℕ)
    (ha : ∀ l ∈ Finset.range (r + 1), aDigit l < p)
    (hb : ∀ l ∈ Finset.range (r + 1), bDigit l < p) :
    (∑ l ∈ Finset.range (r + 1), aDigit l * p ^ l).choose
        (∑ l ∈ Finset.range (r + 1), bDigit l * p ^ l) ≡
      ∏ l ∈ Finset.range (r + 1), (aDigit l).choose (bDigit l) [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have ha_lt := sum_baseDigits_lt_pow hp.one_le aDigit (r + 1) ha
  have hb_lt := sum_baseDigits_lt_pow hp.one_le bDigit (r + 1) hb
  refine (Choose.choose_modEq_prod_range_choose_nat ha_lt hb_lt).trans ?_
  have hprod :
      ∏ i ∈ Finset.range (r + 1),
        ((∑ l ∈ Finset.range (r + 1), aDigit l * p ^ l) / p ^ i % p).choose
          ((∑ l ∈ Finset.range (r + 1), bDigit l * p ^ l) / p ^ i % p) =
      ∏ l ∈ Finset.range (r + 1), (aDigit l).choose (bDigit l) :=
    Finset.prod_congr rfl fun l hl ↦ by
      rw [sum_baseDigits_div_pow_mod hp.one_lt aDigit (r + 1) ha l hl,
        sum_baseDigits_div_pow_mod hp.one_lt bDigit (r + 1) hb l hl]
  rw [hprod]

/-- Binary digit dominance $b \preccurlyeq a$: every binary digit of `b` is less than or equal to
the corresponding binary digit of `a`. -/
def BinaryDigitLe (b a : ℕ) : Prop :=
  ∀ l : ℕ, (b / 2 ^ l) % 2 ≤ (a / 2 ^ l) % 2

/-- Definitional characterization of `BinaryDigitLe`. -/
theorem binaryDigitLe_def (b a : ℕ) :
    BinaryDigitLe b a ↔ ∀ l : ℕ, (b / 2 ^ l) % 2 ≤ (a / 2 ^ l) % 2 := by
  unfold BinaryDigitLe; rfl

/-- Bitwise characterization of `BinaryDigitLe` via `Nat.testBit`. -/
@[simp, grind =]
theorem binaryDigitLe_iff_testBit (b a : ℕ) :
    BinaryDigitLe b a ↔ ∀ l : ℕ, b.testBit l = true → a.testBit l = true := by
  rw [binaryDigitLe_def]
  refine forall_congr' fun l ↦ ?_
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
    decide_eq_true_eq]
  omega

/-- Binary Lucas criterion: `Odd (a.choose b)` holds if and only if `BinaryDigitLe b a`. -/
theorem odd_choose_iff_binaryDigitLe (a b : ℕ) :
    Odd (a.choose b) ↔ BinaryDigitLe b a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m := max a b + 1
  have ha_lt : a < 2 ^ m :=
    lt_of_le_of_lt (le_trans (le_max_left a b) (Nat.le_succ _)) m.lt_two_pow_self
  have hb_lt : b < 2 ^ m :=
    lt_of_le_of_lt (le_trans (le_max_right a b) (Nat.le_succ _)) m.lt_two_pow_self
  have hmod := Choose.choose_modEq_prod_range_choose_nat (p := 2) ha_lt hb_lt
  rw [Nat.odd_iff, show a.choose b % 2 = _ from hmod, binaryDigitLe_def]
  constructor
  · intro hprod l
    by_cases hlm : l < m
    · by_contra! hgt
      have h0 : ((a / 2 ^ l) % 2).choose ((b / 2 ^ l) % 2) = 0 := Nat.choose_eq_zero_of_lt hgt
      have hdvd : 0 ∣ ∏ i ∈ Finset.range m, ((a / 2 ^ i) % 2).choose ((b / 2 ^ i) % 2) := by
        rw [← h0]; exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hlm)
      rw [zero_dvd_iff.mp hdvd] at hprod
      norm_num at hprod
    · have hb_pow : b < 2 ^ l :=
        lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right (by omega) (not_lt.mp hlm))
      rw [Nat.div_eq_of_lt hb_pow]; omega
  · intro hle
    have hprod_one :
        ∏ i ∈ Finset.range m, ((a / 2 ^ i) % 2).choose ((b / 2 ^ i) % 2) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        have hi := hle i
        have ha2 : (a / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hb2 : (b / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
        interval_cases (a / 2 ^ i) % 2 <;> interval_cases (b / 2 ^ i) % 2 <;> simp_all
    rw [hprod_one]

/-- When `a` is even and `b` is odd, `a.choose b` is even. -/
theorem even_choose_of_even_of_odd {a b : ℕ} (ha : Even a) (hb : Odd b) : Even (a.choose b) := by
  rw [← Nat.not_odd_iff_even, odd_choose_iff_binaryDigitLe, binaryDigitLe_def]
  intro hle
  have h0 := hle 0
  rw [pow_zero, Nat.div_one, Nat.div_one, Nat.even_iff.mp ha, Nat.odd_iff.mp hb] at h0
  omega

private lemma le_of_binaryDigitLe {b a : ℕ} (h : BinaryDigitLe b a) : b ≤ a := by
  by_contra! hlt
  have hodd : Odd (a.choose b) := (odd_choose_iff_binaryDigitLe a b).mpr h
  rw [Nat.choose_eq_zero_of_lt hlt] at hodd
  exact Nat.not_odd_zero hodd

private lemma sub_div_two_pow_mod_two_of_binaryDigitLe {b a : ℕ} (h : BinaryDigitLe b a) :
    ∀ l : ℕ, ((a - b) / 2 ^ l) % 2 + (b / 2 ^ l) % 2 = (a / 2 ^ l) % 2 := by
  have hba : b ≤ a := le_of_binaryDigitLe h
  have hstep : ∀ x y : ℕ, BinaryDigitLe y x →
      (x - y) % 2 + y % 2 = x % 2 ∧ (x - y) / 2 = x / 2 - y / 2 ∧
        BinaryDigitLe (y / 2) (x / 2) := fun x y hxy ↦ by
    have hyx : y ≤ x := le_of_binaryDigitLe hxy
    have h0 : y % 2 ≤ x % 2 := by simpa using hxy 0
    refine ⟨by omega, by omega, fun l ↦ ?_⟩
    simpa [pow_succ', ← Nat.div_div_eq_div_mul] using hxy (l + 1)
  intro l
  induction l generalizing a b with
  | zero => simpa using (hstep a b h).1
  | succ l ih =>
    obtain ⟨_, hdiv, hrec⟩ := hstep a b h
    simpa [pow_succ', ← Nat.div_div_eq_div_mul, hdiv] using ih hrec (Nat.div_le_div_right hba)

private def trailingZeros : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 1 then 0 else trailingZeros ((n + 1) / 2) + 1

private lemma bit_trailingZeros_eq_one :
    ∀ {n : ℕ}, 1 ≤ n → (n / 2 ^ trailingZeros n) % 2 = 1
  | 0, hn => absurd hn (by omega)
  | n + 1, _ => by
    unfold trailingZeros
    split_ifs with h
    · simpa using h
    · simpa [pow_succ', ← Nat.div_div_eq_div_mul] using
        bit_trailingZeros_eq_one (by omega : 1 ≤ (n + 1) / 2)

private lemma bit_lt_trailingZeros_eq_zero :
    ∀ (n : ℕ) {t : ℕ}, t < trailingZeros n → (n / 2 ^ t) % 2 = 0
  | 0, t, ht => by unfold trailingZeros at ht; exact absurd ht (Nat.not_lt_zero t)
  | n + 1, t, ht => by
    unfold trailingZeros at ht
    split_ifs at ht with h
    · exact absurd ht (Nat.not_lt_zero _)
    · rcases t with _ | t
      · simp; omega
      · simpa [pow_succ', ← Nat.div_div_eq_div_mul] using
          bit_lt_trailingZeros_eq_zero ((n + 1) / 2) (Nat.lt_of_succ_lt_succ ht)

/-- If `Odd (k.choose i)` and `1 ≤ l`, then at least one of `i.choose l` and `(k - i).choose l`
is even. -/
theorem even_choose_or_even_sub_choose_of_odd_choose {k i l : ℕ} (hodd : Odd (k.choose i))
    (hl : 1 ≤ l) : Even (i.choose l) ∨ Even ((k - i).choose l) := by
  by_contra! h
  rw [odd_choose_iff_binaryDigitLe, odd_choose_iff_binaryDigitLe] at h
  have hik : BinaryDigitLe i k := (odd_choose_iff_binaryDigitLe k i).mp hodd
  let s := trailingZeros l
  have hs1 : (l / 2 ^ s) % 2 = 1 := bit_trailingZeros_eq_one hl
  have hi_bit : 1 ≤ (i / 2 ^ s) % 2 := hs1 ▸ h.1 s
  have hki_bit : 1 ≤ ((k - i) / 2 ^ s) % 2 := hs1 ▸ h.2 s
  have hsum := sub_div_two_pow_mod_two_of_binaryDigitLe hik s
  have hk2 : (k / 2 ^ s) % 2 < 2 := Nat.mod_lt _ (by omega)
  omega

/-! ### 4. Core Mod-4 Congruence for Consecutive Eigenvalues -/

/-- When `i < k` and `Odd (k.choose i)`, the consecutive eigenvalue difference at `i` and `i + 1`
satisfies `λ_i - λ_{i+1} ≡ 2 [ZMOD 4]`. -/
theorem generalizedJohnsonEigenvalue_index_sub_succ_modEq_two {k i : ℕ} (hik : i < k)
    (hodd : Odd (k.choose i)) :
    AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i i -
        AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i (i + 1) ≡ 2 [ZMOD 4] := by
  let m := k - i - 1
  have hki : k - i = m + 1 := by omega
  have hki1 : k - i - 1 = m := rfl
  rw [generalizedJohnsonEigenvalue_two_mul_index (Nat.le_of_lt hik),
    generalizedJohnsonEigenvalue_two_mul_succ_index hik, hki1, hki]
  have hsum_eq :
      (∑ l ∈ Finset.range (m + 1 + 1),
          (-1 : ℤ) ^ l * (i.choose l : ℤ) * ((m + 1).choose l : ℤ) ^ 2) -
        (∑ l ∈ Finset.range (m + 1 + 1),
          (-1 : ℤ) ^ l * ((i + 1).choose l : ℤ) * signedChoose (m : ℕ) ((l : ℤ) - 1) ^ 2) =
      2 * ∑ l ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ l * (i.choose l : ℤ) * ((m + 1).choose l : ℤ) * (m.choose l : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ l : ℕ,
        (-1 : ℤ) ^ l * (i.choose l : ℤ) * ((m + 1).choose l : ℤ) ^ 2 -
          (-1 : ℤ) ^ l * ((i + 1).choose l : ℤ) * signedChoose (m : ℕ) ((l : ℤ) - 1) ^ 2 =
        (-1 : ℤ) ^ l * signedChoose (i : ℕ) (l : ℤ) * signedChoose (m : ℕ) (l : ℤ) ^ 2 +
          2 * ((-1 : ℤ) ^ l * signedChoose (i : ℕ) (l : ℤ) * signedChoose (m : ℕ) (l : ℤ) *
            signedChoose (m : ℕ) ((l : ℤ) - 1)) -
          (-1 : ℤ) ^ l * signedChoose (i : ℕ) ((l : ℤ) - 1) *
            signedChoose (m : ℕ) ((l : ℤ) - 1) ^ 2 := fun l ↦ by
      have hi1 : ((i + 1).choose l : ℤ) =
          signedChoose (i : ℕ) (l : ℤ) + signedChoose (i : ℕ) ((l : ℤ) - 1) := by
        simpa [← signedChoose_natCast_natCast, add_comm] using
          signedChoose_add_one_left (Nat.cast_nonneg i) (l : ℤ)
      have hm1 : ((m + 1).choose l : ℤ) =
          signedChoose (m : ℕ) (l : ℤ) + signedChoose (m : ℕ) ((l : ℤ) - 1) := by
        simpa [← signedChoose_natCast_natCast, add_comm] using
          signedChoose_add_one_left (Nat.cast_nonneg m) (l : ℤ)
      rw [hi1, hm1]; simp only [signedChoose_natCast_natCast]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ l ∈ Finset.range (m + 1 + 1),
        (-1 : ℤ) ^ l * signedChoose (i : ℕ) (l : ℤ) * signedChoose (m : ℕ) (l : ℤ) ^ 2 =
        ∑ l ∈ Finset.range (m + 1), (-1 : ℤ) ^ l * (i.choose l : ℤ) * (m.choose l : ℤ) ^ 2 := by
      rw [Finset.sum_range_succ,
        signedChoose_of_lt (Nat.cast_nonneg m) (by omega : (m : ℤ) < ((m + 1 : ℕ) : ℤ))]
      simp
    have hs2 : ∑ l ∈ Finset.range (m + 1 + 1),
        (-1 : ℤ) ^ l * signedChoose (i : ℕ) (l : ℤ) * signedChoose (m : ℕ) (l : ℤ) *
          signedChoose (m : ℕ) ((l : ℤ) - 1) =
        ∑ l ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ l * (i.choose l : ℤ) * (m.choose l : ℤ) *
            signedChoose (m : ℕ) ((l : ℤ) - 1) := by
      rw [Finset.sum_range_succ,
        signedChoose_of_lt (Nat.cast_nonneg m) (by omega : (m : ℤ) < ((m + 1 : ℕ) : ℤ))]
      simp
    have hs3 : ∑ l ∈ Finset.range (m + 1 + 1),
        (-1 : ℤ) ^ l * signedChoose (i : ℕ) ((l : ℤ) - 1) *
          signedChoose (m : ℕ) ((l : ℤ) - 1) ^ 2 =
        -(∑ l ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ l * (i.choose l : ℤ) * (m.choose l : ℤ) ^ 2) := by
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_sub,
        signedChoose_of_lt_zero_right (by omega : (-1 : ℤ) < 0),
        mul_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [pow_succ, show ((l + 1 : ℕ) : ℤ) - 1 = (l : ℤ) by push_cast; ring,
        signedChoose_natCast_natCast, signedChoose_natCast_natCast]
      ring
    rw [hs1, hs2, hs3, sub_neg_eq_add]
    calc
      (∑ l ∈ Finset.range (m + 1), (-1 : ℤ) ^ l * (i.choose l : ℤ) * (m.choose l : ℤ) ^ 2) +
          2 * (∑ l ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ l * (i.choose l : ℤ) * (m.choose l : ℤ) *
              signedChoose (m : ℕ) ((l : ℤ) - 1)) +
          (∑ l ∈ Finset.range (m + 1), (-1 : ℤ) ^ l * (i.choose l : ℤ) * (m.choose l : ℤ) ^ 2) =
        2 * ∑ l ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ l * (i.choose l : ℤ) * (m.choose l : ℤ) ^ 2 +
            (-1 : ℤ) ^ l * (i.choose l : ℤ) * (m.choose l : ℤ) *
              signedChoose (m : ℕ) ((l : ℤ) - 1)) := by
        rw [Finset.sum_add_distrib]; ring
      _ = 2 * ∑ l ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ l * (i.choose l : ℤ) * ((m + 1).choose l : ℤ) * (m.choose l : ℤ) := by
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hm1 : ((m + 1).choose l : ℤ) =
            (m.choose l : ℤ) + signedChoose (m : ℕ) ((l : ℤ) - 1) := by
          simpa [← signedChoose_natCast_natCast, add_comm] using
            signedChoose_add_one_left (Nat.cast_nonneg m) (l : ℤ)
        rw [hm1]; ring
  rw [hsum_eq, Finset.sum_range_succ', mul_add]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [Int.modEq_iff_dvd]
  have hdvd : (4 : ℤ) ∣ 2 * ∑ x ∈ Finset.range m,
      (-1 : ℤ) ^ (x + 1) * (i.choose (x + 1) : ℤ) * ((m + 1).choose (x + 1) : ℤ) *
        (m.choose (x + 1) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.dvd_sum fun x _ ↦ ?_
    have hpar := even_choose_or_even_sub_choose_of_odd_choose hodd (Nat.succ_pos x)
    rw [hki] at hpar
    rcases hpar with ⟨c, hc⟩ | ⟨c, hc⟩
    · refine ⟨(-1 : ℤ) ^ (x + 1) * (c : ℤ) * ((m + 1).choose (x + 1) : ℤ) *
        (m.choose (x + 1) : ℤ), ?_⟩
      rw [hc]; push_cast; ring
    · refine ⟨(-1 : ℤ) ^ (x + 1) * (i.choose (x + 1) : ℤ) * (c : ℤ) *
        (m.choose (x + 1) : ℤ), ?_⟩
      rw [hc]; push_cast; ring
  obtain ⟨q, hq⟩ := hdvd
  exact ⟨-q, by linarith⟩

/-! ### 5. Triple Binomial Parity and Vandermonde Convolution -/

private lemma eq_zero_of_all_bits_zero : ∀ m : ℕ, (∀ t : ℕ, (m / 2 ^ t) % 2 = 0) → m = 0
  | 0, _ => rfl
  | m + 1, h => by
    have h0 := h 0
    simp only [pow_zero, Nat.div_one] at h0
    have hrec : ∀ t : ℕ, (((m + 1) / 2) / 2 ^ t) % 2 = 0 := fun t ↦ by
      simpa [pow_succ', ← Nat.div_div_eq_div_mul] using h (t + 1)
    have hdiv := eq_zero_of_all_bits_zero ((m + 1) / 2) hrec
    omega

private lemma two_pow_dvd_of_bits_lt_zero {m : ℕ} :
    ∀ t : ℕ, (∀ r < t, (m / 2 ^ r) % 2 = 0) → 2 ^ t ∣ m
  | 0, _ => by simp
  | t + 1, h => by
    obtain ⟨q, hq⟩ :=
      two_pow_dvd_of_bits_lt_zero t (fun r hr ↦ h r (lt_trans hr (Nat.lt_succ_self t)))
    have hqt : (m / 2 ^ t) % 2 = 0 := h t (Nat.lt_succ_self t)
    rw [hq, Nat.mul_div_cancel_left _ (pow_pos zero_lt_two t)] at hqt
    obtain ⟨q', rfl⟩ : 2 ∣ q := Nat.dvd_of_mod_eq_zero hqt
    exact ⟨q', by rw [hq, pow_succ]; ring⟩

private lemma zero_bit_of_sum_bit_one {k i l m t : ℕ} (hik_le : BinaryDigitLe i k)
    (hl_le : BinaryDigitLe l (k - i)) (hml : m + l = k - i) (hit1 : (i / 2 ^ t) % 2 = 1)
    (hdvd : 2 ^ t ∣ m) : (m / 2 ^ t) % 2 = 0 := by
  obtain ⟨q, hq⟩ := hdvd
  have hadd_div : ((k - i) / 2 ^ t) % 2 = (q + l / 2 ^ t) % 2 := by
    rw [← hml, hq, Nat.mul_add_div (pow_pos zero_lt_two t)]
  have hk_sum := sub_div_two_pow_mod_two_of_binaryDigitLe hik_le t
  have hkt := hik_le t
  have hk2 : (k / 2 ^ t) % 2 < 2 := Nat.mod_lt _ zero_lt_two
  have hlt_bit := hl_le t
  have hq_mod : q % 2 = 0 := by omega
  rw [hq, Nat.mul_div_cancel_left _ (pow_pos zero_lt_two t), hq_mod]

/-- When `1 ≤ i`, `Odd (k.choose i)`, and `l ≤ k - i`, the triple product of signed binomial
coefficients $\binom{k - i}{l}\binom{i}{k - i - l}\binom{i - 2}{k - i - l - 2}$ is even. -/
theorem even_triple_signedChoose_of_odd_choose {k i l : ℕ} (hi : 1 ≤ i) (hodd : Odd (k.choose i))
    (hl : l ≤ k - i) :
    Even (signedChoose (k - i : ℕ) (l : ℤ) *
      signedChoose (i : ℕ) ((k - i - l : ℕ) : ℤ) *
      signedChoose ((i : ℤ) - 2) ((k : ℤ) - (i : ℤ) - (l : ℤ) - 2)) := by
  by_contra hnot_even
  rw [Int.not_even_iff_odd] at hnot_even
  rcases Int.odd_mul.mp hnot_even with ⟨h12, _⟩
  rcases Int.odd_mul.mp h12 with ⟨h1_int, h2_int⟩
  rw [signedChoose_natCast_natCast, Int.odd_natCast] at h1_int h2_int
  have hik_le : BinaryDigitLe i k := (odd_choose_iff_binaryDigitLe k i).mp hodd
  have hik : i ≤ k := le_of_binaryDigitLe hik_le
  have hl_le : BinaryDigitLe l (k - i) := (odd_choose_iff_binaryDigitLe (k - i) l).mp h1_int
  let m := k - i - l
  have hm_le : BinaryDigitLe m i := (odd_choose_iff_binaryDigitLe i m).mp h2_int
  have hml : m + l = k - i := Nat.sub_add_cancel hl
  let s := trailingZeros i
  have hs1 : (i / 2 ^ s) % 2 = 1 := bit_trailingZeros_eq_one hi
  have hm_bits : ∀ t : ℕ, (m / 2 ^ t) % 2 = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rcases lt_trichotomy t s with hts | rfl | hst
      · have hit := bit_lt_trailingZeros_eq_zero i hts
        have hmt := hm_le t; omega
      · exact zero_bit_of_sum_bit_one hik_le hl_le hml hs1 (two_pow_dvd_of_bits_lt_zero s ih)
      · rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ t) with hit0 | hit1
        · have hmt := hm_le t; omega
        · exact zero_bit_of_sum_bit_one hik_le hl_le hml hit1 (two_pow_dvd_of_bits_lt_zero t ih)
  have hm0 : m = 0 := eq_zero_of_all_bits_zero m hm_bits
  have harg : (k : ℤ) - (i : ℤ) - (l : ℤ) - 2 = -2 := by
    have hsub : ((k - i - l : ℕ) : ℤ) = (k : ℤ) - (i : ℤ) - (l : ℤ) := by
      rw [Int.ofNat_sub hl, Int.ofNat_sub hik]
    change (m : ℤ) = _ at hsub; omega
  rw [harg, signedChoose_of_lt_zero_right (by omega : (-2 : ℤ) < 0), mul_zero] at hnot_even
  exact Int.not_odd_zero hnot_even

/-- Vandermonde's convolution identity expressed with `signedChoose`:
$\sum_{l = 0}^a \binom{a}{l}\binom{b}{c - l} = \binom{a + b}{c}$. -/
theorem vandermonde_signedChoose (a b c : ℕ) :
    (∑ l ∈ Finset.range (a + 1), (a.choose l : ℤ) * signedChoose (b : ℕ) ((c : ℤ) - (l : ℤ))) =
      ((a + b).choose c : ℤ) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
  rcases le_or_gt c a with hca | hac
  · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hca))]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlc : l ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [show (c : ℤ) - (l : ℤ) = ((c - l : ℕ) : ℤ) by omega, signedChoose_natCast_natCast,
        Nat.cast_mul]
    · intro l _ hnot
      have hcl : c < l := not_le.mp (fun hlc ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hlc)))
      rw [signedChoose_of_lt_zero_right (by omega : (c : ℤ) - (l : ℤ) < 0), mul_zero]
  · rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_of_lt hac)))]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlc : l ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [show (c : ℤ) - (l : ℤ) = ((c - l : ℕ) : ℤ) by omega, signedChoose_natCast_natCast,
        Nat.cast_mul]
    · intro l _ hnot
      have hal : a < l := not_le.mp (fun hla ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hla)))
      simp [Nat.choose_eq_zero_of_lt hal]

end Papers.arxiv_1710_09096
