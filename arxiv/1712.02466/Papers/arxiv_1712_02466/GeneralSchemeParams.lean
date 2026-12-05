module

public import Papers.arxiv_1712_02466.Defs
import Mathlib.Data.Nat.Choose.Sum

/-!
# Multiplicity Parameters and Combinatorial Identities for General Coded PIR

Server-group multiplicity sequences $\alpha_j, \beta_j$, server-group multiplicities
$\gamma_j^{(i)}$, divisibility and recurrence relations, and exact binomial sums for
sub-packetization, access number, and download size (`Sections 5.2–5.4`).

## Main declarations

- `schemeAlpha`, `schemeBeta`, `serverGroupMult`: server-group $j$-sum multiplicities $\alpha_j$,
  $\beta_j$, and $\gamma_j^{(i)}$ (`Sections 5.2–5.3`, Eqs. (35)–(36)).
- `total_subsums_eq`, `dvd_total_subsums`, `schemeAlpha_succ_add`, `schemeBeta_succ_add`,
  `schemeAlpha_le`, `schemeBeta_le`, `serverGroupMult_le`, `serverGroupMult_succ_add`,
  `sum_serverGroupMult_eq`, `schemeAlpha_beta_G1_eq`, `schemeAlpha_beta_geom_eq`: exact
  divisibility, recurrence, and bound identities (Eqs. (30)–(31), (33)–(34), (37)).
- `sum_choose_subsums_eq_pow`, `sum_choose_undesired_eq`, `scheme_total_access_eq`,
  `scheme_total_download_eq`, `scheme_total_download_real_eq`: sub-packetization
  $\tilde{L} = n^{M-1}$, access number $\omega = M K n^{M-1}$, and download size
  $D = K \frac{n^M - k^M}{n - k}$ (Eqs. (38)–(40), `Section 5.4`).

## Source correspondence

In `SCIS_coded_Scheme.tex` (`arXiv:1712.02466v1`):
- Section 5.2: `serverGroupMult` (Table 1), `dvd_total_subsums` (Eq. (30)),
  `schemeAlpha_succ_add` (Eq. (31)), `schemeBeta_succ_add` (Eq. (31)).
- Section 5.3: `schemeAlpha` (Eqs. (35)–(36)),
  `schemeBeta` (Eqs. (35)–(36)),
  `schemeAlpha_beta_G1_eq` (Eq. (33)), `schemeAlpha_beta_geom_eq` (Eq. (34)),
  `total_subsums_eq` (Eq. (37)), `sum_choose_subsums_eq_pow` (Eq. (38)),
  `sum_choose_undesired_eq` (Eq. (39)), `scheme_total_access_eq` (Eq. (40)).
- Section 5.4: `scheme_total_download_eq`, `scheme_total_download_real_eq`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1712_02466

/-! ### Reduced code parameters and multiplicity sequences -/

section Parameters

private lemma reduced_params_spec {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) :
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    1 ≤ d ∧ 1 ≤ k ∧ k < n ∧ 2 ≤ n ∧ N = n * d ∧ K = k * d ∧ Nat.Coprime n k := by
  dsimp only
  set d := Nat.gcd N K
  have hd : 1 ≤ d := Nat.gcd_pos_of_pos_right N (by omega)
  have hN : N = (N / d) * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left N K)).symm
  have hKeq : K = (K / d) * d := (Nat.div_mul_cancel (Nat.gcd_dvd_right N K)).symm
  have hk1 : 1 ≤ K / d := by
    by_contra hk0
    have hz : K / d = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hz, zero_mul] at hKeq
    omega
  have hkn : K / d < N / d := by
    by_contra hge
    have hle : N / d ≤ K / d := by omega
    have : (N / d) * d ≤ (K / d) * d := Nat.mul_le_mul_right d hle
    omega
  have hcop : Nat.Coprime (N / d) (K / d) := Nat.coprime_div_gcd_div_gcd (by omega : 0 < d)
  exact ⟨hd, hk1, hkn, by omega, hN, hKeq, hcop⟩

private lemma reduced_two_mul_le_iff {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) :
    2 * (K / Nat.gcd N K) ≤ N / Nat.gcd N K ↔ 2 * K ≤ N := by
  obtain ⟨hd, _, _, _, hN, hKeq, _⟩ := reduced_params_spec hK hKN
  set d := Nat.gcd N K
  set n := N / d
  set k := K / d
  constructor
  · intro hle
    have hmul : (2 * k) * d ≤ n * d := Nat.mul_le_mul_right d hle
    have h2K : 2 * K = (2 * k) * d := by rw [hKeq]; ring
    omega
  · intro hle
    by_contra hlt
    have h1 : n < 2 * k := by omega
    have hmul : n * d < (2 * k) * d := Nat.mul_lt_mul_of_pos_right h1 (by omega)
    have h2K : 2 * K = (2 * k) * d := by rw [hKeq]; ring
    omega

private def intPolyQuot₁ (n k r : ℕ) : ℤ :=
  (((n - k : ℤ) ^ r - (-(k : ℤ)) ^ r) / (n : ℤ))

private lemma intPolyQuot₁_mul (n k r : ℕ) :
    intPolyQuot₁ n k r * (n : ℤ) = (n - k : ℤ) ^ r - (-(k : ℤ)) ^ r := by
  rw [intPolyQuot₁]
  have hdvd : (n : ℤ) ∣ (n - k : ℤ) ^ r - (-(k : ℤ)) ^ r := by
    have hd := sub_dvd_pow_sub_pow (n - k : ℤ) (-(k : ℤ)) r
    have hsub : (n - k : ℤ) - (-(k : ℤ)) = (n : ℤ) := by ring
    rwa [hsub] at hd
  exact Int.ediv_mul_cancel hdvd

private lemma intPolyQuot₁_nonneg {n k : ℕ} (h2k : 2 * k ≤ n) (r : ℕ) :
    0 ≤ intPolyQuot₁ n k r := by
  rw [intPolyQuot₁]
  refine Int.ediv_nonneg ?_ (Nat.cast_nonneg n)
  have hle : (k : ℤ) ≤ (n - k : ℤ) := by omega
  have h1 : (-(k : ℤ)) ^ r ≤ |(k : ℤ)| ^ r := by
    calc
      (-(k : ℤ)) ^ r ≤ |(-(k : ℤ)) ^ r| := le_abs_self _
      _ = |-(k : ℤ)| ^ r := abs_pow _ r
      _ = |(k : ℤ)| ^ r := by rw [abs_neg]
  have h2 : |(k : ℤ)| ^ r ≤ (n - k : ℤ) ^ r := by
    rw [abs_of_nonneg (Nat.cast_nonneg k)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg k) hle r
  linarith

private lemma intPolyQuot₁_toNat_cast {n k : ℕ} (h2k : 2 * k ≤ n) (r : ℕ) :
    ((intPolyQuot₁ n k r).toNat : ℤ) = intPolyQuot₁ n k r :=
  Int.toNat_of_nonneg (intPolyQuot₁_nonneg h2k r)

private lemma intPolyQuot₁_zero (n k : ℕ) : intPolyQuot₁ n k 0 = 0 := by
  simp [intPolyQuot₁]

private lemma intPolyQuot₁_rec (n k : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    intPolyQuot₁ n k (r + 1) + (k : ℤ) * intPolyQuot₁ n k r = (n - k : ℤ) ^ r := by
  have hn0 : (n : ℤ) ≠ 0 := by omega
  apply mul_right_cancel₀ hn0
  calc
    (intPolyQuot₁ n k (r + 1) + (k : ℤ) * intPolyQuot₁ n k r) * (n : ℤ)
      = intPolyQuot₁ n k (r + 1) * (n : ℤ) + (k : ℤ) * (intPolyQuot₁ n k r * (n : ℤ)) := by ring
    _ = ((n - k : ℤ) ^ (r + 1) - (-(k : ℤ)) ^ (r + 1)) +
          (k : ℤ) * ((n - k : ℤ) ^ r - (-(k : ℤ)) ^ r) := by
        rw [intPolyQuot₁_mul, intPolyQuot₁_mul]
    _ = (n - k : ℤ) ^ r * (n : ℤ) := by ring

private def intPolyQuot₂ (n k r : ℕ) : ℤ :=
  (((k : ℤ) ^ r - ((k : ℤ) - (n : ℤ)) ^ r) / (n : ℤ))

private lemma intPolyQuot₂_mul (n k r : ℕ) :
    intPolyQuot₂ n k r * (n : ℤ) = (k : ℤ) ^ r - ((k : ℤ) - (n : ℤ)) ^ r := by
  rw [intPolyQuot₂]
  have hdvd : (n : ℤ) ∣ (k : ℤ) ^ r - ((k : ℤ) - (n : ℤ)) ^ r := by
    have hd := sub_dvd_pow_sub_pow (k : ℤ) ((k : ℤ) - (n : ℤ)) r
    have hsub : (k : ℤ) - ((k : ℤ) - (n : ℤ)) = (n : ℤ) := by ring
    rwa [hsub] at hd
  exact Int.ediv_mul_cancel hdvd

private lemma intPolyQuot₂_nonneg {n k : ℕ} (hkn : k < n) (hn2k : n < 2 * k) (r : ℕ) :
    0 ≤ intPolyQuot₂ n k r := by
  rw [intPolyQuot₂]
  refine Int.ediv_nonneg ?_ (Nat.cast_nonneg n)
  have h1 : ((k : ℤ) - (n : ℤ)) ^ r ≤ |(k : ℤ) - (n : ℤ)| ^ r := by
    calc
      ((k : ℤ) - (n : ℤ)) ^ r ≤ |((k : ℤ) - (n : ℤ)) ^ r| := le_abs_self _
      _ = |(k : ℤ) - (n : ℤ)| ^ r := abs_pow _ r
  have h2 : |(k : ℤ) - (n : ℤ)| ≤ (k : ℤ) := by
    rw [abs_le]
    constructor <;> omega
  have h3 : |(k : ℤ) - (n : ℤ)| ^ r ≤ (k : ℤ) ^ r :=
    pow_le_pow_left₀ (abs_nonneg _) h2 r
  linarith

private lemma intPolyQuot₂_toNat_cast {n k : ℕ} (hkn : k < n) (hn2k : n < 2 * k) (r : ℕ) :
    ((intPolyQuot₂ n k r).toNat : ℤ) = intPolyQuot₂ n k r :=
  Int.toNat_of_nonneg (intPolyQuot₂_nonneg hkn hn2k r)

private lemma intPolyQuot₂_rec (n k : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    intPolyQuot₂ n k (r + 1) + ((n : ℤ) - (k : ℤ)) * intPolyQuot₂ n k r = (k : ℤ) ^ r := by
  have hn0 : (n : ℤ) ≠ 0 := by omega
  apply mul_right_cancel₀ hn0
  calc
    (intPolyQuot₂ n k (r + 1) + ((n : ℤ) - (k : ℤ)) * intPolyQuot₂ n k r) * (n : ℤ)
      = intPolyQuot₂ n k (r + 1) * (n : ℤ) +
          ((n : ℤ) - (k : ℤ)) * (intPolyQuot₂ n k r * (n : ℤ)) := by ring
    _ = ((k : ℤ) ^ (r + 1) - ((k : ℤ) - (n : ℤ)) ^ (r + 1)) +
          ((n : ℤ) - (k : ℤ)) * ((k : ℤ) ^ r - ((k : ℤ) - (n : ℤ)) ^ r) := by
        rw [intPolyQuot₂_mul, intPolyQuot₂_mul]
    _ = (k : ℤ) ^ r * (n : ℤ) := by ring

/-- Multiplicity parameter $\alpha_j$ giving the number of each $\Lambda$-type $j$-sum requested
from each of the first $N - K$ servers (`Section 5.3`, Eqs. (35)–(36)). -/
def schemeAlpha (N K M j : ℕ) : ℕ :=
  if j = 0 ∨ M < j then 0
  else
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    if 2 * K ≤ N then
      (((n - k : ℤ) ^ (j - 1) - (-(k : ℤ)) ^ (j - 1)) / (n : ℤ)).toNat * k ^ (M - j + 1)
    else
      (((k : ℤ) ^ (M - j) - ((k : ℤ) - (n : ℤ)) ^ (M - j)) / (n : ℤ)).toNat * k * (n - k) ^ (j - 1)

/-- Definitional unfolding of `schemeAlpha`. -/
lemma schemeAlpha_def (N K M j : ℕ) :
    schemeAlpha N K M j =
      if j = 0 ∨ M < j then 0
      else
        let d := Nat.gcd N K
        let n := N / d
        let k := K / d
        if 2 * K ≤ N then
          (((n - k : ℤ) ^ (j - 1) - (-(k : ℤ)) ^ (j - 1)) / (n : ℤ)).toNat * k ^ (M - j + 1)
        else
          (((k : ℤ) ^ (M - j) - ((k : ℤ) - (n : ℤ)) ^ (M - j)) / (n : ℤ)).toNat *
            k * (n - k) ^ (j - 1) := by
  rfl

/-- Multiplicity parameter $\beta_j$ giving the number of each $\Lambda$-type $j$-sum requested
from each of the last $K$ servers (`Section 5.3`, Eqs. (35)–(36)). -/
def schemeBeta (N K M j : ℕ) : ℕ :=
  if j = 0 ∨ M < j then 0
  else
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    if 2 * K ≤ N then
      if j = 1 then k ^ (M - 1)
      else
        (((n - k : ℤ) ^ (j - 2) - (-(k : ℤ)) ^ (j - 2)) / (n : ℤ)).toNat *
          (n - k) * k ^ (M - j + 1)
    else
      (((k : ℤ) ^ (M - j + 1) - ((k : ℤ) - (n : ℤ)) ^ (M - j + 1)) / (n : ℤ)).toNat *
        (n - k) ^ (j - 1)

/-- Definitional unfolding of `schemeBeta`. -/
lemma schemeBeta_def (N K M j : ℕ) :
    schemeBeta N K M j =
      if j = 0 ∨ M < j then 0
      else
        let d := Nat.gcd N K
        let n := N / d
        let k := K / d
        if 2 * K ≤ N then
          if j = 1 then k ^ (M - 1)
          else
            (((n - k : ℤ) ^ (j - 2) - (-(k : ℤ)) ^ (j - 2)) / (n : ℤ)).toNat *
              (n - k) * k ^ (M - j + 1)
        else
          (((k : ℤ) ^ (M - j + 1) - ((k : ℤ) - (n : ℤ)) ^ (M - j + 1)) / (n : ℤ)).toNat *
            (n - k) ^ (j - 1) := by
  rfl

/-- Server-group multiplicity $\gamma_j^{(i)}$ equal to $\alpha_j$ for the first $N - K$ servers
and $\beta_j$ for the remaining $K$ servers (`Section 5.2`, `Table 1`). -/
def serverGroupMult (N K M : ℕ) (i : Fin N) (j : ℕ) : ℕ :=
  if i.1 < N - K then schemeAlpha N K M j else schemeBeta N K M j

/-- Definitional unfolding of `serverGroupMult`. -/
lemma serverGroupMult_def (N K M : ℕ) (i : Fin N) (j : ℕ) :
    serverGroupMult N K M i j =
      if i.1 < N - K then schemeAlpha N K M j else schemeBeta N K M j := by
  rfl

@[simp] lemma schemeAlpha_zero (N K M : ℕ) : schemeAlpha N K M 0 = 0 := by
  simp [schemeAlpha_def]

@[simp] lemma schemeBeta_zero (N K M : ℕ) : schemeBeta N K M 0 = 0 := by
  simp [schemeBeta_def]

@[simp] lemma serverGroupMult_zero (N K M : ℕ) (i : Fin N) :
    serverGroupMult N K M i 0 = 0 := by
  simp [serverGroupMult_def]

lemma schemeAlpha_of_gt {N K M j : ℕ} (hj : M < j) : schemeAlpha N K M j = 0 := by
  simp [schemeAlpha_def, hj]

lemma schemeBeta_of_gt {N K M j : ℕ} (hj : M < j) : schemeBeta N K M j = 0 := by
  simp [schemeBeta_def, hj]

private lemma schemeAlpha_cast_case1 {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N)
    (h2K : 2 * K ≤ N) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    (schemeAlpha N K M j : ℤ) =
      intPolyQuot₁ (N / Nat.gcd N K) (K / Nat.gcd N K) (j - 1) *
        ((K / Nat.gcd N K : ℕ) : ℤ) ^ (M - j + 1) := by
  have h2k : 2 * (K / Nat.gcd N K) ≤ N / Nat.gcd N K :=
    (reduced_two_mul_le_iff hK hKN).mpr h2K
  have hcond : ¬ (j = 0 ∨ M < j) := by omega
  rw [schemeAlpha_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2K h)]
  rw [Nat.cast_mul, Nat.cast_pow, ← intPolyQuot₁_toNat_cast h2k (j - 1)]
  rfl

private lemma schemeBeta_cast_case1 {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N)
    (h2K : 2 * K ≤ N) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    (schemeBeta N K M j : ℤ) =
      if j = 1 then ((K / Nat.gcd N K : ℕ) : ℤ) ^ (M - 1)
      else
        intPolyQuot₁ (N / Nat.gcd N K) (K / Nat.gcd N K) (j - 2) *
          (((N / Nat.gcd N K : ℕ) : ℤ) - ((K / Nat.gcd N K : ℕ) : ℤ)) *
          ((K / Nat.gcd N K : ℕ) : ℤ) ^ (M - j + 1) := by
  obtain ⟨_, _, hkn, _, _, _, _⟩ := reduced_params_spec hK hKN
  have h2k : 2 * (K / Nat.gcd N K) ≤ N / Nat.gcd N K :=
    (reduced_two_mul_le_iff hK hKN).mpr h2K
  have hcond : ¬ (j = 0 ∨ M < j) := by omega
  rw [schemeBeta_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2K h)]
  split_ifs with hj
  · rw [Nat.cast_pow]
  · have hkl : K / Nat.gcd N K ≤ N / Nat.gcd N K := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkl, Nat.cast_pow,
      ← intPolyQuot₁_toNat_cast h2k (j - 2)]
    rfl

private lemma schemeAlpha_cast_case2 {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N)
    (h2K : ¬ 2 * K ≤ N) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    (schemeAlpha N K M j : ℤ) =
      intPolyQuot₂ (N / Nat.gcd N K) (K / Nat.gcd N K) (M - j) *
        ((K / Nat.gcd N K : ℕ) : ℤ) *
        (((N / Nat.gcd N K : ℕ) : ℤ) - ((K / Nat.gcd N K : ℕ) : ℤ)) ^ (j - 1) := by
  obtain ⟨_, _, hkn, _, _, _, _⟩ := reduced_params_spec hK hKN
  have hn2k : N / Nat.gcd N K < 2 * (K / Nat.gcd N K) := by
    have hnot := mt (reduced_two_mul_le_iff hK hKN).mp h2K
    omega
  have hcond : ¬ (j = 0 ∨ M < j) := by omega
  rw [schemeAlpha_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2K)]
  have hkl : K / Nat.gcd N K ≤ N / Nat.gcd N K := by omega
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hkl,
    ← intPolyQuot₂_toNat_cast hkn hn2k (M - j)]
  rfl

private lemma schemeBeta_cast_case2 {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N)
    (h2K : ¬ 2 * K ≤ N) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    (schemeBeta N K M j : ℤ) =
      intPolyQuot₂ (N / Nat.gcd N K) (K / Nat.gcd N K) (M - j + 1) *
        (((N / Nat.gcd N K : ℕ) : ℤ) - ((K / Nat.gcd N K : ℕ) : ℤ)) ^ (j - 1) := by
  obtain ⟨_, _, hkn, _, _, _, _⟩ := reduced_params_spec hK hKN
  have hn2k : N / Nat.gcd N K < 2 * (K / Nat.gcd N K) := by
    have hnot := mt (reduced_two_mul_le_iff hK hKN).mp h2K
    omega
  have hcond : ¬ (j = 0 ∨ M < j) := by omega
  rw [schemeBeta_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2K)]
  have hkl : K / Nat.gcd N K ≤ N / Nat.gcd N K := by omega
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hkl,
    ← intPolyQuot₂_toNat_cast hkn hn2k (M - j + 1)]
  rfl

/-- Total number of $\Lambda$-type $j$-sums across all $N$ servers equals
$K (n - k)^{j - 1} k^{M - j}$ (`Section 5.3`, Eq. (37)). -/
theorem total_subsums_eq {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    (N - K) * schemeAlpha N K M j + K * schemeBeta N K M j =
      K * ((n - k) ^ (j - 1) * k ^ (M - j)) := by
  dsimp only
  obtain ⟨hd, hk1, hkn, hn2, hN, hKeq, _⟩ := reduced_params_spec hK hKN
  have hcore : (((N / Nat.gcd N K : ℕ) : ℤ) - ((K / Nat.gcd N K : ℕ) : ℤ)) *
      (schemeAlpha N K M j : ℤ) +
      ((K / Nat.gcd N K : ℕ) : ℤ) * (schemeBeta N K M j : ℤ) =
      ((K / Nat.gcd N K : ℕ) : ℤ) *
        ((((N / Nat.gcd N K : ℕ) : ℤ) - ((K / Nat.gcd N K : ℕ) : ℤ)) ^ (j - 1) *
          ((K / Nat.gcd N K : ℕ) : ℤ) ^ (M - j)) := by
    by_cases h2K : 2 * K ≤ N
    · rw [schemeAlpha_cast_case1 hK hKN h2K hj1 hjM, schemeBeta_cast_case1 hK hKN h2K hj1 hjM]
      set n := N / Nat.gcd N K
      set k := K / Nat.gcd N K
      split_ifs with hj
      · subst hj; simp [intPolyQuot₁_zero]
      · have hj2 : 2 ≤ j := by omega
        have hsub1 : j - 1 = (j - 2) + 1 := by omega
        have hsub2 : M - j + 1 = (M - j) + 1 := by omega
        have hrec := intPolyQuot₁_rec n k (by omega : 1 ≤ n) (j - 2)
        rw [hsub1, hsub2, pow_succ']
        calc
          ((n : ℤ) - (k : ℤ)) * (intPolyQuot₁ n k ((j - 2) + 1) * ((k : ℤ) * (k : ℤ) ^ (M - j))) +
              (k : ℤ) * (intPolyQuot₁ n k (j - 2) * ((n : ℤ) - (k : ℤ)) *
                ((k : ℤ) * (k : ℤ) ^ (M - j)))
            = ((n : ℤ) - (k : ℤ)) * ((k : ℤ) * (k : ℤ) ^ (M - j)) *
                (intPolyQuot₁ n k ((j - 2) + 1) + (k : ℤ) * intPolyQuot₁ n k (j - 2)) := by ring
          _ = ((n : ℤ) - (k : ℤ)) * ((k : ℤ) * (k : ℤ) ^ (M - j)) *
                ((n : ℤ) - (k : ℤ)) ^ (j - 2) := by rw [hrec]
          _ = (k : ℤ) * (((n : ℤ) - (k : ℤ)) ^ ((j - 2) + 1) * (k : ℤ) ^ (M - j)) := by
                rw [pow_succ']; ring
    · rw [schemeAlpha_cast_case2 hK hKN h2K hj1 hjM, schemeBeta_cast_case2 hK hKN h2K hj1 hjM]
      set n := N / Nat.gcd N K
      set k := K / Nat.gcd N K
      have hsub : M - j + 1 = (M - j) + 1 := by omega
      have hrec := intPolyQuot₂_rec n k (by omega : 1 ≤ n) (M - j)
      rw [hsub]
      calc
        ((n : ℤ) - (k : ℤ)) * (intPolyQuot₂ n k (M - j) * (k : ℤ) *
            ((n : ℤ) - (k : ℤ)) ^ (j - 1)) +
            (k : ℤ) * (intPolyQuot₂ n k ((M - j) + 1) * ((n : ℤ) - (k : ℤ)) ^ (j - 1))
          = (k : ℤ) * ((n : ℤ) - (k : ℤ)) ^ (j - 1) *
              (intPolyQuot₂ n k ((M - j) + 1) +
                ((n : ℤ) - (k : ℤ)) * intPolyQuot₂ n k (M - j)) := by ring
        _ = (k : ℤ) * ((n : ℤ) - (k : ℤ)) ^ (j - 1) * (k : ℤ) ^ (M - j) := by rw [hrec]
        _ = (k : ℤ) * (((n : ℤ) - (k : ℤ)) ^ (j - 1) * (k : ℤ) ^ (M - j)) := by ring
  rw [← Int.ofNat_inj]
  set d := Nat.gcd N K
  set n := N / d
  set k := K / d
  push_cast [Nat.le_of_lt hKN, Nat.le_of_lt hkn]
  have hN_z : (N : ℤ) = (n : ℤ) * (d : ℤ) := by exact_mod_cast hN
  have hK_z : (K : ℤ) = (k : ℤ) * (d : ℤ) := by exact_mod_cast hKeq
  rw [hN_z, hK_z]
  calc
    ((n : ℤ) * (d : ℤ) - (k : ℤ) * (d : ℤ)) * (schemeAlpha N K M j : ℤ) +
        (k : ℤ) * (d : ℤ) * (schemeBeta N K M j : ℤ)
      = (((n : ℤ) - (k : ℤ)) * (schemeAlpha N K M j : ℤ) +
          (k : ℤ) * (schemeBeta N K M j : ℤ)) * (d : ℤ) := by ring
    _ = ((k : ℤ) * (((n : ℤ) - (k : ℤ)) ^ (j - 1) * (k : ℤ) ^ (M - j))) * (d : ℤ) := by rw [hcore]
    _ = (k : ℤ) * (d : ℤ) * (((n : ℤ) - (k : ℤ)) ^ (j - 1) * (k : ℤ) ^ (M - j)) := by ring

/-- Divisibility condition $K \mid (N - K)\alpha_j + K\beta_j$ (`Section 5.2`, Eq. (30)). -/
theorem dvd_total_subsums {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    K ∣ (N - K) * schemeAlpha N K M j + K * schemeBeta N K M j := by
  rw [total_subsums_eq hK hKN hj1 hjM]
  exact dvd_mul_right K _

/-- Recurrence $\alpha_{j+1} + \alpha_j = (n - k)^{j - 1} k^{M - j}$ (`Section 5.2`, Eq. (31)). -/
theorem schemeAlpha_succ_add {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N)
    (hj1 : 1 ≤ j) (hjM : j < M) :
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    schemeAlpha N K M (j + 1) + schemeAlpha N K M j = (n - k) ^ (j - 1) * k ^ (M - j) := by
  dsimp only
  obtain ⟨_, _, hkn, hn2, _, _, _⟩ := reduced_params_spec hK hKN
  rw [← Int.ofNat_inj]
  push_cast [Nat.le_of_lt hkn]
  by_cases h2K : 2 * K ≤ N
  · rw [schemeAlpha_cast_case1 hK hKN h2K (by omega) (by omega),
      schemeAlpha_cast_case1 hK hKN h2K hj1 (by omega)]
    set n := N / Nat.gcd N K
    set k := K / Nat.gcd N K
    have hsub1 : j + 1 - 1 = (j - 1) + 1 := by omega
    have hsub2 : M - j + 1 = (M - (j + 1) + 1) + 1 := by omega
    have hsub3 : M - (j + 1) + 1 = M - j := by omega
    have hrec := intPolyQuot₁_rec n k (by omega : 1 ≤ n) (j - 1)
    rw [hsub1, hsub2, hsub3, pow_succ']
    calc
      intPolyQuot₁ n k ((j - 1) + 1) * (k : ℤ) ^ (M - j) +
          intPolyQuot₁ n k (j - 1) * ((k : ℤ) * (k : ℤ) ^ (M - j))
        = (k : ℤ) ^ (M - j) *
            (intPolyQuot₁ n k ((j - 1) + 1) + (k : ℤ) * intPolyQuot₁ n k (j - 1)) := by ring
      _ = (k : ℤ) ^ (M - j) * ((n : ℤ) - (k : ℤ)) ^ (j - 1) := by rw [hrec]
      _ = ((n : ℤ) - (k : ℤ)) ^ (j - 1) * (k : ℤ) ^ (M - j) := by ring
  · rw [schemeAlpha_cast_case2 hK hKN h2K (by omega) (by omega),
      schemeAlpha_cast_case2 hK hKN h2K hj1 (by omega)]
    set n := N / Nat.gcd N K
    set k := K / Nat.gcd N K
    have hsub1 : j + 1 - 1 = (j - 1) + 1 := by omega
    have hsub2 : M - j = (M - (j + 1)) + 1 := by omega
    have hrec := intPolyQuot₂_rec n k (by omega : 1 ≤ n) (M - (j + 1))
    rw [hsub1, hsub2, pow_succ']
    calc
      intPolyQuot₂ n k (M - (j + 1)) * (k : ℤ) *
          (((n : ℤ) - (k : ℤ)) * ((n : ℤ) - (k : ℤ)) ^ (j - 1)) +
          intPolyQuot₂ n k ((M - (j + 1)) + 1) * (k : ℤ) * ((n : ℤ) - (k : ℤ)) ^ (j - 1)
        = (k : ℤ) * ((n : ℤ) - (k : ℤ)) ^ (j - 1) *
            (intPolyQuot₂ n k ((M - (j + 1)) + 1) +
              ((n : ℤ) - (k : ℤ)) * intPolyQuot₂ n k (M - (j + 1))) := by ring
      _ = (k : ℤ) * ((n : ℤ) - (k : ℤ)) ^ (j - 1) * (k : ℤ) ^ (M - (j + 1)) := by rw [hrec]
      _ = ((n : ℤ) - (k : ℤ)) ^ (j - 1) * (k : ℤ) ^ ((M - (j + 1)) + 1) := by
            rw [pow_succ']; ring

/-- Recurrence $\beta_{j+1} + \beta_j = (n - k)^{j - 1} k^{M - j}$ (`Section 5.2`, Eq. (31)). -/
theorem schemeBeta_succ_add {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N)
    (hj1 : 1 ≤ j) (hjM : j < M) :
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    schemeBeta N K M (j + 1) + schemeBeta N K M j = (n - k) ^ (j - 1) * k ^ (M - j) := by
  dsimp only
  obtain ⟨_, _, hkn, hn2, _, _, _⟩ := reduced_params_spec hK hKN
  rw [← Int.ofNat_inj]
  set n := N / Nat.gcd N K
  set k := K / Nat.gcd N K
  push_cast [Nat.le_of_lt hkn]
  by_cases h2K : 2 * K ≤ N
  · rw [schemeBeta_cast_case1 hK hKN h2K (by omega) (by omega),
      schemeBeta_cast_case1 hK hKN h2K hj1 (by omega)]
    have hj_succ_ne : j + 1 ≠ 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj_succ_ne)]
    split_ifs with hj_one
    · subst hj_one
      simp [intPolyQuot₁_zero, k]
    · have hj2 : 2 ≤ j := by omega
      have hsub1 : j + 1 - 2 = (j - 2) + 1 := by omega
      have hsub2 : M - j + 1 = (M - (j + 1) + 1) + 1 := by omega
      have hsub3 : M - (j + 1) + 1 = M - j := by omega
      have hrec := intPolyQuot₁_rec n k (by omega : 1 ≤ n) (j - 2)
      rw [hsub1, hsub2, hsub3, pow_succ']
      calc
        intPolyQuot₁ n k ((j - 2) + 1) * ((n : ℤ) - (k : ℤ)) * (k : ℤ) ^ (M - j) +
            intPolyQuot₁ n k (j - 2) * ((n : ℤ) - (k : ℤ)) * ((k : ℤ) * (k : ℤ) ^ (M - j))
          = ((n : ℤ) - (k : ℤ)) * (k : ℤ) ^ (M - j) *
              (intPolyQuot₁ n k ((j - 2) + 1) + (k : ℤ) * intPolyQuot₁ n k (j - 2)) := by ring
        _ = ((n : ℤ) - (k : ℤ)) * (k : ℤ) ^ (M - j) * ((n : ℤ) - (k : ℤ)) ^ (j - 2) := by
              rw [hrec]
        _ = ((n : ℤ) - (k : ℤ)) ^ ((j - 2) + 1) * (k : ℤ) ^ (M - j) := by rw [pow_succ']; ring
        _ = ((n : ℤ) - (k : ℤ)) ^ (j - 1) * (k : ℤ) ^ (M - j) := by
              have : (j - 2) + 1 = j - 1 := by omega
              rw [this]
  · rw [schemeBeta_cast_case2 hK hKN h2K (by omega) (by omega),
      schemeBeta_cast_case2 hK hKN h2K hj1 (by omega)]
    have hsub1 : j + 1 - 1 = (j - 1) + 1 := by omega
    have hsub2 : M - j + 1 = (M - (j + 1) + 1) + 1 := by omega
    have hsub3 : M - (j + 1) + 1 = M - j := by omega
    have hrec := intPolyQuot₂_rec n k (by omega : 1 ≤ n) (M - (j + 1) + 1)
    rw [hsub1, hsub2, pow_succ']
    calc
      intPolyQuot₂ n k (M - (j + 1) + 1) *
          (((n : ℤ) - (k : ℤ)) * ((n : ℤ) - (k : ℤ)) ^ (j - 1)) +
          intPolyQuot₂ n k ((M - (j + 1) + 1) + 1) * ((n : ℤ) - (k : ℤ)) ^ (j - 1)
        = ((n : ℤ) - (k : ℤ)) ^ (j - 1) *
            (intPolyQuot₂ n k ((M - (j + 1) + 1) + 1) +
              ((n : ℤ) - (k : ℤ)) * intPolyQuot₂ n k (M - (j + 1) + 1)) := by ring
      _ = ((n : ℤ) - (k : ℤ)) ^ (j - 1) * (k : ℤ) ^ (M - (j + 1) + 1) := by rw [hrec]
      _ = ((n : ℤ) - (k : ℤ)) ^ (j - 1) * (k : ℤ) ^ (M - j) := by rw [hsub3]

/-- Upper bound $\alpha_j \le (n - k)^{j - 1} k^{M - j}$ for $1 \le j \le M$. -/
theorem schemeAlpha_le {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    schemeAlpha N K M j ≤ (n - k) ^ (j - 1) * k ^ (M - j) := by
  dsimp only
  by_cases hlt : j < M
  · have h := schemeAlpha_succ_add hK hKN hj1 hlt
    dsimp only at h
    omega
  · have hj_eq : j = M := by omega
    rw [hj_eq]
    by_cases h2K : 2 * K ≤ N
    · have htot := total_subsums_eq hK hKN (by omega : 1 ≤ M) le_rfl
      dsimp only at htot
      rw [Nat.sub_self, pow_zero, mul_one] at htot
      have hKN_le : K ≤ N - K := by omega
      have h1 : K * schemeAlpha N K M M ≤ (N - K) * schemeAlpha N K M M :=
        Nat.mul_le_mul_right _ hKN_le
      have h2 : (N - K) * schemeAlpha N K M M ≤
          K * (N / Nat.gcd N K - K / Nat.gcd N K) ^ (M - 1) := by omega
      rw [Nat.sub_self, pow_zero, mul_one]
      exact Nat.le_of_mul_le_mul_left (le_trans h1 h2) hK
    · have hcond : ¬ (M = 0 ∨ M < M) := by omega
      rw [schemeAlpha_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2K)]
      simp

/-- Upper bound $\beta_j \le (n - k)^{j - 1} k^{M - j}$ for $1 \le j \le M$. -/
theorem schemeBeta_le {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    schemeBeta N K M j ≤ (n - k) ^ (j - 1) * k ^ (M - j) := by
  dsimp only
  by_cases hlt : j < M
  · have h := schemeBeta_succ_add hK hKN hj1 hlt
    dsimp only at h
    omega
  · have hj_eq : j = M := by omega
    rw [hj_eq]
    have htot := total_subsums_eq hK hKN (by omega : 1 ≤ M) le_rfl
    dsimp only at htot
    rw [Nat.sub_self, pow_zero, mul_one] at htot
    have h1 : K * schemeBeta N K M M ≤
        K * (N / Nat.gcd N K - K / Nat.gcd N K) ^ (M - 1) := by omega
    rw [Nat.sub_self, pow_zero, mul_one]
    exact Nat.le_of_mul_le_mul_left h1 hK

/-- Upper bound `serverGroupMult N K M i j ≤ (n - k) ^ (j - 1) * k ^ (M - j)` for `1 ≤ j ≤ M`. -/
theorem serverGroupMult_le {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N)
    (hj1 : 1 ≤ j) (hjM : j ≤ M) (i : Fin N) :
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    serverGroupMult N K M i j ≤ (n - k) ^ (j - 1) * k ^ (M - j) := by
  dsimp only
  rw [serverGroupMult_def]
  split_ifs
  · exact schemeAlpha_le hK hKN hj1 hjM
  · exact schemeBeta_le hK hKN hj1 hjM

/-- Recurrence `serverGroupMult N K M i (j + 1) + serverGroupMult N K M i j =
(n - k) ^ (j - 1) * k ^ (M - j)` for `1 ≤ j < M`. -/
theorem serverGroupMult_succ_add {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N)
    (hj1 : 1 ≤ j) (hjM : j < M) (i : Fin N) :
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    serverGroupMult N K M i (j + 1) + serverGroupMult N K M i j =
      (n - k) ^ (j - 1) * k ^ (M - j) := by
  dsimp only
  rw [serverGroupMult_def, serverGroupMult_def]
  split_ifs
  · exact schemeAlpha_succ_add hK hKN hj1 hjM
  · exact schemeBeta_succ_add hK hKN hj1 hjM

/-- Sum of `serverGroupMult N K M i j` over all $N$ servers equals
$K (n - k)^{j - 1} k^{M - j}$ for $1 \le j \le M$. -/
theorem sum_serverGroupMult_eq {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N)
    (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    ∑ i : Fin N, serverGroupMult N K M i j = K * ((n - k) ^ (j - 1) * k ^ (M - j)) := by
  dsimp only
  rw [← total_subsums_eq hK hKN hj1 hjM]
  simp_rw [serverGroupMult_def]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hcard1 : (Finset.univ.filter fun i : Fin N ↦ i.1 < N - K).card = N - K := by
    have hbij : (Finset.univ.filter fun i : Fin N ↦ i.1 < N - K) =
        (Finset.univ : Finset (Fin (N - K))).map
          ⟨fun u : Fin (N - K) ↦ ⟨u.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨u, rfl⟩; exact u.2
    rw [hbij, Finset.card_map, Finset.card_fin]
  have hcard2 : (Finset.univ.filter fun i : Fin N ↦ ¬ i.1 < N - K).card = K := by
    have hcompl :
        (Finset.univ.filter fun i : Fin N ↦ i.1 < N - K).card +
          (Finset.univ.filter fun i : Fin N ↦ ¬ i.1 < N - K).card =
          (Finset.univ : Finset (Fin N)).card :=
      Finset.card_filter_add_card_filter_not _
    rw [Finset.card_univ, Fintype.card_fin, hcard1] at hcompl
    omega
  rw [hcard1, hcard2]

private lemma red_total_subsums_eq {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N)
    (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    (n - k) * schemeAlpha N K M j + k * schemeBeta N K M j =
      k * ((n - k) ^ (j - 1) * k ^ (M - j)) := by
  dsimp only
  obtain ⟨hd, _, hkn, _, hN, hKeq, _⟩ := reduced_params_spec hK hKN
  set d := Nat.gcd N K
  set n := N / d
  set k := K / d
  have htot := total_subsums_eq (M := M) hK hKN hj1 hjM
  dsimp only at htot
  apply Nat.eq_of_mul_eq_mul_left hd
  have hL : d * ((n - k) * schemeAlpha N K M j + k * schemeBeta N K M j) =
      (N - K) * schemeAlpha N K M j + K * schemeBeta N K M j := by
    have hNdK : N - K = d * (n - k) := by
      zify [Nat.le_of_lt hKN, Nat.le_of_lt hkn]
      have hNz : (N : ℤ) = (n : ℤ) * (d : ℤ) := by exact_mod_cast hN
      have hKz : (K : ℤ) = (k : ℤ) * (d : ℤ) := by exact_mod_cast hKeq
      rw [hNz, hKz]
      ring
    rw [hNdK, Nat.mul_add, ← mul_assoc, hKeq]
    ring
  rw [hL, htot]
  change K * ((n - k) ^ (j - 1) * k ^ (M - j)) = d * (k * ((n - k) ^ (j - 1) * k ^ (M - j)))
  conv_lhs => arg 1; rw [hKeq]
  ring

/-- System Eq. (33) for $\alpha_j, \beta_j$ (`Section 5.3`):
$k\beta_{j+1} = (n - k)\alpha_j$ and $k\alpha_{j+1} = k\beta_j + (n - 2k)\alpha_j$ (written in
$\mathbb{Z}$ as $k\alpha_{j+1} + 2k\alpha_j = k\beta_j + n\alpha_j$). -/
theorem schemeAlpha_beta_G1_eq {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N)
    (hj1 : 1 ≤ j) (hjM : j < M) :
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    k * schemeBeta N K M (j + 1) = (n - k) * schemeAlpha N K M j ∧
      k * schemeAlpha N K M (j + 1) + 2 * k * schemeAlpha N K M j =
        k * schemeBeta N K M j + n * schemeAlpha N K M j ∧
      k ∣ (n - k) * schemeAlpha N K M M := by
  dsimp only
  obtain ⟨_, _, hkn, _, _, _, _⟩ := reduced_params_spec hK hKN
  have htot := red_total_subsums_eq (M := M) hK hKN hj1 (Nat.le_of_lt hjM)
  have htotM := red_total_subsums_eq (M := M) hK hKN (by omega : 1 ≤ M) le_rfl
  have hα := schemeAlpha_succ_add hK hKN hj1 hjM
  have hβ := schemeBeta_succ_add hK hKN hj1 hjM
  dsimp only at htot htotM hα hβ
  set d := Nat.gcd N K
  set n := N / d
  set k := K / d
  refine ⟨?_, ?_, ?_⟩
  · have hβ_mul : k * (schemeBeta N K M (j + 1) + schemeBeta N K M j) =
        k * ((n - k) ^ (j - 1) * k ^ (M - j)) := by rw [hβ]
    nlinarith
  · have hα_mul : k * (schemeAlpha N K M (j + 1) + schemeAlpha N K M j) =
        k * ((n - k) ^ (j - 1) * k ^ (M - j)) := by rw [hα]
    zify [Nat.le_of_lt hkn] at htot hα_mul ⊢
    linarith
  · refine ⟨(n - k) ^ (M - 1) * k ^ (M - M) - schemeBeta N K M M, ?_⟩
    have hle : schemeBeta N K M M ≤ (n - k) ^ (M - 1) * k ^ (M - M) :=
      schemeBeta_le hK hKN (by omega) le_rfl
    zify [hle] at htotM ⊢
    linarith

/-- Geometric series relations Eq. (34) (`Section 5.3`):
$k((n - k)\alpha_{j+1} + k\beta_{j+1}) = (n - k)((n - k)\alpha_j + k\beta_j)$ and
$\alpha_{j+1} - \beta_{j+1} = -(\alpha_j - \beta_j)$ for $1 \le j < M$. -/
theorem schemeAlpha_beta_geom_eq {N K M j : ℕ} (hK : 1 ≤ K) (hKN : K < N)
    (hj1 : 1 ≤ j) (hjM : j < M) :
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    k * ((n - k) * schemeAlpha N K M (j + 1) + k * schemeBeta N K M (j + 1)) =
      (n - k) * ((n - k) * schemeAlpha N K M j + k * schemeBeta N K M j) ∧
      (schemeAlpha N K M (j + 1) : ℤ) - (schemeBeta N K M (j + 1) : ℤ) =
        -((schemeAlpha N K M j : ℤ) - (schemeBeta N K M j : ℤ)) := by
  dsimp only
  have hα := schemeAlpha_succ_add hK hKN hj1 hjM
  have hβ := schemeBeta_succ_add hK hKN hj1 hjM
  have htotj := red_total_subsums_eq (M := M) hK hKN hj1 (Nat.le_of_lt hjM)
  have htotj1 := red_total_subsums_eq (M := M) hK hKN (by omega : 1 ≤ j + 1) hjM
  dsimp only at hα hβ htotj htotj1
  set d := Nat.gcd N K
  set n := N / d
  set k := K / d
  constructor
  · rw [htotj, htotj1]
    have hsub1 : j + 1 - 1 = j := by omega
    have hpow1 : (n - k) ^ j = (n - k) ^ (j - 1) * (n - k) := by
      rw [← pow_succ, Nat.sub_add_cancel hj1]
    have hpow2 : k ^ (M - j) = k ^ (M - (j + 1)) * k := by
      rw [← pow_succ, show M - (j + 1) + 1 = M - j by omega]
    rw [hsub1, hpow1, hpow2]
    ring
  · zify at hα hβ
    linarith

end Parameters

/-! ### Sub-packetization, access number, and download size identities -/

section CombinatorialSums

/-- Sub-packetization binomial identity
$\sum_{m=0}^{M-1} \binom{M-1}{m} (n - k)^m k^{M - 1 - m} = n^{M - 1}$ (`Section 5.3`,
Eq. (38)). -/
theorem sum_choose_subsums_eq_pow {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N) :
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    ∑ m ∈ Finset.range M, Nat.choose (M - 1) m * ((n - k) ^ m * k ^ (M - 1 - m)) = n ^ (M - 1) := by
  dsimp only
  obtain ⟨_, _, hkn, _, _, _, _⟩ := reduced_params_spec hK hKN
  set n := N / Nat.gcd N K
  set k := K / Nat.gcd N K
  have hM1 : M = (M - 1) + 1 := by omega
  have hnk : (n - k) + k = n := Nat.sub_add_cancel (Nat.le_of_lt hkn)
  calc
    ∑ m ∈ Finset.range M, Nat.choose (M - 1) m * ((n - k) ^ m * k ^ (M - 1 - m))
      = ∑ m ∈ Finset.range ((M - 1) + 1),
          (n - k) ^ m * k ^ (M - 1 - m) * Nat.choose (M - 1) m := by
          rw [← hM1]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ((n - k) + k) ^ (M - 1) := (add_pow (n - k) k (M - 1)).symm
    _ = n ^ (M - 1) := by rw [hnk]

/-- Undesired-record column count identity
$\sum_{m=1}^{M-1} \binom{M-2}{m-1} (n - k)^{m-1} k^{M - m} = k n^{M - 2}$ (`Section 5.3`,
Eq. (39)). -/
theorem sum_choose_undesired_eq {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N) :
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    ∑ m ∈ Finset.Ico 1 M, Nat.choose (M - 2) (m - 1) * ((n - k) ^ (m - 1) * k ^ (M - m)) =
      k * n ^ (M - 2) := by
  dsimp only
  obtain ⟨_, _, hkn, _, _, _, _⟩ := reduced_params_spec hK hKN
  set n := N / Nat.gcd N K
  set k := K / Nat.gcd N K
  have hnk : (n - k) + k = n := Nat.sub_add_cancel (Nat.le_of_lt hkn)
  have hM2 : M - 1 = (M - 2) + 1 := by omega
  have hbin : ∑ r ∈ Finset.range ((M - 2) + 1),
      (n - k) ^ r * k ^ ((M - 2) - r) * Nat.choose (M - 2) r = ((n - k) + k) ^ (M - 2) :=
    (add_pow (n - k) k (M - 2)).symm
  rw [Finset.sum_Ico_eq_sum_range]
  calc
    ∑ r ∈ Finset.range (M - 1),
        Nat.choose (M - 2) (1 + r - 1) * ((n - k) ^ (1 + r - 1) * k ^ (M - (1 + r)))
      = k * ∑ r ∈ Finset.range ((M - 2) + 1),
          (n - k) ^ r * k ^ ((M - 2) - r) * Nat.choose (M - 2) r := by
          rw [← hM2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          have h1 : 1 + r - 1 = r := by omega
          have h2 : M - (1 + r) = ((M - 2) - r) + 1 := by omega
          rw [h1, h2, pow_succ']
          ring
    _ = k * ((n - k) + k) ^ (M - 2) := by rw [hbin]
    _ = k * n ^ (M - 2) := by rw [hnk]

/-- Total access number identity
$\sum_{i=1}^N \sum_{j=1}^M \binom{M}{j} j \gamma_j^{(i)} = M K n^{M - 1}$ (`Section 5.3`,
Eq. (40)). -/
theorem scheme_total_access_eq {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N) :
    let d := Nat.gcd N K
    let n := N / d
    ∑ i : Fin N, ∑ j ∈ Finset.Icc 1 M, Nat.choose M j * j * serverGroupMult N K M i j =
      M * K * n ^ (M - 1) := by
  dsimp only
  set n := N / Nat.gcd N K
  set k := K / Nat.gcd N K
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.Icc 1 M,
      ∑ i : Fin N, Nat.choose M j * j * serverGroupMult N K M i j =
        M * K * (Nat.choose (M - 1) (j - 1) * ((n - k) ^ (j - 1) * k ^ (M - j))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hsum := sum_serverGroupMult_eq (M := M) hK hKN hj.1 hj.2
    dsimp only at hsum
    rw [← Finset.mul_sum, hsum]
    have hM1 : M = (M - 1) + 1 := by omega
    have hj1 : j = (j - 1) + 1 := by omega
    have hch : Nat.choose M j * j = M * Nat.choose (M - 1) (j - 1) := by
      conv_lhs => rw [hM1, hj1]
      rw [← Nat.add_one_mul_choose_eq (M - 1) (j - 1), ← hM1]
    calc
      Nat.choose M j * j * (K * ((n - k) ^ (j - 1) * k ^ (M - j)))
        = (Nat.choose M j * j) * K * ((n - k) ^ (j - 1) * k ^ (M - j)) := by ring
      _ = (M * Nat.choose (M - 1) (j - 1)) * K * ((n - k) ^ (j - 1) * k ^ (M - j)) := by rw [hch]
      _ = M * K * (Nat.choose (M - 1) (j - 1) * ((n - k) ^ (j - 1) * k ^ (M - j))) := by ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hIcc : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := rfl
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  have hidx : ∑ r ∈ Finset.range (M + 1 - 1),
      Nat.choose (M - 1) (1 + r - 1) * ((n - k) ^ (1 + r - 1) * k ^ (M - (1 + r))) =
      ∑ m ∈ Finset.range M, Nat.choose (M - 1) m * ((n - k) ^ m * k ^ (M - 1 - m)) := by
    have hM1 : M + 1 - 1 = M := by omega
    rw [hM1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : 1 + r - 1 = r := by omega
    have h2 : M - (1 + r) = M - 1 - r := by omega
    rw [h1, h2]
  rw [hidx, sum_choose_subsums_eq_pow hM hK hKN]

/-- Total download size identity in natural numbers
$\sum_{i=1}^N \sum_{j=1}^M \binom{M}{j} \gamma_j^{(i)} = K \sum_{m=0}^{M-1} n^{M - 1 - m} k^m$
(`Section 5.4`). -/
theorem scheme_total_download_eq {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N) :
    let d := Nat.gcd N K
    let n := N / d
    let k := K / d
    ∑ i : Fin N, ∑ j ∈ Finset.Icc 1 M, Nat.choose M j * serverGroupMult N K M i j =
      K * ∑ m ∈ Finset.range M, n ^ (M - 1 - m) * k ^ m := by
  dsimp only
  obtain ⟨_, _, hkn, _, _, _, _⟩ := reduced_params_spec hK hKN
  set n := N / Nat.gcd N K
  set k := K / Nat.gcd N K
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.Icc 1 M,
      ∑ i : Fin N, Nat.choose M j * serverGroupMult N K M i j =
        K * (Nat.choose M j * ((n - k) ^ (j - 1) * k ^ (M - j))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hsum := sum_serverGroupMult_eq (M := M) hK hKN hj.1 hj.2
    dsimp only at hsum
    rw [← Finset.mul_sum, hsum]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  congr 1
  have hnk_pos : 1 ≤ n - k := by omega
  apply Nat.eq_of_mul_eq_mul_left hnk_pos
  have hnk : (n - k) + k = n := Nat.sub_add_cancel (Nat.le_of_lt hkn)
  have hlhs : (n - k) * ∑ j ∈ Finset.Icc 1 M,
      Nat.choose M j * ((n - k) ^ (j - 1) * k ^ (M - j)) + k ^ M = n ^ M := by
    have hmul : (n - k) * ∑ j ∈ Finset.Icc 1 M,
        Nat.choose M j * ((n - k) ^ (j - 1) * k ^ (M - j)) =
        ∑ j ∈ Finset.Icc 1 M, Nat.choose M j * ((n - k) ^ j * k ^ (M - j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hj1 : j = (j - 1) + 1 := by omega
      calc
        (n - k) * (Nat.choose M j * ((n - k) ^ (j - 1) * k ^ (M - j)))
          = Nat.choose M j * (((n - k) * (n - k) ^ (j - 1)) * k ^ (M - j)) := by ring
        _ = Nat.choose M j * ((n - k) ^ ((j - 1) + 1) * k ^ (M - j)) := by rw [← pow_succ']
        _ = Nat.choose M j * ((n - k) ^ j * k ^ (M - j)) := by rw [← hj1]
    rw [hmul]
    have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0 : (0 : ℕ) ∉ Finset.Icc 1 M := by simp
    have hbin : ∑ j ∈ Finset.range (M + 1), Nat.choose M j * ((n - k) ^ j * k ^ (M - j)) =
        n ^ M := by
      calc
        ∑ j ∈ Finset.range (M + 1), Nat.choose M j * ((n - k) ^ j * k ^ (M - j))
          = ∑ j ∈ Finset.range (M + 1), (n - k) ^ j * k ^ (M - j) * Nat.choose M j := by
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ((n - k) + k) ^ M := (add_pow (n - k) k M).symm
        _ = n ^ M := by rw [hnk]
    rw [hrange, Finset.sum_insert h0] at hbin
    simp only [Nat.choose_zero_right, pow_zero, Nat.sub_zero, one_mul] at hbin
    omega
  have hrhs : (n - k) * (∑ m ∈ Finset.range M, n ^ (M - 1 - m) * k ^ m) + k ^ M = n ^ M := by
    zify [Nat.le_of_lt hkn]
    have hgeom : ((n : ℤ) - (k : ℤ)) * ∑ m ∈ Finset.range M, (n : ℤ) ^ (M - 1 - m) * (k : ℤ) ^ m =
        ∑ m ∈ Finset.range M, ((n : ℤ) ^ (M - m) * (k : ℤ) ^ m -
          (n : ℤ) ^ (M - (m + 1)) * (k : ℤ) ^ (m + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      have hsub1 : M - m = (M - 1 - m) + 1 := by omega
      have hsub2 : M - (m + 1) = M - 1 - m := by omega
      rw [hsub1, hsub2, pow_succ', pow_succ']
      ring
    rw [hgeom, Finset.sum_range_sub' (fun m ↦ (n : ℤ) ^ (M - m) * (k : ℤ) ^ m) M]
    simp
  omega

/-- Total download size in $\mathbb{R}$ equals $(K n^{M - 1}) / \mathcal{C}_{\mathrm{C-PIR}}$
(`Section 5.4`). -/
theorem scheme_total_download_real_eq {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N) :
    let d := Nat.gcd N K
    let n := N / d
    ((∑ i : Fin N, ∑ j ∈ Finset.Icc 1 M, Nat.choose M j * serverGroupMult N K M i j : ℕ) : ℝ) =
      ((K * n ^ (M - 1) : ℕ) : ℝ) / codedPIRCapacity M N K := by
  dsimp only
  obtain ⟨hd, _, _, hn2, hN, hKeq, _⟩ := reduced_params_spec hK hKN
  have hdl := scheme_total_download_eq hM hK hKN
  dsimp only at hdl
  rw [hdl, codedPIRCapacity_def, div_inv_eq_mul]
  set d := Nat.gcd N K
  set n := N / d
  set k := K / d
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hKN_ratio : (K : ℝ) / (N : ℝ) = (k : ℝ) / (n : ℝ) := by
    have hN_r : (N : ℝ) = (n : ℝ) * (d : ℝ) := by exact_mod_cast hN
    have hK_r : (K : ℝ) = (k : ℝ) * (d : ℝ) := by exact_mod_cast hKeq
    rw [hN_r, hK_r]
    exact mul_div_mul_right (k : ℝ) (n : ℝ) hd0
  rw [hKN_ratio, div_pow]
  have hpow : (n : ℝ) ^ (M - 1) = (n : ℝ) ^ (M - 1 - m) * (n : ℝ) ^ m := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  field_simp [hn0]

end CombinatorialSums

end Papers.arxiv_1712_02466
