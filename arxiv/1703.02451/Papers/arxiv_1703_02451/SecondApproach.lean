module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rene Ndoundam, Stephane Gael R. Ekodeck, "A
   Novel Approach of Pseudorandomly sorted list-based Steganography", arXiv:1703.02451,
   https://arxiv.org/abs/1703.02451. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_02451.Defs
public import Papers.arxiv_1703_02451.FirstApproach
public import Papers.arxiv_1703_02451.PermRank

import Mathlib.Tactic.FinCases

/-!
# Second Approach: Critical-Column Permutation Steganography (`arXiv:1703.02451`, Section 6.2)

This module formalizes the Second Approach hiding and recovery procedures from Section 6.2
(`main.tex`, lines 297–420) for an `n × (m + 1)` cover list
whose critical column is column `0`, including:

1. Exact formalization of Hiding Steps 1–8 (`main.tex:310-364`), including the submatrix copy
   and sort in Steps 6.1–6.7 and the optional Step 7 row permutation `ρ`.
2. Universal disproof of literal Recovery Step 3.5 (`main.tex:377-401`): for every `n ≥ 3`,
   `m ≥ 2` (`≥ 3` columns total), every distinct-column cover list, and every valid payload,
   re-sorting rows by column `j` after extracting column `j` corrupts the preceding column
   `j - 1` (because `rankPerm n 1 = n! - 1` cannot be reached by any valid control-bit block
   when `n ≥ 3`).
3. Concrete verification on Experiment 1 Table 11 (`tab:2ndApproach`, `main.tex:723-744`),
   showing literal Step 3.5 recovery returns `21874` for column 4 but wrong ranks `33354`,
   `13358`, `23128` for columns 3, 2, 1 instead of `26941, 29924, 20627`.
4. Sharply repaired Recovery (omitting the destructive Step 3.5 re-sort, fixing the Step 3.2
   `T2[j]` index typo to `T2[i]`, and collecting non-critical columns `1 .. m`), together with
   exact round-trip invertibility and full invariance under arbitrary adversary row permutations
   and row sortings (Remark 6.2.3, `main.tex:419`).

## Main definitions

- `secondApproachStep` / `secondApproachHideBlocks` / `secondApproachHide`: faithful Step 1–8
  hiding procedure with critical column `0` and optional Step 7 row permutation `ρ`.
- `secondApproachRecoverLiteralLoop` / `secondApproachRecoverLiteralRanks`: literal Recovery
  Steps 2–3 including Step 3.5 row re-sorting.
- `secondApproachRecoverBlocks` / `secondApproachRecover`: sharply repaired recovery procedure.

## Main results

- `rankPerm_one`: `rankPerm n 1 = n! - 1`.
- `unrankPerm_encodeControlBlock_ne_one`: for `n ≥ 3` and any valid block, the resulting
  permutation is never the identity `1`.
- `secondApproachRecoverLiteral_fails_universally`: universal disproof of literal Recovery
  Step 3.5 on column `m - 2` for all `n ≥ 3`, `m ≥ 2`, distinct-column cover lists, and valid
  payloads.
- `secondApproachRecover_secondApproachHide`: exact round-trip recovery for the repaired
  algorithm under arbitrary row permutations `ρ`.
- `secondApproachRecover_permuteRows` & `secondApproachRecover_sortRowsByCol`: full invariance
  of repaired recovery under adversary row permutations and row sorting (Remark 6.2.3).
- `secondApproach_exp1_table11_verification`: confirms Experiment 1 Second Approach decimal
  blocks `[20627, 29924, 26941, 21874]` and the failure of literal Step 3.5 recovery on
  Table 11 (`tab:2ndApproach`).
-/

public section

namespace Papers.arxiv_1703_02451

/-! ### Identity Permutation Rank Lemma -/

private theorem rankLoop_one (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n), rankLoop n k hk 1 = Nat.factorial k - 1
  | 0, _ => by simp [rankLoop]
  | k + 1, hk => by
    simp only [rankLoop, Equiv.Perm.one_apply, inv_one, Equiv.swap_self]
    have hmul1 : (1 * Equiv.refl (Fin n) : Equiv.Perm (Fin n)) = 1 := mul_one 1
    rw [hmul1, rankLoop_one n k (Nat.le_of_succ_le hk), Nat.factorial_succ]
    have hpos : 1 ≤ Nat.factorial k := Nat.factorial_pos k
    have hsub : (k + 1) * (Nat.factorial k - 1) + (k + 1) = (k + 1) * Nat.factorial k := by
      calc
        (k + 1) * (Nat.factorial k - 1) + (k + 1)
            = (k + 1) * (Nat.factorial k - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = (k + 1) * Nat.factorial k := by rw [Nat.sub_add_cancel hpos]
    omega

/-- In Myrvold–Ruskey ranking, the identity permutation `1 : Equiv.Perm (Fin n)` has the maximum
possible rank `n! - 1`. -/
theorem rankPerm_one (n : ℕ) : rankPerm n 1 = Nat.factorial n - 1 :=
  rankLoop_one n n (le_refl n)

/-- For `n ≥ 3`, `n!` is divisible by `3` and hence strictly greater than `2 ^ ⌊log₂(n!)⌋`. -/
theorem two_pow_log_factorial_lt {n : ℕ} (hn : 3 ≤ n) :
    2 ^ Nat.log 2 (Nat.factorial n) < Nat.factorial n := by
  have hle : 2 ^ Nat.log 2 (Nat.factorial n) ≤ Nat.factorial n :=
    Nat.pow_log_le_self 2 (Nat.factorial_ne_zero n)
  refine lt_of_le_of_ne hle ?_
  intro hEq
  have hdvd3 : 3 ∣ Nat.factorial n := Nat.dvd_factorial (by omega) hn
  rw [← hEq] at hdvd3
  have hcop : Nat.Coprime 3 (2 ^ Nat.log 2 (Nat.factorial n)) :=
    Nat.Coprime.pow_right _ (by decide)
  have hdvd1 : 3 ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using hdvd3)
  omega

/-- For `n ≥ 3` and any binary block `b` of length `≤ maxBlockBits n`, `encodeControlBlock b` is
strictly below `n! - 1 = rankPerm n 1`, so its Myrvold–Ruskey permutation is never `1`. -/
theorem unrankPerm_encodeControlBlock_ne_one {n : ℕ} {b : List Bool}
    (hn : 3 ≤ n) (hb : b.length ≤ maxBlockBits n) :
    unrankPerm n (encodeControlBlock b) ≠ 1 := by
  have hfac : 2 ≤ Nat.factorial n := le_trans (by decide : 2 ≤ Nat.factorial 3)
    (Nat.factorial_le hn)
  have hlog : 1 ≤ Nat.log 2 (Nat.factorial n) := by
    rw [Nat.le_log_iff_pow_le (by omega) (by omega)]
    simpa using hfac
  have hlen : b.length + 1 ≤ Nat.log 2 (Nat.factorial n) := by
    have : b.length ≤ Nat.log 2 (Nat.factorial n) - 1 := hb
    omega
  have hlt_pow : encodeControlBlock b < 2 ^ Nat.log 2 (Nat.factorial n) :=
    lt_of_lt_of_le (encodeControlBlock_lt_two_pow b) (Nat.pow_le_pow_right (by omega) hlen)
  have hlt_fac_sub : encodeControlBlock b < Nat.factorial n - 1 := by
    have := two_pow_log_factorial_lt hn
    omega
  intro hEq
  have hr := congrArg (rankPerm n) hEq
  rw [rankPerm_unrankPerm n _ (encodeControlBlock_lt_factorial (by omega) hb),
    rankPerm_one] at hr
  omega

/-! ### Second Approach Hiding (`main.tex:305-365`) -/

/-- One iteration `j` of Second Approach Hiding Steps 6.1–6.7 (`main.tex:320-360`):
copies columns `j.succ .. m` into a submatrix `M`, sorts the rows of `M` ascending by its
first column (`j.succ`), permutes column `j.succ` by `unrankPerm n dec`, and writes `M` back
into columns `j.succ .. m` while leaving columns `0 .. j` untouched. -/
def secondApproachStep {n m : ℕ} {α : Type*} [LinearOrder α]
    (L : CoverList n (m + 1) α) (j : Fin m) (dec : ℕ) : CoverList n (m + 1) α :=
  let τ : Equiv.Perm (Fin n) := Tuple.sort fun i : Fin n ↦ L i j.succ
  let σ : Equiv.Perm (Fin n) := unrankPerm n dec
  fun i k ↦
    if k.val < j.succ.val then L i k
    else if k = j.succ then sortColumn (fun r : Fin n ↦ L r j.succ) (σ i)
    else L (τ i) k

/-- Executes Steps 6.1–6.7 iteratively for columns `1, ..., k` (`k ≤ m`). -/
def secondApproachLoop {n m : ℕ} {α : Type*} [LinearOrder α]
    (blocks : Fin m → List Bool) :
    (k : ℕ) → k ≤ m → CoverList n (m + 1) α → CoverList n (m + 1) α
  | 0, _, L => L
  | k + 1, hk, L =>
    let Lprev := secondApproachLoop blocks k (Nat.le_of_succ_le hk) L
    secondApproachStep Lprev ⟨k, hk⟩ (encodeControlBlock (blocks ⟨k, hk⟩))

/-- Second Approach hiding (`main.tex:305-365`) on an `n × (m + 1)` cover list with critical
column `0`, explicit block tuple `blocks : Fin m → List Bool`, and optional Step 7 row
permutation `ρ : Equiv.Perm (Fin n)`. -/
def secondApproachHideBlocks {n m : ℕ} {α : Type*} [LinearOrder α]
    (L : CoverList n (m + 1) α) (blocks : Fin m → List Bool)
    (ρ : Equiv.Perm (Fin n)) : CoverList n (m + 1) α :=
  permuteRows ρ (secondApproachLoop blocks m (le_refl m) (sortRowsByCol L 0))

/-- Message-level Second Approach hiding (`main.tex:305-365`), splitting `s` into `m` blocks of
width at most `maxBlockBits n` across the `m` non-critical columns `1 .. m`. -/
def secondApproachHide {n m : ℕ} {α : Type*} [LinearOrder α]
    (L : CoverList n (m + 1) α) (s : List Bool)
    (ρ : Equiv.Perm (Fin n)) : CoverList n (m + 1) α :=
  secondApproachHideBlocks L (splitMessageBlocks m (maxBlockBits n) s) ρ

private theorem secondApproachLoop_spec {n m : ℕ} {α : Type*} [LinearOrder α]
    (L : CoverList n (m + 1) α) (blocks : Fin m → List Bool) :
    ∀ (k : ℕ) (hk : k ≤ m),
      let Lcur := secondApproachLoop blocks k hk (sortRowsByCol L 0)
      (∀ i : Fin n, Lcur i 0 = sortColumn (fun r : Fin n ↦ L r 0) i) ∧
      (∀ j : Fin m, j.val < k → ∀ i : Fin n,
        Lcur i j.succ =
          sortColumn (fun r : Fin n ↦ L r j.succ)
            (unrankPerm n (encodeControlBlock (blocks j)) i)) ∧
      (∀ j : Fin m, k ≤ j.val → ∃ τ : Equiv.Perm (Fin n),
        (fun i : Fin n ↦ Lcur i j.succ) = (fun r : Fin n ↦ L r j.succ) ∘ τ)
  | 0, _ => by
    refine ⟨fun i ↦ sortRowsByCol_self_col L 0 i, fun j hj ↦ absurd hj (Nat.not_lt_zero _), ?_⟩
    intro j _
    exact ⟨Tuple.sort fun r : Fin n ↦ L r 0, funext fun i ↦ sortRowsByCol_apply L 0 i j.succ⟩
  | k + 1, hk => by
    obtain ⟨h0, hdone, hrem⟩ := secondApproachLoop_spec L blocks k (Nat.le_of_succ_le hk)
    set Lprev := secondApproachLoop blocks k (Nat.le_of_succ_le hk) (sortRowsByCol L 0)
    set jk : Fin m := ⟨k, hk⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change secondApproachStep Lprev jk (encodeControlBlock (blocks jk)) i 0 = _
      unfold secondApproachStep
      rw [ite_eq_left (by simp [jk])]
      exact h0 i
    · intro j hj i
      change secondApproachStep Lprev jk (encodeControlBlock (blocks jk)) i j.succ = _
      unfold secondApproachStep
      by_cases hlt : j.val < k
      · rw [ite_eq_left (by simp [jk]; omega)]
        exact hdone j hlt i
      · have hjEq : j = jk := Fin.ext (by dsimp [jk]; omega)
        subst hjEq
        rw [ite_eq_right (by simp), ite_eq_left rfl]
        obtain ⟨τ, hτ⟩ := hrem jk (le_refl k)
        rw [hτ, sortColumn_comp_perm]
    · intro j hj
      obtain ⟨τ, hτ⟩ := hrem j (by omega)
      refine ⟨τ * Tuple.sort (fun i : Fin n ↦ Lprev i jk.succ), ?_⟩
      funext i
      change secondApproachStep Lprev jk (encodeControlBlock (blocks jk)) i j.succ = _
      unfold secondApproachStep
      have hnotlt : ¬ j.succ.val < jk.succ.val := by simp [jk]; omega
      have hne : j.succ ≠ jk.succ := fun h ↦ by
        have := congrArg Fin.val h; simp [jk] at this; omega
      rw [ite_eq_right hnotlt, ite_eq_right hne]
      exact congrFun hτ (Tuple.sort (fun r : Fin n ↦ Lprev r jk.succ) i)

/-- Closed-form column characterization of `secondApproachHideBlocks`: column `0` is
`sortColumn col₀ ∘ ρ` and every non-critical column `j.succ` is
`sortColumn col_{j+1} ∘ unrankPerm n (encodeControlBlock (blocks j)) ∘ ρ`. -/
theorem secondApproachHideBlocks_col_zero {n m : ℕ} {α : Type*} [LinearOrder α]
    (L : CoverList n (m + 1) α) (blocks : Fin m → List Bool) (ρ : Equiv.Perm (Fin n)) (i : Fin n) :
    secondApproachHideBlocks L blocks ρ i 0 = sortColumn (fun r : Fin n ↦ L r 0) (ρ i) := by
  unfold secondApproachHideBlocks
  rw [permuteRows_apply]
  exact (secondApproachLoop_spec L blocks m (le_refl m)).1 (ρ i)

/-- Entrywise characterization of every non-critical column `j.succ` of
`secondApproachHideBlocks`. -/
theorem secondApproachHideBlocks_col_succ {n m : ℕ} {α : Type*} [LinearOrder α]
    (L : CoverList n (m + 1) α) (blocks : Fin m → List Bool) (ρ : Equiv.Perm (Fin n))
    (j : Fin m) (i : Fin n) :
    secondApproachHideBlocks L blocks ρ i j.succ =
      sortColumn (fun r : Fin n ↦ L r j.succ)
        (unrankPerm n (encodeControlBlock (blocks j)) (ρ i)) := by
  unfold secondApproachHideBlocks
  rw [permuteRows_apply]
  exact (secondApproachLoop_spec L blocks m (le_refl m)).2.1 j j.isLt (ρ i)

/-- Distortion-free property of Second Approach hiding: every column of the stego-list is a
permutation of the corresponding column of `L`. -/
theorem secondApproachHideBlocks_col_perm {n m : ℕ} {α : Type*} [LinearOrder α]
    (L : CoverList n (m + 1) α) (blocks : Fin m → List Bool) (ρ : Equiv.Perm (Fin n))
    (k : Fin (m + 1)) :
    ∃ τ : Equiv.Perm (Fin n),
      (fun i : Fin n ↦ secondApproachHideBlocks L blocks ρ i k) = (fun r : Fin n ↦ L r k) ∘ τ := by
  refine Fin.cases ?_ ?_ k
  · refine ⟨Tuple.sort (fun r : Fin n ↦ L r 0) * ρ, ?_⟩
    funext i
    rw [secondApproachHideBlocks_col_zero, sortColumn_apply]
    rfl
  · intro j
    refine ⟨Tuple.sort (fun r : Fin n ↦ L r j.succ) *
        unrankPerm n (encodeControlBlock (blocks j)) * ρ, ?_⟩
    funext i
    rw [secondApproachHideBlocks_col_succ, sortColumn_apply]
    rfl

/-- Second Approach hiding preserves `HasDistinctColumns`. -/
theorem hasDistinctColumns_secondApproachHideBlocks {n m : ℕ} {α : Type*} [LinearOrder α]
    {L : CoverList n (m + 1) α} (hL : HasDistinctColumns L)
    (blocks : Fin m → List Bool) (ρ : Equiv.Perm (Fin n)) :
    HasDistinctColumns (secondApproachHideBlocks L blocks ρ) := by
  rw [hasDistinctColumns_iff]
  intro k
  obtain ⟨τ, hτ⟩ := secondApproachHideBlocks_col_perm L blocks ρ k
  rw [hτ]
  exact (hL.col_injective k).comp τ.injective

/-- Message-level Second Approach hiding preserves `HasDistinctColumns`. -/
theorem hasDistinctColumns_secondApproachHide {n m : ℕ} {α : Type*} [LinearOrder α]
    {L : CoverList n (m + 1) α} (hL : HasDistinctColumns L)
    (s : List Bool) (ρ : Equiv.Perm (Fin n)) :
    HasDistinctColumns (secondApproachHide L s ρ) :=
  hasDistinctColumns_secondApproachHideBlocks hL _ ρ

/-- Sorting rows of `secondApproachHideBlocks L blocks ρ` by critical column `0` cancels any
Step 7 or adversary row permutation `ρ`. -/
theorem sortRowsByCol_zero_secondApproachHideBlocks {n m : ℕ} {α : Type*} [LinearOrder α]
    {L : CoverList n (m + 1) α} (hL : HasDistinctColumns L)
    (blocks : Fin m → List Bool) (ρ : Equiv.Perm (Fin n)) :
    sortRowsByCol (secondApproachHideBlocks L blocks ρ) 0 =
      secondApproachHideBlocks L blocks 1 := by
  have hcol0 :
      (fun i : Fin n ↦ secondApproachHideBlocks L blocks ρ i 0) =
        sortColumn (fun r : Fin n ↦ L r 0) ∘ ρ := by
    funext i
    exact secondApproachHideBlocks_col_zero L blocks ρ i
  have hsort :
      Tuple.sort (fun i : Fin n ↦ secondApproachHideBlocks L blocks ρ i 0) = ρ⁻¹ := by
    rw [hcol0]
    exact tuple_sort_comp_perm_of_monotone_injective (sortColumn_monotone _)
      (sortColumn_injective (hL.col_injective 0)) ρ
  ext i k
  rw [sortRowsByCol_apply, hsort]
  refine Fin.cases ?_ ?_ k
  · rw [secondApproachHideBlocks_col_zero, secondApproachHideBlocks_col_zero]
    simp
  · intro j
    rw [secondApproachHideBlocks_col_succ, secondApproachHideBlocks_col_succ]
    simp

/-! ### Literal Recovery Step 3.5 (`main.tex:368-413`) and Universal Disproof -/

/-- Literal Step 3 backward loop (`main.tex:377-401`): iterates `k` from `m` down to `1`,
extracting the rank of column `k` and then executing Step 3.5 (`sortRowsByCol L k`).
Returns the list of extracted ranks in descending column order `[rank(col_m), ..., rank(col_1)]`. -/
def secondApproachRecoverLiteralLoop {n m : ℕ} {α : Type*} [LinearOrder α] (hn : 0 < n) :
    (k : ℕ) → k ≤ m → CoverList n (m + 1) α → List ℕ
  | 0, _, _ => []
  | k + 1, hk, L =>
    let colIdx : Fin (m + 1) := ⟨k + 1, by omega⟩
    let r := recoverColRank hn fun i : Fin n ↦ L i colIdx
    let Lnext := sortRowsByCol L colIdx
    r :: secondApproachRecoverLiteralLoop hn k (Nat.le_of_succ_le hk) Lnext

/-- Literal Second Approach Recovery Steps 2–3 (`main.tex:375-401`): first sorts rows by critical
column `0`, then runs `secondApproachRecoverLiteralLoop` descending from column `m` to column `1`,
and reverses the list to align with columns `1 .. m`. -/
def secondApproachRecoverLiteralRanks {n m : ℕ} {α : Type*} [LinearOrder α] (hn : 0 < n)
    (L : CoverList n (m + 1) α) : List ℕ :=
  (secondApproachRecoverLiteralLoop hn m (le_refl m) (sortRowsByCol L 0)).reverse

/-- Exact algebraic effect of literal Recovery Step 3.5 on the last two columns (`col_m` and
`col_{m-1}`): while the last column recovers `dec_{m-1}` correctly, Step 3.5 re-sorts all rows
by the permuted column `m`, transforming column `m - 1`'s permutation from `σ_{m-2}` into
`σ_{m-2} * σ_{m-1}⁻¹`. -/
theorem secondApproachRecoverLiteral_last_two_ranks {n m : ℕ} {α : Type*} [LinearOrder α]
    (hn : 2 ≤ n) (hm : 2 ≤ m) {L : CoverList n (m + 1) α} (hL : HasDistinctColumns L)
    (blocks : Fin m → List Bool) (hblocks : ∀ j : Fin m, (blocks j).length ≤ maxBlockBits n)
    (ρ : Equiv.Perm (Fin n)) :
    ∃ rest : List ℕ,
      secondApproachRecoverLiteralLoop (by omega) m (le_refl m)
          (sortRowsByCol (secondApproachHideBlocks L blocks ρ) 0) =
        encodeControlBlock (blocks ⟨m - 1, by omega⟩) ::
        rankPerm n
          (unrankPerm n (encodeControlBlock (blocks ⟨m - 2, by omega⟩)) *
            (unrankPerm n (encodeControlBlock (blocks ⟨m - 1, by omega⟩)))⁻¹) ::
        rest := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  rw [sortRowsByCol_zero_secondApproachHideBlocks hL blocks ρ]
  set L₁ := secondApproachHideBlocks L blocks 1
  set jLast : Fin (m' + 2) := ⟨m' + 1, by omega⟩
  set jPrev : Fin (m' + 2) := ⟨m', by omega⟩
  set σLast : Equiv.Perm (Fin n) := unrankPerm n (encodeControlBlock (blocks jLast))
  set σPrev : Equiv.Perm (Fin n) := unrankPerm n (encodeControlBlock (blocks jPrev))
  have hLastCol :
      (fun i : Fin n ↦ L₁ i jLast.succ) = sortColumn (fun r : Fin n ↦ L r jLast.succ) ∘ σLast := by
    funext i
    simpa [L₁, σLast] using secondApproachHideBlocks_col_succ L blocks 1 jLast i
  have hPrevCol :
      (fun i : Fin n ↦ L₁ i jPrev.succ) = sortColumn (fun r : Fin n ↦ L r jPrev.succ) ∘ σPrev := by
    funext i
    simpa [L₁, σPrev] using secondApproachHideBlocks_col_succ L blocks 1 jPrev i
  have hrLast :
      recoverColRank (by omega) (fun i : Fin n ↦ L₁ i jLast.succ) =
        encodeControlBlock (blocks jLast) := by
    rw [hLastCol,
      recoverColRank_comp_perm (by omega) (sortColumn_monotone _)
        (sortColumn_injective (hL.col_injective jLast.succ)) σLast,
      rankPerm_unrankPerm n _ (encodeControlBlock_lt_factorial hn (hblocks jLast))]
  have hsortLast :
      Tuple.sort (fun i : Fin n ↦ L₁ i jLast.succ) = σLast⁻¹ := by
    rw [hLastCol]
    exact tuple_sort_comp_perm_of_monotone_injective (sortColumn_monotone _)
      (sortColumn_injective (hL.col_injective jLast.succ)) σLast
  have hPrevAfterSort :
      (fun i : Fin n ↦ sortRowsByCol L₁ jLast.succ i jPrev.succ) =
        sortColumn (fun r : Fin n ↦ L r jPrev.succ) ∘ (σPrev * σLast⁻¹) := by
    funext i
    rw [sortRowsByCol_apply, hsortLast]
    have hi := congrFun hPrevCol (σLast⁻¹ i)
    simpa [Function.comp_apply, Equiv.Perm.mul_apply] using hi
  have hrPrev :
      recoverColRank (by omega) (fun i : Fin n ↦ sortRowsByCol L₁ jLast.succ i jPrev.succ) =
        rankPerm n (σPrev * σLast⁻¹) := by
    rw [hPrevAfterSort,
      recoverColRank_comp_perm (by omega) (sortColumn_monotone _)
        (sortColumn_injective (hL.col_injective jPrev.succ)) (σPrev * σLast⁻¹)]
  refine ⟨secondApproachRecoverLiteralLoop (by omega) m' (by omega)
    (sortRowsByCol (sortRowsByCol L₁ jLast.succ) jPrev.succ), ?_⟩
  simp only [secondApproachRecoverLiteralLoop]
  have hidx1 : (⟨m' + 1 + 1, by omega⟩ : Fin (m' + 2 + 1)) = jLast.succ := rfl
  have hidx2 : (⟨m' + 1, by omega⟩ : Fin (m' + 2 + 1)) = jPrev.succ := rfl
  rw [hidx1, hidx2, hrLast, hrPrev]
  rfl

/-- Universal disproof of literal Recovery Step 3.5 (`main.tex:377-401`): for EVERY `n ≥ 3`,
EVERY `m ≥ 2` (`m + 1 ≥ 3` columns total), EVERY distinct-column cover list `L`, EVERY valid
block tuple `blocks`, and EVERY row permutation `ρ`, the decimal ranks returned by literal
Second Approach Recovery with Step 3.5 NEVER equal the embedded ranks
`List.ofFn (fun j ↦ encodeControlBlock (blocks j))`. -/
theorem secondApproachRecoverLiteral_fails_universally {n m : ℕ} {α : Type*} [LinearOrder α]
    (hn : 3 ≤ n) (hm : 2 ≤ m) {L : CoverList n (m + 1) α} (hL : HasDistinctColumns L)
    (blocks : Fin m → List Bool) (hblocks : ∀ j : Fin m, (blocks j).length ≤ maxBlockBits n)
    (ρ : Equiv.Perm (Fin n)) :
    secondApproachRecoverLiteralRanks (by omega) (secondApproachHideBlocks L blocks ρ) ≠
      List.ofFn fun j : Fin m ↦ encodeControlBlock (blocks j) := by
  intro hEq
  obtain ⟨rest, hloop⟩ :=
    secondApproachRecoverLiteral_last_two_ranks (by omega) hm hL blocks hblocks ρ
  have hrev := congrArg List.reverse hEq
  unfold secondApproachRecoverLiteralRanks at hrev
  rw [List.reverse_reverse, hloop] at hrev
  have h1 := congrArg (fun l : List ℕ ↦ l[1]?) hrev
  have hrev1 :
      (List.ofFn fun j : Fin m ↦ encodeControlBlock (blocks j)).reverse[1]? =
        some (encodeControlBlock (blocks ⟨m - 2, by omega⟩)) := by
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
    simp only [List.length_ofFn, List.getElem_ofFn]
    congr 2
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at h1
  rw [hrev1] at h1
  have hrEq :
      rankPerm n
          (unrankPerm n (encodeControlBlock (blocks ⟨m - 2, by omega⟩)) *
            (unrankPerm n (encodeControlBlock (blocks ⟨m - 1, by omega⟩)))⁻¹) =
        encodeControlBlock (blocks ⟨m - 2, by omega⟩) := Option.some.inj h1
  have hpermEq :
      unrankPerm n (encodeControlBlock (blocks ⟨m - 2, by omega⟩)) *
        (unrankPerm n (encodeControlBlock (blocks ⟨m - 1, by omega⟩)))⁻¹ =
      unrankPerm n (encodeControlBlock (blocks ⟨m - 2, by omega⟩)) := by
    have := congrArg (unrankPerm n) hrEq
    simpa [unrankPerm_rankPerm] using this
  have h1' : unrankPerm n (encodeControlBlock (blocks ⟨m - 1, by omega⟩)) = 1 := by
    simpa using hpermEq
  exact unrankPerm_encodeControlBlock_ne_one hn (hblocks ⟨m - 1, by omega⟩) h1'

/-! ### Sharply Repaired Second Approach Recovery & Row-Permutation Invariance -/

/-- Sharply repaired Second Approach block recovery (`main.tex:368-413`, omitting the destructive
Step 3.5 row re-sort, fixing the Step 3.2 `T2[j]` typo to `T2[i]`, and collecting columns
`1 .. m`): first sorts rows ascending by critical column `0`, then extracts each non-critical
column's permutation rank and removes its leading control bit. -/
def secondApproachRecoverBlocks {n m : ℕ} {α : Type*} [LinearOrder α] (hn : 0 < n)
    (L : CoverList n (m + 1) α) : Fin m → List Bool :=
  let L₀ := sortRowsByCol L 0
  fun j ↦ decodeControlBlock (recoverColRank hn fun i : Fin n ↦ L₀ i j.succ)

/-- Sharply repaired Second Approach full message recovery: concatenates the `m` recovered
blocks from columns `1 .. m`. -/
def secondApproachRecover {n m : ℕ} {α : Type*} [LinearOrder α] (hn : 0 < n)
    (L : CoverList n (m + 1) α) : List Bool :=
  (List.ofFn (secondApproachRecoverBlocks hn L)).flatten

/-- Block-level round-trip correctness of the repaired Second Approach (`main.tex:297-420`),
holding for every `n ≥ 2`, every distinct-column cover list `L`, every valid block tuple, and
every Step 7 row permutation `ρ`. -/
theorem secondApproachRecoverBlocks_secondApproachHideBlocks {n m : ℕ} {α : Type*} [LinearOrder α]
    (hn : 2 ≤ n) {L : CoverList n (m + 1) α} (hL : HasDistinctColumns L)
    (blocks : Fin m → List Bool) (hblocks : ∀ j : Fin m, (blocks j).length ≤ maxBlockBits n)
    (ρ : Equiv.Perm (Fin n)) :
    secondApproachRecoverBlocks (by omega) (secondApproachHideBlocks L blocks ρ) = blocks := by
  funext j
  unfold secondApproachRecoverBlocks
  rw [sortRowsByCol_zero_secondApproachHideBlocks hL blocks ρ]
  have hcol :
      (fun i : Fin n ↦ secondApproachHideBlocks L blocks 1 i j.succ) =
        sortColumn (fun r : Fin n ↦ L r j.succ) ∘
          unrankPerm n (encodeControlBlock (blocks j)) := by
    funext i
    simpa using secondApproachHideBlocks_col_succ L blocks 1 j i
  rw [hcol,
    recoverColRank_comp_perm (by omega) (sortColumn_monotone _)
      (sortColumn_injective (hL.col_injective j.succ)) _,
    rankPerm_unrankPerm n _ (encodeControlBlock_lt_factorial hn (hblocks j)),
    decodeControlBlock_encodeControlBlock]

/-- Main round-trip correctness theorem for the repaired Second Approach: recovers `s` exactly
whenever `n ≥ 2`, `HasDistinctColumns L`, `s.length ≤ m * maxBlockBits n`, regardless of the
Step 7 row permutation `ρ`. -/
theorem secondApproachRecover_secondApproachHide {n m : ℕ} {α : Type*} [LinearOrder α]
    (hn : 2 ≤ n) {L : CoverList n (m + 1) α} (hL : HasDistinctColumns L)
    {s : List Bool} (hs : s.length ≤ m * maxBlockBits n) (ρ : Equiv.Perm (Fin n)) :
    secondApproachRecover (by omega) (secondApproachHide L s ρ) = s := by
  unfold secondApproachRecover secondApproachHide
  rw [secondApproachRecoverBlocks_secondApproachHideBlocks hn hL
      (splitMessageBlocks m (maxBlockBits n) s)
      (length_splitMessageBlocks_le m (maxBlockBits n) s) ρ,
    flatten_splitMessageBlocks hs]

/-- Remark 6.2.3 (`main.tex:419`): repaired Second Approach recovery is completely invariant
under ANY adversary row permutation `τ : Equiv.Perm (Fin n)` whenever the critical column `0`
has distinct entries. -/
theorem secondApproachRecover_permuteRows {n m : ℕ} {α : Type*} [LinearOrder α]
    (hn : 0 < n) {L : CoverList n (m + 1) α}
    (hcol0 : Function.Injective fun i : Fin n ↦ L i 0)
    (τ : Equiv.Perm (Fin n)) :
    secondApproachRecover hn (permuteRows τ L) = secondApproachRecover hn L := by
  unfold secondApproachRecover secondApproachRecoverBlocks
  dsimp only
  rw [sortRowsByCol_permuteRows_eq 0 hcol0 τ]

/-- Corollary of Remark 6.2.3 (`main.tex:419`): sorting the rows of a Second Approach stego-list
by ANY column `k` leaves the recovered secret message completely unchanged. -/
theorem secondApproachRecover_sortRowsByCol {n m : ℕ} {α : Type*} [LinearOrder α]
    (hn : 0 < n) {L : CoverList n (m + 1) α}
    (hcol0 : Function.Injective fun i : Fin n ↦ L i 0)
    (k : Fin (m + 1)) :
    secondApproachRecover hn (sortRowsByCol L k) = secondApproachRecover hn L := by
  rw [sortRowsByCol_eq_permuteRows]
  exact secondApproachRecover_permuteRows hn hcol0 _

/-! ### Experiment 1 Second Approach & Table 11 Verification (`main.tex:528-536, 723-744`) -/

/-- The 4 blocks of length `14` used in Experiment 1 Second Approach (`main.tex:532`, before
prepending the MSB control bit `1`). -/
@[expose]
def exp1SecondApproachBlocks : Fin 4 → List Bool
  | ⟨0, _⟩ => [false, true, false, false, false, false, true, false, false, true, false, false,
               true, true]
  | ⟨1, _⟩ => [true, true, false, true, false, false, true, true, true, false, false, true,
               false, false]
  | ⟨2, _⟩ => [true, false, true, false, false, true, false, false, true, true, true, true,
               false, true]
  | ⟨3, _⟩ => [false, true, false, true, false, true, false, true, true, true, false, false,
               true, false]

/-- The numeric columns of Table 11 (`tab:2ndApproach`, `main.tex:723-744`), with critical
column `0` indexed `0..7` in alphabetical order of `Names`. -/
def exp1Table11 : CoverList 8 5 ℕ :=
  Matrix.of fun i j ↦
    match j.val with
    | 0 => i.val
    | 1 => #[150000, 35000, 180000, 450000, 50000, 200000, 45000, 70000][i.val]!
    | 2 => #[15000, 150000, 80000, 100000, 5000, 20000, 25000, 35000][i.val]!
    | 3 => #[20000, 25000, 30000, 200000, 10000, 5000, 50000, 40000][i.val]!
    | _ => #[100000, 30000, 80000, 10000, 70000, 5000, 60000, 15000][i.val]!

/-- Verification of Experiment 1 Second Approach (`main.tex:532-533, 723-744`): the four blocks
partition `exp1SecretBits` and encode to `[20627, 29924, 26941, 21874]`. Moreover, running the
paper's literal Step 3.5 recovery loop on Table 11 (`tab:2ndApproach`) recovers `21874` for
column 4 (`March`) but corrupted ranks `33354 ≠ 26941`, `13358 ≠ 29924`, and `23128 ≠ 20627`
for columns 3, 2, 1. -/
theorem secondApproach_exp1_blocks_verification :
    (List.ofFn exp1SecondApproachBlocks).flatten = exp1SecretBits ∧
    encodeControlBlock (exp1SecondApproachBlocks ⟨0, by omega⟩) = 20627 ∧
    encodeControlBlock (exp1SecondApproachBlocks ⟨1, by omega⟩) = 29924 ∧
    encodeControlBlock (exp1SecondApproachBlocks ⟨2, by omega⟩) = 26941 ∧
    encodeControlBlock (exp1SecondApproachBlocks ⟨3, by omega⟩) = 21874 := by
  decide

private theorem rank_and_sort_of_sorted_perm {n r : ℕ} (hn : 0 < n) (hr : r < Nat.factorial n)
    (col sorted : Fin n → ℕ)
    (hstrict : StrictMono sorted) (hEq : col = sorted ∘ unrankPerm n r) :
    recoverColRank hn col = r ∧ Tuple.sort col = (unrankPerm n r)⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [hEq, recoverColRank_comp_perm hn hstrict.monotone hstrict.injective _,
      rankPerm_unrankPerm n r hr]
  · rw [hEq]
    exact tuple_sort_comp_perm_of_monotone_injective hstrict.monotone hstrict.injective _

private theorem strictMono_fin8_of_step {f : Fin 8 → ℕ}
    (h : ∀ i : Fin 7, f i.castSucc < f i.succ) : StrictMono f :=
  Fin.strictMono_iff_lt_succ.mpr h

/-- Concrete verification that literal Step 3.5 recovery fails on the paper's own Table 11
(`tab:2ndApproach`, `main.tex:723-744`), returning `[23128, 13358, 33354, 21874]` rather than
`[20627, 29924, 26941, 21874]`. -/
theorem secondApproach_exp1_table11_literal_recovery_fails :
    secondApproachRecoverLiteralRanks (by omega) exp1Table11 =
      [23128, 13358, 33354, 21874] ∧
    secondApproachRecoverLiteralRanks (by omega) exp1Table11 ≠
      [20627, 29924, 26941, 21874] := by
  have hcol0_mono : Monotone (fun i : Fin 8 ↦ exp1Table11 i 0) := fun _ _ hab ↦ hab
  have hsort0 : sortRowsByCol exp1Table11 0 = exp1Table11 := by
    ext i k
    rw [sortRowsByCol_apply, Tuple.sort_eq_refl_iff_monotone.mpr hcol0_mono]
    rfl
  obtain ⟨hrank4, hcol4_sort⟩ :=
    rank_and_sort_of_sorted_perm (by omega) (by decide : 21874 < Nat.factorial 8)
      (fun i : Fin 8 ↦ exp1Table11 i ⟨4, by omega⟩)
      (fun i : Fin 8 ↦ #[5000, 10000, 15000, 30000, 60000, 70000, 80000, 100000][i.val]!)
      (strictMono_fin8_of_step (by decide))
      (funext fun i ↦ by fin_cases i <;> decide)
  set L3 := sortRowsByCol exp1Table11 ⟨4, by omega⟩
  have hL3 : ∀ i k, L3 i k = exp1Table11 ((unrankPerm 8 21874)⁻¹ i) k := fun i k ↦ by
    change sortRowsByCol exp1Table11 ⟨4, by omega⟩ i k = _
    rw [sortRowsByCol_apply, hcol4_sort]
  obtain ⟨hrank3, hcol3_sort⟩ :=
    rank_and_sort_of_sorted_perm (by omega) (by decide : 33354 < Nat.factorial 8)
      (fun i : Fin 8 ↦ L3 i ⟨3, by omega⟩)
      (fun i : Fin 8 ↦ #[5000, 10000, 20000, 25000, 30000, 40000, 50000, 200000][i.val]!)
      (strictMono_fin8_of_step (by decide))
      (funext fun i ↦ by rw [hL3]; fin_cases i <;> decide)
  set L2 := sortRowsByCol L3 ⟨3, by omega⟩
  have hL2 : ∀ i k, L2 i k = L3 ((unrankPerm 8 33354)⁻¹ i) k := fun i k ↦ by
    change sortRowsByCol L3 ⟨3, by omega⟩ i k = _
    rw [sortRowsByCol_apply, hcol3_sort]
  obtain ⟨hrank2, hcol2_sort⟩ :=
    rank_and_sort_of_sorted_perm (by omega) (by decide : 13358 < Nat.factorial 8)
      (fun i : Fin 8 ↦ L2 i ⟨2, by omega⟩)
      (fun i : Fin 8 ↦ #[5000, 15000, 20000, 25000, 35000, 80000, 100000, 150000][i.val]!)
      (strictMono_fin8_of_step (by decide))
      (funext fun i ↦ by rw [hL2, hL3]; fin_cases i <;> decide)
  set L1 := sortRowsByCol L2 ⟨2, by omega⟩
  have hL1 : ∀ i k, L1 i k = L2 ((unrankPerm 8 13358)⁻¹ i) k := fun i k ↦ by
    change sortRowsByCol L2 ⟨2, by omega⟩ i k = _
    rw [sortRowsByCol_apply, hcol2_sort]
  obtain ⟨hrank1, _⟩ :=
    rank_and_sort_of_sorted_perm (by omega) (by decide : 23128 < Nat.factorial 8)
      (fun i : Fin 8 ↦ L1 i ⟨1, by omega⟩)
      (fun i : Fin 8 ↦ #[35000, 45000, 50000, 70000, 150000, 180000, 200000, 450000][i.val]!)
      (strictMono_fin8_of_step (by decide))
      (funext fun i ↦ by rw [hL1, hL2, hL3]; fin_cases i <;> decide)
  have hfull : secondApproachRecoverLiteralRanks (by omega) exp1Table11 =
      [23128, 13358, 33354, 21874] := by
    unfold secondApproachRecoverLiteralRanks
    rw [hsort0]
    simp only [secondApproachRecoverLiteralLoop]
    change ([recoverColRank (by omega) (fun i : Fin 8 ↦ exp1Table11 i ⟨4, by omega⟩),
             recoverColRank (by omega) (fun i : Fin 8 ↦ L3 i ⟨3, by omega⟩),
             recoverColRank (by omega) (fun i : Fin 8 ↦ L2 i ⟨2, by omega⟩),
             recoverColRank (by omega) (fun i : Fin 8 ↦ L1 i ⟨1, by omega⟩)]).reverse = _
    rw [hrank4, hrank3, hrank2, hrank1]
    rfl
  exact ⟨hfull, by rw [hfull]; decide⟩

end Papers.arxiv_1703_02451
