/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import «Papers».arxiv_1711_03463.Mismatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A: Complete $\mathrm{SO}(13)$ ($B_6$) and $\mathrm{Sp}(12)$ ($C_6$) Table

This module formalizes Appendix A of Chuanzhong Li and Bao Shou, *Rigid Surface Operator and Symbol
Invariant of Partitions* (`arXiv:1711.03463v3`), providing a complete, machine-checked verification
of all **24** rigid semisimple surface operators in $\mathrm{SO}(13)$ ($B_6$) and all **20**
unordered rigid semisimple surface operators in $\mathrm{Sp}(12)$ ($C_6$):

- Every row `1`–`24` of Appendix A is constructed as a genuine `RigidSurfaceOpB 6` (and, for the
  20 matched rows, a genuine `RigidSurfaceOpC 6`) via `mkRigidOpBOfMem` / `mkRigidOpCOfMem`.
- Exact dimension verification (`RigidSurfaceOpB.dim` / `RigidSurfaceOpC.dim`) matching the fourth
  column of Appendix A for every single entry (`0, 12, 20, 30, 30, 32, 36, 36, 36, 40, 40, 42, 44,
  44, 44, 48, 48, 50, 50, 52, 54, 54, 56, 60`).
- Exact normalized symbol verification (`ClassicalSymbol.normalize`) matching the fifth column of
  Appendix A for every single entry, and symbol equivalence `opB.symbol.Equiv opC.symbol` on all
  20 matched pairs.
- Complete table exhaustion (`appendix_B6_complete` and `appendix_C6_complete`): the 24 listed
  $B_6$ operators are pairwise distinct and exhaust `RigidSurfaceOpB 6`, and the 20 listed $C_6$
  operators are pairwise inequivalent under `UnorderedEquiv` and exhaust `RigidSurfaceOpC 6` up to
  factor swap.
- Complete mismatch classification at rank 6 (`appendix_rank6_mismatch_classification`):
  - **Type II mismatch** (rows 18 & 19): normalized symbol `⟨[1, 1, 1], [1, 2]⟩` is realized by
    exactly two rigid $B_6$ operators (`([5], [6, 2])` and `([5, 2], [6])`) and exactly one
    unordered rigid $C_6$ operator (`([4], [5, 3])`).
  - **Type I mismatch** (rows 20, 23, 24): the three rigid $B_6$ operators `([5, 4], [4])`
    (dim `52`, symbol `⟨[1, 1], [2, 2]⟩`), `([5], [4, 3, 1])` (dim `56`, symbol
    `⟨[2, 2], [1, 1]⟩`), and `([3, 2], [4, 3, 1])` (dim `60`, symbol `⟨[2, 2], [2]⟩`) have
    **zero** rigid $C_6$ surface operators with equivalent symbol.
- Scope note: Appendix A also displays an external Kazhdan–Lusztig `Fingerprint` column (undefined
  in `arXiv:1711.03463v3`) and a `[ShO06]` `Type` label column; those two metadata columns are not
  modeled in `AppendixRow`.

## Main declarations

- `Papers.arxiv_1711_03463.AppendixRow`, `Papers.arxiv_1711_03463.appendixRows`
- `Papers.arxiv_1711_03463.mkRigidOpBOfMem`, `Papers.arxiv_1711_03463.mkRigidOpCOfMem`
- `Papers.arxiv_1711_03463.appendix_all_entries_verified`
- `Papers.arxiv_1711_03463.appendix_B6_complete`, `Papers.arxiv_1711_03463.appendix_C6_complete`
- `Papers.arxiv_1711_03463.appendix_rank6_mismatch_classification`

## Source correspondence

- `arXiv:1711.03463v3` (`Rigid_surface_operators_and_Symbol_Invariant_of_Partitions.tex`):
  - Appendix A (rows 1–24, L1390–1767: partition pairs, dimensions, symbols, completeness, and
    Type I/II mismatches) ↔ `appendixRows`, `appendix_all_entries_verified`,
    `appendix_B6_complete`, `appendix_C6_complete`, `appendix_rank6_mismatch_classification`
-/

public section

open Nat.Partition

namespace Papers.arxiv_1711_03463

/-! ### 1. Generic verified constructors for rank-6 rigid surface operators -/

/-- Exact rational dimension of a $B_n$ conjugate-row pair `(rB, rD)` computed directly from
conjugate rows (matching `RigidSurfaceOpB.dim`). -/
@[expose] def dimRowsB (n : ℕ) (rB rD : List ℕ) : ℕ :=
  2 * n * n + n - ((rB.map fun s ↦ s * s).sum + (rD.map fun s ↦ s * s).sum -
    oddPartCountRows rB - oddPartCountRows rD) / 2

/-- Exact rational dimension of a $C_n$ conjugate-row pair `(r₁, r₂)` computed directly from
conjugate rows (matching `RigidSurfaceOpC.dim`). -/
@[expose] def dimRowsC (n : ℕ) (r₁ r₂ : List ℕ) : ℕ :=
  2 * n * n + n - ((r₁.map fun s ↦ s * s).sum + (r₂.map fun s ↦ s * s).sum +
    oddPartCountRows r₁ + oddPartCountRows r₂) / 2

/-- Exact rational equality relating `RigidSurfaceOpB.dim` to `dimRowsB` whenever the evenness
and nonnegativity side conditions hold (checked by `decide` on finite rows). -/
theorem rigidSurfaceOpB_dim_eq_dimRowsB {n : ℕ} (op : RigidSurfaceOpB n)
    (heven : ((conjRows op.fst).map (fun s ↦ s * s)).sum +
        ((conjRows op.snd).map (fun s ↦ s * s)).sum -
        oddPartCountRows (conjRows op.fst) - oddPartCountRows (conjRows op.snd) =
      2 * ((((conjRows op.fst).map (fun s ↦ s * s)).sum +
        ((conjRows op.snd).map (fun s ↦ s * s)).sum -
        oddPartCountRows (conjRows op.fst) - oddPartCountRows (conjRows op.snd)) / 2))
    (hle1 : oddPartCountRows (conjRows op.fst) + oddPartCountRows (conjRows op.snd) ≤
      ((conjRows op.fst).map (fun s ↦ s * s)).sum +
        ((conjRows op.snd).map (fun s ↦ s * s)).sum)
    (hle2 : (((conjRows op.fst).map (fun s ↦ s * s)).sum +
        ((conjRows op.snd).map (fun s ↦ s * s)).sum -
        oddPartCountRows (conjRows op.fst) - oddPartCountRows (conjRows op.snd)) / 2 ≤
      2 * n * n + n) :
    op.dim = (dimRowsB n (conjRows op.fst) (conjRows op.snd) : ℚ) := by
  set sq1 := ((conjRows op.fst).map fun s ↦ s * s).sum
  set sq2 := ((conjRows op.snd).map fun s ↦ s * s).sum
  set od1 := oddPartCountRows (conjRows op.fst)
  set od2 := oddPartCountRows (conjRows op.snd)
  set num := sq1 + sq2 - od1 - od2
  rw [RigidSurfaceOpB.dim_def, sumSqConjRows_def, sumSqConjRows_def,
    oddPartCount_eq_oddPartCountRows, oddPartCount_eq_oddPartCountRows, dimRowsB]
  change (2 * (n : ℚ) ^ 2 + (n : ℚ) - (sq1 : ℚ) / 2 - (sq2 : ℚ) / 2 +
      (od1 : ℚ) / 2 + (od2 : ℚ) / 2) = ((2 * n * n + n - num / 2 : ℕ) : ℚ)
  rw [Nat.cast_sub hle2]
  have hcast_num : (num : ℚ) = (sq1 : ℚ) + (sq2 : ℚ) - (od1 : ℚ) - (od2 : ℚ) := by
    have hsub1 : (sq1 + sq2 - od1 - od2 : ℕ) + (od1 + od2) = sq1 + sq2 := by omega
    have hq : ((num + (od1 + od2) : ℕ) : ℚ) = ((sq1 + sq2 : ℕ) : ℚ) := congrArg Nat.cast hsub1
    push_cast at hq
    linarith
  have hcast_half : ((num / 2 : ℕ) : ℚ) = (num : ℚ) / 2 := by
    have hq : (num : ℚ) = ((2 * (num / 2) : ℕ) : ℚ) := congrArg Nat.cast heven
    push_cast at hq
    linarith
  push_cast
  linarith

/-- Exact rational equality relating `RigidSurfaceOpC.dim` to `dimRowsC`. -/
theorem rigidSurfaceOpC_dim_eq_dimRowsC {n : ℕ} (op : RigidSurfaceOpC n)
    (heven : ((conjRows op.fst).map (fun s ↦ s * s)).sum +
        ((conjRows op.snd).map (fun s ↦ s * s)).sum +
        oddPartCountRows (conjRows op.fst) + oddPartCountRows (conjRows op.snd) =
      2 * ((((conjRows op.fst).map (fun s ↦ s * s)).sum +
        ((conjRows op.snd).map (fun s ↦ s * s)).sum +
        oddPartCountRows (conjRows op.fst) + oddPartCountRows (conjRows op.snd)) / 2))
    (hle : (((conjRows op.fst).map (fun s ↦ s * s)).sum +
        ((conjRows op.snd).map (fun s ↦ s * s)).sum +
        oddPartCountRows (conjRows op.fst) + oddPartCountRows (conjRows op.snd)) / 2 ≤
      2 * n * n + n) :
    op.dim = (dimRowsC n (conjRows op.fst) (conjRows op.snd) : ℚ) := by
  set sq1 := ((conjRows op.fst).map fun s ↦ s * s).sum
  set sq2 := ((conjRows op.snd).map fun s ↦ s * s).sum
  set od1 := oddPartCountRows (conjRows op.fst)
  set od2 := oddPartCountRows (conjRows op.snd)
  set num := sq1 + sq2 + od1 + od2
  rw [RigidSurfaceOpC.dim_def, sumSqConjRows_def, sumSqConjRows_def,
    oddPartCount_eq_oddPartCountRows, oddPartCount_eq_oddPartCountRows, dimRowsC]
  change (2 * (n : ℚ) ^ 2 + (n : ℚ) - (sq1 : ℚ) / 2 - (sq2 : ℚ) / 2 -
      (od1 : ℚ) / 2 - (od2 : ℚ) / 2) = ((2 * n * n + n - num / 2 : ℕ) : ℚ)
  rw [Nat.cast_sub hle]
  have hcast_half : ((num / 2 : ℕ) : ℚ) = (num : ℚ) / 2 := by
    have hq : (num : ℚ) = ((2 * (num / 2) : ℕ) : ℚ) := congrArg Nat.cast heven
    push_cast at hq
    linarith
  have hcast_num : (num : ℚ) = (sq1 : ℚ) + (sq2 : ℚ) + (od1 : ℚ) + (od2 : ℚ) := by
    dsimp only [num]; push_cast; ring
  push_cast
  linarith

/-- Builds a genuine `RigidSurfaceOpB n` from any pair `(rB, rD) ∈ enumRigidOpBRows n`, preserving
its exact conjugate rows. -/
@[expose] def mkRigidOpBOfMem {n : ℕ} (rB rD : List ℕ) (h : (rB, rD) ∈ enumRigidOpBRows n) :
    RigidSurfaceOpB n :=
  have hspec := mem_enumRigidOpBRows_iff.mp h
  let k := rB.sum / 2
  have hk_eq : ∃ k' ≤ n, rB.sum = 2 * k' + 1 ∧ rD.sum = 2 * (n - k') ∧
      IsRigidRowsB rB ∧ IsRigidRowsD rD := hspec
  have hsumB : rB.sum = 2 * k + 1 := by
    obtain ⟨k', _, h1, _, _, _⟩ := hk_eq; omega
  have hle : k ≤ n := by
    obtain ⟨k', hle', h1, _, _, _⟩ := hk_eq; omega
  have hsumD : rD.sum = 2 * (n - k) := by
    obtain ⟨k', _, h1, h2, _, _⟩ := hk_eq; omega
  have hrB : IsRigidRowsB rB := by obtain ⟨_, _, _, _, h, _⟩ := hk_eq; exact h
  have hrD : IsRigidRowsD rD := by obtain ⟨_, _, _, _, _, h⟩ := hk_eq; exact h
  { k := k
    hk := hle
    fst := ofConjRows rB hsumB
    snd := ofConjRows rD hsumD
    fst_rigid := isRigidTypeB_ofConjRows _ hrB.1 hsumB hrB.2.1 hrB.2.2.1 hrB.2.2.2.1 hrB.2.2.2.2
    snd_rigid := isRigidTypeD_ofConjRows _ hrD.1 hsumD hrD.2.1 hrD.2.2.1 hrD.2.2.2.1 hrD.2.2.2.2 }

theorem mkRigidOpBOfMem_conjRows {n : ℕ} (rB rD : List ℕ) (h : (rB, rD) ∈ enumRigidOpBRows n) :
    conjRows (mkRigidOpBOfMem rB rD h).fst = rB ∧
      conjRows (mkRigidOpBOfMem rB rD h).snd = rD := by
  obtain ⟨_, _, _, _, hrB, hrD⟩ := mem_enumRigidOpBRows_iff.mp h
  exact ⟨conjRows_ofConjRows_of_pos _ hrB.1 (sortedGE_of_isChain_gt hrB.2.1) _,
    conjRows_ofConjRows_of_pos _ hrD.1 (sortedGE_of_isChain_gt hrD.2.1) _⟩

/-- Builds a genuine `RigidSurfaceOpC n` from any pair `(r₁, r₂) ∈ enumRigidOpCRows n`, preserving
its exact conjugate rows. -/
@[expose] def mkRigidOpCOfMem {n : ℕ} (r₁ r₂ : List ℕ) (h : (r₁, r₂) ∈ enumRigidOpCRows n) :
    RigidSurfaceOpC n :=
  have hk_eq : ∃ k' ≤ n, r₁.sum = 2 * k' ∧ r₂.sum = 2 * (n - k') ∧
      IsRigidRowsC r₁ ∧ IsRigidRowsC r₂ := (mem_enumRigidOpCRows_iff.mp h).1
  let k := r₁.sum / 2
  have hsum1 : r₁.sum = 2 * k := by obtain ⟨k', _, h1, _, _, _⟩ := hk_eq; omega
  have hle : k ≤ n := by obtain ⟨k', hle', h1, _, _, _⟩ := hk_eq; omega
  have hsum2 : r₂.sum = 2 * (n - k) := by obtain ⟨k', _, h1, h2, _, _⟩ := hk_eq; omega
  have hr1 : IsRigidRowsC r₁ := by obtain ⟨_, _, _, _, h, _⟩ := hk_eq; exact h
  have hr2 : IsRigidRowsC r₂ := by obtain ⟨_, _, _, _, _, h⟩ := hk_eq; exact h
  { k := k
    hk := hle
    fst := ofConjRows r₁ hsum1
    snd := ofConjRows r₂ hsum2
    fst_rigid := isRigidTypeC_ofConjRows _ hr1.1 hsum1 hr1.2.1 hr1.2.2.1 hr1.2.2.2
    snd_rigid := isRigidTypeC_ofConjRows _ hr2.1 hsum2 hr2.2.1 hr2.2.2.1 hr2.2.2.2 }

theorem mkRigidOpCOfMem_conjRows {n : ℕ} (r₁ r₂ : List ℕ) (h : (r₁, r₂) ∈ enumRigidOpCRows n) :
    conjRows (mkRigidOpCOfMem r₁ r₂ h).fst = r₁ ∧
      conjRows (mkRigidOpCOfMem r₁ r₂ h).snd = r₂ := by
  obtain ⟨⟨_, _, _, _, hr1, hr2⟩, _⟩ := mem_enumRigidOpCRows_iff.mp h
  exact ⟨conjRows_ofConjRows_of_pos _ hr1.1 (sortedGE_of_isChain_gt hr1.2.1) _,
    conjRows_ofConjRows_of_pos _ hr2.1 (sortedGE_of_isChain_gt hr2.2.1) _⟩

/-! ### 2. All 24 rank-6 entries ($\mathrm{SO}(13)$ and $\mathrm{Sp}(12)$) -/

/-- One row of the rank-6 ($\mathrm{SO}(13)$ / $\mathrm{Sp}(12)$) classification table:
row index `1..24`, conjugate-row pair `rowsB` of the $B_6$ operator, optional canonical
conjugate-row pair `rowsC` of the matched $C_6$ operator (`none` on unmatched rows),
expected integer dimension `expectedDim`, and expected normalized symbol `(top, bot)`. -/
structure AppendixRow where
  /-- Row index `1..24` in the rank-6 classification table. -/
  num : ℕ
  /-- Conjugate rows `(rB, rD)` of the $\mathrm{SO}(13)$ ($B_6$) rigid surface operator. -/
  rowsB : List ℕ × List ℕ
  /-- Canonical conjugate rows `(r₁, r₂)` (with `listNatLE r₁ r₂`) of the matched
  $\mathrm{Sp}(12)$ ($C_6$) rigid surface operator, or `none` if unmatched. -/
  rowsC : Option (List ℕ × List ℕ)
  /-- Complex dimension of the rigid surface operator. -/
  expectedDim : ℕ
  /-- Normalized symbol `(top, bot)` of the rigid surface operator. -/
  expectedSym : List ℕ × List ℕ
deriving DecidableEq, Repr

/-- Classification list of all 24 $\mathrm{SO}(13)$ ($B_6$) and 20 matched $\mathrm{Sp}(12)$
($C_6$) rigid semisimple surface operators. Every $C_6$ pair is ordered canonically under
`listNatLE` (unordered factor swap preserves rigidity, dimension, and symbol). -/
@[expose] def appendixRows : List AppendixRow :=
  [ -- Row 1 (CB): C = (1^12; ∅), B = (1^13; ∅), dim 0
    ⟨1, ([13], []), some ([], [12]), 0, ([], [1, 1, 1, 1, 1, 1])⟩,
    -- Row 2 (CB): C = (2 1^10; ∅), B = (1; 1^12), dim 12
    ⟨2, ([1], [12]), some ([], [11, 1]), 12, ([1, 1, 1, 1, 1, 1], [])⟩,
    -- Row 3 (CB): C = (1^10; 1^2), B = (2^2 1^9; ∅), dim 20
    ⟨3, ([11, 2], []), some ([2], [10]), 20, ([], [1, 1, 1, 1, 2])⟩,
    -- Row 4 (CB): C = (2^3 1^6; ∅), B = (1; 2^2 1^8), dim 30
    ⟨4, ([1], [10, 2]), some ([], [9, 3]), 30, ([1, 1, 1, 1, 1], [1])⟩,
    -- Row 5 (CB_eo): C = (2 1^8; 1^2), B = (1^3; 1^10), dim 30
    ⟨5, ([3], [10]), some ([2], [9, 1]), 30, ([1, 1, 1, 1, 1], [1])⟩,
    -- Row 6 (CB): C = (1^8; 1^4), B = (2^4 1^5; ∅), dim 32
    ⟨6, ([9, 4], []), some ([4], [8]), 32, ([], [1, 1, 2, 2])⟩,
    -- Row 7 (CB): C = (2^4 1^4; ∅), B = (3 2^2 1^6; ∅), dim 36
    ⟨7, ([9, 3, 1], []), some ([], [8, 4]), 36, ([1, 1], [1, 1, 1, 1])⟩,
    -- Row 8 (CB_eo): C = (1^8; 2 1^2), B = (1^9; 1^4), dim 36
    ⟨8, ([9], [4]), some ([3, 1], [8]), 36, ([1, 1], [1, 1, 1, 1])⟩,
    -- Row 9 (CB): C = (1^6; 1^6), B = (2^6 1; ∅), dim 36
    ⟨9, ([7, 6], []), some ([6], [6]), 36, ([], [2, 2, 2])⟩,
    -- Row 10 (CB): C = (2^5 1^2; ∅), B = (1; 2^4 1^4), dim 40
    ⟨10, ([1], [8, 4]), some ([], [7, 5]), 40, ([1, 1, 1, 1], [1, 1])⟩,
    -- Row 11 (CB_eo): C = (2 1^6; 1^4), B = (1^5; 1^8), dim 40
    ⟨11, ([5], [8]), some ([4], [7, 1]), 40, ([1, 1, 1, 1], [1, 1])⟩,
    -- Row 12 (CB_eo): C = (1^6; 2 1^4), B = (1^7; 1^6), dim 42
    ⟨12, ([7], [6]), some ([5, 1], [6]), 42, ([1, 1, 1], [1, 1, 1])⟩,
    -- Row 13 (CB): C = (3^2 2 1^4; ∅), B = (1^3; 2^2 1^6), dim 44
    ⟨13, ([3], [8, 2]), some ([], [7, 3, 2]), 44, ([1, 1, 1, 1], [2])⟩,
    -- Row 14 (N1): C = (2^3 1^4; 1^2), B = (2^2 1; 1^8), dim 44
    ⟨14, ([3, 2], [8]), some ([2], [7, 3]), 44, ([1, 1, 1, 1], [2])⟩,
    -- Row 15 (CB): C = (2 1^6; 2 1^2), B = (1; 3 2^2 1^5), dim 44
    ⟨15, ([1], [8, 3, 1]), some ([3, 1], [7, 1]), 44, ([1, 1, 2, 2], [])⟩,
    -- Row 16 (N2): C = (2^4 1^2; 1^2), B = (2^2 1^5; 1^4), dim 48
    ⟨16, ([7, 2], [4]), some ([2], [6, 4]), 48, ([1, 1], [1, 1, 2])⟩,
    -- Row 17 (CB): C = (2 1^4; 2 1^4), B = (1; 3 2^4 1), dim 48
    ⟨17, ([1], [6, 5, 1]), some ([5, 1], [5, 1]), 48, ([2, 2, 2], [])⟩,
    -- Row 18 (CB_eo, Type II): C = (2^3 1^2; 1^4), B = (1^5; 2^2 1^4), dim 50
    ⟨18, ([5], [6, 2]), some ([4], [5, 3]), 50, ([1, 1, 1], [1, 2])⟩,
    -- Row 19 (-, Type II): C = -, B = (2^2 1^3; 1^6), dim 50
    ⟨19, ([5, 2], [6]), none, 50, ([1, 1, 1], [1, 2])⟩,
    -- Row 20 (-, Type I): C = -, B = (2^4 1; 1^4), dim 52
    ⟨20, ([5, 4], [4]), none, 52, ([1, 1], [2, 2])⟩,
    -- Row 21 (N3): C = (2^3 1^2; 2 1^2), B = (1^3; 3 2^2 1^3), dim 54
    ⟨21, ([3], [6, 3, 1]), some ([3, 1], [5, 3]), 54, ([1, 2, 2], [1])⟩,
    -- Row 22* (CB): C = (3^2 2 1^2; 1^2), B = (2^2 1; 2^2 1^4), dim 54
    ⟨22, ([3, 2], [6, 2]), some ([2], [5, 3, 2]), 54, ([1, 1, 1], [3])⟩,
    -- Row 23 (-, Type I): C = -, B = (1^5; 3 2^2 1), dim 56
    ⟨23, ([5], [4, 3, 1]), none, 56, ([2, 2], [1, 1])⟩,
    -- Row 24 (-, Type I): C = -, B = (2^2 1; 3 2^2 1), dim 60
    ⟨24, ([3, 2], [4, 3, 1]), none, 60, ([2, 2], [2])⟩ ]

private def checkRowB (row : AppendixRow) : Bool :=
  let (rB, rD) := row.rowsB
  let sq := (rB.map fun s ↦ s * s).sum + (rD.map fun s ↦ s * s).sum
  let od1 := oddPartCountRows rB
  let od2 := oddPartCountRows rD
  (row.rowsB ∈ enumRigidOpBRows 6) &&
  (normSymbolPairB row.rowsB == row.expectedSym) &&
  (dimRowsB 6 rB rD == row.expectedDim) &&
  (sq - od1 - od2 == 2 * ((sq - od1 - od2) / 2)) &&
  (od1 + od2 ≤ sq) &&
  ((sq - od1 - od2) / 2 ≤ 2 * 6 * 6 + 6)

private def checkRowC (row : AppendixRow) : Bool :=
  match row.rowsC with
  | none => true
  | some (r₁, r₂) =>
    let sq := (r₁.map fun s ↦ s * s).sum + (r₂.map fun s ↦ s * s).sum
    let od1 := oddPartCountRows r₁
    let od2 := oddPartCountRows r₂
    ((r₁, r₂) ∈ enumRigidOpCRows 6) &&
    (normSymbolPairC (r₁, r₂) == row.expectedSym) &&
    (dimRowsC 6 r₁ r₂ == row.expectedDim) &&
    (sq + od1 + od2 == 2 * ((sq + od1 + od2) / 2)) &&
    ((sq + od1 + od2) / 2 ≤ 2 * 6 * 6 + 6)

private lemma appendixRows_check_all :
    appendixRows.all (fun row ↦ checkRowB row && checkRowC row) = true := by
  decide

/-- Entry-by-entry verification of all 24 rank-6 rows in `appendixRows`:
1. Every row yields a genuine rigid $\mathrm{SO}(13)$ ($B_6$) surface operator `opB` with those
   exact conjugate rows, exact rational dimension `row.expectedDim`, and exact normalized symbol
   `⟨row.expectedSym.1, row.expectedSym.2⟩`.
2. Whenever `row.rowsC = some pC` (all 20 matched rows), there exists a genuine rigid
   $\mathrm{Sp}(12)$ ($C_6$) surface operator `opC` with those exact conjugate rows, exact rational
   dimension `row.expectedDim`, exact normalized symbol `⟨row.expectedSym.1, row.expectedSym.2⟩`,
   and symbol equivalence `opB.symbol.Equiv opC.symbol`. -/
theorem appendix_all_entries_verified (row : AppendixRow) (hrow : row ∈ appendixRows) :
    ∃ opB : RigidSurfaceOpB 6,
      (conjRows opB.fst, conjRows opB.snd) = row.rowsB ∧
      opB.dim = (row.expectedDim : ℚ) ∧
      opB.symbol.normalize = ⟨row.expectedSym.1, row.expectedSym.2⟩ ∧
      ∀ pC, row.rowsC = some pC →
        ∃ opC : RigidSurfaceOpC 6,
          (conjRows opC.fst, conjRows opC.snd) = pC ∧
          opC.dim = (row.expectedDim : ℚ) ∧
          opC.symbol.normalize = ⟨row.expectedSym.1, row.expectedSym.2⟩ ∧
          opB.symbol.Equiv opC.symbol := by
  have hchk := List.all_eq_true.mp appendixRows_check_all row hrow
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hBchk, hCchk⟩
  rcases hrowB : row.rowsB with ⟨rB, rD⟩
  simp only [checkRowB, hrowB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hBchk
  rcases hBchk with ⟨⟨⟨⟨⟨hmemB, hsymB⟩, hdimB⟩, hevB⟩, hle1B⟩, hle2B⟩
  let opB := mkRigidOpBOfMem rB rD hmemB
  have hcrB := mkRigidOpBOfMem_conjRows rB rD hmemB
  have hopB_sym : opB.symbol.normalize = ⟨row.expectedSym.1, row.expectedSym.2⟩ := by
    apply classicalSymbol_eq_of_pair
    rw [rigidSurfaceOpB_norm_pair_eq, hcrB.1, hcrB.2, hsymB]
  have hopB_dim : opB.dim = (row.expectedDim : ℚ) := by
    rw [rigidSurfaceOpB_dim_eq_dimRowsB opB (by rw [hcrB.1, hcrB.2]; exact hevB)
      (by rw [hcrB.1, hcrB.2]; exact hle1B) (by rw [hcrB.1, hcrB.2]; exact hle2B),
      hcrB.1, hcrB.2, hdimB]
  refine ⟨opB, Prod.ext hcrB.1 hcrB.2, hopB_dim, hopB_sym, fun pC hpC ↦ ?_⟩
  rcases pC with ⟨r₁, r₂⟩
  simp only [checkRowC, hpC, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCchk
  rcases hCchk with ⟨⟨⟨⟨hmemC, hsymC⟩, hdimC⟩, hevC⟩, hleC⟩
  let opC := mkRigidOpCOfMem r₁ r₂ hmemC
  have hcrC := mkRigidOpCOfMem_conjRows r₁ r₂ hmemC
  have hopC_sym : opC.symbol.normalize = ⟨row.expectedSym.1, row.expectedSym.2⟩ := by
    apply classicalSymbol_eq_of_pair
    rw [rigidSurfaceOpC_norm_pair_eq, hcrC.1, hcrC.2, hsymC]
  have hopC_dim : opC.dim = (row.expectedDim : ℚ) := by
    rw [rigidSurfaceOpC_dim_eq_dimRowsC opC (by rw [hcrC.1, hcrC.2]; exact hevC)
      (by rw [hcrC.1, hcrC.2]; exact hleC), hcrC.1, hcrC.2, hdimC]
  exact ⟨opC, Prod.ext hcrC.1 hcrC.2, hopC_dim, hopC_sym, hopB_sym.trans hopC_sym.symm⟩

/-! ### 3. Exhaustiveness and uniqueness of the 24 $B_6$ and 20 $C_6$ operators -/

/-- Completeness for $\mathrm{SO}(13)$ ($B_6$): the 24 rows in `appendixRows` list 24 pairwise
distinct $B_6$ conjugate-row pairs, and every rigid $B_6$ surface operator `op : RigidSurfaceOpB 6`
appears in `appendixRows`. -/
theorem appendix_B6_complete :
    appendixRows.length = 24 ∧
    (appendixRows.map AppendixRow.rowsB).Nodup ∧
    ∀ op : RigidSurfaceOpB 6, (conjRows op.fst, conjRows op.snd) ∈
      appendixRows.map AppendixRow.rowsB := by
  have hlen : appendixRows.length = 24 := rfl
  have hnodup : (appendixRows.map AppendixRow.rowsB).Nodup := by decide
  have hsub : (enumRigidOpBRows 6).all
      (fun p ↦ p ∈ appendixRows.map AppendixRow.rowsB) = true := by decide
  refine ⟨hlen, hnodup, fun op ↦ ?_⟩
  exact of_decide_eq_true (List.all_eq_true.mp hsub _ (conjRows_mem_enumRigidOpBRows op))

/-- Completeness for $\mathrm{Sp}(12)$ ($C_6$): the 20 matched rows in `appendixRows` list 20
pairwise distinct canonical $C_6$ conjugate-row pairs, and every rigid $C_6$ surface operator
`op : RigidSurfaceOpC 6` (up to factor swap) appears in `appendixRows`. -/
theorem appendix_C6_complete :
    (appendixRows.filterMap AppendixRow.rowsC).length = 20 ∧
    (appendixRows.filterMap AppendixRow.rowsC).Nodup ∧
    ∀ op : RigidSurfaceOpC 6,
      (conjRows op.fst, conjRows op.snd) ∈ appendixRows.filterMap AppendixRow.rowsC ∨
      (conjRows op.snd, conjRows op.fst) ∈ appendixRows.filterMap AppendixRow.rowsC := by
  have hlen : (appendixRows.filterMap AppendixRow.rowsC).length = 20 := rfl
  have hnodup : (appendixRows.filterMap AppendixRow.rowsC).Nodup := by decide
  have hsub : (enumRigidOpCRows 6).all
      (fun p ↦ p ∈ appendixRows.filterMap AppendixRow.rowsC) = true := by decide
  refine ⟨hlen, hnodup, fun op ↦ ?_⟩
  rcases conjRows_mem_enumRigidOpCRows_or_swap op with hmem | hmem
  · left; exact of_decide_eq_true (List.all_eq_true.mp hsub _ hmem)
  · right; exact of_decide_eq_true (List.all_eq_true.mp hsub _ hmem)

/-! ### 4. Complete Type I and Type II mismatch verification at rank 6 -/

/-- Complete rank-6 mismatch classification:
- **Type I mismatch**: the three rigid $B_6$ operators with conjugate rows `([5, 4], [4])`
  (symbol `⟨[1, 1], [2, 2]⟩`), `([5], [4, 3, 1])` (symbol `⟨[2, 2], [1, 1]⟩`), and
  `([3, 2], [4, 3, 1])` (symbol `⟨[2, 2], [2]⟩`) have zero rigid $C_6$ duals.
- **Type II mismatch**: symbol `⟨[1, 1, 1], [1, 2]⟩` has two rigid $B_6$ operators
  (`([5], [6, 2])` and `([5, 2], [6])`) and one unordered rigid $C_6$ operator
  (`([4], [5, 3])`). -/
theorem appendix_rank6_mismatch_classification :
    (∀ opC : RigidSurfaceOpC 6,
      opC.symbol.normalize ≠ ⟨[1, 1], [2, 2]⟩ ∧
      opC.symbol.normalize ≠ ⟨[2, 2], [1, 1]⟩ ∧
      opC.symbol.normalize ≠ ⟨[2, 2], [2]⟩) ∧
    ((enumRigidOpBRows 6).filter (fun p ↦ normSymbolPairB p == ([1, 1, 1], [1, 2]))).length = 2 ∧
    ((enumRigidOpCRows 6).filter
      (fun p ↦ normSymbolPairC p == ([1, 1, 1], [1, 2]))).length = 1 := by
  have hall : (enumRigidOpCRows 6).all (fun p ↦
      (normSymbolPairC p != ([1, 1], [2, 2])) &&
      (normSymbolPairC p != ([2, 2], [1, 1])) &&
      (normSymbolPairC p != ([2, 2], [2]))) = true := by decide
  have hB2 : ((enumRigidOpBRows 6).filter
      (fun p ↦ normSymbolPairB p == ([1, 1, 1], [1, 2]))).length = 2 := by decide
  have hC1 : ((enumRigidOpCRows 6).filter
      (fun p ↦ normSymbolPairC p == ([1, 1, 1], [1, 2]))).length = 1 := by decide
  refine ⟨fun opC ↦ ?_, hB2, hC1⟩
  have hchk : (((normSymbolPairC (conjRows opC.fst, conjRows opC.snd) != ([1, 1], [2, 2])) &&
      (normSymbolPairC (conjRows opC.fst, conjRows opC.snd) != ([2, 2], [1, 1])) &&
      (normSymbolPairC (conjRows opC.fst, conjRows opC.snd) != ([2, 2], [2]))) : Bool) = true := by
    rcases conjRows_mem_enumRigidOpCRows_or_swap opC with hmem | hmem
    · exact List.all_eq_true.mp hall _ hmem
    · have h := List.all_eq_true.mp hall _ hmem
      simpa only [normSymbolPairC_swap] using h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
  have hpair := rigidSurfaceOpC_norm_pair_eq opC
  refine ⟨fun h ↦ hchk.1.1 ?_, fun h ↦ hchk.1.2 ?_, fun h ↦ hchk.2 ?_⟩
  · rw [← hpair, h]
  · rw [← hpair, h]
  · rw [← hpair, h]

end Papers.arxiv_1711_03463
