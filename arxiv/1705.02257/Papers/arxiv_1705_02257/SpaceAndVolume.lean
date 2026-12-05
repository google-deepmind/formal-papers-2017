module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Axtmann, Sascha Witt, Daniel
   Ferizovic, Peter Sanders, "In-place Parallel Super Scalar Samplesort (IPS$^4$o)",
   arXiv:1705.02257, https://arxiv.org/abs/1705.02257. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1705_02257.Defs
public import Papers.arxiv_1705_02257.Classification
public import Papers.arxiv_1705_02257.SamplingChernoff
public import Papers.arxiv_1705_02257.BlockPermCleanup
public import Papers.arxiv_1705_02257.StrictlyInPlace
public import Papers.arxiv_1705_02257.PEMAnalysis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Memory Overhead (Theorem 2), Sequential I/O Volume, and Non-Degenerate Witnesses

This module formalizes the memory-overhead and single-level I/O-volume analyses in Section 4.5,
Section 4.6, and Appendix B of Axtmann, Witt, Ferizovic, and Sanders, *In-place Parallel Super
Scalar Samplesort (IPS$^4$o)* (`arXiv:1705.02257`, `main.tex:461-495`, `main.tex:725-751`),
together with unconditional non-degenerate joint-hypothesis witnesses for all headline theorems:

* **Theorem 2 (`thm:space`, `main.tex:470-472`, `main.tex:744-751`)**: `O(kbt)` reusable working
  memory (`thm_space_working_memory`), `O(kbt + log_k (n / n₀))` total additional space with a
  single recursion stack (`thm_space_additional_bound`), `O(kbt)` strictly in-place space
  independent of `n` (`thm_space_strictly_in_place`, `main.tex:479-495`), and the multi-thread
  stack bound and separation (`thm_space_multithread_stack`,
  `multithread_stack_not_O_single_stack`).
* **Sequential single-level I/O byte-volume comparison (`main.tex:461-466`, `main.tex:725-737`)**:
  exact `48n` bytes for IS$^4$o (`is4oIOVolume_eq`) versus `84n` bytes for the itemized s$^3$-sort
  components (`s3sortIOVolume_eq`, `s3sortIOVolume_ne_86`, `s3sortIOVolume_lt_two_mul_is4o`,
  `s3sortIOVolume_ratio`).
* **Unconditional non-degenerate joint-hypothesis witnesses**: concrete parameter and algorithmic
  witnesses (`witness_pem_hypotheses`, `witness_pem_large_k`, `witness_algorithmic_pipeline`).

## Main results

* `Papers.arxiv_1705_02257.thm_space_working_memory`, `thm_space_additional_bound`,
  `thm_space_strictly_in_place`, `thm_space_multithread_stack`,
  `multithread_stack_not_O_single_stack`: Theorem 2 (`thm:space`) and strictly-in-place /
  multi-thread stack bounds.
* `Papers.arxiv_1705_02257.is4oIOVolume_eq`, `s3sortIOVolume_eq`, `s3sortIOVolume_ne_86`,
  `s3sortIOVolume_lt_two_mul_is4o`, `s3sortIOVolume_ratio`: sequential I/O byte-volume analysis.
* `Papers.arxiv_1705_02257.witness_pem_hypotheses`, `witness_pem_large_k`,
  `witness_algorithmic_pipeline`: unconditional non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_1705_02257

/-! ### Space Overhead and Sequential I/O Volume Models (`main.tex:461-472`, `main.tex:725-751`) -/

/-- Reusable auxiliary working memory of IPS$^4$o across all recursion levels
(`main.tex:745-749`): `k` local buffers of size `b` for `t` threads (`kbt`), search tree (`2k`),
two swap buffers per thread (`2bt`), overflow buffer (`b`), cache-aligned read/write pointers
(`2kB`), bucket boundary pointers (`k + 1`), and per-thread bucket counts (`kt`). -/
@[expose] def ips4oWorkingSpace (k b t B : ℕ) : ℕ :=
  k * b * t + 2 * k + 2 * b * t + b + 2 * k * B + (k + 1) + k * t

/-- Total additional space of IPS$^4$o with a single `O(1)`-per-frame recursion stack of depth
`stackDepth` (`main.tex:470-472`, `main.tex:744-751`). -/
@[expose] def ips4oAdditionalSpace (k b t B stackDepth : ℕ) : ℕ :=
  ips4oWorkingSpace k b t B + stackDepth

/-- Total additional space when all `t` threads concurrently maintain independent `O(1)`-per-frame
recursion stacks of depth `stackDepth`. -/
@[expose] def ips4oMultiThreadSpace (k b t B stackDepth : ℕ) : ℕ :=
  ips4oWorkingSpace k b t B + t * stackDepth

/-- Sequential single-level I/O volume in bytes of IS$^4$o for `n` 8-byte elements
(`main.tex:726-727`): base case (`16n`), data distribution (`16n`), block permutation (`16n`). -/
@[expose] def is4oIOVolume (n : ℕ) : ℕ :=
  16 * n + 16 * n + 16 * n

/-- Sequential single-level I/O volume in bytes of s$^3$-sort for `n` 8-byte elements and `k = 256`
(`main.tex:726-737`): base case (`16n`), distribution (`24n`), oracle sequence (`2n`), copy-back
(`16n`), OS zeroing (`9n`), and allocate misses (`17n`), ignoring associativity misses. -/
@[expose] def s3sortIOVolume (n : ℕ) : ℕ :=
  16 * n + 24 * n + 2 * n + 16 * n + 9 * n + 17 * n

/-! ### Theorem 2 (`thm:space`, `main.tex:470-472`, `main.tex:744-751`) & Strictly In-Place Space -/

/-- **Working Memory Bound (`main.tex:745-749`)**:
Whenever `2 ≤ k`, `1 ≤ b`, `1 ≤ t`, and `B ≤ b * t`, all reusable auxiliary data structures of
IPS$^4$o fit in at most `10 * (k * b * t)` elements. -/
theorem thm_space_working_memory {k b t B : ℕ} (hk : 2 ≤ k) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hB : B ≤ b * t) :
    ips4oWorkingSpace k b t B ≤ 10 * (k * b * t) := by
  unfold ips4oWorkingSpace
  have hbt_pos : 1 ≤ b * t := Nat.mul_pos hb ht
  have hk_le : k ≤ k * b * t := by
    calc
      k ≤ k * (b * t) := Nat.le_mul_of_pos_right k hbt_pos
      _ = k * b * t := by ring
  have hbt_le : 2 * b * t + b ≤ 2 * (k * b * t) := by
    have hb_le : b ≤ b * t := Nat.le_mul_of_pos_right b ht
    have h2bt : 2 * b * t = 2 * (b * t) := by ring
    have h3 : 3 * (b * t) ≤ 2 * k * (b * t) :=
      Nat.mul_le_mul_right (b * t) (by omega)
    have hring : 2 * k * (b * t) = 2 * (k * b * t) := by ring
    omega
  have hkB_le : 2 * k * B ≤ 2 * (k * b * t) := by
    calc
      2 * k * B ≤ 2 * k * (b * t) := Nat.mul_le_mul_left (2 * k) hB
      _ = 2 * (k * b * t) := by ring
  have hkt_le : k * t ≤ k * b * t := by
    calc
      k * t = k * 1 * t := by ring
      _ ≤ k * b * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_left k hb)
  omega

/-- **Theorem 2 (`thm:space`, `main.tex:470-472`, `main.tex:744-751`)**:
With a single `O(1)`-per-frame recursion stack of balanced depth `L = 3 * (Nat.log k (n / n₀) + 1)`,
IPS$^4$o requires additional space
`ips4oAdditionalSpace k b t B L ≤ 10 * kbt + 3 * log_k (n / n₀) + 3 = O(kbt + log_k (n / n₀))`. -/
theorem thm_space_additional_bound {n n₀ k b t B : ℕ}
    (hk : 2 ≤ k) (hb : 1 ≤ b) (ht : 1 ≤ t) (hB : B ≤ b * t) (hn₀ : 0 < n₀) (hle : n₀ ≤ n) :
    let L := 3 * (Nat.log k (n / n₀) + 1)
    (ips4oAdditionalSpace k b t B L : ℝ) ≤
      10 * ((k * b * t : ℕ) : ℝ) + 3 * Real.logb (k : ℝ) ((n : ℝ) / (n₀ : ℝ)) + 3 := by
  dsimp only
  unfold ips4oAdditionalSpace
  have hwork : (ips4oWorkingSpace k b t B : ℝ) ≤ 10 * ((k * b * t : ℕ) : ℝ) := by
    exact_mod_cast thm_space_working_memory hk hb ht hB
  have hdepth := (recursion_depth_le_log hk hn₀ hle).2
  push_cast at hwork hdepth ⊢
  linarith

/-- **Section 4.6 Strictly-In-Place Space Bound (`main.tex:479-495`)**:
Replacing the sequential recursion stack by the `O(1)`-state bucket-marking loop
(`strictlyInPlaceSort`) leaves only the parallel recursion depth
`L_par = 3 * (Nat.log k (max 1 (ceilDiv t β)) + 1) = O(log_k t)`
(`parallel_recursion_depth_le_log`), yielding total additional space `≤ 13 * (k * b * t) = O(kbt)`,
completely independent of `n`. -/
theorem thm_space_strictly_in_place {k b t B β : ℕ}
    (hk : 2 ≤ k) (hb : 1 ≤ b) (ht : 1 ≤ t) (hB : B ≤ b * t) (hβ : 1 ≤ β) :
    let L_par := 3 * (Nat.log k (max 1 (ceilDiv t β)) + 1)
    ips4oAdditionalSpace k b t B L_par ≤ 13 * (k * b * t) := by
  dsimp only
  unfold ips4oAdditionalSpace
  have hwork := thm_space_working_memory hk hb ht hB
  have hq_le_t : max 1 (ceilDiv t β) ≤ t := by
    refine max_le ht ?_
    exact (ceilDiv_le_iff hβ).2 (Nat.le_mul_of_pos_right t hβ)
  have hlog_le_q : Nat.log k (max 1 (ceilDiv t β)) ≤ max 1 (ceilDiv t β) := by
    set q := max 1 (ceilDiv t β)
    have hq_pos : 0 < q := by omega
    have hpow : k ^ Nat.log k q ≤ q := Nat.pow_log_le_self k (Nat.ne_of_gt hq_pos)
    have hlin : ∀ d : ℕ, d ≤ k ^ d := by
      intro d
      induction d with
      | zero => norm_num
      | succ m ih =>
        rw [pow_succ]
        have hm : 1 ≤ k ^ m := Nat.one_le_pow m k (by omega)
        nlinarith
    exact (hlin (Nat.log k q)).trans hpow
  have hL_le : 3 * (Nat.log k (max 1 (ceilDiv t β)) + 1) ≤ 3 * (k * b * t) := by
    have h1 : Nat.log k (max 1 (ceilDiv t β)) + 1 ≤ 2 * t := by omega
    have h2 : 2 * t ≤ k * b * t := by
      have : 2 ≤ k * b := by
        calc
          2 ≤ k := hk
          _ ≤ k * b := Nat.le_mul_of_pos_right k hb
      exact Nat.mul_le_mul_right t this
    omega
  omega

/-- Multi-thread stack space upper bound when all `t` threads concurrently maintain independent
`O(1)`-per-frame recursion stacks of depth `L = 3 * (Nat.log k (n / n₀) + 1)`:
total additional space is `O(kbt + t * log_k (n / n₀))`. -/
theorem thm_space_multithread_stack {n n₀ k b t B : ℕ}
    (hk : 2 ≤ k) (hb : 1 ≤ b) (ht : 1 ≤ t) (hB : B ≤ b * t) (hn₀ : 0 < n₀) (hle : n₀ ≤ n) :
    let L := 3 * (Nat.log k (n / n₀) + 1)
    (ips4oMultiThreadSpace k b t B L : ℝ) ≤
      10 * ((k * b * t : ℕ) : ℝ) +
        (t : ℝ) * (3 * Real.logb (k : ℝ) ((n : ℝ) / (n₀ : ℝ)) + 3) := by
  dsimp only
  unfold ips4oMultiThreadSpace
  have hwork : (ips4oWorkingSpace k b t B : ℝ) ≤ 10 * ((k * b * t : ℕ) : ℝ) := by
    exact_mod_cast thm_space_working_memory hk hb ht hB
  have hdepth := (recursion_depth_le_log hk hn₀ hle).2
  have hmul := mul_le_mul_of_nonneg_left hdepth (Nat.cast_nonneg t)
  push_cast at hwork hmul ⊢
  linarith

/-- Separation showing that concurrent per-thread recursion stacks of depth `log_k (n / n₀)`
across `t` threads (`ips4oMultiThreadSpace`) are NOT `O(kbt + log_k (n / n₀))` when both `t`
and `log_k (n / n₀)` grow independently. -/
theorem multithread_stack_not_O_single_stack (C : ℝ) :
    ∃ t n : ℕ, 1 ≤ t ∧ 2 ≤ n ∧
      C * (((2 * 1 * t : ℕ) : ℝ) + Real.logb (2 : ℝ) ((n : ℝ) / (1 : ℝ))) <
        (ips4oMultiThreadSpace 2 1 t 1 (Nat.log 2 n) : ℝ) := by
  let Cpos : ℕ := max 1 (Nat.ceil (max C 0) + 1)
  let t : ℕ := 2 * Cpos + 1
  let d : ℕ := 4 * Cpos * t + 2
  let n : ℕ := 2 ^ d
  refine ⟨t, n, by omega, ?_, ?_⟩
  · have : 2 = 2 ^ 1 := by norm_num
    rw [this]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have hlog_nat : Nat.log 2 n = d := Nat.log_pow (by decide) d
    have hlog_real : Real.logb (2 : ℝ) ((n : ℝ) / (1 : ℝ)) = (d : ℝ) := by
      rw [div_one]
      change Real.logb 2 (((2 ^ d : ℕ) : ℝ)) = (d : ℝ)
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [hlog_nat, hlog_real]
    have hC_lt : C ≤ (Cpos : ℝ) := by
      have h1 : C ≤ max C 0 := le_max_left C 0
      have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (max C 0) : ℝ) ≤ (Cpos : ℝ) := by
        have : Nat.ceil (max C 0) ≤ Cpos := le_trans (Nat.le_succ _) (le_max_right _ _)
        exact_mod_cast this
      linarith
    have hrhs_ge : (t : ℝ) * (d : ℝ) < (ips4oMultiThreadSpace 2 1 t 1 d : ℝ) := by
      unfold ips4oMultiThreadSpace ips4oWorkingSpace
      push_cast
      have ht_pos : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
      linarith
    have hlhs_le : C * (((2 * 1 * t : ℕ) : ℝ) + (d : ℝ)) ≤ (t : ℝ) * (d : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ ((2 * 1 * t : ℕ) : ℝ) + (d : ℝ) := by positivity
      have h1 : C * (((2 * 1 * t : ℕ) : ℝ) + (d : ℝ)) ≤
          (Cpos : ℝ) * (2 * (t : ℝ) + (d : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hC_lt hnonneg
        push_cast at hm ⊢
        linarith
      have h2 : (Cpos : ℝ) * (2 * (t : ℝ) + (d : ℝ)) ≤ (t : ℝ) * (d : ℝ) := by
        have hnat : Cpos * (2 * t + d) ≤ t * d := by
          have h2le4 : 2 * Cpos * t ≤ 4 * Cpos * t :=
            Nat.mul_le_mul_right t (by omega)
          have h1' : 2 * Cpos * t ≤ d := h2le4.trans (Nat.le_add_right _ 2)
          have h2' : Cpos * d + d ≤ t * d := by
            have : Cpos + 1 ≤ t := by omega
            have hmul := Nat.mul_le_mul_right d this
            have hring : (Cpos + 1) * d = Cpos * d + d := by ring
            omega
          have h3' : Cpos * (2 * t + d) = 2 * Cpos * t + Cpos * d := by ring
          omega
        have hnat_r : ((Cpos * (2 * t + d) : ℕ) : ℝ) ≤ ((t * d : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hnat_r
        linarith
      exact h1.trans h2
    linarith

/-! ### Sequential Single-Level I/O Volume Comparison (`main.tex:461-466`, `main.tex:725-737`) -/

/-- IS$^4$o single-level I/O volume equals `48 * n` bytes (`main.tex:463`, `main.tex:726-727`). -/
theorem is4oIOVolume_eq (n : ℕ) : is4oIOVolume n = 48 * n := by
  unfold is4oIOVolume
  ring

/-- The itemized s$^3$-sort single-level I/O components (`main.tex:726-735`:
`16n + 24n + 2n + 16n + 9n + 17n`) sum to exactly `84 * n` bytes (rather than `86 * n` as stated
on `main.tex:464` and `main.tex:737`). -/
theorem s3sortIOVolume_eq (n : ℕ) : s3sortIOVolume n = 84 * n := by
  unfold s3sortIOVolume
  ring

/-- For every positive `n`, the itemized s$^3$-sort I/O volume `84 * n` differs from `86 * n`. -/
theorem s3sortIOVolume_ne_86 {n : ℕ} (hn : 0 < n) : s3sortIOVolume n ≠ 86 * n := by
  rw [s3sortIOVolume_eq]
  omega

/-- For every positive `n`, the itemized s$^3$-sort I/O volume (`84 * n`) is strictly less than
twice that of IS$^4$o (`96 * n`), consistent with "almost twice" (`main.tex:464`) and refuting
"more than twice" (`main.tex:737`). -/
theorem s3sortIOVolume_lt_two_mul_is4o {n : ℕ} (hn : 0 < n) :
    s3sortIOVolume n < 2 * is4oIOVolume n := by
  rw [s3sortIOVolume_eq, is4oIOVolume_eq]
  omega

/-- Exact ratio `s3sortIOVolume n / is4oIOVolume n = 7 / 4` (`1.75`) for every positive `n`. -/
theorem s3sortIOVolume_ratio {n : ℕ} (hn : 0 < n) :
    (s3sortIOVolume n : ℝ) / (is4oIOVolume n : ℝ) = 7 / 4 := by
  rw [s3sortIOVolume_eq, is4oIOVolume_eq]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hn)
  push_cast
  field_simp
  norm_num

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Concrete non-degenerate parameter witness simultaneously satisfying `PEMParams.Valid`,
`private_cache_fits`, `thm_io_repaired_large_n`, `thm_io_repaired_thread_split`,
`sampling_balanced_whp_of_log_kt` (at `c = 1`), and `thm_space_additional_bound`. -/
theorem witness_pem_hypotheses :
    ∃ p : PEMParams,
      p.Valid ∧
      p.k = 256 ∧
      p.t = 8000 ∧
      p.B = 8 ∧
      p.b = p.t * p.B ∧
      8 * p.k * p.b ≤ p.M ∧
      p.k * p.b ≤ p.M ∧
      p.α ≤ p.t ∧
      10 ≤ p.α ∧
      144 * (((1 : ℝ) + 1) * Real.log ((p.k * p.t : ℕ) : ℝ) + Real.log 9) ≤ (p.α : ℝ) ∧
      max p.k p.t * p.t ^ 3 * p.B ≤ p.n := by
  let p : PEMParams :=
    { n := 8000 * 8000 ^ 3 * 8
      k := 256
      t := 8000
      b := 8000 * 8
      B := 8
      M := 8 * 256 * (8000 * 8)
      n₀ := 256
      α := 8000 }
  refine ⟨p, ?_, rfl, rfl, rfl, rfl, le_rfl, ?_, le_rfl, by decide, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
    norm_num [p]
  · norm_num [p]
  · have hlog2_lt1 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hkt_lt : (2048000 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) := by norm_num
    have h9_lt : (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have hlog_kt : Real.log (2048000 : ℝ) ≤ 21 := by
      calc
        Real.log (2048000 : ℝ)
            ≤ Real.log ((2 : ℝ) ^ (21 : ℕ)) := Real.log_le_log (by norm_num) hkt_lt
        _ = 21 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 21 * 1 := by linarith
        _ = 21 := by ring
    have hlog_9 : Real.log 9 ≤ 4 := by
      calc
        Real.log 9 ≤ Real.log ((2 : ℝ) ^ (4 : ℕ)) := Real.log_le_log (by norm_num) h9_lt
        _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 4 * 1 := by linarith
        _ = 4 := by ring
    change 144 * (((1 : ℝ) + 1) * Real.log ((256 * 8000 : ℕ) : ℝ) + Real.log 9) ≤ (8000 : ℕ)
    push_cast
    norm_num
    linarith
  · norm_num [p]

/-- Concrete non-degenerate parameter witness for the large-bucket regime
`thm_io_repaired_large_k` (`k = 256`, `t = 32`, `β = 1`, `3 * t ≤ 2 * β * k`). -/
theorem witness_pem_large_k :
    ∃ p : PEMParams,
      p.Valid ∧
      p.k = 256 ∧
      p.t = 32 ∧
      p.B = 8 ∧
      p.b = p.t * p.B ∧
      3 * p.t ≤ 2 * 1 * p.k ∧
      p.k * p.b ≤ p.M ∧
      max p.k p.t * p.t ^ 2 * p.B ≤ p.n := by
  let p : PEMParams :=
    { n := 256 * 32 ^ 2 * 8
      k := 256
      t := 32
      b := 32 * 8
      B := 8
      M := 8 * 256 * (32 * 8)
      n₀ := 256
      α := 16 }
  refine ⟨p, ?_, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
    norm_num [p]
  · norm_num [p]
  · norm_num [p]

/-- Concrete non-trivial algorithmic witness on a length-6 array with duplicate keys
`[5, 2, 7, 2, 1, 4]`: `classifyTree`, `classifyWithEq`, `ips4oPartition`, and
`strictlyInPlaceSort` all execute faithfully and sort the array to `[1, 2, 2, 4, 5, 7]`. -/
theorem witness_algorithmic_pipeline :
    let s : Fin (2 ^ 2 - 1) → ℕ := ![2, 4, 6]
    let xs : List ℕ := [5, 2, 7, 2, 1, 4]
    (classifyTree s 1).1 = 0 ∧
      (classifyWithEq s 2).1 = 1 ∧
      (classifyWithEq s 4).1 = 3 ∧
      (ips4oPartition (classifyTree s) xs).Perm xs ∧
      strictlyInPlaceSort 2 xs = [1, 2, 2, 4, 5, 7] := by
  have hsorted := strictlyInPlaceSort_correct 2 [5, 2, 7, 2, 1, 4]
  have hperm_part := (ips4oPartition_correct
    (classifyTree (h := 2) (![2, 4, 6] : Fin (2 ^ 2 - 1) → ℕ)) [5, 2, 7, 2, 1, 4]).1
  refine ⟨by decide, by decide, by decide, hperm_part, ?_⟩
  have hperm_target : (strictlyInPlaceSort 2 [5, 2, 7, 2, 1, 4]).Perm [1, 2, 2, 4, 5, 7] :=
    hsorted.1.trans (by decide)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hab hba)
    hsorted.2 (by decide) hperm_target

end Papers.arxiv_1705_02257
