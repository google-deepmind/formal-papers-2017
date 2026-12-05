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
public import Papers.arxiv_1705_02257.SamplingChernoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PEM I/O Complexity, Counterexamples, and Sharp Repairs of Theorem 1

This module formalizes the Parallel External Memory (PEM) I/O complexity analysis in Section 4.5
and Appendix B of Axtmann, Witt, Ferizovic, and Sanders, *In-place Parallel Super Scalar Samplesort
(IPS$^4$o)* (`arXiv:1705.02257`, `main.tex:443-454`, `main.tex:695-723`):

* Exact phase-by-phase and combined PEM I/O bounds for a single parallel partitioning step
  (`partitionStepIO_le`), including the `k ≤ t` vs `t < k` cleanup case split (`main.tex:716-722`),
  and sequential / in-cache bounds (`seqPartitionStepIO_le`, `seqLevelIO_le`,
  `inCacheSortIO_sum_le`, `inCacheSortIO_of_parents_le`).
* Counterexamples to the literal multi-level statement of Theorem 1 (`thm:io`, `main.tex:451-454`)
  under the sequential-subproblem parallel schedule (`main.tex:243-244`) and to the
  `α ∈ Ω(log t) ∩ O(t)` vs `α = Ω(log (kt))` oversampling gap (`main.tex:452`, `main.tex:699`).
* Three sharp repairs of Theorem 1 achieving `O((n / (tB)) * (log_k (n / n₀) + 1))` PEM I/Os
  (where multi-level schedule lists `parLevels`, `seqLevels`, `inCacheLeaves`, and `parentCount`
  are abstract deterministic inputs satisfying balanced-level invariants rather than coupled to
  an end-to-end randomized multi-level execution):
  1. `thm_io_repaired_large_n`: literal sequential-subproblem schedule under
     `n = Ω(max(k, t) * t ^ 3 * B / β)` and `α ∈ Ω(log (kt)) ∩ O(t)`, together with the
     single-step Chernoff w.h.p. balance bound;
  2. `thm_io_repaired_large_k`: deterministic I/O bound given balanced recursion levels under the
     original `n = Ω(max(k, t) * t ^ 2 * B)` when `3 * t ≤ 2 * β * k`;
  3. `thm_io_repaired_thread_split`: deterministic I/O bound given balanced recursion levels under
     the original `n = Ω(max(k, t) * t ^ 2 * B)` when concurrent subproblems split the `t` threads
     (`threadSplitLevelIO`).

## Main results

* `Papers.arxiv_1705_02257.partitionStepIO_le`: single-step `O(N / (tB))` PEM I/O bound.
* `Papers.arxiv_1705_02257.thm_io_sequential_schedule_counterexample`: refutation of literal
  multi-level `thm:io` under the sequential-subproblem schedule (`main.tex:243-244`).
* `Papers.arxiv_1705_02257.thm_io_alpha_log_t_gap`: refutation of `α ∈ Ω(log t) ∩ O(t)`
  implying `α = Ω(log (kt))`.
* `Papers.arxiv_1705_02257.thm_io_repaired_large_n`, `thm_io_repaired_large_k`,
  `thm_io_repaired_thread_split`: sharp repaired versions of Theorem 1 (`thm:io`).
-/

public section

namespace Papers.arxiv_1705_02257

/-! ### PEM Phase and Level I/O Cost Functions (`main.tex:448-454`, `main.tex:697-723`) -/

/-- Sampling phase I/O cost for `α * k` sample accesses when the sample fits in private cache
(`main.tex:701-703`). -/
@[expose] def samplingIO (k α : ℕ) : ℕ :=
  α * k

/-- Local classification (block distribution) phase I/O cost per thread: reading `⌈N / (tb)⌉`
logical blocks of `⌈b / B⌉` cache lines and flushing full buffers back (`main.tex:705-706`). -/
@[expose] def localClassificationIO (N t b B : ℕ) : ℕ :=
  2 * ceilDiv N (t * b) * ceilDiv b B

/-- Empty block movement phase I/O cost per thread: moving at most `k` blocks per stripe across
stripe boundaries (`main.tex:680-694`). -/
@[expose] def emptyBlockMovementIO (k b B : ℕ) : ℕ :=
  2 * k * ceilDiv b B

/-- Block permutation phase I/O cost per thread: `⌈N / (tb)⌉` logical block moves (each costing
`2 * ⌈b / B⌉` data transfers plus `t` contention I/Os) and `k` unsuccessful termination
acquisitions (each costing `t` contention I/Os) (`main.tex:708-714`). -/
@[expose] def blockPermutationIO (N k t b B : ℕ) : ℕ :=
  ceilDiv N (t * b) * (2 * ceilDiv b B + t) + k * t

/-- Cleanup phase I/O cost per thread: each thread processes `⌈k / t⌉` buckets and moves elements
from `t + 2` distribution/overflow/boundary buffers of size at most `b` (`main.tex:716-722`). -/
@[expose] def cleanupIO (k t b B : ℕ) : ℕ :=
  ceilDiv k t * (t + 2) * (2 * ceilDiv b B)

/-- Total PEM I/O cost of a single parallel `k`-way partitioning step on a subproblem of size `N`
with `t` threads (`main.tex:697-723`). -/
@[expose] def partitionStepIO (N k t b B α : ℕ) : ℕ :=
  samplingIO k α + localClassificationIO N t b B + emptyBlockMovementIO k b B +
    blockPermutationIO N k t b B + cleanupIO k t b B

/-- PEM I/O cost of one parallel recursion level executing subproblems of sizes `sizes`
one after another with all `t` threads (`main.tex:243-244`). -/
@[expose] def parallelLevelIO (sizes : List ℕ) (k t b B α : ℕ) : ℕ :=
  (sizes.map fun N ↦ partitionStepIO N k t b B α).sum

/-- PEM I/O cost of one parallel recursion level when `s` subproblems of maximum size `maxSub`
execute concurrently by partitioning the `t` threads into `s` groups of `t / s` threads
(with scaled block size `b / s`). -/
@[expose] def threadSplitLevelIO (maxSub s k t b B α : ℕ) : ℕ :=
  partitionStepIO maxSub k (max 1 (t / s)) (max 1 (b / s)) B α

/-- Sequential (`t = 1`) single-thread partitioning step I/O cost for a subproblem of size `N`
exceeding private cache `M`, using logical block size `b` (`main.tex:448-454`). -/
@[expose] def seqPartitionStepIO (N k b B α : ℕ) : ℕ :=
  samplingIO k α + 2 * ceilDiv N b * ceilDiv b B +
    (ceilDiv N b * (2 * ceilDiv b B + 1) + k) + 3 * k * (2 * ceilDiv b B)

/-- Sequential I/O cost of sorting a subproblem of size `N ≤ M` completely inside private cache
(one read pass and one write pass of `⌈N / B⌉` cache blocks). -/
@[expose] def inCacheSortIO (N B : ℕ) : ℕ :=
  2 * ceilDiv N B

/-! ### Phase-by-Phase Single-Step PEM I/O Analysis (`main.tex:697-723`) -/

/-- Exact cache-block ceiling bound when logical block size satisfies `b ≤ c_hi * t * B`. -/
theorem ceilDiv_block_le {b t B c_hi : ℕ} (hB : 0 < B) (hb : b ≤ c_hi * t * B) :
    ceilDiv b B ≤ c_hi * t :=
  (ceilDiv_le_iff hB).2 hb

/-- Per-thread private cache sufficiency (`main.tex:452`, `main.tex:701-706`):
when `1 ≤ k`, `1 ≤ b`, `α ≤ b`, and `8 * k * b ≤ M`, each thread's `k` local distribution buffers
(`k * b`), search tree (`2 * k`), two swap buffers (`2 * b`), overflow buffer (`b`), and sample
array (`α * k`) simultaneously fit inside its private cache of size `M`. -/
theorem private_cache_fits {k b M α : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) (hα : α ≤ b)
    (hM : 8 * k * b ≤ M) :
    k * b + 2 * k + 2 * b + b + α * k ≤ M := by
  have h1 : 2 * k ≤ 2 * (k * b) := by
    have : k ≤ k * b := Nat.le_mul_of_pos_right k hb
    omega
  have h2 : 3 * b ≤ 3 * (k * b) := by
    have : b ≤ k * b := Nat.le_mul_of_pos_left b hk
    omega
  have h3 : α * k ≤ k * b := by
    calc
      α * k ≤ b * k := Nat.mul_le_mul_right k hα
      _ = k * b := Nat.mul_comm b k
  have h8 : 8 * (k * b) = 8 * k * b := by ring
  omega

/-- Sampling phase I/O bound (`main.tex:701-703`):
if `α ≤ c_α * t` and `k * t ^ 2 * B ≤ c_n * N`, then
`samplingIO k α ≤ c_α * c_n * (N / (tB))`. -/
theorem samplingIO_le {N k t B α c_α c_n : ℕ} (ht : 0 < t) (hB : 0 < B)
    (hα : α ≤ c_α * t) (hN : k * t ^ 2 * B ≤ c_n * N) :
    (samplingIO k α : ℝ) ≤ (c_α : ℝ) * (c_n : ℝ) * ((N : ℝ) / ((t : ℝ) * (B : ℝ))) := by
  unfold samplingIO
  have htB_pos : (0 : ℝ) < (t : ℝ) * (B : ℝ) := by positivity
  rw [mul_div_assoc', le_div_iff₀ htB_pos]
  have h1 : α * k ≤ c_α * (k * t) := by
    calc
      α * k ≤ (c_α * t) * k := Nat.mul_le_mul_right k hα
      _ = c_α * (k * t) := by ring
  have h2 : α * k * (t * B) ≤ c_α * (c_n * N) := by
    calc
      α * k * (t * B) ≤ c_α * (k * t) * (t * B) := Nat.mul_le_mul_right (t * B) h1
      _ = c_α * (k * t ^ 2 * B) := by ring
      _ ≤ c_α * (c_n * N) := Nat.mul_le_mul_left c_α hN
  have h2r : ((α * k * (t * B) : ℕ) : ℝ) ≤ ((c_α * (c_n * N) : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h2r ⊢
  linarith

/-- Helper bounding `ceilDiv N (t * b) * t` by `(1 / c_lo) * (N / (tB)) + t` when
`c_lo * t * B ≤ b`. -/
private theorem ceilDiv_stripe_mul_t_le {N t b B c_lo : ℕ} (ht : 0 < t) (hB : 0 < B)
    (hclo : 0 < c_lo) (hb_lo : c_lo * t * B ≤ b) :
    (ceilDiv N (t * b) : ℝ) * (t : ℝ) ≤
      (1 / (c_lo : ℝ)) * ((N : ℝ) / ((t : ℝ) * (B : ℝ))) + (t : ℝ) := by
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb_lo
  have htb_pos : 0 < t * b := Nat.mul_pos ht hb_pos
  have hceil : (ceilDiv N (t * b) : ℝ) ≤ (N : ℝ) / ((t * b : ℕ) : ℝ) + 1 :=
    ceilDiv_cast_le htb_pos
  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have h1 : (ceilDiv N (t * b) : ℝ) * (t : ℝ) ≤
      ((N : ℝ) / ((t : ℝ) * (b : ℝ))) * (t : ℝ) + (t : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hceil ht_nonneg
    push_cast at hmul
    linarith
  have h2 : ((N : ℝ) / ((t : ℝ) * (b : ℝ))) * (t : ℝ) ≤
      (1 / (c_lo : ℝ)) * ((N : ℝ) / ((t : ℝ) * (B : ℝ))) := by
    have hclo_pos : (0 : ℝ) < (c_lo : ℝ) := Nat.cast_pos.2 hclo
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hB
    have hb_pos_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb_pos
    have hb_lo_r : (c_lo : ℝ) * (t : ℝ) * (B : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_lo
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [div_mul_eq_mul_div, one_div, inv_mul_eq_div, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hstep : (t : ℝ) * ((c_lo : ℝ) * (t : ℝ) * (B : ℝ)) ≤ (t : ℝ) * (b : ℝ) :=
      mul_le_mul_of_nonneg_left hb_lo_r ht_pos.le
    have hstep2 := mul_le_mul_of_nonneg_left hstep hN_nonneg
    linarith
  linarith

/-- Local classification (block distribution) phase I/O bound (`main.tex:705-706`). -/
theorem localClassificationIO_le {N t b B c_lo c_hi : ℕ} (ht : 0 < t) (hB : 0 < B)
    (hclo : 0 < c_lo) (hb_lo : c_lo * t * B ≤ b) (hb_hi : b ≤ c_hi * t * B) :
    (localClassificationIO N t b B : ℝ) ≤
      (2 * (c_hi : ℝ) / (c_lo : ℝ)) * ((N : ℝ) / ((t : ℝ) * (B : ℝ))) +
        2 * (c_hi : ℝ) * (t : ℝ) := by
  unfold localClassificationIO
  have hblk : (ceilDiv b B : ℝ) ≤ (c_hi : ℝ) * (t : ℝ) := by
    exact_mod_cast ceilDiv_block_le hB hb_hi
  have hstr := ceilDiv_stripe_mul_t_le (N := N) ht hB hclo hb_lo
  have hchi_nonneg : (0 : ℝ) ≤ (c_hi : ℝ) := Nat.cast_nonneg c_hi
  have hprod : (ceilDiv N (t * b) : ℝ) * (ceilDiv b B : ℝ) ≤
      (c_hi : ℝ) * ((ceilDiv N (t * b) : ℝ) * (t : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hblk (Nat.cast_nonneg (ceilDiv N (t * b)))
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hstr hchi_nonneg
  push_cast
  have hring :
      2 * ((c_hi : ℝ) * ((1 / (c_lo : ℝ)) * ((N : ℝ) / ((t : ℝ) * (B : ℝ))) + (t : ℝ))) =
      (2 * (c_hi : ℝ) / (c_lo : ℝ)) * ((N : ℝ) / ((t : ℝ) * (B : ℝ))) +
        2 * (c_hi : ℝ) * (t : ℝ) := by ring
  linarith

/-- Empty-block movement phase I/O bound (`main.tex:680-694`). -/
theorem emptyBlockMovementIO_le {k t b B c_hi : ℕ} (hB : 0 < B) (hb_hi : b ≤ c_hi * t * B) :
    emptyBlockMovementIO k b B ≤ 2 * c_hi * (k * t) := by
  unfold emptyBlockMovementIO
  have hblk : ceilDiv b B ≤ c_hi * t := ceilDiv_block_le hB hb_hi
  calc
    2 * k * ceilDiv b B ≤ 2 * k * (c_hi * t) := Nat.mul_le_mul_left (2 * k) hblk
    _ = 2 * c_hi * (k * t) := by ring

/-- Block permutation phase I/O bound (`main.tex:708-714`). -/
theorem blockPermutationIO_le {N k t b B c_lo c_hi : ℕ} (ht : 0 < t) (hB : 0 < B)
    (hclo : 0 < c_lo) (hb_lo : c_lo * t * B ≤ b) (hb_hi : b ≤ c_hi * t * B) :
    (blockPermutationIO N k t b B : ℝ) ≤
      ((2 * (c_hi : ℝ) + 1) / (c_lo : ℝ)) * ((N : ℝ) / ((t : ℝ) * (B : ℝ))) +
        (2 * (c_hi : ℝ) + 1) * (t : ℝ) + (k : ℝ) * (t : ℝ) := by
  unfold blockPermutationIO
  have hblk : (ceilDiv b B : ℝ) ≤ (c_hi : ℝ) * (t : ℝ) := by
    exact_mod_cast ceilDiv_block_le hB hb_hi
  have hstr := ceilDiv_stripe_mul_t_le (N := N) ht hB hclo hb_lo
  have hcoeff_nonneg : (0 : ℝ) ≤ 2 * (c_hi : ℝ) + 1 := by positivity
  have hprod : (ceilDiv N (t * b) : ℝ) * (2 * (ceilDiv b B : ℝ) + (t : ℝ)) ≤
      (2 * (c_hi : ℝ) + 1) * ((ceilDiv N (t * b) : ℝ) * (t : ℝ)) := by
    have hinner : 2 * (ceilDiv b B : ℝ) + (t : ℝ) ≤ (2 * (c_hi : ℝ) + 1) * (t : ℝ) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg (ceilDiv N (t * b)))
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hstr hcoeff_nonneg
  push_cast
  have hring : (2 * (c_hi : ℝ) + 1) *
        ((1 / (c_lo : ℝ)) * ((N : ℝ) / ((t : ℝ) * (B : ℝ))) + (t : ℝ)) =
      ((2 * (c_hi : ℝ) + 1) / (c_lo : ℝ)) * ((N : ℝ) / ((t : ℝ) * (B : ℝ))) +
        (2 * (c_hi : ℝ) + 1) * (t : ℝ) := by ring
  linarith

/-- Cleanup phase I/O bound in the case `k ≤ t` (`main.tex:717-720`):
each active thread processes at most one bucket, costing `≤ 6 * c_hi * t ^ 2` I/Os. -/
theorem cleanupIO_le_of_le {k t b B c_hi : ℕ} (ht : 0 < t) (hB : 0 < B)
    (hkt : k ≤ t) (hb_hi : b ≤ c_hi * t * B) :
    cleanupIO k t b B ≤ 6 * c_hi * t ^ 2 := by
  unfold cleanupIO
  have h1 : ceilDiv k t ≤ 1 := (ceilDiv_le_iff ht).2 (by omega)
  have h2 : t + 2 ≤ 3 * t := by omega
  have h3 : ceilDiv b B ≤ c_hi * t := ceilDiv_block_le hB hb_hi
  calc
    ceilDiv k t * (t + 2) * (2 * ceilDiv b B)
        ≤ 1 * (3 * t) * (2 * (c_hi * t)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul_left 2 h3)
    _ = 6 * c_hi * t ^ 2 := by ring

/-- Cleanup phase I/O bound in the case `t < k` (`main.tex:721-722`):
each thread processes `⌈k / t⌉` buckets, costing `≤ 12 * c_hi * (k * t)` I/Os. -/
theorem cleanupIO_le_of_gt {k t b B c_hi : ℕ} (ht : 0 < t) (hB : 0 < B)
    (hkt : t < k) (hb_hi : b ≤ c_hi * t * B) :
    cleanupIO k t b B ≤ 12 * c_hi * (k * t) := by
  unfold cleanupIO
  have hk_pos : 0 < k := by omega
  have h1 : ceilDiv k t * t < k + t := ceilDiv_mul_lt hk_pos ht
  have h1' : ceilDiv k t * t ≤ 2 * k := by omega
  have h2 : t + 2 ≤ 3 * t := by omega
  have h3 : ceilDiv b B ≤ c_hi * t := ceilDiv_block_le hB hb_hi
  calc
    ceilDiv k t * (t + 2) * (2 * ceilDiv b B)
        ≤ ceilDiv k t * (3 * t) * (2 * (c_hi * t)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_left 2 h3)
    _ = 6 * c_hi * ((ceilDiv k t * t) * t) := by ring
    _ ≤ 6 * c_hi * ((2 * k) * t) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right t h1')
    _ = 12 * c_hi * (k * t) := by ring

/-- Combined cleanup phase I/O bound (`main.tex:716-722`):
in both regimes (`k ≤ t` and `t < k`), `cleanupIO k t b B ≤ 12 * c_hi * max k t * t`. -/
theorem cleanupIO_le {k t b B c_hi : ℕ} (ht : 0 < t) (hB : 0 < B) (hb_hi : b ≤ c_hi * t * B) :
    cleanupIO k t b B ≤ 12 * c_hi * max k t * t := by
  by_cases hkt : k ≤ t
  · calc
      cleanupIO k t b B ≤ 6 * c_hi * t ^ 2 := cleanupIO_le_of_le ht hB hkt hb_hi
      _ = (6 * c_hi) * (t * t) := by ring
      _ ≤ (12 * c_hi) * (t * t) := Nat.mul_le_mul_right (t * t) (by omega)
      _ ≤ 12 * c_hi * (max k t * t) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right t (le_max_right k t))
      _ = 12 * c_hi * max k t * t := by ring
  · have hlt : t < k := Nat.lt_of_not_ge hkt
    calc
      cleanupIO k t b B ≤ 12 * c_hi * (k * t) := cleanupIO_le_of_gt ht hB hlt hb_hi
      _ ≤ 12 * c_hi * (max k t * t) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right t (le_max_left k t))
      _ = 12 * c_hi * max k t * t := by ring

/-- Single-step PEM I/O upper bound with explicit additive overhead term:
for any subproblem size `N`, `partitionStepIO N k t b B α` is bounded by a linear term in
`N / (tB)` plus a fixed per-step overhead `O(max k t * t)`. -/
theorem partitionStepIO_le_add_overhead {N k t b B α c_lo c_hi c_α : ℕ}
    (ht : 0 < t) (hB : 0 < B) (hclo : 0 < c_lo)
    (hb_lo : c_lo * t * B ≤ b) (hb_hi : b ≤ c_hi * t * B) (hα : α ≤ c_α * t) :
    (partitionStepIO N k t b B α : ℝ) ≤
      ((4 * (c_hi : ℝ) + 1) / (c_lo : ℝ)) * ((N : ℝ) / ((t : ℝ) * (B : ℝ))) +
        ((c_α : ℝ) + 18 * (c_hi : ℝ) + 2) * max (k : ℝ) (t : ℝ) * (t : ℝ) := by
  unfold partitionStepIO
  have hsamp : (samplingIO k α : ℝ) ≤ (c_α : ℝ) * max (k : ℝ) (t : ℝ) * (t : ℝ) := by
    unfold samplingIO
    have h1 : α * k ≤ c_α * (max k t * t) := by
      calc
        α * k ≤ (c_α * t) * k := Nat.mul_le_mul_right k hα
        _ = c_α * (k * t) := by ring
        _ ≤ c_α * (max k t * t) :=
              Nat.mul_le_mul_left c_α (Nat.mul_le_mul_right t (le_max_left k t))
    have h1r : ((α * k : ℕ) : ℝ) ≤ ((c_α * (max k t * t) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1r ⊢
    linarith
  have hloc := localClassificationIO_le (N := N) ht hB hclo hb_lo hb_hi
  have hemp : (emptyBlockMovementIO k b B : ℝ) ≤
      2 * (c_hi : ℝ) * max (k : ℝ) (t : ℝ) * (t : ℝ) := by
    have h1 : emptyBlockMovementIO k b B ≤ 2 * c_hi * (max k t * t) :=
      (emptyBlockMovementIO_le hB hb_hi).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right t (le_max_left k t)))
    have h1r : (emptyBlockMovementIO k b B : ℝ) ≤ ((2 * c_hi * (max k t * t) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h1r
    linarith
  have hperm := blockPermutationIO_le (N := N) (k := k) ht hB hclo hb_lo hb_hi
  have hclean : (cleanupIO k t b B : ℝ) ≤ 12 * (c_hi : ℝ) * max (k : ℝ) (t : ℝ) * (t : ℝ) := by
    have h1 := cleanupIO_le (k := k) ht hB hb_hi
    have h1r : (cleanupIO k t b B : ℝ) ≤ ((12 * c_hi * max k t * t : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h1r
    linarith
  have ht_le : (t : ℝ) ≤ max (k : ℝ) (t : ℝ) * (t : ℝ) := by
    have h1 : t ≤ max k t * t := Nat.le_mul_of_pos_left t (lt_of_lt_of_le ht (le_max_right k t))
    have h1r : (t : ℝ) ≤ ((max k t * t : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1r
    exact h1r
  have hkt_le : (k : ℝ) * (t : ℝ) ≤ max (k : ℝ) (t : ℝ) * (t : ℝ) := by
    have h1 : k * t ≤ max k t * t := Nat.mul_le_mul_right t (le_max_left k t)
    have h1r : ((k * t : ℕ) : ℝ) ≤ ((max k t * t : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1r
    exact h1r
  have hchi_nonneg : (0 : ℝ) ≤ (c_hi : ℝ) := Nat.cast_nonneg c_hi
  have h4chi : 4 * (c_hi : ℝ) * (t : ℝ) ≤ 4 * (c_hi : ℝ) * (max (k : ℝ) (t : ℝ) * (t : ℝ)) :=
    mul_le_mul_of_nonneg_left ht_le (by positivity)
  have hfrac : (2 * (c_hi : ℝ) / (c_lo : ℝ)) + ((2 * (c_hi : ℝ) + 1) / (c_lo : ℝ)) =
      (4 * (c_hi : ℝ) + 1) / (c_lo : ℝ) := by ring
  have hdata_ring :
      (2 * (c_hi : ℝ) / (c_lo : ℝ)) * ((N : ℝ) / ((t : ℝ) * (B : ℝ))) +
      ((2 * (c_hi : ℝ) + 1) / (c_lo : ℝ)) * ((N : ℝ) / ((t : ℝ) * (B : ℝ))) =
      ((4 * (c_hi : ℝ) + 1) / (c_lo : ℝ)) * ((N : ℝ) / ((t : ℝ) * (B : ℝ))) := by
    rw [← add_mul, hfrac]
  push_cast
  linarith

/-- **Single-Step Theorem 1 Bound (`main.tex:697-723`)**:
Under `c_lo * t * B ≤ b ≤ c_hi * t * B`, `α ≤ c_α * t`, and `max k t * t ^ 2 * B ≤ c_n * N`,
a single parallel `k`-way partitioning step on a subproblem of size `N` performs
`O(N / (tB))` PEM I/Os. -/
theorem partitionStepIO_le {N k t b B α c_lo c_hi c_α c_n : ℕ}
    (ht : 0 < t) (hB : 0 < B) (hclo : 0 < c_lo)
    (hb_lo : c_lo * t * B ≤ b) (hb_hi : b ≤ c_hi * t * B) (hα : α ≤ c_α * t)
    (hN : max k t * t ^ 2 * B ≤ c_n * N) :
    (partitionStepIO N k t b B α : ℝ) ≤
      ((4 * (c_hi : ℝ) + 1) / (c_lo : ℝ) + ((c_α : ℝ) + 18 * (c_hi : ℝ) + 2) * (c_n : ℝ)) *
        ((N : ℝ) / ((t : ℝ) * (B : ℝ))) := by
  have hbase := partitionStepIO_le_add_overhead (N := N) (k := k) ht hB hclo hb_lo hb_hi hα
  have hov : max (k : ℝ) (t : ℝ) * (t : ℝ) ≤ (c_n : ℝ) * ((N : ℝ) / ((t : ℝ) * (B : ℝ))) := by
    have htB_pos : (0 : ℝ) < (t : ℝ) * (B : ℝ) := by positivity
    rw [mul_div_assoc', le_div_iff₀ htB_pos]
    have hNr : ((max k t * t ^ 2 * B : ℕ) : ℝ) ≤ ((c_n * N : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast at hNr
    linarith
  have hcoeff_nonneg : (0 : ℝ) ≤ (c_α : ℝ) + 18 * (c_hi : ℝ) + 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hov hcoeff_nonneg
  linarith

/-! ### Sequential Partitioning & In-Cache Base Sort Bounds -/

/-- Sequential (`t = 1`) single-thread partitioning step I/O bound for a subproblem of size `N`
exceeding private cache (`k * b ≤ c_M * N`, `B ≤ b`, `α * B ≤ c_α * b`):
`seqPartitionStepIO N k b B α ≤ (9 + (c_α + 22) * c_M) * (N / B)`. -/
theorem seqPartitionStepIO_le {N k b B α c_M c_α : ℕ}
    (hk : 2 ≤ k) (hB : 0 < B) (hBb : B ≤ b) (hM : k * b ≤ c_M * N) (hα : α * B ≤ c_α * b) :
    (seqPartitionStepIO N k b B α : ℝ) ≤
      (9 + ((c_α : ℝ) + 22) * (c_M : ℝ)) * ((N : ℝ) / (B : ℝ)) := by
  unfold seqPartitionStepIO samplingIO
  have hb_pos : 0 < b := lt_of_lt_of_le hB hBb
  have hB_pos_r : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hB
  have hb_pos_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb_pos
  have hBb_r : (B : ℝ) ≤ (b : ℝ) := by exact_mod_cast hBb
  have hblk_le : (ceilDiv b B : ℝ) ≤ 2 * ((b : ℝ) / (B : ℝ)) := by
    have h1 := ceilDiv_cast_le (a := b) hB
    have h2 : (1 : ℝ) ≤ (b : ℝ) / (B : ℝ) := (one_le_div hB_pos_r).2 hBb_r
    linarith
  have hb_le_cMN : (b : ℝ) ≤ (c_M : ℝ) * (N : ℝ) := by
    have h1 : b ≤ k * b := Nat.le_mul_of_pos_left b (by omega)
    have h2 : b ≤ c_M * N := h1.trans hM
    exact_mod_cast h2
  have hkb_le : (k : ℝ) * ((b : ℝ) / (B : ℝ)) ≤ (c_M : ℝ) * ((N : ℝ) / (B : ℝ)) := by
    rw [mul_div_assoc', mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hB_pos_r.le
    exact_mod_cast hM
  have hceilN_le : (ceilDiv N b : ℝ) ≤ (1 + (c_M : ℝ)) * ((N : ℝ) / (b : ℝ)) := by
    have h1 := ceilDiv_cast_le (a := N) hb_pos
    have h2 : (1 : ℝ) ≤ (c_M : ℝ) * ((N : ℝ) / (b : ℝ)) := by
      rw [mul_div_assoc', one_le_div hb_pos_r]
      exact hb_le_cMN
    linarith
  have hceilN_B : (ceilDiv N b : ℝ) ≤ (1 + (c_M : ℝ)) * ((N : ℝ) / (B : ℝ)) := by
    have hdiv : (N : ℝ) / (b : ℝ) ≤ (N : ℝ) / (B : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) hB_pos_r hBb_r
    exact hceilN_le.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))
  have hprod_le : (ceilDiv N b : ℝ) * (ceilDiv b B : ℝ) ≤
      2 * (1 + (c_M : ℝ)) * ((N : ℝ) / (B : ℝ)) := by
    have hmul := mul_le_mul hceilN_le hblk_le (Nat.cast_nonneg _) (by positivity)
    have hsimp : (1 + (c_M : ℝ)) * ((N : ℝ) / (b : ℝ)) * (2 * ((b : ℝ) / (B : ℝ))) =
        2 * (1 + (c_M : ℝ)) * ((N : ℝ) / (B : ℝ)) := by
      field_simp
    linarith
  have hk_le : (k : ℝ) ≤ (c_M : ℝ) * ((N : ℝ) / (B : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (b : ℝ) / (B : ℝ) := (one_le_div hB_pos_r).2 hBb_r
    have h2 : (k : ℝ) ≤ (k : ℝ) * ((b : ℝ) / (B : ℝ)) := by nlinarith
    exact h2.trans hkb_le
  have hsamp_le : (α : ℝ) * (k : ℝ) ≤ (c_α : ℝ) * (c_M : ℝ) * ((N : ℝ) / (B : ℝ)) := by
    have hα_r : (α : ℝ) * (B : ℝ) ≤ (c_α : ℝ) * (b : ℝ) := by exact_mod_cast hα
    have hα_div : (α : ℝ) ≤ (c_α : ℝ) * ((b : ℝ) / (B : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hB_pos_r]
      exact hα_r
    calc
      (α : ℝ) * (k : ℝ) ≤ ((c_α : ℝ) * ((b : ℝ) / (B : ℝ))) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hα_div (Nat.cast_nonneg k)
      _ = (c_α : ℝ) * ((k : ℝ) * ((b : ℝ) / (B : ℝ))) := by ring
      _ ≤ (c_α : ℝ) * ((c_M : ℝ) * ((N : ℝ) / (B : ℝ))) :=
        mul_le_mul_of_nonneg_left hkb_le (Nat.cast_nonneg c_α)
      _ = (c_α : ℝ) * (c_M : ℝ) * ((N : ℝ) / (B : ℝ)) := by ring
  have hclean_le : 3 * (k : ℝ) * (2 * (ceilDiv b B : ℝ)) ≤
      12 * (c_M : ℝ) * ((N : ℝ) / (B : ℝ)) := by
    have h1 : 3 * (k : ℝ) * (2 * (ceilDiv b B : ℝ)) ≤
        3 * (k : ℝ) * (2 * (2 * ((b : ℝ) / (B : ℝ)))) := by nlinarith
    have h2 : 3 * (k : ℝ) * (2 * (2 * ((b : ℝ) / (B : ℝ)))) =
        12 * ((k : ℝ) * ((b : ℝ) / (B : ℝ))) := by ring
    nlinarith
  push_cast
  linarith

/-- One sequential recursion level executed by a single thread on disjoint subproblems `sizes`
each of size at least `M` (where `k * b ≤ c_M * M`) costs `O(sizes.sum / B)` I/Os. -/
theorem seqLevelIO_le {sizes : List ℕ} {k b B M α c_M c_α : ℕ}
    (hk : 2 ≤ k) (hB : 0 < B) (hBb : B ≤ b) (hM : k * b ≤ c_M * M) (hα : α * B ≤ c_α * b)
    (hge : ∀ N ∈ sizes, M ≤ N) :
    ((sizes.map fun N ↦ seqPartitionStepIO N k b B α).sum : ℝ) ≤
      (9 + ((c_α : ℝ) + 22) * (c_M : ℝ)) * ((sizes.sum : ℝ) / (B : ℝ)) := by
  induction sizes with
  | nil => simp
  | cons N rest ih =>
    have hN_M : M ≤ N := hge N (List.mem_cons_self ..)
    have hMN : k * b ≤ c_M * N := hM.trans (Nat.mul_le_mul_left c_M hN_M)
    have hhead := seqPartitionStepIO_le hk hB hBb hMN hα
    have htail := ih fun x hx ↦ hge x (List.mem_cons_of_mem N hx)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have hsplit : ((N : ℝ) + (rest.sum : ℝ)) / (B : ℝ) =
        (N : ℝ) / (B : ℝ) + (rest.sum : ℝ) / (B : ℝ) := add_div _ _ _
    rw [hsplit]
    linarith

/-- Exact I/O bound for sorting a list `sizes` of subproblems completely inside private cache:
at most `2 * (sizes.sum / B) + 2 * sizes.length` cache block transfers. -/
theorem inCacheSortIO_sum_le {sizes : List ℕ} {B : ℕ} (hB : 0 < B) :
    ((sizes.map fun N ↦ inCacheSortIO N B).sum : ℝ) ≤
      2 * ((sizes.sum : ℝ) / (B : ℝ)) + 2 * (sizes.length : ℝ) := by
  induction sizes with
  | nil => simp
  | cons N rest ih =>
    have hhead : (inCacheSortIO N B : ℝ) ≤ 2 * ((N : ℝ) / (B : ℝ)) + 2 := by
      unfold inCacheSortIO
      have hceil := ceilDiv_cast_le (a := N) hB
      push_cast
      linarith
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hsplit : ((N : ℝ) + (rest.sum : ℝ)) / (B : ℝ) =
        (N : ℝ) / (B : ℝ) + (rest.sum : ℝ) / (B : ℝ) := add_div _ _ _
    rw [hsplit]
    linarith

/-- When all in-cache leaves `leaves` arise as at most `2 * k` child buckets per disjoint
parent subproblem of size `≥ M` (`parentCount * M ≤ S_th`, `k * B ≤ c_M * M`), sorting all
leaves inside private cache costs at most `(2 + 4 * c_M) * (S_th / B)` I/Os. -/
theorem inCacheSortIO_of_parents_le {leaves : List ℕ} {parentCount k B M S_th c_M : ℕ}
    (hB : 0 < B) (hsum : leaves.sum ≤ S_th)
    (hleaves : leaves.length ≤ 2 * k * parentCount)
    (hparents : parentCount * M ≤ S_th) (hMB : k * B ≤ c_M * M) :
    ((leaves.map fun N ↦ inCacheSortIO N B).sum : ℝ) ≤
      (2 + 4 * (c_M : ℝ)) * ((S_th : ℝ) / (B : ℝ)) := by
  have hbase := inCacheSortIO_sum_le (sizes := leaves) hB
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hB
  have hsum_r : (leaves.sum : ℝ) / (B : ℝ) ≤ (S_th : ℝ) / (B : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hsum) hB_pos.le
  have hlen_mul : leaves.length * B ≤ 2 * c_M * S_th := by
    calc
      leaves.length * B ≤ (2 * k * parentCount) * B := Nat.mul_le_mul_right B hleaves
      _ = 2 * parentCount * (k * B) := by ring
      _ ≤ 2 * parentCount * (c_M * M) := Nat.mul_le_mul_left _ hMB
      _ = 2 * c_M * (parentCount * M) := by ring
      _ ≤ 2 * c_M * S_th := Nat.mul_le_mul_left _ hparents
  have hlen_r : (leaves.length : ℝ) ≤ 2 * (c_M : ℝ) * ((S_th : ℝ) / (B : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hB_pos]
    have h1 : ((leaves.length * B : ℕ) : ℝ) ≤ ((2 * c_M * S_th : ℕ) : ℝ) := by
      exact_mod_cast hlen_mul
    push_cast at h1
    linarith
  linarith

/-- Shared helper bounding total sequential-phase and in-cache base-sort I/Os for one thread. -/
private theorem seqLevels_and_leaves_io_le {p : PEMParams} (hval : p.Valid)
    {c_lo c_α c_M c_bal : ℕ}
    (hclo : 0 < c_lo) (hb_lo : c_lo * p.t * p.B ≤ p.b) (hα_hi : p.α ≤ c_α * p.t)
    (hM : p.k * p.b ≤ c_M * p.M)
    {seqLevels : List (List ℕ)} {inCacheLeaves : List ℕ} {parentCount : ℕ}
    (hseq_len : seqLevels.length ≤ 3 * (Nat.log p.k (p.n / p.n₀) + 1))
    (hseq_sum : ∀ lv ∈ seqLevels, lv.sum * p.t ≤ c_bal * p.n)
    (hseq_ge : ∀ lv ∈ seqLevels, ∀ N ∈ lv, p.M ≤ N)
    (hleaf_sum : inCacheLeaves.sum * p.t ≤ c_bal * p.n)
    (hleaf_cnt : inCacheLeaves.length ≤ 2 * p.k * parentCount)
    (hpar_cnt : parentCount * p.M * p.t ≤ c_bal * p.n) :
    let L := 3 * (Nat.log p.k (p.n / p.n₀) + 1)
    let C_seq : ℝ := (9 + ((c_α : ℝ) + 22) * (c_M : ℝ)) * (c_bal : ℝ)
    let C_base : ℝ := (2 + 4 * (c_M : ℝ)) * (c_bal : ℝ)
    ((seqLevels.map fun lv ↦ (lv.map fun N ↦ seqPartitionStepIO N p.k p.b p.B p.α).sum).sum :
        ℝ) ≤ (L : ℝ) * (C_seq * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) ∧
      ((inCacheLeaves.map fun N ↦ inCacheSortIO N p.B).sum : ℝ) ≤
        C_base * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) := by
  dsimp only
  rcases hval with ⟨hk, ht, _, hB, _, _, _, _⟩
  have hB_pos_r : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 hB
  have htB_pos : (0 : ℝ) < (p.t : ℝ) * (p.B : ℝ) := by positivity
  set L := 3 * (Nat.log p.k (p.n / p.n₀) + 1)
  set C_seq : ℝ := (9 + ((c_α : ℝ) + 22) * (c_M : ℝ)) * (c_bal : ℝ)
  set C_base : ℝ := (2 + 4 * (c_M : ℝ)) * (c_bal : ℝ)
  have hBb : p.B ≤ p.b := by
    have : 1 * 1 * p.B ≤ c_lo * p.t * p.B :=
      Nat.mul_le_mul_right p.B (Nat.mul_le_mul hclo ht)
    omega
  have hαB : p.α * p.B ≤ c_α * p.b := by
    calc
      p.α * p.B ≤ (c_α * p.t) * p.B := Nat.mul_le_mul_right p.B hα_hi
      _ = c_α * (1 * p.t * p.B) := by ring
      _ ≤ c_α * (c_lo * p.t * p.B) :=
            Nat.mul_le_mul_left c_α (Nat.mul_le_mul_right p.B (Nat.mul_le_mul_right p.t hclo))
      _ ≤ c_α * p.b := Nat.mul_le_mul_left c_α hb_lo
  have hseq_tot :
      ((seqLevels.map fun lv ↦
          (lv.map fun N ↦ seqPartitionStepIO N p.k p.b p.B p.α).sum).sum : ℝ) ≤
        (L : ℝ) * (C_seq * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) := by
    have hlist : ∀ l : List (List ℕ),
        (∀ lv ∈ l, lv.sum * p.t ≤ c_bal * p.n) →
        (∀ lv ∈ l, ∀ N ∈ lv, p.M ≤ N) →
        ((l.map fun lv ↦
            (lv.map fun N ↦ seqPartitionStepIO N p.k p.b p.B p.α).sum).sum : ℝ) ≤
          (l.length : ℝ) * (C_seq * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) := by
      intro l h1 h2
      induction l with
      | nil => simp
      | cons lv rest ih =>
        have hhd0 := seqLevelIO_le hk hB hBb hM hαB (h2 lv (List.mem_cons_self ..))
        have hsum_div : (lv.sum : ℝ) / (p.B : ℝ) ≤
            (c_bal : ℝ) * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) := by
          rw [mul_div_assoc', div_le_div_iff₀ hB_pos_r htB_pos]
          have hs : (lv.sum : ℝ) * (p.t : ℝ) ≤ (c_bal : ℝ) * (p.n : ℝ) := by
            exact_mod_cast h1 lv (List.mem_cons_self ..)
          have hmul := mul_le_mul_of_nonneg_right hs hB_pos_r.le
          linarith
        have hhd : ((lv.map fun N ↦ seqPartitionStepIO N p.k p.b p.B p.α).sum : ℝ) ≤
            C_seq * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) := by
          have hcoeff : (0 : ℝ) ≤ 9 + ((c_α : ℝ) + 22) * (c_M : ℝ) := by positivity
          have hm := mul_le_mul_of_nonneg_left hsum_div hcoeff
          have hring : (9 + ((c_α : ℝ) + 22) * (c_M : ℝ)) *
                ((c_bal : ℝ) * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) =
              C_seq * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) := by
            simp only [C_seq]
            ring
          linarith
        have htl := ih (fun x hx ↦ h1 x (List.mem_cons_of_mem lv hx))
          (fun x hx ↦ h2 x (List.mem_cons_of_mem lv hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
    have h1 := hlist seqLevels hseq_sum hseq_ge
    have hlen_r : (seqLevels.length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hseq_len
    exact h1.trans (mul_le_mul_of_nonneg_right hlen_r (by positivity))
  have hbase_tot :
      ((inCacheLeaves.map fun N ↦ inCacheSortIO N p.B).sum : ℝ) ≤
        C_base * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) := by
    have hbase := inCacheSortIO_sum_le (sizes := inCacheLeaves) hB
    have hsum_div : (inCacheLeaves.sum : ℝ) / (p.B : ℝ) ≤
        (c_bal : ℝ) * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) := by
      rw [mul_div_assoc', div_le_div_iff₀ hB_pos_r htB_pos]
      have hs : (inCacheLeaves.sum : ℝ) * (p.t : ℝ) ≤ (c_bal : ℝ) * (p.n : ℝ) := by
        exact_mod_cast hleaf_sum
      have hmul := mul_le_mul_of_nonneg_right hs hB_pos_r.le
      linarith
    have hlen_mul : inCacheLeaves.length * p.t * p.B ≤ 2 * c_M * c_bal * p.n := by
      have hkB : p.k * p.B ≤ c_M * p.M :=
        (Nat.mul_le_mul_left p.k hBb).trans hM
      calc
        inCacheLeaves.length * p.t * p.B
            ≤ (2 * p.k * parentCount) * p.t * p.B :=
              Nat.mul_le_mul_right p.B (Nat.mul_le_mul_right p.t hleaf_cnt)
        _ = 2 * parentCount * (p.k * p.B) * p.t := by ring
        _ ≤ 2 * parentCount * (c_M * p.M) * p.t :=
              Nat.mul_le_mul_right p.t (Nat.mul_le_mul_left _ hkB)
        _ = 2 * c_M * (parentCount * p.M * p.t) := by ring
        _ ≤ 2 * c_M * (c_bal * p.n) := Nat.mul_le_mul_left _ hpar_cnt
        _ = 2 * c_M * c_bal * p.n := by ring
    have hlen_div : (inCacheLeaves.length : ℝ) ≤
        2 * (c_M : ℝ) * (c_bal : ℝ) * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) := by
      rw [mul_div_assoc', le_div_iff₀ htB_pos]
      have hr : (inCacheLeaves.length : ℝ) * (p.t : ℝ) * (p.B : ℝ) ≤
          2 * (c_M : ℝ) * (c_bal : ℝ) * (p.n : ℝ) := by exact_mod_cast hlen_mul
      linarith
    have hring : 2 * ((c_bal : ℝ) * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) +
          2 * (2 * (c_M : ℝ) * (c_bal : ℝ) * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) =
        C_base * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) := by
      simp only [C_base]
      ring
    linarith
  exact ⟨hseq_tot, hbase_tot⟩

/-! ### Case-1 Counterexamples to Literal Theorem 1 (`main.tex:451-454`, `main.tex:243-244`) -/

/-- Elementary exponential growth helper: `M * (2 * M + 5) < 2 ^ (2 * M + 4)` for all `M : ℕ`. -/
private theorem mul_linear_lt_two_pow (M : ℕ) : M * (2 * M + 5) < 2 ^ (2 * M + 4) := by
  induction M with
  | zero => norm_num
  | succ m ih =>
    by_cases hm : m < 2
    · interval_cases m <;> norm_num
    · have hpow : 2 ^ (2 * (m + 1) + 4) = 4 * 2 ^ (2 * m + 4) := by
        have : 2 * (m + 1) + 4 = (2 * m + 4) + 2 := by omega
        rw [this, pow_add]
        ring
      rw [hpow]
      nlinarith

/-- Elementary inequality `Nat.log 2 t + 2 ≤ t` for all `t ≥ 8`. -/
private theorem nat_log_two_add_two_le {t : ℕ} (ht : 8 ≤ t) : Nat.log 2 t + 2 ≤ t := by
  have hpow : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 (by omega)
  have h3 : 3 ≤ Nat.log 2 t := by
    rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
    exact ht
  have haux : ∀ d : ℕ, 3 ≤ d → d + 2 ≤ 2 ^ d := by
    intro d hd
    induction d with
    | zero => omega
    | succ k ih =>
      by_cases hk : k < 3
      · interval_cases k
        · omega
        · omega
        · norm_num
      · have := ih (by omega)
        rw [pow_succ]
        omega
  exact (haux (Nat.log 2 t) h3).trans hpow

/-- Concrete family of `PEMParams` witnessing every standing hypothesis of Theorem 1 (`thm:io`,
`main.tex:451-454`) for any tuning parameter `β ≥ 1`, cache block size `B ≥ 1`, and level `r ≥ 3`:
`k = 2`, `t = β * 2 ^ r`, `b = t * B`, `M = 40 * k * t * B`, `n₀ = M`, `α = Nat.log 2 t + 2`,
and `n = 100 * max k t * t ^ 2 * B`. -/
@[expose] def counterexampleParams (β B r : ℕ) : PEMParams :=
  let t := β * 2 ^ r
  { n := 100 * t ^ 3 * B
    k := 2
    t := t
    b := t * B
    B := B
    M := 80 * t * B
    n₀ := 80 * t * B
    α := Nat.log 2 t + 2 }

/-- Every member of `counterexampleParams β B r` (`1 ≤ β`, `1 ≤ B`, `3 ≤ r`) satisfies `Valid`
and EVERY parameter hypothesis of Theorem 1 (`thm:io`, `main.tex:451-454`), including
`b = t * B`, `M = 40 * k * t * B`, `n₀ = M`, `Real.log (k * t) ≤ α ≤ t`, and
`n = 100 * max k t * t ^ 2 * B`. -/
theorem thm_io_counterexample_params_valid {β B r : ℕ} (hβ : 1 ≤ β) (hB : 1 ≤ B) (hr : 3 ≤ r) :
    let p := counterexampleParams β B r
    p.Valid ∧
      p.k = 2 ∧
      p.b = p.t * p.B ∧
      p.M = 40 * p.k * p.t * p.B ∧
      p.n₀ = p.M ∧
      Real.log ((p.k * p.t : ℕ) : ℝ) ≤ (p.α : ℝ) ∧
      p.α ≤ p.t ∧
      p.n = 100 * max p.k p.t * p.t ^ 2 * p.B := by
  dsimp only [counterexampleParams]
  set t := β * 2 ^ r
  have hpow8 : 8 ≤ 2 ^ r :=
    (by norm_num : 8 = 2 ^ 3).le.trans (Nat.pow_le_pow_right (by decide) hr)
  have ht8 : 8 ≤ t := le_trans (by omega) (Nat.mul_le_mul_right (2 ^ r) hβ)
  have hmax : max 2 t = t := max_eq_right (by omega)
  have hlog_le : Real.log ((2 * t : ℕ) : ℝ) ≤ ((Nat.log 2 t + 2 : ℕ) : ℝ) := by
    have ht_lt : t < 2 ^ (Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by decide) t
    have h2t_lt : 2 * t < 2 ^ (Nat.log 2 t + 2) := by rw [pow_succ']; omega
    have h2t_pos : (0 : ℝ) < ((2 * t : ℕ) : ℝ) := by positivity
    have h2t_lt_r : ((2 * t : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 t + 2) := by exact_mod_cast h2t_lt
    have hlog2_lt1 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    calc
      Real.log ((2 * t : ℕ) : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 t + 2)) :=
            Real.log_le_log h2t_pos h2t_lt_r.le
      _ = ((Nat.log 2 t + 2 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ ((Nat.log 2 t + 2 : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2_lt1.le (Nat.cast_nonneg _)
      _ = ((Nat.log 2 t + 2 : ℕ) : ℝ) := mul_one _
  have hvalid : PEMParams.Valid
      { n := 100 * t ^ 3 * B, k := 2, t := t, b := t * B, B := B, M := 80 * t * B,
        n₀ := 80 * t * B, α := Nat.log 2 t + 2 } := by
    have ht1 : 1 ≤ t := by omega
    have h80t : 1 ≤ 80 * t := by omega
    have hα1 : 1 ≤ Nat.log 2 t + 2 := by omega
    refine PEMParams.valid_of_bounds le_rfl ht1 (Nat.mul_pos ht1 hB) hB
      (Nat.mul_pos h80t hB) (Nat.mul_pos h80t hB) ?_ hα1
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    have h1 : 80 * t * B ≤ 100 * (t * t ^ 2) * B := by
      have : t ≤ t * t ^ 2 := Nat.le_mul_of_pos_right t ht2
      have : 80 * t ≤ 100 * (t * t ^ 2) := by omega
      exact Nat.mul_le_mul_right B this
    have h2 : t ^ 3 = t * t ^ 2 := by ring
    change 80 * t * B ≤ 100 * t ^ 3 * B
    rw [h2]
    exact h1
  refine ⟨hvalid, rfl, rfl, by ring, rfl, hlog_le, nat_log_two_add_two_le ht8, ?_⟩
  rw [hmax]
  ring

/-- **Case-1 Counterexample to Literal Multi-Level Theorem 1 (`thm:io`, `main.tex:451-454`,
`main.tex:243-244`)**:
For every overpartitioning parameter `β ≥ 1`, cache block size `B ≥ 1`, and putative asymptotic
constant `C : ℝ`, there exist concrete `PEMParams` `p` (satisfying EVERY hypothesis of `thm:io`,
including `b = tB`, `M = 40ktB`, `n₀ = M`, `log(kt) ≤ α ≤ t`, and `n = 100 max(k, t) t^2 B`) and
a perfectly balanced parallel level with `s = 2 ^ r` subproblems of exact size `N = β * n / t`
such that BOTH:
1. the physical half-full-buffer single-thread cleanup I/O count `s * ceilDiv (t * (b / 2)) B`
   (from `main.tex:409-417`), and
2. the full PEM level cost `parallelLevelIO (List.replicate s N) p.k p.t p.b p.B p.α`
strictly exceed `C * (n / (tB)) * log_k (n / n₀)`. -/
theorem thm_io_sequential_schedule_counterexample {β B : ℕ} (hβ : 1 ≤ β) (hB : 1 ≤ B) (C : ℝ) :
    ∃ (p : PEMParams) (r s N : ℕ),
      p = counterexampleParams β B r ∧
      3 ≤ r ∧
      p.Valid ∧
      p.k = 2 ∧
      p.b = p.t * p.B ∧
      p.M = 40 * p.k * p.t * p.B ∧
      p.n₀ = p.M ∧
      Real.log ((p.k * p.t : ℕ) : ℝ) ≤ (p.α : ℝ) ∧
      p.α ≤ p.t ∧
      p.n = 100 * max p.k p.t * p.t ^ 2 * p.B ∧
      s = 2 ^ r ∧
      s * N = p.n ∧
      β * p.n ≤ N * p.t ∧
      C * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) *
          Real.logb (p.k : ℝ) ((p.n : ℝ) / (p.n₀ : ℝ)) <
        ((s * ceilDiv (p.t * (p.b / 2)) p.B : ℕ) : ℝ) ∧
      C * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) *
          Real.logb (p.k : ℝ) ((p.n : ℝ) / (p.n₀ : ℝ)) <
        (parallelLevelIO (List.replicate s N) p.k p.t p.b p.B p.α : ℝ) := by
  set Cpos : ℕ := max 1 (Nat.ceil (max C 0)) with hCpos_def
  set M : ℕ := 200 * Cpos * (2 * (Nat.log 2 β + 1) + 5) with hM_def
  set r : ℕ := 2 * M + 5 with hr_def
  have hr3 : 3 ≤ r := by omega
  set p := counterexampleParams β B r with hp_def
  set s := 2 ^ r with hs_def
  set t := β * 2 ^ r with ht_def
  set N := 100 * β * t ^ 2 * B with hN_def
  have hval := thm_io_counterexample_params_valid hβ hB hr3
  have hsN : s * N = p.n := by
    change 2 ^ r * (100 * β * (β * 2 ^ r) ^ 2 * B) = 100 * (β * 2 ^ r) ^ 3 * B
    ring
  have hpar_thresh : β * p.n ≤ N * p.t := by
    have heq : β * p.n = N * p.t := by
      change β * (100 * (β * 2 ^ r) ^ 3 * B) = 100 * β * (β * 2 ^ r) ^ 2 * B * (β * 2 ^ r)
      ring
    exact le_of_eq heq
  have h2pow_even : 2 ∣ 2 ^ r :=
    ⟨2 ^ (r - 1), by conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']⟩
  have ht_even : 2 ∣ t := dvd_mul_of_dvd_right h2pow_even β
  have hb_div2 : (t * B) / 2 = (t / 2) * B := by
    rcases ht_even with ⟨q, hq⟩
    have h1 : t * B = 2 * (q * B) := by rw [hq]; ring
    rw [h1, hq]
    simp
  have hphys_eq : s * ceilDiv (p.t * (p.b / 2)) p.B = s * (t * (t / 2)) := by
    change s * ceilDiv (t * ((t * B) / 2)) B = s * (t * (t / 2))
    rw [hb_div2]
    have hmul : t * ((t / 2) * B) = 0 + (t * (t / 2)) * B := by ring
    rw [hmul, ceilDiv_add_mul_right hB, ceilDiv_zero_left, zero_add]
  have hphys_ge : (2 : ℝ) ^ (r - 1) * (t : ℝ) ^ 2 ≤
      ((s * ceilDiv (p.t * (p.b / 2)) p.B : ℕ) : ℝ) := by
    rw [hphys_eq]
    have hnat : 2 ^ (r - 1) * t ^ 2 = s * (t * (t / 2)) := by
      rcases ht_even with ⟨q, hq⟩
      have hs_eq : s = 2 * 2 ^ (r - 1) := by
        change 2 ^ r = 2 * 2 ^ (r - 1)
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      rw [hs_eq, hq]
      have hdiv : 2 * q / 2 = q := by omega
      rw [hdiv]
      ring
    have hnat_r : ((2 ^ (r - 1) * t ^ 2 : ℕ) : ℝ) = ((s * (t * (t / 2)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hlhs : ((2 ^ (r - 1) * t ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ (r - 1) * (t : ℝ) ^ 2 := by
      push_cast
      rfl
    rw [← hlhs, hnat_r]
  have hclean_ge : 2 * t ^ 2 ≤ cleanupIO p.k p.t p.b p.B := by
    change 2 * t ^ 2 ≤ cleanupIO 2 t (t * B) B
    unfold cleanupIO
    have ht_pos : 0 < t := Nat.mul_pos hβ (Nat.pow_pos (by decide))
    have hc1 : 1 ≤ ceilDiv 2 t := ceilDiv_pos (by decide) ht_pos
    have hc2 : ceilDiv (t * B) B = t := by
      have : t * B = 0 + t * B := by ring
      rw [this, ceilDiv_add_mul_right hB, ceilDiv_zero_left, zero_add]
    rw [hc2]
    have hstep : 1 * t * (2 * t) ≤ ceilDiv 2 t * (t + 2) * (2 * t) :=
      Nat.mul_le_mul_right (2 * t) (Nat.mul_le_mul hc1 (by omega))
    have hring : 1 * t * (2 * t) = 2 * t ^ 2 := by ring
    omega
  have hpar_ge : s * (2 * t ^ 2) ≤ parallelLevelIO (List.replicate s N) p.k p.t p.b p.B p.α := by
    unfold parallelLevelIO
    rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
    have hstep : cleanupIO p.k p.t p.b p.B ≤ partitionStepIO N p.k p.t p.b p.B p.α := by
      unfold partitionStepIO
      omega
    exact Nat.mul_le_mul_left s (hclean_ge.trans hstep)
  have hphys_le_par : ((s * ceilDiv (p.t * (p.b / 2)) p.B : ℕ) : ℝ) ≤
      (parallelLevelIO (List.replicate s N) p.k p.t p.b p.B p.α : ℝ) := by
    have hnat : s * ceilDiv (p.t * (p.b / 2)) p.B ≤
        parallelLevelIO (List.replicate s N) p.k p.t p.b p.B p.α := by
      rw [hphys_eq]
      have h1 : t * (t / 2) ≤ 2 * t ^ 2 := by nlinarith [Nat.div_le_self t 2]
      exact (Nat.mul_le_mul_left s h1).trans hpar_ge
    exact_mod_cast hnat
  have ht_pos_nat : 0 < t := Nat.mul_pos hβ (Nat.pow_pos (by decide))
  have ht_pos_r : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht_pos_nat
  have hB_pos_r : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hB
  have hdiv_ntB : (p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)) = 100 * (t : ℝ) ^ 2 := by
    change ((100 * t ^ 3 * B : ℕ) : ℝ) / ((t : ℝ) * (B : ℝ)) = 100 * (t : ℝ) ^ 2
    push_cast
    field_simp
  have hdiv_nn0 : (p.n : ℝ) / (p.n₀ : ℝ) = (5 : ℝ) / 4 * (t : ℝ) ^ 2 := by
    change ((100 * t ^ 3 * B : ℕ) : ℝ) / ((80 * t * B : ℕ) : ℝ) = (5 : ℝ) / 4 * (t : ℝ) ^ 2
    push_cast
    field_simp
    ring
  have hlog_pos : (0 : ℝ) < Real.logb (2 : ℝ) ((p.n : ℝ) / (p.n₀ : ℝ)) := by
    rw [hdiv_nn0]
    apply Real.logb_pos (by norm_num)
    have ht8 : (8 : ℝ) ≤ (t : ℝ) := by
      have h8 : 8 ≤ 2 ^ r :=
        (by norm_num : 8 = 2 ^ 3).le.trans (Nat.pow_le_pow_right (by decide) hr3)
      exact_mod_cast le_trans (by omega : 8 ≤ 1 * 2 ^ r) (Nat.mul_le_mul_right (2 ^ r) hβ)
    have ht2 : (64 : ℝ) ≤ (t : ℝ) ^ 2 := by
      have h1 : (8 : ℝ) * 8 ≤ (t : ℝ) * (t : ℝ) :=
        mul_le_mul ht8 ht8 (by norm_num) (by linarith)
      linarith [sq (t : ℝ)]
    linarith
  have hlog_ub : Real.logb (2 : ℝ) ((p.n : ℝ) / (p.n₀ : ℝ)) ≤
      ((2 * (Nat.log 2 β + 1 + r) + 1 : ℕ) : ℝ) := by
    rw [hdiv_nn0]
    have hβ_lt : β < 2 ^ (Nat.log 2 β + 1) := Nat.lt_pow_succ_log_self (by decide) β
    have ht_lt : t < 2 ^ (Nat.log 2 β + 1 + r) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right hβ_lt (Nat.pow_pos (by decide))
    have hnn0_lt : (5 : ℝ) / 4 * (t : ℝ) ^ 2 < (2 : ℝ) ^ (2 * (Nat.log 2 β + 1 + r) + 1) := by
      have ht_r : (t : ℝ) < (2 : ℝ) ^ (Nat.log 2 β + 1 + r) := by exact_mod_cast ht_lt
      have hsq : (t : ℝ) ^ 2 < ((2 : ℝ) ^ (Nat.log 2 β + 1 + r)) ^ 2 :=
        sq_lt_sq' (by linarith) ht_r
      have hpow_eq : (2 : ℝ) ^ (2 * (Nat.log 2 β + 1 + r) + 1) =
          2 * ((2 : ℝ) ^ (Nat.log 2 β + 1 + r)) ^ 2 := by
        rw [pow_succ', pow_mul']
      rw [hpow_eq]
      have hsq_pos : (0 : ℝ) < ((2 : ℝ) ^ (Nat.log 2 β + 1 + r)) ^ 2 := by positivity
      linarith
    have hpos : (0 : ℝ) < (5 : ℝ) / 4 * (t : ℝ) ^ 2 := by positivity
    calc
      Real.logb 2 ((5 : ℝ) / 4 * (t : ℝ) ^ 2)
          ≤ Real.logb 2 ((2 : ℝ) ^ (2 * (Nat.log 2 β + 1 + r) + 1)) :=
            Real.logb_le_logb_of_le (by norm_num) hpos hnn0_lt.le
      _ = ((2 * (Nat.log 2 β + 1 + r) + 1 : ℕ) : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hC_le : C ≤ (Cpos : ℝ) := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max C 0) : ℝ) ≤ (Cpos : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (max C 0))
    linarith
  have hlin_lt : 100 * Cpos * (2 * (Nat.log 2 β + 1 + r) + 1) < 2 ^ (r - 1) := by
    have hr1 : r - 1 = 2 * M + 4 := by omega
    rw [hr1]
    have hbase := mul_linear_lt_two_pow M
    have hstep : 100 * Cpos * (2 * (Nat.log 2 β + 1 + r) + 1) ≤ M * (2 * M + 5) := by
      have h1 : 100 * Cpos * (2 * (Nat.log 2 β + 1) + 11) ≤ M := by
        have hpos : 2 * (Nat.log 2 β + 1) + 11 ≤ 2 * (2 * (Nat.log 2 β + 1) + 5) := by omega
        calc
          100 * Cpos * (2 * (Nat.log 2 β + 1) + 11)
              ≤ 100 * Cpos * (2 * (2 * (Nat.log 2 β + 1) + 5)) :=
                Nat.mul_le_mul_left _ hpos
          _ = M := by rw [hM_def]; ring
      have h2 : 400 * Cpos ≤ M := by
        have : 2 ≤ 2 * (Nat.log 2 β + 1) + 5 := by omega
        calc
          400 * Cpos = 200 * Cpos * 2 := by ring
          _ ≤ 200 * Cpos * (2 * (Nat.log 2 β + 1) + 5) := Nat.mul_le_mul_left _ this
      have hrew : 100 * Cpos * (2 * (Nat.log 2 β + 1 + r) + 1) =
          100 * Cpos * (2 * (Nat.log 2 β + 1) + 11) + 400 * Cpos * M := by
        rw [hr_def]
        ring
      rw [hrew]
      have h3 : 400 * Cpos * M ≤ M * M := Nat.mul_le_mul_right M h2
      have h4 : M + M * M ≤ M * (2 * M + 5) := by
        calc
          M + M * M = M * (M + 1) := by ring
          _ ≤ M * (2 * M + 5) := Nat.mul_le_mul_left M (by omega)
      omega
    exact lt_of_le_of_lt hstep hbase
  have hstrict :
      C * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) *
          Real.logb (p.k : ℝ) ((p.n : ℝ) / (p.n₀ : ℝ)) <
        ((s * ceilDiv (p.t * (p.b / 2)) p.B : ℕ) : ℝ) := by
    have hpk : (p.k : ℝ) = 2 := by change ((2 : ℕ) : ℝ) = 2; norm_num
    rw [hdiv_ntB, hpk]
    have hCstep : C * (100 * (t : ℝ) ^ 2) * Real.logb 2 ((p.n : ℝ) / (p.n₀ : ℝ)) ≤
        (Cpos : ℝ) * (100 * (t : ℝ) ^ 2) * ((2 * (Nat.log 2 β + 1 + r) + 1 : ℕ) : ℝ) := by
      have h1 : C * (100 * (t : ℝ) ^ 2) ≤ (Cpos : ℝ) * (100 * (t : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hC_le (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 hlog_pos.le
      have h3 := mul_le_mul_of_nonneg_left hlog_ub
        (by positivity : (0 : ℝ) ≤ (Cpos : ℝ) * (100 * (t : ℝ) ^ 2))
      exact h2.trans h3
    have hcoeff_lt :
        ((100 * Cpos * (2 * (Nat.log 2 β + 1 + r) + 1) : ℕ) : ℝ) < (2 : ℝ) ^ (r - 1) := by
      exact_mod_cast hlin_lt
    have hring : (Cpos : ℝ) * (100 * (t : ℝ) ^ 2) * ((2 * (Nat.log 2 β + 1 + r) + 1 : ℕ) : ℝ) =
        ((100 * Cpos * (2 * (Nat.log 2 β + 1 + r) + 1) : ℕ) : ℝ) * (t : ℝ) ^ 2 := by
      push_cast
      ring
    have hmul_lt :
        ((100 * Cpos * (2 * (Nat.log 2 β + 1 + r) + 1) : ℕ) : ℝ) * (t : ℝ) ^ 2 <
          (2 : ℝ) ^ (r - 1) * (t : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hcoeff_lt (by positivity)
    linarith
  exact ⟨p, r, s, N, rfl, hr3, hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1,
    hval.2.2.2.2.2.1, hval.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2, rfl, hsN, hpar_thresh,
    hstrict, lt_of_lt_of_le hstrict hphys_le_par⟩

/-- **Case-1 Gap Witness for `α ∈ Ω(log t) ∩ O(t)` vs `α = Ω(log (kt))` (`main.tex:452`,
`main.tex:699`)**:
For any positive lower-bound constant `c > 0`, any upper-bound constant `C_hi : ℝ`, and fixed
thread count `t ≥ 1`, there exists a bucket count `k ≥ 2` such that NO oversampling factor
`α : ℕ` can simultaneously satisfy `c * log (k * t) ≤ α` and `α ≤ C_hi * t` (hence joint
satisfiability of `Ω(log(kt)) ∩ O(t)` implicitly requires `log k = O(t)`). -/
theorem thm_io_alpha_log_t_gap {c C_hi : ℝ} (hc : 0 < c) {t : ℕ} (ht : 1 ≤ t) :
    ∃ k : ℕ, 2 ≤ k ∧
      ∀ α : ℕ, (α : ℝ) ≤ C_hi * (t : ℝ) → (α : ℝ) < c * Real.log ((k * t : ℕ) : ℝ) := by
  let k : ℕ := max 2 (Nat.ceil (Real.exp (C_hi * (t : ℝ) / c)) + 1)
  refine ⟨k, le_max_left _ _, ?_⟩
  intro α hα
  have hexp_lt_k : Real.exp (C_hi * (t : ℝ) / c) < (k : ℝ) := by
    have h1 : Real.exp (C_hi * (t : ℝ) / c) ≤ (Nat.ceil (Real.exp (C_hi * (t : ℝ) / c)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (C_hi * (t : ℝ) / c)) + 1 : ℕ) ≤ k := le_max_right _ _
    have h2r : ((Nat.ceil (Real.exp (C_hi * (t : ℝ) / c)) : ℝ) + 1) ≤ (k : ℝ) := by
      exact_mod_cast h2
    linarith
  have hk_le_kt : (k : ℝ) ≤ ((k * t : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right k ht
  have hexp_lt_kt : Real.exp (C_hi * (t : ℝ) / c) < ((k * t : ℕ) : ℝ) :=
    lt_of_lt_of_le hexp_lt_k hk_le_kt
  have hlog_gt : C_hi * (t : ℝ) / c < Real.log ((k * t : ℕ) : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hexp_lt_kt)]
    exact hexp_lt_kt
  have hmul : C_hi * (t : ℝ) < c * Real.log ((k * t : ℕ) : ℝ) := by
    have := (div_lt_iff₀ hc).1 hlog_gt
    linarith
  linarith

/-! ### Sharp Repairs of Theorem 1 (`thm:io`, `main.tex:451-454`) -/

/-- Single parallel level bound under the literal sequential-subproblem schedule
(`main.tex:243-244`) with strengthened input-size condition `max k t * t ^ 3 * B ≤ c_n * β * n`:
for any list `sizes` of subproblems each of size `≥ β * n / t` summing to `≤ n`,
`parallelLevelIO sizes k t b B α = O(n / (tB))`. -/
theorem parallelLevelIO_le_of_large_n {sizes : List ℕ} {n k t b B α β c_lo c_hi c_α c_n : ℕ}
    (hn : 0 < n) (ht : 0 < t) (hB : 0 < B) (hβ : 1 ≤ β) (hclo : 0 < c_lo)
    (hb_lo : c_lo * t * B ≤ b) (hb_hi : b ≤ c_hi * t * B) (hα : α ≤ c_α * t)
    (hsize_n : max k t * t ^ 3 * B ≤ c_n * β * n)
    (hsum : sizes.sum ≤ n) (hthresh : ∀ N ∈ sizes, β * n ≤ N * t) :
    (parallelLevelIO sizes k t b B α : ℝ) ≤
      ((4 * (c_hi : ℝ) + 1) / (c_lo : ℝ) + ((c_α : ℝ) + 18 * (c_hi : ℝ) + 2) * (c_n : ℝ)) *
        ((n : ℝ) / ((t : ℝ) * (B : ℝ))) := by
  have hlen_mul : sizes.length * β ≤ t := by
    have hsum_lb : sizes.length * (β * n) ≤ sizes.sum * t := by
      clear hsum
      induction sizes with
      | nil => simp
      | cons N rest ih =>
        have hN := hthresh N (List.mem_cons_self ..)
        have hrest := ih fun x hx ↦ hthresh x (List.mem_cons_of_mem N hx)
        simp only [List.length_cons, List.sum_cons, Nat.add_mul]
        omega
    have hle_nt : sizes.length * (β * n) ≤ n * t :=
      hsum_lb.trans (Nat.mul_le_mul_right t hsum)
    have hmul : sizes.length * β * n ≤ t * n := by
      calc
        sizes.length * β * n = sizes.length * (β * n) := by ring
        _ ≤ n * t := hle_nt
        _ = t * n := Nat.mul_comm n t
    exact Nat.le_of_mul_le_mul_right hmul hn
  have hstep_sum :
      (parallelLevelIO sizes k t b B α : ℝ) ≤
        ((4 * (c_hi : ℝ) + 1) / (c_lo : ℝ)) * ((sizes.sum : ℝ) / ((t : ℝ) * (B : ℝ))) +
          (sizes.length : ℝ) *
            (((c_α : ℝ) + 18 * (c_hi : ℝ) + 2) * max (k : ℝ) (t : ℝ) * (t : ℝ)) := by
    unfold parallelLevelIO
    clear hsum hthresh hlen_mul
    induction sizes with
    | nil => simp
    | cons N rest ih =>
      have hhead := partitionStepIO_le_add_overhead (N := N) (k := k) ht hB hclo hb_lo hb_hi hα
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hsplit : ((N : ℝ) + (rest.sum : ℝ)) / ((t : ℝ) * (B : ℝ)) =
          (N : ℝ) / ((t : ℝ) * (B : ℝ)) + (rest.sum : ℝ) / ((t : ℝ) * (B : ℝ)) := add_div _ _ _
      rw [hsplit]
      linarith
  have htB_pos : (0 : ℝ) < (t : ℝ) * (B : ℝ) := by positivity
  have hsum_r : (sizes.sum : ℝ) / ((t : ℝ) * (B : ℝ)) ≤ (n : ℝ) / ((t : ℝ) * (B : ℝ)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hsum) htB_pos.le
  have hov : (sizes.length : ℝ) * (max (k : ℝ) (t : ℝ) * (t : ℝ)) ≤
      (c_n : ℝ) * ((n : ℝ) / ((t : ℝ) * (B : ℝ))) := by
    rw [mul_div_assoc', le_div_iff₀ htB_pos]
    have hnat : sizes.length * max k t * t * (t * B) * β ≤ c_n * n * β := by
      calc
        sizes.length * max k t * t * (t * B) * β
            = (sizes.length * β) * (max k t * t ^ 2 * B) := by ring
        _ ≤ t * (max k t * t ^ 2 * B) := Nat.mul_le_mul_right _ hlen_mul
        _ = max k t * t ^ 3 * B := by ring
        _ ≤ c_n * β * n := hsize_n
        _ = c_n * n * β := by ring
    have hnat_c := Nat.le_of_mul_le_mul_right hnat hβ
    have hr : ((sizes.length * max k t * t * (t * B) : ℕ) : ℝ) ≤ ((c_n * n : ℕ) : ℝ) := by
      exact_mod_cast hnat_c
    push_cast at hr
    linarith
  have hC1_nonneg : (0 : ℝ) ≤ (4 * (c_hi : ℝ) + 1) / (c_lo : ℝ) := by positivity
  have hC2_nonneg : (0 : ℝ) ≤ (c_α : ℝ) + 18 * (c_hi : ℝ) + 2 := by positivity
  have hmul1 := mul_le_mul_of_nonneg_left hsum_r hC1_nonneg
  have hmul2 := mul_le_mul_of_nonneg_left hov hC2_nonneg
  linarith

/-- Shared algebraic combination helper turning per-level and one-shot I/O bounds into
the multi-level `O((n / (tB)) * (log_k (n / n₀) + 1))` bound. -/
private theorem combine_totalIO_le {n n₀ k : ℕ} (hk : 2 ≤ k) (hn₀ : 0 < n₀) (hle : n₀ ≤ n)
    {unit parIO seqIO baseIO C_lvl C_once : ℝ}
    (hunit : 0 ≤ unit) (hClvl : 0 ≤ C_lvl) (hConce : 0 ≤ C_once)
    (hsum : parIO + seqIO + baseIO ≤
      ((3 * (Nat.log k (n / n₀) + 1) : ℕ) : ℝ) * (C_lvl * unit) + C_once * unit) :
    parIO + seqIO + baseIO ≤
      (3 * C_lvl + C_once) * unit * (Real.logb (k : ℝ) ((n : ℝ) / (n₀ : ℝ)) + 1) := by
  have hdepth := (recursion_depth_le_log hk hn₀ hle).2
  have hlog_nonneg : (0 : ℝ) ≤ Real.logb (k : ℝ) ((n : ℝ) / (n₀ : ℝ)) := by
    apply Real.logb_nonneg (by exact_mod_cast hk)
    rw [one_le_div (Nat.cast_pos.2 hn₀)]
    exact_mod_cast hle
  have hL_le : ((3 * (Nat.log k (n / n₀) + 1) : ℕ) : ℝ) ≤
      3 * (Real.logb (k : ℝ) ((n : ℝ) / (n₀ : ℝ)) + 1) := by linarith
  have h1 : ((3 * (Nat.log k (n / n₀) + 1) : ℕ) : ℝ) * (C_lvl * unit) ≤
      3 * (Real.logb (k : ℝ) ((n : ℝ) / (n₀ : ℝ)) + 1) * (C_lvl * unit) :=
    mul_le_mul_of_nonneg_right hL_le (mul_nonneg hClvl hunit)
  have h2 : C_once * unit ≤
      C_once * unit * (Real.logb (k : ℝ) ((n : ℝ) / (n₀ : ℝ)) + 1) :=
    le_mul_of_one_le_right (mul_nonneg hConce hunit) (by linarith)
  have hring : 3 * (Real.logb (k : ℝ) ((n : ℝ) / (n₀ : ℝ)) + 1) * (C_lvl * unit) +
      C_once * unit * (Real.logb (k : ℝ) ((n : ℝ) / (n₀ : ℝ)) + 1) =
      (3 * C_lvl + C_once) * unit * (Real.logb (k : ℝ) ((n : ℝ) / (n₀ : ℝ)) + 1) := by ring
  linarith

/-- **Sharp Repair A of Theorem 1 (`thm:io`, `main.tex:451-454`) — Literal Sequential-Subproblem
Schedule under Strengthened `n = Ω(max(k, t) * t ^ 3 * B / β)` and `α ∈ Ω(log(kt)) ∩ O(t)`**:
Here `parLevels`, `seqLevels`, `inCacheLeaves`, and `parentCount` are abstract deterministic
schedule inputs satisfying balanced-level invariants rather than coupled to an end-to-end
randomized multi-level execution.
1. Every parallel level (with subproblems `≥ β * n / t` summing to `≤ n`) and every sequential
   level (on a thread with work `≤ c_bal * n / t` and subproblems `≥ M`) costs `O(n / (tB))` I/Os,
   so across `L = 3 * (Nat.log k (n / n₀) + 1)` levels plus final in-cache sorting, total PEM I/O
   complexity is `O((n / (tB)) * (log_k (n / n₀) + 1))`;
2. `L` balanced levels shrink every non-equality subproblem strictly below `n₀`;
3. For any input array `A : Fin N → α` with `88 * k ≤ N`, sampling achieves the balanced-bucket
   factor `3 / (2 * k)` except with failure probability at most `((k * t : ℝ) ^ c)⁻¹`. -/
theorem thm_io_repaired_large_n {p : PEMParams} (hval : p.Valid)
    {β c_lo c_hi c_α c_n c_M c_bal : ℕ}
    (hβ : 1 ≤ β) (hclo : 0 < c_lo)
    (hb_lo : c_lo * p.t * p.B ≤ p.b) (hb_hi : p.b ≤ c_hi * p.t * p.B)
    (hα_hi : p.α ≤ c_α * p.t)
    (hM : p.k * p.b ≤ c_M * p.M)
    (hsize_n : max p.k p.t * p.t ^ 3 * p.B ≤ c_n * β * p.n)
    {parLevels seqLevels : List (List ℕ)} {inCacheLeaves : List ℕ} {parentCount : ℕ}
    (hpar_len : parLevels.length ≤ 3 * (Nat.log p.k (p.n / p.n₀) + 1))
    (hpar_sum : ∀ lv ∈ parLevels, lv.sum ≤ p.n)
    (hpar_thresh : ∀ lv ∈ parLevels, ∀ N ∈ lv, β * p.n ≤ N * p.t)
    (hseq_len : seqLevels.length ≤ 3 * (Nat.log p.k (p.n / p.n₀) + 1))
    (hseq_sum : ∀ lv ∈ seqLevels, lv.sum * p.t ≤ c_bal * p.n)
    (hseq_ge : ∀ lv ∈ seqLevels, ∀ N ∈ lv, p.M ≤ N)
    (hleaf_sum : inCacheLeaves.sum * p.t ≤ c_bal * p.n)
    (hleaf_cnt : inCacheLeaves.length ≤ 2 * p.k * parentCount)
    (hpar_cnt : parentCount * p.M * p.t ≤ c_bal * p.n)
    {c : ℝ} (hα_10 : 10 ≤ p.α)
    (hα_lo : 144 * ((c + 1) * Real.log ((p.k * p.t : ℕ) : ℝ) + Real.log 9) ≤ (p.α : ℝ)) :
    let L := 3 * (Nat.log p.k (p.n / p.n₀) + 1)
    let C_par : ℝ := (4 * (c_hi : ℝ) + 1) / (c_lo : ℝ) +
        ((c_α : ℝ) + 18 * (c_hi : ℝ) + 2) * (c_n : ℝ)
    let C_seq : ℝ := (9 + ((c_α : ℝ) + 22) * (c_M : ℝ)) * (c_bal : ℝ)
    let C_base : ℝ := (2 + 4 * (c_M : ℝ)) * (c_bal : ℝ)
    let totalIO : ℝ :=
      ((parLevels.map fun lv ↦ parallelLevelIO lv p.k p.t p.b p.B p.α).sum : ℝ) +
      ((seqLevels.map fun lv ↦ (lv.map fun N ↦ seqPartitionStepIO N p.k p.b p.B p.α).sum).sum :
        ℝ) +
      ((inCacheLeaves.map fun N ↦ inCacheSortIO N p.B).sum : ℝ)
    totalIO ≤
        (3 * (C_par + C_seq) + C_base) * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) *
          (Real.logb (p.k : ℝ) ((p.n : ℝ) / (p.n₀ : ℝ)) + 1) ∧
      (p.n : ℝ) * ((3 : ℝ) / (2 * (p.k : ℝ))) ^ L < (p.n₀ : ℝ) ∧
      ∀ {γ : Type*} [LinearOrder γ] {N : ℕ} (hN : 88 * p.k ≤ N) (A : Fin N → γ),
        ((samplePMF N p.k p.α
          (lt_of_lt_of_le (Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) hval.1))
            hN)).toOuterMeasure
          {ω | ∃ j : Fin p.k,
            (3 * (N : ℝ)) / (2 * (p.k : ℝ)) ≤
              ((nonEqBucket hval.1 (lt_of_lt_of_le (by decide) hα_10) A ω j).card : ℝ)}).toReal ≤
          (((p.k * p.t : ℕ) : ℝ) ^ c)⁻¹ := by
  dsimp only
  have hsb := seqLevels_and_leaves_io_le hval hclo hb_lo hα_hi hM hseq_len hseq_sum hseq_ge
    hleaf_sum hleaf_cnt hpar_cnt
  rcases hval with ⟨hk, ht, _, hB, _, hn₀, hn₀_le, _⟩
  have hn_pos : 0 < p.n := lt_of_lt_of_le hn₀ hn₀_le
  set L := 3 * (Nat.log p.k (p.n / p.n₀) + 1)
  set C_par : ℝ := (4 * (c_hi : ℝ) + 1) / (c_lo : ℝ) +
      ((c_α : ℝ) + 18 * (c_hi : ℝ) + 2) * (c_n : ℝ)
  set C_seq : ℝ := (9 + ((c_α : ℝ) + 22) * (c_M : ℝ)) * (c_bal : ℝ)
  set C_base : ℝ := (2 + 4 * (c_M : ℝ)) * (c_bal : ℝ)
  have hpar_tot :
      ((parLevels.map fun lv ↦ parallelLevelIO lv p.k p.t p.b p.B p.α).sum : ℝ) ≤
        (L : ℝ) * (C_par * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) := by
    have hlist : ∀ l : List (List ℕ),
        (∀ lv ∈ l, lv.sum ≤ p.n) →
        (∀ lv ∈ l, ∀ N ∈ lv, β * p.n ≤ N * p.t) →
        ((l.map fun lv ↦ parallelLevelIO lv p.k p.t p.b p.B p.α).sum : ℝ) ≤
          (l.length : ℝ) * (C_par * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) := by
      intro l h1 h2
      induction l with
      | nil => simp
      | cons lv rest ih =>
        have hhd := parallelLevelIO_le_of_large_n hn_pos ht hB hβ hclo hb_lo hb_hi hα_hi
          hsize_n (h1 lv (List.mem_cons_self ..)) (h2 lv (List.mem_cons_self ..))
        have htl := ih (fun x hx ↦ h1 x (List.mem_cons_of_mem lv hx))
          (fun x hx ↦ h2 x (List.mem_cons_of_mem lv hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
    have h1 := hlist parLevels hpar_sum hpar_thresh
    have hlen_r : (parLevels.length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hpar_len
    exact h1.trans (mul_le_mul_of_nonneg_right hlen_r (by positivity))
  refine ⟨?_, (recursion_depth_le_log hk hn₀ hn₀_le).1, ?_⟩
  · exact combine_totalIO_le hk hn₀ hn₀_le (unit := (p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))
      (C_lvl := C_par + C_seq) (C_once := C_base) (by positivity) (by positivity) (by positivity)
      (by
        have hseq_tot := hsb.1
        have hbase_tot := hsb.2
        have hring : (L : ℝ) * (C_par * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) +
            (L : ℝ) * (C_seq * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) =
            (L : ℝ) * ((C_par + C_seq) * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) := by ring
        linarith)
  intro γ _ N hN A
  exact sampling_balanced_whp_of_log_kt hk ht hN hα_10 hα_lo A

/-- **Sharp Repair B of Theorem 1 (`thm:io`, `main.tex:451-454`) — Original `n = Ω(max(k, t) t^2 B)`
in the Large-Bucket Regime `3 * t ≤ 2 * β * k`**:
This is a deterministic I/O bound given balanced recursion levels represented by the abstract
deterministic schedule inputs `seqLevels`, `inCacheLeaves`, and `parentCount` (not coupled to an
end-to-end randomized multi-level execution; pair with `sampling_balanced_whp_of_log_kt` when
`10 ≤ p.α` and `α = Ω(log(kt))`). When `3 * t ≤ 2 * β * k`, a single balanced parallel
partitioning step on the full array of size `n` shrinks every non-equality bucket below
`(3 * n) / (2 * k) ≤ β * n / t`, leaving zero further parallel levels. Under the original
`n = Ω(max(k, t) t ^ 2 B)`, the single parallel step plus all `≤ 3 * (Nat.log k (n / n₀) + 1)`
sequential levels and in-cache base sort achieve `O((n / (tB)) * (log_k (n / n₀) + 1))` PEM I/Os.
-/
theorem thm_io_repaired_large_k {p : PEMParams} (hval : p.Valid)
    {β c_lo c_hi c_α c_n c_M c_bal : ℕ}
    (hclo : 0 < c_lo)
    (hb_lo : c_lo * p.t * p.B ≤ p.b) (hb_hi : p.b ≤ c_hi * p.t * p.B)
    (hα_hi : p.α ≤ c_α * p.t)
    (hM : p.k * p.b ≤ c_M * p.M)
    (hsize_n : max p.k p.t * p.t ^ 2 * p.B ≤ c_n * p.n)
    (hlarge_k : 3 * p.t ≤ 2 * β * p.k)
    {seqLevels : List (List ℕ)} {inCacheLeaves : List ℕ} {parentCount : ℕ}
    (hseq_len : seqLevels.length ≤ 3 * (Nat.log p.k (p.n / p.n₀) + 1))
    (hseq_sum : ∀ lv ∈ seqLevels, lv.sum * p.t ≤ c_bal * p.n)
    (hseq_ge : ∀ lv ∈ seqLevels, ∀ N ∈ lv, p.M ≤ N)
    (hleaf_sum : inCacheLeaves.sum * p.t ≤ c_bal * p.n)
    (hleaf_cnt : inCacheLeaves.length ≤ 2 * p.k * parentCount)
    (hpar_cnt : parentCount * p.M * p.t ≤ c_bal * p.n) :
    let C_par : ℝ := (4 * (c_hi : ℝ) + 1) / (c_lo : ℝ) +
        ((c_α : ℝ) + 18 * (c_hi : ℝ) + 2) * (c_n : ℝ)
    let C_seq : ℝ := (9 + ((c_α : ℝ) + 22) * (c_M : ℝ)) * (c_bal : ℝ)
    let C_base : ℝ := (2 + 4 * (c_M : ℝ)) * (c_bal : ℝ)
    let totalIO : ℝ :=
      (partitionStepIO p.n p.k p.t p.b p.B p.α : ℝ) +
      ((seqLevels.map fun lv ↦ (lv.map fun N ↦ seqPartitionStepIO N p.k p.b p.B p.α).sum).sum :
        ℝ) +
      ((inCacheLeaves.map fun N ↦ inCacheSortIO N p.B).sum : ℝ)
    (3 * (p.n : ℝ)) / (2 * (p.k : ℝ)) ≤ ((β : ℝ) * (p.n : ℝ)) / (p.t : ℝ) ∧
      totalIO ≤
        (C_par + 3 * C_seq + C_base) * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) *
          (Real.logb (p.k : ℝ) ((p.n : ℝ) / (p.n₀ : ℝ)) + 1) := by
  dsimp only
  have hsb := seqLevels_and_leaves_io_le hval hclo hb_lo hα_hi hM hseq_len hseq_sum hseq_ge
    hleaf_sum hleaf_cnt hpar_cnt
  rcases hval with ⟨hk, ht, _, hB, _, hn₀, hn₀_le, _⟩
  set L := 3 * (Nat.log p.k (p.n / p.n₀) + 1)
  set C_par : ℝ := (4 * (c_hi : ℝ) + 1) / (c_lo : ℝ) +
      ((c_α : ℝ) + 18 * (c_hi : ℝ) + 2) * (c_n : ℝ)
  set C_seq : ℝ := (9 + ((c_α : ℝ) + 22) * (c_M : ℝ)) * (c_bal : ℝ)
  set C_base : ℝ := (2 + 4 * (c_M : ℝ)) * (c_bal : ℝ)
  have hone_par : (3 * (p.n : ℝ)) / (2 * (p.k : ℝ)) ≤ ((β : ℝ) * (p.n : ℝ)) / (p.t : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hlk : (3 : ℝ) * (p.t : ℝ) ≤ 2 * (β : ℝ) * (p.k : ℝ) := by exact_mod_cast hlarge_k
    have hmul := mul_le_mul_of_nonneg_left hlk (Nat.cast_nonneg p.n)
    linarith
  have hpar1 := partitionStepIO_le ht hB hclo hb_lo hb_hi hα_hi hsize_n
  refine ⟨hone_par, ?_⟩
  have hring : (C_par + 3 * C_seq + C_base) * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) *
        (Real.logb (p.k : ℝ) ((p.n : ℝ) / (p.n₀ : ℝ)) + 1) =
      (3 * C_seq + (C_par + C_base)) * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) *
        (Real.logb (p.k : ℝ) ((p.n : ℝ) / (p.n₀ : ℝ)) + 1) := by ring
  rw [hring]
  exact combine_totalIO_le hk hn₀ hn₀_le (unit := (p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))
    (C_lvl := C_seq) (C_once := C_par + C_base) (by positivity) (by positivity) (by positivity)
    (by
      have hseq_tot := hsb.1
      have hbase_tot := hsb.2
      have hring2 : C_par * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) +
          C_base * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) =
          (C_par + C_base) * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) := by ring
      linarith)

/-- Single concurrent thread-split level bound (`threadSplitLevelIO`) under the ORIGINAL
`n = Ω(max(k, t) * t ^ 2 * B)` for ANY `1 ≤ s ≤ t` concurrent subproblems of maximum size
`maxSub ≤ c_bal * n / s` (no divisibility assumption on `s ∣ t`). -/
theorem threadSplitLevelIO_le {n maxSub s k t b B α c_lo c_hi c_α c_n c_bal : ℕ}
    (hs : 1 ≤ s) (hst : s ≤ t) (hB : 0 < B) (hclo : 0 < c_lo)
    (hb_lo : c_lo * t * B ≤ b) (hb_hi : b ≤ c_hi * t * B) (hα : α ≤ c_α * t)
    (hsize_n : max k t * t ^ 2 * B ≤ c_n * n)
    (hmaxSub : maxSub * s ≤ c_bal * n) :
    (threadSplitLevelIO maxSub s k t b B α : ℝ) ≤
      (2 * (c_bal : ℝ) * (8 * (c_hi : ℝ) + 1) / (c_lo : ℝ) +
        ((c_α : ℝ) + 36 * (c_hi : ℝ) + 2) * (c_n : ℝ)) *
        ((n : ℝ) / ((t : ℝ) * (B : ℝ))) := by
  unfold threadSplitLevelIO
  set t' := t / s
  set b' := b / s
  have ht'_pos : 0 < t' := Nat.div_pos hst hs
  have hmax_t' : max 1 t' = t' := max_eq_right ht'_pos
  have hb'_lo : c_lo * t' * B ≤ b' := by
    rw [Nat.le_div_iff_mul_le hs]
    calc
      c_lo * t' * B * s = c_lo * (t' * s) * B := by ring
      _ ≤ c_lo * t * B :=
            Nat.mul_le_mul_right B (Nat.mul_le_mul_left c_lo (Nat.div_mul_le_self t s))
      _ ≤ b := hb_lo
  have hb'_pos : 0 < b' := lt_of_lt_of_le (by positivity) hb'_lo
  have hmax_b' : max 1 b' = b' := max_eq_right hb'_pos
  rw [hmax_t', hmax_b']
  have ht_le_2t's : t ≤ 2 * t' * s := by
    have hdiv : s * t' + t % s = t := Nat.div_add_mod t s
    have hmod : t % s < s := Nat.mod_lt t hs
    have h1 : t < (t' + 1) * s := by
      have : (t' + 1) * s = s * t' + s := by ring
      omega
    have h2 : t' + 1 ≤ 2 * t' := by omega
    calc
      t ≤ (t' + 1) * s := le_of_lt h1
      _ ≤ (2 * t') * s := Nat.mul_le_mul_right s h2
  have hb'_hi : b' ≤ (2 * c_hi) * t' * B := by
    apply Nat.div_le_of_le_mul
    calc
      b ≤ c_hi * t * B := hb_hi
      _ ≤ c_hi * (2 * t' * s) * B :=
            Nat.mul_le_mul_right B (Nat.mul_le_mul_left c_hi ht_le_2t's)
      _ = s * (2 * c_hi * t' * B) := by ring
  unfold partitionStepIO
  have ht_pos : 0 < t := lt_of_lt_of_le hs hst
  have htB_pos : (0 : ℝ) < (t : ℝ) * (B : ℝ) := by positivity
  have hsamp : (samplingIO k α : ℝ) ≤ (c_α : ℝ) * (c_n : ℝ) * ((n : ℝ) / ((t : ℝ) * (B : ℝ))) := by
    have hkn : k * t ^ 2 * B ≤ c_n * n :=
      (Nat.mul_le_mul_right B (Nat.mul_le_mul_right (t ^ 2) (le_max_left k t))).trans hsize_n
    exact samplingIO_le ht_pos hB hα hkn
  have hloc := localClassificationIO_le (N := maxSub) ht'_pos hB hclo hb'_lo hb'_hi
  have hemp : (emptyBlockMovementIO k b' B : ℝ) ≤
      4 * (c_hi : ℝ) * max (k : ℝ) (t : ℝ) * (t : ℝ) := by
    have h1 : emptyBlockMovementIO k b' B ≤ 2 * (2 * c_hi) * (k * t') :=
      emptyBlockMovementIO_le hB hb'_hi
    have ht'_le_t : t' ≤ t := Nat.div_le_self t s
    have h2 : 2 * (2 * c_hi) * (k * t') ≤ 4 * c_hi * (max k t * t) := by
      calc
        2 * (2 * c_hi) * (k * t') = 4 * c_hi * (k * t') := by ring
        _ ≤ 4 * c_hi * (max k t * t) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_max_left k t) ht'_le_t)
    have hr : (emptyBlockMovementIO k b' B : ℝ) ≤ ((4 * c_hi * (max k t * t) : ℕ) : ℝ) := by
      exact_mod_cast h1.trans h2
    push_cast at hr
    linarith
  have hperm := blockPermutationIO_le (N := maxSub) (k := k) ht'_pos hB hclo hb'_lo hb'_hi
  have hclean : (cleanupIO k t' b' B : ℝ) ≤
      24 * (c_hi : ℝ) * max (k : ℝ) (t : ℝ) * (t : ℝ) := by
    have h1 := cleanupIO_le (k := k) ht'_pos hB hb'_hi
    have ht'_le_t : t' ≤ t := Nat.div_le_self t s
    have hmax_le : max k t' ≤ max k t := max_le_max_left k ht'_le_t
    have h2 : 12 * (2 * c_hi) * max k t' * t' ≤ 24 * c_hi * (max k t * t) := by
      calc
        12 * (2 * c_hi) * max k t' * t' = 24 * c_hi * (max k t' * t') := by ring
        _ ≤ 24 * c_hi * (max k t * t) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hmax_le ht'_le_t)
    have hr : (cleanupIO k t' b' B : ℝ) ≤ ((24 * c_hi * (max k t * t) : ℕ) : ℝ) := by
      exact_mod_cast h1.trans h2
    push_cast at hr
    linarith
  have hsub_div : (maxSub : ℝ) / ((t' : ℝ) * (B : ℝ)) ≤
      2 * (c_bal : ℝ) * ((n : ℝ) / ((t : ℝ) * (B : ℝ))) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) htB_pos]
    have hmul : maxSub * t ≤ 2 * c_bal * n * t' := by
      calc
        maxSub * t ≤ maxSub * (2 * t' * s) := Nat.mul_le_mul_left maxSub ht_le_2t's
        _ = 2 * (maxSub * s) * t' := by ring
        _ ≤ 2 * (c_bal * n) * t' :=
              Nat.mul_le_mul_right t' (Nat.mul_le_mul_left 2 hmaxSub)
        _ = 2 * c_bal * n * t' := by ring
    have hr : (maxSub : ℝ) * (t : ℝ) ≤ 2 * (c_bal : ℝ) * (n : ℝ) * (t' : ℝ) := by
      exact_mod_cast hmul
    have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hbmul := mul_le_mul_of_nonneg_right hr hB_nn
    linarith
  have ht'_le_max : (t' : ℝ) ≤ max (k : ℝ) (t : ℝ) * (t : ℝ) := by
    have h1 : t' ≤ max k t * t :=
      (Nat.div_le_self t s).trans
        (Nat.le_mul_of_pos_left t (lt_of_lt_of_le ht_pos (le_max_right k t)))
    have hr : (t' : ℝ) ≤ ((max k t * t : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at hr
    exact hr
  have hkt'_le_max : (k : ℝ) * (t' : ℝ) ≤ max (k : ℝ) (t : ℝ) * (t : ℝ) := by
    have h1 : k * t' ≤ max k t * t := Nat.mul_le_mul (le_max_left k t) (Nat.div_le_self t s)
    have hr : ((k * t' : ℕ) : ℝ) ≤ ((max k t * t : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at hr
    exact hr
  have hov : max (k : ℝ) (t : ℝ) * (t : ℝ) ≤ (c_n : ℝ) * ((n : ℝ) / ((t : ℝ) * (B : ℝ))) := by
    rw [mul_div_assoc', le_div_iff₀ htB_pos]
    have hNr : ((max k t * t ^ 2 * B : ℕ) : ℝ) ≤ ((c_n * n : ℕ) : ℝ) := by
      exact_mod_cast hsize_n
    push_cast at hNr
    linarith
  have hdata_nn : (0 : ℝ) ≤ (8 * (c_hi : ℝ) + 1) / (c_lo : ℝ) := by positivity
  have hmul_data := mul_le_mul_of_nonneg_left hsub_div hdata_nn
  have hring_data :
      (8 * (c_hi : ℝ) + 1) / (c_lo : ℝ) * (2 * (c_bal : ℝ) * ((n : ℝ) / ((t : ℝ) * (B : ℝ)))) =
        (2 * (c_bal : ℝ) * (8 * (c_hi : ℝ) + 1) / (c_lo : ℝ)) *
          ((n : ℝ) / ((t : ℝ) * (B : ℝ))) := by ring
  have hdata_sum :
      2 * (2 * (c_hi : ℝ)) / (c_lo : ℝ) * ((maxSub : ℝ) / ((t' : ℝ) * (B : ℝ))) +
      (2 * (2 * (c_hi : ℝ)) + 1) / (c_lo : ℝ) * ((maxSub : ℝ) / ((t' : ℝ) * (B : ℝ))) =
      (8 * (c_hi : ℝ) + 1) / (c_lo : ℝ) * ((maxSub : ℝ) / ((t' : ℝ) * (B : ℝ))) := by ring
  have h8chi : 8 * (c_hi : ℝ) * (t' : ℝ) ≤ 8 * (c_hi : ℝ) * (max (k : ℝ) (t : ℝ) * (t : ℝ)) :=
    mul_le_mul_of_nonneg_left ht'_le_max (by positivity)
  have h36chi : (36 * (c_hi : ℝ) + 2) * (max (k : ℝ) (t : ℝ) * (t : ℝ)) ≤
      (36 * (c_hi : ℝ) + 2) * ((c_n : ℝ) * ((n : ℝ) / ((t : ℝ) * (B : ℝ)))) :=
    mul_le_mul_of_nonneg_left hov (by positivity)
  have hring_ov :
      (c_α : ℝ) * (c_n : ℝ) * ((n : ℝ) / ((t : ℝ) * (B : ℝ))) +
      (36 * (c_hi : ℝ) + 2) * ((c_n : ℝ) * ((n : ℝ) / ((t : ℝ) * (B : ℝ)))) =
      ((c_α : ℝ) + 36 * (c_hi : ℝ) + 2) * (c_n : ℝ) * ((n : ℝ) / ((t : ℝ) * (B : ℝ))) := by ring
  push_cast at hloc hperm ⊢
  linarith

/-- **Sharp Repair C of Theorem 1 (`thm:io`, `main.tex:451-454`) — Original `n = Ω(max(k, t) t^2 B)`
under Concurrent Thread-Splitting (`threadSplitLevelIO`)**:
This is a deterministic I/O bound given balanced recursion levels represented by the abstract
deterministic schedule inputs `parLevels`, `seqLevels`, `inCacheLeaves`, and `parentCount` (not
coupled to an end-to-end randomized multi-level execution; pair with
`sampling_balanced_whp_of_log_kt`
when `10 ≤ p.α` and `α = Ω(log(kt))`). If at each parallel level `ℓ`
(`≤ L = 3 * (Nat.log k (n / n₀) + 1)` levels), the `1 ≤ s_ℓ ≤ t` subproblems of maximum size
`maxSub_ℓ ≤ c_bal * n / s_ℓ` execute concurrently by partitioning the `t` threads into `s_ℓ`
teams of `t / s_ℓ` threads (with scaled block size `b / s_ℓ`), then under the ORIGINAL
`n = Ω(max(k, t) t ^ 2 B)`, total PEM I/O across all parallel, sequential, and in-cache levels is
`O((n / (tB)) * (log_k (n / n₀) + 1))`. -/
theorem thm_io_repaired_thread_split {p : PEMParams} (hval : p.Valid)
    {c_lo c_hi c_α c_n c_M c_bal : ℕ}
    (hclo : 0 < c_lo)
    (hb_lo : c_lo * p.t * p.B ≤ p.b) (hb_hi : p.b ≤ c_hi * p.t * p.B)
    (hα_hi : p.α ≤ c_α * p.t)
    (hM : p.k * p.b ≤ c_M * p.M)
    (hsize_n : max p.k p.t * p.t ^ 2 * p.B ≤ c_n * p.n)
    {parLevels : List (ℕ × ℕ)} {seqLevels : List (List ℕ)}
    {inCacheLeaves : List ℕ} {parentCount : ℕ}
    (hpar_len : parLevels.length ≤ 3 * (Nat.log p.k (p.n / p.n₀) + 1))
    (hpar_spec : ∀ lv ∈ parLevels, 1 ≤ lv.2 ∧ lv.2 ≤ p.t ∧ lv.1 * lv.2 ≤ c_bal * p.n)
    (hseq_len : seqLevels.length ≤ 3 * (Nat.log p.k (p.n / p.n₀) + 1))
    (hseq_sum : ∀ lv ∈ seqLevels, lv.sum * p.t ≤ c_bal * p.n)
    (hseq_ge : ∀ lv ∈ seqLevels, ∀ N ∈ lv, p.M ≤ N)
    (hleaf_sum : inCacheLeaves.sum * p.t ≤ c_bal * p.n)
    (hleaf_cnt : inCacheLeaves.length ≤ 2 * p.k * parentCount)
    (hpar_cnt : parentCount * p.M * p.t ≤ c_bal * p.n) :
    let C_par : ℝ := 2 * (c_bal : ℝ) * (8 * (c_hi : ℝ) + 1) / (c_lo : ℝ) +
        ((c_α : ℝ) + 36 * (c_hi : ℝ) + 2) * (c_n : ℝ)
    let C_seq : ℝ := (9 + ((c_α : ℝ) + 22) * (c_M : ℝ)) * (c_bal : ℝ)
    let C_base : ℝ := (2 + 4 * (c_M : ℝ)) * (c_bal : ℝ)
    let totalIO : ℝ :=
      ((parLevels.map fun lv ↦ threadSplitLevelIO lv.1 lv.2 p.k p.t p.b p.B p.α).sum : ℝ) +
      ((seqLevels.map fun lv ↦ (lv.map fun N ↦ seqPartitionStepIO N p.k p.b p.B p.α).sum).sum :
        ℝ) +
      ((inCacheLeaves.map fun N ↦ inCacheSortIO N p.B).sum : ℝ)
    totalIO ≤
      (3 * (C_par + C_seq) + C_base) * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ))) *
        (Real.logb (p.k : ℝ) ((p.n : ℝ) / (p.n₀ : ℝ)) + 1) := by
  dsimp only
  have hsb := seqLevels_and_leaves_io_le hval hclo hb_lo hα_hi hM hseq_len hseq_sum hseq_ge
    hleaf_sum hleaf_cnt hpar_cnt
  rcases hval with ⟨hk, ht, _, hB, _, hn₀, hn₀_le, _⟩
  set L := 3 * (Nat.log p.k (p.n / p.n₀) + 1)
  set C_par : ℝ := 2 * (c_bal : ℝ) * (8 * (c_hi : ℝ) + 1) / (c_lo : ℝ) +
      ((c_α : ℝ) + 36 * (c_hi : ℝ) + 2) * (c_n : ℝ)
  set C_seq : ℝ := (9 + ((c_α : ℝ) + 22) * (c_M : ℝ)) * (c_bal : ℝ)
  set C_base : ℝ := (2 + 4 * (c_M : ℝ)) * (c_bal : ℝ)
  have hpar_tot :
      ((parLevels.map fun lv ↦ threadSplitLevelIO lv.1 lv.2 p.k p.t p.b p.B p.α).sum : ℝ) ≤
        (L : ℝ) * (C_par * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) := by
    have hlist : ∀ l : List (ℕ × ℕ),
        (∀ lv ∈ l, 1 ≤ lv.2 ∧ lv.2 ≤ p.t ∧ lv.1 * lv.2 ≤ c_bal * p.n) →
        ((l.map fun lv ↦ threadSplitLevelIO lv.1 lv.2 p.k p.t p.b p.B p.α).sum : ℝ) ≤
          (l.length : ℝ) * (C_par * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) := by
      intro l h1
      induction l with
      | nil => simp
      | cons lv rest ih =>
        rcases h1 lv (List.mem_cons_self ..) with ⟨hs1, hst, hmax⟩
        have hhd := threadSplitLevelIO_le hs1 hst hB hclo hb_lo hb_hi hα_hi hsize_n hmax
        have htl := ih fun x hx ↦ h1 x (List.mem_cons_of_mem lv hx)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
    have h1 := hlist parLevels hpar_spec
    have hlen_r : (parLevels.length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hpar_len
    exact h1.trans (mul_le_mul_of_nonneg_right hlen_r (by positivity))
  exact combine_totalIO_le hk hn₀ hn₀_le (unit := (p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))
    (C_lvl := C_par + C_seq) (C_once := C_base) (by positivity) (by positivity) (by positivity)
    (by
      have hseq_tot := hsb.1
      have hbase_tot := hsb.2
      have hring : (L : ℝ) * (C_par * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) +
          (L : ℝ) * (C_seq * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) =
          (L : ℝ) * ((C_par + C_seq) * ((p.n : ℝ) / ((p.t : ℝ) * (p.B : ℝ)))) := by ring
      linarith)

end Papers.arxiv_1705_02257
