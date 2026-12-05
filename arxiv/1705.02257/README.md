# In-place Parallel Super Scalar Samplesort (IPS$^4$o)

Lean 4 formalization of *In-place Parallel Super Scalar Samplesort (IPS$^4$o)* (`arXiv:1705.02257`), covering every algorithmic invariant, probabilistic sampling bound, Parallel External Memory (PEM) I/O complexity result, memory overhead bound, and sequential I/O volume comparison in the compiled paper.

## Source & Attribution

- **Title**: *In-place Parallel Super Scalar Samplesort (IPS$^4$o)*
- **Author(s)**: Michael Axtmann, Sascha Witt, Daniel Ferizovic, Peter Sanders
- **Copyright**: Copyright © 2017 Michael Axtmann, Sascha Witt, Daniel Ferizovic, Peter Sanders
- **Source**: https://arxiv.org/abs/1705.02257 (`arXiv:1705.02257`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_1705_02257` and are re-exported by `Papers/arxiv_1705_02257.lean`:

| Module | Paper Section(s) | Summary |
| --- | --- | --- |
| `Defs.lean` | §§4.2, 4.5, App. B | Shared `ceilDiv` (+ arithmetic API), `PEMParams`, and `PEMParams.Valid` |
| `Classification.lean` | §§3, 4.1, 4.4 | Eytzinger search tree (`eytzingerRank`, `classifyTree`), equality-bucket classification (`classifyWithEq`) for duplicate keys, and local classification (block formation, space safety, `≤ k` empty blocks per stripe) |
| `BlockPermCleanup.lean` | §§4.2, 4.3, App. A | Rounded bucket delimiters (`bucketDelimiter`, `bucketDelim`, `≤ 1` overflow block), Appendix A empty-block compaction, block permutation invariant/termination/correctness, cleanup slot conservation, and specification-level `ips4oPartition` |
| `StrictlyInPlace.lean` | §4.6 | Bucket-maximum marking, exponential+binary search `searchNextLargest` (`≤ 2 log₂(j - i) + 4` comparisons), and full correctness of `O(1)`-state recursion elimination `strictlyInPlaceSort` |
| `SamplingChernoff.lean` | §4.5, §4.6, App. B | Multiplicative Chernoff balanced-bucket theorem on arbitrary inputs with duplicates (via `CslibFrontier.Probability.Chernoff`), high-probability corollary under `α = Ω(log(kt))`, total & parallel recursion depth bounds |
| `PEMAnalysis.lean` | §4.5, App. B | PEM phase/level I/O models, phase-by-phase & single-step `O(N/(tB))` PEM I/O bounds (with `k ≤ t` vs `t < k` cleanup split), sequential/in-cache bounds, Case-1 counterexamples to literal Theorem 1, and three sharp repairs of Theorem 1 |
| `SpaceAndVolume.lean` | §§4.5–4.6, App. B | Auxiliary space & sequential I/O byte-volume models, Theorem 2 (`O(kbt + log_k(n/n₀))`), strictly-in-place `O(kbt)` space bound, multi-thread stack separation, sequential I/O volume comparison (`48n` vs `84n`), and non-degenerate witnesses |

## Paper-to-Lean Theorem Mapping

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_1705_02257` |
| --- | --- |
| Branchless Eytzinger classification (§3, `main.tex:226-235`) | `classifyLoop_spec`, `classifyTree_spec`, `classifyTree_lt_of_lt`, `classifyTree_eq_of_spec` |
| Local classification & space safety (§4.1, `main.tex:261-303`) | `localClassify_flush_space_safety`, `localClassifyStep_preserves_inv`, `localClassifyRun_spec`, `localClassify_bucket_count`, `localClassify_empty_blocks_le_k` |
| Bucket delimiter rounding & single overflow block (§4.2, `main.tex:309-318`) | `bucketDelim_capacity`, `fullBlocks_le_bucketDelim_span`, `bucketDelim_end_le_div_add_one`, `bucketDelim_end_eq_div_of_dvd` |
| Empty block movement (App. A, `main.tex:680-694`) | `compactBucketSlots_length`, `compactBucketSlots_filterMap`, `compactBucketSlots_inv`, `blockPermInv_of_compacted` |
| In-place block permutation (§4.2, `main.tex:330-400`) | `w_lt_delim_of_swapBuf`, `blockPermStep_spec`, `blockPermStep_none_spec`, `blockPermRun_correct` |
| Cleanup & end-to-end partitioning (§4.3, `main.tex:403-429`) | `cleanup_slot_conservation`, `ips4oPartition_correct`, `ips4oPartition_ordered` (note: `ips4oPartition` is a specification-level bucket-filter assembly matching the §4.3 postcondition, rather than an operational composition of `localClassifyRun`, `compactBucketSlots`, `blockPermRun`, and cleanup) |
| Equality buckets for identical keys (§4.4, `main.tex:432-440`) | `classifyWithEq_eq_bucket`, `classifyWithEq_nonEq_bucket`, `classifyWithEq_eq_bucket_sorted`, `classifyWithEq_le_of_lt`, `classifyWithEq_strict_of_strictMono` |
| Chernoff sampling balance & recursion depth (App. B, `main.tex:698-701`, §4.6 `main.tex:482`) | `sample_subset_low_hits_prob_le`, `sampling_balanced_prob_le`, `sampling_balanced_whp_of_log_kt`, `recursion_depth_le_log`, `parallel_recursion_depth_le_log` |
| Theorem 1 (`thm:io`, `main.tex:451-454`, App. B `main.tex:697-723`) — single step, counterexamples, and sharp repairs | `private_cache_fits`, `cleanupIO_le_of_le`, `cleanupIO_le_of_gt`, `partitionStepIO_le`, `seqPartitionStepIO_le`, `thm_io_counterexample_params_valid`, `thm_io_sequential_schedule_counterexample`, `thm_io_alpha_log_t_gap`, `thm_io_repaired_large_n`, `thm_io_repaired_large_k`, `thm_io_repaired_thread_split` |
| Sequential single-level I/O volume (§4.5 `main.tex:461-466`, App. B `main.tex:725-737`) | `is4oIOVolume_eq`, `s3sortIOVolume_eq`, `s3sortIOVolume_ne_86`, `s3sortIOVolume_lt_two_mul_is4o`, `s3sortIOVolume_ratio` |
| Theorem 2 (`thm:space`, `main.tex:470-472`, App. B `main.tex:744-751`) | `thm_space_working_memory`, `thm_space_additional_bound`, `thm_space_multithread_stack`, `multithread_stack_not_O_single_stack` |
| Strictly in-place recursion elimination (§4.6, `main.tex:479-495`) | `searchNextLargest_spec`, `markBucketMax_spec`, `strictlyInPlaceSort_correct`, `thm_space_strictly_in_place` |
| Non-degenerate joint-hypothesis witnesses | `witness_pem_hypotheses`, `witness_pem_large_k`, `witness_algorithmic_pipeline` |

## Formalization Notes

Three mathematical discrepancies in `arXiv:1705.02257` were identified during formalization; each is repairable and documented below with compiling counterexamples and sharp repaired theorems under standard Lean axioms.

1. **Multi-level parallel PEM I/O overhead and oversampling factor in Theorem 1 (`thm:io`, `main.tex:451-454`; proof in Appendix B, `main.tex:697-723`):**
   - *Sequential-subproblem parallel schedule (`main.tex:243-244` vs. `main.tex:705-722`):* Section 4 (`main.tex:243-244`) specifies that all subproblems of size at least $\beta n / t$ are partitioned one after another using all $t$ threads in parallel. Appendix B (`main.tex:705-722`) bounds a single parallel partitioning step's fixed overhead ($O(\max(k, t) \cdot t)$ I/Os from cleanup and block-permutation termination) by $O(n / (tB))$ using $n = \Omega(\max(k, t) t^2 B)$, which holds for a single subproblem of size $n$ (`Papers.arxiv_1705_02257.partitionStepIO_le`). However, when $k = 2$, $t = \beta \cdot 2^r$, $b = tB$, $M = 40 ktB$, $n_0 = M$, $\alpha = \lfloor \log_2 t \rfloor + 2$, and $n = 100 \max(k, t) t^2 B$ (`thm_io_counterexample_params_valid`), depth $r$ has $s = 2^r = t / \beta$ perfectly balanced subproblems of exact size $N = \beta n / t$. Executing each with all $t$ threads incurs at least $\Omega(t^2)$ cleanup I/Os per subproblem (even from the physical half-full distribution buffers moved sequentially by one thread for bucket 0, `main.tex:409-417`), totaling $\Omega(t^3 / \beta)$ I/Os on level $r$ alone and strictly exceeding $C \cdot \frac{n}{tB} \log_k \frac{n}{n_0} = O(t^2 \log t)$ for every constant $C$ as $r \to \infty$ (`Papers.arxiv_1705_02257.thm_io_sequential_schedule_counterexample`).
   - *Oversampling factor (`main.tex:452` vs. `main.tex:699`):* Theorem 1 states $\alpha \in \Omega(\log t) \cap O(t)$, while Appendix B (`main.tex:699`) uses $\alpha = \Omega(\log(kt))$ to union-bound over $k$ buckets. For any fixed $t \ge 1$ and constants $c > 0$, $C_{\mathrm{hi}}$, choosing $k$ sufficiently large makes $\Omega(\log(kt)) \cap O(t)$ empty (`Papers.arxiv_1705_02257.thm_io_alpha_log_t_gap`), so joint satisfiability implicitly requires $\log k = O(t)$.
   - *Sharp repairs:* We prove three repaired multi-level PEM I/O theorems achieving $O\bigl(\frac{n}{tB}(\log_k \frac{n}{n_0} + 1)\bigr)$ block transfers. In all three theorems, the multi-level schedule lists (`parLevels`, `seqLevels`, `inCacheLeaves`, `parentCount`) are abstract deterministic inputs satisfying balanced-level invariants rather than coupled to an end-to-end randomized multi-level execution:
     - `Papers.arxiv_1705_02257.thm_io_repaired_large_n`: preserves the literal sequential-subproblem schedule under $n = \Omega(\max(k, t) t^3 B / \beta)$ and $\alpha \in \Omega(\log(kt)) \cap O(t)$, and bundles the single-step Chernoff w.h.p. balance bound;
     - `Papers.arxiv_1705_02257.thm_io_repaired_large_k`: deterministic bound given balanced recursion levels, preserving the original $n = \Omega(\max(k, t) t^2 B)$ in the large-bucket regime $3t \le 2 \beta k$ (at most one parallel level; pairs with `sampling_balanced_whp_of_log_kt` when $\alpha = \Omega(\log(kt))$);
     - `Papers.arxiv_1705_02257.thm_io_repaired_thread_split`: deterministic bound given balanced recursion levels, preserving the original $n = \Omega(\max(k, t) t^2 B)$ when $s$ concurrent subproblems partition the $t$ threads into teams of $\lfloor t/s \rfloor$ threads with scaled buffer blocks $\lfloor b/s \rfloor$ (pairs with `sampling_balanced_whp_of_log_kt` when $\alpha = \Omega(\log(kt))$).

2. **Itemized sequential single-level I/O byte volume of s$^3$-sort (`main.tex:463-464`, `main.tex:725-737`):**
   - Appendix B (`main.tex:726-735`) itemizes the single-level I/O volume of s$^3$-sort (ignoring associativity misses) as $16n$ (base case) $+ 24n$ (distribution) $+ 2n$ (oracle sequence) $+ 16n$ (copy-back) $+ 9n$ (OS zeroing) $+ 17n$ (allocate misses). These sum to $84n$ bytes (`Papers.arxiv_1705_02257.s3sortIOVolume_eq`), rather than $86n$ (`main.tex:464`, `main.tex:737`; `s3sortIOVolume_ne_86`). Consequently, the ratio relative to IS$^4$o's $48n$ bytes (`is4oIOVolume_eq`) is $84/48 = 7/4 = 1.75$ (`s3sortIOVolume_ratio`), which matches "almost twice" on `main.tex:464` and is strictly less than $2 \times 48n = 96n$ (`s3sortIOVolume_lt_two_mul_is4o`), correcting "more than twice" on `main.tex:737`.

3. **Single-stack vs. per-thread recursion stacks in Theorem 2 (`thm:space`, `main.tex:470-472`, `main.tex:744-751`):**
   - Theorem 2 proves additional space $O(kbt + \log_k(n/n_0))$ (`Papers.arxiv_1705_02257.thm_space_additional_bound`) when a single $O(1)$-per-frame recursion stack of depth $O(\log_k(n/n_0))$ is charged. When all $t$ threads execute sequential subproblems concurrently using independent recursion stacks, the additional space is $O(kbt + t \log_k(n/n_0))$ (`thm_space_multithread_stack`), which is strictly larger than $O(kbt + \log_k(n/n_0))$ when $t$ and $\log_k(n/n_0)$ grow independently (`multithread_stack_not_O_single_stack`). Applying the Section 4.6 bucket-marking recursion elimination (`strictlyInPlaceSort_correct`) to sequential subproblems removes the dependence on $n$ altogether and yields $O(kbt)$ total additional space (`thm_space_strictly_in_place`).
