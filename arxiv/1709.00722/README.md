# Faster Concurrent Range Queries with Contention Adapting Search Trees Using Immutable Data

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kjell Winblad, *"Faster Concurrent Range Queries with Contention Adapting Search Trees Using Immutable Data"* (`arXiv:1709.00722`, ICCSW 2017).

All declarations live inside `namespace Papers.arxiv_1709_00722`, are re-exported by [`Papers/arxiv_1709_00722.lean`](Papers/arxiv_1709_00722/), and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Faster Concurrent Range Queries with Contention Adapting Search Trees Using Immutable Data*
- **Author(s)**: Kjell Winblad
- **Copyright**: \Copyright{Kjell Winblad}
- **Source**: https://arxiv.org/abs/1709.00722 (`arXiv:1709.00722v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the algorithms, structural invariants, synchronization guarantees, linearizability proof, sequential immutable treap and fat-leaf treap data structures, critical-section decoupling property, and contention-statistics range-query heuristic of `arXiv:1709.00722` (Sections 1–5 and the `Im-Tr-CA` parameters in Section 6). Empirical Java throughput benchmarks, hardware plots, and measurement tables (Section 6 Figures 3–4, Table 1, and Appendices A–B) are experimental evaluations rather than mathematical theorems and are out of scope.

The formalization builds directly on upstream concurrent-object and data-structure infrastructure:

- `Cslib.Foundations.Semantics.LTS.Basic`: `Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.TrInv`, and `Cslib.LTS.mtrInv_of_trInv` for labeled transition systems and reachability invariants.
- `CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.{Basic,CallIndex,Nonblocking}`: `Event`, `History`, `SeqSpec`, `SeqSpec.ofMachine`, `IsLinearizable`, `IsSequentiallyConsistent`, `IsLinearizable.isSequentiallyConsistent`, and the forward-simulation extension lemmas (`History.append_pending_inv_extension`, `History.linearize_pending_in_extension`, `History.flush_resp_from_extension`).
- `CslibFrontier.DataStructure.SearchTree.Basic`: `Cslib.DataStructure.SearchTree.insert` on `Mathlib`'s `Tree` carrier for the immutable BST path-copying allocation bound.
- `Mathlib`: finite sets, sorting (`Finset.sort`), and standard algebraic/order structures.

## Module Structure

- [`OrderedSetSpec.lean`](Papers/arxiv_1709_00722/OrderedSetSpec.lean): Sequential ordered-set specification with range queries (`orderedSetSeqSpec`), abstract `ImmutableOrderedSet` interface, immutable BST path-copying bound (`bstInsertCopies_le_height_add_one`), and coarse-grained single-reference CAS linearizability (`coarseLTS_linearizable`).
- [`SeqLock.lean`](Papers/arxiv_1709_00722/SeqLock.lean): Sequence locks (`SeqLockState`), protected shared cells (`ProtectedCell`), optimistic single- and multi-node snapshot guarantees (`seqlock_no_writer_between`, `seqlock_multi_snapshot`), and shared read-mode lock stability (`readLock_held_data_stable`).
- [`ImmutableTreap.lean`](Papers/arxiv_1709_00722/ImmutableTreap.lean): Purely functional immutable treap (`Treap`, `ValidTreap`) with `lookup`, `split`, `join`, `insert`, `remove`, pruned `rangeQuery`, node-visit bounds (`r ≤ visits ≤ 2 * height + r`), and `ValidTreap.immutableOrderedSet`.
- [`FatLeafTreap.lean`](Papers/arxiv_1709_00722/FatLeafTreap.lean): Fat-leaf immutable treap (`FatTreap`, `ValidFatTreap`) storing sorted leaf arrays of bounded capacity `fatLeafCapacity = 64` and `imTrCAFatTreap`.
- [`CATreeRouting.lean`](Papers/arxiv_1709_00722/CATreeRouting.lean): Binary routing tree (`RoutingTree`), half-open key intervals (`KeyInterval`), adjacency alignment, contiguous range-query coverage (`contiguousCover_rangeQuery_eq`), high-contention `splitBase`, general binary-tree low-contention `RoutingJoin`, and contention-statistics range-query decrement analysis (`originalCATreeParams` vs. `optimizedCATreeParams`).
- [`ConcurrentCATree.lean`](Papers/arxiv_1709_00722/ConcurrentCATree.lean) & [`ConcurrentCATreeInvariants.lean`](Papers/arxiv_1709_00722/ConcurrentCATreeInvariants.lean): Concurrent optimized CA tree transition system `caTreeLTS`, global structural/lock/interval invariants (`CATreeState.WellFormed`, `CATreeStep.wellFormed`), sequence-lock transition bridge (`CATreeStep.nodeCell_protectedStep`), and logical-map preservation.
- [`TraceSnapshot.lean`](Papers/arxiv_1709_00722/TraceSnapshot.lean): Finite indexed execution traces (`CATreeTrace`), prophecy validation predicates (`WillValidateLookup`, `WillValidateRange`), and post-critical-section immutable traversal equivalence (`optRange_deferred_traversal_eq_snapshot`, `lockRange_deferred_traversal_eq_snapshot`).
- [`Linearizability.lean`](Papers/arxiv_1709_00722/Linearizability.lean): Prophecy-variable forward simulation proving Herlihy–Wing linearizability (`optimizedCATree_linearizable`) and sequential consistency (`optimizedCATree_sequentiallyConsistent`) for any `ImmutableOrderedSet` and any `ContentionParams`.
- [`MainTheorems.lean`](Papers/arxiv_1709_00722/MainTheorems.lean): End-to-end instantiations (`treapCATree_linearizable`, `imTrCA_linearizable`), critical-section decoupling (`critical_section_reads_independent_of_range_size`), and a concrete multi-threaded `Im-Tr-CA` concurrent execution witness (`optimizedCATree_nondegenerate_witness`).

## Formalized Results

All line numbers refer to `main.tex` (`arXiv:1709.00722`).

| Source section (`main.tex`) | Mathematical claim / algorithm | Lean declaration(s) in `Papers.arxiv_1709_00722` |
| :--- | :--- | :--- |
| §1 (L64–66, Footnotes 1–4) | Concurrent ordered-set sequential specification (`lookup`, `insert`, `remove`, `rangeQuery`) | `OrderedMap`, `OrderedSetOp`, `OrderedSetResp`, `orderedSetSeqSpec`, `orderedSetSeqSpec_isTotal` |
| §1 (L70–72) | Immutable BST insertion copies only nodes along the search path (`≤ height + 1`) | `bstInsertCopies`, `bstInsertCopies_le_height_add_one` |
| §1 (L74–76) | Linearizability of coarse-grained single mutable reference + CAS concurrent ordered set | `coarseLTS`, `coarseLTS_linearizable`, `coarseLTS_nondegenerate_witness` |
| §2 (L95–106, Fig. 1) | CA tree routing invariant (`< r` left, `≥ r` right), disjoint base-node interval partition, point search | `KeyInterval`, `RoutingTree`, `RoutingTree.search_spec`, `RoutingTree.unique_mem_baseIntervals_of_contains` |
| §2 (L108–112, Fig. 2) | High-contention `split` and general binary-tree low-contention `join` preserve routing order and logical map | `RoutingTree.splitBase`, `RoutingTree.wellOrdered_splitBase`, `RoutingTree.logicalMap_splitBase`, `RoutingTree.RoutingJoin`, `RoutingTree.RoutingJoin.spec`, `RoutingTree.logicalMap_joinAdjacent` |
| §2 (L113) | Contiguous base-node traversal computes exact global range query | `RoutingTree.adjacent_of_hi_contains`, `RoutingTree.contiguousCover_rangeQuery_eq` |
| §2 (L115–120) | Sequence lock guarantee (matching even sequence numbers imply no intervening writer), multi-node optimistic snapshot, and shared read-mode lock fallback | `SeqLockState`, `ProtectedCell`, `seqlock_no_writer_between`, `seqlock_multi_snapshot`, `readLock_held_data_stable`, `seqlock_nondegenerate_witness` |
| §3 (L145–155) | Copying immutable references in base-node critical sections / sequence-lock windows and traversing them after unlock or validation preserves Herlihy–Wing linearizability | `caTreeLTS`, `CATreeStep.wellFormed`, `optRange_deferred_traversal_eq_snapshot`, `lockRange_deferred_traversal_eq_snapshot`, `optLookup_snapshot_eq`, `lockLookup_snapshot_eq`, `optimizedCATree_linearizable`, `optimizedCATree_sequentiallyConsistent` |
| §3 (L152–153), §5 (L195–196) | Critical-section decoupling: critical-section shared reads can be `1` (independent of range size `r`) while sequential traversal requires `≥ r` node visits | `rangeCriticalSectionReads`, `Treap.length_rangeQuery_le_visits`, `critical_section_reads_independent_of_range_size` |
| §4 (L158–161) | Purely functional immutable treap (`lookup`, `insert`, `remove`, `rangeQuery`, `split`, `join`) with `O(height + r)` range-query visits | `Treap`, `ValidTreap`, `Treap.isValid_{split,join,insert,remove}`, `Treap.toMap_{split,join,insert,remove}`, `Treap.rangeQuery_eq_toMap`, `Treap.rangeQueryVisits_le_two_mul_height_add_length`, `ValidTreap.immutableOrderedSet`, `treapCATree_linearizable` |
| §4 (L162), §6 (L203) | Fat-leaf immutable treap with bounded leaf array capacity `k = 64` (`Im-Tr-CA`) | `fatLeafCapacity`, `FatTreap`, `ValidFatTreap`, `FatTreap.isValid_{split,join,insert,remove}`, `imTrCAFatTreap`, `imTrCA_linearizable`, `optimizedCATree_nondegenerate_witness` |
| §4 (L164–169) | Contention-statistics range-query decrement heuristic (`Δ = 100` vs. original `Δ = 1`) reaches join threshold strictly faster | `ContentionParams`, `originalCATreeParams`, `optimizedCATreeParams`, `rangeQueriesToJoinThreshold_spec`, `optimized_rangeQuery_faster_join_adaptation` |

## Formalization Notes

- **Prose presentation in the source paper**: `arXiv:1709.00722` is a systems/concurrency paper presenting its algorithms, correctness arguments (Section 3, line 155), and complexity observations in prose rather than formal theorem environments. Each mathematical claim in Sections 1–5 (and the `Im-Tr-CA` parameters from Section 6) has been stated and proved directly against the source text.
- **Immutable treap priorities**: Section 4 (line 160) cites Seidel and Aragon (1996) for randomized expected $O(\log n)$ height of treaps. In `ImmutableTreap.lean` and `FatLeafTreap.lean`, priorities are parameterized by an arbitrary function `prioOf : K → ℕ`, yielding unconditional structural correctness (BST + max-heap invariants), exact algebraic semantics for `lookup`/`insert`/`remove`/`rangeQuery`/`split`/`join`, and deterministic height-parameterized visit bounds `r ≤ visits ≤ 2 * height + r`.
- **Contention thresholds**: Section 4 (line 169) specifies the range-query statistics decrement (`100` vs. `1`) while noting that the low/high contention thresholds follow earlier CA tree work. Accordingly, `originalCATreeParams`, `optimizedCATreeParams`, and `imTrCA_linearizable` are parameterized over arbitrary thresholds `loThresh hiThresh : ℤ`, and `optimizedCATree_linearizable` holds for all `ContentionParams`.
- **Liveness properties**: Section 2 (line 122) defers detailed deadlock-freedom and livelock-freedom arguments to earlier CA tree papers (`[CATreeISPDC, CATreeLCPC]`). This formalization focuses on the safety, linearizability, sequential-consistency, data-structure, and critical-section complexity properties established in `arXiv:1709.00722`.
