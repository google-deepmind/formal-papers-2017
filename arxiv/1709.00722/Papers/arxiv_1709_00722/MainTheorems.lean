module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kjell Winblad, "Faster Concurrent Range
   Queries with Contention Adapting Search Trees Using Immutable Data", arXiv:1709.00722,
   https://arxiv.org/abs/1709.00722. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_00722.FatLeafTreap
public import Papers.arxiv_1709_00722.ImmutableTreap
public import Papers.arxiv_1709_00722.Linearizability

/-!
# End-to-End Instantiations, Critical-Section Decoupling, and Multi-Threaded Witnesses

Connects the generic linearizability proof (`Linearizability.lean`) to the concrete immutable
sequential data structures and contention parameters of `arXiv:1709.00722` (Sections 3, 4, 5, and
6), proves the critical-section decoupling theorem, and exhibits a non-degenerate multi-threaded
concurrent execution witness.

## Main definitions

* `Papers.arxiv_1709_00722.rangeCriticalSectionReads`: counts the base-node reference copies /
  lock acquisitions performed by thread `p` inside range-query critical sections along a trace.

## Main results

* `Papers.arxiv_1709_00722.treapCATree_linearizable`: end-to-end Herlihy–Wing linearizability
  of the immutable-treap-backed CA tree (Section 4, lines 158–161).
* `Papers.arxiv_1709_00722.imTrCA_linearizable`: end-to-end Herlihy–Wing linearizability of
  `Im-Tr-CA`, the `k = 64` fat-leaf immutable treap CA tree with the range-query contention
  decrement `100` (Section 4, lines 162–170; Section 6, line 203).
* `Papers.arxiv_1709_00722.critical_section_reads_independent_of_range_size`: for every range
  size `r ≥ 1`, there exists a reachable state of the immutable-treap CA tree storing `r` items in
  `[0, r - 1]` where an optimistic range query performs **only `1` base-node reference read** inside
  its critical section (independent of `r`) while returning all `r` items, whereas in-critical-
  section traversal of the treap requires at least `r` node visits (Section 3, lines 152–153;
  Section 5, lines 195–196).
* `Papers.arxiv_1709_00722.optimizedCATree_nondegenerate_witness`: concrete multi-threaded
  execution of `Im-Tr-CA` exercising concurrent `insert`, high-contention `split`, multi-base-node
  optimistic `rangeQuery` with step-by-step sequence-lock validation, a concurrent post-validation
  mutation interleaved before `localRangeEval`, and low-contention `join`.
-/

public section

namespace Papers.arxiv_1709_00722

open Cslib Cslib.Distributed.ConcurrentObjects

/-! ### Concrete end-to-end linearizability instantiations (Section 4 & Section 6) -/

/-- **End-to-End Linearizability of the Immutable-Treap CA Tree** (Sections 3 & 4 of
`arXiv:1709.00722`): instantiates `optimizedCATree_linearizable` with the verified purely
functional treap `ValidTreap.immutableOrderedSet`. -/
theorem treapCATree_linearizable {P K V : Type*} [DecidableEq P] [LinearOrder K]
    (prioOf : K → ℕ) (params : ContentionParams)
    {tr : List (CAAction P K V)} {st : CATreeState P K V (ValidTreap K V)}
    (hreach : (caTreeLTS (ValidTreap.immutableOrderedSet K V prioOf) params).MTr
      (caTreeInit (ValidTreap.immutableOrderedSet K V prioOf)) tr st) :
    IsLinearizable (fun _ : Unit ↦ orderedSetSeqSpec P K V) st.history :=
  optimizedCATree_linearizable (ValidTreap.immutableOrderedSet K V prioOf) params hreach

/-- **End-to-End Linearizability of `Im-Tr-CA`** (Section 4, lines 162–170; Section 6, line 203 of
`arXiv:1709.00722`): instantiates `optimizedCATree_linearizable` with the `k = 64` fat-leaf
immutable treap `imTrCAFatTreap` and the optimized range-query contention-statistics decrement
`optimizedCATreeParams` (`rangeQueryDecrement = 100`). -/
theorem imTrCA_linearizable {P K V : Type*} [DecidableEq P] [LinearOrder K]
    (prioOf : K → ℕ) (loThresh hiThresh : ℤ)
    {tr : List (CAAction P K V)}
    {st : CATreeState P K V (ValidFatTreap K V fatLeafCapacity)}
    (hreach : (caTreeLTS (imTrCAFatTreap K V prioOf)
      (optimizedCATreeParams loThresh hiThresh)).MTr
      (caTreeInit (imTrCAFatTreap K V prioOf)) tr st) :
    IsLinearizable (fun _ : Unit ↦ orderedSetSeqSpec P K V) st.history :=
  optimizedCATree_linearizable (imTrCAFatTreap K V prioOf)
    (optimizedCATreeParams loThresh hiThresh) hreach

/-! ### Critical-section decoupling theorem (Section 3, L152–153; Section 5, L195–196) -/

/-- Number of base-node reference reads / lock acquisitions performed by thread `p` inside
range-query critical sections (optimistic scan window or read-mode lock window) along trace `tr`.
Pure post-critical-section `localRangeEval` contributes `0`. -/
def rangeCriticalSectionReads {P K V : Type*} [DecidableEq P] (p : P) :
    List (CAAction P K V) → ℕ
  | [] => 0
  | a :: rest =>
    let here := match a with
      | .optRangeScanFirst q _ | .optRangeScanNext q _
      | .lockRangeAcquireFirst q _ | .lockRangeAcquireNext q _ => if q = p then 1 else 0
      | _ => 0
    here + rangeCriticalSectionReads p rest

@[simp] theorem rangeCriticalSectionReads_nil {P K V : Type*} [DecidableEq P] (p : P) :
    rangeCriticalSectionReads (K := K) (V := V) p [] = 0 := by rfl

theorem rangeCriticalSectionReads_append {P K V : Type*} [DecidableEq P] (p : P)
    (l₁ l₂ : List (CAAction P K V)) :
    rangeCriticalSectionReads p (l₁ ++ l₂) =
      rangeCriticalSectionReads p l₁ + rangeCriticalSectionReads p l₂ := by
  induction l₁ with
  | nil => simp [rangeCriticalSectionReads]
  | cons a rest ih =>
    simp only [List.cons_append, rangeCriticalSectionReads, ih, Nat.add_assoc]

private theorem mtr_trans {S L : Type*} {lts : LTS S L} {s₁ s₂ s₃ : S} {tr₁ tr₂ : List L}
    (h₁ : lts.MTr s₁ tr₁ s₂) (h₂ : lts.MTr s₂ tr₂ s₃) :
    lts.MTr s₁ (tr₁ ++ tr₂) s₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | stepL hs _ ih => exact .stepL hs (ih h₂)

private theorem caTreeLTS_stepL {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams}
    {s₁ s₂ s₃ : CATreeState P K V S} {a : CAAction P K V} {tr : List (CAAction P K V)}
    (h : CATreeStep imm params s₁ a s₂)
    (htr : (caTreeLTS imm params).MTr s₂ tr s₃) :
    (caTreeLTS imm params).MTr s₁ (a :: tr) s₃ :=
  .stepL ((caTreeLTS_tr imm params s₁ s₂ a).mpr h) htr

/-- Helper: inserting `(0, 0), …, (r - 1, r - 1)` sequentially via thread `false` into base node `0`
yields a reachable state of `caTreeLTS imm params` with single valid base node `0`, even sequence
number `2 * r`, idle threads, and exact keys `{0, …, r - 1}` in base node `0`. -/
private theorem reach_insert_prefix {S : Type*} (imm : ImmutableOrderedSet ℕ ℕ S)
    (params : ContentionParams) (r : ℕ) :
    ∃ (tr : List (CAAction Bool ℕ ℕ)) (st : CATreeState Bool ℕ ℕ S) (nd : BaseNode Bool ℕ ℕ S),
      (caTreeLTS imm params).MTr (caTreeInit imm) tr st ∧
      rangeCriticalSectionReads true tr = 0 ∧
      st.tree = .base 0 ∧
      st.nodes 0 = some nd ∧
      nd.valid = true ∧
      nd.interval = KeyInterval.univ ∧
      nd.lock.seq = 2 * r ∧
      nd.lock.writer = none ∧
      (∀ q, nd.lock.readers q = 0) ∧
      st.proc false = .idle ∧
      st.proc true = .idle ∧
      (∀ k, (imm.toMap nd.ref).lookup k = if k < r then some k else none) := by
  induction r with
  | zero =>
    let nd₀ : BaseNode Bool ℕ ℕ S :=
      { ref := imm.empty, interval := KeyInterval.univ, valid := true,
        lock := SeqLockState.init (LockOwner Bool), stats := 0 }
    refine ⟨[], caTreeInit imm, nd₀, .refl, rfl, caTreeInit_tree imm,
      by simp [caTreeInit_nodes, nd₀], rfl, rfl, rfl, rfl, fun _ ↦ rfl,
      caTreeInit_proc imm false, caTreeInit_proc imm true, fun k ↦ ?_⟩
    simp [nd₀, imm.toMap_empty]
  | succ r ih =>
    obtain ⟨tr, st, nd, hreach, hreads, htree, hnd, hval, hint, hseq, hnow, hnor,
      hpf, hpt, hlu⟩ := ih
    let s1 : CATreeState Bool ℕ ℕ S :=
      { st with
        proc := Function.update st.proc false (.updSeek (.insert r r))
        history := st.history ++ [.inv false () (.insert r r)] }
    let s2 : CATreeState Bool ℕ ℕ S :=
      { s1 with
        nodes := s1.mapNode 0 fun n ↦
          { n with
            lock :=
              { seq := n.lock.seq + 1, writer := some (.client false), readers := n.lock.readers }
            stats := updateStatsOnLock n.stats false }
        proc := Function.update s1.proc false (.updLocked (.insert r r) 0) }
    let nd2 : BaseNode Bool ℕ ℕ S :=
      { nd with
        lock :=
          { seq := nd.lock.seq + 1, writer := some (.client false), readers := nd.lock.readers }
        stats := updateStatsOnLock nd.stats false }
    let s3 : CATreeState Bool ℕ ℕ S :=
      { s2 with
        nodes := s2.mapNode 0 fun n ↦
          { n with ref := (UpdateKind.insert r r |>.applyImm imm n.ref).1 }
        proc := Function.update s2.proc false
          (.updUnlock 0 (UpdateKind.insert r r |>.applyImm imm nd2.ref).2) }
    let nd3 : BaseNode Bool ℕ ℕ S :=
      { nd2 with ref := (UpdateKind.insert r r |>.applyImm imm nd2.ref).1 }
    let s4 : CATreeState Bool ℕ ℕ S :=
      { s3 with
        nodes := s3.mapNode 0 fun n ↦
          { n with lock := { seq := n.lock.seq + 1, writer := none, readers := n.lock.readers } }
        proc := Function.update s3.proc false
          (.readyResp (UpdateKind.insert r r |>.applyImm imm nd2.ref).2) }
    let nd4 : BaseNode Bool ℕ ℕ S :=
      { nd3 with lock := { seq := nd3.lock.seq + 1, writer := none, readers := nd3.lock.readers } }
    let s5 : CATreeState Bool ℕ ℕ S :=
      { s4 with
        proc := Function.update s4.proc false .idle
        history := s4.history ++
          [.resp false () (UpdateKind.insert r r |>.applyImm imm nd2.ref).2] }
    have hs2_nd : s2.nodes 0 = some nd2 := by
      simp [s2, s1, CATreeState.mapNode_eq, hnd, nd2]
    have hs3_nd : s3.nodes 0 = some nd3 := by
      simp [s3, CATreeState.mapNode_eq, hs2_nd, nd3]
    have hs4_nd : s4.nodes 0 = some nd4 := by
      simp [s4, CATreeState.mapNode_eq, hs3_nd, nd4]
    have h01 : CATreeStep imm params st (.invoke false (.insert r r)) s1 :=
      CATreeStep.invoke_insert st false r r hpf
    have h12 : CATreeStep imm params s1 (.updAcquire false 0 false) s2 :=
      CATreeStep.upd_acquire s1 false (.insert r r) 0 nd false
        (by simp [s1]) (by simp [s1, htree]) hnd hnow hnor
    have h23 : CATreeStep imm params s2 (.updCommit false) s3 :=
      CATreeStep.upd_commit s2 false (.insert r r) 0 nd2
        (by simp [s2]) hs2_nd rfl hval
        (by simpa [nd2, hint] using KeyInterval.contains_univ r)
    have h34 : CATreeStep imm params s3 (.updRelease false) s4 :=
      CATreeStep.upd_release s3 false 0 (UpdateKind.insert r r |>.applyImm imm nd2.ref).2 nd3
        (by simp [s3]) hs3_nd rfl
    have h45 : CATreeStep imm params s4 (.respond false) s5 :=
      CATreeStep.respond s4 false (UpdateKind.insert r r |>.applyImm imm nd2.ref).2 (by simp [s4])
    have hstep5 : (caTreeLTS imm params).MTr st
        [.invoke false (.insert r r), .updAcquire false 0 false, .updCommit false,
         .updRelease false, .respond false] s5 :=
      caTreeLTS_stepL h01 (caTreeLTS_stepL h12 (caTreeLTS_stepL h23
        (caTreeLTS_stepL h34 (caTreeLTS_stepL h45 .refl))))
    refine ⟨tr ++ [.invoke false (.insert r r), .updAcquire false 0 false, .updCommit false,
        .updRelease false, .respond false],
      s5, nd4, mtr_trans hreach hstep5, ?_, by simp [s5, s4, s3, s2, s1, htree],
      hs4_nd, hval, hint, by simp [nd4, nd3, nd2, hseq]; omega, rfl, hnor,
      by simp [s5], by simp [s5, s4, s3, s2, s1, hpt], fun k ↦ ?_⟩
    · rw [rangeCriticalSectionReads_append, hreads]; rfl
    · simp only [nd4, nd3, nd2, UpdateKind.applyImm_insert, imm.toMap_insert,
        OrderedMap.lookup_insert, hlu]
      split_ifs with h1 h2 h3 h4 <;> first | (subst h1; rfl) | rfl | omega

/-- **Critical-Section Decoupling Theorem** (Section 3, lines 152–153; Section 5, lines 195–196 of
`arXiv:1709.00722`): for **every** range size `r ≥ 1` and priority assignment `prioOf`, there
exists a reachable execution `tr` of the immutable-treap CA tree containing `r` items in
`[0, r - 1]` where thread `true` completes an optimistic range query `[0, r - 1]` performing
**only `1` base-node reference copy inside the critical section** (`rangeCriticalSectionReads = 1`,
completely independent of `r`) and returning all `r` items via post-validation local immutable
traversal, whereas traversing the immutable treap directly inside the critical section requires
**at least `r` node visits** (`r ≤ ref.tree.rangeQueryVisits 0 (r - 1)`). -/
theorem critical_section_reads_independent_of_range_size (prioOf : ℕ → ℕ)
    (params : ContentionParams) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (tr : List (CAAction Bool ℕ ℕ))
      (st : CATreeState Bool ℕ ℕ (ValidTreap ℕ ℕ))
      (ref : ValidTreap ℕ ℕ)
      (res : List (ℕ × ℕ)),
      (caTreeLTS (ValidTreap.immutableOrderedSet ℕ ℕ prioOf) params).MTr
        (caTreeInit (ValidTreap.immutableOrderedSet ℕ ℕ prioOf)) tr st ∧
      rangeCriticalSectionReads true tr = 1 ∧
      Event.resp true () (OrderedSetResp.rangeResp res) ∈ st.history ∧
      res.length = r ∧
      r ≤ ref.tree.rangeQueryVisits 0 (r - 1) ∧
      IsLinearizable (fun _ : Unit ↦ orderedSetSeqSpec Bool ℕ ℕ) st.history := by
  let imm := ValidTreap.immutableOrderedSet ℕ ℕ prioOf
  obtain ⟨tr₀, st₀, nd, hreach₀, hreads₀, htree, hnd, hval, hint, hseq, _, _, _, hpt, hlu⟩ :=
    reach_insert_prefix imm params r
  let sb : ScannedBase ℕ (ValidTreap ℕ ℕ) := ⟨0, nd.interval, nd.lock.seq, nd.ref⟩
  let q1 : CATreeState Bool ℕ ℕ (ValidTreap ℕ ℕ) :=
    { st₀ with
      proc := Function.update st₀.proc true (.optRangeScan 0 (r - 1) [])
      history := st₀.history ++ [.inv true () (.rangeQuery 0 (r - 1))] }
  let q2 : CATreeState Bool ℕ ℕ (ValidTreap ℕ ℕ) :=
    { q1 with proc := Function.update q1.proc true (.optRangeScan 0 (r - 1) [sb]) }
  let q3 : CATreeState Bool ℕ ℕ (ValidTreap ℕ ℕ) :=
    { q2 with proc := Function.update q2.proc true (.optRangeValidate 0 (r - 1) [sb] 0) }
  let q4 : CATreeState Bool ℕ ℕ (ValidTreap ℕ ℕ) :=
    { q3 with proc := Function.update q3.proc true (.optRangeValidate 0 (r - 1) [sb] 1) }
  let q5 : CATreeState Bool ℕ ℕ (ValidTreap ℕ ℕ) :=
    { q4 with proc := Function.update q4.proc true (.localRange 0 (r - 1) [nd.ref]) }
  let res : List (ℕ × ℕ) := ([nd.ref] : List (ValidTreap ℕ ℕ)).flatMap (imm.rangeQuery 0 (r - 1))
  let q6 : CATreeState Bool ℕ ℕ (ValidTreap ℕ ℕ) :=
    { q5 with proc := Function.update q5.proc true (.readyResp (.rangeResp res)) }
  let q7 : CATreeState Bool ℕ ℕ (ValidTreap ℕ ℕ) :=
    { q6 with
      proc := Function.update q6.proc true .idle
      history := q6.history ++ [.resp true () (.rangeResp res)] }
  have h1 : CATreeStep imm params st₀ (.invoke true (.rangeQuery 0 (r - 1))) q1 :=
    CATreeStep.invoke_range st₀ true 0 (r - 1) hpt
  have h2 : CATreeStep imm params q1 (.optRangeScanFirst true 0) q2 :=
    CATreeStep.opt_range_scan_first q1 true 0 (r - 1) 0 nd
      (by simp [q1]) (Nat.zero_le _) (by simp [q1, htree]) hnd hval (by omega)
      (by rw [hint]; exact KeyInterval.contains_univ 0)
  have h3 : CATreeStep imm params q2 (.optRangeFinishScan true) q3 :=
    CATreeStep.opt_range_finish_scan q2 true 0 (r - 1) [sb] (by simp)
      (by simp [q2]) (Nat.zero_le _) (fun u hu ↦ by simp [sb, hint] at hu)
  have h4 : CATreeStep imm params q3 (.optRangeValidateStepOk true) q4 :=
    CATreeStep.opt_range_validate_step_ok q3 true 0 (r - 1) [sb] 0 (by simp) nd
      (by simp [q3]) hnd rfl
  have h5 : CATreeStep imm params q4 (.optRangeValidateDone true) q5 :=
    CATreeStep.opt_range_validate_done q4 true 0 (r - 1) [sb] (by simp [q4])
  have h6 : CATreeStep imm params q5 (.localRangeEval true) q6 :=
    CATreeStep.local_range_eval q5 true 0 (r - 1) [nd.ref] (by simp [q5])
  have h7 : CATreeStep imm params q6 (.respond true) q7 :=
    CATreeStep.respond q6 true (.rangeResp res) (by simp [q6])
  have htail : (caTreeLTS imm params).MTr st₀
      [.invoke true (.rangeQuery 0 (r - 1)), .optRangeScanFirst true 0,
       .optRangeFinishScan true, .optRangeValidateStepOk true,
       .optRangeValidateDone true, .localRangeEval true, .respond true] q7 :=
    caTreeLTS_stepL h1 (caTreeLTS_stepL h2 (caTreeLTS_stepL h3 (caTreeLTS_stepL h4
      (caTreeLTS_stepL h5 (caTreeLTS_stepL h6 (caTreeLTS_stepL h7 .refl))))))
  have hreach : (caTreeLTS imm params).MTr (caTreeInit imm)
      (tr₀ ++ [.invoke true (.rangeQuery 0 (r - 1)), .optRangeScanFirst true 0,
       .optRangeFinishScan true, .optRangeValidateStepOk true,
       .optRangeValidateDone true, .localRangeEval true, .respond true]) q7 :=
    mtr_trans hreach₀ htail
  have hres_eq : res = (List.range r).map fun i ↦ (i, i) := by
    have hres_rq : res = (imm.toMap nd.ref).rangeQuery 0 (r - 1) := by
      simp [res, imm.rangeQuery_eq]
    rw [hres_rq]
    refine eq_of_pairwise_fst_lt_of_mem_iff (OrderedMap.pairwise_lt_rangeQuery 0 (r - 1) _) ?_ ?_
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range
    · intro ⟨k, v⟩
      rw [OrderedMap.mem_rangeQuery_iff, List.mem_map]
      simp only [hlu, List.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hk_hi, hkv⟩
        split_ifs at hkv with hkr
        injection hkv with heq; subst heq
        exact ⟨k, hkr, rfl, rfl⟩
      · rintro ⟨i, hir, rfl, rfl⟩
        exact ⟨Nat.zero_le _, by omega, by simp [hir]⟩
  have hres_len : res.length = r := by rw [hres_eq, List.length_map, List.length_range]
  have hvisits : r ≤ nd.ref.tree.rangeQueryVisits 0 (r - 1) := by
    have hle := Treap.length_rangeQuery_le_visits 0 (r - 1) nd.ref.tree
    have htr_eq : nd.ref.tree.rangeQuery 0 (r - 1) = res := by
      simp [res, imm, ValidTreap.immutableOrderedSet_rangeQuery]
    rw [htr_eq, hres_len] at hle
    exact hle
  refine ⟨_, q7, nd.ref, res, hreach, ?_, by simp [q7], hres_len, hvisits,
    treapCATree_linearizable prioOf params hreach⟩
  rw [rangeCriticalSectionReads_append, hreads₀]
  simp [rangeCriticalSectionReads]

/-! ### Non-degenerate multi-threaded concurrent execution witness (`Im-Tr-CA`) -/

/-- **Non-degenerate Multi-Threaded Execution Witness for `Im-Tr-CA`**:
Two concurrent threads (`false` and `true`) execute on `imTrCAFatTreap ℕ String (fun k ↦ k)` with
`optimizedCATreeParams` (`fatLeafCapacity = 64`, `rangeQueryDecrement = 100`):
1. Thread `false` inserts `(2, "b")` and `(8, "h")` into base node `0`.
2. Maintenance splits base node `0` at separator `5` into valid base nodes `1` (`(-∞, 5)`) and
   `2` (`[5, +∞)`).
3. Thread `true` executes a **2-base-node optimistic range query** `[1, 9]`, scanning base nodes
   `1` and `2`, validating both sequence numbers, and entering post-validation `localRange`.
4. **Concurrently after thread `true`'s validation and BEFORE its `localRangeEval`**, thread
   `false` inserts `(3, "c")` into base node `1` (mutating base node `1`'s reference).
5. Thread `true`'s post-validation `localRangeEval` evaluates its copied immutable fat-leaf treap
   snapshots and still returns `[(2, "b"), (8, "h")]` (unaffected by `(3, "c")`).
6. Maintenance performs a low-contention `join` of base nodes `1` and `2` into base node `3`.
7. Thread `false` completes its response, yielding a verified linearizable history via
   `imTrCA_linearizable`. -/
theorem optimizedCATree_nondegenerate_witness :
    ∃ (tr : List (CAAction Bool ℕ String))
      (st : CATreeState Bool ℕ String (ValidFatTreap ℕ String fatLeafCapacity)),
      (caTreeLTS (imTrCAFatTreap ℕ String id) (optimizedCATreeParams (-1000) 1000)).MTr
        (caTreeInit (imTrCAFatTreap ℕ String id)) tr st ∧
      rangeCriticalSectionReads true tr = 2 ∧
      st.history =
        [Event.inv false () (OrderedSetOp.insert 2 "b"),
         Event.resp false () (OrderedSetResp.insertResp none),
         Event.inv false () (OrderedSetOp.insert 8 "h"),
         Event.resp false () (OrderedSetResp.insertResp none),
         Event.inv true () (OrderedSetOp.rangeQuery 1 9),
         Event.inv false () (OrderedSetOp.insert 3 "c"),
         Event.resp true () (OrderedSetResp.rangeResp [(2, "b"), (8, "h")]),
         Event.resp false () (OrderedSetResp.insertResp none)] ∧
      IsLinearizable (fun _ : Unit ↦ orderedSetSeqSpec Bool ℕ String) st.history := by
  let imm := imTrCAFatTreap ℕ String id
  let params := optimizedCATreeParams (-1000) 1000
  let S := ValidFatTreap ℕ String fatLeafCapacity
  -- Helper: run one complete insert on a given valid base node `b`
  have hsingle_ins : ∀ (st : CATreeState Bool ℕ String S) (b : ℕ) (k : ℕ) (v : String)
      (nd : BaseNode Bool ℕ String S),
      st.proc false = .idle → st.tree.search k = b → st.nodes b = some nd →
      nd.valid = true → nd.interval.contains k →
      nd.lock.writer = none → (∀ q, nd.lock.readers q = 0) →
      ∃ tr st', (caTreeLTS imm params).MTr st tr st' ∧
        rangeCriticalSectionReads true tr = 0 ∧
        st'.tree = st.tree ∧ st'.nextId = st.nextId ∧ st'.maint = st.maint ∧
        st'.proc false = .idle ∧ st'.proc true = st.proc true ∧
        st'.history = st.history ++
          [.inv false () (.insert k v), .resp false () (.insertResp (imm.lookup k nd.ref))] ∧
        st'.nodes b = some { nd with
          ref := imm.insert k v nd.ref
          lock := { nd.lock with seq := nd.lock.seq + 2 }
          stats := updateStatsOnLock nd.stats false } ∧
        (∀ x, x ≠ b → st'.nodes x = st.nodes x) := by
    intro st b k v nd hpf hrt hnd hval hcon hnow hnor
    let s1 : CATreeState Bool ℕ String S :=
      { st with
        proc := Function.update st.proc false (.updSeek (.insert k v))
        history := st.history ++ [.inv false () (.insert k v)] }
    let s2 : CATreeState Bool ℕ String S :=
      { s1 with
        nodes := s1.mapNode b fun n ↦
          { n with
            lock := { seq := n.lock.seq + 1, writer := some (.client false),
                      readers := n.lock.readers }
            stats := updateStatsOnLock n.stats false }
        proc := Function.update s1.proc false (.updLocked (.insert k v) b) }
    let nd2 : BaseNode Bool ℕ String S :=
      { nd with
        lock := { seq := nd.lock.seq + 1, writer := some (.client false),
                  readers := nd.lock.readers }
        stats := updateStatsOnLock nd.stats false }
    let s3 : CATreeState Bool ℕ String S :=
      { s2 with
        nodes := s2.mapNode b fun n ↦
          { n with ref := (UpdateKind.insert k v |>.applyImm imm n.ref).1 }
        proc := Function.update s2.proc false
          (.updUnlock b (UpdateKind.insert k v |>.applyImm imm nd2.ref).2) }
    let nd3 : BaseNode Bool ℕ String S :=
      { nd2 with ref := (UpdateKind.insert k v |>.applyImm imm nd2.ref).1 }
    let s4 : CATreeState Bool ℕ String S :=
      { s3 with
        nodes := s3.mapNode b fun n ↦
          { n with lock := { seq := n.lock.seq + 1, writer := none, readers := n.lock.readers } }
        proc := Function.update s3.proc false
          (.readyResp (UpdateKind.insert k v |>.applyImm imm nd2.ref).2) }
    let s5 : CATreeState Bool ℕ String S :=
      { s4 with
        proc := Function.update s4.proc false .idle
        history := s4.history ++
          [.resp false () (UpdateKind.insert k v |>.applyImm imm nd2.ref).2] }
    have hs2_nd : s2.nodes b = some nd2 := by simp [s2, s1, CATreeState.mapNode_eq, hnd, nd2]
    have hs3_nd : s3.nodes b = some nd3 := by simp [s3, CATreeState.mapNode_eq, hs2_nd, nd3]
    have h01 := CATreeStep.invoke_insert (imm := imm) (params := params) st false k v hpf
    have h12 := CATreeStep.upd_acquire (imm := imm) (params := params) s1 false (.insert k v) b nd
      false (by simp [s1]) (by simpa [s1] using hrt) hnd hnow hnor
    have h23 := CATreeStep.upd_commit (imm := imm) (params := params) s2 false (.insert k v) b nd2
      (by simp [s2]) hs2_nd rfl hval (by simpa [nd2] using hcon)
    have h34 := CATreeStep.upd_release (imm := imm) (params := params) s3 false b
      (UpdateKind.insert k v |>.applyImm imm nd2.ref).2 nd3 (by simp [s3]) hs3_nd rfl
    have h45 := CATreeStep.respond (imm := imm) (params := params) s4 false
      (UpdateKind.insert k v |>.applyImm imm nd2.ref).2 (by simp [s4])
    refine ⟨_, s5, caTreeLTS_stepL h01 (caTreeLTS_stepL h12 (caTreeLTS_stepL h23
        (caTreeLTS_stepL h34 (caTreeLTS_stepL h45 .refl)))),
      rfl, rfl, rfl, rfl, by simp [s5], by simp [s5, s4, s3, s2, s1], ?_, ?_, fun x hx ↦ ?_⟩
    · simp [s5, s4, s3, s2, s1, nd2]
    · simp only [s5, s4, CATreeState.mapNode_eq, ↓reduceIte, hs3_nd, Option.map_some, nd3, nd2,
        UpdateKind.applyImm_insert]
      congr 1; simp [hnow, Nat.add_assoc]
    · simp [s5, s4, s3, s2, s1, CATreeState.mapNode_eq, hx]
  -- Step A: insert (2, "b") then (8, "h") into base node 0
  let nd0 : BaseNode Bool ℕ String S :=
    { ref := imm.empty, interval := KeyInterval.univ, valid := true,
      lock := SeqLockState.init (LockOwner Bool), stats := 0 }
  obtain ⟨trA, stA, hA, hA_rd, hA_tree, hA_nid, hA_m, hA_pf, hA_pt, hA_hist, hA_nd0, _⟩ :=
    hsingle_ins (caTreeInit imm) 0 2 "b" nd0 (caTreeInit_proc imm false)
      (by simp [caTreeInit_tree]) (by simp [caTreeInit_nodes, nd0]) rfl
      (KeyInterval.contains_univ 2) rfl (fun _ ↦ rfl)
  let ndA : BaseNode Bool ℕ String S :=
    { nd0 with
      ref := imm.insert 2 "b" nd0.ref
      lock := { nd0.lock with seq := nd0.lock.seq + 2 }
      stats := updateStatsOnLock nd0.stats false }
  obtain ⟨trB, stB, hB, hB_rd, hB_tree, hB_nid, hB_m, hB_pf, hB_pt, hB_hist, hB_nd0, _⟩ :=
    hsingle_ins stA 0 8 "h" ndA hA_pf (by simp [hA_tree, caTreeInit_tree]) hA_nd0 rfl
      (KeyInterval.contains_univ 8) rfl (fun _ ↦ rfl)
  let ndB : BaseNode Bool ℕ String S :=
    { ndA with
      ref := imm.insert 8 "h" ndA.ref
      lock := { ndA.lock with seq := ndA.lock.seq + 2 }
      stats := updateStatsOnLock ndA.stats false }
  -- Step B: high-contention split of base node 0 at separator 5 -> base nodes 1 and 2
  let sp1 : CATreeState Bool ℕ String S :=
    { stB with
      nodes := stB.mapNode 0 fun n ↦
        { n with lock := { seq := n.lock.seq + 1, writer := some .maint,
                           readers := n.lock.readers } }
      maint := .splitLocked 0 }
  let ndB_lk : BaseNode Bool ℕ String S :=
    { ndB with lock := { seq := ndB.lock.seq + 1, writer := some .maint,
                         readers := ndB.lock.readers } }
  let sp2 : CATreeState Bool ℕ String S :=
    { sp1 with
      tree := sp1.tree.splitBase 0 sp1.nextId (sp1.nextId + 1) 5
      nextId := sp1.nextId + 2
      nodes := fun id ↦
        if id = sp1.nextId then some {
          ref := (imm.split 5 ndB_lk.ref).1
          interval := ndB_lk.interval.leftHalf 5
          valid := true
          lock := SeqLockState.init (LockOwner Bool)
          stats := 0
        } else if id = sp1.nextId + 1 then some {
          ref := (imm.split 5 ndB_lk.ref).2
          interval := ndB_lk.interval.rightHalf 5
          valid := true
          lock := SeqLockState.init (LockOwner Bool)
          stats := 0
        } else if id = 0 then some { ndB_lk with valid := false }
        else sp1.nodes id
      maint := .splitUnlock 0 }
  let sp3 : CATreeState Bool ℕ String S :=
    { sp2 with
      nodes := sp2.mapNode 0 fun n ↦
        { n with lock := { seq := n.lock.seq + 1, writer := none, readers := n.lock.readers } }
      maint := .idle }
  have hsp1_nd0 : sp1.nodes 0 = some ndB_lk := by
    simp [sp1, CATreeState.mapNode_eq, hB_nd0, ndB_lk, ndB]
  have hsp2_nd0 : sp2.nodes 0 = some { ndB_lk with valid := false } := by
    simp [sp2, sp1, hB_nid, hA_nid, caTreeInit_nextId]
  have hS1 := CATreeStep.split_acquire (imm := imm) (params := params) stB 0 ndB
    (by simp [hB_m, hA_m, caTreeInit_maint]) hB_nd0 rfl rfl (fun _ ↦ rfl)
  have hS2 := CATreeStep.split_commit (imm := imm) (params := params) sp1 0 5 ndB_lk
    rfl hsp1_nd0 rfl rfl (KeyInterval.strictContains_univ 5)
  have hS3 := CATreeStep.split_release (imm := imm) (params := params) sp2 0
    { ndB_lk with valid := false } rfl hsp2_nd0 rfl
  have hSplit : (caTreeLTS imm params).MTr stB [.splitAcquire 0, .splitCommit 5, .splitRelease]
      sp3 := caTreeLTS_stepL hS1 (caTreeLTS_stepL hS2 (caTreeLTS_stepL hS3 .refl))
  have hsp3_tree : sp3.tree = .route 5 (.base 1) (.base 2) := by
    simp [sp3, sp2, sp1, hB_tree, hA_tree, hB_nid, hA_nid, caTreeInit_tree, caTreeInit_nextId]
  let ndL : BaseNode Bool ℕ String S :=
    { ref := (imm.split 5 ndB_lk.ref).1, interval := KeyInterval.univ.leftHalf 5,
      valid := true, lock := SeqLockState.init (LockOwner Bool), stats := 0 }
  let ndR : BaseNode Bool ℕ String S :=
    { ref := (imm.split 5 ndB_lk.ref).2, interval := KeyInterval.univ.rightHalf 5,
      valid := true, lock := SeqLockState.init (LockOwner Bool), stats := 0 }
  have hsp3_nd1 : sp3.nodes 1 = some ndL := by
    simp [sp3, CATreeState.mapNode_eq, sp2, sp1, hB_nid, hA_nid, caTreeInit_nextId,
      ndL, ndB_lk, ndB, ndA, nd0]
  have hsp3_nd2 : sp3.nodes 2 = some ndR := by
    simp [sp3, CATreeState.mapNode_eq, sp2, sp1, hB_nid, hA_nid, caTreeInit_nextId,
      ndR, ndB_lk, ndB, ndA, nd0]
  -- Step C: thread `true` performs 2-base-node optimistic rangeQuery [1, 9] up to `localRange`
  let sb1 : ScannedBase ℕ S := ⟨1, ndL.interval, 0, ndL.ref⟩
  let sb2 : ScannedBase ℕ S := ⟨2, ndR.interval, 0, ndR.ref⟩
  let r1 : CATreeState Bool ℕ String S :=
    { sp3 with
      proc := Function.update sp3.proc true (.optRangeScan 1 9 [])
      history := sp3.history ++ [.inv true () (.rangeQuery 1 9)] }
  let r2 : CATreeState Bool ℕ String S :=
    { r1 with proc := Function.update r1.proc true (.optRangeScan 1 9 [sb1]) }
  let r3 : CATreeState Bool ℕ String S :=
    { r2 with proc := Function.update r2.proc true (.optRangeScan 1 9 [sb1, sb2]) }
  let r4 : CATreeState Bool ℕ String S :=
    { r3 with proc := Function.update r3.proc true (.optRangeValidate 1 9 [sb1, sb2] 0) }
  let r5 : CATreeState Bool ℕ String S :=
    { r4 with proc := Function.update r4.proc true (.optRangeValidate 1 9 [sb1, sb2] 1) }
  let r6 : CATreeState Bool ℕ String S :=
    { r5 with proc := Function.update r5.proc true (.optRangeValidate 1 9 [sb1, sb2] 2) }
  let r7 : CATreeState Bool ℕ String S :=
    { r6 with proc := Function.update r6.proc true (.localRange 1 9 [ndL.ref, ndR.ref]) }
  have hR1 := CATreeStep.invoke_range (imm := imm) (params := params) sp3 true 1 9
    (by simp [sp3, sp2, sp1, hB_pt, hA_pt, caTreeInit_proc])
  have hR2 := CATreeStep.opt_range_scan_first (imm := imm) (params := params) r1 true 1 9 1 ndL
    (by simp [r1]) (by decide) (by simp [r1, hsp3_tree]) hsp3_nd1 rfl rfl
    (KeyInterval.contains_leftHalf_of_lt (KeyInterval.contains_univ 1) (by decide))
  have hR3 := CATreeStep.opt_range_scan_next (imm := imm) (params := params) r2 true 1 9 5
    [sb1] (by simp) 2 ndR (by simp [r2]) (by decide) rfl (by decide)
    (by simp [r2, r1, hsp3_tree]) hsp3_nd2 rfl rfl
    (KeyInterval.contains_rightHalf_of_ge (KeyInterval.contains_univ 5) le_rfl)
  have hR4 := CATreeStep.opt_range_finish_scan (imm := imm) (params := params) r3 true 1 9
    [sb1, sb2] (by simp) (by simp [r3]) (by decide)
    (fun u hu ↦ by simp [sb2, ndR] at hu)
  have hR5 := CATreeStep.opt_range_validate_step_ok (imm := imm) (params := params) r4 true 1 9
    [sb1, sb2] 0 (by simp) ndL (by simp [r4]) hsp3_nd1 rfl
  have hR6 := CATreeStep.opt_range_validate_step_ok (imm := imm) (params := params) r5 true 1 9
    [sb1, sb2] 1 (by simp) ndR (by simp [r5]) hsp3_nd2 rfl
  have hR7 := CATreeStep.opt_range_validate_done (imm := imm) (params := params) r6 true 1 9
    [sb1, sb2] (by simp [r6])
  have hRangeScan : (caTreeLTS imm params).MTr sp3
      [.invoke true (.rangeQuery 1 9), .optRangeScanFirst true 1, .optRangeScanNext true 2,
       .optRangeFinishScan true, .optRangeValidateStepOk true, .optRangeValidateStepOk true,
       .optRangeValidateDone true] r7 :=
    caTreeLTS_stepL hR1 (caTreeLTS_stepL hR2 (caTreeLTS_stepL hR3 (caTreeLTS_stepL hR4
      (caTreeLTS_stepL hR5 (caTreeLTS_stepL hR6 (caTreeLTS_stepL hR7 .refl))))))
  -- Step D: CONCURRENT post-validation insert (3, "c") by thread `false` BEFORE `localRangeEval`!
  let u1 : CATreeState Bool ℕ String S :=
    { r7 with
      proc := Function.update r7.proc false (.updSeek (.insert 3 "c"))
      history := r7.history ++ [.inv false () (.insert 3 "c")] }
  let u2 : CATreeState Bool ℕ String S :=
    { u1 with
      nodes := u1.mapNode 1 fun n ↦
        { n with
          lock := { seq := n.lock.seq + 1, writer := some (.client false),
                    readers := n.lock.readers }
          stats := updateStatsOnLock n.stats false }
      proc := Function.update u1.proc false (.updLocked (.insert 3 "c") 1) }
  let ndL2 : BaseNode Bool ℕ String S :=
    { ndL with
      lock := { seq := ndL.lock.seq + 1, writer := some (.client false),
                readers := ndL.lock.readers }
      stats := updateStatsOnLock ndL.stats false }
  let u3 : CATreeState Bool ℕ String S :=
    { u2 with
      nodes := u2.mapNode 1 fun n ↦
        { n with ref := (UpdateKind.insert 3 "c" |>.applyImm imm n.ref).1 }
      proc := Function.update u2.proc false
        (.updUnlock 1 (UpdateKind.insert 3 "c" |>.applyImm imm ndL2.ref).2) }
  let ndL3 : BaseNode Bool ℕ String S :=
    { ndL2 with ref := (UpdateKind.insert 3 "c" |>.applyImm imm ndL2.ref).1 }
  let u4 : CATreeState Bool ℕ String S :=
    { u3 with
      nodes := u3.mapNode 1 fun n ↦
        { n with lock := { seq := n.lock.seq + 1, writer := none, readers := n.lock.readers } }
      proc := Function.update u3.proc false
        (.readyResp (UpdateKind.insert 3 "c" |>.applyImm imm ndL2.ref).2) }
  have hu2_nd1 : u2.nodes 1 = some ndL2 := by
    simp [u2, u1, r7, r6, r5, r4, r3, r2, r1, CATreeState.mapNode_eq, hsp3_nd1, ndL2]
  have hu3_nd1 : u3.nodes 1 = some ndL3 := by simp [u3, CATreeState.mapNode_eq, hu2_nd1, ndL3]
  have hU1 := CATreeStep.invoke_insert (imm := imm) (params := params) r7 false 3 "c"
    (by simp [r7, r6, r5, r4, r3, r2, r1, sp3, sp2, sp1, hB_pf])
  have hU2 := CATreeStep.upd_acquire (imm := imm) (params := params) u1 false (.insert 3 "c") 1 ndL
    false (by simp [u1]) (by simp [u1, r7, r6, r5, r4, r3, r2, r1, hsp3_tree]) hsp3_nd1 rfl
    (fun _ ↦ rfl)
  have hU3 := CATreeStep.upd_commit (imm := imm) (params := params) u2 false (.insert 3 "c") 1 ndL2
    (by simp [u2]) hu2_nd1 rfl rfl
    (by simpa [ndL2, ndL] using
      KeyInterval.contains_leftHalf_of_lt (KeyInterval.contains_univ 3) (by decide))
  have hU4 := CATreeStep.upd_release (imm := imm) (params := params) u3 false 1
    (UpdateKind.insert 3 "c" |>.applyImm imm ndL2.ref).2 ndL3 (by simp [u3]) hu3_nd1 rfl
  -- Step E: thread `true` performs localRangeEval + respond (still returns [(2,"b"),(8,"h")]!)
  let resQ := ([ndL.ref, ndR.ref] : List S).flatMap (imm.rangeQuery 1 9)
  let e1 : CATreeState Bool ℕ String S :=
    { u4 with proc := Function.update u4.proc true (.readyResp (.rangeResp resQ)) }
  let e2 : CATreeState Bool ℕ String S :=
    { e1 with
      proc := Function.update e1.proc true .idle
      history := e1.history ++ [.resp true () (.rangeResp resQ)] }
  have hE1 := CATreeStep.local_range_eval (imm := imm) (params := params) u4 true 1 9
    [ndL.ref, ndR.ref] (by simp [u4, u3, u2, u1, r7])
  have hE2 := CATreeStep.respond (imm := imm) (params := params) e1 true (.rangeResp resQ)
    (by simp [e1])
  -- Step F: low-contention join of base nodes 1 and 2 into base node 3 + final response
  let ndL4 : BaseNode Bool ℕ String S :=
    { ndL3 with lock := { seq := ndL3.lock.seq + 1, writer := none, readers := ndL3.lock.readers } }
  have he2_nd1 : e2.nodes 1 = some ndL4 := by
    simp [e2, e1, u4, CATreeState.mapNode_eq, hu3_nd1, ndL4]
  have he2_nd2 : e2.nodes 2 = some ndR := by
    simp [e2, e1, u4, u3, u2, u1, r7, r6, r5, r4, r3, r2, r1, CATreeState.mapNode_eq, hsp3_nd2]
  let j1 : CATreeState Bool ℕ String S :=
    { e2 with
      nodes := e2.mapNode 1 fun n ↦
        { n with lock := { seq := n.lock.seq + 1, writer := some .maint,
                           readers := n.lock.readers } }
      maint := .joinLockedOne 1 }
  let ndL_j : BaseNode Bool ℕ String S :=
    { ndL4 with lock := { seq := ndL4.lock.seq + 1, writer := some .maint,
                          readers := ndL4.lock.readers } }
  let j2 : CATreeState Bool ℕ String S :=
    { j1 with
      nodes := j1.mapNode 2 fun n ↦
        { n with lock := { seq := n.lock.seq + 1, writer := some .maint,
                           readers := n.lock.readers } }
      maint := .joinLockedTwo 1 2 }
  let ndR_j : BaseNode Bool ℕ String S :=
    { ndR with lock := { seq := ndR.lock.seq + 1, writer := some .maint,
                         readers := ndR.lock.readers } }
  let j3 : CATreeState Bool ℕ String S :=
    { j2 with
      tree := .base j2.nextId
      nextId := j2.nextId + 1
      nodes := fun id ↦
        if id = j2.nextId then some {
          ref := imm.join ndL_j.ref ndR_j.ref
          interval := ⟨ndL_j.interval.lo, ndR_j.interval.hi⟩
          valid := true
          lock := SeqLockState.init (LockOwner Bool)
          stats := 0
        } else if id = 1 then some { ndL_j with valid := false }
        else if id = 2 then some { ndR_j with valid := false }
        else j2.nodes id
      maint := .joinUnlockTwo 1 2 }
  let j4 : CATreeState Bool ℕ String S :=
    { j3 with
      nodes := j3.mapNode 1 fun n ↦
        { n with lock := { seq := n.lock.seq + 1, writer := none, readers := n.lock.readers } }
      maint := .joinUnlockOne 2 }
  let j5 : CATreeState Bool ℕ String S :=
    { j4 with
      nodes := j4.mapNode 2 fun n ↦
        { n with lock := { seq := n.lock.seq + 1, writer := none, readers := n.lock.readers } }
      maint := .idle }
  let j6 : CATreeState Bool ℕ String S :=
    { j5 with
      proc := Function.update j5.proc false .idle
      history := j5.history ++
        [.resp false () (UpdateKind.insert 3 "c" |>.applyImm imm ndL2.ref).2] }
  have hj2_nd1 : j2.nodes 1 = some ndL_j := by
    simp [j2, j1, CATreeState.mapNode_eq, he2_nd1, ndL_j]
  have hj2_nd2 : j2.nodes 2 = some ndR_j := by
    simp [j2, j1, CATreeState.mapNode_eq, he2_nd2, ndR_j]
  have hj2_nid : j2.nextId = 3 := by
    simp [j2, j1, e2, e1, u4, u3, u2, u1, r7, r6, r5, r4, r3, r2, r1, sp3, sp2, sp1,
      hB_nid, hA_nid, caTreeInit_nextId]
  have hj3_nd1 : j3.nodes 1 = some { ndL_j with valid := false } := by simp [j3, hj2_nid]
  have hj4_nd2 : j4.nodes 2 = some { ndR_j with valid := false } := by
    simp [j4, CATreeState.mapNode_eq, j3, hj2_nid]
  have hJ1 := CATreeStep.join_acquire_first (imm := imm) (params := params) e2 1 ndL4
    rfl he2_nd1 rfl rfl (fun _ ↦ rfl)
  have hJ2 := CATreeStep.join_acquire_second (imm := imm) (params := params) j1 1 2 ndR
    rfl (by decide) (by simp [j1, CATreeState.mapNode_eq, he2_nd2]) rfl rfl (fun _ ↦ rfl)
  have hJ3 := CATreeStep.join_commit (imm := imm) (params := params) j2 1 2 ndL_j ndR_j
    (.base j2.nextId) rfl (by decide) hj2_nd1 hj2_nd2 rfl rfl rfl rfl
    (by
      have ht : j2.tree = .route 5 (.base 1) (.base 2) := by
        simp [j2, j1, e2, e1, u4, u3, u2, u1, r7, r6, r5, r4, r3, r2, r1, hsp3_tree]
      rw [ht]
      exact RoutingTree.RoutingJoin.sibling 5)
  have hJ4 := CATreeStep.join_release_first (imm := imm) (params := params) j3 1 2
    { ndL_j with valid := false } rfl hj3_nd1 rfl
  have hJ5 := CATreeStep.join_release_second (imm := imm) (params := params) j4 2
    { ndR_j with valid := false } rfl hj4_nd2 rfl
  have hJ6 := CATreeStep.respond (imm := imm) (params := params) j5 false
    (UpdateKind.insert 3 "c" |>.applyImm imm ndL2.ref).2
    (by simp [j5, j4, j3, j2, j1, e2, e1, u4])
  have hTail : (caTreeLTS imm params).MTr r7
      [.invoke false (.insert 3 "c"), .updAcquire false 1 false, .updCommit false,
       .updRelease false, .localRangeEval true, .respond true,
       .joinAcquireFirst 1, .joinAcquireSecond 2, .joinCommit (.base j2.nextId),
       .joinReleaseFirst, .joinReleaseSecond, .respond false] j6 :=
    caTreeLTS_stepL hU1 (caTreeLTS_stepL hU2 (caTreeLTS_stepL hU3 (caTreeLTS_stepL hU4
      (caTreeLTS_stepL hE1 (caTreeLTS_stepL hE2 (caTreeLTS_stepL hJ1 (caTreeLTS_stepL hJ2
        (caTreeLTS_stepL hJ3 (caTreeLTS_stepL hJ4 (caTreeLTS_stepL hJ5
          (caTreeLTS_stepL hJ6 .refl)))))))))))
  have hFull := mtr_trans (mtr_trans (mtr_trans (mtr_trans hA hB) hSplit) hRangeScan) hTail
  -- Compute concrete return values from `ImmutableOrderedSet` laws
  have hlu2 : imm.lookup 2 nd0.ref = none := by
    simp [nd0, imm.lookup_eq, imm.toMap_empty]
  have hlu8 : imm.lookup 8 ndA.ref = none := by
    simp [ndA, nd0, imm.lookup_eq, imm.toMap_insert, imm.toMap_empty]
  have hlu3 : imm.lookup 3 ndL2.ref = none := by
    simp [ndL2, ndL, ndB_lk, ndB, ndA, nd0, imm.lookup_eq, imm.toMap_split_fst,
      imm.toMap_insert, imm.toMap_empty, OrderedMap.lookup_split_fst]
  have hresQ : resQ = [(2, "b"), (8, "h")] := by
    have hL : imm.rangeQuery 1 9 ndL.ref = [(2, "b")] := by
      rw [imm.rangeQuery_eq]
      apply eq_of_pairwise_fst_lt_of_mem_iff (OrderedMap.pairwise_lt_rangeQuery 1 9 _) (by simp)
      intro ⟨k, v⟩
      simp only [OrderedMap.mem_rangeQuery_iff, List.mem_singleton, Prod.mk.injEq,
        ndL, ndB_lk, ndB, ndA, nd0, imm.toMap_split_fst, imm.toMap_insert, imm.toMap_empty,
        OrderedMap.lookup_split_fst, OrderedMap.lookup_insert, OrderedMap.lookup_empty]
      constructor
      · rintro ⟨_, _, h⟩
        split_ifs at h with h1 h2 h3
        · omega
        · subst h3; exact ⟨rfl, (Option.some.inj h).symm⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨by decide, by decide, by simp⟩
    have hR : imm.rangeQuery 1 9 ndR.ref = [(8, "h")] := by
      rw [imm.rangeQuery_eq]
      apply eq_of_pairwise_fst_lt_of_mem_iff (OrderedMap.pairwise_lt_rangeQuery 1 9 _) (by simp)
      intro ⟨k, v⟩
      simp only [OrderedMap.mem_rangeQuery_iff, List.mem_singleton, Prod.mk.injEq,
        ndR, ndB_lk, ndB, ndA, nd0, imm.toMap_split_snd, imm.toMap_insert, imm.toMap_empty,
        OrderedMap.lookup_split_snd, OrderedMap.lookup_insert, OrderedMap.lookup_empty]
      constructor
      · rintro ⟨_, _, h⟩
        split_ifs at h with h1 h2 h3
        · subst h2; exact ⟨rfl, (Option.some.inj h).symm⟩
        · omega
      · rintro ⟨rfl, rfl⟩
        exact ⟨by decide, by decide, by simp⟩
    simp [resQ, hL, hR]
  refine ⟨_, j6, hFull, ?_, ?_, imTrCA_linearizable id (-1000) 1000 hFull⟩
  · simp [rangeCriticalSectionReads_append, hA_rd, hB_rd, rangeCriticalSectionReads]
  · simp [j6, j5, j4, j3, j2, j1, e2, e1, u4, u3, u2, u1, r7, r6, r5, r4, r3, r2, r1,
      sp3, sp2, sp1, hB_hist, hA_hist, caTreeInit_history, hlu2, hlu8, hlu3, hresQ,
      UpdateKind.applyImm_insert]

end Papers.arxiv_1709_00722
