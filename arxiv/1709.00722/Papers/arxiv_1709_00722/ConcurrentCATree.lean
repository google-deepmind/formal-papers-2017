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

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_1709_00722.CATreeRouting
public import Papers.arxiv_1709_00722.OrderedSetSpec
public import Papers.arxiv_1709_00722.SeqLock

/-!
# Concurrent Contention Adapting Search Tree Using Immutable Data Structures

Formalizes the concurrent contention adapting search tree (CA tree) optimized with mutable
references to immutable sequential data structures (Sections 2, 3, and 4 of `arXiv:1709.00722`).

Each base node holds:
* a **mutable reference `ref : S`** to an immutable sequential ordered set (`ImmutableOrderedSet`),
* its immutable assigned key interval `interval : KeyInterval K`,
* its `valid : Bool` flag (`✓`/`✗`, Section 2, line 110),
* a **sequence lock** `lock : SeqLockState (LockOwner P)` supporting exclusive write locks,
  optimistic sequence-number reads, and shared read-mode locks (Section 2, lines 115–120), and
* a contention statistics counter `stats : ℤ` (Section 2, line 107; Section 4, lines 164–169).

The labeled transition system `caTreeLTS` faithfully models:
1. Concurrent `insert` and `remove` updates acquiring exclusive base-node write locks, checking
   `valid`, replacing `ref` with the new immutable version, and releasing the lock;
2. Concurrent **optimistic sequence-lock `lookup` and `rangeQuery`** with non-atomic multi-node
   scanning (copying only immutable references `ref`) and non-atomic step-by-step sequence-number
   validation, followed by **post-validation local traversal** touching zero shared memory
   (Section 3, lines 148–155);
3. **Shared read-mode lock fallback** upon optimistic validation failure, copying only immutable
   references while holding read locks, releasing all locks, and executing local traversal
   strictly **after unlocking** (Section 2, line 120; Section 3, lines 149–150);
4. Concurrent **high-contention `split`** and **general binary-tree low-contention `join`**
   structural adaptations guarded by exclusive write locks (Section 2, lines 108–112, Fig. 2).

## Main definitions

* `Papers.arxiv_1709_00722.LockOwner`, `Papers.arxiv_1709_00722.BaseNode`,
  `Papers.arxiv_1709_00722.CAProcState`, `Papers.arxiv_1709_00722.CATreeState`: state space
  of the concurrent immutable-data CA tree.
* `Papers.arxiv_1709_00722.CATreeStep`, `Papers.arxiv_1709_00722.caTreeLTS`: `Cslib.LTS`
  transition system for the concurrent optimized CA tree.
* `Papers.arxiv_1709_00722.CATreeState.WellFormed`: global structural, lock, interval, and
  monotonicity invariant.
* `Papers.arxiv_1709_00722.CATreeState.nodeCell`: projection of base node `id` onto a
  `ProtectedCell` matching `SeqLock.ProtectedStep`.
-/

public section

namespace Papers.arxiv_1709_00722

open Cslib Cslib.Distributed.ConcurrentObjects

/-! ### Lock owners, base nodes, thread states, and global CA tree state -/

/-- Owner of a base-node sequence lock: either a client thread `p : P` or a structural adaptation
maintenance task (`split` / `join`). -/
inductive LockOwner (P : Type*) where
  /-- Client thread executing lookup, update, or range query. -/
  | client (p : P)
  /-- Structural adaptation task (`split` or `join`). -/
  | maint
  deriving DecidableEq

/-- A base node in the concurrent CA tree storing a mutable reference `ref` to an immutable
sequential ordered set, its fixed key interval, validity flag, sequence lock, and contention
counter (Section 2, lines 103–120; Section 3, lines 146–150). -/
structure BaseNode (P K V S : Type*) where
  /-- Mutable reference to an immutable sequential ordered set (Section 3, line 146). -/
  ref : S
  /-- Key interval assigned at base-node creation (immutable while the node exists). -/
  interval : KeyInterval K
  /-- Valid flag (`true` = currently in the routing tree, `false` = removed by split/join). -/
  valid : Bool
  /-- Sequence lock guarding `ref` and `valid` (Section 2, lines 116–120). -/
  lock : SeqLockState (LockOwner P)
  /-- Contention statistics counter (Section 2, line 107; Section 4, lines 164–169). -/
  stats : ℤ

/-- Update operation payload (`insert k v` or `remove k`). -/
inductive UpdateKind (K V : Type*) where
  /-- Insert `(k, v)` (replacing any existing item at `k`). -/
  | insert (k : K) (v : V)
  /-- Remove key `k` if present. -/
  | remove (k : K)
  deriving DecidableEq

namespace UpdateKind

/-- Target key of a point update. -/
def key {K V : Type*} : UpdateKind K V → K
  | .insert k _ => k
  | .remove k => k

@[simp] theorem key_insert {K V : Type*} (k : K) (v : V) :
    (UpdateKind.insert k v).key = k := by rfl

@[simp] theorem key_remove {K V : Type*} (k : K) :
    (UpdateKind.remove k : UpdateKind K V).key = k := by rfl

/-- Corresponding `OrderedSetOp`. -/
def toOp {K V : Type*} : UpdateKind K V → OrderedSetOp K V
  | .insert k v => .insert k v
  | .remove k => .remove k

@[simp] theorem toOp_insert {K V : Type*} (k : K) (v : V) :
    (UpdateKind.insert k v).toOp = .insert k v := by rfl

@[simp] theorem toOp_remove {K V : Type*} (k : K) :
    (UpdateKind.remove k : UpdateKind K V).toOp = .remove k := by rfl

/-- Apply a point update to an immutable sequential ordered set. -/
def applyImm {K V S : Type*} [LinearOrder K] (imm : ImmutableOrderedSet K V S) :
    UpdateKind K V → S → S × OrderedSetResp K V
  | .insert k v, s => (imm.insert k v s, .insertResp (imm.lookup k s))
  | .remove k, s => (imm.remove k s, .removeResp (imm.lookup k s))

@[simp] theorem applyImm_insert {K V S : Type*} [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) (k : K) (v : V) (s : S) :
    (UpdateKind.insert k v).applyImm imm s =
      (imm.insert k v s, .insertResp (imm.lookup k s)) := by rfl

@[simp] theorem applyImm_remove {K V S : Type*} [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) (k : K) (s : S) :
    (UpdateKind.remove k : UpdateKind K V).applyImm imm s =
      (imm.remove k s, .removeResp (imm.lookup k s)) := by rfl

end UpdateKind

/-- Observation recorded for one base node during an optimistic range-query first scan:
copies ONLY the immutable reference `refObs`, without traversing the sequential data structure
(Section 3, lines 149–150). -/
structure ScannedBase (K S : Type*) where
  /-- Base node identifier. -/
  id : ℕ
  /-- Key interval of the scanned base node. -/
  interval : KeyInterval K
  /-- Even sequence number read during the first scan. -/
  seqObs : ℕ
  /-- Copied immutable sequential data structure reference. -/
  refObs : S

/-- Per-thread local execution state in the concurrent optimized CA tree. -/
inductive CAProcState (K V S : Type*) where
  /-- Thread is idle. -/
  | idle
  /-- Update routing to target base node to acquire exclusive write lock. -/
  | updSeek (u : UpdateKind K V)
  /-- Update holding exclusive write lock on base node `b`. -/
  | updLocked (u : UpdateKind K V) (b : ℕ)
  /-- Update has committed (replacing `ref`) and still holds write lock on `b` to release. -/
  | updUnlock (b : ℕ) (resp : OrderedSetResp K V)
  /-- Optimistic lookup ready to route `k` and read even sequence number + valid flag. -/
  | optLookupStart (k : K)
  /-- Optimistic lookup read even `seqObs` on valid base node `b`, ready to copy `ref`. -/
  | optLookupReadSeq (k : K) (b : ℕ) (seqObs : ℕ)
  /-- Optimistic lookup copied immutable `refObs` from `b`, ready for second seq check. -/
  | optLookupValidate (k : K) (b : ℕ) (seqObs : ℕ) (refObs : S)
  /-- Read-lock fallback lookup ready to acquire shared read-mode lock. -/
  | lockLookupStart (k : K)
  /-- Read-lock fallback lookup holding shared read lock on `b`, ready to copy `ref`. -/
  | lockLookupHeld (k : K) (b : ℕ)
  /-- Read-lock fallback lookup copied `refObs` from `b`, ready to release read lock. -/
  | lockLookupUnlock (k : K) (b : ℕ) (refObs : S)
  /-- Post-critical-section local lookup on copied immutable `refObs` (ZERO shared-memory reads). -/
  | localLookup (k : K) (refObs : S)
  /-- Optimistic range query scanning base nodes covering `[lo, hi]` and copying only `ref`s. -/
  | optRangeScan (lo hi : K) (scanned : List (ScannedBase K S))
  /-- Optimistic range query performing step-by-step second sequence-number validation. -/
  | optRangeValidate (lo hi : K) (scanned : List (ScannedBase K S)) (idx : ℕ)
  /-- Read-lock fallback range query acquiring shared read locks in ascending key order. -/
  | lockRangeAcquire (lo hi : K) (locked : List (ℕ × KeyInterval K))
  /-- Read-lock fallback range query releasing held read locks after copying `refs`. -/
  | lockRangeUnlock (lo hi : K) (locked : List (ℕ × KeyInterval K)) (refs : List S)
  /-- Post-critical-section local range traversal over copied immutable `refs`
  (Section 3, line 150: ZERO shared-memory reads!). -/
  | localRange (lo hi : K) (refs : List S)
  /-- Operation has linearized and computed `resp`, ready to emit `.resp` into `history`. -/
  | readyResp (resp : OrderedSetResp K V)

/-- State of the structural-adaptation maintenance task (`split` or `join`). -/
inductive MaintState (K : Type*) where
  /-- No structural adaptation currently holds write locks. -/
  | idle
  /-- Holding exclusive write lock on base node `b` for high-contention `split`. -/
  | splitLocked (b : ℕ)
  /-- Completed `split` of `b`, ready to release write lock on `b`. -/
  | splitUnlock (b : ℕ)
  /-- Holding exclusive write lock on first base node `b₁` for low-contention `join`. -/
  | joinLockedOne (b₁ : ℕ)
  /-- Holding exclusive write locks on adjacent base nodes `b₁, b₂` for low-contention `join`. -/
  | joinLockedTwo (b₁ b₂ : ℕ)
  /-- Completed `join` of `b₁, b₂`, ready to release write locks on `b₁` then `b₂`. -/
  | joinUnlockTwo (b₁ b₂ : ℕ)
  /-- Released `b₁`, ready to release `b₂`. -/
  | joinUnlockOne (b₂ : ℕ)

/-- Global state of the concurrent optimized CA tree (Sections 2 & 3 of `arXiv:1709.00722`). -/
structure CATreeState (P K V S : Type*) where
  /-- Current binary routing tree over base-node IDs `ℕ`. -/
  tree : RoutingTree K ℕ
  /-- Next fresh base-node ID (monotonically increasing; IDs are never reused). -/
  nextId : ℕ
  /-- Allocated base nodes indexed by ID. -/
  nodes : ℕ → Option (BaseNode P K V S)
  /-- Per-process local state. -/
  proc : P → CAProcState K V S
  /-- Structural adaptation (`split` / `join`) maintenance state. -/
  maint : MaintState K
  /-- Observed client invocation/response history. -/
  history : History P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V)

/-- Atomic step labels of the concurrent optimized CA tree transition system. -/
inductive CAAction (P K V : Type*) where
  /-- Client thread `p` invokes operation `op`. -/
  | invoke (p : P) (op : OrderedSetOp K V)
  /-- Update acquires exclusive write lock on base node `b`. -/
  | updAcquire (p : P) (b : ℕ) (waited : Bool)
  /-- Update retries after observing `valid = false`. -/
  | updRetryInvalid (p : P)
  /-- Update commits by swapping `ref` with the updated immutable data structure. -/
  | updCommit (p : P)
  /-- Update releases its exclusive write lock. -/
  | updRelease (p : P)
  /-- Optimistic lookup routes to valid base node `b` and reads even sequence number. -/
  | optLookupReadSeq (p : P) (b : ℕ)
  /-- Optimistic lookup copies immutable `ref` from `b`. -/
  | optLookupCopyRef (p : P)
  /-- Optimistic lookup succeeds on second sequence-number check. -/
  | optLookupValidateOk (p : P)
  /-- Optimistic lookup fails second sequence-number check and falls back to read lock. -/
  | optLookupValidateFail (p : P)
  /-- Read-lock lookup acquires shared read lock on `b`. -/
  | lockLookupAcquire (p : P) (b : ℕ)
  /-- Read-lock lookup releases lock and retries after seeing `valid = false`. -/
  | lockLookupRetryInvalid (p : P)
  /-- Read-lock lookup copies immutable `ref` while holding read lock. -/
  | lockLookupCopyRef (p : P)
  /-- Read-lock lookup releases shared read lock prior to local traversal. -/
  | lockLookupRelease (p : P)
  /-- Local post-critical-section lookup over copied immutable reference. -/
  | localLookupEval (p : P)
  /-- Empty range query (`hi < lo`) short-circuits with `[]`. -/
  | optRangeEmpty (p : P)
  /-- Optimistic range query scans first base node `b` covering `lo`. -/
  | optRangeScanFirst (p : P) (b : ℕ)
  /-- Optimistic range query scans next contiguous base node `b`. -/
  | optRangeScanNext (p : P) (b : ℕ)
  /-- Optimistic range query completes first scan covering `[lo, hi]`. -/
  | optRangeFinishScan (p : P)
  /-- Optimistic range query validates one scanned base node's sequence number. -/
  | optRangeValidateStepOk (p : P)
  /-- Optimistic range query finishes all validations and enters local traversal. -/
  | optRangeValidateDone (p : P)
  /-- Optimistic range query detects a sequence mismatch and falls back to read locks. -/
  | optRangeValidateFail (p : P)
  /-- Read-lock range query acquires shared read lock on first valid base node `b`. -/
  | lockRangeAcquireFirst (p : P) (b : ℕ)
  /-- Read-lock range query acquires shared read lock on next contiguous valid base node `b`. -/
  | lockRangeAcquireNext (p : P) (b : ℕ)
  /-- Read-lock range query copies immutable references and updates range-query contention stats. -/
  | lockRangeCopyRefs (p : P)
  /-- Read-lock range query releases one held shared read lock. -/
  | lockRangeReleaseStep (p : P)
  /-- Read-lock range query finishes releasing locks and enters local traversal. -/
  | lockRangeFinishUnlock (p : P)
  /-- Local post-critical-section range traversal over copied immutable references. -/
  | localRangeEval (p : P)
  /-- Client thread `p` emits its operation response into `history`. -/
  | respond (p : P)
  /-- Structural adaptation acquires write lock on base node `b` to split. -/
  | splitAcquire (b : ℕ)
  /-- Structural adaptation commits split of locked base node at separator key `s`. -/
  | splitCommit (s : K)
  /-- Structural adaptation releases write lock on invalidated split node. -/
  | splitRelease
  /-- Structural adaptation acquires write lock on first base node `b₁` to join. -/
  | joinAcquireFirst (b₁ : ℕ)
  /-- Structural adaptation acquires write lock on adjacent base node `b₂` to join. -/
  | joinAcquireSecond (b₂ : ℕ)
  /-- Structural adaptation aborts join after locking only `b₁`. -/
  | joinAbort
  /-- Structural adaptation commits general binary-tree join yielding `tree'`. -/
  | joinCommit (tree' : RoutingTree K ℕ)
  /-- Structural adaptation releases write lock on first joined node `b₁`. -/
  | joinReleaseFirst
  /-- Structural adaptation releases write lock on second joined node `b₂`. -/
  | joinReleaseSecond

/-- Initial state of the concurrent optimized CA tree: a single valid base node `0` covering
`(-∞, +∞)` holding `imm.empty`. -/
def caTreeInit {P K V S : Type*} [LinearOrder K] (imm : ImmutableOrderedSet K V S) :
    CATreeState P K V S where
  tree := .base 0
  nextId := 1
  nodes := fun id ↦ if id = 0 then some {
    ref := imm.empty
    interval := KeyInterval.univ
    valid := true
    lock := SeqLockState.init (LockOwner P)
    stats := 0
  } else none
  proc := fun _ ↦ .idle
  maint := .idle
  history := []

@[simp] theorem caTreeInit_tree {P K V S : Type*} [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) :
    (caTreeInit imm (P := P)).tree = .base 0 := by rfl

@[simp] theorem caTreeInit_nextId {P K V S : Type*} [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) :
    (caTreeInit imm (P := P)).nextId = 1 := by rfl

theorem caTreeInit_nodes {P K V S : Type*} [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) (id : ℕ) :
    (caTreeInit imm (P := P)).nodes id =
      if id = 0 then some {
        ref := imm.empty
        interval := KeyInterval.univ
        valid := true
        lock := SeqLockState.init (LockOwner P)
        stats := 0
      } else none := by rfl

@[simp] theorem caTreeInit_proc {P K V S : Type*} [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) (p : P) :
    (caTreeInit imm (P := P)).proc p = .idle := by rfl

@[simp] theorem caTreeInit_maint {P K V S : Type*} [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) :
    (caTreeInit imm (P := P)).maint = .idle := by rfl

@[simp] theorem caTreeInit_history {P K V S : Type*} [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) :
    (caTreeInit imm (P := P)).history = [] := by rfl

namespace CATreeState

variable {P K V S : Type*}

/-- Extract each base node's logical `OrderedMap` (defaulting unallocated IDs to `empty`). -/
def baseMap [LinearOrder K] (imm : ImmutableOrderedSet K V S) (st : CATreeState P K V S)
    (id : ℕ) : OrderedMap K V :=
  match st.nodes id with
  | some nd => imm.toMap nd.ref
  | none => OrderedMap.empty

/-- Logical ordered map represented by the concurrent CA tree at state `st`. -/
def logicalMap [LinearOrder K] (imm : ImmutableOrderedSet K V S) (st : CATreeState P K V S) :
    OrderedMap K V :=
  st.tree.logicalMap (st.baseMap imm)

/-- Project base node `id` onto a `SeqLock.ProtectedCell` whose protected data is
`(nd.ref, nd.valid, nd.interval)` (for unallocated IDs, an unlocked `none` cell). -/
def nodeCell (st : CATreeState P K V S) (id : ℕ) :
    ProtectedCell (LockOwner P) (Option (S × Bool × KeyInterval K)) :=
  match st.nodes id with
  | some nd => ⟨nd.lock, some (nd.ref, nd.valid, nd.interval)⟩
  | none => ⟨SeqLockState.init (LockOwner P), none⟩

/-- Update a single existing base node `id` in `st.nodes`. -/
def mapNode (st : CATreeState P K V S) (id : ℕ) (f : BaseNode P K V S → BaseNode P K V S) :
    ℕ → Option (BaseNode P K V S) :=
  fun x ↦ if x = id then (st.nodes id).map f else st.nodes x

/-- Decrement the contention statistics counter on a list of base nodes after a multi-base-node
range query (Section 4, lines 164–169). -/
def applyRangeStats (st : CATreeState P K V S) (params : ContentionParams) (ids : List ℕ)
    (numBases : ℕ) : ℕ → Option (BaseNode P K V S) :=
  fun id ↦ (st.nodes id).map fun nd ↦
    if id ∈ ids then { nd with stats := updateStatsOnRangeQuery params nd.stats numBases } else nd

theorem baseMap_eq [LinearOrder K] (imm : ImmutableOrderedSet K V S) (st : CATreeState P K V S)
    (id : ℕ) :
    st.baseMap imm id =
      match st.nodes id with
      | some nd => imm.toMap nd.ref
      | none => OrderedMap.empty := by rfl

theorem baseMap_some [LinearOrder K] (imm : ImmutableOrderedSet K V S) {st : CATreeState P K V S}
    {id : ℕ} {nd : BaseNode P K V S} (h : st.nodes id = some nd) :
    st.baseMap imm id = imm.toMap nd.ref := by
  rw [baseMap_eq, h]

theorem logicalMap_eq [LinearOrder K] (imm : ImmutableOrderedSet K V S)
    (st : CATreeState P K V S) :
    st.logicalMap imm = st.tree.logicalMap (st.baseMap imm) := by rfl

theorem nodeCell_eq (st : CATreeState P K V S) (id : ℕ) :
    st.nodeCell id =
      match st.nodes id with
      | some nd => ⟨nd.lock, some (nd.ref, nd.valid, nd.interval)⟩
      | none => ⟨SeqLockState.init (LockOwner P), none⟩ := by rfl

theorem nodeCell_some {st : CATreeState P K V S} {id : ℕ} {nd : BaseNode P K V S}
    (h : st.nodes id = some nd) :
    st.nodeCell id = ⟨nd.lock, some (nd.ref, nd.valid, nd.interval)⟩ := by
  rw [nodeCell_eq, h]

theorem baseMap_of_nodes_eq [LinearOrder K] (imm : ImmutableOrderedSet K V S)
    {st₁ st₂ : CATreeState P K V S} (h : st₁.nodes = st₂.nodes) (id : ℕ) :
    st₁.baseMap imm id = st₂.baseMap imm id := by
  rw [baseMap_eq, baseMap_eq, h]

theorem logicalMap_of_tree_nodes_eq [LinearOrder K] (imm : ImmutableOrderedSet K V S)
    {st₁ st₂ : CATreeState P K V S} (ht : st₁.tree = st₂.tree) (hn : st₁.nodes = st₂.nodes) :
    st₁.logicalMap imm = st₂.logicalMap imm := by
  rw [logicalMap_eq, logicalMap_eq, ht]
  congr 1
  funext id
  exact baseMap_of_nodes_eq imm hn id

theorem nodeCell_of_nodes_eq {st₁ st₂ : CATreeState P K V S} (h : st₁.nodes = st₂.nodes)
    (id : ℕ) : st₁.nodeCell id = st₂.nodeCell id := by
  rw [nodeCell_eq, nodeCell_eq, h]

theorem mapNode_eq (st : CATreeState P K V S) (id : ℕ)
    (f : BaseNode P K V S → BaseNode P K V S) (x : ℕ) :
    st.mapNode id f x = if x = id then (st.nodes id).map f else st.nodes x := by rfl

theorem applyRangeStats_eq (st : CATreeState P K V S) (params : ContentionParams)
    (ids : List ℕ) (numBases : ℕ) (id : ℕ) :
    st.applyRangeStats params ids numBases id =
      (st.nodes id).map fun nd ↦
        if id ∈ ids then { nd with stats := updateStatsOnRangeQuery params nd.stats numBases }
        else nd := by rfl

end CATreeState

/-! ### Transition relation `CATreeStep` and `caTreeLTS` -/

/-- Single atomic transition of the concurrent optimized CA tree (Sections 2 & 3). -/
inductive CATreeStep {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) (params : ContentionParams) :
    CATreeState P K V S → CAAction P K V → CATreeState P K V S → Prop where
  /-- Invoke a lookup operation. -/
  | invoke_lookup (st : CATreeState P K V S) (p : P) (k : K)
      (hidle : st.proc p = .idle) :
      CATreeStep imm params st (.invoke p (.lookup k))
        { st with
          proc := Function.update st.proc p (.optLookupStart k)
          history := st.history ++ [.inv p () (.lookup k)] }
  /-- Invoke an insert operation. -/
  | invoke_insert (st : CATreeState P K V S) (p : P) (k : K) (v : V)
      (hidle : st.proc p = .idle) :
      CATreeStep imm params st (.invoke p (.insert k v))
        { st with
          proc := Function.update st.proc p (.updSeek (.insert k v))
          history := st.history ++ [.inv p () (.insert k v)] }
  /-- Invoke a remove operation. -/
  | invoke_remove (st : CATreeState P K V S) (p : P) (k : K)
      (hidle : st.proc p = .idle) :
      CATreeStep imm params st (.invoke p (.remove k))
        { st with
          proc := Function.update st.proc p (.updSeek (.remove k))
          history := st.history ++ [.inv p () (.remove k)] }
  /-- Invoke a range query operation. -/
  | invoke_range (st : CATreeState P K V S) (p : P) (lo hi : K)
      (hidle : st.proc p = .idle) :
      CATreeStep imm params st (.invoke p (.rangeQuery lo hi))
        { st with
          proc := Function.update st.proc p (.optRangeScan lo hi [])
          history := st.history ++ [.inv p () (.rangeQuery lo hi)] }
  /-- Update routes `u.key` to base node `b` and acquires its exclusive write lock (incrementing
  `seq` from even to odd and updating `stats`). -/
  | upd_acquire (st : CATreeState P K V S) (p : P) (u : UpdateKind K V) (b : ℕ)
      (nd : BaseNode P K V S) (waited : Bool)
      (hloc : st.proc p = .updSeek u)
      (hroute : st.tree.search u.key = b)
      (hnd : st.nodes b = some nd)
      (hnow : nd.lock.writer = none)
      (hnor : ∀ q, nd.lock.readers q = 0) :
      CATreeStep imm params st (.updAcquire p b waited)
        { st with
          nodes := st.mapNode b fun n ↦
            { n with
              lock :=
                { seq := n.lock.seq + 1, writer := some (.client p), readers := n.lock.readers }
              stats := updateStatsOnLock n.stats waited }
          proc := Function.update st.proc p (.updLocked u b) }
  /-- Update discovers `b.valid = false`, releases the write lock, and retries from root (L111). -/
  | upd_retry_invalid (st : CATreeState P K V S) (p : P) (u : UpdateKind K V) (b : ℕ)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .updLocked u b)
      (hnd : st.nodes b = some nd)
      (hw : nd.lock.writer = some (.client p))
      (hinv : nd.valid = false) :
      CATreeStep imm params st (.updRetryInvalid p)
        { st with
          nodes := st.mapNode b fun n ↦
            { n with lock := { seq := n.lock.seq + 1, writer := none, readers := n.lock.readers } }
          proc := Function.update st.proc p (.updSeek u) }
  /-- Update commits while holding write lock on valid base node `b` containing `u.key`:
  replaces `b.ref` with the new immutable ordered set (linearization point!). -/
  | upd_commit (st : CATreeState P K V S) (p : P) (u : UpdateKind K V) (b : ℕ)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .updLocked u b)
      (hnd : st.nodes b = some nd)
      (hw : nd.lock.writer = some (.client p))
      (hval : nd.valid = true)
      (hcon : nd.interval.contains u.key) :
      CATreeStep imm params st (.updCommit p)
        { st with
          nodes := st.mapNode b fun n ↦ { n with ref := (u.applyImm imm n.ref).1 }
          proc := Function.update st.proc p (.updUnlock b (u.applyImm imm nd.ref).2) }
  /-- Update releases its exclusive write lock (incrementing `seq` from odd to even). -/
  | upd_release (st : CATreeState P K V S) (p : P) (b : ℕ) (resp : OrderedSetResp K V)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .updUnlock b resp)
      (hnd : st.nodes b = some nd)
      (hw : nd.lock.writer = some (.client p)) :
      CATreeStep imm params st (.updRelease p)
        { st with
          nodes := st.mapNode b fun n ↦
            { n with lock := { seq := n.lock.seq + 1, writer := none, readers := n.lock.readers } }
          proc := Function.update st.proc p (.readyResp resp) }
  /-- Optimistic lookup step 1: route `k` to valid base node `b` with even sequence number. -/
  | opt_lookup_read_seq (st : CATreeState P K V S) (p : P) (k : K) (b : ℕ)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .optLookupStart k)
      (hroute : st.tree.search k = b)
      (hnd : st.nodes b = some nd)
      (hval : nd.valid = true)
      (heven : nd.lock.seq % 2 = 0)
      (hcon : nd.interval.contains k) :
      CATreeStep imm params st (.optLookupReadSeq p b)
        { st with proc := Function.update st.proc p (.optLookupReadSeq k b nd.lock.seq) }
  /-- Optimistic lookup step 2: copy ONLY the immutable reference `nd.ref` without locking
  (linearization point if validation subsequently succeeds; Section 3, line 149). -/
  | opt_lookup_copy_ref (st : CATreeState P K V S) (p : P) (k : K) (b seqObs : ℕ)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .optLookupReadSeq k b seqObs)
      (hnd : st.nodes b = some nd) :
      CATreeStep imm params st (.optLookupCopyRef p)
        { st with proc := Function.update st.proc p (.optLookupValidate k b seqObs nd.ref) }
  /-- Optimistic lookup step 3 (success): second sequence-number check matches `seqObs`, entering
  post-validation local traversal `localLookup` (Section 3, line 150). -/
  | opt_lookup_validate_ok (st : CATreeState P K V S) (p : P) (k : K) (b seqObs : ℕ) (refObs : S)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .optLookupValidate k b seqObs refObs)
      (hnd : st.nodes b = some nd)
      (hseq : nd.lock.seq = seqObs) :
      CATreeStep imm params st (.optLookupValidateOk p)
        { st with proc := Function.update st.proc p (.localLookup k refObs) }
  /-- Optimistic lookup step 3 (failure): sequence number changed, fall back to read-mode lock. -/
  | opt_lookup_validate_fail (st : CATreeState P K V S) (p : P) (k : K) (b seqObs : ℕ) (refObs : S)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .optLookupValidate k b seqObs refObs)
      (hnd : st.nodes b = some nd)
      (hseq : nd.lock.seq ≠ seqObs) :
      CATreeStep imm params st (.optLookupValidateFail p)
        { st with proc := Function.update st.proc p (.lockLookupStart k) }
  /-- Read-lock fallback lookup: acquire shared read-mode lock on base node reached by `k`. -/
  | lock_lookup_acquire (st : CATreeState P K V S) (p : P) (k : K) (b : ℕ)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .lockLookupStart k)
      (hroute : st.tree.search k = b)
      (hnd : st.nodes b = some nd)
      (hnow : nd.lock.writer = none) :
      CATreeStep imm params st (.lockLookupAcquire p b)
        { st with
          nodes := st.mapNode b fun n ↦
            { n with lock := { n.lock with
                readers := Function.update n.lock.readers (.client p)
                  (n.lock.readers (.client p) + 1) } }
          proc := Function.update st.proc p (.lockLookupHeld k b) }
  /-- Read-lock fallback lookup: release lock and retry if base node is invalid. -/
  | lock_lookup_retry_invalid (st : CATreeState P K V S) (p : P) (k : K) (b : ℕ)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .lockLookupHeld k b)
      (hnd : st.nodes b = some nd)
      (hpos : 0 < nd.lock.readers (.client p))
      (hinv : nd.valid = false) :
      CATreeStep imm params st (.lockLookupRetryInvalid p)
        { st with
          nodes := st.mapNode b fun n ↦
            { n with lock := { n.lock with
                readers := Function.update n.lock.readers (.client p)
                  (n.lock.readers (.client p) - 1) } }
          proc := Function.update st.proc p (.lockLookupStart k) }
  /-- Read-lock fallback lookup: copy ONLY immutable `nd.ref` while holding read lock on valid `b`
  (linearization point!). -/
  | lock_lookup_copy_ref (st : CATreeState P K V S) (p : P) (k : K) (b : ℕ)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .lockLookupHeld k b)
      (hnd : st.nodes b = some nd)
      (hpos : 0 < nd.lock.readers (.client p))
      (hval : nd.valid = true)
      (hcon : nd.interval.contains k) :
      CATreeStep imm params st (.lockLookupCopyRef p)
        { st with proc := Function.update st.proc p (.lockLookupUnlock k b nd.ref) }
  /-- Read-lock fallback lookup: release shared read-mode lock BEFORE traversing `refObs`. -/
  | lock_lookup_release (st : CATreeState P K V S) (p : P) (k : K) (b : ℕ) (refObs : S)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .lockLookupUnlock k b refObs)
      (hnd : st.nodes b = some nd)
      (hpos : 0 < nd.lock.readers (.client p)) :
      CATreeStep imm params st (.lockLookupRelease p)
        { st with
          nodes := st.mapNode b fun n ↦
            { n with lock := { n.lock with
                readers := Function.update n.lock.readers (.client p)
                  (n.lock.readers (.client p) - 1) } }
          proc := Function.update st.proc p (.localLookup k refObs) }
  /-- Pure post-critical-section local lookup on immutable `refObs` (reads ZERO shared memory). -/
  | local_lookup_eval (st : CATreeState P K V S) (p : P) (k : K) (refObs : S)
      (hloc : st.proc p = .localLookup k refObs) :
      CATreeStep imm params st (.localLookupEval p)
        { st with
          proc := Function.update st.proc p (.readyResp (.lookupResp (imm.lookup k refObs))) }
  /-- Empty range query (`hi < lo`) linearizes immediately with empty result `[]`. -/
  | opt_range_empty (st : CATreeState P K V S) (p : P) (lo hi : K)
      (hloc : st.proc p = .optRangeScan lo hi [])
      (hgt : hi < lo) :
      CATreeStep imm params st (.optRangeEmpty p)
        { st with proc := Function.update st.proc p (.localRange lo hi []) }
  /-- Optimistic range query first scan: route `lo`, check `valid` and even `seq`, copy ONLY
  immutable `nd.ref` (Section 2, line 119; Section 3, line 149). -/
  | opt_range_scan_first (st : CATreeState P K V S) (p : P) (lo hi : K) (b : ℕ)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .optRangeScan lo hi [])
      (hlohi : lo ≤ hi)
      (hroute : st.tree.search lo = b)
      (hnd : st.nodes b = some nd)
      (hval : nd.valid = true)
      (heven : nd.lock.seq % 2 = 0)
      (hcon : nd.interval.contains lo) :
      CATreeStep imm params st (.optRangeScanFirst p b)
        { st with
          proc := Function.update st.proc p
            (.optRangeScan lo hi [⟨b, nd.interval, nd.lock.seq, nd.ref⟩]) }
  /-- Optimistic range query continuation scan: when last scanned base node ends at `u ≤ hi`,
  route `u`, check `valid` and even `seq`, and copy ONLY immutable `nd.ref`. -/
  | opt_range_scan_next (st : CATreeState P K V S) (p : P) (lo hi u : K)
      (scanned : List (ScannedBase K S)) (hne : scanned ≠ []) (b : ℕ) (nd : BaseNode P K V S)
      (hloc : st.proc p = .optRangeScan lo hi scanned)
      (hlohi : lo ≤ hi)
      (hlast : (scanned.getLast hne).interval.hi = some u)
      (huhi : u ≤ hi)
      (hroute : st.tree.search u = b)
      (hnd : st.nodes b = some nd)
      (hval : nd.valid = true)
      (heven : nd.lock.seq % 2 = 0)
      (hcon : nd.interval.contains u) :
      CATreeStep imm params st (.optRangeScanNext p b)
        { st with
          proc := Function.update st.proc p
            (.optRangeScan lo hi (scanned ++ [⟨b, nd.interval, nd.lock.seq, nd.ref⟩])) }
  /-- Optimistic range query completes first scan once the last scanned base node covers `hi`
  (snapshot instant `t*` whenever all subsequent validations succeed!). -/
  | opt_range_finish_scan (st : CATreeState P K V S) (p : P) (lo hi : K)
      (scanned : List (ScannedBase K S)) (hne : scanned ≠ [])
      (hloc : st.proc p = .optRangeScan lo hi scanned)
      (hlohi : lo ≤ hi)
      (hhi : ∀ u, (scanned.getLast hne).interval.hi = some u → hi < u) :
      CATreeStep imm params st (.optRangeFinishScan p)
        { st with proc := Function.update st.proc p (.optRangeValidate lo hi scanned 0) }
  /-- Optimistic range query step-by-step second sequence-number check (`idx`-th base node
  matches its even `seqObs`). -/
  | opt_range_validate_step_ok (st : CATreeState P K V S) (p : P) (lo hi : K)
      (scanned : List (ScannedBase K S)) (idx : ℕ) (hidx : idx < scanned.length)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .optRangeValidate lo hi scanned idx)
      (hnd : st.nodes scanned[idx].id = some nd)
      (hseq : nd.lock.seq = scanned[idx].seqObs) :
      CATreeStep imm params st (.optRangeValidateStepOk p)
        { st with proc := Function.update st.proc p (.optRangeValidate lo hi scanned (idx + 1)) }
  /-- Optimistic range query completes validation of all scanned base nodes and enters
  post-validation local traversal `localRange` (Section 3, line 150). -/
  | opt_range_validate_done (st : CATreeState P K V S) (p : P) (lo hi : K)
      (scanned : List (ScannedBase K S))
      (hloc : st.proc p = .optRangeValidate lo hi scanned scanned.length) :
      CATreeStep imm params st (.optRangeValidateDone p)
        { st with
          proc := Function.update st.proc p (.localRange lo hi (scanned.map (·.refObs))) }
  /-- Optimistic range query observes a sequence-number mismatch and falls back to read-mode
  locking (Section 2, line 120). -/
  | opt_range_validate_fail (st : CATreeState P K V S) (p : P) (lo hi : K)
      (scanned : List (ScannedBase K S)) (idx : ℕ) (hidx : idx < scanned.length)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .optRangeValidate lo hi scanned idx)
      (hnd : st.nodes scanned[idx].id = some nd)
      (hseq : nd.lock.seq ≠ scanned[idx].seqObs) :
      CATreeStep imm params st (.optRangeValidateFail p)
        { st with proc := Function.update st.proc p (.lockRangeAcquire lo hi []) }
  /-- Read-lock fallback range query: acquire read lock on first valid base node covering `lo`. -/
  | lock_range_acquire_first (st : CATreeState P K V S) (p : P) (lo hi : K) (b : ℕ)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .lockRangeAcquire lo hi [])
      (hlohi : lo ≤ hi)
      (hroute : st.tree.search lo = b)
      (hnd : st.nodes b = some nd)
      (hnow : nd.lock.writer = none)
      (hval : nd.valid = true)
      (hcon : nd.interval.contains lo) :
      CATreeStep imm params st (.lockRangeAcquireFirst p b)
        { st with
          nodes := st.mapNode b fun n ↦
            { n with lock := { n.lock with
                readers := Function.update n.lock.readers (.client p)
                  (n.lock.readers (.client p) + 1) } }
          proc := Function.update st.proc p (.lockRangeAcquire lo hi [(b, nd.interval)]) }
  /-- Read-lock fallback range query: acquire read lock on next contiguous valid base node. -/
  | lock_range_acquire_next (st : CATreeState P K V S) (p : P) (lo hi u : K)
      (locked : List (ℕ × KeyInterval K)) (hne : locked ≠ []) (b : ℕ) (nd : BaseNode P K V S)
      (hloc : st.proc p = .lockRangeAcquire lo hi locked)
      (hlohi : lo ≤ hi)
      (hlast : (locked.getLast hne).2.hi = some u)
      (huhi : u ≤ hi)
      (hroute : st.tree.search u = b)
      (hnd : st.nodes b = some nd)
      (hnow : nd.lock.writer = none)
      (hval : nd.valid = true)
      (hcon : nd.interval.contains u) :
      CATreeStep imm params st (.lockRangeAcquireNext p b)
        { st with
          nodes := st.mapNode b fun n ↦
            { n with lock := { n.lock with
                readers := Function.update n.lock.readers (.client p)
                  (n.lock.readers (.client p) + 1) } }
          proc := Function.update st.proc p
            (.lockRangeAcquire lo hi (locked ++ [(b, nd.interval)])) }
  /-- Read-lock fallback range query: copy ONLY immutable references `refs` while holding read
  locks on all covering base nodes (linearization point!) and apply the range-query contention
  statistics heuristic (Section 3, line 149; Section 4, lines 164–169). -/
  | lock_range_copy_refs (st : CATreeState P K V S) (p : P) (lo hi : K)
      (locked : List (ℕ × KeyInterval K)) (hne : locked ≠ []) (refs : List S)
      (hloc : st.proc p = .lockRangeAcquire lo hi locked)
      (hlohi : lo ≤ hi)
      (hhi : ∀ u, (locked.getLast hne).2.hi = some u → hi < u)
      (hlen : refs.length = locked.length)
      (hrefs : ∀ (i : ℕ) (hi_lt : i < locked.length),
        ∃ nd, st.nodes locked[i].1 = some nd ∧
          nd.ref = refs[i]'(hlen.symm ▸ hi_lt) ∧
          0 < nd.lock.readers (.client p) ∧
          nd.valid = true ∧
          nd.interval = locked[i].2) :
      CATreeStep imm params st (.lockRangeCopyRefs p)
        { st with
          nodes := st.applyRangeStats params (locked.map Prod.fst) locked.length
          proc := Function.update st.proc p (.lockRangeUnlock lo hi locked refs) }
  /-- Read-lock fallback range query: release one held shared read-mode lock. -/
  | lock_range_release_step (st : CATreeState P K V S) (p : P) (lo hi : K)
      (b : ℕ) (I : KeyInterval K) (rest : List (ℕ × KeyInterval K)) (refs : List S)
      (nd : BaseNode P K V S)
      (hloc : st.proc p = .lockRangeUnlock lo hi ((b, I) :: rest) refs)
      (hnd : st.nodes b = some nd)
      (hpos : 0 < nd.lock.readers (.client p)) :
      CATreeStep imm params st (.lockRangeReleaseStep p)
        { st with
          nodes := st.mapNode b fun n ↦
            { n with lock := { n.lock with
                readers := Function.update n.lock.readers (.client p)
                  (n.lock.readers (.client p) - 1) } }
          proc := Function.update st.proc p (.lockRangeUnlock lo hi rest refs) }
  /-- Read-lock fallback range query: after all read locks are released, enter local immutable
  traversal `localRange` (Section 3, line 150). -/
  | lock_range_finish_unlock (st : CATreeState P K V S) (p : P) (lo hi : K) (refs : List S)
      (hloc : st.proc p = .lockRangeUnlock lo hi [] refs) :
      CATreeStep imm params st (.lockRangeFinishUnlock p)
        { st with proc := Function.update st.proc p (.localRange lo hi refs) }
  /-- Pure post-critical-section local range traversal over copied immutable `refs`
  (Section 3, lines 149–155: touches ZERO shared mutable state!). -/
  | local_range_eval (st : CATreeState P K V S) (p : P) (lo hi : K) (refs : List S)
      (hloc : st.proc p = .localRange lo hi refs) :
      CATreeStep imm params st (.localRangeEval p)
        { st with
          proc := Function.update st.proc p
            (.readyResp (.rangeResp (refs.flatMap (imm.rangeQuery lo hi)))) }
  /-- Emit linearized response into `history` and return thread `p` to `.idle`. -/
  | respond (st : CATreeState P K V S) (p : P) (resp : OrderedSetResp K V)
      (hloc : st.proc p = .readyResp resp) :
      CATreeStep imm params st (.respond p)
        { st with
          proc := Function.update st.proc p .idle
          history := st.history ++ [.resp p () resp] }
  /-- High-contention split step 1: acquire exclusive write lock on valid base node `b`. -/
  | split_acquire (st : CATreeState P K V S) (b : ℕ) (nd : BaseNode P K V S)
      (hmaint : st.maint = .idle)
      (hnd : st.nodes b = some nd)
      (hval : nd.valid = true)
      (hnow : nd.lock.writer = none)
      (hnor : ∀ q, nd.lock.readers q = 0) :
      CATreeStep imm params st (.splitAcquire b)
        { st with
          nodes := st.mapNode b fun n ↦
            { n with lock :=
                { seq := n.lock.seq + 1, writer := some .maint, readers := n.lock.readers } }
          maint := .splitLocked b }
  /-- High-contention split step 2: invalidate `b`, allocate fresh valid base nodes `bL = nextId`
  and `bR = nextId + 1` holding `imm.split s nd.ref`, and update `tree` (Section 2, line 108,
  Fig. 2b). -/
  | split_commit (st : CATreeState P K V S) (b : ℕ) (s : K) (nd : BaseNode P K V S)
      (hmaint : st.maint = .splitLocked b)
      (hnd : st.nodes b = some nd)
      (hw : nd.lock.writer = some .maint)
      (hval : nd.valid = true)
      (hs : nd.interval.strictContains s) :
      CATreeStep imm params st (.splitCommit s)
        { st with
          tree := st.tree.splitBase b st.nextId (st.nextId + 1) s
          nextId := st.nextId + 2
          nodes := fun id ↦
            if id = st.nextId then some {
              ref := (imm.split s nd.ref).1
              interval := nd.interval.leftHalf s
              valid := true
              lock := SeqLockState.init (LockOwner P)
              stats := 0
            } else if id = st.nextId + 1 then some {
              ref := (imm.split s nd.ref).2
              interval := nd.interval.rightHalf s
              valid := true
              lock := SeqLockState.init (LockOwner P)
              stats := 0
            } else if id = b then some { nd with valid := false }
            else st.nodes id
          maint := .splitUnlock b }
  /-- High-contention split step 3: release write lock on invalidated base node `b`. -/
  | split_release (st : CATreeState P K V S) (b : ℕ) (nd : BaseNode P K V S)
      (hmaint : st.maint = .splitUnlock b)
      (hnd : st.nodes b = some nd)
      (hw : nd.lock.writer = some .maint) :
      CATreeStep imm params st .splitRelease
        { st with
          nodes := st.mapNode b fun n ↦
            { n with lock := { seq := n.lock.seq + 1, writer := none, readers := n.lock.readers } }
          maint := .idle }
  /-- Low-contention join step 1: acquire write lock on first base node `b₁`. -/
  | join_acquire_first (st : CATreeState P K V S) (b₁ : ℕ) (nd₁ : BaseNode P K V S)
      (hmaint : st.maint = .idle)
      (hnd₁ : st.nodes b₁ = some nd₁)
      (hval₁ : nd₁.valid = true)
      (hnow₁ : nd₁.lock.writer = none)
      (hnor₁ : ∀ q, nd₁.lock.readers q = 0) :
      CATreeStep imm params st (.joinAcquireFirst b₁)
        { st with
          nodes := st.mapNode b₁ fun n ↦
            { n with lock :=
                { seq := n.lock.seq + 1, writer := some .maint, readers := n.lock.readers } }
          maint := .joinLockedOne b₁ }
  /-- Low-contention join step 2: acquire write lock on adjacent base node `b₂` (`b₂ ≠ b₁`). -/
  | join_acquire_second (st : CATreeState P K V S) (b₁ b₂ : ℕ) (nd₂ : BaseNode P K V S)
      (hmaint : st.maint = .joinLockedOne b₁)
      (hne : b₂ ≠ b₁)
      (hnd₂ : st.nodes b₂ = some nd₂)
      (hval₂ : nd₂.valid = true)
      (hnow₂ : nd₂.lock.writer = none)
      (hnor₂ : ∀ q, nd₂.lock.readers q = 0) :
      CATreeStep imm params st (.joinAcquireSecond b₂)
        { st with
          nodes := st.mapNode b₂ fun n ↦
            { n with lock :=
                { seq := n.lock.seq + 1, writer := some .maint, readers := n.lock.readers } }
          maint := .joinLockedTwo b₁ b₂ }
  /-- Low-contention join abort: release first write lock if neighbor is unavailable. -/
  | join_abort (st : CATreeState P K V S) (b₁ : ℕ) (nd₁ : BaseNode P K V S)
      (hmaint : st.maint = .joinLockedOne b₁)
      (hnd₁ : st.nodes b₁ = some nd₁)
      (hw₁ : nd₁.lock.writer = some .maint) :
      CATreeStep imm params st .joinAbort
        { st with
          nodes := st.mapNode b₁ fun n ↦
            { n with lock := { seq := n.lock.seq + 1, writer := none, readers := n.lock.readers } }
          maint := .idle }
  /-- Low-contention join step 3: invalidate both `b₁` and `b₂`, allocate fresh valid `bNew =
  nextId` holding `imm.join nd₁.ref nd₂.ref`, and splice `tree` via `RoutingJoin` (Section 2,
  lines 109 and 112, Fig. 2c). -/
  | join_commit (st : CATreeState P K V S) (b₁ b₂ : ℕ) (nd₁ nd₂ : BaseNode P K V S)
      (tree' : RoutingTree K ℕ)
      (hmaint : st.maint = .joinLockedTwo b₁ b₂)
      (hne : b₁ ≠ b₂)
      (hnd₁ : st.nodes b₁ = some nd₁)
      (hnd₂ : st.nodes b₂ = some nd₂)
      (hw₁ : nd₁.lock.writer = some .maint)
      (hw₂ : nd₂.lock.writer = some .maint)
      (hval₁ : nd₁.valid = true)
      (hval₂ : nd₂.valid = true)
      (hjoin : RoutingTree.RoutingJoin b₁ b₂ st.nextId st.tree tree') :
      CATreeStep imm params st (.joinCommit tree')
        { st with
          tree := tree'
          nextId := st.nextId + 1
          nodes := fun id ↦
            if id = st.nextId then some {
              ref := imm.join nd₁.ref nd₂.ref
              interval := ⟨nd₁.interval.lo, nd₂.interval.hi⟩
              valid := true
              lock := SeqLockState.init (LockOwner P)
              stats := 0
            } else if id = b₁ then some { nd₁ with valid := false }
            else if id = b₂ then some { nd₂ with valid := false }
            else st.nodes id
          maint := .joinUnlockTwo b₁ b₂ }
  /-- Low-contention join step 4: release write lock on `b₁`. -/
  | join_release_first (st : CATreeState P K V S) (b₁ b₂ : ℕ) (nd₁ : BaseNode P K V S)
      (hmaint : st.maint = .joinUnlockTwo b₁ b₂)
      (hnd₁ : st.nodes b₁ = some nd₁)
      (hw₁ : nd₁.lock.writer = some .maint) :
      CATreeStep imm params st .joinReleaseFirst
        { st with
          nodes := st.mapNode b₁ fun n ↦
            { n with lock := { seq := n.lock.seq + 1, writer := none, readers := n.lock.readers } }
          maint := .joinUnlockOne b₂ }
  /-- Low-contention join step 5: release write lock on `b₂`. -/
  | join_release_second (st : CATreeState P K V S) (b₂ : ℕ) (nd₂ : BaseNode P K V S)
      (hmaint : st.maint = .joinUnlockOne b₂)
      (hnd₂ : st.nodes b₂ = some nd₂)
      (hw₂ : nd₂.lock.writer = some .maint) :
      CATreeStep imm params st .joinReleaseSecond
        { st with
          nodes := st.mapNode b₂ fun n ↦
            { n with lock := { seq := n.lock.seq + 1, writer := none, readers := n.lock.readers } }
          maint := .idle }

/-- Labeled transition system (`Cslib.LTS`) for the concurrent optimized CA tree. -/
def caTreeLTS {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) (params : ContentionParams) :
    LTS (CATreeState P K V S) (CAAction P K V) where
  Tr := CATreeStep imm params

/-- Transition relation characterization for `caTreeLTS`. -/
theorem caTreeLTS_tr {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) (params : ContentionParams)
    (st st' : CATreeState P K V S) (a : CAAction P K V) :
    (caTreeLTS imm params).Tr st a st' ↔ CATreeStep imm params st a st' :=
  Iff.rfl

/-! ### Global structural, lock, and allocation invariant -/

/-- Global structural invariant of the concurrent optimized CA tree. -/
structure CATreeState.WellFormed {P K V S : Type*} [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) (st : CATreeState P K V S) : Prop where
  /-- The routing tree is well-ordered over `(-∞, +∞)`. -/
  tree_wo : st.tree.WellOrdered KeyInterval.univ
  /-- Base-node IDs appearing as leaves of `st.tree` are pairwise distinct. -/
  tree_nodup : ((st.tree.baseIntervals KeyInterval.univ).map Prod.fst).Nodup
  /-- Every allocated base node has ID `< st.nextId`. -/
  alloc_lt : ∀ id, (st.nodes id).isSome → id < st.nextId
  /-- Every allocated base node has a well-formed sequence lock. -/
  lock_wf : ∀ id nd, st.nodes id = some nd → nd.lock.WellFormed
  /-- Valid base nodes correspond 1-to-1 with leaves `(id, nd.interval)` of `st.tree`. -/
  valid_iff_mem : ∀ id nd, st.nodes id = some nd →
    (nd.valid = true ↔ (id, nd.interval) ∈ st.tree.baseIntervals KeyInterval.univ)
  /-- Every leaf `(id, I)` of `st.tree` is allocated in `st.nodes` as a valid node with
  interval `I`. -/
  mem_imp_valid : ∀ id I, (id, I) ∈ st.tree.baseIntervals KeyInterval.univ →
    ∃ nd, st.nodes id = some nd ∧ nd.valid = true ∧ nd.interval = I
  /-- Every item stored in any valid base node lies inside that base node's key interval. -/
  items_in_interval : st.tree.AllItemsInInterval KeyInterval.univ (st.baseMap imm)

end Papers.arxiv_1709_00722
