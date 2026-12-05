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

public import Papers.arxiv_1709_00722.ConcurrentCATreeInvariants

/-!
# Execution Traces and Post-Critical-Section Snapshot Equivalence

Defines finite indexed execution traces `CATreeTrace` of `caTreeLTS` and proves the core
snapshot-consistency theorems enabling deferred local traversal of immutable base-node references
outside critical sections (Sections 2 & 3 of `arXiv:1709.00722`):

## Main definitions

* `Papers.arxiv_1709_00722.CATreeTrace`: finite indexed execution trace starting at `caTreeInit`.
* `Papers.arxiv_1709_00722.WillValidateLookup`, `Papers.arxiv_1709_00722.WillValidateRange`:
  prophecy predicates characterizing successful optimistic sequence-lock validation.

## Main results

* `Papers.arxiv_1709_00722.CATreeTrace.seqlock_stable_between`: lifts
  `SeqLock.seqlock_no_writer_between` to any allocated base node along a `CATreeTrace`.
* `Papers.arxiv_1709_00722.optRange_deferred_traversal_eq_snapshot`: post-validation local
  immutable traversal of an optimistic multi-node range query equals the global range query at
  scan completion (Section 3, lines 149–155).
* `Papers.arxiv_1709_00722.lockRange_deferred_traversal_eq_snapshot`: post-unlock local
  immutable traversal of a read-lock fallback range query equals the global range query at
  reference-copy time (Section 2, line 120; Section 3, lines 149–155).
* `Papers.arxiv_1709_00722.optLookup_snapshot_eq` and
  `Papers.arxiv_1709_00722.lockLookup_snapshot_eq`: snapshot equivalence for optimistic and
  read-lock lookups.
-/

public section

namespace Papers.arxiv_1709_00722

open Cslib Cslib.Distributed.ConcurrentObjects

/-! ### Indexed finite execution traces -/

/-- A finite execution trace of `caTreeLTS imm params` of length `N`, starting from
`caTreeInit imm`. -/
structure CATreeTrace (P : Type*) {K V S : Type*} [DecidableEq P] [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) (params : ContentionParams) (N : ℕ) where
  /-- Sequence of global states at steps `0, 1, …, N`. -/
  states : Fin (N + 1) → CATreeState P K V S
  /-- Sequence of atomic transitions at steps `0, …, N - 1`. -/
  acts : Fin N → CAAction P K V
  /-- Trace begins at `caTreeInit imm`. -/
  hinit : states 0 = caTreeInit imm
  /-- Each adjacent pair of states is related by `CATreeStep`. -/
  hstep : ∀ i : Fin N, CATreeStep imm params (states i.castSucc) (acts i) (states i.succ)

namespace CATreeTrace

variable {P K V S : Type*} [DecidableEq P] [LinearOrder K]
  {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}

/-- State of trace `τ` at step `k` (clamped at `N` for convenience in arithmetic proofs). -/
def st (τ : CATreeTrace P imm params N) (k : ℕ) : CATreeState P K V S :=
  τ.states ⟨min k N, by omega⟩

theorem st_zero (τ : CATreeTrace P imm params N) : τ.st 0 = caTreeInit imm := by
  simpa [st] using τ.hinit

theorem st_last (τ : CATreeTrace P imm params N) : τ.st N = τ.states (Fin.last N) := by
  simp [st, Fin.last]

theorem st_eq_of_ge (τ : CATreeTrace P imm params N) {k : ℕ} (hk : N ≤ k) :
    τ.st k = τ.st N := by
  simp [st, Nat.min_eq_right hk]

theorem step_at (τ : CATreeTrace P imm params N) {k : ℕ} (hk : k < N) :
    CATreeStep imm params (τ.st k) (τ.acts ⟨k, hk⟩) (τ.st (k + 1)) := by
  have h1 : (⟨min k N, by omega⟩ : Fin (N + 1)) = (⟨k, hk⟩ : Fin N).castSucc := by
    ext; simp [Nat.min_eq_left (Nat.le_of_lt hk)]
  have h2 : (⟨min (k + 1) N, by omega⟩ : Fin (N + 1)) = (⟨k, hk⟩ : Fin N).succ := by
    ext; simp [Nat.min_eq_left hk]
  simpa [st, h1, h2] using τ.hstep ⟨k, hk⟩

/-- Convert any `Cslib.LTS.MTr` execution from `caTreeInit imm` into a `CATreeTrace`. -/
theorem ofMTr {tr : List (CAAction P K V)} {stEnd : CATreeState P K V S}
    (hreach : (caTreeLTS imm params).MTr (caTreeInit imm) tr stEnd) :
    ∃ (N : ℕ) (τ : CATreeTrace P imm params N), τ.st N = stEnd := by
  have haux : ∀ {s₀ s₁ : CATreeState P K V S} {l : List (CAAction P K V)},
      (caTreeLTS imm params).MTr s₀ l s₁ →
      ∃ (N : ℕ) (states : Fin (N + 1) → CATreeState P K V S) (acts : Fin N → CAAction P K V),
        states 0 = s₀ ∧ states (Fin.last N) = s₁ ∧
        ∀ i : Fin N, CATreeStep imm params (states i.castSucc) (acts i) (states i.succ) := by
    intro s₀ s₁ l h
    induction h with
    | @refl s =>
      refine ⟨0, fun _ ↦ s, fun i ↦ Fin.elim0 i, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | @stepL s₁' μ _ _ _ htr _ ih =>
      obtain ⟨N, states, acts, h0, hlast, hst⟩ := ih
      refine ⟨N + 1, Fin.cons s₁' states, Fin.cons μ acts, rfl, by simpa using hlast, fun i ↦ ?_⟩
      refine Fin.cases ?_ ?_ i
      · simpa [h0] using (caTreeLTS_tr imm params _ _ _).mp htr
      · intro j
        simpa using hst j
  obtain ⟨N, states, acts, h0, hlast, hst⟩ := haux hreach
  exact ⟨N, ⟨states, acts, h0, hst⟩, by rw [st_last]; exact hlast⟩

/-- Every state along a `CATreeTrace` satisfies `CATreeState.WellFormed`. -/
theorem wellFormed (τ : CATreeTrace P imm params N) (k : ℕ) : (τ.st k).WellFormed imm := by
  induction k with
  | zero => rw [τ.st_zero]; exact CATreeState.wellFormed_init imm
  | succ k ih =>
    by_cases hk : k < N
    · exact (τ.step_at hk).wellFormed ih
    · rw [τ.st_eq_of_ge (by omega), ← τ.st_eq_of_ge (k := k) (by omega)]
      exact ih

/-- `nextId` is monotonically non-decreasing along any `CATreeTrace`. -/
theorem nextId_mono (τ : CATreeTrace P imm params N) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (τ.st t₁).nextId ≤ (τ.st t₂).nextId := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    by_cases hm : m < N
    · exact (τ.step_at hm).nextId_le
    · rw [τ.st_eq_of_ge (k := m + 1) (by omega), τ.st_eq_of_ge (k := m) (by omega)]

/-- **Sequence-Lock Stability Bridge**: if base node `b` is allocated at `t₁` with even sequence
number `seqObs` and still has sequence number `seqObs` at `t₂ ≥ t₁`, then at every intermediate
step `t ∈ [t₁, t₂]`, node `b` remains allocated with identical `seq`, `writer = none`, `ref`,
`valid`, and `interval` (lifting `SeqLock.seqlock_no_writer_between`). -/
theorem seqlock_stable_between (τ : CATreeTrace P imm params N)
    {t₁ t₂ : ℕ} (ht₁₂ : t₁ ≤ t₂)
    {b : ℕ} {nd₁ nd₂ : BaseNode P K V S}
    (hnd₁ : (τ.st t₁).nodes b = some nd₁)
    (hnd₂ : (τ.st t₂).nodes b = some nd₂)
    (heven : nd₁.lock.seq % 2 = 0)
    (hseq : nd₁.lock.seq = nd₂.lock.seq) :
    ∀ t, t₁ ≤ t → t ≤ t₂ →
      ∃ nd, (τ.st t).nodes b = some nd ∧
        nd.lock.seq = nd₁.lock.seq ∧
        nd.lock.writer = none ∧
        nd.ref = nd₁.ref ∧
        nd.valid = nd₁.valid ∧
        nd.interval = nd₁.interval := by
  have hb_lt : b < (τ.st t₁).nextId := (τ.wellFormed t₁).alloc_lt b (by simp [hnd₁])
  let f : ℕ → ProtectedCell (LockOwner P) (Option (S × Bool × KeyInterval K)) :=
    fun d ↦ (τ.st (t₁ + d)).nodeCell b
  have hwf0 : (f 0).lock.WellFormed := by
    simp only [f, Nat.add_zero, CATreeState.nodeCell_some hnd₁]
    exact (τ.wellFormed t₁).lock_wf b nd₁ hnd₁
  have htrace : ∀ d, ProtectedStep (f d) (f (d + 1)) := fun d ↦ by
    dsimp only [f]
    by_cases hlt : t₁ + d < N
    · have hbd : b < (τ.st (t₁ + d)).nextId :=
        lt_of_lt_of_le hb_lt (τ.nextId_mono (Nat.le_add_right t₁ d))
      exact (τ.step_at hlt).nodeCell_protectedStep hbd
    · rw [τ.st_eq_of_ge (k := t₁ + (d + 1)) (by omega),
          τ.st_eq_of_ge (k := t₁ + d) (by omega)]
      exact ProtectedStep.stutter _
  have heven0 : (f 0).lock.seq % 2 = 0 := by
    simpa [f, CATreeState.nodeCell_some hnd₁] using heven
  have hseq0 : (f 0).lock.seq = (f (t₂ - t₁)).lock.seq := by
    have hadd : t₁ + (t₂ - t₁) = t₂ := by omega
    simp only [f, Nat.add_zero, hadd, CATreeState.nodeCell_some hnd₁,
      CATreeState.nodeCell_some hnd₂]
    exact hseq
  intro t ht₁ ht₂
  have hbet := seqlock_no_writer_between f hwf0 htrace heven0 hseq0
    (t - t₁) (Nat.zero_le _) (by omega)
  have ht_add : t₁ + (t - t₁) = t := by omega
  simp only [f, Nat.add_zero, ht_add, CATreeState.nodeCell_some hnd₁] at hbet
  cases hndt : (τ.st t).nodes b with
  | none =>
    rw [CATreeState.nodeCell_eq, hndt] at hbet
    cases hbet.2.2
  | some nd =>
    rw [CATreeState.nodeCell_some hndt] at hbet
    obtain ⟨hs, hw, hd⟩ := hbet
    injection hd with htuple
    obtain ⟨href, hval⟩ := Prod.mk.inj htuple
    obtain ⟨hval', hint'⟩ := Prod.mk.inj hval
    exact ⟨nd, rfl, hs, hw, href, hval', hint'⟩

end CATreeTrace

/-! ### Prophecy predicates for optimistic sequence-lock validation -/

/-- Prophecy predicate: starting at step `k` in trace `τ`, thread `p` stays in its current local
state until it executes `optLookupValidateOk p` at some step `tVal ≥ k`. -/
def WillValidateLookup {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) (p : P) (k : ℕ) : Prop :=
  ∃ tVal : ℕ, k ≤ tVal ∧ ∃ hlt : tVal < N,
    τ.acts ⟨tVal, hlt⟩ = .optLookupValidateOk p ∧
    ∀ t, k ≤ t → t ≤ tVal → (τ.st t).proc p = (τ.st k).proc p

/-- Characterization of `WillValidateLookup` for cross-module callers. -/
theorem willValidateLookup_iff {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    {τ : CATreeTrace P imm params N} {p : P} {k : ℕ} :
    WillValidateLookup τ p k ↔
      ∃ tVal : ℕ, k ≤ tVal ∧ ∃ hlt : tVal < N,
        τ.acts ⟨tVal, hlt⟩ = .optLookupValidateOk p ∧
        ∀ t, k ≤ t → t ≤ tVal → (τ.st t).proc p = (τ.st k).proc p :=
  Iff.rfl

/-- Prophecy predicate: starting at step `k` in trace `τ`, thread `p` remains in the
`optRangeValidate` phase until it executes `optRangeValidateDone p` at some step `tDone ≥ k`. -/
def WillValidateRange {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) (p : P) (k : ℕ) : Prop :=
  ∃ tDone : ℕ, k ≤ tDone ∧ ∃ hlt : tDone < N,
    τ.acts ⟨tDone, hlt⟩ = .optRangeValidateDone p ∧
    ∀ t, k ≤ t → t ≤ tDone →
      match (τ.st t).proc p with
      | .optRangeValidate _ _ _ _ => True
      | _ => False

/-- Characterization of `WillValidateRange` for cross-module callers. -/
theorem willValidateRange_iff {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    {τ : CATreeTrace P imm params N} {p : P} {k : ℕ} :
    WillValidateRange τ p k ↔
      ∃ tDone : ℕ, k ≤ tDone ∧ ∃ hlt : tDone < N,
        τ.acts ⟨tDone, hlt⟩ = .optRangeValidateDone p ∧
        ∀ t, k ≤ t → t ≤ tDone →
          match (τ.st t).proc p with
          | .optRangeValidate _ _ _ _ => True
          | _ => False :=
  Iff.rfl

/-! ### Trace-level invariants for optimistic scans and read-lock chains -/

/-- Per-step trace invariant tracking optimistic scan timestamps and contiguous read-locked
base-node chains for every thread `p`. -/
private def ProcTraceInv {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) (k : ℕ) (p : P) : Prop :=
  match (τ.st k).proc p with
  | .optLookupReadSeq key b seqObs =>
    ∃ t₀ ≤ k, ∃ nd₀, (τ.st t₀).nodes b = some nd₀ ∧ nd₀.valid = true ∧
      nd₀.lock.seq = seqObs ∧ seqObs % 2 = 0 ∧ nd₀.interval.contains key
  | .optRangeScan lo hi scanned =>
    ∀ (hne : scanned ≠ []),
      lo ≤ hi ∧
      (scanned.head hne).interval.contains lo ∧
      (∀ (i : ℕ) (hi1 : i + 1 < scanned.length),
        ∃ u, scanned[i].interval.hi = some u ∧ u ≤ hi ∧ scanned[i + 1].interval.contains u) ∧
      (∀ o ∈ scanned, ∃ t₀ ≤ k, ∃ nd₀, (τ.st t₀).nodes o.id = some nd₀ ∧
        nd₀.valid = true ∧ nd₀.lock.seq = o.seqObs ∧ o.seqObs % 2 = 0 ∧
        nd₀.ref = o.refObs ∧ nd₀.interval = o.interval)
  | .lockRangeAcquire lo hi locked =>
    ∀ (hne : locked ≠ []),
      lo ≤ hi ∧
      (locked.head hne).2.contains lo ∧
      RoutingTree.IsContiguousChain locked ∧
      (∀ (i : ℕ) (hi1 : i + 1 < locked.length),
        ∃ u, locked[i].2.hi = some u ∧ u ≤ hi) ∧
      (∀ x ∈ locked, ∃ nd, (τ.st k).nodes x.1 = some nd ∧
        nd.valid = true ∧ nd.interval = x.2 ∧ 0 < nd.lock.readers (.client p))
  | _ => True

/-- Helper: incrementing any reader count preserves `0 < nd.lock.readers (.client p)`. -/
private theorem readLock_inc_preserved {P K V S : Type*} [DecidableEq P]
    {st : CATreeState P K V S} {p q : P} {b : ℕ} {I : KeyInterval K} {nd : BaseNode P K V S}
    (hnd : st.nodes b = some nd) (hval : nd.valid = true) (hint : nd.interval = I)
    (hpos : 0 < nd.lock.readers (.client p)) :
    let nd' : BaseNode P K V S :=
      { nd with lock := { nd.lock with
          readers := Function.update nd.lock.readers (.client q)
            (nd.lock.readers (.client q) + 1) } }
    (st.mapNode b fun n ↦
      { n with lock := { n.lock with
          readers := Function.update n.lock.readers (.client q)
            (n.lock.readers (.client q) + 1) } }) b = some nd' ∧
    nd'.valid = true ∧ nd'.interval = I ∧ 0 < nd'.lock.readers (.client p) := by
  refine ⟨by simp [CATreeState.mapNode_eq, hnd], hval, hint, ?_⟩
  by_cases hqp : q = p
  · subst hqp; simp
  · have hne : LockOwner.client p ≠ LockOwner.client q :=
      fun h ↦ hqp (LockOwner.client.inj h).symm
    simpa [Function.update_of_ne hne] using hpos

/-- Helper: decrementing another thread `q ≠ p`'s reader count preserves `p`'s read lock. -/
private theorem readLock_dec_other_preserved {P K V S : Type*} [DecidableEq P]
    {st : CATreeState P K V S} {p q : P} (hqp : q ≠ p) {b : ℕ} {I : KeyInterval K}
    {nd : BaseNode P K V S}
    (hnd : st.nodes b = some nd) (hval : nd.valid = true) (hint : nd.interval = I)
    (hpos : 0 < nd.lock.readers (.client p)) :
    let nd' : BaseNode P K V S :=
      { nd with lock := { nd.lock with
          readers := Function.update nd.lock.readers (.client q)
            (nd.lock.readers (.client q) - 1) } }
    (st.mapNode b fun n ↦
      { n with lock := { n.lock with
          readers := Function.update n.lock.readers (.client q)
            (n.lock.readers (.client q) - 1) } }) b = some nd' ∧
    nd'.valid = true ∧ nd'.interval = I ∧ 0 < nd'.lock.readers (.client p) := by
  have hne : LockOwner.client p ≠ LockOwner.client q :=
    fun h ↦ hqp (LockOwner.client.inj h).symm
  exact ⟨by simp [CATreeState.mapNode_eq, hnd], hval, hint,
    by simpa [Function.update_of_ne hne] using hpos⟩

/-- Any single `CATreeStep` preserves a client thread's held shared read lock, validity, and
interval on base node `b` whenever thread `p` is in `lockRangeAcquire`. -/
private theorem readLock_preserved_of_step {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams}
    {st st' : CATreeState P K V S} {a : CAAction P K V}
    (hwf : st.WellFormed imm) (hstep : CATreeStep imm params st a st')
    {p : P} {lo hi : K} {locked : List (ℕ × KeyInterval K)}
    (hproc_p : st.proc p = .lockRangeAcquire lo hi locked)
    {b : ℕ} {I : KeyInterval K} {nd : BaseNode P K V S}
    (hnd : st.nodes b = some nd) (hval : nd.valid = true) (hint : nd.interval = I)
    (hpos : 0 < nd.lock.readers (.client p)) :
    ∃ nd', st'.nodes b = some nd' ∧ nd'.valid = true ∧ nd'.interval = I ∧
      0 < nd'.lock.readers (.client p) := by
  have hnow : nd.lock.writer = none :=
    (hwf.lock_wf b nd hnd).writer_eq_none_of_reader_pos hpos
  have hb_lt : b < st.nextId := hwf.alloc_lt b (by simp [hnd])
  cases hstep with
  | invoke_lookup | invoke_insert | invoke_remove | invoke_range
  | opt_lookup_read_seq | opt_lookup_copy_ref | opt_lookup_validate_ok | opt_lookup_validate_fail
  | lock_lookup_copy_ref | local_lookup_eval
  | opt_range_empty | opt_range_scan_first | opt_range_scan_next | opt_range_finish_scan
  | opt_range_validate_step_ok | opt_range_validate_done | opt_range_validate_fail
  | lock_range_finish_unlock | local_range_eval | respond =>
    exact ⟨nd, hnd, hval, hint, hpos⟩
  | upd_acquire q _ b' nd' _ _ _ hnd' _ hnor' =>
    have hne : b ≠ b' := by
      rintro rfl
      rw [hnd] at hnd'; injection hnd' with heq; subst heq
      have := hnor' (.client p); omega
    exact ⟨nd, by simp [CATreeState.mapNode_eq, hne, hnd], hval, hint, hpos⟩
  | upd_retry_invalid q _ b' nd' _ hnd' hw' _ =>
    have hne : b ≠ b' := by
      rintro rfl
      rw [hnd] at hnd'; injection hnd' with heq; subst heq
      rw [hnow] at hw'; cases hw'
    exact ⟨nd, by simp [CATreeState.mapNode_eq, hne, hnd], hval, hint, hpos⟩
  | upd_commit q _ b' nd' _ hnd' hw' _ _ =>
    have hne : b ≠ b' := by
      rintro rfl
      rw [hnd] at hnd'; injection hnd' with heq; subst heq
      rw [hnow] at hw'; cases hw'
    exact ⟨nd, by simp [CATreeState.mapNode_eq, hne, hnd], hval, hint, hpos⟩
  | upd_release q b' _ nd' _ hnd' hw' =>
    have hne : b ≠ b' := by
      rintro rfl
      rw [hnd] at hnd'; injection hnd' with heq; subst heq
      rw [hnow] at hw'; cases hw'
    exact ⟨nd, by simp [CATreeState.mapNode_eq, hne, hnd], hval, hint, hpos⟩
  | lock_lookup_acquire q _ b' _ _ _ _ _ =>
    by_cases hbb : b = b'
    · subst hbb; exact ⟨_, readLock_inc_preserved (q := q) hnd hval hint hpos⟩
    · exact ⟨nd, by simp [CATreeState.mapNode_eq, hbb, hnd], hval, hint, hpos⟩
  | lock_lookup_retry_invalid q _ b' _ hloc' _ _ _ =>
    have hqp : q ≠ p := fun h ↦ by subst h; rw [hproc_p] at hloc'; cases hloc'
    by_cases hbb : b = b'
    · subst hbb; exact ⟨_, readLock_dec_other_preserved hqp hnd hval hint hpos⟩
    · exact ⟨nd, by simp [CATreeState.mapNode_eq, hbb, hnd], hval, hint, hpos⟩
  | lock_lookup_release q _ b' _ _ hloc' _ _ =>
    have hqp : q ≠ p := fun h ↦ by subst h; rw [hproc_p] at hloc'; cases hloc'
    by_cases hbb : b = b'
    · subst hbb; exact ⟨_, readLock_dec_other_preserved hqp hnd hval hint hpos⟩
    · exact ⟨nd, by simp [CATreeState.mapNode_eq, hbb, hnd], hval, hint, hpos⟩
  | lock_range_acquire_first q _ _ b' _ _ _ _ _ _ _ _ =>
    by_cases hbb : b = b'
    · subst hbb; exact ⟨_, readLock_inc_preserved (q := q) hnd hval hint hpos⟩
    · exact ⟨nd, by simp [CATreeState.mapNode_eq, hbb, hnd], hval, hint, hpos⟩
  | lock_range_acquire_next q _ _ _ _ _ b' _ _ _ _ _ _ _ _ _ _ =>
    by_cases hbb : b = b'
    · subst hbb; exact ⟨_, readLock_inc_preserved (q := q) hnd hval hint hpos⟩
    · exact ⟨nd, by simp [CATreeState.mapNode_eq, hbb, hnd], hval, hint, hpos⟩
  | lock_range_copy_refs q _ _ locked' _ _ _ _ _ _ _ =>
    refine ⟨if b ∈ locked'.map Prod.fst then
      { nd with stats := updateStatsOnRangeQuery params nd.stats locked'.length } else nd,
      by simp [CATreeState.applyRangeStats_eq, hnd], ?_, ?_, ?_⟩
    · split_ifs <;> exact hval
    · split_ifs <;> exact hint
    · split_ifs <;> exact hpos
  | lock_range_release_step q _ _ b' _ _ _ _ hloc' _ _ =>
    have hqp : q ≠ p := fun h ↦ by subst h; rw [hproc_p] at hloc'; cases hloc'
    by_cases hbb : b = b'
    · subst hbb; exact ⟨_, readLock_dec_other_preserved hqp hnd hval hint hpos⟩
    · exact ⟨nd, by simp [CATreeState.mapNode_eq, hbb, hnd], hval, hint, hpos⟩
  | split_acquire b' nd' _ hnd' _ _ hnor' =>
    have hne : b ≠ b' := by
      rintro rfl
      rw [hnd] at hnd'; injection hnd' with heq; subst heq
      have := hnor' (.client p); omega
    exact ⟨nd, by simp [CATreeState.mapNode_eq, hne, hnd], hval, hint, hpos⟩
  | split_commit b' _ nd' _ hnd' hw' _ _ =>
    have h1 : b ≠ st.nextId := by omega
    have h2 : b ≠ st.nextId + 1 := by omega
    have h3 : b ≠ b' := by
      rintro rfl
      rw [hnd] at hnd'; injection hnd' with heq; subst heq
      rw [hnow] at hw'; cases hw'
    exact ⟨nd, by simp [h1, h2, h3, hnd], hval, hint, hpos⟩
  | split_release b' nd' _ hnd' hw' =>
    have hne : b ≠ b' := by
      rintro rfl
      rw [hnd] at hnd'; injection hnd' with heq; subst heq
      rw [hnow] at hw'; cases hw'
    exact ⟨nd, by simp [CATreeState.mapNode_eq, hne, hnd], hval, hint, hpos⟩
  | join_acquire_first b' nd' _ hnd' _ _ hnor' =>
    have hne : b ≠ b' := by
      rintro rfl
      rw [hnd] at hnd'; injection hnd' with heq; subst heq
      have := hnor' (.client p); omega
    exact ⟨nd, by simp [CATreeState.mapNode_eq, hne, hnd], hval, hint, hpos⟩
  | join_acquire_second _ b' nd' _ _ hnd' _ _ hnor' =>
    have hne : b ≠ b' := by
      rintro rfl
      rw [hnd] at hnd'; injection hnd' with heq; subst heq
      have := hnor' (.client p); omega
    exact ⟨nd, by simp [CATreeState.mapNode_eq, hne, hnd], hval, hint, hpos⟩
  | join_abort b' nd' _ hnd' hw' =>
    have hne : b ≠ b' := by
      rintro rfl
      rw [hnd] at hnd'; injection hnd' with heq; subst heq
      rw [hnow] at hw'; cases hw'
    exact ⟨nd, by simp [CATreeState.mapNode_eq, hne, hnd], hval, hint, hpos⟩
  | join_commit b₁ b₂ nd₁ nd₂ _ _ _ hnd₁ hnd₂ hw₁ hw₂ _ _ _ =>
    have h1 : b ≠ st.nextId := by omega
    have h2 : b ≠ b₁ := by
      rintro rfl
      rw [hnd] at hnd₁; injection hnd₁ with heq; subst heq
      rw [hnow] at hw₁; cases hw₁
    have h3 : b ≠ b₂ := by
      rintro rfl
      rw [hnd] at hnd₂; injection hnd₂ with heq; subst heq
      rw [hnow] at hw₂; cases hw₂
    exact ⟨nd, by simp [h1, h2, h3, hnd], hval, hint, hpos⟩
  | join_release_first b₁ _ nd₁ _ hnd₁ hw₁ =>
    have hne : b ≠ b₁ := by
      rintro rfl
      rw [hnd] at hnd₁; injection hnd₁ with heq; subst heq
      rw [hnow] at hw₁; cases hw₁
    exact ⟨nd, by simp [CATreeState.mapNode_eq, hne, hnd], hval, hint, hpos⟩
  | join_release_second b₂ nd₂ _ hnd₂ hw₂ =>
    have hne : b ≠ b₂ := by
      rintro rfl
      rw [hnd] at hnd₂; injection hnd₂ with heq; subst heq
      rw [hnow] at hw₂; cases hw₂
    exact ⟨nd, by simp [CATreeState.mapNode_eq, hne, hnd], hval, hint, hpos⟩

/-- Helper: if thread `q`'s local state is unchanged at step `k < N`, then `ProcTraceInv τ k q`
carries directly to `ProcTraceInv τ (k + 1) q`. -/
private theorem procTraceInv_of_proc_eq {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) {k : ℕ} (hk : k < N) {q : P}
    (hinv : ProcTraceInv τ k q) (heq : (τ.st (k + 1)).proc q = (τ.st k).proc q) :
    ProcTraceInv τ (k + 1) q := by
  unfold ProcTraceInv at hinv ⊢
  rw [heq]
  cases hloc : (τ.st k).proc q <;> rw [hloc] at hinv
  case optLookupReadSeq key b seqObs =>
    obtain ⟨t₀, ht₀, nd₀, h⟩ := hinv
    exact ⟨t₀, by omega, nd₀, h⟩
  case optRangeScan lo hi scanned =>
    intro hne
    obtain ⟨hlohi, hhead, hchain, hobs⟩ := hinv hne
    exact ⟨hlohi, hhead, hchain, fun o ho ↦ by
      obtain ⟨t₀, ht₀, nd₀, h⟩ := hobs o ho
      exact ⟨t₀, by omega, nd₀, h⟩⟩
  case lockRangeAcquire lo hi locked =>
    intro hne
    obtain ⟨hlohi, hhead, hch, hstep_hi, hlocks⟩ := hinv hne
    refine ⟨hlohi, hhead, hch, hstep_hi, fun x hx ↦ ?_⟩
    obtain ⟨nd, hnd, hval, hint, hpos⟩ := hlocks x hx
    exact readLock_preserved_of_step (τ.wellFormed k) (τ.step_at hk) hloc hnd hval hint hpos
  all_goals trivial

/-- Every thread satisfies `ProcTraceInv τ k p` at every step `k` of a `CATreeTrace`. -/
private theorem procTraceInv_hold {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) (k : ℕ) (p : P) :
    ProcTraceInv τ k p := by
  induction k generalizing p with
  | zero =>
    unfold ProcTraceInv
    rw [τ.st_zero, caTreeInit_proc]
    trivial
  | succ k ih =>
    by_cases hk : k < N
    · have hstep := τ.step_at hk
      have hwf := τ.wellFormed k
      have hsame : ∀ {q : P}, (τ.st (k + 1)).proc q = (τ.st k).proc q →
          ProcTraceInv τ (k + 1) q := fun heq ↦ procTraceInv_of_proc_eq τ hk (ih _) heq
      generalize hact_k : τ.acts ⟨k, hk⟩ = act at hstep
      generalize hst_k : τ.st k = st at hstep hwf
      generalize hst_k1 : τ.st (k + 1) = st' at hstep
      cases hstep with
      | split_acquire | split_commit | split_release
      | join_acquire_first | join_acquire_second | join_abort
      | join_commit | join_release_first | join_release_second =>
        exact hsame (by rw [hst_k1, hst_k])
      | invoke_lookup q _ _ | invoke_insert q _ _ _ | invoke_remove q _ _
      | upd_acquire q _ _ _ _ _ _ _ _ _ | upd_retry_invalid q _ _ _ _ _ _ _
      | upd_commit q _ _ _ _ _ _ _ _ | upd_release q _ _ _ _ _ _
      | opt_lookup_copy_ref q _ _ _ _ _ _ | opt_lookup_validate_ok q _ _ _ _ _ _ _ _
      | opt_lookup_validate_fail q _ _ _ _ _ _ _ _
      | lock_lookup_acquire q _ _ _ _ _ _ _ | lock_lookup_retry_invalid q _ _ _ _ _ _ _
      | lock_lookup_copy_ref q _ _ _ _ _ _ _ _ | lock_lookup_release q _ _ _ _ _ _ _
      | local_lookup_eval q _ _ _ | opt_range_empty q _ _ _ _
      | opt_range_finish_scan q _ _ _ _ _ _ _
      | opt_range_validate_step_ok q _ _ _ _ _ _ _ _ _
      | opt_range_validate_done q _ _ _ _
      | lock_range_copy_refs q _ _ _ _ _ _ _ _ _ _
      | lock_range_release_step q _ _ _ _ _ _ _ _ _ _
      | lock_range_finish_unlock q _ _ _ _ | local_range_eval q _ _ _ _ | respond q _ _ =>
        by_cases hpq : p = q
        · subst hpq
          unfold ProcTraceInv
          rw [hst_k1]; simp
        · exact hsame (by rw [hst_k1, hst_k]; simp [hpq])
      | invoke_range q lo hi _ =>
        by_cases hpq : p = q
        · subst hpq
          unfold ProcTraceInv
          rw [hst_k1]; simp
        · exact hsame (by rw [hst_k1, hst_k]; simp [hpq])
      | opt_range_validate_fail q lo hi _ _ _ _ _ _ _ =>
        by_cases hpq : p = q
        · subst hpq
          unfold ProcTraceInv
          rw [hst_k1]; simp
        · exact hsame (by rw [hst_k1, hst_k]; simp [hpq])
      | opt_lookup_read_seq q key b nd _ _ hnd hval heven hcon =>
        by_cases hpq : p = q
        · subst hpq
          unfold ProcTraceInv
          rw [hst_k1]
          simp only [Function.update_self]
          exact ⟨k, Nat.le_succ k, nd, by rwa [hst_k], hval, rfl, heven, hcon⟩
        · exact hsame (by rw [hst_k1, hst_k]; simp [hpq])
      | opt_range_scan_first q lo hi b nd _ hlohi _ hnd hval heven hcon =>
        by_cases hpq : p = q
        · subst hpq
          unfold ProcTraceInv
          rw [hst_k1]
          simp only [Function.update_self]
          refine fun _ ↦ ⟨hlohi, hcon, fun i hi1 ↦ by simp at hi1, fun o ho ↦ ?_⟩
          simp only [List.mem_singleton] at ho
          subst ho
          exact ⟨k, Nat.le_succ k, nd, by rwa [hst_k], hval, rfl, heven, rfl, rfl⟩
        · exact hsame (by rw [hst_k1, hst_k]; simp [hpq])
      | opt_range_scan_next q lo hi u scanned hne b nd hloc hlohi hlast huhi _ hnd hval
          heven hcon =>
        by_cases hpq : p = q
        · subst hpq
          have hprev := ih p
          unfold ProcTraceInv at hprev ⊢
          rw [hst_k, hloc] at hprev
          obtain ⟨_, hhead, hchain, hobs⟩ := hprev hne
          rw [hst_k1]
          simp only [Function.update_self]
          refine fun hne' ↦ ⟨hlohi, ?_, ?_, ?_⟩
          · rw [List.head_append_of_ne_nil hne]
            exact hhead
          · intro i hi1
            rw [List.length_append, List.length_singleton] at hi1
            by_cases hlt : i + 1 < scanned.length
            · have hi_s : i < scanned.length := by omega
              rw [List.getElem_append_left hi_s, List.getElem_append_left hlt]
              exact hchain i hlt
            · have hi_eq : i = scanned.length - 1 := by omega
              have hi_s : i < scanned.length := by omega
              have hi1_ge : scanned.length ≤ i + 1 := by omega
              rw [List.getElem_append_left hi_s, List.getElem_append_right hi1_ge]
              have hzero : i + 1 - scanned.length = 0 := by omega
              simp only [hzero, List.getElem_singleton]
              have hlast_eq : scanned[i]'hi_s = scanned.getLast hne := by
                rw [List.getLast_eq_getElem]; congr 1
              rw [hlast_eq]
              exact ⟨u, hlast, huhi, hcon⟩
          · intro o ho
            rcases List.mem_append.mp ho with ho_old | ho_new
            · obtain ⟨t₀, ht₀, nd₀, h⟩ := hobs o ho_old
              exact ⟨t₀, by omega, nd₀, h⟩
            · simp only [List.mem_singleton] at ho_new
              subst ho_new
              exact ⟨k, Nat.le_succ k, nd, by rwa [hst_k], hval, rfl, heven, rfl, rfl⟩
        · exact hsame (by rw [hst_k1, hst_k]; simp [hpq])
      | lock_range_acquire_first q lo hi b nd _ hlohi _ hnd _ hval hcon =>
        by_cases hpq : p = q
        · subst hpq
          unfold ProcTraceInv
          rw [hst_k1]
          simp only [Function.update_self]
          refine fun _ ↦ ⟨hlohi, hcon, RoutingTree.isContiguousChain_iff.mpr fun i hi1 ↦ by
            simp at hi1, fun i hi1 ↦ by simp at hi1, fun x hx ↦ ?_⟩
          simp only [List.mem_singleton] at hx
          subst hx
          let nd' : BaseNode P K V S :=
            { nd with lock := { nd.lock with
                readers := Function.update nd.lock.readers (.client p)
                  (nd.lock.readers (.client p) + 1) } }
          exact ⟨nd', by simp [nd', CATreeState.mapNode_eq, hnd], hval, rfl, by simp [nd']⟩
        · exact hsame (by rw [hst_k1, hst_k]; simp [hpq])
      | lock_range_acquire_next q lo hi u locked hne b nd hloc hlohi hlast huhi _ hnd _ hval hcon =>
        by_cases hpq : p = q
        · subst hpq
          have hprev := ih p
          unfold ProcTraceInv at hprev ⊢
          rw [hst_k, hloc] at hprev
          obtain ⟨_, hhead, hch, hstep_hi, hlocks⟩ := hprev hne
          have hlast_mem : locked.getLast hne ∈ locked := List.getLast_mem hne
          obtain ⟨ndLast, hndLast, hvalLast, hintLast, _⟩ := hlocks _ hlast_mem
          have hmemLast : ((locked.getLast hne).1, (locked.getLast hne).2) ∈
              st.tree.baseIntervals KeyInterval.univ :=
            hintLast ▸ (hwf.valid_iff_mem _ ndLast hndLast).mp hvalLast
          have hmemB : (b, nd.interval) ∈ st.tree.baseIntervals KeyInterval.univ :=
            (hwf.valid_iff_mem b nd hnd).mp hval
          have hloB : nd.interval.lo = some u :=
            RoutingTree.adjacent_of_hi_contains hwf.tree_wo hmemLast hmemB hlast hcon
          rw [hst_k1]
          simp only [Function.update_self]
          refine fun hne' ↦ ⟨hlohi, ?_, ?_, ?_, ?_⟩
          · rw [List.head_append_of_ne_nil hne]
            exact hhead
          · refine RoutingTree.isContiguousChain_iff.mpr fun i hi1 ↦ ?_
            rw [List.length_append, List.length_singleton] at hi1
            by_cases hlt : i + 1 < locked.length
            · have hi_s : i < locked.length := by omega
              rw [List.getElem_append_left hi_s, List.getElem_append_left hlt]
              exact RoutingTree.isContiguousChain_iff.mp hch i hlt
            · have hi_eq : i = locked.length - 1 := by omega
              have hi_s : i < locked.length := by omega
              have hi1_ge : locked.length ≤ i + 1 := by omega
              rw [List.getElem_append_left hi_s, List.getElem_append_right hi1_ge]
              have hzero : i + 1 - locked.length = 0 := by omega
              simp only [hzero, List.getElem_singleton]
              have hlast_eq : locked[i]'hi_s = locked.getLast hne := by
                rw [List.getLast_eq_getElem]; congr 1
              rw [hlast_eq]
              exact ⟨u, hlast, hloB⟩
          · intro i hi1
            rw [List.length_append, List.length_singleton] at hi1
            by_cases hlt : i + 1 < locked.length
            · have hi_s : i < locked.length := by omega
              rw [List.getElem_append_left hi_s]
              exact hstep_hi i hlt
            · have hi_eq : i = locked.length - 1 := by omega
              have hi_s : i < locked.length := by omega
              rw [List.getElem_append_left hi_s]
              have hlast_eq : locked[i]'hi_s = locked.getLast hne := by
                rw [List.getLast_eq_getElem]; congr 1
              rw [hlast_eq]
              exact ⟨u, hlast, huhi⟩
          · intro x hx
            rcases List.mem_append.mp hx with hx_old | hx_new
            · obtain ⟨nd₀, hnd₀, hval₀, hint₀, hpos₀⟩ := hlocks x hx_old
              by_cases hxb : x.1 = b
              · rw [hxb] at hnd₀ ⊢
                rw [hnd] at hnd₀; injection hnd₀ with heq; subst heq
                exact ⟨_, readLock_inc_preserved (q := p) hnd hval₀ hint₀ hpos₀⟩
              · exact ⟨nd₀, by simp [CATreeState.mapNode_eq, hxb, hnd₀], hval₀, hint₀, hpos₀⟩
            · simp only [List.mem_singleton] at hx_new
              subst hx_new
              let nd' : BaseNode P K V S :=
                { nd with lock := { nd.lock with
                    readers := Function.update nd.lock.readers (.client p)
                      (nd.lock.readers (.client p) + 1) } }
              exact ⟨nd', by simp [nd', CATreeState.mapNode_eq, hnd], hval, rfl, by simp [nd']⟩
        · exact hsame (by rw [hst_k1, hst_k]; simp [hpq])
    · have heq : τ.st (k + 1) = τ.st k := by
        rw [τ.st_eq_of_ge (by omega), τ.st_eq_of_ge (k := k) (by omega)]
      have hprev := ih p
      unfold ProcTraceInv at hprev ⊢
      rw [heq]
      cases hloc : (τ.st k).proc p <;> rw [hloc] at hprev
      case optLookupReadSeq key b seqObs =>
        obtain ⟨t₀, ht₀, nd₀, h⟩ := hprev
        exact ⟨t₀, by omega, nd₀, h⟩
      case optRangeScan lo hi scanned =>
        intro hne
        obtain ⟨hlohi, hhead, hchain, hobs⟩ := hprev hne
        exact ⟨hlohi, hhead, hchain, fun o ho ↦ by
          obtain ⟨t₀, ht₀, nd₀, h⟩ := hobs o ho
          exact ⟨t₀, by omega, nd₀, h⟩⟩
      case lockRangeAcquire lo hi locked =>
        exact hprev
      all_goals trivial

/-! ### Discrete intermediate-value extraction for multi-node optimistic validation -/

/-- Discrete intermediate value theorem: any integer sequence increasing by at most `1` per step
attains every intermediate value `y ∈ [f a, f b)`. -/
private theorem discrete_ivt {f : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ t, a ≤ t → t < b → f (t + 1) = f t ∨ f (t + 1) = f t + 1)
    {y : ℕ} (hlo : f a ≤ y) (hhi : y < f b) :
    ∃ t, a ≤ t ∧ t < b ∧ f t = y ∧ f (t + 1) = y + 1 := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; omega
  | succ b ih =>
    by_cases hlt : y < f b
    · have hab' : a ≤ b := by
        by_contra h
        have hEq : a = b + 1 := by omega
        subst hEq; omega
      obtain ⟨t, ht1, ht2, hft, hft1⟩ := ih hab' (fun t h1 h2 ↦ hstep t h1 (by omega)) hlt
      exact ⟨t, ht1, by omega, hft, hft1⟩
    · have hab' : a ≤ b := by
        by_contra h
        have hEq : a = b + 1 := by omega
        subst hEq; omega
      have hsb := hstep b hab' (Nat.lt_succ_self b)
      rcases hsb with heq | hinc
      · omega
      · exact ⟨b, hab', Nat.lt_succ_self b, by omega, by omega⟩

/-- Case classification for any transition starting from `st.proc p = .optRangeValidate lo hi
scanned idx`. -/
private theorem step_optRangeValidate_cases {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams}
    {st st' : CATreeState P K V S} {a : CAAction P K V}
    (hstep : CATreeStep imm params st a st') {p : P} {lo hi : K}
    {scanned : List (ScannedBase K S)} {idx : ℕ}
    (hloc : st.proc p = .optRangeValidate lo hi scanned idx) :
    st'.proc p = .optRangeValidate lo hi scanned idx ∨
    (a = .optRangeValidateStepOk p ∧
      st'.proc p = .optRangeValidate lo hi scanned (idx + 1) ∧
      ∃ (hidx : idx < scanned.length) (nd : BaseNode P K V S),
        st.nodes scanned[idx].id = some nd ∧ nd.lock.seq = scanned[idx].seqObs) ∨
    (a = .optRangeValidateDone p ∧ idx = scanned.length ∧
      st'.proc p = .localRange lo hi (scanned.map (·.refObs))) ∨
    (a = .optRangeValidateFail p ∧ st'.proc p = .lockRangeAcquire lo hi []) := by
  cases hstep with
  | split_acquire | split_commit | split_release
  | join_acquire_first | join_acquire_second | join_abort
  | join_commit | join_release_first | join_release_second =>
    exact Or.inl hloc
  | opt_range_validate_step_ok q lo' hi' sc' idx' hidx' nd' hloc' hnd' hseq' =>
    by_cases hqp : q = p
    · subst hqp
      rw [hloc] at hloc'
      injection hloc' with hlo' hhi' hsc' hidx_eq
      subst hlo'; subst hhi'; subst hsc'; subst hidx_eq
      exact Or.inr (Or.inl ⟨rfl, by simp, hidx', nd', hnd', hseq'⟩)
    · exact Or.inl (by simp [Ne.symm hqp, hloc])
  | opt_range_validate_done q lo' hi' sc' hloc' =>
    by_cases hqp : q = p
    · subst hqp
      rw [hloc] at hloc'
      injection hloc' with hlo' hhi' hsc' hidx_eq
      subst hlo'; subst hhi'; subst hsc'; subst hidx_eq
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp⟩))
    · exact Or.inl (by simp [Ne.symm hqp, hloc])
  | opt_range_validate_fail q lo' hi' sc' idx' _ _ hloc' _ _ =>
    by_cases hqp : q = p
    · subst hqp
      rw [hloc] at hloc'
      injection hloc' with hlo' hhi' _ _
      subst hlo'; subst hhi'
      exact Or.inr (Or.inr (Or.inr ⟨rfl, by simp⟩))
    · exact Or.inl (by simp [Ne.symm hqp, hloc])
  | invoke_lookup q _ hloc' | invoke_insert q _ _ hloc' | invoke_remove q _ hloc'
  | invoke_range q _ _ hloc'
  | upd_acquire q _ _ _ _ hloc' _ _ _ _ | upd_retry_invalid q _ _ _ hloc' _ _ _
  | upd_commit q _ _ _ hloc' _ _ _ _ | upd_release q _ _ _ hloc' _ _
  | opt_lookup_read_seq q _ _ _ hloc' _ _ _ _ _ | opt_lookup_copy_ref q _ _ _ _ hloc' _
  | opt_lookup_validate_ok q _ _ _ _ _ hloc' _ _ | opt_lookup_validate_fail q _ _ _ _ _ hloc' _ _
  | lock_lookup_acquire q _ _ _ hloc' _ _ _ | lock_lookup_retry_invalid q _ _ _ hloc' _ _ _
  | lock_lookup_copy_ref q _ _ _ hloc' _ _ _ _ | lock_lookup_release q _ _ _ _ hloc' _ _
  | local_lookup_eval q _ _ hloc' | opt_range_empty q _ _ hloc' _
  | opt_range_scan_first q _ _ _ _ hloc' _ _ _ _ _ _
  | opt_range_scan_next q _ _ _ _ _ _ _ hloc' _ _ _ _ _ _ _ _
  | opt_range_finish_scan q _ _ _ _ hloc' _ _
  | lock_range_acquire_first q _ _ _ _ hloc' _ _ _ _ _ _
  | lock_range_acquire_next q _ _ _ _ _ _ _ hloc' _ _ _ _ _ _ _ _
  | lock_range_copy_refs q _ _ _ _ _ hloc' _ _ _ _
  | lock_range_release_step q _ _ _ _ _ _ _ hloc' _ _
  | lock_range_finish_unlock q _ _ _ hloc' | local_range_eval q _ _ _ hloc' | respond q _ hloc' =>
    have hqp : q ≠ p := fun h ↦ by subst h; rw [hloc] at hloc'; cases hloc'
    exact Or.inl (by simp [Ne.symm hqp, hloc])

/-- Whenever an optimistic range query enters `.optRangeValidate lo hi scanned 0` at `k₁` and
satisfies `WillValidateRange τ p k₁`, every scanned entry `j < scanned.length` has a future
validation step `tVal ≥ k₁` where `scanned[j].id` still has sequence number `scanned[j].seqObs`.
-/
private theorem optRange_extract_validations {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) {p : P} {k₁ : ℕ} {lo hi : K}
    {scanned : List (ScannedBase K S)}
    (hstart : (τ.st k₁).proc p = .optRangeValidate lo hi scanned 0)
    (hwill : WillValidateRange τ p k₁) :
    ∀ (j : ℕ) (hj : j < scanned.length),
      ∃ tVal, k₁ ≤ tVal ∧ ∃ nd₂, (τ.st tVal).nodes scanned[j].id = some nd₂ ∧
        nd₂.lock.seq = scanned[j].seqObs := by
  obtain ⟨tDone, hk₁_le, htDone_lt, hact_done, hstay⟩ := hwill
  have hkeep : ∀ t, k₁ ≤ t → t ≤ tDone →
      ∃ idx, (τ.st t).proc p = .optRangeValidate lo hi scanned idx := by
    intro t ht1 ht2
    have hdiff : ∀ d, k₁ + d ≤ tDone →
        ∃ idx, (τ.st (k₁ + d)).proc p = .optRangeValidate lo hi scanned idx := by
      intro d
      induction d with
      | zero => intro _; exact ⟨0, by simpa using hstart⟩
      | succ d ih =>
        intro hd
        obtain ⟨idx, hidx⟩ := ih (by omega)
        have hnext_val := hstay (k₁ + d + 1) (by omega) (by omega)
        rcases step_optRangeValidate_cases (τ.step_at (by omega : k₁ + d < N)) hidx with
          h0 | ⟨_, h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, h3⟩
        · exact ⟨idx, by simpa [Nat.add_assoc] using h0⟩
        · exact ⟨idx + 1, by simpa [Nat.add_assoc] using h1⟩
        · rw [h2] at hnext_val; cases hnext_val
        · rw [h3] at hnext_val; cases hnext_val
    have hadd : k₁ + (t - k₁) = t := by omega
    rw [← hadd]
    exact hdiff (t - k₁) (by omega)
  let getIdx : ℕ → ℕ := fun t ↦
    match (τ.st t).proc p with
    | .optRangeValidate _ _ _ idx => idx
    | _ => 0
  have hgetIdx_start : getIdx k₁ = 0 := by simp [getIdx, hstart]
  have hgetIdx_done : getIdx tDone = scanned.length := by
    obtain ⟨idx, hidx⟩ := hkeep tDone hk₁_le le_rfl
    have hst := τ.step_at htDone_lt
    rw [hact_done] at hst
    rcases step_optRangeValidate_cases hst hidx with
      h0 | ⟨hact, _, _⟩ | ⟨_, hlen, _⟩ | ⟨hact, _⟩
    · generalize hnext_done : τ.st (tDone + 1) = sNext at hst h0
      cases hst with
      | opt_range_validate_done _ _ _ _ _ => simp at h0
    · cases hact
    · simp [getIdx, hidx, hlen]
    · cases hact
  have hgetIdx_step : ∀ t, k₁ ≤ t → t < tDone →
      getIdx (t + 1) = getIdx t ∨ getIdx (t + 1) = getIdx t + 1 := by
    intro t ht1 ht2
    obtain ⟨idx, hidx⟩ := hkeep t ht1 (Nat.le_of_lt ht2)
    have hnext_val := hstay (t + 1) (by omega) ht2
    rcases step_optRangeValidate_cases (τ.step_at (by omega : t < N)) hidx with
      h0 | ⟨_, h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, h3⟩
    · left; simp [getIdx, h0, hidx]
    · right; simp [getIdx, h1, hidx]
    · rw [h2] at hnext_val; cases hnext_val
    · rw [h3] at hnext_val; cases hnext_val
  intro j hj
  obtain ⟨tVal, ht1, ht2, hft, hft1⟩ :=
    discrete_ivt (y := j) hk₁_le hgetIdx_step (by rw [hgetIdx_start]; exact Nat.zero_le j)
      (by rwa [hgetIdx_done])
  obtain ⟨idx, hidx⟩ := hkeep tVal ht1 (Nat.le_of_lt ht2)
  have hidx_eq : idx = j := by simpa [getIdx, hidx] using hft
  subst idx
  have hnext_val := hstay (tVal + 1) (by omega) ht2
  rcases step_optRangeValidate_cases (τ.step_at (by omega : tVal < N)) hidx with
    h0 | ⟨_, _, _, nd₂, hnd₂, hseq₂⟩ | ⟨_, _, h2⟩ | ⟨_, h3⟩
  · have : getIdx (tVal + 1) = j := by simp [getIdx, h0]
    omega
  · exact ⟨tVal, ht1, nd₂, hnd₂, hseq₂⟩
  · rw [h2] at hnext_val; cases hnext_val
  · rw [h3] at hnext_val; cases hnext_val

/-! ### Post-critical-section immutable traversal theorems (Section 3, lines 149–155) -/

/-- Helper: in any contiguous chain starting at an interval containing `lo ≤ hi`, stepping along
boundary keys `u ≤ hi`, and ending strictly above `hi`, the last interval contains `hi`. -/
private theorem last_contains_hi_of_chain {K B : Type*} [LinearOrder K]
    {xs : List (B × KeyInterval K)} (hne : xs ≠ [])
    (hch : RoutingTree.IsContiguousChain xs)
    {lo hi : K} (hlohi : lo ≤ hi)
    (hlo : (xs.head hne).2.contains lo)
    (hstep : ∀ (i : ℕ) (hi1 : i + 1 < xs.length), ∃ u, xs[i].2.hi = some u ∧ u ≤ hi)
    (hhi : ∀ u, (xs.getLast hne).2.hi = some u → hi < u) :
    (xs.getLast hne).2.contains hi := by
  refine KeyInterval.contains_iff.mpr ⟨fun l hl ↦ ?_, hhi⟩
  by_cases hlen : xs.length = 1
  · have heq : xs.getLast hne = xs.head hne := by
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
      congr 1; omega
    rw [heq] at hl
    exact ((KeyInterval.contains_iff.mp hlo).1 l hl).trans hlohi
  · have hge2 : 2 ≤ xs.length := by
      have hpos := List.length_pos_of_ne_nil hne; omega
    have hi1 : (xs.length - 2) + 1 < xs.length := by omega
    obtain ⟨u, hu_hi, huhi⟩ := hstep (xs.length - 2) hi1
    obtain ⟨s, hs_hi, hs_lo⟩ := RoutingTree.isContiguousChain_iff.mp hch (xs.length - 2) hi1
    rw [hu_hi] at hs_hi; injection hs_hi with hus; subst hus
    have hlast_eq : xs[(xs.length - 2) + 1]'hi1 = xs.getLast hne := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    rw [hlast_eq, hl] at hs_lo
    injection hs_lo with hlu; subst hlu
    exact huhi

/-- Helper: `flatMap` over two equal-length lists agrees whenever pointwise images agree. -/
private theorem flatMap_eq_of_getElem {α β γ : Type*} (xs : List α) (ys : List β)
    (f : α → List γ) (g : β → List γ) (hlen : xs.length = ys.length)
    (h : ∀ (i : ℕ) (hi : i < xs.length), f xs[i] = g (ys[i]'(hlen ▸ hi))) :
    xs.flatMap f = ys.flatMap g := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.flatMap_cons]
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      rw [h0]
      congr 1
      refine ih bs (by simpa using hlen) fun i hi ↦ ?_
      have hi1 : i + 1 < (a :: as).length := by simpa using hi
      exact h (i + 1) hi1

/-- **Post-Validation Immutable Traversal Equivalence (Optimistic Range Queries)**
(Section 3, lines 149–155 of `arXiv:1709.00722`): if thread `p` completes an optimistic range scan
of `scanned` at step `k` and subsequently passes all step-by-step sequence-number validations
(`WillValidateRange τ p (k + 1)`), then traversing ONLY the copied immutable references
`scanned.map (·.refObs)` strictly after validation yields the exact global
`OrderedMap.rangeQuery lo hi` of `(τ.st k).logicalMap imm` at step `k`. -/
theorem optRange_deferred_traversal_eq_snapshot {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) {k : ℕ} (hk : k < N) {p : P} {lo hi : K}
    {scanned : List (ScannedBase K S)}
    (hloc : (τ.st k).proc p = .optRangeScan lo hi scanned)
    (hact : τ.acts ⟨k, hk⟩ = .optRangeFinishScan p)
    (hwill : WillValidateRange τ p (k + 1)) :
    (scanned.map (·.refObs)).flatMap (imm.rangeQuery lo hi) =
      ((τ.st k).logicalMap imm).rangeQuery lo hi := by
  have hst := τ.step_at hk
  rw [hact] at hst
  generalize hnext_eq : τ.st (k + 1) = stNext at hst
  cases hst with
  | opt_range_finish_scan _ lo' hi' sc' hne hloc' hlohi hhi =>
    rw [hloc] at hloc'
    injection hloc' with hlo' hhi' hsc'
    subst hlo'; subst hhi'; subst hsc'
    have hinv := procTraceInv_hold τ k p
    unfold ProcTraceInv at hinv
    rw [hloc] at hinv
    obtain ⟨_, hhead, hchain, hobs⟩ := hinv hne
    have hval_all := optRange_extract_validations τ (p := p) (k₁ := k + 1)
      (lo := lo) (hi := hi) (scanned := scanned) (by rw [hnext_eq]; simp) hwill
    have hsnap : ∀ (j : ℕ) (hj : j < scanned.length),
        ∃ nd, (τ.st k).nodes scanned[j].id = some nd ∧
          nd.valid = true ∧ nd.ref = scanned[j].refObs ∧ nd.interval = scanned[j].interval := by
      intro j hj
      obtain ⟨t₀, ht₀, nd₀, hnd₀, hval₀, hseq₀, heven₀, href₀, hint₀⟩ :=
        hobs scanned[j] (List.getElem_mem hj)
      obtain ⟨tVal, htVal, nd₂, hnd₂, hseq₂⟩ := hval_all j hj
      have hst_k := τ.seqlock_stable_between (t₁ := t₀) (t₂ := tVal) (by omega)
        hnd₀ hnd₂ (by rwa [hseq₀]) (by rw [hseq₀, hseq₂]) k ht₀ (by omega)
      obtain ⟨nd, hnd, _, _, href, hval, hint⟩ := hst_k
      exact ⟨nd, hnd, hval.trans hval₀, href.trans href₀, hint.trans hint₀⟩
    let bs : List (ℕ × KeyInterval K) := scanned.map fun o ↦ (o.id, o.interval)
    have hwf_k := τ.wellFormed k
    have hne_bs : bs ≠ [] := by simp [bs, hne]
    have hsub_bs : ∀ x ∈ bs, x ∈ (τ.st k).tree.baseIntervals KeyInterval.univ := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨o, ho, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
      obtain ⟨nd, hnd, hval, _, hint⟩ := hsnap j hj
      rw [← hint]
      exact (hwf_k.valid_iff_mem _ nd hnd).mp hval
    have hch_bs : RoutingTree.IsContiguousChain bs := by
      refine RoutingTree.isContiguousChain_iff.mpr fun i hi1 ↦ ?_
      have hi1' : i + 1 < scanned.length := by simpa [bs] using hi1
      have hi' : i < scanned.length := by omega
      obtain ⟨u, hu_hi, _, hu_con⟩ := hchain i hi1'
      have hmem1 : (scanned[i].id, scanned[i].interval) ∈
          (τ.st k).tree.baseIntervals KeyInterval.univ :=
        hsub_bs _ (List.mem_map.mpr ⟨scanned[i], List.getElem_mem hi', rfl⟩)
      have hmem2 : (scanned[i + 1].id, scanned[i + 1].interval) ∈
          (τ.st k).tree.baseIntervals KeyInterval.univ :=
        hsub_bs _ (List.mem_map.mpr ⟨scanned[i + 1], List.getElem_mem hi1', rfl⟩)
      have hlo2 : scanned[i + 1].interval.lo = some u :=
        RoutingTree.adjacent_of_hi_contains hwf_k.tree_wo hmem1 hmem2 hu_hi hu_con
      refine ⟨u, ?_, ?_⟩
      · simpa [bs] using hu_hi
      · simpa [bs] using hlo2
    have hlo_bs : (bs.head hne_bs).2.contains lo := by
      have h0 : bs.head hne_bs = ((scanned.head hne).id, (scanned.head hne).interval) := by
        cases scanned with
        | nil => exact False.elim (hne rfl)
        | cons _ _ => rfl
      rw [h0]; exact hhead
    have hhi_bs : (bs.getLast hne_bs).2.contains hi := by
      refine last_contains_hi_of_chain hne_bs hch_bs hlohi hlo_bs (fun i hi1 ↦ ?_) (fun u hu ↦ ?_)
      · have hi1' : i + 1 < scanned.length := by simpa [bs] using hi1
        obtain ⟨u, hu_hi, huhi, _⟩ := hchain i hi1'
        exact ⟨u, by simpa [bs] using hu_hi, huhi⟩
      · have hlast_eq : bs.getLast hne_bs =
            ((scanned.getLast hne).id, (scanned.getLast hne).interval) := by
          simp [bs, List.getLast_map]
        rw [hlast_eq] at hu
        exact hhi u hu
    have hcov := RoutingTree.contiguousCover_rangeQuery_eq hwf_k.tree_wo hwf_k.items_in_interval
      hne_bs hsub_bs hch_bs hlo_bs hhi_bs
    rw [← CATreeState.logicalMap_eq] at hcov
    rw [← hcov, List.flatMap_map]
    refine flatMap_eq_of_getElem scanned bs (fun o ↦ imm.rangeQuery lo hi o.refObs)
      (fun x ↦ ((τ.st k).baseMap imm x.1).rangeQuery lo hi) (by simp [bs]) fun j hj ↦ ?_
    obtain ⟨nd, hnd, _, href, _⟩ := hsnap j hj
    simp only [bs, List.getElem_map, CATreeState.baseMap_some imm hnd, href, imm.rangeQuery_eq]

/-- **Post-Unlock Immutable Traversal Equivalence (Read-Lock Fallback Range Queries)**
(Section 2, line 120; Section 3, lines 149–155 of `arXiv:1709.00722`): when thread `p` copies
immutable references `refs` while holding shared read locks on all covering base nodes at step `k`,
traversing ONLY `refs` strictly after releasing every read lock yields the exact global
`OrderedMap.rangeQuery lo hi` of `(τ.st k).logicalMap imm` at step `k`. -/
theorem lockRange_deferred_traversal_eq_snapshot {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) {k : ℕ} (hk : k < N) {p : P} {lo hi : K}
    {locked : List (ℕ × KeyInterval K)} {refs : List S}
    (hact : τ.acts ⟨k, hk⟩ = .lockRangeCopyRefs p)
    (hnext : (τ.st (k + 1)).proc p = .lockRangeUnlock lo hi locked refs) :
    refs.flatMap (imm.rangeQuery lo hi) =
      ((τ.st k).logicalMap imm).rangeQuery lo hi := by
  have hst := τ.step_at hk
  rw [hact] at hst
  generalize hnext_eq : τ.st (k + 1) = stNext at hst hnext
  cases hst with
  | lock_range_copy_refs _ lo' hi' locked' hne refs' hloc hlohi hhi hlen hrefs =>
    simp only [Function.update_self] at hnext
    injection hnext with hlo' hhi' hlk' hrefs'
    subst lo'; subst hi'; subst locked'; subst refs'
    have hinv := procTraceInv_hold τ k p
    unfold ProcTraceInv at hinv
    rw [hloc] at hinv
    obtain ⟨_, hhead, hch, hstep_hi, hlocks⟩ := hinv hne
    have hwf_k := τ.wellFormed k
    have hsub : ∀ x ∈ locked, x ∈ (τ.st k).tree.baseIntervals KeyInterval.univ := by
      rintro ⟨b', I'⟩ hx
      obtain ⟨nd, hnd, hval, hint, _⟩ := hlocks (b', I') hx
      dsimp only at hnd hint
      rw [← hint]
      exact (hwf_k.valid_iff_mem b' nd hnd).mp hval
    have hhi_last : (locked.getLast hne).2.contains hi :=
      last_contains_hi_of_chain hne hch hlohi hhead hstep_hi hhi
    have hcov := RoutingTree.contiguousCover_rangeQuery_eq hwf_k.tree_wo hwf_k.items_in_interval
      hne hsub hch hhead hhi_last
    rw [← CATreeState.logicalMap_eq] at hcov
    rw [← hcov]
    refine flatMap_eq_of_getElem refs locked (imm.rangeQuery lo hi)
      (fun x ↦ ((τ.st k).baseMap imm x.1).rangeQuery lo hi) hlen fun j hj ↦ ?_
    obtain ⟨nd, hnd, href, _, _, _⟩ := hrefs j (hlen ▸ hj)
    simp only [CATreeState.baseMap_some imm hnd, href, imm.rangeQuery_eq]

/-! ### Lookup snapshot equivalence -/

/-- When an optimistic lookup copies `nd.ref` at step `k` and will subsequently pass validation
(`WillValidateLookup τ p (k + 1)`), `imm.lookup key nd.ref` equals `logicalMap.lookup key` at `k`.
-/
theorem optLookup_snapshot_eq {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) {k : ℕ} {p : P} {key : K} {b seqObs : ℕ}
    {nd : BaseNode P K V S}
    (hloc : (τ.st k).proc p = .optLookupReadSeq key b seqObs)
    (hnd : (τ.st k).nodes b = some nd)
    (hnext : (τ.st (k + 1)).proc p = .optLookupValidate key b seqObs nd.ref)
    (hwill : WillValidateLookup τ p (k + 1)) :
    imm.lookup key nd.ref = ((τ.st k).logicalMap imm).lookup key := by
  have hinv := procTraceInv_hold τ k p
  unfold ProcTraceInv at hinv
  rw [hloc] at hinv
  obtain ⟨t₀, ht₀, nd₀, hnd₀, hval₀, hseq₀, heven₀, hcon₀⟩ := hinv
  obtain ⟨tVal, htVal, htVal_lt, hact_val, hstay⟩ := hwill
  have hproc_val : (τ.st tVal).proc p = .optLookupValidate key b seqObs nd.ref :=
    (hstay tVal htVal le_rfl).trans hnext
  have hst_val := τ.step_at htVal_lt
  rw [hact_val] at hst_val
  generalize hval_next : τ.st (tVal + 1) = stValNext at hst_val
  cases hst_val with
  | opt_lookup_validate_ok _ _ _ _ _ nd₂ hloc₂ hnd₂ hseq₂ =>
    rw [hproc_val] at hloc₂
    injection hloc₂ with _ hb_eq hseq_eq _
    subst hb_eq; subst hseq_eq
    have hst_k := τ.seqlock_stable_between (t₁ := t₀) (t₂ := tVal) (by omega)
      hnd₀ hnd₂ (by rwa [hseq₀]) (by rw [hseq₀, hseq₂]) k ht₀ (by omega)
    obtain ⟨nd', hnd', _, _, _, hval', hint'⟩ := hst_k
    rw [hnd] at hnd'; injection hnd' with heq; subst heq
    have hval : nd.valid = true := hval'.trans hval₀
    have hcon : nd.interval.contains key := hint'.symm ▸ hcon₀
    have hwf_k := τ.wellFormed k
    have hb_mem := (hwf_k.valid_iff_mem b nd hnd).mp hval
    obtain ⟨J₀, hm₀, hc₀⟩ :=
      RoutingTree.search_spec (t := (τ.st k).tree) (KeyInterval.contains_univ key)
    have huniq := RoutingTree.unique_mem_baseIntervals_of_contains hwf_k.tree_wo hb_mem hm₀ hcon hc₀
    rw [CATreeState.logicalMap_eq, RoutingTree.lookup_logicalMap_eq_search hwf_k.tree_wo
      hwf_k.items_in_interval, ← huniq.1, CATreeState.baseMap_some imm hnd, imm.lookup_eq]

/-- When a read-lock fallback lookup copies `nd.ref` from a valid base node `b` containing `key`,
`imm.lookup key nd.ref` equals `logicalMap.lookup key`. -/
theorem lockLookup_snapshot_eq {P K V S : Type*} [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {st : CATreeState P K V S} (hwf : st.WellFormed imm)
    {key : K} {b : ℕ} {nd : BaseNode P K V S}
    (hnd : st.nodes b = some nd) (hval : nd.valid = true) (hcon : nd.interval.contains key) :
    imm.lookup key nd.ref = (st.logicalMap imm).lookup key := by
  have hb_mem := (hwf.valid_iff_mem b nd hnd).mp hval
  obtain ⟨J₀, hm₀, hc₀⟩ := RoutingTree.search_spec (t := st.tree) (KeyInterval.contains_univ key)
  have huniq := RoutingTree.unique_mem_baseIntervals_of_contains hwf.tree_wo hb_mem hm₀ hcon hc₀
  rw [CATreeState.logicalMap_eq, RoutingTree.lookup_logicalMap_eq_search hwf.tree_wo
    hwf.items_in_interval, ← huniq.1, CATreeState.baseMap_some imm hnd, imm.lookup_eq]

end Papers.arxiv_1709_00722
