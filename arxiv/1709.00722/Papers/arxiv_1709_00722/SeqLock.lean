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
import Mathlib.Data.List.MinMax

/-!
# Sequence Locks, Optimistic Reads, and Shared Read-Mode Lock Fallback

Formalizes the sequence-lock synchronization primitive used as the base-node lock in contention
adapting search trees (Section 2, lines 115–120 of `arXiv:1709.00722`, citing Lameter 2005).
A sequence lock supports:

1. **Exclusive write locks** that increment a monotonic sequence counter `seq` from even to odd
   on acquisition and from odd to even on release;
2. **Optimistic lock-free reads** that observe an even sequence number before and after reading
   protected data without writing to shared memory; and
3. **Shared read-mode locks** (`readers p > 0`) allowing multiple readers to hold the lock
   concurrently while excluding writers.

## Main definitions

* `Papers.arxiv_1709_00722.SeqLockState`: sequence counter, optional exclusive writer, and
  per-process shared read-mode lock counts.
* `Papers.arxiv_1709_00722.ProtectedCell`, `Papers.arxiv_1709_00722.ProtectedStep`: a shared
  data cell guarded by a sequence lock, where updates occur only while holding the write lock.
* `Papers.arxiv_1709_00722.OptimisticObs`: record of a single cell's first scan and validation
  timestamps in an optimistic multi-node scan.

## Main results

* `Papers.arxiv_1709_00722.seqlock_no_writer_between`: **Sequence Lock Guarantee** (Section 2,
  line 118) — observing the same even sequence number at times `t₁ ≤ t₂` guarantees that no writer
  acquired the lock between `t₁` and `t₂` and that the protected data remained identical
  throughout `[t₁, t₂]`.
* `Papers.arxiv_1709_00722.seqlock_multi_snapshot`: **Multi-Node Optimistic Snapshot Theorem**
  (Section 2, line 119; Section 3, lines 149–155) — if all first scans complete before any second
  sequence-number check begins and every check matches its even sequence number, then at a single
  common instant `t*` all scanned cells simultaneously hold their observed snapshots.
* `Papers.arxiv_1709_00722.readLock_held_data_stable`: holding a shared read-mode lock across
  `[t₁, t₂]` excludes writers and keeps the protected data unchanged.
-/

public section

namespace Papers.arxiv_1709_00722

open Cslib

/-! ### Sequence lock state and transitions -/

/-- State of a sequence lock supporting exclusive write locks and shared read-mode locks
(Section 2, lines 115–120 of `arXiv:1709.00722`). -/
@[ext]
structure SeqLockState (P : Type*) where
  /-- Monotonically increasing sequence counter (even when unlocked by writers, odd when locked). -/
  seq : ℕ
  /-- Process currently holding the exclusive write lock, if any. -/
  writer : Option P
  /-- Per-process shared read-mode lock count (multiple threads may hold read locks at once). -/
  readers : P → ℕ

namespace SeqLockState

variable {P : Type*}

/-- Initial unlocked sequence lock state with sequence number `0`. -/
@[expose]
def init (P : Type*) : SeqLockState P where
  seq := 0
  writer := none
  readers := fun _ ↦ 0

/-- A sequence lock state is well-formed if:
1. A writer holds the lock iff `seq` is odd;
2. No process holds a read-mode lock while a writer holds the lock. -/
structure WellFormed (l : SeqLockState P) : Prop where
  /-- Exclusive writer presence matches odd parity of `seq`. -/
  writer_iff_odd : l.writer.isSome ↔ l.seq % 2 = 1
  /-- No shared read-mode lock is held while a writer holds the lock. -/
  no_readers_of_writer : l.writer.isSome → ∀ p, l.readers p = 0

theorem wellFormed_init (P : Type*) : (init P).WellFormed where
  writer_iff_odd := by simp [init]
  no_readers_of_writer := fun h ↦ by simp [init] at h

/-- Even sequence number characterizes absence of an active writer. -/
theorem WellFormed.writer_eq_none_of_even {l : SeqLockState P} (hwf : l.WellFormed)
    (heven : l.seq % 2 = 0) : l.writer = none := by
  cases hw : l.writer with
  | none => rfl
  | some p =>
    have hodd : l.seq % 2 = 1 := hwf.writer_iff_odd.mp (by simp [hw])
    omega

/-- Whenever any process holds a read-mode lock, no writer holds the lock. -/
theorem WellFormed.writer_eq_none_of_reader_pos {l : SeqLockState P} (hwf : l.WellFormed) {p : P}
    (hpos : 0 < l.readers p) : l.writer = none := by
  cases hw : l.writer with
  | none => rfl
  | some w =>
    have hz := hwf.no_readers_of_writer (by simp [hw]) p
    omega

end SeqLockState

/-- Single lock-level transition of a sequence lock. -/
inductive SeqLockAction (P : Type*) where
  /-- Process `p` acquires the exclusive write lock (incrementing `seq` from even to odd). -/
  | writeAcquire (p : P)
  /-- Process `p` releases the exclusive write lock (incrementing `seq` from odd to even). -/
  | writeRelease (p : P)
  /-- Process `p` acquires a shared read-mode lock. -/
  | readAcquire (p : P)
  /-- Process `p` releases a shared read-mode lock. -/
  | readRelease (p : P)

/-- Valid transitions of a `SeqLockState`. -/
inductive SeqLockStep {P : Type*} [DecidableEq P] :
    SeqLockState P → SeqLockAction P → SeqLockState P → Prop where
  | writeAcquire (l : SeqLockState P) (p : P)
      (hnow : l.writer = none)
      (hnor : ∀ q, l.readers q = 0) :
      SeqLockStep l (.writeAcquire p)
        { seq := l.seq + 1, writer := some p, readers := l.readers }
  | writeRelease (l : SeqLockState P) (p : P)
      (hw : l.writer = some p) :
      SeqLockStep l (.writeRelease p)
        { seq := l.seq + 1, writer := none, readers := l.readers }
  | readAcquire (l : SeqLockState P) (p : P)
      (hnow : l.writer = none) :
      SeqLockStep l (.readAcquire p)
        { l with readers := Function.update l.readers p (l.readers p + 1) }
  | readRelease (l : SeqLockState P) (p : P)
      (hpos : 0 < l.readers p) :
      SeqLockStep l (.readRelease p)
        { l with readers := Function.update l.readers p (l.readers p - 1) }

/-- Sequence-lock transitions preserve well-formedness (mutual exclusion and parity). -/
theorem SeqLockStep.wellFormed {P : Type*} [DecidableEq P] {l l' : SeqLockState P}
    {a : SeqLockAction P} (hwf : l.WellFormed) (hstep : SeqLockStep l a l') :
    l'.WellFormed := by
  cases hstep with
  | writeAcquire p hnow hnor =>
    have heven : l.seq % 2 = 0 := by
      have hnot : ¬ l.seq % 2 = 1 := fun h ↦ by
        have := hwf.writer_iff_odd.mpr h
        simp [hnow] at this
      omega
    exact ⟨by simp; omega, fun _ q ↦ hnor q⟩
  | writeRelease p hw =>
    have hodd : l.seq % 2 = 1 := hwf.writer_iff_odd.mp (by simp [hw])
    exact ⟨by simp; omega, fun h ↦ by simp at h⟩
  | readAcquire p hnow =>
    exact ⟨by simpa [hnow] using hwf.writer_iff_odd, fun h ↦ by simp [hnow] at h⟩
  | readRelease p hpos =>
    have hnow : l.writer = none := hwf.writer_eq_none_of_reader_pos hpos
    exact ⟨by simpa [hnow] using hwf.writer_iff_odd, fun h ↦ by simp [hnow] at h⟩

/-- Sequence-lock transitions never decrease the sequence number. -/
theorem SeqLockStep.seq_le {P : Type*} [DecidableEq P] {l l' : SeqLockState P}
    {a : SeqLockAction P} (hstep : SeqLockStep l a l') : l.seq ≤ l'.seq := by
  cases hstep <;> dsimp <;> omega

/-! ### Sequence-lock-protected data cell and trace consistency -/

/-- A shared memory cell storing data `D` guarded by a sequence lock `SeqLockState P`. -/
@[ext]
structure ProtectedCell (P D : Type*) where
  /-- Sequence lock guarding `data`. -/
  lock : SeqLockState P
  /-- Data payload protected by `lock`. -/
  data : D

/-- Single transition (allowing stuttering steps on unrelated cells) of a sequence-lock-protected
cell: either unchanged, a lock transition leaving `data` untouched, or a write to `data` while
holding the exclusive write lock. -/
inductive ProtectedStep {P D : Type*} [DecidableEq P] :
    ProtectedCell P D → ProtectedCell P D → Prop where
  | stutter (c : ProtectedCell P D) : ProtectedStep c c
  | lockOp {l l' : SeqLockState P} {a : SeqLockAction P} (d : D)
      (hstep : SeqLockStep l a l') :
      ProtectedStep ⟨l, d⟩ ⟨l', d⟩
  | writeData (l : SeqLockState P) (p : P) (d d' : D)
      (hw : l.writer = some p) :
      ProtectedStep ⟨l, d⟩ ⟨l, d'⟩

/-- `ProtectedStep` preserves lock well-formedness. -/
theorem ProtectedStep.wellFormed {P D : Type*} [DecidableEq P] {c c' : ProtectedCell P D}
    (hwf : c.lock.WellFormed) (hstep : ProtectedStep c c') : c'.lock.WellFormed := by
  cases hstep with
  | stutter => exact hwf
  | lockOp _ h => exact h.wellFormed hwf
  | writeData _ _ _ _ _ => exact hwf

/-- `ProtectedStep` never decreases the sequence number. -/
theorem ProtectedStep.seq_le {P D : Type*} [DecidableEq P] {c c' : ProtectedCell P D}
    (hstep : ProtectedStep c c') : c.lock.seq ≤ c'.lock.seq := by
  cases hstep with
  | stutter => exact le_rfl
  | lockOp _ h => exact h.seq_le
  | writeData => exact le_rfl

/-- If a `ProtectedStep` starts in a well-formed state with an even sequence number and preserves
the sequence number, then the data is unchanged and no writer holds the lock. -/
theorem ProtectedStep.data_eq_of_even_seq_eq {P D : Type*} [DecidableEq P]
    {c c' : ProtectedCell P D} (hwf : c.lock.WellFormed) (hstep : ProtectedStep c c')
    (heven : c.lock.seq % 2 = 0) (hseq : c'.lock.seq = c.lock.seq) :
    c'.data = c.data ∧ c'.lock.writer = none := by
  cases hstep with
  | stutter =>
    exact ⟨rfl, hwf.writer_eq_none_of_even heven⟩
  | lockOp d h =>
    cases h with
    | writeAcquire => simp at hseq
    | writeRelease => simp at hseq
    | readAcquire _ hnow => exact ⟨rfl, hnow⟩
    | readRelease _ hpos => exact ⟨rfl, hwf.writer_eq_none_of_reader_pos hpos⟩
  | writeData l p d d' hw =>
    have hodd : l.seq % 2 = 1 := hwf.writer_iff_odd.mp (by simp [hw])
    dsimp at heven
    omega

/-- If a `ProtectedStep` occurs from a cell with no active writer, the protected data is
unchanged. -/
theorem ProtectedStep.data_eq_of_writer_eq_none {P D : Type*} [DecidableEq P]
    {c c' : ProtectedCell P D} (hstep : ProtectedStep c c') (hnow : c.lock.writer = none) :
    c'.data = c.data := by
  cases hstep with
  | stutter => rfl
  | lockOp => rfl
  | writeData _ _ _ _ hw =>
    dsimp at hnow
    rw [hnow] at hw
    cases hw

/-- Along any valid trace of `ProtectedStep`s, lock well-formedness holds at every time `t`. -/
theorem trace_wellFormed {P D : Type*} [DecidableEq P] (f : ℕ → ProtectedCell P D)
    (hwf0 : (f 0).lock.WellFormed) (htrace : ∀ t, ProtectedStep (f t) (f (t + 1))) (t : ℕ) :
    (f t).lock.WellFormed := by
  induction t with
  | zero => exact hwf0
  | succ t ih => exact (htrace t).wellFormed ih

/-- Along any valid trace of `ProtectedStep`s, the sequence number is monotonically non-decreasing.
-/
theorem trace_seq_mono {P D : Type*} [DecidableEq P] (f : ℕ → ProtectedCell P D)
    (htrace : ∀ t, ProtectedStep (f t) (f (t + 1))) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (f t₁).lock.seq ≤ (f t₂).lock.seq := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (htrace _).seq_le

/-- **Sequence Lock Consistency Guarantee** (Section 2, line 118 of `arXiv:1709.00722`):
if two reads of the sequence number at times `t₁` and `t₂` observe the same even sequence number,
then at every intermediate time `t ∈ [t₁, t₂]`, the sequence number remained unchanged, no writer
acquired or held the lock, and the protected data stayed identical to `(f t₁).data`. -/
theorem seqlock_no_writer_between {P D : Type*} [DecidableEq P]
    (f : ℕ → ProtectedCell P D)
    (hwf0 : (f 0).lock.WellFormed)
    (htrace : ∀ t, ProtectedStep (f t) (f (t + 1)))
    {t₁ t₂ : ℕ}
    (heven : (f t₁).lock.seq % 2 = 0)
    (heq : (f t₁).lock.seq = (f t₂).lock.seq) :
    ∀ t, t₁ ≤ t → t ≤ t₂ →
      (f t).lock.seq = (f t₁).lock.seq ∧
      (f t).lock.writer = none ∧
      (f t).data = (f t₁).data := by
  intro t ht₁ ht₂
  have hseq_eq : ∀ u, t₁ ≤ u → u ≤ t₂ → (f u).lock.seq = (f t₁).lock.seq := fun u hu₁ hu₂ ↦ by
    have h1 := trace_seq_mono f htrace hu₁
    have h2 := trace_seq_mono f htrace hu₂
    omega
  have hdata_eq : ∀ d, t₁ + d ≤ t₂ → (f (t₁ + d)).data = (f t₁).data := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hwf_d : (f (t₁ + d)).lock.WellFormed := trace_wellFormed f hwf0 htrace (t₁ + d)
      have hseq_d : (f (t₁ + d)).lock.seq = (f t₁).lock.seq :=
        hseq_eq (t₁ + d) (by omega) (by omega)
      have hseq_succ : (f (t₁ + d + 1)).lock.seq = (f (t₁ + d)).lock.seq := by
        rw [hseq_eq (t₁ + d + 1) (by omega) hd, hseq_d]
      have hstep := (htrace (t₁ + d)).data_eq_of_even_seq_eq hwf_d (hseq_d.symm ▸ heven) hseq_succ
      exact hstep.1.trans (ih (by omega))
  have hseq_t := hseq_eq t ht₁ ht₂
  have hwf_t := trace_wellFormed f hwf0 htrace t
  have hwriter_t : (f t).lock.writer = none := hwf_t.writer_eq_none_of_even (hseq_t.symm ▸ heven)
  have hdata_t : (f t).data = (f t₁).data := by
    have ht_eq : t₁ + (t - t₁) = t := by omega
    rw [← ht_eq]
    exact hdata_eq (t - t₁) (by omega)
  exact ⟨hseq_t, hwriter_t, hdata_t⟩

/-! ### Multi-node optimistic snapshot theorem (Section 2, line 119; Section 3, lines 149–155) -/

/-- Record of an optimistic sequence-lock observation of cell `id` during a range query:
first scan at `tScan` observing even `seqObs` and snapshot `dataObs`, validated at `tVal`. -/
structure OptimisticObs (Id D : Type*) where
  /-- Identifier of the scanned base node / cell. -/
  id : Id
  /-- Step index of the first sequence-number scan and reference read. -/
  tScan : ℕ
  /-- Step index of the second (validation) sequence-number check. -/
  tVal : ℕ
  /-- Even sequence number observed at both `tScan` and `tVal`. -/
  seqObs : ℕ
  /-- Snapshot of the protected data read at `tScan`. -/
  dataObs : D

/-- Maximum `tScan` timestamp across a list of optimistic observations. -/
def maxScanTime {Id D : Type*} : List (OptimisticObs Id D) → ℕ
  | [] => 0
  | o :: os => max o.tScan (maxScanTime os)

theorem le_maxScanTime {Id D : Type*} {obs : List (OptimisticObs Id D)} {o : OptimisticObs Id D}
    (ho : o ∈ obs) : o.tScan ≤ maxScanTime obs := by
  induction obs with
  | nil => cases ho
  | cons a as ih =>
    simp only [maxScanTime]
    rcases List.mem_cons.mp ho with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

theorem maxScanTime_le {Id D : Type*} {obs : List (OptimisticObs Id D)} {ub : ℕ}
    (hne : obs ≠ []) (h : ∀ o ∈ obs, o.tScan ≤ ub) : maxScanTime obs ≤ ub := by
  induction obs with
  | nil => exact False.elim (hne rfl)
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [maxScanTime, Nat.max_zero]
      exact h a List.mem_cons_self
    | cons b bs =>
      simp only [maxScanTime]
      exact max_le (h a List.mem_cons_self)
        (ih (List.cons_ne_nil b bs) fun o ho ↦ h o (List.mem_cons_of_mem a ho))

/-- **Multi-Node Optimistic Snapshot Theorem** (Section 2, line 119; Section 3, lines 149–155):
suppose an optimistic reader scans a nonempty list `obs` of sequence-lock-protected cells,
recording even sequence numbers `o.seqObs` and snapshots `o.dataObs` at `o.tScan`, and validates
every cell at `o.tVal` after all first scans have completed (`∀ o₁ o₂ ∈ obs, o₁.tScan ≤ o₂.tVal`).
Then at the single instant `t* = maxScanTime obs`, **every** scanned cell simultaneously has
no active writer and holds its exact observed snapshot `o.dataObs`. -/
theorem seqlock_multi_snapshot {P Id D : Type*} [DecidableEq P]
    (cells : Id → ℕ → ProtectedCell P D)
    (hwf0 : ∀ id, (cells id 0).lock.WellFormed)
    (htrace : ∀ id t, ProtectedStep (cells id t) (cells id (t + 1)))
    (obs : List (OptimisticObs Id D))
    (hne : obs ≠ [])
    (hvalid : ∀ o ∈ obs,
      o.seqObs % 2 = 0 ∧
      (cells o.id o.tScan).lock.seq = o.seqObs ∧
      (cells o.id o.tScan).data = o.dataObs ∧
      (cells o.id o.tVal).lock.seq = o.seqObs)
    (hphase : ∀ o₁ ∈ obs, ∀ o₂ ∈ obs, o₁.tScan ≤ o₂.tVal) :
    let tStar := maxScanTime obs
    ∀ o ∈ obs,
      (cells o.id tStar).lock.writer = none ∧
      (cells o.id tStar).data = o.dataObs := by
  intro tStar o ho
  obtain ⟨heven, hseqScan, hdataScan, hseqVal⟩ := hvalid o ho
  have hle_scan : o.tScan ≤ tStar := le_maxScanTime ho
  have hle_val : tStar ≤ o.tVal := maxScanTime_le hne fun o₁ ho₁ ↦ hphase o₁ ho₁ o ho
  have hcons := seqlock_no_writer_between (cells o.id) (hwf0 o.id) (htrace o.id)
    (by rw [hseqScan]; exact heven) (by rw [hseqScan, hseqVal])
    tStar hle_scan hle_val
  exact ⟨hcons.2.1, hcons.2.2.trans hdataScan⟩

/-! ### Shared read-mode lock fallback stability (Section 2, line 120) -/

/-- **Shared Read-Mode Lock Stability** (Section 2, line 120): if process `p` holds a shared
read-mode lock on a cell continuously throughout `[t₁, t₂]`, then no writer holds the lock and
the protected data remains unchanged across `[t₁, t₂]`. -/
theorem readLock_held_data_stable {P D : Type*} [DecidableEq P]
    (f : ℕ → ProtectedCell P D)
    (hwf0 : (f 0).lock.WellFormed)
    (htrace : ∀ t, ProtectedStep (f t) (f (t + 1)))
    (p : P) {t₁ t₂ : ℕ}
    (hheld : ∀ t, t₁ ≤ t → t ≤ t₂ → 0 < (f t).lock.readers p) :
    ∀ t, t₁ ≤ t → t ≤ t₂ →
      (f t).lock.writer = none ∧ (f t).data = (f t₁).data := by
  have hdata_eq : ∀ d, t₁ + d ≤ t₂ → (f (t₁ + d)).data = (f t₁).data := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hwf_d := trace_wellFormed f hwf0 htrace (t₁ + d)
      have hnow_d := hwf_d.writer_eq_none_of_reader_pos (hheld (t₁ + d) (by omega) (by omega))
      have hstep_d : (f (t₁ + d + 1)).data = (f (t₁ + d)).data :=
        (htrace (t₁ + d)).data_eq_of_writer_eq_none hnow_d
      exact hstep_d.trans (ih (by omega))
  intro t ht₁ ht₂
  have hwf_t := trace_wellFormed f hwf0 htrace t
  refine ⟨hwf_t.writer_eq_none_of_reader_pos (hheld t ht₁ ht₂), ?_⟩
  have ht_eq : t₁ + (t - t₁) = t := by omega
  rw [← ht_eq]
  exact hdata_eq (t - t₁) (by omega)

/-- Non-degenerate witness demonstrating concurrent shared read-mode locks by two distinct
threads (`false` and `true`), subsequent writer update, and even sequence number advance. -/
theorem seqlock_nondegenerate_witness :
    ∃ (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ProtectedCell Bool ℕ),
      c₀ = ⟨SeqLockState.init Bool, 10⟩ ∧
      ProtectedStep c₀ c₁ ∧ ProtectedStep c₁ c₂ ∧ ProtectedStep c₂ c₃ ∧
      ProtectedStep c₃ c₄ ∧ ProtectedStep c₄ c₅ ∧ ProtectedStep c₅ c₆ ∧ ProtectedStep c₆ c₇ ∧
      0 < c₂.lock.readers false ∧ 0 < c₂.lock.readers true ∧
      c₇.lock.seq = 2 ∧ c₇.lock.writer = none ∧ c₇.data = 42 := by
  let c₀ : ProtectedCell Bool ℕ := ⟨SeqLockState.init Bool, 10⟩
  let l₁ : SeqLockState Bool := { c₀.lock with readers := Function.update c₀.lock.readers false 1 }
  let l₂ : SeqLockState Bool := { l₁ with readers := Function.update l₁.readers true 1 }
  let l₃ : SeqLockState Bool := { l₂ with readers := Function.update l₂.readers false 0 }
  let l₄ : SeqLockState Bool := { l₃ with readers := Function.update l₃.readers true 0 }
  let l₅ : SeqLockState Bool := { seq := 1, writer := some false, readers := l₄.readers }
  let l₆ : SeqLockState Bool := { seq := 2, writer := none, readers := l₄.readers }
  have h01 : ProtectedStep c₀ ⟨l₁, 10⟩ :=
    ProtectedStep.lockOp 10 (SeqLockStep.readAcquire c₀.lock false rfl)
  have h12 : ProtectedStep ⟨l₁, 10⟩ ⟨l₂, 10⟩ :=
    ProtectedStep.lockOp 10 (SeqLockStep.readAcquire l₁ true rfl)
  have h23 : ProtectedStep ⟨l₂, 10⟩ ⟨l₃, 10⟩ :=
    ProtectedStep.lockOp 10 (SeqLockStep.readRelease l₂ false (by simp [l₂, l₁]))
  have h34 : ProtectedStep ⟨l₃, 10⟩ ⟨l₄, 10⟩ :=
    ProtectedStep.lockOp 10 (SeqLockStep.readRelease l₃ true (by simp [l₃, l₂]))
  have h45 : ProtectedStep ⟨l₄, 10⟩ ⟨l₅, 10⟩ :=
    ProtectedStep.lockOp 10 (SeqLockStep.writeAcquire l₄ false rfl (fun q ↦ by
      cases q <;> simp [l₄, l₃, l₂, l₁, c₀, SeqLockState.init]))
  have h56 : ProtectedStep ⟨l₅, 10⟩ ⟨l₅, 42⟩ :=
    ProtectedStep.writeData l₅ false 10 42 rfl
  have h67 : ProtectedStep ⟨l₅, 42⟩ ⟨l₆, 42⟩ :=
    ProtectedStep.lockOp 42 (SeqLockStep.writeRelease l₅ false rfl)
  exact ⟨c₀, ⟨l₁, 10⟩, ⟨l₂, 10⟩, ⟨l₃, 10⟩, ⟨l₄, 10⟩, ⟨l₅, 10⟩, ⟨l₅, 42⟩, ⟨l₆, 42⟩, rfl,
    h01, h12, h23, h34, h45, h56, h67, by simp [l₂, l₁], by simp [l₂], rfl, rfl, rfl⟩

end Papers.arxiv_1709_00722
