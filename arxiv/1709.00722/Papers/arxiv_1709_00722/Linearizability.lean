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

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
public import Papers.arxiv_1709_00722.TraceSnapshot
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Nonblocking

/-!
# Linearizability of the Optimized Contention Adapting Search Tree

Proves Herlihy–Wing linearizability (`IsLinearizable`, from `CslibFrontier`) and sequential
consistency (`IsSequentiallyConsistent`) for the concurrent contention adapting search tree
optimized with mutable references to immutable sequential ordered sets (Sections 2 & 3 of
`arXiv:1709.00722`), for **any** `ImmutableOrderedSet` implementation and **any**
`ContentionParams`.

Using the trace invariants and post-critical-section snapshot theorems from `TraceSnapshot.lean`,
we run a **prophecy-variable forward simulation** over `k = 0, …, N` maintaining a response
extension `R` and equivalent legal sequential history `Seq` via `CslibFrontier`'s
`History.append_pending_inv_extension`, `History.linearize_pending_in_extension`, and
`History.flush_resp_from_extension`:

* Point updates (`insert`, `remove`) linearize at `updCommit`.
* Optimistic lookups linearize at `optLookupCopyRef` iff `WillValidateLookup` holds.
* Read-lock fallback lookups linearize at `lockLookupCopyRef`.
* Empty range queries (`hi < lo`) linearize at `optRangeEmpty`.
* Optimistic multi-node range queries linearize at `optRangeFinishScan` iff `WillValidateRange`
  holds, with post-validation local traversal matching `logicalMap` by
  `optRange_deferred_traversal_eq_snapshot`.
* Read-lock fallback range queries linearize at `lockRangeCopyRefs`, with post-unlock local
  traversal matching `logicalMap` by `lockRange_deferred_traversal_eq_snapshot`.

## Main results

* `Papers.arxiv_1709_00722.optimizedCATree_linearizable`: every reachable history of `caTreeLTS`
  is Herlihy–Wing linearizable with respect to `orderedSetSeqSpec` (Section 3, line 155).
* `Papers.arxiv_1709_00722.optimizedCATree_sequentiallyConsistent`: every reachable history of
  `caTreeLTS` is sequentially consistent.
-/

public section

namespace Papers.arxiv_1709_00722

open Cslib Cslib.Distributed.ConcurrentObjects

/-! ### Empty-range helper and prophecy preservation lemmas -/

/-- Range query on an empty interval (`hi < lo`) always returns `[]`. -/
private theorem rangeQuery_eq_nil_of_lt {K V : Type*} [LinearOrder K]
    (m : OrderedMap K V) {lo hi : K} (hgt : hi < lo) :
    m.rangeQuery lo hi = [] := by
  cases h : m.rangeQuery lo hi with
  | nil => rfl
  | cons kv _ =>
    have hmem : kv ∈ m.rangeQuery lo hi := by rw [h]; exact List.mem_cons_self
    obtain ⟨h1, h2, _⟩ := OrderedMap.mem_rangeQuery_iff.mp hmem
    exact False.elim (not_le.mpr hgt (h1.trans h2))

private theorem willValidateLookup_iff_of_stutter {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) {k : ℕ} (hk : k < N) {q : P}
    (hproc : (τ.st (k + 1)).proc q = (τ.st k).proc q)
    (hact : τ.acts ⟨k, hk⟩ ≠ .optLookupValidateOk q) :
    WillValidateLookup τ q k ↔ WillValidateLookup τ q (k + 1) := by
  rw [willValidateLookup_iff, willValidateLookup_iff]
  constructor
  · rintro ⟨tVal, hk_le, hlt, hok, hstay⟩
    have hne : tVal ≠ k := by
      rintro rfl; exact hact hok
    exact ⟨tVal, by omega, hlt, hok, fun t ht1 ht2 ↦ (hstay t (by omega) ht2).trans hproc.symm⟩
  · rintro ⟨tVal, hk1_le, hlt, hok, hstay⟩
    refine ⟨tVal, by omega, hlt, hok, fun t ht1 ht2 ↦ ?_⟩
    by_cases htk : t = k
    · subst htk; rfl
    · exact (hstay t (by omega) ht2).trans hproc

private theorem not_willValidateLookup_of_fail {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) {k : ℕ} (hk : k < N) {p : P} {key : K} {b seqObs : ℕ}
    {refObs : S}
    (hloc : (τ.st k).proc p = .optLookupValidate key b seqObs refObs)
    (hact : τ.acts ⟨k, hk⟩ = .optLookupValidateFail p)
    (hnext : (τ.st (k + 1)).proc p = .lockLookupStart key) :
    ¬ WillValidateLookup τ p k := by
  rw [willValidateLookup_iff]
  rintro ⟨tVal, hk_le, hlt, hok, hstay⟩
  have hne : tVal ≠ k := by
    rintro rfl; rw [hact] at hok; cases hok
  have h1 := hstay (k + 1) (by omega) (by omega)
  rw [hnext, hloc] at h1
  cases h1

private theorem willValidateRange_iff_of_stay {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) {k : ℕ} (hk : k < N) {q : P}
    {lo hi : K} {sc : List (ScannedBase K S)} {idx : ℕ}
    (hloc : (τ.st k).proc q = .optRangeValidate lo hi sc idx)
    (hact : τ.acts ⟨k, hk⟩ ≠ .optRangeValidateDone q) :
    WillValidateRange τ q k ↔ WillValidateRange τ q (k + 1) := by
  rw [willValidateRange_iff, willValidateRange_iff]
  constructor
  · rintro ⟨tDone, hk_le, hlt, hdone, hstay⟩
    have hne : tDone ≠ k := by
      rintro rfl; exact hact hdone
    exact ⟨tDone, by omega, hlt, hdone, fun t ht1 ht2 ↦ hstay t (by omega) ht2⟩
  · rintro ⟨tDone, hk1_le, hlt, hdone, hstay⟩
    refine ⟨tDone, by omega, hlt, hdone, fun t ht1 ht2 ↦ ?_⟩
    by_cases htk : t = k
    · subst htk; rw [hloc]; trivial
    · exact hstay t (by omega) ht2

private theorem not_willValidateRange_of_fail {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) {k : ℕ} (hk : k < N) {p : P} {lo hi : K}
    (hact : τ.acts ⟨k, hk⟩ = .optRangeValidateFail p)
    (hnext : (τ.st (k + 1)).proc p = .lockRangeAcquire lo hi []) :
    ¬ WillValidateRange τ p k := by
  rw [willValidateRange_iff]
  rintro ⟨tDone, hk_le, hlt, hdone, hstay⟩
  have hne : tDone ≠ k := by
    rintro rfl; rw [hact] at hdone; cases hdone
  have h1 := hstay (k + 1) (by omega) (by omega)
  rw [hnext] at h1
  exact h1

/-! ### Prophecy-variable forward simulation -/

/-- Three-way linearization status of thread `p` at step `k`. -/
private inductive ProcStatus (K V : Type*) where
  | idle
  | pending (op : OrderedSetOp K V)
  | linearized (resp : OrderedSetResp K V)

/-- Compute thread `p`'s linearization status at step `k` of trace `τ` using the prophecy
predicates `WillValidateLookup` and `WillValidateRange`. -/
private noncomputable def procStatusAt {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) (p : P) (k : ℕ) : ProcStatus K V :=
  match (τ.st k).proc p with
  | .idle => .idle
  | .updSeek u | .updLocked u _ => .pending u.toOp
  | .updUnlock _ resp => .linearized resp
  | .optLookupStart key | .optLookupReadSeq key _ _ => .pending (.lookup key)
  | .optLookupValidate key _ _ refObs =>
    @ite _ (WillValidateLookup τ p k) (Classical.propDecidable _)
      (.linearized (.lookupResp (imm.lookup key refObs)))
      (.pending (.lookup key))
  | .lockLookupStart key | .lockLookupHeld key _ => .pending (.lookup key)
  | .lockLookupUnlock key _ refObs | .localLookup key refObs =>
    .linearized (.lookupResp (imm.lookup key refObs))
  | .optRangeScan lo hi _ => .pending (.rangeQuery lo hi)
  | .optRangeValidate lo hi scanned _ =>
    @ite _ (WillValidateRange τ p k) (Classical.propDecidable _)
      (.linearized (.rangeResp ((scanned.map (·.refObs)).flatMap (imm.rangeQuery lo hi))))
      (.pending (.rangeQuery lo hi))
  | .lockRangeAcquire lo hi _ => .pending (.rangeQuery lo hi)
  | .lockRangeUnlock lo hi _ refs | .localRange lo hi refs =>
    .linearized (.rangeResp (refs.flatMap (imm.rangeQuery lo hi)))
  | .readyResp resp => .linearized resp

/-- If thread `q` does not change state at step `k < N` and the action is not a validation-success
action for `q`, then `procStatusAt τ q (k + 1) = procStatusAt τ q k`. -/
private theorem procStatusAt_eq_of_stutter {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) {k : ℕ} (hk : k < N) {q : P}
    (hproc : (τ.st (k + 1)).proc q = (τ.st k).proc q)
    (hnot1 : τ.acts ⟨k, hk⟩ ≠ .optLookupValidateOk q)
    (hnot2 : τ.acts ⟨k, hk⟩ ≠ .optRangeValidateDone q) :
    procStatusAt τ q (k + 1) = procStatusAt τ q k := by
  unfold procStatusAt
  rw [hproc]
  cases hloc : (τ.st k).proc q
  case optLookupValidate key b seqObs refObs =>
    have hiff := willValidateLookup_iff_of_stutter τ hk hproc hnot1
    by_cases hw : WillValidateLookup τ q k
    · simp only [hw, hiff.mp hw, ↓reduceIte]
    · simp only [hw, mt hiff.mpr hw, ↓reduceIte]
  case optRangeValidate lo hi scanned idx =>
    have hiff := willValidateRange_iff_of_stay τ hk hloc hnot2
    by_cases hw : WillValidateRange τ q k
    · simp only [hw, hiff.mp hw, ↓reduceIte]
    · simp only [hw, mt hiff.mpr hw, ↓reduceIte]
  all_goals rfl

private theorem evalMachine_append_pair_state {P K V : Type*} [LinearOrder K]
    (m₁ : OrderedMap K V) (p : P) (op : OrderedSetOp K V) (res : OrderedSetResp K V) :
    ∀ (m₀ : OrderedMap K V)
      (S : History P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V)),
      SeqSpec.evalMachine (P := P) (Obj := Unit) (Op := fun _ ↦ OrderedSetOp K V)
        (Resp := fun _ ↦ OrderedSetResp K V) () orderedSetStep m₀ S →
      (S.foldl (fun m e ↦ match e with
        | .inv _ () op' => (orderedSetStep m op').1
        | .resp _ () _ => m) m₀) = m₁ →
      (orderedSetStep m₁ op).2 = res →
      S.length % 2 = 0 →
      SeqSpec.evalMachine (P := P) (Obj := Unit) (Op := fun _ ↦ OrderedSetOp K V)
        (Resp := fun _ ↦ OrderedSetResp K V) () orderedSetStep m₀
        (S ++ [.inv p () op, .resp p () res])
  | m₀, [], _, hend, hstep, _ => by
    simp only [List.foldl_nil] at hend
    subst hend
    exact ⟨rfl, rfl, rfl, hstep, trivial⟩
  | _, [.inv _ _ _], _, _, _, heven => by
    simp only [List.length_singleton] at heven; omega
  | _, [.resp _ _ _], heval, _, _, _
  | _, .inv _ _ _ :: .inv _ _ _ :: _, heval, _, _, _
  | _, .resp _ _ _ :: _ :: _, heval, _, _, _ => False.elim heval
  | m₀, .inv _ () op₁ :: .resp _ () _ :: tail, heval, hend, hstep, heven => by
    obtain ⟨_, _, hp, hres₁, htail⟩ := heval
    simp only [List.foldl_cons] at hend
    simp only [List.length_cons] at heven
    exact ⟨rfl, rfl, hp, hres₁,
      evalMachine_append_pair_state m₁ p op res (orderedSetStep m₀ op₁).1 tail htail hend hstep
        (by omega)⟩

private def evalSeqState {P K V : Type*} [LinearOrder K]
    (S : History P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V)) :
    OrderedMap K V :=
  S.foldl (fun m e ↦ match e with
    | .inv _ () op => (orderedSetStep m op).1
    | .resp _ () _ => m) OrderedMap.empty

private theorem isSequential_getElem?_even_isResp_false {P : Type*} {Obj : Type*}
    {Op Resp : Obj → Type*} :
    ∀ {h : History P Op Resp}, History.IsSequential h →
      ∀ {k : ℕ} {e : Event P Op Resp}, h[2 * k]? = some e → e.isResp = false
  | [], _, _, _, he => by simp at he
  | [e₀], hseq, k, e, he => by
    cases k with
    | zero =>
      simp only [Nat.mul_zero, List.getElem?_cons_zero, Option.some.injEq] at he
      subst he; cases e₀ with | inv => rfl | resp => exact False.elim hseq
    | succ k' => simp [Nat.mul_succ] at he
  | e₀ :: e₁ :: rest, hseq, k, e, he => by
    cases e₀ with
    | resp => exact False.elim hseq
    | inv p₀ x₀ op₀ =>
      cases e₁ with
      | inv => exact False.elim hseq
      | resp p₁ x₁ res₁ =>
        obtain ⟨_, _, hrest⟩ := hseq
        cases k with
        | zero =>
          simp only [Nat.mul_zero, List.getElem?_cons_zero, Option.some.injEq] at he
          subst he; rfl
        | succ k' =>
          have hk : 2 * (k' + 1) = (2 * k') + 1 + 1 := by omega
          rw [hk, List.getElem?_cons_succ, List.getElem?_cons_succ] at he
          exact isSequential_getElem?_even_isResp_false hrest he

/-- Linearization witness carried inductively along steps `k = 0, …, N` of a `CATreeTrace`. -/
private structure CATreeLinWitness {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) (k : ℕ) where
  R : History P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V)
  Seq : History P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V)
  hR_resp : History.IsRespList R
  hwf : History.WellFormed ((τ.st k).history ++ R)
  hseq : History.IsSequential Seq
  hseq_even : Seq.length % 2 = 0
  heval : SeqSpec.evalMachine () orderedSetStep OrderedMap.empty Seq
  hstate : evalSeqState Seq = (τ.st k).logicalMap imm
  heq : History.Equivalent (History.complete ((τ.st k).history ++ R)) Seq
  hprec : ∀ e₀ e₁, History.IsCompletedOp ((τ.st k).history ++ R) e₀ →
    History.IsCompletedOp ((τ.st k).history ++ R) e₁ →
    History.prec (τ.st k).history e₀ e₁ → History.prec Seq e₀ e₁
  hproc : ∀ p, match procStatusAt τ p k with
    | .idle =>
      (∃ cs : List (OpCall P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V)),
        History.procSubhistory (τ.st k).history p = cs.flatMap OpCall.toEvents) ∧
      History.procSubhistory R p = []
    | .pending op =>
      (∃ cs : List (OpCall P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V)),
        History.procSubhistory (τ.st k).history p =
          cs.flatMap OpCall.toEvents ++ [.inv p () op]) ∧
      History.procSubhistory R p = []
    | .linearized resp =>
      History.procSubhistory R p = [.resp p () resp]

private def CATreeLinInv {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) (k : ℕ) : Prop :=
  Nonempty (CATreeLinWitness τ k)

/-- Step helper 1: stutter transition leaving `history`, `logicalMap`, and every thread's
`procStatusAt` unchanged. -/
private theorem witness_stutter {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    {τ : CATreeTrace P imm params N} {k : ℕ}
    (w : CATreeLinWitness τ k)
    (hhist : (τ.st (k + 1)).history = (τ.st k).history)
    (hlog : (τ.st (k + 1)).logicalMap imm = (τ.st k).logicalMap imm)
    (hstat : ∀ q, procStatusAt τ q (k + 1) = procStatusAt τ q k) :
    CATreeLinInv τ (k + 1) :=
  ⟨{
    R := w.R
    Seq := w.Seq
    hR_resp := w.hR_resp
    hwf := hhist ▸ w.hwf
    hseq := w.hseq
    hseq_even := w.hseq_even
    heval := w.heval
    hstate := w.hstate.trans hlog.symm
    heq := hhist ▸ w.heq
    hprec := hhist ▸ w.hprec
    hproc := fun q ↦ by
      have hq := w.hproc q
      rw [hstat q]
      cases hs : procStatusAt τ q k <;> rw [hs] at hq <;> simpa only [hhist] using hq
  }⟩

/-- Step helper 2: invocation step appending `.inv p () op` to `history`. -/
private theorem witness_invoke {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    {τ : CATreeTrace P imm params N} {k : ℕ}
    (w : CATreeLinWitness τ k) {p : P} {op : OrderedSetOp K V}
    (hhist : (τ.st (k + 1)).history = (τ.st k).history ++ [.inv p () op])
    (hlog : (τ.st (k + 1)).logicalMap imm = (τ.st k).logicalMap imm)
    (hp_old : procStatusAt τ p k = .idle)
    (hp_new : procStatusAt τ p (k + 1) = .pending op)
    (hother : ∀ q, q ≠ p → procStatusAt τ q (k + 1) = procStatusAt τ q k) :
    CATreeLinInv τ (k + 1) := by
  have hp := w.hproc p
  rw [hp_old] at hp
  obtain ⟨⟨cs, hcs⟩, hRp⟩ := hp
  obtain ⟨hwf', heq', hprec'⟩ :=
    History.append_pending_inv_extension (Obj := Unit) (x := ()) op w.hwf w.heq w.hprec hcs hRp
  refine ⟨{
    R := w.R
    Seq := w.Seq
    hR_resp := w.hR_resp
    hwf := hhist ▸ hwf'
    hseq := w.hseq
    hseq_even := w.hseq_even
    heval := w.heval
    hstate := w.hstate.trans hlog.symm
    heq := hhist ▸ heq'
    hprec := hhist ▸ hprec'
    hproc := fun q ↦ ?_
  }⟩
  by_cases hqp : q = p
  · subst hqp
    rw [hp_new]
    exact ⟨⟨cs, by rw [hhist, History.procSubhistory_append, hcs]; simp⟩, hRp⟩
  · have hq_hist : History.procSubhistory (τ.st (k + 1)).history q =
        History.procSubhistory (τ.st k).history q := by
      rw [hhist, History.procSubhistory_append]; simp [Ne.symm hqp]
    have hq := w.hproc q
    rw [hother q hqp]
    cases hs : procStatusAt τ q k <;> rw [hs] at hq <;> simpa only [hq_hist] using hq

/-- Step helper 3: linearization point moving thread `p` from `.pending op` to `.linearized resp`,
extending `(R, Seq)` via `History.linearize_pending_in_extension`. -/
private theorem witness_linearize {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    {τ : CATreeTrace P imm params N} {k : ℕ}
    (w : CATreeLinWitness τ k) {p : P} {op : OrderedSetOp K V} {resp : OrderedSetResp K V}
    (hhist : (τ.st (k + 1)).history = (τ.st k).history)
    (hp_old : procStatusAt τ p k = .pending op)
    (hp_new : procStatusAt τ p (k + 1) = .linearized resp)
    (hother : ∀ q, q ≠ p → procStatusAt τ q (k + 1) = procStatusAt τ q k)
    (hnext_state : (orderedSetStep ((τ.st k).logicalMap imm) op).1 = (τ.st (k + 1)).logicalMap imm)
    (hnext_resp : (orderedSetStep ((τ.st k).logicalMap imm) op).2 = resp) :
    CATreeLinInv τ (k + 1) := by
  have hp := w.hproc p
  rw [hp_old] at hp
  obtain ⟨⟨cs, hcs⟩, hRp⟩ := hp
  obtain ⟨hR'_resp, hwf', hseq', heq', hprec'⟩ :=
    History.linearize_pending_in_extension (Obj := Unit) (x := ()) w.hR_resp w.hwf w.hseq w.heq
      w.hprec hcs hRp (res := resp)
  have heval' : SeqSpec.evalMachine () orderedSetStep OrderedMap.empty
      (w.Seq ++ [.inv p () op, .resp p () resp]) :=
    evalMachine_append_pair_state ((τ.st k).logicalMap imm) p op resp OrderedMap.empty w.Seq
      w.heval w.hstate hnext_resp w.hseq_even
  have hstate' : evalSeqState (w.Seq ++ [.inv p () op, .resp p () resp]) =
      (τ.st (k + 1)).logicalMap imm := by
    simp only [evalSeqState, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (orderedSetStep (evalSeqState w.Seq) op).1 = _
    rw [w.hstate, hnext_state]
  refine ⟨{
    R := w.R ++ [.resp p () resp]
    Seq := w.Seq ++ [.inv p () op, .resp p () resp]
    hR_resp := hR'_resp
    hwf := hhist ▸ hwf'
    hseq := hseq'
    hseq_even := by have := w.hseq_even; simp; omega
    heval := heval'
    hstate := hstate'
    heq := hhist ▸ heq'
    hprec := hhist ▸ hprec'
    hproc := fun q ↦ ?_
  }⟩
  by_cases hqp : q = p
  · subst hqp
    rw [hp_new]
    simp [History.procSubhistory_append, hRp]
  · have hq_R : History.procSubhistory (w.R ++ [.resp p () resp]) q =
        History.procSubhistory w.R q := by
      simp [History.procSubhistory_append, Ne.symm hqp]
    have hq := w.hproc q
    rw [hother q hqp]
    cases hs : procStatusAt τ q k <;> rw [hs] at hq <;> simpa only [hhist, hq_R] using hq

/-- Step helper 4: response step moving thread `p` from `.linearized resp` to `.idle`,
flushing `.resp p () resp` from `R` into `history` via `History.flush_resp_from_extension`. -/
private theorem witness_respond {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    {τ : CATreeTrace P imm params N} {k : ℕ}
    (w : CATreeLinWitness τ k) {p : P} {resp : OrderedSetResp K V}
    (hhist : (τ.st (k + 1)).history = (τ.st k).history ++ [.resp p () resp])
    (hlog : (τ.st (k + 1)).logicalMap imm = (τ.st k).logicalMap imm)
    (hp_old : procStatusAt τ p k = .linearized resp)
    (hp_new : procStatusAt τ p (k + 1) = .idle)
    (hother : ∀ q, q ≠ p → procStatusAt τ q (k + 1) = procStatusAt τ q k) :
    CATreeLinInv τ (k + 1) := by
  have hp := w.hproc p
  rw [hp_old] at hp
  obtain ⟨hR'_resp, _, hwf', heq', hprec'⟩ :=
    History.flush_resp_from_extension w.hR_resp w.hwf w.heq w.hprec hp
  let R' := w.R.filter fun e ↦ decide (e.proc ≠ p)
  have hR'p : History.procSubhistory R' p = [] := by
    simp [R', History.procSubhistory, List.filter_filter]
  have hH₁p_seq : History.IsSequential (History.procSubhistory (τ.st (k + 1)).history p) := by
    have hwf'p := hwf' p
    rw [← hhist, History.procSubhistory_append, hR'p, List.append_nil] at hwf'p
    exact hwf'p
  have hH₁p_even : (History.procSubhistory (τ.st (k + 1)).history p).length % 2 = 0 := by
    have hlast : (History.procSubhistory (τ.st (k + 1)).history p).getLast? =
        some (.resp p () resp) := by
      simp [hhist, History.procSubhistory_append]
    have hne_nil : History.procSubhistory (τ.st (k + 1)).history p ≠ [] := by
      intro hnil; simp [hnil] at hlast
    have hlen_pos : 0 < (History.procSubhistory (τ.st (k + 1)).history p).length :=
      List.length_pos_of_ne_nil hne_nil
    by_contra hodd
    have hev_last : (History.procSubhistory (τ.st (k + 1)).history p)[
        (History.procSubhistory (τ.st (k + 1)).history p).length - 1]? =
        some (.resp p () resp) := by
      rw [← List.getLast?_eq_getElem?]; exact hlast
    have hk2 : (History.procSubhistory (τ.st (k + 1)).history p).length - 1 =
        2 * ((History.procSubhistory (τ.st (k + 1)).history p).length / 2) := by omega
    rw [hk2] at hev_last
    have hfalse := isSequential_getElem?_even_isResp_false hH₁p_seq hev_last
    exact Bool.noConfusion hfalse
  obtain ⟨cs_p, hcs_p⟩ := History.exists_calls_of_isSequential_even hH₁p_seq hH₁p_even
  refine ⟨{
    R := R'
    Seq := w.Seq
    hR_resp := hR'_resp
    hwf := hhist ▸ hwf'
    hseq := w.hseq
    hseq_even := w.hseq_even
    heval := w.heval
    hstate := w.hstate.trans hlog.symm
    heq := hhist ▸ heq'
    hprec := hhist ▸ hprec'
    hproc := fun q ↦ ?_
  }⟩
  by_cases hqp : q = p
  · subst hqp
    rw [hp_new]
    exact ⟨⟨cs_p, hcs_p⟩, hR'p⟩
  · have hq_hist : History.procSubhistory (τ.st (k + 1)).history q =
        History.procSubhistory (τ.st k).history q := by
      rw [hhist, History.procSubhistory_append]; simp [Ne.symm hqp]
    have hq_R' : History.procSubhistory R' q = History.procSubhistory w.R q := by
      simp only [R', History.procSubhistory, List.filter_filter]
      exact List.filter_congr fun e _ ↦ by
        by_cases h : e.proc = q
        · simp [h, hqp]
        · simp [h]
    have hq := w.hproc q
    rw [hother q hqp]
    cases hs : procStatusAt τ q k <;> rw [hs] at hq <;> simpa only [hq_hist, hq_R'] using hq

/-- Base case (`k = 0`) of the prophecy forward simulation. -/
private theorem caTreeLinInv_zero {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) :
    CATreeLinInv τ 0 := by
  have hlog0 : (τ.st 0).logicalMap imm = OrderedMap.empty := by
    rw [τ.st_zero, CATreeState.logicalMap_eq]
    apply OrderedMap.ext_toFun
    intro k
    change (RoutingTree.logicalMap (caTreeInit imm (P := P)).tree _).lookup k =
      OrderedMap.empty.lookup k
    have hwf0 := CATreeState.wellFormed_init (P := P) imm
    rw [RoutingTree.lookup_logicalMap_eq_search hwf0.tree_wo hwf0.items_in_interval,
      caTreeInit_tree, RoutingTree.search_base, CATreeState.baseMap_eq, caTreeInit_nodes]
    simp [imm.toMap_empty]
  refine ⟨{
    R := []
    Seq := []
    hR_resp := fun _ hm ↦ False.elim (List.not_mem_nil hm)
    hwf := by rw [τ.st_zero, caTreeInit_history]; exact fun _ ↦ trivial
    hseq := trivial
    hseq_even := rfl
    heval := trivial
    hstate := hlog0.symm
    heq := by rw [τ.st_zero, caTreeInit_history]; exact fun _ ↦ rfl
    hprec := fun _ _ _ _ ⟨_, _, _, hi, _⟩ ↦ by
      rw [τ.st_zero, caTreeInit_history] at hi
      simp [History.invPos, History.nthProcPos] at hi
    hproc := fun p ↦ by
      have hp : procStatusAt τ p 0 = .idle := by
        simp [procStatusAt, τ.st_zero, caTreeInit_proc]
      rw [hp, τ.st_zero, caTreeInit_history]
      exact ⟨⟨[], rfl⟩, rfl⟩
  }⟩

/-- Inductive step (`k → k + 1` for `k < N`) of the prophecy forward simulation covering all
transitions of `caTreeLTS`. -/
private theorem caTreeLinInv_step {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) {k : ℕ} (hk : k < N) (hinv : CATreeLinInv τ k) :
    CATreeLinInv τ (k + 1) := by
  obtain ⟨w⟩ := hinv
  have hwf := τ.wellFormed k
  have hstep := τ.step_at hk
  have hother_proc : ∀ {p : P},
      (∀ q, q ≠ p → (τ.st (k + 1)).proc q = (τ.st k).proc q) →
      (∀ q, q ≠ p → τ.acts ⟨k, hk⟩ ≠ .optLookupValidateOk q) →
      (∀ q, q ≠ p → τ.acts ⟨k, hk⟩ ≠ .optRangeValidateDone q) →
      ∀ q, q ≠ p → procStatusAt τ q (k + 1) = procStatusAt τ q k :=
    fun hp h1 h2 q hqp ↦ procStatusAt_eq_of_stutter τ hk (hp q hqp) (h1 q hqp) (h2 q hqp)
  generalize hact : τ.acts ⟨k, hk⟩ = a at hstep
  generalize hst_k : τ.st k = st at hstep hwf
  generalize hst_k1 : τ.st (k + 1) = st' at hstep
  have hlog_non_upd : (∀ p, a ≠ .updCommit p) →
      (τ.st (k + 1)).logicalMap imm = (τ.st k).logicalMap imm := fun hnot ↦ by
    rw [hst_k1, hst_k]
    exact hstep.logicalMap_eq_of_not_updCommit hwf hnot
  cases hstep with
  | split_acquire | split_commit | split_release
  | join_acquire_first | join_acquire_second | join_abort
  | join_commit | join_release_first | join_release_second =>
    refine witness_stutter w (by rw [hst_k1, hst_k])
      (hlog_non_upd fun _ h ↦ by cases h) fun q ↦ ?_
    exact procStatusAt_eq_of_stutter τ hk (by rw [hst_k1, hst_k])
      (by rw [hact]; intro h; cases h) (by rw [hact]; intro h; cases h)
  | invoke_lookup p key hidle =>
    refine witness_invoke w (p := p) (op := .lookup key)
      (by rw [hst_k1, hst_k]) (hlog_non_upd fun _ h ↦ by cases h)
      (by simp [procStatusAt, hst_k, hidle])
      (by simp [procStatusAt, hst_k1])
      (hother_proc (fun q hqp ↦ by rw [hst_k1, hst_k]; simp [hqp])
        (fun _ _ h ↦ by rw [hact] at h; cases h)
        (fun _ _ h ↦ by rw [hact] at h; cases h))
  | invoke_insert p key val hidle =>
    refine witness_invoke w (p := p) (op := .insert key val)
      (by rw [hst_k1, hst_k]) (hlog_non_upd fun _ h ↦ by cases h)
      (by simp [procStatusAt, hst_k, hidle])
      (by simp [procStatusAt, hst_k1])
      (hother_proc (fun q hqp ↦ by rw [hst_k1, hst_k]; simp [hqp])
        (fun _ _ h ↦ by rw [hact] at h; cases h)
        (fun _ _ h ↦ by rw [hact] at h; cases h))
  | invoke_remove p key hidle =>
    refine witness_invoke w (p := p) (op := .remove key)
      (by rw [hst_k1, hst_k]) (hlog_non_upd fun _ h ↦ by cases h)
      (by simp [procStatusAt, hst_k, hidle])
      (by simp [procStatusAt, hst_k1])
      (hother_proc (fun q hqp ↦ by rw [hst_k1, hst_k]; simp [hqp])
        (fun _ _ h ↦ by rw [hact] at h; cases h)
        (fun _ _ h ↦ by rw [hact] at h; cases h))
  | invoke_range p lo hi hidle =>
    refine witness_invoke w (p := p) (op := .rangeQuery lo hi)
      (by rw [hst_k1, hst_k]) (hlog_non_upd fun _ h ↦ by cases h)
      (by simp [procStatusAt, hst_k, hidle])
      (by simp [procStatusAt, hst_k1])
      (hother_proc (fun q hqp ↦ by rw [hst_k1, hst_k]; simp [hqp])
        (fun _ _ h ↦ by rw [hact] at h; cases h)
        (fun _ _ h ↦ by rw [hact] at h; cases h))
  | upd_acquire p _ _ _ _ hloc _ _ _ _ | upd_retry_invalid p _ _ _ hloc _ _ _
  | upd_release p _ _ _ hloc _ _
  | opt_lookup_read_seq p _ _ _ hloc _ _ _ _ _
  | lock_lookup_acquire p _ _ _ hloc _ _ _ | lock_lookup_retry_invalid p _ _ _ hloc _ _ _
  | lock_lookup_release p _ _ _ _ hloc _ _ | local_lookup_eval p _ _ hloc
  | opt_range_scan_first p _ _ _ _ hloc _ _ _ _ _ _
  | opt_range_scan_next p _ _ _ _ _ _ _ hloc _ _ _ _ _ _ _ _
  | lock_range_acquire_first p _ _ _ _ hloc _ _ _ _ _ _
  | lock_range_acquire_next p _ _ _ _ _ _ _ hloc _ _ _ _ _ _ _ _
  | lock_range_release_step p _ _ _ _ _ _ _ hloc _ _
  | lock_range_finish_unlock p _ _ _ hloc | local_range_eval p _ _ _ hloc =>
    refine witness_stutter w (by rw [hst_k1, hst_k])
      (hlog_non_upd fun _ h ↦ by cases h) fun q ↦ ?_
    by_cases hqp : q = p
    · subst hqp; simp [procStatusAt, hst_k1, hst_k, hloc]
    · exact procStatusAt_eq_of_stutter τ hk (by rw [hst_k1, hst_k]; simp [hqp])
        (by rw [hact]; intro h; cases h) (by rw [hact]; intro h; cases h)
  | upd_commit p u b nd hloc hnd _ hval hcon =>
    have hupd := CATreeStep.logicalMap_updCommit (p := p) hwf hnd hval hcon
    refine witness_linearize w (p := p) (op := u.toOp) (resp := (u.applyImm imm nd.ref).2)
      (by rw [hst_k1, hst_k])
      (by simp [procStatusAt, hst_k, hloc])
      (by simp [procStatusAt, hst_k1])
      (hother_proc (fun q hqp ↦ by rw [hst_k1, hst_k]; simp [hqp])
        (fun _ _ h ↦ by rw [hact] at h; cases h)
        (fun _ _ h ↦ by rw [hact] at h; cases h))
      (by rw [hst_k1, hst_k]; exact hupd.1)
      (by rw [hst_k]; exact hupd.2)
  | opt_lookup_copy_ref p key b seqObs nd hloc hnd =>
    by_cases hwill : WillValidateLookup τ p (k + 1)
    · have hlu := optLookup_snapshot_eq τ (by rwa [hst_k]) (by rwa [hst_k])
        (by rw [hst_k1]; simp) hwill
      refine witness_linearize w (p := p) (op := .lookup key)
        (resp := .lookupResp (imm.lookup key nd.ref))
        (by rw [hst_k1, hst_k])
        (by simp [procStatusAt, hst_k, hloc])
        (by simp [procStatusAt, hst_k1, hwill])
        (hother_proc (fun q hqp ↦ by rw [hst_k1, hst_k]; simp [hqp])
          (fun _ _ h ↦ by rw [hact] at h; cases h)
          (fun _ _ h ↦ by rw [hact] at h; cases h))
        (by rw [orderedSetStep_lookup, hlog_non_upd fun _ h ↦ by cases h])
        (by rw [orderedSetStep_lookup, hlu])
    · refine witness_stutter w (by rw [hst_k1, hst_k])
        (hlog_non_upd fun _ h ↦ by cases h) fun q ↦ ?_
      by_cases hqp : q = p
      · subst hqp; simp [procStatusAt, hst_k1, hst_k, hloc, hwill]
      · exact procStatusAt_eq_of_stutter τ hk (by rw [hst_k1, hst_k]; simp [hqp])
          (by rw [hact]; intro h; cases h) (by rw [hact]; intro h; cases h)
  | opt_lookup_validate_ok p key b seqObs refObs nd hloc _ _ =>
    have hwill : WillValidateLookup τ p k :=
      willValidateLookup_iff.mpr ⟨k, le_rfl, hk, hact, fun t h1 h2 ↦ by
        have htk : t = k := by omega
        rw [htk]⟩
    refine witness_stutter w (by rw [hst_k1, hst_k])
      (hlog_non_upd fun _ h ↦ by cases h) fun q ↦ ?_
    by_cases hqp : q = p
    · subst hqp; simp [procStatusAt, hst_k1, hst_k, hloc, hwill]
    · exact procStatusAt_eq_of_stutter τ hk (by rw [hst_k1, hst_k]; simp [hqp])
        (by rw [hact]; intro h; exact hqp (CAAction.optLookupValidateOk.inj h).symm)
        (by rw [hact]; intro h; cases h)
  | opt_lookup_validate_fail p key b seqObs refObs nd hloc _ _ =>
    have hnowill : ¬ WillValidateLookup τ p k :=
      not_willValidateLookup_of_fail τ hk (by rwa [hst_k]) hact (by rw [hst_k1]; simp)
    refine witness_stutter w (by rw [hst_k1, hst_k])
      (hlog_non_upd fun _ h ↦ by cases h) fun q ↦ ?_
    by_cases hqp : q = p
    · subst hqp; simp [procStatusAt, hst_k1, hst_k, hloc, hnowill]
    · exact procStatusAt_eq_of_stutter τ hk (by rw [hst_k1, hst_k]; simp [hqp])
        (by rw [hact]; intro h; cases h) (by rw [hact]; intro h; cases h)
  | lock_lookup_copy_ref p key b nd hloc hnd _ hval hcon =>
    have hlu := lockLookup_snapshot_eq hwf hnd hval hcon
    refine witness_linearize w (p := p) (op := .lookup key)
      (resp := .lookupResp (imm.lookup key nd.ref))
      (by rw [hst_k1, hst_k])
      (by simp [procStatusAt, hst_k, hloc])
      (by simp [procStatusAt, hst_k1])
      (hother_proc (fun q hqp ↦ by rw [hst_k1, hst_k]; simp [hqp])
        (fun _ _ h ↦ by rw [hact] at h; cases h)
        (fun _ _ h ↦ by rw [hact] at h; cases h))
      (by rw [orderedSetStep_lookup, hlog_non_upd fun _ h ↦ by cases h])
      (by rw [orderedSetStep_lookup, hst_k, hlu])
  | opt_range_empty p lo hi hloc hgt =>
    refine witness_linearize w (p := p) (op := .rangeQuery lo hi) (resp := .rangeResp [])
      (by rw [hst_k1, hst_k])
      (by simp [procStatusAt, hst_k, hloc])
      (by simp [procStatusAt, hst_k1])
      (hother_proc (fun q hqp ↦ by rw [hst_k1, hst_k]; simp [hqp])
        (fun _ _ h ↦ by rw [hact] at h; cases h)
        (fun _ _ h ↦ by rw [hact] at h; cases h))
      (by rw [orderedSetStep_rangeQuery, hlog_non_upd fun _ h ↦ by cases h])
      (by rw [orderedSetStep_rangeQuery, rangeQuery_eq_nil_of_lt _ hgt])
  | opt_range_finish_scan p lo hi scanned hne hloc hlohi hhi =>
    by_cases hwill : WillValidateRange τ p (k + 1)
    · have hrq := optRange_deferred_traversal_eq_snapshot τ hk (by rwa [hst_k]) hact hwill
      refine witness_linearize w (p := p) (op := .rangeQuery lo hi)
        (resp := .rangeResp ((scanned.map (·.refObs)).flatMap (imm.rangeQuery lo hi)))
        (by rw [hst_k1, hst_k])
        (by simp [procStatusAt, hst_k, hloc])
        (by simp [procStatusAt, hst_k1, hwill])
        (hother_proc (fun q hqp ↦ by rw [hst_k1, hst_k]; simp [hqp])
          (fun _ _ h ↦ by rw [hact] at h; cases h)
          (fun _ _ h ↦ by rw [hact] at h; cases h))
        (by rw [orderedSetStep_rangeQuery, hlog_non_upd fun _ h ↦ by cases h])
        (by rw [orderedSetStep_rangeQuery, hrq])
    · refine witness_stutter w (by rw [hst_k1, hst_k])
        (hlog_non_upd fun _ h ↦ by cases h) fun q ↦ ?_
      by_cases hqp : q = p
      · subst hqp; simp [procStatusAt, hst_k1, hst_k, hloc, hwill]
      · exact procStatusAt_eq_of_stutter τ hk (by rw [hst_k1, hst_k]; simp [hqp])
          (by rw [hact]; intro h; cases h) (by rw [hact]; intro h; cases h)
  | opt_range_validate_step_ok p lo hi scanned idx _ _ hloc _ _ =>
    have hiff := willValidateRange_iff_of_stay τ hk (q := p) (by rwa [hst_k])
      (by rw [hact]; intro h; cases h)
    refine witness_stutter w (by rw [hst_k1, hst_k])
      (hlog_non_upd fun _ h ↦ by cases h) fun q ↦ ?_
    by_cases hqp : q = p
    · subst hqp
      simp only [procStatusAt, hst_k1, hst_k, Function.update_self, hloc]
      by_cases hw : WillValidateRange τ q k
      · simp only [hw, hiff.mp hw, ↓reduceIte]
      · simp only [hw, mt hiff.mpr hw, ↓reduceIte]
    · exact procStatusAt_eq_of_stutter τ hk (by rw [hst_k1, hst_k]; simp [hqp])
        (by rw [hact]; intro h; cases h) (by rw [hact]; intro h; cases h)
  | opt_range_validate_done p lo hi scanned hloc =>
    have hwill : WillValidateRange τ p k :=
      willValidateRange_iff.mpr ⟨k, le_rfl, hk, hact, fun t h1 h2 ↦ by
        have htk : t = k := by omega
        rw [htk, hst_k, hloc]; trivial⟩
    refine witness_stutter w (by rw [hst_k1, hst_k])
      (hlog_non_upd fun _ h ↦ by cases h) fun q ↦ ?_
    by_cases hqp : q = p
    · subst hqp; simp [procStatusAt, hst_k1, hst_k, hloc, hwill]
    · exact procStatusAt_eq_of_stutter τ hk (by rw [hst_k1, hst_k]; simp [hqp])
        (by rw [hact]; intro h; cases h)
        (by rw [hact]; intro h; exact hqp (CAAction.optRangeValidateDone.inj h).symm)
  | opt_range_validate_fail p lo hi scanned idx _ _ hloc _ _ =>
    have hnowill : ¬ WillValidateRange τ p k :=
      not_willValidateRange_of_fail τ hk (lo := lo) (hi := hi) hact (by rw [hst_k1]; simp)
    refine witness_stutter w (by rw [hst_k1, hst_k])
      (hlog_non_upd fun _ h ↦ by cases h) fun q ↦ ?_
    by_cases hqp : q = p
    · subst hqp; simp [procStatusAt, hst_k1, hst_k, hloc, hnowill]
    · exact procStatusAt_eq_of_stutter τ hk (by rw [hst_k1, hst_k]; simp [hqp])
        (by rw [hact]; intro h; cases h) (by rw [hact]; intro h; cases h)
  | lock_range_copy_refs p lo hi locked hne refs hloc _ _ _ _ =>
    have hrq := lockRange_deferred_traversal_eq_snapshot τ hk (lo := lo) (hi := hi)
      (locked := locked) (refs := refs) hact (by rw [hst_k1]; simp)
    refine witness_linearize w (p := p) (op := .rangeQuery lo hi)
      (resp := .rangeResp (refs.flatMap (imm.rangeQuery lo hi)))
      (by rw [hst_k1, hst_k])
      (by simp [procStatusAt, hst_k, hloc])
      (by simp [procStatusAt, hst_k1])
      (hother_proc (fun q hqp ↦ by rw [hst_k1, hst_k]; simp [hqp])
        (fun _ _ h ↦ by rw [hact] at h; cases h)
        (fun _ _ h ↦ by rw [hact] at h; cases h))
      (by rw [orderedSetStep_rangeQuery, hlog_non_upd fun _ h ↦ by cases h])
      (by rw [orderedSetStep_rangeQuery, hrq])
  | respond p resp hloc =>
    refine witness_respond w (p := p) (resp := resp)
      (by rw [hst_k1, hst_k]) (hlog_non_upd fun _ h ↦ by cases h)
      (by simp [procStatusAt, hst_k, hloc])
      (by simp [procStatusAt, hst_k1])
      (hother_proc (fun q hqp ↦ by rw [hst_k1, hst_k]; simp [hqp])
        (fun _ _ h ↦ by rw [hact] at h; cases h)
        (fun _ _ h ↦ by rw [hact] at h; cases h))

private theorem caTreeLinInv_all {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {N : ℕ}
    (τ : CATreeTrace P imm params N) :
    ∀ k ≤ N, CATreeLinInv τ k := by
  intro k hk
  induction k with
  | zero => exact caTreeLinInv_zero τ
  | succ k ih => exact caTreeLinInv_step τ (by omega) (ih (by omega))

/-! ### Main linearizability and sequential consistency theorems (Section 3, line 155) -/

/-- **Linearizability of the Immutable-Data Contention Adapting Search Tree**
(Section 3, line 155 of `arXiv:1709.00722`): for **any** `ImmutableOrderedSet` implementation `imm`
and **any** `ContentionParams`, every reachable state of `caTreeLTS imm params` produces a
Herlihy–Wing linearizable history (`IsLinearizable`, from `CslibFrontier`) with respect to
`orderedSetSeqSpec`. -/
theorem optimizedCATree_linearizable {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) (params : ContentionParams)
    {tr : List (CAAction P K V)} {st : CATreeState P K V S}
    (hreach : (caTreeLTS imm params).MTr (caTreeInit imm) tr st) :
    IsLinearizable (fun _ : Unit ↦ orderedSetSeqSpec P K V) st.history := by
  obtain ⟨N, τ, hlast⟩ := CATreeTrace.ofMTr hreach
  obtain ⟨w⟩ := caTreeLinInv_all τ N le_rfl
  rw [← hlast]
  refine ⟨(τ.st N).history ++ w.R, ⟨w.R, w.hR_resp, rfl, w.hwf⟩,
    w.Seq, w.hseq, ?_, w.heq, w.hprec⟩
  intro x
  cases x
  have hobj : History.objSubhistory (Obj := Unit) w.Seq () = w.Seq :=
    History.objSubhistory_eq_self_of_forall_obj fun e _ ↦ by cases e <;> rfl
  rw [hobj]
  exact (mem_orderedSetSeqSpec_allowed w.Seq).mpr w.heval

/-- **Sequential Consistency Corollary**: every reachable history of `caTreeLTS imm params` is
sequentially consistent (`IsSequentiallyConsistent`, via `CslibFrontier`). -/
theorem optimizedCATree_sequentiallyConsistent {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) (params : ContentionParams)
    {tr : List (CAAction P K V)} {st : CATreeState P K V S}
    (hreach : (caTreeLTS imm params).MTr (caTreeInit imm) tr st) :
    IsSequentiallyConsistent (fun _ : Unit ↦ orderedSetSeqSpec P K V) st.history :=
  (optimizedCATree_linearizable imm params hreach).isSequentiallyConsistent

end Papers.arxiv_1709_00722
