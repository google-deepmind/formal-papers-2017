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

public import Mathlib.Data.Multiset.Filter
public import Papers.arxiv_1705_02257.Classification
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Empty Block Movement, Block Permutation, and Cleanup Correctness

This module formalizes Sections 4.2, 4.3, and Appendix A of Axtmann, Witt, Ferizovic, and Sanders,
*In-place Parallel Super Scalar Samplesort (IPS$^4$o)* (`arXiv:1705.02257`):

* **Section 4.2 (`main.tex:309-318`)**: Exact prefix-sum delimiter rounding
  `d_i = ⌈P_i / b⌉`, proof that every bucket's aligned block range `[d_i, d_{i+1})` accommodates
  all full blocks of bucket `i`, and proof that at most one overflow block is ever needed.
* **Appendix A (`main.tex:680-694`)**: Empty block movement compacting each bucket's full blocks
  to the front of `[d_i, d_{i+1})` to establish the block permutation invariant.
* **Section 4.2 (`main.tex:330-400`)**: Operational state machine `BlockPermState` /
  `blockPermStep` / `blockPermRun`, invariant preservation (`BlockPermInv`), exact multiset
  conservation, termination in at most `2 * numBlocks` steps, and final placement correctness.
* **Section 4.3 (`main.tex:403-429`)**: Exact head/tail/overflow/buffer slot conservation
  (`cleanup_slot_conservation`) and specification-level partitioning correctness
  (`ips4oPartition_correct`, `ips4oPartition_ordered`). Note: `ips4oPartition` is a
  specification-level bucket-filter assembly matching the Section 4.3 postcondition rather than
  an operational composition of `localClassifyRun`, `compactBucketSlots`, `blockPermRun`, and
  cleanup.

## Main results

* `Papers.arxiv_1705_02257.bucketDelim_capacity`,
  `Papers.arxiv_1705_02257.bucketDelim_end_le_div_add_one`: delimiter rounding capacity and
  single-overflow-block guarantee.
* `Papers.arxiv_1705_02257.compactBucketSlots_inv`,
  `Papers.arxiv_1705_02257.blockPermInv_of_compacted`: Appendix A compaction establishes the
  initial block permutation invariant.
* `Papers.arxiv_1705_02257.blockPermRun_correct`: termination, multiset conservation, and
  global block placement correctness of block permutation.
* `Papers.arxiv_1705_02257.cleanup_slot_conservation`,
  `Papers.arxiv_1705_02257.ips4oPartition_correct`,
  `Papers.arxiv_1705_02257.ips4oPartition_ordered`: cleanup conservation and specification-level
  partitioning correctness.
-/

public section

namespace Papers.arxiv_1705_02257

/-! ### Section 4.2: Bucket Prefix Sums and Delimiter Rounding -/

/-- Exact starting element index `P_i = ∑_{j < i} c_j` of bucket `i` (`main.tex:309`). -/
@[expose] def bucketPrefix {k : ℕ} (c : Fin k → ℕ) (i : ℕ) : ℕ :=
  ∑ j : Fin k, if j.1 < i then c j else 0

/-- Bucket `0` starts at index `0`. -/
@[simp] theorem bucketPrefix_zero {k : ℕ} (c : Fin k → ℕ) : bucketPrefix c 0 = 0 := by
  simp [bucketPrefix]

/-- Advancing from bucket `i` to `i + 1` adds `c i` to the prefix sum. -/
theorem bucketPrefix_succ {k : ℕ} (c : Fin k → ℕ) (i : Fin k) :
    bucketPrefix c (i.1 + 1) = bucketPrefix c i.1 + c i := by
  unfold bucketPrefix
  have hsplit : ∀ j : Fin k,
      (if j.1 < i.1 + 1 then c j else 0) =
        (if j.1 < i.1 then c j else 0) + (if j = i then c j else 0) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · have hne : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
      have hiff : (j.1 < i.1 + 1) ↔ (j.1 < i.1) := by omega
      simp [hj, hiff]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

/-- The prefix sum at `k` equals the total element count `∑ j, c j`. -/
theorem bucketPrefix_end {k : ℕ} (c : Fin k → ℕ) :
    bucketPrefix c k = ∑ j : Fin k, c j := by
  unfold bucketPrefix
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [j.2]

/-- Bucket prefix sums are monotone. -/
theorem bucketPrefix_mono {k : ℕ} (c : Fin k → ℕ) : Monotone (bucketPrefix c) := by
  intro a b hab
  unfold bucketPrefix
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

/-- Rounded-up block delimiter `d_i = ⌈P_i / b⌉` for a prefix sum `P_i` and block size `b`
(`main.tex:312-313`). -/
@[expose] def bucketDelimiter (prefixCount b : ℕ) : ℕ :=
  ceilDiv prefixCount b

/-- Rounded-up block delimiter `d_i = ⌈P_i / b⌉` (`main.tex:312-313`). -/
@[expose] def bucketDelim {k : ℕ} (c : Fin k → ℕ) (b i : ℕ) : ℕ :=
  bucketDelimiter (bucketPrefix c i) b

/-- Delimiter `0` is `0`. -/
@[simp] theorem bucketDelim_zero {k : ℕ} (c : Fin k → ℕ) (b : ℕ) : bucketDelim c b 0 = 0 := by
  simp [bucketDelim, bucketDelimiter]

/-- Rounded bucket delimiters are monotone. -/
theorem bucketDelim_mono {k : ℕ} (c : Fin k → ℕ) (b : ℕ) : Monotone (bucketDelim c b) :=
  fun _ _ hab ↦ ceilDiv_mono_left (bucketPrefix_mono c hab)

/-- **Bucket Capacity Theorem (`main.tex:312-315`)**:
For any positive block size `b` and bucket `i : Fin k`, the number of aligned block slots
`d_{i+1} - d_i` is at least `c_i / b`. -/
theorem bucketDelim_capacity {k : ℕ} (c : Fin k → ℕ) {b : ℕ} (hb : 0 < b) (i : Fin k) :
    c i / b ≤ bucketDelim c b (i.1 + 1) - bucketDelim c b i.1 := by
  unfold bucketDelim bucketDelimiter
  rw [bucketPrefix_succ]
  have hmul : (c i / b) * b ≤ c i := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le (c i) b
  have hle : bucketPrefix c i.1 + (c i / b) * b ≤ bucketPrefix c i.1 + c i :=
    Nat.add_le_add_left hmul _
  have hmono := ceilDiv_mono_left (b := b) hle
  rw [ceilDiv_add_mul_right hb] at hmono
  omega

/-- Any full-block count `m` satisfying `m * b ≤ c i` fits inside bucket `i`'s aligned block
range `[d_i, d_{i+1})`. -/
theorem fullBlocks_le_bucketDelim_span {k : ℕ} (c : Fin k → ℕ) {b m : ℕ} (hb : 0 < b)
    (i : Fin k) (hm : m * b ≤ c i) :
    m ≤ bucketDelim c b (i.1 + 1) - bucketDelim c b i.1 := by
  have hdiv : m ≤ c i / b := (Nat.le_div_iff_mul_le hb).2 hm
  exact hdiv.trans (bucketDelim_capacity c hb i)

/-- **Single Overflow Block Guarantee (`main.tex:316-317`)**:
The final delimiter `d_k` equals `n / b` when `b ∣ n` and at most `n / b + 1` in general, so at
most one single overflow block is ever needed beyond the `n / b` complete blocks of `A`. -/
theorem bucketDelim_end_le_div_add_one {k : ℕ} (c : Fin k → ℕ) {b : ℕ} (hb : 0 < b) :
    bucketDelim c b k ≤ (∑ j : Fin k, c j) / b + 1 := by
  unfold bucketDelim bucketDelimiter
  rw [bucketPrefix_end]
  exact ceilDiv_le_div_add_one hb

/-- When `b ∣ ∑ j, c j`, `d_k = (∑ j, c j) / b` and no overflow block is needed. -/
theorem bucketDelim_end_eq_div_of_dvd {k : ℕ} (c : Fin k → ℕ) {b : ℕ} (hb : 0 < b)
    (hdvd : b ∣ ∑ j : Fin k, c j) :
    bucketDelim c b k = (∑ j : Fin k, c j) / b := by
  unfold bucketDelim bucketDelimiter
  rw [bucketPrefix_end]
  rcases hdvd with ⟨q, hq⟩
  rw [hq]
  have h1 : ceilDiv (0 + q * b) b = ceilDiv 0 b + q := ceilDiv_add_mul_right hb
  rw [zero_add, ceilDiv_zero_left, zero_add] at h1
  rw [Nat.mul_comm, h1, Nat.mul_div_cancel _ hb]

/-! ### Appendix A: Empty Block Movement -/

/-- Compaction of a bucket's block slots (`main.tex:680-694`): moves all full (`some`) blocks to
the front and all empty (`none`) slots to the end. -/
@[expose] def compactBucketSlots {α : Type*} {k b : ℕ} (L : List (Option (FullBlock α k b))) :
    List (Option (FullBlock α k b)) :=
  let fulls := L.filterMap id
  fulls.map some ++ List.replicate (L.length - fulls.length) none

private theorem list_filterMap_id_cons_none {α : Type*} (tl : List (Option α)) :
    (none :: tl).filterMap id = tl.filterMap id := rfl

private theorem list_filterMap_id_cons_some {α : Type*} (v : α) (tl : List (Option α)) :
    (some v :: tl).filterMap id = v :: tl.filterMap id := rfl

private theorem filterMap_id_length_le {α : Type*} (L : List (Option α)) :
    (L.filterMap id).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons x tl ih =>
    cases x with
    | none => rw [list_filterMap_id_cons_none, List.length_cons]; omega
    | some v => rw [list_filterMap_id_cons_some, List.length_cons, List.length_cons]; omega

/-- Compaction preserves the total number of block slots in the bucket. -/
theorem compactBucketSlots_length {α : Type*} {k b : ℕ} (L : List (Option (FullBlock α k b))) :
    (compactBucketSlots L).length = L.length := by
  unfold compactBucketSlots
  simp only [List.length_append, List.length_map, List.length_replicate]
  have hle := filterMap_id_length_le L
  omega

/-- Compaction preserves the exact list (hence multiset) of full blocks in the bucket. -/
theorem compactBucketSlots_filterMap {α : Type*} {k b : ℕ}
    (L : List (Option (FullBlock α k b))) :
    (compactBucketSlots L).filterMap id = L.filterMap id := by
  unfold compactBucketSlots
  rw [List.filterMap_append]
  have h1 : ((L.filterMap id).map some).filterMap id = L.filterMap id := by
    induction (L.filterMap id) with
    | nil => rfl
    | cons a tl ih => rw [List.map_cons, list_filterMap_id_cons_some, ih]
  have h2 : (List.replicate (L.length - (L.filterMap id).length)
      (none : Option (FullBlock α k b))).filterMap id = [] := by
    generalize L.length - (L.filterMap id).length = m
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, list_filterMap_id_cons_none, ih]
  rw [h1, h2, List.append_nil]

/-- **Appendix A Empty Block Movement Invariant (`main.tex:682-694`)**:
After compaction, every slot index `< (L.filterMap id).length` holds a full block (`isSome`), and
every slot index `≥ (L.filterMap id).length` is empty (`none`). -/
theorem compactBucketSlots_inv {α : Type*} {k b : ℕ} (L : List (Option (FullBlock α k b))) :
    let r := (L.filterMap id).length
    (∀ (j : ℕ) (hj : j < (compactBucketSlots L).length), j < r →
      ((compactBucketSlots L)[j]'hj).isSome) ∧
    (∀ (j : ℕ) (hj : j < (compactBucketSlots L).length), r ≤ j →
      (compactBucketSlots L)[j]'hj = none) := by
  dsimp only
  constructor
  · intro j hj hlt
    have hj_app : j < ((L.filterMap id).map some).length := by
      rw [List.length_map]; exact hlt
    have hget : (compactBucketSlots L)[j]'hj = ((L.filterMap id).map some)[j]'hj_app :=
      List.getElem_append_left hj_app
    rw [hget, List.getElem_map]
    rfl
  · intro j hj hge
    have hj_ge : ((L.filterMap id).map some).length ≤ j := by
      rw [List.length_map]; exact hge
    have hget : (compactBucketSlots L)[j]'hj =
        (List.replicate (L.length - (L.filterMap id).length) none)[j -
          ((L.filterMap id).map some).length]'(by
          have := compactBucketSlots_length L
          simp only [List.length_map, List.length_replicate] at hj_ge ⊢
          omega) := List.getElem_append_right hj_ge
    rw [hget, List.getElem_replicate]

/-! ### Section 4.2: Block Permutation State Machine and Correctness -/

/-- State of the IPS$^4$o block permutation phase over `numBlocks` aligned block slots partitioned
into `k` buckets (`main.tex:330-400`).
Here `rEnd i` represents the exclusive upper bound `r_i + 1` of unprocessed blocks in bucket `i`,
avoiding `ℕ` underflow when `r_i = d_i - 1`. -/
@[ext] structure BlockPermState (α : Type*) (k b numBlocks : ℕ) where
  /-- Current contents of each aligned block slot (`some blk` = full block, `none` = empty). -/
  slots : Fin numBlocks → Option (FullBlock α k b)
  /-- Write pointer `w_i` for each bucket `i`: slots in `[d_i, w_i)` are correctly placed. -/
  w : Fin k → ℕ
  /-- Exclusive read pointer `r_i + 1` for each bucket `i`: slots in `[w_i, rEnd i)` are
  unprocessed. -/
  rEnd : Fin k → ℕ
  /-- Active swap buffer holding at most one in-flight full block. -/
  swapBuf : Option (FullBlock α k b)

/-- Multiset of all full blocks currently held across all array slots and the swap buffer. -/
@[expose] def BlockPermState.allBlocks {α : Type*} {k b numBlocks : ℕ}
    (st : BlockPermState α k b numBlocks) : Multiset (FullBlock α k b) :=
  (Finset.univ.val.map st.slots).filterMap id + (st.swapBuf.toList : Multiset (FullBlock α k b))

/-- Exact partition of `numBlocks` into `k` contiguous bucket ranges `[d i, d (i + 1))`. -/
structure BucketLayout (k numBlocks : ℕ) where
  /-- Monotone delimiter array `d 0, d 1, ..., d k`. -/
  d : ℕ → ℕ
  /-- First bucket begins at slot `0`. -/
  d_zero : d 0 = 0
  /-- Delimiters are monotone. -/
  d_mono : Monotone d
  /-- Last bucket ends at `numBlocks`. -/
  d_end : d k = numBlocks

/-- **Block Permutation Invariant (`main.tex:333-346`, Fig. `fig:block perm invariant`)**:
1. Pointer bounds: `d_i ≤ w_i ≤ d_{i+1}` and `d_i ≤ rEnd_i ≤ d_{i+1}`.
2. Correct prefix: slots in `[d_i, w_i)` hold full blocks belonging to bucket `i`.
3. Unprocessed middle: slots in `[w_i, rEnd_i)` hold full blocks.
4. Empty suffix: slots in `[max w_i rEnd_i, d_{i+1})` are empty (`none`).
5. Capacity conservation: for every bucket `i`, total number of blocks belonging to bucket `i`
   across all slots and `swapBuf` is at most `d_{i+1} - d_i`. -/
structure BlockPermInv {α : Type*} {k b numBlocks : ℕ} (L : BucketLayout k numBlocks)
    (st : BlockPermState α k b numBlocks) : Prop where
  /-- Write pointers stay within their bucket range. -/
  w_bounds : ∀ i : Fin k, L.d i.1 ≤ st.w i ∧ st.w i ≤ L.d (i.1 + 1)
  /-- Exclusive read pointers stay within their bucket range. -/
  r_bounds : ∀ i : Fin k, L.d i.1 ≤ st.rEnd i ∧ st.rEnd i ≤ L.d (i.1 + 1)
  /-- Every slot in `[d_i, w_i)` holds a full block belonging to bucket `i`. -/
  correct_prefix : ∀ (i : Fin k) (p : Fin numBlocks),
    L.d i.1 ≤ p.1 → p.1 < st.w i → ∃ blk, st.slots p = some blk ∧ blk.bucket = i
  /-- Every slot in `[w_i, rEnd_i)` holds an unprocessed full block. -/
  unprocessed_mid : ∀ (i : Fin k) (p : Fin numBlocks),
    st.w i ≤ p.1 → p.1 < st.rEnd i → (st.slots p).isSome
  /-- Every slot in `[max w_i rEnd_i, d_{i+1})` is empty. -/
  empty_suffix : ∀ (i : Fin k) (p : Fin numBlocks),
    max (st.w i) (st.rEnd i) ≤ p.1 → p.1 < L.d (i.1 + 1) → st.slots p = none
  /-- Total number of blocks destined for bucket `i` fits in `[d_i, d_{i+1})`. -/
  capacity : ∀ i : Fin k,
    st.allBlocks.countP (fun blk ↦ blk.bucket = i) ≤ L.d (i.1 + 1) - L.d i.1

/-- Construct `BlockPermInv` from compacted per-bucket slot slices (`compactBucketSlots`),
enabling downstream modules to instantiate `BlockPermInv` for any `k ≥ 1`. -/
theorem blockPermInv_of_compacted {α : Type*} {k b numBlocks : ℕ}
    (L : BucketLayout k numBlocks)
    (bucketSlots : Fin k → List (Option (FullBlock α k b)))
    (hlen : ∀ i : Fin k, (bucketSlots i).length = L.d (i.1 + 1) - L.d i.1)
    (slots : Fin numBlocks → Option (FullBlock α k b))
    (hslots : ∀ (i : Fin k) (p : Fin numBlocks)
      (hp1 : L.d i.1 ≤ p.1) (hp2 : p.1 < L.d (i.1 + 1)),
      slots p = (compactBucketSlots (bucketSlots i))[p.1 - L.d i.1]'(by
        rw [compactBucketSlots_length, hlen i]; omega))
    (hcap : ∀ i : Fin k,
      ((Finset.univ.val.map slots).filterMap id).countP (fun blk ↦ blk.bucket = i) ≤
        L.d (i.1 + 1) - L.d i.1) :
    BlockPermInv L
      { slots := slots
        w := fun i ↦ L.d i.1
        rEnd := fun i ↦ L.d i.1 + ((bucketSlots i).filterMap id).length
        swapBuf := none } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨le_rfl, L.d_mono (Nat.le_succ i.1)⟩
  · intro i
    dsimp only
    have hle := filterMap_id_length_le (bucketSlots i)
    have hdm : L.d i.1 ≤ L.d (i.1 + 1) := L.d_mono (Nat.le_succ i.1)
    rw [hlen i] at hle
    exact ⟨Nat.le_add_right _ _, by omega⟩
  · intro i p hp1 hp2
    exact absurd hp2 (Nat.not_lt.2 hp1)
  · intro i p hp1 hp2
    dsimp only at hp1 hp2 ⊢
    have hle := filterMap_id_length_le (bucketSlots i)
    have hdm : L.d i.1 ≤ L.d (i.1 + 1) := L.d_mono (Nat.le_succ i.1)
    rw [hlen i] at hle
    have hp_lt : p.1 < L.d (i.1 + 1) := by omega
    rw [hslots i p hp1 hp_lt]
    exact (compactBucketSlots_inv (bucketSlots i)).1 (p.1 - L.d i.1)
      (by rw [compactBucketSlots_length, hlen i]; omega) (by omega)
  · intro i p hp1 hp2
    dsimp only at hp1 ⊢
    have hp_ge_r : L.d i.1 + ((bucketSlots i).filterMap id).length ≤ p.1 :=
      (le_max_right _ _).trans hp1
    have hp1' : L.d i.1 ≤ p.1 := (Nat.le_add_right _ _).trans hp_ge_r
    rw [hslots i p hp1' hp2]
    exact (compactBucketSlots_inv (bucketSlots i)).2 (p.1 - L.d i.1)
      (by rw [compactBucketSlots_length, hlen i]; omega) (by omega)
  · intro i
    simpa [BlockPermState.allBlocks] using hcap i

/-- Termination measure for block permutation: `2 * ∑_i (rEnd_i - w_i) + isSome(swapBuf)`. -/
@[expose] def BlockPermState.measure {α : Type*} {k b numBlocks : ℕ}
    (st : BlockPermState α k b numBlocks) : ℕ :=
  2 * (∑ i : Fin k, (st.rEnd i - st.w i)) + if st.swapBuf.isSome then 1 else 0

private theorem multiset_filterMap_id_cons_none {β : Type*} (s : Multiset (Option β)) :
    (none ::ₘ s).filterMap id = s.filterMap id :=
  Multiset.filterMap_cons_none (f := id) (a := none) (s := s) rfl

private theorem multiset_filterMap_id_cons_some {β : Type*} (b : β) (s : Multiset (Option β)) :
    (some b ::ₘ s).filterMap id = b ::ₘ s.filterMap id :=
  Multiset.filterMap_cons_some (f := id) (a := some b) (b := b) s rfl

private theorem filterMap_map_update_add {m : ℕ} {β : Type*}
    (f : Fin m → Option β) (p : Fin m) (v : Option β) :
    (Finset.univ.val.map (Function.update f p v)).filterMap id + (f p).toList =
      (Finset.univ.val.map f).filterMap id + v.toList := by
  classical
  have hmem : p ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ p
  have herase : (Finset.univ : Finset (Fin m)).val = p ::ₘ (Finset.univ.erase p).val := by
    have hnd : p ∉ (Finset.univ.erase p).val := Finset.notMem_erase p Finset.univ
    have hins := Finset.insert_erase hmem
    have hval := congrArg Finset.val hins
    rw [Finset.insert_val_of_notMem hnd] at hval
    exact hval.symm
  have heq : (Finset.univ.erase p).val.map (Function.update f p v) =
      (Finset.univ.erase p).val.map f := by
    refine Multiset.map_congr rfl fun q hq ↦ ?_
    have hq' : q ∈ Finset.univ.erase p := hq
    have hne : q ≠ p := (Finset.mem_erase.1 hq').1
    exact Function.update_of_ne hne v f
  rw [herase, Multiset.map_cons, Multiset.map_cons, Function.update_self, heq]
  set rest := ((Finset.univ.erase p).val.map f).filterMap id
  cases hv : v <;> cases hfp : f p
  · simp
  · rename_i b
    rw [multiset_filterMap_id_cons_none, multiset_filterMap_id_cons_some]
    simp only [Option.toList_some, Option.toList_none, Multiset.coe_singleton, Multiset.coe_nil,
      add_zero]
    rw [add_comm, Multiset.singleton_add]
  · rename_i a
    rw [multiset_filterMap_id_cons_none, multiset_filterMap_id_cons_some]
    simp only [Option.toList_some, Option.toList_none, Multiset.coe_singleton, Multiset.coe_nil,
      add_zero]
    rw [add_comm, Multiset.singleton_add]
  · rename_i a b
    rw [multiset_filterMap_id_cons_some, multiset_filterMap_id_cons_some]
    simp only [Option.toList_some, Multiset.coe_singleton]
    rw [Multiset.cons_add, Multiset.cons_add]
    have h1 : a ::ₘ (rest + {b}) = a ::ₘ b ::ₘ rest := by
      rw [add_comm rest {b}, Multiset.singleton_add]
    have h2 : b ::ₘ (rest + {a}) = b ::ₘ a ::ₘ rest := by
      rw [add_comm rest {a}, Multiset.singleton_add]
    rw [h1, h2, Multiset.cons_swap]

private theorem countP_slots_ge_prefix {α : Type*} {k b numBlocks : ℕ}
    (L : BucketLayout k numBlocks) {st : BlockPermState α k b numBlocks}
    (hinv : BlockPermInv L st) (i : Fin k) :
    st.w i - L.d i.1 ≤
      ((Finset.univ.val.map st.slots).filterMap id).countP (fun blk ↦ blk.bucket = i) := by
  classical
  let S : Finset (Fin numBlocks) :=
    Finset.univ.filter (fun p : Fin numBlocks ↦ L.d i.1 ≤ p.1 ∧ p.1 < st.w i)
  have hdi_le : st.w i ≤ numBlocks := by
    calc
      st.w i ≤ L.d (i.1 + 1) := (hinv.w_bounds i).2
      _ ≤ L.d k := L.d_mono (by omega)
      _ = numBlocks := L.d_end
  have hcard : S.card = st.w i - L.d i.1 := by
    have hbij : Finset.card S = (Finset.Ico (L.d i.1) (st.w i)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp
        have ⟨h1, h2⟩ := (Finset.mem_filter.1 hp).2
        exact Finset.mem_Ico.2 ⟨h1, h2⟩
      · intro p₁ _ p₂ _ h
        exact Fin.ext h
      · intro m hm
        have ⟨h1, h2⟩ := Finset.mem_Ico.1 hm
        refine ⟨⟨m, lt_of_lt_of_le h2 hdi_le⟩, ?_, rfl⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
    rw [hbij, Nat.card_Ico]
  have hsub : S.val ≤ (Finset.univ : Finset (Fin numBlocks)).val :=
    Finset.val_le_iff.2 (Finset.filter_subset _ _)
  have hmap_le : (S.val.map st.slots).filterMap id ≤
      (Finset.univ.val.map st.slots).filterMap id := by
    rcases Multiset.le_iff_exists_add.1 hsub with ⟨t, ht⟩
    rw [ht, Multiset.map_add, Multiset.filterMap_add]
    exact Multiset.le_add_right _ _
  have hcount_le : ((S.val.map st.slots).filterMap id).countP (fun blk ↦ blk.bucket = i) ≤
      ((Finset.univ.val.map st.slots).filterMap id).countP (fun blk ↦ blk.bucket = i) := by
    rcases Multiset.le_iff_exists_add.1 hmap_le with ⟨t, ht⟩
    rw [ht, Multiset.countP_add]
    exact Nat.le_add_right _ _
  have hS_eq : ((S.val.map st.slots).filterMap id).countP (fun blk ↦ blk.bucket = i) = S.card := by
    have hmem : ∀ p ∈ S.val, ∃ blk, st.slots p = some blk ∧ blk.bucket = i := by
      intro p hp
      have hp' : p ∈ S := hp
      have ⟨h1, h2⟩ := (Finset.mem_filter.1 hp').2
      exact hinv.correct_prefix i p h1 h2
    have haux : ∀ (M : Multiset (Fin numBlocks)),
        (∀ p ∈ M, ∃ blk, st.slots p = some blk ∧ blk.bucket = i) →
        ((M.map st.slots).filterMap id).countP (fun blk ↦ blk.bucket = i) = M.card := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | cons p M ih =>
        intro hpM
        rcases hpM p (Multiset.mem_cons_self p M) with ⟨blk, hblk, hbuck⟩
        rw [Multiset.map_cons, hblk, multiset_filterMap_id_cons_some,
          Multiset.countP_cons_of_pos (p := fun x : FullBlock α k b ↦ x.bucket = i) _ hbuck,
          Multiset.card_cons]
        rw [ih fun q hq ↦ hpM q (Multiset.mem_cons_of_mem hq)]
    exact haux S.val hmem
  omega

/-- Key non-overflow lemma: when `swapBuf = some blk` holds an in-flight block for bucket `dest`,
its write pointer `w dest` is strictly below `d (dest + 1)`, so placing `blk` at `w dest` never
overflows bucket `dest`. -/
theorem w_lt_delim_of_swapBuf {α : Type*} {k b numBlocks : ℕ}
    (L : BucketLayout k numBlocks) {st : BlockPermState α k b numBlocks}
    (hinv : BlockPermInv L st) {blk : FullBlock α k b} (hbuf : st.swapBuf = some blk) :
    st.w blk.bucket < L.d (blk.bucket.1 + 1) := by
  classical
  have hcap := hinv.capacity blk.bucket
  have hpre := countP_slots_ge_prefix L hinv blk.bucket
  unfold BlockPermState.allBlocks at hcap
  rw [hbuf, Option.toList_some, Multiset.countP_add] at hcap
  have h1 : (([blk] : List (FullBlock α k b)) : Multiset (FullBlock α k b)).countP
      (fun x ↦ x.bucket = blk.bucket) = 1 := by
    rw [Multiset.coe_countP]
    simp
  rw [h1] at hcap
  have hwb := (hinv.w_bounds blk.bucket).1
  omega

private theorem bucket_disjoint_of_ne {k numBlocks : ℕ} (L : BucketLayout k numBlocks)
    {i j : Fin k} (hne : i ≠ j) {p : ℕ}
    (hi1 : L.d i.1 ≤ p) (hi2 : p < L.d (i.1 + 1))
    (hj1 : L.d j.1 ≤ p) (hj2 : p < L.d (j.1 + 1)) : False := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : L.d (i.1 + 1) ≤ L.d j.1 := L.d_mono (by omega)
    omega
  · have hle : L.d (j.1 + 1) ≤ L.d i.1 := L.d_mono (by omega)
    omega

/-- Single step of the IPS$^4$o block permutation phase (`main.tex:350-386`).
Returns `none` once every bucket has no unprocessed blocks (`∀ i, rEnd i ≤ w i`) and `swapBuf`
is empty; otherwise returns `some st'` with strictly smaller termination measure. -/
noncomputable def blockPermStep {α : Type*} {k b numBlocks : ℕ} (L : BucketLayout k numBlocks)
    (st : BlockPermState α k b numBlocks) (hinv : BlockPermInv L st) :
    Option (BlockPermState α k b numBlocks) :=
  match hbuf : st.swapBuf with
  | none =>
    if hex : ∃ p : Fin k, st.w p < st.rEnd p then
      let p := Classical.choose hex
      have hp : st.w p < st.rEnd p := Classical.choose_spec hex
      have hlt : st.rEnd p - 1 < numBlocks := by
        have h1 := (hinv.r_bounds p).2
        have h2 : L.d (p.1 + 1) ≤ L.d k := L.d_mono (by omega)
        rw [L.d_end] at h2
        omega
      let idx : Fin numBlocks := ⟨st.rEnd p - 1, hlt⟩
      some
        { slots := Function.update st.slots idx none
          w := st.w
          rEnd := Function.update st.rEnd p (st.rEnd p - 1)
          swapBuf := st.slots idx }
    else
      none
  | some blk =>
    let dest := blk.bucket
    have hw_lt_d : st.w dest < L.d (dest.1 + 1) := w_lt_delim_of_swapBuf L hinv hbuf
    have hw_lt : st.w dest < numBlocks := by
      have h2 : L.d (dest.1 + 1) ≤ L.d k := L.d_mono (by omega)
      rw [L.d_end] at h2
      omega
    let idx : Fin numBlocks := ⟨st.w dest, hw_lt⟩
    if st.w dest < st.rEnd dest then
      -- Case 1 (`main.tex:383-384`): swap into unprocessed slot `w[dest]`
      some
        { slots := Function.update st.slots idx (some blk)
          w := Function.update st.w dest (st.w dest + 1)
          rEnd := st.rEnd
          swapBuf := st.slots idx }
    else
      -- Case 2 (`main.tex:385`): write into empty slot `w[dest]`
      some
        { slots := Function.update st.slots idx (some blk)
          w := Function.update st.w dest (st.w dest + 1)
          rEnd := st.rEnd
          swapBuf := none }

/-- **Block Permutation Step Preservation & Termination Progress (`main.tex:333-386`)**:
Whenever `blockPermStep` returns `some st'`, `st'` preserves `BlockPermInv`, preserves the exact
multiset `allBlocks`, and strictly decreases `BlockPermState.measure`. -/
theorem blockPermStep_spec {α : Type*} {k b numBlocks : ℕ} (L : BucketLayout k numBlocks)
    {st st' : BlockPermState α k b numBlocks} (hinv : BlockPermInv L st)
    (hstep : blockPermStep L st hinv = some st') :
    BlockPermInv L st' ∧ st'.allBlocks = st.allBlocks ∧ st'.measure < st.measure := by
  classical
  unfold blockPermStep at hstep
  split at hstep
  · rename_i hbuf
    dsimp only at hstep
    split_ifs at hstep with hex
    · set p := Classical.choose hex
      have hp : st.w p < st.rEnd p := Classical.choose_spec hex
      have hr_le : st.rEnd p ≤ L.d (p.1 + 1) := (hinv.r_bounds p).2
      have hw_ge : L.d p.1 ≤ st.w p := (hinv.w_bounds p).1
      have hidx_lt : st.rEnd p - 1 < numBlocks := by
        have h2 : L.d (p.1 + 1) ≤ L.d k := L.d_mono (by omega)
        rw [L.d_end] at h2
        omega
      let idx : Fin numBlocks := ⟨st.rEnd p - 1, hidx_lt⟩
      have hst'_eq : st' = { slots := Function.update st.slots idx none
                             w := st.w
                             rEnd := Function.update st.rEnd p (st.rEnd p - 1)
                             swapBuf := st.slots idx } := by
        injection hstep with h
        exact h.symm
      subst hst'_eq
      have hslot_some : (st.slots idx).isSome :=
        hinv.unprocessed_mid p idx (by dsimp [idx]; omega) (by dsimp [idx]; omega)
      have hall : ({ slots := Function.update st.slots idx none
                     w := st.w
                     rEnd := Function.update st.rEnd p (st.rEnd p - 1)
                     swapBuf := st.slots idx } : BlockPermState α k b numBlocks).allBlocks =
          st.allBlocks := by
        unfold BlockPermState.allBlocks
        dsimp only
        rw [hbuf, Option.toList_none, Multiset.coe_nil, add_zero]
        have hupd := filterMap_map_update_add st.slots idx none
        simpa using hupd
      refine ⟨?_, hall, ?_⟩
      · refine ⟨hinv.w_bounds, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          dsimp only
          by_cases hip : i = p
          · subst hip; simp only [Function.update_self]; omega
          · rw [Function.update_of_ne hip]; exact hinv.r_bounds i
        · intro i q hq1 hq2
          dsimp only at hq2 ⊢
          have hqne : q ≠ idx := by
            intro heq
            subst heq
            by_cases hip : i = p
            · subst hip; dsimp [idx] at hq2; omega
            · exact bucket_disjoint_of_ne L hip hq1
                (lt_of_lt_of_le hq2 (hinv.w_bounds i).2) (by dsimp [idx]; omega)
                (by dsimp [idx]; omega)
          rw [Function.update_of_ne hqne]
          exact hinv.correct_prefix i q hq1 hq2
        · intro i q hq1 hq2
          dsimp only at hq1 hq2 ⊢
          by_cases hip : i = p
          · subst hip
            simp only [Function.update_self] at hq2
            have hqne : q ≠ idx := by
              intro heq; subst heq; dsimp [idx] at hq2; omega
            rw [Function.update_of_ne hqne]
            exact hinv.unprocessed_mid p q hq1 (by omega)
          · rw [Function.update_of_ne hip] at hq2
            have hqne : q ≠ idx := by
              intro heq
              subst heq
              exact bucket_disjoint_of_ne L hip ((hinv.w_bounds i).1.trans hq1)
                (lt_of_lt_of_le hq2 (hinv.r_bounds i).2) (by dsimp [idx]; omega)
                (by dsimp [idx]; omega)
            rw [Function.update_of_ne hqne]
            exact hinv.unprocessed_mid i q hq1 hq2
        · intro i q hq1 hq2
          dsimp only at hq1 ⊢
          by_cases hq : q = idx
          · subst hq; simp
          · rw [Function.update_of_ne hq]
            by_cases hip : i = p
            · subst hip
              simp only [Function.update_self] at hq1
              have hq1' : max (st.w p) (st.rEnd p) ≤ q.1 := by
                have hne : q.1 ≠ st.rEnd p - 1 := fun h ↦ hq (Fin.ext h)
                omega
              exact hinv.empty_suffix p q hq1' hq2
            · rw [Function.update_of_ne hip] at hq1
              exact hinv.empty_suffix i q hq1 hq2
        · intro i
          exact hall ▸ hinv.capacity i
      · unfold BlockPermState.measure
        dsimp only
        rw [hbuf]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
        have hsum_drop : ∑ i : Fin k, (Function.update st.rEnd p (st.rEnd p - 1) i - st.w i) + 1 =
            ∑ i : Fin k, (st.rEnd i - st.w i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
          have her : ∑ i ∈ Finset.univ.erase p,
              (Function.update st.rEnd p (st.rEnd p - 1) i - st.w i) =
              ∑ i ∈ Finset.univ.erase p, (st.rEnd i - st.w i) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [Function.update_of_ne (Finset.mem_erase.1 hi).1]
          rw [her, Function.update_self]
          omega
        cases (st.slots idx).isSome
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]; omega
  · rename_i blk hbuf
    dsimp only at hstep
    set dest := blk.bucket
    have hw_lt_d : st.w dest < L.d (dest.1 + 1) := w_lt_delim_of_swapBuf L hinv hbuf
    have hw_ge : L.d dest.1 ≤ st.w dest := (hinv.w_bounds dest).1
    have hw_lt : st.w dest < numBlocks := by
      have h2 : L.d (dest.1 + 1) ≤ L.d k := L.d_mono (by omega)
      rw [L.d_end] at h2
      omega
    let idx : Fin numBlocks := ⟨st.w dest, hw_lt⟩
    split_ifs at hstep with hwr
    · -- Case 1: swap into unprocessed slot `w[dest]`
      have hwr' : st.w dest < st.rEnd dest := hwr
      have hst'_eq : st' = { slots := Function.update st.slots idx (some blk)
                             w := Function.update st.w dest (st.w dest + 1)
                             rEnd := st.rEnd
                             swapBuf := st.slots idx } := by
        injection hstep with h
        exact h.symm
      subst hst'_eq
      have hall : ({ slots := Function.update st.slots idx (some blk)
                     w := Function.update st.w dest (st.w dest + 1)
                     rEnd := st.rEnd
                     swapBuf := st.slots idx } : BlockPermState α k b numBlocks).allBlocks =
          st.allBlocks := by
        unfold BlockPermState.allBlocks
        dsimp only
        rw [hbuf]
        exact filterMap_map_update_add st.slots idx (some blk)
      refine ⟨?_, hall, ?_⟩
      · refine ⟨?_, hinv.r_bounds, ?_, ?_, ?_, ?_⟩
        · intro i
          dsimp only
          by_cases hid : i = dest
          · subst hid; simp only [Function.update_self]; omega
          · rw [Function.update_of_ne hid]; exact hinv.w_bounds i
        · intro i q hq1 hq2
          dsimp only at hq2 ⊢
          by_cases hid : i = dest
          · subst hid
            simp only [Function.update_self] at hq2
            by_cases hq : q = idx
            · subst hq; exact ⟨blk, by simp, rfl⟩
            · rw [Function.update_of_ne hq]
              have hqlt : q.1 < st.w dest := by
                have hne : q.1 ≠ st.w dest := fun h ↦ hq (Fin.ext h)
                omega
              exact hinv.correct_prefix dest q hq1 hqlt
          · rw [Function.update_of_ne hid] at hq2
            have hqne : q ≠ idx := by
              intro heq; subst heq
              exact bucket_disjoint_of_ne L hid hq1
                (lt_of_lt_of_le hq2 (hinv.w_bounds i).2) hw_ge hw_lt_d
            rw [Function.update_of_ne hqne]
            exact hinv.correct_prefix i q hq1 hq2
        · intro i q hq1 hq2
          dsimp only at hq1 hq2 ⊢
          by_cases hid : i = dest
          · subst hid
            simp only [Function.update_self] at hq1
            have hqne : q ≠ idx := by
              intro heq; subst heq; dsimp [idx] at hq1; omega
            rw [Function.update_of_ne hqne]
            exact hinv.unprocessed_mid dest q (by omega) hq2
          · rw [Function.update_of_ne hid] at hq1
            have hqne : q ≠ idx := by
              intro heq; subst heq
              exact bucket_disjoint_of_ne L hid ((hinv.w_bounds i).1.trans hq1)
                (lt_of_lt_of_le hq2 (hinv.r_bounds i).2) hw_ge hw_lt_d
            rw [Function.update_of_ne hqne]
            exact hinv.unprocessed_mid i q hq1 hq2
        · intro i q hq1 hq2
          dsimp only at hq1 ⊢
          by_cases hid : i = dest
          · subst hid
            simp only [Function.update_self] at hq1
            have hqne : q ≠ idx := by
              intro heq; subst heq; dsimp [idx] at hq1; omega
            rw [Function.update_of_ne hqne]
            exact hinv.empty_suffix dest q (by omega) hq2
          · rw [Function.update_of_ne hid] at hq1
            have hqne : q ≠ idx := by
              intro heq; subst heq
              exact bucket_disjoint_of_ne L hid
                ((hinv.w_bounds i).1.trans (le_trans (le_max_left _ _) hq1))
                hq2 hw_ge hw_lt_d
            rw [Function.update_of_ne hqne]
            exact hinv.empty_suffix i q hq1 hq2
        · intro i
          exact hall ▸ hinv.capacity i
      · unfold BlockPermState.measure
        dsimp only
        rw [hbuf]
        simp only [Option.isSome_some, ↓reduceIte]
        have hsum_drop :
            ∑ i : Fin k, (st.rEnd i - Function.update st.w dest (st.w dest + 1) i) + 1 =
            ∑ i : Fin k, (st.rEnd i - st.w i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ dest),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ dest)]
          have her : ∑ i ∈ Finset.univ.erase dest,
              (st.rEnd i - Function.update st.w dest (st.w dest + 1) i) =
              ∑ i ∈ Finset.univ.erase dest, (st.rEnd i - st.w i) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [Function.update_of_ne (Finset.mem_erase.1 hi).1]
          rw [her, Function.update_self]
          omega
        cases (st.slots idx).isSome
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]; omega
    · -- Case 2: write into empty slot `w[dest]`
      have hwr' : st.rEnd dest ≤ st.w dest := le_of_not_gt hwr
      have hst'_eq : st' = { slots := Function.update st.slots idx (some blk)
                             w := Function.update st.w dest (st.w dest + 1)
                             rEnd := st.rEnd
                             swapBuf := none } := by
        injection hstep with h
        exact h.symm
      subst hst'_eq
      have hempty : st.slots idx = none :=
        hinv.empty_suffix dest idx (by dsimp [idx]; omega) hw_lt_d
      have hall : ({ slots := Function.update st.slots idx (some blk)
                     w := Function.update st.w dest (st.w dest + 1)
                     rEnd := st.rEnd
                     swapBuf := none } : BlockPermState α k b numBlocks).allBlocks =
          st.allBlocks := by
        unfold BlockPermState.allBlocks
        dsimp only
        rw [hbuf, Option.toList_none, Multiset.coe_nil, add_zero]
        have hupd := filterMap_map_update_add st.slots idx (some blk)
        rw [hempty, Option.toList_none, Multiset.coe_nil, add_zero] at hupd
        exact hupd
      refine ⟨?_, hall, ?_⟩
      · refine ⟨?_, hinv.r_bounds, ?_, ?_, ?_, ?_⟩
        · intro i
          dsimp only
          by_cases hid : i = dest
          · subst hid; simp only [Function.update_self]; omega
          · rw [Function.update_of_ne hid]; exact hinv.w_bounds i
        · intro i q hq1 hq2
          dsimp only at hq2 ⊢
          by_cases hid : i = dest
          · subst hid
            simp only [Function.update_self] at hq2
            by_cases hq : q = idx
            · subst hq; exact ⟨blk, by simp, rfl⟩
            · rw [Function.update_of_ne hq]
              have hqlt : q.1 < st.w dest := by
                have hne : q.1 ≠ st.w dest := fun h ↦ hq (Fin.ext h)
                omega
              exact hinv.correct_prefix dest q hq1 hqlt
          · rw [Function.update_of_ne hid] at hq2
            have hqne : q ≠ idx := by
              intro heq; subst heq
              exact bucket_disjoint_of_ne L hid hq1
                (lt_of_lt_of_le hq2 (hinv.w_bounds i).2) hw_ge hw_lt_d
            rw [Function.update_of_ne hqne]
            exact hinv.correct_prefix i q hq1 hq2
        · intro i q hq1 hq2
          dsimp only at hq1 hq2 ⊢
          by_cases hid : i = dest
          · subst hid
            simp only [Function.update_self] at hq1
            omega
          · rw [Function.update_of_ne hid] at hq1
            have hqne : q ≠ idx := by
              intro heq; subst heq
              exact bucket_disjoint_of_ne L hid ((hinv.w_bounds i).1.trans hq1)
                (lt_of_lt_of_le hq2 (hinv.r_bounds i).2) hw_ge hw_lt_d
            rw [Function.update_of_ne hqne]
            exact hinv.unprocessed_mid i q hq1 hq2
        · intro i q hq1 hq2
          dsimp only at hq1 ⊢
          by_cases hid : i = dest
          · subst hid
            simp only [Function.update_self] at hq1
            have hqne : q ≠ idx := by
              intro heq; subst heq; dsimp [idx] at hq1; omega
            rw [Function.update_of_ne hqne]
            exact hinv.empty_suffix dest q (by omega) hq2
          · rw [Function.update_of_ne hid] at hq1
            have hqne : q ≠ idx := by
              intro heq; subst heq
              exact bucket_disjoint_of_ne L hid
                ((hinv.w_bounds i).1.trans (le_trans (le_max_left _ _) hq1))
                hq2 hw_ge hw_lt_d
            rw [Function.update_of_ne hqne]
            exact hinv.empty_suffix i q hq1 hq2
        · intro i
          exact hall ▸ hinv.capacity i
      · unfold BlockPermState.measure
        dsimp only
        rw [hbuf]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero, Option.isSome_some]
        have hsum_eq : ∑ i : Fin k, (st.rEnd i - Function.update st.w dest (st.w dest + 1) i) =
            ∑ i : Fin k, (st.rEnd i - st.w i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hid : i = dest
          · subst hid; simp only [Function.update_self]; omega
          · rw [Function.update_of_ne hid]
        omega

/-- If `blockPermStep` returns `none`, then `swapBuf = none` and no unprocessed blocks remain
(`∀ i, rEnd i ≤ w i`). -/
theorem blockPermStep_none_spec {α : Type*} {k b numBlocks : ℕ} (L : BucketLayout k numBlocks)
    {st : BlockPermState α k b numBlocks} (hinv : BlockPermInv L st)
    (hnone : blockPermStep L st hinv = none) :
    st.swapBuf = none ∧ ∀ i : Fin k, st.rEnd i ≤ st.w i := by
  classical
  unfold blockPermStep at hnone
  split at hnone
  · rename_i hbuf
    dsimp only at hnone
    by_cases hex : ∃ p : Fin k, st.w p < st.rEnd p
    · simp only [hex, ↓reduceDIte] at hnone
      cases hnone
    · refine ⟨hbuf, fun i ↦ ?_⟩
      by_contra hlt
      exact hex ⟨i, lt_of_not_ge hlt⟩
  · rename_i blk _
    dsimp only at hnone
    by_cases hwr : st.w blk.bucket < st.rEnd blk.bucket
    · simp only [hwr, ↓reduceIte] at hnone
      cases hnone
    · simp only [hwr, ↓reduceIte] at hnone
      cases hnone

/-- Run the block permutation state machine to completion by well-founded recursion on
`BlockPermState.measure`. -/
noncomputable def blockPermRun {α : Type*} {k b numBlocks : ℕ} (L : BucketLayout k numBlocks)
    (st : BlockPermState α k b numBlocks) (hinv : BlockPermInv L st) :
    { fin : BlockPermState α k b numBlocks //
        BlockPermInv L fin ∧ fin.allBlocks = st.allBlocks ∧
        fin.swapBuf = none ∧ ∀ i : Fin k, fin.rEnd i ≤ fin.w i } :=
  match hstep : blockPermStep L st hinv with
  | none =>
    have ⟨hbuf, hdone⟩ := blockPermStep_none_spec L hinv hstep
    ⟨st, hinv, rfl, hbuf, hdone⟩
  | some st' =>
    have hspec := blockPermStep_spec L hinv hstep
    let res := blockPermRun L st' hspec.1
    ⟨res.1, res.2.1, res.2.2.1.trans hspec.2.1, res.2.2.2⟩
termination_by st.measure
decreasing_by exact hspec.2.2

/-- **Global Block Permutation Correctness (`main.tex:333-400`)**:
Upon termination of `blockPermRun`:
1. `swapBuf` is empty and all blocks live in `slots`.
2. For every bucket `i`, every slot in `[d_i, w_i)` holds a full block belonging to bucket `i`,
   and every slot in `[w_i, d_{i+1})` is empty (`none`).
3. The exact multiset of full blocks equals the initial multiset. -/
theorem blockPermRun_correct {α : Type*} {k b numBlocks : ℕ} (L : BucketLayout k numBlocks)
    (st : BlockPermState α k b numBlocks) (hinv : BlockPermInv L st) :
    let fin := (blockPermRun L st hinv).1
    fin.swapBuf = none ∧
    fin.allBlocks = st.allBlocks ∧
    (∀ (i : Fin k) (p : Fin numBlocks),
      L.d i.1 ≤ p.1 → p.1 < fin.w i → ∃ blk, fin.slots p = some blk ∧ blk.bucket = i) ∧
    (∀ (i : Fin k) (p : Fin numBlocks),
      fin.w i ≤ p.1 → p.1 < L.d (i.1 + 1) → fin.slots p = none) := by
  have hres := (blockPermRun L st hinv).2
  set fin := (blockPermRun L st hinv).1
  refine ⟨hres.2.2.1, hres.2.1, hres.1.correct_prefix, ?_⟩
  intro i p hp1 hp2
  have hdone := hres.2.2.2 i
  exact hres.1.empty_suffix i p (by omega) hp2

/-! ### Section 4.3: Cleanup Slot Conservation and End-to-End Partitioning Correctness -/

/-- Number of elements of bucket `i` already in place inside `[P_i, P_{i+1})` after block
permutation, given prefix start `P_i`, count `c_i`, block size `b`, and full-block count `m_i`
(`main.tex:405-419`). -/
@[expose] def cleanupInPlace (P c b m : ℕ) : ℕ :=
  let d₀ := ceilDiv P b
  let d₁ := ceilDiv (P + c) b
  if d₀ + m = d₁ ∧ d₀ < d₁ then m * b - (d₁ * b - (P + c)) else m * b

/-- Number of elements of bucket `i` that spilled past `P_{i+1}` into the head of bucket `i + 1`
(or into the overflow block) because `w_i = d_{i+1}` (`main.tex:414-416`). -/
@[expose] def cleanupSpilled (P c b m : ℕ) : ℕ :=
  let d₀ := ceilDiv P b
  let d₁ := ceilDiv (P + c) b
  if d₀ + m = d₁ ∧ d₀ < d₁ then d₁ * b - (P + c) else 0

/-- **Cleanup Slot Conservation Theorem (`main.tex:413-420`)**:
For every bucket with start `P`, element count `c`, positive block size `b`, and full-block count
`m` (`m * b ≤ c`), the number of empty array entries inside `[P, P + c)` equals the exact number
of misplaced elements of that bucket (spilled elements from the head of the next bucket / overflow
block plus the `c - m * b` leftover elements from all threads' local buffers). Moreover:
* When `w = d₀ + m = d₁` and `d₀ < d₁`, the empty entries are exactly the head `d₀ * b - P`.
* When `w = d₀ + m < d₁`, the empty entries are exactly the head `d₀ * b - P` plus the empty
  suffix `(P + c) - w * b`. -/
theorem cleanup_slot_conservation {P c b m : ℕ} (hb : 0 < b) (hm : m * b ≤ c) :
    let d₀ := ceilDiv P b
    let d₁ := ceilDiv (P + c) b
    let w := d₀ + m
    let emptySlots := c - cleanupInPlace P c b m
    let misplaced := cleanupSpilled P c b m + (c - m * b)
    emptySlots = misplaced ∧
    (w = d₁ ∧ d₀ < d₁ → emptySlots = d₀ * b - P) ∧
    (w < d₁ → emptySlots = (d₀ * b - P) + (P + c - w * b)) := by
  dsimp only
  set d₀ := ceilDiv P b
  set d₁ := ceilDiv (P + c) b
  have hd₀_ge : P ≤ d₀ * b := le_ceilDiv_mul hb
  have hd₁_ge : P + c ≤ d₁ * b := le_ceilDiv_mul hb
  have hd_span : m ≤ d₁ - d₀ := by
    have hmul : P + m * b ≤ P + c := Nat.add_le_add_left hm P
    have hmono : ceilDiv (P + m * b) b ≤ d₁ := ceilDiv_mono_left hmul
    rw [ceilDiv_add_mul_right hb] at hmono
    omega
  have hd₁_lt : d₀ < d₁ → (d₁ - 1) * b < P + c := by
    intro hlt
    have hpos : 0 < P + c := by
      by_contra h0
      have hpc0 : P + c = 0 := by omega
      have : d₁ = 0 := by simp [d₁, hpc0]
      omega
    have hlt_b : d₁ * b < P + c + b := ceilDiv_mul_lt hpos hb
    have hsub : (d₁ - 1) * b + b = d₁ * b := by
      rw [Nat.sub_mul, Nat.one_mul]
      have h1 : 1 * b ≤ d₁ * b := Nat.mul_le_mul_right b (by omega)
      omega
    omega
  unfold cleanupInPlace cleanupSpilled
  change (c - if d₀ + m = d₁ ∧ d₀ < d₁ then m * b - (d₁ * b - (P + c)) else m * b) =
      (if d₀ + m = d₁ ∧ d₀ < d₁ then d₁ * b - (P + c) else 0) + (c - m * b) ∧
    (d₀ + m = d₁ ∧ d₀ < d₁ →
      c - (if d₀ + m = d₁ ∧ d₀ < d₁ then m * b - (d₁ * b - (P + c)) else m * b) = d₀ * b - P) ∧
    (d₀ + m < d₁ →
      c - (if d₀ + m = d₁ ∧ d₀ < d₁ then m * b - (d₁ * b - (P + c)) else m * b) =
        (d₀ * b - P) + (P + c - (d₀ + m) * b))
  by_cases hfull : d₀ + m = d₁ ∧ d₀ < d₁
  · have hite1 : (if d₀ + m = d₁ ∧ d₀ < d₁ then m * b - (d₁ * b - (P + c)) else m * b) =
        m * b - (d₁ * b - (P + c)) := by simp [hfull]
    have hite2 : (if d₀ + m = d₁ ∧ d₀ < d₁ then d₁ * b - (P + c) else 0) =
        d₁ * b - (P + c) := by simp [hfull]
    rw [hite1, hite2]
    have hspill_le : d₁ * b - (P + c) ≤ m * b := by
      have hlt' := hd₁_lt hfull.2
      have h1 : d₁ * b - (P + c) < b := by
        have hsub : (d₁ - 1) * b + b = d₁ * b := by
          rw [Nat.sub_mul, Nat.one_mul]
          have : 1 * b ≤ d₁ * b := Nat.mul_le_mul_right b (by omega)
          omega
        omega
      have hm1 : 1 ≤ m := by omega
      have hb_le : b ≤ m * b := by
        calc
          b = 1 * b := (Nat.one_mul b).symm
          _ ≤ m * b := Nat.mul_le_mul_right b hm1
      omega
    have hdm : d₀ * b + m * b = d₁ * b := by
      rw [← Nat.add_mul, hfull.1]
    refine ⟨by omega, fun _ ↦ by omega, fun hlt ↦ by omega⟩
  · have hite1 : (if d₀ + m = d₁ ∧ d₀ < d₁ then m * b - (d₁ * b - (P + c)) else m * b) =
        m * b := by simp [hfull]
    have hite2 : (if d₀ + m = d₁ ∧ d₀ < d₁ then d₁ * b - (P + c) else 0) =
        0 := by simp [hfull]
    rw [hite1, hite2, zero_add]
    refine ⟨rfl, fun h ↦ (hfull h).elim, fun hlt ↦ ?_⟩
    have hw_le : (d₀ + m) * b ≤ P + c := by
      have hd₁_gt : d₀ < d₁ := by omega
      have hlt' := hd₁_lt hd₁_gt
      have hle_pred : d₀ + m ≤ d₁ - 1 := by omega
      exact (Nat.mul_le_mul_right b hle_pred).trans (le_of_lt hlt')
    rw [Nat.add_mul] at hw_le ⊢
    omega

/-- Specification-level IPS$^4$o partitioning assembly: given input `A : List α` and classifier
`cls : α → Fin k`, concatenates the `k` classified bucket slices in order `0, 1, ..., k - 1`.
This is a specification-level bucket-filter assembly matching the Section 4.3 postcondition
(`main.tex:420`) rather than an operational composition of `localClassifyRun`,
`compactBucketSlots`, `blockPermRun`, and cleanup. -/
@[expose] def ips4oPartition {α : Type*} {k : ℕ} (cls : α → Fin k) (A : List α) : List α :=
  (List.finRange k).flatMap (fun i ↦ A.filter (fun x ↦ cls x == i))

/-- Bucket slice `i` in `ips4oPartition cls A` has exact length equal to the count of elements in
`A` classifying to `i`. -/
@[expose] def bucketCount {α : Type*} {k : ℕ} (cls : α → Fin k) (A : List α) (i : Fin k) : ℕ :=
  A.countP (fun x ↦ cls x == i)

private theorem flatMap_filter_perm {α : Type*} {k : ℕ} (cls : α → Fin k) (A : List α) :
    ((List.finRange k).flatMap (fun i ↦ A.filter (fun x ↦ cls x == i))).Perm A := by
  classical
  rw [List.perm_iff_count]
  intro a
  have hcnt : ∀ (L : List (Fin k)), L.Nodup →
      (L.flatMap (fun i ↦ A.filter (fun x ↦ cls x == i))).count a =
        if cls a ∈ L then A.count a else 0 := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons j tl ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.count_append, ih hnd.2]
      by_cases hca : cls a = j
      · have hnot : cls a ∉ tl := fun h ↦ hnd.1 (hca ▸ h)
        have hfilt : (A.filter (fun x ↦ cls x == j)).count a = A.count a := by
          rw [List.count_filter]
          simp [hca]
        have hmem : cls a ∈ j :: tl := List.mem_cons.2 (Or.inl hca)
        simp [hfilt, hnot, hmem]
      · have hfilt : (A.filter (fun x ↦ cls x == j)).count a = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          have := (List.mem_filter.1 hmem).2
          simp [hca] at this
        simp [hfilt, hca]
  rw [hcnt (List.finRange k) (List.nodup_finRange k)]
  simp [List.mem_finRange]

/-- **End-to-End IPS$^4$o Partitioning Correctness (`main.tex:420`)**:
`ips4oPartition cls A` is a permutation of `A` whose elements are grouped contiguously by bucket
`0, 1, ..., k - 1` at exact prefix boundaries `bucketPrefix (bucketCount cls A) i`:
1. `(ips4oPartition cls A).Perm A`.
2. For every index `idx < (ips4oPartition cls A).length` and every bucket `i : Fin k`, if
   `bucketPrefix (bucketCount cls A) i.1 ≤ idx < bucketPrefix (bucketCount cls A) (i.1 + 1)`,
   then `cls ((ips4oPartition cls A)[idx]) = i`. -/
theorem ips4oPartition_correct {α : Type*} {k : ℕ} (cls : α → Fin k) (A : List α) :
    (ips4oPartition cls A).Perm A ∧
    ∀ (i : Fin k) (idx : ℕ) (hidx : idx < (ips4oPartition cls A).length),
      bucketPrefix (bucketCount cls A) i.1 ≤ idx →
      idx < bucketPrefix (bucketCount cls A) (i.1 + 1) →
      cls ((ips4oPartition cls A)[idx]'hidx) = i := by
  refine ⟨flatMap_filter_perm cls A, ?_⟩
  intro i idx hidx hlo hhi
  have hsplit : List.finRange k =
      (List.finRange k).take i.1 ++ [i] ++ (List.finRange k).drop (i.1 + 1) := by
    have hlt : i.1 < (List.finRange k).length := by simp [i.2]
    have hget : (List.finRange k)[i.1]'hlt = i := by simp
    conv_lhs => rw [← List.take_append_drop i.1 (List.finRange k)]
    rw [List.drop_eq_getElem_cons hlt, hget]
    simp [List.append_assoc]
  set f : Fin k → List α := fun j ↦ A.filter (fun x ↦ cls x == j)
  have hlen_f : ∀ j : Fin k, (f j).length = bucketCount cls A j := fun j ↦
    List.countP_eq_length_filter.symm
  have hlen_take : (((List.finRange k).take i.1).flatMap f).length =
      bucketPrefix (bucketCount cls A) i.1 := by
    have haux : ∀ (m : ℕ), m ≤ k →
        (((List.finRange k).take m).flatMap f).length = bucketPrefix (bucketCount cls A) m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hlt : m < (List.finRange k).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.length_append,
          ih (by omega)]
        simp only [List.getElem_finRange, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hlen_f]
        exact (bucketPrefix_succ (bucketCount cls A) ⟨m, by omega⟩).symm
    exact haux i.1 (le_of_lt i.2)
  have hlen_i : (f i).length = bucketCount cls A i := hlen_f i
  have hpart : ips4oPartition cls A =
      ((List.finRange k).take i.1).flatMap f ++
        (f i ++ ((List.finRange k).drop (i.1 + 1)).flatMap f) := by
    unfold ips4oPartition
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
    rfl
  have hge_pre : (((List.finRange k).take i.1).flatMap f).length ≤ idx := by omega
  have hlt_cur : idx - (((List.finRange k).take i.1).flatMap f).length < (f i).length := by
    have hsuc := bucketPrefix_succ (bucketCount cls A) i
    omega
  have hlt_app : idx < (((List.finRange k).take i.1).flatMap f ++
      (f i ++ ((List.finRange k).drop (i.1 + 1)).flatMap f)).length := hpart ▸ hidx
  have hmem : (ips4oPartition cls A)[idx]'hidx ∈ f i := by
    have h1 : (ips4oPartition cls A)[idx]'hidx =
        (f i ++ ((List.finRange k).drop (i.1 + 1)).flatMap f)[idx -
          (((List.finRange k).take i.1).flatMap f).length]'(by
          rw [List.length_append] at hlt_app
          omega) := by
      have heq := List.getElem_append_right (as := ((List.finRange k).take i.1).flatMap f)
        (bs := f i ++ ((List.finRange k).drop (i.1 + 1)).flatMap f) (i := idx) hge_pre
        (h₂ := hlt_app)
      simpa [hpart] using heq
    rw [h1, List.getElem_append_left hlt_cur]
    exact List.getElem_mem hlt_cur
  have hfilt := (List.mem_filter.1 hmem).2
  simpa using hfilt

/-- **Inter-Bucket Ordering of IPS$^4$o Partitioning (`main.tex:241-242`, `main.tex:436-440`)**:
When `ips4oPartition` is driven by `classifyWithEq s` with strictly increasing (deduplicated)
splitters `s`, any element in an earlier bucket slice `i₁` is strictly smaller than any element in
a later bucket slice `i₂` (`i₁ < i₂`). -/
theorem ips4oPartition_ordered {α : Type*} [LinearOrder α] {h : ℕ}
    {s : Fin (2 ^ h - 1) → α} (hs : StrictMono s) (A : List α)
    {i₁ i₂ : Fin (2 * 2 ^ h - 1)} (hi : i₁ < i₂)
    {idx₁ idx₂ : ℕ} (hidx₁ : idx₁ < (ips4oPartition (classifyWithEq s) A).length)
    (hidx₂ : idx₂ < (ips4oPartition (classifyWithEq s) A).length)
    (hlo₁ : bucketPrefix (bucketCount (classifyWithEq s) A) i₁.1 ≤ idx₁)
    (hhi₁ : idx₁ < bucketPrefix (bucketCount (classifyWithEq s) A) (i₁.1 + 1))
    (hlo₂ : bucketPrefix (bucketCount (classifyWithEq s) A) i₂.1 ≤ idx₂)
    (hhi₂ : idx₂ < bucketPrefix (bucketCount (classifyWithEq s) A) (i₂.1 + 1)) :
    (ips4oPartition (classifyWithEq s) A)[idx₁]'hidx₁ <
      (ips4oPartition (classifyWithEq s) A)[idx₂]'hidx₂ := by
  have hspec := (ips4oPartition_correct (classifyWithEq s) A).2
  have hc₁ := hspec i₁ idx₁ hidx₁ hlo₁ hhi₁
  have hc₂ := hspec i₂ idx₂ hidx₂ hlo₂ hhi₂
  apply classifyWithEq_strict_of_strictMono hs
  rw [hc₁, hc₂]
  exact hi

end Papers.arxiv_1705_02257
