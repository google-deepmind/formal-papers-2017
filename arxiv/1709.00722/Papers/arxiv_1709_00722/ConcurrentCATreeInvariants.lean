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

public import Papers.arxiv_1709_00722.ConcurrentCATree

/-!
# Structural, Sequence-Lock, and Logical-Map Invariants of the Concurrent CA Tree

Proves the fundamental transition invariants of the concurrent contention adapting search tree
`caTreeLTS` defined in `ConcurrentCATree.lean`:

## Main results

* `Papers.arxiv_1709_00722.CATreeState.wellFormed_init`: `caTreeInit` satisfies `WellFormed`.
* `Papers.arxiv_1709_00722.CATreeStep.wellFormed`: every transition of `caTreeLTS` preserves
  `WellFormed`, including high-contention `split`, general binary-tree low-contention `join`,
  concurrent updates, optimistic scans, and read-mode lock fallbacks.
* `Papers.arxiv_1709_00722.CATreeStep.nextId_le`: base-node ID allocation is monotonic.
* `Papers.arxiv_1709_00722.CATreeStep.nodeCell_protectedStep`: every already-allocated base
  node evolves strictly via `SeqLock.ProtectedStep`, bridging `caTreeLTS` directly to
  `seqlock_no_writer_between` and `readLock_held_data_stable`.
* `Papers.arxiv_1709_00722.CATreeStep.logicalMap_eq_of_not_updCommit`: every step other than
  `updCommit` (including `split`, `join`, locks, optimistic scans/validations, and post-critical-
  section local traversals) preserves `logicalMap` identically.
* `Papers.arxiv_1709_00722.CATreeStep.logicalMap_updCommit`: `updCommit` updates `logicalMap`
  by the exact sequential `orderedSetStep` and produces its exact sequential response.
-/

public section

namespace Papers.arxiv_1709_00722

open Cslib Cslib.Distributed.ConcurrentObjects

/-! ### Initial state and `WellFormed` preservation -/

/-- The initial single-node CA tree satisfies `CATreeState.WellFormed`. -/
theorem CATreeState.wellFormed_init {P K V S : Type*} [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) :
    (caTreeInit imm (P := P)).WellFormed imm where
  tree_wo := by
    rw [caTreeInit_tree]
    exact RoutingTree.wellOrdered_base 0 KeyInterval.wellFormed_univ
  tree_nodup := by simp
  alloc_lt := fun id h ↦ by
    rw [caTreeInit_nodes] at h
    split_ifs at h with h0
    · subst h0; simp
    · simp at h
  lock_wf := fun id nd h ↦ by
    rw [caTreeInit_nodes] at h
    split_ifs at h with h0
    · injection h with hnd; subst hnd
      exact SeqLockState.wellFormed_init _
  valid_iff_mem := fun id nd h ↦ by
    rw [caTreeInit_nodes] at h
    split_ifs at h with h0
    · subst h0
      injection h with hnd; subst hnd
      simp
  mem_imp_valid := fun id I hm ↦ by
    simp only [caTreeInit_tree, RoutingTree.baseIntervals_base, List.mem_singleton,
      Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    let nd₀ : BaseNode P K V S :=
      { ref := imm.empty, interval := KeyInterval.univ, valid := true,
        lock := SeqLockState.init (LockOwner P), stats := 0 }
    exact ⟨nd₀, by simp [caTreeInit_nodes, nd₀], rfl, rfl⟩
  items_in_interval := RoutingTree.allItemsInInterval_iff.mpr fun b J hm k _ ↦ by
    simp only [caTreeInit_tree, RoutingTree.baseIntervals_base, List.mem_singleton,
      Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact KeyInterval.contains_univ k

private theorem wellFormed_of_lock_or_stats_update {P K V S : Type*} [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {st : CATreeState P K V S} (hwf : st.WellFormed imm)
    {b : ℕ} {f : BaseNode P K V S → BaseNode P K V S}
    (href : ∀ nd, (f nd).ref = nd.ref)
    (hval : ∀ nd, (f nd).valid = nd.valid)
    (hint : ∀ nd, (f nd).interval = nd.interval)
    (hlock : ∀ nd, st.nodes b = some nd → (f nd).lock.WellFormed)
    (proc' : P → CAProcState K V S) (maint' : MaintState K)
    (hist' : History P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V)) :
    CATreeState.WellFormed imm
      { st with nodes := st.mapNode b f, proc := proc', maint := maint', history := hist' } where
  tree_wo := hwf.tree_wo
  tree_nodup := hwf.tree_nodup
  alloc_lt := fun id h ↦ by
    apply hwf.alloc_lt id
    dsimp only at h
    rw [CATreeState.mapNode_eq] at h
    split_ifs at h with hid
    · subst hid; simpa using h
    · exact h
  lock_wf := fun id nd h ↦ by
    dsimp only at h
    rw [CATreeState.mapNode_eq] at h
    split_ifs at h with hid
    · subst hid
      cases hnb : st.nodes id with
      | none => simp [hnb] at h
      | some nd₀ =>
        simp only [hnb, Option.map_some, Option.some.injEq] at h
        subst h
        exact hlock nd₀ hnb
    · exact hwf.lock_wf id nd h
  valid_iff_mem := fun id nd h ↦ by
    dsimp only at h
    rw [CATreeState.mapNode_eq] at h
    split_ifs at h with hid
    · subst hid
      cases hnb : st.nodes id with
      | none => simp [hnb] at h
      | some nd₀ =>
        simp only [hnb, Option.map_some, Option.some.injEq] at h
        subst h
        rw [hval, hint]
        exact hwf.valid_iff_mem id nd₀ hnb
    · exact hwf.valid_iff_mem id nd h
  mem_imp_valid := fun id I hm ↦ by
    obtain ⟨nd₀, hnd₀, hv₀, hi₀⟩ := hwf.mem_imp_valid id I hm
    by_cases hid : id = b
    · subst hid
      exact ⟨f nd₀, by simp [CATreeState.mapNode_eq, hnd₀],
        by rw [hval, hv₀], by rw [hint, hi₀]⟩
    · exact ⟨nd₀, by simp [CATreeState.mapNode_eq, hid, hnd₀], hv₀, hi₀⟩
  items_in_interval := RoutingTree.allItemsInInterval_iff.mpr fun id J hm k hk ↦ by
    have hbm : CATreeState.baseMap imm
        { st with nodes := st.mapNode b f, proc := proc', maint := maint', history := hist' } id =
        st.baseMap imm id := by
      rw [CATreeState.baseMap_eq, CATreeState.baseMap_eq]
      dsimp only
      rw [CATreeState.mapNode_eq]
      split_ifs with hid
      · subst hid
        cases st.nodes id with
        | none => rfl
        | some nd₀ => simp [href]
      · rfl
    rw [hbm] at hk
    exact RoutingTree.allItemsInInterval_iff.mp hwf.items_in_interval id J hm k hk

/-- Helper proving `applyRangeStats` preserves `WellFormed`. -/
private theorem wellFormed_applyRangeStats {P K V S : Type*} [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams} {st : CATreeState P K V S}
    (hwf : st.WellFormed imm) (ids : List ℕ) (numBases : ℕ)
    (proc' : P → CAProcState K V S) :
    CATreeState.WellFormed imm
      { st with nodes := st.applyRangeStats params ids numBases, proc := proc' } where
  tree_wo := hwf.tree_wo
  tree_nodup := hwf.tree_nodup
  alloc_lt := fun id h ↦ by
    apply hwf.alloc_lt id
    dsimp only at h
    rw [CATreeState.applyRangeStats_eq] at h
    cases hnd : st.nodes id with
    | none => simp [hnd] at h
    | some _ => simp
  lock_wf := fun id nd h ↦ by
    dsimp only at h
    rw [CATreeState.applyRangeStats_eq] at h
    cases hnd : st.nodes id with
    | none => simp [hnd] at h
    | some nd₀ =>
      simp only [hnd, Option.map_some, Option.some.injEq] at h
      subst h
      split_ifs <;> exact hwf.lock_wf id nd₀ hnd
  valid_iff_mem := fun id nd h ↦ by
    dsimp only at h
    rw [CATreeState.applyRangeStats_eq] at h
    cases hnd : st.nodes id with
    | none => simp [hnd] at h
    | some nd₀ =>
      simp only [hnd, Option.map_some, Option.some.injEq] at h
      subst h
      split_ifs <;> exact hwf.valid_iff_mem id nd₀ hnd
  mem_imp_valid := fun id I hm ↦ by
    obtain ⟨nd₀, hnd₀, hv₀, hi₀⟩ := hwf.mem_imp_valid id I hm
    refine ⟨if id ∈ ids then { nd₀ with stats := updateStatsOnRangeQuery params nd₀.stats numBases }
      else nd₀, by simp [CATreeState.applyRangeStats_eq, hnd₀], ?_, ?_⟩
    · split_ifs <;> exact hv₀
    · split_ifs <;> exact hi₀
  items_in_interval := RoutingTree.allItemsInInterval_iff.mpr fun id J hm k hk ↦ by
    have hbm : CATreeState.baseMap imm
        { st with nodes := st.applyRangeStats params ids numBases, proc := proc' } id =
        st.baseMap imm id := by
      rw [CATreeState.baseMap_eq, CATreeState.baseMap_eq]
      dsimp only
      rw [CATreeState.applyRangeStats_eq]
      cases st.nodes id with
      | none => rfl
      | some nd₀ => split_ifs <;> rfl
    rw [hbm] at hk
    exact RoutingTree.allItemsInInterval_iff.mp hwf.items_in_interval id J hm k hk

/-- Every transition of the concurrent optimized CA tree preserves `WellFormed`. -/
theorem CATreeStep.wellFormed {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams}
    {st st' : CATreeState P K V S} {a : CAAction P K V}
    (hwf : st.WellFormed imm) (hstep : CATreeStep imm params st a st') :
    st'.WellFormed imm := by
  cases hstep with
  | invoke_lookup | invoke_insert | invoke_remove | invoke_range
  | opt_lookup_read_seq | opt_lookup_copy_ref | opt_lookup_validate_ok | opt_lookup_validate_fail
  | lock_lookup_copy_ref | local_lookup_eval
  | opt_range_empty | opt_range_scan_first | opt_range_scan_next | opt_range_finish_scan
  | opt_range_validate_step_ok | opt_range_validate_done | opt_range_validate_fail
  | lock_range_finish_unlock | local_range_eval | respond =>
    exact ⟨hwf.tree_wo, hwf.tree_nodup, hwf.alloc_lt, hwf.lock_wf, hwf.valid_iff_mem,
      hwf.mem_imp_valid, RoutingTree.allItemsInInterval_iff.mpr fun id J hm k hk ↦ by
        rw [CATreeState.baseMap_eq] at hk
        dsimp only at hk
        rw [← CATreeState.baseMap_eq] at hk
        exact RoutingTree.allItemsInInterval_iff.mp hwf.items_in_interval id J hm k hk⟩
  | upd_acquire p u b nd waited _ _ hnd hnow hnor =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.writeAcquire nd.lock (.client p) hnow hnor).wellFormed
        (hwf.lock_wf b nd hnd)
  | upd_retry_invalid p u b nd _ hnd hw _ =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.writeRelease nd.lock (.client p) hw).wellFormed (hwf.lock_wf b nd hnd)
  | upd_commit p u b nd _ hnd _ hval hcon =>
    refine ⟨hwf.tree_wo, hwf.tree_nodup, ?_, ?_, ?_, ?_, ?_⟩
    · intro id h
      apply hwf.alloc_lt id
      dsimp only at h
      rw [CATreeState.mapNode_eq] at h
      split_ifs at h with hid
      · subst id; simpa using h
      · exact h
    · intro id nd' h
      dsimp only at h
      rw [CATreeState.mapNode_eq] at h
      split_ifs at h with hid
      · subst id
        rw [hnd] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        exact hwf.lock_wf b nd hnd
      · exact hwf.lock_wf id nd' h
    · intro id nd' h
      dsimp only at h
      rw [CATreeState.mapNode_eq] at h
      split_ifs at h with hid
      · subst id
        rw [hnd] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        exact hwf.valid_iff_mem b nd hnd
      · exact hwf.valid_iff_mem id nd' h
    · intro id I hm
      obtain ⟨nd₀, hnd₀, hv₀, hi₀⟩ := hwf.mem_imp_valid id I hm
      by_cases hid : id = b
      · subst id
        exact ⟨{ nd₀ with ref := (u.applyImm imm nd₀.ref).1 },
          by simp [CATreeState.mapNode_eq, hnd₀], hv₀, hi₀⟩
      · exact ⟨nd₀, by simp [CATreeState.mapNode_eq, hid, hnd₀], hv₀, hi₀⟩
    · refine RoutingTree.allItemsInInterval_iff.mpr fun id J hm x hx ↦ ?_
      have hitems := RoutingTree.allItemsInInterval_iff.mp hwf.items_in_interval
      by_cases hid : id = b
      · subst id
        have hJeq : J = nd.interval := by
          obtain ⟨nd₀, hnd₀, _, hi₀⟩ := hwf.mem_imp_valid b J hm
          rw [hnd] at hnd₀; injection hnd₀ with h0; subst h0; exact hi₀.symm
        subst hJeq
        rw [CATreeState.baseMap_eq] at hx
        dsimp only at hx
        rw [CATreeState.mapNode_eq] at hx
        simp only [↓reduceIte, hnd, Option.map_some] at hx
        cases u with
        | insert k v =>
          simp only [UpdateKind.applyImm_insert, imm.toMap_insert, OrderedMap.dom_insert,
            Finset.mem_insert] at hx
          rcases hx with rfl | hx_old
          · simpa [UpdateKind.key_insert] using hcon
          · exact hitems b nd.interval hm x (by rwa [CATreeState.baseMap_some imm hnd])
        | remove k =>
          simp only [UpdateKind.applyImm_remove, imm.toMap_remove, OrderedMap.dom_remove,
            Finset.mem_erase] at hx
          exact hitems b nd.interval hm x (by rw [CATreeState.baseMap_some imm hnd]; exact hx.2)
      · rw [CATreeState.baseMap_eq] at hx
        dsimp only at hx
        rw [CATreeState.mapNode_eq] at hx
        simp only [hid, ↓reduceIte] at hx
        rw [← CATreeState.baseMap_eq] at hx
        exact hitems id J hm x hx
  | upd_release p b resp nd _ hnd hw =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.writeRelease nd.lock (.client p) hw).wellFormed (hwf.lock_wf b nd hnd)
  | lock_lookup_acquire p k b nd _ _ hnd hnow =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.readAcquire nd.lock (.client p) hnow).wellFormed (hwf.lock_wf b nd hnd)
  | lock_lookup_retry_invalid p k b nd _ hnd hpos _ =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.readRelease nd.lock (.client p) hpos).wellFormed (hwf.lock_wf b nd hnd)
  | lock_lookup_release p k b refObs nd _ hnd hpos =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.readRelease nd.lock (.client p) hpos).wellFormed (hwf.lock_wf b nd hnd)
  | lock_range_acquire_first p lo hi b nd _ _ _ hnd hnow _ _ =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.readAcquire nd.lock (.client p) hnow).wellFormed (hwf.lock_wf b nd hnd)
  | lock_range_acquire_next p lo hi u locked hne b nd _ _ _ _ _ hnd hnow _ _ =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.readAcquire nd.lock (.client p) hnow).wellFormed (hwf.lock_wf b nd hnd)
  | lock_range_copy_refs p lo hi locked _ _ _ _ _ _ _ =>
    exact wellFormed_applyRangeStats hwf (locked.map Prod.fst) locked.length _
  | lock_range_release_step p lo hi b I rest refs nd _ hnd hpos =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.readRelease nd.lock (.client p) hpos).wellFormed (hwf.lock_wf b nd hnd)
  | split_acquire b nd _ hnd _ hnow hnor =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.writeAcquire nd.lock .maint hnow hnor).wellFormed (hwf.lock_wf b nd hnd)
  | split_commit b s nd _ hnd _ hval hs =>
    have hb_lt : b < st.nextId := hwf.alloc_lt b (by simp [hnd])
    have hb_mem : (b, nd.interval) ∈ st.tree.baseIntervals KeyInterval.univ :=
      (hwf.valid_iff_mem b nd hnd).mp hval
    have hsplit_wo :
        (st.tree.splitBase b st.nextId (st.nextId + 1) s).WellOrdered KeyInterval.univ := by
      refine RoutingTree.wellOrdered_splitBase hwf.tree_wo fun J hJ ↦ ?_
      obtain ⟨nd₀, hnd₀, _, hi₀⟩ := hwf.mem_imp_valid b J hJ
      rw [hnd] at hnd₀; injection hnd₀ with h0; subst h0
      rw [← hi₀]
      exact hs
    have hnodup' : (((st.tree.splitBase b st.nextId (st.nextId + 1) s).baseIntervals
        KeyInterval.univ).map Prod.fst).Nodup := by
      rw [RoutingTree.baseIntervals_splitBase]
      have hfresh : ∀ p ∈ st.tree.baseIntervals KeyInterval.univ,
          p.1 ≠ st.nextId ∧ p.1 ≠ st.nextId + 1 := fun p hp ↦ by
        obtain ⟨ndp, hndp, _, _⟩ := hwf.mem_imp_valid p.1 p.2 hp
        have hlt := hwf.alloc_lt p.1 (by simp [hndp])
        omega
      have haux : ∀ (xs : List (ℕ × KeyInterval K)), (xs.map Prod.fst).Nodup →
          (∀ p ∈ xs, p.1 ≠ st.nextId ∧ p.1 ≠ st.nextId + 1) →
          ((xs.flatMap fun p ↦ if p.1 = b then
            [(st.nextId, p.2.leftHalf s), (st.nextId + 1, p.2.rightHalf s)] else [p]).map
              Prod.fst).Nodup := by
        intro xs hnd_xs hfr
        induction xs with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.nodup_cons] at hnd_xs
          obtain ⟨ha_not, hrest_nd⟩ := hnd_xs
          have ih' := ih hrest_nd fun p hp ↦ hfr p (List.mem_cons_of_mem a hp)
          simp only [List.flatMap_cons, List.map_append]
          by_cases hab : a.1 = b
          · subst hab
            have hrest_no_b : ∀ p ∈ rest, p.1 ≠ a.1 := fun p hp heq ↦
              ha_not (List.mem_map.mpr ⟨p, hp, heq⟩)
            simp only [↓reduceIte, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
              List.nodup_cons]
            have hnot_mem : ∀ x, (x = st.nextId ∨ x = st.nextId + 1) →
                x ∉ (rest.flatMap fun p ↦ if p.1 = a.1 then
                  [(st.nextId, p.2.leftHalf s), (st.nextId + 1, p.2.rightHalf s)] else [p]).map
                    Prod.fst := fun x hx hm ↦ by
              rw [List.mem_map] at hm
              obtain ⟨q, hq, hqx⟩ := hm
              rw [List.mem_flatMap] at hq
              obtain ⟨p, hp, hqp⟩ := hq
              have hne := hrest_no_b p hp
              simp only [hne, ↓reduceIte, List.mem_singleton] at hqp
              subst q
              have hfp := hfr p (List.mem_cons_of_mem a hp)
              rcases hx with rfl | rfl <;> omega
            refine ⟨fun hm ↦ ?_, hnot_mem (st.nextId + 1) (Or.inr rfl), ih'⟩
            rcases List.mem_cons.mp hm with heq | htail
            · omega
            · exact hnot_mem st.nextId (Or.inl rfl) htail
          · simp only [hab, ↓reduceIte, List.map_cons, List.map_nil, List.singleton_append,
              List.nodup_cons]
            refine ⟨fun hm ↦ ?_, ih'⟩
            rw [List.mem_map] at hm
            obtain ⟨q, hq, hqa⟩ := hm
            rw [List.mem_flatMap] at hq
            obtain ⟨p, hp, hqp⟩ := hq
            by_cases hpb : p.1 = b
            · simp only [hpb, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqp
              have hfa := hfr a List.mem_cons_self
              rcases hqp with rfl | rfl <;> simp at hqa <;> omega
            · simp only [hpb, ↓reduceIte, List.mem_singleton] at hqp
              subst q
              exact ha_not (List.mem_map.mpr ⟨p, hp, hqa⟩)
      exact haux (st.tree.baseIntervals KeyInterval.univ) hwf.tree_nodup hfresh
    refine ⟨hsplit_wo, hnodup', ?_, ?_, ?_, ?_, ?_⟩
    · intro id h
      dsimp only at h ⊢
      split_ifs at h with h1 h2 h3
      · omega
      · omega
      · omega
      · have := hwf.alloc_lt id h; omega
    · intro id nd' h
      dsimp only at h
      split_ifs at h with h1 h2 h3
      · injection h with heq; subst heq; exact SeqLockState.wellFormed_init _
      · injection h with heq; subst heq; exact SeqLockState.wellFormed_init _
      · injection h with heq; subst heq; exact hwf.lock_wf b nd hnd
      · exact hwf.lock_wf id nd' h
    · intro id nd' h
      dsimp only at h ⊢
      rw [RoutingTree.baseIntervals_splitBase, List.mem_flatMap]
      split_ifs at h with h1 h2 h3
      · subst h1; injection h with heq; subst heq
        simp only [true_iff]
        exact ⟨(b, nd.interval), hb_mem, by simp⟩
      · subst h2; injection h with heq; subst heq
        simp only [true_iff]
        exact ⟨(b, nd.interval), hb_mem, by simp⟩
      · subst h3; injection h with heq; subst heq
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro p hp hmem
        split_ifs at hmem with hpb
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
          rcases hmem with ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
        · simp only [List.mem_singleton] at hmem
          exact hpb (congrArg Prod.fst hmem).symm
      · constructor
        · intro hv'
          have hmem := (hwf.valid_iff_mem id nd' h).mp hv'
          exact ⟨(id, nd'.interval), hmem, by simp [h3]⟩
        · rintro ⟨p, hp, hmem⟩
          split_ifs at hmem with hpb
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
            rcases hmem with ⟨h0, _⟩ | ⟨h0, _⟩
            · exact False.elim (h1 h0)
            · exact False.elim (h2 h0)
          · simp only [List.mem_singleton] at hmem
            subst hmem
            exact (hwf.valid_iff_mem id nd' h).mpr hp
    · intro id I hm
      dsimp only at hm ⊢
      rw [RoutingTree.baseIntervals_splitBase, List.mem_flatMap] at hm
      obtain ⟨p, hp, hmem⟩ := hm
      by_cases hpb : p.1 = b
      · simp only [hpb, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
        have hp_int : p.2 = nd.interval := by
          obtain ⟨nd₀, hnd₀, _, hi₀⟩ := hwf.mem_imp_valid p.1 p.2 hp
          rw [hpb, hnd] at hnd₀; injection hnd₀ with h0; subst h0; exact hi₀.symm
        rcases hmem with heq | heq
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          let ndL : BaseNode P K V S :=
            { ref := (imm.split s nd.ref).1, interval := nd.interval.leftHalf s,
              valid := true, lock := SeqLockState.init (LockOwner P), stats := 0 }
          exact ⟨ndL, by simp [ndL], rfl, by rw [hp_int]⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          let ndR : BaseNode P K V S :=
            { ref := (imm.split s nd.ref).2, interval := nd.interval.rightHalf s,
              valid := true, lock := SeqLockState.init (LockOwner P), stats := 0 }
          exact ⟨ndR, by simp [ndR], rfl,
            by rw [hp_int]⟩
      · simp only [hpb, ↓reduceIte, List.mem_singleton] at hmem
        obtain ⟨hid_eq, hI_eq⟩ := Prod.mk.inj hmem
        subst hid_eq; subst hI_eq
        obtain ⟨nd₀, hnd₀, hv₀, hi₀⟩ := hwf.mem_imp_valid p.1 p.2 hp
        have hlt := hwf.alloc_lt p.1 (by simp [hnd₀])
        exact ⟨nd₀, by simp [Nat.ne_of_lt hlt, Nat.ne_of_lt (Nat.lt_succ_of_lt hlt), hpb, hnd₀],
          hv₀, hi₀⟩
    · refine RoutingTree.allItemsInInterval_iff.mpr fun id J hm x hx ↦ ?_
      have hitems := RoutingTree.allItemsInInterval_iff.mp hwf.items_in_interval
      dsimp only at hm
      rw [RoutingTree.baseIntervals_splitBase, List.mem_flatMap] at hm
      obtain ⟨p, hp, hmem⟩ := hm
      by_cases hpb : p.1 = b
      · simp only [hpb, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
        have hp_int : p.2 = nd.interval := by
          obtain ⟨nd₀, hnd₀, _, hi₀⟩ := hwf.mem_imp_valid p.1 p.2 hp
          rw [hpb, hnd] at hnd₀; injection hnd₀ with h0; subst h0; exact hi₀.symm
        rcases hmem with heq | heq
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          rw [CATreeState.baseMap_eq] at hx
          dsimp only at hx
          simp only [↓reduceIte, imm.toMap_split_fst, OrderedMap.dom_split_fst,
            Finset.mem_filter] at hx
          have hx_in := hitems b nd.interval hb_mem x
            (by rw [CATreeState.baseMap_some imm hnd]; exact hx.1)
          rw [hp_int]
          exact KeyInterval.contains_leftHalf_of_lt hx_in hx.2
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hne_s : st.nextId + 1 ≠ st.nextId := by omega
          rw [CATreeState.baseMap_eq] at hx
          dsimp only at hx
          simp only [hne_s, ↓reduceIte, imm.toMap_split_snd, OrderedMap.dom_split_snd,
            Finset.mem_filter] at hx
          have hx_in := hitems b nd.interval hb_mem x
            (by rw [CATreeState.baseMap_some imm hnd]; exact hx.1)
          rw [hp_int]
          exact KeyInterval.contains_rightHalf_of_ge hx_in hx.2
      · simp only [hpb, ↓reduceIte, List.mem_singleton] at hmem
        obtain ⟨hid_eq, hJ_eq⟩ := Prod.mk.inj hmem
        subst hid_eq; subst hJ_eq
        obtain ⟨nd₀, hnd₀, _, _⟩ := hwf.mem_imp_valid p.1 p.2 hp
        have hlt := hwf.alloc_lt p.1 (by simp [hnd₀])
        have h1 : p.1 ≠ st.nextId := by omega
        have h2 : p.1 ≠ st.nextId + 1 := by omega
        rw [CATreeState.baseMap_eq] at hx
        dsimp only at hx
        simp only [h1, h2, hpb, ↓reduceIte] at hx
        rw [← CATreeState.baseMap_eq] at hx
        exact hitems p.1 p.2 hp x hx
  | split_release b nd _ hnd hw =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.writeRelease nd.lock .maint hw).wellFormed (hwf.lock_wf b nd hnd)
  | join_acquire_first b₁ nd₁ _ hnd₁ _ hnow₁ hnor₁ =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd₁] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.writeAcquire nd₁.lock .maint hnow₁ hnor₁).wellFormed
        (hwf.lock_wf b₁ nd₁ hnd₁)
  | join_acquire_second b₁ b₂ nd₂ _ _ hnd₂ _ hnow₂ hnor₂ =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd₂] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.writeAcquire nd₂.lock .maint hnow₂ hnor₂).wellFormed
        (hwf.lock_wf b₂ nd₂ hnd₂)
  | join_abort b₁ nd₁ _ hnd₁ hw₁ =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd₁] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.writeRelease nd₁.lock .maint hw₁).wellFormed (hwf.lock_wf b₁ nd₁ hnd₁)
  | join_commit b₁ b₂ nd₁ nd₂ tree' _ hne hnd₁ hnd₂ _ _ hval₁ hval₂ hjoin =>
    obtain ⟨hwo', _, pre, suf, I₁, I₂, s, hI₁_hi, hI₂_lo, ht_eq, ht'_eq⟩ :=
      hjoin.spec hwf.tree_wo
    have hb₁_lt : b₁ < st.nextId := hwf.alloc_lt b₁ (by simp [hnd₁])
    have hb₂_lt : b₂ < st.nextId := hwf.alloc_lt b₂ (by simp [hnd₂])
    have hI₁_eq : I₁ = nd₁.interval := by
      have hm : (b₁, I₁) ∈ st.tree.baseIntervals KeyInterval.univ := by rw [ht_eq]; simp
      obtain ⟨nd₀, hnd₀, _, hi₀⟩ := hwf.mem_imp_valid b₁ I₁ hm
      rw [hnd₁] at hnd₀; injection hnd₀ with h0; subst h0; exact hi₀.symm
    have hI₂_eq : I₂ = nd₂.interval := by
      have hm : (b₂, I₂) ∈ st.tree.baseIntervals KeyInterval.univ := by rw [ht_eq]; simp
      obtain ⟨nd₀, hnd₀, _, hi₀⟩ := hwf.mem_imp_valid b₂ I₂ hm
      rw [hnd₂] at hnd₀; injection hnd₀ with h0; subst h0; exact hi₀.symm
    subst hI₁_eq; subst hI₂_eq
    have hnd_orig := hwf.tree_nodup
    rw [ht_eq, List.map_append, List.map_append, List.map_cons, List.map_cons,
      List.map_nil] at hnd_orig
    have hpre_nd : (pre.map Prod.fst).Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp hnd_orig).1).1
    have hsuf_nd : (suf.map Prod.fst).Nodup := (List.nodup_append.mp hnd_orig).2.1
    have hpre_disj_mid := (List.nodup_append.mp (List.nodup_append.mp hnd_orig).1).2.2
    have hpremid_disj_suf := (List.nodup_append.mp hnd_orig).2.2
    have hpre_ne : ∀ p ∈ pre, p.1 ≠ st.nextId ∧ p.1 ≠ b₁ ∧ p.1 ≠ b₂ := fun p hp ↦ by
      have hm : p ∈ st.tree.baseIntervals KeyInterval.univ := by rw [ht_eq]; simp [hp]
      obtain ⟨ndp, hndp, _, _⟩ := hwf.mem_imp_valid p.1 p.2 hm
      have hlt := hwf.alloc_lt p.1 (by simp [hndp])
      exact ⟨by omega,
        fun h1 ↦ hpre_disj_mid p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) b₁ (by simp) h1,
        fun h2 ↦ hpre_disj_mid p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) b₂ (by simp) h2⟩
    have hsuf_ne : ∀ p ∈ suf, p.1 ≠ st.nextId ∧ p.1 ≠ b₁ ∧ p.1 ≠ b₂ := fun p hp ↦ by
      have hm : p ∈ st.tree.baseIntervals KeyInterval.univ := by rw [ht_eq]; simp [hp]
      obtain ⟨ndp, hndp, _, _⟩ := hwf.mem_imp_valid p.1 p.2 hm
      have hlt := hwf.alloc_lt p.1 (by simp [hndp])
      exact ⟨by omega,
        fun h1 ↦ hpremid_disj_suf b₁ (by simp) p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) h1.symm,
        fun h2 ↦ hpremid_disj_suf b₂ (by simp) p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) h2.symm⟩
    have hnodup' : ((tree'.baseIntervals KeyInterval.univ).map Prod.fst).Nodup := by
      rw [ht'_eq, List.map_append, List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr
        ⟨List.nodup_append.mpr ⟨hpre_nd, by simp, fun x hx y hy ↦ ?_⟩,
         hsuf_nd, fun x hx y hy ↦ ?_⟩
      · simp only [List.mem_singleton] at hy; subst hy
        rw [List.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx
        exact (hpre_ne p hp).1
      · rw [List.mem_map] at hy; obtain ⟨q, hq, rfl⟩ := hy
        rcases List.mem_append.mp hx with hx_pre | hx_new
        · exact hpremid_disj_suf x (List.mem_append_left _ hx_pre) q.1
            (List.mem_map.mpr ⟨q, hq, rfl⟩)
        · simp only [List.mem_singleton] at hx_new; subst hx_new
          exact (hsuf_ne q hq).1.symm
    have hitems := RoutingTree.allItemsInInterval_iff.mp hwf.items_in_interval
    have hsep12 : ∀ a ∈ (imm.toMap nd₁.ref).dom, ∀ b ∈ (imm.toMap nd₂.ref).dom, a < b := by
      intro a ha b hb
      have hm₁ : (b₁, nd₁.interval) ∈ st.tree.baseIntervals KeyInterval.univ :=
        (hwf.valid_iff_mem b₁ nd₁ hnd₁).mp hval₁
      have hm₂ : (b₂, nd₂.interval) ∈ st.tree.baseIntervals KeyInterval.univ :=
        (hwf.valid_iff_mem b₂ nd₂ hnd₂).mp hval₂
      have ha_in := hitems b₁ nd₁.interval hm₁ a (by rwa [CATreeState.baseMap_some imm hnd₁])
      have hb_in := hitems b₂ nd₂.interval hm₂ b (by rwa [CATreeState.baseMap_some imm hnd₂])
      exact KeyInterval.lt_of_precedes
        (KeyInterval.precedes_iff.mpr ⟨s, s, hI₁_hi, hI₂_lo, le_rfl⟩) ha_in hb_in
    refine ⟨hwo', hnodup', ?_, ?_, ?_, ?_, ?_⟩
    · intro id h
      dsimp only at h ⊢
      split_ifs at h with h1 h2 h3
      · omega
      · omega
      · omega
      · have := hwf.alloc_lt id h; omega
    · intro id nd' h
      dsimp only at h
      split_ifs at h with h1 h2 h3
      · injection h with heq; subst heq; exact SeqLockState.wellFormed_init _
      · injection h with heq; subst heq; exact hwf.lock_wf b₁ nd₁ hnd₁
      · injection h with heq; subst heq; exact hwf.lock_wf b₂ nd₂ hnd₂
      · exact hwf.lock_wf id nd' h
    · intro id nd' h
      dsimp only at h ⊢
      rw [ht'_eq]
      split_ifs at h with h1 h2 h3
      · subst h1; injection h with heq; subst heq; simp
      · subst h2; injection h with heq; subst heq
        simp only [Bool.false_eq_true, false_iff, List.mem_append, List.mem_singleton,
          Prod.mk.injEq, not_or]
        refine ⟨⟨fun hm ↦ (hpre_ne _ hm).2.1 rfl, fun ⟨heq, _⟩ ↦ by omega⟩,
          fun hm ↦ (hsuf_ne _ hm).2.1 rfl⟩
      · subst h3; injection h with heq; subst heq
        simp only [Bool.false_eq_true, false_iff, List.mem_append, List.mem_singleton,
          Prod.mk.injEq, not_or]
        refine ⟨⟨fun hm ↦ (hpre_ne _ hm).2.2 rfl, fun ⟨heq, _⟩ ↦ by omega⟩,
          fun hm ↦ (hsuf_ne _ hm).2.2 rfl⟩
      · rw [hwf.valid_iff_mem id nd' h, ht_eq]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          h1, h2, h3, false_and, or_false]
    · intro id I hm
      dsimp only at hm ⊢
      rw [ht'_eq] at hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with (hpre_m | heq) | hsuf_m
      · have hne' := hpre_ne (id, I) hpre_m
        have hm_old : (id, I) ∈ st.tree.baseIntervals KeyInterval.univ := by
          rw [ht_eq]; simp [hpre_m]
        obtain ⟨nd₀, hnd₀, hv₀, hi₀⟩ := hwf.mem_imp_valid id I hm_old
        exact ⟨nd₀, by simp [hne'.1, hne'.2.1, hne'.2.2, hnd₀], hv₀, hi₀⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        let ndNew : BaseNode P K V S :=
          { ref := imm.join nd₁.ref nd₂.ref,
            interval := ⟨nd₁.interval.lo, nd₂.interval.hi⟩,
            valid := true, lock := SeqLockState.init (LockOwner P), stats := 0 }
        exact ⟨ndNew, by simp [ndNew], rfl, rfl⟩
      · have hne' := hsuf_ne (id, I) hsuf_m
        have hm_old : (id, I) ∈ st.tree.baseIntervals KeyInterval.univ := by
          rw [ht_eq]; simp [hsuf_m]
        obtain ⟨nd₀, hnd₀, hv₀, hi₀⟩ := hwf.mem_imp_valid id I hm_old
        exact ⟨nd₀, by simp [hne'.1, hne'.2.1, hne'.2.2, hnd₀], hv₀, hi₀⟩
    · refine RoutingTree.allItemsInInterval_iff.mpr fun id J hm x hx ↦ ?_
      rw [ht'_eq] at hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with (hpre_m | heq) | hsuf_m
      · have hne' := hpre_ne (id, J) hpre_m
        rw [CATreeState.baseMap_eq] at hx
        dsimp only at hx
        simp only [hne'.1, hne'.2.1, hne'.2.2, ↓reduceIte] at hx
        rw [← CATreeState.baseMap_eq] at hx
        exact hitems id J (by rw [ht_eq]; simp [hpre_m]) x hx
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rw [CATreeState.baseMap_eq] at hx
        dsimp only at hx
        simp only [↓reduceIte, imm.toMap_join nd₁.ref nd₂.ref hsep12,
          OrderedMap.dom_union, Finset.mem_union] at hx
        have hwf₁ := KeyInterval.wellFormed_iff.mp
          (RoutingTree.mem_baseIntervals_bounds hwf.tree_wo
            ((hwf.valid_iff_mem b₁ nd₁ hnd₁).mp hval₁)).1
        have hwf₂ := KeyInterval.wellFormed_iff.mp
          (RoutingTree.mem_baseIntervals_bounds hwf.tree_wo
            ((hwf.valid_iff_mem b₂ nd₂ hnd₂).mp hval₂)).1
        rcases hx with hx₁ | hx₂
        · have hc₁ := KeyInterval.contains_iff.mp (hitems b₁ nd₁.interval
            ((hwf.valid_iff_mem b₁ nd₁ hnd₁).mp hval₁) x
            (by rwa [CATreeState.baseMap_some imm hnd₁]))
          exact KeyInterval.contains_iff.mpr
            ⟨hc₁.1, fun u hu ↦ (hc₁.2 s hI₁_hi).trans (hwf₂ s u hI₂_lo hu)⟩
        · have hc₂ := KeyInterval.contains_iff.mp (hitems b₂ nd₂.interval
            ((hwf.valid_iff_mem b₂ nd₂ hnd₂).mp hval₂) x
            (by rwa [CATreeState.baseMap_some imm hnd₂]))
          exact KeyInterval.contains_iff.mpr
            ⟨fun l hl ↦ (hwf₁ l s hl hI₁_hi).le.trans (hc₂.1 s hI₂_lo), hc₂.2⟩
      · have hne' := hsuf_ne (id, J) hsuf_m
        rw [CATreeState.baseMap_eq] at hx
        dsimp only at hx
        simp only [hne'.1, hne'.2.1, hne'.2.2, ↓reduceIte] at hx
        rw [← CATreeState.baseMap_eq] at hx
        exact hitems id J (by rw [ht_eq]; simp [hsuf_m]) x hx
  | join_release_first b₁ b₂ nd₁ _ hnd₁ hw₁ =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd₁] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.writeRelease nd₁.lock .maint hw₁).wellFormed (hwf.lock_wf b₁ nd₁ hnd₁)
  | join_release_second b₂ nd₂ _ hnd₂ hw₂ =>
    apply wellFormed_of_lock_or_stats_update hwf
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · intro nd₀ hnd₀
      rw [hnd₂] at hnd₀; injection hnd₀ with heq; subst heq
      exact (SeqLockStep.writeRelease nd₂.lock .maint hw₂).wellFormed (hwf.lock_wf b₂ nd₂ hnd₂)

/-! ### `SeqLock.ProtectedStep` bridge and `logicalMap` preservation -/

/-- `nextId` is monotonically non-decreasing across every CA tree step. -/
theorem CATreeStep.nextId_le {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams}
    {st st' : CATreeState P K V S} {a : CAAction P K V}
    (hstep : CATreeStep imm params st a st') : st.nextId ≤ st'.nextId := by
  cases hstep <;> dsimp <;> omega

/-- Every already-allocated base node (`id < st.nextId`) evolves strictly by `SeqLock.ProtectedStep`
at every step of the concurrent CA tree — enabling direct application of `seqlock_no_writer_between`
and `readLock_held_data_stable` from `SeqLock.lean`. -/
theorem CATreeStep.nodeCell_protectedStep {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams}
    {st st' : CATreeState P K V S} {a : CAAction P K V}
    (hstep : CATreeStep imm params st a st') {id : ℕ} (hid : id < st.nextId) :
    ProtectedStep (st.nodeCell id) (st'.nodeCell id) := by
  cases hstep with
  | invoke_lookup | invoke_insert | invoke_remove | invoke_range
  | opt_lookup_read_seq | opt_lookup_copy_ref | opt_lookup_validate_ok | opt_lookup_validate_fail
  | lock_lookup_copy_ref | local_lookup_eval
  | opt_range_empty | opt_range_scan_first | opt_range_scan_next | opt_range_finish_scan
  | opt_range_validate_step_ok | opt_range_validate_done | opt_range_validate_fail
  | lock_range_finish_unlock | local_range_eval | respond =>
    rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
    exact ProtectedStep.stutter _
  | upd_acquire p u b nd waited _ _ hnd hnow hnor =>
    by_cases h : id = b
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.writeAcquire nd.lock (.client p) hnow hnor)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | upd_retry_invalid p u b nd _ hnd hw _ =>
    by_cases h : id = b
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.writeRelease nd.lock (.client p) hw)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | upd_commit p u b nd _ hnd hw _ _ =>
    by_cases h : id = b
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd, Option.map_some]
      exact ProtectedStep.writeData nd.lock (.client p) _ _ hw
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | upd_release p b resp nd _ hnd hw =>
    by_cases h : id = b
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.writeRelease nd.lock (.client p) hw)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | lock_lookup_acquire p k b nd _ _ hnd hnow =>
    by_cases h : id = b
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.readAcquire nd.lock (.client p) hnow)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | lock_lookup_retry_invalid p k b nd _ hnd hpos _ =>
    by_cases h : id = b
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.readRelease nd.lock (.client p) hpos)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | lock_lookup_release p k b refObs nd _ hnd hpos =>
    by_cases h : id = b
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.readRelease nd.lock (.client p) hpos)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | lock_range_acquire_first p lo hi b nd _ _ _ hnd hnow _ _ =>
    by_cases h : id = b
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.readAcquire nd.lock (.client p) hnow)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | lock_range_acquire_next p lo hi u locked hne b nd _ _ _ _ _ hnd hnow _ _ =>
    by_cases h : id = b
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.readAcquire nd.lock (.client p) hnow)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | lock_range_copy_refs p lo hi locked hne refs _ _ _ _ _ =>
    have heq : (CATreeState.nodeCell { st with
        nodes := st.applyRangeStats params (locked.map Prod.fst) locked.length
        proc := Function.update st.proc p (.lockRangeUnlock lo hi locked refs) } id) =
        st.nodeCell id := by
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      rw [CATreeState.applyRangeStats_eq]
      cases st.nodes id with
      | none => rfl
      | some nd => split_ifs <;> rfl
    rw [heq]
    exact ProtectedStep.stutter _
  | lock_range_release_step p lo hi b I rest refs nd _ hnd hpos =>
    by_cases h : id = b
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.readRelease nd.lock (.client p) hpos)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | split_acquire b nd _ hnd _ hnow hnor =>
    by_cases h : id = b
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.writeAcquire nd.lock .maint hnow hnor)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | split_commit b s nd _ hnd hw _ _ =>
    have h1 : id ≠ st.nextId := by omega
    have h2 : id ≠ st.nextId + 1 := by omega
    by_cases hb : id = b
    · subst hb
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [h1, h2, ↓reduceIte, hnd]
      exact ProtectedStep.writeData nd.lock .maint _ _ hw
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [h1, h2, hb, ↓reduceIte]
      exact ProtectedStep.stutter _
  | split_release b nd _ hnd hw =>
    by_cases h : id = b
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.writeRelease nd.lock .maint hw)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | join_acquire_first b₁ nd₁ _ hnd₁ _ hnow₁ hnor₁ =>
    by_cases h : id = b₁
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd₁, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.writeAcquire nd₁.lock .maint hnow₁ hnor₁)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | join_acquire_second b₁ b₂ nd₂ _ _ hnd₂ _ hnow₂ hnor₂ =>
    by_cases h : id = b₂
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd₂, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.writeAcquire nd₂.lock .maint hnow₂ hnor₂)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | join_abort b₁ nd₁ _ hnd₁ hw₁ =>
    by_cases h : id = b₁
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd₁, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.writeRelease nd₁.lock .maint hw₁)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | join_commit b₁ b₂ nd₁ nd₂ tree' _ hne hnd₁ hnd₂ hw₁ hw₂ _ _ _ =>
    have h1 : id ≠ st.nextId := by omega
    by_cases hb₁ : id = b₁
    · subst hb₁
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [h1, ↓reduceIte, hnd₁]
      exact ProtectedStep.writeData nd₁.lock .maint _ _ hw₁
    · by_cases hb₂ : id = b₂
      · subst hb₂
        rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
        dsimp only
        simp only [h1, hb₁, ↓reduceIte, hnd₂]
        exact ProtectedStep.writeData nd₂.lock .maint _ _ hw₂
      · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
        dsimp only
        simp only [h1, hb₁, hb₂, ↓reduceIte]
        exact ProtectedStep.stutter _
  | join_release_first b₁ b₂ nd₁ _ hnd₁ hw₁ =>
    by_cases h : id = b₁
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd₁, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.writeRelease nd₁.lock .maint hw₁)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _
  | join_release_second b₂ nd₂ _ hnd₂ hw₂ =>
    by_cases h : id = b₂
    · subst h
      rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, ↓reduceIte, hnd₂, Option.map_some]
      exact ProtectedStep.lockOp _ (SeqLockStep.writeRelease nd₂.lock .maint hw₂)
    · rw [CATreeState.nodeCell_eq, CATreeState.nodeCell_eq]
      dsimp only
      simp only [CATreeState.mapNode_eq, h, ↓reduceIte]
      exact ProtectedStep.stutter _

/-- Every step other than `updCommit` preserves `logicalMap` identically (including high-contention
`split`, low-contention `join`, lock operations, optimistic scans/validations, and local immutable
traversals). -/
theorem CATreeStep.logicalMap_eq_of_not_updCommit {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {params : ContentionParams}
    {st st' : CATreeState P K V S} {a : CAAction P K V}
    (hwf : st.WellFormed imm) (hstep : CATreeStep imm params st a st')
    (hnot : ∀ p, a ≠ .updCommit p) :
    st'.logicalMap imm = st.logicalMap imm := by
  have hmap_same : ∀ (b : ℕ) (f : BaseNode P K V S → BaseNode P K V S),
      (∀ nd, (f nd).ref = nd.ref) →
      ∀ proc' maint' hist',
        CATreeState.logicalMap imm
          { st with nodes := st.mapNode b f, proc := proc', maint := maint', history := hist' } =
        st.logicalMap imm := fun b f href proc' maint' hist' ↦ by
    rw [CATreeState.logicalMap_eq, CATreeState.logicalMap_eq]
    dsimp only
    congr 1
    funext id
    rw [CATreeState.baseMap_eq, CATreeState.baseMap_eq]
    dsimp only
    rw [CATreeState.mapNode_eq]
    split_ifs with h
    · subst h
      cases st.nodes id with
      | none => rfl
      | some nd => simp [href]
    · rfl
  cases hstep with
  | invoke_lookup | invoke_insert | invoke_remove | invoke_range
  | opt_lookup_read_seq | opt_lookup_copy_ref | opt_lookup_validate_ok | opt_lookup_validate_fail
  | lock_lookup_copy_ref | local_lookup_eval
  | opt_range_empty | opt_range_scan_first | opt_range_scan_next | opt_range_finish_scan
  | opt_range_validate_step_ok | opt_range_validate_done | opt_range_validate_fail
  | lock_range_finish_unlock | local_range_eval | respond =>
    exact CATreeState.logicalMap_of_tree_nodes_eq imm rfl rfl
  | upd_commit p => exact False.elim (hnot p rfl)
  | upd_acquire | upd_retry_invalid | upd_release
  | lock_lookup_acquire | lock_lookup_retry_invalid | lock_lookup_release
  | lock_range_acquire_first | lock_range_acquire_next | lock_range_release_step
  | split_acquire | split_release | join_acquire_first | join_acquire_second
  | join_abort | join_release_first | join_release_second =>
    apply hmap_same
    exact fun _ ↦ rfl
  | lock_range_copy_refs p lo hi locked _ _ _ _ _ _ _ =>
    rw [CATreeState.logicalMap_eq, CATreeState.logicalMap_eq]
    dsimp only
    congr 1
    funext id
    rw [CATreeState.baseMap_eq, CATreeState.baseMap_eq]
    dsimp only
    rw [CATreeState.applyRangeStats_eq]
    cases st.nodes id with
    | none => rfl
    | some nd => split_ifs <;> rfl
  | split_commit b s nd _ hnd _ _ _ =>
    rw [CATreeState.logicalMap_eq, CATreeState.logicalMap_eq]
    dsimp only
    refine RoutingTree.logicalMap_splitBase (b := b) (bL := st.nextId) (bR := st.nextId + 1)
      (s := s) ?_ ?_ ?_
    · rw [CATreeState.baseMap_eq, CATreeState.baseMap_some imm hnd]
      simp [imm.toMap_split_fst]
    · rw [CATreeState.baseMap_eq, CATreeState.baseMap_some imm hnd]
      simp [imm.toMap_split_snd]
    · intro x J hm hxb
      obtain ⟨nd₀, hnd₀, _, _⟩ := hwf.mem_imp_valid x J hm
      have hlt := hwf.alloc_lt x (by simp [hnd₀])
      have h1 : x ≠ st.nextId := by omega
      have h2 : x ≠ st.nextId + 1 := by omega
      rw [CATreeState.baseMap_eq, CATreeState.baseMap_eq]
      dsimp only
      simp [h1, h2, hxb]
  | join_commit b₁ b₂ nd₁ nd₂ tree' _ hne hnd₁ hnd₂ _ _ hval₁ hval₂ hjoin =>
    have hitems := RoutingTree.allItemsInInterval_iff.mp hwf.items_in_interval
    have hsep12 : ∀ a ∈ (imm.toMap nd₁.ref).dom, ∀ b ∈ (imm.toMap nd₂.ref).dom, a < b := by
      obtain ⟨_, _, pre, suf, I₁, I₂, s, hI₁_hi, hI₂_lo, ht_eq, _⟩ := hjoin.spec hwf.tree_wo
      have hI₁ : I₁ = nd₁.interval := by
        obtain ⟨nd₀, hnd₀, _, hi₀⟩ := hwf.mem_imp_valid b₁ I₁ (by rw [ht_eq]; simp)
        rw [hnd₁] at hnd₀; injection hnd₀ with h0; subst h0; exact hi₀.symm
      have hI₂ : I₂ = nd₂.interval := by
        obtain ⟨nd₀, hnd₀, _, hi₀⟩ := hwf.mem_imp_valid b₂ I₂ (by rw [ht_eq]; simp)
        rw [hnd₂] at hnd₀; injection hnd₀ with h0; subst h0; exact hi₀.symm
      intro a ha b hb
      have ha_in := hitems b₁ nd₁.interval
        ((hwf.valid_iff_mem b₁ nd₁ hnd₁).mp hval₁) a (by rwa [CATreeState.baseMap_some imm hnd₁])
      have hb_in := hitems b₂ nd₂.interval
        ((hwf.valid_iff_mem b₂ nd₂ hnd₂).mp hval₂) b (by rwa [CATreeState.baseMap_some imm hnd₂])
      exact KeyInterval.lt_of_precedes
        (KeyInterval.precedes_iff.mpr ⟨s, s, hI₁ ▸ hI₁_hi, hI₂ ▸ hI₂_lo, le_rfl⟩) ha_in hb_in
    rw [CATreeState.logicalMap_eq, CATreeState.logicalMap_eq]
    dsimp only
    refine RoutingTree.logicalMap_joinAdjacent hwf.tree_wo hjoin ?_ ?_ hwf.tree_nodup
    · rw [CATreeState.baseMap_eq, CATreeState.baseMap_some imm hnd₁,
        CATreeState.baseMap_some imm hnd₂]
      simp [imm.toMap_join nd₁.ref nd₂.ref hsep12]
    · intro x J hm hx1 hx2
      obtain ⟨nd₀, hnd₀, _, _⟩ := hwf.mem_imp_valid x J hm
      have hlt := hwf.alloc_lt x (by simp [hnd₀])
      have h1 : x ≠ st.nextId := by omega
      rw [CATreeState.baseMap_eq, CATreeState.baseMap_eq]
      dsimp only
      simp [h1, hx1, hx2]

/-- Effect of `updCommit` on `logicalMap`: applies the exact sequential `orderedSetStep` and
returns the exact sequential response. -/
theorem CATreeStep.logicalMap_updCommit {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {st : CATreeState P K V S} (hwf : st.WellFormed imm)
    {p : P} {u : UpdateKind K V} {b : ℕ} {nd : BaseNode P K V S}
    (hnd : st.nodes b = some nd) (hval : nd.valid = true) (hcon : nd.interval.contains u.key) :
    let st' : CATreeState P K V S :=
      { st with
        nodes := st.mapNode b fun n ↦ { n with ref := (u.applyImm imm n.ref).1 }
        proc := Function.update st.proc p (.updUnlock b (u.applyImm imm nd.ref).2) }
    (orderedSetStep (st.logicalMap imm) u.toOp).1 = st'.logicalMap imm ∧
    (orderedSetStep (st.logicalMap imm) u.toOp).2 = (u.applyImm imm nd.ref).2 := by
  intro st'
  have hb_mem : (b, nd.interval) ∈ st.tree.baseIntervals KeyInterval.univ :=
    (hwf.valid_iff_mem b nd hnd).mp hval
  obtain ⟨J₀, hm₀, hc₀⟩ := RoutingTree.search_spec (t := st.tree) (KeyInterval.contains_univ u.key)
  have huniq := RoutingTree.unique_mem_baseIntervals_of_contains hwf.tree_wo hb_mem hm₀ hcon hc₀
  have hb_eq : b = st.tree.search u.key := huniq.1
  have hlog_lu : (st.logicalMap imm).lookup u.key = imm.lookup u.key nd.ref := by
    rw [CATreeState.logicalMap_eq, RoutingTree.lookup_logicalMap_eq_search hwf.tree_wo
      hwf.items_in_interval, ← hb_eq, CATreeState.baseMap_some imm hnd, imm.lookup_eq]
  have hbm_upd : st'.baseMap imm =
      Function.update (st.baseMap imm) (st.tree.search u.key)
        (imm.toMap (u.applyImm imm nd.ref).1) := by
    funext id
    by_cases hid : id = b
    · subst hid
      rw [CATreeState.baseMap_eq]
      dsimp only [st']
      rw [CATreeState.mapNode_eq]
      simp only [↓reduceIte, hnd, Option.map_some]
      rw [hb_eq, Function.update_self]
    · have hid' : id ≠ st.tree.search u.key := by rwa [← hb_eq]
      rw [CATreeState.baseMap_eq]
      dsimp only [st']
      rw [CATreeState.mapNode_eq]
      simp only [hid, ↓reduceIte]
      rw [← CATreeState.baseMap_eq, Function.update_of_ne hid']
  have hitems := RoutingTree.allItemsInInterval_iff.mp hwf.items_in_interval
  cases u with
  | insert k v =>
    simp only [UpdateKind.key_insert, UpdateKind.applyImm_insert] at hlog_lu hcon hb_eq hbm_upd
    refine ⟨?_, ?_⟩
    · simp only [UpdateKind.toOp_insert, orderedSetStep_insert]
      apply OrderedMap.ext_toFun
      intro x
      change ((st.logicalMap imm).insert k v).lookup x = (st'.logicalMap imm).lookup x
      rw [CATreeState.logicalMap_eq, CATreeState.logicalMap_eq, hbm_upd]
      dsimp only [st']
      have hupd := RoutingTree.logicalMap_update_base hwf.tree_wo hwf.items_in_interval
        (k := k) (m' := imm.toMap (imm.insert k v nd.ref))
        (fun y hy J hJ ↦ by
          have hJ_eq : J = nd.interval := by
            obtain ⟨nd₀, hnd₀, _, hi₀⟩ := hwf.mem_imp_valid (st.tree.search k) J hJ
            rw [← hb_eq, hnd] at hnd₀; injection hnd₀ with h0; subst h0; exact hi₀.symm
          rw [hJ_eq]
          rw [imm.toMap_insert, OrderedMap.dom_insert, Finset.mem_insert] at hy
          rcases hy with rfl | hy_old
          · exact hcon
          · exact hitems b nd.interval hb_mem y (by rwa [CATreeState.baseMap_some imm hnd]))
        (fun y hy ↦ by
          rw [imm.toMap_insert, OrderedMap.lookup_insert_of_ne hy, ← hb_eq,
            CATreeState.baseMap_some imm hnd])
        x
      rw [hupd, imm.toMap_insert, OrderedMap.lookup_insert_self, OrderedMap.lookup_insert]
    · simp only [UpdateKind.toOp_insert, UpdateKind.applyImm_insert, orderedSetStep_insert]
      exact congrArg OrderedSetResp.insertResp hlog_lu
  | remove k =>
    simp only [UpdateKind.key_remove, UpdateKind.applyImm_remove] at hlog_lu hcon hb_eq hbm_upd
    refine ⟨?_, ?_⟩
    · simp only [UpdateKind.toOp_remove, orderedSetStep_remove]
      apply OrderedMap.ext_toFun
      intro x
      change ((st.logicalMap imm).remove k).lookup x = (st'.logicalMap imm).lookup x
      rw [CATreeState.logicalMap_eq, CATreeState.logicalMap_eq, hbm_upd]
      dsimp only [st']
      have hupd := RoutingTree.logicalMap_update_base hwf.tree_wo hwf.items_in_interval
        (k := k) (m' := imm.toMap (imm.remove k nd.ref))
        (fun y hy J hJ ↦ by
          have hJ_eq : J = nd.interval := by
            obtain ⟨nd₀, hnd₀, _, hi₀⟩ := hwf.mem_imp_valid (st.tree.search k) J hJ
            rw [← hb_eq, hnd] at hnd₀; injection hnd₀ with h0; subst h0; exact hi₀.symm
          rw [hJ_eq]
          rw [imm.toMap_remove, OrderedMap.dom_remove, Finset.mem_erase] at hy
          exact hitems b nd.interval hb_mem y
            (by rw [CATreeState.baseMap_some imm hnd]; exact hy.2))
        (fun y hy ↦ by
          rw [imm.toMap_remove, OrderedMap.lookup_remove_of_ne hy, ← hb_eq,
            CATreeState.baseMap_some imm hnd])
        x
      rw [hupd, imm.toMap_remove, OrderedMap.lookup_remove_self, OrderedMap.lookup_remove]
    · simp only [UpdateKind.toOp_remove, UpdateKind.applyImm_remove, orderedSetStep_remove]
      exact congrArg OrderedSetResp.removeResp hlog_lu

end Papers.arxiv_1709_00722
