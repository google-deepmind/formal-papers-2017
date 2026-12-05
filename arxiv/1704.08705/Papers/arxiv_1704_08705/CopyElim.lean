module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Ganardi, Markus Lohrey, "A universal
   tree balancing theorem", arXiv:1704.08705, https://arxiv.org/abs/1704.08705. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08705.ECUnfold

/-!
# Combinatorial Copy-Gate Elimination on Sorted Circuits

Defines copy-chain resolution (`SortedCircuit.resolveCopy`), copy-gate elimination
(`SortedCircuit.elimCopyGates`), and path contraction (`SortedCircuit.contractPath`), proving
preservation of size (`elimCopyGates_size_le`), depth (`elimCopyGates_depth_le`), evaluation in
every `σ`-algebra (`elimCopyGates_eval`), and path equivalence (`elimCopyGates_follow_iff`).
-/

public section

namespace Papers.arxiv_1704_08705

section CircuitCopyElim

namespace SortedCircuit

variable {S : Type*} [Fintype S] [DecidableEq S] {σ : SortedSignature S}

/-- Index `0` in `Fin (max 1 σ.maxRank)`, the unique outgoing edge index of a copy gate. -/
@[expose] def copyIdx0 (σ : SortedSignature S) : Fin (max 1 σ.maxRank) :=
  ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 σ.maxRank)⟩

private theorem copy_child (C : SortedCircuit σ) {v : Fin C.size} (hl : C.gateLabel v = .copy) :
    ∃ w, C.graph.succ v (copyIdx0 σ) = some w ∧ C.gateSort w = C.gateSort v := by
  have h := C.wellTyped v; rw [hl] at h; exact h.1

private theorem copy_child_none_of_ne (C : SortedCircuit σ) {v : Fin C.size}
    (hl : C.gateLabel v = .copy) {i : Fin (max 1 σ.maxRank)} (hi : i.val ≠ 0) :
    C.graph.succ v i = none := by
  have h := C.wellTyped v; rw [hl] at h; exact h.2 i hi

private theorem op_wellTyped (C : SortedCircuit σ) {v : Fin C.size} {f : σ.Op}
    (hl : C.gateLabel v = .op f) :
    C.gateSort v = σ.outSort f ∧
      ∀ i : Fin (max 1 σ.maxRank),
        if h : i.val < σ.arity f then
          ∃ w, C.graph.succ v i = some w ∧ C.gateSort w = σ.argSort f ⟨i.val, h⟩
        else
          C.graph.succ v i = none := by
  have h := C.wellTyped v; rw [hl] at h; exact h

/-- Follow the unique chain of copy gates starting at `v` to the first non-copy gate. -/
noncomputable def resolveCopy (C : SortedCircuit σ) : Fin C.size → Fin C.size :=
  (C.graph.isAcyclic_iff_wf.mp C.acyclic).fix fun v frec =>
    if hl : C.gateLabel v = .copy then
      frec (Classical.choose (C.copy_child hl))
        ⟨copyIdx0 σ, (Classical.choose_spec (C.copy_child hl)).1⟩
    else
      v

theorem resolveCopy_of_ne_copy (C : SortedCircuit σ) {v : Fin C.size}
    (hv : C.gateLabel v ≠ .copy) : C.resolveCopy v = v := by
  unfold resolveCopy
  rw [WellFounded.fix_eq]
  simp only [hv, ↓reduceDIte]

theorem resolveCopy_of_copy (C : SortedCircuit σ) {v w : Fin C.size}
    (hl : C.gateLabel v = .copy) (hs : C.graph.succ v (copyIdx0 σ) = some w) :
    C.resolveCopy v = C.resolveCopy w := by
  unfold resolveCopy
  rw [WellFounded.fix_eq]
  simp only [hl, ↓reduceDIte]
  have hw : Classical.choose (C.copy_child hl) = w :=
    Option.some.inj ((Classical.choose_spec (C.copy_child hl)).1.symm.trans hs)
  change C.resolveCopy (Classical.choose (C.copy_child hl)) = C.resolveCopy w
  exact congrArg C.resolveCopy hw

theorem resolveCopy_ne_copy (C : SortedCircuit σ) (v : Fin C.size) :
    C.gateLabel (C.resolveCopy v) ≠ .copy := by
  induction v using (C.graph.isAcyclic_iff_wf.mp C.acyclic).induction with
  | h v ih =>
      cases hl : C.gateLabel v with
      | op f => rw [C.resolveCopy_of_ne_copy (by simp [hl])]; simp [hl]
      | copy =>
          obtain ⟨w, hsw, _⟩ := C.copy_child hl
          rw [C.resolveCopy_of_copy hl hsw]
          exact ih w ⟨copyIdx0 σ, hsw⟩

theorem resolveCopy_idem (C : SortedCircuit σ) (v : Fin C.size) :
    C.resolveCopy (C.resolveCopy v) = C.resolveCopy v :=
  C.resolveCopy_of_ne_copy (C.resolveCopy_ne_copy v)

theorem resolveCopy_sort (C : SortedCircuit σ) (v : Fin C.size) :
    C.gateSort (C.resolveCopy v) = C.gateSort v := by
  induction v using (C.graph.isAcyclic_iff_wf.mp C.acyclic).induction with
  | h v ih =>
      cases hl : C.gateLabel v with
      | op f => rw [C.resolveCopy_of_ne_copy (by simp [hl])]
      | copy =>
          obtain ⟨w, hsw, hws⟩ := C.copy_child hl
          rw [C.resolveCopy_of_copy hl hsw, ih w ⟨copyIdx0 σ, hsw⟩, hws]

theorem resolveCopy_evalGate (C : SortedCircuit σ) (𝒜 : SortedAlgebra σ) (v : Fin C.size) :
    castSort 𝒜 (C.resolveCopy_sort v) (C.evalGate 𝒜 (C.resolveCopy v)) = C.evalGate 𝒜 v := by
  have hcast : ∀ {s : S} {a b : Fin C.size} (hab : a = b)
      (ha : C.gateSort a = s) (hb : C.gateSort b = s),
      castSort 𝒜 ha (C.evalGate 𝒜 a) = castSort 𝒜 hb (C.evalGate 𝒜 b) := by
    rintro _ _ _ rfl _ _; rfl
  induction v using (C.graph.isAcyclic_iff_wf.mp C.acyclic).induction with
  | h v ih =>
      cases hl : C.gateLabel v with
      | op f =>
          exact hcast (C.resolveCopy_of_ne_copy (by simp [hl])) _ rfl
      | copy =>
          obtain ⟨w, hsw, hws⟩ := C.copy_child hl
          rw [C.evalGate_copy 𝒜 v w hl hsw hws]
          have h1 := ih w ⟨copyIdx0 σ, hsw⟩
          have h2 : castSort 𝒜 hws
              (castSort 𝒜 (C.resolveCopy_sort w) (C.evalGate 𝒜 (C.resolveCopy w))) =
              castSort 𝒜 (C.resolveCopy_sort v) (C.evalGate 𝒜 (C.resolveCopy v)) := by
            have htrans : ∀ {s₁ s₂ s₃ : S} (h1 : s₁ = s₂) (h2 : s₂ = s₃) (x : 𝒜.Carrier s₁),
                castSort 𝒜 h2 (castSort 𝒜 h1 x) = castSort 𝒜 (h1.trans h2) x := by
              rintro _ _ _ rfl rfl _; rfl
            rw [htrans]
            exact hcast (C.resolveCopy_of_copy hl hsw).symm _ _
          rw [← h2, h1]

theorem resolveCopy_nodeDepth_le (C : SortedCircuit σ) (v : Fin C.size) :
    C.graph.nodeDepth C.acyclic (C.resolveCopy v) ≤ C.graph.nodeDepth C.acyclic v := by
  induction v using (C.graph.isAcyclic_iff_wf.mp C.acyclic).induction with
  | h v ih =>
      cases hl : C.gateLabel v with
      | op f => rw [C.resolveCopy_of_ne_copy (by simp [hl])]
      | copy =>
          obtain ⟨w, hsw, _⟩ := C.copy_child hl
          rw [C.resolveCopy_of_copy hl hsw]
          exact (ih w ⟨copyIdx0 σ, hsw⟩).trans
            (le_of_lt (C.graph.nodeDepth_lt_of_succ C.acyclic hsw))

/-- Pure-copy path predicate characterizing `C.resolveCopy u = v`. -/
@[expose] def PureCopyPath (C : SortedCircuit σ) (u v : Fin C.size) : Prop :=
  C.gateLabel v ≠ .copy ∧
    ∃ ρ : List (Fin (max 1 σ.maxRank)),
      C.graph.follow u ρ = some v ∧
      ∀ j < ρ.length, ∃ w, C.graph.follow u (ρ.take j) = some w ∧ C.gateLabel w = .copy

theorem pureCopyPath_iff (C : SortedCircuit σ) (u v : Fin C.size) :
    C.PureCopyPath u v ↔ C.gateLabel v ≠ .copy ∧
      ∃ ρ : List (Fin (max 1 σ.maxRank)),
        C.graph.follow u ρ = some v ∧
        ∀ j < ρ.length, ∃ w, C.graph.follow u (ρ.take j) = some w ∧ C.gateLabel w = .copy := by rfl

theorem resolveCopy_eq_iff_pureCopyPath (C : SortedCircuit σ) (u v : Fin C.size) :
    C.resolveCopy u = v ↔ C.PureCopyPath u v := by
  constructor
  · rintro rfl
    refine ⟨C.resolveCopy_ne_copy u, ?_⟩
    induction u using (C.graph.isAcyclic_iff_wf.mp C.acyclic).induction with
    | h u ih =>
        cases hl : C.gateLabel u with
        | op f =>
            rw [C.resolveCopy_of_ne_copy (by simp [hl])]
            exact ⟨[], rfl, fun j hj => by simp at hj⟩
        | copy =>
            obtain ⟨w, hsw, _⟩ := C.copy_child hl
            rw [C.resolveCopy_of_copy hl hsw]
            obtain ⟨ρ, hfol, hcopy⟩ := ih w ⟨copyIdx0 σ, hsw⟩
            refine ⟨copyIdx0 σ :: ρ, by simp [KOrderedGraph.follow_cons, hsw, hfol], fun j hj => ?_⟩
            cases j with
            | zero => exact ⟨u, rfl, hl⟩
            | succ j' =>
                simp only [List.take_succ_cons, KOrderedGraph.follow_cons, hsw]
                exact hcopy j' (Nat.lt_of_succ_lt_succ hj)
  · rintro ⟨hv_nc, ρ, hfol, hcopy⟩
    induction ρ generalizing u with
    | nil =>
        simp only [KOrderedGraph.follow_nil, Option.some.injEq] at hfol
        subst hfol
        exact C.resolveCopy_of_ne_copy hv_nc
    | cons d rest ih =>
        obtain ⟨u0, hu0, hu_copy⟩ := hcopy 0 (by simp)
        simp only [List.take_zero, KOrderedGraph.follow_nil, Option.some.injEq] at hu0
        subst hu0
        have hd0 : d = copyIdx0 σ := by
          by_contra hne
          have hval : d.val ≠ 0 := fun hz => hne (Fin.ext hz)
          simp only [KOrderedGraph.follow_cons, C.copy_child_none_of_ne hu_copy hval] at hfol
          cases hfol
        subst hd0
        simp only [KOrderedGraph.follow_cons] at hfol
        cases hs : C.graph.succ u (copyIdx0 σ) with
        | none => simp [hs] at hfol
        | some w =>
            rw [hs] at hfol
            rw [C.resolveCopy_of_copy hu_copy hs]
            exact ih w hfol fun j hj => by
              obtain ⟨w', hw', hc'⟩ := hcopy (j + 1) (Nat.succ_lt_succ hj)
              simp only [List.take_succ_cons, KOrderedGraph.follow_cons, hs] at hw'
              exact ⟨w', hw', hc'⟩

/-- Set of non-copy gates of `C`. -/
noncomputable def nonCopyFinset (C : SortedCircuit σ) : Finset (Fin C.size) :=
  Finset.univ.filter fun v => C.gateLabel v ≠ .copy

theorem mem_nonCopyFinset (C : SortedCircuit σ) {v : Fin C.size} :
    v ∈ C.nonCopyFinset ↔ C.gateLabel v ≠ .copy := by
  simp [nonCopyFinset]

theorem nonCopyCard_pos (C : SortedCircuit σ) : 0 < C.nonCopyFinset.card :=
  Finset.card_pos.mpr ⟨C.resolveCopy C.out, (C.mem_nonCopyFinset).mpr (C.resolveCopy_ne_copy _)⟩

/-- Order-preserving enumeration of non-copy gates of `C`. -/
noncomputable def nonCopyEmb (C : SortedCircuit σ) : Fin C.nonCopyFinset.card ↪o Fin C.size :=
  C.nonCopyFinset.orderEmbOfFin rfl

theorem nonCopyEmb_ne_copy (C : SortedCircuit σ) (u : Fin C.nonCopyFinset.card) :
    C.gateLabel (C.nonCopyEmb u) ≠ .copy :=
  (C.mem_nonCopyFinset).mp (Finset.orderEmbOfFin_mem C.nonCopyFinset rfl u)

theorem exists_nonCopyEmb_eq (C : SortedCircuit σ) {v : Fin C.size} (hv : C.gateLabel v ≠ .copy) :
    ∃ u : Fin C.nonCopyFinset.card, C.nonCopyEmb u = v := by
  have hmem : v ∈ (C.nonCopyFinset : Set (Fin C.size)) := (C.mem_nonCopyFinset).mpr hv
  rw [← Finset.range_orderEmbOfFin C.nonCopyFinset rfl] at hmem
  exact Set.mem_range.mp hmem

/-- Inverse index of a non-copy gate `v` in `Fin C.nonCopyFinset.card`. -/
noncomputable def nonCopyIdx (C : SortedCircuit σ) (v : Fin C.size) (hv : C.gateLabel v ≠ .copy) :
    Fin C.nonCopyFinset.card :=
  Classical.choose (C.exists_nonCopyEmb_eq hv)

theorem nonCopyEmb_nonCopyIdx (C : SortedCircuit σ) {v : Fin C.size} (hv : C.gateLabel v ≠ .copy) :
    C.nonCopyEmb (C.nonCopyIdx v hv) = v :=
  Classical.choose_spec (C.exists_nonCopyEmb_eq hv)

theorem nonCopyIdx_nonCopyEmb (C : SortedCircuit σ) (u : Fin C.nonCopyFinset.card)
    (hu : C.gateLabel (C.nonCopyEmb u) ≠ .copy := C.nonCopyEmb_ne_copy u) :
    C.nonCopyIdx (C.nonCopyEmb u) hu = u :=
  C.nonCopyEmb.injective (C.nonCopyEmb_nonCopyIdx hu)

/-- Underlying graph of the copy-free circuit `C.elimCopyGates`. -/
noncomputable def elimCopyGraph (C : SortedCircuit σ) :
    KOrderedGraph (max 1 σ.maxRank) (CircuitLabel σ) C.nonCopyFinset.card where
  size_pos := C.nonCopyCard_pos
  succ u i :=
    (C.graph.succ (C.nonCopyEmb u) i).map fun w =>
      C.nonCopyIdx (C.resolveCopy w) (C.resolveCopy_ne_copy w)
  label u l := C.graph.label (C.nonCopyEmb u) l

theorem elimCopyGraph_succ_iff (C : SortedCircuit σ) (u v : Fin C.nonCopyFinset.card)
    (i : Fin (max 1 σ.maxRank)) :
    C.elimCopyGraph.succ u i = some v ↔
      ∃ w : Fin C.size, C.graph.succ (C.nonCopyEmb u) i = some w ∧
        C.resolveCopy w = C.nonCopyEmb v := by
  change (C.graph.succ (C.nonCopyEmb u) i).map _ = some v ↔ _
  simp only [Option.map_eq_some_iff]
  constructor
  · rintro ⟨w, hsw, hv⟩
    refine ⟨w, hsw, ?_⟩
    rw [← hv, C.nonCopyEmb_nonCopyIdx]
  · rintro ⟨w, hsw, hv⟩
    refine ⟨w, hsw, C.nonCopyEmb.injective ?_⟩
    rw [C.nonCopyEmb_nonCopyIdx, hv]

theorem elimCopyGraph_label (C : SortedCircuit σ) (u : Fin C.nonCopyFinset.card)
    (l : CircuitLabel σ) :
    C.elimCopyGraph.label u l ↔ C.graph.label (C.nonCopyEmb u) l := by rfl

theorem elimCopyGraph_nodeDepth_lt (C : SortedCircuit σ) {u v : Fin C.nonCopyFinset.card}
    (h : C.elimCopyGraph.Edge u v) :
    C.graph.nodeDepth C.acyclic (C.nonCopyEmb v) <
      C.graph.nodeDepth C.acyclic (C.nonCopyEmb u) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨w, hsw, hrw⟩ := (C.elimCopyGraph_succ_iff u v i).mp hi
  rw [← hrw]
  exact lt_of_le_of_lt (C.resolveCopy_nodeDepth_le w)
    (C.graph.nodeDepth_lt_of_succ C.acyclic hsw)

theorem elimCopyGraph_acyclic (C : SortedCircuit σ) : C.elimCopyGraph.IsAcyclic := by
  intro u htr
  have hlt : ∀ a b, Relation.TransGen C.elimCopyGraph.Edge a b →
      C.graph.nodeDepth C.acyclic (C.nonCopyEmb b) <
        C.graph.nodeDepth C.acyclic (C.nonCopyEmb a) := by
    intro a b h
    induction h with
    | single e => exact C.elimCopyGraph_nodeDepth_lt e
    | tail _ e ih => exact lt_trans (C.elimCopyGraph_nodeDepth_lt e) ih
  exact lt_irrefl _ (hlt u u htr)

/-- Copy-free circuit obtained from `C` by contracting every copy-gate chain to its unique
non-copy target (Lemma 3.8). -/
@[expose] noncomputable def elimCopyGates (C : SortedCircuit σ) : SortedCircuit σ where
  size := C.nonCopyFinset.card
  graph := C.elimCopyGraph
  acyclic := C.elimCopyGraph_acyclic
  gateSort u := C.gateSort (C.nonCopyEmb u)
  gateLabel u := C.gateLabel (C.nonCopyEmb u)
  label_iff u l := (C.elimCopyGraph_label u l).trans (C.label_iff (C.nonCopyEmb u) l)
  wellTyped u := by
    cases hl : C.gateLabel (C.nonCopyEmb u) with
    | copy => exact absurd hl (C.nonCopyEmb_ne_copy u)
    | op f =>
        obtain ⟨hs, hch⟩ := C.op_wellTyped hl
        refine ⟨hs, fun i => ?_⟩
        have hi := hch i
        split_ifs at hi ⊢ with h
        · obtain ⟨w, hsw, hws⟩ := hi
          refine ⟨C.nonCopyIdx (C.resolveCopy w) (C.resolveCopy_ne_copy w), ?_, ?_⟩
          · exact (C.elimCopyGraph_succ_iff u _ i).mpr
              ⟨w, hsw, (C.nonCopyEmb_nonCopyIdx _).symm⟩
          · rw [C.nonCopyEmb_nonCopyIdx, C.resolveCopy_sort, hws]
        · change (C.graph.succ (C.nonCopyEmb u) i).map _ = none
          rw [hi]; rfl
  out := C.nonCopyIdx (C.resolveCopy C.out) (C.resolveCopy_ne_copy C.out)

theorem elimCopyGates_size_eq (C : SortedCircuit σ) :
    C.elimCopyGates.size = C.nonCopyFinset.card := by rfl

theorem elimCopyGates_graph_eq (C : SortedCircuit σ) :
    C.elimCopyGates.graph = C.elimCopyGraph := by rfl

theorem elimCopyGates_out_eq (C : SortedCircuit σ) :
    C.elimCopyGates.out = C.nonCopyIdx (C.resolveCopy C.out) (C.resolveCopy_ne_copy C.out) := by
  rfl

theorem elimCopyGates_copyFree (C : SortedCircuit σ) : C.elimCopyGates.CopyFree :=
  fun u => C.nonCopyEmb_ne_copy u

theorem elimCopyGates_size_le (C : SortedCircuit σ) : C.elimCopyGates.size ≤ C.size := by
  change C.nonCopyFinset.card ≤ C.size
  exact (Finset.card_le_univ C.nonCopyFinset).trans (by simp)

theorem elimCopyGates_nodeDepth_le (C : SortedCircuit σ) (u : Fin C.elimCopyGates.size) :
    C.elimCopyGates.graph.nodeDepth C.elimCopyGates.acyclic u ≤
      C.graph.nodeDepth C.acyclic (C.nonCopyEmb u) := by
  induction u using (C.elimCopyGates.graph.isAcyclic_iff_wf.mp C.elimCopyGates.acyclic).induction
    with
  | h u ih =>
      rw [C.elimCopyGates.graph.nodeDepth_eq C.elimCopyGates.acyclic u]
      refine Finset.sup_le fun i _ => ?_
      cases hs : C.elimCopyGates.graph.succ u i with
      | none => exact Nat.zero_le _
      | some v =>
          have h1 := ih v ⟨i, hs⟩
          have h2 := C.elimCopyGraph_nodeDepth_lt ⟨i, hs⟩
          dsimp only
          rw [Nat.one_add]
          exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)

theorem elimCopyGates_depth_le (C : SortedCircuit σ) : C.elimCopyGates.depth ≤ C.depth := by
  rw [depth_eq_dagDepth, depth_eq_dagDepth, KOrderedGraph.dagDepth_eq_sup,
    KOrderedGraph.dagDepth_eq_sup]
  refine Finset.sup_le fun u _ =>
    (C.elimCopyGates_nodeDepth_le u).trans
      (Finset.le_sup (f := C.graph.nodeDepth C.acyclic) (Finset.mem_univ (C.nonCopyEmb u)))

theorem elimCopyGates_out_sort (C : SortedCircuit σ) :
    C.elimCopyGates.gateSort C.elimCopyGates.out = C.gateSort C.out := by
  change C.gateSort
    (C.nonCopyEmb (C.nonCopyIdx (C.resolveCopy C.out) (C.resolveCopy_ne_copy C.out))) =
    C.gateSort C.out
  rw [C.nonCopyEmb_nonCopyIdx, C.resolveCopy_sort]

theorem elimCopyGates_evalGate (C : SortedCircuit σ) (𝒜 : SortedAlgebra σ)
    (u : Fin C.elimCopyGates.size) :
    C.elimCopyGates.evalGate 𝒜 u = C.evalGate 𝒜 (C.nonCopyEmb u) := by
  induction u using (C.elimCopyGates.graph.isAcyclic_iff_wf.mp C.elimCopyGates.acyclic).induction
    with
  | h u ih =>
      cases hl : C.gateLabel (C.nonCopyEmb u) with
      | copy => exact absurd hl (C.nonCopyEmb_ne_copy u)
      | op f =>
          obtain ⟨hs, hch⟩ := C.op_wellTyped hl
          let w : Fin (σ.arity f) → Fin C.size := fun i =>
            Classical.choose (by
              have hi := hch ⟨i.val, lt_of_lt_of_le i.isLt
                ((σ.arity_le_maxRank f).trans (Nat.le_max_right 1 _))⟩
              simpa only [i.isLt, ↓reduceDIte] using hi)
          have hw : ∀ i,
              C.graph.succ (C.nonCopyEmb u) ⟨i.val, lt_of_lt_of_le i.isLt
                ((σ.arity_le_maxRank f).trans (Nat.le_max_right 1 _))⟩ = some (w i) ∧
              C.gateSort (w i) = σ.argSort f i := fun i =>
            Classical.choose_spec (by
              have hi := hch ⟨i.val, lt_of_lt_of_le i.isLt
                ((σ.arity_le_maxRank f).trans (Nat.le_max_right 1 _))⟩
              simpa only [i.isLt, ↓reduceDIte] using hi)
          let w' : Fin (σ.arity f) → Fin C.elimCopyGates.size := fun i =>
            C.nonCopyIdx (C.resolveCopy (w i)) (C.resolveCopy_ne_copy (w i))
          have hw'_succ : ∀ i : Fin (σ.arity f),
              C.elimCopyGates.graph.succ u ⟨i.val, lt_of_lt_of_le i.isLt
                ((σ.arity_le_maxRank f).trans (Nat.le_max_right 1 _))⟩ = some (w' i) := fun i =>
            (C.elimCopyGraph_succ_iff u (w' i) _).mpr
              ⟨w i, (hw i).1, (C.nonCopyEmb_nonCopyIdx _).symm⟩
          have hw'_sort : ∀ i : Fin (σ.arity f),
              C.elimCopyGates.gateSort (w' i) = σ.argSort f i := fun i => by
            change C.gateSort (C.nonCopyEmb (w' i)) = σ.argSort f i
            rw [C.nonCopyEmb_nonCopyIdx, C.resolveCopy_sort, (hw i).2]
          rw [C.elimCopyGates.evalGate_op 𝒜 u f hl hs w' hw'_succ hw'_sort,
            C.evalGate_op 𝒜 (C.nonCopyEmb u) f hl hs w (fun i => (hw i).1) (fun i => (hw i).2)]
          congr 2; funext i
          rw [ih (w' i) ⟨_, hw'_succ i⟩]
          have htrans : ∀ {s₁ s₂ s₃ : S} (h1 : s₁ = s₂) (h2 : s₂ = s₃) (x : 𝒜.Carrier s₁),
              castSort 𝒜 h2 (castSort 𝒜 h1 x) = castSort 𝒜 (h1.trans h2) x := by
            rintro _ _ _ rfl rfl _; rfl
          have hcast : ∀ {s : S} {a b : Fin C.size} (hab : a = b)
              (ha : C.gateSort a = s) (hb : C.gateSort b = s),
              castSort 𝒜 ha (C.evalGate 𝒜 a) = castSort 𝒜 hb (C.evalGate 𝒜 b) := by
            rintro _ _ _ rfl _ _; rfl
          rw [← C.resolveCopy_evalGate 𝒜 (w i), htrans]
          exact hcast (C.nonCopyEmb_nonCopyIdx _) _ _

theorem elimCopyGates_eval (C : SortedCircuit σ) (𝒜 : SortedAlgebra σ) :
    castSort 𝒜 C.elimCopyGates_out_sort (C.elimCopyGates.eval 𝒜) = C.eval 𝒜 := by
  rw [eval_eq_evalGate, eval_eq_evalGate, C.elimCopyGates_evalGate 𝒜 C.elimCopyGates.out]
  have hcast : ∀ {s : S} {a b : Fin C.size} (hab : a = b)
      (ha : C.gateSort a = s) (hb : C.gateSort b = s),
      castSort 𝒜 ha (C.evalGate 𝒜 a) = castSort 𝒜 hb (C.evalGate 𝒜 b) := by
    rintro _ _ _ rfl _ _; rfl
  rw [← C.resolveCopy_evalGate 𝒜 C.out]
  have hout : C.nonCopyEmb C.elimCopyGates.out = C.resolveCopy C.out :=
    C.nonCopyEmb_nonCopyIdx (C.resolveCopy_ne_copy C.out)
  exact hcast hout _ _

/-- Contract an address path `ρ` from `u` in `C` by retaining exactly the edge symbols leaving
non-copy gates. -/
noncomputable def contractPath (C : SortedCircuit σ) :
    Fin C.size → List (Fin (max 1 σ.maxRank)) → List (Fin (max 1 σ.maxRank))
  | _, [] => []
  | u, d :: rest =>
      let tail := match C.graph.succ u d with
        | none => []
        | some w => C.contractPath w rest
      if C.gateLabel u = .copy then tail else d :: tail

theorem contractPath_nil (C : SortedCircuit σ) (u : Fin C.size) :
    C.contractPath u [] = [] := by rfl

theorem contractPath_append (C : SortedCircuit σ) {u w : Fin C.size}
    {ρ₁ ρ₂ : List (Fin (max 1 σ.maxRank))} (h : C.graph.follow u ρ₁ = some w) :
    C.contractPath u (ρ₁ ++ ρ₂) = C.contractPath u ρ₁ ++ C.contractPath w ρ₂ := by
  induction ρ₁ generalizing u with
  | nil =>
      simp only [KOrderedGraph.follow_nil, Option.some.injEq] at h
      subst h; rfl
  | cons d rest ih =>
      simp only [KOrderedGraph.follow_cons] at h
      cases hs : C.graph.succ u d with
      | none => simp [hs] at h
      | some m =>
          rw [hs] at h
          simp only [List.cons_append, contractPath, hs, ih h]
          split_ifs <;> rfl

theorem contractPath_eq_nil_of_pureCopy (C : SortedCircuit σ) {u v : Fin C.size}
    {ρ : List (Fin (max 1 σ.maxRank))} (hfol : C.graph.follow u ρ = some v)
    (hcopy : ∀ j < ρ.length, ∃ w, C.graph.follow u (ρ.take j) = some w ∧ C.gateLabel w = .copy) :
    C.contractPath u ρ = [] := by
  induction ρ generalizing u with
  | nil => rfl
  | cons d rest ih =>
      obtain ⟨u0, hu0, hu_c⟩ := hcopy 0 (by simp)
      simp only [List.take_zero, KOrderedGraph.follow_nil, Option.some.injEq] at hu0
      subst hu0
      simp only [KOrderedGraph.follow_cons] at hfol
      cases hs : C.graph.succ u d with
      | none => simp [hs] at hfol
      | some w =>
          rw [hs] at hfol
          simp only [contractPath, hs, hu_c, ↓reduceIte]
          exact ih hfol fun j hj => by
            obtain ⟨w', hw', hc'⟩ := hcopy (j + 1) (Nat.succ_lt_succ hj)
            simp only [List.take_succ_cons, KOrderedGraph.follow_cons, hs] at hw'
            exact ⟨w', hw', hc'⟩

theorem contractPath_eq_maskProj (C : SortedCircuit σ) {u v : Fin C.size}
    {ρ : List (Fin (max 1 σ.maxRank))} (hfol : C.graph.follow u ρ = some v)
    (z : ℕ)
    (hz : ∀ j : Fin ρ.length,
      z.testBit j.val = true ↔
        ∃ w, C.graph.follow u (ρ.take j.val) = some w ∧ C.gateLabel w ≠ .copy) :
    C.contractPath u ρ = (ρ.zipIdx.filter fun p => z.testBit p.2).map Prod.fst := by
  suffices h : ∀ (shift : ℕ) (u : Fin C.size) (ρ : List (Fin (max 1 σ.maxRank))),
      C.graph.follow u ρ = some v →
      (∀ j : Fin ρ.length,
        z.testBit (shift + j.val) = true ↔
          ∃ w, C.graph.follow u (ρ.take j.val) = some w ∧ C.gateLabel w ≠ .copy) →
      C.contractPath u ρ = ((ρ.zipIdx shift).filter fun p => z.testBit p.2).map Prod.fst by
    simpa only [zero_add] using h 0 u ρ hfol (by simpa only [zero_add] using hz)
  intro shift u ρ
  induction ρ generalizing shift u with
  | nil => intro _ _; rfl
  | cons d rest ih =>
      intro hfol hz'
      simp only [KOrderedGraph.follow_cons] at hfol
      cases hs : C.graph.succ u d with
      | none => simp [hs] at hfol
      | some w =>
          rw [hs] at hfol
          have h0 := hz' ⟨0, by simp⟩
          simp only [add_zero, List.take_zero, KOrderedGraph.follow_nil, Option.some.injEq,
            exists_eq_left'] at h0
          have ih' := ih (shift + 1) w hfol fun j => by
            have hj := hz' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
            simp only [List.take_succ_cons, KOrderedGraph.follow_cons, hs] at hj
            rwa [show shift + (j.val + 1) = shift + 1 + j.val by omega] at hj
          simp only [contractPath, hs, List.zipIdx_cons, List.filter_cons, ih']
          by_cases hcu : C.gateLabel u = .copy
          · have hbf : z.testBit shift = false :=
              Bool.eq_false_iff.mpr fun ht => h0.mp ht hcu
            simp [hcu, hbf]
          · have hbt : z.testBit shift = true := h0.mpr hcu
            simp [hcu, hbt]

theorem elimCopyGates_follow_of_follow (C : SortedCircuit σ) {u : Fin C.size}
    {v' : Fin C.elimCopyGates.size} {ρ : List (Fin (max 1 σ.maxRank))}
    (hfol : C.graph.follow u ρ = some (C.nonCopyEmb v')) :
    C.elimCopyGates.graph.follow
      (C.nonCopyIdx (C.resolveCopy u) (C.resolveCopy_ne_copy u)) (C.contractPath u ρ) =
      some v' := by
  induction ρ generalizing u with
  | nil =>
      simp only [KOrderedGraph.follow_nil, Option.some.injEq] at hfol
      subst hfol
      change some (C.nonCopyIdx (C.resolveCopy (C.nonCopyEmb v'))
        (C.resolveCopy_ne_copy (C.nonCopyEmb v'))) = some v'
      congr 1
      apply C.nonCopyEmb.injective
      rw [C.nonCopyEmb_nonCopyIdx, C.resolveCopy_of_ne_copy (C.nonCopyEmb_ne_copy v')]
  | cons d rest ih =>
      simp only [KOrderedGraph.follow_cons] at hfol
      cases hs : C.graph.succ u d with
      | none => simp [hs] at hfol
      | some w =>
          rw [hs] at hfol
          simp only [contractPath, hs]
          by_cases hcu : C.gateLabel u = .copy
          · have hd0 : d = copyIdx0 σ := by
              by_contra hne
              have hval : d.val ≠ 0 := fun hz => hne (Fin.ext hz)
              rw [C.copy_child_none_of_ne hcu hval] at hs; cases hs
            subst hd0
            simp only [hcu, ↓reduceIte]
            have hres : C.resolveCopy u = C.resolveCopy w := C.resolveCopy_of_copy hcu hs
            have hidx : C.nonCopyIdx (C.resolveCopy u) (C.resolveCopy_ne_copy u) =
                C.nonCopyIdx (C.resolveCopy w) (C.resolveCopy_ne_copy w) :=
              C.nonCopyEmb.injective
                (by rw [C.nonCopyEmb_nonCopyIdx, C.nonCopyEmb_nonCopyIdx, hres])
            rw [hidx]
            exact ih hfol
          · simp only [hcu, ↓reduceIte]
            have hsucc : C.elimCopyGates.graph.succ
                (C.nonCopyIdx (C.resolveCopy u) (C.resolveCopy_ne_copy u)) d =
                some (C.nonCopyIdx (C.resolveCopy w) (C.resolveCopy_ne_copy w)) := by
              refine (C.elimCopyGraph_succ_iff _ _ d).mpr ⟨w, ?_, (C.nonCopyEmb_nonCopyIdx _).symm⟩
              rw [C.nonCopyEmb_nonCopyIdx, C.resolveCopy_of_ne_copy hcu]
              exact hs
            exact (C.elimCopyGates.graph.follow_cons_some hsucc _).trans (ih hfol)

theorem elimCopyGates_follow_iff (C : SortedCircuit σ) (u' v' : Fin C.elimCopyGates.size)
    (ρ' : List (Fin (max 1 σ.maxRank))) :
    C.elimCopyGates.graph.follow u' ρ' = some v' ↔
      ∃ ρ : List (Fin (max 1 σ.maxRank)),
        C.graph.follow (C.nonCopyEmb u') ρ = some (C.nonCopyEmb v') ∧
        C.contractPath (C.nonCopyEmb u') ρ = ρ' := by
  constructor
  · intro hfol
    induction ρ' generalizing u' with
    | nil =>
        simp only [KOrderedGraph.follow_nil, Option.some.injEq] at hfol
        subst hfol
        exact ⟨[], rfl, rfl⟩
    | cons d rest ih =>
        simp only [KOrderedGraph.follow_cons] at hfol
        cases hs : C.elimCopyGates.graph.succ u' d with
        | none => simp [hs] at hfol
        | some m' =>
            rw [hs] at hfol
            obtain ⟨w, hsw, hrw⟩ := (C.elimCopyGraph_succ_iff u' m' d).mp hs
            obtain ⟨_, σp, hσ_fol, hσ_copy⟩ := (C.resolveCopy_eq_iff_pureCopyPath w _).mp hrw
            obtain ⟨τ, hτ_fol, hτ_con⟩ := ih m' hfol
            refine ⟨(d :: σp) ++ τ, ?_, ?_⟩
            · rw [KOrderedGraph.follow_append]
              have h1 : C.graph.follow (C.nonCopyEmb u') (d :: σp) = some (C.nonCopyEmb m') := by
                simp only [KOrderedGraph.follow_cons, hsw, hσ_fol]
              rw [h1, Option.bind_some]; exact hτ_fol
            · have h1 : C.graph.follow (C.nonCopyEmb u') (d :: σp) = some (C.nonCopyEmb m') := by
                simp only [KOrderedGraph.follow_cons, hsw, hσ_fol]
              rw [C.contractPath_append h1]
              have h2 : C.contractPath (C.nonCopyEmb u') (d :: σp) = [d] := by
                simp only [contractPath, hsw, C.nonCopyEmb_ne_copy u', ↓reduceIte,
                  C.contractPath_eq_nil_of_pureCopy hσ_fol hσ_copy]
              rw [h2, hτ_con]; rfl
  · rintro ⟨ρ, hfol, rfl⟩
    have h1 := C.elimCopyGates_follow_of_follow hfol
    have hidx : C.nonCopyIdx (C.resolveCopy (C.nonCopyEmb u'))
        (C.resolveCopy_ne_copy (C.nonCopyEmb u')) = u' := by
      apply C.nonCopyEmb.injective
      rw [C.nonCopyEmb_nonCopyIdx, C.resolveCopy_of_ne_copy (C.nonCopyEmb_ne_copy u')]
    rwa [hidx] at h1

end SortedCircuit

end CircuitCopyElim

end Papers.arxiv_1704_08705
