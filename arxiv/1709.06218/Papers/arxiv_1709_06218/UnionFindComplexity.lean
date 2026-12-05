module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delfosse, Naomi H. Nickerson,
   "Almost-linear time decoding algorithm for topological codes", arXiv:1709.06218,
   https://arxiv.org/abs/1709.06218, DOI: https://doi.org/10.22331/q-2021-12-02-595. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_06218.UnionFindDecoder
public import Papers.arxiv_1709_06218.Theorem1
public import Papers.arxiv_1709_06218.Ackermann
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Algorithm 2 Correctness and Almost-Linear `O(N · α(N))` Worst-Case Complexity

This module completes the formalization of **Algorithm 2** (`\label{algo:uf_linear}`,
`main.tex:682-727`) and its worst-case complexity analysis (`main.tex:648-674`) from Nicolas
Delfosse and Naomi H. Nickerson, *"Almost-linear time decoding algorithm for topological codes"*
(`arXiv:1709.06218`).

## Main definitions

* `Papers.arxiv_1709_06218.GraphCSSCode.ufGrowRound`, `ufValidateAux`, `ufSyndromeValidate`,
  `ufDecoder`: Algorithm 2 while-loop and full decoder.
* `Papers.arxiv_1709_06218.GraphCSSCode.ufSpanningForestSteps`, `ufDecoderTotalSteps`: exact
  worst-case step count summing initialization, concrete `Batteries.UnionFind` traces (syndrome
  validation + `Cslib.DataStructure.DisjointSet.spanningForestEdges`), boundary/incidence scans,
  `BList.append` splice flattening visits, fusion/root updates, and leaf peeling.
* `Papers.arxiv_1709_06218.toricCode2DFinGraph`: Kitaev's `q × q` 2D toric code reindexed onto
  `Fin (q * q)` for concrete execution of Algorithm 2.

## Main results

* `GraphCSSCode.ufGrowRound_roundInv`: one iteration of Algorithm 2 preserves `RoundInv`, matches
  `syncGrowStep` on `supportToHalfEdges`, and strictly decreases `supportRemaining` whenever
  `oddRoots` is nonempty.
* `GraphCSSCode.supportToHalfEdges_ufSyndromeValidate_eq_syncValidate` and
  `GraphCSSCode.ufDecoder_eq_naiveUFDecoder`: exact functional equivalence between Algorithm 2 and
  Algorithm 1 for every erasure `ε₀` and syndrome `σ`.
* `GraphCSSCode.ufDecoder_correct`: Algorithm 2 inherits **Theorem 1** (`t + 2 * s < d_Z`).
* `GraphCSSCode.ufSyndromeValidate_growCount_le_two`: **two-round boundary-vertex bound**
  (`main.tex:664`): every vertex is grown in Step (i) during at most two rounds.
* `GraphCSSCode.ufDecoderTotalSteps_le_inverseAckermann` and
  `GraphCSSCode.ufDecoderTotalSteps_le_tarjanAlpha`: worst-case `O((|V| + |E|) · α(|V|))` step
  bound via `Cslib.DataStructure.DisjointSet.UnionFind.tarjanUniformAmortized` and Appendix A's
  `tarjanAlpha`.
* `ufDecoder_toricCode2D_correct`, `ufDecoder_toricCode2D_complexity`,
  `ufDecoder_toricCode2D_linear_practical`: specialization to Kitaev's 2D toric code
  (`N = 2 * q ^ 2` physical qubits), proving `O(N · α(N))` worst-case complexity and linear
  `≤ 266 * N` steps for all `N ≤ 10 ^ 80`.
-/

public section

namespace Papers.arxiv_1709_06218

open QuantumCoding Cslib.DataStructure Cslib.DataStructure.DisjointSet
open scoped symmDiff

namespace GraphCSSCode

variable {n : ℕ} {E F : Type*}

/-! ### Algorithm 2 While-Loop Driver and Exact Step Counter -/

/-- One full iteration of the Algorithm 2 while-loop (Steps (o)–(vi), `main.tex:695-720`). -/
noncomputable def ufGrowRound [Fintype E] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (st : UFDecoderState n E) : UFDecoderState n E :=
  let stFlat := st.oddRoots.foldl (fun cur r =>
    let b := cur.boundary r
    let xs := b.toList
    { cur with
      boundary := Function.update cur.boundary r (BList.chunk xs)
      appendScans := cur.appendScans + b.numAppends
      growCount := fun v => if v ∈ xs then cur.growCount v + 1 else cur.growCount v }) st
  let vs := st.oddRoots.flatMap fun r => (st.boundary r).toList
  let (sup', fus) := growVerticesSupport G.incEdgesOf st.sup vs
  let stGrown : UFDecoderState n E :=
    { stFlat with
      sup := sup'
      fusionEdgesProcessed := stFlat.fusionEdgesProcessed + fus.length }
  let stFused := fus.foldl (G.ufMergeEdge) stGrown
  let stRoots := ufDedupeOddRoots stFused st.oddRoots
  G.ufPruneOddRoots stRoots stRoots.oddRoots

/-- Total remaining half-edge growth capacity `2 * |E| - ∑ e, (sup e).progress`. -/
def supportRemaining [Fintype E] (sup : E → SupportState (Fin n)) : ℕ :=
  2 * Fintype.card E - ∑ e : E, (sup e).progress

private lemma sum_progress_le [Fintype E] (sup : E → SupportState (Fin n)) :
    ∑ e : E, (sup e).progress ≤ 2 * Fintype.card E := by
  calc ∑ e : E, (sup e).progress
      ≤ ∑ _e : E, 2 := Finset.sum_le_sum fun e _ => (sup e).progress_le_two
    _ = 2 * Fintype.card E := by simp [Nat.mul_comm]

/-- While-loop driver of Algorithm 2 (`main.tex:695-720`): iterates `ufGrowRound` until `oddRoots`
is empty (or no further progress occurs). -/
noncomputable def ufValidateAux [Fintype E] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (st : UFDecoderState n E) : UFDecoderState n E :=
  if st.oddRoots.isEmpty then
    st
  else
    let st' := G.ufGrowRound st
    if _hdec : supportRemaining st'.sup < supportRemaining st.sup then
      G.ufValidateAux st'
    else
      st'
termination_by supportRemaining st.sup

/-- Syndrome validation stage of Algorithm 2 (Lines 1–11, `main.tex:691-722`). -/
noncomputable def ufSyndromeValidate [Fintype E] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (ε₀ : Finset E) (σ : Finset (Fin n)) : UFDecoderState n E :=
  G.ufValidateAux (G.ufInit ε₀ σ)

/-- **Algorithm 2 (`\label{algo:uf_linear}`, `main.tex:682-727`)**: almost-linear time Union-Find
decoder running `ufSyndromeValidate` followed by leaf-peeling on the grown erasure. -/
noncomputable def ufDecoder [Fintype E] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (ε₀ : Finset E) (σ : Finset (Fin n)) : Finset E :=
  G.peelingDecoder (G.fullEdges (G.supportToHalfEdges (G.ufSyndromeValidate ε₀ σ).sup)) σ

/-- Concrete `Batteries.UnionFind` steps incurred by spanning-forest extraction (Step 12,
`Cslib.DataStructure.DisjointSet.spanningForestEdges`) on the grown erasure. -/
noncomputable def ufSpanningForestSteps
    (G : GraphCSSCode (Fin n) E F) (ε : Finset E) : ℕ :=
  total id (UnionFind.run (UnionFind.init n)
    (spanningForestEdges (id : Fin n × Fin n → Fin n × Fin n)
      (ε.toList.map G.edgeEndpoints))).traces

/-- Exact total step count of Algorithm 2 (Lines 1–12), summing initialization, concrete
`Batteries.UnionFind` traces (syndrome validation + spanning forest extraction), all Step (i) and
Step (v) boundary/incidence scans, all `BList.append` splice flattening visits, all fusion-edge
and root-list updates, and all leaf-peeling steps. -/
noncomputable def ufDecoderTotalSteps [Fintype E] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (ε₀ : Finset E) (σ : Finset (Fin n)) : ℕ :=
  let st := G.ufSyndromeValidate ε₀ σ
  let εFin := G.fullEdges (G.supportToHalfEdges st.sup)
  (n + 2 * Fintype.card E) +
  st.ufSteps +
  (∑ v : Fin n, (st.growCount v + st.pruneCount v) * ((G.incEdgesOf v).length + 1)) +
  st.appendScans +
  st.fusionEdgesProcessed +
  st.rootUpdates +
  G.ufSpanningForestSteps εFin +
  G.peelingDecoderSteps εFin σ

/-! ### Step (i) Boundary-Flattening Specification -/

/-- Step (i) flattening helper specification. -/
private lemma step1_flatten_spec [Fintype E] [DecidableEq E]
    {G : GraphCSSCode (Fin n) E F} {σ : Finset (Fin n)} {p : Partition n}
    {st : UFDecoderState n E} (hcore : G.CoreInv σ p st)
    (rs : List (Fin n)) (hrs_nd : rs.Nodup) (hrs_root : ∀ r ∈ rs, ufRoot st.uf r = r) :
    let stF := rs.foldl (fun cur r =>
      let b := cur.boundary r
      let xs := b.toList
      { cur with
        boundary := Function.update cur.boundary r (BList.chunk xs)
        appendScans := cur.appendScans + b.numAppends
        growCount := fun v => if v ∈ xs then cur.growCount v + 1 else cur.growCount v }) st
    G.CoreInv σ p stF ∧
    stF.uf = st.uf ∧
    stF.size = st.size ∧
    stF.parity = st.parity ∧
    stF.sup = st.sup ∧
    stF.oddRoots = st.oddRoots ∧
    stF.ufOps = st.ufOps ∧
    stF.pruneCount = st.pruneCount ∧
    stF.fusionEdgesProcessed = st.fusionEdgesProcessed ∧
    stF.rootUpdates = st.rootUpdates ∧
    (∀ r : Fin n, (stF.boundary r).toList = (st.boundary r).toList) ∧
    (∀ v : Fin n, stF.growCount v = st.growCount v +
      if ∃ r ∈ rs, v ∈ (st.boundary r).toList then 1 else 0) := by
  induction rs generalizing st with
  | nil =>
    exact ⟨hcore, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => by simp⟩
  | cons a rs ih =>
    rw [List.nodup_cons] at hrs_nd
    simp only [List.foldl_cons]
    let b := st.boundary a
    let xs := b.toList
    let st1 : UFDecoderState n E :=
      { st with
        boundary := Function.update st.boundary a (BList.chunk xs)
        appendScans := st.appendScans + b.numAppends
        growCount := fun v => if v ∈ xs then st.growCount v + 1 else st.growCount v }
    have hbnd_list1 : ∀ r : Fin n, (st1.boundary r).toList = (st.boundary r).toList := by
      intro r
      by_cases heq : r = a
      · subst heq; simp [st1, xs, b]
      · simp [st1, Function.update_of_ne heq]
    have hsum_app1 :
        st1.appendScans + ∑ r : Fin n, (st1.boundary r).numAppends = st1.numMerges := by
      have hsplit : ∀ f : Fin n → ℕ, ∑ r : Fin n, f r =
          f a + ∑ r ∈ Finset.univ.erase a, f r := fun f =>
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)).symm
      have hrest : ∑ r ∈ Finset.univ.erase a, (st1.boundary r).numAppends =
          ∑ r ∈ Finset.univ.erase a, (st.boundary r).numAppends :=
        Finset.sum_congr rfl fun r hr => by
          simp [st1, Function.update_of_ne (Finset.mem_erase.mp hr).1]
      have ha0 := hcore.append_eq
      rw [hsplit] at ha0
      change st.appendScans + b.numAppends + ∑ r : Fin n, (st1.boundary r).numAppends =
        st.numMerges
      rw [hsplit, hrest]
      simp only [st1, b, Function.update_self, BList.numAppends_chunk, zero_add]
      omega
    have hcore1 : G.CoreInv σ p st1 := by
      refine ⟨hcore.rep, hcore.size_eq, hcore.parity_eq, ?_, ?_, ?_, hcore.uf_pot,
        hsum_app1, hcore.merges_eq⟩
      · intro r hnr
        have hne : r ≠ a := fun h => hnr (h ▸ hrs_root a List.mem_cons_self)
        rw [show st1.boundary r = st.boundary r from Function.update_of_ne hne _ _]
        exact hcore.boundary_nonroot r hnr
      · intro r hr; rw [hbnd_list1]; exact hcore.boundary_nodup r hr
      · intro r hr; rw [hbnd_list1]; exact hcore.boundary_sub r hr
    obtain ⟨hc', huf', hsz', hpar', hsup', hodd', hops', hpr', hfus', hru', hbl', hgr'⟩ :=
      ih hcore1 hrs_nd.2 (fun r hr => hrs_root r (List.mem_cons_of_mem a hr))
    refine ⟨hc', huf', hsz', hpar', hsup', hodd', hops', hpr', hfus', hru',
      fun r => (hbl' r).trans (hbnd_list1 r), fun v => ?_⟩
    rw [hgr' v]
    simp only [hbnd_list1, st1]
    have hdisj_a : ∀ r ∈ rs, v ∈ (st.boundary a).toList → v ∉ (st.boundary r).toList := by
      intro r hr hva hvr
      have ha_root := hrs_root a List.mem_cons_self
      have hr_root := hrs_root r (List.mem_cons_of_mem a hr)
      have h1 := hcore.boundary_sub a ha_root v hva
      have h2 := hcore.boundary_sub r hr_root v hvr
      have heq : a = r := by
        rw [← ha_root, ← hr_root, ufRoot_eq_iff_rel hcore.rep]
        exact p.trans h1 (p.symm h2)
      exact hrs_nd.1 (heq ▸ hr)
    by_cases hva : v ∈ xs
    · have hno : ¬ ∃ r ∈ rs, v ∈ (st.boundary r).toList := fun ⟨r, hr, hvr⟩ =>
        hdisj_a r hr hva hvr
      have hyes : ∃ r ∈ a :: rs, v ∈ (st.boundary r).toList := ⟨a, List.mem_cons_self, hva⟩
      simp only [hva, hno, hyes, ↓reduceIte, add_zero]
    · have hiff : (∃ r ∈ a :: rs, v ∈ (st.boundary r).toList) ↔
          ∃ r ∈ rs, v ∈ (st.boundary r).toList := by
        constructor
        · rintro ⟨r, hr_cons, hvr⟩
          rcases List.mem_cons.mp hr_cons with rfl | hr
          · exact False.elim (hva hvr)
          · exact ⟨r, hr, hvr⟩
        · rintro ⟨r, hr, hvr⟩
          exact ⟨r, List.mem_cons_of_mem a hr, hvr⟩
      simp only [hva, hiff, ↓reduceIte]

/-! ### Round Preservation (`ufGrowRound_roundInv`) -/

/-- If `x` and `y` become equivalent after merging `p` with edges `fus`, then either they were
already equivalent in `p`, or `x`'s merged cluster contains both endpoints of some edge in `fus`. -/
private lemma eqvGen_merge_or_edge {G : GraphCSSCode (Fin n) E F}
    {p : Partition n} {fus : List E} {x y : Fin n}
    (h : Relation.EqvGen (fun u v => p.rel u v = true ∨ ∃ e ∈ fus, G.ends e = s(u, v)) x y) :
    let p' := fus.foldl (fun q e => q.merge (G.edgeEndpoints e).1 (G.edgeEndpoints e).2) p
    p.rel x y = true ∨ ∃ e ∈ fus, ∃ a b : Fin n, G.ends e = s(a, b) ∧
      p'.rel x a = true ∧ p'.rel x b = true := by
  let p' := fus.foldl (fun q e => q.merge (G.edgeEndpoints e).1 (G.edgeEndpoints e).2) p
  induction h with
  | rel a b hab =>
    rcases hab with hpab | ⟨e, he, hend⟩
    · exact Or.inl hpab
    · refine Or.inr ⟨e, he, a, b, hend, p'.refl a, ?_⟩
      exact (rel_foldl_merge_iff_eqvGen fus p a b).mpr
        (Relation.EqvGen.rel a b (Or.inr ⟨e, he, hend⟩))
  | refl a => exact Or.inl (p.refl a)
  | symm a b hab ih =>
    rcases ih with hpab | ⟨e, he, u, v, hend, hau, hav⟩
    · exact Or.inl (p.symm hpab)
    · have hpba : p'.rel b a = true := p'.symm ((rel_foldl_merge_iff_eqvGen fus p a b).mpr hab)
      exact Or.inr ⟨e, he, u, v, hend, p'.trans hpba hau, p'.trans hpba hav⟩
  | trans a b c hab hbc ih1 ih2 =>
    rcases ih1 with hpab | ⟨e, he, u, v, hend, hau, hav⟩
    · rcases ih2 with hpbc | ⟨e, he, u, v, hend, hbu, hbv⟩
      · exact Or.inl (p.trans hpab hpbc)
      · have hpab' : p'.rel a b = true := (rel_foldl_merge_iff_eqvGen fus p a b).mpr hab
        exact Or.inr ⟨e, he, u, v, hend, p'.trans hpab' hbu, p'.trans hpab' hbv⟩
    · exact Or.inr ⟨e, he, u, v, hend, hau, hav⟩

/-- **Main Round-Preservation Theorem for Algorithm 2 (`ufGrowRound`)**:
one iteration preserves `RoundInv`, matches `syncGrowStep` on `supportToHalfEdges`, and strictly
decreases `supportRemaining` whenever `st.oddRoots ≠ []`. -/
theorem ufGrowRound_roundInv [Fintype E] [DecidableEq E]
    {G : GraphCSSCode (Fin n) E F} {ε₀ : Finset E} {σ : Finset (Fin n)} {p : Partition n}
    {st : UFDecoderState n E} (hinv : G.RoundInv ε₀ σ p st) :
    let st' := G.ufGrowRound st
    ∃ p' : Partition n,
      G.RoundInv ε₀ σ p' st' ∧
      G.supportToHalfEdges st'.sup = G.syncGrowStep (G.supportToHalfEdges st.sup) σ ∧
      (st.oddRoots ≠ [] → supportRemaining st'.sup < supportRemaining st.sup) := by
  dsimp only [ufGrowRound]
  have hsyn_class : ∀ u : Fin n,
      G.clusterSyndrome (G.supportToHalfEdges st.sup) σ (.inl u) = σ ∩ p.classOf u := by
    intro u
    ext v
    rw [mem_clusterSyndrome_iff, Finset.mem_inter, Partition.mem_classOf, hinv.part_eq,
      halfEdgeGraph_reachable_inl_iff]
  have hodd_roots : ∀ r ∈ st.oddRoots, ufRoot st.uf r = r := fun r hr =>
    (hinv.oddRoots_mem r).mp hr |>.1
  obtain ⟨hcoreF, hufF, hszF, hparF, hsupF, hoddF, hopsF, hprF, hfusF, hruF, hblF, hgrF⟩ :=
    step1_flatten_spec hinv.core st.oddRoots hinv.oddRoots_nodup hodd_roots
  set stFlat := st.oddRoots.foldl (fun cur r =>
    let b := cur.boundary r
    let xs := b.toList
    { cur with
      boundary := Function.update cur.boundary r (BList.chunk xs)
      appendScans := cur.appendScans + b.numAppends
      growCount := fun v => if v ∈ xs then cur.growCount v + 1 else cur.growCount v }) st
  let vs := st.oddRoots.flatMap fun r => (st.boundary r).toList
  have hvs_nodup : vs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun r hr => hinv.core.boundary_nodup r (hodd_roots r hr), ?_⟩
    exact hinv.oddRoots_nodup.imp_of_mem fun {r₁ r₂} hr₁ hr₂ hne => by
      intro v hv₁ hv₂
      have h1 := hinv.core.boundary_sub r₁ (hodd_roots r₁ hr₁) v hv₁
      have h2 := hinv.core.boundary_sub r₂ (hodd_roots r₂ hr₂) v hv₂
      apply hne
      rw [← hodd_roots r₁ hr₁, ← hodd_roots r₂ hr₂, ufRoot_eq_iff_rel hinv.core.rep]
      exact p.trans h1 (p.symm h2)
  have hvs_mem_iff : ∀ v : Fin n, v ∈ vs ↔
      Odd (G.clusterSyndrome (G.supportToHalfEdges st.sup) σ (.inl v)).card ∧
        G.isBoundaryVertex st.sup v = true := by
    intro v
    simp only [vs, List.mem_flatMap, hsyn_class]
    constructor
    · rintro ⟨r, hr, hvr⟩
      obtain ⟨hrr, hpar, _⟩ := (hinv.oddRoots_mem r).mp hr
      have hrel := hinv.core.boundary_sub r hrr v hvr
      have hbnd := hinv.boundary_odd_exact r hr v hvr
      have hceq : p.classOf v = p.classOf r := Partition.classOf_eq_iff.mpr (p.symm hrel)
      rw [hceq]
      rw [hinv.core.parity_eq r hrr] at hpar
      exact ⟨of_decide_eq_true hpar, hbnd⟩
    · rintro ⟨hodd, hbnd⟩
      let r := ufRoot st.uf v
      have hrr : ufRoot st.uf r = r := ufRoot_idempotent st.uf v
      have hrel : p.rel r v = true := by rw [← ufRoot_eq_iff_rel hinv.core.rep, hrr]
      have hceq : p.classOf r = p.classOf v := Partition.classOf_eq_iff.mpr hrel
      have hvr : v ∈ (st.boundary r).toList := hinv.boundary_sup r hrr v hrel hbnd
      have hpar : st.parity r = true := by
        rw [hinv.core.parity_eq r hrr, hceq]; exact decide_eq_true hodd
      exact ⟨r, (hinv.oddRoots_mem r).mpr ⟨hrr, hpar, ⟨v, hrel, hbnd⟩⟩, hvr⟩
  rcases hgrow_def : growVerticesSupport G.incEdgesOf st.sup vs with ⟨sup', fus⟩
  have hgrow_spec := G.growVerticesSupport_spec G.incEdgesOf G.incEdgesOf_nodup G.mem_incEdgesOf_iff
    st.sup hinv.validSup vs hvs_nodup
  rw [hgrow_def] at hgrow_spec
  dsimp only at hgrow_spec
  obtain ⟨hval', hprog', hne_unocc', hgrown_ne', huntouched', _, _, hfus_iff, hfus_nd⟩ := hgrow_spec
  have hH_sync : G.supportToHalfEdges sup' = G.syncGrowStep (G.supportToHalfEdges st.sup) σ := by
    have h0 := G.supportToHalfEdges_growVerticesSupport_eq_syncGrowStep G.incEdgesOf
      G.incEdgesOf_nodup G.mem_incEdgesOf_iff hinv.validSup hvs_nodup hvs_mem_iff
    rw [hgrow_def] at h0
    exact h0
  have hgrown_mono : ∀ e : E, st.sup e = .grown → sup' e = .grown := fun e hg =>
    SupportState.eq_grown_of_progress_ge_two (by simpa [hg] using hprog' e)
  have hbnd_mono : ∀ v : Fin n,
      G.isBoundaryVertex sup' v = true → G.isBoundaryVertex st.sup v = true := by
    intro v hv
    rw [isBoundaryVertex_eq_true_iff] at hv ⊢
    obtain ⟨e, hve, hne⟩ := hv
    exact ⟨e, hve, fun hg => hne (hgrown_mono e hg)⟩
  let stGrown : UFDecoderState n E :=
    { stFlat with
      sup := sup'
      fusionEdgesProcessed := stFlat.fusionEdgesProcessed + fus.length }
  have hcoreG : G.CoreInv σ p stGrown :=
    ⟨hcoreF.rep, hcoreF.size_eq, hcoreF.parity_eq, hcoreF.boundary_nonroot,
      hcoreF.boundary_nodup, hcoreF.boundary_sub, hcoreF.uf_pot, hcoreF.append_eq, hcoreF.merges_eq⟩
  let p' := fus.foldl (fun q e => q.merge (G.edgeEndpoints e).1 (G.edgeEndpoints e).2) p
  set stFused := fus.foldl (G.ufMergeEdge) stGrown
  obtain ⟨hcoreFus, hsupFus, _, hopsFus, hgrFus, hprFus, hfusFus, hruFus, hbndFus⟩ :=
    foldl_ufMergeEdge_spec fus hcoreG
  set stRoots := ufDedupeOddRoots stFused st.oddRoots
  obtain ⟨hcoreR, hsupR, hbndR, hparR, hopsR, hruR, hgrR, hprR, hfusR, hrootR, hoddR_nd,
      hoddR_mem⟩ := ufDedupeOddRoots_spec hcoreFus st.oddRoots
  have hoddR_isRoot : ∀ r ∈ stRoots.oddRoots, ufRoot stRoots.uf r = r := by
    intro r hr
    obtain ⟨⟨u, _, hu⟩, _⟩ := (hoddR_mem r).mp hr
    rw [hrootR r, ← hu, ufRoot_idempotent]
  set st' := G.ufPruneOddRoots stRoots stRoots.oddRoots
  obtain ⟨hcore', huf', hsup', hpar', hops', hgr', hfus', hru', hbl', hpr', hodd'_nd, hodd'_mem⟩ :=
    ufPruneOddRoots_spec hcoreR stRoots.oddRoots hoddR_nd hoddR_isRoot
  have hsup'_eq : st'.sup = sup' := hsup'.trans (hsupR.trans hsupFus)
  have hroot_st'_eq : ∀ i : Fin n, ufRoot st'.uf i = ufRoot stFused.uf i := fun i => by
    rw [huf', hrootR i]
  have hp_sub_p' : ∀ a b : Fin n, p.rel a b = true → p'.rel a b = true := fun a b hab =>
    (rel_foldl_merge_iff_eqvGen fus p a b).mpr (Relation.EqvGen.rel a b (Or.inl hab))
  -- Exact boundary-membership union before pruning.
  have hbndR_any_iff : ∀ v : Fin n,
      (∃ r : Fin n, ufRoot stRoots.uf r = r ∧ v ∈ (stRoots.boundary r).toList) ↔
        ∃ r : Fin n, ufRoot st.uf r = r ∧ v ∈ (st.boundary r).toList := by
    intro v
    have h1 : (∃ r : Fin n, ufRoot stRoots.uf r = r ∧ v ∈ (stRoots.boundary r).toList) ↔
        ∃ r : Fin n, ufRoot stFused.uf r = r ∧ v ∈ (stFused.boundary r).toList :=
      exists_congr fun r => by rw [hrootR r, hbndR]
    have h2 : (∃ r : Fin n, ufRoot stGrown.uf r = r ∧ v ∈ (stGrown.boundary r).toList) ↔
        ∃ r : Fin n, ufRoot st.uf r = r ∧ v ∈ (st.boundary r).toList :=
      exists_congr fun r => by simp [stGrown, hufF, hblF]
    exact h1.trans ((hbndFus v).trans h2)
  have hbndR_sup : ∀ r : Fin n, ufRoot stRoots.uf r = r → ∀ v : Fin n,
      p'.rel r v = true → G.isBoundaryVertex sup' v = true → v ∈ (stRoots.boundary r).toList := by
    intro r hr_root v hrel' hbnd'
    have hbnd0 := hbnd_mono v hbnd'
    let r₀ := ufRoot st.uf v
    have hr0_root : ufRoot st.uf r₀ = r₀ := ufRoot_idempotent st.uf v
    have hr0_rel : p.rel r₀ v = true := by rw [← ufRoot_eq_iff_rel hinv.core.rep, hr0_root]
    have hv0 : v ∈ (st.boundary r₀).toList := hinv.boundary_sup r₀ hr0_root v hr0_rel hbnd0
    obtain ⟨r₁, hr1_root, hvr1⟩ := (hbndR_any_iff v).mpr ⟨r₀, hr0_root, hv0⟩
    have hr1_rel : p'.rel r₁ v = true := hcoreR.boundary_sub r₁ hr1_root v hvr1
    have hrr1 : r₁ = r := by
      rw [← hr_root, ← hr1_root, ufRoot_eq_iff_rel hcoreR.rep]
      exact p'.trans hr1_rel (p'.symm hrel')
    rwa [← hrr1]
  -- Partition `p'` matches `erasureGraph (fullEdges (supportToHalfEdges sup'))`.
  have hpart'_eq : ∀ u v : Fin n,
      p'.rel u v = true ↔
        (G.erasureGraph (G.fullEdges (G.supportToHalfEdges st'.sup))).Reachable u v := by
    intro u v
    rw [hsup'_eq, fullEdges_supportToHalfEdges, rel_foldl_merge_iff_eqvGen,
      ← eqvGen_erasureGraph_iff_reachable]
    constructor
    · intro h
      induction h with
      | rel a b hab =>
        rcases hab with hpab | ⟨e, he_fus, hend⟩
        · have hreach := (hinv.part_eq a b).mp hpab
          rw [fullEdges_supportToHalfEdges] at hreach
          have hsub : (Finset.univ.filter fun e : E ↦ st.sup e = .grown) ⊆
              (Finset.univ.filter fun e : E ↦ sup' e = .grown) := fun e he => by
            rw [Finset.mem_filter] at he ⊢
            exact ⟨Finset.mem_univ _, hgrown_mono e he.2⟩
          exact (eqvGen_erasureGraph_iff_reachable G _ a b).mpr
            (hreach.mono (G.erasureGraph_mono hsub))
        · have hg' : sup' e = .grown := ((hfus_iff e).mp he_fus).2
          exact Relation.EqvGen.rel a b
            (Or.inr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'⟩, hend⟩)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    · intro h
      induction h with
      | rel a b hab =>
        rcases hab with rfl | ⟨e, he_g, hend⟩
        · exact Relation.EqvGen.refl _
        · have hg' : sup' e = .grown := (Finset.mem_filter.mp he_g).2
          by_cases hg0 : st.sup e = .grown
          · have hreach : (G.erasureGraph
                (G.fullEdges (G.supportToHalfEdges st.sup))).Reachable a b := by
              rw [fullEdges_supportToHalfEdges]
              exact SimpleGraph.Adj.reachable ((G.erasureGraph_adj _).mpr
                ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg0⟩, hend⟩)
            exact Relation.EqvGen.rel a b (Or.inl ((hinv.part_eq a b).mpr hreach))
          · exact Relation.EqvGen.rel a b (Or.inr ⟨e, (hfus_iff e).mpr ⟨hg0, hg'⟩, hend⟩)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  -- Key field counts.
  have hgr'_eq : ∀ v : Fin n, st'.growCount v = st.growCount v +
      if ∃ r ∈ st.oddRoots, v ∈ (st.boundary r).toList then 1 else 0 := fun v => by
    rw [hgr', hgrR, hgrFus]
    exact hgrF v
  have hpr'_eq : ∀ v : Fin n, st'.pruneCount v = st.pruneCount v +
      if ∃ r ∈ stRoots.oddRoots, v ∈ (stRoots.boundary r).toList then 1 else 0 := fun v => by
    rw [hpr' v, hprR, hprFus]
    change stFlat.pruneCount v + _ = _
    rw [hprF]
  have hfus'_eq : st'.fusionEdgesProcessed = st.fusionEdgesProcessed + fus.length := by
    rw [hfus', hfusR, hfusFus]
    change stFlat.fusionEdgesProcessed + fus.length = _
    rw [hfusF]
  have hru'_eq : st'.rootUpdates = st.rootUpdates + st.oddRoots.length := by
    rw [hru', hruR, hruFus]
    change stFlat.rootUpdates + st.oddRoots.length = _
    rw [hruF]
  have hops'_eq : st'.ufOps = st.ufOps + 4 * fus.length + st.oddRoots.length := by
    rw [hops', hopsR, hopsFus]
    change stFlat.ufOps + 4 * fus.length + st.oddRoots.length = _
    rw [hopsF]
  refine ⟨p', ?_, hsup'_eq ▸ hH_sync, ?_⟩
  · refine ⟨hcore', hsup'_eq ▸ hval', ?_, hpart'_eq, ?_, ?_, hodd'_nd, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · -- `sup_init`
      intro e he
      rw [hsup'_eq]
      exact hgrown_mono e (hinv.sup_init e he)
    · -- `boundary_sup`
      intro r hr' v hrel' hbnd'
      rw [hsup'_eq] at hbnd'
      have hrR : ufRoot stRoots.uf r = r := by rwa [huf'] at hr'
      have hvR := hbndR_sup r hrR v hrel' hbnd'
      rw [hbl' r]
      split_ifs
      · rw [List.mem_filter, hsupR, hsupFus]
        exact ⟨hvR, hbnd'⟩
      · exact hvR
    · -- `boundary_odd_exact`
      intro r hr v hv
      have hrR : r ∈ stRoots.oddRoots := ((hodd'_mem r).mp hr).1
      rw [hbl' r] at hv
      simp only [hrR, ↓reduceIte, List.mem_filter] at hv
      rw [hsup'_eq]
      simpa [hsupR, hsupFus] using hv.2
    · -- `oddRoots_mem`
      intro r
      rw [hodd'_mem r]
      constructor
      · rintro ⟨hrR, hne⟩
        obtain ⟨⟨u, _, hu⟩, hparFus⟩ := (hoddR_mem r).mp hrR
        have hr_root : ufRoot st'.uf r = r := by rw [hroot_st'_eq r, ← hu, ufRoot_idempotent]
        have hpar_r : st'.parity r = true := by rw [hpar', hparR]; exact hparFus
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
        rw [List.mem_filter] at hv
        refine ⟨hr_root, hpar_r, v, hcoreR.boundary_sub r (hoddR_isRoot r hrR) v hv.1, ?_⟩
        rw [hsup'_eq]
        simpa [hsupR, hsupFus] using hv.2
      · rintro ⟨hr_root, hpar_r, ⟨v, hrel', hbnd'⟩⟩
        rw [hsup'_eq] at hbnd'
        have hparFus : stFused.parity r = true := by rwa [hpar', hparR] at hpar_r
        have hrFus : ufRoot stFused.uf r = r := by rwa [hroot_st'_eq r] at hr_root
        have hrR_root : ufRoot stRoots.uf r = r := by rwa [huf'] at hr_root
        -- Show `∃ u ∈ st.oddRoots, ufRoot stFused.uf u = r`.
        have hex_odd : ∃ u ∈ st.oddRoots, ufRoot stFused.uf u = r := by
          by_cases hmerged : ∃ w : Fin n, p'.rel r w = true ∧ ¬ p.rel r w = true
          · obtain ⟨w, hrw', hnot_rw⟩ := hmerged
            have heqv := (rel_foldl_merge_iff_eqvGen fus p r w).mp hrw'
            rcases eqvGen_merge_or_edge heqv with hrw | ⟨e, he_fus, a, b, hend, hra', hrb'⟩
            · exact False.elim (hnot_rw hrw)
            · obtain ⟨hne_g, hg'⟩ := (hfus_iff e).mp he_fus
              have hne_sup : sup' e ≠ st.sup e := fun heq => hne_g (heq ▸ hg')
              have hex_vs : ∃ x ∈ vs, x ∈ G.ends e := by
                by_contra hno
                push Not at hno
                exact hne_sup (huntouched' e hno)
              obtain ⟨x, hx_vs, hxe⟩ := hex_vs
              rw [hend, Sym2.mem_iff] at hxe
              have hrx' : p'.rel r x = true := hxe.elim (fun h => h ▸ hra') (fun h => h ▸ hrb')
              obtain ⟨u, hu_odd, hxu⟩ := List.mem_flatMap.mp hx_vs
              have hux : p.rel u x = true := hinv.core.boundary_sub u (hodd_roots u hu_odd) x hxu
              have hru' : p'.rel u r = true := p'.trans (hp_sub_p' u x hux) (p'.symm hrx')
              refine ⟨u, hu_odd, ?_⟩
              rw [← hrFus, ufRoot_eq_iff_rel hcoreFus.rep]
              exact hru'
          · push Not at hmerged
            have hclass_eq : p'.classOf r = p.classOf r := by
              ext w
              simp only [Partition.mem_classOf]
              exact ⟨hmerged w, hp_sub_p' r w⟩
            have hrv : p.rel r v = true := hmerged v hrel'
            have hbnd0 : G.isBoundaryVertex st.sup v = true := hbnd_mono v hbnd'
            let u := ufRoot st.uf r
            have hu_root : ufRoot st.uf u = u := ufRoot_idempotent st.uf r
            have hur : p.rel u r = true := by rw [← ufRoot_eq_iff_rel hinv.core.rep, hu_root]
            have huv : p.rel u v = true := p.trans hur hrv
            have hclass_u : p.classOf u = p'.classOf r := by
              rw [hclass_eq, Partition.classOf_eq_iff]; exact hur
            have hodd_r : Odd (σ ∩ p'.classOf r).card := by
              rw [hcore'.parity_eq r hr_root] at hpar_r
              exact of_decide_eq_true hpar_r
            have hpar_u : st.parity u = true := by
              rw [hinv.core.parity_eq u hu_root, hclass_u]
              exact decide_eq_true hodd_r
            have hu_odd : u ∈ st.oddRoots :=
              (hinv.oddRoots_mem u).mpr ⟨hu_root, hpar_u, ⟨v, huv, hbnd0⟩⟩
            refine ⟨u, hu_odd, ?_⟩
            rw [← hrFus, ufRoot_eq_iff_rel hcoreFus.rep]
            exact hp_sub_p' u r hur
        refine ⟨(hoddR_mem r).mpr ⟨hex_odd, hparFus⟩, ?_⟩
        have hvR := hbndR_sup r hrR_root v hrel' hbnd'
        apply List.ne_nil_of_mem (a := v)
        rw [List.mem_filter, hsupR, hsupFus]
        exact ⟨hvR, hbnd'⟩
    · -- `fusion_eq`
      rw [hfus'_eq, hsup'_eq]
      let A := Finset.univ.filter fun e : E ↦ st.sup e ≠ .grown
      let B := Finset.univ.filter fun e : E ↦ sup' e ≠ .grown
      have hBA : B ⊆ A := fun e he => by
        rw [Finset.mem_filter] at he ⊢
        exact ⟨Finset.mem_univ _, fun hg => he.2 (hgrown_mono e hg)⟩
      have hsdiff : A \ B = fus.toFinset := by
        ext e
        simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          not_not, List.mem_toFinset, hfus_iff]
      have hcard_fus : fus.toFinset.card = fus.length := List.toFinset_card_of_nodup hfus_nd
      have hcardA : B.card + fus.length = A.card := by
        rw [← hcard_fus, ← hsdiff, Finset.card_sdiff_of_subset hBA]
        have hle := Finset.card_le_card hBA
        omega
      have hf0 := hinv.fusion_eq
      change st.fusionEdgesProcessed + A.card = _ at hf0
      change st.fusionEdgesProcessed + fus.length + B.card = _
      omega
    · -- `ufOps_eq`
      rw [hops'_eq, hfus'_eq, hru'_eq]
      have ho0 := hinv.ufOps_eq
      omega
    · -- `rootUpdates_le`
      rw [hru'_eq]
      have hsum_gr : ∑ v : Fin n, st'.growCount v =
          (∑ v : Fin n, st.growCount v) +
            (Finset.univ.filter fun v : Fin n ↦
              ∃ r ∈ st.oddRoots, v ∈ (st.boundary r).toList).card := by
        simp only [hgr'_eq, Finset.sum_add_distrib, Finset.card_filter]
      rw [hsum_gr]
      have hcard_le : st.oddRoots.length ≤
          (Finset.univ.filter fun v : Fin n ↦
            ∃ r ∈ st.oddRoots, v ∈ (st.boundary r).toList).card := by
        rw [← List.toFinset_card_of_nodup hinv.oddRoots_nodup]
        have hex_v : ∀ r ∈ st.oddRoots.toFinset,
            ∃ v : Fin n, v ∈ (st.boundary r).toList := fun r hr => by
          rw [List.mem_toFinset] at hr
          obtain ⟨hrr, _, ⟨v, hrel, hbnd⟩⟩ := (hinv.oddRoots_mem r).mp hr
          exact ⟨v, hinv.boundary_sup r hrr v hrel hbnd⟩
        let f : Fin n → Fin n := fun r =>
          if hr : r ∈ st.oddRoots.toFinset then (hex_v r hr).choose else r
        apply Finset.card_le_card_of_injOn f
        · intro r hr
          rw [Finset.mem_coe] at hr
          simp only [f, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [dite_eq_left_of_eq_true (eq_true hr)]
          exact ⟨r, List.mem_toFinset.mp hr, (hex_v r hr).choose_spec⟩
        · intro r₁ hr₁ r₂ hr₂ heq
          rw [Finset.mem_coe] at hr₁ hr₂
          dsimp only [f] at heq
          rw [dite_eq_left_of_eq_true (eq_true hr₁), dite_eq_left_of_eq_true (eq_true hr₂)] at heq
          have hr₁' := List.mem_toFinset.mp hr₁
          have hr₂' := List.mem_toFinset.mp hr₂
          have hv₁ := (hex_v r₁ hr₁).choose_spec
          have hv₂ := heq ▸ (hex_v r₂ hr₂).choose_spec
          have h1 := hinv.core.boundary_sub r₁ (hodd_roots r₁ hr₁') _ hv₁
          have h2 := hinv.core.boundary_sub r₂ (hodd_roots r₂ hr₂') _ hv₂
          rw [← hodd_roots r₁ hr₁', ← hodd_roots r₂ hr₂', ufRoot_eq_iff_rel hinv.core.rep]
          exact p.trans h1 (p.symm h2)
      have hru0 := hinv.rootUpdates_le
      omega
    · -- `grow_le_two`
      intro v
      rw [hgr'_eq v]
      by_cases hv : ∃ r ∈ st.oddRoots, v ∈ (st.boundary r).toList
      · simp only [hv, ↓reduceIte]
        have hv_vs : v ∈ vs := List.mem_flatMap.mpr hv
        have hbnd := ((hvs_mem_iff v).mp hv_vs).2
        rw [isBoundaryVertex_eq_true_iff] at hbnd
        obtain ⟨e, hve, hne⟩ := hbnd
        have hlt : st.growCount v < 2 := by
          by_contra hge
          exact hne (hinv.grow_two_grown v (by omega) e hve)
        omega
      · simp only [hv, ↓reduceIte, add_zero]
        exact hinv.grow_le_two v
    · -- `grow_one_ne_unocc`
      intro v hv e hve
      rw [hsup'_eq]
      rw [hgr'_eq v] at hv
      by_cases h1 : 1 ≤ st.growCount v
      · have hne0 := hinv.grow_one_ne_unocc v h1 e hve
        intro hun
        have hp := hprog' e
        rw [hun, SupportState.progress_unoccupied] at hp
        cases h0 : st.sup e with
        | unoccupied => exact hne0 h0
        | halfGrown _ => simp [h0] at hp
        | grown => simp [h0] at hp
      · have hvs_v : v ∈ vs := by
          by_contra hnot
          have hnot' : ¬ ∃ r ∈ st.oddRoots, v ∈ (st.boundary r).toList := fun h =>
            hnot (List.mem_flatMap.mpr h)
          simp only [hnot', ↓reduceIte, add_zero] at hv
          omega
        exact hne_unocc' e v hvs_v hve
    · -- `grow_two_grown`
      intro v hv e hve
      rw [hsup'_eq]
      rw [hgr'_eq v] at hv
      by_cases h2 : 2 ≤ st.growCount v
      · exact hgrown_mono e (hinv.grow_two_grown v h2 e hve)
      · have hvs_v : v ∈ vs := by
          by_contra hnot
          have hnot' : ¬ ∃ r ∈ st.oddRoots, v ∈ (st.boundary r).toList := fun h =>
            hnot (List.mem_flatMap.mpr h)
          simp only [hnot', ↓reduceIte, add_zero] at hv
          omega
        have h1 : 1 ≤ st.growCount v := by
          split_ifs at hv <;> omega
        exact hgrown_ne' e (hinv.grow_one_ne_unocc v h1 e hve) ⟨v, hvs_v, hve⟩
    · -- `prune_pot`
      intro v
      have hp0 := hinv.prune_pot v
      rw [hpr'_eq v, hgr'_eq v]
      by_cases hscan : ∃ r ∈ stRoots.oddRoots, v ∈ (stRoots.boundary r).toList
      · obtain ⟨r₁, hr1_odd, hvr1⟩ := hscan
        have hr1_root : ufRoot stRoots.uf r₁ = r₁ := hoddR_isRoot r₁ hr1_odd
        have hinAny0 : ∃ r : Fin n, ufRoot st.uf r = r ∧ v ∈ (st.boundary r).toList :=
          (hbndR_any_iff v).mp ⟨r₁, hr1_root, hvr1⟩
        simp only [hinAny0, ↓reduceIte, add_zero] at hp0
        have hscan_ex : ∃ r ∈ stRoots.oddRoots, v ∈ (stRoots.boundary r).toList :=
          ⟨r₁, hr1_odd, hvr1⟩
        simp only [hscan_ex, ↓reduceIte]
        by_cases hbv : G.isBoundaryVertex sup' v = true
        · have hv_filt :
              v ∈ (stRoots.boundary r₁).toList.filter (G.isBoundaryVertex stRoots.sup) := by
            rw [List.mem_filter, hsupR, hsupFus]
            exact ⟨hvr1, hbv⟩
          have hr1_odd' : r₁ ∈ st'.oddRoots :=
            (hodd'_mem r₁).mpr ⟨hr1_odd, List.ne_nil_of_mem hv_filt⟩
          have hv_bnd' : v ∈ (st'.boundary r₁).toList := by
            rw [hbl' r₁]; simp only [hr1_odd, ↓reduceIte]; exact hv_filt
          have hinOdd' : ∃ r ∈ st'.oddRoots, v ∈ (st'.boundary r).toList := ⟨r₁, hr1_odd', hv_bnd'⟩
          simp only [hinOdd', ↓reduceIte]
          omega
        · have hnotAny' : ¬ ∃ r : Fin n, ufRoot st'.uf r = r ∧ v ∈ (st'.boundary r).toList := by
            rintro ⟨r₂, hr2_root, hvr2⟩
            have hrel2 : p'.rel r₂ v = true := hcore'.boundary_sub r₂ hr2_root v hvr2
            have hrel1 : p'.rel r₁ v = true := hcoreR.boundary_sub r₁ hr1_root v hvr1
            have hr1_root' : ufRoot st'.uf r₁ = r₁ := by rw [huf']; exact hr1_root
            have heq : r₂ = r₁ := by
              rw [← hr2_root, ← hr1_root', ufRoot_eq_iff_rel hcore'.rep]
              exact p'.trans hrel2 (p'.symm hrel1)
            subst heq
            rw [hbl' r₂] at hvr2
            simp only [hr1_odd, ↓reduceIte, List.mem_filter, hsupR, hsupFus] at hvr2
            exact hbv hvr2.2
          simp only [hnotAny', ↓reduceIte]
          omega
      · simp only [hscan, ↓reduceIte, add_zero]
        have himp : (∃ r : Fin n, ufRoot st'.uf r = r ∧ v ∈ (st'.boundary r).toList) →
            ∃ r : Fin n, ufRoot st.uf r = r ∧ v ∈ (st.boundary r).toList := by
          rintro ⟨r₂, hr2_root, hvr2⟩
          apply (hbndR_any_iff v).mp
          refine ⟨r₂, by rwa [huf'] at hr2_root, ?_⟩
          rw [hbl' r₂] at hvr2
          split_ifs at hvr2
          · exact (List.mem_filter.mp hvr2).1
          · exact hvr2
        by_cases hin0 : ∃ r : Fin n, ufRoot st.uf r = r ∧ v ∈ (st.boundary r).toList
        · simp only [hin0, ↓reduceIte, add_zero] at hp0; omega
        · have hnot' : ¬ ∃ r : Fin n, ufRoot st'.uf r = r ∧ v ∈ (st'.boundary r).toList :=
            fun h => hin0 (himp h)
          simp only [hin0, hnot', ↓reduceIte] at hp0 ⊢
          omega
  · -- Strict progress: `st.oddRoots ≠ [] → supportRemaining st'.sup < supportRemaining st.sup`.
    intro hne_odd
    rw [hsup'_eq]
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne_odd
    obtain ⟨hrr, _, ⟨v, hrel, hbnd⟩⟩ := (hinv.oddRoots_mem r).mp hr
    have hvr : v ∈ (st.boundary r).toList := hinv.boundary_sup r hrr v hrel hbnd
    have hv_vs : v ∈ vs := List.mem_flatMap.mpr ⟨r, hr, hvr⟩
    rw [isBoundaryVertex_eq_true_iff] at hbnd
    obtain ⟨e₀, hve₀, hne_g⟩ := hbnd
    have hlt_e₀ : (st.sup e₀).progress < (sup' e₀).progress := by
      cases h0 : st.sup e₀ with
      | unoccupied =>
        have hne1 := hne_unocc' e₀ v hv_vs hve₀
        cases h1 : sup' e₀ with
        | unoccupied => exact False.elim (hne1 h1)
        | halfGrown _ => simp
        | grown => simp
      | halfGrown _ =>
        have hg1 := hgrown_ne' e₀ (by simp [h0]) ⟨v, hv_vs, hve₀⟩
        simp [hg1]
      | grown => exact False.elim (hne_g h0)
    have hsum_lt : ∑ e : E, (st.sup e).progress < ∑ e : E, (sup' e).progress :=
      Finset.sum_lt_sum (fun e _ => hprog' e) ⟨e₀, Finset.mem_univ e₀, hlt_e₀⟩
    have hle' := sum_progress_le sup'
    dsimp only [supportRemaining]
    omega

/-! ### Exact Equivalence Between Algorithm 2 and Algorithm 1 (`ufValidateAux_spec`) -/

/-- Under `ValidSupport sup`, the number of grown half-edges equals `∑ e, (sup e).progress`. -/
theorem card_supportToHalfEdges [Fintype E]
    (G : GraphCSSCode (Fin n) E F) {sup : E → SupportState (Fin n)}
    (hvalid : G.ValidSupport sup) :
    (G.supportToHalfEdges sup).card = ∑ e : E, (sup e).progress := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := G.supportToHalfEdges sup) (t := (Finset.univ : Finset E))
    (f := HalfEdge.edge) (fun _ _ => Finset.mem_univ _)
  rw [hfib]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases hse : sup e with
  | unoccupied =>
    have hemp : (G.supportToHalfEdges sup).filter (fun h => h.edge = e) = ∅ := by
      ext h
      simp only [Finset.mem_filter, mem_supportToHalfEdges_iff, Finset.notMem_empty, iff_false,
        not_and]
      rintro (hg | hhg) rfl
      · rw [hse] at hg; cases hg
      · rw [hse] at hhg; cases hhg
    simp [hemp]
  | halfGrown origin =>
    have hmem : origin ∈ G.ends e := hvalid.mem_ends hse
    have hsing : (G.supportToHalfEdges sup).filter (fun h => h.edge = e) =
        {⟨e, origin, hmem⟩} := by
      ext h
      simp only [Finset.mem_filter, mem_supportToHalfEdges_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hg | hhg, rfl⟩
        · rw [hse] at hg; cases hg
        · rw [hse] at hhg
          cases h
          simp only [HalfEdge.mk.injEq, true_and]
          exact (SupportState.halfGrown.inj hhg).symm
      · rintro rfl
        exact ⟨Or.inr hse, rfl⟩
    simp [hsing]
  | grown =>
    obtain ⟨u, w, huw, hend⟩ := G.exists_distinct_ends e
    have hu : u ∈ G.ends e := hend ▸ Sym2.mem_mk_left u w
    have hw : w ∈ G.ends e := hend ▸ Sym2.mem_mk_right u w
    have hpair : (G.supportToHalfEdges sup).filter (fun h => h.edge = e) =
        {⟨e, u, hu⟩, ⟨e, w, hw⟩} := by
      ext h
      simp only [Finset.mem_filter, mem_supportToHalfEdges_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl⟩
        have hmem_v : h.vertex ∈ s(u, w) := hend ▸ h.mem_ends
        rcases Sym2.mem_iff.mp hmem_v with hv | hv
        · left; cases h; simp only [HalfEdge.mk.injEq, true_and]; exact hv
        · right; cases h; simp only [HalfEdge.mk.injEq, true_and]; exact hv
      · rintro (rfl | rfl) <;> exact ⟨Or.inl hse, rfl⟩
    have hne : (⟨e, u, hu⟩ : HalfEdge G) ≠ ⟨e, w, hw⟩ := fun h =>
      huw (by injection h)
    rw [hpair, Finset.card_pair hne, SupportState.progress_grown]

/-- Full invariant and functional equivalence of the Algorithm 2 while-loop `ufValidateAux`:
preserves `RoundInv`, terminates with `oddRoots = []`, and produces the exact same half-edge set
as Algorithm 1's `syncValidateAux`. -/
theorem ufValidateAux_spec [Fintype E] [DecidableEq E]
    {G : GraphCSSCode (Fin n) E F} {ε₀ : Finset E} {σ : Finset (Fin n)} {p : Partition n}
    {st : UFDecoderState n E} (hinv : G.RoundInv ε₀ σ p st) :
    let stFin := G.ufValidateAux st
    (∃ pFin : Partition n, G.RoundInv ε₀ σ pFin stFin) ∧
    stFin.oddRoots = [] ∧
    G.supportToHalfEdges stFin.sup = G.syncValidateAux σ (G.supportToHalfEdges st.sup) := by
  suffices haux : ∀ k (st : UFDecoderState n E) (p : Partition n),
      supportRemaining st.sup = k →
      G.RoundInv ε₀ σ p st →
      let stFin := G.ufValidateAux st
      (∃ pFin : Partition n, G.RoundInv ε₀ σ pFin stFin) ∧
      stFin.oddRoots = [] ∧
      G.supportToHalfEdges stFin.sup = G.syncValidateAux σ (G.supportToHalfEdges st.sup) from
    haux _ st p rfl hinv
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro st p hk hinv
    by_cases hemp : st.oddRoots = []
    · have huf : G.ufValidateAux st = st := by
        rw [ufValidateAux]
        simp [hemp]
      rw [huf]
      -- When `st.oddRoots = []`, no odd cluster has a boundary vertex, so `syncGrowStep H σ = H`.
      have hvs_empty : ∀ v : Fin n, v ∈ ([] : List (Fin n)) ↔
          Odd (G.clusterSyndrome (G.supportToHalfEdges st.sup) σ (.inl v)).card ∧
            G.isBoundaryVertex st.sup v = true := by
        intro v
        simp only [List.not_mem_nil, false_iff, not_and]
        intro hodd hbnd
        let r := ufRoot st.uf v
        have hrr : ufRoot st.uf r = r := ufRoot_idempotent st.uf v
        have hrel : p.rel r v = true := by rw [← ufRoot_eq_iff_rel hinv.core.rep, hrr]
        have hsyn :
            G.clusterSyndrome (G.supportToHalfEdges st.sup) σ (.inl v) = σ ∩ p.classOf r := by
          ext w
          rw [mem_clusterSyndrome_iff, Finset.mem_inter, Partition.mem_classOf, hinv.part_eq,
            halfEdgeGraph_reachable_inl_iff]
          constructor
          · rintro ⟨hw, hreach⟩
            exact ⟨hw, ((hinv.part_eq r v).mp hrel).trans hreach⟩
          · rintro ⟨hw, hrw⟩
            exact ⟨hw, ((hinv.part_eq r v).mp hrel).symm.trans hrw⟩
        rw [hsyn] at hodd
        have hpar : st.parity r = true := by
          rw [hinv.core.parity_eq r hrr]; exact decide_eq_true hodd
        have hmem : r ∈ st.oddRoots := (hinv.oddRoots_mem r).mpr ⟨hrr, hpar, ⟨v, hrel, hbnd⟩⟩
        rw [hemp] at hmem
        simp at hmem
      have hsync_eq := G.supportToHalfEdges_growVerticesSupport_eq_syncGrowStep
        G.incEdgesOf G.incEdgesOf_nodup G.mem_incEdgesOf_iff hinv.validSup List.nodup_nil hvs_empty
      have hunt := (G.growVerticesSupport_spec G.incEdgesOf G.incEdgesOf_nodup
        G.mem_incEdgesOf_iff st.sup hinv.validSup [] List.nodup_nil).2.2.2.2.1
      have hsup_eq : (growVerticesSupport G.incEdgesOf st.sup []).1 = st.sup := by
        funext e; exact hunt e (fun _ h => by simp at h)
      have hsync_fix : G.syncGrowStep (G.supportToHalfEdges st.sup) σ =
          G.supportToHalfEdges st.sup := by
        rw [← hsync_eq, hsup_eq]
      have hsync_aux : G.syncValidateAux σ (G.supportToHalfEdges st.sup) =
          G.supportToHalfEdges st.sup :=
        syncValidateAux_eq_self (by rw [hsync_fix]; exact lt_irrefl _)
      exact ⟨⟨p, hinv⟩, hemp, hsync_aux.symm⟩
    · have hisEmpty : st.oddRoots.isEmpty = false := by
        cases h : st.oddRoots with
        | nil => exact False.elim (hemp h)
        | cons _ _ => rfl
      obtain ⟨p', hinv', hsync, hdec⟩ := ufGrowRound_roundInv hinv
      have hdec' := hdec hemp
      have huf : G.ufValidateAux st = G.ufValidateAux (G.ufGrowRound st) := by
        rw [ufValidateAux]
        simp only [hisEmpty, Bool.false_eq_true, ↓reduceIte, hdec', ↓reduceDIte]
      rw [huf]
      have hcard_lt : (G.supportToHalfEdges st.sup).card <
          (G.syncGrowStep (G.supportToHalfEdges st.sup) σ).card := by
        rw [← hsync, card_supportToHalfEdges G hinv.validSup,
          card_supportToHalfEdges G hinv'.validSup]
        dsimp only [supportRemaining] at hdec'
        have hle := sum_progress_le st.sup
        have hle' := sum_progress_le (G.ufGrowRound st).sup
        omega
      rw [syncValidateAux_eq_of_lt hcard_lt, ← hsync]
      exact ih _ (hk ▸ hdec') (G.ufGrowRound st) p' rfl hinv'

/-- End-to-end invariant for `ufSyndromeValidate` (Lines 1–11 of Algorithm 2). -/
theorem ufSyndromeValidate_spec [Fintype E] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (ε₀ : Finset E) (σ : Finset (Fin n)) :
    let stFin := G.ufSyndromeValidate ε₀ σ
    (∃ pFin : Partition n, G.RoundInv ε₀ σ pFin stFin) ∧
    stFin.oddRoots = [] ∧
    G.supportToHalfEdges stFin.sup = G.syncValidate ε₀ σ := by
  obtain ⟨p0, hinv0, hH0⟩ := G.ufInit_roundInv ε₀ σ
  obtain ⟨hinvF, hoddF, hsyncF⟩ := ufValidateAux_spec hinv0
  rw [hH0, ← syncValidate_eq_aux] at hsyncF
  exact ⟨hinvF, hoddF, hsyncF⟩

/-- Exact equivalence of syndrome validation between Algorithm 2 and Algorithm 1. -/
theorem supportToHalfEdges_ufSyndromeValidate_eq_syncValidate [Fintype E] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (ε₀ : Finset E) (σ : Finset (Fin n)) :
    G.supportToHalfEdges (G.ufSyndromeValidate ε₀ σ).sup = G.syncValidate ε₀ σ :=
  (G.ufSyndromeValidate_spec ε₀ σ).2.2

/-- Exact functional equivalence between Algorithm 2 (`ufDecoder`) and Algorithm 1
(`naiveUFDecoder`) for every erasure `ε₀` and syndrome `σ`. -/
theorem ufDecoder_eq_naiveUFDecoder [Fintype E] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (ε₀ : Finset E) (σ : Finset (Fin n)) :
    G.ufDecoder ε₀ σ = G.naiveUFDecoder ε₀ σ := by
  rw [ufDecoder, naiveUFDecoder_eq, supportToHalfEdges_ufSyndromeValidate_eq_syncValidate]

/-- Algorithm 2 always outputs a correction matching the input syndrome `G.syndromeSet err`. -/
theorem ufDecoder_syndrome [Fintype E] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (ε₀ err : Finset E) :
    G.syndromeSet (G.ufDecoder ε₀ (G.syndromeSet err)) = G.syndromeSet err := by
  rw [ufDecoder_eq_naiveUFDecoder]
  exact G.naiveUFDecoder_syndrome ε₀ err

/-- **Algorithm 2 inherits Theorem 1 (`\label{theo:UF_perf}`, `main.tex:429-459`)**: whenever
`ε₀.card + 2 * (err \ ε₀).card < d_Z`, Algorithm 2 returns a correction equivalent to `err`
modulo `Z`-stabilizers. -/
theorem ufDecoder_correct [Fintype E] [Fintype F] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (ε₀ err : Finset E)
    (hdist : (ε₀.card + 2 * (err \ ε₀).card : ℕ∞) < G.code.zDistENat) :
    edgeIndicator (err ∆ G.ufDecoder ε₀ (G.syndromeSet err)) ∈ G.code.zStabilizerCode := by
  rw [ufDecoder_eq_naiveUFDecoder]
  exact G.naiveUFDecoder_correct ε₀ err hdist

/-- **Algorithm 2 inherits Theorem 1 in terms of full CSS distance `G.code.distENat`**. -/
theorem ufDecoder_correct_of_distENat [Fintype E] [Fintype F] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (ε₀ err : Finset E)
    (hdist : (ε₀.card + 2 * (err \ ε₀).card : ℕ∞) < G.code.distENat) :
    edgeIndicator (err ∆ G.ufDecoder ε₀ (G.syndromeSet err)) ∈ G.code.zStabilizerCode := by
  rw [ufDecoder_eq_naiveUFDecoder]
  exact G.naiveUFDecoder_correct_of_distENat ε₀ err hdist

/-! ### Worst-Case `O((|V| + |E|) · α(|V|))` Complexity Bounds (`main.tex:648-674`) -/

/-- **Two-round boundary-vertex bound (`main.tex:664`)**: across the entire execution of Algorithm 2
syndrome validation, every vertex `v` is grown in Step (i) at most `2` times. -/
theorem ufSyndromeValidate_growCount_le_two [Fintype E] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (ε₀ : Finset E) (σ : Finset (Fin n)) (v : Fin n) :
    (G.ufSyndromeValidate ε₀ σ).growCount v ≤ 2 := by
  obtain ⟨⟨_, hinv⟩, _, _⟩ := G.ufSyndromeValidate_spec ε₀ σ
  exact hinv.grow_le_two v

/-- Across the entire execution of Algorithm 2 syndrome validation, every vertex `v` is inspected
during Step (v) boundary pruning at most `3` times. -/
theorem ufSyndromeValidate_pruneCount_le_three [Fintype E] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (ε₀ : Finset E) (σ : Finset (Fin n)) (v : Fin n) :
    (G.ufSyndromeValidate ε₀ σ).pruneCount v ≤ 3 := by
  obtain ⟨⟨_, hinv⟩, hodd, _⟩ := G.ufSyndromeValidate_spec ε₀ σ
  have hp := hinv.prune_pot v
  have hg := hinv.grow_le_two v
  rw [hodd] at hp
  simp only [List.not_mem_nil, false_and, exists_false, ↓reduceIte, add_zero] at hp
  split_ifs at hp <;> omega

/-- Concrete `Batteries.UnionFind` spanning-forest extraction step bound via `CslibFrontier`'s
`UnionFind.tarjan_run_correct` and `runClient_spanningForestEdges_length`. -/
theorem ufSpanningForestSteps_le
    (G : GraphCSSCode (Fin n) E F) (ε : Finset E) :
    G.ufSpanningForestSteps ε ≤ ε.card * (5 * Nat.inverseAckermann n + 2) := by
  unfold ufSpanningForestSteps
  have hrun := (UnionFind.tarjan_run_correct (n := n)
    (spanningForestEdges (id : Fin n × Fin n → Fin n × Fin n)
      (ε.toList.map G.edgeEndpoints))).2.2.2
  have hlen : ((spec n).runClient (Partition.discrete n)
      (spanningForestEdges (id : Fin n × Fin n → Fin n × Fin n)
        (ε.toList.map G.edgeEndpoints))).2.2.length = ε.card := by
    have h1 := runClient_spanningForestEdges_length (n := n)
      (id : Fin n × Fin n → Fin n × Fin n) (ε.toList.map G.edgeEndpoints) (Partition.discrete n)
    simpa [StateTransitionSpec.clientHistory, List.length_map, Finset.length_toList] using h1
  simpa [hlen] using hrun

/-- **Worst-case complexity of Algorithm 2 in terms of `CslibFrontier`'s `Nat.inverseAckermann`**:
for every graph CSS code on `Fin n` vertices and `|E|` qubits, every erasure `ε₀`, and every
syndrome `σ`,
`ufDecoderTotalSteps ≤ (10 * n + 13 * |E|) + (2 * n + 5 * |E|) * (5 * α_CLRS(n) + 2)`. -/
theorem ufDecoderTotalSteps_le_inverseAckermann [Fintype E] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (ε₀ : Finset E) (σ : Finset (Fin n)) :
    G.ufDecoderTotalSteps ε₀ σ ≤
      (10 * n + 13 * Fintype.card E) +
      (2 * n + 5 * Fintype.card E) * (5 * Nat.inverseAckermann n + 2) := by
  unfold ufDecoderTotalSteps
  dsimp only
  set st := G.ufSyndromeValidate ε₀ σ with hst_def
  set εFin := G.fullEdges (G.supportToHalfEdges st.sup)
  obtain ⟨⟨pFin, hinv⟩, hodd, _⟩ := hst_def ▸ G.ufSyndromeValidate_spec ε₀ σ
  -- 1. Growth & pruning counts: `growCount v ≤ 2`, `pruneCount v ≤ 3`, sum of degrees = `2 * |E|`.
  have hgp : ∀ v : Fin n, st.growCount v + st.pruneCount v ≤ 5 := fun v => by
    have h1 : st.growCount v ≤ 2 := hst_def ▸ G.ufSyndromeValidate_growCount_le_two ε₀ σ v
    have h2 : st.pruneCount v ≤ 3 := hst_def ▸ G.ufSyndromeValidate_pruneCount_le_three ε₀ σ v
    omega
  have hscan_le :
      ∑ v : Fin n, (st.growCount v + st.pruneCount v) * ((G.incEdgesOf v).length + 1) ≤
      5 * n + 10 * Fintype.card E := by
    calc ∑ v : Fin n, (st.growCount v + st.pruneCount v) * ((G.incEdgesOf v).length + 1)
        ≤ ∑ v : Fin n, 5 * ((G.incEdgesOf v).length + 1) :=
          Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hgp v)
      _ = 5 * ∑ v : Fin n, ((G.incEdgesOf v).length + 1) := by rw [← Finset.mul_sum]
      _ = 5 * ((∑ v : Fin n, (G.incEdgesOf v).length) + n) := by
          simp [Finset.sum_add_distrib]
      _ = 5 * (2 * Fintype.card E + n) := by rw [G.sum_length_incEdgesOf]
      _ = 5 * n + 10 * Fintype.card E := by ring
  -- 2. Splice scans `≤ n`, root updates `≤ 2 * n`, initial erasures + fusion edges `≤ |E|`.
  have happ_le : st.appendScans ≤ n := by
    have ha := hinv.core.append_eq
    have hm := hinv.core.merges_eq
    omega
  have hru_le : st.rootUpdates ≤ 2 * n := by
    calc st.rootUpdates ≤ ∑ v : Fin n, st.growCount v := hinv.rootUpdates_le
      _ ≤ ∑ _v : Fin n, 2 := Finset.sum_le_sum fun v _ => hinv.grow_le_two v
      _ = 2 * n := by simp [Nat.mul_comm]
  have hcomp_card : ε₀.card + (Finset.univ.filter fun e : E ↦ e ∉ ε₀).card = Fintype.card E := by
    have hcompl := Finset.card_add_card_compl ε₀
    have hfilt : (Finset.univ.filter fun e : E ↦ e ∉ ε₀) = ε₀ᶜ := by
      ext e; simp
    rw [hfilt, hcompl]
  have hefus_le : ε₀.card + st.fusionEdgesProcessed ≤ Fintype.card E := by
    have hf := hinv.fusion_eq
    omega
  have hfus_le : st.fusionEdgesProcessed ≤ Fintype.card E := by omega
  -- 3. Union-Find steps during syndrome validation and spanning-forest extraction.
  have hops_le : st.ufOps ≤ 2 * n + 4 * Fintype.card E := by
    have ho := hinv.ufOps_eq
    omega
  have huf_le : st.ufSteps ≤ (2 * n + 4 * Fintype.card E) * (5 * Nat.inverseAckermann n + 2) := by
    have hp := hinv.core.uf_pot
    have hmul := Nat.mul_le_mul_right (5 * Nat.inverseAckermann n + 2) hops_le
    omega
  have hsf_le : G.ufSpanningForestSteps εFin ≤ Fintype.card E * (5 * Nat.inverseAckermann n + 2) :=
    (G.ufSpanningForestSteps_le εFin).trans
      (Nat.mul_le_mul_right _ (Finset.card_le_univ εFin))
  -- 4. Leaf-peeling steps `≤ n`.
  have hpeel_le : G.peelingDecoderSteps εFin σ ≤ n := by
    simpa [Fintype.card_fin] using G.peelingDecoderSteps_le εFin σ
  have hcombine :
      (2 * n + 4 * Fintype.card E) * (5 * Nat.inverseAckermann n + 2) +
        Fintype.card E * (5 * Nat.inverseAckermann n + 2) =
      (2 * n + 5 * Fintype.card E) * (5 * Nat.inverseAckermann n + 2) := by
    ring
  omega

/-- **Worst-case complexity of Algorithm 2 in terms of Appendix A's Tarjan inverse Ackermann
function `tarjanAlpha`** (`main.tex:673-674`, `main.tex:853-863`):
`ufDecoderTotalSteps ≤ 25 * (n + |E|) * (tarjanAlpha n + 4)`. -/
theorem ufDecoderTotalSteps_le_tarjanAlpha [Fintype E] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (ε₀ : Finset E) (σ : Finset (Fin n)) :
    G.ufDecoderTotalSteps ε₀ σ ≤ 25 * (n + Fintype.card E) * (tarjanAlpha n + 4) := by
  have h1 := G.ufDecoderTotalSteps_le_inverseAckermann ε₀ σ
  have hα := inverseAckermann_le_tarjanAlpha_add_three n
  have hmul : (2 * n + 5 * Fintype.card E) * (5 * Nat.inverseAckermann n + 2) ≤
      (2 * n + 5 * Fintype.card E) * (5 * (tarjanAlpha n + 3) + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hbound :
      (10 * n + 13 * Fintype.card E) +
        (2 * n + 5 * Fintype.card E) * (5 * (tarjanAlpha n + 3) + 2) ≤
      25 * (n + Fintype.card E) * (tarjanAlpha n + 4) := by
    nlinarith
  omega

end GraphCSSCode

/-! ### Specialization of Algorithm 2 to Kitaev's 2D Toric Code (`main.tex:209-215`) -/

/-- Canonical bijection indexing the `q × q` vertices of Kitaev's 2D toric code by `Fin (q * q)`. -/
noncomputable def toricCode2DVertexEquiv (q : ℕ) [NeZero q] :
    (ZMod q × ZMod q) ≃ Fin (q * q) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, ZMod.card])

/-- Kitaev's `q × q` 2D toric code (`2 ≤ q`) reindexed onto vertex type `Fin (q * q)` for concrete
execution of Algorithm 2 (`ufDecoder`). -/
noncomputable def toricCode2DFinGraph (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    GraphCSSCode (Fin (q * q)) ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) (ZMod q × ZMod q) :=
  (toricCode2DGraph q hq).reindexVertices (toricCode2DVertexEquiv q)

/-- **Algorithm 2 correctness on Kitaev's `q × q` 2D toric code** (`2 ≤ q`, distance `d = q`):
whenever `ε₀.card + 2 * (err \ ε₀).card < q`, Algorithm 2 produces a correction equivalent to `err`
modulo `Z`-stabilizers. -/
theorem ufDecoder_toricCode2D_correct (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (ε₀ err : Finset ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)))
    (hdist : ε₀.card + 2 * (err \ ε₀).card < q) :
    edgeIndicator
      (err ∆ (toricCode2DFinGraph q hq).ufDecoder ε₀
        ((toricCode2DFinGraph q hq).syndromeSet err)) ∈
      (CSSCode.toricCode2D q).zStabilizerCode := by
  have hzdist : (toricCode2DFinGraph q hq).code.zDistENat = (q : ℕ∞) := by
    rw [toricCode2DFinGraph, GraphCSSCode.reindexVertices_zDistENat,
      toricCode2DGraph_zDistENat q hq]
  have hcor := (toricCode2DFinGraph q hq).ufDecoder_correct ε₀ err (by
    rw [hzdist]
    exact_mod_cast hdist)
  simpa [toricCode2DFinGraph, GraphCSSCode.reindexVertices_zStabilizerCode, toricCode2DGraph_code]
    using hcor

/-- **Almost-linear `O(N · α(N))` worst-case complexity on Kitaev's `q × q` 2D toric code**
(`main.tex:209-215`, `N = 2 * q ^ 2` physical qubits): Algorithm 2 runs in at most
`38 * N * (tarjanAlpha N + 4)` concrete steps for every erasure `ε₀` and syndrome `σ`. -/
theorem ufDecoder_toricCode2D_complexity (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (ε₀ : Finset ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)))
    (σ : Finset (Fin (q * q))) :
    let N := Fintype.card ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q))
    (toricCode2DFinGraph q hq).ufDecoderTotalSteps ε₀ σ ≤
      38 * N * (tarjanAlpha N + 4) := by
  have hN : Fintype.card ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) = 2 * (q * q) := by
    simp [Fintype.card_sum, Fintype.card_prod, ZMod.card, Nat.two_mul]
  have hstep := (toricCode2DFinGraph q hq).ufDecoderTotalSteps_le_tarjanAlpha ε₀ σ
  have hα_le : tarjanAlpha (q * q) ≤ tarjanAlpha (2 * (q * q)) :=
    tarjanAlpha_mono (by omega)
  dsimp only
  rw [hN] at hstep ⊢
  nlinarith

/-- **Practical linear-time corollary on Kitaev's 2D toric code (`main.tex:211-214`)**:
for every toric code with at most `N ≤ 10 ^ 80` physical qubits (exceeding the number of atoms in
the observable universe), `tarjanAlpha N ≤ 3`, so Algorithm 2 runs in strictly linear
`≤ 266 * N` steps. -/
theorem ufDecoder_toricCode2D_linear_practical (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (hN_bound : Fintype.card ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) ≤ 10 ^ 80)
    (ε₀ : Finset ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)))
    (σ : Finset (Fin (q * q))) :
    let N := Fintype.card ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q))
    (toricCode2DFinGraph q hq).ufDecoderTotalSteps ε₀ σ ≤ 266 * N := by
  have h1 := ufDecoder_toricCode2D_complexity q hq ε₀ σ
  have hα := tarjanAlpha_le_three_of_le_ten_pow_eighty hN_bound
  dsimp only at h1 ⊢
  nlinarith

end Papers.arxiv_1709_06218
