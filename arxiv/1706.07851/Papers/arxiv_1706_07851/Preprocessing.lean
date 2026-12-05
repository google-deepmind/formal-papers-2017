module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Philipp Kuinke, Michael P.
   O'Brien, Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan, Andrew van der Poel, "A
   practical fpt algorithm for Flow Decomposition and transcript assembly", arXiv:1706.07851,
   https://arxiv.org/abs/1706.07851. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_1706_07851.Defs
public import Papers.arxiv_1706_07851.Instances

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.Multiset.Lattice
import Mathlib.Tactic.Linarith

/-!
# Preprocessing: Arc Contraction (Lemma 6) and Cut-Based Lower Bounds (Lemma 7)

This module formalizes the two preprocessing results of Section 4.1 of Kloster et al.
(`arXiv:1706.07851`):

* **Lemma 6 (`lem:contracted`, `main.tex:635-660`)**: contracting an arc `a₀ = u → v` with
  `|A^+(u)| = 1` or `|A^-(v)| = 1` (and `u ≠ s ∨ v ≠ t` so the contracted graph remains an
  `s`-`t`-DAG) preserves size-`k` flow decompositions with the exact same weight vector `w`, and
  paths in the original graph are recoverable from contracted paths in polynomial time.
* **Lemma 7 (`lem:k_opt_bound`, `main.tex:668-689`)**: for any two topological-ordering cuts
  `C₁, C₂` with `|C₁| ≥ |C₂|`, any size-`k` flow decomposition satisfies
  `k ≥ |ℱ(C₁) ∩ ℱ(C₂)| + (2/3) * (|F₁| + |F₂|)`, and this bound strictly improves on `|C₁|` iff
  `|F₁| < 2 * |F₂|`.

## Main definitions

* `StDAG.reverse`, `StFlow.reverse`, `StPath.reverse`: involutive arc-reversal on `s`-`t`-DAGs.
* `contractOutDegOneDAG`, `contractOutDegOneFlow`: contracting an arc `a₀` with `|A^+(src a₀)| = 1`.
* `uncontractPathList`: executable polynomial-time path uncontraction on concrete arc-index lists.
* `cutFlowMultiset`: multiset `ℱ(C)` of flow values across a cut `C`.

## Main results

* `isFlowDecomp_reverse_iff`: bijective correspondence of flow decompositions under reversal.
* `contractOutDegOne_iff`: exact size-`k` decomposition equivalence for `|A^+(u)| = 1`.
* `contractInDegOne_iff`: symmetric equivalence for `|A^-(v)| = 1` via reversal involution.
* `computableInPolyTime_uncontractPathList`: polynomial-time path recovery for Lemma 6.
* `k_opt_lower_bound`: **Lemma 7 (`lem:k_opt_bound`)** lower bound and tightness characterization.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset

/-! ### Involutive reversal of `s`-`t`-DAGs, flows, and paths -/

section Reversal

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

/-- Reversing every arc of an `s`-`t`-DAG swaps source `s` and sink `t`. -/
@[expose] def StDAG.reverse (G : StDAG V A) : StDAG V A where
  src := G.tgt
  tgt := G.src
  s := G.t
  t := G.s
  s_ne_t := G.s_ne_t.symm
  acyclic := by
    intro v hv
    have hrev : ∀ x y : V,
        Relation.TransGen (fun u w : V => ∃ a : A, G.tgt a = u ∧ G.src a = w) x y →
        Relation.TransGen G.Adj y x := by
      intro x y h
      induction h with
      | single h1 =>
        obtain ⟨a, h1, h2⟩ := h1
        exact Relation.TransGen.single ⟨a, h2, h1⟩
      | tail _ h2 ih =>
        obtain ⟨a, ha1, ha2⟩ := h2
        exact (Relation.TransGen.single ⟨a, ha2, ha1⟩).trans ih
    exact G.acyclic v (hrev v v hv)
  inArcs_empty_iff := G.outArcs_empty_iff
  outArcs_empty_iff := G.inArcs_empty_iff

@[simp]
theorem StDAG.reverse_reverse (G : StDAG V A) : G.reverse.reverse = G := by
  cases G; rfl

theorem StDAG.inArcs_reverse (G : StDAG V A) (v : V) :
    G.reverse.inArcs v = G.outArcs v := by
  ext a; simp [StDAG.mem_inArcs, StDAG.mem_outArcs, StDAG.reverse]

theorem StDAG.outArcs_reverse (G : StDAG V A) (v : V) :
    G.reverse.outArcs v = G.inArcs v := by
  ext a; simp [StDAG.mem_inArcs, StDAG.mem_outArcs, StDAG.reverse]

/-- Reversing an `s`-`t`-flow preserves arc values and conservation. -/
@[expose] def StFlow.reverse {G : StDAG V A} (f : StFlow G) : StFlow G.reverse where
  val := f.val
  pos := f.pos
  conserve := fun v hvt hvs => by
    rw [G.inArcs_reverse, G.outArcs_reverse]
    exact (f.conserve v hvs hvt).symm

/-- Reversing an `s`-`t`-path produces a `t`-`s`-path in `G.reverse`. -/
def StPath.reverse {G : StDAG V A} (p : StPath G) : StPath G.reverse where
  arcs := p.arcs.reverse
  ne_nil := List.reverse_ne_nil_iff.2 p.ne_nil
  head_src := by
    change G.tgt (p.arcs.reverse.head _) = G.t
    rw [List.head_reverse]
    exact p.last_tgt
  last_tgt := by
    change G.src (p.arcs.reverse.getLast _) = G.s
    rw [List.getLast_reverse]
    exact p.head_src
  chained := by
    have h := List.isChain_reverse.2 p.chained
    exact h.imp fun _ _ hab => hab.symm

@[simp]
theorem StPath.mem_reverse {G : StDAG V A} (p : StPath G) (a : A) :
    a ∈ p.reverse.arcs ↔ a ∈ p.arcs :=
  List.mem_reverse

/-- Flow decompositions of `(G, f)` correspond bijectively to flow decompositions of
`(G.reverse, f.reverse)` with the exact same weight vector `w`. -/
theorem isFlowDecomp_reverse_iff {G : StDAG V A} (f : StFlow G) (k : ℕ)
    (P : Fin k → StPath G) (w : Fin k → ℕ) :
    IsFlowDecomp G f k P w ↔
      IsFlowDecomp G.reverse f.reverse k (fun j => (P j).reverse) w := by
  constructor <;> rintro ⟨hw, hcov⟩ <;> refine ⟨hw, fun a => ?_⟩
  · simpa only [StFlow.reverse, StPath.mem_reverse] using hcov a
  · simpa only [StFlow.reverse, StPath.mem_reverse] using hcov a

theorem hasPrescribedWeightFlowDecomp_reverse_iff {G : StDAG V A} (f : StFlow G) (k : ℕ)
    (w : Fin k → ℕ) :
    HasPrescribedWeightFlowDecomp G f k w ↔
      HasPrescribedWeightFlowDecomp G.reverse f.reverse k w := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨fun j => (P j).reverse, (isFlowDecomp_reverse_iff f k P w).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨fun j => (G.reverse_reverse ▸ (P j).reverse : StPath G), ?_⟩
    have h := (isFlowDecomp_reverse_iff f.reverse k P w).1 hP
    cases G
    exact h

end Reversal

/-! ### Reachability helper and Lemma 6 (`lem:contracted`) -/

section Contraction

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

/-- Every vertex `v ≠ G.s` in an `s`-`t`-DAG is reachable from `G.s`. -/
private theorem reachable_from_s (G : StDAG V A) :
    ∀ v : V, v ≠ G.s → Relation.TransGen G.Adj G.s v := by
  obtain ⟨ord⟩ := G.exists_topOrder
  have haux : ∀ (m : ℕ) (v : V), (ord.ord v).val = m → v ≠ G.s →
      Relation.TransGen G.Adj G.s v := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v hv hvs
      obtain ⟨a, ha⟩ := G.inArcs_nonempty_of_ne_s hvs
      have hatgt : G.tgt a = v := StDAG.mem_inArcs.1 ha
      have hlt : (ord.ord (G.src a)).val < m := by
        rw [← hv, ← hatgt]; exact ord.lt_of_arc a
      by_cases hsrc : G.src a = G.s
      · exact Relation.TransGen.single ⟨a, hsrc, hatgt⟩
      · exact (ih _ hlt (G.src a) rfl hsrc).tail ⟨a, rfl, hatgt⟩
  intro v hv
  exact haux (ord.ord v).val v rfl hv

/-- If `a₀` is the unique out-arc of `G.s`, then `a₀` is also the unique in-arc of `G.tgt a₀`. -/
private theorem inArcs_eq_singleton_of_unique_out_s (G : StDAG V A) (a₀ : A)
    (_hs : G.src a₀ = G.s) (huniq : ∀ a : A, G.src a = G.s → a = a₀) :
    ∀ a : A, G.tgt a = G.tgt a₀ → a = a₀ := by
  intro a ha
  by_cases hsrc : G.src a = G.s
  · exact huniq a hsrc
  · exfalso
    have hreach := reachable_from_s G (G.src a) hsrc
    obtain ⟨y, ⟨b, hb1, hb2⟩, hrest⟩ := Relation.TransGen.head'_iff.1 hreach
    have hba : b = a₀ := huniq b hb1
    subst b
    rw [← hb2] at hrest
    have hcyc : Relation.TransGen G.Adj (G.tgt a₀) (G.tgt a₀) :=
      Relation.TransGen.trans_right hrest (Relation.TransGen.single ⟨a, rfl, ha⟩)
    exact G.acyclic (G.tgt a₀) hcyc

/-- Contract an arc `a₀ = u → v` with `|A^+(u)| = 1` (and `u ≠ s ∨ v ≠ t`) into vertex `v`,
removing vertex `u` and arc `a₀` and redirecting every in-arc `x → u` to `x → v`. -/
def contractOutDegOneDAG (G : StDAG V A) (a₀ : A)
    (huniq : ∀ a : A, G.src a = G.src a₀ → a = a₀)
    (hnotst : G.src a₀ ≠ G.s ∨ G.tgt a₀ ≠ G.t) :
    StDAG { x : V // x ≠ G.src a₀ } { a : A // a ≠ a₀ } where
  src a := ⟨G.src a.1, fun h => a.2 (huniq a.1 h)⟩
  tgt a :=
    if h : G.tgt a.1 = G.src a₀ then
      ⟨G.tgt a₀, fun heq => G.acyclic (G.src a₀)
        (Relation.TransGen.single ⟨a₀, rfl, heq⟩)⟩
    else ⟨G.tgt a.1, h⟩
  s :=
    if hs : G.src a₀ = G.s then
      ⟨G.tgt a₀, fun heq => G.acyclic (G.src a₀)
        (Relation.TransGen.single ⟨a₀, rfl, heq⟩)⟩
    else ⟨G.s, Ne.symm hs⟩
  t := ⟨G.t, fun heq => by
    have hno := (G.outArcs_empty_iff G.t).2 rfl a₀
    exact hno heq.symm⟩
  s_ne_t := by
    by_cases hs : G.src a₀ = G.s
    · simp only [hs, ↓reduceDIte, ne_eq, Subtype.mk.injEq]
      rcases hnotst with h1 | h2
      · exact absurd hs h1
      · exact h2
    · simp only [hs, ↓reduceDIte, ne_eq, Subtype.mk.injEq]
      exact G.s_ne_t
  acyclic := by
    have hstep : ∀ x y : { x : V // x ≠ G.src a₀ },
        (∃ a : { a : A // a ≠ a₀ },
          (⟨G.src a.1, fun h => a.2 (huniq a.1 h)⟩ : { x : V // x ≠ G.src a₀ }) = x ∧
          (if h : G.tgt a.1 = G.src a₀ then
            ⟨G.tgt a₀, fun heq => G.acyclic (G.src a₀)
              (Relation.TransGen.single ⟨a₀, rfl, heq⟩)⟩
          else ⟨G.tgt a.1, h⟩) = y) →
        Relation.TransGen G.Adj x.1 y.1 := by
      rintro x y ⟨a, ha1, ha2⟩
      have hsrc : G.src a.1 = x.1 := congrArg Subtype.val ha1
      by_cases ht : G.tgt a.1 = G.src a₀
      · simp only [ht, ↓reduceDIte] at ha2
        have htgt : G.tgt a₀ = y.1 := congrArg Subtype.val ha2
        exact (Relation.TransGen.single ⟨a.1, hsrc, ht⟩).tail ⟨a₀, rfl, htgt⟩
      · simp only [ht, ↓reduceDIte] at ha2
        have htgt : G.tgt a.1 = y.1 := congrArg Subtype.val ha2
        exact Relation.TransGen.single ⟨a.1, hsrc, htgt⟩
    intro v hv
    have htr : ∀ x y : { x : V // x ≠ G.src a₀ },
        Relation.TransGen (fun u w : { x : V // x ≠ G.src a₀ } =>
          ∃ a : { a : A // a ≠ a₀ },
            (⟨G.src a.1, fun h => a.2 (huniq a.1 h)⟩ : { x : V // x ≠ G.src a₀ }) = u ∧
            (if h : G.tgt a.1 = G.src a₀ then
              ⟨G.tgt a₀, fun heq => G.acyclic (G.src a₀)
                (Relation.TransGen.single ⟨a₀, rfl, heq⟩)⟩
            else ⟨G.tgt a.1, h⟩) = w) x y →
        Relation.TransGen G.Adj x.1 y.1 := by
      intro x y h
      induction h with
      | single h1 => exact hstep _ _ h1
      | tail _ h2 ih => exact ih.trans (hstep _ _ h2)
    exact G.acyclic v.1 (htr v v hv)
  inArcs_empty_iff := by
    intro v
    by_cases hs : G.src a₀ = G.s
    · simp only [hs, ↓reduceDIte]
      constructor
      · intro hno
        apply Subtype.ext
        by_contra hv_ne
        have hv_nes : v.1 ≠ G.s := by rw [← hs]; exact v.2
        obtain ⟨a, ha⟩ := G.inArcs_nonempty_of_ne_s hv_nes
        have hatgt : G.tgt a = v.1 := StDAG.mem_inArcs.1 ha
        have ha_ne : a ≠ a₀ := fun h => hv_ne (hatgt ▸ h ▸ rfl)
        have hbad := hno ⟨a, ha_ne⟩
        have hnotu : G.tgt a ≠ G.s := by rw [hatgt]; exact hv_nes
        simp only [hnotu, ↓reduceDIte] at hbad
        exact hbad (Subtype.ext hatgt)
      · rintro rfl ⟨a, ha_ne⟩ hEq
        have htu : G.tgt a ≠ G.s := (G.inArcs_empty_iff G.s).2 rfl a
        simp only [htu, ↓reduceDIte, Subtype.mk.injEq] at hEq
        exact ha_ne (inArcs_eq_singleton_of_unique_out_s G a₀ hs (fun b hb => huniq b (hs ▸ hb))
          a hEq)
    · simp only [hs, ↓reduceDIte]
      constructor
      · intro hno
        apply Subtype.ext
        by_contra hv_nes
        by_cases hvv : v.1 = G.tgt a₀
        · obtain ⟨a, ha⟩ := G.inArcs_nonempty_of_ne_s hs
          have hatgt : G.tgt a = G.src a₀ := StDAG.mem_inArcs.1 ha
          have ha_ne : a ≠ a₀ := fun h => G.acyclic (G.src a₀)
            (Relation.TransGen.single ⟨a₀, rfl, h ▸ hatgt⟩)
          have hbad := hno ⟨a, ha_ne⟩
          simp only [hatgt, ↓reduceDIte] at hbad
          exact hbad (Subtype.ext hvv.symm)
        · obtain ⟨a, ha⟩ := G.inArcs_nonempty_of_ne_s hv_nes
          have hatgt : G.tgt a = v.1 := StDAG.mem_inArcs.1 ha
          have ha_ne : a ≠ a₀ := fun h => hvv (hatgt ▸ h ▸ rfl)
          have hbad := hno ⟨a, ha_ne⟩
          have hnotu : G.tgt a ≠ G.src a₀ := by rw [hatgt]; exact v.2
          simp only [hnotu, ↓reduceDIte] at hbad
          exact hbad (Subtype.ext hatgt)
      · rintro rfl ⟨a, ha_ne⟩ hEq
        by_cases htu : G.tgt a = G.src a₀
        · simp only [htu, ↓reduceDIte, Subtype.mk.injEq] at hEq
          exact (G.inArcs_empty_iff G.s).2 rfl a₀ hEq
        · simp only [htu, ↓reduceDIte, Subtype.mk.injEq] at hEq
          exact (G.inArcs_empty_iff G.s).2 rfl a hEq
  outArcs_empty_iff := by
    intro v
    constructor
    · intro hno
      apply Subtype.ext
      apply (G.outArcs_empty_iff v.1).1
      intro a ha
      have ha_ne : a ≠ a₀ := fun h => v.2 (ha ▸ h ▸ rfl)
      exact hno ⟨a, ha_ne⟩ (Subtype.ext ha)
    · rintro rfl ⟨a, _⟩ hEq
      exact (G.outArcs_empty_iff G.t).2 rfl a (congrArg Subtype.val hEq)

/-- Induced flow on the contracted `s`-`t`-DAG `contractOutDegOneDAG`. -/
def contractOutDegOneFlow (G : StDAG V A) (f : StFlow G) (a₀ : A)
    (huniq : ∀ a : A, G.src a = G.src a₀ → a = a₀)
    (hnotst : G.src a₀ ≠ G.s ∨ G.tgt a₀ ≠ G.t) :
    StFlow (contractOutDegOneDAG G a₀ huniq hnotst) where
  val a := f.val a.1
  pos a := f.pos a.1
  conserve := by
    intro v hvs hvt
    set G' := contractOutDegOneDAG G a₀ huniq hnotst
    have hvt' : v.1 ≠ G.t := fun h => hvt (Subtype.ext h)
    have hout_eq : ∑ a ∈ G'.outArcs v, f.val a.1 = ∑ a ∈ G.outArcs v.1, f.val a := by
      refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a ha
        rw [StDAG.mem_outArcs] at ha ⊢
        exact congrArg Subtype.val ha
      · intro a _ b _ h; exact Subtype.ext h
      · intro a ha
        have hsrc : G.src a = v.1 := StDAG.mem_outArcs.1 ha
        have hne : a ≠ a₀ := fun h => v.2 (hsrc ▸ h ▸ rfl)
        exact ⟨⟨a, hne⟩, StDAG.mem_outArcs.2 (Subtype.ext hsrc), rfl⟩
    rw [hout_eq]
    by_cases hvv : v.1 = G.tgt a₀
    · -- Interior `v = G.tgt a₀`: `inArcs' v` combines `(G.inArcs v).erase a₀` and `G.inArcs u`.
      have hus : G.src a₀ ≠ G.s := by
        intro hs
        apply hvs
        apply Subtype.ext
        simp only [G', contractOutDegOneDAG, hs, ↓reduceDIte]
        exact hvv
      have hut : G.src a₀ ≠ G.t := fun h => (G.outArcs_empty_iff G.t).2 rfl a₀ h
      have hvs' : v.1 ≠ G.s := by
        intro h
        exact (G.inArcs_empty_iff G.s).2 rfl a₀ (hvv ▸ h)
      have hcons_u : ∑ a ∈ G.inArcs (G.src a₀), f.val a = f.val a₀ := by
        rw [f.conserve (G.src a₀) hus hut]
        have hsing : G.outArcs (G.src a₀) = {a₀} := by
          ext a
          simp only [StDAG.mem_outArcs, mem_singleton]
          exact ⟨huniq a, fun h => h ▸ rfl⟩
        rw [hsing, sum_singleton]
      have hdisj : Disjoint ((G.inArcs v.1).erase a₀) (G.inArcs (G.src a₀)) :=
        Finset.disjoint_left.2 fun a ha1 ha2 => by
          have h1 := StDAG.mem_inArcs.1 (mem_of_mem_erase ha1)
          have h2 := StDAG.mem_inArcs.1 ha2
          exact v.2 (h1.symm.trans h2)
      have hin_eq : ∑ a ∈ G'.inArcs v, f.val a.1 =
          ∑ a ∈ ((G.inArcs v.1).erase a₀) ∪ G.inArcs (G.src a₀), f.val a := by
        refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ (fun _ _ => rfl)
        · intro a ha
          rw [StDAG.mem_inArcs] at ha
          by_cases htu : G.tgt a.1 = G.src a₀
          · exact mem_union_right _ (StDAG.mem_inArcs.2 htu)
          · simp only [G', contractOutDegOneDAG, htu, ↓reduceDIte] at ha
            exact mem_union_left _ (mem_erase.2 ⟨a.2, StDAG.mem_inArcs.2 (congrArg Subtype.val ha)⟩)
        · intro a _ b _ h; exact Subtype.ext h
        · intro a ha
          rcases mem_union.1 ha with h1 | h2
          · obtain ⟨hne, hmem⟩ := mem_erase.1 h1
            have htgt : G.tgt a = v.1 := StDAG.mem_inArcs.1 hmem
            have hnotu : G.tgt a ≠ G.src a₀ := by rw [htgt]; exact v.2
            refine ⟨⟨a, hne⟩, ?_, rfl⟩
            rw [Finset.mem_coe, StDAG.mem_inArcs]
            simp only [G', contractOutDegOneDAG, hnotu, ↓reduceDIte]
            exact Subtype.ext htgt
          · have htgt : G.tgt a = G.src a₀ := StDAG.mem_inArcs.1 h2
            have hne : a ≠ a₀ := fun h => G.acyclic (G.src a₀)
              (Relation.TransGen.single ⟨a₀, rfl, h ▸ htgt⟩)
            refine ⟨⟨a, hne⟩, ?_, rfl⟩
            rw [Finset.mem_coe, StDAG.mem_inArcs]
            simp only [G', contractOutDegOneDAG, htgt, ↓reduceDIte]
            exact Subtype.ext hvv.symm
      rw [hin_eq, sum_union hdisj, hcons_u,
        sum_erase_add _ _ (StDAG.mem_inArcs.2 hvv.symm)]
      exact f.conserve v.1 hvs' hvt'
    · -- Interior `v ≠ G.tgt a₀`: `inArcs' v` matches `G.inArcs v` 1-to-1.
      have hvs' : v.1 ≠ G.s := by
        intro h
        by_cases hs : G.src a₀ = G.s
        · exact v.2 (h.trans hs.symm)
        · apply hvs
          apply Subtype.ext
          simp only [G', contractOutDegOneDAG, hs, ↓reduceDIte]
          exact h
      have hin_eq : ∑ a ∈ G'.inArcs v, f.val a.1 = ∑ a ∈ G.inArcs v.1, f.val a := by
        refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ (fun _ _ => rfl)
        · intro a ha
          rw [StDAG.mem_inArcs] at ha ⊢
          by_cases htu : G.tgt a.1 = G.src a₀
          · simp only [G', contractOutDegOneDAG, htu, ↓reduceDIte] at ha
            exact absurd (congrArg Subtype.val ha).symm hvv
          · simp only [G', contractOutDegOneDAG, htu, ↓reduceDIte] at ha
            exact congrArg Subtype.val ha
        · intro a _ b _ h; exact Subtype.ext h
        · intro a ha
          have htgt : G.tgt a = v.1 := StDAG.mem_inArcs.1 ha
          have hne : a ≠ a₀ := fun h => hvv (htgt ▸ h ▸ rfl)
          have hnotu : G.tgt a ≠ G.src a₀ := by rw [htgt]; exact v.2
          refine ⟨⟨a, hne⟩, ?_, rfl⟩
          rw [Finset.mem_coe, StDAG.mem_inArcs]
          simp only [G', contractOutDegOneDAG, hnotu, ↓reduceDIte]
          exact Subtype.ext htgt
      rw [hin_eq]
      exact f.conserve v.1 hvs' hvt'

/-- Forward contraction of an `s`-`t`-path `p` in `G` removes `a₀` (if present). -/
private theorem exists_contractPath (G : StDAG V A) (a₀ : A)
    (huniq : ∀ a : A, G.src a = G.src a₀ → a = a₀)
    (hnotst : G.src a₀ ≠ G.s ∨ G.tgt a₀ ≠ G.t) (p : StPath G) :
    ∃ q : StPath (contractOutDegOneDAG G a₀ huniq hnotst),
      ∀ a : { a : A // a ≠ a₀ }, a ∈ q.arcs ↔ a.1 ∈ p.arcs := by
  set G' := contractOutDegOneDAG G a₀ huniq hnotst
  have hnot_only : p.arcs ≠ [a₀] := by
    intro h
    have hh := p.head_src
    have hl := p.last_tgt
    simp only [h, List.head_cons, List.getLast_singleton] at hh hl
    rcases hnotst with h1 | h2
    · exact h1 hh
    · exact h2 hl
  have hconv : ∀ (L : List A) (hne : L ≠ []),
      L.IsChain (fun a b => G.tgt a = G.src b) →
      L ≠ [a₀] →
      (G.src (L.head hne) = G.s) →
      (G.tgt (L.getLast hne) = G.t) →
      ∃ (Q : List { a : A // a ≠ a₀ }) (hQne : Q ≠ []),
        G'.src (Q.head hQne) = G'.s ∧
        G'.tgt (Q.getLast hQne) = G'.t ∧
        Q.IsChain (fun a b => G'.tgt a = G'.src b) ∧
        ∀ a : { a : A // a ≠ a₀ }, a ∈ Q ↔ a.1 ∈ L := by
      intro L hne hch hnot hh hl
      let filt (M : List A) : List { a : A // a ≠ a₀ } :=
        M.attach.filterMap fun ⟨a, _⟩ =>
          if h : a = a₀ then none else some (⟨a, h⟩ : { a : A // a ≠ a₀ })
      let Q : List { a : A // a ≠ a₀ } := filt L
      have hQ_mem : ∀ a : { a : A // a ≠ a₀ }, a ∈ Q ↔ a.1 ∈ L := by
        intro a
        simp only [Q, filt, List.mem_filterMap, List.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨b, hb, hEq⟩
          split_ifs at hEq with h
          have : b = a.1 := congrArg Subtype.val (Option.some.inj hEq)
          rwa [← this]
        · intro ha
          exact ⟨a.1, ha, by simp [a.2]⟩
      have hL_nodup : L.Nodup := by
        obtain ⟨ord⟩ := G.exists_topOrder
        have hstrict : L.IsChain (fun a b => (ord.ord (G.src a)).val < (ord.ord (G.src b)).val) :=
          hch.imp fun a b hab => by rw [← hab]; exact ord.lt_of_arc a
        have hlt := List.isChain_iff_pairwise.1 hstrict
        exact List.pairwise_iff_getElem.2 fun i j hi hj hij => by
          have hpair := List.pairwise_iff_getElem.1 hlt i j hi hj hij
          exact fun heq => Nat.ne_of_lt hpair (congrArg (fun x => (ord.ord (G.src x)).val) heq)
      have hQne : Q ≠ [] := by
        intro hemp
        have hall : ∀ a ∈ L, a = a₀ := by
          intro a ha
          by_contra hne_a
          have hmem : (⟨a, hne_a⟩ : { a : A // a ≠ a₀ }) ∈ Q := (hQ_mem ⟨a, hne_a⟩).2 ha
          rw [hemp] at hmem; simp at hmem
        cases L with
        | nil => exact hne rfl
        | cons x xs =>
          have hx : x = a₀ := hall x (List.mem_cons_self ..)
          cases xs with
          | nil => exact hnot (by simp [hx])
          | cons y ys =>
            have hy : y = a₀ := hall y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [hx, hy] at hL_nodup
            simp at hL_nodup
      have hgen : ∀ (M : List A) (hMne : M ≠ []),
          M.IsChain (fun a b => G.tgt a = G.src b) →
          M.Nodup →
          ∀ (hQM : filt M ≠ []),
            (G'.src ((filt M).head hQM)).1 =
              (if G.src (M.head hMne) = G.src a₀ then G.tgt a₀ else G.src (M.head hMne)) ∧
            (G'.tgt ((filt M).getLast hQM)).1 =
              (if G.tgt (M.getLast hMne) = G.src a₀ then G.tgt a₀ else G.tgt (M.getLast hMne)) ∧
            (filt M).IsChain (fun a b => G'.tgt a = G'.src b) := by
        intro M
        induction M with
        | nil => intro h; exact absurd rfl h
        | cons x xs ih =>
          intro _ hchM hndM hQM
          have hmap_cons :
              filt (x :: xs) =
              if h : x = a₀ then filt xs else ⟨x, h⟩ :: filt xs := by
            simp only [filt, List.attach_cons, List.filterMap_cons]
            split_ifs with hx
            · simp [List.filterMap_map]
            · simp [List.filterMap_map]
          by_cases hx : x = a₀
          · subst x
            have hxs_ne : xs ≠ [] := by
              intro hnil; subst hnil; simp [hmap_cons, filt] at hQM
            have hQM' : filt xs ≠ [] := by simpa [hmap_cons] using hQM
            have hch_xs : xs.IsChain (fun a b => G.tgt a = G.src b) := hchM.tail
            have hnd_xs : xs.Nodup := (List.nodup_cons.1 hndM).2
            obtain ⟨ih1, ih2, ih3⟩ := ih hxs_ne hch_xs hnd_xs hQM'
            have hlink : G.tgt a₀ = G.src (xs.head hxs_ne) := by
              cases xs with
              | nil => exact absurd rfl hxs_ne
              | cons y ys => exact (List.isChain_cons_cons.1 hchM).1
            have hsrc_ne : G.src (xs.head hxs_ne) ≠ G.src a₀ := fun heq =>
              G.acyclic (G.src a₀) (Relation.TransGen.single ⟨a₀, rfl, hlink.trans heq⟩)
            refine ⟨?_, ?_, ?_⟩
            · simp only [hmap_cons, ↓reduceDIte]
              rw [ih1, ite_eq_right_iff.2 (fun h => absurd h hsrc_ne), ← hlink, List.head_cons,
                ite_eq_left_iff.2 (fun h => absurd rfl h)]
            · simp only [hmap_cons, ↓reduceDIte]
              rw [ih2, List.getLast_cons hxs_ne]
            · simpa [hmap_cons] using ih3
          · cases xs with
            | nil =>
              have hsrc_x : G.src x ≠ G.src a₀ := fun h => hx (huniq x h)
              refine ⟨?_, ?_, ?_⟩
              · simp [hmap_cons, hx, filt, G', contractOutDegOneDAG, hsrc_x]
              · simp only [hmap_cons, hx, ↓reduceDIte, filt, List.attach_nil, List.filterMap_nil,
                  List.getLast_singleton, G', contractOutDegOneDAG]
                split_ifs with h1 <;> simp [h1]
              · simp [hmap_cons, hx, filt]
            | cons y ys =>
              have hch_xs : (y :: ys).IsChain (fun a b => G.tgt a = G.src b) := hchM.tail
              have hnd_xs : (y :: ys).Nodup := (List.nodup_cons.1 hndM).2
              have hxy : G.tgt x = G.src y := (List.isChain_cons_cons.1 hchM).1
              have hsrc_x : G.src x ≠ G.src a₀ := fun h => hx (huniq x h)
              by_cases hQtl : filt (y :: ys) = []
              · have hy_eq : y = a₀ := by
                  by_contra hyne
                  have : (⟨y, hyne⟩ : { a : A // a ≠ a₀ }) ∈ filt (y :: ys) := by
                    simp only [filt, List.mem_filterMap, List.mem_attach, true_and, Subtype.exists]
                    exact ⟨y, List.mem_cons_self .., by simp [hyne]⟩
                  rw [hQtl] at this; simp at this
                have hys_nil : ys = [] := by
                  cases ys with
                  | nil => rfl
                  | cons z zs =>
                    have hz_ne : z ≠ a₀ := by
                      intro hz; subst z; subst y
                      simp at hnd_xs
                    have : (⟨z, hz_ne⟩ : { a : A // a ≠ a₀ }) ∈ filt (y :: z :: zs) := by
                      simp only [filt, List.mem_filterMap, List.mem_attach, true_and,
                        Subtype.exists]
                      exact ⟨z, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp [hz_ne]⟩
                    rw [hQtl] at this; simp at this
                subst y; subst ys
                have htgt_ne : G.tgt a₀ ≠ G.src a₀ := fun h =>
                  G.acyclic (G.src a₀) (Relation.TransGen.single ⟨a₀, rfl, h⟩)
                refine ⟨?_, ?_, ?_⟩
                · simp [hmap_cons, hx, hQtl, G', contractOutDegOneDAG, hsrc_x]
                · simp [hmap_cons, hx, hQtl, G', contractOutDegOneDAG, hxy, htgt_ne]
                · simp [hmap_cons, hx, hQtl]
              · obtain ⟨ih1, ih2, ih3⟩ := ih (List.cons_ne_nil y ys) hch_xs hnd_xs hQtl
                set tl := filt (y :: ys)
                refine ⟨?_, ?_, ?_⟩
                · simp [hmap_cons, hx, G', contractOutDegOneDAG, hsrc_x]
                · simp only [hmap_cons, hx, ↓reduceDIte, List.getLast_cons hQtl,
                    List.getLast_cons (List.cons_ne_nil y ys)]
                  exact ih2
                · simp only [hmap_cons, hx, ↓reduceDIte]
                  cases htl_eq : tl with
                  | nil => exact absurd htl_eq hQtl
                  | cons hd rest =>
                    rw [List.isChain_cons_cons]
                    refine ⟨?_, by simpa [htl_eq] using ih3⟩
                    apply Subtype.ext
                    have hhd : G'.src hd = G'.src (tl.head hQtl) := by simp [htl_eq]
                    rw [congrArg Subtype.val hhd, ih1]
                    simp only [List.head_cons, G', contractOutDegOneDAG, ← hxy]
                    split_ifs <;> rfl
      obtain ⟨h1, h2, h3⟩ := hgen L hne hch hL_nodup hQne
      refine ⟨Q, hQne, ?_, ?_, h3, hQ_mem⟩
      · apply Subtype.ext
        rw [h1, hh]
        simp only [G', contractOutDegOneDAG]
        by_cases hs : G.src a₀ = G.s
        · simp [hs]
        · simp [hs, Ne.symm hs]
      · apply Subtype.ext
        rw [h2, hl]
        have htne : G.t ≠ G.src a₀ := fun h => (G.outArcs_empty_iff G.t).2 rfl a₀ h.symm
        simp [G', contractOutDegOneDAG, htne]
  obtain ⟨Q, hQne, hQhead, hQlast, hQch, hQmem⟩ :=
    hconv p.arcs p.ne_nil p.chained hnot_only p.head_src p.last_tgt
  exact ⟨⟨Q, hQne, hQhead, hQlast, hQch⟩, hQmem⟩

/-- Reverse uncontraction of an `s`-`t`-path `q` in `G'` restores `a₀` after every arc of
`A_new = G.inArcs u` (or at the start when `u = G.s`). -/
private theorem exists_uncontractPath (G : StDAG V A) (a₀ : A)
    (huniq : ∀ a : A, G.src a = G.src a₀ → a = a₀)
    (hnotst : G.src a₀ ≠ G.s ∨ G.tgt a₀ ≠ G.t)
    (q : StPath (contractOutDegOneDAG G a₀ huniq hnotst)) :
    ∃ p : StPath G,
      (∀ a : { a : A // a ≠ a₀ }, a.1 ∈ p.arcs ↔ a ∈ q.arcs) ∧
      (a₀ ∈ p.arcs ↔ G.src a₀ = G.s ∨ ∃ a ∈ q.arcs, G.tgt a.1 = G.src a₀) := by
  let G' := contractOutDegOneDAG G a₀ huniq hnotst
  let expandArc (a : { a : A // a ≠ a₀ }) : List A :=
    if G.tgt a.1 = G.src a₀ then [a.1, a₀] else [a.1]
  let base : List A := q.arcs.flatMap expandArc
  let L : List A := if G.src a₀ = G.s then a₀ :: base else base
  have hbase_ne : base ≠ [] := by
    cases hq : q.arcs with
    | nil => exact absurd hq q.ne_nil
    | cons a rest =>
      simp only [base, hq, List.flatMap_cons, expandArc]
      split_ifs <;> simp
  have hL_ne : L ≠ [] := by
    simp only [L]
    split_ifs
    · exact List.cons_ne_nil _ _
    · exact hbase_ne
  -- Chain property of `M.flatMap expandArc`.
  have hflat : ∀ (M : List { a : A // a ≠ a₀ }) (hMne : M ≠ []),
      M.IsChain (fun a b => G'.tgt a = G'.src b) →
      ∃ hFne : M.flatMap expandArc ≠ [],
        G.src ((M.flatMap expandArc).head hFne) = G.src (M.head hMne).1 ∧
        G.tgt ((M.flatMap expandArc).getLast hFne) = (G'.tgt (M.getLast hMne)).1 ∧
        (M.flatMap expandArc).IsChain (fun a b => G.tgt a = G.src b) := by
    intro M
    induction M with
    | nil => intro h; exact absurd rfl h
    | cons a rest ih =>
      intro _ hch
      cases rest with
      | nil =>
        by_cases htu : G.tgt a.1 = G.src a₀
        · refine ⟨by simp [expandArc, htu], by simp [expandArc, htu], ?_, ?_⟩
          · simp [expandArc, htu, G', contractOutDegOneDAG]
          · simp [expandArc, htu]
        · refine ⟨by simp [expandArc, htu], by simp [expandArc, htu], ?_, ?_⟩
          · simp [expandArc, htu, G', contractOutDegOneDAG]
          · simp [expandArc, htu]
      | cons b rest' =>
        obtain ⟨hFne, hh, hl, hchR⟩ := ih (List.cons_ne_nil b rest') hch.tail
        have hab : G'.tgt a = G'.src b := (List.isChain_cons_cons.1 hch).1
        have hab' : (G'.tgt a).1 = G.src b.1 := congrArg Subtype.val hab
        set R := (b :: rest').flatMap expandArc
        have hstep_cons : (a :: b :: rest').flatMap expandArc = expandArc a ++ R :=
          List.flatMap_cons
        by_cases htu : G.tgt a.1 = G.src a₀
        · have hexp_a : expandArc a = [a.1, a₀] := by simp [expandArc, htu]
          have hne_all : (a :: b :: rest').flatMap expandArc ≠ [] := by
            rw [hstep_cons, hexp_a]; simp
          refine ⟨hne_all, ?_, ?_, ?_⟩
          · simp only [hstep_cons, hexp_a, List.cons_append, List.nil_append, List.head_cons]
          · simp only [hstep_cons, hexp_a, List.cons_append, List.nil_append,
              List.getLast_cons (List.cons_ne_nil a₀ R), List.getLast_cons hFne,
              List.getLast_cons (List.cons_ne_nil b rest')]
            exact hl
          · simp only [hstep_cons, hexp_a, List.cons_append, List.nil_append]
            rw [List.isChain_cons_cons]
            refine ⟨htu, ?_⟩
            cases hR : R with
            | nil => exact absurd hR hFne
            | cons c cs =>
              rw [List.isChain_cons_cons]
              refine ⟨?_, by rwa [hR] at hchR⟩
              have hc : G.src c = G.src b.1 := by
                have h1 := hh
                have hR' : (b :: rest').flatMap expandArc = c :: cs := hR
                simp only [hR', List.head_cons] at h1
                exact h1
              rw [hc, ← hab']
              simp [G', contractOutDegOneDAG, htu]
        · have hexp_a : expandArc a = [a.1] := by simp [expandArc, htu]
          have hne_all : (a :: b :: rest').flatMap expandArc ≠ [] := by
            rw [hstep_cons, hexp_a]; simp
          refine ⟨hne_all, ?_, ?_, ?_⟩
          · simp only [hstep_cons, hexp_a, List.cons_append, List.nil_append, List.head_cons]
          · simp only [hstep_cons, hexp_a, List.cons_append, List.nil_append,
              List.getLast_cons hFne, List.getLast_cons (List.cons_ne_nil b rest')]
            exact hl
          · simp only [hstep_cons, hexp_a, List.cons_append, List.nil_append]
            cases hR : R with
            | nil => exact absurd hR hFne
            | cons c cs =>
              rw [List.isChain_cons_cons]
              refine ⟨?_, by rwa [hR] at hchR⟩
              have hc : G.src c = G.src b.1 := by
                have h1 := hh
                have hR' : (b :: rest').flatMap expandArc = c :: cs := hR
                simp only [hR', List.head_cons] at h1
                exact h1
              rw [hc, ← hab']
              simp [G', contractOutDegOneDAG, htu]
  obtain ⟨hFne_q, hbh, hbl, hbch⟩ := hflat q.arcs q.ne_nil q.chained
  have hhead_L : G.src (L.head hL_ne) = G.s := by
    simp only [L]
    split_ifs with hs
    · simp [hs]
    · rw [hbh]
      have hqh := congrArg Subtype.val q.head_src
      simpa [G', contractOutDegOneDAG, hs] using hqh
  have hlast_L : G.tgt (L.getLast hL_ne) = G.t := by
    have hbl' : G.tgt (base.getLast hbase_ne) = G.t := by
      rw [hbl]
      have hql := congrArg Subtype.val q.last_tgt
      simpa [G', contractOutDegOneDAG] using hql
    simp only [L]
    split_ifs with hs
    · rw [List.getLast_cons hbase_ne]; exact hbl'
    · exact hbl'
  have hch_L : L.IsChain (fun a b => G.tgt a = G.src b) := by
    simp only [L]
    split_ifs with hs
    · cases hb : base with
      | nil => exact absurd hb hbase_ne
      | cons c cs =>
        rw [List.isChain_cons_cons]
        refine ⟨?_, by rwa [show q.arcs.flatMap expandArc = c :: cs from hb] at hbch⟩
        have hc : G.src c = G.src (q.arcs.head q.ne_nil).1 := by
          have h1 := hbh
          have hb' : q.arcs.flatMap expandArc = c :: cs := hb
          simp only [hb', List.head_cons] at h1
          exact h1
        rw [hc]
        have hqh := congrArg Subtype.val q.head_src
        simpa [G', contractOutDegOneDAG, hs] using hqh.symm
    · exact hbch
  refine ⟨⟨L, hL_ne, hhead_L, hlast_L, hch_L⟩, ?_, ?_⟩
  · intro a
    have ha_base : a.1 ∈ base ↔ a ∈ q.arcs := by
      simp only [base, List.mem_flatMap, expandArc]
      constructor
      · rintro ⟨b, hb, hmem⟩
        split_ifs at hmem
        · rcases List.mem_cons.1 hmem with h1 | h2
          · exact Subtype.ext h1 ▸ hb
          · simp only [List.mem_singleton] at h2
            exact absurd h2 a.2
        · simp only [List.mem_singleton] at hmem
          exact Subtype.ext hmem ▸ hb
      · intro ha
        refine ⟨a, ha, ?_⟩
        split_ifs <;> simp
    simp only [L]
    split_ifs
    · simp only [List.mem_cons, a.2, false_or]; exact ha_base
    · exact ha_base
  · have ha0_base : a₀ ∈ base ↔ ∃ a ∈ q.arcs, G.tgt a.1 = G.src a₀ := by
      simp only [base, List.mem_flatMap, expandArc]
      constructor
      · rintro ⟨b, hb, hmem⟩
        split_ifs at hmem with htu
        · exact ⟨b, hb, htu⟩
        · simp only [List.mem_singleton] at hmem
          exact absurd hmem.symm b.2
      · rintro ⟨b, hb, htu⟩
        exact ⟨b, hb, by simp [htu]⟩
    simp only [L]
    split_ifs with hs
    · simp [hs]
    · simp [hs, ha0_base]

/-- **Lemma 6 (`lem:contracted`, `main.tex:635-660`, out-degree 1 case)**:
if `a₀ = u → v` is the unique out-arc of `u` (and `u ≠ s ∨ v ≠ t`), then the contracted flow
`(G', f')` has a size-`k` flow decomposition with weight vector `w` iff `(G, f)` does. -/
theorem contractOutDegOne_iff (G : StDAG V A) (f : StFlow G) (a₀ : A)
    (huniq : ∀ a : A, G.src a = G.src a₀ → a = a₀)
    (hnotst : G.src a₀ ≠ G.s ∨ G.tgt a₀ ≠ G.t) (k : ℕ) (w : Fin k → ℕ) :
    HasPrescribedWeightFlowDecomp
      (contractOutDegOneDAG G a₀ huniq hnotst)
      (contractOutDegOneFlow G f a₀ huniq hnotst) k w ↔
      HasPrescribedWeightFlowDecomp G f k w := by
  classical
  constructor
  · rintro ⟨Q, hw, hdecQ⟩
    have hex : ∀ j : Fin k, ∃ p : StPath G,
        (∀ a : { a : A // a ≠ a₀ }, a.1 ∈ p.arcs ↔ a ∈ (Q j).arcs) ∧
        (a₀ ∈ p.arcs ↔ G.src a₀ = G.s ∨ ∃ a ∈ (Q j).arcs, G.tgt a.1 = G.src a₀) :=
      fun j => exists_uncontractPath G a₀ huniq hnotst (Q j)
    choose P hP1 hP2 using hex
    refine ⟨P, hw, fun a => ?_⟩
    by_cases ha : a = a₀
    · subst a
      by_cases hs : G.src a₀ = G.s
      · have htot : f.val a₀ = f.totalFlow := by
          rw [StFlow.totalFlow_eq_sum]
          have hsing : G.outArcs G.s = {a₀} := by
            ext b
            simp only [StDAG.mem_outArcs, mem_singleton]
            exact ⟨fun hb => huniq b (hb.trans hs.symm), fun hb => hb ▸ hs⟩
          rw [hsing, sum_singleton]
        have htotQ : (contractOutDegOneFlow G f a₀ huniq hnotst).totalFlow = f.totalFlow := by
          rw [StFlow.totalFlow_eq_sum]
          set G' := contractOutDegOneDAG G a₀ huniq hnotst
          have hv_nes : G.tgt a₀ ≠ G.s := fun h =>
            (G.inArcs_empty_iff G.s).2 rfl a₀ h
          have hv_net : G.tgt a₀ ≠ G.t := by
            rcases hnotst with h1 | h2
            · exact absurd hs h1
            · exact h2
          have hsum_out :
              ∑ b ∈ G'.outArcs G'.s, f.val b.1 = ∑ b ∈ G.outArcs (G.tgt a₀), f.val b := by
            refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ (fun _ _ => rfl)
            · intro b hb
              rw [StDAG.mem_outArcs] at hb ⊢
              have := congrArg Subtype.val hb
              simpa [G', contractOutDegOneDAG, hs] using this
            · intro a _ b _ h; exact Subtype.ext h
            · intro b hb
              have hsb : G.src b = G.tgt a₀ := StDAG.mem_outArcs.1 hb
              have hne : b ≠ a₀ := fun h => G.acyclic (G.src a₀)
                (Relation.TransGen.single ⟨a₀, rfl, h ▸ hsb.symm⟩)
              refine ⟨⟨b, hne⟩, ?_, rfl⟩
              rw [Finset.mem_coe, StDAG.mem_outArcs]
              apply Subtype.ext
              simpa [G', contractOutDegOneDAG, hs] using hsb
          have hsum_in : ∑ b ∈ G.inArcs (G.tgt a₀), f.val b = f.val a₀ := by
            have hsing : G.inArcs (G.tgt a₀) = {a₀} := by
              ext b
              simp only [StDAG.mem_inArcs, mem_singleton]
              exact ⟨inArcs_eq_singleton_of_unique_out_s G a₀ hs (fun c hc => huniq c (hs ▸ hc)) b,
                fun h => h ▸ rfl⟩
            rw [hsing, sum_singleton]
          rw [show (contractOutDegOneFlow G f a₀ huniq hnotst).val = fun b => f.val b.1 from rfl,
            hsum_out, ← f.conserve (G.tgt a₀) hv_nes hv_net, hsum_in, htot]
        have hsumW : ∑ j : Fin k, w j = f.totalFlow := by
          rw [← htotQ]
          exact IsFlowDecomp.sum_weights_eq_totalFlow ⟨hw, hdecQ⟩
        rw [htot, ← hsumW]
        refine sum_congr rfl fun j _ => ?_
        have hmem : a₀ ∈ (P j).arcs := (hP2 j).2 (Or.inl hs)
        simp [hmem]
      · -- `u ≠ s`: `f(a₀) = ∑_{b ∈ G.inArcs u} f(b)`, and each path visits `≤ 1` arc in `inU`.
        have hut : G.src a₀ ≠ G.t := fun h => (G.outArcs_empty_iff G.t).2 rfl a₀ h
        have hcons_u : f.val a₀ = ∑ b ∈ G.inArcs (G.src a₀), f.val b := by
          rw [f.conserve (G.src a₀) hs hut]
          have hsing : G.outArcs (G.src a₀) = {a₀} := by
            ext b
            simp only [StDAG.mem_outArcs, mem_singleton]
            exact ⟨huniq b, fun h => h ▸ rfl⟩
          rw [hsing, sum_singleton]
        let inU : Finset { b : A // b ≠ a₀ } := univ.filter fun b => G.tgt b.1 = G.src a₀
        have hinU_sum : ∑ b ∈ G.inArcs (G.src a₀), f.val b = ∑ b ∈ inU, f.val b.1 := by
          symm
          refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ (fun _ _ => rfl)
          · intro b hb; exact StDAG.mem_inArcs.2 (mem_filter.1 hb).2
          · intro b₁ _ b₂ _ h; exact Subtype.ext h
          · intro b hb
            have htgt : G.tgt b = G.src a₀ := StDAG.mem_inArcs.1 hb
            have hne : b ≠ a₀ := fun h => G.acyclic (G.src a₀)
              (Relation.TransGen.single ⟨a₀, rfl, h ▸ htgt⟩)
            exact ⟨⟨b, hne⟩, mem_filter.2 ⟨mem_univ _, htgt⟩, rfl⟩
        -- Each path `Q j` contains at most one arc of `inU` (all enter `v` in acyclic `G'`).
        have hatmost1 : ∀ (j : Fin k) (b₁ b₂ : { b : A // b ≠ a₀ }),
            b₁ ∈ inU → b₂ ∈ inU → b₁ ∈ (Q j).arcs → b₂ ∈ (Q j).arcs → b₁ = b₂ := by
          intro j b₁ b₂ hb₁ hb₂ hq₁ hq₂
          by_contra hne
          obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem hq₁
          obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem hq₂
          have hne_i : i₁ ≠ i₂ := by
            intro h; subst h; exact hne (hget₁.symm.trans hget₂)
          let G' := contractOutDegOneDAG G a₀ huniq hnotst
          have htgt_eq : G'.tgt b₁ = G'.tgt b₂ := by
            have h1 := (mem_filter.1 hb₁).2
            have h2 := (mem_filter.1 hb₂).2
            simp [G', contractOutDegOneDAG, h1, h2]
          obtain ⟨ord'⟩ := G'.exists_topOrder
          have hstrict : (Q j).arcs.IsChain
              (fun x y => (ord'.ord (G'.tgt x)).val < (ord'.ord (G'.tgt y)).val) :=
            (Q j).chained.imp fun x y hxy => by rw [hxy]; exact ord'.lt_of_arc y
          have hpair := List.isChain_iff_pairwise.1 hstrict
          rcases Nat.lt_or_gt.1 hne_i with hlt | hgt
          · have hlt_v := List.pairwise_iff_getElem.1 hpair i₁ i₂ hi₁ hi₂ hlt
            rw [hget₁, hget₂, htgt_eq] at hlt_v
            exact Nat.lt_irrefl _ hlt_v
          · have hlt_v := List.pairwise_iff_getElem.1 hpair i₂ i₁ hi₂ hi₁ hgt
            rw [hget₁, hget₂, htgt_eq] at hlt_v
            exact Nat.lt_irrefl _ hlt_v
        rw [hcons_u, hinU_sum]
        calc ∑ b ∈ inU, f.val b.1
            = ∑ b ∈ inU, ∑ j : Fin k, if b ∈ (Q j).arcs then w j else 0 :=
              sum_congr rfl fun b _ => by
                change (contractOutDegOneFlow G f a₀ huniq hnotst).val b = _
                convert hdecQ b
          _ = ∑ j : Fin k, ∑ b ∈ inU, if b ∈ (Q j).arcs then w j else 0 := sum_comm
          _ = ∑ j : Fin k, if a₀ ∈ (P j).arcs then w j else 0 := by
              refine sum_congr rfl fun j _ => ?_
              by_cases hex : ∃ b ∈ inU, b ∈ (Q j).arcs
              · obtain ⟨b0, hb0U, hb0Q⟩ := hex
                have hmem : a₀ ∈ (P j).arcs :=
                  (hP2 j).2 (Or.inr ⟨b0, hb0Q, (mem_filter.1 hb0U).2⟩)
                simp only [hmem, ↓reduceIte]
                rw [sum_eq_single b0]
                · simp [hb0Q]
                · intro b hbU hneb
                  have hnot : b ∉ (Q j).arcs := fun hq => hneb (hatmost1 j b b0 hbU hb0U hq hb0Q)
                  simp [hnot]
                · intro hnot; exact absurd hb0U hnot
              · push Not at hex
                have hnot : a₀ ∉ (P j).arcs := by
                  intro hmem
                  rcases (hP2 j).1 hmem with h1 | ⟨b, hbQ, hbtgt⟩
                  · exact hs h1
                  · exact hex b (mem_filter.2 ⟨mem_univ _, hbtgt⟩) hbQ
                simp only [hnot, ↓reduceIte]
                exact sum_eq_zero fun b hb => by simp [hex b hb]
    · have hdec : f.val a =
          ∑ j : Fin k, if (⟨a, ha⟩ : { a : A // a ≠ a₀ }) ∈ (Q j).arcs then w j else 0 := by
        change (contractOutDegOneFlow G f a₀ huniq hnotst).val ⟨a, ha⟩ = _
        convert hdecQ ⟨a, ha⟩
      rw [hdec]
      refine sum_congr rfl fun j _ => ?_
      simp [hP1 j ⟨a, ha⟩]
  · rintro ⟨P, hw, hdecP⟩
    have hex : ∀ j : Fin k, ∃ q : StPath (contractOutDegOneDAG G a₀ huniq hnotst),
        ∀ a : { a : A // a ≠ a₀ }, a ∈ q.arcs ↔ a.1 ∈ (P j).arcs :=
      fun j => exists_contractPath G a₀ huniq hnotst (P j)
    choose Q hQ using hex
    refine ⟨Q, hw, fun a => ?_⟩
    change f.val a.1 = _
    rw [hdecP a.1]
    refine sum_congr rfl fun j _ => by simp [hQ j a]

/-- **Lemma 6 (`lem:contracted`, `main.tex:635-660`, in-degree 1 case)**:
symmetric equivalence when `|A^-(v)| = 1`, proved via the reversal involution on `G`. -/
theorem contractInDegOne_iff (G : StDAG V A) (f : StFlow G) (a₀ : A)
    (huniq : ∀ a : A, G.tgt a = G.tgt a₀ → a = a₀)
    (hnotst : G.src a₀ ≠ G.s ∨ G.tgt a₀ ≠ G.t) (k : ℕ) (w : Fin k → ℕ) :
    let huniq' : ∀ a : A, G.reverse.src a = G.reverse.src a₀ → a = a₀ := huniq
    let hnotst' : G.reverse.src a₀ ≠ G.reverse.s ∨ G.reverse.tgt a₀ ≠ G.reverse.t := hnotst.symm
    HasPrescribedWeightFlowDecomp
      (contractOutDegOneDAG G.reverse a₀ huniq' hnotst')
      (contractOutDegOneFlow G.reverse f.reverse a₀ huniq' hnotst') k w ↔
      HasPrescribedWeightFlowDecomp G f k w := by
  intro huniq' hnotst'
  rw [contractOutDegOne_iff, ← hasPrescribedWeightFlowDecomp_reverse_iff]

end Contraction

/-! ### Lemma 7 (`lem:k_opt_bound`): Two-cut lower bound on `k` -/

section LowerBound

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

/-- Multiset `ℱ(C)` of flow values occurring on a cut `C : Finset A`. -/
@[expose] def cutFlowMultiset {G : StDAG V A} (f : StFlow G) (C : Finset A) : Multiset ℕ :=
  C.val.map f.val

theorem cutFlowMultiset_singleton {G : StDAG V A} (f : StFlow G) (a : A) :
    cutFlowMultiset f {a} = {f.val a} := rfl

theorem cutFlowMultiset_insert {G : StDAG V A} (f : StFlow G) {a : A} {C : Finset A}
    (ha : a ∉ C) :
    cutFlowMultiset f (insert a C) = f.val a ::ₘ cutFlowMultiset f C := by
  simp only [cutFlowMultiset, Finset.insert_val_of_notMem ha, Multiset.map_cons]

@[simp]
theorem card_cutFlowMultiset {G : StDAG V A} (f : StFlow G) (C : Finset A) :
    (cutFlowMultiset f C).card = C.card := by
  simp [cutFlowMultiset]

private theorem multiset_inter_add_sub_card (M₁ M₂ : Multiset ℕ) :
    (M₁ ∩ M₂).card + (M₁ - M₂).card = M₁.card := by
  have heq : (M₁ ∩ M₂) + (M₁ - M₂) = M₁ := by
    ext x
    simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
    omega
  rw [← Multiset.card_add, heq]

/-- **Lemma 7 (`lem:k_opt_bound`, `main.tex:668-689`, integer inequality form)**:
for any two topological-ordering cuts `C₁ = ord.topCut i₁` and `C₂ = ord.topCut i₂`
(`1 ≤ i₁, i₂ < |V|`), setting `I = ℱ(C₁) ∩ ℱ(C₂)`, `F₁ = ℱ(C₁) - ℱ(C₂)`, `F₂ = ℱ(C₂) - ℱ(C₁)`,
any size-`k` flow decomposition satisfies `3 * |I| + 2 * (|F₁| + |F₂|) ≤ 3 * k`. -/
theorem k_opt_lower_bound_nat {G : StDAG V A} (f : StFlow G) (ord : G.TopOrder)
    {i₁ i₂ : ℕ} (h1₁ : 1 ≤ i₁) (h2₁ : i₁ < Fintype.card V)
    (h1₂ : 1 ≤ i₂) (h2₂ : i₂ < Fintype.card V)
    {k : ℕ} (hdec : HasExactFlowDecomp G f k) :
    let M₁ := cutFlowMultiset f (ord.topCut i₁)
    let M₂ := cutFlowMultiset f (ord.topCut i₂)
    3 * (M₁ ∩ M₂).card + 2 * ((M₁ - M₂).card + (M₂ - M₁).card) ≤ 3 * k := by
  classical
  obtain ⟨P, w, hw, hflow⟩ := hdec
  -- For any valid top-cut `C = ord.topCut i`, construct the cut-crossing map `g : Fin k → C`
  -- and count the singleton-fiber (saturating) path indices `S`.
  have hcut_sat : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i < Fintype.card V),
      ∃ (g : Fin k → ord.topCut i) (S : Finset (Fin k)),
        (∀ j ∈ S, f.val (g j).1 = w j) ∧
        (∀ j₁ ∈ S, ∀ j₂ ∈ S, g j₁ = g j₂ → j₁ = j₂) ∧
        2 * (ord.topCut i).card ≤ k + S.card := by
    intro i h1 h2
    have hex : ∀ j : Fin k, ∃ a : ord.topCut i, a.1 ∈ (P j).arcs ∧
        ∀ b : A, b ∈ (P j).arcs → b ∈ ord.topCut i → b = a.1 := fun j => by
      obtain ⟨a0, ⟨ha0p, ha0c⟩, ha0u⟩ := (P j).existsUnique_mem_topCut ord h1 h2
      exact ⟨⟨a0, ha0c⟩, ha0p, fun b hbp hbc => ha0u b ⟨hbp, hbc⟩⟩
    choose g hgMem hgUniq using hex
    have hiff : ∀ (j : Fin k) (a : ord.topCut i), a.1 ∈ (P j).arcs ↔ g j = a := by
      intro j a
      constructor
      · intro hp; exact Subtype.ext (hgUniq j a.1 hp a.2).symm
      · intro heq; rw [← heq]; exact hgMem j
    -- Every arc `a ∈ ord.topCut i` has a nonempty fiber `{ j | g j = a }`.
    have hfib_pos : ∀ a : ord.topCut i, 1 ≤ (univ.filter fun j : Fin k => g j = a).card := by
      intro a
      by_contra h0
      have hemp : (univ.filter fun j : Fin k => g j = a) = ∅ :=
        card_eq_zero.1 (by omega)
      have hzero : f.val a.1 = 0 := by
        rw [hflow a.1]
        refine sum_eq_zero fun j _ => ?_
        have hne : g j ≠ a := fun h => by
          have : j ∈ univ.filter fun j : Fin k => g j = a := mem_filter.2 ⟨mem_univ _, h⟩
          rw [hemp] at this; simp at this
        simp [mt (hiff j a).1 hne]
      linarith [f.pos a.1]
    let S : Finset (Fin k) :=
      univ.filter fun j => (univ.filter fun j' : Fin k => g j' = g j).card = 1
    refine ⟨g, S, ?_, ?_, ?_⟩
    · intro j hj
      have hcard1 : (univ.filter fun j' : Fin k => g j' = g j).card = 1 := (mem_filter.1 hj).2
      rw [hflow (g j).1]
      rw [sum_eq_single j]
      · simp [hgMem j]
      · intro j' _ hne
        have hnot : g j' ≠ g j := by
          intro heq
          have hmem1 : j ∈ univ.filter fun x : Fin k => g x = g j := mem_filter.2 ⟨mem_univ _, rfl⟩
          have hmem2 : j' ∈ univ.filter fun x : Fin k => g x = g j := mem_filter.2 ⟨mem_univ _, heq⟩
          exact hne (Finset.card_le_one.1 hcard1.le j' hmem2 j hmem1)
        simp [mt (hiff j' (g j)).1 hnot]
      · intro h; exact absurd (mem_univ j) h
    · intro j₁ hj₁ j₂ _ heq
      have hcard1 : (univ.filter fun x : Fin k => g x = g j₁).card = 1 := (mem_filter.1 hj₁).2
      have hmem1 : j₁ ∈ univ.filter fun x : Fin k => g x = g j₁ := mem_filter.2 ⟨mem_univ _, rfl⟩
      have hmem2 : j₂ ∈ univ.filter fun x : Fin k => g x = g j₁ :=
        mem_filter.2 ⟨mem_univ _, heq.symm⟩
      exact Finset.card_le_one.1 hcard1.le j₁ hmem1 j₂ hmem2
    · -- Sum `card (fiber a)` over `a ∈ ord.topCut i`: singleton fibers contribute `1`,
      -- non-singleton fibers contribute `≥ 2`.
      let A1 : Finset (ord.topCut i) :=
        univ.filter fun a => (univ.filter fun j : Fin k => g j = a).card = 1
      have hA1_eq : A1.card = S.card := by
        symm
        refine Finset.card_bij (fun j _ => g j) ?_ ?_ ?_
        · intro j hj; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩
        · intro j₁ hj₁ j₂ _ heq
          have hcard1 : (univ.filter fun x : Fin k => g x = g j₁).card = 1 := (mem_filter.1 hj₁).2
          have hmem1 : j₁ ∈ univ.filter fun x : Fin k => g x = g j₁ :=
            mem_filter.2 ⟨mem_univ _, rfl⟩
          have hmem2 : j₂ ∈ univ.filter fun x : Fin k => g x = g j₁ :=
            mem_filter.2 ⟨mem_univ _, heq.symm⟩
          exact Finset.card_le_one.1 hcard1.le j₁ hmem1 j₂ hmem2
        · intro a ha
          have hcard1 : (univ.filter fun j : Fin k => g j = a).card = 1 := (mem_filter.1 ha).2
          have hpos1 : 0 < (univ.filter fun j : Fin k => g j = a).card := by omega
          obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos1
          have hgj : g j = a := (mem_filter.1 hj).2
          exact ⟨j, mem_filter.2 ⟨mem_univ _, by rwa [hgj]⟩, hgj⟩
      have hsum_k : ∑ a : ord.topCut i, (univ.filter fun j : Fin k => g j = a).card = k := by
        have hpart := Finset.card_eq_sum_card_fiberwise (f := g) (s := univ) (t := univ)
          (fun _ _ => mem_univ _)
        simpa [Fintype.card_fin] using hpart.symm
      have hsum_lb : ∑ a : ord.topCut i, (if a ∈ A1 then 1 else 2) ≤
          ∑ a : ord.topCut i, (univ.filter fun j : Fin k => g j = a).card := by
        refine sum_le_sum fun a _ => ?_
        by_cases ha : a ∈ A1
        · simp only [ha, ↓reduceIte, (mem_filter.1 ha).2, le_refl]
        · simp only [ha, ↓reduceIte]
          have hne1 : (univ.filter fun j : Fin k => g j = a).card ≠ 1 :=
            fun h => ha (mem_filter.2 ⟨mem_univ _, h⟩)
          have hge1 := hfib_pos a
          omega
      have hsum_eval : ∑ a : ord.topCut i, (if a ∈ A1 then 1 else 2) + A1.card =
          2 * Fintype.card (ord.topCut i) := by
        have h2 : ∑ a : ord.topCut i, ((if a ∈ A1 then 1 else 2) + (if a ∈ A1 then 1 else 0)) =
            ∑ _a : ord.topCut i, 2 := by
          refine sum_congr rfl fun a _ => by split_ifs <;> rfl
        rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_comm] at h2
        have hA1 : ∑ a : ord.topCut i, (if a ∈ A1 then 1 else 0) = A1.card := by
          rw [← Finset.sum_filter]
          have hfilt : univ.filter (fun a : ord.topCut i => a ∈ A1) = A1 := by ext a; simp
          rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one]
        linarith
      rw [Fintype.card_coe] at hsum_eval
      omega
  obtain ⟨g₁, S₁, hS₁w, hS₁inj, hS₁lb⟩ := hcut_sat i₁ h1₁ h2₁
  obtain ⟨g₂, S₂, hS₂w, hS₂inj, hS₂lb⟩ := hcut_sat i₂ h1₂ h2₂
  set M₁ := cutFlowMultiset f (ord.topCut i₁)
  set M₂ := cutFlowMultiset f (ord.topCut i₂)
  -- Paths in `S₁ ∩ S₂` map injectively into both `C₁` and `C₂` with identical flow values `w j`,
  -- so `(S₁ ∩ S₂).val.map w ≤ M₁ ∩ M₂`.
  have hle_M₁ : (S₁ ∩ S₂).val.map w ≤ M₁ := by
    have himg : (S₁ ∩ S₂).image (fun j => (g₁ j).1) ⊆ ord.topCut i₁ := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := mem_image.1 ha
      exact (g₁ j).2
    have hcard_img : ((S₁ ∩ S₂).image (fun j => (g₁ j).1)).val.map f.val = (S₁ ∩ S₂).val.map w := by
      rw [Finset.image_val_of_injOn]
      · rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun j hj => ?_
        exact hS₁w j (mem_inter.1 hj).1
      · intro j₁ hj₁ j₂ hj₂ heq
        exact hS₁inj j₁ (mem_inter.1 hj₁).1 j₂ (mem_inter.1 hj₂).1 (Subtype.ext heq)
    rw [← hcard_img]
    exact Multiset.map_le_map (Finset.val_le_iff.2 himg)
  have hle_M₂ : (S₁ ∩ S₂).val.map w ≤ M₂ := by
    have himg : (S₁ ∩ S₂).image (fun j => (g₂ j).1) ⊆ ord.topCut i₂ := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := mem_image.1 ha
      exact (g₂ j).2
    have hcard_img : ((S₁ ∩ S₂).image (fun j => (g₂ j).1)).val.map f.val = (S₁ ∩ S₂).val.map w := by
      rw [Finset.image_val_of_injOn]
      · rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun j hj => ?_
        exact hS₂w j (mem_inter.1 hj).2
      · intro j₁ hj₁ j₂ hj₂ heq
        exact hS₂inj j₁ (mem_inter.1 hj₁).2 j₂ (mem_inter.1 hj₂).2 (Subtype.ext heq)
    rw [← hcard_img]
    exact Multiset.map_le_map (Finset.val_le_iff.2 himg)
  have hle_inter : (S₁ ∩ S₂).val.map w ≤ M₁ ∩ M₂ :=
    Multiset.le_inter hle_M₁ hle_M₂
  have hinter_card : (S₁ ∩ S₂).card ≤ (M₁ ∩ M₂).card := by
    have h := Multiset.card_le_card hle_inter
    rw [Multiset.card_map] at h
    exact h
  have hunion_le : (S₁ ∪ S₂).card ≤ k := by
    have h := Finset.card_le_univ (S₁ ∪ S₂)
    simpa [Fintype.card_fin] using h
  have hinc : S₁.card + S₂.card = (S₁ ∪ S₂).card + (S₁ ∩ S₂).card :=
    (Finset.card_union_add_card_inter S₁ S₂).symm
  have hM₁_split : (M₁ ∩ M₂).card + (M₁ - M₂).card = (ord.topCut i₁).card := by
    simpa [M₁] using multiset_inter_add_sub_card M₁ M₂
  have hM₂_split : (M₁ ∩ M₂).card + (M₂ - M₁).card = (ord.topCut i₂).card := by
    rw [Multiset.inter_comm]
    simpa [M₂] using multiset_inter_add_sub_card M₂ M₁
  omega

/-- **Lemma 7 (`lem:k_opt_bound`, `main.tex:668-689`)**: real-valued lower bound
`k ≥ |ℱ(C₁) ∩ ℱ(C₂)| + (2 / 3) * (|F₁| + |F₂|)` together with the exact tightness condition
that this bound strictly exceeds `|C₁|` iff `|F₁| < 2 * |F₂|` (in fact holding without requiring
`|C₁| ≥ |C₂|`). -/
theorem k_opt_lower_bound {G : StDAG V A} (f : StFlow G) (ord : G.TopOrder)
    {i₁ i₂ : ℕ} (h1₁ : 1 ≤ i₁) (h2₁ : i₁ < Fintype.card V)
    (h1₂ : 1 ≤ i₂) (h2₂ : i₂ < Fintype.card V)
    {k : ℕ} (hdec : HasExactFlowDecomp G f k) :
    let M₁ := cutFlowMultiset f (ord.topCut i₁)
    let M₂ := cutFlowMultiset f (ord.topCut i₂)
    let F₁ := M₁ - M₂
    let F₂ := M₂ - M₁
    ((M₁ ∩ M₂).card : ℝ) + (2 / 3 : ℝ) * ((F₁.card : ℝ) + (F₂.card : ℝ)) ≤ (k : ℝ) ∧
    (((ord.topCut i₁).card : ℝ) <
      ((M₁ ∩ M₂).card : ℝ) + (2 / 3 : ℝ) * ((F₁.card : ℝ) + (F₂.card : ℝ)) ↔
      F₁.card < 2 * F₂.card) := by
  intro M₁ M₂ F₁ F₂
  have hnat := k_opt_lower_bound_nat f ord h1₁ h2₁ h1₂ h2₂ hdec
  have hM₁_split : (M₁ ∩ M₂).card + F₁.card = (ord.topCut i₁).card := by
    simpa [M₁, F₁] using multiset_inter_add_sub_card M₁ M₂
  have hnatR : (3 : ℝ) * ((M₁ ∩ M₂).card : ℝ) + 2 * ((F₁.card : ℝ) + (F₂.card : ℝ)) ≤
      3 * (k : ℝ) := by
    exact_mod_cast hnat
  have hsplitR : ((M₁ ∩ M₂).card : ℝ) + (F₁.card : ℝ) = ((ord.topCut i₁).card : ℝ) := by
    exact_mod_cast hM₁_split
  constructor
  · linarith
  · constructor
    · intro hlt
      have h1 : (F₁.card : ℝ) < 2 * (F₂.card : ℝ) := by linarith
      exact_mod_cast h1
    · intro hlt
      have h1 : (F₁.card : ℝ) < 2 * (F₂.card : ℝ) := by exact_mod_cast hlt
      linarith

end LowerBound

/-! ### Executable polynomial-time path recovery for Lemma 6 -/

section PolyTimeRecovery

open Turing.MultiTapeTM

/-- Executable uncontraction of concrete arc-index paths for Lemma 6: replaces each redirected
arc `e ∈ newArcs` with `[e, a₀]`, and prepends `a₀` when `u = s` (`prepStart = true`). -/
def uncontractPathList (a₀ : ℕ) (prepStart : Bool) (newArcs : List ℕ)
    (paths : List (List ℕ)) : List (List ℕ) :=
  paths.map fun p =>
    let expanded := p.flatMap fun e => if e ∈ newArcs then [e, a₀] else [e]
    if prepStart then a₀ :: expanded else expanded

open ComputableInPolyTime in
/-- **Lemma 6 (`lem:contracted`, `main.tex:638`)**: recovering the original `s`-`t`-paths from a
decomposition of the contracted graph runs in polynomial time. -/
theorem computableInPolyTime_uncontractPathList :
    ComputableInPolyTime
      (fun x : ((ℕ × Bool) × List ℕ) × List (List ℕ) =>
        uncontractPathList x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encNat encBool) (encList encNat)) (encList (encList encNat)))
      (encList (encList encNat)) := by
  unfold uncontractPathList
  let encIn :=
    encPair (encPair (encPair encNat encBool) (encList encNat)) (encList (encList encNat))
  let encQ := encPair encIn (encList encNat)
  let encR := encPair encQ encNat
  apply mapWithInput (snd _ _)
  have hq1 : ComputableInPolyTime (fun q : (((ℕ × Bool) × List ℕ) × List (List ℕ)) × List ℕ => q.1)
      encQ encIn := fst _ _
  have hq2 : ComputableInPolyTime (fun q : (((ℕ × Bool) × List ℕ) × List (List ℕ)) × List ℕ => q.2)
      encQ (encList encNat) := snd _ _
  have hexp : ComputableInPolyTime
      (fun q : (((ℕ × Bool) × List ℕ) × List (List ℕ)) × List ℕ =>
        q.2.flatMap fun e => if e ∈ q.1.1.2 then [e, q.1.1.1.1] else [e])
      encQ (encList encNat) := by
    apply flatMapWithInput hq2
    have hr1 : ComputableInPolyTime
        (fun r : ((((ℕ × Bool) × List ℕ) × List (List ℕ)) × List ℕ) × ℕ => r.1) encR encQ :=
      fst _ _
    have hr2 : ComputableInPolyTime
        (fun r : ((((ℕ × Bool) × List ℕ) × List (List ℕ)) × List ℕ) × ℕ => r.2) encR encNat :=
      snd _ _
    have hr_in := hr1.fst'
    have hr_new : ComputableInPolyTime
        (fun r : ((((ℕ × Bool) × List ℕ) × List (List ℕ)) × List ℕ) × ℕ => r.1.1.1.2)
        encR (encList encNat) := hr_in.fst'.snd'
    have hr_a0 : ComputableInPolyTime
        (fun r : ((((ℕ × Bool) × List ℕ) × List (List ℕ)) × List ℕ) × ℕ => r.1.1.1.1.1)
        encR encNat := hr_in.fst'.fst'.fst'
    have hcond : ComputableInPolyTime
        (fun r : ((((ℕ × Bool) × List ℕ) × List (List ℕ)) × List ℕ) × ℕ =>
          decide (r.2 ∈ r.1.1.1.2)) encR encBool :=
      decide_mem hr_new hr2
    have hthen : ComputableInPolyTime
        (fun r : ((((ℕ × Bool) × List ℕ) × List (List ℕ)) × List ℕ) × ℕ =>
          [r.2, r.1.1.1.1.1]) encR (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp
        (hr2.prod ((ComputableInPolyTime.cons encNat).comp (hr_a0.prod (const []))))
    have helse : ComputableInPolyTime
        (fun r : ((((ℕ × Bool) × List ℕ) × List (List ℕ)) × List ℕ) × ℕ => [r.2])
        encR (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp (hr2.prod (const []))
    exact (ComputableInPolyTime.ite hcond hthen helse).of_enc_eq fun r => by
      by_cases h : r.2 ∈ r.1.1.1.2 <;> simp [h]
  have hprep : ComputableInPolyTime
      (fun q : (((ℕ × Bool) × List ℕ) × List (List ℕ)) × List ℕ => q.1.1.1.2)
      encQ encBool := hq1.fst'.fst'.snd'
  have ha0 : ComputableInPolyTime
      (fun q : (((ℕ × Bool) × List ℕ) × List (List ℕ)) × List ℕ => q.1.1.1.1)
      encQ encNat := hq1.fst'.fst'.fst'
  have hcons : ComputableInPolyTime
      (fun q : (((ℕ × Bool) × List ℕ) × List (List ℕ)) × List ℕ =>
        q.1.1.1.1 :: (q.2.flatMap fun e => if e ∈ q.1.1.2 then [e, q.1.1.1.1] else [e]))
      encQ (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (ha0.prod hexp)
  exact ComputableInPolyTime.ite hprep hcons hexp

end PolyTimeRecovery

end Papers.arxiv_1706_07851
