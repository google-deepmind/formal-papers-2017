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

public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree.Syntax
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_1706_07851.FlowNP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Papers.arxiv_1706_07851.X3HS

/-!
# NP-Completeness of `KFD`, `UKFD {1, 2, 4}`, and `UKFR {1, 2, 4}` (Lemma 8)

We construct a single polynomial-time Karp reduction from `ThreeSATThree` (`3SAT-3`, where every
clause has width at most `3` and every variable occurs at most `3` times) into flow DAGs whose
source-leaving arcs all have flows in `{1, 2, 4}` and whose target path count is `k* = |A^+(s)|`.
Because every decomposition of size at most `|A^+(s)|` must saturate every source-leaving arc by a
unique path of weight `f(a) ∈ {1, 2, 4}`, the same gadget simultaneously proves NP-completeness of:

* `KFD` (`k`-Flow Decomposition): `KFD_npComplete`.
* `UKFD {1, 2, 4}` (`{1, 2, 4}`-`k`FD): `UKFD_124_npComplete` (binary `k`) and
  `UKFD_124_npComplete_unary` (unary `k`).
* **Lemma 8 (`main.tex:928-938`)**: `UKFR_124_npComplete` (`{1, 2, 4}`-`k`FR is NP-complete).
-/

public section

namespace Papers.arxiv_1706_07851

open Finset Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### General source-saturation equivalence for `{1, 2, 4}` source-leaving flows -/

/-- When every source-leaving arc has flow in `{1, 2, 4}`, a decomposition of size at most
`|A^+(s)|`, a `{1, 2, 4}`-decomposition of size `|A^+(s)|`, a prescribed-weight decomposition with
weights `ws = (outArcs s).map f`, and a 3-flow splitting with `f₁(a) + f₂(a) + f₄(a) = 1` on every
`a ∈ A^+(s)` are all equivalent. -/
theorem hasFlowDecompLe_card_outArcs_s_tfae {d : FlowDAG} (hval : d.IsValid)
    (h124 : ∀ a ∈ d.arcs, a.1.1 = d.source → a.2 ∈ ({1, 2, 4} : Set ℕ)) :
    let G := d.toStDAG hval
    let f := d.toStFlow hval
    let ws := (d.arcs.filter fun a => a.1.1 == d.source).map Prod.snd
    (HasFlowDecompLe G f ws.length ↔
      ∃ f1 f2 f4 : Fin d.arcs.length → ℕ, IsFlowSplit124 G f f1 f2 f4 ∧
        ∀ a ∈ G.outArcs G.s, f1 a + f2 a + f4 a = 1) ∧
    (HasWeightRestrictedFlowDecomp G f {1, 2, 4} ws.length ↔
      ∃ f1 f2 f4 : Fin d.arcs.length → ℕ, IsFlowSplit124 G f f1 f2 f4 ∧
        ∀ a ∈ G.outArcs G.s, f1 a + f2 a + f4 a = 1) ∧
    (HasPrescribedWeightFlowDecomp G f ws.length (fun j => ws[j.val]) ↔
      ∃ f1 f2 f4 : Fin d.arcs.length → ℕ, IsFlowSplit124 G f f1 f2 f4 ∧
        ∀ a ∈ G.outArcs G.s, f1 a + f2 a + f4 a = 1) := by
  intro G f ws
  have hws124 : ∀ w ∈ ws, w ∈ ({1, 2, 4} : Set ℕ) := by
    intro w hw
    simp only [ws, List.mem_map, List.mem_filter, beq_iff_eq] at hw
    obtain ⟨a, ⟨ha, hsrc⟩, rfl⟩ := hw
    exact h124 a ha hsrc
  have hcard_out : (G.outArcs G.s).card = ws.length := by
    have h1 : ∀ l : List ((ℕ × ℕ) × ℕ),
        (Finset.univ.filter fun a : Fin l.length => l[a.val].1.1 = d.source).card =
          (l.filter fun a => a.1.1 == d.source).length := by
      intro l
      induction l with
      | nil => simp
      | cons e rest ih =>
        have hsum :
            (∑ a : Fin (e :: rest).length, if (e :: rest)[a.val].1.1 = d.source then 1 else 0) =
            ∑ a : Fin (rest.length + 1), if (e :: rest)[a.val].1.1 = d.source then 1 else 0 := rfl
        rw [Finset.card_filter, hsum, Fin.sum_univ_succ, List.filter_cons]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
          ← Finset.card_filter, ih]
        by_cases h : e.1.1 = d.source <;> simp [h, Nat.add_comm]
    have hset : G.outArcs G.s =
        Finset.univ.filter fun a : Fin d.arcs.length => d.arcs[a.val].1.1 = d.source := by
      ext a
      simp [G, StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val]
    rw [hset, h1 d.arcs]
    simp [ws]
  have hcnt_out : ∀ c : ℕ,
      (G.outArcs G.s |>.filter fun a => f.val a = c).card = ws.count c := by
    intro c
    have h1 : ∀ l : List ((ℕ × ℕ) × ℕ),
        (Finset.univ.filter fun a : Fin l.length => l[a.val].1.1 = d.source ∧ l[a.val].2 = c).card =
          ((l.filter fun a => a.1.1 == d.source).map Prod.snd).count c := by
      intro l
      induction l with
      | nil => simp
      | cons e rest ih =>
        have hsum : (∑ a : Fin (e :: rest).length,
              if (e :: rest)[a.val].1.1 = d.source ∧ (e :: rest)[a.val].2 = c then 1 else 0) =
            ∑ a : Fin (rest.length + 1),
              if (e :: rest)[a.val].1.1 = d.source ∧ (e :: rest)[a.val].2 = c then 1 else 0 := rfl
        rw [Finset.card_filter, hsum, Fin.sum_univ_succ, List.filter_cons]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
          ← Finset.card_filter, ih]
        by_cases h1' : e.1.1 = d.source
        · by_cases h2' : e.2 = c <;> simp [h1', h2', Nat.add_comm]
        · simp [h1']
    have hset : (G.outArcs G.s).filter (fun a => f.val a = c) =
        Finset.univ.filter fun a : Fin d.arcs.length =>
          d.arcs[a.val].1.1 = d.source ∧ d.arcs[a.val].2 = c := by
      ext a
      simp [G, f, StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val,
        FlowDAG.toStFlow_val]
    rw [hset, h1 d.arcs]
  -- Core equivalence: `split with sum = 1 on outArcs s` implies `HasPrescribedWeightFlowDecomp`
  have h4_to_3 : (∃ f1 f2 f4 : Fin d.arcs.length → ℕ, IsFlowSplit124 G f f1 f2 f4 ∧
        ∀ a ∈ G.outArcs G.s, f1 a + f2 a + f4 a = 1) →
      HasPrescribedWeightFlowDecomp G f ws.length (fun j => ws[j.val]) := by
    rintro ⟨f1, f2, f4, hsp, hone⟩
    refine (hasPrescribedWeightFlowDecomp_124_iff_split hws124).2 ⟨f1, f2, f4, hsp, ?_, ?_, ?_⟩
    · rw [← hcnt_out 1, Finset.card_filter]
      refine Finset.sum_congr rfl fun a ha => ?_
      have h1 := hone a ha; have h2 := hsp.2.2.2 a; split_ifs with hf <;> omega
    · rw [← hcnt_out 2, Finset.card_filter]
      refine Finset.sum_congr rfl fun a ha => ?_
      have h1 := hone a ha; have h2 := hsp.2.2.2 a; split_ifs with hf <;> omega
    · rw [← hcnt_out 4, Finset.card_filter]
      refine Finset.sum_congr rfl fun a ha => ?_
      have h1 := hone a ha; have h2 := hsp.2.2.2 a; split_ifs with hf <;> omega
  have h3_to_2 : HasPrescribedWeightFlowDecomp G f ws.length (fun j => ws[j.val]) →
      HasWeightRestrictedFlowDecomp G f {1, 2, 4} ws.length := by
    rintro ⟨P, hdec⟩
    exact ⟨P, fun j => ws[j.val], hdec, fun j => hws124 _ (List.getElem_mem j.2)⟩
  have h2_to_1 : HasWeightRestrictedFlowDecomp G f {1, 2, 4} ws.length →
      HasFlowDecompLe G f ws.length := by
    rintro ⟨P, w, hdec, _⟩
    exact ⟨ws.length, le_rfl, P, w, hdec⟩
  have h1_to_4 : HasFlowDecompLe G f ws.length →
      ∃ f1 f2 f4 : Fin d.arcs.length → ℕ, IsFlowSplit124 G f f1 f2 f4 ∧
        ∀ a ∈ G.outArcs G.s, f1 a + f2 a + f4 a = 1 := by
    rintro ⟨k', hk'_le, P, w, hwpos, hdec⟩
    obtain ⟨ord⟩ := G.exists_topOrder
    have h2v : 1 < Fintype.card (Fin d.numVerts) := by linarith [G.two_le_card_verts]
    have hcard_le : (G.outArcs G.s).card ≤ k' := by
      rw [← ord.topCut_one]
      exact IsFlowDecomp.card_topCut_le ⟨hwpos, hdec⟩ ord le_rfl h2v
    have hk'_eq : k' = ws.length := by omega
    -- Each path crosses a unique arc in `outArcs s`; surjectivity + equal cardinality ⇒ bijection
    let cross : Fin k' → G.outArcs G.s := fun j =>
      ⟨((P j).crossArc ord le_rfl h2v).1,
       ord.topCut_one ▸ ((P j).crossArc ord le_rfl h2v).2⟩
    have hsurj : Function.Surjective cross := by
      rintro ⟨a, ha⟩
      have hpos : 0 < ∑ j : Fin k', if a ∈ (P j).arcs then w j else 0 := by
        rw [← hdec a]; exact f.pos a
      by_contra hnone
      push Not at hnone
      have h0 : ∑ j : Fin k', (if a ∈ (P j).arcs then w j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : a ∉ (P j).arcs := fun hmem =>
          hnone j (Subtype.ext ((P j).eq_crossArc_of_mem ord le_rfl h2v hmem
            (ord.topCut_one.symm ▸ ha)).symm)
        simp [hnot]
      omega
    have hbij : Function.Bijective cross :=
      (Fintype.bijective_iff_surjective_and_card cross).2 ⟨hsurj, by
        rw [Fintype.card_fin, Fintype.card_coe, hcard_out, hk'_eq]⟩
    have hw124 : ∀ j : Fin k', w j ∈ ({1, 2, 4} : Set ℕ) := by
      intro j
      let a : Fin d.arcs.length := (cross j).1
      have ha_out : a ∈ G.outArcs G.s := (cross j).2
      have hda := hdec a
      have hmem_j : a ∈ (P j).arcs := (P j).crossArc_mem ord le_rfl h2v
      have huniq : ∀ j' : Fin k', a ∈ (P j').arcs → j' = j := fun j' hmem' => by
        apply hbij.1
        apply Subtype.ext
        exact ((P j').eq_crossArc_of_mem ord le_rfl h2v hmem'
          (ord.topCut_one.symm ▸ ha_out)).symm
      rw [Finset.sum_eq_single j] at hda
      · simp only [hmem_j, ↓reduceIte] at hda
        rw [← hda, FlowDAG.toStFlow_val]
        have hsrc : d.arcs[a.val].1.1 = d.source := by
          simpa [G, StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val,
            FlowDAG.toStDAG_s_val] using ha_out
        exact h124 _ (List.getElem_mem a.2) hsrc
      · intro j' _ hne
        have hnot : a ∉ (P j').arcs := fun hm => hne (huniq j' hm)
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hwr : HasWeightRestrictedFlowDecomp G f {1, 2, 4} ws.length := by
      refine ⟨fun j => P ⟨j.val, hk'_eq.symm ▸ j.2⟩, fun j => w ⟨j.val, hk'_eq.symm ▸ j.2⟩,
        ⟨fun j => hwpos _, fun a => ?_⟩, fun j => hw124 _⟩
      rw [hdec a]
      exact Finset.sum_equiv (finCongr hk'_eq) (fun _ => by simp) fun j _ => by simp
    obtain ⟨f1, f2, f4, hsp, htot⟩ := hasWeightRestrictedFlowDecomp_124_iff_split.1 hwr
    refine ⟨f1, f2, f4, hsp, ?_⟩
    have hge1 : ∀ a ∈ G.outArcs G.s, 1 ≤ f1 a + f2 a + f4 a := fun a _ => by
      have hp := f.pos a; have hs := hsp.2.2.2 a; omega
    have hsum_eq : ∑ a ∈ G.outArcs G.s, (f1 a + f2 a + f4 a) = (G.outArcs G.s).card := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, htot, hcard_out]
    intro a ha
    by_contra hne
    have hgt : 2 ≤ f1 a + f2 a + f4 a := by have := hge1 a ha; omega
    have hlt : (G.outArcs G.s).card < ∑ b ∈ G.outArcs G.s, (f1 b + f2 b + f4 b) := by
      calc (G.outArcs G.s).card = ∑ _ ∈ G.outArcs G.s, 1 := by simp
        _ < ∑ b ∈ G.outArcs G.s, (f1 b + f2 b + f4 b) :=
            Finset.sum_lt_sum hge1 ⟨a, ha, by omega⟩
    omega
  exact ⟨⟨h1_to_4, fun h => h2_to_1 (h3_to_2 (h4_to_3 h))⟩,
    ⟨fun h => h1_to_4 (h2_to_1 h), fun h => h3_to_2 (h4_to_3 h)⟩,
    ⟨fun h => h1_to_4 (h2_to_1 (h3_to_2 h)), h4_to_3⟩⟩

/-! ### The `ThreeSATThree → {1, 2, 4}` Flow-DAG Reduction -/

/-- Number of occurrences of literal `(v, pol)` in CNF formula `φ`. -/
@[expose] def litCount (φ : CNF ℕ) (v : ℕ) (pol : Bool) : ℕ :=
  ((φ.flatMap id).filter fun l => l.1 == v && l.2 == pol).length

/-- Variables appearing both positively and negatively in `φ`. -/
@[expose] def mixedVars (φ : CNF ℕ) : List ℕ :=
  φ.distinctVars.filter fun v => !(litCount φ v true == 0) && !(litCount φ v false == 0)

/-- The 13 fixed arcs for mixed variable `i` (`A_i = 1+3i`, `T_i = 2+3i`, `F_i = 3+3i`). -/
@[expose] def varFixedBlock (i t : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  let a := 1 + 3 * i
  let tv := 2 + 3 * i
  let fv := 3 + 3 * i
  [((0, a), 4), ((0, a), 1), ((0, a), 1), ((0, a), 1), ((0, a), 1),
   ((a, tv), 4), ((a, fv), 4),
   ((0, tv), 2), ((0, tv), 2), ((tv, t), 4),
   ((0, fv), 2), ((0, fv), 2), ((fv, t), 4)]

/-- Fixed arcs for all `r` mixed variables. -/
@[expose] def varFixedArcs (r t : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (List.range r).flatMap fun i => varFixedBlock i t

/-- Wire arcs for a single literal `lit` inside clause `j`. -/
@[expose] def litWireBlock (mv : List ℕ) (j : ℕ) (lit : Literal ℕ) : List ((ℕ × ℕ) × ℕ) :=
  let cj := 1 + 3 * mv.length + j
  if decide (lit.1 ∈ mv) then
    let i := mv.idxOf lit.1
    [((if lit.2 then 2 + 3 * i else 3 + 3 * i, cj), 2)]
  else
    [((0, cj), 1), ((0, cj), 1)]

/-- Wire arcs for all literal occurrences in `φ`. -/
@[expose] def litWireArcs (φ : CNF ℕ) : List ((ℕ × ℕ) × ℕ) :=
  let mv := mixedVars φ
  (φ.zipIdx).flatMap fun cj => cj.1.flatMap fun lit => litWireBlock mv cj.2 lit

/-- Padding arcs from `T_i` and `F_i` to `t` so each has out-flow `8`. -/
@[expose] def varPadArcs (φ : CNF ℕ) : List ((ℕ × ℕ) × ℕ) :=
  let mv := mixedVars φ
  let t := 1 + 3 * mv.length + φ.length
  (mv.zipIdx).flatMap fun vi =>
    List.replicate (2 - litCount φ vi.1 true) ((2 + 3 * vi.2, t), 2) ++
    List.replicate (2 - litCount φ vi.1 false) ((3 + 3 * vi.2, t), 2)

/-- Padding arcs `s → C_j` and sink arcs `C_j → t` of flows `(4, 1, 1)` for each clause `j`. -/
@[expose] def clauseBlock (r t j len : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  let cj := 1 + 3 * r + j
  List.replicate (3 - len) ((0, cj), 2) ++
    [((cj, t), 4), ((cj, t), 1), ((cj, t), 1)]

/-- Clause padding and sink arcs across all clauses of `φ`. -/
@[expose] def clauseArcs (φ : CNF ℕ) : List ((ℕ × ℕ) × ℕ) :=
  let r := (mixedVars φ).length
  let t := 1 + 3 * r + φ.length
  (φ.zipIdx).flatMap fun cj => clauseBlock r t cj.2 cj.1.length

/-- Core flow DAG for a nonempty, empty-clause-free `3SAT-3` formula `φ`. -/
@[expose] def threeSAT3CoreDAG (φ : CNF ℕ) : FlowDAG :=
  let r := (mixedVars φ).length
  let m := φ.length
  let t := 1 + 3 * r + m
  FlowDAG.mk (t + 1) 0 t
    (varFixedArcs r t ++ litWireArcs φ ++ varPadArcs φ ++ clauseArcs φ)

/-- The `FlowDAG` produced from any CNF `φ` in the `ThreeSATThree` reduction. -/
@[expose] def threeSAT3FlowDAG (φ : CNF ℕ) : FlowDAG :=
  if ThreeSATThree.syntaxCheck φ && !(φ.any fun c => c.isEmpty) then
    if φ.isEmpty then FlowDAG.mk 2 0 1 [((0, 1), 1)]
    else threeSAT3CoreDAG φ
  else FlowDAG.mk 0 0 0 []

/-- Simultaneous Karp reduction `ThreeSATThree → KFD` (and `UKFD {1, 2, 4}`). -/
@[expose] def threeSAT3ToKFD (φ : CNF ℕ) : KFDInstance :=
  let d := threeSAT3FlowDAG φ
  KFDInstance.mk d (d.arcs.filter fun a => a.1.1 == d.source).length

/-- Simultaneous Karp reduction `ThreeSATThree → UKFR {1, 2, 4}`. -/
@[expose] def threeSAT3ToUKFR (φ : CNF ℕ) : UKFRInstance :=
  let d := threeSAT3FlowDAG φ
  UKFRInstance.mk d ((d.arcs.filter fun a => a.1.1 == d.source).map Prod.snd)

theorem varFixedBlock_eq_list (i t : ℕ) :
    varFixedBlock i t =
      let a := 1 + 3 * i; let tv := 2 + 3 * i; let fv := 3 + 3 * i
      [((0, a), 4), ((0, a), 1), ((0, a), 1), ((0, a), 1), ((0, a), 1),
       ((a, tv), 4), ((a, fv), 4), ((0, tv), 2), ((0, tv), 2), ((tv, t), 4),
       ((0, fv), 2), ((0, fv), 2), ((fv, t), 4)] := rfl

theorem varFixedArcs_eq_flatMap (r t : ℕ) :
    varFixedArcs r t = (List.range r).flatMap fun i => varFixedBlock i t := rfl

theorem litWireBlock_eq_ite (mv : List ℕ) (j : ℕ) (lit : Literal ℕ) :
    litWireBlock mv j lit =
      let cj := 1 + 3 * mv.length + j
      if decide (lit.1 ∈ mv) then
        let i := mv.idxOf lit.1
        [((if lit.2 then 2 + 3 * i else 3 + 3 * i, cj), 2)]
      else [((0, cj), 1), ((0, cj), 1)] := rfl

theorem litWireArcs_eq_flatMap (φ : CNF ℕ) :
    litWireArcs φ = (φ.zipIdx).flatMap fun cj =>
      cj.1.flatMap fun lit => litWireBlock (mixedVars φ) cj.2 lit := rfl

theorem varPadArcs_eq_flatMap (φ : CNF ℕ) :
    varPadArcs φ =
      let mv := mixedVars φ; let t := 1 + 3 * mv.length + φ.length
      (mv.zipIdx).flatMap fun vi =>
        List.replicate (2 - litCount φ vi.1 true) ((2 + 3 * vi.2, t), 2) ++
        List.replicate (2 - litCount φ vi.1 false) ((3 + 3 * vi.2, t), 2) := rfl

theorem clauseBlock_eq_append (r t j len : ℕ) :
    clauseBlock r t j len =
      let cj := 1 + 3 * r + j
      List.replicate (3 - len) ((0, cj), 2) ++ [((cj, t), 4), ((cj, t), 1), ((cj, t), 1)] := rfl

theorem clauseArcs_eq_flatMap (φ : CNF ℕ) :
    clauseArcs φ =
      let r := (mixedVars φ).length; let t := 1 + 3 * r + φ.length
      (φ.zipIdx).flatMap fun cj => clauseBlock r t cj.2 cj.1.length := rfl

theorem threeSAT3CoreDAG_numVerts (φ : CNF ℕ) :
    (threeSAT3CoreDAG φ).numVerts = 1 + 3 * (mixedVars φ).length + φ.length + 1 := rfl

theorem threeSAT3CoreDAG_source (φ : CNF ℕ) : (threeSAT3CoreDAG φ).source = 0 := rfl

theorem threeSAT3CoreDAG_sink (φ : CNF ℕ) :
    (threeSAT3CoreDAG φ).sink = 1 + 3 * (mixedVars φ).length + φ.length := rfl

theorem threeSAT3CoreDAG_arcs (φ : CNF ℕ) :
    (threeSAT3CoreDAG φ).arcs =
      varFixedArcs (mixedVars φ).length (1 + 3 * (mixedVars φ).length + φ.length) ++
        litWireArcs φ ++ varPadArcs φ ++ clauseArcs φ := rfl

theorem threeSAT3FlowDAG_of_empty (h : ThreeSATThree.syntaxCheck ([] : CNF ℕ) = true) :
    threeSAT3FlowDAG [] = FlowDAG.mk 2 0 1 [((0, 1), 1)] := by
  simp [threeSAT3FlowDAG, h]

theorem threeSAT3FlowDAG_of_nonempty {φ : CNF ℕ}
    (hgood : (ThreeSATThree.syntaxCheck φ && !(φ.any fun c => c.isEmpty)) = true)
    (hemp : φ.isEmpty = false) :
    threeSAT3FlowDAG φ = threeSAT3CoreDAG φ := by
  simp [threeSAT3FlowDAG, hgood, hemp]

theorem threeSAT3FlowDAG_of_invalid {φ : CNF ℕ}
    (hbad : ¬ (ThreeSATThree.syntaxCheck φ && !(φ.any fun c => c.isEmpty)) = true) :
    threeSAT3FlowDAG φ = FlowDAG.mk 0 0 0 [] := by
  simp [threeSAT3FlowDAG, hbad]

theorem threeSAT3ToKFD_dag (φ : CNF ℕ) : (threeSAT3ToKFD φ).dag = threeSAT3FlowDAG φ := rfl

theorem threeSAT3ToKFD_k (φ : CNF ℕ) :
    (threeSAT3ToKFD φ).k =
      ((threeSAT3FlowDAG φ).arcs.filter fun a => a.1.1 == (threeSAT3FlowDAG φ).source).length :=
  rfl

theorem threeSAT3ToUKFR_dag (φ : CNF ℕ) : (threeSAT3ToUKFR φ).dag = threeSAT3FlowDAG φ := rfl

theorem threeSAT3ToUKFR_weights (φ : CNF ℕ) :
    (threeSAT3ToUKFR φ).weights =
      ((threeSAT3FlowDAG φ).arcs.filter fun a => a.1.1 == (threeSAT3FlowDAG φ).source).map
        Prod.snd := rfl

/-! ### Polynomial-time computability of the reduction -/

open ComputableInPolyTime in
private theorem computableInPolyTime_litCount {α : Type} {enc : α ↪ List Bool}
    {φ : α → CNF ℕ} {v : α → ℕ}
    (hφ : ComputableInPolyTime φ enc encCNF)
    (hv : ComputableInPolyTime v enc encNat) (pol : Bool) :
    ComputableInPolyTime (fun x => litCount (φ x) (v x) pol) enc encUnary := by
  let encLit := encPair encNat encBool
  let encCl := encList encLit
  unfold litCount
  have hflat : ComputableInPolyTime (fun x => (φ x).flatMap id) enc (encList encLit) :=
    flatMapWithInput hφ (snd enc encCl)
  have hfilt : ComputableInPolyTime
      (fun x => ((φ x).flatMap id).filter fun l => l.1 == v x && l.2 == pol)
      enc (encList encLit) := by
    apply filterWithInput hflat
    have hl := snd enc encLit
    have h1 := cpoly_beq_nat hl.fst' (hv.comp (fst enc encLit))
    have h2 : ComputableInPolyTime (fun p : α × Literal ℕ => p.2.2 == pol)
        (encPair enc encLit) encBool := by
      cases pol
      · convert bool_not.comp hl.snd' using 1; ext p; simp
      · convert hl.snd' using 1; ext p; simp
    exact bool_and' h1 h2
  exact (length_list encLit).comp hfilt

open ComputableInPolyTime in
private theorem computableInPolyTime_mixedVars :
    ComputableInPolyTime mixedVars encCNF (encList encNat) := by
  unfold mixedVars
  apply filterWithInput (CNF.computableInPolyTime_distinctVars encNat)
  have ht := computableInPolyTime_litCount (fst encCNF encNat) (snd encCNF encNat) true
  have hf := computableInPolyTime_litCount (fst encCNF encNat) (snd encCNF encNat) false
  exact bool_and' (bool_not.comp (cpoly_beq_unary ht (.const 0)))
    (bool_not.comp (cpoly_beq_unary hf (.const 0)))

open ComputableInPolyTime in
private theorem computableInPolyTime_varFixedBlock :
    ComputableInPolyTime (fun p : ℕ × ℕ => varFixedBlock p.1 p.2)
      (encPair encUnary encNat) (encList (encPair (encPair encNat encNat) encNat)) := by
  let encArc := encPair (encPair encNat encNat) encNat
  let encIn := encPair encUnary encNat
  have hiB : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encIn encNat :=
    unary_to_binary.comp (fst encUnary encNat)
  have ht : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encIn encNat := snd encUnary encNat
  have h3i := binary_mul' (.const 3) hiB
  have ha := binary_add' (.const 1) h3i
  have htv := binary_add' (.const 2) h3i
  have hfv := binary_add' (.const 3) h3i
  have mkA {u w c : ℕ × ℕ → ℕ}
      (hu : ComputableInPolyTime u encIn encNat) (hw : ComputableInPolyTime w encIn encNat)
      (hc : ComputableInPolyTime c encIn encNat) :
      ComputableInPolyTime (fun p => ((u p, w p), c p)) encIn encArc := (hu.prod hw).prod hc
  have e1 := mkA (.const 0) ha (.const 4)
  have e2 := mkA (.const 0) ha (.const 1)
  have e6 := mkA ha htv (.const 4)
  have e7 := mkA ha hfv (.const 4)
  have e8 := mkA (.const 0) htv (.const 2)
  have e10 := mkA htv ht (.const 4)
  have e11 := mkA (.const 0) hfv (.const 2)
  have e13 := mkA hfv ht (.const 4)
  unfold varFixedBlock
  exact cons' e1 (cons' e2 (cons' e2 (cons' e2 (cons' e2 (cons' e6 (cons' e7
    (cons' e8 (cons' e8 (cons' e10 (cons' e11 (cons' e11 (cons' e13 (.const [])))))))))))))

open ComputableInPolyTime in
private theorem computableInPolyTime_litWireBlock :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × Literal ℕ => litWireBlock p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encUnary) (encPair encNat encBool))
      (encList (encPair (encPair encNat encNat) encNat)) := by
  let encArc := encPair (encPair encNat encNat) encNat
  let encLit := encPair encNat encBool
  let encIn := encPair (encPair (encList encNat) encUnary) encLit
  have hmv := (fst (encPair (encList encNat) encUnary) encLit).fst'
  have hjU := (fst (encPair (encList encNat) encUnary) encLit).snd'
  have hlit := snd (encPair (encList encNat) encUnary) encLit
  have hrB := unary_to_binary.comp ((length_list encNat).comp hmv)
  have hcj := binary_add' (binary_add' (.const 1) (binary_mul' (.const 3) hrB))
    (unary_to_binary.comp hjU)
  have hmem := decide_mem hmv hlit.fst'
  have hidxB := unary_to_binary.comp (idxOfWithInput hmv hlit.fst')
  have h3idx := binary_mul' (.const 3) hidxB
  have hsrc := ite' hlit.snd' (binary_add' (.const 2) h3idx) (binary_add' (.const 3) h3idx)
  have hbranch1 : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × Literal ℕ =>
        [((if p.2.2 then 2 + 3 * p.1.1.idxOf p.2.1 else 3 + 3 * p.1.1.idxOf p.2.1,
           1 + 3 * p.1.1.length + p.1.2), 2)])
      encIn (encList encArc) :=
    cons' ((hsrc.prod hcj).prod (.const 2)) (.const [])
  have hpure : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × Literal ℕ => ((0, 1 + 3 * p.1.1.length + p.1.2), 1))
      encIn encArc :=
    ((ComputableInPolyTime.const (encIn := encIn) (encOut := encNat) 0).prod hcj).prod
      (.const (encOut := encNat) 1)
  have hbranch2 := cons' hpure (cons' hpure (.const []))
  unfold litWireBlock
  exact ite' hmem hbranch1 hbranch2

open ComputableInPolyTime in
private theorem computableInPolyTime_clauseBlock :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => clauseBlock p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encNat) (encPair encUnary encUnary))
      (encList (encPair (encPair encNat encNat) encNat)) := by
  let encArc := encPair (encPair encNat encNat) encNat
  let encA := encPair encUnary encNat
  let encB := encPair encUnary encUnary
  let encIn := encPair encA encB
  have hrB := unary_to_binary.comp (fst encA encB).fst'
  have ht := (fst encA encB).snd'
  have hjB := unary_to_binary.comp (snd encA encB).fst'
  have hlenU := (snd encA encB).snd'
  have hcj := binary_add' (binary_add' (.const 1) (binary_mul' (.const 3) hrB)) hjB
  have hpadCnt := unary_sub.comp ((ComputableInPolyTime.const (encIn := encIn)
    (encOut := encUnary) 3).prod hlenU)
  have hpadArc : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => ((0, 1 + 3 * p.1.1 + p.2.1), 2)) encIn encArc :=
    ((ComputableInPolyTime.const (encIn := encIn) (encOut := encNat) 0).prod hcj).prod
      (.const (encOut := encNat) 2)
  have hrep := replicate (encA := encArc) hpadCnt hpadArc
  have htail : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        [((1 + 3 * p.1.1 + p.2.1, p.1.2), 4), ((1 + 3 * p.1.1 + p.2.1, p.1.2), 1),
          ((1 + 3 * p.1.1 + p.2.1, p.1.2), 1)]) encIn (encList encArc) :=
    cons' ((hcj.prod ht).prod (.const (encOut := encNat) 4))
      (cons' ((hcj.prod ht).prod (.const (encOut := encNat) 1))
        (cons' ((hcj.prod ht).prod (.const (encOut := encNat) 1))
          (.const (encOut := encList encArc) [])))
  unfold clauseBlock
  exact (listAppend encArc).comp (hrep.prod htail)

private theorem cpoly_of_funEq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encIn encOut :=
  (funext h) ▸ hf

open ComputableInPolyTime in
private theorem computableInPolyTime_varFixedArcs :
    ComputableInPolyTime (fun p : ℕ × ℕ => varFixedArcs p.1 p.2)
      (encPair encUnary encNat) (encList (encPair (encPair encNat encNat) encNat)) := by
  let encIn := encPair encUnary encNat
  unfold varFixedArcs
  refine flatMapWithInput (unary_range' (fst encUnary encNat)) ?_
  have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encPair encIn encUnary) encUnary := snd encIn encUnary
  have h2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encPair encIn encUnary) encNat :=
    cpoly_of_funEq ((snd encUnary encNat).comp (fst encIn encUnary)) fun _ => rfl
  exact cpoly_of_funEq (computableInPolyTime_varFixedBlock.comp (h1.prod h2)) fun _ => rfl

open ComputableInPolyTime in
private theorem computableInPolyTime_threeSAT3CoreDAG :
    ComputableInPolyTime threeSAT3CoreDAG encCNF encFlowDAG := by
  let encArc := encPair (encPair encNat encNat) encNat
  let encLit := encPair encNat encBool
  let encCl := encList encLit
  have hmv : ComputableInPolyTime mixedVars encCNF (encList encNat) :=
    computableInPolyTime_mixedVars
  have hrU : ComputableInPolyTime (fun φ : CNF ℕ => (mixedVars φ).length) encCNF encUnary :=
    cpoly_of_funEq ((length_list encNat).comp hmv) fun _ => rfl
  have hmU : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    cpoly_of_funEq ((length_list encCl).comp (id' (encIn := encCNF))) fun _ => rfl
  have htU : ComputableInPolyTime
      (fun φ : CNF ℕ => 1 + 3 * (mixedVars φ).length + φ.length) encCNF encUnary :=
    unary_add' (unary_add' (.const 1) (unary_mul' (.const 3) hrU)) hmU
  have htB : ComputableInPolyTime
      (fun φ : CNF ℕ => 1 + 3 * (mixedVars φ).length + φ.length) encCNF encNat :=
    cpoly_of_funEq (unary_to_binary.comp htU) fun _ => rfl
  have hnvU : ComputableInPolyTime
      (fun φ : CNF ℕ => 1 + 3 * (mixedVars φ).length + φ.length + 1) encCNF encUnary :=
    unary_add' htU (.const 1)
  have h1 : ComputableInPolyTime
      (fun φ : CNF ℕ => varFixedArcs (mixedVars φ).length (1 + 3 * (mixedVars φ).length + φ.length))
      encCNF (encList encArc) :=
    cpoly_of_funEq (computableInPolyTime_varFixedArcs.comp (hrU.prod htB)) fun _ => rfl
  have h2 : ComputableInPolyTime litWireArcs encCNF (encList encArc) := by
    unfold litWireArcs
    refine flatMapWithInput ((zipIdx encCl).comp (id' (encIn := encCNF))) ?_
    let encQ := encPair encCNF (encPair encCl encUnary)
    refine flatMapWithInput (snd encCNF (encPair encCl encUnary)).fst' ?_
    have hrmv : ComputableInPolyTime
        (fun p : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => mixedVars p.1.1)
        (encPair encQ encLit) (encList encNat) :=
      hmv.comp ((fst encCNF (encPair encCl encUnary)).comp (fst encQ encLit))
    have hrj : ComputableInPolyTime (fun p : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => p.1.2.2)
        (encPair encQ encLit) encUnary :=
      (snd encCNF (encPair encCl encUnary)).snd'.comp (fst encQ encLit)
    exact cpoly_of_funEq (computableInPolyTime_litWireBlock.comp
      ((hrmv.prod hrj).prod (snd encQ encLit))) fun _ => rfl
  have h3 : ComputableInPolyTime varPadArcs encCNF (encList encArc) := by
    unfold varPadArcs
    refine flatMapWithInput ((zipIdx encNat).comp hmv) ?_
    let encQ := encPair encCNF (encPair encNat encUnary)
    have hqφ : ComputableInPolyTime (fun q : CNF ℕ × (ℕ × ℕ) => q.1) encQ encCNF :=
      fst encCNF (encPair encNat encUnary)
    have hqv : ComputableInPolyTime (fun q : CNF ℕ × (ℕ × ℕ) => q.2.1) encQ encNat :=
      (snd encCNF (encPair encNat encUnary)).fst'
    have hqiB : ComputableInPolyTime (fun q : CNF ℕ × (ℕ × ℕ) => q.2.2) encQ encNat :=
      unary_to_binary.comp (snd encCNF (encPair encNat encUnary)).snd'
    have hqt : ComputableInPolyTime
        (fun q : CNF ℕ × (ℕ × ℕ) => 1 + 3 * (mixedVars q.1).length + q.1.length) encQ encNat :=
      htB.comp hqφ
    have h3i : ComputableInPolyTime (fun q : CNF ℕ × (ℕ × ℕ) => 3 * q.2.2) encQ encNat :=
      binary_mul' (.const 3) hqiB
    have hcntT := unary_sub.comp ((ComputableInPolyTime.const (encIn := encQ)
      (encOut := encUnary) 2).prod (computableInPolyTime_litCount hqφ hqv true))
    have hcntF := unary_sub.comp ((ComputableInPolyTime.const (encIn := encQ)
      (encOut := encUnary) 2).prod (computableInPolyTime_litCount hqφ hqv false))
    have harcT : ComputableInPolyTime
        (fun q : CNF ℕ × (ℕ × ℕ) =>
          ((2 + 3 * q.2.2, 1 + 3 * (mixedVars q.1).length + q.1.length), 2))
        encQ encArc := ((binary_add' (.const 2) h3i).prod hqt).prod (.const (encOut := encNat) 2)
    have harcF : ComputableInPolyTime
        (fun q : CNF ℕ × (ℕ × ℕ) =>
          ((3 + 3 * q.2.2, 1 + 3 * (mixedVars q.1).length + q.1.length), 2))
        encQ encArc := ((binary_add' (.const 3) h3i).prod hqt).prod (.const (encOut := encNat) 2)
    exact (listAppend encArc).comp
      ((replicate (encA := encArc) hcntT harcT).prod (replicate (encA := encArc) hcntF harcF))
  have h4 : ComputableInPolyTime clauseArcs encCNF (encList encArc) := by
    unfold clauseArcs
    refine flatMapWithInput ((zipIdx encCl).comp (id' (encIn := encCNF))) ?_
    let encQ := encPair encCNF (encPair encCl encUnary)
    have hqφ : ComputableInPolyTime (fun q : CNF ℕ × (Clause ℕ × ℕ) => q.1) encQ encCNF :=
      fst encCNF (encPair encCl encUnary)
    have hqc : ComputableInPolyTime (fun q : CNF ℕ × (Clause ℕ × ℕ) => q.2.1) encQ encCl :=
      (snd encCNF (encPair encCl encUnary)).fst'
    have hqj : ComputableInPolyTime (fun q : CNF ℕ × (Clause ℕ × ℕ) => q.2.2) encQ encUnary :=
      (snd encCNF (encPair encCl encUnary)).snd'
    have hqr : ComputableInPolyTime
        (fun q : CNF ℕ × (Clause ℕ × ℕ) => (mixedVars q.1).length) encQ encUnary :=
      hrU.comp hqφ
    have hqt : ComputableInPolyTime
        (fun q : CNF ℕ × (Clause ℕ × ℕ) => 1 + 3 * (mixedVars q.1).length + q.1.length)
        encQ encNat := htB.comp hqφ
    have hqlen : ComputableInPolyTime
        (fun q : CNF ℕ × (Clause ℕ × ℕ) => q.2.1.length) encQ encUnary :=
      (length_list encLit).comp hqc
    exact cpoly_of_funEq (computableInPolyTime_clauseBlock.comp
      ((hqr.prod hqt).prod (hqj.prod hqlen))) fun _ => rfl
  have h12 : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        varFixedArcs (mixedVars φ).length (1 + 3 * (mixedVars φ).length + φ.length) ++
          litWireArcs φ)
      encCNF (encList encArc) :=
    cpoly_of_funEq ((listAppend encArc).comp (h1.prod h2)) fun _ => rfl
  have h123 : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        varFixedArcs (mixedVars φ).length (1 + 3 * (mixedVars φ).length + φ.length) ++
          litWireArcs φ ++ varPadArcs φ)
      encCNF (encList encArc) :=
    cpoly_of_funEq ((listAppend encArc).comp (h12.prod h3)) fun _ => rfl
  have harcs : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        varFixedArcs (mixedVars φ).length (1 + 3 * (mixedVars φ).length + φ.length) ++
          litWireArcs φ ++ varPadArcs φ ++ clauseArcs φ)
      encCNF (encList encArc) :=
    cpoly_of_funEq ((listAppend encArc).comp (h123.prod h4)) fun _ => rfl
  unfold threeSAT3CoreDAG
  exact computableInPolyTime_FlowDAG_mk hnvU (.const 0) htB harcs

open ComputableInPolyTime in
theorem computableInPolyTime_threeSAT3FlowDAG :
    ComputableInPolyTime threeSAT3FlowDAG encCNF encFlowDAG := by
  let encCl := encList (encPair encNat encBool)
  have hsyn := ThreeSATThree.computableInPolyTime_syntaxCheck
  have hnoEmpty : ComputableInPolyTime
      (fun φ : CNF ℕ => !(φ.any fun c => c.isEmpty)) encCNF encBool :=
    bool_not.comp (anyWithInput (id' (encIn := encCNF))
      (show ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.isEmpty)
          (encPair encCNF encCl) encBool from
        (listIsEmpty' (encPair encNat encBool)).comp (snd encCNF encCl)))
  have hcond1 := bool_and' hsyn hnoEmpty
  have hisEmpty := (listIsEmpty' encCl).comp (id' (encIn := encCNF))
  unfold threeSAT3FlowDAG
  exact ite' hcond1
    (ite' hisEmpty (.const (FlowDAG.mk 2 0 1 [((0, 1), 1)])) computableInPolyTime_threeSAT3CoreDAG)
    (.const (FlowDAG.mk 0 0 0 []))

open ComputableInPolyTime in
private lemma computableInPolyTime_threeSAT3_sourceArcs :
    ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (threeSAT3FlowDAG φ).arcs.filter fun a => a.1.1 == (threeSAT3FlowDAG φ).source)
      encCNF (encList (encPair (encPair encNat encNat) encNat)) := by
  let encArc := encPair (encPair encNat encNat) encNat
  have hd := computableInPolyTime_threeSAT3FlowDAG
  apply filterWithInput (computableInPolyTime_FlowDAG_arcs.comp hd)
  exact cpoly_beq_nat (snd encCNF encArc).fst'.fst'
    (computableInPolyTime_FlowDAG_source.comp (hd.comp (fst encCNF encArc)))

open ComputableInPolyTime in
theorem computableInPolyTime_threeSAT3ToKFD :
    ComputableInPolyTime threeSAT3ToKFD encCNF encKFD := by
  unfold threeSAT3ToKFD
  exact computableInPolyTime_KFD_mk computableInPolyTime_threeSAT3FlowDAG
    (unary_to_binary.comp ((length_list _).comp computableInPolyTime_threeSAT3_sourceArcs))

open ComputableInPolyTime in
theorem computableInPolyTime_threeSAT3ToKFD_unary :
    ComputableInPolyTime threeSAT3ToKFD encCNF encKFDUnary := by
  unfold threeSAT3ToKFD
  exact computableInPolyTime_KFDUnary_mk computableInPolyTime_threeSAT3FlowDAG
    ((length_list _).comp computableInPolyTime_threeSAT3_sourceArcs)

open ComputableInPolyTime in
theorem computableInPolyTime_threeSAT3ToUKFR :
    ComputableInPolyTime threeSAT3ToUKFR encCNF encUKFR := by
  unfold threeSAT3ToUKFR
  exact computableInPolyTime_UKFR_mk computableInPolyTime_threeSAT3FlowDAG
    ((map (snd (encPair encNat encNat) encNat)).comp computableInPolyTime_threeSAT3_sourceArcs)

/-! ### Structural properties of `litCount`, `mixedVars`, and `threeSAT3CoreDAG` -/

lemma litCount_eq_sum (φ : CNF ℕ) (v : ℕ) (pol : Bool) :
    litCount φ v pol = (φ.map fun c => (c.filter fun l => l.1 == v && l.2 == pol).length).sum := by
  unfold litCount
  induction φ with
  | nil => simp
  | cons c rest ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ih]
    rfl

lemma litCount_add_eq_vars_count (φ : CNF ℕ) (v : ℕ) :
    litCount φ v true + litCount φ v false = φ.vars.count v := by
  rw [litCount_eq_sum, litCount_eq_sum]
  induction φ with
  | nil => simp [CNF.vars]
  | cons c rest ih =>
    have hvars : CNF.vars (c :: rest) = c.map Prod.fst ++ CNF.vars rest := by
      simp [CNF.vars]
    rw [hvars, List.count_append, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have hc : (c.filter fun l => l.1 == v && l.2 == true).length +
        (c.filter fun l => l.1 == v && l.2 == false).length = (c.map Prod.fst).count v := by
      have ht : (fun l : Literal ℕ => l.1 == v && l.2 == true) = fun l => l.1 == v && l.2 := by
        ext l; cases l.2 <;> simp
      have hf : (fun l : Literal ℕ => l.1 == v && l.2 == false) = fun l => l.1 == v && !l.2 := by
        ext l; cases l.2 <;> simp
      rw [ht, hf]
      clear hvars
      induction c with
      | nil => simp
      | cons l r ihc =>
        rcases l with ⟨u, b⟩
        rw [List.filter_cons, List.filter_cons, List.map_cons, List.count_cons, ← ihc]
        cases b <;> by_cases h : u = v <;> simp [h] <;> omega
    omega

lemma litCount_pos_iff (φ : CNF ℕ) (v : ℕ) (pol : Bool) :
    0 < litCount φ v pol ↔ ∃ c ∈ φ, (v, pol) ∈ c := by
  rw [litCount_eq_sum]
  induction φ with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    have hc : 0 < (c.filter fun l => l.1 == v && l.2 == pol).length ↔ (v, pol) ∈ c := by
      rw [List.length_pos_iff_exists_mem]
      simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun ⟨⟨u, b⟩, hm, hu, hb⟩ => by subst hu; subst hb; exact hm,
        fun hm => ⟨(v, pol), hm, rfl, rfl⟩⟩
    constructor
    · intro h
      by_cases h1 : 0 < (c.filter fun l => l.1 == v && l.2 == pol).length
      · exact ⟨c, Or.inl rfl, hc.1 h1⟩
      · obtain ⟨c', hc', hmem⟩ := ih.1 (by omega)
        exact ⟨c', Or.inr hc', hmem⟩
    · rintro ⟨c', rfl | hc', hmem⟩
      · have := hc.2 hmem; omega
      · have := ih.2 ⟨c', hc', hmem⟩; omega

lemma mem_mixedVars_iff (φ : CNF ℕ) (v : ℕ) :
    v ∈ mixedVars φ ↔ 0 < litCount φ v true ∧ 0 < litCount φ v false := by
  simp only [mixedVars, List.mem_filter, CNF.mem_distinctVars, Bool.and_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨Nat.pos_of_ne_zero h1, Nat.pos_of_ne_zero h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1.ne', h2.ne'⟩
    obtain ⟨c, hc, hmem⟩ := (litCount_pos_iff φ v true).1 h1
    exact CNF.mem_vars.2 ⟨c, hc, true, hmem⟩

lemma nodup_mixedVars (φ : CNF ℕ) : (mixedVars φ).Nodup :=
  (CNF.nodup_distinctVars φ).filter _

lemma litCount_le_two_of_mem_mixedVars {φ : CNF ℕ}
    (hocc : ∀ v, φ.vars.count v ≤ 3) {v : ℕ} (hv : v ∈ mixedVars φ) :
    1 ≤ litCount φ v true ∧ litCount φ v true ≤ 2 ∧
      1 ≤ litCount φ v false ∧ litCount φ v false ≤ 2 := by
  obtain ⟨h1, h2⟩ := (mem_mixedVars_iff φ v).1 hv
  have hsum := litCount_add_eq_vars_count φ v
  have hle := hocc v
  omega

/-- Helper: weighted sum over a list filtered by a predicate distributes over `flatMap`. -/
lemma list_filter_map_sum_flatMap {α β : Type*} (l : List α) (f : α → List β)
    (p : β → Bool) (w : β → ℕ) :
    (((l.flatMap f).filter p).map w).sum =
      (l.map fun a => (((f a).filter p).map w).sum).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.filter_append, List.map_append, ih]

private lemma list_filter_map_sum_append {α : Type*} (l₁ l₂ : List α) (p : α → Bool) (w : α → ℕ) :
    (((l₁ ++ l₂).filter p).map w).sum =
      ((l₁.filter p).map w).sum + ((l₂.filter p).map w).sum := by
  simp [List.filter_append, List.map_append]

private lemma list_filter_map_sum_eq_zero {α : Type*} (l : List α) (f : α → ℕ) (v : ℕ) (w : α → ℕ)
    (h : ∀ a ∈ l, f a ≠ v) : ((l.filter fun a => f a == v).map w).sum = 0 := by
  rw [List.filter_eq_nil_iff.2 fun a ha => by simp [h a ha]]; rfl

lemma list_filter_map_sum_replicate {α : Type*} (n : ℕ) (x : α) (p : α → Bool)
    (w : α → ℕ) :
    (((List.replicate n x).filter p).map w).sum = if p x then n * w x else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.filter_cons]
    cases h : p x
    · simp [h]
    · simp [h, Nat.succ_mul, Nat.add_comm]

lemma list_sum_map_ite_range (n k val : ℕ) (hk : k < n) :
    ((List.range n).map fun i => if i = k then val else 0).sum = val := by
  have h : ∀ m, ((List.range m).map fun i => if i = k then val else 0).sum =
      if k < m then val else 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_singleton, List.sum_singleton]
      by_cases h1 : m = k
      · subst h1; simp
      · have hlt : k < m + 1 ↔ k < m := by omega
        simp [h1, hlt]
  simp [h n, hk]

lemma list_sum_map_ite_zipIdx {α : Type*} (l : List α) (j : ℕ) (f : α → ℕ)
    (hj : j < l.length) :
    ((l.zipIdx).map fun x => if x.2 = j then f x.1 else 0).sum = f l[j] := by
  have h : ∀ (l : List α) (s : ℕ),
      ((l.zipIdx s).map fun x => if x.2 = j then f x.1 else 0).sum =
        if h' : s ≤ j ∧ j < s + l.length then f (l[j - s]'(by omega)) else 0 := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons a rest ih =>
      intro s
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (s + 1)]
      by_cases h1 : s = j
      · subst h1
        simp
      · simp only [h1, ↓reduceIte, zero_add]
        by_cases h3 : s + 1 ≤ j ∧ j < s + 1 + rest.length
        · have h4 : s ≤ j ∧ j < s + (a :: rest).length := by simp; omega
          have hsub : j - s = (j - (s + 1)) + 1 := by omega
          simp only [h3, h4, hsub, List.getElem_cons_succ]
        · have h4 : ¬ (s ≤ j ∧ j < s + (a :: rest).length) := by simp; omega
          simp only [h3, h4, ↓reduceDIte]
  rw [h l 0]
  simp [hj]

lemma list_sum_map_zero {α : Type*} (l : List α) : (l.map fun _ => (0 : ℕ)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp

/-- Sum of `g` over `litWireArcs` leaving `2 + 3*i` (when `pol = true`) or `3 + 3*i` (when
`pol = false`), for `i < (mixedVars φ).length`. -/
private lemma litWireArcs_out_sum_var (φ : CNF ℕ) {i : ℕ} (hi : i < (mixedVars φ).length)
    (pol : Bool) :
    let v := (mixedVars φ)[i]
    let u := if pol then 2 + 3 * i else 3 + 3 * i
    (((litWireArcs φ).filter fun a => a.1.1 == u).map Prod.snd).sum =
      2 * litCount φ v pol := by
  intro v u
  set mv := mixedVars φ
  have hnodup := nodup_mixedVars φ
  have hidx_eq : ∀ w : ℕ, (w ∈ mv ∧ mv.idxOf w = i) ↔ w = v := fun w => by
    constructor
    · rintro ⟨hw, hidx⟩
      have hget := List.getElem_idxOf (List.idxOf_lt_length_of_mem hw)
      have hcongr : mv[mv.idxOf w]'(List.idxOf_lt_length_of_mem hw) = mv[i]'hi := by congr 1
      exact hget.symm.trans hcongr
    · rintro rfl
      exact ⟨List.getElem_mem hi, hnodup.idxOf_getElem i hi⟩
  unfold litWireArcs
  rw [litCount_eq_sum, list_filter_map_sum_flatMap]
  have hzip : (φ.zipIdx).map (fun cj =>
      (((cj.1.flatMap fun lit => litWireBlock mv cj.2 lit).filter fun a => a.1.1 == u).map
        Prod.snd).sum) =
      φ.map (fun c => 2 * (c.filter fun l => l.1 == v && l.2 == pol).length) := by
    have hgen : ∀ (l : List (Clause ℕ)) (s : ℕ),
        (l.zipIdx s).map (fun cj =>
          (((cj.1.flatMap fun lit => litWireBlock mv cj.2 lit).filter fun a => a.1.1 == u).map
            Prod.snd).sum) =
        l.map (fun c => 2 * (c.filter fun l => l.1 == v && l.2 == pol).length) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons c rest ih =>
        intro s
        rw [List.zipIdx_cons, List.map_cons, List.map_cons, ih (s + 1)]
        congr 1
        rw [list_filter_map_sum_flatMap]
        induction c with
        | nil => simp
        | cons lit r ihr =>
          rw [List.map_cons, List.sum_cons, List.filter_cons, ihr]
          unfold litWireBlock
          by_cases hmem : lit.1 ∈ mv
          · simp only [hmem, decide_true, ↓reduceIte, List.filter_cons, List.filter_nil]
            have hcond : ((if lit.2 then 2 + 3 * mv.idxOf lit.1 else 3 + 3 * mv.idxOf lit.1) == u) =
                (lit.1 == v && lit.2 == pol) := by
              rw [Bool.eq_iff_iff]
              simp only [beq_iff_eq, Bool.and_eq_true, u]
              constructor
              · intro heq
                have hpol : lit.2 = pol := by
                  cases hl2 : lit.2 <;> cases hp : pol <;> simp [hl2, hp] at heq ⊢ <;> omega
                have hidx : mv.idxOf lit.1 = i := by
                  cases hl2 : lit.2 <;> cases hp : pol <;> simp [hl2, hp] at heq hpol <;> omega
                exact ⟨(hidx_eq lit.1).1 ⟨hmem, hidx⟩, hpol⟩
              · rintro ⟨hv', hpol⟩
                have hidx : mv.idxOf lit.1 = i := ((hidx_eq lit.1).2 hv').2
                rw [hpol, hidx]
            rw [hcond]
            cases h : (lit.1 == v && lit.2 == pol)
            · simp
            · simp; omega
          · have hne : lit.1 ≠ v := fun heq => hmem (heq ▸ List.getElem_mem hi)
            have hu0 : (0 == u) = false := by
              rw [beq_eq_false_iff_ne]; cases pol <;> simp [u] <;> omega
            simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
              List.filter_nil, hu0, List.map_nil, List.sum_nil, zero_add]
            simp [hne]
    exact hgen φ 0
  rw [hzip]
  have hmul : ∀ l : List ℕ, (l.map (2 * ·)).sum = 2 * l.sum := by
    intro l; induction l with | nil => simp | cons a r ih => simp [ih, Nat.mul_add]
  simpa [List.map_map, Function.comp_def] using hmul
    (φ.map fun c => (c.filter fun l => l.1 == v && l.2 == pol).length)

/-- Validity of `threeSAT3CoreDAG φ` for every nonempty, empty-clause-free `3SAT-3` formula. -/
lemma threeSAT3CoreDAG_isValid {φ : CNF ℕ}
    (hsyn : ThreeSATThree.syntaxCheck φ = true) (hne : φ ≠ []) (hnoE : ∀ c ∈ φ, c ≠ []) :
    (threeSAT3CoreDAG φ).IsValid := by
  obtain ⟨hwidth, hocc⟩ := (ThreeSATThree.syntaxCheck_iff φ).1 hsyn
  set r := (mixedVars φ).length with hr
  set m := φ.length with hm
  set t := 1 + 3 * r + m with ht
  have hm_pos : 0 < m := List.length_pos_of_ne_nil hne
  have harc_mem : ∀ a ∈ (threeSAT3CoreDAG φ).arcs,
      a.1.1 < a.1.2 ∧ a.1.2 ≤ t ∧ 0 < a.2 ∧ a.2 ∈ ({1, 2, 4} : Set ℕ) := by
    intro a ha
    simp only [threeSAT3CoreDAG, varFixedArcs, litWireArcs, varPadArcs, clauseArcs,
      List.mem_append, List.mem_flatMap, List.mem_range] at ha
    rcases ha with ((⟨i, hi, ha⟩ | ⟨⟨c, j⟩, hcj, lit, _, ha⟩) | ⟨⟨v, i⟩, hvi, ha⟩) |
      ⟨⟨c, j⟩, hcj, ha⟩
    · simp only [varFixedBlock, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by simp⟩
    · have hj : j < m := by
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hcj
        simp only [List.length_zipIdx] at hk; simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        have := congrArg Prod.snd hget; dsimp at this; omega
      simp only [litWireBlock] at ha
      by_cases hmem : lit.1 ∈ mixedVars φ
      · simp only [hmem, decide_true, ↓reduceIte, List.mem_singleton] at ha; subst ha
        have hidx : (mixedVars φ).idxOf lit.1 < r := hr ▸ List.idxOf_lt_length_of_mem hmem
        cases lit.2 <;> refine ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; omega,
          by dsimp only; omega, by dsimp only; omega, by simp⟩
      · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> refine ⟨by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by simp⟩
    · have hi : i < r := by
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hvi
        simp only [List.length_zipIdx] at hk; simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        have := congrArg Prod.snd hget; dsimp at this; omega
      simp only [List.mem_replicate] at ha
      rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> refine ⟨by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, by simp⟩
    · have hj : j < m := by
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hcj
        simp only [List.length_zipIdx] at hk; simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        have := congrArg Prod.snd hget; dsimp at this; omega
      simp only [clauseBlock, List.mem_append, List.mem_replicate, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      rcases ha with ⟨_, rfl⟩ | rfl | rfl | rfl <;> refine ⟨by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, by simp⟩
  refine ⟨by simp [threeSAT3CoreDAG], by simp [threeSAT3CoreDAG], by simp [threeSAT3CoreDAG]; omega,
    fun a ha => by obtain ⟨h1, h2, _, _⟩ := harc_mem a ha; simp [threeSAT3CoreDAG]; omega,
    fun a ha => (harc_mem a ha).2.2.1, ?_, ?_, ?_, ?_⟩
  · -- Acyclicity: every arc strictly increases vertex index
    intro v hv
    have hlt : ∀ u w, Relation.TransGen (threeSAT3CoreDAG φ).Adj u w → u < w := by
      intro u w htr
      induction htr with
      | single h => obtain ⟨a, ha, rfl, rfl⟩ := h; exact (harc_mem a ha).1
      | tail _ h ih => obtain ⟨a, ha, rfl, rfl⟩ := h; exact ih.trans (harc_mem a ha).1
    exact Nat.lt_irrefl v (hlt v v hv)
  · -- inArcs empty ↔ v = 0
    intro v hv
    simp only [threeSAT3CoreDAG] at hv ⊢
    constructor
    · intro hempty
      by_contra hv0
      have hex : ∃ a ∈ (threeSAT3CoreDAG φ).arcs, a.1.2 = v := by
        by_cases hvar : v < 1 + 3 * r
        · let i := (v - 1) / 3
          have hi : i < r := by omega
          have hrem : (v - 1) % 3 = 0 ∨ (v - 1) % 3 = 1 ∨ (v - 1) % 3 = 2 := by omega
          rcases hrem with hr0 | hr1 | hr2
          · refine ⟨((0, 1 + 3 * i), 4), ?_, by dsimp; omega⟩
            simp only [threeSAT3CoreDAG, varFixedArcs, varFixedBlock, List.mem_append,
              List.mem_flatMap, List.mem_range]
            exact Or.inl (Or.inl (Or.inl ⟨i, hi, by simp⟩))
          · refine ⟨((0, 2 + 3 * i), 2), ?_, by dsimp; omega⟩
            simp only [threeSAT3CoreDAG, varFixedArcs, varFixedBlock, List.mem_append,
              List.mem_flatMap, List.mem_range]
            exact Or.inl (Or.inl (Or.inl ⟨i, hi, by simp⟩))
          · refine ⟨((0, 3 + 3 * i), 2), ?_, by dsimp; omega⟩
            simp only [threeSAT3CoreDAG, varFixedArcs, varFixedBlock, List.mem_append,
              List.mem_flatMap, List.mem_range]
            exact Or.inl (Or.inl (Or.inl ⟨i, hi, by simp⟩))
        · by_cases hcl : v < t
          · let j := v - (1 + 3 * r)
            have hj : j < m := by omega
            have hcj_mem : (φ[j], j) ∈ φ.zipIdx := by
              rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp⟩
            obtain ⟨lit, hlit⟩ := List.exists_mem_of_ne_nil φ[j] (hnoE _ (List.getElem_mem hj))
            by_cases hmem : lit.1 ∈ mixedVars φ
            · refine ⟨((if lit.2 then 2 + 3 * (mixedVars φ).idxOf lit.1
                  else 3 + 3 * (mixedVars φ).idxOf lit.1,
                1 + 3 * r + j), 2), ?_, by dsimp; omega⟩
              simp only [threeSAT3CoreDAG, litWireArcs, litWireBlock, List.mem_append,
                List.mem_flatMap]
              exact Or.inl (Or.inl (Or.inr ⟨(φ[j], j), hcj_mem, lit, hlit, by
                simp [hmem, hr]⟩))
            · refine ⟨((0, 1 + 3 * r + j), 1), ?_, by dsimp; omega⟩
              simp only [threeSAT3CoreDAG, litWireArcs, litWireBlock, List.mem_append,
                List.mem_flatMap]
              exact Or.inl (Or.inl (Or.inr ⟨(φ[j], j), hcj_mem, lit, hlit, by
                simp [hmem, hr]⟩))
          · have hvt : v = t := by omega
            have hc0_mem : (φ[0], 0) ∈ φ.zipIdx := by
              rw [List.mem_iff_getElem]; exact ⟨0, by simp; omega, by simp⟩
            refine ⟨((1 + 3 * r + 0, t), 4), ?_, hvt.symm⟩
            simp only [threeSAT3CoreDAG, clauseArcs, clauseBlock, List.mem_append, List.mem_flatMap]
            exact Or.inr ⟨(φ[0], 0), hc0_mem, by simp [hr, hm, ht]⟩
      obtain ⟨a, ha, hatgt⟩ := hex
      exact hempty a ha hatgt
    · rintro rfl a ha
      have h1 := (harc_mem a ha).1
      omega
  · -- outArcs empty ↔ v = t
    intro v hv
    simp only [threeSAT3CoreDAG] at hv ⊢
    constructor
    · intro hempty
      by_contra hvt
      have hex : ∃ a ∈ (threeSAT3CoreDAG φ).arcs, a.1.1 = v := by
        by_cases hv0 : v = 0
        · subst hv0
          by_cases hr0 : r = 0
          · have hc0_mem : (φ[0], 0) ∈ φ.zipIdx := by
              rw [List.mem_iff_getElem]; exact ⟨0, by simp; omega, by simp⟩
            obtain ⟨lit, hlit⟩ := List.exists_mem_of_ne_nil φ[0] (hnoE _ (List.getElem_mem hm_pos))
            have hnm : lit.1 ∉ mixedVars φ := fun h => by
              have := List.length_pos_of_mem h; omega
            refine ⟨((0, 1 + 3 * r + 0), 1), ?_, rfl⟩
            simp only [threeSAT3CoreDAG, litWireArcs, litWireBlock,
              List.mem_append, List.mem_flatMap]
            exact Or.inl (Or.inl (Or.inr ⟨(φ[0], 0), hc0_mem, lit, hlit, by
              simp [hnm, hr]⟩))
          · refine ⟨((0, 1 + 3 * 0), 4), ?_, rfl⟩
            simp only [threeSAT3CoreDAG, varFixedArcs, varFixedBlock, List.mem_append,
              List.mem_flatMap, List.mem_range]
            exact Or.inl (Or.inl (Or.inl ⟨0, by omega, by simp⟩))
        · by_cases hvar : v < 1 + 3 * r
          · let i := (v - 1) / 3
            have hi : i < r := by omega
            have hrem : (v - 1) % 3 = 0 ∨ (v - 1) % 3 = 1 ∨ (v - 1) % 3 = 2 := by omega
            rcases hrem with hr0 | hr1 | hr2
            · refine ⟨((1 + 3 * i, 2 + 3 * i), 4), ?_, by dsimp; omega⟩
              simp only [threeSAT3CoreDAG, varFixedArcs, varFixedBlock, List.mem_append,
                List.mem_flatMap, List.mem_range]
              exact Or.inl (Or.inl (Or.inl ⟨i, hi, by simp⟩))
            · refine ⟨((2 + 3 * i, t), 4), ?_, by dsimp; omega⟩
              simp only [threeSAT3CoreDAG, varFixedArcs, varFixedBlock, List.mem_append,
                List.mem_flatMap, List.mem_range]
              exact Or.inl (Or.inl (Or.inl ⟨i, hi, by simp [hr, hm, ht]⟩))
            · refine ⟨((3 + 3 * i, t), 4), ?_, by dsimp; omega⟩
              simp only [threeSAT3CoreDAG, varFixedArcs, varFixedBlock, List.mem_append,
                List.mem_flatMap, List.mem_range]
              exact Or.inl (Or.inl (Or.inl ⟨i, hi, by simp [hr, hm, ht]⟩))
          · let j := v - (1 + 3 * r)
            have hj : j < m := by omega
            have hcj_mem : (φ[j], j) ∈ φ.zipIdx := by
              rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp⟩
            refine ⟨((1 + 3 * r + j, t), 4), ?_, by dsimp; omega⟩
            simp only [threeSAT3CoreDAG, clauseArcs, clauseBlock, List.mem_append, List.mem_flatMap]
            exact Or.inr ⟨(φ[j], j), hcj_mem, by simp [hr, hm, ht]⟩
      obtain ⟨a, ha, hasrc⟩ := hex
      exact hempty a ha hasrc
    · rintro rfl a ha
      obtain ⟨h1, h2, _, _⟩ := harc_mem a ha
      omega
  · -- Flow conservation at every internal vertex `0 < v < t`
    intro v hv hv0 hvt
    simp only [threeSAT3CoreDAG] at hv hv0 hvt ⊢
    rw [list_filter_map_sum_append, list_filter_map_sum_append, list_filter_map_sum_append,
      list_filter_map_sum_append, list_filter_map_sum_append, list_filter_map_sum_append]
    by_cases hvar : v < 1 + 3 * r
    · let i := (v - 1) / 3
      have hi : i < r := by omega
      have hrem : (v - 1) % 3 = 0 ∨ (v - 1) % 3 = 1 ∨ (v - 1) % 3 = 2 := by omega
      -- No clause arcs touch `v < 1 + 3*r`, no `varPadArcs` enter `v`, no `litWireArcs` enter `v`
      have hcl_in : (((clauseArcs φ).filter fun a => a.1.2 == v).map Prod.snd).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun a ha => ?_
        simp only [clauseArcs, clauseBlock, List.mem_flatMap, List.mem_append, List.mem_replicate,
          List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with ⟨⟨c, j⟩, _, ⟨_, rfl⟩ | rfl | rfl | rfl⟩ <;> (dsimp; omega)
      have hcl_out : (((clauseArcs φ).filter fun a => a.1.1 == v).map Prod.snd).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun a ha => ?_
        simp only [clauseArcs, clauseBlock, List.mem_flatMap, List.mem_append, List.mem_replicate,
          List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with ⟨⟨c, j⟩, _, ⟨_, rfl⟩ | rfl | rfl | rfl⟩ <;> (dsimp; omega)
      have hpad_in : (((varPadArcs φ).filter fun a => a.1.2 == v).map Prod.snd).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun a ha => ?_
        simp only [varPadArcs, List.mem_flatMap, List.mem_append, List.mem_replicate] at ha
        rcases ha with ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> (dsimp; omega)
      have hlit_in : (((litWireArcs φ).filter fun a => a.1.2 == v).map Prod.snd).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun a ha => ?_
        simp only [litWireArcs, litWireBlock, List.mem_flatMap] at ha
        rcases ha with ⟨⟨c, j⟩, _, lit, _, ha⟩
        by_cases hmem : lit.1 ∈ mixedVars φ
        · simp only [hmem, decide_true, ↓reduceIte, List.mem_singleton] at ha; subst ha
          dsimp; omega
        · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> (dsimp; omega)
      rw [hcl_in, hcl_out, hpad_in, hlit_in]
      rcases hrem with hr0 | hr1 | hr2
      · -- `v = A_i = 1 + 3*i`
        have hv_eq : v = 1 + 3 * i := by omega
        have hlit_out : (((litWireArcs φ).filter fun a => a.1.1 == v).map Prod.snd).sum = 0 := by
          refine list_filter_map_sum_eq_zero _ _ _ _ fun a ha => ?_
          simp only [litWireArcs, litWireBlock, List.mem_flatMap] at ha
          rcases ha with ⟨_, _, lit, _, ha⟩
          by_cases hmem : lit.1 ∈ mixedVars φ
          · simp only [hmem, decide_true, ↓reduceIte, List.mem_singleton] at ha; subst ha
            cases lit.2 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> (dsimp; omega)
        have hpad_out : (((varPadArcs φ).filter fun a => a.1.1 == v).map Prod.snd).sum = 0 := by
          refine list_filter_map_sum_eq_zero _ _ _ _ fun a ha => ?_
          simp only [varPadArcs, List.mem_flatMap, List.mem_append, List.mem_replicate] at ha
          rcases ha with ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> (dsimp; omega)
        have hfix_in : (((varFixedArcs r t).filter fun a => a.1.2 == v).map Prod.snd).sum = 8 := by
          rw [varFixedArcs, list_filter_map_sum_flatMap]
          have hstep : ∀ k : ℕ,
              (((varFixedBlock k t).filter fun a => a.1.2 == v).map Prod.snd).sum =
              if k = i then 8 else 0 := fun k => by
            unfold varFixedBlock
            by_cases hk : k = i
            · rw [hk]
              have h1 : (1 + 3 * i == v) = true := beq_iff_eq.2 hv_eq.symm
              have h2 : (2 + 3 * i == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * i == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h4 : (t == v) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [h1, h2, h3, h4]
            · have h1 : (1 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h4 : (t == v) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [hk, h1, h2, h3, h4]
          simp_rw [hstep]; exact list_sum_map_ite_range r i 8 hi
        have hfix_out : (((varFixedArcs r t).filter fun a => a.1.1 == v).map Prod.snd).sum = 8 := by
          rw [varFixedArcs, list_filter_map_sum_flatMap]
          have hstep : ∀ k : ℕ,
              (((varFixedBlock k t).filter fun a => a.1.1 == v).map Prod.snd).sum =
              if k = i then 8 else 0 := fun k => by
            unfold varFixedBlock
            have h0 : (0 == v) = false := beq_eq_false_iff_ne.2 (by omega)
            by_cases hk : k = i
            · rw [hk]
              have h1 : (1 + 3 * i == v) = true := beq_iff_eq.2 hv_eq.symm
              have h2 : (2 + 3 * i == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * i == v) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [h0, h1, h2, h3]
            · have h1 : (1 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [hk, h0, h1, h2, h3]
          simp_rw [hstep]; exact list_sum_map_ite_range r i 8 hi
        rw [hlit_out, hpad_out, hfix_in, hfix_out]
      · -- `v = T_i = 2 + 3*i`
        have hv_eq : v = 2 + 3 * i := by omega
        have hfix_in : (((varFixedArcs r t).filter fun a => a.1.2 == v).map Prod.snd).sum = 8 := by
          rw [varFixedArcs, list_filter_map_sum_flatMap]
          have hstep : ∀ k : ℕ,
              (((varFixedBlock k t).filter fun a => a.1.2 == v).map Prod.snd).sum =
              if k = i then 8 else 0 := fun k => by
            unfold varFixedBlock
            have h4 : (t == v) = false := beq_eq_false_iff_ne.2 (by omega)
            by_cases hk : k = i
            · rw [hk]
              have h1 : (1 + 3 * i == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * i == v) = true := beq_iff_eq.2 hv_eq.symm
              have h3 : (3 + 3 * i == v) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [h1, h2, h3, h4]
            · have h1 : (1 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [hk, h1, h2, h3, h4]
          simp_rw [hstep]; exact list_sum_map_ite_range r i 8 hi
        have hfix_out : (((varFixedArcs r t).filter fun a => a.1.1 == v).map Prod.snd).sum = 4 := by
          rw [varFixedArcs, list_filter_map_sum_flatMap]
          have hstep : ∀ k : ℕ,
              (((varFixedBlock k t).filter fun a => a.1.1 == v).map Prod.snd).sum =
              if k = i then 4 else 0 := fun k => by
            unfold varFixedBlock
            have h0 : (0 == v) = false := beq_eq_false_iff_ne.2 (by omega)
            by_cases hk : k = i
            · rw [hk]
              have h1 : (1 + 3 * i == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * i == v) = true := beq_iff_eq.2 hv_eq.symm
              have h3 : (3 + 3 * i == v) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [h0, h1, h2, h3]
            · have h1 : (1 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [hk, h0, h1, h2, h3]
          simp_rw [hstep]; exact list_sum_map_ite_range r i 4 hi
        have hlit_out : (((litWireArcs φ).filter fun a => a.1.1 == v).map Prod.snd).sum =
            2 * litCount φ (mixedVars φ)[i] true := by
          simpa [hv_eq] using litWireArcs_out_sum_var φ hi true
        have hpad_out : (((varPadArcs φ).filter fun a => a.1.1 == v).map Prod.snd).sum =
            (2 - litCount φ (mixedVars φ)[i] true) * 2 := by
          rw [varPadArcs, list_filter_map_sum_flatMap]
          have hstep : ∀ vi : ℕ × ℕ,
              ((((List.replicate (2 - litCount φ vi.1 true)
                  ((2 + 3 * vi.2, 1 + 3 * (mixedVars φ).length + φ.length), 2) ++
                List.replicate (2 - litCount φ vi.1 false)
                  ((3 + 3 * vi.2, 1 + 3 * (mixedVars φ).length + φ.length), 2)).filter
                fun a : (ℕ × ℕ) × ℕ => a.1.1 == v).map Prod.snd).sum) =
              if vi.2 = i then (2 - litCount φ vi.1 true) * 2 else 0 := fun vi => by
            rw [list_filter_map_sum_append, list_filter_map_sum_replicate,
              list_filter_map_sum_replicate]
            have h3 : (3 + 3 * vi.2 == v) = false := beq_eq_false_iff_ne.2 (by omega)
            by_cases hvi : vi.2 = i
            · rw [hvi]
              have h2 : (2 + 3 * i == v) = true := beq_iff_eq.2 hv_eq.symm
              have h3' : (3 + 3 * i == v) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [h2, h3']
            · have h2 : (2 + 3 * vi.2 == v) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [hvi, h2, h3]
          simp_rw [hstep]
          exact list_sum_map_ite_zipIdx (mixedVars φ) i
            (fun u => (2 - litCount φ u true) * 2) hi
        have hle2 := (litCount_le_two_of_mem_mixedVars hocc (List.getElem_mem hi)).2.1
        rw [hfix_in, hfix_out, hlit_out, hpad_out]; omega
      · -- `v = F_i = 3 + 3*i`
        have hv_eq : v = 3 + 3 * i := by omega
        have hfix_in : (((varFixedArcs r t).filter fun a => a.1.2 == v).map Prod.snd).sum = 8 := by
          rw [varFixedArcs, list_filter_map_sum_flatMap]
          have hstep : ∀ k : ℕ,
              (((varFixedBlock k t).filter fun a => a.1.2 == v).map Prod.snd).sum =
              if k = i then 8 else 0 := fun k => by
            unfold varFixedBlock
            have h4 : (t == v) = false := beq_eq_false_iff_ne.2 (by omega)
            by_cases hk : k = i
            · rw [hk]
              have h1 : (1 + 3 * i == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * i == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * i == v) = true := beq_iff_eq.2 hv_eq.symm
              simp [h1, h2, h3, h4]
            · have h1 : (1 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [hk, h1, h2, h3, h4]
          simp_rw [hstep]; exact list_sum_map_ite_range r i 8 hi
        have hfix_out : (((varFixedArcs r t).filter fun a => a.1.1 == v).map Prod.snd).sum = 4 := by
          rw [varFixedArcs, list_filter_map_sum_flatMap]
          have hstep : ∀ k : ℕ,
              (((varFixedBlock k t).filter fun a => a.1.1 == v).map Prod.snd).sum =
              if k = i then 4 else 0 := fun k => by
            unfold varFixedBlock
            have h0 : (0 == v) = false := beq_eq_false_iff_ne.2 (by omega)
            by_cases hk : k = i
            · rw [hk]
              have h1 : (1 + 3 * i == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * i == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * i == v) = true := beq_iff_eq.2 hv_eq.symm
              simp [h0, h1, h2, h3]
            · have h1 : (1 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * k == v) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [hk, h0, h1, h2, h3]
          simp_rw [hstep]; exact list_sum_map_ite_range r i 4 hi
        have hlit_out : (((litWireArcs φ).filter fun a => a.1.1 == v).map Prod.snd).sum =
            2 * litCount φ (mixedVars φ)[i] false := by
          simpa [hv_eq] using litWireArcs_out_sum_var φ hi false
        have hpad_out : (((varPadArcs φ).filter fun a => a.1.1 == v).map Prod.snd).sum =
            (2 - litCount φ (mixedVars φ)[i] false) * 2 := by
          rw [varPadArcs, list_filter_map_sum_flatMap]
          have hstep : ∀ vi : ℕ × ℕ,
              ((((List.replicate (2 - litCount φ vi.1 true)
                  ((2 + 3 * vi.2, 1 + 3 * (mixedVars φ).length + φ.length), 2) ++
                List.replicate (2 - litCount φ vi.1 false)
                  ((3 + 3 * vi.2, 1 + 3 * (mixedVars φ).length + φ.length), 2)).filter
                fun a : (ℕ × ℕ) × ℕ => a.1.1 == v).map Prod.snd).sum) =
              if vi.2 = i then (2 - litCount φ vi.1 false) * 2 else 0 := fun vi => by
            rw [list_filter_map_sum_append, list_filter_map_sum_replicate,
              list_filter_map_sum_replicate]
            have h2 : (2 + 3 * vi.2 == v) = false := beq_eq_false_iff_ne.2 (by omega)
            by_cases hvi : vi.2 = i
            · rw [hvi]
              have h2' : (2 + 3 * i == v) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * i == v) = true := beq_iff_eq.2 hv_eq.symm
              simp [h2', h3]
            · have h3 : (3 + 3 * vi.2 == v) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [hvi, h2, h3]
          simp_rw [hstep]
          exact list_sum_map_ite_zipIdx (mixedVars φ) i
            (fun u => (2 - litCount φ u false) * 2) hi
        have hle2 := (litCount_le_two_of_mem_mixedVars hocc (List.getElem_mem hi)).2.2.2
        rw [hfix_in, hfix_out, hlit_out, hpad_out]; omega
    · -- Clause vertex `v = C_j = 1 + 3*r + j`
      let j := v - (1 + 3 * r)
      have hj : j < m := by omega
      have hv_eq : v = 1 + 3 * r + j := by omega
      have hfix_in : (((varFixedArcs r t).filter fun a => a.1.2 == v).map Prod.snd).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun a ha => ?_
        simp only [varFixedArcs, varFixedBlock, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at ha
        rcases ha with ⟨k, hk, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl⟩ <;> (dsimp; omega)
      have hfix_out : (((varFixedArcs r t).filter fun a => a.1.1 == v).map Prod.snd).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun a ha => ?_
        simp only [varFixedArcs, varFixedBlock, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at ha
        rcases ha with ⟨k, hk, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl⟩ <;> (dsimp; omega)
      have hpad_in : (((varPadArcs φ).filter fun a => a.1.2 == v).map Prod.snd).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun a ha => ?_
        simp only [varPadArcs, List.mem_flatMap, List.mem_append, List.mem_replicate] at ha
        rcases ha with ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> (dsimp; omega)
      have hpad_out : (((varPadArcs φ).filter fun a => a.1.1 == v).map Prod.snd).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun a ha => ?_
        simp only [varPadArcs, List.mem_flatMap, List.mem_append, List.mem_replicate] at ha
        rcases ha with ⟨⟨u, k⟩, hk, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
          (have hk' : k < r := by
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hk
            simp only [List.length_zipIdx] at hidx
            simp only [List.getElem_zipIdx, Nat.zero_add] at hget
            have := congrArg Prod.snd hget; dsimp at this; omega) <;>
          (dsimp; omega)
      have hlit_out : (((litWireArcs φ).filter fun a => a.1.1 == v).map Prod.snd).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun a ha => ?_
        simp only [litWireArcs, litWireBlock, List.mem_flatMap] at ha
        rcases ha with ⟨_, _, lit, _, ha⟩
        by_cases hmem : lit.1 ∈ mixedVars φ
        · simp only [hmem, decide_true, ↓reduceIte, List.mem_singleton] at ha; subst ha
          have hidx : (mixedVars φ).idxOf lit.1 < r := hr ▸ List.idxOf_lt_length_of_mem hmem
          cases lit.2 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
        · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> (dsimp; omega)
      have hlit_in : (((litWireArcs φ).filter fun a => a.1.2 == v).map Prod.snd).sum =
          2 * φ[j].length := by
        rw [litWireArcs, list_filter_map_sum_flatMap]
        have hstep : ∀ cj : Clause ℕ × ℕ,
            (((cj.1.flatMap fun lit => litWireBlock (mixedVars φ) cj.2 lit).filter
              fun a => a.1.2 == v).map Prod.snd).sum =
            if cj.2 = j then 2 * cj.1.length else 0 := fun cj => by
          rw [list_filter_map_sum_flatMap]
          induction cj.1 with
          | nil => simp
          | cons lit rest ihr =>
            rw [List.map_cons, List.sum_cons, ihr]
            unfold litWireBlock
            by_cases hcj : cj.2 = j
            · rw [hcj]
              have heq : (1 + 3 * (mixedVars φ).length + j == v) = true :=
                beq_iff_eq.2 (by omega)
              split_ifs <;> simp [heq] <;> omega
            · have hne : (1 + 3 * (mixedVars φ).length + cj.2 == v) = false :=
                beq_eq_false_iff_ne.2 (by omega)
              split_ifs <;> simp [hne]
        simp_rw [hstep]
        exact list_sum_map_ite_zipIdx φ j (fun c => 2 * c.length) hj
      have hcl_in : (((clauseArcs φ).filter fun a => a.1.2 == v).map Prod.snd).sum =
          (3 - φ[j].length) * 2 := by
        rw [clauseArcs, list_filter_map_sum_flatMap]
        have hstep : ∀ cj : Clause ℕ × ℕ,
            (((clauseBlock (mixedVars φ).length
                (1 + 3 * (mixedVars φ).length + φ.length) cj.2 cj.1.length).filter
              fun a => a.1.2 == v).map Prod.snd).sum =
            if cj.2 = j then (3 - cj.1.length) * 2 else 0 := fun cj => by
          unfold clauseBlock
          rw [list_filter_map_sum_append, list_filter_map_sum_replicate]
          have htne : (1 + 3 * (mixedVars φ).length + φ.length == v) = false :=
            beq_eq_false_iff_ne.2 (by omega)
          by_cases hcj : cj.2 = j
          · rw [hcj]
            have heq : (1 + 3 * (mixedVars φ).length + j == v) = true := beq_iff_eq.2 (by omega)
            simp [heq, htne]
          · have hne : (1 + 3 * (mixedVars φ).length + cj.2 == v) = false :=
              beq_eq_false_iff_ne.2 (by omega)
            simp [hcj, hne, htne]
        simp_rw [hstep]
        exact list_sum_map_ite_zipIdx φ j (fun c => (3 - c.length) * 2) hj
      have hcl_out : (((clauseArcs φ).filter fun a => a.1.1 == v).map Prod.snd).sum = 6 := by
        rw [clauseArcs, list_filter_map_sum_flatMap]
        have hstep : ∀ cj : Clause ℕ × ℕ,
            (((clauseBlock (mixedVars φ).length
                (1 + 3 * (mixedVars φ).length + φ.length) cj.2 cj.1.length).filter
              fun a => a.1.1 == v).map Prod.snd).sum =
            if cj.2 = j then 6 else 0 := fun cj => by
          unfold clauseBlock
          rw [list_filter_map_sum_append, list_filter_map_sum_replicate]
          have h0 : (0 == v) = false := beq_eq_false_iff_ne.2 (by omega)
          by_cases hcj : cj.2 = j
          · rw [hcj]
            have heq : (1 + 3 * (mixedVars φ).length + j == v) = true := beq_iff_eq.2 (by omega)
            simp [heq, h0]
          · have hne : (1 + 3 * (mixedVars φ).length + cj.2 == v) = false :=
              beq_eq_false_iff_ne.2 (by omega)
            simp [hcj, hne, h0]
        simp_rw [hstep]
        exact list_sum_map_ite_zipIdx φ j (fun _ => 6) hj
      have hw3 : φ[j].length ≤ 3 := hwidth _ (List.getElem_mem hj)
      rw [hfix_in, hfix_out, hpad_in, hpad_out, hlit_out, hlit_in, hcl_in, hcl_out]; omega


end Papers.arxiv_1706_07851
