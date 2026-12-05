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

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_1706_07851.DPAlgorithm
public import Papers.arxiv_1706_07851.X3HS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith

/-!
# Hardness of `$k$-Flow Weight Assignment` (Section 6, Theorem 12)

This module formalizes the partner-path reduction from `Exact 3-Hitting Set` (`X3HS`) to
`$k$-Flow Weight Assignment` (`KFWA`) in Section 6 of Kloster et al. (`arXiv:1706.07851`):

* **Theorem 12 (`thm:x3h-reduction`)**: `KFWA` is NP-complete (`KFWA_npComplete`).
* **Section 6 remark (`main.tex:1138-1141`)**: for every syntactically valid `X3HS` instance with
  at least one triad, the reduced flow DAG admits an unprescribed flow decomposition of size
  `|U| + 1` (`|U| - 1` paths of weight `3`, one of weight `2`, and one of weight `1`) whose linear
  system has full rank `|U| + 1`, regardless of whether the `X3HS` instance is a yes-instance.

## Main definitions

* `Papers.arxiv_1706_07851.x3hsDAG`: the layer-by-layer flow DAG from Section 6.
* `Papers.arxiv_1706_07851.x3hsLayerArc`, `Papers.arxiv_1706_07851.x3hsPaths`: the `2|U|`
  prescribed partner paths.
* `Papers.arxiv_1706_07851.x3hsToKFWA`: polynomial-time reduction `X3HS → KFWA`.

## Main results

* `Papers.arxiv_1706_07851.KFWA_npComplete`: **Theorem 12** (`KFWA` is NP-complete).
* `Papers.arxiv_1706_07851.x3hsDAG_exists_fullRank_decomp`: existence of a full-rank
  `(|U| + 1)`-path decomposition of the reduced graph.
-/

public section

namespace Papers.arxiv_1706_07851

open Cslib.Complexity Turing.MultiTapeTM Finset

/-! ### Section 6 partner-path reduction: `X3HS ≤_p KFWA` (Theorem 12) -/

/-- Arcs of layer `i + 1` (`v_{i+1} → v_{i+2}`): one arc of flow `4`, one of flow `5`, and
`n - 3` arcs of flow `3`. -/
@[expose] def x3hsLaterLayer (n i : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  ((i + 1, i + 2), 4) :: ((i + 1, i + 2), 5) :: List.replicate (n - 3) ((i + 1, i + 2), 3)

/-- The layer-by-layer flow DAG `G` constructed from a valid `X3HS` instance with `univSize ≥ 1`
(Section 6, `main.tex:1094-1100`): vertices `0 = s, 1 = v_1, ..., m = v_m, m + 1 = t` where
`m = x.triads.length`, layer `0` has `n = x.univSize` arcs `0 → 1` of flow `3`, and layer `i + 1`
has `x3hsLaterLayer n i`. -/
@[expose] def x3hsDAG (x : X3HSInstance) : FlowDAG :=
  ⟨x.triads.length + 2, 0, x.triads.length + 1,
    List.replicate x.univSize ((0, 1), 3) ++
      (List.range x.triads.length).flatMap fun i => x3hsLaterLayer x.univSize i⟩

/-- Arc index in layer `i + 1` used by partner path `p_u` (`isBar = false`) or `\bar{p}_u`
(`isBar = true`) for element `u < x.univSize` and triad `tr` at position `i`. -/
@[expose] def x3hsLayerArc (n i : ℕ) (tr : (ℕ × ℕ) × ℕ) (u : ℕ) (isBar : Bool) : ℕ :=
  let base := n + i * (n - 1)
  if u == tr.1.1 || u == tr.1.2 || u == tr.2 then
    if isBar then base + 1 else base
  else
    let rest := (List.range n).filter fun v => !(v == tr.1.1) && !(v == tr.1.2) && !(v == tr.2)
    base + 2 + rest.idxOf u

/-- The `2 * x.univSize` prescribed partner paths `[p_0, ..., p_{n-1}, \bar{p}_0, ...,
\bar{p}_{n-1}]` from Section 6 (`main.tex:1100-1108`). -/
@[expose] def x3hsPaths (x : X3HSInstance) : List (List ℕ) :=
  ((List.range x.univSize).map fun u =>
      u :: (x.triads.zipIdx).map fun ti => x3hsLayerArc x.univSize ti.2 ti.1 u false) ++
  ((List.range x.univSize).map fun u =>
      u :: (x.triads.zipIdx).map fun ti => x3hsLayerArc x.univSize ti.2 ti.1 u true)

/-- Total polynomial-time reduction `X3HS → KFWA` (Section 6, Theorem 12). -/
@[expose] def x3hsToKFWA (x : X3HSInstance) : KFWAInstance :=
  if x3hsSyntaxCheck x then
    if x.univSize == 0 then
      ⟨⟨2, 0, 1, [((0, 1), 1)]⟩, [[0]]⟩
    else
      ⟨x3hsDAG x, x3hsPaths x⟩
  else
    ⟨⟨0, 0, 0, []⟩, []⟩

open ComputableInPolyTime in
private theorem computableInPolyTime_x3hsLaterLayer :
    ComputableInPolyTime (fun q : X3HSInstance × ℕ => x3hsLaterLayer q.1.univSize q.2)
      (encPair encX3HS encUnary) (encList (encPair (encPair encNat encNat) encNat)) := by
  unfold x3hsLaterLayer
  let encArc := encPair (encPair encNat encNat) encNat
  let encQ := encPair encX3HS encUnary
  have hq1 : ComputableInPolyTime (fun q : X3HSInstance × ℕ => q.1) encQ encX3HS := fst _ _
  have hq2 : ComputableInPolyTime (fun q : X3HSInstance × ℕ => q.2) encQ encUnary := snd _ _
  have hi1 : ComputableInPolyTime (fun q : X3HSInstance × ℕ => q.2 + 1) encQ encNat :=
    unary_to_binary.comp (unary_add.comp (hq2.prod (.const 1)))
  have hi2 : ComputableInPolyTime (fun q : X3HSInstance × ℕ => q.2 + 2) encQ encNat :=
    unary_to_binary.comp (unary_add.comp (hq2.prod (.const 2)))
  have he4 : ComputableInPolyTime (fun q : X3HSInstance × ℕ => ((q.2 + 1, q.2 + 2), 4))
      encQ encArc := (hi1.prod hi2).prod (.const 4)
  have he5 : ComputableInPolyTime (fun q : X3HSInstance × ℕ => ((q.2 + 1, q.2 + 2), 5))
      encQ encArc := (hi1.prod hi2).prod (.const 5)
  have he3 : ComputableInPolyTime (fun q : X3HSInstance × ℕ => ((q.2 + 1, q.2 + 2), 3))
      encQ encArc := (hi1.prod hi2).prod (.const 3)
  have hcnt : ComputableInPolyTime (fun q : X3HSInstance × ℕ => q.1.univSize - 3)
      encQ encUnary :=
    unary_sub.comp ((computableInPolyTime_X3HS_univSize.comp hq1).prod (.const 3))
  have hrep : ComputableInPolyTime
      (fun q : X3HSInstance × ℕ => List.replicate (q.1.univSize - 3) ((q.2 + 1, q.2 + 2), 3))
      encQ (encList encArc) := ComputableInPolyTime.replicate hcnt he3
  exact he4.cons' (he5.cons' hrep)

open ComputableInPolyTime in
private theorem computableInPolyTime_x3hsDAG :
    ComputableInPolyTime x3hsDAG encX3HS encFlowDAG := by
  unfold x3hsDAG
  let encArc := encPair (encPair encNat encNat) encNat
  have hmU : ComputableInPolyTime (fun x : X3HSInstance => x.triads.length) encX3HS encUnary :=
    (length_list (encPair (encPair encNat encNat) encNat)).comp computableInPolyTime_X3HS_triads
  have hnv : ComputableInPolyTime (fun x : X3HSInstance => x.triads.length + 2) encX3HS encUnary :=
    unary_add.comp (hmU.prod (.const 2))
  have hsk : ComputableInPolyTime (fun x : X3HSInstance => x.triads.length + 1) encX3HS encNat :=
    unary_to_binary.comp (unary_add.comp (hmU.prod (.const 1)))
  have hlayer0 : ComputableInPolyTime
      (fun x : X3HSInstance => List.replicate x.univSize ((0, 1), 3))
      encX3HS (encList encArc) :=
    ComputableInPolyTime.replicate computableInPolyTime_X3HS_univSize (.const ((0, 1), 3))
  have hlater : ComputableInPolyTime
      (fun x : X3HSInstance =>
        (List.range x.triads.length).flatMap fun i => x3hsLaterLayer x.univSize i)
      encX3HS (encList encArc) :=
    flatMapWithInput (range.comp hmU) computableInPolyTime_x3hsLaterLayer
  exact computableInPolyTime_FlowDAG_mk hnv (.const 0) hsk
    ((listAppend encArc).comp (hlayer0.prod hlater))

open ComputableInPolyTime in
private theorem computableInPolyTime_x3hsPaths :
    ComputableInPolyTime x3hsPaths encX3HS (encList (encList encNat)) := by
  unfold x3hsPaths
  let encTr := encPair (encPair encNat encNat) encNat
  let encTI := encPair encTr encUnary
  have hmk (isBar : Bool) : ComputableInPolyTime
      (fun x : X3HSInstance =>
        (List.range x.univSize).map fun u =>
          u :: (x.triads.zipIdx).map fun ti => x3hsLayerArc x.univSize ti.2 ti.1 u isBar)
      encX3HS (encList (encList encNat)) := by
    let encQ := encPair encX3HS encUnary
    apply mapWithInput (range.comp computableInPolyTime_X3HS_univSize)
    have hq1 : ComputableInPolyTime (fun q : X3HSInstance × ℕ => q.1) encQ encX3HS := fst _ _
    have hq2 : ComputableInPolyTime (fun q : X3HSInstance × ℕ => q.2) encQ encUnary := snd _ _
    have huBin : ComputableInPolyTime (fun q : X3HSInstance × ℕ => q.2) encQ encNat :=
      unary_to_binary.comp hq2
    have htail : ComputableInPolyTime
        (fun q : X3HSInstance × ℕ =>
          (q.1.triads.zipIdx).map fun ti => x3hsLayerArc q.1.univSize ti.2 ti.1 q.2 isBar)
        encQ (encList encNat) := by
      let encR := encPair encQ encTI
      apply mapWithInput ((zipIdx encTr).comp (computableInPolyTime_X3HS_triads.comp hq1))
      unfold x3hsLayerArc
      have hr1 : ComputableInPolyTime
          (fun r : (X3HSInstance × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) => r.1) encR encQ := fst _ _
      have hr2 : ComputableInPolyTime
          (fun r : (X3HSInstance × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) => r.2) encR encTI := snd _ _
      have hnU : ComputableInPolyTime
          (fun r : (X3HSInstance × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) => r.1.1.univSize) encR encUnary :=
        computableInPolyTime_X3HS_univSize.comp (hq1.comp hr1)
      have hnB : ComputableInPolyTime
          (fun r : (X3HSInstance × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) => r.1.1.univSize) encR encNat :=
        unary_to_binary.comp hnU
      have hiB : ComputableInPolyTime
          (fun r : (X3HSInstance × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) => r.2.2) encR encNat :=
        unary_to_binary.comp hr2.snd'
      have huU : ComputableInPolyTime
          (fun r : (X3HSInstance × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) => r.1.2) encR encUnary :=
        hq2.comp hr1
      have huB : ComputableInPolyTime
          (fun r : (X3HSInstance × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) => r.1.2) encR encNat :=
        unary_to_binary.comp huU
      have ha := hr2.fst'.fst'.fst'
      have hb := hr2.fst'.fst'.snd'
      have hc := hr2.fst'.snd'
      have hnm1 : ComputableInPolyTime
          (fun r : (X3HSInstance × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) => r.1.1.univSize - 1) encR encNat :=
        unary_to_binary.comp (unary_sub.comp (hnU.prod (.const 1)))
      have hbase : ComputableInPolyTime
          (fun r : (X3HSInstance × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) =>
            r.1.1.univSize + r.2.2 * (r.1.1.univSize - 1)) encR encNat :=
        binary_add' hnB (binary_mul' hiB hnm1)
      have hcond : ComputableInPolyTime
          (fun r : (X3HSInstance × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) =>
            r.1.2 == r.2.1.1.1 || r.1.2 == r.2.1.1.2 || r.1.2 == r.2.1.2) encR encBool :=
        bool_or.comp ((bool_or.comp ((cpoly_beq_nat huB ha).prod (cpoly_beq_nat huB hb))).prod
          (cpoly_beq_nat huB hc))
      have hthen : ComputableInPolyTime
          (fun r : (X3HSInstance × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) =>
            if isBar then r.1.1.univSize + r.2.2 * (r.1.1.univSize - 1) + 1
            else r.1.1.univSize + r.2.2 * (r.1.1.univSize - 1)) encR encNat := by
        cases isBar
        · simpa using hbase
        · simpa using binary_add' hbase (.const 1)
      have hrest : ComputableInPolyTime
          (fun r : (X3HSInstance × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) =>
            (List.range r.1.1.univSize).filter fun v =>
              !(v == r.2.1.1.1) && !(v == r.2.1.1.2) && !(v == r.2.1.2))
          encR (encList encUnary) := by
        apply filterWithInput (range.comp hnU)
        have hvB : ComputableInPolyTime
            (fun s : ((X3HSInstance × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ => s.2)
            (encPair encR encUnary) encNat := unary_to_binary.comp (snd _ _)
        exact bool_and' (bool_and'
          (bool_not.comp (cpoly_beq_nat hvB (ha.comp (fst _ _))))
          (bool_not.comp (cpoly_beq_nat hvB (hb.comp (fst _ _)))))
          (bool_not.comp (cpoly_beq_nat hvB (hc.comp (fst _ _))))
      have helse : ComputableInPolyTime
          (fun r : (X3HSInstance × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) =>
            r.1.1.univSize + r.2.2 * (r.1.1.univSize - 1) + 2 +
              ((List.range r.1.1.univSize).filter fun v =>
                !(v == r.2.1.1.1) && !(v == r.2.1.1.2) && !(v == r.2.1.2)).idxOf r.1.2)
          encR encNat :=
        binary_add' (binary_add' hbase (.const 2))
          (unary_to_binary.comp (idxOfWithInput hrest huU))
      exact hcond.ite hthen helse
    exact huBin.cons' htail
  exact (listAppend (encList encNat)).comp ((hmk false).prod (hmk true))

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_x3hsToKFWA :
    ComputableInPolyTime x3hsToKFWA encX3HS encKFWA := by
  unfold x3hsToKFWA
  refine computableInPolyTime_x3hsSyntaxCheck.ite ?_ (.const _)
  refine (cpoly_beq_unary computableInPolyTime_X3HS_univSize (.const 0)).ite (.const _) ?_
  exact computableInPolyTime_KFWA_mk computableInPolyTime_x3hsDAG computableInPolyTime_x3hsPaths

/-! ### Structural properties of `x3hsDAG` and `x3hsPaths` -/

private lemma x3hsDAG_laterLayers_length (n m : ℕ) (hn : m = 0 ∨ 3 ≤ n) :
    ((List.range m).flatMap fun i => x3hsLaterLayer n i).length = m * (n - 1) := by
  rw [List.length_flatMap]
  have hmap : ((List.range m).map fun i => (x3hsLaterLayer n i).length) =
      List.replicate m (n - 1) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, x3hsLaterLayer, List.length_cons, List.length_replicate,
      List.getElem_replicate]
    rcases hn with rfl | h3
    · simp at hi
    · omega
  rw [hmap, List.sum_replicate, smul_eq_mul]

private lemma x3hsDAG_arcs_length (x : X3HSInstance) (hn : x.triads.length = 0 ∨ 3 ≤ x.univSize) :
    (x3hsDAG x).arcs.length = x.univSize + x.triads.length * (x.univSize - 1) := by
  simp only [x3hsDAG, List.length_append, List.length_replicate]
  rw [x3hsDAG_laterLayers_length x.univSize x.triads.length hn]

private lemma x3hsDAG_getElem_layer0 (x : X3HSInstance) {u : ℕ} (hu : u < x.univSize) :
    (x3hsDAG x).arcs[u]'(by simp [x3hsDAG]; omega) = ((0, 1), 3) := by
  simp only [x3hsDAG, List.getElem_append_left (by simp; omega : u < (List.replicate _ _).length),
    List.getElem_replicate]

private lemma flatMap_const_len_length {α : Type*} (m L : ℕ) (f : ℕ → List α)
    (hL : ∀ i < m, (f i).length = L) : ((List.range m).flatMap f).length = m * L := by
  rw [List.length_flatMap]
  have hm : ((List.range m).map fun j => (f j).length) = List.replicate m L :=
    List.ext_getElem (by simp) fun j hj _ => by
      simp only [List.length_map, List.length_range] at hj
      simp [hL j hj]
  rw [hm, List.sum_replicate, smul_eq_mul]

private lemma flatMap_const_len_getElem {α : Type*} (m L : ℕ) (f : ℕ → List α)
    (hL : ∀ i < m, (f i).length = L) {i r : ℕ} (hi : i < m) (hr : r < L) :
    ((List.range m).flatMap f)[i * L + r]'(by
      rw [flatMap_const_len_length m L f hL]; have : i + 1 ≤ m := hi; nlinarith) =
      (f i)[r]'(by rw [hL i hi]; exact hr) := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    have hsplit : (List.range (m + 1)).flatMap f = (List.range m).flatMap f ++ f m := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hpref : ((List.range m).flatMap f).length = m * L :=
      flatMap_const_len_length m L f fun j hj => hL j (Nat.lt_succ_of_lt hj)
    have hcongr : ∀ {l₁ l₂ : List α} (h : l₁ = l₂) {idx : ℕ} (h1 : idx < l₁.length),
        l₁[idx]'h1 = l₂[idx]'(h ▸ h1) := by rintro _ _ rfl _ _; rfl
    rw [hcongr hsplit]
    by_cases him : i < m
    · have hlt : i * L + r < ((List.range m).flatMap f).length := by
        rw [hpref]; have : i + 1 ≤ m := him; nlinarith
      rw [List.getElem_append_left hlt]
      exact ih (fun j hj => hL j (Nat.lt_succ_of_lt hj)) him
    · have him_eq : i = m := by omega
      subst i
      rw [List.getElem_append_right (by rw [hpref]; omega)]
      have hidx : m * L + r - ((List.range m).flatMap f).length = r := by rw [hpref]; omega
      simp only [hidx]

private lemma x3hsDAG_getElem_later (x : X3HSInstance) (h3 : 3 ≤ x.univSize)
    {i r : ℕ} (hi : i < x.triads.length) (hr : r < x.univSize - 1) :
    (x3hsDAG x).arcs[x.univSize + i * (x.univSize - 1) + r]'(by
      rw [x3hsDAG_arcs_length x (Or.inr h3)]; have : i + 1 ≤ x.triads.length := hi; nlinarith) =
    if r = 0 then ((i + 1, i + 2), 4)
    else if r = 1 then ((i + 1, i + 2), 5)
    else ((i + 1, i + 2), 3) := by
  let L0 := List.replicate x.univSize ((0, 1), 3)
  let L1 := (List.range x.triads.length).flatMap fun j => x3hsLaterLayer x.univSize j
  have hL0 : L0.length = x.univSize := List.length_replicate
  have hL1 : L1.length = x.triads.length * (x.univSize - 1) :=
    x3hsDAG_laterLayers_length x.univSize x.triads.length (Or.inr h3)
  have hlt1 : i * (x.univSize - 1) + r < x.triads.length * (x.univSize - 1) := by
    have hmul : (i + 1) * (x.univSize - 1) ≤ x.triads.length * (x.univSize - 1) :=
      Nat.mul_le_mul_right _ hi
    have hsp : (i + 1) * (x.univSize - 1) = i * (x.univSize - 1) + (x.univSize - 1) :=
      Nat.succ_mul i (x.univSize - 1)
    omega
  have hidx_eq : x.univSize + i * (x.univSize - 1) + r - L0.length = i * (x.univSize - 1) + r := by
    rw [hL0]; omega
  have happ : (L0 ++ L1)[x.univSize + i * (x.univSize - 1) + r]'(by
      rw [List.length_append, hL0, hL1]; omega) =
      L1[x.univSize + i * (x.univSize - 1) + r - L0.length]'(by rw [hL0, hL1]; omega) :=
    List.getElem_append_right (by rw [hL0]; omega)
  have hcongr : L1[x.univSize + i * (x.univSize - 1) + r - L0.length]'(by rw [hL0, hL1]; omega) =
      L1[i * (x.univSize - 1) + r]'(by rw [hL1]; omega) := by congr 1
  have hfl := flatMap_const_len_getElem x.triads.length (x.univSize - 1)
    (fun j => x3hsLaterLayer x.univSize j)
    (fun _ _ => by simp [x3hsLaterLayer]; omega) hi hr
  have hstep : (x3hsDAG x).arcs[x.univSize + i * (x.univSize - 1) + r]'(by
      rw [x3hsDAG_arcs_length x (Or.inr h3)]; omega) =
      L1[i * (x.univSize - 1) + r]'(by rw [hL1]; omega) := happ.trans hcongr
  rw [hstep, hfl]
  rcases r with _ | _ | r' <;> simp [x3hsLaterLayer]

theorem x3hs_univSize_ge_three {x : X3HSInstance}
    (hsyn : x3hsSyntaxCheck x = true) (hne : x.triads ≠ []) : 3 ≤ x.univSize := by
  obtain ⟨tr, htr⟩ := List.exists_mem_of_ne_nil x.triads hne
  obtain ⟨h1, h2, h3, h12, h13, h23⟩ := (x3hsSyntaxCheck_eq_true_iff x).1 hsyn tr htr
  omega

private lemma list_sum_flatMap_eq {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem x3hsDAG_isValid {x : X3HSInstance} (hsyn : x3hsSyntaxCheck x = true)
    (hnpos : 0 < x.univSize) : (x3hsDAG x).IsValid := by
  have h3 : x.triads.length = 0 ∨ 3 ≤ x.univSize := by
    by_cases hm : x.triads = []
    · exact Or.inl (by simp [hm])
    · exact Or.inr (x3hs_univSize_ge_three hsyn hm)
  have hlt_arc : ∀ a ∈ (x3hsDAG x).arcs, a.1.1 < a.1.2 := by
    intro a ha
    simp only [x3hsDAG, x3hsLaterLayer, List.mem_append, List.mem_replicate, List.mem_flatMap,
      List.mem_range, List.mem_cons] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨i, _, rfl | rfl | ⟨_, rfl⟩⟩ <;> simp
  refine ⟨by simp [x3hsDAG], by simp [x3hsDAG], by simp [x3hsDAG], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [x3hsDAG, x3hsLaterLayer, List.mem_append, List.mem_replicate, List.mem_flatMap,
      List.mem_range, List.mem_cons] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨i, hi, rfl | rfl | ⟨_, rfl⟩⟩ <;> simp [x3hsDAG] <;> omega
  · intro a ha
    simp only [x3hsDAG, x3hsLaterLayer, List.mem_append, List.mem_replicate, List.mem_flatMap,
      List.mem_range, List.mem_cons] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨i, hi, rfl | rfl | ⟨_, rfl⟩⟩ <;> simp
  · intro v hv
    have hlt : ∀ u w, Relation.TransGen (x3hsDAG x).Adj u w → u < w := by
      intro u w htr
      induction htr with
      | single h => obtain ⟨a, ha, rfl, rfl⟩ := h; exact hlt_arc a ha
      | tail _ h ih => obtain ⟨a, ha, rfl, rfl⟩ := h; exact ih.trans (hlt_arc a ha)
    exact Nat.lt_irrefl v (hlt v v hv)
  · intro v hv
    simp only [x3hsDAG] at hv ⊢
    constructor
    · intro hno; by_contra hv0
      rcases v with _ | k
      · exact hv0 rfl
      · rcases k with _ | k'
        · exact hno ((0, 1), 3) (by simp [hnpos.ne']) rfl
        · refine hno ((k' + 1, k' + 2), 4) ?_ rfl
          simp only [List.mem_append, List.mem_flatMap, List.mem_range, x3hsLaterLayer,
            List.mem_cons]
          exact Or.inr ⟨k', by omega, Or.inl rfl⟩
    · rintro rfl a ha hta; have := hlt_arc a ha; omega
  · intro v hv
    simp only [x3hsDAG] at hv ⊢
    constructor
    · intro hno; by_contra hvt
      rcases v with _ | k
      · exact hno ((0, 1), 3) (by simp [hnpos.ne']) rfl
      · refine hno ((k + 1, k + 2), 4) ?_ rfl
        simp only [List.mem_append, List.mem_flatMap, List.mem_range, x3hsLaterLayer, List.mem_cons]
        exact Or.inr ⟨k, by omega, Or.inl rfl⟩
    · rintro rfl a ha hsa
      simp only [List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_range,
        x3hsLaterLayer, List.mem_cons] at ha
      rcases ha with ⟨_, rfl⟩ | ⟨i, hi, rfl | rfl | ⟨_, rfl⟩⟩ <;> simp at hsa <;> omega
  · intro v hv hvs hvt
    simp only [x3hsDAG] at hv hvs hvt ⊢
    have hm_pos : 0 < x.triads.length := by omega
    have hge3 : 3 ≤ x.univSize := h3.resolve_left hm_pos.ne'
    let i := v - 1
    have hi : i < x.triads.length := by omega
    have hv_eq : v = i + 1 := by omega
    have hsum_later : ∀ (p : (ℕ × ℕ) × ℕ → Bool) (c : ℕ),
        (∀ j < x.triads.length,
          (((x3hsLaterLayer x.univSize j).filter p).map Prod.snd).sum =
            if j = c then 3 * x.univSize else 0) →
        ((((List.range x.triads.length).flatMap fun j =>
            x3hsLaterLayer x.univSize j).filter p).map Prod.snd).sum =
          if c < x.triads.length then 3 * x.univSize else 0 := by
      intro p c hspec
      rw [List.filter_flatMap, List.map_flatMap, list_sum_flatMap_eq]
      have hcongr : (List.range x.triads.length).map (fun j =>
          (((x3hsLaterLayer x.univSize j).filter p).map Prod.snd).sum) =
          (List.range x.triads.length).map (fun j => if j = c then 3 * x.univSize else 0) :=
        List.map_congr_left fun j hj => hspec j (List.mem_range.1 hj)
      rw [hcongr]
      have hgen : ∀ m : ℕ,
          ((List.range m).map fun j => if j = c then 3 * x.univSize else 0).sum =
            if c < m then 3 * x.univSize else 0 := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih]
          simp only [List.map_singleton, List.sum_singleton]
          by_cases hcm : c < m
          · have hne : m ≠ c := by omega
            have hlt : c < m + 1 := by omega
            simp [hcm, hne, hlt]
          · by_cases heq : m = c
            · subst heq; simp
            · have hlt : ¬ c < m + 1 := by omega
              simp [hcm, heq, hlt]
      exact hgen x.triads.length
    have hout : (((List.replicate x.univSize ((0, 1), 3) ++
        (List.range x.triads.length).flatMap fun j => x3hsLaterLayer x.univSize j).filter
        fun a : (ℕ × ℕ) × ℕ => a.1.1 == v).map Prod.snd).sum = 3 * x.univSize := by
      rw [List.filter_append, List.map_append, List.sum_append]
      have h0 : ((List.replicate x.univSize ((0, 1), 3)).filter
          fun a : (ℕ × ℕ) × ℕ => a.1.1 == v) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha; simp only [List.mem_replicate] at ha; rcases ha with ⟨_, rfl⟩
        simp; omega
      rw [h0, List.map_nil, List.sum_nil, Nat.zero_add]
      rw [hsum_later (fun a : (ℕ × ℕ) × ℕ => a.1.1 == v) i fun j _ => by
        by_cases hji : j = i
        · subst hji; simp [x3hsLaterLayer, hv_eq]; omega
        · have hne : (j + 1 == v) = false := beq_false_of_ne (by omega)
          simp [x3hsLaterLayer, hne, hji]]
      simp [hi]
    have hin : (((List.replicate x.univSize ((0, 1), 3) ++
        (List.range x.triads.length).flatMap fun j => x3hsLaterLayer x.univSize j).filter
        fun a : (ℕ × ℕ) × ℕ => a.1.2 == v).map Prod.snd).sum = 3 * x.univSize := by
      rw [List.filter_append, List.map_append, List.sum_append]
      by_cases hi0 : i = 0
      · have h0 : ((List.replicate x.univSize ((0, 1), 3)).filter
            fun a : (ℕ × ℕ) × ℕ => a.1.2 == v) = List.replicate x.univSize ((0, 1), 3) := by
          simp [hv_eq, hi0]
        rw [h0, List.map_replicate, List.sum_replicate, smul_eq_mul]
        have h1 : (((List.range x.triads.length).flatMap fun j =>
            x3hsLaterLayer x.univSize j).filter fun a : (ℕ × ℕ) × ℕ => a.1.2 == v) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          simp only [List.mem_flatMap, List.mem_range, x3hsLaterLayer, List.mem_cons,
            List.mem_replicate] at ha
          rcases ha with ⟨j, _, rfl | rfl | ⟨_, rfl⟩⟩ <;> simp <;> omega
        rw [h1, List.map_nil, List.sum_nil, Nat.add_zero, Nat.mul_comm]
      · have h0 : ((List.replicate x.univSize ((0, 1), 3)).filter
            fun a : (ℕ × ℕ) × ℕ => a.1.2 == v) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha; simp only [List.mem_replicate] at ha; rcases ha with ⟨_, rfl⟩
          simp; omega
        rw [h0, List.map_nil, List.sum_nil, Nat.zero_add]
        rw [hsum_later (fun a : (ℕ × ℕ) × ℕ => a.1.2 == v) (i - 1) fun j _ => by
          by_cases hji : j = i - 1
          · subst hji
            have heq : (i - 1 + 2 == v) = true := beq_iff_eq.2 (by omega)
            simp [x3hsLaterLayer, heq]; omega
          · have hne : (j + 2 == v) = false := beq_false_of_ne (by omega)
            simp [x3hsLaterLayer, hne, hji]]
        have hlt : i - 1 < x.triads.length := by omega
        simp [hlt]
    rw [hin, hout]

private lemma x3hs_rest_length (n : ℕ) (tr : (ℕ × ℕ) × ℕ)
    (h1 : tr.1.1 < n) (h2 : tr.1.2 < n) (h3 : tr.2 < n)
    (h12 : tr.1.1 ≠ tr.1.2) (h13 : tr.1.1 ≠ tr.2) (h23 : tr.1.2 ≠ tr.2) :
    ((List.range n).filter fun v => !(v == tr.1.1) && !(v == tr.1.2) && !(v == tr.2)).length =
      n - 3 := by
  let rest := (List.range n).filter fun v => !(v == tr.1.1) && !(v == tr.1.2) && !(v == tr.2)
  have hnd : rest.Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : rest.toFinset = Finset.range n \ {tr.1.1, tr.1.2, tr.2} := by
    ext v
    simp only [rest, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne, Finset.mem_sdiff, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    tauto
  rw [hset, Finset.card_sdiff]
  have hsub : ({tr.1.1, tr.1.2, tr.2} : Finset ℕ) ⊆ Finset.range n := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [Finset.mem_range]
    rcases hv with rfl | rfl | rfl <;> assumption
  rw [Finset.inter_eq_left.2 hsub, Finset.card_range]
  have hcard3 : ({tr.1.1, tr.1.2, tr.2} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  rw [hcard3]

private lemma x3hsLayerArc_spec {x : X3HSInstance} (hsyn : x3hsSyntaxCheck x = true)
    {i u : ℕ} (hi : i < x.triads.length) (hu : u < x.univSize) (isBar : Bool) :
    x.univSize + i * (x.univSize - 1) ≤ x3hsLayerArc x.univSize i x.triads[i] u isBar ∧
    x3hsLayerArc x.univSize i x.triads[i] u isBar < x.univSize + (i + 1) * (x.univSize - 1) ∧
    (x3hsLayerArc x.univSize i x.triads[i] u isBar = x.univSize + i * (x.univSize - 1) ↔
      (u = x.triads[i].1.1 ∨ u = x.triads[i].1.2 ∨ u = x.triads[i].2) ∧ isBar = false) ∧
    (x3hsLayerArc x.univSize i x.triads[i] u isBar = x.univSize + i * (x.univSize - 1) + 1 ↔
      (u = x.triads[i].1.1 ∨ u = x.triads[i].1.2 ∨ u = x.triads[i].2) ∧ isBar = true) ∧
    (∀ r < x.univSize - 3,
      x3hsLayerArc x.univSize i x.triads[i] u isBar = x.univSize + i * (x.univSize - 1) + 2 + r ↔
      u ∉ ({x.triads[i].1.1, x.triads[i].1.2, x.triads[i].2} : Finset ℕ) ∧
      ((List.range x.univSize).filter fun v =>
        !(v == x.triads[i].1.1) && !(v == x.triads[i].1.2) && !(v == x.triads[i].2)).idxOf u =
        r) := by
  set n := x.univSize
  set tr := x.triads[i]
  obtain ⟨h1, h2, h3, h12, h13, h23⟩ :=
    (x3hsSyntaxCheck_eq_true_iff x).1 hsyn tr (List.getElem_mem hi)
  have hge3 : 3 ≤ n := by omega
  have hsp : (i + 1) * (n - 1) = i * (n - 1) + (n - 1) := Nat.succ_mul i (n - 1)
  let rest := (List.range n).filter fun v => !(v == tr.1.1) && !(v == tr.1.2) && !(v == tr.2)
  have hrest_len : rest.length = n - 3 := x3hs_rest_length n tr h1 h2 h3 h12 h13 h23
  by_cases hin : u = tr.1.1 ∨ u = tr.1.2 ∨ u = tr.2
  · have hcond : (u == tr.1.1 || u == tr.1.2 || u == tr.2) = true := by
      rcases hin with rfl | rfl | rfl <;> simp
    have he : x3hsLayerArc n i tr u isBar =
        if isBar then n + i * (n - 1) + 1 else n + i * (n - 1) := by
      simp [x3hsLayerArc, hcond]
    have hinF : u ∈ ({tr.1.1, tr.1.2, tr.2} : Finset ℕ) := by simpa using hin
    cases isBar
    · simp only [Bool.false_eq_true, ↓reduceIte] at he
      refine ⟨by omega, by omega, by simp [he, hin], by rw [he]; simp, fun r _ => ?_⟩
      simp [he, hinF]; omega
    · simp only [↓reduceIte] at he
      refine ⟨by omega, by omega, by rw [he]; simp, by simp [he, hin], fun r _ => ?_⟩
      simp [he, hinF]; omega
  · have hcond : (u == tr.1.1 || u == tr.1.2 || u == tr.2) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      tauto
    have he : x3hsLayerArc n i tr u isBar = n + i * (n - 1) + 2 + rest.idxOf u := by
      simp [x3hsLayerArc, hcond, rest]
    have hmem : u ∈ rest := by
      simp only [rest, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne]
      exact ⟨hu, ⟨⟨fun h => hin (Or.inl h), fun h => hin (Or.inr (Or.inl h))⟩,
        fun h => hin (Or.inr (Or.inr h))⟩⟩
    have hidx_lt : rest.idxOf u < n - 3 := hrest_len ▸ List.idxOf_lt_length_of_mem hmem
    have hnotF : u ∉ ({tr.1.1, tr.1.2, tr.2} : Finset ℕ) := by simpa using hin
    refine ⟨by omega, by omega, by simp [he, hin]; omega, by simp [he, hin]; omega,
      fun r _ => ?_⟩
    simp only [he, hnotF, not_false_eq_true, true_and, rest]
    omega

private lemma x3hsPaths_length (x : X3HSInstance) :
    (x3hsPaths x).length = 2 * x.univSize := by
  simp [x3hsPaths]; omega

private lemma x3hsPaths_getElem (x : X3HSInstance) {j : ℕ} (hj : j < 2 * x.univSize) :
    (x3hsPaths x)[j]'(by rw [x3hsPaths_length]; exact hj) =
      let u := if j < x.univSize then j else j - x.univSize
      let isBar := decide (x.univSize ≤ j)
      u :: (x.triads.zipIdx).map fun ti => x3hsLayerArc x.univSize ti.2 ti.1 u isBar := by
  simp only [x3hsPaths]
  by_cases hlt : j < x.univSize
  · rw [List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact hlt)]
    have hge : ¬ x.univSize ≤ j := by omega
    simp [hlt, hge]
  · rw [List.getElem_append_right (by simp only [List.length_map, List.length_range]; omega)]
    have hge : x.univSize ≤ j := by omega
    simp [hlt, hge]

private lemma mem_x3hsPaths_layer0_iff {x : X3HSInstance} (hsyn : x3hsSyntaxCheck x = true)
    {j u : ℕ} (hj : j < 2 * x.univSize) (hu : u < x.univSize) :
    u ∈ (x3hsPaths x)[j]'(by rw [x3hsPaths_length]; exact hj) ↔
      j = u ∨ j = x.univSize + u := by
  rw [x3hsPaths_getElem x hj]
  simp only [List.mem_cons, List.mem_map]
  constructor
  · rintro (h | ⟨ti, hti, heq⟩)
    · by_cases hlt : j < x.univSize
      · simp [hlt] at h; exact Or.inl h.symm
      · simp [hlt] at h; exact Or.inr (by omega)
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hti
      simp only [List.length_zipIdx] at hi
      simp only [List.getElem_zipIdx, Nat.zero_add] at hget
      rw [← hget] at heq; dsimp only at heq
      have hu' : (if j < x.univSize then j else j - x.univSize) < x.univSize := by
        split_ifs <;> omega
      have hspec := (x3hsLayerArc_spec hsyn hi hu' (decide (x.univSize ≤ j))).1
      omega
  · rintro (rfl | rfl)
    · exact Or.inl (by simp [hu])
    · exact Or.inl (by simp)

private lemma mem_x3hsPaths_later_iff {x : X3HSInstance} (hsyn : x3hsSyntaxCheck x = true)
    {j i r : ℕ} (hj : j < 2 * x.univSize) (hi : i < x.triads.length) (hr : r < x.univSize - 1) :
    x.univSize + i * (x.univSize - 1) + r ∈
      (x3hsPaths x)[j]'(by rw [x3hsPaths_length]; exact hj) ↔
      x3hsLayerArc x.univSize i x.triads[i]
        (if j < x.univSize then j else j - x.univSize) (decide (x.univSize ≤ j)) =
      x.univSize + i * (x.univSize - 1) + r := by
  rw [x3hsPaths_getElem x hj]
  simp only [List.mem_cons, List.mem_map]
  have hu' : (if j < x.univSize then j else j - x.univSize) < x.univSize := by
    split_ifs <;> omega
  constructor
  · rintro (h | ⟨ti, hti, heq⟩)
    · omega
    · obtain ⟨i', hi', hget⟩ := List.mem_iff_getElem.1 hti
      simp only [List.length_zipIdx] at hi'
      simp only [List.getElem_zipIdx, Nat.zero_add] at hget
      rw [← hget] at heq; dsimp only at heq
      have hspec := x3hsLayerArc_spec hsyn hi' hu' (decide (x.univSize ≤ j))
      have hlow := hspec.1
      have hhi := hspec.2.1
      have hi_eq : i' = i := by
        by_contra hne
        rcases Nat.lt_or_gt.1 hne with hlt | hgt
        · have h1 : (i' + 1) * (x.univSize - 1) ≤ i * (x.univSize - 1) :=
            Nat.mul_le_mul_right _ hlt
          omega
        · have h1 : (i + 1) * (x.univSize - 1) ≤ i' * (x.univSize - 1) :=
            Nat.mul_le_mul_right _ hgt
          have hsp : (i + 1) * (x.univSize - 1) = i * (x.univSize - 1) + (x.univSize - 1) :=
            Nat.succ_mul i (x.univSize - 1)
          omega
      subst hi_eq
      exact heq
  · intro heq
    refine Or.inr ⟨(x.triads[i], i), ?_, heq⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi], by simp⟩

private lemma mem_stPath_iff_mem_val {n : ℕ} {l : List (Fin n)} {L : List ℕ}
    (h : l.map Fin.val = L) (a : Fin n) : a ∈ l ↔ a.val ∈ L := by
  rw [← h]
  constructor
  · intro hm; exact List.mem_map.2 ⟨a, hm, rfl⟩
  · intro hm; obtain ⟨b, hb, hba⟩ := List.mem_map.1 hm; exact (Fin.ext hba : b = a) ▸ hb

private lemma x3hsPaths_toStPath {x : X3HSInstance} (hsyn : x3hsSyntaxCheck x = true)
    (hnpos : 0 < x.univSize) :
    let hval := x3hsDAG_isValid hsyn hnpos
    ∃ P : Fin (x3hsPaths x).length → StPath ((x3hsDAG x).toStDAG hval),
      ∀ j : Fin (x3hsPaths x).length, (P j).arcs.map Fin.val = (x3hsPaths x)[j.val] := by
  intro hval
  have h3 : x.triads.length = 0 ∨ 3 ≤ x.univSize := by
    by_cases hm : x.triads = []
    · exact Or.inl (by simp [hm])
    · exact Or.inr (x3hs_univSize_ge_three hsyn hm)
  have harcs_len := x3hsDAG_arcs_length x h3
  have hex : ∀ j : Fin (x3hsPaths x).length,
      ∃ p : StPath ((x3hsDAG x).toStDAG hval), p.arcs.map Fin.val = (x3hsPaths x)[j.val] := by
    intro j
    have hj : j.val < 2 * x.univSize := by simpa [x3hsPaths_length] using j.2
    let u := if j.val < x.univSize then j.val else j.val - x.univSize
    let isBar := decide (x.univSize ≤ j.val)
    have hu : u < x.univSize := by simp only [u]; split_ifs <;> omega
    have hpath_eq : (x3hsPaths x)[j.val] =
        u :: (x.triads.zipIdx).map fun ti => x3hsLayerArc x.univSize ti.2 ti.1 u isBar :=
      x3hsPaths_getElem x hj
    have hmem_lt : ∀ e ∈ (x3hsPaths x)[j.val], e < (x3hsDAG x).arcs.length := by
      intro e he
      rw [hpath_eq, List.mem_cons, List.mem_map] at he
      rw [harcs_len]
      rcases he with rfl | ⟨ti, hti, rfl⟩
      · omega
      · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hti
        simp only [List.length_zipIdx] at hi
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        rw [← hget]; dsimp only
        have hhi := (x3hsLayerArc_spec hsyn hi hu isBar).2.1
        have hmul : (i + 1) * (x.univSize - 1) ≤ x.triads.length * (x.univSize - 1) :=
          Nat.mul_le_mul_right _ hi
        omega
    let arcsFin : List (Fin (x3hsDAG x).arcs.length) :=
      (x3hsPaths x)[j.val].attach.map fun e => ⟨e.1, hmem_lt e.1 e.2⟩
    have hlen_eq : arcsFin.length = (x3hsPaths x)[j.val].length := by simp [arcsFin]
    have hget_fin : ∀ (t : ℕ) (ht : t < arcsFin.length),
        (arcsFin[t]'ht).val = ((x3hsPaths x)[j.val])[t]'(hlen_eq ▸ ht) := fun t ht => by
      simp [arcsFin]
    have hmap : arcsFin.map Fin.val = (x3hsPaths x)[j.val] :=
      List.ext_getElem (by simp [hlen_eq]) fun t ht _ => by
        rw [List.getElem_map]; exact hget_fin t (by simp only [List.length_map] at ht; exact ht)
    have hlen_arcs : arcsFin.length = x.triads.length + 1 := by
      rw [hlen_eq, hpath_eq]; simp
    have hne : arcsFin ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hget_endpoints : ∀ (t : ℕ) (ht : t < arcsFin.length),
        ((x3hsDAG x).arcs[(arcsFin[t]'ht).val]).1 = (t, t + 1) := by
      intro t ht
      have hv : (arcsFin[t]'ht).val = ((x3hsPaths x)[j.val])[t]'(hlen_eq ▸ ht) := hget_fin t ht
      rcases t with _ | i
      · have h0 : (arcsFin[0]'ht).val = u := by rw [hv]; simp [hpath_eq]
        simp_rw [h0]; rw [x3hsDAG_getElem_layer0 x hu]
      · have hi : i < x.triads.length := by omega
        have hge3 : 3 ≤ x.univSize := h3.resolve_left (by omega)
        have hi_val : (arcsFin[i + 1]'ht).val = x3hsLayerArc x.univSize i x.triads[i] u isBar := by
          rw [hv]; simp [hpath_eq]
        have hspec := x3hsLayerArc_spec hsyn hi hu isBar
        have hsp : (i + 1) * (x.univSize - 1) = i * (x.univSize - 1) + (x.univSize - 1) :=
          Nat.succ_mul i (x.univSize - 1)
        let r := x3hsLayerArc x.univSize i x.triads[i] u isBar -
          (x.univSize + i * (x.univSize - 1))
        have hr : r < x.univSize - 1 := by have := hspec.1; have := hspec.2.1; omega
        have hidx_eq : (arcsFin[i + 1]'ht).val = x.univSize + i * (x.univSize - 1) + r := by
          have := hspec.1; rw [hi_val]; omega
        simp_rw [hidx_eq]
        rw [x3hsDAG_getElem_later x hge3 hi hr]
        split_ifs <;> rfl
    refine ⟨⟨arcsFin, hne, ?_, ?_, ?_⟩, hmap⟩
    · apply Fin.ext
      rw [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val, List.head_eq_getElem_zero]
      exact congrArg Prod.fst (hget_endpoints 0 (by omega))
    · apply Fin.ext
      rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val, List.getLast_eq_getElem]
      have h1 := congrArg Prod.snd (hget_endpoints (arcsFin.length - 1) (by omega))
      rw [h1]; change arcsFin.length - 1 + 1 = x.triads.length + 1; omega
    · rw [List.isChain_iff_getElem]
      intro t ht
      apply Fin.ext
      rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val]
      exact (congrArg Prod.snd (hget_endpoints t (by omega))).trans
        (congrArg Prod.fst (hget_endpoints (t + 1) ht)).symm
  choose P hP using hex
  exact ⟨P, hP⟩

/-- **Correctness of the Section 6 partner-path reduction**: `x3hsToKFWA x ∈ KFWA ↔ x ∈ X3HS`. -/
theorem mem_KFWA_x3hsToKFWA_iff (x : X3HSInstance) :
    x3hsToKFWA x ∈ KFWA ↔ x ∈ X3HS := by
  by_cases hsyn : x3hsSyntaxCheck x = true
  · have hsyn' := (x3hsSyntaxCheck_eq_true_iff x).1 hsyn
    by_cases hn0 : x.univSize = 0
    · simp only [x3hsToKFWA, hsyn, ↓reduceIte, hn0, beq_self_eq_true]
      have htri_nil : x.triads = [] := by
        cases ht : x.triads with
        | nil => rfl
        | cons tr _ => have := hsyn' tr (by simp [ht]); omega
      constructor
      · intro _
        exact ⟨hsyn', ∅, fun u hu => by simp at hu, fun tr htr => by simp [htri_nil] at htr⟩
      · intro _
        have hval : (FlowDAG.mk 2 0 1 [((0, 1), 1)]).IsValid := by
          refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro a ha; simp only [List.mem_singleton] at ha; subst ha; decide
          · intro a ha; simp only [List.mem_singleton] at ha; subst ha; decide
          · intro v hv
            have hlt : ∀ u w, Relation.TransGen (FlowDAG.mk 2 0 1 [((0, 1), 1)]).Adj u w →
                u < w := by
              intro u w htr
              induction htr with
              | single h =>
                obtain ⟨a, ha, rfl, rfl⟩ := h; simp only [List.mem_singleton] at ha
                subst ha; dsimp; omega
              | tail _ h ih =>
                obtain ⟨a, ha, rfl, rfl⟩ := h; simp only [List.mem_singleton] at ha
                subst ha; dsimp at *; omega
            exact Nat.lt_irrefl v (hlt v v hv)
          · intro v hv; simp at hv; interval_cases v <;> simp
          · intro v hv; simp at hv; interval_cases v <;> simp
          · intro v hv h0 h1; simp at hv h0 h1; omega
        refine ⟨hval, by decide, fun _ => ⟨[⟨0, by decide⟩], by simp,
            by apply Fin.ext; simp [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val],
            by apply Fin.ext; simp [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val],
            by simp⟩,
          fun j => by fin_cases j; simp, fun _ => 1, fun _ => Nat.one_pos, fun a => by
            fin_cases a; simp [FlowDAG.toStFlow_val]⟩
    · have hnpos : 0 < x.univSize := Nat.pos_of_ne_zero hn0
      have hbeq : (x.univSize == 0) = false := by simp [hn0]
      simp only [x3hsToKFWA, hsyn, hbeq, Bool.false_eq_true, ↓reduceIte]
      have hval := x3hsDAG_isValid hsyn hnpos
      obtain ⟨P₀, hP₀⟩ := x3hsPaths_toStPath hsyn hnpos
      have h3 : x.triads.length = 0 ∨ 3 ≤ x.univSize := by
        by_cases hm : x.triads = []
        · exact Or.inl (by simp [hm])
        · exact Or.inr (x3hs_univSize_ge_three hsyn hm)
      have hlen_p : (x3hsPaths x).length = 2 * x.univSize := x3hsPaths_length x
      constructor
      · -- Forward: a KFWA solution yields an X3HS hitting set `X = {u < n | w(p_u) = 2}`
        rintro ⟨hval', _, P, hP, w, hwpos, hdec⟩
        let wp (u : ℕ) (hu : u < x.univSize) : ℕ := w ⟨u, by rw [hlen_p]; omega⟩
        let wbar (u : ℕ) (hu : u < x.univSize) : ℕ := w ⟨x.univSize + u, by rw [hlen_p]; omega⟩
        have hpartner : ∀ u (hu : u < x.univSize), wp u hu + wbar u hu = 3 := by
          intro u hu
          let a : Fin (x3hsDAG x).arcs.length := ⟨u, by simp [x3hsDAG]; omega⟩
          have hda := hdec a
          rw [FlowDAG.toStFlow_val, show ((x3hsDAG x).arcs[a.val]'a.2) = ((0, 1), 3) from
            x3hsDAG_getElem_layer0 x hu] at hda
          let j1 : Fin (x3hsPaths x).length := ⟨u, by rw [hlen_p]; omega⟩
          let j2 : Fin (x3hsPaths x).length := ⟨x.univSize + u, by rw [hlen_p]; omega⟩
          have hj12 : j1 ≠ j2 := fun h => by
            have := congrArg Fin.val h; simp [j1, j2] at this; omega
          have hf : (Finset.univ.filter fun j : Fin (x3hsPaths x).length => a ∈ (P j).arcs) =
              {j1, j2} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_stPath_iff_mem_val (hP j),
              Finset.mem_insert, Finset.mem_singleton]
            rw [mem_x3hsPaths_layer0_iff hsyn (by rw [← hlen_p]; exact j.2) hu]
            simp [Fin.ext_iff, j1, j2]
          rw [← Finset.sum_filter, hf, Finset.sum_pair hj12] at hda
          exact hda.symm
        have hwp_val : ∀ u (hu : u < x.univSize), wp u hu = 1 ∨ wp u hu = 2 := by
          intro u hu
          have h1 := hwpos ⟨u, by rw [hlen_p]; omega⟩
          have h2 := hwpos ⟨x.univSize + u, by rw [hlen_p]; omega⟩
          have h3' := hpartner u hu
          dsimp [wp, wbar] at h3' ⊢; omega
        refine ⟨hsyn', (Finset.range x.univSize).filter (fun u =>
            ∃ hu : u < x.univSize, wp u hu = 2),
          fun u hu => Finset.mem_range.1 (Finset.mem_filter.1 hu).1, ?_⟩
        intro tr htr
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 htr
        obtain ⟨h1, h2, h3', h12, h13, h23⟩ := hsyn' x.triads[i] (List.getElem_mem hi)
        have hge3 : 3 ≤ x.univSize := by omega
        let idx := x.univSize + i * (x.univSize - 1)
        have hidx_lt : idx < (x3hsDAG x).arcs.length := by
          rw [x3hsDAG_arcs_length x (Or.inr hge3)]
          have hmul : (i + 1) * (x.univSize - 1) ≤ x.triads.length * (x.univSize - 1) :=
            Nat.mul_le_mul_right _ hi
          have hsp : (i + 1) * (x.univSize - 1) = i * (x.univSize - 1) + (x.univSize - 1) :=
            Nat.succ_mul i (x.univSize - 1)
          omega
        let a : Fin (x3hsDAG x).arcs.length := ⟨idx, hidx_lt⟩
        have hda := hdec a
        rw [FlowDAG.toStFlow_val] at hda
        have hgetL : ((x3hsDAG x).arcs[a.val]'a.2) = ((i + 1, i + 2), 4) := by
          simpa [a, idx] using x3hsDAG_getElem_later x hge3 hi (r := 0) (by omega)
        rw [hgetL] at hda
        let ja : Fin (x3hsPaths x).length := ⟨x.triads[i].1.1, by rw [hlen_p]; omega⟩
        let jb : Fin (x3hsPaths x).length := ⟨x.triads[i].1.2, by rw [hlen_p]; omega⟩
        let jc : Fin (x3hsPaths x).length := ⟨x.triads[i].2, by rw [hlen_p]; omega⟩
        have hf : (Finset.univ.filter fun j : Fin (x3hsPaths x).length => a ∈ (P j).arcs) =
            {ja, jb, jc} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_stPath_iff_mem_val (hP j),
            Finset.mem_insert, Finset.mem_singleton]
          have h0 : idx + 0 = a.val := by simp [a]
          rw [← h0, mem_x3hsPaths_later_iff hsyn (by rw [← hlen_p]; exact j.2) hi (by omega)]
          have hu' : (if j.val < x.univSize then j.val else j.val - x.univSize) < x.univSize := by
            split_ifs <;> omega
          simp only [Nat.add_zero]
          rw [(x3hsLayerArc_spec hsyn hi hu' (decide (x.univSize ≤ j.val))).2.2.1]
          simp only [decide_eq_false_iff_not, not_le]
          constructor
          · rintro ⟨hor, hlt⟩
            simp only [hlt, ↓reduceIte] at hor
            rcases hor with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))
          · rintro (rfl | rfl | rfl)
            · exact ⟨by simp [ja, h1], h1⟩
            · exact ⟨by simp [jb, h2], h2⟩
            · exact ⟨by simp [jc, h3'], h3'⟩
        have hab' : ja ≠ jb := fun h => h12 (congrArg Fin.val h)
        have hac' : ja ≠ jc := fun h => h13 (congrArg Fin.val h)
        have hbc' : jb ≠ jc := fun h => h23 (congrArg Fin.val h)
        rw [← Finset.sum_filter, hf, Finset.sum_insert (by simp [hab', hac']),
          Finset.sum_pair hbc'] at hda
        have hwa := hwp_val x.triads[i].1.1 h1
        have hwb := hwp_val x.triads[i].1.2 h2
        have hwc := hwp_val x.triads[i].2 h3'
        dsimp [wp] at hwa hwb hwc
        refine (card_triple_inter_eq_one_iff h12 h13 h23 _).2 ?_
        simp only [Finset.mem_filter, Finset.mem_range, h1, h2, h3', exists_true_left, true_and]
        rcases hwa with ha1 | ha2 <;> rcases hwb with hb1 | hb2 <;> rcases hwc with hc1 | hc2
        all_goals dsimp [ja, jb, jc] at hda; try omega
        all_goals simp_all [wp]
      · -- Backward: hitting set `X` yields `w(p_u) = 2` if `u ∈ X` else `1`,
        -- and `w(\bar{p}_u) = 3 - w(p_u)`.
        rintro ⟨_, X, _, hXhit⟩
        let w : Fin (x3hsPaths x).length → ℕ := fun j =>
          if j.val < x.univSize then if j.val ∈ X then 2 else 1
          else if j.val - x.univSize ∈ X then 1 else 2
        refine ⟨hval, by rw [hlen_p]; omega, P₀, hP₀, w, fun j => by dsimp [w]; split_ifs <;> omega,
          ?_⟩
        intro a
        rw [FlowDAG.toStFlow_val]
        by_cases ha0 : a.val < x.univSize
        · rw [x3hsDAG_getElem_layer0 x ha0]
          let j1 : Fin (x3hsPaths x).length := ⟨a.val, by rw [hlen_p]; omega⟩
          let j2 : Fin (x3hsPaths x).length := ⟨x.univSize + a.val, by rw [hlen_p]; omega⟩
          have hj12 : j1 ≠ j2 := fun h => by
            have := congrArg Fin.val h; simp [j1, j2] at this; omega
          have hf : (Finset.univ.filter fun j : Fin (x3hsPaths x).length => a ∈ (P₀ j).arcs) =
              {j1, j2} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_stPath_iff_mem_val (hP₀ j),
              Finset.mem_insert, Finset.mem_singleton]
            rw [mem_x3hsPaths_layer0_iff hsyn (by rw [← hlen_p]; exact j.2) ha0]
            simp [Fin.ext_iff, j1, j2]
          rw [← Finset.sum_filter, hf, Finset.sum_pair hj12]
          dsimp [w, j1, j2]
          have hlt2 : ¬ x.univSize + a.val < x.univSize := by omega
          simp only [ha0, hlt2, ↓reduceIte, Nat.add_sub_cancel_left]
          by_cases hm : a.val ∈ X <;> simp [hm]
        · have hlt_len : a.val < x.univSize + x.triads.length * (x.univSize - 1) :=
            x3hsDAG_arcs_length x h3 ▸ a.2
          have hm_pos : 0 < x.triads.length := by
            by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0] at hlt_len; omega
          have hge3 : 3 ≤ x.univSize := h3.resolve_left hm_pos.ne'
          let d := a.val - x.univSize
          let i := d / (x.univSize - 1)
          let r := d % (x.univSize - 1)
          have hr : r < x.univSize - 1 := Nat.mod_lt _ (by omega)
          have hd_eq : a.val = x.univSize + i * (x.univSize - 1) + r := by
            have hdiv := Nat.div_add_mod d (x.univSize - 1)
            have : i * (x.univSize - 1) + r = d := by simpa [i, r, Nat.mul_comm] using hdiv
            omega
          have hi : i < x.triads.length := by
            by_contra hge
            have : x.triads.length * (x.univSize - 1) ≤ i * (x.univSize - 1) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          have ha_get : ((x3hsDAG x).arcs[a.val]'a.2) =
              if r = 0 then ((i + 1, i + 2), 4)
              else if r = 1 then ((i + 1, i + 2), 5)
              else ((i + 1, i + 2), 3) := by
            simpa [← hd_eq] using x3hsDAG_getElem_later x hge3 hi hr
          rw [ha_get]
          obtain ⟨h1, h2, h3', h12, h13, h23⟩ := hsyn' x.triads[i] (List.getElem_mem hi)
          have hhit := (card_triple_inter_eq_one_iff h12 h13 h23 X).1
            (hXhit x.triads[i] (List.getElem_mem hi))
          have hmem_a : ∀ j : Fin (x3hsPaths x).length,
              a ∈ (P₀ j).arcs ↔
              x3hsLayerArc x.univSize i x.triads[i]
                (if j.val < x.univSize then j.val else j.val - x.univSize)
                (decide (x.univSize ≤ j.val)) = x.univSize + i * (x.univSize - 1) + r := by
            intro j
            rw [mem_stPath_iff_mem_val (hP₀ j), hd_eq,
              mem_x3hsPaths_later_iff hsyn (by rw [← hlen_p]; exact j.2) hi hr]
          rcases r with _ | _ | r'
          · simp only [↓reduceIte]
            let ja : Fin (x3hsPaths x).length := ⟨x.triads[i].1.1, by rw [hlen_p]; omega⟩
            let jb : Fin (x3hsPaths x).length := ⟨x.triads[i].1.2, by rw [hlen_p]; omega⟩
            let jc : Fin (x3hsPaths x).length := ⟨x.triads[i].2, by rw [hlen_p]; omega⟩
            have hf : (Finset.univ.filter fun j : Fin (x3hsPaths x).length =>
                a ∈ (P₀ j).arcs) = {ja, jb, jc} := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_a,
                Finset.mem_insert, Finset.mem_singleton, Nat.add_zero]
              have hu' : (if j.val < x.univSize then j.val else j.val - x.univSize) <
                  x.univSize := by split_ifs <;> omega
              rw [(x3hsLayerArc_spec hsyn hi hu' (decide (x.univSize ≤ j.val))).2.2.1]
              simp only [decide_eq_false_iff_not, not_le]
              constructor
              · rintro ⟨hor, hlt⟩; simp only [hlt, ↓reduceIte] at hor
                rcases hor with h | h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Or.inl (Fin.ext h))
                · exact Or.inr (Or.inr (Fin.ext h))
              · rintro (rfl | rfl | rfl)
                · exact ⟨by simp [ja, h1], h1⟩
                · exact ⟨by simp [jb, h2], h2⟩
                · exact ⟨by simp [jc, h3'], h3'⟩
            have hab' : ja ≠ jb := fun h => h12 (congrArg Fin.val h)
            have hac' : ja ≠ jc := fun h => h13 (congrArg Fin.val h)
            have hbc' : jb ≠ jc := fun h => h23 (congrArg Fin.val h)
            rw [← Finset.sum_filter, hf, Finset.sum_insert (by simp [hab', hac']),
              Finset.sum_pair hbc']
            dsimp [w, ja, jb, jc]; simp only [h1, h2, h3', ↓reduceIte]
            by_cases haX : x.triads[i].1.1 ∈ X <;> by_cases hbX : x.triads[i].1.2 ∈ X <;>
              by_cases hcX : x.triads[i].2 ∈ X <;> simp [haX, hbX, hcX] at hhit ⊢
          · simp only [show (0 + 1 = 0) = False by decide, ↓reduceIte]
            let ja : Fin (x3hsPaths x).length :=
              ⟨x.univSize + x.triads[i].1.1, by rw [hlen_p]; omega⟩
            let jb : Fin (x3hsPaths x).length :=
              ⟨x.univSize + x.triads[i].1.2, by rw [hlen_p]; omega⟩
            let jc : Fin (x3hsPaths x).length :=
              ⟨x.univSize + x.triads[i].2, by rw [hlen_p]; omega⟩
            have hf : (Finset.univ.filter fun j : Fin (x3hsPaths x).length =>
                a ∈ (P₀ j).arcs) = {ja, jb, jc} := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_a,
                Finset.mem_insert, Finset.mem_singleton]
              have hu' : (if j.val < x.univSize then j.val else j.val - x.univSize) <
                  x.univSize := by split_ifs <;> omega
              rw [(x3hsLayerArc_spec hsyn hi hu' (decide (x.univSize ≤ j.val))).2.2.2.1]
              simp only [decide_eq_true_eq]
              constructor
              · rintro ⟨hor, hge⟩
                have hlt : ¬ j.val < x.univSize := by omega
                simp only [hlt, ↓reduceIte] at hor
                rcases hor with h | h | h
                · exact Or.inl (Fin.ext (by simp [ja]; omega))
                · exact Or.inr (Or.inl (Fin.ext (by simp [jb]; omega)))
                · exact Or.inr (Or.inr (Fin.ext (by simp [jc]; omega)))
              · rintro (rfl | rfl | rfl)
                · exact ⟨by simp [ja], Nat.le_add_right _ _⟩
                · exact ⟨by simp [jb], Nat.le_add_right _ _⟩
                · exact ⟨by simp [jc], Nat.le_add_right _ _⟩
            have hab' : ja ≠ jb := fun h => h12 (by
              have := congrArg Fin.val h; simp [ja, jb] at this; omega)
            have hac' : ja ≠ jc := fun h => h13 (by
              have := congrArg Fin.val h; simp [ja, jc] at this; omega)
            have hbc' : jb ≠ jc := fun h => h23 (by
              have := congrArg Fin.val h; simp [jb, jc] at this; omega)
            rw [← Finset.sum_filter, hf, Finset.sum_insert (by simp [hab', hac']),
              Finset.sum_pair hbc']
            dsimp [w, ja, jb, jc]
            have hna : ¬ x.univSize + x.triads[i].1.1 < x.univSize := by omega
            have hnb : ¬ x.univSize + x.triads[i].1.2 < x.univSize := by omega
            have hnc : ¬ x.univSize + x.triads[i].2 < x.univSize := by omega
            simp only [hna, hnb, hnc, ↓reduceIte, Nat.add_sub_cancel_left]
            by_cases haX : x.triads[i].1.1 ∈ X <;> by_cases hbX : x.triads[i].1.2 ∈ X <;>
              by_cases hcX : x.triads[i].2 ∈ X <;> simp [haX, hbX, hcX] at hhit ⊢
          · simp only [show (r' + 1 + 1 = 0) = False by simp,
              show (r' + 1 + 1 = 1) = False by simp, ↓reduceIte]
            let rest := (List.range x.univSize).filter fun v =>
              !(v == x.triads[i].1.1) && !(v == x.triads[i].1.2) && !(v == x.triads[i].2)
            have hrest_len : rest.length = x.univSize - 3 :=
              x3hs_rest_length x.univSize x.triads[i] h1 h2 h3' h12 h13 h23
            have hr' : r' < rest.length := by omega
            let u := rest[r']'hr'
            have hu_mem : u ∈ rest := List.getElem_mem hr'
            have hu_lt : u < x.univSize := by
              simp only [rest, List.mem_filter, List.mem_range] at hu_mem; exact hu_mem.1
            have hidx_u : rest.idxOf u = r' :=
              List.Nodup.idxOf_getElem ((List.nodup_range).filter _) r' hr'
            let j1 : Fin (x3hsPaths x).length := ⟨u, by rw [hlen_p]; omega⟩
            let j2 : Fin (x3hsPaths x).length := ⟨x.univSize + u, by rw [hlen_p]; omega⟩
            have hj12 : j1 ≠ j2 := fun h => by
              have := congrArg Fin.val h; simp [j1, j2] at this; omega
            have hf : (Finset.univ.filter fun j : Fin (x3hsPaths x).length =>
                a ∈ (P₀ j).arcs) = {j1, j2} := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_a,
                Finset.mem_insert, Finset.mem_singleton]
              have hu' : (if j.val < x.univSize then j.val else j.val - x.univSize) <
                  x.univSize := by split_ifs <;> omega
              have hspec := (x3hsLayerArc_spec hsyn hi hu'
                (decide (x.univSize ≤ j.val))).2.2.2.2 r' (by omega)
              rw [show x.univSize + i * (x.univSize - 1) + (r' + 2) =
                x.univSize + i * (x.univSize - 1) + 2 + r' by omega, hspec]
              constructor
              · rintro ⟨hnot, hidx⟩
                have hv_mem : (if j.val < x.univSize then j.val else j.val - x.univSize) ∈
                    rest := by
                  simp only [rest, List.mem_filter, List.mem_range, Bool.and_eq_true,
                    Bool.not_eq_true', beq_eq_false_iff_ne]
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                  exact ⟨hu', ⟨⟨hnot.1, hnot.2.1⟩, hnot.2.2⟩⟩
                have hv_eq : (if j.val < x.univSize then j.val else j.val - x.univSize) = u :=
                  (List.idxOf_inj hv_mem).1 (hidx.trans hidx_u.symm)
                by_cases hlt : j.val < x.univSize
                · simp only [hlt, ↓reduceIte] at hv_eq; exact Or.inl (Fin.ext hv_eq)
                · simp only [hlt, ↓reduceIte] at hv_eq
                  exact Or.inr (Fin.ext (by simp [j2]; omega))
              · rintro (rfl | rfl)
                · simp only [j1, hu_lt, ↓reduceIte]; refine ⟨?_, hidx_u⟩
                  simp only [rest, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
                    beq_eq_false_iff_ne] at hu_mem
                  simp [hu_mem.2.1.1, hu_mem.2.1.2, hu_mem.2.2]
                · simp only [j2, show ¬ x.univSize + u < x.univSize by omega, ↓reduceIte,
                    Nat.add_sub_cancel_left]; refine ⟨?_, hidx_u⟩
                  simp only [rest, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
                    beq_eq_false_iff_ne] at hu_mem
                  simp [hu_mem.2.1.1, hu_mem.2.1.2, hu_mem.2.2]
            rw [← Finset.sum_filter, hf, Finset.sum_pair hj12]
            dsimp [w, j1, j2]
            have hlt2 : ¬ x.univSize + u < x.univSize := by omega
            simp only [hu_lt, hlt2, ↓reduceIte, Nat.add_sub_cancel_left]
            by_cases hm : u ∈ X <;> simp [hm]
  · simp only [x3hsToKFWA, hsyn]
    constructor
    · rintro ⟨_, hk, _⟩; simp at hk
    · rintro ⟨hsyn', _⟩
      exact absurd ((x3hsSyntaxCheck_eq_true_iff x).2 hsyn') hsyn

theorem polyTimeReducible_X3HS_KFWA :
    PolyTimeReducible encX3HS encKFWA X3HS KFWA :=
  ⟨x3hsToKFWA, computableInPolyTime_x3hsToKFWA, fun x => (mem_KFWA_x3hsToKFWA_iff x).symm⟩

theorem KFWA_npHard : NPHard encKFWA KFWA :=
  X3HS_npHard.trans polyTimeReducible_X3HS_KFWA

/-- **Theorem 12 (`thm:x3h-reduction`, `main.tex:1082-1084`)**: `$k$-Flow Weight Assignment`
(`KFWA`) is NP-complete. -/
theorem KFWA_npComplete : NPComplete encKFWA KFWA :=
  ⟨KFWA_mem_NP, KFWA_npHard⟩

/-! ### Section 6 remark (`main.tex:1138-1141`): unprescribed `(|U| + 1)`-path full-rank
decomposition -/

/-- **Section 6 remark (`main.tex:1138-1141`)**: for every syntactically valid `X3HS` instance
with at least one triad (hence `n = |U| ≥ 3`), the reduced graph `x3hsDAG x` always admits an
unprescribed flow decomposition into `n + 1` paths (`n - 1` paths of weight `3`, one of weight `2`,
and one of weight `1`) whose linear system has full rank `n + 1`, regardless of whether `x ∈ X3HS`.
-/
theorem x3hsDAG_exists_fullRank_decomp (x : X3HSInstance)
    (hsyn : x3hsSyntaxCheck x = true) (htri : x.triads ≠ []) :
    let hnpos : 0 < x.univSize := Nat.lt_of_lt_of_le (by omega) (x3hs_univSize_ge_three hsyn htri)
    let hval := x3hsDAG_isValid hsyn hnpos
    let G := (x3hsDAG x).toStDAG hval
    let f := (x3hsDAG x).toStFlow hval
    ∃ (P : Fin (x.univSize + 1) → StPath G) (w : Fin (x.univSize + 1) → ℕ),
      IsFlowDecomp G f (x.univSize + 1) P w ∧
      (∀ j : Fin (x.univSize + 1),
        w j = if j.val + 2 ≤ x.univSize then 3
              else if j.val + 1 = x.univSize then 2
              else 1) ∧
      (pathFamilySystem f P).rank = x.univSize + 1 := by
  have hge3 : 3 ≤ x.univSize := x3hs_univSize_ge_three hsyn htri
  have hm_pos : 0 < x.triads.length := List.length_pos_of_ne_nil htri
  intro hnpos hval G f
  set n := x.univSize
  set m := x.triads.length
  have harcs_len : (x3hsDAG x).arcs.length = n + m * (n - 1) :=
    x3hsDAG_arcs_length x (Or.inr hge3)
  let arcAt (j : Fin (n + 1)) (t : ℕ) : ℕ :=
    if t = 0 then
      if j.val < n - 1 then j.val else n - 1
    else
      let i := t - 1
      let base := n + i * (n - 1)
      if j.val < n - 3 then base + 2 + j.val
      else if j.val = n - 3 then base
      else if j.val = n - 2 then base + 1
      else if j.val = n - 1 then base + 1
      else base
  have harcAt_lt : ∀ (j : Fin (n + 1)) (t : ℕ), t < m + 1 →
      arcAt j t < (x3hsDAG x).arcs.length := by
    intro j t ht
    rw [harcs_len]
    dsimp [arcAt]
    split_ifs with h0
    · omega
    · omega
    all_goals
      have hmul : t * (n - 1) ≤ m * (n - 1) := Nat.mul_le_mul_right _ (by omega)
      have hsp : t * (n - 1) = (t - 1) * (n - 1) + (n - 1) := by
        cases t with | zero => contradiction | succ t' => simpa using Nat.succ_mul t' (n - 1)
      omega
  have harcAt_end : ∀ (j : Fin (n + 1)) (t : ℕ) (ht : t < m + 1),
      ((x3hsDAG x).arcs[arcAt j t]'(harcAt_lt j t ht)).1 = (t, t + 1) := by
    intro j t ht
    rcases t with _ | i
    · have hlt : arcAt j 0 < n := by dsimp [arcAt]; split_ifs <;> omega
      rw [x3hsDAG_getElem_layer0 x hlt]
    · have hi : i < m := by omega
      have hr : arcAt j (i + 1) - (n + i * (n - 1)) < n - 1 ∧
          n + i * (n - 1) ≤ arcAt j (i + 1) := by dsimp [arcAt]; split_ifs <;> omega
      have heq : arcAt j (i + 1) =
          n + i * (n - 1) + (arcAt j (i + 1) - (n + i * (n - 1))) := by omega
      have hget := x3hsDAG_getElem_later x hge3 hi hr.1
      have hcongr : (x3hsDAG x).arcs[arcAt j (i + 1)]'(harcAt_lt j (i + 1) ht) =
          (x3hsDAG x).arcs[n + i * (n - 1) + (arcAt j (i + 1) - (n + i * (n - 1)))]'(by
            rw [harcs_len]; have : i + 1 ≤ m := hi; nlinarith) := by congr 1
      rw [hcongr, hget]; split_ifs <;> rfl
  let P : Fin (n + 1) → StPath G := fun j =>
    let L : List (Fin (x3hsDAG x).arcs.length) :=
      List.ofFn fun t : Fin (m + 1) => ⟨arcAt j t.val, harcAt_lt j t.val t.2⟩
    have hne : L ≠ [] := by simp [L]
    ⟨L, hne,
      by
        apply Fin.ext
        rw [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val]
        have h0 : (L.head hne).val = arcAt j 0 := by simp [L, List.head_eq_getElem_zero]
        simp_rw [h0]; exact congrArg Prod.fst (harcAt_end j 0 (by omega)),
      by
        apply Fin.ext
        rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val]
        have hl : (L.getLast hne).val = arcAt j m := by
          rw [List.getLast_eq_getElem]
          have hlenL : L.length = m + 1 := by simp only [L, List.length_ofFn]
          have hget : L[L.length - 1]'(by omega) = L[m]'(by omega) := by congr 1; omega
          rw [hget]
          simp only [L, List.getElem_ofFn]
        simp_rw [hl]
        have he := congrArg Prod.snd (harcAt_end j m (by omega))
        exact he,
      by
        rw [List.isChain_iff_getElem]
        intro t ht
        apply Fin.ext
        rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val]
        have ht2 : t + 1 < m + 1 := by simpa only [L, List.length_ofFn] using ht
        have ht1 : t < m + 1 := by omega
        have hv1 : (L[t]'(by simp only [L, List.length_ofFn]; omega)).val = arcAt j t := by
          simp only [L, List.getElem_ofFn]
        have hv2 : (L[t + 1]'ht).val = arcAt j (t + 1) := by
          simp only [L, List.getElem_ofFn]
        simp_rw [hv1, hv2]
        exact (congrArg Prod.snd (harcAt_end j t ht1)).trans
          (congrArg Prod.fst (harcAt_end j (t + 1) ht2)).symm⟩
  let w : Fin (n + 1) → ℕ := fun j =>
    if j.val + 2 ≤ n then 3 else if j.val + 1 = n then 2 else 1
  have hmem_P : ∀ (a : Fin (x3hsDAG x).arcs.length) (j : Fin (n + 1)),
      a ∈ (P j).arcs ↔ ∃ t : Fin (m + 1), arcAt j t.val = a.val := fun a j => by
    simp only [P, List.mem_ofFn, Fin.ext_iff]
  have hmem_layer0 : ∀ (a : Fin (x3hsDAG x).arcs.length) (ha : a.val < n) (j : Fin (n + 1)),
      a ∈ (P j).arcs ↔ (if j.val < n - 1 then j.val else n - 1) = a.val := by
    intro a ha j; rw [hmem_P]
    constructor
    · rintro ⟨⟨t, ht⟩, h⟩
      rcases t with _ | i
      · simpa [arcAt] using h
      · exfalso; dsimp [arcAt] at h; split_ifs at h <;> omega
    · intro h; exact ⟨⟨0, by omega⟩, by simpa [arcAt] using h⟩
  have hmem_later : ∀ (a : Fin (x3hsDAG x).arcs.length) (i r : ℕ),
      i < m → r < n - 1 → a.val = n + i * (n - 1) + r →
      ∀ j : Fin (n + 1), a ∈ (P j).arcs ↔ arcAt j (i + 1) = n + i * (n - 1) + r := by
    intro a i r hi hr ha j; rw [hmem_P, ha]
    constructor
    · rintro ⟨⟨t, ht⟩, h⟩
      rcases t with _ | i'
      · exfalso; dsimp [arcAt] at h; split_ifs at h <;> omega
      · dsimp only at h
        have hi'_eq : i' = i := by
          have hbd : n + i' * (n - 1) ≤ arcAt j (i' + 1) ∧
              arcAt j (i' + 1) < n + (i' + 1) * (n - 1) := by
            dsimp [arcAt]
            have hsp : (i' + 1) * (n - 1) = i' * (n - 1) + (n - 1) := Nat.succ_mul i' (n - 1)
            split_ifs <;> omega
          by_contra hne
          rcases Nat.lt_or_gt.1 hne with hlt | hgt
          · have hmul : (i' + 1) * (n - 1) ≤ i * (n - 1) := Nat.mul_le_mul_right _ hlt; omega
          · have hmul : (i + 1) * (n - 1) ≤ i' * (n - 1) := Nat.mul_le_mul_right _ hgt
            have hsp : (i + 1) * (n - 1) = i * (n - 1) + (n - 1) := Nat.succ_mul i (n - 1)
            omega
        subst hi'_eq; exact h
    · intro h; exact ⟨⟨i + 1, by omega⟩, h⟩
  refine ⟨P, w, ⟨fun j => by dsimp [w]; split_ifs <;> omega, ?_⟩, fun _ => rfl, ?_⟩
  · intro a
    rw [FlowDAG.toStFlow_val]
    by_cases ha0 : a.val < n
    · rw [x3hsDAG_getElem_layer0 x ha0, ← Finset.sum_filter]
      by_cases hlast : a.val < n - 1
      · let j0 : Fin (n + 1) := ⟨a.val, by omega⟩
        have hf : (Finset.univ.filter fun j : Fin (n + 1) => a ∈ (P j).arcs) = {j0} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            hmem_layer0 a ha0 j]
          constructor
          · intro h; split_ifs at h with hlt
            · exact Fin.ext h
            · omega
          · rintro rfl; simp [j0, hlast]
        rw [hf, Finset.sum_singleton]; dsimp [w, j0]; split_ifs <;> omega
      · let j1 : Fin (n + 1) := ⟨n - 1, by omega⟩
        let j2 : Fin (n + 1) := ⟨n, by omega⟩
        have hj12 : j1 ≠ j2 := fun h => by
          have := congrArg Fin.val h; simp [j1, j2] at this; omega
        have hf : (Finset.univ.filter fun j : Fin (n + 1) => a ∈ (P j).arcs) = {j1, j2} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hmem_layer0 a ha0 j]
          constructor
          · intro h; split_ifs at h with hlt
            · omega
            · by_cases hjn : j.val = n
              · exact Or.inr (Fin.ext hjn)
              · exact Or.inl (Fin.ext (by dsimp [j1]; omega))
          · rintro (rfl | rfl)
            · simp [j1]; omega
            · simp [j2]; split_ifs <;> omega
        rw [hf, Finset.sum_pair hj12]; dsimp [w, j1, j2]; split_ifs <;> omega
    · have hlt_len : a.val < n + m * (n - 1) := harcs_len ▸ a.2
      let d := a.val - n
      let i := d / (n - 1)
      let r := d % (n - 1)
      have hr : r < n - 1 := Nat.mod_lt _ (by omega)
      have hd_eq : a.val = n + i * (n - 1) + r := by
        have hdiv := Nat.div_add_mod d (n - 1)
        have : i * (n - 1) + r = d := by simpa [i, r, Nat.mul_comm] using hdiv
        omega
      have hi : i < m := by
        by_contra hge
        have : m * (n - 1) ≤ i * (n - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have ha_get : ((x3hsDAG x).arcs[a.val]'a.2) =
          if r = 0 then ((i + 1, i + 2), 4)
          else if r = 1 then ((i + 1, i + 2), 5)
          else ((i + 1, i + 2), 3) := by
        have h := x3hsDAG_getElem_later x hge3 hi hr
        have hcongr : (x3hsDAG x).arcs[a.val]'a.2 =
            (x3hsDAG x).arcs[n + i * (n - 1) + r]'(by rw [← hd_eq]; exact a.2) := by
          congr 1
        rw [hcongr]; exact h
      rw [ha_get, ← Finset.sum_filter]
      rcases r with _ | _ | r'
      · simp only [↓reduceIte]
        let j1 : Fin (n + 1) := ⟨n - 3, by omega⟩
        let j2 : Fin (n + 1) := ⟨n, by omega⟩
        have hj12 : j1 ≠ j2 := fun h => by
          have := congrArg Fin.val h; simp [j1, j2] at this; omega
        have hf : (Finset.univ.filter fun j : Fin (n + 1) => a ∈ (P j).arcs) = {j1, j2} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hmem_later a i 0 hi hr hd_eq j]
          simp only [arcAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_zero]
          constructor
          · intro h; split_ifs at h with h1 h2 h3 h4
            · omega
            · exact Or.inl (Fin.ext h2)
            · omega
            · omega
            · exact Or.inr (Fin.ext (by dsimp [j2]; omega))
          · rintro (rfl | rfl)
            · simp [j1]
            · simp [j2]; split_ifs <;> omega
        rw [hf, Finset.sum_pair hj12]; dsimp [w, j1, j2]; split_ifs <;> omega
      · simp only [show (0 + 1 = 0) = False by decide, ↓reduceIte]
        let j1 : Fin (n + 1) := ⟨n - 2, by omega⟩
        let j2 : Fin (n + 1) := ⟨n - 1, by omega⟩
        have hj12 : j1 ≠ j2 := fun h => by
          have := congrArg Fin.val h; simp [j1, j2] at this; omega
        have hf : (Finset.univ.filter fun j : Fin (n + 1) => a ∈ (P j).arcs) = {j1, j2} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hmem_later a i 1 hi hr hd_eq j]
          simp only [arcAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          constructor
          · intro h; split_ifs at h with h1 h2 h3 h4
            · omega
            · omega
            · exact Or.inl (Fin.ext h3)
            · exact Or.inr (Fin.ext h4)
            · omega
          · rintro (rfl | rfl)
            · simp [j1]; split_ifs <;> omega
            · simp [j2]; split_ifs <;> omega
        rw [hf, Finset.sum_pair hj12]; dsimp [w, j1, j2]; split_ifs <;> omega
      · simp only [show (r' + 1 + 1 = 0) = False by simp,
          show (r' + 1 + 1 = 1) = False by simp, ↓reduceIte]
        let j0 : Fin (n + 1) := ⟨r', by omega⟩
        have hf : (Finset.univ.filter fun j : Fin (n + 1) => a ∈ (P j).arcs) = {j0} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            hmem_later a i (r' + 2) hi hr hd_eq j]
          simp only [arcAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          constructor
          · intro h; split_ifs at h with h1 h2 h3 h4
            · exact Fin.ext (by dsimp [j0]; omega)
            · omega
            · omega
            · omega
            · omega
          · rintro rfl; simp [j0]; split_ifs <;> omega
        rw [hf, Finset.sum_singleton]; dsimp [w, j0]; split_ifs <;> omega
  · let S := pathFamilySystem f P
    have htop : S.rowSpace = ⊤ := by
      rw [eq_top_iff]
      have hmem_row : ∀ a : Fin (x3hsDAG x).arcs.length,
          binVec (fun j : Fin (n + 1) => decide (a ∈ (P j).arcs)) ∈ S.rowSpace := fun a =>
        BinSystem.mem_rowSpace_of_mem (mem_pathFamilySystem f P a)
      have he_lt : ∀ (j : Fin (n + 1)), j.val < n - 1 →
          (Pi.single j (1 : ℚ) : Fin (n + 1) → ℚ) ∈ S.rowSpace := by
        intro j hj
        let a : Fin (x3hsDAG x).arcs.length := ⟨j.val, by rw [harcs_len]; omega⟩
        have ha_lt : a.val < n := by dsimp [a]; omega
        have heq : binVec (fun l : Fin (n + 1) => decide (a ∈ (P l).arcs)) =
            Pi.single j (1 : ℚ) := by
          ext l
          simp only [binVec_apply, Pi.single_apply, decide_eq_true_eq, hmem_layer0 a ha_lt l]
          by_cases hlj : l = j
          · subst hlj; simp [a, hj]
          · have hne : (if l.val < n - 1 then l.val else n - 1) ≠ a.val := by
              dsimp [a]; split_ifs <;> intro h
              · exact hlj (Fin.ext h)
              · omega
            simp [hlj, hne]
        exact heq ▸ hmem_row a
      have he_n : (Pi.single ⟨n, by omega⟩ (1 : ℚ) : Fin (n + 1) → ℚ) ∈ S.rowSpace := by
        let a : Fin (x3hsDAG x).arcs.length := ⟨n + 0 * (n - 1) + 0, by
          rw [harcs_len]
          have : 1 * (n - 1) ≤ m * (n - 1) := Nat.mul_le_mul_right _ hm_pos; omega⟩
        have hsum_eq : binVec (fun l : Fin (n + 1) => decide (a ∈ (P l).arcs)) =
            Pi.single ⟨n - 3, by omega⟩ (1 : ℚ) + Pi.single ⟨n, by omega⟩ (1 : ℚ) := by
          ext l
          simp only [binVec_apply, Pi.add_apply, Pi.single_apply, decide_eq_true_eq,
            hmem_later a 0 0 hm_pos (by omega) rfl l, arcAt, Nat.succ_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel, Nat.zero_mul, Nat.add_zero]
          by_cases h1 : l = ⟨n - 3, by omega⟩
          · subst h1; simp [Fin.mk.injEq]; omega
          · by_cases h2 : l = ⟨n, by omega⟩
            · subst h2
              have ha1 : ¬ n < n - 3 := by omega
              have ha2 : n ≠ n - 3 := by omega
              have ha3 : n ≠ n - 2 := by omega
              have ha4 : n ≠ n - 1 := by omega
              simp [h1, ha1, ha2, ha3, ha4]
            · have hne : ¬ (if l.val < n - 3 then n + 2 + l.val
                  else if l.val = n - 3 then n
                  else if l.val = n - 2 then n + 1
                  else if l.val = n - 1 then n + 1
                  else n) = n := by
                have h1' : l.val ≠ n - 3 := fun h => h1 (Fin.ext h)
                have h2' : l.val ≠ n := fun h => h2 (Fin.ext h)
                split_ifs <;> omega
              simp [h1, h2, hne]
        have h := S.rowSpace.sub_mem (hsum_eq ▸ hmem_row a)
          (he_lt ⟨n - 3, by omega⟩ (by dsimp; omega))
        rwa [add_sub_cancel_left] at h
      have he_nm1 : (Pi.single ⟨n - 1, by omega⟩ (1 : ℚ) : Fin (n + 1) → ℚ) ∈ S.rowSpace := by
        let a : Fin (x3hsDAG x).arcs.length := ⟨n - 1, by rw [harcs_len]; omega⟩
        have ha_lt : a.val < n := by dsimp [a]; omega
        have hsum_eq : binVec (fun l : Fin (n + 1) => decide (a ∈ (P l).arcs)) =
            Pi.single ⟨n - 1, by omega⟩ (1 : ℚ) + Pi.single ⟨n, by omega⟩ (1 : ℚ) := by
          ext l
          simp only [binVec_apply, Pi.add_apply, Pi.single_apply, decide_eq_true_eq,
            hmem_layer0 a ha_lt l]
          by_cases h1 : l = ⟨n - 1, by omega⟩
          · subst h1; simp [a, Fin.mk.injEq]; omega
          · by_cases h2 : l = ⟨n, by omega⟩
            · subst h2; simp [a, Fin.mk.injEq]; omega
            · have hlt : l.val < n - 1 := by
                have h1' : l.val ≠ n - 1 := fun h => h1 (Fin.ext h)
                have h2' : l.val ≠ n := fun h => h2 (Fin.ext h)
                omega
              simp [a, h1, h2, hlt, hlt.ne]
        have h := S.rowSpace.sub_mem (hsum_eq ▸ hmem_row a) he_n
        rwa [add_sub_cancel_right] at h
      intro v _
      have hv_eq : v = ∑ j : Fin (n + 1), v j • (Pi.single j (1 : ℚ) : Fin (n + 1) → ℚ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_eq]
      refine S.rowSpace.sum_mem fun j _ => S.rowSpace.smul_mem (v j) ?_
      by_cases hj1 : j.val < n - 1
      · exact he_lt j hj1
      · by_cases hj2 : j.val = n - 1
        · exact (Fin.ext hj2 : j = ⟨n - 1, by omega⟩) ▸ he_nm1
        · exact (Fin.ext (by dsimp; omega) : j = ⟨n, by omega⟩) ▸ he_n
    rw [BinSystem.rank_eq_finrank_rowSpace, htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

end Papers.arxiv_1706_07851
