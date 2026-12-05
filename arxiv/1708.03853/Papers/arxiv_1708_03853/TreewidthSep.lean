module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, I. Vinod Reddy, "The
   Parameterized Complexity of Happy Colorings", arXiv:1708.03853v1,
   https://arxiv.org/abs/1708.03853v1. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_1708_03853.TreewidthCentroid
public import Papers.arxiv_1708_03853.TreewidthSepCore

import Mathlib.Data.Finset.Card
import Papers.arxiv_1708_03853.FPTFramework
import Papers.arxiv_1708_03853.NPCompleteness

/-!
# Soundness and Completeness of `findVertexSep`

Proves soundness (`findVertexSep_sound`) and completeness (`findVertexSep_complete`) of the
unit-capacity split-graph augmenting-path vertex-separator oracle `findVertexSep` via the
split-graph flow conservation cut identity.

## Main results

* `Papers.«arxiv-1708.03853».findVertexSep_sound`:
  every separator returned by `findVertexSep` is deduplicated, of size `≤ k`, and separates
  `A` from `B` in `G[U]`.
* `Papers.«arxiv-1708.03853».findVertexSep_complete`:
  if an `A`-`B` vertex separator of size `≤ k` exists in `G[U]`, `findVertexSep` succeeds.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity

public section

/-! ### 3. Flow invariants, BFS soundness, and cut identity -/

private theorem splitArc_antisymm {G : Graph} {U A B : List ℕ} {x y : ℕ}
    (h : splitArc G U A B x y = true) : splitArc G U A B y x = false := by
  rw [splitArc_eq_ite] at h ⊢
  by_cases hx : x % 2 = 0
  · simp only [hx, decide_true, ↓reduceIte, decide_eq_true_eq] at h
    have hy : y % 2 ≠ 0 := by omega
    have hdiv : y / 2 = x / 2 := by omega
    simp [hy, hdiv]
  · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at h
    have hy : y % 2 = 0 := h.1.1.1.1
    have hne : x ≠ y + 1 := by
      have : x / 2 ≠ y / 2 := h.1.1.1.2
      omega
    simp [hy, hne]

private theorem not_splitArc_into_source {G : Graph} {U A B : List ℕ} {x y : ℕ}
    (hs : isSource U A y = true) : splitArc G U A B x y = false := by
  rw [isSource_eq_and] at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hs
  rw [splitArc_eq_ite]
  by_cases hx : x % 2 = 0
  · simp only [hx, decide_true, ↓reduceIte, decide_eq_false_iff_not]
    omega
  · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hany : (A.any fun a => decide (a = U.getD (y / 2) 0)) = true :=
      List.any_eq_true.mpr (by obtain ⟨a, ha, heq⟩ := hs.2; exact ⟨a, ha, by simp [heq]⟩)
    rw [hany]
    simp

private theorem not_splitArc_out_of_sink {G : Graph} {U A B : List ℕ} {x y : ℕ}
    (ht : isSink U B x = true) : splitArc G U A B x y = false := by
  rw [isSink_eq_and] at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ht
  rw [splitArc_eq_ite]
  have hx : x % 2 ≠ 0 := by omega
  simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hany : (B.any fun b => decide (b = U.getD (x / 2) 0)) = true :=
    List.any_eq_true.mpr (by obtain ⟨b, hb, heq⟩ := ht.2; exact ⟨b, hb, by simp [heq]⟩)
  rw [hany]
  simp

private theorem splitArc_from_source_eq {G : Graph} {U A B : List ℕ} {x y : ℕ}
    (hs : isSource U A x = true) (h : splitArc G U A B x y = true) : y = x + 1 := by
  rw [isSource_eq_and] at hs
  have hx : x % 2 = 0 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hs).1
  rw [splitArc_eq_ite] at h
  simp only [hx, decide_true, ↓reduceIte, decide_eq_true_eq] at h
  exact h

private theorem nodup_splitArcs (G : Graph) (U A B : List ℕ) : (splitArcs G U A B).Nodup := by
  rw [splitArcs_eq_flatMap, List.nodup_flatMap]
  refine ⟨fun x _ => (List.nodup_range.filter _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine List.nodup_range.imp_of_mem ?_
  intro x₁ x₂ _ _ hne
  change List.Disjoint _ _
  rw [List.disjoint_left]
  intro p h1 h2
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
  obtain ⟨_, _, h2'⟩ := List.mem_map.mp h2
  exact hne (Prod.mk.inj h2').1.symm

private theorem mem_splitArcs_iff {G : Graph} {U A B : List ℕ} {e : ℕ × ℕ} :
    e ∈ splitArcs G U A B ↔
      e.1 < 2 * U.length ∧ e.2 < 2 * U.length ∧ splitArc G U A B e.1 e.2 = true := by
  rw [splitArcs_eq_flatMap]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨x, hx, y, ⟨hy, ha⟩, rfl⟩
    exact ⟨hx, hy, ha⟩
  · rintro ⟨hx, hy, ha⟩
    exact ⟨e.1, hx, e.2, ⟨hy, ha⟩, Prod.eta e⟩

private def outdeg (F : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  (F.filter fun e => decide (e.1 = x)).length

private def indeg (F : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  (F.filter fun e => decide (e.2 = x)).length

private def flowVal (U A : List ℕ) (F : List (ℕ × ℕ)) : ℕ :=
  (F.filter fun e => isSource U A e.1).length

private def IsUnitFlow (G : Graph) (U A B : List ℕ) (F : List (ℕ × ℕ)) : Prop :=
  F.Nodup ∧ (∀ e ∈ F, e ∈ splitArcs G U A B) ∧
    ∀ x < 2 * U.length, isSource U A x = false → isSink U B x = false → outdeg F x = indeg F x

private theorem isUnitFlow_nil (G : Graph) (U A B : List ℕ) :
    IsUnitFlow G U A B [] :=
  ⟨List.nodup_nil, fun _ h => absurd h (List.not_mem_nil), fun _ _ _ _ => rfl⟩

private theorem indeg_source_eq_zero {G : Graph} {U A B : List ℕ} {F : List (ℕ × ℕ)}
    (hF : IsUnitFlow G U A B F) {x : ℕ} (hs : isSource U A x = true) :
    indeg F x = 0 := by
  unfold indeg
  apply List.length_eq_zero_iff.mpr
  rw [List.filter_eq_nil_iff]
  intro e he
  simp only [decide_eq_true_eq]
  intro h2
  have ha := (mem_splitArcs_iff.mp (hF.2.1 e he)).2.2
  rw [h2] at ha
  rw [not_splitArc_into_source hs] at ha
  cases ha

private theorem cut_identity {G : Graph} {U A B : List ℕ} {F : List (ℕ × ℕ)}
    (hF : IsUnitFlow G U A B F) (R : Finset ℕ)
    (hR_lt : ∀ x ∈ R, x < 2 * U.length)
    (hR_src : ∀ x < 2 * U.length, isSource U A x = true → x ∈ R)
    (hR_snk : ∀ x ∈ R, isSink U B x = false) :
    flowVal U A F + (F.toFinset.filter fun e => e.1 ∉ R ∧ e.2 ∈ R).card =
      (F.toFinset.filter fun e => e.1 ∈ R ∧ e.2 ∉ R).card := by
  have hout_card : ∀ x, outdeg F x = (F.toFinset.filter fun e => e.1 = x).card := by
    intro x
    unfold outdeg
    rw [← List.toFinset_card_of_nodup (hF.1.filter _)]
    congr 1; ext e; simp
  have hin_card : ∀ x, indeg F x = (F.toFinset.filter fun e => e.2 = x).card := by
    intro x
    unfold indeg
    rw [← List.toFinset_card_of_nodup (hF.1.filter _)]
    congr 1; ext e; simp
  have hsum_out : ∑ x ∈ R, outdeg F x = (F.toFinset.filter fun e => e.1 ∈ R).card := by
    simp_rw [hout_card]
    rw [← Finset.card_biUnion (fun x _ y _ hxy => Finset.disjoint_left.mpr fun e h1 h2 =>
      hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    congr 1; ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨x, hx, he, h1⟩ => ⟨he, h1 ▸ hx⟩, fun ⟨he, h1⟩ => ⟨e.1, h1, he, rfl⟩⟩
  have hsum_in : ∑ x ∈ R, indeg F x = (F.toFinset.filter fun e => e.2 ∈ R).card := by
    simp_rw [hin_card]
    rw [← Finset.card_biUnion (fun x _ y _ hxy => Finset.disjoint_left.mpr fun e h1 h2 =>
      hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    congr 1; ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨x, hx, he, h2⟩ => ⟨he, h2 ▸ hx⟩, fun ⟨he, h2⟩ => ⟨e.2, h2, he, rfl⟩⟩
  have hsplit_out : (F.toFinset.filter fun e => e.1 ∈ R).card =
      (F.toFinset.filter fun e => e.1 ∈ R ∧ e.2 ∈ R).card +
        (F.toFinset.filter fun e => e.1 ∈ R ∧ e.2 ∉ R).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e h1 h2 =>
      (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2)]
    congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hsplit_in : (F.toFinset.filter fun e => e.2 ∈ R).card =
      (F.toFinset.filter fun e => e.1 ∈ R ∧ e.2 ∈ R).card +
        (F.toFinset.filter fun e => e.1 ∉ R ∧ e.2 ∈ R).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e h1 h2 =>
      (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1)]
    congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hfv : ∑ x ∈ R.filter (fun x => isSource U A x = true), outdeg F x = flowVal U A F := by
    simp_rw [hout_card]
    rw [← Finset.card_biUnion (fun x _ y _ hxy => Finset.disjoint_left.mpr fun e h1 h2 =>
      hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    unfold flowVal
    rw [← List.toFinset_card_of_nodup (hF.1.filter _)]
    congr 1; ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxs⟩, he, rfl⟩; exact ⟨he, hxs⟩
    · rintro ⟨he, hxs⟩
      exact ⟨e.1, ⟨hR_src e.1 (mem_splitArcs_iff.mp (hF.2.1 e he)).1 hxs, hxs⟩, he, rfl⟩
  have hdiff : ∑ x ∈ R, outdeg F x = flowVal U A F + ∑ x ∈ R, indeg F x := by
    rw [← Finset.sum_filter_add_sum_filter_not R (fun x => isSource U A x = true),
      ← Finset.sum_filter_add_sum_filter_not R (fun x => isSource U A x = true) (indeg F), hfv]
    have hz : ∑ x ∈ R.filter (fun x => isSource U A x = true), indeg F x = 0 :=
      Finset.sum_eq_zero fun x hx => indeg_source_eq_zero hF (Finset.mem_filter.mp hx).2
    have heq : ∑ x ∈ R.filter (fun x => ¬ isSource U A x = true), outdeg F x =
        ∑ x ∈ R.filter (fun x => ¬ isSource U A x = true), indeg F x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hxR, hns⟩ := Finset.mem_filter.mp hx
      exact hF.2.2 x (hR_lt x hxR) (Bool.eq_false_iff.mpr hns) (hR_snk x hxR)
    omega
  omega

private theorem flowVal_le_of_vertexSep {G : Graph} {U A B Z : List ℕ} {F : List (ℕ × ℕ)}
    (hU : U.Nodup) (hF : IsUnitFlow G U A B F) (hZ : IsVertexSep G U A B Z) :
    flowVal U A F ≤ Z.length := by
  classical
  let reaches : ℕ → Prop := fun w =>
    w ∈ U ∧ w ∉ Z ∧ ∃ a ∈ A, ∃ p : G.toSimpleGraph.Walk a w,
      ∀ z ∈ p.support, z ∈ U ∧ z ∉ Z
  let SideA : Finset ℕ := (Finset.range (2 * U.length)).filter fun x =>
    let u := U.getD (x / 2) 0
    if x % 2 = 0 then u ∈ Z ∨ reaches u else reaches u
  have hSideA_lt : ∀ x ∈ SideA, x < 2 * U.length := fun x hx =>
    Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  have hSideA_src : ∀ x < 2 * U.length, isSource U A x = true → x ∈ SideA := by
    intro x hx hs
    rw [isSource_eq_and] at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hs
    obtain ⟨hmod, a, ha, heq⟩ := hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, ?_⟩
    simp only [hmod, ↓reduceIte]
    by_cases hmemZ : U.getD (x / 2) 0 ∈ Z
    · exact Or.inl hmemZ
    · right
      have huU : U.getD (x / 2) 0 ∈ U := by
        rw [list_getD_eq_getElem _ _ _ (by omega)]; exact List.getElem_mem (by omega)
      refine ⟨huU, hmemZ, U.getD (x / 2) 0, heq ▸ ha, SimpleGraph.Walk.nil, fun z hz => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ ⟨huU, hmemZ⟩
  have hSideA_snk : ∀ x ∈ SideA, isSink U B x = false := by
    intro x hx
    by_contra ht
    have ht' : isSink U B x = true := Bool.eq_true_of_not_eq_false ht
    rw [isSink_eq_and] at ht'
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ht'
    obtain ⟨hmod, b, hb, heq⟩ := ht'
    have hcond := (Finset.mem_filter.mp hx).2
    have hne : x % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hcond
    obtain ⟨_, _, a, ha, p, hp⟩ := hcond
    obtain ⟨w, hw, hwZ⟩ := hZ.2 a (U.getD (x / 2) 0) ha (heq ▸ hb) p (fun z hz => (hp z hz).1)
    exact (hp w hw).2 hwZ
  have hcut := cut_identity hF SideA hSideA_lt hSideA_src hSideA_snk
  set C := F.toFinset.filter fun e => e.1 ∈ SideA ∧ e.2 ∉ SideA
  have hC_le : C.card ≤ Z.length := by
    calc C.card ≤ Z.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun e => U.getD (e.1 / 2) 0) ?_ ?_
          · intro e he
            have hm := Finset.mem_filter.mp he
            have hsp := mem_splitArcs_iff.mp (hF.2.1 e (List.mem_toFinset.mp hm.1))
            have h1 := (Finset.mem_filter.mp hm.2.1).2
            have h2 : ¬ (if e.2 % 2 = 0 then U.getD (e.2 / 2) 0 ∈ Z ∨ reaches (U.getD (e.2 / 2) 0)
                else reaches (U.getD (e.2 / 2) 0)) := fun h =>
              hm.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsp.2.1, h⟩)
            by_cases hmod : e.1 % 2 = 0
            · have he2 : e.2 = e.1 + 1 := by
                rw [splitArc_eq_ite] at hsp; simpa [hmod] using hsp.2.2
              have hmod2 : e.2 % 2 ≠ 0 := by omega
              have hdiv : e.2 / 2 = e.1 / 2 := by omega
              simp only [hmod, ↓reduceIte] at h1
              simp only [hmod2, ↓reduceIte, hdiv] at h2
              exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (h1.resolve_right h2))
            · exfalso
              simp only [hmod, ↓reduceIte] at h1
              rw [splitArc_eq_ite] at hsp
              simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at hsp
              have hmod2 : e.2 % 2 = 0 := hsp.2.2.1.1.1.1
              have hadj : G.toSimpleGraph.Adj (U.getD (e.1 / 2) 0) (U.getD (e.2 / 2) 0) :=
                (G.adjBool_eq_true_iff _ _).mp hsp.2.2.1.1.2
              simp only [hmod2, ↓reduceIte] at h2
              push Not at h2
              obtain ⟨_, _, a, ha, p, hp⟩ := h1
              have hvU : U.getD (e.2 / 2) 0 ∈ U := by
                rw [list_getD_eq_getElem _ _ _ (by omega)]; exact List.getElem_mem (by omega)
              refine h2.2 ⟨hvU, h2.1, a, ha, p.concat hadj, fun z hz => ?_⟩
              rw [SimpleGraph.Walk.support_concat] at hz
              rcases List.mem_append.mp hz with hzp | hzv
              · exact hp z hzp
              · simp only [List.mem_singleton] at hzv
                exact hzv ▸ ⟨hvU, h2.1⟩
          · intro e₁ h₁ e₂ h₂ heq
            have hm1 := Finset.mem_filter.mp h₁
            have hm2 := Finset.mem_filter.mp h₂
            have hsp1 := mem_splitArcs_iff.mp (hF.2.1 e₁ (List.mem_toFinset.mp hm1.1))
            have hsp2 := mem_splitArcs_iff.mp (hF.2.1 e₂ (List.mem_toFinset.mp hm2.1))
            have heven : ∀ e ∈ C, e.1 % 2 = 0 ∧ e.2 = e.1 + 1 := by
              intro e he
              have hm := Finset.mem_filter.mp he
              have hsp := mem_splitArcs_iff.mp (hF.2.1 e (List.mem_toFinset.mp hm.1))
              have h1 := (Finset.mem_filter.mp hm.2.1).2
              have h2 : ¬ (if e.2 % 2 = 0 then
                  U.getD (e.2 / 2) 0 ∈ Z ∨ reaches (U.getD (e.2 / 2) 0)
                  else reaches (U.getD (e.2 / 2) 0)) := fun h =>
                hm.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsp.2.1, h⟩)
              by_cases hmod : e.1 % 2 = 0
              · refine ⟨hmod, ?_⟩
                rw [splitArc_eq_ite] at hsp; simpa [hmod] using hsp.2.2
              · exfalso
                simp only [hmod, ↓reduceIte] at h1
                rw [splitArc_eq_ite] at hsp
                simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                  decide_eq_true_eq] at hsp
                have hmod2 : e.2 % 2 = 0 := hsp.2.2.1.1.1.1
                have hadj := (G.adjBool_eq_true_iff _ _).mp hsp.2.2.1.1.2
                simp only [hmod2, ↓reduceIte] at h2
                push Not at h2
                obtain ⟨_, _, a, ha, p, hp⟩ := h1
                have hvU : U.getD (e.2 / 2) 0 ∈ U := by
                  rw [list_getD_eq_getElem _ _ _ (by omega)]; exact List.getElem_mem (by omega)
                refine h2.2 ⟨hvU, h2.1, a, ha, p.concat hadj, fun z hz => ?_⟩
                rw [SimpleGraph.Walk.support_concat] at hz
                rcases List.mem_append.mp hz with hzp | hzv
                · exact hp z hzp
                · simp only [List.mem_singleton] at hzv; exact hzv ▸ ⟨hvU, h2.1⟩
            obtain ⟨hm1_ev, hm1_e2⟩ := heven e₁ h₁
            obtain ⟨hm2_ev, hm2_e2⟩ := heven e₂ h₂
            have hlt1 : e₁.1 / 2 < U.length := by omega
            have hlt2 : e₂.1 / 2 < U.length := by omega
            dsimp only at heq
            rw [list_getD_eq_getElem _ _ _ hlt1, list_getD_eq_getElem _ _ _ hlt2] at heq
            have hdiveq : e₁.1 / 2 = e₂.1 / 2 := (List.Nodup.getElem_inj_iff hU).mp heq
            exact Prod.ext (by omega) (by omega)
      _ ≤ Z.length := List.toFinset_card_le Z
  omega


private theorem resBfs_closed {G : Graph} {U A B : List ℕ} {F : List (ℕ × ℕ)}
    {x y : ℕ} (hx : x < 2 * U.length) (hy : y < 2 * U.length)
    (hxR : ((resBfs G U A B F).getD x none).isSome = true)
    (hadj : resAdj G U A B F x y = true) :
    ((resBfs G U A B F).getD y none).isSome = true := by
  have hmono : ∀ m n, m ≤ n →
      ∀ z < 2 * U.length,
        (((resBfsStep G U A B F)^[m] (resBfsInit U A)).getD z none).isSome = true →
        (((resBfsStep G U A B F)^[n] (resBfsInit U A)).getD z none).isSome = true := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _ h; exact h
    | @step k _ ihk =>
      intro z hz hmz
      have hk := ihk z hz hmz
      rw [Function.iterate_succ_apply']
      set cur := (resBfsStep G U A B F)^[k] (resBfsInit U A)
      rw [resBfsStep_eq_map]
      rw [list_getD_eq_getElem _ _ _ (by simp [hz])]
      simp only [List.getElem_map, List.getElem_range]
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hk
      rw [hq]; rfl
  let reachFin (k : ℕ) : Finset ℕ := (Finset.range (2 * U.length)).filter fun z =>
    (((resBfsStep G U A B F)^[k] (resBfsInit U A)).getD z none).isSome = true
  have hsub : ∀ k, reachFin k ⊆ reachFin (k + 1) := fun k z hz => by
    obtain ⟨hzr, hzs⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr
      ⟨hzr, hmono k (k + 1) (Nat.le_succ k) z (Finset.mem_range.mp hzr) hzs⟩
  have hfix : ∃ d < 2 * U.length, reachFin d = reachFin (d + 1) := by
    by_contra hall
    push Not at hall
    have hlt : ∀ d ≤ 2 * U.length, d ≤ (reachFin d).card := by
      intro d
      induction d with
      | zero => intro _; exact Nat.zero_le _
      | succ d ihd =>
        intro hle
        have hss : reachFin d ⊂ reachFin (d + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub d, hall d (by omega)⟩
        have := Finset.card_lt_card hss
        have := ihd (by omega)
        omega
    have hbound : (reachFin (2 * U.length)).card ≤ 2 * U.length := by
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have hpos : ∃ s < 2 * U.length, isSource U A s = true := by
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hxR
      have hsrc0 := (resBfs_inv G U A B F (2 * U.length)).2.2
      have hfind : ∀ d, ∀ z < 2 * U.length,
          (((resBfsStep G U A B F)^[d] (resBfsInit U A)).getD z none).isSome = true →
          ∃ s < 2 * U.length, isSource U A s = true := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ihd =>
          intro z hz hzs
          obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hzs
          obtain ⟨hq_lt, h1, h2⟩ := (resBfs_inv G U A B F d).2.2 z hz q hq
          by_cases hqz : q = z
          · exact ⟨z, hz, h1 hqz⟩
          · obtain ⟨d', hd', hqsome, _, _⟩ := h2 hqz
            exact ihd d' hd' q hq_lt hqsome
      exact hfind (2 * U.length) x hx hxR
    obtain ⟨s, hs_lt, hs_src⟩ := hpos
    have hcard0 : 1 ≤ (reachFin 0).card := by
      refine Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_lt, ?_⟩⟩
      have h0 := (resBfs_inv G U A B F 0).2.1 s hs_lt hs_src
      change (((resBfsStep G U A B F)^[0] (resBfsInit U A)).getD s none).isSome = true
      rw [h0]
      rfl
    have hge : ∀ d ≤ 2 * U.length, d + 1 ≤ (reachFin d).card := by
      intro d
      induction d with
      | zero => intro _; exact hcard0
      | succ d ihd =>
        intro hle
        have hss : reachFin d ⊂ reachFin (d + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub d, hall d (by omega)⟩
        have := Finset.card_lt_card hss
        have := ihd (by omega)
        omega
    have := hge (2 * U.length) le_rfl
    omega
  obtain ⟨d, hd_lt, hfix_eq⟩ := hfix
  have hstab : ∀ k, reachFin (d + k) = reachFin d := by
    intro k
    induction k with
    | zero => rfl
    | succ k ihk =>
      ext z
      simp only [reachFin, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨hz, hzs⟩ => ⟨hz, ?_⟩, fun ⟨hz, hzs⟩ =>
        ⟨hz, hmono d (d + k + 1) (by omega) z hz hzs⟩⟩
      rw [show d + (k + 1) = (d + k) + 1 by omega, Function.iterate_succ_apply'] at hzs
      set cur := (resBfsStep G U A B F)^[d + k] (resBfsInit U A)
      rw [resBfsStep_eq_map] at hzs
      rw [list_getD_eq_getElem _ _ _ (by simp [hz])] at hzs
      simp only [List.getElem_map, List.getElem_range] at hzs
      cases hprev : cur.getD z none with
      | some p =>
        have hmem : z ∈ reachFin (d + k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz, by
            change (cur.getD z none).isSome = true; rw [hprev]; rfl⟩
        rw [ihk] at hmem
        exact (Finset.mem_filter.mp hmem).2
      | none =>
        rw [hprev] at hzs
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hzs
        have hmem := List.mem_of_head? hq
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true] at hmem
        have hqd : q ∈ reachFin d := by
          rw [← ihk]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmem.1, hmem.2.1⟩
        have hqd_s := (Finset.mem_filter.mp hqd).2
        have hzd1 : z ∈ reachFin (d + 1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz, ?_⟩
          rw [Function.iterate_succ_apply']
          set curd := (resBfsStep G U A B F)^[d] (resBfsInit U A)
          rw [resBfsStep_eq_map]
          rw [list_getD_eq_getElem _ _ _ (by simp [hz])]
          simp only [List.getElem_map, List.getElem_range]
          cases hpd : curd.getD z none with
          | some _ => rfl
          | none =>
            have hne : ((List.range (2 * U.length)).filter fun w =>
                (curd.getD w none).isSome && resAdj G U A B F w z) ≠ [] :=
              List.ne_nil_of_mem (List.mem_filter.mpr
                ⟨List.mem_range.mpr hmem.1, Bool.and_eq_true _ _ |>.mpr ⟨hqd_s, hmem.2.2⟩⟩)
            cases hflt : ((List.range (2 * U.length)).filter fun w =>
                (curd.getD w none).isSome && resAdj G U A B F w z) with
            | nil => exact absurd hflt hne
            | cons _ _ => rfl
        rw [← hfix_eq] at hzd1
        exact (Finset.mem_filter.mp hzd1).2
  have hxd : x ∈ reachFin d := by
    have hmem : x ∈ reachFin (d + (2 * U.length - d)) := by
      rw [show d + (2 * U.length - d) = 2 * U.length by omega]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hxR⟩
    rwa [hstab] at hmem
  have hyd1 : y ∈ reachFin (d + 1) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy, ?_⟩
    rw [Function.iterate_succ_apply']
    set curd := (resBfsStep G U A B F)^[d] (resBfsInit U A)
    rw [resBfsStep_eq_map]
    rw [list_getD_eq_getElem _ _ _ (by simp [hy])]
    simp only [List.getElem_map, List.getElem_range]
    cases hpy : curd.getD y none with
    | some _ => rfl
    | none =>
      have hne : ((List.range (2 * U.length)).filter fun w =>
          (curd.getD w none).isSome && resAdj G U A B F w y) ≠ [] :=
        List.ne_nil_of_mem (List.mem_filter.mpr
          ⟨List.mem_range.mpr hx,
            Bool.and_eq_true _ _ |>.mpr ⟨(Finset.mem_filter.mp hxd).2, hadj⟩⟩)
      cases hflt : ((List.range (2 * U.length)).filter fun w =>
          (curd.getD w none).isSome && resAdj G U A B F w y) with
      | nil => exact absurd hflt hne
      | cons _ _ => rfl
  exact hmono (d + 1) (2 * U.length) (by omega) y hy (Finset.mem_filter.mp hyd1).2

private theorem extractSep_sound {G : Graph} {U A B : List ℕ} {F : List (ℕ × ℕ)}
    (hF : IsUnitFlow G U A B F)
    (hnoSink : ∀ x < 2 * U.length, isSink U B x = true →
      ((resBfs G U A B F).getD x none).isSome = false) :
    let Z := extractSep U F (resBfs G U A B F)
    Z.Nodup ∧ Z.length ≤ flowVal U A F ∧ IsVertexSep G U A B Z := by
  set par := resBfs G U A B F
  set Z := extractSep U F par
  have hnodup : Z.Nodup := nodup_dedupNat _
  let Reach : Finset ℕ := (Finset.range (2 * U.length)).filter fun x =>
    (par.getD x none).isSome = true
  have hR_lt : ∀ x ∈ Reach, x < 2 * U.length := fun x hx =>
    Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  have hR_src : ∀ x < 2 * U.length, isSource U A x = true → x ∈ Reach := fun x hx hs =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, by
      have h0 : par.getD x none = some x := (resBfs_inv G U A B F (2 * U.length)).2.1 x hx hs
      rw [h0]; rfl⟩
  have hR_snk : ∀ x ∈ Reach, isSink U B x = false := by
    intro x hx
    cases h : isSink U B x with
    | false => rfl
    | true =>
      have hf := hnoSink x (hR_lt x hx) h
      have ht := (Finset.mem_filter.mp hx).2
      rw [hf] at ht; cases ht
  have hcut := cut_identity hF Reach hR_lt hR_src hR_snk
  have hback0 : (F.toFinset.filter fun e => e.1 ∉ Reach ∧ e.2 ∈ Reach).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hcond
    have hsp := mem_splitArcs_iff.mp (hF.2.1 e (List.mem_toFinset.mp he))
    have hadj : resAdj G U A B F e.2 e.1 = true := by
      rw [resAdj_eq_or]
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
        ⟨e, List.mem_toFinset.mp he, by simp⟩))
    have h1 := resBfs_closed hsp.2.1 hsp.1 (Finset.mem_filter.mp hcond.2).2 hadj
    exact hcond.1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsp.1, h1⟩)
  have hcross_card : (F.filter fun e => (par.getD e.1 none).isSome &&
      !(par.getD e.2 none).isSome).length = flowVal U A F := by
    rw [← List.toFinset_card_of_nodup (hF.1.filter _)]
    have hset : (F.filter fun e => (par.getD e.1 none).isSome &&
        !(par.getD e.2 none).isSome).toFinset =
        F.toFinset.filter fun e => e.1 ∈ Reach ∧ e.2 ∉ Reach := by
      ext e
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Reach,
        Finset.mem_range, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨he, h1, h2⟩
        have hsp := mem_splitArcs_iff.mp (hF.2.1 e he)
        exact ⟨he, ⟨hsp.1, h1⟩, fun h => by rw [h2] at h; cases h.2⟩
      · rintro ⟨he, ⟨_, h1⟩, h2⟩
        have hsp := mem_splitArcs_iff.mp (hF.2.1 e he)
        refine ⟨he, h1, ?_⟩
        cases hp2 : (par.getD e.2 none).isSome with
        | false => rfl
        | true => exact absurd ⟨hsp.2.1, hp2⟩ h2
    rw [hset]; omega
  have hlen_le : Z.length ≤ flowVal U A F := by
    calc Z.length ≤ ((F.filter fun e => (par.getD e.1 none).isSome &&
            !(par.getD e.2 none).isSome).map fun e => U.getD (e.1 / 2) 0).length :=
          length_dedupNat_le _
      _ = (F.filter fun e => (par.getD e.1 none).isSome &&
            !(par.getD e.2 none).isSome).length := List.length_map _
      _ = flowVal U A F := hcross_card
  have hZU : ∀ z ∈ Z, z ∈ U := by
    intro z hz
    unfold Z at hz; rw [extractSep_eq_dedup] at hz
    rw [mem_dedupNat, List.mem_map] at hz
    obtain ⟨e, he, rfl⟩ := hz
    have hlt := (mem_splitArcs_iff.mp (hF.2.1 e (List.mem_filter.mp he).1)).1
    rw [list_getD_eq_getElem _ _ _ (by omega)]
    exact List.getElem_mem (by omega)
  refine ⟨hnodup, hlen_le, hZU, ?_⟩
  intro u v huA hvB p hpU
  by_contra hnoZ
  push Not at hnoZ
  have hany_false : ∀ {α : Type} [DecidableEq α] {l : List α} {a : α},
      a ∉ l → (l.any fun x => decide (x = a)) = false := by
    intro α _ l a hna
    rw [List.any_eq_false]
    intro x hx
    simp only [decide_eq_true_eq]
    exact fun h => hna (h ▸ hx)
  have hwalk_reach : ∀ {a b : ℕ} (q : G.toSimpleGraph.Walk a b),
      (∀ w ∈ q.support, w ∈ U ∧ w ∉ Z) →
      (∃ i < U.length, U.getD i 0 = a ∧ (par.getD (2 * i) none).isSome = true) →
      (∃ w ∈ q.support, w ∈ B) →
      ∃ j < U.length, U.getD j 0 ∈ B ∧ (par.getD (2 * j + 1) none).isSome = true := by
    intro a b q
    induction q with
    | nil =>
      intro hqU ⟨i, hi, hUi, hiR⟩ ⟨w, hw, hwB⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw
      refine ⟨i, hi, hUi.symm ▸ hwB, ?_⟩
      by_contra hnot
      have hf : (par.getD (2 * i + 1) none).isSome = false := Bool.eq_false_iff.mpr hnot
      have hsp : splitArc G U A B (2 * i) (2 * i + 1) = true := by rw [splitArc_eq_ite]; simp
      have hinF : (2 * i, 2 * i + 1) ∈ F := by
        by_contra hnotF
        have hres : resAdj G U A B F (2 * i) (2 * i + 1) = true := by
          rw [resAdj_eq_or]
          refine Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true _ _ |>.mpr ⟨hsp, ?_⟩))
          rw [hany_false hnotF]; rfl
        have := resBfs_closed (by omega) (by omega) hiR hres
        rw [hf] at this; cases this
      have haZ : w ∈ Z := by
        unfold Z; rw [extractSep_eq_dedup]
        rw [mem_dedupNat, List.mem_map]
        refine ⟨(2 * i, 2 * i + 1), List.mem_filter.mpr ⟨hinF, by
          dsimp only; rw [hiR, hf]; rfl⟩, ?_⟩
        simpa [show 2 * i / 2 = i by omega] using hUi
      exact (hqU w (SimpleGraph.Walk.start_mem_support _)).2 haZ
    | @cons x y z hadj rest ih =>
      intro hqU ⟨i, hi, hUi, hiR⟩ hB_ex
      have hi1R : (par.getD (2 * i + 1) none).isSome = true := by
        by_contra hnot
        have hf : (par.getD (2 * i + 1) none).isSome = false := Bool.eq_false_iff.mpr hnot
        have hsp : splitArc G U A B (2 * i) (2 * i + 1) = true := by rw [splitArc_eq_ite]; simp
        have hinF : (2 * i, 2 * i + 1) ∈ F := by
          by_contra hnotF
          have hres : resAdj G U A B F (2 * i) (2 * i + 1) = true := by
            rw [resAdj_eq_or]
            refine Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true _ _ |>.mpr ⟨hsp, ?_⟩))
            rw [hany_false hnotF]; rfl
          have := resBfs_closed (by omega) (by omega) hiR hres
          rw [hf] at this; cases this
        have hxZ : x ∈ Z := by
          unfold Z; rw [extractSep_eq_dedup]
          rw [mem_dedupNat, List.mem_map]
          refine ⟨(2 * i, 2 * i + 1), List.mem_filter.mpr ⟨hinF, by
            dsimp only; rw [hiR, hf]; rfl⟩, ?_⟩
          simpa [show 2 * i / 2 = i by omega] using hUi
        exact (hqU x (SimpleGraph.Walk.start_mem_support _)).2 hxZ
      by_cases hxB : x ∈ B
      · exact ⟨i, hi, hUi.symm ▸ hxB, hi1R⟩
      · have hyU : y ∈ U :=
          (hqU y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))).1
        obtain ⟨j, hj, hUj⟩ := List.mem_iff_getElem.mp hyU
        have hUj' : U.getD j 0 = y := by rw [list_getD_eq_getElem _ _ _ hj, hUj]
        have hne_ij : i ≠ j := fun heq => hadj.ne (hUi.symm.trans (by rw [heq, hUj']))
        have hy_start : (par.getD (2 * j) none).isSome = true := by
          by_cases hyA : y ∈ A
          · have hs : isSource U A (2 * j) = true := by
              rw [isSource_eq_and]
              simp only [Nat.mul_mod_right, decide_true, Bool.true_and, List.any_eq_true,
                decide_eq_true_eq]
              exact ⟨y, hyA, by simpa [show 2 * j / 2 = j by omega] using hUj'.symm⟩
            have h0 : par.getD (2 * j) none = some (2 * j) :=
              (resBfs_inv G U A B F (2 * U.length)).2.1 (2 * j) (by omega) hs
            rw [h0]; rfl
          · have hsp : splitArc G U A B (2 * i + 1) (2 * j) = true := by
              rw [splitArc_eq_ite]
              have hmod1 : (2 * i + 1) % 2 ≠ 0 := by omega
              have hdiv1 : (2 * i + 1) / 2 = i := by omega
              have hdiv2 : (2 * j) / 2 = j := by omega
              simp only [hmod1, decide_false, Bool.false_eq_true, ↓reduceIte, hdiv1, hdiv2,
                Nat.mul_mod_right, decide_true, Bool.true_and, Bool.and_eq_true,
                Bool.not_eq_true', decide_eq_true_eq, hUi, hUj']
              exact ⟨⟨⟨hne_ij, (G.adjBool_eq_true_iff _ _).mpr hadj⟩, hany_false hxB⟩,
                hany_false hyA⟩
            by_contra hnot
            have hf : (par.getD (2 * j) none).isSome = false := Bool.eq_false_iff.mpr hnot
            have hinF : (2 * i + 1, 2 * j) ∈ F := by
              by_contra hnotF
              have hres : resAdj G U A B F (2 * i + 1) (2 * j) = true := by
                rw [resAdj_eq_or]
                refine Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true _ _ |>.mpr ⟨hsp, ?_⟩))
                rw [hany_false hnotF]; rfl
              have := resBfs_closed (by omega) (by omega) hi1R hres
              rw [hf] at this; cases this
            have hxZ : x ∈ Z := by
              unfold Z; rw [extractSep_eq_dedup]
              rw [mem_dedupNat, List.mem_map]
              refine ⟨(2 * i + 1, 2 * j), List.mem_filter.mpr ⟨hinF, by
                dsimp only; rw [hi1R, hf]; rfl⟩, ?_⟩
              simpa [show (2 * i + 1) / 2 = i by omega] using hUi
            exact (hqU x (SimpleGraph.Walk.start_mem_support _)).2 hxZ
        have hB_rest : ∃ w ∈ rest.support, w ∈ B := by
          obtain ⟨w, hw, hwB⟩ := hB_ex
          rcases List.mem_cons.mp hw with rfl | hwr
          · exact absurd hwB hxB
          · exact ⟨w, hwr, hwB⟩
        exact ih (fun w hw => hqU w (List.mem_cons_of_mem _ hw)) ⟨j, hj, hUj', hy_start⟩ hB_rest
  obtain ⟨i₀, hi₀, hUi₀⟩ := List.mem_iff_getElem.mp (hpU u (SimpleGraph.Walk.start_mem_support _))
  have hUi₀' : U.getD i₀ 0 = u := by rw [list_getD_eq_getElem _ _ _ hi₀, hUi₀]
  have hs₀ : isSource U A (2 * i₀) = true := by
    rw [isSource_eq_and]
    simp only [Nat.mul_mod_right, decide_true, Bool.true_and, List.any_eq_true, decide_eq_true_eq]
    exact ⟨u, huA, by simpa [show 2 * i₀ / 2 = i₀ by omega] using hUi₀'.symm⟩
  have hi₀R : (par.getD (2 * i₀) none).isSome = true := by
    have h0 : par.getD (2 * i₀) none = some (2 * i₀) :=
      (resBfs_inv G U A B F (2 * U.length)).2.1 (2 * i₀) (by omega) hs₀
    rw [h0]; rfl
  obtain ⟨j, hj, hjB, hjR⟩ := hwalk_reach p (fun w hw => ⟨hpU w hw, hnoZ w hw⟩)
    ⟨i₀, hi₀, hUi₀', hi₀R⟩ ⟨v, SimpleGraph.Walk.end_mem_support p, hvB⟩
  have hsnk : isSink U B (2 * j + 1) = true := by
    rw [isSink_eq_and]
    have hmod : (2 * j + 1) % 2 = 1 := by omega
    have hdiv : (2 * j + 1) / 2 = j := by omega
    simp only [hmod, decide_true, Bool.true_and, hdiv, List.any_eq_true, decide_eq_true_eq]
    exact ⟨U.getD j 0, hjB, rfl⟩
  have hf := hnoSink (2 * j + 1) (by omega) hsnk
  rw [hf] at hjR; cases hjR

private theorem augmentFlow_spec {G : Graph} {U A B : List ℕ} {F : List (ℕ × ℕ)} {t : ℕ}
    (hF : IsUnitFlow G U A B F)
    (ht_lt : t < 2 * U.length) (ht_snk : isSink U B t = true)
    (ht_reach : ((resBfs G U A B F).getD t none).isSome = true) :
    let edges := tracePath (resBfs G U A B F) (2 * U.length) t
    let F' := augmentFlow G U A B F edges
    IsUnitFlow G U A B F' ∧ flowVal U A F' = flowVal U A F + 1 := by
  set par := resBfs G U A B F
  set N := 2 * U.length
  -- Track depth timestamp `depthOf x` = smallest `d ≤ N` where `x` is reached in `resBfsStep^[d]`
  have hdepth_step : ∀ x < N, ∀ p, par.getD x none = some p → p ≠ x →
      p < N ∧ resAdj G U A B F p x = true ∧
      ∃ d < N, (((resBfsStep G U A B F)^[d] (resBfsInit U A)).getD p none).isSome = true ∧
        ∀ d' ≤ d, (((resBfsStep G U A B F)^[d'] (resBfsInit U A)).getD x none).isSome = false := by
    intro x hx p hp hne
    obtain ⟨hp_lt, _, h2⟩ := (resBfs_inv G U A B F N).2.2 x hx p hp
    obtain ⟨d, hd, hps, hadj, hxn⟩ := h2 hne
    exact ⟨hp_lt, hadj, d, hd, hps, hxn⟩
  have htrace_inv : ∀ k, ∀ d ≤ N, ∀ x < N,
      (((resBfsStep G U A B F)^[d] (resBfsInit U A)).getD x none).isSome = true →
      d ≤ k →
      ∃ s < N, isSource U A s = true ∧
        ((traceStep par)^[k] (x, [])).1 = s ∧
        let es := ((traceStep par)^[k] (x, [])).2
        es.Nodup ∧
        (∀ e ∈ es, e.1 < N ∧ e.2 < N ∧ resAdj G U A B F e.1 e.2 = true) ∧
        (∀ e ∈ es, (e.2, e.1) ∉ es) ∧
        (∀ z < N,
          (es.filter fun e => decide (e.1 = z)).length + (if z = x then 1 else 0) =
            (es.filter fun e => decide (e.2 = z)).length + (if z = s then 1 else 0)) ∧
        (∀ e ∈ es, isSource U A e.1 = true ↔ e.1 = s) ∧
        (∀ e ∈ es, isSource U A e.2 = false) := by
    intro k
    induction k with
    | zero =>
      intro d _ x hx hxd hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      simp only [Function.iterate_zero, id_eq] at hxd ⊢
      have hsrc_x : isSource U A x = true := by
        rw [resBfsInit_eq_map] at hxd
        rw [list_getD_eq_getElem _ _ _
          (by simp only [List.length_map, List.length_range]; exact hx)] at hxd
        simp only [List.getElem_map, List.getElem_range] at hxd
        cases hs : isSource U A x with
        | true => rfl
        | false => simp [hs] at hxd
      refine ⟨x, hx, hsrc_x, rfl, List.nodup_nil,
        fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil),
        fun z _ => by simp, fun _ h => absurd h (List.not_mem_nil),
        fun _ h => absurd h (List.not_mem_nil)⟩
    | succ k ih =>
      intro d hdN x hx hxd hdk
      have hmono : ∀ m n, m ≤ n →
          ∀ z < N,
            (((resBfsStep G U A B F)^[m] (resBfsInit U A)).getD z none).isSome = true →
            (((resBfsStep G U A B F)^[n] (resBfsInit U A)).getD z none).isSome = true := by
        intro m n hmn
        induction hmn with
        | refl => intro _ _ h; exact h
        | @step j _ ihj =>
          intro z hz hmz
          have hj := ihj z hz hmz
          rw [Function.iterate_succ_apply']
          set cur := (resBfsStep G U A B F)^[j] (resBfsInit U A)
          rw [resBfsStep_eq_map]
          rw [list_getD_eq_getElem _ _ _
            (by simp only [List.length_map, List.length_range]; exact hz)]
          simp only [List.getElem_map, List.getElem_range]
          obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hj
          rw [hq]; rfl
      have hxN : (par.getD x none).isSome = true := hmono d N hdN x hx hxd
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hxN
      by_cases hpx : p = x
      · subst p
        have hsrc_x : isSource U A x = true :=
          ((resBfs_inv G U A B F N).2.2 x hx x hp).2.1 rfl
        have hstep_fix : traceStep par (x, []) = (x, []) := by
          rw [traceStep_eq_ite]; dsimp only; rw [hp]; simp
        rw [Function.iterate_succ_apply, hstep_fix]
        exact ih 0 (Nat.zero_le _) x hx (by
          simp only [Function.iterate_zero, id_eq]
          rw [resBfsInit_eq_map]
          rw [list_getD_eq_getElem _ _ _
            (by simp only [List.length_map, List.length_range]; exact hx)]
          simp [hsrc_x]) (Nat.zero_le _)
      · obtain ⟨hp_lt, hadj, d', hd'_lt, hpd', hxn⟩ := hdepth_step x hx p hp hpx
        have hd'_le : d' ≤ k := by
          by_contra hgt
          have : d ≤ d' := by omega
          have := hxn d this
          rw [hxd] at this; cases this
        have hstep_px : traceStep par (x, []) = (p, [(p, x)]) := by
          rw [traceStep_eq_ite]; dsimp only; rw [hp]; simp [hpx]
        -- Relate `(traceStep par)^[k] (p, [(p, x)])` to `(traceStep par)^[k] (p, [])`.
        have happ1 : ∀ st L,
            traceStep par (st.1, st.2 ++ L) =
              ((traceStep par st).1, (traceStep par st).2 ++ L) := by
          intro st L
          simp only [traceStep_eq_ite]
          split_ifs <;> rfl
        have happ : ∀ m st L,
            ((traceStep par)^[m] (st.1, st.2 ++ L)).1 = ((traceStep par)^[m] st).1 ∧
            ((traceStep par)^[m] (st.1, st.2 ++ L)).2 = ((traceStep par)^[m] st).2 ++ L := by
          intro m
          induction m with
          | zero => intro st L; exact ⟨rfl, rfl⟩
          | succ m ihm =>
            intro st L
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply, happ1]
            exact ihm (traceStep par st) L
        obtain ⟨s, hs_lt, hs_src, hcur, hnodup, he_ok, hnorev, hbal, hsrc_e, hnosrc2⟩ :=
          ih d' (by omega) p hp_lt hpd' hd'_le
        have hshift := happ k (p, []) [(p, x)]
        simp only [List.nil_append] at hshift
        rw [Function.iterate_succ_apply, hstep_px, hshift.1, hshift.2]
        set es₀ := ((traceStep par)^[k] (p, [])).2
        have hreach_es₀ : ∀ z < N,
            (∃ e ∈ es₀, e.1 = z ∨ e.2 = z) →
            (((resBfsStep G U A B F)^[d'] (resBfsInit U A)).getD z none).isSome = true := by
          have hvis : ∀ m, ∀ d₁ ≤ d', ∀ q < N,
              (((resBfsStep G U A B F)^[d₁] (resBfsInit U A)).getD q none).isSome = true →
              ∀ e ∈ ((traceStep par)^[m] (q, [])).2,
                (((resBfsStep G U A B F)^[d'] (resBfsInit U A)).getD e.1 none).isSome = true ∧
                (((resBfsStep G U A B F)^[d'] (resBfsInit U A)).getD e.2 none).isSome = true := by
            intro m
            induction m with
            | zero => intro _ _ _ _ _ _ h; cases h
            | succ m ihm =>
              intro d₁ hd₁ q hq hqd₁ e he
              have hqN : (par.getD q none).isSome = true := hmono d₁ N (by omega) q hq hqd₁
              obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hqN
              by_cases hrq : r = q
              · rw [Function.iterate_succ_apply] at he
                have hfix : traceStep par (q, []) = (q, []) := by
                  rw [traceStep_eq_ite]; dsimp only; rw [hr]; simp [hrq]
                rw [hfix] at he
                exact ihm d₁ hd₁ q hq hqd₁ e he
              · obtain ⟨hr_lt, _, d₂, hd₂_lt, hrd₂, hqn⟩ := hdepth_step q hq r hr hrq
                have hd₂_le : d₂ < d₁ := by
                  by_contra hge
                  have := hqn d₁ (by omega)
                  rw [hqd₁] at this; cases this
                rw [Function.iterate_succ_apply] at he
                have hst : traceStep par (q, []) = (r, [(r, q)]) := by
                  rw [traceStep_eq_ite]; dsimp only; rw [hr]; simp [hrq]
                have hsh := happ m (r, []) [(r, q)]
                simp only [List.nil_append] at hsh
                rw [hst, hsh.2] at he
                rcases List.mem_append.mp he with he' | he1
                · exact ihm d₂ (by omega) r hr_lt hrd₂ e he'
                · simp only [List.mem_singleton] at he1
                  subst he1
                  exact ⟨hmono d₂ d' (by omega) r hr_lt hrd₂, hmono d₁ d' hd₁ q hq hqd₁⟩
          intro z _ ⟨e, he, hze⟩
          have hpair := hvis k d' le_rfl p hp_lt hpd' e he
          rcases hze with rfl | rfl
          · exact hpair.1
          · exact hpair.2
        have hx_not_in_es₀ : ∀ e ∈ es₀, e.1 ≠ x ∧ e.2 ≠ x := by
          intro e he
          have he_ok' := he_ok e he
          refine ⟨fun h1 => ?_, fun h2 => ?_⟩
          · have hxr := hreach_es₀ x hx ⟨e, he, Or.inl h1⟩
            have hxf := hxn d' le_rfl
            rw [hxf] at hxr; cases hxr
          · have hxr := hreach_es₀ x hx ⟨e, he, Or.inr h2⟩
            have hxf := hxn d' le_rfl
            rw [hxf] at hxr; cases hxr
        have hpx_not : (p, x) ∉ es₀ := fun h => (hx_not_in_es₀ (p, x) h).2 rfl
        have hxp_not : (x, p) ∉ es₀ := fun h => (hx_not_in_es₀ (x, p) h).1 rfl
        have hx_not_src : isSource U A x = false := by
          cases hs : isSource U A x with
          | false => rfl
          | true =>
            have h0 := (resBfs_inv G U A B F 0).2.1 x hx hs
            have hxf := hxn 0 (Nat.zero_le _)
            change (((resBfsStep G U A B F)^[0] (resBfsInit U A)).getD x none).isSome = false
              at hxf
            rw [h0] at hxf
            cases hxf
        refine ⟨s, hs_lt, hs_src, hcur, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          exact ⟨hnodup, List.nodup_singleton _, fun e he e' he' => by
            simp only [List.mem_singleton] at he'; subst he'; exact fun h => hpx_not (h ▸ he)⟩
        · intro e he
          rcases List.mem_append.mp he with he₀ | he1
          · exact he_ok e he₀
          · simp only [List.mem_singleton] at he1; subst he1; exact ⟨hp_lt, hx, hadj⟩
        · intro e he hrev
          rcases List.mem_append.mp he with he₀ | he1
          · rcases List.mem_append.mp hrev with hr₀ | hr1
            · exact hnorev e he₀ hr₀
            · simp only [List.mem_singleton] at hr1
              have : e = (x, p) := Prod.ext (Prod.mk.inj hr1).2 (Prod.mk.inj hr1).1
              exact hxp_not (this ▸ he₀)
          · simp only [List.mem_singleton] at he1; subst he1
            rcases List.mem_append.mp hrev with hr₀ | hr1
            · exact hxp_not hr₀
            · simp only [List.mem_singleton] at hr1
              exact hpx (Prod.mk.inj hr1).1.symm
        · intro z hz
          have hb := hbal z hz
          have hf1 : ([(p, x)].filter fun e => decide (e.1 = z)).length =
              if z = p then 1 else 0 := by
            by_cases h : z = p <;> simp [h, eq_comm]
          have hf2 : ([(p, x)].filter fun e => decide (e.2 = z)).length =
              if z = x then 1 else 0 := by
            by_cases h : z = x <;> simp [h, eq_comm]
          rw [List.filter_append, List.length_append, List.filter_append, List.length_append,
            hf1, hf2]
          omega
        · intro e he
          rcases List.mem_append.mp he with he₀ | he1
          · exact hsrc_e e he₀
          · simp only [List.mem_singleton] at he1; subst he1
            dsimp only
            constructor
            · intro hps
              have hparp : par.getD p none = some p := (resBfs_inv G U A B F N).2.1 p hp_lt hps
              have hfix_p : ∀ m, ((traceStep par)^[m] (p, [])).1 = p := by
                intro m
                induction m with
                | zero => rfl
                | succ m ihm =>
                  rw [Function.iterate_succ_apply]
                  have : traceStep par (p, []) = (p, []) := by
                    rw [traceStep_eq_ite]; dsimp only; rw [hparp]; simp
                  rw [this]; exact ihm
              exact (hfix_p k).symm.trans hcur
            · rintro rfl; exact hs_src
        · intro e he
          rcases List.mem_append.mp he with he₀ | he1
          · exact hnosrc2 e he₀
          · simp only [List.mem_singleton] at he1; subst he1; exact hx_not_src
  obtain ⟨s, hs_lt, hs_src, _, he_nodup, he_ok, hnorev, hbal, hsrc_e, hnosrc2⟩ :=
    htrace_inv N N le_rfl t ht_lt ht_reach le_rfl
  set edges := tracePath par N t
  change edges.Nodup at he_nodup
  change ∀ z < N,
    (edges.filter fun e => decide (e.1 = z)).length + (if z = t then 1 else 0) =
      (edges.filter fun e => decide (e.2 = z)).length + (if z = s then 1 else 0) at hbal
  set F' := augmentFlow G U A B F edges
  have hmem_F' : ∀ e, e ∈ F' ↔
      (e ∈ F ∧ (e.2, e.1) ∉ edges) ∨ (e ∈ splitArcs G U A B ∧ e ∉ F ∧ e ∈ edges) := by
    intro e
    unfold F'; rw [augmentFlow_eq_filter]
    rw [List.mem_filter]
    by_cases heF : e ∈ F
    · have hsp : e ∈ splitArcs G U A B := hF.2.1 e heF
      have hanyF : (F.any fun f => decide (f = e)) = true :=
        List.any_eq_true.mpr ⟨e, heF, by simp⟩
      simp only [hsp, true_and, hanyF, ↓reduceIte, Bool.not_eq_true', List.any_eq_false,
        decide_eq_true_eq, heF, not_true_eq_false, false_and, or_false]
      exact ⟨fun h hm => h (e.2, e.1) hm rfl, fun h p hp hpe => h (hpe ▸ hp)⟩
    · have hanyF : (F.any fun f => decide (f = e)) = false := by
        cases h : F.any fun f => decide (f = e) with
        | false => rfl
        | true =>
          obtain ⟨f, hf, hfe⟩ := List.any_eq_true.mp h
          exact absurd ((of_decide_eq_true hfe) ▸ hf) heF
      simp only [hanyF, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, decide_eq_true_eq,
        heF, false_and, false_or, not_false_eq_true, true_and]
      exact ⟨fun ⟨hsp, p, hp, hpe⟩ => ⟨hsp, hpe ▸ hp⟩, fun ⟨hsp, hp⟩ => ⟨hsp, e, hp, rfl⟩⟩
  have hF'_nodup : F'.Nodup := (nodup_splitArcs G U A B).filter _
  have hF'_sub : ∀ e ∈ F', e ∈ splitArcs G U A B := fun e he => (List.mem_filter.mp he).1
  -- Partition `edges` into forward arcs `E_fwd` (`splitArcs \ F`) and backward arcs `E_bwd`.
  have hedges_split : ∀ e ∈ edges,
      (e ∈ splitArcs G U A B ∧ e ∉ F) ∨ (e.2, e.1) ∈ F := by
    intro e he
    obtain ⟨h1, h2, hres⟩ := he_ok e he
    rw [resAdj_eq_or] at hres
    rcases Bool.or_eq_true_iff.mp hres with hf | hb
    · obtain ⟨hsp, hnf⟩ := Bool.and_eq_true _ _ |>.mp hf
      left
      refine ⟨mem_splitArcs_iff.mpr ⟨h1, h2, hsp⟩, fun hin => ?_⟩
      have : (F.any fun f => decide (f = e)) = true := List.any_eq_true.mpr ⟨e, hin, by simp⟩
      simp [this] at hnf
    · right
      obtain ⟨f, hf, hfe⟩ := List.any_eq_true.mp hb
      exact (of_decide_eq_true hfe) ▸ hf
  have hdisj_fb : ∀ e ∈ edges, ¬ ((e ∈ splitArcs G U A B ∧ e ∉ F) ∧ (e.2, e.1) ∈ F) := by
    intro e _ ⟨⟨hsp, _⟩, hrev⟩
    have ha1 := (mem_splitArcs_iff.mp hsp).2.2
    have ha2 := (mem_splitArcs_iff.mp (hF.2.1 _ hrev)).2.2
    rw [splitArc_antisymm ha1] at ha2
    cases ha2
  -- Node-wise degree change: for every `z < N`,
  -- `outdeg F' z + (E_bwd entering z) = outdeg F z + (E_fwd leaving z)`
  -- `indeg F' z + (E_bwd leaving z) = indeg F z + (E_fwd entering z)`
  have hdeg_change : ∀ z < N,
      outdeg F' z + (if z = t then 1 else 0) + indeg F z =
        outdeg F z + indeg F' z + (if z = s then 1 else 0) := by
    intro z hz
    set Ef := edges.filter fun e => decide (e ∈ splitArcs G U A B)
    set Eb := edges.filter fun e => !decide (e ∈ splitArcs G U A B)
    have hEf_nodup : Ef.Nodup := he_nodup.filter _
    have hEb_nodup : Eb.Nodup := he_nodup.filter _
    have hEf_iff : ∀ e, e ∈ Ef ↔ e ∈ edges ∧ e ∈ splitArcs G U A B ∧ e ∉ F := by
      intro e
      simp only [Ef, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨he, hsp⟩
        refine ⟨he, hsp, fun hin => ?_⟩
        rcases hedges_split e he with ⟨_, hnf⟩ | hrev
        · exact hnf hin
        · have ha1 := (mem_splitArcs_iff.mp hsp).2.2
          have ha2 := (mem_splitArcs_iff.mp (hF.2.1 _ hrev)).2.2
          rw [splitArc_antisymm ha1] at ha2; cases ha2
      · rintro ⟨he, hsp, _⟩; exact ⟨he, hsp⟩
    have hEb_iff : ∀ e, e ∈ Eb ↔ e ∈ edges ∧ (e.2, e.1) ∈ F := by
      intro e
      simp only [Eb, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro ⟨he, hns⟩
        exact ⟨he, (hedges_split e he).resolve_left (fun h => hns h.1)⟩
      · rintro ⟨he, hrev⟩
        refine ⟨he, fun hsp => ?_⟩
        have ha1 := (mem_splitArcs_iff.mp hsp).2.2
        have ha2 := (mem_splitArcs_iff.mp (hF.2.1 _ hrev)).2.2
        rw [splitArc_antisymm ha1] at ha2; cases ha2
    have hout_eq : outdeg F' z + (Eb.filter fun e => decide (e.2 = z)).length =
        outdeg F z + (Ef.filter fun e => decide (e.1 = z)).length := by
      unfold outdeg
      rw [← List.toFinset_card_of_nodup (hF'_nodup.filter _),
        ← List.toFinset_card_of_nodup (hEb_nodup.filter _),
        ← List.toFinset_card_of_nodup (hF.1.filter _),
        ← List.toFinset_card_of_nodup (hEf_nodup.filter _)]
      -- Map `Eb` by swapping coordinates `(x, y) ↦ (y, x)`!
      let EbSwap := ((Eb.filter fun e => decide (e.2 = z)).toFinset).image fun e => (e.2, e.1)
      have hEb_card : EbSwap.card = (Eb.filter fun e => decide (e.2 = z)).toFinset.card :=
        Finset.card_image_of_injective _ fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      rw [← hEb_card, ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
      · congr 1; ext e
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
          EbSwap, Finset.mem_image, hmem_F', hEf_iff, hEb_iff]
        constructor
        · rintro (⟨h1 | h2, hz1⟩ | ⟨⟨a, b⟩, ⟨⟨hab, hbaF⟩, hbz⟩, hswap⟩)
          · exact Or.inl ⟨h1.1, hz1⟩
          · exact Or.inr ⟨⟨h2.2.2, h2.1, h2.2.1⟩, hz1⟩
          · cases hswap; exact Or.inl ⟨hbaF, hbz⟩
        · rintro (⟨heF, hz1⟩ | ⟨⟨heE, hsp, hnf⟩, hz1⟩)
          · by_cases hrev : (e.2, e.1) ∈ edges
            · right; exact ⟨(e.2, e.1), ⟨⟨hrev, by simpa using heF⟩, hz1⟩, rfl⟩
            · left; exact ⟨Or.inl ⟨heF, hrev⟩, hz1⟩
          · left; exact ⟨Or.inr ⟨hsp, hnf, heE⟩, hz1⟩
      · rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [List.mem_toFinset, List.mem_filter, hEf_iff] at h1 h2
        exact h2.1.2.2 h1.1
      · rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [List.mem_toFinset, List.mem_filter, EbSwap, Finset.mem_image, hmem_F',
          hEb_iff] at h1 h2
        obtain ⟨⟨a, b⟩, ⟨⟨hab, hbaF⟩, _⟩, hswap⟩ := h2
        cases hswap
        rcases h1.1 with ⟨_, hno⟩ | ⟨_, hnf, _⟩
        · exact hno hab
        · exact hnf hbaF
    have hin_eq : indeg F' z + (Eb.filter fun e => decide (e.1 = z)).length =
        indeg F z + (Ef.filter fun e => decide (e.2 = z)).length := by
      unfold indeg
      rw [← List.toFinset_card_of_nodup (hF'_nodup.filter _),
        ← List.toFinset_card_of_nodup (hEb_nodup.filter _),
        ← List.toFinset_card_of_nodup (hF.1.filter _),
        ← List.toFinset_card_of_nodup (hEf_nodup.filter _)]
      let EbSwap := ((Eb.filter fun e => decide (e.1 = z)).toFinset).image fun e => (e.2, e.1)
      have hEb_card : EbSwap.card = (Eb.filter fun e => decide (e.1 = z)).toFinset.card :=
        Finset.card_image_of_injective _ fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      rw [← hEb_card, ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
      · congr 1; ext e
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
          EbSwap, Finset.mem_image, hmem_F', hEf_iff, hEb_iff]
        constructor
        · rintro (⟨h1 | h2, hz2⟩ | ⟨⟨a, b⟩, ⟨⟨hab, hbaF⟩, haz⟩, hswap⟩)
          · exact Or.inl ⟨h1.1, hz2⟩
          · exact Or.inr ⟨⟨h2.2.2, h2.1, h2.2.1⟩, hz2⟩
          · cases hswap; exact Or.inl ⟨hbaF, haz⟩
        · rintro (⟨heF, hz2⟩ | ⟨⟨heE, hsp, hnf⟩, hz2⟩)
          · by_cases hrev : (e.2, e.1) ∈ edges
            · right; exact ⟨(e.2, e.1), ⟨⟨hrev, by simpa using heF⟩, hz2⟩, rfl⟩
            · left; exact ⟨Or.inl ⟨heF, hrev⟩, hz2⟩
          · left; exact ⟨Or.inr ⟨hsp, hnf, heE⟩, hz2⟩
      · rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [List.mem_toFinset, List.mem_filter, hEf_iff] at h1 h2
        exact h2.1.2.2 h1.1
      · rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [List.mem_toFinset, List.mem_filter, EbSwap, Finset.mem_image, hmem_F',
          hEb_iff] at h1 h2
        obtain ⟨⟨a, b⟩, ⟨⟨hab, hbaF⟩, _⟩, hswap⟩ := h2
        cases hswap
        rcases h1.1 with ⟨_, hno⟩ | ⟨_, hnf, _⟩
        · exact hno hab
        · exact hnf hbaF
    have hsplit1 : (edges.filter fun e => decide (e.1 = z)).length =
        (Ef.filter fun e => decide (e.1 = z)).length +
          (Eb.filter fun e => decide (e.1 = z)).length := by
      rw [← List.toFinset_card_of_nodup (he_nodup.filter _),
        ← List.toFinset_card_of_nodup (hEf_nodup.filter _),
        ← List.toFinset_card_of_nodup (hEb_nodup.filter _),
        ← Finset.card_union_of_disjoint]
      · congr 1; ext e
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, Ef, Eb,
          decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        tauto
      · rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [List.mem_toFinset, List.mem_filter, Ef, Eb, decide_eq_true_eq,
          Bool.not_eq_true', decide_eq_false_iff_not] at h1 h2
        exact h2.1.2 h1.1.2
    have hsplit2 : (edges.filter fun e => decide (e.2 = z)).length =
        (Ef.filter fun e => decide (e.2 = z)).length +
          (Eb.filter fun e => decide (e.2 = z)).length := by
      rw [← List.toFinset_card_of_nodup (he_nodup.filter _),
        ← List.toFinset_card_of_nodup (hEf_nodup.filter _),
        ← List.toFinset_card_of_nodup (hEb_nodup.filter _),
        ← Finset.card_union_of_disjoint]
      · congr 1; ext e
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, Ef, Eb,
          decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        tauto
      · rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [List.mem_toFinset, List.mem_filter, Ef, Eb, decide_eq_true_eq,
          Bool.not_eq_true', decide_eq_false_iff_not] at h1 h2
        exact h2.1.2 h1.1.2
    have hb := hbal z hz
    omega
  have hF'_flow : IsUnitFlow G U A B F' := by
    refine ⟨hF'_nodup, hF'_sub, fun z hz hns hnt => ?_⟩
    have hzs : z ≠ s := fun h => by subst h; rw [hs_src] at hns; cases hns
    have hzt : z ≠ t := fun h => by subst h; rw [ht_snk] at hnt; cases hnt
    have hchg := hdeg_change z hz
    have hFbal := hF.2.2 z hz hns hnt
    simp only [hzs, hzt, ↓reduceIte] at hchg
    omega
  have hs_ne_t : s ≠ t := by
    intro h; subst h
    rw [isSource_eq_and] at hs_src; rw [isSink_eq_and] at ht_snk
    have h1 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hs_src).1
    have h2 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ht_snk).1
    omega
  -- Compute `flowVal U A F' = flowVal U A F + 1` via `sum_{x : src} outdeg`!
  have hfv_sum : ∀ H : List (ℕ × ℕ), IsUnitFlow G U A B H →
      flowVal U A H = ∑ x ∈ (Finset.range N).filter (fun x => isSource U A x = true),
        outdeg H x := by
    intro H hH
    unfold flowVal
    rw [← List.toFinset_card_of_nodup (hH.1.filter _)]
    have hout : ∀ x, outdeg H x = (H.toFinset.filter fun e => e.1 = x).card := fun x => by
      unfold outdeg; rw [← List.toFinset_card_of_nodup (hH.1.filter _)]; congr 1; ext e; simp
    simp_rw [hout]
    rw [← Finset.card_biUnion (fun x _ y _ hxy => Finset.disjoint_left.mpr fun e h1 h2 =>
      hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    congr 1; ext e
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨he, hsrc⟩
      exact ⟨e.1, ⟨(mem_splitArcs_iff.mp (hH.2.1 e he)).1, hsrc⟩, he, rfl⟩
    · rintro ⟨x, ⟨_, hsrc⟩, he, rfl⟩; exact ⟨he, hsrc⟩
  refine ⟨hF'_flow, ?_⟩
  rw [hfv_sum F' hF'_flow, hfv_sum F hF]
  set Srcs := (Finset.range N).filter fun x => isSource U A x = true
  have hs_mem : s ∈ Srcs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_lt, hs_src⟩
  have hpt : ∀ x ∈ Srcs, outdeg F' x = outdeg F x + if x = s then 1 else 0 := by
    intro x hx
    obtain ⟨hx_lt, hx_src⟩ := Finset.mem_filter.mp hx
    have hxt : x ≠ t := fun h => by
      subst h
      rw [isSource_eq_and] at hx_src; rw [isSink_eq_and] at ht_snk
      have h1 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hx_src).1
      have h2 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ht_snk).1
      omega
    have hchg := hdeg_change x (Finset.mem_range.mp hx_lt)
    rw [indeg_source_eq_zero hF hx_src, indeg_source_eq_zero hF'_flow hx_src] at hchg
    simp only [hxt, ↓reduceIte] at hchg
    omega
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' Srcs s]
  simp only [hs_mem, ↓reduceIte]

private theorem sepStep_inv {G : Graph} {U A B : List ℕ} :
    ∀ r : ℕ,
      let st := (sepStep G U A B)^[r] ([], none)
      IsUnitFlow G U A B st.1 ∧
      match st.2 with
      | none => flowVal U A st.1 = r
      | some Z => Z.Nodup ∧ Z.length < r ∧ IsVertexSep G U A B Z := by
  intro r
  induction r with
  | zero =>
    exact ⟨isUnitFlow_nil G U A B, rfl⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    set st := (sepStep G U A B)^[r] ([], none)
    obtain ⟨hF, hst⟩ := ih
    rw [sepStep_eq_match]
    cases hopt : st.2 with
    | some Z =>
      rw [hopt] at hst
      exact ⟨hF, hst.1, Nat.lt_succ_of_lt hst.2.1, hst.2.2⟩
    | none =>
      rw [hopt] at hst
      dsimp only
      set par := resBfs G U A B st.1
      set N := 2 * U.length
      cases hhead : ((List.range N).filter fun x =>
          isSink U B x && (par.getD x none).isSome).head? with
      | some t =>
        have ht_mem := List.mem_of_head? hhead
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true] at ht_mem
        obtain ⟨hF', hfv'⟩ := augmentFlow_spec hF ht_mem.1 ht_mem.2.1 ht_mem.2.2
        change flowVal U A (augmentFlow G U A B st.1 (tracePath par N t)) = flowVal U A st.1 + 1
          at hfv'
        change IsUnitFlow G U A B (augmentFlow G U A B st.1 (tracePath par N t)) ∧
          flowVal U A (augmentFlow G U A B st.1 (tracePath par N t)) = r + 1
        exact ⟨hF', by omega⟩
      | none =>
        have hnoSink : ∀ x < N, isSink U B x = true → (par.getD x none).isSome = false := by
          intro x hx hsnk
          cases hp : (par.getD x none).isSome with
          | false => rfl
          | true =>
            have hmemf : x ∈ (List.range N).filter fun y =>
                isSink U B y && (par.getD y none).isSome :=
              List.mem_filter.mpr
                ⟨List.mem_range.mpr hx, Bool.and_eq_true _ _ |>.mpr ⟨hsnk, hp⟩⟩
            have hne := List.ne_nil_of_mem hmemf
            cases hflt : ((List.range N).filter fun y =>
                isSink U B y && (par.getD y none).isSome) with
            | nil => exact absurd hflt hne
            | cons a _ => rw [hflt] at hhead; cases hhead
        obtain ⟨hnodup, hlen, hsep⟩ := extractSep_sound hF hnoSink
        change (extractSep U st.1 par).length ≤ flowVal U A st.1 at hlen
        change IsUnitFlow G U A B st.1 ∧
          (extractSep U st.1 par).Nodup ∧ (extractSep U st.1 par).length < r + 1 ∧
          IsVertexSep G U A B (extractSep U st.1 par)
        exact ⟨hF, hnodup, by omega, hsep⟩

/-- **Soundness of `findVertexSep`**: whenever `findVertexSep G U A B k = some Z`, `Z` is
deduplicated, has `Z.length ≤ k`, and separates `A \ Z` from `B \ Z` in `G[U]`. -/
theorem findVertexSep_sound {G : Graph} {U A B Z : List ℕ} {k : ℕ}
    (h : findVertexSep G U A B k = some Z) :
    Z.Nodup ∧ Z.length ≤ k ∧ IsVertexSep G U A B Z := by
  rw [findVertexSep_eq_snd] at h
  have hinv := (sepStep_inv (G := G) (U := U) (A := A) (B := B) (k + 1)).2
  rw [h] at hinv
  exact ⟨hinv.1, by omega, hinv.2.2⟩

/-- **Completeness of `findVertexSep`**: if any `A`-`B` vertex separator of size `≤ k` exists in
`G[U]` (`U.Nodup`), then `findVertexSep G U A B k` returns `some Z`. -/
theorem findVertexSep_complete {G : Graph} {U A B Z : List ℕ} {k : ℕ}
    (hU : U.Nodup) (hZ : IsVertexSep G U A B Z) (hZlen : Z.length ≤ k) :
    (findVertexSep G U A B k).isSome = true := by
  rw [findVertexSep_eq_snd]
  obtain ⟨hF, hst⟩ := sepStep_inv (G := G) (U := U) (A := A) (B := B) (k + 1)
  cases h : ((sepStep G U A B)^[k + 1] ([], none)).2 with
  | some _ => rfl
  | none =>
    rw [h] at hst
    have hle := flowVal_le_of_vertexSep hU hF hZ
    omega


end

end Papers.arxiv_1708_03853
