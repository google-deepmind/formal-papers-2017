module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Nikmehr, S. M. Hosseini, "More on the
   Annihilator-Ideal Graph of a Commutative Ring", arXiv:1707.04697v1,
   https://arxiv.org/abs/1707.04697. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1707_04697.Defs
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Girth-Four Characterization of the Annihilator-Ideal Graph

Fundamental properties of the annihilator-ideal graph $A_I(R)$ and its spanning subgraph
$\mathbb{AG}(R)$, diameter and girth bounds, reduced-ring triangle properties, explicit finite and
product ring examples, and the complete classification of commutative rings with
$A_I(R) \neq \mathbb{AG}(R)$ and $\mathrm{gr}(A_I(R)) = 4$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1707_04697.not_annihilatorIdealGraph_adj_iff`,
  `Papers.arxiv_1707_04697.annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj`,
  `Papers.arxiv_1707_04697.annihilatingIdealGraph_le_annihilatorIdealGraph`,
  `Papers.arxiv_1707_04697.annihilatingIdealGraph_walk_to_annihilatorIdealGraph`,
  `Papers.arxiv_1707_04697.annihilatingIdealGraph_walk_isPath_to_annihilatorIdealGraph`,
  `Papers.arxiv_1707_04697.annihilator_le_or_le_of_not_adj`,
  `Papers.arxiv_1707_04697.annihilatorIdealGraph_adj_of_not_le`,
  `Papers.arxiv_1707_04697.annihilatorIdealGraph_adj_of_edist_eq_three`,
  `Papers.arxiv_1707_04697.exists_path_two_of_not_annihilatorIdealGraph_adj`:
  fundamental adjacency, inclusion, and distance properties comparing $A_I(R)$ and $\mathbb{AG}(R)$.
- `Papers.arxiv_1707_04697.annihilatorIdealGraph_connected`,
  `Papers.arxiv_1707_04697.annihilatorIdealGraph_ediam_le_two`,
  `Papers.arxiv_1707_04697.annihilatorIdealGraph_diam_le_two`,
  `Papers.arxiv_1707_04697.annihilatorIdealGraph_egirth_le_four_of_not_isAcyclic`:
  connectivity, diameter at most $2$, and girth at most $4$ for $A_I(R)$.
- `Papers.arxiv_1707_04697.exists_path_and_triangle_of_adj_not_annihilating`,
  `Papers.arxiv_1707_04697.annihilatorIdealGraph_egirth_eq_three_of_adj_not_annihilating`,
  `Papers.arxiv_1707_04697.annihilatorIdealGraph_egirth_eq_three_of_isReduced`:
  triangle construction for edges of $A_I(R)$ outside $\mathbb{AG}(R)$ and girth $3$ for reduced
  rings.
- `Papers.arxiv_1707_04697.example_zmod16`,
  `Papers.arxiv_1707_04697.prodFieldUniqueIdeal_graphs`,
  `Papers.arxiv_1707_04697.example_zmod2_prod_zmod4`:
  explicit non-reduced examples on $\mathbb{Z}/16\mathbb{Z}$ and $F \times S$.
- `Papers.arxiv_1707_04697.annihilatorIdealGraph_egirth_eq_four_tfae`,
  `Papers.arxiv_1707_04697.annihilatorIdealGraph_egirth_eq_four_iff_exists_ringEquiv_prod`,
  `Papers.arxiv_1707_04697.exists_triangle_of_adj_not_annihilating_of_not_prod`,
  `Papers.arxiv_1707_04697.annihilatorIdealGraph_egirth_eq_three_or_four`:
  equivalence of $\mathrm{gr}(A_I(R)) = 4$ with $R \cong F \times S$ and dichotomy
  $\mathrm{gr}(A_I(R)) \in \{3, 4\}$ when $A_I(R) \neq \mathbb{AG}(R)$.

## Source correspondence

- Section 2 (`arXiv:1707.04697v1`, Preliminaries): fundamental properties of $A_I(R)$ and
  $\mathbb{AG}(R)$, diameter and girth bounds, reduced-ring triangle theorem, examples, and
  characterization of rings with $A_I(R) \neq \mathbb{AG}(R)$ and $\mathrm{gr}(A_I(R)) = 4$.
-/

@[expose] public section

universe u

namespace Papers.arxiv_1707_04697

section Helpers

private lemma eq_bot_of_annihilator_eq_top {R : Type*} [CommRing R] {I : Ideal R}
    (h : I.annihilator = ⊤) : I = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h1 : (1 : R) ∈ I.annihilator := h ▸ Submodule.mem_top
  rw [Submodule.mem_annihilator] at h1
  have h1x : 1 * x = 0 := h1 x hx
  rw [one_mul] at h1x
  rw [Ideal.mem_bot]
  exact h1x

private lemma ideal_mul_eq_bot_iff_le_annihilator {R : Type*} [CommRing R] (I J : Ideal R) :
    I * J = ⊥ ↔ I ≤ J.annihilator := by
  rw [eq_bot_iff, Ideal.mul_le]
  simp [IsConcreteLE.le_iff, Submodule.mem_annihilator, smul_eq_mul]

private lemma ideal_union_eq_left_or_right {R : Type*} [CommRing R] {A B K : Ideal R}
    (hAK : A ≤ K) (hBK : B ≤ K) (hunion : (K : Set R) = (A : Set R) ∪ (B : Set R)) :
    K = A ∨ K = B := by
  by_cases hAB : A ≤ B
  · right
    refine le_antisymm (fun x hx ↦ ?_) hBK
    rcases (hunion ▸ hx : x ∈ (A : Set R) ∪ (B : Set R)) with hxA | hxB
    · exact hAB hxA
    · exact hxB
  · by_cases hBA : B ≤ A
    · left
      refine le_antisymm (fun x hx ↦ ?_) hAK
      rcases (hunion ▸ hx : x ∈ (A : Set R) ∪ (B : Set R)) with hxA | hxB
      · exact hxA
      · exact hBA hxB
    · exfalso
      rw [IsConcreteLE.not_le_iff_exists] at hAB hBA
      obtain ⟨a, haA, haB⟩ := hAB
      obtain ⟨b, hbB, hbA⟩ := hBA
      have hab' : a + b ∈ (A : Set R) ∪ (B : Set R) := hunion ▸ K.add_mem (hAK haA) (hBK hbB)
      rcases hab' with habA | habB
      · exact hbA (by simpa using A.sub_mem habA haA)
      · exact haB (by simpa using B.sub_mem habB hbB)

private lemma egirth_le_three_of_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) : G.egirth ≤ 3 := by
  let c : G.Walk u u := .cons huv (.cons hvw (.cons hwu .nil))
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    dsimp [c]
    exact ⟨(SimpleGraph.Walk.IsPath.nil.cons (by simpa using hwu.ne)).cons
      (by simpa using ⟨hvw.ne, huv.symm.ne⟩), by simp⟩
  exact hc.egirth_le_length.trans_eq (by simp [c])

private lemma egirth_eq_three_of_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) : G.egirth = 3 :=
  le_antisymm (egirth_le_three_of_triangle huv hvw hwu) SimpleGraph.three_le_egirth

private lemma egirth_le_four_of_square {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : G.egirth ≤ 4 := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    dsimp [w]
    exact ⟨((SimpleGraph.Walk.IsPath.nil.cons (by simpa using hda.ne)).cons
      (by simpa using ⟨hcd.ne, hac.symm⟩)).cons
      (by simpa using ⟨hbc.ne, hbd, hab.symm.ne⟩), by simp⟩
  exact hw.egirth_le_length.trans_eq (by simp [w])

private lemma annihilatingIdealGraph_egirth_le_four_of_not_isAcyclic {R : Type*} [CommRing R]
    (hnot : ¬ (annihilatingIdealGraph R).IsAcyclic) :
    (annihilatingIdealGraph R).egirth ≤ 4 := by
  classical
  let G := annihilatingIdealGraph R
  obtain ⟨v₀, w, hw, hwlen⟩ := SimpleGraph.exists_egirth_eq_length.mpr hnot
  by_contra! hgt
  have h5 : 5 ≤ w.length := ENat.natCast_lt_natCast.mp (hwlen ▸ hgt)
  rcases w with _ | ⟨h01, _ | ⟨h12, _ | ⟨h23, _ | ⟨h34, _ | ⟨h45, w5⟩⟩⟩⟩⟩ <;>
    try (simp at h5; done)
  rename_i v₁ v₂ v₃ v₄ v₅
  have hsup : (v₁ :: v₂ :: v₃ :: v₄ :: w5.support).Nodup := by
    simpa using hw.support_nodup
  have hv0_mem : v₀ ∈ w5.support := w5.end_mem_support
  have hsup_tail : (v₄ :: w5.support).Nodup :=
    hw.support_nodup.tail.tail.tail
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons] at hsup
  simp only [List.mem_cons, not_or] at hsup
  obtain ⟨⟨hv12, hv13, hv14, hv1w⟩, ⟨hv23, hv24, hv2w⟩, ⟨hv34, hv3w⟩, ⟨hv4w, _⟩⟩ := hsup
  have hv30 : v₃ ≠ v₀ := fun h ↦ hv3w (h ▸ hv0_mem)
  have hv20 : v₂ ≠ v₀ := fun h ↦ hv2w (h ▸ hv0_mem)
  by_cases h03 : v₀.1 * v₃.1 = ⊥
  · have hadj03 : G.Adj v₀ v₃ := annihilatingIdealGraph_adj.mpr ⟨hv30.symm, h03⟩
    let p₁ : G.Walk v₀ v₀ := .cons hadj03 (.cons h34 (.cons h45 w5))
    have hp₁ : p₁.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
      exact ⟨hw.isPath_tail.of_cons.of_cons, by simp [p₁]⟩
    have hlt : (p₁.length : ℕ∞) < (SimpleGraph.Walk.cons h01 (.cons h12 (.cons h23
        (.cons h34 (.cons h45 w5))))).length :=
      ENat.natCast_lt_natCast.mpr (by simp [p₁])
    exact not_le_of_gt (hwlen ▸ hlt) hp₁.egirth_le_length
  · have hKmem : v₀.1 * v₃.1 ∈ nonzeroAnnihilatingIdeals R :=
      mul_mem_nonzeroAnnihilatingIdeals v₃.1 v₀.2 h03
    let K : AnnihilatingIdealVertex R := ⟨v₀.1 * v₃.1, hKmem⟩
    have hKv1 : K.1 * v₁.1 = ⊥ := by
      apply le_antisymm _ bot_le
      calc K.1 * v₁.1 ≤ v₀.1 * v₁.1 := Ideal.mul_mono_left Ideal.mul_le_left
        _ = ⊥ := (annihilatingIdealGraph_adj.mp h01).2
    have hKv2 : K.1 * v₂.1 = ⊥ := by
      apply le_antisymm _ bot_le
      calc K.1 * v₂.1 = v₂.1 * (v₃.1 * v₀.1) := by dsimp [K]; rw [mul_comm, mul_comm v₀.1 v₃.1]
        _ ≤ v₂.1 * v₃.1 := Ideal.mul_mono_right Ideal.mul_le_left
        _ = ⊥ := (annihilatingIdealGraph_adj.mp h23).2
    have hKv4 : K.1 * v₄.1 = ⊥ := by
      apply le_antisymm _ bot_le
      calc K.1 * v₄.1 ≤ v₃.1 * v₄.1 := Ideal.mul_mono_left Ideal.mul_le_right
        _ = ⊥ := (annihilatingIdealGraph_adj.mp h34).2
    by_cases hK1 : K = v₁
    · have hadj14 : G.Adj v₁ v₄ :=
        annihilatingIdealGraph_adj.mpr ⟨hv14, by dsimp [K] at hKv4; rw [← hK1]; exact hKv4⟩
      let p₂ : G.Walk v₀ v₀ := .cons h01 (.cons hadj14 (.cons h45 w5))
      have hp₂ : p₂.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
        refine ⟨?_, by simp [p₂]⟩
        dsimp [p₂]
        exact hw.isPath_tail.of_cons.of_cons.of_cons.cons (by simp [hv14, hv1w])
      have hlt : (p₂.length : ℕ∞) < (SimpleGraph.Walk.cons h01 (.cons h12 (.cons h23
          (.cons h34 (.cons h45 w5))))).length :=
        ENat.natCast_lt_natCast.mpr (by simp [p₂])
      exact not_le_of_gt (hwlen ▸ hlt) hp₂.egirth_le_length
    · by_cases hK2 : K = v₂
      · let w4 : G.Walk v₄ v₀ := .cons h45 w5
        rcases hrev : w4.reverse with _ | ⟨h0p, wrest⟩
        · have hlen := congrArg SimpleGraph.Walk.length hrev
          simp [w4] at hlen
        rename_i vp
        have hvp_mem : vp ∈ w4.reverse.support.tail := by
          rw [hrev]
          simp
        have hrev_sup : w4.reverse.support = v₀ :: w4.support.dropLast.reverse := by
          have hne_nil : w4.support ≠ [] := SimpleGraph.Walk.support_ne_nil w4
          have hlast : w4.support.getLast hne_nil = v₀ := SimpleGraph.Walk.getLast_support w4
          have hdrop : w4.support.dropLast ++ [w4.support.getLast hne_nil] = w4.support :=
            List.dropLast_append_getLast hne_nil
          rw [hlast] at hdrop
          rw [SimpleGraph.Walk.support_reverse]
          conv_lhs => rw [← hdrop, List.reverse_append]
          simp
        rw [hrev_sup, List.tail_cons, List.mem_reverse] at hvp_mem
        have hvp_sub : vp ∈ v₄ :: w5.support := by
          simpa [w4] using List.dropLast_subset _ hvp_mem
        have hvp1 : vp ≠ v₁ := fun h ↦ by
          rcases List.mem_cons.mp hvp_sub with hvp4 | hmem
          · exact hv14 (h.symm.trans hvp4)
          · exact hv1w (h ▸ hmem)
        have hvp2 : vp ≠ v₂ := fun h ↦ by
          rcases List.mem_cons.mp hvp_sub with hvp4 | hmem
          · exact hv24 (h.symm.trans hvp4)
          · exact hv2w (h ▸ hmem)
        have hv2p_mul : v₂.1 * vp.1 = ⊥ := by
          apply le_antisymm _ bot_le
          have hv2_le : v₂.1 ≤ v₀.1 := by
            have : v₂.1 = v₀.1 * v₃.1 := congrArg Subtype.val hK2.symm
            rw [this]
            exact Ideal.mul_le_left
          calc v₂.1 * vp.1 ≤ v₀.1 * vp.1 := Ideal.mul_mono_left hv2_le
            _ = ⊥ := (annihilatingIdealGraph_adj.mp h0p).2
        have hadj2p : G.Adj v₂ vp := annihilatingIdealGraph_adj.mpr ⟨hvp2.symm, hv2p_mul⟩
        exact not_le_of_gt hgt
          (egirth_le_four_of_square h01 h12 hadj2p h0p.symm hv20.symm hvp1.symm)
      · have hadj2K : G.Adj v₂ K :=
          annihilatingIdealGraph_adj.mpr ⟨Ne.symm hK2, mul_comm K.1 v₂.1 ▸ hKv2⟩
        have hadjK1 : G.Adj K v₁ := annihilatingIdealGraph_adj.mpr ⟨hK1, hKv1⟩
        exact not_le_of_gt hgt ((egirth_le_three_of_triangle h12 hadj2K hadjK1).trans (by decide))

private lemma prod_mul {R S : Type*} [CommRing R] [CommRing S] (I₁ I₂ : Ideal R) (J₁ J₂ : Ideal S) :
    Ideal.prod I₁ J₁ * Ideal.prod I₂ J₂ = Ideal.prod (I₁ * I₂) (J₁ * J₂) := by
  rw [Ideal.ideal_prod_eq (Ideal.prod I₁ J₁ * Ideal.prod I₂ J₂), Ideal.map_mul, Ideal.map_mul,
    Ideal.map_fst_prod, Ideal.map_fst_prod, Ideal.map_snd_prod, Ideal.map_snd_prod]

private lemma annihilator_prod {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S) :
    (Ideal.prod I J).annihilator = Ideal.prod I.annihilator J.annihilator := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_annihilator, Ideal.mem_prod, smul_eq_mul, Prod.forall, Prod.mk_mul_mk,
    Prod.mk_eq_zero]
  constructor
  · intro h
    exact ⟨fun a ha ↦ (h a 0 ⟨ha, J.zero_mem⟩).1, fun b hb ↦ (h 0 b ⟨I.zero_mem, hb⟩).2⟩
  · rintro ⟨hx, hy⟩ a b ⟨ha, hb⟩
    exact ⟨hx a ha, hy b hb⟩

end Helpers

section FundamentalProperties

variable {R : Type u} [CommRing R]

/-- Distinct vertices `I` and `J` are non-adjacent in `A_I(R)` iff `Ann_R(I * J)` equals
`Ann_R(I)` or `Ann_R(J)`. -/
theorem not_annihilatorIdealGraph_adj_iff {I J : AnnihilatingIdealVertex R} (hne : I ≠ J) :
    ¬ (annihilatorIdealGraph R).Adj I J ↔
      (I.1 * J.1).annihilator = I.1.annihilator ∨
        (I.1 * J.1).annihilator = J.1.annihilator := by
  rw [annihilatorIdealGraph_adj, not_and_or, not_not]
  simp only [hne, false_or, not_not]
  have hI : I.1.annihilator ≤ (I.1 * J.1).annihilator :=
    Submodule.annihilator_mono Ideal.mul_le_left
  have hJ : J.1.annihilator ≤ (I.1 * J.1).annihilator :=
    Submodule.annihilator_mono Ideal.mul_le_right
  constructor
  · exact ideal_union_eq_left_or_right hI hJ
  · rintro (heq | heq)
    · rw [heq]
      ext x
      simp only [Set.mem_union, SetLike.mem_coe]
      exact ⟨fun hx ↦ Or.inl hx, fun hx ↦ hx.elim id fun hxJ ↦ heq ▸ hJ hxJ⟩
    · rw [heq]
      ext x
      simp only [Set.mem_union, SetLike.mem_coe]
      exact ⟨fun hx ↦ Or.inr hx, fun hx ↦ hx.elim (fun hxI ↦ heq ▸ hI hxI) id⟩

/-- Every edge of `𝔸𝔾(R)` is an edge of `A_I(R)`. -/
theorem annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj {I J : AnnihilatingIdealVertex R}
    (hadj : (annihilatingIdealGraph R).Adj I J) : (annihilatorIdealGraph R).Adj I J := by
  rw [annihilatingIdealGraph_adj] at hadj
  rcases hadj with ⟨hne, hmul⟩
  by_contra hnadj
  rw [not_annihilatorIdealGraph_adj_iff hne] at hnadj
  have hann_top : (I.1 * J.1).annihilator = ⊤ := by
    rw [hmul]
    ext x
    simp [Submodule.mem_annihilator]
  rcases hnadj with hI | hJ
  · exact I.2.1 (eq_bot_of_annihilator_eq_top (hI.symm.trans hann_top))
  · exact J.2.1 (eq_bot_of_annihilator_eq_top (hJ.symm.trans hann_top))

/-- `𝔸𝔾(R)` is a spanning subgraph of `A_I(R)`. -/
theorem annihilatingIdealGraph_le_annihilatorIdealGraph :
    annihilatingIdealGraph R ≤ annihilatorIdealGraph R :=
  fun _ _ hadj ↦ annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj hadj

/-- Every walk in `𝔸𝔾(R)` maps to a walk in `A_I(R)` on the same endpoints. -/
def annihilatingIdealGraph_walk_to_annihilatorIdealGraph {I J : AnnihilatingIdealVertex R}
    (w : (annihilatingIdealGraph R).Walk I J) : (annihilatorIdealGraph R).Walk I J :=
  w.mapLe annihilatingIdealGraph_le_annihilatorIdealGraph

/-- Every path in `𝔸𝔾(R)` maps to a path in `A_I(R)` under
`annihilatingIdealGraph_walk_to_annihilatorIdealGraph`. -/
theorem annihilatingIdealGraph_walk_isPath_to_annihilatorIdealGraph
    {I J : AnnihilatingIdealVertex R} {w : (annihilatingIdealGraph R).Walk I J}
    (hw : w.IsPath) :
    (annihilatingIdealGraph_walk_to_annihilatorIdealGraph w).IsPath :=
  hw.mapLe annihilatingIdealGraph_le_annihilatorIdealGraph

/-- If distinct vertices `I` and `J` are non-adjacent in `A_I(R)`, then `Ann_R(I)` and
`Ann_R(J)` are comparable under inclusion. -/
theorem annihilator_le_or_le_of_not_adj {I J : AnnihilatingIdealVertex R} (hne : I ≠ J)
    (hnadj : ¬ (annihilatorIdealGraph R).Adj I J) :
    I.1.annihilator ≤ J.1.annihilator ∨ J.1.annihilator ≤ I.1.annihilator := by
  rcases (not_annihilatorIdealGraph_adj_iff hne).mp hnadj with hI | hJ
  · exact Or.inr (hI ▸ Submodule.annihilator_mono Ideal.mul_le_right)
  · exact Or.inl (hJ ▸ Submodule.annihilator_mono Ideal.mul_le_left)

/-- If `Ann_R(I)` and `Ann_R(J)` are incomparable under inclusion, then `I` and `J` are
adjacent in `A_I(R)`. -/
theorem annihilatorIdealGraph_adj_of_not_le {I J : AnnihilatingIdealVertex R}
    (h1 : ¬ (I.1.annihilator ≤ J.1.annihilator)) (h2 : ¬ (J.1.annihilator ≤ I.1.annihilator)) :
    (annihilatorIdealGraph R).Adj I J := by
  have hne : I ≠ J := fun h ↦ h1 (h ▸ le_rfl)
  by_contra hnadj
  exact (annihilator_le_or_le_of_not_adj hne hnadj).elim h1 h2

private lemma exists_path_two_of_annihilator_le {I J : AnnihilatingIdealVertex R}
    (hIJ : I.1 * J.1 ≠ ⊥) (hle : I.1.annihilator ≤ J.1.annihilator) :
    ∃ K : AnnihilatingIdealVertex R,
      K ≠ I ∧ K ≠ J ∧
      (annihilatingIdealGraph R).Adj I K ∧ (annihilatingIdealGraph R).Adj K J ∧
      (annihilatorIdealGraph R).Adj I K ∧ (annihilatorIdealGraph R).Adj K J := by
  let K : AnnihilatingIdealVertex R :=
    ⟨I.1.annihilator, annihilator_mem_nonzeroAnnihilatingIdeals I.2⟩
  have hKI : K ≠ I := fun h ↦ hIJ ((ideal_mul_eq_bot_iff_le_annihilator I.1 J.1).mpr
    (congrArg Subtype.val h.symm ▸ hle))
  have hKJ : K ≠ J := fun h ↦ hIJ (by
    rw [mul_comm, ideal_mul_eq_bot_iff_le_annihilator]
    exact (congrArg Subtype.val h.symm).le)
  have hadjIK : (annihilatingIdealGraph R).Adj I K :=
    annihilatingIdealGraph_adj.mpr ⟨hKI.symm,
      by rw [mul_comm, ideal_mul_eq_bot_iff_le_annihilator]⟩
  have hadjKJ : (annihilatingIdealGraph R).Adj K J :=
    annihilatingIdealGraph_adj.mpr ⟨hKJ,
      (ideal_mul_eq_bot_iff_le_annihilator I.1.annihilator J.1).mpr hle⟩
  exact ⟨K, hKI, hKJ, hadjIK, hadjKJ,
    annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj hadjIK,
    annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj hadjKJ⟩

/-- If distinct vertices `I` and `J` are non-adjacent in `A_I(R)`, there exists a third vertex
`K` forming a path `I -- K -- J` in both `𝔸𝔾(R)` and `A_I(R)`. -/
theorem exists_path_two_of_not_annihilatorIdealGraph_adj {I J : AnnihilatingIdealVertex R}
    (hne : I ≠ J) (hnadj : ¬ (annihilatorIdealGraph R).Adj I J) :
    ∃ K : AnnihilatingIdealVertex R,
      K ≠ I ∧ K ≠ J ∧
      (annihilatingIdealGraph R).Adj I K ∧ (annihilatingIdealGraph R).Adj K J ∧
      (annihilatorIdealGraph R).Adj I K ∧ (annihilatorIdealGraph R).Adj K J := by
  have hIJ : I.1 * J.1 ≠ ⊥ := fun h ↦
    hnadj (annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj
      (annihilatingIdealGraph_adj.mpr ⟨hne, h⟩))
  rcases annihilator_le_or_le_of_not_adj hne hnadj with hle | hle
  · exact exists_path_two_of_annihilator_le hIJ hle
  · obtain ⟨K, hKJ, hKI, hJK, hKI', hJK_ai, hKI_ai⟩ :=
      exists_path_two_of_annihilator_le (mul_comm J.1 I.1 ▸ hIJ) hle
    exact ⟨K, hKI, hKJ, hKI'.symm, hJK.symm, hKI_ai.symm, hJK_ai.symm⟩

/-- If the distance between `I` and `J` in `𝔸𝔾(R)` is `3`, then `I` and `J` are adjacent in
`A_I(R)`. -/
theorem annihilatorIdealGraph_adj_of_edist_eq_three {I J : AnnihilatingIdealVertex R}
    (hdist : (annihilatingIdealGraph R).edist I J = 3) :
    (annihilatorIdealGraph R).Adj I J := by
  have hne : I ≠ J := fun h ↦ by simp [h] at hdist
  by_contra hnadj
  obtain ⟨K, _, _, hIK, hKJ, _, _⟩ := exists_path_two_of_not_annihilatorIdealGraph_adj hne hnadj
  have hle2 : (annihilatingIdealGraph R).edist I J ≤ 2 :=
    (SimpleGraph.Walk.cons hIK (.cons hKJ .nil)).edist_le
  rw [hdist] at hle2
  exact absurd hle2 (by decide)

end FundamentalProperties

section ConnectivityAndDiameter

variable {R : Type u} [CommRing R]

private lemma annihilatorIdealGraph_edist_le_two (I J : AnnihilatingIdealVertex R) :
    (annihilatorIdealGraph R).edist I J ≤ 2 := by
  by_cases hIJ : I = J
  · simp [hIJ]
  · by_cases hadj : (annihilatorIdealGraph R).Adj I J
    · exact hadj.toWalk.edist_le.trans (by simp)
    · obtain ⟨K, _, _, _, _, hIK, hKJ⟩ :=
        exists_path_two_of_not_annihilatorIdealGraph_adj hIJ hadj
      exact (SimpleGraph.Walk.cons hIK (.cons hKJ .nil)).edist_le

private lemma nonempty_of_two_le_card {V : Type*} (hcard : 2 ≤ ENat.card V) : Nonempty V := by
  by_contra h
  have hem : IsEmpty V := not_nonempty_iff.mp h
  rw [ENat.card_eq_coe_natCard, Nat.card_of_isEmpty] at hcard
  exact absurd hcard (by decide)

/-- When `|𝔸(R)*| ≥ 2`, the extended diameter of `A_I(R)` is at most `2`. -/
theorem annihilatorIdealGraph_ediam_le_two
    (hcard : 2 ≤ ENat.card (AnnihilatingIdealVertex R)) :
    (annihilatorIdealGraph R).ediam ≤ 2 := by
  have _ : Nonempty (AnnihilatingIdealVertex R) := nonempty_of_two_le_card hcard
  exact SimpleGraph.ediam_le_of_edist_le annihilatorIdealGraph_edist_le_two

/-- When `|𝔸(R)*| ≥ 2`, `A_I(R)` is connected. -/
theorem annihilatorIdealGraph_connected
    (hcard : 2 ≤ ENat.card (AnnihilatingIdealVertex R)) :
    (annihilatorIdealGraph R).Connected := by
  have _ : Nonempty (AnnihilatingIdealVertex R) := nonempty_of_two_le_card hcard
  exact SimpleGraph.connected_of_ediam_ne_top
    (ne_top_of_le_ne_top (by decide) (annihilatorIdealGraph_ediam_le_two hcard))

/-- When `|𝔸(R)*| ≥ 2`, the diameter of `A_I(R)` is at most `2`. -/
theorem annihilatorIdealGraph_diam_le_two
    (hcard : 2 ≤ ENat.card (AnnihilatingIdealVertex R)) :
    (annihilatorIdealGraph R).diam ≤ 2 :=
  ENat.toNat_le_of_le_natCast (annihilatorIdealGraph_ediam_le_two hcard)

end ConnectivityAndDiameter

section ReducedRings

variable {R : Type u} [CommRing R]

/-- If `I -- J` is an edge of `A_I(R)` outside `𝔸𝔾(R)` and `K ≤ Ann_R(I * J)` is distinct from
`I` and `J` with `K * I ≠ ⊥` and `K * J ≠ ⊥`, then `I -- K -- J` is a path in `A_I(R)` whose
edges lie outside `𝔸𝔾(R)`. -/
theorem exists_path_and_triangle_of_adj_not_annihilating {I J : AnnihilatingIdealVertex R}
    (hadj : (annihilatorIdealGraph R).Adj I J) (hnadj : ¬ (annihilatingIdealGraph R).Adj I J)
    {K : Ideal R} (hle : K ≤ (I.1 * J.1).annihilator) (hneI : K ≠ I.1) (hneJ : K ≠ J.1)
    (hKI : K * I.1 ≠ ⊥) (hKJ : K * J.1 ≠ ⊥) :
    ∃ hK : K ∈ nonzeroAnnihilatingIdeals R,
      (annihilatorIdealGraph R).Adj I ⟨K, hK⟩ ∧
      (annihilatorIdealGraph R).Adj ⟨K, hK⟩ J ∧
      ¬ (annihilatingIdealGraph R).Adj I ⟨K, hK⟩ ∧
      ¬ (annihilatingIdealGraph R).Adj ⟨K, hK⟩ J := by
  have hIJ : I.1 * J.1 ≠ ⊥ := fun h ↦ hnadj (annihilatingIdealGraph_adj.mpr ⟨hadj.ne, h⟩)
  have hK0 : K ≠ ⊥ := fun h ↦ hKI (by rw [h, Submodule.bot_mul])
  have hIJ_le_K : I.1 * J.1 ≤ K.annihilator := by
    rw [← ideal_mul_eq_bot_iff_le_annihilator, mul_comm, ideal_mul_eq_bot_iff_le_annihilator]
    exact hle
  have hKann0 : K.annihilator ≠ ⊥ := fun h ↦ hIJ (eq_bot_iff.mpr (h ▸ hIJ_le_K))
  have hKmem : K ∈ nonzeroAnnihilatingIdeals R := ⟨hK0, hKann0⟩
  let Kv : AnnihilatingIdealVertex R := ⟨K, hKmem⟩
  refine ⟨hKmem, ?_, ?_, ?_, ?_⟩
  · by_contra hnIK
    have hneIK : I ≠ Kv := fun h ↦ hneI (congrArg Subtype.val h.symm)
    have hJ_le : J.1 ≤ (I.1 * Kv.1).annihilator := by
      rw [← ideal_mul_eq_bot_iff_le_annihilator]
      calc J.1 * (I.1 * Kv.1) = K * (I.1 * J.1) := by dsimp [Kv]; ring
        _ = ⊥ := (ideal_mul_eq_bot_iff_le_annihilator K (I.1 * J.1)).mpr hle
    rcases (not_annihilatorIdealGraph_adj_iff hneIK).mp hnIK with h1 | h2
    · apply hIJ
      rw [mul_comm, ideal_mul_eq_bot_iff_le_annihilator, ← h1]
      exact hJ_le
    · apply hKJ
      rw [mul_comm, ideal_mul_eq_bot_iff_le_annihilator]
      exact h2 ▸ hJ_le
  · by_contra hnKJ
    have hneKJ : Kv ≠ J := fun h ↦ hneJ (congrArg Subtype.val h)
    have hI_le : I.1 ≤ (Kv.1 * J.1).annihilator := by
      rw [← ideal_mul_eq_bot_iff_le_annihilator]
      calc I.1 * (Kv.1 * J.1) = K * (I.1 * J.1) := by dsimp [Kv]; ring
        _ = ⊥ := (ideal_mul_eq_bot_iff_le_annihilator K (I.1 * J.1)).mpr hle
    rcases (not_annihilatorIdealGraph_adj_iff hneKJ).mp hnKJ with h1 | h2
    · apply hKI
      rw [mul_comm, ideal_mul_eq_bot_iff_le_annihilator]
      exact h1 ▸ hI_le
    · apply hIJ
      rw [ideal_mul_eq_bot_iff_le_annihilator, ← h2]
      exact hI_le
  · intro hadj_ag
    exact hKI (mul_comm I.1 K ▸ (annihilatingIdealGraph_adj.mp hadj_ag).2)
  · intro hadj_ag
    exact hKJ (annihilatingIdealGraph_adj.mp hadj_ag).2

/-- Companion girth result for an edge of `A_I(R)` outside `𝔸𝔾(R)` admitting a suitable ideal
`K ≤ Ann_R(I * J)`. -/
theorem annihilatorIdealGraph_egirth_eq_three_of_adj_not_annihilating
    {I J : AnnihilatingIdealVertex R}
    (hadj : (annihilatorIdealGraph R).Adj I J) (hnadj : ¬ (annihilatingIdealGraph R).Adj I J)
    {K : Ideal R} (hle : K ≤ (I.1 * J.1).annihilator) (hneI : K ≠ I.1) (hneJ : K ≠ J.1)
    (hKI : K * I.1 ≠ ⊥) (hKJ : K * J.1 ≠ ⊥) :
    (annihilatorIdealGraph R).egirth = 3 := by
  obtain ⟨_, hIK, hKJ', _, _⟩ :=
    exists_path_and_triangle_of_adj_not_annihilating hadj hnadj hle hneI hneJ hKI hKJ
  exact egirth_eq_three_of_triangle hIK hKJ' hadj.symm

/-- If `R` is a reduced commutative ring and `A_I(R) ≠ 𝔸𝔾(R)`, then `gr(A_I(R)) = 3` and `A_I(R)`
contains a triangle whose three edges lie outside `𝔸𝔾(R)`. -/
theorem annihilatorIdealGraph_egirth_eq_three_of_isReduced [IsReduced R]
    (hne : annihilatorIdealGraph R ≠ annihilatingIdealGraph R) :
    (annihilatorIdealGraph R).egirth = 3 ∧
      ∃ I J K : AnnihilatingIdealVertex R,
        I ≠ J ∧ J ≠ K ∧ I ≠ K ∧
        (annihilatorIdealGraph R).Adj I J ∧
        (annihilatorIdealGraph R).Adj J K ∧
        (annihilatorIdealGraph R).Adj I K ∧
        ¬ (annihilatingIdealGraph R).Adj I J ∧
        ¬ (annihilatingIdealGraph R).Adj J K ∧
        ¬ (annihilatingIdealGraph R).Adj I K := by
  have hex : ∃ I J : AnnihilatingIdealVertex R,
      (annihilatorIdealGraph R).Adj I J ∧ ¬ (annihilatingIdealGraph R).Adj I J := by
    by_contra! hall
    apply hne
    ext I J
    exact ⟨fun h ↦ hall I J h, fun h ↦ annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj h⟩
  obtain ⟨I, J, hadj, hnadj⟩ := hex
  have hIJ : I.1 * J.1 ≠ ⊥ := fun h ↦ hnadj (annihilatingIdealGraph_adj.mpr ⟨hadj.ne, h⟩)
  have hsq_ne : ∀ L : Ideal R, L ≠ ⊥ → L * L ≠ ⊥ := by
    intro L hL hLL
    apply hL
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    have hx2 : x * x ∈ L * L := Ideal.mul_mem_mul hx hx
    rw [hLL, Ideal.mem_bot, ← sq] at hx2
    exact IsReduced.eq_zero x ⟨2, hx2⟩
  let K : Ideal R := (I.1 * J.1).annihilator
  have hneI : K ≠ I.1 := by
    intro hKI
    have h1 : I.1 * (I.1 * J.1) = ⊥ := by
      rw [ideal_mul_eq_bot_iff_le_annihilator]
      exact hKI.symm.le
    have h2 : (I.1 * J.1) * (I.1 * J.1) = ⊥ := eq_bot_iff.mpr
      ((Ideal.mul_mono_left Ideal.mul_le_left).trans h1.le)
    exact hsq_ne (I.1 * J.1) hIJ h2
  have hneJ : K ≠ J.1 := by
    intro hKJ
    have h1 : J.1 * (I.1 * J.1) = ⊥ := by
      rw [ideal_mul_eq_bot_iff_le_annihilator]
      exact hKJ.symm.le
    have h2 : (I.1 * J.1) * (I.1 * J.1) = ⊥ := eq_bot_iff.mpr
      ((Ideal.mul_mono_left Ideal.mul_le_right).trans h1.le)
    exact hsq_ne (I.1 * J.1) hIJ h2
  have hKI : K * I.1 ≠ ⊥ := by
    intro hbot
    rw [ideal_mul_eq_bot_iff_le_annihilator] at hbot
    have heq : (I.1 * J.1).annihilator = I.1.annihilator :=
      le_antisymm hbot (Submodule.annihilator_mono Ideal.mul_le_left)
    exact absurd hadj ((not_annihilatorIdealGraph_adj_iff hadj.ne).mpr (Or.inl heq))
  have hKJ : K * J.1 ≠ ⊥ := by
    intro hbot
    rw [ideal_mul_eq_bot_iff_le_annihilator] at hbot
    have heq : (I.1 * J.1).annihilator = J.1.annihilator :=
      le_antisymm hbot (Submodule.annihilator_mono Ideal.mul_le_right)
    exact absurd hadj ((not_annihilatorIdealGraph_adj_iff hadj.ne).mpr (Or.inr heq))
  obtain ⟨hK, hIK, hKJ', hnIK, hnKJ⟩ :=
    exists_path_and_triangle_of_adj_not_annihilating hadj hnadj le_rfl hneI hneJ hKI hKJ
  let Kv : AnnihilatingIdealVertex R := ⟨K, hK⟩
  refine ⟨egirth_eq_three_of_triangle hIK hKJ' hadj.symm, I, J, Kv,
    hadj.ne, hKJ'.symm.ne, hIK.ne, hadj, hKJ'.symm, hIK, hnadj, fun h ↦ hnKJ h.symm, hnIK⟩

end ReducedRings

section Examples

private lemma zmod_ideal_eq_span_generator {n : ℕ} (I : Ideal (ZMod n)) :
    ∃ x : ZMod n, I = Ideal.span {x} := by
  let f : ℤ →+* ZMod n := Int.castRingHom (ZMod n)
  have hmap : (I.comap f).map f = I :=
    Ideal.map_comap_of_surjective f (ZMod.ringHom_surjective f) I
  let g : ℤ := Submodule.IsPrincipal.generator (I.comap f)
  have hspan : I.comap f = Ideal.span {g} :=
    (Submodule.IsPrincipal.span_singleton_generator (I.comap f)).symm
  refine ⟨f g, ?_⟩
  rw [← hmap, hspan, Ideal.map_span, Set.image_singleton]

private lemma span_singleton_eq_top_of_isUnit {R : Type*} [CommRing R] {x : R}
    (hx : IsUnit x) : Ideal.span {x} = ⊤ :=
  Ideal.span_singleton_eq_top.mpr hx

private lemma span_singleton_mul_unit {R : Type*} [CommRing R] (u x : R) (hu : IsUnit u) :
    Ideal.span {u * x} = Ideal.span {x} := by
  let uinv : R := ↑hu.unit⁻¹
  refine le_antisymm
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr
      ⟨u, mul_comm u x⟩)))
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr
      ⟨uinv, by calc x = uinv * (u * x) := by rw [← mul_assoc]; simp [uinv]
        _ = (u * x) * uinv := mul_comm _ _⟩)))

private lemma zmod16_ideal_cases (I : Ideal (ZMod 16)) :
    I = ⊥ ∨ I = Ideal.span {(2 : ZMod 16)} ∨ I = Ideal.span {(4 : ZMod 16)} ∨
      I = Ideal.span {(8 : ZMod 16)} ∨ I = ⊤ := by
  obtain ⟨x, rfl⟩ := zmod_ideal_eq_span_generator I
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 16 ∧ (k : ZMod 16) = x :=
    ⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
  interval_cases k <;> first
    | exact Or.inl Ideal.span_singleton_zero
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (span_singleton_eq_top_of_isUnit (by decide)))))
    | exact Or.inr (Or.inl ((congrArg (fun z ↦ Ideal.span {z})
        (by decide : ((6 : ℕ) : ZMod 16) = 3 * 2)).trans
          (span_singleton_mul_unit 3 2 (by decide))))
    | exact Or.inr (Or.inl ((congrArg (fun z ↦ Ideal.span {z})
        (by decide : ((10 : ℕ) : ZMod 16) = 5 * 2)).trans
          (span_singleton_mul_unit 5 2 (by decide))))
    | exact Or.inr (Or.inr (Or.inl ((congrArg (fun z ↦ Ideal.span {z})
        (by decide : ((12 : ℕ) : ZMod 16) = 3 * 4)).trans
          (span_singleton_mul_unit 3 4 (by decide)))))
    | exact Or.inr (Or.inl ((congrArg (fun z ↦ Ideal.span {z})
        (by decide : ((14 : ℕ) : ZMod 16) = 7 * 2)).trans
          (span_singleton_mul_unit 7 2 (by decide))))

private lemma zmod16_dvd_two_of_mul_eq_zero :
    ∀ x y : ZMod 16, y ≠ 0 → x * y = 0 → ∃ r : ZMod 16, x = 2 * r := by decide

/-- Concrete non-reduced witness on `ZMod 16`: `|𝔸(ZMod 16)*| = 3`, `A_I(ZMod 16) = ⊤` (`K_3`),
`𝔸𝔾(ZMod 16) ≃g K_{1, 2}` (a star graph), `gr(A_I(ZMod 16)) = 3`, and the nonzero proper ideals
`m = Z(ZMod 16) = (2)`, `m^2 = (4)`, `m^3 = (8)` (`m^4 = ⊥`) satisfy that `m -- m^2` is an edge of
`A_I(ZMod 16)` outside `𝔸𝔾(ZMod 16)` whose unique path of length `2` in `A_I(ZMod 16)` is
`m -- m^3 -- m^2`, which also lies in `𝔸𝔾(ZMod 16)`. -/
theorem example_zmod16 :
    ¬ IsReduced (ZMod 16) ∧
      ENat.card (AnnihilatingIdealVertex (ZMod 16)) = 3 ∧
      annihilatorIdealGraph (ZMod 16) = ⊤ ∧
      Nonempty (annihilatingIdealGraph (ZMod 16) ≃g completeBipartiteGraph Unit (Fin 2)) ∧
      IsStarGraph (annihilatingIdealGraph (ZMod 16)) ∧
      annihilatorIdealGraph (ZMod 16) ≠ annihilatingIdealGraph (ZMod 16) ∧
      (annihilatorIdealGraph (ZMod 16)).egirth = 3 ∧
      ∃ m m2 m3 : AnnihilatingIdealVertex (ZMod 16),
        m.1 = Ideal.span {(2 : ZMod 16)} ∧
        (m.1 : Set (ZMod 16)) = zeroDivisors (ZMod 16) ∧
        m2.1 = m.1 ^ 2 ∧
        m3.1 = m.1 ^ 3 ∧
        m.1 ^ 4 = ⊥ ∧
        (annihilatorIdealGraph (ZMod 16)).Adj m m2 ∧
        ¬ (annihilatingIdealGraph (ZMod 16)).Adj m m2 ∧
        (annihilatingIdealGraph (ZMod 16)).Adj m m3 ∧
        (annihilatingIdealGraph (ZMod 16)).Adj m3 m2 ∧
        ∀ K : AnnihilatingIdealVertex (ZMod 16),
          ((annihilatorIdealGraph (ZMod 16)).Adj m K ∧
            (annihilatorIdealGraph (ZMod 16)).Adj K m2) ↔ K = m3 := by
  classical
  have hnred : ¬ IsReduced (ZMod 16) := fun h ↦
    absurd (IsNilpotent.eq_zero (R := ZMod 16) ⟨2, by decide⟩ : (4 : ZMod 16) = 0) (by decide)
  let I₁ : Ideal (ZMod 16) := Ideal.span {2}
  let I₂ : Ideal (ZMod 16) := Ideal.span {4}
  let I₃ : Ideal (ZMod 16) := Ideal.span {8}
  have h1mem : I₁ ∈ nonzeroAnnihilatingIdeals (ZMod 16) :=
    span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr ⟨by decide, 8, by decide, by decide⟩
  have h2mem : I₂ ∈ nonzeroAnnihilatingIdeals (ZMod 16) :=
    span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr ⟨by decide, 4, by decide, by decide⟩
  have h3mem : I₃ ∈ nonzeroAnnihilatingIdeals (ZMod 16) :=
    span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr ⟨by decide, 2, by decide, by decide⟩
  let v₁ : AnnihilatingIdealVertex (ZMod 16) := ⟨I₁, h1mem⟩
  let v₂ : AnnihilatingIdealVertex (ZMod 16) := ⟨I₂, h2mem⟩
  let v₃ : AnnihilatingIdealVertex (ZMod 16) := ⟨I₃, h3mem⟩
  have hnot_mem : ∀ a b : ZMod 16, (∀ k : ℕ, k < 16 → b * (k : ZMod 16) ≠ a) →
      Ideal.span {a} ≠ Ideal.span {b} := fun a b hne hsub ↦ by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hsub ▸ Ideal.mem_span_singleton_self a)
    exact hne r.val (ZMod.val_lt r) (by simpa [ZMod.natCast_zmod_val] using hr.symm)
  have h12_ne : v₁ ≠ v₂ := fun h ↦
    hnot_mem 2 4 (fun k hk ↦ by interval_cases k <;> decide) (congrArg Subtype.val h)
  have h13_ne : v₁ ≠ v₃ := fun h ↦
    hnot_mem 2 8 (fun k hk ↦ by interval_cases k <;> decide) (congrArg Subtype.val h)
  have h23_ne : v₂ ≠ v₃ := fun h ↦
    hnot_mem 4 8 (fun k hk ↦ by interval_cases k <;> decide) (congrArg Subtype.val h)
  have huniv : ∀ v : AnnihilatingIdealVertex (ZMod 16), v = v₁ ∨ v = v₂ ∨ v = v₃ := fun v ↦ by
    rcases zmod16_ideal_cases v.1 with hbot | h1 | h2 | h3 | htop
    · exact absurd hbot v.2.1
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Or.inl (Subtype.ext h2))
    · exact Or.inr (Or.inr (Subtype.ext h3))
    · exact absurd htop (ne_top_of_mem_nonzeroAnnihilatingIdeals v.2)
  have hm13 : I₁ * I₃ = ⊥ := by
    rw [Ideal.span_singleton_mul_span_singleton, show (2 : ZMod 16) * 8 = 0 from by decide,
      Ideal.span_singleton_zero]
  have hm23 : I₂ * I₃ = ⊥ := by
    rw [Ideal.span_singleton_mul_span_singleton, show (4 : ZMod 16) * 8 = 0 from by decide,
      Ideal.span_singleton_zero]
  have hm12 : I₁ * I₂ ≠ ⊥ := by
    rw [Ideal.span_singleton_mul_span_singleton, show (2 : ZMod 16) * 4 = 8 from by decide,
      ne_eq, Ideal.span_singleton_eq_bot]; decide
  have hadj13 : (annihilatingIdealGraph (ZMod 16)).Adj v₁ v₃ :=
    annihilatingIdealGraph_adj.mpr ⟨h13_ne, hm13⟩
  have hadj23_ag : (annihilatingIdealGraph (ZMod 16)).Adj v₂ v₃ :=
    annihilatingIdealGraph_adj.mpr ⟨h23_ne, hm23⟩
  have hnadj12 : ¬ (annihilatingIdealGraph (ZMod 16)).Adj v₁ v₂ :=
    fun h ↦ hm12 (annihilatingIdealGraph_adj.mp h).2
  let isoK12 : annihilatingIdealGraph (ZMod 16) ≃g completeBipartiteGraph Unit (Fin 2) :=
    { toFun := fun v ↦ if v = v₃ then Sum.inl () else if v = v₁ then Sum.inr 0 else Sum.inr 1
      invFun := Sum.elim (fun _ ↦ v₃) (fun i ↦ if i = 0 then v₁ else v₂)
      left_inv := fun v ↦ by
        rcases huniv v with rfl | rfl | rfl <;> simp [h13_ne, h23_ne, h12_ne.symm]
      right_inv := fun x ↦ by
        rcases x with ⟨⟩ | i
        · simp
        · fin_cases i <;> simp [h13_ne, h23_ne, h12_ne.symm]
      map_rel_iff' := fun {u w} ↦ by
        rcases huniv u with rfl | rfl | rfl <;> rcases huniv w with rfl | rfl | rfl <;> dsimp
        · exact iff_of_false (by simp [h13_ne]) (@SimpleGraph.irrefl _ _ _)
        · exact iff_of_false (by simp [h13_ne, h23_ne, h12_ne.symm]) hnadj12
        · exact iff_of_true (by simp [h13_ne]) hadj13
        · exact iff_of_false (by simp [h13_ne, h23_ne, h12_ne.symm]) (fun h ↦ hnadj12 h.symm)
        · exact iff_of_false (by simp [h23_ne, h12_ne.symm]) (@SimpleGraph.irrefl _ _ _)
        · exact iff_of_true (by simp [h23_ne, h12_ne.symm]) hadj23_ag
        · exact iff_of_true (by simp [h13_ne]) hadj13.symm
        · exact iff_of_true (by simp [h23_ne, h12_ne.symm]) hadj23_ag.symm
        · exact iff_of_false (by simp) (@SimpleGraph.irrefl _ _ _) }
  have hstar : IsStarGraph (annihilatingIdealGraph (ZMod 16)) :=
    (isStarGraph_iff_exists_iso_completeBipartiteGraph _).mpr ⟨Fin 2, ⟨isoK12⟩⟩
  have hcard : ENat.card (AnnihilatingIdealVertex (ZMod 16)) = 3 :=
    (ENat.card_congr isoK12.toEquiv).trans (by rw [ENat.card_eq_coe_fintype_card]; rfl)
  have hadj12 : (annihilatorIdealGraph (ZMod 16)).Adj v₁ v₂ := by
    refine annihilatorIdealGraph_adj.mpr ⟨h12_ne, fun heq ↦ ?_⟩
    have h2mem_mul : (2 : ZMod 16) ∈ (I₁ * I₂).annihilator := by
      rw [Submodule.mem_annihilator]
      intro x hx
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      rw [smul_eq_mul, ← mul_assoc, show (2 : ZMod 16) * (2 * 4) = 0 from by decide, zero_mul]
    rcases (heq ▸ h2mem_mul :
        (2 : ZMod 16) ∈ (I₁.annihilator : Set (ZMod 16)) ∪ (I₂.annihilator : Set (ZMod 16)))
      with h2a | h2b
    · exact absurd (Submodule.mem_annihilator.mp h2a 2 (Ideal.mem_span_singleton_self 2))
        (by decide)
    · exact absurd (Submodule.mem_annihilator.mp h2b 4 (Ideal.mem_span_singleton_self 4))
        (by decide)
  have hne_g : annihilatorIdealGraph (ZMod 16) ≠ annihilatingIdealGraph (ZMod 16) :=
    fun heq ↦ hnadj12 (heq ▸ hadj12)
  have hadj23 : (annihilatorIdealGraph (ZMod 16)).Adj v₂ v₃ :=
    annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj hadj23_ag
  have hadj31 : (annihilatorIdealGraph (ZMod 16)).Adj v₃ v₁ :=
    annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj hadj13.symm
  have htop_ai : annihilatorIdealGraph (ZMod 16) = ⊤ := by
    ext u w
    rw [SimpleGraph.top_adj]
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    rcases huniv u with rfl | rfl | rfl <;> rcases huniv w with rfl | rfl | rfl <;> first
      | exact absurd rfl hne | exact hadj12 | exact hadj12.symm
      | exact hadj23 | exact hadj23.symm | exact hadj31 | exact hadj31.symm
  have hmZ : (v₁.1 : Set (ZMod 16)) = zeroDivisors (ZMod 16) :=
    Set.Subset.antisymm (fun _ hx ↦ mem_zeroDivisors_of_mem_nonzeroAnnihilatingIdeals h1mem hx)
      fun x ⟨y, hy0, hxy⟩ ↦
        Ideal.mem_span_singleton.mpr (zmod16_dvd_two_of_mul_eq_zero x y hy0 hxy)
  have hm2_eq : v₂.1 = v₁.1 ^ 2 := by
    change Ideal.span {(4 : ZMod 16)} = Ideal.span {(2 : ZMod 16)} ^ 2
    rw [Ideal.span_singleton_pow]; rfl
  have hm3_eq : v₃.1 = v₁.1 ^ 3 := by
    change Ideal.span {(8 : ZMod 16)} = Ideal.span {(2 : ZMod 16)} ^ 3
    rw [Ideal.span_singleton_pow]; rfl
  have hm4_eq : v₁.1 ^ 4 = ⊥ := by
    change Ideal.span {(2 : ZMod 16)} ^ 4 = ⊥
    rw [Ideal.span_singleton_pow, show (2 : ZMod 16) ^ 4 = 0 from by decide,
      Ideal.span_singleton_zero]
  refine ⟨hnred, hcard, htop_ai, ⟨isoK12⟩, hstar, hne_g,
    egirth_eq_three_of_triangle hadj12 hadj23 hadj31,
    v₁, v₂, v₃, rfl, hmZ, hm2_eq, hm3_eq, hm4_eq,
    hadj12, hnadj12, hadj13, hadj23_ag.symm, fun K ↦ ?_⟩
  rw [htop_ai]
  rcases huniv K with rfl | rfl | rfl <;> simp [h13_ne, h23_ne, h23_ne.symm]

private lemma field_ideal_eq_bot_or_top {F : Type*} [CommRing F] (hF : IsField F)
    (J : Ideal F) : J = ⊥ ∨ J = ⊤ :=
  @Ideal.eq_bot_or_top F hF.toField.toDivisionRing.toDivisionSemiring J

private def equivFourVerts {V : Type*} [DecidableEq V] (v₀ v₁ v₂ v₃ : V)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (huniv : ∀ v : V, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃) : Fin 4 ≃ V where
  toFun | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  invFun v := if v = v₀ then 0 else if v = v₁ then 1 else if v = v₂ then 2 else 3
  left_inv i := by
    fin_cases i <;> simp [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  right_inv v := by
    rcases huniv v with rfl | rfl | rfl | rfl <;>
      simp [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]

private lemma isoFin4_of_four_verts {V : Type*} {G : SimpleGraph V} {H : SimpleGraph (Fin 4)}
    (hH_irrefl : ∀ i : Fin 4, ¬ H.Adj i i) {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (huniv : ∀ v : V, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃)
    (ha01 : G.Adj v₀ v₁) (ha12 : G.Adj v₁ v₂) (ha23 : G.Adj v₂ v₃)
    (hn02 : ¬ G.Adj v₀ v₂) (hn13 : ¬ G.Adj v₁ v₃)
    (hH01 : H.Adj 0 1) (hH12 : H.Adj 1 2) (hH23 : H.Adj 2 3)
    (hHn02 : ¬ H.Adj 0 2) (hHn13 : ¬ H.Adj 1 3)
    (h03_iff : H.Adj 0 3 ↔ G.Adj v₀ v₃) : Nonempty (G ≃g H) := by
  classical
  refine ⟨SimpleGraph.Iso.symm ⟨equivFourVerts v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 huniv, ?_⟩⟩
  intro a b
  fin_cases a <;> fin_cases b <;> dsimp <;> first
    | exact iff_of_false (@SimpleGraph.irrefl _ G _) (hH_irrefl _)
    | exact iff_of_true ha01 hH01 | exact iff_of_true ha01.symm hH01.symm
    | exact iff_of_true ha12 hH12 | exact iff_of_true ha12.symm hH12.symm
    | exact iff_of_true ha23 hH23 | exact iff_of_true ha23.symm hH23.symm
    | exact iff_of_false hn02 hHn02
    | exact iff_of_false (fun h ↦ hn02 h.symm) (fun h ↦ hHn02 h.symm)
    | exact iff_of_false hn13 hHn13
    | exact iff_of_false (fun h ↦ hn13 h.symm) (fun h ↦ hHn13 h.symm)
    | exact h03_iff.symm | exact (G.adj_comm v₃ v₀).trans (h03_iff.symm.trans (H.adj_comm 0 3))

/-- For a field `F` and a commutative ring `S` with a unique nonzero proper ideal `I`, the four
nonzero annihilating ideals `I₁ = F × ⊥`, `I₂ = F × I`, `I₃ = ⊥ × I`, `I₄ = ⊥ × S` satisfy
that `I₂ -- I₄` is an edge of `A_I(F × S)` outside `𝔸𝔾(F × S)` with no path of length `2`
between them, while `𝔸𝔾(F × S) ≃g P_4` and `A_I(F × S) ≃g C_4`. -/
theorem prodFieldUniqueIdeal_graphs {F : Type*} {S : Type*} [CommRing F] (hF : IsField F)
    [CommRing S] (hS : HasUniqueNonzeroProperIdeal S) :
    (∃ I : Ideal S, I ≠ ⊥ ∧ I ≠ ⊤ ∧
      ∃ h₁ : Ideal.prod (⊤ : Ideal F) (⊥ : Ideal S) ∈ nonzeroAnnihilatingIdeals (F × S),
      ∃ h₂ : Ideal.prod (⊤ : Ideal F) I ∈ nonzeroAnnihilatingIdeals (F × S),
      ∃ h₃ : Ideal.prod (⊥ : Ideal F) I ∈ nonzeroAnnihilatingIdeals (F × S),
      ∃ h₄ : Ideal.prod (⊥ : Ideal F) (⊤ : Ideal S) ∈ nonzeroAnnihilatingIdeals (F × S),
        let I₁ : AnnihilatingIdealVertex (F × S) := ⟨Ideal.prod ⊤ ⊥, h₁⟩
        let I₂ : AnnihilatingIdealVertex (F × S) := ⟨Ideal.prod ⊤ I, h₂⟩
        let I₃ : AnnihilatingIdealVertex (F × S) := ⟨Ideal.prod ⊥ I, h₃⟩
        let I₄ : AnnihilatingIdealVertex (F × S) := ⟨Ideal.prod ⊥ ⊤, h₄⟩
        I₁ ≠ I₂ ∧ I₁ ≠ I₃ ∧ I₁ ≠ I₄ ∧ I₂ ≠ I₃ ∧ I₂ ≠ I₄ ∧ I₃ ≠ I₄ ∧
        (annihilatorIdealGraph (F × S)).Adj I₂ I₄ ∧
        ¬ (annihilatingIdealGraph (F × S)).Adj I₂ I₄ ∧
        ¬ ∃ K, (annihilatorIdealGraph (F × S)).Adj I₂ K ∧
          (annihilatorIdealGraph (F × S)).Adj K I₄) ∧
      IsPathFour (annihilatingIdealGraph (F × S)) ∧
      IsCycleFour (annihilatorIdealGraph (F × S)) := by
  classical
  obtain ⟨I, ⟨hI0, hItop, hII, hIann⟩, _⟩ := hasUniqueNonzeroProperIdeal_sq_eq_bot hS
  obtain ⟨I', _, huniqS⟩ := hS
  have huniq' : ∀ J : Ideal S, J ≠ ⊥ → J ≠ ⊤ → J = I := fun J hJ0 hJtop ↦
    (huniqS J ⟨hJ0, hJtop⟩).trans (huniqS I ⟨hI0, hItop⟩).symm
  have htopF : (⊤ : Ideal F) ≠ ⊥ := fun h ↦ by
    have h1 : (1 : F) = 0 := Ideal.mem_bot.mp (h ▸ Submodule.mem_top)
    obtain ⟨x, y, hxy⟩ := hF.exists_pair_ne
    have hx0 : x = 0 := by have h' := congrArg (· * x) h1; rwa [one_mul, zero_mul] at h'
    have hy0 : y = 0 := by have h' := congrArg (· * y) h1; rwa [one_mul, zero_mul] at h'
    exact hxy (hx0.trans hy0.symm)
  have htopS : (⊤ : Ideal S) ≠ ⊥ := fun h ↦
    hI0 (eq_bot_iff.mpr (le_top.trans (eq_bot_iff.mp h)))
  have hmem_prod : ∀ A : Ideal F, ∀ B : Ideal S,
      (A ≠ ⊥ ∨ B ≠ ⊥) → (A.annihilator ≠ ⊥ ∨ B.annihilator ≠ ⊥) →
      Ideal.prod A B ∈ nonzeroAnnihilatingIdeals (F × S) := fun A B h1 h2 ↦
    ⟨by rw [ne_eq, Ideal.prod_eq_bot_iff, not_and_or]; exact h1,
     by rw [annihilator_prod, ne_eq, Ideal.prod_eq_bot_iff, not_and_or]; exact h2⟩
  have h₁ : Ideal.prod (⊤ : Ideal F) (⊥ : Ideal S) ∈ nonzeroAnnihilatingIdeals (F × S) :=
    hmem_prod ⊤ ⊥ (Or.inl htopF)
      (Or.inr (by rw [Submodule.annihilator_bot]; exact htopS))
  have h₂ : Ideal.prod (⊤ : Ideal F) I ∈ nonzeroAnnihilatingIdeals (F × S) :=
    hmem_prod ⊤ I (Or.inl htopF) (Or.inr (by rw [hIann]; exact hI0))
  have h₃ : Ideal.prod (⊥ : Ideal F) I ∈ nonzeroAnnihilatingIdeals (F × S) :=
    hmem_prod ⊥ I (Or.inr hI0) (Or.inl (by rw [Submodule.annihilator_bot]; exact htopF))
  have h₄ : Ideal.prod (⊥ : Ideal F) (⊤ : Ideal S) ∈ nonzeroAnnihilatingIdeals (F × S) :=
    hmem_prod ⊥ ⊤ (Or.inr htopS) (Or.inl (by rw [Submodule.annihilator_bot]; exact htopF))
  let I₁ : AnnihilatingIdealVertex (F × S) := ⟨Ideal.prod ⊤ ⊥, h₁⟩
  let I₂ : AnnihilatingIdealVertex (F × S) := ⟨Ideal.prod ⊤ I, h₂⟩
  let I₃ : AnnihilatingIdealVertex (F × S) := ⟨Ideal.prod ⊥ I, h₃⟩
  let I₄ : AnnihilatingIdealVertex (F × S) := ⟨Ideal.prod ⊥ ⊤, h₄⟩
  have h12 : I₁ ≠ I₂ := fun h ↦ hI0 ((Ideal.prod_inj.mp (congrArg Subtype.val h)).2.symm)
  have h13 : I₁ ≠ I₃ := fun h ↦ htopF ((Ideal.prod_inj.mp (congrArg Subtype.val h)).1)
  have h14 : I₁ ≠ I₄ := fun h ↦ htopF ((Ideal.prod_inj.mp (congrArg Subtype.val h)).1)
  have h23 : I₂ ≠ I₃ := fun h ↦ htopF ((Ideal.prod_inj.mp (congrArg Subtype.val h)).1)
  have h24 : I₂ ≠ I₄ := fun h ↦ htopF ((Ideal.prod_inj.mp (congrArg Subtype.val h)).1)
  have h34 : I₃ ≠ I₄ := fun h ↦ hItop ((Ideal.prod_inj.mp (congrArg Subtype.val h)).2)
  have huniv : ∀ v : AnnihilatingIdealVertex (F × S), v = I₁ ∨ v = I₂ ∨ v = I₃ ∨ v = I₄ := by
    intro v
    have hv_prod := Ideal.ideal_prod_eq v.1
    set A := v.1.map (RingHom.fst F S)
    set B := v.1.map (RingHom.snd F S)
    have hA : A = ⊥ ∨ A = ⊤ := field_ideal_eq_bot_or_top hF A
    have hB : B = ⊥ ∨ B = I ∨ B = ⊤ := by
      by_cases hB0 : B = ⊥
      · exact Or.inl hB0
      · exact (eq_or_ne B ⊤).elim (Or.inr ∘ Or.inr) fun hBtop ↦ Or.inr (Or.inl (huniq' B hB0 hBtop))
    rcases hA with hA | hA <;> rcases hB with hB | hB | hB
    · exact absurd (by rw [hv_prod, hA, hB, Ideal.prod_bot_bot]) v.2.1
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext (by rw [hv_prod, hA, hB]))))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext (by rw [hv_prod, hA, hB]))))
    · exact Or.inl (Subtype.ext (by rw [hv_prod, hA, hB]))
    · exact Or.inr (Or.inl (Subtype.ext (by rw [hv_prod, hA, hB])))
    · exact absurd (by rw [hv_prod, hA, hB, Ideal.prod_top_top])
        (ne_top_of_mem_nonzeroAnnihilatingIdeals v.2)
  have hag_13 : (annihilatingIdealGraph (F × S)).Adj I₁ I₃ := annihilatingIdealGraph_adj.mpr
    ⟨h13, by
      change Ideal.prod ⊤ ⊥ * Ideal.prod ⊥ I = ⊥
      rw [prod_mul, Ideal.mul_bot, Ideal.bot_mul, Ideal.prod_bot_bot]⟩
  have hag_14 : (annihilatingIdealGraph (F × S)).Adj I₁ I₄ := annihilatingIdealGraph_adj.mpr
    ⟨h14, by
      change Ideal.prod ⊤ ⊥ * Ideal.prod ⊥ ⊤ = ⊥
      rw [prod_mul, Ideal.mul_bot, Ideal.bot_mul, Ideal.prod_bot_bot]⟩
  have hag_23 : (annihilatingIdealGraph (F × S)).Adj I₂ I₃ := annihilatingIdealGraph_adj.mpr
    ⟨h23, by
      change Ideal.prod ⊤ I * Ideal.prod ⊥ I = ⊥
      rw [prod_mul, Ideal.mul_bot, hII, Ideal.prod_bot_bot]⟩
  have hag_12 : ¬ (annihilatingIdealGraph (F × S)).Adj I₁ I₂ := fun h ↦ htopF <| by
    have hm : Ideal.prod (⊤ : Ideal F) (⊥ : Ideal S) * Ideal.prod ⊤ I = ⊥ := h.2
    rw [prod_mul, Ideal.top_mul, Ideal.bot_mul, Ideal.prod_eq_bot_iff] at hm; exact hm.1
  have hag_24 : ¬ (annihilatingIdealGraph (F × S)).Adj I₂ I₄ := fun h ↦ hI0 <| by
    have hm : Ideal.prod (⊤ : Ideal F) I * Ideal.prod ⊥ ⊤ = ⊥ := h.2
    rw [prod_mul, Ideal.mul_bot, Ideal.mul_top, Ideal.prod_eq_bot_iff] at hm; exact hm.2
  have hag_34 : ¬ (annihilatingIdealGraph (F × S)).Adj I₃ I₄ := fun h ↦ hI0 <| by
    have hm : Ideal.prod (⊥ : Ideal F) I * Ideal.prod ⊥ ⊤ = ⊥ := h.2
    rw [prod_mul, Ideal.bot_mul, Ideal.mul_top, Ideal.prod_eq_bot_iff] at hm; exact hm.2
  have hai_12 : ¬ (annihilatorIdealGraph (F × S)).Adj I₁ I₂ :=
    (not_annihilatorIdealGraph_adj_iff h12).mpr <| Or.inl <| by
      change (Ideal.prod (⊤ : Ideal F) (⊥ : Ideal S) * Ideal.prod ⊤ I).annihilator = _
      rw [prod_mul, Ideal.top_mul, Ideal.bot_mul]
  have hai_34 : ¬ (annihilatorIdealGraph (F × S)).Adj I₃ I₄ :=
    (not_annihilatorIdealGraph_adj_iff h34).mpr <| Or.inl <| by
      change (Ideal.prod (⊥ : Ideal F) I * Ideal.prod ⊥ ⊤).annihilator = _
      rw [prod_mul, Ideal.bot_mul, Ideal.mul_top]
  have hai_24 : (annihilatorIdealGraph (F × S)).Adj I₂ I₄ := by
    refine annihilatorIdealGraph_adj.mpr ⟨h24, ?_⟩
    change ((Ideal.prod (⊤ : Ideal F) I * Ideal.prod (⊥ : Ideal F) (⊤ : Ideal S)).annihilator :
      Set (F × S)) ≠
      ((Ideal.prod (⊤ : Ideal F) I).annihilator : Set (F × S)) ∪
        ((Ideal.prod (⊥ : Ideal F) (⊤ : Ideal S)).annihilator : Set (F × S))
    have hann_top_F : (⊤ : Ideal F).annihilator = ⊥ := eq_bot_iff.mpr fun x hx ↦
      Ideal.mem_bot.mpr (by simpa using Submodule.mem_annihilator.mp hx 1 Submodule.mem_top)
    have hann_top_S : (⊤ : Ideal S).annihilator = ⊥ := eq_bot_iff.mpr fun x hx ↦
      Ideal.mem_bot.mpr (by simpa using Submodule.mem_annihilator.mp hx 1 Submodule.mem_top)
    have hann_bot_F : (⊥ : Ideal F).annihilator = ⊤ := eq_top_iff.mpr fun x _ ↦
      Submodule.mem_annihilator.mpr fun y hy ↦ by rw [Ideal.mem_bot.mp hy, smul_zero]
    rw [prod_mul, Ideal.mul_bot, Ideal.mul_top, annihilator_prod, annihilator_prod,
      annihilator_prod, hann_bot_F, hann_top_F, hann_top_S, hIann]
    intro heq
    obtain ⟨s, hs, hs0⟩ := (Submodule.ne_bot_iff _).mp hI0
    have hmem : (1, s) ∈ (Ideal.prod (⊤ : Ideal F) I : Set (F × S)) := ⟨Submodule.mem_top, hs⟩
    rw [heq, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe, Ideal.mem_prod, Ideal.mem_prod]
      at hmem
    rcases hmem with ⟨h1bot, _⟩ | ⟨_, hsbot⟩
    · exact htopF (eq_top_iff.mpr (fun x _ ↦ by
        have h10 : (1 : F) = 0 := Ideal.mem_bot.mp h1bot
        have hx0 : x = 0 := by have h' := congrArg (· * x) h10; rwa [one_mul, zero_mul] at h'
        exact Ideal.mem_bot.mpr hx0)).symm
    · exact hs0 (Ideal.mem_bot.mp hsbot)
  have hno2 : ¬ ∃ K, (annihilatorIdealGraph (F × S)).Adj I₂ K ∧
      (annihilatorIdealGraph (F × S)).Adj K I₄ := fun ⟨K, h2K, hK4⟩ ↦ by
    rcases huniv K with rfl | rfl | rfl | rfl
    · exact hai_12 h2K.symm
    · exact h2K.ne rfl
    · exact hai_34 hK4
    · exact hK4.ne rfl
  have huniv' : ∀ v : AnnihilatingIdealVertex (F × S), v = I₄ ∨ v = I₁ ∨ v = I₃ ∨ v = I₂ :=
    fun v ↦ (huniv v).elim (fun h ↦ Or.inr (Or.inl h))
      (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inr (Or.inr h)))
        (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inr (Or.inl h))) Or.inl))
  have hisPath : IsPathFour (annihilatingIdealGraph (F × S)) :=
    isoFin4_of_four_verts (fun _ ↦ @SimpleGraph.irrefl _ _ _)
      h14.symm h34.symm h24.symm h13 h12 h23.symm huniv'
      hag_14.symm hag_13 hag_23.symm (fun h ↦ hag_34 h.symm) hag_12
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (iff_of_false (by decide) (fun h ↦ hag_24 h.symm))
  have hisCycle : IsCycleFour (annihilatorIdealGraph (F × S)) :=
    isoFin4_of_four_verts (fun _ ↦ @SimpleGraph.irrefl _ _ _)
      h14.symm h34.symm h24.symm h13 h12 h23.symm huniv'
      (annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj hag_14.symm)
      (annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj hag_13)
      (annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj hag_23.symm)
      (fun h ↦ hai_34 h.symm) hai_12
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (iff_of_true (by decide) hai_24.symm)
  exact ⟨⟨I, hI0, hItop, h₁, h₂, h₃, h₄, h12, h13, h14, h23, h24, h34, hai_24, hag_24, hno2⟩,
    hisPath, hisCycle⟩

/-- Concrete product witness on `ZMod 2 × ZMod 4`: `ZMod 2` is a field, `ZMod 4` has a unique
nonzero proper ideal, `𝔸𝔾(ZMod 2 × ZMod 4) ≃g P_4`, `A_I(ZMod 2 × ZMod 4) ≃g C_4`, and
`gr(A_I(ZMod 2 × ZMod 4)) = 4`. -/
theorem example_zmod2_prod_zmod4 :
    IsField (ZMod 2) ∧
      HasUniqueNonzeroProperIdeal (ZMod 4) ∧
      IsPathFour (annihilatingIdealGraph (ZMod 2 × ZMod 4)) ∧
      IsCycleFour (annihilatorIdealGraph (ZMod 2 × ZMod 4)) ∧
      (annihilatorIdealGraph (ZMod 2 × ZMod 4)).egirth = 4 := by
  have hF : IsField (ZMod 2) := Field.toIsField (ZMod 2)
  have hS : HasUniqueNonzeroProperIdeal (ZMod 4) := by
    refine ⟨Ideal.span {(2 : ZMod 4)}, ⟨by rw [ne_eq, Ideal.span_singleton_eq_bot]; decide,
      by rw [ne_eq, Ideal.span_singleton_eq_top]; decide⟩, fun J ⟨hJ0, hJtop⟩ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := zmod_ideal_eq_span_generator J
    obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 4 ∧ (k : ZMod 4) = x :=
      ⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
    interval_cases k <;> first
      | exact absurd Ideal.span_singleton_zero hJ0
      | exact absurd (span_singleton_eq_top_of_isUnit (by decide)) hJtop
      | rfl
  obtain ⟨_, hisPath, hisCycle⟩ := prodFieldUniqueIdeal_graphs (F := ZMod 2) (S := ZMod 4) hF hS
  exact ⟨hF, hS, hisPath, hisCycle, isCycleFour_egirth_eq_four hisCycle⟩

end Examples

section GirthFourCharacterization

private lemma mem_mul_span_singleton {S : Type*} [CommRing S] (M : Ideal S) (x y : S)
    (hy : y ∈ M * Ideal.span {x}) : ∃ m ∈ M, y = m * x := by
  refine Submodule.mul_induction_on hy (fun m hm z hz ↦ ?_) (fun a b ha hb ↦ ?_)
  · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hz
    exact ⟨m * r, M.mul_mem_right r hm, by ring⟩
  · obtain ⟨m₁, hm₁, rfl⟩ := ha
    obtain ⟨m₂, hm₂, rfl⟩ := hb
    exact ⟨m₁ + m₂, M.add_mem hm₁ hm₂, by ring⟩

private lemma span_mem_of_sum_span {R : Type*} [CommRing R] (A B : Ideal R)
    (hAB_disj : A ⊓ B = ⊥) {a b x : R} (ha : a ∈ A) (hb : b ∈ B) (hx : x ∈ A)
    (hmem : x + b ∈ Ideal.span {a + b}) : x ∈ Ideal.span {a} := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  have heq : (r - 1) * b = x - r * a := by
    have hsub : (x + b) - (a + b) * r = 0 := sub_eq_zero.mpr hr
    calc (r - 1) * b = (x - r * a) - ((x + b) - (a + b) * r) := by ring
      _ = x - r * a := by rw [hsub, sub_zero]
  have hL : (r - 1) * b ∈ B := B.mul_mem_left (r - 1) hb
  have hR : x - r * a ∈ A := A.sub_mem hx (A.mul_mem_left r ha)
  have hbot : x - r * a = 0 := Ideal.mem_bot.mp (hAB_disj ▸ Ideal.mem_inf.mpr ⟨hR, heq ▸ hL⟩)
  rw [Ideal.mem_span_singleton]
  exact ⟨r, (sub_eq_zero.mp hbot).trans (mul_comm r a)⟩

private lemma principal_and_minimal_of_sum_span {R : Type*} [CommRing R]
    (A B J : Ideal R) (hAB_disj : A ⊓ B = ⊥) {a₀ b₀ : R}
    (ha₀ : a₀ ∈ A) (ha₀0 : a₀ ≠ 0) (hb₀ : b₀ ∈ B)
    (hsum : ∀ x ∈ A, x ≠ 0 → Ideal.span {x + b₀} = J) :
    A = Ideal.span {a₀} ∧ ∀ K : Ideal R, K ≤ A → K = ⊥ ∨ K = A := by
  have hA_span : A = Ideal.span {a₀} := by
    apply le_antisymm _ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha₀))
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · exact span_mem_of_sum_span A B hAB_disj ha₀ hb₀ hx
        (hsum a₀ ha₀ ha₀0 ▸ hsum x hx hx0 ▸ Ideal.mem_span_singleton_self (x + b₀))
  refine ⟨hA_span, fun K hKA ↦ ?_⟩
  by_cases hK0 : K = ⊥
  · exact Or.inl hK0
  · right
    apply le_antisymm hKA
    obtain ⟨k, hk, hk0⟩ := (Submodule.ne_bot_iff _).mp hK0
    have hmem : a₀ ∈ Ideal.span {k} := span_mem_of_sum_span A B hAB_disj (hKA hk) hb₀ ha₀
      (hsum k (hKA hk) hk0 ▸ hsum a₀ ha₀ ha₀0 ▸ Ideal.mem_span_singleton_self (a₀ + b₀))
    rw [hA_span, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hk) hmem

private lemma theorem_2_5_core {R : Type u} [CommRing R] {I J : AnnihilatingIdealVertex R}
    (hne : I ≠ J) (hIJ : I.1 * J.1 ≠ ⊥)
    (hann_disj : I.1.annihilator ⊓ J.1.annihilator = ⊥)
    (hno2 : ¬ ∃ K, (annihilatorIdealGraph R).Adj I K ∧ (annihilatorIdealGraph R).Adj K J)
    (hJann : J.1 ≤ (I.1 * J.1).annihilator) :
    ∃ (F S : Type u) (_ : CommRing F) (_ : CommRing S),
      IsField F ∧ HasUniqueNonzeroProperIdeal S ∧ Nonempty (R ≃+* F × S) := by
  have hadj : (annihilatorIdealGraph R).Adj I J := by
    by_contra hnadj
    obtain ⟨K, _, _, _, _, hIK, hKJ⟩ :=
      exists_path_two_of_not_annihilatorIdealGraph_adj hne hnadj
    exact hno2 ⟨K, hIK, hKJ⟩
  have hnadj_ag : ¬ (annihilatingIdealGraph R).Adj I J :=
    fun h ↦ hIJ (annihilatingIdealGraph_adj.mp h).2
  have hIann_not : ¬ (I.1 ≤ (I.1 * J.1).annihilator) := by
    intro hIann
    let K : Ideal R := I.1 * J.1
    have hKann0 : K.annihilator ≠ ⊥ := fun h ↦ J.2.1 (eq_bot_iff.mpr (h ▸ hJann))
    let Kv : AnnihilatingIdealVertex R := ⟨K, hIJ, hKann0⟩
    have hIK_mul : I.1 * Kv.1 = ⊥ :=
      (ideal_mul_eq_bot_iff_le_annihilator I.1 K).mpr hIann
    have hKJ_mul : Kv.1 * J.1 = ⊥ := by
      rw [mul_comm, ideal_mul_eq_bot_iff_le_annihilator]
      exact hJann
    have hneIK : I ≠ Kv := fun h ↦ absurd hadj ((not_annihilatorIdealGraph_adj_iff hne).mpr
      (Or.inl (congrArg Submodule.annihilator (congrArg Subtype.val h.symm))))
    have hneKJ : Kv ≠ J := fun h ↦ absurd hadj ((not_annihilatorIdealGraph_adj_iff hne).mpr
      (Or.inr (congrArg Submodule.annihilator (congrArg Subtype.val h))))
    exact hno2 ⟨Kv,
      annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj
        (annihilatingIdealGraph_adj.mpr ⟨hneIK, hIK_mul⟩),
      annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj
        (annihilatingIdealGraph_adj.mpr ⟨hneKJ, hKJ_mul⟩)⟩
  have hspan_of_mem : ∀ x ∈ (I.1 * J.1).annihilator,
      x ∉ I.1.annihilator → x ∉ J.1.annihilator → Ideal.span {x} = J.1 := by
    intro x hx hxI hxJ
    let Kx : Ideal R := Ideal.span {x}
    have hKx_le : Kx ≤ (I.1 * J.1).annihilator :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    have hKxI : Kx * I.1 ≠ ⊥ := by
      rw [ne_eq, ideal_mul_eq_bot_iff_le_annihilator, Ideal.span_le, Set.singleton_subset_iff]
      exact hxI
    have hKxJ : Kx * J.1 ≠ ⊥ := by
      rw [ne_eq, ideal_mul_eq_bot_iff_le_annihilator, Ideal.span_le, Set.singleton_subset_iff]
      exact hxJ
    by_contra hneJ
    have hneI : Kx ≠ I.1 := fun h ↦ hIann_not (h ▸ hKx_le)
    obtain ⟨hK, hIK, hKJ, _, _⟩ :=
      exists_path_and_triangle_of_adj_not_annihilating hadj hnadj_ag hKx_le hneI hneJ hKxI hKxJ
    exact hno2 ⟨⟨Kx, hK⟩, hIK, hKJ⟩
  have hsum_span : ∀ a b : R, a ∈ I.1.annihilator → a ≠ 0 → b ∈ J.1.annihilator → b ≠ 0 →
      Ideal.span {a + b} = J.1 := by
    intro a b ha ha0 hb hb0
    have hab_ann : a + b ∈ (I.1 * J.1).annihilator :=
      (I.1 * J.1).annihilator.add_mem
        (Submodule.annihilator_mono Ideal.mul_le_left ha)
        (Submodule.annihilator_mono Ideal.mul_le_right hb)
    have habI : a + b ∉ I.1.annihilator := fun h ↦
      hb0 (Ideal.mem_bot.mp (hann_disj ▸ Ideal.mem_inf.mpr
        ⟨by simpa using I.1.annihilator.sub_mem h ha, hb⟩))
    have habJ : a + b ∉ J.1.annihilator := fun h ↦
      ha0 (Ideal.mem_bot.mp (hann_disj ▸ Ideal.mem_inf.mpr
        ⟨ha, by simpa using J.1.annihilator.sub_mem h hb⟩))
    exact hspan_of_mem (a + b) hab_ann habI habJ
  obtain ⟨a₀, ha₀, ha₀0⟩ := (Submodule.ne_bot_iff _).mp I.2.2
  obtain ⟨b₀, hb₀, hb₀0⟩ := (Submodule.ne_bot_iff _).mp J.2.2
  obtain ⟨hA_span, hA_min⟩ := principal_and_minimal_of_sum_span
    I.1.annihilator J.1.annihilator J.1 hann_disj ha₀ ha₀0 hb₀
    (fun x hx hx0 ↦ hsum_span x b₀ hx hx0 hb₀ hb₀0)
  obtain ⟨hB_span, hB_min⟩ := principal_and_minimal_of_sum_span
    J.1.annihilator I.1.annihilator J.1
    (@inf_comm (Ideal R) _ I.1.annihilator J.1.annihilator ▸ hann_disj) hb₀ hb₀0 ha₀
    (fun y hy hy0 ↦ add_comm a₀ y ▸ hsum_span a₀ y ha₀ ha₀0 hy hy0)
  have hJJ_ne : J.1 * J.1 ≠ ⊥ := by
    intro hJJ0
    have hab_mem : a₀ + b₀ ∈ J.1 :=
      hsum_span a₀ b₀ ha₀ ha₀0 hb₀ hb₀0 ▸ Ideal.mem_span_singleton_self (a₀ + b₀)
    have hab_ann : a₀ + b₀ ∈ J.1.annihilator :=
      (ideal_mul_eq_bot_iff_le_annihilator J.1 J.1).mp hJJ0 hab_mem
    have haJ : a₀ ∈ J.1.annihilator := by simpa using J.1.annihilator.sub_mem hab_ann hb₀
    exact ha₀0 (Ideal.mem_bot.mp (hann_disj ▸ Ideal.mem_inf.mpr ⟨ha₀, haJ⟩))
  have hIJJ : (I.1 * J.1) * J.1 = ⊥ := by
    rw [mul_comm (I.1 * J.1) J.1, ideal_mul_eq_bot_iff_le_annihilator]
    exact hJann
  have hJJ_eq : J.1 * J.1 = I.1.annihilator := by
    have hle : J.1 * J.1 ≤ I.1.annihilator := by
      rw [← ideal_mul_eq_bot_iff_le_annihilator, mul_comm, ← mul_assoc]
      exact hIJJ
    exact (hA_min (J.1 * J.1) hle).resolve_left hJJ_ne
  have hIJ_eq : I.1 * J.1 = J.1.annihilator :=
    (hB_min (I.1 * J.1)
      ((ideal_mul_eq_bot_iff_le_annihilator (I.1 * J.1) J.1).mp hIJJ)).resolve_left hIJ
  have hJ_eq : J.1 = I.1.annihilator ⊔ J.1.annihilator := by
    apply le_antisymm
    · conv_lhs => rw [← hsum_span a₀ b₀ ha₀ ha₀0 hb₀ hb₀0]
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Submodule.add_mem_sup ha₀ hb₀
    · exact sup_le (hJJ_eq ▸ Ideal.mul_le_left) (hIJ_eq ▸ Ideal.mul_le_right)
  have hAB_mul : I.1.annihilator * J.1.annihilator = ⊥ := by
    rw [← hIJ_eq, ← mul_assoc,
      (ideal_mul_eq_bot_iff_le_annihilator I.1.annihilator I.1).mpr le_rfl, Submodule.bot_mul]
  have hAA_eq : I.1.annihilator * I.1.annihilator = I.1.annihilator := by
    have hBJ : J.1.annihilator ≤ J.1 := fun x hx ↦ by rw [hJ_eq]; exact Ideal.mem_sup_right hx
    have hBB_mul : J.1.annihilator * J.1.annihilator = ⊥ := le_antisymm
      (le_trans (Ideal.mul_mono_right (I := J.1.annihilator) hBJ)
        (le_of_eq ((ideal_mul_eq_bot_iff_le_annihilator J.1.annihilator J.1).mpr le_rfl))) bot_le
    calc I.1.annihilator * I.1.annihilator
        = I.1.annihilator * I.1.annihilator ⊔ ⊥ := by rw [sup_bot_eq]
      _ = I.1.annihilator * I.1.annihilator ⊔ I.1.annihilator * J.1.annihilator := by
          rw [hAB_mul]
      _ = (I.1.annihilator ⊔ J.1.annihilator) * (I.1.annihilator ⊔ J.1.annihilator) := by
          rw [Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul, hAB_mul, mul_comm J.1.annihilator,
            hAB_mul, hBB_mul, sup_bot_eq, bot_sup_eq, sup_bot_eq]
      _ = J.1 * J.1 := by rw [← hJ_eq]
      _ = I.1.annihilator := hJJ_eq
  have ha₀_sq : a₀ ∈ Ideal.span {a₀ * a₀} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← hA_span, hAA_eq, hA_span]
    exact Ideal.mem_span_singleton_self a₀
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha₀_sq
  let e : R := r * a₀
  have he : IsIdempotentElem e := by
    rw [IsIdempotentElem]
    calc (r * a₀) * (r * a₀) = r * (a₀ * a₀ * r) := by ring
      _ = r * a₀ := by rw [← hr]
  have he_span : Ideal.span {e} = I.1.annihilator := by
    rw [hA_span]
    refine le_antisymm
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr
        ⟨r, mul_comm r a₀⟩)))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr
        ⟨a₀, by calc a₀ = a₀ * a₀ * r := hr
          _ = (r * a₀) * a₀ := by ring⟩)))
  have he0 : e ≠ 0 := fun h ↦ I.2.2 (by rw [← he_span, h, Ideal.span_singleton_zero])
  let F := R ⧸ Ideal.span {1 - e}
  let S := R ⧸ Ideal.span {e}
  let e_ring : R ≃+* F × S := ringEquivProdOfIsIdempotentElem he
  have hmap_inj : ∀ P Q : Ideal (F × S),
      P.map (e_ring.symm : F × S →+* R) = Q.map (e_ring.symm : F × S →+* R) → P = Q :=
    fun P Q h ↦ by simpa [Ideal.map_map] using congrArg (Ideal.map (e_ring : R →+* F × S)) h
  have he_img : (e_ring : R →+* F × S) e = (1, 0) := by
    apply Prod.ext
    · change Ideal.Quotient.mk (Ideal.span {1 - e}) e = 1
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {1 - e})), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, ← neg_mem_iff, neg_sub]
      exact Ideal.mem_span_singleton_self (1 - e)
    · change Ideal.Quotient.mk (Ideal.span {e}) e = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self e
  have hA_map : I.1.annihilator.map (e_ring : R →+* F × S) =
      Ideal.prod (⊤ : Ideal F) (⊥ : Ideal S) := by
    rw [← he_span, Ideal.map_span, Set.image_singleton, he_img]
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change ((1 : F), (0 : S)) ∈ Ideal.prod (⊤ : Ideal F) (⊥ : Ideal S)
      rw [Ideal.mem_prod]
      exact ⟨Submodule.mem_top, Ideal.zero_mem ⊥⟩
    · rintro ⟨x, y⟩ hxy
      rw [Ideal.mem_prod, Ideal.mem_bot] at hxy
      rcases hxy with ⟨_, rfl⟩
      rw [Ideal.mem_span_singleton]
      exact ⟨(x, 0), by ext <;> simp⟩
  have hntF : Nontrivial F := quotient_span_one_sub_nontrivial_of_isIdempotentElem he he0
  have hF : IsField F := by
    refine isField_of_no_nonzero_proper_ideals fun L ↦ ?_
    let L' : Ideal R := (Ideal.prod L (⊥ : Ideal S)).map (e_ring.symm : F × S →+* R)
    have hL'A : L' ≤ I.1.annihilator := by
      calc L' = (Ideal.prod L (⊥ : Ideal S)).map (e_ring.symm : F × S →+* R) := rfl
        _ ≤ (Ideal.prod (⊤ : Ideal F) (⊥ : Ideal S)).map (e_ring.symm : F × S →+* R) :=
            Ideal.map_mono (Ideal.prod_mono_left le_top)
        _ = I.1.annihilator := by rw [← hA_map, Ideal.map_map]; simp
    rcases hA_min L' hL'A with hbot | htop
    · exact Or.inl (Ideal.prod_eq_bot_iff.mp (hmap_inj _ ⊥ (by simpa [L'] using hbot))).1
    · exact Or.inr (Ideal.prod_inj.mp (hmap_inj _ (Ideal.prod ⊤ ⊥)
        (by simpa [L', ← hA_map, Ideal.map_map] using htop))).1
  let B' : Ideal (F × S) := J.1.annihilator.map (e_ring : R →+* F × S)
  let B₂ : Ideal S := B'.map (RingHom.snd F S)
  have hB'_prod : B' = Ideal.prod (⊥ : Ideal F) B₂ := by
    have hprod := Ideal.ideal_prod_eq B'
    have hfst : B'.map (RingHom.fst F S) = ⊥ := by
      have hmul_map : (I.1.annihilator * J.1.annihilator).map (e_ring : R →+* F × S) = ⊥ := by
        rw [hAB_mul, Ideal.map_bot]
      rw [Ideal.map_mul, hA_map] at hmul_map
      change Ideal.prod ⊤ ⊥ * B' = ⊥ at hmul_map
      rw [hprod, prod_mul, Ideal.top_mul, Ideal.bot_mul, Ideal.prod_eq_bot_iff] at hmul_map
      exact hmul_map.1
    rw [← hfst]
    exact hprod
  have hB₂_0 : B₂ ≠ ⊥ := fun h0 ↦ J.2.2 (by
    have hB'0 : B' = ⊥ := by rw [hB'_prod, h0, Ideal.prod_bot_bot]
    have := congrArg (Ideal.map (e_ring.symm : F × S →+* R)) hB'0
    simpa [B', Ideal.map_map] using this)
  have hJ_map : J.1.map (e_ring : R →+* F × S) = Ideal.prod (⊤ : Ideal F) B₂ := by
    rw [hJ_eq, Ideal.map_sup, hA_map]
    change Ideal.prod ⊤ ⊥ ⊔ B' = Ideal.prod ⊤ B₂
    rw [hB'_prod, ← Ideal.idealProdEquiv_symm_apply, ← Ideal.idealProdEquiv_symm_apply,
      ← Ideal.idealProdEquiv_symm_apply, ← map_sup, Prod.mk_sup_mk, top_sup_eq, bot_sup_eq]
  have hB₂_top : B₂ ≠ ⊤ := fun htop ↦ ne_top_of_mem_nonzeroAnnihilatingIdeals J.2 (by
    have hJtop' : J.1.map (e_ring : R →+* F × S) = ⊤ := by rw [hJ_map, htop, Ideal.prod_top_top]
    have := congrArg (Ideal.map (e_ring.symm : F × S →+* R)) hJtop'
    simpa [Ideal.map_map, Ideal.map_top] using this)
  have hB₂_min : ∀ M : Ideal S, M ≤ B₂ → M = ⊥ ∨ M = B₂ := by
    intro M hMB
    let M' : Ideal R := (Ideal.prod (⊥ : Ideal F) M).map (e_ring.symm : F × S →+* R)
    have hM'B : M' ≤ J.1.annihilator := by
      calc M' = (Ideal.prod (⊥ : Ideal F) M).map (e_ring.symm : F × S →+* R) := rfl
        _ ≤ B'.map (e_ring.symm : F × S →+* R) :=
            Ideal.map_mono (hB'_prod ▸ Ideal.prod_mono_right hMB)
        _ = J.1.annihilator := by rw [Ideal.map_map]; simp
    rcases hB_min M' hM'B with hbot | htop
    · exact Or.inl (Ideal.prod_eq_bot_iff.mp (hmap_inj _ ⊥ (by simpa [M'] using hbot))).2
    · right
      have h1 : (Ideal.prod (⊥ : Ideal F) M).map (e_ring.symm : F × S →+* R) =
          B'.map (e_ring.symm : F × S →+* R) := by
        simpa [M', B', Ideal.map_map] using htop
      exact (Ideal.prod_inj.mp (hmap_inj _ _ (hB'_prod ▸ h1))).2
  have hB₂_ann : B₂.annihilator = B₂ := by
    have hann1 : (J.1.map (e_ring : R →+* F × S)).annihilator = B' :=
      map_annihilator_eq e_ring J.1
    have hann_top_F : (⊤ : Ideal F).annihilator = ⊥ := eq_bot_iff.mpr fun x hx ↦
      Ideal.mem_bot.mpr (by simpa using Submodule.mem_annihilator.mp hx 1 Submodule.mem_top)
    rw [hJ_map, annihilator_prod, hann_top_F, hB'_prod] at hann1
    exact (Ideal.prod_inj.mp hann1).2
  have hb₀_mem : (e_ring : R →+* F × S) b₀ ∈ Ideal.prod (⊥ : Ideal F) B₂ := by
    rw [← hB'_prod]
    exact Ideal.mem_map_of_mem _ (hB_span ▸ Ideal.mem_span_singleton_self b₀)
  have hb₀_snd : (e_ring b₀).2 ∈ B₂ := by
    rw [Ideal.mem_prod] at hb₀_mem
    exact hb₀_mem.2
  let b₂ : S := (e_ring b₀).2
  have hB₂_span : B₂ = Ideal.span {b₂} := by
    apply le_antisymm _ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb₀_snd))
    intro y hy
    have hy' : (0, y) ∈ B' := by
      rw [hB'_prod, Ideal.mem_prod]
      exact ⟨Ideal.zero_mem ⊥, hy⟩
    have hsp : B' = Ideal.span {e_ring b₀} := by
      dsimp [B']; rw [hB_span, Ideal.map_span, Set.image_singleton]; rfl
    obtain ⟨⟨s₁, s₂⟩, hs⟩ := Ideal.mem_span_singleton.mp (hsp ▸ hy')
    rw [Ideal.mem_span_singleton]
    exact ⟨s₂, by simpa [b₂, mul_comm] using congrArg Prod.snd hs⟩
  have hS : HasUniqueNonzeroProperIdeal S := by
    refine ⟨B₂, ⟨hB₂_0, hB₂_top⟩, ?_⟩
    rintro M ⟨hM0, hMtop⟩
    rcases hB₂_min (M * B₂) Ideal.mul_le_right with hmul0 | hmulB
    · exact (hB₂_min M (hB₂_ann ▸ (ideal_mul_eq_bot_iff_le_annihilator M B₂).mp hmul0)).resolve_left
        hM0
    · exfalso
      have hB₂_le_M : B₂ ≤ M := hmulB ▸ Ideal.mul_le_left
      have hb₂_mul : b₂ ∈ M * Ideal.span {b₂} := by rw [← hB₂_span, hmulB]; exact hb₀_snd
      obtain ⟨m, hmM, hm_eq⟩ := mem_mul_span_singleton M b₂ b₂ hb₂_mul
      have h1m_ann : 1 - m ∈ B₂.annihilator := by
        rw [hB₂_span, Submodule.mem_annihilator_span_singleton, smul_eq_mul, sub_mul, one_mul,
          ← hm_eq, sub_self]
      have h1_mem : (1 : S) ∈ M := by
        have hadd := M.add_mem hmM (hB₂_le_M (hB₂_ann ▸ h1m_ann))
        simpa using hadd
      exact hMtop (Ideal.eq_top_of_isUnit_mem M h1_mem isUnit_one)
  exact ⟨F, S, inferInstance, inferInstance, hF, hS, ⟨e_ring⟩⟩

/-- When `A_I(R) ≠ 𝔸𝔾(R)`, four equivalent conditions characterize `gr(A_I(R)) = 4`, including
that `R` is ring-isomorphic to `F × S` for a field `F` and a ring `S` with a unique nonzero proper
ideal. -/
theorem annihilatorIdealGraph_egirth_eq_four_tfae {R : Type u} [CommRing R]
    (hne : annihilatorIdealGraph R ≠ annihilatingIdealGraph R) :
    List.TFAE [
      (annihilatorIdealGraph R).egirth = 4,
      ∀ I J : AnnihilatingIdealVertex R, I ≠ J → (annihilatorIdealGraph R).Adj I J →
        ¬ (annihilatingIdealGraph R).Adj I J →
        ¬ ∃ K, (annihilatorIdealGraph R).Adj I K ∧ (annihilatorIdealGraph R).Adj K J,
      ∃ I J : AnnihilatingIdealVertex R, I ≠ J ∧ (annihilatorIdealGraph R).Adj I J ∧
        ¬ (annihilatingIdealGraph R).Adj I J ∧
        ¬ ∃ K, (annihilatorIdealGraph R).Adj I K ∧ (annihilatorIdealGraph R).Adj K J,
      ∃ (F S : Type u) (_instF : CommRing F) (_instS : CommRing S),
        IsField F ∧ HasUniqueNonzeroProperIdeal S ∧ Nonempty (R ≃+* F × S)
    ] := by
  tfae_have 1 → 2 := by
    intro hg4 I J _ hadj _ ⟨K, hIK, hKJ⟩
    have hle3 : (annihilatorIdealGraph R).egirth ≤ 3 :=
      egirth_le_three_of_triangle hIK hKJ hadj.symm
    rw [hg4] at hle3
    exact absurd hle3 (by decide)
  tfae_have 2 → 3 := by
    intro hall
    have hex : ∃ I J : AnnihilatingIdealVertex R,
        (annihilatorIdealGraph R).Adj I J ∧ ¬ (annihilatingIdealGraph R).Adj I J := by
      by_contra! h
      apply hne
      ext I J
      exact ⟨fun hadj ↦ h I J hadj,
        fun hadj ↦ annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj hadj⟩
    obtain ⟨I, J, hadj, hnadj⟩ := hex
    exact ⟨I, J, hadj.ne, hadj, hnadj, hall I J hadj.ne hadj hnadj⟩
  tfae_have 3 → 4 := by
    rintro ⟨I, J, hneIJ, hadj, hnadj, hno2⟩
    have hIJ : I.1 * J.1 ≠ ⊥ := fun h ↦ hnadj (annihilatingIdealGraph_adj.mpr ⟨hneIJ, h⟩)
    have hnadj_ag : ¬ (annihilatingIdealGraph R).Adj I J :=
      fun h ↦ hIJ (annihilatingIdealGraph_adj.mp h).2
    have hann_disj : I.1.annihilator ⊓ J.1.annihilator = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Ideal.mem_bot]
      by_contra hx0
      let Kx : Ideal R := Ideal.span {x}
      have hKx0 : Kx ≠ ⊥ := by simpa [Kx] using hx0
      have hKxI : Kx * I.1 = ⊥ := (ideal_mul_eq_bot_iff_le_annihilator Kx I.1).mpr
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_inf.mp hx).1))
      have hKxJ : Kx * J.1 = ⊥ := (ideal_mul_eq_bot_iff_le_annihilator Kx J.1).mpr
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_inf.mp hx).2))
      have hKxann : Kx.annihilator ≠ ⊥ :=
        fun h ↦ I.2.1 (eq_bot_iff.mpr (h ▸ (ideal_mul_eq_bot_iff_le_annihilator I.1 Kx).mp
          (mul_comm I.1 Kx ▸ hKxI)))
      let Kv : AnnihilatingIdealVertex R := ⟨Kx, hKx0, hKxann⟩
      have hneIK : I ≠ Kv := fun h ↦ hIJ (by rw [congrArg Subtype.val h, hKxJ])
      have hneKJ : Kv ≠ J := fun h ↦ hIJ (by rw [← congrArg Subtype.val h, mul_comm, hKxI])
      exact hno2 ⟨Kv,
        annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj
          (annihilatingIdealGraph_adj.mpr ⟨hneIK, mul_comm I.1 Kx ▸ hKxI⟩),
        annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj
          (annihilatingIdealGraph_adj.mpr ⟨hneKJ, hKxJ⟩)⟩
    have hex_z : ∃ z ∈ (I.1 * J.1).annihilator,
        z ∉ I.1.annihilator ∧ z ∉ J.1.annihilator := by
      by_contra! hsub
      have hnadj' : ¬ (annihilatorIdealGraph R).Adj I J := by
        rw [annihilatorIdealGraph_adj, not_and_or, not_not, not_not]
        right
        ext z
        simp only [SetLike.mem_coe, Set.mem_union]
        constructor
        · intro hz
          by_cases hzI : z ∈ I.1.annihilator
          · exact Or.inl hzI
          · exact Or.inr (hsub z hz hzI)
        · rintro (hzI | hzJ)
          · exact Submodule.annihilator_mono Ideal.mul_le_left hzI
          · exact Submodule.annihilator_mono Ideal.mul_le_right hzJ
      exact hnadj' hadj
    obtain ⟨z, hz, hzI, hzJ⟩ := hex_z
    let Kz : Ideal R := Ideal.span {z}
    have hKz_le : Kz ≤ (I.1 * J.1).annihilator :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)
    have hKzI : Kz * I.1 ≠ ⊥ := fun h ↦
      hzI (Ideal.span_le.mp ((ideal_mul_eq_bot_iff_le_annihilator Kz I.1).mp h) rfl)
    have hKzJ : Kz * J.1 ≠ ⊥ := fun h ↦
      hzJ (Ideal.span_le.mp ((ideal_mul_eq_bot_iff_le_annihilator Kz J.1).mp h) rfl)
    by_cases hKz_eq_J : Kz = J.1
    · exact theorem_2_5_core hneIJ hIJ hann_disj hno2 (hKz_eq_J ▸ hKz_le)
    · have hKz_eq_I : Kz = I.1 := by
        by_contra hKz_ne_I
        obtain ⟨hK, hIK, hKJ, _, _⟩ :=
          exists_path_and_triangle_of_adj_not_annihilating
            hadj hnadj_ag hKz_le hKz_ne_I hKz_eq_J hKzI hKzJ
        exact hno2 ⟨⟨Kz, hK⟩, hIK, hKJ⟩
      have hno2' : ¬ ∃ K, (annihilatorIdealGraph R).Adj J K ∧
          (annihilatorIdealGraph R).Adj K I := by
        rintro ⟨K, hJK, hKI⟩
        exact hno2 ⟨K, hKI.symm, hJK.symm⟩
      have hKz_le' : Kz ≤ (J.1 * I.1).annihilator := by simpa [mul_comm] using hKz_le
      exact theorem_2_5_core hneIJ.symm (mul_comm J.1 I.1 ▸ hIJ)
        (inf_comm J.1.annihilator I.1.annihilator ▸ hann_disj) hno2' (hKz_eq_I ▸ hKz_le')
  tfae_have 4 → 1 := by
    rintro ⟨F, S, _, _, hF, hS, ⟨e⟩⟩
    obtain ⟨_, _, hisCycle⟩ := prodFieldUniqueIdeal_graphs (F := F) (S := S) hF hS
    rw [(ringEquivAnnihilatorIdealGraphIso e).egirth_eq, isCycleFour_egirth_eq_four hisCycle]
  tfae_finish

/-- When `A_I(R) ≠ 𝔸𝔾(R)`, `gr(A_I(R)) = 4` iff `R ≃+* F × S` for a field `F` and a ring `S`
with a unique nonzero proper ideal. -/
theorem annihilatorIdealGraph_egirth_eq_four_iff_exists_ringEquiv_prod {R : Type u} [CommRing R]
    (hne : annihilatorIdealGraph R ≠ annihilatingIdealGraph R) :
    (annihilatorIdealGraph R).egirth = 4 ↔
      ∃ (F S : Type u) (_instF : CommRing F) (_instS : CommRing S),
        IsField F ∧ HasUniqueNonzeroProperIdeal S ∧ Nonempty (R ≃+* F × S) :=
  (annihilatorIdealGraph_egirth_eq_four_tfae hne).out 1 4

/-- If `R` is not isomorphic to `F × S` (with `F` a field and `S` having a unique nonzero proper
ideal), then every edge `I -- J` of `A_I(R)` outside `𝔸𝔾(R)` lies in a triangle `I -- K -- J -- I`
in `A_I(R)`. -/
theorem exists_triangle_of_adj_not_annihilating_of_not_prod {R : Type u} [CommRing R]
    (hnot : ¬ ∃ (F S : Type u) (_instF : CommRing F) (_instS : CommRing S),
      IsField F ∧ HasUniqueNonzeroProperIdeal S ∧ Nonempty (R ≃+* F × S))
    {I J : AnnihilatingIdealVertex R}
    (hadj : (annihilatorIdealGraph R).Adj I J) (hnadj : ¬ (annihilatingIdealGraph R).Adj I J) :
    ∃ K : AnnihilatingIdealVertex R,
      (annihilatorIdealGraph R).Adj I K ∧
      (annihilatorIdealGraph R).Adj K J ∧
      (annihilatorIdealGraph R).Adj J I := by
  have hne : annihilatorIdealGraph R ≠ annihilatingIdealGraph R := fun h ↦ hnadj (h ▸ hadj)
  have hnot3 : ¬ ∃ I₀ J₀ : AnnihilatingIdealVertex R,
      I₀ ≠ J₀ ∧ (annihilatorIdealGraph R).Adj I₀ J₀ ∧
      ¬ (annihilatingIdealGraph R).Adj I₀ J₀ ∧
      ¬ ∃ K, (annihilatorIdealGraph R).Adj I₀ K ∧ (annihilatorIdealGraph R).Adj K J₀ :=
    fun h3 ↦ hnot (((annihilatorIdealGraph_egirth_eq_four_tfae hne).out 3 4).mp h3)
  push Not at hnot3
  obtain ⟨K, hIK, hKJ⟩ := hnot3 I J hadj.ne hadj hnadj
  exact ⟨K, hIK, hKJ, hadj.symm⟩

/-- If `A_I(R) ≠ 𝔸𝔾(R)`, then `gr(A_I(R))` is either `3` or `4`. -/
theorem annihilatorIdealGraph_egirth_eq_three_or_four {R : Type u} [CommRing R]
    (hne : annihilatorIdealGraph R ≠ annihilatingIdealGraph R) :
    (annihilatorIdealGraph R).egirth = 3 ∨ (annihilatorIdealGraph R).egirth = 4 := by
  by_cases hprod : ∃ (F S : Type u) (_instF : CommRing F) (_instS : CommRing S),
      IsField F ∧ HasUniqueNonzeroProperIdeal S ∧ Nonempty (R ≃+* F × S)
  · exact Or.inr ((annihilatorIdealGraph_egirth_eq_four_iff_exists_ringEquiv_prod hne).mpr hprod)
  · left
    have hex : ∃ I J : AnnihilatingIdealVertex R,
        (annihilatorIdealGraph R).Adj I J ∧ ¬ (annihilatingIdealGraph R).Adj I J := by
      by_contra! h
      exact hne (by ext I J; exact ⟨fun hadj ↦ h I J hadj,
        fun hadj ↦ annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj hadj⟩)
    obtain ⟨I, J, hadj, hnadj⟩ := hex
    obtain ⟨K, hIK, hKJ, hJI⟩ :=
      exists_triangle_of_adj_not_annihilating_of_not_prod hprod hadj hnadj
    exact egirth_eq_three_of_triangle hIK hKJ hJI

/-- If `A_I(R)` contains a cycle, then `gr(A_I(R)) ≤ 4`. -/
theorem annihilatorIdealGraph_egirth_le_four_of_not_isAcyclic {R : Type u} [CommRing R]
    (hnot : ¬ (annihilatorIdealGraph R).IsAcyclic) :
    (annihilatorIdealGraph R).egirth ≤ 4 := by
  by_cases hne : annihilatorIdealGraph R = annihilatingIdealGraph R
  · rw [hne] at hnot ⊢
    exact annihilatingIdealGraph_egirth_le_four_of_not_isAcyclic hnot
  · rcases annihilatorIdealGraph_egirth_eq_three_or_four hne with h3 | h4
    · exact h3 ▸ by decide
    · exact h4 ▸ le_rfl

end GirthFourCharacterization

end Papers.arxiv_1707_04697
