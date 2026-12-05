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

public import Papers.arxiv_1708_03853.Defs
public import Papers.arxiv_1708_03853.FPTFramework
public import Papers.arxiv_1708_03853.NPCompleteness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Lemma 1 and Shared Clique-Modulator Helpers

This module formalizes Lemma 1 (`\ref{lem-all}`) of Misra–Reddy (`arXiv:1708.03853`) together with
the shared candidate-color, precoloring-extension, and Case-B part-coloring helpers used by both
`CliqueModulatorMHE.lean` and `CliqueModulatorMHV.lean` (Theorem 3).

## Main definitions

* `Papers.arxiv_1708_03853.precolorUsedColors`: deduplicated list of precolors used in `x`.
* `Papers.arxiv_1708_03853.candidateColors`: used precolors plus one fresh color if available.
* `Papers.arxiv_1708_03853.precolorAllWith`: extends `x` by precoloring a vertex list with `col`.

## Main results

* `Papers.arxiv_1708_03853.cliqueUncolored_monochromatic_of_optimal`: Lemma 1 (`\ref{lem-all}`).
* `Papers.arxiv_1708_03853.exists_candidateColor_perm`, `exists_partColoring_caseB`.
* Polynomial-time computability of `precolorUsedColors`, `candidateColors`, `precolorAllWith`.

## References

* Neeldhara Misra, I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings*,
  arXiv:1708.03853 (2017), Lemma 1 and Theorem 3.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 1. Lemma 1: Monochromaticity of large uncolored cliques in optimal `MHE` colorings -/

section Lemma1

private noncomputable def ordHappyOn {V α : Type*} (G : SimpleGraph V)
    (A B : Finset V) (c : V → α) : ℕ := by
  classical exact ((A ×ˢ B).filter fun q => G.Adj q.1 q.2 ∧ c q.1 = c q.2).card

private theorem ordHappyOn_comm {V α : Type*} (G : SimpleGraph V)
    (A B : Finset V) (c : V → α) :
    ordHappyOn G A B c = ordHappyOn G B A c := by
  classical
  unfold ordHappyOn
  refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1.symm, hq.2.2.symm⟩
  · intro q₁ _ q₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨(q.2, q.1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2.1.symm, hq.2.2.symm⟩, rfl⟩

private theorem ordHappyOn_univ_eq_two_mul {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (c : V → α) :
    ordHappyOn G Finset.univ Finset.univ c = 2 * happyEdgeCount G c := by
  classical
  unfold ordHappyOn
  rw [← card_happyEdges]
  have hmaps : ∀ q ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun q : V × V => G.Adj q.1 q.2 ∧ c q.1 = c q.2), s(q.1, q.2) ∈ happyEdges G c := by
    intro q hq
    have hf := (Finset.mem_filter.mp hq).2
    exact mem_happyEdges.mpr (isHappyEdge_mk_iff.mpr hf)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ e ∈ happyEdges G c,
      (((Finset.univ ×ˢ Finset.univ).filter fun q : V × V => G.Adj q.1 q.2 ∧ c q.1 = c q.2).filter
        fun q => s(q.1, q.2) = e).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hhe := isHappyEdge_mk_iff.mp (mem_happyEdges.mp he)
      have hne : (u, v) ≠ (v, u) := fun h => hhe.1.ne (congrArg Prod.fst h)
      have hset : (((Finset.univ ×ˢ Finset.univ).filter
            fun q : V × V => G.Adj q.1 q.2 ∧ c q.1 = c q.2).filter
            fun q => s(q.1, q.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hhe, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hhe.1.symm, hhe.2.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair hne]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private theorem ordHappyOn_union_left {V α : Type*} [DecidableEq V] (G : SimpleGraph V)
    {A₁ A₂ B : Finset V} (hd : Disjoint A₁ A₂) (c : V → α) :
    ordHappyOn G (A₁ ∪ A₂) B c = ordHappyOn G A₁ B c + ordHappyOn G A₂ B c := by
  classical
  unfold ordHappyOn
  rw [Finset.union_product, Finset.filter_union]
  refine Finset.card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro q h1 h2
  have ha1 := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
  have ha2 := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
  exact Finset.disjoint_left.mp hd ha1 ha2

private theorem ordHappyOn_union_right {V α : Type*} [DecidableEq V] (G : SimpleGraph V)
    {A B₁ B₂ : Finset V} (hd : Disjoint B₁ B₂) (c : V → α) :
    ordHappyOn G A (B₁ ∪ B₂) c = ordHappyOn G A B₁ c + ordHappyOn G A B₂ c := by
  rw [ordHappyOn_comm, ordHappyOn_union_left G hd, ordHappyOn_comm G B₁ A, ordHappyOn_comm G B₂ A]

private theorem cliqueUncolored_monochromatic_of_optimal_gt_card {V α : Type*}
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (hX : IsCliqueModulator G (X : Set V))
    (p : V → Option α)
    (c : V → α) (hc_ext : ∀ v col, p v = some col → c v = col)
    (hopt : ∀ c' : V → α, (∀ v col, p v = some col → c' v = col) →
      happyEdgeCount G c' ≤ happyEdgeCount G c)
    (hn₁ : X.card < (Finset.univ.filter fun v => v ∉ X ∧ p v = none).card) :
    ∀ u ∈ Finset.univ.filter (fun v => v ∉ X ∧ p v = none),
      ∀ v ∈ Finset.univ.filter (fun v => v ∉ X ∧ p v = none), c u = c v := by
  classical
  set CU : Finset V := Finset.univ.filter fun v => v ∉ X ∧ p v = none
  set CP : Finset V := Finset.univ.filter fun v => v ∉ X ∧ p v ≠ none
  set n₁ : ℕ := CU.card
  set cols : Finset α := CU.image c
  set s : α → ℕ := fun a => (CU.filter fun v => c v = a).card
  set b : α → ℕ := fun a => (CP.filter fun v => c v = a).card
  set d : α → ℕ := fun a => (X.filter fun x => c x = a).card
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀, v₀, hv₀, hne_uv⟩ := hnot
  have hdisj_CU_CP : Disjoint CU CP := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hdisj_CU_X : Disjoint CU X := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact (Finset.mem_filter.mp h1).2.1 h2
  have hdisj_CP_X : Disjoint CP X := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact (Finset.mem_filter.mp h1).2.1 h2
  have hdisj_CU_CPX : Disjoint CU (CP ∪ X) :=
    Finset.disjoint_union_right.mpr ⟨hdisj_CU_CP, hdisj_CU_X⟩
  have huniv : (Finset.univ : Finset V) = CU ∪ (CP ∪ X) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, true_iff, CU, CP, Finset.mem_filter, true_and]
    by_cases hvX : v ∈ X
    · exact Or.inr (Or.inr hvX)
    · by_cases hp : p v = none
      · exact Or.inl ⟨hvX, hp⟩
      · exact Or.inr (Or.inl ⟨hvX, hp⟩)
  have hsum_s : ∑ a ∈ cols, s a = n₁ := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := c) (s := CU) (t := cols) (fun v hv => Finset.mem_image_of_mem c hv)
    exact hcard.symm
  have hs_pos : ∀ a ∈ cols, 1 ≤ s a := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  have hs_le : ∀ a ∈ cols, s a ≤ n₁ := fun a _ => Finset.card_le_card (Finset.filter_subset _ _)
  have hsum_d : ∑ a ∈ cols, d a ≤ X.card := by
    have hbij : (∑ a ∈ cols, d a) = (cols.biUnion fun a => X.filter fun x => c x = a).card := by
      rw [Finset.card_biUnion]
      intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hbij]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  set T : ℕ := ∑ k ∈ cols, s k * (n₁ - s k)
  have hT_pos : 0 < T := by
    have h1 : c u₀ ∈ cols := Finset.mem_image_of_mem c hu₀
    have h2 : c v₀ ∈ cols := Finset.mem_image_of_mem c hv₀
    have hsub : {c u₀, c v₀} ⊆ cols := by
      intro a ha; rcases Finset.mem_insert.mp ha with rfl | h
      · exact h1
      · exact (Finset.mem_singleton.mp h) ▸ h2
    have hsum_pair : s (c u₀) + s (c v₀) ≤ n₁ := by
      have h := Finset.sum_le_sum_of_subset (f := s) hsub
      rw [Finset.sum_pair hne_uv, hsum_s] at h
      exact h
    have hp1 : 1 ≤ s (c u₀) := hs_pos _ h1
    have hp2 : 1 ≤ s (c v₀) := hs_pos _ h2
    have hterm : 1 ≤ s (c u₀) * (n₁ - s (c u₀)) :=
      Nat.mul_pos (by omega) (by omega)
    exact lt_of_lt_of_le (by omega)
      (Finset.single_le_sum (f := fun k => s k * (n₁ - s k)) (fun _ _ => Nat.zero_le _) h1)
  have hkey_ineq : ∀ j ∈ cols, 2 * (s j * (n₁ - s j)) ≤ T := by
    intro j hj
    have hsub_eq : n₁ - s j = ∑ k ∈ cols.erase j, s k := by
      have h := Finset.add_sum_erase cols s hj
      omega
    have hle_sum : s j * (n₁ - s j) ≤ ∑ k ∈ cols.erase j, s k * (n₁ - s k) := by
      rw [hsub_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk_cols : k ∈ cols := (Finset.mem_erase.mp hk).2
      have hpair : s j + s k ≤ n₁ := by
        have hsub : {j, k} ⊆ cols := by
          intro a ha; rcases Finset.mem_insert.mp ha with rfl | h
          · exact hj
          · exact (Finset.mem_singleton.mp h) ▸ hk_cols
        have h := Finset.sum_le_sum_of_subset (f := s) hsub
        rw [Finset.sum_pair hkj.symm, hsum_s] at h
        exact h
      calc s j * s k = s k * s j := mul_comm _ _
        _ ≤ s k * (n₁ - s k) := Nat.mul_le_mul_left _ (by omega)
    have hT_split : T = s j * (n₁ - s j) + ∑ k ∈ cols.erase j, s k * (n₁ - s k) :=
      (Finset.add_sum_erase cols (fun k => s k * (n₁ - s k)) hj).symm
    omega
  have hdecomp : ∀ f : V → α,
      ordHappyOn G Finset.univ Finset.univ f =
        ordHappyOn G CU CU f + 2 * ordHappyOn G CU CP f + 2 * ordHappyOn G CU X f +
        ordHappyOn G (CP ∪ X) (CP ∪ X) f := by
    intro f
    rw [huniv, ordHappyOn_union_left G hdisj_CU_CPX,
      ordHappyOn_union_right G hdisj_CU_CPX, ordHappyOn_union_right G hdisj_CU_CPX,
      ordHappyOn_comm G (CP ∪ X) CU,
      ordHappyOn_union_right G hdisj_CP_X]
    omega
  have hclique_CU : ∀ u ∈ CU, ∀ v ∈ CU, G.Adj u v ↔ u ≠ v := fun u hu v hv =>
    ⟨fun h => h.ne, fun hne => hX (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hv).2.1 hne⟩
  have hclique_CUCP : ∀ u ∈ CU, ∀ v ∈ CP, G.Adj u v := fun u hu v hv =>
    hX (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hv).2.1
      (fun heq => Finset.disjoint_left.mp hdisj_CU_CP hu (heq ▸ hv))
  have hCU_c : ordHappyOn G CU CU c = ∑ j ∈ cols, s j * (s j - 1) := by
    unfold ordHappyOn
    have hmaps : ∀ q ∈ (CU ×ˢ CU).filter (fun q : V × V => G.Adj q.1 q.2 ∧ c q.1 = c q.2),
        c q.1 ∈ cols := fun q hq =>
      Finset.mem_image_of_mem c (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j _ => ?_
    set Aj := CU.filter fun v => c v = j
    have hset : (((CU ×ˢ CU).filter fun q : V × V => G.Adj q.1 q.2 ∧ c q.1 = c q.2).filter
        fun q => c q.1 = j) = (Aj ×ˢ Aj).filter fun q => q.1 ≠ q.2 := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Aj]
      constructor
      · rintro ⟨⟨⟨hu, hv⟩, hadj, hce⟩, hcu⟩
        exact ⟨⟨⟨hu, hcu⟩, ⟨hv, hce.symm.trans hcu⟩⟩, hadj.ne⟩
      · rintro ⟨⟨⟨hu, hcu⟩, ⟨hv, hcv⟩⟩, hne⟩
        exact ⟨⟨⟨hu, hv⟩, (hclique_CU u hu v hv).mpr hne, hcu.trans hcv.symm⟩, hcu⟩
    rw [hset]
    have hdiag : (Aj ×ˢ Aj).card = ((Aj ×ˢ Aj).filter fun q => q.1 ≠ q.2).card +
        ((Aj ×ˢ Aj).filter fun q => q.1 = q.2).card := by
      have hu : Aj ×ˢ Aj = ((Aj ×ˢ Aj).filter fun q => q.1 ≠ q.2) ∪
          ((Aj ×ˢ Aj).filter fun q => q.1 = q.2) := by
        ext q; simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h : q.1 = q.2 <;> simp [h]
      have hd : Disjoint ((Aj ×ˢ Aj).filter fun q => q.1 ≠ q.2)
          ((Aj ×ˢ Aj).filter fun q => q.1 = q.2) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hd, ← hu]
    have hdiag_card : ((Aj ×ˢ Aj).filter fun q => q.1 = q.2).card = Aj.card := by
      refine Finset.card_bij (fun q _ => q.1)
        (fun q hq => (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
        (fun q₁ h₁ q₂ h₂ h => Prod.ext h ((Finset.mem_filter.mp h₁).2.symm.trans
          (h.trans (Finset.mem_filter.mp h₂).2)))
        (fun u hu => ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩)
    rw [Finset.card_product, hdiag_card] at hdiag
    have hmul : Aj.card * Aj.card = Aj.card * (Aj.card - 1) + Aj.card := by
      cases hAj : Aj.card with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel]; ring
    change ((Aj ×ˢ Aj).filter fun q => q.1 ≠ q.2).card = Aj.card * (Aj.card - 1)
    omega
  have hCUCP_c : ordHappyOn G CU CP c = ∑ j ∈ cols, s j * b j := by
    unfold ordHappyOn
    have hmaps : ∀ q ∈ (CU ×ˢ CP).filter (fun q : V × V => G.Adj q.1 q.2 ∧ c q.1 = c q.2),
        c q.1 ∈ cols := fun q hq =>
      Finset.mem_image_of_mem c (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hset : (((CU ×ˢ CP).filter fun q : V × V => G.Adj q.1 q.2 ∧ c q.1 = c q.2).filter
        fun q => c q.1 = j) = (CU.filter fun u => c u = j) ×ˢ (CP.filter fun v => c v = j) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hu, hv⟩, _, hce⟩, hcu⟩
        exact ⟨⟨hu, hcu⟩, ⟨hv, hce.symm.trans hcu⟩⟩
      · rintro ⟨⟨hu, hcu⟩, ⟨hv, hcv⟩⟩
        exact ⟨⟨⟨hu, hv⟩, hclique_CUCP u hu v hv, hcu.trans hcv.symm⟩, hcu⟩
    rw [hset, Finset.card_product]
  have hper_a : ∀ a ∈ cols,
      T + 2 * (n₁ * b a) ≤ 2 * (∑ j ∈ cols, s j * b j) + 2 * ∑ j ∈ cols.erase a, s j * d j := by
    intro a ha
    let ca : V → α := fun v => if v ∈ CU then a else c v
    have hca_ext : ∀ v col, p v = some col → ca v = col := by
      intro v col hpc
      have hnotCU : v ∉ CU := fun h => by
        have hp := (Finset.mem_filter.mp h).2.2
        rw [hpc] at hp; cases hp
      simp only [ca, hnotCU, ↓reduceIte]
      exact hc_ext v col hpc
    have hle :
        ordHappyOn G Finset.univ Finset.univ ca ≤ ordHappyOn G Finset.univ Finset.univ c := by
      rw [ordHappyOn_univ_eq_two_mul, ordHappyOn_univ_eq_two_mul]
      exact Nat.mul_le_mul_left 2 (hopt ca hca_ext)
    have hCUCU_ca : ordHappyOn G CU CU ca = n₁ * (n₁ - 1) := by
      unfold ordHappyOn
      have hset : ((CU ×ˢ CU).filter fun q : V × V => G.Adj q.1 q.2 ∧ ca q.1 = ca q.2) =
          (CU ×ˢ CU).filter fun q => q.1 ≠ q.2 := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨huv, hadj, _⟩; exact ⟨huv, hadj.ne⟩
        · rintro ⟨⟨hu, hv⟩, hne⟩
          exact ⟨⟨hu, hv⟩, (hclique_CU u hu v hv).mpr hne, by simp [ca, hu, hv]⟩
      rw [hset]
      have hdiag : (CU ×ˢ CU).card = ((CU ×ˢ CU).filter fun q => q.1 ≠ q.2).card +
          ((CU ×ˢ CU).filter fun q => q.1 = q.2).card := by
        have hu : CU ×ˢ CU = ((CU ×ˢ CU).filter fun q => q.1 ≠ q.2) ∪
            ((CU ×ˢ CU).filter fun q => q.1 = q.2) := by
          ext q; simp only [Finset.mem_union, Finset.mem_filter]
          by_cases h : q.1 = q.2 <;> simp [h]
        have hd : Disjoint ((CU ×ˢ CU).filter fun q => q.1 ≠ q.2)
            ((CU ×ˢ CU).filter fun q => q.1 = q.2) := by
          rw [Finset.disjoint_left]; intro q h1 h2
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        rw [← Finset.card_union_of_disjoint hd, ← hu]
      have hdiag_card : ((CU ×ˢ CU).filter fun q => q.1 = q.2).card = n₁ := by
        refine Finset.card_bij (fun q _ => q.1)
          (fun q hq => (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
          (fun q₁ h₁ q₂ h₂ h => Prod.ext h ((Finset.mem_filter.mp h₁).2.symm.trans
            (h.trans (Finset.mem_filter.mp h₂).2)))
          (fun u hu => ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩)
      rw [Finset.card_product, hdiag_card] at hdiag
      have hdiag' : n₁ * n₁ = ((CU ×ˢ CU).filter fun q => q.1 ≠ q.2).card + n₁ := hdiag
      have hmul : n₁ * n₁ = n₁ * (n₁ - 1) + n₁ := by
        cases hn : n₁ with
        | zero => simp
        | succ m => rw [Nat.add_sub_cancel]; ring
      omega
    have hCUCU_diff : ordHappyOn G CU CU c + T = ordHappyOn G CU CU ca := by
      rw [hCU_c, hCUCU_ca, ← Finset.sum_add_distrib]
      have hterm : ∀ j ∈ cols, s j * (s j - 1) + s j * (n₁ - s j) = s j * (n₁ - 1) := by
        intro j hj
        have hp := hs_pos j hj
        have hle' := hs_le j hj
        rw [← mul_add]
        congr 1; omega
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_s]
    have hCUCP_ca : ordHappyOn G CU CP ca = n₁ * b a := by
      unfold ordHappyOn
      have hset : ((CU ×ˢ CP).filter fun q : V × V => G.Adj q.1 q.2 ∧ ca q.1 = ca q.2) =
          CU ×ˢ (CP.filter fun v => c v = a) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨hu, hv⟩, _, hce⟩
          have hvnot : v ∉ CU := fun h => Finset.disjoint_left.mp hdisj_CU_CP h hv
          simp only [ca, hu, hvnot, ↓reduceIte] at hce
          exact ⟨hu, hv, hce.symm⟩
        · rintro ⟨hu, hv, hcv⟩
          have hvnot : v ∉ CU := fun h => Finset.disjoint_left.mp hdisj_CU_CP h hv
          exact ⟨⟨hu, hv⟩, hclique_CUCP u hu v hv, by simp [ca, hu, hvnot, hcv]⟩
      rw [hset, Finset.card_product]
    have hCPX_eq : ordHappyOn G (CP ∪ X) (CP ∪ X) ca = ordHappyOn G (CP ∪ X) (CP ∪ X) c := by
      unfold ordHappyOn
      congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨hu, hv⟩, hadj, hce⟩
        have hu' : u ∉ CU := fun h => Finset.disjoint_left.mp hdisj_CU_CPX h hu
        have hv' : v ∉ CU := fun h => Finset.disjoint_left.mp hdisj_CU_CPX h hv
        simp only [ca, hu', hv', ↓reduceIte] at hce
        exact ⟨⟨hu, hv⟩, hadj, hce⟩
      · rintro ⟨⟨hu, hv⟩, hadj, hce⟩
        have hu' : u ∉ CU := fun h => Finset.disjoint_left.mp hdisj_CU_CPX h hu
        have hv' : v ∉ CU := fun h => Finset.disjoint_left.mp hdisj_CU_CPX h hv
        exact ⟨⟨hu, hv⟩, hadj, by simp [ca, hu', hv', hce]⟩
    have hCUX_le : ordHappyOn G CU X c ≤
        ordHappyOn G CU X ca + ∑ j ∈ cols.erase a, s j * d j := by
      unfold ordHappyOn
      set Sc := (CU ×ˢ X).filter fun q => G.Adj q.1 q.2 ∧ c q.1 = c q.2
      set Sca := (CU ×ˢ X).filter fun q => G.Adj q.1 q.2 ∧ ca q.1 = ca q.2
      set Loss := (cols.erase a).biUnion fun j =>
        (CU.filter fun u => c u = j) ×ˢ (X.filter fun x => c x = j)
      have hsub : Sc ⊆ Sca ∪ Loss := by
        intro ⟨u, x⟩ hq
        have hf := Finset.mem_filter.mp hq
        have hux := Finset.mem_product.mp hf.1
        have hxnot : x ∉ CU := fun h => Finset.disjoint_left.mp hdisj_CU_X h hux.2
        by_cases hcua : c u = a
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1, ?_⟩)
          simp only [ca, hux.1, hxnot, ↓reduceIte, ← hcua, hf.2.2]
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c u,
            Finset.mem_erase.mpr ⟨hcua, Finset.mem_image_of_mem c hux.1⟩,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hux.1, rfl⟩,
              Finset.mem_filter.mpr ⟨hux.2, hf.2.2.symm⟩⟩⟩)
      have hLoss_card : Loss.card ≤ ∑ j ∈ cols.erase a, s j * d j := by
        calc Loss.card
            ≤ ∑ j ∈ cols.erase a,
                ((CU.filter fun u => c u = j) ×ˢ (X.filter fun x => c x = j)).card :=
              Finset.card_biUnion_le
          _ = ∑ j ∈ cols.erase a, s j * d j := by
              refine Finset.sum_congr rfl fun j _ => Finset.card_product _ _
      calc Sc.card ≤ (Sca ∪ Loss).card := Finset.card_le_card hsub
        _ ≤ Sca.card + Loss.card := Finset.card_union_le _ _
        _ ≤ Sca.card + ∑ j ∈ cols.erase a, s j * d j := Nat.add_le_add_left hLoss_card _
    rw [hdecomp ca, hdecomp c, ← hCUCU_diff, hCUCP_ca, hCUCP_c, hCPX_eq] at hle
    omega
  have hsum_le :
      (∑ a ∈ cols, s a * (T + 2 * (n₁ * b a))) ≤
      (∑ a ∈ cols, s a * (2 * (∑ j ∈ cols, s j * b j) + 2 * ∑ j ∈ cols.erase a, s j * d j)) :=
    Finset.sum_le_sum fun a ha => Nat.mul_le_mul_left (s a) (hper_a a ha)
  have hlhs_eq :
      (∑ a ∈ cols, s a * (T + 2 * (n₁ * b a))) =
        n₁ * T + 2 * n₁ * (∑ a ∈ cols, s a * b a) := by
    calc (∑ a ∈ cols, s a * (T + 2 * (n₁ * b a)))
        = (∑ a ∈ cols, s a * T) + (∑ a ∈ cols, 2 * n₁ * (s a * b a)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = (∑ a ∈ cols, s a) * T + 2 * n₁ * (∑ a ∈ cols, s a * b a) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = n₁ * T + 2 * n₁ * (∑ a ∈ cols, s a * b a) := by rw [hsum_s]
  have hswap : (∑ a ∈ cols, s a * ∑ j ∈ cols.erase a, s j * d j) =
      ∑ j ∈ cols, d j * (s j * (n₁ - s j)) := by
    have h1 : ∀ a ∈ cols,
        s a * ∑ j ∈ cols.erase a, s j * d j =
          ∑ j ∈ cols, if j = a then 0 else s a * (s j * d j) := by
      intro a ha
      rw [Finset.mul_sum]
      have h := Finset.add_sum_erase cols (fun j => if j = a then 0 else s a * (s j * d j)) ha
      simp only [↓reduceIte, zero_add] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h2 : (∑ a ∈ cols, if j = a then 0 else s a * (s j * d j)) =
        ∑ a ∈ cols.erase j, s a * (s j * d j) := by
      have h := Finset.add_sum_erase cols (fun a => if j = a then 0 else s a * (s j * d j)) hj
      simp only [↓reduceIte, zero_add] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne : j ≠ a := (Finset.mem_erase.mp ha).1.symm
      simp only [hne, ↓reduceIte]
    rw [h2, ← Finset.sum_mul]
    have hsub_eq : ∑ a ∈ cols.erase j, s a = n₁ - s j := by
      have h := Finset.add_sum_erase cols s hj
      omega
    rw [hsub_eq]; ring
  set SB : ℕ := ∑ j ∈ cols, s j * b j
  have hrhs_eq :
      (∑ a ∈ cols, s a * (2 * SB + 2 * ∑ j ∈ cols.erase a, s j * d j)) =
        2 * n₁ * SB + ∑ j ∈ cols, d j * (2 * (s j * (n₁ - s j))) := by
    calc (∑ a ∈ cols, s a * (2 * SB + 2 * ∑ j ∈ cols.erase a, s j * d j))
        = (∑ a ∈ cols, s a * (2 * SB)) +
          (∑ a ∈ cols, 2 * (s a * ∑ j ∈ cols.erase a, s j * d j)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = (∑ a ∈ cols, s a) * (2 * SB) +
          2 * (∑ a ∈ cols, s a * ∑ j ∈ cols.erase a, s j * d j) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = n₁ * (2 * SB) + 2 * (∑ j ∈ cols, d j * (s j * (n₁ - s j))) := by
            rw [hsum_s, hswap]
      _ = 2 * n₁ * SB + ∑ j ∈ cols, d j * (2 * (s j * (n₁ - s j))) := by
            congr 1
            · ring
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs_eq, hrhs_eq] at hsum_le
  have hn1T_le : n₁ * T ≤ ∑ j ∈ cols, d j * (2 * (s j * (n₁ - s j))) := by omega
  have hbound : ∑ j ∈ cols, d j * (2 * (s j * (n₁ - s j))) ≤ X.card * T := by
    calc ∑ j ∈ cols, d j * (2 * (s j * (n₁ - s j)))
        ≤ ∑ j ∈ cols, d j * T :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ (hkey_ineq j hj)
      _ = (∑ j ∈ cols, d j) * T := (Finset.sum_mul _ _ _).symm
      _ ≤ X.card * T := Nat.mul_le_mul_right T hsum_d
  have hfinal : n₁ * T ≤ X.card * T := hn1T_le.trans hbound
  have hle_d : n₁ ≤ X.card := Nat.le_of_mul_le_mul_right hfinal hT_pos
  omega

/-- **Lemma 1 (Misra–Reddy `arXiv:1708.03853`, Lemma `\ref{lem-all}`)**:
If `X` is a clique modulator of `G` with `|X| = d` and the set `C_U` of uncolored vertices in the
clique `G \ X` has size `|C_U| > d + 1`, then every optimal `MHE` coloring extending `p` assigns
the same color to all vertices of `C_U`. -/
theorem cliqueUncolored_monochromatic_of_optimal {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (hX : IsCliqueModulator G (X : Set V))
    (p : V → Option α)
    (c : V → α) (hc_ext : ∀ v col, p v = some col → c v = col)
    (hopt : ∀ c' : V → α, (∀ v col, p v = some col → c' v = col) →
      happyEdgeCount G c' ≤ happyEdgeCount G c)
    (hn₁ : X.card + 1 < (Finset.univ.filter fun v => v ∉ X ∧ p v = none).card) :
    ∀ u ∈ Finset.univ.filter (fun v => v ∉ X ∧ p v = none),
      ∀ v ∈ Finset.univ.filter (fun v => v ∉ X ∧ p v = none), c u = c v :=
  cliqueUncolored_monochromatic_of_optimal_gt_card G X hX p c hc_ext hopt (by omega)

end Lemma1

/-! ### 2. Reusable palette-candidate, precoloring-extension, and Case-B helpers -/

/-- Deduplicated list of precolors used on vertices of `x`. -/
def precolorUsedColors (x : HappyColoringInstance) : List ℕ :=
  dedupNat ((x.graph.distinctVertices.filter fun v => (x.precolorAt v).isSome).map fun v =>
    (x.precolorAt v).getD 0)

theorem nodup_precolorUsedColors (x : HappyColoringInstance) : (precolorUsedColors x).Nodup :=
  nodup_dedupNat _

theorem mem_precolorUsedColors_iff {x : HappyColoringInstance} {col : ℕ} :
    col ∈ precolorUsedColors x ↔ ∃ v ∈ x.graph.vertices, x.precolorAt v = some col := by
  unfold precolorUsedColors
  simp only [mem_dedupNat, List.mem_map, List.mem_filter, Graph.mem_distinctVertices]
  constructor
  · rintro ⟨v, ⟨hv, hsome⟩, hget⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    rw [hc, Option.getD_some] at hget
    exact ⟨v, hv, hget ▸ hc⟩
  · rintro ⟨v, hv, hpc⟩
    exact ⟨v, ⟨hv, by simp only [hpc, Option.isSome_some]⟩, by simp only [hpc, Option.getD_some]⟩

/-- Candidate single colors for a monochromatic clique: all precolors used in `x` together with
one fresh color `< x.numColors` if available. -/
def candidateColors (x : HappyColoringInstance) : List ℕ :=
  let used := precolorUsedColors x
  let fresh := firstFreshNat used
  if decide (fresh < x.numColors) then fresh :: used else used

theorem candidateColors_lt {x : HappyColoringInstance}
    (hvp_col : ∀ v ∈ x.graph.vertices, ∀ col, x.precolorAt v = some col → col < x.numColors)
    {col : ℕ} (hmem : col ∈ candidateColors x) : col < x.numColors := by
  unfold candidateColors at hmem
  dsimp only at hmem
  split_ifs at hmem with hlt
  · rcases List.mem_cons.mp hmem with rfl | hused
    · exact of_decide_eq_true hlt
    · obtain ⟨v, hv, hpc⟩ := mem_precolorUsedColors_iff.mp hused
      exact hvp_col v hv col hpc
  · obtain ⟨v, hv, hpc⟩ := mem_precolorUsedColors_iff.mp hmem
    exact hvp_col v hv col hpc

theorem exists_candidateColor_perm {x : HappyColoringInstance}
    (a₀ : Fin x.numColors) :
    ∃ a ∈ candidateColors x, ∃ σ : Equiv.Perm (Fin x.numColors),
      (σ a₀).1 = a ∧
      (∀ v ∈ x.graph.vertices, ∀ col, x.precolorAt v = some col →
        ∀ hlt : col < x.numColors, σ ⟨col, hlt⟩ = ⟨col, hlt⟩) := by
  set used := precolorUsedColors x
  by_cases ha : a₀.1 ∈ used
  · refine ⟨a₀.1, ?_, Equiv.refl _, rfl, fun _ _ _ _ _ => rfl⟩
    unfold candidateColors
    dsimp only
    split_ifs
    · exact List.mem_cons_of_mem _ ha
    · exact ha
  · set fresh := firstFreshNat used
    have hcard_lt : (used.toFinset.filter (· < x.numColors)).card < x.numColors := by
      have hsub : used.toFinset.filter (· < x.numColors) ⊂ Finset.range x.numColors := by
        rw [Finset.ssubset_iff_of_subset fun c hc =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hc).2]
        refine ⟨a₀.1, Finset.mem_range.mpr a₀.2, fun hmem =>
          ha (List.mem_toFinset.mp (Finset.mem_filter.mp hmem).1)⟩
      simpa only [Finset.card_range] using Finset.card_lt_card hsub
    have hfresh_lt : fresh < x.numColors := firstFreshNat_lt_of_card_lt hcard_lt
    have hfresh_not : fresh ∉ used := firstFreshNat_not_mem used
    refine ⟨fresh, ?_, Equiv.swap a₀ ⟨fresh, hfresh_lt⟩, ?_, ?_⟩
    · unfold candidateColors
      dsimp only
      split_ifs with hlt
      · exact List.mem_cons_self
      · exact absurd (decide_eq_true hfresh_lt) hlt
    · rw [Equiv.swap_apply_left]
    · intro v hv col hpc hlt
      have hcol_used : col ∈ used := mem_precolorUsedColors_iff.mpr ⟨v, hv, hpc⟩
      have hne1 : (⟨col, hlt⟩ : Fin x.numColors) ≠ a₀ := fun h => by
        have hv' : col = a₀.1 := congrArg Fin.val h
        exact ha (hv' ▸ hcol_used)
      have hne2 : (⟨col, hlt⟩ : Fin x.numColors) ≠ ⟨fresh, hfresh_lt⟩ := fun h => by
        have hv' : col = fresh := congrArg Fin.val h
        exact hfresh_not (hv' ▸ hcol_used)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

/-- Extend the precoloring of `x` by assigning color `col` to every vertex in `Cu`. -/
def precolorAllWith (x : HappyColoringInstance) (Cu : List ℕ) (col : ℕ) : HappyColoringInstance :=
  ⟨x.graph, x.numColors,
    x.graph.vertices.map fun v =>
      if Cu.any fun u => decide (u = v) then some col else x.precolorAt v,
    x.target⟩

theorem precolorAllWith_graph (x : HappyColoringInstance) (Cu : List ℕ) (col : ℕ) :
    (precolorAllWith x Cu col).graph = x.graph := by rfl

theorem precolorAllWith_numColors (x : HappyColoringInstance) (Cu : List ℕ) (col : ℕ) :
    (precolorAllWith x Cu col).numColors = x.numColors := by rfl

theorem precolorAllWith_target (x : HappyColoringInstance) (Cu : List ℕ) (col : ℕ) :
    (precolorAllWith x Cu col).target = x.target := by rfl

theorem precolorAllWith_precolorAt {x : HappyColoringInstance} {Cu : List ℕ} {col v : ℕ}
    (hv : v ∈ x.graph.vertices) :
    (precolorAllWith x Cu col).precolorAt v =
      if v ∈ Cu then some col else x.precolorAt v := by
  change ((x.graph.vertices.map fun w =>
      if Cu.any fun u => decide (u = w) then some col else x.precolorAt w).getD
    (x.graph.vertices.idxOf v) none) = _
  have hlt : x.graph.vertices.idxOf v < x.graph.vertices.length := List.idxOf_lt_length_of_mem hv
  have hltM : x.graph.vertices.idxOf v <
      (x.graph.vertices.map fun w =>
        if Cu.any fun u => decide (u = w) then some col else x.precolorAt w).length := by
    simp only [List.length_map]; exact hlt
  rw [list_getD_eq_getElem _ _ _ hltM, List.getElem_map, List.getElem_idxOf hlt]
  by_cases hmem : v ∈ Cu
  · have hany : Cu.any (fun u => decide (u = v)) = true :=
      List.any_eq_true.mpr ⟨v, hmem, decide_eq_true rfl⟩
    simp only [hany, hmem, ↓reduceIte]
  · have hany : Cu.any (fun u => decide (u = v)) = false :=
      List.any_eq_false.mpr fun u hu => by
        simp only [decide_eq_true_eq]; intro heq; exact hmem (heq ▸ hu)
    simp only [hany, Bool.false_eq_true, hmem, ↓reduceIte]

theorem computableInPolyTime_precolorUsedColors :
    ComputableInPolyTime precolorUsedColors encHappyColoringInstance (encList encNat) := by
  unfold precolorUsedColors
  have hV := Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_graph
  have hfilt : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        x.graph.distinctVertices.filter fun v => (x.precolorAt v).isSome)
      encHappyColoringInstance (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV ?_
    exact ComputableInPolyTime.optionIsSome (encB := encNat) computableInPolyTime_precolorAt
  have hmap : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        (x.graph.distinctVertices.filter fun v => (x.precolorAt v).isSome).map fun v =>
          (x.precolorAt v).getD 0) encHappyColoringInstance (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact ComputableInPolyTime.optionGetDWithInput computableInPolyTime_precolorAt
      (ComputableInPolyTime.const 0)
  exact computableInPolyTime_dedupNat.comp hmap

theorem computableInPolyTime_candidateColors :
    ComputableInPolyTime candidateColors encHappyColoringInstance (encList encNat) := by
  unfold candidateColors
  have hused := computableInPolyTime_precolorUsedColors
  have hfresh := computableInPolyTime_firstFreshNat.comp hused
  have hcond := ComputableInPolyTime.binary_lt.comp (hfresh.prod computableInPolyTime_numColors)
  have hcons : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        firstFreshNat (precolorUsedColors x) :: precolorUsedColors x)
      encHappyColoringInstance (encList encNat) :=
    ((ComputableInPolyTime.cons encNat).comp (hfresh.prod hused)).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.ite hcond hcons hused

theorem computableInPolyTime_precolorAllWith :
    ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => precolorAllWith q.1.1 q.1.2 q.2)
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat)
      encHappyColoringInstance := by
  unfold precolorAllWith
  let encQ := encPair (encPair encHappyColoringInstance (encList encNat)) encNat
  have hx : ComputableInPolyTime (fun q : (HappyColoringInstance × List ℕ) × ℕ => q.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hCu : ComputableInPolyTime (fun q : (HappyColoringInstance × List ℕ) × ℕ => q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcol : ComputableInPolyTime (fun q : (HappyColoringInstance × List ℕ) × ℕ => q.2)
      encQ encNat := ComputableInPolyTime.snd _ _
  have hG := computableInPolyTime_graph.comp hx
  have hV : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => q.1.1.graph.vertices)
      encQ (encList encNat) :=
    (show ComputableInPolyTime Graph.vertices encGraph (encList encNat) by fun_prop).comp hG
  have hpre : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ =>
        q.1.1.graph.vertices.map fun v =>
          if q.1.2.any fun u => decide (u = v) then some q.2 else q.1.1.precolorAt v)
      encQ (encList (encOption encNat)) := by
    refine ComputableInPolyTime.mapWithInput hV ?_
    let encR := encPair encQ encNat
    have hq : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => r.1) encR encQ :=
      ComputableInPolyTime.fst _ _
    have hv : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => r.2) encR encNat :=
      ComputableInPolyTime.snd _ _
    have hany : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
          r.1.1.2.any fun u => decide (u = r.2)) encR encBool := by
      refine ComputableInPolyTime.anyWithInput (hCu.comp hq) ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (hv.comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.ite hany
      ((ComputableInPolyTime.optionSome _).comp (hcol.comp hq))
      (computableInPolyTime_precolorAt.comp ((hx.comp hq).prod hv))
  exact computableInPolyTime_mkHappy hG (computableInPolyTime_numColors.comp hx) hpre
    (computableInPolyTime_target.comp hx)

/-- Auxiliary palette-assignment lemma for Case B of Theorem 3 (`MHV`): extends forced colors on
`parts` to an injective assignment into `Fin ℓ` that assigns `a` precisely to `pC`. -/
theorem exists_partColoring_caseB {ℓ : ℕ} {parts : List ℕ} (hparts_nodup : parts.Nodup)
    (forced : ℕ → Option ℕ)
    (hforc_lt : ∀ p ∈ parts, ∀ col, forced p = some col → col < ℓ)
    (hforc_inj : ∀ p₁ ∈ parts, ∀ p₂ ∈ parts, ∀ col,
      forced p₁ = some col → forced p₂ = some col → p₁ = p₂)
    (a : Fin ℓ) (pC : Option ℕ)
    (hpC_mem : ∀ p₀, pC = some p₀ → p₀ ∈ parts)
    (hpC_none : pC = none → parts.length + 1 ≤ ℓ ∧ ∀ p ∈ parts, forced p ≠ some a.1)
    (hpC_some : ∀ p₀, pC = some p₀ → parts.length ≤ ℓ ∧
      (∀ col, forced p₀ = some col → col = a.1) ∧
      ∀ p ∈ parts, p ≠ p₀ → forced p ≠ some a.1) :
    ∃ φ : ℕ → Fin ℓ,
      (∀ p₁ ∈ parts, ∀ p₂ ∈ parts, φ p₁ = φ p₂ → p₁ = p₂) ∧
      (∀ p ∈ parts, ∀ col, forced p = some col → (φ p).1 = col) ∧
      (∀ p ∈ parts, φ p = a ↔ some p = pC) := by
  classical
  set Fix : Finset ℕ := parts.toFinset.filter fun p => (forced p).isSome = true ∨ some p = pC
  set Free : Finset ℕ := parts.toFinset.filter fun p => ¬((forced p).isSome = true ∨ some p = pC)
  have hdisj_FF : Disjoint Fix Free := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion_FF : parts.toFinset = Fix ∪ Free := by
    ext p; simp only [Finset.mem_union, Fix, Free, Finset.mem_filter]; tauto
  have hcard_FF : Fix.card + Free.card = parts.length := by
    rw [← Finset.card_union_of_disjoint hdisj_FF, ← hunion_FF,
      List.toFinset_card_of_nodup hparts_nodup]
  let φFix : ℕ → Fin ℓ := fun p =>
    if some p = pC then a
    else
      match forced p with
      | some col => if hlt : col < ℓ then ⟨col, hlt⟩ else a
      | none => a
  have hφFix_forc : ∀ p ∈ parts, ∀ col, forced p = some col → (φFix p).1 = col := by
    intro p hp col hforc
    simp only [φFix]
    split_ifs with hpC
    · obtain ⟨_, hagree, _⟩ := hpC_some p hpC.symm
      exact (hagree col hforc).symm
    · have hlt := hforc_lt p hp col hforc
      simp only [hforc, hlt, ↓reduceDIte]
  have hφFix_inj : Set.InjOn φFix (Fix : Set ℕ) := by
    intro p₁ h₁ p₂ h₂ heq
    have hp1 : p₁ ∈ parts := List.mem_toFinset.mp (Finset.mem_filter.mp h₁).1
    have hp2 : p₂ ∈ parts := List.mem_toFinset.mp (Finset.mem_filter.mp h₂).1
    rcases (Finset.mem_filter.mp h₁).2 with hf1 | hpc1 <;>
    rcases (Finset.mem_filter.mp h₂).2 with hf2 | hpc2
    · obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp hf1
      obtain ⟨c₂, hc₂⟩ := Option.isSome_iff_exists.mp hf2
      have h1' := hφFix_forc p₁ hp1 c₁ hc₁
      have h2' := hφFix_forc p₂ hp2 c₂ hc₂
      have hc12 : c₁ = c₂ := h1'.symm.trans ((congrArg Fin.val heq).trans h2')
      exact hforc_inj p₁ hp1 p₂ hp2 c₁ hc₁ (hc12 ▸ hc₂)
    · obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp hf1
      have h1' := hφFix_forc p₁ hp1 c₁ hc₁
      have h2' : φFix p₂ = a := by simp only [φFix, hpc2, ↓reduceIte]
      have hca : c₁ = a.1 := h1'.symm.trans (congrArg Fin.val (heq.trans h2'))
      by_contra hne
      exact (hpC_some p₂ hpc2.symm).2.2 p₁ hp1 hne (hca ▸ hc₁)
    · obtain ⟨c₂, hc₂⟩ := Option.isSome_iff_exists.mp hf2
      have h1' : φFix p₁ = a := by simp only [φFix, hpc1, ↓reduceIte]
      have h2' := hφFix_forc p₂ hp2 c₂ hc₂
      have hca : c₂ = a.1 := h2'.symm.trans (congrArg Fin.val (heq.symm.trans h1'))
      by_contra hne
      exact (hpC_some p₁ hpc1.symm).2.2 p₂ hp2 (Ne.symm hne) (hca ▸ hc₂)
    · exact Option.some.inj (hpc1.trans hpc2.symm)
  set Used : Finset (Fin ℓ) := Fix.image φFix ∪ {a}
  set Avail : Finset (Fin ℓ) := Finset.univ \ Used
  have hFree_le_Avail : Free.card ≤ Avail.card := by
    have hcard_avail : Avail.card = ℓ - Used.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hcard_img : (Fix.image φFix).card = Fix.card := Finset.card_image_of_injOn hφFix_inj
    cases hpC_eq : pC with
    | none =>
      obtain ⟨hlen, _⟩ := hpC_none hpC_eq
      have hUsed_le : Used.card ≤ Fix.card + 1 :=
        (Finset.card_union_le _ _).trans (by rw [hcard_img, Finset.card_singleton])
      omega
    | some p₀ =>
      obtain ⟨hlen, _, _⟩ := hpC_some p₀ hpC_eq
      have hp₀_fix : p₀ ∈ Fix :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hpC_mem p₀ hpC_eq), Or.inr hpC_eq.symm⟩
      have ha_img : a ∈ Fix.image φFix :=
        Finset.mem_image.mpr ⟨p₀, hp₀_fix, by simp only [φFix, hpC_eq, ↓reduceIte]⟩
      have hUsed_eq : Used = Fix.image φFix := by
        ext c; simp only [Used, Finset.mem_union, Finset.mem_singleton]
        exact ⟨fun h => h.elim id (fun heq => heq ▸ ha_img), Or.inl⟩
      rw [hcard_avail, hUsed_eq, hcard_img]
      omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := Free) (β := Avail)
    (by simpa only [Fintype.card_coe] using hFree_le_Avail)
  let φ : ℕ → Fin ℓ := fun p =>
    if h : p ∈ Free then (emb ⟨p, h⟩).1 else φFix p
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hm1 : p₁ ∈ Fix ∪ Free := hunion_FF ▸ List.mem_toFinset.mpr hp₁
    have hm2 : p₂ ∈ Fix ∪ Free := hunion_FF ▸ List.mem_toFinset.mpr hp₂
    by_cases h1F : p₁ ∈ Free <;> by_cases h2F : p₂ ∈ Free
    · simp only [φ, h1F, h2F, ↓reduceDIte] at heq
      have hsub : emb ⟨p₁, h1F⟩ = emb ⟨p₂, h2F⟩ := Subtype.ext heq
      exact congrArg Subtype.val (emb.injective hsub)
    · exfalso
      have h2Fix : p₂ ∈ Fix := (Finset.mem_union.mp hm2).resolve_right h2F
      simp only [φ, h1F, h2F, ↓reduceDIte] at heq
      have hmemAvail : (emb ⟨p₁, h1F⟩).1 ∈ Avail := (emb ⟨p₁, h1F⟩).2
      have hmemUsed : φFix p₂ ∈ Used :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem φFix h2Fix)
      exact (Finset.mem_sdiff.mp hmemAvail).2 (heq ▸ hmemUsed)
    · exfalso
      have h1Fix : p₁ ∈ Fix := (Finset.mem_union.mp hm1).resolve_right h1F
      simp only [φ, h1F, h2F, ↓reduceDIte] at heq
      have hmemAvail : (emb ⟨p₂, h2F⟩).1 ∈ Avail := (emb ⟨p₂, h2F⟩).2
      have hmemUsed : φFix p₁ ∈ Used :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem φFix h1Fix)
      exact (Finset.mem_sdiff.mp hmemAvail).2 (heq.symm ▸ hmemUsed)
    · have h1Fix : p₁ ∈ Fix := (Finset.mem_union.mp hm1).resolve_right h1F
      have h2Fix : p₂ ∈ Fix := (Finset.mem_union.mp hm2).resolve_right h2F
      simp only [φ, h1F, h2F, ↓reduceDIte] at heq
      exact hφFix_inj h1Fix h2Fix heq
  · intro p hp col hforc
    have hnotFree : p ∉ Free := fun h =>
      (Finset.mem_filter.mp h).2 (Or.inl (by simp [hforc]))
    simp only [φ, hnotFree, ↓reduceDIte]
    exact hφFix_forc p hp col hforc
  · intro p hp
    constructor
    · intro hφa
      by_cases hF : p ∈ Free
      · exfalso
        simp only [φ, hF, ↓reduceDIte] at hφa
        have hmemAvail : (emb ⟨p, hF⟩).1 ∈ Avail := (emb ⟨p, hF⟩).2
        have haUsed : a ∈ Used := Finset.mem_union_right _ (Finset.mem_singleton_self a)
        exact (Finset.mem_sdiff.mp hmemAvail).2 (hφa ▸ haUsed)
      · have hFix : p ∈ Fix :=
          (Finset.mem_union.mp (hunion_FF ▸ List.mem_toFinset.mpr hp)).resolve_right hF
        simp only [φ, hF, ↓reduceDIte] at hφa
        rcases (Finset.mem_filter.mp hFix).2 with hforc_some | hpC_eq
        · obtain ⟨col, hcol⟩ := Option.isSome_iff_exists.mp hforc_some
          have hcol_a : col = a.1 := (hφFix_forc p hp col hcol).symm.trans (congrArg Fin.val hφa)
          cases hpC_case : pC with
          | none => exact absurd (hcol_a ▸ hcol) ((hpC_none hpC_case).2 p hp)
          | some p₀ =>
            by_contra hne
            have hnep : p ≠ p₀ := fun h => hne (congrArg some h)
            exact (hpC_some p₀ hpC_case).2.2 p hp hnep (hcol_a ▸ hcol)
        · exact hpC_eq
    · intro hpC_eq
      have hnotFree : p ∉ Free := fun h => (Finset.mem_filter.mp h).2 (Or.inr hpC_eq)
      simp only [φ, hnotFree, ↓reduceDIte, φFix, hpC_eq, ↓reduceIte]

end

end Papers.arxiv_1708_03853
