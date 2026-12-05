module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Makowsky, R. X. Zhang, "On P-unique
   hypergraphs", arXiv:1712.07357, https://arxiv.org/abs/1712.07357. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1712_07357.SunflowerPoly

import PaperLib.Combinatorics.Hypergraph.LooseForest
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Chromatic Uniqueness of Sunflower Hypergraphs (Proposition 2(iii)–(iv))

This module completes the structural characterization of $r$-uniform sunflower hypergraphs from
their chromatic polynomials and proves Proposition 2(iii) and Proposition 2(iv) of J. A. Makowsky
and R. X. Zhang, *On $P$-unique hypergraphs* (`arXiv:1712.07357v1`, Section 1.2, lines 216–221),
under standard Lean axioms, on both the structured carrier `sunflowerUniform` and `Fin n`
(`sunflowerFin`), together with sharp boundary counterexamples.

## Main declarations

- `Papers.arxiv_1712_07357.iso_sunflowerUniform_of_uniform_size_order`: isomorphism recovery for
  finite $r$-uniform hypergraphs sharing $\chi(SH(n, p, r); X)$ when $p \le r - 2$ or $k \le 2$.
- `Papers.arxiv_1712_07357.not_isUniformPUnique_sunflower_two`,
  `not_isPUnique_sunflower_two`, `not_isUniformPUnique_sunflowerFin_two`,
  `not_isPUnique_sunflowerUniform_three_two`, `not_isPUnique_sunflower_fin_four`: counterexamples
  at $r = 2$ ($SH(4, 1, 2) = K_{1,3}$ vs. $P_4$) and without the Sperner hypothesis at
  $r = 3, k = 2$ ($SH(4, 1, 3)$ vs. $SH(4, 1, 3) \cup \{V\}$).
- `Papers.arxiv_1712_07357.isSpernerPUnique_chromaticPoly_sunflower`,
  `isSpernerPUnique_chromaticPoly_sunflowerFin`,
  `isUniformPUnique_chromaticPoly_sunflower_one_petal`,
  `isPUnique_chromaticPoly_sunflower_one`, `isPUnique_chromaticPoly_sunflowerFin_self`: repaired
  Sperner $\chi$-uniqueness of $SH(n, 1, r)$ ($r \ge 3, k \ge 1$, $n = r + k - 1$, Tomescu 2004)
  and unconditional $\chi$-uniqueness for $k = 1$ ($r \ge 2$).
- `Papers.arxiv_1712_07357.isUniformPUnique_chromaticPoly_sunflower_of_le_sub_two`,
  `isUniformPUnique_chromaticPoly_sunflowerFin_of_le_sub_two`,
  `isUniformPUnique_chromaticPoly_sunflower_pred_one_or_two`,
  `isUniformPUnique_chromaticPoly_sunflowerFin_pred_one_or_two`,
  `not_isUniformPUnique_chromaticPoly_sunflower_pred_of_three_le`,
  `not_isUniformPUnique_chromaticPoly_sunflowerFin_pred_of_three_le`: full characterization of
  $r$-$\chi$-uniqueness for $SH(n, p, r)$ ($n = r + (k - 1)p$, $r \ge 3$, $1 \le p \le r - 1$,
  Tomescu 2007) via loose paths `TauCeti.UniformHypergraph.loosePath`.

## Source correspondence

- `Zhang-paper.tex` (`arXiv:1712.07357v1`):
  - Section 1.2, Proposition 2(iii) (lines 216–217):
    `isSpernerPUnique_chromaticPoly_sunflower`, `isSpernerPUnique_chromaticPoly_sunflowerFin`,
    `isUniformPUnique_chromaticPoly_sunflower_one_petal`, `isPUnique_chromaticPoly_sunflower_one`,
    `isPUnique_chromaticPoly_sunflowerFin_self`, `not_isUniformPUnique_sunflower_two`,
    `not_isPUnique_sunflower_two`, `not_isUniformPUnique_sunflowerFin_two`,
    `not_isPUnique_sunflowerUniform_three_two`, `not_isPUnique_sunflower_fin_four`.
  - Section 1.2, Proposition 2(iv) (lines 218–221):
    `isUniformPUnique_chromaticPoly_sunflower_of_le_sub_two`,
    `isUniformPUnique_chromaticPoly_sunflowerFin_of_le_sub_two`,
    `isUniformPUnique_chromaticPoly_sunflower_pred_one_or_two`,
    `isUniformPUnique_chromaticPoly_sunflowerFin_pred_one_or_two`,
    `not_isUniformPUnique_chromaticPoly_sunflower_pred_of_three_le`,
    `not_isUniformPUnique_chromaticPoly_sunflowerFin_pred_of_three_le`.

## Formalization notes

- **Section 1.2, Proposition 2(iii), lines 216–217 (`arXiv:1712.07357v1`)**: The compiled text
  states simply that "$SH(n, 1, r)$ is $\chi$-unique", omitting the standing Sperner/clutter
  restriction (for $r = 3, k = 2$, adjoining the full vertex set as a $4$-edge yields a
  non-isomorphic hypergraph with the same chromatic polynomial; see
  `not_isPUnique_sunflower_fin_four`) as well as the rank threshold $r \ge 3$ (for $r = 2, k = 3$,
  $SH(4, 1, 2) = K_{1,3}$ and the path $P_4$ share the chromatic polynomial $X(X - 1)^3$; see
  `not_isUniformPUnique_sunflower_two`). Under $r \ge 3$ and the Sperner hypothesis (Tomescu 2004),
  `isSpernerPUnique_chromaticPoly_sunflower` and `isSpernerPUnique_chromaticPoly_sunflowerFin`
  establish Sperner $\chi$-uniqueness for all $k \ge 1$.
-/

public section

open scoped Finset Hypergraph Polynomial
open Polynomial

namespace Papers.arxiv_1712_07357

universe u

/-! ### 1. Pairwise Component-Count Recovery and Uniform Sunflower Characterization -/

section ChromaticStructuralCharacterization

private lemma ncard_biUnion_finset_le {ι α : Type*} (s : Finset ι)
    (t : ι → Set α) : (⋃ i ∈ s, t i).ncard ≤ ∑ i ∈ s, (t i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma iso_sunflowerUniform_of_core_petals {V : Type u} {H : Hypergraph V}
    {r p k : ℕ} (hpr : p < r) (hk : 1 ≤ k) (hV : V(H).Finite) (hu : H.IsUniform r)
    (hord : V(H).ncard = r - p + k * p) (edgeAt : Fin k → Set V)
    (hedge_mem : ∀ j : Fin k, edgeAt j ∈ E(H))
    (hedge_surj : ∀ e ∈ E(H), ∃ j : Fin k, edgeAt j = e)
    (core : Set V) (hcore_card : core.ncard = r - p)
    (hcore_sub : ∀ j : Fin k, core ⊆ edgeAt j)
    (hpet_disj : Pairwise fun j₁ j₂ : Fin k ↦ Disjoint (edgeAt j₁ \ core) (edgeAt j₂ \ core)) :
    Nonempty (H.Iso (sunflowerUniform r p k hpr.le).toHypergraph) := by
  classical
  have he0 : edgeAt ⟨0, hk⟩ ∈ E(H) := hedge_mem ⟨0, hk⟩
  have hcore_fin : core.Finite := (hu.finite_of_mem he0).subset (hcore_sub ⟨0, hk⟩)
  have hpet_card : ∀ j : Fin k, (edgeAt j \ core).ncard = p := fun j ↦ by
    have hc := Set.ncard_inter_add_ncard_sdiff_eq_ncard (edgeAt j) core
      (hu.finite_of_mem (hedge_mem j))
    rw [Set.inter_eq_right.mpr (hcore_sub j), hcore_card, hu.ncard_eq (hedge_mem j)] at hc
    omega
  have : Finite core := hcore_fin.to_subtype
  let _ : Fintype core := Fintype.ofFinite core
  let coreEquiv : core ≃ Fin (r - p) := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcore_card])
  have hpet_equiv_ex : ∀ j : Fin k, Nonempty ((edgeAt j \ core : Set V) ≃ Fin p) := fun j ↦ by
    have hfin_j : (edgeAt j \ core).Finite := (hu.finite_of_mem (hedge_mem j)).sdiff
    have : Finite (edgeAt j \ core : Set V) := hfin_j.to_subtype
    let _ : Fintype (edgeAt j \ core : Set V) := Fintype.ofFinite _
    exact ⟨Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hpet_card j])⟩
  let petEquiv : ∀ j : Fin k, (edgeAt j \ core : Set V) ≃ Fin p := fun j ↦ (hpet_equiv_ex j).some
  let toV : SunflowerVert r p k → V(H) :=
    Sum.elim
      (fun i ↦ ⟨(coreEquiv.symm i).1,
        H.mem_vertexSet_of_mem_edgeSet he0 (hcore_sub ⟨0, hk⟩ (coreEquiv.symm i).2)⟩)
      (fun q ↦ ⟨((petEquiv q.1).symm q.2).1,
        H.mem_vertexSet_of_mem_edgeSet (hedge_mem q.1) ((petEquiv q.1).symm q.2).2.1⟩)
  have htoV_inj : Function.Injective toV := by
    rintro (i₁ | ⟨j₁, x₁⟩) (i₂ | ⟨j₂, x₂⟩) hEq <;>
      have hv := congrArg Subtype.val hEq <;> dsimp [toV] at hv
    · exact congrArg Sum.inl (coreEquiv.symm.injective (Subtype.ext hv))
    · exact (((petEquiv j₂).symm x₂).2.2 (hv ▸ (coreEquiv.symm i₁).2)).elim
    · exact (((petEquiv j₁).symm x₁).2.2 (hv.symm ▸ (coreEquiv.symm i₂).2)).elim
    · by_cases hj : j₁ = j₂
      · subst hj
        exact congrArg Sum.inr (Prod.ext rfl ((petEquiv j₁).symm.injective (Subtype.ext hv)))
      · exact (Set.disjoint_left.mp (hpet_disj hj) ((petEquiv j₁).symm x₁).2
          (hv ▸ ((petEquiv j₂).symm x₂).2)).elim
  have : Finite V(H) := hV.to_subtype
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  have hcard_VH : Fintype.card (SunflowerVert r p k) = Fintype.card V(H) := by
    rw [card_sunflowerVert hk hpr.le, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hord,
      sub_add_mul_eq_add_pred_mul hpr.le hk]
  let equivV : SunflowerVert r p k ≃ V(H) :=
    Equiv.ofBijective toV ((Fintype.bijective_iff_injective_and_card toV).mpr ⟨htoV_inj, hcard_VH⟩)
  let ψ : V(H) ≃ V((sunflowerUniform r p k hpr.le).toHypergraph) :=
    equivV.symm.trans (univVertexSetEquiv (sunflowerUniform r p k hpr.le)).symm
  have hmap_edge : ∀ j : Fin k,
      Hypergraph.mapSet ψ (edgeAt j) = (sunflowerPetal r p k j : Set _) := by
    intro j
    ext w
    have hwV : w ∈ V((sunflowerUniform r p k hpr.le).toHypergraph) := by simp
    have hψ_symm : (ψ.symm ⟨w, hwV⟩ : V) = (toV w : V) := rfl
    have hmem_lhs : w ∈ Hypergraph.mapSet ψ (edgeAt j) ↔ (toV w : V) ∈ edgeAt j := by
      have h := Hypergraph.val_mem_mapSet_iff ψ (ψ.symm ⟨w, hwV⟩) (s := edgeAt j)
      rw [ψ.apply_symm_apply] at h
      exact h.trans (by rw [hψ_symm])
    rw [hmem_lhs, Finset.mem_coe, mem_sunflowerPetal_iff]
    rcases w with i | ⟨j', x⟩
    · exact iff_of_true (hcore_sub j (coreEquiv.symm i).2) (Or.inl ⟨i, rfl⟩)
    · constructor
      · intro hmem
        by_cases hj' : j' = j
        · exact Or.inr ⟨x, by rw [hj']⟩
        · exfalso
          have hx_sdiff : ((petEquiv j').symm x : V) ∈ edgeAt j' \ core := ((petEquiv j').symm x).2
          exact Set.disjoint_left.mp (hpet_disj hj') hx_sdiff ⟨hmem, hx_sdiff.2⟩
      · rintro (⟨_, h⟩ | ⟨x', hx'⟩)
        · cases h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hx')
          exact ((petEquiv j').symm x).2.1
  refine ⟨⟨ψ, ?_⟩⟩
  ext s
  simp only [Set.mem_image, TauCeti.UniformHypergraph.toHypergraph_edgeSet,
    mem_edges_sunflowerUniform_iff]
  constructor
  · rintro ⟨e, heE, rfl⟩
    obtain ⟨j, rfl⟩ := hedge_surj e heE
    exact ⟨sunflowerPetal r p k j, ⟨j, rfl⟩, (hmap_edge j).symm⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨edgeAt j, hedge_mem j, hmap_edge j⟩

/-- Combinatorial characterization of uniform sunflowers: every finite-vertex $r$-uniform
hypergraph `H` sharing the chromatic polynomial of `sunflowerUniform r p k hpr.le` (`1 ≤ p < r`,
`1 ≤ k`, and either `p ≤ r - 2` or `k ≤ 2`) is isomorphic to
`(sunflowerUniform r p k hpr.le).toHypergraph`. -/
theorem iso_sunflowerUniform_of_uniform_size_order {V : Type u} {H : Hypergraph V}
    {r p k : ℕ} (hp1 : 1 ≤ p) (hpr : p < r) (hk : 1 ≤ k)
    (h_case : p ≤ r - 2 ∨ k ≤ 2) (hV : V(H).Finite) (hu : H.IsUniform r)
    (heq : chromaticPoly.evalPoly H = chromaticPoly.evalUniform (sunflowerUniform r p k hpr.le)) :
    Nonempty (H.Iso (sunflowerUniform r p k hpr.le).toHypergraph) := by
  classical
  have hV_S : V((sunflowerUniform r p k hpr.le).toHypergraph).Finite := Set.toFinite _
  have hu_S : (sunflowerUniform r p k hpr.le).toHypergraph.IsUniform r :=
    (sunflowerUniform r p k hpr.le).isUniform_toHypergraph
  have hr2 : 2 ≤ r := by omega
  have hord : V(H).ncard = r - p + k * p := by
    rw [← natDegree_chromaticPoly_of_isUniform hV hu hr2, heq,
      HypergraphPolynomial.evalUniform_def,
      natDegree_chromaticPoly_of_isUniform hV_S hu_S hr2, order_sunflowerUniform]
  have hsz : H.size = k := by
    have hr_le : r ≤ V(H).ncard := by
      have : p ≤ k * p := Nat.le_mul_of_pos_left p hk
      omega
    have hc1 := coeff_chromaticPoly_order_sub_pred_eq_neg_size hV hu hr2 hr_le
    have hsub_idx : r - p + k * p - (r - 1) = (k - 1) * p + 1 := by
      have := sub_add_mul_eq_add_pred_mul hpr.le hk; omega
    rw [heq, hord, hsub_idx, coeff_chromaticPoly_sunflowerUniform_sub hp1 hpr hk] at hc1
    omega
  have hcoeff1 : (chromaticPoly.evalPoly H).coeff 1 ≠ 0 := by
    rw [heq, coeff_chromaticPoly_sunflowerUniform_one hp1 hpr hk]
    exact pow_ne_zero k (by norm_num)
  have hconn : H.IsConnected := isConnected_of_coeff_one_ne_zero hV (by omega) hcoeff1
  have hEfin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨e, he⟩ := (Set.ncard_pos hEfin).mp (by rw [← Hypergraph.size_def, hsz]; omega)
    have hE_eq : E(H) = {e} := Set.eq_singleton_iff_unique_mem.mpr ⟨he, fun f hf ↦ by
      by_contra hne
      have h2 : 2 ≤ E(H).ncard :=
        Set.ncard_pair hne ▸ Set.ncard_le_ncard (Set.pair_subset hf he) hEfin
      rw [← Hypergraph.size_def, hsz] at h2; omega⟩
    have hord_e : V(H).ncard = r := by omega
    have he_eq_V : e = V(H) :=
      Set.eq_of_subset_of_ncard_le (H.subset_vertexSet_of_mem_edgeSet he)
        (by rw [hu.ncard_eq he, hord_e]) hV
    have : Finite V(H) := hV.to_subtype
    let _ : Fintype V(H) := Fintype.ofFinite V(H)
    have hcard_VH : Fintype.card V(H) = Fintype.card (SunflowerVert r p 1) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hord, card_sunflowerVert le_rfl hpr.le]
      omega
    let ψ : V(H) ≃ V((sunflowerUniform r p 1 hpr.le).toHypergraph) :=
      (Fintype.equivOfCardEq hcard_VH).trans
        (univVertexSetEquiv (sunflowerUniform r p 1 hpr.le)).symm
    refine ⟨⟨ψ, ?_⟩⟩
    ext s
    have hs_map : Hypergraph.mapSet ψ e = Set.univ := by
      rw [he_eq_V]
      ext x
      simp only [Hypergraph.mem_mapSet_iff, Set.mem_univ, iff_true]
      exact ⟨ψ.symm ⟨x, by simp⟩, (ψ.symm ⟨x, by simp⟩).2,
        congrArg Subtype.val (ψ.apply_symm_apply ⟨x, by simp⟩)⟩
    have h_univ : (↑(sunflowerPetal r p 1 ⟨0, Nat.zero_lt_one⟩) :
        Set (SunflowerVert r p 1)) = Set.univ := by
      ext v
      simp only [Finset.mem_coe, mem_sunflowerPetal_iff, Set.mem_univ, iff_true]
      rcases v with i | ⟨j, x⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨x, by congr 1; exact Prod.ext (Fin.eq_zero j) rfl⟩
    simp only [Set.mem_image, hE_eq, Set.mem_singleton_iff, exists_eq_left, hs_map,
      TauCeti.UniformHypergraph.toHypergraph_edgeSet, mem_edges_sunflowerUniform_iff]
    constructor
    · intro hs
      rw [← hs]
      exact ⟨sunflowerPetal r p 1 ⟨0, Nat.zero_lt_one⟩, ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩, h_univ⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero j
      rw [hj0, h_univ]
  · have hd₀_eq : (k - 2) * p + 1 < V(H).ncard - (r - 1) := by
      rw [hord, sub_add_mul_eq_add_pred_mul hpr.le hk]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk2
      rw [show t + 2 - 2 = t by omega, show t + 2 - 1 = t + 1 by omega]
      have hk2' : (t + 1) * p = p + t * p := by ring
      omega
    have hvan : ∀ m, (k - 2) * p + 1 < m → m < V(H).ncard - (r - 1) →
        (chromaticPoly.evalPoly H).coeff m = 0 := by
      intro m hm1 hm2
      rw [heq]
      refine coeff_chromaticPoly_sunflowerUniform_mid hpr hk2 hm1 ?_
      have := sub_add_mul_eq_add_pred_mul hpr.le hk; omega
    have hle_pairs := pair_componentCount_le_of_coeff_vanishing hV hu hr2 hd₀_eq hvan
    have heq_pairs := pair_componentCount_eq_of_coeff_choose_two hV hu hr2 hsz hd₀_eq hle_pairs
      (by rw [heq, coeff_chromaticPoly_sunflowerUniform_sub_sub hp1 hpr hk2])
    have hinter_eq : ∀ e₁ ∈ E(H), ∀ e₂ ∈ E(H), e₁ ≠ e₂ → (e₁ ∩ e₂).ncard = r - p := by
      intro e₁ he₁ e₂ he₂ hne
      have hc := heq_pairs e₁ he₁ e₂ he₂ hne
      have hk2_eq : (k - 2) * p + 2 * p = k * p := by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk2
        rw [Nat.add_sub_cancel]; ring
      rcases h_case with hpr2 | hk_le2
      · by_cases hinter : (e₁ ∩ e₂).Nonempty
        · have hform := componentCount_spanningSub_pair_of_nonempty hV hu he₁ he₂ hinter
          rw [hc, hord] at hform; omega
        · have hdisj : Disjoint e₁ e₂ := Set.disjoint_iff_inter_eq_empty.mpr
            (Set.not_nonempty_iff_eq_empty.mp hinter)
          have hform := componentCount_spanningSub_pair_of_disjoint hV hu he₁ he₂ (by omega) hdisj
          rw [hc, hord] at hform; omega
      · have hk_eq2 : k = 2 := by omega
        subst hk_eq2
        have hinter : (e₁ ∩ e₂).Nonempty := by
          by_contra hemp
          have hfin1 := hu.finite_of_mem he₁
          have hfin2 := hu.finite_of_mem he₂
          have hdisj : Disjoint e₁ e₂ := Set.disjoint_iff_inter_eq_empty.mpr
            (Set.not_nonempty_iff_eq_empty.mp hemp)
          have hsub : e₁ ∪ e₂ ⊆ V(H) := Set.union_subset
            (H.subset_vertexSet_of_mem_edgeSet he₁) (H.subset_vertexSet_of_mem_edgeSet he₂)
          have hle_n := Set.ncard_le_ncard hsub hV
          rw [Set.ncard_union_eq hdisj hfin1 hfin2, hu.ncard_eq he₁, hu.ncard_eq he₂, hord] at hle_n
          omega
        have hform := componentCount_spanningSub_pair_of_nonempty hV hu he₁ he₂ hinter
        rw [hc, hord] at hform; omega
    have : Finite E(H) := hEfin.to_subtype
    let _ : Fintype E(H) := Fintype.ofFinite E(H)
    let eEmb : E(H) ≃ Fin k := Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Hypergraph.size_def, hsz])
    let edgeAt : Fin k → Set V := fun j ↦ (eEmb.symm j).1
    have hedge_mem : ∀ j : Fin k, edgeAt j ∈ E(H) := fun j ↦ (eEmb.symm j).2
    have hedge_inj : Function.Injective edgeAt := fun _ _ h ↦ eEmb.symm.injective (Subtype.ext h)
    have hedge_surj : ∀ e ∈ E(H), ∃ j : Fin k, edgeAt j = e := fun e he ↦
      ⟨eEmb ⟨e, he⟩, congrArg Subtype.val (eEmb.symm_apply_apply ⟨e, he⟩)⟩
    let j0 : Fin k := ⟨0, hk⟩
    let j1 : Fin k := ⟨1, hk2⟩
    let e0 := edgeAt j0
    have he0 : e0 ∈ E(H) := hedge_mem j0
    have h_union : ⋃₀ E(H) = V(H) := sUnion_edgeSet_eq_vertexSet_of_isConnected hV hconn (by omega)
    let s₀ : Finset (Fin k) := Finset.univ.erase j0
    have hsdiff_card : ∀ j : Fin k, j ≠ j0 → (edgeAt j \ e0).ncard = p := fun j hj ↦ by
      have hj_ne : edgeAt j ≠ e0 := fun h ↦ hj (hedge_inj h)
      have hinter := hinter_eq (edgeAt j) (hedge_mem j) e0 he0 hj_ne
      have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard (edgeAt j) e0
        (hu.finite_of_mem (hedge_mem j))
      rw [hinter, hu.ncard_eq (hedge_mem j)] at hpart; omega
    have hsum_val : ∑ j ∈ s₀, (edgeAt j \ e0).ncard = (k - 1) * p := by
      rw [Finset.sum_congr rfl fun j hj ↦ hsdiff_card j (Finset.mem_erase.mp hj).1,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have hsdiff_disj : ∀ j₁ : Fin k, j₁ ≠ j0 → ∀ j₂ : Fin k, j₂ ≠ j0 → j₁ ≠ j₂ →
        Disjoint (edgeAt j₁ \ e0) (edgeAt j₂ \ e0) := by
      intro j₁ hj₁ j₂ hj₂ hne
      by_contra hndisj
      obtain ⟨w, hw₁, hw₂⟩ := Set.not_disjoint_iff.mp hndisj
      let s_rest := s₀.erase j₁
      have hcov' : V(H) ⊆ e0 ∪ (edgeAt j₁ \ e0) ∪ (⋃ j ∈ s_rest, (edgeAt j \ e0)) := by
        intro v hv
        rw [← h_union] at hv
        obtain ⟨e, heE, hve⟩ := Set.mem_sUnion.mp hv
        by_cases hve0 : v ∈ e0
        · exact Set.mem_union_left _ (Set.mem_union_left _ hve0)
        · obtain ⟨j, hj_eq⟩ := hedge_surj e heE
          have hj_ne0 : j ≠ j0 := fun h ↦ hve0 (by dsimp only [e0]; rw [← h, hj_eq]; exact hve)
          by_cases hjj₁ : j = j₁
          · exact Set.mem_union_left _ (Set.mem_union_right _ ⟨(hjj₁ ▸ hj_eq).symm ▸ hve, hve0⟩)
          · exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr
              ⟨hjj₁, Finset.mem_erase.mpr ⟨hj_ne0, Finset.mem_univ j⟩⟩, ⟨hj_eq.symm ▸ hve, hve0⟩⟩)
      have hj₂_mem : j₂ ∈ s_rest := Finset.mem_erase.mpr
        ⟨hne.symm, Finset.mem_erase.mpr ⟨hj₂, Finset.mem_univ j₂⟩⟩
      have hw_inter : w ∈ (edgeAt j₁ \ e0) ∩ (⋃ j ∈ s_rest, (edgeAt j \ e0)) :=
        ⟨hw₁, Set.mem_iUnion₂.mpr ⟨j₂, hj₂_mem, hw₂⟩⟩
      have hfin1 : (edgeAt j₁ \ e0).Finite := (hu.finite_of_mem (hedge_mem j₁)).sdiff
      have hfin2 : (⋃ j ∈ s_rest, (edgeAt j \ e0)).Finite :=
        Set.Finite.biUnion (Finset.finite_toSet _) fun j _ ↦ (hu.finite_of_mem (hedge_mem j)).sdiff
      have huni_strict : ((edgeAt j₁ \ e0) ∪ ⋃ j ∈ s_rest, (edgeAt j \ e0)).ncard <
          (edgeAt j₁ \ e0).ncard + (⋃ j ∈ s_rest, (edgeAt j \ e0)).ncard := by
        have hadd := Set.ncard_union_add_ncard_inter (edgeAt j₁ \ e0)
          (⋃ j ∈ s_rest, (edgeAt j \ e0)) hfin1 hfin2
        have hinter_pos : 0 < ((edgeAt j₁ \ e0) ∩ (⋃ j ∈ s_rest, (edgeAt j \ e0))).ncard :=
          (Set.ncard_pos (hfin1.inter_of_left _)).mpr ⟨w, hw_inter⟩
        omega
      have hrest_le : (⋃ j ∈ s_rest, (edgeAt j \ e0)).ncard ≤
          ∑ j ∈ s_rest, (edgeAt j \ e0).ncard :=
        ncard_biUnion_finset_le s_rest (fun j ↦ edgeAt j \ e0)
      have hsum_rest : (edgeAt j₁ \ e0).ncard + ∑ j ∈ s_rest, (edgeAt j \ e0).ncard =
          (k - 1) * p := by
        rw [← hsum_val]
        exact Finset.add_sum_erase s₀ (fun j ↦ (edgeAt j \ e0).ncard)
          (Finset.mem_erase.mpr ⟨hj₁, Finset.mem_univ j₁⟩)
      have hfin_all : (e0 ∪ (edgeAt j₁ \ e0) ∪ (⋃ j ∈ s_rest, (edgeAt j \ e0))).Finite :=
        ((hu.finite_of_mem he0).union hfin1).union hfin2
      have hlt_ord : V(H).ncard < e0.ncard + (k - 1) * p := by
        calc
          V(H).ncard ≤ (e0 ∪ (edgeAt j₁ \ e0) ∪ (⋃ j ∈ s_rest, (edgeAt j \ e0))).ncard :=
            Set.ncard_le_ncard hcov' hfin_all
          _ ≤ e0.ncard + ((edgeAt j₁ \ e0) ∪ ⋃ j ∈ s_rest, (edgeAt j \ e0)).ncard := by
            rw [Set.union_assoc]; exact Set.ncard_union_le _ _
          _ < e0.ncard + ((edgeAt j₁ \ e0).ncard + (⋃ j ∈ s_rest, (edgeAt j \ e0)).ncard) :=
            Nat.add_lt_add_left huni_strict _
          _ ≤ e0.ncard + (k - 1) * p := by omega
      rw [hord, hu.ncard_eq he0, sub_add_mul_eq_add_pred_mul hpr.le hk] at hlt_ord
      omega
    let core : Set V := edgeAt j0 ∩ edgeAt j1
    have hj10 : j1 ≠ j0 := fun h ↦ by have := congrArg Fin.val h; simp [j0, j1] at this
    have hcore_fin : core.Finite := (hu.finite_of_mem he0).inter_of_left _
    have hcore_card : core.ncard = r - p :=
      hinter_eq (edgeAt j0) (hedge_mem j0) (edgeAt j1) (hedge_mem j1)
        (fun h ↦ hj10.symm (hedge_inj h))
    have hcore_eq : ∀ j : Fin k, j ≠ j0 → edgeAt j0 ∩ edgeAt j = core := by
      intro j hj
      by_cases hjj1 : j = j1
      · rw [hjj1]
      · have hinter_disj : Disjoint (edgeAt j1 \ e0) (edgeAt j \ e0) :=
          hsdiff_disj j1 hj10 j hj (Ne.symm hjj1)
        have hsub : edgeAt j1 ∩ edgeAt j ⊆ edgeAt j0 ∩ edgeAt j := by
          intro v ⟨hv1, hvj⟩
          by_cases hve0 : v ∈ e0
          · exact ⟨hve0, hvj⟩
          · exact (Set.disjoint_left.mp hinter_disj ⟨hv1, hve0⟩ ⟨hvj, hve0⟩).elim
        have hc_sub : (edgeAt j1 ∩ edgeAt j).ncard = r - p :=
          hinter_eq (edgeAt j1) (hedge_mem j1) (edgeAt j) (hedge_mem j)
            (fun h ↦ hjj1 (hedge_inj h).symm)
        have hc_eq : edgeAt j1 ∩ edgeAt j = edgeAt j0 ∩ edgeAt j :=
          Set.eq_of_subset_of_ncard_le hsub
            (by rw [hc_sub, hinter_eq e0 he0 (edgeAt j) (hedge_mem j)
              (fun h ↦ hj (hedge_inj h).symm)])
            ((hu.finite_of_mem he0).inter_of_left _)
        have hsub0 : edgeAt j0 ∩ edgeAt j ⊆ core := by
          rw [← hc_eq]
          intro v ⟨hv1, hvj⟩
          have hv0 : v ∈ edgeAt j0 := (hc_eq ▸ ⟨hv1, hvj⟩ : v ∈ edgeAt j0 ∩ edgeAt j).1
          exact ⟨hv0, hv1⟩
        exact Set.eq_of_subset_of_ncard_le hsub0
          (by rw [hcore_card, hinter_eq e0 he0 (edgeAt j) (hedge_mem j)
            (fun h ↦ hj (hedge_inj h).symm)])
          hcore_fin
    have hcore_sub_all : ∀ j : Fin k, core ⊆ edgeAt j := fun j ↦ by
      by_cases hj : j = j0
      · rw [hj]; exact Set.inter_subset_left
      · rw [← hcore_eq j hj]; exact Set.inter_subset_right
    have hpet_sdiff_e0 : ∀ j : Fin k, j ≠ j0 → edgeAt j \ core = edgeAt j \ e0 := by
      intro j hj
      ext v; simp only [Set.mem_sdiff]
      refine ⟨fun ⟨hvj, hvcore⟩ ↦ ⟨hvj, fun hve0 ↦ hvcore ?_⟩,
        fun ⟨hvj, hve0⟩ ↦ ⟨hvj, fun hvcore ↦ hve0 hvcore.1⟩⟩
      rw [← hcore_eq j hj]; exact ⟨hve0, hvj⟩
    have hpet_disj : Pairwise fun a b : Fin k ↦ Disjoint (edgeAt a \ core) (edgeAt b \ core) := by
      intro a b hne
      by_cases ha : a = j0
      · subst ha
        rw [hpet_sdiff_e0 b hne.symm]
        exact disjoint_sdiff_self_right.mono_left Set.sdiff_subset
      · by_cases hb : b = j0
        · subst hb
          rw [hpet_sdiff_e0 a ha]
          exact disjoint_sdiff_self_left.mono_right Set.sdiff_subset
        · rw [hpet_sdiff_e0 a ha, hpet_sdiff_e0 b hb]
          exact hsdiff_disj a ha b hb hne
    exact iso_sunflowerUniform_of_core_petals hpr hk hV hu hord edgeAt hedge_mem hedge_surj
      core hcore_card hcore_sub_all hpet_disj

end ChromaticStructuralCharacterization

/-! ### 2. Sunflower Sperner $\chi$-Uniqueness (`SH(n, 1, r)`) and Boundary Counterexamples -/

section SunflowerSpernerUniqueness

private lemma degree_eq_of_iso {V₁ V₂ : Type*} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (φ : H₁.Iso H₂) (u : V(H₁)) :
    H₂.degree (φ.toEquiv u : V₂) = H₁.degree u.1 := by
  have hbij : H₂.incEdges (φ.toEquiv u : V₂) =
      (Hypergraph.mapSet φ.toEquiv) '' H₁.incEdges u.1 := by
    ext e'
    simp only [Hypergraph.mem_incEdges_iff, Set.mem_image]
    constructor
    · rintro ⟨he', hu'⟩
      rw [← φ.map_edgeSet] at he'
      obtain ⟨e, he, rfl⟩ := he'
      exact ⟨e, ⟨he, (Hypergraph.val_mem_mapSet_iff φ.toEquiv u).mp hu'⟩, rfl⟩
    · rintro ⟨e, ⟨he, hu⟩, rfl⟩
      exact ⟨φ.map_edgeSet ▸ Set.mem_image_of_mem _ he,
        (Hypergraph.val_mem_mapSet_iff φ.toEquiv u).mpr hu⟩
  have hinj : Set.InjOn (Hypergraph.mapSet φ.toEquiv) (H₁.incEdges u.1) :=
    fun e₁ he₁ e₂ he₂ heq ↦ by
      rw [← Hypergraph.mapSet_symm_mapSet φ.toEquiv (H₁.subset_vertexSet_of_mem_edgeSet he₁.1),
        ← Hypergraph.mapSet_symm_mapSet φ.toEquiv (H₁.subset_vertexSet_of_mem_edgeSet he₂.1),
        heq]
  rw [Hypergraph.degree_def, Hypergraph.degree_def, hbij, hinj.ncard_image]

private lemma toHypergraph_degree_eq {r : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (v : V) :
    H.toHypergraph.degree v = H.degree v := by
  rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter,
    ← TauCeti.UniformHypergraph.incEdges_def, ← TauCeti.UniformHypergraph.degree_def]

private def p4Graph : TauCeti.UniformHypergraph 2 (Fin 4) where
  edges := {{0, 1}, {1, 2}, {2, 3}}
  edge_card e he := by
    rcases Finset.mem_insert.mp he with rfl | he
    · decide
    · rcases Finset.mem_insert.mp he with rfl | he
      · decide
      · rw [Finset.mem_singleton.mp he]; decide

private lemma chromaticCount_p4Graph (c : ℕ) :
    (p4Graph.toHypergraph.chromaticCount c : ℤ) = (c : ℤ) * ((c : ℤ) - 1) ^ 3 := by
  classical
  rw [p4Graph.toHypergraph.chromaticCount_eq_card_isProperColoring p4Graph.toHypergraph_vertexSet,
    Nat.card_eq_fintype_card]
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · have : IsEmpty {f : Fin 4 → Fin 0 // p4Graph.toHypergraph.IsProperColoring f} :=
      ⟨fun ⟨f, _⟩ ↦ Fin.elim0 (f 0)⟩
    rw [Fintype.card_eq_zero]; simp
  · have : NeZero c := ⟨hcpos.ne'⟩
    have hbij : Fintype.card {f : Fin 4 → Fin c // p4Graph.toHypergraph.IsProperColoring f} =
        c * (c - 1) ^ 3 := by
      have hcard_ne0 : Fintype.card {x : Fin c // x ≠ (0 : Fin c)} = c - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have hsing : Fintype.card {x : Fin c // x = (0 : Fin c)} = 1 :=
          (Fintype.card_congr
            { toFun := fun _ ↦ ()
              invFun := fun _ ↦ ⟨0, rfl⟩
              left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm
              right_inv := fun _ ↦ rfl }).trans Fintype.card_unit
        omega
      let eP4 : {f : Fin 4 → Fin c // p4Graph.toHypergraph.IsProperColoring f} ≃
          (Fin c × {d₁ : Fin c // d₁ ≠ 0} × {d₂ : Fin c // d₂ ≠ 0} ×
            {d₃ : Fin c // d₃ ≠ 0}) :=
        { toFun := fun ⟨f, hf⟩ ↦
            ⟨f 0,
              ⟨f 1 - f 0, sub_ne_zero.mpr (by
                intro h
                have hf' := hf; rw [Hypergraph.isProperColoring_def] at hf'
                have h01 := hf' (({0, 1} : Finset (Fin 4)) : Set (Fin 4))
                  (TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
                    (Finset.mem_insert_self _ _))
                rcases h01 with ⟨u, hu, v, hv, huv⟩
                simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                  Set.mem_singleton_iff] at hu hv
                rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                  exact huv (by simp [h]))⟩,
              ⟨f 2 - f 1, sub_ne_zero.mpr (by
                intro h
                have hf' := hf; rw [Hypergraph.isProperColoring_def] at hf'
                have h12 := hf' (({1, 2} : Finset (Fin 4)) : Set (Fin 4))
                  (TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
                    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                rcases h12 with ⟨u, hu, v, hv, huv⟩
                simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                  Set.mem_singleton_iff] at hu hv
                rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                  exact huv (by simp [h]))⟩,
              ⟨f 3 - f 2, sub_ne_zero.mpr (by
                intro h
                have hf' := hf; rw [Hypergraph.isProperColoring_def] at hf'
                have h23 := hf' (({2, 3} : Finset (Fin 4)) : Set (Fin 4))
                  (TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_singleton_self _))))
                rcases h23 with ⟨u, hu, v, hv, huv⟩
                simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                  Set.mem_singleton_iff] at hu hv
                rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                  exact huv (by simp [h]))⟩⟩
          invFun := fun ⟨a, d₁, d₂, d₃⟩ ↦
            ⟨fun i ↦ match i with
              | ⟨0, _⟩ => a
              | ⟨1, _⟩ => a + d₁.1
              | ⟨2, _⟩ => a + d₁.1 + d₂.1
              | ⟨3, _⟩ => a + d₁.1 + d₂.1 + d₃.1,
              by
                rw [Hypergraph.isProperColoring_def]
                intro e he
                rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
                obtain ⟨f, hf, rfl⟩ := he
                rcases Finset.mem_insert.mp hf with rfl | hf
                · refine ⟨0, by simp, 1, by simp, fun h ↦ d₁.2 ?_⟩
                  exact add_left_cancel (a := a) (h.symm.trans (add_zero a).symm)
                · rcases Finset.mem_insert.mp hf with rfl | hf
                  · refine ⟨1, by simp, 2, by simp, fun h ↦ d₂.2 ?_⟩
                    exact add_left_cancel (a := a + d₁.1) (h.symm.trans (add_zero _).symm)
                  · rw [Finset.mem_singleton.mp hf]
                    refine ⟨2, by simp, 3, by simp, fun h ↦ d₃.2 ?_⟩
                    exact add_left_cancel (a := a + d₁.1 + d₂.1) (h.symm.trans (add_zero _).symm)⟩
          left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ by
            fin_cases i <;> simp [add_sub_cancel])
          right_inv := fun ⟨a, d₁, d₂, d₃⟩ ↦ by
            ext <;> simp [add_sub_cancel_left] }
      rw [Fintype.card_congr eP4, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin, hcard_ne0]
      ring
    rw [hbij, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hcpos, Nat.cast_one]

/-- Rank-`2` counterexample: the $3$-petal $2$-uniform sunflower $SH(4, 1, 2) = K_{1,3}$ is not
$2$-$\chi$-unique, sharing the chromatic polynomial $X(X - 1)^3$ with the $4$-vertex path $P_4$. -/
theorem not_isUniformPUnique_sunflower_two :
    ¬ IsUniformPUnique 2 chromaticPoly (sunflowerUniform 2 1 3 (by omega)).toHypergraph := by
  intro huniq
  have heq : chromaticPoly.evalPoly p4Graph.toHypergraph =
      chromaticPoly.evalPoly (sunflowerUniform 2 1 3 (by omega)).toHypergraph := by
    rw [← HypergraphPolynomial.evalUniform_def (H := sunflowerUniform 2 1 3 (by omega)),
      chromaticPoly_sunflowerUniform (by omega : 1 < 2)]
    symm
    refine eq_chromaticPoly_of_forall_eval_natCast (Set.toFinite _) fun c ↦ ?_
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one]
    rw [chromaticCount_p4Graph c]
    ring
  obtain ⟨φ⟩ := ((isUniformPUnique_def _ _ _).mp huniq).2.2 p4Graph.toHypergraph (Set.toFinite _)
    p4Graph.isUniform_toHypergraph heq
  have hdeg3 : (sunflowerUniform 2 1 3 (by omega)).toHypergraph.degree (Sum.inl ⟨0, by omega⟩) =
      3 := toHypergraph_degree_sunflowerUniform_inl (by omega) (by omega) ⟨0, by omega⟩
  have hdeg_p4 : ∀ v : Fin 4, #(p4Graph.edges.filter (v ∈ ·)) ≤ 2 := by
    intro v; fin_cases v <;> decide
  have hv0 : (Sum.inl ⟨0, by omega⟩ : SunflowerVert 2 1 3) ∈
      V((sunflowerUniform 2 1 3 (by omega)).toHypergraph) := by simp
  let u := φ.symm.toEquiv ⟨Sum.inl ⟨0, by omega⟩, hv0⟩
  have hdeg_eq := degree_eq_of_iso φ u
  have hφu : (φ.toEquiv u : SunflowerVert 2 1 3) = Sum.inl ⟨0, by omega⟩ :=
    congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨Sum.inl ⟨0, by omega⟩, hv0⟩)
  rw [hφu, hdeg3, TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter] at hdeg_eq
  have hle := hdeg_p4 u.1
  omega

/-- The $3$-petal $2$-uniform sunflower $SH(4, 1, 2)$ is not $\chi$-unique. -/
theorem not_isPUnique_sunflower_two :
    ¬ IsPUnique chromaticPoly (sunflowerUniform 2 1 3 (by omega)).toHypergraph :=
  fun h ↦ not_isUniformPUnique_sunflower_two
    (h.isUniformPUnique (sunflowerUniform 2 1 3 (by omega)).isUniform_toHypergraph)

/-- On `Fin 4`, `sunflowerFin 4 1 2` ($SH(4, 1, 2)$) is not $2$-$\chi$-unique. -/
theorem not_isUniformPUnique_sunflowerFin_two :
    ¬ IsUniformPUnique 2 chromaticPoly
        (sunflowerFin 4 1 2 (by omega) (by omega) (one_dvd _)).toHypergraph :=
  fun h ↦ not_isUniformPUnique_sunflower_two <|
    IsUniformPUnique.of_iso
      (uniformIsoToHypergraphIso
        (isoSunflowerFinUniform (k := 3) (by omega) (by omega) (by omega) rfl _ _))
      h

private def sunflowerThreeTwoAug : Hypergraph (SunflowerVert 3 1 2) where
  vertexSet := Set.univ
  edgeSet := insert Set.univ E((sunflowerUniform 3 1 2 (by omega)).toHypergraph)
  subset_vertexSet_of_mem_edgeSet' _ _ _ _ := Set.mem_univ _

/-- Non-Sperner counterexample on `SunflowerVert 3 1 2`: adjoining the full vertex set `Set.univ`
as a $4$-edge to $SH(4, 1, 3)$ yields a non-isomorphic hypergraph with the same chromatic
polynomial, refuting unrestricted $\chi$-uniqueness without the Sperner hypothesis. -/
theorem not_isPUnique_sunflowerUniform_three_two :
    ¬ IsPUnique chromaticPoly (sunflowerUniform 3 1 2 (by omega)).toHypergraph := by
  intro huniq
  let S := (sunflowerUniform 3 1 2 (by omega)).toHypergraph
  have he0_mem : ((sunflowerPetal 3 1 2 ⟨0, by omega⟩ : Finset _) : Set _) ∈ E(S) :=
    TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
      (mem_edges_sunflowerUniform_iff.mpr ⟨⟨0, by omega⟩, rfl⟩)
  have hprop_iff : ∀ (c : ℕ) (f : SunflowerVert 3 1 2 → Fin c),
      sunflowerThreeTwoAug.IsProperColoring f ↔ S.IsProperColoring f := fun c f ↦ by
    rw [Hypergraph.isProperColoring_def, Hypergraph.isProperColoring_def]
    refine ⟨fun hf e he ↦ hf e (Set.mem_insert_of_mem _ he), fun hf e he ↦ ?_⟩
    rcases Set.mem_insert_iff.mp he with rfl | heS
    · obtain ⟨u, _, v, _, huv⟩ := hf _ he0_mem
      exact ⟨u, Set.mem_univ u, v, Set.mem_univ v, huv⟩
    · exact hf e heS
  have hpoly : chromaticPoly.evalPoly sunflowerThreeTwoAug = chromaticPoly.evalPoly S := by
    refine (eq_chromaticPoly_of_forall_eval_natCast (Set.toFinite _) fun c ↦ ?_).symm
    rw [eval_chromaticPoly_natCast (Set.toFinite _) c]
    congr 1
    rw [S.chromaticCount_eq_card_isProperColoring
      (sunflowerUniform 3 1 2 (by omega)).toHypergraph_vertexSet,
      sunflowerThreeTwoAug.chromaticCount_eq_card_isProperColoring rfl]
    exact Nat.card_congr
      { toFun := fun f ↦ ⟨f.1, (hprop_iff c f.1).mpr f.2⟩
        invFun := fun f ↦ ⟨f.1, (hprop_iff c f.1).mp f.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  obtain ⟨φ⟩ := ((isPUnique_def _ _).mp huniq).2 sunflowerThreeTwoAug (Set.toFinite _) hpoly
  have huniv_notMem : (Set.univ : Set (SunflowerVert 3 1 2)) ∉ E(S) := by
    intro hmem
    have hcard3 := (sunflowerUniform 3 1 2 (by omega)).isUniform_toHypergraph.ncard_eq hmem
    rw [Set.ncard_univ, Nat.card_eq_fintype_card,
      card_sunflowerVert (by omega) (by omega)] at hcard3
    omega
  have hsz_aug : sunflowerThreeTwoAug.size = 3 := by
    rw [Hypergraph.size_def]
    change (insert Set.univ E(S)).ncard = 3
    rw [Set.ncard_insert_of_notMem huniv_notMem
      (S.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)),
      ← Hypergraph.size_def, size_sunflowerUniform (by omega) (by omega)]
  have hsz_S : S.size = 2 := size_sunflowerUniform (by omega) (by omega)
  have hinj_E : Set.InjOn (Hypergraph.mapSet φ.toEquiv) E(sunflowerThreeTwoAug) :=
    fun e₁ he₁ e₂ he₂ heq ↦ by
      rw [← Hypergraph.mapSet_symm_mapSet φ.toEquiv
          (sunflowerThreeTwoAug.subset_vertexSet_of_mem_edgeSet he₁),
        ← Hypergraph.mapSet_symm_mapSet φ.toEquiv
          (sunflowerThreeTwoAug.subset_vertexSet_of_mem_edgeSet he₂), heq]
  have hsz_eq : sunflowerThreeTwoAug.size = S.size := by
    rw [Hypergraph.size_def, Hypergraph.size_def, ← φ.map_edgeSet, hinj_E.ncard_image]
  omega

/-- Non-Sperner counterexample on `Fin 4`: `sunflowerFin 4 1 3` ($SH(4, 1, 3)$) is not
unconditionally $\chi$-unique without the Sperner hypothesis. -/
theorem not_isPUnique_sunflower_fin_four :
    ¬ IsPUnique chromaticPoly
        (sunflowerFin 4 1 3 (by omega) (by omega) (one_dvd _)).toHypergraph :=
  fun h ↦ not_isPUnique_sunflowerUniform_three_two <|
    IsPUnique.of_iso
      (uniformIsoToHypergraphIso
        (isoSunflowerFinUniform (k := 2) (by omega) (by omega) (by omega) rfl _ _))
      h

/-- For every $r \ge 2$, the single-edge sunflower $SH(r, 1, r)$ on `SunflowerVert r 1 1` is
unconditionally $\chi$-unique (`IsPUnique chromaticPoly`). -/
theorem isPUnique_chromaticPoly_sunflower_one (r : ℕ) (hr : 2 ≤ r) :
    IsPUnique chromaticPoly (sunflowerUniform r 1 1 (by omega)).toHypergraph := by
  classical
  have hV_S : V((sunflowerUniform r 1 1 (by omega)).toHypergraph).Finite := Set.toFinite _
  refine (isPUnique_def _ _).mpr ⟨hV_S, fun {W} H₁ hV₁ heq ↦ ?_⟩
  have h_min2 : ∀ e ∈ E(H₁), 2 ≤ e.ncard := by
    intro e he
    by_contra! hlt1
    have hzero : ∀ c : ℕ, H₁.chromaticCount c = 0 := fun c ↦ by
      rw [Hypergraph.chromaticCount_def]
      refine @Nat.card_of_isEmpty _ ⟨fun ⟨f, hf⟩ ↦ ?_⟩
      obtain ⟨u, v, hu, hv, huv⟩ := hf e he
      have hsub : Set.Subsingleton e :=
        (Set.ncard_le_one (H₁.finite_of_mem_edgeSet hV₁ he)).mp (by omega)
      exact huv (congrArg f (Subtype.ext (hsub hu hv)))
    have hpoly0 : chromaticPoly.evalPoly H₁ = 0 :=
      (eq_chromaticPoly_of_forall_eval_natCast hV₁ fun c ↦ by
        rw [eval_zero, hzero c, Nat.cast_zero]).symm
    have hc1 : (chromaticPoly.evalPoly H₁).coeff 1 = -1 := by
      rw [heq, ← HypergraphPolynomial.evalUniform_def,
        coeff_chromaticPoly_sunflowerUniform_one le_rfl (by omega : 1 < r) le_rfl]
      norm_num
    rw [hpoly0, coeff_zero] at hc1
    omega
  have hord : V(H₁).ncard = r := by
    rw [← natDegree_chromaticPoly hV₁ h_min2, heq,
      ← HypergraphPolynomial.evalUniform_def, chromaticPoly_sunflowerUniform (by omega : 1 < r)]
    have h1 : (X ^ (r - 1) - X : ℤ[X]) * X ^ (1 * 1) + X * (X ^ 1 - 1) ^ 1 = X ^ r - X := by
      have hr1 : r - 1 + 1 = r := by omega
      calc
        (X ^ (r - 1) - X : ℤ[X]) * X ^ (1 * 1) + X * (X ^ 1 - 1) ^ 1
            = X ^ (r - 1 + 1) - X * X + (X * X - X) := by rw [pow_succ]; ring
        _ = X ^ r - X := by rw [hr1]; ring
    rw [h1]
    have hlt_deg : (X : ℤ[X]).natDegree < (X ^ r : ℤ[X]).natDegree := by simp; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_deg, Polynomial.natDegree_X_pow]
  have h4_le : 4 ≤ 2 ^ r :=
    calc
      4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have hc2_exact : H₁.chromaticCount 2 = 2 ^ r - 2 := by
    have h := congrArg (Polynomial.eval ((2 : ℕ) : ℤ)) heq
    rw [eval_chromaticPoly_natCast hV₁ 2, ← HypergraphPolynomial.evalUniform_def,
      chromaticPoly_sunflowerUniform (by omega : 1 < r)] at h
    simp only [Nat.cast_ofNat, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h
    have h2r : (2 : ℤ) ^ r - 2 = (((2 ^ r - 2 : ℕ) : ℤ)) := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 ^ r)]; norm_num
    have hcalc : ((2 : ℤ) ^ (r - 1) - 2) * (2 : ℤ) ^ (1 * 1) + 2 * (2 ^ 1 - 1) ^ 1 =
        (2 : ℤ) ^ r - 2 := by
      calc
        ((2 : ℤ) ^ (r - 1) - 2) * (2 : ℤ) ^ (1 * 1) + 2 * (2 ^ 1 - 1) ^ 1
            = (2 : ℤ) ^ (r - 1) * 2 - 2 := by ring
        _ = (2 : ℤ) ^ r - 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    rw [hcalc, h2r] at h
    exact Int.ofNat.inj h
  have he_nonempty : E(H₁).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall2 : H₁.chromaticCount 2 = 2 ^ r := by
      rw [Hypergraph.chromaticCount_def]
      have hsub : {c : V(H₁) → Fin 2 //
          ∀ e ∈ E(H₁), ∃ u v : V(H₁), (u : W) ∈ e ∧ (v : W) ∈ e ∧ c u ≠ c v} ≃
          (V(H₁) → Fin 2) :=
        { toFun := Subtype.val
          invFun := fun c ↦ ⟨c, fun _ he ↦ (hemp ▸ he).elim⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have : Finite V(H₁) := hV₁.to_subtype
      let _ : Fintype V(H₁) := Fintype.ofFinite V(H₁)
      rw [Nat.card_congr hsub, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hord]
    omega
  have hall_eq_V : ∀ e ∈ E(H₁), e = V(H₁) := by
    intro e he
    by_contra hne_V
    have hsubV : e ⊆ V(H₁) := H₁.subset_vertexSet_of_mem_edgeSet he
    have he_ne_empty : e.Nonempty := (Set.ncard_pos (H₁.finite_of_mem_edgeSet hV₁ he)).mp
      (by have := h_min2 e he; omega)
    have hV_sdiff_ne : (V(H₁) \ e).Nonempty := by
      by_contra h_emp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_emp
      exact hne_V (Set.Subset.antisymm hsubV h_emp)
    let c₀ : V(H₁) → Fin 2 := fun v ↦ if v.1 ∈ e then 0 else 1
    have hc₀_not_prop :
        ¬ (∀ f ∈ E(H₁), ∃ u v : V(H₁), (u : W) ∈ f ∧ (v : W) ∈ f ∧ c₀ u ≠ c₀ v) := by
      intro hp
      obtain ⟨u, v, hu, hv, huv⟩ := hp e he
      have hu0 : c₀ u = 0 := ite_eq_left hu
      have hv0 : c₀ v = 0 := ite_eq_left hv
      exact huv (hu0.trans hv0.symm)
    have hc_count : H₁.chromaticCount 2 ≤ 2 ^ r - 3 := by
      have : Finite V(H₁) := hV₁.to_subtype
      let _ : Fintype V(H₁) := Fintype.ofFinite V(H₁)
      have hcard_V : Fintype.card V(H₁) = r := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hord]
      let P : (V(H₁) → Fin 2) → Prop := fun c ↦
        ∀ f ∈ E(H₁), ∃ u v : V(H₁), (u : W) ∈ f ∧ (v : W) ∈ f ∧ c u ≠ c v
      have hc_const0 : ¬ P (fun _ ↦ 0) := fun hp ↦ by
        obtain ⟨e₀, he₀⟩ := he_nonempty
        obtain ⟨_, _, _, _, huv⟩ := hp e₀ he₀
        exact huv rfl
      have hc_const1 : ¬ P (fun _ ↦ 1) := fun hp ↦ by
        obtain ⟨e₀, he₀⟩ := he_nonempty
        obtain ⟨_, _, _, _, huv⟩ := hp e₀ he₀
        exact huv rfl
      have hc₀_ne0 : c₀ ≠ fun _ ↦ 0 := fun h ↦ by
        obtain ⟨x, hxV, hxe⟩ := hV_sdiff_ne
        have h1 : c₀ ⟨x, hxV⟩ = 1 := ite_eq_right hxe
        have h0 : c₀ ⟨x, hxV⟩ = 0 := congrFun h ⟨x, hxV⟩
        rw [h1] at h0; cases h0
      have hc₀_ne1 : c₀ ≠ fun _ ↦ 1 := fun h ↦ by
        obtain ⟨x, hxe⟩ := he_ne_empty
        have h0 : c₀ ⟨x, hsubV hxe⟩ = 0 := ite_eq_left hxe
        have h1 : c₀ ⟨x, hsubV hxe⟩ = 1 := congrFun h ⟨x, hsubV hxe⟩
        rw [h0] at h1; cases h1
      have h01_ne : (fun _ : V(H₁) ↦ (0 : Fin 2)) ≠ (fun _ ↦ 1) := fun h ↦ by
        obtain ⟨x, hxe⟩ := he_ne_empty
        have hEq := congrFun h ⟨x, hsubV hxe⟩
        cases hEq
      have hsub_compl : ({fun _ ↦ (0 : Fin 2), fun _ ↦ (1 : Fin 2), c₀} :
          Finset (V(H₁) → Fin 2)) ⊆ Finset.univ.filter (fun c ↦ ¬ P c) := by
        intro c hc
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ c, ?_⟩
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hc_const0
        · rcases Finset.mem_insert.mp hc with rfl | hc
          · exact hc_const1
          · rw [Finset.mem_singleton.mp hc]; exact hc₀_not_prop
      have hbad3 : 3 ≤ #(Finset.univ.filter (fun c : V(H₁) → Fin 2 ↦ ¬ P c)) := by
        have hc3 : #({fun _ ↦ (0 : Fin 2), fun _ ↦ (1 : Fin 2), c₀} :
            Finset (V(H₁) → Fin 2)) = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hc₀_ne1)]
          simp [Finset.mem_insert, Finset.mem_singleton, h01_ne, hc₀_ne0.symm]
        exact hc3 ▸ Finset.card_le_card hsub_compl
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (V(H₁) → Fin 2))) P
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard_V] at hpart
      have hc_sub : Fintype.card {c : V(H₁) → Fin 2 // P c} = #(Finset.univ.filter P) := by
        convert Fintype.card_subtype P
      rw [Hypergraph.chromaticCount_def, Nat.card_eq_fintype_card]
      change Fintype.card {c : V(H₁) → Fin 2 // P c} ≤ 2 ^ r - 3
      rw [hc_sub]
      omega
    omega
  obtain ⟨e₀, he₀⟩ := he_nonempty
  have hE_eq : E(H₁) = {V(H₁)} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨hall_eq_V e₀ he₀ ▸ he₀, fun e he ↦ hall_eq_V e he⟩
  have hu₁ : H₁.IsUniform r := fun e he ↦ by
    have heV : e = V(H₁) := Set.mem_singleton_iff.mp (hE_eq ▸ he)
    rw [heV]
    exact ⟨hV₁, hord⟩
  exact iso_sunflowerUniform_of_uniform_size_order le_rfl (by omega : 1 < r) le_rfl
    (Or.inr (by omega)) hV₁ hu₁ heq

/-- On `Fin r` (`2 ≤ r`), the single-edge sunflower `sunflowerFin r 1 r` ($SH(r, 1, r)$) is
unconditionally $\chi$-unique. -/
theorem isPUnique_chromaticPoly_sunflowerFin_self (r : ℕ) (hr : 2 ≤ r) :
    IsPUnique chromaticPoly (sunflowerFin r 1 r (by omega) le_rfl (one_dvd _)).toHypergraph :=
  IsPUnique.of_iso
    (uniformIsoToHypergraphIso
      (isoSunflowerFinUniform (k := 1) le_rfl (by omega) le_rfl (by omega) le_rfl (one_dvd _))).symm
    (isPUnique_chromaticPoly_sunflower_one r hr)

/-- Sperner $\chi$-uniqueness of $SH(n, 1, r)$ (**Tomescu 2004**): for all $r \ge 3$ and $k \ge 1$,
`(sunflowerUniform r 1 k _).toHypergraph` is Sperner $\chi$-unique. -/
theorem isSpernerPUnique_chromaticPoly_sunflower (r k : ℕ) (hr : 3 ≤ r) (hk : 1 ≤ k) :
    IsSpernerPUnique chromaticPoly (sunflowerUniform r 1 k (by omega)).toHypergraph := by
  classical
  have hV_S : V((sunflowerUniform r 1 k (by omega)).toHypergraph).Finite := Set.toFinite _
  have hs_S : IsSperner (sunflowerUniform r 1 k (by omega)).toHypergraph :=
    isSperner_of_isUniform (by omega) (sunflowerUniform r 1 k (by omega)).isUniform_toHypergraph
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · exact (isPUnique_chromaticPoly_sunflower_one r (by omega)).isSpernerPUnique hs_S
  · refine (isSpernerPUnique_def _ _).mpr ⟨hV_S, hs_S, fun {W} H₁ hV₁ hs₁ heq ↦ ?_⟩
    have hs₁_anti : IsAntichain (· ⊆ ·) E(H₁) := ((isSperner_def H₁).mp hs₁).2
    have hord : V(H₁).ncard = r + (k - 1) := by
      rw [← natDegree_chromaticPoly_of_sperner hV₁ hs₁, heq,
        natDegree_chromaticPoly_of_sperner hV_S hs_S, order_sunflowerUniform,
        sub_add_mul_eq_add_pred_mul (by omega) hk]
      omega
    have hvan : ∀ m, k < m → m < r + (k - 1) → (chromaticPoly.evalPoly H₁).coeff m = 0 := by
      intro m hm1 hm2
      rw [heq, ← HypergraphPolynomial.evalUniform_def]
      exact coeff_chromaticPoly_sunflowerUniform_top (by omega : 1 < r) (by omega) (by omega)
    have hsize_r : (chromaticPoly.evalPoly H₁).coeff k = -(k : ℤ) := by
      have hk_idx : k = (k - 1) * 1 + 1 := by omega
      rw [heq, ← HypergraphPolynomial.evalUniform_def]
      conv_lhs => arg 2; rw [hk_idx]
      exact coeff_chromaticPoly_sunflowerUniform_sub le_rfl (by omega : 1 < r) hk
    obtain ⟨hmin, hEr_card⟩ :=
      ge_and_ncard_eq_of_sperner_coeff_chromaticPoly hV₁ hs₁ (by omega) hk hord hvan hsize_r
    have hcoeff_pred : (chromaticPoly.evalPoly H₁).coeff (k - 1) = (k.choose 2 : ℤ) := by
      have hk_idx : k - 1 = (k - 2) * 1 + 1 := by omega
      rw [heq, ← HypergraphPolynomial.evalUniform_def]
      conv_lhs => arg 2; rw [hk_idx]
      exact coeff_chromaticPoly_sunflowerUniform_sub_sub le_rfl (by omega : 1 < r) hk2
    obtain ⟨core, hcore_card, hcore_sub, hcore_inter⟩ :=
      exists_core_of_sperner_coeff_pred_eq_choose_two hV₁ hs₁ hr hk2 hord hmin hEr_card hcoeff_pred
    set Er : Set (Set W) := {e ∈ E(H₁) | e.ncard = r}
    have hEr_sub : Er ⊆ E(H₁) := fun _ h ↦ h.1
    have hE₁fin : E(H₁).Finite := H₁.finite_edgeSet_of_finite_vertexSet hV₁
    have hEr_fin : Er.Finite := hE₁fin.subset hEr_sub
    have : Finite Er := hEr_fin.to_subtype
    let _ : Fintype Er := Fintype.ofFinite Er
    let eEmb : Er ≃ Fin k := Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hEr_card])
    let edgeAt : Fin k → Set W := fun j ↦ (eEmb.symm j).1
    have hedge_Er : ∀ j : Fin k, edgeAt j ∈ Er := fun j ↦ (eEmb.symm j).2
    have hedge_inj : Function.Injective edgeAt := fun _ _ h ↦ eEmb.symm.injective (Subtype.ext h)
    have hedge_surj : ∀ e ∈ Er, ∃ j : Fin k, edgeAt j = e := fun e he ↦
      ⟨eEmb ⟨e, he⟩, congrArg Subtype.val (eEmb.symm_apply_apply ⟨e, he⟩)⟩
    let Hsub := H₁.spanningSub Er
    have hV_sub : V(Hsub).Finite := by simpa [Hsub] using hV₁
    have hHsub_E : E(Hsub) = Er := Set.inter_eq_self_of_subset_left hEr_sub
    have hHsub_u : Hsub.IsUniform r := fun e he ↦ by
      rw [hHsub_E] at he
      exact ⟨H₁.finite_of_mem_edgeSet hV₁ he.1, he.2⟩
    have hpet_disj : Pairwise fun j₁ j₂ : Fin k ↦ Disjoint (edgeAt j₁ \ core) (edgeAt j₂ \ core) :=
      fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun w ⟨hw1, hwc⟩ ⟨hw2, _⟩ ↦ hwc <| by
        rw [← hcore_inter (edgeAt j₁) (hedge_Er j₁).1 (hedge_Er j₁).2
          (edgeAt j₂) (hedge_Er j₂).1 (hedge_Er j₂).2 (fun h ↦ hne (hedge_inj h))]
        exact ⟨hw1, hw2⟩
    obtain ⟨ψ⟩ := iso_sunflowerUniform_of_core_petals (H := Hsub) (p := 1)
      (by omega : 1 < r) hk hV_sub hHsub_u
      (by simpa [Hsub] using (hord.trans (by omega : r + (k - 1) = r - 1 + k * 1)))
      edgeAt (fun j ↦ hHsub_E.symm ▸ hedge_Er j) (fun e he ↦ hedge_surj e (hHsub_E ▸ he))
      core hcore_card (fun j ↦ hcore_sub (edgeAt j) (hedge_Er j).1 (hedge_Er j).2) hpet_disj
    have hE_eq : E(H₁) = Er := by
      refine Set.Subset.antisymm (fun g hg ↦ ?_) hEr_sub
      by_contra hg_not
      have hg_gt : r < g.ncard := lt_of_le_of_ne (hmin g hg) (fun h ↦ hg_not ⟨hg, h.symm⟩)
      have hnot_core_sub : ¬ core ⊆ g := by
        intro hcg
        have hcore_fin : core.Finite :=
          (H₁.finite_of_mem_edgeSet hV₁ (hedge_Er ⟨0, hk⟩).1).subset
            (hcore_sub _ (hedge_Er ⟨0, hk⟩).1 (hedge_Er ⟨0, hk⟩).2)
        have hgsdiff_pos : 0 < (g \ core).ncard := by
          have hp := Set.ncard_sdiff_add_ncard_of_subset hcg (H₁.finite_of_mem_edgeSet hV₁ hg)
          rw [hcore_card] at hp; omega
        obtain ⟨w, hwg, hwc⟩ := (Set.ncard_pos (H₁.finite_of_mem_edgeSet hV₁ hg).sdiff).mp
          hgsdiff_pos
        have hcov_V : ⋃₀ Er = V(H₁) := by
          have h_u_sub : core ∪ (⋃ j ∈ (Finset.univ : Finset (Fin k)), (edgeAt j \ core)) ⊆
              ⋃₀ Er := by
            refine Set.union_subset (fun x hx ↦ Set.mem_sUnion_of_mem
              (hcore_sub _ (hedge_Er ⟨0, hk⟩).1 (hedge_Er ⟨0, hk⟩).2 hx) (hedge_Er ⟨0, hk⟩)) ?_
            intro x hx
            obtain ⟨j, -, hxj⟩ := Set.mem_iUnion₂.mp hx
            exact Set.mem_sUnion_of_mem hxj.1 (hedge_Er j)
          have hbi_eq : (⋃ j ∈ (Finset.univ : Finset (Fin k)), (edgeAt j \ core)).ncard = k := by
            have h1 : ∀ s : Finset (Fin k),
                (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (edgeAt a \ core) (edgeAt b \ core)) →
                (⋃ j ∈ s, (edgeAt j \ core)).ncard = ∑ j ∈ s, (edgeAt j \ core).ncard := by
              intro s; induction s using Finset.induction_on with
              | empty => intro _; simp
              | @insert a s ha ih =>
                intro hd
                rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
                  Set.ncard_union_eq
                    (Set.disjoint_iUnion₂_right.mpr fun b hb ↦
                      hd a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
                        (fun h ↦ ha (h ▸ hb)))
                    ((H₁.finite_of_mem_edgeSet hV₁ (hedge_Er a).1).sdiff)
                    (Set.Finite.biUnion (Finset.finite_toSet s)
                      fun j _ ↦ (H₁.finite_of_mem_edgeSet hV₁ (hedge_Er j).1).sdiff),
                  ih (fun x hx y hy hxy ↦ hd x (Finset.mem_insert_of_mem hx)
                    y (Finset.mem_insert_of_mem hy) hxy)]
            have hpet1 : ∀ j : Fin k, (edgeAt j \ core).ncard = 1 := fun j ↦ by
              have hp := Set.ncard_sdiff_add_ncard_of_subset
                (hcore_sub _ (hedge_Er j).1 (hedge_Er j).2)
                (H₁.finite_of_mem_edgeSet hV₁ (hedge_Er j).1)
              rw [hcore_card, (hedge_Er j).2] at hp; omega
            rw [h1 Finset.univ (fun a _ b _ hab ↦ hpet_disj hab),
              Finset.sum_congr rfl fun j _ ↦ hpet1 j, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_one]
          have hdisj_cu : Disjoint core
              (⋃ j ∈ (Finset.univ : Finset (Fin k)), (edgeAt j \ core)) := by
            rw [Set.disjoint_iUnion₂_right]; exact fun _ _ ↦ disjoint_sdiff_self_right
          have hu_card : (core ∪ ⋃ j ∈ (Finset.univ : Finset (Fin k)),
              (edgeAt j \ core)).ncard = r + (k - 1) := by
            rw [Set.ncard_union_eq hdisj_cu hcore_fin
              (Set.Finite.biUnion (Finset.finite_toSet _)
                fun j _ ↦ (H₁.finite_of_mem_edgeSet hV₁ (hedge_Er j).1).sdiff),
              hcore_card, hbi_eq]
            omega
          have hsU_sub_V : ⋃₀ Er ⊆ V(H₁) := fun x hx ↦ by
            obtain ⟨e, he, hxe⟩ := Set.mem_sUnion.mp hx
            exact H₁.mem_vertexSet_of_mem_edgeSet he.1 hxe
          exact Set.eq_of_subset_of_ncard_le hsU_sub_V
            (by rw [hord, ← hu_card]; exact Set.ncard_le_ncard h_u_sub (hV₁.subset hsU_sub_V)) hV₁
        have hwEr : w ∈ ⋃₀ Er := hcov_V.symm ▸ H₁.mem_vertexSet_of_mem_edgeSet hg hwg
        obtain ⟨e_w, he_w, hwe⟩ := Set.mem_sUnion.mp hwEr
        have hew_sdiff : e_w \ core = {w} := by
          have hp := Set.ncard_sdiff_add_ncard_of_subset (hcore_sub e_w he_w.1 he_w.2)
            (H₁.finite_of_mem_edgeSet hV₁ he_w.1)
          rw [hcore_card, he_w.2] at hp
          exact (Set.eq_of_subset_of_ncard_le
            (Set.singleton_subset_iff.mpr (⟨hwe, hwc⟩ : w ∈ e_w \ core))
            (by rw [Set.ncard_singleton]; omega)
            (H₁.finite_of_mem_edgeSet hV₁ he_w.1).sdiff).symm
        have hew_sub_g : e_w ⊆ g := by
          intro z hz
          by_cases hzc : z ∈ core
          · exact hcg hzc
          · have hzw : z = w := Set.mem_singleton_iff.mp (hew_sdiff ▸ ⟨hz, hzc⟩)
            exact hzw ▸ hwg
        have hew_ne_g : e_w ≠ g := fun hEq ↦ by rw [← hEq, he_w.2] at hg_gt; omega
        exact hs₁_anti he_w.1 hg hew_ne_g hew_sub_g
      obtain ⟨c₀, hc₀_core, hc₀_ng⟩ := Set.not_subset.mp hnot_core_sub
      obtain ⟨c₁, hc₁_core, hc₁_ne⟩ :=
        Set.exists_ne_of_one_lt_ncard (by omega : 1 < core.ncard) c₀
      have hc₀V : c₀ ∈ V(H₁) := H₁.mem_vertexSet_of_mem_edgeSet (hedge_Er ⟨0, hk⟩).1
        (hcore_sub _ (hedge_Er ⟨0, hk⟩).1 (hedge_Er ⟨0, hk⟩).2 hc₀_core)
      have hc₁V : c₁ ∈ V(H₁) := H₁.mem_vertexSet_of_mem_edgeSet (hedge_Er ⟨0, hk⟩).1
        (hcore_sub _ (hedge_Er ⟨0, hk⟩).1 (hedge_Er ⟨0, hk⟩).2 hc₁_core)
      have hc2_eq : H₁.chromaticCount 2 = Hsub.chromaticCount 2 := by
        have hpoly_sub : chromaticPoly.evalPoly Hsub =
            chromaticPoly.evalPoly (sunflowerUniform r 1 k (by omega)).toHypergraph :=
          chromaticPoly.evalPoly_eq_of_iso hV_sub ψ
        have heval := congrArg (Polynomial.eval ((2 : ℕ) : ℤ)) (heq.trans hpoly_sub.symm)
        rw [eval_chromaticPoly_natCast hV₁ 2, eval_chromaticPoly_natCast hV_sub 2] at heval
        exact Int.ofNat.inj heval
      have : Finite V(H₁) := hV₁.to_subtype
      let _ : Fintype V(H₁) := Fintype.ofFinite V(H₁)
      let P_H₁ : (V(H₁) → Fin 2) → Prop := fun col ↦
        ∀ e ∈ E(H₁), ∃ u v : V(H₁), (u : W) ∈ e ∧ (v : W) ∈ e ∧ col u ≠ col v
      let P_sub : (V(H₁) → Fin 2) → Prop := fun col ↦
        ∀ e ∈ Er, ∃ u v : V(H₁), (u : W) ∈ e ∧ (v : W) ∈ e ∧ col u ≠ col v
      let col₀ : V(H₁) → Fin 2 := fun u ↦ if u.1 = c₀ then 1 else 0
      have hcol_sub : P_sub col₀ := fun e he ↦
        ⟨⟨c₀, hc₀V⟩, ⟨c₁, hc₁V⟩, hcore_sub e he.1 he.2 hc₀_core,
          hcore_sub e he.1 he.2 hc₁_core, by
          have hc0 : col₀ ⟨c₀, hc₀V⟩ = 1 := ite_eq_left rfl
          have hc1 : col₀ ⟨c₁, hc₁V⟩ = 0 := ite_eq_right hc₁_ne
          rw [hc0, hc1]; decide⟩
      have hcol_not_H₁ : ¬ P_H₁ col₀ := fun hp ↦ by
        obtain ⟨u, v, hu, hv, huv⟩ := hp g hg
        have hu0 : col₀ u = 0 := ite_eq_right (fun h : u.1 = c₀ ↦ hc₀_ng (h ▸ hu))
        have hv0 : col₀ v = 0 := ite_eq_right (fun h : v.1 = c₀ ↦ hc₀_ng (h ▸ hv))
        exact huv (hu0.trans hv0.symm)
      have hssub : Finset.univ.filter P_H₁ ⊂ Finset.univ.filter P_sub := by
        rw [Finset.ssubset_iff_of_subset (fun col hcol ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ col,
            fun e he ↦ ((Finset.mem_filter.mp hcol).2 : P_H₁ col) e (hEr_sub he)⟩)]
        exact ⟨col₀, Finset.mem_filter.mpr ⟨Finset.mem_univ col₀, hcol_sub⟩,
          fun hm ↦ hcol_not_H₁ (Finset.mem_filter.mp hm).2⟩
      have hlt_card := Finset.card_lt_card hssub
      have hc_H₁ : H₁.chromaticCount 2 = #(Finset.univ.filter P_H₁) := by
        rw [Hypergraph.chromaticCount_def, Nat.card_eq_fintype_card]
        convert Fintype.card_subtype P_H₁
      have hc_sub : Hsub.chromaticCount 2 = #(Finset.univ.filter P_sub) := by
        rw [Hypergraph.chromaticCount_def]
        have hEquiv : {c : V(Hsub) → Fin 2 //
            ∀ e ∈ E(Hsub), ∃ u v : V(Hsub), (u : W) ∈ e ∧ (v : W) ∈ e ∧ c u ≠ c v} ≃
            {c : V(H₁) → Fin 2 // P_sub c} :=
          { toFun := fun ⟨c, hc⟩ ↦ ⟨c, fun e he ↦ hc e (hHsub_E.symm ▸ he)⟩
            invFun := fun ⟨c, hc⟩ ↦ ⟨c, fun e he ↦ hc e (hHsub_E ▸ he)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr hEquiv, Nat.card_eq_fintype_card]
        convert Fintype.card_subtype P_sub
      omega
    have hHsub_eq : Hsub = H₁ := Hypergraph.ext rfl (hHsub_E.trans hE_eq.symm)
    exact ⟨hHsub_eq ▸ ψ⟩

/-- On `Fin n` ($n = r + k - 1$ with $r \ge 3$ and $k \ge 1$, equivalently $3 \le r \le n$),
`sunflowerFin n 1 r` ($SH(n, 1, r)$) is Sperner $\chi$-unique. -/
theorem isSpernerPUnique_chromaticPoly_sunflowerFin (n r k : ℕ) (hr : 3 ≤ r) (hk : 1 ≤ k)
    (hn : n = r + k - 1) :
    IsSpernerPUnique chromaticPoly
      (sunflowerFin n 1 r (by omega) (by omega) (one_dvd _)).toHypergraph :=
  IsSpernerPUnique.of_iso
    (uniformIsoToHypergraphIso
      (isoSunflowerFinUniform (k := k) le_rfl (by omega) hk (by omega) (by omega) (one_dvd _))).symm
    (isSpernerPUnique_chromaticPoly_sunflower r k hr hk)

/-- Every $r$-uniform single-complement sunflower $SH(r + k - 1, 1, r)$ (`3 ≤ r`, `1 ≤ k`) is
$r$-$\chi$-unique (`IsUniformPUnique r chromaticPoly`). -/
theorem isUniformPUnique_chromaticPoly_sunflower_one_petal (r k : ℕ) (hr : 3 ≤ r) (hk : 1 ≤ k) :
    IsUniformPUnique r chromaticPoly (sunflowerUniform r 1 k (by omega)).toHypergraph :=
  (isSpernerPUnique_chromaticPoly_sunflower r k hr hk).isUniformPUnique (by omega)
    (sunflowerUniform r 1 k (by omega)).isUniform_toHypergraph

end SunflowerSpernerUniqueness

/-! ### 3. Uniform Sunflower $r$-$\chi$-Uniqueness (`SH(n, p, r)`, Tomescu 2007) -/

section SunflowerUniformUniqueness

private lemma chromaticCount_loosePath (r : ℕ) (hr : 2 ≤ r) (k c : ℕ) :
    ((TauCeti.UniformHypergraph.loosePath r k).toHypergraph.chromaticCount c : ℤ) =
      (c : ℤ) * ((c : ℤ) ^ (r - 1) - 1) ^ k := by
  classical
  induction k with
  | zero =>
    let P0 := TauCeti.UniformHypergraph.loosePath r 0
    rw [P0.toHypergraph.chromaticCount_eq_card_isProperColoring P0.toHypergraph_vertexSet]
    have hall : {f : Fin (1 + (r - 1) * 0) → Fin c // P0.toHypergraph.IsProperColoring f} ≃
        (Fin (1 + (r - 1) * 0) → Fin c) :=
      { toFun := Subtype.val
        invFun := fun f ↦ ⟨f, by
          rw [Hypergraph.isProperColoring_def]
          intro e he
          rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
          obtain ⟨g, hg, _⟩ := he
          obtain ⟨j, _⟩ := TauCeti.UniformHypergraph.mem_edges_loosePath_iff.mp hg
          exact Fin.elim0 j⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hall, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, mul_zero, add_zero, pow_one, pow_zero, mul_one]
  | succ k ih =>
    let Pprev := TauCeti.UniformHypergraph.loosePath r k
    let Pnext := TauCeti.UniformHypergraph.loosePath r (k + 1)
    rw [Pnext.toHypergraph.chromaticCount_eq_card_isProperColoring Pnext.toHypergraph_vertexSet,
      Nat.card_eq_fintype_card]
    rcases Nat.eq_zero_or_pos c with rfl | hcpos
    · have : IsEmpty {f : Fin (1 + (r - 1) * (k + 1)) → Fin 0 //
          Pnext.toHypergraph.IsProperColoring f} :=
        ⟨fun ⟨f, _⟩ ↦ Fin.elim0 (f ⟨0, by omega⟩)⟩
      rw [Fintype.card_eq_zero]; simp
    · let n := 1 + (r - 1) * k
      let n' := 1 + (r - 1) * (k + 1)
      have hn_lt : n ≤ n' := by
        have : (r - 1) * k ≤ (r - 1) * (k + 1) := Nat.mul_le_mul_left _ (Nat.le_succ k)
        omega
      let prefixOf (f : Fin n' → Fin c) : Fin n → Fin c :=
        fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 hn_lt⟩
      let tailOf (f : Fin n' → Fin c) : Fin (r - 1) → Fin c := fun t ↦
        f ⟨(r - 1) * k + 1 + t.1, by
          have : (r - 1) * k + (r - 1) = (r - 1) * (k + 1) := by ring
          dsimp [n']; omega⟩
      let join (g : Fin n → Fin c) (h : Fin (r - 1) → Fin c) : Fin n' → Fin c := fun i ↦
        if hi : i.1 < n then g ⟨i.1, hi⟩ else h ⟨i.1 - n, by
          have hi2 := i.2; dsimp [n'] at hi2
          have : (r - 1) * k + (r - 1) = (r - 1) * (k + 1) := by ring
          dsimp [n] at *; omega⟩
      have hprop_iff : ∀ g : Fin n → Fin c, ∀ h : Fin (r - 1) → Fin c,
          Pnext.toHypergraph.IsProperColoring (join g h) ↔
            Pprev.toHypergraph.IsProperColoring g ∧
              h ≠ (fun _ ↦ g ⟨(r - 1) * k, by dsimp [n]; omega⟩) := by
        intro g h
        have helast : ∀ v : Fin n', v ∈ TauCeti.UniformHypergraph.loosePathEdge r (k + 1)
            ⟨k, Nat.lt_succ_self k⟩ ↔ (r - 1) * k ≤ v.1 := fun v ↦ by
          rw [TauCeti.UniformHypergraph.mem_loosePathEdge_iff]
          dsimp
          have hv2 := v.2; dsimp [n'] at hv2
          have h1 : (r - 1) * k + r = 1 + (r - 1) * (k + 1) := by
            have : (r - 1) * k + (r - 1) = (r - 1) * (k + 1) := by ring
            omega
          exact ⟨fun ⟨hlo, _⟩ ↦ hlo, fun hlo ↦ ⟨hlo, by omega⟩⟩
        have hjoin_lt : ∀ {v : Fin n'} (hv : v.1 < n), join g h v = g ⟨v.1, hv⟩ :=
          fun hv ↦ dite_eq_left hv
        have hjoin_ge : ∀ {v : Fin n'} (hv : n ≤ v.1),
            join g h v = h ⟨v.1 - n, by
              have hv2 := v.2; dsimp [n'] at hv2
              have : (r - 1) * k + (r - 1) = (r - 1) * (k + 1) := by ring
              dsimp [n] at *; omega⟩ :=
          fun hv ↦ dite_eq_right (not_lt_of_ge hv)
        rw [Hypergraph.isProperColoring_def, Hypergraph.isProperColoring_def]
        simp only [TauCeti.UniformHypergraph.toHypergraph_edgeSet]
        constructor
        · intro hp
          refine ⟨fun e ⟨f, hf, hfe⟩ ↦ ?_, fun heq_h ↦ ?_⟩
          · obtain ⟨j, rfl⟩ := TauCeti.UniformHypergraph.mem_edges_loosePath_iff.mp hf
            rw [← hfe]
            obtain ⟨u, hu, v, hv, huv⟩ := hp _ ⟨_,
              TauCeti.UniformHypergraph.mem_edges_loosePath_iff.mpr
                ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, rfl⟩, rfl⟩
            rw [Finset.mem_coe, TauCeti.UniformHypergraph.mem_loosePathEdge_iff] at hu hv
            have hm_le : (r - 1) * j.1 + r ≤ n := by
              have hle : (r - 1) * (j.1 + 1) ≤ (r - 1) * k := Nat.mul_le_mul_left _ j.2
              have hmul : (r - 1) * j.1 + (r - 1) = (r - 1) * (j.1 + 1) := by ring
              dsimp [n]; omega
            have hu_lt : u.1 < n := by dsimp at hu; omega
            have hv_lt : v.1 < n := by dsimp at hv; omega
            rw [hjoin_lt hu_lt, hjoin_lt hv_lt] at huv
            exact ⟨⟨u.1, hu_lt⟩, Finset.mem_coe.mpr
              (TauCeti.UniformHypergraph.mem_loosePathEdge_iff.mpr ⟨hu.1, hu.2⟩), ⟨v.1, hv_lt⟩,
              Finset.mem_coe.mpr (TauCeti.UniformHypergraph.mem_loosePathEdge_iff.mpr
                ⟨hv.1, hv.2⟩), huv⟩
          · obtain ⟨u, hu, v, hv, huv⟩ := hp _ ⟨_,
              TauCeti.UniformHypergraph.mem_edges_loosePath_iff.mpr
                ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩, rfl⟩
            rw [Finset.mem_coe, helast] at hu hv
            have hu_col : join g h u = g ⟨(r - 1) * k, by dsimp [n]; omega⟩ := by
              by_cases hu_eq : u.1 = (r - 1) * k
              · have hu_lt : u.1 < n := by dsimp [n]; omega
                rw [hjoin_lt hu_lt]; congr 1; exact Fin.ext hu_eq
              · have hu_ge : n ≤ u.1 := by dsimp [n]; omega
                rw [hjoin_ge hu_ge, heq_h]
            have hv_col : join g h v = g ⟨(r - 1) * k, by dsimp [n]; omega⟩ := by
              by_cases hv_eq : v.1 = (r - 1) * k
              · have hv_lt : v.1 < n := by dsimp [n]; omega
                rw [hjoin_lt hv_lt]; congr 1; exact Fin.ext hv_eq
              · have hv_ge : n ≤ v.1 := by dsimp [n]; omega
                rw [hjoin_ge hv_ge, heq_h]
            exact huv (hu_col.trans hv_col.symm)
        · rintro ⟨hg, hh⟩ _ ⟨f, hf, rfl⟩
          obtain ⟨j, rfl⟩ := TauCeti.UniformHypergraph.mem_edges_loosePath_iff.mp hf
          by_cases hjk : j.1 < k
          · obtain ⟨u, hu, v, hv, huv⟩ := hg _ ⟨_,
              TauCeti.UniformHypergraph.mem_edges_loosePath_iff.mpr ⟨⟨j.1, hjk⟩, rfl⟩, rfl⟩
            rw [Finset.mem_coe, TauCeti.UniformHypergraph.mem_loosePathEdge_iff] at hu hv
            let u' : Fin n' := ⟨u.1, lt_of_lt_of_le u.2 hn_lt⟩
            let v' : Fin n' := ⟨v.1, lt_of_lt_of_le v.2 hn_lt⟩
            refine ⟨u', Finset.mem_coe.mpr (TauCeti.UniformHypergraph.mem_loosePathEdge_iff.mpr
              ⟨hu.1, hu.2⟩), v', Finset.mem_coe.mpr
              (TauCeti.UniformHypergraph.mem_loosePathEdge_iff.mpr ⟨hv.1, hv.2⟩), ?_⟩
            rw [hjoin_lt u.2, hjoin_lt v.2]; exact huv
          · have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.2; dsimp; omega)
            rw [hj_eq]
            have hex : ∃ t : Fin (r - 1), h t ≠ g ⟨(r - 1) * k, by dsimp [n]; omega⟩ := by
              by_contra! hall
              exact hh (funext hall)
            obtain ⟨t, ht⟩ := hex
            let u' : Fin n' := ⟨(r - 1) * k, by dsimp [n']; omega⟩
            let v' : Fin n' := ⟨n + t.1, by
              have : (r - 1) * k + (r - 1) = (r - 1) * (k + 1) := by ring
              dsimp [n, n']; omega⟩
            have hu_mem : u' ∈ TauCeti.UniformHypergraph.loosePathEdge r (k + 1)
                ⟨k, Nat.lt_succ_self k⟩ := (helast u').mpr le_rfl
            have hv_mem : v' ∈ TauCeti.UniformHypergraph.loosePathEdge r (k + 1)
                ⟨k, Nat.lt_succ_self k⟩ := (helast v').mpr (by dsimp [v', n]; omega)
            refine ⟨v', Finset.mem_coe.mpr hv_mem, u', Finset.mem_coe.mpr hu_mem, ?_⟩
            have hv_col : join g h v' = h t := by
              rw [hjoin_ge (by dsimp [v']; omega)]
              congr 1; ext; dsimp [v']; omega
            have hu_col : join g h u' = g ⟨(r - 1) * k, by dsimp [n]; omega⟩ :=
              hjoin_lt (by dsimp [u', n]; omega)
            rw [hv_col, hu_col]; exact ht
      let A := {g : Fin n → Fin c // Pprev.toHypergraph.IsProperColoring g}
      let B := Fin (r - 1) → Fin c
      let Q : A × B → Prop := fun p ↦ p.2 ≠ fun _ ↦ p.1.1 ⟨(r - 1) * k, by dsimp [n]; omega⟩
      let eSplit : {f : Fin n' → Fin c // Pnext.toHypergraph.IsProperColoring f} ≃
          {p : A × B // Q p} :=
        { toFun := fun ⟨f, hf⟩ ↦
            have hfj : f = join (prefixOf f) (tailOf f) := funext fun i ↦ by
              by_cases hi : i.1 < n
              · simp [join, prefixOf, dite_eq_left hi]
              · simp only [join, tailOf, dite_eq_right hi]
                congr 1; ext; dsimp [n]; omega
            let pair := (hprop_iff (prefixOf f) (tailOf f)).mp (hfj ▸ hf)
            ⟨(⟨prefixOf f, pair.1⟩, tailOf f), pair.2⟩
          invFun := fun ⟨⟨g, h⟩, hq⟩ ↦ ⟨join g.1 h, (hprop_iff g.1 h).mpr ⟨g.2, hq⟩⟩
          left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ by
            by_cases hi : i.1 < n
            · simp [join, prefixOf, dite_eq_left hi]
            · simp only [join, tailOf, dite_eq_right hi]
              congr 1; ext; dsimp [n]; omega)
          right_inv := fun ⟨⟨⟨g, _⟩, h⟩, _⟩ ↦ by
            have hg' : prefixOf (join g h) = g := funext fun i ↦ by
              simp [prefixOf, join, dite_eq_left i.2]
            have hh' : tailOf (join g h) = h := funext fun t ↦ by
              have hge : ¬ ((r - 1) * k + 1 + t.1 < n) := by dsimp [n]; omega
              simp only [tailOf, join, dite_eq_right hge]
              congr 1; ext; dsimp [n]; omega
            exact Subtype.ext (Prod.ext (Subtype.ext hg') hh') }
      let eSigma : {p : A × B // Q p} ≃
          Σ g : A, {h : B // h ≠ fun _ ↦ g.1 ⟨(r - 1) * k, by dsimp [n]; omega⟩} :=
        { toFun := fun ⟨⟨g, h⟩, hq⟩ ↦ ⟨g, ⟨h, hq⟩⟩
          invFun := fun ⟨g, ⟨h, hq⟩⟩ ↦ ⟨⟨g, h⟩, hq⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hcard_next : Fintype.card {f : Fin n' → Fin c // Pnext.toHypergraph.IsProperColoring f} =
          Fintype.card A * (c ^ (r - 1) - 1) := by
        rw [Fintype.card_congr (eSplit.trans eSigma), Fintype.card_sigma]
        have hfib : ∀ g : A,
            Fintype.card {h : B //
              h ≠ fun _ ↦ g.1 ⟨(r - 1) * k, by dsimp [n]; omega⟩} = c ^ (r - 1) - 1 := by
          intro g
          let b₀ : B := fun _ ↦ g.1 ⟨(r - 1) * k, by dsimp [n]; omega⟩
          have hc_sub : Fintype.card {h : B // h ≠ b₀} =
              #(Finset.univ.filter fun h : B ↦ h ≠ b₀) := by
            convert Fintype.card_subtype (fun h : B ↦ h ≠ b₀)
          have heq_s : (Finset.univ.filter fun h : B ↦ h ≠ b₀) = Finset.univ.erase b₀ := by
            ext h; simp [Finset.mem_erase]
          rw [hc_sub, heq_s, Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ]
          dsimp only [B]
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hprev_eq : Pprev.toHypergraph.chromaticCount c = Fintype.card A := by
        rw [Pprev.toHypergraph.chromaticCount_eq_card_isProperColoring Pprev.toHypergraph_vertexSet,
          Nat.card_eq_fintype_card]
      rw [hcard_next, Nat.cast_mul, ← hprev_eq, ih]
      have h1 : 1 ≤ c ^ (r - 1) := Nat.one_le_pow (r - 1) c hcpos
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
      ring

/-- Main positive case of uniform sunflower chromatic uniqueness (**Tomescu 2007**): for all
$r \ge 3$, $k \ge 1$, and $1 \le p \le r - 2$, `(sunflowerUniform r p k _).toHypergraph` is
$r$-$\chi$-unique. -/
theorem isUniformPUnique_chromaticPoly_sunflower_of_le_sub_two (r p k : ℕ) (hr : 3 ≤ r)
    (hp1 : 1 ≤ p) (hpr : p ≤ r - 2) (hk : 1 ≤ k) :
    IsUniformPUnique r chromaticPoly (sunflowerUniform r p k (by omega)).toHypergraph :=
  (isUniformPUnique_def _ _ _).mpr
    ⟨Set.toFinite _, (sunflowerUniform r p k (by omega)).isUniform_toHypergraph,
      fun {_} H₁ hV₁ hu₁ heq ↦ iso_sunflowerUniform_of_uniform_size_order hp1 (by omega : p < r) hk
        (Or.inl hpr) hV₁ hu₁ heq⟩

/-- On `Fin n` ($n = r + (k - 1)p$), for all $r \ge 3$, $k \ge 1$, and $1 \le p \le r - 2$,
`sunflowerFin n p r` ($SH(n, p, r)$) is $r$-$\chi$-unique. -/
theorem isUniformPUnique_chromaticPoly_sunflowerFin_of_le_sub_two (n r p k : ℕ) (hr : 3 ≤ r)
    (hp1 : 1 ≤ p) (hpr : p ≤ r - 2) (hk : 1 ≤ k) (hn : n = r + (k - 1) * p) :
    IsUniformPUnique r chromaticPoly
      (sunflowerFin n p r (by omega) (by omega) ⟨k - 1, by rw [mul_comm]; omega⟩).toHypergraph :=
  IsUniformPUnique.of_iso
    (uniformIsoToHypergraphIso
      (isoSunflowerFinUniform (k := k) hp1 (by omega) hk hn (by omega) _)).symm
    (isUniformPUnique_chromaticPoly_sunflower_of_le_sub_two r p k hr hp1 hpr hk)

/-- Boundary positive case (`p = r - 1`, `k = 1` or `k = 2`): for all $r \ge 3$ and
$k \in \{1, 2\}$, `(sunflowerUniform r (r - 1) k _).toHypergraph` is $r$-$\chi$-unique. -/
theorem isUniformPUnique_chromaticPoly_sunflower_pred_one_or_two (r k : ℕ) (hr : 3 ≤ r)
    (hk : k = 1 ∨ k = 2) :
    IsUniformPUnique r chromaticPoly (sunflowerUniform r (r - 1) k (by omega)).toHypergraph :=
  (isUniformPUnique_def _ _ _).mpr
    ⟨Set.toFinite _, (sunflowerUniform r (r - 1) k (by omega)).isUniform_toHypergraph,
      fun {_} H₁ hV₁ hu₁ heq ↦ iso_sunflowerUniform_of_uniform_size_order (by omega) (by omega)
        (by rcases hk with rfl | rfl <;> omega) (Or.inr (by rcases hk with rfl | rfl <;> omega))
        hV₁ hu₁ heq⟩

/-- On `Fin n` ($n = r + (k - 1)(r - 1)$), for all $r \ge 3$ and $k \in \{1, 2\}$,
`sunflowerFin n (r - 1) r` ($SH(n, r - 1, r)$) is $r$-$\chi$-unique. -/
theorem isUniformPUnique_chromaticPoly_sunflowerFin_pred_one_or_two (n r k : ℕ) (hr : 3 ≤ r)
    (hk : k = 1 ∨ k = 2) (hn : n = r + (k - 1) * (r - 1)) :
    IsUniformPUnique r chromaticPoly
      (sunflowerFin n (r - 1) r (by omega) (by rcases hk with rfl | rfl <;> omega)
        ⟨k - 1, by rw [mul_comm]; omega⟩).toHypergraph :=
  IsUniformPUnique.of_iso
    (uniformIsoToHypergraphIso
      (isoSunflowerFinUniform (k := k) (by omega) (by omega)
        (by rcases hk with rfl | rfl <;> omega) hn _ _)).symm
    (isUniformPUnique_chromaticPoly_sunflower_pred_one_or_two r k hr hk)

/-- Boundary negative case (`p = r - 1`, `k ≥ 3`): for all $r \ge 3$ and $k \ge 3$,
`(sunflowerUniform r (r - 1) k _).toHypergraph` is **not** $r$-$\chi$-unique, as witnessed by the
canonical loose path `TauCeti.UniformHypergraph.loosePath r k`. -/
theorem not_isUniformPUnique_chromaticPoly_sunflower_pred_of_three_le (r k : ℕ) (hr : 3 ≤ r)
    (hk : 3 ≤ k) :
    ¬ IsUniformPUnique r chromaticPoly
        (sunflowerUniform r (r - 1) k (by omega)).toHypergraph := by
  intro huniq
  let P := TauCeti.UniformHypergraph.loosePath r k
  have heq : chromaticPoly.evalPoly P.toHypergraph =
      chromaticPoly.evalPoly (sunflowerUniform r (r - 1) k (by omega)).toHypergraph := by
    rw [← HypergraphPolynomial.evalUniform_def (H := sunflowerUniform r (r - 1) k (by omega)),
      chromaticPoly_sunflowerUniform (by omega : r - 1 < r)]
    symm
    refine eq_chromaticPoly_of_forall_eval_natCast (Set.toFinite _) fun c ↦ ?_
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one]
    rw [chromaticCount_loosePath r (by omega) k c]
    have hr1 : r - (r - 1) = 1 := by omega
    rw [hr1, pow_one, sub_self, zero_mul, zero_add]
  obtain ⟨φ⟩ := ((isUniformPUnique_def _ _ _).mp huniq).2.2 P.toHypergraph (Set.toFinite _)
    P.isUniform_toHypergraph heq
  have hdeg_S : (sunflowerUniform r (r - 1) k (by omega)).toHypergraph.degree
      (Sum.inl ⟨0, by omega⟩) = k :=
    toHypergraph_degree_sunflowerUniform_inl (by omega) (by omega) ⟨0, by omega⟩
  have hv0 : (Sum.inl ⟨0, by omega⟩ : SunflowerVert r (r - 1) k) ∈
      V((sunflowerUniform r (r - 1) k (by omega)).toHypergraph) := by simp
  let u := φ.symm.toEquiv ⟨Sum.inl ⟨0, by omega⟩, hv0⟩
  have hdeg_eq := degree_eq_of_iso φ u
  have hφu : (φ.toEquiv u : SunflowerVert r (r - 1) k) = Sum.inl ⟨0, by omega⟩ :=
    congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨Sum.inl ⟨0, by omega⟩, hv0⟩)
  rw [hφu, hdeg_S, toHypergraph_degree_eq P u.1] at hdeg_eq
  dsimp only [P] at hdeg_eq
  have hle := TauCeti.UniformHypergraph.degree_loosePath_le_two (b := r) (by omega) k u.1
  omega

/-- On `Fin n` ($n = r + (k - 1)(r - 1)$), for all $r \ge 3$ and $k \ge 3$,
`sunflowerFin n (r - 1) r` ($SH(n, r - 1, r)$) is **not** $r$-$\chi$-unique. -/
theorem not_isUniformPUnique_chromaticPoly_sunflowerFin_pred_of_three_le (n r k : ℕ) (hr : 3 ≤ r)
    (hk : 3 ≤ k) (hn : n = r + (k - 1) * (r - 1)) :
    ¬ IsUniformPUnique r chromaticPoly
        (sunflowerFin n (r - 1) r (by omega)
          (by have : 0 ≤ (k - 1) * (r - 1) := Nat.zero_le _; omega)
          ⟨k - 1, by rw [mul_comm]; omega⟩).toHypergraph :=
  fun h ↦ not_isUniformPUnique_chromaticPoly_sunflower_pred_of_three_le r k hr hk <|
    IsUniformPUnique.of_iso
      (uniformIsoToHypergraphIso
        (isoSunflowerFinUniform (k := k) (by omega) (by omega) (by omega) hn _ _))
      h

end SunflowerUniformUniqueness

end Papers.arxiv_1712_07357
