module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom C. van der Zanden, Hans L. Bodlaender,
   "Computing Treewidth on the GPU", arXiv:1709.09990, https://arxiv.org/abs/1709.09990.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_09990.Algorithm
public import TauCeti.Combinatorics.SimpleGraph.Paths

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Exact Algorithmic Optimizations for Treewidth Computation

This module formalizes the three exact optimizations in Section 3.1 (`main.tex:156`) of
Tom C. van der Zanden and Hans L. Bodlaender, "Computing Treewidth on the GPU" (`arXiv:1709.09990`):

1. **Clique suffix optimization (`main.tex:156`, citing Bodlaender et al. 2012)**:
   If `C ⊆ V` induces a clique in `G` and `G.treewidth ≤ k`, there exists an elimination ordering
   of width `≤ k` whose last `|C|` vertices are precisely `C`
   (`exists_elimOrdering_ending_in_clique`).
   Consequently, skipping all vertices `v ∈ C` during wavefront expansion preserves exactness
   (`wavefrontAvoiding_early_nonempty_iff`, `computeTreewidthWithCliqueAdj_eq_treewidth`).
2. **Vertex-disjoint paths safe edge addition (`main.tex:156`, citing Bodlaender–Koster)**:
   If `G.treewidth ≤ k` and there are `k + 1` internally vertex-disjoint `u`–`v` paths in `G`,
   then `u` and `v` share a bag in every tree decomposition of width `≤ k`, so adding edge `u v`
   (or simultaneously adding all such edges in `disjointPathAugment G k`) does not increase the
   treewidth above `k` (`hasTreewidthLe_sup_edge_of_disjoint_paths`,
   `disjointPathAugment_treewidth_le_iff`).
3. **Combined exactness (`main.tex:156`)**: combining clique skipping, disjoint-path edge addition,
   and early termination after `|V| - 1 - k` levels decides `G.treewidth ≤ k` exactly
   (`wavefrontOptimized_nonempty_iff`).

## Main definitions

- `Papers.arxiv_1709_09990.wavefrontStepAvoiding`,
  `Papers.arxiv_1709_09990.wavefrontAvoiding`,
  `Papers.arxiv_1709_09990.wavefrontAvoidingAdj`,
  `Papers.arxiv_1709_09990.computeTreewidthWithCliqueAdj`
- `Papers.arxiv_1709_09990.HasInternallyDisjointPaths`,
  `Papers.arxiv_1709_09990.disjointPathAugment`

## Main results

- `Papers.arxiv_1709_09990.exists_isPerfectElimination_ending_in_clique`,
  `Papers.arxiv_1709_09990.exists_elimOrdering_ending_in_clique`
- `Papers.arxiv_1709_09990.mem_wavefrontAvoiding_iff`,
  `Papers.arxiv_1709_09990.wavefrontAvoiding_early_nonempty_iff`,
  `Papers.arxiv_1709_09990.computeTreewidthWithCliqueAdj_eq_treewidth`
- `Papers.arxiv_1709_09990.hasTreewidthLe_sup_edge_of_disjoint_paths`,
  `Papers.arxiv_1709_09990.disjointPathAugment_treewidth_le_iff`
- `Papers.arxiv_1709_09990.wavefrontOptimized_nonempty_iff`
-/

public section

namespace Papers.arxiv_1709_09990

open SimpleGraph

section CliqueSuffix

variable {V : Type*}

private lemma exists_isPerfectElimination_ending_in_clique_aux :
    ∀ m : ℕ, ∀ {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (C : Finset W),
      (Finset.univ \ C).card = m → H.IsChordal → H.IsClique (C : Set W) →
      ∃ σ : Fin (Fintype.card W) ≃ W,
        H.IsPerfectElimination σ ∧ ∀ i : Fin (Fintype.card W), σ i ∈ C ↔
          Fintype.card W - C.card ≤ i.val := by
  intro m
  induction m with
  | zero =>
    intro W _ _ H C hm hH _
    classical
    have hCuniv : C = Finset.univ := by
      have hemp : Finset.univ \ C = ∅ := Finset.card_eq_zero.mp hm
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hemp] at this
      exact Finset.notMem_empty x this
    obtain ⟨σ, hσ⟩ := isChordal_iff_exists_isPerfectElimination.mp hH
    refine ⟨σ, hσ, fun i ↦ ?_⟩
    rw [hCuniv, Finset.card_univ, Nat.sub_self]
    simp
  | succ m ih =>
    intro W _ _ H C hm hH hC
    classical
    have hne_sdiff : (Finset.univ \ C).Nonempty := Finset.card_pos.mp (by omega)
    have hex_simp : ∃ v : W, v ∉ C ∧ H.IsSimplicial v := by
      by_cases htop : H = ⊤
      · obtain ⟨v, hv⟩ := hne_sdiff
        exact ⟨v, (Finset.mem_sdiff.mp hv).2, htop ▸ isSimplicial_top v⟩
      · obtain ⟨s₁, s₂, hne, hnadj, hs₁, hs₂⟩ := hH.exists_two_not_adj_isSimplicial_of_ne_top htop
        by_cases h1 : s₁ ∈ C
        · refine ⟨s₂, fun h2 ↦ hnadj (hC h1 h2 hne), hs₂⟩
        · exact ⟨s₁, h1, hs₁⟩
    obtain ⟨v₀, hv₀C, hv₀_simp⟩ := hex_simp
    let U : Set W := {v₀}ᶜ
    have hcard_W : Fintype.card W = Fintype.card U + 1 := by
      have h1 : Fintype.card U = Fintype.card W - 1 := by
        simpa [U] using Fintype.card_compl_set ({v₀} : Set W)
      have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨v₀⟩
      omega
    let C' : Finset U := Finset.univ.filter (fun u : U ↦ u.1 ∈ C)
    have hC'_card : C'.card = C.card := by
      refine Finset.card_bij (fun (u : U) _ ↦ u.1) ?_ ?_ ?_
      · intro u hu; exact (Finset.mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro x hx
        have hxv : x ≠ v₀ := fun h ↦ hv₀C (h ▸ hx)
        exact ⟨⟨x, hxv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    have hC'_cl : (H.induce U).IsClique (C' : Set U) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      exact hC ha.2 hb.2 (Subtype.coe_ne_coe.mpr hab)
    have hcard_sdiff' : (Finset.univ \ C').card = m := by
      have h1 : (Finset.univ \ C').card = Fintype.card U - C'.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have h2 : (Finset.univ \ C).card = Fintype.card W - C.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have hleC : C.card ≤ Fintype.card W := Finset.card_le_univ C
      have hleC' : C'.card ≤ Fintype.card U := Finset.card_le_univ C'
      omega
    obtain ⟨τ, hτ_peo, hτ_C⟩ := ih (H.induce U) C' hcard_sdiff' (hH.induce U) hC'_cl
    let eOpt : Option U ≃ W :=
      { toFun := fun o ↦ o.elim v₀ Subtype.val
        invFun := fun w ↦ if hw : w = v₀ then none else some ⟨w, hw⟩
        left_inv := fun | none => by simp | some u => by simp [show u.1 ≠ v₀ from u.2]
        right_inv := fun w ↦ by by_cases hw : w = v₀ <;> simp [hw] }
    let eCard : Fin (Fintype.card W) ≃ Fin (Fintype.card U + 1) := finCongr hcard_W
    let σ : Fin (Fintype.card W) ≃ W :=
      eCard.trans ((finSuccEquiv (Fintype.card U)).trans ((Equiv.optionCongr τ).trans eOpt))
    have hσ_zero : ∀ i : Fin (Fintype.card W), i.val = 0 → σ i = v₀ := fun i hi ↦ by
      have h0 : eCard i = 0 := Fin.ext hi
      simp [σ, h0, eOpt]
    have hσ_succ : ∀ (r : Fin (Fintype.card U)) (i : Fin (Fintype.card W)),
        i.val = r.val + 1 → σ i = (τ r).1 := fun r i hi ↦ by
      have hs : eCard i = r.succ := Fin.ext hi
      simp [σ, hs, eOpt]
    refine ⟨σ, ?_, ?_⟩
    · intro i j k hij hik hjk hadj_j hadj_k
      by_cases hi0 : i.val = 0
      · rw [hσ_zero i hi0] at hadj_j hadj_k
        exact hv₀_simp hadj_j hadj_k (σ.injective.ne hjk)
      · have hj_pos : 0 < j.val := by
          have : i.val < j.val := hij; omega
        have hk_pos : 0 < k.val := by
          have : i.val < k.val := hik; omega
        let ri : Fin (Fintype.card U) := ⟨i.val - 1, by omega⟩
        let rj : Fin (Fintype.card U) := ⟨j.val - 1, by omega⟩
        let rk : Fin (Fintype.card U) := ⟨k.val - 1, by omega⟩
        rw [hσ_succ ri i (by simp [ri]; omega)] at hadj_j hadj_k
        rw [hσ_succ rj j (by simp [rj]; omega)] at hadj_j ⊢
        rw [hσ_succ rk k (by simp [rk]; omega)] at hadj_k ⊢
        have hrij : ri < rj := Fin.mk_lt_mk.mpr (by have : i.val < j.val := hij; omega)
        have hrik : ri < rk := Fin.mk_lt_mk.mpr (by have : i.val < k.val := hik; omega)
        have hrjk : rj ≠ rk := fun h ↦ hjk (Fin.ext (by
          have := congrArg Fin.val h; simp [rj, rk] at this; omega))
        exact hτ_peo hrij hrik hrjk hadj_j hadj_k
    · intro i
      by_cases hi0 : i.val = 0
      · rw [hσ_zero i hi0]
        have hcard_lt : C.card < Fintype.card W := by
          have : (Finset.univ \ C).card = Fintype.card W - C.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          omega
        exact ⟨fun h ↦ (hv₀C h).elim, fun h ↦ by omega⟩
      · let r : Fin (Fintype.card U) := ⟨i.val - 1, by omega⟩
        rw [hσ_succ r i (by simp [r]; omega)]
        have hmem : (τ r).1 ∈ C ↔ τ r ∈ C' := by simp [C']
        rw [hmem, hτ_C r, hC'_card]
        simp only [r]
        have hleC : C.card ≤ Fintype.card U := by rw [← hC'_card]; exact Finset.card_le_univ C'
        omega

/-- Every finite chordal graph `H` and clique `C` of `H` admits a perfect elimination ordering
whose last `|C|` vertices are precisely `C`. -/
theorem exists_isPerfectElimination_ending_in_clique [Fintype V] {H : SimpleGraph V}
    (hH : H.IsChordal) {C : Finset V} (hC : H.IsClique (C : Set V)) :
    ∃ σ : Fin (Fintype.card V) ≃ V,
      H.IsPerfectElimination σ ∧
      ∀ i : Fin (Fintype.card V), σ i ∈ C ↔ Fintype.card V - C.card ≤ i.val := by
  classical
  exact exists_isPerfectElimination_ending_in_clique_aux (Finset.univ \ C).card H C rfl hH hC

/-- **Optimization 1 — Clique Suffix Theorem (`main.tex:156`, citing Bodlaender et al. 2012)**:
if `C` induces a clique in `G` and `G.treewidth ≤ k`, then there exists an elimination ordering `σ`
of width `≤ k` that eliminates all vertices outside `C` before all vertices in `C`. -/
theorem exists_elimOrdering_ending_in_clique [Fintype V] {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsClique (C : Set V)) {k : ℕ} (htw : G.treewidth ≤ k) :
    ∃ σ : Fin (Fintype.card V) ≃ V,
      elimWidth G σ ≤ k ∧
      ∀ i : Fin (Fintype.card V), σ i ∈ C ↔ Fintype.card V - C.card ≤ i.val := by
  obtain ⟨H, hle, hch, hcl⟩ := treewidth_le_iff_exists_isChordal_supergraph.mp htw
  have hCH : H.IsClique (C : Set V) := fun a ha b hb hab ↦ hle (hC ha hb hab)
  obtain ⟨σ, hpeo, hend⟩ := exists_isPerfectElimination_ending_in_clique hch hCH
  exact ⟨σ, elimWidth_le_of_isPerfectElimination hle hpeo hcl, hend⟩

/-- Clique-skipping wavefront step (`main.tex:156`): expands each `S ∈ inp` by every `v ∉ S`
satisfying `v ∉ C` and `elimDeg G S v ≤ k`. -/
noncomputable def wavefrontStepAvoiding [Fintype V] (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (inp : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact inp.biUnion fun S ↦
    (Finset.univ.filter fun v ↦ v ∉ S ∧ v ∉ C ∧ elimDeg G S v ≤ k).image (fun v ↦ insert v S)

/-- Level-`i` clique-skipping BFS wavefront (`main.tex:156`). -/
noncomputable def wavefrontAvoiding [Fintype V] (G : SimpleGraph V) (C : Finset V) (k : ℕ) :
    ℕ → Finset (Finset V)
  | 0 => {∅}
  | i + 1 => wavefrontStepAvoiding G C k (wavefrontAvoiding G C k i)

/-- Computable clique-skipping wavefront step using `dfsElimDegAdj`. -/
def wavefrontStepAvoidingAdj [Fintype V] [DecidableEq V] (adj : V → List V) (C : Finset V) (k : ℕ)
    (inp : Finset (Finset V)) : Finset (Finset V) :=
  inp.biUnion fun S ↦
    (Finset.univ.filter fun v ↦ v ∉ S ∧ v ∉ C ∧ dfsElimDegAdj S adj v ≤ k).image
      (fun v ↦ insert v S)

/-- Computable level-`i` clique-skipping BFS wavefront using `dfsElimDegAdj`. -/
def wavefrontAvoidingAdj [Fintype V] [DecidableEq V] (adj : V → List V) (C : Finset V) (k : ℕ) :
    ℕ → Finset (Finset V)
  | 0 => {∅}
  | i + 1 => wavefrontStepAvoidingAdj adj C k (wavefrontAvoidingAdj adj C k i)

/-- The computable clique-skipping wavefront coincides with `wavefrontAvoiding`. -/
theorem wavefrontAvoidingAdj_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V} {adj : V → List V}
    (hadj : ∀ u w, w ∈ adj u ↔ G.Adj u w) (C : Finset V) (k i : ℕ) :
    wavefrontAvoidingAdj adj C k i = wavefrontAvoiding G C k i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [wavefrontAvoidingAdj, wavefrontAvoiding, ih]
    ext T
    simp only [wavefrontStepAvoidingAdj, wavefrontStepAvoiding, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨S, hS, v, ⟨hvS, hvC, hdeg⟩, rfl⟩
      rw [dfsElimDegAdj_eq_elimDeg hadj] at hdeg
      exact ⟨S, hS, v, ⟨hvS, hvC, hdeg⟩, by convert rfl⟩
    · rintro ⟨S, hS, v, ⟨hvS, hvC, hdeg⟩, rfl⟩
      exact ⟨S, hS, v, ⟨hvS, hvC, by rwa [dfsElimDegAdj_eq_elimDeg hadj]⟩, by convert rfl⟩

/-- Characterization of `wavefrontAvoiding`: `S ∈ wavefrontAvoiding G C k i` iff `S.card = i`,
`Disjoint S C`, and `FeasiblePrefix G k S`. -/
theorem mem_wavefrontAvoiding_iff [Fintype V] {G : SimpleGraph V} {C : Finset V} {k i : ℕ}
    {S : Finset V} :
    S ∈ wavefrontAvoiding G C k i ↔ S.card = i ∧ Disjoint S C ∧ FeasiblePrefix G k S := by
  classical
  induction i generalizing S with
  | zero =>
    simp only [wavefrontAvoiding, Finset.mem_singleton, Finset.card_eq_zero]
    exact ⟨fun h ↦ ⟨h, h ▸ Finset.disjoint_empty_left C, h ▸ .empty⟩, fun ⟨h, _, _⟩ ↦ h⟩
  | succ i ih =>
    simp only [wavefrontAvoiding, wavefrontStepAvoiding, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨T, hT, v, ⟨hvT, hvC, hdeg⟩, rfl⟩
      obtain ⟨hcard, hdisj, hfeas⟩ := ih.mp hT
      refine ⟨by rw [Finset.card_insert_of_notMem hvT, hcard],
        Finset.disjoint_insert_left.mpr ⟨hvC, hdisj⟩, .insert hfeas hvT hdeg⟩
    · rintro ⟨hcard, hdisj, hfeas⟩
      cases hfeas with
      | empty => simp at hcard
      | @insert T v hT hvT hdeg _ =>
        have hTcard : T.card = i := by
          have := Finset.card_insert_of_notMem hvT; omega
        have hvC : v ∉ C := (Finset.disjoint_insert_left.mp hdisj).1
        have hTdisj : Disjoint T C := (Finset.disjoint_insert_left.mp hdisj).2
        exact ⟨T, ih.mpr ⟨hTcard, hTdisj, hT⟩, v, ⟨hvT, hvC, hdeg⟩, by convert rfl⟩

/-- **Exactness of Optimization 1 + Optimization 3 (`main.tex:156`)**:
when `C` is a clique in `G`, skipping all vertices of `C` and terminating after `|V| - 1 - k`
iterations decides `G.treewidth ≤ k` exactly. -/
theorem wavefrontAvoiding_early_nonempty_iff [Fintype V] {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsClique (C : Set V)) {k : ℕ} :
    (wavefrontAvoiding G C k (Fintype.card V - 1 - k)).Nonempty ↔ G.treewidth ≤ k := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨hcard, _, hfeas⟩ := mem_wavefrontAvoiding_iff.mp hS
    exact feasiblePrefix_extends_of_card_compl_le hfeas (by omega)
  · intro htw
    have hC_le : C.card ≤ k + 1 := (treewidth_le_iff.mp htw).card_le_of_isClique hC
    obtain ⟨σ, hw, hend⟩ := exists_elimOrdering_ending_in_clique hC htw
    obtain ⟨S, hScard, hSfeas, hSmem⟩ :=
      feasiblePrefix_of_elimOrdering hw (Fintype.card V - 1 - k) (by omega)
    have hdisj : Disjoint S C := by
      rw [Finset.disjoint_left]
      intro v hvS hvC
      have hlt : (σ.symm v).val < Fintype.card V - 1 - k := (hSmem v).mp hvS
      have hge : Fintype.card V - C.card ≤ (σ.symm v).val :=
        (hend (σ.symm v)).mp (by simpa using hvC)
      omega
    exact ⟨S, mem_wavefrontAvoiding_iff.mpr ⟨hScard, hdisj, hSfeas⟩⟩

/-- Iterative deepening loop with clique skipping (`main.tex:156`). -/
def iterativeDeepeningCliqueLoop [Fintype V] [DecidableEq V] (adj : V → List V) (C : Finset V) :
    ℕ → ℕ → ℕ
  | k, 0 => k
  | k, fuel + 1 =>
    if (wavefrontAvoidingAdj adj C k (Fintype.card V - 1 - k)).Nonempty then
      k
    else
      iterativeDeepeningCliqueLoop adj C (k + 1) fuel

/-- Computable Listing 1 algorithm with the clique-skipping optimization (`main.tex:156`). -/
def computeTreewidthWithCliqueAdj [Fintype V] [DecidableEq V] (adj : V → List V)
    (C : Finset V) : ℕ :=
  iterativeDeepeningCliqueLoop adj C 0 (Fintype.card V - 1)

/-- Exactness of `computeTreewidthWithCliqueAdj`: for any clique `C` of `G` and adjacency-list
representation `adj` of `G`, `computeTreewidthWithCliqueAdj adj C = G.treewidth`. -/
theorem computeTreewidthWithCliqueAdj_eq_treewidth [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {adj : V → List V} (hadj : ∀ u w, w ∈ adj u ↔ G.Adj u w)
    {C : Finset V} (hC : G.IsClique (C : Set V)) :
    computeTreewidthWithCliqueAdj adj C = G.treewidth := by
  have hloop : ∀ (fuel k : ℕ), k ≤ G.treewidth → G.treewidth ≤ k + fuel →
      iterativeDeepeningCliqueLoop adj C k fuel = G.treewidth := by
    intro fuel
    induction fuel with
    | zero => intro k h1 h2; simp only [iterativeDeepeningCliqueLoop]; omega
    | succ fuel ih =>
      intro k h1 h2
      simp only [iterativeDeepeningCliqueLoop]
      split_ifs with hne
      · rw [wavefrontAvoidingAdj_eq hadj, wavefrontAvoiding_early_nonempty_iff hC] at hne
        omega
      · rw [wavefrontAvoidingAdj_eq hadj, wavefrontAvoiding_early_nonempty_iff hC] at hne
        exact ih (k + 1) (by omega) (by omega)
  have hle : G.treewidth ≤ Fintype.card V - 1 := by
    simpa [Nat.card_eq_fintype_card] using G.treewidth_le_natCard_sub_one
  exact hloop (Fintype.card V - 1) 0 (Nat.zero_le _) (by omega)

end CliqueSuffix

section DisjointPaths

variable {V : Type*}

/-- There exist `m` pairwise internally vertex-disjoint simple paths between `u` and `v` in `G`
(`main.tex:156`, reusing `TauCeti`'s `SimpleGraph.Walk.InternallyDisjoint`). -/
def HasInternallyDisjointPaths (G : SimpleGraph V) (u v : V) (m : ℕ) : Prop :=
  ∃ P : Fin m → G.Walk u v,
    (∀ i, (P i).IsPath) ∧ Function.Injective P ∧
    ∀ ⦃i j : Fin m⦄, i ≠ j → (P i).InternallyDisjoint (P j)

/-- Characterization of `HasInternallyDisjointPaths`. -/
theorem hasInternallyDisjointPaths_iff {G : SimpleGraph V} {u v : V} {m : ℕ} :
    HasInternallyDisjointPaths G u v m ↔
      ∃ P : Fin m → G.Walk u v,
        (∀ i, (P i).IsPath) ∧ Function.Injective P ∧
        ∀ ⦃i j : Fin m⦄, i ≠ j → (P i).InternallyDisjoint (P j) := by rfl

/-- Tree-edge cut lemma: in a tree `T`, deleting an edge `t₁ t₂` partitions the vertex set into
`C₁` (nodes whose unique path from `t₁` avoids `t₂`) and `C₂` (those whose path visits `t₂`);
any edge crossing from `C₁` to `C₂` must be `{t₁, t₂}`. -/
private lemma tree_edge_cut_crossing {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {t₁ t₂ : I} (h12 : T.Adj t₁ t₂) {a b : I} (hab : T.Adj a b)
    (ha : ∀ p : T.Walk t₁ a, p.IsPath → t₂ ∉ p.support)
    (hb : ∀ p : T.Walk t₁ b, p.IsPath → t₂ ∈ p.support) :
    a = t₁ ∧ b = t₂ := by
  classical
  obtain ⟨pa, hpa_path, _⟩ := hT.existsUnique_path t₁ a
  have ht₂_not_pa : t₂ ∉ pa.support := ha pa hpa_path
  by_cases hba : b ∈ pa.support
  · exfalso
    have hsub := pa.support_takeUntil_subset_support hba
    have hmem : t₂ ∈ (pa.takeUntil b hba).support :=
      hb (pa.takeUntil b hba) (hpa_path.takeUntil hba)
    exact ht₂_not_pa (hsub hmem)
  · have hconcat_path : (pa.concat hab).IsPath := by
      rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
      refine ⟨hpa_path.support_nodup, List.nodup_singleton b, fun x hx y hy hxy ↦ ?_⟩
      have hxb : x = b := hxy.trans (List.mem_singleton.mp hy)
      exact hba (hxb ▸ hx)
    have ht₂_mem : t₂ ∈ (pa.concat hab).support := hb (pa.concat hab) hconcat_path
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ht₂_mem
    have hbt₂ : b = t₂ := (ht₂_mem.resolve_left ht₂_not_pa).symm
    subst hbt₂
    have hp12 : (Walk.cons h12 Walk.nil).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [h12.ne])
    have heq := (hT.existsUnique_path t₁ b).unique hconcat_path hp12
    have hlen : (pa.concat hab).length = (Walk.cons h12 Walk.nil).length := congrArg Walk.length heq
    simp only [Walk.length_concat, Walk.length_cons, Walk.length_nil] at hlen
    have hpa0 : pa.length = 0 := by omega
    exact ⟨(Walk.eq_of_length_eq_zero hpa0).symm, rfl⟩

/-- Any preconnected subset `F` of a tree `T` intersecting both sides of a tree edge `t₁ t₂`
contains both `t₁` and `t₂`. -/
private lemma mem_both_of_preconnected_cross {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {t₁ t₂ : I} (h12 : T.Adj t₁ t₂) {F : Set I} (hF : (T.induce F).Preconnected)
    {x y : I} (hxF : x ∈ F) (hyF : y ∈ F)
    (hx : ∀ p : T.Walk t₁ x, p.IsPath → t₂ ∉ p.support)
    (hy : ∀ p : T.Walk t₁ y, p.IsPath → t₂ ∈ p.support) :
    t₁ ∈ F ∧ t₂ ∈ F := by
  classical
  obtain ⟨q⟩ := hF ⟨x, hxF⟩ ⟨y, hyF⟩
  have hind : ∀ {a b : F} (w : (T.induce F).Walk a b),
      (∀ p : T.Walk t₁ a.1, p.IsPath → t₂ ∉ p.support) →
      (∀ p : T.Walk t₁ b.1, p.IsPath → t₂ ∈ p.support) →
      t₁ ∈ F ∧ t₂ ∈ F := by
    intro a b w
    induction w with
    | @nil a =>
      intro ha hb
      obtain ⟨p, hp, _⟩ := hT.existsUnique_path t₁ a.1
      exact (ha p hp (hb p hp)).elim
    | @cons a c b hac w' ih =>
      intro ha hb
      obtain ⟨pc, hpc, _⟩ := hT.existsUnique_path t₁ c.1
      by_cases ht₂c : t₂ ∈ pc.support
      · have hc : ∀ p : T.Walk t₁ c.1, p.IsPath → t₂ ∈ p.support := fun p hp ↦ by
          rw [(hT.existsUnique_path t₁ c.1).unique hp hpc]; exact ht₂c
        obtain ⟨rfl, rfl⟩ := tree_edge_cut_crossing hT h12 hac ha hc
        exact ⟨a.2, c.2⟩
      · have hc : ∀ p : T.Walk t₁ c.1, p.IsPath → t₂ ∉ p.support := fun p hp ↦ by
          rw [(hT.existsUnique_path t₁ c.1).unique hp hpc]; exact ht₂c
        exact ih hc hb
  exact hind q hx hy

/-- **Tree-decomposition bag-intersection lemma (`main.tex:156`)**:
if `u` and `v` have `k + 1` internally vertex-disjoint paths in `G` and `(T, X)` is any tree
decomposition of `G` of width `≤ k`, then `u` and `v` must share a bag `X t`. -/
theorem IsTreeDecompositionOfWidthLe.exists_common_bag_of_disjoint_paths {I : Type*}
    {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} {k : ℕ}
    (hTDW : G.IsTreeDecompositionOfWidthLe T X k) {u v : V}
    (hpaths : HasInternallyDisjointPaths G u v (k + 1)) :
    ∃ t : I, u ∈ X t ∧ v ∈ X t := by
  classical
  by_cases hadj : G.Adj u v
  · exact hTDW.1.exists_bag_of_adj hadj
  by_contra hno
  push Not at hno
  obtain ⟨hTD, hbags⟩ := hTDW
  obtain ⟨tu, htu⟩ := hTD.exists_mem_of_vertex u
  obtain ⟨tv, htv⟩ := hTD.exists_mem_of_vertex v
  obtain ⟨q, hq_path, _⟩ := hTD.isTree.existsUnique_path tu tv
  -- Find the last index along `q` where `u ∈ X (q.getVert a)`
  let idxs : Finset ℕ := (Finset.range (q.length + 1)).filter (fun a ↦ u ∈ X (q.getVert a))
  have h0_mem : 0 ∈ idxs := by
    simp [idxs, htu]
  let a := idxs.max' ⟨0, h0_mem⟩
  have ha_mem : a ∈ idxs := idxs.max'_mem ⟨0, h0_mem⟩
  have ha_le : a ≤ q.length := by
    have := (Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1); omega
  have ha_u : u ∈ X (q.getVert a) := (Finset.mem_filter.mp ha_mem).2
  have ha_lt : a < q.length := by
    refine lt_of_le_of_ne ha_le fun heq ↦ ?_
    have htv_u : u ∈ X tv := by
      have : q.getVert a = tv := heq ▸ q.getVert_length
      exact this ▸ ha_u
    exact hno tv htv_u htv
  let t₁ : I := q.getVert a
  let t₂ : I := q.getVert (a + 1)
  have h12 : T.Adj t₁ t₂ := q.adj_getVert_succ ha_lt
  have hu_t₁ : u ∈ X t₁ := ha_u
  have hu_not_t₂ : u ∉ X t₂ := by
    intro hu2
    have ha1_mem : a + 1 ∈ idxs :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hu2⟩
    have := idxs.le_max' (a + 1) ha1_mem
    omega
  -- Define the two sides of edge (t₁, t₂) in tree T
  let C₁ : Set I := {t : I | ∀ p : T.Walk t₁ t, p.IsPath → t₂ ∉ p.support}
  let C₂ : Set I := {t : I | ∀ p : T.Walk t₁ t, p.IsPath → t₂ ∈ p.support}
  have hcover : ∀ t : I, t ∈ C₁ ∨ t ∈ C₂ := fun t ↦ by
    obtain ⟨p, hp, _⟩ := hTD.isTree.existsUnique_path t₁ t
    by_cases ht₂ : t₂ ∈ p.support
    · right; intro p' hp'; rw [(hTD.isTree.existsUnique_path t₁ t).unique hp' hp]; exact ht₂
    · left; intro p' hp'; rw [(hTD.isTree.existsUnique_path t₁ t).unique hp' hp]; exact ht₂
  have hdisj_C : ∀ t : I, ¬ (t ∈ C₁ ∧ t ∈ C₂) := fun t ⟨h1, h2⟩ ↦ by
    obtain ⟨p, hp, _⟩ := hTD.isTree.existsUnique_path t₁ t
    exact h1 p hp (h2 p hp)
  have ht₁_C₁ : t₁ ∈ C₁ := fun p hp ↦ by
    rw [(hTD.isTree.existsUnique_path t₁ t₁).unique hp Walk.IsPath.nil]
    simp [h12.ne.symm]
  have ht₂_C₂ : t₂ ∈ C₂ := fun p hp ↦ by
    have hp12 : (Walk.cons h12 Walk.nil).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [h12.ne])
    rw [(hTD.isTree.existsUnique_path t₁ t₂).unique hp hp12]
    simp
  have htv_C₂ : tv ∈ C₂ := by
    have hdrop_path : (q.drop a).IsPath := hq_path.drop a
    have ht₂_in_drop : t₂ ∈ (q.drop a).support := by
      have : t₂ = (q.drop a).getVert 1 := by
        rw [Walk.drop_getVert]
      rw [this]
      exact Walk.getVert_mem_support _ 1
    intro p hp
    rw [(hTD.isTree.existsUnique_path t₁ tv).unique hp hdrop_path]
    exact ht₂_in_drop
  -- Fiber of u stays inside C₁; fiber of v stays inside C₂
  have hFu_C₁ : ∀ t : I, u ∈ X t → t ∈ C₁ := fun t hut ↦ by
    rcases hcover t with h1 | h2
    · exact h1
    · exfalso
      have hboth := mem_both_of_preconnected_cross hTD.isTree h12 (hTD.preconnected_fiber u)
        hu_t₁ hut ht₁_C₁ h2
      exact hu_not_t₂ hboth.2
  have hFv_C₂ : ∀ t : I, v ∈ X t → t ∈ C₂ := fun t hvt ↦ by
    rcases hcover t with h1 | h2
    · exfalso
      have hboth := mem_both_of_preconnected_cross hTD.isTree h12 (hTD.preconnected_fiber v)
        hvt htv h1 htv_C₂
      exact hno t₁ hu_t₁ hboth.1
    · exact h2
  -- Separator S = X t₁ ∩ X t₂ separates u from v and has size ≤ k
  let S : Set V := X t₁ ∩ X t₂
  have hu_notS : u ∉ S := fun h ↦ hu_not_t₂ h.2
  have hv_notS : v ∉ S := fun h ↦ hno t₁ hu_t₁ h.1
  have hS_sub : S ⊆ X t₁ \ {u} := fun w hw ↦ ⟨hw.1, fun heq ↦ hu_notS (heq ▸ hw)⟩
  have hS_fin : S.Finite := (hbags t₁).1.subset fun _ hw ↦ hw.1
  have hS_card : S.ncard ≤ k := by
    have h1 : S.ncard ≤ (X t₁ \ {u}).ncard := Set.ncard_le_ncard hS_sub ((hbags t₁).1.sdiff)
    have h2 : (X t₁ \ {u}).ncard + 1 = (X t₁).ncard :=
      Set.ncard_sdiff_singleton_add_one hu_t₁ (hbags t₁).1
    have h3 := (hbags t₁).2
    omega
  -- Every walk from u to v in G must hit S
  let A : Set V := {w : V | ∃ t ∈ C₁, w ∈ X t}
  let B : Set V := {w : V | ∃ t ∈ C₂, w ∈ X t}
  have hAB_sub : A ∩ B ⊆ S := by
    rintro w ⟨⟨ta, hta, hwa⟩, ⟨tb, htb, hwb⟩⟩
    exact mem_both_of_preconnected_cross hTD.isTree h12 (hTD.preconnected_fiber w)
      hwa hwb hta htb
  have hwalk_hits_S : ∀ {x y : V} (p : G.Walk x y), x ∈ A → y = v → ∃ w ∈ p.support, w ∈ S := by
    intro x y p
    induction p with
    | @nil x =>
      intro hxA hxv
      exact ⟨x, Walk.start_mem_support _, hAB_sub ⟨hxA, ⟨tv, htv_C₂, hxv ▸ htv⟩⟩⟩
    | @cons x y z hxy q ih =>
      intro hxA hzv
      obtain ⟨t, htx, hty⟩ := hTD.exists_bag_of_adj hxy
      rcases hcover t with ht1 | ht2
      · obtain ⟨w, hw, hwS⟩ := ih ⟨t, ht1, hty⟩ hzv
        exact ⟨w, List.mem_cons_of_mem x hw, hwS⟩
      · exact ⟨x, Walk.start_mem_support _, hAB_sub ⟨hxA, ⟨t, ht2, htx⟩⟩⟩
  -- Extract k + 1 distinct internal vertices in S, contradicting S.ncard ≤ k
  obtain ⟨P, -, -, hdisjP⟩ := hpaths
  have hex_hit : ∀ i : Fin (k + 1), ∃ w ∈ (P i).support, w ∈ S := fun i ↦
    hwalk_hits_S (P i) ⟨t₁, ht₁_C₁, hu_t₁⟩ rfl
  let f : Fin (k + 1) → V := fun i ↦ (hex_hit i).choose
  have hf_supp : ∀ i, f i ∈ (P i).support := fun i ↦ (hex_hit i).choose_spec.1
  have hf_S : ∀ i, f i ∈ S := fun i ↦ (hex_hit i).choose_spec.2
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases (Walk.internallyDisjoint_def.mp (hdisjP hne)) (f i) (hf_supp i) (hij ▸ hf_supp j) with
      h_u | h_v
    · exact hu_notS (h_u ▸ hf_S i)
    · exact hv_notS (h_v ▸ hf_S i)
  have hle_fin : Fintype.card (Fin (k + 1)) ≤ S.ncard := by
    have himg : (Set.range f).ncard ≤ S.ncard :=
      Set.ncard_le_ncard (Set.range_subset_iff.mpr hf_S) hS_fin
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card] at himg
    exact himg
  simp only [Fintype.card_fin] at hle_fin
  omega

/-- **Optimization 2 — Vertex-Disjoint Paths Safe Edge Addition (`main.tex:156`, citing
Bodlaender–Koster)**: if `G.HasTreewidthLe k` and `u, v` have `k + 1` internally vertex-disjoint
paths in `G`, then adding edge `s(u, v)` preserves `HasTreewidthLe k`. -/
theorem hasTreewidthLe_sup_edge_of_disjoint_paths {G : SimpleGraph V} {k : ℕ} {u v : V}
    (hpaths : HasInternallyDisjointPaths G u v (k + 1))
    (hG : G.HasTreewidthLe k) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).HasTreewidthLe k := by
  rcases hG with ⟨n, T, X, hTDW⟩
  obtain ⟨t, htu, htv⟩ :=
    IsTreeDecompositionOfWidthLe.exists_common_bag_of_disjoint_paths hTDW hpaths
  refine ⟨n, T, X, ⟨hTDW.1.isTree, hTDW.1.iUnion_eq_univ, ?_, hTDW.1.preconnected_fiber⟩, hTDW.2⟩
  intro x y hxy
  rcases hxy with hGxy | ⟨he, _⟩
  · exact hTDW.1.exists_bag_of_adj hGxy
  · change s(x, y) ∈ ({s(u, v)} : Set (Sym2 V)) at he
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨t, htu, htv⟩
    · exact ⟨t, htv, htu⟩

/-- Simultaneous augmentation `disjointPathAugment G k` adding all edges between pairs `u ≠ v`
connected by at least `k + 1` internally vertex-disjoint paths in `G` (`main.tex:156`). -/
def disjointPathAugment (G : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ HasInternallyDisjointPaths G u v (k + 1))
  symm := ⟨fun u v h ↦ h.elim (fun ha ↦ .inl ha.symm) fun ⟨hne, P, hpath, hinj, hdisj⟩ ↦
    .inr ⟨hne.symm, fun i ↦ (P i).reverse, fun i ↦ (hpath i).reverse,
      fun i j heq ↦ hinj (by simpa using congrArg Walk.reverse heq),
      fun i j hij ↦ Walk.internallyDisjoint_def.mpr fun w hw1 hw2 ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hw1 hw2
        exact (Walk.internallyDisjoint_def.mp (hdisj hij) w hw1 hw2).symm⟩⟩
  loopless := ⟨fun x h ↦ h.elim (G.loopless.irrefl x) (fun ⟨hne, _⟩ ↦ hne rfl)⟩

/-- `G` is a spanning subgraph of `disjointPathAugment G k`. -/
theorem le_disjointPathAugment (G : SimpleGraph V) (k : ℕ) : G ≤ disjointPathAugment G k :=
  fun _ _ hadj ↦ .inl hadj

/-- Adjacency characterization of `disjointPathAugment`. -/
theorem disjointPathAugment_adj_iff {G : SimpleGraph V} {k : ℕ} {u v : V} :
    (disjointPathAugment G k).Adj u v ↔
      G.Adj u v ∨ (u ≠ v ∧ HasInternallyDisjointPaths G u v (k + 1)) := by rfl

/-- **Simultaneous Optimization 2 Exactness (`main.tex:156`)**:
for any finite graph `G` and target width `k`, adding edges between all pairs with at least
`k + 1` internally vertex-disjoint paths preserves `treewidth ≤ k` identically. -/
theorem disjointPathAugment_treewidth_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    (disjointPathAugment G k).treewidth ≤ k ↔ G.treewidth ≤ k := by
  rw [treewidth_le_iff, treewidth_le_iff]
  constructor
  · exact fun h ↦ h.anti (le_disjointPathAugment G k)
  · rintro ⟨n, T, X, hTDW⟩
    refine ⟨n, T, X, ⟨hTDW.1.isTree, hTDW.1.iUnion_eq_univ, ?_, hTDW.1.preconnected_fiber⟩, hTDW.2⟩
    intro x y hxy
    rcases hxy with hGxy | ⟨_, hpaths⟩
    · exact hTDW.1.exists_bag_of_adj hGxy
    · exact IsTreeDecompositionOfWidthLe.exists_common_bag_of_disjoint_paths hTDW hpaths

/-- **Combined Exactness of all three Section 3.1 optimizations (`main.tex:156`)**:
for any clique `C` of `G` and target width `k`, running clique-skipping wavefront DP on the
disjoint-path augmented graph `disjointPathAugment G k` for `|V| - 1 - k` levels decides
`G.treewidth ≤ k` exactly. -/
theorem wavefrontOptimized_nonempty_iff [Fintype V] {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsClique (C : Set V)) {k : ℕ} :
    (wavefrontAvoiding (disjointPathAugment G k) C k (Fintype.card V - 1 - k)).Nonempty ↔
      G.treewidth ≤ k := by
  have hC' : (disjointPathAugment G k).IsClique (C : Set V) :=
    fun a ha b hb hab ↦ le_disjointPathAugment G k (hC ha hb hab)
  rw [wavefrontAvoiding_early_nonempty_iff hC', disjointPathAugment_treewidth_le_iff]

end DisjointPaths

end Papers.arxiv_1709_09990
