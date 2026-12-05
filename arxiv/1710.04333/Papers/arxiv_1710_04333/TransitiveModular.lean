module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Koehler, "Modular decomposition of
   transitive graphs and transitively orienting their complements", arXiv:1710.04333 (v1),
   https://arxiv.org/abs/1710.04333. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_04333.Defs

/-!
# Modular Decomposition of Transitive Acyclic Digraphs

Section 2 of `arXiv:1710.04333v1` under standard Lean axioms: for every finite transitive acyclic
digraph `G`, the strong modules of `G` coincide with those of `ucl G` (`isStrongModule_iff_ucl`),
and the modular decomposition tree of `G` is obtained from that of `ucl G` by relabelling series
nodes as ordered nodes (`modularTreeData_eq_relabelSeriesToOrdered`).

## Source correspondence (`md_transitive.tex`)

- Def. 2 (`\label{D:module-type}`, `473-481`) & Prop. 1 (`\label{P:parent-module}`, `485-487`):
  `not_isPrimeModule_parentStrongModule`, `parent_module_type_iff`,
  `isSeriesModule_iff_parentStrongModule`, `isParallelModule_iff_parentStrongModule`,
  `isOrderedModule_iff_parentStrongModule`, `weakModule_classification`.
- Prop. 2 (`\label{P:series-module}`, `489-491`) & series-parent obstruction (`543-544`):
  `isSeriesModule_of_biclique_partition`, `isSeriesModule_of_undirected_biclique_partition`,
  `not_isStrongModule_of_ssubset_biclique`.
- Thm. 1 (`\label{Th:transitive-strong-modules}`, `495-556`): `isStrongModule_iff_ucl`,
  `isStrongModule_iff_ucl_of_isTransitive`, `parentStrongModule_eq_ucl`.
- Cor. 1 (`560-569`): `isChildModule_iff_ucl`, `childQuotientUclIso`, `isPrimeModule_iff_ucl`,
  `isParallelModule_iff_ucl`, `isOrderedModule_iff_isSeriesModule_ucl`,
  `hasNodeLabel_iff_relabelSeriesToOrdered`, `modularTreeData_eq_relabelSeriesToOrdered`.
-/

public section
namespace Papers.arxiv_1710_04333
open Digraph Function Relation

/-! ### 1. Enclosing Strong Modules and Weak-Module Classification -/

section ParentStrongModule
variable {V : Type*}

/-- On a finite vertex type, `parentStrongModule G M` is strong whenever `M` is nonempty. -/
theorem isStrongModule_parentStrongModule [Finite V] {G : Digraph V} {M : Set V}
    (hM : M.Nonempty) : G.IsStrongModule (parentStrongModule G M) := by
  rw [parentStrongModule_def]; exact isStrongModule_strongClosure hM
/-- For nonempty `M` in a finite digraph `G`, `parentStrongModule G M = M ↔ G.IsStrongModule M`. -/
theorem parentStrongModule_eq_self_iff [Finite V] {G : Digraph V} {M : Set V} (hM : M.Nonempty) :
    parentStrongModule G M = M ↔ G.IsStrongModule M := by
  rw [parentStrongModule_def]; exact strongClosure_eq_self_iff hM
/-- For a weak module `M` of a finite digraph `G`, `parentStrongModule G M` is never prime. -/
theorem not_isPrimeModule_parentStrongModule [Finite V] {G : Digraph V} {M : Set V}
    (hM : G.IsWeakModule M) : ¬ IsPrimeModule G (parentStrongModule G M) := by
  rw [isPrimeModule_iff, parentStrongModule_def, isPrimeQuotient_iff]; rintro ⟨-, -, -, hprime⟩
  obtain ⟨hmod, hne_univ, hnt⟩ := isModule_childQuotient_strongClosure hM
  exact not_isPrimeDigraph_iff.mpr ⟨{c | c.1 ⊆ M}, hmod, hne_univ, hnt⟩ hprime
/-- For a weak module `M`, `parentStrongModule G M` is series, parallel, or ordered. -/
theorem parentStrongModule_classification [Finite V] {G : Digraph V} {M : Set V}
    (hM : G.IsWeakModule M) :
    IsSeriesModule G (parentStrongModule G M) ∨ IsParallelModule G (parentStrongModule G M) ∨
      IsOrderedModule G (parentStrongModule G M) := by
  have hnp := not_isPrimeModule_parentStrongModule hM
  rw [parentStrongModule_def] at hnp ⊢
  have hstr := G.isStrongModule_strongClosure hM.nonempty; have hnt := hM.nontrivial_strongClosure
  rcases childQuotient_classification hstr hnt with hs | hp | ho | hpr
  exacts [.inl (isSeriesModule_iff.mpr ⟨hnt, hstr.isModule, hs⟩),
    .inr (.inl (isParallelModule_iff.mpr ⟨hnt, hstr.isModule, hp⟩)),
    .inr (.inr (isOrderedModule_iff.mpr ⟨hnt, hstr.isModule, ho⟩)),
    (hnp (isPrimeModule_iff.mpr ⟨hnt, hstr, hpr⟩)).elim]
/-- Equivalence of series, parallel, and ordered types between a weak module `M` and
`parentStrongModule G M`. -/
theorem parent_module_type_iff [Finite V] {G : Digraph V} {M : Set V} (hM : G.IsWeakModule M) :
    (IsSeriesModule G M ↔ IsSeriesModule G (parentStrongModule G M)) ∧
      (IsParallelModule G M ↔ IsParallelModule G (parentStrongModule G M)) ∧
      (IsOrderedModule G M ↔ IsOrderedModule G (parentStrongModule G M)) := by
  have hcls := parentStrongModule_classification hM; rw [parentStrongModule_def] at hcls ⊢
  have hnt := (isModule_childQuotient_strongClosure hM).2.2; let φ := G.childQuotientWeakIso hM
  have hs_b (h : IsSeriesModule G (G.strongClosure M)) :=
    φ.isSeriesQuotient_iff.mpr ((isSeriesModule_iff.mp h).2.2.induce hnt)
  have hp_b (h : IsParallelModule G (G.strongClosure M)) :=
    φ.isParallelQuotient_iff.mpr ((isParallelModule_iff.mp h).2.2.induce hnt)
  have ho_b (h : IsOrderedModule G (G.strongClosure M)) :=
    φ.isOrderedQuotient_iff.mpr ((isOrderedModule_iff.mp h).2.2.induce hnt)
  refine ⟨⟨fun h ↦ ?_, fun h ↦ isSeriesModule_iff.mpr ⟨hM.nontrivial, hM.isModule, hs_b h⟩⟩,
    ⟨fun h ↦ ?_, fun h ↦ isParallelModule_iff.mpr ⟨hM.nontrivial, hM.isModule, hp_b h⟩⟩,
    ⟨fun h ↦ ?_, fun h ↦ isOrderedModule_iff.mpr ⟨hM.nontrivial, hM.isModule, ho_b h⟩⟩⟩
  · rcases hcls with hsP | hpP | hoP
    exacts [hsP, ((isSeriesModule_iff.mp h).2.2.not_isParallelQuotient (hp_b hpP)).elim,
      ((isSeriesModule_iff.mp h).2.2.not_isOrderedQuotient (ho_b hoP)).elim]
  · rcases hcls with hsP | hpP | hoP
    exacts [((hs_b hsP).not_isParallelQuotient (isParallelModule_iff.mp h).2.2).elim, hpP,
      ((isParallelModule_iff.mp h).2.2.not_isOrderedQuotient (ho_b hoP)).elim]
  · rcases hcls with hsP | hpP | hoP
    exacts [((hs_b hsP).not_isOrderedQuotient (isOrderedModule_iff.mp h).2.2).elim,
      ((hp_b hpP).not_isOrderedQuotient (isOrderedModule_iff.mp h).2.2).elim, hoP]
/-- A weak module `M` of a finite digraph `G` is series iff `parentStrongModule G M` is series. -/
theorem isSeriesModule_iff_parentStrongModule [Finite V] {G : Digraph V} {M : Set V}
    (hM : G.IsWeakModule M) : IsSeriesModule G M ↔ IsSeriesModule G (parentStrongModule G M) :=
  (parent_module_type_iff hM).1
/-- A weak module `M` of a finite digraph `G` is parallel iff `parentStrongModule G M` is
parallel. -/
theorem isParallelModule_iff_parentStrongModule [Finite V] {G : Digraph V} {M : Set V}
    (hM : G.IsWeakModule M) : IsParallelModule G M ↔ IsParallelModule G (parentStrongModule G M) :=
  (parent_module_type_iff hM).2.1
/-- A weak module `M` of a finite digraph `G` is ordered iff `parentStrongModule G M` is ordered. -/
theorem isOrderedModule_iff_parentStrongModule [Finite V] {G : Digraph V} {M : Set V}
    (hM : G.IsWeakModule M) : IsOrderedModule G M ↔ IsOrderedModule G (parentStrongModule G M) :=
  (parent_module_type_iff hM).2.2
/-- Every weak module of a finite digraph is series, parallel, or ordered. -/
theorem weakModule_classification [Finite V] {G : Digraph V} {M : Set V} (hM : G.IsWeakModule M) :
    IsSeriesModule G M ∨ IsParallelModule G M ∨ IsOrderedModule G M :=
  (parentStrongModule_classification hM).imp (isSeriesModule_iff_parentStrongModule hM).mpr
    fun h ↦ h.imp (isParallelModule_iff_parentStrongModule hM).mpr
      (isOrderedModule_iff_parentStrongModule hM).mpr
end ParentStrongModule

/-! ### 2. Complete Bidirected Bipartitions and Series Modules -/

section SeriesModules
variable {V : Type*}

private lemma isModule_left_of_biclique_partition {G : Digraph V} {M M₁ M₂ : Set V}
    (hM : G.IsModule M) (hunion : M₁ ∪ M₂ = M) (h12 : ∀ ⦃u v : V⦄, u ∈ M₁ → v ∈ M₂ → G.Adj u v)
    (h21 : ∀ ⦃u v : V⦄, u ∈ M₂ → v ∈ M₁ → G.Adj u v) : G.IsModule M₁ := by
  refine isModule_iff.mpr fun x hx₁ u v hu hv ↦ ?_
  have hsub : M₁ ⊆ M := by rw [← hunion]; exact Set.subset_union_left
  by_cases hxM : x ∈ M
  · have hx₂ : x ∈ M₂ := (by rwa [← hunion] at hxM : x ∈ M₁ ∪ M₂).resolve_left hx₁
    exact ⟨iff_of_true (h21 hx₂ hu) (h21 hx₂ hv), iff_of_true (h12 hu hx₂) (h12 hv hx₂)⟩
  · exact isModule_iff.mp hM hxM (hsub hu) (hsub hv)
private lemma childModule_subset_left_of_mem {G : Digraph V} {M A B : Set V}
    (hA : G.IsModule A) (hB : G.IsModule B) (hdisj : Disjoint A B) (hunion : A ∪ B = M)
    {c : G.ChildModule M} {w : V} (hw : w ∈ c.1) (hwA : w ∈ A) : c.1 ⊆ A := by
  have hc_sub : c.1 ⊆ A ∪ B := c.2.subset.trans_eq hunion.symm
  rcases c.2.isStrongModule.subset_or_subset_of_nonempty_inter hA ⟨w, hw, hwA⟩ with h | hAc
  · exact h
  · refine fun z hz ↦ (hc_sub hz).resolve_right fun hzB ↦ ?_
    rcases c.2.isStrongModule.subset_or_subset_of_nonempty_inter hB ⟨z, hz, hzB⟩ with h | hBc
    exacts [Set.disjoint_left.mp hdisj hwA (h hw),
      c.2.ssubset.not_subset (hunion.symm.subset.trans (Set.union_subset hAc hBc))]
/-- If a module `M` of a finite digraph `G` admits a partition into nonempty disjoint subsets `M₁`
and `M₂` joined in both directions by every cross pair, then `M` is a series module of `G`. -/
theorem isSeriesModule_of_biclique_partition [Finite V] {G : Digraph V} {M M₁ M₂ : Set V}
    (hM : G.IsModule M) (hM₁ : M₁.Nonempty) (hM₂ : M₂.Nonempty) (hdisj : Disjoint M₁ M₂)
    (hunion : M₁ ∪ M₂ = M) (h12 : ∀ ⦃u v : V⦄, u ∈ M₁ → v ∈ M₂ → G.Adj u v)
    (h21 : ∀ ⦃u v : V⦄, u ∈ M₂ → v ∈ M₁ → G.Adj u v) : IsSeriesModule G M := by
  obtain ⟨u₁, hu₁⟩ := hM₁; obtain ⟨u₂, hu₂⟩ := hM₂
  have hu₁M : u₁ ∈ M := hunion ▸ Set.mem_union_left M₂ hu₁
  have hu₂M : u₂ ∈ M := hunion ▸ Set.mem_union_right M₁ hu₂
  have hM_nt : M.Nontrivial :=
    ⟨u₁, hu₁M, u₂, hu₂M, fun heq ↦ Set.disjoint_left.mp hdisj hu₁ (heq ▸ hu₂)⟩
  have hM₁_mod := isModule_left_of_biclique_partition hM hunion h12 h21
  have hM₂_mod := isModule_left_of_biclique_partition hM (Set.union_comm M₂ M₁ ▸ hunion) h21 h12
  have hsub (c : G.ChildModule M) : c.1 ⊆ M₁ ∨ c.1 ⊆ M₂ := by
    obtain ⟨w, hw⟩ := c.2.nonempty
    exact (c.2.subset.trans_eq hunion.symm hw).imp
      (childModule_subset_left_of_mem hM₁_mod hM₂_mod hdisj hunion hw)
      (childModule_subset_left_of_mem hM₂_mod hM₁_mod hdisj.symm (Set.union_comm M₂ M₁ ▸ hunion) hw)
  obtain ⟨C₁, ⟨hC₁, hu₁C⟩, -⟩ := existsUnique_isChildModule_mem (D := G) hM_nt hu₁M
  obtain ⟨C₂, ⟨hC₂, hu₂C⟩, -⟩ := existsUnique_isChildModule_mem (D := G) hM_nt hu₂M
  let k₁ : G.ChildModule M := ⟨C₁, hC₁⟩; let k₂ : G.ChildModule M := ⟨C₂, hC₂⟩
  have hk₁ : k₁.1 ⊆ M₁ := (hsub k₁).resolve_right fun h ↦ Set.disjoint_left.mp hdisj hu₁ (h hu₁C)
  have hk₂ : k₂.1 ⊆ M₂ := (hsub k₂).resolve_left fun h ↦ Set.disjoint_right.mp hdisj hu₂ (h hu₂C)
  have hadj_cross ⦃a b : G.ChildModule M⦄ (ha : a.1 ⊆ M₁) (hb : b.1 ⊆ M₂) :
      (G.childQuotient M).Adj a b ∧ (G.childQuotient M).Adj b a := by
    obtain ⟨x, hx⟩ := a.2.nonempty; obtain ⟨y, hy⟩ := b.2.nonempty
    have hne : a ≠ b := fun heq ↦ Set.disjoint_left.mp hdisj (ha hx) (hb (by cases heq; exact hx))
    exact ⟨childQuotient_adj_iff_exists.mpr ⟨hne, x, hx, y, hy, h12 (ha hx) (hb hy)⟩,
      childQuotient_adj_iff_exists.mpr ⟨hne.symm, y, hy, x, hx, h21 (hb hy) (ha hx)⟩⟩
  have hnot_par : ¬ (G.childQuotient M).IsParallelQuotient :=
    fun hp ↦ (isParallelQuotient_iff.mp hp).2 (hadj_cross hk₁ hk₂).1
  have hnot_ord : ¬ (G.childQuotient M).IsOrderedQuotient := fun ho ↦
    (isOrderedQuotient_iff.mp ho).2.1.isOriented.not_adj_symm (hadj_cross hk₁ hk₂).1
      (hadj_cross hk₁ hk₂).2
  by_cases hM_str : G.IsStrongModule M
  · rcases childQuotient_classification hM_str hM_nt with hs | hp | ho | hpr
    · exact isSeriesModule_iff.mpr ⟨hM_nt, hM, hs⟩
    · exact (hnot_par hp).elim
    · exact (hnot_ord ho).elim
    · obtain ⟨hcard, hprime⟩ := isPrimeQuotient_iff.mp hpr
      have hS₁_mod : (G.childQuotient M).IsModule {c | c.1 ⊆ M₁} := isModule_iff.mpr
        fun x hx a b ha hb ↦ ⟨iff_of_true (hadj_cross ha ((hsub x).resolve_left hx)).2
          (hadj_cross hb ((hsub x).resolve_left hx)).2,
          iff_of_true (hadj_cross ha ((hsub x).resolve_left hx)).1
          (hadj_cross hb ((hsub x).resolve_left hx)).1⟩
      have hS₂_mod : (G.childQuotient M).IsModule {c | c.1 ⊆ M₂} := isModule_iff.mpr
        fun x hx a b ha hb ↦ ⟨iff_of_true (hadj_cross ((hsub x).resolve_right hx) ha).1
          (hadj_cross ((hsub x).resolve_right hx) hb).1,
          iff_of_true (hadj_cross ((hsub x).resolve_right hx) ha).2
          (hadj_cross ((hsub x).resolve_right hx) hb).2⟩
      have hS₁ := (isPrimeDigraph_iff.mp hprime hS₁_mod).resolve_left
        fun hu ↦ Set.disjoint_right.mp hdisj hu₂ ((Set.eq_univ_iff_forall.mp hu k₂) hu₂C)
      have hS₂ := (isPrimeDigraph_iff.mp hprime hS₂_mod).resolve_left
        fun hu ↦ Set.disjoint_left.mp hdisj hu₁ ((Set.eq_univ_iff_forall.mp hu k₁) hu₁C)
      have huniv : (Set.univ : Set (G.ChildModule M)) ⊆ {k₁, k₂} := fun c _ ↦
        (hsub c).elim (fun hc₁ ↦ .inl (hS₁ hc₁ hk₁)) (fun hc₂ ↦ .inr (hS₂ hc₂ hk₂))
      have hle : Nat.card (G.ChildModule M) ≤ 2 := by
        rw [← Set.ncard_univ]; exact (Set.ncard_le_ncard huniv (Set.toFinite _)).trans
          ((Set.ncard_insert_le k₁ {k₂}).trans (by rw [Set.ncard_singleton]))
      omega
  · rcases weakModule_classification (isWeakModule_iff.mpr ⟨hM_nt.nonempty, hM, hM_str⟩) with
      hs | hp | ho
    exacts [hs, (hnot_par (isParallelModule_iff.mp hp).2.2).elim,
      (hnot_ord (isOrderedModule_iff.mp ho).2.2).elim]
/-- Undirected specialization of `isSeriesModule_of_biclique_partition`. -/
theorem isSeriesModule_of_undirected_biclique_partition [Finite V] {H : Digraph V}
    {M M₁ M₂ : Set V} (hH : IsUndirected H) (hM : H.IsModule M) (hM₁ : M₁.Nonempty)
    (hM₂ : M₂.Nonempty) (hdisj : Disjoint M₁ M₂) (hunion : M₁ ∪ M₂ = M)
    (hadj : ∀ ⦃u v : V⦄, u ∈ M₁ → v ∈ M₂ → H.Adj u v) : IsSeriesModule H M :=
  isSeriesModule_of_biclique_partition hM hM₁ hM₂ hdisj hunion hadj
    (fun _ _ hu hv ↦ hH.symm (hadj hv hu))
/-- In an undirected finite digraph `H`, a series module `M` is not strong if a nonempty disjoint
set `X` makes `M ∪ X` a module of `H` with every vertex of `M` adjacent to every vertex of `X`. -/
theorem not_isStrongModule_of_ssubset_biclique [Finite V] {H : Digraph V} {M X : Set V}
    (hH : IsUndirected H) (hM_ser : IsSeriesModule H M) (hX : X.Nonempty) (hdisj : Disjoint M X)
    (hMX : H.IsModule (M ∪ X)) (hadj : ∀ ⦃m x : V⦄, m ∈ M → x ∈ X → H.Adj m x) :
    ¬ H.IsStrongModule M := by
  obtain ⟨hM_nt, -, hQ_ser⟩ := isSeriesModule_iff.mp hM_ser
  obtain ⟨⟨c₁, -, -⟩, hser⟩ := isSeriesQuotient_iff.mp hQ_ser
  let L : Set V := (M \ c₁.1) ∪ X
  have hL_sub : L ⊆ M ∪ X := Set.union_subset_union_left X Set.sdiff_subset
  have hL_mod : H.IsModule L := isModule_iff.mpr fun z hz a b ha hb ↦ by
    by_cases hzMX : z ∈ M ∪ X
    · have hz_c₁ : z ∈ c₁.1 := hzMX.elim (fun hzM ↦ by_contra fun hzc ↦ hz (.inl ⟨hzM, hzc⟩))
        (fun hzX ↦ (hz (.inr hzX)).elim)
      have hall (w) (hw : w ∈ L) : H.Adj z w := hw.elim
        (fun ⟨hwM, hwc₁⟩ ↦ by
          obtain ⟨Cw, ⟨hCw, hwCw⟩, -⟩ := existsUnique_isChildModule_mem (D := H) hM_nt hwM
          have hne : c₁ ≠ ⟨Cw, hCw⟩ := fun heq ↦ hwc₁ (by cases heq; exact hwCw)
          exact (childQuotient_adj_iff_forall hne).mp (hser hne) z hz_c₁ w hwCw)
        (hadj (c₁.2.subset hz_c₁))
      exact ⟨iff_of_true (hall a ha) (hall b hb),
        iff_of_true (hH.symm (hall a ha)) (hH.symm (hall b hb))⟩
    · exact isModule_iff.mp hMX hzMX (hL_sub ha) (hL_sub hb)
  obtain ⟨m₀, hm₀M, hm₀c⟩ := Set.exists_of_ssubset c₁.2.ssubset
  obtain ⟨u₀, hu₀c⟩ := c₁.2.nonempty; obtain ⟨x₀, hx₀⟩ := hX
  exact fun hM_str ↦ hM_str.not_modulesOverlap hL_mod <| modulesOverlap_iff.mpr
    ⟨⟨m₀, hm₀M, .inl ⟨hm₀M, hm₀c⟩⟩, fun hML ↦ (hML (c₁.2.subset hu₀c)).elim (fun h ↦ h.2 hu₀c)
      (Set.disjoint_left.mp hdisj (c₁.2.subset hu₀c)),
      fun hLM ↦ Set.disjoint_right.mp hdisj hx₀ (hLM (.inr hx₀))⟩
end SeriesModules

/-! ### 3. Strong Modules of Transitive Acyclic Digraphs -/

section TransitiveStrongModules
variable {V : Type*}

/-- Every module of `G` is also a module of its undirected closure `ucl G`. -/
theorem isModule_ucl_of_isModule {G : Digraph V} {M : Set V} (hM : G.IsModule M) :
    (ucl G).IsModule M := by
  rw [ucl_def, invGraph_def]; exact hM.sup (isModule_reverse_iff.mpr hM)
private lemma isModule_of_isStrongModule_ucl [Finite V] {G : Digraph V}
    (htrans : IsSimpleTransitive G) (hacyc : G.IsAcyclic) {M : Set V}
    (hM : (ucl G).IsStrongModule M) : G.IsModule M := by
  have hor := hacyc.isOriented
  have htr := (IsOriented.isSimpleTransitive_iff_isTransitive hor).mp htrans
  by_contra hnot_mod
  have hex_split : ∃ x ∉ M, (∃ p ∈ M, G.Adj p x) ∧ (∃ s ∈ M, G.Adj x s) := by
    rw [Digraph.isModule_iff_forall_or_forall_not, not_forall] at hnot_mod
    obtain ⟨x, hx⟩ := hnot_mod; rw [not_imp] at hx; obtain ⟨hxM, hsplit⟩ := hx
    rcases not_and_or.mp hsplit with hout | hin
    · push Not at hout; obtain ⟨⟨p, hpM, hnxp⟩, ⟨s, hsM, hxs⟩⟩ := hout
      exact ⟨x, hxM, ⟨p, hpM, ((ucl_adj G x p).mp ((hM.isModule.adj_iff_right hxM hsM hpM).mp
        ((ucl_adj G x s).mpr (.inl hxs)))).resolve_left hnxp⟩, ⟨s, hsM, hxs⟩⟩
    · push Not at hin; obtain ⟨⟨s, hsM, hnsx⟩, ⟨p, hpM, hpx⟩⟩ := hin
      exact ⟨x, hxM, ⟨p, hpM, hpx⟩, ⟨s, hsM, ((ucl_adj G x s).mp
        ((hM.isModule.adj_iff_right hxM hpM hsM).mp
          ((ucl_adj G x p).mpr (.inr hpx)))).resolve_right hnsx⟩⟩
  obtain ⟨x, hxM, ⟨p₀, hp₀M, hp₀x⟩, ⟨s₀, hs₀M, hxs₀⟩⟩ := hex_split
  let MP : Set V := M ∩ G.inNeighborSet x; let MS : Set V := M ∩ G.outNeighborSet x
  have hp₀MP : p₀ ∈ MP := ⟨hp₀M, mem_inNeighborSet_iff.mpr hp₀x⟩
  have hs₀MS : s₀ ∈ MS := ⟨hs₀M, mem_outNeighborSet_iff.mpr hxs₀⟩
  have hdisj_PS : Disjoint MP MS := Set.disjoint_left.mpr fun _ hp hs ↦
    hor.not_adj_symm (mem_inNeighborSet_iff.mp hp.2) (mem_outNeighborSet_iff.mp hs.2)
  have hunion_PS : MP ∪ MS = M := Set.Subset.antisymm
    (Set.union_subset Set.inter_subset_left Set.inter_subset_left) fun m hm ↦
      ((ucl_adj G x m).mp ((hM.isModule.adj_iff_right hxM hs₀M hm).mp
        ((ucl_adj G x s₀).mpr (.inl hxs₀)))).elim
        (fun hxm ↦ .inr ⟨hm, mem_outNeighborSet_iff.mpr hxm⟩)
        (fun hmx ↦ .inl ⟨hm, mem_inNeighborSet_iff.mpr hmx⟩)
  have hM_ser : IsSeriesModule (ucl G) M := isSeriesModule_of_undirected_biclique_partition
    (isUndirected_ucl G) hM.isModule ⟨p₀, hp₀MP⟩ ⟨s₀, hs₀MS⟩ hdisj_PS hunion_PS fun _ _ hp hs ↦
      (ucl_adj G _ _).mpr (.inl (htr.trans (mem_inNeighborSet_iff.mp hp.2)
        (mem_outNeighborSet_iff.mp hs.2)))
  let X : Set V := {x' | x' ∉ M ∧ M ∩ G.inNeighborSet x' = MP ∧ M ∩ G.outNeighborSet x' = MS}
  have hinX {x' p} (hx' : x' ∈ X) (hp : p ∈ MP) : G.Adj p x' :=
    mem_inNeighborSet_iff.mp (hx'.2.1 ▸ hp : p ∈ M ∩ G.inNeighborSet x').2
  have houtX {x' s} (hx' : x' ∈ X) (hs : s ∈ MS) : G.Adj x' s :=
    mem_outNeighborSet_iff.mp (hx'.2.2 ▸ hs : s ∈ M ∩ G.outNeighborSet x').2
  have hMX_adj ⦃m x'⦄ (hm : m ∈ M) (hx' : x' ∈ X) : (ucl G).Adj m x' :=
    (by rwa [← hunion_PS] at hm : m ∈ MP ∪ MS).elim
      (fun hmP ↦ (ucl_adj G m x').mpr (.inl (hinX hx' hmP)))
      (fun hmS ↦ (ucl_adj G m x').mpr (.inr (houtX hx' hmS)))
  have hMX_mod : (ucl G).IsModule (M ∪ X) := Digraph.isModule_iff_forall_or_forall_not.mpr
    fun y hyMX ↦ by
      have hyM : y ∉ M := fun h ↦ hyMX (.inl h); have hyX : y ∉ X := fun h ↦ hyMX (.inr h)
      by_cases hex : ∃ w ∈ M ∪ X, (ucl G).Adj y w
      · have hall (w) (hw : w ∈ M ∪ X) : (ucl G).Adj y w := by
          obtain ⟨w₀, hw₀, hyw₀⟩ := hex
          obtain ⟨m₁, hm₁M, hym₁⟩ : ∃ m ∈ M, (ucl G).Adj y m := hw₀.elim (⟨w₀, ·, hyw₀⟩)
            fun hw₀X ↦ ((ucl_adj G y w₀).mp hyw₀).elim
              (fun h ↦ ⟨s₀, hs₀M, (ucl_adj G y s₀).mpr (.inl (htr.trans h (houtX hw₀X hs₀MS)))⟩)
              (fun h ↦ ⟨p₀, hp₀M, (ucl_adj G y p₀).mpr (.inr (htr.trans (hinX hw₀X hp₀MP) h))⟩)
          have hallM (m) (hm : m ∈ M) : G.Adj y m ∨ G.Adj m y :=
            (ucl_adj G y m).mp ((hM.isModule.adj_iff_right hyM hm₁M hm).mp hym₁)
          have hex_w : (∃ p ∈ MP, G.Adj y p) ∨ ∃ s ∈ MS, G.Adj s y := by
            by_contra hnone; push Not at hnone; obtain ⟨hno_yp, hno_sy⟩ := hnone
            refine hyX ⟨hyM, Set.ext fun m ↦ ⟨fun hm ↦ ?_, fun hmP ↦ ?_⟩,
              Set.ext fun m ↦ ⟨fun hm ↦ ?_, fun hmS ↦ ?_⟩⟩
            · exact (by have h := hm.1; rwa [← hunion_PS] at h : m ∈ MP ∪ MS).resolve_right
                fun hmS ↦ hno_sy m hmS (mem_inNeighborSet_iff.mp hm.2)
            · exact ⟨hmP.1, mem_inNeighborSet_iff.mpr ((hallM m hmP.1).resolve_left (hno_yp m hmP))⟩
            · exact (by have h := hm.1; rwa [← hunion_PS] at h : m ∈ MP ∪ MS).resolve_left
                fun hmP ↦ hno_yp m hmP (mem_outNeighborSet_iff.mp hm.2)
            · exact ⟨hmS.1, mem_outNeighborSet_iff.mpr
                ((hallM m hmS.1).resolve_right (hno_sy m hmS))⟩
          exact hw.elim (fun hwM ↦ (ucl_adj G y w).mpr (hallM w hwM)) fun hwX ↦ hex_w.elim
            (fun ⟨p, hpMP, hyp⟩ ↦ (ucl_adj G y w).mpr (.inl (htr.trans hyp (hinX hwX hpMP))))
            (fun ⟨s, hsMS, hsy⟩ ↦ (ucl_adj G y w).mpr (.inr (htr.trans (houtX hwX hsMS) hsy)))
        exact ⟨.inl hall, .inl fun w hw ↦ (isUndirected_ucl G).symm (hall w hw)⟩
      · push Not at hex
        exact ⟨.inr hex, .inr fun w hw hwy ↦ hex w hw ((isUndirected_ucl G).symm hwy)⟩
  exact not_isStrongModule_of_ssubset_biclique (X := X) (isUndirected_ucl G) hM_ser
    ⟨x, hxM, rfl, rfl⟩ (Set.disjoint_left.mpr fun _ hm hx' ↦ hx'.1 hm) hMX_mod hMX_adj hM
private lemma isStrongModule_of_isStrongModule_ucl [Finite V] {G : Digraph V}
    (htrans : IsSimpleTransitive G) (hacyc : G.IsAcyclic) {M : Set V}
    (hM : (ucl G).IsStrongModule M) : G.IsStrongModule M :=
  isStrongModule_iff.mpr ⟨hM.nonempty, isModule_of_isStrongModule_ucl htrans hacyc hM,
    fun _ hN ↦ hM.not_modulesOverlap (isModule_ucl_of_isModule hN)⟩
private lemma eq_univ_of_isParallelQuotient_of_isStrongModule {W : Type*} {Q : Digraph W}
    {S : Set W} (hQ : Q.IsParallelQuotient) (hS : Q.IsStrongModule S) (hnt : S.Nontrivial) :
    S = Set.univ := by
  by_contra hne_univ; obtain ⟨z, hz⟩ := Set.nonempty_compl.mpr hne_univ
  obtain ⟨a, ha, b, hb, hab⟩ := hnt; have hno := (isParallelQuotient_iff.mp hQ).2
  have hQ_bot : Q = ⊥ := by ext u v; exact iff_of_false (@hno u v) False.elim
  have hmod : Q.IsModule ({a, z} : Set W) := hQ_bot ▸ isModule_bot _
  exact hS.not_modulesOverlap hmod <| modulesOverlap_iff.mpr ⟨⟨a, ha, .inl rfl⟩,
    fun hsub ↦ (hsub hb).elim (hab ·.symm) (fun hbz ↦ hz (hbz ▸ hb)),
    fun hsub ↦ hz (hsub (.inr rfl))⟩
private lemma not_forall_adj_of_isOrderedQuotient {W : Type*} [Finite W] {Q : Digraph W}
    {S : Set W} (htourn : Q.IsTournament) (htr : Q.IsTransitive) (hS : Q.IsStrongModule S)
    (hnt : S.Nontrivial) {z : W} (hz : z ∉ S) : ¬ ∀ w ∈ S, Q.Adj z w := fun hall ↦ by
  have : Nonempty S := hnt.nonempty.to_subtype
  obtain ⟨b, hb_sink⟩ := ((htr.induce S).isAcyclic_of_isOriented
    (htourn.induce S).isOriented).exists_isSink
  have hT_mod : Q.IsModule {w | Q.Adj w b.1} := isModule_iff.mpr fun x hx u v hu hv ↦ by
    rcases eq_or_ne x b.1 with rfl | hne
    · exact ⟨iff_of_false (htourn.isOriented.not_adj_symm hu) (htourn.isOriented.not_adj_symm hv),
        iff_of_true hu hv⟩
    · have hbx := (htourn.adj_or_adj hne.symm).resolve_right hx
      exact ⟨iff_of_false (htourn.isOriented.not_adj_symm (htr.trans hu hbx))
          (htourn.isOriented.not_adj_symm (htr.trans hv hbx)),
        iff_of_true (htr.trans hu hbx) (htr.trans hv hbx)⟩
  obtain ⟨a, haS, hab⟩ := hnt.exists_ne b.1
  exact hS.not_modulesOverlap hT_mod <| modulesOverlap_iff.mpr
    ⟨⟨a, haS, (htourn.adj_or_adj hab).resolve_right fun h ↦ hb_sink.not_adj ⟨a, haS⟩
      (induce_adj.mpr h)⟩, fun hsub ↦ htourn.isLoopless.not_adj_self b.1 (hsub b.2),
      fun hsub ↦ hz (hsub (hall b.1 b.2))⟩
private lemma eq_univ_of_isOrderedQuotient_of_isStrongModule {W : Type*} [Finite W] {Q : Digraph W}
    {S : Set W} (hQ : Q.IsOrderedQuotient) (hS : Q.IsStrongModule S) (hnt : S.Nontrivial) :
    S = Set.univ := by
  obtain ⟨-, htourn, htr⟩ := isOrderedQuotient_iff.mp hQ; by_contra hne_univ
  obtain ⟨z, hz⟩ := Set.nonempty_compl.mpr hne_univ; obtain ⟨u₀, hu₀⟩ := hnt.nonempty
  rcases htourn.adj_or_adj (fun h : z = u₀ ↦ hz (h ▸ hu₀)) with hzu₀ | hu₀z
  · exact not_forall_adj_of_isOrderedQuotient htourn htr hS hnt hz
      fun w hw ↦ (hS.isModule.adj_iff_right hz hu₀ hw).mp hzu₀
  · exact not_forall_adj_of_isOrderedQuotient (isTournament_reverse_iff.mpr htourn) htr.reverse
      (isStrongModule_reverse_iff.mpr hS) hnt hz
      fun w hw ↦ (hS.isModule.adj_iff_left hz hu₀ hw).mp hu₀z
private lemma isOrderedQuotient_modularQuotient_of_total {I W : Type*} [Nontrivial I]
    {D : Digraph W} {P : I → Set W} (hor : D.IsOriented) (htr : D.IsTransitive)
    (hP : D.IsModularPartition P)
    (htot : ∀ ⦃i j : I⦄, i ≠ j → ∃ u ∈ P i, ∃ v ∈ P j, D.Adj u v ∨ D.Adj v u) :
    (D.modularQuotient P).IsOrderedQuotient := by
  refine isOrderedQuotient_iff.mpr ⟨‹Nontrivial I›, isTournament_iff_isLoopless_and_forall_ne.mpr
    ⟨isLoopless_modularQuotient _ _, fun i j hne ↦ ⟨?_, ?_⟩⟩,
    isTransitive_iff.mpr fun i j k h12 h23 ↦ ?_⟩
  · intro h12 h21; obtain ⟨u, hu⟩ := hP.nonempty i; obtain ⟨v, hv⟩ := hP.nonempty j
    exact hor.not_adj_symm ((hP.modularQuotient_adj_iff_of_mem hne hu hv).mp h12)
      ((hP.modularQuotient_adj_iff_of_mem hne.symm hv hu).mp h21)
  · intro hn21; obtain ⟨u, hu, v, hv, hor_uv⟩ := htot hne
    exact hor_uv.elim ((hP.modularQuotient_adj_iff_of_mem hne hu hv).mpr)
      fun hvu ↦ (hn21 ((hP.modularQuotient_adj_iff_of_mem hne.symm hv hu).mpr hvu)).elim
  · obtain ⟨u, hu⟩ := hP.nonempty i; obtain ⟨v, hv⟩ := hP.nonempty j
    obtain ⟨w, hw⟩ := hP.nonempty k
    have huv := (hP.modularQuotient_adj_iff_of_mem (modularQuotient_adj.mp h12).1 hu hv).mp h12
    have hvw := (hP.modularQuotient_adj_iff_of_mem (modularQuotient_adj.mp h23).1 hv hw).mp h23
    have hne_ik : i ≠ k := fun heq ↦ hor.not_adj_symm huv
      ((hP.modularQuotient_adj_iff_of_mem (modularQuotient_adj.mp h23).1 hv (heq ▸ hu)).mp h23)
    exact (hP.modularQuotient_adj_iff_of_mem hne_ik hu hw).mpr (htr.trans huv hvw)
private lemma ucl_strongClosure_partition [Finite V] {G : Digraph V}
    (htrans : IsSimpleTransitive G) (hacyc : G.IsAcyclic) {M : Set V}
    (hM_weak : (ucl G).IsWeakModule M) :
    let Mplus := (ucl G).strongClosure M
    let P : (ucl G).ChildModule Mplus → Set Mplus := fun c ↦ Subtype.val ⁻¹' c.1
    G.IsStrongModule Mplus ∧ (G.induce Mplus).IsModularPartition P ∧
      (∀ c, (G.induce Mplus).IsStrongModule (P c)) ∧
      (Subtype.val ⁻¹' M : Set Mplus) = ⋃ c ∈ ({c | c.1 ⊆ M} : Set _), P c ∧
      ∀ ⦃c₁ c₂⦄, ((G.induce Mplus).modularQuotient P).Adj c₁ c₂ →
        ((ucl G).childQuotient Mplus).Adj c₁ c₂ := by
  intro Mplus P
  have hMplus_G := isStrongModule_of_isStrongModule_ucl htrans hacyc
    ((ucl G).isStrongModule_strongClosure hM_weak.nonempty)
  have hP_ucl := (ucl G).isModularPartition_childPart_induce hM_weak.nontrivial_strongClosure
  have hP_str (c) : (G.induce Mplus).IsStrongModule (P c) :=
    (hMplus_G.isStrongModule_subset_iff c.2.subset).mp
      (isStrongModule_of_isStrongModule_ucl htrans hacyc c.2.isStrongModule)
  refine ⟨hMplus_G, isModularPartition_iff.mpr ⟨hP_ucl.nonempty, hP_ucl.pairwise_disjoint,
    hP_ucl.iUnion_eq_univ, fun c ↦ (hP_str c).isModule⟩, hP_str, ?_, fun c₁ c₂ hadj ↦ ?_⟩
  · ext ⟨v, hv⟩; simp only [P, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun hvM ↦ ?_, fun ⟨_, hcM, hvc⟩ ↦ hcM hvc⟩
    obtain ⟨C, ⟨hC, hvC⟩, -⟩ :=
      existsUnique_isChildModule_mem (D := ucl G) hM_weak.nontrivial_strongClosure hv
    exact ⟨⟨C, hC⟩, (disjoint_or_subset_of_isChildModule_strongClosure hM_weak hC).resolve_left
      (Set.not_disjoint_iff.mpr ⟨v, hvC, hvM⟩), hvC⟩
  · obtain ⟨hne, u, hu, v, hv, huv⟩ := modularQuotient_adj.mp hadj
    exact (childQuotient_adj_iff_exists (D := ucl G)).mpr
      ⟨hne, u.1, hu, v.1, hv, (ucl_adj G u.1 v.1).mpr (.inl (induce_adj.mp huv))⟩
private lemma isStrongModule_ucl_of_isStrongModule [Finite V] {G : Digraph V}
    (htrans : IsSimpleTransitive G) (hacyc : G.IsAcyclic) {M : Set V}
    (hM : G.IsStrongModule M) : (ucl G).IsStrongModule M := by
  have hor := hacyc.isOriented
  have htr := (IsOriented.isSimpleTransitive_iff_isTransitive hor).mp htrans
  by_contra hnot_str
  have hM_weak := isWeakModule_iff.mpr ⟨hM.nonempty, isModule_ucl_of_isModule hM.isModule, hnot_str⟩
  obtain ⟨hMplus_G, hP_G, hP_G_str, hpre_eq, hadj_imp⟩ :=
    ucl_strongClosure_partition htrans hacyc hM_weak
  obtain ⟨hS_mod_ucl, hS_ne_univ, hS_nt⟩ := (ucl G).isModule_childQuotient_strongClosure hM_weak
  have hS_str_G := (hP_G.isStrongModule_biUnion_iff hP_G_str).mp
    (hpre_eq ▸ (hMplus_G.isStrongModule_subset_iff subset_strongClosure).mp hM)
  rcases childQuotient_classification_of_isSymmetric (isUndirected_iff.mp (isUndirected_ucl G))
      ((ucl G).isStrongModule_strongClosure hM.nonempty) hM_weak.nontrivial_strongClosure with
      hs | hp | hpr
  · obtain ⟨_, hser⟩ := isSeriesQuotient_iff.mp hs
    have hQG_ord := isOrderedQuotient_modularQuotient_of_total (hor.induce _) (htr.induce _) hP_G
      fun c₁ c₂ hne ↦ by
        obtain ⟨_, u, hu, v, hv, hadj⟩ := childQuotient_adj_iff_exists.mp (hser hne)
        exact ⟨⟨u, c₁.2.subset hu⟩, hu, ⟨v, c₂.2.subset hv⟩, hv,
          ((ucl_adj G u v).mp hadj).imp induce_adj.mpr induce_adj.mpr⟩
    exact hS_ne_univ (eq_univ_of_isOrderedQuotient_of_isStrongModule hQG_ord hS_str_G hS_nt)
  · obtain ⟨hI_nt, hpar⟩ := isParallelQuotient_iff.mp hp
    have hQG_par := isParallelQuotient_iff.mpr ⟨hI_nt, fun c₁ c₂ h ↦ hpar (hadj_imp h)⟩
    exact hS_ne_univ (eq_univ_of_isParallelQuotient_of_isStrongModule hQG_par hS_str_G hS_nt)
  · exact not_isPrimeDigraph_iff.mpr ⟨_, hS_mod_ucl, hS_ne_univ, hS_nt⟩
      (isPrimeQuotient_iff.mp hpr).2
/-- Let `G` be a finite off-diagonally transitive acyclic digraph. A subset `M` of vertices is a
strong module of `G` if and only if `M` is a strong module of the undirected closure `ucl G`. -/
theorem isStrongModule_iff_ucl [Finite V] {G : Digraph V} (htrans : IsSimpleTransitive G)
    (hacyc : G.IsAcyclic) {M : Set V} : G.IsStrongModule M ↔ (ucl G).IsStrongModule M :=
  ⟨isStrongModule_ucl_of_isStrongModule htrans hacyc,
    isStrongModule_of_isStrongModule_ucl htrans hacyc⟩
/-- Strong-module equivalence between a finite transitive acyclic digraph `G` (stated using
`Digraph.IsTransitive`) and its undirected closure `ucl G`. -/
theorem isStrongModule_iff_ucl_of_isTransitive [Finite V] {G : Digraph V}
    (htrans : G.IsTransitive) (hacyc : G.IsAcyclic) {M : Set V} :
    G.IsStrongModule M ↔ (ucl G).IsStrongModule M :=
  isStrongModule_iff_ucl (IsTransitive.isSimpleTransitive htrans) hacyc
/-- In a finite transitive acyclic digraph `G`, `parentStrongModule` agrees in `G` and `ucl G`. -/
theorem parentStrongModule_eq_ucl [Finite V] {G : Digraph V} (htrans : IsSimpleTransitive G)
    (hacyc : G.IsAcyclic) (M : Set V) :
    parentStrongModule G M = parentStrongModule (ucl G) M := by
  simp only [parentStrongModule_def, strongClosure_def, isStrongModule_iff_ucl htrans hacyc]
end TransitiveStrongModules

/-! ### 4. Relabelling the Modular Decomposition Tree -/

section ModularTreeRelabelling
variable {V : Type*}

/-- No module of an oriented digraph is a series module. -/
theorem not_isSeriesModule_of_isOriented {G : Digraph V} (hor : G.IsOriented) (N : Set V) :
    ¬ IsSeriesModule G N := fun hs ↦ by
  obtain ⟨⟨c₁, c₂, hne⟩, hser⟩ := isSeriesQuotient_iff.mp (isSeriesModule_iff.mp hs).2.2
  obtain ⟨u, hu⟩ := c₁.2.nonempty; obtain ⟨v, hv⟩ := c₂.2.nonempty
  exact hor.not_adj_symm ((childQuotient_adj_iff_forall hne).mp (hser hne) u hu v hv)
    ((childQuotient_adj_iff_forall hne.symm).mp (hser hne.symm) v hv u hu)
/-- No module of an acyclic digraph is a series module. -/
theorem not_isSeriesModule_of_isAcyclic {G : Digraph V} (hacyc : G.IsAcyclic) (N : Set V) :
    ¬ IsSeriesModule G N := not_isSeriesModule_of_isOriented hacyc.isOriented N
/-- No module of an undirected digraph is an ordered module. -/
theorem not_isOrderedModule_of_isUndirected {H : Digraph V} (hu : IsUndirected H) (N : Set V) :
    ¬ IsOrderedModule H N :=
  fun ho ↦ not_isOrderedQuotient_of_isSymmetric ((isUndirected_iff.mp hu).childQuotient N)
    (isOrderedModule_iff.mp ho).2.2
/-- No module of `ucl G` is an ordered module. -/
theorem not_isOrderedModule_ucl (G : Digraph V) (N : Set V) : ¬ IsOrderedModule (ucl G) N :=
  not_isOrderedModule_of_isUndirected (isUndirected_ucl G) N
/-- For a finite transitive acyclic digraph `G`, `G` and `ucl G` have identical child modules. -/
theorem isChildModule_iff_ucl [Finite V] {G : Digraph V} (htrans : IsSimpleTransitive G)
    (hacyc : G.IsAcyclic) {N C : Set V} : G.IsChildModule N C ↔ (ucl G).IsChildModule N C := by
  simp only [isChildModule_iff, isStrongModule_iff_ucl htrans hacyc]
/-- Digraph isomorphism between `ucl (G.childQuotient N)` and `(ucl G).childQuotient N`. -/
def childQuotientUclIso [Finite V] {G : Digraph V} (htrans : IsSimpleTransitive G)
    (hacyc : G.IsAcyclic) (N : Set V) :
    (ucl (G.childQuotient N)).Iso ((ucl G).childQuotient N) where
  toFun c := ⟨c.1, (isChildModule_iff_ucl htrans hacyc).mp c.2⟩
  invFun c := ⟨c.1, (isChildModule_iff_ucl htrans hacyc).mpr c.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' {c₁ c₂} := by
    have hne : (⟨c₁.1, (isChildModule_iff_ucl htrans hacyc).mp c₁.2⟩ : (ucl G).ChildModule N) ≠
        ⟨c₂.1, (isChildModule_iff_ucl htrans hacyc).mp c₂.2⟩ ↔ c₁ ≠ c₂ := by simp [Subtype.ext_iff]
    simp only [Equiv.coe_fn_mk, ucl_adj, childQuotient_adj_iff_exists, hne]
    exact ⟨fun ⟨hne, u, hu, v, hv, hadj⟩ ↦ hadj.elim (fun huv ↦ .inl ⟨hne, u, hu, v, hv, huv⟩)
        (fun hvu ↦ .inr ⟨hne.symm, v, hv, u, hu, hvu⟩),
      fun h ↦ h.elim (fun ⟨hne, u, hu, v, hv, huv⟩ ↦ ⟨hne, u, hu, v, hv, .inl huv⟩)
        (fun ⟨hne, v, hv, u, hu, hvu⟩ ↦ ⟨hne.symm, u, hu, v, hv, .inr hvu⟩)⟩
@[simp] theorem coe_childQuotientUclIso_apply [Finite V] {G : Digraph V}
    (htrans : IsSimpleTransitive G) (hacyc : G.IsAcyclic) (N : Set V) (c : G.ChildModule N) :
    ((childQuotientUclIso htrans hacyc N c : (ucl G).ChildModule N) : Set V) = c.1 := by rfl
/-- For a finite transitive acyclic digraph `G`, `N` is parallel in `G` iff in `ucl G`. -/
theorem isParallelModule_iff_ucl [Finite V] {G : Digraph V} (htrans : IsSimpleTransitive G)
    (hacyc : G.IsAcyclic) {N : Set V} : IsParallelModule G N ↔ IsParallelModule (ucl G) N := by
  let φ := childQuotientUclIso htrans hacyc N
  have hQ_iff : (G.childQuotient N).IsParallelQuotient ↔
      ((ucl G).childQuotient N).IsParallelQuotient := by
    rw [← φ.isParallelQuotient_iff, isParallelQuotient_iff, isParallelQuotient_iff]
    exact and_congr_right fun _ ↦
      ⟨fun h u v hadj ↦ ((ucl_adj _ u v).mp hadj).elim (@h u v) (@h v u),
        fun h u v huv ↦ h ((ucl_adj _ u v).mpr (.inl huv))⟩
  rw [isParallelModule_iff, isParallelModule_iff]
  refine ⟨fun ⟨hnt, hmod, hp⟩ ↦ ⟨hnt, isModule_ucl_of_isModule hmod, hQ_iff.mp hp⟩,
    fun ⟨hnt, hmod_ucl, hp_ucl⟩ ↦ ⟨hnt, ?_, hQ_iff.mpr hp_ucl⟩⟩
  by_cases hstr_ucl : (ucl G).IsStrongModule N
  · exact ((isStrongModule_iff_ucl htrans hacyc).mpr hstr_ucl).isModule
  · have hweak_ucl := isWeakModule_iff.mpr ⟨hnt.nonempty, hmod_ucl, hstr_ucl⟩
    obtain ⟨hMplus_G, hP_G, -, hpre_eq, hadj_imp⟩ :=
      ucl_strongClosure_partition htrans hacyc hweak_ucl
    have hp_p := (isParallelModule_iff_parentStrongModule hweak_ucl).mp
      (isParallelModule_iff.mpr ⟨hnt, hmod_ucl, hp_ucl⟩)
    rw [parentStrongModule_def, isParallelModule_iff] at hp_p
    have hno := (isParallelQuotient_iff.mp hp_p.2.2).2
    have hQ_bot : (G.induce ((ucl G).strongClosure N)).modularQuotient
        (fun c : (ucl G).ChildModule ((ucl G).strongClosure N) ↦ Subtype.val ⁻¹' c.1) = ⊥ := by
      ext c₁ c₂; exact iff_of_false (fun h ↦ hno (hadj_imp h)) False.elim
    rw [hMplus_G.isModule.isModule_subset_iff subset_strongClosure, hpre_eq,
      hP_G.isModule_biUnion_iff, hQ_bot]
    exact isModule_bot _
/-- For a module `N` of a finite transitive acyclic digraph `G`, `N` is ordered in `G` iff `N` is
series in `ucl G`. -/
theorem isOrderedModule_iff_isSeriesModule_ucl_of_isModule [Finite V] {G : Digraph V}
    (htrans : IsSimpleTransitive G) (hacyc : G.IsAcyclic) {N : Set V} (hN : G.IsModule N) :
    IsOrderedModule G N ↔ IsSeriesModule (ucl G) N := by
  have hor := hacyc.isOriented
  have htr := (IsOriented.isSimpleTransitive_iff_isTransitive hor).mp htrans
  let φ := childQuotientUclIso htrans hacyc N; rw [isOrderedModule_iff, isSeriesModule_iff]
  refine ⟨fun ⟨hnt, _, ho⟩ ↦ ⟨hnt, isModule_ucl_of_isModule hN, φ.isSeriesQuotient_iff.mp ?_⟩,
    fun ⟨hnt, _, hs_ucl⟩ ↦ ⟨hnt, hN, ?_⟩⟩
  · obtain ⟨hQ_nt, htourn, -⟩ := isOrderedQuotient_iff.mp ho
    exact isSeriesQuotient_iff.mpr ⟨hQ_nt, fun c₁ c₂ hne ↦
      (ucl_adj _ c₁ c₂).mpr (htourn.adj_or_adj hne)⟩
  · obtain ⟨_, hser⟩ := isSeriesQuotient_iff.mp (φ.isSeriesQuotient_iff.mpr hs_ucl)
    rw [childQuotient_def]; have : Nontrivial (G.ChildModule N) := G.nontrivial_childModule hnt
    refine isOrderedQuotient_modularQuotient_of_total (hor.induce N) (htr.induce N)
      (G.isModularPartition_childPart_induce hnt) fun c₁ c₂ hne ↦ ?_
    rcases (ucl_adj _ c₁ c₂).mp (hser hne) with h12 | h21
    · obtain ⟨_, u, hu, v, hv, huv⟩ := childQuotient_adj_iff_exists.mp h12
      exact ⟨⟨u, c₁.2.subset hu⟩, hu, ⟨v, c₂.2.subset hv⟩, hv, .inl (induce_adj.mpr huv)⟩
    · obtain ⟨_, v, hv, u, hu, hvu⟩ := childQuotient_adj_iff_exists.mp h21
      exact ⟨⟨u, c₁.2.subset hu⟩, hu, ⟨v, c₂.2.subset hv⟩, hv, .inr (induce_adj.mpr hvu)⟩
/-- For a strong module `N` of a finite transitive acyclic digraph `G`, `N` is ordered in `G` iff
`N` is series in `ucl G`. -/
theorem isOrderedModule_iff_isSeriesModule_ucl [Finite V] {G : Digraph V}
    (htrans : IsSimpleTransitive G) (hacyc : G.IsAcyclic) {N : Set V} (hN : G.IsStrongModule N) :
    IsOrderedModule G N ↔ IsSeriesModule (ucl G) N :=
  isOrderedModule_iff_isSeriesModule_ucl_of_isModule htrans hacyc hN.isModule
/-- For a finite transitive acyclic digraph `G`, `N` is prime in `G` iff in `ucl G`. -/
theorem isPrimeModule_iff_ucl [Finite V] {G : Digraph V} (htrans : IsSimpleTransitive G)
    (hacyc : G.IsAcyclic) {N : Set V} : IsPrimeModule G N ↔ IsPrimeModule (ucl G) N := by
  have hsymm := isUndirected_iff.mp (isUndirected_ucl G); rw [isPrimeModule_iff, isPrimeModule_iff]
  refine ⟨fun ⟨hnt, hN_G, hpr_G⟩ ↦ ?_, fun ⟨hnt, hN_ucl, hpr_ucl⟩ ↦ ?_⟩
  · have hN_ucl := (isStrongModule_iff_ucl htrans hacyc).mp hN_G
    rcases childQuotient_classification_of_isSymmetric hsymm hN_ucl hnt with hs | hp | hpr
    · exact ((isOrderedModule_iff.mp ((isOrderedModule_iff_isSeriesModule_ucl htrans hacyc hN_G).mpr
        (isSeriesModule_iff.mpr ⟨hnt, hN_ucl.isModule, hs⟩))).2.2.not_isPrimeQuotient hpr_G).elim
    · exact ((isParallelModule_iff.mp ((isParallelModule_iff_ucl htrans hacyc).mpr
        (isParallelModule_iff.mpr ⟨hnt, hN_ucl.isModule, hp⟩))).2.2.not_isPrimeQuotient hpr_G).elim
    · exact ⟨hnt, hN_ucl, hpr⟩
  · have hN_G := (isStrongModule_iff_ucl htrans hacyc).mpr hN_ucl
    rcases childQuotient_classification hN_G hnt with hs | hp | ho | hpr
    · exact (not_isSeriesModule_of_isAcyclic hacyc N
        (isSeriesModule_iff.mpr ⟨hnt, hN_G.isModule, hs⟩)).elim
    · exact ((isParallelModule_iff.mp ((isParallelModule_iff_ucl htrans hacyc).mp
        (isParallelModule_iff.mpr ⟨hnt, hN_G.isModule, hp⟩))).2.2.not_isPrimeQuotient hpr_ucl).elim
    · exact ((isSeriesModule_iff.mp ((isOrderedModule_iff_isSeriesModule_ucl htrans hacyc hN_G).mp
        (isOrderedModule_iff.mpr ⟨hnt, hN_G.isModule, ho⟩))).2.2.not_isPrimeQuotient hpr_ucl).elim
    · exact ⟨hnt, hN_G, hpr⟩
private lemma exists_relabelSeriesToOrdered_iff {P : NodeLabel → Prop} {lbl : NodeLabel} :
    (∃ l, P l ∧ l.relabelSeriesToOrdered = lbl) ↔
      NodeLabel.casesOn lbl (P .prime) False (P .parallel) (P .series ∨ P .ordered) := by
  cases lbl <;> refine ⟨by rintro ⟨(_ | _ | _ | _), h, heq⟩ <;> simp_all, ?_⟩
  exacts [fun h ↦ ⟨.prime, h, by simp⟩, False.elim, fun h ↦ ⟨.parallel, h, by simp⟩,
    fun h ↦ h.elim (fun hs ↦ ⟨.series, hs, by simp⟩) (fun ho ↦ ⟨.ordered, ho, by simp⟩)]
/-- Node-by-node label equivalence between `G` and `ucl G` under `relabelSeriesToOrdered`. -/
theorem hasNodeLabel_iff_relabelSeriesToOrdered [Finite V] {G : Digraph V}
    (htrans : IsSimpleTransitive G) (hacyc : G.IsAcyclic) {N : Set V} {lbl : NodeLabel} :
    HasNodeLabel G N lbl ↔
      ∃ lbl₀, HasNodeLabel (ucl G) N lbl₀ ∧ lbl₀.relabelSeriesToOrdered = lbl := by
  rw [exists_relabelSeriesToOrdered_iff]
  have hstr := isStrongModule_iff_ucl (M := N) htrans hacyc
  cases lbl <;> simp only [hasNodeLabel_prime_iff, hasNodeLabel_series_iff,
    hasNodeLabel_parallel_iff, hasNodeLabel_ordered_iff]
  · exact isPrimeModule_iff_ucl htrans hacyc
  · exact iff_false_intro fun ⟨_, hs⟩ ↦ not_isSeriesModule_of_isAcyclic hacyc N hs
  · exact and_congr hstr (isParallelModule_iff_ucl htrans hacyc)
  · refine ⟨fun ⟨hN, ho⟩ ↦ .inl ⟨hstr.mp hN,
      (isOrderedModule_iff_isSeriesModule_ucl htrans hacyc hN).mp ho⟩, ?_⟩
    rintro (⟨hNu, hs⟩ | ⟨-, ho⟩)
    exacts [⟨hstr.mpr hNu,
      (isOrderedModule_iff_isSeriesModule_ucl htrans hacyc (hstr.mpr hNu)).mpr hs⟩,
      (not_isOrderedModule_ucl G N ho).elim]
/-- For any finite transitive acyclic digraph `G`, the modular decomposition tree of `G` is
obtained from the modular decomposition tree of `ucl G` by relabelling series nodes as ordered
nodes. -/
theorem modularTreeData_eq_relabelSeriesToOrdered [Finite V] {G : Digraph V}
    (htrans : IsSimpleTransitive G) (hacyc : G.IsAcyclic) :
    modularTreeData G = (modularTreeData (ucl G)).relabelSeriesToOrdered := by
  ext N lbl
  · simp only [mem_modularTreeData_nodes_iff, ModularTreeData.relabelSeriesToOrdered_nodes,
      isStrongModule_iff_ucl htrans hacyc]
  · simp only [modularTreeData_nodeLabel, ModularTreeData.relabelSeriesToOrdered_nodeLabel,
      hasNodeLabel_iff_relabelSeriesToOrdered htrans hacyc]
/-- Variant of `modularTreeData_eq_relabelSeriesToOrdered` stated with `Digraph.IsTransitive`. -/
theorem modularTreeData_eq_relabelSeriesToOrdered_of_isTransitive [Finite V] {G : Digraph V}
    (htrans : G.IsTransitive) (hacyc : G.IsAcyclic) :
    modularTreeData G = (modularTreeData (ucl G)).relabelSeriesToOrdered :=
  modularTreeData_eq_relabelSeriesToOrdered (IsTransitive.isSimpleTransitive htrans) hacyc
end ModularTreeRelabelling
end Papers.arxiv_1710_04333
