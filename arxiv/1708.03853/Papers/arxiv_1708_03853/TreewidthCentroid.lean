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
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Papers.arxiv_1708_03853.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Papers.arxiv_1708_03853.FPTFramework
import Papers.arxiv_1708_03853.NPCompleteness

/-!
# Balanced Treewidth Separators via Tree Centroids

Defines `IsVertexSep` (vertex separators in induced subgraphs `G[U]`) and proves that every
vertex set `S` of size `3 * (w + 1) + 3` in a graph of treewidth `≤ w` admits a balanced
2-partition `(A, B)` separated by a vertex set `Z ⊆ U` of size `≤ w + 1`.

## Main definitions

* `Papers.«arxiv-1708.03853».IsVertexSep`:
  a vertex separator `Z ⊆ U` separating `A` from `B` in `G[U]`.

## Main results

* `Papers.«arxiv-1708.03853».exists_balanced_sep_of_hasTreewidthLe`:
  balanced-separator existence from `SimpleGraph.HasTreewidthLe`.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity

public section

/-! ### 1. Vertex separators in induced subgraphs -/

/-- A list `Z` is an `A`-`B` vertex separator in `G[U]` if `Z ⊆ U` and no walk in `G` staying
inside `U \ Z` connects a vertex of `A \ Z` to a vertex of `B \ Z`. -/
@[expose]
def IsVertexSep (G : Graph) (U A B Z : List ℕ) : Prop :=
  (∀ z ∈ Z, z ∈ U) ∧
  ∀ u v : ℕ, u ∈ A → v ∈ B → ∀ p : G.toSimpleGraph.Walk u v,
    (∀ w ∈ p.support, w ∈ U) → ∃ w ∈ p.support, w ∈ Z

/-! ### 2. Balanced separator existence from `HasTreewidthLe` (tree centroid) -/

/-- Packing lemma: given a finset of blocks whose sizes sum to `3 * k + 3` (`k ≥ 1`) with every
block of size `≤ 2 * k + 2`, there is a subset of blocks whose total size lies in
`[k + 1, 2 * k + 2]`. -/
private theorem exists_subset_sum_in_range {α : Type*}
    (I : Finset α) (w : α → ℕ) {k : ℕ}
    (hsum : ∑ i ∈ I, w i = 3 * k + 3) (hmax : ∀ i ∈ I, w i ≤ 2 * k + 2) :
    ∃ J ⊆ I, k + 1 ≤ ∑ i ∈ J, w i ∧ ∑ i ∈ J, w i ≤ 2 * k + 2 := by
  classical
  by_cases hbig : ∃ i ∈ I, k + 1 ≤ w i
  · obtain ⟨i, hiI, hi⟩ := hbig
    exact ⟨{i}, Finset.singleton_subset_iff.mpr hiI, by simpa using hi,
      by simpa using hmax i hiI⟩
  · push Not at hbig
    have hbuild : ∀ s : Finset α, s ⊆ I →
        (∃ J ⊆ s, k + 1 ≤ ∑ i ∈ J, w i ∧ ∑ i ∈ J, w i ≤ 2 * k + 2) ∨
        ∑ i ∈ s, w i ≤ k := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; right; simp
      | @insert a s ha ih =>
        intro hsub
        have hsI : s ⊆ I := Finset.Subset.trans (Finset.subset_insert _ _) hsub
        have haI : a ∈ I := hsub (Finset.mem_insert_self a s)
        rcases ih hsI with ⟨J, hJs, h1, h2⟩ | hsle
        · exact Or.inl ⟨J, Finset.Subset.trans hJs (Finset.subset_insert _ _), h1, h2⟩
        · have haw : w a ≤ k := Nat.le_of_lt_succ (hbig a haI)
          by_cases hge : k + 1 ≤ ∑ i ∈ insert a s, w i
          · left
            refine ⟨insert a s, Finset.Subset.rfl, hge, ?_⟩
            rw [Finset.sum_insert ha]
            omega
          · right; omega
    rcases hbuild I Finset.Subset.rfl with h | hle
    · exact h
    · omega

/-- **Balanced separator lemma for bounded-treewidth graphs**: if `G.induced.HasTreewidthLe w`
(`k = w + 1`) and `S` is a `Nodup` list of `3 * k + 3` vertices of `G`, then for any vertex set
`U` with `S ⊆ U ⊆ G.vertices`, there exists a 2-partition `(A, B)` of `S` with
`k + 1 ≤ A.length ≤ 2 * k + 2` and a vertex separator `Z ⊆ U` of size `≤ k` separating `A` from
`B` in `G[U]`. -/
theorem exists_balanced_sep_of_hasTreewidthLe {G : Graph} {w : ℕ}
    (htw : G.induced.HasTreewidthLe w) {S U : List ℕ}
    (hS_nodup : S.Nodup) (hS_len : S.length = 3 * (w + 1) + 3)
    (hSU : ∀ v ∈ S, v ∈ U) (hUV : ∀ v ∈ U, v ∈ G.vertices) :
    ∃ A B : List ℕ, A.Nodup ∧ B.Nodup ∧
      (∀ v, v ∈ S ↔ v ∈ A ∨ v ∈ B) ∧ (∀ v ∈ A, v ∉ B) ∧
      w + 2 ≤ A.length ∧ A.length ≤ 2 * (w + 1) + 2 ∧
      ∃ Z : List ℕ, Z.length ≤ w + 1 ∧ IsVertexSep G U A B Z := by
  classical
  set k := w + 1
  obtain ⟨n, T, X, hTD, hwidth⟩ := SimpleGraph.hasTreewidthLe_iff.mp htw
  have hT : T.IsTree := hTD.isTree
  have hSV : ∀ v ∈ S, v ∈ G.vertices := fun v hv => hUV v (hSU v hv)
  -- Pick one witness bag `bagOf v : Fin n` for every vertex `v` of `G.induced`.
  let bagOf : {v // v ∈ G.vertices} → Fin n := fun v => (hTD.exists_mem_of_vertex v).choose
  have hbagOf : ∀ v : {v // v ∈ G.vertices}, v ∈ X (bagOf v) := fun v =>
    (hTD.exists_mem_of_vertex v).choose_spec
  -- Unique path in `T` between any two tree nodes.
  let tpath (u v : Fin n) : T.Walk u v := (hT.existsUnique_path u v).choose
  have htpath_isPath : ∀ u v : Fin n, (tpath u v).IsPath := fun u v =>
    (hT.existsUnique_path u v).choose_spec.1
  have htpath_unique : ∀ {u v : Fin n} (p : T.Walk u v), p.IsPath → p = tpath u v := fun p hp =>
    (hT.existsUnique_path _ _).choose_spec.2 p hp
  have hstep_len : ∀ t v u : Fin n, T.Adj t v →
      (v ∈ (tpath t u).support → (tpath t u).length = (tpath v u).length + 1) ∧
      (v ∉ (tpath t u).support → (tpath v u).length = (tpath t u).length + 1) := by
    intro t v u hadj
    constructor
    · intro hv
      let q := (tpath t u).dropUntil v hv
      have hq_path : q.IsPath := (htpath_isPath t u).dropUntil hv
      have hq_eq : q = tpath v u := htpath_unique q hq_path
      have ht_not_q : t ∉ q.support := by
        have htake := SimpleGraph.Walk.take_spec (tpath t u) hv
        have hnod : (((tpath t u).takeUntil v hv).append q).support.Nodup := by
          change (((tpath t u).takeUntil v hv).append ((tpath t u).dropUntil v hv)).support.Nodup
          rw [htake]; exact (htpath_isPath t u).support_nodup
        have hts : t ∈ ((tpath t u).takeUntil v hv).support :=
          SimpleGraph.Walk.start_mem_support _
        intro htq
        have htv : t ≠ v := hadj.ne
        have hsupp := SimpleGraph.Walk.support_append ((tpath t u).takeUntil v hv) q
        rw [hsupp, List.nodup_append] at hnod
        cases hq_eq' : q with
        | nil =>
          simp only [hq_eq', SimpleGraph.Walk.support_nil, List.mem_singleton] at htq
          exact htv htq
        | @cons _ b _ _ rest =>
          rw [hq_eq'] at hnod htq
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons, List.tail_cons] at hnod htq
          rcases htq with rfl | htr
          · exact htv rfl
          · exact hnod.2.2 t hts t htr rfl
      have hcons_path : (SimpleGraph.Walk.cons hadj q).IsPath :=
        hq_path.cons ht_not_q
      have heq := htpath_unique _ hcons_path
      rw [← heq, SimpleGraph.Walk.length_cons, hq_eq]
    · intro hnv
      have hcons_path : (SimpleGraph.Walk.cons hadj.symm (tpath t u)).IsPath :=
        (htpath_isPath t u).cons hnv
      have heq := htpath_unique _ hcons_path
      rw [← heq, SimpleGraph.Walk.length_cons]
  -- Pick `t : Fin n` minimizing `∑ s ∈ Sf, (tpath t (bagOf s)).length`.
  let Sf : Finset {v // v ∈ G.vertices} :=
    Finset.univ.filter fun v => v.1 ∈ S
  have hSf_card : Sf.card = 3 * k + 3 := by
    rw [← hS_len, ← List.toFinset_card_of_nodup hS_nodup]
    refine Finset.card_bij (fun v _ => v.1)
      (fun v hv => List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun s hs => ⟨⟨s, hSV s (List.mem_toFinset.mp hs)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hs⟩, rfl⟩)
  have hn_pos : 0 < n := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hSf_card]; omega)
    exact Fin.pos (bagOf v)
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  obtain ⟨t, _, ht_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (fun r => ∑ s ∈ Sf, (tpath r (bagOf s)).length) huniv_ne
  -- Centroid property: for every neighbor `v` of `t`, at most half of `Sf` lies on the `v`-side.
  have hhalf : ∀ v : Fin n, T.Adj t v →
      2 * (Sf.filter fun s => v ∈ (tpath t (bagOf s)).support).card ≤ 3 * k + 3 := by
    intro v hadj
    have hle := ht_min v (Finset.mem_univ v)
    set Sin := Sf.filter fun s => v ∈ (tpath t (bagOf s)).support
    set Sout := Sf.filter fun s => ¬ v ∈ (tpath t (bagOf s)).support
    have ht_sum : ∑ s ∈ Sf, (tpath t (bagOf s)).length =
        (∑ s ∈ Sin, (tpath v (bagOf s)).length) + Sin.card +
          ∑ s ∈ Sout, (tpath t (bagOf s)).length := by
      rw [← Finset.sum_filter_add_sum_filter_not Sf (fun s => v ∈ (tpath t (bagOf s)).support)]
      congr 1
      calc ∑ s ∈ Sin, (tpath t (bagOf s)).length
          = ∑ s ∈ Sin, ((tpath v (bagOf s)).length + 1) :=
            Finset.sum_congr rfl fun s hs => (hstep_len t v (bagOf s) hadj).1
              (Finset.mem_filter.mp hs).2
        _ = (∑ s ∈ Sin, (tpath v (bagOf s)).length) + Sin.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hv_sum : ∑ s ∈ Sf, (tpath v (bagOf s)).length =
        (∑ s ∈ Sin, (tpath v (bagOf s)).length) +
          (∑ s ∈ Sout, (tpath t (bagOf s)).length) + Sout.card := by
      have hsp := Finset.sum_filter_add_sum_filter_not Sf
        (fun s => v ∈ (tpath t (bagOf s)).support) (fun s => (tpath v (bagOf s)).length)
      have h2 : ∑ s ∈ Sout, (tpath v (bagOf s)).length =
          (∑ s ∈ Sout, (tpath t (bagOf s)).length) + Sout.card := by
        calc ∑ s ∈ Sout, (tpath v (bagOf s)).length
            = ∑ s ∈ Sout, ((tpath t (bagOf s)).length + 1) :=
              Finset.sum_congr rfl fun s hs => (hstep_len t v (bagOf s) hadj).2
                (Finset.mem_filter.mp hs).2
          _ = (∑ s ∈ Sout, (tpath t (bagOf s)).length) + Sout.card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      change (∑ s ∈ Sin, (tpath v (bagOf s)).length) + ∑ s ∈ Sout, (tpath v (bagOf s)).length =
        ∑ s ∈ Sf, (tpath v (bagOf s)).length at hsp
      omega
    have hcard_sum : Sin.card + Sout.card = 3 * k + 3 := by
      rw [← hSf_card]
      exact Finset.card_filter_add_card_filter_not _
    omega
  -- For any `u ≠ t`, define `firstNbr u : Fin n` = the unique neighbor of `t` on `tpath t u`.
  have hex_firstNbr : ∀ u : Fin n, u ≠ t → ∃ v : Fin n, T.Adj t v ∧ v ∈ (tpath t u).support := by
    intro u hne
    cases hp : tpath t u with
    | nil => exact absurd rfl hne
    | @cons _ v _ hadj rest =>
      exact ⟨v, hadj, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest)⟩
  have hfirstNbr_unique : ∀ u v₁ v₂ : Fin n, T.Adj t v₁ → T.Adj t v₂ →
      v₁ ∈ (tpath t u).support → v₂ ∈ (tpath t u).support → v₁ = v₂ := by
    intro u v₁ v₂ h1 h2 hm1 hm2
    cases hp : tpath t u with
    | nil =>
      rw [hp] at hm1; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hm1
      exact absurd hm1 h1.ne.symm
    | @cons _ w _ hadj rest =>
      have heq_w : ∀ v, T.Adj t v → v ∈ (SimpleGraph.Walk.cons hadj rest).support → v = w := by
        intro v hv hmv
        have hmv' : v ∈ rest.support := by
          rcases List.mem_cons.mp hmv with rfl | hr
          · exact absurd rfl hv.ne
          · exact hr
        have hpath : (SimpleGraph.Walk.cons hadj rest).IsPath := hp ▸ htpath_isPath t u
        have hdrop : (rest.dropUntil v hmv').IsPath := hpath.of_cons.dropUntil hmv'
        have ht_not_drop : t ∉ (rest.dropUntil v hmv').support := fun hmem =>
          (List.nodup_cons.mp hpath.support_nodup).1
            (SimpleGraph.Walk.support_dropUntil_subset_support rest hmv' hmem)
        have hcons_v : (SimpleGraph.Walk.cons hv (rest.dropUntil v hmv')).IsPath :=
          hdrop.cons ht_not_drop
        have huniq : SimpleGraph.Walk.cons hv (rest.dropUntil v hmv') =
            SimpleGraph.Walk.cons hadj rest := (htpath_unique _ hcons_v).trans hp
        have hsup := congrArg SimpleGraph.Walk.support huniq
        simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hsup
        have hhead := congrArg List.head? hsup.2
        have h1' : (rest.dropUntil v hmv').support.head? = some v := by
          cases h : rest.dropUntil v hmv' <;> rfl
        have h2' : rest.support.head? = some w := by cases rest <;> rfl
        rw [h1', h2'] at hhead
        exact Option.some.inj hhead
      rw [hp] at hm1 hm2
      exact (heq_w v₁ h1 hm1).trans (heq_w v₂ h2 hm2).symm
  -- If `u₁, u₂ ≠ t` and `t ∉ (tpath u₁ u₂).support`, then they have the same `firstNbr`!
  have hsame_side : ∀ u₁ u₂ v₁ v₂ : Fin n,
      T.Adj t v₁ → v₁ ∈ (tpath t u₁).support →
      T.Adj t v₂ → v₂ ∈ (tpath t u₂).support →
      t ∉ (tpath u₁ u₂).support → v₁ = v₂ := by
    intro u₁ u₂ v₁ v₂ h1 hm1 h2 hm2 hnt
    by_contra hne
    have hdisj_supp : ∀ w, w ∈ (tpath t u₁).support → w ∈ (tpath t u₂).support → w = t := by
      intro w hw1 hw2
      by_contra hwt
      let p1 := (tpath t u₁).takeUntil w hw1
      let p2 := (tpath t u₂).takeUntil w hw2
      have hp1 : p1 = tpath t w := htpath_unique p1 ((htpath_isPath t u₁).takeUntil hw1)
      have hp2 : p2 = tpath t w := htpath_unique p2 ((htpath_isPath t u₂).takeUntil hw2)
      have hv_of_take : ∀ {u v : Fin n} (p : T.Walk t u), p = tpath t u →
          T.Adj t v → v ∈ p.support → ∀ hw : w ∈ p.support, v ∈ (p.takeUntil w hw).support := by
        intro u v p hp hadj hm hw
        cases p with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
          exact absurd hw hwt
        | @cons _ b _ hab rest =>
          have hvb : v = b :=
            hfirstNbr_unique u v b hadj hab (hp ▸ hm)
              (hp ▸ List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
          subst hvb
          have htw' : t ≠ w := fun h => hwt h.symm
          simp only [SimpleGraph.Walk.takeUntil, htw', ↓reduceDIte]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
      have hv1w : v₁ ∈ (tpath t w).support := hp1 ▸ hv_of_take (tpath t u₁) rfl h1 hm1 hw1
      have hv2w : v₂ ∈ (tpath t w).support := hp2 ▸ hv_of_take (tpath t u₂) rfl h2 hm2 hw2
      exact hne (hfirstNbr_unique w v₁ v₂ h1 h2 hv1w hv2w)
    let p_cat := (tpath t u₁).reverse.append (tpath t u₂)
    have hp_cat_path : p_cat.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hsupp := SimpleGraph.Walk.support_append (tpath t u₁).reverse (tpath t u₂)
      rw [hsupp, List.nodup_append]
      have hnod1 : ((tpath t u₁).reverse.support).Nodup := by
        rw [SimpleGraph.Walk.support_reverse, List.nodup_reverse]
        exact (htpath_isPath t u₁).support_nodup
      have hnod2_full := (htpath_isPath t u₂).support_nodup
      have hsup2 : (tpath t u₂).support = t :: (tpath t u₂).support.tail := by
        cases tpath t u₂ <;> rfl
      rw [hsup2, List.nodup_cons] at hnod2_full
      refine ⟨hnod1, hnod2_full.2, fun x hx1 y hy2 heq => ?_⟩
      subst heq
      have hx1' : x ∈ (tpath t u₁).support := by
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx1
      have hy2' : x ∈ (tpath t u₂).support := by
        rw [hsup2]; exact List.mem_cons_of_mem _ hy2
      have hxt : x = t := hdisj_supp x hx1' hy2'
      subst hxt
      exact hnod2_full.1 hy2
    have heq := htpath_unique p_cat hp_cat_path
    have ht_in : t ∈ p_cat.support := by
      rw [SimpleGraph.Walk.support_append]
      exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support (tpath t u₁).reverse)
    exact hnt (heq ▸ ht_in)
  -- Block labels: `Sum {v // v ∈ G.vertices} (Fin n)`
  -- `Sum.inl v` for singletons `v ∈ Sf ∩ X t`, `Sum.inr nbr` for components of `Sf \ X t`.
  let blockOf (s : {v // v ∈ G.vertices}) : Sum {v // v ∈ G.vertices} (Fin n) :=
    if h : s ∈ X t then Sum.inl s
    else
      have hne : bagOf s ≠ t := fun heq => h (heq ▸ hbagOf s)
      Sum.inr (hex_firstNbr (bagOf s) hne).choose
  let blocks : Finset (Sum {v // v ∈ G.vertices} (Fin n)) := Sf.image blockOf
  let bWeight (b : Sum {v // v ∈ G.vertices} (Fin n)) : ℕ :=
    (Sf.filter fun s => blockOf s = b).card
  have hsum_w : ∑ b ∈ blocks, bWeight b = 3 * k + 3 := by
    rw [← hSf_card]
    have := Finset.card_eq_sum_card_fiberwise (f := blockOf) (s := Sf) (t := blocks)
      (fun s hs => Finset.mem_image_of_mem blockOf hs)
    exact this.symm
  have hmax_w : ∀ b ∈ blocks, bWeight b ≤ 2 * k + 2 := by
    intro b _
    cases b with
    | inl v =>
      have hsub : (Sf.filter fun s => blockOf s = Sum.inl v) ⊆ {v} := by
        intro s hs
        have hbl := (Finset.mem_filter.mp hs).2
        by_cases hsX : s ∈ X t
        · simp only [blockOf, hsX, ↓reduceDIte] at hbl
          exact Finset.mem_singleton.mpr (Sum.inl.inj hbl)
        · simp only [blockOf, hsX, ↓reduceDIte] at hbl
          cases hbl
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle
      dsimp only [bWeight]
      omega
    | inr nbr =>
      by_cases hadj : T.Adj t nbr
      · have hsub : (Sf.filter fun s => blockOf s = Sum.inr nbr) ⊆
            Sf.filter fun s => nbr ∈ (tpath t (bagOf s)).support := by
          intro s hs
          obtain ⟨hsSf, hbl⟩ := Finset.mem_filter.mp hs
          by_cases hsX : s ∈ X t
          · simp only [blockOf, hsX, ↓reduceDIte] at hbl; cases hbl
          · simp only [blockOf, hsX, ↓reduceDIte] at hbl
            have hne : bagOf s ≠ t := fun heq => hsX (heq ▸ hbagOf s)
            have hspec := (hex_firstNbr (bagOf s) hne).choose_spec
            have heq := Sum.inr.inj hbl
            exact Finset.mem_filter.mpr ⟨hsSf, heq ▸ hspec.2⟩
        have hle1 := Finset.card_le_card hsub
        have hle2 := hhalf nbr hadj
        dsimp only [bWeight]
        omega
      · have hemp : (Sf.filter fun s => blockOf s = Sum.inr nbr) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro s _ hbl
          by_cases hsX : s ∈ X t
          · simp only [blockOf, hsX, ↓reduceDIte] at hbl; cases hbl
          · simp only [blockOf, hsX, ↓reduceDIte] at hbl
            have hne : bagOf s ≠ t := fun heq => hsX (heq ▸ hbagOf s)
            have hspec := (hex_firstNbr (bagOf s) hne).choose_spec
            exact hadj ((Sum.inr.inj hbl) ▸ hspec.1)
        simp [bWeight, hemp]
  obtain ⟨J, hJ_sub, hJ_lo, hJ_hi⟩ :=
    exists_subset_sum_in_range blocks bWeight hsum_w hmax_w
  let A := S.filter fun v => ∃ hv : v ∈ G.vertices, blockOf ⟨v, hv⟩ ∈ J
  let B := S.filter fun v => ¬ ∃ hv : v ∈ G.vertices, blockOf ⟨v, hv⟩ ∈ J
  have hA_card : A.length = ∑ b ∈ J, bWeight b := by
    rw [← List.toFinset_card_of_nodup (hS_nodup.filter _)]
    have hbij : A.toFinset.card = (Sf.filter fun s => blockOf s ∈ J).card := by
      refine Finset.card_bij
        (fun v hv => ⟨v, hSV v (List.mem_filter.mp (List.mem_toFinset.mp hv)).1⟩)
        ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
      · intro v hv
        have hm := List.mem_filter.mp (List.mem_toFinset.mp hv)
        have hJ' : ∃ hv' : v ∈ G.vertices, blockOf ⟨v, hv'⟩ ∈ J := of_decide_eq_true hm.2
        obtain ⟨_, hmemJ⟩ := hJ'
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, hmemJ⟩
      · intro s hs
        obtain ⟨hsSf, hmemJ⟩ := Finset.mem_filter.mp hs
        refine ⟨s.1, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hsSf).2, decide_eq_true ⟨s.2, hmemJ⟩⟩), Subtype.ext rfl⟩
    rw [hbij]
    exact Finset.card_eq_sum_card_fiberwise (f := blockOf) (s := Sf.filter fun s => blockOf s ∈ J)
      (t := J) (fun s hs => (Finset.mem_filter.mp hs).2) |>.trans
      (Finset.sum_congr rfl fun b hb => by
        congr 1; ext s; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hs, _⟩, heq⟩ => ⟨hs, heq⟩, fun ⟨hs, heq⟩ => ⟨⟨hs, heq ▸ hb⟩, heq⟩⟩)
  -- Separator `Z` = `{u ∈ U | ⟨u, hUV u hu⟩ ∈ X t}`!
  let Z := (dedupNat U).filter fun u => ∃ hu : u ∈ G.vertices, ⟨u, hu⟩ ∈ X t
  have hZ_len : Z.length ≤ k := by
    rw [← List.toFinset_card_of_nodup ((nodup_dedupNat U).filter _)]
    have hXfin := (hwidth t).1
    have hXncard := (hwidth t).2
    have hXcard : hXfin.toFinset.card ≤ k := by rwa [← Set.ncard_eq_toFinset_card _ hXfin]
    refine (Finset.card_le_card_of_injOn
      (fun u => if hu : u ∈ G.vertices then ⟨u, hu⟩ else ⟨S.getD 0 0, hSV _ (by
        rw [list_getD_eq_getElem _ _ _ (by omega)]; exact List.getElem_mem (by omega))⟩)
      ?_ ?_).trans hXcard
    · intro u hu
      have hm := List.mem_filter.mp (List.mem_toFinset.mp hu)
      have hex : ∃ hu' : u ∈ G.vertices, ⟨u, hu'⟩ ∈ X t := of_decide_eq_true hm.2
      obtain ⟨hu', hXmem⟩ := hex
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, hu', ↓reduceDIte]
      exact hXmem
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := hUV u₁ (mem_dedupNat.mp (List.mem_filter.mp (List.mem_toFinset.mp hu₁)).1)
      have h2 := hUV u₂ (mem_dedupNat.mp (List.mem_filter.mp (List.mem_toFinset.mp hu₂)).1)
      simp only [h1, h2, ↓reduceDIte] at heq
      exact congrArg Subtype.val heq
  refine ⟨A, B, hS_nodup.filter _, hS_nodup.filter _, ?_, ?_, by omega, by omega, Z, hZ_len, ?_, ?_⟩
  · intro v
    simp only [A, B, List.mem_filter, decide_eq_true_eq]
    tauto
  · intro v hvA hvB
    have h1 : ∃ hv : v ∈ G.vertices, blockOf ⟨v, hv⟩ ∈ J :=
      of_decide_eq_true (List.mem_filter.mp hvA).2
    have h2 : ¬ ∃ hv : v ∈ G.vertices, blockOf ⟨v, hv⟩ ∈ J :=
      of_decide_eq_true (List.mem_filter.mp hvB).2
    exact h2 h1
  · intro z hz
    exact mem_dedupNat.mp (List.mem_filter.mp hz).1
  · intro u v huA hvB p hpU
    by_contra hnoZ
    push Not at hnoZ
    have hnotXt : ∀ w ∈ p.support, ∀ hw : w ∈ G.vertices, ⟨w, hw⟩ ∉ X t := by
      intro w hw hwG hXt
      exact hnoZ w hw (List.mem_filter.mpr
        ⟨mem_dedupNat.mpr (hpU w hw), decide_eq_true ⟨hwG, hXt⟩⟩)
    -- `blockOf` is constant along `p`!
    have hwalk_const : ∀ {a b : ℕ} (q : G.toSimpleGraph.Walk a b),
        (∀ w ∈ q.support, w ∈ U) → (∀ w ∈ q.support, ∀ hw : w ∈ G.vertices, ⟨w, hw⟩ ∉ X t) →
        ∀ (ha : a ∈ G.vertices) (hb : b ∈ G.vertices),
          blockOf ⟨a, ha⟩ = blockOf ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro _ _ ha hb; rfl
      | @cons x y z hadj rest ih =>
        intro hqU hqXt hxG hzG
        have hyG : y ∈ G.vertices := hUV y (hqU y (List.mem_cons_of_mem _
          (SimpleGraph.Walk.start_mem_support rest)))
        have hx_nt := hqXt x (SimpleGraph.Walk.start_mem_support _) hxG
        have hy_nt := hqXt y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest)) hyG
        have hstep : blockOf ⟨x, hxG⟩ = blockOf ⟨y, hyG⟩ := by
          obtain ⟨m, hxm, hym⟩ := hTD.exists_bag_of_adj
            ((Graph.induced_adj (G := G) (u := ⟨x, hxG⟩) (v := ⟨y, hyG⟩)).mpr hadj)
          have hmt : m ≠ t := fun h => hx_nt (h ▸ hxm)
          have hxm_nt : t ∉ (tpath (bagOf ⟨x, hxG⟩) m).support := fun ht_in =>
            hx_nt ((SimpleGraph.IsTree.preconnected_induce_iff_forall_isPath_subset hT).mp
              (hTD.preconnected_fiber ⟨x, hxG⟩) (hbagOf ⟨x, hxG⟩) hxm
              (htpath_isPath _ _) ht_in)
          have hym_nt : t ∉ (tpath (bagOf ⟨y, hyG⟩) m).support := fun ht_in =>
            hy_nt ((SimpleGraph.IsTree.preconnected_induce_iff_forall_isPath_subset hT).mp
              (hTD.preconnected_fiber ⟨y, hyG⟩) (hbagOf ⟨y, hyG⟩) hym
              (htpath_isPath _ _) ht_in)
          obtain ⟨vm, hvm_adj, hvm_mem⟩ := hex_firstNbr m hmt
          have hne_x : bagOf ⟨x, hxG⟩ ≠ t := fun h => hx_nt (h ▸ hbagOf ⟨x, hxG⟩)
          have hne_y : bagOf ⟨y, hyG⟩ ≠ t := fun h => hy_nt (h ▸ hbagOf ⟨y, hyG⟩)
          have hsp_x := (hex_firstNbr (bagOf ⟨x, hxG⟩) hne_x).choose_spec
          have hsp_y := (hex_firstNbr (bagOf ⟨y, hyG⟩) hne_y).choose_spec
          have h1 := hsame_side (bagOf ⟨x, hxG⟩) m _ vm hsp_x.1 hsp_x.2 hvm_adj hvm_mem hxm_nt
          have h2 := hsame_side (bagOf ⟨y, hyG⟩) m _ vm hsp_y.1 hsp_y.2 hvm_adj hvm_mem hym_nt
          simp only [blockOf, hx_nt, hy_nt, ↓reduceDIte]
          exact congrArg Sum.inr (h1.trans h2.symm)
        exact hstep.trans (ih (fun w hw => hqU w (List.mem_cons_of_mem _ hw))
          (fun w hw => hqXt w (List.mem_cons_of_mem _ hw)) hyG hzG)
    have huG := hUV u (hpU u (SimpleGraph.Walk.start_mem_support p))
    have hvG := hUV v (hpU v (SimpleGraph.Walk.end_mem_support p))
    have hbl_eq := hwalk_const p hpU hnotXt huG hvG
    have huJ : ∃ hu : u ∈ G.vertices, blockOf ⟨u, hu⟩ ∈ J :=
      of_decide_eq_true (List.mem_filter.mp huA).2
    have hvNotJ : ¬ ∃ hv : v ∈ G.vertices, blockOf ⟨v, hv⟩ ∈ J :=
      of_decide_eq_true (List.mem_filter.mp hvB).2
    obtain ⟨_, hmemJ⟩ := huJ
    exact hvNotJ ⟨hvG, hbl_eq ▸ hmemJ⟩

end

end Papers.arxiv_1708_03853
