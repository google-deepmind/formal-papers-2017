module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Ganardi, Markus Lohrey, "A universal
   tree balancing theorem", arXiv:1704.08705, https://arxiv.org/abs/1704.08705. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08705.ECUnfold
import Mathlib.Tactic.Linarith

/-!
# Depth-First Order, Subtree Isomorphism, and Canonical Minimal DAG

Develops the combinatorial theory of depth-first order (`DfsLt`), DFS-rank characterization of
subtree isomorphism (`SubtreeIso`, `subtreeIso_iff_dfsRank`), and the canonical minimal dag
`KOrderedTree.minDag` (`minDag_acyclic`, `minDag_follow_iff`, `minDag_dagDepth_le`,
`minDag_unfold_iso`, `minDag_minimal`) for `arXiv:1704.08705` (Section 3.1, Lemma 3.5).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure

/-! ### Depth-first strict linear order on arbitrary `k`-ordered trees -/

namespace KOrderedTree

variable {k n : ℕ} {A : Type*}

private theorem properAnc_iff_anc_ne (T : KOrderedTree k A n) {u v : Fin n} :
    T.ProperAnc u v ↔ T.Anc u v ∧ u ≠ v :=
  ⟨fun h => ⟨Relation.TransGen.to_reflTransGen h, fun heq => T.acyclic u (heq ▸ h)⟩,
   fun ⟨ha, hne⟩ => (Relation.reflTransGen_iff_eq_or_transGen.mp ha).resolve_left hne.symm⟩

private theorem anc_of_edge_anc (T : KOrderedTree k A n) {p c v : Fin n}
    (he : T.Edge p c) (hcv : T.Anc c v) : T.ProperAnc p v :=
  Relation.TransGen.head' he hcv

private theorem edge_anc_disjoint (T : KOrderedTree k A n) {p c₁ c₂ v : Fin n}
    {i j : Fin k} (hij : i ≠ j) (h1 : T.succ p i = some c₁) (h2 : T.succ p j = some c₂)
    (ha1 : T.Anc c₁ v) (ha2 : T.Anc c₂ v) : False := by
  have hc_ne : c₁ ≠ c₂ := fun h => hij (T.edge_disjoint p i j c₁ h1 (h ▸ h2))
  rcases T.anc_total_of_anc ha1 ha2 with h12 | h21
  · have hp12 : T.ProperAnc c₁ c₂ := (T.properAnc_iff_anc_ne).mpr ⟨h12, hc_ne⟩
    cases hp12 with
    | single he =>
        have hc2_ne : c₂ ≠ T.root := fun h => T.root_no_parent p j (h ▸ h2)
        obtain ⟨_, _, huniq⟩ := T.unique_parent c₂ hc2_ne
        have hc1p : c₁ = p := (huniq c₁ he).trans (huniq p ⟨j, h2⟩).symm
        subst hc1p
        exact T.acyclic c₁ (Relation.TransGen.single ⟨i, h1⟩)
    | tail h1x hxc2 =>
        rename_i x
        have hc2_ne : c₂ ≠ T.root := fun h => T.root_no_parent p j (h ▸ h2)
        obtain ⟨_, _, huniq⟩ := T.unique_parent c₂ hc2_ne
        have : x = p := (huniq x hxc2).trans (huniq p ⟨j, h2⟩).symm
        exact T.acyclic p (Relation.TransGen.head ⟨i, h1⟩ (this ▸ h1x))
  · have hp21 : T.ProperAnc c₂ c₁ := (T.properAnc_iff_anc_ne).mpr ⟨h21, hc_ne.symm⟩
    cases hp21 with
    | single he =>
        have hc1_ne : c₁ ≠ T.root := fun h => T.root_no_parent p i (h ▸ h1)
        obtain ⟨_, _, huniq⟩ := T.unique_parent c₁ hc1_ne
        have hc2p : c₂ = p := (huniq c₂ he).trans (huniq p ⟨i, h1⟩).symm
        subst hc2p
        exact T.acyclic c₂ (Relation.TransGen.single ⟨j, h2⟩)
    | tail h2x hxc1 =>
        rename_i x
        have hc1_ne : c₁ ≠ T.root := fun h => T.root_no_parent p i (h ▸ h1)
        obtain ⟨_, _, huniq⟩ := T.unique_parent c₁ hc1_ne
        have : x = p := (huniq x hxc1).trans (huniq p ⟨i, h1⟩).symm
        exact T.acyclic p (Relation.TransGen.head ⟨j, h2⟩ (this ▸ h2x))

private theorem exists_first_edge_of_properAnc (T : KOrderedTree k A n) {a b : Fin n}
    (h : T.ProperAnc a b) : ∃ c, T.Edge a c ∧ T.Anc c b := by
  induction h with
  | single he => exact ⟨_, he, Relation.ReflTransGen.refl⟩
  | tail _ hst ih => obtain ⟨c, hac, hcb⟩ := ih; exact ⟨c, hac, Relation.ReflTransGen.tail hcb hst⟩

theorem dfsLt_irrefl (T : KOrderedTree k A n) (v : Fin n) : ¬ T.DfsLt v v := by
  rintro (hp | ⟨p, i, j, c₁, c₂, hij, h1, h2, ha1, ha2⟩)
  · exact T.acyclic v hp
  · exact T.edge_anc_disjoint (ne_of_lt hij) h1 h2 ha1 ha2

theorem dfsLt_trans (T : KOrderedTree k A n) {u v w : Fin n}
    (h1 : T.DfsLt u v) (h2 : T.DfsLt v w) : T.DfsLt u w := by
  rcases h1 with huv | ⟨p, i, j, c₁, c₂, hij, hpi, hpj, hc1u, hc2v⟩
  · rcases h2 with hvw | ⟨q, i, j, c₁, c₂, hij, hqi, hqj, hc1v, hc2w⟩
    · exact Or.inl (Relation.TransGen.trans huv hvw)
    · have hqu : T.Anc q u ∨ T.Anc u q :=
        T.anc_total_of_anc (T.anc_trans (Relation.ReflTransGen.single ⟨i, hqi⟩) hc1v)
          (Relation.TransGen.to_reflTransGen huv)
      rcases hqu with hqu | huq
      · have hcu : T.Anc c₁ u ∨ T.Anc u c₁ :=
          T.anc_total_of_anc hc1v (Relation.TransGen.to_reflTransGen huv)
        rcases hcu with hc1u | huc1
        · exact Or.inr ⟨q, i, j, c₁, c₂, hij, hqi, hqj, hc1u, hc2w⟩
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp huc1 with rfl | hpuc1
          · exact Or.inr ⟨q, i, j, c₁, c₂, hij, hqi, hqj, T.anc_refl _, hc2w⟩
          · -- `q ⪯ u ≺ c₁` and `Edge q c₁` implies `u = q`
            cases hpuc1 with
            | single he =>
                have hc1_ne : c₁ ≠ T.root := fun h => T.root_no_parent q i (h ▸ hqi)
                obtain ⟨_, _, huniq⟩ := T.unique_parent c₁ hc1_ne
                have huq' : u = q := (huniq u he).trans (huniq q ⟨i, hqi⟩).symm
                subst huq'
                exact Or.inl (T.anc_of_edge_anc ⟨j, hqj⟩ hc2w)
            | tail hux hxc1 =>
                rename_i x
                have hc1_ne : c₁ ≠ T.root := fun h => T.root_no_parent q i (h ▸ hqi)
                obtain ⟨_, _, huniq⟩ := T.unique_parent c₁ hc1_ne
                have hxq : x = q := (huniq x hxc1).trans (huniq q ⟨i, hqi⟩).symm
                subst hxq
                have hux' : u = x := T.anc_antisymm (Relation.TransGen.to_reflTransGen hux) hqu
                subst hux'
                exact Or.inl (T.anc_of_edge_anc ⟨j, hqj⟩ hc2w)
      · rcases Relation.reflTransGen_iff_eq_or_transGen.mp huq with rfl | hpuq
        · exact Or.inl (T.anc_of_edge_anc ⟨j, hqj⟩ hc2w)
        · exact Or.inl (Relation.TransGen.trans hpuq (T.anc_of_edge_anc ⟨j, hqj⟩ hc2w))
  · rcases h2 with hvw | ⟨q, i', j', d₁, d₂, hij', hqi, hqj, hd1v, hd2w⟩
    · exact Or.inr ⟨p, i, j, c₁, c₂, hij, hpi, hpj, hc1u,
        T.anc_trans hc2v (Relation.TransGen.to_reflTransGen hvw)⟩
    · have hpq := T.anc_total_of_anc (T.anc_trans (Relation.ReflTransGen.single ⟨j, hpj⟩) hc2v)
        (T.anc_trans (Relation.ReflTransGen.single ⟨i', hqi⟩) hd1v)
      rcases hpq with hpq | hqp
      · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hpq with rfl | hppq
        · have hc2d1 : c₂ = d₁ := by
            by_contra hne
            exact T.edge_anc_disjoint
              (fun h => hne (Option.some.inj (hpj.symm.trans (by rw [h]; exact hqi))))
              hpj hqi hc2v hd1v
          have hji' : j = i' := T.edge_disjoint q j i' c₂ hpj (hc2d1 ▸ hqi)
          exact Or.inr ⟨q, i, j', c₁, d₂, lt_trans hij (hji' ▸ hij'), hpi, hqj, hc1u, hd2w⟩
        · -- `p ≺ q`, and both `c₂` and `q` are ancestors of `v`
          have hc2q : T.Anc c₂ q := by
            rcases T.anc_total_of_anc hc2v (T.anc_trans (Relation.ReflTransGen.single ⟨i',
              hqi⟩) hd1v)
              with h | h
            · exact h
            · obtain ⟨c', hpc', hc'q⟩ := T.exists_first_edge_of_properAnc hppq
              obtain ⟨k', hk'⟩ := hpc'
              have : c' = c₂ := by
                by_contra hne
                exact T.edge_anc_disjoint
                  (fun h0 => hne (Option.some.inj (hk'.symm.trans (by rw [h0]; exact hpj))))
                  hk' hpj (T.anc_trans hc'q (T.anc_trans (Relation.ReflTransGen.single ⟨i',
                    hqi⟩) hd1v)) hc2v
              subst this; exact hc'q
          exact Or.inr ⟨p, i, j, c₁, c₂, hij, hpi, hpj, hc1u,
            T.anc_trans hc2q (T.anc_trans (Relation.ReflTransGen.single ⟨j', hqj⟩) hd2w)⟩
      · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hqp with rfl | hpqp
        · have hc2d1 : c₂ = d₁ := by
            by_contra hne'
            exact T.edge_anc_disjoint
              (fun h => hne' (Option.some.inj (hpj.symm.trans (by rw [h]; exact hqi))))
              hpj hqi hc2v hd1v
          have hji' : j = i' := T.edge_disjoint p j i' c₂ hpj (hc2d1 ▸ hqi)
          exact Or.inr ⟨p, i, j', c₁, d₂, lt_trans hij (hji' ▸ hij'), hpi, hqj, hc1u, hd2w⟩
        · have hd1p : T.Anc d₁ p := by
            obtain ⟨d', hqd', hd'p⟩ := T.exists_first_edge_of_properAnc hpqp
            obtain ⟨k', hk'⟩ := hqd'
            have : d' = d₁ := by
              by_contra hne'
              exact T.edge_anc_disjoint
                (fun h0 => hne' (Option.some.inj (hk'.symm.trans (by rw [h0]; exact hqi))))
                hk' hqi (T.anc_trans hd'p (T.anc_trans (Relation.ReflTransGen.single ⟨j,
                  hpj⟩) hc2v)) hd1v
            subst this; exact hd'p
          exact Or.inr ⟨q, i', j', d₁, d₂, hij', hqi, hqj,
            T.anc_trans hd1p (T.anc_trans (Relation.ReflTransGen.single ⟨i, hpi⟩) hc1u), hd2w⟩

theorem dfsLt_trichotomy (T : KOrderedTree k A n) (u v : Fin n) :
    T.DfsLt u v ∨ u = v ∨ T.DfsLt v u := by
  classical
  by_cases huv : u = v
  · exact Or.inr (Or.inl huv)
  · by_cases ha1 : T.Anc u v
    · exact Or.inl (Or.inl ((T.properAnc_iff_anc_ne).mpr ⟨ha1, huv⟩))
    · by_cases ha2 : T.Anc v u
      · exact Or.inr (Or.inr (Or.inl ((T.properAnc_iff_anc_ne).mpr ⟨ha2, Ne.symm huv⟩)))
      · let S_ca := Finset.univ.filter fun w : Fin n => T.Anc w u ∧ T.Anc w v
        have hne : S_ca.Nonempty := ⟨T.root, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, T.root_anc u, T.root_anc v⟩⟩
        let depthScore : Fin n → ℕ := fun w => (Finset.univ.filter fun x => T.Anc x w).card
        obtain ⟨w, hw_mem, hw_max⟩ := S_ca.exists_max_image depthScore hne
        obtain ⟨hwu, hwv⟩ := (Finset.mem_filter.mp hw_mem).2
        have hwu_p : T.ProperAnc w u :=
          (T.properAnc_iff_anc_ne).mpr ⟨hwu, fun h => ha1 (h ▸ hwv)⟩
        have hwv_p : T.ProperAnc w v :=
          (T.properAnc_iff_anc_ne).mpr ⟨hwv, fun h => ha2 (h ▸ hwu)⟩
        obtain ⟨c₁, ⟨i, hi⟩, hc1u⟩ := T.exists_first_edge_of_properAnc hwu_p
        obtain ⟨c₂, ⟨j, hj⟩, hc2v⟩ := T.exists_first_edge_of_properAnc hwv_p
        have hij_ne : i ≠ j := by
          intro heq; subst heq
          have hc_eq : c₁ = c₂ := Option.some.inj (hi.symm.trans hj); subst hc_eq
          have hle := hw_max c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1u, hc2v⟩)
          have hlt : depthScore w < depthScore c₁ := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun heq => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact T.anc_trans hx (Relation.ReflTransGen.single ⟨i, hi⟩)
            · have hc1_mem : c₁ ∈ Finset.univ.filter fun x => T.Anc x c₁ := by simp [T.anc_refl]
              rw [← heq] at hc1_mem
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1_mem
              exact T.acyclic w (Relation.TransGen.head' ⟨i, hi⟩ hc1_mem)
          omega
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨w, i, j, c₁, c₂, hlt, hi, hj, hc1u, hc2v⟩)
        · exact absurd heq hij_ne
        · exact Or.inr (Or.inr (Or.inr ⟨w, j, i, c₂, c₁, hgt, hj, hi, hc2v, hc1u⟩))

/-! ### Subtree isomorphism and DFS-rank characterization -/

/-- Two nodes `u, v` of a `k`-ordered tree `T` have isomorphic subtrees (`SubtreeIso u v`) iff the
same address strings are valid from `u` and `v` and reach identically labelled nodes. -/
@[expose] def SubtreeIso (T : KOrderedTree k A n) (u v : Fin n) : Prop :=
  ∀ ρ : List (Fin k),
    ((T.follow u ρ).isSome ↔ (T.follow v ρ).isSome) ∧
    (∀ w₁ w₂, T.follow u ρ = some w₁ → T.follow v ρ = some w₂ →
      ∀ a : A, T.label w₁ a ↔ T.label w₂ a)

theorem subtreeIso_refl (T : KOrderedTree k A n) (u : Fin n) : T.SubtreeIso u u :=
  fun _ => ⟨Iff.rfl, fun _ _ h1 h2 _ => by rw [Option.some.inj (h1.symm.trans h2)]⟩

theorem subtreeIso_symm (T : KOrderedTree k A n) {u v : Fin n} (h : T.SubtreeIso u v) :
    T.SubtreeIso v u :=
  fun ρ => ⟨(h ρ).1.symm, fun w₁ w₂ h1 h2 a => ((h ρ).2 w₂ w₁ h2 h1 a).symm⟩

theorem subtreeIso_trans (T : KOrderedTree k A n) {u v w : Fin n}
    (h1 : T.SubtreeIso u v) (h2 : T.SubtreeIso v w) : T.SubtreeIso u w := by
  intro ρ
  refine ⟨(h1 ρ).1.trans (h2 ρ).1, fun w₁ w₃ h1' h3' a => ?_⟩
  obtain ⟨w₂, h2'⟩ :=
    Option.isSome_iff_exists.mp ((h1 ρ).1.mp (Option.isSome_iff_exists.mpr ⟨w₁, h1'⟩))
  exact ((h1 ρ).2 w₁ w₂ h1' h2' a).trans ((h2 ρ).2 w₂ w₃ h2' h3' a)

theorem subtreeIso_label (T : KOrderedTree k A n) {u v : Fin n} (h : T.SubtreeIso u v) (a : A) :
    T.label u a ↔ T.label v a :=
  (h []).2 u v rfl rfl a

theorem subtreeIso_succ (T : KOrderedTree k A n) {u v c₁ : Fin n} {i : Fin k}
    (h : T.SubtreeIso u v) (hc1 : T.succ u i = some c₁) :
    ∃ c₂, T.succ v i = some c₂ ∧ T.SubtreeIso c₁ c₂ := by
  have h1 : (T.follow u [i]).isSome := by simp [KOrderedGraph.follow_cons, hc1]
  have h2 := (h [i]).1.mp h1
  obtain ⟨c₂, hc2'⟩ := Option.isSome_iff_exists.mp h2
  have hc2 : T.succ v i = some c₂ := by
    simp only [KOrderedGraph.follow_cons, KOrderedGraph.follow_nil] at hc2'
    cases hs : T.succ v i with
    | none => simp [hs] at hc2'
    | some x => simp only [hs, Option.some.injEq] at hc2'; subst hc2'; rfl
  refine ⟨c₂, hc2, fun ρ => ?_⟩
  have hcons := h (i :: ρ)
  simp only [KOrderedGraph.follow_cons, hc1, hc2] at hcons
  exact hcons

/-- Unique address path from `u` to any descendant `w` (`T.Anc u w`). -/
theorem exists_unique_follow_of_anc (T : KOrderedTree k A n) {u w : Fin n} (h : T.Anc u w) :
    ∃! ρ : List (Fin k), T.follow u ρ = some w := by
  have hex : ∃ ρ : List (Fin k), T.follow u ρ = some w := by
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hst ih =>
        obtain ⟨ρ, hρ⟩ := ih
        obtain ⟨i, hi⟩ := hst
        exact ⟨ρ ++ [i], by
          rw [KOrderedGraph.follow_append, hρ]; simp [KOrderedGraph.follow_cons, hi]⟩
  obtain ⟨ρ, hρ⟩ := hex
  clear h
  refine ⟨ρ, hρ, fun ρ' hρ' => ?_⟩
  -- Induction on `ρ'` from the right using unique parent and disjoint edges
  induction ρ' using List.reverseRecOn generalizing ρ w with
  | nil =>
      simp only [KOrderedGraph.follow_nil, Option.some.injEq] at hρ'
      subst hρ'
      cases ρ with
      | nil => rfl
      | cons i rest =>
          simp only [KOrderedGraph.follow_cons] at hρ
          cases hs : T.succ u i with
          | none => simp [hs] at hρ
          | some c =>
              rw [hs] at hρ
              have hcu : T.Anc c u := by
                clear hs
                induction rest generalizing c with
                | nil => simp only [KOrderedGraph.follow_nil,
                  Option.some.injEq] at hρ; subst hρ; exact T.anc_refl _
                | cons j r ih =>
                    simp only [KOrderedGraph.follow_cons] at hρ
                    cases hs2 : T.succ c j with
                    | none => simp [hs2] at hρ
                    | some c2 =>
                        exact T.anc_trans (Relation.ReflTransGen.single ⟨j, hs2⟩)
                          (ih c2 (by rw [hs2] at hρ; exact hρ))
              exact absurd (Relation.TransGen.head' ⟨i, hs⟩ hcu) (T.acyclic u)
  | append_singleton pre' d' ih =>
      rw [KOrderedGraph.follow_append] at hρ'
      cases h1 : T.follow u pre' with
      | none => simp [h1] at hρ'
      | some p' =>
          rw [h1, Option.bind_some] at hρ'
          have hpd' : T.succ p' d' = some w := by
            simp only [KOrderedGraph.follow_cons, KOrderedGraph.follow_nil] at hρ'
            cases hs : T.succ p' d' with
            | none => simp [hs] at hρ'
            | some x => simp only [hs, Option.some.injEq] at hρ'; subst hρ'; rfl
          have hw_ne : w ≠ T.root := fun h0 => T.root_no_parent p' d' (h0 ▸ hpd')
          cases ρ using List.reverseRecOn with
          | nil =>
              simp only [KOrderedGraph.follow_nil, Option.some.injEq] at hρ
              subst hρ
              have hup' : T.Anc u p' := by
                clear hρ' hpd' hw_ne ih
                induction pre' generalizing u with
                | nil => simp only [KOrderedGraph.follow_nil,
                  Option.some.injEq] at h1; subst h1; exact T.anc_refl _
                | cons j r ih2 =>
                    simp only [KOrderedGraph.follow_cons] at h1
                    cases hs2 : T.succ u j with
                    | none => simp [hs2] at h1
                    | some c2 =>
                        exact T.anc_trans (Relation.ReflTransGen.single ⟨j, hs2⟩)
                          (ih2 (by rw [hs2] at h1; exact h1))
              exact absurd (Relation.TransGen.tail' hup' ⟨d', hpd'⟩) (T.acyclic u)
          | append_singleton pre d =>
              rw [KOrderedGraph.follow_append] at hρ
              cases h2 : T.follow u pre with
              | none => simp [h2] at hρ
              | some p =>
                  rw [h2, Option.bind_some] at hρ
                  have hpd : T.succ p d = some w := by
                    simp only [KOrderedGraph.follow_cons, KOrderedGraph.follow_nil] at hρ
                    cases hs : T.succ p d with
                    | none => simp [hs] at hρ
                    | some x => simp only [hs, Option.some.injEq] at hρ; subst hρ; rfl
                  obtain ⟨_, _, huniq⟩ := T.unique_parent w hw_ne
                  have hpp : p' = p := (huniq p' ⟨d', hpd'⟩).trans (huniq p ⟨d, hpd⟩).symm
                  subst hpp
                  have hdd : d' = d := T.edge_disjoint p' d' d w hpd' hpd
                  subst hdd
                  have hpre_eq := ih pre h2 h1
                  rw [hpre_eq]

/-- DFS rank of `w` inside the subtree rooted at `u`: `|{ z | u ⪯ z ∧ z <_{DFS} w }|`. -/
noncomputable def dfsRank (T : KOrderedTree k A n) (u w : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun z : Fin n => T.Anc u z ∧ T.DfsLt z w).card

theorem dfsRank_eq_card (T : KOrderedTree k A n) (u w : Fin n) {p : Fin n → Prop}
    [DecidablePred p] (hp : ∀ z : Fin n, p z ↔ T.Anc u z ∧ T.DfsLt z w) :
    T.dfsRank u w = (Finset.univ.filter p).card := by
  classical
  unfold dfsRank
  congr 1; ext z; simp [hp]

theorem dfsRank_lt_size (T : KOrderedTree k A n) (u w : Fin n) : T.dfsRank u w < n := by
  classical
  unfold dfsRank
  have hnw : w ∉ Finset.univ.filter fun z : Fin n => T.Anc u z ∧ T.DfsLt z w := by
    simp [T.dfsLt_irrefl w]
  have hss : (Finset.univ.filter fun z : Fin n => T.Anc u z ∧ T.DfsLt z w) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => by rw [h] at hnw; exact hnw (Finset.mem_univ _)⟩
  simpa [Finset.card_univ] using Finset.card_lt_card hss

theorem dfsRank_root (T : KOrderedTree k A n) (u : Fin n) : T.dfsRank u u = 0 := by
  classical
  unfold dfsRank
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ ⟨huz, hzu⟩
  by_cases heq : z = u
  · subst heq; exact T.dfsLt_irrefl z hzu
  · have huv : T.DfsLt u z := Or.inl ((T.properAnc_iff_anc_ne).mpr ⟨huz, Ne.symm heq⟩)
    exact T.dfsLt_irrefl u (T.dfsLt_trans huv hzu)

theorem dfsRank_strictMono_on_subtree (T : KOrderedTree k A n) {u w₁ w₂ : Fin n}
    (hw1 : T.Anc u w₁) (hlt : T.DfsLt w₁ w₂) : T.dfsRank u w₁ < T.dfsRank u w₂ := by
  classical
  unfold dfsRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨hz.1, T.dfsLt_trans hz.2 hlt⟩
  · have hmem : w₁ ∈ Finset.univ.filter fun z : Fin n => T.Anc u z ∧ T.DfsLt z w₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, hlt⟩
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact T.dfsLt_irrefl w₁ hmem.2

theorem dfsRank_inj_on_subtree (T : KOrderedTree k A n) {u w₁ w₂ : Fin n}
    (hw1 : T.Anc u w₁) (hw2 : T.Anc u w₂) (heq : T.dfsRank u w₁ = T.dfsRank u w₂) :
    w₁ = w₂ := by
  rcases T.dfsLt_trichotomy w₁ w₂ with h1 | h2 | h3
  · have := T.dfsRank_strictMono_on_subtree hw1 h1; omega
  · exact h2
  · have := T.dfsRank_strictMono_on_subtree hw2 h3; omega

theorem anc_of_follow (T : KOrderedTree k A n) {u w : Fin n} {ρ : List (Fin k)}
    (h : T.follow u ρ = some w) : T.Anc u w := by
  induction ρ generalizing u with
  | nil => simp only [KOrderedGraph.follow_nil, Option.some.injEq] at h; subst h; exact T.anc_refl _
  | cons i rest ih =>
      simp only [KOrderedGraph.follow_cons] at h
      cases hs : T.succ u i with
      | none => simp [hs] at h
      | some c =>
          exact T.anc_trans (Relation.ReflTransGen.single ⟨i, hs⟩)
            (ih (by rw [hs] at h; exact h))

/-- Exact DFS-rank characterization of `T.SubtreeIso u v` (directly FOM-definable!). -/
theorem subtreeIso_iff_dfsRank (T : KOrderedTree k A n) (u v : Fin n) :
    T.SubtreeIso u v ↔
      (∀ w₁, T.Anc u w₁ → ∃ w₂, T.Anc v w₂ ∧ T.dfsRank u w₁ = T.dfsRank v w₂) ∧
      (∀ w₂, T.Anc v w₂ → ∃ w₁, T.Anc u w₁ ∧ T.dfsRank u w₁ = T.dfsRank v w₂) ∧
      (∀ w₁ w₂, T.Anc u w₁ → T.Anc v w₂ → T.dfsRank u w₁ = T.dfsRank v w₂ →
        (∀ a : A, T.label w₁ a ↔ T.label w₂ a) ∧
        ∀ i : Fin k,
          ((∃ c₁, T.succ w₁ i = some c₁) ↔ (∃ c₂, T.succ w₂ i = some c₂)) ∧
          ∀ c₁ c₂, T.succ w₁ i = some c₁ → T.succ w₂ i = some c₂ →
            T.dfsRank u c₁ = T.dfsRank v c₂) := by
  classical
  constructor
  · intro hiso
    -- Construct the subtree isomorphism bijection `φ : {w // Anc u w} → {w // Anc v w}`
    have hφ_ex : ∀ w₁, T.Anc u w₁ → ∃ w₂, ∃ ρ, T.follow u ρ = some w₁ ∧ T.follow v ρ = some w₂ := by
      intro w₁ hw1
      obtain ⟨ρ, hρ, _⟩ := T.exists_unique_follow_of_anc hw1
      obtain ⟨w₂, hw2⟩ := Option.isSome_iff_exists.mp
        ((hiso ρ).1.mp (Option.isSome_iff_exists.mpr ⟨w₁, hρ⟩))
      exact ⟨w₂, ρ, hρ, hw2⟩
    let φ : ∀ w₁, T.Anc u w₁ → Fin n := fun w₁ hw1 => Classical.choose (hφ_ex w₁ hw1)
    have hφ_spec : ∀ w₁ (hw1 : T.Anc u w₁),
        ∃ ρ, T.follow u ρ = some w₁ ∧ T.follow v ρ = some (φ w₁ hw1) :=
      fun w₁ hw1 => Classical.choose_spec (hφ_ex w₁ hw1)
    have hφ_anc_v : ∀ w₁ (hw1 : T.Anc u w₁), T.Anc v (φ w₁ hw1) := fun w₁ hw1 => by
      obtain ⟨_, _, h2⟩ := hφ_spec w₁ hw1; exact T.anc_of_follow h2
    have hφ_follow : ∀ w₁ (hw1 : T.Anc u w₁) {ρ}, T.follow u ρ = some w₁ →
        T.follow v ρ = some (φ w₁ hw1) := by
      intro w₁ hw1 ρ hρ
      obtain ⟨ρ', hρ'1, hρ'2⟩ := hφ_spec w₁ hw1
      obtain ⟨_, _, huniq⟩ := T.exists_unique_follow_of_anc hw1
      have : ρ = ρ' := (huniq ρ hρ).trans (huniq ρ' hρ'1).symm
      rwa [this]
    have hφ_inj : ∀ w₁ (h1 : T.Anc u w₁) w₂ (h2 : T.Anc u w₂), φ w₁ h1 = φ w₂ h2 → w₁ = w₂ := by
      intro w₁ h1 w₂ h2 heq
      obtain ⟨ρ₁, hr1u, hr1v⟩ := hφ_spec w₁ h1
      obtain ⟨ρ₂, hr2u, hr2v⟩ := hφ_spec w₂ h2
      rw [heq] at hr1v
      obtain ⟨_, _, huniq⟩ := T.exists_unique_follow_of_anc (hφ_anc_v w₂ h2)
      have hρeq : ρ₁ = ρ₂ := (huniq ρ₁ hr1v).trans (huniq ρ₂ hr2v).symm
      rw [hρeq] at hr1u; exact Option.some.inj (hr1u.symm.trans hr2u)
    have hφ_surj : ∀ w₂, T.Anc v w₂ → ∃ w₁, ∃ hw1 : T.Anc u w₁, φ w₁ hw1 = w₂ := by
      intro w₂ hw2
      obtain ⟨ρ, hρ, _⟩ := T.exists_unique_follow_of_anc hw2
      obtain ⟨w₁, hw1'⟩ := Option.isSome_iff_exists.mp
        ((hiso ρ).1.mpr (Option.isSome_iff_exists.mpr ⟨w₂, hρ⟩))
      have hw1 : T.Anc u w₁ := T.anc_of_follow hw1'
      exact ⟨w₁, hw1, Option.some.inj ((hφ_follow w₁ hw1 hw1').symm.trans hρ)⟩
    have hφ_succ : ∀ w₁ (hw1 : T.Anc u w₁) i c₁ (hsc : T.succ w₁ i = some c₁),
        T.succ (φ w₁ hw1) i =
          some (φ c₁ (T.anc_trans hw1 (Relation.ReflTransGen.single ⟨i, hsc⟩))) := by
      intro w₁ hw1 i c₁ hsc
      obtain ⟨ρ, h1, h2⟩ := hφ_spec w₁ hw1
      have hc1 : T.follow u (ρ ++ [i]) = some c₁ := by
        rw [KOrderedGraph.follow_append, h1]; simp [KOrderedGraph.follow_cons, hsc]
      have hc2 := hφ_follow c₁ (T.anc_trans hw1 (Relation.ReflTransGen.single ⟨i, hsc⟩)) hc1
      rw [KOrderedGraph.follow_append, h2, Option.bind_some] at hc2
      simp only [KOrderedGraph.follow_cons, KOrderedGraph.follow_nil] at hc2
      cases hs : T.succ (φ w₁ hw1) i with
      | none => simp [hs] at hc2
      | some x => simp only [hs, Option.some.injEq] at hc2; subst hc2; rfl
    have hφ_anc : ∀ x (hx : T.Anc u x) y (hy : T.Anc u y),
        T.Anc x y ↔ T.Anc (φ x hx) (φ y hy) := by
      intro x hx y hy
      constructor
      · intro hxy
        obtain ⟨ρ₁, h1u, h1v⟩ := hφ_spec x hx
        obtain ⟨σ, hσ, _⟩ := T.exists_unique_follow_of_anc hxy
        have hcat : T.follow u (ρ₁ ++ σ) = some y := by
          rw [KOrderedGraph.follow_append, h1u, Option.bind_some, hσ]
        have hcatv := hφ_follow y hy hcat
        rw [KOrderedGraph.follow_append, h1v, Option.bind_some] at hcatv
        exact T.anc_of_follow hcatv
      · intro hxy
        obtain ⟨ρ₁, h1u, h1v⟩ := hφ_spec x hx
        obtain ⟨σ, hσ, _⟩ := T.exists_unique_follow_of_anc hxy
        have hcatv : T.follow v (ρ₁ ++ σ) = some (φ y hy) := by
          rw [KOrderedGraph.follow_append, h1v, Option.bind_some, hσ]
        obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp
          ((hiso (ρ₁ ++ σ)).1.mpr (Option.isSome_iff_exists.mpr ⟨_, hcatv⟩))
        have hy'eq : y' = y := hφ_inj y' (T.anc_of_follow hy') y hy
          (Option.some.inj ((hφ_follow y' (T.anc_of_follow hy') hy').symm.trans hcatv))
        subst hy'eq
        rw [KOrderedGraph.follow_append, h1u, Option.bind_some] at hy'
        exact T.anc_of_follow hy'
    have hφ_dfs : ∀ x (hx : T.Anc u x) y (hy : T.Anc u y),
        T.DfsLt x y ↔ T.DfsLt (φ x hx) (φ y hy) := by
      intro x hx y hy
      have hdir : ∀ a (ha : T.Anc u a) b (hb : T.Anc u b),
          T.DfsLt a b → T.DfsLt (φ a ha) (φ b hb) := by
        intro a ha b hb hab
        rcases hab with hp | ⟨p, i, j, c₁, c₂, hij, h1, h2, ha1, ha2⟩
        · exact Or.inl ((T.properAnc_iff_anc_ne).mpr
            ⟨(hφ_anc a ha b hb).mp (Relation.TransGen.to_reflTransGen hp),
             fun heq => T.acyclic a (hφ_inj a ha b hb heq ▸ hp)⟩)
        · -- `p` lies in `sub(u)` because `p` is an ancestor of `a` and `b` and `u ⪯ a, b`
          have hup : T.Anc u p := by
            rcases T.anc_total_of_anc ha (T.anc_trans (Relation.ReflTransGen.single ⟨i, h1⟩) ha1)
              with h | h
            · exact h
            · -- If `p ≺ u`, then `c₁` is the child of `p` leading to `u`, hence `c₁ ⪯ u ⪯ b`,
              -- contradicting `c₂ ⪯ b` with `i < j`!
              rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | hpu
              · exact T.anc_refl _
              · obtain ⟨c', ⟨k', hk'⟩, hc'u⟩ := T.exists_first_edge_of_properAnc hpu
                have hc'c1 : c' = c₁ := by
                  by_contra hne
                  exact T.edge_anc_disjoint
                    (fun h0 => hne (Option.some.inj (hk'.symm.trans (by rw [h0]; exact h1))))
                    hk' h1 (T.anc_trans hc'u ha) ha1
                subst hc'c1
                exact False.elim
                  (T.edge_anc_disjoint (ne_of_lt hij) h1 h2 (T.anc_trans hc'u hb) ha2)
          have hc1_anc := T.anc_trans hup (Relation.ReflTransGen.single ⟨i, h1⟩)
          have hc2_anc := T.anc_trans hup (Relation.ReflTransGen.single ⟨j, h2⟩)
          exact Or.inr ⟨φ p hup, i, j, φ c₁ hc1_anc, φ c₂ hc2_anc, hij,
            hφ_succ p hup i c₁ h1, hφ_succ p hup j c₂ h2,
            (hφ_anc c₁ hc1_anc a ha).mp ha1, (hφ_anc c₂ hc2_anc b hb).mp ha2⟩
      refine ⟨hdir x hx y hy, fun h => ?_⟩
      rcases T.dfsLt_trichotomy x y with hlt | rfl | hgt
      · exact hlt
      · exact False.elim (T.dfsLt_irrefl _ h)
      · exact False.elim (T.dfsLt_irrefl _ (T.dfsLt_trans h (hdir y hy x hx hgt)))
    have hφ_rank : ∀ w₁ (hw1 : T.Anc u w₁), T.dfsRank u w₁ = T.dfsRank v (φ w₁ hw1) := by
      intro w₁ hw1
      unfold dfsRank
      refine Finset.card_bij (fun z hz => φ z (Finset.mem_filter.mp hz).2.1)
        (fun z hz => by
          have hz' := (Finset.mem_filter.mp hz).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_anc_v z hz'.1,
            (hφ_dfs z hz'.1 w₁ hw1).mp hz'.2⟩)
        (fun z₁ hz₁ z₂ hz₂ heq =>
          hφ_inj z₁ (Finset.mem_filter.mp hz₁).2.1 z₂ (Finset.mem_filter.mp hz₂).2.1 heq)
        (fun z₂ hz₂ => by
          have hz2' := (Finset.mem_filter.mp hz₂).2
          obtain ⟨z₁, hz1, rfl⟩ := hφ_surj z₂ hz2'.1
          exact ⟨z₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1,
            (hφ_dfs z₁ hz1 w₁ hw1).mpr hz2'.2⟩, rfl⟩)
    refine ⟨fun w₁ hw1 => ⟨φ w₁ hw1, hφ_anc_v w₁ hw1, hφ_rank w₁ hw1⟩,
      fun w₂ hw2 => by
        obtain ⟨w₁, hw1, rfl⟩ := hφ_surj w₂ hw2
        exact ⟨w₁, hw1, hφ_rank w₁ hw1⟩,
      fun w₁ w₂ hw1 hw2 hrk => ?_⟩
    have hw2_eq : w₂ = φ w₁ hw1 :=
      T.dfsRank_inj_on_subtree hw2 (hφ_anc_v w₁ hw1) (hrk.symm.trans (hφ_rank w₁ hw1))
    subst hw2_eq
    refine ⟨fun a => ?_, fun i => ⟨?_, fun c₁ c₂ hc1 hc2 => ?_⟩⟩
    · obtain ⟨ρ, h1, h2⟩ := hφ_spec w₁ hw1
      exact (hiso ρ).2 w₁ _ h1 h2 a
    · constructor
      · rintro ⟨c₁, hc1⟩
        exact ⟨φ c₁ (T.anc_trans hw1 (Relation.ReflTransGen.single ⟨i, hc1⟩)),
          hφ_succ w₁ hw1 i c₁ hc1⟩
      · rintro ⟨c₂, hc2⟩
        obtain ⟨ρ, h1, h2⟩ := hφ_spec w₁ hw1
        have hcatv : T.follow v (ρ ++ [i]) = some c₂ := by
          rw [KOrderedGraph.follow_append, h2]; simp [KOrderedGraph.follow_cons, hc2]
        obtain ⟨c₁, hc1'⟩ := Option.isSome_iff_exists.mp
          ((hiso (ρ ++ [i])).1.mpr (Option.isSome_iff_exists.mpr ⟨c₂, hcatv⟩))
        rw [KOrderedGraph.follow_append, h1, Option.bind_some] at hc1'
        simp only [KOrderedGraph.follow_cons, KOrderedGraph.follow_nil] at hc1'
        cases hs : T.succ w₁ i with
        | none => simp [hs] at hc1'
        | some x => exact ⟨x, rfl⟩
    · have hc2' := hφ_succ w₁ hw1 i c₁ hc1
      have hc2_eq : c₂ = φ c₁ (T.anc_trans hw1 (Relation.ReflTransGen.single ⟨i, hc1⟩)) :=
        Option.some.inj (hc2.symm.trans hc2')
      rw [hc2_eq]
      exact hφ_rank c₁ (T.anc_trans hw1 (Relation.ReflTransGen.single ⟨i, hc1⟩))
  · rintro ⟨_, _, hmatch⟩
    have hind : ∀ ρ : List (Fin k),
        ((T.follow u ρ).isSome ↔ (T.follow v ρ).isSome) ∧
        (∀ w₁ w₂, T.follow u ρ = some w₁ → T.follow v ρ = some w₂ →
          T.dfsRank u w₁ = T.dfsRank v w₂ ∧ ∀ a : A, T.label w₁ a ↔ T.label w₂ a) := by
      intro ρ
      induction ρ using List.reverseRecOn with
      | nil =>
          refine ⟨by simp, fun w₁ w₂ h1 h2 => ?_⟩
          simp only [KOrderedGraph.follow_nil, Option.some.injEq] at h1 h2
          subst h1; subst h2
          have hr : T.dfsRank u u = T.dfsRank v v := by rw [T.dfsRank_root u, T.dfsRank_root v]
          exact ⟨hr, (hmatch u v (T.anc_refl u) (T.anc_refl v) hr).1⟩
      | append_singleton pre i ih =>
          cases h1 : T.follow u pre with
          | none =>
              have h2 : T.follow v pre = none :=
                Option.not_isSome_iff_eq_none.mp (fun hs => by
                  have := ih.1.mpr hs; simp [h1] at this)
              simp [KOrderedGraph.follow_append, h1, h2]
          | some w₁ =>
              obtain ⟨w₂, h2⟩ := Option.isSome_iff_exists.mp
                (ih.1.mp (Option.isSome_iff_exists.mpr ⟨w₁, h1⟩))
              have hr := (ih.2 w₁ w₂ h1 h2).1
              have hm := (hmatch w₁ w₂ (T.anc_of_follow h1) (T.anc_of_follow h2) hr).2 i
              simp only [KOrderedGraph.follow_append, h1, h2, Option.bind_some,
                KOrderedGraph.follow_cons, KOrderedGraph.follow_nil]
              constructor
              · simp only [Option.isSome_iff_exists]
                constructor
                · rintro ⟨c₁, hc1⟩
                  have hs1 : T.succ w₁ i = some c₁ := by
                    cases hs : T.succ w₁ i with
                    | none => simp [hs] at hc1
                    | some x => simp only [hs, Option.some.injEq] at hc1; subst hc1; rfl
                  obtain ⟨c₂, hs2⟩ := hm.1.mp ⟨c₁, hs1⟩
                  exact ⟨c₂, by simp [hs2]⟩
                · rintro ⟨c₂, hc2⟩
                  have hs2 : T.succ w₂ i = some c₂ := by
                    cases hs : T.succ w₂ i with
                    | none => simp [hs] at hc2
                    | some x => simp only [hs, Option.some.injEq] at hc2; subst hc2; rfl
                  obtain ⟨c₁, hs1⟩ := hm.1.mpr ⟨c₂, hs2⟩
                  exact ⟨c₁, by simp [hs1]⟩
              · intro c₁ c₂ hc1 hc2
                have hs1 : T.succ w₁ i = some c₁ := by
                  cases hs : T.succ w₁ i with
                  | none => simp [hs] at hc1
                  | some x => simp only [hs, Option.some.injEq] at hc1; subst hc1; rfl
                have hs2 : T.succ w₂ i = some c₂ := by
                  cases hs : T.succ w₂ i with
                  | none => simp [hs] at hc2
                  | some x => simp only [hs, Option.some.injEq] at hc2; subst hc2; rfl
                have hcr := hm.2 c₁ c₂ hs1 hs2
                have hca1 := T.anc_trans (T.anc_of_follow h1) (Relation.ReflTransGen.single ⟨i,
                  hs1⟩)
                have hca2 := T.anc_trans (T.anc_of_follow h2) (Relation.ReflTransGen.single ⟨i,
                  hs2⟩)
                exact ⟨hcr, (hmatch c₁ c₂ hca1 hca2 hcr).1⟩
    exact fun ρ => ⟨(hind ρ).1, fun w₁ w₂ h1 h2 => ((hind ρ).2 w₁ w₂ h1 h2).2⟩

theorem subtree_card_eq_of_subtreeIso (T : KOrderedTree k A n) {u v : Fin n}
    (h : T.SubtreeIso u v) :
    let _ := Classical.decPred fun w => T.Anc u w
    let _ := Classical.decPred fun w => T.Anc v w
    (Finset.univ.filter fun w : Fin n => T.Anc u w).card =
      (Finset.univ.filter fun w : Fin n => T.Anc v w).card := by
  classical
  obtain ⟨h1, h2, _⟩ := (T.subtreeIso_iff_dfsRank u v).mp h
  refine Finset.card_bij (fun w₁ hw1 => Classical.choose (h1 w₁ (Finset.mem_filter.mp hw1).2))
    (fun w₁ hw1 => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Classical.choose_spec (h1 w₁ (Finset.mem_filter.mp hw1).2)).1⟩)
    (fun x₁ hx1 x₂ hx2 heq => by
      have s1 := (Classical.choose_spec (h1 x₁ (Finset.mem_filter.mp hx1).2)).2
      have s2 := (Classical.choose_spec (h1 x₂ (Finset.mem_filter.mp hx2).2)).2
      exact T.dfsRank_inj_on_subtree (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
        (s1.trans (heq ▸ s2.symm)))
    (fun w₂ hw2 => by
      obtain ⟨w₁, hw1, hrk⟩ := h2 w₂ (Finset.mem_filter.mp hw2).2
      refine ⟨w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩, ?_⟩
      have s1 := Classical.choose_spec (h1 w₁ hw1)
      exact T.dfsRank_inj_on_subtree s1.1 (Finset.mem_filter.mp hw2).2 (s1.2.symm.trans hrk))

/-! ### Canonical minimal DAG `T.minDag` -/

/-- Minimum representative node (with respect to the built-in order on `Fin n`) in the subtree
isomorphism class of `v`. -/
noncomputable def minRep (T : KOrderedTree k A n) (v : Fin n) : Fin n := by
  classical
  have hne : (Finset.univ.filter fun w : Fin n => T.SubtreeIso v w).Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.subtreeIso_refl v⟩⟩
  exact (Finset.univ.filter fun w : Fin n => T.SubtreeIso v w).min' hne

theorem minRep_iso (T : KOrderedTree k A n) (v : Fin n) : T.SubtreeIso v (T.minRep v) := by
  classical
  unfold minRep
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem minRep_le (T : KOrderedTree k A n) {v w : Fin n} (h : T.SubtreeIso v w) :
    T.minRep v ≤ w := by
  classical
  unfold minRep
  exact Finset.min'_le _ w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem minRep_eq_iff (T : KOrderedTree k A n) {u v : Fin n} :
    T.minRep u = T.minRep v ↔ T.SubtreeIso u v := by
  constructor
  · intro heq
    exact T.subtreeIso_trans (T.minRep_iso u) (heq ▸ T.subtreeIso_symm (T.minRep_iso v))
  · intro hiso
    exact le_antisymm
      (T.minRep_le (T.subtreeIso_trans hiso (T.minRep_iso v)))
      (T.minRep_le (T.subtreeIso_trans (T.subtreeIso_symm hiso) (T.minRep_iso u)))

theorem minRep_idem (T : KOrderedTree k A n) (v : Fin n) : T.minRep (T.minRep v) = T.minRep v :=
  T.minRep_eq_iff.mpr (T.subtreeIso_symm (T.minRep_iso v))

/-- Set of canonical minimal representatives (one per subtree isomorphism class of `T`). -/
noncomputable def minRepSet (T : KOrderedTree k A n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u : Fin n => T.minRep u = u

theorem minRep_mem_minRepSet (T : KOrderedTree k A n) (v : Fin n) :
    T.minRep v ∈ T.minRepSet := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.minRep_idem v⟩

/-- Number of nodes of the minimal dag `dag(T)` (equal to the number of subtree isomorphism classes
of `T`). -/
noncomputable def minDagSize (T : KOrderedTree k A n) : ℕ :=
  T.minRepSet.card

theorem minDagSize_pos (T : KOrderedTree k A n) : 0 < T.minDagSize :=
  Finset.card_pos.mpr ⟨T.minRep T.root, T.minRep_mem_minRepSet T.root⟩

theorem minDagSize_le (T : KOrderedTree k A n) : T.minDagSize ≤ n := by
  simpa [minDagSize] using Finset.card_le_univ T.minRepSet

/-- Strictly monotone enumeration of the nodes of `dag(T)` as minimal representatives in `Fin n`. -/
noncomputable def minDagNode (T : KOrderedTree k A n) : Fin T.minDagSize ↪o Fin n :=
  T.minRepSet.orderEmbOfFin rfl

theorem minRep_minDagNode (T : KOrderedTree k A n) (i : Fin T.minDagSize) :
    T.minRep (T.minDagNode i) = T.minDagNode i := by
  classical
  exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem T.minRepSet rfl i)).2

/-- Map every node `v` of `T` to its equivalence class index in `Fin T.minDagSize`. -/
noncomputable def minDagIdx (T : KOrderedTree k A n) (v : Fin n) : Fin T.minDagSize :=
  Classical.choose (Set.mem_range.mp ((Finset.range_orderEmbOfFin T.minRepSet rfl).symm ▸
    Finset.mem_coe.mpr (T.minRep_mem_minRepSet v)))

theorem minDagNode_minDagIdx (T : KOrderedTree k A n) (v : Fin n) :
    T.minDagNode (T.minDagIdx v) = T.minRep v :=
  Classical.choose_spec (Set.mem_range.mp ((Finset.range_orderEmbOfFin T.minRepSet rfl).symm ▸
    Finset.mem_coe.mpr (T.minRep_mem_minRepSet v)))

theorem minDagIdx_minDagNode (T : KOrderedTree k A n) (i : Fin T.minDagSize) :
    T.minDagIdx (T.minDagNode i) = i :=
  T.minDagNode.injective ((T.minDagNode_minDagIdx _).trans (T.minRep_minDagNode i))

theorem minDagIdx_eq_iff (T : KOrderedTree k A n) {u v : Fin n} :
    T.minDagIdx u = T.minDagIdx v ↔ T.SubtreeIso u v := by
  rw [← T.minDagNode.injective.eq_iff, T.minDagNode_minDagIdx, T.minDagNode_minDagIdx,
    T.minRep_eq_iff]

/-- The minimal dag `dag(T)` of a `k`-ordered tree `T`. -/
noncomputable def minDag (T : KOrderedTree k A n) : KOrderedGraph k A T.minDagSize where
  size_pos := T.minDagSize_pos
  succ u' i := (T.succ (T.minDagNode u') i).map T.minDagIdx
  label u' a := T.label (T.minDagNode u') a

theorem minDag_succ (T : KOrderedTree k A n) (u' : Fin T.minDagSize) (i : Fin k) :
    T.minDag.succ u' i = (T.succ (T.minDagNode u') i).map T.minDagIdx := by rfl

theorem minDag_label (T : KOrderedTree k A n) (u' : Fin T.minDagSize) (a : A) :
    T.minDag.label u' a ↔ T.label (T.minDagNode u') a := by rfl

/-- Pointed minimal dag `(dag(T), [root])` with the root class marked as `none`. -/
noncomputable def minDagPointed (T : KOrderedTree k A n) :
    KOrderedGraph k (Option A) T.minDagSize :=
  T.minDag.withMarked (T.minDagIdx T.root)

theorem minDagPointed_eq (T : KOrderedTree k A n) :
    T.minDagPointed = T.minDag.withMarked (T.minDagIdx T.root) := by rfl

theorem minDag_acyclic (T : KOrderedTree k A n) : T.minDag.IsAcyclic := by
  classical
  let sz : Fin T.minDagSize → ℕ :=
    fun u' => (Finset.univ.filter fun w : Fin n => T.Anc (T.minDagNode u') w).card
  have hlt_edge : ∀ u' v', T.minDag.Edge u' v' → sz v' < sz u' := by
    rintro u' v' ⟨i, hi⟩
    simp only [minDag, Option.map_eq_some_iff] at hi
    obtain ⟨c, hsc, rfl⟩ := hi
    have hcard_eq : sz (T.minDagIdx c) =
        (Finset.univ.filter fun w : Fin n => T.Anc c w).card := by
      dsimp only [sz]
      rw [T.minDagNode_minDagIdx]
      exact (T.subtree_card_eq_of_subtreeIso (T.minRep_iso c)).symm
    rw [hcard_eq]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun w hw => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact T.anc_trans (Relation.ReflTransGen.single ⟨i, hsc⟩) hw
    · have hu_mem : T.minDagNode u' ∈ Finset.univ.filter fun w => T.Anc (T.minDagNode u') w := by
        simp [T.anc_refl]
      rw [← heq] at hu_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
      exact T.acyclic _ (Relation.TransGen.head' ⟨i, hsc⟩ hu_mem)
  intro u' htr
  have hlt : ∀ a b, Relation.TransGen T.minDag.Edge a b → sz b < sz a := by
    intro a b h
    induction h with
    | single e => exact hlt_edge _ _ e
    | tail _ e ih => exact lt_trans (hlt_edge _ _ e) ih
  exact Nat.lt_irrefl _ (hlt u' u' htr)

theorem minDag_follow_iff (T : KOrderedTree k A n) (u : Fin n) (ρ : List (Fin k))
    (v' : Fin T.minDagSize) :
    T.minDag.follow (T.minDagIdx u) ρ = some v' ↔
      ∃ w : Fin n, T.follow u ρ = some w ∧ T.minDagIdx w = v' := by
  induction ρ generalizing u with
  | nil =>
      simp only [KOrderedGraph.follow_nil, Option.some.injEq]
      exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨w, hw, hv⟩ => hw ▸ hv⟩
  | cons i rest ih =>
      simp only [KOrderedGraph.follow_cons, minDag]
      have hiso : T.SubtreeIso u (T.minDagNode (T.minDagIdx u)) := by
        rw [T.minDagNode_minDagIdx]; exact T.minRep_iso u
      cases hs : T.succ u i with
      | none =>
          have hs2 : T.succ (T.minDagNode (T.minDagIdx u)) i = none := by
            cases h2 : T.succ (T.minDagNode (T.minDagIdx u)) i with
            | none => rfl
            | some c₂ =>
                obtain ⟨c₁, hc1, _⟩ := T.subtreeIso_succ (T.subtreeIso_symm hiso) h2
                rw [hs] at hc1; cases hc1
          simp [hs2]
      | some c₁ =>
          obtain ⟨c₂, hc2, hc_iso⟩ := T.subtreeIso_succ hiso hs
          have hidx : T.minDagIdx c₂ = T.minDagIdx c₁ :=
            T.minDagIdx_eq_iff.mpr (T.subtreeIso_symm hc_iso)
          simp only [hc2, Option.map_some, hidx]
          exact ih c₁

theorem minDag_dagDepth_le (T : KOrderedTree k A n) :
    T.minDag.dagDepth T.minDag_acyclic ≤ T.toKOrderedGraph.dagDepth T.acyclic := by
  -- Every node in `minDag` has `nodeDepth` ≤ `nodeDepth` of its representative in `T`
  have hnd : ∀ u' : Fin T.minDagSize,
      T.minDag.nodeDepth T.minDag_acyclic u' ≤
        T.toKOrderedGraph.nodeDepth T.acyclic (T.minDagNode u') := by
    intro u'
    induction u' using (T.minDag.isAcyclic_iff_wf.mp T.minDag_acyclic).induction with
    | h u' ih =>
        rw [T.minDag.nodeDepth_eq T.minDag_acyclic u', T.toKOrderedGraph.nodeDepth_eq T.acyclic]
        refine Finset.sup_le fun i _ => ?_
        have hle := Finset.le_sup (f := fun j : Fin k =>
          match T.succ (T.minDagNode u') j with
          | none => 0
          | some w => 1 + T.toKOrderedGraph.nodeDepth T.acyclic w) (Finset.mem_univ i)
        refine le_trans ?_ hle
        have hms : T.minDag.succ u' i = (T.succ (T.minDagNode u') i).map T.minDagIdx := rfl
        rw [hms]
        cases hs : T.succ (T.minDagNode u') i with
        | none => simp
        | some c =>
            simp only [Option.map_some]
            have h1 := ih (T.minDagIdx c) ⟨i, by rw [hms, hs]; rfl⟩
            -- `minDagNode (minDagIdx c)` is `SubtreeIso` to `c`, hence has the same `nodeDepth`!
            have hnd_iso : ∀ a b : Fin n, T.SubtreeIso a b →
                T.toKOrderedGraph.nodeDepth T.acyclic a ≤
                  T.toKOrderedGraph.nodeDepth T.acyclic b := by
              intro a b hab
              have hwf := T.toKOrderedGraph.isAcyclic_iff_wf.mp T.acyclic
              induction a using hwf.induction generalizing b with
              | h a iha =>
                  rw [T.toKOrderedGraph.nodeDepth_eq T.acyclic a,
                    T.toKOrderedGraph.nodeDepth_eq T.acyclic b]
                  refine Finset.sup_le fun j _ => ?_
                  have hle2 := Finset.le_sup (f := fun j' : Fin k =>
                    match T.succ b j' with
                    | none => 0
                    | some w => 1 + T.toKOrderedGraph.nodeDepth T.acyclic w) (Finset.mem_univ j)
                  refine le_trans ?_ hle2
                  cases hsa : T.succ a j with
                  | none => simp
                  | some ca =>
                      obtain ⟨cb, hsb, hcab⟩ := T.subtreeIso_succ hab hsa
                      simp only [hsb]
                      exact Nat.add_le_add_left (iha ca ⟨j, hsa⟩ cb hcab) 1
            have h2 := hnd_iso (T.minDagNode (T.minDagIdx c)) c
              (T.minDagNode_minDagIdx c ▸ T.subtreeIso_symm (T.minRep_iso c))
            exact Nat.add_le_add_left (h1.trans h2) 1
  rw [KOrderedGraph.dagDepth_eq_sup, KOrderedGraph.dagDepth_eq_sup]
  refine Finset.sup_le fun u' _ =>
    (hnd u').trans (Finset.le_sup (Finset.mem_univ (T.minDagNode u')))

/-- Unfolding `T.minDag` from the root class recovers a tree isomorphic to `T`. -/
theorem minDag_unfold_iso (T : KOrderedTree k A n) :
    Nonempty ((T.minDag.unfoldTree T.minDag_acyclic (T.minDagIdx T.root)).Iso T) := by
  classical
  have hfollow_iff : ∀ ρ : List (Fin k),
      (T.minDag.follow (T.minDagIdx T.root) ρ).isSome ↔ (T.follow T.root ρ).isSome := by
    intro ρ
    simp only [Option.isSome_iff_exists, T.minDag_follow_iff]
    exact ⟨fun ⟨_, w, hw, _⟩ => ⟨w, hw⟩, fun ⟨w, hw⟩ => ⟨T.minDagIdx w, w, hw, rfl⟩⟩
  let f : Fin (T.minDag.unfoldSize T.minDag_acyclic (T.minDagIdx T.root)) → Fin n := fun u =>
    (T.follow T.root (T.minDag.unfoldPath T.minDag_acyclic (T.minDagIdx T.root) u)).get
      ((hfollow_iff _).mp (T.minDag.unfoldPath_spec T.minDag_acyclic (T.minDagIdx T.root) u).2)
  have hf_fol : ∀ u, T.follow T.root
      (T.minDag.unfoldPath T.minDag_acyclic (T.minDagIdx T.root) u) = some (f u) :=
    fun u => (Option.some_get _).symm
  have hinj : Function.Injective f := by
    intro u₁ u₂ heq
    have h1 := hf_fol u₁
    have h2 := hf_fol u₂
    rw [heq] at h1
    obtain ⟨_, _, huniq⟩ := T.exists_unique_follow_of_anc (T.root_anc (f u₂))
    exact T.minDag.unfoldPath_injective T.minDag_acyclic (T.minDagIdx T.root)
      ((huniq _ h1).trans (huniq _ h2).symm)
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨ρ, hρ, _⟩ := T.exists_unique_follow_of_anc (T.root_anc w)
    have hsome : (T.minDag.follow (T.minDagIdx T.root) ρ).isSome :=
      (hfollow_iff ρ).mpr (Option.isSome_iff_exists.mpr ⟨w, hρ⟩)
    obtain ⟨u, hu⟩ := T.minDag.exists_unfoldPath_eq T.minDag_acyclic (T.minDagIdx T.root) hsome
    refine ⟨u, Option.some.inj ?_⟩
    rw [← hf_fol u, hu, hρ]
  let eqv := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨⟨eqv, fun u i v => ?_, fun u a => ?_⟩⟩
  · rw [T.minDag.unfoldTree_succ_iff]
    constructor
    · intro hpath
      have hv := hf_fol v
      rw [hpath, KOrderedGraph.follow_append, hf_fol u, Option.bind_some] at hv
      simp only [KOrderedGraph.follow_cons, KOrderedGraph.follow_nil] at hv
      cases hs : T.succ (f u) i with
      | none => simp [hs] at hv
      | some x => simp only [hs, Option.some.injEq] at hv; subst hv; exact hs
    · intro hs
      change T.succ (f u) i = some (f v) at hs
      have hfol : T.follow T.root
          (T.minDag.unfoldPath T.minDag_acyclic (T.minDagIdx T.root) u ++ [i]) =
          some (f v) := by
        rw [KOrderedGraph.follow_append, hf_fol u]; simp [KOrderedGraph.follow_cons, hs]
      obtain ⟨_, _, huniq⟩ := T.exists_unique_follow_of_anc (T.root_anc (f v))
      exact (huniq _ (hf_fol v)).trans (huniq _ hfol).symm
  · rw [T.minDag.unfoldTree_label_iff]
    have hmd := T.minDag.follow_unfoldPath T.minDag_acyclic (T.minDagIdx T.root) u
    obtain ⟨w, hw, hidx⟩ := (T.minDag_follow_iff T.root _ _).mp hmd
    have hwf : w = f u := Option.some.inj (hw.symm.trans (hf_fol u))
    subst hwf
    change T.label (T.minDagNode (T.minDag.unfoldEnd T.minDag_acyclic (T.minDagIdx T.root) u)) a ↔
      T.label (f u) a
    rw [← hidx, T.minDagNode_minDagIdx]
    exact (T.subtreeIso_label (T.minRep_iso (f u)) a).symm

/-- Minimality of `dag(T)`: any acyclic `k`-ordered dag `G` unfolding to a tree isomorphic to `T`
has at least `T.minDagSize` nodes. -/
theorem minDag_minimal (T : KOrderedTree k A n) {m : ℕ} (G : KOrderedGraph k A m)
    (hG : G.IsAcyclic) (v₀ : Fin m) (e : (G.unfoldTree hG v₀).Iso T) :
    T.minDagSize ≤ m := by
  have hf_inj : Function.Injective fun i : Fin T.minDagSize =>
      G.unfoldEnd hG v₀ (e.toEquiv.symm (T.minDagNode i)) := by
    intro i j heq
    have hiso : T.SubtreeIso (T.minDagNode i) (T.minDagNode j) := by
      -- Two unfolding nodes with the same endpoint in `G` have identical `follow` behavior
      have huf : ∀ (u : Fin (G.unfoldSize hG v₀)) (ρ : List (Fin k)),
          ((G.unfoldTree hG v₀).follow u ρ).isSome ↔ (G.follow (G.unfoldEnd hG v₀ u) ρ).isSome := by
        intro u ρ
        induction ρ generalizing u with
        | nil => simp
        | cons d rest ih =>
            simp only [KOrderedGraph.follow_cons]
            cases hs : G.succ (G.unfoldEnd hG v₀ u) d with
            | none =>
                have hnone : (G.unfoldTree hG v₀).succ u d = none := by
                  cases h2 : (G.unfoldTree hG v₀).succ u d with
                  | none => rfl
                  | some c =>
                      have hp := (G.unfoldTree_succ_iff hG v₀ u c d).mp h2
                      have hsp := (G.unfoldPath_spec hG v₀ c).2
                      rw [hp, KOrderedGraph.follow_append, G.follow_unfoldPath] at hsp
                      simp [KOrderedGraph.follow_cons, hs] at hsp
                simp [hnone]
            | some w =>
                have hsome : (G.follow v₀ (G.unfoldPath hG v₀ u ++ [d])).isSome := by
                  rw [KOrderedGraph.follow_append, G.follow_unfoldPath]
                  simp [KOrderedGraph.follow_cons, hs]
                obtain ⟨c, hc⟩ := G.exists_unfoldPath_eq hG v₀ hsome
                have hsucc : (G.unfoldTree hG v₀).succ u d = some c :=
                  (G.unfoldTree_succ_iff hG v₀ u c d).mpr hc
                have hce : G.unfoldEnd hG v₀ c = w := by
                  have h1 := G.follow_unfoldPath hG v₀ c
                  rw [hc, KOrderedGraph.follow_append, G.follow_unfoldPath] at h1
                  simp [KOrderedGraph.follow_cons, hs] at h1; exact h1.symm
                simp only [hsucc, ← hce]
                exact ih c
      have huf_end : ∀ (u w : Fin (G.unfoldSize hG v₀)) (ρ : List (Fin k)),
          (G.unfoldTree hG v₀).follow u ρ = some w →
          G.follow (G.unfoldEnd hG v₀ u) ρ = some (G.unfoldEnd hG v₀ w) := by
        intro u w ρ hfol
        induction ρ generalizing u with
        | nil => simp only [KOrderedGraph.follow_nil, Option.some.injEq] at hfol; subst hfol; rfl
        | cons d rest ih =>
            simp only [KOrderedGraph.follow_cons] at hfol ⊢
            cases hs : (G.unfoldTree hG v₀).succ u d with
            | none => simp [hs] at hfol
            | some c =>
                rw [hs] at hfol
                have hp := (G.unfoldTree_succ_iff hG v₀ u c d).mp hs
                have hfc := G.follow_unfoldPath hG v₀ c
                rw [hp, KOrderedGraph.follow_append, G.follow_unfoldPath, Option.bind_some] at hfc
                simp only [KOrderedGraph.follow_cons, KOrderedGraph.follow_nil] at hfc
                cases hsg : G.succ (G.unfoldEnd hG v₀ u) d with
                | none => simp [hsg] at hfc
                | some x =>
                    simp only [hsg, Option.some.injEq] at hfc
                    rw [hfc]; exact ih c hfol
      have he_fol : ∀ (u : Fin (G.unfoldSize hG v₀)) (ρ : List (Fin k)) (w : Fin n),
          T.follow (e.toEquiv u) ρ = some w ↔
            (G.unfoldTree hG v₀).follow u ρ = some (e.toEquiv.symm w) := by
        intro u ρ w
        induction ρ generalizing u with
        | nil =>
            simp only [KOrderedGraph.follow_nil, Option.some.injEq]
            exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply],
              fun h => by rw [h, Equiv.apply_symm_apply]⟩
        | cons d rest ih =>
            simp only [KOrderedGraph.follow_cons]
            cases hs : (G.unfoldTree hG v₀).succ u d with
            | none =>
                have hsT : T.succ (e.toEquiv u) d = none := by
                  cases h2 : T.succ (e.toEquiv u) d with
                  | none => rfl
                  | some y =>
                      have := (e.map_succ u d (e.toEquiv.symm y)).mpr (by simpa using h2)
                      rw [hs] at this; cases this
                simp [hsT]
            | some c =>
                have hsT : T.succ (e.toEquiv u) d = some (e.toEquiv c) := (e.map_succ u d c).mp hs
                simp only [hsT]
                exact ih c
      intro ρ
      set u₁ := e.toEquiv.symm (T.minDagNode i)
      set u₂ := e.toEquiv.symm (T.minDagNode j)
      have heq' : G.unfoldEnd hG v₀ u₁ = G.unfoldEnd hG v₀ u₂ := heq
      have h1_eq : e.toEquiv u₁ = T.minDagNode i := Equiv.apply_symm_apply _ _
      have h2_eq : e.toEquiv u₂ = T.minDagNode j := Equiv.apply_symm_apply _ _
      constructor
      · rw [← h1_eq, ← h2_eq]
        simp only [Option.isSome_iff_exists, he_fol]
        have he1 : (∃ w, (G.unfoldTree hG v₀).follow u₁ ρ = some (e.toEquiv.symm w)) ↔
            ((G.unfoldTree hG v₀).follow u₁ ρ).isSome := by
          rw [Option.isSome_iff_exists]
          exact ⟨fun ⟨w, hw⟩ => ⟨_, hw⟩, fun ⟨w, hw⟩ => ⟨e.toEquiv w, by simpa using hw⟩⟩
        have he2 : (∃ w, (G.unfoldTree hG v₀).follow u₂ ρ = some (e.toEquiv.symm w)) ↔
            ((G.unfoldTree hG v₀).follow u₂ ρ).isSome := by
          rw [Option.isSome_iff_exists]
          exact ⟨fun ⟨w, hw⟩ => ⟨_, hw⟩, fun ⟨w, hw⟩ => ⟨e.toEquiv w, by simpa using hw⟩⟩
        rw [he1, he2, huf u₁ ρ, huf u₂ ρ, heq']
      · intro w₁ w₂ hw1 hw2 a
        rw [← h1_eq, he_fol] at hw1
        rw [← h2_eq, he_fol] at hw2
        have hg1 := huf_end u₁ _ ρ hw1
        have hg2 := huf_end u₂ _ ρ hw2
        rw [heq'] at hg1
        have hend_eq : G.unfoldEnd hG v₀ (e.toEquiv.symm w₁) =
            G.unfoldEnd hG v₀ (e.toEquiv.symm w₂) := Option.some.inj (hg1.symm.trans hg2)
        have hl1 := (e.map_label (e.toEquiv.symm w₁) a).symm
        have hl2 := (e.map_label (e.toEquiv.symm w₂) a).symm
        simp only [Equiv.apply_symm_apply] at hl1 hl2
        rw [hl1, hl2, G.unfoldTree_label_iff, G.unfoldTree_label_iff, hend_eq]
    have hidx_eq := T.minDagIdx_eq_iff.mpr hiso
    rwa [T.minDagIdx_minDagNode, T.minDagIdx_minDagNode] at hidx_eq
  simpa using Fintype.card_le_of_injective _ hf_inj

end KOrderedTree

end Papers.arxiv_1704_08705
