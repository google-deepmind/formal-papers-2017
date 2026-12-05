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

public import Papers.arxiv_1704_08705.CPHierDef

import Mathlib.Tactic.Linarith

/-!
# Critical Binary Tree `T_C`, Bridge Bounds, and Pattern Preorder Codes

Formalizes the GMT88 critical-node decomposition and small-pattern preorder encoding for Section 4.2
of `arXiv:1704.08705`:

* `m`-critical nodes (`IsMCritical`), exact subtree counting (`critInSubtree_card_le`), and closure
  of `critCore` under pairwise `lca`.
* The augmented critical vertex set `critAugVerts`, leaf set `critLeaves`, equality
  `inducedVerts (critLeaves m) = critAugVerts m`, and the induced binary tree `critTree`.
* The bridge size bound (`edgeRegion_critTree_card_lt`): every `EdgeRegion` of `critTree` has
  `< m` nodes.
* Preorder encoding (`preorderCode`) of patterns of size `≤ m` and isomorphism theorem
  (`preorderCodeAux_prefix_iso`).
-/

public section

namespace Papers.arxiv_1704_08705

namespace KOrderedTree

variable {n : ℕ} {A : Type*}

/-! ### Subtree sizes and `m`-critical nodes -/

/-- Size `|T[v]|` of the subtree rooted at `v`. -/
noncomputable def subtreeSize (T : KOrderedTree 2 A n) (v : Fin n) : ℕ :=
  (Pattern.subtree v).size T

theorem subtreeSize_eq_card (T : KOrderedTree 2 A n) (v : Fin n) :
    T.subtreeSize v = ((Pattern.subtree v).coveredSet T).card := by
  exact Pattern.size_eq_card T (.subtree v)

theorem subtreeSize_le (T : KOrderedTree 2 A n) (v : Fin n) : T.subtreeSize v ≤ n := by
  simpa [subtreeSize_eq_card, Fintype.card_fin] using
    Finset.card_le_univ ((Pattern.subtree v).coveredSet T)

theorem subtreeSize_pos (T : KOrderedTree 2 A n) (v : Fin n) : 0 < T.subtreeSize v :=
  Pattern.size_pos (p := .subtree v) trivial

theorem subtreeSize_of_leaf (T : KOrderedTree 2 A n) {v : Fin n} (hl : T.IsLeaf v) :
    T.subtreeSize v = 1 := by
  have hcov : (Pattern.subtree v).coveredSet T = {v} := by
    ext x
    simp only [Pattern.mem_coveredSet, Pattern.covers_subtree, Finset.mem_singleton]
    exact ⟨fun h => T.eq_of_leaf_anc hl h, fun h => h ▸ T.anc_refl v⟩
  rw [subtreeSize, Pattern.size_eq_card, hcov, Finset.card_singleton]

theorem subtreeSize_eq_add_children (T : KOrderedTree 2 A n) {v c₀ c₁ : Fin n}
    (h0 : T.succ v 0 = some c₀) (h1 : T.succ v 1 = some c₁) :
    T.subtreeSize v = 1 + T.subtreeSize c₀ + T.subtreeSize c₁ := by
  classical
  have hunion : (Pattern.subtree v).coveredSet T =
      insert v ((Pattern.subtree c₀).coveredSet T ∪ (Pattern.subtree c₁).coveredSet T) := by
    ext x
    simp only [Pattern.mem_coveredSet, Pattern.covers_subtree, Finset.mem_insert, Finset.mem_union]
    constructor
    · exact T.anc_cases_fullBinary h0 h1
    · rintro (rfl | h | h)
      · exact T.anc_refl x
      · exact T.anc_trans (Relation.ReflTransGen.single ⟨0, h0⟩) h
      · exact T.anc_trans (Relation.ReflTransGen.single ⟨1, h1⟩) h
  have hdisj01 : Disjoint ((Pattern.subtree c₀).coveredSet T) ((Pattern.subtree c₁).coveredSet T)
    := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rw [Pattern.mem_coveredSet] at hx0 hx1
    exact T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) h0 h1 hx0 hx1
  have hv_not : v ∉ (Pattern.subtree c₀).coveredSet T ∪ (Pattern.subtree c₁).coveredSet T := by
    simp only [Finset.mem_union, Pattern.mem_coveredSet, Pattern.covers_subtree, not_or]
    exact ⟨fun h => T.acyclic v (Relation.TransGen.head' ⟨0, h0⟩ h),
      fun h => T.acyclic v (Relation.TransGen.head' ⟨1, h1⟩ h)⟩
  rw [subtreeSize, subtreeSize, subtreeSize, Pattern.size_eq_card, Pattern.size_eq_card,
    Pattern.size_eq_card, hunion, Finset.card_insert_of_notMem hv_not,
    Finset.card_union_of_disjoint hdisj01]
  omega

theorem subtreeSize_mono (T : KOrderedTree 2 A n) {u v : Fin n} (h : T.Anc u v) :
    T.subtreeSize v ≤ T.subtreeSize u := by
  rw [subtreeSize, subtreeSize, Pattern.size_eq_card, Pattern.size_eq_card]
  apply Finset.card_le_card
  intro x hx
  rw [Pattern.mem_coveredSet] at hx ⊢
  exact T.anc_trans h hx

theorem subtreeSize_root (T : KOrderedTree 2 A n) : T.subtreeSize T.root = n := by
  have hcov : (Pattern.subtree T.root).coveredSet T = Finset.univ := by
    ext x; simp [Pattern.mem_coveredSet, Pattern.covers_subtree, T.root_anc x]
  rw [subtreeSize, Pattern.size_eq_card, hcov, Finset.card_univ, Fintype.card_fin]

/-- Quotient `⌈|T[v]| / m⌉ - 1 = (|T[v]| - 1) / m` governing `m`-criticality. -/
noncomputable def critRank (T : KOrderedTree 2 A n) (m : ℕ) (v : Fin n) : ℕ :=
  (T.subtreeSize v - 1) / m

theorem critRank_eq_div (T : KOrderedTree 2 A n) (m : ℕ) (v : Fin n) :
    T.critRank m v = (T.subtreeSize v - 1) / m := by rfl

/-- A node `v` is `m`-critical if it is an internal node and `⌈|T[c]| / m⌉ < ⌈|T[v]| / m⌉` for
every child `c` of `v` (Section 4.2, [GMT88]). -/
@[expose] def IsMCritical (T : KOrderedTree 2 A n) (m : ℕ) (v : Fin n) : Prop :=
  ¬ T.IsLeaf v ∧ ∀ d c, T.succ v d = some c → T.critRank m c < T.critRank m v

theorem isMCritical_iff (T : KOrderedTree 2 A n) (m : ℕ) (v : Fin n) :
    T.IsMCritical m v ↔
      ¬ T.IsLeaf v ∧ ∀ d c, T.succ v d = some c → T.critRank m c < T.critRank m v := by rfl

/-- Finset of all `m`-critical nodes in `T`. -/
noncomputable def critSet (T : KOrderedTree 2 A n) (m : ℕ) : Finset (Fin n) :=
  let _ := Classical.decPred (T.IsMCritical m)
  Finset.univ.filter (T.IsMCritical m)

theorem mem_critSet {T : KOrderedTree 2 A n} {m : ℕ} {v : Fin n} :
    v ∈ T.critSet m ↔ T.IsMCritical m v := by
  classical simp [critSet]

/-- Finset of all `m`-critical descendants of `v`. -/
noncomputable def critInSubtree (T : KOrderedTree 2 A n) (m : ℕ) (v : Fin n) : Finset (Fin n) :=
  let _ := Classical.decPred fun u => T.Anc v u ∧ T.IsMCritical m u
  Finset.univ.filter fun u => T.Anc v u ∧ T.IsMCritical m u

theorem mem_critInSubtree {T : KOrderedTree 2 A n} {m : ℕ} {v u : Fin n} :
    u ∈ T.critInSubtree m v ↔ T.Anc v u ∧ T.IsMCritical m u := by
  classical simp [critInSubtree]

theorem critRank_mono (T : KOrderedTree 2 A n) (m : ℕ) {u v : Fin n} (h : T.Anc u v) :
    T.critRank m v ≤ T.critRank m u :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (T.subtreeSize_mono h) 1)

theorem critRank_add_le_parent (T : KOrderedTree 2 A n) {m : ℕ} (hm : 0 < m)
    {v c₀ c₁ : Fin n} (h0 : T.succ v 0 = some c₀) (h1 : T.succ v 1 = some c₁) :
    T.critRank m c₀ + T.critRank m c₁ ≤ T.critRank m v := by
  have hs := T.subtreeSize_eq_add_children h0 h1
  have hpos0 := T.subtreeSize_pos c₀
  have hpos1 := T.subtreeSize_pos c₁
  have hle0 : T.critRank m c₀ * m ≤ T.subtreeSize c₀ - 1 := Nat.div_mul_le_self _ _
  have hle1 : T.critRank m c₁ * m ≤ T.subtreeSize c₁ - 1 := Nat.div_mul_le_self _ _
  have hmul : (T.critRank m c₀ + T.critRank m c₁) * m ≤ T.subtreeSize v - 1 := by
    rw [Nat.add_mul]; omega
  exact (Nat.le_div_iff_mul_le hm).mpr hmul

/-- Exact GMT88 counting bound on `m`-critical nodes in any subtree `T[v]`. -/
theorem critInSubtree_card_le (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {m : ℕ} (hm : 0 < m) (v : Fin n) :
    (T.critInSubtree m v).card ≤
      if T.critRank m v = 0 then 0 else 2 * T.critRank m v - 1 := by
  classical
  have hwf := T.isAcyclic_iff_wf.mp T.acyclic
  induction v using hwf.induction with
  | h v ih =>
      by_cases hl : T.IsLeaf v
      · have hq : T.critRank m v = 0 := by simp [critRank, T.subtreeSize_of_leaf hl]
        have hemp : T.critInSubtree m v = ∅ := by
          ext u
          simp only [mem_critInSubtree, Finset.notMem_empty, iff_false, not_and]
          intro hvu hcr
          exact hcr.1 (T.eq_of_leaf_anc hl hvu ▸ hl)
        simp [hq, hemp]
      · obtain ⟨c₀, c₁, h0, h1⟩ := T.exists_children_of_not_leaf hFB hl
        have ih0 := ih c₀ ⟨0, h0⟩
        have ih1 := ih c₁ ⟨1, h1⟩
        have hdisj : Disjoint (T.critInSubtree m c₀) (T.critInSubtree m c₁) := by
          rw [Finset.disjoint_left]
          intro u hu0 hu1
          exact T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) h0 h1
            (mem_critInSubtree.mp hu0).1 (mem_critInSubtree.mp hu1).1
        have hv_not : v ∉ T.critInSubtree m c₀ ∪ T.critInSubtree m c₁ := by
          simp only [Finset.mem_union, mem_critInSubtree, not_or]
          exact ⟨fun h => T.acyclic v (Relation.TransGen.head' ⟨0, h0⟩ h.1),
            fun h => T.acyclic v (Relation.TransGen.head' ⟨1, h1⟩ h.1)⟩
        have hsum := T.critRank_add_le_parent hm h0 h1
        have hq0_le : T.critRank m c₀ ≤ T.critRank m v :=
          T.critRank_mono m (Relation.ReflTransGen.single ⟨0, h0⟩)
        have hq1_le : T.critRank m c₁ ≤ T.critRank m v :=
          T.critRank_mono m (Relation.ReflTransGen.single ⟨1, h1⟩)
        by_cases hcr : T.IsMCritical m v
        · have hunion : T.critInSubtree m v =
              insert v (T.critInSubtree m c₀ ∪ T.critInSubtree m c₁) := by
            ext u
            simp only [mem_critInSubtree, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨hvu, hucr⟩
              rcases T.anc_cases_fullBinary h0 h1 hvu with rfl | hc0 | hc1
              · exact Or.inl rfl
              · exact Or.inr (Or.inl ⟨hc0, hucr⟩)
              · exact Or.inr (Or.inr ⟨hc1, hucr⟩)
            · rintro (rfl | ⟨hc0, hucr⟩ | ⟨hc1, hucr⟩)
              · exact ⟨T.anc_refl u, hcr⟩
              · exact ⟨T.anc_trans (Relation.ReflTransGen.single ⟨0, h0⟩) hc0, hucr⟩
              · exact ⟨T.anc_trans (Relation.ReflTransGen.single ⟨1, h1⟩) hc1, hucr⟩
          rw [hunion, Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj]
          have hlt0 := hcr.2 0 c₀ h0
          have hlt1 := hcr.2 1 c₁ h1
          split_ifs at ih0 ih1 ⊢ <;> omega
        · have hunion : T.critInSubtree m v =
              T.critInSubtree m c₀ ∪ T.critInSubtree m c₁ := by
            ext u
            simp only [mem_critInSubtree, Finset.mem_union]
            constructor
            · rintro ⟨hvu, hucr⟩
              rcases T.anc_cases_fullBinary h0 h1 hvu with rfl | hc0 | hc1
              · exact absurd hucr hcr
              · exact Or.inl ⟨hc0, hucr⟩
              · exact Or.inr ⟨hc1, hucr⟩
            · rintro (⟨hc0, hucr⟩ | ⟨hc1, hucr⟩)
              · exact ⟨T.anc_trans (Relation.ReflTransGen.single ⟨0, h0⟩) hc0, hucr⟩
              · exact ⟨T.anc_trans (Relation.ReflTransGen.single ⟨1, h1⟩) hc1, hucr⟩
          rw [hunion, Finset.card_union_of_disjoint hdisj]
          split_ifs at ih0 ih1 ⊢ <;> omega

theorem critSet_card_le (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) {m : ℕ} (hm : 0 < m) :
    (T.critSet m).card ≤ 2 * ((n - 1) / m) := by
  have heq : T.critSet m = T.critInSubtree m T.root := by
    ext v; simp [mem_critSet, mem_critInSubtree, T.root_anc v]
  rw [heq]
  have h := T.critInSubtree_card_le hFB hm T.root
  simp only [critRank, T.subtreeSize_root] at h
  split_ifs at h <;> omega

/-- Every subtree with `critRank m v > 0` contains an `m`-critical node. -/
theorem exists_crit_of_critRank_pos (T : KOrderedTree 2 A n) (_hFB : T.IsFullBinary)
    {m : ℕ} {v : Fin n} (hpos : 0 < T.critRank m v) :
    ∃ u ∈ T.critSet m, T.Anc v u := by
  have hwf := T.isAcyclic_iff_wf.mp T.acyclic
  induction v using hwf.induction with
  | h v ih =>
      have hnl : ¬ T.IsLeaf v := fun hl => by
        simp [critRank, T.subtreeSize_of_leaf hl] at hpos
      by_cases hcr : T.IsMCritical m v
      · exact ⟨v, mem_critSet.mpr hcr, T.anc_refl v⟩
      · simp only [IsMCritical, hnl, not_false_eq_true, true_and, not_forall, not_lt] at hcr
        obtain ⟨d, c, hdc, hle⟩ := hcr
        obtain ⟨u, hu, hcu⟩ := ih c ⟨d, hdc⟩ (lt_of_lt_of_le hpos hle)
        exact ⟨u, hu, T.anc_trans (Relation.ReflTransGen.single ⟨d, hdc⟩) hcu⟩

/-! ### Augmented critical tree `T_C` and bridge size bound -/

/-- Core critical set `C_core = {T.root} ∪ critSet m`. -/
noncomputable def critCore (T : KOrderedTree 2 A n) (m : ℕ) : Finset (Fin n) :=
  insert T.root (T.critSet m)

theorem mem_critCore {T : KOrderedTree 2 A n} {m : ℕ} {v : Fin n} :
    v ∈ T.critCore m ↔ v = T.root ∨ T.IsMCritical m v := by
  simp only [critCore, Finset.mem_insert, mem_critSet]

theorem lca_mem_critCore (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) {m : ℕ} (hm : 0 < m)
    {u v : Fin n} (hu : u ∈ T.critCore m) (hv : v ∈ T.critCore m) :
    T.lca u v ∈ T.critCore m := by
  by_cases huv : T.Anc u v
  · have : T.lca u v = u :=
      T.anc_antisymm (T.lca_anc_left u v) (T.anc_lca_of_anc (T.anc_refl u) huv)
    rwa [this]
  · by_cases hvu : T.Anc v u
    · have : T.lca u v = v :=
        T.anc_antisymm (T.lca_anc_right u v) (T.anc_lca_of_anc hvu (T.anc_refl v))
      rwa [this]
    · have hucr : T.IsMCritical m u := by
        rcases Finset.mem_insert.mp hu with rfl | h
        · exact absurd (T.root_anc v) huv
        · exact mem_critSet.mp h
      have hvcr : T.IsMCritical m v := by
        rcases Finset.mem_insert.mp hv with rfl | h
        · exact absurd (T.root_anc u) hvu
        · exact mem_critSet.mp h
      obtain ⟨i, j, ci, cj, hij, hi, hj, hci, hcj⟩ := T.lca_splits_of_incomp huv hvu
      have hnl : ¬ T.IsLeaf (T.lca u v) := fun hl => by rw [hl i] at hi; cases hi
      obtain ⟨c₀, c₁, h0, h1⟩ := T.exists_children_of_not_leaf hFB hnl
      have hu_pos : 0 < T.critRank m u := by
        obtain ⟨u0, _, hu0, _⟩ := T.exists_children_of_not_leaf hFB hucr.1
        have := hucr.2 0 u0 hu0; omega
      have hv_pos : 0 < T.critRank m v := by
        obtain ⟨v0, _, hv0, _⟩ := T.exists_children_of_not_leaf hFB hvcr.1
        have := hvcr.2 0 v0 hv0; omega
      have hpos0 : 0 < T.critRank m c₀ := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact lt_of_lt_of_le hu_pos (T.critRank_mono m (Option.some.inj (hi.symm.trans h0) ▸ hci))
        · exact lt_of_lt_of_le hv_pos (T.critRank_mono m (Option.some.inj (hj.symm.trans h0) ▸ hcj))
        · exact absurd rfl hij
      have hpos1 : 0 < T.critRank m c₁ := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact lt_of_lt_of_le hv_pos (T.critRank_mono m (Option.some.inj (hj.symm.trans h1) ▸ hcj))
        · exact lt_of_lt_of_le hu_pos (T.critRank_mono m (Option.some.inj (hi.symm.trans h1) ▸ hci))
        · exact absurd rfl hij
      have hsum := T.critRank_add_le_parent hm h0 h1
      refine Finset.mem_insert_of_mem (mem_critSet.mpr ⟨hnl, fun d c hdc => ?_⟩)
      fin_cases d
      · rw [Option.some.inj (hdc.symm.trans h0)]; omega
      · rw [Option.some.inj (hdc.symm.trans h1)]; omega

/-- Predicate selecting the `Fin`-smallest leaf in `T[c]` whenever `v ∈ critCore m`,
`T.succ v d = some c`, and `T[c]` contains no node of `critCore m` (Section 4.2). -/
@[expose] def IsCritAuxLeaf (T : KOrderedTree 2 A n) (m : ℕ) (l : Fin n) : Prop :=
  T.IsLeaf l ∧ ∃ v ∈ T.critCore m, ∃ d c, T.succ v d = some c ∧ T.Anc c l ∧
    (∀ u ∈ T.critCore m, ¬ T.Anc c u) ∧ (∀ l', T.IsLeaf l' → T.Anc c l' → l ≤ l')

theorem isCritAuxLeaf_iff (T : KOrderedTree 2 A n) (m : ℕ) (l : Fin n) :
    T.IsCritAuxLeaf m l ↔
      T.IsLeaf l ∧ ∃ v ∈ T.critCore m, ∃ d c, T.succ v d = some c ∧ T.Anc c l ∧
        (∀ u ∈ T.critCore m, ¬ T.Anc c u) ∧ (∀ l', T.IsLeaf l' → T.Anc c l' → l ≤ l') := by rfl

/-- Auxiliary leaves added to `critCore m`. -/
noncomputable def critAuxLeaves (T : KOrderedTree 2 A n) (m : ℕ) : Finset (Fin n) :=
  let _ := Classical.decPred (T.IsCritAuxLeaf m)
  Finset.univ.filter (T.IsCritAuxLeaf m)

theorem mem_critAuxLeaves {T : KOrderedTree 2 A n} {m : ℕ} {l : Fin n} :
    l ∈ T.critAuxLeaves m ↔ T.IsCritAuxLeaf m l := by
  classical simp [critAuxLeaves]

/-- Augmented vertex set `C = critCore m ∪ critAuxLeaves m` of `T_C`. -/
noncomputable def critAugVerts (T : KOrderedTree 2 A n) (m : ℕ) : Finset (Fin n) :=
  T.critCore m ∪ T.critAuxLeaves m

theorem mem_critAugVerts {T : KOrderedTree 2 A n} {m : ℕ} {v : Fin n} :
    v ∈ T.critAugVerts m ↔ v ∈ T.critCore m ∨ T.IsCritAuxLeaf m v := by
  simp only [critAugVerts, Finset.mem_union, mem_critAuxLeaves]

/-- Leaf set `L_C = C ∩ T.leaves` generating `T_C`. -/
noncomputable def critLeaves (T : KOrderedTree 2 A n) (m : ℕ) : Finset (Fin n) :=
  let _ := Classical.decPred T.IsLeaf
  (T.critAugVerts m).filter T.IsLeaf

theorem mem_critLeaves {T : KOrderedTree 2 A n} {m : ℕ} {l : Fin n} :
    l ∈ T.critLeaves m ↔ l ∈ T.critAugVerts m ∧ T.IsLeaf l := by
  classical simp [critLeaves]

theorem critLeaves_sub_leaves (T : KOrderedTree 2 A n) (m : ℕ) :
    ∀ l ∈ T.critLeaves m, T.IsLeaf l := fun _ hl => (mem_critLeaves.mp hl).2

theorem critAuxLeaves_card_le (T : KOrderedTree 2 A n) (m : ℕ) :
    (T.critAuxLeaves m).card ≤ 2 * (T.critCore m).card := by
  classical
  have hex : ∀ l ∈ T.critAuxLeaves m, ∃ p : Fin n × Fin 2,
      p.1 ∈ T.critCore m ∧ ∃ c, T.succ p.1 p.2 = some c ∧ T.Anc c l ∧
        (∀ l', T.IsLeaf l' → T.Anc c l' → l ≤ l') := by
    intro l hl
    obtain ⟨_, v, hv, d, c, hvdc, hcl, _, hmin⟩ := mem_critAuxLeaves.mp hl
    exact ⟨(v, d), hv, c, hvdc, hcl, hmin⟩
  choose f hfv hfc using hex
  have hinj : Set.InjOn (fun l => if hl : l ∈ T.critAuxLeaves m then f l hl else (T.root, 0))
      (T.critAuxLeaves m : Set (Fin n)) := by
    intro l₁ hl1 l₂ hl2 heq
    have h1 : l₁ ∈ T.critAuxLeaves m := hl1
    have h2 : l₂ ∈ T.critAuxLeaves m := hl2
    simp only [h1, h2, ↓reduceDIte] at heq
    obtain ⟨c₁, hc1, hcl1, hmin1⟩ := hfc l₁ h1
    obtain ⟨c₂, hc2, hcl2, hmin2⟩ := hfc l₂ h2
    rw [heq] at hc1
    have hc : c₁ = c₂ := Option.some.inj (hc1.symm.trans hc2)
    subst hc
    exact le_antisymm (hmin1 l₂ (mem_critAuxLeaves.mp h2).1 hcl2)
      (hmin2 l₁ (mem_critAuxLeaves.mp h1).1 hcl1)
  have hmap : ∀ l ∈ T.critAuxLeaves m,
      (if hl : l ∈ T.critAuxLeaves m then f l hl else (T.root, 0)) ∈
        T.critCore m ×ˢ (Finset.univ : Finset (Fin 2)) := by
    intro l hl
    simp only [hl, ↓reduceDIte, Finset.mem_product, Finset.mem_univ, and_true]
    exact hfv l hl
  calc (T.critAuxLeaves m).card
      ≤ (T.critCore m ×ˢ (Finset.univ : Finset (Fin 2))).card :=
        Finset.card_le_card_of_injOn _ hmap hinj
    _ = 2 * (T.critCore m).card := by simp [Finset.card_product, mul_comm]

theorem critAugVerts_card_le (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {m : ℕ} (hm : 0 < m) :
    (T.critAugVerts m).card ≤ 3 + 6 * ((n - 1) / m) := by
  have hcore : (T.critCore m).card ≤ 1 + 2 * ((n - 1) / m) := by
    unfold critCore
    have h1 := Finset.card_insert_le T.root (T.critSet m)
    have h2 := T.critSet_card_le hFB hm
    omega
  have haux := T.critAuxLeaves_card_le m
  have hunion : (T.critAugVerts m).card ≤ (T.critCore m).card + (T.critAuxLeaves m).card :=
    Finset.card_union_le _ _
  omega

/-- Every subtree `T[c]` rooted at a child of `v ∈ critCore m` contains a leaf in `critLeaves m`. -/
private theorem exists_critLeaf_in_subtree (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    (m : ℕ) {v : Fin n} (hv : v ∈ T.critCore m) {d : Fin 2} {c : Fin n}
    (hvdc : T.succ v d = some c) :
    ∃ l ∈ T.critLeaves m, T.Anc c l := by
  classical
  let S := (T.critCore m).filter fun u => T.Anc c u
  by_cases hS : S.Nonempty
  · let score : Fin n → ℕ := fun u => (Finset.univ.filter fun z => T.Anc z u).card
    obtain ⟨u, huS, humax⟩ := S.exists_max_image score hS
    obtain ⟨huC, hcu⟩ := Finset.mem_filter.mp huS
    by_cases hul : T.IsLeaf u
    · exact ⟨u, mem_critLeaves.mpr ⟨Finset.mem_union_left _ huC, hul⟩, hcu⟩
    · obtain ⟨u₀, _, hu0, _⟩ := T.exists_children_of_not_leaf hFB hul
      have hno : ∀ w ∈ T.critCore m, ¬ T.Anc u₀ w := by
        intro w hwC hu0w
        have hcw : T.Anc c w :=
          T.anc_trans hcu (T.anc_trans (Relation.ReflTransGen.single ⟨0, hu0⟩) hu0w)
        have hle := humax w (Finset.mem_filter.mpr ⟨hwC, hcw⟩)
        have huw : T.ProperAnc u w := T.properAnc_of_edge_anc ⟨0, hu0⟩ hu0w
        have hlt : score u < score w := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact T.anc_trans hz (Relation.TransGen.to_reflTransGen huw), fun heq => by
            have hm : w ∈ Finset.univ.filter fun z => T.Anc z w := by simp [T.anc_refl]
            rw [← heq] at hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            exact T.acyclic u (T.properAnc_of_properAnc_of_anc huw hm)⟩
        omega
      let L0 := Finset.univ.filter fun l : Fin n => T.IsLeaf l ∧ T.Anc u₀ l
      have hL0ne : L0.Nonempty := by
        obtain ⟨l, hal, hll⟩ := T.exists_leaf_descendant u₀
        exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hll, hal⟩⟩
      let l := L0.min' hL0ne
      have hl_mem := Finset.mem_filter.mp (L0.min'_mem hL0ne)
      have hl_aux : T.IsCritAuxLeaf m l :=
        ⟨hl_mem.2.1, u, huC, 0, u₀, hu0, hl_mem.2.2, hno, fun l' hl' hu0l' =>
          L0.min'_le l' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl', hu0l'⟩)⟩
      exact ⟨l, mem_critLeaves.mpr ⟨Finset.mem_union_right _ (mem_critAuxLeaves.mpr hl_aux),
        hl_mem.2.1⟩,
        T.anc_trans hcu (T.anc_trans (Relation.ReflTransGen.single ⟨0, hu0⟩) hl_mem.2.2)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hno : ∀ u ∈ T.critCore m, ¬ T.Anc c u := fun u hu hcu => by
      have : u ∈ S := Finset.mem_filter.mpr ⟨hu, hcu⟩
      rw [hS] at this; exact Finset.notMem_empty _ this
    let Lc := Finset.univ.filter fun l : Fin n => T.IsLeaf l ∧ T.Anc c l
    have hLcne : Lc.Nonempty := by
      obtain ⟨l, hal, hll⟩ := T.exists_leaf_descendant c
      exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hll, hal⟩⟩
    let l := Lc.min' hLcne
    have hl_mem := Finset.mem_filter.mp (Lc.min'_mem hLcne)
    have hl_aux : T.IsCritAuxLeaf m l :=
      ⟨hl_mem.2.1, v, hv, d, c, hvdc, hl_mem.2.2, hno, fun l' hl' hcl' =>
        Lc.min'_le l' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl', hcl'⟩)⟩
    exact ⟨l, mem_critLeaves.mpr ⟨Finset.mem_union_right _ (mem_critAuxLeaves.mpr hl_aux),
      hl_mem.2.1⟩, hl_mem.2.2⟩

theorem critLeaves_nonempty (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) (m : ℕ) :
    (T.critLeaves m).Nonempty := by
  by_cases hrl : T.IsLeaf T.root
  · exact ⟨T.root, mem_critLeaves.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _), hrl⟩⟩
  · obtain ⟨c₀, _, h0, _⟩ := T.exists_children_of_not_leaf hFB hrl
    obtain ⟨l, hl, _⟩ := T.exists_critLeaf_in_subtree hFB m (Finset.mem_insert_self _ _) h0
    exact ⟨l, hl⟩

/-- Key structural identity: the LCA-induced vertices of `critLeaves m` coincide with
`critAugVerts m`. -/
theorem inducedVerts_critLeaves_eq (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {m : ℕ} (hm : 0 < m) :
    T.inducedVerts (T.critLeaves m) = T.critAugVerts m := by
  ext u
  rw [mem_inducedVerts]
  constructor
  · rintro (huL | ⟨c₀, c₁, h0, h1, ⟨l₀, hl0, ha0⟩, ⟨l₁, hl1, ha1⟩⟩)
    · exact (mem_critLeaves.mp huL).1
    · -- Helper: extract either `u ∈ critCore m` or a node `v ∈ critCore m ∩ T[c_d]` or a parent
      -- `v ∈ critCore m` with `T.ProperAnc v u` whose child `c'` has `T[c'] ∩ critCore m = ∅`.
      have hside : ∀ (d : Fin 2) (cd ld : Fin n),
          T.succ u d = some cd → ld ∈ T.critLeaves m → T.Anc cd ld →
          (u ∈ T.critCore m) ∨ (∃ v ∈ T.critCore m, T.Anc cd v) ∨
          (∃ v ∈ T.critCore m, ∃ d' c', T.succ v d' = some c' ∧ T.Anc c' u ∧
            (∀ w ∈ T.critCore m, ¬ T.Anc c' w) ∧
            (∀ l', T.IsLeaf l' → T.Anc c' l' → ld ≤ l')) := by
        intro d cd ld hcd hld hacd
        rcases Finset.mem_union.mp (mem_critLeaves.mp hld).1 with hC | hAux
        · exact Or.inr (Or.inl ⟨ld, hC, hacd⟩)
        · obtain ⟨_, v, hvC, d', c', hvdc', hc'l, hno, hmin⟩ := mem_critAuxLeaves.mp hAux
          have hul : T.Anc u ld := T.anc_trans (Relation.ReflTransGen.single ⟨d, hcd⟩) hacd
          have hvl : T.Anc v ld := T.anc_trans (Relation.ReflTransGen.single ⟨d', hvdc'⟩) hc'l
          rcases T.anc_total_of_anc hul hvl with huv | hvu
          · rcases Relation.reflTransGen_iff_eq_or_transGen.mp huv with rfl | hpa
            · exact Or.inl hvC
            · obtain ⟨r, cr, hr, hcrv⟩ := T.exists_first_child_of_properAnc hpa
              have hrc := T.first_child_unique hr hcd (T.anc_trans hcrv hvl) hacd
              exact Or.inr (Or.inl ⟨v, hvC, hrc.2 ▸ hcrv⟩)
          · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hvu with rfl | hpa
            · exact Or.inl hvC
            · obtain ⟨r, cr, hr, hcru⟩ := T.exists_first_child_of_properAnc hpa
              have hrc := T.first_child_unique hr hvdc' (T.anc_trans hcru hul) hc'l
              exact Or.inr (Or.inr ⟨v, hvC, d', c', hvdc', hrc.2 ▸ hcru, hno, hmin⟩)
      rcases hside 0 c₀ l₀ h0 hl0 ha0 with huC | ⟨v₀, hv0C, hc0v0⟩ | ⟨v₀, hv0C, d₀, c₀', h0', hc0'u,
          hno0, hmin0⟩
      · exact Finset.mem_union_left _ huC
      · rcases hside 1 c₁ l₁ h1 hl1 ha1 with huC | ⟨v₁, hv1C, hc1v1⟩ | ⟨v₁, _, _, c₁', _, hc1'u,
            hno1, _⟩
        · exact Finset.mem_union_left _ huC
        · have hlca_eq : T.lca v₀ v₁ = u := by
            have huv0 : T.Anc u v₀ := T.anc_trans (Relation.ReflTransGen.single ⟨0, h0⟩) hc0v0
            have huv1 : T.Anc u v₁ := T.anc_trans (Relation.ReflTransGen.single ⟨1, h1⟩) hc1v1
            have hul := T.anc_lca_of_anc huv0 huv1
            rcases Relation.reflTransGen_iff_eq_or_transGen.mp hul with rfl | hpa
            · rfl
            · obtain ⟨r, cr, hr, hcrl⟩ := T.exists_first_child_of_properAnc hpa
              have h1' := (T.first_child_unique hr h0
                (T.anc_trans hcrl (T.lca_anc_left v₀ v₁)) hc0v0).1
              have h2' := (T.first_child_unique hr h1
                (T.anc_trans hcrl (T.lca_anc_right v₀ v₁)) hc1v1).1
              exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (h1'.symm.trans h2'))
          rw [← hlca_eq]
          exact Finset.mem_union_left _ (T.lca_mem_critCore hFB hm hv0C hv1C)
        · exact False.elim (hno1 v₀ hv0C
            (T.anc_trans hc1'u (T.anc_trans (Relation.ReflTransGen.single ⟨0, h0⟩) hc0v0)))
      · rcases hside 1 c₁ l₁ h1 hl1 ha1 with huC | ⟨v₁, hv1C, hc1v1⟩ | ⟨v₁, hv1C, d₁, c₁', h1',
        hc1'u,
            hno1, hmin1⟩
        · exact Finset.mem_union_left _ huC
        · exact False.elim (hno0 v₁ hv1C
            (T.anc_trans hc0'u (T.anc_trans (Relation.ReflTransGen.single ⟨1, h1⟩) hc1v1)))
        · -- Both `c₀'` and `c₁'` are ancestors of `u` and contain no node of `critCore m`, so
          -- `v₀ = v₁` and `c₀' = c₁'`, forcing `l₀ = l₁`, contradiction.
          have hv0u : T.ProperAnc v₀ u := T.properAnc_of_edge_anc ⟨d₀, h0'⟩ hc0'u
          have hv1u : T.ProperAnc v₁ u := T.properAnc_of_edge_anc ⟨d₁, h1'⟩ hc1'u
          have hv01 : v₀ = v₁ := by
            rcases T.anc_total_of_anc (Relation.TransGen.to_reflTransGen hv0u)
                (Relation.TransGen.to_reflTransGen hv1u) with hle | hle
            · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hle with rfl | hpa
              · rfl
              · obtain ⟨r, cr, hr, hcrv1⟩ := T.exists_first_child_of_properAnc hpa
                have hrc := T.first_child_unique hr h0'
                  (T.anc_trans hcrv1 (Relation.TransGen.to_reflTransGen hv1u)) hc0'u
                exact False.elim (hno0 v₁ hv1C (hrc.2 ▸ hcrv1))
            · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hle with rfl | hpa
              · rfl
              · obtain ⟨r, cr, hr, hcrv0⟩ := T.exists_first_child_of_properAnc hpa
                have hrc := T.first_child_unique hr h1'
                  (T.anc_trans hcrv0 (Relation.TransGen.to_reflTransGen hv0u)) hc1'u
                exact False.elim (hno1 v₀ hv0C (hrc.2 ▸ hcrv0))
          subst hv01
          have hc'eq : c₀' = c₁' := (T.first_child_unique h0' h1' hc0'u hc1'u).2
          subst hc'eq
          have hl01 : l₀ = l₁ := le_antisymm
            (hmin0 l₁ (mem_critLeaves.mp hl1).2
              (T.anc_trans hc0'u (T.anc_trans (Relation.ReflTransGen.single ⟨1, h1⟩) ha1)))
            (hmin1 l₀ (mem_critLeaves.mp hl0).2
              (T.anc_trans hc0'u (T.anc_trans (Relation.ReflTransGen.single ⟨0, h0⟩) ha0)))
          exact False.elim (T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) h0 h1 ha0
            (hl01 ▸ ha1))
  · intro hu
    by_cases hul : T.IsLeaf u
    · exact Or.inl (mem_critLeaves.mpr ⟨hu, hul⟩)
    · have huC : u ∈ T.critCore m := (Finset.mem_union.mp hu).resolve_right fun haux =>
        hul (mem_critAuxLeaves.mp haux).1
      obtain ⟨c₀, c₁, h0, h1⟩ := T.exists_children_of_not_leaf hFB hul
      exact Or.inr ⟨c₀, c₁, h0, h1, T.exists_critLeaf_in_subtree hFB m huC h0,
        T.exists_critLeaf_in_subtree hFB m huC h1⟩

theorem root_mem_inducedVerts_critLeaves (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {m : ℕ} (hm : 0 < m) :
    T.root ∈ T.inducedVerts (T.critLeaves m) := by
  rw [T.inducedVerts_critLeaves_eq hFB hm]
  exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)

/-- The induced critical binary tree `T_C` on `critAugVerts m`. -/
@[expose] noncomputable def critTree (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) (m : ℕ) :
    KOrderedTree 2 A (T.inducedVerts (T.critLeaves m)).card :=
  T.inducedBinaryTree hFB (T.critLeaves m) (T.critLeaves_sub_leaves m)
    (T.critLeaves_nonempty hFB m)

theorem critTree_eq (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) (m : ℕ) :
    T.critTree hFB m = T.inducedBinaryTree hFB (T.critLeaves m) (T.critLeaves_sub_leaves m)
      (T.critLeaves_nonempty hFB m) := by rfl

theorem critTree_isFullBinary (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) (m : ℕ) :
    (T.critTree hFB m).IsFullBinary :=
  T.inducedBinaryTree_isFullBinary hFB (T.critLeaves_sub_leaves m) (T.critLeaves_nonempty hFB m)

/-- **Bridge Size Bound (`GMT88`)**: For every induced edge `(u, d, v)` of `T_C` with
`T.succ u d = some c`, `T.critRank m c = T.critRank m v` and `|EdgeRegion u d v| < m`. -/
theorem edgeRegion_critTree_card_lt (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {m : ℕ} (hm : 0 < m) {u v c : Fin n} {d : Fin 2}
    (hic : T.InducedChild (T.critLeaves m) u d v) (huc : T.succ u d = some c) :
    T.critRank m c = T.critRank m v ∧
    (@Finset.filter _ (T.EdgeRegion u d v) (Classical.decPred _) Finset.univ).card < m := by
  classical
  obtain ⟨_, _, c', hc', hc'v, hmin⟩ := hic
  have hc_eq : c' = c := Option.some.inj (hc'.symm.trans huc)
  subst c'
  have hrank : ∀ z, T.Anc c z → T.Anc z v → T.critRank m z = T.critRank m v := by
    have hwf := T.isAcyclic_iff_wf.mp T.acyclic
    intro z
    induction z using hwf.induction with
    | h z ih =>
        intro hcz hzv
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hzv with rfl | hpa
        · rfl
        · have hz_not_C : z ∉ T.critAugVerts m := fun hzC => by
            rw [← T.inducedVerts_critLeaves_eq hFB hm] at hzC
            exact T.acyclic z (T.properAnc_of_properAnc_of_anc hpa (hmin z hzC hcz))
          have hz_not_crit : ¬ T.IsMCritical m z := fun hcr =>
            hz_not_C (Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_critSet.mpr hcr)))
          obtain ⟨dz, z_on, hzon, hzon_v⟩ := T.exists_first_child_of_properAnc hpa
          have hznl : ¬ T.IsLeaf z := fun hl => by rw [hl dz] at hzon; cases hzon
          obtain ⟨z₀, z₁, hz0, hz1⟩ := T.exists_children_of_not_leaf hFB hznl
          have hsub_on : ∀ z_off, T.succ z (otherDir dz) = some z_off →
              T.critRank m z_off = 0 := by
            intro z_off hzoff
            by_contra hne0
            obtain ⟨w, hwC, hzw⟩ := T.exists_crit_of_critRank_pos hFB (Nat.pos_of_ne_zero hne0)
            have hwV : w ∈ T.inducedVerts (T.critLeaves m) := by
              rw [T.inducedVerts_critLeaves_eq hFB hm]
              exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hwC)
            have hcw : T.Anc c w := T.anc_trans hcz
              (T.anc_trans (Relation.ReflTransGen.single ⟨otherDir dz, hzoff⟩) hzw)
            have hvw := hmin w hwV hcw
            exact T.succ_anc_disjoint (by fin_cases dz <;> decide) hzon hzoff
              (T.anc_trans hzon_v hvw) hzw
          have hrec := ih z_on ⟨dz, hzon⟩
            (T.anc_trans hcz (Relation.ReflTransGen.single ⟨dz, hzon⟩)) hzon_v
          have hle_z : T.critRank m z_on ≤ T.critRank m z :=
            T.critRank_mono m (Relation.ReflTransGen.single ⟨dz, hzon⟩)
          have hge_z : T.critRank m z ≤ T.critRank m z_on := by
            by_cases h0 : T.critRank m z = 0
            · omega
            · simp only [IsMCritical, hznl, not_false_eq_true, true_and, not_forall,
                not_lt] at hz_not_crit
              obtain ⟨d', cd', hd', hge⟩ := hz_not_crit
              by_cases hdd : d' = dz
              · subst hdd
                rw [Option.some.inj (hd'.symm.trans hzon)] at hge
                exact hge
              · have hd_oth : d' = otherDir dz := by fin_cases dz <;> fin_cases d' <;> simp_all
                subst hd_oth
                have := hsub_on cd' hd'; omega
          omega
  have hrc : T.critRank m c = T.critRank m v := hrank c (T.anc_refl c) hc'v
  refine ⟨hrc, ?_⟩
  have hcov_eq : (Finset.univ.filter (T.EdgeRegion u d v)) =
      (Pattern.subtree c).coveredSet T \ (Pattern.subtree v).coveredSet T := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, KOrderedTree.edgeRegion_iff,
      Finset.mem_sdiff, Pattern.mem_coveredSet, Pattern.covers_subtree]
    exact ⟨fun ⟨c'', hc'', hcx, hnvx⟩ => ⟨Option.some.inj (hc''.symm.trans huc) ▸ hcx, hnvx⟩,
      fun ⟨hcx, hnvx⟩ => ⟨c, huc, hcx, hnvx⟩⟩
  have hsub : (Pattern.subtree v).coveredSet T ⊆ (Pattern.subtree c).coveredSet T := by
    intro x hx; rw [Pattern.mem_coveredSet] at hx ⊢; exact T.anc_trans hc'v hx
  have hcard : (Finset.univ.filter (T.EdgeRegion u d v)).card =
      T.subtreeSize c - T.subtreeSize v := by
    rw [hcov_eq, Finset.card_sdiff_of_subset hsub, subtreeSize, subtreeSize,
      Pattern.size_eq_card, Pattern.size_eq_card]
  rw [hcard]
  have hpos_v := T.subtreeSize_pos v
  have hpos_c := T.subtreeSize_pos c
  have hle_vc := T.subtreeSize_mono hc'v
  unfold critRank at hrc
  have hmod_c := Nat.div_add_mod (T.subtreeSize c - 1) m
  have hmod_v := Nat.div_add_mod (T.subtreeSize v - 1) m
  rw [hrc] at hmod_c
  have hlt_m := Nat.mod_lt (T.subtreeSize c - 1) hm
  omega

/-! ### Preorder encoding of small patterns and `PatternIso` classification -/

/-- Symbol emitted for each covered node of a binary pattern during preorder traversal:
`(labelProfile, leftChildKind, rightChildKind)` where child kind is `0` (no child in `T`),
`1` (hole of context pattern), or `2` (child covered by the pattern). -/
abbrev PatCodeSym (A : Type*) := (A → Bool) × Fin 3 × Fin 3

theorem card_patCodeSym (A : Type*) [Fintype A] [DecidableEq A] :
    Fintype.card (PatCodeSym A) = 2 ^ Fintype.card A * 9 := by
  simp only [PatCodeSym, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Child-kind tag of node `x` in direction `d` with respect to pattern `p`. -/
noncomputable def patChildKind (T : KOrderedTree 2 A n) (p : Pattern n) (x : Fin n)
    (d : Fin 2) : Fin 3 :=
  let _ := Classical.decPred (p.Covers T)
  match T.succ x d with
  | none => 0
  | some c => if p.Covers T c then 2 else 1

/-- If `x ∈ V[p]` has a child `c` not covered by valid pattern `p`, then `p` is a context pattern
whose hole is `c` (so `p.HoleEdge T x d`). -/
theorem holeEdge_of_not_covers_child {T : KOrderedTree 2 A n} {p : Pattern n}
    (hp : p.IsValid T) {x c : Fin n} {d : Fin 2}
    (hx : p.Covers T x) (hxc : T.succ x d = some c) (hnc : ¬ p.Covers T c) :
    p.HoleEdge T x d := by
  cases p with
  | subtree v =>
      exact False.elim (hnc (T.anc_trans hx (Relation.ReflTransGen.single ⟨d, hxc⟩)))
  | context v w =>
      have hvc : T.Anc v c := T.anc_trans hx.1 (Relation.ReflTransGen.single ⟨d, hxc⟩)
      have hwc : T.Anc w c := by
        by_contra hn; exact hnc ⟨hvc, hn⟩
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hwc with rfl | hpa
      · exact hxc
      · exact False.elim (hx.2 (T.anc_parent_of_properAnc hpa ⟨d, hxc⟩))

/-- Preorder code of the subpattern of `p` rooted at `x ∈ V[p]`. -/
noncomputable def preorderCodeAux (T : KOrderedTree 2 A n) (p : Pattern n) (x : Fin n) :
    List (PatCodeSym A) :=
  (T.isAcyclic_iff_wf.mp T.acyclic).fix
    (fun x rec =>
      let sym : PatCodeSym A :=
        (fun a => @decide (T.label x a) (Classical.dec _), T.patChildKind p x 0,
          T.patChildKind p x 1)
      let leftL : List (PatCodeSym A) :=
        match h0 : T.succ x 0 with
        | none => []
        | some c₀ => @ite _ (p.Covers T c₀) (Classical.dec _) (rec c₀ ⟨0, h0⟩) []
      let rightL : List (PatCodeSym A) :=
        match h1 : T.succ x 1 with
        | none => []
        | some c₁ => @ite _ (p.Covers T c₁) (Classical.dec _) (rec c₁ ⟨1, h1⟩) []
      sym :: (leftL ++ rightL)) x

theorem preorderCodeAux_eq (T : KOrderedTree 2 A n) (p : Pattern n) (x : Fin n) :
    T.preorderCodeAux p x =
      (fun a => @decide (T.label x a) (Classical.dec _), T.patChildKind p x 0,
        T.patChildKind p x 1) ::
        ((match T.succ x 0 with
          | none => []
          | some c₀ => @ite _ (p.Covers T c₀) (Classical.dec _) (T.preorderCodeAux p c₀) []) ++
         (match T.succ x 1 with
          | none => []
          | some c₁ => @ite _ (p.Covers T c₁) (Classical.dec _) (T.preorderCodeAux p c₁) [])) := by
  conv_lhs => unfold preorderCodeAux
  rw [WellFounded.fix_eq]
  dsimp only
  congr 1; congr 1
  · split
    · rename_i h; rw [h]
    · rename_i _ h; rw [h]; rfl
  · split
    · rename_i h; rw [h]
    · rename_i _ h; rw [h]; rfl

/-- The length of `preorderCodeAux T p x` (for `x ∈ V[p]`) equals the number of descendants of `x`
covered by `p`. -/
theorem preorderCodeAux_length (T : KOrderedTree 2 A n) (p : Pattern n) (x : Fin n)
    (hx : p.Covers T x) :
    (T.preorderCodeAux p x).length =
      (@Finset.filter _ (fun y => T.Anc x y ∧ p.Covers T y) (Classical.decPred _)
        Finset.univ).card := by
  classical
  have hwf := T.isAcyclic_iff_wf.mp T.acyclic
  induction x using hwf.induction with
  | h x ih =>
      rw [T.preorderCodeAux_eq p x]
      simp only [List.length_cons, List.length_append]
      let Sx := Finset.univ.filter fun y : Fin n => T.Anc x y ∧ p.Covers T y
      let S0 := match T.succ x 0 with
        | none => ∅
        | some c₀ => if p.Covers T c₀ then
            Finset.univ.filter fun y : Fin n => T.Anc c₀ y ∧ p.Covers T y else ∅
      let S1 := match T.succ x 1 with
        | none => ∅
        | some c₁ => if p.Covers T c₁ then
            Finset.univ.filter fun y : Fin n => T.Anc c₁ y ∧ p.Covers T y else ∅
      have hlen0 : (let _ := Classical.decPred (p.Covers T); match T.succ x 0 with
          | none => []
          | some c₀ => if p.Covers T c₀ then T.preorderCodeAux p c₀ else []).length = S0.card := by
        cases h0 : T.succ x 0 with
        | none => simp [S0, h0]
        | some c₀ =>
            simp only [S0, h0]
            split_ifs with hc0
            · convert ih c₀ ⟨0, h0⟩ hc0
            · simp
      have hlen1 : (let _ := Classical.decPred (p.Covers T); match T.succ x 1 with
          | none => []
          | some c₁ => if p.Covers T c₁ then T.preorderCodeAux p c₁ else []).length = S1.card := by
        cases h1 : T.succ x 1 with
        | none => simp [S1, h1]
        | some c₁ =>
            simp only [S1, h1]
            split_ifs with hc1
            · convert ih c₁ ⟨1, h1⟩ hc1
            · simp
      have hpart : Sx = insert x (S0 ∪ S1) := by
        ext y
        simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_union]
        constructor
        · rintro ⟨hxy, hpy⟩
          rcases Relation.reflTransGen_iff_eq_or_transGen.mp hxy with rfl | hpa
          · exact Or.inl rfl
          · obtain ⟨d, cd, hdc, hcdy⟩ := T.exists_first_child_of_properAnc hpa
            have hpcd : p.Covers T cd :=
              Pattern.covers_convex hx (Relation.ReflTransGen.single ⟨d, hdc⟩) hcdy hpy
            rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1) with rfl | rfl
            · exact Or.inr (Or.inl (by simp [S0, hdc, hpcd, hcdy, hpy]))
            · exact Or.inr (Or.inr (by simp [S1, hdc, hpcd, hcdy, hpy]))
        · rintro (rfl | hy0 | hy1)
          · exact ⟨T.anc_refl y, hx⟩
          · cases h0 : T.succ x 0 with
            | none => simp [S0, h0] at hy0
            | some c₀ =>
                simp only [S0, h0] at hy0
                split_ifs at hy0 with hc0
                · obtain ⟨hc0y, hpy⟩ := (Finset.mem_filter.mp hy0).2
                  exact ⟨T.anc_trans (Relation.ReflTransGen.single ⟨0, h0⟩) hc0y, hpy⟩
                · exact absurd hy0 (Finset.notMem_empty _)
          · cases h1 : T.succ x 1 with
            | none => simp [S1, h1] at hy1
            | some c₁ =>
                simp only [S1, h1] at hy1
                split_ifs at hy1 with hc1
                · obtain ⟨hc1y, hpy⟩ := (Finset.mem_filter.mp hy1).2
                  exact ⟨T.anc_trans (Relation.ReflTransGen.single ⟨1, h1⟩) hc1y, hpy⟩
                · exact absurd hy1 (Finset.notMem_empty _)
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro y hy0 hy1
        cases h0 : T.succ x 0 with
        | none => simp [S0, h0] at hy0
        | some c₀ =>
            cases h1 : T.succ x 1 with
            | none => simp [S1, h1] at hy1
            | some c₁ =>
                simp only [S0, h0] at hy0; simp only [S1, h1] at hy1
                split_ifs at hy0 with hc0
                · split_ifs at hy1 with hc1
                  · exact T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) h0 h1
                      (Finset.mem_filter.mp hy0).2.1 (Finset.mem_filter.mp hy1).2.1
                  · exact Finset.notMem_empty _ hy1
                · exact Finset.notMem_empty _ hy0
      have hx_not : x ∉ S0 ∪ S1 := by
        simp only [Finset.mem_union, not_or]
        refine ⟨?_, ?_⟩
        · cases h0 : T.succ x 0 with
          | none => simp [S0, h0]
          | some c₀ =>
              simp only [S0, h0]; split_ifs with hc0
              · intro hx0; exact T.acyclic x (Relation.TransGen.head' ⟨0, h0⟩
                  (Finset.mem_filter.mp hx0).2.1)
              · exact Finset.notMem_empty _
        · cases h1 : T.succ x 1 with
          | none => simp [S1, h1]
          | some c₁ =>
              simp only [S1, h1]; split_ifs with hc1
              · intro hx1; exact T.acyclic x (Relation.TransGen.head' ⟨1, h1⟩
                  (Finset.mem_filter.mp hx1).2.1)
              · exact Finset.notMem_empty _
      have hSx_eq : (let _ := Classical.decPred fun y => T.Anc x y ∧ p.Covers T y
          Finset.univ.filter fun y => T.Anc x y ∧ p.Covers T y) = Sx := by
        ext y; simp [Sx]
      rw [hSx_eq, hpart, Finset.card_insert_of_notMem hx_not, Finset.card_union_of_disjoint hdisj]
      trans (S0.card + S1.card + 1)
      · convert congrArg (· + 1) (congrArg₂ (· + ·) hlen0 hlen1)
        · cases T.succ x 0 <;> simp
        · cases T.succ x 1 <;> simp
      · omega

/-- Prefix-uniqueness and structural isomorphism induced by equal preorder codes. -/
theorem preorderCodeAux_prefix_iso (T : KOrderedTree 2 A n) {p₁ p₂ : Pattern n}
    (hp1 : p₁.IsValid T) (hp2 : p₂.IsValid T) {x₁ x₂ : Fin n}
    (hx1 : p₁.Covers T x₁) (hx2 : p₂.Covers T x₂) {r₁ r₂ : List (PatCodeSym A)}
    (heq : T.preorderCodeAux p₁ x₁ ++ r₁ = T.preorderCodeAux p₂ x₂ ++ r₂) :
    r₁ = r₂ ∧
    ∃ e : {y // T.Anc x₁ y ∧ p₁.Covers T y} ≃ {y // T.Anc x₂ y ∧ p₂.Covers T y},
      e ⟨x₁, T.anc_refl x₁, hx1⟩ = ⟨x₂, T.anc_refl x₂, hx2⟩ ∧
      (∀ y z d, T.succ y.1 d = some z.1 ↔ T.succ (e y).1 d = some (e z).1) ∧
      (∀ y a, T.label y.1 a ↔ T.label (e y).1 a) ∧
      (∀ y d, p₁.HoleEdge T y.1 d ↔ p₂.HoleEdge T (e y).1 d) := by
  classical
  have hwf := T.isAcyclic_iff_wf.mp T.acyclic
  induction x₁ using hwf.induction generalizing x₂ r₁ r₂ with
  | h x₁ ih =>
      rw [T.preorderCodeAux_eq p₁ x₁, T.preorderCodeAux_eq p₂ x₂] at heq
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at heq
      obtain ⟨hsym, htail⟩ := heq
      have hlabx : ∀ a, T.label x₁ a ↔ T.label x₂ a := fun a => by
        have := congrFun (congrArg Prod.fst hsym) a
        simpa [decide_eq_decide] using this
      have hlk : T.patChildKind p₁ x₁ 0 = T.patChildKind p₂ x₂ 0 :=
        congrArg (fun t => t.2.1) hsym
      have hrk : T.patChildKind p₁ x₁ 1 = T.patChildKind p₂ x₂ 1 :=
        congrArg (fun t => t.2.2) hsym
      -- Helper to match child-kind equality
      have hchild_iff : ∀ d : Fin 2, T.patChildKind p₁ x₁ d = T.patChildKind p₂ x₂ d →
          (T.succ x₁ d = none ∧ T.succ x₂ d = none) ∨
          (∃ c₁ c₂, T.succ x₁ d = some c₁ ∧ T.succ x₂ d = some c₂ ∧
            ¬ p₁.Covers T c₁ ∧ ¬ p₂.Covers T c₂) ∨
          (∃ c₁ c₂, T.succ x₁ d = some c₁ ∧ T.succ x₂ d = some c₂ ∧
            p₁.Covers T c₁ ∧ p₂.Covers T c₂) := by
        intro d hk
        unfold patChildKind at hk
        cases h1 : T.succ x₁ d with
        | none =>
            cases h2 : T.succ x₂ d with
            | none => exact Or.inl ⟨rfl, rfl⟩
            | some c₂ => simp only [h1, h2] at hk; split_ifs at hk <;> cases hk
        | some c₁ =>
            cases h2 : T.succ x₂ d with
            | none => simp only [h1, h2] at hk; split_ifs at hk <;> cases hk
            | some c₂ =>
                simp only [h1, h2] at hk
                split_ifs at hk with hc1 hc2 hc2
                · exact Or.inr (Or.inr ⟨c₁, c₂, rfl, rfl, hc1, hc2⟩)
                · cases hk
                · cases hk
                · exact Or.inr (Or.inl ⟨c₁, c₂, rfl, rfl, hc1, hc2⟩)
      -- Helper for a single side `d` (reduces boilerplate cleanly)
      let SubSet (p : Pattern n) (x : Fin n) := {y // T.Anc x y ∧ p.Covers T y}
      -- First handle left child (`d = 0`)
      have hL : (match T.succ x₁ 1 with
            | none => []
            | some c₁ => if p₁.Covers T c₁ then T.preorderCodeAux p₁ c₁ else []) ++ r₁ =
          (match T.succ x₂ 1 with
            | none => []
            | some c₂ => if p₂.Covers T c₂ then T.preorderCodeAux p₂ c₂ else []) ++ r₂ ∧
          (∀ c₁ c₂, T.succ x₁ 0 = some c₁ → T.succ x₂ 0 = some c₂ →
            (hc1 : p₁.Covers T c₁) → (hc2 : p₂.Covers T c₂) →
            ∃ e0 : SubSet p₁ c₁ ≃ SubSet p₂ c₂,
              e0 ⟨c₁, T.anc_refl c₁, hc1⟩ = ⟨c₂, T.anc_refl c₂, hc2⟩ ∧
              (∀ y z d, T.succ y.1 d = some z.1 ↔ T.succ (e0 y).1 d = some (e0 z).1) ∧
              (∀ y a, T.label y.1 a ↔ T.label (e0 y).1 a) ∧
              (∀ y d, p₁.HoleEdge T y.1 d ↔ p₂.HoleEdge T (e0 y).1 d)) := by
        rcases hchild_iff 0 hlk with ⟨h1, h2⟩ | ⟨c₁, c₂, h1, h2, hnc1, hnc2⟩ |
            ⟨c₁, c₂, h1, h2, hc1, hc2⟩
        · simp only [h1, h2, List.nil_append] at htail
          exact ⟨htail, fun _ _ hc => by rw [h1] at hc; cases hc⟩
        · simp only [h1, h2, hnc1, hnc2, ↓reduceIte, List.nil_append] at htail
          exact ⟨htail, fun c₁' _ hc _ hcov => by
            rw [h1] at hc; cases hc; exact absurd hcov hnc1⟩
        · simp only [h1, h2, hc1, hc2, ↓reduceIte] at htail
          obtain ⟨hrest, e0, he0r, he0s, he0l, he0h⟩ := ih c₁ ⟨0, h1⟩ hc1 hc2 htail
          refine ⟨hrest, fun c₁' c₂' h1' h2' _ _ => ?_⟩
          have hc1' : c₁' = c₁ := Option.some.inj (h1'.symm.trans h1)
          have hc2' : c₂' = c₂ := Option.some.inj (h2'.symm.trans h2)
          subst hc1'; subst hc2'
          exact ⟨e0, he0r, he0s, he0l, he0h⟩
      -- Next handle right child (`d = 1`)
      have hR : r₁ = r₂ ∧
          (∀ c₁ c₂, T.succ x₁ 1 = some c₁ → T.succ x₂ 1 = some c₂ →
            (hc1 : p₁.Covers T c₁) → (hc2 : p₂.Covers T c₂) →
            ∃ e1 : SubSet p₁ c₁ ≃ SubSet p₂ c₂,
              e1 ⟨c₁, T.anc_refl c₁, hc1⟩ = ⟨c₂, T.anc_refl c₂, hc2⟩ ∧
              (∀ y z d, T.succ y.1 d = some z.1 ↔ T.succ (e1 y).1 d = some (e1 z).1) ∧
              (∀ y a, T.label y.1 a ↔ T.label (e1 y).1 a) ∧
              (∀ y d, p₁.HoleEdge T y.1 d ↔ p₂.HoleEdge T (e1 y).1 d)) := by
        have htail1 := hL.1
        rcases hchild_iff 1 hrk with ⟨h1, h2⟩ | ⟨c₁, c₂, h1, h2, hnc1, hnc2⟩ |
            ⟨c₁, c₂, h1, h2, hc1, hc2⟩
        · simp only [h1, h2, List.nil_append] at htail1
          exact ⟨htail1, fun _ _ hc => by rw [h1] at hc; cases hc⟩
        · simp only [h1, h2, hnc1, hnc2, ↓reduceIte, List.nil_append] at htail1
          exact ⟨htail1, fun c₁' _ hc _ hcov => by
            rw [h1] at hc; cases hc; exact absurd hcov hnc1⟩
        · simp only [h1, h2, hc1, hc2, ↓reduceIte] at htail1
          obtain ⟨hrest, e1, he1r, he1s, he1l, he1h⟩ := ih c₁ ⟨1, h1⟩ hc1 hc2 htail1
          refine ⟨hrest, fun c₁' c₂' h1' h2' _ _ => ?_⟩
          have hc1' : c₁' = c₁ := Option.some.inj (h1'.symm.trans h1)
          have hc2' : c₂' = c₂ := Option.some.inj (h2'.symm.trans h2)
          subst hc1'; subst hc2'
          exact ⟨e1, he1r, he1s, he1l, he1h⟩
      -- Glue `{x₁}` with optional left-child and right-child isomorphisms
      refine ⟨hR.1, ?_⟩
      have hhole_x : ∀ d, p₁.HoleEdge T x₁ d ↔ p₂.HoleEdge T x₂ d := by
        intro d
        have hkd : T.patChildKind p₁ x₁ d = T.patChildKind p₂ x₂ d := by
          fin_cases d
          · exact hlk
          · exact hrk
        rcases hchild_iff d hkd with ⟨h1, h2⟩ | ⟨c₁, c₂, h1, h2, hnc1, hnc2⟩ |
            ⟨c₁, c₂, h1, h2, hc1, hc2⟩
        · constructor <;> intro hh
          · cases p₁ with
            | subtree _ => exact hh.elim
            | context _ _ => simp only [Pattern.holeEdge_context] at hh; rw [h1] at hh; cases hh
          · cases p₂ with
            | subtree _ => exact hh.elim
            | context _ _ => simp only [Pattern.holeEdge_context] at hh; rw [h2] at hh; cases hh
        · exact ⟨fun _ => holeEdge_of_not_covers_child hp2 hx2 h2 hnc2,
            fun _ => holeEdge_of_not_covers_child hp1 hx1 h1 hnc1⟩
        · constructor <;> intro hh
          · cases p₁ with
            | subtree _ => exact hh.elim
            | context _ w₁ =>
                simp only [Pattern.holeEdge_context] at hh
                have : c₁ = w₁ := Option.some.inj (h1.symm.trans hh)
                exact False.elim (hc1.2 (this ▸ T.anc_refl w₁))
          · cases p₂ with
            | subtree _ => exact hh.elim
            | context _ w₂ =>
                simp only [Pattern.holeEdge_context] at hh
                have : c₂ = w₂ := Option.some.inj (h2.symm.trans hh)
                exact False.elim (hc2.2 (this ▸ T.anc_refl w₂))
      -- Direct piecewise `fwd` and `inv` maps (zero dependent-type casts!)
      let fwd : SubSet p₁ x₁ → SubSet p₂ x₂ := fun y =>
        if y.1 = x₁ then ⟨x₂, T.anc_refl x₂, hx2⟩
        else if h0 : ∃ c₁ c₂, T.succ x₁ 0 = some c₁ ∧ T.succ x₂ 0 = some c₂ ∧
            p₁.Covers T c₁ ∧ p₂.Covers T c₂ ∧ T.Anc c₁ y.1 then
          let c₁ := Classical.choose h0
          let c₂ := Classical.choose (Classical.choose_spec h0)
          have hs := Classical.choose_spec (Classical.choose_spec h0)
          let r := Classical.choose (hL.2 c₁ c₂ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1)
            ⟨y.1, hs.2.2.2.2, y.2.2⟩
          ⟨r.1, T.anc_trans (Relation.ReflTransGen.single ⟨0, hs.2.1⟩) r.2.1, r.2.2⟩
        else if h1 : ∃ c₁ c₂, T.succ x₁ 1 = some c₁ ∧ T.succ x₂ 1 = some c₂ ∧
            p₁.Covers T c₁ ∧ p₂.Covers T c₂ ∧ T.Anc c₁ y.1 then
          let c₁ := Classical.choose h1
          let c₂ := Classical.choose (Classical.choose_spec h1)
          have hs := Classical.choose_spec (Classical.choose_spec h1)
          let r := Classical.choose (hR.2 c₁ c₂ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1)
            ⟨y.1, hs.2.2.2.2, y.2.2⟩
          ⟨r.1, T.anc_trans (Relation.ReflTransGen.single ⟨1, hs.2.1⟩) r.2.1, r.2.2⟩
        else ⟨x₂, T.anc_refl x₂, hx2⟩
      let inv : SubSet p₂ x₂ → SubSet p₁ x₁ := fun z =>
        if z.1 = x₂ then ⟨x₁, T.anc_refl x₁, hx1⟩
        else if h0 : ∃ c₁ c₂, T.succ x₁ 0 = some c₁ ∧ T.succ x₂ 0 = some c₂ ∧
            p₁.Covers T c₁ ∧ p₂.Covers T c₂ ∧ T.Anc c₂ z.1 then
          let c₁ := Classical.choose h0
          let c₂ := Classical.choose (Classical.choose_spec h0)
          have hs := Classical.choose_spec (Classical.choose_spec h0)
          let r := (Classical.choose (hL.2 c₁ c₂ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1)).symm
            ⟨z.1, hs.2.2.2.2, z.2.2⟩
          ⟨r.1, T.anc_trans (Relation.ReflTransGen.single ⟨0, hs.1⟩) r.2.1, r.2.2⟩
        else if h1 : ∃ c₁ c₂, T.succ x₁ 1 = some c₁ ∧ T.succ x₂ 1 = some c₂ ∧
            p₁.Covers T c₁ ∧ p₂.Covers T c₂ ∧ T.Anc c₂ z.1 then
          let c₁ := Classical.choose h1
          let c₂ := Classical.choose (Classical.choose_spec h1)
          have hs := Classical.choose_spec (Classical.choose_spec h1)
          let r := (Classical.choose (hR.2 c₁ c₂ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1)).symm
            ⟨z.1, hs.2.2.2.2, z.2.2⟩
          ⟨r.1, T.anc_trans (Relation.ReflTransGen.single ⟨1, hs.1⟩) r.2.1, r.2.2⟩
        else ⟨x₁, T.anc_refl x₁, hx1⟩
      have hfwd_root : fwd ⟨x₁, T.anc_refl x₁, hx1⟩ = ⟨x₂, T.anc_refl x₂, hx2⟩ := by
        simp [fwd]
      have hinv_root : inv ⟨x₂, T.anc_refl x₂, hx2⟩ = ⟨x₁, T.anc_refl x₁, hx1⟩ := by
        simp [inv]
      have heq_L : ∀ {a₁ a₂ b₁ b₂ : Fin n} (ha1 : T.succ x₁ 0 = some a₁)
          (ha2 : T.succ x₂ 0 = some a₂) (hb1 : T.succ x₁ 0 = some b₁)
          (hb2 : T.succ x₂ 0 = some b₂) (hca1 : p₁.Covers T a₁) (hca2 : p₂.Covers T a₂)
          (hcb1 : p₁.Covers T b₁) (hcb2 : p₂.Covers T b₂)
          (y1 : SubSet p₁ a₁) (y2 : SubSet p₁ b₁), y1.1 = y2.1 →
          (Classical.choose (hL.2 a₁ a₂ ha1 ha2 hca1 hca2) y1).1 =
            (Classical.choose (hL.2 b₁ b₂ hb1 hb2 hcb1 hcb2) y2).1 := by
        intro a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2 hca1 hca2 hcb1 hcb2 y1 y2 hy
        have h1 : a₁ = b₁ := Option.some.inj (ha1.symm.trans hb1)
        have h2 : a₂ = b₂ := Option.some.inj (ha2.symm.trans hb2)
        subst h1; subst h2; have : y1 = y2 := Subtype.ext hy; subst this; rfl
      have heq_R : ∀ {a₁ a₂ b₁ b₂ : Fin n} (ha1 : T.succ x₁ 1 = some a₁)
          (ha2 : T.succ x₂ 1 = some a₂) (hb1 : T.succ x₁ 1 = some b₁)
          (hb2 : T.succ x₂ 1 = some b₂) (hca1 : p₁.Covers T a₁) (hca2 : p₂.Covers T a₂)
          (hcb1 : p₁.Covers T b₁) (hcb2 : p₂.Covers T b₂)
          (y1 : SubSet p₁ a₁) (y2 : SubSet p₁ b₁), y1.1 = y2.1 →
          (Classical.choose (hR.2 a₁ a₂ ha1 ha2 hca1 hca2) y1).1 =
            (Classical.choose (hR.2 b₁ b₂ hb1 hb2 hcb1 hcb2) y2).1 := by
        intro a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2 hca1 hca2 hcb1 hcb2 y1 y2 hy
        have h1 : a₁ = b₁ := Option.some.inj (ha1.symm.trans hb1)
        have h2 : a₂ = b₂ := Option.some.inj (ha2.symm.trans hb2)
        subst h1; subst h2; have : y1 = y2 := Subtype.ext hy; subst this; rfl
      have heq_Ls : ∀ {a₁ a₂ b₁ b₂ : Fin n} (ha1 : T.succ x₁ 0 = some a₁)
          (ha2 : T.succ x₂ 0 = some a₂) (hb1 : T.succ x₁ 0 = some b₁)
          (hb2 : T.succ x₂ 0 = some b₂) (hca1 : p₁.Covers T a₁) (hca2 : p₂.Covers T a₂)
          (hcb1 : p₁.Covers T b₁) (hcb2 : p₂.Covers T b₂)
          (z1 : SubSet p₂ a₂) (z2 : SubSet p₂ b₂), z1.1 = z2.1 →
          ((Classical.choose (hL.2 a₁ a₂ ha1 ha2 hca1 hca2)).symm z1).1 =
            ((Classical.choose (hL.2 b₁ b₂ hb1 hb2 hcb1 hcb2)).symm z2).1 := by
        intro a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2 hca1 hca2 hcb1 hcb2 z1 z2 hz
        have h1 : a₁ = b₁ := Option.some.inj (ha1.symm.trans hb1)
        have h2 : a₂ = b₂ := Option.some.inj (ha2.symm.trans hb2)
        subst h1; subst h2; have : z1 = z2 := Subtype.ext hz; subst this; rfl
      have heq_Rs : ∀ {a₁ a₂ b₁ b₂ : Fin n} (ha1 : T.succ x₁ 1 = some a₁)
          (ha2 : T.succ x₂ 1 = some a₂) (hb1 : T.succ x₁ 1 = some b₁)
          (hb2 : T.succ x₂ 1 = some b₂) (hca1 : p₁.Covers T a₁) (hca2 : p₂.Covers T a₂)
          (hcb1 : p₁.Covers T b₁) (hcb2 : p₂.Covers T b₂)
          (z1 : SubSet p₂ a₂) (z2 : SubSet p₂ b₂), z1.1 = z2.1 →
          ((Classical.choose (hR.2 a₁ a₂ ha1 ha2 hca1 hca2)).symm z1).1 =
            ((Classical.choose (hR.2 b₁ b₂ hb1 hb2 hcb1 hcb2)).symm z2).1 := by
        intro a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2 hca1 hca2 hcb1 hcb2 z1 z2 hz
        have h1 : a₁ = b₁ := Option.some.inj (ha1.symm.trans hb1)
        have h2 : a₂ = b₂ := Option.some.inj (ha2.symm.trans hb2)
        subst h1; subst h2; have : z1 = z2 := Subtype.ext hz; subst this; rfl
      have hfwd_c0 : ∀ c₁ c₂ (h1 : T.succ x₁ 0 = some c₁) (h2 : T.succ x₂ 0 = some c₂)
          (hc1 : p₁.Covers T c₁) (hc2 : p₂.Covers T c₂) (y : SubSet p₁ c₁),
          (fwd ⟨y.1, T.anc_trans (Relation.ReflTransGen.single ⟨0, h1⟩) y.2.1, y.2.2⟩).1 =
            (Classical.choose (hL.2 c₁ c₂ h1 h2 hc1 hc2) y).1 := by
        intro c₁ c₂ h1 h2 hc1 hc2 y
        have hne : y.1 ≠ x₁ := fun h => T.acyclic x₁ (Relation.TransGen.head' ⟨0, h1⟩ (h ▸ y.2.1))
        have hex : ∃ c₁' c₂', T.succ x₁ 0 = some c₁' ∧ T.succ x₂ 0 = some c₂' ∧
            p₁.Covers T c₁' ∧ p₂.Covers T c₂' ∧ T.Anc c₁' y.1 := ⟨c₁, c₂, h1, h2, hc1, hc2, y.2.1⟩
        dsimp only [fwd]; simp only [hne, ↓reduceIte, hex, ↓reduceDIte]
        have hs := Classical.choose_spec (Classical.choose_spec hex)
        exact heq_L hs.1 hs.2.1 h1 h2 hs.2.2.1 hs.2.2.2.1 hc1 hc2 ⟨y.1, hs.2.2.2.2, y.2.2⟩ y rfl
      have hfwd_c1 : ∀ c₁ c₂ (h1 : T.succ x₁ 1 = some c₁) (h2 : T.succ x₂ 1 = some c₂)
          (hc1 : p₁.Covers T c₁) (hc2 : p₂.Covers T c₂) (y : SubSet p₁ c₁),
          (fwd ⟨y.1, T.anc_trans (Relation.ReflTransGen.single ⟨1, h1⟩) y.2.1, y.2.2⟩).1 =
            (Classical.choose (hR.2 c₁ c₂ h1 h2 hc1 hc2) y).1 := by
        intro c₁ c₂ h1 h2 hc1 hc2 y
        have hne : y.1 ≠ x₁ := fun h => T.acyclic x₁ (Relation.TransGen.head' ⟨1, h1⟩ (h ▸ y.2.1))
        have hno0 : ¬ ∃ c₁' c₂', T.succ x₁ 0 = some c₁' ∧ T.succ x₂ 0 = some c₂' ∧
            p₁.Covers T c₁' ∧ p₂.Covers T c₂' ∧ T.Anc c₁' y.1 := by
          rintro ⟨c₀, _, h0, _, _, _, h0y⟩
          exact T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) h0 h1 h0y y.2.1
        have hex : ∃ c₁' c₂', T.succ x₁ 1 = some c₁' ∧ T.succ x₂ 1 = some c₂' ∧
            p₁.Covers T c₁' ∧ p₂.Covers T c₂' ∧ T.Anc c₁' y.1 := ⟨c₁, c₂, h1, h2, hc1, hc2, y.2.1⟩
        dsimp only [fwd]; simp only [hne, ↓reduceIte, hno0, hex, ↓reduceDIte]
        have hs := Classical.choose_spec (Classical.choose_spec hex)
        exact heq_R hs.1 hs.2.1 h1 h2 hs.2.2.1 hs.2.2.2.1 hc1 hc2 ⟨y.1, hs.2.2.2.2, y.2.2⟩ y rfl
      have hinv_c0 : ∀ c₁ c₂ (h1 : T.succ x₁ 0 = some c₁) (h2 : T.succ x₂ 0 = some c₂)
          (hc1 : p₁.Covers T c₁) (hc2 : p₂.Covers T c₂) (z : SubSet p₂ c₂),
          (inv ⟨z.1, T.anc_trans (Relation.ReflTransGen.single ⟨0, h2⟩) z.2.1, z.2.2⟩).1 =
            ((Classical.choose (hL.2 c₁ c₂ h1 h2 hc1 hc2)).symm z).1 := by
        intro c₁ c₂ h1 h2 hc1 hc2 z
        have hne : z.1 ≠ x₂ := fun h => T.acyclic x₂ (Relation.TransGen.head' ⟨0, h2⟩ (h ▸ z.2.1))
        have hex : ∃ c₁' c₂', T.succ x₁ 0 = some c₁' ∧ T.succ x₂ 0 = some c₂' ∧
            p₁.Covers T c₁' ∧ p₂.Covers T c₂' ∧ T.Anc c₂' z.1 := ⟨c₁, c₂, h1, h2, hc1, hc2, z.2.1⟩
        dsimp only [inv]; simp only [hne, ↓reduceIte, hex, ↓reduceDIte]
        have hs := Classical.choose_spec (Classical.choose_spec hex)
        exact heq_Ls hs.1 hs.2.1 h1 h2 hs.2.2.1 hs.2.2.2.1 hc1 hc2 ⟨z.1, hs.2.2.2.2, z.2.2⟩ z rfl
      have hinv_c1 : ∀ c₁ c₂ (h1 : T.succ x₁ 1 = some c₁) (h2 : T.succ x₂ 1 = some c₂)
          (hc1 : p₁.Covers T c₁) (hc2 : p₂.Covers T c₂) (z : SubSet p₂ c₂),
          (inv ⟨z.1, T.anc_trans (Relation.ReflTransGen.single ⟨1, h2⟩) z.2.1, z.2.2⟩).1 =
            ((Classical.choose (hR.2 c₁ c₂ h1 h2 hc1 hc2)).symm z).1 := by
        intro c₁ c₂ h1 h2 hc1 hc2 z
        have hne : z.1 ≠ x₂ := fun h => T.acyclic x₂ (Relation.TransGen.head' ⟨1, h2⟩ (h ▸ z.2.1))
        have hno0 : ¬ ∃ c₁' c₂', T.succ x₁ 0 = some c₁' ∧ T.succ x₂ 0 = some c₂' ∧
            p₁.Covers T c₁' ∧ p₂.Covers T c₂' ∧ T.Anc c₂' z.1 := by
          rintro ⟨_, c₀, _, h0, _, _, h0z⟩
          exact T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) h0 h2 h0z z.2.1
        have hex : ∃ c₁' c₂', T.succ x₁ 1 = some c₁' ∧ T.succ x₂ 1 = some c₂' ∧
            p₁.Covers T c₁' ∧ p₂.Covers T c₂' ∧ T.Anc c₂' z.1 := ⟨c₁, c₂, h1, h2, hc1, hc2, z.2.1⟩
        dsimp only [inv]; simp only [hne, ↓reduceIte, hno0, hex, ↓reduceDIte]
        have hs := Classical.choose_spec (Classical.choose_spec hex)
        exact heq_Rs hs.1 hs.2.1 h1 h2 hs.2.2.1 hs.2.2.2.1 hc1 hc2 ⟨z.1, hs.2.2.2.2, z.2.2⟩ z rfl
      have hleft : Function.LeftInverse inv fwd := by
        intro y
        by_cases hyx : y.1 = x₁
        · have hy : y = ⟨x₁, T.anc_refl x₁, hx1⟩ := Subtype.ext hyx
          rw [hy, hfwd_root, hinv_root]
        · have hpa : T.ProperAnc x₁ y.1 := T.properAnc_iff.mpr ⟨y.2.1, Ne.symm hyx⟩
          obtain ⟨d, c₁, hd, hc1y⟩ := T.exists_first_child_of_properAnc hpa
          have hc1 : p₁.Covers T c₁ :=
            Pattern.covers_convex hx1 (Relation.ReflTransGen.single ⟨d, hd⟩) hc1y y.2.2
          rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1) with rfl | rfl
          · rcases hchild_iff 0 hlk with ⟨hn, _⟩ | ⟨_, _, h1', _, hnc, _⟩ |
                ⟨c₁', c₂, h1', h2, hc1', hc2⟩
            · rw [hd] at hn; cases hn
            · rw [hd] at h1'; cases h1'; exact absurd hc1 hnc
            · have hc' : c₁' = c₁ := Option.some.inj (h1'.symm.trans hd); subst c₁'
              let y0 : SubSet p₁ c₁ := ⟨y.1, hc1y, y.2.2⟩
              let e0 := Classical.choose (hL.2 c₁ c₂ hd h2 hc1 hc2)
              have h1 : fwd y = ⟨(e0 y0).1, T.anc_trans (Relation.ReflTransGen.single ⟨0, h2⟩)
                  (e0 y0).2.1, (e0 y0).2.2⟩ :=
                Subtype.ext (hfwd_c0 c₁ c₂ hd h2 hc1 hc2 y0)
              rw [h1]; apply Subtype.ext
              rw [hinv_c0 c₁ c₂ hd h2 hc1 hc2 (e0 y0), Equiv.symm_apply_apply]
          · rcases hchild_iff 1 hrk with ⟨hn, _⟩ | ⟨_, _, h1', _, hnc, _⟩ |
                ⟨c₁', c₂, h1', h2, hc1', hc2⟩
            · rw [hd] at hn; cases hn
            · rw [hd] at h1'; cases h1'; exact absurd hc1 hnc
            · have hc' : c₁' = c₁ := Option.some.inj (h1'.symm.trans hd); subst c₁'
              let y1 : SubSet p₁ c₁ := ⟨y.1, hc1y, y.2.2⟩
              let e1 := Classical.choose (hR.2 c₁ c₂ hd h2 hc1 hc2)
              have h1 : fwd y = ⟨(e1 y1).1, T.anc_trans (Relation.ReflTransGen.single ⟨1, h2⟩)
                  (e1 y1).2.1, (e1 y1).2.2⟩ :=
                Subtype.ext (hfwd_c1 c₁ c₂ hd h2 hc1 hc2 y1)
              rw [h1]; apply Subtype.ext
              rw [hinv_c1 c₁ c₂ hd h2 hc1 hc2 (e1 y1), Equiv.symm_apply_apply]
      have hright : Function.RightInverse inv fwd := by
        intro z
        by_cases hzx : z.1 = x₂
        · have hz : z = ⟨x₂, T.anc_refl x₂, hx2⟩ := Subtype.ext hzx
          rw [hz, hinv_root, hfwd_root]
        · have hpa : T.ProperAnc x₂ z.1 := T.properAnc_iff.mpr ⟨z.2.1, Ne.symm hzx⟩
          obtain ⟨d, c₂, hd, hc2z⟩ := T.exists_first_child_of_properAnc hpa
          have hc2 : p₂.Covers T c₂ :=
            Pattern.covers_convex hx2 (Relation.ReflTransGen.single ⟨d, hd⟩) hc2z z.2.2
          rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1) with rfl | rfl
          · rcases hchild_iff 0 hlk with ⟨_, hn⟩ | ⟨_, _, _, h2', _, hnc⟩ |
                ⟨c₁, c₂', h1, h2', hc1, hc2'⟩
            · rw [hd] at hn; cases hn
            · rw [hd] at h2'; cases h2'; exact absurd hc2 hnc
            · have hc' : c₂' = c₂ := Option.some.inj (h2'.symm.trans hd); subst c₂'
              let z0 : SubSet p₂ c₂ := ⟨z.1, hc2z, z.2.2⟩
              let e0 := Classical.choose (hL.2 c₁ c₂ h1 hd hc1 hc2)
              have hinv_eq : inv z = ⟨(e0.symm z0).1,
                  T.anc_trans (Relation.ReflTransGen.single ⟨0, h1⟩)
                  (e0.symm z0).2.1, (e0.symm z0).2.2⟩ :=
                Subtype.ext (hinv_c0 c₁ c₂ h1 hd hc1 hc2 z0)
              rw [hinv_eq]; apply Subtype.ext
              rw [hfwd_c0 c₁ c₂ h1 hd hc1 hc2 (e0.symm z0), Equiv.apply_symm_apply]
          · rcases hchild_iff 1 hrk with ⟨_, hn⟩ | ⟨_, _, _, h2', _, hnc⟩ |
                ⟨c₁, c₂', h1, h2', hc1, hc2'⟩
            · rw [hd] at hn; cases hn
            · rw [hd] at h2'; cases h2'; exact absurd hc2 hnc
            · have hc' : c₂' = c₂ := Option.some.inj (h2'.symm.trans hd); subst c₂'
              let z1 : SubSet p₂ c₂ := ⟨z.1, hc2z, z.2.2⟩
              let e1 := Classical.choose (hR.2 c₁ c₂ h1 hd hc1 hc2)
              have hinv_eq : inv z = ⟨(e1.symm z1).1,
                  T.anc_trans (Relation.ReflTransGen.single ⟨1, h1⟩)
                  (e1.symm z1).2.1, (e1.symm z1).2.2⟩ :=
                Subtype.ext (hinv_c1 c₁ c₂ h1 hd hc1 hc2 z1)
              rw [hinv_eq]; apply Subtype.ext
              rw [hfwd_c1 c₁ c₂ h1 hd hc1 hc2 (e1.symm z1), Equiv.apply_symm_apply]
      let e : SubSet p₁ x₁ ≃ SubSet p₂ x₂ := ⟨fwd, inv, hleft, hright⟩
      have he_root : e ⟨x₁, T.anc_refl x₁, hx1⟩ = ⟨x₂, T.anc_refl x₂, hx2⟩ := hfwd_root
      have he_child0 := hfwd_c0
      have he_child1 := hfwd_c1
      -- Classify membership in `{x₁}` vs left child vs right child
      have hcases1 : ∀ y : SubSet p₁ x₁,
          y.1 = x₁ ∨
          (∃ (c₁ c₂ : Fin n) (h1 : T.succ x₁ 0 = some c₁) (h2 : T.succ x₂ 0 = some c₂)
            (hc1 : p₁.Covers T c₁) (hc2 : p₂.Covers T c₂) (y0 : SubSet p₁ c₁),
            y.1 = y0.1 ∧ (e y).1 = (Classical.choose (hL.2 c₁ c₂ h1 h2 hc1 hc2) y0).1) ∨
          (∃ (c₁ c₂ : Fin n) (h1 : T.succ x₁ 1 = some c₁) (h2 : T.succ x₂ 1 = some c₂)
            (hc1 : p₁.Covers T c₁) (hc2 : p₂.Covers T c₂) (y1 : SubSet p₁ c₁),
            y.1 = y1.1 ∧ (e y).1 = (Classical.choose (hR.2 c₁ c₂ h1 h2 hc1 hc2) y1).1) := by
        intro y
        by_cases hyx : y.1 = x₁
        · exact Or.inl hyx
        · have hpa : T.ProperAnc x₁ y.1 := T.properAnc_iff.mpr ⟨y.2.1, Ne.symm hyx⟩
          obtain ⟨d, c₁, hd, hc1y⟩ := T.exists_first_child_of_properAnc hpa
          have hc1 : p₁.Covers T c₁ :=
            Pattern.covers_convex hx1 (Relation.ReflTransGen.single ⟨d, hd⟩) hc1y y.2.2
          rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1) with rfl | rfl
          · rcases hchild_iff 0 hlk with ⟨hn, _⟩ | ⟨_, _, h1', _, hnc, _⟩ |
                ⟨c₁', c₂, h1', h2, hc1', hc2⟩
            · rw [hd] at hn; cases hn
            · rw [hd] at h1'; cases h1'; exact absurd hc1 hnc
            · have hc' : c₁' = c₁ := Option.some.inj (h1'.symm.trans hd)
              subst c₁'
              let y0 : SubSet p₁ c₁ := ⟨y.1, hc1y, y.2.2⟩
              exact Or.inr (Or.inl ⟨c₁, c₂, hd, h2, hc1, hc2, y0, rfl,
                he_child0 c₁ c₂ hd h2 hc1 hc2 y0⟩)
          · rcases hchild_iff 1 hrk with ⟨hn, _⟩ | ⟨_, _, h1', _, hnc, _⟩ |
                ⟨c₁', c₂, h1', h2, hc1', hc2⟩
            · rw [hd] at hn; cases hn
            · rw [hd] at h1'; cases h1'; exact absurd hc1 hnc
            · have hc' : c₁' = c₁ := Option.some.inj (h1'.symm.trans hd)
              subst c₁'
              let y1 : SubSet p₁ c₁ := ⟨y.1, hc1y, y.2.2⟩
              exact Or.inr (Or.inr ⟨c₁, c₂, hd, h2, hc1, hc2, y1, rfl,
                he_child1 c₁ c₂ hd h2 hc1 hc2 y1⟩)
      refine ⟨e, he_root, ?_, ?_, ?_⟩
      · -- `succ` preservation
        intro y z d
        -- Helper: `(e u).1 = x₂ ↔ u.1 = x₁`
        have hey_x2 : ∀ u : SubSet p₁ x₁, (e u).1 = x₂ ↔ u.1 = x₁ := by
          intro u
          constructor
          · intro h
            have : e u = e ⟨x₁, T.anc_refl x₁, hx1⟩ :=
              Subtype.ext (h.trans (congrArg Subtype.val he_root).symm)
            exact congrArg Subtype.val (e.injective this)
          · intro h; have : u = ⟨x₁, T.anc_refl x₁, hx1⟩ := Subtype.ext h; rw [this, he_root]
        rcases hcases1 y with hyx | ⟨c₁, c₂, h1, h2, hc1, hc2, y0, hy0, hey0⟩ |
            ⟨c₁, c₂, h1, h2, hc1, hc2, y1, hy1, hey1⟩
        · have heyeq : (e y).1 = x₂ := (hey_x2 y).mpr hyx
          rw [hyx, heyeq]
          have hkd : T.patChildKind p₁ x₁ d = T.patChildKind p₂ x₂ d := by
            fin_cases d
            · exact hlk
            · exact hrk
          rcases hchild_iff d hkd with ⟨hn1, hn2⟩ | ⟨d₁, d₂, hd1, hd2, hnc1, hnc2⟩ |
              ⟨d₁, d₂, hd1, hd2, hdc1, hdc2⟩
          · simp [hn1, hn2]
          · constructor
            · intro h; rw [hd1] at h; exact absurd (Option.some.inj h ▸ z.2.2) hnc1
            · intro h; rw [hd2] at h; exact absurd (Option.some.inj h ▸ (e z).2.2) hnc2
          · rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1) with rfl | rfl
            · have he_c1 : (e ⟨d₁, Relation.ReflTransGen.single ⟨0, hd1⟩, hdc1⟩).1 = d₂ :=
                (he_child0 d₁ d₂ hd1 hd2 hdc1 hdc2 ⟨d₁, T.anc_refl d₁, hdc1⟩).trans
                  (congrArg Subtype.val (Classical.choose_spec (hL.2 d₁ d₂ hd1 hd2 hdc1 hdc2)).1)
              rw [hd1, hd2]
              constructor
              · intro h
                have hz : z = ⟨d₁, Relation.ReflTransGen.single ⟨0, hd1⟩, hdc1⟩ :=
                  Subtype.ext (Option.some.inj h).symm
                rw [hz, he_c1]
              · intro h
                have hez : e z = e ⟨d₁, Relation.ReflTransGen.single ⟨0, hd1⟩, hdc1⟩ :=
                  Subtype.ext ((Option.some.inj h).symm.trans he_c1.symm)
                rw [e.injective hez]
            · have he_c1 : (e ⟨d₁, Relation.ReflTransGen.single ⟨1, hd1⟩, hdc1⟩).1 = d₂ :=
                (he_child1 d₁ d₂ hd1 hd2 hdc1 hdc2 ⟨d₁, T.anc_refl d₁, hdc1⟩).trans
                  (congrArg Subtype.val (Classical.choose_spec (hR.2 d₁ d₂ hd1 hd2 hdc1 hdc2)).1)
              rw [hd1, hd2]
              constructor
              · intro h
                have hz : z = ⟨d₁, Relation.ReflTransGen.single ⟨1, hd1⟩, hdc1⟩ :=
                  Subtype.ext (Option.some.inj h).symm
                rw [hz, he_c1]
              · intro h
                have hez : e z = e ⟨d₁, Relation.ReflTransGen.single ⟨1, hd1⟩, hdc1⟩ :=
                  Subtype.ext ((Option.some.inj h).symm.trans he_c1.symm)
                rw [e.injective hez]
        · have hspec := Classical.choose_spec (hL.2 c₁ c₂ h1 h2 hc1 hc2)
          rw [hy0, hey0]
          rcases hcases1 z with hzx | ⟨c₁', c₂', h1', h2', hc1', hc2', z0, hz0, hez0⟩ |
              ⟨c₁', c₂', h1', h2', hc1', hc2', z1, hz1, hez1⟩
          · have hezeq : (e z).1 = x₂ := (hey_x2 z).mpr hzx
            rw [hzx, hezeq]
            exact ⟨fun h => False.elim (T.acyclic x₁
                (T.properAnc_of_properAnc_of_anc
                  (T.properAnc_of_edge_anc ⟨0, h1⟩ y0.2.1) (Relation.ReflTransGen.single ⟨d, h⟩))),
              fun h => False.elim (T.acyclic x₂
                (T.properAnc_of_properAnc_of_anc
                  (T.properAnc_of_edge_anc ⟨0,
                    h2⟩ (Classical.choose (hL.2 c₁ c₂ h1 h2 hc1 hc2) y0).2.1)
                  (Relation.ReflTransGen.single ⟨d, h⟩)))⟩
          · have h1e : c₁' = c₁ := Option.some.inj (h1'.symm.trans h1)
            have h2e : c₂' = c₂ := Option.some.inj (h2'.symm.trans h2)
            subst h1e; subst h2e
            rw [hz0, hez0]; exact hspec.2.1 y0 z0 d
          · rw [hz1, hez1]
            exact ⟨fun h => False.elim (T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) h1 h1'
                (T.anc_trans y0.2.1 (Relation.ReflTransGen.single ⟨d, h⟩)) z1.2.1),
              fun h => False.elim (T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) h2 h2'
                (T.anc_trans (Classical.choose (hL.2 c₁ c₂ h1 h2 hc1 hc2) y0).2.1
                  (Relation.ReflTransGen.single ⟨d, h⟩))
                (Classical.choose (hR.2 c₁' c₂' h1' h2' hc1' hc2') z1).2.1)⟩
        · have hspec := Classical.choose_spec (hR.2 c₁ c₂ h1 h2 hc1 hc2)
          rw [hy1, hey1]
          rcases hcases1 z with hzx | ⟨c₁', c₂', h1', h2', hc1', hc2', z0, hz0, hez0⟩ |
              ⟨c₁', c₂', h1', h2', hc1', hc2', z1, hz1, hez1⟩
          · have hezeq : (e z).1 = x₂ := (hey_x2 z).mpr hzx
            rw [hzx, hezeq]
            exact ⟨fun h => False.elim (T.acyclic x₁
                (T.properAnc_of_properAnc_of_anc
                  (T.properAnc_of_edge_anc ⟨1, h1⟩ y1.2.1) (Relation.ReflTransGen.single ⟨d, h⟩))),
              fun h => False.elim (T.acyclic x₂
                (T.properAnc_of_properAnc_of_anc
                  (T.properAnc_of_edge_anc ⟨1,
                    h2⟩ (Classical.choose (hR.2 c₁ c₂ h1 h2 hc1 hc2) y1).2.1)
                  (Relation.ReflTransGen.single ⟨d, h⟩)))⟩
          · rw [hz0, hez0]
            exact ⟨fun h => False.elim (T.succ_anc_disjoint (by decide : (1 : Fin 2) ≠ 0) h1 h1'
                (T.anc_trans y1.2.1 (Relation.ReflTransGen.single ⟨d, h⟩)) z0.2.1),
              fun h => False.elim (T.succ_anc_disjoint (by decide : (1 : Fin 2) ≠ 0) h2 h2'
                (T.anc_trans (Classical.choose (hR.2 c₁ c₂ h1 h2 hc1 hc2) y1).2.1
                  (Relation.ReflTransGen.single ⟨d, h⟩))
                (Classical.choose (hL.2 c₁' c₂' h1' h2' hc1' hc2') z0).2.1)⟩
          · have h1e : c₁' = c₁ := Option.some.inj (h1'.symm.trans h1)
            have h2e : c₂' = c₂ := Option.some.inj (h2'.symm.trans h2)
            subst h1e; subst h2e
            rw [hz1, hez1]; exact hspec.2.1 y1 z1 d
      · -- `label` preservation
        intro y a
        rcases hcases1 y with hyx | ⟨c₁, c₂, h1, h2, hc1, hc2, y0, hy0, hey0⟩ |
            ⟨c₁, c₂, h1, h2, hc1, hc2, y1, hy1, hey1⟩
        · have hy : y = ⟨x₁, T.anc_refl x₁, hx1⟩ := Subtype.ext hyx
          rw [hy, he_root]; exact hlabx a
        · rw [hy0, hey0]; exact (Classical.choose_spec (hL.2 c₁ c₂ h1 h2 hc1 hc2)).2.2.1 y0 a
        · rw [hy1, hey1]; exact (Classical.choose_spec (hR.2 c₁ c₂ h1 h2 hc1 hc2)).2.2.1 y1 a
      · -- `HoleEdge` preservation
        intro y d
        rcases hcases1 y with hyx | ⟨c₁, c₂, h1, h2, hc1, hc2, y0, hy0, hey0⟩ |
            ⟨c₁, c₂, h1, h2, hc1, hc2, y1, hy1, hey1⟩
        · have hy : y = ⟨x₁, T.anc_refl x₁, hx1⟩ := Subtype.ext hyx
          rw [hy, he_root]; exact hhole_x d
        · rw [hy0, hey0]; exact (Classical.choose_spec (hL.2 c₁ c₂ h1 h2 hc1 hc2)).2.2.2 y0 d
        · rw [hy1, hey1]; exact (Classical.choose_spec (hR.2 c₁ c₂ h1 h2 hc1 hc2)).2.2.2 y1 d

/-- Preorder code of a pattern `p` in `T`. -/
@[expose] noncomputable def preorderCode (T : KOrderedTree 2 A n) (p : Pattern n)
  : List (PatCodeSym A) :=
  T.preorderCodeAux p p.root

theorem preorderCode_eq (T : KOrderedTree 2 A n) (p : Pattern n) :
    T.preorderCode p = T.preorderCodeAux p p.root := by rfl

theorem preorderCode_length (T : KOrderedTree 2 A n) {p : Pattern n} (hp : p.IsValid T) :
    (T.preorderCode p).length = p.size T := by
  classical
  have h := T.preorderCodeAux_length p p.root (Pattern.covers_root hp)
  have heq : (@Finset.filter _ (fun y => T.Anc p.root y ∧ p.Covers T y) (Classical.decPred _)
      Finset.univ) = p.coveredSet T := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pattern.mem_coveredSet]
    exact ⟨fun h => h.2, fun hy => ⟨Pattern.anc_root_of_covers hy, hy⟩⟩
  rw [preorderCode, Pattern.size_eq_card, ← heq]
  exact h

/-- Fixed-length padded preorder signature of a pattern of size `≤ m`. -/
noncomputable def paddedPreorderCode (T : KOrderedTree 2 A n) (m : ℕ) (p : Pattern n) :
    Fin m → Option (PatCodeSym A) :=
  fun i => (T.preorderCode p)[i.val]?

theorem preorderCode_eq_of_padded_eq (T : KOrderedTree 2 A n) {m : ℕ} {p₁ p₂ : Pattern n}
    (hp1 : p₁.IsValid T) (hp2 : p₂.IsValid T) (hs1 : p₁.size T ≤ m) (hs2 : p₂.size T ≤ m)
    (heq : T.paddedPreorderCode m p₁ = T.paddedPreorderCode m p₂) :
    T.preorderCode p₁ = T.preorderCode p₂ := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < m
  · exact congrFun heq ⟨i, hi⟩
  · have h1 : (T.preorderCode p₁).length ≤ i := by rw [T.preorderCode_length hp1]; omega
    have h2 : (T.preorderCode p₂).length ≤ i := by rw [T.preorderCode_length hp2]; omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]


end KOrderedTree

end Papers.arxiv_1704_08705
