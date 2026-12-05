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

public import Papers.arxiv_1704_08705.MinDag
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Patterns, Hierarchical Tree Definitions, and Induced Binary Trees

Formalizes the foundational definitions of Section 4 of `arXiv:1704.08705`:

* Subtree and context patterns (`Pattern`), covered node sets (`Pattern.Covers`, `coveredSet`),
  the pattern partial order (`Pattern.Subpat`, `Pattern.StrictSubpat`), and disjointness.
* Hierarchical definitions (`HierarchicalDef`), their logical structure vocabulary
  (`HierDefRel`, `hierDefLanguage`), direct subpatterns, boundary, branching-tree size, width,
  depth, and pattern equivalence (`PatternIso`, `inequivCount`).
* Full binary trees (`KOrderedTree.IsFullBinary`), LCA-induced binary subtrees on leaf subsets
  (`inducedBinaryTree`), and the exact vertex/edge-region partition lemma used by parallel tree
  contraction (Section 4.1) and $O(n / \log n)$ bridge decomposition (Section 4.2).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure

/-! ### Tree helper lemmas -/

namespace KOrderedTree

variable {k n : ℕ} {A : Type*}

/-- A node `v` is a leaf if it has no outgoing child edges. -/
@[expose] def IsLeaf (T : KOrderedTree k A n) (v : Fin n) : Prop :=
  ∀ i : Fin k, T.succ v i = none

theorem isLeaf_iff (T : KOrderedTree k A n) (v : Fin n) :
    T.IsLeaf v ↔ ∀ i : Fin k, T.succ v i = none := by rfl

/-- The finset of all leaves of `T`. -/
noncomputable def leaves (T : KOrderedTree k A n) : Finset (Fin n) :=
  let _ := Classical.decPred T.IsLeaf
  Finset.univ.filter T.IsLeaf

theorem mem_leaves_iff (T : KOrderedTree k A n) (v : Fin n) : v ∈ T.leaves ↔ T.IsLeaf v := by
  classical simp [leaves]

/-- Proper ancestor characterization `u ≺ v ↔ u ⪯ v ∧ u ≠ v`. -/
theorem properAnc_iff (T : KOrderedTree k A n) {u v : Fin n} :
    T.ProperAnc u v ↔ T.Anc u v ∧ u ≠ v :=
  ⟨fun h => ⟨Relation.TransGen.to_reflTransGen h, fun heq => T.acyclic u (heq ▸ h)⟩,
   fun ⟨ha, hne⟩ => (Relation.reflTransGen_iff_eq_or_transGen.mp ha).resolve_left hne.symm⟩

theorem properAnc_irrefl (T : KOrderedTree k A n) (u : Fin n) : ¬ T.ProperAnc u u :=
  T.acyclic u

theorem properAnc_trans (T : KOrderedTree k A n) {u v w : Fin n}
    (h1 : T.ProperAnc u v) (h2 : T.ProperAnc v w) : T.ProperAnc u w :=
  Relation.TransGen.trans h1 h2

theorem properAnc_of_anc_of_properAnc (T : KOrderedTree k A n) {u v w : Fin n}
    (h1 : T.Anc u v) (h2 : T.ProperAnc v w) : T.ProperAnc u w :=
  Relation.TransGen.trans_right h1 h2

theorem properAnc_of_properAnc_of_anc (T : KOrderedTree k A n) {u v w : Fin n}
    (h1 : T.ProperAnc u v) (h2 : T.Anc v w) : T.ProperAnc u w :=
  Relation.TransGen.trans_left h1 h2

theorem properAnc_of_edge_anc (T : KOrderedTree k A n) {u c v : Fin n}
    (he : T.Edge u c) (hcv : T.Anc c v) : T.ProperAnc u v :=
  Relation.TransGen.head' he hcv

/-- Every proper ancestor path `u ≺ v` begins with a unique child edge `u → c` with `c ⪯ v`. -/
theorem exists_first_child_of_properAnc (T : KOrderedTree k A n) {u v : Fin n}
    (h : T.ProperAnc u v) : ∃ (i : Fin k) (c : Fin n), T.succ u i = some c ∧ T.Anc c v := by
  induction h with
  | single he =>
      obtain ⟨i, hi⟩ := he
      exact ⟨i, _, hi, T.anc_refl _⟩
  | tail _ hst ih =>
      obtain ⟨i, c, hi, hcv⟩ := ih
      exact ⟨i, c, hi, T.anc_trans hcv (Relation.ReflTransGen.single hst)⟩

/-- Distinct children of the same parent have disjoint subtrees. -/
theorem succ_anc_disjoint (T : KOrderedTree k A n) {u c₁ c₂ v : Fin n} {i j : Fin k}
    (hij : i ≠ j) (h1 : T.succ u i = some c₁) (h2 : T.succ u j = some c₂)
    (ha1 : T.Anc c₁ v) (ha2 : T.Anc c₂ v) : False := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact T.dfsLt_irrefl v (Or.inr ⟨u, i, j, c₁, c₂, hlt, h1, h2, ha1, ha2⟩)
  · exact T.dfsLt_irrefl v (Or.inr ⟨u, j, i, c₂, c₁, hgt, h2, h1, ha2, ha1⟩)

/-- Uniqueness of the first child of `u` on the path to `v`. -/
theorem first_child_unique (T : KOrderedTree k A n) {u c₁ c₂ v : Fin n} {i j : Fin k}
    (h1 : T.succ u i = some c₁) (h2 : T.succ u j = some c₂)
    (ha1 : T.Anc c₁ v) (ha2 : T.Anc c₂ v) : i = j ∧ c₁ = c₂ := by
  by_cases hij : i = j
  · subst hij; exact ⟨rfl, Option.some.inj (h1.symm.trans h2)⟩
  · exact False.elim (T.succ_anc_disjoint hij h1 h2 ha1 ha2)

/-- If `u ≺ v` and `p` is the parent of `v`, then `u ⪯ p`. -/
theorem anc_parent_of_properAnc (T : KOrderedTree k A n) {u p v : Fin n}
    (huv : T.ProperAnc u v) (hpv : T.Edge p v) : T.Anc u p := by
  have hvne : v ≠ T.root := by
    rintro rfl; obtain ⟨i, hi⟩ := hpv; exact T.root_no_parent p i hi
  obtain ⟨_, _, huniq⟩ := T.unique_parent v hvne
  cases huv with
  | single he =>
      rw [(huniq u he).trans (huniq p hpv).symm]
      exact T.anc_refl p
  | tail huq hqv =>
      rename_i q
      have hqp : q = p := (huniq q hqv).trans (huniq p hpv).symm
      exact hqp ▸ Relation.TransGen.to_reflTransGen huq

/-- Every node `u` has a descendant leaf. -/
theorem exists_leaf_descendant (T : KOrderedTree k A n) (u : Fin n) :
    ∃ l : Fin n, T.Anc u l ∧ T.IsLeaf l := by
  have hwf := T.isAcyclic_iff_wf.mp T.acyclic
  induction u using hwf.induction with
  | h u ih =>
      by_cases hl : T.IsLeaf u
      · exact ⟨u, T.anc_refl u, hl⟩
      · simp only [IsLeaf, not_forall] at hl
        obtain ⟨i, hi⟩ := hl
        cases hs : T.succ u i with
        | none => exact absurd hs hi
        | some c =>
            obtain ⟨l, hcl, hll⟩ := ih c ⟨i, hs⟩
            exact ⟨l, T.anc_trans (Relation.ReflTransGen.single ⟨i, hs⟩) hcl, hll⟩

/-- A leaf has no proper descendants. -/
theorem eq_of_leaf_anc (T : KOrderedTree k A n) {l x : Fin n}
    (hl : T.IsLeaf l) (h : T.Anc l x) : x = l := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | hp
  · rfl
  · obtain ⟨i, c, hi, _⟩ := T.exists_first_child_of_properAnc hp
    rw [hl i] at hi; cases hi

/-- Every non-empty subset `S` of nodes has a unique least common ancestor (`Anc`-maximal common
ancestor of all elements of `S`). -/
theorem exists_unique_lca (T : KOrderedTree k A n) {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∃! w : Fin n, (∀ x ∈ S, T.Anc w x) ∧ (∀ a : Fin n, (∀ x ∈ S, T.Anc a x) → T.Anc a w) := by
  classical
  let C := Finset.univ.filter fun a : Fin n => ∀ x ∈ S, T.Anc a x
  have hCne : C.Nonempty := ⟨T.root, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x _ =>
    T.root_anc x⟩⟩
  let score : Fin n → ℕ := fun a => (Finset.univ.filter fun z => T.Anc z a).card
  obtain ⟨w, hwC, hwmax⟩ := C.exists_max_image score hCne
  have hwall : ∀ x ∈ S, T.Anc w x := (Finset.mem_filter.mp hwC).2
  obtain ⟨x₀, hx₀⟩ := hS
  have hle_w : ∀ a : Fin n, (∀ x ∈ S, T.Anc a x) → T.Anc a w := fun a ha => by
    rcases T.anc_total_of_anc (ha x₀ hx₀) (hwall x₀ hx₀) with haw | hwa
    · exact haw
    · have hle := hwmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
      have hsub : (Finset.univ.filter fun z => T.Anc z w) ⊆
          (Finset.univ.filter fun z => T.Anc z a) := fun z hz => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact T.anc_trans hz hwa
      have heq := Finset.eq_of_subset_of_card_le hsub hle
      have ha_mem : a ∈ Finset.univ.filter fun z => T.Anc z a := by simp [T.anc_refl]
      rw [← heq] at ha_mem
      exact (Finset.mem_filter.mp ha_mem).2
  exact ⟨w, ⟨hwall, hle_w⟩, fun w' ⟨h1, h2⟩ => T.anc_antisymm (hle_w w' h1) (h2 w hwall)⟩

/-- Least common ancestor of two nodes `u` and `v`. -/
noncomputable def lca (T : KOrderedTree k A n) (u v : Fin n) : Fin n :=
  Classical.choose (T.exists_unique_lca (S := {u, v}) (by simp))

theorem lca_anc_left (T : KOrderedTree k A n) (u v : Fin n) : T.Anc (T.lca u v) u :=
  (Classical.choose_spec (T.exists_unique_lca (S := {u, v}) (by simp))).1.1 u (by simp)

theorem lca_anc_right (T : KOrderedTree k A n) (u v : Fin n) : T.Anc (T.lca u v) v :=
  (Classical.choose_spec (T.exists_unique_lca (S := {u, v}) (by simp))).1.1 v (by simp)

theorem anc_lca_of_anc (T : KOrderedTree k A n) {a u v : Fin n}
    (hu : T.Anc a u) (hv : T.Anc a v) : T.Anc a (T.lca u v) :=
  (Classical.choose_spec (T.exists_unique_lca (S := {u, v}) (by simp))).1.2 a (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption)

/-- If `u` and `v` are `Anc`-incomparable, their `lca` splits them into distinct children. -/
theorem lca_splits_of_incomp (T : KOrderedTree k A n) {u v : Fin n}
    (h1 : ¬ T.Anc u v) (h2 : ¬ T.Anc v u) :
    ∃ (i j : Fin k) (c₁ c₂ : Fin n),
      i ≠ j ∧ T.succ (T.lca u v) i = some c₁ ∧ T.succ (T.lca u v) j = some c₂ ∧
      T.Anc c₁ u ∧ T.Anc c₂ v := by
  have hu : T.ProperAnc (T.lca u v) u :=
    T.properAnc_iff.mpr ⟨T.lca_anc_left u v, fun heq => h1 (heq ▸ T.lca_anc_right u v)⟩
  have hv : T.ProperAnc (T.lca u v) v :=
    T.properAnc_iff.mpr ⟨T.lca_anc_right u v, fun heq => h2 (heq ▸ T.lca_anc_left u v)⟩
  obtain ⟨i, c₁, hi, hc1⟩ := T.exists_first_child_of_properAnc hu
  obtain ⟨j, c₂, hj, hc2⟩ := T.exists_first_child_of_properAnc hv
  refine ⟨i, j, c₁, c₂, ?_, hi, hj, hc1, hc2⟩
  rintro rfl
  have hc : c₁ = c₂ := Option.some.inj (hi.symm.trans hj)
  subst hc
  have hle := T.anc_lca_of_anc hc1 hc2
  exact T.acyclic (T.lca u v) (Relation.TransGen.head' ⟨i, hi⟩ hle)

/-- `dfsLt` between incomparable nodes reduces to child index comparison at their `lca`. -/
theorem dfsLt_iff_properAnc_or_lca (T : KOrderedTree k A n) (u v : Fin n) :
    T.DfsLt u v ↔
      T.ProperAnc u v ∨
        ∃ (i j : Fin k) (c₁ c₂ : Fin n),
          i < j ∧ T.succ (T.lca u v) i = some c₁ ∧ T.succ (T.lca u v) j = some c₂ ∧
          T.Anc c₁ u ∧ T.Anc c₂ v := by
  constructor
  · rintro (hp | ⟨p, i, j, c₁, c₂, hij, hi, hj, ha1, ha2⟩)
    · exact Or.inl hp
    · right
      have hpu : T.Anc p u := T.anc_trans (Relation.ReflTransGen.single ⟨i, hi⟩) ha1
      have hpv : T.Anc p v := T.anc_trans (Relation.ReflTransGen.single ⟨j, hj⟩) ha2
      have hpl : T.Anc p (T.lca u v) := T.anc_lca_of_anc hpu hpv
      have hlp : T.lca u v = p := by
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hpl with rfl | hpp
        · rfl
        · obtain ⟨r, c, hr, hcl⟩ := T.exists_first_child_of_properAnc hpp
          have h1 := (T.first_child_unique hr hi (T.anc_trans hcl (T.lca_anc_left u v)) ha1).1
          have h2 := (T.first_child_unique hr hj (T.anc_trans hcl (T.lca_anc_right u v)) ha2).1
          omega
      rw [hlp]; exact ⟨i, j, c₁, c₂, hij, hi, hj, ha1, ha2⟩
  · rintro (hp | ⟨i, j, c₁, c₂, hij, hi, hj, ha1, ha2⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨T.lca u v, i, j, c₁, c₂, hij, hi, hj, ha1, ha2⟩

end KOrderedTree

/-! ### Patterns and the pattern partial order -/

/-- A pattern in a `k`-ordered tree on `Fin n`: either a subtree pattern `v` or a context pattern
`(v, w)` with hole `w` (Section 4). -/
inductive Pattern (n : ℕ) : Type where
  /-- Subtree pattern rooted at `v`, covering all descendants of `v`. -/
  | subtree (v : Fin n) : Pattern n
  /-- Context pattern `(v, w)` covering descendants of `v` that are not descendants of `w`. -/
  | context (v w : Fin n) : Pattern n
  deriving DecidableEq

/-- Equivalence encoding `Pattern n` as `Fin n ⊕ (Fin n × Fin n)`. -/
def patternEquiv (n : ℕ) : Pattern n ≃ Fin n ⊕ (Fin n × Fin n) where
  toFun := fun | .subtree v => .inl v | .context v w => .inr (v, w)
  invFun := fun | .inl v => .subtree v | .inr (v, w) => .context v w
  left_inv := fun | .subtree _ => rfl | .context _ _ => rfl
  right_inv := fun | .inl _ => rfl | .inr (_, _) => rfl

instance (n : ℕ) : Fintype (Pattern n) :=
  Fintype.ofEquiv _ (patternEquiv n).symm

namespace Pattern

variable {k n : ℕ} {A : Type*}

/-- Root node of a pattern. -/
@[expose] def root : Pattern n → Fin n
  | .subtree v => v
  | .context v _ => v

theorem root_subtree (v : Fin n) : (Pattern.subtree v).root = v := by rfl
theorem root_context (v w : Fin n) : (Pattern.context v w).root = v := by rfl

/-- Whether a pattern is a context pattern (rank 1) rather than a subtree pattern (rank 0). -/
@[expose] def isContext : Pattern n → Bool
  | .subtree _ => false
  | .context _ _ => true

theorem isContext_subtree (v : Fin n) : (Pattern.subtree v).isContext = false := by rfl
theorem isContext_context (v w : Fin n) : (Pattern.context v w).isContext = true := by rfl

/-- Validity of a pattern in `T`: subtree patterns are always valid; a context pattern `(v, w)` is
valid iff `w` is a proper descendant of `v`. -/
@[expose] def IsValid (T : KOrderedTree k A n) : Pattern n → Prop
  | .subtree _ => True
  | .context v w => T.ProperAnc v w

theorem isValid_subtree (T : KOrderedTree k A n) (v : Fin n) :
    (Pattern.subtree v).IsValid T ↔ True := by rfl
theorem isValid_context (T : KOrderedTree k A n) (v w : Fin n) :
    (Pattern.context v w).IsValid T ↔ T.ProperAnc v w := by rfl

/-- Membership in the covered node set `V[p]` of a pattern `p` in `T`. -/
@[expose] def Covers (T : KOrderedTree k A n) : Pattern n → Fin n → Prop
  | .subtree v, x => T.Anc v x
  | .context v w, x => T.Anc v x ∧ ¬ T.Anc w x

theorem covers_subtree (T : KOrderedTree k A n) (v x : Fin n) :
    (Pattern.subtree v).Covers T x ↔ T.Anc v x := by rfl
theorem covers_context (T : KOrderedTree k A n) (v w x : Fin n) :
    (Pattern.context v w).Covers T x ↔ T.Anc v x ∧ ¬ T.Anc w x := by rfl

/-- For a context pattern `(v, w)`, `holeEdge T p u i` holds iff the hole `w` is the `i`-th child
of `u` in `T`. For a subtree pattern it is always `False`. -/
@[expose] def HoleEdge (T : KOrderedTree k A n) : Pattern n → Fin n → Fin k → Prop
  | .subtree _, _, _ => False
  | .context _ w, u, i => T.succ u i = some w

theorem holeEdge_subtree (T : KOrderedTree k A n) (v u : Fin n) (i : Fin k) :
    (Pattern.subtree v).HoleEdge T u i ↔ False := by rfl
theorem holeEdge_context (T : KOrderedTree k A n) (v w u : Fin n) (i : Fin k) :
    (Pattern.context v w).HoleEdge T u i ↔ T.succ u i = some w := by rfl

/-- The finset `V[p]` of nodes covered by `p`. -/
noncomputable def coveredSet (T : KOrderedTree k A n) (p : Pattern n) : Finset (Fin n) :=
  let _ := Classical.decPred (p.Covers T)
  Finset.univ.filter (p.Covers T)

/-- Number of nodes `|T[p]|` covered by `p`. -/
noncomputable def size (T : KOrderedTree k A n) (p : Pattern n) : ℕ :=
  (p.coveredSet T).card

theorem size_eq_card (T : KOrderedTree k A n) (p : Pattern n) :
    p.size T = (p.coveredSet T).card := by rfl

theorem mem_coveredSet (T : KOrderedTree k A n) (p : Pattern n) (x : Fin n) :
    x ∈ p.coveredSet T ↔ p.Covers T x := by
  classical simp [coveredSet]

/-- Subpattern partial order `q ≤ p` (`V[q] ⊆ V[p]`). -/
@[expose] def Subpat (T : KOrderedTree k A n) (q p : Pattern n) : Prop :=
  ∀ x, q.Covers T x → p.Covers T x

theorem subpat_iff (T : KOrderedTree k A n) (q p : Pattern n) :
    q.Subpat T p ↔ ∀ x, q.Covers T x → p.Covers T x := by rfl

/-- Strict subpattern order `q < p` (`q ≤ p ∧ q ≠ p`). -/
@[expose] def StrictSubpat (T : KOrderedTree k A n) (q p : Pattern n) : Prop :=
  q.Subpat T p ∧ q ≠ p

theorem strictSubpat_iff (T : KOrderedTree k A n) (q p : Pattern n) :
    q.StrictSubpat T p ↔ q.Subpat T p ∧ q ≠ p := by rfl

/-- Disjointness of two patterns (`V[p] ∩ V[q] = ∅`). -/
@[expose] def Disjoint (T : KOrderedTree k A n) (p q : Pattern n) : Prop :=
  ∀ x, ¬ (p.Covers T x ∧ q.Covers T x)

/-- Every valid pattern covers its own root. -/
theorem covers_root {T : KOrderedTree k A n} {p : Pattern n} (hp : p.IsValid T) :
    p.Covers T p.root := by
  cases p with
  | subtree v => exact T.anc_refl v
  | context v w =>
      exact ⟨T.anc_refl v, fun hwv => T.acyclic v (T.properAnc_of_properAnc_of_anc hp hwv)⟩

/-- Every covered node is a descendant of the pattern's root. -/
theorem anc_root_of_covers {T : KOrderedTree k A n} {p : Pattern n} {x : Fin n}
    (h : p.Covers T x) : T.Anc p.root x := by
  cases p with
  | subtree v => exact h
  | context v w => exact h.1

/-- Covered sets are convex along ancestor paths. -/
theorem covers_convex {T : KOrderedTree k A n} {p : Pattern n} {x y z : Fin n}
    (hx : p.Covers T x) (hxy : T.Anc x y) (hyz : T.Anc y z) (hz : p.Covers T z) :
    p.Covers T y := by
  cases p with
  | subtree v => exact T.anc_trans hx hxy
  | context v w => exact ⟨T.anc_trans hx.1 hxy, fun hwy => hz.2 (T.anc_trans hwy hyz)⟩

/-- Two valid patterns covering the same set of nodes are equal. -/
theorem covers_ext {T : KOrderedTree k A n} {p q : Pattern n}
    (hp : p.IsValid T) (hq : q.IsValid T) (h : ∀ x, p.Covers T x ↔ q.Covers T x) : p = q := by
  have hroot : p.root = q.root :=
    T.anc_antisymm (anc_root_of_covers ((h q.root).mpr (covers_root hq)))
      (anc_root_of_covers ((h p.root).mp (covers_root hp)))
  cases p with
  | subtree v₁ =>
      cases q with
      | subtree v₂ => simp only [root] at hroot; rw [hroot]
      | context v₂ w₂ =>
          simp only [root] at hroot; subst hroot
          have hw : (subtree v₁).Covers T w₂ := Relation.TransGen.to_reflTransGen hq
          exact False.elim (((h w₂).mp hw).2 (T.anc_refl w₂))
  | context v₁ w₁ =>
      cases q with
      | subtree v₂ =>
          simp only [root] at hroot; subst hroot
          have hw : (subtree v₁).Covers T w₁ := Relation.TransGen.to_reflTransGen hp
          exact False.elim (((h w₁).mpr hw).2 (T.anc_refl w₁))
      | context v₂ w₂ =>
          simp only [root] at hroot; subst hroot
          have h12 : T.Anc w₂ w₁ := by
            by_contra hnot
            have : (context v₁ w₂).Covers T w₁ := ⟨Relation.TransGen.to_reflTransGen hp, hnot⟩
            exact ((h w₁).mpr this).2 (T.anc_refl w₁)
          have h21 : T.Anc w₁ w₂ := by
            by_contra hnot
            have : (context v₁ w₁).Covers T w₂ := ⟨Relation.TransGen.to_reflTransGen hq, hnot⟩
            exact ((h w₂).mp this).2 (T.anc_refl w₂)
          rw [T.anc_antisymm h12 h21]

theorem subpat_refl (T : KOrderedTree k A n) (p : Pattern n) : p.Subpat T p := fun _ h => h

theorem subpat_trans {T : KOrderedTree k A n} {p q r : Pattern n}
    (h1 : p.Subpat T q) (h2 : q.Subpat T r) : p.Subpat T r := fun x hx => h2 x (h1 x hx)

theorem subpat_antisymm {T : KOrderedTree k A n} {p q : Pattern n}
    (hp : p.IsValid T) (hq : q.IsValid T) (h1 : p.Subpat T q) (h2 : q.Subpat T p) : p = q :=
  covers_ext hp hq fun x => ⟨h1 x, h2 x⟩

theorem strictSubpat_trans {T : KOrderedTree k A n} {p q r : Pattern n}
    (hp : p.IsValid T) (hq : q.IsValid T) (h1 : p.StrictSubpat T q) (h2 : q.StrictSubpat T r) :
    p.StrictSubpat T r :=
  ⟨subpat_trans h1.1 h2.1, fun heq => h1.2 (subpat_antisymm hp hq h1.1 (heq ▸ h2.1))⟩

theorem strictSubpat_card_lt {T : KOrderedTree k A n} {q p : Pattern n}
    (hq : q.IsValid T) (hp : p.IsValid T) (h : q.StrictSubpat T p) : q.size T < p.size T := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx => (mem_coveredSet T p x).mpr (h.1 x ((mem_coveredSet T q x).mp hx)),
    fun heq => h.2 (covers_ext hq hp fun x => ?_)⟩
  rw [← mem_coveredSet T q x, ← mem_coveredSet T p x, heq]

theorem size_pos {T : KOrderedTree k A n} {p : Pattern n} (hp : p.IsValid T) : 0 < p.size T :=
  Finset.card_pos.mpr ⟨p.root, (mem_coveredSet T p p.root).mpr (covers_root hp)⟩

theorem subpat_subtree_root (T : KOrderedTree k A n) (p : Pattern n) :
    p.Subpat T (.subtree T.root) :=
  fun x _ => T.root_anc x

theorem disjoint_symm {T : KOrderedTree k A n} {p q : Pattern n} (h : p.Disjoint T q) :
    q.Disjoint T p :=
  fun x ⟨hq, hp⟩ => h x ⟨hp, hq⟩

theorem not_disjoint_of_subpat {T : KOrderedTree k A n} {p q : Pattern n}
    (hp : p.IsValid T) (h : p.Subpat T q) : ¬ p.Disjoint T q :=
  fun hd => hd p.root ⟨covers_root hp, h p.root (covers_root hp)⟩

/-- Every valid context pattern `(v, w)` has a unique parent `u ∈ V[(v, w)]` and index `i` with
`T.succ u i = some w`. -/
theorem exists_unique_holeEdge {T : KOrderedTree k A n} {v w : Fin n} (hvw : T.ProperAnc v w) :
    ∃! p : Fin n × Fin k, (context v w).Covers T p.1 ∧ T.succ p.1 p.2 = some w := by
  have hwne : w ≠ T.root := by
    rintro rfl
    exact T.acyclic T.root (T.properAnc_of_anc_of_properAnc (T.root_anc v) hvw)
  obtain ⟨u, ⟨i, hi⟩, huniq⟩ := T.unique_parent w hwne
  refine ⟨(u, i), ⟨⟨T.anc_parent_of_properAnc hvw ⟨i, hi⟩, fun hwu =>
    T.acyclic w (Relation.TransGen.tail' hwu ⟨i, hi⟩)⟩, hi⟩, ?_⟩
  rintro ⟨u', i'⟩ ⟨_, hi'⟩
  have hu' : u' = u := huniq u' ⟨i', hi'⟩
  subst hu'
  exact Prod.ext rfl (T.edge_disjoint u' i' i w hi' hi)

/-- A pattern `p` is hidden in a proper-ancestor edge `(u, v)` (`T.ProperAnc u v`) if `V[p]` lies
inside the edge-region `{ x | T.Anc u' x ∧ ¬ T.Anc v x }` where `u'` is the child of `u` toward
`v`. -/
@[expose] def HiddenInEdge (T : KOrderedTree k A n) (p : Pattern n) (u v : Fin n) : Prop :=
  ∃ u', T.Edge u u' ∧ T.Anc u' v ∧ ∀ x, p.Covers T x → T.Anc u' x ∧ ¬ T.Anc v x

theorem not_hiddenInEdge_of_edge {T : KOrderedTree k A n} {p : Pattern n} (hp : p.IsValid T)
    {u v : Fin n} (he : T.Edge u v) : ¬ p.HiddenInEdge T u v := by
  rintro ⟨u', huu', hu'v, hcov⟩
  have hcov_r := hcov p.root (covers_root hp)
  obtain ⟨i, hi⟩ := he
  obtain ⟨j, hj⟩ := huu'
  have hu'_eq : u' = v := (T.first_child_unique hj hi hu'v (T.anc_refl v)).2
  exact hcov_r.2 (hu'_eq ▸ hcov_r.1)

end Pattern

/-! ### Hierarchical definitions, vocabulary, width, depth, and pattern equivalence -/

/-- Relation symbols for a hierarchical definition `(T, P)`: the ancestor-representation relations
of `T` together with unary `subPat(v)` (`v ∈ P`) and binary `ctxPat(v, w)` (`(v, w) ∈ P`). -/
inductive HierDefRel (k : ℕ) (A : Type*) : ℕ → Type _ where
  /-- The `i`-th child edge relation `Eᵢ`. -/
  | edge (i : Fin k) : HierDefRel k A 2
  /-- The unary node-label relation `Pₐ`. -/
  | label (a : A) : HierDefRel k A 1
  /-- The ancestor relation `u ⪯ v`. -/
  | anc : HierDefRel k A 2
  /-- Unary relation selecting subtree patterns `v ∈ P`. -/
  | subPat : HierDefRel k A 1
  /-- Binary relation selecting context patterns `(v, w) ∈ P`. -/
  | ctxPat : HierDefRel k A 2
  deriving DecidableEq

/-- First-order relational vocabulary of a hierarchical definition `(T, P)` (Section 4). -/
@[expose] def hierDefLanguage (k : ℕ) (A : Type*) : FirstOrder.Language where
  Functions _ := Empty
  Relations := HierDefRel k A

instance (k : ℕ) (A : Type*) (n : ℕ) : IsEmpty ((hierDefLanguage k A).Functions n) :=
  inferInstanceAs (IsEmpty Empty)

instance (k : ℕ) (A : Type*) : (hierDefLanguage k A).IsRelational := fun _ => inferInstance

/-- A hierarchical definition `P` of a `k`-ordered tree `T`: a well-nested set of valid patterns
containing the largest pattern `Pattern.subtree T.root` (Section 4). -/
@[ext] structure HierarchicalDef {k n : ℕ} {A : Type*} (T : KOrderedTree k A n) where
  /-- The set of patterns in `P`. -/
  patterns : Finset (Pattern n)
  /-- Every pattern in `P` is valid in `T`. -/
  all_valid : ∀ p ∈ patterns, p.IsValid T
  /-- `P` contains the largest pattern (the root of `T`). -/
  root_mem : Pattern.subtree T.root ∈ patterns
  /-- `P` is well-nested: any two patterns are disjoint or comparable. -/
  well_nested : ∀ p ∈ patterns, ∀ q ∈ patterns,
    p.Disjoint T q ∨ p.Subpat T q ∨ q.Subpat T p

namespace HierarchicalDef

variable {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}

/-- First-order structure representing `(T, P)`. -/
@[instance_reducible, expose]
def toStructure (P : HierarchicalDef T) : (hierDefLanguage k A).Structure (Fin n) where
  funMap f := f.elim
  RelMap := fun {r} R xs => match r, R with
    | _, .edge i => T.succ (xs 0) i = some (xs 1)
    | _, .label a => T.label (xs 0) a
    | _, .anc => T.Anc (xs 0) (xs 1)
    | _, .subPat => Pattern.subtree (xs 0) ∈ P.patterns
    | _, .ctxPat => Pattern.context (xs 0) (xs 1) ∈ P.patterns

/-- Ordered structure representing `(T, P)`. -/
@[expose] def toOrderedStruct (P : HierarchicalDef T) :
    OrderedStruct (hierDefLanguage k A) where
  size := n
  size_pos := T.size_pos
  input := P.toStructure

/-- `q` is a direct subpattern of `p` in `P` (`q ⋖ p`). -/
@[expose] def DirectSubpat (P : HierarchicalDef T) (q p : Pattern n) : Prop :=
  q ∈ P.patterns ∧ p ∈ P.patterns ∧ q.StrictSubpat T p ∧
    ∀ r ∈ P.patterns, q.StrictSubpat T r → ¬ r.StrictSubpat T p

theorem directSubpat_iff (P : HierarchicalDef T) (q p : Pattern n) :
    P.DirectSubpat q p ↔ q ∈ P.patterns ∧ p ∈ P.patterns ∧ q.StrictSubpat T p ∧
      ∀ r ∈ P.patterns, q.StrictSubpat T r → ¬ r.StrictSubpat T p := by rfl

/-- Finset of all direct subpatterns of `p` in `P`. -/
noncomputable def directSubpats (P : HierarchicalDef T) (p : Pattern n) : Finset (Pattern n) :=
  let _ := Classical.decPred fun q => P.DirectSubpat q p
  P.patterns.filter fun q => P.DirectSubpat q p

theorem mem_directSubpats (P : HierarchicalDef T) {q p : Pattern n} :
    q ∈ P.directSubpats p ↔ P.DirectSubpat q p := by
  classical
  simp only [directSubpats, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Distinct direct subpatterns of the same pattern `p` are pairwise disjoint. -/
theorem directSubpat_disjoint (P : HierarchicalDef T) {p q₁ q₂ : Pattern n}
    (h1 : P.DirectSubpat q₁ p) (h2 : P.DirectSubpat q₂ p) (hne : q₁ ≠ q₂) :
    q₁.Disjoint T q₂ := by
  rcases P.well_nested q₁ h1.1 q₂ h2.1 with hd | hle | hge
  · exact hd
  · exact False.elim (h1.2.2.2 q₂ h2.1 ⟨hle, hne⟩ h2.2.2.1)
  · exact False.elim (h2.2.2.2 q₁ h1.1 ⟨hge, hne.symm⟩ h1.2.2.1)

/-- Every strict subpattern `q ∈ P` of `p ∈ P` is contained in some direct subpattern of `p`. -/
theorem exists_directSubpat_of_strictSubpat (P : HierarchicalDef T) {q p : Pattern n}
    (hq : q ∈ P.patterns) (hp : p ∈ P.patterns) (hqp : q.StrictSubpat T p) :
    ∃ r, P.DirectSubpat r p ∧ q.Subpat T r := by
  classical
  let S := P.patterns.filter fun r => q.Subpat T r ∧ r.StrictSubpat T p
  have hSne : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, Pattern.subpat_refl T q, hqp⟩⟩
  obtain ⟨r, hrS, hrmax⟩ := S.exists_max_image (Pattern.size T) hSne
  obtain ⟨hrP, hqr, hrp⟩ := Finset.mem_filter.mp hrS
  refine ⟨r, ⟨hrP, hp, hrp, fun s hsP hrs hsp => ?_⟩, hqr⟩
  have hsS : s ∈ S := Finset.mem_filter.mpr ⟨hsP, Pattern.subpat_trans hqr hrs.1, hsp⟩
  have hle := hrmax s hsS
  have hlt := Pattern.strictSubpat_card_lt (P.all_valid r hrP) (P.all_valid s hsP) hrs
  omega

/-- Every pattern `p ∈ P` except the root has a unique direct superpattern in `P`. -/
theorem exists_unique_parent (P : HierarchicalDef T) {q : Pattern n}
    (hq : q ∈ P.patterns) (hne : q ≠ .subtree T.root) :
    ∃! p, P.DirectSubpat q p := by
  classical
  let S := P.patterns.filter fun p => q.StrictSubpat T p
  have hSne : S.Nonempty :=
    ⟨.subtree T.root, Finset.mem_filter.mpr ⟨P.root_mem, Pattern.subpat_subtree_root T q, hne⟩⟩
  obtain ⟨p, hpS, hpmin⟩ := S.exists_min_image (Pattern.size T) hSne
  obtain ⟨hpP, hqp⟩ := Finset.mem_filter.mp hpS
  have hdir : P.DirectSubpat q p := ⟨hq, hpP, hqp, fun r hrP hqr hrp => by
    have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hrP, hqr⟩
    have hle := hpmin r hrS
    have hlt := Pattern.strictSubpat_card_lt (P.all_valid r hrP) (P.all_valid p hpP) hrp
    omega⟩
  refine ⟨p, hdir, fun p' hp' => ?_⟩
  rcases P.well_nested p hpP p' hp'.2.1 with hd | hle | hge
  · exact False.elim (Pattern.not_disjoint_of_subpat (P.all_valid q hq) hqp.1
      (fun x ⟨hqx, hpx⟩ => hd x ⟨hpx, hp'.2.2.1.1 x hqx⟩))
  · by_contra hne'
    exact hp'.2.2.2 p hpP hqp ⟨hle, Ne.symm hne'⟩
  · by_contra hne'
    exact hdir.2.2.2 p' hp'.2.1 hp'.2.2.1 ⟨hge, hne'⟩

/-- The boundary `∂p = V[p] \ ⋃_{q ⋖ p} V[q]` of a pattern `p ∈ P`. -/
noncomputable def boundary (P : HierarchicalDef T) (p : Pattern n) : Finset (Fin n) :=
  let _ := Classical.decPred fun x => ∀ q ∈ P.directSubpats p, ¬ q.Covers T x
  (p.coveredSet T).filter fun x => ∀ q ∈ P.directSubpats p, ¬ q.Covers T x

theorem mem_boundary (P : HierarchicalDef T) {p : Pattern n} {x : Fin n} :
    x ∈ P.boundary p ↔ p.Covers T x ∧ ∀ q, P.DirectSubpat q p → ¬ q.Covers T x := by
  classical
  simp only [boundary, Finset.mem_filter, Pattern.mem_coveredSet, mem_directSubpats]

/-- Size of the branching tree of `p` in `P`: `|∂p| + |{ q ∈ P | q ⋖ p }|`. -/
noncomputable def branchingSize (P : HierarchicalDef T) (p : Pattern n) : ℕ :=
  (P.boundary p).card + (P.directSubpats p).card

/-- Width of `P`: maximum branching-tree size over all `p ∈ P`. -/
noncomputable def width (P : HierarchicalDef T) : ℕ :=
  P.patterns.sup P.branchingSize

theorem branchingSize_le_width (P : HierarchicalDef T) {p : Pattern n} (hp : p ∈ P.patterns) :
    P.branchingSize p ≤ P.width :=
  Finset.le_sup (f := P.branchingSize) hp

theorem branchingSize_eq (P : HierarchicalDef T) (p : Pattern n) :
    P.branchingSize p = (P.boundary p).card + (P.directSubpats p).card := by rfl

theorem width_le_iff (P : HierarchicalDef T) {w : ℕ} :
    P.width ≤ w ↔ ∀ p ∈ P.patterns, P.branchingSize p ≤ w := by
  exact Finset.sup_le_iff

/-- Height of the subtree of the pattern tree rooted at `p` (well-founded on `p.size T`). -/
noncomputable def patDepth (P : HierarchicalDef T) (p : Pattern n) : ℕ :=
  (InvImage.wf (Pattern.size T) Nat.lt_wfRel.wf).fix
    (fun p rec =>
      @dite _ (p ∈ P.patterns) (Classical.dec _)
        (fun hp =>
          @ite _ (P.directSubpats p).Nonempty (Classical.dec _)
            (1 + (P.directSubpats p).attach.sup fun q =>
              rec q.1 (Pattern.strictSubpat_card_lt
                (P.all_valid q.1 ((P.mem_directSubpats.mp q.2).1))
                (P.all_valid p hp) (P.mem_directSubpats.mp q.2).2.2.1))
            0)
        (fun _ => 0)) p

theorem patDepth_eq (P : HierarchicalDef T) {p : Pattern n} (hp : p ∈ P.patterns) :
    P.patDepth p = @ite _ (P.directSubpats p).Nonempty (Classical.dec _)
      (1 + (P.directSubpats p).sup P.patDepth) 0 := by
  classical
  conv_lhs => unfold patDepth
  rw [WellFounded.fix_eq]
  simp only [hp, ↓reduceDIte]
  split_ifs with hne
  · congr 1
    apply le_antisymm
    · refine Finset.sup_le fun q _ => Finset.le_sup (f := P.patDepth) q.2
    · refine Finset.sup_le fun q hq =>
        Finset.le_sup (f := fun x : {x // x ∈ P.directSubpats p} => P.patDepth x.1)
          (Finset.mem_attach _ ⟨q, hq⟩)
  · rfl

/-- Depth of `P`: height of the pattern tree (rooted at `Pattern.subtree T.root`). -/
noncomputable def depth (P : HierarchicalDef T) : ℕ :=
  P.patDepth (.subtree T.root)

theorem depth_eq_patDepth_root (P : HierarchicalDef T) :
    P.depth = P.patDepth (.subtree T.root) := by rfl

theorem patDepth_lt_of_directSubpat (P : HierarchicalDef T) {q p : Pattern n}
    (h : P.DirectSubpat q p) : P.patDepth q < P.patDepth p := by
  classical
  rw [P.patDepth_eq h.2.1]
  have hne : (P.directSubpats p).Nonempty := ⟨q, P.mem_directSubpats.mpr h⟩
  simp only [hne, ↓reduceIte]
  have hle : P.patDepth q ≤ (P.directSubpats p).sup P.patDepth :=
    Finset.le_sup (f := P.patDepth) (P.mem_directSubpats.mpr h)
  omega

theorem patDepth_lt_of_strictSubpat (P : HierarchicalDef T) {q p : Pattern n}
    (hq : q ∈ P.patterns) (hp : p ∈ P.patterns) (hqp : q.StrictSubpat T p) :
    P.patDepth q < P.patDepth p := by
  have hwf := InvImage.wf (Pattern.size T) Nat.lt_wfRel.wf
  induction p using hwf.induction generalizing q with
  | h p ih =>
      obtain ⟨r, hrp, hqr⟩ := P.exists_directSubpat_of_strictSubpat hq hp hqp
      by_cases heq : q = r
      · subst heq; exact P.patDepth_lt_of_directSubpat hrp
      · have h1 := ih r (Pattern.strictSubpat_card_lt (P.all_valid r hrp.1)
          (P.all_valid p hp) hrp.2.2.1) hq hrp.1 ⟨hqr, heq⟩
        exact lt_trans h1 (P.patDepth_lt_of_directSubpat hrp)

theorem patDepth_le_depth (P : HierarchicalDef T) {p : Pattern n} (hp : p ∈ P.patterns) :
    P.patDepth p ≤ P.depth := by
  by_cases heq : p = .subtree T.root
  · subst heq; exact le_rfl
  · exact le_of_lt (P.patDepth_lt_of_strictSubpat hp P.root_mem
      ⟨Pattern.subpat_subtree_root T p, heq⟩)

/-- Bounding `patDepth` using any strictly monotone rank function on `P.patterns`. -/
theorem patDepth_le_of_rank (P : HierarchicalDef T) (rank : Pattern n → ℕ)
    (hmono : ∀ q p, P.DirectSubpat q p → rank q < rank p) :
    ∀ p ∈ P.patterns, P.patDepth p ≤ rank p := by
  have hwf := InvImage.wf (Pattern.size T) Nat.lt_wfRel.wf
  intro p hp
  induction p using hwf.induction with
  | h p ih =>
      classical
      rw [P.patDepth_eq hp]
      split_ifs with hne
      · obtain ⟨q, hq⟩ := hne
        have hsup : (P.directSubpats p).sup P.patDepth + 1 ≤ rank p := by
          have : ∀ r ∈ P.directSubpats p, P.patDepth r + 1 ≤ rank p := fun r hr => by
            have hdir := P.mem_directSubpats.mp hr
            have h1 := ih r (Pattern.strictSubpat_card_lt (P.all_valid r hdir.1)
              (P.all_valid p hp) hdir.2.2.1) hdir.1
            have h2 := hmono r p hdir
            omega
          have hle : (P.directSubpats p).sup P.patDepth ≤ rank p - 1 :=
            Finset.sup_le fun r hr => by have := this r hr; omega
          have := this q hq; omega
        omega
      · exact Nat.zero_le _

/-- Equivalence of two patterns `p₁, p₂ ∈ P`: isomorphism of `(T[p₁], P[p₁])` and `(T[p₂], P[p₂])`
(preserving child edges, labels, hole-attachment edges for context patterns, and subpatterns in
`P`). -/
@[expose] def PatternIso (P : HierarchicalDef T) (p₁ p₂ : Pattern n) : Prop :=
  ∃ e : {x : Fin n // p₁.Covers T x} ≃ {x : Fin n // p₂.Covers T x},
    (p₁.isContext = p₂.isContext) ∧
    (∀ x y i, T.succ x.1 i = some y.1 ↔ T.succ (e x).1 i = some (e y).1) ∧
    (∀ x a, T.label x.1 a ↔ T.label (e x).1 a) ∧
    (∀ x i, p₁.HoleEdge T x.1 i ↔ p₂.HoleEdge T (e x).1 i) ∧
    (∀ x, (Pattern.subtree x.1 ∈ P.patterns ∧ (Pattern.subtree x.1).Subpat T p₁) ↔
      (Pattern.subtree (e x).1 ∈ P.patterns ∧ (Pattern.subtree (e x).1).Subpat T p₂)) ∧
    (∀ x y, (Pattern.context x.1 y.1 ∈ P.patterns ∧ (Pattern.context x.1 y.1).Subpat T p₁) ↔
      (Pattern.context (e x).1 (e y).1 ∈ P.patterns ∧
        (Pattern.context (e x).1 (e y).1).Subpat T p₂)) ∧
    (∀ x, (∃ w₁, p₁ = Pattern.context p₁.root w₁ ∧
        Pattern.context x.1 w₁ ∈ P.patterns ∧ (Pattern.context x.1 w₁).Subpat T p₁) ↔
      (∃ w₂, p₂ = Pattern.context p₂.root w₂ ∧
        Pattern.context (e x).1 w₂ ∈ P.patterns ∧ (Pattern.context (e x).1 w₂).Subpat T p₂))

theorem patternIso_refl (P : HierarchicalDef T) (p : Pattern n) : P.PatternIso p p :=
  ⟨Equiv.refl _, rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem patternIso_symm (P : HierarchicalDef T) {p₁ p₂ : Pattern n}
    (h : P.PatternIso p₁ p₂) : P.PatternIso p₂ p₁ := by
  obtain ⟨e, hc, hsucc, hlab, hhole, hsub, hctx, hctxh⟩ := h
  refine ⟨e.symm, hc.symm, fun x y i => ?_, fun x a => ?_, fun x i => ?_,
    fun x => ?_, fun x y => ?_, fun x => ?_⟩
  · simpa using (hsucc (e.symm x) (e.symm y) i).symm
  · simpa using (hlab (e.symm x) a).symm
  · simpa using (hhole (e.symm x) i).symm
  · simpa using (hsub (e.symm x)).symm
  · simpa using (hctx (e.symm x) (e.symm y)).symm
  · simpa using (hctxh (e.symm x)).symm

theorem patternIso_trans (P : HierarchicalDef T) {p₁ p₂ p₃ : Pattern n}
    (h1 : P.PatternIso p₁ p₂) (h2 : P.PatternIso p₂ p₃) : P.PatternIso p₁ p₃ := by
  obtain ⟨e1, hc1, hs1, hl1, hh1, hsub1, hctx1, hctxh1⟩ := h1
  obtain ⟨e2, hc2, hs2, hl2, hh2, hsub2, hctx2, hctxh2⟩ := h2
  exact ⟨e1.trans e2, hc1.trans hc2,
    fun x y i => (hs1 x y i).trans (hs2 (e1 x) (e1 y) i),
    fun x a => (hl1 x a).trans (hl2 (e1 x) a),
    fun x i => (hh1 x i).trans (hh2 (e1 x) i),
    fun x => (hsub1 x).trans (hsub2 (e1 x)),
    fun x y => (hctx1 x y).trans (hctx2 (e1 x) (e1 y)),
    fun x => (hctxh1 x).trans (hctxh2 (e1 x))⟩

/-- Setoid on `{p // p ∈ P.patterns}` induced by `PatternIso`. -/
@[expose] def patternSetoid (P : HierarchicalDef T) : Setoid {p : Pattern n // p ∈ P.patterns} where
  r a b := P.PatternIso a.1 b.1
  iseqv := ⟨fun a => P.patternIso_refl a.1, fun h => P.patternIso_symm h,
    fun h1 h2 => P.patternIso_trans h1 h2⟩

/-- Number of inequivalent patterns in `P` (cardinality of `P / PatternIso`). -/
@[expose] noncomputable def inequivCount (P : HierarchicalDef T) : ℕ :=
  let _ := Classical.decRel P.patternSetoid.r
  Fintype.card (Quotient P.patternSetoid)

theorem inequivCount_eq_card (P : HierarchicalDef T) :
    P.inequivCount =
      @Fintype.card (Quotient P.patternSetoid)
        (@Quotient.fintype _ _ P.patternSetoid (Classical.decRel _)) := by rfl

/-- Upper-bound `inequivCount P` via any classifier `f : P → ι` whose fibers are `PatternIso`. -/
theorem inequivCount_le_of_classifier (P : HierarchicalDef T) {ι : Type*} [Fintype ι]
    (f : {p : Pattern n // p ∈ P.patterns} → ι)
    (hf : ∀ a b, f a = f b → P.PatternIso a.1 b.1) :
    P.inequivCount ≤ Fintype.card ι := by
  classical
  unfold inequivCount
  let qf : Quotient P.patternSetoid → ι := fun c => f (Quotient.out c)
  have hinj : Function.Injective qf := by
    intro c₁ c₂ h
    have hiso : P.PatternIso (Quotient.out c₁).1 (Quotient.out c₂).1 := hf _ _ h
    calc c₁ = Quotient.mk P.patternSetoid (Quotient.out c₁) := (Quotient.out_eq c₁).symm
      _ = Quotient.mk P.patternSetoid (Quotient.out c₂) := Quotient.sound hiso
      _ = c₂ := Quotient.out_eq c₂
  convert Fintype.card_le_of_injective qf hinj

theorem inequivCount_le_card (P : HierarchicalDef T) : P.inequivCount ≤ P.patterns.card := by
  have h := P.inequivCount_le_of_classifier id (fun a b hab => by
    rw [show a = b from hab]; exact P.patternIso_refl b.1)
  simpa [Fintype.card_coe] using h

/-- Upper-bound `P.inequivCount ≤ Fintype.card ι * P'.inequivCount` via a classifier mapping each
pattern of `P` to a pattern of `P'` plus a finite tag in `ι`. -/
theorem inequivCount_le_mul_of_classifier {k' n' : ℕ} {A' : Type*} {T' : KOrderedTree k' A' n'}
    (P : HierarchicalDef T) (P' : HierarchicalDef T') {ι : Type*} [Fintype ι]
    (f : {p : Pattern n // p ∈ P.patterns} → {p' : Pattern n' // p' ∈ P'.patterns} × ι)
    (hf : ∀ a b, P'.PatternIso (f a).1.1 (f b).1.1 → (f a).2 = (f b).2 → P.PatternIso a.1 b.1) :
    P.inequivCount ≤ Fintype.card ι * P'.inequivCount := by
  classical
  let g : {p : Pattern n // p ∈ P.patterns} → Quotient P'.patternSetoid × ι :=
    fun a => (Quotient.mk P'.patternSetoid (f a).1, (f a).2)
  have hcard := P.inequivCount_le_of_classifier g fun a b heq => by
    have ⟨h1, h2⟩ := Prod.mk.inj heq
    exact hf a b (Quotient.exact h1) h2
  have hprod : Fintype.card (Quotient P'.patternSetoid × ι) = Fintype.card ι * P'.inequivCount := by
    rw [Fintype.card_prod, mul_comm]; unfold inequivCount; convert rfl
  exact hcard.trans (le_of_eq hprod)

end HierarchicalDef

/-! ### Full binary trees and LCA-induced binary subtrees -/

namespace KOrderedTree

variable {n : ℕ} {A : Type*}

/-- A 2-ordered tree is a (full) binary tree iff every node is either a leaf or has both a left
child (`0`) and a right child (`1`) (Section 4.1). -/
@[expose] def IsFullBinary (T : KOrderedTree 2 A n) : Prop :=
  ∀ v : Fin n, T.IsLeaf v ∨ ((T.succ v 0).isSome ∧ (T.succ v 1).isSome)

/-- Every non-leaf node in a full binary tree has a left child and a right child. -/
theorem exists_children_of_not_leaf {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary)
    {v : Fin n} (hnl : ¬ T.IsLeaf v) :
    ∃ c₀ c₁, T.succ v 0 = some c₀ ∧ T.succ v 1 = some c₁ := by
  rcases hFB v with hl | ⟨h0, h1⟩
  · exact absurd hl hnl
  · exact ⟨Option.get _ h0, Option.get _ h1, (Option.some_get h0).symm, (Option.some_get h1).symm⟩

/-- In a full binary tree, the subtree of any non-leaf `u` splits into `{u}`, the left subtree,
and the right subtree. -/
theorem anc_cases_fullBinary {T : KOrderedTree 2 A n} {u c₀ c₁ x : Fin n}
    (h0 : T.succ u 0 = some c₀) (h1 : T.succ u 1 = some c₁) (hux : T.Anc u x) :
    x = u ∨ T.Anc c₀ x ∨ T.Anc c₁ x := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hux with rfl | hp
  · exact Or.inl rfl
  · obtain ⟨i, c, hi, hcx⟩ := T.exists_first_child_of_properAnc hp
    fin_cases i
    · exact Or.inr (Or.inl (Option.some.inj (hi.symm.trans h0) ▸ hcx))
    · exact Or.inr (Or.inr (Option.some.inj (hi.symm.trans h1) ▸ hcx))

/-- Vertices of the binary tree induced by a subset `L` of leaves of a full binary tree `T`: the
leaves in `L` together with all internal nodes of `T` whose left and right subtrees both contain a
leaf in `L` (i.e., LCAs of pairs of leaves in `L`). -/
noncomputable def inducedVerts (T : KOrderedTree 2 A n) (L : Finset (Fin n)) : Finset (Fin n) :=
  let _ := Classical.decPred fun u : Fin n =>
    u ∈ L ∨ ∃ c₀ c₁, T.succ u 0 = some c₀ ∧ T.succ u 1 = some c₁ ∧
      (∃ l₀ ∈ L, T.Anc c₀ l₀) ∧ (∃ l₁ ∈ L, T.Anc c₁ l₁)
  Finset.univ.filter fun u =>
    u ∈ L ∨ ∃ c₀ c₁, T.succ u 0 = some c₀ ∧ T.succ u 1 = some c₁ ∧
      (∃ l₀ ∈ L, T.Anc c₀ l₀) ∧ (∃ l₁ ∈ L, T.Anc c₁ l₁)

theorem mem_inducedVerts {T : KOrderedTree 2 A n} {L : Finset (Fin n)} {u : Fin n} :
    u ∈ T.inducedVerts L ↔
      u ∈ L ∨ ∃ c₀ c₁, T.succ u 0 = some c₀ ∧ T.succ u 1 = some c₁ ∧
        (∃ l₀ ∈ L, T.Anc c₀ l₀) ∧ (∃ l₁ ∈ L, T.Anc c₁ l₁) := by
  classical simp [inducedVerts]

/-- Every node in `inducedVerts T L` has a descendant in `L`. -/
theorem exists_desc_in_L_of_mem_inducedVerts {T : KOrderedTree 2 A n} {L : Finset (Fin n)}
    {u : Fin n} (hu : u ∈ T.inducedVerts L) : ∃ l ∈ L, T.Anc u l := by
  rcases mem_inducedVerts.mp hu with hL | ⟨c₀, _, h0, _, ⟨l₀, hl₀, ha₀⟩, _⟩
  · exact ⟨u, hL, T.anc_refl u⟩
  · exact ⟨l₀, hl₀, T.anc_trans (Relation.ReflTransGen.single ⟨0, h0⟩) ha₀⟩

/-- `inducedVerts T L` is closed under pairwise `lca`. -/
theorem lca_mem_inducedVerts {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary) {L : Finset (Fin n)}
    {u v : Fin n} (hu : u ∈ T.inducedVerts L) (hv : v ∈ T.inducedVerts L) :
    T.lca u v ∈ T.inducedVerts L := by
  by_cases huv : T.Anc u v
  · have : T.lca u v = u :=
      T.anc_antisymm (T.lca_anc_left u v) (T.anc_lca_of_anc (T.anc_refl u) huv)
    rwa [this]
  · by_cases hvu : T.Anc v u
    · have : T.lca u v = v :=
        T.anc_antisymm (T.lca_anc_right u v) (T.anc_lca_of_anc hvu (T.anc_refl v))
      rwa [this]
    · obtain ⟨i, j, ci, cj, hij, hi, hj, hci, hcj⟩ := T.lca_splits_of_incomp huv hvu
      obtain ⟨lu, hluL, hlu⟩ := T.exists_desc_in_L_of_mem_inducedVerts hu
      obtain ⟨lv, hlvL, hlv⟩ := T.exists_desc_in_L_of_mem_inducedVerts hv
      have hnl : ¬ T.IsLeaf (T.lca u v) := fun hl => by rw [hl i] at hi; cases hi
      obtain ⟨c₀, c₁, h0, h1⟩ := exists_children_of_not_leaf hFB hnl
      refine mem_inducedVerts.mpr (Or.inr ⟨c₀, c₁, h0, h1, ?_, ?_⟩)
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact ⟨lu, hluL, Option.some.inj (hi.symm.trans h0) ▸ T.anc_trans hci hlu⟩
        · exact ⟨lv, hlvL, Option.some.inj (hj.symm.trans h0) ▸ T.anc_trans hcj hlv⟩
        · exact absurd rfl hij
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact ⟨lv, hlvL, Option.some.inj (hj.symm.trans h1) ▸ T.anc_trans hcj hlv⟩
        · exact ⟨lu, hluL, Option.some.inj (hi.symm.trans h1) ▸ T.anc_trans hci hlu⟩
        · exact absurd rfl hij

/-- In any subtree `T[c]` that contains a leaf from `L`, there is a unique `Anc`-minimal vertex in
`inducedVerts T L ∩ T[c]`. -/
theorem exists_unique_min_inducedVert {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary)
    {L : Finset (Fin n)} {c : Fin n} (hdesc : ∃ l ∈ L, T.Anc c l) :
    ∃! v : Fin n, v ∈ T.inducedVerts L ∧ T.Anc c v ∧
      ∀ x ∈ T.inducedVerts L, T.Anc c x → T.Anc v x := by
  classical
  let S := (T.inducedVerts L).filter fun x => T.Anc c x
  obtain ⟨l, hlL, hcl⟩ := hdesc
  have hSne : S.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨mem_inducedVerts.mpr (Or.inl hlL), hcl⟩⟩
  obtain ⟨w, ⟨hwS, hwmax⟩, _⟩ := T.exists_unique_lca hSne
  have hcw : T.Anc c w := hwmax c fun x hx => (Finset.mem_filter.mp hx).2
  have hwV : w ∈ T.inducedVerts L := by
    by_cases hmem : w ∈ S
    · exact (Finset.mem_filter.mp hmem).1
    · obtain ⟨x₁, hx₁S⟩ := hSne
      have hx₁p : T.ProperAnc w x₁ :=
        T.properAnc_iff.mpr ⟨hwS x₁ hx₁S, fun heq => hmem (heq ▸ hx₁S)⟩
      obtain ⟨i₁, c₁, hi₁, hc₁x₁⟩ := T.exists_first_child_of_properAnc hx₁p
      have hnotall : ∃ x₂ ∈ S, ¬ T.Anc c₁ x₂ := by
        by_contra hall
        push Not at hall
        have hc₁w := hwmax c₁ hall
        exact T.acyclic w (Relation.TransGen.head' ⟨i₁, hi₁⟩ hc₁w)
      obtain ⟨x₂, hx₂S, hnot₂⟩ := hnotall
      have hx₂p : T.ProperAnc w x₂ :=
        T.properAnc_iff.mpr ⟨hwS x₂ hx₂S, fun heq => hmem (heq ▸ hx₂S)⟩
      obtain ⟨i₂, c₂, hi₂, hc₂x₂⟩ := T.exists_first_child_of_properAnc hx₂p
      have hi12 : i₁ ≠ i₂ := by
        rintro rfl
        have : c₁ = c₂ := Option.some.inj (hi₁.symm.trans hi₂)
        exact hnot₂ (this ▸ hc₂x₂)
      have hlca_eq : T.lca x₁ x₂ = w := by
        apply T.anc_antisymm
        · by_cases heq : T.lca x₁ x₂ = w
          · rw [heq]; exact T.anc_refl w
          · have hwl : T.Anc w (T.lca x₁ x₂) := T.anc_lca_of_anc (hwS x₁ hx₁S) (hwS x₂ hx₂S)
            have hwlp : T.ProperAnc w (T.lca x₁ x₂) := T.properAnc_iff.mpr ⟨hwl, Ne.symm heq⟩
            obtain ⟨j, cj, hj, hcjl⟩ := T.exists_first_child_of_properAnc hwlp
            have hj1 := (T.first_child_unique hj hi₁
              (T.anc_trans hcjl (T.lca_anc_left x₁ x₂)) hc₁x₁).1
            have hj2 := (T.first_child_unique hj hi₂
              (T.anc_trans hcjl (T.lca_anc_right x₁ x₂)) hc₂x₂).1
            exact absurd (hj1.symm.trans hj2) hi12
        · exact T.anc_lca_of_anc (hwS x₁ hx₁S) (hwS x₂ hx₂S)
      rw [← hlca_eq]
      exact T.lca_mem_inducedVerts hFB (Finset.mem_filter.mp hx₁S).1 (Finset.mem_filter.mp hx₂S).1
  refine ⟨w, ⟨hwV, hcw, fun x hxV hcx => hwS x (Finset.mem_filter.mpr ⟨hxV, hcx⟩)⟩, ?_⟩
  rintro w' ⟨hw'V, hcw', hw'min⟩
  exact T.anc_antisymm (hw'min w hwV hcw) (hwS w' (Finset.mem_filter.mpr ⟨hw'V, hcw'⟩))

/-- The order-preserving embedding `Fin (inducedVerts T L).card ↪o Fin n` enumerating the vertices
of the induced binary tree `T_L`. -/
noncomputable def inducedEmb (T : KOrderedTree 2 A n) (L : Finset (Fin n)) :
    Fin (T.inducedVerts L).card ↪o Fin n :=
  (T.inducedVerts L).orderEmbOfFin rfl

theorem inducedEmb_mem (T : KOrderedTree 2 A n) (L : Finset (Fin n))
    (i : Fin (T.inducedVerts L).card) : T.inducedEmb L i ∈ T.inducedVerts L :=
  Finset.orderEmbOfFin_mem (T.inducedVerts L) rfl i

theorem exists_inducedEmb_eq (T : KOrderedTree 2 A n) (L : Finset (Fin n)) {u : Fin n}
    (hu : u ∈ T.inducedVerts L) : ∃ i, T.inducedEmb L i = u := by
  have : u ∈ Set.range (T.inducedEmb L) := by rw [inducedEmb, Finset.range_orderEmbOfFin]; exact hu
  exact this

/-- The induced successor relation on `inducedVerts T L`: `v` is the `d`-child of `u` in `T_L` iff
`u ∈ inducedVerts T L`, `T.succ u d = some c`, and `v` is the unique `Anc`-minimal vertex of
`inducedVerts T L` in `T[c]`. -/
@[expose] def InducedChild (T : KOrderedTree 2 A n) (L : Finset (Fin n))
    (u : Fin n) (d : Fin 2) (v : Fin n) : Prop :=
  u ∈ T.inducedVerts L ∧ v ∈ T.inducedVerts L ∧
    ∃ c, T.succ u d = some c ∧ T.Anc c v ∧
      ∀ x ∈ T.inducedVerts L, T.Anc c x → T.Anc v x

theorem inducedChild_iff (T : KOrderedTree 2 A n) (L : Finset (Fin n)) (u : Fin n) (d : Fin 2)
    (v : Fin n) :
    T.InducedChild L u d v ↔ u ∈ T.inducedVerts L ∧ v ∈ T.inducedVerts L ∧
      ∃ c, T.succ u d = some c ∧ T.Anc c v ∧ ∀ x ∈ T.inducedVerts L, T.Anc c x → T.Anc v x := by
  rfl

theorem inducedChild_unique {T : KOrderedTree 2 A n} {L : Finset (Fin n)}
    {u v₁ v₂ : Fin n} {d : Fin 2}
    (h1 : T.InducedChild L u d v₁) (h2 : T.InducedChild L u d v₂) : v₁ = v₂ := by
  obtain ⟨_, hv1, c₁, hc1, hcv1, hmin1⟩ := h1
  obtain ⟨_, hv2, c₂, hc2, hcv2, hmin2⟩ := h2
  have hc : c₁ = c₂ := Option.some.inj (hc1.symm.trans hc2)
  subst hc
  exact T.anc_antisymm (hmin1 v₂ hv2 hcv2) (hmin2 v₁ hv1 hcv1)

/-- The induced binary tree `T_L` on `Fin (inducedVerts T L).card` for any non-empty subset `L` of
leaves of a full binary tree `T`. -/
noncomputable def inducedBinaryTree (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    (L : Finset (Fin n)) (_hL_sub : ∀ l ∈ L, T.IsLeaf l) (hL_ne : L.Nonempty) :
    KOrderedTree 2 A (T.inducedVerts L).card := by
  classical
  let e := T.inducedEmb L
  have hpos : 0 < (T.inducedVerts L).card := by
    obtain ⟨l, hl⟩ := hL_ne
    exact Finset.card_pos.mpr ⟨l, mem_inducedVerts.mpr (Or.inl hl)⟩
  have hroot_ex := T.exists_unique_min_inducedVert hFB (c := T.root)
    (let ⟨l, hl⟩ := hL_ne; ⟨l, hl, T.root_anc l⟩)
  let rNode := Classical.choose hroot_ex
  have hr_spec := (Classical.choose_spec hroot_ex).1
  let rIdx : Fin (T.inducedVerts L).card := Classical.choose (T.exists_inducedEmb_eq L hr_spec.1)
  have hrIdx_eq : e rIdx = rNode := Classical.choose_spec (T.exists_inducedEmb_eq L hr_spec.1)
  let succFn : Fin (T.inducedVerts L).card → Fin 2 → Option (Fin (T.inducedVerts L).card) :=
    fun i d =>
      if h : ∃ v, T.InducedChild L (e i) d v then
        some (Classical.choose (T.exists_inducedEmb_eq L (Classical.choose_spec h).2.1))
      else none
  have hsucc_iff : ∀ i d j, succFn i d = some j ↔ T.InducedChild L (e i) d (e j) := by
    intro i d j
    simp only [succFn]
    split_ifs with h
    · constructor
      · intro heq
        have hj : j = Classical.choose (T.exists_inducedEmb_eq L (Classical.choose_spec h).2.1) :=
          (Option.some.inj heq).symm
        rw [hj, Classical.choose_spec (T.exists_inducedEmb_eq L (Classical.choose_spec h).2.1)]
        exact Classical.choose_spec h
      · intro hic
        have hv : Classical.choose h = e j := T.inducedChild_unique (Classical.choose_spec h) hic
        congr 1
        apply e.injective
        rw [Classical.choose_spec (T.exists_inducedEmb_eq L (Classical.choose_spec h).2.1), hv]
    · exact ⟨False.elim, fun hic => False.elim (h ⟨e j, hic⟩)⟩
  have hedge_imp_properAnc : ∀ i j, (∃ d, succFn i d = some j) → T.ProperAnc (e i) (e j) := by
    rintro i j ⟨d, hd⟩
    obtain ⟨_, _, c, huc, hcv, _⟩ := (hsucc_iff i d j).mp hd
    exact T.properAnc_of_edge_anc ⟨d, huc⟩ hcv
  have htg_imp_properAnc : ∀ i j,
      Relation.TransGen (fun a b => ∃ d, succFn a d = some b) i j → T.ProperAnc (e i) (e j) := by
    intro i j h
    induction h with
    | single he => exact hedge_imp_properAnc _ _ he
    | tail _ he ih => exact T.properAnc_trans ih (hedge_imp_properAnc _ _ he)
  refine
    { size_pos := hpos
      succ := succFn
      label := fun i a => T.label (e i) a
      root := rIdx
      acyclic := fun i hi => T.acyclic (e i) (htg_imp_properAnc i i hi)
      edge_disjoint := fun i d₁ d₂ j h1 h2 => by
        obtain ⟨_, _, c₁, hc1, ha1, _⟩ := (hsucc_iff i d₁ j).mp h1
        obtain ⟨_, _, c₂, hc2, ha2, _⟩ := (hsucc_iff i d₂ j).mp h2
        exact (T.first_child_unique hc1 hc2 ha1 ha2).1
      root_no_parent := fun i d h => by
        have hpa := hedge_imp_properAnc i rIdx ⟨d, h⟩
        rw [hrIdx_eq] at hpa
        have hanc := hr_spec.2.2 (e i) (T.inducedEmb_mem L i) (T.root_anc (e i))
        exact T.acyclic rNode (T.properAnc_of_anc_of_properAnc hanc hpa)
      unique_parent := fun j hjne => by
        have hej_ne : e j ≠ rNode := fun h => hjne (e.injective (h.trans hrIdx_eq.symm))
        let ASet := (T.inducedVerts L).filter fun u => T.ProperAnc u (e j)
        have hAne : ASet.Nonempty := ⟨rNode, Finset.mem_filter.mpr ⟨hr_spec.1,
          T.properAnc_iff.mpr ⟨hr_spec.2.2 (e j) (T.inducedEmb_mem L j) (T.root_anc (e j)),
            Ne.symm hej_ne⟩⟩⟩
        let score : Fin n → ℕ := fun u => (Finset.univ.filter fun z => T.Anc z u).card
        obtain ⟨u, huA, humax⟩ := ASet.exists_max_image score hAne
        obtain ⟨huV, hujp⟩ := Finset.mem_filter.mp huA
        obtain ⟨d, c, hudc, hcj⟩ := T.exists_first_child_of_properAnc hujp
        have hic : T.InducedChild L u d (e j) := by
          refine ⟨huV, T.inducedEmb_mem L j, c, hudc, hcj, fun x hxV hcx => ?_⟩
          by_contra hnot
          have hlcaV : T.lca x (e j) ∈ T.inducedVerts L :=
            T.lca_mem_inducedVerts hFB hxV (T.inducedEmb_mem L j)
          have hclca : T.Anc c (T.lca x (e j)) := T.anc_lca_of_anc hcx hcj
          have hulca : T.ProperAnc u (T.lca x (e j)) := T.properAnc_of_edge_anc ⟨d, hudc⟩ hclca
          have hlcaj : T.ProperAnc (T.lca x (e j)) (e j) :=
            T.properAnc_iff.mpr ⟨T.lca_anc_right x (e j), fun heq =>
              hnot (heq ▸ T.lca_anc_left x (e j))⟩
          have hlcaA : T.lca x (e j) ∈ ASet := Finset.mem_filter.mpr ⟨hlcaV, hlcaj⟩
          have hle := humax (T.lca x (e j)) hlcaA
          have hlt : score u < score (T.lca x (e j)) := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun z hz => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              exact T.anc_trans hz (Relation.TransGen.to_reflTransGen hulca), fun heq => by
              have hm : T.lca x (e j) ∈ Finset.univ.filter fun z => T.Anc z (T.lca x (e j)) := by
                simp [T.anc_refl]
              rw [← heq] at hm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
              exact T.acyclic u (T.properAnc_of_properAnc_of_anc hulca hm)⟩
          omega
        obtain ⟨i, hi_eq⟩ := T.exists_inducedEmb_eq L huV
        refine ⟨i, ⟨d, (hsucc_iff i d j).mpr (hi_eq.symm ▸ hic)⟩, fun i' ⟨d', hd'⟩ => ?_⟩
        obtain ⟨hi'V, _, c', hc', hc'j, hmin'⟩ := (hsucc_iff i' d' j).mp hd'
        have hpa' : T.ProperAnc (e i') (e j) := T.properAnc_of_edge_anc ⟨d', hc'⟩ hc'j
        have hcmp := T.anc_total_of_anc (Relation.TransGen.to_reflTransGen hujp)
          (Relation.TransGen.to_reflTransGen hpa')
        apply e.injective
        rw [hi_eq]
        rcases hcmp with hu_le | hi'_le
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hu_le with heq | hlt
          · exact heq
          · obtain ⟨r, cr, hcr, hcri'⟩ := T.exists_first_child_of_properAnc hlt
            have hrc : r = d ∧ cr = c := T.first_child_unique hcr hudc
              (T.anc_trans hcri' (Relation.TransGen.to_reflTransGen hpa')) hcj
            have hji' := hic.2.2.choose_spec
            have hjei' : T.Anc (e j) (e i') := by
              have hcj' : T.Anc c (e i') := hrc.2 ▸ hcri'
              have := hic.2.2
              obtain ⟨c₀, hc0, _, hm0⟩ := this
              have : c₀ = c := Option.some.inj (hc0.symm.trans hudc)
              exact hm0 (e i') hi'V (this ▸ hcj')
            exact False.elim (T.acyclic (e j) (T.properAnc_of_anc_of_properAnc hjei' hpa'))
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hi'_le with heq | hlt
          · exact heq.symm
          · obtain ⟨r, cr, hcr, hcru⟩ := T.exists_first_child_of_properAnc hlt
            have hrc : r = d' ∧ cr = c' := T.first_child_unique hcr hc'
              (T.anc_trans hcru (Relation.TransGen.to_reflTransGen hujp)) hc'j
            have hju : T.Anc (e j) u := hmin' u huV (hrc.2 ▸ hcru)
            exact False.elim (T.acyclic (e j) (T.properAnc_of_anc_of_properAnc hju hujp)) }

theorem inducedBinaryTree_succ_iff {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary)
    {L : Finset (Fin n)} (hL_sub : ∀ l ∈ L, T.IsLeaf l) (hL_ne : L.Nonempty)
    (i j : Fin (T.inducedVerts L).card) (d : Fin 2) :
    (T.inducedBinaryTree hFB L hL_sub hL_ne).succ i d = some j ↔
      T.InducedChild L (T.inducedEmb L i) d (T.inducedEmb L j) := by
  classical
  change (if h : ∃ v, T.InducedChild L (T.inducedEmb L i) d v then
      some (Classical.choose (T.exists_inducedEmb_eq L (Classical.choose_spec h).2.1))
    else none) = some j ↔ _
  split_ifs with h
  · constructor
    · intro heq
      have hj : j = Classical.choose (T.exists_inducedEmb_eq L (Classical.choose_spec h).2.1) :=
        (Option.some.inj heq).symm
      rw [hj, Classical.choose_spec (T.exists_inducedEmb_eq L (Classical.choose_spec h).2.1)]
      exact Classical.choose_spec h
    · intro hic
      have hv : Classical.choose h = T.inducedEmb L j :=
        T.inducedChild_unique (Classical.choose_spec h) hic
      congr 1; apply (T.inducedEmb L).injective
      rw [Classical.choose_spec (T.exists_inducedEmb_eq L (Classical.choose_spec h).2.1), hv]
  · exact ⟨False.elim, fun hic => False.elim (h ⟨T.inducedEmb L j, hic⟩)⟩

theorem inducedBinaryTree_label {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary)
    {L : Finset (Fin n)} (hL_sub : ∀ l ∈ L, T.IsLeaf l) (hL_ne : L.Nonempty)
    (i : Fin (T.inducedVerts L).card) (a : A) :
    (T.inducedBinaryTree hFB L hL_sub hL_ne).label i a ↔ T.label (T.inducedEmb L i) a := Iff.rfl

theorem inducedBinaryTree_isLeaf_iff {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary)
    {L : Finset (Fin n)} (hL_sub : ∀ l ∈ L, T.IsLeaf l) (hL_ne : L.Nonempty)
    (i : Fin (T.inducedVerts L).card) :
    (T.inducedBinaryTree hFB L hL_sub hL_ne).IsLeaf i ↔ T.inducedEmb L i ∈ L := by
  constructor
  · intro hl
    rcases mem_inducedVerts.mp (T.inducedEmb_mem L i) with hL | ⟨c₀, _, h0, _, hdesc₀, _⟩
    · exact hL
    · obtain ⟨v, ⟨hvV, hcv, hmin⟩, _⟩ := T.exists_unique_min_inducedVert hFB hdesc₀
      obtain ⟨j, hj⟩ := T.exists_inducedEmb_eq L hvV
      have hs := (T.inducedBinaryTree_succ_iff hFB hL_sub hL_ne i j 0).mpr
        ⟨T.inducedEmb_mem L i, hj.symm ▸ hvV, c₀, h0, hj.symm ▸ hcv, fun x hx hcx =>
          hj.symm ▸ hmin x hx hcx⟩
      rw [hl 0] at hs; cases hs
  · intro hL d
    cases hs : (T.inducedBinaryTree hFB L hL_sub hL_ne).succ i d with
    | none => rfl
    | some j =>
        obtain ⟨_, _, c, huc, _, _⟩ := (T.inducedBinaryTree_succ_iff hFB hL_sub hL_ne i j d).mp hs
        rw [hL_sub _ hL d] at huc; cases huc

theorem inducedBinaryTree_isFullBinary {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary)
    {L : Finset (Fin n)} (hL_sub : ∀ l ∈ L, T.IsLeaf l) (hL_ne : L.Nonempty) :
    (T.inducedBinaryTree hFB L hL_sub hL_ne).IsFullBinary := by
  intro i
  by_cases hL : T.inducedEmb L i ∈ L
  · exact Or.inl ((T.inducedBinaryTree_isLeaf_iff hFB hL_sub hL_ne i).mpr hL)
  · right
    rcases mem_inducedVerts.mp (T.inducedEmb_mem L i) with hmem | ⟨c₀, c₁, h0, h1, hd0, hd1⟩
    · exact absurd hmem hL
    · obtain ⟨v₀, ⟨hv0V, hcv0, hm0⟩, _⟩ := T.exists_unique_min_inducedVert hFB hd0
      obtain ⟨v₁, ⟨hv1V, hcv1, hm1⟩, _⟩ := T.exists_unique_min_inducedVert hFB hd1
      obtain ⟨j₀, hj₀⟩ := T.exists_inducedEmb_eq L hv0V
      obtain ⟨j₁, hj₁⟩ := T.exists_inducedEmb_eq L hv1V
      have hs0 := (T.inducedBinaryTree_succ_iff hFB hL_sub hL_ne i j₀ 0).mpr
        ⟨T.inducedEmb_mem L i, hj₀.symm ▸ hv0V, c₀, h0, hj₀.symm ▸ hcv0,
          fun x hx hcx => hj₀.symm ▸ hm0 x hx hcx⟩
      have hs1 := (T.inducedBinaryTree_succ_iff hFB hL_sub hL_ne i j₁ 1).mpr
        ⟨T.inducedEmb_mem L i, hj₁.symm ▸ hv1V, c₁, h1, hj₁.symm ▸ hcv1,
          fun x hx hcx => hj₁.symm ▸ hm1 x hx hcx⟩
      exact ⟨by simp [hs0], by simp [hs1]⟩

/-- The ancestor relation of `inducedBinaryTree T L` coincides with `T.Anc` on `inducedVerts`. -/
theorem inducedBinaryTree_anc_iff {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary)
    {L : Finset (Fin n)} (hL_sub : ∀ l ∈ L, T.IsLeaf l) (hL_ne : L.Nonempty)
    (i j : Fin (T.inducedVerts L).card) :
    (T.inducedBinaryTree hFB L hL_sub hL_ne).Anc i j ↔
      T.Anc (T.inducedEmb L i) (T.inducedEmb L j) := by
  let T' := T.inducedBinaryTree hFB L hL_sub hL_ne
  constructor
  · intro h
    induction h with
    | refl => exact T.anc_refl _
    | tail _ he ih =>
        obtain ⟨d, hd⟩ := he
        obtain ⟨_, _, c, huc, hcv, _⟩ := (T.inducedBinaryTree_succ_iff hFB hL_sub hL_ne _ _ d).mp hd
        exact T.anc_trans ih (T.anc_trans (Relation.ReflTransGen.single ⟨d, huc⟩) hcv)
  · intro h
    have hwf := T'.isAcyclic_iff_wf.mp T'.acyclic
    induction i using hwf.induction with
    | h i ih =>
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with heq | hpa
        · rw [(T.inducedEmb L).injective heq]; exact T'.anc_refl _
        · obtain ⟨d, c, hudc, hcj⟩ := T.exists_first_child_of_properAnc hpa
          obtain ⟨l, hlL, hjl⟩ := T.exists_desc_in_L_of_mem_inducedVerts (T.inducedEmb_mem L j)
          obtain ⟨v, ⟨hvV, hcv, hmin⟩, _⟩ := T.exists_unique_min_inducedVert hFB
            ⟨l, hlL, T.anc_trans hcj hjl⟩
          obtain ⟨r, hr⟩ := T.exists_inducedEmb_eq L hvV
          have hs : T'.succ i d = some r :=
            (T.inducedBinaryTree_succ_iff hFB hL_sub hL_ne i r d).mpr
              ⟨T.inducedEmb_mem L i, hr.symm ▸ hvV, c, hudc, hr.symm ▸ hcv,
                fun x hx hcx => hr.symm ▸ hmin x hx hcx⟩
          have hrj : T.Anc (T.inducedEmb L r) (T.inducedEmb L j) :=
            hr.symm ▸ hmin (T.inducedEmb L j) (T.inducedEmb_mem L j) hcj
          exact T'.anc_trans (Relation.ReflTransGen.single ⟨d, hs⟩) (ih r ⟨d, hs⟩ hrj)

/-- The DFS order of `inducedBinaryTree T L` coincides with `T.DfsLt` on `inducedVerts`. -/
theorem inducedBinaryTree_dfsLt_iff {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary)
    {L : Finset (Fin n)} (hL_sub : ∀ l ∈ L, T.IsLeaf l) (hL_ne : L.Nonempty)
    (i j : Fin (T.inducedVerts L).card) :
    (T.inducedBinaryTree hFB L hL_sub hL_ne).DfsLt i j ↔
      T.DfsLt (T.inducedEmb L i) (T.inducedEmb L j) := by
  let T' := T.inducedBinaryTree hFB L hL_sub hL_ne
  have hfwd : ∀ a b, T'.DfsLt a b → T.DfsLt (T.inducedEmb L a) (T.inducedEmb L b) := by
    rintro a b (hp | ⟨p, d₁, d₂, c₁, c₂, hlt, h1, h2, ha1, ha2⟩)
    · have hne : a ≠ b := fun h => T'.acyclic a (h ▸ hp)
      exact Or.inl (T.properAnc_iff.mpr
        ⟨(T.inducedBinaryTree_anc_iff hFB hL_sub hL_ne a b).mp
          (Relation.TransGen.to_reflTransGen hp), fun h => hne ((T.inducedEmb L).injective h)⟩)
    · obtain ⟨_, _, u₁, hu1, hcu1, _⟩ :=
        (T.inducedBinaryTree_succ_iff hFB hL_sub hL_ne p c₁ d₁).mp h1
      obtain ⟨_, _, u₂, hu2, hcu2, _⟩ :=
        (T.inducedBinaryTree_succ_iff hFB hL_sub hL_ne p c₂ d₂).mp h2
      exact Or.inr ⟨T.inducedEmb L p, d₁, d₂, u₁, u₂, hlt, hu1, hu2,
        T.anc_trans hcu1 ((T.inducedBinaryTree_anc_iff hFB hL_sub hL_ne c₁ a).mp ha1),
        T.anc_trans hcu2 ((T.inducedBinaryTree_anc_iff hFB hL_sub hL_ne c₂ b).mp ha2)⟩
  refine ⟨hfwd i j, fun h => ?_⟩
  rcases T'.dfsLt_trichotomy i j with hlt | heq | hgt
  · exact hlt
  · subst heq; exact False.elim (T.dfsLt_irrefl _ h)
  · exact False.elim (T.dfsLt_irrefl _ (T.dfsLt_trans h (hfwd j i hgt)))

/-- If `T.root ∈ inducedVerts T L`, then the root of `inducedBinaryTree` embeds to `T.root`. -/
theorem inducedBinaryTree_root_eq {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary)
    {L : Finset (Fin n)} (hL_sub : ∀ l ∈ L, T.IsLeaf l) (hL_ne : L.Nonempty)
    (hr : T.root ∈ T.inducedVerts L) :
    T.inducedEmb L (T.inducedBinaryTree hFB L hL_sub hL_ne).root = T.root := by
  let T' := T.inducedBinaryTree hFB L hL_sub hL_ne
  obtain ⟨i, hi⟩ := T.exists_inducedEmb_eq L hr
  have h1 : T.Anc (T.inducedEmb L T'.root) T.root := by
    rw [← hi]
    exact (T.inducedBinaryTree_anc_iff hFB hL_sub hL_ne T'.root i).mp (T'.root_anc i)
  exact T.anc_antisymm h1 (T.root_anc _)

/-- Edge-region of an induced edge `(u, d, v)`: nodes in the `d`-subtree of `u` in `T` that are not
descendants of `v`. -/
@[expose] def EdgeRegion (T : KOrderedTree 2 A n) (u : Fin n) (d : Fin 2) (v x : Fin n) : Prop :=
  ∃ c, T.succ u d = some c ∧ T.Anc c x ∧ ¬ T.Anc v x

theorem edgeRegion_iff (T : KOrderedTree 2 A n) (u : Fin n) (d : Fin 2) (v x : Fin n) :
    T.EdgeRegion u d v x ↔ ∃ c, T.succ u d = some c ∧ T.Anc c x ∧ ¬ T.Anc v x := by rfl

/-- **Fundamental Partition Lemma**: When `T.root ∈ inducedVerts T L`, every node `x` of `T` either
lies in `inducedVerts T L` or lies in `EdgeRegion T u d v` for a unique induced edge
`T.InducedChild L u d v` (and `inducedVerts T L` is disjoint from every `EdgeRegion`). -/
theorem inducedBinaryTree_partition {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary)
    {L : Finset (Fin n)} (hL_sub : ∀ l ∈ L, T.IsLeaf l)
    (hr : T.root ∈ T.inducedVerts L) (x : Fin n) :
    (x ∈ T.inducedVerts L ∧ ∀ u d v, T.InducedChild L u d v → ¬ T.EdgeRegion u d v x) ∨
    (x ∉ T.inducedVerts L ∧
      ∃! p : Fin n × Fin 2 × Fin n, T.InducedChild L p.1 p.2.1 p.2.2 ∧
        T.EdgeRegion p.1 p.2.1 p.2.2 x) := by
  classical
  have hdisj : ∀ u d v, T.InducedChild L u d v → x ∈ T.inducedVerts L → ¬ T.EdgeRegion u d v x := by
    rintro u d v ⟨_, _, c, huc, _, hmin⟩ hxV ⟨c', huc', hc'x, hnotvx⟩
    have hc : c' = c := Option.some.inj (huc'.symm.trans huc)
    exact hnotvx (hmin x hxV (hc ▸ hc'x))
  by_cases hxV : x ∈ T.inducedVerts L
  · exact Or.inl ⟨hxV, fun u d v hic => hdisj u d v hic hxV⟩
  · right
    refine ⟨hxV, ?_⟩
    let ASet := (T.inducedVerts L).filter fun u => T.Anc u x
    have hAne : ASet.Nonempty := ⟨T.root, Finset.mem_filter.mpr ⟨hr, T.root_anc x⟩⟩
    let score : Fin n → ℕ := fun u => (Finset.univ.filter fun z => T.Anc z u).card
    obtain ⟨u, huA, humax⟩ := ASet.exists_max_image score hAne
    obtain ⟨huV, hux⟩ := Finset.mem_filter.mp huA
    have huxp : T.ProperAnc u x := T.properAnc_iff.mpr ⟨hux, fun heq => hxV (heq ▸ huV)⟩
    obtain ⟨d, c, hudc, hcx⟩ := T.exists_first_child_of_properAnc huxp
    have huNotL : u ∉ L := fun hL => by rw [hL_sub u hL d] at hudc; cases hudc
    rcases mem_inducedVerts.mp huV with hL | ⟨c₀, c₁, h0, h1, hd0, hd1⟩
    · exact absurd hL huNotL
    · have hdesc : ∃ l ∈ L, T.Anc c l := by
        fin_cases d
        · exact Option.some.inj (hudc.symm.trans h0) ▸ hd0
        · exact Option.some.inj (hudc.symm.trans h1) ▸ hd1
      obtain ⟨v, ⟨hvV, hcv, hmin⟩, _⟩ := T.exists_unique_min_inducedVert hFB hdesc
      have hscore_lt : ∀ {a b}, T.ProperAnc a b → score a < score b := fun {a b} hab => by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun z hz => ?_, fun heq => ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact T.anc_trans hz (Relation.TransGen.to_reflTransGen hab)
        · have hm : b ∈ Finset.univ.filter fun z => T.Anc z b := by simp [T.anc_refl]
          rw [← heq] at hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact T.acyclic a (T.properAnc_of_properAnc_of_anc hab hm)
      have hnotvx : ¬ T.Anc v x := fun hvx => by
        have hle := humax v (Finset.mem_filter.mpr ⟨hvV, hvx⟩)
        have hlt := hscore_lt (T.properAnc_of_edge_anc ⟨d, hudc⟩ hcv)
        omega
      have hic : T.InducedChild L u d v := ⟨huV, hvV, c, hudc, hcv, hmin⟩
      refine ⟨(u, d, v), ⟨hic, c, hudc, hcx, hnotvx⟩, ?_⟩
      rintro ⟨u', d', v'⟩ ⟨hic', c', hc', hc'x, hnotv'x⟩
      have hu'x : T.Anc u' x := T.anc_trans (Relation.ReflTransGen.single ⟨d', hc'⟩) hc'x
      have hcmp := T.anc_total_of_anc hux hu'x
      have hu_eq : u' = u := by
        rcases hcmp with hu_le | hu'_le
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hu_le with heq | hlt
          · exact heq
          · have hle := humax u' (Finset.mem_filter.mpr ⟨hic'.1, hu'x⟩)
            have hlt' := hscore_lt hlt; omega
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hu'_le with heq | hlt
          · exact heq.symm
          · obtain ⟨r, cr, hcr, hcru⟩ := T.exists_first_child_of_properAnc hlt
            have hrc := T.first_child_unique hcr hc' (T.anc_trans hcru hux) hc'x
            obtain ⟨_, _, c'', hc'', _, hmin''⟩ := hic'
            have hc''_eq : c'' = c' := Option.some.inj (hc''.symm.trans hc')
            have hv'u : T.Anc v' u := hmin'' u huV (hc''_eq.symm ▸ hrc.2 ▸ hcru)
            exact False.elim (hnotv'x (T.anc_trans hv'u hux))
      subst hu_eq
      obtain rfl : d' = d := (T.first_child_unique hc' hudc hc'x hcx).1
      obtain rfl : v' = v := T.inducedChild_unique hic' hic
      rfl

end KOrderedTree

/-! ### Reusable FOM formulas on `treeAncLanguage` and `hierDefLanguage` -/

section TreeAncFOM

variable {k : ℕ} {A : Type*}

/-- Formula expressing `T.Anc u v` in `treeAncLanguage k A`. -/
@[expose] def treeAncFOM {α : Type} (u v : α) : FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
    (fun i : Fin 2 => if i.val = 0 then u else v)

/-- Formula expressing `T.succ u d = some v` in `treeAncLanguage k A`. -/
@[expose] def treeEdgeFOM {α : Type} (d : Fin k) (u v : α) : FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge d)
    (fun i : Fin 2 => if i.val = 0 then u else v)

/-- Formula expressing `T.label u a` in `treeAncLanguage k A`. -/
@[expose] def treeLabelFOM {α : Type} (a : A) (u : α) : FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.label a) fun _ => u

/-- Formula expressing `T.ProperAnc u v` in `treeAncLanguage k A`. -/
@[expose] def treeProperAncFOM {α : Type} (u v : α) : FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.and (treeAncFOM u v) (FOMFormula.not (FOMFormula.eq u v))

/-- Formula expressing `u = T.root` in `treeAncLanguage k A`. -/
@[expose] def treeIsRootFOM {α : Type} (u : α) : FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.all (treeAncFOM (some u) none)

/-- Formula expressing `T.IsLeaf u` in `treeAncLanguage k A`. -/
noncomputable def treeIsLeafFOM {α : Type} (u : α) : FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.iAnd fun d : Fin k => FOMFormula.not (FOMFormula.ex (treeEdgeFOM d (some u) none))

/-- Formula expressing `T.DfsLt u v` in `treeAncLanguage k A`. -/
noncomputable def treeDfsLtFOM {α : Type} (u v : α) : FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.or (treeProperAncFOM u v)
    (FOMFormula.iOr fun i : Fin k => FOMFormula.iOr fun j : Fin k =>
      if i < j then
        FOMFormula.ex (FOMFormula.ex (FOMFormula.ex (FOMFormula.and
          (treeEdgeFOM i (some (some none)) (some none))
          (FOMFormula.and (treeEdgeFOM j (some (some none)) none)
            (FOMFormula.and (treeAncFOM (some none) (some (some (some u))))
              (treeAncFOM none (some (some (some v)))))))))
      else FOMFormula.bot)

theorem realize_treeAncFOM {n : ℕ} (T : KOrderedTree k A n) {α : Type} (u v : α)
    (env : α → Fin n) :
    (treeAncFOM (k := k) (A := A) u v).Realize (inst := T.toAncStructure) env ↔
      T.Anc (env u) (env v) := by
  let _ := T.toAncStructure; exact FOMFormula.realize_inputRel (L := treeAncLanguage k A) _ _ env
theorem realize_treeEdgeFOM {n : ℕ} (T : KOrderedTree k A n) {α : Type} (d : Fin k) (u v : α)
    (env : α → Fin n) :
    (treeEdgeFOM (k := k) (A := A) d u v).Realize (inst := T.toAncStructure) env ↔
      T.succ (env u) d = some (env v) := by
  let _ := T.toAncStructure; exact FOMFormula.realize_inputRel (L := treeAncLanguage k A) _ _ env
theorem realize_treeLabelFOM {n : ℕ} (T : KOrderedTree k A n) {α : Type} (a : A) (u : α)
    (env : α → Fin n) :
    (treeLabelFOM (k := k) (A := A) a u).Realize (inst := T.toAncStructure) env ↔
      T.label (env u) a := by
  let _ := T.toAncStructure; exact FOMFormula.realize_inputRel (L := treeAncLanguage k A) _ _ env
theorem realize_treeProperAncFOM {n : ℕ} (T : KOrderedTree k A n) {α : Type} (u v : α)
    (env : α → Fin n) :
    (treeProperAncFOM (k := k) (A := A) u v).Realize (inst := T.toAncStructure) env ↔
      T.ProperAnc (env u) (env v) := by
  let _ := T.toAncStructure
  simp only [treeProperAncFOM, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_eq, realize_treeAncFOM, T.properAnc_iff]
theorem realize_treeIsRootFOM {n : ℕ} (T : KOrderedTree k A n) {α : Type} (u : α)
    (env : α → Fin n) :
    (treeIsRootFOM (k := k) (A := A) u).Realize (inst := T.toAncStructure) env ↔
      env u = T.root := by
  let _ := T.toAncStructure
  simp only [treeIsRootFOM, FOMFormula.realize_all, realize_treeAncFOM,
    Option.elim_some, Option.elim_none]
  exact ⟨fun h => T.anc_antisymm (h T.root) (T.root_anc (env u)),
    fun h x => h.symm ▸ T.root_anc x⟩
theorem realize_treeIsLeafFOM {n : ℕ} (T : KOrderedTree k A n) {α : Type} (u : α)
    (env : α → Fin n) :
    (treeIsLeafFOM (k := k) (A := A) u).Realize (inst := T.toAncStructure) env ↔
      T.IsLeaf (env u) := by
  let _ := T.toAncStructure
  simp only [treeIsLeafFOM, FOMFormula.realize_iAnd, FOMFormula.realize_not, FOMFormula.realize_ex,
    realize_treeEdgeFOM, Option.elim_some, Option.elim_none, KOrderedTree.IsLeaf]
  exact forall_congr' fun d => by cases T.succ (env u) d <;> simp
theorem realize_treeDfsLtFOM {n : ℕ} (T : KOrderedTree k A n) {α : Type} (u v : α)
    (env : α → Fin n) :
    (treeDfsLtFOM (k := k) (A := A) u v).Realize (inst := T.toAncStructure) env ↔
      T.DfsLt (env u) (env v) := by
  let _ := T.toAncStructure
  simp only [treeDfsLtFOM, FOMFormula.realize_or, realize_treeProperAncFOM, FOMFormula.realize_iOr,
    KOrderedTree.dfsLt_iff]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨i, j, hij⟩
    split_ifs at hij with hlt
    · simp only [FOMFormula.realize_ex, FOMFormula.realize_and, realize_treeEdgeFOM,
        realize_treeAncFOM, Option.elim_some, Option.elim_none] at hij
      obtain ⟨p, c₁, c₂, h1, h2, ha1, ha2⟩ := hij; exact ⟨p, i, j, c₁, c₂, hlt, h1, h2, ha1, ha2⟩
    · simp at hij
  · rintro ⟨p, i, j, c₁, c₂, hlt, h1, h2, ha1, ha2⟩
    refine ⟨i, j, ?_⟩
    simp only [hlt, ↓reduceIte, FOMFormula.realize_ex, FOMFormula.realize_and,
      realize_treeEdgeFOM, realize_treeAncFOM, Option.elim_some, Option.elim_none]
    exact ⟨p, c₁, c₂, h1, h2, ha1, ha2⟩
/-- Formula expressing `T.Anc u v` in `hierDefLanguage k A`. -/
@[expose] def hdAncFOM {α : Type} (u v : α) : FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.inputRel (L := hierDefLanguage k A) HierDefRel.anc fun i : Fin 2 =>
    if i.val = 0 then u else v
/-- Formula expressing `T.succ u d = some v` in `hierDefLanguage k A`. -/
@[expose] def hdEdgeFOM {α : Type} (d : Fin k) (u v : α) : FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.inputRel (L := hierDefLanguage k A) (HierDefRel.edge d) fun i : Fin 2 =>
    if i.val = 0 then u else v
/-- Formula expressing `T.label u a` in `hierDefLanguage k A`. -/
@[expose] def hdLabelFOM {α : Type} (a : A) (u : α) : FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.inputRel (L := hierDefLanguage k A) (HierDefRel.label a) fun _ => u
/-- Formula expressing `Pattern.subtree u ∈ P.patterns` in `hierDefLanguage k A`. -/
@[expose] def hdSubPatFOM {α : Type} (u : α) : FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.inputRel (L := hierDefLanguage k A) HierDefRel.subPat fun _ => u
/-- Formula expressing `Pattern.context u v ∈ P.patterns` in `hierDefLanguage k A`. -/
@[expose] def hdCtxPatFOM {α : Type} (u v : α) : FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.inputRel (L := hierDefLanguage k A) HierDefRel.ctxPat fun i : Fin 2 =>
    if i.val = 0 then u else v
theorem realize_hdAncFOM {n : ℕ} {T : KOrderedTree k A n} (P : HierarchicalDef T) {α : Type}
    (u v : α) (env : α → Fin n) :
    (hdAncFOM (k := k) (A := A) u v).Realize (inst := P.toStructure) env ↔ T.Anc (env u) (env v) :=
  by let _ := P.toStructure; exact FOMFormula.realize_inputRel (L := hierDefLanguage k A) _ _ env
theorem realize_hdEdgeFOM {n : ℕ} {T : KOrderedTree k A n} (P : HierarchicalDef T) {α : Type}
    (d : Fin k) (u v : α) (env : α → Fin n) :
    (hdEdgeFOM (k := k) (A := A) d u v).Realize (inst := P.toStructure) env ↔
      T.succ (env u) d = some (env v) := by
  let _ := P.toStructure; exact FOMFormula.realize_inputRel (L := hierDefLanguage k A) _ _ env
theorem realize_hdLabelFOM {n : ℕ} {T : KOrderedTree k A n} (P : HierarchicalDef T) {α : Type}
    (a : A) (u : α) (env : α → Fin n) :
    (hdLabelFOM (k := k) (A := A) a u).Realize (inst := P.toStructure) env ↔ T.label (env u) a := by
  let _ := P.toStructure; exact FOMFormula.realize_inputRel (L := hierDefLanguage k A) _ _ env
theorem realize_hdSubPatFOM {n : ℕ} {T : KOrderedTree k A n} (P : HierarchicalDef T) {α : Type}
    (u : α) (env : α → Fin n) :
    (hdSubPatFOM (k := k) (A := A) u).Realize (inst := P.toStructure) env ↔
      Pattern.subtree (env u) ∈ P.patterns := by
  let _ := P.toStructure; exact FOMFormula.realize_inputRel (L := hierDefLanguage k A) _ _ env
theorem realize_hdCtxPatFOM {n : ℕ} {T : KOrderedTree k A n} (P : HierarchicalDef T) {α : Type}
    (u v : α) (env : α → Fin n) :
    (hdCtxPatFOM (k := k) (A := A) u v).Realize (inst := P.toStructure) env ↔
      Pattern.context (env u) (env v) ∈ P.patterns := by
  let _ := P.toStructure; exact FOMFormula.realize_inputRel (L := hierDefLanguage k A) _ _ env

end TreeAncFOM

end Papers.arxiv_1704_08705
