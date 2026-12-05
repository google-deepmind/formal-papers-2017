module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Dariusz Leniowski, Claire
   Mathieu, "Dynamic clustering to minimize the sum of radii", arXiv:1707.02577,
   https://arxiv.org/abs/1707.02577. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_02577.Areas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Offline Restricted Dynamic Programming (Section 3.1)

Formalizes Section 3.1 (`section:offline`, `main.tex:507-540`) of Monika Henzinger, Dariusz
Leniowski, and Claire Mathieu, *Dynamic clustering to minimize the sum of radii*
(`arXiv:1707.02577`).

## Main definitions

* `PairHierarchy.subtree`: the subtree `{u ∈ Π | IsAncestor v u}` of `T` rooted at `v`.
* `PairHierarchy.directCount`: the number `n_v` of clients `p ∈ C` directly assigned to `v`
  (`home(p) = v`), together with its identity `|C ∩ A(v)| = n_v + ∑_{w child of v} |C ∩ A(w)|`.
* `PairHierarchy.dpCost`: the bottom-up DP recurrence
  `x_v = if n_v > 0 then c_v else min(c_v, ∑_{w child of v} x_w)`.
* `PairHierarchy.extractSolOffline`: the top-down recursive solution extraction scanning all
  children (`main.tex:532-539`), returning `(S(v), steps)` with
  `steps ≤ |S(v)| * (level(v) - ρ_min + 1) * (1 + 2^(4κ))`.
* `PairHierarchy.extractSolFast`: the top-down recursive solution extraction scanning only
  `positivechildren(v) = {w ∈ children v | x_w > 0}`, returning the exact same optimal solution
  `S(v)` in `steps ≤ max 1 (|S(v)| * (level(v) - ρ_min + 1))` steps (`O(|S| log(W / f_min))`).

## Main results

* `PairHierarchy.dpCost_le_of_cover`: any subset `S ⊆ subtree v` covering `C ∩ A(v)` has cost at
  least `x_v`.
* `PairHierarchy.extractSolFast_spec` and `PairHierarchy.extractSolOffline_spec`: both extraction
  procedures produce an optimal restricted cover of `C ∩ A(v)` of cost exactly `x_v`, satisfying
  their respective worst-case step bounds.
* `PairHierarchy.dpCost_root_approx`: `OPT(C) ≤ x_root ≤ 40 * 2^(2κ) * OPT(C)`.
-/

public section

namespace Papers.arxiv_1707_02577

universe u

namespace PairHierarchy

variable {V : Type u} [MetricSpace V] {F : Finset V} {f : V → ℝ} {fMin W : ℝ}

/-- The height index `(v.level - minLogRadius fMin).toNat` of a node `v`, used as structural
recursion depth for bottom-up and top-down tree algorithms. -/
noncomputable def levelIdx (_H : PairHierarchy F f fMin W) (v : FacilityPair V) : ℕ :=
  (v.level - minLogRadius fMin).toNat

/-- For any child `w ∈ H.children v`, `levelIdx w + 1 = levelIdx v`. -/
theorem levelIdx_child_add_one (H : PairHierarchy F f fMin W) {v w : FacilityPair V}
    (hw : w ∈ H.children v) :
    H.levelIdx w + 1 = H.levelIdx v := by
  have hwP := (H.mem_children_iff.mp hw).1
  have hwlo := (H.mem_pairs_iff.mp hwP).1
  have hwlev := H.level_of_mem_children hw
  unfold levelIdx
  omega

/-- Nodes at the minimum logradius have no children in `H.pairs`. -/
theorem children_eq_empty_of_levelIdx_zero (H : PairHierarchy F f fMin W) {v : FacilityPair V}
    (h0 : H.levelIdx v = 0) :
    H.children v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  have h1 := H.levelIdx_child_add_one hw
  omega

/-- For any `v ∈ H.pairs`, `levelIdx v + 1 ≤ numLogRadii fMin W`. -/
theorem levelIdx_add_one_le_numLogRadii (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) {v : FacilityPair V} (hv : v ∈ H.pairs) :
    H.levelIdx v + 1 ≤ numLogRadii fMin W := by
  have ⟨hlo, hhi, _⟩ := H.mem_pairs_iff.mp hv
  have hcast := numLogRadii_intCast hfMin hfW
  unfold levelIdx
  omega

/-- The subtree of `T` rooted at `v`: all nodes `u ∈ H.pairs` with `H.IsAncestor v u`. -/
noncomputable def subtree (H : PairHierarchy F f fMin W) (v : FacilityPair V) :
    Finset (FacilityPair V) := by
  classical
  exact H.pairs.filter fun u ↦ H.IsAncestor v u

/-- Membership characterization for `H.subtree v`. -/
theorem mem_subtree_iff (H : PairHierarchy F f fMin W) {v u : FacilityPair V} :
    u ∈ H.subtree v ↔ H.IsAncestor v u := by
  classical
  unfold subtree
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.mem_pairs_right H, h⟩⟩

/-- Every node in `H.pairs` belongs to its own subtree. -/
theorem self_mem_subtree (H : PairHierarchy F f fMin W) {v : FacilityPair V} (hv : v ∈ H.pairs) :
    v ∈ H.subtree v :=
  H.mem_subtree_iff.mpr (H.isAncestor_refl hv)

/-- `H.subtree v` is a subset of `H.pairs`. -/
theorem subtree_subset_pairs (H : PairHierarchy F f fMin W) (v : FacilityPair V) :
    H.subtree v ⊆ H.pairs := by
  intro u hu
  exact (H.mem_subtree_iff.mp hu).mem_pairs_right H

/-- The subtree rooted at `H.root` is all of `H.pairs`. -/
theorem subtree_root_eq_pairs (H : PairHierarchy F f fMin W) :
    H.subtree H.root = H.pairs := by
  ext u
  rw [H.mem_subtree_iff]
  exact ⟨fun h ↦ h.mem_pairs_right H, fun hu ↦ H.isAncestor_root hu⟩

/-- A node `v` does not belong to the subtree of any of its children `w`. -/
theorem not_mem_child_subtree (H : PairHierarchy F f fMin W) {v w : FacilityPair V}
    (hw : w ∈ H.children v) :
    v ∉ H.subtree w := by
  rw [H.mem_subtree_iff]
  intro hanc
  have h1 := hanc.level_le H
  have h2 := H.level_of_mem_children hw
  omega

/-- Distinct children of `v` have disjoint subtrees. -/
theorem child_subtrees_disjoint (H : PairHierarchy F f fMin W) {v w₁ w₂ : FacilityPair V}
    (hw₁ : w₁ ∈ H.children v) (hw₂ : w₂ ∈ H.children v) (hne : w₁ ≠ w₂) :
    Disjoint (H.subtree w₁) (H.subtree w₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  exact hne (H.child_unique_of_isAncestor hw₁ hw₂
    (H.mem_subtree_iff.mp hu₁) (H.mem_subtree_iff.mp hu₂))

/-- Partition of `H.subtree v` into `{v}` and the disjoint union of child subtrees. -/
theorem mem_subtree_iff_eq_or_exists_child (H : PairHierarchy F f fMin W) {v u : FacilityPair V}
    (hv : v ∈ H.pairs) :
    u ∈ H.subtree v ↔ u = v ∨ ∃ w ∈ H.children v, u ∈ H.subtree w := by
  rw [H.mem_subtree_iff]
  by_cases heq : u = v
  · subst heq
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ H.isAncestor_refl hv⟩
  · constructor
    · intro hanc
      obtain ⟨w, hw, hwu⟩ := H.isAncestor_and_ne_iff_exists_child.mp ⟨hanc, heq⟩
      exact Or.inr ⟨w, hw, H.mem_subtree_iff.mpr hwu⟩
    · rintro (rfl | ⟨w, hw, hwu⟩)
      · exact (heq rfl).elim
      · exact (H.isAncestor_and_ne_iff_exists_child.mpr ⟨w, hw, H.mem_subtree_iff.mp hwu⟩).1

/-- Any subset `S ⊆ H.subtree v` not containing `v` partitions cleanly across `H.children v`. -/
private theorem sum_over_subtree_without_root [DecidableEq (FacilityPair V)]
    (H : PairHierarchy F f fMin W) {v : FacilityPair V}
    (hv : v ∈ H.pairs) {S : Finset (FacilityPair V)} (hS : S ⊆ H.subtree v) (hvS : v ∉ S)
    (g : FacilityPair V → ℝ) :
    ∑ u ∈ S, g u = ∑ w ∈ H.children v, ∑ u ∈ S ∩ H.subtree w, g u := by
  have hpart : S = (H.children v).biUnion fun w ↦ S ∩ H.subtree w := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro huS
      have huv := (H.mem_subtree_iff_eq_or_exists_child hv).mp (hS huS)
      rcases huv with rfl | ⟨w, hw, huw⟩
      · exact (hvS huS).elim
      · exact ⟨w, hw, huS, huw⟩
    · rintro ⟨_, _, huS, _⟩
      exact huS
  conv_lhs => rw [hpart]
  refine Finset.sum_biUnion fun w₁ hw₁ w₂ hw₂ hne ↦ ?_
  exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
    (H.child_subtrees_disjoint hw₁ hw₂ hne)

/-- Number `n_v` of clients in `C` directly assigned to node `v` (i.e., `home(p) = v`). -/
noncomputable def directCount (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) (C : Finset V) (v : FacilityPair V) : ℕ := by
  classical
  exact (C.filter fun p ↦ H.home hfMin hfW hW p = v).card

/-- `0 < directCount C v` iff some client `p ∈ C` has `home(p) = v`. -/
theorem directCount_pos_iff (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) {C : Finset V} {v : FacilityPair V} :
    0 < H.directCount hfMin hfW hW C v ↔ ∃ p ∈ C, H.home hfMin hfW hW p = v := by
  classical
  unfold directCount
  rw [Finset.card_pos]
  simp [Finset.Nonempty]

/-- Direct count for the empty client set is `0`. -/
@[simp]
theorem directCount_empty (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) (v : FacilityPair V) :
    H.directCount hfMin hfW hW ∅ v = 0 := by
  classical
  simp [directCount]

/-- Removing an existing client `p ∈ C` decrements `directCount` at `home(p)` by `1`. -/
theorem directCount_erase_self (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) {C C' : Finset V} {p : V}
    (hp : p ∈ C) (hC' : ∀ q, q ∈ C' ↔ q ∈ C ∧ q ≠ p) :
    H.directCount hfMin hfW hW C' (H.home hfMin hfW hW p) =
      H.directCount hfMin hfW hW C (H.home hfMin hfW hW p) - 1 := by
  classical
  unfold directCount
  have hp_filt : p ∈ C.filter fun q ↦ H.home hfMin hfW hW q = H.home hfMin hfW hW p :=
    Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hfilt : (C'.filter fun q ↦ H.home hfMin hfW hW q = H.home hfMin hfW hW p) =
      (C.filter fun q ↦ H.home hfMin hfW hW q = H.home hfMin hfW hW p).erase p := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase, hC']
    tauto
  rw [hfilt, Finset.card_erase_of_mem hp_filt]

/-- Removing an existing client `p ∈ C` leaves `directCount` unchanged at every `w ≠ home(p)`. -/
theorem directCount_erase_ne (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) {C C' : Finset V} {p : V}
    (hC' : ∀ q, q ∈ C' ↔ q ∈ C ∧ q ≠ p) {w : FacilityPair V}
    (hw : w ≠ H.home hfMin hfW hW p) :
    H.directCount hfMin hfW hW C' w = H.directCount hfMin hfW hW C w := by
  classical
  unfold directCount
  congr 1
  ext q
  simp only [Finset.mem_filter, hC']
  constructor
  · rintro ⟨⟨hqC, _⟩, hqh⟩; exact ⟨hqC, hqh⟩
  · rintro ⟨hqC, hqh⟩
    refine ⟨⟨hqC, ?_⟩, hqh⟩
    rintro rfl
    exact hw hqh.symm

/-- Inserting a new client `p ∉ C` increments `directCount` at `home(p)` by `1`. -/
theorem directCount_insert_self (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) {C C' : Finset V} {p : V}
    (hp : p ∉ C) (hC' : ∀ q, q ∈ C' ↔ q = p ∨ q ∈ C) :
    H.directCount hfMin hfW hW C' (H.home hfMin hfW hW p) =
      H.directCount hfMin hfW hW C (H.home hfMin hfW hW p) + 1 := by
  classical
  unfold directCount
  have hp_not : p ∉ C.filter fun q ↦ H.home hfMin hfW hW q = H.home hfMin hfW hW p :=
    fun h ↦ hp (Finset.mem_filter.mp h).1
  have hfilt : (C'.filter fun q ↦ H.home hfMin hfW hW q = H.home hfMin hfW hW p) =
      insert p (C.filter fun q ↦ H.home hfMin hfW hW q = H.home hfMin hfW hW p) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, hC']
    constructor
    · rintro ⟨rfl | hqC, hqh⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hqC, hqh⟩
    · rintro (rfl | ⟨hqC, hqh⟩)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr hqC, hqh⟩
  rw [hfilt, Finset.card_insert_of_notMem hp_not]

/-- Inserting a new client `p ∉ C` leaves `directCount` unchanged at every `w ≠ home(p)`. -/
theorem directCount_insert_ne (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) {C C' : Finset V} {p : V}
    (hC' : ∀ q, q ∈ C' ↔ q = p ∨ q ∈ C) {w : FacilityPair V}
    (hw : w ≠ H.home hfMin hfW hW p) :
    H.directCount hfMin hfW hW C' w = H.directCount hfMin hfW hW C w := by
  classical
  unfold directCount
  congr 1
  ext q
  simp only [Finset.mem_filter, hC']
  constructor
  · rintro ⟨rfl | hqC, hqh⟩
    · exact (hw hqh.symm).elim
    · exact ⟨hqC, hqh⟩
  · rintro ⟨hqC, hqh⟩
    exact ⟨Or.inr hqC, hqh⟩

/-- Number of clients in `C ∩ A(v)`. -/
noncomputable def areaClientCount (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) (C : Finset V) (v : FacilityPair V) : ℕ := by
  classical
  exact (C.filter fun p ↦ p ∈ H.area hfMin hfW hW v).card

/-- Client count identity (`main.tex:513, 555`):
`|C ∩ A(v)| = n_v + ∑_{w ∈ children v} |C ∩ A(w)|`. -/
theorem areaClientCount_eq_directCount_add_children (H : PairHierarchy F f fMin W)
    (hfMin : 0 < fMin) (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W)
    (C : Finset V) {v : FacilityPair V} (hv : v ∈ H.pairs) :
    H.areaClientCount hfMin hfW hW C v =
      H.directCount hfMin hfW hW C v +
        ∑ w ∈ H.children v, H.areaClientCount hfMin hfW hW C w := by
  classical
  unfold areaClientCount directCount
  set S_dir := C.filter fun p ↦ H.home hfMin hfW hW p = v
  set S_ch : FacilityPair V → Finset V := fun w ↦ C.filter fun p ↦ p ∈ H.area hfMin hfW hW w
  have hunion : (C.filter fun p ↦ p ∈ H.area hfMin hfW hW v) =
      S_dir ∪ (H.children v).biUnion S_ch := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, S_dir, S_ch]
    constructor
    · rintro ⟨hpC, hpA⟩
      rcases (H.mem_area_iff_eq_home_or_exists_child hfMin hfW hW hv).mp hpA with h | ⟨w, hw, hpw⟩
      · exact Or.inl ⟨hpC, h⟩
      · exact Or.inr ⟨w, hw, hpC, hpw⟩
    · rintro (⟨hpC, h⟩ | ⟨w, hw, hpC, hpw⟩)
      · exact ⟨hpC, (H.mem_area_iff_eq_home_or_exists_child hfMin hfW hW hv).mpr (Or.inl h)⟩
      · exact ⟨hpC, (H.mem_area_iff_eq_home_or_exists_child hfMin hfW hW hv).mpr
          (Or.inr ⟨w, hw, hpw⟩)⟩
  have hdisj_top : Disjoint S_dir ((H.children v).biUnion S_ch) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have heq := (Finset.mem_filter.mp hp₁).2
    rw [Finset.mem_biUnion] at hp₂
    obtain ⟨w, hw, hpw⟩ := hp₂
    exact H.home_eq_disjoint_child_area hfMin hfW hW hw (Finset.mem_filter.mp hpw).2 heq
  have hdisj_ch : (H.children v : Set (FacilityPair V)).PairwiseDisjoint S_ch := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    exact Set.disjoint_left.mp (H.child_areas_disjoint hfMin hfW hW hw₁ hw₂ hne)
      (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
  rw [hunion, Finset.card_union_of_disjoint hdisj_top, Finset.card_biUnion hdisj_ch]

/-- Auxiliary recursion for the bottom-up DP cost `x_v` (`main.tex:517-522`). -/
noncomputable def dpCostAux (H : PairHierarchy F f fMin W) (nCount : FacilityPair V → ℕ) :
    ℕ → FacilityPair V → ℝ
  | 0, v => if 0 < nCount v then H.nodeCost v else min (H.nodeCost v) 0
  | k + 1, v =>
    if 0 < nCount v then H.nodeCost v
    else min (H.nodeCost v) (∑ w ∈ H.children v, dpCostAux H nCount k w)

/-- The bottom-up DP cost `x_v` for node `v` given direct client counts `nCount`
(`main.tex:517-522`). -/
noncomputable def dpCost (H : PairHierarchy F f fMin W) (nCount : FacilityPair V → ℕ)
    (v : FacilityPair V) : ℝ :=
  H.dpCostAux nCount (H.levelIdx v) v

/-- Recurrence equation for `H.dpCost` on every node `v ∈ H.pairs` (`main.tex:518-521`). -/
theorem dpCost_eq (H : PairHierarchy F f fMin W) (nCount : FacilityPair V → ℕ)
    {v : FacilityPair V} (_hv : v ∈ H.pairs) :
    H.dpCost nCount v =
      if 0 < nCount v then H.nodeCost v
      else min (H.nodeCost v) (∑ w ∈ H.children v, H.dpCost nCount w) := by
  unfold dpCost
  cases hlv : H.levelIdx v with
  | zero =>
    rw [H.children_eq_empty_of_levelIdx_zero hlv, Finset.sum_empty]
    rfl
  | succ k =>
    simp only [dpCostAux]
    congr 2
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have h1 := H.levelIdx_child_add_one hw
    have hkw : H.levelIdx w = k := by omega
    rw [hkw]

/-- `0 ≤ H.dpCost nCount v` for every `v ∈ H.pairs`. -/
theorem dpCost_nonneg (H : PairHierarchy F f fMin W) (hf : ∀ j ∈ F, 0 < f j)
    (nCount : FacilityPair V → ℕ) {v : FacilityPair V} (hv : v ∈ H.pairs) :
    0 ≤ H.dpCost nCount v := by
  suffices h : ∀ k (v : FacilityPair V), v ∈ H.pairs → H.levelIdx v = k →
      0 ≤ H.dpCost nCount v from h (H.levelIdx v) v hv rfl
  intro k
  induction k with
  | zero =>
    intro v hv h0
    rw [H.dpCost_eq nCount hv, H.children_eq_empty_of_levelIdx_zero h0, Finset.sum_empty]
    have hpos := H.nodeCost_pos hf hv
    split_ifs <;> simp [le_of_lt hpos]
  | succ k ih =>
    intro v hv hk
    rw [H.dpCost_eq nCount hv]
    have hpos := H.nodeCost_pos hf hv
    have hsum : 0 ≤ ∑ w ∈ H.children v, H.dpCost nCount w := by
      refine Finset.sum_nonneg fun w hw ↦ ?_
      have hwP := (H.mem_children_iff.mp hw).1
      have h1 := H.levelIdx_child_add_one hw
      exact ih w hwP (by omega)
    split_ifs
    · exact le_of_lt hpos
    · exact le_min (le_of_lt hpos) hsum

/-- `H.dpCost nCount v ≤ H.nodeCost v` for every `v ∈ H.pairs`. -/
theorem dpCost_le_nodeCost (H : PairHierarchy F f fMin W) (nCount : FacilityPair V → ℕ)
    {v : FacilityPair V} (hv : v ∈ H.pairs) :
    H.dpCost nCount v ≤ H.nodeCost v := by
  rw [H.dpCost_eq nCount hv]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- **DP Optimality (Lower Bound)**: Every restricted cover `S ⊆ H.subtree v` covering
`C ∩ A(v)` has total cost at least `H.dpCost (H.directCount C) v`. -/
theorem dpCost_le_of_cover (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) (hf : ∀ j ∈ F, 0 < f j)
    (C : Finset V) {v : FacilityPair V} (hv : v ∈ H.pairs)
    {S : Finset (FacilityPair V)} (hS : S ⊆ H.subtree v)
    (hcov : ∀ p ∈ C, p ∈ H.area hfMin hfW hW v → ∃ u ∈ S, p ∈ H.area hfMin hfW hW u) :
    H.dpCost (H.directCount hfMin hfW hW C) v ≤ ∑ u ∈ S, H.nodeCost u := by
  classical
  suffices h : ∀ k (v : FacilityPair V), v ∈ H.pairs → H.levelIdx v = k →
      ∀ (S : Finset (FacilityPair V)), S ⊆ H.subtree v →
        (∀ p ∈ C, p ∈ H.area hfMin hfW hW v → ∃ u ∈ S, p ∈ H.area hfMin hfW hW u) →
        H.dpCost (H.directCount hfMin hfW hW C) v ≤ ∑ u ∈ S, H.nodeCost u from
    h (H.levelIdx v) v hv rfl S hS hcov
  intro k
  induction k with
  | zero =>
    intro v hv h0 S hS hcov
    rw [H.dpCost_eq _ hv, H.children_eq_empty_of_levelIdx_zero h0, Finset.sum_empty]
    have hpos := H.nodeCost_pos hf hv
    by_cases hn : 0 < H.directCount hfMin hfW hW C v
    · simp only [ite_eq_left hn]
      obtain ⟨p, hpC, hphome⟩ := (H.directCount_pos_iff hfMin hfW hW).mp hn
      have hpv : p ∈ H.area hfMin hfW hW v := hphome ▸ H.mem_area_home hfMin hfW hW p
      obtain ⟨u, huS, hpu⟩ := hcov p hpC hpv
      have huv : H.IsAncestor v u := H.mem_subtree_iff.mp (hS huS)
      have hvu : H.IsAncestor u v := hphome ▸ (H.mem_area_iff hfMin hfW hW).mp hpu
      have heq : u = v := hvu.antisymm H huv
      have hvS : v ∈ S := heq ▸ huS
      exact Finset.single_le_sum (f := fun x ↦ H.nodeCost x)
        (fun x hx ↦ le_of_lt (H.nodeCost_pos hf (H.subtree_subset_pairs v (hS hx)))) hvS
    · simp only [ite_eq_right hn, min_eq_right (le_of_lt hpos)]
      exact Finset.sum_nonneg fun x hx ↦
        le_of_lt (H.nodeCost_pos hf (H.subtree_subset_pairs v (hS hx)))
  | succ k ih =>
    intro v hv hk S hS hcov
    by_cases hvS : v ∈ S
    · have hsingle : H.nodeCost v ≤ ∑ u ∈ S, H.nodeCost u :=
        Finset.single_le_sum (f := fun x ↦ H.nodeCost x)
          (fun x hx ↦ le_of_lt (H.nodeCost_pos hf (H.subtree_subset_pairs v (hS hx)))) hvS
      exact le_trans (H.dpCost_le_nodeCost _ hv) hsingle
    · have hn0 : ¬(0 < H.directCount hfMin hfW hW C v) := by
        intro hn
        obtain ⟨p, hpC, hphome⟩ := (H.directCount_pos_iff hfMin hfW hW).mp hn
        have hpv : p ∈ H.area hfMin hfW hW v := hphome ▸ H.mem_area_home hfMin hfW hW p
        obtain ⟨u, huS, hpu⟩ := hcov p hpC hpv
        have huv : H.IsAncestor v u := H.mem_subtree_iff.mp (hS huS)
        have hvu : H.IsAncestor u v := hphome ▸ (H.mem_area_iff hfMin hfW hW).mp hpu
        have heq : u = v := hvu.antisymm H huv
        exact hvS (heq ▸ huS)
      rw [H.dpCost_eq _ hv, ite_eq_right hn0]
      refine le_trans (min_le_right _ _) ?_
      rw [H.sum_over_subtree_without_root hv hS hvS]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      have hwP := (H.mem_children_iff.mp hw).1
      have h1 := H.levelIdx_child_add_one hw
      refine ih w hwP (by omega) (S ∩ H.subtree w) Finset.inter_subset_right ?_
      intro p hpC hpw
      have hpv : p ∈ H.area hfMin hfW hW v :=
        H.area_subset_of_isAncestor hfMin hfW hW
          ((H.mem_children_iff.mp hw).2.2 ▸
            H.isAncestor_parent hwP (H.mem_children_iff.mp hw).2.1) hpw
      obtain ⟨u, huS, hpu⟩ := hcov p hpC hpv
      have hu_sub_v := (H.mem_subtree_iff_eq_or_exists_child hv).mp (hS huS)
      rcases hu_sub_v with rfl | ⟨w', hw', huw'⟩
      · exact (hvS huS).elim
      · have hpw' : p ∈ H.area hfMin hfW hW w' :=
          H.area_subset_of_isAncestor hfMin hfW hW (H.mem_subtree_iff.mp huw') hpu
        have hw_eq : w' = w :=
          H.child_unique_of_isAncestor hw' hw ((H.mem_area_iff hfMin hfW hW).mp hpw')
            ((H.mem_area_iff hfMin hfW hW).mp hpw)
        subst hw_eq
        exact ⟨u, Finset.mem_inter.mpr ⟨huS, huw'⟩, hpu⟩

/-- Auxiliary recursion for the fast `positivechildren` top-down extraction returning
`(S(v), steps)` (`main.tex:532-536` + Theorem 1 `O(s log(W / f_min))`). -/
noncomputable def extractSolFastAux (H : PairHierarchy F f fMin W)
    (xVal : FacilityPair V → ℝ) (posChildren : FacilityPair V → Finset (FacilityPair V)) :
    ℕ → FacilityPair V → Finset (FacilityPair V) × ℕ
  | 0, v =>
    if xVal v = 0 then (∅, 1)
    else if xVal v = H.nodeCost v then ({v}, 1)
    else (∅, 1)
  | k + 1, v => by
    classical
    exact if xVal v = 0 then (∅, 1)
    else if xVal v = H.nodeCost v then ({v}, 1)
    else
      ((posChildren v).biUnion fun w ↦ (extractSolFastAux H xVal posChildren k w).1,
       1 + ∑ w ∈ posChildren v, (extractSolFastAux H xVal posChildren k w).2)

/-- Fast top-down solution extraction using `posChildren v = {w ∈ children v | x_w > 0}`. -/
noncomputable def extractSolFast (H : PairHierarchy F f fMin W)
    (xVal : FacilityPair V → ℝ) (posChildren : FacilityPair V → Finset (FacilityPair V))
    (v : FacilityPair V) : Finset (FacilityPair V) × ℕ :=
  H.extractSolFastAux xVal posChildren (H.levelIdx v) v

/-- Unfolding equations for `extractSolFast` at any `v ∈ H.pairs` when
`posChildren v ⊆ H.children v`. -/
private theorem extractSolFast_eq_cases [DecidableEq (FacilityPair V)]
    (H : PairHierarchy F f fMin W) (xVal : FacilityPair V → ℝ)
    (posChildren : FacilityPair V → Finset (FacilityPair V))
    (hpos_sub : ∀ u ∈ H.pairs, posChildren u ⊆ H.children u)
    {v : FacilityPair V} (hv : v ∈ H.pairs) :
    (xVal v = 0 → H.extractSolFast xVal posChildren v = (∅, 1)) ∧
    (xVal v ≠ 0 → xVal v = H.nodeCost v → H.extractSolFast xVal posChildren v = ({v}, 1)) ∧
    (xVal v ≠ 0 → xVal v ≠ H.nodeCost v →
      (H.extractSolFast xVal posChildren v).1 =
        (posChildren v).biUnion (fun w ↦ (H.extractSolFast xVal posChildren w).1) ∧
      (H.extractSolFast xVal posChildren v).2 =
        1 + ∑ w ∈ posChildren v, (H.extractSolFast xVal posChildren w).2) := by
  unfold extractSolFast
  cases hlv : H.levelIdx v with
  | zero =>
    have hempty : posChildren v = ∅ :=
      Finset.subset_empty.mp (H.children_eq_empty_of_levelIdx_zero hlv ▸ hpos_sub v hv)
    refine ⟨?_, ?_, ?_⟩
    · intro hx0; simp only [extractSolFastAux, ite_eq_left hx0]
    · intro hx0 hxc; simp only [extractSolFastAux, ite_eq_right hx0, ite_eq_left hxc]
    · intro hx0 hxc; simp only [extractSolFastAux, ite_eq_right hx0, ite_eq_right hxc, hempty]
      exact ⟨rfl, rfl⟩
  | succ k =>
    refine ⟨?_, ?_, ?_⟩
    · intro hx0; simp only [extractSolFastAux, ite_eq_left hx0]
    · intro hx0 hxc; simp only [extractSolFastAux, ite_eq_right hx0, ite_eq_left hxc]
    · intro hx0 hxc
      simp only [extractSolFastAux, ite_eq_right hx0, ite_eq_right hxc]
      constructor
      · ext u
        simp only [Finset.mem_biUnion]
        constructor <;> rintro ⟨w, hw, huw⟩
        · have h1 := H.levelIdx_child_add_one (hpos_sub v hv hw)
          have hkw : H.levelIdx w = k := by omega
          exact ⟨w, hw, hkw ▸ huw⟩
        · have h1 := H.levelIdx_child_add_one (hpos_sub v hv hw)
          have hkw : H.levelIdx w = k := by omega
          exact ⟨w, hw, hkw ▸ huw⟩
      · congr 1
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have h1 := H.levelIdx_child_add_one (hpos_sub v hv hw)
        have hkw : H.levelIdx w = k := by omega
        rw [hkw]

/-- Full specification of `extractSolFast` under the DP & `posChildren` invariants:
it returns a subset `S ⊆ H.subtree v` covering `C ∩ A(v)`, with exact cost `xVal v`,
and step count `1` if `xVal v = 0` and at most `S.card * (levelIdx v + 1)` if `xVal v > 0`. -/
theorem extractSolFast_spec (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) (hf : ∀ j ∈ F, 0 < f j)
    (C : Finset V) (xVal : FacilityPair V → ℝ)
    (posChildren : FacilityPair V → Finset (FacilityPair V))
    (hx_eq : ∀ u ∈ H.pairs, xVal u = H.dpCost (H.directCount hfMin hfW hW C) u)
    (hpos_eq : ∀ u ∈ H.pairs, posChildren u = (H.children u).filter fun w ↦ 0 < xVal w)
    {v : FacilityPair V} (hv : v ∈ H.pairs) :
    let res := H.extractSolFast xVal posChildren v
    res.1 ⊆ H.subtree v ∧
      (∀ p ∈ C, p ∈ H.area hfMin hfW hW v → ∃ u ∈ res.1, p ∈ H.area hfMin hfW hW u) ∧
      (∑ u ∈ res.1, H.nodeCost u = xVal v) ∧
      (xVal v = 0 → res.1 = ∅ ∧ res.2 = 1) ∧
      (0 < xVal v → res.1.Nonempty ∧ res.2 ≤ res.1.card * (H.levelIdx v + 1)) := by
  classical
  have hpos_sub : ∀ u ∈ H.pairs, posChildren u ⊆ H.children u := by
    intro u hu
    rw [hpos_eq u hu]
    exact Finset.filter_subset _ _
  suffices h : ∀ k (v : FacilityPair V), v ∈ H.pairs → H.levelIdx v = k →
      let res := H.extractSolFast xVal posChildren v
      res.1 ⊆ H.subtree v ∧
        (∀ p ∈ C, p ∈ H.area hfMin hfW hW v → ∃ u ∈ res.1, p ∈ H.area hfMin hfW hW u) ∧
        (∑ u ∈ res.1, H.nodeCost u = xVal v) ∧
        (xVal v = 0 → res.1 = ∅ ∧ res.2 = 1) ∧
        (0 < xVal v → res.1.Nonempty ∧ res.2 ≤ res.1.card * (H.levelIdx v + 1)) from
    h (H.levelIdx v) v hv rfl
  intro k
  induction k with
  | zero =>
    intro v hv h0
    have hcases := H.extractSolFast_eq_cases xVal posChildren hpos_sub hv
    have hch_empty := H.children_eq_empty_of_levelIdx_zero h0
    have hdp := H.dpCost_eq (H.directCount hfMin hfW hW C) hv
    rw [hch_empty, Finset.sum_empty] at hdp
    have hxv := (hx_eq v hv).trans hdp
    have hcpos := H.nodeCost_pos hf hv
    by_cases hn : 0 < H.directCount hfMin hfW hW C v
    · simp only [ite_eq_left hn] at hxv
      have hne0 : xVal v ≠ 0 := by linarith
      have hres := hcases.2.1 hne0 hxv
      dsimp only
      rw [hres]
      refine ⟨Finset.singleton_subset_iff.mpr (H.self_mem_subtree hv), ?_, ?_, ?_, ?_⟩
      · intro p _ hpv
        exact ⟨v, Finset.mem_singleton_self v, hpv⟩
      · simp [hxv]
      · intro h0'; exact (hne0 h0').elim
      · intro _; exact ⟨Finset.singleton_nonempty v, by simp [h0]⟩
    · simp only [ite_eq_right hn, min_eq_right (le_of_lt hcpos)] at hxv
      have hres := hcases.1 hxv
      dsimp only
      rw [hres]
      refine ⟨Finset.empty_subset _, ?_, ?_, ?_, ?_⟩
      · intro p hpC hpv
        rcases (H.mem_area_iff_eq_home_or_exists_child hfMin hfW hW hv).mp hpv with
          hhome | ⟨w, hw, _⟩
        · exact (hn ((H.directCount_pos_iff hfMin hfW hW).mpr ⟨p, hpC, hhome⟩)).elim
        · rw [hch_empty] at hw
          exact (Finset.notMem_empty _ hw).elim
      · simp [hxv]
      · intro _; exact ⟨rfl, rfl⟩
      · intro hlt; linarith
  | succ k ih =>
    intro v hv hk
    have hcases := H.extractSolFast_eq_cases xVal posChildren hpos_sub hv
    have hdp := H.dpCost_eq (H.directCount hfMin hfW hW C) hv
    have hxv := (hx_eq v hv).trans hdp
    have hcpos := H.nodeCost_pos hf hv
    have hxv_nn : 0 ≤ xVal v := hx_eq v hv ▸ H.dpCost_nonneg hf _ hv
    have hch_nn : ∀ w ∈ H.children v, 0 ≤ xVal w := fun w hw ↦
      hx_eq w (H.mem_children_iff.mp hw).1 ▸ H.dpCost_nonneg hf _ (H.mem_children_iff.mp hw).1
    have hsum_eq : ∑ w ∈ H.children v, H.dpCost (H.directCount hfMin hfW hW C) w =
        ∑ w ∈ H.children v, xVal w :=
      Finset.sum_congr rfl fun w hw ↦ (hx_eq w (H.mem_children_iff.mp hw).1).symm
    rw [hsum_eq] at hxv
    by_cases hx0 : xVal v = 0
    · have hres := hcases.1 hx0
      dsimp only
      rw [hres]
      have hn0 : ¬(0 < H.directCount hfMin hfW hW C v) := by
        intro hn
        rw [ite_eq_left hn] at hxv
        linarith
      rw [ite_eq_right hn0] at hxv
      have hsum0 : ∑ w ∈ H.children v, xVal w = 0 := by
        have hmin0 : min (H.nodeCost v) (∑ w ∈ H.children v, xVal w) = 0 := by linarith
        rcases min_cases (H.nodeCost v) (∑ w ∈ H.children v, xVal w) with ⟨h1, _⟩ | ⟨h1, _⟩
        · linarith
        · linarith
      have hall0 : ∀ w ∈ H.children v, xVal w = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hch_nn).mp hsum0
      refine ⟨Finset.empty_subset _, ?_, ?_, ?_, ?_⟩
      · intro p hpC hpv
        rcases (H.mem_area_iff_eq_home_or_exists_child hfMin hfW hW hv).mp hpv with
          hhome | ⟨w, hw, hpw⟩
        · exact (hn0 ((H.directCount_pos_iff hfMin hfW hW).mpr ⟨p, hpC, hhome⟩)).elim
        · have hwP := (H.mem_children_iff.mp hw).1
          have h1 := H.levelIdx_child_add_one hw
          have ihw := ih w hwP (by omega)
          have hw0 := hall0 w hw
          obtain ⟨u, hu, _⟩ := ihw.2.1 p hpC hpw
          rw [(ihw.2.2.2.1 hw0).1] at hu
          exact (Finset.notMem_empty _ hu).elim
      · simp [hx0]
      · intro _; exact ⟨rfl, rfl⟩
      · intro hlt; linarith
    · by_cases hxc : xVal v = H.nodeCost v
      · have hres := hcases.2.1 hx0 hxc
        dsimp only
        rw [hres]
        refine ⟨Finset.singleton_subset_iff.mpr (H.self_mem_subtree hv), ?_, ?_, ?_, ?_⟩
        · intro p _ hpv
          exact ⟨v, Finset.mem_singleton_self v, hpv⟩
        · simp [hxc]
        · intro h0'; exact (hx0 h0').elim
        · intro _; exact ⟨Finset.singleton_nonempty v, by simp⟩
      · have ⟨hres1, hres2⟩ := hcases.2.2 hx0 hxc
        have hn0 : ¬(0 < H.directCount hfMin hfW hW C v) := by
          intro hn
          rw [ite_eq_left hn] at hxv
          exact hxc hxv
        rw [ite_eq_right hn0] at hxv
        have hxv_eq_sum : xVal v = ∑ w ∈ H.children v, xVal w := by
          rcases min_cases (H.nodeCost v) (∑ w ∈ H.children v, xVal w) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hxc (hxv.trans h1)).elim
          · exact hxv.trans h1
        have hxv_pos : 0 < xVal v := lt_of_le_of_ne hxv_nn (Ne.symm hx0)
        have hpos_sum : ∑ w ∈ posChildren v, xVal w = xVal v := by
          rw [hxv_eq_sum, hpos_eq v hv]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot ↦ ?_
          rw [Finset.mem_filter] at hnot
          have hle : xVal w ≤ 0 := by
            by_contra hgt
            push Not at hgt
            exact hnot ⟨hw, hgt⟩
          exact le_antisymm hle (hch_nn w hw)
        have hdisj_res : (posChildren v : Set (FacilityPair V)).PairwiseDisjoint
            (fun w ↦ (H.extractSolFast xVal posChildren w).1) := by
          intro w₁ hw₁ w₂ hw₂ hne
          have hw₁c := hpos_sub v hv hw₁
          have hw₂c := hpos_sub v hv hw₂
          have ih₁ := ih w₁ (H.mem_children_iff.mp hw₁c).1
            (by have := H.levelIdx_child_add_one hw₁c; omega)
          have ih₂ := ih w₂ (H.mem_children_iff.mp hw₂c).1
            (by have := H.levelIdx_child_add_one hw₂c; omega)
          exact Disjoint.mono ih₁.1 ih₂.1 (H.child_subtrees_disjoint hw₁c hw₂c hne)
        dsimp only
        rw [hres1, hres2]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro u hu
          rw [Finset.mem_biUnion] at hu
          obtain ⟨w, hw, huw⟩ := hu
          have hwc := hpos_sub v hv hw
          have hwP := (H.mem_children_iff.mp hwc).1
          have ihw := ih w hwP (by have := H.levelIdx_child_add_one hwc; omega)
          exact (H.mem_subtree_iff_eq_or_exists_child hv).mpr (Or.inr ⟨w, hwc, ihw.1 huw⟩)
        · intro p hpC hpv
          rcases (H.mem_area_iff_eq_home_or_exists_child hfMin hfW hW hv).mp hpv with
            hhome | ⟨w, hwc, hpw⟩
          · exact (hn0 ((H.directCount_pos_iff hfMin hfW hW).mpr ⟨p, hpC, hhome⟩)).elim
          · have hwP := (H.mem_children_iff.mp hwc).1
            have ihw := ih w hwP (by have := H.levelIdx_child_add_one hwc; omega)
            obtain ⟨u, huw, hpu⟩ := ihw.2.1 p hpC hpw
            have hw_pos : 0 < xVal w := by
              by_contra hle
              push Not at hle
              have hw0 : xVal w = 0 := le_antisymm hle (hch_nn w hwc)
              rw [(ihw.2.2.2.1 hw0).1] at huw
              exact Finset.notMem_empty _ huw
            have hw_mem : w ∈ posChildren v := by
              rw [hpos_eq v hv]
              exact Finset.mem_filter.mpr ⟨hwc, hw_pos⟩
            exact ⟨u, Finset.mem_biUnion.mpr ⟨w, hw_mem, huw⟩, hpu⟩
        · rw [Finset.sum_biUnion hdisj_res, ← hpos_sum]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hwc := hpos_sub v hv hw
          have hwP := (H.mem_children_iff.mp hwc).1
          exact (ih w hwP (by have := H.levelIdx_child_add_one hwc; omega)).2.2.1
        · intro h0'; exact (hx0 h0').elim
        · intro _
          have hpos_ne : (posChildren v).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            rw [hempty, Finset.sum_empty] at hpos_sum
            linarith
          have hcard_eq : ((posChildren v).biUnion fun w ↦
              (H.extractSolFast xVal posChildren w).1).card =
              ∑ w ∈ posChildren v, (H.extractSolFast xVal posChildren w).1.card :=
            Finset.card_biUnion hdisj_res
          have hcard_pos :
              0 < ∑ w ∈ posChildren v, (H.extractSolFast xVal posChildren w).1.card := by
            obtain ⟨w₀, hw₀⟩ := hpos_ne
            have hwc := hpos_sub v hv hw₀
            have hwP := (H.mem_children_iff.mp hwc).1
            have hw₀' : w₀ ∈ (H.children v).filter fun w ↦ 0 < xVal w := hpos_eq v hv ▸ hw₀
            have hwpos : 0 < xVal w₀ := (Finset.mem_filter.mp hw₀').2
            have ihw := ih w₀ hwP (by have := H.levelIdx_child_add_one hwc; omega)
            have hne := (ihw.2.2.2.2 hwpos).1
            have h1 : 0 < (H.extractSolFast xVal posChildren w₀).1.card := Finset.card_pos.mpr hne
            have hle := Finset.single_le_sum
              (f := fun w ↦ (H.extractSolFast xVal posChildren w).1.card)
              (fun _ _ ↦ Nat.zero_le _) hw₀
            omega
          refine ⟨Finset.card_pos.mp (by omega), ?_⟩
          have hsteps : ∑ w ∈ posChildren v, (H.extractSolFast xVal posChildren w).2 ≤
              ∑ w ∈ posChildren v, (H.extractSolFast xVal posChildren w).1.card * (k + 1) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hwc := hpos_sub v hv hw
            have hwP := (H.mem_children_iff.mp hwc).1
            have hw' : w ∈ (H.children v).filter fun u ↦ 0 < xVal u := hpos_eq v hv ▸ hw
            have hwpos : 0 < xVal w := (Finset.mem_filter.mp hw').2
            have hlv_w : H.levelIdx w = k := by have := H.levelIdx_child_add_one hwc; omega
            have ihw := ih w hwP hlv_w
            simpa [hlv_w] using (ihw.2.2.2.2 hwpos).2
          rw [← Finset.sum_mul] at hsteps
          rw [hcard_eq, hk]
          have h1 : 1 ≤ ∑ w ∈ posChildren v, (H.extractSolFast xVal posChildren w).1.card :=
            hcard_pos
          nlinarith

/-- Standard offline top-down extraction scanning all children (`main.tex:532-539`), returning
`(S(v), steps)` with `steps ≤ |S(v)| * (level(v) - ρ_min + 1) * (1 + 2^(4κ))`. -/
noncomputable def extractSolOffline (H : PairHierarchy F f fMin W)
    (xVal : FacilityPair V → ℝ) (v : FacilityPair V) : Finset (FacilityPair V) × ℕ :=
  H.extractSolFast xVal H.children v

/-- Offline extraction (`main.tex:532-539`) returns the exact same optimal solution as
`extractSolFast`, with worst-case step count `O(2^(4κ) * log(W / f_min) * |S|)`. -/
theorem extractSolOffline_spec (H : PairHierarchy F f fMin W) {κ : ℝ}
    (hκ : HasDoublingDim V κ) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) (hf : ∀ j ∈ F, 0 < f j)
    (C : Finset V) (xVal : FacilityPair V → ℝ)
    (hx_eq : ∀ u ∈ H.pairs, xVal u = H.dpCost (H.directCount hfMin hfW hW C) u)
    {v : FacilityPair V} (hv : v ∈ H.pairs) :
    let res := H.extractSolOffline xVal v
    res.1 = (H.extractSolFast xVal
      (fun u ↦ (H.children u).filter fun w ↦ 0 < xVal w) v).1 ∧
      (xVal v = 0 → res.2 = 1) ∧
      (0 < xVal v → (res.2 : ℝ) ≤
        (res.1.card : ℝ) * ((H.levelIdx v + 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (4 * κ))) := by
  classical
  let posCh : FacilityPair V → Finset (FacilityPair V) :=
    fun u ↦ (H.children u).filter fun w ↦ 0 < xVal w
  have hpos_sub : ∀ u ∈ H.pairs, posCh u ⊆ H.children u :=
    fun _ _ ↦ Finset.filter_subset _ _
  have hch_sub : ∀ u ∈ H.pairs, H.children u ⊆ H.children u := fun _ _ ↦ subset_rfl
  suffices h : ∀ k (v : FacilityPair V), v ∈ H.pairs → H.levelIdx v = k →
      let res := H.extractSolOffline xVal v
      res.1 = (H.extractSolFast xVal posCh v).1 ∧
        (xVal v = 0 → res.2 = 1) ∧
        (0 < xVal v → (res.2 : ℝ) ≤
          (res.1.card : ℝ) * ((H.levelIdx v + 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (4 * κ))) from
    h (H.levelIdx v) v hv rfl
  intro k
  induction k with
  | zero =>
    intro v hv h0
    have hcases_off := H.extractSolFast_eq_cases xVal H.children hch_sub hv
    have hcases_fast := H.extractSolFast_eq_cases xVal posCh hpos_sub hv
    have hch_empty := H.children_eq_empty_of_levelIdx_zero h0
    have hpos_empty : posCh v = ∅ := by simp [posCh, hch_empty]
    have hspec := H.extractSolFast_spec hfMin hfW hW hf C xVal posCh hx_eq (fun _ _ ↦ rfl) hv
    unfold extractSolOffline
    dsimp only
    by_cases hx0 : xVal v = 0
    · rw [hcases_off.1 hx0, hcases_fast.1 hx0]
      exact ⟨rfl, fun _ ↦ rfl, fun hlt ↦ by linarith⟩
    · by_cases hxc : xVal v = H.nodeCost v
      · rw [hcases_off.2.1 hx0 hxc, hcases_fast.2.1 hx0 hxc]
        refine ⟨rfl, fun h ↦ (hx0 h).elim, fun _ ↦ ?_⟩
        have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * κ) := by positivity
        simp [h0]
        linarith
      · have ⟨hof1, hof2⟩ := hcases_off.2.2 hx0 hxc
        have ⟨hfa1, _⟩ := hcases_fast.2.2 hx0 hxc
        rw [hof1, hof2, hfa1, hch_empty, hpos_empty]
        refine ⟨rfl, fun h ↦ (hx0 h).elim, fun hlt ↦ ?_⟩
        have hne := (hspec.2.2.2.2 hlt).1
        rw [hfa1, hpos_empty] at hne
        simp at hne
  | succ k ih =>
    intro v hv hk
    have hcases_off := H.extractSolFast_eq_cases xVal H.children hch_sub hv
    have hcases_fast := H.extractSolFast_eq_cases xVal posCh hpos_sub hv
    have hspec := H.extractSolFast_spec hfMin hfW hW hf C xVal posCh hx_eq (fun _ _ ↦ rfl) hv
    have hch_nn : ∀ w ∈ H.children v, 0 ≤ xVal w := fun w hw ↦
      hx_eq w (H.mem_children_iff.mp hw).1 ▸ H.dpCost_nonneg hf _ (H.mem_children_iff.mp hw).1
    unfold extractSolOffline
    dsimp only
    by_cases hx0 : xVal v = 0
    · rw [hcases_off.1 hx0, hcases_fast.1 hx0]
      exact ⟨rfl, fun _ ↦ rfl, fun hlt ↦ by linarith⟩
    · by_cases hxc : xVal v = H.nodeCost v
      · rw [hcases_off.2.1 hx0 hxc, hcases_fast.2.1 hx0 hxc]
        refine ⟨rfl, fun h ↦ (hx0 h).elim, fun _ ↦ ?_⟩
        have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * κ) := by positivity
        have h1 : (1 : ℝ) ≤ ((H.levelIdx v + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        simp only [Finset.card_singleton, Nat.cast_one, one_mul]
        nlinarith
      · have ⟨hof1, hof2⟩ := hcases_off.2.2 hx0 hxc
        have ⟨hfa1, _⟩ := hcases_fast.2.2 hx0 hxc
        rw [hof1, hof2, hfa1]
        have hset_eq : ((H.children v).biUnion fun w ↦ (H.extractSolFast xVal H.children w).1) =
            ((posCh v).biUnion fun w ↦ (H.extractSolFast xVal posCh w).1) := by
          ext u
          simp only [Finset.mem_biUnion]
          constructor
          · rintro ⟨w, hw, huw⟩
            have hwP := (H.mem_children_iff.mp hw).1
            have ihw := ih w hwP (by have := H.levelIdx_child_add_one hw; omega)
            have huw' : u ∈ (H.extractSolFast xVal posCh w).1 := ihw.1 ▸ huw
            have hw_pos : 0 < xVal w := by
              by_contra hle
              push Not at hle
              have hw0 : xVal w = 0 := le_antisymm hle (hch_nn w hw)
              have hsw := H.extractSolFast_spec hfMin hfW hW hf C xVal posCh hx_eq
                (fun _ _ ↦ rfl) hwP
              rw [(hsw.2.2.2.1 hw0).1] at huw'
              exact Finset.notMem_empty _ huw'
            exact ⟨w, Finset.mem_filter.mpr ⟨hw, hw_pos⟩, huw'⟩
          · rintro ⟨w, hw, huw⟩
            have hwc := hpos_sub v hv hw
            have hwP := (H.mem_children_iff.mp hwc).1
            have ihw := ih w hwP (by have := H.levelIdx_child_add_one hwc; omega)
            exact ⟨w, hwc, ihw.1.symm ▸ huw⟩
        refine ⟨hset_eq, fun h ↦ (hx0 h).elim, fun hlt ↦ ?_⟩
        rw [hset_eq]
        set Sfast := (posCh v).biUnion fun w ↦ (H.extractSolFast xVal posCh w).1
        have hSfast_ne : Sfast.Nonempty := by
          have := (hspec.2.2.2.2 hlt).1
          rw [hfa1] at this
          exact this
        have hSfast_card_ge1 : (1 : ℝ) ≤ (Sfast.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hSfast_ne
        have hdisj : (posCh v : Set (FacilityPair V)).PairwiseDisjoint
            (fun w ↦ (H.extractSolFast xVal posCh w).1) := by
          intro w₁ hw₁ w₂ hw₂ hne
          have hw₁c := hpos_sub v hv hw₁
          have hw₂c := hpos_sub v hv hw₂
          have h1 := H.extractSolFast_spec hfMin hfW hW hf C xVal posCh hx_eq
            (fun _ _ ↦ rfl) (H.mem_children_iff.mp hw₁c).1
          have h2 := H.extractSolFast_spec hfMin hfW hW hf C xVal posCh hx_eq
            (fun _ _ ↦ rfl) (H.mem_children_iff.mp hw₂c).1
          exact Disjoint.mono h1.1 h2.1 (H.child_subtrees_disjoint hw₁c hw₂c hne)
        have hcard_sum : (Sfast.card : ℝ) =
            ∑ w ∈ posCh v, ((H.extractSolFast xVal posCh w).1.card : ℝ) := by
          exact_mod_cast Finset.card_biUnion hdisj
        have hsum_split : ∑ w ∈ H.children v, ((H.extractSolFast xVal H.children w).2 : ℝ) =
            (∑ w ∈ posCh v, ((H.extractSolFast xVal H.children w).2 : ℝ)) +
              (∑ w ∈ (H.children v).filter (fun w ↦ ¬(0 < xVal w)),
                ((H.extractSolFast xVal H.children w).2 : ℝ)) := by
          exact (Finset.sum_filter_add_sum_filter_not (H.children v) (fun w ↦ 0 < xVal w) _).symm
        have hzero_le : ∑ w ∈ (H.children v).filter (fun w ↦ ¬(0 < xVal w)),
            ((H.extractSolFast xVal H.children w).2 : ℝ) ≤ (2 : ℝ) ^ (4 * κ) := by
          have heq1 : ∑ w ∈ (H.children v).filter (fun w ↦ ¬(0 < xVal w)),
              ((H.extractSolFast xVal H.children w).2 : ℝ) =
              ∑ _w ∈ (H.children v).filter (fun w ↦ ¬(0 < xVal w)), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            have ⟨hwc, hnot⟩ := Finset.mem_filter.mp hw
            have hwP := (H.mem_children_iff.mp hwc).1
            have hw0 : xVal w = 0 := le_antisymm (not_lt.mp hnot) (hch_nn w hwc)
            have ihw := ih w hwP (by have := H.levelIdx_child_add_one hwc; omega)
            exact_mod_cast ihw.2.1 hw0
          rw [heq1, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard_le : ((H.children v).filter (fun w ↦ ¬(0 < xVal w))).card ≤
              (H.children v).card := Finset.card_filter_le _ _
          exact le_trans (by exact_mod_cast hcard_le) (H.lemma_degree hκ v)
        have hpos_le : ∑ w ∈ posCh v, ((H.extractSolFast xVal H.children w).2 : ℝ) ≤
            (Sfast.card : ℝ) * ((k + 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (4 * κ)) := by
          have hterm : ∑ w ∈ posCh v, ((H.extractSolFast xVal H.children w).2 : ℝ) ≤
              ∑ w ∈ posCh v, ((H.extractSolFast xVal posCh w).1.card : ℝ) *
                ((k + 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (4 * κ)) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hwc := hpos_sub v hv hw
            have hwP := (H.mem_children_iff.mp hwc).1
            have hlv_w : H.levelIdx w = k := by have := H.levelIdx_child_add_one hwc; omega
            have hwpos : 0 < xVal w := (Finset.mem_filter.mp hw).2
            have ihw := ih w hwP hlv_w
            have hbound := ihw.2.2 hwpos
            rw [ihw.1, hlv_w] at hbound
            exact hbound
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← hcard_sum] at hterm
          exact hterm
        have hcast : ((1 + ∑ w ∈ H.children v, (H.extractSolFast xVal H.children w).2 : ℕ) : ℝ) =
            1 + ∑ w ∈ H.children v, ((H.extractSolFast xVal H.children w).2 : ℝ) := by
          push_cast
          rfl
        rw [hcast, hsum_split, hk]
        have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * κ) := by positivity
        have hk_cast : (((k + 1 + 1 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hk_cast]
        nlinarith

/-- **Root DP Approximation Theorem (`section:offline`, `main.tex:510, 527`)**:
For any finite client set `C`, the root DP value `x_root` satisfies
`OPT(C) ≤ x_root ≤ 40 * 2^(2κ) * OPT(C)`. -/
theorem dpCost_root_approx {hF : F.Nonempty}
    (H : PairHierarchy F f (minOpeningCost F hF f) W) {κ : ℝ}
    (hκ : HasDoublingDim V κ) (hf : ∀ j ∈ F, 0 < f j)
    (hfW : minOpeningCost F hF f ≤ W) (hW : ∀ x y : V, dist x y ≤ W)
    (C : Finset V) :
    optCost F f (C : Set V) ≤ H.dpCost (H.directCount (minOpeningCost_pos hF hf) hfW hW C) H.root ∧
      H.dpCost (H.directCount (minOpeningCost_pos hF hf) hfW hW C) H.root ≤
        40 * (2 : ℝ) ^ (2 * κ) * optCost F f (C : Set V) := by
  classical
  have hfMin_pos : 0 < minOpeningCost F hF f := minOpeningCost_pos hF hf
  have hroot : H.root ∈ H.pairs := H.root_mem_pairs hfMin_pos hfW
  have hf_nn : ∀ j ∈ F, 0 ≤ f j := fun j hj ↦ le_of_lt (hf j hj)
  constructor
  · let xVal := H.dpCost (H.directCount hfMin_pos hfW hW C)
    let posCh : FacilityPair V → Finset (FacilityPair V) :=
      fun u ↦ (H.children u).filter fun w ↦ 0 < xVal w
    have hspec := H.extractSolFast_spec hfMin_pos hfW hW hf C xVal posCh
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hroot
    set S := (H.extractSolFast xVal posCh H.root).1
    have hS_sub : S ⊆ H.pairs := H.subtree_root_eq_pairs ▸ hspec.1
    have hS_cov : ∀ c ∈ (C : Set V), ∃ u ∈ S, c ∈ H.area hfMin_pos hfW hW u := by
      intro c hc
      exact hspec.2.1 c (Finset.mem_coe.mp hc)
        (by rw [H.area_root_eq_univ hfMin_pos hfW hW]; trivial)
    obtain ⟨B, hBvalid, hBcost⟩ := H.restricted_to_ball_cover hfMin_pos hfW hW hf hS_sub hS_cov
    have hopt := optCost_le_of_isValidBallCover hf_nn hBvalid
    linarith [hspec.2.2.1]
  · obtain ⟨S, hSsub, hScov, hScost⟩ := H.lemma_areas_suffice hκ hf hfW hW (C : Set V)
    have hS_sub_root : S ⊆ H.subtree H.root := H.subtree_root_eq_pairs.symm ▸ hSsub
    have hcov_root : ∀ p ∈ C, p ∈ H.area hfMin_pos hfW hW H.root →
        ∃ u ∈ S, p ∈ H.area hfMin_pos hfW hW u :=
      fun p hp _ ↦ hScov p (Finset.mem_coe.mpr hp)
    have hle := H.dpCost_le_of_cover hfMin_pos hfW hW hf C hroot hS_sub_root hcov_root
    have hcost_eq : ∑ u ∈ S, H.nodeCost u = ∑ u ∈ S, (f u.fac + 7 * (5 : ℝ) ^ u.level) :=
      Finset.sum_congr rfl fun u _ ↦ H.nodeCost_eq u
    linarith

end PairHierarchy

end Papers.arxiv_1707_02577

end
