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

public import Papers.arxiv_1704_08705.UniversalBalancing
public import Papers.arxiv_1704_08705.TupleEnc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Self-Logarithmic-Depth Padded Balanced TSLPs in EC-Representation

Augments the minimal-DAG balanced TSLP `t.balancedTSLP` (Theorem 5.4) with `Θ(n / log n)` isolated
dummy constant gates inside a 1-dimensional FOM interpretation on `t.balancedTSLPTree`. The
resulting copy-free circuit `t.paddedBalancedTSLP c₀ hc0` preserves exact evaluation in every
`linearFuncAlgebra 𝒜`, retains size `O(n / log n)` and depth `O(log n)`, and additionally satisfies
the self-logarithmic depth bound `C.depth ≤ c_self · log₂ C.size + d_self` required for FO path
queries (`ecFollowTupleFOM`) and copy-gate elimination (Lemma 3.8) in Theorems 6.2 and 6.3.
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.WordMSO (wordLanguage)
open Cslib.Logic.FO.Ordered (lexEquiv lexRank lexRank_apply lexRank_lt)

section PaddedMinDag

/-! ### Normal-form hierarchical-definition size bounds (`n ≤ |P| ≤ 2n`) -/

theorem HierarchicalDef.patCodes_card_bounds {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}
    (P : HierarchicalDef T) (hNF : P.IsNormalForm) :
    n ≤ P.patCodes.card ∧ P.patCodes.card ≤ 2 * n := by
  classical
  rw [P.patCodes_card]
  let T1 := P.patterns.filter fun p => P.boundary p = {p.root}
  let T2 := P.patterns.filter fun p => P.boundary p = ∅
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    exact Finset.singleton_ne_empty p.root (h1.symm.trans h2)
  have hunion : T1 ∪ T2 = P.patterns := by
    ext p
    simp only [T1, T2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases hNF p hp with ⟨hbd, _⟩ | ⟨_, _, _, _, hbd⟩
      · exact Or.inl ⟨hp, hbd⟩
      · exact Or.inr ⟨hp, hbd⟩
  have hsum : P.patterns.card = T1.card + T2.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- Bijection `T1 ≃ Fin n` via `p ↦ p.root`
  have hT1_card : T1.card = n := by
    have hbij : T1.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun p _ => p.root) (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp1 p₂ hp2 hrt => ?_) (fun v _ => ?_)
      · have hp1' := Finset.mem_filter.mp hp1
        have hp2' := Finset.mem_filter.mp hp2
        have hm1 : p₁.root ∈ P.boundary p₁ := by rw [hp1'.2]; simp
        have hm2 : p₁.root ∈ P.boundary p₂ := by rw [hp2'.2, hrt]; simp
        exact P.boundary_unique hp1'.1 hp2'.1 hm1 hm2
      · let S := P.patterns.filter fun p => p.Covers T v
        have hSne : S.Nonempty := ⟨.subtree T.root, Finset.mem_filter.mpr
          ⟨P.root_mem, T.root_anc v⟩⟩
        obtain ⟨p, hpS, hpmin⟩ := S.exists_min_image (fun q => q.size T) hSne
        have hpP : p ∈ P.patterns := (Finset.mem_filter.mp hpS).1
        have hpcov : p.Covers T v := (Finset.mem_filter.mp hpS).2
        have hvbd : v ∈ P.boundary p := by
          rw [P.mem_boundary]
          refine ⟨hpcov, fun q hdir hqcov => ?_⟩
          have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hdir.1, hqcov⟩
          have hle := hpmin q hqS
          have hlt := Pattern.strictSubpat_card_lt (P.all_valid q hdir.1)
            (P.all_valid p hpP) hdir.2.2.1
          omega
        rcases hNF p hpP with ⟨hbd, _⟩ | ⟨_, _, _, _, hbd⟩
        · have hvrt : v = p.root := by
            rw [hbd, Finset.mem_singleton] at hvbd; exact hvbd
          exact ⟨p, Finset.mem_filter.mpr ⟨hpP, hbd⟩, hvrt.symm⟩
        · rw [hbd] at hvbd; exact absurd hvbd (Finset.notMem_empty v)
    simpa using hbij
  -- Every `p ∈ T2` has 2 distinct direct subpatterns, and `directSubpats` are pairwise disjoint
  -- subsets of `P.patterns` not containing `.subtree T.root`
  have hT2_bound : 2 * T2.card ≤ P.patterns.card := by
    have hdisj_sub : (T2 : Set (Pattern n)).PairwiseDisjoint fun p => P.directSubpats p := by
      intro p₁ _ p₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro q hq1 hq2
      have hd1 := P.mem_directSubpats.mp hq1
      have hd2 := P.mem_directSubpats.mp hq2
      have hqne : q ≠ .subtree T.root := fun h => by
        subst h
        exact hd1.2.2.1.2 (Pattern.subpat_antisymm (P.all_valid _ hd1.1) (P.all_valid _ hd1.2.1)
          hd1.2.2.1.1 (Pattern.subpat_subtree_root T _))
      obtain ⟨_, _, huniq⟩ := P.exists_unique_parent hd1.1 hqne
      exact hne ((huniq p₁ hd1).trans (huniq p₂ hd2).symm)
    have hsub_all : T2.biUnion (fun p => P.directSubpats p) ⊆ P.patterns := by
      intro q hq
      obtain ⟨p, _, hqp⟩ := Finset.mem_biUnion.mp hq
      exact (P.mem_directSubpats.mp hqp).1
    have hcard_each : ∀ p ∈ T2, (P.directSubpats p).card = 2 := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      rcases hNF p hp'.1 with ⟨hbd, _⟩ | ⟨p₁, p₂, hne, hdir, _⟩
      · exact absurd (hbd.symm.trans hp'.2) (Finset.singleton_ne_empty p.root)
      · rw [hdir, Finset.card_pair hne]
    calc 2 * T2.card = ∑ _p ∈ T2, 2 := by simp [mul_comm]
      _ = ∑ p ∈ T2, (P.directSubpats p).card :=
          Finset.sum_congr rfl fun p hp => (hcard_each p hp).symm
      _ = (T2.biUnion fun p => P.directSubpats p).card := (Finset.card_biUnion hdisj_sub).symm
      _ ≤ P.patterns.card := Finset.card_le_card hsub_all
  omega

/-! ### 1-dimensional active-node padding of `T.minDagPointed` -/

namespace KOrderedTree

variable {k m : ℕ} {A : Type*}

/-- Active vertices of `T : KOrderedTree k A m` for the padded minimal DAG: all minimal
representatives (`T.minRep v = v`) together with all `v` satisfying `2 ≤ m ∧ v * bitWidth m < m`. -/
noncomputable def paddedActive (T : KOrderedTree k A m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun v : Fin m =>
    T.minRep v = v ∨ (2 ≤ m ∧ v.val * bitWidth m < m)

theorem mem_paddedActive_iff (T : KOrderedTree k A m) (v : Fin m) :
    v ∈ T.paddedActive ↔ T.minRep v = v ∨ (2 ≤ m ∧ v.val * bitWidth m < m) := by
  classical
  unfold paddedActive
  simp

theorem minRep_mem_paddedActive (T : KOrderedTree k A m) (u : Fin T.minDagSize) :
    T.minDagNode u ∈ T.paddedActive :=
  (T.mem_paddedActive_iff _).mpr (Or.inl (T.minRep_minDagNode u))

theorem minDagSize_le_paddedActive_card (T : KOrderedTree k A m) :
    T.minDagSize ≤ T.paddedActive.card := by
  have hcard : T.minDagSize = (Finset.univ : Finset (Fin T.minDagSize)).card := by simp
  rw [hcard]
  refine Finset.card_le_card_of_injOn (fun u => T.minDagNode u)
    (fun u _ => T.minRep_mem_paddedActive u) (fun u₁ _ u₂ _ h => T.minDagNode.injective h)

theorem paddedActive_card_pos (T : KOrderedTree k A m) : 0 < T.paddedActive.card :=
  lt_of_lt_of_le T.minDagSize_pos T.minDagSize_le_paddedActive_card

theorem paddedActive_card_le (T : KOrderedTree k A m) : T.paddedActive.card ≤ m :=
  (Finset.card_le_univ T.paddedActive).trans (by simp)

private theorem padFilter_card (hm2 : 2 ≤ m) :
    (Finset.univ.filter fun v : Fin m => v.val * bitWidth m < m).card =
      (m - 1) / bitWidth m + 1 := by
  have hb := bitWidth_pos m
  have hle : (m - 1) / bitWidth m + 1 ≤ m := by
    have : (m - 1) / bitWidth m ≤ m - 1 := Nat.div_le_self _ _
    omega
  have hbij : (Finset.univ.filter fun v : Fin m => v.val * bitWidth m < m).card =
      (Finset.range ((m - 1) / bitWidth m + 1)).card := by
    refine Finset.card_bij (fun v _ => v.val) (fun v hv => ?_)
      (fun v₁ _ v₂ _ h => Fin.ext h) (fun j hj => ?_)
    · have hv' : v.val * bitWidth m < m := (Finset.mem_filter.mp hv).2
      have hdiv : v.val ≤ (m - 1) / bitWidth m := (Nat.le_div_iff_mul_le hb).mpr (by omega)
      exact Finset.mem_range.mpr (by omega)
    · have hj' : j < (m - 1) / bitWidth m + 1 := Finset.mem_range.mp hj
      have hj_le : j ≤ (m - 1) / bitWidth m := by omega
      have hmul : j * bitWidth m ≤ m - 1 := (Nat.le_div_iff_mul_le hb).mp hj_le
      have hj_le_mul : j ≤ j * bitWidth m := Nat.le_mul_of_pos_right j hb
      have hmul_lt : j * bitWidth m < m :=
        lt_of_le_of_lt hmul (Nat.sub_lt (by omega) Nat.zero_lt_one)
      refine ⟨⟨j, lt_of_le_of_lt hj_le_mul hmul_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmul_lt⟩, rfl⟩
  rw [hbij, Finset.card_range]

theorem paddedActive_card_ge_pad (T : KOrderedTree k A m) (hm2 : 2 ≤ m) :
    (m - 1) / bitWidth m + 1 ≤ T.paddedActive.card := by
  rw [← padFilter_card hm2]
  refine Finset.card_le_card fun v hv => ?_
  exact (T.mem_paddedActive_iff v).mpr (Or.inr ⟨hm2, (Finset.mem_filter.mp hv).2⟩)

theorem paddedActive_card_le_add_pad (T : KOrderedTree k A m) :
    T.paddedActive.card ≤ T.minDagSize + if 2 ≤ m then (m - 1) / bitWidth m + 1 else 0 := by
  classical
  have hsub : T.paddedActive ⊆
      (Finset.univ.filter fun v : Fin m => T.minRep v = v) ∪
      (Finset.univ.filter fun v : Fin m => 2 ≤ m ∧ v.val * bitWidth m < m) := by
    intro v hv
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases (T.mem_paddedActive_iff v).mp hv with h1 | h2
    · exact Or.inl ⟨Finset.mem_univ _, h1⟩
    · exact Or.inr ⟨Finset.mem_univ _, h2⟩
  have hmin : (Finset.univ.filter fun v : Fin m => T.minRep v = v).card = T.minDagSize := by
    refine (Finset.card_bij (fun v _ => T.minDagIdx v) (fun _ _ => Finset.mem_univ _)
      (fun v₁ hv1 v₂ hv2 h => ?_) (fun u _ => ?_)).trans (by simp)
    · have h1 := (Finset.mem_filter.mp hv1).2
      have h2 := (Finset.mem_filter.mp hv2).2
      have hn1 : T.minDagNode (T.minDagIdx v₁) = v₁ := (T.minDagNode_minDagIdx v₁).trans h1
      have hn2 : T.minDagNode (T.minDagIdx v₂) = v₂ := (T.minDagNode_minDagIdx v₂).trans h2
      rw [← hn1, ← hn2, h]
    · exact ⟨T.minDagNode u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.minRep_minDagNode u⟩,
        T.minDagIdx_minDagNode u⟩
  have hpad : (Finset.univ.filter fun v : Fin m => 2 ≤ m ∧ v.val * bitWidth m < m).card =
      if 2 ≤ m then (m - 1) / bitWidth m + 1 else 0 := by
    by_cases hm2 : 2 ≤ m
    · simp only [hm2, true_and, ↓reduceIte]; exact padFilter_card hm2
    · simp only [hm2, false_and, ↓reduceIte, Finset.filter_false, Finset.card_empty]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by rw [hmin, hpad]))

/-- Order-preserving enumeration of `T.paddedActive`. -/
noncomputable def paddedNode (T : KOrderedTree k A m) : Fin T.paddedActive.card ↪o Fin m :=
  T.paddedActive.orderEmbOfFin rfl

theorem paddedNode_mem (T : KOrderedTree k A m) (a : Fin T.paddedActive.card) :
    T.paddedNode a ∈ T.paddedActive :=
  Finset.orderEmbOfFin_mem T.paddedActive rfl a

theorem exists_paddedNode_eq (T : KOrderedTree k A m) {v : Fin m} (hv : v ∈ T.paddedActive) :
    ∃ a : Fin T.paddedActive.card, T.paddedNode a = v := by
  have hmem : v ∈ (T.paddedActive : Set (Fin m)) := Finset.mem_coe.mpr hv
  rw [← Finset.range_orderEmbOfFin T.paddedActive rfl] at hmem
  exact Set.mem_range.mp hmem

/-- Inverse index of an active vertex in `Fin T.paddedActive.card`. -/
noncomputable def paddedIdx (T : KOrderedTree k A m) {v : Fin m} (hv : v ∈ T.paddedActive) :
    Fin T.paddedActive.card :=
  Classical.choose (T.exists_paddedNode_eq hv)

theorem paddedNode_paddedIdx (T : KOrderedTree k A m) {v : Fin m} (hv : v ∈ T.paddedActive) :
    T.paddedNode (T.paddedIdx hv) = v :=
  Classical.choose_spec (T.exists_paddedNode_eq hv)

theorem paddedIdx_paddedNode (T : KOrderedTree k A m) (a : Fin T.paddedActive.card)
    (ha : T.paddedNode a ∈ T.paddedActive := T.paddedNode_mem a) :
    T.paddedIdx ha = a :=
  T.paddedNode.injective (T.paddedNode_paddedIdx ha)

/-- Canonical embedding of minimal-DAG gates into `Fin T.paddedActive.card`. -/
noncomputable def minDagToPadded (T : KOrderedTree k A m) (u : Fin T.minDagSize) :
    Fin T.paddedActive.card :=
  T.paddedIdx (T.minRep_mem_paddedActive u)

theorem paddedNode_minDagToPadded (T : KOrderedTree k A m) (u : Fin T.minDagSize) :
    T.paddedNode (T.minDagToPadded u) = T.minDagNode u :=
  T.paddedNode_paddedIdx (T.minRep_mem_paddedActive u)

theorem minDagToPadded_injective (T : KOrderedTree k A m) :
    Function.Injective T.minDagToPadded := by
  intro u₁ u₂ h
  have := congrArg T.paddedNode h
  rw [T.paddedNode_minDagToPadded, T.paddedNode_minDagToPadded] at this
  exact T.minDagNode.injective this

theorem minRep_paddedNode_minDagToPadded (T : KOrderedTree k A m) (u : Fin T.minDagSize) :
    T.minRep (T.paddedNode (T.minDagToPadded u)) = T.paddedNode (T.minDagToPadded u) := by
  rw [T.paddedNode_minDagToPadded]; exact T.minRep_minDagNode u

theorem minDagToPadded_of_minRep (T : KOrderedTree k A m) {a : Fin T.paddedActive.card}
    (h : T.minRep (T.paddedNode a) = T.paddedNode a) :
    T.minDagToPadded (T.minDagIdx (T.paddedNode a)) = a := by
  apply T.paddedNode.injective
  rw [T.paddedNode_minDagToPadded, T.minDagNode_minDagIdx, h]

/-- Padded minimal DAG of `T` adding isolated dummy leaf nodes labelled `dLab`. -/
noncomputable def paddedMinDag (T : KOrderedTree k A m) (dLab : A) :
    KOrderedGraph k A T.paddedActive.card where
  size_pos := T.paddedActive_card_pos
  succ a i := by
    classical
    exact if T.minRep (T.paddedNode a) = T.paddedNode a then
      (T.minDag.succ (T.minDagIdx (T.paddedNode a)) i).map T.minDagToPadded
    else none
  label a l :=
    if T.minRep (T.paddedNode a) = T.paddedNode a then T.label (T.paddedNode a) l
    else l = dLab

theorem paddedMinDag_succ_minRep (T : KOrderedTree k A m) (dLab : A) (u : Fin T.minDagSize)
    (i : Fin k) :
    (T.paddedMinDag dLab).succ (T.minDagToPadded u) i =
      (T.minDag.succ u i).map T.minDagToPadded := by
  classical
  unfold paddedMinDag
  dsimp only
  rw [T.paddedNode_minDagToPadded, T.minRep_minDagNode, T.minDagIdx_minDagNode]
  simp

theorem paddedMinDag_succ_dummy (T : KOrderedTree k A m) (dLab : A)
    {a : Fin T.paddedActive.card} (h : T.minRep (T.paddedNode a) ≠ T.paddedNode a) (i : Fin k) :
    (T.paddedMinDag dLab).succ a i = none := by
  classical
  unfold paddedMinDag; simp [h]

theorem paddedMinDag_label_minRep (T : KOrderedTree k A m) (dLab : A) (u : Fin T.minDagSize)
    (l : A) :
    (T.paddedMinDag dLab).label (T.minDagToPadded u) l ↔ T.minDag.label u l := by
  unfold paddedMinDag
  dsimp only
  rw [T.paddedNode_minDagToPadded, T.minRep_minDagNode, T.minDag_label]
  simp

theorem paddedMinDag_follow_minRep (T : KOrderedTree k A m) (dLab : A) (u : Fin T.minDagSize)
    (ρ : List (Fin k)) :
    (T.paddedMinDag dLab).follow (T.minDagToPadded u) ρ =
      (T.minDag.follow u ρ).map T.minDagToPadded := by
  induction ρ generalizing u with
  | nil => rfl
  | cons d rest ih =>
      simp only [KOrderedGraph.follow_cons, T.paddedMinDag_succ_minRep]
      cases h : T.minDag.succ u d with
      | none => rfl
      | some v => exact ih v

theorem paddedMinDag_follow_dummy (T : KOrderedTree k A m) (dLab : A)
    {a : Fin T.paddedActive.card} (h : T.minRep (T.paddedNode a) ≠ T.paddedNode a)
    {ρ : List (Fin k)} (hρ : ρ ≠ []) :
    (T.paddedMinDag dLab).follow a ρ = none := by
  cases ρ with
  | nil => exact absurd rfl hρ
  | cons d rest => simp [KOrderedGraph.follow_cons, T.paddedMinDag_succ_dummy dLab h d]

/-- Root-marked padded minimal DAG `(T.paddedMinDag dLab, root)`. -/
noncomputable def paddedMinDagPointed (T : KOrderedTree k A m) (dLab : A) :
    KOrderedGraph k (Option A) T.paddedActive.card :=
  (T.paddedMinDag dLab).withMarked (T.minDagToPadded (T.minDagIdx T.root))

/-! ### 1-dimensional FOM interpretation `T ↦ ec(T.paddedMinDagPointed dLab)` -/

section PaddedMinDagFOM

variable [Fintype A]

/-- FOM formula selecting `T.paddedActive` inside `T.toAncStructure`. -/
private noncomputable def isPaddedActiveFOM {α : Type} (u : α) :
    FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.or (isMinRepFOM u)
    (FOMFormula.and (FOMFormula.not FOMFormula.isSingleton)
      (FOMFormula.ex (FOMFormula.and
        ((liftEmpty (L := treeAncLanguage k A) isBitWidthFOM).relabel fun _ => none)
        (FOMFormula.ex (FOMFormula.mulEqFOM (some (some u)) (some none) none)))))

private theorem realize_isPaddedActiveFOM (T : KOrderedTree k A m) {α : Type} (u : α)
    (env : α → Fin m) :
    (isPaddedActiveFOM (k := k) (A := A) u).Realize (inst := T.toAncStructure) env ↔
      env u ∈ T.paddedActive := by
  let _ := T.toAncStructure
  rw [T.mem_paddedActive_iff]
  simp only [isPaddedActiveFOM, FOMFormula.realize_or, realize_isMinRepFOM, FOMFormula.realize_and,
    FOMFormula.realize_not, FOMFormula.realize_isSingleton T.size_pos, FOMFormula.realize_ex,
    FOMFormula.realize_relabel, realize_liftEmpty, FOMFormula.realize_mulEqFOM T.size_pos,
    Option.elim_some, Option.elim_none]
  refine or_congr_right ?_
  constructor
  · rintro ⟨hne1, b, hb, p, hmul⟩
    have hm2 : 2 ≤ m := by have := T.size_pos; omega
    have hbval : b.val = bitWidth m := (realize_isBitWidthFOM hm2 (fun _ => b)).mp hb
    exact ⟨hm2, by rw [← hbval, hmul]; exact p.isLt⟩
  · rintro ⟨hm2, hlt⟩
    have hb_lt : bitWidth m < m := bitWidth_lt hm2
    refine ⟨by omega, ⟨bitWidth m, hb_lt⟩,
      (realize_isBitWidthFOM hm2 (fun _ => (⟨bitWidth m, hb_lt⟩ : Fin m))).mpr rfl,
      ⟨(env u).val * bitWidth m, hlt⟩, rfl⟩

/-- FOM formula asserting `r.val = |{ z < x | z ∈ T.paddedActive }|`. -/
private noncomputable def paddedRankEqFOM {α : Type} (x r : α) :
    FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.countEq1 (FOMFormula.and (isPaddedActiveFOM none) (FOMFormula.lt none (some x))) r

private theorem realize_paddedRankEqFOM (T : KOrderedTree k A m) {α : Type} (x r : α)
    (env : α → Fin m) (i : Fin T.paddedActive.card) (hx : env x = T.paddedNode i) :
    (paddedRankEqFOM (k := k) (A := A) x r).Realize (inst := T.toAncStructure) env ↔
      (env r).val = i.val := by
  classical
  let _ := T.toAncStructure
  unfold paddedRankEqFOM
  rw [FOMFormula.realize_countEq1 T.size_pos]
  have hcard :
      (Finset.univ.filter fun z : Fin m =>
        (FOMFormula.and (isPaddedActiveFOM (k := k) (A := A) none)
          (FOMFormula.lt none (some x))).Realize (Option.elim · z env)).card = i.val := by
    refine (Finset.card_bij
      (fun z hz => (T.paddedIdx (by
        have h1 := ((FOMFormula.realize_and _ _ _).mp (Finset.mem_filter.mp hz).2).1
        exact (realize_isPaddedActiveFOM T none _).mp h1)).val)
      (fun z hz => by
        have hz' := (Finset.mem_filter.mp hz).2
        simp only [FOMFormula.realize_and, realize_isPaddedActiveFOM, FOMFormula.realize_lt,
          Option.elim_some, Option.elim_none, hx] at hz'
        have hlt : T.paddedIdx hz'.1 < i :=
          T.paddedNode.strictMono.lt_iff_lt.mp (by rw [T.paddedNode_paddedIdx]; exact hz'.2)
        exact Finset.mem_range.mpr hlt)
      (fun z₁ hz₁ z₂ hz₂ h => by
        have h1 : z₁ ∈ T.paddedActive :=
          (realize_isPaddedActiveFOM T none _).mp
            ((FOMFormula.realize_and _ _ _).mp (Finset.mem_filter.mp hz₁).2).1
        have h2 : z₂ ∈ T.paddedActive :=
          (realize_isPaddedActiveFOM T none _).mp
            ((FOMFormula.realize_and _ _ _).mp (Finset.mem_filter.mp hz₂).2).1
        have heq : T.paddedIdx h1 = T.paddedIdx h2 := Fin.ext h
        rw [← T.paddedNode_paddedIdx h1, ← T.paddedNode_paddedIdx h2, heq])
      (fun j hj => by
        have hj' := Finset.mem_range.mp hj
        refine ⟨T.paddedNode ⟨j, lt_trans hj' i.isLt⟩, ?_, by simp [T.paddedIdx_paddedNode]⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [FOMFormula.realize_and, realize_isPaddedActiveFOM, FOMFormula.realize_lt,
          Option.elim_some, Option.elim_none, hx, T.paddedNode_mem]
        exact ⟨trivial, T.paddedNode.strictMono hj'⟩)).trans (Finset.card_range i.val)
  rw [hcard, eq_comm]

/-- FOM formula asserting `mMax.val = T.paddedActive.card - 1`. -/
private noncomputable def isPaddedMaxFOM {α : Type} (mMax : α) :
    FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.ex (FOMFormula.and (isPaddedActiveFOM none)
    (FOMFormula.and
      (FOMFormula.all (FOMFormula.imp (isPaddedActiveFOM none) (FOMFormula.le none (some none))))
      (paddedRankEqFOM none (some mMax))))

private theorem realize_isPaddedMaxFOM (T : KOrderedTree k A m) {α : Type} (mMax : α)
    (env : α → Fin m) :
    (isPaddedMaxFOM (k := k) (A := A) mMax).Realize (inst := T.toAncStructure) env ↔
      (env mMax).val = T.paddedActive.card - 1 := by
  let _ := T.toAncStructure
  have hpos := T.paddedActive_card_pos
  let lastIdx : Fin T.paddedActive.card := ⟨T.paddedActive.card - 1, by omega⟩
  simp only [isPaddedMaxFOM, FOMFormula.realize_ex, FOMFormula.realize_and,
    realize_isPaddedActiveFOM, FOMFormula.realize_all, FOMFormula.realize_imp,
    FOMFormula.realize_le, Option.elim_some, Option.elim_none]
  constructor
  · rintro ⟨mx, hmx_act, hmx_max, hrk⟩
    have hidx_eq : T.paddedIdx hmx_act = lastIdx := by
      apply Fin.ext
      apply le_antisymm
      · change (T.paddedIdx hmx_act).val ≤ T.paddedActive.card - 1
        have hlt := (T.paddedIdx hmx_act).isLt; omega
      have hle := hmx_max (T.paddedNode lastIdx) (T.paddedNode_mem lastIdx)
      rw [← T.paddedNode_paddedIdx hmx_act] at hle
      exact T.paddedNode.strictMono.le_iff_le.mp hle
    have hmx_node : mx = T.paddedNode lastIdx := by
      rw [← hidx_eq, T.paddedNode_paddedIdx]
    exact (realize_paddedRankEqFOM T none (some mMax)
      (Option.elim · mx env) lastIdx hmx_node).mp hrk
  · intro hm
    refine ⟨T.paddedNode lastIdx, T.paddedNode_mem lastIdx, fun z hz => ?_, ?_⟩
    · rw [← T.paddedNode_paddedIdx hz]
      exact T.paddedNode.strictMono.monotone
        (by change (T.paddedIdx hz).val ≤ T.paddedActive.card - 1
            have hlt := (T.paddedIdx hz).isLt; omega)
    · exact (realize_paddedRankEqFOM T none (some mMax)
        (Option.elim · (T.paddedNode lastIdx) env) lastIdx rfl).mpr hm

/-- FOM formula defining the ternary EC relation of `T.paddedMinDag dLab` on active vertices. -/
private noncomputable def paddedMinDagECFOM {α : Type} (u cNode v : α) :
    FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.ex (FOMFormula.and (paddedRankEqFOM (some cNode) none)
    (FOMFormula.or
      (FOMFormula.and (FOMFormula.isZero none) (FOMFormula.eq (some u) (some v)))
      (FOMFormula.and (isMinRepFOM (some u))
        (FOMFormula.and (isMinRepFOM (some v))
          (FOMFormula.ex (FOMFormula.and (isPaddedMaxFOM none)
            (FOMFormula.ex (FOMFormula.ex (FOMFormula.and
              (FOMFormula.highestBitFOM (some (some (some none))) (some none))
              (FOMFormula.and
                (FOMFormula.highestBitFOM (some (some none)) none)
                (FOMFormula.and (FOMFormula.lt (some none) none)
                  (FOMFormula.ex (FOMFormula.and
                    (treeECFormula (some (some (some (some (some u)))))
                      (some (some (some (some none)))) none)
                    (subtreeIsoFOM none (some (some (some (some (some v)))))))))))))))))))

private theorem realize_paddedMinDagECFOM (T : KOrderedTree k A m) (dLab : A) {α : Type}
    (u cNode v : α) (env : α → Fin m) (ui ci vi : Fin T.paddedActive.card)
    (hu : env u = T.paddedNode ui) (hc : env cNode = T.paddedNode ci)
    (hv : env v = T.paddedNode vi) :
    (paddedMinDagECFOM (k := k) (A := A) u cNode v).Realize (inst := T.toAncStructure) env ↔
      ∃ ρ : List (Fin k), ρ.length ≤ ecMaxLen k T.paddedActive.card ∧
        addrCode k ρ = ci.val ∧ (T.paddedMinDag dLab).follow ui ρ = some vi := by
  let _ := T.toAncStructure
  have hn := T.size_pos
  have hb := bitWidth_pos k
  have hm_le : T.paddedActive.card ≤ m := T.paddedActive_card_le
  have hmax_le : ecMaxLen k T.paddedActive.card ≤ ecMaxLen k m := by
    rw [ecMaxLen_eq, ecMaxLen_eq]
    split_ifs with h1 h2
    · exact le_rfl
    · exact Nat.zero_le _
    · omega
    · exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.log_mono_right (by omega)) 1)
  simp only [paddedMinDagECFOM, FOMFormula.realize_ex, FOMFormula.realize_and,
    FOMFormula.realize_or, FOMFormula.realize_isZero, FOMFormula.realize_eq, realize_isMinRepFOM,
    realize_isPaddedMaxFOM, FOMFormula.realize_highestBitFOM hn, FOMFormula.realize_lt,
    realize_treeECFormula, realize_subtreeIsoFOM, Option.elim_some, Option.elim_none]
  constructor
  · rintro ⟨r, hrk, hcase⟩
    have hr_val : r.val = ci.val := (realize_paddedRankEqFOM T (some cNode) none _ ci hc).mp hrk
    rcases hcase with ⟨hr0, huv⟩ |
        ⟨hu_rep, hv_rep, mMax, hmMax, hr, hm, hhi_r, hhi_m, hlt_hm, w, ⟨ρ, _, hcode, hfol⟩, hiso⟩
    · have hci0 : ci.val = 0 := by omega
      have huivi : ui = vi := T.paddedNode.injective (hu.symm.trans (huv.trans hv))
      subst huivi
      exact ⟨[], Nat.zero_le _, hci0.symm, rfl⟩
    · have hρne : ρ ≠ [] := by
        intro hnil; rw [hnil, addrCode_nil] at hcode
        have : 0 < 2 ^ hr.val := Nat.pow_pos (by decide); omega
      have hhm_ge2 : 2 ≤ T.paddedActive.card := by
        by_contra hlt2
        have : mMax.val = 0 := by omega
        have : 0 < 2 ^ hm.val := Nat.pow_pos (by decide); omega
      have hhr_eq : hr.val = ρ.length * bitWidth k := by
        have h1 : 2 ^ hr.val ≤ addrCode k ρ ∧ addrCode k ρ < 2 ^ (hr.val + 1) := by
          rw [hcode]; exact hhi_r
        have hpos_ac : 0 < addrCode k ρ := addrCode_pos_of_ne_nil hρne
        have hlog := (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr h1
        rw [addrCode_log hρne] at hlog; exact hlog.symm
      have hhm_eq : hm.val = Nat.log 2 (T.paddedActive.card - 1) := by
        have h1 : 2 ^ hm.val ≤ T.paddedActive.card - 1 ∧
            T.paddedActive.card - 1 < 2 ^ (hm.val + 1) := by omega
        exact ((Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr h1).symm
      have hlen_m : ρ.length ≤ ecMaxLen k T.paddedActive.card := by
        rw [ecMaxLen_eq]; simp only [show ¬ T.paddedActive.card ≤ 1 by omega, ↓reduceIte]
        exact (Nat.le_div_iff_mul_le hb).mpr (by omega)
      have hui_eq : T.minDagToPadded (T.minDagIdx (T.paddedNode ui)) = ui :=
        T.minDagToPadded_of_minRep (hu ▸ hu_rep)
      have hvi_eq : T.minDagToPadded (T.minDagIdx (T.paddedNode vi)) = vi :=
        T.minDagToPadded_of_minRep (hv ▸ hv_rep)
      have hfol_md : T.minDag.follow (T.minDagIdx (T.paddedNode ui)) ρ =
          some (T.minDagIdx (T.paddedNode vi)) := by
        rw [T.minDag_follow_iff]
        exact ⟨w, hu ▸ hfol, T.minDagIdx_eq_iff.mpr (hv ▸ hiso)⟩
      have hfol_pad : (T.paddedMinDag dLab).follow ui ρ = some vi := by
        rw [← hui_eq, T.paddedMinDag_follow_minRep, hfol_md, Option.map_some, hvi_eq]
      exact ⟨ρ, hlen_m, hcode.trans hr_val, hfol_pad⟩
  · rintro ⟨ρ, hlen_m, hcode, hfol_pad⟩
    have hci_lt : ci.val < m := lt_of_lt_of_le ci.isLt hm_le
    refine ⟨⟨ci.val, hci_lt⟩,
      (realize_paddedRankEqFOM T (some cNode) none _ ci hc).mpr rfl, ?_⟩
    by_cases hρ : ρ = []
    · subst hρ; left
      simp only [addrCode_nil, KOrderedGraph.follow_nil, Option.some.injEq] at hcode hfol_pad
      exact ⟨hcode.symm, hu.trans ((congrArg T.paddedNode hfol_pad).trans hv.symm)⟩
    · right
      have hu_rep : T.minRep (T.paddedNode ui) = T.paddedNode ui := by
        by_contra hne
        rw [T.paddedMinDag_follow_dummy dLab hne hρ] at hfol_pad
        cases hfol_pad
      have hui_eq : T.minDagToPadded (T.minDagIdx (T.paddedNode ui)) = ui :=
        T.minDagToPadded_of_minRep hu_rep
      rw [← hui_eq, T.paddedMinDag_follow_minRep, Option.map_eq_some_iff] at hfol_pad
      obtain ⟨vi_md, hfol_md, hvi_md⟩ := hfol_pad
      have hv_rep : T.minRep (T.paddedNode vi) = T.paddedNode vi := by
        rw [← hvi_md]; exact T.minRep_paddedNode_minDagToPadded vi_md
      have hpos : 0 < ρ.length := List.length_pos_iff.mpr hρ
      have hm2 : 2 ≤ T.paddedActive.card := by
        by_contra hlt2
        rw [ecMaxLen_eq] at hlen_m
        simp only [show T.paddedActive.card ≤ 1 by omega, ↓reduceIte] at hlen_m
        omega
      have hlog_lt_m : Nat.log 2 (T.paddedActive.card - 1) < T.paddedActive.card := by
        have h1 : 2 ^ Nat.log 2 (T.paddedActive.card - 1) ≤ T.paddedActive.card - 1 :=
          Nat.pow_log_le_self 2 (by omega)
        have h2 : Nat.log 2 (T.paddedActive.card - 1) <
            2 ^ Nat.log 2 (T.paddedActive.card - 1) := Nat.lt_two_pow_self
        omega
      have hlog_lt_n : Nat.log 2 (T.paddedActive.card - 1) < m := lt_of_lt_of_le hlog_lt_m hm_le
      have hlen_m_orig : ρ.length ≤ ecMaxLen k T.paddedActive.card := hlen_m
      rw [ecMaxLen_eq] at hlen_m
      simp only [show ¬ T.paddedActive.card ≤ 1 by omega, ↓reduceIte] at hlen_m
      have hmul_le : ρ.length * bitWidth k ≤ Nat.log 2 (T.paddedActive.card - 1) - 1 :=
        (Nat.le_div_iff_mul_le hb).mp hlen_m
      have hlog_pos : 1 ≤ Nat.log 2 (T.paddedActive.card - 1) := by
        have : 1 ≤ ρ.length * bitWidth k := Nat.mul_pos hpos hb; omega
      have hhr_lt_n : ρ.length * bitWidth k < m := by omega
      rw [T.minDag_follow_iff] at hfol_md
      obtain ⟨w, hw, hw_idx⟩ := hfol_md
      have hiso : T.SubtreeIso w (T.paddedNode vi) := by
        rw [← hvi_md, T.paddedNode_minDagToPadded, ← T.minDagIdx_eq_iff, hw_idx,
          T.minDagIdx_minDagNode]
      have hbounds := addrCode_bounds hρ
      refine ⟨hu.symm ▸ hu_rep, hv.symm ▸ hv_rep, ⟨T.paddedActive.card - 1, by omega⟩, rfl,
        ⟨ρ.length * bitWidth k, hhr_lt_n⟩, ⟨Nat.log 2 (T.paddedActive.card - 1), hlog_lt_n⟩,
        ⟨by dsimp; rw [← hcode]; exact hbounds.1, by dsimp; rw [← hcode]; exact hbounds.2⟩,
        ⟨Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by decide) (T.paddedActive.card - 1)⟩,
        by change ρ.length * bitWidth k < Nat.log 2 (T.paddedActive.card - 1); omega, w,
        ⟨ρ, hlen_m_orig.trans hmax_le, hcode, hu.symm ▸ hw⟩, hv.symm ▸ hiso⟩

end PaddedMinDagFOM

/-- 1-dimensional FOM interpretation mapping a tree `T` in ancestor representation to its padded
minimal DAG `T.paddedMinDagPointed dLab` in EC-representation. -/
noncomputable def paddedMinDagPointedInterp (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A]
    (dLab : A) : FOMInterp (treeAncLanguage k A) (ecLanguage k (Option A)) 1 where
  domain := isPaddedActiveFOM 0
  rel {r} R := match r, R with
    | _, .edge i =>
        FOMFormula.and (isMinRepFOM (0, 0))
          (FOMFormula.and (isMinRepFOM (1, 0))
            (FOMFormula.ex (FOMFormula.and
              (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i)
                (fun j : Fin 2 => if j.val = 0 then some (0, 0) else none))
              (subtreeIsoFOM none (some (1, 0))))))
    | _, .label none =>
        FOMFormula.and (isMinRepFOM (0, 0))
          (FOMFormula.ex (FOMFormula.and
            (FOMFormula.all (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
              (fun j : Fin 2 => if j.val = 0 then some none else none)))
            (subtreeIsoFOM none (some (0, 0)))))
    | _, .label (some a) =>
        FOMFormula.or
          (FOMFormula.and (isMinRepFOM (0, 0))
            (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.label a) fun _ => (0, 0)))
          (FOMFormula.and (FOMFormula.not (isMinRepFOM (0, 0))) (if a = dLab then .top else .bot))
    | _, .ec => paddedMinDagECFOM (0, 0) (1, 0) (2, 0)

section PaddedMinDagFOM

variable [Fintype A]

theorem paddedMinDagPointedInterp_map [DecidableEq A] (T : KOrderedTree k A m) (dLab : A) :
    ∃ hpos : 0 < (paddedMinDagPointedInterp k A dLab).card T.toAncOrderedStruct,
      (paddedMinDagPointedInterp k A dLab).mapOfPos T.toAncOrderedStruct hpos =
        (T.paddedMinDagPointed dLab).toECOrderedStruct := by
  let _ := T.toAncStructure
  have hunrank : ∃ h : (paddedMinDagPointedInterp k A dLab).card T.toAncOrderedStruct =
        T.paddedActive.card,
      ∀ i, (paddedMinDagPointedInterp k A dLab).unrank T.toAncOrderedStruct i =
        fun _ => T.paddedNode (Fin.cast h i) := by
    refine FOMInterp.unrank_eq_of_strictMono (M := T.toAncOrderedStruct)
      (fun u' _ => T.paddedNode u') ?_ ?_ ?_
    · intro u'
      change (isPaddedActiveFOM (k := k) (A := A) (0 : Fin 1)).Realize fun _ => T.paddedNode u'
      rw [realize_isPaddedActiveFOM]; exact T.paddedNode_mem u'
    · intro y hy
      have hy' : y 0 ∈ T.paddedActive :=
        (realize_isPaddedActiveFOM T (0 : Fin 1) (y : Fin 1 → Fin m)).mp hy
      refine ⟨T.paddedIdx hy', funext fun j => ?_⟩
      exact (T.paddedNode_paddedIdx hy').trans (congrArg y (Subsingleton.elim 0 j))
    · intro u' v' hlt
      have hlr : ∀ a : Fin m, lexRank (fun _ : Fin 1 => a) = a.val := fun a => by
        simp [lexRank_apply]
      change lexRank (fun _ : Fin 1 => T.paddedNode u') <
        lexRank (fun _ : Fin 1 => T.paddedNode v')
      rw [hlr, hlr]; exact Fin.lt_def.mp (T.paddedNode.strictMono hlt)
  obtain ⟨hc, hu⟩ := hunrank
  refine ⟨hc.symm ▸ T.paddedActive_card_pos, OrderedStruct.ext hc fun {r} R x => ?_⟩
  let env : Fin r × Fin 1 → Fin m :=
    fun p => (paddedMinDagPointedInterp k A dLab).unrank T.toAncOrderedStruct (x p.1) p.2
  have hux : ∀ j : Fin r, env (j, 0) = T.paddedNode (Fin.cast hc (x j)) := fun j =>
    congrFun (hu (x j)) 0
  cases R with
  | edge i =>
      change (isMinRepFOM (k := k) (A := A) (0, 0) |>.and
        ((isMinRepFOM (k := k) (A := A) (1, 0)).and
          (FOMFormula.ex (FOMFormula.and
            (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i)
              (fun j : Fin 2 => if j.val = 0 then some (0, 0) else none))
            (subtreeIsoFOM none (some (1, 0))))))).Realize env ↔
        (T.paddedMinDag dLab).succ (Fin.cast hc (x 0)) i = some (Fin.cast hc (x 1))
      simp only [FOMFormula.realize_and, realize_isMinRepFOM, hux 0, hux 1]
      constructor
      · rintro ⟨h0, h1, hedge⟩
        have h0eq := T.minDagToPadded_of_minRep h0
        have h1eq := T.minDagToPadded_of_minRep h1
        rw [← h0eq, T.paddedMinDag_succ_minRep, Option.map_eq_some_iff]
        rw [FOMFormula.realize_ex] at hedge
        obtain ⟨c, hc_e, hc_iso⟩ := hedge
        have hc_iso' : T.SubtreeIso c (T.paddedNode (Fin.cast hc (x 1))) := by
          have h1 := (realize_subtreeIsoFOM T none (some (1, 0)) (Option.elim · c env)).mp hc_iso
          simpa only [Option.elim_some, Option.elim_none, hux 1] using h1
        have hsucc_t : T.succ (T.paddedNode (Fin.cast hc (x 0))) i = some c := by
          have h1 := (FOMFormula.realize_inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i)
            _ _).mp hc_e
          change T.succ (env (0, 0)) i = some c at h1
          rwa [hux 0] at h1
        refine ⟨T.minDagIdx (T.paddedNode (Fin.cast hc (x 1))), ?_, h1eq⟩
        rw [T.minDag_succ, T.minDagNode_minDagIdx, h0, hsucc_t, Option.map_some, Option.some.injEq,
          T.minDagIdx_eq_iff]
        exact hc_iso'
      · intro hs
        have h0 : T.minRep (T.paddedNode (Fin.cast hc (x 0))) =
            T.paddedNode (Fin.cast hc (x 0)) := by
          by_contra hne
          rw [T.paddedMinDag_succ_dummy dLab hne i] at hs; cases hs
        have h0eq := T.minDagToPadded_of_minRep h0
        rw [← h0eq, T.paddedMinDag_succ_minRep, Option.map_eq_some_iff] at hs
        obtain ⟨u1, hu1, h1eq⟩ := hs
        have h1 : T.minRep (T.paddedNode (Fin.cast hc (x 1))) =
            T.paddedNode (Fin.cast hc (x 1)) := by
          rw [← h1eq]; exact T.minRep_paddedNode_minDagToPadded u1
        refine ⟨h0, h1, ?_⟩
        rw [T.minDag_succ, T.minDagNode_minDagIdx, h0, Option.map_eq_some_iff] at hu1
        obtain ⟨c, hc_s, hc_idx⟩ := hu1
        rw [FOMFormula.realize_ex]
        refine ⟨c, ?_⟩
        simp only [FOMFormula.realize_and, realize_subtreeIsoFOM, Option.elim_some,
          Option.elim_none, hux 1]
        refine ⟨(FOMFormula.realize_inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i)
          _ _).mpr (by change T.succ (env (0, 0)) i = some c; rwa [hux 0]), ?_⟩
        rw [← h1eq, T.paddedNode_minDagToPadded, ← T.minDagIdx_eq_iff, hc_idx,
          T.minDagIdx_minDagNode]
  | label a =>
      cases a with
      | none =>
          change (FOMFormula.and (isMinRepFOM (k := k) (A := A) (0, 0))
            (FOMFormula.ex (FOMFormula.and
              (FOMFormula.all (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
                (fun j : Fin 2 => if j.val = 0 then some none else none)))
              (subtreeIsoFOM none (some (0, 0)))))).Realize env ↔
            Fin.cast hc (x 0) = T.minDagToPadded (T.minDagIdx T.root)
          simp only [FOMFormula.realize_and, realize_isMinRepFOM, hux 0]
          have hrel : (FOMFormula.ex (FOMFormula.and
              (FOMFormula.all (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
                (fun j : Fin 2 => if j.val = 0 then some none else none)))
              (subtreeIsoFOM none (some (0, 0))))).Realize env ↔
              T.SubtreeIso T.root (T.paddedNode (Fin.cast hc (x 0))) := by
            simp only [FOMFormula.realize_ex, FOMFormula.realize_and, FOMFormula.realize_all,
              realize_subtreeIsoFOM, Option.elim_some, Option.elim_none, hux 0]
            constructor
            · rintro ⟨rt, hrt, hiso⟩
              have hrt_eq : rt = T.root := T.anc_antisymm
                ((FOMFormula.realize_inputRel (L := treeAncLanguage k A) TreeAncRel.anc _ _).mp
                  (hrt T.root)) (T.root_anc rt)
              rwa [← hrt_eq]
            · intro hiso
              exact ⟨T.root, fun z =>
                (FOMFormula.realize_inputRel (L := treeAncLanguage k A) TreeAncRel.anc _ _).mpr
                  (T.root_anc z), hiso⟩
          rw [hrel]
          constructor
          · rintro ⟨hrep, hiso⟩
            have h0eq := T.minDagToPadded_of_minRep hrep
            rw [← h0eq]
            congr 1; exact (T.minDagIdx_eq_iff.mpr hiso).symm
          · intro heq
            rw [heq, T.paddedNode_minDagToPadded]
            exact ⟨T.minRep_minDagNode _, T.minDagIdx_eq_iff.mp (T.minDagIdx_minDagNode _).symm⟩
      | some a =>
          change (FOMFormula.or
            (FOMFormula.and (isMinRepFOM (k := k) (A := A) (0, 0))
              (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.label a) fun _ => (0, 0)))
            (FOMFormula.and (FOMFormula.not (isMinRepFOM (k := k) (A := A) (0, 0)))
              (if a = dLab then .top else .bot))).Realize env ↔
            (if T.minRep (T.paddedNode (Fin.cast hc (x 0))) = T.paddedNode (Fin.cast hc (x 0))
             then T.label (T.paddedNode (Fin.cast hc (x 0))) a else a = dLab)
          simp only [FOMFormula.realize_or, FOMFormula.realize_and, FOMFormula.realize_not,
            realize_isMinRepFOM, hux 0]
          have hlab : (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.label a)
              fun _ => (0, 0)).Realize env ↔ T.label (T.paddedNode (Fin.cast hc (x 0))) a := by
            refine (FOMFormula.realize_inputRel (L := treeAncLanguage k A)
              (TreeAncRel.label a) _ _).trans ?_
            change T.label (env (0, 0)) a ↔ _; rw [hux 0]
          rw [hlab]
          by_cases hrep : T.minRep (T.paddedNode (Fin.cast hc (x 0))) =
              T.paddedNode (Fin.cast hc (x 0))
          · simp [hrep]
          · by_cases ha : a = dLab <;> simp [hrep, ha]
  | ec =>
      have hfol_eq : ∀ u ρ, (T.paddedMinDagPointed dLab).follow u ρ =
          (T.paddedMinDag dLab).follow u ρ := by
        intro u ρ
        induction ρ generalizing u with
        | nil => rfl
        | cons d r ih =>
            simp only [KOrderedGraph.follow_cons]
            have hsucc : (T.paddedMinDagPointed dLab).succ u d = (T.paddedMinDag dLab).succ u d :=
              rfl
            rw [hsucc]
            cases (T.paddedMinDag dLab).succ u d with
            | none => rfl
            | some v => exact ih v
      change (paddedMinDagECFOM (k := k) (A := A) (0, 0) (1, 0) (2, 0)).Realize env ↔
        ∃ ρ, ρ.length ≤ ecMaxLen k T.paddedActive.card ∧
          addrCode k ρ = (Fin.cast hc (x 1)).val ∧
          (T.paddedMinDagPointed dLab).follow (Fin.cast hc (x 0)) ρ = some (Fin.cast hc (x 2))
      simp_rw [hfol_eq]
      exact realize_paddedMinDagECFOM T dLab (0, 0) (1, 0) (2, 0) env
        (Fin.cast hc (x 0)) (Fin.cast hc (x 1)) (Fin.cast hc (x 2)) (hux 0) (hux 1) (hux 2)

end PaddedMinDagFOM

end KOrderedTree

end PaddedMinDag

/-! ### Self-logarithmic-depth padded balanced TSLP for any term `t : Term σ` -/

section PaddedBalancedTSLP

variable {σ : RankedAlphabet}

private theorem log2_le_bitWidth_aux {n : ℕ} (hn : 2 ≤ n) : Nat.log 2 n ≤ bitWidth n := by
  have h1 : ¬ n ≤ 1 := by omega
  simp only [bitWidth_eq, h1, ↓reduceIte]
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  by_cases heq : 2 ^ Nat.log 2 n = n
  · have hlog_pos : 1 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using hn)
    have hpred : 2 ^ (Nat.log 2 n - 1) ≤ n - 1 := by
      have hmul : 2 ^ (Nat.log 2 n - 1) * 2 = 2 ^ Nat.log 2 n := by
        rw [← pow_succ, Nat.sub_add_cancel hlog_pos]
      have hpos : 1 ≤ 2 ^ (Nat.log 2 n - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    have hle : Nat.log 2 n - 1 ≤ Nat.log 2 (n - 1) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hpred
    omega
  · have hlt : 2 ^ Nat.log 2 n ≤ n - 1 := by omega
    have hle : Nat.log 2 n ≤ Nat.log 2 (n - 1) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hlt
    omega

private theorem add_three_le_two_pow_half : ∀ k : ℕ, 8 ≤ k → k + 3 ≤ 2 ^ (k / 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hk
      by_cases h10 : k < 10
      · interval_cases k <;> decide
      · have hk2 : 8 ≤ k - 2 := by omega
        have hprev := ih (k - 2) (by omega) hk2
        have hdiv : k / 2 = (k - 2) / 2 + 1 := by omega
        rw [hdiv, pow_succ]
        omega

/-- Extract structural edge, label, and output correspondence from
`C.toECOrderedStruct = T'.minDagPointed.toECOrderedStruct`. -/
private theorem circuit_ec_eq_minDagPointed {S : Type*} [Fintype S] [DecidableEq S]
    {σ' : SortedSignature S} {mT : ℕ} (C : SortedCircuit σ')
    (T' : KOrderedTree (max 1 σ'.maxRank) (CircuitLabel σ') mT)
    (hEC : C.toECOrderedStruct = T'.minDagPointed.toECOrderedStruct) :
    ∃ hsz : C.size = T'.minDagSize,
      (∀ u i v, C.graph.succ u i = some v ↔
        T'.minDag.succ (Fin.cast hsz u) i = some (Fin.cast hsz v)) ∧
      (∀ u l, C.graph.label u l ↔ T'.minDag.label (Fin.cast hsz u) l) ∧
      Fin.cast hsz C.out = T'.minDagIdx T'.root := by
  rw [T'.minDagPointed_eq] at hEC
  have hsz : C.size = T'.minDagSize := congrArg OrderedStruct.size hEC
  have hrel : ∀ {r} (R : (ecLanguage (max 1 σ'.maxRank) (Option (CircuitLabel σ'))).Relations r)
      (x : Fin r → Fin C.size),
      @RelMap (ecLanguage _ _) _ C.toECOrderedStruct.input r R x ↔
      @RelMap (ecLanguage _ _) _
        (T'.minDag.withMarked (T'.minDagIdx T'.root)).toECOrderedStruct.input
        r R (Fin.cast hsz ∘ x) := by
    have hgen : ∀ {M₁ M₂ :
          OrderedStruct (ecLanguage (max 1 σ'.maxRank) (Option (CircuitLabel σ')))}
        (h : M₁ = M₂) {r} (R : (ecLanguage _ _).Relations r) (x : Fin r → Fin M₁.size),
        @RelMap (ecLanguage _ _) _ M₁.input r R x ↔
        @RelMap (ecLanguage _ _) _ M₂.input r R (Fin.cast (congrArg OrderedStruct.size h) ∘ x) := by
      rintro _ _ rfl _ _ _; exact Iff.rfl
    exact fun {r} R x => hgen hEC R x
  refine ⟨hsz, fun u i v => ?_, fun u l => ?_, ?_⟩
  · exact hrel (ECRel.edge i) ![u, v]
  · exact hrel (ECRel.label (some l)) ![u]
  · exact (hrel (ECRel.label none) ![C.out]).mp rfl

/-- Padded balanced TSLP circuit over `ℱ(𝒜)` obtained from `t.balancedTSLP` by adjoining
`Θ(n / log n)` isolated dummy constant gates labelled `.op (.termOp c₀)`. -/
noncomputable def Term.paddedBalancedTSLP (t : Term σ) (c₀ : σ.Sym) (hc0 : σ.rank c₀ = 0) :
    SortedCircuit (tslpSignature σ) :=
  let T' := t.balancedTSLPTree
  let C := t.balancedTSLP.circuit
  let dOp : (tslpSignature σ).Op := TslpOp.termOp c₀
  let hcor := circuit_ec_eq_minDagPointed C T' t.balancedTSLP_toECOrderedStruct
  let hsz : C.size = T'.minDagSize := Classical.choose hcor
  let hspec := Classical.choose_spec hcor
  have hsucc : ∀ u i v, C.graph.succ u i = some v ↔
      T'.minDag.succ (Fin.cast hsz u) i = some (Fin.cast hsz v) := hspec.1
  have hlab : ∀ u l, C.graph.label u l ↔ T'.minDag.label (Fin.cast hsz u) l := hspec.2.1
  have hacyc : (T'.paddedMinDag (.op dOp)).IsAcyclic := by
    intro a htr
    have hlift : ∀ x y, Relation.TransGen (T'.paddedMinDag (.op dOp)).Edge x y →
        T'.minRep (T'.paddedNode x) = T'.paddedNode x ∧
        T'.minRep (T'.paddedNode y) = T'.paddedNode y ∧
        Relation.TransGen C.graph.Edge
          (Fin.cast hsz.symm (T'.minDagIdx (T'.paddedNode x)))
          (Fin.cast hsz.symm (T'.minDagIdx (T'.paddedNode y))) := by
      intro x y h
      induction h with
      | @single y e =>
          obtain ⟨i, hi⟩ := e
          have hx : T'.minRep (T'.paddedNode x) = T'.paddedNode x := by
            by_contra hne; rw [T'.paddedMinDag_succ_dummy _ hne i] at hi; cases hi
          have hxeq := T'.minDagToPadded_of_minRep hx
          rw [← hxeq, T'.paddedMinDag_succ_minRep, Option.map_eq_some_iff] at hi
          obtain ⟨u, hu, huy⟩ := hi
          have hy : T'.minRep (T'.paddedNode y) = T'.paddedNode y := by
            rw [← huy]; exact T'.minRep_paddedNode_minDagToPadded u
          have hu_eq : T'.minDagIdx (T'.paddedNode y) = u := by
            rw [← huy, T'.paddedNode_minDagToPadded, T'.minDagIdx_minDagNode]
          refine ⟨hx, hy, Relation.TransGen.single ⟨i, (hsucc _ i _).mpr ?_⟩⟩
          simpa only [Fin.cast_cast, Fin.cast_eq_self, hu_eq] using hu
      | @tail z w _ e ih =>
          obtain ⟨i, hi⟩ := e
          obtain ⟨hx, hz, htr1⟩ := ih
          have hzeq := T'.minDagToPadded_of_minRep hz
          rw [← hzeq, T'.paddedMinDag_succ_minRep, Option.map_eq_some_iff] at hi
          obtain ⟨u, hu, huw⟩ := hi
          have hw : T'.minRep (T'.paddedNode w) = T'.paddedNode w := by
            rw [← huw]; exact T'.minRep_paddedNode_minDagToPadded u
          have hu_eq : T'.minDagIdx (T'.paddedNode w) = u := by
            rw [← huw, T'.paddedNode_minDagToPadded, T'.minDagIdx_minDagNode]
          refine ⟨hx, hw, Relation.TransGen.tail htr1 ⟨i, (hsucc _ i _).mpr ?_⟩⟩
          simpa only [Fin.cast_cast, Fin.cast_eq_self, hu_eq] using hu
    exact C.acyclic _ (hlift a a htr).2.2
  { size := T'.paddedActive.card
    graph := T'.paddedMinDag (.op dOp)
    acyclic := hacyc
    gateSort a :=
      if T'.minRep (T'.paddedNode a) = T'.paddedNode a then
        C.gateSort (Fin.cast hsz.symm (T'.minDagIdx (T'.paddedNode a)))
      else .term
    gateLabel a :=
      if T'.minRep (T'.paddedNode a) = T'.paddedNode a then
        C.gateLabel (Fin.cast hsz.symm (T'.minDagIdx (T'.paddedNode a)))
      else .op dOp
    label_iff a l := by
      by_cases hrep : T'.minRep (T'.paddedNode a) = T'.paddedNode a
      · have haeq := T'.minDagToPadded_of_minRep hrep
        simp only [hrep, ↓reduceIte]
        rw [← haeq, T'.paddedMinDag_label_minRep]
        have hl := hlab (Fin.cast hsz.symm (T'.minDagIdx (T'.paddedNode a))) l
        simp only [Fin.cast_cast, Fin.cast_eq_self] at hl
        rw [← hl, C.label_iff, haeq]
      · have hrep' : T'.paddedNode a ≠ T'.minRep (T'.paddedNode a) := Ne.symm hrep
        simp only [KOrderedTree.paddedMinDag, hrep, hrep', ↓reduceIte, eq_comm]
    wellTyped a := by
      by_cases hrep : T'.minRep (T'.paddedNode a) = T'.paddedNode a
      · simp only [hrep, ↓reduceIte]
        set u := Fin.cast hsz.symm (T'.minDagIdx (T'.paddedNode a))
        have hwt := C.wellTyped u
        have hcf := t.balancedTSLP.copyFree u
        cases hl : C.gateLabel u with
        | copy => exact absurd hl hcf
        | op f =>
            rw [hl] at hwt
            refine ⟨hwt.1, fun i => ?_⟩
            have hi := hwt.2 i
            have haeq := T'.minDagToPadded_of_minRep hrep
            split_ifs at hi ⊢ with hlt
            · obtain ⟨w, hsw, hws⟩ := hi
              refine ⟨T'.minDagToPadded (Fin.cast hsz w), ?_, ?_⟩
              · rw [← haeq, T'.paddedMinDag_succ_minRep, Option.map_eq_some_iff]
                refine ⟨Fin.cast hsz w, ?_, rfl⟩
                have h1 := (hsucc u i w).mp hsw
                simpa only [u, Fin.cast_cast, Fin.cast_eq_self] using h1
              · simp only [T'.paddedNode_minDagToPadded, T'.minRep_minDagNode, ↓reduceIte,
                  T'.minDagIdx_minDagNode, Fin.cast_cast, Fin.cast_eq_self, hws]
            · rw [← haeq, T'.paddedMinDag_succ_minRep, Option.map_eq_none_iff]
              cases hms : T'.minDag.succ (T'.minDagIdx (T'.paddedNode a)) i with
              | none => rfl
              | some w =>
                  have h1 := (hsucc u i (Fin.cast hsz.symm w)).mpr
                    (by simpa only [u, Fin.cast_cast, Fin.cast_eq_self] using hms)
                  rw [hi] at h1; cases h1
      · simp only [hrep, ↓reduceIte]
        have hout_d : (tslpSignature σ).outSort dOp = .term := rfl
        have har_d : (tslpSignature σ).arity dOp = 0 := hc0
        refine ⟨hout_d.symm, fun i => ?_⟩
        simp only [har_d, Nat.not_lt_zero, ↓reduceDIte]
        exact T'.paddedMinDag_succ_dummy (.op dOp) hrep i
    out := T'.minDagToPadded (T'.minDagIdx T'.root) }

theorem Term.paddedBalancedTSLP_toECOrderedStruct (t : Term σ) (c₀ : σ.Sym) (hc0 : σ.rank c₀ = 0) :
    (t.paddedBalancedTSLP c₀ hc0).toECOrderedStruct =
      (t.balancedTSLPTree.paddedMinDagPointed (.op (.termOp c₀))).toECOrderedStruct := by
  rw [SortedCircuit.toECOrderedStruct_eq]
  unfold Term.paddedBalancedTSLP KOrderedTree.paddedMinDagPointed
  rfl

theorem Term.paddedBalancedTSLP_copyFree (t : Term σ) (c₀ : σ.Sym) (hc0 : σ.rank c₀ = 0) :
    (t.paddedBalancedTSLP c₀ hc0).CopyFree := by
  intro a
  unfold Term.paddedBalancedTSLP
  dsimp only
  split_ifs
  · exact t.balancedTSLP.copyFree _
  · simp

theorem Term.paddedBalancedTSLP_out_sort (t : Term σ) (c₀ : σ.Sym) (hc0 : σ.rank c₀ = 0) :
    (t.paddedBalancedTSLP c₀ hc0).gateSort (t.paddedBalancedTSLP c₀ hc0).out = .term := by
  unfold Term.paddedBalancedTSLP
  dsimp only
  simp only [KOrderedTree.paddedNode_minDagToPadded, KOrderedTree.minRep_minDagNode, ↓reduceIte,
    KOrderedTree.minDagIdx_minDagNode]
  have hout := (Classical.choose_spec
    (circuit_ec_eq_minDagPointed t.balancedTSLP.circuit t.balancedTSLPTree
      t.balancedTSLP_toECOrderedStruct)).2.2
  rw [← hout, Fin.cast_cast, Fin.cast_eq_self]
  exact t.balancedTSLP.out_sort

theorem Term.paddedBalancedTSLP_eval (𝒜 : Algebra σ) (t : Term σ) (c₀ : σ.Sym)
    (hc0 : σ.rank c₀ = 0) :
    (SortedCircuit.castSort (linearFuncAlgebra 𝒜) (t.paddedBalancedTSLP_out_sort c₀ hc0)
      ((t.paddedBalancedTSLP c₀ hc0).eval (linearFuncAlgebra 𝒜)) : 𝒜.Carrier) = t.eval 𝒜 := by
  let T' := t.balancedTSLPTree
  let C := t.balancedTSLP.circuit
  let Cp := t.paddedBalancedTSLP c₀ hc0
  let hcor := circuit_ec_eq_minDagPointed C T' t.balancedTSLP_toECOrderedStruct
  let hsz : C.size = T'.minDagSize := Classical.choose hcor
  have hspec := Classical.choose_spec hcor
  have hsucc := hspec.1
  have hout := hspec.2.2
  have hsort_eq : ∀ u : Fin C.size,
      Cp.gateSort (T'.minDagToPadded (Fin.cast hsz u)) = C.gateSort u := fun u => by
    change (if T'.minRep (T'.paddedNode (T'.minDagToPadded (Fin.cast hsz u))) =
        T'.paddedNode (T'.minDagToPadded (Fin.cast hsz u)) then
      C.gateSort (Fin.cast hsz.symm
        (T'.minDagIdx (T'.paddedNode (T'.minDagToPadded (Fin.cast hsz u)))))
      else .term) = C.gateSort u
    rw [T'.paddedNode_minDagToPadded, T'.minRep_minDagNode, T'.minDagIdx_minDagNode]
    simp only [↓reduceIte, Fin.cast_cast, Fin.cast_eq_self]
  have hlab_eq : ∀ u : Fin C.size,
      Cp.gateLabel (T'.minDagToPadded (Fin.cast hsz u)) = C.gateLabel u := fun u => by
    change (if T'.minRep (T'.paddedNode (T'.minDagToPadded (Fin.cast hsz u))) =
        T'.paddedNode (T'.minDagToPadded (Fin.cast hsz u)) then
      C.gateLabel (Fin.cast hsz.symm
        (T'.minDagIdx (T'.paddedNode (T'.minDagToPadded (Fin.cast hsz u)))))
      else .op (TslpOp.termOp c₀ : (tslpSignature σ).Op)) = C.gateLabel u
    rw [T'.paddedNode_minDagToPadded, T'.minRep_minDagNode, T'.minDagIdx_minDagNode]
    simp only [↓reduceIte, Fin.cast_cast, Fin.cast_eq_self]
  have heval_gate : ∀ u : Fin C.size,
      SortedCircuit.castSort (linearFuncAlgebra 𝒜) (hsort_eq u)
        (Cp.evalGate (linearFuncAlgebra 𝒜) (T'.minDagToPadded (Fin.cast hsz u))) =
      C.evalGate (linearFuncAlgebra 𝒜) u := by
    intro u
    induction u using (C.graph.isAcyclic_iff_wf.mp C.acyclic).induction with
    | h u ih =>
        have hwt := C.wellTyped u
        cases hl : C.gateLabel u with
        | copy => exact absurd hl (t.balancedTSLP.copyFree u)
        | op f =>
            rw [hl] at hwt
            let w : Fin ((tslpSignature σ).arity f) → Fin C.size := fun i =>
              Classical.choose (by
                have hi := hwt.2 ⟨i.val, lt_of_lt_of_le i.isLt
                  (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right 1 _))⟩
                rwa [dite_eq_left i.isLt] at hi)
            have hw : ∀ i, C.graph.succ u ⟨i.val, lt_of_lt_of_le i.isLt
                (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right 1 _))⟩ =
                some (w i) ∧ C.gateSort (w i) = (tslpSignature σ).argSort f i := fun i =>
              Classical.choose_spec (by
                have hi := hwt.2 ⟨i.val, lt_of_lt_of_le i.isLt
                  (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right 1 _))⟩
                rwa [dite_eq_left i.isLt] at hi)
            have hcp_succ : ∀ i : Fin ((tslpSignature σ).arity f),
                Cp.graph.succ (T'.minDagToPadded (Fin.cast hsz u))
                  ⟨i.val, lt_of_lt_of_le i.isLt
                    (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right 1 _))⟩ =
                  some (T'.minDagToPadded (Fin.cast hsz (w i))) := fun i => by
              change (T'.paddedMinDag (.op (.termOp c₀))).succ _ _ = _
              rw [T'.paddedMinDag_succ_minRep, (hsucc u _ (w i)).mp (hw i).1, Option.map_some]
            have hcp_sort : ∀ i : Fin ((tslpSignature σ).arity f),
                Cp.gateSort (T'.minDagToPadded (Fin.cast hsz (w i))) =
                  (tslpSignature σ).argSort f i := fun i => (hsort_eq (w i)).trans (hw i).2
            have h1 := Cp.evalGate_op (linearFuncAlgebra 𝒜) (T'.minDagToPadded (Fin.cast hsz u)) f
              ((hlab_eq u).trans hl) ((hsort_eq u).trans hwt.1)
              (fun i => T'.minDagToPadded (Fin.cast hsz (w i))) hcp_succ hcp_sort
            have h2 := C.evalGate_op (linearFuncAlgebra 𝒜) u f hl hwt.1 w
              (fun i => (hw i).1) (fun i => (hw i).2)
            have htrans : ∀ {s₁ s₂ s₃ : TslpSort} (h₁ : s₁ = s₂) (h₂ : s₂ = s₃)
                (x : (linearFuncAlgebra 𝒜).Carrier s₁),
                SortedCircuit.castSort (linearFuncAlgebra 𝒜) h₂
                  (SortedCircuit.castSort (linearFuncAlgebra 𝒜) h₁ x) =
                SortedCircuit.castSort (linearFuncAlgebra 𝒜) (h₁.trans h₂) x := by
              rintro _ _ _ rfl rfl _; rfl
            rw [h1, h2, htrans]
            congr 1; congr 1; funext i
            rw [← ih (w i) ⟨_, (hw i).1⟩, htrans]
  rw [← t.balancedTSLP_eval_linearFuncAlgebra 𝒜]
  rw [SortedCircuit.eval_eq_evalGate, SortedCircuit.eval_eq_evalGate]
  have hout_p : Cp.out = T'.minDagToPadded (Fin.cast hsz C.out) := by
    change T'.minDagToPadded (T'.minDagIdx T'.root) = _; rw [hout]
  have htrans : ∀ {s₁ s₂ s₃ : TslpSort} (h₁ : s₁ = s₂) (h₂ : s₂ = s₃)
      (x : (linearFuncAlgebra 𝒜).Carrier s₁),
      SortedCircuit.castSort (linearFuncAlgebra 𝒜) h₂
        (SortedCircuit.castSort (linearFuncAlgebra 𝒜) h₁ x) =
      SortedCircuit.castSort (linearFuncAlgebra 𝒜) (h₁.trans h₂) x := by
    rintro _ _ _ rfl rfl _; rfl
  have hcast_g : ∀ {a b : Fin Cp.size} (hab : a = b) (ha : Cp.gateSort a = .term)
      (hb : Cp.gateSort b = .term),
      SortedCircuit.castSort (linearFuncAlgebra 𝒜) ha (Cp.evalGate (linearFuncAlgebra 𝒜) a) =
      SortedCircuit.castSort (linearFuncAlgebra 𝒜) hb (Cp.evalGate (linearFuncAlgebra 𝒜) b) := by
    rintro _ _ rfl _ _; rfl
  rw [hcast_g hout_p _ ((hsort_eq C.out).trans t.balancedTSLP.out_sort),
    ← htrans (hsort_eq C.out) t.balancedTSLP.out_sort, heval_gate C.out]

theorem Term.paddedBalancedTSLP_depth_le (t : Term σ) (c₀ : σ.Sym) (hc0 : σ.rank c₀ = 0) :
    (t.paddedBalancedTSLP c₀ hc0).depth ≤ t.balancedTSLP.circuit.depth := by
  classical
  let T' := t.balancedTSLPTree
  let C := t.balancedTSLP.circuit
  let Cp := t.paddedBalancedTSLP c₀ hc0
  let hcor := circuit_ec_eq_minDagPointed C T' t.balancedTSLP_toECOrderedStruct
  let hsz : C.size = T'.minDagSize := Classical.choose hcor
  have hsucc := (Classical.choose_spec hcor).1
  have hnd : ∀ a : Fin Cp.size, Cp.graph.nodeDepth Cp.acyclic a ≤ C.depth := by
    intro a
    induction a using (Cp.graph.isAcyclic_iff_wf.mp Cp.acyclic).induction with
    | h a ih =>
        by_cases hrep : T'.minRep (T'.paddedNode a) = T'.paddedNode a
        · have hnd_u : ∀ u : Fin C.size,
              Cp.graph.nodeDepth Cp.acyclic (T'.minDagToPadded (Fin.cast hsz u)) ≤
                C.graph.nodeDepth C.acyclic u := by
            intro u
            induction u using (C.graph.isAcyclic_iff_wf.mp C.acyclic).induction with
            | h u ihu =>
                rw [KOrderedGraph.nodeDepth_eq (G := Cp.graph) Cp.acyclic
                    (T'.minDagToPadded (Fin.cast hsz u)),
                  KOrderedGraph.nodeDepth_eq (G := C.graph) C.acyclic u]
                refine Finset.sup_le fun i _ => ?_
                cases hs : Cp.graph.succ (T'.minDagToPadded (Fin.cast hsz u)) i with
                | none => exact Nat.zero_le _
                | some b =>
                    have hs' :
                        (T'.paddedMinDag (.op (TslpOp.termOp c₀ : (tslpSignature σ).Op))).succ
                        (T'.minDagToPadded (Fin.cast hsz u)) i =
                        some (b : Fin T'.paddedActive.card) := hs
                    rw [T'.paddedMinDag_succ_minRep] at hs'
                    obtain ⟨v_md, hv_md, hbv⟩ := Option.map_eq_some_iff.mp hs'
                    have hbeq : b = T'.minDagToPadded v_md := hbv.symm
                    subst hbeq
                    have hcu : C.graph.succ u i = some (Fin.cast hsz.symm v_md) :=
                      (hsucc u i _).mpr (by
                        simpa only [Fin.cast_cast, Fin.cast_eq_self] using hv_md)
                    have hle := ihu (Fin.cast hsz.symm v_md) ⟨i, hcu⟩
                    simp only [Fin.cast_cast, Fin.cast_eq_self] at hle
                    refine le_trans (Nat.add_le_add_left hle 1) ?_
                    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i))
                    rw [hcu]
          have haeq := T'.minDagToPadded_of_minRep hrep
          have h1 := hnd_u (Fin.cast hsz.symm (T'.minDagIdx (T'.paddedNode a)))
          simp only [Fin.cast_cast, Fin.cast_eq_self, haeq] at h1
          exact h1.trans (by rw [SortedCircuit.depth_eq_dagDepth, KOrderedGraph.dagDepth_eq_sup]
                             exact Finset.le_sup (Finset.mem_univ _))
        · rw [Cp.graph.nodeDepth_eq Cp.acyclic]
          refine Finset.sup_le fun i _ => ?_
          have hs : Cp.graph.succ a i = none := T'.paddedMinDag_succ_dummy _ hrep i
          rw [hs]; exact Nat.zero_le _
  rw [SortedCircuit.depth_eq_dagDepth, KOrderedGraph.dagDepth_eq_sup]
  exact Finset.sup_le fun a _ => hnd a

/-- Size, depth, and self-logarithmic depth bounds for `t.paddedBalancedTSLP`. -/
theorem Term.paddedBalancedTSLP_bounds (σ : RankedAlphabet) (c₀ : σ.Sym) (hc0 : σ.rank c₀ = 0) :
    ∃ C_s C_d c_self d_self : ℕ, ∀ t : Term σ,
      (t.paddedBalancedTSLP c₀ hc0).size ≤ C_s * (t.size / max 1 (Nat.log 2 t.size)) ∧
      (t.paddedBalancedTSLP c₀ hc0).depth ≤ C_d * (Nat.log 2 t.size + 1) ∧
      (t.paddedBalancedTSLP c₀ hc0).depth ≤
        c_self * Nat.log 2 (t.paddedBalancedTSLP c₀ hc0).size + d_self := by
  obtain ⟨C_s, C_d, hB⟩ := Term.balancedTSLP_bounds σ
  obtain ⟨_, _, _, hNF_B⟩ := normalFormHierDef_fomComputable σ.maxRank σ.Sym
  refine ⟨C_s + 5, C_d, 2 * C_d, 8 * C_d, fun t => ?_⟩
  let T' := t.balancedTSLPTree
  let mT := t.toTree.arbNormalFormHierDef.patCodes.card
  have hNF : t.toTree.arbNormalFormHierDef.IsNormalForm := (hNF_B t.toTree).1
  have hmT_bounds : t.size ≤ mT ∧ mT ≤ 2 * t.size := by
    have h := t.toTree.arbNormalFormHierDef.patCodes_card_bounds hNF
    have hsz_t' : t.toSortedTerm.size = t.size := t.toSortedTerm_size
    omega
  have hsz_t := t.size_pos
  have hC_sz : T'.minDagSize = t.balancedTSLP.circuit.size :=
    (congrArg OrderedStruct.size t.balancedTSLP_toECOrderedStruct).symm
  have hpad_le : (t.paddedBalancedTSLP c₀ hc0).size ≤
      t.balancedTSLP.circuit.size + if 2 ≤ mT then (mT - 1) / bitWidth mT + 1 else 0 := by
    change T'.paddedActive.card ≤ _
    rw [← hC_sz]
    exact T'.paddedActive_card_le_add_pad
  have hdep_le : (t.paddedBalancedTSLP c₀ hc0).depth ≤ C_d * (Nat.log 2 t.size + 1) :=
    (t.paddedBalancedTSLP_depth_le c₀ hc0).trans (hB t).2
  -- Bound the padding count by `5 * (t.size / max 1 (Nat.log 2 t.size))`
  set b := max 1 (Nat.log 2 t.size)
  have hb_pos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hb_le_t : b ≤ t.size := by
    refine max_le hsz_t ?_
    exact le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_log_le_self 2 (by omega)))
  have hq_pos : 1 ≤ t.size / b := (Nat.le_div_iff_mul_le hb_pos).mpr (by simpa using hb_le_t)
  have hpad_term : (if 2 ≤ mT then (mT - 1) / bitWidth mT + 1 else 0) ≤ 5 * (t.size / b) := by
    split_ifs with hm2
    · have hb_le_bw : b ≤ bitWidth mT :=
        max_le (bitWidth_pos mT)
          ((Nat.log_mono_right hmT_bounds.1).trans (log2_le_bitWidth_aux hm2))
      have hdiv1 : (mT - 1) / bitWidth mT ≤ (2 * t.size) / b :=
        (Nat.div_le_div_right (by omega : mT - 1 ≤ 2 * t.size)).trans
          (Nat.div_le_div_left hb_le_bw hb_pos)
      have hdiv2 : (2 * t.size) / b ≤ 2 * (t.size / b) + 1 := by
        have hdm := Nat.div_add_mod t.size b
        have hmod := Nat.mod_lt t.size hb_pos
        have hlt : 2 * t.size < (2 * (t.size / b) + 2) * b := by
          have : 2 * t.size = 2 * (b * (t.size / b)) + 2 * (t.size % b) := by omega
          nlinarith
        have hle := (Nat.div_lt_iff_lt_mul hb_pos).mpr hlt
        omega
      omega
    · exact Nat.zero_le _
  have hsz_bound : (t.paddedBalancedTSLP c₀ hc0).size ≤ (C_s + 5) * (t.size / b) := by
    have h1 : t.balancedTSLP.circuit.size ≤ C_s * (t.size / b) := (hB t).1
    have : (C_s + 5) * (t.size / b) = C_s * (t.size / b) + 5 * (t.size / b) := by ring
    omega
  -- Self-logarithmic depth bound: `Nat.log 2 t.size ≤ 2 * Nat.log 2 C_pad.size + 7`
  have hlog_self : Nat.log 2 t.size ≤ 2 * Nat.log 2 (t.paddedBalancedTSLP c₀ hc0).size + 7 := by
    set k := Nat.log 2 t.size
    by_cases hk8 : k < 8
    · omega
    · have hk_ge8 : 8 ≤ k := by omega
      have hpow_t : 2 ^ k ≤ t.size := Nat.pow_log_le_self 2 (by omega)
      have ht_lt : t.size < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) t.size
      have hm2 : 2 ≤ mT := by
        have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge8
        have : 256 ≤ t.size := le_trans (by decide) (le_trans this hpow_t)
        omega
      have hm_lt : mT < 2 ^ (k + 2) := by
        rw [pow_succ, mul_two]; omega
      have hlog_m : Nat.log 2 mT ≤ k + 1 := by
        have := Nat.log_lt_of_lt_pow (by omega) hm_lt; omega
      have hbw_le : bitWidth mT ≤ k + 2 := (bitWidth_le_log_add_one mT).trans (by omega)
      have hbw_pow : bitWidth mT ≤ 2 ^ (k / 2) :=
        hbw_le.trans ((by omega : k + 2 ≤ k + 3).trans (add_three_le_two_pow_half k hk_ge8))
      have hpad_ge : (mT - 1) / bitWidth mT + 1 ≤ (t.paddedBalancedTSLP c₀ hc0).size :=
        T'.paddedActive_card_ge_pad hm2
      have hpow_le_pad : 2 ^ (k / 2) ≤ (t.paddedBalancedTSLP c₀ hc0).size := by
        have hmul_le : 2 ^ (k / 2) * bitWidth mT ≤ mT := by
          calc 2 ^ (k / 2) * bitWidth mT
              ≤ 2 ^ (k / 2) * 2 ^ (k / 2) := Nat.mul_le_mul_left _ hbw_pow
            _ = 2 ^ (k / 2 + k / 2) := (pow_add 2 _ _).symm
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
            _ ≤ t.size := hpow_t
            _ ≤ mT := hmT_bounds.1
        have hdiv_ge : 2 ^ (k / 2) ≤ mT / bitWidth mT :=
          (Nat.le_div_iff_mul_le (bitWidth_pos mT)).mpr hmul_le
        have hceil : mT / bitWidth mT ≤ (mT - 1) / bitWidth mT + 1 := by
          have hb := bitWidth_pos mT
          have h1 : mT ≤ (mT - 1) + bitWidth mT := by omega
          calc mT / bitWidth mT ≤ ((mT - 1) + bitWidth mT) / bitWidth mT :=
                Nat.div_le_div_right h1
            _ = (mT - 1) / bitWidth mT + 1 := Nat.add_div_right _ hb
        omega
      have hlog_ge : k / 2 ≤ Nat.log 2 (t.paddedBalancedTSLP c₀ hc0).size :=
        (Nat.le_log_iff_pow_le (by decide) (by
          have := (t.paddedBalancedTSLP c₀ hc0).graph.size_pos; omega)).mpr hpow_le_pad
      omega
  refine ⟨hsz_bound, hdep_le, ?_⟩
  have h1 := Nat.mul_le_mul_left C_d (Nat.add_le_add_right hlog_self 1)
  have h2 : C_d * (2 * Nat.log 2 (t.paddedBalancedTSLP c₀ hc0).size + 7 + 1) =
      2 * C_d * Nat.log 2 (t.paddedBalancedTSLP c₀ hc0).size + 8 * C_d := by ring
  omega

/-- FOM-computability of `(t.paddedBalancedTSLP c₀ hc0).toECOrderedStruct` from
`t.toWordOrderedStruct`. -/
theorem Term.paddedBalancedTSLP_fomComputable (σ : RankedAlphabet) (c₀ : σ.Sym)
    (hc0 : σ.rank c₀ = 0) :
    FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature)) =>
        ∃ t : Term σ, M = t.toWordOrderedStruct)
      (fun _M hM => (Classical.choose hM).paddedBalancedTSLP c₀ hc0 |>.toECOrderedStruct) := by
  let k' := max 1 (tslpSignature σ).maxRank
  let A' := CircuitLabel (tslpSignature σ)
  let dLab : A' := .op (.termOp c₀)
  let Q_t : OrderedStruct (treeAncLanguage k' A') → Prop :=
    fun M => ∃ T : KOrderedTree k' A' M.size, M = T.toAncOrderedStruct
  have h1 := Term.balancedTSLPTree_fomComputable σ
  have h2 : FOMComputableOn Q_t
      (fun _M hM => ((Classical.choose hM).paddedMinDagPointed dLab).toECOrderedStruct) := by
    refine FOMComputableOn.of_interp (KOrderedTree.paddedMinDagPointedInterp k' A' dLab)
      (fun M hM => by
        rw [Classical.choose_spec hM]
        exact (KOrderedTree.paddedMinDagPointedInterp_map (Classical.choose hM) dLab).1)
      (fun M hM => by
        obtain ⟨hpos, hm⟩ := KOrderedTree.paddedMinDagPointedInterp_map (Classical.choose hM) dLab
        have hcast : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage k' A')} (h : M₁ = M₂)
            (h1 : 0 < (KOrderedTree.paddedMinDagPointedInterp k' A' dLab).card M₁)
            (h2 : 0 < (KOrderedTree.paddedMinDagPointedInterp k' A' dLab).card M₂),
            (KOrderedTree.paddedMinDagPointedInterp k' A' dLab).mapOfPos M₁ h1 =
              (KOrderedTree.paddedMinDagPointedInterp k' A' dLab).mapOfPos M₂ h2 := by
          rintro _ _ rfl _ _; rfl
        exact (hcast (Classical.choose_spec hM) _ hpos).trans hm)
  have hcomp := h1.comp (Q := Q_t) (fun _M hM => ⟨(Classical.choose hM).balancedTSLPTree, rfl⟩) h2
  obtain ⟨d, I, hI, hmap⟩ := hcomp
  refine ⟨d, I, hI, fun M hM => (hmap M hM).trans ?_⟩
  set t := Classical.choose hM
  have hQ : Q_t t.balancedTSLPTree.toAncOrderedStruct := ⟨t.balancedTSLPTree, rfl⟩
  have hEq := Classical.choose_spec hQ
  obtain ⟨hpos1, hm1⟩ := KOrderedTree.paddedMinDagPointedInterp_map (Classical.choose hQ) dLab
  obtain ⟨hpos2, hm2⟩ := KOrderedTree.paddedMinDagPointedInterp_map t.balancedTSLPTree dLab
  have hcast : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage k' A')} (h : M₁ = M₂)
      (h1 : 0 < (KOrderedTree.paddedMinDagPointedInterp k' A' dLab).card M₁)
      (h2 : 0 < (KOrderedTree.paddedMinDagPointedInterp k' A' dLab).card M₂),
      (KOrderedTree.paddedMinDagPointedInterp k' A' dLab).mapOfPos M₁ h1 =
        (KOrderedTree.paddedMinDagPointedInterp k' A' dLab).mapOfPos M₂ h2 := by
    rintro _ _ rfl _ _; rfl
  dsimp only
  rw [t.paddedBalancedTSLP_toECOrderedStruct c₀ hc0]
  exact hm1.symm.trans ((hcast hEq.symm hpos1 hpos2).trans hm2)

end PaddedBalancedTSLP

end Papers.arxiv_1704_08705
