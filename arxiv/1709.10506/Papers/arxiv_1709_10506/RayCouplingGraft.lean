module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Figueiredo, Giulio Iacobelli,
   Roberto I. Oliveira, Bruce Reed, Rodrigo Ribeiro, "Building your path to escape from home",
   arXiv:1709.10506, https://arxiv.org/abs/1709.10506. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1709_10506.ModelLocalization
public import Papers.arxiv_1709_10506.QuantitativeEscapability
public import Papers.arxiv_1709_10506.TreeProjection

import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Semi-Infinite Ray Hitting Times, Tree-Cut Geometry, and Tail Grafting

Formalizes (under standard Lean axioms) the geometric base for the semi-infinite ray renewal
coupling in `arXiv:1709.10506` (§6.5):

- `rayHitTime`, `isStoppingTime_rayHitTime`, `measurableSet_rayHitTime_le`,
  `measurableSet_rayHitTime_lt_top`, `rayHitProb`: hitting stopping time `τ*_{ℓ, r}` of vertex
  `2 * m` (`v_m`) on `rayBGRWState` and finite-horizon hitting probability `π(r, n)`.
- Tree-cut geometry (`GoodRayState`, `stepSupportSet`) and stateless tail grafting `graftState`
  with its local `r`-ball preservation, continuity, and Markov transition kernel intertwining.

## Source correspondence
- `finiteinfinite.tex` (`arXiv:1709.10506`, §6.5, lines 234–293).
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Hitting Time and Finite-Horizon Hitting Probability on the Semi-Infinite Ray -/

/-- Hitting time `inf {t ≥ 0 : (ω t).posNat = 2 * m}` of ray vertex `v_m = 2 * m` on `BGRWState`
trajectories. -/
noncomputable def rayHitTime (m : ℕ) (ω : ℕ → BGRWState) : WithTop ℕ :=
  ⨅ t ∈ {t : ℕ | (ω t).posNat = 2 * m}, (t : WithTop ℕ)

/-- Definitional expansion of `rayHitTime`. -/
theorem rayHitTime_def (m : ℕ) (ω : ℕ → BGRWState) :
    rayHitTime m ω = ⨅ t ∈ {t : ℕ | (ω t).posNat = 2 * m}, (t : WithTop ℕ) := by rfl

/-- `rayHitTime m ω < ⊤` iff `(ω t).posNat = 2 * m` at some finite time `t`. -/
@[simp, grind =] theorem rayHitTime_lt_top_iff {m : ℕ} {ω : ℕ → BGRWState} :
    rayHitTime m ω < ⊤ ↔ ∃ t : ℕ, (ω t).posNat = 2 * m := by
  simp only [rayHitTime, iInf_lt_iff, mem_ofPred_eq, exists_prop, WithTop.natCast_lt_top, and_true]

/-- `rayHitTime m ω ≤ n` iff `(ω t).posNat = 2 * m` for some `t ≤ n`. -/
@[simp, grind =] theorem rayHitTime_le_iff {m n : ℕ} {ω : ℕ → BGRWState} :
    rayHitTime m ω ≤ (n : WithTop ℕ) ↔ ∃ t ≤ n, (ω t).posNat = 2 * m := by
  refine ⟨fun h ↦ ?_, fun ⟨t, htn, ht⟩ ↦ (iInf₂_le t ht).trans (Nat.cast_le.mpr htn)⟩
  have hlt : rayHitTime m ω < ((n + 1 : ℕ) : WithTop ℕ) :=
    lt_of_le_of_lt h (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  simp only [rayHitTime, iInf_lt_iff, mem_ofPred_eq, exists_prop, Nat.cast_lt] at hlt
  obtain ⟨t, ht, htn⟩ := hlt; exact ⟨t, Nat.lt_succ_iff.mp htn, ht⟩

/-- `n < rayHitTime m ω` iff `(ω t).posNat ≠ 2 * m` for all `t ≤ n`. -/
@[simp, grind =] theorem lt_rayHitTime_iff {m n : ℕ} {ω : ℕ → BGRWState} :
    (n : WithTop ℕ) < rayHitTime m ω ↔ ∀ t ≤ n, (ω t).posNat ≠ 2 * m := by
  rw [← not_le, rayHitTime_le_iff]; push Not; rfl

/-- `rayHitTime m` is a stopping time with respect to `bgrwFiltration`. -/
theorem isStoppingTime_rayHitTime (m : ℕ) : IsStoppingTime bgrwFiltration (rayHitTime m) := by
  intro n; change MeasurableSet[bgrwFiltration n] {ω | rayHitTime m ω ≤ (n : WithTop ℕ)}
  rw [show {ω : ℕ → BGRWState | rayHitTime m ω ≤ (n : WithTop ℕ)} =
      ⋃ t ∈ Finset.range (n + 1), {ω | (ω t).posNat = 2 * m} by
    ext ω; simp only [mem_ofPred_eq, rayHitTime_le_iff, mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff, exists_prop]]
  exact Finset.measurableSet_biUnion (Finset.range (n + 1)) fun t ht ↦
    (measurable_posNat (measurableSet_singleton (2 * m))).preimage
      ((adapted_bgrwFiltration t).mono
        (bgrwFiltration.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))) le_rfl)

/-- Measurability of `{ω | rayHitTime m ω ≤ n}`. -/
theorem measurableSet_rayHitTime_le (m n : ℕ) :
    MeasurableSet {ω : ℕ → BGRWState | rayHitTime m ω ≤ (n : WithTop ℕ)} :=
  bgrwFiltration.le n _ (isStoppingTime_rayHitTime m n)

/-- Measurability of `{ω | rayHitTime m ω < ⊤}`. -/
theorem measurableSet_rayHitTime_lt_top (m : ℕ) :
    MeasurableSet {ω : ℕ → BGRWState | rayHitTime m ω < ⊤} := by
  rw [show {ω : ℕ → BGRWState | rayHitTime m ω < ⊤} =
      ⋃ n : ℕ, {ω | rayHitTime m ω ≤ (n : WithTop ℕ)} by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, rayHitTime_lt_top_iff, rayHitTime_le_iff]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, t, le_rfl, ht⟩, fun ⟨_, t, _, ht⟩ ↦ ⟨t, ht⟩⟩]
  exact MeasurableSet.iUnion (measurableSet_rayHitTime_le m)

/-- Finite-horizon hitting probability `π(r, n) = ℙ_{Q*, v_0, p}(∃ m ≤ n, X*_m = v_r)` on the
semi-infinite ray `rayBGRWState`. -/
noncomputable def rayHitProb (p : ℝ) (r n : ℕ) : ℝ :=
  (bgrwStateLaw rayBGRWState p).real {ω | ∃ m ≤ n, (ω m).posNat = 2 * r}

/-- Definitional expansion of `rayHitProb`. -/
theorem rayHitProb_def (p : ℝ) (r n : ℕ) :
    rayHitProb p r n = (bgrwStateLaw rayBGRWState p).real {ω | ∃ m ≤ n, (ω m).posNat = 2 * r} := by
  rfl

/-- `rayHitProb p r n` equals the real probability that `rayHitTime r ω ≤ n`. -/
theorem rayHitProb_eq_real_rayHitTime_le (p : ℝ) (r n : ℕ) :
    rayHitProb p r n = (bgrwStateLaw rayBGRWState p).real {ω | rayHitTime r ω ≤ (n : WithTop ℕ)} :=
  congrArg (bgrwStateLaw rayBGRWState p).real (by ext ω; simp)

/-- `rayHitProb p r n` is nonnegative. -/
theorem rayHitProb_nonneg (p : ℝ) (r n : ℕ) : 0 ≤ rayHitProb p r n := measureReal_nonneg

/-- `rayHitProb p r n` is at most `1`. -/
theorem rayHitProb_le_one (p : ℝ) (r n : ℕ) : rayHitProb p r n ≤ 1 := measureReal_le_one

/-! ### 2. Tree-Cut Geometry on Pre-Hit Ray States and Path-Tip Trees -/

lemma even_mem_rayBGRWState (k : ℕ) : 2 * k ∈ rayBGRWState.verts := by
  rw [verts_rayBGRWState]; exact ⟨k, by omega⟩

private lemma even_of_mem_rayBGRWState {n : ℕ} (h : n ∈ rayBGRWState.verts) : Even n := by
  rwa [verts_rayBGRWState] at h

private lemma pos_val_rayBGRWState : rayBGRWState.pos.1 = 0 :=
  rayBGRWState.posNat_def.symm.trans posNat_rayBGRWState

private noncomputable def moveToGraphIso (s : BGRWState) (m : ℕ) (hm : m ∈ s.verts) :
    (s.moveTo m hm).graph ≃g s.graph where
  toEquiv :=
    { toFun := fun q ↦ ⟨q.1, Eq.mp (congrArg (q.1 ∈ ·) (s.verts_moveTo m hm)) q.2⟩
      invFun := fun q ↦ ⟨q.1, Eq.mpr (congrArg (q.1 ∈ ·) (s.verts_moveTo m hm)) q.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  map_rel_iff' {a b} := by
    let a' : s.verts := ⟨a.1, Eq.mp (congrArg (a.1 ∈ ·) (s.verts_moveTo m hm)) a.2⟩
    let b' : s.verts := ⟨b.1, Eq.mp (congrArg (b.1 ∈ ·) (s.verts_moveTo m hm)) b.2⟩
    change s.graph.Adj a' b' ↔ (s.moveTo m hm).graph.Adj a b
    rw [← s.adjNat_coe a' b', ← (s.moveTo m hm).adjNat_coe a b]
    exact (s.adjNat_moveTo m hm a.1 b.1).symm

private lemma jumpTo_toTreeClass_eq_of_iso {s₁ s₂ : BGRWState} (e : s₁.graph ≃g s₂.graph)
    {v₁ v₂ : ℕ} (h₁ : v₁ ∈ s₁.verts) (h₂ : v₂ ∈ s₂.verts) (he : e ⟨v₁, h₁⟩ = ⟨v₂, h₂⟩) :
    (s₁.jumpTo v₁).toTreeClass = (s₂.jumpTo v₂).toTreeClass := by
  rw [s₁.jumpTo_of_mem h₁, s₂.jumpTo_of_mem h₂, BGRWState.toTreeClass_def,
    BGRWState.toTreeClass_def]
  refine mkTreeClass_eq_of_pointedIso _ _ _ _
    { toIso := (moveToGraphIso s₁ v₁ h₁).trans (e.trans (moveToGraphIso s₂ v₂ h₂).symm)
      map_root' := ?_ }
  have hp₁ : moveToGraphIso s₁ v₁ h₁ (s₁.moveTo v₁ h₁).pos = ⟨v₁, h₁⟩ :=
    Subtype.ext ((s₁.moveTo v₁ h₁).posNat_def.symm.trans (s₁.posNat_moveTo v₁ h₁))
  have hp₂ : (moveToGraphIso s₂ v₂ h₂).symm ⟨v₂, h₂⟩ = (s₂.moveTo v₂ h₂).pos :=
    Subtype.ext ((s₂.moveTo v₂ h₂).posNat_def.symm.trans (s₂.posNat_moveTo v₂ h₂)).symm
  change (moveToGraphIso s₂ v₂ h₂).symm (e (moveToGraphIso s₁ v₁ h₁ (s₁.moveTo v₁ h₁).pos)) = _
  rw [hp₁, he, hp₂]

private def rayTailNat (m : ℕ) : Set ℕ := {w | ∃ k, m ≤ k ∧ w = 2 * k}

/-- Geometric ray-tail invariant on a labeled state `s : BGRWState` beyond index `ℓ - r`: the
even vertices `2 * k` (`k ≥ ℓ - r`) lie in `s.verts` along an induced path, and `s.posNat ≠ 2 * k`
for all `k ≥ ℓ - r + 1`. -/
def GoodRayState (ℓ r : ℕ) (s : BGRWState) : Prop :=
  (∀ k, ℓ - r ≤ k → 2 * k ∈ s.verts) ∧
    (∀ k, ℓ - r ≤ k → s.adjNat (2 * k) (2 * (k + 1))) ∧
    (∀ k, ℓ - r + 1 ≤ k → ∀ w, s.adjNat (2 * k) w ↔ w = 2 * (k - 1) ∨ w = 2 * (k + 1)) ∧
    (∀ k, ℓ - r + 1 ≤ k → s.posNat ≠ 2 * k)

lemma goodRayState_rayBGRWState (ℓ r : ℕ) : GoodRayState ℓ r rayBGRWState := by
  refine ⟨fun k _ ↦ even_mem_rayBGRWState k, fun k _ ↦ ?_, fun k hk w ↦ ?_, fun k hk ↦ ?_⟩
  · rw [adjNat_rayBGRWState]; exact ⟨⟨k, by omega⟩, ⟨k + 1, by omega⟩, Or.inl (by omega)⟩
  · rw [adjNat_rayBGRWState]; refine ⟨fun ⟨_, ⟨j, hj⟩, h⟩ ↦ ?_, ?_⟩
    · rcases h with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
    · rintro (rfl | rfl)
      · exact ⟨⟨k, by omega⟩, ⟨k - 1, by omega⟩, Or.inr (by omega)⟩
      · exact ⟨⟨k, by omega⟩, ⟨k + 1, by omega⟩, Or.inl (by omega)⟩
  · rw [posNat_rayBGRWState]; omega

/-- Finite support set of one-step BGRW successor states reachable from `s : BGRWState`. -/
noncomputable def stepSupportSet (s : BGRWState) : Set BGRWState :=
  (s.addLeafAtPos.jumpTo '' (s.addLeafAtPos.neighborFinsetNat s.posNat : Set ℕ)) ∪
    (s.jumpTo '' (s.neighborFinsetNat s.posNat : Set ℕ)) ∪ {s}

theorem mem_stepSupportSet_iff {s s' : BGRWState} :
    s' ∈ stepSupportSet s ↔
      (∃ z ∈ s.addLeafAtPos.neighborFinsetNat s.posNat, s.addLeafAtPos.jumpTo z = s') ∨
      (∃ z ∈ s.neighborFinsetNat s.posNat, s.jumpTo z = s') ∨
      s' = s := by
  simp only [stepSupportSet, mem_union, mem_image, Finset.mem_coe, mem_singleton_iff, or_assoc]

lemma finite_stepSupportSet (s : BGRWState) : (stepSupportSet s).Finite :=
  (((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)).union
    (Set.finite_singleton s)

private lemma goodRayState_addLeafAtPos {ℓ r : ℕ} {s : BGRWState}
    (hs : GoodRayState ℓ r s) (hne : s.posNat ≠ 2 * (ℓ - r)) :
    GoodRayState ℓ r s.addLeafAtPos := by
  obtain ⟨hv, ha, hnb, hpos⟩ := hs
  have hp_not : ∀ k, ℓ - r ≤ k → s.posNat ≠ 2 * k := fun k hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hlt
    exacts [hne, hpos k (by omega)]
  have hfresh_ne : ∀ k, ℓ - r ≤ k → s.freshVertex ≠ 2 * k :=
    fun k hk h ↦ s.freshVertex_not_mem_verts (h ▸ hv k hk)
  refine ⟨fun k hk ↦ by rw [s.verts_addLeafAtPos]; exact mem_insert_of_mem _ (hv k hk),
    fun k hk ↦ by rw [s.adjNat_addLeafAtPos]; exact Or.inl (ha k hk),
    fun k hk w ↦ ?_, fun k hk ↦ by rw [s.posNat_addLeafAtPos]; exact hpos k hk⟩
  rw [s.adjNat_addLeafAtPos]
  have hne1 : 2 * k ≠ s.freshVertex := (hfresh_ne k (by omega)).symm
  have hne2 : 2 * k ≠ s.posNat := (hp_not k (by omega)).symm
  simp only [hne1, hne2, false_and, or_false]; exact hnb k hk w

private lemma goodRayState_jumpTo_of_goodRayState {ℓ r : ℕ} {s : BGRWState}
    (hs : GoodRayState ℓ r s) (hne : s.posNat ≠ 2 * (ℓ - r))
    {z : ℕ} (hz : z ∈ s.neighborFinsetNat s.posNat) :
    GoodRayState ℓ r (s.jumpTo z) := by
  obtain ⟨hv, ha, hnb, hpos⟩ := hs
  have hp_not : ∀ k, ℓ - r ≤ k → s.posNat ≠ 2 * k := fun k hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hlt
    exacts [hne, hpos k (by omega)]
  have hzv := s.mem_of_mem_neighborFinsetNat hz; rw [s.jumpTo_of_mem hzv]
  refine ⟨fun k hk ↦ by rw [BGRWState.verts_moveTo]; exact hv k hk,
    fun k hk ↦ by rw [BGRWState.adjNat_moveTo]; exact ha k hk,
    fun k hk w ↦ by rw [BGRWState.adjNat_moveTo]; exact hnb k hk w,
    fun k hk hzk ↦ ?_⟩
  rw [BGRWState.posNat_moveTo] at hzk; subst hzk
  rcases (hnb k hk s.posNat).mp (BGRWState.adjNat_symm (s.mem_neighborFinsetNat.mp hz)) with h | h
  exacts [hp_not (k - 1) (by omega) h, hp_not (k + 1) (by omega) h]

lemma goodRayState_of_mem_stepSupportSet {ℓ r : ℕ} {s s' : BGRWState}
    (hs : GoodRayState ℓ r s) (hne : s.posNat ≠ 2 * (ℓ - r)) (hs' : s' ∈ stepSupportSet s) :
    GoodRayState ℓ r s' := by
  rcases hs' with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | rfl
  · refine goodRayState_jumpTo_of_goodRayState (goodRayState_addLeafAtPos hs hne)
      (by rwa [s.posNat_addLeafAtPos]) ?_
    rwa [s.posNat_addLeafAtPos]
  · exact goodRayState_jumpTo_of_goodRayState hs hne hz
  · exact hs

private def rayTipVerts (s : BGRWState) (m : ℕ) : Set s.verts := {v | v.1 ∉ rayTailNat m}

private lemma isTreeCut_rayTipVerts {ℓ r m : ℕ} {s : BGRWState} (hs : GoodRayState ℓ r s)
    (hm : ℓ - r + 1 ≤ m) :
    s.graph.IsTreeCut (rayTipVerts s m) ⟨2 * (m - 1), hs.1 (m - 1) (by omega)⟩
      ⟨2 * m, hs.1 m (by omega)⟩ := by
  refine SimpleGraph.isTreeCut_iff.mpr ⟨?_, ?_, ?_, fun x y hxy hx hy ↦ ?_⟩
  · rintro ⟨k, hk1, hk2⟩; dsimp only at hk2; omega
  · exact fun h ↦ h ⟨m, le_rfl, rfl⟩
  · have ha := hs.2.1 (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega, s.adjNat_coe ⟨2 * (m - 1), _⟩ ⟨2 * m, _⟩] at ha; exact ha
  · have hy' : y.1 ∈ rayTailNat m := not_not.mp hy
    rcases hy' with ⟨k, hkm, hyk⟩
    have hadj : s.adjNat (2 * k) x.1 := hyk ▸ (s.adjNat_coe y x).mpr hxy.symm
    rcases (hs.2.2.1 k (by omega) x.1).mp hadj with hxk | hxk
    · by_cases hgt : m ≤ k - 1
      · exact (hx ⟨k - 1, hgt, hxk⟩).elim
      · have hkeq : k = m := by omega
        subst hkeq; exact ⟨Subtype.ext hxk, Subtype.ext hyk⟩
    · exact (hx ⟨k + 1, by omega, hxk⟩).elim

private lemma distNat_goodRayState_ge {ℓ r k : ℕ} {s : BGRWState} (hs : GoodRayState ℓ r s)
    (hk : ℓ - r ≤ k) : k - (ℓ - r) ≤ s.distNat s.posNat (2 * k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  have hvk : 2 * (ℓ - r + d) ∈ s.verts := hs.1 (ℓ - r + d) (by omega)
  rw [BGRWState.posNat_def, s.distNat_coe s.pos ⟨2 * (ℓ - r + d), hvk⟩]
  obtain ⟨p, hp, hlen⟩ := s.isTree.connected.exists_path_of_dist s.pos ⟨2 * (ℓ - r + d), hvk⟩
  have hmem_supp : ∀ j ≤ d, ⟨2 * (ℓ - r + j), hs.1 (ℓ - r + j) (by omega)⟩ ∈ p.support := by
    intro j hj; rcases eq_or_lt_of_le hj with rfl | hlt
    · exact p.end_mem_support
    · let m := ℓ - r + j + 1
      have hcut := isTreeCut_rayTipVerts hs (m := m) (by omega)
      have hp_in : s.pos ∈ rayTipVerts s m := by
        rintro ⟨q, hqm, hq⟩; exact hs.2.2.2 q (by omega) (s.posNat_def.symm.trans hq)
      have hend_out : (⟨2 * (ℓ - r + d), hvk⟩ : s.verts) ∉ rayTipVerts s m :=
        fun h ↦ h ⟨ℓ - r + d, by omega, rfl⟩
      by_contra hnot
      have hne_edge : s(⟨2 * (m - 1), hs.1 (m - 1) (by omega)⟩,
          ⟨2 * m, hs.1 m (by omega)⟩) ∉ p.edges := by
        intro he
        have hv1 := Walk.fst_mem_support_of_mem_edges p he
        simp only [show m - 1 = ℓ - r + j by omega] at hv1; exact hnot hv1
      exact hend_out ((hcut.mem_iff_of_walk_notMem_edges hne_edge).mp hp_in)
  let f : Fin (d + 1) → s.verts := fun i ↦ ⟨2 * (ℓ - r + i.1), hs.1 _ (by omega)⟩
  have hfinj : Function.Injective f := fun i j hij ↦ Fin.ext (by
    have h1 := congrArg Subtype.val hij; dsimp only [f] at h1; omega)
  have hsub : Finset.univ.image f ⊆ p.support.toFinset := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    exact List.mem_toFinset.mpr (hmem_supp i.1 (Nat.lt_succ_iff.mp i.2))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin,
    List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen] at hcard
  omega

private lemma nonempty_pointedIso_of_mkTreeClass_eq {V₁ V₂ : Type*} [Countable V₁] [Countable V₂]
    (G₁ : SimpleGraph V₁) (hT₁ : G₁.IsTree) (hlf₁ : G₁.IsLocallyFinite) (o₁ : V₁)
    (G₂ : SimpleGraph V₂) (hT₂ : G₂.IsTree) (hlf₂ : G₂.IsLocallyFinite) (o₂ : V₂)
    (h : mkTreeClass G₁ hT₁ hlf₁ o₁ = mkTreeClass G₂ hT₂ hlf₂ o₂) :
    Nonempty (PointedIso G₁ o₁ G₂ o₂) := by
  obtain ⟨e₀⟩ := RootedCountableClass.mk_eq_iff.mp ((mkTreeClass_val G₁ hT₁ hlf₁ o₁).symm.trans
    ((congrArg (fun z : RootedTreeClass ↦ z.1.1) h).trans (mkTreeClass_val G₂ hT₂ hlf₂ o₂)))
  exact ⟨(RootedCountableGraph.ofCountablePointedIso G₁ hT₁.connected o₁).trans
    (e₀.trans (RootedCountableGraph.ofCountablePointedIso G₂ hT₂.connected o₂).symm)⟩

private lemma nonempty_closedBall_pointedIso {R : ℕ} {s₁ s₂ : BGRWState}
    (h : treeBall R s₁.toTreeClass = treeBall R s₂.toTreeClass) :
    Nonempty (PointedIso (s₁.graph.closedBallGraph s₁.pos R) (s₁.graph.closedBallRoot s₁.pos R)
      (s₂.graph.closedBallGraph s₂.pos R) (s₂.graph.closedBallRoot s₂.pos R)) := by
  rw [BGRWState.toTreeClass_def, BGRWState.toTreeClass_def, treeBall_mkTreeClass,
    treeBall_mkTreeClass] at h
  exact nonempty_pointedIso_of_mkTreeClass_eq _ _ _ _ _ _ _ _ h

private lemma nonempty_closedBall_pathIso {ℓ : ℕ} {s : BGRWState}
    (h : treeBall ℓ s.toTreeClass = pathTreeClass ℓ) :
    Nonempty (PointedIso (pathGraph (ℓ + 1)) (Fin.last ℓ)
      (s.graph.closedBallGraph s.pos ℓ) (s.graph.closedBallRoot s.pos ℓ)) := by
  rw [BGRWState.toTreeClass_def, treeBall_mkTreeClass, pathTreeClass_def] at h
  exact nonempty_pointedIso_of_mkTreeClass_eq _ _ _ _ _ _ _ _ h.symm

private def natRayWalkDown (i : ℕ) : ∀ m : ℕ, natRayGraph.Walk (i + m) i
  | 0 => .nil
  | m + 1 => .cons ((natRayGraph_adj _ _).mpr (Or.inr (by omega))) (natRayWalkDown i m)

private lemma natRayWalkDown_length (i : ℕ) : ∀ m : ℕ, (natRayWalkDown i m).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (natRayWalkDown_length i m)

private lemma pathGraph_dist_last (ℓ : ℕ) (i : Fin (ℓ + 1)) :
    (pathGraph (ℓ + 1)).dist (Fin.last ℓ) i = ℓ - i.1 := by
  let emb : pathGraph (ℓ + 1) ↪g natRayGraph :=
    ⟨⟨fun j ↦ j.1, fun _ _ h ↦ Fin.ext h⟩,
      fun {a b} ↦ (natRayGraph_adj a.1 b.1).trans pathGraph_adj.symm⟩
  obtain ⟨p, hp, hpl⟩ := (isTree_pathGraph_add_one ℓ).connected.exists_path_of_dist (Fin.last ℓ) i
  obtain ⟨q, hq, hql⟩ := isTree_natRayGraph.connected.exists_path_of_dist ℓ i.1
  have heq : p.map emb.toHom = q := Subtype.mk.inj
    ((isTree_natRayGraph.isAcyclic.subsingleton_path ℓ i.1).elim ⟨_, hp.map emb.injective⟩ ⟨_, hq⟩)
  let a : ℕ := i.1
  have hd : natRayGraph.dist ℓ a = ℓ - a := by
    obtain ⟨w, hw⟩ := natRayGraph_connected.exists_walk_length_eq_dist ℓ a
    refine le_antisymm ?_ ?_
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp i.2)
      have h1 := SimpleGraph.dist_le (natRayWalkDown a k)
      rw [natRayWalkDown_length, ← hk] at h1; omega
    · have hge : ∀ {x y : ℕ} (u : natRayGraph.Walk x y), x - y ≤ u.length := by
        intro x y u; induction u with
        | nil => simp
        | cons ha _ ih => rw [natRayGraph_adj] at ha; rw [Walk.length_cons]; omega
      exact hw ▸ hge w
  exact hpl.symm.trans (((Walk.length_map _ _).symm.trans (congrArg Walk.length heq)).trans
    (hql.trans hd))

private lemma closedBall_dist_eq_of_tree {s : BGRWState} {R : ℕ}
    (u v : s.graph.closedBallSet s.pos R) :
    (s.graph.closedBallGraph s.pos R).dist u v = s.graph.dist u.1 v.1 := by
  obtain ⟨p, hp, hpl⟩ := (s.graph.connected_closedBallGraph s.pos R).exists_path_of_dist u v
  obtain ⟨q, hq, hql⟩ := s.isTree.connected.exists_path_of_dist u.1 v.1
  let ι : s.graph.closedBallGraph s.pos R ↪g s.graph := SimpleGraph.Embedding.induce _
  have heq : p.map ι.toHom = q := Subtype.mk.inj
    ((s.isTree.isAcyclic.subsingleton_path u.1 v.1).elim ⟨_, hp.map ι.injective⟩ ⟨_, hq⟩)
  exact hpl.symm.trans (((Walk.length_map _ _).symm.trans (congrArg Walk.length heq)).trans hql)

private lemma mem_closedBallSet_iff_dist_le {s : BGRWState} (R : ℕ) (v : s.verts) :
    v ∈ s.graph.closedBallSet s.pos R ↔ s.graph.dist s.pos v ≤ R := by
  rw [mem_closedBallSet, ← (s.isTree.connected s.pos v).coe_dist_eq_edist, Nat.cast_le]

/-! ### 3. Stateless Tail-Grafting Map `graftState` and Kernel Intertwining -/

private noncomputable def pathBallIso {ℓ : ℕ} {y : BGRWState}
    (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ) :
    PointedIso (pathGraph (ℓ + 1)) (Fin.last ℓ)
      (y.graph.closedBallGraph y.pos ℓ) (y.graph.closedBallRoot y.pos ℓ) :=
  (nonempty_closedBall_pathIso hy).some

private lemma dist_pathBallIso {ℓ : ℕ} {y : BGRWState}
    (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ) (j : Fin (ℓ + 1)) :
    y.graph.dist y.pos (pathBallIso hy j).1 = ℓ - j.1 := by
  have h1 := closedBall_dist_eq_of_tree (y.graph.closedBallRoot y.pos ℓ) (pathBallIso hy j)
  rw [y.graph.closedBallRoot_val y.pos ℓ] at h1
  exact h1.symm.trans ((congrArg
    (fun u ↦ (y.graph.closedBallGraph y.pos ℓ).dist u (pathBallIso hy j))
    (pathBallIso hy).map_root.symm).trans
    (((pathBallIso hy).toIso.dist_eq _ _).trans (pathGraph_dist_last ℓ j)))

private lemma eq_pathBallIso_iff {ℓ : ℕ} {y : BGRWState}
    (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ) (i : Fin (ℓ + 1)) (v : y.verts) :
    v = (pathBallIso hy i).1 ↔ y.graph.dist y.pos v = ℓ - i.1 := by
  refine ⟨fun hv ↦ hv ▸ dist_pathBallIso hy i, fun hd ↦ ?_⟩
  have hi : i.1 < ℓ + 1 := i.2
  let v' : y.graph.closedBallSet y.pos ℓ := ⟨v, (mem_closedBallSet_iff_dist_le ℓ v).mpr (by omega)⟩
  set j := (pathBallIso hy).symm v'
  have hdj : y.graph.dist y.pos v = ℓ - j.1 := by
    have h := dist_pathBallIso hy j; rwa [(pathBallIso hy).apply_symm_apply] at h
  have hj2 : j.1 < ℓ + 1 := j.2
  have hjeq : j = i := Fin.ext (by omega)
  exact congrArg Subtype.val
    ((pathBallIso hy).symm.toIso.injective (hjeq.trans ((pathBallIso hy).symm_apply_apply _).symm))

private noncomputable def tipBridgeIn {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {y : BGRWState}
    (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ) : y.verts :=
  (pathBallIso hy ⟨1, Nat.lt_succ_of_le hℓ⟩).1

private noncomputable def tipBridgeOut {ℓ : ℕ} {y : BGRWState}
    (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ) : y.verts :=
  (pathBallIso hy ⟨0, Nat.zero_lt_succ ℓ⟩).1

private lemma eq_tipBridgeIn_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {y : BGRWState}
    (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ) (v : y.verts) :
    v = tipBridgeIn hℓ hy ↔ y.graph.dist y.pos v = ℓ - 1 :=
  eq_pathBallIso_iff hy ⟨1, Nat.lt_succ_of_le hℓ⟩ v

private lemma eq_tipBridgeOut_iff {ℓ : ℕ} {y : BGRWState}
    (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ) (v : y.verts) :
    v = tipBridgeOut hy ↔ y.graph.dist y.pos v = ℓ :=
  (eq_pathBallIso_iff hy ⟨0, Nat.zero_lt_succ ℓ⟩ v).trans (by simp)

private lemma isTreeCut_tipBridge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {y : BGRWState}
    (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ) :
    y.graph.IsTreeCut (y.graph.closedBallSet y.pos (ℓ - 1))
      (tipBridgeIn hℓ hy) (tipBridgeOut hy) := by
  refine SimpleGraph.isTreeCut_iff.mpr ⟨?_, ?_, ?_, fun a b hab ha hb ↦ ?_⟩
  · rw [mem_closedBallSet_iff_dist_le, (eq_tipBridgeIn_iff hℓ hy _).mp rfl]
  · rw [mem_closedBallSet_iff_dist_le, (eq_tipBridgeOut_iff hy _).mp rfl]; omega
  · exact (pathBallIso hy).map_adj_iff.mpr (pathGraph_adj.mpr (Or.inr rfl))
  · have ha_d := (mem_closedBallSet_iff_dist_le _ a).mp ha
    have hb_gt := mt (mem_closedBallSet_iff_dist_le _ b).mpr hb
    have htri := y.distNat_triangle y.pos.2 a.2 b.2
    have htri2 := y.distNat_triangle y.pos.2 b.2 a.2
    rw [y.distNat_coe y.pos b, y.distNat_coe y.pos a, y.distNat_coe a b,
      SimpleGraph.dist_eq_one_iff_adj.mpr hab] at htri
    rw [y.distNat_coe y.pos a, y.distNat_coe y.pos b, y.distNat_coe b a,
      SimpleGraph.dist_eq_one_iff_adj.mpr hab.symm] at htri2
    exact ⟨(eq_tipBridgeIn_iff hℓ hy a).mpr (by omega), (eq_tipBridgeOut_iff hy b).mpr (by omega)⟩

private noncomputable def rayTipPointedIso {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {y : BGRWState}
    (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ) :
    PointedIso (rayBGRWState.graph.induce (rayTipVerts rayBGRWState ℓ))
      ⟨rayBGRWState.pos, fun ⟨k, hk, h⟩ ↦ by rw [pos_val_rayBGRWState] at h; omega⟩
      (y.graph.induce (y.graph.closedBallSet y.pos (ℓ - 1)))
      ⟨y.pos, by simp⟩ := by
  let iso := pathBallIso hy
  have hray_mem : ∀ v : rayTipVerts rayBGRWState ℓ, v.1.1 / 2 < ℓ ∧ 2 * (v.1.1 / 2) = v.1.1 :=
    fun v ↦ by
      rcases even_of_mem_rayBGRWState v.1.2 with ⟨k, hk⟩
      have hklt : k < ℓ := by_contra fun hge ↦ v.2 ⟨k, by omega, by omega⟩
      exact ⟨by omega, by omega⟩
  let toY : rayTipVerts rayBGRWState ℓ → y.graph.closedBallSet y.pos (ℓ - 1) := fun v ↦
    let j : Fin (ℓ + 1) := ⟨ℓ - v.1.1 / 2, by omega⟩
    ⟨(iso j).1, (mem_closedBallSet_iff_dist_le _ _).mpr
      (by rw [dist_pathBallIso hy j]; have := hray_mem v; dsimp [j]; omega)⟩
  let fromY : y.graph.closedBallSet y.pos (ℓ - 1) → rayTipVerts rayBGRWState ℓ := fun w ↦
    let hwℓ : w.1 ∈ y.graph.closedBallSet y.pos ℓ :=
      (mem_closedBallSet_iff_dist_le ℓ w.1).mpr
        (((mem_closedBallSet_iff_dist_le (ℓ - 1) w.1).mp w.2).trans (by omega))
    let k := ℓ - (iso.symm ⟨w.1, hwℓ⟩).1
    ⟨⟨2 * k, even_mem_rayBGRWState k⟩, fun ⟨q, hq1, hq2⟩ ↦ by
      set jw := iso.symm ⟨w.1, hwℓ⟩
      have hd : y.graph.dist y.pos w.1 = ℓ - jw.1 := by
        have h := dist_pathBallIso hy jw; rwa [show pathBallIso hy = iso from rfl,
          iso.apply_symm_apply] at h
      have hle := (mem_closedBallSet_iff_dist_le (ℓ - 1) w.1).mp w.2
      have hkeq : k = ℓ - jw.1 := rfl
      have hj2 : jw.1 < ℓ + 1 := jw.2
      dsimp only at hq2; omega⟩
  have hleft : Function.LeftInverse fromY toY := fun v ↦ by
    have hv := hray_mem v; apply Subtype.ext; apply Subtype.ext
    dsimp only [fromY, toY]; simp only [iso.symm_apply_apply]; omega
  have hright : Function.RightInverse fromY toY := fun w ↦ by
    apply Subtype.ext; dsimp only [toY, fromY]
    have hwℓ : w.1 ∈ y.graph.closedBallSet y.pos ℓ :=
      (mem_closedBallSet_iff_dist_le ℓ w.1).mpr
        (((mem_closedBallSet_iff_dist_le (ℓ - 1) w.1).mp w.2).trans (by omega))
    set jw := iso.symm ⟨w.1, hwℓ⟩
    have hj2 : jw.1 < ℓ + 1 := jw.2
    have hfin : (⟨ℓ - (2 * (ℓ - jw.1)) / 2, by omega⟩ : Fin (ℓ + 1)) = jw :=
      Fin.ext (by dsimp only; omega)
    exact congrArg Subtype.val ((congrArg iso hfin).trans (iso.apply_symm_apply ⟨w.1, hwℓ⟩))
  exact
    { toIso :=
        { toEquiv := ⟨toY, fromY, hleft, hright⟩
          map_rel_iff' := fun {a b} ↦ by
            have ha := hray_mem a; have hb := hray_mem b
            change y.graph.Adj (iso ⟨ℓ - a.1.1 / 2, by omega⟩).1 (iso ⟨ℓ - b.1.1 / 2, by omega⟩).1 ↔
              rayBGRWState.graph.Adj a.1 b.1
            rw [← closedBallGraph_adj, iso.map_adj_iff, pathGraph_adj,
              ← rayBGRWState.adjNat_coe a.1 b.1, adjNat_rayBGRWState]
            simp only [even_of_mem_rayBGRWState a.1.2, even_of_mem_rayBGRWState b.1.2, true_and]
            omega }
      map_root' := Subtype.ext <| by
        dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk, toY]
        have hfin : (⟨ℓ - rayBGRWState.pos.1 / 2, by omega⟩ : Fin (ℓ + 1)) = Fin.last ℓ :=
          Fin.ext (by dsimp only; rw [pos_val_rayBGRWState, Fin.val_last]; omega)
        exact congrArg Subtype.val ((congrArg iso hfin).trans iso.map_root) }

private lemma rayTipPointedIso_end {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {y : BGRWState}
    (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ) :
    (rayTipPointedIso hℓ hy
      ⟨⟨2 * (ℓ - 1), even_mem_rayBGRWState (ℓ - 1)⟩,
        fun ⟨k, hk, h⟩ ↦ by dsimp only at h; omega⟩).1 = tipBridgeIn hℓ hy := by
  change (pathBallIso hy ⟨ℓ - (2 * (ℓ - 1)) / 2, _⟩).1 =
    (pathBallIso hy ⟨1, Nat.lt_succ_of_le hℓ⟩).1
  exact congrArg Subtype.val (congrArg (pathBallIso hy) (Fin.ext (by dsimp only; omega)))

private lemma attachTree_isLocallyFinite {I₁ I₂ : Type*} {T₁ : SimpleGraph I₁}
    {T₂ : SimpleGraph I₂} (h₁ : T₁.IsLocallyFinite) (h₂ : T₂.IsLocallyFinite) (a : I₁) (b : I₂) :
    (SimpleGraph.attachTree T₁ T₂ a b).IsLocallyFinite := by
  rintro (x | y)
  · refine (((h₁ x).image Sum.inl).union (Set.finite_singleton (.inr b))).subset fun z hz ↦ ?_
    rcases z with x' | y'
    exacts [Or.inl ⟨x', hz, rfl⟩, Or.inr (mem_singleton_iff.mpr (congrArg Sum.inr hz.2))]
  · refine (((h₂ y).image Sum.inr).union (Set.finite_singleton (.inl a))).subset fun z hz ↦ ?_
    rcases z with x' | y'
    exacts [Or.inr (mem_singleton_iff.mpr (congrArg Sum.inl hz.2)), Or.inl ⟨y', hz, rfl⟩]

private noncomputable def graftGraph {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r < ℓ) {y s₂ : BGRWState}
    (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ) (hs₂ : GoodRayState ℓ r s₂) :
    SimpleGraph ((rayTipVerts s₂ ℓ) ⊕ ((y.graph.closedBallSet y.pos (ℓ - 1))ᶜ : Set y.verts)) :=
  SimpleGraph.attachTree (s₂.graph.induce (rayTipVerts s₂ ℓ))
    (y.graph.induce (y.graph.closedBallSet y.pos (ℓ - 1))ᶜ)
    ⟨⟨2 * (ℓ - 1), hs₂.1 (ℓ - 1) (by omega)⟩, fun ⟨k, hk, h⟩ ↦ by dsimp only at h; omega⟩
    ⟨tipBridgeOut hy, (isTreeCut_tipBridge (by omega) hy).v_notMem⟩

private lemma isTree_graftGraph {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r < ℓ) {y s₂ : BGRWState}
    (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ) (hs₂ : GoodRayState ℓ r s₂) :
    (graftGraph hr hrℓ hy hs₂).IsTree :=
  SimpleGraph.isTree_attachTree ((isTreeCut_rayTipVerts hs₂ (by omega)).isTree_left s₂.isTree)
    ((isTreeCut_tipBridge (by omega) hy).isTree_right y.isTree) _ _

private lemma isLocallyFinite_graftGraph {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r < ℓ) {y s₂ : BGRWState}
    (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ) (hs₂ : GoodRayState ℓ r s₂) :
    (graftGraph hr hrℓ hy hs₂).IsLocallyFinite :=
  attachTree_isLocallyFinite (s₂.locallyFinite.induce _) (y.locallyFinite.induce _) _ _

private lemma pos_mem_rayTipVerts {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r < ℓ) {s₂ : BGRWState}
    (hs₂ : GoodRayState ℓ r s₂) : s₂.pos ∈ rayTipVerts s₂ ℓ :=
  fun ⟨k, hk, heq⟩ ↦ hs₂.2.2.2 k (by omega) (s₂.posNat_def.symm.trans heq)

/-- Stateless tail-grafting map combining the `ℓ`-ball prefix of `s₂` with the outside of the
`(ℓ - 1)`-ball of `z` whenever `1 ≤ r < ℓ`, `treeBall ℓ z = pathTreeClass ℓ`, and
`GoodRayState ℓ r s₂`, and returning `z` otherwise. -/
noncomputable def graftState (ℓ r : ℕ) (z : RootedTreeClass) (s₂ : BGRWState) :
    RootedTreeClass := by
  classical
  exact if h : 1 ≤ r ∧ r < ℓ ∧ treeBall ℓ z = pathTreeClass ℓ ∧ GoodRayState ℓ r s₂ then
    have hy : treeBall ℓ (repBGRWState z).toTreeClass = pathTreeClass ℓ := by
      rw [repBGRWState_toTreeClass]; exact h.2.2.1
    mkTreeClass (graftGraph h.1 h.2.1 hy h.2.2.2) (isTree_graftGraph h.1 h.2.1 hy h.2.2.2)
      (isLocallyFinite_graftGraph h.1 h.2.1 hy h.2.2.2)
      (.inl ⟨s₂.pos, pos_mem_rayTipVerts h.1 h.2.1 h.2.2.2⟩)
  else z

private lemma graftState_of_good {ℓ r : ℕ} {z : RootedTreeClass} {s₂ : BGRWState}
    (hr : 1 ≤ r) (hrℓ : r < ℓ) (hz : treeBall ℓ z = pathTreeClass ℓ) (hs₂ : GoodRayState ℓ r s₂) :
    graftState ℓ r z s₂ =
      mkTreeClass (graftGraph hr hrℓ (by rw [repBGRWState_toTreeClass]; exact hz) hs₂)
        (isTree_graftGraph hr hrℓ (by rw [repBGRWState_toTreeClass]; exact hz) hs₂)
        (isLocallyFinite_graftGraph hr hrℓ (by rw [repBGRWState_toTreeClass]; exact hz) hs₂)
        (.inl ⟨s₂.pos, pos_mem_rayTipVerts hr hrℓ hs₂⟩) := by
  dsimp only [graftState]; split_ifs with h
  exacts [rfl, (h ⟨hr, hrℓ, hz, hs₂⟩).elim]

lemma graftState_rayBGRWState {ℓ r : ℕ} {z : RootedTreeClass}
    (hr : 1 ≤ r) (hrℓ : r < ℓ) (hz : treeBall ℓ z = pathTreeClass ℓ) :
    graftState ℓ r z rayBGRWState = z := by
  have hg : GoodRayState ℓ r rayBGRWState := goodRayState_rayBGRWState ℓ r
  rw [graftState_of_good hr hrℓ hz hg]
  have hℓ : 1 ≤ ℓ := by omega
  set y := repBGRWState z
  have hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ := by rw [repBGRWState_toTreeClass]; exact hz
  let tipIso := rayTipPointedIso hℓ hy
  have hend : tipIso.toIso
      ⟨⟨2 * (ℓ - 1), hg.1 (ℓ - 1) (by omega)⟩, fun ⟨k, hk, h⟩ ↦ by dsimp only at h; omega⟩ =
      ⟨tipBridgeIn hℓ hy, (isTreeCut_tipBridge hℓ hy).u_mem⟩ :=
    Subtype.ext (rayTipPointedIso_end hℓ hy)
  let cIso := SimpleGraph.attachTreeCongr
    (T₂ := y.graph.induce (y.graph.closedBallSet y.pos (ℓ - 1))ᶜ)
    (T₂' := y.graph.induce (y.graph.closedBallSet y.pos (ℓ - 1))ᶜ)
    (b := ⟨tipBridgeOut hy, (isTreeCut_tipBridge hℓ hy).v_notMem⟩)
    (b' := ⟨tipBridgeOut hy, (isTreeCut_tipBridge hℓ hy).v_notMem⟩)
    tipIso.toIso SimpleGraph.Iso.refl hend rfl
  let fullIso : PointedIso (graftGraph hr hrℓ hy hg)
      (.inl ⟨rayBGRWState.pos, pos_mem_rayTipVerts hr hrℓ hg⟩) y.graph y.pos :=
    { toIso := cIso.trans (isTreeCut_tipBridge hℓ hy).attachTreeIso
      map_root' := by
        change (isTreeCut_tipBridge hℓ hy).attachTreeIso (.inl (tipIso _)) = y.pos
        rw [tipIso.map_root]; rfl }
  refine (mkTreeClass_eq_of_pointedIso _ y.isTree _ y.locallyFinite fullIso).trans ?_
  rw [← BGRWState.toTreeClass_def y]; exact repBGRWState_toTreeClass z

private def liftWalkInduce {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ S),
      (G.induce S).Walk ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons h q, hp => .cons (induce_adj.mpr h) (liftWalkInduce q fun z hz ↦ hp z (.tail _ hz))

private lemma liftWalkInduce_length {V : Type*} {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ S) : (liftWalkInduce p hp).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ (ih _)

private noncomputable def closedBallPointedIsoOfSubset {V : Type*} {G : SimpleGraph V}
    {S : Set V} {o : V} (ho : o ∈ S) {R : ℕ} (hsub : G.closedBallSet o R ⊆ S) :
    PointedIso ((G.induce S).closedBallGraph ⟨o, ho⟩ R) ((G.induce S).closedBallRoot ⟨o, ho⟩ R)
      (G.closedBallGraph o R) (G.closedBallRoot o R) := by
  classical
  have hmem_ind : ∀ v : G.closedBallSet o R,
      (⟨v.1, hsub v.2⟩ : S) ∈ (G.induce S).closedBallSet ⟨o, ho⟩ R := fun v ↦ by
    have hed : G.edist o v.1 ≤ R := v.2
    rw [mem_closedBallSet]
    rw [SimpleGraph.edist_eq_sInf] at hed
    have hlt : sInf {d : ℕ∞ | ∃ p : G.Walk o v.1, (p.length : ℕ∞) = d} < ((R + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt hed (Nat.cast_lt.mpr (Nat.lt_succ_self R))
    obtain ⟨d, ⟨p, rfl⟩, hdlt⟩ := sInf_lt_iff.mp hlt
    have hplen : p.length ≤ R := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hdlt)
    have hpS : ∀ z ∈ p.support, z ∈ S := fun z hz ↦ hsub <| by
      rw [mem_closedBallSet]
      exact (SimpleGraph.edist_le (p.takeUntil z hz)).trans
        (Nat.cast_le.mpr ((p.length_takeUntil_le_length hz).trans hplen))
    exact (SimpleGraph.edist_le (liftWalkInduce p hpS)).trans
      (by rw [liftWalkInduce_length]; exact Nat.cast_le.mpr hplen)
  have hmem_G : ∀ u : (G.induce S).closedBallSet ⟨o, ho⟩ R, u.1.1 ∈ G.closedBallSet o R :=
    fun u ↦ ((SimpleGraph.Embedding.induce S).toHom.edist_le ⟨o, ho⟩ u.1).trans u.2
  exact { toIso := { toEquiv := ⟨fun u ↦ ⟨u.1.1, hmem_G u⟩, fun v ↦ ⟨⟨v.1, hsub v.2⟩, hmem_ind v⟩,
            fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩, map_rel_iff' := .rfl },
          map_root' := rfl }

lemma treeBall_graftState_eq {ℓ r : ℕ} {z : RootedTreeClass} {s₂ : BGRWState}
    (hr : 1 ≤ r) (hrℓ : r < ℓ) (hz : treeBall ℓ z = pathTreeClass ℓ) (hs₂ : GoodRayState ℓ r s₂) :
    treeBall r (graftState ℓ r z s₂) = treeBall r s₂.toTreeClass := by
  classical
  rw [graftState_of_good hr hrℓ hz hs₂, BGRWState.toTreeClass_def s₂, treeBall_mkTreeClass,
    treeBall_mkTreeClass]
  set y := repBGRWState z
  have hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ := (repBGRWState_toTreeClass z).symm ▸ hz
  have hℓ : 1 ≤ ℓ := by omega
  let G := graftGraph hr hrℓ hy hs₂
  let rootG : (rayTipVerts s₂ ℓ) ⊕ ((y.graph.closedBallSet y.pos (ℓ - 1))ᶜ : Set y.verts) :=
    .inl ⟨s₂.pos, pos_mem_rayTipVerts hr hrℓ hs₂⟩
  let dst : ((y.graph.closedBallSet y.pos (ℓ - 1))ᶜ : Set y.verts) → s₂.verts :=
    fun w ↦ ⟨2 * (ℓ + y.graph.dist (tipBridgeOut hy) w.1), hs₂.1 _ (by omega)⟩
  have hcross_dst : s₂.adjNat (2 * (ℓ - 1)) (dst ⟨tipBridgeOut hy,
      (isTreeCut_tipBridge hℓ hy).v_notMem⟩).1 := by
    change s₂.adjNat (2 * (ℓ - 1)) (2 * (ℓ + y.graph.dist (tipBridgeOut hy) (tipBridgeOut hy)))
    rw [SimpleGraph.dist_self, add_zero, show ℓ = (ℓ - 1) + 1 by omega]
    exact hs₂.2.1 (ℓ - 1) (by omega)
  let foldHom : G →g s₂.graph :=
    { toFun := Sum.elim (fun v ↦ v.1) dst
      map_rel' := by
        rintro (a | w₁) (b | w₂) hadj
        · exact hadj
        · rcases hadj with ⟨rfl, rfl⟩; exact (s₂.adjNat_coe _ _).mp hcross_dst
        · rcases hadj with ⟨rfl, rfl⟩
          exact (s₂.adjNat_coe _ _).mp (BGRWState.adjNat_symm hcross_dst)
        · refine (s₂.adjNat_coe (dst w₁) (dst w₂)).mp ?_
          change s₂.adjNat (2 * (ℓ + y.graph.dist (tipBridgeOut hy) w₁.1))
            (2 * (ℓ + y.graph.dist (tipBridgeOut hy) w₂.1))
          rcases y.isTree.dist_eq_dist_add_one_of_adj (tipBridgeOut hy)
              (show y.graph.Adj w₁.1 w₂.1 from hadj) with h1 | h2
          · rw [h1, show ℓ + (y.graph.dist (tipBridgeOut hy) w₂.1 + 1) =
                (ℓ + y.graph.dist (tipBridgeOut hy) w₂.1) + 1 by omega]
            exact BGRWState.adjNat_symm (hs₂.2.1 _ (by omega))
          · rw [h2, show ℓ + (y.graph.dist (tipBridgeOut hy) w₁.1 + 1) =
                (ℓ + y.graph.dist (tipBridgeOut hy) w₁.1) + 1 by omega]
            exact hs₂.2.1 _ (by omega) }
  let S₁ : Set ((rayTipVerts s₂ ℓ) ⊕ ((y.graph.closedBallSet y.pos (ℓ - 1))ᶜ : Set y.verts)) :=
    {x | ∀ w, x = .inr w → w.1 = tipBridgeOut hy}
  have hsub₁ : G.closedBallSet rootG r ⊆ S₁ := by
    rintro (a | w) hx _ h; · cases h
    cases h; by_contra hne
    have hd_pos : 1 ≤ y.graph.dist (tipBridgeOut hy) w.1 := by_contra fun h0 ↦
      hne ((y.isTree.connected (tipBridgeOut hy) w.1).dist_eq_zero_iff.mp (by omega)).symm
    have hed : s₂.graph.edist s₂.pos (dst w) ≤ r := (foldHom.edist_le rootG (.inr w)).trans hx
    rw [← (s₂.isTree.connected _ _).coe_dist_eq_edist, Nat.cast_le, ← s₂.distNat_coe,
      ← s₂.posNat_def] at hed
    change s₂.distNat s₂.posNat (2 * (ℓ + y.graph.dist (tipBridgeOut hy) w.1)) ≤ r at hed
    have := distNat_goodRayState_ge hs₂ (k := ℓ + y.graph.dist (tipBridgeOut hy) w.1) (by omega)
    omega
  have hsub₂ : s₂.graph.closedBallSet s₂.pos r ⊆ rayTipVerts s₂ (ℓ + 1) := by
    rintro v hv ⟨k, hk, hvk⟩
    rw [mem_closedBallSet_iff_dist_le, ← s₂.distNat_coe, ← s₂.posNat_def, hvk] at hv
    have := distNat_goodRayState_ge hs₂ (k := k) (by omega); omega
  let midIso : PointedIso (G.induce S₁) ⟨rootG, fun _ h ↦ (Sum.inl_ne_inr h).elim⟩
      (s₂.graph.induce (rayTipVerts s₂ (ℓ + 1)))
      ⟨s₂.pos, fun ⟨k, hk, h⟩ ↦ hs₂.2.2.2 k (by omega) (s₂.posNat_def.symm.trans h)⟩ :=
    { toIso :=
        { toEquiv :=
            { toFun := fun x ↦ match x with
                | ⟨.inl u, _⟩ => ⟨u.1, fun ⟨k, hk, h⟩ ↦ u.2 ⟨k, by omega, h⟩⟩
                | ⟨.inr _, _⟩ =>
                  ⟨⟨2 * ℓ, hs₂.1 ℓ (by omega)⟩, fun ⟨k, hk, h⟩ ↦ by dsimp only at h; omega⟩
              invFun := fun v ↦
                if hv : v.1 ∈ rayTipVerts s₂ ℓ then
                  ⟨.inl ⟨v.1, hv⟩, fun _ h ↦ (Sum.inl_ne_inr h).elim⟩
                else ⟨.inr ⟨tipBridgeOut hy, (isTreeCut_tipBridge hℓ hy).v_notMem⟩,
                  fun _ h ↦ (congrArg Subtype.val (Sum.inr.inj h)).symm⟩
              left_inv := by
                rintro ⟨u | w, hx⟩; · simp [u.2]
                have hnot : (⟨2 * ℓ, hs₂.1 ℓ (by omega)⟩ : s₂.verts) ∉ rayTipVerts s₂ ℓ :=
                  fun h ↦ h ⟨ℓ, le_rfl, rfl⟩
                simp only [hnot, ↓reduceDIte]
                exact Subtype.ext (congrArg Sum.inr (Subtype.ext (hx w rfl).symm))
              right_inv := fun v ↦ by
                by_cases hv : v.1 ∈ rayTipVerts s₂ ℓ; · simp [hv]
                simp only [hv, ↓reduceDIte]; rcases not_not.mp hv with ⟨k, hk1, hk2⟩
                have hklt : k < ℓ + 1 := by_contra fun hge ↦ v.2 ⟨k, by omega, hk2⟩
                exact Subtype.ext (Subtype.ext (by rw [hk2, show k = ℓ by omega])) }
          map_rel_iff' := by
            have hend_adj : ∀ a : rayTipVerts s₂ ℓ,
                s₂.graph.Adj a.1 ⟨2 * ℓ, hs₂.1 ℓ (by omega)⟩ ↔
                a = ⟨⟨2 * (ℓ - 1), hs₂.1 (ℓ - 1) (by omega)⟩,
                  fun ⟨k, hk, h⟩ ↦ by dsimp only at h; omega⟩ := fun a ↦ by
              simp only [← s₂.adjNat_coe, Subtype.ext_iff]
              refine ⟨fun hadj ↦ ?_, fun ha ↦ ?_⟩
              · rcases (hs₂.2.2.1 ℓ (by omega) a.1.1).mp (BGRWState.adjNat_symm hadj) with h | h
                exacts [h, (a.2 ⟨ℓ + 1, by omega, h⟩).elim]
              · rw [ha]; have h := hs₂.2.1 (ℓ - 1) (by omega)
                rwa [show ℓ - 1 + 1 = ℓ by omega] at h
            rintro ⟨a | w₁, h₁⟩ ⟨b | w₂, h₂⟩
            · exact Iff.rfl
            · exact (hend_adj a).trans (and_iff_left (Subtype.ext (h₂ w₂ rfl))).symm
            · exact (s₂.graph.adj_comm _ _).trans
                ((hend_adj b).trans (and_iff_right (Subtype.ext (h₁ w₁ rfl))).symm)
            · have hw₁₂ : w₁.1 = w₂.1 := (h₁ w₁ rfl).trans (h₂ w₂ rfl).symm
              refine ⟨fun h ↦ (s₂.graph.loopless.irrefl _ h).elim, fun h ↦ False.elim ?_⟩
              change y.graph.Adj w₁.1 w₂.1 at h
              rw [hw₁₂] at h; exact y.graph.loopless.irrefl _ h }
      map_root' := rfl }
  exact mkTreeClass_eq_of_pointedIso _ _ _ _
    ((closedBallPointedIsoOfSubset (fun _ h ↦ (Sum.inl_ne_inr h).elim) hsub₁).symm.trans
      ((midIso.restrictClosedBall r).trans (closedBallPointedIsoOfSubset _ hsub₂)))

private lemma walk_graftGraph_dist_bound {ℓ r : ℕ} {hr : 1 ≤ r} {hrℓ : r < ℓ} {y s₂ : BGRWState}
    {hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ} {hs₂ : GoodRayState ℓ r s₂} :
    let f : (rayTipVerts s₂ ℓ) ⊕ ((y.graph.closedBallSet y.pos (ℓ - 1))ᶜ : Set y.verts) → ℕ :=
      Sum.elim (fun _ ↦ ℓ) (fun w ↦ y.graph.dist y.pos w.1)
    ∀ {a b} (p : (graftGraph hr hrℓ hy hs₂).Walk a b), f b ≤ f a + p.length := by
  intro f a b p; induction p with
  | nil => simp
  | @cons u v c hadj q ih =>
    have hstep : f v ≤ f u + 1 := by
      rcases u with x | w₁ <;> rcases v with x' | w₂
      · dsimp [f]; omega
      · rcases hadj with ⟨_, rfl⟩; dsimp [f]; rw [(eq_tipBridgeOut_iff hy _).mp rfl]; omega
      · dsimp [f]; have := mt (mem_closedBallSet_iff_dist_le (ℓ - 1) w₁.1).mpr w₁.2; omega
      · dsimp [f]
        have htri := y.distNat_triangle y.pos.2 w₁.1.2 w₂.1.2
        rw [y.distNat_coe y.pos w₂.1, y.distNat_coe y.pos w₁.1, y.distNat_coe w₁.1 w₂.1,
          SimpleGraph.dist_eq_one_iff_adj.mpr (show y.graph.Adj w₁.1 w₂.1 from hadj)] at htri; omega
    rw [Walk.length_cons]; omega

private lemma treeBall_graftState_congr (ℓ r R : ℕ) (s₂ : BGRWState)
    {z₁ z₂ : RootedTreeClass} (hball : treeBall (ℓ + R) z₁ = treeBall (ℓ + R) z₂) :
    treeBall R (graftState ℓ r z₁ s₂) = treeBall R (graftState ℓ r z₂ s₂) := by
  classical
  have hbℓ : treeBall ℓ z₁ = treeBall ℓ z₂ := by
    rw [← treeBall_treeBall (Nat.le_add_right ℓ R) z₁,
      ← treeBall_treeBall (Nat.le_add_right ℓ R) z₂, hball]
  by_cases hcond : 1 ≤ r ∧ r < ℓ ∧ treeBall ℓ z₁ = pathTreeClass ℓ ∧ GoodRayState ℓ r s₂
  · obtain ⟨hr, hrℓ, hz₁, hs₂⟩ := hcond
    have hz₂ : treeBall ℓ z₂ = pathTreeClass ℓ := hbℓ ▸ hz₁
    rw [graftState_of_good hr hrℓ hz₁ hs₂, graftState_of_good hr hrℓ hz₂ hs₂,
      treeBall_mkTreeClass, treeBall_mkTreeClass]
    set y₁ := repBGRWState z₁; set y₂ := repBGRWState z₂
    have hy₁ : treeBall ℓ y₁.toTreeClass = pathTreeClass ℓ :=
      (repBGRWState_toTreeClass z₁).symm ▸ hz₁
    have hy₂ : treeBall ℓ y₂.toTreeClass = pathTreeClass ℓ :=
      (repBGRWState_toTreeClass z₂).symm ▸ hz₂
    have hy_ball : treeBall (ℓ + R) y₁.toTreeClass = treeBall (ℓ + R) y₂.toTreeClass := by
      rwa [repBGRWState_toTreeClass, repBGRWState_toTreeClass]
    let E := (nonempty_closedBall_pointedIso hy_ball).some
    have hEdist : ∀ u : y₁.graph.closedBallSet y₁.pos (ℓ + R),
        y₂.graph.dist y₂.pos (E u).1 = y₁.graph.dist y₁.pos u.1 := fun u ↦ by
      have h1 := closedBall_dist_eq_of_tree (y₂.graph.closedBallRoot y₂.pos (ℓ + R)) (E u)
      have h2 := closedBall_dist_eq_of_tree (y₁.graph.closedBallRoot y₁.pos (ℓ + R)) u
      rw [y₂.graph.closedBallRoot_val] at h1; rw [y₁.graph.closedBallRoot_val] at h2
      exact h1.symm.trans ((congrArg
        (fun q ↦ (y₂.graph.closedBallGraph y₂.pos (ℓ + R)).dist q (E u)) E.map_root.symm).trans
        ((E.toIso.dist_eq _ _).trans h2))
    have hsub_aux : ∀ {y : BGRWState} (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ),
        (graftGraph hr hrℓ hy hs₂).closedBallSet
          (.inl ⟨s₂.pos, pos_mem_rayTipVerts hr hrℓ hs₂⟩) R ⊆
          {x | ∀ w, x = .inr w → w.1 ∈ y.graph.closedBallSet y.pos (ℓ + R)} := by
      rintro y hy (a | w) hx _ h; · cases h
      cases h; rw [mem_closedBallSet_iff_dist_le]
      let rt : (rayTipVerts s₂ ℓ) ⊕ ((y.graph.closedBallSet y.pos (ℓ - 1))ᶜ : Set y.verts) :=
        .inl ⟨s₂.pos, pos_mem_rayTipVerts hr hrℓ hs₂⟩
      obtain ⟨p, hp⟩ := (isTree_graftGraph hr hrℓ hy hs₂).connected.exists_walk_length_eq_dist
        rt (.inr w)
      have hle : (graftGraph hr hrℓ hy hs₂).dist rt (.inr w) ≤ R := by
        rwa [mem_closedBallSet,
          ← ((isTree_graftGraph hr hrℓ hy hs₂).connected rt (.inr w)).coe_dist_eq_edist,
          Nat.cast_le] at hx
      have hbd := walk_graftGraph_dist_bound p
      dsimp only [rt, Sum.elim_inl, Sum.elim_inr] at hbd; omega
    let mapR₁ : ∀ w : ((y₁.graph.closedBallSet y₁.pos (ℓ - 1))ᶜ : Set y₁.verts),
        w.1 ∈ y₁.graph.closedBallSet y₁.pos (ℓ + R) →
        ((y₂.graph.closedBallSet y₂.pos (ℓ - 1))ᶜ : Set y₂.verts) := fun w hw ↦
      ⟨(E ⟨w.1, hw⟩).1, fun hm ↦ w.2 ((mem_closedBallSet_iff_dist_le _ _).mpr
        (by rw [← hEdist ⟨w.1, hw⟩]; exact (mem_closedBallSet_iff_dist_le _ _).mp hm))⟩
    let mapR₂ : ∀ w : ((y₂.graph.closedBallSet y₂.pos (ℓ - 1))ᶜ : Set y₂.verts),
        w.1 ∈ y₂.graph.closedBallSet y₂.pos (ℓ + R) →
        ((y₁.graph.closedBallSet y₁.pos (ℓ - 1))ᶜ : Set y₁.verts) := fun w hw ↦
      ⟨(E.symm ⟨w.1, hw⟩).1, fun hm ↦ w.2 ((mem_closedBallSet_iff_dist_le _ _).mpr (by
        have hd := hEdist (E.symm ⟨w.1, hw⟩); rw [E.apply_symm_apply] at hd
        exact hd.trans_le ((mem_closedBallSet_iff_dist_le _ _).mp hm)))⟩
    have hout_iff : ∀ (w : ((y₁.graph.closedBallSet y₁.pos (ℓ - 1))ᶜ : Set y₁.verts))
        (hw : w.1 ∈ y₁.graph.closedBallSet y₁.pos (ℓ + R)),
        (mapR₁ w hw).1 = tipBridgeOut hy₂ ↔ w.1 = tipBridgeOut hy₁ := fun w hw ↦ by
      rw [eq_tipBridgeOut_iff hy₂, eq_tipBridgeOut_iff hy₁]
      change y₂.graph.dist y₂.pos (E ⟨w.1, hw⟩).1 = ℓ ↔ y₁.graph.dist y₁.pos w.1 = ℓ
      rw [hEdist ⟨w.1, hw⟩]
    let T₁ : Set ((rayTipVerts s₂ ℓ) ⊕ ((y₁.graph.closedBallSet y₁.pos (ℓ - 1))ᶜ : Set y₁.verts)) :=
      {x | ∀ w, x = .inr w → w.1 ∈ y₁.graph.closedBallSet y₁.pos (ℓ + R)}
    let T₂ : Set ((rayTipVerts s₂ ℓ) ⊕ ((y₂.graph.closedBallSet y₂.pos (ℓ - 1))ᶜ : Set y₂.verts)) :=
      {x | ∀ w, x = .inr w → w.1 ∈ y₂.graph.closedBallSet y₂.pos (ℓ + R)}
    let isoT : PointedIso ((graftGraph hr hrℓ hy₁ hs₂).induce T₁)
        ⟨.inl ⟨s₂.pos, pos_mem_rayTipVerts hr hrℓ hs₂⟩, fun _ h ↦ (Sum.inl_ne_inr h).elim⟩
        ((graftGraph hr hrℓ hy₂ hs₂).induce T₂)
        ⟨.inl ⟨s₂.pos, pos_mem_rayTipVerts hr hrℓ hs₂⟩, fun _ h ↦ (Sum.inl_ne_inr h).elim⟩ :=
      { toIso :=
          { toEquiv :=
              { toFun := fun x ↦ match x with
                  | ⟨.inl a, _⟩ => ⟨.inl a, fun _ h ↦ (Sum.inl_ne_inr h).elim⟩
                  | ⟨.inr w, hx⟩ => ⟨.inr (mapR₁ w (hx w rfl)),
                      fun _ h ↦ by cases Sum.inr.inj h; exact (E ⟨w.1, hx w rfl⟩).2⟩
                invFun := fun x ↦ match x with
                  | ⟨.inl a, _⟩ => ⟨.inl a, fun _ h ↦ (Sum.inl_ne_inr h).elim⟩
                  | ⟨.inr w, hx⟩ => ⟨.inr (mapR₂ w (hx w rfl)),
                      fun _ h ↦ by cases Sum.inr.inj h; exact (E.symm ⟨w.1, hx w rfl⟩).2⟩
                left_inv := by
                  rintro ⟨a | w, hx⟩; · rfl
                  exact Subtype.ext (congrArg Sum.inr (Subtype.ext (congrArg
                    (fun q : y₁.graph.closedBallSet y₁.pos (ℓ + R) ↦ q.1)
                    (E.symm_apply_apply ⟨w.1, hx w rfl⟩))))
                right_inv := by
                  rintro ⟨a | w, hx⟩; · rfl
                  exact Subtype.ext (congrArg Sum.inr (Subtype.ext (congrArg
                    (fun q : y₂.graph.closedBallSet y₂.pos (ℓ + R) ↦ q.1)
                    (E.apply_symm_apply ⟨w.1, hx w rfl⟩)))) }
            map_rel_iff' := by
              have hne₁ := (isTreeCut_tipBridge (by omega) hy₁).v_notMem
              rintro ⟨a | w₁, h₁⟩ ⟨b | w₂, h₂⟩
              · exact Iff.rfl
              · exact and_congr_right fun _ ↦ Subtype.ext_iff.trans ((hout_iff w₂ (h₂ w₂ rfl)).trans
                  (Subtype.ext_iff (a1 := w₂) (a2 := ⟨tipBridgeOut hy₁, hne₁⟩)).symm)
              · exact and_congr_left fun _ ↦ Subtype.ext_iff.trans ((hout_iff w₁ (h₁ w₁ rfl)).trans
                  (Subtype.ext_iff (a1 := w₁) (a2 := ⟨tipBridgeOut hy₁, hne₁⟩)).symm)
              · exact E.map_adj_iff }
        map_root' := rfl }
    exact mkTreeClass_eq_of_pointedIso _ _ _ _
      ((closedBallPointedIsoOfSubset (fun _ h ↦ (Sum.inl_ne_inr h).elim) (hsub_aux hy₁)).symm.trans
        ((isoT.restrictClosedBall R).trans
          (closedBallPointedIsoOfSubset (fun _ h ↦ (Sum.inl_ne_inr h).elim) (hsub_aux hy₂))))
  · have hcond₂ : ¬(1 ≤ r ∧ r < ℓ ∧ treeBall ℓ z₂ = pathTreeClass ℓ ∧ GoodRayState ℓ r s₂) :=
      fun h₂ ↦ hcond ⟨h₂.1, h₂.2.1, hbℓ.trans h₂.2.2.1, h₂.2.2.2⟩
    have hg1 : graftState ℓ r z₁ s₂ = z₁ := by
      dsimp only [graftState]; exact dite_eq_right_iff.mpr fun h₁ ↦ (hcond h₁).elim
    have hg2 : graftState ℓ r z₂ s₂ = z₂ := by
      dsimp only [graftState]; exact dite_eq_right_iff.mpr fun h₂ ↦ (hcond₂ h₂).elim
    rw [hg1, hg2, ← treeBall_treeBall (Nat.le_add_left R ℓ) z₁,
      ← treeBall_treeBall (Nat.le_add_left R ℓ) z₂, hball]

lemma continuous_graftState (ℓ r : ℕ) (s₂ : BGRWState) :
    Continuous (fun z ↦ graftState ℓ r z s₂) := by
  refine continuous_iff_continuousAt.mpr fun z₁ ↦
    ((hasBasis_nhds_paperLocalDist z₁).tendsto_iff
      (hasBasis_nhds_paperLocalDist (graftState ℓ r z₁ s₂))).mpr fun ε hε ↦ ?_
  obtain ⟨R, hR⟩ := exists_nat_gt ε⁻¹
  have hR_lt : 1 / (1 + (R : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have := (inv_lt_iff_one_lt_mul₀' hε).mp hR; linarith
  refine ⟨1 / (1 + ((ℓ + R : ℕ) : ℝ)), by positivity, fun z₂ hz₂ ↦ ?_⟩
  exact (paperLocalDist_le_inv_iff.mpr (treeBall_eq_iff.mp (treeBall_graftState_congr ℓ r R s₂
    (treeBall_eq_iff.mpr (paperLocalDist_le_inv_iff.mp hz₂.le))))).trans_lt hR_lt

private def graftCode {ℓ : ℕ} {y s₂ : BGRWState} :
    (rayTipVerts s₂ ℓ) ⊕ ((y.graph.closedBallSet y.pos (ℓ - 1))ᶜ : Set y.verts) → ℕ
  | .inl u => 4 * u.1.1
  | .inr w => 4 * w.1.1 + 2

private lemma graftCode_injective {ℓ : ℕ} {y s₂ : BGRWState} :
    Function.Injective (@graftCode ℓ y s₂) := by
  rintro (u₁ | w₁) (u₂ | w₂) h <;> dsimp only [graftCode] at h
  · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (by omega)))
  · omega
  · omega
  · exact congrArg Sum.inr (Subtype.ext (Subtype.ext (by omega)))

private noncomputable def graftCodeEquiv {ℓ : ℕ} {y s₂ : BGRWState} :
    ((rayTipVerts s₂ ℓ) ⊕ ((y.graph.closedBallSet y.pos (ℓ - 1))ᶜ : Set y.verts)) ≃
      Set.range (@graftCode ℓ y s₂) :=
  Equiv.ofInjective (@graftCode ℓ y s₂) graftCode_injective

private noncomputable def graftBGRWState {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r < ℓ)
    {y s₂ : BGRWState} (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ)
    (hs₂ : GoodRayState ℓ r s₂) : BGRWState where
  verts := Set.range (@graftCode ℓ y s₂)
  compl_infinite := Set.infinite_of_forall_exists_gt fun n ↦
    ⟨4 * n + 1, ⟨trivial, by rintro ⟨u | w, h⟩ <;> dsimp only [graftCode] at h <;> omega⟩,
      by omega⟩
  graph := (graftGraph hr hrℓ hy hs₂).map graftCodeEquiv.toEmbedding
  isTree := (SimpleGraph.Iso.map graftCodeEquiv _).isTree_iff.mp (isTree_graftGraph hr hrℓ hy hs₂)
  locallyFinite := (SimpleGraph.Iso.map graftCodeEquiv _).isLocallyFinite_iff.mp
    (isLocallyFinite_graftGraph hr hrℓ hy hs₂)
  pos := graftCodeEquiv (.inl ⟨s₂.pos, pos_mem_rayTipVerts hr hrℓ hs₂⟩)

private lemma graftBGRWState_toTreeClass {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r < ℓ)
    {z : RootedTreeClass} {s₂ : BGRWState} (hz : treeBall ℓ z = pathTreeClass ℓ)
    (hy : treeBall ℓ (repBGRWState z).toTreeClass = pathTreeClass ℓ)
    (hs₂ : GoodRayState ℓ r s₂) :
    (graftBGRWState hr hrℓ hy hs₂).toTreeClass = graftState ℓ r z s₂ := by
  rw [BGRWState.toTreeClass_def, graftState_of_good hr hrℓ hz hs₂]
  exact mkTreeClass_eq_of_pointedIso _ _ _ _
    { toIso := (SimpleGraph.Iso.map graftCodeEquiv _).symm
      map_root' := (SimpleGraph.Iso.map graftCodeEquiv _).symm_apply_apply _ }

private lemma mem_rayTipVerts_of_neighbor {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r < ℓ) {s : BGRWState}
    (hs : GoodRayState ℓ r s) (hne : s.posNat ≠ 2 * (ℓ - r)) {v : ℕ}
    (hv : v ∈ s.neighborFinsetNat s.posNat) :
    (⟨v, s.mem_of_mem_neighborFinsetNat hv⟩ : s.verts) ∈ rayTipVerts s ℓ := by
  by_contra hnot
  have hcut := isTreeCut_rayTipVerts hs (m := ℓ) (by omega)
  have hadj := (s.adjNat_coe s.pos ⟨v, s.mem_of_mem_neighborFinsetNat hv⟩).mp
    (s.posNat_def ▸ s.mem_neighborFinsetNat.mp hv)
  have hp_ne : s.posNat ≠ 2 * (ℓ - 1) := by
    rcases eq_or_lt_of_le hr with rfl | hgt
    exacts [hne, hs.2.2.2 (ℓ - 1) (by omega)]
  exact hp_ne (s.posNat_def.symm.trans
    (congrArg Subtype.val (hcut.unique_crossing hadj (pos_mem_rayTipVerts hr hrℓ hs) hnot).1))

private lemma graftBGRWState_adjNat_pos {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r < ℓ)
    {y s₂ : BGRWState} (hy : treeBall ℓ y.toTreeClass = pathTreeClass ℓ)
    (hs₂ : GoodRayState ℓ r s₂) (hne : s₂.posNat ≠ 2 * (ℓ - r)) (m : ℕ) :
    (graftBGRWState hr hrℓ hy hs₂).adjNat (graftBGRWState hr hrℓ hy hs₂).posNat m ↔
      ∃ v ∈ s₂.neighborFinsetNat s₂.posNat, m = 4 * v := by
  set sg := graftBGRWState hr hrℓ hy hs₂
  have hp_ne_end : s₂.posNat ≠ 2 * (ℓ - 1) := by
    rcases eq_or_lt_of_le hr with rfl | hgt
    exacts [hne, hs₂.2.2.2 (ℓ - 1) (by omega)]
  let iso : graftGraph hr hrℓ hy hs₂ ≃g sg.graph := SimpleGraph.Iso.map graftCodeEquiv _
  constructor
  · intro hadj
    have hm_mem : m ∈ sg.verts := sg.adjNat_mem_right hadj
    have hadjG : (graftGraph hr hrℓ hy hs₂).Adj (.inl ⟨s₂.pos, pos_mem_rayTipVerts hr hrℓ hs₂⟩)
        (iso.symm ⟨m, hm_mem⟩) := by
      have h0 : iso (.inl ⟨s₂.pos, pos_mem_rayTipVerts hr hrℓ hs₂⟩) = sg.pos := rfl
      rw [← iso.map_adj_iff, h0, iso.apply_symm_apply]
      exact (sg.adjNat_coe sg.pos ⟨m, hm_mem⟩).mp (sg.posNat_def ▸ hadj)
    rcases hx : iso.symm ⟨m, hm_mem⟩ with u | w
    · rw [hx] at hadjG
      have h1 := congrArg Subtype.val (iso.apply_symm_apply ⟨m, hm_mem⟩)
      rw [hx] at h1
      exact ⟨u.1.1, s₂.mem_neighborFinsetNat.mpr
        (s₂.posNat_def ▸ (s₂.adjNat_coe s₂.pos u.1).mpr hadjG), h1.symm⟩
    · rw [hx] at hadjG
      exact (hp_ne_end (s₂.posNat_def.symm.trans (congrArg (fun q ↦ q.1.1) hadjG.1))).elim
  · rintro ⟨v, hv, rfl⟩
    let u : rayTipVerts s₂ ℓ := ⟨⟨v, s₂.mem_of_mem_neighborFinsetNat hv⟩,
      mem_rayTipVerts_of_neighbor hr hrℓ hs₂ hne hv⟩
    have hadj_sg : sg.graph.Adj sg.pos (iso (.inl u)) := iso.map_adj_iff.mpr
      ((s₂.adjNat_coe s₂.pos u.1).mp (s₂.posNat_def ▸ s₂.mem_neighborFinsetNat.mp hv))
    rw [sg.posNat_def, show 4 * v = (iso (.inl u)).1 from rfl, sg.adjNat_coe]
    exact hadj_sg

private lemma graftBGRWState_jumpTo_toTreeClass {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r < ℓ)
    {z : RootedTreeClass} {s₂ : BGRWState} (hz : treeBall ℓ z = pathTreeClass ℓ)
    (hy : treeBall ℓ (repBGRWState z).toTreeClass = pathTreeClass ℓ)
    (hs₂ : GoodRayState ℓ r s₂) (hne : s₂.posNat ≠ 2 * (ℓ - r))
    {v : ℕ} (hv : v ∈ s₂.neighborFinsetNat s₂.posNat) :
    ((graftBGRWState hr hrℓ hy hs₂).jumpTo (4 * v)).toTreeClass =
      graftState ℓ r z (s₂.jumpTo v) := by
  let sg := graftBGRWState hr hrℓ hy hs₂
  have h4v : 4 * v ∈ sg.verts := sg.adjNat_mem_right
    ((graftBGRWState_adjNat_pos hr hrℓ hy hs₂ hne (4 * v)).mpr ⟨v, hv, rfl⟩)
  have hvv : v ∈ s₂.verts := s₂.mem_of_mem_neighborFinsetNat hv
  have hs₂_jmp := goodRayState_jumpTo_of_goodRayState hs₂ hne hv
  rw [← graftBGRWState_toTreeClass hr hrℓ hz hy hs₂_jmp]
  let s₂' := s₂.jumpTo v
  have hmv : s₂'.verts = s₂.verts :=
    (congrArg BGRWState.verts (s₂.jumpTo_of_mem hvv)).trans (s₂.verts_moveTo v hvv)
  let moveTipIso : s₂.graph.induce (rayTipVerts s₂ ℓ) ≃g s₂'.graph.induce (rayTipVerts s₂' ℓ) :=
    { toEquiv :=
        { toFun := fun q ↦ ⟨⟨q.1.1, Eq.mpr (congrArg (q.1.1 ∈ ·) hmv) q.1.2⟩, q.2⟩
          invFun := fun q ↦ ⟨⟨q.1.1, Eq.mp (congrArg (q.1.1 ∈ ·) hmv) q.1.2⟩, q.2⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
      map_rel_iff' := fun {a b} ↦ by
        let a' : s₂'.verts := ⟨a.1.1, Eq.mpr (congrArg (a.1.1 ∈ ·) hmv) a.1.2⟩
        let b' : s₂'.verts := ⟨b.1.1, Eq.mpr (congrArg (b.1.1 ∈ ·) hmv) b.1.2⟩
        change s₂'.graph.Adj a' b' ↔ s₂.graph.Adj a.1 b.1
        have ha' : a'.1 = a.1.1 := rfl; have hb' : b'.1 = b.1.1 := rfl
        rw [← s₂'.adjNat_coe a' b', ha', hb', ← s₂.adjNat_coe]
        exact (congrArg (fun t : BGRWState ↦ t.adjNat a.1.1 b.1.1)
          (s₂.jumpTo_of_mem hvv)).to_iff.trans (s₂.adjNat_moveTo v hvv a.1.1 b.1.1) }
  let gMoveIso : graftGraph hr hrℓ hy hs₂ ≃g graftGraph hr hrℓ hy hs₂_jmp :=
    SimpleGraph.attachTreeCongr moveTipIso SimpleGraph.Iso.refl (Subtype.ext (Subtype.ext rfl)) rfl
  let sg' := graftBGRWState hr hrℓ hy hs₂_jmp
  let iso₀ : graftGraph hr hrℓ hy hs₂ ≃g sg.graph := SimpleGraph.Iso.map graftCodeEquiv _
  let iso₁ : graftGraph hr hrℓ hy hs₂_jmp ≃g sg'.graph := SimpleGraph.Iso.map graftCodeEquiv _
  have hv_tip := mem_rayTipVerts_of_neighbor hr hrℓ hs₂ hne hv
  have h4v' : 4 * v ∈ sg'.verts :=
    ⟨.inl ⟨⟨v, Eq.mpr (congrArg (v ∈ ·) hmv) hvv⟩, hv_tip⟩, rfl⟩
  have hs : iso₀.symm ⟨4 * v, h4v⟩ = .inl ⟨⟨v, hvv⟩, hv_tip⟩ :=
    iso₀.injective ((iso₀.apply_symm_apply _).trans rfl)
  have hsg'_jmp : sg'.jumpTo (4 * v) = sg' := by
    rw [sg'.jumpTo_of_mem h4v']
    refine BGRWState.ext (sg'.verts_moveTo _ h4v') (sg'.adjNat_moveTo _ h4v') ?_
    rw [sg'.posNat_moveTo _ h4v', sg'.posNat_def]
    change 4 * v = 4 * (s₂.jumpTo v).pos.1
    rw [← (s₂.jumpTo v).posNat_def, s₂.jumpTo_of_mem hvv, s₂.posNat_moveTo v hvv]
  exact (jumpTo_toTreeClass_eq_of_iso (iso₀.symm.trans (gMoveIso.trans iso₁)) h4v h4v'
    (by change iso₁ (gMoveIso (iso₀.symm ⟨4 * v, h4v⟩)) = ⟨4 * v, h4v'⟩; rw [hs]; rfl)).trans
    (congrArg BGRWState.toTreeClass hsg'_jmp)

private lemma graftBGRWState_addLeaf_jumpTo_toTreeClass {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r < ℓ)
    {z : RootedTreeClass} {s₂ : BGRWState} (hz : treeBall ℓ z = pathTreeClass ℓ)
    (hy : treeBall ℓ (repBGRWState z).toTreeClass = pathTreeClass ℓ)
    (hs₂ : GoodRayState ℓ r s₂) (hne : s₂.posNat ≠ 2 * (ℓ - r)) :
    let sg := graftBGRWState hr hrℓ hy hs₂
    ((sg.addLeafAtPos.jumpTo sg.freshVertex).toTreeClass =
      graftState ℓ r z (s₂.addLeafAtPos.jumpTo s₂.freshVertex)) ∧
    ∀ v ∈ s₂.neighborFinsetNat s₂.posNat,
      (sg.addLeafAtPos.jumpTo (4 * v)).toTreeClass =
        graftState ℓ r z (s₂.addLeafAtPos.jumpTo v) := by
  classical
  intro sg
  have hs₂_add := goodRayState_addLeafAtPos hs₂ hne
  have hne_add : s₂.addLeafAtPos.posNat ≠ 2 * (ℓ - r) := by rwa [s₂.posNat_addLeafAtPos]
  let sg_add := graftBGRWState hr hrℓ hy hs₂_add
  let isoG : graftGraph hr hrℓ hy hs₂ ≃g sg.graph := SimpleGraph.Iso.map graftCodeEquiv _
  let isoG_add : graftGraph hr hrℓ hy hs₂_add ≃g sg_add.graph :=
    SimpleGraph.Iso.map graftCodeEquiv _
  have hf_mem_add : s₂.freshVertex ∈ s₂.addLeafAtPos.verts :=
    s₂.verts_addLeafAtPos.symm ▸ mem_insert _ _
  have hf_tip : (⟨s₂.freshVertex, hf_mem_add⟩ : s₂.addLeafAtPos.verts) ∈
      rayTipVerts s₂.addLeafAtPos ℓ :=
    fun ⟨k, hk, (h : s₂.freshVertex = 2 * k)⟩ ↦
      s₂.freshVertex_not_mem_verts (h ▸ hs₂.1 k (by omega))
  have hf_ne_end : s₂.freshVertex ≠ 2 * (ℓ - 1) :=
    fun h ↦ s₂.freshVertex_not_mem_verts (h ▸ hs₂.1 (ℓ - 1) (by omega))
  let toAddG : sg.addLeafAtPos.verts →
      (rayTipVerts s₂.addLeafAtPos ℓ) ⊕
        (((repBGRWState z).graph.closedBallSet (repBGRWState z).pos (ℓ - 1))ᶜ :
          Set (repBGRWState z).verts) := fun q ↦
    if hq : q.1 = sg.freshVertex then .inl ⟨⟨s₂.freshVertex, hf_mem_add⟩, hf_tip⟩
    else
      match isoG.symm ⟨q.1, (mem_insert_iff.mp (sg.verts_addLeafAtPos ▸ q.2)).resolve_left hq⟩ with
      | .inl u => .inl ⟨⟨u.1.1, s₂.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ u.1.2⟩, u.2⟩
      | .inr w => .inr w
  let fromAddG : (rayTipVerts s₂.addLeafAtPos ℓ) ⊕
        (((repBGRWState z).graph.closedBallSet (repBGRWState z).pos (ℓ - 1))ᶜ :
          Set (repBGRWState z).verts) → sg.addLeafAtPos.verts := fun x ↦
    match x with
    | .inl v =>
      if hv : v.1.1 = s₂.freshVertex then
        ⟨sg.freshVertex, sg.verts_addLeafAtPos.symm ▸ mem_insert _ _⟩
      else
        let u : rayTipVerts s₂ ℓ :=
          ⟨⟨v.1.1, (mem_insert_iff.mp (s₂.verts_addLeafAtPos ▸ v.1.2)).resolve_left hv⟩, v.2⟩
        ⟨(isoG (.inl u)).1, sg.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ (isoG (.inl u)).2⟩
    | .inr w =>
      ⟨(isoG (.inr w)).1, sg.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ (isoG (.inr w)).2⟩
  have hleftG : Function.LeftInverse fromAddG toAddG := fun q ↦ by
    apply Subtype.ext
    by_cases hq : q.1 = sg.freshVertex
    · simp only [toAddG, hq, ↓reduceDIte, fromAddG]
    · simp only [toAddG, hq, ↓reduceDIte]
      set q₀ : sg.verts := ⟨q.1, (mem_insert_iff.mp (sg.verts_addLeafAtPos ▸ q.2)).resolve_left hq⟩
      rcases hx : isoG.symm q₀ with u | w
      · have hu : u.1.1 ≠ s₂.freshVertex := fun h ↦ s₂.freshVertex_not_mem_verts (h ▸ u.1.2)
        simp only [fromAddG, hu, ↓reduceDIte]
        exact congrArg Subtype.val (show isoG (.inl u) = q₀ by rw [← hx, isoG.apply_symm_apply])
      · simp only [fromAddG]
        exact congrArg Subtype.val (show isoG (.inr w) = q₀ by rw [← hx, isoG.apply_symm_apply])
  have hrightG : Function.RightInverse fromAddG toAddG := by
    rintro (v | w)
    · by_cases hv : v.1.1 = s₂.freshVertex
      · simp only [fromAddG, hv, ↓reduceDIte, toAddG]
        exact congrArg Sum.inl (Subtype.ext (Subtype.ext hv.symm))
      · simp only [fromAddG, hv, ↓reduceDIte]
        let u : rayTipVerts s₂ ℓ :=
          ⟨⟨v.1.1, (mem_insert_iff.mp (s₂.verts_addLeafAtPos ▸ v.1.2)).resolve_left hv⟩, v.2⟩
        have hnf : (isoG (.inl u)).1 ≠ sg.freshVertex :=
          fun h ↦ sg.freshVertex_not_mem_verts (h ▸ (isoG (.inl u)).2)
        change toAddG ⟨(isoG (.inl u)).1, _⟩ = .inl v
        simp only [toAddG, hnf, ↓reduceDIte]
        have hq₀ : (⟨(isoG (.inl u)).1, _⟩ : sg.verts) = isoG (.inl u) := Subtype.ext rfl
        rw [hq₀, isoG.symm_apply_apply]
    · have hnf : (isoG (.inr w)).1 ≠ sg.freshVertex :=
        fun h ↦ sg.freshVertex_not_mem_verts (h ▸ (isoG (.inr w)).2)
      change toAddG ⟨(isoG (.inr w)).1, _⟩ = .inr w
      simp only [toAddG, hnf, ↓reduceDIte]
      have hq₀ : (⟨(isoG (.inr w)).1, _⟩ : sg.verts) = isoG (.inr w) := Subtype.ext rfl
      rw [hq₀, isoG.symm_apply_apply]
  have hpos_sg : isoG.symm sg.pos = .inl ⟨s₂.pos, pos_mem_rayTipVerts hr hrℓ hs₂⟩ :=
    isoG.symm_apply_apply _
  have hadj_fresh : ∀ (q : sg.addLeafAtPos.verts) (hq : q.1 ≠ sg.freshVertex),
      (graftGraph hr hrℓ hy hs₂_add).Adj (.inl ⟨⟨s₂.freshVertex, hf_mem_add⟩, hf_tip⟩)
        (toAddG q) ↔ q.1 = sg.posNat := fun q hq ↦ by
    set q₀ : sg.verts := ⟨q.1, (mem_insert_iff.mp (sg.verts_addLeafAtPos ▸ q.2)).resolve_left hq⟩
    simp only [toAddG, hq, ↓reduceDIte]
    rcases hqx : isoG.symm q₀ with uq | wq
    · let uq' : s₂.addLeafAtPos.verts :=
        ⟨uq.1.1, s₂.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ uq.1.2⟩
      change s₂.addLeafAtPos.graph.Adj ⟨s₂.freshVertex, hf_mem_add⟩ uq' ↔ q.1 = sg.posNat
      rw [← s₂.addLeafAtPos.adjNat_coe, s₂.adjNat_addLeafAtPos]
      have hna2 : ¬s₂.adjNat s₂.freshVertex uq.1.1 :=
        fun h ↦ s₂.freshVertex_not_mem_verts (s₂.adjNat_mem_left h)
      have hlhs : (s₂.adjNat s₂.freshVertex uq'.1 ∨
          s₂.freshVertex = s₂.freshVertex ∧ uq'.1 = s₂.posNat ∨
          s₂.freshVertex = s₂.posNat ∧ uq'.1 = s₂.freshVertex) ↔ uq.1.1 = s₂.posNat := by
        change (s₂.adjNat s₂.freshVertex uq.1.1 ∨
          s₂.freshVertex = s₂.freshVertex ∧ uq.1.1 = s₂.posNat ∨
          s₂.freshVertex = s₂.posNat ∧ uq.1.1 = s₂.freshVertex) ↔ _
        simp [hna2, s₂.freshVertex_ne_posNat]
      rw [hlhs]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 : isoG.symm q₀ = .inl ⟨s₂.pos, pos_mem_rayTipVerts hr hrℓ hs₂⟩ :=
          hqx.trans (congrArg Sum.inl (Subtype.ext (Subtype.ext (h.trans s₂.posNat_def))))
        exact (congrArg Subtype.val (isoG.symm.injective (h1.trans hpos_sg.symm))).trans
          sg.posNat_def.symm
      · have h2 := (hqx.symm.trans (congrArg isoG.symm
          (Subtype.ext (h.trans sg.posNat_def)))).trans hpos_sg
        exact (congrArg (fun x : rayTipVerts s₂ ℓ ↦ x.1.1) (Sum.inl.inj h2)).trans
          s₂.posNat_def.symm
    · refine ⟨fun h ↦ (hf_ne_end (congrArg (fun x ↦ x.1.1) h.1)).elim, fun h ↦ ?_⟩
      have h2 := (hqx.symm.trans (congrArg isoG.symm
        (Subtype.ext (h.trans sg.posNat_def)))).trans hpos_sg
      cases h2
  let addGIso : sg.addLeafAtPos.graph ≃g graftGraph hr hrℓ hy hs₂_add :=
    { toEquiv := ⟨toAddG, fromAddG, hleftG, hrightG⟩
      map_rel_iff' := fun {a b} ↦ by
        dsimp only [Equiv.coe_fn_mk]
        rw [← sg.addLeafAtPos.adjNat_coe, sg.adjNat_addLeafAtPos]
        by_cases ha : a.1 = sg.freshVertex <;> by_cases hb : b.1 = sg.freshVertex
        · simp [toAddG, ha, hb, sg.freshVertex_ne_posNat]
        · have hna : ¬sg.adjNat sg.freshVertex b.1 :=
            fun h ↦ sg.freshVertex_not_mem_verts (sg.adjNat_mem_left h)
          have hlhs : toAddG a = .inl ⟨⟨s₂.freshVertex, hf_mem_add⟩, hf_tip⟩ := by simp [toAddG, ha]
          rw [hlhs, hadj_fresh b hb]; simp [ha, hb, hna, sg.freshVertex_ne_posNat]
        · have hna : ¬sg.adjNat a.1 sg.freshVertex :=
            fun h ↦ sg.freshVertex_not_mem_verts (sg.adjNat_mem_right h)
          have hrhs : toAddG b = .inl ⟨⟨s₂.freshVertex, hf_mem_add⟩, hf_tip⟩ := by simp [toAddG, hb]
          rw [hrhs, adj_comm, hadj_fresh a ha]; simp [ha, hb, hna, sg.freshVertex_ne_posNat]
        · set a₀ : sg.verts :=
            ⟨a.1, (mem_insert_iff.mp (sg.verts_addLeafAtPos ▸ a.2)).resolve_left ha⟩
          set b₀ : sg.verts :=
            ⟨b.1, (mem_insert_iff.mp (sg.verts_addLeafAtPos ▸ b.2)).resolve_left hb⟩
          have hrhs : (sg.adjNat a.1 b.1 ∨ a.1 = sg.freshVertex ∧ b.1 = sg.posNat ∨
              a.1 = sg.posNat ∧ b.1 = sg.freshVertex) ↔
              (graftGraph hr hrℓ hy hs₂).Adj (isoG.symm a₀) (isoG.symm b₀) := by
            simp only [ha, hb, false_and, and_false, or_false]
            change sg.adjNat a₀.1 b₀.1 ↔ _; rw [sg.adjNat_coe, ← isoG.symm.map_adj_iff]
          rw [hrhs]; simp only [toAddG, ha, hb, ↓reduceDIte]
          rcases hax : isoG.symm a₀ with ua | wa <;> rcases hbx : isoG.symm b₀ with ub | wb
          · let ua' : s₂.addLeafAtPos.verts :=
              ⟨ua.1.1, s₂.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ ua.1.2⟩
            let ub' : s₂.addLeafAtPos.verts :=
              ⟨ub.1.1, s₂.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ ub.1.2⟩
            change s₂.addLeafAtPos.graph.Adj ua' ub' ↔ s₂.graph.Adj ua.1 ub.1
            rw [← s₂.addLeafAtPos.adjNat_coe ua' ub', s₂.adjNat_addLeafAtPos, ← s₂.adjNat_coe]
            have hua : ua'.1 ≠ s₂.freshVertex :=
              fun h ↦ s₂.freshVertex_not_mem_verts (h ▸ ua.1.2)
            have hub : ub'.1 ≠ s₂.freshVertex :=
              fun h ↦ s₂.freshVertex_not_mem_verts (h ▸ ub.1.2)
            simp only [hua, hub, false_and, and_false, or_false]; rfl
          · exact and_congr_left fun _ ↦ by simp only [Subtype.ext_iff]
          · exact and_congr_right fun _ ↦ by simp only [Subtype.ext_iff]
          · exact Iff.rfl }
  let addIso : sg.addLeafAtPos.graph ≃g sg_add.graph := addGIso.trans isoG_add
  constructor
  · have h1 : sg.freshVertex ∈ sg.addLeafAtPos.verts := sg.verts_addLeafAtPos.symm ▸ mem_insert _ _
    have hfv_nb : s₂.freshVertex ∈ s₂.addLeafAtPos.neighborFinsetNat s₂.addLeafAtPos.posNat := by
      rw [s₂.posNat_addLeafAtPos, s₂.neighborFinsetNat_addLeafAtPos_posNat]
      exact Finset.mem_insert_self _ _
    have h2 : 4 * s₂.freshVertex ∈ sg_add.verts :=
      ⟨.inl ⟨⟨s₂.freshVertex, hf_mem_add⟩, hf_tip⟩, rfl⟩
    have hm : addIso ⟨sg.freshVertex, h1⟩ = ⟨4 * s₂.freshVertex, h2⟩ := by
      change isoG_add (toAddG ⟨sg.freshVertex, h1⟩) = _; simp only [toAddG, ↓reduceDIte]; rfl
    exact (jumpTo_toTreeClass_eq_of_iso addIso h1 h2 hm).trans
      (graftBGRWState_jumpTo_toTreeClass hr hrℓ hz hy hs₂_add hne_add hfv_nb)
  · intro v hv
    have hv_add : v ∈ s₂.addLeafAtPos.neighborFinsetNat s₂.addLeafAtPos.posNat := by
      rw [s₂.posNat_addLeafAtPos, s₂.neighborFinsetNat_addLeafAtPos_posNat]
      exact Finset.mem_insert_of_mem hv
    have h4v_sg : 4 * v ∈ sg.verts := sg.adjNat_mem_right
      ((graftBGRWState_adjNat_pos hr hrℓ hy hs₂ hne (4 * v)).mpr ⟨v, hv, rfl⟩)
    have h1 : 4 * v ∈ sg.addLeafAtPos.verts :=
      sg.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ h4v_sg
    have hvv : v ∈ s₂.verts := s₂.mem_of_mem_neighborFinsetNat hv
    have hv_tip2 := mem_rayTipVerts_of_neighbor hr hrℓ hs₂_add hne_add hv_add
    have h2 : 4 * v ∈ sg_add.verts :=
      ⟨.inl ⟨⟨v, s₂.addLeafAtPos.mem_of_mem_neighborFinsetNat hv_add⟩, hv_tip2⟩, rfl⟩
    have hm : addIso ⟨4 * v, h1⟩ = ⟨4 * v, h2⟩ := by
      have hnf : 4 * v ≠ sg.freshVertex := fun h ↦ sg.freshVertex_not_mem_verts (h ▸ h4v_sg)
      change isoG_add (toAddG ⟨4 * v, h1⟩) = _; simp only [toAddG, hnf, ↓reduceDIte]
      have hsym : isoG.symm ⟨4 * v, h4v_sg⟩ = .inl ⟨⟨v, hvv⟩, hv_tip2⟩ :=
        isoG.injective ((isoG.apply_symm_apply _).trans rfl)
      rw [hsym]; rfl
    exact (jumpTo_toTreeClass_eq_of_iso addIso h1 h2 hm).trans
      (graftBGRWState_jumpTo_toTreeClass hr hrℓ hz hy hs₂_add hne_add hv_add)

lemma bgrwKernel_map_graftState_of_eq_on (p : ℝ) {ℓ r : ℕ} {z : RootedTreeClass}
    {s₂ : BGRWState} (hr : 1 ≤ r) (hrℓ : r < ℓ) (hz : treeBall ℓ z = pathTreeClass ℓ)
    (hs₂ : GoodRayState ℓ r s₂) (hne : s₂.posNat ≠ 2 * (ℓ - r))
    {f : BGRWState → RootedTreeClass} (hm : Measurable f)
    (hfeq : ∀ s' ∈ stepSupportSet s₂, f s' = graftState ℓ r z s') :
    (bgrwKernel p s₂).map f = treeBGRWKernel p (graftState ℓ r z s₂) := by
  classical
  have hy : treeBall ℓ (repBGRWState z).toTreeClass = pathTreeClass ℓ :=
    (repBGRWState_toTreeClass z).symm ▸ hz
  set sg := graftBGRWState hr hrℓ hy hs₂
  rw [← graftBGRWState_toTreeClass hr hrℓ hz hy hs₂, ← bgrwKernel_map_toTreeClass p sg]
  have map_sum : ∀ {g : ℕ → BGRWState} {h : BGRWState → RootedTreeClass} (hh : Measurable h)
      (I : Finset ℕ) (w : ℝ≥0∞),
      (∑ i ∈ I, w • Measure.dirac (g i)).map h =
        w • ∑ i ∈ I, Measure.dirac (h (g i)) := fun {g h} hh I w ↦ by
    induction I using Finset.induction_on with
    | empty => simp
    | insert a J ha ih =>
      rw [Finset.sum_insert ha, Measure.map_add _ _ hh, Measure.map_smul, Measure.map_dirac, ih,
        Finset.sum_insert ha, smul_add]
      exact hh.aemeasurable
  have hnb_eq : sg.neighborFinsetNat sg.posNat =
      (s₂.neighborFinsetNat s₂.posNat).image (4 * ·) := by
    ext m; rw [sg.mem_neighborFinsetNat, Finset.mem_image,
      graftBGRWState_adjNat_pos hr hrℓ hy hs₂ hne m]
    exact ⟨fun ⟨v, hv, hm⟩ ↦ ⟨v, hv, hm.symm⟩, fun ⟨v, hv, hm⟩ ↦ ⟨v, hv, hm.symm⟩⟩
  have hdeg : sg.degAtPos = s₂.degAtPos := by
    rw [← sg.card_neighborFinsetNat_posNat, ← s₂.card_neighborFinsetNat_posNat, hnb_eq]
    exact Finset.card_image_of_injective _ fun a b (h : 4 * a = 4 * b) ↦ by omega
  obtain ⟨hadd_fv, hadd_nb⟩ := graftBGRWState_addLeaf_jumpTo_toTreeClass hr hrℓ hz hy hs₂ hne
  rw [bgrwKernel_apply p s₂, bgrwKernel_apply p sg,
    Measure.map_add _ _ hm, Measure.map_add _ _ measurable_toTreeClass,
    map_sum hm, map_sum measurable_toTreeClass, hdeg]
  congr 1
  · congr 1
    rw [s₂.neighborFinsetNat_addLeafAtPos_posNat, sg.neighborFinsetNat_addLeafAtPos_posNat,
      Finset.sum_insert (fun h ↦ s₂.freshVertex_not_mem_verts
        (s₂.mem_of_mem_neighborFinsetNat h)),
      Finset.sum_insert (fun h ↦ sg.freshVertex_not_mem_verts
        (sg.mem_of_mem_neighborFinsetNat h)),
      hfeq _ (Or.inl (Or.inl ⟨s₂.freshVertex, by
        rw [s₂.neighborFinsetNat_addLeafAtPos_posNat]; exact Finset.mem_insert_self _ _, rfl⟩)),
      hadd_fv, hnb_eq, Finset.sum_image (fun a _ b _ (h : 4 * a = 4 * b) ↦ by omega)]
    congr 1; refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hadd_nb v hv, hfeq _ (Or.inl (Or.inl ⟨v, by
      rw [s₂.neighborFinsetNat_addLeafAtPos_posNat]; exact Finset.mem_insert_of_mem hv, rfl⟩))]
  · split_ifs with hd0
    · rw [Measure.map_smul, Measure.map_smul, Measure.map_dirac, Measure.map_dirac,
        hfeq _ (Or.inr rfl), graftBGRWState_toTreeClass hr hrℓ hz hy hs₂]
      exacts [measurable_toTreeClass.aemeasurable, hm.aemeasurable]
    · rw [map_sum hm, map_sum measurable_toTreeClass, hnb_eq,
        Finset.sum_image (fun a _ b _ (h : 4 * a = 4 * b) ↦ by omega)]
      congr 1; refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [graftBGRWState_jumpTo_toTreeClass hr hrℓ hz hy hs₂ hne hv,
        hfeq _ (Or.inl (Or.inr ⟨v, hv, rfl⟩))]


end Papers.arxiv_1709_10506
