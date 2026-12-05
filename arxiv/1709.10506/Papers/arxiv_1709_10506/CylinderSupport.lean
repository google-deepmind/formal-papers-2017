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

public import PaperLib.Combinatorics.GraphMinor.TreeAttachment
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_1709_10506.TreeProjection

import Mathlib.Data.Set.Card
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Invariant-Measure Support, DFS Cylinder Positivity, and Boundary Counterexamples

Formalizes (under standard Lean axioms) the invariant-measure support properties and depth-first
search (DFS) cylinder positivity of Section 7.2 for `treeBGRWKernel p` on `RootedTreeClass`
(`𝒯_*`), together with genuine-carrier boundary counterexamples for `diameter ≤ h` and `p = 1`:

1. **Infinite-tree support** (`invariant_isInfiniteTree_ae`): for `0 < p ≤ 1`, every finite
   measure `Q` invariant under `treeBGRWKernel p` satisfies `∀ᵐ x ∂Q, IsInfiniteTree x`.
2. **Boundary counterexamples** (`invariant_treeBall_two_pathTreeClass_one_eq_zero`,
   `invariant_one_treeBall_three_midPath6Class_eq_zero`): `pathTreeClass 1` has diameter `1 ≤ 2`
   and height `1 < 2` with zero `treeBall 2` mass under every invariant `Q` (`0 < p ≤ 1`), and
   `midPath6Class` (`(Q_6, 3)`) has height `3` with zero `treeBall 3` mass at `p = 1`.
3. **DFS cylinder positivity** (`invariant_treeBall_pos_of_lt_one`,
   `invariant_real_treeBall_pos_of_lt_one`): for `0 < p < 1`, every `treeBGRWKernel p`-invariant
   probability measure `Q`, and every finite tree `s₀` of height `h`,
   `0 < Q.real {x | treeBall h x = s₀}`.

## Source correspondence & formalization notes
- `localweak.tex` (`arXiv:1709.10506`, §7, Theorem 7.2
  `\label{thm:oneended2}`, lines 75–76, and §7.2, lines 124–135).
- `intro.tex` (`arXiv:1709.10506`, §1, Theorem 1.3
  `\label{thm:oneended}`, lines 43–44) & `localweak.tex` (line 75): boundary counterexamples.
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Vertex Cardinality and Infinite-Tree Support of Invariant Measures -/

section InfiniteTreeSupport

private lemma nonempty_pointedIso_of_mkTreeClass_eq {V W : Type*} [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (hlfG : G.IsLocallyFinite) (hlfH : H.IsLocallyFinite) {o₁ : V} {o₂ : W}
    (heq : mkTreeClass G hG hlfG o₁ = mkTreeClass H hH hlfH o₂) :
    Nonempty (PointedIso G o₁ H o₂) := by
  have hmk : RootedCountableClass.mk (RootedCountableGraph.ofCountable G hG.connected o₁) =
      RootedCountableClass.mk (RootedCountableGraph.ofCountable H hH.connected o₂) := by
    simpa only [mkTreeClass_val] using congrArg (fun z : RootedTreeClass ↦ z.1.1) heq
  obtain ⟨e₀⟩ := RootedCountableClass.mk_eq_iff.mp hmk
  exact ⟨(RootedCountableGraph.ofCountablePointedIso G hG.connected o₁).trans
    (e₀.trans (RootedCountableGraph.ofCountablePointedIso H hH.connected o₂).symm)⟩
/-- Vertex count `|V(T)|` of a finite rooted tree `[T, o] ∈ 𝒯_*` (`0` on infinite trees). -/
noncomputable def treeVertCard (x : RootedTreeClass) : ℕ := (repBGRWState x).verts.ncard
/-- Definitional expansion of `treeVertCard`. -/
theorem treeVertCard_def (x : RootedTreeClass) :
    treeVertCard x = (repBGRWState x).verts.ncard := by rfl
/-- `treeVertCard s.toTreeClass` agrees with the labeled vertex count `s.verts.ncard`. -/
@[simp] theorem treeVertCard_toTreeClass (s : BGRWState) :
    treeVertCard s.toTreeClass = s.verts.ncard := by
  let r := repBGRWState s.toTreeClass
  have heq : r.toTreeClass = s.toTreeClass := repBGRWState_toTreeClass s.toTreeClass
  rw [BGRWState.toTreeClass_def, BGRWState.toTreeClass_def] at heq
  obtain ⟨e⟩ := nonempty_pointedIso_of_mkTreeClass_eq _ _ _ _ heq
  change r.verts.ncard = s.verts.ncard
  have hfin_iff : r.verts.Finite ↔ s.verts.Finite :=
    ⟨fun hr ↦ by
       let _ := hr.to_subtype; let _ := Finite.of_equiv _ e.toIso.toEquiv; exact toFinite _,
     fun hs ↦ by
       let _ := hs.to_subtype; let _ := Finite.of_equiv _ e.toIso.toEquiv.symm; exact toFinite _⟩
  by_cases hs : s.verts.Finite
  · have hr := hfin_iff.mpr hs; let _ := hr.fintype; let _ := hs.fintype
    rw [ncard_eq_toFinset_card _ hr, ncard_eq_toFinset_card _ hs,
      Finite.card_toFinset, Finite.card_toFinset]; exact Fintype.card_congr e.toIso.toEquiv
  · rw [Set.Infinite.ncard (mt hfin_iff.mp hs), Set.Infinite.ncard hs]
/-- On any infinite rooted tree `x`, `treeVertCard x = 0`. -/
@[simp] theorem IsInfiniteTree.treeVertCard_eq_zero {x : RootedTreeClass}
    (hx : IsInfiniteTree x) : treeVertCard x = 0 := by
  refine Set.Infinite.ncard fun hfin ↦ not_isFiniteTree_iff.mpr hx ?_
  rwa [← repBGRWState_toTreeClass x, isFiniteTree_toTreeClass_iff, isFiniteBGRW_iff]
/-- Every finite rooted tree has positive vertex count `0 < treeVertCard x`. -/
theorem IsFiniteTree.treeVertCard_pos {x : RootedTreeClass} (hx : IsFiniteTree x) :
    0 < treeVertCard x := by
  refine (Set.ncard_pos ?_).mpr (repBGRWState x).verts_nonempty
  rwa [← isFiniteBGRW_iff, ← isFiniteTree_toTreeClass_iff, repBGRWState_toTreeClass]
private lemma treeHeight_le_treeVertCard {x : RootedTreeClass} (hx : IsFiniteTree x) :
    treeHeight x ≤ treeVertCard x := by
  let s := repBGRWState x; have hs_fin : s.verts.Finite := by
    rwa [← isFiniteBGRW_iff, ← isFiniteTree_toTreeClass_iff, repBGRWState_toTreeClass]
  let _ : Fintype s.verts := hs_fin.fintype
  let g := RootedCountableGraph.ofCountable s.graph s.isTree.connected s.pos
  let e := RootedCountableGraph.ofCountablePointedIso s.graph s.isTree.connected s.pos
  have hmk : RootedCountableClass.mk g = x.1.1 := by
    have h1 := congrArg (fun z : RootedTreeClass ↦ z.1.1) (repBGRWState_toTreeClass x)
    rwa [BGRWState.toTreeClass_def, mkTreeClass_val] at h1
  rw [hx.treeHeight_le_iff_rep hmk]; intro v
  have hd : g.graph.dist g.root v = s.graph.dist s.pos (e.symm v) := by
    rw [← e.symm.toIso.dist_eq g.root v, PointedIso.coe_toIso]
    exact congrArg (s.graph.dist · (e.symm v)) e.symm.map_root
  rw [hd]; obtain ⟨p, hp, hlen⟩ := (s.isTree.connected s.pos (e.symm v)).exists_path_of_dist
  have hcard : p.support.toFinset.card ≤ Fintype.card s.verts := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen] at hcard
  have hnc : treeVertCard x = Fintype.card s.verts := by
    rw [treeVertCard_def, Set.ncard_eq_toFinset_card _ hs_fin, Set.Finite.card_toFinset]
  omega
/-- The bounded-size finite-tree set `{x | IsFiniteTree x ∧ treeVertCard x ≤ m}` is Borel
measurable in `RootedTreeClass`. -/
theorem measurableSet_isFiniteTree_and_treeVertCard_le (m : ℕ) :
    MeasurableSet {x : RootedTreeClass | IsFiniteTree x ∧ treeVertCard x ≤ m} := by
  have heq : {x : RootedTreeClass | IsFiniteTree x ∧ treeVertCard x ≤ m} =
      {x : RootedTreeClass | treeBall m x = x} ∩
        {x : RootedTreeClass | (treeVertCard (treeBall m x) : ℝ) ≤ (m : ℝ)} := by
    ext x; simp only [mem_ofPred_eq, mem_inter_iff, Nat.cast_le]
    refine ⟨fun ⟨hx, hm⟩ ↦ ?_, fun ⟨hb, hm⟩ ↦ ⟨hb ▸ isFiniteTree_treeBall m x, by rwa [hb] at hm⟩⟩
    have hb := hx.treeBall_eq_self ((treeHeight_le_treeVertCard hx).trans hm)
    exact ⟨hb, by rwa [hb]⟩
  rw [heq]; have hcl1 := isClosed_eq (lipschitzWith_one_treeBall m).continuous continuous_id
  have hloc : IsRLocal m (fun x : RootedTreeClass ↦ (treeVertCard (treeBall m x) : ℝ)) :=
    fun x ↦ congrArg (fun z ↦ (treeVertCard z : ℝ)) (treeBall_idem m x)
  exact hcl1.measurableSet.inter (isClosed_le hloc.continuous continuous_const).measurableSet
private lemma fsum_smul_dirac_apply {ι α : Type*} [MeasurableSpace α] (I : Finset ι)
    (c : ℝ≥0∞) (g : ι → α) {A : Set α} (hA : MeasurableSet A) :
    (∑ i ∈ I, c • Measure.dirac (g i)) A = ∑ i ∈ I, c * A.indicator 1 (g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hA, ih, Finset.sum_insert ha]
private lemma mul_indicator_one_le {α : Type*} (a : ℝ≥0∞) (A : Set α) (x : α) :
    a * A.indicator 1 x ≤ a := by by_cases hx : x ∈ A <;> simp [hx]
private lemma treeBGRWKernel_finite_le_step {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ)
    (x : RootedTreeClass) (hnot : ¬ (IsFiniteTree x ∧ treeVertCard x ≤ m)) :
    treeBGRWKernel p x {z : RootedTreeClass | IsFiniteTree z ∧ treeVertCard z ≤ m + 1} ≤
      ENNReal.ofReal (1 - p) *
        {z : RootedTreeClass | IsFiniteTree z ∧ treeVertCard z ≤ m + 1}.indicator 1 x := by
  let F := {z : RootedTreeClass | IsFiniteTree z ∧ treeVertCard z ≤ m + 1}
  have hFm := measurableSet_isFiniteTree_and_treeVertCard_le (m + 1)
  let s := repBGRWState x; have hsx : s.toTreeClass = x := repBGRWState_toTreeClass x
  rw [← hsx, ← bgrwKernel_map_toTreeClass p s, Measure.map_apply measurable_toTreeClass hFm]
  let A : Set BGRWState := BGRWState.toTreeClass ⁻¹' F
  have hAm : MeasurableSet A := measurable_toTreeClass hFm
  have hmemA : ∀ s' : BGRWState, s' ∈ A ↔ IsFiniteBGRW s' ∧ s'.verts.ncard ≤ m + 1 := fun s' ↦ by
    simp only [A, F, mem_preimage, mem_ofPred_eq, isFiniteTree_toTreeClass_iff,
      treeVertCard_toTreeClass]
  by_cases hxF : x ∈ F
  · have hs_fin : IsFiniteBGRW s := (isFiniteTree_toTreeClass_iff s).mp (hsx.symm ▸ hxF.1)
    have hs_le : s.verts.ncard ≤ m + 1 := treeVertCard_toTreeClass s ▸ hsx.symm ▸ hxF.2
    have hs_gt : m < s.verts.ncard := Nat.lt_of_not_ge fun hle ↦
      hnot ⟨hxF.1, hsx ▸ (treeVertCard_toTreeClass s).symm ▸ hle⟩
    have hs_eq : s.verts.ncard = m + 1 := by omega
    have hg0 : ∀ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
        A.indicator (1 : BGRWState → ℝ≥0∞) (s.addLeafAtPos.jumpTo y) = 0 := fun y _ ↦ by
      refine indicator_of_notMem ?_ _
      rw [hmemA, s.addLeafAtPos.verts_jumpTo, s.ncard_verts_addLeafAtPos hs_fin, hs_eq]
      intro ⟨_, hle⟩; omega
    rw [hsx, indicator_of_mem hxF, Pi.one_apply, mul_one, bgrwKernel_apply p s, add_apply,
      fsum_smul_dirac_apply _ _ _ hAm, Finset.sum_eq_zero fun y hy ↦ by rw [hg0 y hy, mul_zero],
      zero_add, clampProb_eq_self hp0 hp1]; split_ifs with hd0
    · rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hAm]; exact mul_indicator_one_le _ A s
    · rw [fsum_smul_dirac_apply _ _ _ hAm]
      calc ∑ y ∈ s.neighborFinsetNat s.posNat,
            ENNReal.ofReal ((1 - p) / (s.degAtPos : ℝ)) * A.indicator 1 (s.jumpTo y)
          ≤ ∑ _y ∈ s.neighborFinsetNat s.posNat, ENNReal.ofReal ((1 - p) / (s.degAtPos : ℝ)) :=
            Finset.sum_le_sum fun y _ ↦ mul_indicator_one_le _ A _
        _ = (s.degAtPos : ℝ≥0∞) * ENNReal.ofReal ((1 - p) / (s.degAtPos : ℝ)) := by
            rw [Finset.sum_const, s.card_neighborFinsetNat_posNat, nsmul_eq_mul]
        _ = ENNReal.ofReal (1 - p) := by
            have hd_pos : (0 : ℝ) < (s.degAtPos : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp
  · have hsub_not : ∀ s' : BGRWState, s.verts ⊆ s'.verts → s' ∉ A := fun s' hsub hs'A ↦ by
      obtain ⟨hs'f, hs'c⟩ := (hmemA s').mp hs'A
      have hsf : s.verts.Finite := (isFiniteBGRW_iff.mp hs'f).subset hsub
      have hsc := (Set.ncard_le_ncard hsub (isFiniteBGRW_iff.mp hs'f)).trans hs'c
      exact hxF (hsx ▸ ⟨(isFiniteTree_toTreeClass_iff s).mpr (isFiniteBGRW_iff.mpr hsf),
        by rwa [treeVertCard_toTreeClass]⟩)
    rw [hsx, indicator_of_notMem hxF, mul_zero, nonpos_iff_eq_zero, bgrwKernel_apply p s,
      add_apply, fsum_smul_dirac_apply _ _ _ hAm, Finset.sum_eq_zero fun y _ ↦ by
        rw [indicator_of_notMem (hsub_not _ (by
          rw [s.addLeafAtPos.verts_jumpTo, s.verts_addLeafAtPos]
          exact subset_insert _ _)), mul_zero], zero_add]; split_ifs with hd0
    · rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hAm,
        indicator_of_notMem (hsub_not s Subset.rfl), mul_zero]
    · rw [fsum_smul_dirac_apply _ _ _ hAm]; exact Finset.sum_eq_zero fun y _ ↦ by
        rw [indicator_of_notMem (hsub_not _ (by rw [s.verts_jumpTo])), mul_zero]
/-- For every `0 < p ≤ 1`, any finite measure `Q` invariant under `treeBGRWKernel p` assigns
measure `0` to `{x | IsFiniteTree x}`. -/
theorem invariant_setOf_isFiniteTree_eq_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (Q : Measure RootedTreeClass) [IsFiniteMeasure Q] (hQ : (treeBGRWKernel p).Invariant Q) :
    Q {x : RootedTreeClass | IsFiniteTree x} = 0 := by
  let F : ℕ → Set RootedTreeClass :=
    fun m ↦ {x : RootedTreeClass | IsFiniteTree x ∧ treeVertCard x ≤ m}
  have hF_zero : ∀ m : ℕ, Q (F m) = 0 := fun m ↦ by
    induction m with
    | zero =>
      refine measure_mono_null (fun x ⟨hx, h0⟩ ↦ ?_) measure_empty
      exact absurd hx.treeVertCard_pos (by omega)
    | succ m ih =>
      have hFm1 : MeasurableSet (F (m + 1)) :=
        measurableSet_isFiniteTree_and_treeVertCard_le (m + 1)
      have hae : ∀ᵐ x ∂Q, x ∉ F m := by
        rw [ae_iff, show {x : RootedTreeClass | ¬ x ∉ F m} = F m by ext; simp]; exact ih
      have hle : Q (F (m + 1)) ≤ ENNReal.ofReal (1 - p) * Q (F (m + 1)) := by
        calc Q (F (m + 1)) = (Q.bind (treeBGRWKernel p)) (F (m + 1)) :=
              congrArg (· (F (m + 1))) hQ.def.symm
          _ = ∫⁻ x, treeBGRWKernel p x (F (m + 1)) ∂Q :=
              Measure.bind_apply hFm1 (Kernel.measurable _).aemeasurable
          _ ≤ ∫⁻ x, ENNReal.ofReal (1 - p) * (F (m + 1)).indicator 1 x ∂Q :=
              lintegral_mono_ae (by
                filter_upwards [hae] with x hx
                exact treeBGRWKernel_finite_le_step hp0.le hp1 m x hx)
          _ = ENNReal.ofReal (1 - p) * Q (F (m + 1)) := by
              rw [lintegral_const_mul _ (measurable_one.indicator hFm1), lintegral_indicator hFm1]
              simp only [Pi.one_apply, setLIntegral_one]
      have hfin : Q (F (m + 1)) ≠ ⊤ := measure_ne_top Q _
      have hreal : (Q (F (m + 1))).toReal ≤ (1 - p) * (Q (F (m + 1))).toReal := by
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h1
      have h0 : (Q (F (m + 1))).toReal = 0 := by
        have := ENNReal.toReal_nonneg (a := Q (F (m + 1))); nlinarith
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hfin
  have hunion : {x : RootedTreeClass | IsFiniteTree x} = ⋃ m : ℕ, F m := by
    ext x; simp only [F, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun hx ↦ ⟨treeVertCard x, hx, le_rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hunion]; exact measure_iUnion_null hF_zero
/-- For every `0 < p ≤ 1`, any finite measure `Q` invariant under `treeBGRWKernel p` is supported
on infinite rooted trees (`∀ᵐ x ∂Q, IsInfiniteTree x`). -/
theorem invariant_isInfiniteTree_ae {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (Q : Measure RootedTreeClass) [IsFiniteMeasure Q] (hQ : (treeBGRWKernel p).Invariant Q) :
    ∀ᵐ x ∂Q, IsInfiniteTree x := by
  rw [ae_iff, show {x : RootedTreeClass | ¬ IsInfiniteTree x} = {x | IsFiniteTree x} by ext; simp]
  exact invariant_setOf_isFiniteTree_eq_zero hp0 hp1 Q hQ

end InfiniteTreeSupport

/-! ### 2. Tree Diameter and Boundary Counterexamples (`diameter ≤ h` and `p = 1`) -/

section BoundaryCounterexamples

/-- Diameter `sup {dist_T(u, v) : u, v ∈ V(T)}` of a finite rooted tree `[T, o] ∈ 𝒯_*`
(`0` on infinite rooted trees). -/
noncomputable def treeDiameter (x : RootedTreeClass) : ℕ := by
  classical
  exact if IsFiniteTree x then
    RootedCountableClass.lift
      (fun y ↦ sSup ((fun p : y.verts × y.verts ↦ y.graph.dist p.1 p.2) '' Set.univ))
      (fun _ _ ⟨e⟩ ↦ by
        congr 1; ext d; simp only [mem_image, mem_univ, true_and, Prod.exists]
        exact ⟨fun ⟨u, v, hd⟩ ↦ ⟨e u, e v, (e.toIso.dist_eq u v).trans hd⟩,
          fun ⟨u, v, hd⟩ ↦ ⟨e.symm u, e.symm v, (e.symm.toIso.dist_eq u v).trans hd⟩⟩) x.1.1
  else 0
/-- On any infinite rooted tree `x`, `treeDiameter x = 0`. -/
@[simp] theorem IsInfiniteTree.treeDiameter_eq_zero {x : RootedTreeClass}
    (hx : IsInfiniteTree x) : treeDiameter x = 0 := by
  classical
  unfold treeDiameter; exact ite_eq_right_iff.mpr fun hf ↦ (not_isFiniteTree_iff.mpr hx hf).elim
/-- Upper-bound characterization of `treeDiameter x` on a representative of a finite tree. -/
theorem IsFiniteTree.treeDiameter_le_iff_rep {x : RootedTreeClass} (hx : IsFiniteTree x)
    {d : ℕ} {y : RootedCountableGraph} (hy : RootedCountableClass.mk y = x.1.1) :
    treeDiameter x ≤ d ↔ ∀ u v : y.verts, y.graph.dist u v ≤ d := by
  classical
  have hy_fin : y.verts.Finite := by
    rwa [← not_isInfiniteTree_iff, isInfiniteTree_iff_rep hy, Set.not_infinite] at hx
  let _ : Finite y.verts := hy_fin.to_subtype
  have hne : ((fun p : y.verts × y.verts ↦ y.graph.dist p.1 p.2) '' Set.univ).Nonempty :=
    ⟨0, ⟨(y.root, y.root), trivial, SimpleGraph.dist_self⟩⟩
  unfold treeDiameter
  rw [ite_eq_left_iff.mpr fun hnf ↦ (hnf hx).elim, ← hy, RootedCountableClass.lift_mk,
    csSup_le_iff (Set.toFinite _).bddAbove hne]
  simp only [mem_image, mem_univ, true_and, Prod.exists]
  exact ⟨fun h u v ↦ h _ ⟨u, v, rfl⟩, fun h _ ⟨u, v, huv⟩ ↦ huv ▸ h u v⟩
private lemma isFiniteTree_mkTreeClass_of_finite {V : Type*} [Finite V] (G : SimpleGraph V)
    (hTree : G.IsTree) (hlf : G.IsLocallyFinite) (o : V) :
    IsFiniteTree (mkTreeClass G hTree hlf o) := by
  let g := RootedCountableGraph.ofCountable G hTree.connected o
  let e := RootedCountableGraph.ofCountablePointedIso G hTree.connected o
  rw [← not_isInfiniteTree_iff, isInfiniteTree_iff_rep (mkTreeClass_val G hTree hlf o).symm,
    Set.not_infinite]; let _ := Finite.of_equiv V e.toIso.toEquiv; exact Set.toFinite g.verts
private lemma treeDiameter_mkTreeClass_le_iff {V : Type*} [Finite V] (G : SimpleGraph V)
    (hTree : G.IsTree) (hlf : G.IsLocallyFinite) (o : V) {d : ℕ} :
    treeDiameter (mkTreeClass G hTree hlf o) ≤ d ↔ ∀ u v : V, G.dist u v ≤ d := by
  let e := RootedCountableGraph.ofCountablePointedIso G hTree.connected o
  rw [(isFiniteTree_mkTreeClass_of_finite G hTree hlf o).treeDiameter_le_iff_rep
    (mkTreeClass_val G hTree hlf o).symm]
  exact ⟨fun h u v ↦ by rw [← e.toIso.dist_eq u v]; exact h (e u) (e v),
    fun h u v ↦ by rw [← e.symm.toIso.dist_eq u v]; exact h (e.symm u) (e.symm v)⟩
private lemma pathGraph_walk_len_ge (n : ℕ) :
    ∀ {a b : Fin (n + 1)} (p : (pathGraph (n + 1)).Walk a b),
      max (a.1 - b.1) (b.1 - a.1) ≤ p.length
  | _, _, .nil => by simp
  | _, _, .cons hadj q => by
    have hq := pathGraph_walk_len_ge n q; rw [pathGraph_adj] at hadj
    simp only [Walk.length_cons]; omega
private def pathStepWalk (n : ℕ) :
    ∀ (a k : ℕ) (h : a + k ≤ n), (pathGraph (n + 1)).Walk ⟨a, by omega⟩ ⟨a + k, by omega⟩
  | _, 0, _ => .nil
  | a, k + 1, _ => (pathStepWalk n a k (by omega)).concat (pathGraph_adj.mpr (Or.inl rfl))
private lemma pathStepWalk_length (n a k : ℕ) (h : a + k ≤ n) :
    (pathStepWalk n a k h).length = k := by
  induction k with | zero => rfl | succ k ih => simp [pathStepWalk, ih (by omega)]
private lemma dist_pathGraph_le (n : ℕ) {i j : Fin (n + 1)} (hij : i.1 ≤ j.1) :
    (pathGraph (n + 1)).dist i j ≤ j.1 - i.1 := by
  have hj2 := j.2
  have heq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp only; omega)
  exact (SimpleGraph.dist_le ((pathStepWalk n i.1 (j.1 - i.1) (by omega)).copy rfl heq)).trans
    (by rw [Walk.length_copy, pathStepWalk_length])
private lemma dist_pathGraph_add_one (n : ℕ) (i j : Fin (n + 1)) :
    (pathGraph (n + 1)).dist i j = max (i.1 - j.1) (j.1 - i.1) := by
  refine le_antisymm ?_ ?_
  · rcases le_total i.1 j.1 with hij | hji
    · exact (dist_pathGraph_le n hij).trans (le_max_right _ _)
    · rw [SimpleGraph.dist_comm]; exact (dist_pathGraph_le n hji).trans (le_max_left _ _)
  · obtain ⟨p, hp⟩ := (connected_pathGraph_add_one n i j).exists_walk_length_eq_dist
    exact hp ▸ pathGraph_walk_len_ge n p
/-- The diameter of `[Q_ℓ, ℓ]` (`pathTreeClass ℓ`) equals `ℓ`. -/
@[simp] theorem treeDiameter_pathTreeClass (ℓ : ℕ) : treeDiameter (pathTreeClass ℓ) = ℓ := by
  rw [pathTreeClass_def]; refine le_antisymm ?_ ?_
  · rw [treeDiameter_mkTreeClass_le_iff]; intro u v; rw [dist_pathGraph_add_one]; omega
  · by_contra hlt
    have hle : treeDiameter (mkTreeClass (pathGraph (ℓ + 1)) (isTree_pathGraph_add_one ℓ)
        (IsLocallyFinite.of_finite _) (Fin.last ℓ)) ≤ ℓ - 1 := by omega
    have h0 := (treeDiameter_mkTreeClass_le_iff _ _ _ _).mp hle 0 (Fin.last ℓ)
    rw [dist_pathGraph_add_one] at h0
    rcases Nat.eq_zero_or_pos ℓ with rfl | _; exacts [by omega, by simp at h0; omega]
/-- Specialization `treeDiameter (pathTreeClass 1) = 1`. -/
theorem treeDiameter_pathTreeClass_one : treeDiameter (pathTreeClass 1) = 1 :=
  treeDiameter_pathTreeClass 1
/-- **Diameter-vs-height boundary counterexample**: although `pathTreeClass 1` is a finite rooted
tree of diameter `1 ≤ 2` (and height `1 < 2`), every finite measure `Q` invariant under
`treeBGRWKernel p` (`0 < p ≤ 1`) assigns zero mass to `{x | treeBall 2 x = pathTreeClass 1}`. -/
theorem invariant_treeBall_two_pathTreeClass_one_eq_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (Q : Measure RootedTreeClass) [IsFiniteMeasure Q] (hQ : (treeBGRWKernel p).Invariant Q) :
    Q {x : RootedTreeClass | treeBall 2 x = pathTreeClass 1} = 0 := by
  refine measure_mono_null (fun x (hx : treeBall 2 x = pathTreeClass 1) ↦ ?_)
    (invariant_setOf_isFiniteTree_eq_zero hp0 hp1 Q hQ); change IsFiniteTree x; by_contra hnf
  have h2 := (not_isFiniteTree_iff.mp hnf).treeHeight_treeBall 2
  rw [hx, treeHeight_pathTreeClass] at h2; omega
/-- Bundled witness for the `diameter ≤ h` vs `height = h` discrepancy at `h = 2`. -/
theorem errata_diameter_le_two_treeBall_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (Q : Measure RootedTreeClass) [IsFiniteMeasure Q] (hQ : (treeBGRWKernel p).Invariant Q) :
    IsFiniteTree (pathTreeClass 1) ∧ treeDiameter (pathTreeClass 1) ≤ 2 ∧
      treeHeight (pathTreeClass 1) = 1 ∧
      Q {x : RootedTreeClass | treeBall 2 x = pathTreeClass 1} = 0 ∧
      Q.real {x : RootedTreeClass | treeBall 2 x = pathTreeClass 1} = 0 := by
  have hz := invariant_treeBall_two_pathTreeClass_one_eq_zero hp0 hp1 Q hQ
  exact ⟨isFiniteTree_pathTreeClass 1, by simp, treeHeight_pathTreeClass 1, hz,
    by simp [Measure.real, hz]⟩
/-- The `7`-vertex path `Q_6` (`pathGraph 7`) rooted at its midpoint `3`, serving as a height-`3`
counterexample at `p = 1`. -/
noncomputable def midPath6Class : RootedTreeClass :=
  mkTreeClass (pathGraph 7) (isTree_pathGraph_add_one 6) (IsLocallyFinite.of_finite _) (3 : Fin 7)
/-- Definitional expansion of `midPath6Class`. -/
theorem midPath6Class_def :
    midPath6Class = mkTreeClass (pathGraph 7) (isTree_pathGraph_add_one 6)
      (IsLocallyFinite.of_finite _) (3 : Fin 7) := by rfl
/-- `midPath6Class` is a finite rooted tree. -/
theorem isFiniteTree_midPath6Class : IsFiniteTree midPath6Class := by
  rw [midPath6Class_def]; exact isFiniteTree_mkTreeClass_of_finite _ _ _ _
/-- The root degree of `midPath6Class` is `2`. -/
@[simp] theorem rootDeg_midPath6Class : rootDeg midPath6Class = 2 := by
  rw [midPath6Class_def, rootDeg_mkTreeClass]
  have hnb : (pathGraph 7).neighborSet (3 : Fin 7) = {(2 : Fin 7), (4 : Fin 7)} := by
    ext u
    simp only [mem_neighborSet, mem_insert_iff, mem_singleton_iff, pathGraph_adj, Fin.ext_iff]
    change (3 + 1 = u.1 ∨ u.1 + 1 = 3) ↔ u.1 = 2 ∨ u.1 = 4; omega
  rw [hnb, Set.ncard_pair (by decide)]
/-- The height of `midPath6Class` is `3`. -/
@[simp] theorem treeHeight_midPath6Class : treeHeight midPath6Class = 3 := by
  let g := RootedCountableGraph.ofCountable (pathGraph 7)
    (isTree_pathGraph_add_one 6).connected (3 : Fin 7)
  let e := RootedCountableGraph.ofCountablePointedIso (pathGraph 7)
    (isTree_pathGraph_add_one 6).connected (3 : Fin 7)
  have hmk : RootedCountableClass.mk g = midPath6Class.1.1 := by
    rw [midPath6Class_def, mkTreeClass_val]
  refine le_antisymm ?_ ?_
  · rw [isFiniteTree_midPath6Class.treeHeight_le_iff_rep hmk]; intro v
    have hd : g.graph.dist g.root v = (pathGraph 7).dist (3 : Fin 7) (e.symm v) := by
      rw [← e.symm.toIso.dist_eq g.root v, PointedIso.coe_toIso]
      exact congrArg ((pathGraph 7).dist · (e.symm v)) e.symm.map_root
    rw [hd, dist_pathGraph_add_one 6]; have hlt := (e.symm v).2
    change max (3 - (e.symm v).1) ((e.symm v).1 - 3) ≤ 3; omega
  · have hle := (isFiniteTree_midPath6Class.treeHeight_le_iff_rep hmk).mp le_rfl (e 0)
    have hd : g.graph.dist g.root (e 0) = (pathGraph 7).dist (3 : Fin 7) 0 := by
      have h1 := e.toIso.dist_eq (3 : Fin 7) 0
      simp only [PointedIso.coe_toIso, e.map_root] at h1; exact h1
    rw [hd, dist_pathGraph_add_one 6] at hle; simpa using hle
/-- The diameter of `midPath6Class` is `6`. -/
@[simp] theorem treeDiameter_midPath6Class : treeDiameter midPath6Class = 6 := by
  rw [midPath6Class_def]; refine le_antisymm ?_ ?_
  · rw [treeDiameter_mkTreeClass_le_iff]; intro u v; rw [dist_pathGraph_add_one 6]; omega
  · by_contra hlt
    have hle : treeDiameter (mkTreeClass (pathGraph 7) (isTree_pathGraph_add_one 6)
        (IsLocallyFinite.of_finite _) (3 : Fin 7)) ≤ 5 := by omega
    have h0 := (treeDiameter_mkTreeClass_le_iff _ _ _ _).mp hle (0 : Fin 7) (6 : Fin 7)
    rw [dist_pathGraph_add_one 6] at h0; simp at h0
private lemma pathGraph7_deg_two_of_dist_two {u : Fin 7}
    (hd : (pathGraph 7).dist (3 : Fin 7) u = 2) : 2 ≤ ((pathGraph 7).neighborSet u).ncard := by
  rw [dist_pathGraph_add_one 6] at hd; change max (3 - u.1) (u.1 - 3) = 2 at hd; have hu2 := u.2
  have hu15 : u = (1 : Fin 7) ∨ u = (5 : Fin 7) := by
    rcases Nat.le_or_le 3 u.1 with h | h
    · right; apply Fin.ext; change u.1 = 5; omega
    · left; apply Fin.ext; change u.1 = 1; omega
  rcases hu15 with rfl | rfl
  · exact (Set.ncard_pair (by decide : (0 : Fin 7) ≠ (2 : Fin 7))) ▸ Set.ncard_le_ncard
      (by rintro x (rfl | rfl) <;> simp [mem_neighborSet, pathGraph_adj]) (Set.toFinite _)
  · exact (Set.ncard_pair (by decide : (4 : Fin 7) ≠ (6 : Fin 7))) ▸ Set.ncard_le_ncard
      (by rintro x (rfl | rfl) <;> simp [mem_neighborSet, pathGraph_adj]) (Set.toFinite _)
private lemma not_treeBall_three_addLeaf_jumpTo_eq_midPath6Class (s : BGRWState) {z : ℕ}
    (hz : z ∈ s.addLeafAtPos.neighborFinsetNat s.posNat) :
    treeBall 3 (s.addLeafAtPos.jumpTo z).toTreeClass ≠ midPath6Class := by
  intro heq; let s' := s.addLeafAtPos.jumpTo z; let w := s.freshVertex
  have hzv : z ∈ s.addLeafAtPos.verts := s.addLeafAtPos.mem_of_mem_neighborFinsetNat hz
  have hs'_pos : s'.posNat = z := s.addLeafAtPos.posNat_jumpTo_of_mem hzv
  have hs'_deg : ∀ u, s'.degNat u = s.addLeafAtPos.degNat u := fun u ↦ by
    dsimp only [s']; rw [s.addLeafAtPos.jumpTo_of_mem hzv, s.addLeafAtPos.degNat_moveTo]
  have hzw : z ≠ w := fun hEq ↦ by
    have hrdeg := congrArg rootDeg heq
    rw [rootDeg_treeBall_of_one_le (by omega), rootDeg_toTreeClass, BGRWState.degAtPos_def,
      show (s.addLeafAtPos.jumpTo z).posNat = z from hs'_pos,
      show (s.addLeafAtPos.jumpTo z).degNat z = s.addLeafAtPos.degNat z from hs'_deg z,
      hEq, s.degNat_addLeafAtPos_freshVertex, rootDeg_midPath6Class] at hrdeg; omega
  have hz_nb : z ∈ s.neighborFinsetNat s.posNat := by
    rw [s.neighborFinsetNat_addLeafAtPos_posNat, Finset.mem_insert] at hz
    exact hz.resolve_left hzw
  have hdist_zw : s'.distNat s'.posNat w = 2 := by
    rw [hs'_pos]; dsimp only [s']; rw [s.addLeafAtPos.distNat_jumpTo,
      s.distNat_addLeafAtPos_freshVertex_right (s.mem_of_mem_neighborFinsetNat hz_nb),
      s.distNat_eq_one_iff_adjNat.mpr (s.adjNat_symm (s.mem_neighborFinsetNat.mp hz_nb))]
  have hw_v : w ∈ s'.verts := by
    dsimp only [s']; rw [s.addLeafAtPos.verts_jumpTo, s.verts_addLeafAtPos]; exact mem_insert _ _
  have hw_cb : (⟨w, hw_v⟩ : s'.verts) ∈ s'.graph.closedBallSet s'.pos 3 := by
    rw [mem_closedBallSet, ← (s'.isTree.connected s'.pos ⟨w, hw_v⟩).coe_dist_eq_edist,
      ← s'.distNat_coe, ← BGRWState.posNat_def, hdist_zw]; norm_cast
  let w_cb : s'.graph.closedBallSet s'.pos 3 := ⟨⟨w, hw_v⟩, hw_cb⟩
  have hw_cb_dist : (s'.graph.closedBallGraph s'.pos 3).dist
      (s'.graph.closedBallRoot s'.pos 3) w_cb = 2 := by
    apply Nat.cast_injective (R := ℕ∞)
    rw [((s'.graph.connected_closedBallGraph s'.pos 3) _ w_cb).coe_dist_eq_edist,
      edist_closedBallGraph_root]; change s'.graph.edist s'.pos ⟨w, hw_v⟩ = (2 : ℕ)
    rw [← (s'.isTree.connected s'.pos ⟨w, hw_v⟩).coe_dist_eq_edist,
      ← s'.distNat_coe, ← BGRWState.posNat_def, hdist_zw]
  have hw_cb_deg : ((s'.graph.closedBallGraph s'.pos 3).neighborSet w_cb).ncard ≤ 1 := by
    have hsub : Subtype.val '' ((s'.graph.closedBallGraph s'.pos 3).neighborSet w_cb) ⊆
        s'.graph.neighborSet ⟨w, hw_v⟩ := by
      rintro _ ⟨v, hv, rfl⟩; exact closedBallGraph_adj.mp hv
    have hnc_le : ((s'.graph.closedBallGraph s'.pos 3).neighborSet w_cb).ncard ≤
        (s'.graph.neighborSet ⟨w, hw_v⟩).ncard := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact Set.ncard_le_ncard hsub (s'.locallyFinite ⟨w, hw_v⟩)
    have hnc_w : (s'.graph.neighborSet ⟨w, hw_v⟩).ncard = 1 := by
      have himg : Subtype.val '' (s'.graph.neighborSet ⟨w, hw_v⟩) =
          (s'.neighborFinsetNat w : Set ℕ) := by
        ext a; simp only [mem_image, mem_neighborSet, Finset.mem_coe, s'.mem_neighborFinsetNat]
        exact ⟨fun ⟨b, hb, hba⟩ ↦ hba ▸ (s'.adjNat_coe _ _).mpr hb,
          fun ha ↦ ⟨⟨a, s'.adjNat_mem_right ha⟩, (s'.adjNat_coe _ _).mp ha, rfl⟩⟩
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset,
        ← BGRWState.degNat_def, hs'_deg, s.degNat_addLeafAtPos_freshVertex]
    omega
  change treeBall 3 s'.toTreeClass = midPath6Class at heq
  rw [BGRWState.toTreeClass_def, treeBall_mkTreeClass, midPath6Class_def] at heq
  obtain ⟨e⟩ := nonempty_pointedIso_of_mkTreeClass_eq _ _ _ _ heq
  have he_dist : (pathGraph 7).dist (3 : Fin 7) (e w_cb) = 2 := by
    have h1 := e.toIso.dist_eq (s'.graph.closedBallRoot s'.pos 3) w_cb
    rwa [PointedIso.coe_toIso, e.map_root, hw_cb_dist] at h1
  have himg : e.toIso '' ((s'.graph.closedBallGraph s'.pos 3).neighborSet w_cb) =
      (pathGraph 7).neighborSet (e w_cb) := by
    ext u; simp only [mem_image, mem_neighborSet]
    exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ e.toIso.map_adj_iff.mpr hv,
      fun hu ↦ ⟨e.toIso.symm u, by rwa [← e.toIso.map_adj_iff, e.toIso.apply_symm_apply],
        e.toIso.apply_symm_apply u⟩⟩
  have h2 := pathGraph7_deg_two_of_dist_two he_dist
  rw [← himg, Set.ncard_image_of_injective _ e.toIso.injective] at h2; omega
/-- From **every** initial rooted tree `y`, one step of `treeBGRWKernel 1` assigns probability `0`
to `{x | treeBall 3 x = midPath6Class}`. -/
theorem treeBGRWKernel_one_treeBall_three_midPath6Class (y : RootedTreeClass) :
    treeBGRWKernel 1 y {x : RootedTreeClass | treeBall 3 x = midPath6Class} = 0 := by
  let C := {x : RootedTreeClass | treeBall 3 x = midPath6Class}
  have hCm : MeasurableSet C := measurableSet_setOf_treeBall_eq 3 midPath6Class
  let s := repBGRWState y; rw [← repBGRWState_toTreeClass y, ← bgrwKernel_map_toTreeClass 1 s,
    Measure.map_apply measurable_toTreeClass hCm, bgrwKernel_apply 1 s, add_apply,
    clampProb_eq_self zero_le_one le_rfl, sub_self]
  have hAm : MeasurableSet (BGRWState.toTreeClass ⁻¹' C) := measurable_toTreeClass hCm
  have hg0 : ∀ z ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
      (BGRWState.toTreeClass ⁻¹' C).indicator (1 : BGRWState → ℝ≥0∞)
        (s.addLeafAtPos.jumpTo z) = 0 :=
    fun z hz ↦ indicator_of_notMem (not_treeBall_three_addLeaf_jumpTo_eq_midPath6Class s hz) _
  rw [fsum_smul_dirac_apply _ _ _ hAm,
    Finset.sum_eq_zero fun z hz ↦ by rw [hg0 z hz, mul_zero], zero_add]; split_ifs
  · simp
  · rw [fsum_smul_dirac_apply _ _ _ hAm]; simp
/-- **`p = 1` boundary counterexample**: for **every** measure `Q` invariant under
`treeBGRWKernel 1`, `Q {x | treeBall 3 x = midPath6Class} = 0`. -/
theorem invariant_one_treeBall_three_midPath6Class_eq_zero (Q : Measure RootedTreeClass)
    (hQ : (treeBGRWKernel 1).Invariant Q) :
    Q {x : RootedTreeClass | treeBall 3 x = midPath6Class} = 0 := by
  have hCm := measurableSet_setOf_treeBall_eq 3 midPath6Class
  rw [← hQ.def, Measure.bind_apply hCm (Kernel.measurable _).aemeasurable]
  simp [treeBGRWKernel_one_treeBall_three_midPath6Class]
/-- Bundled witness for the `p = 1` boundary counterexample `midPath6Class`. -/
theorem errata_p_eq_one_midPath6Class_zero (Q : Measure RootedTreeClass)
    (hQ : (treeBGRWKernel 1).Invariant Q) :
    IsFiniteTree midPath6Class ∧ treeHeight midPath6Class = 3 ∧ treeDiameter midPath6Class = 6 ∧
      Q {x : RootedTreeClass | treeBall 3 x = midPath6Class} = 0 ∧
      Q.real {x : RootedTreeClass | treeBall 3 x = midPath6Class} = 0 := by
  have hz := invariant_one_treeBall_three_midPath6Class_eq_zero Q hQ
  exact ⟨isFiniteTree_midPath6Class, treeHeight_midPath6Class, treeDiameter_midPath6Class,
    hz, by simp [Measure.real, hz]⟩

end BoundaryCounterexamples

/-! ### 3. Path-Plus-DFS Tree Creation and Cylinder Positivity for `0 < p < 1` -/

section DFSCylinderPositivity

private def IsAttachedTree {V : Type*} (T : SimpleGraph V) (a b : V)
    (s s' : BGRWState) (φ : V → ℕ) : Prop :=
  Function.Injective φ ∧ φ a = s.posNat ∧ (∀ v : V, v ≠ a → φ v ∉ s.verts) ∧
  s'.verts = s.verts ∪ Set.range φ ∧ s'.posNat = φ b ∧
  ∀ u w : ℕ, s'.adjNat u w ↔ s.adjNat u w ∨ ∃ x y : V, T.Adj x y ∧ u = φ x ∧ w = φ y
private lemma isAttachedTree_degAtPos_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    {a b : V} {s s' : BGRWState} {φ : V → ℕ} (h : IsAttachedTree T a b s s' φ) :
    s'.degAtPos ≤ s.degAtPos + Fintype.card V := by
  classical
  obtain ⟨_, hφa, hfresh, _, hpos, hadj⟩ := h
  have hsub : s'.neighborFinsetNat (φ b) ⊆
      s.neighborFinsetNat s.posNat ∪ Finset.univ.image φ := fun z hz ↦ by
    rcases (hadj _ _).mp (s'.mem_neighborFinsetNat.mp hz) with hsz | ⟨_, y, _, _, rfl⟩
    · have hba : b = a := by_contra fun hne ↦ hfresh b hne (s.adjNat_mem_left hsz)
      rw [hba, hφa] at hsz; exact Finset.mem_union_left _ (s.mem_neighborFinsetNat.mpr hsz)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)
  rw [BGRWState.degAtPos_def, hpos, BGRWState.degNat_def]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (s.card_neighborFinsetNat_posNat ▸ Nat.add_le_add_left Finset.card_image_le _))
private lemma addLeaf_jumpTo_fresh_props (s : BGRWState) :
    (s.addLeafAtPos.jumpTo s.freshVertex).posNat = s.freshVertex ∧
    (s.addLeafAtPos.jumpTo s.freshVertex).verts = insert s.freshVertex s.verts ∧
    (s.addLeafAtPos.jumpTo s.freshVertex).degAtPos ≤ 1 := by
  have hm : s.freshVertex ∈ s.addLeafAtPos.verts := s.verts_addLeafAtPos ▸ mem_insert _ _
  have hp := s.addLeafAtPos.posNat_jumpTo_of_mem hm
  refine ⟨hp, by rw [s.addLeafAtPos.verts_jumpTo, s.verts_addLeafAtPos], ?_⟩
  rw [BGRWState.degAtPos_def, hp, s.addLeafAtPos.jumpTo_of_mem hm,
    s.addLeafAtPos.degNat_moveTo, s.degNat_addLeafAtPos_freshVertex]
private lemma bgrwKernel_addLeaf_freshVertex_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {D : ℕ} {s : BGRWState} (hd : s.degAtPos ≤ D) :
    ENNReal.ofReal (p / (D + 1 : ℝ)) ≤
      (bgrwKernel p ^ 1) s {s.addLeafAtPos.jumpTo s.freshVertex} := by
  let s' := s.addLeafAtPos.jumpTo s.freshVertex
  have hmem : s.freshVertex ∈ s.addLeafAtPos.neighborFinsetNat s.posNat := by
    rw [s.neighborFinsetNat_addLeafAtPos_posNat]; exact Finset.mem_insert_self _ _
  calc ENNReal.ofReal (p / (D + 1 : ℝ))
      ≤ ENNReal.ofReal (p / (s.degAtPos + 1 : ℝ)) := ENNReal.ofReal_le_ofReal (by gcongr)
    _ = ENNReal.ofReal (p / (s.degAtPos + 1 : ℝ)) *
          ({s'} : Set BGRWState).indicator 1 (s.addLeafAtPos.jumpTo s.freshVertex) := by
        rw [show s.addLeafAtPos.jumpTo s.freshVertex = s' from rfl,
          indicator_of_mem (mem_singleton s'), Pi.one_apply, mul_one]
    _ ≤ ∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
          ENNReal.ofReal (p / (s.degAtPos + 1 : ℝ)) *
            ({s'} : Set BGRWState).indicator 1 (s.addLeafAtPos.jumpTo y) :=
        Finset.single_le_sum (f := fun y ↦ ENNReal.ofReal (p / (s.degAtPos + 1 : ℝ)) *
          ({s'} : Set BGRWState).indicator 1 (s.addLeafAtPos.jumpTo y)) (fun _ _ ↦ zero_le) hmem
    _ = (∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
          ENNReal.ofReal (clampProb p / (s.degAtPos + 1 : ℝ)) •
            Measure.dirac (s.addLeafAtPos.jumpTo y)) {s'} := by
        rw [fsum_smul_dirac_apply _ _ _ (measurableSet_singleton s'), clampProb_eq_self hp0 hp1]
    _ ≤ (bgrwKernel p ^ 1) s {s'} := by
        rw [pow_one, bgrwKernel_apply p s, add_apply]; exact le_add_of_nonneg_right zero_le
private lemma bgrwKernel_jumpTo_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {K : ℕ} {s : BGRWState} {z : ℕ} (hz : z ∈ s.neighborFinsetNat s.posNat)
    (hd : s.degAtPos ≤ K) :
    ENNReal.ofReal ((1 - p) / (K : ℝ)) ≤ (bgrwKernel p ^ 1) s {s.jumpTo z} := by
  let s' := s.jumpTo z; have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hd_pos : 0 < s.degAtPos := s.card_neighborFinsetNat_posNat ▸ Finset.card_pos.mpr ⟨z, hz⟩
  calc ENNReal.ofReal ((1 - p) / (K : ℝ))
      ≤ ENNReal.ofReal ((1 - p) / (s.degAtPos : ℝ)) := ENNReal.ofReal_le_ofReal (by gcongr)
    _ = ENNReal.ofReal ((1 - p) / (s.degAtPos : ℝ)) *
          ({s'} : Set BGRWState).indicator 1 (s.jumpTo z) := by
        rw [show s.jumpTo z = s' from rfl, indicator_of_mem (mem_singleton s'),
          Pi.one_apply, mul_one]
    _ ≤ ∑ y ∈ s.neighborFinsetNat s.posNat,
          ENNReal.ofReal ((1 - p) / (s.degAtPos : ℝ)) *
            ({s'} : Set BGRWState).indicator 1 (s.jumpTo y) :=
        Finset.single_le_sum (f := fun y ↦ ENNReal.ofReal ((1 - p) / (s.degAtPos : ℝ)) *
          ({s'} : Set BGRWState).indicator 1 (s.jumpTo y)) (fun _ _ ↦ zero_le) hz
    _ = (if s.degAtPos = 0 then ENNReal.ofReal (1 - clampProb p) • Measure.dirac s
          else ∑ y ∈ s.neighborFinsetNat s.posNat,
            ENNReal.ofReal ((1 - clampProb p) / (s.degAtPos : ℝ)) •
              Measure.dirac (s.jumpTo y)) {s'} := by
        rw [ite_eq_right_iff.mpr fun h0 ↦ (Nat.ne_of_gt hd_pos h0).elim,
          fsum_smul_dirac_apply _ _ _ (measurableSet_singleton s'), clampProb_eq_self hp0 hp1]
    _ ≤ (bgrwKernel p ^ 1) s {s'} := by
        rw [pow_one, bgrwKernel_apply p s, add_apply]; exact le_add_of_nonneg_left zero_le
private lemma treeCut_adj_iff {V : Type*} {T : SimpleGraph V} {S₁ : Set V} {a c : V}
    (hc : T.IsTreeCut S₁ a c) (hadj : T.Adj a c) (x y : V) :
    T.Adj x y ↔ (∃ hx : x ∈ S₁, ∃ hy : y ∈ S₁, (T.induce S₁).Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
      (∃ hx : x ∈ S₁ᶜ, ∃ hy : y ∈ S₁ᶜ, (T.induce S₁ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
      (x = a ∧ y = c) ∨ (x = c ∧ y = a) := by
  refine ⟨fun hxy ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx : x ∈ S₁ <;> by_cases hy : y ∈ S₁
    · exact Or.inl ⟨hx, hy, hxy⟩
    · rcases Sym2.eq_iff.mp (hc.sym2_eq hxy (Or.inl ⟨hx, hy⟩)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), (hc.v_notMem hx).elim]
    · rcases Sym2.eq_iff.mp (hc.sym2_eq hxy (Or.inr ⟨hy, hx⟩)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hx hc.u_mem).elim, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))]
    · exact Or.inr (Or.inl ⟨hx, hy, hxy⟩)
  · rcases h with ⟨_, _, h1⟩ | ⟨_, _, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h1, h2, hadj, hadj.symm]
private lemma isAttachedTree_glue_cut {V : Type*} {T : SimpleGraph V} {S₁ : Set V}
    [DecidablePred (· ∈ S₁)] {a b c : V} (hc : T.IsTreeCut S₁ a c) (hadj : T.Adj a c)
    {s s' : BGRWState} {φ₁ : ↥S₁ → ℕ} {φ₂ : ↥(S₁ᶜ : Set V) → ℕ}
    (hφ₁_inj : Function.Injective φ₁) (hφ₂_inj : Function.Injective φ₂)
    (hφ₁_a : φ₁ ⟨a, hc.u_mem⟩ = s.posNat) (hφ₁_fr : ∀ x : ↥S₁, x ≠ ⟨a, hc.u_mem⟩ → φ₁ x ∉ s.verts)
    (hφ₂_fr : ∀ y : ↥(S₁ᶜ : Set V), φ₂ y ∉ s.verts)
    (hdisj : ∀ (x : ↥S₁) (y : ↥(S₁ᶜ : Set V)), φ₁ x ≠ φ₂ y)
    (hverts : s'.verts = s.verts ∪ Set.range φ₁ ∪ Set.range φ₂)
    (hpos : s'.posNat = if hb : b ∈ S₁ then φ₁ ⟨b, hb⟩ else φ₂ ⟨b, hb⟩)
    (hadj' : ∀ u w : ℕ, s'.adjNat u w ↔
      s.adjNat u w ∨ (u = φ₁ ⟨a, hc.u_mem⟩ ∧ w = φ₂ ⟨c, hc.v_notMem⟩) ∨
      (u = φ₂ ⟨c, hc.v_notMem⟩ ∧ w = φ₁ ⟨a, hc.u_mem⟩) ∨
      (∃ x y : ↥S₁, (T.induce S₁).Adj x y ∧ u = φ₁ x ∧ w = φ₁ y) ∨
      (∃ x y : ↥(S₁ᶜ : Set V), (T.induce S₁ᶜ).Adj x y ∧ u = φ₂ x ∧ w = φ₂ y)) :
    IsAttachedTree T a b s s' (fun v ↦ if hv : v ∈ S₁ then φ₁ ⟨v, hv⟩ else φ₂ ⟨v, hv⟩) := by
  let φ : V → ℕ := fun v ↦ if hv : v ∈ S₁ then φ₁ ⟨v, hv⟩ else φ₂ ⟨v, hv⟩
  have hS₁ : ∀ v (hv : v ∈ S₁), φ v = φ₁ ⟨v, hv⟩ := fun v hv ↦ by dsimp only [φ]; split_ifs; rfl
  have hS₂ : ∀ v (hv : v ∉ S₁), φ v = φ₂ ⟨v, hv⟩ := fun v hv ↦ by dsimp only [φ]; split_ifs; rfl
  change IsAttachedTree T a b s s' φ; refine ⟨?_, by rw [hS₁ a hc.u_mem, hφ₁_a], ?_, ?_, hpos, ?_⟩
  · intro x y hxy; by_cases hx : x ∈ S₁ <;> by_cases hy : y ∈ S₁
    · rw [hS₁ x hx, hS₁ y hy] at hxy; exact congrArg Subtype.val (hφ₁_inj hxy)
    · rw [hS₁ x hx, hS₂ y hy] at hxy; exact (hdisj _ _ hxy).elim
    · rw [hS₂ x hx, hS₁ y hy] at hxy; exact (hdisj _ _ hxy.symm).elim
    · rw [hS₂ x hx, hS₂ y hy] at hxy; exact congrArg Subtype.val (hφ₂_inj hxy)
  · intro v hva; by_cases hv : v ∈ S₁
    · rw [hS₁ v hv]; exact hφ₁_fr ⟨v, hv⟩ (Subtype.coe_ne_coe.mp hva)
    · rw [hS₂ v hv]; exact hφ₂_fr ⟨v, hv⟩
  · ext u; rw [hverts]; simp -zeta only [mem_union, mem_range]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with (hu | ⟨x, rfl⟩) | ⟨y, rfl⟩
      exacts [Or.inl hu, Or.inr ⟨x.1, hS₁ x.1 x.2⟩, Or.inr ⟨y.1, hS₂ y.1 y.2⟩]
    · rcases h with hu | ⟨v, rfl⟩
      · exact Or.inl (Or.inl hu)
      · by_cases hv : v ∈ S₁
        · rw [hS₁ v hv]; exact Or.inl (Or.inr ⟨⟨v, hv⟩, rfl⟩)
        · rw [hS₂ v hv]; exact Or.inr ⟨⟨v, hv⟩, rfl⟩
  · intro u w; rw [hadj']; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩
      exacts [Or.inl h0,
        Or.inr ⟨a, c, hadj, (hS₁ a hc.u_mem).symm, (hS₂ c hc.v_notMem).symm⟩,
        Or.inr ⟨c, a, hadj.symm, (hS₂ c hc.v_notMem).symm, (hS₁ a hc.u_mem).symm⟩,
        Or.inr ⟨x.1, y.1, hxy, (hS₁ x.1 x.2).symm, (hS₁ y.1 y.2).symm⟩,
        Or.inr ⟨x.1, y.1, hxy, (hS₂ x.1 x.2).symm, (hS₂ y.1 y.2).symm⟩]
    · rcases h with hs_uw | ⟨x, y, hxy, rfl, rfl⟩
      · exact Or.inl hs_uw
      · rcases (treeCut_adj_iff hc hadj x y).mp hxy with
          ⟨hx, hy, h1⟩ | ⟨hx, hy, h2⟩ | ⟨hxa, hyc⟩ | ⟨hxc, hya⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨x, hx⟩, ⟨y, hy⟩, h1, hS₁ x hx, hS₁ y hy⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨x, hx⟩, ⟨y, hy⟩, h2, hS₂ x hx, hS₂ y hy⟩)))
        · rw [hxa, hyc, hS₁ a hc.u_mem, hS₂ c hc.v_notMem]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · rw [hxc, hya, hS₂ c hc.v_notMem, hS₁ a hc.u_mem]
          exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
private lemma tree_dist_le_card_sub_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (a b : V) : T.dist a b ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨p, hp, hlen⟩ := (hT.connected a b).exists_path_of_dist
  have hcard : p.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen] at hcard; omega
private def liftWalkToSubtype {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {x y : V} (q : G.Walk x y) (hq : ∀ z ∈ q.support, z ∈ S),
      (G.induce S).Walk ⟨x, hq x q.start_mem_support⟩ ⟨y, hq y q.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons hadj r, hq =>
    .cons (induce_adj.mpr hadj) (liftWalkToSubtype r fun z hz ↦ hq z (.tail _ hz))
private lemma liftWalkToSubtype_support {V : Type*} {G : SimpleGraph V} {S : Set V}
    {x y : V} (q : G.Walk x y) (hq : ∀ z ∈ q.support, z ∈ S) :
    (liftWalkToSubtype q hq).support.map Subtype.val = q.support := by
  induction q with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) (ih _)
private lemma liftWalkToSubtype_length {V : Type*} {G : SimpleGraph V} {S : Set V}
    {x y : V} (q : G.Walk x y) (hq : ∀ z ∈ q.support, z ∈ S) :
    (liftWalkToSubtype q hq).length = q.length := by
  induction q with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ (ih _)
private lemma exists_attachedTree_singleton_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (T : SimpleGraph V) (_ : T.IsTree)
      (_ : Fintype.card V = n) (a b : V) (D : ℕ),
      ∃ c : ℝ≥0∞, 0 < c ∧ ∀ s : BGRWState, s.degAtPos ≤ D →
        ∃ (s' : BGRWState) (φ : V → ℕ), IsAttachedTree T a b s s' φ ∧
          c ≤ (bgrwKernel p ^ (2 * (Fintype.card V - 1) - T.dist a b)) s {s'} := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ T hT hn a b D; classical
    by_cases hcard1 : n ≤ 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (hn ▸ hcard1)
      have hab : a = b := Subsingleton.elim a b; subst hab
      refine ⟨1, zero_lt_one, fun s _ ↦ ⟨s, fun _ ↦ s.posNat, ?_, ?_⟩⟩
      · refine ⟨fun x y _ ↦ Subsingleton.elim x y, rfl,
          fun v hv ↦ (hv (Subsingleton.elim v a)).elim, ?_, rfl, fun u w ↦ ?_⟩
        · ext u; simp only [mem_union, mem_range, iff_self_or]
          rintro ⟨_, rfl⟩; exact s.posNat_mem_verts
        · exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨x, y, hxy, _, _⟩ ↦
            (T.loopless.irrefl x (Subsingleton.elim x y ▸ hxy)).elim⟩
      · rw [show 2 * (Fintype.card V - 1) - T.dist a a = 0 by omega, pow_zero, Kernel.one_def,
          Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton s)]; simp
    · push Not at hcard1; by_cases hab : a = b
      · subst hab; obtain ⟨w, hwa⟩ := Fintype.exists_ne_of_one_lt_card (hn ▸ hcard1) a
        obtain ⟨P, _, _⟩ := (hT.connected a w).exists_path_of_dist; cases P with
        | nil => exact (hwa rfl).elim
        | @cons _ c _ hadj _ =>
          let S₁ : Set V := T.bridgeReachSet a c
          have hc_cut : T.IsTreeCut S₁ a c := hT.isTreeCut_bridgeReachSet hadj
          let n₁ := Fintype.card ↥S₁; let n₂ := Fintype.card ↥(S₁ᶜ : Set V)
          have hsum : n₁ + n₂ = n :=
            hn ▸ Fintype.card_sum.symm.trans (Fintype.card_congr (Equiv.Set.sumCompl S₁))
          have h1_pos : 1 ≤ n₁ := Fintype.card_pos_iff.mpr ⟨⟨a, hc_cut.u_mem⟩⟩
          have h2_pos : 1 ≤ n₂ := Fintype.card_pos_iff.mpr ⟨⟨c, hc_cut.v_notMem⟩⟩
          obtain ⟨c₂, hc₂_pos, ih₂⟩ := ih n₂ (by omega) (T.induce S₁ᶜ)
            (hc_cut.isTree_right hT) rfl ⟨c, hc_cut.v_notMem⟩ ⟨c, hc_cut.v_notMem⟩ 1
          obtain ⟨c₁, hc₁_pos, ih₁⟩ := ih n₁ (by omega) (T.induce S₁)
            (hc_cut.isTree_left hT) rfl ⟨a, hc_cut.u_mem⟩ ⟨a, hc_cut.u_mem⟩ (D + 1)
          simp only [SimpleGraph.dist_self, Nat.sub_zero] at ih₁ ih₂ ⊢
          let c_add := ENNReal.ofReal (p / (D + 1 : ℝ))
          let c_back := ENNReal.ofReal ((1 - p) / ((n₂ + 1 : ℕ) : ℝ))
          have hc_add_p : 0 < c_add := ENNReal.ofReal_pos.mpr (by positivity)
          have hc_back_p : 0 < c_back :=
            ENNReal.ofReal_pos.mpr (div_pos (by linarith) (by positivity))
          refine ⟨c_add * (c₂ * (c_back * c₁)),
            ENNReal.mul_pos hc_add_p.ne' (ENNReal.mul_pos hc₂_pos.ne'
              (ENNReal.mul_pos hc_back_p.ne' hc₁_pos.ne').ne').ne', fun s hsD ↦ ?_⟩
          let uc := s.freshVertex; let s₁ := s.addLeafAtPos.jumpTo uc
          obtain ⟨hs₁_pos, hs₁_verts, hs₁_deg⟩ := addLeaf_jumpTo_fresh_props s
          obtain ⟨s₂, φ₂, hAtt₂, hprob₂⟩ := ih₂ s₁ hs₁_deg
          have ⟨hφ₂_inj, hφ₂_c, hφ₂_fr, hs₂_verts, hs₂_pos, hs₂_adj⟩ := hAtt₂
          have hφ₂_not_s : ∀ y : ↥(S₁ᶜ : Set V), φ₂ y ∉ s.verts := fun y hm ↦ by
            by_cases hyc : y = ⟨c, hc_cut.v_notMem⟩
            · rw [hyc, hφ₂_c, hs₁_pos] at hm; exact s.freshVertex_not_mem_verts hm
            · exact hφ₂_fr y hyc (hs₁_verts ▸ mem_insert_of_mem _ hm)
          have hback_nb : s.posNat ∈ s₂.neighborFinsetNat s₂.posNat := by
            rw [s₂.mem_neighborFinsetNat, hs₂_pos, hφ₂_c, hs₁_pos, hs₂_adj]; refine Or.inl ?_
            dsimp only [s₁]; rw [s.addLeafAtPos.adjNat_jumpTo, s.adjNat_addLeafAtPos]
            exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          have hs₂_deg : s₂.degAtPos ≤ n₂ + 1 :=
            (isAttachedTree_degAtPos_le hAtt₂).trans
              (Nat.add_comm 1 n₂ ▸ Nat.add_le_add_right hs₁_deg n₂)
          let s₃ := s₂.jumpTo s.posNat
          have hpos_m₂ : s.posNat ∈ s₂.verts := s₂.mem_of_mem_neighborFinsetNat hback_nb
          have hs₃_pos : s₃.posNat = s.posNat := s₂.posNat_jumpTo_of_mem hpos_m₂
          have hs₃_verts : s₃.verts = s₂.verts := s₂.verts_jumpTo s.posNat
          have hs₃_deg : s₃.degAtPos ≤ D + 1 := by
            have hnb_eq : s₃.neighborFinsetNat s.posNat =
                s.addLeafAtPos.neighborFinsetNat s.posNat := by
              ext z; dsimp only [s₃]; rw [s₂.jumpTo_of_mem hpos_m₂, s₂.neighborFinsetNat_moveTo,
                s₂.mem_neighborFinsetNat, s.addLeafAtPos.mem_neighborFinsetNat, hs₂_adj]
              dsimp only [s₁]; rw [s.addLeafAtPos.adjNat_jumpTo]
              exact ⟨fun h ↦ h.elim id fun ⟨x, _, _, hpx, _⟩ ↦
                (hφ₂_not_s x (hpx ▸ s.posNat_mem_verts)).elim, Or.inl⟩
            rw [BGRWState.degAtPos_def, hs₃_pos, BGRWState.degNat_def, hnb_eq,
              ← BGRWState.degNat_def, s.degNat_addLeafAtPos_posNat]; omega
          obtain ⟨s₄, φ₁, hAtt₁, hprob₁⟩ := ih₁ s₃ hs₃_deg
          have ⟨hφ₁_inj, hφ₁_a, hφ₁_fr, hs₄_verts, hs₄_pos, hs₄_adj⟩ := hAtt₁
          have hφ₁_a' : φ₁ ⟨a, hc_cut.u_mem⟩ = s.posNat := hφ₁_a.trans hs₃_pos
          have hφ₂_c' : φ₂ ⟨c, hc_cut.v_notMem⟩ = uc := hφ₂_c.trans hs₁_pos
          have hAtt : IsAttachedTree T a a s s₄
              (fun v ↦ if hv : v ∈ S₁ then φ₁ ⟨v, hv⟩ else φ₂ ⟨v, hv⟩) := by
            refine isAttachedTree_glue_cut hc_cut hadj hφ₁_inj hφ₂_inj hφ₁_a'
              (fun x hxa hm ↦ hφ₁_fr x hxa
                (by rw [hs₃_verts, hs₂_verts, hs₁_verts]; exact Or.inl (mem_insert_of_mem _ hm)))
              hφ₂_not_s (fun x y hxy ↦ by
                by_cases hxa : x = ⟨a, hc_cut.u_mem⟩
                · exact hφ₂_not_s y (hxy ▸ hxa ▸ hφ₁_a' ▸ s.posNat_mem_verts)
                · exact hφ₁_fr x hxa (by rw [hs₃_verts, hs₂_verts, hxy]; exact Or.inr ⟨y, rfl⟩))
              ?_ (by rw [hs₄_pos]; split_ifs with h; exacts [rfl, (h hc_cut.u_mem).elim]) ?_
            · ext u; rw [hs₄_verts, hs₃_verts, hs₂_verts, hs₁_verts]
              simp only [mem_union, mem_insert_iff, mem_range]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · rcases h with ((rfl | hu) | ⟨y, rfl⟩) | ⟨x, rfl⟩
                exacts [Or.inr ⟨_, hφ₂_c'⟩, Or.inl (Or.inl hu), Or.inr ⟨y, rfl⟩,
                  Or.inl (Or.inr ⟨x, rfl⟩)]
              · rcases h with (hu | ⟨x, rfl⟩) | ⟨y, rfl⟩
                exacts [Or.inl (Or.inl (Or.inr hu)), Or.inr ⟨x, rfl⟩, Or.inl (Or.inr ⟨y, rfl⟩)]
            · intro u w; rw [hs₄_adj]; dsimp only [s₃]; rw [s₂.adjNat_jumpTo, hs₂_adj]
              dsimp only [s₁]; rw [s.addLeafAtPos.adjNat_jumpTo, s.adjNat_addLeafAtPos,
                hφ₁_a', hφ₂_c']; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · rcases h with ((h0 | h1 | h2) | h3) | h4
                exacts [Or.inl h0, Or.inr (Or.inr (Or.inl h1)), Or.inr (Or.inl h2),
                  Or.inr (Or.inr (Or.inr (Or.inr h3))), Or.inr (Or.inr (Or.inr (Or.inl h4)))]
              · rcases h with h0 | h2 | h1 | h4 | h3
                exacts [Or.inl (Or.inl (Or.inl h0)), Or.inl (Or.inl (Or.inr (Or.inr h2))),
                  Or.inl (Or.inl (Or.inr (Or.inl h1))), Or.inr h4, Or.inl (Or.inr h3)]
          have hp_add := bgrwKernel_addLeaf_freshVertex_ge hp0.le hp1.le hsD
          have hp_back := bgrwKernel_jumpTo_ge hp0.le hp1.le hback_nb hs₂_deg
          refine ⟨s₄, _, hAtt, ?_⟩
          rw [show 2 * (Fintype.card V - 1) = 1 + (2 * (n₂ - 1) + (1 + 2 * (n₁ - 1))) by omega]
          exact (mul_le_mul' hp_add (mul_le_mul' hprob₂ (mul_le_mul' hp_back hprob₁))).trans
            ((mul_le_mul_right (mul_le_mul_right
                (Kernel.pow_apply_singleton_mul_le_pow_add_apply _ _ _ _ _) _) _).trans
              ((mul_le_mul_right
                  (Kernel.pow_apply_singleton_mul_le_pow_add_apply _ _ _ _ _) _).trans
                (Kernel.pow_apply_singleton_mul_le_pow_add_apply _ _ _ _ _)))
      · obtain ⟨P, hP, hPlen⟩ := (hT.connected a b).exists_path_of_dist; cases P with
        | nil => exact (hab rfl).elim
        | @cons _ c _ hadj Q =>
          obtain ⟨hQ, ha_not_Q⟩ := (Walk.cons_isPath_iff hadj Q).mp hP
          let S₁ : Set V := T.bridgeReachSet a c
          have hc_cut : T.IsTreeCut S₁ a c := hT.isTreeCut_bridgeReachSet hadj
          have hQ_supp : ∀ z ∈ Q.support, z ∈ S₁ᶜ := fun z hz hm₁ ↦ by
            have hno_edge : s(a, c) ∉ (Q.takeUntil z hz).edges := fun he ↦
              ha_not_Q (Walk.support_takeUntil_subset_support Q hz
                ((Q.takeUntil z hz).fst_mem_support_of_mem_edges he))
            exact hc_cut.v_notMem ((hc_cut.mem_iff_of_walk_notMem_edges hno_edge).mpr hm₁)
          have hb₂ : b ∈ S₁ᶜ := hQ_supp b Q.end_mem_support
          have hQ₂_path : (liftWalkToSubtype Q hQ_supp).IsPath := Walk.IsPath.mk'
            (.of_map Subtype.val ((liftWalkToSubtype_support Q hQ_supp).symm ▸ hQ.support_nodup))
          have hT₂ := hc_cut.isTree_right hT
          have hd₂_eq : (T.induce S₁ᶜ).dist ⟨c, hc_cut.v_notMem⟩ ⟨b, hb₂⟩ = Q.length := by
            obtain ⟨R, hR, hRlen⟩ :=
              (hT₂.connected ⟨c, hc_cut.v_notMem⟩ ⟨b, hb₂⟩).exists_path_of_dist
            rw [← hRlen, ← (hT₂.existsUnique_path _ _).unique hQ₂_path hR,
              liftWalkToSubtype_length]
          have hdist : T.dist a b = (T.induce S₁ᶜ).dist ⟨c, hc_cut.v_notMem⟩ ⟨b, hb₂⟩ + 1 := by
            rw [hd₂_eq, ← hPlen]; rfl
          let n₁ := Fintype.card ↥S₁; let n₂ := Fintype.card ↥(S₁ᶜ : Set V)
          have hsum : n₁ + n₂ = n :=
            hn ▸ Fintype.card_sum.symm.trans (Fintype.card_congr (Equiv.Set.sumCompl S₁))
          have h1_pos : 1 ≤ n₁ := Fintype.card_pos_iff.mpr ⟨⟨a, hc_cut.u_mem⟩⟩
          have h2_pos : 1 ≤ n₂ := Fintype.card_pos_iff.mpr ⟨⟨c, hc_cut.v_notMem⟩⟩
          obtain ⟨c₁, hc₁_pos, ih₁⟩ := ih n₁ (by omega) (T.induce S₁)
            (hc_cut.isTree_left hT) rfl ⟨a, hc_cut.u_mem⟩ ⟨a, hc_cut.u_mem⟩ D
          simp only [SimpleGraph.dist_self, Nat.sub_zero] at ih₁
          obtain ⟨c₂, hc₂_pos, ih₂⟩ := ih n₂ (by omega) (T.induce S₁ᶜ) hT₂ rfl
            ⟨c, hc_cut.v_notMem⟩ ⟨b, hb₂⟩ 1
          let d₂ := (T.induce S₁ᶜ).dist ⟨c, hc_cut.v_notMem⟩ ⟨b, hb₂⟩
          have hd₂_le : d₂ ≤ n₂ - 1 := tree_dist_le_card_sub_one hT₂ _ _
          let c_add := ENNReal.ofReal (p / ((D + n₁ : ℕ) + 1 : ℝ))
          have hc_add_p : 0 < c_add := ENNReal.ofReal_pos.mpr (by positivity)
          refine ⟨c₁ * (c_add * c₂),
            ENNReal.mul_pos hc₁_pos.ne' (ENNReal.mul_pos hc_add_p.ne' hc₂_pos.ne').ne',
            fun s hsD ↦ ?_⟩
          obtain ⟨s₁, φ₁, hAtt₁, hprob₁⟩ := ih₁ s hsD
          have ⟨hφ₁_inj, hφ₁_a, hφ₁_fr, hs₁_verts, hs₁_pos, hs₁_adj⟩ := hAtt₁
          have hs₁_deg : s₁.degAtPos ≤ D + n₁ :=
            (isAttachedTree_degAtPos_le hAtt₁).trans (Nat.add_le_add_right hsD n₁)
          let uc := s₁.freshVertex; let s₂ := s₁.addLeafAtPos.jumpTo uc
          obtain ⟨hs₂_pos, hs₂_verts, hs₂_deg⟩ := addLeaf_jumpTo_fresh_props s₁
          obtain ⟨s₃, φ₂, hAtt₂, hprob₂⟩ := ih₂ s₂ hs₂_deg
          have ⟨hφ₂_inj, hφ₂_c, hφ₂_fr, hs₃_verts, hs₃_pos, hs₃_adj⟩ := hAtt₂
          have hφ₂_c' : φ₂ ⟨c, hc_cut.v_notMem⟩ = uc := hφ₂_c.trans hs₂_pos
          have hφ₂_not_s₁ : ∀ y : ↥(S₁ᶜ : Set V), φ₂ y ∉ s₁.verts := fun y hm ↦ by
            by_cases hyc : y = ⟨c, hc_cut.v_notMem⟩
            · rw [hyc, hφ₂_c'] at hm; exact s₁.freshVertex_not_mem_verts hm
            · exact hφ₂_fr y hyc (hs₂_verts ▸ mem_insert_of_mem _ hm)
          have hAtt : IsAttachedTree T a b s s₃
              (fun v ↦ if hv : v ∈ S₁ then φ₁ ⟨v, hv⟩ else φ₂ ⟨v, hv⟩) := by
            refine isAttachedTree_glue_cut hc_cut hadj hφ₁_inj hφ₂_inj hφ₁_a hφ₁_fr
              (fun y hm ↦ hφ₂_not_s₁ y (hs₁_verts ▸ Or.inl hm))
              (fun x y hxy ↦ hφ₂_not_s₁ y (by rw [hs₁_verts, ← hxy]; exact Or.inr ⟨x, rfl⟩))
              ?_ (by rw [hs₃_pos]; split_ifs with h; exacts [(hb₂ h).elim, rfl]) ?_
            · ext u; rw [hs₃_verts, hs₂_verts, hs₁_verts]
              simp only [mem_union, mem_insert_iff, mem_range]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · rcases h with (rfl | hu | ⟨x, rfl⟩) | ⟨y, rfl⟩
                exacts [Or.inr ⟨_, hφ₂_c'⟩, Or.inl (Or.inl hu),
                  Or.inl (Or.inr ⟨x, rfl⟩), Or.inr ⟨y, rfl⟩]
              · rcases h with (hu | ⟨x, rfl⟩) | ⟨y, rfl⟩
                exacts [Or.inl (Or.inr (Or.inl hu)), Or.inl (Or.inr (Or.inr ⟨x, rfl⟩)),
                  Or.inr ⟨y, rfl⟩]
            · intro u w; rw [hs₃_adj]; dsimp only [s₂]
              rw [s₁.addLeafAtPos.adjNat_jumpTo, s₁.adjNat_addLeafAtPos, hs₁_adj, hs₁_pos,
                hφ₁_a, hφ₂_c']; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · rcases h with ((h0 | h3) | h2 | h1) | h4
                exacts [Or.inl h0, Or.inr (Or.inr (Or.inr (Or.inl h3))),
                  Or.inr (Or.inr (Or.inl h2)), Or.inr (Or.inl h1),
                  Or.inr (Or.inr (Or.inr (Or.inr h4)))]
              · rcases h with h0 | h1 | h2 | h3 | h4
                exacts [Or.inl (Or.inl (Or.inl h0)), Or.inl (Or.inr (Or.inr h1)),
                  Or.inl (Or.inr (Or.inl h2)), Or.inl (Or.inl (Or.inr h3)), Or.inr h4]
          have hp_add := bgrwKernel_addLeaf_freshVertex_ge hp0.le hp1.le hs₁_deg
          have ht_eq : 2 * (n₁ - 1) + (1 + (2 * (n₂ - 1) - d₂)) =
              2 * (Fintype.card V - 1) - T.dist a b := by
            rw [hdist, hn]; change _ = 2 * (n - 1) - (d₂ + 1); omega
          refine ⟨s₃, _, hAtt, ?_⟩; rw [← ht_eq]
          exact (mul_le_mul' hprob₁ (mul_le_mul' hp_add hprob₂)).trans
            ((mul_le_mul_right
                (Kernel.pow_apply_singleton_mul_le_pow_add_apply _ _ _ _ _) _).trans
              (Kernel.pow_apply_singleton_mul_le_pow_add_apply _ _ _ _ _))
private lemma treeBall_eq_of_isAttachedTree {W : Type*} [Finite W] {S : SimpleGraph W}
    (hS : S.IsTree) {x₁ o₀ : W} {h : ℕ} (hdist_x₁ : S.dist o₀ x₁ = h)
    (hheight : ∀ w : W, S.dist o₀ w ≤ h) {s s' : BGRWState} {φ : W → ℕ}
    (hAtt : IsAttachedTree S x₁ o₀ s s' φ) :
    treeBall h s'.toTreeClass = mkTreeClass S hS (IsLocallyFinite.of_finite S) o₀ := by
  obtain ⟨hφ_inj, _, hfresh, hs'_verts, hs'_pos, hs'_adj⟩ := hAtt
  let φSub : W → s'.verts := fun w ↦ ⟨φ w, hs'_verts ▸ Or.inr ⟨w, rfl⟩⟩
  have hadj_φ : ∀ a b : W, s'.graph.Adj (φSub a) (φSub b) ↔ S.Adj a b := fun a b ↦ by
    rw [← s'.adjNat_coe, hs'_adj]; refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨a, b, h, rfl, rfl⟩⟩
    rcases h with hs_ab | ⟨a', b', hab', ha', hb'⟩
    · have ha : a = x₁ := by_contra fun hne ↦ hfresh a hne (s.adjNat_mem_left hs_ab)
      have hb : b = x₁ := by_contra fun hne ↦ hfresh b hne (s.adjNat_mem_right hs_ab)
      subst ha; subst hb; exact (s.not_adjNat_self _ hs_ab).elim
    · exact (hφ_inj ha') ▸ (hφ_inj hb') ▸ hab'
  let emb : S ↪g s'.graph := ⟨⟨φSub, fun a b h ↦ hφ_inj (congrArg Subtype.val h)⟩, hadj_φ _ _⟩
  have hemb_root : emb o₀ = s'.pos := Subtype.ext hs'_pos.symm
  have hcb_in : ∀ w : W, emb w ∈ s'.graph.closedBallSet s'.pos h := fun w ↦ by
    rw [mem_closedBallSet, ← hemb_root]; exact (emb.toHom.edist_le o₀ w).trans
      (((hS.connected o₀ w).coe_dist_eq_edist.symm).trans_le (Nat.cast_le.mpr (hheight w)))
  have hwalk_exit : ∀ {a b : s'.verts} (q : s'.graph.Walk a b) (w : W),
      a = emb w → b.1 ∉ Set.range φ → S.dist w x₁ + 1 ≤ q.length := by
    intro a b q; induction q with
    | nil => intro w rfl hb; exact (hb ⟨w, rfl⟩).elim
    | @cons _ c _ hadj_ac r ih =>
      intro w rfl hb; by_cases hc : c.1 ∈ Set.range φ
      · rcases hc with ⟨w', hw'⟩; have hc_eq : c = emb w' := Subtype.ext hw'.symm
        have hS_adj : S.Adj w w' := (hadj_φ w w').mp (by
          change s'.graph.Adj (emb w) (emb w'); rwa [← hc_eq])
        obtain ⟨pw', hpw'⟩ := (hS.connected w' x₁).exists_walk_length_eq_dist
        have htri : S.dist w x₁ ≤ 1 + S.dist w' x₁ :=
          (SimpleGraph.dist_le (Walk.cons hS_adj pw')).trans_eq
            (by rw [Walk.length_cons, hpw', add_comm])
        have ihr := ih w' hc_eq hb; simp only [Walk.length_cons]; omega
      · rcases (hs'_adj _ _).mp ((s'.adjNat_coe (emb w) c).mpr hadj_ac) with
            hs_wc | ⟨_, y, _, _, hcy⟩
        · have hwx₁ : w = x₁ := by_contra fun hne ↦ hfresh w hne (s.adjNat_mem_left hs_wc)
          subst hwx₁; simp [SimpleGraph.dist_self]
        · exact (hc ⟨y, hcy.symm⟩).elim
  have hcb_out : ∀ u : s'.graph.closedBallSet s'.pos h, ∃ w : W, emb w = u.1 := fun u ↦ by
    classical
    by_contra hno; push Not at hno
    obtain ⟨q, hq⟩ := (s'.isTree.connected s'.pos u.1).exists_walk_length_eq_dist
    have hge := hwalk_exit q o₀ hemb_root.symm fun ⟨w, hw⟩ ↦ hno w (Subtype.ext hw)
    have hle : s'.graph.dist s'.pos u.1 ≤ h :=
      Nat.cast_le.mp ((s'.isTree.connected s'.pos u.1).coe_dist_eq_edist.trans_le u.2)
    omega
  classical
  let invF : s'.graph.closedBallSet s'.pos h → W := fun u ↦ (hcb_out u).choose
  have hinvF : ∀ u, emb (invF u) = u.1 := fun u ↦ (hcb_out u).choose_spec
  let iso : PointedIso S o₀ (s'.graph.closedBallGraph s'.pos h)
      (s'.graph.closedBallRoot s'.pos h) :=
    { toIso := { toEquiv := ⟨fun w ↦ ⟨emb w, hcb_in w⟩, invF,
                   fun w ↦ emb.injective (hinvF ⟨emb w, hcb_in w⟩), fun u ↦ Subtype.ext (hinvF u)⟩
                 map_rel_iff' := fun {a b} ↦ by
                   dsimp only [Equiv.coe_fn_mk]; rw [closedBallGraph_adj]; exact hadj_φ a b }
      map_root' := Subtype.ext hemb_root }
  rw [BGRWState.toTreeClass_def, treeBall_mkTreeClass]
  exact mkTreeClass_eq_of_pointedIso _ _ _ _ iso.symm
private lemma bgrwKernel_pow_map_toTreeClass (p : ℝ) (t : ℕ) (x : RootedTreeClass) :
    ((bgrwKernel p ^ t) (repBGRWState x)).map BGRWState.toTreeClass =
      (treeBGRWKernel p ^ t) x := by
  have hd1 := Measure.dirac_bind (Kernel.measurable (bgrwKernel p ^ t)) (repBGRWState x)
  have hd2 := Measure.dirac_bind (Kernel.measurable (treeBGRWKernel p ^ t)) x
  have hmeas_path : Measurable (fun ω : ℕ → BGRWState ↦ fun n ↦ (ω n).toTreeClass) :=
    measurable_pi_iff.mpr fun n ↦ measurable_toTreeClass.comp (measurable_pi_apply n)
  calc ((bgrwKernel p ^ t) (repBGRWState x)).map BGRWState.toTreeClass
      = ((bgrwStateLaw (repBGRWState x) p).map (fun ω ↦ ω t)).map BGRWState.toTreeClass := by
          rw [bgrwStateLaw_def, bgrwLaw_def, Measure.markovChainLaw_map_eval, hd1]
    _ = ((bgrwStateLaw (repBGRWState x) p).map (fun ω n ↦ (ω n).toTreeClass)).map (· t) := by
          rw [Measure.map_map measurable_toTreeClass (measurable_pi_apply t),
            Measure.map_map (measurable_pi_apply t) hmeas_path]; rfl
    _ = (treeBGRWLaw (Measure.dirac x) p).map (· t) := by
          rw [treeBGRWLaw_dirac_eq_map_bgrwStateLaw_rep]
    _ = (treeBGRWKernel p ^ t) x := by rw [treeBGRWLaw_map_eval, hd2]
/-- **DFS cylinder positivity** (`ℝ≥0∞` form): for every `0 < p < 1`, every `treeBGRWKernel p`-
invariant probability measure `Q`, and every finite rooted tree `s₀` of height
`h := treeHeight s₀`, `0 < Q {x | treeBall h x = s₀}`. -/
theorem invariant_treeBall_pos_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (Q : Measure RootedTreeClass) [IsProbabilityMeasure Q]
    (hQ : (treeBGRWKernel p).Invariant Q) {s₀ : RootedTreeClass} (hs₀ : IsFiniteTree s₀) :
    0 < Q {x : RootedTreeClass | treeBall (treeHeight s₀) x = s₀} := by
  let h := treeHeight s₀; rcases Nat.eq_zero_or_pos h with hh0 | hh_pos
  · have hs₀_eq : s₀ = rootTreeClass := by
      have hb := hs₀.treeBall_eq_self (show treeHeight s₀ ≤ 0 from hh0.le)
      rw [treeBall_zero] at hb; exact hb.symm
    change 0 < Q {x : RootedTreeClass | treeBall h x = s₀}
    rw [show {x : RootedTreeClass | treeBall h x = s₀} = Set.univ by ext x; simp [hh0, hs₀_eq],
      measure_univ]; exact zero_lt_one
  · obtain ⟨y, hy⟩ := RootedCountableClass.exists_rep s₀.1.1
    have hy_fin : y.verts.Finite := by
      rwa [← not_isInfiniteTree_iff, isInfiniteTree_iff_rep hy, Set.not_infinite] at hs₀
    let _ : Fintype y.verts := hy_fin.fintype
    have hSTree : y.graph.IsTree := by have ht := s₀.2; rwa [← hy, isTreeCountableClass_mk] at ht
    have hs₀_mk : mkTreeClass y.graph hSTree (IsLocallyFinite.of_finite y.graph) y.root = s₀ := by
      refine Subtype.ext <| Subtype.ext ?_
      rw [mkTreeClass_val, ← hy, RootedCountableClass.mk_eq_iff]
      exact ⟨(RootedCountableGraph.ofCountablePointedIso y.graph hSTree.connected y.root).symm⟩
    have hheight : ∀ v : y.verts, y.graph.dist y.root v ≤ h :=
      (hs₀.treeHeight_le_iff_rep hy).mp le_rfl
    obtain ⟨x₁, hx₁_dist⟩ : ∃ x₁ : y.verts, y.graph.dist y.root x₁ = h := by
      by_contra hno; push Not at hno
      have hle_pred : treeHeight s₀ ≤ h - 1 :=
        (hs₀.treeHeight_le_iff_rep hy).mpr fun v ↦ by have := hheight v; have := hno v; omega
      omega
    obtain ⟨D, hQD_pos⟩ : ∃ D : ℕ, 0 < Q {z : RootedTreeClass | rootDeg z ≤ D} := by
      by_contra hzero; push Not at hzero
      have h0 : Q (⋃ D : ℕ, {z : RootedTreeClass | rootDeg z ≤ D}) = 0 :=
        measure_iUnion_null fun D ↦ nonpos_iff_eq_zero.mp (hzero D)
      rw [show (⋃ D : ℕ, {z : RootedTreeClass | rootDeg z ≤ D}) = Set.univ by
        ext z; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]; exact ⟨_, le_rfl⟩,
        measure_univ] at h0; exact one_ne_zero h0
    have hDm : MeasurableSet {z : RootedTreeClass | rootDeg z ≤ D} := by
      rw [show {z : RootedTreeClass | rootDeg z ≤ D} =
          {z : RootedTreeClass | (rootDeg z : ℝ) ≤ (D : ℝ)} by ext; simp [Nat.cast_le]]
      exact (isClosed_le isRLocal_rootDeg.continuous continuous_const).measurableSet
    obtain ⟨c₀, hc₀_pos, hgrow⟩ := exists_attachedTree_singleton_ge hp0 hp1
      (Fintype.card y.verts) y.graph hSTree rfl x₁ y.root D
    let t₀ := 2 * (Fintype.card y.verts - 1) - y.graph.dist x₁ y.root
    let C := {x : RootedTreeClass | treeBall h x = s₀}
    have hCm : MeasurableSet C := measurableSet_setOf_treeBall_eq h s₀
    have hker_ge : ∀ z ∈ {z : RootedTreeClass | rootDeg z ≤ D},
        c₀ ≤ (treeBGRWKernel p ^ t₀) z C := fun z hz ↦ by
      have hrep_deg : (repBGRWState z).degAtPos ≤ D := by
        rwa [← rootDeg_toTreeClass, repBGRWState_toTreeClass]
      obtain ⟨s', φ, hAtt, hprob⟩ := hgrow (repBGRWState z) hrep_deg
      have hs'_ball : s'.toTreeClass ∈ C := by
        change treeBall h s'.toTreeClass = s₀
        rw [treeBall_eq_of_isAttachedTree hSTree hx₁_dist hheight hAtt, hs₀_mk]
      rw [← bgrwKernel_pow_map_toTreeClass p t₀ z, Measure.map_apply measurable_toTreeClass hCm]
      exact hprob.trans (measure_mono (singleton_subset_iff.mpr hs'_ball))
    change 0 < Q C; refine (ENNReal.mul_pos hc₀_pos.ne' hQD_pos.ne').trans_le ?_
    calc c₀ * Q {z : RootedTreeClass | rootDeg z ≤ D}
        = ∫⁻ _ in {z : RootedTreeClass | rootDeg z ≤ D}, c₀ ∂Q := by rw [setLIntegral_const]
      _ ≤ ∫⁻ z in {z : RootedTreeClass | rootDeg z ≤ D}, (treeBGRWKernel p ^ t₀) z C ∂Q :=
            setLIntegral_mono' hDm fun z hz ↦ hker_ge z hz
      _ ≤ ∫⁻ z, (treeBGRWKernel p ^ t₀) z C ∂Q := setLIntegral_le_lintegral _ _
      _ = Q C := by
            rw [← Measure.bind_apply hCm (Kernel.measurable _).aemeasurable, hQ.pow_comp t₀]
/-- **DFS cylinder positivity** (real-valued probability form): for every `0 < p < 1`, every
`treeBGRWKernel p`-invariant probability measure `Q`, and every finite rooted tree `s₀` of height
`h := treeHeight s₀`, `0 < Q.real {x | treeBall h x = s₀}`. -/
theorem invariant_real_treeBall_pos_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (Q : Measure RootedTreeClass) [IsProbabilityMeasure Q]
    (hQ : (treeBGRWKernel p).Invariant Q) {s₀ : RootedTreeClass} (hs₀ : IsFiniteTree s₀) :
    0 < Q.real {x : RootedTreeClass | treeBall (treeHeight s₀) x = s₀} :=
  ENNReal.toReal_pos (invariant_treeBall_pos_of_lt_one hp0 hp1 Q hQ hs₀).ne' (measure_ne_top Q _)
/-- Explicit-radius variant of `invariant_real_treeBall_pos_of_lt_one` for `h = treeHeight s₀`. -/
theorem invariant_real_treeBall_eq_pos_of_treeHeight_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (Q : Measure RootedTreeClass) [IsProbabilityMeasure Q]
    (hQ : (treeBGRWKernel p).Invariant Q) {s₀ : RootedTreeClass} (hs₀ : IsFiniteTree s₀)
    {h : ℕ} (hh : treeHeight s₀ = h) :
    0 < Q.real {x : RootedTreeClass | treeBall h x = s₀} :=
  hh ▸ invariant_real_treeBall_pos_of_lt_one hp0 hp1 Q hQ hs₀

end DFSCylinderPositivity

end Papers.arxiv_1709_10506
