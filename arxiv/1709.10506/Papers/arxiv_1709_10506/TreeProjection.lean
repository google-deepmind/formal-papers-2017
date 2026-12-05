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
public import Papers.arxiv_1709_10506.RootedTreeDynamics

import all Papers.arxiv_1709_10506.RootedTreeDynamics
import all Papers.arxiv_1709_10506.RootedTrees
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Quotient Projection, Markov Intertwining, Hard Trees, and Cesàro Tightness

Formalizes (under standard Lean axioms) the quotient projection `BGRWState.toTreeClass` from
labeled BGRW states to `RootedTreeClass` (`𝒯_*`), Markov kernel and trajectory law intertwining
between `bgrwKernel` / `bgrwLaw` and `treeBGRWKernel` / `treeBGRWLaw`, representative lifting
`repBGRWState`, the spherically symmetric non-escapable hard tree of Example 6.1 (`hardBGRWState`),
and the quantitative ball-degree estimate and Cesàro tightness of Lemma 7.1
(`cesaroMeasure_maxBallDeg_ge_le`, `isTightMeasureSet_cesaroMeasure`).

## Source correspondence & formalization notes
- `finiteinfinite.tex` (`arXiv:1709.10506`, §6.1 & §6.3, Example 6.1 `\label{ex:hardtree}`): when
  `g(0) = 1` and `ℓ = 1`, `[T_hard, x_hard]_1 = [Q_1, 1]` so `τ_1 = 0` a.s.
  (`exists_hardBGRWState_tauPath_one_eq_top_real_zero`); non-escapability holds for all `g(h) > 0`
  with `∑ 1/g(h) < ∞` (`not_isPEscapable_hardBGRWState`), and `ℙ(τ_ℓ = ⊤) > 0` holds for all
  `ℓ ≥ 1` whenever `g(h) ≥ 2` (`treeBGRWLaw_real_tauPath_eq_top_pos_hardBGRWState`).
- `localweak.tex` (`arXiv:1709.10506`, §7, lines 38–63): Lemma 7.1 (`\label{lem:tightness}`).
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Quotient Projection, Representative Lifting, and Markov Intertwining -/

section ProjectionAndIntertwining

/-- Definitional characterization of `pathTreeClass ℓ` via `pathGraph (ℓ + 1)` at `Fin.last ℓ`. -/
theorem pathTreeClass_def (ℓ : ℕ) :
    pathTreeClass ℓ = mkTreeClass (pathGraph (ℓ + 1)) (isTree_pathGraph_add_one ℓ)
      (IsLocallyFinite.of_finite _) (Fin.last ℓ) := by rfl
/-- Closed `r`-ball truncation of `mkTreeClass G hTree hlf o` equals `mkTreeClass` of
`(G.closedBallGraph o r, G.closedBallRoot o r)`. -/
theorem treeBall_mkTreeClass {V : Type*} [Countable V] (r : ℕ) (G : SimpleGraph V)
    (hTree : G.IsTree) (hlf : G.IsLocallyFinite) (o : V) :
    treeBall r (mkTreeClass G hTree hlf o) =
      mkTreeClass (G.closedBallGraph o r) (isTree_closedBallGraph hTree o r)
        (hlf.induce _) (G.closedBallRoot o r) := by
  have hlf_b : (G.closedBallGraph o r).IsLocallyFinite := hlf.induce _
  refine Subtype.ext <| Subtype.ext ?_
  rw [treeBall_val, mkTreeClass_val,
    mkTreeClass_val (G.closedBallGraph o r) (isTree_closedBallGraph hTree o r) hlf_b
      (G.closedBallRoot o r),
    RootedCountableClass.ballClass_mk, RootedCountableClass.mk_eq_iff]
  let g := RootedCountableGraph.ofCountable G hTree.connected o
  let e := RootedCountableGraph.ofCountablePointedIso G hTree.connected o
  let e_r := RootedCountableGraph.ofCountablePointedIso (G.closedBallGraph o r)
    (isTree_closedBallGraph hTree o r).connected (G.closedBallRoot o r)
  exact ⟨(g.closedBallPointedIso r).trans ((e.symm.restrictClosedBall r).trans e_r)⟩
/-- Quotient projection sending `s : BGRWState` to its rooted tree isomorphism class in `𝒯_*`. -/
noncomputable def BGRWState.toTreeClass (s : BGRWState) : RootedTreeClass :=
  mkTreeClass s.graph s.isTree s.locallyFinite s.pos
/-- Definitional expansion of `BGRWState.toTreeClass`. -/
theorem BGRWState.toTreeClass_def (s : BGRWState) :
    s.toTreeClass = mkTreeClass s.graph s.isTree s.locallyFinite s.pos := by rfl
private lemma ncard_neighborSet_eq_degNat (s : BGRWState) (u : s.verts) :
    (s.graph.neighborSet u).ncard = s.degNat u.1 := by
  have himg : Subtype.val '' (s.graph.neighborSet u) = (s.neighborFinsetNat u.1 : Set ℕ) := by
    ext v; simp only [mem_image, mem_neighborSet, Finset.mem_coe, BGRWState.mem_neighborFinsetNat]
    exact ⟨fun ⟨w, hadj, hw⟩ ↦ hw ▸ (s.adjNat_coe u w).mpr hadj,
      fun hadj ↦ ⟨⟨v, s.adjNat_mem_right hadj⟩, (s.adjNat_coe u _).mp hadj, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset,
    BGRWState.degNat_def]
/-- The root degree of `s.toTreeClass` equals `s.degAtPos`. -/
@[simp] theorem rootDeg_toTreeClass (s : BGRWState) : rootDeg s.toTreeClass = s.degAtPos := by
  rw [BGRWState.toTreeClass_def, rootDeg_mkTreeClass, ncard_neighborSet_eq_degNat,
    BGRWState.degAtPos_def, BGRWState.posNat_def]
/-- `s.toTreeClass` is a finite tree iff `s` is a finite BGRW state. -/
@[simp] theorem isFiniteTree_toTreeClass_iff (s : BGRWState) :
    IsFiniteTree s.toTreeClass ↔ IsFiniteBGRW s := by
  let g := RootedCountableGraph.ofCountable s.graph s.isTree.connected s.pos
  let e := (RootedCountableGraph.ofCountablePointedIso s.graph s.isTree.connected s.pos).toIso
  have hmk : RootedCountableClass.mk g = s.toTreeClass.1.1 := by
    rw [BGRWState.toTreeClass_def, mkTreeClass_val]
  rw [← not_isInfiniteTree_iff, isInfiniteTree_iff_rep hmk, Set.not_infinite, isFiniteBGRW_iff]
  exact ⟨fun hf ↦ by
      let _ := hf.to_subtype; let _ := Finite.of_equiv g.verts e.toEquiv.symm
      exact Set.toFinite s.verts,
    fun hf ↦ by
      let _ := hf.to_subtype; let _ := Finite.of_equiv s.verts e.toEquiv
      exact Set.toFinite g.verts⟩
private lemma mem_closedBallSet_iff_distNat_le (s : BGRWState) (r : ℕ) (u : s.verts) :
    u ∈ s.graph.closedBallSet s.pos r ↔ s.distNat s.posNat u.1 ≤ r := by
  rw [mem_closedBallSet, ← (s.isTree.connected s.pos u).coe_dist_eq_edist, Nat.cast_le,
    BGRWState.posNat_def, s.distNat_coe]
/-- Upper-bound characterization of `maxBallDeg r s.toTreeClass` via labeled degrees in `s`. -/
theorem maxBallDeg_toTreeClass_le_iff (r k : ℕ) (s : BGRWState) :
    maxBallDeg r s.toTreeClass ≤ k ↔
      ∀ u ∈ s.verts, s.distNat s.posNat u ≤ r → s.degNat u ≤ k := by
  let g := RootedCountableGraph.ofCountable s.graph s.isTree.connected s.pos
  let e := RootedCountableGraph.ofCountablePointedIso s.graph s.isTree.connected s.pos
  have hmk : RootedCountableClass.mk g = s.toTreeClass.1.1 := by
    rw [BGRWState.toTreeClass_def, mkTreeClass_val]
  have hnc : ∀ u : s.verts, (g.graph.neighborSet (e u)).ncard = s.degNat u.1 := fun u ↦ by
    have himg : (e : s.verts → g.verts) '' (s.graph.neighborSet u) =
        g.graph.neighborSet (e u) := by
      ext w; simp only [mem_image, mem_neighborSet]
      exact ⟨fun ⟨z, hz, he⟩ ↦ he ▸ e.map_adj_iff.mpr hz,
        fun hw ↦ ⟨e.symm w, by rwa [← e.map_adj_iff, e.apply_symm_apply], e.apply_symm_apply w⟩⟩
    have hinj : Function.Injective (e : s.verts → g.verts) := fun _ _ h ↦ e.toIso.injective h
    rw [← himg, Set.ncard_image_of_injective _ hinj, ncard_neighborSet_eq_degNat]
  rw [maxBallDeg_le_iff_rep hmk]
  refine ⟨fun h u hu hd ↦ ?_, fun h w hw ↦ ?_⟩
  · rw [← hnc ⟨u, hu⟩]
    exact h _ (e.toPointedCopy.mapsTo_closedBallSet r
      ((mem_closedBallSet_iff_distNat_le s r ⟨u, hu⟩).mpr hd))
  · have hb := e.symm.toPointedCopy.mapsTo_closedBallSet r hw
    have hdeg := h (e.symm w).1 (e.symm w).2 ((mem_closedBallSet_iff_distNat_le s r _).mp hb)
    rwa [← hnc (e.symm w), e.apply_symm_apply] at hdeg
/-- Lower-bound characterization of `k ≤ maxBallDeg r s.toTreeClass` via labeled degrees in `s`. -/
theorem le_maxBallDeg_toTreeClass_iff (r k : ℕ) (s : BGRWState) :
    k ≤ maxBallDeg r s.toTreeClass ↔
      ∃ u ∈ s.verts, s.distNat s.posNat u ≤ r ∧ k ≤ s.degNat u := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.zero_le, true_iff]; exact ⟨s.posNat, s.posNat_mem_verts, by simp⟩
  · rw [← not_lt, Nat.lt_iff_le_pred hk, maxBallDeg_toTreeClass_le_iff]; push Not
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by omega
private noncomputable def ballCode (r : ℕ) (s : BGRWState) :
    Finset ℕ × Finset (ℕ × ℕ) × ℕ :=
  let F := ((s.locallyFinite.finite_closedBallSet s.pos r).image Subtype.val).toFinset
  (F, @Finset.filter _ (fun p : ℕ × ℕ ↦ s.adjNat p.1 p.2) (Classical.decPred _) (F ×ˢ F),
    s.posNat)
private lemma mem_ballCode_fst_iff (r : ℕ) (s : BGRWState) (u : ℕ) :
    u ∈ (ballCode r s).1 ↔ u ∈ s.verts ∧ s.distNat s.posNat u ≤ r := by
  simp only [ballCode, Set.Finite.mem_toFinset, mem_image]
  exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ ⟨v.2, (mem_closedBallSet_iff_distNat_le s r v).mp hv⟩,
    fun ⟨hu, hd⟩ ↦ ⟨⟨u, hu⟩, (mem_closedBallSet_iff_distNat_le s r ⟨u, hu⟩).mpr hd, rfl⟩⟩
private lemma mem_ballCode_snd_iff (r : ℕ) (s : BGRWState) (e : ℕ × ℕ) :
    e ∈ (ballCode r s).2.1 ↔
      e.1 ∈ (ballCode r s).1 ∧ e.2 ∈ (ballCode r s).1 ∧ s.adjNat e.1 e.2 := by
  dsimp only [ballCode]
  rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_product, and_assoc]
private lemma measurable_finset_of_mem {α β : Type*} [MeasurableSpace α] [Countable β]
    {f : α → Finset β} (hf : ∀ b : β, MeasurableSet {a | b ∈ f a}) : Measurable f :=
  measurable_to_countable' fun F ↦ by
    have heq : f ⁻¹' {F} = (⋂ b ∈ F, {a | b ∈ f a}) ∩ ⋂ (b : β) (_ : b ∉ F), {a | b ∈ f a}ᶜ := by
      ext a; simp only [mem_preimage, mem_singleton_iff, Finset.ext_iff, mem_inter_iff,
        mem_iInter, mem_ofPred_eq, mem_compl_iff]
      exact ⟨fun h ↦ ⟨fun b hb ↦ (h b).mpr hb, fun b hnb hb ↦ hnb ((h b).mp hb)⟩,
        fun ⟨h1, h2⟩ b ↦ ⟨fun hb ↦ by_contra fun hnb ↦ h2 b hnb hb, h1 b⟩⟩
    rw [heq]; exact (Finset.measurableSet_biInter F fun b _ ↦ hf b).inter
      (MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦ (hf b).compl)
private lemma measurable_ballCode (r : ℕ) : Measurable (ballCode r) := by
  have hm1 : ∀ u : ℕ, MeasurableSet {s : BGRWState | u ∈ (ballCode r s).1} := fun u ↦ by
    simp_rw [mem_ballCode_fst_iff]; exact (measurableSet_mem_verts u).inter
      (measurable_distNat_posNat u (MeasurableSet.of_discrete (s := {k : ℕ | k ≤ r})))
  have hm2 : ∀ e : ℕ × ℕ, MeasurableSet {s : BGRWState | e ∈ (ballCode r s).2.1} := fun e ↦ by
    simp_rw [mem_ballCode_snd_iff]
    exact (hm1 e.1).inter ((hm1 e.2).inter (measurableSet_adjNat e.1 e.2))
  exact (measurable_finset_of_mem hm1).prodMk
    ((measurable_finset_of_mem hm2).prodMk measurable_posNat)
private lemma treeBall_toTreeClass_eq_of_ballCode_eq {r : ℕ} {s₁ s₂ : BGRWState}
    (h : ballCode r s₁ = ballCode r s₂) :
    treeBall r s₁.toTreeClass = treeBall r s₂.toTreeClass := by
  have hF : (ballCode r s₁).1 = (ballCode r s₂).1 := congrArg Prod.fst h
  have hE : (ballCode r s₁).2.1 = (ballCode r s₂).2.1 := congrArg (Prod.fst ∘ Prod.snd) h
  have htr : ∀ {a b : BGRWState}, (ballCode r a).1 = (ballCode r b).1 →
      ∀ u : a.graph.closedBallSet a.pos r,
        ∃ hu : u.1.1 ∈ b.verts, ⟨u.1.1, hu⟩ ∈ b.graph.closedBallSet b.pos r := fun hab u ↦ by
    have hm := (mem_ballCode_fst_iff r _ u.1.1).mpr
      ⟨u.1.2, (mem_closedBallSet_iff_distNat_le _ r u.1).mp u.2⟩
    rw [hab, mem_ballCode_fst_iff] at hm
    exact ⟨hm.1, (mem_closedBallSet_iff_distNat_le _ r ⟨u.1.1, hm.1⟩).mpr hm.2⟩
  let iso : PointedIso (s₁.graph.closedBallGraph s₁.pos r) (s₁.graph.closedBallRoot s₁.pos r)
      (s₂.graph.closedBallGraph s₂.pos r) (s₂.graph.closedBallRoot s₂.pos r) :=
    ⟨⟨⟨fun u ↦ ⟨⟨u.1.1, (htr hF u).1⟩, (htr hF u).2⟩,
       fun v ↦ ⟨⟨v.1.1, (htr hF.symm v).1⟩, (htr hF.symm v).2⟩,
       fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩,
      fun {u v} ↦ by
        dsimp only [Equiv.coe_fn_mk]
        rw [closedBallGraph_adj, closedBallGraph_adj, ← s₁.adjNat_coe, ← s₂.adjNat_coe]
        have hu1 := (mem_ballCode_fst_iff r s₁ u.1.1).mpr
          ⟨u.1.2, (mem_closedBallSet_iff_distNat_le s₁ r u.1).mp u.2⟩
        have hv1 := (mem_ballCode_fst_iff r s₁ v.1.1).mpr
          ⟨v.1.2, (mem_closedBallSet_iff_distNat_le s₁ r v.1).mp v.2⟩
        have heq := Finset.ext_iff.mp hE (u.1.1, v.1.1)
        rw [mem_ballCode_snd_iff, mem_ballCode_snd_iff, ← hF] at heq
        simp only [hu1, hv1, true_and] at heq; exact heq.symm⟩,
     Subtype.ext (Subtype.ext (congrArg (Prod.snd ∘ Prod.snd) h))⟩
  rw [BGRWState.toTreeClass_def, BGRWState.toTreeClass_def, treeBall_mkTreeClass,
    treeBall_mkTreeClass]
  exact mkTreeClass_eq_of_pointedIso _ _ _ _ iso
/-- The quotient projection `BGRWState.toTreeClass : BGRWState → RootedTreeClass` is measurable. -/
@[fun_prop] theorem measurable_toTreeClass : Measurable BGRWState.toTreeClass := by
  let Bset : Set (Set RootedTreeClass) :=
    {A | ∃ (r : ℕ) (b : RootedTreeClass), A = {z | treeBall r z = b}}
  have hbasis : IsTopologicalBasis Bset :=
    isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨r, b, rfl⟩; exact isOpen_setOf_treeBall_eq r b)
      fun x U hx hU ↦ by
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x hx; obtain ⟨r, hr⟩ := exists_nat_gt ε⁻¹
        have hexp : Real.exp (-(r : ℝ)) < ε := by
          rw [Real.exp_neg]
          simpa [inv_inv] using (inv_lt_inv₀ (Real.exp_pos _) (inv_pos.mpr hε)).mpr
            (hr.trans (by linarith [Real.add_one_le_exp (r : ℝ)]))
        exact ⟨{z | treeBall r z = treeBall r x}, ⟨r, treeBall r x, rfl⟩, rfl, fun y hy ↦
          hsub (Metric.mem_ball.mpr
            ((localDist_le_exp_neg_iff.mpr (treeBall_eq_iff.mp hy)).trans_lt hexp))⟩
  have hgen : instMeasurableSpaceRootedTreeClass = MeasurableSpace.generateFrom Bset :=
    hbasis.borel_eq_generateFrom
  rw [measurable_iff_comap_le, hgen, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_; rintro _ ⟨_, ⟨r, b, rfl⟩, rfl⟩
  have hpre : BGRWState.toTreeClass ⁻¹' {z | treeBall r z = b} =
      ⋃ (c : Finset ℕ × Finset (ℕ × ℕ) × ℕ)
        (_ : ∃ s₀ : BGRWState, ballCode r s₀ = c ∧ treeBall r s₀.toTreeClass = b),
        ballCode r ⁻¹' {c} := by
    ext s; simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, mem_singleton_iff, exists_prop]
    exact ⟨fun hs ↦ ⟨ballCode r s, ⟨s, rfl, hs⟩, rfl⟩, fun ⟨_, ⟨s₀, hc₀, hb₀⟩, hcs⟩ ↦
      (treeBall_toTreeClass_eq_of_ballCode_eq (hcs.trans hc₀.symm)).trans hb₀⟩
  rw [hpre]; exact MeasurableSet.iUnion fun c ↦ MeasurableSet.iUnion fun _ ↦
    measurable_ballCode r (measurableSet_singleton c)
/-- The quotient class of `pathBGRWState ℓ` equals `pathTreeClass ℓ`. -/
@[simp] theorem pathBGRWState_toTreeClass (ℓ : ℕ) :
    (pathBGRWState ℓ).toTreeClass = pathTreeClass ℓ := by
  rw [BGRWState.toTreeClass_def, pathTreeClass_def]
  have hmem : ∀ i : Fin (ℓ + 1), (i : ℕ) ∈ (pathBGRWState ℓ).verts := fun i ↦ by
    rw [verts_pathBGRWState]; exact Nat.le_of_lt_succ i.2
  have hlt : ∀ u : (pathBGRWState ℓ).verts, u.1 < ℓ + 1 := fun u ↦ by
    let n : ℕ := u.1; have hu : n ∈ (pathBGRWState ℓ).verts := u.2
    rw [verts_pathBGRWState] at hu; simp only [mem_ofPred_eq] at hu; omega
  exact mkTreeClass_eq_of_pointedIso _ _ _ _
    ⟨⟨⟨fun u ↦ ⟨u.1, hlt u⟩, fun i ↦ ⟨i.1, hmem i⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ Fin.ext rfl⟩,
      fun {u v} ↦ by
        dsimp only [Equiv.coe_fn_mk]
        rw [pathGraph_adj, ← (pathBGRWState ℓ).adjNat_coe, adjNat_pathBGRWState]
        simp [Nat.lt_succ_iff.mp (hlt u), Nat.lt_succ_iff.mp (hlt v)]⟩,
     Fin.ext ((pathBGRWState ℓ).posNat_def.symm.trans (posNat_pathBGRWState ℓ))⟩
/-- Every closed `ℓ`-ball of `rayBGRWState.toTreeClass` equals `pathTreeClass ℓ`. -/
@[simp] theorem treeBall_rayBGRWState_toTreeClass (ℓ : ℕ) :
    treeBall ℓ rayBGRWState.toTreeClass = pathTreeClass ℓ := by
  rw [BGRWState.toTreeClass_def, treeBall_mkTreeClass, pathTreeClass_def]
  have hfwd : ∀ u : rayBGRWState.graph.closedBallSet rayBGRWState.pos ℓ,
      u.1.1 / 2 ≤ ℓ ∧ 2 * (u.1.1 / 2) = u.1.1 := fun u ↦ by
    let n : ℕ := u.1.1; have hev : n ∈ rayBGRWState.verts := u.1.2
    rw [verts_rayBGRWState] at hev; rcases hev with ⟨k, hk⟩
    have h2k : 2 * k = u.1.1 := by dsimp only [n] at hk; omega
    have hd := (mem_closedBallSet_iff_distNat_le rayBGRWState ℓ u.1).mp u.2
    rw [posNat_rayBGRWState, show (0 : ℕ) = 2 * 0 from rfl, ← h2k, distNat_rayBGRWState] at hd
    exact ⟨by omega, by omega⟩
  have hbwd_v : ∀ i : Fin (ℓ + 1), 2 * (ℓ - i.1) ∈ rayBGRWState.verts := fun i ↦ by
    rw [verts_rayBGRWState]; exact ⟨ℓ - i.1, by omega⟩
  have hbwd_b : ∀ i : Fin (ℓ + 1),
      (⟨2 * (ℓ - i.1), hbwd_v i⟩ : rayBGRWState.verts) ∈
        rayBGRWState.graph.closedBallSet rayBGRWState.pos ℓ := fun i ↦ by
    rw [mem_closedBallSet_iff_distNat_le, posNat_rayBGRWState, show (0 : ℕ) = 2 * 0 from rfl,
      distNat_rayBGRWState]; omega
  let iso : PointedIso (rayBGRWState.graph.closedBallGraph rayBGRWState.pos ℓ)
      (rayBGRWState.graph.closedBallRoot rayBGRWState.pos ℓ)
      (pathGraph (ℓ + 1)) (Fin.last ℓ) :=
    ⟨⟨⟨fun u ↦ ⟨ℓ - u.1.1 / 2, by omega⟩, fun i ↦ ⟨⟨2 * (ℓ - i.1), hbwd_v i⟩, hbwd_b i⟩,
       fun u ↦ Subtype.ext <| Subtype.ext <| by have := hfwd u; dsimp only; omega,
       fun i ↦ Fin.ext <| by have := i.2; dsimp only; omega⟩,
      fun {u v} ↦ by
        dsimp only [Equiv.coe_fn_mk]
        rw [pathGraph_adj, closedBallGraph_adj, ← rayBGRWState.adjNat_coe, adjNat_rayBGRWState]
        have hu := hfwd u; have hv := hfwd v
        have heu : Even u.1.1 := ⟨u.1.1 / 2, by omega⟩
        have hev : Even v.1.1 := ⟨v.1.1 / 2, by omega⟩
        simp only [heu, hev, true_and]; omega⟩,
     Fin.ext <| by
       have h0 : (rayBGRWState.graph.closedBallRoot rayBGRWState.pos ℓ).1.1 = 0 :=
         rayBGRWState.posNat_def.symm.trans posNat_rayBGRWState
       rw [RelIso.coe_fn_mk, Equiv.coe_fn_mk, Fin.val_last]; dsimp only; rw [h0]; omega⟩
  exact mkTreeClass_eq_of_pointedIso _ _ _ _ iso
private def doubleVertsEquiv (S : Set ℕ) : S ≃ ((fun k ↦ 2 * k) '' S : Set ℕ) where
  toFun u := ⟨2 * u.1, u.1, u.2, rfl⟩
  invFun n := ⟨n.1 / 2, by
    rcases n with ⟨_, k, hk, rfl⟩; simpa [Nat.mul_div_cancel_left k (by omega : 0 < 2)] using hk⟩
  left_inv u := Subtype.ext (Nat.mul_div_cancel_left u.1 (by omega : 0 < 2))
  right_inv n := Subtype.ext <| by
    rcases n with ⟨_, k, _, rfl⟩; dsimp only; rw [Nat.mul_div_cancel_left k (by omega : 0 < 2)]
/-- Canonical selector choosing a labeled `BGRWState` representative for `x : RootedTreeClass`. -/
noncomputable def repBGRWState (x : RootedTreeClass) : BGRWState :=
  let y := (RootedCountableClass.exists_rep x.1.1).choose
  let hy := (RootedCountableClass.exists_rep x.1.1).choose_spec
  let e := doubleVertsEquiv y.verts
  { verts := (fun k ↦ 2 * k) '' y.verts
    compl_infinite := Set.infinite_of_forall_exists_gt fun n ↦
      ⟨2 * n + 1, ⟨trivial, fun ⟨k, _, hk⟩ ↦ by dsimp only at hk; omega⟩, by omega⟩
    graph := y.graph.map e.toEmbedding
    isTree := (SimpleGraph.Iso.map e y.graph).isTree_iff.mp
      (by have h := x.2; rwa [← hy, isTreeCountableClass_mk] at h)
    locallyFinite := (SimpleGraph.Iso.map e y.graph).isLocallyFinite_iff.mp
      (by have h := x.1.2; rwa [← hy, RootedCountableClass.isLocallyFinite_mk] at h)
    pos := e y.root }
/-- Projecting `repBGRWState x` back to `RootedTreeClass` recovers `x`. -/
@[simp] theorem repBGRWState_toTreeClass (x : RootedTreeClass) :
    (repBGRWState x).toTreeClass = x := by
  let y := (RootedCountableClass.exists_rep x.1.1).choose
  let hy := (RootedCountableClass.exists_rep x.1.1).choose_spec
  let e := doubleVertsEquiv y.verts
  refine Subtype.ext <| Subtype.ext ?_
  rw [BGRWState.toTreeClass_def, mkTreeClass_val, ← hy, RootedCountableClass.mk_eq_iff]
  let iso : PointedIso y.graph y.root (repBGRWState x).graph (repBGRWState x).pos :=
    ⟨SimpleGraph.Iso.map e y.graph, rfl⟩
  exact ⟨(RootedCountableGraph.ofCountablePointedIso (repBGRWState x).graph
    (repBGRWState x).isTree.connected (repBGRWState x).pos).symm.trans iso.symm⟩
private noncomputable def attachLeafEquivAddLeaf (s : BGRWState) :
    Option s.verts ≃ s.addLeafAtPos.verts where
  toFun
    | none => ⟨s.freshVertex, s.verts_addLeafAtPos.symm ▸ mem_insert _ _⟩
    | some u => ⟨u.1, s.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ u.2⟩
  invFun v := @dite _ (v.1 = s.freshVertex) (Classical.dec _) (fun _ ↦ none) fun hv ↦
    some ⟨v.1, (mem_insert_iff.mp (s.verts_addLeafAtPos ▸ v.2)).resolve_left hv⟩
  left_inv
    | none => by simp
    | some u => by
        simp [show u.1 ≠ s.freshVertex from fun h ↦ s.freshVertex_not_mem_verts (h ▸ u.2)]
  right_inv v := by by_cases hv : v.1 = s.freshVertex <;> apply Subtype.ext <;> simp [hv]
private noncomputable def attachLeafIsoAddLeaf (s : BGRWState) :
    attachLeaf s.graph s.pos ≃g s.addLeafAtPos.graph where
  toEquiv := attachLeafEquivAddLeaf s
  map_rel_iff' {a b} := by
    rw [← s.addLeafAtPos.adjNat_coe, s.adjNat_addLeafAtPos]
    rcases a with _ | u <;> rcases b with _ | v
    · simp [attachLeafEquivAddLeaf, s.freshVertex_ne_posNat]
    · simp [attachLeafEquivAddLeaf,
        show v.1 ≠ s.freshVertex from fun h ↦ s.freshVertex_not_mem_verts (h ▸ v.2),
        show ¬s.adjNat s.freshVertex v.1 from
          fun ha ↦ s.freshVertex_not_mem_verts (s.adjNat_mem_left ha),
        Subtype.ext_iff, BGRWState.posNat_def, eq_comm]
    · simp [attachLeafEquivAddLeaf,
        show u.1 ≠ s.freshVertex from fun h ↦ s.freshVertex_not_mem_verts (h ▸ u.2),
        show ¬s.adjNat u.1 s.freshVertex from
          fun ha ↦ s.freshVertex_not_mem_verts (s.adjNat_mem_right ha),
        Subtype.ext_iff, BGRWState.posNat_def]
    · simp [attachLeafEquivAddLeaf,
        show u.1 ≠ s.freshVertex from fun h ↦ s.freshVertex_not_mem_verts (h ▸ u.2),
        show v.1 ≠ s.freshVertex from fun h ↦ s.freshVertex_not_mem_verts (h ▸ v.2),
        s.adjNat_coe]
private lemma map_dirac_toTreeClass (s : BGRWState) :
    (Measure.dirac s).map BGRWState.toTreeClass = Measure.dirac s.toTreeClass :=
  Measure.ext fun A hA ↦ by
    rw [Measure.map_apply measurable_toTreeClass hA,
      Measure.dirac_apply' _ (measurable_toTreeClass hA), Measure.dirac_apply' _ hA]; rfl
private lemma map_finset_sum_smul_dirac {ι : Type*} (I : Finset ι) (w : ℝ≥0∞)
    (g : ι → BGRWState) :
    (∑ i ∈ I, w • Measure.dirac (g i)).map BGRWState.toTreeClass =
      w • ∑ i ∈ I, Measure.dirac (g i).toTreeClass := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Measure.map_add _ _ measurable_toTreeClass,
      Measure.map_smul, map_dirac_toTreeClass, ih, Finset.sum_insert ha, smul_add]
    exact measurable_toTreeClass.aemeasurable
private lemma ofReal_div_nat_eq {c : ℝ} (hc : 0 ≤ c) {d : ℕ} (hd : 0 < d) :
    ENNReal.ofReal (c / (d : ℝ)) = ENNReal.ofReal c * ((d : ℝ≥0∞)⁻¹) := by
  rw [div_eq_mul_inv, ENNReal.ofReal_mul hc, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hd),
    ENNReal.ofReal_natCast]
private lemma sum_dirac_mkTreeClass_eq_jumpTo {V : Type*} [Countable V] {G : SimpleGraph V}
    (hT : G.IsTree) (hlf : G.IsLocallyFinite) (o : V) (s' : BGRWState) (iso : G ≃g s'.graph)
    (ho : iso o = s'.pos) :
    (∑ u ∈ (hlf o).toFinset, Measure.dirac (mkTreeClass G hT hlf u)) =
      ∑ y ∈ s'.neighborFinsetNat s'.posNat, Measure.dirac (s'.jumpTo y).toTreeClass ∧
    (hlf o).toFinset.card = s'.degAtPos := by
  let φ : ∀ u ∈ (hlf o).toFinset, ℕ := fun u _ ↦ (iso u).1
  have hφ_m : ∀ u (hu : u ∈ (hlf o).toFinset), φ u hu ∈ s'.neighborFinsetNat s'.posNat :=
    fun u hu ↦ by
      rw [s'.mem_neighborFinsetNat, BGRWState.posNat_def, ← ho, s'.adjNat_coe]
      exact iso.map_adj_iff.mpr ((Set.Finite.mem_toFinset _).mp hu)
  have hφ_i : ∀ u₁ h₁ u₂ h₂, φ u₁ h₁ = φ u₂ h₂ → u₁ = u₂ :=
    fun _ _ _ _ heq ↦ iso.injective (Subtype.ext heq)
  have hφ_s : ∀ y ∈ s'.neighborFinsetNat s'.posNat,
      ∃ u, ∃ hu : u ∈ (hlf o).toFinset, φ u hu = y := fun y hy ↦ by
    have hyv := s'.mem_of_mem_neighborFinsetNat hy
    refine ⟨iso.symm ⟨y, hyv⟩, ?_, congrArg Subtype.val (iso.apply_symm_apply ⟨y, hyv⟩)⟩
    rw [Set.Finite.mem_toFinset, mem_neighborSet, ← iso.map_adj_iff, iso.apply_symm_apply,
      ho, ← s'.adjNat_coe, ← BGRWState.posNat_def]
    exact s'.mem_neighborFinsetNat.mp hy
  refine ⟨Finset.sum_bij φ hφ_m hφ_i hφ_s fun u _ ↦ ?_,
    (Finset.card_bij φ hφ_m hφ_i hφ_s).trans s'.card_neighborFinsetNat_posNat⟩
  congr 1; rw [s'.jumpTo_of_mem (iso u).2, BGRWState.toTreeClass_def]
  exact mkTreeClass_eq_of_pointedIso hT _ hlf _ ⟨iso, rfl⟩
/-- One-step Markov kernel intertwining: pushing `bgrwKernel p s` forward along
`BGRWState.toTreeClass` yields `treeBGRWKernel p s.toTreeClass`. -/
theorem bgrwKernel_map_toTreeClass (p : ℝ) (s : BGRWState) :
    (bgrwKernel p s).map BGRWState.toTreeClass = treeBGRWKernel p s.toTreeClass := by
  have hcp : clampProb p = clampProbR p := by rw [clampProb_def]; rfl
  rw [bgrwKernel_apply, Measure.map_add _ _ measurable_toTreeClass,
    map_finset_sum_smul_dirac, BGRWState.toTreeClass_def s, treeBGRWKernel_mkTreeClass]
  have hgrow := sum_dirac_mkTreeClass_eq_jumpTo (attachLeaf_isTree s.isTree s.pos)
    (attachLeaf_isLocallyFinite s.locallyFinite s.pos) (some s.pos) s.addLeafAtPos
    (attachLeafIsoAddLeaf s) (Subtype.ext (s.posNat_def.symm.trans s.posNat_addLeafAtPos.symm))
  rw [s.posNat_addLeafAtPos, BGRWState.degAtPos_def, s.posNat_addLeafAtPos,
    s.degNat_addLeafAtPos_posNat] at hgrow
  have hstay := sum_dirac_mkTreeClass_eq_jumpTo s.isTree s.locallyFinite s.pos s
    SimpleGraph.Iso.refl rfl
  congr 1
  · rw [← Nat.cast_one, ← Nat.cast_add,
      ofReal_div_nat_eq (clampProb_nonneg p) (Nat.succ_pos s.degAtPos),
      hcp, hgrow.2, hgrow.1, mul_smul]
  · rw [hstay.2]; split_ifs with hd0
    · rw [Measure.map_smul, map_dirac_toTreeClass, hcp, BGRWState.toTreeClass_def]
      exact measurable_toTreeClass.aemeasurable
    · rw [map_finset_sum_smul_dirac,
        ofReal_div_nat_eq (one_sub_clampProb_nonneg p) (Nat.pos_of_ne_zero hd0),
        hcp, hstay.1, mul_smul]
/-- Trajectory law intertwining between `bgrwLaw μ p` and `treeBGRWLaw (μ.map toTreeClass) p`. -/
theorem bgrwLaw_map_toTreeClass (μ : Measure BGRWState) [IsFiniteMeasure μ] (p : ℝ) :
    (bgrwLaw μ p).map (fun ω n ↦ (ω n).toTreeClass) =
      treeBGRWLaw (μ.map BGRWState.toTreeClass) p := by
  rw [bgrwLaw_def, treeBGRWLaw_def]
  exact Measure.markovChainLaw_map_comp μ (bgrwKernel p) (treeBGRWKernel p)
    measurable_toTreeClass (bgrwKernel_map_toTreeClass p)
/-- Deterministic-start trajectory law intertwining for `bgrwStateLaw s₀ p`. -/
theorem bgrwStateLaw_map_toTreeClass (s₀ : BGRWState) (p : ℝ) :
    (bgrwStateLaw s₀ p).map (fun ω n ↦ (ω n).toTreeClass) =
      treeBGRWLaw (Measure.dirac s₀.toTreeClass) p := by
  rw [bgrwStateLaw_def, bgrwLaw_map_toTreeClass, map_dirac_toTreeClass]
/-- Mixture disintegration of `treeBGRWLaw μ p` over initial states `x : RootedTreeClass`. -/
theorem treeBGRWLaw_eq_bind_dirac (μ : Measure RootedTreeClass) (p : ℝ) :
    treeBGRWLaw μ p = μ.bind (fun x ↦ treeBGRWLaw (Measure.dirac x) p) := by
  rw [treeBGRWLaw_def, Measure.markovChainLaw_eq_comp]
  congr 1; funext x; rw [Kernel.markovChainKernel_apply, treeBGRWLaw_def]
/-- Point-mass trajectory law `treeBGRWLaw (Measure.dirac x) p` via `repBGRWState x`. -/
theorem treeBGRWLaw_dirac_eq_map_bgrwStateLaw_rep (x : RootedTreeClass) (p : ℝ) :
    treeBGRWLaw (Measure.dirac x) p =
      (bgrwStateLaw (repBGRWState x) p).map (fun ω n ↦ (ω n).toTreeClass) := by
  rw [bgrwStateLaw_map_toTreeClass, repBGRWState_toTreeClass]

end ProjectionAndIntertwining

/-! ### 2. Spherically Symmetric Non-Escapable Hard Tree (`Example 6.1`) -/

section HardTree

private def isHardWord (g : ℕ → ℕ) (w : List ℕ) : Prop := ∀ i : Fin w.length, w[i] < g i.1
private abbrev HardWord (g : ℕ → ℕ) : Type := {w : List ℕ // isHardWord g w}
private lemma isHardWord_nil (g : ℕ → ℕ) : isHardWord g [] := fun i ↦ Fin.elim0 i
private lemma isHardWord_append_singleton {g : ℕ → ℕ} {w : List ℕ} {c : ℕ} :
    isHardWord g (w ++ [c]) ↔ isHardWord g w ∧ c < g w.length := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hw, hc⟩ i ↦ ?_⟩
  · have hi := h ⟨i.1, by simp⟩
    rw [Fin.getElem_fin, List.getElem_append_left i.2] at hi; exact hi
  · simpa using h ⟨w.length, by simp⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using i.2)) with hlt | heq
    · rw [Fin.getElem_fin, List.getElem_append_left hlt]; exact hw ⟨i.1, hlt⟩
    · rw [Fin.getElem_fin, List.getElem_append_right (by omega)]; simpa [heq] using hc
private def hardRoot (g : ℕ → ℕ) : HardWord g := ⟨[], isHardWord_nil g⟩
private def hardChild {g : ℕ → ℕ} (u : HardWord g) (c : ℕ) (hc : c < g u.1.length) : HardWord g :=
  ⟨u.1 ++ [c], isHardWord_append_singleton.mpr ⟨u.2, hc⟩⟩
private def hardWordGraph (g : ℕ → ℕ) : SimpleGraph (HardWord g) where
  Adj u v := (∃ c : ℕ, v.1 = u.1 ++ [c]) ∨ (∃ c : ℕ, u.1 = v.1 ++ [c])
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨c, hc⟩ | ⟨c, hc⟩ <;> { have hl := congrArg List.length hc; simp at hl }⟩
private lemma exists_hardRoot_path (g : ℕ → ℕ) (u : HardWord g) :
    ∃ p : (hardWordGraph g).Walk (hardRoot g) u, p.IsPath ∧ p.length = u.1.length := by
  rcases u with ⟨l, hl⟩
  suffices ∃ p : (hardWordGraph g).Walk (hardRoot g) ⟨l, hl⟩,
      p.IsPath ∧ p.length = l.length ∧ ∀ z ∈ p.support, z.1.length ≤ l.length by
    obtain ⟨p, hp, hlen, -⟩ := this; exact ⟨p, hp, hlen⟩
  induction l using List.reverseRecOn with
  | nil =>
    have h0 : (⟨[], hl⟩ : HardWord g) = hardRoot g := rfl; rw [h0]
    exact ⟨.nil, Walk.IsPath.nil, rfl, fun z hz ↦ by
      rw [Walk.support_nil, List.mem_singleton] at hz; simp [hz, hardRoot]⟩
  | append_singleton xs c ih =>
    have hxs : isHardWord g xs := (isHardWord_append_singleton.mp hl).1
    obtain ⟨p, hp, hlen, hsup⟩ := ih hxs
    have hadj : (hardWordGraph g).Adj ⟨xs, hxs⟩ ⟨xs ++ [c], hl⟩ := Or.inl ⟨c, rfl⟩
    refine ⟨p.concat hadj, hp.concat (fun hm ↦ ?_) hadj, ?_, fun z hz ↦ ?_⟩
    · have hle := hsup ⟨xs ++ [c], hl⟩ hm; simp at hle
    · rw [Walk.length_concat, hlen, List.length_append, List.length_singleton]
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact (hsup z hz).trans (by simp)
      · exact le_rfl
private lemma hardWordGraph_isTree (g : ℕ → ℕ) : (hardWordGraph g).IsTree := by
  refine ⟨{ preconnected := fun a b ↦
              (exists_hardRoot_path g a).choose.reachable.symm.trans
                (exists_hardRoot_path g b).choose.reachable
            nonempty := ⟨hardRoot g⟩ },
    isAcyclic_of_forall_adj_le_eq (fun u : HardWord g ↦ u.1.length) fun v u w hvu hvw hlu hlw ↦ ?_⟩
  have hdrop : ∀ {z : HardWord g}, (hardWordGraph g).Adj v z → z.1.length ≤ v.1.length →
      z.1 = v.1.dropLast := fun hadj hl ↦ by
    rcases hadj with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hlen := congrArg List.length hc
      simp only [List.length_append, List.length_singleton] at hlen; omega
    · rw [hc, List.dropLast_append_of_ne_nil (List.cons_ne_nil c []), List.dropLast_singleton,
        List.append_nil]
  exact Subtype.ext ((hdrop hvu hlu).trans (hdrop hvw hlw).symm)
private lemma hardWordGraph_isLocallyFinite (g : ℕ → ℕ) :
    (hardWordGraph g).IsLocallyFinite := fun u ↦ by
  let S : Set (List ℕ) :=
    insert u.1.dropLast ((fun c ↦ u.1 ++ [c]) '' (Finset.range (g u.1.length) : Set ℕ))
  have hSf : S.Finite := ((Finset.finite_toSet _).image _).insert _
  refine (hSf.preimage Subtype.val_injective.injOn).subset fun v hv ↦ ?_
  change v.1 ∈ S; rcases hv with ⟨c, hc⟩ | ⟨c, hc⟩
  · refine mem_insert_of_mem _ ⟨c, ?_, hc.symm⟩
    rw [Finset.mem_coe, Finset.mem_range]; exact (isHardWord_append_singleton.mp (hc ▸ v.2)).2
  · refine mem_insert_iff.mpr (Or.inl ?_)
    rw [hc, List.dropLast_append_of_ne_nil (List.cons_ne_nil c []), List.dropLast_singleton,
      List.append_nil]
private noncomputable def encHard (g : ℕ → ℕ) (u : HardWord g) : ℕ :=
  2 * (exists_injective_nat (HardWord g)).choose u
private lemma encHard_injective (g : ℕ → ℕ) : Function.Injective (encHard g) :=
  fun _ _ h ↦ (exists_injective_nat (HardWord g)).choose_spec (by dsimp only [encHard] at h; omega)
private noncomputable def encHardEquiv (g : ℕ → ℕ) : HardWord g ≃ Set.range (encHard g) :=
  Equiv.ofInjective (encHard g) (encHard_injective g)
@[simp] private lemma encHardEquiv_val (g : ℕ → ℕ) (u : HardWord g) :
    (encHardEquiv g u : ℕ) = encHard g u :=
  congrArg Subtype.val (Equiv.ofInjective_apply (encHard g) _ u)
/-- Spherically symmetric rooted tree `T_hard` in `BGRWState` with branching profile `g : ℕ → ℕ`. -/
noncomputable def hardBGRWState (g : ℕ → ℕ) : BGRWState where
  verts := Set.range (encHard g)
  compl_infinite := Set.infinite_of_forall_exists_gt fun n ↦
    ⟨2 * n + 1, ⟨trivial, fun ⟨u, hu⟩ ↦ by dsimp only [encHard] at hu; omega⟩, by omega⟩
  graph := (hardWordGraph g).map (encHardEquiv g).toEmbedding
  isTree := (SimpleGraph.Iso.map (encHardEquiv g) (hardWordGraph g)).isTree_iff.mp
    (hardWordGraph_isTree g)
  locallyFinite := (SimpleGraph.Iso.map (encHardEquiv g) (hardWordGraph g)).isLocallyFinite_iff.mp
    (hardWordGraph_isLocallyFinite g)
  pos := encHardEquiv g (hardRoot g)
private lemma hardBGRWState_posNat (g : ℕ → ℕ) :
    (hardBGRWState g).posNat = encHard g (hardRoot g) :=
  (hardBGRWState g).posNat_def.symm.trans (encHardEquiv_val g (hardRoot g))
private lemma hardBGRWState_adjNat_iff (g : ℕ → ℕ) (u v : HardWord g) :
    (hardBGRWState g).adjNat (encHard g u) (encHard g v) ↔ (hardWordGraph g).Adj u v := by
  let iso := SimpleGraph.Iso.map (encHardEquiv g) (hardWordGraph g)
  rw [← encHardEquiv_val g u, ← encHardEquiv_val g v,
    (hardBGRWState g).adjNat_coe (encHardEquiv g u) (encHardEquiv g v)]
  exact iso.map_adj_iff
private noncomputable def childFinset (g : ℕ → ℕ) (u : HardWord g) : Finset ℕ :=
  (Finset.range (g u.1.length)).attach.image fun c ↦
    encHard g (hardChild u c.1 (Finset.mem_range.mp c.2))
private lemma card_childFinset (g : ℕ → ℕ) (u : HardWord g) :
    (childFinset g u).card = g u.1.length := by
  rw [childFinset, Finset.card_image_of_injective]
  · simp
  · intro a b heq
    exact Subtype.ext (by simpa [hardChild] using congrArg Subtype.val (encHard_injective g heq))
private lemma childFinset_subset_neighborFinsetNat (g : ℕ → ℕ) (u : HardWord g) :
    childFinset g u ⊆ (hardBGRWState g).neighborFinsetNat (encHard g u) := fun y hy ↦ by
  rcases Finset.mem_image.mp hy with ⟨⟨c, _⟩, _, rfl⟩
  rw [BGRWState.mem_neighborFinsetNat, hardBGRWState_adjNat_iff]; exact Or.inl ⟨c, rfl⟩
/-- Root degree of `hardBGRWState g` equals `g 0`. -/
@[simp] theorem degAtPos_hardBGRWState (g : ℕ → ℕ) :
    (hardBGRWState g).degAtPos = g 0 := by
  rw [BGRWState.degAtPos_def, BGRWState.degNat_def, hardBGRWState_posNat]
  have heq : (hardBGRWState g).neighborFinsetNat (encHard g (hardRoot g)) =
      childFinset g (hardRoot g) := by
    refine Finset.Subset.antisymm (fun y hy ↦ ?_)
      (childFinset_subset_neighborFinsetNat g (hardRoot g))
    have hadj := (hardBGRWState g).mem_neighborFinsetNat.mp hy
    obtain ⟨v, rfl⟩ : ∃ v : HardWord g, encHard g v = y :=
      (hardBGRWState g).adjNat_mem_right hadj
    rcases (hardBGRWState_adjNat_iff g _ _).mp hadj with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hlt : c < g (hardRoot g).1.length := (isHardWord_append_singleton.mp (hc ▸ v.2)).2
      exact Finset.mem_image.mpr ⟨⟨c, Finset.mem_range.mpr hlt⟩, Finset.mem_attach _ _,
        congrArg (encHard g) (Subtype.ext hc.symm)⟩
    · simp [hardRoot] at hc
  rw [heq, card_childFinset]; rfl
private lemma degNat_hardBGRWState_le (g : ℕ → ℕ) (u : HardWord g) :
    (hardBGRWState g).degNat (encHard g u) ≤ g u.1.length + 1 := by
  classical
  rcases List.eq_nil_or_concat u.1 with hnil | ⟨xs, a, hcat⟩
  · rw [show u = hardRoot g from Subtype.ext hnil, ← hardBGRWState_posNat,
      ← BGRWState.degAtPos_def, degAtPos_hardBGRWState]; exact Nat.le_succ (g 0)
  · rw [List.concat_eq_append] at hcat
    let par : HardWord g := ⟨xs, (isHardWord_append_singleton.mp (hcat ▸ u.2)).1⟩
    have hsub : (hardBGRWState g).neighborFinsetNat (encHard g u) ⊆
        insert (encHard g par) (childFinset g u) := fun y hy ↦ by
      have hadj := (hardBGRWState g).mem_neighborFinsetNat.mp hy
      obtain ⟨v, rfl⟩ : ∃ v : HardWord g, encHard g v = y :=
        (hardBGRWState g).adjNat_mem_right hadj
      rcases (hardBGRWState_adjNat_iff g _ _).mp hadj with ⟨c, hc⟩ | ⟨c, hc⟩
      · have hlt : c < g u.1.length := (isHardWord_append_singleton.mp (hc ▸ v.2)).2
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨c, Finset.mem_range.mpr hlt⟩,
          Finset.mem_attach _ _, congrArg (encHard g) (Subtype.ext hc.symm)⟩)
      · exact Finset.mem_insert.mpr (Or.inl (congrArg (encHard g) (Subtype.ext
          (List.append_inj' (hc.symm.trans hcat) rfl).1)))
    rw [BGRWState.degNat_def]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (by rw [card_childFinset]))
private def replicateZeroWord {g : ℕ → ℕ} (hg : ∀ h : ℕ, 0 < g h) (u : HardWord g) :
    ∀ _ : ℕ, HardWord g
  | 0 => u
  | d + 1 => hardChild (replicateZeroWord hg u d) 0 (hg _)
private lemma replicateZeroWord_length {g : ℕ → ℕ} (hg : ∀ h : ℕ, 0 < g h) (u : HardWord g) :
    ∀ d : ℕ, (replicateZeroWord hg u d).1.length = u.1.length + d
  | 0 => by simp [replicateZeroWord]
  | d + 1 => by
      simp only [replicateZeroWord, hardChild, List.length_append, List.length_singleton,
        replicateZeroWord_length hg u d]; omega
/-- When `g h > 0` for all `h`, `hardBGRWState g` projects to an infinite rooted tree. -/
theorem isInfiniteTree_hardBGRWState {g : ℕ → ℕ} (hg : ∀ h : ℕ, 0 < g h) :
    IsInfiniteTree (hardBGRWState g).toTreeClass := by
  rw [← not_isFiniteTree_iff, isFiniteTree_toTreeClass_iff, isFiniteBGRW_iff, Set.not_finite]
  refine Set.infinite_of_injective_forall_mem
    (f := fun d : ℕ ↦ encHard g (replicateZeroWord hg (hardRoot g) d)) (fun _ _ h ↦ ?_)
    (fun _ ↦ ⟨_, rfl⟩)
  simpa [replicateZeroWord_length, hardRoot] using
    congrArg (fun u : HardWord g ↦ u.1.length) (encHard_injective g h)
private def IsCleanDown (g : ℕ → ℕ) (t : ℕ) (s : BGRWState) : Prop :=
  (∀ u : HardWord g, encHard g u ∈ s.verts) ∧
  (∀ u v : HardWord g, (hardWordGraph g).Adj u v → s.adjNat (encHard g u) (encHard g v)) ∧
  (∃ w : HardWord g, w.1.length = t ∧ s.posNat = encHard g w) ∧
  (∀ z : HardWord g, t ≤ z.1.length →
    s.neighborFinsetNat (encHard g z) = (hardBGRWState g).neighborFinsetNat (encHard g z))
private lemma isCleanDown_zero_hardBGRWState (g : ℕ → ℕ) :
    IsCleanDown g 0 (hardBGRWState g) :=
  ⟨fun u ↦ ⟨u, rfl⟩, fun u v h ↦ (hardBGRWState_adjNat_iff g u v).mpr h,
   ⟨hardRoot g, rfl, hardBGRWState_posNat g⟩, fun _ _ ↦ rfl⟩
private lemma measurableSet_isCleanDown (g : ℕ → ℕ) (t : ℕ) :
    MeasurableSet {s : BGRWState | IsCleanDown g t s} := by
  have heq : {s : BGRWState | IsCleanDown g t s} =
      (⋂ u : HardWord g, {s | encHard g u ∈ s.verts}) ∩
      (⋂ (u : HardWord g) (v : HardWord g) (_ : (hardWordGraph g).Adj u v),
        {s | s.adjNat (encHard g u) (encHard g v)}) ∩
      (⋃ (w : HardWord g) (_ : w.1.length = t), {s | s.posNat = encHard g w}) ∩
      (⋂ (z : HardWord g) (_ : t ≤ z.1.length),
        {s | s.neighborFinsetNat (encHard g z) =
          (hardBGRWState g).neighborFinsetNat (encHard g z)}) := by
    ext s; simp only [IsCleanDown, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion,
      exists_prop, and_assoc]
  rw [heq]
  exact (((MeasurableSet.iInter fun u ↦ measurableSet_mem_verts (encHard g u)).inter
    (MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_adjNat (encHard g u) (encHard g v))).inter
    (MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun _ ↦
      measurable_posNat (measurableSet_singleton (encHard g w)))).inter
    (MeasurableSet.iInter fun z ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_neighborFinsetNat_eq (encHard g z) _)
private lemma distNat_eq_of_isCleanDown {g : ℕ → ℕ} {t : ℕ} {s : BGRWState}
    (hs : IsCleanDown g t s) : s.distNat s.posNat (hardBGRWState g).posNat = t := by
  obtain ⟨hv, hadj, ⟨w, hlen, hpos⟩, -⟩ := hs
  let hom : hardWordGraph g →g s.graph :=
    ⟨fun u ↦ ⟨encHard g u, hv u⟩, fun h ↦ (s.adjNat_coe _ _).mp (hadj _ _ h)⟩
  have hinj : Function.Injective hom := fun _ _ h ↦ encHard_injective g (congrArg Subtype.val h)
  obtain ⟨p, hp, hp_len⟩ := exists_hardRoot_path g w
  obtain ⟨r_opt, hr_p, hr_l⟩ := s.isTree.connected.exists_path_of_dist (hom (hardRoot g)) (hom w)
  have heq : p.map hom = r_opt := (s.isTree.existsUnique_path _ _).unique (hp.map hinj) hr_p
  rw [s.distNat_comm, hpos, hardBGRWState_posNat, s.distNat_of_mem (hv (hardRoot g)) (hv w)]
  change s.graph.dist (hom (hardRoot g)) (hom w) = t
  rw [← hr_l, ← heq, Walk.length_map, hp_len, hlen]
private lemma isCleanDown_step_jump {g : ℕ → ℕ} {t : ℕ} {s : BGRWState}
    (hs : IsCleanDown g t s) {w : HardWord g} (hw_len : w.1.length = t)
    (hw_pos : s.posNat = encHard g w) {c : ℕ} (hc : c < g w.1.length) :
    IsCleanDown g (t + 1) (s.jumpTo (encHard g (hardChild w c hc))) ∧
    IsCleanDown g (t + 1) (s.addLeafAtPos.jumpTo (encHard g (hardChild w c hc))) := by
  obtain ⟨hv, hadj, _, hnb⟩ := hs; let w' := hardChild w c hc
  have hw'_len : w'.1.length = t + 1 := by simp [w', hardChild, hw_len]
  have hw'v : encHard g w' ∈ s.verts := hv w'
  have hw'v_add : encHard g w' ∈ s.addLeafAtPos.verts :=
    s.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ hw'v
  refine ⟨?_, ?_⟩
  · rw [s.jumpTo_of_mem hw'v]
    exact ⟨hv, fun u v h ↦ (s.adjNat_moveTo _ _ _ _).mpr (hadj u v h),
      ⟨w', hw'_len, rfl⟩, fun z hz ↦ by rw [s.neighborFinsetNat_moveTo]; exact hnb z (by omega)⟩
  · rw [s.addLeafAtPos.jumpTo_of_mem hw'v_add]
    refine ⟨fun u ↦ s.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ (hv u),
      fun u v h ↦ ?_, ⟨w', hw'_len, rfl⟩, fun z hz ↦ ?_⟩
    · rw [s.addLeafAtPos.adjNat_moveTo, s.adjNat_addLeafAtPos]; exact Or.inl (hadj u v h)
    · rw [s.addLeafAtPos.neighborFinsetNat_moveTo,
        s.neighborFinsetNat_addLeafAtPos_of_ne (fun h ↦ s.freshVertex_not_mem_verts (h ▸ hv z))
          (fun h ↦ by have := encHard_injective g (h.trans hw_pos); subst this; omega)]
      exact hnb z (by omega)
private lemma bgrwKernel_real_isCleanDown_ge {g : ℕ → ℕ} (hg : ∀ h : ℕ, 0 < g h)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {t : ℕ} {s : BGRWState} (hs : IsCleanDown g t s) :
    (g t : ℝ) / ((g t : ℝ) + 2) ≤ (bgrwKernel p s).real {s' | IsCleanDown g (t + 1) s'} := by
  classical
  have ⟨_, _, ⟨w, hw_len, hw_pos⟩, hnb⟩ := hs
  let E : Set BGRWState := {s' | IsCleanDown g (t + 1) s'}
  rw [bgrwKernel_real_apply p s (measurableSet_isCleanDown g (t + 1)), clampProb_eq_self hp0.le hp1]
  let C : Finset ℕ := childFinset g w
  have hC_card : C.card = g t := (card_childFinset g w).trans (congrArg g hw_len)
  have hC_sub : C ⊆ s.neighborFinsetNat s.posNat := by
    rw [hw_pos, hnb w (hw_len ▸ le_rfl)]; exact childFinset_subset_neighborFinsetNat g w
  have hC_sub_add : C ⊆ s.addLeafAtPos.neighborFinsetNat s.posNat :=
    s.neighborFinsetNat_addLeafAtPos_posNat ▸ hC_sub.trans (Finset.subset_insert _ _)
  have hd_pos : 0 < s.degAtPos := lt_of_lt_of_le (hg t)
    (s.card_neighborFinsetNat_posNat ▸ hC_card ▸ Finset.card_le_card hC_sub)
  have hd_le : s.degAtPos ≤ g t + 1 := by
    rw [BGRWState.degAtPos_def, BGRWState.degNat_def, hw_pos, hnb w (hw_len ▸ le_rfl),
      ← BGRWState.degNat_def]
    simpa [hw_len] using degNat_hardBGRWState_le g w
  have hC_mem : ∀ y ∈ C, s.jumpTo y ∈ E ∧ s.addLeafAtPos.jumpTo y ∈ E := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨⟨c, hc⟩, _, rfl⟩
    exact isCleanDown_step_jump hs hw_len hw_pos (Finset.mem_range.mp hc)
  have hsum_ind : ∀ (N : Finset ℕ) (f : ℕ → BGRWState) (c : ℝ), 0 ≤ c → C ⊆ N →
      (∀ y ∈ C, f y ∈ E) → (g t : ℝ) * c ≤ ∑ y ∈ N, c * E.indicator 1 (f y) :=
    fun N f c hc hsub hmem ↦ by
      calc (g t : ℝ) * c = ∑ _ ∈ C, c := by rw [Finset.sum_const, nsmul_eq_mul, hC_card]
        _ = ∑ y ∈ C, c * E.indicator 1 (f y) :=
            Finset.sum_congr rfl fun y hy ↦ by simp [indicator_of_mem (hmem y hy)]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            mul_nonneg hc (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hgrow_ge := hsum_ind _ _ (p / ((s.degAtPos : ℝ) + 1)) (div_nonneg hp0.le (by positivity))
    hC_sub_add fun y hy ↦ (hC_mem y hy).2
  have hstay_ge := hsum_ind _ _ ((1 - p) / (s.degAtPos : ℝ))
    (div_nonneg (sub_nonneg.mpr hp1) (Nat.cast_nonneg _)) hC_sub fun y hy ↦ (hC_mem y hy).1
  rw [ite_eq_right_iff.mpr (by omega)]
  have hd1_le : (s.degAtPos : ℝ) + 1 ≤ (g t : ℝ) + 2 := by
    exact_mod_cast Nat.add_le_add_right hd_le 1
  have hden1 : p / ((g t : ℝ) + 2) ≤ p / ((s.degAtPos : ℝ) + 1) :=
    div_le_div_of_nonneg_left hp0.le (by positivity) hd1_le
  have hden2 : (1 - p) / ((g t : ℝ) + 2) ≤ (1 - p) / (s.degAtPos : ℝ) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hp1) (Nat.cast_pos.mpr hd_pos) (by linarith)
  have hcomb : (g t : ℝ) / ((g t : ℝ) + 2) ≤
      (g t : ℝ) * (p / ((s.degAtPos : ℝ) + 1)) + (g t : ℝ) * ((1 - p) / (s.degAtPos : ℝ)) := by
    calc (g t : ℝ) / ((g t : ℝ) + 2)
        = (g t : ℝ) * (p / ((g t : ℝ) + 2) + (1 - p) / ((g t : ℝ) + 2)) := by
          have : (g t : ℝ) + 2 ≠ 0 := by positivity
          field_simp; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hden1 hden2) (Nat.cast_nonneg _)).trans_eq
          (mul_add _ _ _)
  linarith
private lemma prod_walkDown_ge_exp {g : ℕ → ℕ} (hg : ∀ h : ℕ, 0 < g h)
    (hsum : Summable (fun h : ℕ ↦ (1 : ℝ) / (g h : ℝ))) (N : ℕ) :
    Real.exp (-(2 * ∑' h : ℕ, (1 : ℝ) / (g h : ℝ))) ≤
      ∏ t ∈ Finset.range N, ((g t : ℝ) / ((g t : ℝ) + 2)) := by
  have hinv_le : ∏ t ∈ Finset.range N, (((g t : ℝ) + 2) / (g t : ℝ)) ≤
      Real.exp (2 * ∑' h : ℕ, (1 : ℝ) / (g h : ℝ)) := by
    calc ∏ t ∈ Finset.range N, (((g t : ℝ) + 2) / (g t : ℝ))
        ≤ ∏ t ∈ Finset.range N, Real.exp (2 * ((1 : ℝ) / (g t : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (by positivity) (Nat.cast_nonneg _))
            fun t _ ↦ by
              have hgt : (g t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hg t).ne'
              rw [show ((g t : ℝ) + 2) / (g t : ℝ) = 1 + 2 * ((1 : ℝ) / (g t : ℝ)) by field_simp]
              linarith [Real.add_one_le_exp (2 * ((1 : ℝ) / (g t : ℝ)))]
      _ = Real.exp (2 * ∑ t ∈ Finset.range N, ((1 : ℝ) / (g t : ℝ))) := by
          rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp (2 * ∑' h : ℕ, ((1 : ℝ) / (g h : ℝ))) := by
          rw [Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left
            (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity) (by positivity)
  have hprod_mul : (∏ t ∈ Finset.range N, ((g t : ℝ) / ((g t : ℝ) + 2))) *
      (∏ t ∈ Finset.range N, (((g t : ℝ) + 2) / (g t : ℝ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun t _ ↦ ?_
    have : (0 : ℝ) < g t := Nat.cast_pos.mpr (hg t); field_simp
  have hP_nn : 0 ≤ ∏ t ∈ Finset.range N, ((g t : ℝ) / ((g t : ℝ) + 2)) :=
    Finset.prod_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity)
  rw [Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left hinv_le hP_nn])
private lemma bgrwStateLaw_iInter_isCleanDown_pos {g : ℕ → ℕ} (hg : ∀ h : ℕ, 0 < g h)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsum : Summable (fun h : ℕ ↦ (1 : ℝ) / (g h : ℝ))) :
    0 < (bgrwStateLaw (hardBGRWState g) p).real (⋂ t : ℕ, {ω | IsCleanDown g t (ω t)}) := by
  let P := bgrwStateLaw (hardBGRWState g) p
  let A : ℕ → Set (ℕ → BGRWState) :=
    fun N ↦ ⋂ t ∈ Finset.range (N + 1), {ω | IsCleanDown g t (ω t)}
  have hA_filt : ∀ N : ℕ, MeasurableSet[bgrwFiltration N] (A N) := fun N ↦
    Finset.measurableSet_biInter (Finset.range (N + 1)) fun t ht ↦
      (measurableSet_isCleanDown g t).preimage ((adapted_bgrwFiltration t).mono
        (bgrwFiltration.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))) le_rfl)
  have hA_meas : ∀ N : ℕ, MeasurableSet (A N) := fun N ↦ bgrwFiltration.le N _ (hA_filt N)
  have hA_ge : ∀ N : ℕ,
      ENNReal.ofReal (∏ t ∈ Finset.range N, ((g t : ℝ) / ((g t : ℝ) + 2))) ≤ P (A N) := by
    intro N; induction N with
    | zero =>
      have hae : ∀ᵐ ω ∂P, ω ∈ A 0 := by
        filter_upwards [bgrwStateLaw_ae_zero (hardBGRWState g) p] with ω hω
        simp [A, hω, isCleanDown_zero_hardBGRWState]
      have h0 : P (A 0) = 1 := (measure_congr (ae_eq_univ.mpr hae)).trans measure_univ
      simp [h0]
    | succ N ih =>
      have hsplit : A (N + 1) =
          A N ∩ (fun ω ↦ ω (N + 1)) ⁻¹' {s' | IsCleanDown g (N + 1) s'} := by
        ext ω; simp only [A, Finset.range_add_one, mem_iInter, Finset.mem_insert, mem_ofPred_eq,
          mem_inter_iff, mem_preimage]
        exact ⟨fun h ↦ ⟨fun t ht ↦ h t (Or.inr ht), h (N + 1) (Or.inl rfl)⟩,
          fun ⟨h1, h2⟩ t ht ↦ ht.elim (fun heq ↦ heq ▸ h2) (h1 t)⟩
      have hev : P (A (N + 1)) =
          ∫⁻ ω in A N, bgrwKernel p (ω N) {s' | IsCleanDown g (N + 1) s'} ∂P := by
        rw [hsplit]; dsimp only [P]
        rw [bgrwStateLaw_def,
          bgrwLaw_inter_eval_succ _ p N (hA_filt N) (measurableSet_isCleanDown g (N + 1))]
      rw [hev]
      have hpt : ∀ ω ∈ A N, ENNReal.ofReal ((g N : ℝ) / ((g N : ℝ) + 2)) ≤
          bgrwKernel p (ω N) {s' | IsCleanDown g (N + 1) s'} := fun ω hω ↦ by
        simp only [A, mem_iInter, Finset.mem_range, mem_ofPred_eq] at hω
        have hreal := bgrwKernel_real_isCleanDown_ge hg hp0 hp1 (hω N (Nat.lt_succ_self N))
        rw [Measure.real] at hreal
        exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
      rw [Finset.prod_range_succ, mul_comm _ ((g N : ℝ) / ((g N : ℝ) + 2)),
        ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) (by positivity))]
      exact (mul_le_mul' le_rfl ih).trans
        ((setLIntegral_const _ _).symm.trans_le (setLIntegral_mono' (hA_meas N) hpt))
  have hanti : Antitone A := fun _ _ hmn _ hω ↦ by
    simp only [A, mem_iInter, Finset.mem_range] at hω ⊢; exact fun t ht ↦ hω t (by omega)
  have hiInter_eq : (⋂ N : ℕ, A N) = ⋂ t : ℕ, {ω | IsCleanDown g t (ω t)} := by
    ext ω; simp only [A, mem_iInter, Finset.mem_range]
    exact ⟨fun h t ↦ h t t (Nat.lt_succ_self t), fun h _ t _ ↦ h t⟩
  let c := Real.exp (-(2 * ∑' h : ℕ, (1 : ℝ) / (g h : ℝ)))
  have hc_pos : 0 < c := Real.exp_pos _
  have hmeas_lim : ENNReal.ofReal c ≤ P (⋂ t : ℕ, {ω | IsCleanDown g t (ω t)}) := by
    rw [← hiInter_eq,
      hanti.measure_iInter (fun N ↦ (hA_meas N).nullMeasurableSet) ⟨0, measure_ne_top P (A 0)⟩]
    exact le_iInf fun N ↦
      (ENNReal.ofReal_le_ofReal (prod_walkDown_ge_exp hg hsum N)).trans (hA_ge N)
  have htr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top P _)).mpr hmeas_lim
  rw [ENNReal.toReal_ofReal hc_pos.le] at htr; exact hc_pos.trans_le htr
/-- **Example 6.1 (Walk-down event)**: for `0 < p ≤ 1`, `g h > 0`, and `∑ 1 / g(h) < ∞`, the
walker stays at distance `t` from the root for all `t : ℕ` with strictly positive probability. -/
theorem bgrwStateLaw_real_distNat_eq_hardBGRWState_pos {g : ℕ → ℕ} (hg : ∀ h : ℕ, 0 < g h)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsum : Summable (fun h : ℕ ↦ (1 : ℝ) / (g h : ℝ))) :
    0 < (bgrwStateLaw (hardBGRWState g) p).real
      {ω | ∀ t : ℕ, (ω t).distNat (ω t).posNat (hardBGRWState g).posNat = t} :=
  (bgrwStateLaw_iInter_isCleanDown_pos hg hp0 hp1 hsum).trans_le <|
    measureReal_mono (fun _ hω t ↦ distNat_eq_of_isCleanDown (mem_iInter.mp hω t))
      (measure_ne_top _ _)
private lemma maxBallDeg_pathTreeClass_le_two (r m : ℕ) :
    maxBallDeg r (pathTreeClass m) ≤ 2 := by
  rw [← pathBGRWState_toTreeClass, maxBallDeg_toTreeClass_le_iff]
  intro u _ _; rw [BGRWState.degNat_def]
  have hsub : (pathBGRWState m).neighborFinsetNat u ⊆ {u - 1, u + 1} := fun v hv ↦ by
    have hadj := (pathBGRWState m).mem_neighborFinsetNat.mp hv
    rw [adjNat_pathBGRWState] at hadj; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
private lemma hardChild_walk_dist_le {g : ℕ → ℕ} (hg : ∀ h : ℕ, 0 < g h)
    {s : BGRWState} (hv : ∀ u : HardWord g, encHard g u ∈ s.verts)
    (hadj : ∀ u v : HardWord g, (hardWordGraph g).Adj u v → s.adjNat (encHard g u) (encHard g v))
    (u : HardWord g) :
    ∀ d : ℕ, s.distNat (encHard g u) (encHard g (replicateZeroWord hg u d)) ≤ d
  | 0 => by simp [replicateZeroWord]
  | d + 1 => by
      have ha := hadj (replicateZeroWord hg u d) (replicateZeroWord hg u (d + 1)) (Or.inl ⟨0, rfl⟩)
      have ht := s.distNat_triangle (hv u) (hv (replicateZeroWord hg u d))
        (hv (replicateZeroWord hg u (d + 1)))
      have h1 := s.distNat_eq_one_iff_adjNat.mpr ha
      have ih := hardChild_walk_dist_le hg hv hadj u d; omega
private lemma treeBGRWLaw_tauPath_eq_top_pos_of_cleanDown {g : ℕ → ℕ} (hg : ∀ h : ℕ, 0 < g h)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsum : Summable (fun h : ℕ ↦ (1 : ℝ) / (g h : ℝ))) {ℓ : ℕ}
    (hno : ∀ (t : ℕ) (s : BGRWState), IsCleanDown g t s →
      treeBall ℓ s.toTreeClass ≠ pathTreeClass ℓ) :
    0 < (treeBGRWLaw (Measure.dirac (hardBGRWState g).toTreeClass) p).real
      {ω | tauPath ℓ ω = ⊤} := by
  let M : (ℕ → BGRWState) → (ℕ → RootedTreeClass) := fun ω n ↦ (ω n).toTreeClass
  have hM : Measurable M := measurable_pi_iff.mpr fun n ↦
    measurable_toTreeClass.comp (measurable_pi_apply n)
  rw [← bgrwStateLaw_map_toTreeClass,
    show {η : ℕ → RootedTreeClass | tauPath ℓ η = ⊤} = {η | tauPath ℓ η < ⊤}ᶜ by
      ext; simp [lt_top_iff_ne_top],
    Measure.real, Measure.map_apply hM (measurableSet_tauPath_lt_top ℓ).compl, ← Measure.real]
  refine (bgrwStateLaw_iInter_isCleanDown_pos hg hp0 hp1 hsum).trans_le
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, tauPath_lt_top_iff, not_exists, M]
  exact fun t ↦ hno t (ω t) (mem_iInter.mp hω t)
/-- **Example 6.1 (Non-escapability)**: for `0 < p ≤ 1`, `g h > 0`, and `∑ 1 / g(h) < ∞`,
`Measure.dirac (hardBGRWState g).toTreeClass` is not `p`-escapable. -/
theorem not_isPEscapable_hardBGRWState {g : ℕ → ℕ} (hg : ∀ h : ℕ, 0 < g h)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsum : Summable (fun h : ℕ ↦ (1 : ℝ) / (g h : ℝ))) :
    ¬ IsPEscapable p (Measure.dirac (hardBGRWState g).toTreeClass) := by
  obtain ⟨H, hH⟩ := (Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero) (1 / 3) (by positivity)
  have hgH : ∀ h ≥ H, 3 ≤ g h := fun h hh ↦ by
    have hlt := hH h hh; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    by_contra hnot; have hle2 : (g h : ℝ) ≤ 2 := by exact_mod_cast (show g h ≤ 2 by omega)
    linarith [one_div_le_one_div_of_le (Nat.cast_pos.mpr (hg h)) hle2]
  have hpos := treeBGRWLaw_tauPath_eq_top_pos_of_cleanDown hg hp0 hp1 hsum (ℓ := H + 1)
    fun t s hs hball ↦ by
      obtain ⟨hv, hadj, ⟨w, hw_len, hw_pos⟩, hnb⟩ := hs
      let z := replicateZeroWord hg w (H - t)
      have hz_len : H ≤ z.1.length := by rw [replicateZeroWord_length, hw_len]; omega
      have hz_ge : t ≤ z.1.length := by rw [replicateZeroWord_length, hw_len]; omega
      have hdist_z : s.distNat s.posNat (encHard g z) ≤ H := by
        rw [hw_pos]; exact (hardChild_walk_dist_le hg hv hadj w (H - t)).trans (by omega)
      have hdeg_z : 3 ≤ s.degNat (encHard g z) := by
        rw [BGRWState.degNat_def, hnb z hz_ge]
        exact (hgH z.1.length hz_len).trans
          (card_childFinset g z ▸ Finset.card_le_card (childFinset_subset_neighborFinsetNat g z))
      have h3 : 3 ≤ maxBallDeg H s.toTreeClass :=
        (le_maxBallDeg_toTreeClass_iff H 3 s).mpr ⟨encHard g z, hv z, hdist_z, hdeg_z⟩
      rw [← maxBallDeg_treeBall_succ H, hball] at h3
      have hle2 := maxBallDeg_pathTreeClass_le_two H (H + 1); omega
  intro hesc
  have h0 : treeBGRWLaw (Measure.dirac (hardBGRWState g).toTreeClass) p
      {ω | tauPath (H + 1) ω = ⊤} = 0 :=
    measure_mono_null
      (fun ω (htop : tauPath (H + 1) ω = ⊤) ↦
        show ¬tauPath (H + 1) ω < ⊤ from fun hlt ↦ hlt.ne htop)
      (ae_iff.mp (hesc (H + 1) (by omega)))
  simp [Measure.real, h0] at hpos
/-- **Example 6.1 (`g(h) ≥ 2` case)**: when `g h ≥ 2` for all `h : ℕ` and `∑ 1 / g(h) < ∞`, for
every `ℓ ≥ 1` there is strictly positive probability that `tauPath ℓ = ⊤`. -/
theorem treeBGRWLaw_real_tauPath_eq_top_pos_hardBGRWState {g : ℕ → ℕ}
    (hg : ∀ h : ℕ, 2 ≤ g h) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsum : Summable (fun h : ℕ ↦ (1 : ℝ) / (g h : ℝ))) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    0 < (treeBGRWLaw (Measure.dirac (hardBGRWState g).toTreeClass) p).real
      {ω | tauPath ℓ ω = ⊤} :=
  treeBGRWLaw_tauPath_eq_top_pos_of_cleanDown (fun h ↦ by have := hg h; omega) hp0 hp1 hsum
    fun t s ⟨_, _, ⟨w, hw_len, hw_pos⟩, hnb⟩ hball ↦ by
      have hC_sub : childFinset g w ⊆ s.neighborFinsetNat s.posNat := by
        rw [hw_pos, hnb w (hw_len ▸ le_rfl)]; exact childFinset_subset_neighborFinsetNat g w
      have hdeg2 : 2 ≤ s.degAtPos := by
        rw [← s.card_neighborFinsetNat_posNat]
        exact (hg w.1.length).trans (card_childFinset g w ▸ Finset.card_le_card hC_sub)
      have hrdeg := congrArg rootDeg hball
      rw [rootDeg_treeBall_of_one_le hℓ, rootDeg_toTreeClass, rootDeg_pathTreeClass hℓ] at hrdeg
      omega
/-- **Boundary counterexample for Example 6.1 (`g 0 = 1`, `ℓ = 1`)**: `g h = 2 ^ h` satisfies
`g h > 0` for all `h` and `∑ 1 / g(h) < ∞`, yet `[T_hard, x_hard]_1 = [Q_1, 1]` at `t = 0`, so
`ℙ(τ_1 = ⊤) = 0`. -/
theorem exists_hardBGRWState_tauPath_one_eq_top_real_zero (p : ℝ) :
    ∃ g : ℕ → ℕ, (∀ h : ℕ, 0 < g h) ∧ Summable (fun h : ℕ ↦ (1 : ℝ) / (g h : ℝ)) ∧
      (treeBGRWLaw (Measure.dirac (hardBGRWState g).toTreeClass) p).real
        {ω | tauPath 1 ω = ⊤} = 0 := by
  let g : ℕ → ℕ := fun h ↦ 2 ^ h
  have hsum : Summable (fun h : ℕ ↦ (1 : ℝ) / (g h : ℝ)) := by
    rw [show (fun h : ℕ ↦ (1 : ℝ) / (g h : ℝ)) = fun h : ℕ ↦ ((1 / 2 : ℝ)) ^ h by
      ext h; dsimp only [g]; push_cast; rw [one_div, one_div, inv_pow]]
    exact summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine ⟨g, fun h ↦ pow_pos (by norm_num) h, hsum, ?_⟩
  have hball1 : treeBall 1 (hardBGRWState g).toTreeClass = pathTreeClass 1 := by
    let s := hardBGRWState g
    obtain ⟨c, hc_nb⟩ := Finset.card_eq_one.mp
      (s.card_neighborFinsetNat_posNat.trans (degAtPos_hardBGRWState g))
    have ha_rc : s.adjNat s.posNat c :=
      s.mem_neighborFinsetNat.mp (hc_nb ▸ Finset.mem_singleton_self c)
    have hcv : c ∈ s.verts := s.adjNat_mem_right ha_rc
    have hne_rc : s.posNat ≠ c := fun h ↦
      s.graph.loopless.irrefl s.pos ((s.adjNat_coe s.pos s.pos).mp (s.posNat_def ▸ h ▸ ha_rc))
    have htwo : ∀ v : s.graph.closedBallSet s.pos 1, v.1.1 = s.posNat ∨ v.1.1 = c := fun v ↦ by
      have hd := (mem_closedBallSet_iff_distNat_le s 1 v.1).mp v.2
      rcases Nat.eq_zero_or_pos (s.distNat s.posNat v.1.1) with hd0 | hdpos
      · exact Or.inl ((s.distNat_eq_zero_iff s.posNat_mem_verts v.1.2).mp hd0).symm
      · have hmem : v.1.1 ∈ s.neighborFinsetNat s.posNat := s.mem_neighborFinsetNat.mpr
          (s.distNat_eq_one_iff_adjNat.mp (le_antisymm hd hdpos))
        exact Or.inr (Finset.mem_singleton.mp (hc_nb ▸ hmem))
    have hc_b : (⟨c, hcv⟩ : s.verts) ∈ s.graph.closedBallSet s.pos 1 := by
      rw [mem_closedBallSet_iff_distNat_le, s.distNat_eq_one_iff_adjNat.mpr ha_rc]
    have hr_b : (⟨s.posNat, s.posNat_mem_verts⟩ : s.verts) ∈ s.graph.closedBallSet s.pos 1 := by
      rw [mem_closedBallSet_iff_distNat_le, s.distNat_self]; omega
    let toF : s.graph.closedBallSet s.pos 1 → Fin 2 := fun v ↦
      @ite _ (v.1.1 = s.posNat) (Classical.dec _) (Fin.last 1) 0
    let invF : Fin 2 → s.graph.closedBallSet s.pos 1 := fun i ↦
      if i = Fin.last 1 then ⟨⟨s.posNat, s.posNat_mem_verts⟩, hr_b⟩ else ⟨⟨c, hcv⟩, hc_b⟩
    rw [BGRWState.toTreeClass_def, treeBall_mkTreeClass, pathTreeClass_def]
    exact mkTreeClass_eq_of_pointedIso _ _ _ _
      ⟨⟨⟨toF, invF,
         fun v ↦ by
           rcases htwo v with hv0 | hv1 <;> apply Subtype.ext <;> apply Subtype.ext
           · simp [toF, invF, hv0]
           · simp [toF, invF, hv1, hne_rc.symm],
         fun i ↦ by fin_cases i <;> simp [toF, invF, hne_rc.symm]⟩,
        fun {u v} ↦ by
          dsimp only [Equiv.coe_fn_mk]
          rw [pathGraph_adj, closedBallGraph_adj, ← s.adjNat_coe]
          rcases htwo u with hu0 | hu1 <;> rcases htwo v with hv0 | hv1
          · simp [toF, hu0, hv0]
          · simp [toF, hu0, hv1, hne_rc.symm, ha_rc]
          · simp [toF, hu1, hv0, hne_rc.symm, s.adjNat_symm ha_rc]
          · simp [toF, hu1, hv1, hne_rc.symm]⟩,
       by rw [RelIso.coe_fn_mk]; simp [toF, s, BGRWState.posNat_def]⟩
  have hae0 : ∀ᵐ ω ∂(treeBGRWLaw (Measure.dirac (hardBGRWState g).toTreeClass) p),
      ω 0 = (hardBGRWState g).toTreeClass := by
    rw [treeBGRWLaw_def]; exact markovChainLaw_dirac_ae_apply_zero (treeBGRWKernel p) _
  have h0 : treeBGRWLaw (Measure.dirac (hardBGRWState g).toTreeClass) p
      {ω | tauPath 1 ω = ⊤} = 0 :=
    measure_mono_null (fun ω (htop : tauPath 1 ω = ⊤) ↦
      show ω 0 ≠ (hardBGRWState g).toTreeClass from fun hω ↦
        (tauPath_lt_top_iff.mpr ⟨0, by rw [hω, hball1]⟩).ne htop) (ae_iff.mp hae0)
  simp [Measure.real, h0]

end HardTree

/-! ### 3. Quantitative Ball-Degree Estimate and Cesàro Tightness (`Lemma 7.1`) -/

section Tightness

private lemma measurable_maxBallDeg (r : ℕ) : Measurable (maxBallDeg r) :=
  measurable_to_countable' fun m ↦ by
    rw [show maxBallDeg r ⁻¹' {m} =
        {x : RootedTreeClass | (maxBallDeg r x : ℝ) = (m : ℝ)} by ext; simp [Nat.cast_inj]]
    exact (isClosed_eq (isRLocal_maxBallDeg r).continuous continuous_const).measurableSet
private lemma measurable_rootDeg : Measurable rootDeg :=
  maxBallDeg_zero_eq_rootDeg ▸ measurable_maxBallDeg 0
private lemma one_step_maxBallDeg_kernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {j k : ℕ} (hk : 1 ≤ k) {x : RootedTreeClass}
    (hmax : k ≤ maxBallDeg (j + 1) x) (hroot : rootDeg x < k) :
    ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ treeBGRWKernel p x {z | k ≤ maxBallDeg j z} := by
  let s := repBGRWState x; have hsx : s.toTreeClass = x := repBGRWState_toTreeClass x
  have hdeg_s : s.degAtPos < k := by rwa [← rootDeg_toTreeClass, hsx]
  rw [← hsx] at hmax
  obtain ⟨u, hu_v, hu_dist, hu_deg⟩ := (le_maxBallDeg_toTreeClass_iff (j + 1) k s).mp hmax
  have hu_ne : u ≠ s.posNat := fun heq ↦ by rw [heq, ← s.degAtPos_def] at hu_deg; omega
  have hex_v : ∃ v_sub : s.verts, s.graph.Adj s.pos v_sub ∧ s.graph.dist v_sub ⟨u, hu_v⟩ ≤ j := by
    obtain ⟨q₀, _, hq₀⟩ := s.isTree.connected.exists_path_of_dist s.pos ⟨u, hu_v⟩
    have hlen : q₀.length ≤ j + 1 := by rwa [hq₀, ← s.distNat_coe, ← s.posNat_def]
    have hne : s.pos ≠ ⟨u, hu_v⟩ := fun h ↦ hu_ne (congrArg Subtype.val h).symm
    suffices ∀ {a b : s.verts} (w : s.graph.Walk a b),
        a ≠ b → w.length ≤ j + 1 → ∃ v, s.graph.Adj a v ∧ s.graph.dist v b ≤ j from
      this q₀ hne hlen
    rintro a b (_ | ⟨hadj, q⟩) hne hl
    · exact (hne rfl).elim
    · rw [Walk.length_cons] at hl; exact ⟨_, hadj, (SimpleGraph.dist_le q).trans (by omega)⟩
  obtain ⟨v_sub, hadj, hdist_vu⟩ := hex_v; let v := v_sub.1
  have hv_nb : v ∈ s.neighborFinsetNat s.posNat := by
    rw [s.mem_neighborFinsetNat, BGRWState.posNat_def, s.adjNat_coe]; exact hadj
  have hv_nb_add : v ∈ s.addLeafAtPos.neighborFinsetNat s.posNat :=
    s.neighborFinsetNat_addLeafAtPos_posNat ▸ Finset.mem_insert_of_mem hv_nb
  have hd_vu : s.distNat v u ≤ j := (s.distNat_of_mem v_sub.2 hu_v).trans_le hdist_vu
  have hd_pos : 0 < s.degAtPos :=
    s.card_neighborFinsetNat_posNat ▸ Finset.card_pos.mpr ⟨v, hv_nb⟩
  let G_j : Set RootedTreeClass := {z | k ≤ maxBallDeg j z}
  have hGm : MeasurableSet G_j :=
    measurable_maxBallDeg j (MeasurableSet.of_discrete (s := {m : ℕ | k ≤ m}))
  have hstay_in : (s.jumpTo v).toTreeClass ∈ G_j := by
    rw [s.jumpTo_of_mem v_sub.2]; refine (le_maxBallDeg_toTreeClass_iff j k _).mpr ⟨u, hu_v, ?_, ?_⟩
    · rw [s.distNat_moveTo, s.posNat_moveTo]; exact hd_vu
    · rw [s.degNat_moveTo]; exact hu_deg
  have hgrow_in : (s.addLeafAtPos.jumpTo v).toTreeClass ∈ G_j := by
    have hv_add : v ∈ s.addLeafAtPos.verts :=
      s.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ v_sub.2
    have hu_add : u ∈ s.addLeafAtPos.verts := s.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ hu_v
    rw [s.addLeafAtPos.jumpTo_of_mem hv_add]
    refine (le_maxBallDeg_toTreeClass_iff j k _).mpr ⟨u, hu_add, ?_, ?_⟩
    · rw [s.addLeafAtPos.distNat_moveTo, s.addLeafAtPos.posNat_moveTo,
        s.distNat_addLeafAtPos_of_mem v_sub.2 hu_v]; exact hd_vu
    · rw [s.addLeafAtPos.degNat_moveTo,
        s.degNat_addLeafAtPos_of_ne (fun h ↦ s.freshVertex_not_mem_verts (h ▸ hu_v)) hu_ne]
      exact hu_deg
  have hreal : 1 / ((k : ℝ) + 1) ≤ (treeBGRWKernel p x).real G_j := by
    rw [← hsx, ← bgrwKernel_map_toTreeClass, Measure.real,
      Measure.map_apply measurable_toTreeClass hGm, ← Measure.real,
      bgrwKernel_real_apply p s (measurable_toTreeClass hGm), clampProb_eq_self hp0 hp1,
      ite_eq_right_iff.mpr (by omega)]
    have h1 := Finset.single_le_sum
      (f := fun y ↦ (p / ((s.degAtPos : ℝ) + 1)) *
        (BGRWState.toTreeClass ⁻¹' G_j).indicator 1 (s.addLeafAtPos.jumpTo y))
      (fun _ _ ↦ mul_nonneg (div_nonneg hp0 (by positivity))
        (indicator_nonneg (fun _ _ ↦ zero_le_one) _)) hv_nb_add
    have h2 := Finset.single_le_sum
      (f := fun y ↦ ((1 - p) / (s.degAtPos : ℝ)) *
        (BGRWState.toTreeClass ⁻¹' G_j).indicator 1 (s.jumpTo y))
      (fun _ _ ↦ mul_nonneg (div_nonneg (sub_nonneg.mpr hp1) (Nat.cast_nonneg _))
        (indicator_nonneg (fun _ _ ↦ zero_le_one) _)) hv_nb
    simp only [mem_preimage, hgrow_in, hstay_in, indicator_of_mem, Pi.one_apply, mul_one] at h1 h2
    have hd_le_k1 : (s.degAtPos : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      exact_mod_cast (by omega : s.degAtPos + 1 ≤ k + 1)
    have hb1 : p / ((k : ℝ) + 1) ≤ p / ((s.degAtPos : ℝ) + 1) :=
      div_le_div_of_nonneg_left hp0 (by positivity) hd_le_k1
    have hb2 : (1 - p) / ((k : ℝ) + 1) ≤ (1 - p) / (s.degAtPos : ℝ) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hp1) (Nat.cast_pos.mpr hd_pos) (by linarith)
    have hsum_eq : p / ((k : ℝ) + 1) + (1 - p) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    have := hk; linarith
  rw [Measure.real] at hreal
  exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
private lemma treeBGRWLaw_real_maxBallDeg_succ_lt_le
    (μ : ProbabilityMeasure RootedTreeClass) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {j k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    (treeBGRWLaw (μ : Measure RootedTreeClass) p).real
        {ω | k ≤ maxBallDeg (j + 1) (ω t) ∧ rootDeg (ω t) < k} ≤
      ((k : ℝ) + 1) * (treeBGRWLaw (μ : Measure RootedTreeClass) p).real
        {ω | k ≤ maxBallDeg j (ω (t + 1))} := by
  let P := treeBGRWLaw (μ : Measure RootedTreeClass) p
  let B : Set (ℕ → RootedTreeClass) :=
    {ω | k ≤ maxBallDeg (j + 1) (ω t) ∧ rootDeg (ω t) < k}
  let C : Set RootedTreeClass := {z | k ≤ maxBallDeg j z}
  have hS : MeasurableSet {x : RootedTreeClass | k ≤ maxBallDeg (j + 1) x ∧ rootDeg x < k} :=
    (measurable_maxBallDeg (j + 1) (MeasurableSet.of_discrete (s := {m : ℕ | k ≤ m}))).inter
      (measurable_rootDeg (MeasurableSet.of_discrete (s := {m : ℕ | m < k})))
  have hBf : MeasurableSet[Filtration.piLE t] B := hS.preimage (Filtration.adapted_piLE t)
  have hCm : MeasurableSet C :=
    measurable_maxBallDeg j (MeasurableSet.of_discrete (s := {m : ℕ | k ≤ m}))
  have heval : P (B ∩ (fun ω ↦ ω (t + 1)) ⁻¹' C) = ∫⁻ ω in B, treeBGRWKernel p (ω t) C ∂P := by
    rw [show P = markovChainLaw (μ : Measure RootedTreeClass) (treeBGRWKernel p) from
      treeBGRWLaw_def _ _]
    exact Measure.markovChainLaw_inter_preimage_eval_succ _ _ t hBf hCm
  have hineq : ENNReal.ofReal (1 / ((k : ℝ) + 1)) * P B ≤ P ((fun ω ↦ ω (t + 1)) ⁻¹' C) :=
    (setLIntegral_const _ _).symm.trans_le <|
      (setLIntegral_mono' (Filtration.piLE.le t _ hBf)
        fun _ hω ↦ one_step_maxBallDeg_kernel hp0 hp1 hk hω.1 hω.2).trans <|
        heval.symm.trans_le (measure_mono inter_subset_right)
  have hreal := (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P B))
    (measure_ne_top P _)).mpr hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hreal hk_pos.le
  rwa [← mul_assoc, mul_one_div_cancel hk_pos.ne', one_mul] at hmul
private lemma treeBGRWLaw_real_maxBallDeg_succ_split
    (μ : ProbabilityMeasure RootedTreeClass) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {j k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    (treeBGRWLaw (μ : Measure RootedTreeClass) p).real {ω | k ≤ maxBallDeg (j + 1) (ω t)} ≤
      (treeBGRWLaw (μ : Measure RootedTreeClass) p).real {ω | k ≤ rootDeg (ω t)} +
        ((k : ℝ) + 1) * (treeBGRWLaw (μ : Measure RootedTreeClass) p).real
          {ω | k ≤ maxBallDeg j (ω (t + 1))} := by
  have hsub : {ω : ℕ → RootedTreeClass | k ≤ maxBallDeg (j + 1) (ω t)} ⊆
      {ω | k ≤ rootDeg (ω t)} ∪ {ω | k ≤ maxBallDeg (j + 1) (ω t) ∧ rootDeg (ω t) < k} :=
    fun ω hω ↦ if hr : k ≤ rootDeg (ω t) then Or.inl hr else Or.inr ⟨hω, Nat.lt_of_not_le hr⟩
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans <|
    (measureReal_union_le _ _).trans <|
      add_le_add_right (treeBGRWLaw_real_maxBallDeg_succ_lt_le μ hp0 hp1 hk t) _
private lemma sum_treeBGRWLaw_maxBallDeg_ge_le
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : ProbabilityMeasure RootedTreeClass) {C α D : ℝ} (hC : 0 < C)
    (hdeg : ∀ n ≥ 1, ∀ k ≥ 1,
      ∑ t ∈ Finset.range (n + 1),
        (treeBGRWLaw (μ : Measure RootedTreeClass) p).real {ω | k ≤ rootDeg (ω t)} ≤
      C * ((n : ℝ) + D) * Real.exp (-α * (k : ℝ))) :
    ∀ (j : ℕ) {m k : ℕ}, 1 ≤ m → 1 ≤ k →
      ∑ t ∈ Finset.range (m + 1),
        (treeBGRWLaw (μ : Measure RootedTreeClass) p).real {ω | k ≤ maxBallDeg j (ω t)} ≤
      C * ((((k : ℝ) + 1) ^ (j + 1) - 1) / (k : ℝ)) * ((m : ℝ) + D + (j : ℝ)) *
        Real.exp (-α * (k : ℝ)) := by
  let P := treeBGRWLaw (μ : Measure RootedTreeClass) p
  intro j; induction j with
  | zero =>
    intro m k hm hk; have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp_rw [maxBallDeg_zero]
    rw [show (((k : ℝ) + 1) ^ (0 + 1) - 1) / (k : ℝ) = 1 by
      rw [pow_one, add_sub_cancel_right, div_self hk0], mul_one, Nat.cast_zero, add_zero]
    exact hdeg m hm k hk
  | succ j ih =>
    intro m k hm hk; have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_step : ∑ t ∈ Finset.range (m + 1), P.real {ω | k ≤ maxBallDeg (j + 1) (ω t)} ≤
        (∑ t ∈ Finset.range (m + 1), P.real {ω | k ≤ rootDeg (ω t)}) +
        ((k : ℝ) + 1) * ∑ t ∈ Finset.range (m + 1), P.real {ω | k ≤ maxBallDeg j (ω (t + 1))} := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t _ ↦ treeBGRWLaw_real_maxBallDeg_succ_split μ hp0 hp1 hk t
    have hshift_le : ∑ t ∈ Finset.range (m + 1), P.real {ω | k ≤ maxBallDeg j (ω (t + 1))} ≤
        ∑ t ∈ Finset.range ((m + 1) + 1), P.real {ω | k ≤ maxBallDeg j (ω t)} := by
      rw [Finset.sum_range_succ' (fun t ↦ P.real {ω | k ≤ maxBallDeg j (ω t)}) (m + 1)]
      exact le_add_of_nonneg_right measureReal_nonneg
    have h1 := (hdeg m hm k hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg (j + 1))) hC.le)
      (Real.exp_pos _).le)
    have h2 := mul_le_mul_of_nonneg_left
      (hshift_le.trans (ih (Nat.succ_pos m) hk)) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    rw [show ((m + 1 : ℕ) : ℝ) + D + (j : ℝ) = (m : ℝ) + D + ((j + 1 : ℕ) : ℝ) by
      push_cast; ring] at h2
    have hrec : C + ((k : ℝ) + 1) * (C * ((((k : ℝ) + 1) ^ (j + 1) - 1) / (k : ℝ))) =
        C * ((((k : ℝ) + 1) ^ (j + 1 + 1) - 1) / (k : ℝ)) := by field_simp; ring
    calc ∑ t ∈ Finset.range (m + 1), P.real {ω | k ≤ maxBallDeg (j + 1) (ω t)}
        ≤ _ := hsum_step.trans (add_le_add h1 h2)
      _ = (C + ((k : ℝ) + 1) * (C * ((((k : ℝ) + 1) ^ (j + 1) - 1) / (k : ℝ)))) *
            ((m : ℝ) + D + ((j + 1 : ℕ) : ℝ)) * Real.exp (-α * (k : ℝ)) := by ring
      _ = _ := by rw [hrec]
/-- **Lemma 7.1 (Quantitative ball-degree estimate, `\label{lem:tightness}`)**: under exponential
summed root-degree tails, `cesaroMeasure μ p n` satisfies the quantitative `maxBallDeg r` bound. -/
theorem cesaroMeasure_maxBallDeg_ge_le
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : ProbabilityMeasure RootedTreeClass) {C α D : ℝ} (hC : 0 < C)
    (hdeg : ∀ n ≥ 1, ∀ k ≥ 1,
      ∑ t ∈ Finset.range (n + 1),
        (treeBGRWLaw (μ : Measure RootedTreeClass) p).real {ω | k ≤ rootDeg (ω t)} ≤
      C * ((n : ℝ) + D) * Real.exp (-α * (k : ℝ)))
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (n : ℕ) :
    (cesaroMeasure μ p n : Measure RootedTreeClass).real {x | k ≤ maxBallDeg r x} ≤
      C * (((n : ℝ) + D + (r : ℝ)) / ((n : ℝ) + 1)) *
        ((((k : ℝ) + 1) ^ (r + 1) - 1) / (k : ℝ)) * Real.exp (-α * (k : ℝ)) := by
  let A : Set RootedTreeClass := {x | k ≤ maxBallDeg r x}
  have hAm : MeasurableSet A :=
    measurable_maxBallDeg r (MeasurableSet.of_discrete (s := {m : ℕ | k ≤ m}))
  have hmul := cesaroMeasure_real_mul μ p n hAm; dsimp only [A, mem_ofPred_eq] at hmul
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add, one_mul, Finset.range_one, Finset.sum_singleton] at hmul
    simp only [Nat.cast_zero, zero_add, div_one, hmul]
    let P := treeBGRWLaw (μ : Measure RootedTreeClass) p
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, r = j + 1 := ⟨r - 1, by omega⟩
    have hsplit0 := treeBGRWLaw_real_maxBallDeg_succ_split μ hp0 hp1 (j := j) hk 0
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp0_le : P.real {ω | k ≤ rootDeg (ω 0)} ≤
        C * (D + ((j + 1 : ℕ) : ℝ)) * Real.exp (-α * (k : ℝ)) := by
      have hsum2 : P.real {ω | k ≤ rootDeg (ω 0)} ≤
          ∑ t ∈ Finset.range 2, P.real {ω | k ≤ rootDeg (ω t)} := by
        rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
        exact le_add_of_nonneg_right measureReal_nonneg
      have hle_j : ((1 : ℕ) : ℝ) + D ≤ D + ((j + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        rw [Nat.cast_one]; linarith
      exact (hsum2.trans (hdeg 1 le_rfl k hk)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_j hC.le) (Real.exp_pos _).le)
    have hp1_le : P.real {ω | k ≤ maxBallDeg j (ω 1)} ≤
        C * ((((k : ℝ) + 1) ^ (j + 1) - 1) / (k : ℝ)) *
          (D + ((j + 1 : ℕ) : ℝ)) * Real.exp (-α * (k : ℝ)) := by
      have hsum2 : P.real {ω | k ≤ maxBallDeg j (ω 1)} ≤
          ∑ t ∈ Finset.range 2, P.real {ω | k ≤ maxBallDeg j (ω t)} := by
        rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
        exact le_add_of_nonneg_left measureReal_nonneg
      have hih := sum_treeBGRWLaw_maxBallDeg_ge_le hp0 hp1 μ hC hdeg j le_rfl hk
      rw [show ((1 : ℕ) : ℝ) + D + (j : ℝ) = D + ((j + 1 : ℕ) : ℝ) by push_cast; ring] at hih
      exact hsum2.trans hih
    have hrec : C + ((k : ℝ) + 1) * (C * ((((k : ℝ) + 1) ^ (j + 1) - 1) / (k : ℝ))) =
        C * ((((k : ℝ) + 1) ^ (j + 1 + 1) - 1) / (k : ℝ)) := by field_simp; ring
    calc P.real {ω | k ≤ maxBallDeg (j + 1) (ω 0)}
        ≤ _ := hsplit0.trans (add_le_add hp0_le (mul_le_mul_of_nonneg_left hp1_le (by positivity)))
      _ = (C + ((k : ℝ) + 1) * (C * ((((k : ℝ) + 1) ^ (j + 1) - 1) / (k : ℝ)))) *
            (D + ((j + 1 : ℕ) : ℝ)) * Real.exp (-α * (k : ℝ)) := by ring
      _ = _ := by rw [hrec]; ring
  · have hsum := sum_treeBGRWLaw_maxBallDeg_ge_le hp0 hp1 μ hC hdeg r hn hk
    rw [← hmul, ← le_div_iff₀' (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hsum
    exact hsum.trans_eq (by field_simp)
private lemma pow_exp_neg_tendsto_zero {α : ℝ} (hα : 0 < α) (m : ℕ) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ m * Real.exp (-α * (k : ℝ))) atTop (𝓝 0) := by
  let β : ℝ := α / ((m : ℝ) + 1); have hβ : 0 < β := by positivity
  let C₀ : ℝ := Real.exp α / β ^ (m + 1)
  have hlim : Tendsto (fun k : ℕ ↦ C₀ * (((k + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := C₀)).mul
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp
        (tendsto_add_atTop_nat 1))
  refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) hlim
  let x : ℝ := (k : ℝ) + 1; have hx : 0 < x := by positivity
  have hpow : (β * x) ^ (m + 1) ≤ Real.exp (α * x) := by
    calc (β * x) ^ (m + 1) ≤ (Real.exp (β * x)) ^ (m + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (β * x)]) (m + 1)
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * (β * x)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (α * x) := by congr 1; dsimp only [β]; push_cast; field_simp
  rw [show ((k + 1 : ℕ) : ℝ) = x by push_cast; rfl,
    show Real.exp (-α * (k : ℝ)) = Real.exp α * (Real.exp (α * x))⁻¹ by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; dsimp only [x]; ring]
  calc x ^ m * (Real.exp α * (Real.exp (α * x))⁻¹)
      ≤ x ^ m * (Real.exp α * ((β * x) ^ (m + 1))⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (Real.exp_pos _).le)
          (by positivity)
    _ = C₀ * x⁻¹ := by dsimp only [C₀]; rw [mul_pow, pow_succ]; field_simp; ring
/-- **Lemma 7.1 (Ball-degree `limsup` tightness criterion)**: under the hypotheses of Lemma 7.1,
`lim_{k → ∞} limsup_{n → ∞} P_n({D_r ≥ k}) = 0` for every `r : ℕ`. -/
theorem tendsto_limsup_cesaroMeasure_maxBallDeg_ge
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : ProbabilityMeasure RootedTreeClass) {C α D : ℝ}
    (hC : 0 < C) (hα : 0 < α) (hD : 0 < D)
    (hdeg : ∀ n ≥ 1, ∀ k ≥ 1,
      ∑ t ∈ Finset.range (n + 1),
        (treeBGRWLaw (μ : Measure RootedTreeClass) p).real {ω | k ≤ rootDeg (ω t)} ≤
      C * ((n : ℝ) + D) * Real.exp (-α * (k : ℝ)))
    (r : ℕ) :
    Tendsto (fun k : ℕ ↦
      limsup (fun n : ℕ ↦
        (cesaroMeasure μ p n : Measure RootedTreeClass).real {x | k ≤ maxBallDeg r x}) atTop)
      atTop (𝓝 0) := by
  let R := max r 1; have hR : 1 ≤ R := le_max_right r 1; have hrR : r ≤ R := le_max_left r 1
  let B : ℕ → ℝ := fun k ↦
    C * (1 + D + (R : ℝ)) * (((k : ℝ) + 1) ^ (R + 1) * Real.exp (-α * (k : ℝ)))
  have hB_tend : Tendsto B atTop (𝓝 0) := by
    simpa [B] using (pow_exp_neg_tendsto_zero hα (R + 1)).const_mul (C * (1 + D + (R : ℝ)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
      le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ measureReal_nonneg)
        ⟨1, eventually_map.mpr (Eventually.of_forall fun _ ↦ measureReal_le_one)⟩)
    ((eventually_ge_atTop 1).mono fun k hk ↦
      limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ ↦ measureReal_nonneg)
        (Eventually.of_forall fun n ↦ ?_)) hB_tend
  have hmono : (cesaroMeasure μ p n : Measure RootedTreeClass).real {x | k ≤ maxBallDeg r x} ≤
      (cesaroMeasure μ p n : Measure RootedTreeClass).real {x | k ≤ maxBallDeg R x} :=
    measureReal_mono (fun x hx ↦ hx.trans (maxBallDeg_mono hrR x)) (measure_ne_top _ _)
  have hquant := cesaroMeasure_maxBallDeg_ge_le hp0 hp1 μ hC hdeg hR hk n
  have hrat : ((n : ℝ) + D + (R : ℝ)) / ((n : ℝ) + 1) ≤ 1 + D + (R : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ (D + (R : ℝ)) * (n : ℝ) := by positivity
    linarith
  have hpoly : ((((k : ℝ) + 1) ^ (R + 1) - 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) ^ (R + 1) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_le_iff₀ (by positivity)]
    have hpow1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (R + 1) := one_le_pow₀ (by linarith)
    nlinarith
  refine hmono.trans (hquant.trans ?_); dsimp only [B]
  calc C * (((n : ℝ) + D + (R : ℝ)) / ((n : ℝ) + 1)) *
        ((((k : ℝ) + 1) ^ (R + 1) - 1) / (k : ℝ)) * Real.exp (-α * (k : ℝ))
      = (C * (((n : ℝ) + D + (R : ℝ)) / ((n : ℝ) + 1))) *
          (((((k : ℝ) + 1) ^ (R + 1) - 1) / (k : ℝ)) * Real.exp (-α * (k : ℝ))) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hrat hC.le)
        (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le)
        (mul_nonneg (div_nonneg (sub_nonneg.mpr
          (one_le_pow₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)))
          (Nat.cast_nonneg k)) (Real.exp_pos _).le)
        (by have := hD; positivity)
/-- **Lemma 7.1 (Tightness of Cesàro measures, `\label{lem:tightness}`)**: under exponential
summed root-degree tails, `{cesaroMeasure μ p n}_{n ∈ ℕ}` is tight on `RootedTreeClass`. -/
theorem isTightMeasureSet_cesaroMeasure
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : ProbabilityMeasure RootedTreeClass) {C α D : ℝ}
    (hC : 0 < C) (hα : 0 < α) (hD : 0 < D)
    (hdeg : ∀ n ≥ 1, ∀ k ≥ 1,
      ∑ t ∈ Finset.range (n + 1),
        (treeBGRWLaw (μ : Measure RootedTreeClass) p).real {ω | k ≤ rootDeg (ω t)} ≤
      C * ((n : ℝ) + D) * Real.exp (-α * (k : ℝ))) :
    IsTightMeasureSet (Set.range (fun n : ℕ ↦ (cesaroMeasure μ p n : Measure RootedTreeClass))) :=
  isTightMeasureSet_of_maxBallDeg_limsup_zero (cesaroMeasure μ p)
    (tendsto_limsup_cesaroMeasure_maxBallDeg_ge hp0 hp1 μ hC hα hD hdeg)

end Tightness

end Papers.arxiv_1709_10506
