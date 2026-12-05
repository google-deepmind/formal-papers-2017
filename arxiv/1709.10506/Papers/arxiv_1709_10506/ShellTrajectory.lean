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

public import Papers.arxiv_1709_10506.SpeedMartingale

/-!
# One-Ended Shell Trajectory Criterion for the BGRW

Formalizes (under standard Lean axioms) the Section 7.2 deterministic trajectory criterion for
one-ended shells of the Bernoulli Growth Random Walk (BGRW):

1. **Zero-th shell**: `oneEndedShell 0 = {IsInfiniteTree}` (`mem_oneEndedShell_zero_iff`).
2. **Tip-path ancestors**: measurable extraction `tipPathAnc s ℓ k` of the unique vertex at
   distance `k ≤ ℓ` from `s.posNat` whenever `treeBall ℓ s.toTreeClass = pathTreeClass ℓ`,
   together with its adjacency and degree profile (`tipPathAnc_zero`, `tipPathAnc_mem_and_distNat`,
   `tipPathAnc_adj`, `degNat_tipPathAnc`).
3. **No-backtracking trajectory criterion**: `mem_oneEndedShell_of_path_no_backtrack`, proving
   `(ω n).toTreeClass ∈ oneEndedShell s` whenever a valid BGRW trajectory started from an
   infinite tree hits `[Q_ℓ, ℓ]` (`1 ≤ s < ℓ`) at time `m ≤ n` without hitting `v_{ℓ - s}` on
   `[m, n]`.

## Source correspondence
- `localweak.tex` (`arXiv:1709.10506`, §7.2, lines 136–154):
  `mem_oneEndedShell_zero_iff`, `tipPathAnc`, `mem_oneEndedShell_of_path_no_backtrack`.
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 4. One-Ended Shell Trajectory Criterion (`localweak.tex` §7.2) -/

section OneEndedShellCriterion

/-- The `0`-th one-ended shell `oneEndedShell 0` coincides with the set of infinite trees. -/
@[simp] theorem mem_oneEndedShell_zero_iff (x : RootedTreeClass) :
    x ∈ oneEndedShell 0 ↔ IsInfiniteTree x := by
  obtain ⟨y, hy⟩ := RootedCountableClass.exists_rep x.1.1
  rw [mem_oneEndedShell_iff_rep hy, isInfiniteTree_iff_rep hy]
  refine ⟨fun ⟨hinf, _⟩ ↦ hinf, fun hinf ↦ ⟨hinf, 0, le_rfl, y.root, by simp, fun _ p _ _ ↦ ?_⟩⟩
  exact p.start_mem_support

private lemma nonempty_pointedIso_of_treeBall_eq_pathTreeClass {ℓ : ℕ} {s : BGRWState}
    (hball : treeBall ℓ s.toTreeClass = pathTreeClass ℓ) :
    Nonempty (PointedIso (s.graph.closedBallGraph s.pos ℓ) (s.graph.closedBallRoot s.pos ℓ)
      (pathGraph (ℓ + 1)) (Fin.last ℓ)) := by
  have hmk_ball : RootedCountableClass.mk
      (RootedCountableGraph.ofCountable (s.graph.closedBallGraph s.pos ℓ)
        (isTree_closedBallGraph s.isTree s.pos ℓ).connected (s.graph.closedBallRoot s.pos ℓ)) =
      RootedCountableClass.mk
      (RootedCountableGraph.ofCountable (pathGraph (ℓ + 1))
        (isTree_pathGraph_add_one ℓ).connected (Fin.last ℓ)) := by
    have h1 := congrArg (fun z : RootedTreeClass ↦ z.1.1) hball
    rw [BGRWState.toTreeClass_def, treeBall_mkTreeClass, pathTreeClass_def] at h1
    exact (mkTreeClass_val (s.graph.closedBallGraph s.pos ℓ)
      (isTree_closedBallGraph s.isTree s.pos ℓ) (s.locallyFinite.induce _)
      (s.graph.closedBallRoot s.pos ℓ)).symm.trans
      (h1.trans (mkTreeClass_val (pathGraph (ℓ + 1)) (isTree_pathGraph_add_one ℓ)
        (IsLocallyFinite.of_finite _) (Fin.last ℓ)))
  obtain ⟨e₀⟩ := RootedCountableClass.mk_eq_iff.mp hmk_ball
  exact ⟨(RootedCountableGraph.ofCountablePointedIso (s.graph.closedBallGraph s.pos ℓ)
      (isTree_closedBallGraph s.isTree s.pos ℓ).connected
      (s.graph.closedBallRoot s.pos ℓ)).trans
    (e₀.trans (RootedCountableGraph.ofCountablePointedIso (pathGraph (ℓ + 1))
      (isTree_pathGraph_add_one ℓ).connected (Fin.last ℓ)).symm)⟩

private lemma dist_pathGraph_last (ℓ : ℕ) (i : Fin (ℓ + 1)) :
    (pathGraph (ℓ + 1)).dist (Fin.last ℓ) i = ℓ - i.1 := by
  have hlen : ∀ (a b : Fin (ℓ + 1)) (w : (pathGraph (ℓ + 1)).Walk a b),
      (a.1 : ℤ) - b.1 ≤ w.length := by
    intro a b w
    induction w with
    | nil => simp
    | @cons x y z hxy q ih =>
      rw [pathGraph_adj] at hxy
      rw [Walk.length_cons]
      omega
  have hex : ∀ k : ℕ, k ≤ ℓ →
      ∃ w : (pathGraph (ℓ + 1)).Walk (Fin.last ℓ) ⟨ℓ - k, by omega⟩, w.length = k := fun k ↦ by
    induction k with
    | zero =>
      intro _
      exact ⟨(Walk.nil).copy rfl (Fin.ext (by simp)), by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨w, hw⟩ := ih (by omega)
      have hadj : (pathGraph (ℓ + 1)).Adj ⟨ℓ - k, by omega⟩ ⟨ℓ - (k + 1), by omega⟩ := by
        rw [pathGraph_adj]; right; dsimp only; omega
      exact ⟨w.concat hadj, by rw [Walk.length_concat, hw]⟩
  obtain ⟨k, hkl, hik⟩ : ∃ k ≤ ℓ, i = ⟨ℓ - k, by omega⟩ :=
    ⟨ℓ - i.1, by omega, Fin.ext (by dsimp only; omega)⟩
  subst hik
  obtain ⟨w, hw⟩ := hex k hkl
  have hle : (pathGraph (ℓ + 1)).dist (Fin.last ℓ) ⟨ℓ - k, by omega⟩ ≤ k := by
    simpa [hw] using SimpleGraph.dist_le w
  obtain ⟨q, _, hq⟩ := (connected_pathGraph_add_one ℓ).exists_path_of_dist
    (Fin.last ℓ) ⟨ℓ - k, by omega⟩
  have hge := hlen _ _ q
  rw [hq] at hge
  dsimp only [Fin.val_last] at hge ⊢
  omega

private lemma pointedIso_distNat_eq {ℓ : ℕ} {s : BGRWState}
    (e : PointedIso (s.graph.closedBallGraph s.pos ℓ) (s.graph.closedBallRoot s.pos ℓ)
      (pathGraph (ℓ + 1)) (Fin.last ℓ)) (v : s.graph.closedBallSet s.pos ℓ) :
    s.distNat s.posNat v.1.1 = ℓ - (e v).1 := by
  have hd1 : (s.graph.closedBallGraph s.pos ℓ).dist (s.graph.closedBallRoot s.pos ℓ) v =
      (pathGraph (ℓ + 1)).dist (Fin.last ℓ) (e v) := by
    have hmap := (e.toIso.dist_eq (s.graph.closedBallRoot s.pos ℓ) v).symm
    rwa [PointedIso.coe_toIso, e.map_root] at hmap
  have hd2 : (s.graph.closedBallGraph s.pos ℓ).dist (s.graph.closedBallRoot s.pos ℓ) v =
      s.distNat s.posNat v.1.1 := by
    rw [BGRWState.posNat_def, s.distNat_coe s.pos v.1]
    exact Nat.cast_injective (R := ℕ∞) (by
      rw [((s.graph.connected_closedBallGraph s.pos ℓ) _ v).coe_dist_eq_edist,
        edist_closedBallGraph_root, (s.isTree.connected s.pos v.1).coe_dist_eq_edist])
  rw [← hd2, hd1, dist_pathGraph_last]

private lemma existsUnique_distNat_of_treeBall_eq_pathTreeClass {ℓ : ℕ} {s : BGRWState}
    (hball : treeBall ℓ s.toTreeClass = pathTreeClass ℓ) {k : ℕ} (hk : k ≤ ℓ) :
    ∃! u : ℕ, u ∈ s.verts ∧ s.distNat s.posNat u = k := by
  obtain ⟨e⟩ := nonempty_pointedIso_of_treeBall_eq_pathTreeClass hball
  let u₀_b : s.graph.closedBallSet s.pos ℓ := e.symm ⟨ℓ - k, by omega⟩
  refine ⟨u₀_b.1.1, ⟨u₀_b.1.2, ?_⟩, fun u ⟨hu, hdu⟩ ↦ ?_⟩
  · rw [pointedIso_distNat_eq e u₀_b]; dsimp only [u₀_b]; rw [e.apply_symm_apply]
    dsimp only; omega
  · have hu_b : (⟨u, hu⟩ : s.verts) ∈ s.graph.closedBallSet s.pos ℓ := by
      rw [mem_closedBallSet, ← (s.isTree.connected s.pos ⟨u, hu⟩).coe_dist_eq_edist, Nat.cast_le,
        ← s.distNat_coe s.pos ⟨u, hu⟩, ← BGRWState.posNat_def]
      exact hdu.le.trans hk
    have hdu_b := pointedIso_distNat_eq e ⟨⟨u, hu⟩, hu_b⟩
    have hdu' : s.distNat s.posNat u = k := hdu
    have he_val : (e ⟨⟨u, hu⟩, hu_b⟩).1 = ℓ - k := by
      have h1 := pointedIso_distNat_eq e ⟨⟨u, hu⟩, hu_b⟩
      change s.distNat s.posNat u = ℓ - (e ⟨⟨u, hu⟩, hu_b⟩).1 at h1
      have h2 := (e ⟨⟨u, hu⟩, hu_b⟩).2
      omega
    have he_eq : e ⟨⟨u, hu⟩, hu_b⟩ = ⟨ℓ - k, by omega⟩ := Fin.ext he_val
    exact congrArg (fun w : s.graph.closedBallSet s.pos ℓ ↦ w.1.1)
      ((e.symm_apply_apply ⟨⟨u, hu⟩, hu_b⟩).symm.trans (congrArg e.symm he_eq))

/-- Unique vertex along the induced length-`ℓ` tip path from `s.posNat` at distance `k ≤ ℓ` when
`treeBall ℓ s.toTreeClass = pathTreeClass ℓ`, defaulting to `s.posNat` outside that domain. -/
noncomputable def tipPathAnc (s : BGRWState) (_ℓ k : ℕ) : ℕ := by
  classical
  exact if h : ∃! u : ℕ, u ∈ s.verts ∧ s.distNat s.posNat u = k then h.choose else s.posNat

/-- `s ↦ tipPathAnc s ℓ k` is measurable for every `ℓ, k : ℕ`. -/
@[fun_prop] theorem measurable_tipPathAnc (ℓ k : ℕ) :
    Measurable (fun s : BGRWState ↦ tipPathAnc s ℓ k) := by
  classical
  let P (u : ℕ) (s : BGRWState) : Prop := u ∈ s.verts ∧ s.distNat s.posNat u = k
  have hmP : ∀ u : ℕ, MeasurableSet {s : BGRWState | P u s} := fun u ↦
    (measurableSet_mem_verts u).inter
      ((measurable_distNat_posNat u) (measurableSet_singleton k))
  have hm_ex : MeasurableSet {s : BGRWState | ∃! u : ℕ, P u s} := by
    have heq : {s : BGRWState | ∃! u : ℕ, P u s} =
        ⋃ u : ℕ, {s | P u s} ∩ ⋂ (v : ℕ) (_ : v ≠ u), {s | P v s}ᶜ := by
      ext s
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff]
      exact ⟨fun ⟨u, hu, huniq⟩ ↦ ⟨u, hu, fun v hv hPv ↦ hv (huniq v hPv)⟩,
        fun ⟨u, hu, huniq⟩ ↦ ⟨u, hu, fun v hv ↦ by_contra fun hne ↦ huniq v hne hv⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun u ↦ (hmP u).inter
      (MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun _ ↦ (hmP v).compl)
  refine measurable_to_countable' fun m ↦ ?_
  have hpre : (fun s : BGRWState ↦ tipPathAnc s ℓ k) ⁻¹' {m} =
      ({s | ∃! u : ℕ, P u s} ∩ {s | P m s}) ∪
      ({s | ∃! u : ℕ, P u s}ᶜ ∩ {s | s.posNat = m}) := by
    ext s
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
      mem_ofPred_eq]
    by_cases h : ∃! u : ℕ, P u s
    · have hval : tipPathAnc s ℓ k = h.choose := by dsimp [tipPathAnc]; exact dite_eq_left h
      rw [hval]
      simp only [h, true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun hm ↦ hm ▸ h.choose_spec.1, fun hm ↦ (h.choose_spec.2 m hm).symm⟩
    · have hval : tipPathAnc s ℓ k = s.posNat := by dsimp [tipPathAnc]; exact dite_eq_right h
      rw [hval]
      simp [h]
  rw [hpre]
  exact (hm_ex.inter (hmP m)).union
    (hm_ex.compl.inter (measurable_posNat (measurableSet_singleton m)))

private lemma tipPathAnc_spec {ℓ k : ℕ} {s : BGRWState}
    (hball : treeBall ℓ s.toTreeClass = pathTreeClass ℓ) (hk : k ≤ ℓ) :
    tipPathAnc s ℓ k ∈ s.verts ∧ s.distNat s.posNat (tipPathAnc s ℓ k) = k ∧
      ∀ u ∈ s.verts, s.distNat s.posNat u = k → u = tipPathAnc s ℓ k := by
  classical
  have hex := existsUnique_distNat_of_treeBall_eq_pathTreeClass hball hk
  have heq : tipPathAnc s ℓ k = hex.choose := by dsimp [tipPathAnc]; exact dite_eq_left hex
  rw [heq]
  exact ⟨hex.choose_spec.1.1, hex.choose_spec.1.2, fun u hu hd ↦ hex.choose_spec.2 u ⟨hu, hd⟩⟩

/-- When `treeBall ℓ s.toTreeClass = pathTreeClass ℓ`, `tipPathAnc s ℓ 0 = s.posNat`. -/
theorem tipPathAnc_zero {ℓ : ℕ} {s : BGRWState}
    (hball : treeBall ℓ s.toTreeClass = pathTreeClass ℓ) : tipPathAnc s ℓ 0 = s.posNat := by
  have hs := tipPathAnc_spec hball (Nat.zero_le ℓ)
  exact (hs.2.2 s.posNat s.posNat_mem_verts (s.distNat_self _)).symm

/-- When `treeBall ℓ s.toTreeClass = pathTreeClass ℓ` and `k ≤ ℓ`, `tipPathAnc s ℓ k ∈ s.verts`
and `s.distNat s.posNat (tipPathAnc s ℓ k) = k`. -/
theorem tipPathAnc_mem_and_distNat {ℓ k : ℕ} {s : BGRWState}
    (hball : treeBall ℓ s.toTreeClass = pathTreeClass ℓ) (hk : k ≤ ℓ) :
    tipPathAnc s ℓ k ∈ s.verts ∧ s.distNat s.posNat (tipPathAnc s ℓ k) = k :=
  ⟨(tipPathAnc_spec hball hk).1, (tipPathAnc_spec hball hk).2.1⟩

/-- Along the tip path `[Q_ℓ, ℓ]` (`1 ≤ ℓ`), `tipPathAnc s ℓ (k + 1)` is adjacent to
`tipPathAnc s ℓ k` for every `k < ℓ`. -/
theorem tipPathAnc_adj {ℓ k : ℕ} {s : BGRWState}
    (hball : treeBall ℓ s.toTreeClass = pathTreeClass ℓ) (hk : k < ℓ) :
    s.adjNat (tipPathAnc s ℓ k) (tipPathAnc s ℓ (k + 1)) := by
  have h1 := tipPathAnc_spec hball hk.le
  have h2 := tipPathAnc_spec hball hk
  obtain ⟨p, hp_p, hp_l⟩ := s.isTree.connected.exists_path_of_dist
    s.pos ⟨tipPathAnc s ℓ (k + 1), h2.1⟩
  have hp_len : p.length = k + 1 := by
    rw [hp_l, ← s.distNat_coe s.pos ⟨tipPathAnc s ℓ (k + 1), h2.1⟩, ← BGRWState.posNat_def]
    exact h2.2.1
  have hmem : p.getVert k ∈ p.support := p.getVert_mem_support k
  let q := p.takeUntil (p.getVert k) hmem
  have hqp : q.IsPath := hp_p.takeUntil hmem
  have hql : q.length = k :=
    (hp_p.getVert_injOn (by omega : k ≤ p.length) (p.length_takeUntil_le_length hmem)
      (p.getVert_length_takeUntil hmem).symm).symm
  obtain ⟨r, hr_p, hr_l⟩ := s.isTree.connected.exists_path_of_dist s.pos (p.getVert k)
  have hrq : r = q :=
    Subtype.mk.inj ((s.isTree.isAcyclic.subsingleton_path _ _).elim ⟨r, hr_p⟩ ⟨q, hqp⟩)
  have hdist_k : s.distNat s.posNat (p.getVert k).1 = k := by
    calc s.distNat s.posNat (p.getVert k).1
        = s.distNat s.pos.1 (p.getVert k).1 :=
          congrArg (fun x ↦ s.distNat x (p.getVert k).1) (BGRWState.posNat_def s)
      _ = s.graph.dist s.pos (p.getVert k) := s.distNat_coe s.pos (p.getVert k)
      _ = k := by rw [← hr_l, hrq, hql]
  have hpk : (p.getVert k).1 = tipPathAnc s ℓ k := h1.2.2 _ (p.getVert k).2 hdist_k
  have hadj := p.adj_getVert_succ (by omega : k < p.length)
  have hpk1 : p.getVert (k + 1) = ⟨tipPathAnc s ℓ (k + 1), h2.1⟩ := by
    have hidx : k + 1 = p.length := hp_len.symm
    exact congrArg p.getVert hidx |>.trans (Walk.getVert_length p)
  have hadj' : s.graph.Adj (p.getVert k) ⟨tipPathAnc s ℓ (k + 1), h2.1⟩ := by
    simpa only [hpk1] using hadj
  have hadj_nat : s.adjNat (p.getVert k).1 (tipPathAnc s ℓ (k + 1)) :=
    (s.adjNat_coe (p.getVert k) ⟨tipPathAnc s ℓ (k + 1), h2.1⟩).mpr hadj'
  exact hpk ▸ hadj_nat

/-- Along the tip path `[Q_ℓ, ℓ]` (`1 ≤ ℓ`), `s.degNat (tipPathAnc s ℓ 0) = 1` and
`s.degNat (tipPathAnc s ℓ k) = 2` for every `1 ≤ k < ℓ`. -/
theorem degNat_tipPathAnc {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {s : BGRWState}
    (hball : treeBall ℓ s.toTreeClass = pathTreeClass ℓ) :
    s.degNat (tipPathAnc s ℓ 0) = 1 ∧
      ∀ k : ℕ, 1 ≤ k → k < ℓ → s.degNat (tipPathAnc s ℓ k) = 2 := by
  obtain ⟨e⟩ := nonempty_pointedIso_of_treeBall_eq_pathTreeClass hball
  have hdeg_lt : ∀ {k : ℕ} (hk : k < ℓ), s.degNat (tipPathAnc s ℓ k) =
      ((pathGraph (ℓ + 1)).neighborFinset ⟨ℓ - k, by omega⟩).card := fun {k} hk ↦ by
    have hk_spec := tipPathAnc_spec hball hk.le
    let vk : s.verts := ⟨tipPathAnc s ℓ k, hk_spec.1⟩
    have hvk_b : vk ∈ s.graph.closedBallSet s.pos ℓ := by
      rw [mem_closedBallSet, ← (s.isTree.connected s.pos vk).coe_dist_eq_edist, Nat.cast_le,
        ← s.distNat_coe s.pos vk, ← BGRWState.posNat_def]
      exact hk_spec.2.1.le.trans hk.le
    let vkb : s.graph.closedBallSet s.pos ℓ := ⟨vk, hvk_b⟩
    have hevk : e vkb = ⟨ℓ - k, by omega⟩ := by
      apply Fin.ext
      have hdist := pointedIso_distNat_eq e vkb
      have hbd := (e vkb).2
      change s.distNat s.posNat (tipPathAnc s ℓ k) = ℓ - (e vkb).1 at hdist
      rw [hk_spec.2.1] at hdist
      dsimp only at hbd ⊢
      omega
    let φ : ∀ w ∈ s.neighborFinsetNat (tipPathAnc s ℓ k), Fin (ℓ + 1) := fun w hw ↦ by
      have hadj := s.mem_neighborFinsetNat.mp hw
      have hwv := s.adjNat_mem_right hadj
      have hdw : s.distNat s.posNat w ≤ ℓ := by
        have ht := s.distNat_triangle s.posNat_mem_verts hk_spec.1 hwv
        have h1 : s.distNat (tipPathAnc s ℓ k) w = 1 := s.distNat_eq_one_iff_adjNat.mpr hadj
        omega
      have hw_b : (⟨w, hwv⟩ : s.verts) ∈ s.graph.closedBallSet s.pos ℓ := by
        rw [mem_closedBallSet, ← (s.isTree.connected s.pos ⟨w, hwv⟩).coe_dist_eq_edist,
          Nat.cast_le, ← s.distNat_coe s.pos ⟨w, hwv⟩, ← BGRWState.posNat_def]
        exact hdw
      exact e ⟨⟨w, hwv⟩, hw_b⟩
    have hφ_m : ∀ w (hw : w ∈ s.neighborFinsetNat (tipPathAnc s ℓ k)),
        φ w hw ∈ (pathGraph (ℓ + 1)).neighborFinset ⟨ℓ - k, by omega⟩ := fun w hw ↦ by
      rw [mem_neighborFinset, ← hevk]
      dsimp only [φ]
      rw [e.map_adj_iff, closedBallGraph_adj, ← s.adjNat_coe]
      exact s.mem_neighborFinsetNat.mp hw
    have hφ_i : ∀ w₁ h₁ w₂ h₂, φ w₁ h₁ = φ w₂ h₂ → w₁ = w₂ := fun _ _ _ _ heq ↦
      congrArg (fun z : s.graph.closedBallSet s.pos ℓ ↦ z.1.1) (e.toIso.injective heq)
    have hφ_s : ∀ i ∈ (pathGraph (ℓ + 1)).neighborFinset ⟨ℓ - k, by omega⟩,
        ∃ w, ∃ hw : w ∈ s.neighborFinsetNat (tipPathAnc s ℓ k), φ w hw = i := fun i hi ↦ by
      rw [mem_neighborFinset, ← hevk] at hi
      have hadj_b : (s.graph.closedBallGraph s.pos ℓ).Adj vkb (e.symm i) := by
        rw [← e.map_adj_iff, e.apply_symm_apply]
        exact hi
      rw [closedBallGraph_adj, ← s.adjNat_coe] at hadj_b
      refine ⟨(e.symm i).1.1, s.mem_neighborFinsetNat.mpr hadj_b, ?_⟩
      dsimp only [φ]
      exact (congrArg (e ·) (Subtype.ext (Subtype.ext rfl))).trans (e.apply_symm_apply i)
    rw [BGRWState.degNat_def]
    exact Finset.card_bij φ hφ_m hφ_i hφ_s
  refine ⟨?_, fun k hk1 hk ↦ ?_⟩
  · rw [hdeg_lt hℓ]
    have hnb : (pathGraph (ℓ + 1)).neighborFinset ⟨ℓ - 0, by omega⟩ =
        {⟨ℓ - 1, by omega⟩} := by
      ext i
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hnb, Finset.card_singleton]
  · rw [hdeg_lt hk]
    have hnb : (pathGraph (ℓ + 1)).neighborFinset ⟨ℓ - k, by omega⟩ =
        {⟨ℓ - k - 1, by omega⟩, ⟨ℓ - k + 1, by omega⟩} := by
      ext i
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    rw [hnb, Finset.card_pair (Fin.ne_of_val_ne (by dsimp only; omega))]

/-- **Section 7.2 one-ended shell trajectory criterion (`localweak.tex:149-154`)**:
if `ω` starts at an infinite state (`¬ IsFiniteBGRW (ω 0)`), follows valid BGRW steps, hits
`[Q_ℓ, ℓ]` (`1 ≤ s < ℓ`) at time `m ≤ n`, and never visits `v_{ℓ - s} = tipPathAnc (ω m) ℓ (ℓ - s)`
during `[m, n]`, then `(ω n).toTreeClass ∈ oneEndedShell s`. -/
theorem mem_oneEndedShell_of_path_no_backtrack {ω : ℕ → BGRWState}
    (hvalid : ∀ t : ℕ, IsValidBGRWStep (ω t) (ω (t + 1)))
    (hinf0 : ¬ IsFiniteBGRW (ω 0))
    {s ℓ m n : ℕ} (hs1 : 1 ≤ s) (hsℓ : s < ℓ) (hmn : m ≤ n)
    (hball : treeBall ℓ (ω m).toTreeClass = pathTreeClass ℓ)
    (hnoback : ∀ t : ℕ, m ≤ t → t ≤ n → (ω t).posNat ≠ tipPathAnc (ω m) ℓ (ℓ - s)) :
    (ω n).toTreeClass ∈ oneEndedShell s := by
  classical
  have hm_verts_mono : ∀ {a b : ℕ}, a ≤ b → (ω a).verts ⊆ (ω b).verts := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact Subset.rfl
    | succ k _ ih => exact ih.trans (hvalid k).verts_subset
  have hm_dist_eq : ∀ {a b : ℕ}, a ≤ b → ∀ {u v : ℕ},
      u ∈ (ω a).verts → v ∈ (ω a).verts → (ω b).distNat u v = (ω a).distNat u v := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ _ ↦ rfl
    | succ k hak ih =>
      intro u v hu hv
      exact ((hvalid k).distNat_eq_of_mem (hm_verts_mono hak hu) (hm_verts_mono hak hv)).trans
        (ih hu hv)
  have hinf_n : (ω n).verts.Infinite := fun hfin ↦
    hinf0 (isFiniteBGRW_iff.mpr (hfin.subset (hm_verts_mono (Nat.zero_le n))))
  let v : ℕ → ℕ := fun k ↦ tipPathAnc (ω m) ℓ k
  let c : ℕ := v (ℓ - s)
  let wℓ : ℕ := v ℓ
  have hℓ : 1 ≤ ℓ := by omega
  have hv_m : ∀ k ≤ ℓ, v k ∈ (ω m).verts := fun k hk ↦ (tipPathAnc_mem_and_distNat hball hk).1
  have hv_dist_m : ∀ k ≤ ℓ, (ω m).distNat (ω m).posNat (v k) = k :=
    fun k hk ↦ (tipPathAnc_mem_and_distNat hball hk).2
  have hv_inj : ∀ {i j : ℕ}, i ≤ ℓ → j ≤ ℓ → v i = v j → i = j := fun hi hj heq ↦ by
    have h1 := hv_dist_m _ hi
    have h2 := hv_dist_m _ hj
    rw [heq] at h1
    omega
  have hc_m : c ∈ (ω m).verts := hv_m (ℓ - s) (by omega)
  have hw_m : wℓ ∈ (ω m).verts := hv_m ℓ le_rfl
  have hc_n : c ∈ (ω n).verts := hm_verts_mono hmn hc_m
  have hw_n : wℓ ∈ (ω n).verts := hm_verts_mono hmn hw_m
  have hdeg_m := degNat_tipPathAnc hℓ hball
  have hchain_adj : ∀ k < ℓ, (ω m).adjNat (v k) (v (k + 1)) := fun k hk ↦ tipPathAnc_adj hball hk
  have hnb_zero : (ω m).neighborFinsetNat (v 0) = {v 1} := by
    have hcard : ((ω m).neighborFinsetNat (v 0)).card = 1 := by
      simpa [BGRWState.degNat_def, v] using hdeg_m.1
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have hmem1 : v 1 ∈ (ω m).neighborFinsetNat (v 0) :=
      (ω m).mem_neighborFinsetNat.mpr (hchain_adj 0 hℓ)
    rw [hz] at hmem1 ⊢
    rw [Finset.mem_singleton.mp hmem1]
  have hnb_mid : ∀ {k : ℕ}, 1 ≤ k → k < ℓ →
      (ω m).neighborFinsetNat (v k) = {v (k - 1), v (k + 1)} := fun {k} hk1 hkℓ ↦ by
    have hcard : ((ω m).neighborFinsetNat (v k)).card = 2 := by
      simpa [BGRWState.degNat_def, v] using hdeg_m.2 k hk1 hkℓ
    have hsub : {v (k - 1), v (k + 1)} ⊆ (ω m).neighborFinsetNat (v k) := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [(ω m).mem_neighborFinsetNat]
      rcases hz with rfl | rfl
      · have h := BGRWState.adjNat_symm (hchain_adj (k - 1) (by omega))
        rwa [Nat.sub_add_cancel hk1] at h
      · exact hchain_adj k hkℓ
    have hne : v (k - 1) ≠ v (k + 1) := fun h ↦ by
      have := hv_inj (by omega) (by omega) h
      omega
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])).symm
  let A_init : Finset ℕ := (Finset.range (ℓ - s)).image v
  let A : ℕ → Finset ℕ := fun t ↦
    A_init ∪ (Finset.Ico m t).image (fun j ↦
      if (ω j).freshVertex ∈ (ω (j + 1)).verts then (ω j).freshVertex else v 0)
  have hv0_A_init : v 0 ∈ A_init :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hA_inv : ∀ t : ℕ, m ≤ t → t ≤ n →
      (ω t).posNat ∈ A t ∧
      (∀ u ∈ A t, u ∈ (ω t).verts) ∧
      (∀ u ∈ (ω m).verts, u ∈ A t ↔ ∃ k < ℓ - s, u = v k) ∧
      (∀ u ∈ A t, ∀ z : ℕ, (ω t).adjNat u z → z ∈ A t ∨ z = c) := by
    intro t hmt htn
    induction t, hmt using Nat.le_induction with
    | base =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h0 : v 0 = (ω m).posNat := tipPathAnc_zero hball
        rw [← h0]; exact Finset.mem_union_left _ hv0_A_init
      · intro u hu
        simp only [A, Finset.Ico_self, Finset.image_empty, Finset.union_empty, A_init,
          Finset.mem_image, Finset.mem_range] at hu
        rcases hu with ⟨k, hk, rfl⟩
        exact hv_m k (by omega)
      · intro u _
        simp only [A, Finset.Ico_self, Finset.image_empty, Finset.union_empty, A_init,
          Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨k, hk, heq⟩ ↦ ⟨k, hk, heq.symm⟩, fun ⟨k, hk, heq⟩ ↦ ⟨k, hk, heq.symm⟩⟩
      · intro u hu z huz
        simp only [A, Finset.Ico_self, Finset.image_empty, Finset.union_empty, A_init,
          Finset.mem_image, Finset.mem_range] at hu
        rcases hu with ⟨k, hk, rfl⟩
        have hz_nb : z ∈ (ω m).neighborFinsetNat (v k) := (ω m).mem_neighborFinsetNat.mpr huz
        rcases Nat.eq_zero_or_pos k with rfl | hk1
        · rw [hnb_zero, Finset.mem_singleton] at hz_nb
          subst hz_nb
          rcases lt_or_eq_of_le (show 1 ≤ ℓ - s by omega) with hlt | heq
          · exact Or.inl (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr hlt, rfl⟩))
          · exact Or.inr (by simp [c, ← heq])
        · rw [hnb_mid hk1 (by omega), Finset.mem_insert, Finset.mem_singleton] at hz_nb
          rcases hz_nb with rfl | rfl
          · exact Or.inl (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩))
          · rcases lt_or_eq_of_le (show k + 1 ≤ ℓ - s by omega) with hlt | heq
            · exact Or.inl (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hlt, rfl⟩))
            · exact Or.inr (by simp [c, heq])
    | succ t hmt ih =>
      obtain ⟨ih_pos, ih_sub, ih_old, ih_nb⟩ := ih (by omega)
      have hA_sub : A t ⊆ A (t + 1) := by
        intro u hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact Finset.mem_union_left _ h1
        · rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr
              ⟨(Finset.mem_Ico.mp hj).1, lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (Nat.le_succ t)⟩,
              rfl⟩)
      have hne_c : (ω (t + 1)).posNat ≠ c := hnoback (t + 1) (by omega) htn
      have hpos_succ : (ω (t + 1)).posNat ∈ A (t + 1) := by
        rcases (hvalid t).posNat_eq_or_adjNat with heq | ⟨_, hadj⟩ | hfresh
        · rw [heq]; exact hA_sub ih_pos
        · rcases ih_nb (ω t).posNat ih_pos (ω (t + 1)).posNat hadj with ha | hc_eq
          · exact hA_sub ha
          · exact (hne_c hc_eq).elim
        · have hmem_f : (ω t).freshVertex ∈ (ω (t + 1)).verts := by
            rw [← hfresh]; exact (ω (t + 1)).posNat_mem_verts
          rw [hfresh]
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ?_, ?_⟩)
          · exact Finset.mem_Ico.mpr ⟨hmt, lt_add_one t⟩
          · simp [hmem_f]
      have hsub_succ : ∀ u ∈ A (t + 1), u ∈ (ω (t + 1)).verts := fun u hu ↦ by
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact hm_verts_mono (by omega) (ih_sub u (Finset.mem_union_left _ h1))
        · rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
          have hj_le : j + 1 ≤ t + 1 := (Finset.mem_Ico.mp hj).2
          split_ifs with hf
          · exact hm_verts_mono hj_le hf
          · exact hm_verts_mono (by omega) (hv_m 0 (Nat.zero_le ℓ))
      have hold_succ : ∀ u ∈ (ω m).verts, u ∈ A (t + 1) ↔ ∃ k < ℓ - s, u = v k := by
        intro u hum
        refine ⟨fun hu ↦ ?_, fun h ↦ hA_sub ((ih_old u hum).mpr h)⟩
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact (ih_old u hum).mp (Finset.mem_union_left _ h1)
        · rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
          have hmj : m ≤ j := (Finset.mem_Ico.mp hj).1
          by_cases hf : (ω j).freshVertex ∈ (ω (j + 1)).verts
          · rw [ite_eq_left hf] at hum
            exact ((ω j).freshVertex_not_mem_verts (hm_verts_mono hmj hum)).elim
          · rw [ite_eq_right hf]
            exact ⟨0, by omega, rfl⟩
      have hmem_succ_old : ∀ u ∈ A (t + 1),
          ((ω t).freshVertex ∉ (ω (t + 1)).verts) → u ∈ A t := fun u hu' hno ↦ by
        rcases Finset.mem_union.mp hu' with h1 | h2
        · exact Finset.mem_union_left _ h1
        · rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
          have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
          rcases lt_or_eq_of_le hj_le with hj_lt | rfl
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨j, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, hj_lt⟩, rfl⟩)
          · rw [ite_eq_right hno]
            exact Finset.mem_union_left _ hv0_A_init
      have hnb_succ : ∀ u ∈ A (t + 1), ∀ z : ℕ, (ω (t + 1)).adjNat u z →
          z ∈ A (t + 1) ∨ z = c := by
        intro u hu z huz
        rcases (isValidBGRWStep_iff _ _).mp (hvalid t) with
            ⟨_, _, hEq⟩ | ⟨_, hEq⟩ | ⟨_, _, hEq⟩
        · have hno : (ω t).freshVertex ∉ (ω (t + 1)).verts := by
            rw [hEq, BGRWState.verts_jumpTo]; exact (ω t).freshVertex_not_mem_verts
          have hu_At : u ∈ A t := hmem_succ_old u hu hno
          have huz' : (ω t).adjNat u z := by rwa [hEq, BGRWState.adjNat_jumpTo] at huz
          exact (ih_nb u hu_At z huz').imp (fun h ↦ hA_sub h) id
        · have hno : (ω t).freshVertex ∉ (ω (t + 1)).verts := by
            rw [hEq]; exact (ω t).freshVertex_not_mem_verts
          have hu_At : u ∈ A t := hmem_succ_old u hu hno
          have huz' : (ω t).adjNat u z := by rwa [hEq] at huz
          exact (ih_nb u hu_At z huz').imp (fun h ↦ hA_sub h) id
        · have hf_mem : (ω t).freshVertex ∈ (ω (t + 1)).verts := by
            rw [hEq, BGRWState.verts_jumpTo, BGRWState.verts_addLeafAtPos]
            exact mem_insert _ _
          have hf_in : (ω t).freshVertex ∈ A (t + 1) := by
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ?_, ?_⟩)
            · exact Finset.mem_Ico.mpr ⟨hmt, lt_add_one t⟩
            · simp [hf_mem]
          have huz' : (ω t).adjNat u z ∨ (u = (ω t).freshVertex ∧ z = (ω t).posNat) ∨
              (u = (ω t).posNat ∧ z = (ω t).freshVertex) := by
            rwa [hEq, (ω t).addLeafAtPos.adjNat_jumpTo, (ω t).adjNat_addLeafAtPos] at huz
          rcases huz' with hadj | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hu_At : u ∈ A t := by
              rcases Finset.mem_union.mp hu with h1 | h2
              · exact Finset.mem_union_left _ h1
              · rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
                have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
                rcases lt_or_eq_of_le hj_le with hj_lt | hjt
                · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                    ⟨j, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, hj_lt⟩, rfl⟩)
                · subst hjt
                  have hadj' : (ω j).adjNat (ω j).freshVertex z := by
                    simpa [ite_eq_left hf_mem] using hadj
                  exact ((ω j).freshVertex_not_mem_verts ((ω j).adjNat_mem_left hadj')).elim
            exact (ih_nb u hu_At z hadj).imp (fun h ↦ hA_sub h) id
          · exact Or.inl (hA_sub ih_pos)
          · exact Or.inl hf_in
      exact ⟨hpos_succ, hsub_succ, hold_succ, hnb_succ⟩
  have hA_n := hA_inv n hmn le_rfl
  have htail_nb : ∀ k : ℕ, ℓ - s ≤ k → k < ℓ →
      ∀ z : ℕ, (ω n).adjNat (v k) z → z = v (k - 1) ∨ z = v (k + 1) := by
    intro k hk_lo hk_hi z hkz
    have hvk_not_A : ∀ t : ℕ, m ≤ t → t < n → (ω t).posNat ≠ v k := fun t hmt htn heq ↦ by
      have hposA := (hA_inv t hmt (by omega)).1
      rw [heq] at hposA
      rcases ((hA_inv t hmt (by omega)).2.2.1 (v k) (hv_m k hk_hi.le)).mp hposA with
        ⟨j, hj, heqj⟩
      have := hv_inj hk_hi.le (by omega) heqj
      omega
    have hunch : ∀ t : ℕ, m ≤ t → t ≤ n → (ω t).adjNat (v k) z → (ω m).adjNat (v k) z := by
      intro t hmt htn
      induction t, hmt using Nat.le_induction with
      | base => exact fun h ↦ h
      | succ t hmt ih =>
        intro htz
        rcases (isValidBGRWStep_iff _ _).mp (hvalid t) with
            ⟨_, _, hEq⟩ | ⟨_, hEq⟩ | ⟨_, _, hEq⟩
        · exact ih (by omega) (by rwa [hEq, BGRWState.adjNat_jumpTo] at htz)
        · exact ih (by omega) (hEq ▸ htz)
        · have htz' : (ω t).adjNat (v k) z ∨ (v k = (ω t).freshVertex ∧ z = (ω t).posNat) ∨
              (v k = (ω t).posNat ∧ z = (ω t).freshVertex) := by
            rwa [hEq, (ω t).addLeafAtPos.adjNat_jumpTo, (ω t).adjNat_addLeafAtPos] at htz
          rcases htz' with ha | ⟨hvf, _⟩ | ⟨hvp, _⟩
          · exact ih (by omega) ha
          · exact ((ω t).freshVertex_not_mem_verts
              (hvf ▸ hm_verts_mono hmt (hv_m k hk_hi.le))).elim
          · exact (hvk_not_A t hmt (by omega) hvp.symm).elim
    have hzm : z ∈ (ω m).neighborFinsetNat (v k) :=
      (ω m).mem_neighborFinsetNat.mpr (hunch n hmn le_rfl hkz)
    rw [hnb_mid (by omega : 1 ≤ k) hk_hi, Finset.mem_insert, Finset.mem_singleton] at hzm
    exact hzm
  let B : Finset ℕ := A n ∪ (Finset.Ico (ℓ - s) ℓ).image v
  have hpos_B : (ω n).posNat ∈ B := Finset.mem_union_left _ hA_n.1
  have hw_not_A : wℓ ∉ A n := fun hwA ↦ by
    rcases (hA_n.2.2.1 wℓ hw_m).mp hwA with ⟨k, hk, heq⟩
    have := hv_inj le_rfl (by omega) heq
    omega
  have hc_not_A : c ∉ A n := fun hcA ↦ by
    rcases (hA_n.2.2.1 c hc_m).mp hcA with ⟨k, hk, heq⟩
    have := hv_inj (by omega) (by omega) heq
    omega
  have hw_not_B : wℓ ∉ B := fun hwB ↦ by
    rcases Finset.mem_union.mp hwB with hwA | hwI
    · exact hw_not_A hwA
    · rcases Finset.mem_image.mp hwI with ⟨k, hk, heq⟩
      have hI := Finset.mem_Ico.mp hk
      have := hv_inj hI.2.le le_rfl heq
      omega
  have hc_B : c ∈ B := Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨ℓ - s, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩)
  have hB_nb : ∀ u ∈ B, ∀ z : ℕ, (ω n).adjNat u z → z ∈ B ∨ z = wℓ := fun u hu z huz ↦ by
    rcases Finset.mem_union.mp hu with huA | huI
    · rcases hA_n.2.2.2 u huA z huz with hzA | rfl
      · exact Or.inl (Finset.mem_union_left _ hzA)
      · exact Or.inl hc_B
    · rcases Finset.mem_image.mp huI with ⟨k, hk, rfl⟩
      have hI := Finset.mem_Ico.mp hk
      rcases htail_nb k hI.1 hI.2 z huz with rfl | rfl
      · rcases eq_or_lt_of_le hI.1 with hk_eq | hk_gt
        · refine Or.inl (Finset.mem_union_left _ ((hA_n.2.2.1 (v (k - 1))
            (hv_m _ (by omega))).mpr ⟨k - 1, by omega, rfl⟩))
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩))
      · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hI.2) with hk1 | hk1
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, hk1⟩, rfl⟩))
        · exact Or.inr (by simp [wℓ, ← hk1])
  have hex_exit : ∀ (S : Finset ℕ) {a x : (ω n).verts} (r : (ω n).graph.Walk a x),
      a.1 ∈ S → x.1 ∉ S → ∃ (y u : (ω n).verts), y.1 ∈ S ∧ u.1 ∉ S ∧
        (ω n).graph.Adj y u ∧ u ∈ r.support := by
    intro S a x r
    induction r with
    | nil => intro ha hx; exact (hx ha).elim
    | @cons a b x hab r' ih =>
      intro ha hx
      by_cases hb : b.1 ∈ S
      · obtain ⟨y, u, hy, hu, hyu, hur⟩ := ih hb hx
        exact ⟨y, u, hy, hu, hyu, Walk.support_subset_support_cons r' hab hur⟩
      · exact ⟨a, b, ha, hb, hab, Walk.support_subset_support_cons r' hab r'.start_mem_support⟩
  let u_c : (ω n).verts := ⟨c, hc_n⟩
  let u_w : (ω n).verts := ⟨wℓ, hw_n⟩
  have hcw_n : (ω n).distNat c wℓ = s := by
    rw [hm_dist_eq hmn hc_m hw_m]
    obtain ⟨p, hp_p, hp_l⟩ := (ω m).isTree.connected.exists_path_of_dist (ω m).pos ⟨wℓ, hw_m⟩
    have hp_len : p.length = ℓ := by
      rw [hp_l, ← (ω m).distNat_coe (ω m).pos ⟨wℓ, hw_m⟩, ← BGRWState.posNat_def]
      exact hv_dist_m ℓ le_rfl
    have hsub_ℓs : p.getVert (ℓ - s) ∈ p.support := p.getVert_mem_support (ℓ - s)
    let p_pre := p.takeUntil (p.getVert (ℓ - s)) hsub_ℓs
    have hpre_l : p_pre.length = ℓ - s :=
      (hp_p.getVert_injOn (by omega : ℓ - s ≤ p.length) (p.length_takeUntil_le_length hsub_ℓs)
        (p.getVert_length_takeUntil hsub_ℓs).symm).symm
    have hpre_dist : (ω m).distNat (ω m).posNat (p.getVert (ℓ - s)).1 = ℓ - s := by
      obtain ⟨r, hr_p, hr_l⟩ := (ω m).isTree.connected.exists_path_of_dist
        (ω m).pos (p.getVert (ℓ - s))
      have hr_eq : r = p_pre := Subtype.mk.inj
        (((ω m).isTree.isAcyclic.subsingleton_path _ _).elim
          ⟨r, hr_p⟩ ⟨p_pre, hp_p.takeUntil hsub_ℓs⟩)
      rw [BGRWState.posNat_def, (ω m).distNat_coe, ← hr_l, hr_eq, hpre_l]
    have hget_c : (p.getVert (ℓ - s)).1 = c :=
      (tipPathAnc_spec hball (by omega : ℓ - s ≤ ℓ)).2.2 _ (p.getVert (ℓ - s)).2 hpre_dist
    have hget_c_sub : p.getVert (ℓ - s) = ⟨c, hc_m⟩ := Subtype.ext hget_c
    let q_suf := (p.dropUntil (p.getVert (ℓ - s)) hsub_ℓs).copy hget_c_sub rfl
    have hq_p : q_suf.IsPath := (Walk.isPath_copy _ hget_c_sub rfl).mpr
      (hp_p.dropUntil hsub_ℓs)
    obtain ⟨r2, hr2_p, hr2_l⟩ := (ω m).isTree.connected.exists_path_of_dist ⟨c, hc_m⟩ ⟨wℓ, hw_m⟩
    have hr2_eq : r2 = q_suf := Subtype.mk.inj
      (((ω m).isTree.isAcyclic.subsingleton_path _ _).elim ⟨r2, hr2_p⟩ ⟨q_suf, hq_p⟩)
    have hlen_suf : p_pre.length + q_suf.length = p.length := by
      dsimp only [q_suf, p_pre]
      rw [Walk.length_copy, ← Walk.length_append, Walk.take_spec p hsub_ℓs]
    rw [(ω m).distNat_of_mem hc_m hw_m]
    change (ω m).graph.dist ⟨c, hc_m⟩ ⟨wℓ, hw_m⟩ = s
    rw [← hr2_l, hr2_eq]
    omega
  obtain ⟨Pw, hPw_p, hPw_l⟩ := (ω n).isTree.connected.exists_path_of_dist (ω n).pos u_w
  have hPw_c : u_c ∈ Pw.support := by
    obtain ⟨y, u, hyA, huA, hyu, hu_supp⟩ := hex_exit (A n) Pw
      (by simpa [BGRWState.posNat_def] using hA_n.1) hw_not_A
    rcases hA_n.2.2.2 y.1 hyA u.1 (((ω n).adjNat_coe y u).mpr hyu) with hmemA | huc
    · exact (huA hmemA).elim
    · exact (Subtype.ext huc : u = u_c) ▸ hu_supp
  have hs_le_Pw : s ≤ Pw.length := by
    let Pw1 := Pw.takeUntil u_c hPw_c
    let Pw2 := Pw.dropUntil u_c hPw_c
    have hlen_split : Pw1.length + Pw2.length = Pw.length := by
      dsimp only [Pw1, Pw2]
      rw [← Walk.length_append, Walk.take_spec Pw hPw_c]
    have hPw1_pos : 1 ≤ Pw1.length := by
      by_contra h0
      have hl0 : Pw1.length = 0 := by omega
      have heq := Walk.eq_of_length_eq_zero hl0
      have heqv := congrArg Subtype.val heq
      rw [← BGRWState.posNat_def] at heqv
      change (ω n).posNat = c at heqv
      exact hc_not_A (heqv ▸ hA_n.1)
    have hPw2_len : s ≤ Pw2.length := by
      have hd := SimpleGraph.dist_le Pw2
      rw [← (ω n).distNat_coe u_c u_w, hcw_n] at hd
      exact hd
    omega
  let u_s : (ω n).verts := Pw.getVert s
  have hu_s_dist : (ω n).graph.dist (ω n).pos u_s = s := by
    let Ppre := Pw.takeUntil u_s (Pw.getVert_mem_support s)
    have hpre_p : Ppre.IsPath := hPw_p.takeUntil (Pw.getVert_mem_support s)
    have hpre_l : Ppre.length = s :=
      (hPw_p.getVert_injOn hs_le_Pw (Pw.length_takeUntil_le_length (Pw.getVert_mem_support s))
        (Pw.getVert_length_takeUntil (Pw.getVert_mem_support s)).symm).symm
    obtain ⟨r, hr_p, hr_l⟩ := (ω n).isTree.connected.exists_path_of_dist (ω n).pos u_s
    have hr_eq : r = Ppre := Subtype.mk.inj
      (((ω n).isTree.isAcyclic.subsingleton_path _ _).elim ⟨r, hr_p⟩ ⟨Ppre, hpre_p⟩)
    rw [← hr_l, hr_eq, hpre_l]
  let g := RootedCountableGraph.ofCountable (ω n).graph (ω n).isTree.connected (ω n).pos
  let e := RootedCountableGraph.ofCountablePointedIso (ω n).graph (ω n).isTree.connected (ω n).pos
  have hmk : RootedCountableClass.mk g = (ω n).toTreeClass.1.1 := by
    rw [BGRWState.toTreeClass_def, mkTreeClass_val]
  rw [mem_oneEndedShell_iff_rep hmk]
  have hg_inf : g.verts.Infinite := by
    intro hfin
    let _ := hfin.to_subtype
    let _ := Finite.of_equiv _ e.symm.toIso.toEquiv
    exact hinf_n (Set.toFinite _)
  refine ⟨hg_inf, max B.card s, le_max_right _ _, e u_s, ?_, fun z p hp_p hp_len ↦ ?_⟩
  · have he_d := (e.toIso.dist_eq (ω n).pos u_s).symm
    rw [PointedIso.coe_toIso, e.map_root] at he_d
    exact he_d.symm.trans hu_s_dist
  · let q : (ω n).graph.Walk (ω n).pos (e.symm z) :=
      (p.map e.symm.toIso.toHom).copy e.symm.map_root rfl
    have hq_supp : q.support = p.support.map e.symm := by simp [q]
    have hq_p : q.IsPath :=
      Walk.IsPath.mk' (hq_supp ▸ hp_p.support_nodup.map e.symm.toIso.injective)
    have hq_len : B.card ≤ q.length := by
      dsimp only [q]; rw [Walk.length_copy, Walk.length_map]
      exact (le_max_left B.card s).trans hp_len
    have hex_out : ∃ v' ∈ q.support, v'.1 ∉ B := by
      by_contra hall
      push Not at hall
      have hcard_le : (q.support.map Subtype.val).toFinset.card ≤ B.card :=
        Finset.card_le_card fun x hx ↦ by
          rcases List.mem_toFinset.mp hx |> List.mem_map.mp with ⟨v', hv', rfl⟩
          exact hall v' hv'
      have hnodup : (q.support.map Subtype.val).Nodup :=
        hq_p.support_nodup.map Subtype.val_injective
      rw [List.toFinset_card_of_nodup hnodup, List.length_map, Walk.length_support] at hcard_le
      omega
    obtain ⟨v', hv'_s, hv'_notB⟩ := hex_out
    let q_out := q.takeUntil v' hv'_s
    have hqw : u_w ∈ q.support := by
      obtain ⟨y, u, hyB, huB, hyu, hu_s⟩ := hex_exit B q_out
        (by simpa [BGRWState.posNat_def] using hpos_B) hv'_notB
      rcases hB_nb y.1 hyB u.1 (((ω n).adjNat_coe y u).mpr hyu) with hmemB | huw
      · exact (huB hmemB).elim
      · exact q.support_takeUntil_subset_support hv'_s ((Subtype.ext huw : u = u_w) ▸ hu_s)
    have htake : q.takeUntil u_w hqw = Pw := Subtype.mk.inj
      (((ω n).isTree.isAcyclic.subsingleton_path (ω n).pos u_w).elim
        ⟨q.takeUntil u_w hqw, hq_p.takeUntil hqw⟩ ⟨Pw, hPw_p⟩)
    have hus_q : u_s ∈ q.support :=
      q.support_takeUntil_subset_support hqw (htake ▸ Pw.getVert_mem_support s)
    obtain ⟨v'', hv''_p, hv''_eq⟩ := List.mem_map.mp (hq_supp ▸ hus_q)
    exact (show e u_s = v'' by rw [← hv''_eq, e.apply_symm_apply]) ▸ hv''_p

end OneEndedShellCriterion

end Papers.arxiv_1709_10506
