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

public import Papers.arxiv_1709_10506.RootedTreeDynamics

import Papers.arxiv_1709_10506.Model
import Papers.arxiv_1709_10506.TreeProjection
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Quantitative Escapability Criterion for BGRW on Rooted Trees

Formalizes (under standard Lean axioms) the quantitative escapability criterion for the quotient
Bernoulli Growth Random Walk (BGRW) on `RootedTreeClass` (`𝒯_*`), establishing universal
degree-threshold bounds on truncated path-hitting expectations `𝔼_{μ, p}[τ_ℓ ∧ n]`, automatic
parameter inequalities, `p`-escapability, and high-probability intermediate-state escapability
under exponential summed root-degree tails.

## Main declarations

- `etaDeg`, `isStoppingTime_etaDeg`, `measurableSet_etaDeg_le`: high-degree hitting stopping time
  `η_Δ = inf {m ≥ 0 : Δ ≤ rootDeg (ω m)}`.
- `tauPathMin`, `coe_tauPathMin`, `le_tauPathMin_iff`, `measurable_tauPathMin`: truncated path
  hitting time `τ_ℓ ∧ n`.
- `treeBGRWLaw_dirac_real_treeBall_eq_pathTreeClass_ge`,
  `treeBGRWLaw_dirac_real_tauPath_le_ge`: `ℓ`-step path-creation probability lower bound
  `p ^ ℓ / (2 ^ (ℓ - 1) * Δ)` from any rooted tree of root degree `< Δ`.
- `integral_tauPathMin_le_of_threshold`: universal per-measure `Δ`-threshold bound
  `𝔼_{μ, p}[τ_ℓ ∧ n] ≤ (ℓ 2^{ℓ-1} / p^ℓ) Δ + n ℙ_{μ, p}(η_Δ ≤ n)`.
- `le_log_of_sum_rootDeg_le`: automatic parameter bound `α ≤ log C` under exponential summed
  root-degree tails.
- `integral_tauPathMin_le`, `isPEscapable_of_sum_rootDeg_le`,
  `treeBGRWLaw_real_forall_integral_tauPathMin_le_ge`,
  `treeBGRWLaw_real_forall_one_le_integral_tauPathMin_le_ge`: quantitative truncated escapability
  expectations, `p`-escapability, and `1 - 1 / n ^ 16` intermediate-state escapability bounds.

## Source correspondence

- `finiteinfinite.tex` (`arXiv:1709.10506`, §6.4, lines 152–233):
  Lemma 6.3 (`\label{lem:quantitative}`), equations `\label{eq:condicaolegal1}` (6.4),
  `\label{eq:estimateescapemu}` (6.5), `\label{eq:estimateescapefinite}` (6.6), and
  `\label{eq:expttilde}`.
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. High-Degree Hitting Time and Truncated Path Hitting Time -/

private lemma measurable_rootDeg' : Measurable rootDeg :=
  measurable_to_countable' fun m ↦ by
    rw [show rootDeg ⁻¹' {m} = {x : RootedTreeClass | (rootDeg x : ℝ) = (m : ℝ)} by
      ext; simp [Nat.cast_inj]]
    exact (isClosed_eq isRLocal_rootDeg.continuous continuous_const).measurableSet
/-- High-degree hitting time `η_Δ(ω) = inf {m ≥ 0 : Δ ≤ rootDeg (ω m)}`. -/
noncomputable def etaDeg (Δ : ℕ) (ω : ℕ → RootedTreeClass) : WithTop ℕ :=
  ⨅ m ∈ {m : ℕ | Δ ≤ rootDeg (ω m)}, (m : WithTop ℕ)
/-- Definitional expansion of `etaDeg`. -/
theorem etaDeg_def (Δ : ℕ) (ω : ℕ → RootedTreeClass) :
    etaDeg Δ ω = ⨅ m ∈ {m : ℕ | Δ ≤ rootDeg (ω m)}, (m : WithTop ℕ) := by rfl
/-- `etaDeg Δ ω < ⊤` iff the trajectory visits a state of root degree at least `Δ`. -/
@[simp, grind =] theorem etaDeg_lt_top_iff {Δ : ℕ} {ω : ℕ → RootedTreeClass} :
    etaDeg Δ ω < ⊤ ↔ ∃ m : ℕ, Δ ≤ rootDeg (ω m) := by
  simp only [etaDeg, iInf_lt_iff, mem_ofPred_eq, exists_prop, WithTop.natCast_lt_top, and_true]
/-- `etaDeg Δ ω ≤ n` iff `Δ ≤ rootDeg (ω m)` for some `m ≤ n`. -/
@[simp, grind =] theorem etaDeg_le_iff {Δ n : ℕ} {ω : ℕ → RootedTreeClass} :
    etaDeg Δ ω ≤ (n : WithTop ℕ) ↔ ∃ m ≤ n, Δ ≤ rootDeg (ω m) := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hmn, hm⟩ ↦ (iInf₂_le m hm).trans (Nat.cast_le.mpr hmn)⟩
  have hlt : etaDeg Δ ω < ((n + 1 : ℕ) : WithTop ℕ) :=
    lt_of_le_of_lt h (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  simp only [etaDeg, iInf_lt_iff, mem_ofPred_eq, exists_prop, Nat.cast_lt] at hlt
  obtain ⟨m, hm, hmn⟩ := hlt; exact ⟨m, Nat.lt_succ_iff.mp hmn, hm⟩
/-- `n < etaDeg Δ ω` iff `rootDeg (ω m) < Δ` for every `m ≤ n`. -/
@[simp, grind =] theorem lt_etaDeg_iff {Δ n : ℕ} {ω : ℕ → RootedTreeClass} :
    (n : WithTop ℕ) < etaDeg Δ ω ↔ ∀ m ≤ n, rootDeg (ω m) < Δ := by
  rw [← not_le, etaDeg_le_iff]; push Not; rfl
/-- `etaDeg Δ` is a stopping time with respect to `Filtration.piLE`. -/
theorem isStoppingTime_etaDeg (Δ : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ RootedTreeClass)) (etaDeg Δ) := by
  intro n; change MeasurableSet[Filtration.piLE n] {ω | etaDeg Δ ω ≤ (n : WithTop ℕ)}
  rw [show {ω : ℕ → RootedTreeClass | etaDeg Δ ω ≤ (n : WithTop ℕ)} =
      ⋃ m ∈ Finset.range (n + 1), {ω | ω m ∈ {x | Δ ≤ rootDeg x}} by
    ext ω; simp only [mem_ofPred_eq, etaDeg_le_iff, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
      exists_prop]]
  exact Finset.measurableSet_biUnion (Finset.range (n + 1)) fun m hm ↦
    (measurable_rootDeg' (MeasurableSet.of_discrete (s := {d : ℕ | Δ ≤ d}))).preimage
      ((Filtration.adapted_piLE m).mono
        (Filtration.piLE.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) le_rfl)
/-- The event `{ω | etaDeg Δ ω ≤ n}` is measurable on `ℕ → RootedTreeClass`. -/
theorem measurableSet_etaDeg_le (Δ n : ℕ) :
    MeasurableSet {ω : ℕ → RootedTreeClass | etaDeg Δ ω ≤ (n : WithTop ℕ)} :=
  Filtration.piLE.le n _ (isStoppingTime_etaDeg Δ n)
/-- Truncated path hitting time `τ_ℓ(ω) ∧ n` valued in `ℕ`. -/
noncomputable def tauPathMin (ℓ n : ℕ) (ω : ℕ → RootedTreeClass) : ℕ :=
  match tauPath ℓ ω with | ⊤ => n | (t : ℕ) => min t n
/-- Definitional expansion of `tauPathMin`. -/
theorem tauPathMin_def (ℓ n : ℕ) (ω : ℕ → RootedTreeClass) :
    tauPathMin ℓ n ω = match tauPath ℓ ω with | ⊤ => n | (t : ℕ) => min t n := by rfl
/-- Coercion of `tauPathMin ℓ n ω` into `WithTop ℕ` equals `tauPath ℓ ω ⊓ n`. -/
@[simp, grind =] theorem coe_tauPathMin (ℓ n : ℕ) (ω : ℕ → RootedTreeClass) :
    ((tauPathMin ℓ n ω : ℕ) : WithTop ℕ) = tauPath ℓ ω ⊓ (n : WithTop ℕ) := by
  cases h : tauPath ℓ ω with
  | top => simp [tauPathMin, h]
  | coe t =>
    simp only [tauPathMin, h]; rcases le_total t n with htn | hnt
    · exact (congrArg Nat.cast (min_eq_left htn)).trans (min_eq_left (Nat.cast_le.mpr htn)).symm
    · exact (congrArg Nat.cast (min_eq_right hnt)).trans (min_eq_right (Nat.cast_le.mpr hnt)).symm
/-- Evaluation of `tauPathMin ℓ n ω` when `tauPath ℓ ω = ⊤`. -/
@[simp] theorem tauPathMin_of_eq_top {ℓ n : ℕ} {ω : ℕ → RootedTreeClass}
    (h : tauPath ℓ ω = ⊤) : tauPathMin ℓ n ω = n := by simp [tauPathMin, h]
/-- Evaluation of `tauPathMin ℓ n ω` when `tauPath ℓ ω = t`. -/
@[simp] theorem tauPathMin_of_eq_coe {ℓ n t : ℕ} {ω : ℕ → RootedTreeClass}
    (h : tauPath ℓ ω = (t : WithTop ℕ)) : tauPathMin ℓ n ω = min t n := by simp [tauPathMin, h]
/-- Real cast of `tauPathMin ℓ n ω` when `tauPath ℓ ω = ⊤`. -/
theorem cast_tauPathMin_of_eq_top {ℓ n : ℕ} {ω : ℕ → RootedTreeClass}
    (h : tauPath ℓ ω = ⊤) : (tauPathMin ℓ n ω : ℝ) = (n : ℝ) := by rw [tauPathMin_of_eq_top h]
/-- Real cast of `tauPathMin ℓ n ω` when `tauPath ℓ ω = t`. -/
theorem cast_tauPathMin_of_eq_coe {ℓ n t : ℕ} {ω : ℕ → RootedTreeClass}
    (h : tauPath ℓ ω = (t : WithTop ℕ)) : (tauPathMin ℓ n ω : ℝ) = min (t : ℝ) (n : ℝ) := by
  rw [tauPathMin_of_eq_coe h, Nat.cast_min]
/-- `tauPathMin ℓ n ω` is bounded above by `n`. -/
@[simp] theorem tauPathMin_le (ℓ n : ℕ) (ω : ℕ → RootedTreeClass) : tauPathMin ℓ n ω ≤ n := by
  cases h : tauPath ℓ ω <;> simp [tauPathMin, h]
/-- `tauPathMin ℓ 0 ω` vanishes identically. -/
@[simp] theorem tauPathMin_zero (ℓ : ℕ) (ω : ℕ → RootedTreeClass) : tauPathMin ℓ 0 ω = 0 :=
  Nat.eq_zero_of_le_zero (tauPathMin_le ℓ 0 ω)
/-- Lower-bound characterization of `tauPathMin ℓ n ω`. -/
@[simp, grind =] theorem le_tauPathMin_iff {ℓ n m : ℕ} {ω : ℕ → RootedTreeClass} :
    m ≤ tauPathMin ℓ n ω ↔ m ≤ n ∧ (m : WithTop ℕ) ≤ tauPath ℓ ω := by
  rw [← Nat.cast_le (α := WithTop ℕ), coe_tauPathMin, le_inf_iff, Nat.cast_le, and_comm]
/-- `tauPathMin ℓ n` is measurable on `ℕ → RootedTreeClass`. -/
@[fun_prop] theorem measurable_tauPathMin (ℓ n : ℕ) : Measurable (tauPathMin ℓ n) := by
  have hle : ∀ m : ℕ, MeasurableSet {ω : ℕ → RootedTreeClass | m ≤ tauPathMin ℓ n ω}
    | 0 => by simp
    | m + 1 => by
      by_cases hmn : m + 1 ≤ n
      · rw [show {ω : ℕ → RootedTreeClass | m + 1 ≤ tauPathMin ℓ n ω} =
            {ω | tauPath ℓ ω ≤ (m : WithTop ℕ)}ᶜ by
          ext ω; rw [mem_ofPred_eq, le_tauPathMin_iff, mem_compl_iff, mem_ofPred_eq, not_le]
          simp only [hmn, true_and]; cases tauPath ℓ ω with
          | top => simp
          | coe t =>
            change ((m + 1 : ℕ) : WithTop ℕ) ≤ (t : WithTop ℕ) ↔ (m : WithTop ℕ) < (t : WithTop ℕ)
            rw [Nat.cast_le, Nat.cast_lt]; omega]
        exact (measurableSet_tauPath_le ℓ m).compl
      · rw [show {ω : ℕ → RootedTreeClass | m + 1 ≤ tauPathMin ℓ n ω} = ∅ by
          ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          have := tauPathMin_le ℓ n ω; omega]
        exact MeasurableSet.empty
  refine measurable_to_countable' fun k ↦ ?_
  rw [show tauPathMin ℓ n ⁻¹' {k} =
      {ω | k ≤ tauPathMin ℓ n ω} \ {ω | k + 1 ≤ tauPathMin ℓ n ω} by
    ext ω; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]; omega]
  exact (hle k).diff (hle (k + 1))

/-! ### 2. Multi-Step Path Creation and Markov Shift Identity -/

private noncomputable def growTip (s : BGRWState) : BGRWState :=
  s.addLeafAtPos.moveTo s.freshVertex (s.verts_addLeafAtPos.symm ▸ mem_insert _ _)
private lemma addLeafAtPos_jumpTo_freshVertex (s : BGRWState) :
    s.addLeafAtPos.jumpTo s.freshVertex = growTip s :=
  s.addLeafAtPos.jumpTo_of_mem (s.verts_addLeafAtPos.symm ▸ mem_insert _ _)
private lemma verts_growTip (s : BGRWState) :
    (growTip s).verts = insert s.freshVertex s.verts := by
  rw [growTip, BGRWState.verts_moveTo, s.verts_addLeafAtPos]
private lemma posNat_growTip (s : BGRWState) : (growTip s).posNat = s.freshVertex := by
  rw [growTip, BGRWState.posNat_moveTo]
private lemma degAtPos_growTip (s : BGRWState) : (growTip s).degAtPos = 1 := by
  rw [BGRWState.degAtPos_def, growTip, BGRWState.posNat_moveTo, BGRWState.degNat_moveTo,
    s.degNat_addLeafAtPos_freshVertex]
private lemma distNat_growTip_of_mem {s : BGRWState} {u : ℕ} (hu : u ∈ s.verts) :
    (growTip s).distNat (growTip s).posNat u = s.distNat s.posNat u + 1 := by
  rw [growTip, BGRWState.posNat_moveTo, BGRWState.distNat_moveTo,
    s.distNat_addLeafAtPos_freshVertex_left hu]
private lemma adjNat_growTip (s : BGRWState) (u v : ℕ) :
    (growTip s).adjNat u v ↔ s.adjNat u v ∨
      (u = s.freshVertex ∧ v = s.posNat) ∨ (u = s.posNat ∧ v = s.freshVertex) := by
  rw [growTip, BGRWState.adjNat_moveTo, s.adjNat_addLeafAtPos]
private lemma verts_growTip_iterate_subset (s₀ : BGRWState) {j k : ℕ} (hjk : j ≤ k) :
    (growTip^[j] s₀).verts ⊆ (growTip^[k] s₀).verts := by
  induction hjk with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    rw [Function.iterate_succ_apply', verts_growTip]; exact ih.trans (subset_insert _ _)
private lemma mem_verts_growTip_iterate_iff (s₀ : BGRWState) :
    ∀ (k u : ℕ), u ∈ (growTip^[k] s₀).verts ↔
      u ∈ s₀.verts ∨ ∃ j, 1 ≤ j ∧ j ≤ k ∧ u = (growTip^[j] s₀).posNat
  | 0, u => by simp
  | k + 1, u => by
    rw [Function.iterate_succ_apply', verts_growTip, mem_insert_iff,
      mem_verts_growTip_iterate_iff s₀ k u]
    have hp : (growTip^[k + 1] s₀).posNat = (growTip^[k] s₀).freshVertex := by
      rw [Function.iterate_succ_apply', posNat_growTip]
    rw [← hp]; refine ⟨?_, ?_⟩
    · rintro (rfl | hu₀ | ⟨j, hj1, hjk, rfl⟩)
      exacts [Or.inr ⟨k + 1, by omega, le_rfl, rfl⟩, Or.inl hu₀, Or.inr ⟨j, hj1, by omega, rfl⟩]
    · rintro (hu₀ | ⟨j, hj1, hjk, rfl⟩)
      · exact Or.inr (Or.inl hu₀)
      · rcases eq_or_lt_of_le hjk with rfl | _
        exacts [Or.inl rfl, Or.inr (Or.inr ⟨j, hj1, by omega, rfl⟩)]
private lemma distNat_growTip_iterate_of_mem (s₀ : BGRWState) {j k : ℕ} (hjk : j ≤ k) {u : ℕ}
    (hu : u ∈ (growTip^[j] s₀).verts) :
    (growTip^[k] s₀).distNat (growTip^[k] s₀).posNat u =
      (growTip^[j] s₀).distNat (growTip^[j] s₀).posNat u + (k - j) := by
  induction hjk with
  | refl => simp
  | @step m hjm ih =>
    have hle : j ≤ m := hjm
    rw [Function.iterate_succ_apply',
      distNat_growTip_of_mem (verts_growTip_iterate_subset s₀ hjm hu), ih]; omega
private lemma distNat_growTip_iterate_posNat (s₀ : BGRWState) {j k : ℕ} (hjk : j ≤ k) :
    (growTip^[k] s₀).distNat (growTip^[k] s₀).posNat (growTip^[j] s₀).posNat = k - j := by
  rw [distNat_growTip_iterate_of_mem s₀ hjk (growTip^[j] s₀).posNat_mem_verts,
    BGRWState.distNat_self, zero_add]
private lemma posNat_growTip_iterate_injOn (s₀ : BGRWState) {i j k : ℕ} (hik : i ≤ k)
    (hjk : j ≤ k) (heq : (growTip^[i] s₀).posNat = (growTip^[j] s₀).posNat) : i = j := by
  have hd := congrArg ((growTip^[k] s₀).distNat (growTip^[k] s₀).posNat) heq
  rw [distNat_growTip_iterate_posNat s₀ hik, distNat_growTip_iterate_posNat s₀ hjk] at hd; omega
private lemma adjNat_growTip_iterate_lt (s₀ : BGRWState) {i j k : ℕ} (hij : i < j) (hjk : j ≤ k) :
    (growTip^[k] s₀).adjNat (growTip^[i] s₀).posNat (growTip^[j] s₀).posNat ↔ i + 1 = j := by
  have hstab : (growTip^[k] s₀).adjNat (growTip^[i] s₀).posNat (growTip^[j] s₀).posNat ↔
      (growTip^[j] s₀).adjNat (growTip^[i] s₀).posNat (growTip^[j] s₀).posNat := by
    induction hjk with
    | refl => exact Iff.rfl
    | @step m hjm ih =>
      have hvi : (growTip^[i] s₀).posNat ≠ (growTip^[m] s₀).freshVertex := fun h ↦
        (growTip^[m] s₀).freshVertex_not_mem_verts <|
          h ▸ verts_growTip_iterate_subset s₀ (hij.le.trans hjm)
            (growTip^[i] s₀).posNat_mem_verts
      have hvj : (growTip^[j] s₀).posNat ≠ (growTip^[m] s₀).freshVertex := fun h ↦
        (growTip^[m] s₀).freshVertex_not_mem_verts
          (h ▸ verts_growTip_iterate_subset s₀ hjm (growTip^[j] s₀).posNat_mem_verts)
      rw [Function.iterate_succ_apply', adjNat_growTip]
      simp only [hvi, hvj, false_and, and_false, or_false]; exact ih
  rw [hstab]; obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hij' : i ≤ j' := Nat.lt_succ_iff.mp hij
  have hvi_ne : (growTip^[i] s₀).posNat ≠ (growTip^[j'] s₀).freshVertex := fun h ↦
    (growTip^[j'] s₀).freshVertex_not_mem_verts
      (h ▸ verts_growTip_iterate_subset s₀ hij' (growTip^[i] s₀).posNat_mem_verts)
  have hno_old : ¬(growTip^[j'] s₀).adjNat (growTip^[i] s₀).posNat
      (growTip^[j'] s₀).freshVertex :=
    fun ha ↦ (growTip^[j'] s₀).freshVertex_not_mem_verts ((growTip^[j'] s₀).adjNat_mem_right ha)
  rw [Function.iterate_succ_apply', posNat_growTip, adjNat_growTip]
  simp only [hno_old, hvi_ne, false_and, and_true, false_or]
  exact ⟨fun h ↦ congrArg (· + 1) (posNat_growTip_iterate_injOn s₀ hij' le_rfl h),
    fun h ↦ congrArg (fun m ↦ (growTip^[m] s₀).posNat) (Nat.succ.inj h)⟩
private lemma treeBall_growTip_iterate_toTreeClass (s₀ : BGRWState) (ℓ : ℕ) :
    treeBall ℓ (growTip^[ℓ] s₀).toTreeClass = pathTreeClass ℓ := by
  let sℓ := growTip^[ℓ] s₀
  have hball_iff : ∀ u : sℓ.verts,
      u ∈ sℓ.graph.closedBallSet sℓ.pos ℓ ↔ sℓ.distNat sℓ.posNat u.1 ≤ ℓ := fun u ↦ by
    rw [mem_closedBallSet, ← (sℓ.isTree.connected sℓ.pos u).coe_dist_eq_edist, Nat.cast_le,
      BGRWState.posNat_def, sℓ.distNat_coe]
  have hbwd_v : ∀ i : Fin (ℓ + 1), (growTip^[i.1] s₀).posNat ∈ sℓ.verts := fun i ↦
    verts_growTip_iterate_subset s₀ (Nat.lt_succ_iff.mp i.2) (growTip^[i.1] s₀).posNat_mem_verts
  have hbwd_b : ∀ i : Fin (ℓ + 1),
      (⟨(growTip^[i.1] s₀).posNat, hbwd_v i⟩ : sℓ.verts) ∈ sℓ.graph.closedBallSet sℓ.pos ℓ :=
    fun i ↦ (hball_iff _).mpr (by
      rw [distNat_growTip_iterate_posNat s₀ (Nat.lt_succ_iff.mp i.2)]; omega)
  have hfwd : ∀ u : sℓ.graph.closedBallSet sℓ.pos ℓ,
      ∃ j : Fin (ℓ + 1), u.1.1 = (growTip^[j.1] s₀).posNat := fun u ↦ by
    have hd := (hball_iff u.1).mp u.2
    rcases (mem_verts_growTip_iterate_iff s₀ ℓ u.1.1).mp u.1.2 with hu₀ | ⟨j, _, hjℓ, huj⟩
    · rw [distNat_growTip_iterate_of_mem s₀ (Nat.zero_le ℓ) hu₀] at hd
      simp only [Function.iterate_zero_apply, Nat.sub_zero] at hd
      exact ⟨0, ((s₀.distNat_eq_zero_iff s₀.posNat_mem_verts hu₀).mp (by omega)).symm⟩
    · exact ⟨⟨j, Nat.lt_succ_of_le hjℓ⟩, huj⟩
  let toFin : sℓ.graph.closedBallSet sℓ.pos ℓ → Fin (ℓ + 1) :=
    fun u ↦ ⟨ℓ - sℓ.distNat sℓ.posNat u.1.1, by have := (hball_iff u.1).mp u.2; omega⟩
  have htoFin_spec : ∀ i : Fin (ℓ + 1),
      toFin ⟨⟨(growTip^[i.1] s₀).posNat, hbwd_v i⟩, hbwd_b i⟩ = i := fun i ↦ by
    ext; dsimp only [toFin]
    rw [distNat_growTip_iterate_posNat s₀ (Nat.lt_succ_iff.mp i.2)]; omega
  let iso : PointedIso (sℓ.graph.closedBallGraph sℓ.pos ℓ) (sℓ.graph.closedBallRoot sℓ.pos ℓ)
      (pathGraph (ℓ + 1)) (Fin.last ℓ) :=
    ⟨⟨⟨toFin, fun i ↦ ⟨⟨(growTip^[i.1] s₀).posNat, hbwd_v i⟩, hbwd_b i⟩,
       fun u ↦ by
         obtain ⟨j, hj⟩ := hfwd u
         rw [show u = ⟨⟨(growTip^[j.1] s₀).posNat, hbwd_v j⟩, hbwd_b j⟩ from
           Subtype.ext (Subtype.ext hj), htoFin_spec j],
       htoFin_spec⟩,
      fun {u v} ↦ by
        obtain ⟨i, hi⟩ := hfwd u; obtain ⟨j, hj⟩ := hfwd v
        rw [show u = ⟨⟨(growTip^[i.1] s₀).posNat, hbwd_v i⟩, hbwd_b i⟩ from
            Subtype.ext (Subtype.ext hi),
          show v = ⟨⟨(growTip^[j.1] s₀).posNat, hbwd_v j⟩, hbwd_b j⟩ from
            Subtype.ext (Subtype.ext hj)]
        dsimp only [Equiv.coe_fn_mk]
        rw [htoFin_spec i, htoFin_spec j, pathGraph_adj, closedBallGraph_adj, ← sℓ.adjNat_coe]
        rcases lt_trichotomy i.1 j.1 with hij | heq | hji
        · rw [adjNat_growTip_iterate_lt s₀ hij (Nat.lt_succ_iff.mp j.2)]; omega
        · simp [heq]
        · rw [BGRWState.adjNat_comm, adjNat_growTip_iterate_lt s₀ hji (Nat.lt_succ_iff.mp i.2)]
          omega⟩,
     Fin.ext <| by
       change ℓ - sℓ.distNat sℓ.posNat sℓ.pos.1 = ℓ
       rw [← BGRWState.posNat_def, sℓ.distNat_self, Nat.sub_zero]⟩
  rw [BGRWState.toTreeClass_def, treeBall_mkTreeClass, pathTreeClass_def]
  exact mkTreeClass_eq_of_pointedIso _ _ _ _ iso
private lemma bgrwKernel_growTip_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : BGRWState) :
    ENNReal.ofReal (p / ((s.degAtPos : ℝ) + 1)) ≤ bgrwKernel p s {growTip s} := by
  have hm : s.freshVertex ∈ s.addLeafAtPos.neighborFinsetNat s.posNat := by simp
  have hreal : p / ((s.degAtPos : ℝ) + 1) ≤ (bgrwKernel p s).real {growTip s} := by
    rw [bgrwKernel_real_apply p s (measurableSet_singleton (growTip s)),
      clampProb_eq_self hp0 hp1]
    have h1 := Finset.single_le_sum
      (f := fun y ↦ (p / ((s.degAtPos : ℝ) + 1)) *
        ({growTip s} : Set BGRWState).indicator 1 (s.addLeafAtPos.jumpTo y))
      (fun _ _ ↦ mul_nonneg (div_nonneg hp0 (by positivity))
        (indicator_nonneg (fun _ _ ↦ zero_le_one) _)) hm
    rw [addLeafAtPos_jumpTo_freshVertex] at h1
    simp only [mem_singleton_iff, indicator_of_mem, Pi.one_apply, mul_one] at h1
    have h2 : 0 ≤ if s.degAtPos = 0 then (1 - p) * ({growTip s} : Set BGRWState).indicator 1 s
        else ∑ y ∈ s.neighborFinsetNat s.posNat,
          ((1 - p) / (s.degAtPos : ℝ)) *
            ({growTip s} : Set BGRWState).indicator 1 (s.jumpTo y) := by
      split_ifs
      · exact mul_nonneg (sub_nonneg.mpr hp1) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg
          (div_nonneg (sub_nonneg.mpr hp1) (Nat.cast_nonneg _))
          (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    linarith
  rw [Measure.real] at hreal
  exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
private lemma bgrwStateLaw_growPrefix_ge (s₀ : BGRWState) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Δ : ℕ} (hdeg : s₀.degAtPos < Δ) :
    ∀ d : ℕ, ENNReal.ofReal ((p / (Δ : ℝ)) * (p / 2) ^ d) ≤
      bgrwStateLaw s₀ p (⋂ j ∈ Finset.range (d + 2), {ω | ω j = growTip^[j] s₀}) := by
  let P := bgrwStateLaw s₀ p
  let G : ℕ → Set (ℕ → BGRWState) :=
    fun k ↦ ⋂ j ∈ Finset.range (k + 1), {ω | ω j = growTip^[j] s₀}
  have hG_filt : ∀ k : ℕ, MeasurableSet[bgrwFiltration k] (G k) := fun k ↦
    Finset.measurableSet_biInter (Finset.range (k + 1)) fun j hj ↦
      (measurableSet_singleton (growTip^[j] s₀)).preimage ((adapted_bgrwFiltration j).mono
        (bgrwFiltration.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) le_rfl)
  have hstep : ∀ k : ℕ, P (G (k + 1)) =
      P (G k) * bgrwKernel p (growTip^[k] s₀) {growTip (growTip^[k] s₀)} := fun k ↦ by
    have hsplit : G (k + 1) = G k ∩ (fun ω ↦ ω (k + 1)) ⁻¹' {growTip (growTip^[k] s₀)} := by
      ext ω; simp only [G, Finset.range_add_one, mem_iInter, Finset.mem_insert, mem_ofPred_eq,
        mem_inter_iff, mem_preimage, mem_singleton_iff]
      rw [← Function.iterate_succ_apply' growTip k s₀]
      exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Or.inr hj), h (k + 1) (Or.inl rfl)⟩,
        fun ⟨h1, h2⟩ j hj ↦ hj.elim (fun heq ↦ heq ▸ h2) (h1 j)⟩
    rw [hsplit]; dsimp only [P]
    rw [bgrwStateLaw_def,
      bgrwLaw_inter_eval_succ _ p k (hG_filt k) (measurableSet_singleton _), ← bgrwStateLaw_def]
    have hcongr : ∫⁻ ω in G k, bgrwKernel p (ω k) {growTip (growTip^[k] s₀)} ∂P =
        ∫⁻ _ in G k, bgrwKernel p (growTip^[k] s₀) {growTip (growTip^[k] s₀)} ∂P :=
      setLIntegral_congr_fun (bgrwFiltration.le k _ (hG_filt k)) fun ω hω ↦ by
        simp only [G, mem_iInter, Finset.mem_range, mem_ofPred_eq] at hω
        rw [hω k (Nat.lt_succ_self k)]
    rw [hcongr, setLIntegral_const, mul_comm]
  have hG0 : P (G 0) = 1 := (measure_congr (ae_eq_univ.mpr <| by
    filter_upwards [bgrwStateLaw_ae_zero s₀ p] with ω hω; simp [G, hω])).trans measure_univ
  intro d; induction d with
  | zero =>
    change ENNReal.ofReal ((p / (Δ : ℝ)) * (p / 2) ^ 0) ≤ P (G 1)
    rw [pow_zero, mul_one, hstep 0, hG0, one_mul]
    have hd_le : (s₀.degAtPos : ℝ) + 1 ≤ (Δ : ℝ) := by
      exact_mod_cast (by omega : s₀.degAtPos + 1 ≤ Δ)
    exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hp0 (by positivity) hd_le)).trans
      (bgrwKernel_growTip_ge hp0 hp1 s₀)
  | succ d ih =>
    change ENNReal.ofReal ((p / (Δ : ℝ)) * (p / 2) ^ (d + 1)) ≤ P (G ((d + 1) + 1))
    rw [pow_succ, ← mul_assoc, ENNReal.ofReal_mul (by positivity), hstep (d + 1)]
    refine mul_le_mul' ih ?_
    have hdeg1 : (growTip^[d + 1] s₀).degAtPos = 1 := by
      rw [Function.iterate_succ_apply', degAtPos_growTip]
    have hk := bgrwKernel_growTip_ge hp0 hp1 (growTip^[d + 1] s₀)
    rwa [hdeg1, Nat.cast_one, one_add_one_eq_two] at hk
/-- Starting from any `x : RootedTreeClass` with `rootDeg x < Δ` and `ℓ ≥ 1`, `0 ≤ p ≤ 1`, the
probability under `treeBGRWLaw (Measure.dirac x) p` that the closed `ℓ`-ball at time `ℓ` equals
`pathTreeClass ℓ` is at least `p ^ ℓ / (2 ^ (ℓ - 1) * Δ)`. -/
theorem treeBGRWLaw_dirac_real_treeBall_eq_pathTreeClass_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ℓ Δ : ℕ} (hℓ : 1 ≤ ℓ) {x : RootedTreeClass} (hx : rootDeg x < Δ) :
    p ^ ℓ / ((2 : ℝ) ^ (ℓ - 1) * (Δ : ℝ)) ≤
      (treeBGRWLaw (Measure.dirac x) p).real {ω | treeBall ℓ (ω ℓ) = pathTreeClass ℓ} := by
  have hΔ : 1 ≤ Δ := by omega
  let s₀ := repBGRWState x
  have hs₀ : s₀.degAtPos < Δ := by rwa [← rootDeg_toTreeClass, repBGRWState_toTreeClass]
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, ℓ = d + 1 := ⟨ℓ - 1, by omega⟩
  let M : (ℕ → BGRWState) → (ℕ → RootedTreeClass) := fun ω n ↦ (ω n).toTreeClass
  have hM : Measurable M := measurable_pi_iff.mpr fun n ↦
    measurable_toTreeClass.comp (measurable_pi_apply n)
  let B : Set (ℕ → RootedTreeClass) := {ω | treeBall (d + 1) (ω (d + 1)) = pathTreeClass (d + 1)}
  have hBm : MeasurableSet B :=
    (measurableSet_setOf_treeBall_eq (d + 1) (pathTreeClass (d + 1))).preimage
      (measurable_pi_apply (d + 1))
  rw [treeBGRWLaw_dirac_eq_map_bgrwStateLaw_rep x p, Measure.real,
    Measure.map_apply hM hBm, ← Measure.real]
  have hsub : (⋂ j ∈ Finset.range (d + 2), {ω : ℕ → BGRWState | ω j = growTip^[j] s₀}) ⊆
      M ⁻¹' B := fun ω hω ↦ by
    simp only [mem_iInter, Finset.mem_range, mem_ofPred_eq] at hω
    change treeBall (d + 1) (ω (d + 1)).toTreeClass = pathTreeClass (d + 1)
    rw [hω (d + 1) (Nat.lt_succ_self (d + 1)), treeBall_growTip_iterate_toTreeClass]
  have hge := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr
    ((bgrwStateLaw_growPrefix_ge s₀ hp0 hp1 hs₀ d).trans (measure_mono hsub))
  rw [ENNReal.toReal_ofReal (by positivity)] at hge
  refine (show p ^ (d + 1) / ((2 : ℝ) ^ (d + 1 - 1) * (Δ : ℝ)) = (p / (Δ : ℝ)) * (p / 2) ^ d by
    rw [Nat.add_sub_cancel, pow_succ', div_pow]
    have : (Δ : ℝ) ≠ 0 := by positivity
    field_simp).trans_le hge
/-- Starting from any `x : RootedTreeClass` with `rootDeg x < Δ` and `ℓ ≥ 1`, `0 ≤ p ≤ 1`, the
probability under `treeBGRWLaw (Measure.dirac x) p` that `tauPath ℓ ω ≤ ℓ` is at least
`p ^ ℓ / (2 ^ (ℓ - 1) * Δ)`. -/
theorem treeBGRWLaw_dirac_real_tauPath_le_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ℓ Δ : ℕ} (hℓ : 1 ≤ ℓ) {x : RootedTreeClass} (hx : rootDeg x < Δ) :
    p ^ ℓ / ((2 : ℝ) ^ (ℓ - 1) * (Δ : ℝ)) ≤
      (treeBGRWLaw (Measure.dirac x) p).real {ω | tauPath ℓ ω ≤ (ℓ : WithTop ℕ)} :=
  (treeBGRWLaw_dirac_real_treeBall_eq_pathTreeClass_ge hp0 hp1 hℓ hx).trans <|
    measureReal_mono (fun _ hω ↦ tauPath_le_iff.mpr ⟨ℓ, le_rfl, hω⟩) (measure_ne_top _ _)
private lemma measurable_treeBGRWLaw_dirac (p : ℝ) {B : Set (ℕ → RootedTreeClass)}
    (hB : MeasurableSet B) :
    Measurable fun x : RootedTreeClass ↦ treeBGRWLaw (Measure.dirac x) p B := by
  have heq : (fun x : RootedTreeClass ↦ treeBGRWLaw (Measure.dirac x) p B) =
      fun x ↦ (treeBGRWKernel p).markovChainKernel x B := funext fun x ↦ by simp [treeBGRWLaw_def]
  exact heq ▸ Kernel.measurable_coe _ hB
private lemma measurable_treeBGRWLaw_dirac_real (p : ℝ) {B : Set (ℕ → RootedTreeClass)}
    (hB : MeasurableSet B) :
    Measurable fun x : RootedTreeClass ↦ (treeBGRWLaw (Measure.dirac x) p).real B :=
  ENNReal.measurable_toReal.comp (measurable_treeBGRWLaw_dirac p hB)
private lemma integrableOn_treeBGRWLaw_dirac_real (μ : Measure RootedTreeClass)
    [IsProbabilityMeasure μ] (p : ℝ) (t : ℕ) (S : Set (ℕ → RootedTreeClass))
    {B : Set (ℕ → RootedTreeClass)} (hB : MeasurableSet B) :
    IntegrableOn (fun ω : ℕ → RootedTreeClass ↦ (treeBGRWLaw (Measure.dirac (ω t)) p).real B)
      S (treeBGRWLaw μ p) :=
  Integrable.of_bound
    ((measurable_treeBGRWLaw_dirac_real p hB).comp (measurable_pi_apply t)).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
private lemma treeBGRWLaw_inter_shift_eq_setLIntegral (μ : Measure RootedTreeClass)
    [IsFiniteMeasure μ] (p : ℝ) (n : ℕ) {A : Set (ℕ → RootedTreeClass)}
    (hA : MeasurableSet[Filtration.piLE n] A) {B : Set (ℕ → RootedTreeClass)}
    (hB : MeasurableSet B) :
    treeBGRWLaw μ p (A ∩ (fun ω k ↦ ω (n + k)) ⁻¹' B) =
      ∫⁻ ω in A, treeBGRWLaw (Measure.dirac (ω n)) p B ∂(treeBGRWLaw μ p) := by
  have hsh : (fun ω : ℕ → RootedTreeClass ↦ fun k ↦ ω (n + k)) = (shift RootedTreeClass)^[n] := by
    funext ω k; simp [shift_iterate_apply, Nat.add_comm]
  rw [hsh]; rw [Filtration.piLE_eq_comap_prefix] at hA; obtain ⟨A₀, hA₀, rfl⟩ := hA
  rw [inter_comm, ← Measure.restrict_apply (hB.preimage (measurable_shift_iterate n)),
    ← Measure.map_apply (measurable_shift_iterate n) hB, treeBGRWLaw_def μ p,
    Measure.markovChainLaw_restrict_map_shift_iterate μ (treeBGRWKernel p) n hA₀,
    Measure.markovChainLaw_eq_comp, Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hB) (measurable_pi_apply n)]
  simp [treeBGRWLaw_def]
private lemma treeBGRWLaw_real_inter_shift_eq_setIntegral (μ : Measure RootedTreeClass)
    [IsProbabilityMeasure μ] (p : ℝ) (n : ℕ) {A : Set (ℕ → RootedTreeClass)}
    (hA : MeasurableSet[Filtration.piLE n] A) {B : Set (ℕ → RootedTreeClass)}
    (hB : MeasurableSet B) :
    (treeBGRWLaw μ p).real (A ∩ (fun ω k ↦ ω (n + k)) ⁻¹' B) =
      ∫ ω in A, (treeBGRWLaw (Measure.dirac (ω n)) p).real B ∂(treeBGRWLaw μ p) := by
  have hmeas : Measurable fun ω : ℕ → RootedTreeClass ↦ treeBGRWLaw (Measure.dirac (ω n)) p B :=
    (measurable_treeBGRWLaw_dirac p hB).comp (measurable_pi_apply n)
  rw [Measure.real, treeBGRWLaw_inter_shift_eq_setLIntegral μ p n hA hB,
    ← integral_toReal hmeas.aemeasurable
      (ae_of_all _ fun ω ↦ measure_lt_top (treeBGRWLaw (Measure.dirac (ω n)) p) B)]
  rfl

/-! ### 3. Universal Degree-Threshold Bound -/

private lemma theta_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ℓ Δ : ℕ} (hΔ : 1 ≤ Δ) :
    p ^ ℓ / ((2 : ℝ) ^ (ℓ - 1) * (Δ : ℝ)) ≤ 1 := by
  rw [div_le_one (by positivity)]
  nlinarith [pow_le_one₀ hp0 hp1 (n := ℓ),
    (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ - 1)),
    (show (1 : ℝ) ≤ (Δ : ℝ) by exact_mod_cast hΔ)]
private lemma sum_range_one_sub_pow_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 - θ) ^ k ≤ 1 / θ := by
  rw [le_div_iff₀ hθ0]
  have htele : (∑ k ∈ Finset.range K, (1 - θ) ^ k) * θ =
      ∑ k ∈ Finset.range K, ((1 - θ) ^ k - (1 - θ) ^ (k + 1)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htele, Finset.sum_range_sub', pow_zero]; linarith [pow_nonneg (sub_nonneg.mpr hθ1) K]
private lemma failBlock_succ_inter_lt_etaDeg_le (μ : Measure RootedTreeClass)
    [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {ℓ Δ : ℕ} (hℓ : 1 ≤ ℓ)
    (hΔ : 1 ≤ Δ) :
    let θ := p ^ ℓ / ((2 : ℝ) ^ (ℓ - 1) * (Δ : ℝ))
    ∀ j : ℕ, (treeBGRWLaw μ p).real
      ({ω | (((j + 1) * ℓ : ℕ) : WithTop ℕ) < tauPath ℓ ω} ∩
        {ω | ((j * ℓ : ℕ) : WithTop ℕ) < etaDeg Δ ω}) ≤ (1 - θ) ^ (j + 1) := by
  intro θ; let P := treeBGRWLaw μ p
  have h1mθ : 0 ≤ 1 - θ := sub_nonneg.mpr (theta_le_one hp0.le hp1 hΔ)
  let E : ℕ → Set (ℕ → RootedTreeClass) := fun j ↦
    {ω | ((j * ℓ : ℕ) : WithTop ℕ) < tauPath ℓ ω} ∩ {ω | ((j * ℓ : ℕ) : WithTop ℕ) < etaDeg Δ ω}
  have hE_filt : ∀ j : ℕ, MeasurableSet[Filtration.piLE (j * ℓ)] (E j) := fun j ↦ by
    dsimp only [E]
    rw [show {ω : ℕ → RootedTreeClass | ((j * ℓ : ℕ) : WithTop ℕ) < tauPath ℓ ω} =
        {ω | tauPath ℓ ω ≤ ((j * ℓ : ℕ) : WithTop ℕ)}ᶜ by ext; simp [not_le],
      show {ω : ℕ → RootedTreeClass | ((j * ℓ : ℕ) : WithTop ℕ) < etaDeg Δ ω} =
        {ω | etaDeg Δ ω ≤ ((j * ℓ : ℕ) : WithTop ℕ)}ᶜ by ext; simp [not_le]]
    exact (isStoppingTime_tauPath ℓ (j * ℓ)).compl.inter (isStoppingTime_etaDeg Δ (j * ℓ)).compl
  let B_hit : Set (ℕ → RootedTreeClass) := {η | treeBall ℓ (η ℓ) = pathTreeClass ℓ}
  have hB_hit : MeasurableSet B_hit :=
    (measurableSet_setOf_treeBall_eq ℓ (pathTreeClass ℓ)).preimage (measurable_pi_apply ℓ)
  have hstep_le : ∀ j : ℕ,
      P.real ({ω | (((j + 1) * ℓ : ℕ) : WithTop ℕ) < tauPath ℓ ω} ∩
        {ω | ((j * ℓ : ℕ) : WithTop ℕ) < etaDeg Δ ω}) ≤ (1 - θ) * P.real (E j) := fun j ↦ by
    have hsub : {ω : ℕ → RootedTreeClass | (((j + 1) * ℓ : ℕ) : WithTop ℕ) < tauPath ℓ ω} ∩
          {ω | ((j * ℓ : ℕ) : WithTop ℕ) < etaDeg Δ ω} ⊆
        E j ∩ (fun ω k ↦ ω (j * ℓ + k)) ⁻¹' B_hitᶜ := fun ω ⟨hτ, hη⟩ ↦ by
      have hτ' : ((j * ℓ : ℕ) : WithTop ℕ) < tauPath ℓ ω :=
        lt_of_le_of_lt (Nat.cast_le.mpr (Nat.mul_le_mul_right ℓ (Nat.le_succ j))) hτ
      exact ⟨⟨hτ', hη⟩, fun hhit ↦ not_lt_of_ge
        (tauPath_le_iff.mpr ⟨j * ℓ + ℓ, by rw [Nat.succ_mul], hhit⟩) hτ⟩
    have hint_le : ∫ ω in E j, (treeBGRWLaw (Measure.dirac (ω (j * ℓ))) p).real B_hitᶜ ∂P ≤
        ∫ _ in E j, (1 - θ) ∂P :=
      setIntegral_mono_on (integrableOn_treeBGRWLaw_dirac_real μ p (j * ℓ) (E j) hB_hit.compl)
        (integrable_const _) (Filtration.piLE.le (j * ℓ) _ (hE_filt j)) fun ω hω ↦ by
          rw [probReal_compl_eq_one_sub hB_hit]
          linarith [treeBGRWLaw_dirac_real_treeBall_eq_pathTreeClass_ge hp0.le hp1 hℓ
            ((lt_etaDeg_iff.mp hω.2) (j * ℓ) le_rfl)]
    calc P.real _ ≤ P.real (E j ∩ (fun ω k ↦ ω (j * ℓ + k)) ⁻¹' B_hitᶜ) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ = ∫ ω in E j, (treeBGRWLaw (Measure.dirac (ω (j * ℓ))) p).real B_hitᶜ ∂P :=
          treeBGRWLaw_real_inter_shift_eq_setIntegral μ p (j * ℓ) (hE_filt j) hB_hit.compl
      _ ≤ ∫ _ in E j, (1 - θ) ∂P := hint_le
      _ = (1 - θ) * P.real (E j) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  intro j; induction j with
  | zero =>
    rw [pow_one]; exact (hstep_le 0).trans (mul_le_of_le_one_right h1mθ measureReal_le_one)
  | succ j ih =>
    have hE_mono : E (j + 1) ⊆
        {ω | (((j + 1) * ℓ : ℕ) : WithTop ℕ) < tauPath ℓ ω} ∩
          {ω | ((j * ℓ : ℕ) : WithTop ℕ) < etaDeg Δ ω} := fun _ ⟨hτ, hη⟩ ↦ by
      have hη' : ((j * ℓ : ℕ) : WithTop ℕ) < etaDeg _ _ :=
        lt_of_le_of_lt (Nat.cast_le.mpr (Nat.mul_le_mul_right ℓ (Nat.le_succ j))) hη
      exact ⟨hτ, hη'⟩
    calc P.real _ ≤ (1 - θ) * P.real (E (j + 1)) := hstep_le (j + 1)
      _ ≤ (1 - θ) * ((1 - θ) ^ (j + 1)) := mul_le_mul_of_nonneg_left
          ((measureReal_mono hE_mono (measure_ne_top _ _)).trans ih) h1mθ
      _ = (1 - θ) ^ (j + 2) := by ring
private lemma integral_tauPathMin_eq_sum_range (μ : Measure RootedTreeClass)
    [IsProbabilityMeasure μ] (p : ℝ) (ℓ n : ℕ) :
    ∫ ω, (tauPathMin ℓ n ω : ℝ) ∂(treeBGRWLaw μ p) =
      ∑ r ∈ Finset.range n, (treeBGRWLaw μ p).real {ω | r + 1 ≤ tauPathMin ℓ n ω} := by
  have hm_set : ∀ r : ℕ, MeasurableSet {ω : ℕ → RootedTreeClass | r + 1 ≤ tauPathMin ℓ n ω} :=
    fun r ↦ (measurable_tauPathMin ℓ n) (MeasurableSet.of_discrete (s := {k : ℕ | r + 1 ≤ k}))
  have hpt : ∀ ω : ℕ → RootedTreeClass, (tauPathMin ℓ n ω : ℝ) =
      ∑ r ∈ Finset.range n, ({ω' | r + 1 ≤ tauPathMin ℓ n ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    intro ω; classical
    let v := tauPathMin ℓ n ω; have hvn : v ≤ n := tauPathMin_le ℓ n ω
    have hsum : ∑ r ∈ Finset.range n,
        ({ω' : ℕ → RootedTreeClass | r + 1 ≤ tauPathMin ℓ n ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        ∑ r ∈ Finset.range n, if r + 1 ≤ v then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [Set.indicator_apply]; rfl
    have hflt : (Finset.range n).filter (fun r ↦ r + 1 ≤ v) = Finset.range v := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hsum, Finset.sum_boole, hflt, Finset.card_range]
  simp_rw [hpt]
  rw [integral_finsetSum (Finset.range n) fun r _ ↦
    (integrable_const (1 : ℝ)).indicator (hm_set r)]
  exact Finset.sum_congr rfl fun r _ ↦ integral_indicator_one (hm_set r)
private lemma sum_range_one_sub_pow_div_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (n : ℕ) :
    (∑ r ∈ Finset.range n, (1 - θ) ^ (r / ℓ)) ≤ (ℓ : ℝ) / θ := by
  have hblock : ∀ K : ℕ, ∑ r ∈ Finset.range (K * ℓ), (1 - θ) ^ (r / ℓ) =
      (ℓ : ℝ) * ∑ k ∈ Finset.range K, (1 - θ) ^ k := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      have hcongr : ∑ j ∈ Finset.range ℓ, (1 - θ) ^ ((K * ℓ + j) / ℓ) =
          ∑ _ ∈ Finset.range ℓ, (1 - θ) ^ K := Finset.sum_congr rfl fun j hj ↦ by
        rw [Nat.mul_comm K ℓ, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (Finset.mem_range.mp hj), add_zero]
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let K := n / ℓ + 1
  have hnK : n ≤ K * ℓ := by
    dsimp only [K]; nlinarith [Nat.div_add_mod n ℓ, Nat.mod_lt n (by omega : 0 < ℓ)]
  have hsub : ∑ r ∈ Finset.range n, (1 - θ) ^ (r / ℓ) ≤
      ∑ r ∈ Finset.range (K * ℓ), (1 - θ) ^ (r / ℓ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnK) fun _ _ _ ↦
      pow_nonneg (sub_nonneg.mpr hθ1) _
  exact hsub.trans ((hblock K).trans_le
    ((mul_le_mul_of_nonneg_left (sum_range_one_sub_pow_le hθ0 hθ1 K) (by positivity)).trans_eq
      (by ring)))
/-- Universal degree-threshold bound on truncated path-hitting expectations: for every probability
measure `μ` on `RootedTreeClass`, `0 < p ≤ 1`, `ℓ ≥ 1`, `Δ ≥ 1`, and `n : ℕ`,
`𝔼_{μ, p}[τ_ℓ ∧ n] ≤ (ℓ 2^{ℓ-1} / p^ℓ) Δ + n ℙ_{μ, p}(η_Δ ≤ n)`. -/
theorem integral_tauPathMin_le_of_threshold (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {ℓ Δ : ℕ} (hℓ : 1 ≤ ℓ) (hΔ : 1 ≤ Δ) (n : ℕ) :
    ∫ ω, (tauPathMin ℓ n ω : ℝ) ∂(treeBGRWLaw μ p) ≤
      ((ℓ : ℝ) * (2 : ℝ) ^ (ℓ - 1) / p ^ ℓ) * (Δ : ℝ) +
        (n : ℝ) * (treeBGRWLaw μ p).real {ω | etaDeg Δ ω ≤ (n : WithTop ℕ)} := by
  let P := treeBGRWLaw μ p; let θ := p ^ ℓ / ((2 : ℝ) ^ (ℓ - 1) * (Δ : ℝ))
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := theta_le_one hp0.le hp1 hΔ
  rw [integral_tauPathMin_eq_sum_range]
  have hterm : ∀ r ∈ Finset.range n, P.real {ω | r + 1 ≤ tauPathMin ℓ n ω} ≤
      (1 - θ) ^ (r / ℓ) + P.real {ω | etaDeg Δ ω ≤ (n : WithTop ℕ)} := by
    intro r hr; have hrn : r < n := Finset.mem_range.mp hr
    let k := r / ℓ
    have hkℓ : k * ℓ < r + 1 := Nat.lt_succ_of_le (Nat.div_mul_le_self r ℓ)
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [show r / ℓ = 0 from hk0, pow_zero]
      exact le_trans measureReal_le_one (le_add_of_nonneg_right measureReal_nonneg)
    · obtain ⟨j, hkj⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
      have hjℓ_n : j * ℓ ≤ n := by have := Nat.mul_le_mul_right ℓ (by omega : j ≤ k); omega
      have hsub : {ω : ℕ → RootedTreeClass | r + 1 ≤ tauPathMin ℓ n ω} ⊆
          ({ω | (((j + 1) * ℓ : ℕ) : WithTop ℕ) < tauPath ℓ ω} ∩
            {ω | ((j * ℓ : ℕ) : WithTop ℕ) < etaDeg Δ ω}) ∪
          {ω | etaDeg Δ ω ≤ (n : WithTop ℕ)} := fun ω hω ↦ by
        have hτk : (((j + 1) * ℓ : ℕ) : WithTop ℕ) < tauPath ℓ ω :=
          lt_of_lt_of_le (Nat.cast_lt.mpr (hkj ▸ hkℓ)) (le_tauPathMin_iff.mp hω).2
        by_cases hη : ((j * ℓ : ℕ) : WithTop ℕ) < etaDeg Δ ω
        exacts [Or.inl ⟨hτk, hη⟩, Or.inr ((not_lt.mp hη).trans (Nat.cast_le.mpr hjℓ_n))]
      rw [show r / ℓ = j + 1 from hkj]
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans <|
        (measureReal_union_le _ _).trans <|
          add_le_add (failBlock_succ_inter_lt_etaDeg_le μ hp0 hp1 hℓ hΔ j) le_rfl
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  have hgeom := sum_range_one_sub_pow_div_le hθ0 hθ1 hℓ n
  have hθ_eq : (ℓ : ℝ) / θ = ((ℓ : ℝ) * (2 : ℝ) ^ (ℓ - 1) / p ^ ℓ) * (Δ : ℝ) := by
    dsimp only [θ]; field_simp
  linarith

/-! ### 4. Automatic Parameter Lower Bound from Summed Root-Degree Tails -/

private lemma treeBGRWKernel_rootDeg_one_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : RootedTreeClass) :
    ENNReal.ofReal p ≤ treeBGRWKernel p x {z | 1 ≤ rootDeg z} ∧
      (1 ≤ rootDeg x → treeBGRWKernel p x {z | 1 ≤ rootDeg z} = 1) := by
  let s := repBGRWState x; have hsx : s.toTreeClass = x := repBGRWState_toTreeClass x
  let A₁ : Set RootedTreeClass := {z | 1 ≤ rootDeg z}
  have hA₁ : MeasurableSet A₁ :=
    measurable_rootDeg' (MeasurableSet.of_discrete (s := {m : ℕ | 1 ≤ m}))
  let S : Set BGRWState := BGRWState.toTreeClass ⁻¹' A₁
  have hSm : MeasurableSet S := measurable_toTreeClass hA₁
  have hgrow_mem : ∀ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
      s.addLeafAtPos.jumpTo y ∈ S := fun y hy ↦ by
    have hadj := s.addLeafAtPos.mem_neighborFinsetNat.mp hy
    change 1 ≤ rootDeg (s.addLeafAtPos.jumpTo y).toTreeClass
    rw [rootDeg_toTreeClass, s.addLeafAtPos.jumpTo_of_mem (s.addLeafAtPos.adjNat_mem_right hadj),
      BGRWState.degAtPos_def, BGRWState.posNat_moveTo, BGRWState.degNat_moveTo,
      BGRWState.degNat_def]
    exact Finset.card_pos.mpr ⟨s.posNat,
      s.addLeafAtPos.mem_neighborFinsetNat.mpr (BGRWState.adjNat_symm hadj)⟩
  have hgrow_sum : (∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
      (p / ((s.degAtPos : ℝ) + 1)) * S.indicator 1 (s.addLeafAtPos.jumpTo y)) = p := by
    have hcongr : ∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
        (p / ((s.degAtPos : ℝ) + 1)) * S.indicator 1 (s.addLeafAtPos.jumpTo y) =
        ∑ _ ∈ s.addLeafAtPos.neighborFinsetNat s.posNat, (p / ((s.degAtPos : ℝ) + 1)) :=
      Finset.sum_congr rfl fun y hy ↦ by simp [hgrow_mem y hy]
    have hcard : (s.addLeafAtPos.neighborFinsetNat s.posNat).card = s.degAtPos + 1 := by
      rw [← BGRWState.degNat_def, s.degNat_addLeafAtPos_posNat]
    rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_div_cancel₀ _ (by positivity)]
  have hmap_eq : (treeBGRWKernel p x).real A₁ = (bgrwKernel p s).real S := by
    rw [← hsx, ← bgrwKernel_map_toTreeClass, Measure.real,
      Measure.map_apply measurable_toTreeClass hA₁, ← Measure.real]
  refine ⟨?_, fun hx1 ↦ ?_⟩
  · have hreal : p ≤ (treeBGRWKernel p x).real A₁ := by
      rw [hmap_eq, bgrwKernel_real_apply p s hSm, clampProb_eq_self hp0 hp1, hgrow_sum]
      have hnn : 0 ≤ if s.degAtPos = 0 then (1 - p) * S.indicator 1 s
          else ∑ y ∈ s.neighborFinsetNat s.posNat,
            ((1 - p) / (s.degAtPos : ℝ)) * S.indicator 1 (s.jumpTo y) := by
        split_ifs
        · exact mul_nonneg (sub_nonneg.mpr hp1) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg
            (div_nonneg (sub_nonneg.mpr hp1) (Nat.cast_nonneg _))
            (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      linarith
    rw [Measure.real] at hreal
    exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  · have hs1 : 1 ≤ s.degAtPos := by rwa [← rootDeg_toTreeClass, hsx]
    have hstay_mem : ∀ y ∈ s.neighborFinsetNat s.posNat, s.jumpTo y ∈ S := fun y hy ↦ by
      have hadj := s.mem_neighborFinsetNat.mp hy
      change 1 ≤ rootDeg (s.jumpTo y).toTreeClass
      rw [rootDeg_toTreeClass, s.jumpTo_of_mem (s.adjNat_mem_right hadj), BGRWState.degAtPos_def,
        BGRWState.posNat_moveTo, BGRWState.degNat_moveTo, BGRWState.degNat_def]
      exact Finset.card_pos.mpr ⟨s.posNat,
        s.mem_neighborFinsetNat.mpr (BGRWState.adjNat_symm hadj)⟩
    have hcongr : ∑ y ∈ s.neighborFinsetNat s.posNat,
        ((1 - p) / (s.degAtPos : ℝ)) * S.indicator 1 (s.jumpTo y) =
        ∑ _ ∈ s.neighborFinsetNat s.posNat, ((1 - p) / (s.degAtPos : ℝ)) :=
      Finset.sum_congr rfl fun y hy ↦ by simp [hstay_mem y hy]
    have hreal : (treeBGRWKernel p x).real A₁ = 1 := by
      rw [hmap_eq, bgrwKernel_real_apply p s hSm, clampProb_eq_self hp0 hp1, hgrow_sum,
        ite_eq_right_iff.mpr (by omega), hcongr, Finset.sum_const,
        s.card_neighborFinsetNat_posNat, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
      ring
    have h1 : (treeBGRWKernel p x A₁).toReal = 1 := hreal
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans (by rw [h1, ENNReal.ofReal_one])
private lemma treeBGRWLaw_real_one_le_rootDeg_ge (μ : Measure RootedTreeClass)
    [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ t : ℕ, 1 - (1 - p) ^ t ≤ (treeBGRWLaw μ p).real {ω | 1 ≤ rootDeg (ω t)} := by
  let P := treeBGRWLaw μ p; let A₁ : Set RootedTreeClass := {z | 1 ≤ rootDeg z}
  have hA₁ : MeasurableSet A₁ :=
    measurable_rootDeg' (MeasurableSet.of_discrete (s := {m : ℕ | 1 ≤ m}))
  let U : ℕ → Set (ℕ → RootedTreeClass) := fun t ↦ (fun ω ↦ ω t) ⁻¹' A₁
  have hU_filt : ∀ t : ℕ, MeasurableSet[Filtration.piLE t] (U t) :=
    fun t ↦ hA₁.preimage (Filtration.adapted_piLE t)
  have hU_m : ∀ t : ℕ, MeasurableSet (U t) := fun t ↦ Filtration.piLE.le t _ (hU_filt t)
  intro t; induction t with
  | zero => rw [pow_zero, sub_self]; exact measureReal_nonneg
  | succ t ih =>
    have hev1 : P (U t ∩ U (t + 1)) = ∫⁻ ω in U t, treeBGRWKernel p (ω t) A₁ ∂P := by
      rw [show P = markovChainLaw μ (treeBGRWKernel p) from treeBGRWLaw_def _ _]
      exact Measure.markovChainLaw_inter_preimage_eval_succ _ _ t (hU_filt t) hA₁
    have hev2 : P ((U t)ᶜ ∩ U (t + 1)) = ∫⁻ ω in (U t)ᶜ, treeBGRWKernel p (ω t) A₁ ∂P := by
      rw [show P = markovChainLaw μ (treeBGRWKernel p) from treeBGRWLaw_def _ _]
      exact Measure.markovChainLaw_inter_preimage_eval_succ _ _ t (hU_filt t).compl hA₁
    have h1 : P (U t) ≤ P (U t ∩ U (t + 1)) := by
      rw [hev1, setLIntegral_congr_fun (hU_m t) fun ω hω ↦
        (treeBGRWKernel_rootDeg_one_ge hp0 hp1 (ω t)).2 hω, setLIntegral_one]
    have h2 : ENNReal.ofReal p * P (U t)ᶜ ≤ P ((U t)ᶜ ∩ U (t + 1)) := by
      rw [hev2]; exact (setLIntegral_const _ _).symm.trans_le
        (setLIntegral_mono' (hU_m t).compl fun ω _ ↦
          (treeBGRWKernel_rootDeg_one_ge hp0 hp1 (ω t)).1)
    have h1r : P.real (U t) ≤ P.real (U t ∩ U (t + 1)) :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr h1
    have h2r : p * P.real (U t)ᶜ ≤ P.real ((U t)ᶜ ∩ U (t + 1)) := by
      have hmul_ne : ENNReal.ofReal p * P (U t)ᶜ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have htr := (ENNReal.toReal_le_toReal hmul_ne (measure_ne_top _ _)).mpr h2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0] at htr
    have hdisj : Disjoint (U t ∩ U (t + 1)) ((U t)ᶜ ∩ U (t + 1)) :=
      disjoint_left.mpr fun _ ha hb ↦ hb.1 ha.1
    have hunion : (U t ∩ U (t + 1)) ∪ ((U t)ᶜ ∩ U (t + 1)) = U (t + 1) := by
      ext ω; simp only [mem_union, mem_inter_iff, mem_compl_iff]; tauto
    have hsplit_r : P.real (U (t + 1)) =
        P.real (U t ∩ U (t + 1)) + P.real ((U t)ᶜ ∩ U (t + 1)) := by
      conv_lhs => rw [← hunion]
      exact measureReal_union hdisj ((hU_m t).compl.inter (hU_m (t + 1)))
    rw [probReal_compl_eq_one_sub (hU_m t)] at h2r
    change 1 - (1 - p) ^ (t + 1) ≤ P.real (U (t + 1))
    change 1 - (1 - p) ^ t ≤ P.real (U t) at ih
    have halg : p + (1 - p) * (1 - (1 - p) ^ t) = 1 - (1 - p) ^ (t + 1) := by ring
    nlinarith [sub_nonneg.mpr hp1]
/-- Any probability measure `μ` satisfying exponential summed root-degree tails for `0 < p ≤ 1`
automatically satisfies `α ≤ log C` (equivalently `e ^ α ≤ C`). -/
theorem le_log_of_sum_rootDeg_le (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {C D α : ℝ}
    (hdeg : ∀ n ≥ 1, ∀ k ≥ 1,
      ∑ t ∈ Finset.range (n + 1), (treeBGRWLaw μ p).real {ω | k ≤ rootDeg (ω t)} ≤
        C * ((n : ℝ) + D) * Real.exp (-α * (k : ℝ))) :
    α ≤ Real.log C := by
  let r := C * Real.exp (-α)
  have hr1 : 1 ≤ r := by
    by_contra hlt; push Not at hlt; have hδ : 0 < 1 - r := sub_pos.mpr hlt
    obtain ⟨m, hm⟩ := exists_nat_gt ((r * D + 1 / p) / (1 - r))
    let n := max m 1; have hn1 : 1 ≤ n := le_max_right m 1
    have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left m 1
    have hgeom := sum_range_one_sub_pow_le hp0 hp1 (n + 1)
    have hlow : (n : ℝ) + 1 - 1 / p ≤
        ∑ t ∈ Finset.range (n + 1), (treeBGRWLaw μ p).real {ω | 1 ≤ rootDeg (ω t)} := by
      have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (n + 1)) ↦
        treeBGRWLaw_real_one_le_rootDeg_ge μ hp0.le hp1 t
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one] at h1; linarith
    have hup := hdeg n hn1 1 le_rfl; rw [Nat.cast_one, mul_one] at hup
    have hcomb : (n : ℝ) + 1 - 1 / p ≤ r * ((n : ℝ) + D) :=
      hlow.trans (hup.trans_eq (by dsimp only [r]; ring))
    have hm' : r * D + 1 / p < (1 - r) * (m : ℝ) := by rwa [div_lt_iff₀' hδ] at hm
    nlinarith
  have hexp_le : Real.exp α ≤ C := by
    have hmul := mul_le_mul_of_nonneg_right hr1 (Real.exp_pos α).le
    rwa [one_mul, show r * Real.exp α = C by
      dsimp only [r]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]]
      at hmul
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos α) hexp_le

/-! ### 5. Quantitative Escapability Theorems -/

private lemma measureReal_biUnion_finset_le' {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (I : Finset ι) (S : ι → Set Ω) :
    P.real (⋃ i ∈ I, S i) ≤ ∑ i ∈ I, P.real (S i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)
private lemma measureReal_biUnion_finset_eq {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {I : Finset ι} {S : ι → Set Ω}
    (hdisj : (I : Set ι).PairwiseDisjoint S) (hm : ∀ i ∈ I, MeasurableSet (S i)) :
    P.real (⋃ i ∈ I, S i) = ∑ i ∈ I, P.real (S i) := by
  rw [Measure.real, measure_biUnion_finset hdisj hm,
    ENNReal.toReal_sum fun i _ ↦ measure_ne_top P (S i)]; rfl
private lemma real_etaDeg_le_sum_rootDeg (μ : Measure RootedTreeClass) (p : ℝ) (Δ m : ℕ) :
    (treeBGRWLaw μ p).real {ω | etaDeg Δ ω ≤ (m : WithTop ℕ)} ≤
      ∑ t ∈ Finset.range (m + 1), (treeBGRWLaw μ p).real {ω | Δ ≤ rootDeg (ω t)} := by
  rw [show {ω : ℕ → RootedTreeClass | etaDeg Δ ω ≤ (m : WithTop ℕ)} =
      ⋃ t ∈ Finset.range (m + 1), {ω | Δ ≤ rootDeg (ω t)} by
    ext ω; simp only [mem_ofPred_eq, etaDeg_le_iff, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
      exists_prop]]
  exact measureReal_biUnion_finset_le' (treeBGRWLaw μ p) (Finset.range (m + 1)) _
/-- Under exponential summed root-degree tails with parameters `C, D, α > 0` and `0 < p ≤ 1`,
`𝔼_{μ, p}[τ_ℓ ∧ n] ≤ (ℓ 2^{ℓ-1} / p^ℓ) ⌈(2 log(n + D) + log C) / α⌉₊ + 1` for all `ℓ, n ≥ 1`. -/
theorem integral_tauPathMin_le (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {C D α : ℝ} (hC : 0 < C) (hD : 0 < D) (hα : 0 < α)
    (hdeg : ∀ n ≥ 1, ∀ k ≥ 1,
      ∑ t ∈ Finset.range (n + 1), (treeBGRWLaw μ p).real {ω | k ≤ rootDeg (ω t)} ≤
        C * ((n : ℝ) + D) * Real.exp (-α * (k : ℝ)))
    {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    ∫ ω, (tauPathMin ℓ n ω : ℝ) ∂(treeBGRWLaw μ p) ≤
      ((ℓ : ℝ) * (2 : ℝ) ^ (ℓ - 1) / p ^ ℓ) *
        (⌈(2 * Real.log ((n : ℝ) + D) + Real.log C) / α⌉₊ : ℝ) + 1 := by
  have hlogC : α ≤ Real.log C := le_log_of_sum_rootDeg_le μ hp0 hp1 hdeg
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let x₁ := (2 * Real.log ((n : ℝ) + D) + Real.log C) / α
  have hx₁_pos : 0 < x₁ :=
    div_pos (by linarith [Real.log_pos (show 1 < (n : ℝ) + D by linarith)]) hα
  let Δ₁ := ⌈x₁⌉₊; have hΔ₁ : 1 ≤ Δ₁ := Nat.ceil_pos.mpr hx₁_pos
  have hbase := integral_tauPathMin_le_of_threshold μ hp0 hp1 hℓ hΔ₁ n
  have hx₁_le : 2 * Real.log ((n : ℝ) + D) + Real.log C ≤ α * (Δ₁ : ℝ) := by
    have hc : x₁ ≤ (Δ₁ : ℝ) := Nat.le_ceil x₁; rw [div_le_iff₀ hα] at hc; linarith
  have hexp_eq : Real.exp (2 * Real.log ((n : ℝ) + D) + Real.log C) =
      C * ((n : ℝ) + D) * ((n : ℝ) + D) := by
    rw [show 2 * Real.log ((n : ℝ) + D) + Real.log C =
        Real.log C + Real.log ((n : ℝ) + D) + Real.log ((n : ℝ) + D) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hC, Real.exp_log (by positivity)]
  have hexp_le : Real.exp (-α * (Δ₁ : ℝ)) ≤ (C * ((n : ℝ) + D) * ((n : ℝ) + D))⁻¹ := by
    rw [← hexp_eq, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
  have htail : (n : ℝ) * (treeBGRWLaw μ p).real {ω | etaDeg Δ₁ ω ≤ (n : WithTop ℕ)} ≤ 1 := by
    have hη := (real_etaDeg_le_sum_rootDeg μ p Δ₁ n).trans (hdeg n hn Δ₁ hΔ₁)
    calc (n : ℝ) * (treeBGRWLaw μ p).real {ω | etaDeg Δ₁ ω ≤ (n : WithTop ℕ)}
        ≤ ((n : ℝ) + D) * (C * ((n : ℝ) + D) * Real.exp (-α * (Δ₁ : ℝ))) :=
          mul_le_mul (by linarith) hη measureReal_nonneg (by positivity)
      _ = (C * ((n : ℝ) + D) * ((n : ℝ) + D)) * Real.exp (-α * (Δ₁ : ℝ)) := by ring
      _ ≤ (C * ((n : ℝ) + D) * ((n : ℝ) + D)) * (C * ((n : ℝ) + D) * ((n : ℝ) + D))⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  linarith
/-- Every probability measure `μ` satisfying exponential summed root-degree tails with parameters
`C, D, α > 0` for `0 < p ≤ 1` is `p`-escapable. -/
theorem isPEscapable_of_sum_rootDeg_le (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {C D α : ℝ} (hC : 0 < C) (hD : 0 < D) (hα : 0 < α)
    (hdeg : ∀ n ≥ 1, ∀ k ≥ 1,
      ∑ t ∈ Finset.range (n + 1), (treeBGRWLaw μ p).real {ω | k ≤ rootDeg (ω t)} ≤
        C * ((n : ℝ) + D) * Real.exp (-α * (k : ℝ))) :
    IsPEscapable p μ := by
  rw [isPEscapable_iff]; intro ℓ hℓ
  let P := treeBGRWLaw μ p; let T_top : Set (ℕ → RootedTreeClass) := {ω | tauPath ℓ ω = ⊤}
  have hTm : MeasurableSet T_top := by
    rw [show T_top = {ω | tauPath ℓ ω < ⊤}ᶜ by ext; simp [T_top, lt_top_iff_ne_top]]
    exact (measurableSet_tauPath_lt_top ℓ).compl
  suffices h0 : P.real T_top = 0 by
    rw [ae_iff]; exact measure_mono_null (fun _ h ↦ not_lt_top_iff.mp h)
      ((ENNReal.toReal_eq_zero_iff (P T_top)).mp h0 |>.resolve_right (measure_ne_top P T_top))
  by_contra hne
  have hq : 0 < P.real T_top := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  have hlog_sqrt : ∀ x : ℝ, 0 < x → Real.log x ≤ 2 * Real.sqrt x := fun x hx ↦ by
    let s := Real.sqrt x; have hs : 0 < s := Real.sqrt_pos.mpr hx
    have hls : Real.log s ≤ s := by
      have h1 := Real.add_one_le_exp (Real.log s); rw [Real.exp_log hs] at h1; linarith
    conv_lhs => rw [(Real.mul_self_sqrt hx.le).symm, Real.log_mul hs.ne' hs.ne']
    dsimp only [s] at hls; linarith
  let Aℓ := (ℓ : ℝ) * (2 : ℝ) ^ (ℓ - 1) / p ^ ℓ; have hAℓ : 0 < Aℓ := by positivity
  have hlogC : α ≤ Real.log C := le_log_of_sum_rootDeg_le μ hp0 hp1 hdeg
  let K := Aℓ * ((4 + Real.log C) / α + 1) + 1 + 4 * Aℓ / α
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max D (K / P.real T_top))
  let m := max m₀ 1; have hm1 : 1 ≤ m := le_max_right m₀ 1
  have hm_gt : max D (K / P.real T_top) < (m : ℝ) :=
    hm₀.trans_le (by exact_mod_cast le_max_left m₀ 1)
  have hDm : D ≤ (m : ℝ) := (le_max_left _ _).trans hm_gt.le
  have hKm : K / P.real T_top < (m : ℝ) := (le_max_right _ _).trans_lt hm_gt
  let n := m * m; have hn1 : 1 ≤ n := Nat.mul_pos hm1 hm1
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hmarkov : (n : ℝ) * P.real T_top ≤ ∫ ω, (tauPathMin ℓ n ω : ℝ) ∂P := by
    have hind : ∀ ω : ℕ → RootedTreeClass,
        T_top.indicator (fun _ ↦ (n : ℝ)) ω ≤ (tauPathMin ℓ n ω : ℝ) := fun ω ↦ by
      by_cases hω : ω ∈ T_top
      · rw [indicator_of_mem hω, cast_tauPathMin_of_eq_top hω]
      · rw [indicator_of_notMem hω]; exact Nat.cast_nonneg _
    have hm_cast : Measurable (fun ω : ℕ → RootedTreeClass ↦ (tauPathMin ℓ n ω : ℝ)) :=
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (measurable_tauPathMin ℓ n)
    have hint : Integrable (fun ω ↦ (tauPathMin ℓ n ω : ℝ)) P :=
      Integrable.of_bound hm_cast.aestronglyMeasurable (n : ℝ) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast tauPathMin_le ℓ n ω)
    have hle := integral_mono ((integrable_const (n : ℝ)).indicator hTm) hint hind
    rwa [integral_indicator_const _ hTm, smul_eq_mul, mul_comm] at hle
  have hub := integral_tauPathMin_le μ hp0 hp1 hC hD hα hdeg hℓ hn1
  have hnr : (n : ℝ) = (m : ℝ) * (m : ℝ) := by dsimp only [n]; push_cast; rfl
  have hsqrt_le : Real.sqrt ((n : ℝ) + D) ≤ (m : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hlog_le : Real.log ((n : ℝ) + D) ≤ 2 * ((m : ℝ) + 1) :=
    (hlog_sqrt ((n : ℝ) + D) (by positivity)).trans (by linarith)
  let x₁ := (2 * Real.log ((n : ℝ) + D) + Real.log C) / α
  have hx₁_nn : 0 ≤ x₁ :=
    div_nonneg (by linarith [Real.log_pos (show 1 < (n : ℝ) + D by linarith)]) hα.le
  have hceil_le : (⌈x₁⌉₊ : ℝ) ≤ (4 * ((m : ℝ) + 1) + Real.log C) / α + 1 := by
    have hc : (⌈x₁⌉₊ : ℝ) ≤ x₁ + 1 := (Nat.ceil_lt_add_one hx₁_nn).le
    have hx_le : x₁ ≤ (4 * ((m : ℝ) + 1) + Real.log C) / α :=
      div_le_div_of_nonneg_right (by linarith) hα.le
    linarith
  have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hquad : (m : ℝ) * (m : ℝ) * P.real T_top ≤ K * (m : ℝ) := by
    calc (m : ℝ) * (m : ℝ) * P.real T_top = (n : ℝ) * P.real T_top := by rw [hnr]
      _ ≤ Aℓ * (⌈x₁⌉₊ : ℝ) + 1 := hmarkov.trans hub
      _ ≤ Aℓ * ((4 * ((m : ℝ) + 1) + Real.log C) / α + 1) + 1 := by nlinarith
      _ = (4 * Aℓ / α) * (m : ℝ) + (Aℓ * ((4 + Real.log C) / α + 1) + 1) := by ring
      _ ≤ (4 * Aℓ / α) * (m : ℝ) + (Aℓ * ((4 + Real.log C) / α + 1) + 1) * (m : ℝ) := by
          have : 0 ≤ (4 + Real.log C) / α := div_nonneg (by linarith) hα.le
          have : 0 ≤ Aℓ * ((4 + Real.log C) / α + 1) + 1 := by positivity
          nlinarith
      _ = K * (m : ℝ) := by dsimp only [K]; ring
  have hK_lt : K < (m : ℝ) * P.real T_top := (div_lt_iff₀ hq).mp hKm
  nlinarith
/-- Under exponential summed root-degree tails with parameters `C, D, α > 0` and `0 < p ≤ 1`,
for every `n ≥ 1`, with probability at least `1 - 1 / n ^ 16` under `treeBGRWLaw μ p`, every
intermediate state `ω t` (`t ≤ n`) satisfies the quantitative truncated escapability bound
simultaneously for all `ℓ ≥ 1`. -/
theorem treeBGRWLaw_real_forall_integral_tauPathMin_le_ge
    (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {C D α : ℝ} (hC : 0 < C) (hD : 0 < D) (hα : 0 < α)
    (hdeg : ∀ n ≥ 1, ∀ k ≥ 1,
      ∑ t ∈ Finset.range (n + 1), (treeBGRWLaw μ p).real {ω | k ≤ rootDeg (ω t)} ≤
        C * ((n : ℝ) + D) * Real.exp (-α * (k : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) :
    1 - 1 / (n : ℝ) ^ 16 ≤
      (treeBGRWLaw μ p).real {ω | ∀ t ≤ n, ∀ ℓ ≥ 1,
        ∫ η, (tauPathMin ℓ n η : ℝ) ∂(treeBGRWLaw (Measure.dirac (ω t)) p) ≤
          ((ℓ : ℝ) * (2 : ℝ) ^ (ℓ - 1) / p ^ ℓ) *
            (⌈(Real.log (2 * (n : ℝ) + D) + 17 * Real.log (n : ℝ) + Real.log C) / α⌉₊ : ℝ) +
            1} := by
  classical
  let P := treeBGRWLaw μ p
  have hlogC : α ≤ Real.log C := le_log_of_sum_rootDeg_le μ hp0 hp1 hdeg
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let x₂ := (Real.log (2 * (n : ℝ) + D) + 17 * Real.log (n : ℝ) + Real.log C) / α
  have hx₂_pos : 0 < x₂ := div_pos
    (by linarith [Real.log_pos (show 1 < 2 * (n : ℝ) + D by linarith), Real.log_nonneg hn_ge1]) hα
  let Δ₂ := ⌈x₂⌉₊; have hΔ₂ : 1 ≤ Δ₂ := Nat.ceil_pos.mpr hx₂_pos
  let H_n : Set (ℕ → RootedTreeClass) := {η | etaDeg Δ₂ η ≤ (n : WithTop ℕ)}
  have hHn_m : MeasurableSet H_n := measurableSet_etaDeg_le Δ₂ n
  let BadState : Set RootedTreeClass :=
    {x | 1 / (n : ℝ) < (treeBGRWLaw (Measure.dirac x) p).real H_n}
  have hBad_m : MeasurableSet BadState :=
    measurableSet_lt measurable_const (measurable_treeBGRWLaw_dirac_real p hHn_m)
  let A : ℕ → Set (ℕ → RootedTreeClass) := fun t ↦
    {ω | ω t ∈ BadState} ∩ ⋂ r ∈ Finset.range t, {ω | ω r ∈ BadStateᶜ}
  have hA_filt : ∀ t : ℕ, MeasurableSet[Filtration.piLE t] (A t) := fun t ↦
    (hBad_m.preimage (Filtration.adapted_piLE t)).inter <|
      Finset.measurableSet_biInter (Finset.range t) fun r hr ↦
        (hBad_m.compl).preimage ((Filtration.adapted_piLE r).mono
          (Filtration.piLE.mono (Nat.le_of_lt (Finset.mem_range.mp hr))) le_rfl)
  have hA_m : ∀ t : ℕ, MeasurableSet (A t) := fun t ↦ Filtration.piLE.le t _ (hA_filt t)
  have hA_disj : ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint A :=
    fun i _ j _ hij ↦ disjoint_left.mpr fun _ hi hj ↦ by
      rcases lt_trichotomy i j with hlt | heq | hgt
      exacts [mem_iInter₂.mp hj.2 i (Finset.mem_range.mpr hlt) hi.1, hij heq,
        mem_iInter₂.mp hi.2 j (Finset.mem_range.mpr hgt) hj.1]
  let E_bad : Set (ℕ → RootedTreeClass) := ⋃ t ∈ Finset.range (n + 1), A t
  have hE_bad_m : MeasurableSet E_bad :=
    Finset.measurableSet_biUnion (Finset.range (n + 1)) fun t _ ↦ hA_m t
  have hE_bad_iff : ∀ ω, ω ∈ E_bad ↔ ∃ t ≤ n, ω t ∈ BadState := fun ω ↦ by
    simp only [E_bad, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop]
    refine ⟨fun ⟨t, htn, ht⟩ ↦ ⟨t, htn, ht.1⟩, fun hex ↦ ?_⟩
    let t₀ := Nat.find hex; have ht₀ := Nat.find_spec hex
    exact ⟨t₀, ht₀.1, ht₀.2, mem_iInter₂.mpr fun r hr hrb ↦
      Nat.find_min hex (Finset.mem_range.mp hr)
        ⟨(Nat.le_of_lt (Finset.mem_range.mp hr)).trans ht₀.1, hrb⟩⟩
  let H_2n : Set (ℕ → RootedTreeClass) := {ω | etaDeg Δ₂ ω ≤ ((2 * n : ℕ) : WithTop ℕ)}
  have hH2n_m : MeasurableSet H_2n := measurableSet_etaDeg_le Δ₂ (2 * n)
  have hstep_t : ∀ t ∈ Finset.range (n + 1),
      (1 / (n : ℝ)) * P.real (A t) ≤ P.real (A t ∩ H_2n) := fun t ht ↦ by
    have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hsub : A t ∩ (fun ω k ↦ ω (t + k)) ⁻¹' H_n ⊆ A t ∩ H_2n := fun ω ⟨hAt, hsh⟩ ↦ by
      obtain ⟨m, hmn, hdeg_m⟩ := etaDeg_le_iff.mp hsh
      exact ⟨hAt, etaDeg_le_iff.mpr ⟨t + m, by omega, hdeg_m⟩⟩
    have hint : (1 / (n : ℝ)) * P.real (A t) ≤
        ∫ ω in A t, (treeBGRWLaw (Measure.dirac (ω t)) p).real H_n ∂P := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrable_const _)
        (integrableOn_treeBGRWLaw_dirac_real μ p t (A t) hHn_m) (hA_m t) fun _ hω ↦ hω.1.le
    exact hint.trans <|
      (treeBGRWLaw_real_inter_shift_eq_setIntegral μ p t (hA_filt t) hHn_m).symm.trans_le <|
        measureReal_mono hsub (measure_ne_top _ _)
  have hdisj_inter : ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun t ↦ A t ∩ H_2n) :=
    fun i hi j hj hij ↦ (hA_disj hi hj hij).mono inter_subset_left inter_subset_left
  have hsum_bad : (1 / (n : ℝ)) * P.real E_bad ≤ P.real H_2n := by
    have h1 := Finset.sum_le_sum hstep_t
    rw [← Finset.mul_sum, ← measureReal_biUnion_finset_eq P hA_disj (fun t _ ↦ hA_m t),
      ← measureReal_biUnion_finset_eq P hdisj_inter (fun t _ ↦ (hA_m t).inter hH2n_m)] at h1
    exact h1.trans (measureReal_mono (iUnion₂_subset fun _ _ ↦ inter_subset_right)
      (measure_ne_top _ _))
  have hE_bad_le_2n : P.real E_bad ≤ (n : ℝ) * P.real H_2n := by
    have hmul := mul_le_mul_of_nonneg_left hsum_bad hn_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul
  have hx₂_le : Real.log (2 * (n : ℝ) + D) + 17 * Real.log (n : ℝ) + Real.log C ≤
      α * (Δ₂ : ℝ) := by
    have hc : x₂ ≤ (Δ₂ : ℝ) := Nat.le_ceil x₂; rw [div_le_iff₀ hα] at hc; linarith
  have hexp_eq : Real.exp (Real.log (2 * (n : ℝ) + D) + 17 * Real.log (n : ℝ) + Real.log C) =
      C * (2 * (n : ℝ) + D) * (n : ℝ) ^ 17 := by
    have h17 : Real.exp (17 * Real.log (n : ℝ)) = (n : ℝ) ^ 17 := by
      rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hn_pos]
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), h17, Real.exp_log hC]; ring
  have hexp_le : Real.exp (-α * (Δ₂ : ℝ)) ≤ (C * (2 * (n : ℝ) + D) * (n : ℝ) ^ 17)⁻¹ := by
    rw [← hexp_eq, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
  have hbad_prob : P.real E_bad ≤ 1 / (n : ℝ) ^ 16 := by
    have hη : P.real H_2n ≤ C * (2 * (n : ℝ) + D) * Real.exp (-α * (Δ₂ : ℝ)) := by
      have h0 := (real_etaDeg_le_sum_rootDeg μ p Δ₂ (2 * n)).trans
        (hdeg (2 * n) (by omega) Δ₂ hΔ₂)
      rwa [show ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) by push_cast; rfl] at h0
    calc P.real E_bad ≤ (n : ℝ) * P.real H_2n := hE_bad_le_2n
      _ ≤ (n : ℝ) * (C * (2 * (n : ℝ) + D) * Real.exp (-α * (Δ₂ : ℝ))) :=
          mul_le_mul_of_nonneg_left hη hn_pos.le
      _ = (C * (2 * (n : ℝ) + D) * (n : ℝ)) * Real.exp (-α * (Δ₂ : ℝ)) := by ring
      _ ≤ (C * (2 * (n : ℝ) + D) * (n : ℝ)) * (C * (2 * (n : ℝ) + D) * (n : ℝ) ^ 17)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 1 / (n : ℝ) ^ 16 := by
          have : C * (2 * (n : ℝ) + D) ≠ 0 := by positivity
          have : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp
  have hgood_sub : E_badᶜ ⊆ {ω | ∀ t ≤ n, ∀ ℓ ≥ 1,
      ∫ η, (tauPathMin ℓ n η : ℝ) ∂(treeBGRWLaw (Measure.dirac (ω t)) p) ≤
        ((ℓ : ℝ) * (2 : ℝ) ^ (ℓ - 1) / p ^ ℓ) * (Δ₂ : ℝ) + 1} := fun ω hω t htn ℓ hℓ ↦ by
    have hle_inv : (treeBGRWLaw (Measure.dirac (ω t)) p).real H_n ≤ 1 / (n : ℝ) :=
      not_lt.mp fun hb ↦ hω ((hE_bad_iff ω).mpr ⟨t, htn, hb⟩)
    have hth := integral_tauPathMin_le_of_threshold (Measure.dirac (ω t)) hp0 hp1 hℓ hΔ₂ n
    have hmul : (n : ℝ) * (treeBGRWLaw (Measure.dirac (ω t)) p).real H_n ≤ 1 :=
      (mul_le_mul_of_nonneg_left hle_inv hn_pos.le).trans_eq (mul_one_div_cancel hn_pos.ne')
    linarith
  have hgood_prob : 1 - 1 / (n : ℝ) ^ 16 ≤ P.real E_badᶜ := by
    rw [probReal_compl_eq_one_sub hE_bad_m]; linarith
  exact hgood_prob.trans (measureReal_mono hgood_sub (measure_ne_top _ _))
/-- Specialization of `treeBGRWLaw_real_forall_integral_tauPathMin_le_ge` to a fixed `ℓ ≥ 1` and
times `1 ≤ t ≤ n`. -/
theorem treeBGRWLaw_real_forall_one_le_integral_tauPathMin_le_ge
    (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {C D α : ℝ} (hC : 0 < C) (hD : 0 < D) (hα : 0 < α)
    (hdeg : ∀ n ≥ 1, ∀ k ≥ 1,
      ∑ t ∈ Finset.range (n + 1), (treeBGRWLaw μ p).real {ω | k ≤ rootDeg (ω t)} ≤
        C * ((n : ℝ) + D) * Real.exp (-α * (k : ℝ)))
    {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    1 - 1 / (n : ℝ) ^ 16 ≤
      (treeBGRWLaw μ p).real {ω | ∀ t, 1 ≤ t → t ≤ n →
        ∫ η, (tauPathMin ℓ n η : ℝ) ∂(treeBGRWLaw (Measure.dirac (ω t)) p) ≤
          ((ℓ : ℝ) * (2 : ℝ) ^ (ℓ - 1) / p ^ ℓ) *
            (⌈(Real.log (2 * (n : ℝ) + D) + 17 * Real.log (n : ℝ) + Real.log C) / α⌉₊ : ℝ) +
            1} :=
  (treeBGRWLaw_real_forall_integral_tauPathMin_le_ge μ hp0 hp1 hC hD hα hdeg hn).trans <|
    measureReal_mono (fun _ hω t _ htn ↦ hω t htn ℓ hℓ) (measure_ne_top _ _)

end Papers.arxiv_1709_10506
