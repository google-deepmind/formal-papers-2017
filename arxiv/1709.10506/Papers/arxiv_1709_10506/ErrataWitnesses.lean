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

public import Papers.arxiv_1709_10506.LimitMeasureSupport
public import Papers.arxiv_1709_10506.RayCouplingCore

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Counterexamples and Errata Witnesses for `arXiv:1709.10506`

Formalizes (under standard Lean axioms) genuine-carrier counterexamples to the unamended statements
of the four source discrepancies in `arXiv:1709.10506`:

1. **`finiteinfinite.tex:87` (Theorem 6.1, `\label{thm:rfuncthm}` missing boundedness on `ψ`)**:
   - `limitTreeMeasure_real_rootDeg_eq_pos`: for every `0 < p ≤ 1`, there exists `d₀ : ℕ` such that
     `(limitTreeMeasure p).real {x | rootDeg x = d₀ + k} > 0` for all `k : ℕ`.
   - `exists_rLocal_unbounded_diverges`: for every `0 < p ≤ 1`, there exists a nonnegative
     `1`-local function `ψ : RootedTreeClass → ℝ` whose empirical averages `P̂_n ψ` fail to
     converge to any finite real limit almost surely under both `limitTreeMeasure p` (`P_p`) and
     `Measure.dirac (pathBGRWState 0).toTreeClass` (as well as `bgrwStateLaw (pathBGRWState 0) p`).
2. **`finiteinfinite.tex:148` (Example 6.1, `\label{ex:hardtree}` at `g(0) = 1, ℓ = 1`)**:
   - `errata_hard_tree_tauPath_one_zero`: specialization/re-export of
     `exists_hardBGRWState_tauPath_one_eq_top_real_zero`, witnessing `g h = 2 ^ h > 0` with
     `∑ 1 / g h < ∞` and `ℙ(τ_1 = ⊤) = 0`.
3. **`finiteinfinite.tex:253` (Lemma 6.4(b), `\label{lemma:samelimit}` missing `+ 1` in
   `τ_{2r} ∧ n`)**:
   - `errata_samelimit_unrepaired_star3`: finite 4-vertex star witness `star3BGRWState` at
     `n = 1, r = 2`.
4. **`localweak.tex:75–76` (Theorem 7.2 `\label{thm:oneended2}`) & `intro.tex:43–44` (Theorem 1.3
   `\label{thm:oneended}`)**:
   - `errata_limitTreeMeasure_diameter_le_two_zero`: `pathTreeClass 1` has diameter `1 ≤ 2`,
     height `1`, and `limitTreeMeasure p`-mass `0` on `{x | treeBall 2 x = pathTreeClass 1}` for
     all `0 < p ≤ 1`.
   - `errata_limitTreeMeasure_p_eq_one_midPath6Class_zero`: `midPath6Class` has height `3` and
     `limitTreeMeasure 1`-mass `0` on `{x | treeBall 3 x = midPath6Class}`.

## Source correspondence

- `finiteinfinite.tex` (`arXiv:1709.10506`): lines 87–92
  (`\label{thm:rfuncthm}`), line 148 (`\label{ex:hardtree}`), line 253 (`\label{lemma:samelimit}`).
- `localweak.tex` (`arXiv:1709.10506`): lines 75–76
  (`\label{thm:oneended2}`).
- `intro.tex` (`arXiv:1709.10506`): lines 43–44
  (`\label{thm:oneended}`).

## Formalization notes

This module collects the counterexample witnesses for the four source precision adjustments
documented under `## Formalization Notes` in `Papers/arxiv-1709.10506/README.md`.
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Erratum #1 (`finiteinfinite.tex:87`): Unbounded `1`-Local Divergence Witness -/

section UnboundedLocalErratum

private lemma fsum_measure_apply {ι α : Type*} [MeasurableSpace α] (I : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ I, μ i) A = ∑ i ∈ I, μ i A := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma bgrwKernel_pow_map_toTreeClass' (p : ℝ) (t : ℕ) (x : RootedTreeClass) :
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

private lemma bgrwKernel_one_addLeaf_jumpTo_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (s : BGRWState) {z : ℕ} (hz : z ∈ s.addLeafAtPos.neighborFinsetNat s.posNat) :
    ENNReal.ofReal (p / (s.degAtPos + 1 : ℝ)) ≤
      (bgrwKernel p ^ 1) s {s.addLeafAtPos.jumpTo z} := by
  let s' := s.addLeafAtPos.jumpTo z
  calc ENNReal.ofReal (p / (s.degAtPos + 1 : ℝ))
      = (ENNReal.ofReal (clampProb p / (s.degAtPos + 1 : ℝ)) • Measure.dirac s') {s'} := by
        rw [clampProb_eq_self hp0.le hp1, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton s'),
          indicator_of_mem (mem_singleton s'), Pi.one_apply, mul_one]
    _ ≤ (∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
          ENNReal.ofReal (clampProb p / (s.degAtPos + 1 : ℝ)) •
            Measure.dirac (s.addLeafAtPos.jumpTo y)) {s'} := by
        rw [fsum_measure_apply]
        exact Finset.single_le_sum (f := fun y ↦
          (ENNReal.ofReal (clampProb p / (s.degAtPos + 1 : ℝ)) •
            Measure.dirac (s.addLeafAtPos.jumpTo y)) {s'}) (fun _ _ ↦ zero_le) hz
    _ ≤ (bgrwKernel p ^ 1) s {s'} := by
        rw [pow_one, bgrwKernel_apply p s, add_apply]
        exact le_add_of_nonneg_right zero_le

private lemma bgrwKernel_two_degAtPos_succ_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (s : BGRWState) :
    ∃ s₂ : BGRWState, s₂.degAtPos = s.degAtPos + 1 ∧
      ENNReal.ofReal (p / (s.degAtPos + 1 : ℝ)) * ENNReal.ofReal (p / 2) ≤
        (bgrwKernel p ^ 2) s {s₂} := by
  let w₁ : ℕ := s.freshVertex
  have hw₁_mem : w₁ ∈ s.addLeafAtPos.verts := s.verts_addLeafAtPos ▸ mem_insert _ _
  let s₁ : BGRWState := s.addLeafAtPos.jumpTo w₁
  have hs₁_eq : s₁ = s.addLeafAtPos.moveTo w₁ hw₁_mem := s.addLeafAtPos.jumpTo_of_mem hw₁_mem
  have hs₁_pos : s₁.posNat = w₁ := by rw [hs₁_eq, BGRWState.posNat_moveTo]
  have hs₁_deg : s₁.degAtPos = 1 := by
    rw [BGRWState.degAtPos_def, hs₁_pos, hs₁_eq, BGRWState.degNat_moveTo,
      s.degNat_addLeafAtPos_freshVertex]
  have hw₁_nb : w₁ ∈ s.addLeafAtPos.neighborFinsetNat s.posNat := by
    rw [s.neighborFinsetNat_addLeafAtPos_posNat]; exact Finset.mem_insert_self _ _
  have hp_step1 : ENNReal.ofReal (p / (s.degAtPos + 1 : ℝ)) ≤ (bgrwKernel p ^ 1) s {s₁} :=
    bgrwKernel_one_addLeaf_jumpTo_ge hp0 hp1 s hw₁_nb
  have hpos_mem₁ : s.posNat ∈ s₁.verts := by
    rw [hs₁_eq, BGRWState.verts_moveTo, s.verts_addLeafAtPos]
    exact mem_insert_of_mem _ s.posNat_mem_verts
  have hpos_nb₁ : s.posNat ∈ s₁.addLeafAtPos.neighborFinsetNat s₁.posNat := by
    rw [BGRWState.mem_neighborFinsetNat, BGRWState.adjNat_addLeafAtPos]
    left
    rw [hs₁_pos, hs₁_eq, BGRWState.adjNat_moveTo, s.adjNat_addLeafAtPos]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  let s₂ : BGRWState := s₁.addLeafAtPos.jumpTo s.posNat
  have hpos_mem₂ : s.posNat ∈ s₁.addLeafAtPos.verts :=
    s₁.verts_addLeafAtPos ▸ mem_insert_of_mem _ hpos_mem₁
  have hs₂_eq : s₂ = s₁.addLeafAtPos.moveTo s.posNat hpos_mem₂ :=
    s₁.addLeafAtPos.jumpTo_of_mem hpos_mem₂
  have hs₂_pos : s₂.posNat = s.posNat := by rw [hs₂_eq, BGRWState.posNat_moveTo]
  have hp_step2 : ENNReal.ofReal (p / 2) ≤ (bgrwKernel p ^ 1) s₁ {s₂} := by
    have h := bgrwKernel_one_addLeaf_jumpTo_ge hp0 hp1 s₁ hpos_nb₁
    rwa [hs₁_deg, Nat.cast_one, one_add_one_eq_two] at h
  have hne_w₂ : s.posNat ≠ s₁.freshVertex :=
    fun h ↦ s₁.freshVertex_not_mem_verts (h ▸ hpos_mem₁)
  have hne_p₁ : s.posNat ≠ s₁.posNat := by
    rw [hs₁_pos]; exact s.freshVertex_ne_posNat.symm
  have hnb_eq : s₂.neighborFinsetNat s₂.posNat = s.addLeafAtPos.neighborFinsetNat s.posNat := by
    ext v
    rw [hs₂_pos, hs₂_eq, s₁.addLeafAtPos.neighborFinsetNat_moveTo,
      BGRWState.mem_neighborFinsetNat, s₁.adjNat_addLeafAtPos,
      BGRWState.mem_neighborFinsetNat]
    simp only [hne_w₂, hne_p₁, false_and, or_false]
    rw [hs₁_eq, BGRWState.adjNat_moveTo]
  have hs₂_deg : s₂.degAtPos = s.degAtPos + 1 := by
    rw [BGRWState.degAtPos_def, BGRWState.degNat_def, hnb_eq, ← BGRWState.degNat_def,
      s.degNat_addLeafAtPos_posNat]
  refine ⟨s₂, hs₂_deg, ?_⟩
  exact (mul_le_mul' hp_step1 hp_step2).trans
    (Kernel.pow_apply_singleton_mul_le_pow_add_apply (bgrwKernel p) 1 1 s s₁)

private lemma measurableSet_rootDeg_eq (d : ℕ) :
    MeasurableSet {x : RootedTreeClass | rootDeg x = d} := by
  rw [show {x : RootedTreeClass | rootDeg x = d} =
      {x : RootedTreeClass | (rootDeg x : ℝ) = (d : ℝ)} by ext; simp [Nat.cast_inj]]
  exact (isClosed_eq isRLocal_rootDeg.continuous continuous_const).measurableSet

private lemma limitTreeMeasure_rootDeg_succ_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {d : ℕ} (hd : 0 < (limitTreeMeasure p : Measure RootedTreeClass) {x | rootDeg x = d}) :
    0 < (limitTreeMeasure p : Measure RootedTreeClass) {x | rootDeg x = d + 1} := by
  let P_p := (limitTreeMeasure p : Measure RootedTreeClass)
  let S_d : Set RootedTreeClass := {x | rootDeg x = d}
  let S_d1 : Set RootedTreeClass := {x | rootDeg x = d + 1}
  let c : ℝ≥0∞ := ENNReal.ofReal (p / (d + 1 : ℝ)) * ENNReal.ofReal (p / 2)
  have hc_pos : 0 < c :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hSd : MeasurableSet S_d := measurableSet_rootDeg_eq d
  have hSd1 : MeasurableSet S_d1 := measurableSet_rootDeg_eq (d + 1)
  have hinv := invariant_limitTreeMeasure hp0 hp1
  have hker_ge : ∀ x ∈ S_d, c ≤ (treeBGRWKernel p ^ 2) x S_d1 := fun x hx ↦ by
    let s := repBGRWState x
    have hs_deg : s.degAtPos = d := by
      rwa [← rootDeg_toTreeClass, repBGRWState_toTreeClass]
    obtain ⟨s₂, hs₂_deg, hprob⟩ := bgrwKernel_two_degAtPos_succ_ge hp0 hp1 s
    have hs₂_mem : s₂.toTreeClass ∈ S_d1 := by
      change rootDeg s₂.toTreeClass = d + 1
      rw [rootDeg_toTreeClass, hs₂_deg, hs_deg]
    rw [← bgrwKernel_pow_map_toTreeClass' p 2 x, Measure.map_apply measurable_toTreeClass hSd1]
    exact (hs_deg ▸ hprob).trans (measure_mono (singleton_subset_iff.mpr hs₂_mem))
  refine (ENNReal.mul_pos hc_pos.ne' hd.ne').trans_le ?_
  calc c * P_p S_d
      = ∫⁻ _ in S_d, c ∂P_p := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in S_d, (treeBGRWKernel p ^ 2) x S_d1 ∂P_p :=
          setLIntegral_mono' hSd fun x hx ↦ hker_ge x hx
    _ ≤ ∫⁻ x, (treeBGRWKernel p ^ 2) x S_d1 ∂P_p := setLIntegral_le_lintegral _ _
    _ = P_p S_d1 := by
          rw [← Measure.bind_apply hSd1 (Kernel.measurable _).aemeasurable, hinv.pow_comp 2]

/-- For every `0 < p ≤ 1`, there exists `d₀ : ℕ` such that `limitTreeMeasure p` assigns strictly
positive probability to `{x | rootDeg x = d₀ + k}` for **all** `k : ℕ`. -/
theorem limitTreeMeasure_real_rootDeg_eq_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ d₀ : ℕ, ∀ k : ℕ, 0 < (limitTreeMeasure p : Measure RootedTreeClass).real
      {x : RootedTreeClass | rootDeg x = d₀ + k} := by
  let P_p := (limitTreeMeasure p : Measure RootedTreeClass)
  obtain ⟨d₀, hd₀⟩ : ∃ d : ℕ, 0 < P_p {x : RootedTreeClass | rootDeg x = d} := by
    by_contra hzero
    push Not at hzero
    have h0 : P_p (⋃ d : ℕ, {x : RootedTreeClass | rootDeg x = d}) = 0 :=
      measure_iUnion_null fun d ↦ nonpos_iff_eq_zero.mp (hzero d)
    rw [show (⋃ d : ℕ, {x : RootedTreeClass | rootDeg x = d}) = Set.univ by
      ext x; simp, measure_univ] at h0
    exact one_ne_zero h0
  refine ⟨d₀, fun k ↦ ?_⟩
  have hpos : ∀ j : ℕ, 0 < P_p {x : RootedTreeClass | rootDeg x = d₀ + j} := fun j ↦ by
    induction j with
    | zero => simpa using hd₀
    | succ j ih =>
      rw [← Nat.add_assoc]
      exact limitTreeMeasure_rootDeg_succ_pos hp0 hp1 ih
  exact ENNReal.toReal_pos (hpos k).ne' (measure_ne_top P_p _)

private lemma tendsto_avoid_rootDeg_real_zero (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : IsPEscapable p μ) {d : ℕ}
    (hd_pos : 0 < (limitTreeMeasure p : Measure RootedTreeClass).real {x | rootDeg x = d}) :
    Tendsto (fun N : ℕ ↦
        (treeBGRWLaw μ p).real {ω : ℕ → RootedTreeClass | ∀ t ≤ N, rootDeg (ω t) ≠ d})
      atTop (𝓝 0) := by
  let φ : RootedTreeClass → ℝ := ({x : RootedTreeClass | rootDeg x = d}).indicator (fun _ ↦ 1)
  have hφ_loc : IsRLocal 1 φ := fun x ↦ by
    classical
    dsimp only [φ]
    rw [Set.indicator_apply, Set.indicator_apply]
    simp only [mem_ofPred_eq, rootDeg_treeBall_of_one_le le_rfl x]
  have hφ_bd : ∀ x, |φ x| ≤ 1 := fun x ↦ by
    classical
    dsimp only [φ]
    rw [Set.indicator_apply]
    split_ifs <;> norm_num
  have havg : limitLocalAvg p φ =
      (limitTreeMeasure p : Measure RootedTreeClass).real {x | rootDeg x = d} := by
    rw [← integral_limitTreeMeasure_eq_limitLocalAvg hp0 hp1 ⟨1, hφ_loc⟩ hφ_bd]
    simp only [φ, integral_indicator_const _ (measurableSet_rootDeg_eq d), smul_eq_mul, mul_one]
  have hconv := ae_empiricalMeasure_tendsto_of_isPEscapable μ hp0 hp1 hμ 1 hφ_loc hφ_bd
  rw [havg] at hconv
  let E : ℕ → Set (ℕ → RootedTreeClass) :=
    fun N ↦ {ω | ∀ t ≤ N, rootDeg (ω t) ≠ d}
  have hE_meas : ∀ N : ℕ, MeasurableSet (E N) := fun N ↦ by
    rw [show E N = ⋂ t ∈ Finset.range (N + 1),
        (fun ω : ℕ → RootedTreeClass ↦ ω t) ⁻¹' ({x : RootedTreeClass | rootDeg x = d}ᶜ) by
      ext ω; simp [E, Finset.mem_range]]
    exact Finset.measurableSet_biInter _ fun t _ ↦
      (measurableSet_rootDeg_eq d).compl.preimage (measurable_pi_apply t)
  have hE_anti : Antitone E := fun m n hmn ω hω t ht ↦ hω t (ht.trans hmn)
  have hE_inter : ⋂ N : ℕ, E N = {ω : ℕ → RootedTreeClass | ∀ t : ℕ, rootDeg (ω t) ≠ d} := by
    ext ω; simp only [E, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h t ↦ h t t le_rfl, fun h _ t _ ↦ h t⟩
  have hnull : (treeBGRWLaw μ p) (⋂ N : ℕ, E N) = 0 := by
    rw [hE_inter, show {ω : ℕ → RootedTreeClass | ∀ t : ℕ, rootDeg (ω t) ≠ d} =
        {ω : ℕ → RootedTreeClass | ¬ ∃ t : ℕ, rootDeg (ω t) = d} by
      ext ω; simp]
    refine ae_iff.mp ?_
    filter_upwards [hconv] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω.eventually (lt_mem_nhds hd_pos))
    have hpos_N : 0 < ∫ x, φ x ∂(empiricalMeasure N ω : Measure RootedTreeClass) := hN N le_rfl
    rw [empiricalMeasure_integral] at hpos_N
    have hsum_pos : 0 < ∑ t ∈ Finset.range (N + 1), φ (ω t) :=
      pos_of_mul_pos_right hpos_N (by positivity)
    have hex : ∃ t ∈ Finset.range (N + 1), 0 < φ (ω t) := by
      by_contra hno
      push Not at hno
      exact hsum_pos.not_ge (Finset.sum_nonpos hno)
    obtain ⟨t, _, ht⟩ := hex
    have hrt : rootDeg (ω t) = d := by
      by_contra hne
      have h0 : φ (ω t) = 0 := Set.indicator_of_notMem hne _
      linarith
    exact ⟨t, hrt⟩
  have hlim := tendsto_measure_iInter_atTop (fun N ↦ (hE_meas N).nullMeasurableSet) hE_anti
    ⟨0, measure_ne_top (treeBGRWLaw μ p) _⟩
  rw [hnull] at hlim
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  simpa [Measure.real, Function.comp_def, E] using h2

private lemma ae_diverges_from_visit_schedule (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ]
    {d₀ : ℕ} (N : ℕ → ℕ) (hN_ge : ∀ k : ℕ, k ≤ N k) {p : ℝ}
    (hsched : ∀ k : ℕ,
      (treeBGRWLaw μ p).real {ω : ℕ → RootedTreeClass | ∀ t ≤ N k, rootDeg (ω t) ≠ d₀ + k} ≤
        1 / ((k : ℝ) + 1) ^ 2) :
    let ψ : RootedTreeClass → ℝ := fun x ↦
      if d₀ ≤ rootDeg x then
        ((N (rootDeg x - d₀) : ℝ) + 1) * (((rootDeg x - d₀ : ℕ) : ℝ) + 1)
      else 0
    ∀ᵐ ω ∂(treeBGRWLaw μ p), ∀ c : ℝ,
      ¬ Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        atTop (𝓝 c) := by
  intro ψ
  have hψ_nonneg : ∀ x : RootedTreeClass, 0 ≤ ψ x := fun x ↦ by
    dsimp only [ψ]; split_ifs <;> positivity
  let E : ℕ → Set (ℕ → RootedTreeClass) :=
    fun k ↦ {ω | ∀ t ≤ N k, rootDeg (ω t) ≠ d₀ + k}
  let f : ℕ → ℝ≥0 := fun k ↦ ⟨1 / ((k : ℝ) + 1) ^ 2, by positivity⟩
  have hf_sum : Summable f := by
    rw [← NNReal.summable_coe]
    have hnat : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective Nat.succ_injective
    refine hnat.congr fun k ↦ ?_
    dsimp only [f]
    push_cast
    rfl
  have hE_sum : ∑' k : ℕ, (treeBGRWLaw μ p) (E k) ≠ ⊤ := by
    have hle : ∑' k : ℕ, (treeBGRWLaw μ p) (E k) ≤ ∑' k : ℕ, (f k : ℝ≥0∞) :=
      tsum_le_tsum fun k ↦ by
        have h1 := ENNReal.ofReal_le_ofReal (hsched k)
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
        exact h1.trans_eq (ENNReal.ofReal_coe_nnreal (p := f k))
    exact ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.mpr hf_sum) hle
  filter_upwards [ae_eventually_notMem hE_sum] with ω hω c hc
  obtain ⟨K, hK⟩ := eventually_atTop.mp hω
  have hN_top : Tendsto N atTop atTop := tendsto_atTop_mono hN_ge tendsto_id
  have hsub : Tendsto (fun k : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure (N k) ω : Measure RootedTreeClass))
      atTop (𝓝 c) := hc.comp hN_top
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hsub.eventually (gt_mem_nhds (lt_add_one c)))
  let k : ℕ := max K (Nat.ceil (max c 0) + 1)
  have hk_K : K ≤ k := le_max_left _ _
  have hk_M : M ≤ max M k := le_max_left _ _
  have h_all : max M k ≥ K := hk_K.trans (le_max_right _ _)
  have h_not : ω ∉ E (max M k) := hK (max M k) h_all
  simp only [E, mem_ofPred_eq, not_forall, Classical.not_not] at h_not
  obtain ⟨t, ht_le, ht_deg⟩ := h_not
  have hψ_t : ψ (ω t) = ((N (max M k) : ℝ) + 1) * ((max M k : ℕ) + 1 : ℝ) := by
    dsimp only [ψ]
    rw [ite_eq_left (by omega : d₀ ≤ rootDeg (ω t)), ht_deg, Nat.add_sub_cancel_left]
  have hsingle : ((N (max M k) : ℝ) + 1) * ((max M k : ℕ) + 1 : ℝ) ≤
      ∑ s ∈ Finset.range (N (max M k) + 1), ψ (ω s) := by
    rw [← hψ_t]
    exact Finset.single_le_sum (fun s _ ↦ hψ_nonneg (ω s))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht_le))
  have hdiv : ((max M k : ℕ) + 1 : ℝ) ≤
      ∫ x, ψ x ∂(empiricalMeasure (N (max M k)) ω : Measure RootedTreeClass) := by
    rw [empiricalMeasure_integral]
    have hpos_N : (0 : ℝ) < (N (max M k) : ℝ) + 1 := by positivity
    calc ((max M k : ℕ) + 1 : ℝ)
        = ((N (max M k) : ℝ) + 1)⁻¹ * (((N (max M k) : ℝ) + 1) * ((max M k : ℕ) + 1 : ℝ)) := by
          field_simp
      _ ≤ ((N (max M k) : ℝ) + 1)⁻¹ * ∑ s ∈ Finset.range (N (max M k) + 1), ψ (ω s) :=
          mul_le_mul_of_nonneg_left hsingle (by positivity)
  have hlt := hM (max M k) hk_M
  have hc_le : c + 1 ≤ ((max M k : ℕ) + 1 : ℝ) := by
    have hk_ceil : Nat.ceil (max c 0) + 1 ≤ max M k :=
      (le_max_right K _).trans (le_max_right M k)
    have h1 : c ≤ (Nat.ceil (max c 0) : ℝ) := (le_max_left c 0).trans (Nat.le_ceil _)
    have h2 : (Nat.ceil (max c 0) + 1 : ℝ) ≤ ((max M k : ℕ) : ℝ) := by exact_mod_cast hk_ceil
    linarith
  linarith

private lemma measurableSet_exists_tendsto_real {α : Type*} [MeasurableSpace α]
    (F : ℕ → α → ℝ) (hF : ∀ n : ℕ, Measurable (F n)) :
    MeasurableSet {a : α | ∃ c : ℝ, Tendsto (fun n : ℕ ↦ F n a) atTop (𝓝 c)} := by
  have heq : {a : α | ∃ c : ℝ, Tendsto (fun n : ℕ ↦ F n a) atTop (𝓝 c)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N,
        {a : α | |F m a - F n a| < 1 / ((k : ℝ) + 1)} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    refine ⟨fun ⟨c, hc⟩ k ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, fun m hm n hn ↦ by simpa [Real.dist_eq] using hN m hm n hn⟩
    · have hcauchy : CauchySeq (fun n : ℕ ↦ F n a) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := h k
        exact ⟨N, fun m hm n hn ↦ by
          simpa [Real.dist_eq] using (hN m hm n hn).trans hk⟩
      exact cauchySeq_tendsto_of_complete hcauchy
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact ((hF m).sub (hF n)).norm measurableSet_Iio

/-- **Erratum #1 witness (`finiteinfinite.tex:87`, Theorem 6.1 `\label{thm:rfuncthm}` missing
boundedness on `ψ`)**: for every `0 < p ≤ 1`, there exists a nonnegative `1`-local function
`ψ : RootedTreeClass → ℝ` whose empirical averages `P̂_n ψ` fail to converge to any real limit
almost surely under both `limitTreeMeasure p` (`P_p`) and
`Measure.dirac (pathBGRWState 0).toTreeClass` (as well as `bgrwStateLaw (pathBGRWState 0) p`). -/
theorem exists_rLocal_unbounded_diverges {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ ψ : RootedTreeClass → ℝ, IsRLocal 1 ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      (∀ᵐ ω ∂(treeBGRWLaw (limitTreeMeasure p : Measure RootedTreeClass) p), ∀ c : ℝ,
        ¬ Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
          atTop (𝓝 c)) ∧
      (∀ᵐ ω ∂(treeBGRWLaw (Measure.dirac (pathBGRWState 0).toTreeClass) p), ∀ c : ℝ,
        ¬ Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
          atTop (𝓝 c)) ∧
      (∀ᵐ ω ∂(bgrwStateLaw (pathBGRWState 0) p), ∀ c : ℝ,
        ¬ Tendsto (fun n : ℕ ↦
          ∫ x, ψ x ∂(empiricalMeasure n (fun t ↦ (ω t).toTreeClass) : Measure RootedTreeClass))
          atTop (𝓝 c)) := by
  obtain ⟨d₀, hd₀_pos⟩ := limitTreeMeasure_real_rootDeg_eq_pos hp0 hp1
  let μ₁ := (limitTreeMeasure p : Measure RootedTreeClass)
  let μ₂ := Measure.dirac (pathBGRWState 0).toTreeClass
  have hμ₁_esc : IsPEscapable p μ₁ := isPEscapable_limitTreeMeasure hp0 hp1
  have hμ₂_esc : IsPEscapable p μ₂ :=
    isPEscapable_of_isFiniteBGRW hp0 hp1 (isFiniteBGRW_pathBGRWState 0)
  have hex_N : ∀ k : ℕ, ∃ N : ℕ, k ≤ N ∧
      (treeBGRWLaw μ₁ p).real {ω : ℕ → RootedTreeClass | ∀ t ≤ N, rootDeg (ω t) ≠ d₀ + k} ≤
        1 / ((k : ℝ) + 1) ^ 2 ∧
      (treeBGRWLaw μ₂ p).real {ω : ℕ → RootedTreeClass | ∀ t ≤ N, rootDeg (ω t) ≠ d₀ + k} ≤
        1 / ((k : ℝ) + 1) ^ 2 := fun k ↦ by
    have ht1 := tendsto_avoid_rootDeg_real_zero μ₁ hp0 hp1 hμ₁_esc (hd₀_pos k)
    have ht2 := tendsto_avoid_rootDeg_real_zero μ₂ hp0 hp1 hμ₂_esc (hd₀_pos k)
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) ^ 2 := by positivity
    obtain ⟨N, hN1, hN2, hN3⟩ := ((eventually_ge_atTop k).and
      ((ht1.eventually (gt_mem_nhds hε)).and (ht2.eventually (gt_mem_nhds hε)))).exists
    exact ⟨N, hN1, hN2.le, hN3.le⟩
  choose N hN_ge hN_μ₁ hN_μ₂ using hex_N
  let ψ : RootedTreeClass → ℝ := fun x ↦
    if d₀ ≤ rootDeg x then
      ((N (rootDeg x - d₀) : ℝ) + 1) * (((rootDeg x - d₀ : ℕ) : ℝ) + 1)
    else 0
  have hψ_loc : IsRLocal 1 ψ := fun x ↦ by
    dsimp only [ψ]
    rw [rootDeg_treeBall_of_one_le le_rfl x]
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x ↦ by dsimp only [ψ]; split_ifs <;> positivity
  have hdiv₁ := ae_diverges_from_visit_schedule μ₁ N hN_ge hN_μ₁
  have hdiv₂ := ae_diverges_from_visit_schedule μ₂ N hN_ge hN_μ₂
  have hdiv_bgrw : ∀ᵐ ω ∂(bgrwStateLaw (pathBGRWState 0) p), ∀ c : ℝ,
      ¬ Tendsto (fun n : ℕ ↦
        ∫ x, ψ x ∂(empiricalMeasure n (fun t ↦ (ω t).toTreeClass) : Measure RootedTreeClass))
        atTop (𝓝 c) := by
    let M : (ℕ → BGRWState) → (ℕ → RootedTreeClass) := fun ω t ↦ (ω t).toTreeClass
    have hM : Measurable M := measurable_pi_iff.mpr fun t ↦
      measurable_toTreeClass.comp (measurable_pi_apply t)
    have hm_set : MeasurableSet {η : ℕ → RootedTreeClass | ∀ c : ℝ,
        ¬ Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n η : Measure RootedTreeClass))
          atTop (𝓝 c)} := by
      have heq : {η : ℕ → RootedTreeClass | ∀ c : ℝ,
          ¬ Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n η : Measure RootedTreeClass))
            atTop (𝓝 c)} =
          {η : ℕ → RootedTreeClass | ∃ x : ℝ,
            Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n η : Measure RootedTreeClass))
              atTop (𝓝 x)}ᶜ := by ext η; simp
      rw [heq]
      exact (measurableSet_exists_tendsto_real _ fun n ↦
        measurable_integral_empiricalMeasure n hψ_loc.measurable).compl
    rw [← bgrwStateLaw_map_toTreeClass (pathBGRWState 0) p] at hdiv₂
    exact (ae_map_iff hM.aemeasurable hm_set).mp hdiv₂
  exact ⟨ψ, hψ_loc, hψ_nn, hdiv₁, hdiv₂, hdiv_bgrw⟩

/-- Direct refutation of the literal un-bounded statement in `finiteinfinite.tex:87`
(`\label{thm:rfuncthm}`). -/
theorem not_thm_rfuncthm_without_boundedness {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ ψ : RootedTreeClass → ℝ, IsRLocal r ψ ∧
      ¬ ∃ c : ℝ, ∀ (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ],
        IsPEscapable p μ → ∀ᵐ ω ∂(treeBGRWLaw μ p),
          Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
            atTop (𝓝 c) := by
  obtain ⟨ψ, hψ_loc, _, hdiv₁, -, -⟩ := exists_rLocal_unbounded_diverges hp0 hp1
  refine ⟨1, le_rfl, ψ, hψ_loc, fun ⟨c, hc⟩ ↦ ?_⟩
  have hc₁ := hc (limitTreeMeasure p : Measure RootedTreeClass)
    (isPEscapable_limitTreeMeasure hp0 hp1)
  obtain ⟨ω, hdiv, hconv⟩ := (hdiv₁.and hc₁).exists
  exact hdiv c hconv

end UnboundedLocalErratum

/-! ### 2. Witnesses for Errata #2–#4 (`Example 6.1`, `Lemma 6.4(b)`, `Theorems 7.2 / 1.3`) -/

section OtherErrataWitnesses

/-- **Erratum #2 witness (`finiteinfinite.tex:148`, Example 6.1 `\label{ex:hardtree}`)**:
taking `g(h) = 2 ^ h > 0` gives `∑ 1 / g(h) < ∞` while `τ_1 = 0` identically (`ℙ(τ_1 = ⊤) = 0`),
so `ℓ = 1` does not satisfy `ℙ(τ_ℓ = +∞) > 0` without assuming `g(0) ≥ 2` or taking `ℓ` large. -/
theorem errata_hard_tree_tauPath_one_zero (p : ℝ) :
    ∃ g : ℕ → ℕ, (∀ h : ℕ, 0 < g h) ∧ Summable (fun h : ℕ ↦ (1 : ℝ) / (g h : ℝ)) ∧
      (treeBGRWLaw (Measure.dirac (hardBGRWState g).toTreeClass) p).real
        {ω | tauPath 1 ω = ⊤} = 0 :=
  exists_hardBGRWState_tauPath_one_eq_top_real_zero p

/-- **Erratum #3 witness (`finiteinfinite.tex:253`, Lemma 6.4(b) `\label{lemma:samelimit}`)**:
at `n = 1, r = 2` on the finite 4-vertex star `star3BGRWState` with bounded `2`-local
`star3TestFun` (`‖ψ‖_∞ = 1`), the empirical-mean difference with `(Q*, v_0)` equals `2` while the
unrepaired `τ_{2r} ∧ n` right-hand side is at most `1 < 2` for every `p : ℝ`. -/
theorem errata_samelimit_unrepaired_star3 (p : ℝ) :
    IsFiniteBGRW star3BGRWState ∧ IsRLocal 2 star3TestFun ∧ (∀ x, |star3TestFun x| ≤ 1) ∧
      (|∫ ω, (∫ x, star3TestFun x ∂(empiricalMeasure 1 ω : Measure RootedTreeClass))
            ∂treeBGRWLaw (Measure.dirac star3BGRWState.toTreeClass) p -
          ∫ ω, (∫ x, star3TestFun x ∂(empiricalMeasure 1 ω : Measure RootedTreeClass))
            ∂treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p| = 2) ∧
      (2 * 1 * rayHitProb p 2 1 +
          2 * 1 * (∫ ω, (tauPathMin 4 1 ω : ℝ)
            ∂treeBGRWLaw (Measure.dirac star3BGRWState.toTreeClass) p) / ((1 : ℝ) + 1) ≤ 1) :=
  ⟨isFiniteBGRW_star3BGRWState, isRLocal_star3TestFun, abs_star3TestFun_le_one,
    (samelimit_unrepaired_rhs_lt_lhs_star3 p).1, (samelimit_unrepaired_rhs_lt_lhs_star3 p).2⟩

/-- **Erratum #4a witness (`localweak.tex:75–76`, Theorem 7.2 `\label{thm:oneended2}`)**:
`pathTreeClass 1` is a finite rooted tree of diameter `1 ≤ 2` and height `1`, yet
`limitTreeMeasure p` assigns mass `0` to `{x | treeBall 2 x = pathTreeClass 1}` for all
`0 < p ≤ 1`. -/
theorem errata_limitTreeMeasure_diameter_le_two_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsFiniteTree (pathTreeClass 1) ∧ treeDiameter (pathTreeClass 1) ≤ 2 ∧
      treeHeight (pathTreeClass 1) = 1 ∧
      (limitTreeMeasure p : Measure RootedTreeClass)
        {x : RootedTreeClass | treeBall 2 x = pathTreeClass 1} = 0 ∧
      (limitTreeMeasure p : Measure RootedTreeClass).real
        {x : RootedTreeClass | treeBall 2 x = pathTreeClass 1} = 0 :=
  errata_diameter_le_two_treeBall_zero hp0 hp1 (limitTreeMeasure p : Measure RootedTreeClass)
    (invariant_limitTreeMeasure hp0 hp1)

/-- **Erratum #4b witness (`intro.tex:43–44`, `localweak.tex:75–76`, `p = 1`)**:
`midPath6Class` (`(Q_6, 3)`) is a finite rooted tree of exact height `3`, yet `limitTreeMeasure 1`
assigns mass `0` to `{x | treeBall 3 x = midPath6Class}`. -/
theorem errata_limitTreeMeasure_p_eq_one_midPath6Class_zero :
    IsFiniteTree midPath6Class ∧ treeHeight midPath6Class = 3 ∧ treeDiameter midPath6Class = 6 ∧
      (limitTreeMeasure 1 : Measure RootedTreeClass)
        {x : RootedTreeClass | treeBall 3 x = midPath6Class} = 0 ∧
      (limitTreeMeasure 1 : Measure RootedTreeClass).real
        {x : RootedTreeClass | treeBall 3 x = midPath6Class} = 0 :=
  errata_p_eq_one_midPath6Class_zero (limitTreeMeasure 1 : Measure RootedTreeClass)
    (invariant_limitTreeMeasure zero_lt_one le_rfl)

end OtherErrataWitnesses

end Papers.arxiv_1709_10506
