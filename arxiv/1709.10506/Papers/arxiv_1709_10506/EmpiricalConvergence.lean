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

public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_1709_10506.LocalFunctionsAndSpeed

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Process.MarkovChain

/-!
# Weak Convergence of Empirical Measures and Invariant Limit Law (`P_p`)

Formalizes (under standard Lean axioms) Theorem 7.1 (`\label{thm:convergence}`), equation
`\label{eq:escapablestationary}`, Fact 7.1 (`\label{fact:bl}`), uniqueness and `p`-escapability
of `P_p`, necessity of `p`-escapability (`localweak.tex:79`), and Theorem 1.2
(`\label{thm:localweak}`) of `arXiv:1709.10506`:

1. **Limit law `limitTreeMeasure p` (`P_p`)**: constructed from the 2-vertex path seed
   `pathOneState := pathBGRWState 1`, with `∫ ψ dP_p = limitLocalAvg p ψ` for every bounded local
   function `ψ` (`integral_limitTreeMeasure_eq_limitLocalAvg`) and uniform `maxBallDeg` tail bound
   `\label{eq:escapablestationary}` (`limitTreeMeasure_maxBallDeg_ge_le`).
2. **Convergence (`Theorem 7.1`, `\label{thm:convergence}`)**: for every `p`-escapable probability
   measure `μ`, `cesaroMeasure μ p n → limitTreeMeasure p` and `empiricalMeasure n ω →
   limitTreeMeasure p` `treeBGRWLaw μ p`-almost surely.
3. **Stationarity (`Fact 7.1`), `p`-escapability, uniqueness, and necessity**:
   `fact_treeBGRWKernel_bounded_lipschitz`, `invariant_limitTreeMeasure`,
   `isPEscapable_limitTreeMeasure`, `eq_limitTreeMeasure_of_isPEscapable_of_invariant`,
   `limitTreeMeasure_real_treeBall_eq_pathTreeClass_pos`, and
   `isPEscapable_of_ae_tendsto_empiricalMeasure_limitTreeMeasure`.
4. **Local weak convergence of `r`-balls (`Theorem 1.2`, `\label{thm:localweak}`)**:
   `ae_tendsto_empirical_treeBall_eq_ofFiniteTree` and `exists_limitTreeMeasure_localWeak`.

## Source correspondence

- `localweak.tex` (`arXiv:1709.10506`, §7 & §7.1, lines 66–120):
  Theorem 7.1 (`\label{thm:convergence}`), equation `\label{eq:escapablestationary}`, Fact 7.1
  (`\label{fact:bl}`), uniqueness/escapability/necessity remarks.
- `intro.tex` (`arXiv:1709.10506`, §1.1, lines 36–37):
  Theorem 1.2 (`\label{thm:localweak}`).
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Two-Vertex Seed and Existence of the Limiting Law `P_p` -/

section LimitConstruction

/-- Canonical `2`-vertex finite path state `(Q_1, 1)` used as a seed for `limitTreeMeasure p`. -/
noncomputable def pathOneState : BGRWState := pathBGRWState 1

/-- Definitional expansion of `pathOneState`. -/
theorem pathOneState_def : pathOneState = pathBGRWState 1 := by rfl

/-- Initial probability measure `δ_{[Q_1, 1]}` on `RootedTreeClass`. -/
noncomputable def pathOneProb : ProbabilityMeasure RootedTreeClass :=
  ⟨Measure.dirac pathOneState.toTreeClass, inferInstance⟩

/-- Definitional expansion of `(pathOneProb : Measure RootedTreeClass)`. -/
theorem pathOneProb_coe :
    (pathOneProb : Measure RootedTreeClass) = Measure.dirac pathOneState.toTreeClass := by rfl

/-- Quotient rooted tree class of `pathOneState` is `pathTreeClass 1`. -/
theorem pathOneState_toTreeClass : pathOneState.toTreeClass = pathTreeClass 1 :=
  pathBGRWState_toTreeClass 1

/-- `pathOneState` is a finite BGRW state. -/
theorem isFiniteBGRW_pathOneState : IsFiniteBGRW pathOneState :=
  isFiniteBGRW_pathBGRWState 1

/-- Vertex count of `pathOneState` equals `2`. -/
theorem verts_ncard_pathOneState : pathOneState.verts.ncard = 2 := by
  have hset : pathOneState.verts = ({0, 1} : Finset ℕ) := by
    ext k
    simp only [pathOneState, verts_pathBGRWState, mem_ofPred_eq, Finset.coe_insert,
      Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    omega
  rw [hset, Set.ncard_coe_finset]
  decide

/-- Every vertex in `pathOneState` has degree at most `1`. -/
theorem maxDeg_pathOneState_le_one : pathOneState.maxDeg ≤ 1 := by
  rw [pathOneState.maxDeg_le_iff isFiniteBGRW_pathOneState]
  intro u hu
  rw [pathOneState_def, verts_pathBGRWState] at hu
  simp only [mem_ofPred_eq] at hu
  have hsub : pathOneState.neighborFinsetNat u ⊆ {1 - u} := by
    intro v hv
    rw [BGRWState.mem_neighborFinsetNat, pathOneState_def, adjNat_pathBGRWState] at hv
    simp only [Finset.mem_singleton]
    omega
  rw [BGRWState.degNat_def]
  exact (Finset.card_le_card hsub).trans (by simp)

/-- `pathOneProb` is `p`-escapable for every `0 < p ≤ 1`. -/
theorem isPEscapable_pathOneProb {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsPEscapable p (pathOneProb : Measure RootedTreeClass) :=
  isPEscapable_of_isFiniteBGRW hp0 hp1 isFiniteBGRW_pathOneState

private lemma pathOne_sum_rootDeg_ge_le {p₀ p : ℝ} (hp₀ : 0 < p₀)
    (hp_ge : p₀ ≤ p) (hp1 : p ≤ 1) :
    ∃ C₀ α : ℝ, 0 < C₀ ∧ 0 < α ∧ ∀ n ≥ 1, ∀ k ≥ 1,
      ∑ t ∈ Finset.range (n + 1),
          (treeBGRWLaw (pathOneProb : Measure RootedTreeClass) p).real {ω | k ≤ rootDeg (ω t)} ≤
        (C₀ * Real.exp (2 * α)) * ((n : ℝ) + 2) * Real.exp (-α * (k : ℝ)) := by
  obtain ⟨C₀, α, hC₀, hα, hdeg⟩ := exists_sum_rootDeg_ge_le_uniform hp₀
  refine ⟨C₀, α, hC₀, hα, fun n hn k hk ↦ ?_⟩
  have h1 := hdeg hp_ge hp1 pathOneState isFiniteBGRW_pathOneState hn hk
  rw [verts_ncard_pathOneState] at h1
  have hmax : (pathOneState.maxDeg : ℝ) ≤ 2 := by
    exact_mod_cast (maxDeg_pathOneState_le_one.trans (by omega : 1 ≤ 2))
  have hexp_le : Real.exp (α * ((pathOneState.maxDeg : ℝ) - (k : ℝ))) ≤
      Real.exp (2 * α) * Real.exp (-α * (k : ℝ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [pathOneProb_coe]
  refine h1.trans ?_
  calc C₀ * ((n : ℝ) + ((2 : ℕ) : ℝ)) * Real.exp (α * ((pathOneState.maxDeg : ℝ) - (k : ℝ)))
      ≤ C₀ * ((n : ℝ) + 2) * (Real.exp (2 * α) * Real.exp (-α * (k : ℝ))) := by
        push_cast
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (C₀ * Real.exp (2 * α)) * ((n : ℝ) + 2) * Real.exp (-α * (k : ℝ)) := by ring

private def bounded_local_to_bcf {ψ : RootedTreeClass → ℝ} (hψ : IsLocalFunction ψ)
    {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) : BoundedContinuousFunction RootedTreeClass ℝ where
  toFun := ψ
  continuous_toFun := hψ.continuous
  map_bounded' := ⟨2 * max B 0, fun x y ↦ by
    rw [Real.dist_eq]
    have hx : |ψ x| ≤ max B 0 := (hB x).trans (le_max_left B 0)
    have hy : |ψ y| ≤ max B 0 := (hB y).trans (le_max_left B 0)
    exact (abs_sub _ _).trans (by linarith)⟩

/-- Uniqueness and existence of the weak limit of `cesaroMeasure pathOneProb p` for `0 < p ≤ 1`. -/
theorem exists_cesaroMeasure_pathOne_tendsto {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃! P : ProbabilityMeasure RootedTreeClass,
      Tendsto (cesaroMeasure pathOneProb p) atTop (𝓝 P) := by
  obtain ⟨C₀, α, hC₀, hα, hdeg⟩ := pathOne_sum_rootDeg_ge_le hp0 le_rfl hp1
  have htight : IsTightMeasureSet
      (Set.range (fun n : ℕ ↦ (cesaroMeasure pathOneProb p n : Measure RootedTreeClass))) :=
    isTightMeasureSet_cesaroMeasure hp0.le hp1 pathOneProb (by positivity) hα (by positivity) hdeg
  obtain ⟨𝒮, _, h𝒮_loc, _, h𝒮_crit⟩ := exists_countable_bounded_local_convergence_criterion
  exact (h𝒮_crit (cesaroMeasure pathOneProb p) htight).1 fun g hg ↦
    ⟨limitLocalAvg p g, tendsto_cesaroMeasure_integral_of_isPEscapable pathOneProb hp0 hp1
      (isPEscapable_pathOneProb hp0 hp1) (h𝒮_loc g hg).2 (h𝒮_loc g hg).1⟩

/-- Limiting stationary probability measure `P_p` on `RootedTreeClass` (`𝒯_*`) for `0 < p ≤ 1`
(defaulting to `pathOneProb` outside `(0, 1]`). -/
noncomputable def limitTreeMeasure (p : ℝ) : ProbabilityMeasure RootedTreeClass :=
  @dite _ (0 < p ∧ p ≤ 1) (Classical.dec _)
    (fun h ↦ (exists_cesaroMeasure_pathOne_tendsto h.1 h.2).exists.choose)
    (fun _ ↦ pathOneProb)

/-- Definitional expansion of `limitTreeMeasure`. -/
theorem limitTreeMeasure_def (p : ℝ) :
    limitTreeMeasure p =
      @dite _ (0 < p ∧ p ≤ 1) (Classical.dec _)
        (fun h ↦ (exists_cesaroMeasure_pathOne_tendsto h.1 h.2).exists.choose)
        (fun _ ↦ pathOneProb) := by rfl

/-- For `0 < p ≤ 1`, `cesaroMeasure pathOneProb p n` converges weakly to `limitTreeMeasure p`. -/
theorem tendsto_cesaroMeasure_pathOne_limitTreeMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Tendsto (cesaroMeasure pathOneProb p) atTop (𝓝 (limitTreeMeasure p)) := by
  have hp : 0 < p ∧ p ≤ 1 := ⟨hp0, hp1⟩
  rw [limitTreeMeasure_def, dite_eq_left hp]
  exact (exists_cesaroMeasure_pathOne_tendsto hp0 hp1).exists.choose_spec

/-- For every `0 < p ≤ 1` and every bounded local function `ψ`,
`∫ x, ψ x ∂(limitTreeMeasure p) = limitLocalAvg p ψ`. -/
theorem integral_limitTreeMeasure_eq_limitLocalAvg {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {ψ : RootedTreeClass → ℝ} (hψ : IsLocalFunction ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    ∫ x, ψ x ∂(limitTreeMeasure p : Measure RootedTreeClass) = limitLocalAvg p ψ := by
  have htend1 : Tendsto
      (fun n : ℕ ↦ ∫ x, ψ x ∂(cesaroMeasure pathOneProb p n : Measure RootedTreeClass))
      atTop (𝓝 (∫ x, ψ x ∂(limitTreeMeasure p : Measure RootedTreeClass))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_cesaroMeasure_pathOne_limitTreeMeasure hp0 hp1) (bounded_local_to_bcf hψ hB)
  have htend2 : Tendsto
      (fun n : ℕ ↦ ∫ x, ψ x ∂(cesaroMeasure pathOneProb p n : Measure RootedTreeClass))
      atTop (𝓝 (limitLocalAvg p ψ)) :=
    tendsto_cesaroMeasure_integral_of_isPEscapable pathOneProb hp0 hp1
      (isPEscapable_pathOneProb hp0 hp1) hψ hB
  exact tendsto_nhds_unique htend1 htend2

end LimitConstruction

/-! ### 2. Uniform Ball-Degree Tail Estimate (`\label{eq:escapablestationary}`) and `Theorem 7.1` -/

section Theorem71Convergence

private noncomputable def maxBallDegGeInd (r k : ℕ) (x : RootedTreeClass) : ℝ :=
  if k ≤ maxBallDeg r x then 1 else 0

private lemma isRLocal_maxBallDegGeInd (r k : ℕ) : IsRLocal (r + 1) (maxBallDegGeInd r k) :=
  fun x ↦ by simp only [maxBallDegGeInd, maxBallDeg_treeBall_succ r x]

private lemma abs_maxBallDegGeInd_le_one (r k : ℕ) (x : RootedTreeClass) :
    |maxBallDegGeInd r k x| ≤ 1 := by
  rw [maxBallDegGeInd]; split_ifs <;> norm_num

private lemma measurableSet_maxBallDeg_ge (r k : ℕ) :
    MeasurableSet {x : RootedTreeClass | k ≤ maxBallDeg r x} := by
  have heq : {x : RootedTreeClass | k ≤ maxBallDeg r x} = {x | maxBallDegGeInd r k x = 1} := by
    ext x; simp [maxBallDegGeInd]
  rw [heq]
  exact (isClosed_eq (isRLocal_maxBallDegGeInd r k).continuous continuous_const).measurableSet

private lemma integral_maxBallDegGeInd_eq_real (μ : Measure RootedTreeClass)
    (r k : ℕ) :
    ∫ x, maxBallDegGeInd r k x ∂μ = μ.real {x : RootedTreeClass | k ≤ maxBallDeg r x} := by
  have heq : maxBallDegGeInd r k =
      ({x : RootedTreeClass | k ≤ maxBallDeg r x}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; simp [maxBallDegGeInd, Set.indicator_apply]
  rw [heq, integral_indicator_const _ (measurableSet_maxBallDeg_ge r k), smul_eq_mul, mul_one]

/-- **Equation `\label{eq:escapablestationary}` (`localweak.tex:67`)**: for `0 < p₀ ≤ p ≤ 1`,
`limitTreeMeasure p` satisfies the quantitative `maxBallDeg r` tail bound with constants
`C, α > 0` depending only on `p₀`. -/
theorem limitTreeMeasure_maxBallDeg_ge_le {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 → ∀ {r k : ℕ}, 1 ≤ r → 1 ≤ k →
      (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ maxBallDeg r x} ≤
        C * ((((k : ℝ) + 1) ^ (r + 1) - 1) / (k : ℝ)) * Real.exp (α * (2 - (k : ℝ))) := by
  obtain ⟨C₀, α, hC₀, hα, hdeg_unif⟩ := exists_sum_rootDeg_ge_le_uniform hp₀
  refine ⟨C₀, α, hC₀, hα, fun {p} hp_ge hp1 {r k} hr hk ↦ ?_⟩
  have hp0 : 0 < p := hp₀.trans_le hp_ge
  have hdeg : ∀ n ≥ 1, ∀ j ≥ 1,
      ∑ t ∈ Finset.range (n + 1),
          (treeBGRWLaw (pathOneProb : Measure RootedTreeClass) p).real {ω | j ≤ rootDeg (ω t)} ≤
        (C₀ * Real.exp (2 * α)) * ((n : ℝ) + 2) * Real.exp (-α * (j : ℝ)) := by
    intro n hn j hj
    have h1 := hdeg_unif hp_ge hp1 pathOneState isFiniteBGRW_pathOneState hn hj
    rw [verts_ncard_pathOneState] at h1
    have hmax : (pathOneState.maxDeg : ℝ) ≤ 2 := by
      exact_mod_cast (maxDeg_pathOneState_le_one.trans (by omega : 1 ≤ 2))
    have hexp_le : Real.exp (α * ((pathOneState.maxDeg : ℝ) - (j : ℝ))) ≤
        Real.exp (2 * α) * Real.exp (-α * (j : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    rw [pathOneProb_coe]
    refine h1.trans ?_
    calc C₀ * ((n : ℝ) + ((2 : ℕ) : ℝ)) * Real.exp (α * ((pathOneState.maxDeg : ℝ) - (j : ℝ)))
        ≤ C₀ * ((n : ℝ) + 2) * (Real.exp (2 * α) * Real.exp (-α * (j : ℝ))) := by
          push_cast; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (C₀ * Real.exp (2 * α)) * ((n : ℝ) + 2) * Real.exp (-α * (j : ℝ)) := by ring
  let A : ℝ := C₀ * Real.exp (2 * α) * ((((k : ℝ) + 1) ^ (r + 1) - 1) / (k : ℝ)) *
    Real.exp (-α * (k : ℝ))
  have hbound : ∀ n : ℕ,
      (cesaroMeasure pathOneProb p n : Measure RootedTreeClass).real {x | k ≤ maxBallDeg r x} ≤
        (((n : ℝ) + 2 + (r : ℝ)) / ((n : ℝ) + 1)) * A := fun n ↦ by
    have hq := cesaroMeasure_maxBallDeg_ge_le hp0.le hp1 pathOneProb (by positivity) hdeg hr hk n
    refine hq.trans_eq ?_
    dsimp only [A]; ring
  let φ := bounded_local_to_bcf ⟨r + 1, isRLocal_maxBallDegGeInd r k⟩
    (abs_maxBallDegGeInd_le_one r k)
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦
        (cesaroMeasure pathOneProb p n : Measure RootedTreeClass).real {x | k ≤ maxBallDeg r x})
      atTop (𝓝 ((limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ maxBallDeg r x})) := by
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_cesaroMeasure_pathOne_limitTreeMeasure hp0 hp1) φ
    simpa only [φ, bounded_local_to_bcf, BoundedContinuousFunction.coe_mk,
      integral_maxBallDegGeInd_eq_real] using h1
  have hlim_rat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2 + (r : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hrew : ∀ n : ℕ, ((n : ℝ) + 2 + (r : ℝ)) / ((n : ℝ) + 1) =
        1 + (1 + (r : ℝ)) * (((n : ℝ) + 1)⁻¹) := fun n ↦ by
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    simp_rw [hrew]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := 1 + (r : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat)
  have hlim_rhs : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2 + (r : ℝ)) / ((n : ℝ) + 1)) * A)
      atTop (𝓝 (1 * A)) := hlim_rat.mul tendsto_const_nhds
  have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hbound)
  rw [one_mul] at hle
  refine hle.trans_eq ?_
  dsimp only [A]
  rw [show α * (2 - (k : ℝ)) = 2 * α + (-α * (k : ℝ)) by ring, Real.exp_add]
  ring

private lemma pow_exp_neg_tendsto_zero' {α : ℝ} (hα : 0 < α) (m : ℕ) :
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

private lemma tendsto_limitTreeMeasure_maxBallDeg_ge_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (r : ℕ) :
    Tendsto
      (fun k : ℕ ↦ (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ maxBallDeg r x})
      atTop (𝓝 0) := by
  obtain ⟨C, α, hC, hα, htail⟩ := limitTreeMeasure_maxBallDeg_ge_le hp0
  let R := max r 1; have hR : 1 ≤ R := le_max_right r 1; have hrR : r ≤ R := le_max_left r 1
  let B : ℕ → ℝ := fun k ↦
    (C * Real.exp (2 * α)) * (((k : ℝ) + 1) ^ (R + 1) * Real.exp (-α * (k : ℝ)))
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    simpa [B] using (pow_exp_neg_tendsto_zero' hα (R + 1)).const_mul (C * Real.exp (2 * α))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    ((eventually_ge_atTop 1).mono fun k hk ↦ ?_) hB_lim
  have hmono : (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ maxBallDeg r x} ≤
      (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ maxBallDeg R x} :=
    measureReal_mono (fun x hx ↦ hx.trans (maxBallDeg_mono hrR x)) (measure_ne_top _ _)
  have h1 := htail le_rfl hp1 hR hk
  have hpoly : ((((k : ℝ) + 1) ^ (R + 1) - 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) ^ (R + 1) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpow1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (R + 1) := one_le_pow₀ (by linarith)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hexp : Real.exp (α * (2 - (k : ℝ))) = Real.exp (2 * α) * Real.exp (-α * (k : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  refine hmono.trans (h1.trans ?_)
  rw [hexp]; dsimp only [B]
  calc C * ((((k : ℝ) + 1) ^ (R + 1) - 1) / (k : ℝ)) * (Real.exp (2 * α) * Real.exp (-α * (k : ℝ)))
      = (C * Real.exp (2 * α)) *
          (((((k : ℝ) + 1) ^ (R + 1) - 1) / (k : ℝ)) * Real.exp (-α * (k : ℝ))) := by ring
    _ ≤ (C * Real.exp (2 * α)) * (((k : ℝ) + 1) ^ (R + 1) * Real.exp (-α * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le)
          (by positivity)

/-- **Theorem 7.1 (`arXiv:1709.10506`, `\label{thm:convergence}`)**, Cesàro-mean part:
for `0 < p ≤ 1` and any `p`-escapable probability measure `μ` on `RootedTreeClass`,
`cesaroMeasure μ p n → limitTreeMeasure p` weakly as `n → ∞`. -/
theorem tendsto_cesaroMeasure_limitTreeMeasure (μ : ProbabilityMeasure RootedTreeClass)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : IsPEscapable p (μ : Measure RootedTreeClass)) :
    Tendsto (cesaroMeasure μ p) atTop (𝓝 (limitTreeMeasure p)) := by
  obtain ⟨𝒮, _, h𝒮_loc, _, h𝒮_crit⟩ := exists_countable_bounded_local_convergence_criterion
  have htail : ∀ r : ℕ, Tendsto (fun k : ℕ ↦
      limsup (fun n : ℕ ↦ (cesaroMeasure μ p n : Measure RootedTreeClass).real
        {x | k ≤ maxBallDeg r x}) atTop) atTop (𝓝 0) := fun r ↦ by
    have heq : (fun k : ℕ ↦ limsup (fun n : ℕ ↦ (cesaroMeasure μ p n : Measure RootedTreeClass).real
        {x | k ≤ maxBallDeg r x}) atTop) =
        fun k : ℕ ↦ (limitTreeMeasure p : Measure RootedTreeClass).real
          {x | k ≤ maxBallDeg r x} := funext fun k ↦ by
      have hconv := tendsto_cesaroMeasure_integral_of_isPEscapable μ hp0 hp1 hμ
        ⟨r + 1, isRLocal_maxBallDegGeInd r k⟩ (abs_maxBallDegGeInd_le_one r k)
      rw [← integral_limitTreeMeasure_eq_limitLocalAvg hp0 hp1
          ⟨r + 1, isRLocal_maxBallDegGeInd r k⟩ (abs_maxBallDegGeInd_le_one r k)] at hconv
      simp_rw [integral_maxBallDegGeInd_eq_real] at hconv
      exact hconv.limsup_eq
    rw [heq]
    exact tendsto_limitTreeMeasure_maxBallDeg_ge_zero hp0 hp1 r
  have htight := isTightMeasureSet_of_maxBallDeg_limsup_zero (cesaroMeasure μ p) htail
  refine ((h𝒮_crit (cesaroMeasure μ p) htight).2 (limitTreeMeasure p)).mpr fun g hg ↦ ?_
  rw [integral_limitTreeMeasure_eq_limitLocalAvg hp0 hp1 (h𝒮_loc g hg).2 (h𝒮_loc g hg).1]
  exact tendsto_cesaroMeasure_integral_of_isPEscapable μ hp0 hp1 hμ (h𝒮_loc g hg).2 (h𝒮_loc g hg).1

/-- **Theorem 7.1 (`arXiv:1709.10506`, `\label{thm:convergence}`)**, almost-sure empirical part:
for `0 < p ≤ 1` and any `p`-escapable probability measure `μ` on `RootedTreeClass`,
`empiricalMeasure n ω → limitTreeMeasure p` weakly `treeBGRWLaw μ p`-almost surely. -/
theorem ae_tendsto_empiricalMeasure_limitTreeMeasure (μ : Measure RootedTreeClass)
    [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : IsPEscapable p μ) :
    ∀ᵐ ω ∂(treeBGRWLaw μ p),
      Tendsto (fun n : ℕ ↦ empiricalMeasure n ω) atTop (𝓝 (limitTreeMeasure p)) := by
  obtain ⟨𝒮, h𝒮_c, h𝒮_loc, _, h𝒮_crit⟩ := exists_countable_bounded_local_convergence_criterion
  have _ : Countable ↥𝒮 := h𝒮_c.to_subtype
  have hae_S : ∀ᵐ ω ∂(treeBGRWLaw μ p), ∀ g : ↥𝒮,
      Tendsto (fun n : ℕ ↦ ∫ x, g.1 x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        atTop (𝓝 (∫ x, g.1 x ∂(limitTreeMeasure p : Measure RootedTreeClass))) :=
    ae_all_iff.mpr fun g ↦ by
      rw [integral_limitTreeMeasure_eq_limitLocalAvg hp0 hp1 (h𝒮_loc g.1 g.2).2
        (h𝒮_loc g.1 g.2).1]
      exact ae_empiricalMeasure_tendsto_of_isPEscapable_local μ hp0 hp1 hμ (h𝒮_loc g.1 g.2).2
        (h𝒮_loc g.1 g.2).1
  have hae_D : ∀ᵐ ω ∂(treeBGRWLaw μ p), ∀ rk : ℕ × ℕ,
      Tendsto (fun n : ℕ ↦ (empiricalMeasure n ω : Measure RootedTreeClass).real
          {x | rk.2 ≤ maxBallDeg rk.1 x})
        atTop (𝓝 ((limitTreeMeasure p : Measure RootedTreeClass).real
          {x | rk.2 ≤ maxBallDeg rk.1 x})) :=
    ae_all_iff.mpr fun ⟨r, k⟩ ↦ by
      have hconv := ae_empiricalMeasure_tendsto_of_isPEscapable μ hp0 hp1 hμ (r + 1)
        (isRLocal_maxBallDegGeInd r k) (abs_maxBallDegGeInd_le_one r k)
      rw [← integral_limitTreeMeasure_eq_limitLocalAvg hp0 hp1
          ⟨r + 1, isRLocal_maxBallDegGeInd r k⟩ (abs_maxBallDegGeInd_le_one r k)] at hconv
      simpa only [integral_maxBallDegGeInd_eq_real] using hconv
  filter_upwards [hae_S, hae_D] with ω hωS hωD
  have htight : IsTightMeasureSet
      (Set.range (fun n : ℕ ↦ (empiricalMeasure n ω : Measure RootedTreeClass))) :=
    isTightMeasureSet_of_maxBallDeg_limsup_zero (fun n ↦ empiricalMeasure n ω) fun r ↦ by
      have heq : (fun k : ℕ ↦ limsup (fun n : ℕ ↦
            (empiricalMeasure n ω : Measure RootedTreeClass).real {x | k ≤ maxBallDeg r x})
            atTop) =
          fun k : ℕ ↦ (limitTreeMeasure p : Measure RootedTreeClass).real
            {x | k ≤ maxBallDeg r x} :=
        funext fun k ↦ (hωD (r, k)).limsup_eq
      rw [heq]
      exact tendsto_limitTreeMeasure_maxBallDeg_ge_zero hp0 hp1 r
  exact ((h𝒮_crit (fun n ↦ empiricalMeasure n ω) htight).2 (limitTreeMeasure p)).mpr
    fun g hg ↦ hωS ⟨g, hg⟩

/-- Almost-sure weak convergence of empirical measures to `limitTreeMeasure p` from any finite
labeled `BGRWState`. -/
theorem ae_tendsto_empiricalMeasure_limitTreeMeasure_of_isFiniteBGRW {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {s₀ : BGRWState} (hs₀ : IsFiniteBGRW s₀) :
    ∀ᵐ ω ∂bgrwStateLaw s₀ p,
      Tendsto (fun n : ℕ ↦ empiricalMeasure n (fun t ↦ (ω t).toTreeClass))
        atTop (𝓝 (limitTreeMeasure p)) := by
  let M : (ℕ → BGRWState) → (ℕ → RootedTreeClass) := fun ω t ↦ (ω t).toTreeClass
  have hM : Measurable M := measurable_pi_iff.mpr fun t ↦
    measurable_toTreeClass.comp (measurable_pi_apply t)
  obtain ⟨𝒮, h𝒮_c, h𝒮_loc, _, h𝒮_crit⟩ := exists_countable_bounded_local_convergence_criterion
  let D : Set (ℕ → RootedTreeClass) :=
    (⋂ r : ℕ, ⋂ k : ℕ, {η | Tendsto (fun n : ℕ ↦
      (empiricalMeasure n η : Measure RootedTreeClass).real {x | k ≤ maxBallDeg r x})
      atTop (𝓝 ((limitTreeMeasure p : Measure RootedTreeClass).real
        {x | k ≤ maxBallDeg r x}))}) ∩
    (⋂ g ∈ 𝒮, {η | Tendsto (fun n : ℕ ↦
      ∫ x, g x ∂(empiricalMeasure n η : Measure RootedTreeClass))
      atTop (𝓝 (∫ x, g x ∂(limitTreeMeasure p : Measure RootedTreeClass)))})
  have hDm : MeasurableSet D := by
    refine (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun k ↦ ?_).inter
      (MeasurableSet.biInter h𝒮_c fun g hg ↦ ?_)
    · refine measurableSet_tendsto_fun (fun n ↦ ?_) measurable_const
      have hloc := isRLocal_maxBallDegGeInd r k
      simpa only [integral_maxBallDegGeInd_eq_real] using
        measurable_integral_empiricalMeasure n hloc.measurable
    · exact measurableSet_tendsto_fun
        (fun n ↦ measurable_integral_empiricalMeasure n (h𝒮_loc g hg).2.measurable)
        measurable_const
  have hae_tree := ae_tendsto_empiricalMeasure_limitTreeMeasure (Measure.dirac s₀.toTreeClass)
    hp0 hp1 (isPEscapable_of_isFiniteBGRW hp0 hp1 hs₀)
  have hae_tree_D : ∀ᵐ η ∂treeBGRWLaw (Measure.dirac s₀.toTreeClass) p, η ∈ D := by
    filter_upwards [hae_tree] with η hη
    simp only [D, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨fun r k ↦ ?_, fun g hg ↦ ?_⟩
    · let φ := bounded_local_to_bcf ⟨r + 1, isRLocal_maxBallDegGeInd r k⟩
        (abs_maxBallDegGeInd_le_one r k)
      have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hη φ
      simpa only [φ, bounded_local_to_bcf, BoundedContinuousFunction.coe_mk,
        integral_maxBallDegGeInd_eq_real] using h1
    · let φ := bounded_local_to_bcf (h𝒮_loc g hg).2 (h𝒮_loc g hg).1
      exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hη φ
  have hae_D : ∀ᵐ ω ∂bgrwStateLaw s₀ p, M ω ∈ D := by
    rw [← bgrwStateLaw_map_toTreeClass s₀ p] at hae_tree_D
    exact (ae_map_iff hM.aemeasurable hDm).mp hae_tree_D
  filter_upwards [hae_D] with ω hD
  simp only [D, mem_inter_iff, mem_iInter, mem_ofPred_eq] at hD
  have htight : IsTightMeasureSet
      (Set.range (fun n : ℕ ↦ (empiricalMeasure n (M ω) : Measure RootedTreeClass))) :=
    isTightMeasureSet_of_maxBallDeg_limsup_zero (fun n ↦ empiricalMeasure n (M ω)) fun r ↦ by
      have heq : (fun k : ℕ ↦ limsup (fun n : ℕ ↦
            (empiricalMeasure n (M ω) : Measure RootedTreeClass).real
              {x | k ≤ maxBallDeg r x}) atTop) =
          fun k : ℕ ↦ (limitTreeMeasure p : Measure RootedTreeClass).real
            {x | k ≤ maxBallDeg r x} :=
        funext fun k ↦ (hD.1 r k).limsup_eq
      rw [heq]
      exact tendsto_limitTreeMeasure_maxBallDeg_ge_zero hp0 hp1 r
  exact ((h𝒮_crit (fun n ↦ empiricalMeasure n (M ω)) htight).2 (limitTreeMeasure p)).mpr
    fun g hg ↦ hD.2 g hg

/-- Almost-sure weak convergence of empirical measures to `limitTreeMeasure p` for any finite
rooted tree `(G, x₀)`. -/
theorem ae_tendsto_empiricalMeasure_limitTreeMeasure_ofFiniteTree {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {V : Type*} [Fintype V] (G : SimpleGraph V) (hTree : G.IsTree) (x₀ : V) :
    ∀ᵐ ω ∂bgrwStateLaw (BGRWState.ofFiniteTree G hTree x₀) p,
      Tendsto (fun n : ℕ ↦ empiricalMeasure n (fun t ↦ (ω t).toTreeClass))
        atTop (𝓝 (limitTreeMeasure p)) :=
  ae_tendsto_empiricalMeasure_limitTreeMeasure_of_isFiniteBGRW hp0 hp1
    (BGRWState.isFiniteBGRW_ofFiniteTree G hTree x₀)

end Theorem71Convergence

/-! ### 3. Fact 7.1, Invariance, `p`-Escapability, Uniqueness, and Necessity -/

section InvarianceAndUniqueness

/-- **Fact 7.1 (`arXiv:1709.10506`, `\label{fact:bl}`, `localweak.tex:112-115`)**,
`paperLocalDist` form: if `ψ` is bounded and `paperLocalDist`-Lipschitz, then
`K_p ψ` is bounded and `paperLocalDist`-Lipschitz. -/
theorem fact_treeBGRWKernel_bounded_paperLocalDist_lipschitz (p : ℝ) {B L : ℝ}
    {ψ : RootedTreeClass → ℝ} (hL : 0 ≤ L) (hB : ∀ x, |ψ x| ≤ B)
    (hLip : ∀ x y, |ψ x - ψ y| ≤ L * paperLocalDist x y) :
    (∀ x, |∫ y, ψ y ∂(treeBGRWKernel p x)| ≤ B) ∧
      ∀ x₁ x₂, |∫ y, ψ y ∂(treeBGRWKernel p x₁) - ∫ y, ψ y ∂(treeBGRWKernel p x₂)| ≤
        (2 * L) * paperLocalDist x₁ x₂ :=
  bounded_and_paperLocalDist_lipschitz_integral_treeBGRWKernel p hL hB hLip

/-- **Fact 7.1 (`arXiv:1709.10506`, `\label{fact:bl}`)**:
if `ψ` is bounded and Lipschitz, then `K_p ψ` is bounded and Lipschitz. -/
theorem fact_treeBGRWKernel_bounded_lipschitz (p : ℝ) {B : ℝ} {K : ℝ≥0}
    {ψ : RootedTreeClass → ℝ} (hB : ∀ x, |ψ x| ≤ B) (hK : LipschitzWith K ψ) :
    (∀ x, |∫ y, ψ y ∂(treeBGRWKernel p x)| ≤ B) ∧
      LipschitzWith (⟨Real.exp 1, (Real.exp_pos 1).le⟩ * K)
        (fun x ↦ ∫ y, ψ y ∂(treeBGRWKernel p x)) :=
  bounded_and_lipschitzWith_integral_treeBGRWKernel p hB hK

private lemma integral_cesaroMeasure_comp_treeBGRWKernel
    (μ : ProbabilityMeasure RootedTreeClass) (p : ℝ) (n : ℕ)
    {f : RootedTreeClass → ℝ} {B : ℝ} {K : ℝ≥0}
    (hf_bd : ∀ x, |f x| ≤ B) (hf_lip : LipschitzWith K f) :
    ∫ x, (∫ y, f y ∂(treeBGRWKernel p x))
        ∂(cesaroMeasure μ p n : Measure RootedTreeClass) =
      (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        ∫ y, f y ∂(cesaroMeasure μ p (n + 1) : Measure RootedTreeClass) -
      (((n : ℝ) + 1)⁻¹) * ∫ y, f y ∂(μ : Measure RootedTreeClass) := by
  obtain ⟨hg_bd, hg_lip⟩ := fact_treeBGRWKernel_bounded_lipschitz p hf_bd hf_lip
  let g : RootedTreeClass → ℝ := fun x ↦ ∫ y, f y ∂(treeBGRWKernel p x)
  have hf_int : ∀ ν : Measure RootedTreeClass, [IsFiniteMeasure ν] → Integrable f ν :=
    fun ν _ ↦ Integrable.of_bound hf_lip.continuous.aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hf_bd x)
  have hg_int : ∀ ν : Measure RootedTreeClass, [IsFiniteMeasure ν] → Integrable g ν :=
    fun ν _ ↦ Integrable.of_bound hg_lip.continuous.aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hg_bd x)
  have hstep : ∀ t : ℕ,
      ∫ x, g x ∂((treeBGRWKernel p ^ t : Kernel _ _) ∘ₘ (μ : Measure RootedTreeClass)) =
        ∫ y, f y ∂((treeBGRWKernel p ^ (t + 1) : Kernel _ _) ∘ₘ (μ : Measure RootedTreeClass)) :=
    fun t ↦ by
      let ν_t : Measure RootedTreeClass :=
        (treeBGRWKernel p ^ t : Kernel _ _) ∘ₘ (μ : Measure RootedTreeClass)
      have _ : IsProbabilityMeasure ν_t := by
        dsimp only [ν_t]; infer_instance
      have hsucc : (treeBGRWKernel p ^ (t + 1) : Kernel _ _) ∘ₘ (μ : Measure RootedTreeClass) =
          ν_t.bind (treeBGRWKernel p) := by
        dsimp only [ν_t]
        rw [← treeBGRWLaw_map_eval, ← treeBGRWLaw_map_eval, treeBGRWLaw_def,
          markovChainLaw_map_eval_succ]
      rw [hsucc]
      exact (Measure.integral_bind (Kernel.measurable _).aemeasurable (hf_int _)).symm
  have hlhs_sum : ∫ x, g x ∂(cesaroMeasure μ p n : Measure RootedTreeClass) =
      ((n : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (n + 1),
        ∫ x, g x ∂((treeBGRWKernel p ^ t : Kernel _ _) ∘ₘ (μ : Measure RootedTreeClass)) := by
    rw [cesaroMeasure_coe, integral_smul_measure,
      integral_finsetSum_measure fun t _ ↦ by
        have _ : IsProbabilityMeasure ((treeBGRWKernel p ^ t : Kernel _ _) ∘ₘ
            (μ : Measure RootedTreeClass)) := inferInstance
        exact hg_int _,
      smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one]
  have hrhs_sum : ∫ y, f y ∂(cesaroMeasure μ p (n + 1) : Measure RootedTreeClass) =
      ((n : ℝ) + 2)⁻¹ * ∑ t ∈ Finset.range (n + 2),
        ∫ y, f y ∂((treeBGRWKernel p ^ t : Kernel _ _) ∘ₘ (μ : Measure RootedTreeClass)) := by
    rw [cesaroMeasure_coe, integral_smul_measure,
      integral_finsetSum_measure fun t _ ↦ by
        have _ : IsProbabilityMeasure ((treeBGRWKernel p ^ t : Kernel _ _) ∘ₘ
            (μ : Measure RootedTreeClass)) := inferInstance
        exact hf_int _,
      smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_add (ENNReal.natCast_ne_top (n + 1)) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hsum_eq : ∑ t ∈ Finset.range (n + 1),
        ∫ x, g x ∂((treeBGRWKernel p ^ t : Kernel _ _) ∘ₘ (μ : Measure RootedTreeClass)) =
      (∑ t ∈ Finset.range (n + 2),
        ∫ y, f y ∂((treeBGRWKernel p ^ t : Kernel _ _) ∘ₘ (μ : Measure RootedTreeClass))) -
      ∫ y, f y ∂(μ : Measure RootedTreeClass) := by
    simp_rw [hstep]
    rw [Finset.sum_range_succ' _ (n + 1)]
    have h0 : ((treeBGRWKernel p ^ 0 : Kernel _ _) ∘ₘ (μ : Measure RootedTreeClass)) =
        (μ : Measure RootedTreeClass) := by
      rw [← treeBGRWLaw_map_eval, treeBGRWLaw_def, markovChainLaw_map_eval_zero]
    rw [h0]
    ring
  rw [hlhs_sum, hsum_eq, hrhs_sum]
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- **Theorem 7.1 (Stationarity, `localweak.tex:68, 110-120`)**: for every `0 < p ≤ 1`,
`limitTreeMeasure p` is invariant under `treeBGRWKernel p`. -/
theorem invariant_limitTreeMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (treeBGRWKernel p).Invariant (limitTreeMeasure p : Measure RootedTreeClass) := by
  obtain ⟨𝒜, _, h𝒜_lip, h𝒜_sep, _⟩ := exists_universal_countable_boundedLipschitz RootedTreeClass
  let P_p := limitTreeMeasure p
  let Q_p : ProbabilityMeasure RootedTreeClass :=
    ⟨(P_p : Measure RootedTreeClass).bind (treeBGRWKernel p), inferInstance⟩
  have hQP : Q_p = P_p := h𝒜_sep Q_p P_p fun f hf ↦ by
    obtain ⟨hf_bd, hf_lip⟩ := h𝒜_lip f hf
    obtain ⟨hg_bd, hg_lip⟩ := fact_treeBGRWKernel_bounded_lipschitz p hf_bd hf_lip
    let g_bcf : BoundedContinuousFunction RootedTreeClass ℝ :=
      { toFun := fun x ↦ ∫ y, f y ∂(treeBGRWKernel p x)
        continuous_toFun := hg_lip.continuous
        map_bounded' := ⟨2, fun x₁ x₂ ↦ by
          rw [Real.dist_eq]
          exact (abs_sub _ _).trans (by linarith [hg_bd x₁, hg_bd x₂])⟩ }
    let f_bcf : BoundedContinuousFunction RootedTreeClass ℝ :=
      { toFun := f
        continuous_toFun := hf_lip.continuous
        map_bounded' := ⟨2, fun x₁ x₂ ↦ by
          rw [Real.dist_eq]
          exact (abs_sub _ _).trans (by linarith [hf_bd x₁, hf_bd x₂])⟩ }
    have hP_conv := tendsto_cesaroMeasure_pathOne_limitTreeMeasure hp0 hp1
    have htend_lhs : Tendsto
        (fun n : ℕ ↦ ∫ x, (∫ y, f y ∂(treeBGRWKernel p x))
          ∂(cesaroMeasure pathOneProb p n : Measure RootedTreeClass))
        atTop (𝓝 (∫ x, (∫ y, f y ∂(treeBGRWKernel p x)) ∂(P_p : Measure RootedTreeClass))) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP_conv g_bcf
    have htend_f_succ : Tendsto
        (fun n : ℕ ↦ ∫ y, f y ∂(cesaroMeasure pathOneProb p (n + 1) : Measure RootedTreeClass))
        atTop (𝓝 (∫ y, f y ∂(P_p : Measure RootedTreeClass))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP_conv f_bcf).comp
        (tendsto_add_atTop_nat 1)
    have hlim_rat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have hrew : ∀ n : ℕ, ((n : ℝ) + 2) / ((n : ℝ) + 1) =
          1 + ((n : ℝ) + 1)⁻¹ := fun n ↦ by
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      simp_rw [hrew]
      simpa [one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have htend_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have htend_rhs : Tendsto
        (fun n : ℕ ↦
          (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
            ∫ y, f y ∂(cesaroMeasure pathOneProb p (n + 1) : Measure RootedTreeClass) -
          (((n : ℝ) + 1)⁻¹) * ∫ y, f y ∂(pathOneProb : Measure RootedTreeClass))
        atTop (𝓝 (1 * (∫ y, f y ∂(P_p : Measure RootedTreeClass)) -
          0 * ∫ y, f y ∂(pathOneProb : Measure RootedTreeClass))) :=
      (hlim_rat.mul htend_f_succ).sub (htend_inv.mul tendsto_const_nhds)
    have htend_lhs' : Tendsto
        (fun n : ℕ ↦
          (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
            ∫ y, f y ∂(cesaroMeasure pathOneProb p (n + 1) : Measure RootedTreeClass) -
          (((n : ℝ) + 1)⁻¹) * ∫ y, f y ∂(pathOneProb : Measure RootedTreeClass))
        atTop (𝓝 (∫ x, (∫ y, f y ∂(treeBGRWKernel p x)) ∂(P_p : Measure RootedTreeClass))) :=
      htend_lhs.congr fun n ↦
        integral_cesaroMeasure_comp_treeBGRWKernel pathOneProb p n hf_bd hf_lip
    have hf_int_Q : Integrable f (Q_p : Measure RootedTreeClass) :=
      Integrable.of_bound hf_lip.continuous.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hf_bd x)
    have hbind_eq : ∫ y, f y ∂(Q_p : Measure RootedTreeClass) =
        ∫ x, (∫ y, f y ∂(treeBGRWKernel p x)) ∂(P_p : Measure RootedTreeClass) :=
      Measure.integral_bind (Kernel.measurable _).aemeasurable hf_int_Q
    rw [hbind_eq]
    have huniq := tendsto_nhds_unique htend_lhs' htend_rhs
    simpa only [one_mul, zero_mul, sub_zero] using huniq
  change (treeBGRWKernel p) ∘ₘ (P_p : Measure RootedTreeClass) = (P_p : Measure RootedTreeClass)
  exact congrArg (fun ν : ProbabilityMeasure RootedTreeClass ↦ (ν : Measure RootedTreeClass)) hQP

/-- `limitTreeMeasure p` itself is `p`-escapable for every `0 < p ≤ 1`
(`localweak.tex:70`). -/
theorem isPEscapable_limitTreeMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsPEscapable p (limitTreeMeasure p : Measure RootedTreeClass) := by
  obtain ⟨C, α, hC, hα, htail⟩ := limitTreeMeasure_maxBallDeg_ge_le hp0
  have hinv := invariant_limitTreeMeasure hp0 hp1
  let c : ℝ := α / 2; have hc : 0 < c := by positivity
  let C' : ℝ := C * (2 / α) * Real.exp (3 * α)
  have hC' : 0 < C' := by positivity
  refine isPEscapable_of_sum_rootDeg_le (limitTreeMeasure p : Measure RootedTreeClass)
    hp0 hp1 hC' zero_lt_one hc fun n _ k hk ↦ ?_
  have hterm : ∀ t : ℕ,
      (treeBGRWLaw (limitTreeMeasure p : Measure RootedTreeClass) p).real {ω | k ≤ rootDeg (ω t)} =
        (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ rootDeg x} := fun t ↦ by
    have hm_r : Measurable rootDeg := by
      rw [← maxBallDeg_zero_eq_rootDeg]
      exact measurable_to_countable' fun m ↦ by
        rw [show maxBallDeg 0 ⁻¹' {m} = {x | (maxBallDeg 0 x : ℝ) = (m : ℝ)} by
          ext; simp [Nat.cast_inj]]
        exact (isClosed_eq (isRLocal_maxBallDeg 0).continuous continuous_const).measurableSet
    have hS : MeasurableSet {x : RootedTreeClass | k ≤ rootDeg x} :=
      hm_r (MeasurableSet.of_discrete (s := {d | k ≤ d}))
    change ((treeBGRWLaw (limitTreeMeasure p : Measure RootedTreeClass) p)
        ((fun ω : ℕ → RootedTreeClass ↦ ω t) ⁻¹' {x | k ≤ rootDeg x})).toReal = _
    rw [← Measure.map_apply (measurable_pi_apply t) hS, treeBGRWLaw_map_eval, hinv.pow_comp t]
    rfl
  have hmono : (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ rootDeg x} ≤
      (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ maxBallDeg 1 x} :=
    measureReal_mono (fun x (hx : k ≤ rootDeg x) ↦
      hx.trans (maxBallDeg_zero x ▸ maxBallDeg_mono (by omega) x)) (measure_ne_top _ _)
  have hk_bound := htail le_rfl hp1 le_rfl hk
  have hpoly_eq : ((((k : ℝ) + 1) ^ (1 + 1) - 1) / (k : ℝ)) = (k : ℝ) + 2 := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; ring
  have hk2_le : ((k : ℝ) + 2) ≤ (2 / α) * Real.exp ((α / 2) * ((k : ℝ) + 2)) := by
    have hlin : (α / 2) * ((k : ℝ) + 2) ≤ Real.exp ((α / 2) * ((k : ℝ) + 2)) := by
      linarith [Real.add_one_le_exp ((α / 2) * ((k : ℝ) + 2))]
    have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2 / α)
    have heq : (2 / α) * ((α / 2) * ((k : ℝ) + 2)) = (k : ℝ) + 2 := by
      have : α ≠ 0 := hα.ne'; field_simp
    rwa [heq] at hmul
  have hexp_comb : ((k : ℝ) + 2) * Real.exp (α * (2 - (k : ℝ))) ≤
      (2 / α * Real.exp (3 * α)) * Real.exp (-c * (k : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hk2_le (Real.exp_pos (α * (2 - (k : ℝ)))).le
    refine h1.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    exact congr_arg (fun z ↦ (2 / α) * Real.exp z) (by dsimp only [c]; ring)
  have hroot_le : (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ rootDeg x} ≤
      C' * Real.exp (-c * (k : ℝ)) := by
    calc (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ rootDeg x}
        ≤ C * ((((k : ℝ) + 1) ^ (1 + 1) - 1) / (k : ℝ)) * Real.exp (α * (2 - (k : ℝ))) :=
            hmono.trans hk_bound
      _ = C * (((k : ℝ) + 2) * Real.exp (α * (2 - (k : ℝ)))) := by rw [hpoly_eq]; ring
      _ ≤ C * ((2 / α * Real.exp (3 * α)) * Real.exp (-c * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_comb hC.le
      _ = C' * Real.exp (-c * (k : ℝ)) := by dsimp only [C']; ring
  simp_rw [hterm]
  calc ∑ _ ∈ Finset.range (n + 1),
        (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ rootDeg x}
      = ((n : ℝ) + 1) *
          (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ rootDeg x} := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ ((n : ℝ) + 1) * (C' * Real.exp (-c * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hroot_le (by positivity)
    _ = C' * ((n : ℝ) + 1) * Real.exp (-c * (k : ℝ)) := by ring

private lemma finset_sum_measure_apply' {ι α : Type*} [MeasurableSpace α] (I : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ I, μ i) A = ∑ i ∈ I, μ i A := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- **Uniqueness of `p`-escapable invariant measure (`localweak.tex:70`)**:
any `p`-escapable probability measure invariant under `treeBGRWKernel p` equals
`limitTreeMeasure p`. -/
theorem eq_limitTreeMeasure_of_isPEscapable_of_invariant (Q : ProbabilityMeasure RootedTreeClass)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hQ_esc : IsPEscapable p (Q : Measure RootedTreeClass))
    (hQ_inv : (treeBGRWKernel p).Invariant (Q : Measure RootedTreeClass)) :
    Q = limitTreeMeasure p := by
  have hces : cesaroMeasure Q p = fun _ ↦ Q := by
    ext n A hA
    rw [cesaroMeasure_coe, smul_apply, smul_eq_mul, finset_sum_measure_apply']
    have hsum : ∑ t ∈ Finset.range (n + 1),
          ((treeBGRWKernel p ^ t : Kernel _ _) ∘ₘ (Q : Measure RootedTreeClass)) A =
        ((n : ℝ≥0∞) + 1) * (Q : Measure RootedTreeClass) A := by
      have hterm : ∀ t : ℕ, ((treeBGRWKernel p ^ t : Kernel _ _) ∘ₘ
            (Q : Measure RootedTreeClass)) A = (Q : Measure RootedTreeClass) A :=
        fun t ↦ congrArg (· A) (hQ_inv.pow_comp t)
      simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
    rw [hsum, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]
  have ht1 : Tendsto (cesaroMeasure Q p) atTop (𝓝 Q) := by
    rw [hces]; exact tendsto_const_nhds
  have ht2 := tendsto_cesaroMeasure_limitTreeMeasure Q hp0 hp1 hQ_esc
  exact tendsto_nhds_unique ht1 ht2

/-- Measure-level variant of `eq_limitTreeMeasure_of_isPEscapable_of_invariant`. -/
theorem eq_limitTreeMeasure_of_isPEscapable_of_invariant_measure (Q : Measure RootedTreeClass)
    [IsProbabilityMeasure Q] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hQ_esc : IsPEscapable p Q) (hQ_inv : (treeBGRWKernel p).Invariant Q) :
    Q = (limitTreeMeasure p : Measure RootedTreeClass) :=
  congrArg (fun ν : ProbabilityMeasure RootedTreeClass ↦ (ν : Measure RootedTreeClass))
    (eq_limitTreeMeasure_of_isPEscapable_of_invariant ⟨Q, inferInstance⟩ hp0 hp1 hQ_esc hQ_inv)

/-- Positivity of every finite path ball `{x | treeBall ℓ x = pathTreeClass ℓ}` under
`limitTreeMeasure p` for **all** `0 < p ≤ 1` (`ℓ ≥ 1`). -/
theorem limitTreeMeasure_real_treeBall_eq_pathTreeClass_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    0 < (limitTreeMeasure p : Measure RootedTreeClass).real
      {x : RootedTreeClass | treeBall ℓ x = pathTreeClass ℓ} := by
  let P_p := (limitTreeMeasure p : Measure RootedTreeClass)
  let C : Set RootedTreeClass := {x | treeBall ℓ x = pathTreeClass ℓ}
  have hCm : MeasurableSet C := measurableSet_setOf_treeBall_eq ℓ (pathTreeClass ℓ)
  have hinv := invariant_limitTreeMeasure hp0 hp1
  obtain ⟨D, hPD_pos⟩ : ∃ D : ℕ, 0 < P_p {x | rootDeg x < D} := by
    by_contra hzero; push Not at hzero
    have h0 : P_p (⋃ D : ℕ, {x : RootedTreeClass | rootDeg x < D}) = 0 :=
      measure_iUnion_null fun D ↦ nonpos_iff_eq_zero.mp (hzero D)
    rw [show (⋃ D : ℕ, {x : RootedTreeClass | rootDeg x < D}) = Set.univ by
      ext x; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨rootDeg x + 1, Nat.lt_succ_self _⟩, measure_univ] at h0
    exact one_ne_zero h0
  have hD_pos : 1 ≤ D := by
    by_contra hD0
    have heq0 : D = 0 := by omega
    subst heq0
    simp at hPD_pos
  have hDm : MeasurableSet {x : RootedTreeClass | rootDeg x < D} := by
    rw [show {x : RootedTreeClass | rootDeg x < D} =
        {x : RootedTreeClass | (rootDeg x : ℝ) < (D : ℝ)} by ext; simp [Nat.cast_lt]]
    exact (isOpen_lt isRLocal_rootDeg.continuous continuous_const).measurableSet
  let B : Set (ℕ → RootedTreeClass) := {ω | treeBall ℓ (ω ℓ) = pathTreeClass ℓ}
  have hBm : MeasurableSet B := hCm.preimage (measurable_pi_apply ℓ)
  let c₀ : ℝ := p ^ ℓ / ((2 : ℝ) ^ (ℓ - 1) * (D : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  have hker_ge : ∀ x ∈ {x : RootedTreeClass | rootDeg x < D},
      ENNReal.ofReal c₀ ≤ treeBGRWLaw (Measure.dirac x) p B := fun x hx ↦ by
    have hr := treeBGRWLaw_dirac_real_treeBall_eq_pathTreeClass_ge hp0.le hp1 hℓ hx
    rw [Measure.real] at hr
    exact (ENNReal.ofReal_le_ofReal hr).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hbind : P_p C = (treeBGRWLaw P_p p) B := by
    change P_p C = (treeBGRWLaw P_p p) ((fun ω : ℕ → RootedTreeClass ↦ ω ℓ) ⁻¹' C)
    rw [← Measure.map_apply (measurable_pi_apply ℓ) hCm, treeBGRWLaw_map_eval, hinv.pow_comp ℓ]
  have hm_law : Measurable (fun x : RootedTreeClass ↦ treeBGRWLaw (Measure.dirac x) p) := by
    have heq : (fun x : RootedTreeClass ↦ (treeBGRWKernel p).markovChainKernel x) =
        fun x : RootedTreeClass ↦ treeBGRWLaw (Measure.dirac x) p := funext fun x ↦ by
      rw [treeBGRWLaw_def, Kernel.markovChainKernel_apply]
    exact heq ▸ (treeBGRWKernel p).markovChainKernel.measurable
  have hpos_enn : 0 < P_p C := by
    rw [hbind, treeBGRWLaw_eq_bind_dirac, Measure.bind_apply hBm hm_law.aemeasurable]
    refine (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀_pos).ne' hPD_pos.ne').trans_le ?_
    calc ENNReal.ofReal c₀ * P_p {x | rootDeg x < D}
        = ∫⁻ _ in {x | rootDeg x < D}, ENNReal.ofReal c₀ ∂P_p := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in {x | rootDeg x < D}, treeBGRWLaw (Measure.dirac x) p B ∂P_p :=
            setLIntegral_mono' hDm hker_ge
      _ ≤ ∫⁻ x, treeBGRWLaw (Measure.dirac x) p B ∂P_p := setLIntegral_le_lintegral _ _
  exact ENNReal.toReal_pos hpos_enn.ne' (measure_ne_top P_p C)

/-- **Necessity of `p`-escapability (`localweak.tex:79`)**: if `empiricalMeasure n ω` converges
weakly to `limitTreeMeasure p` `treeBGRWLaw μ p`-almost surely (`0 < p ≤ 1`), then `μ` must be
`p`-escapable. -/
theorem isPEscapable_of_ae_tendsto_empiricalMeasure_limitTreeMeasure
    (μ : Measure RootedTreeClass) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hlim : ∀ᵐ ω ∂(treeBGRWLaw μ p),
      Tendsto (fun n : ℕ ↦ empiricalMeasure n ω) atTop (𝓝 (limitTreeMeasure p))) :
    IsPEscapable p μ := by
  rw [isPEscapable_iff]; intro ℓ hℓ
  let φ : RootedTreeClass → ℝ :=
    ({x : RootedTreeClass | treeBall ℓ x = pathTreeClass ℓ}).indicator (fun _ ↦ (1 : ℝ))
  have hφ_loc : IsLocalFunction φ := ⟨ℓ, fun x ↦ by
    classical
    dsimp only [φ]
    rw [Set.indicator_apply, Set.indicator_apply]
    simp only [mem_ofPred_eq, treeBall_idem]⟩
  have hφ_bd : ∀ x, |φ x| ≤ 1 := fun x ↦ by
    classical
    dsimp only [φ]
    rw [Set.indicator_apply]
    split_ifs <;> norm_num
  let φ_bcf := bounded_local_to_bcf hφ_loc hφ_bd
  let P_p := (limitTreeMeasure p : Measure RootedTreeClass)
  have hCm := measurableSet_setOf_treeBall_eq ℓ (pathTreeClass ℓ)
  have hint_pos : 0 < ∫ x, φ x ∂P_p := by
    rw [show φ = ({x : RootedTreeClass | treeBall ℓ x = pathTreeClass ℓ}).indicator
        (fun _ ↦ (1 : ℝ)) from rfl, integral_indicator_const _ hCm, smul_eq_mul, mul_one]
    exact limitTreeMeasure_real_treeBall_eq_pathTreeClass_pos hp0 hp1 hℓ
  filter_upwards [hlim] with ω hω
  have hconv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hω φ_bcf
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hconv.eventually (lt_mem_nhds hint_pos))
  have hpos_N : 0 < ∫ x, φ x ∂(empiricalMeasure N ω : Measure RootedTreeClass) := hN N le_rfl
  rw [empiricalMeasure_integral] at hpos_N
  have hsum_pos : 0 < ∑ t ∈ Finset.range (N + 1), φ (ω t) :=
    pos_of_mul_pos_right hpos_N (by positivity)
  have hex : ∃ t ∈ Finset.range (N + 1), 0 < φ (ω t) := by
    by_contra hno; push Not at hno
    exact hsum_pos.not_ge (Finset.sum_nonpos hno)
  obtain ⟨t, _, ht⟩ := hex
  have hball : treeBall ℓ (ω t) = pathTreeClass ℓ := by
    by_contra hne
    have h0 : φ (ω t) = 0 := Set.indicator_of_notMem hne _
    linarith
  exact tauPath_lt_top_iff.mpr ⟨t, hball⟩

end InvarianceAndUniqueness

/-! ### 4. Convergence of the Tree as Seen by the Walker (`Theorem 1.2`, `\label{thm:localweak}`) -/

section Theorem12LocalWeak

private noncomputable def treeBallEqInd (r : ℕ) (S : RootedTreeClass) : RootedTreeClass → ℝ :=
  ({x : RootedTreeClass | treeBall r x = S}).indicator (fun _ ↦ (1 : ℝ))

private lemma isRLocal_treeBallEqInd (r : ℕ) (S : RootedTreeClass) :
    IsRLocal r (treeBallEqInd r S) := fun x ↦ by
  classical
  dsimp only [treeBallEqInd]
  rw [Set.indicator_apply, Set.indicator_apply]
  simp only [mem_ofPred_eq, treeBall_idem]

private lemma abs_treeBallEqInd_le_one (r : ℕ) (S x : RootedTreeClass) :
    |treeBallEqInd r S x| ≤ 1 := by
  classical
  dsimp only [treeBallEqInd]
  rw [Set.indicator_apply]
  split_ifs <;> norm_num

private lemma integral_treeBallEqInd_eq_real (μ : Measure RootedTreeClass)
    (r : ℕ) (S : RootedTreeClass) :
    ∫ x, treeBallEqInd r S x ∂μ = μ.real {x : RootedTreeClass | treeBall r x = S} := by
  rw [treeBallEqInd, integral_indicator_const _ (measurableSet_setOf_treeBall_eq r S),
    smul_eq_mul, mul_one]

/-- **Theorem 1.2 (`arXiv:1709.10506`, `\label{thm:localweak}`)** for arbitrary `p`-escapable
initial distributions `μ` on `RootedTreeClass`: empirical frequencies of `[T_t, X_t]_r = S`
converge `ℙ_{μ, p}`-almost surely to `limitTreeMeasure p ({[T, o] : [T, o]_r = S})`. -/
theorem ae_tendsto_empirical_treeBall_eq_of_isPEscapable (μ : Measure RootedTreeClass)
    [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : IsPEscapable p μ)
    (r : ℕ) (S : RootedTreeClass) :
    ∀ᵐ ω ∂(treeBGRWLaw μ p),
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (n + 1),
          ({x : RootedTreeClass | treeBall r x = S}).indicator (fun _ ↦ (1 : ℝ)) (ω t))
        atTop (𝓝 ((limitTreeMeasure p : Measure RootedTreeClass).real
          {x : RootedTreeClass | treeBall r x = S})) := by
  have hconv := ae_empiricalMeasure_tendsto_of_isPEscapable μ hp0 hp1 hμ r
    (isRLocal_treeBallEqInd r S) (abs_treeBallEqInd_le_one r S)
  rw [← integral_limitTreeMeasure_eq_limitLocalAvg hp0 hp1 ⟨r, isRLocal_treeBallEqInd r S⟩
      (abs_treeBallEqInd_le_one r S), integral_treeBallEqInd_eq_real] at hconv
  filter_upwards [hconv] with ω hω
  simpa only [empiricalMeasure_integral, treeBallEqInd] using hω

/-- **Theorem 1.2 (`arXiv:1709.10506`, `\label{thm:localweak}`)** for finite labeled `BGRWState`
initial states `s₀`. -/
theorem ae_tendsto_empirical_treeBall_eq_of_isFiniteBGRW {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {s₀ : BGRWState} (hs₀ : IsFiniteBGRW s₀) (r : ℕ) (S : RootedTreeClass) :
    ∀ᵐ ω ∂bgrwStateLaw s₀ p,
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (n + 1),
          ({x : RootedTreeClass | treeBall r x = S}).indicator (fun _ ↦ (1 : ℝ))
            (ω t).toTreeClass)
        atTop (𝓝 ((limitTreeMeasure p : Measure RootedTreeClass).real
          {x : RootedTreeClass | treeBall r x = S})) := by
  let φ := bounded_local_to_bcf ⟨r, isRLocal_treeBallEqInd r S⟩ (abs_treeBallEqInd_le_one r S)
  filter_upwards [ae_tendsto_empiricalMeasure_limitTreeMeasure_of_isFiniteBGRW hp0 hp1 hs₀]
    with ω hω
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hω φ
  simp only [φ, bounded_local_to_bcf, BoundedContinuousFunction.coe_mk] at h1
  have h_emp : ∀ n : ℕ, ∫ x, treeBallEqInd r S x
      ∂(empiricalMeasure n (fun t ↦ (ω t).toTreeClass) : Measure RootedTreeClass) =
      ((n : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (n + 1),
        ({x : RootedTreeClass | treeBall r x = S}).indicator (fun _ ↦ (1 : ℝ))
          (ω t).toTreeClass := fun n ↦ by
    rw [empiricalMeasure_integral]; rfl
  simp_rw [h_emp] at h1
  rwa [integral_treeBallEqInd_eq_real] at h1

/-- **Theorem 1.2 (`arXiv:1709.10506`, `\label{thm:localweak}`)** for any finite rooted tree
`(G, x₀)` via `BGRWState.ofFiniteTree`. -/
theorem ae_tendsto_empirical_treeBall_eq_ofFiniteTree {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hTree : G.IsTree) (x₀ : V)
    (r : ℕ) (S : RootedTreeClass) :
    ∀ᵐ ω ∂bgrwStateLaw (BGRWState.ofFiniteTree G hTree x₀) p,
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (n + 1),
          ({x : RootedTreeClass | treeBall r x = S}).indicator (fun _ ↦ (1 : ℝ))
            (ω t).toTreeClass)
        atTop (𝓝 ((limitTreeMeasure p : Measure RootedTreeClass).real
          {x : RootedTreeClass | treeBall r x = S})) :=
  ae_tendsto_empirical_treeBall_eq_of_isFiniteBGRW hp0 hp1
    (BGRWState.isFiniteBGRW_ofFiniteTree G hTree x₀) r S

/-- **Theorem 1.2 (`arXiv:1709.10506`, `\label{thm:localweak}`, `intro.tex:36-37`)**:
existential formulation over finite initial rooted trees `(T₀, x₀)` and finite rooted trees `S`
of height `r > 0`. -/
theorem exists_limitTreeMeasure_localWeak {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ P : ProbabilityMeasure RootedTreeClass,
      ∀ {s₀ : BGRWState}, IsFiniteBGRW s₀ → ∀ {r : ℕ}, 1 ≤ r →
        ∀ {S : RootedTreeClass}, IsFiniteTree S → treeHeight S = r →
          ∀ᵐ ω ∂bgrwStateLaw s₀ p,
            Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (n + 1),
                ({x : RootedTreeClass | treeBall r x = S}).indicator (fun _ ↦ (1 : ℝ))
                  (ω t).toTreeClass)
              atTop (𝓝 ((P : Measure RootedTreeClass).real
                {x : RootedTreeClass | treeBall r x = S})) :=
  ⟨limitTreeMeasure p, fun {_} hs₀ {r} _ {S} _ _ ↦
    ae_tendsto_empirical_treeBall_eq_of_isFiniteBGRW hp0 hp1 hs₀ r S⟩

end Theorem12LocalWeak

end Papers.arxiv_1709_10506
