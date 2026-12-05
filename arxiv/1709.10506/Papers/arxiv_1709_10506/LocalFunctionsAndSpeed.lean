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

public import Papers.arxiv_1709_10506.EmpiricalLimit
public import Papers.arxiv_1709_10506.SpeedMartingale

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Convergence of Local Function Averages and Linear Speed of the BGRW

Formalizes (under standard Lean axioms) Theorem 6.1 (`\label{thm:rfuncthm}`), the linear-speed
Theorem 6.2 (`finiteinfinite.tex` §6.2), and Theorem 1.1 (`\label{thm:positivespeed}`) of
`arXiv:1709.10506`:

1. **Empirical convergence for all `p`-escapable starts (`Theorem 6.1`)**:
   - `ae_empiricalMeasure_tendsto_of_isPEscapable` and
     `ae_empiricalMeasure_tendsto_of_isPEscapable_local`: for `0 < p ≤ 1`, any `p`-escapable
     probability measure `μ` on `RootedTreeClass`, and any bounded local observable `ψ`, the
     empirical averages `P̂_n ψ` converge `ℙ_{μ, p}`-almost surely to `limitLocalAvg p ψ`.
   - `tendsto_cesaroMeasure_integral_of_isPEscapable`: Cesàro mean convergence
     `P_n ψ → limitLocalAvg p ψ`, plus linearity, monotonicity, and boundedness of
     `limitLocalAvg p`.
2. **Linear speed `c(p) := ℳ_p(speedLocalFn p)` (`Theorem 6.2` and `Theorem 1.1`)**:
   - `bgrwSpeed` (`0 < bgrwSpeed p ≤ p`), `ae_tendsto_distNat_div_bgrwSpeed_of_isPEscapable` on
     `ℕ → BGRWState`, the quotient distance Markov kernel `treeBGRWDistKernel` and distance law
     `treeBGRWDistLaw` on `RootedTreeClass`
     (`ae_tendsto_distNat_div_bgrwSpeed_tree_of_isPEscapable`),
     and `ae_tendsto_distNat_div_bgrwSpeed_of_isFiniteBGRW` /
     `exists_bgrwSpeed_of_isFiniteBGRW`.

## Source correspondence

- `finiteinfinite.tex` (`arXiv:1709.10506`, §6.1–§6.2,
  lines 87–141): Theorem 6.1 (`\label{thm:rfuncthm}`), linear speed theorem (§6.2).
- `intro.tex` (`arXiv:1709.10506`, §1.1, lines 28–30):
  Theorem 1.1 (`\label{thm:positivespeed}`).

## Formalization notes

- `finiteinfinite.tex:87` omits the boundedness hypothesis on `ψ` in Theorem 6.1 (already required
  by Lemma 6.1 and Lemma 6.2); formalized here with explicit boundedness `∀ x, |ψ x| ≤ B`, and
  witnessed false for unbounded `1`-local functions in `ErrataWitnesses.lean`.
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Convergence of Empirical Averages for `p`-Escapable Starts (`Theorem 6.1`) -/

section EmpiricalTheorem61

/-- The single-vertex rooted tree `rootTreeClass` is finite. -/
theorem isFiniteTree_rootTreeClass : IsFiniteTree rootTreeClass := by
  simpa only [treeBall_zero] using isFiniteTree_treeBall 0 rootTreeClass

/-- The Dirac mass at `rootTreeClass` is `p`-escapable for every `0 < p ≤ 1`. -/
theorem isPEscapable_dirac_rootTreeClass {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsPEscapable p (Measure.dirac rootTreeClass) :=
  isPEscapable_dirac_of_isFiniteTree hp0 hp1 isFiniteTree_rootTreeClass

/-- **Theorem 6.1 (`arXiv:1709.10506`, `\label{thm:rfuncthm}`)**, `r`-local form: for `0 < p ≤ 1`,
any `p`-escapable probability measure `μ` on `RootedTreeClass`, and any bounded `r`-local function
`ψ`, `P̂_n ψ → limitLocalAvg p ψ` holds `ℙ_{μ, p}`-almost surely. -/
theorem ae_empiricalMeasure_tendsto_of_isPEscapable (μ : Measure RootedTreeClass)
    [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : IsPEscapable p μ)
    (r : ℕ) {ψ : RootedTreeClass → ℝ} (hψ : IsRLocal r ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    ∀ᵐ ω ∂(treeBGRWLaw μ p),
      Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        atTop (𝓝 (limitLocalAvg p ψ)) :=
  ae_empiricalMeasure_tendsto_of_escapable hp0 hp1 hμ (isPEscapable_dirac_rootTreeClass hp0 hp1) r
    hψ hB (ae_empiricalMeasure_tendsto_limitLocalAvg_dirac_of_isFiniteTree hp0 hp1
      isFiniteTree_rootTreeClass r hψ hB)

/-- **Theorem 6.1 (`arXiv:1709.10506`, `\label{thm:rfuncthm}`)**, local-function form: for
`0 < p ≤ 1`, any `p`-escapable probability measure `μ` on `RootedTreeClass`, and any bounded
local function `ψ`, `P̂_n ψ → limitLocalAvg p ψ` holds `ℙ_{μ, p}`-almost surely. -/
theorem ae_empiricalMeasure_tendsto_of_isPEscapable_local (μ : Measure RootedTreeClass)
    [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : IsPEscapable p μ)
    {ψ : RootedTreeClass → ℝ} (hψ : IsLocalFunction ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    ∀ᵐ ω ∂(treeBGRWLaw μ p),
      Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        atTop (𝓝 (limitLocalAvg p ψ)) :=
  let ⟨r, hr⟩ := hψ
  ae_empiricalMeasure_tendsto_of_isPEscapable μ hp0 hp1 hμ r hr hB

/-- Cesàro mean convergence `P_n ψ → limitLocalAvg p ψ` for any `p`-escapable probability
measure `μ` and bounded local function `ψ`
(`localweak.tex` eq. `\label{eq:boundedlocalconvergence2}`). -/
theorem tendsto_cesaroMeasure_integral_of_isPEscapable (μ : ProbabilityMeasure RootedTreeClass)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : IsPEscapable p (μ : Measure RootedTreeClass))
    {ψ : RootedTreeClass → ℝ} (hψ : IsLocalFunction ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(cesaroMeasure μ p n : Measure RootedTreeClass))
      atTop (𝓝 (limitLocalAvg p ψ)) := by
  let P := treeBGRWLaw (μ : Measure RootedTreeClass) p
  let F : ℕ → (ℕ → RootedTreeClass) → ℝ :=
    fun n ω ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) P := fun n ↦
    (measurable_integral_empiricalMeasure n hψ.measurable).aestronglyMeasurable
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB rootTreeClass)
  have hF_bd : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ B := fun n ↦ ae_of_all _ fun ω ↦ by
    dsimp only [F]
    rw [Real.norm_eq_abs, empiricalMeasure_integral, abs_mul, abs_inv,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    calc ((n : ℝ) + 1)⁻¹ * |∑ t ∈ Finset.range (n + 1), ψ (ω t)|
        ≤ ((n : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (n + 1), |ψ (ω t)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ _ ∈ Finset.range (n + 1), B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hB _) (by positivity)
      _ = B := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          field_simp
  have hF_lim := ae_empiricalMeasure_tendsto_of_isPEscapable_local
    (μ : Measure RootedTreeClass) hp0 hp1 hμ hψ hB
  have hconv := tendsto_integral_of_dominated_convergence (μ := P)
    (fun _ : ℕ → RootedTreeClass ↦ B) hF_meas (integrable_const B) hF_bd hF_lim
  rw [integral_const, probReal_univ, one_smul] at hconv
  refine hconv.congr fun n ↦ ?_
  exact (cesaroMeasure_integral_of_bdd μ p n hψ.measurable hB).symm

end EmpiricalTheorem61

/-! ### 2. Linearity, Monotonicity, and Boundedness of `limitLocalAvg` -/

section LimitLocalAvgAPI

/-- A constant function has `limitLocalAvg p (fun _ ↦ c) = c`. -/
theorem limitLocalAvg_const (p c : ℝ) : limitLocalAvg p (fun _ ↦ c) = c := by
  refine (eq_limitLocalAvg_of_ae_tendsto_rootTreeClass (ae_of_all _ fun ω ↦ ?_)).symm
  have hconst : (fun n : ℕ ↦
      ∫ _ : RootedTreeClass, c ∂(empiricalMeasure n ω : Measure RootedTreeClass)) =
      fun _ ↦ c := funext fun n ↦ by
    rw [integral_const, probReal_univ, one_smul]
  rw [hconst]
  exact tendsto_const_nhds

/-- Constant functions are `0`-local. -/
theorem isRLocal_const (c : ℝ) : IsRLocal 0 (fun _ : RootedTreeClass ↦ c) := fun _ ↦ rfl

/-- Constant functions are local. -/
theorem isLocalFunction_const (c : ℝ) : IsLocalFunction (fun _ : RootedTreeClass ↦ c) :=
  ⟨0, isRLocal_const c⟩

/-- Sum of two local functions is local. -/
theorem IsLocalFunction.add {ψ₁ ψ₂ : RootedTreeClass → ℝ} (h₁ : IsLocalFunction ψ₁)
    (h₂ : IsLocalFunction ψ₂) : IsLocalFunction (fun x ↦ ψ₁ x + ψ₂ x) :=
  let ⟨r₁, hr₁⟩ := h₁
  let ⟨r₂, hr₂⟩ := h₂
  ⟨max r₁ r₂, fun x ↦ by
    dsimp only
    rw [hr₁.mono (le_max_left r₁ r₂) x, hr₂.mono (le_max_right r₁ r₂) x]⟩

/-- Scalar multiple of a local function is local. -/
theorem IsLocalFunction.const_mul (c : ℝ) {ψ : RootedTreeClass → ℝ} (hψ : IsLocalFunction ψ) :
    IsLocalFunction (fun x ↦ c * ψ x) :=
  let ⟨r, hr⟩ := hψ
  ⟨r, fun x ↦ by dsimp only; rw [hr x]⟩

/-- Difference of two local functions is local. -/
theorem IsLocalFunction.sub {ψ₁ ψ₂ : RootedTreeClass → ℝ} (h₁ : IsLocalFunction ψ₁)
    (h₂ : IsLocalFunction ψ₂) : IsLocalFunction (fun x ↦ ψ₁ x - ψ₂ x) :=
  let ⟨r₁, hr₁⟩ := h₁
  let ⟨r₂, hr₂⟩ := h₂
  ⟨max r₁ r₂, fun x ↦ by
    dsimp only
    rw [hr₁.mono (le_max_left r₁ r₂) x, hr₂.mono (le_max_right r₁ r₂) x]⟩

/-- Additivity of `limitLocalAvg p` on bounded local functions (`0 < p ≤ 1`). -/
theorem limitLocalAvg_add {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {ψ₁ ψ₂ : RootedTreeClass → ℝ}
    (h₁ : IsLocalFunction ψ₁) (h₂ : IsLocalFunction ψ₂) {B₁ B₂ : ℝ}
    (hB₁ : ∀ x, |ψ₁ x| ≤ B₁) (hB₂ : ∀ x, |ψ₂ x| ≤ B₂) :
    limitLocalAvg p (fun x ↦ ψ₁ x + ψ₂ x) = limitLocalAvg p ψ₁ + limitLocalAvg p ψ₂ := by
  let hadd := h₁.add h₂
  have hBadd : ∀ x, |ψ₁ x + ψ₂ x| ≤ B₁ + B₂ := fun x ↦
    (abs_add_le _ _).trans (add_le_add (hB₁ x) (hB₂ x))
  have hae₁ := ae_empiricalMeasure_tendsto_limitLocalAvg_dirac_of_isFiniteTree hp0 hp1
    isFiniteTree_rootTreeClass h₁.choose h₁.choose_spec hB₁
  have hae₂ := ae_empiricalMeasure_tendsto_limitLocalAvg_dirac_of_isFiniteTree hp0 hp1
    isFiniteTree_rootTreeClass h₂.choose h₂.choose_spec hB₂
  have hae_sum : ∀ᵐ ω ∂(treeBGRWLaw (Measure.dirac rootTreeClass) p),
      Tendsto (fun n ↦ ∫ x, (ψ₁ x + ψ₂ x) ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        atTop (𝓝 (limitLocalAvg p ψ₁ + limitLocalAvg p ψ₂)) := by
    filter_upwards [hae₁, hae₂] with ω hω₁ hω₂
    have heq : (fun n : ℕ ↦
        ∫ x, (ψ₁ x + ψ₂ x) ∂(empiricalMeasure n ω : Measure RootedTreeClass)) =
        fun n : ℕ ↦ (∫ x, ψ₁ x ∂(empiricalMeasure n ω : Measure RootedTreeClass)) +
          ∫ x, ψ₂ x ∂(empiricalMeasure n ω : Measure RootedTreeClass) := funext fun n ↦ by
      simp_rw [empiricalMeasure_integral, Finset.sum_add_distrib, mul_add]
    rw [heq]
    exact hω₁.add hω₂
  exact (eq_limitLocalAvg_of_ae_tendsto_rootTreeClass hae_sum).symm

/-- Scalar homogeneity of `limitLocalAvg p` on bounded local functions (`0 < p ≤ 1`). -/
theorem limitLocalAvg_const_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (c : ℝ)
    {ψ : RootedTreeClass → ℝ} (hψ : IsLocalFunction ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    limitLocalAvg p (fun x ↦ c * ψ x) = c * limitLocalAvg p ψ := by
  have hae := ae_empiricalMeasure_tendsto_limitLocalAvg_dirac_of_isFiniteTree hp0 hp1
    isFiniteTree_rootTreeClass hψ.choose hψ.choose_spec hB
  have hae_mul : ∀ᵐ ω ∂(treeBGRWLaw (Measure.dirac rootTreeClass) p),
      Tendsto (fun n ↦ ∫ x, (c * ψ x) ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        atTop (𝓝 (c * limitLocalAvg p ψ)) := by
    filter_upwards [hae] with ω hω
    have heq : (fun n : ℕ ↦ ∫ x, (c * ψ x) ∂(empiricalMeasure n ω : Measure RootedTreeClass)) =
        fun n : ℕ ↦ c * ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass) :=
      funext fun n ↦ by
        simp_rw [empiricalMeasure_integral, ← Finset.mul_sum]; ring
    rw [heq]
    exact hω.const_mul c
  exact (eq_limitLocalAvg_of_ae_tendsto_rootTreeClass hae_mul).symm

/-- Subtractivity of `limitLocalAvg p` on bounded local functions (`0 < p ≤ 1`). -/
theorem limitLocalAvg_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {ψ₁ ψ₂ : RootedTreeClass → ℝ}
    (h₁ : IsLocalFunction ψ₁) (h₂ : IsLocalFunction ψ₂) {B₁ B₂ : ℝ}
    (hB₁ : ∀ x, |ψ₁ x| ≤ B₁) (hB₂ : ∀ x, |ψ₂ x| ≤ B₂) :
    limitLocalAvg p (fun x ↦ ψ₁ x - ψ₂ x) = limitLocalAvg p ψ₁ - limitLocalAvg p ψ₂ := by
  have h2m : IsLocalFunction (fun x ↦ (-1 : ℝ) * ψ₂ x) := h₂.const_mul (-1)
  have hB2m : ∀ x, |(-1 : ℝ) * ψ₂ x| ≤ B₂ := fun x ↦ by simpa using hB₂ x
  have hrew : (fun x ↦ ψ₁ x - ψ₂ x) = fun x ↦ ψ₁ x + (-1 : ℝ) * ψ₂ x := funext fun x ↦ by ring
  rw [hrew, limitLocalAvg_add hp0 hp1 h₁ h2m hB₁ hB2m, limitLocalAvg_const_mul hp0 hp1 (-1) h₂ hB₂]
  ring

/-- Monotonicity of `limitLocalAvg p` on bounded local functions (`0 < p ≤ 1`). -/
theorem limitLocalAvg_mono {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {ψ₁ ψ₂ : RootedTreeClass → ℝ}
    (h₁ : IsLocalFunction ψ₁) (h₂ : IsLocalFunction ψ₂) {B₁ B₂ : ℝ}
    (hB₁ : ∀ x, |ψ₁ x| ≤ B₁) (hB₂ : ∀ x, |ψ₂ x| ≤ B₂) (hle : ∀ x, ψ₁ x ≤ ψ₂ x) :
    limitLocalAvg p ψ₁ ≤ limitLocalAvg p ψ₂ := by
  have hae₁ := ae_empiricalMeasure_tendsto_limitLocalAvg_dirac_of_isFiniteTree hp0 hp1
    isFiniteTree_rootTreeClass h₁.choose h₁.choose_spec hB₁
  have hae₂ := ae_empiricalMeasure_tendsto_limitLocalAvg_dirac_of_isFiniteTree hp0 hp1
    isFiniteTree_rootTreeClass h₂.choose h₂.choose_spec hB₂
  obtain ⟨ω, hω₁, hω₂⟩ := (hae₁.and hae₂).exists
  refine le_of_tendsto_of_tendsto hω₁ hω₂ (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [empiricalMeasure_integral, empiricalMeasure_integral]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hle (ω t)) (by positivity)

/-- Nonnegativity of `limitLocalAvg p` for nonnegative bounded local functions (`0 < p ≤ 1`). -/
theorem limitLocalAvg_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {ψ : RootedTreeClass → ℝ}
    (hψ : IsLocalFunction ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) (hnn : ∀ x, 0 ≤ ψ x) :
    0 ≤ limitLocalAvg p ψ := by
  have h0 := limitLocalAvg_mono hp0 hp1 (isLocalFunction_const 0) hψ
    (fun _ ↦ by norm_num : ∀ x : RootedTreeClass, |(0 : ℝ)| ≤ 0) hB hnn
  rwa [limitLocalAvg_const] at h0

/-- Bound preservation `|limitLocalAvg p ψ| ≤ B` for bounded local functions (`0 < p ≤ 1`). -/
theorem abs_limitLocalAvg_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {ψ : RootedTreeClass → ℝ}
    (hψ : IsLocalFunction ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) : |limitLocalAvg p ψ| ≤ B := by
  rw [abs_le]
  have h1 := limitLocalAvg_mono hp0 hp1 (isLocalFunction_const (-B)) hψ
    (fun _ ↦ by rw [abs_neg] : ∀ _ : RootedTreeClass, |-B| ≤ |B|)
    hB (fun x ↦ (abs_le.mp (hB x)).1)
  have h2 := limitLocalAvg_mono hp0 hp1 hψ (isLocalFunction_const B) hB
    (fun _ ↦ le_rfl : ∀ _ : RootedTreeClass, |B| ≤ |B|) (fun x ↦ (abs_le.mp (hB x)).2)
  rw [limitLocalAvg_const] at h1 h2
  exact ⟨h1, h2⟩

end LimitLocalAvgAPI

/-! ### 3. Linear Speed of the BGRW (`Theorem 6.2` and `Theorem 1.1`) -/

section LinearSpeed

/-- Asymptotic linear speed `c(p) := ℳ_p(speedLocalFn p)` of the BGRW process (`finiteinfinite.tex`
eq. `\label{eq:convpsi}`). -/
noncomputable def bgrwSpeed (p : ℝ) : ℝ := limitLocalAvg p (speedLocalFn p)

/-- Definitional expansion of `bgrwSpeed`. -/
theorem bgrwSpeed_def (p : ℝ) : bgrwSpeed p = limitLocalAvg p (speedLocalFn p) := by rfl

private lemma ae_bgrwLaw_finite_visits_pos (μ : Measure BGRWState)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ᵐ ω ∂bgrwLaw μ p, ({t : ℕ | (ω t).posNat = (ω 0).posNat}).Finite := by
  let E : Set (ℕ → BGRWState) := {ω | ({t : ℕ | (ω t).posNat = (ω 0).posNat}).Finite}
  have hE_eq : E = ⋃ N : ℕ, ⋂ t : ℕ, ⋂ (_ : N ≤ t), {ω | (ω t).posNat ≠ (ω 0).posNat} := by
    ext ω
    simp only [E, mem_ofPred_eq, mem_iUnion, mem_iInter, ne_eq]
    refine ⟨fun hfin ↦ ?_, fun ⟨N, hN⟩ ↦ (Set.finite_lt_nat N).subset fun t ht ↦ ?_⟩
    · obtain ⟨M, hM⟩ := hfin.bddAbove
      exact ⟨M + 1, fun t ht heq ↦ absurd (Nat.lt_succ_of_le (hM heq)) (not_lt.mpr ht)⟩
    · by_contra hle
      exact hN t (not_lt.mp hle) ht
  have hEm : MeasurableSet E := by
    rw [hE_eq]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_eq_fun (measurable_posNat.comp (measurable_pi_apply t))
        (measurable_posNat.comp (measurable_pi_apply 0))).compl
  have hbind : bgrwLaw μ p = μ.bind (fun s₀ ↦ bgrwStateLaw s₀ p) := by
    rw [bgrwLaw_def, Measure.markovChainLaw_eq_comp]
    congr 1; ext s₀; rw [Kernel.markovChainKernel_apply, bgrwStateLaw_def, bgrwLaw_def]
  have hm_ker : Measurable (fun s₀ : BGRWState ↦ bgrwStateLaw s₀ p) := by
    have hker : (fun s₀ : BGRWState ↦ bgrwStateLaw s₀ p) = ⇑((bgrwKernel p).markovChainKernel) := by
      ext1 s₀; rw [Kernel.markovChainKernel_apply, bgrwStateLaw_def, bgrwLaw_def]
    exact hker ▸ Kernel.measurable _
  have hnull_s : ∀ s₀ : BGRWState, bgrwStateLaw s₀ p Eᶜ = 0 := fun s₀ ↦ by
    refine ae_iff.mp ?_
    filter_upwards [bgrwStateLaw_ae_zero s₀ p,
      ae_tendsto_distNat_atTop hp0 hp1 s₀ s₀.posNat_mem_verts] with ω h0 hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hlim) 1)
    change ({t : ℕ | (ω t).posNat = (ω 0).posNat}).Finite
    refine (Set.finite_lt_nat N).subset fun t ht ↦ ?_
    by_contra hle
    have hge := hN t (not_lt.mp hle)
    rw [h0] at ht
    change (ω t).posNat = s₀.posNat at ht
    rw [ht, BGRWState.distNat_self] at hge
    omega
  rw [ae_iff, show {a : ℕ → BGRWState | ¬({t : ℕ | (a t).posNat = (a 0).posNat}).Finite} = Eᶜ
      from rfl,
    hbind, Measure.bind_apply hEm.compl hm_ker.aemeasurable]
  exact (lintegral_eq_zero_iff' ((Measure.measurable_coe hEm.compl).comp hm_ker).aemeasurable).mpr
    (ae_of_all _ hnull_s)

/-- **Linear speed on labeled `BGRWState` chains (`Theorem 6.2`)**: for `0 < p ≤ 1` and any
probability measure `μ` on `BGRWState` whose quotient law `μ.map toTreeClass` is `p`-escapable,
`dist_{T_n}(X_n, X_0) / n → bgrwSpeed p` holds `ℙ_{μ, p}`-almost surely. -/
theorem ae_tendsto_distNat_div_bgrwSpeed_of_isPEscapable (μ : Measure BGRWState)
    [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : IsPEscapable p (μ.map BGRWState.toTreeClass)) :
    ∀ᵐ ω ∂bgrwLaw μ p,
      Tendsto (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat (ω 0).posNat : ℝ) / (n : ℝ))
        atTop (𝓝 (bgrwSpeed p)) := by
  have _ : IsProbabilityMeasure (μ.map BGRWState.toTreeClass) :=
    (Measure.isProbabilityMeasure_map_iff measurable_toTreeClass.aemeasurable).mpr inferInstance
  have htree_lim := ae_empiricalMeasure_tendsto_of_isPEscapable
    (μ.map BGRWState.toTreeClass) hp0 hp1 hμ 1 (isRLocal_speedLocalFn p)
    (abs_speedLocalFn_le_one hp0.le hp1)
  let M : (ℕ → BGRWState) → (ℕ → RootedTreeClass) := fun ω t ↦ (ω t).toTreeClass
  have hM : Measurable M := measurable_pi_iff.mpr fun t ↦
    measurable_toTreeClass.comp (measurable_pi_apply t)
  let C : Set (ℕ → RootedTreeClass) := {η |
    Tendsto (fun n : ℕ ↦ ∫ x, speedLocalFn p x ∂(empiricalMeasure n η : Measure RootedTreeClass))
      atTop (𝓝 (bgrwSpeed p))}
  have hCm : MeasurableSet C := measurableSet_tendsto_fun
    (fun n ↦ measurable_integral_empiricalMeasure n (measurable_speedLocalFn p)) measurable_const
  have hconv : ∀ᵐ ω ∂bgrwLaw μ p,
      Tendsto (fun n : ℕ ↦
        ∫ x, speedLocalFn p x ∂(empiricalMeasure n (fun t ↦ (ω t).toTreeClass) :
          Measure RootedTreeClass)) atTop (𝓝 (bgrwSpeed p)) := by
    rw [← bgrwLaw_map_toTreeClass μ p] at htree_lim
    exact (ae_map_iff hM.aemeasurable hCm).mp htree_lim
  exact ae_tendsto_distNat_div_of_empirical_tendsto hp0.le hp1 μ (fun s ↦ s.posNat)
    measurable_posNat (ae_of_all _ fun s ↦ s.posNat_mem_verts)
    (ae_bgrwLaw_finite_visits_pos μ hp0 hp1) hconv

/-- For every `0 < p ≤ 1`, the BGRW speed satisfies `0 < bgrwSpeed p ≤ p`. -/
theorem bgrwSpeed_pos_and_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < bgrwSpeed p ∧ bgrwSpeed p ≤ p := by
  let s₀ := pathBGRWState 0
  have hs₀_esc : IsPEscapable p ((Measure.dirac s₀).map BGRWState.toTreeClass) := by
    rw [Measure.map_dirac' measurable_toTreeClass]
    exact isPEscapable_of_isFiniteBGRW hp0 hp1 (isFiniteBGRW_pathBGRWState 0)
  have hlim_law := ae_tendsto_distNat_div_bgrwSpeed_of_isPEscapable (Measure.dirac s₀) hp0 hp1
    hs₀_esc
  have hlim : ∀ᵐ ω ∂bgrwStateLaw s₀ p,
      Tendsto (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat 0 : ℝ) / (n : ℝ))
        atTop (𝓝 (bgrwSpeed p)) := by
    have hlim' : ∀ᵐ ω ∂bgrwStateLaw s₀ p,
        Tendsto (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat (ω 0).posNat : ℝ) / (n : ℝ))
          atTop (𝓝 (bgrwSpeed p)) := by
      rw [bgrwStateLaw_def]; exact hlim_law
    filter_upwards [bgrwStateLaw_ae_zero s₀ p, hlim'] with ω h0 hl
    simpa [s₀, h0, posNat_pathBGRWState] using hl
  have hle_p : bgrwSpeed p ≤ p := speed_le_p_of_tendsto_pathZero hp0.le hp1 hlim
  obtain ⟨c_low, hc_low, hlinf_all⟩ := exists_liminf_distNat_div_ge hp0 hp1
  have hlinf := hlinf_all s₀ (root := 0) (by simp [s₀, verts_pathBGRWState])
  obtain ⟨ω, hω_lim, hω_inf⟩ := (hlim.and hlinf).exists
  have hliminf_eq : liminf (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat 0 : ℝ) / (n : ℝ)) atTop =
      bgrwSpeed p := hω_lim.liminf_eq
  rw [hliminf_eq] at hω_inf
  exact ⟨lt_of_lt_of_le hc_low hω_inf, hle_p⟩

/-- Strict positivity of the BGRW speed: `0 < bgrwSpeed p` for all `0 < p ≤ 1`. -/
theorem zero_lt_bgrwSpeed {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : 0 < bgrwSpeed p :=
  (bgrwSpeed_pos_and_le hp0 hp1).1

/-- Speed upper bound: `bgrwSpeed p ≤ p` for all `0 < p ≤ 1`. -/
theorem bgrwSpeed_le_p {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : bgrwSpeed p ≤ p :=
  (bgrwSpeed_pos_and_le hp0 hp1).2

/-- Distance-from-start projection `(ω n).distNat (ω n).posNat s.posNat` for a trajectory started
from `s : BGRWState`. -/
noncomputable def distProj (s : BGRWState) (ω : ℕ → BGRWState) (n : ℕ) : ℕ :=
  (ω n).distNat (ω n).posNat s.posNat

/-- `distProj s : (ℕ → BGRWState) → (ℕ → ℕ)` is measurable for every `s : BGRWState`. -/
@[fun_prop] theorem measurable_distProj (s : BGRWState) : Measurable (distProj s) :=
  Measurable.of_eval fun n ↦ (measurable_distNat_posNat s.posNat).comp (measurable_pi_apply n)

private lemma nonempty_closedBall_pointedIso_of_treeBall_eq {n : ℕ} {s₁ s₂ : BGRWState}
    (hball : treeBall n s₁.toTreeClass = treeBall n s₂.toTreeClass) :
    Nonempty (PointedIso (s₁.graph.closedBallGraph s₁.pos n) (s₁.graph.closedBallRoot s₁.pos n)
      (s₂.graph.closedBallGraph s₂.pos n) (s₂.graph.closedBallRoot s₂.pos n)) := by
  have hmk : RootedCountableClass.mk
      (RootedCountableGraph.ofCountable (s₁.graph.closedBallGraph s₁.pos n)
        (isTree_closedBallGraph s₁.isTree s₁.pos n).connected (s₁.graph.closedBallRoot s₁.pos n)) =
      RootedCountableClass.mk
      (RootedCountableGraph.ofCountable (s₂.graph.closedBallGraph s₂.pos n)
        (isTree_closedBallGraph s₂.isTree s₂.pos n).connected
        (s₂.graph.closedBallRoot s₂.pos n)) := by
    have h1 := congrArg (fun z : RootedTreeClass ↦ z.1.1) hball
    rw [BGRWState.toTreeClass_def, BGRWState.toTreeClass_def,
      treeBall_mkTreeClass, treeBall_mkTreeClass] at h1
    exact (mkTreeClass_val _ _ _ _).symm.trans (h1.trans (mkTreeClass_val _ _ _ _))
  obtain ⟨e₀⟩ := RootedCountableClass.mk_eq_iff.mp hmk
  exact ⟨(RootedCountableGraph.ofCountablePointedIso (s₁.graph.closedBallGraph s₁.pos n)
      (isTree_closedBallGraph s₁.isTree s₁.pos n).connected
      (s₁.graph.closedBallRoot s₁.pos n)).trans
    (e₀.trans (RootedCountableGraph.ofCountablePointedIso (s₂.graph.closedBallGraph s₂.pos n)
      (isTree_closedBallGraph s₂.isTree s₂.pos n).connected
      (s₂.graph.closedBallRoot s₂.pos n)).symm)⟩

private lemma map_distProj_cylinder_eq_of_treeBall_eq (p : ℝ) {n : ℕ} {s₁ s₂ : BGRWState}
    (hball : treeBall n s₁.toTreeClass = treeBall n s₂.toTreeClass) (c : Fin (n + 1) → ℕ) :
    ((bgrwStateLaw s₁ p).map (distProj s₁)) {f : ℕ → ℕ | ∀ i : Fin (n + 1), f i.1 = c i} =
      ((bgrwStateLaw s₂ p).map (distProj s₂)) {f : ℕ → ℕ | ∀ i : Fin (n + 1), f i.1 = c i} := by
  let A : Set (ℕ → ℕ) := {f | ∀ i : Fin (n + 1), f i.1 = c i}
  have hAm : MeasurableSet A := by
    rw [show A = ⋂ i : Fin (n + 1), (fun f : ℕ → ℕ ↦ f i.1) ⁻¹' {c i} by ext; simp [A]]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) (measurableSet_singleton _)
  have hpre : ∀ s : BGRWState,
      distProj s ⁻¹' A =
        (fun ω (i : Fin (n + 1)) ↦ (ω i.1).distNat (ω i.1).posNat s.posNat) ⁻¹' {c} :=
    fun s ↦ by
      ext ω
      simp [A, distProj, funext_iff]
  obtain ⟨e⟩ := nonempty_closedBall_pointedIso_of_treeBall_eq hball
  let y₁ : s₁.graph.closedBallSet s₁.pos n := s₁.graph.closedBallRoot s₁.pos n
  have hy₁_val : y₁.1.1 = s₁.posNat := by
    rw [closedBallRoot_val, BGRWState.posNat_def]
  have hey₁_val : (e y₁).1.1 = s₂.posNat := by
    dsimp only [y₁]
    rw [e.map_root, closedBallRoot_val, BGRWState.posNat_def]
  rw [Measure.map_apply (measurable_distProj s₁) hAm,
    Measure.map_apply (measurable_distProj s₂) hAm, hpre s₁, hpre s₂, ← hy₁_val, ← hey₁_val]
  exact bgrwStateLaw_eq_of_closedBall_pointedIso p le_rfl e y₁ {c}

private def prefixCylSet : Set (Set (ℕ → ℕ)) :=
  insert ∅ {A | ∃ (n : ℕ) (c : Fin (n + 1) → ℕ),
    A = {f : ℕ → ℕ | ∀ i : Fin (n + 1), f i.1 = c i}}

private lemma isPiSystem_prefixCylSet : IsPiSystem prefixCylSet := by
  rintro A (rfl | ⟨n₁, c₁, rfl⟩) B (rfl | ⟨n₂, c₂, rfl⟩) hne
  · simp at hne
  · simp at hne
  · simp at hne
  · obtain ⟨f₀, hf₁, hf₂⟩ := hne
    rcases le_total n₁ n₂ with hle | hle
    · refine Or.inr ⟨n₂, c₂, Subset.antisymm (fun _ h ↦ h.2) (fun f hf ↦ ⟨fun i ↦ ?_, hf⟩)⟩
      have h1 := hf₁ i
      have h2 := hf₂ ⟨i.1, by omega⟩
      have h3 := hf ⟨i.1, by omega⟩
      exact h3.trans (h2.symm.trans h1)
    · refine Or.inr ⟨n₁, c₁, Subset.antisymm (fun _ h ↦ h.1) (fun f hf ↦ ⟨hf, fun i ↦ ?_⟩)⟩
      have h1 := hf₁ ⟨i.1, by omega⟩
      have h2 := hf₂ i
      have h3 := hf ⟨i.1, by omega⟩
      exact h3.trans (h1.symm.trans h2)

private lemma generateFrom_prefixCylSet :
    (inferInstance : MeasurableSpace (ℕ → ℕ)) = MeasurableSpace.generateFrom prefixCylSet := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, S, _, rfl⟩
    have hpre : Function.eval n ⁻¹' S = ⋃ k ∈ S, (fun f : ℕ → ℕ ↦ f n) ⁻¹' {k} := by
      ext f; simp
    rw [hpre]
    refine MeasurableSet.biUnion (Set.to_countable S) fun k _ ↦ ?_
    have hcyl : (fun f : ℕ → ℕ ↦ f n) ⁻¹' {k} =
        ⋃ (c : Fin (n + 1) → ℕ) (_ : c (Fin.last n) = k),
          {f : ℕ → ℕ | ∀ i : Fin (n + 1), f i.1 = c i} := by
      ext f
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
      refine ⟨fun hfn ↦ ⟨fun i ↦ f i.1, by simp [hfn], fun i ↦ rfl⟩,
        fun ⟨c, hc, hf⟩ ↦ (hf (Fin.last n)).trans (by simpa using hc)⟩
    rw [hcyl]
    exact MeasurableSet.iUnion fun c ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨n, c, rfl⟩)
  · rintro A (rfl | ⟨n, c, rfl⟩)
    · exact MeasurableSet.empty
    · rw [show {f : ℕ → ℕ | ∀ i : Fin (n + 1), f i.1 = c i} =
          ⋂ i : Fin (n + 1), (fun f : ℕ → ℕ ↦ f i.1) ⁻¹' {c i} by ext; simp]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) (measurableSet_singleton _)

private lemma measurable_treeBGRWDistStep (p : ℝ) :
    Measurable fun x : RootedTreeClass ↦
      (bgrwStateLaw (repBGRWState x) p).map (distProj (repBGRWState x)) := by
  let κ : RootedTreeClass → Measure (ℕ → ℕ) := fun x ↦
    (bgrwStateLaw (repBGRWState x) p).map (distProj (repBGRWState x))
  have _ : ∀ x, IsProbabilityMeasure (κ x) := fun x ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_distProj (repBGRWState x)).aemeasurable).mpr
      inferInstance
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_prefixCylSet
    isPiSystem_prefixCylSet ?_
  rintro A (rfl | ⟨n, c, rfl⟩)
  · simp only [measure_empty]; exact measurable_const
  · let φ : RootedTreeClass → ℝ := fun x ↦ (κ x).real {f : ℕ → ℕ | ∀ i : Fin (n + 1), f i.1 = c i}
    have hloc : IsRLocal n φ := fun x ↦ by
      dsimp only [φ, κ]
      rw [Measure.real_def, Measure.real_def]
      congr 1
      refine map_distProj_cylinder_eq_of_treeBall_eq p ?_ c
      rw [repBGRWState_toTreeClass, repBGRWState_toTreeClass, treeBall_idem]
    have heq : (fun x ↦ κ x {f : ℕ → ℕ | ∀ i : Fin (n + 1), f i.1 = c i}) =
        fun x ↦ ENNReal.ofReal (φ x) := funext fun x ↦ by
      dsimp only [φ]
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [heq]
    exact ENNReal.measurable_ofReal.comp hloc.measurable

/-- Canonical quotient BGRW distance-trajectory Markov kernel `RootedTreeClass ↝ (ℕ → ℕ)`
assigning to `[T, o]` the law of `(dist_{T_n}(X_n, o))_{n ∈ ℕ}`. -/
noncomputable def treeBGRWDistKernel (p : ℝ) : Kernel RootedTreeClass (ℕ → ℕ) :=
  ⟨fun x ↦ (bgrwStateLaw (repBGRWState x) p).map (distProj (repBGRWState x)),
    measurable_treeBGRWDistStep p⟩

/-- `treeBGRWDistKernel p` is a Markov kernel for every real parameter `p`. -/
instance instIsMarkovKernelTreeBGRWDistKernel (p : ℝ) :
    IsMarkovKernel (treeBGRWDistKernel p) :=
  ⟨fun x ↦ (Measure.isProbabilityMeasure_map_iff
    (measurable_distProj (repBGRWState x)).aemeasurable).mpr inferInstance⟩

/-- Representative independence: pushing `bgrwStateLaw s p` along `distProj s` yields
`treeBGRWDistKernel p s.toTreeClass`. -/
theorem bgrwStateLaw_map_distProj_eq (p : ℝ) (s : BGRWState) :
    (bgrwStateLaw s p).map (distProj s) = treeBGRWDistKernel p s.toTreeClass := by
  have _ : IsProbabilityMeasure ((bgrwStateLaw s p).map (distProj s)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_distProj s).aemeasurable).mpr inferInstance
  refine ext_of_generate_finite prefixCylSet generateFrom_prefixCylSet
    isPiSystem_prefixCylSet ?_ (by simp)
  rintro A (rfl | ⟨n, c, rfl⟩)
  · simp
  · refine map_distProj_cylinder_eq_of_treeBall_eq p ?_ c
    rw [repBGRWState_toTreeClass]

/-- Canonical quotient BGRW distance-trajectory law `μ ↦ μ.bind (treeBGRWDistKernel p)` on
`ℕ → ℕ` for an initial distribution `μ` on `RootedTreeClass`. -/
noncomputable def treeBGRWDistLaw (μ : Measure RootedTreeClass) (p : ℝ) : Measure (ℕ → ℕ) :=
  μ.bind (treeBGRWDistKernel p)

/-- `treeBGRWDistLaw μ p` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureTreeBGRWDistLaw (μ : Measure RootedTreeClass)
    [IsProbabilityMeasure μ] (p : ℝ) : IsProbabilityMeasure (treeBGRWDistLaw μ p) := by
  rw [treeBGRWDistLaw]
  infer_instance

/-- For any deterministic labeled start `s`, `treeBGRWDistLaw (Measure.dirac s.toTreeClass) p`
equals the pushforward of `bgrwStateLaw s p` along `distProj s`. -/
theorem treeBGRWDistLaw_dirac_eq_map (s : BGRWState) (p : ℝ) :
    treeBGRWDistLaw (Measure.dirac s.toTreeClass) p = (bgrwStateLaw s p).map (distProj s) := by
  rw [treeBGRWDistLaw, Measure.dirac_bind (Kernel.measurable _), bgrwStateLaw_map_distProj_eq]

/-- Pointwise disintegration of `p`-escapability: if `μ` is `p`-escapable, then `μ`-almost every
initial tree `x` has `IsPEscapable p (Measure.dirac x)`. -/
theorem ae_isPEscapable_dirac_of_isPEscapable (μ : Measure RootedTreeClass) {p : ℝ}
    (hμ : IsPEscapable p μ) : ∀ᵐ x ∂μ, IsPEscapable p (Measure.dirac x) := by
  have hm : AEMeasurable (fun x : RootedTreeClass ↦ treeBGRWLaw (Measure.dirac x) p) μ := by
    have heq : (fun x : RootedTreeClass ↦ (treeBGRWKernel p).markovChainKernel x) =
        fun x : RootedTreeClass ↦ treeBGRWLaw (Measure.dirac x) p := funext fun x ↦ by
      rw [treeBGRWLaw_def, Kernel.markovChainKernel_apply]
    rw [← heq]
    exact (treeBGRWKernel p).markovChainKernel.measurable.aemeasurable
  have hℓ : ∀ ℓ : ℕ, ∀ᵐ x ∂μ, 1 ≤ ℓ → ∀ᵐ ω ∂treeBGRWLaw (Measure.dirac x) p,
      tauPath ℓ ω < ⊤ := fun ℓ ↦ by
    by_cases h1 : 1 ≤ ℓ
    · have hbind : ∀ᵐ ω ∂μ.bind (fun x ↦ treeBGRWLaw (Measure.dirac x) p), tauPath ℓ ω < ⊤ := by
        rw [← treeBGRWLaw_eq_bind_dirac]
        exact hμ ℓ h1
      exact (Measure.ae_ae_of_ae_bind hm hbind).mono fun _ hx _ ↦ hx
    · exact ae_of_all _ fun _ h ↦ (h1 h).elim
  simpa only [isPEscapable_iff] using ae_all_iff.mpr hℓ

/-- **Theorem 6.2 (`arXiv:1709.10506`, `finiteinfinite.tex` §6.2)** on `RootedTreeClass`:
for every `0 < p ≤ 1` and every `p`-escapable measure `μ` on `RootedTreeClass`, the normalized
root-distance process converges almost surely under `treeBGRWDistLaw μ p` to `bgrwSpeed p`. -/
theorem ae_tendsto_distNat_div_bgrwSpeed_tree_of_isPEscapable (μ : Measure RootedTreeClass)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : IsPEscapable p μ) :
    ∀ᵐ d ∂treeBGRWDistLaw μ p,
      Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 (bgrwSpeed p)) := by
  let S : Set (ℕ → ℕ) := {d | Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 (bgrwSpeed p))}
  have hSm : MeasurableSet S := measurableSet_tendsto_fun
    (fun n ↦ (measurable_from_nat.comp (measurable_pi_apply n)).div_const _) measurable_const
  have hae_x : ∀ᵐ x ∂μ, treeBGRWDistKernel p x Sᶜ = 0 := by
    filter_upwards [ae_isPEscapable_dirac_of_isPEscapable μ hμ] with x hx
    have hmap_esc :
        IsPEscapable p ((Measure.dirac (repBGRWState x)).map BGRWState.toTreeClass) := by
      rwa [Measure.map_dirac' measurable_toTreeClass, repBGRWState_toTreeClass]
    have hraw := ae_tendsto_distNat_div_bgrwSpeed_of_isPEscapable (Measure.dirac (repBGRWState x))
      hp0 hp1 hmap_esc
    have hstate : ∀ᵐ ω ∂bgrwStateLaw (repBGRWState x) p, distProj (repBGRWState x) ω ∈ S := by
      have hraw' : ∀ᵐ ω ∂bgrwStateLaw (repBGRWState x) p,
          Tendsto (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat (ω 0).posNat : ℝ) / (n : ℝ))
            atTop (𝓝 (bgrwSpeed p)) := by
        rw [bgrwStateLaw_def]; exact hraw
      filter_upwards [hraw', bgrwStateLaw_ae_zero (repBGRWState x) p] with ω hω h0
      simpa [S, distProj, h0] using hω
    refine ae_iff.mp ?_
    change ∀ᵐ d ∂(bgrwStateLaw (repBGRWState x) p).map (distProj (repBGRWState x)), d ∈ S
    exact (ae_map_iff (measurable_distProj (repBGRWState x)).aemeasurable hSm).mpr hstate
  rw [ae_iff,
    show {d : ℕ → ℕ | ¬Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 (bgrwSpeed p))} = Sᶜ
      from rfl,
    treeBGRWDistLaw, Measure.bind_apply hSm.compl (Kernel.measurable _).aemeasurable]
  refine (lintegral_eq_zero_iff'
    ((Kernel.measurable_coe _ hSm.compl).aemeasurable)).mpr ?_
  filter_upwards [hae_x] with x hx
  exact hx

/-- **Theorem 1.1 (`arXiv:1709.10506`, `\label{thm:positivespeed}`, `intro.tex:28-30`)** on
`BGRWState`: for any `0 < p ≤ 1` and any finite initial state `s₀`,
`dist_{T_n}(X_n, x_0) / n → bgrwSpeed p` holds `ℙ_{s₀, p}`-almost surely. -/
theorem ae_tendsto_distNat_div_bgrwSpeed_of_isFiniteBGRW {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {s₀ : BGRWState} (hs₀ : IsFiniteBGRW s₀) :
    ∀ᵐ ω ∂bgrwStateLaw s₀ p,
      Tendsto (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat s₀.posNat : ℝ) / (n : ℝ))
        atTop (𝓝 (bgrwSpeed p)) := by
  have hmap_esc : IsPEscapable p ((Measure.dirac s₀).map BGRWState.toTreeClass) := by
    rw [Measure.map_dirac' measurable_toTreeClass]
    exact isPEscapable_of_isFiniteBGRW hp0 hp1 hs₀
  have hraw : ∀ᵐ ω ∂bgrwStateLaw s₀ p,
      Tendsto (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat (ω 0).posNat : ℝ) / (n : ℝ))
        atTop (𝓝 (bgrwSpeed p)) := by
    rw [bgrwStateLaw_def]
    exact ae_tendsto_distNat_div_bgrwSpeed_of_isPEscapable (Measure.dirac s₀) hp0 hp1 hmap_esc
  filter_upwards [bgrwStateLaw_ae_zero s₀ p, hraw] with ω h0 hω
  simpa [h0] using hω

/-- **Theorem 1.1 (`arXiv:1709.10506`, `\label{thm:positivespeed}`)** existential statement for
any finite initial `BGRWState`. -/
theorem exists_bgrwSpeed_of_isFiniteBGRW {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ p ∧ ∀ (s₀ : BGRWState), IsFiniteBGRW s₀ →
      ∀ᵐ ω ∂bgrwStateLaw s₀ p,
        Tendsto (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat s₀.posNat : ℝ) / (n : ℝ))
          atTop (𝓝 c) :=
  ⟨bgrwSpeed p, zero_lt_bgrwSpeed hp0 hp1, bgrwSpeed_le_p hp0 hp1,
    fun _ hs₀ ↦ ae_tendsto_distNat_div_bgrwSpeed_of_isFiniteBGRW hp0 hp1 hs₀⟩

/-- **Theorem 1.1 (`arXiv:1709.10506`, `\label{thm:positivespeed}`)** for arbitrary finite rooted
`SimpleGraph` trees via `BGRWState.ofFiniteTree`. -/
theorem ae_tendsto_distNat_div_bgrwSpeed_ofFiniteTree {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hTree : G.IsTree) (x₀ : V) :
    ∀ᵐ ω ∂bgrwStateLaw (BGRWState.ofFiniteTree G hTree x₀) p,
      Tendsto (fun n : ℕ ↦
        ((ω n).distNat (ω n).posNat (BGRWState.ofFiniteTree G hTree x₀).posNat : ℝ) / (n : ℝ))
        atTop (𝓝 (bgrwSpeed p)) :=
  ae_tendsto_distNat_div_bgrwSpeed_of_isFiniteBGRW hp0 hp1
    (BGRWState.isFiniteBGRW_ofFiniteTree G hTree x₀)

end LinearSpeed

end Papers.arxiv_1709_10506
