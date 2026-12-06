module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Chen, Jie Shen, Li-Lian Wang,
   "Laguerre Functions and Their Applications to Tempered Fractional Differential Equations on
   Infinite Intervals", arXiv:1703.04942 (v1), https://arxiv.org/abs/1703.04942. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Papers.arxiv_1703_04942.HalfLineTFDE.ZeroExtension

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Function.Lp.CastMeasure

/-!
# Half-Line Tempered Sobolev Spaces, Bilinear Form, and Weak Formulation (`arXiv:1703.04942`, §4.2)

Formalizes the half-line tempered Sobolev spaces, GLF approximation subspace, and bilinear form
from Section 4.2 (`L3306–L3364`, `\label{weakformhalf}`, `\label{Apq}`) of Chen–Shen–Wang
(`arXiv:1703.04942v1`):

* Half-line spaces $H^{\mu, \lambda}(\mathbb{R}^+)$ (`MemHalfLineTemperedH`,
  `halfLineTemperedHSubmodule`) and $H_0^{\mu, \lambda}(\mathbb{R}^+)$
  (`halfLineTemperedHZeroSubmodule`) with test-function embedding `testFunctionHalfLp` and
  nontrivial bump witness `halfLineBumpTest`.
* Finite-dimensional GLF subspace `halfLineBasisSubspace`, linear independence, exact dimension
  $N + 1$, embedding into $H^{\mu, \lambda}(\mathbb{R}^+)$, and homogeneous boundary decay at
  $0^+$ and $\infty$.
* Half-line bilinear form `halfLineBilinearForm`, integral equivalence on basis functions,
  Plancherel accretivity `halfLineBilinearForm_accretive`, and weak formulation `HalfLineWeakSol`.

## Main declarations

* `MemHalfLineTemperedH`, `halfLineTemperedHSeminorm`, `halfLineTemperedHNorm`,
  `halfLineTemperedHSubmodule`, `halfLineOpen`, `testFunctionHalfLp`,
  `halfLineTemperedHZeroSubmodule`, `halfLineBumpTest`.
* `linearIndependent_halfLineBasisLp`, `halfLineBasisSubspace`, `finrank_halfLineBasisSubspace`,
  `memHalfLineTemperedH_halfLineBasisLp`, `halfLineBasisSubspace_le_H`,
  `tendsto_halfLineBasis_zero_right`, `tendsto_halfLineBasis_atTop`,
  `tendsto_halfLineBasis_combo_zero_and_atTop`.
* `halfLineBilinearForm`, `halfLineBilinearForm_eq_setIntegral_basis`,
  `halfLineBilinearForm_accretive`, `HalfLineWeakSol`.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* §4.2 (`L3306–L3364`, `\label{weakformhalf}`, `\label{Apq}`): `MemHalfLineTemperedH`,
  `halfLineTemperedHSeminorm`, `halfLineTemperedHNorm`, `halfLineTemperedHSubmodule`,
  `halfLineTemperedHZeroSubmodule`, `halfLineBilinearForm`, `halfLineBilinearForm_accretive`,
  `halfLineBasisSubspace`, `HalfLineWeakSol`.
-/

public section

noncomputable section

open Complex Filter Finset FourierTransform MeasureTheory Polynomial Set
open scoped Distributions ENNReal InnerProductSpace Real SchwartzMap Topology

namespace Papers.arxiv_1703_04942

section HalfLineSpacesAndForm

private lemma memTemperedSobolev_mono {s r lam : ℝ} (hsr : s ≤ r) (hlam : 0 < lam)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev r lam u) :
    MemTemperedSobolev s lam u := by
  rw [memTemperedSobolev_iff_integrable hlam] at hu ⊢
  refine (hu.const_mul ((lam ^ 2) ^ (s - r))).mono'
    ((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (angularFourierLp u)).norm.pow 2)) (.of_forall fun ξ ↦ ?_)
  have hpos : 0 < lam ^ 2 + ξ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have hrpow : (lam ^ 2 + ξ ^ 2) ^ s ≤ (lam ^ 2) ^ (s - r) * (lam ^ 2 + ξ ^ 2) ^ r := by
    rw [show (lam ^ 2 + ξ ^ 2) ^ s = (lam ^ 2 + ξ ^ 2) ^ (s - r) * (lam ^ 2 + ξ ^ 2) ^ r by
      rw [← Real.rpow_add hpos, sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hlam)
      (le_add_of_nonneg_right (sq_nonneg ξ)) (sub_nonpos.mpr hsr)) (Real.rpow_nonneg hpos.le r)
  calc (lam ^ 2 + ξ ^ 2) ^ s * ‖angularFourierLp u ξ‖ ^ 2
      ≤ ((lam ^ 2) ^ (s - r) * (lam ^ 2 + ξ ^ 2) ^ r) * ‖angularFourierLp u ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hrpow (sq_nonneg _)
    _ = (lam ^ 2) ^ (s - r) * ((lam ^ 2 + ξ ^ 2) ^ r * ‖angularFourierLp u ξ‖ ^ 2) := by ring

/-- Half-line tempered fractional Sobolev space membership $u \in H^{\mu, \lambda}(\mathbb{R}^+)$.
-/
def MemHalfLineTemperedH (μ lam : ℝ) (u : Lp ℝ 2 (laguerreWeight 0)) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ μ → MemTemperedSobolev s lam (halfLineZeroExtLp u)

/-- Unapplied definitional expansion of `MemHalfLineTemperedH`. -/
theorem memHalfLineTemperedH_def :
    MemHalfLineTemperedH = fun μ lam u ↦
      ∀ s : ℝ, 0 < s → s ≤ μ → MemTemperedSobolev s lam (halfLineZeroExtLp u) := by rfl

/-- Equivalence unfolding `MemHalfLineTemperedH`. -/
@[simp]
theorem memHalfLineTemperedH_iff {μ lam : ℝ} {u : Lp ℝ 2 (laguerreWeight 0)} :
    MemHalfLineTemperedH μ lam u ↔
      ∀ s : ℝ, 0 < s → s ≤ μ → MemTemperedSobolev s lam (halfLineZeroExtLp u) := by rfl

/-- For $\mu, \lambda > 0$, frequency monotonicity simplifies `MemHalfLineTemperedH μ lam u`
to `MemTemperedSobolev μ lam (halfLineZeroExtLp u)`. -/
theorem memHalfLineTemperedH_iff_memTemperedSobolev {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    {u : Lp ℝ 2 (laguerreWeight 0)} :
    MemHalfLineTemperedH μ lam u ↔ MemTemperedSobolev μ lam (halfLineZeroExtLp u) := by
  exact ⟨fun h ↦ h μ hμ le_rfl, fun hu _ _ hsm ↦ memTemperedSobolev_mono hsm hlam hu⟩

/-- Half-line tempered Sobolev seminorm
$|v|_{\mu, \lambda} = \|{}_0\mathrm{D}_x^{\mu, \lambda} v\|$. -/
def halfLineTemperedHSeminorm (μ lam : ℝ) (u : Lp ℝ 2 (laguerreWeight 0)) : ℝ :=
  ‖temperedDerivLeftInfLp μ lam (halfLineZeroExtLp u)‖

/-- Unapplied definitional expansion of `halfLineTemperedHSeminorm`. -/
theorem halfLineTemperedHSeminorm_def :
    halfLineTemperedHSeminorm = fun μ lam u ↦
      ‖temperedDerivLeftInfLp μ lam (halfLineZeroExtLp u)‖ := by rfl

/-- Pointwise evaluation of `halfLineTemperedHSeminorm`. -/
@[simp]
theorem halfLineTemperedHSeminorm_apply (μ lam : ℝ) (u : Lp ℝ 2 (laguerreWeight 0)) :
    halfLineTemperedHSeminorm μ lam u =
      ‖temperedDerivLeftInfLp μ lam (halfLineZeroExtLp u)‖ := by rfl

/-- Half-line tempered Sobolev norm $\|v\|_{\mu, \lambda} = (\|v\|^2 + |v|_{\mu, \lambda}^2)^{1/2}$.
-/
def halfLineTemperedHNorm (μ lam : ℝ) (u : Lp ℝ 2 (laguerreWeight 0)) : ℝ :=
  Real.sqrt (‖u‖ ^ 2 + halfLineTemperedHSeminorm μ lam u ^ 2)

/-- Unapplied definitional expansion of `halfLineTemperedHNorm`. -/
theorem halfLineTemperedHNorm_def :
    halfLineTemperedHNorm = fun μ lam u ↦
      Real.sqrt (‖u‖ ^ 2 + halfLineTemperedHSeminorm μ lam u ^ 2) := by rfl

/-- Pointwise evaluation of `halfLineTemperedHNorm`. -/
@[simp]
theorem halfLineTemperedHNorm_apply (μ lam : ℝ) (u : Lp ℝ 2 (laguerreWeight 0)) :
    halfLineTemperedHNorm μ lam u =
      Real.sqrt (‖u‖ ^ 2 + ‖temperedDerivLeftInfLp μ lam (halfLineZeroExtLp u)‖ ^ 2) := by rfl

/-- Nonnegativity of `halfLineTemperedHNorm`. -/
theorem halfLineTemperedHNorm_nonneg (μ lam : ℝ) (u : Lp ℝ 2 (laguerreWeight 0)) :
    0 ≤ halfLineTemperedHNorm μ lam u := Real.sqrt_nonneg _

/-- Squared identity $\|u\|_{\mu,\lambda}^2 = \|u\|^2 + |u|_{\mu,\lambda}^2$. -/
theorem halfLineTemperedHNorm_sq (μ lam : ℝ) (u : Lp ℝ 2 (laguerreWeight 0)) :
    halfLineTemperedHNorm μ lam u ^ 2 = ‖u‖ ^ 2 + halfLineTemperedHSeminorm μ lam u ^ 2 := by
  rw [halfLineTemperedHNorm_apply, halfLineTemperedHSeminorm_apply, Real.sq_sqrt (by positivity)]

/-- Vanishing of `halfLineTemperedHNorm` at `0`. -/
theorem halfLineTemperedHNorm_zero (μ lam : ℝ) : halfLineTemperedHNorm μ lam 0 = 0 := by
  simp [halfLineTemperedHNorm_apply, temperedDerivLeftInfLp_zero_fun]

/-- Absolute homogeneity $\|c \cdot u\|_{\mu,\lambda} = |c| \|u\|_{\mu,\lambda}$. -/
theorem halfLineTemperedHNorm_smul {μ lam : ℝ} (hμ : 0 < μ) (c : ℝ)
    {u : Lp ℝ 2 (laguerreWeight 0)} (hu : MemHalfLineTemperedH μ lam u) :
    halfLineTemperedHNorm μ lam (c • u) = |c| * halfLineTemperedHNorm μ lam u := by
  rw [halfLineTemperedHNorm_apply, halfLineTemperedHNorm_apply, norm_smul, Real.norm_eq_abs,
    halfLineZeroExtLp_smul_real_eq, temperedDerivLeftInfLp_smul (c : ℂ) (hu μ hμ le_rfl),
    norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg |c|), Real.sqrt_sq (abs_nonneg c)]

private lemma sqrt_add_sq_le (a b c d : ℝ) :
    Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤
      Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
  have hcs : a * c + b * d ≤ Real.sqrt ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a * d - b * c)])
  rw [Real.sqrt_mul (by positivity)] at hcs
  have hsq1 : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith [sq_nonneg (Real.sqrt (a ^ 2 + b ^ 2)), sq_nonneg (Real.sqrt (c ^ 2 + d ^ 2))]

/-- Triangle inequality $\|u + v\|_{\mu,\lambda} \le \|u\|_{\mu,\lambda} + \|v\|_{\mu,\lambda}$. -/
theorem halfLineTemperedHNorm_add_le {μ lam : ℝ} (hμ : 0 < μ) {u v : Lp ℝ 2 (laguerreWeight 0)}
    (hu : MemHalfLineTemperedH μ lam u) (hv : MemHalfLineTemperedH μ lam v) :
    halfLineTemperedHNorm μ lam (u + v) ≤
      halfLineTemperedHNorm μ lam u + halfLineTemperedHNorm μ lam v := by
  rw [halfLineTemperedHNorm_apply, halfLineTemperedHNorm_apply, halfLineTemperedHNorm_apply,
    map_add, temperedDerivLeftInfLp_add (hu μ hμ le_rfl) (hv μ hμ le_rfl)]
  exact (Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2))).trans (sqrt_add_sq_le _ _ _ _)

/-- Half-line tempered fractional Sobolev space $H^{\mu, \lambda}(\mathbb{R}^+)$ as a real
submodule of $L^2(\mathbb{R}^+)$. -/
def halfLineTemperedHSubmodule (μ lam : ℝ) : Submodule ℝ (Lp ℝ 2 (laguerreWeight 0)) where
  carrier := {u | MemHalfLineTemperedH μ lam u}
  zero_mem' := fun s _ _ ↦ by
    change MemTemperedSobolev s lam (halfLineZeroExtLp 0)
    rw [map_zero]; exact (temperedSobolevSubmodule s lam).zero_mem
  add_mem' := fun hu hv s hs hsm ↦ by
    change MemTemperedSobolev s lam (halfLineZeroExtLp (_ + _))
    rw [map_add]; exact (temperedSobolevSubmodule s lam).add_mem (hu s hs hsm) (hv s hs hsm)
  smul_mem' := fun c u hu s hs hsm ↦ by
    change MemTemperedSobolev s lam (halfLineZeroExtLp (c • u))
    rw [halfLineZeroExtLp_smul_real_eq]
    exact (temperedSobolevSubmodule s lam).smul_mem (c : ℂ) (hu s hs hsm)

/-- Membership characterization for `halfLineTemperedHSubmodule`. -/
@[simp]
theorem mem_halfLineTemperedHSubmodule_iff (μ lam : ℝ) (u : Lp ℝ 2 (laguerreWeight 0)) :
    u ∈ halfLineTemperedHSubmodule μ lam ↔ MemHalfLineTemperedH μ lam u := by rfl

/-- Open positive half-line $\mathbb{R}^+ = (0, \infty)$ as `TopologicalSpace.Opens ℝ`. -/
def halfLineOpen : TopologicalSpace.Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩

/-- Definitional unfolding of `halfLineOpen`. -/
theorem halfLineOpen_def : halfLineOpen = ⟨Ioi (0 : ℝ), isOpen_Ioi⟩ := by rfl

/-- Membership characterization for `halfLineOpen`. -/
@[simp]
theorem mem_halfLineOpen_iff (x : ℝ) : x ∈ halfLineOpen ↔ 0 < x := by rfl

/-- Every smooth compactly supported test function on $(0, \infty)$ belongs to
$L^2(\mathbb{R}^+)$. -/
theorem memLp_testFunction_halfLine (φ : 𝓓(halfLineOpen, ℝ)) :
    MemLp (φ : ℝ → ℝ) 2 (laguerreWeight 0) :=
  memLp_laguerreWeight_zero_of_restrict
    ((φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict (Ioi 0))

/-- Canonical linear embedding of $C_0^\infty(\mathbb{R}^+)$ into $L^2(\mathbb{R}^+)$. -/
def testFunctionHalfLp : 𝓓(halfLineOpen, ℝ) →ₗ[ℝ] Lp ℝ 2 (laguerreWeight 0) where
  toFun φ := (memLp_testFunction_halfLine φ).toLp φ
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [(memLp_testFunction_halfLine (φ + ψ)).coeFn_toLp,
      Lp.coeFn_add ((memLp_testFunction_halfLine φ).toLp φ)
        ((memLp_testFunction_halfLine ψ).toLp ψ),
      (memLp_testFunction_halfLine φ).coeFn_toLp,
      (memLp_testFunction_halfLine ψ).coeFn_toLp] with x h1 h2 h3 h4
    change (⇑((memLp_testFunction_halfLine φ).toLp φ +
      (memLp_testFunction_halfLine ψ).toLp ψ) : ℝ → ℝ) x = _ at h2
    rw [h1, h2, Pi.add_apply, h3, h4]; rfl
  map_smul' c φ := by
    apply Lp.ext
    filter_upwards [(memLp_testFunction_halfLine (c • φ)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_testFunction_halfLine φ).toLp φ),
      (memLp_testFunction_halfLine φ).coeFn_toLp] with x h1 h2 h3
    change (⇑(c • (memLp_testFunction_halfLine φ).toLp φ) : ℝ → ℝ) x = _ at h2
    dsimp only [RingHom.id_apply]; rw [h1, h2, Pi.smul_apply, h3]; rfl

/-- Unapplied definitional expansion of `testFunctionHalfLp`. -/
theorem testFunctionHalfLp_def :
    (testFunctionHalfLp : 𝓓(halfLineOpen, ℝ) → Lp ℝ 2 (laguerreWeight 0)) =
      fun φ ↦ (memLp_testFunction_halfLine φ).toLp φ := by rfl

/-- Pointwise evaluation of `testFunctionHalfLp`. -/
@[simp]
theorem testFunctionHalfLp_apply (φ : 𝓓(halfLineOpen, ℝ)) :
    testFunctionHalfLp φ = (memLp_testFunction_halfLine φ).toLp φ := by rfl

/-- Almost-everywhere evaluation of `testFunctionHalfLp φ` under `laguerreWeight 0`. -/
theorem coeFn_testFunctionHalfLp (φ : 𝓓(halfLineOpen, ℝ)) :
    (testFunctionHalfLp φ : ℝ → ℝ) =ᵐ[laguerreWeight 0] (φ : ℝ → ℝ) :=
  (memLp_testFunction_halfLine φ).coeFn_toLp

/-- Zero extension of a test function `φ : 𝓓(halfLineOpen, ℝ)` agrees in `Lp ℂ 2 volume` with the
Schwartz map of `x ↦ (φ x : ℂ)`. -/
theorem halfLineZeroExtLp_testFunctionHalfLp_eq_schwartz (φ : 𝓓(halfLineOpen, ℝ)) :
    halfLineZeroExtLp (testFunctionHalfLp φ) =
      ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
        ((Complex.ofRealCLM.contDiff).comp φ.contDiff)).toLp 2 volume := by
  let S : 𝓢(ℝ, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    ((Complex.ofRealCLM.contDiff).comp φ.contDiff)
  apply Lp.ext
  filter_upwards [coeFn_halfLineZeroExtLp (testFunctionHalfLp φ),
    (ae_laguerreWeight_iff_pos 0).mp (coeFn_testFunctionHalfLp φ),
    S.coeFn_toLp 2 volume] with x hx1 hx2 hx3
  rw [hx1, hx3]
  by_cases hx : 0 < x
  · rw [halfLineZeroExt_of_pos _ hx, hx2 hx]; rfl
  · rw [halfLineZeroExt_of_nonpos _ (not_lt.mp hx)]
    change (0 : ℂ) = (φ x : ℂ)
    rw [φ.zero_on_compl (by simpa [halfLineOpen] using hx), Pi.zero_apply, Complex.ofReal_zero]

/-- Every $C_0^\infty(\mathbb{R}^+)$ test function lies in $H^{\mu, \lambda}(\mathbb{R}^+)$ for
all $\mu \in \mathbb{R}$ and $\lambda > 0$. -/
theorem memHalfLineTemperedH_testFunctionHalfLp (μ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (φ : 𝓓(halfLineOpen, ℝ)) : MemHalfLineTemperedH μ lam (testFunctionHalfLp φ) := by
  intro s _ _
  rw [halfLineZeroExtLp_testFunctionHalfLp_eq_schwartz]; exact memTemperedSobolev_schwartz hlam _

/-- Subspace $H_0^{\mu, \lambda}(\mathbb{R}^+)$: the closure of $C_0^\infty(\mathbb{R}^+)$ in
$H^{\mu, \lambda}(\mathbb{R}^+)$ with respect to `halfLineTemperedHNorm μ lam`. -/
def halfLineTemperedHZeroSubmodule {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    Submodule ℝ (Lp ℝ 2 (laguerreWeight 0)) where
  carrier := {u | MemHalfLineTemperedH μ lam u ∧
    ∀ ε > 0, ∃ φ : 𝓓(halfLineOpen, ℝ), halfLineTemperedHNorm μ lam (u - testFunctionHalfLp φ) < ε}
  zero_mem' := ⟨(halfLineTemperedHSubmodule μ lam).zero_mem, fun ε hε ↦ ⟨0, by
    rw [map_zero, sub_zero, halfLineTemperedHNorm_zero]; exact hε⟩⟩
  add_mem' := by
    rintro u v ⟨hu, hu_ap⟩ ⟨hv, hv_ap⟩
    refine ⟨(halfLineTemperedHSubmodule μ lam).add_mem hu hv, fun ε hε ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := hu_ap (ε / 2) (half_pos hε)
    obtain ⟨ψ, hψ⟩ := hv_ap (ε / 2) (half_pos hε)
    refine ⟨φ + ψ, ?_⟩
    rw [show (u + v) - testFunctionHalfLp (φ + ψ) =
      (u - testFunctionHalfLp φ) + (v - testFunctionHalfLp ψ) by rw [map_add]; abel]
    exact (halfLineTemperedHNorm_add_le hμ
      ((halfLineTemperedHSubmodule μ lam).sub_mem hu
        (memHalfLineTemperedH_testFunctionHalfLp μ hlam φ))
      ((halfLineTemperedHSubmodule μ lam).sub_mem hv
        (memHalfLineTemperedH_testFunctionHalfLp μ hlam ψ))).trans_lt (by linarith)
  smul_mem' := by
    rintro c u ⟨hu, hu_ap⟩
    refine ⟨(halfLineTemperedHSubmodule μ lam).smul_mem c hu, fun ε hε ↦ ?_⟩
    by_cases hc : c = 0
    · exact ⟨0, by rw [hc, zero_smul, map_zero, sub_zero, halfLineTemperedHNorm_zero]; exact hε⟩
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      obtain ⟨φ, hφ⟩ := hu_ap (ε / |c|) (div_pos hε hcpos)
      refine ⟨c • φ, ?_⟩
      rw [show c • u - testFunctionHalfLp (c • φ) = c • (u - testFunctionHalfLp φ) by
        rw [map_smul, smul_sub],
        halfLineTemperedHNorm_smul hμ c ((halfLineTemperedHSubmodule μ lam).sub_mem hu
          (memHalfLineTemperedH_testFunctionHalfLp μ hlam φ))]
      calc |c| * halfLineTemperedHNorm μ lam (u - testFunctionHalfLp φ)
          < |c| * (ε / |c|) := mul_lt_mul_of_pos_left hφ hcpos
        _ = ε := mul_div_cancel₀ ε hcpos.ne'

/-- Membership characterization for `halfLineTemperedHZeroSubmodule`. -/
@[simp]
theorem mem_halfLineTemperedHZeroSubmodule_iff {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (u : Lp ℝ 2 (laguerreWeight 0)) :
    u ∈ halfLineTemperedHZeroSubmodule hμ hlam ↔ MemHalfLineTemperedH μ lam u ∧
      ∀ ε > 0, ∃ φ : 𝓓(halfLineOpen, ℝ),
        halfLineTemperedHNorm μ lam (u - testFunctionHalfLp φ) < ε := by rfl

/-- Inclusion $H_0^{\mu, \lambda}(\mathbb{R}^+) \subseteq H^{\mu, \lambda}(\mathbb{R}^+)$. -/
theorem halfLineTemperedHZeroSubmodule_le {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    halfLineTemperedHZeroSubmodule hμ hlam ≤ halfLineTemperedHSubmodule μ lam := by
  intro _ hu; exact hu.1

/-- Every smooth compactly supported function on $(0, \infty)$ belongs to
$H_0^{\mu, \lambda}(\mathbb{R}^+)$. -/
theorem testFunctionHalfLp_mem_halfLineTemperedHZeroSubmodule {μ lam : ℝ} (hμ : 0 < μ)
    (hlam : 0 < lam) (φ : 𝓓(halfLineOpen, ℝ)) :
    testFunctionHalfLp φ ∈ halfLineTemperedHZeroSubmodule hμ hlam := by
  exact ⟨memHalfLineTemperedH_testFunctionHalfLp μ hlam φ, fun ε hε ↦
    ⟨φ, by rw [sub_self, halfLineTemperedHNorm_zero]; exact hε⟩⟩

/-- Explicit smooth compactly supported bump function on $(0, \infty)$ supported in $[1, 3]$. -/
def halfLineBumpTest : 𝓓(halfLineOpen, ℝ) :=
  let b : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  ⟨b, b.contDiff, b.hasCompactSupport, fun x hx ↦ by
    have hmem : x ∈ Metric.closedBall (2 : ℝ) 1 := by rwa [← b.tsupport_eq]
    rw [Real.closedBall_eq_Icc] at hmem; change (0 : ℝ) < x; linarith [hmem.1]⟩

/-- Value of `halfLineBumpTest` at $x = 2$. -/
@[simp]
theorem halfLineBumpTest_two : halfLineBumpTest 2 = 1 :=
  (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (2 : ℝ)).one_of_mem_closedBall
    (Metric.mem_closedBall_self (by norm_num))

/-- The smooth bump test function `testFunctionHalfLp halfLineBumpTest` is nonzero in
$L^2(\mathbb{R}^+)$. -/
theorem testFunctionHalfLp_halfLineBumpTest_ne_zero : testFunctionHalfLp halfLineBumpTest ≠ 0 := by
  intro h0
  have hae : (halfLineBumpTest : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
    (ae_restrict_iff' measurableSet_Ioi).mpr <| by
      filter_upwards [(ae_laguerreWeight_iff_pos 0).mp (coeFn_testFunctionHalfLp halfLineBumpTest),
        (ae_laguerreWeight_iff_pos 0).mp (h0 ▸ Lp.coeFn_zero ℝ 2 (laguerreWeight 0))]
        with x hx1 hx2 hxp
      rw [← hx1 hxp, hx2 hxp, Pi.zero_apply]
  have h2 := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi halfLineBumpTest.continuous.continuousOn
    continuousOn_const (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
  simp only [Pi.zero_apply, halfLineBumpTest_two] at h2; norm_num at h2

/-- Nonzero witness that $H_0^{\mu, \lambda}(\mathbb{R}^+)$ is nontrivial for $\mu, \lambda > 0$. -/
theorem testFunctionHalfLp_halfLineBumpTest_mem_HZero {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    testFunctionHalfLp halfLineBumpTest ∈ halfLineTemperedHZeroSubmodule hμ hlam :=
  testFunctionHalfLp_mem_halfLineTemperedHZeroSubmodule hμ hlam halfLineBumpTest

private lemma halfLineBasis_eq_rpow_exp_poly {ν lam : ℝ} (hν : 0 ≤ ν) (n : ℕ) (x : ℝ) :
    halfLineBasis ν lam n x =
      x ^ ν * Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * x) := by
  rw [halfLineBasis_apply, genLaguerreFun_neg_eq_rpow_mul hν, genLaguerreFun_of_nonneg hν]; ring

private lemma coeFn_sum_Lp {μ : Measure ℝ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → Lp ℝ 2 μ) : (⇑(∑ n ∈ s, c n • f n) : ℝ → ℝ) =ᵐ[μ] fun x ↦ ∑ n ∈ s, c n * f n x := by
  classical
  induction s using Finset.induction with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x h
    change (⇑(0 : Lp ℝ 2 μ) : ℝ → ℝ) x = 0 at h; simpa [Finset.sum_empty] using h
  | insert a u ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ n ∈ u, c n • f n),
      Lp.coeFn_smul (c a) (f a), ih] with x h1 h2 h3
    change (⇑(c a • f a + ∑ n ∈ u, c n • f n) : ℝ → ℝ) x = _ at h1
    change (⇑(c a • f a) : ℝ → ℝ) x = _ at h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Finset.sum_insert ha]

/-- Linear independence of the half-line GLF basis $\{\varphi_n\}_{n \in \mathbb{N}}$ in
$L^2(\mathbb{R}^+)$ for $\nu, \lambda > 0$. -/
theorem linearIndependent_halfLineBasisLp {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) :
    LinearIndependent ℝ (halfLineBasisLp hν hlam) := by
  rw [linearIndependent_iff']; intro s c hsum i hi
  have hzero : (∑ n ∈ s, c n • genLaguerreFunLp ℝ (-ν) hlam n) = 0 := by
    apply Lp.ext
    have hpt : ∀ᵐ x : ℝ, 0 < x → ∑ n ∈ s, c n * genLaguerreFun (-ν) lam n x = 0 := by
      filter_upwards [(ae_laguerreWeight_iff_pos 0).mp (coeFn_sum_Lp s c (halfLineBasisLp hν hlam)),
        (ae_laguerreWeight_iff_pos 0).mp (ae_all_iff.mpr fun n ↦ coeFn_halfLineBasisLp hν hlam n),
        (ae_laguerreWeight_iff_pos 0).mp (hsum ▸ Lp.coeFn_zero ℝ 2 (laguerreWeight 0))]
        with x h1 h2 h0 hxp
      calc ∑ n ∈ s, c n * genLaguerreFun (-ν) lam n x
          = ∑ n ∈ s, c n * (halfLineBasisLp hν hlam n : ℝ → ℝ) x :=
            Finset.sum_congr rfl fun n _ ↦ by rw [h2 hxp n, halfLineBasis_apply]
        _ = 0 := by rw [← h1 hxp, h0 hxp]; rfl
    filter_upwards [coeFn_sum_Lp s c (genLaguerreFunLp ℝ (-ν) hlam),
      ae_all_iff.mpr fun n ↦ coeFn_genLaguerreFunLp ℝ (-ν) hlam n,
      (ae_laguerreWeight_iff_pos (-ν)).mpr hpt,
      Lp.coeFn_zero ℝ 2 (laguerreWeight (-ν))] with x hx1 hx2 hxpt hx0
    rw [hx1, hx0, Pi.zero_apply]
    exact (Finset.sum_congr rfl fun n _ ↦ by simp [hx2 n]).trans hxpt
  have hinner : ⟪∑ n ∈ s, c n • genLaguerreFunLp ℝ (-ν) hlam n,
      genLaguerreFunLp ℝ (-ν) hlam i⟫_ℝ = 0 := by rw [hzero, inner_zero_left]
  rw [sum_inner, Finset.sum_eq_single i
    (fun n _ hni ↦ by
      rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_genLaguerreFunLp,
        ite_eq_right_iff.mpr fun h ↦ absurd h hni, mul_zero])
    (fun hni ↦ absurd hi hni),
    inner_smul_left, starRingEnd_apply, star_trivial, inner_genLaguerreFunLp,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_eq_zero] at hinner
  exact hinner.resolve_right (laguerreNormConst_pos (by linarith [abs_nonneg (-ν)]) hlam i).ne'

/-- Finite-dimensional Galerkin approximation subspace
$\mathcal{F}_N^{\nu, \lambda}(\mathbb{R}^+) = \mathrm{span}_{\mathbb{R}}
\{\varphi_0, \ldots, \varphi_N\} \subset L^2(\mathbb{R}^+)$. -/
def halfLineBasisSubspace {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ) :
    Submodule ℝ (Lp ℝ 2 (laguerreWeight 0)) :=
  Submodule.span ℝ (Set.range (fun i : Fin (N + 1) ↦ halfLineBasisLp hν hlam i.1))

/-- Definitional expansion of `halfLineBasisSubspace`. -/
theorem halfLineBasisSubspace_def {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ) :
    halfLineBasisSubspace hν hlam N =
      Submodule.span ℝ (Set.range (fun i : Fin (N + 1) ↦ halfLineBasisLp hν hlam i.1)) := by rfl

/-- Generator membership `halfLineBasisLp hν hlam n ∈ halfLineBasisSubspace hν hlam N` for
$n \le N$. -/
theorem halfLineBasisLp_mem_subspace {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) {n N : ℕ}
    (hn : n ≤ N) : halfLineBasisLp hν hlam n ∈ halfLineBasisSubspace hν hlam N := by
  exact Submodule.subset_span ⟨⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩

/-- Exact dimension $\dim_{\mathbb{R}} \mathcal{F}_N^{\nu, \lambda}(\mathbb{R}^+) = N + 1$. -/
theorem finrank_halfLineBasisSubspace {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (N : ℕ) :
    Module.finrank ℝ (halfLineBasisSubspace hν hlam N) = N + 1 := by
  have hli := (linearIndependent_halfLineBasisLp hν hlam).comp
    (fun i : Fin (N + 1) ↦ i.1) Fin.val_injective
  rw [halfLineBasisSubspace_def,
    show (Set.range fun i : Fin (N + 1) ↦ halfLineBasisLp hν hlam i.1) =
      Set.range (halfLineBasisLp hν hlam ∘ fun i : Fin (N + 1) ↦ i.1) from rfl,
    finrank_span_eq_card hli, Fintype.card_fin]

/-- Every half-line basis function $\varphi_n = \mathcal{L}_n^{(-\nu, \lambda)}$ belongs to
$H^{\mu, \lambda}(\mathbb{R}^+)$ whenever $\max(0, \mu - 1/2) < \nu$, $0 < \mu < 1$, and
$\lambda > 0$. -/
theorem memHalfLineTemperedH_halfLineBasisLp {μ ν lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hν : max 0 (μ - 1 / 2) < ν) (n : ℕ) :
    MemHalfLineTemperedH μ lam (halfLineBasisLp (lt_of_le_of_lt (le_max_left 0 _) hν) hlam n) := by
  rw [memHalfLineTemperedH_iff_memTemperedSobolev hμ0 hlam,
    ← genLaguerreFunHalfZeroExtLp_apply (lt_of_le_of_lt (le_max_left 0 _) hν) hlam n]
  exact memTemperedSobolev_genLaguerreFunHalfZeroExtLp hμ0 hμ1 hlam hν n

/-- Embedding $\mathcal{F}_N^{\nu, \lambda}(\mathbb{R}^+) \subseteq H^{\mu, \lambda}(\mathbb{R}^+)$
for $0 < \mu < 1$, $\lambda > 0$, and $\max(0, \mu - 1/2) < \nu$. -/
theorem halfLineBasisSubspace_le_H {μ ν lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hlam : 0 < lam)
    (hν : max 0 (μ - 1 / 2) < ν) (N : ℕ) :
    halfLineBasisSubspace (lt_of_le_of_lt (le_max_left 0 _) hν) hlam N ≤
      halfLineTemperedHSubmodule μ lam := by
  rw [halfLineBasisSubspace_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩
  exact memHalfLineTemperedH_halfLineBasisLp hμ0 hμ1 hlam hν i.1

/-- Homogeneous boundary behavior at $0^+$: for $\nu > 0$, every basis function
$\varphi_n = \mathcal{L}_n^{(-\nu, \lambda)}$ satisfies $\varphi_n(x) \to 0$ as $x \to 0^+$. -/
theorem tendsto_halfLineBasis_zero_right {ν lam : ℝ} (hν : 0 < ν) (n : ℕ) :
    Tendsto (halfLineBasis ν lam n) (𝓝[>] 0) (𝓝 0) := by
  rw [show halfLineBasis ν lam n = fun x : ℝ ↦ x ^ ν * Real.exp (-lam * x) *
      (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * x) from
    funext fun x ↦ halfLineBasis_eq_rpow_exp_poly hν.le n x]
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ν * Real.exp (-lam * x) *
      (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * x)) 0 :=
    ((Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt).mul
      ((Polynomial.genLaguerre ℝ ν n).continuous.comp
        (continuous_const.mul continuous_id)).continuousAt
  have hval : (0 : ℝ) ^ ν * Real.exp (-lam * 0) *
      (Polynomial.genLaguerre ℝ ν n).eval (2 * lam * 0) = 0 := by
    rw [Real.zero_rpow hν.ne', zero_mul, zero_mul]
  exact (hval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds

private lemma tendsto_sum_zero {ι : Type*} {l : Filter ℝ} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 0)) : Tendsto (fun x : ℝ ↦ ∑ i ∈ s, g i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using (hg a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Decay at infinity: for $\nu \ge 0$ and $\lambda > 0$, every basis function
$\varphi_n = \mathcal{L}_n^{(-\nu, \lambda)}$ satisfies $\varphi_n(x) \to 0$ as $x \to \infty$. -/
theorem tendsto_halfLineBasis_atTop {ν lam : ℝ} (hν : 0 ≤ ν) (hlam : 0 < lam) (n : ℕ) :
    Tendsto (halfLineBasis ν lam n) atTop (𝓝 0) := by
  let g : ℕ → ℝ → ℝ := fun j x ↦ (Polynomial.genLaguerre ℝ ν n).coeff j * (2 * lam) ^ j *
    (x ^ (ν + (j : ℝ)) * Real.exp (-lam * x))
  refine (tendsto_sum_zero (Finset.range ((Polynomial.genLaguerre ℝ ν n).natDegree + 1)) g
    fun j _ ↦ ?_).congr' ?_
  · simpa [g, zero_mul, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ν + (j : ℝ)) lam hlam).const_mul
        ((Polynomial.genLaguerre ℝ ν n).coeff j * (2 * lam) ^ j)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [halfLineBasis_eq_rpow_exp_poly hν n x, Polynomial.eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [g]; rw [Real.rpow_add hx, Real.rpow_natCast, mul_pow]; ring

/-- Homogeneous boundary vanishing of every Galerkin expansion $\sum_{n=0}^N c_n \varphi_n$ at
$0^+$ and $\infty$ when $\nu, \lambda > 0$. -/
theorem tendsto_halfLineBasis_combo_zero_and_atTop {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (N : ℕ) (c : Fin (N + 1) → ℝ) :
    Tendsto (fun x : ℝ ↦ ∑ i : Fin (N + 1), c i * halfLineBasis ν lam i.1 x) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ ∑ i : Fin (N + 1), c i * halfLineBasis ν lam i.1 x) atTop (𝓝 0) :=
  ⟨tendsto_sum_zero Finset.univ _ fun i _ ↦ by
      simpa using (tendsto_halfLineBasis_zero_right hν i.1).const_mul (c i),
   tendsto_sum_zero Finset.univ _ fun i _ ↦ by
      simpa using (tendsto_halfLineBasis_atTop hν.le hlam i.1).const_mul (c i)⟩

/-- Half-line tempered bilinear form
$a_\mu(u, v) = ({}_0\mathrm{D}_x^{\mu, \lambda} u, v)_{L^2(\mathbb{R}^+)} -
\lambda^\mu (u, v)_{L^2(\mathbb{R}^+)}$. -/
def halfLineBilinearForm (μ lam : ℝ) (u v : Lp ℝ 2 (laguerreWeight 0)) : ℝ :=
  (⟪temperedDerivLeftInfLp μ lam (halfLineZeroExtLp u), halfLineZeroExtLp v⟫_ℂ).re -
    lam ^ μ * ⟪u, v⟫_ℝ

/-- Unapplied definitional expansion of `halfLineBilinearForm`. -/
theorem halfLineBilinearForm_def (μ lam : ℝ) :
    halfLineBilinearForm μ lam = fun u v ↦
      (⟪temperedDerivLeftInfLp μ lam (halfLineZeroExtLp u), halfLineZeroExtLp v⟫_ℂ).re -
        lam ^ μ * ⟪u, v⟫_ℝ := by rfl

/-- Pointwise evaluation of `halfLineBilinearForm`. -/
@[simp]
theorem halfLineBilinearForm_apply (μ lam : ℝ) (u v : Lp ℝ 2 (laguerreWeight 0)) :
    halfLineBilinearForm μ lam u v =
      (⟪temperedDerivLeftInfLp μ lam (halfLineZeroExtLp u), halfLineZeroExtLp v⟫_ℂ).re -
        lam ^ μ * ⟪u, v⟫_ℝ := by rfl

/-- Integral equivalence on $(0, \infty)$ for the basis functions:
$a_\mu(\varphi_n, v) = \int_0^\infty {}_0\mathrm{D}_x^{1, \mu, \lambda} \varphi_n(x)\,v(x)\,dx -
\lambda^\mu \int_0^\infty \varphi_n(x)\,v(x)\,dx$. -/
theorem halfLineBilinearForm_eq_setIntegral_basis {μ ν lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hν : max 0 (μ - 1 / 2) < ν) (n : ℕ) (v : Lp ℝ 2 (laguerreWeight 0)) :
    halfLineBilinearForm μ lam (halfLineBasisLp (lt_of_le_of_lt (le_max_left 0 _) hν) hlam n) v =
      (∫ x in Ioi (0 : ℝ), (temperedDerivLeft 1 μ lam 0 (halfLineBasis ν lam n) x) * v x) -
        lam ^ μ * ∫ x in Ioi (0 : ℝ), halfLineBasis ν lam n x * v x := by
  have hν0 : 0 < ν := lt_of_le_of_lt (le_max_left 0 _) hν
  rw [halfLineBilinearForm_apply]
  have h1 : (⟪temperedDerivLeftInfLp μ lam (halfLineZeroExtLp (halfLineBasisLp hν0 hlam n)),
      halfLineZeroExtLp v⟫_ℂ).re =
      ∫ x in Ioi (0 : ℝ), temperedDerivLeft 1 μ lam 0 (halfLineBasis ν lam n) x * v x := by
    rw [MeasureTheory.L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner _ _)]
    have hre : (fun x : ℝ ↦ Complex.reCLM
        (⟪(temperedDerivLeftInfLp μ lam (halfLineZeroExtLp (halfLineBasisLp hν0 hlam n)) : ℝ → ℂ) x,
          (halfLineZeroExtLp v : ℝ → ℂ) x⟫_ℂ)) =ᵐ[volume]
        (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦
          temperedDerivLeft 1 μ lam 0 (halfLineBasis ν lam n) x * v x) := by
      filter_upwards [coeFn_temperedDerivLeftInfLp_genLaguerreFunHalfZeroExtLp hμ0 hμ1 hlam hν n,
        coeFn_halfLineZeroExtLp v] with x hx1 hx2
      rw [← genLaguerreFunHalfZeroExtLp_apply hν0 hlam n, hx1, hx2, Complex.reCLM_apply,
        RCLike.inner_apply]
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), ite_eq_left_iff.mpr fun h ↦ absurd hx h,
          halfLineZeroExt_of_pos _ hx, temperedDerivLeft_ofReal, Complex.conj_ofReal,
          ← Complex.ofReal_mul, Complex.ofReal_re]; ring
      · rw [Set.indicator_of_notMem hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
          halfLineZeroExt_of_nonpos _ (not_lt.mp hx), zero_mul, Complex.zero_re]
    rw [integral_congr_ae hre, integral_indicator measurableSet_Ioi]
  have h2 : ⟪halfLineBasisLp hν0 hlam n, v⟫_ℝ =
      ∫ x in Ioi (0 : ℝ), halfLineBasis ν lam n x * v x := by
    let e := TauCeti.castLpₗᵢ (E := ℝ) (p := 2) (𝕜 := ℝ) laguerreWeight_zero_eq_restrict_Ioi
    have hinner : ⟪halfLineBasisLp hν0 hlam n, v⟫_ℝ =
        ⟪e (halfLineBasisLp hν0 hlam n), e v⟫_ℝ := by
      have hp : ‖e (halfLineBasisLp hν0 hlam n) + e v‖ ^ 2 =
          ‖halfLineBasisLp hν0 hlam n + v‖ ^ 2 := by rw [← map_add e, e.norm_map]
      rw [norm_add_sq_real, norm_add_sq_real, e.norm_map, e.norm_map] at hp; linarith
    rw [hinner, MeasureTheory.L2.inner_def]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_laguerreWeight_iff_pos 0).mp (coeFn_halfLineBasisLp hν0 hlam n)]
      with x hx hxp
    change ⟪(e (halfLineBasisLp hν0 hlam n) : ℝ → ℝ) x, (e v : ℝ → ℝ) x⟫_ℝ = _
    rw [TauCeti.coeFn_castLpₗᵢ, TauCeti.coeFn_castLpₗᵢ, hx hxp, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, mul_comm]
  rw [h1, h2]

private lemma cos_mul_sub_cos_rpow_pos_of_mem {μ θ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) : 0 < Real.cos (μ * θ) - (Real.cos θ) ^ μ := by
  let φ : ℝ → ℝ := fun t ↦ Real.cos (μ * t) - (Real.cos t) ^ μ
  have hcont : ContinuousOn φ (Ico 0 (Real.pi / 2)) := fun t ht ↦
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.sub
      (Real.continuous_cos.continuousAt.rpow_const
        (Or.inl (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩).ne'))).continuousWithinAt
  have hmono : StrictMonoOn φ (Ico 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.pi / 2)) hcont fun t ht ↦ ?_
    rw [interior_Ico] at ht
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
    have hcos_lt : Real.cos t < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
        ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩ ht.1
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.cos (μ * s)) (-Real.sin (μ * t) * μ) t := by
      change HasDerivAt (Real.cos ∘ fun s : ℝ ↦ μ * s) (-Real.sin (μ * t) * μ) t
      exact (Real.hasDerivAt_cos (μ * t)).comp t (by simpa using (hasDerivAt_id t).const_mul μ)
    have hdp : HasDerivAt φ (-Real.sin (μ * t) * μ - -Real.sin t * μ * Real.cos t ^ (μ - 1)) t :=
      hd1.sub ((Real.hasDerivAt_cos t).rpow_const (Or.inl hcos_pos.ne'))
    rw [hdp.deriv,
      show -Real.sin (μ * t) * μ - -Real.sin t * μ * (Real.cos t) ^ (μ - 1) =
        μ * (Real.sin t * (Real.cos t) ^ (μ - 1) - Real.sin (μ * t)) by ring]
    have hsin_lt : Real.sin (μ * t) < Real.sin t := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos, mul_nonneg hμ0.le ht.1.le],
        by linarith [mul_lt_of_lt_one_left ht.1 hμ1, ht.2]⟩
      ⟨by linarith [Real.pi_pos, ht.1], ht.2.le⟩ (mul_lt_of_lt_one_left ht.1 hμ1)
    exact mul_pos hμ0 (sub_pos.mpr (hsin_lt.trans (lt_mul_of_one_lt_right
      (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
      (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hcos_pos hcos_lt (sub_neg.mpr hμ1)))))
  simpa [φ] using hmono ⟨le_refl 0, by positivity⟩ ⟨hθ0.le, hθ1⟩ hθ0

private lemma complex_cpow_sub_rpow_re_nonneg_and_pos {lam μ ω : ℝ} (hlam : 0 < lam)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    0 ≤ (((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ)).re ∧
      (ω ≠ 0 → 0 < (((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ)).re) := by
  let z : ℂ := (lam : ℂ) + Complex.I * (ω : ℂ)
  have hz_re : z.re = lam := by simp [z]
  have hz_im : z.im = ω := by simp [z]
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have hr := congrArg Complex.re h0; rw [hz_re, Complex.zero_re] at hr; linarith
  have harg_abs : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hz_re]; exact hlam))
  have hre_eq : (z ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ)).re =
      ‖z‖ ^ μ * (Real.cos (μ * |z.arg|) - (Real.cos |z.arg|) ^ μ) := by
    have hcos_pos : 0 < Real.cos z.arg := Real.cos_pos_of_mem_Ioo (abs_lt.mp harg_abs)
    have hlam_norm : lam ^ μ = ‖z‖ ^ μ * (Real.cos |z.arg|) ^ μ := by
      rw [Real.cos_abs, ← Real.mul_rpow (norm_nonneg z) hcos_pos.le,
        Complex.cos_arg hz_ne, hz_re, mul_div_cancel₀ lam (norm_ne_zero_iff.mpr hz_ne)]
    rw [Complex.sub_re, Complex.ofReal_re, Complex.cpow_def_of_ne_zero hz_ne, Complex.exp_re,
      Complex.mul_re, Complex.log_re, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Real.exp_mul, Real.exp_log (norm_pos_iff.mpr hz_ne),
      Complex.mul_im, Complex.log_re, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, mul_comm z.arg μ, ← Real.cos_abs (μ * z.arg), abs_mul, abs_of_pos hμ0,
      hlam_norm]; ring
  have hzn : 0 < ‖z‖ ^ μ := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz_ne) μ
  have hdiff_nn : 0 ≤ Real.cos (μ * |z.arg|) - (Real.cos |z.arg|) ^ μ := by
    rcases eq_or_lt_of_le (abs_nonneg z.arg) with h0 | hpos
    · rw [← h0]; simp
    · exact (cos_mul_sub_cos_rpow_pos_of_mem hμ0 hμ1 hpos harg_abs).le
  refine ⟨by rw [hre_eq]; exact mul_nonneg hzn.le hdiff_nn, fun hω ↦ ?_⟩
  have harg_ne : z.arg ≠ 0 := fun h0 ↦ hω <| by
    have him := (Complex.arg_eq_zero_iff.mp h0).2; rwa [hz_im] at him
  rw [hre_eq]
  exact mul_pos hzn (cos_mul_sub_cos_rpow_pos_of_mem hμ0 hμ1 (abs_pos.mpr harg_ne) harg_abs)

/-- Plancherel accretivity of $a_\mu$: for $0 < \mu < 1$, $\lambda > 0$, and
$u \in H^{\mu, \lambda}(\mathbb{R}^+)$, $a_\mu(u, u) \ge 0$, with $a_\mu(u, u) = 0$ iff $u = 0$.
-/
theorem halfLineBilinearForm_accretive {μ lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hlam : 0 < lam)
    {u : Lp ℝ 2 (laguerreWeight 0)} (hu : MemHalfLineTemperedH μ lam u) :
    0 ≤ halfLineBilinearForm μ lam u u ∧ (halfLineBilinearForm μ lam u u = 0 ↔ u = 0) := by
  have hum : MemTemperedSobolev μ lam (halfLineZeroExtLp u) := hu μ hμ0 le_rfl
  let tu := halfLineZeroExtLp u
  let Dtu := temperedDerivLeftInfLp μ lam tu
  let m : ℝ → ℂ := fun ω ↦ ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ)
  have hzz : ∀ ω : ℝ, (angularFourierLp tu : ℝ → ℂ) ω * star ((angularFourierLp tu : ℝ → ℂ) ω) =
      ((‖angularFourierLp tu ω‖ ^ 2 : ℝ) : ℂ) := fun ω ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hDtu_eq : (⟪Dtu, tu⟫_ℂ).re = ((2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ,
      ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) *
        ((‖angularFourierLp tu ω‖ ^ 2 : ℝ) : ℂ)).re := by
    have hDtu' : ⟪Dtu, tu⟫_ℂ =
        starRingEnd ℂ (∫ x : ℝ, (Dtu : ℝ → ℂ) x * star ((tu : ℝ → ℂ) x)) := by
      rw [MeasureTheory.L2.inner_def, ← integral_conj]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change ⟪(Dtu : ℝ → ℂ) x, (tu : ℝ → ℂ) x⟫_ℂ = _
      rw [RCLike.inner_apply, RCLike.star_def, starRingEnd_apply]
      change (tu : ℝ → ℂ) x * star ((Dtu : ℝ → ℂ) x) =
        star ((Dtu : ℝ → ℂ) x * star ((tu : ℝ → ℂ) x))
      rw [star_mul, star_star, mul_comm]
    rw [hDtu', Complex.conj_re, integral_mul_conj_eq_angularFourierLp Dtu tu]
    congr 2; refine integral_congr_ae ?_
    filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp hum] with ω hω
    rw [hω, ← hzz ω]; ring
  have htu_eq : lam ^ μ * ⟪u, u⟫_ℝ = ((2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ, ((lam ^ μ : ℝ) : ℂ) *
      ((‖angularFourierLp tu ω‖ ^ 2 : ℝ) : ℂ)).re := by
    rw [← show (⟪tu, tu⟫_ℂ).re = ⟪u, u⟫_ℝ by rw [inner_halfLineZeroExtLp, Complex.ofReal_re],
      MeasureTheory.L2.inner_def,
      show (∫ x : ℝ, ⟪(tu : ℝ → ℂ) x, (tu : ℝ → ℂ) x⟫_ℂ) =
          ∫ x : ℝ, (tu : ℝ → ℂ) x * star ((tu : ℝ → ℂ) x) from integral_congr_ae (.of_forall fun x ↦
        by change ⟪(tu : ℝ → ℂ) x, (tu : ℝ → ℂ) x⟫_ℂ = _; rw [RCLike.inner_apply, RCLike.star_def]),
      integral_mul_conj_eq_angularFourierLp tu tu, ← Complex.re_ofReal_mul, mul_left_comm,
      ← integral_const_mul]
    congr 2; exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hzz ω])
  have hint1 : Integrable (fun ω : ℝ ↦ ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) *
      ((‖angularFourierLp tu ω‖ ^ 2 : ℝ) : ℂ)) volume := by
    refine (MeasureTheory.L2.integrable_inner (angularFourierLp tu) (angularFourierLp Dtu)).congr ?_
    filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp hum] with ω hω
    change ⟪(angularFourierLp tu : ℝ → ℂ) ω, (angularFourierLp Dtu : ℝ → ℂ) ω⟫_ℂ = _
    rw [RCLike.inner_apply, hω, ← RCLike.star_def, ← hzz ω]; ring
  have hint2 : Integrable (fun ω : ℝ ↦ ((lam ^ μ : ℝ) : ℂ) *
      ((‖angularFourierLp tu ω‖ ^ 2 : ℝ) : ℂ)) volume :=
    ((MeasureTheory.L2.integrable_inner (angularFourierLp tu) (angularFourierLp tu)).congr
      (.of_forall fun ω ↦ by
        change ⟪(angularFourierLp tu : ℝ → ℂ) ω, (angularFourierLp tu : ℝ → ℂ) ω⟫_ℂ = _
        rw [RCLike.inner_apply, ← RCLike.star_def, hzz ω])).const_mul _
  have hint_sub : Integrable (fun ω : ℝ ↦ m ω * ((‖angularFourierLp tu ω‖ ^ 2 : ℝ) : ℂ)) volume :=
    (hint1.sub hint2).congr (.of_forall fun ω ↦ by simp only [Pi.sub_apply, m]; ring)
  have hint_re : Integrable (fun ω : ℝ ↦ (m ω).re * ‖angularFourierLp tu ω‖ ^ 2) volume :=
    (Complex.reCLM.integrable_comp hint_sub).congr (.of_forall fun ω ↦ by
      dsimp only; rw [Complex.reCLM_apply, mul_comm (m ω), Complex.re_ofReal_mul, mul_comm])
  have hform : halfLineBilinearForm μ lam u u =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, (m ω).re * ‖angularFourierLp tu ω‖ ^ 2 := by
    rw [halfLineBilinearForm_apply, hDtu_eq, htu_eq, ← Complex.sub_re, ← mul_sub,
      ← integral_sub hint1 hint2, show (fun ω : ℝ ↦
        ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) * ((‖angularFourierLp tu ω‖ ^ 2 : ℝ) : ℂ) -
        ((lam ^ μ : ℝ) : ℂ) * ((‖angularFourierLp tu ω‖ ^ 2 : ℝ) : ℂ)) =
        fun ω : ℝ ↦ m ω * ((‖angularFourierLp tu ω‖ ^ 2 : ℝ) : ℂ) from funext fun ω ↦ by
          simp only [m]; ring,
      show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_sub]
    congr 1; exact integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [Complex.reCLM_apply, mul_comm (m ω), Complex.re_ofReal_mul, mul_comm])
  have hnn : 0 ≤ᵐ[volume] fun ω : ℝ ↦ (m ω).re * ‖angularFourierLp tu ω‖ ^ 2 := .of_forall fun ω ↦
    mul_nonneg (complex_cpow_sub_rpow_re_nonneg_and_pos hlam hμ0 hμ1).1 (sq_nonneg _)
  have hpi_pos : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
  refine ⟨by rw [hform]; exact mul_nonneg hpi_pos.le (integral_nonneg_of_ae hnn), ⟨fun ha ↦ ?_,
    fun hu0 ↦ by simp [halfLineBilinearForm_apply, hu0, temperedDerivLeftInfLp_zero_fun]⟩⟩
  rw [hform, mul_eq_zero] at ha
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint_re).mp (ha.resolve_left hpi_pos.ne')
  have htu0 : angularFourierLp tu = 0 := by
    apply Lp.ext
    have hne0 : ∀ᵐ ω : ℝ, ω ≠ 0 := by
      rw [MeasureTheory.ae_iff]; convert Real.volume_singleton (a := (0 : ℝ)) using 2; ext ω; simp
    filter_upwards [hae0, hne0, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with ω hω1 hωne h0
    have hsq := (mul_eq_zero.mp hω1).resolve_left
      ((complex_cpow_sub_rpow_re_nonneg_and_pos hlam hμ0 hμ1).2 hωne).ne'
    rw [h0, Pi.zero_apply]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact halfLineZeroExtLp.injective (angularFourierLp.injective (by simpa using htu0))

/-- Continuous-time weak formulation of the half-line TFDE: find
$u : [0, \infty) \to H_0^{\mu, \lambda}(\mathbb{R}^+)$ with $u(0) = u_0$ satisfying
$\langle \partial_t u(t), v \rangle + a_\mu(u(t), v) = \langle f(t), v \rangle$ for all
$v \in H_0^{\mu, \lambda}(\mathbb{R}^+)$. -/
def HalfLineWeakSol {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (u₀ : Lp ℝ 2 (laguerreWeight 0)) (f : ℝ → Lp ℝ 2 (laguerreWeight 0))
    (u : ℝ → Lp ℝ 2 (laguerreWeight 0)) : Prop :=
  u 0 = u₀ ∧ (∀ t ≥ 0, u t ∈ halfLineTemperedHZeroSubmodule hμ hlam) ∧
    (∀ t ≥ 0, DifferentiableWithinAt ℝ u (Ici 0) t) ∧
    ∀ t ≥ 0, ∀ v ∈ halfLineTemperedHZeroSubmodule hμ hlam,
      ⟪derivWithin u (Ici 0) t, v⟫_ℝ + halfLineBilinearForm μ lam (u t) v = ⟪f t, v⟫_ℝ

/-- Unapplied definitional expansion of `HalfLineWeakSol`. -/
theorem halfLineWeakSol_def {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (u₀ : Lp ℝ 2 (laguerreWeight 0)) (f : ℝ → Lp ℝ 2 (laguerreWeight 0)) :
    HalfLineWeakSol hμ hlam u₀ f = fun u ↦
      u 0 = u₀ ∧ (∀ t ≥ 0, u t ∈ halfLineTemperedHZeroSubmodule hμ hlam) ∧
      (∀ t ≥ 0, DifferentiableWithinAt ℝ u (Ici 0) t) ∧
      ∀ t ≥ 0, ∀ v ∈ halfLineTemperedHZeroSubmodule hμ hlam,
        ⟪derivWithin u (Ici 0) t, v⟫_ℝ + halfLineBilinearForm μ lam (u t) v = ⟪f t, v⟫_ℝ := by rfl

/-- Pointwise equivalence unfolding `HalfLineWeakSol`. -/
@[simp]
theorem halfLineWeakSol_iff {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (u₀ : Lp ℝ 2 (laguerreWeight 0)) (f : ℝ → Lp ℝ 2 (laguerreWeight 0))
    (u : ℝ → Lp ℝ 2 (laguerreWeight 0)) :
    HalfLineWeakSol hμ hlam u₀ f u ↔
      u 0 = u₀ ∧ (∀ t ≥ 0, u t ∈ halfLineTemperedHZeroSubmodule hμ hlam) ∧
      (∀ t ≥ 0, DifferentiableWithinAt ℝ u (Ici 0) t) ∧
      ∀ t ≥ 0, ∀ v ∈ halfLineTemperedHZeroSubmodule hμ hlam,
        ⟪derivWithin u (Ici 0) t, v⟫_ℝ + halfLineBilinearForm μ lam (u t) v = ⟪f t, v⟫_ℝ := by rfl

end HalfLineSpacesAndForm

end Papers.arxiv_1703_04942
