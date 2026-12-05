module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang Song, "Early days following Grover's
   quantum search algorithm", arXiv:1709.01236v1, https://arxiv.org/abs/1709.01236v1. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_01236.GroverMultiple
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Amplitude Amplification, Quantum Counting, and Amplitude Estimation

This module formalizes Section 3 (Subsection 3.1 and Definition 5, Amplitude Estimation, at
`main.tex:643-647`) of Fang Song, *"Early days following Grover's quantum search algorithm"*
(`arXiv:1709.01236v1`).

## Main definitions

* `Papers.arxiv_1709_01236.initState`, `goodProj`, `badProj`, `goodComponent`, `badComponent`,
  `goodProb`, `goodUnitState`, `badUnitState`, `aaAngle`: good/bad subspace decomposition of
  `|ψ⟩ = U|0^n⟩ = √p |A_ψ⟩ + √(1 - p) |B_ψ⟩`.
* `Papers.arxiv_1709_01236.aaReflection`, `aaOp`, `aaIter`, `aaSuccessProb`, `aaOptimalIters`:
  amplitude amplification operator `G = -U Z_0 U^* Z_χ` and `k`-step iterate `G^k |ψ⟩`.
* `Papers.arxiv_1709_01236.IsAmplitudeEstimate`: formal specification of amplitude estimation
  (`main.tex:643-647`): `|α - α̃| ≤ ε`.
* `Papers.arxiv_1709_01236.aaEigenvecPos`, `aaEigenvecNeg`: eigenbasis
  `|ψ_±⟩ = (1 / √2) (α^{-1/2} |ψ_A⟩ ± i (1 - α)^{-1/2} |ψ_B⟩)` of `G` (`main.tex:668-669`).

## Main results

* `aaReflection_eq_two_proj_sub_id`: `R_A = -U Z_0 U^* = 2|ψ⟩⟨ψ| - I`.
* `aaIter_eq_sin_cos`, `aaSuccessProb_eq_sin_sq`: `G^k |ψ⟩ = sin((2k+1) θ) |A_ψ⟩ +
  cos((2k+1) θ) |B_ψ⟩` and success probability `sin²((2k+1) θ)`.
* `amplitudeAmplification_success`: `k_opt = ⌊π / (4 θ)⌋ ≤ (π / 4) / √p` iterations amplify the
  good-subspace probability from `p` to at least `1 - p`.
* `groverOp_eq_aaOp`, `quantumCounting_of_amplitudeEstimate`: Grover search and quantum counting
  as the special case `U = H^{⊗ n}`.
* `aaEigenvec_orthonormal`, `aaOp_eigenvecPos`, `aaOp_eigenvecNeg`, `initState_eq_eigenvec_comb`:
  exact spectral decomposition `G |ψ_±⟩ = e^{± 2 i θ} |ψ_±⟩` and
  `U|0^n⟩ = (-i / √2) (e^{i θ} |ψ_+⟩ - e^{-i θ} |ψ_-⟩)` (`main.tex:668-687`).
* `amplitudeEstimate_of_phaseEstimate`: approximating either eigenphase `± 2 θ` within `2 ε`
  (mod `2 π`) via phase estimation yields an `ε`-accurate amplitude estimate `sin²(φ̃ / 2)`.
-/

public section

namespace Papers.arxiv_1709_01236

open Finset Real Cslib Cslib.BitString Cslib.Quantum

/-- Initial state `|ψ⟩ = U|0^n⟩` produced by a unitary subroutine `U` (`main.tex:580`). -/
noncomputable def initState {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) : QubitState n :=
  U (ket (zeroBitString n))

/-- `|ψ⟩ = U|0^n⟩` has unit norm. -/
theorem norm_initState {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) :
    ‖initState U‖ = 1 := by
  rw [initState, U.norm_map, norm_ket]

/-- Orthogonal projector `Π_A` onto the good subspace `{x : χ(x) = 1}`. -/
noncomputable def goodProj {n : ℕ} (χ : BooleanFunction n) : QubitState n →ₗ[ℂ] QubitState n where
  toFun ψ := WithLp.toLp 2 fun x ↦ if χ x = true then ψ.ofLp x else 0
  map_add' _ _ := by ext x; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext x
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- Orthogonal projector `Π_B` onto the bad subspace `{x : χ(x) = 0}`. -/
noncomputable def badProj {n : ℕ} (χ : BooleanFunction n) : QubitState n →ₗ[ℂ] QubitState n where
  toFun ψ := WithLp.toLp 2 fun x ↦ if χ x = false then ψ.ofLp x else 0
  map_add' _ _ := by ext x; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext x
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- Coordinate formula for `goodProj`. -/
theorem goodProj_apply {n : ℕ} (χ : BooleanFunction n) (ψ : QubitState n) (x : BitString n) :
    (goodProj χ ψ).ofLp x = if χ x = true then ψ.ofLp x else 0 := by
  rfl

/-- Coordinate formula for `badProj`. -/
theorem badProj_apply {n : ℕ} (χ : BooleanFunction n) (ψ : QubitState n) (x : BitString n) :
    (badProj χ ψ).ofLp x = if χ x = false then ψ.ofLp x else 0 := by
  rfl

/-- Good and bad projections sum to the identity. -/
theorem goodProj_add_badProj {n : ℕ} (χ : BooleanFunction n) (ψ : QubitState n) :
    goodProj χ ψ + badProj χ ψ = ψ := by
  ext x
  simp only [PiLp.add_apply, goodProj_apply, badProj_apply]
  cases χ x <;> simp

/-- Unnormalized good component `|ψ_A⟩ = Π_A (U|0^n⟩)` (`main.tex:668`). -/
noncomputable def goodComponent {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) : QubitState n :=
  goodProj χ (initState U)

/-- Unnormalized bad component `|ψ_B⟩ = Π_B (U|0^n⟩)` (`main.tex:669`). -/
noncomputable def badComponent {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) : QubitState n :=
  badProj χ (initState U)

/-- Success probability `p = α = ‖Π_A U|0^n⟩‖²` of measuring a good outcome on `U|0^n⟩`. -/
noncomputable def goodProb {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) : ℝ :=
  measureProb (initState U) (markedSet χ)

/-- `‖|ψ_A⟩‖² = p`. -/
theorem norm_sq_goodComponent {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) :
    ‖goodComponent U χ‖ ^ 2 = goodProb U χ := by
  rw [EuclideanSpace.norm_sq_eq, goodProb, measureProb, markedSet_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [goodComponent, goodProj_apply]
  split_ifs <;> simp

/-- `‖|ψ_B⟩‖² = 1 - p`. -/
theorem norm_sq_badComponent {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) :
    ‖badComponent U χ‖ ^ 2 = 1 - goodProb U χ := by
  have hsum : ‖goodComponent U χ‖ ^ 2 + ‖badComponent U χ‖ ^ 2 = ‖initState U‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [goodComponent, badComponent, goodProj_apply, badProj_apply]
    cases χ x <;> simp
  rw [norm_sq_goodComponent, norm_initState, one_pow] at hsum
  linarith

/-- `0 ≤ goodProb U χ`. -/
theorem goodProb_nonneg {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) (χ : BooleanFunction n) :
    0 ≤ goodProb U χ :=
  measureProb_nonneg _ _

/-- `goodProb U χ ≤ 1`. -/
theorem goodProb_le_one {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) (χ : BooleanFunction n) :
    goodProb U χ ≤ 1 := by
  have h := norm_sq_badComponent U χ
  linarith [sq_nonneg ‖badComponent U χ‖]

/-- Normalized good state `|A_ψ⟩ = p^{-1/2} |ψ_A⟩`. -/
noncomputable def goodUnitState {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) : QubitState n :=
  (((Real.sqrt (goodProb U χ))⁻¹ : ℝ) : ℂ) • goodComponent U χ

/-- Normalized bad state `|B_ψ⟩ = (1 - p)^{-1/2} |ψ_B⟩`. -/
noncomputable def badUnitState {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) : QubitState n :=
  (((Real.sqrt (1 - goodProb U χ))⁻¹ : ℝ) : ℂ) • badComponent U χ

/-- `|A_ψ⟩` is a unit vector whenever `p > 0`. -/
theorem norm_goodUnitState {n : ℕ} {U : QubitState n ≃ₗᵢ[ℂ] QubitState n}
    {χ : BooleanFunction n} (hp : 0 < goodProb U χ) :
    ‖goodUnitState U χ‖ = 1 := by
  have hsq : ‖goodUnitState U χ‖ ^ 2 = 1 := by
    rw [goodUnitState, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hp.le, norm_sq_goodComponent]
    exact inv_mul_cancel₀ hp.ne'
  nlinarith [norm_nonneg (goodUnitState U χ)]

/-- `|B_ψ⟩` is a unit vector whenever `p < 1`. -/
theorem norm_badUnitState {n : ℕ} {U : QubitState n ≃ₗᵢ[ℂ] QubitState n}
    {χ : BooleanFunction n} (hp : goodProb U χ < 1) :
    ‖badUnitState U χ‖ = 1 := by
  have h1 : 0 < 1 - goodProb U χ := by linarith
  have hsq : ‖badUnitState U χ‖ ^ 2 = 1 := by
    rw [badUnitState, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt h1.le, norm_sq_badComponent]
    exact inv_mul_cancel₀ h1.ne'
  nlinarith [norm_nonneg (badUnitState U χ)]

/-- `|A_ψ⟩` and `|B_ψ⟩` are orthogonal. -/
theorem inner_goodUnitState_badUnitState {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) :
    inner ℂ (goodUnitState U χ) (badUnitState U χ) = 0 := by
  rw [goodUnitState, badUnitState, inner_smul_left, inner_smul_right]
  have horth : inner ℂ (goodComponent U χ) (badComponent U χ) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp only [Pi.star_apply, goodComponent, badComponent, goodProj_apply, badProj_apply]
    cases χ x <;> simp
  rw [horth, mul_zero, mul_zero]

/-- Amplitude amplification angle `θ = arcsin(√p) ∈ [0, π / 2]`. -/
noncomputable def aaAngle {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) : ℝ :=
  Real.arcsin (Real.sqrt (goodProb U χ))

/-- `sin θ = √p`. -/
theorem sin_aaAngle {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) (χ : BooleanFunction n) :
    Real.sin (aaAngle U χ) = Real.sqrt (goodProb U χ) :=
  Real.sin_arcsin (by linarith [Real.sqrt_nonneg (goodProb U χ)])
    (Real.sqrt_le_one.mpr (goodProb_le_one U χ))

/-- `cos θ = √(1 - p)`. -/
theorem cos_aaAngle {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) (χ : BooleanFunction n) :
    Real.cos (aaAngle U χ) = Real.sqrt (1 - goodProb U χ) := by
  rw [aaAngle, Real.cos_arcsin, Real.sq_sqrt (goodProb_nonneg U χ)]

/-- `sin² θ = p`. -/
theorem sin_sq_aaAngle {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) (χ : BooleanFunction n) :
    Real.sin (aaAngle U χ) ^ 2 = goodProb U χ := by
  rw [sin_aaAngle, Real.sq_sqrt (goodProb_nonneg U χ)]

/-- `cos² θ = 1 - p`. -/
theorem cos_sq_aaAngle {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) (χ : BooleanFunction n) :
    Real.cos (aaAngle U χ) ^ 2 = 1 - goodProb U χ := by
  rw [cos_aaAngle, Real.sq_sqrt (by linarith [goodProb_le_one U χ])]

/-- Decomposition `|ψ⟩ = sin θ |A_ψ⟩ + cos θ |B_ψ⟩` (`main.tex:580, 644`). -/
theorem initState_eq_sin_cos {n : ℕ} {U : QubitState n ≃ₗᵢ[ℂ] QubitState n}
    {χ : BooleanFunction n} (hp0 : 0 < goodProb U χ) (hp1 : goodProb U χ < 1) :
    initState U =
      (Real.sin (aaAngle U χ) : ℂ) • goodUnitState U χ +
        (Real.cos (aaAngle U χ) : ℂ) • badUnitState U χ := by
  rw [goodUnitState, badUnitState, smul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, sin_aaAngle, cos_aaAngle,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hp0).ne',
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne',
    Complex.ofReal_one, one_smul, one_smul]
  exact (goodProj_add_badProj χ (initState U)).symm

/-- Reflection `R_A = -U Z_0 U^*` about `|ψ⟩ = U|0^n⟩` (`main.tex:583`). -/
noncomputable def aaReflection {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) :
    QubitState n ≃ₗᵢ[ℂ] QubitState n :=
  (U.symm.trans (reflectionZero n)).trans (U.trans (LinearIsometryEquiv.neg ℂ))

/-- Explicit action `R_A φ = -(U (Z_0 (U⁻¹ φ)))`. -/
theorem aaReflection_apply {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) (φ : QubitState n) :
    aaReflection U φ = -(U (reflectionZero n (U.symm φ))) := by
  rfl

/-- **Reflection about `|ψ⟩ = U|0^n⟩`** (`main.tex:595`):
`R_A = -U Z_0 U^* = 2|ψ⟩⟨ψ| - I`. -/
theorem aaReflection_eq_two_proj_sub_id {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (φ : QubitState n) :
    aaReflection U φ = (2 : ℂ) • (inner ℂ (initState U) φ • initState U) - φ := by
  have hneg : -(U (reflectionZero n (U.symm φ))) = U (-(reflectionZero n (U.symm φ))) := by
    rw [map_neg]
  rw [aaReflection_apply, hneg, neg_reflectionZero_eq, map_sub, map_smul, map_smul,
    U.apply_symm_apply]
  have hinner : inner ℂ (ket (zeroBitString n)) (U.symm φ) = inner ℂ (initState U) φ := by
    rw [initState, ← U.inner_map_map (ket (zeroBitString n)) (U.symm φ), U.apply_symm_apply]
  rw [hinner, initState]

/-- The amplitude amplification iterate `G = R_A R_B = -U Z_0 U^* Z_χ` (`main.tex:583, 664`). -/
noncomputable def aaOp {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) (χ : BooleanFunction n) :
    QubitState n ≃ₗᵢ[ℂ] QubitState n :=
  (phaseOracleZ χ).trans (aaReflection U)

/-- Action of `aaOp`: `G φ = R_A (Z_χ φ)`. -/
theorem aaOp_apply {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n) (χ : BooleanFunction n)
    (φ : QubitState n) :
    aaOp U χ φ = aaReflection U (phaseOracleZ χ φ) := by
  rfl

/-- Grover's operator `G` is the special case `U = H^{⊗ n}` of amplitude amplification. -/
theorem groverOp_eq_aaOp {n : ℕ} (f : BooleanFunction n) :
    groverOp f = aaOp (hadamardNEquiv n) f := by
  ext ψ x
  rw [groverOp_apply, aaOp_apply, diffusionOp_apply, aaReflection_apply, hadamardNEquiv_symm_eq,
    hadamardNEquiv_apply, hadamardNEquiv_apply]

/-- `Z_χ` negates `|A_ψ⟩`. -/
theorem phaseOracleZ_goodUnitState {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) :
    phaseOracleZ χ (goodUnitState U χ) = -goodUnitState U χ := by
  ext x
  simp only [phaseOracleZ_apply, PiLp.neg_apply, goodUnitState, PiLp.smul_apply, goodComponent,
    goodProj_apply, smul_eq_mul]
  cases χ x <;> simp

/-- `Z_χ` fixes `|B_ψ⟩`. -/
theorem phaseOracleZ_badUnitState {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) :
    phaseOracleZ χ (badUnitState U χ) = badUnitState U χ := by
  ext x
  simp only [phaseOracleZ_apply, badUnitState, PiLp.smul_apply, badComponent, badProj_apply,
    smul_eq_mul]
  cases χ x <;> simp

/-- On `span{|A_ψ⟩, |B_ψ⟩}`, `G` rotates by `2 θ` toward `|A_ψ⟩`. -/
theorem aaOp_plane_rotation {n : ℕ} {U : QubitState n ≃ₗᵢ[ℂ] QubitState n}
    {χ : BooleanFunction n} (hp0 : 0 < goodProb U χ) (hp1 : goodProb U χ < 1) (φ : ℝ) :
    aaOp U χ ((Real.sin φ : ℂ) • goodUnitState U χ + (Real.cos φ : ℂ) • badUnitState U χ) =
      (Real.sin (φ + 2 * aaAngle U χ) : ℂ) • goodUnitState U χ +
        (Real.cos (φ + 2 * aaAngle U χ) : ℂ) • badUnitState U χ := by
  set θ := aaAngle U χ
  have hA : inner ℂ (goodUnitState U χ) (goodUnitState U χ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_goodUnitState hp0]; simp
  have hB : inner ℂ (badUnitState U χ) (badUnitState U χ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_badUnitState hp1]; simp
  have hAB : inner ℂ (goodUnitState U χ) (badUnitState U χ) = 0 :=
    inner_goodUnitState_badUnitState U χ
  have hBA : inner ℂ (badUnitState U χ) (goodUnitState U χ) = 0 := by
    rw [← inner_conj_symm, hAB, map_zero]
  have hz :
      phaseOracleZ χ ((Real.sin φ : ℂ) • goodUnitState U χ + (Real.cos φ : ℂ) • badUnitState U χ) =
        (-(Real.sin φ : ℂ)) • goodUnitState U χ + (Real.cos φ : ℂ) • badUnitState U χ := by
    rw [map_add, map_smul, map_smul, phaseOracleZ_goodUnitState, phaseOracleZ_badUnitState,
      smul_neg, neg_smul]
  rw [aaOp_apply, hz, aaReflection_eq_two_proj_sub_id, initState_eq_sin_cos hp0 hp1]
  have hinner :
      inner ℂ ((Real.sin θ : ℂ) • goodUnitState U χ + (Real.cos θ : ℂ) • badUnitState U χ)
          ((-(Real.sin φ : ℂ)) • goodUnitState U χ + (Real.cos φ : ℂ) • badUnitState U χ) =
        (Real.cos (φ + θ) : ℂ) := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hA, hB, hAB,
      hBA, Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add]
    rw [Real.cos_add]
    push_cast
    ring
  rw [hinner]
  have hsin_id :
      (2 : ℝ) * Real.cos (φ + θ) * Real.sin θ + Real.sin φ = Real.sin (φ + 2 * θ) := by
    rw [show φ + 2 * θ = (φ + θ) + θ by ring]
    simp only [Real.sin_add, Real.cos_add]
    linear_combination -Real.sin φ * Real.sin_sq_add_cos_sq θ
  have hcos_id :
      (2 : ℝ) * Real.cos (φ + θ) * Real.cos θ - Real.cos φ = Real.cos (φ + 2 * θ) := by
    rw [show φ + 2 * θ = (φ + θ) + θ by ring]
    simp only [Real.sin_add, Real.cos_add]
    linear_combination Real.cos φ * Real.sin_sq_add_cos_sq θ
  have hsin_c :
      (2 : ℂ) * (Real.cos (φ + θ) : ℂ) * (Real.sin θ : ℂ) + (Real.sin φ : ℂ) =
        (Real.sin (φ + 2 * θ) : ℂ) := by
    exact_mod_cast hsin_id
  have hcos_c :
      (2 : ℂ) * (Real.cos (φ + θ) : ℂ) * (Real.cos θ : ℂ) - (Real.cos φ : ℂ) =
        (Real.cos (φ + 2 * θ) : ℂ) := by
    exact_mod_cast hcos_id
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ← hsin_c, ← hcos_c]
  module

/-- Action of `G` on `|A_ψ⟩`: `G |A_ψ⟩ = cos(2 θ) |A_ψ⟩ - sin(2 θ) |B_ψ⟩`. -/
theorem aaOp_goodUnitState {n : ℕ} {U : QubitState n ≃ₗᵢ[ℂ] QubitState n}
    {χ : BooleanFunction n} (hp0 : 0 < goodProb U χ) (hp1 : goodProb U χ < 1) :
    aaOp U χ (goodUnitState U χ) =
      (Real.cos (2 * aaAngle U χ) : ℂ) • goodUnitState U χ -
        (Real.sin (2 * aaAngle U χ) : ℂ) • badUnitState U χ := by
  have h := aaOp_plane_rotation hp0 hp1 (Real.pi / 2)
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two, Complex.ofReal_one, Complex.ofReal_zero,
    one_smul, zero_smul, add_zero, add_comm (Real.pi / 2), Real.sin_add_pi_div_two,
    Real.cos_add_pi_div_two, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at h
  exact h

/-- Action of `G` on `|B_ψ⟩`: `G |B_ψ⟩ = sin(2 θ) |A_ψ⟩ + cos(2 θ) |B_ψ⟩`. -/
theorem aaOp_badUnitState {n : ℕ} {U : QubitState n ≃ₗᵢ[ℂ] QubitState n}
    {χ : BooleanFunction n} (hp0 : 0 < goodProb U χ) (hp1 : goodProb U χ < 1) :
    aaOp U χ (badUnitState U χ) =
      (Real.sin (2 * aaAngle U χ) : ℂ) • goodUnitState U χ +
        (Real.cos (2 * aaAngle U χ) : ℂ) • badUnitState U χ := by
  have h := aaOp_plane_rotation hp0 hp1 0
  simpa using h

/-- The state `G^k |ψ⟩` after `k` amplitude amplification iterations. -/
noncomputable def aaIter {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) (k : ℕ) : QubitState n :=
  ((aaOp U χ) ^ k) (initState U)

/-- Closed form `G^k |ψ⟩ = sin((2k+1) θ) |A_ψ⟩ + cos((2k+1) θ) |B_ψ⟩`. -/
theorem aaIter_eq_sin_cos {n : ℕ} {U : QubitState n ≃ₗᵢ[ℂ] QubitState n}
    {χ : BooleanFunction n} (hp0 : 0 < goodProb U χ) (hp1 : goodProb U χ < 1) (k : ℕ) :
    aaIter U χ k =
      (Real.sin ((2 * k + 1) * aaAngle U χ) : ℂ) • goodUnitState U χ +
        (Real.cos ((2 * k + 1) * aaAngle U χ) : ℂ) • badUnitState U χ := by
  induction k with
  | zero =>
    simpa [aaIter] using initState_eq_sin_cos hp0 hp1
  | succ k ih =>
    have hsucc : aaIter U χ (k + 1) = aaOp U χ (aaIter U χ k) := by
      rw [aaIter, pow_succ']; rfl
    rw [hsucc, ih, aaOp_plane_rotation hp0 hp1]
    have harg :
        (2 * (k : ℝ) + 1) * aaAngle U χ + 2 * aaAngle U χ =
          (2 * ((k + 1 : ℕ) : ℝ) + 1) * aaAngle U χ := by
      push_cast; ring
    rw [harg]

/-- Success probability of measuring a good item after `k` amplitude amplification steps. -/
noncomputable def aaSuccessProb {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) (k : ℕ) : ℝ :=
  measureProb (aaIter U χ k) (markedSet χ)

/-- Amplitude amplification success probability equals `sin²((2k + 1) θ)` for all `p ∈ [0, 1]`. -/
theorem aaSuccessProb_eq_sin_sq {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) (k : ℕ) :
    aaSuccessProb U χ k = Real.sin ((2 * k + 1) * aaAngle U χ) ^ 2 := by
  rcases (goodProb_nonneg U χ).eq_or_lt with hp0 | hp0
  · have hgood0 : goodComponent U χ = 0 := by
      have hsq : ‖goodComponent U χ‖ ^ 2 = 0 := by rw [norm_sq_goodComponent, ← hp0]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hbad : initState U = badComponent U χ := by
      have h := goodProj_add_badProj χ (initState U)
      change goodComponent U χ + badComponent U χ = initState U at h
      rw [hgood0, zero_add] at h
      exact h.symm
    have hz : phaseOracleZ χ (initState U) = initState U := by
      rw [hbad]
      ext x
      simp only [phaseOracleZ_apply, badComponent, badProj_apply]
      cases χ x <;> simp
    have hfix : aaOp U χ (initState U) = initState U := by
      rw [aaOp_apply, hz, aaReflection_eq_two_proj_sub_id, inner_self_eq_norm_sq_to_K,
        norm_initState]
      norm_num
      module
    have hiter : aaIter U χ k = initState U := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hsucc : aaIter U χ (k + 1) = aaOp U χ (aaIter U χ k) := by
          rw [aaIter, pow_succ']; rfl
        rw [hsucc, ih, hfix]
    have hθ : aaAngle U χ = 0 := by rw [aaAngle, ← hp0, Real.sqrt_zero, Real.arcsin_zero]
    rw [aaSuccessProb, hiter, hθ]
    change goodProb U χ = _
    rw [← hp0]
    simp
  · rcases (goodProb_le_one U χ).lt_or_eq with hp1 | hp1
    · rw [aaSuccessProb, aaIter_eq_sin_cos hp0 hp1 k, measureProb]
      have hterm : ∀ x ∈ markedSet χ,
          ‖((Real.sin ((2 * (k : ℝ) + 1) * aaAngle U χ) : ℂ) • goodUnitState U χ +
              (Real.cos ((2 * (k : ℝ) + 1) * aaAngle U χ) : ℂ) • badUnitState U χ).ofLp x‖ ^ 2 =
            Real.sin ((2 * (k : ℝ) + 1) * aaAngle U χ) ^ 2 *
              ‖(goodUnitState U χ).ofLp x‖ ^ 2 := by
        intro x hx
        have hχ : χ x = true := mem_markedSet.mp hx
        have hbad0 : (badUnitState U χ).ofLp x = 0 := by
          simp [badUnitState, badComponent, badProj_apply, hχ]
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hbad0, smul_zero, add_zero,
          norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hnorm : ∑ x ∈ markedSet χ, ‖(goodUnitState U χ).ofLp x‖ ^ 2 = 1 := by
        have hall : ∑ x : BitString n, ‖(goodUnitState U χ).ofLp x‖ ^ 2 = 1 := by
          rw [← EuclideanSpace.norm_sq_eq, norm_goodUnitState hp0, one_pow]
        rw [markedSet_eq_filter, Finset.sum_filter]
        rw [← hall]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : χ x = true
        · simp [hx]
        · have h0 : (goodUnitState U χ).ofLp x = 0 := by
            simp [goodUnitState, goodComponent, goodProj_apply, hx]
          simp [hx, h0]
      rw [hnorm, mul_one]
    · have hbad0 : badComponent U χ = 0 := by
        have hsq : ‖badComponent U χ‖ ^ 2 = 0 := by rw [norm_sq_badComponent, hp1, sub_self]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hgood : initState U = goodComponent U χ := by
        have h := goodProj_add_badProj χ (initState U)
        change goodComponent U χ + badComponent U χ = initState U at h
        rw [hbad0, add_zero] at h
        exact h.symm
      have hz : phaseOracleZ χ (initState U) = -initState U := by
        rw [hgood]
        ext x
        simp only [phaseOracleZ_apply, PiLp.neg_apply, goodComponent, goodProj_apply]
        cases χ x <;> simp
      have hneg : aaOp U χ (initState U) = -initState U := by
        rw [aaOp_apply, hz, aaReflection_eq_two_proj_sub_id, inner_neg_right,
          inner_self_eq_norm_sq_to_K, norm_initState]
        norm_num
        module
      have hiter : aaIter U χ k = ((-1 : ℂ) ^ k) • initState U := by
        induction k with
        | zero => simp [aaIter]
        | succ k ih =>
          have hsucc : aaIter U χ (k + 1) = aaOp U χ (aaIter U χ k) := by
            rw [aaIter, pow_succ']; rfl
          rw [hsucc, ih, map_smul, hneg, smul_neg, pow_succ]
          module
      have hθ : aaAngle U χ = Real.pi / 2 := by
        rw [aaAngle, hp1, Real.sqrt_one, Real.arcsin_one]
      have hsin : Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2)) ^ 2 = 1 := by
        rw [Real.sin_sq, show (2 * (k : ℝ) + 1) * (Real.pi / 2) = k * Real.pi + Real.pi / 2 by ring,
          Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
        ring
      rw [aaSuccessProb, hiter, measureProb_smul, norm_pow, norm_neg, norm_one, one_pow, one_pow,
        one_mul, hθ, hsin]
      exact hp1

/-- Optimal number of amplitude amplification iterations `⌊π / (4 θ)⌋`. -/
noncomputable def aaOptimalIters {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) : ℕ :=
  ⌊Real.pi / (4 * aaAngle U χ)⌋₊

/-- **Quantum Amplitude Amplification theorem** (`main.tex:565-569, 595-598`): for any unitary `U`
with initial good-outcome probability `p > 0`, `k_opt = ⌊π / (4 θ)⌋` iterations boost the success
probability to at least `1 - p` using at most `(π / 4) / √p` invocations of `G`. -/
theorem amplitudeAmplification_success {n : ℕ} {U : QubitState n ≃ₗᵢ[ℂ] QubitState n}
    {χ : BooleanFunction n} (hp : 0 < goodProb U χ) :
    1 - goodProb U χ ≤ aaSuccessProb U χ (aaOptimalIters U χ) ∧
      (aaOptimalIters U χ : ℝ) ≤ (Real.pi / 4) / Real.sqrt (goodProb U χ) := by
  set θ := aaAngle U χ
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hp)
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  set k := aaOptimalIters U χ
  have hk1 : (k : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
  have hk2 : Real.pi / (4 * θ) < k + 1 := Nat.lt_floor_add_one _
  set η := Real.pi / 2 - (2 * (k : ℝ) + 1) * θ
  have hη_le : η ≤ θ := by
    have := (div_lt_iff₀ (by positivity)).mp hk2
    dsimp only [η]; linarith
  have hη_ge : -θ ≤ η := by
    have := (le_div_iff₀ (by positivity)).mp hk1
    dsimp only [η]; linarith
  refine ⟨?_, ?_⟩
  · rw [aaSuccessProb_eq_sin_sq]
    have hrew : (2 * (k : ℝ) + 1) * θ = Real.pi / 2 - η := by dsimp only [η]; ring
    rw [hrew, Real.sin_pi_div_two_sub]
    have hsin_le : Real.sin η ^ 2 ≤ Real.sin θ ^ 2 := by
      have h1 : Real.sin η ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθpi hη_le
      have h2 : -Real.sin θ ≤ Real.sin η := by
        rw [← Real.sin_neg]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hη_ge
      nlinarith
    rw [sin_sq_aaAngle] at hsin_le
    nlinarith [Real.sin_sq_add_cos_sq η]
  · calc
      (k : ℝ) ≤ Real.pi / (4 * θ) := hk1
      _ ≤ Real.pi / (4 * Real.sin θ) := by
            gcongr
            · rw [sin_aaAngle]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hp)
            · exact Real.sin_le hθ0.le
      _ = (Real.pi / 4) / Real.sqrt (goodProb U χ) := by
            rw [sin_aaAngle]
            ring

/-! ### Amplitude estimation, quantum counting, and eigenbasis (Subsection 3.1,
`main.tex:643-693`) -/

/-- **Definition (Amplitude Estimation)** (`main.tex:643-647`): given `U|0^n⟩ = √α |A_ψ⟩ +
√(1 - α) |B_ψ⟩`, a real number `α̃` is an `ε`-accurate amplitude estimate if `|α - α̃| ≤ ε`. -/
def IsAmplitudeEstimate {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) (ε α_est : ℝ) : Prop :=
  |goodProb U χ - α_est| ≤ ε

/-- For `U = H^{⊗ n}`, the good-subspace probability is `α = a / 2^n` (`main.tex:651-652`). -/
theorem quantumCounting_goodProb {n : ℕ} (f : BooleanFunction n) :
    goodProb (hadamardNEquiv n) f = (markedCount f : ℝ) / 2 ^ n := by
  have hinit : initState (hadamardNEquiv n) = uniformState n :=
    (uniformState_eq_hadamardNEquiv_ket n).symm
  rw [goodProb, hinit, measureProb]
  have hterm : ∀ x ∈ markedSet f, ‖(uniformState n).ofLp x‖ ^ 2 = ((2 ^ n : ℝ))⁻¹ := fun x _ ↦ by
    rw [uniformState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
    markedSet_eq_filter, ← markedCount_eq_card_filter]

/-- **Quantum counting from amplitude estimation** (`main.tex:649-658`): for `U = H^{⊗ n}`,
an `ε`-accurate amplitude estimate `α̃` yields a `(2^n · ε)`-accurate estimate `2^n · α̃` for the
number `a = |A|` of marked items. -/
theorem quantumCounting_of_amplitudeEstimate {n : ℕ} {f : BooleanFunction n} {ε α_est : ℝ}
    (hest : IsAmplitudeEstimate (hadamardNEquiv n) f ε α_est) :
    |(markedCount f : ℝ) - (2 ^ n : ℝ) * α_est| ≤ (2 ^ n : ℝ) * ε := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  rw [IsAmplitudeEstimate, quantumCounting_goodProb] at hest
  have hrew : (markedCount f : ℝ) - (2 ^ n : ℝ) * α_est =
      (2 ^ n : ℝ) * ((markedCount f : ℝ) / 2 ^ n - α_est) := by
    field_simp
  rw [hrew, abs_mul, abs_of_pos hN]
  exact mul_le_mul_of_nonneg_left hest hN.le

/-- Positive eigenstate `|ψ_+⟩ = 2^{-1/2} (α^{-1/2} |ψ_A⟩ + i (1 - α)^{-1/2} |ψ_B⟩)` of `G`
(`main.tex:668-669`). -/
noncomputable def aaEigenvecPos {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) : QubitState n :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (goodUnitState U χ + Complex.I • badUnitState U χ)

/-- Negative eigenstate `|ψ_-⟩ = 2^{-1/2} (α^{-1/2} |ψ_A⟩ - i (1 - α)^{-1/2} |ψ_B⟩)` of `G`
(`main.tex:668-669`). -/
noncomputable def aaEigenvecNeg {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (χ : BooleanFunction n) : QubitState n :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (goodUnitState U χ - Complex.I • badUnitState U χ)

/-- **Eigenbasis orthonormality** (`main.tex:673`): `|ψ_+⟩` and `|ψ_-⟩` form an orthonormal basis
of `span{|A_ψ⟩, |B_ψ⟩}` whenever `0 < α < 1`. -/
theorem aaEigenvec_orthonormal {n : ℕ} {U : QubitState n ≃ₗᵢ[ℂ] QubitState n}
    {χ : BooleanFunction n} (hp0 : 0 < goodProb U χ) (hp1 : goodProb U χ < 1) :
    ‖aaEigenvecPos U χ‖ = 1 ∧
      ‖aaEigenvecNeg U χ‖ = 1 ∧
      inner ℂ (aaEigenvecPos U χ) (aaEigenvecNeg U χ) = 0 := by
  have hA : inner ℂ (goodUnitState U χ) (goodUnitState U χ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_goodUnitState hp0]; simp
  have hB : inner ℂ (badUnitState U χ) (badUnitState U χ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_badUnitState hp1]; simp
  have hAB : inner ℂ (goodUnitState U χ) (badUnitState U χ) = 0 :=
    inner_goodUnitState_badUnitState U χ
  have hBA : inner ℂ (badUnitState U χ) (goodUnitState U χ) = 0 := by
    rw [← inner_conj_symm, hAB, map_zero]
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num), Complex.ofReal_inv,
      Complex.ofReal_ofNat]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hnorm_pos : ‖aaEigenvecPos U χ‖ = 1 := by
    have hinner : inner ℂ (aaEigenvecPos U χ) (aaEigenvecPos U χ) = 1 := by
      rw [aaEigenvecPos, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_right, inner_smul_left, hA, hB, hAB, hBA]
      simp only [Complex.conj_I, mul_one, mul_zero, add_zero, zero_add]
      linear_combination (2 : ℂ) * hsq2 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 * hI2
    have hsq : ‖aaEigenvecPos U χ‖ ^ 2 = 1 := by
      have hre : RCLike.re (inner ℂ (aaEigenvecPos U χ) (aaEigenvecPos U χ)) = 1 := by
        simpa using congrArg Complex.re hinner
      have hreal : RCLike.re (inner ℂ (aaEigenvecPos U χ) (aaEigenvecPos U χ)) =
          ‖aaEigenvecPos U χ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      linarith
    nlinarith [norm_nonneg (aaEigenvecPos U χ)]
  have hnorm_neg : ‖aaEigenvecNeg U χ‖ = 1 := by
    have hinner : inner ℂ (aaEigenvecNeg U χ) (aaEigenvecNeg U χ) = 1 := by
      rw [aaEigenvecNeg, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_right, inner_smul_left, hA, hB, hAB, hBA]
      simp only [Complex.conj_I, mul_one, mul_zero, sub_zero, zero_sub, sub_neg_eq_add]
      linear_combination (2 : ℂ) * hsq2 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 * hI2
    have hsq : ‖aaEigenvecNeg U χ‖ ^ 2 = 1 := by
      have hre : RCLike.re (inner ℂ (aaEigenvecNeg U χ) (aaEigenvecNeg U χ)) = 1 := by
        simpa using congrArg Complex.re hinner
      have hreal : RCLike.re (inner ℂ (aaEigenvecNeg U χ) (aaEigenvecNeg U χ)) =
          ‖aaEigenvecNeg U χ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      linarith
    nlinarith [norm_nonneg (aaEigenvecNeg U χ)]
  have horth : inner ℂ (aaEigenvecPos U χ) (aaEigenvecNeg U χ) = 0 := by
    rw [aaEigenvecPos, aaEigenvecNeg, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_add_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_right, inner_smul_left, hA, hB, hAB, hBA]
    simp only [Complex.conj_I, mul_one, mul_zero, sub_zero, zero_sub]
    linear_combination (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 * hI2
  exact ⟨hnorm_pos, hnorm_neg, horth⟩

/-- **Positive eigenvector equation** (`main.tex:671-672`): `G |ψ_+⟩ = e^{2 i θ_α} |ψ_+⟩`. -/
theorem aaOp_eigenvecPos {n : ℕ} {U : QubitState n ≃ₗᵢ[ℂ] QubitState n}
    {χ : BooleanFunction n} (hp0 : 0 < goodProb U χ) (hp1 : goodProb U χ < 1) :
    aaOp U χ (aaEigenvecPos U χ) =
      Complex.exp (2 * Complex.I * (aaAngle U χ : ℂ)) • aaEigenvecPos U χ := by
  set θ := aaAngle U χ
  have hexp : Complex.exp (2 * Complex.I * (θ : ℂ)) =
      (Real.cos (2 * θ) : ℂ) + Complex.I * (Real.sin (2 * θ) : ℂ) := by
    rw [show 2 * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm (Complex.sin _)]
  rw [aaEigenvecPos, map_smul, map_add, map_smul, aaOp_goodUnitState hp0 hp1,
    aaOp_badUnitState hp0 hp1, hexp, smul_comm _ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]
  congr 1
  ext x
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -(Real.sin (2 * θ) : ℂ) * (badUnitState U χ).ofLp x * hI2

/-- **Negative eigenvector equation** (`main.tex:671-672`): `G |ψ_-⟩ = e^{-2 i θ_α} |ψ_-⟩`. -/
theorem aaOp_eigenvecNeg {n : ℕ} {U : QubitState n ≃ₗᵢ[ℂ] QubitState n}
    {χ : BooleanFunction n} (hp0 : 0 < goodProb U χ) (hp1 : goodProb U χ < 1) :
    aaOp U χ (aaEigenvecNeg U χ) =
      Complex.exp (-2 * Complex.I * (aaAngle U χ : ℂ)) • aaEigenvecNeg U χ := by
  set θ := aaAngle U χ
  have hexp : Complex.exp (-2 * Complex.I * (θ : ℂ)) =
      (Real.cos (2 * θ) : ℂ) - Complex.I * (Real.sin (2 * θ) : ℂ) := by
    rw [show -2 * Complex.I * (θ : ℂ) = ((-(2 * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  rw [aaEigenvecNeg, map_smul, map_sub, map_smul, aaOp_goodUnitState hp0 hp1,
    aaOp_badUnitState hp0 hp1, hexp, smul_comm _ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]
  congr 1
  ext x
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -(Real.sin (2 * θ) : ℂ) * (badUnitState U χ).ofLp x * hI2

/-- **Eigenbasis expansion of `U|0^n⟩`** (`main.tex:686-687`):
`U|0^n⟩ = (-i / √2) (e^{i θ_α} |ψ_+⟩ - e^{-i θ_α} |ψ_-⟩)`. -/
theorem initState_eq_eigenvec_comb {n : ℕ} {U : QubitState n ≃ₗᵢ[ℂ] QubitState n}
    {χ : BooleanFunction n} (hp0 : 0 < goodProb U χ) (hp1 : goodProb U χ < 1) :
    initState U =
      (-Complex.I / (Real.sqrt 2 : ℂ)) •
        (Complex.exp (Complex.I * (aaAngle U χ : ℂ)) • aaEigenvecPos U χ -
          Complex.exp (-Complex.I * (aaAngle U χ : ℂ)) • aaEigenvecNeg U χ) := by
  set θ := aaAngle U χ
  have hexp_pos : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hexp_neg : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  have hcoeff : (-Complex.I / (Real.sqrt 2 : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
      -Complex.I / 2 := by
    rw [div_eq_mul_inv, mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num), Complex.ofReal_inv, Complex.ofReal_ofNat, div_eq_mul_inv]
  rw [initState_eq_sin_cos hp0 hp1, aaEigenvecPos, aaEigenvecNeg, hexp_pos, hexp_neg]
  rw [smul_comm _ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ), smul_comm _ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ),
    ← smul_sub, smul_smul, hcoeff]
  ext x
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination
    ((Real.sin θ : ℂ) * (goodUnitState U χ).ofLp x +
      (Real.cos θ : ℂ) * (badUnitState U χ).ofLp x) * hI2

/-- **Phase-estimation-to-amplitude-estimation recovery** (`main.tex:681-693`): whether phase
estimation returns an approximation `φ̃` to `+2 θ_α` or `-2 θ_α` (modulo `2 π`) within error
`2 ε`, the output `α̃ = sin²(φ̃ / 2)` satisfies `IsAmplitudeEstimate U χ ε α̃`. -/
theorem amplitudeEstimate_of_phaseEstimate {n : ℕ} {U : QubitState n ≃ₗᵢ[ℂ] QubitState n}
    {χ : BooleanFunction n} {ε φ_est : ℝ}
    (hpe : ∃ s : Bool, ∃ m : ℤ,
      |φ_est - ((if s then (2 : ℝ) else -2) * aaAngle U χ + 2 * Real.pi * m)| ≤ 2 * ε) :
    IsAmplitudeEstimate U χ ε (Real.sin (φ_est / 2) ^ 2) := by
  obtain ⟨s, m, hbound⟩ := hpe
  set θ := aaAngle U χ
  set θ' : ℝ := (if s then (1 : ℝ) else -1) * θ + Real.pi * m
  have hsin_sq_eq : Real.sin θ' ^ 2 = goodProb U χ := by
    rw [← sin_sq_aaAngle U χ]
    dsimp only [θ']
    have hshift : Real.sin ((if s then (1 : ℝ) else -1) * θ + m * Real.pi) ^ 2 =
        Real.sin ((if s then (1 : ℝ) else -1) * θ) ^ 2 := by
      rw [Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul,
        mul_comm m ((2 : ℕ) : ℤ), zpow_mul]
      norm_num
    rw [mul_comm Real.pi (m : ℝ), hshift]
    cases s <;> simp [θ]
  have hdiff : |φ_est / 2 - θ'| ≤ ε := by
    have hrew : φ_est - ((if s then (2 : ℝ) else -2) * θ + 2 * Real.pi * m) =
        2 * (φ_est / 2 - θ') := by
      dsimp only [θ']
      cases s <;> simp <;> ring
    rw [hrew, abs_mul, abs_of_pos two_pos] at hbound
    linarith
  rw [IsAmplitudeEstimate, ← hsin_sq_eq, abs_sub_comm]
  have htrig : ∀ u v : ℝ, Real.sin u ^ 2 - Real.sin v ^ 2 =
      Real.sin (u - v) * Real.sin (u + v) := fun u v ↦ by
    rw [Real.sin_sub, Real.sin_add]
    have h1 := Real.sin_sq_add_cos_sq u
    have h2 := Real.sin_sq_add_cos_sq v
    nlinarith
  rw [htrig (φ_est / 2) θ', abs_mul]
  calc
    |Real.sin (φ_est / 2 - θ')| * |Real.sin (φ_est / 2 + θ')|
        ≤ |Real.sin (φ_est / 2 - θ')| * 1 := by
          gcongr
          exact Real.abs_sin_le_one _
    _ = |Real.sin (φ_est / 2 - θ')| := mul_one _
    _ ≤ |φ_est / 2 - θ'| := Real.abs_sin_le_abs
    _ ≤ ε := hdiff

/-- Non-degenerate witness for Section 3 (`n = 3`, `U = H^{⊗ 3}`, `a = 2`): inhabits amplitude
amplification, eigenbasis decomposition (`0 < α = 1/4 < 1`), and quantum counting. -/
theorem amplitudeAmplification_nonvacuity_witness :
    let f : BooleanFunction 3 := fun x ↦ decide (x 0 = false ∧ x 1 = false)
    goodProb (hadamardNEquiv 3) f = 1 / 4 ∧
      aaSuccessProb (hadamardNEquiv 3) f (aaOptimalIters (hadamardNEquiv 3) f) ≥ 3 / 4 ∧
      IsAmplitudeEstimate (hadamardNEquiv 3) f (1 / 16) (1 / 4) := by
  intro f
  have hcount : markedCount f = 2 := by
    rw [markedCount_eq_card_filter]
    decide
  have hp : goodProb (hadamardNEquiv 3) f = 1 / 4 := by
    rw [quantumCounting_goodProb, hcount]
    norm_num
  have hamp := (amplitudeAmplification_success (U := hadamardNEquiv 3) (χ := f)
    (by rw [hp]; norm_num)).1
  rw [hp] at hamp
  refine ⟨hp, by linarith, ?_⟩
  rw [IsAmplitudeEstimate, hp, sub_self, abs_zero]
  norm_num

end Papers.arxiv_1709_01236
