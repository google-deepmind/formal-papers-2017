module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Chen, Ziru Chen, Lin X. Cai, Yu Cheng,
   "Energy-Throughput Tradeoff in Sustainable Cloud-RAN with Energy Harvesting",
   arXiv:1705.02968 (v1), https://arxiv.org/abs/1705.02968, DOI:
   https://doi.org/10.1109/ICC.2017.7996495. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1705_02968.SystemModel
public import TauCeti.Analysis.Matrix.Sqrt
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Rank-One Optimality and Online Beamforming Algorithm for Sustainable Cloud-RAN

Dual decomposition, matrix square-root whitening, rank-one optimality of the semidefinite
relaxation, and causal online power/RF-target allocation for downlink SWIPT in a sustainable
Cloud-RAN with `L` energy-harvesting base stations across `N` time slots and `M` power-constant
intervals.

## Main declarations

* `Papers.arxiv_1705_02968.dualWeightMat` — interval dual weight matrix
  `B_m = diag(∑_{t ≥ m} λ_{1,t}, …, ∑_{t ≥ m} λ_{L,t}) - μ G`.
* `Papers.arxiv_1705_02968.dualSubproblemObj` — per-interval dual subproblem objective
  `c(W) - Re tr(B W)`.
* `Papers.arxiv_1705_02968.intervalLagrangian` and
  `Papers.arxiv_1705_02968.intervalLagrangian_eq_sum_dualSubproblem` — interval Lagrangian
  and its decomposition into per-interval subproblems (Eqs. (15)–(16)).
* `Papers.arxiv_1705_02968.invSqrtMat`, `Papers.arxiv_1705_02968.isHermitian_cfcSqrt`,
  `Papers.arxiv_1705_02968.cfcSqrt_mul_self`, `Papers.arxiv_1705_02968.isUnit_cfcSqrt`,
  `Papers.arxiv_1705_02968.isHermitian_invSqrtMat`,
  `Papers.arxiv_1705_02968.invSqrtMat_mul_cfcSqrt`,
  `Papers.arxiv_1705_02968.cfcSqrt_mul_invSqrtMat`,
  `Papers.arxiv_1705_02968.invSqrtMat_mul_self` — inverse square-root matrix `B^{-1/2}` and its
  positive-definite algebraic identities.
* `Papers.arxiv_1705_02968.equivChannelVec`, `Papers.arxiv_1705_02968.equivChannelNormSq`,
  `Papers.arxiv_1705_02968.equivChannelDir`, `Papers.arxiv_1705_02968.optIntervalCov`, and
  `Papers.arxiv_1705_02968.optIntervalBeamformer` — whitened channel and closed-form
  water-filling optimal rank-one solution (Theorem 1, Eq. (17)).
* `Papers.arxiv_1705_02968.optIntervalCov_maximizes_dualSubproblem` and
  `Papers.arxiv_1705_02968.optIntervalCov_unique_maximizer` — global optimality and uniqueness
  of `optIntervalCov` on `dualSubproblemObj`.
* `Papers.arxiv_1705_02968.optIntervalBeamformer_rate_eq` — closed-form optimal interval data
  rate (Eq. (18)).
* `Papers.arxiv_1705_02968.theorem_1_rank_one_optimal` — rank-at-most-one optimality of every
  interval covariance matrix under `B_m ≻ 0` and zero duality gap (Theorem 1).
* `Papers.arxiv_1705_02968.onlinePowerFactor`, `Papers.arxiv_1705_02968.onlinePowerAlloc`,
  `Papers.arxiv_1705_02968.onlineResidualEnergy`, and
  `Papers.arxiv_1705_02968.onlineRfTarget` — causal online power and RF target allocation
  (Section III-C, unnumbered), with `onlinePowerAlloc_nonneg`, `onlinePowerAlloc_causal`, and
  `sum_onlineRfTarget_eq`.
* `Papers.arxiv_1705_02968.exists_nondegenerate_rankOne_optimal_witness` — concrete
  intended-domain witness with `L = 2`, `M = 1`, nonzero channels, `B_0 ≻ 0`, and rank-`1`
  positive-rate optimum.

## Source correspondence

* Section III-B, Eqs. (15)–(18) and Theorem 1 (`arXiv:1705.02968v1`, `submit_v6.tex:302-360`).
* Section III-C, Online Algorithm (unnumbered display formulas, `submit_v6.tex:362-375`).
-/

public section

namespace Papers.arxiv_1705_02968

open scoped ComplexOrder Matrix MatrixOrder

section DualDecomposition

variable {L M : ℕ}

/-- Dual weight matrix
`B_m = diag(∑_{t ≥ m} λ_{1,t}, …, ∑_{t ≥ m} λ_{L,t}) - μ G`
associated with interval `m`. -/
@[expose] def dualWeightMat (g : Fin L → ℂ) (lam : Fin L → Fin M → ℝ) (mu : ℝ) (m : Fin M) :
    Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal (fun l ↦ ((∑ t ∈ Finset.Ici m, lam l t : ℝ) : ℂ)) - (mu : ℂ) • erChannelMat g

lemma dualWeightMat_def (g : Fin L → ℂ) (lam : Fin L → Fin M → ℝ) (mu : ℝ) (m : Fin M) :
    dualWeightMat g lam mu m =
      Matrix.diagonal (fun l ↦ ((∑ t ∈ Finset.Ici m, lam l t : ℝ) : ℂ)) -
        (mu : ℂ) • erChannelMat g := rfl

/-- Per-interval dual subproblem objective
`c(W) - Re tr(B W) = log (1 + Re (hᴴ W h) / σ ^ 2) - Re tr(B W)`. -/
@[expose] noncomputable def dualSubproblemObj (h : Fin L → ℂ) (σ : ℝ)
    (B W : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  slotRate h σ W - Complex.re (Matrix.trace (B * W))

lemma dualSubproblemObj_def (h : Fin L → ℂ) (σ : ℝ) (B W : Matrix (Fin L) (Fin L) ℂ) :
    dualSubproblemObj h σ B W = slotRate h σ W - Complex.re (Matrix.trace (B * W)) := rfl

/-- Lagrangian function of the interval-grouped semidefinite relaxation (Eq. (15))
with interval durations `I`, cumulative energy budgets `cumE`, interval covariance matrices
`Wtilde`, energy dual variables `lam`, and RF charging dual variable `mu`. -/
@[expose] noncomputable def intervalLagrangian (η : ℝ) (h g : Fin L → ℂ) (σ q : ℝ)
    (I : Fin M → ℕ) (cumE : Fin L → Fin M → ℝ)
    (Wtilde : Fin M → Matrix (Fin L) (Fin L) ℂ)
    (lam : Fin L → Fin M → ℝ) (mu : ℝ) : ℝ :=
  (∑ m : Fin M, (I m : ℝ) * slotRate h σ (Wtilde m)) +
    mu * (Complex.re (Matrix.trace ((∑ m : Fin M, (I m : ℂ) • Wtilde m) * erChannelMat g)) -
      q / η) -
    ∑ l : Fin L, ∑ m : Fin M, lam l m *
      (Complex.re (Matrix.trace ((∑ t ∈ Finset.Iic m, (I t : ℂ) • Wtilde t) *
        bsSelectMat l)) - cumE l m)

lemma intervalLagrangian_def (η : ℝ) (h g : Fin L → ℂ) (σ q : ℝ)
    (I : Fin M → ℕ) (cumE : Fin L → Fin M → ℝ)
    (Wtilde : Fin M → Matrix (Fin L) (Fin L) ℂ)
    (lam : Fin L → Fin M → ℝ) (mu : ℝ) :
    intervalLagrangian η h g σ q I cumE Wtilde lam mu =
      (∑ m : Fin M, (I m : ℝ) * slotRate h σ (Wtilde m)) +
        mu * (Complex.re (Matrix.trace ((∑ m : Fin M, (I m : ℂ) • Wtilde m) *
          erChannelMat g)) - q / η) -
        ∑ l : Fin L, ∑ m : Fin M, lam l m *
          (Complex.re (Matrix.trace ((∑ t ∈ Finset.Iic m, (I t : ℂ) • Wtilde t) *
            bsSelectMat l)) - cumE l m) := rfl

private lemma diagonal_eq_sum_smul_bsSelectMat (c : Fin L → ℂ) :
    Matrix.diagonal c = ∑ l : Fin L, c l • bsSelectMat l := by
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, bsSelectMat_apply,
    smul_eq_mul, mul_ite, mul_zero]
  split_ifs with hij
  · subst hij
    simp [Pi.single_apply]
  · simp

/-- Dual decomposition of `intervalLagrangian` into per-interval subproblems
`dualSubproblemObj h σ (dualWeightMat g lam mu m) (Wtilde m)` (Eq. (16)). -/
theorem intervalLagrangian_eq_sum_dualSubproblem (η : ℝ) (h g : Fin L → ℂ) (σ q : ℝ)
    (I : Fin M → ℕ) (cumE : Fin L → Fin M → ℝ)
    (Wtilde : Fin M → Matrix (Fin L) (Fin L) ℂ)
    (lam : Fin L → Fin M → ℝ) (mu : ℝ) :
    intervalLagrangian η h g σ q I cumE Wtilde lam mu =
      (∑ m : Fin M, (I m : ℝ) *
        dualSubproblemObj h σ (dualWeightMat g lam mu m) (Wtilde m)) +
      (∑ l : Fin L, ∑ m : Fin M, lam l m * cumE l m) - mu * q / η := by
  have hG :
      mu * Complex.re (Matrix.trace ((∑ m : Fin M, (I m : ℂ) • Wtilde m) * erChannelMat g)) =
        ∑ m : Fin M, (I m : ℝ) *
          Complex.re (Matrix.trace (((mu : ℂ) • erChannelMat g) * Wtilde m)) := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.real_smul, Complex.smul_re, smul_eq_mul, Matrix.trace_mul_comm,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Complex.real_smul, Complex.smul_re,
      smul_eq_mul]
    ring
  have hA :
      (∑ l : Fin L, ∑ m : Fin M, lam l m *
        Complex.re (Matrix.trace ((∑ t ∈ Finset.Iic m, (I t : ℂ) • Wtilde t) *
          bsSelectMat l))) =
        ∑ m : Fin M, (I m : ℝ) *
          Complex.re (Matrix.trace
            (Matrix.diagonal (fun l ↦ ((∑ t ∈ Finset.Ici m, lam l t : ℝ) : ℂ)) *
              Wtilde m)) := by
    have h1 : ∀ l : Fin L,
        (∑ m : Fin M, lam l m *
          Complex.re (Matrix.trace ((∑ t ∈ Finset.Iic m, (I t : ℂ) • Wtilde t) *
            bsSelectMat l))) =
        ∑ t : Fin M, (I t : ℝ) *
          Complex.re (Matrix.trace
            (((∑ m ∈ Finset.Ici t, lam l m : ℝ) : ℂ) • bsSelectMat l * Wtilde t)) := by
      intro l
      have hinner : ∀ m : Fin M,
          lam l m *
            Complex.re (Matrix.trace ((∑ t ∈ Finset.Iic m, (I t : ℂ) • Wtilde t) *
              bsSelectMat l)) =
          ∑ t : Fin M, if t ≤ m then
            lam l m * ((I t : ℝ) * Complex.re (Matrix.trace (bsSelectMat l * Wtilde t)))
          else 0 := by
        intro m
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum,
          ← Finset.sum_filter]
        have hfilt1 : Finset.univ.filter (fun t : Fin M ↦ t ≤ m) = Finset.Iic m := by
          ext t; simp
        rw [hfilt1]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_natCast,
          ← Complex.real_smul, Complex.smul_re, smul_eq_mul, Matrix.trace_mul_comm]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_filter]
      have hfilt2 : Finset.univ.filter (fun m : Fin M ↦ t ≤ m) = Finset.Ici t := by
        ext m; simp
      rw [hfilt2, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Complex.real_smul,
        Complex.smul_re, smul_eq_mul, ← Finset.sum_mul]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [diagonal_eq_sum_smul_bsSelectMat, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum,
      Finset.mul_sum]
  rw [intervalLagrangian_def]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hG, hA]
  simp only [dualSubproblemObj_def, dualWeightMat_def, Matrix.sub_mul, Matrix.trace_sub,
    Complex.sub_re, mul_sub, Finset.sum_sub_distrib]
  ring

end DualDecomposition

section WhiteningAndOptimality

variable {L M : ℕ}

/-- Inverse square root `B^{-1/2} = (CFC.sqrt B)⁻¹` of a complex matrix `B`. -/
@[expose] noncomputable def invSqrtMat (B : Matrix (Fin L) (Fin L) ℂ) :
    Matrix (Fin L) (Fin L) ℂ :=
  (CFC.sqrt B)⁻¹

lemma invSqrtMat_def (B : Matrix (Fin L) (Fin L) ℂ) :
    invSqrtMat B = (CFC.sqrt B)⁻¹ := rfl

/-- `CFC.sqrt B` is Hermitian when `B` is positive definite. -/
theorem isHermitian_cfcSqrt {B : Matrix (Fin L) (Fin L) ℂ} (hB : B.PosDef) :
    (CFC.sqrt B).IsHermitian := by
  have _ := hB
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian

/-- `CFC.sqrt B * CFC.sqrt B = B` when `B` is positive definite. -/
theorem cfcSqrt_mul_self {B : Matrix (Fin L) (Fin L) ℂ} (hB : B.PosDef) :
    CFC.sqrt B * CFC.sqrt B = B :=
  CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg

/-- `CFC.sqrt B` is a unit when `B` is positive definite. -/
theorem isUnit_cfcSqrt {B : Matrix (Fin L) (Fin L) ℂ} (hB : B.PosDef) :
    IsUnit (CFC.sqrt B) :=
  hB.isStrictlyPositive.isUnit_cfcSqrt B

/-- `invSqrtMat B` is Hermitian when `B` is positive definite. -/
theorem isHermitian_invSqrtMat {B : Matrix (Fin L) (Fin L) ℂ} (hB : B.PosDef) :
    (invSqrtMat B).IsHermitian := by
  rw [Matrix.IsHermitian, invSqrtMat_def, Matrix.conjTranspose_nonsing_inv,
    (isHermitian_cfcSqrt hB).eq]

/-- `invSqrtMat B * CFC.sqrt B = 1` when `B` is positive definite. -/
theorem invSqrtMat_mul_cfcSqrt {B : Matrix (Fin L) (Fin L) ℂ} (hB : B.PosDef) :
    invSqrtMat B * CFC.sqrt B = 1 := by
  obtain ⟨u, hu⟩ := isUnit_cfcSqrt hB
  rw [invSqrtMat_def, ← hu, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
  exact Units.inv_mul u

/-- `CFC.sqrt B * invSqrtMat B = 1` when `B` is positive definite. -/
theorem cfcSqrt_mul_invSqrtMat {B : Matrix (Fin L) (Fin L) ℂ} (hB : B.PosDef) :
    CFC.sqrt B * invSqrtMat B = 1 := by
  obtain ⟨u, hu⟩ := isUnit_cfcSqrt hB
  rw [invSqrtMat_def, ← hu, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
  exact Units.mul_inv u

/-- `invSqrtMat B * invSqrtMat B = B⁻¹` when `B` is positive definite. -/
theorem invSqrtMat_mul_self {B : Matrix (Fin L) (Fin L) ℂ} (hB : B.PosDef) :
    invSqrtMat B * invSqrtMat B = B⁻¹ := by
  simpa only [invSqrtMat_def, sub_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one] using
    (hB.inv_sub_eq_conjugate 0).symm

/-- Whitened equivalent channel vector `B^{-1/2} h`. -/
@[expose] noncomputable def equivChannelVec (h : Fin L → ℂ) (B : Matrix (Fin L) (Fin L) ℂ) :
    Fin L → ℂ :=
  invSqrtMat B *ᵥ h

lemma equivChannelVec_def (h : Fin L → ℂ) (B : Matrix (Fin L) (Fin L) ℂ) :
    equivChannelVec h B = invSqrtMat B *ᵥ h := rfl

/-- Squared Euclidean norm `h̃_m = ‖hᴴ B_m^{-1/2}‖ ^ 2` of the whitened channel vector. -/
@[expose] noncomputable def equivChannelNormSq (h : Fin L → ℂ) (B : Matrix (Fin L) (Fin L) ℂ) :
    ℝ :=
  ∑ l : Fin L, ‖equivChannelVec h B l‖ ^ 2

lemma equivChannelNormSq_def (h : Fin L → ℂ) (B : Matrix (Fin L) (Fin L) ℂ) :
    equivChannelNormSq h B = ∑ l : Fin L, ‖equivChannelVec h B l‖ ^ 2 := rfl

/-- Unit direction vector `v_m = (B_m^{-1/2} h) / ‖B_m^{-1/2} h‖` of the whitened channel. -/
@[expose] noncomputable def equivChannelDir (h : Fin L → ℂ) (B : Matrix (Fin L) (Fin L) ℂ) :
    Fin L → ℂ :=
  (Real.sqrt (equivChannelNormSq h B) : ℂ)⁻¹ • equivChannelVec h B

lemma equivChannelDir_def (h : Fin L → ℂ) (B : Matrix (Fin L) (Fin L) ℂ) :
    equivChannelDir h B =
      (Real.sqrt (equivChannelNormSq h B) : ℂ)⁻¹ • equivChannelVec h B := rfl

/-- Optimal rank-at-most-one interval covariance matrix
`W̃_m^* = max(0, 1 - σ ^ 2 / h̃_m) B_m^{-1/2} v_m v_mᴴ B_m^{-1/2}` (Theorem 1). -/
@[expose] noncomputable def optIntervalCov (h : Fin L → ℂ) (σ : ℝ)
    (B : Matrix (Fin L) (Fin L) ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  (max 0 (1 - σ ^ 2 / equivChannelNormSq h B)) •
    (invSqrtMat B * txCov (equivChannelDir h B) * invSqrtMat B)

lemma optIntervalCov_def (h : Fin L → ℂ) (σ : ℝ) (B : Matrix (Fin L) (Fin L) ℂ) :
    optIntervalCov h σ B =
      (max 0 (1 - σ ^ 2 / equivChannelNormSq h B)) •
        (invSqrtMat B * txCov (equivChannelDir h B) * invSqrtMat B) := rfl

/-- Optimal interval beamforming vector
`w̃_m^* = √(max(0, 1 - σ ^ 2 / h̃_m)) B_m^{-1/2} v_m` (Eq. (17)). -/
@[expose] noncomputable def optIntervalBeamformer (h : Fin L → ℂ) (σ : ℝ)
    (B : Matrix (Fin L) (Fin L) ℂ) : Fin L → ℂ :=
  (Real.sqrt (max 0 (1 - σ ^ 2 / equivChannelNormSq h B)) : ℂ) •
    (invSqrtMat B *ᵥ equivChannelDir h B)

lemma optIntervalBeamformer_def (h : Fin L → ℂ) (σ : ℝ) (B : Matrix (Fin L) (Fin L) ℂ) :
    optIntervalBeamformer h σ B =
      (Real.sqrt (max 0 (1 - σ ^ 2 / equivChannelNormSq h B)) : ℂ) •
        (invSqrtMat B *ᵥ equivChannelDir h B) := rfl

private lemma txCov_smul_real (r : ℝ) (u : Fin L → ℂ) :
    txCov ((r : ℂ) • u) = (r ^ 2) • txCov u := by
  ext i j
  simp only [txCov_apply, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_pow]
  ring

private lemma txCov_mulVec_of_isHermitian {A : Matrix (Fin L) (Fin L) ℂ} (hA : A.IsHermitian)
    (u : Fin L → ℂ) :
    txCov (A *ᵥ u) = A * txCov u * A := by
  ext i j
  have hAj : ∀ k : Fin L, star (A j k) = A k j := fun k ↦ by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA k) j
  simp only [txCov_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', hAj,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- `optIntervalCov h σ B` equals the rank-one covariance `txCov (optIntervalBeamformer h σ B)`. -/
theorem optIntervalCov_eq_txCov_optIntervalBeamformer {h : Fin L → ℂ} {σ : ℝ}
    {B : Matrix (Fin L) (Fin L) ℂ} (hB : B.PosDef) :
    optIntervalCov h σ B = txCov (optIntervalBeamformer h σ B) := by
  have hnonneg : 0 ≤ max 0 (1 - σ ^ 2 / equivChannelNormSq h B) := le_max_left 0 _
  rw [optIntervalCov_def, optIntervalBeamformer_def, txCov_smul_real, Real.sq_sqrt hnonneg,
    txCov_mulVec_of_isHermitian (isHermitian_invSqrtMat hB)]

/-- `optIntervalCov h σ B` has matrix rank at most `1`. -/
theorem rank_optIntervalCov_le_one (h : Fin L → ℂ) (σ : ℝ) (B : Matrix (Fin L) (Fin L) ℂ) :
    (optIntervalCov h σ B).rank ≤ 1 := by
  have hsmul :
      optIntervalCov h σ B =
        Matrix.diagonal (fun _ : Fin L ↦ ((max 0 (1 - σ ^ 2 / equivChannelNormSq h B) : ℝ) : ℂ)) *
          (invSqrtMat B * txCov (equivChannelDir h B) * invSqrtMat B) := by
    rw [optIntervalCov_def]
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul]
  rw [hsmul]
  calc
    (Matrix.diagonal (fun _ : Fin L ↦ ((max 0 (1 - σ ^ 2 / equivChannelNormSq h B) : ℝ) : ℂ)) *
        (invSqrtMat B * txCov (equivChannelDir h B) * invSqrtMat B)).rank
      ≤ (invSqrtMat B * txCov (equivChannelDir h B) * invSqrtMat B).rank :=
      Matrix.rank_mul_le_right _ _
    _ ≤ (invSqrtMat B * txCov (equivChannelDir h B)).rank :=
      Matrix.rank_mul_le_left _ _
    _ ≤ (txCov (equivChannelDir h B)).rank :=
      Matrix.rank_mul_le_right _ _
    _ ≤ 1 := rank_txCov_le_one _

/-- `optIntervalCov h σ B` is positive semidefinite when `B` is positive definite. -/
theorem optIntervalCov_posSemidef {h : Fin L → ℂ} {σ : ℝ}
    {B : Matrix (Fin L) (Fin L) ℂ} (hB : B.PosDef) :
    (optIntervalCov h σ B).PosSemidef := by
  rw [optIntervalCov_eq_txCov_optIntervalBeamformer hB]
  exact posSemidef_txCov _

private lemma dotProduct_star_self_eq_ofReal_sum_norm_sq (u : Fin L → ℂ) :
    star u ⬝ᵥ u = ((∑ l : Fin L, ‖u l‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.ofReal_re,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.ofReal_im, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    exact Finset.sum_eq_zero fun l _ ↦ by ring

private lemma re_trace_conjTranspose_mul_self (X : Matrix (Fin L) (Fin L) ℂ) :
    Complex.re (Matrix.trace (Xᴴ * X)) = ∑ i : Fin L, ∑ j : Fin L, ‖X j i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma posSemidef_re_trace_nonneg {M : Matrix (Fin L) (Fin L) ℂ} (hM : M.PosSemidef) :
    0 ≤ Complex.re (Matrix.trace M) := by
  have hS : (CFC.sqrt M).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hfac : (CFC.sqrt M)ᴴ * CFC.sqrt M = M := by
    rw [hS.eq, CFC.sqrt_mul_sqrt_self M hM.nonneg]
  rw [← hfac, re_trace_conjTranspose_mul_self]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

private lemma posSemidef_re_trace_eq_zero_iff {M : Matrix (Fin L) (Fin L) ℂ} (hM : M.PosSemidef) :
    Complex.re (Matrix.trace M) = 0 ↔ M = 0 := by
  constructor
  · intro htr
    have hS : (CFC.sqrt M).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
    have hfac : (CFC.sqrt M)ᴴ * CFC.sqrt M = M := by
      rw [hS.eq, CFC.sqrt_mul_sqrt_self M hM.nonneg]
    rw [← hfac, re_trace_conjTranspose_mul_self] at htr
    have hS0 : CFC.sqrt M = 0 := by
      ext j i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ sq_nonneg ‖CFC.sqrt M j' i'‖)).mp htr i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦
        sq_nonneg ‖CFC.sqrt M j' i‖)).mp hi j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
    rw [← hfac, hS0, Matrix.mul_zero]
  · rintro rfl
    simp

private lemma channelQuadForm_unit_le_re_trace {What : Matrix (Fin L) (Fin L) ℂ}
    (hWhat : What.PosSemidef) {v : Fin L → ℂ} (hv : ∑ l : Fin L, ‖v l‖ ^ 2 = 1) :
    channelQuadForm v What ≤ Complex.re (Matrix.trace What) ∧
      (channelQuadForm v What = Complex.re (Matrix.trace What) ↔
        What = Complex.re (Matrix.trace What) • txCov v) := by
  have hvdot : star v ⬝ᵥ v = 1 := by
    rw [dotProduct_star_self_eq_ofReal_sum_norm_sq, hv, Complex.ofReal_one]
  set P : Matrix (Fin L) (Fin L) ℂ := txCov v
  set Q : Matrix (Fin L) (Fin L) ℂ := 1 - P
  have hP_herm : P.IsHermitian := isHermitian_txCov v
  have hP_idem : P * P = P := by
    ext i j
    simp only [P, txCov_apply, Matrix.mul_apply]
    calc
      ∑ k : Fin L, v i * star (v k) * (v k * star (v j))
        = ∑ k : Fin L, v i * ((star (v k) * v k) * star (v j)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = v i * ((∑ k : Fin L, star (v k) * v k) * star (v j)) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = v i * ((star v ⬝ᵥ v) * star (v j)) := rfl
      _ = v i * star (v j) := by rw [hvdot, one_mul]
  have hQ_herm : Q.IsHermitian := Matrix.IsHermitian.sub Matrix.isHermitian_one hP_herm
  have hQ_idem : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_idem]
    abel
  set S : Matrix (Fin L) (Fin L) ℂ := CFC.sqrt What
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg What)).isHermitian
  have hS_sq : S * S = What := CFC.sqrt_mul_sqrt_self What hWhat.nonneg
  set X : Matrix (Fin L) (Fin L) ℂ := Q * S
  have hX_trace :
      Complex.re (Matrix.trace (Xᴴ * X)) =
        Complex.re (Matrix.trace What) - channelQuadForm v What := by
    have h1 : Xᴴ * X = S * Q * S := by
      calc
        Xᴴ * X = Sᴴ * Qᴴ * (Q * S) := by simp only [X, Matrix.conjTranspose_mul]
        _ = S * (Q * Q) * S := by rw [hS_herm.eq, hQ_herm.eq]; simp only [Matrix.mul_assoc]
        _ = S * Q * S := by rw [hQ_idem]
    have h2 : Matrix.trace (Xᴴ * X) = Matrix.trace (What * Q) := by
      rw [h1, Matrix.trace_mul_cycle, hS_sq, Matrix.trace_mul_comm]
    have h3 : Matrix.trace (What * Q) = Matrix.trace What - Matrix.trace (What * P) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
    have h4 : Complex.re (Matrix.trace (What * P)) = channelQuadForm v What := by
      change Complex.re (Matrix.trace (What * erChannelMat v)) = channelQuadForm v What
      exact re_trace_mul_erChannelMat v What
    rw [h2, h3, Complex.sub_re, h4]
  refine ⟨?_, ?_⟩
  · have hnonneg : 0 ≤ Complex.re (Matrix.trace (Xᴴ * X)) := by
      rw [re_trace_conjTranspose_mul_self]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    linarith
  · constructor
    · intro heq
      have hX0 : X = 0 := by
        have hsum0 : ∑ i : Fin L, ∑ j : Fin L, ‖X j i‖ ^ 2 = 0 := by
          rw [← re_trace_conjTranspose_mul_self, hX_trace, heq, sub_self]
        ext j i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ sq_nonneg ‖X j' i'‖)).mp hsum0 i (Finset.mem_univ i)
        have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦
          sq_nonneg ‖X j' i‖)).mp hi j (Finset.mem_univ j)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
      have hQW : Q * What = 0 := by
        rw [← hS_sq, ← Matrix.mul_assoc]
        change X * S = 0
        rw [hX0, Matrix.zero_mul]
      have hPW : P * What = What := by
        have hsub0 : What - P * What = 0 := by
          simpa only [Q, Matrix.sub_mul, Matrix.one_mul] using hQW
        exact (sub_eq_zero.mp hsub0).symm
      have hWP : What * P = What := by
        calc
          What * P = Whatᴴ * Pᴴ := by rw [hWhat.isHermitian.eq, hP_herm.eq]
          _ = (P * What)ᴴ := (Matrix.conjTranspose_mul P What).symm
          _ = Whatᴴ := by rw [hPW]
          _ = What := hWhat.isHermitian.eq
      have hquadC : star v ⬝ᵥ (What *ᵥ v) = (channelQuadForm v What : ℂ) := by
        have hself : star (star v ⬝ᵥ (What *ᵥ v)) = star v ⬝ᵥ (What *ᵥ v) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hWij : star (What j i) = What i j := by
            simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hWhat.isHermitian i) j
          rw [hWij]
          ring
        apply Complex.ext
        · rfl
        · have him : -Complex.im (star v ⬝ᵥ (What *ᵥ v)) = Complex.im (star v ⬝ᵥ (What *ᵥ v)) :=
            congr_arg Complex.im hself
          simp only [Complex.ofReal_im]
          linarith
      have hPWP : What = P * What * P := by rw [hPW, hWP]
      nth_rw 1 [hPWP]
      rw [← heq]
      ext i j
      simp only [P, txCov_apply, Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul]
      rw [← hquadC]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    · intro hW
      conv_lhs => rw [hW]
      rw [channelQuadForm_smul, channelQuadForm_txCov, hvdot, norm_one, one_pow, mul_one]

private lemma scalar_log_bound {hNorm σ t : ℝ} (hh : 0 < hNorm) (hσ : 0 < σ) (ht : 0 ≤ t) :
    let tStar := max 0 (1 - σ ^ 2 / hNorm)
    Real.log (1 + hNorm * t / σ ^ 2) - t ≤ Real.log (1 + hNorm * tStar / σ ^ 2) - tStar ∧
      (Real.log (1 + hNorm * t / σ ^ 2) - t = Real.log (1 + hNorm * tStar / σ ^ 2) - tStar ↔
        t = tStar) := by
  intro tStar
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  set r : ℝ := hNorm / σ ^ 2
  have hr : 0 < r := div_pos hh hσ2
  set c : ℝ := max 1 r
  have hc1 : 1 ≤ c := le_max_left 1 r
  have hcr : r ≤ c := le_max_right 1 r
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have htStar_eq : tStar = 1 - 1 / c := by
    dsimp only [tStar, c, r]
    by_cases hle : hNorm / σ ^ 2 ≤ 1
    · have hle2 : 1 - σ ^ 2 / hNorm ≤ 0 := by
        rw [sub_nonpos, one_le_div hh]
        exact (div_le_one hσ2).mp hle
      rw [max_eq_left hle2, max_eq_left hle, div_one, sub_self]
    · push Not at hle
      have hgt2 : 0 ≤ 1 - σ ^ 2 / hNorm := by
        rw [sub_nonneg, div_le_one hh]
        exact le_of_lt ((one_lt_div hσ2).mp hle)
      rw [max_eq_right hgt2, max_eq_right (le_of_lt hle), one_div, inv_div]
  have hopt_val : 1 + hNorm * tStar / σ ^ 2 = c := by
    rw [htStar_eq]
    by_cases hr1 : r ≤ 1
    · have hc_eq : c = 1 := max_eq_left hr1
      rw [hc_eq]
      norm_num
    · push Not at hr1
      have hc_eq : c = r := max_eq_right (le_of_lt hr1)
      have hr_mul : r * σ ^ 2 = hNorm := div_mul_cancel₀ _ (ne_of_gt hσ2)
      rw [hc_eq]
      field_simp [ne_of_gt hr, ne_of_gt hσ2]
      nlinarith
  have hpos_t : 0 < 1 + hNorm * t / σ ^ 2 := by
    have : 0 ≤ hNorm * t / σ ^ 2 := div_nonneg (mul_nonneg (le_of_lt hh) ht) (le_of_lt hσ2)
    linarith
  set y : ℝ := (1 + hNorm * t / σ ^ 2) / c
  have hy : 0 < y := div_pos hpos_t hc
  have hlog_split :
      Real.log (1 + hNorm * t / σ ^ 2) - Real.log (1 + hNorm * tStar / σ ^ 2) = Real.log y := by
    rw [hopt_val, ← Real.log_div (ne_of_gt hpos_t) (ne_of_gt hc)]
  have hlin_bound : y - 1 ≤ t - tStar := by
    have hy_rew : y - 1 = 1 / c + (r / c) * t - 1 := by dsimp only [y, r]; ring
    have hrt : (r / c) * t ≤ t := by nlinarith [(div_le_one hc).mpr hcr]
    rw [hy_rew, htStar_eq]
    linarith
  have hlog_y : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have hlog_eq : Real.log y = y - 1 := by linarith
  have hy1 : y = 1 := by
    by_contra hne
    exact ne_of_lt (Real.log_lt_sub_one_of_pos hy hne) hlog_eq
  have h1rt : 1 + r * t = c := by
    have h1 : 1 + hNorm * t / σ ^ 2 = c := (div_eq_one_iff_eq (ne_of_gt hc)).mp hy1
    have h2 : 1 + hNorm * t / σ ^ 2 = 1 + r * t := by dsimp only [r]; ring
    linarith
  by_cases hr1 : r ≤ 1
  · have hc_eq : c = 1 := max_eq_left hr1
    have ht0 : t = 0 := (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hr)
    rw [ht0, htStar_eq, hc_eq]
    norm_num
  · push Not at hr1
    have hc_eq : c = r := max_eq_right (le_of_lt hr1)
    rw [htStar_eq, hc_eq]
    field_simp [ne_of_gt hr] at h1rt ⊢
    linarith

private lemma equivChannelNormSq_nonneg (h : Fin L → ℂ) (B : Matrix (Fin L) (Fin L) ℂ) :
    0 ≤ equivChannelNormSq h B :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma equivChannelDir_normSq_of_pos {h : Fin L → ℂ} {B : Matrix (Fin L) (Fin L) ℂ}
    (hh : 0 < equivChannelNormSq h B) :
    ∑ l : Fin L, ‖equivChannelDir h B l‖ ^ 2 = 1 := by
  have hsqrt : 0 < Real.sqrt (equivChannelNormSq h B) := Real.sqrt_pos.mpr hh
  simp only [equivChannelDir_def, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (le_of_lt hsqrt), mul_pow, inv_pow,
    Real.sq_sqrt (le_of_lt hh), ← Finset.mul_sum]
  change (equivChannelNormSq h B)⁻¹ * equivChannelNormSq h B = 1
  exact inv_mul_cancel₀ (ne_of_gt hh)

private lemma equivChannelNormSq_eq_zero_props {h : Fin L → ℂ} {B : Matrix (Fin L) (Fin L) ℂ}
    (hh0 : equivChannelNormSq h B = 0) :
    equivChannelVec h B = 0 ∧ equivChannelDir h B = 0 ∧
      ∀ σ : ℝ, optIntervalCov h σ B = 0 := by
  have hvec0 : equivChannelVec h B = 0 := by
    ext l
    have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun l' _ ↦
      sq_nonneg ‖equivChannelVec h B l'‖)).mp hh0 l (Finset.mem_univ l)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hl)
  have hdir0 : equivChannelDir h B = 0 := by
    rw [equivChannelDir_def, hvec0, smul_zero]
  refine ⟨hvec0, hdir0, fun σ ↦ ?_⟩
  rw [optIntervalCov_def, hdir0]
  ext i j
  simp [txCov_def]

private lemma channelQuadForm_eq_whitened {h : Fin L → ℂ} {B W : Matrix (Fin L) (Fin L) ℂ}
    (hB : B.PosDef) :
    channelQuadForm h W =
      channelQuadForm (equivChannelVec h B) (CFC.sqrt B * W * CFC.sqrt B) := by
  have hherm : (invSqrtMat B).IsHermitian := isHermitian_invSqrtMat hB
  have hmat : invSqrtMat B * (CFC.sqrt B * W * CFC.sqrt B) * invSqrtMat B = W := by
    calc
      invSqrtMat B * (CFC.sqrt B * W * CFC.sqrt B) * invSqrtMat B
        = (invSqrtMat B * CFC.sqrt B) * W * (CFC.sqrt B * invSqrtMat B) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * W * 1 := by rw [invSqrtMat_mul_cfcSqrt hB, cfcSqrt_mul_invSqrtMat hB]
      _ = W := by rw [Matrix.one_mul, Matrix.mul_one]
  have hdot :
      star (equivChannelVec h B) ⬝ᵥ ((CFC.sqrt B * W * CFC.sqrt B) *ᵥ equivChannelVec h B) =
        star h ⬝ᵥ (W *ᵥ h) := by
    calc
      star (invSqrtMat B *ᵥ h) ⬝ᵥ ((CFC.sqrt B * W * CFC.sqrt B) *ᵥ (invSqrtMat B *ᵥ h))
        = (star h ᵥ* (invSqrtMat B)ᴴ) ⬝ᵥ ((CFC.sqrt B * W * CFC.sqrt B * invSqrtMat B) *ᵥ h) := by
          rw [Matrix.star_mulVec, Matrix.mulVec_mulVec]
      _ = (star h ᵥ* invSqrtMat B) ⬝ᵥ ((CFC.sqrt B * W * CFC.sqrt B * invSqrtMat B) *ᵥ h) := by
          rw [hherm.eq]
      _ = star h ⬝ᵥ (invSqrtMat B *ᵥ ((CFC.sqrt B * W * CFC.sqrt B * invSqrtMat B) *ᵥ h)) :=
          (Matrix.dotProduct_mulVec (star h) (invSqrtMat B) _).symm
      _ = star h ⬝ᵥ ((invSqrtMat B * (CFC.sqrt B * W * CFC.sqrt B * invSqrtMat B)) *ᵥ h) := by
          rw [Matrix.mulVec_mulVec]
      _ = star h ⬝ᵥ ((invSqrtMat B * (CFC.sqrt B * W * CFC.sqrt B) * invSqrtMat B) *ᵥ h) := by
          simp only [Matrix.mul_assoc]
      _ = star h ⬝ᵥ (W *ᵥ h) := by rw [hmat]
  simp only [channelQuadForm_def, equivChannelVec_def] at hdot ⊢
  rw [hdot]

private lemma re_trace_mul_eq_whitened {B W : Matrix (Fin L) (Fin L) ℂ} (hB : B.PosDef) :
    Complex.re (Matrix.trace (B * W)) =
      Complex.re (Matrix.trace (CFC.sqrt B * W * CFC.sqrt B)) := by
  have hsq : CFC.sqrt B * CFC.sqrt B = B := cfcSqrt_mul_self hB
  conv_lhs => rw [← hsq]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]

private lemma whitened_optIntervalCov {h : Fin L → ℂ} {σ : ℝ}
    {B : Matrix (Fin L) (Fin L) ℂ} (hB : B.PosDef) :
    CFC.sqrt B * optIntervalCov h σ B * CFC.sqrt B =
      (max 0 (1 - σ ^ 2 / equivChannelNormSq h B)) • txCov (equivChannelDir h B) := by
  rw [optIntervalCov_def, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc
    CFC.sqrt B * (invSqrtMat B * txCov (equivChannelDir h B) * invSqrtMat B) * CFC.sqrt B
      = (CFC.sqrt B * invSqrtMat B) * txCov (equivChannelDir h B) *
          (invSqrtMat B * CFC.sqrt B) := by
        simp only [Matrix.mul_assoc]
    _ = 1 * txCov (equivChannelDir h B) * 1 := by
        rw [cfcSqrt_mul_invSqrtMat hB, invSqrtMat_mul_cfcSqrt hB]
    _ = txCov (equivChannelDir h B) := by rw [Matrix.one_mul, Matrix.mul_one]

private lemma channelQuadForm_eq_normSq_mul_dir {h : Fin L → ℂ} {B : Matrix (Fin L) (Fin L) ℂ}
    (hh : 0 < equivChannelNormSq h B) (What : Matrix (Fin L) (Fin L) ℂ) :
    channelQuadForm (equivChannelVec h B) What =
      equivChannelNormSq h B * channelQuadForm (equivChannelDir h B) What := by
  have hvec_eq :
      equivChannelVec h B =
        (Real.sqrt (equivChannelNormSq h B) : ℂ) • equivChannelDir h B := by
    rw [equivChannelDir_def, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hh)), Complex.ofReal_one, one_smul]
  rw [hvec_eq, channelQuadForm_def, Matrix.mulVec_smul, star_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, channelQuadForm_def]
  have hsq : Real.sqrt (equivChannelNormSq h B) * Real.sqrt (equivChannelNormSq h B) =
      equivChannelNormSq h B := Real.mul_self_sqrt (le_of_lt hh)
  calc
    Real.sqrt (equivChannelNormSq h B) * (Real.sqrt (equivChannelNormSq h B) *
        Complex.re (star (equivChannelDir h B) ⬝ᵥ (What *ᵥ equivChannelDir h B)) -
        0 * Complex.im _) - 0 * _
      = (Real.sqrt (equivChannelNormSq h B) * Real.sqrt (equivChannelNormSq h B)) *
          Complex.re (star (equivChannelDir h B) ⬝ᵥ (What *ᵥ equivChannelDir h B)) := by ring
    _ = equivChannelNormSq h B *
          Complex.re (star (equivChannelDir h B) ⬝ᵥ (What *ᵥ equivChannelDir h B)) := by rw [hsq]

private lemma dualSubproblemObj_optIntervalCov_eq {h : Fin L → ℂ} {σ : ℝ}
    {B : Matrix (Fin L) (Fin L) ℂ} (hB : B.PosDef) (hh : 0 < equivChannelNormSq h B) :
    dualSubproblemObj h σ B (optIntervalCov h σ B) =
      Real.log (1 + equivChannelNormSq h B *
        max 0 (1 - σ ^ 2 / equivChannelNormSq h B) / σ ^ 2) -
      max 0 (1 - σ ^ 2 / equivChannelNormSq h B) := by
  have hdir_unit := equivChannelDir_normSq_of_pos hh
  have hdot1 : star (equivChannelDir h B) ⬝ᵥ equivChannelDir h B = 1 := by
    rw [dotProduct_star_self_eq_ofReal_sum_norm_sq, hdir_unit, Complex.ofReal_one]
  have hquad_dir :
      channelQuadForm (equivChannelDir h B) (txCov (equivChannelDir h B)) = 1 := by
    rw [channelQuadForm_txCov, hdot1, norm_one, one_pow]
  have htr_tx : Complex.re (Matrix.trace (txCov (equivChannelDir h B))) = 1 := by
    have : Matrix.trace (txCov (equivChannelDir h B)) =
        star (equivChannelDir h B) ⬝ᵥ equivChannelDir h B := by
      simp only [Matrix.trace, Matrix.diag, txCov_apply, dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [this, hdot1, Complex.one_re]
  rw [dualSubproblemObj_def, slotRate_def, channelQuadForm_eq_whitened hB,
    re_trace_mul_eq_whitened hB, whitened_optIntervalCov hB,
    channelQuadForm_eq_normSq_mul_dir hh, channelQuadForm_smul, hquad_dir, mul_one,
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul, htr_tx, mul_one]

/-- `optIntervalCov h σ B` maximizes `dualSubproblemObj h σ B W` over all positive-semidefinite
matrices `W` (Eq. (16)). -/
theorem optIntervalCov_maximizes_dualSubproblem {h : Fin L → ℂ} {σ : ℝ}
    {B W : Matrix (Fin L) (Fin L) ℂ} (hσ : 0 < σ) (hB : B.PosDef) (hW : W.PosSemidef) :
    dualSubproblemObj h σ B W ≤ dualSubproblemObj h σ B (optIntervalCov h σ B) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  set What : Matrix (Fin L) (Fin L) ℂ := CFC.sqrt B * W * CFC.sqrt B
  have hWhat : What.PosSemidef := by
    simpa only [What, (isHermitian_cfcSqrt hB).eq] using hW.conjTranspose_mul_mul_same (CFC.sqrt B)
  have ht_nonneg : 0 ≤ Complex.re (Matrix.trace What) := posSemidef_re_trace_nonneg hWhat
  set hNorm : ℝ := equivChannelNormSq h B
  by_cases hh0 : hNorm = 0
  · obtain ⟨hvec0, _, hopt0⟩ := equivChannelNormSq_eq_zero_props hh0
    have hq0 : channelQuadForm h W = 0 := by
      rw [channelQuadForm_eq_whitened hB, hvec0, channelQuadForm_def, star_zero, zero_dotProduct,
        Complex.zero_re]
    rw [hopt0 σ, dualSubproblemObj_def, dualSubproblemObj_def, slotRate_def, slotRate_def, hq0,
      channelQuadForm_zero, re_trace_mul_eq_whitened hB]
    simp only [zero_div, add_zero, Real.log_one, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re, sub_self, zero_sub, Left.neg_nonpos_iff]
    exact ht_nonneg
  · have hh_pos : 0 < hNorm := lt_of_le_of_ne (equivChannelNormSq_nonneg h B) (Ne.symm hh0)
    have hdir_unit := equivChannelDir_normSq_of_pos hh_pos
    have hq_le : channelQuadForm h W ≤ hNorm * Complex.re (Matrix.trace What) := by
      rw [channelQuadForm_eq_whitened hB, channelQuadForm_eq_normSq_mul_dir hh_pos]
      exact mul_le_mul_of_nonneg_left
        (channelQuadForm_unit_le_re_trace hWhat hdir_unit).1 (le_of_lt hh_pos)
    have hlog_le :
        slotRate h σ W ≤ Real.log (1 + hNorm * Complex.re (Matrix.trace What) / σ ^ 2) := by
      rw [slotRate_def]
      refine Real.log_le_log ?_ ?_
      · linarith [div_nonneg (channelQuadForm_nonneg hW h) (le_of_lt hσ2)]
      · linarith [div_le_div_of_nonneg_right hq_le (le_of_lt hσ2)]
    rw [dualSubproblemObj_optIntervalCov_eq hB hh_pos, dualSubproblemObj_def,
      re_trace_mul_eq_whitened hB]
    have hsc := (scalar_log_bound hh_pos hσ ht_nonneg).1
    linarith

/-- Uniqueness of the maximizer `optIntervalCov h σ B` on `dualSubproblemObj h σ B` over all
positive-semidefinite matrices `W` (Theorem 1). -/
theorem optIntervalCov_unique_maximizer {h : Fin L → ℂ} {σ : ℝ}
    {B W : Matrix (Fin L) (Fin L) ℂ} (hσ : 0 < σ) (hB : B.PosDef) (hW : W.PosSemidef) :
    dualSubproblemObj h σ B W = dualSubproblemObj h σ B (optIntervalCov h σ B) ↔
      W = optIntervalCov h σ B := by
  refine ⟨fun heq ↦ ?_, fun hWopt ↦ by rw [hWopt]⟩
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  set What : Matrix (Fin L) (Fin L) ℂ := CFC.sqrt B * W * CFC.sqrt B
  have hWhat : What.PosSemidef := by
    simpa only [What, (isHermitian_cfcSqrt hB).eq] using hW.conjTranspose_mul_mul_same (CFC.sqrt B)
  have ht_nonneg : 0 ≤ Complex.re (Matrix.trace What) := posSemidef_re_trace_nonneg hWhat
  set hNorm : ℝ := equivChannelNormSq h B
  have hunconj : ∀ M : Matrix (Fin L) (Fin L) ℂ,
      invSqrtMat B * (CFC.sqrt B * M * CFC.sqrt B) * invSqrtMat B = M := by
    intro M
    calc
      invSqrtMat B * (CFC.sqrt B * M * CFC.sqrt B) * invSqrtMat B
        = (invSqrtMat B * CFC.sqrt B) * M * (CFC.sqrt B * invSqrtMat B) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * M * 1 := by rw [invSqrtMat_mul_cfcSqrt hB, cfcSqrt_mul_invSqrtMat hB]
      _ = M := by rw [Matrix.one_mul, Matrix.mul_one]
  by_cases hh0 : hNorm = 0
  · obtain ⟨hvec0, _, hopt0⟩ := equivChannelNormSq_eq_zero_props hh0
    have hq0 : channelQuadForm h W = 0 := by
      rw [channelQuadForm_eq_whitened hB, hvec0, channelQuadForm_def, star_zero, zero_dotProduct,
        Complex.zero_re]
    rw [hopt0 σ, dualSubproblemObj_def, dualSubproblemObj_def, slotRate_def, slotRate_def, hq0,
      channelQuadForm_zero, re_trace_mul_eq_whitened hB] at heq
    simp only [zero_div, add_zero, Real.log_one, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re, sub_self, zero_sub, neg_eq_zero] at heq
    have hWhat0 : What = 0 := (posSemidef_re_trace_eq_zero_iff hWhat).mp heq
    rw [← hunconj W, hopt0 σ]
    change invSqrtMat B * What * invSqrtMat B = 0
    rw [hWhat0, Matrix.mul_zero, Matrix.zero_mul]
  · have hh_pos : 0 < hNorm := lt_of_le_of_ne (equivChannelNormSq_nonneg h B) (Ne.symm hh0)
    have hdir_unit := equivChannelDir_normSq_of_pos hh_pos
    have hq_eq_mul :
        channelQuadForm h W = hNorm * channelQuadForm (equivChannelDir h B) What := by
      rw [channelQuadForm_eq_whitened hB, channelQuadForm_eq_normSq_mul_dir hh_pos]
    have hunit_bound := channelQuadForm_unit_le_re_trace hWhat hdir_unit
    have hq_le : channelQuadForm h W ≤ hNorm * Complex.re (Matrix.trace What) := by
      rw [hq_eq_mul]
      exact mul_le_mul_of_nonneg_left hunit_bound.1 (le_of_lt hh_pos)
    have hlog_le :
        slotRate h σ W ≤ Real.log (1 + hNorm * Complex.re (Matrix.trace What) / σ ^ 2) := by
      rw [slotRate_def]
      refine Real.log_le_log ?_ ?_
      · linarith [div_nonneg (channelQuadForm_nonneg hW h) (le_of_lt hσ2)]
      · linarith [div_le_div_of_nonneg_right hq_le (le_of_lt hσ2)]
    set tStar : ℝ := max 0 (1 - σ ^ 2 / hNorm)
    have hsc := scalar_log_bound hh_pos hσ ht_nonneg
    rw [dualSubproblemObj_optIntervalCov_eq hB hh_pos, dualSubproblemObj_def,
      re_trace_mul_eq_whitened hB] at heq
    have hlog_eq :
        slotRate h σ W = Real.log (1 + hNorm * Complex.re (Matrix.trace What) / σ ^ 2) := by
      linarith [hsc.1]
    have ht_eq : Complex.re (Matrix.trace What) = tStar := hsc.2.mp (by linarith)
    have harg_pos1 : 0 < 1 + channelQuadForm h W / σ ^ 2 := by
      linarith [div_nonneg (channelQuadForm_nonneg hW h) (le_of_lt hσ2)]
    have harg_pos2 : 0 < 1 + hNorm * Complex.re (Matrix.trace What) / σ ^ 2 := by
      linarith [div_nonneg (mul_nonneg (le_of_lt hh_pos) ht_nonneg) (le_of_lt hσ2)]
    have harg_eq :
        1 + channelQuadForm h W / σ ^ 2 =
          1 + hNorm * Complex.re (Matrix.trace What) / σ ^ 2 :=
      Real.log_injOn_pos harg_pos1 harg_pos2 hlog_eq
    have hq_eq : channelQuadForm h W = hNorm * Complex.re (Matrix.trace What) :=
      (div_left_inj₀ (ne_of_gt hσ2)).mp (by linarith)
    have hdir_eq :
        channelQuadForm (equivChannelDir h B) What = Complex.re (Matrix.trace What) :=
      mul_left_cancel₀ (ne_of_gt hh_pos) (by rwa [← hq_eq_mul])
    have hWhat_eq : What = tStar • txCov (equivChannelDir h B) := by
      rw [← ht_eq]
      exact hunit_bound.2.mp hdir_eq
    rw [← hunconj W, ← hunconj (optIntervalCov h σ B), whitened_optIntervalCov hB]
    change invSqrtMat B * What * invSqrtMat B =
      invSqrtMat B * (tStar • txCov (equivChannelDir h B)) * invSqrtMat B
    rw [hWhat_eq]

/-- Closed-form optimal interval data rate (Eq. (18)). -/
theorem optIntervalBeamformer_rate_eq {h : Fin L → ℂ} {σ : ℝ}
    {B : Matrix (Fin L) (Fin L) ℂ} (hσ : 0 < σ) (hB : B.PosDef) :
    slotRate h σ (optIntervalCov h σ B) =
      Real.log (1 + equivChannelNormSq h B *
        max 0 (1 - σ ^ 2 / equivChannelNormSq h B) / σ ^ 2) ∧
    slotRate h σ (optIntervalCov h σ B) =
      max 0 (2 * Real.log (Real.sqrt (equivChannelNormSq h B) / σ)) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  set hNorm : ℝ := equivChannelNormSq h B
  set tStar : ℝ := max 0 (1 - σ ^ 2 / hNorm)
  have hrate1 : slotRate h σ (optIntervalCov h σ B) = Real.log (1 + hNorm * tStar / σ ^ 2) := by
    by_cases hh0 : hNorm = 0
    · obtain ⟨_, _, hopt0⟩ := equivChannelNormSq_eq_zero_props hh0
      rw [hopt0 σ, slotRate_def, channelQuadForm_zero, hh0]
      simp
    · have hh_pos : 0 < hNorm := lt_of_le_of_ne (equivChannelNormSq_nonneg h B) (Ne.symm hh0)
      have hdir_unit := equivChannelDir_normSq_of_pos hh_pos
      have hdot1 : star (equivChannelDir h B) ⬝ᵥ equivChannelDir h B = 1 := by
        rw [dotProduct_star_self_eq_ofReal_sum_norm_sq, hdir_unit, Complex.ofReal_one]
      have hquad_dir :
          channelQuadForm (equivChannelDir h B) (txCov (equivChannelDir h B)) = 1 := by
        rw [channelQuadForm_txCov, hdot1, norm_one, one_pow]
      rw [slotRate_def, channelQuadForm_eq_whitened hB, whitened_optIntervalCov hB,
        channelQuadForm_eq_normSq_mul_dir hh_pos, channelQuadForm_smul, hquad_dir, mul_one]
  refine ⟨hrate1, ?_⟩
  rw [hrate1]
  by_cases hle : hNorm ≤ σ ^ 2
  · have hleft : Real.log (1 + hNorm * tStar / σ ^ 2) = 0 := by
      by_cases hh0 : hNorm = 0
      · simp [hh0]
      · have hh_pos : 0 < hNorm := lt_of_le_of_ne (equivChannelNormSq_nonneg h B) (Ne.symm hh0)
        have ht0 : tStar = 0 := by
          dsimp only [tStar]
          rw [max_eq_left]
          rw [sub_nonpos, one_le_div hh_pos]
          exact hle
        rw [ht0]
        simp
    have hright : max 0 (2 * Real.log (Real.sqrt hNorm / σ)) = 0 := by
      rw [max_eq_left]
      have hsq_le : Real.sqrt hNorm ≤ σ := by
        rw [← Real.sqrt_sq (le_of_lt hσ)]
        exact Real.sqrt_le_sqrt hle
      have hlog_nonpos : Real.log (Real.sqrt hNorm / σ) ≤ 0 :=
        Real.log_nonpos (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hσ)) ((div_le_one hσ).mpr hsq_le)
      linarith
    rw [hleft, hright]
  · push Not at hle
    have hh_pos : 0 < hNorm := lt_trans hσ2 hle
    have ht_eq : tStar = 1 - σ ^ 2 / hNorm :=
      max_eq_right (le_of_lt (by rw [sub_pos, div_lt_one hh_pos]; exact hle))
    have harg : 1 + hNorm * tStar / σ ^ 2 = (Real.sqrt hNorm / σ) ^ 2 := by
      rw [ht_eq, div_pow, Real.sq_sqrt (le_of_lt hh_pos)]
      field_simp [ne_of_gt hh_pos, ne_of_gt hσ2]
      ring
    have hsq_gt : σ < Real.sqrt hNorm := by
      rw [← Real.sqrt_sq (le_of_lt hσ)]
      exact Real.sqrt_lt_sqrt (sq_nonneg σ) hle
    have hlog_pos : 0 < 2 * Real.log (Real.sqrt hNorm / σ) := by
      have := Real.log_pos ((one_lt_div hσ).mpr hsq_gt)
      linarith
    rw [harg, Real.log_pow, Nat.cast_ofNat, max_eq_right (le_of_lt hlog_pos)]

/-- **Theorem 1 (Section III-B)**: Under positive noise variance `0 < σ`, positive interval
durations `0 < I m`, primal feasibility, dual feasibility (`lam ≥ 0`, `mu ≥ 0`, `B_m ≻ 0`), and
zero duality gap, every optimal interval covariance matrix `Wtilde m` of the semidefinite
relaxation equals `optIntervalCov h σ (dualWeightMat g lam mu m)`, has rank at most `1`, and
decomposes as `txCov (optIntervalBeamformer h σ (dualWeightMat g lam mu m))`. -/
theorem theorem_1_rank_one_optimal {η : ℝ} {h g : Fin L → ℂ} {σ q : ℝ}
    {I : Fin M → ℕ} {cumE : Fin L → Fin M → ℝ}
    {Wtilde : Fin M → Matrix (Fin L) (Fin L) ℂ}
    {lam : Fin L → Fin M → ℝ} {mu : ℝ}
    (hσ : 0 < σ)
    (hI : ∀ m : Fin M, 0 < I m)
    (hWpos : ∀ m : Fin M, (Wtilde m).PosSemidef)
    (hErf : q / η ≤
      Complex.re (Matrix.trace ((∑ m : Fin M, (I m : ℂ) • Wtilde m) * erChannelMat g)))
    (hEcausal : ∀ (l : Fin L) (m : Fin M),
      Complex.re (Matrix.trace ((∑ t ∈ Finset.Iic m, (I t : ℂ) • Wtilde t) *
        bsSelectMat l)) ≤ cumE l m)
    (hlam : ∀ (l : Fin L) (m : Fin M), 0 ≤ lam l m)
    (hmu : 0 ≤ mu)
    (hB : ∀ m : Fin M, (dualWeightMat g lam mu m).PosDef)
    (hgap : (∑ m : Fin M, (I m : ℝ) * slotRate h σ (Wtilde m)) =
      (∑ m : Fin M, (I m : ℝ) *
        dualSubproblemObj h σ (dualWeightMat g lam mu m)
          (optIntervalCov h σ (dualWeightMat g lam mu m))) +
      (∑ l : Fin L, ∑ m : Fin M, lam l m * cumE l m) - mu * q / η) :
    ∀ m : Fin M,
      Wtilde m = optIntervalCov h σ (dualWeightMat g lam mu m) ∧
      (Wtilde m).rank ≤ 1 ∧
      Wtilde m = txCov (optIntervalBeamformer h σ (dualWeightMat g lam mu m)) := by
  have hprimal_le_lag :
      (∑ m : Fin M, (I m : ℝ) * slotRate h σ (Wtilde m)) ≤
        intervalLagrangian η h g σ q I cumE Wtilde lam mu := by
    rw [intervalLagrangian_def]
    have hmu_term :
        0 ≤ mu * (Complex.re (Matrix.trace ((∑ m : Fin M, (I m : ℂ) • Wtilde m) *
          erChannelMat g)) - q / η) :=
      mul_nonneg hmu (sub_nonneg.mpr hErf)
    have hlam_term :
        ∑ l : Fin L, ∑ m : Fin M, lam l m *
          (Complex.re (Matrix.trace ((∑ t ∈ Finset.Iic m, (I t : ℂ) • Wtilde t) *
            bsSelectMat l)) - cumE l m) ≤ 0 :=
      Finset.sum_nonpos fun l _ ↦ Finset.sum_nonpos fun m _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hlam l m) (sub_nonpos.mpr (hEcausal l m))
    linarith
  have hterm_le : ∀ m : Fin M,
      (I m : ℝ) * dualSubproblemObj h σ (dualWeightMat g lam mu m) (Wtilde m) ≤
        (I m : ℝ) * dualSubproblemObj h σ (dualWeightMat g lam mu m)
          (optIntervalCov h σ (dualWeightMat g lam mu m)) := fun m ↦
    mul_le_mul_of_nonneg_left
      (optIntervalCov_maximizes_dualSubproblem hσ (hB m) (hWpos m)) (Nat.cast_nonneg _)
  have hlag_le_dual :
      intervalLagrangian η h g σ q I cumE Wtilde lam mu ≤
        (∑ m : Fin M, (I m : ℝ) *
          dualSubproblemObj h σ (dualWeightMat g lam mu m)
            (optIntervalCov h σ (dualWeightMat g lam mu m))) +
        (∑ l : Fin L, ∑ m : Fin M, lam l m * cumE l m) - mu * q / η := by
    rw [intervalLagrangian_eq_sum_dualSubproblem]
    linarith [Finset.sum_le_sum (s := Finset.univ) fun m _ ↦ hterm_le m]
  have hsum_eq :
      (∑ m : Fin M, (I m : ℝ) * dualSubproblemObj h σ (dualWeightMat g lam mu m) (Wtilde m)) =
        ∑ m : Fin M, (I m : ℝ) * dualSubproblemObj h σ (dualWeightMat g lam mu m)
          (optIntervalCov h σ (dualWeightMat g lam mu m)) := by
    have hfull :
        intervalLagrangian η h g σ q I cumE Wtilde lam mu =
          (∑ m : Fin M, (I m : ℝ) *
            dualSubproblemObj h σ (dualWeightMat g lam mu m)
              (optIntervalCov h σ (dualWeightMat g lam mu m))) +
          (∑ l : Fin L, ∑ m : Fin M, lam l m * cumE l m) - mu * q / η := by
      linarith
    rw [intervalLagrangian_eq_sum_dualSubproblem] at hfull
    linarith
  have hterm_eq : ∀ m ∈ Finset.univ,
      (I m : ℝ) * dualSubproblemObj h σ (dualWeightMat g lam mu m) (Wtilde m) =
        (I m : ℝ) * dualSubproblemObj h σ (dualWeightMat g lam mu m)
          (optIntervalCov h σ (dualWeightMat g lam mu m)) :=
    (Finset.sum_eq_sum_iff_of_le (fun m _ ↦ hterm_le m)).mp hsum_eq
  intro m
  have hIm_ne : (I m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hI m))
  have hobj_eq :
      dualSubproblemObj h σ (dualWeightMat g lam mu m) (Wtilde m) =
        dualSubproblemObj h σ (dualWeightMat g lam mu m)
          (optIntervalCov h σ (dualWeightMat g lam mu m)) :=
    mul_left_cancel₀ hIm_ne (hterm_eq m (Finset.mem_univ m))
  have hW_eq : Wtilde m = optIntervalCov h σ (dualWeightMat g lam mu m) :=
    (optIntervalCov_unique_maximizer hσ (hB m) (hWpos m)).mp hobj_eq
  refine ⟨hW_eq, ?_, ?_⟩
  · rw [hW_eq]
    exact rank_optIntervalCov_le_one _ _ _
  · rw [hW_eq]
    exact optIntervalCov_eq_txCov_optIntervalBeamformer (hB m)

end WhiteningAndOptimality

section OnlineAlgorithm

variable {L N : ℕ}

private noncomputable def onlineFactorAux (P_H : Fin L → ℝ) (E : Fin L → Fin N → ℝ) : ℕ → ℝ
  | n =>
    if hn : n < N then
      if hL : 0 < L then
        Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun l : Fin L ↦
          (E l ⟨n, hn⟩ +
            ∑ t ∈ (Finset.range n).attach,
              (if ht : t.1 < N then
                E l ⟨t.1, ht⟩ - onlineFactorAux P_H E t.1 * P_H l
              else 0)) / P_H l
      else 0
    else 0
termination_by n => n
decreasing_by
  exact Finset.mem_range.mp t.2

/-- Causal online power allocation factor `k_n = min_l (b_{l,n} / P_{H,l})` at slot `n`
(Section III-C, unnumbered). -/
noncomputable def onlinePowerFactor (P_H : Fin L → ℝ) (E : Fin L → Fin N → ℝ)
    (n : Fin N) : ℝ :=
  onlineFactorAux P_H E n.val

/-- Causal online transmit power allocation `p_{l,n} = k_n P_{H,l}` for BS `l` at slot `n`
(Section III-C, unnumbered). -/
@[expose] noncomputable def onlinePowerAlloc (P_H : Fin L → ℝ) (E : Fin L → Fin N → ℝ)
    (n : Fin N) (l : Fin L) : ℝ :=
  onlinePowerFactor P_H E n * P_H l

lemma onlinePowerAlloc_def (P_H : Fin L → ℝ) (E : Fin L → Fin N → ℝ)
    (n : Fin N) (l : Fin L) :
    onlinePowerAlloc P_H E n l = onlinePowerFactor P_H E n * P_H l := rfl

/-- Residual energy `b_{l,n} = E_{l,n} + ∑_{t < n} (E_{l,t} - p_{l,t})` available at BS `l`
at the beginning of slot `n` (Section III-C, unnumbered). -/
@[expose] noncomputable def onlineResidualEnergy (P_H : Fin L → ℝ) (E : Fin L → Fin N → ℝ)
    (l : Fin L) (n : Fin N) : ℝ :=
  E l n + ∑ t ∈ Finset.Iio n, (E l t - onlinePowerAlloc P_H E t l)

lemma onlineResidualEnergy_def (P_H : Fin L → ℝ) (E : Fin L → Fin N → ℝ)
    (l : Fin L) (n : Fin N) :
    onlineResidualEnergy P_H E l n =
      E l n + ∑ t ∈ Finset.Iio n, (E l t - onlinePowerAlloc P_H E t l) := rfl

/-- Maximum single-slot RF charged energy `f_E(p) = (∑_l |g_l| √p_l) ^ 2` achievable with
per-BS power allocation `p`. -/
@[expose] noncomputable def maxRfEnergyGivenPower (g : Fin L → ℂ) (p : Fin L → ℝ) : ℝ :=
  (∑ l : Fin L, ‖g l‖ * Real.sqrt (p l)) ^ 2

lemma maxRfEnergyGivenPower_def (g : Fin L → ℂ) (p : Fin L → ℝ) :
    maxRfEnergyGivenPower g p = (∑ l : Fin L, ‖g l‖ * Real.sqrt (p l)) ^ 2 := rfl

/-- Online per-slot RF charging target `q_n` (Section III-C, unnumbered):
`min((k_n / N) q, f_E(p_n))` for `n.val + 1 < N` and `q - ∑_{t < n} q_t` at the final slot
`n.val + 1 = N`. -/
@[expose] noncomputable def onlineRfTarget (g : Fin L → ℂ) (P_H : Fin L → ℝ)
    (E : Fin L → Fin N → ℝ) (q : ℝ) (n : Fin N) : ℝ :=
  if n.val + 1 < N then
    min (onlinePowerFactor P_H E n / (N : ℝ) * q)
      (maxRfEnergyGivenPower g (onlinePowerAlloc P_H E n))
  else
    q - ∑ t ∈ Finset.Iio n,
      min (onlinePowerFactor P_H E t / (N : ℝ) * q)
        (maxRfEnergyGivenPower g (onlinePowerAlloc P_H E t))

lemma onlineRfTarget_def (g : Fin L → ℂ) (P_H : Fin L → ℝ)
    (E : Fin L → Fin N → ℝ) (q : ℝ) (n : Fin N) :
    onlineRfTarget g P_H E q n =
      if n.val + 1 < N then
        min (onlinePowerFactor P_H E n / (N : ℝ) * q)
          (maxRfEnergyGivenPower g (onlinePowerAlloc P_H E n))
      else
        q - ∑ t ∈ Finset.Iio n,
          min (onlinePowerFactor P_H E t / (N : ℝ) * q)
            (maxRfEnergyGivenPower g (onlinePowerAlloc P_H E t)) := rfl

private lemma onlinePowerFactor_eq_inf (P_H : Fin L → ℝ) (E : Fin L → Fin N → ℝ)
    (hL : 0 < L) (n : Fin N) :
    onlinePowerFactor P_H E n =
      Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        (fun l : Fin L ↦ onlineResidualEnergy P_H E l n / P_H l) := by
  rw [onlinePowerFactor, onlineFactorAux, dite_eq_left_of_eq_true (eq_true n.isLt),
    dite_eq_left_of_eq_true (eq_true hL)]
  congr 1
  ext l
  congr 1
  rw [onlineResidualEnergy_def]
  congr 1
  refine Finset.sum_bij
    (fun (t : {x // x ∈ Finset.range n.val}) _ ↦
      (⟨t.1, Nat.lt_trans (Finset.mem_range.mp t.2) n.isLt⟩ : Fin N))
    (fun t _ ↦ Finset.mem_Iio.mpr (Finset.mem_range.mp t.2))
    (fun _ _ _ _ hab ↦ Subtype.ext (congr_arg Fin.val hab))
    (fun b hb ↦ ⟨⟨b.val, Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hb))⟩,
      Finset.mem_attach _ _, Fin.ext rfl⟩)
    (fun t _ ↦ ?_)
  have ht : t.1 < N := Nat.lt_trans (Finset.mem_range.mp t.2) n.isLt
  rw [dite_eq_left_of_eq_true (eq_true ht), onlinePowerAlloc_def, onlinePowerFactor]

private lemma onlinePowerAlloc_le_residualEnergy {P_H : Fin L → ℝ} {E : Fin L → Fin N → ℝ}
    (hP : ∀ l : Fin L, 0 < P_H l) (n : Fin N) (l : Fin L) :
    onlinePowerAlloc P_H E n l ≤ onlineResidualEnergy P_H E l n := by
  have hL : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 l)
  rw [onlinePowerAlloc_def, onlinePowerFactor_eq_inf P_H E hL n]
  have hle :
      Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        (fun l' : Fin L ↦ onlineResidualEnergy P_H E l' n / P_H l') ≤
      onlineResidualEnergy P_H E l n / P_H l :=
    Finset.inf'_le _ (Finset.mem_univ l)
  exact (le_div_iff₀ (hP l)).mp hle

private lemma onlineResidualEnergy_nonneg {P_H : Fin L → ℝ} {E : Fin L → Fin N → ℝ}
    (hP : ∀ l : Fin L, 0 < P_H l) (hE : ∀ (l : Fin L) (n : Fin N), 0 ≤ E l n) :
    ∀ (k : ℕ) (hk : k < N) (l : Fin L), 0 ≤ onlineResidualEnergy P_H E l ⟨k, hk⟩
  | 0, hk, l => by
    have hIio : Finset.Iio (⟨0, hk⟩ : Fin N) = ∅ := by
      ext t
      simp [Fin.lt_def]
    rw [onlineResidualEnergy_def, hIio, Finset.sum_empty, add_zero]
    exact hE l ⟨0, hk⟩
  | k + 1, hk, l => by
    have hk' : k < N := Nat.lt_of_succ_lt hk
    let prev : Fin N := ⟨k, hk'⟩
    let curr : Fin N := ⟨k + 1, hk⟩
    have hIio : Finset.Iio curr = insert prev (Finset.Iio prev) := by
      ext t
      simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, prev, curr]
      omega
    have hstep :
        onlineResidualEnergy P_H E l curr =
          E l curr + (onlineResidualEnergy P_H E l prev - onlinePowerAlloc P_H E prev l) := by
      rw [onlineResidualEnergy_def, hIio, Finset.sum_insert Finset.notMem_Iio_self,
        onlineResidualEnergy_def]
      ring
    rw [hstep]
    have h1 : 0 ≤ E l curr := hE l curr
    have h2 : 0 ≤ onlineResidualEnergy P_H E l prev - onlinePowerAlloc P_H E prev l :=
      sub_nonneg.mpr (onlinePowerAlloc_le_residualEnergy hP prev l)
    linarith

/-- Every online power allocation `p_{l,n}` is nonnegative (Section III-C, unnumbered). -/
theorem onlinePowerAlloc_nonneg {P_H : Fin L → ℝ} {E : Fin L → Fin N → ℝ}
    (hP : ∀ l : Fin L, 0 < P_H l) (hE : ∀ (l : Fin L) (n : Fin N), 0 ≤ E l n)
    (n : Fin N) (l : Fin L) :
    0 ≤ onlinePowerAlloc P_H E n l := by
  have hL : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 l)
  rw [onlinePowerAlloc_def, onlinePowerFactor_eq_inf P_H E hL n]
  refine mul_nonneg ?_ (le_of_lt (hP l))
  exact Finset.le_inf' _ _ fun l' _ ↦
    div_nonneg (onlineResidualEnergy_nonneg hP hE n.val n.isLt l') (le_of_lt (hP l'))

/-- Every online power allocation satisfies causal renewable energy constraints
`∑_{t ≤ n} p_{l,t} ≤ ∑_{t ≤ n} E_{l,t}` (Section III-C, unnumbered). -/
theorem onlinePowerAlloc_causal {P_H : Fin L → ℝ} {E : Fin L → Fin N → ℝ}
    (hP : ∀ l : Fin L, 0 < P_H l)
    (l : Fin L) (n : Fin N) :
    ∑ t ∈ Finset.Iic n, onlinePowerAlloc P_H E t l ≤ ∑ t ∈ Finset.Iic n, E l t := by
  have hIic : Finset.Iic n = insert n (Finset.Iio n) := by
    ext t
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, le_iff_eq_or_lt]
  have hbal :
      (∑ t ∈ Finset.Iic n, E l t) - ∑ t ∈ Finset.Iic n, onlinePowerAlloc P_H E t l =
        onlineResidualEnergy P_H E l n - onlinePowerAlloc P_H E n l := by
    rw [hIic, Finset.sum_insert Finset.notMem_Iio_self,
      Finset.sum_insert Finset.notMem_Iio_self, onlineResidualEnergy_def,
      Finset.sum_sub_distrib]
    ring
  have hnonneg : 0 ≤ onlineResidualEnergy P_H E l n - onlinePowerAlloc P_H E n l :=
    sub_nonneg.mpr (onlinePowerAlloc_le_residualEnergy hP n l)
  linarith

/-- For any positive horizon `0 < N`, the online RF charging targets sum to `q`
(Section III-C, unnumbered). -/
theorem sum_onlineRfTarget_eq (g : Fin L → ℂ) (P_H : Fin L → ℝ) (E : Fin L → Fin N → ℝ)
    (q : ℝ) (hN : 0 < N) :
    ∑ n : Fin N, onlineRfTarget g P_H E q n = q := by
  let nLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ nLast)]
  have herase : Finset.univ.erase nLast = Finset.Iio nLast := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio, Fin.lt_def]
    constructor
    · intro hne
      have hval : t.val ≠ N - 1 := fun hv ↦ hne (Fin.ext hv)
      have hlt := t.isLt
      change t.val < N - 1
      omega
    · intro hlt heq
      have hval : t.val = N - 1 := congr_arg Fin.val heq
      change t.val < N - 1 at hlt
      omega
  rw [herase]
  have hlast :
      onlineRfTarget g P_H E q nLast =
        q - ∑ t ∈ Finset.Iio nLast,
          min (onlinePowerFactor P_H E t / (N : ℝ) * q)
            (maxRfEnergyGivenPower g (onlinePowerAlloc P_H E t)) := by
    rw [onlineRfTarget_def]
    refine ite_eq_right_iff.mpr fun hlt ↦ ?_
    dsimp only [nLast] at hlt
    omega
  have hprev :
      ∑ n ∈ Finset.Iio nLast, onlineRfTarget g P_H E q n =
        ∑ n ∈ Finset.Iio nLast,
          min (onlinePowerFactor P_H E n / (N : ℝ) * q)
            (maxRfEnergyGivenPower g (onlinePowerAlloc P_H E n)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [onlineRfTarget_def]
    refine ite_eq_left_iff.mpr fun hnot ↦ ?_
    simp only [Finset.mem_Iio, Fin.lt_def] at ht
    dsimp only [nLast] at ht
    omega
  rw [hlast, hprev]
  ring

end OnlineAlgorithm

section NonVacuity

private lemma witness_B0_posDef :
    (dualWeightMat (![1, 1] : Fin 2 → ℂ) (fun _ (_ : Fin 1) ↦ (3 : ℝ)) 1 0).PosDef := by
  set B₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    dualWeightMat (![1, 1] : Fin 2 → ℂ) (fun _ (_ : Fin 1) ↦ (3 : ℝ)) 1 0
  have hB₀_entry : B₀ = Matrix.of ![![2, -1], ![-1, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B₀, dualWeightMat_def, erChannelMat_apply] <;> norm_num
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hB₀_entry, Matrix.conjTranspose_apply]
  · intro x hx
    have hquad_eq :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * B₀ i j * xj) =
          star (x 0) * x 0 + star (x 1) * x 1 + star (x 0 - x 1) * (x 0 - x 1) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two,
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [hB₀_entry, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_sub]
      ring
    have hre :
        RCLike.re (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * B₀ i j * xj) =
          ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 0 - x 1‖ ^ 2 := by
      rw [hquad_eq]
      simp only [RCLike.re_to_complex, Complex.add_re, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have him :
        RCLike.im (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * B₀ i j * xj) = 0 := by
      rw [hquad_eq]
      simp only [RCLike.im_to_complex, Complex.add_im, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    change 0 < x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * B₀ i j * xj
    rw [RCLike.pos_iff]
    refine ⟨?_, him⟩
    rw [hre]
    have h0 : 0 ≤ ‖x 0‖ ^ 2 := sq_nonneg _
    have h1 : 0 ≤ ‖x 1‖ ^ 2 := sq_nonneg _
    have h01 : 0 ≤ ‖x 0 - x 1‖ ^ 2 := sq_nonneg _
    refine lt_of_le_of_ne (add_nonneg (add_nonneg h0 h1) h01) ?_
    intro heq
    have hx0 : x 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hx1 : x 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    apply hx
    ext i
    fin_cases i <;> simp [hx0, hx1]

private lemma witness_equivChannelNormSq :
    equivChannelNormSq (![2, 2] : Fin 2 → ℂ)
      (dualWeightMat (![1, 1] : Fin 2 → ℂ) (fun _ (_ : Fin 1) ↦ (3 : ℝ)) 1 0) = 8 := by
  let h : Fin 2 → ℂ := ![2, 2]
  set B₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    dualWeightMat (![1, 1] : Fin 2 → ℂ) (fun _ (_ : Fin 1) ↦ (3 : ℝ)) 1 0
  have hB₀_pd : B₀.PosDef := witness_B0_posDef
  have hB₀_entry : B₀ = Matrix.of ![![2, -1], ![-1, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B₀, dualWeightMat_def, erChannelMat_apply] <;> norm_num
  have hB₀_h : B₀ *ᵥ h = h := by
    ext i
    fin_cases i <;>
      simp [hB₀_entry, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hB₀_inv_h : B₀⁻¹ *ᵥ h = h := by
    obtain ⟨u, hu⟩ := hB₀_pd.isUnit
    calc
      B₀⁻¹ *ᵥ h = B₀⁻¹ *ᵥ (B₀ *ᵥ h) := by rw [hB₀_h]
      _ = (B₀⁻¹ * B₀) *ᵥ h := Matrix.mulVec_mulVec h B₀⁻¹ B₀
      _ = 1 *ᵥ h := by
        rw [← hu, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit, Units.inv_mul]
      _ = h := Matrix.one_mulVec h
  have h1 :
      ((equivChannelNormSq h B₀ : ℝ) : ℂ) =
        star (equivChannelVec h B₀) ⬝ᵥ equivChannelVec h B₀ := by
    rw [dotProduct_star_self_eq_ofReal_sum_norm_sq, equivChannelNormSq_def]
  have h2 :
      star (equivChannelVec h B₀) ⬝ᵥ equivChannelVec h B₀ = star h ⬝ᵥ (B₀⁻¹ *ᵥ h) := by
    calc
      star (invSqrtMat B₀ *ᵥ h) ⬝ᵥ (invSqrtMat B₀ *ᵥ h)
        = (star h ᵥ* (invSqrtMat B₀)ᴴ) ⬝ᵥ (invSqrtMat B₀ *ᵥ h) := by rw [Matrix.star_mulVec]
      _ = (star h ᵥ* invSqrtMat B₀) ⬝ᵥ (invSqrtMat B₀ *ᵥ h) := by
          rw [(isHermitian_invSqrtMat hB₀_pd).eq]
      _ = star h ⬝ᵥ (invSqrtMat B₀ *ᵥ (invSqrtMat B₀ *ᵥ h)) :=
          (Matrix.dotProduct_mulVec (star h) (invSqrtMat B₀) _).symm
      _ = star h ⬝ᵥ ((invSqrtMat B₀ * invSqrtMat B₀) *ᵥ h) := by
          rw [Matrix.mulVec_mulVec]
      _ = star h ⬝ᵥ (B₀⁻¹ *ᵥ h) := by rw [invSqrtMat_mul_self hB₀_pd]
  have h3 : star h ⬝ᵥ h = 8 := by
    simp only [h, dotProduct, Pi.star_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_ofNat]
    norm_num
  exact Complex.ofReal_injective (by rw [h1, h2, hB₀_inv_h, h3]; norm_num)

/-- Concrete intended-domain non-vacuity witness for `L = 2` base stations and `M = 1`
interval with nonzero channels `h, g`, positive-definite dual weight matrix `B_0`, active
water-filling regime `σ ^ 2 < equivChannelNormSq h B_0`, exact rank `1` optimal covariance
`(optIntervalCov h σ B_0).rank = 1`, and strictly positive optimal rate
`0 < slotRate h σ (optIntervalCov h σ B_0)`. -/
theorem exists_nondegenerate_rankOne_optimal_witness :
    ∃ (h g : Fin 2 → ℂ) (σ : ℝ) (lam : Fin 2 → Fin 1 → ℝ) (mu : ℝ),
      h ≠ 0 ∧ g ≠ 0 ∧ 0 < σ ∧ (∀ l m, 0 ≤ lam l m) ∧ 0 ≤ mu ∧
      (dualWeightMat g lam mu 0).PosDef ∧
      σ ^ 2 < equivChannelNormSq h (dualWeightMat g lam mu 0) ∧
      (optIntervalCov h σ (dualWeightMat g lam mu 0)).rank = 1 ∧
      0 < slotRate h σ (optIntervalCov h σ (dualWeightMat g lam mu 0)) := by
  let h : Fin 2 → ℂ := ![2, 2]
  let g : Fin 2 → ℂ := ![1, 1]
  let σ : ℝ := 1
  let lam : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 3
  let mu : ℝ := 1
  have hB₀_pd : (dualWeightMat g lam mu 0).PosDef := witness_B0_posDef
  have hnorm : equivChannelNormSq h (dualWeightMat g lam mu 0) = 8 := witness_equivChannelNormSq
  have hrate_pos : 0 < slotRate h σ (optIntervalCov h σ (dualWeightMat g lam mu 0)) := by
    have hrate_eq :=
      (optIntervalBeamformer_rate_eq (h := h) (σ := σ) (by norm_num [σ]) hB₀_pd).2
    rw [hrate_eq, hnorm]
    have hgt1 : 1 < Real.sqrt 8 / σ := by
      dsimp only [σ]
      rw [div_one, ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpos : 0 < 2 * Real.log (Real.sqrt 8 / σ) := by
      have := Real.log_pos hgt1
      linarith
    exact lt_of_lt_of_le hpos (le_max_right _ _)
  refine ⟨h, g, σ, lam, mu, ?_, ?_, ?_, ?_, ?_, hB₀_pd, ?_, ?_, hrate_pos⟩
  · intro h0
    have := congr_fun h0 0
    simp [h] at this
  · intro g0
    have := congr_fun g0 0
    simp [g] at this
  · norm_num [σ]
  · intro _ _
    norm_num [lam]
  · norm_num [mu]
  · rw [hnorm]
    norm_num [σ]
  · set Wopt := optIntervalCov h σ (dualWeightMat g lam mu 0)
    have hle1 : Wopt.rank ≤ 1 := rank_optIntervalCov_le_one h σ _
    have hne0 : Wopt ≠ 0 := by
      intro h0
      rw [h0, slotRate_def, channelQuadForm_zero, zero_div, add_zero, Real.log_one] at hrate_pos
      exact lt_irrefl 0 hrate_pos
    have hrk_ne0 : Wopt.rank ≠ 0 := by
      intro hrk0
      have hrange : LinearMap.range Wopt.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hrk0
      apply hne0
      ext i j
      have hvec0 : Wopt.mulVecLin (Pi.single j 1) = 0 := by
        rw [← Submodule.mem_bot ℂ, ← hrange]
        exact LinearMap.mem_range_self _ _
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congr_fun hvec0 i
    omega

end NonVacuity

end Papers.arxiv_1705_02968
