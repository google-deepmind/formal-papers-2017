module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanzhe Xi, Ruipeng Li, Yousef Saad, "Fast
   computation of spectral densities for generalized eigenvalue problems", arXiv:1706.06610 (v1),
   https://arxiv.org/abs/1706.06610. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1706_06610.LanczosQuadrature

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized $B$-Lanczos Iteration, Gaussian DOS Smoothing, and Spectrum Slicing

For finite matrices over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), this module formalizes under
standard Lean axioms the generalized Hermitian definite Lanczos algorithm, probe-vector covariance
analysis, Gaussian-smoothed density of states (DOS), and equal-mass spectrum slicing from Section
1, Subsection 4.2, and Section 5 (including Subsection 5.3) of `arXiv:1706.06610v1`:

1. **Generalized $B$-Lanczos algorithm (Algorithm 3) and equivalence with standard Lanczos**:
   transformation of standard Arnoldi/Lanczos on `S⁻¹ A S⁻¹` (`S = CFC.sqrt B`) and
   `L⁻¹ A L⁻ᴴ` (`B = L Lᴴ`) to `B`-orthonormal Krylov relations for `B⁻¹ A`, genuine constructive
   `B`-inner-product Lanczos (`bMgsRes`, `genLanczosVec`, `genLanczosAux`, `genLanczosAlpha`,
   `genLanczosBeta`, `genLanczosW`, `genLanczosH`) requiring only `A`, `B`, `B⁻¹`, and `bInner B`,
   exact coincidence with `S⁻¹` applied to standard Lanczos on `S⁻¹ A S⁻¹` (proving identical
   tridiagonal matrices, Ritz values, and Golub--Welsch weights), generalized three-term
   recurrence, generalized pencil DOS `O(ρ^{-2m})` Bernstein-ellipse bound, and probe-vector
   covariance transformation explaining why isotropic probes must be mapped via `B^{-1/2}` (or
   `L⁻ᴴ`).
2. **Gaussian-smoothed DOS and equal-mass spectrum slicing**: positivity, continuity, and unit
   total integral of `gaussianKernel`, `smoothedPencilDOS`, `smoothedSampledLanczosDOS`, and
   `smoothedSampledGenLanczosDOS`, discrete relative `L¹` error and heuristic bandwidth, exact
   interval-integral monotonicity and Intermediate Value existence/uniqueness of equal-mass
   spectrum-slicing partitions, and concrete non-vacuity benchmarks.

## Main declarations

- `Papers.arxiv_1706_06610.IsBArnoldiDecomp`,
  `Papers.arxiv_1706_06610.isArnoldiDecomp_pencilSymmetrized_iff_isBArnoldiDecomp`,
  `Papers.arxiv_1706_06610.isArnoldiDecomp_choleskySymmetrized_iff_isBArnoldiDecomp`.
- `Papers.arxiv_1706_06610.bMgsRes`,
  `Papers.arxiv_1706_06610.genLanczosVec`, `Papers.arxiv_1706_06610.genLanczosAux`,
  `Papers.arxiv_1706_06610.genLanczosAlpha`, `Papers.arxiv_1706_06610.genLanczosBeta`,
  `Papers.arxiv_1706_06610.genLanczosW`, `Papers.arxiv_1706_06610.genLanczosH`,
  `Papers.arxiv_1706_06610.genLanczosVec_eq_inv_cfcSqrt_mulVec`,
  `Papers.arxiv_1706_06610.genLanczosH_eq_arnoldiH`,
  `Papers.arxiv_1706_06610.genLanczos_three_term_recurrence`,
  `Papers.arxiv_1706_06610.genLanczosApproxDOS`,
  `Papers.arxiv_1706_06610.genLanczosSampledDOS`,
  `Papers.arxiv_1706_06610.abs_pencilDOSPairing_sub_genLanczosApproxDOSPairing_le`.
- `Papers.arxiv_1706_06610.empiricalCov`,
  `Papers.arxiv_1706_06610.empiricalCov_cfcSqrt_mulVec`,
  `Papers.arxiv_1706_06610.empiricalCov_conjTranspose_cholesky_mulVec`.
- `Papers.arxiv_1706_06610.gaussianKernel`, `Papers.arxiv_1706_06610.smoothedPencilDOS`,
  `Papers.arxiv_1706_06610.smoothedSampledLanczosDOS`,
  `Papers.arxiv_1706_06610.smoothedSampledGenLanczosDOS`,
  `Papers.arxiv_1706_06610.discreteRelL1Error`,
  `Papers.arxiv_1706_06610.heuristicGaussianBandwidth`,
  `Papers.arxiv_1706_06610.exists_unique_equalMassSliceNodes`,
  `Papers.arxiv_1706_06610.genLanczosAndSlicing_finTwo_witness`,
  `Papers.arxiv_1706_06610.noncommuting_pencil_joint_witness`.

## Source correspondence

- `gdos.tex` (`arXiv:1706.06610v1`), Subsection 4.2 (equations (4.11)--(4.12), Algorithm 3,
  lines 1257--1365): `IsBArnoldiDecomp`, `genLanczosVec`, `genLanczosH`,
  `genLanczosVec_eq_inv_cfcSqrt_mulVec`, `genLanczos_three_term_recurrence`,
  `abs_pencilDOSPairing_sub_genLanczosApproxDOSPairing_le`, `empiricalCov_cfcSqrt_mulVec`.
- `gdos.tex` (`arXiv:1706.06610v1`), Section 1 (equal-mass spectrum slicing display, lines
  132--142), Section 5 (equations (5.1)--(5.2), lines 1391--1403), and Subsection 5.3 (equation
  (5.4), lines 1686--1739): `gaussianKernel`, `smoothedPencilDOS`, `smoothedSampledLanczosDOS`,
  `smoothedSampledGenLanczosDOS`, `discreteRelL1Error`, `heuristicGaussianBandwidth`,
  `exists_unique_equalMassSliceNodes`.
-/

public section
noncomputable section

open MeasureTheory Polynomial
open scoped BigOperators ComplexOrder ENNReal Finset InnerProductSpace Matrix
  Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_1706_06610

/-! ### 1. Generalized `B`-Arnoldi Relation and Symmetrized Equivalence -/

section GeneralizedLanczos

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- Generalized `r`-step `B`-orthogonal Krylov relation
`(B⁻¹ * A) * W = W * T + β * w_next * e_{r-1}^*` with `Wᴴ * B * W = 1`, `Wᴴ * B * w_next = 0`,
and `bNorm B w_next ∈ {0, 1}`. -/
def IsBArnoldiDecomp [DecidableEq n] (A B : Matrix n n 𝕜) {r : ℕ} (W : Matrix n (Fin r) 𝕜)
    (T : Matrix (Fin r) (Fin r) 𝕜) (β : 𝕜) (w_next : n → 𝕜) : Prop :=
  Wᴴ * B * W = 1 ∧ Wᴴ *ᵥ (B *ᵥ w_next) = 0 ∧ (bNorm B w_next = 0 ∨ bNorm B w_next = 1) ∧
    T.IsUpperHessenberg ∧
      (B⁻¹ * A) * W = W * T + Matrix.of fun i (j : Fin r) ↦
        if (j : ℕ) + 1 = r then β * w_next i else 0

/-- Definitional expansion of `IsBArnoldiDecomp`. -/
theorem isBArnoldiDecomp_def [DecidableEq n] (A B : Matrix n n 𝕜) {r : ℕ} (W : Matrix n (Fin r) 𝕜)
    (T : Matrix (Fin r) (Fin r) 𝕜) (β : 𝕜) (w_next : n → 𝕜) :
    IsBArnoldiDecomp A B W T β w_next ↔
      Wᴴ * B * W = 1 ∧ Wᴴ *ᵥ (B *ᵥ w_next) = 0 ∧ (bNorm B w_next = 0 ∨ bNorm B w_next = 1) ∧
        T.IsUpperHessenberg ∧
          (B⁻¹ * A) * W = W * T + Matrix.of fun i (j : Fin r) ↦
            if (j : ℕ) + 1 = r then β * w_next i else 0 := by rfl

private lemma inv_cfcSqrt_conjTranspose [DecidableEq n] {B : Matrix n n 𝕜} (_hB : B.PosDef) :
    ((CFC.sqrt B)⁻¹)ᴴ = (CFC.sqrt B)⁻¹ := by
  rw [Matrix.conjTranspose_nonsing_inv,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq]

private lemma inv_cfcSqrt_mul_cfcSqrt [DecidableEq n] {B : Matrix n n 𝕜} (hB : B.PosDef) :
    (CFC.sqrt B)⁻¹ * CFC.sqrt B = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt hB))

private lemma cfcSqrt_mul_inv_cfcSqrt [DecidableEq n] {B : Matrix n n 𝕜} (hB : B.PosDef) :
    CFC.sqrt B * (CFC.sqrt B)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt hB))

private lemma re_star_dotProduct_self (x : n → 𝕜) :
    RCLike.re (star x ⬝ᵥ x) = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, map_sum, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma bNorm_eq_norm_mulVec_of_factor {B F : Matrix n n 𝕜} (hBF : B = F * Fᴴ)
    (w : n → 𝕜) : bNorm B w = ‖WithLp.toLp 2 (Fᴴ *ᵥ w)‖ := by
  have hre : RCLike.re (bInner B w w) = ‖WithLp.toLp 2 (Fᴴ *ᵥ w)‖ ^ 2 := by
    rw [bInner_def, hBF, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hstar : star w ᵥ* F = star (Fᴴ *ᵥ w) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hstar, re_star_dotProduct_self]
  rw [bNorm_def, hre, Real.sqrt_sq (norm_nonneg _)]

private lemma bNorm_eq_norm_mulVec_of_hermSq {B S : Matrix n n 𝕜} (hS : Sᴴ = S) (hSS : S * S = B)
    (w : n → 𝕜) : bNorm B w = ‖WithLp.toLp 2 (S *ᵥ w)‖ := by
  have hBF : B = S * Sᴴ := by rw [hS, hSS]
  simpa only [hS] using bNorm_eq_norm_mulVec_of_factor hBF w

private lemma bArnoldi_equiv_of_factor [DecidableEq n] {A B F : Matrix n n 𝕜} (hF : IsUnit F)
    (hBF : B = F * Fᴴ) {r : ℕ} {Q : Matrix n (Fin r) 𝕜} {T : Matrix (Fin r) (Fin r) 𝕜} {β : 𝕜}
    {q_next : EuclideanSpace 𝕜 n} :
    ((F⁻¹ * A * (Fᴴ)⁻¹)).IsArnoldiDecomp Q T β q_next ↔
      IsBArnoldiDecomp A B ((Fᴴ)⁻¹ * Q) T β ((Fᴴ)⁻¹ *ᵥ q_next.ofLp) := by
  have hF_det : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hFH_det : IsUnit Fᴴ.det := by rw [Matrix.det_conjTranspose]; exact hF_det.star
  have hFHinv_inj : Function.Injective (fun M : Matrix n (Fin r) 𝕜 ↦ (Fᴴ)⁻¹ * M) := fun X Y h ↦ by
    have hmul := congrArg (Fᴴ * ·) h
    simpa only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Fᴴ hFH_det, Matrix.one_mul] using hmul
  have hFinv_conj : ((Fᴴ)⁻¹)ᴴ = F⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose]
  have hFinvF : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul F hF_det
  have hFHinvFH : (Fᴴ)⁻¹ * Fᴴ = 1 := Matrix.nonsing_inv_mul Fᴴ hFH_det
  have hFHFHinv : Fᴴ * (Fᴴ)⁻¹ = 1 := Matrix.mul_nonsing_inv Fᴴ hFH_det
  have hBinv : B⁻¹ = (Fᴴ)⁻¹ * F⁻¹ := by
    rw [hBF]
    refine Matrix.inv_eq_left_inv ?_
    calc ((Fᴴ)⁻¹ * F⁻¹) * (F * Fᴴ) = (Fᴴ)⁻¹ * (F⁻¹ * F) * Fᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hFinvF, Matrix.mul_one, hFHinvFH]
  have h1 : ((Fᴴ)⁻¹ * Q)ᴴ * B * ((Fᴴ)⁻¹ * Q) = Qᴴ * Q := by
    rw [Matrix.conjTranspose_mul, hFinv_conj, hBF]
    calc Qᴴ * F⁻¹ * (F * Fᴴ) * ((Fᴴ)⁻¹ * Q)
        = Qᴴ * ((F⁻¹ * F) * (Fᴴ * (Fᴴ)⁻¹)) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᴴ * Q := by rw [hFinvF, hFHFHinv, Matrix.mul_one, Matrix.mul_one]
  have h2 : ((Fᴴ)⁻¹ * Q)ᴴ *ᵥ (B *ᵥ ((Fᴴ)⁻¹ *ᵥ q_next.ofLp)) = Qᴴ *ᵥ q_next.ofLp := by
    rw [Matrix.conjTranspose_mul, hFinv_conj, hBF]
    have hprod : Qᴴ * F⁻¹ * (F * Fᴴ) * (Fᴴ)⁻¹ = Qᴴ := by
      calc Qᴴ * F⁻¹ * (F * Fᴴ) * (Fᴴ)⁻¹
          = Qᴴ * (F⁻¹ * F) * (Fᴴ * (Fᴴ)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = Qᴴ := by rw [hFinvF, Matrix.mul_one, hFHFHinv, Matrix.mul_one]
    calc (Qᴴ * F⁻¹) *ᵥ ((F * Fᴴ) *ᵥ ((Fᴴ)⁻¹ *ᵥ q_next.ofLp))
        = (Qᴴ * F⁻¹ * (F * Fᴴ) * (Fᴴ)⁻¹) *ᵥ q_next.ofLp := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Qᴴ *ᵥ q_next.ofLp := by rw [hprod]
  have hq_vec : Qᴴ.toEuclideanLin q_next = 0 ↔ Qᴴ *ᵥ q_next.ofLp = 0 :=
    ⟨fun h ↦ by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp h,
      fun h ↦ WithLp.ofLp_injective 2 (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        using h)⟩
  have h3 : bNorm B ((Fᴴ)⁻¹ *ᵥ q_next.ofLp) = ‖q_next‖ := by
    rw [bNorm_eq_norm_mulVec_of_factor hBF, Matrix.mulVec_mulVec, hFHFHinv, Matrix.one_mulVec]
  have h5_lhs : (B⁻¹ * A) * ((Fᴴ)⁻¹ * Q) = (Fᴴ)⁻¹ * ((F⁻¹ * A * (Fᴴ)⁻¹) * Q) := by
    rw [hBinv]; simp only [Matrix.mul_assoc]
  have h5_rhs : ((Fᴴ)⁻¹ * Q) * T + Matrix.of (fun i (j : Fin r) ↦
      if (j : ℕ) + 1 = r then β * ((Fᴴ)⁻¹ *ᵥ q_next.ofLp) i else 0) =
      (Fᴴ)⁻¹ * (Q * T + Matrix.of fun i (j : Fin r) ↦
        if (j : ℕ) + 1 = r then β * q_next.ofLp i else 0) := by
    rw [Matrix.mul_add, Matrix.mul_assoc]
    congr 1
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    split_ifs with hj
    · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hj, ite_true]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    · simp [Matrix.of_apply, hj]
  rw [Matrix.isArnoldiDecomp_iff, isBArnoldiDecomp_def, h1, h2, hq_vec, h3, h5_lhs, h5_rhs]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h ↦ by rw [h], fun h ↦ hFHinv_inj h⟩

/-- **Equivalence between standard `S⁻¹ A S⁻¹`-Arnoldi and generalized `B`-Arnoldi**
(`S = CFC.sqrt B`): for `B.PosDef`, `(Q, T, β, q_next)` is an Arnoldi decomposition of
`pencilSymmetrized A B` iff `(S⁻¹ * Q, T, β, S⁻¹ *ᵥ q_next)` is a `B`-Arnoldi decomposition of
`(A, B)`. -/
theorem isArnoldiDecomp_pencilSymmetrized_iff_isBArnoldiDecomp [DecidableEq n]
    {A B : Matrix n n 𝕜} (hB : B.PosDef) {r : ℕ} {Q : Matrix n (Fin r) 𝕜}
    {T : Matrix (Fin r) (Fin r) 𝕜} {β : 𝕜} {q_next : EuclideanSpace 𝕜 n} :
    (pencilSymmetrized A B).IsArnoldiDecomp Q T β q_next ↔
      IsBArnoldiDecomp A B ((CFC.sqrt B)⁻¹ * Q) T β ((CFC.sqrt B)⁻¹ *ᵥ q_next.ofLp) := by
  have hS : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hBF : B = CFC.sqrt B * (CFC.sqrt B)ᴴ := by
    rw [hS, CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  have hmain := bArnoldi_equiv_of_factor (A := A) (isUnit_cfcSqrt hB) hBF
    (Q := Q) (T := T) (β := β) (q_next := q_next)
  rw [hS, ← pencilSymmetrized_def] at hmain
  exact hmain

/-- **Equivalence between Cholesky-symmetrized `L⁻¹ A L⁻ᴴ`-Arnoldi and generalized `B`-Arnoldi**:
for `B.PosDef` and `B = L * Lᴴ`, `(Q, T, β, q_next)` is an Arnoldi decomposition of
`choleskySymmetrized A L` iff `((Lᴴ)⁻¹ * Q, T, β, (Lᴴ)⁻¹ *ᵥ q_next)` is a `B`-Arnoldi
decomposition of `(A, B)`. -/
theorem isArnoldiDecomp_choleskySymmetrized_iff_isBArnoldiDecomp [DecidableEq n]
    {A B L : Matrix n n 𝕜} (hB : B.PosDef) (hBL : B = L * Lᴴ) {r : ℕ}
    {Q : Matrix n (Fin r) 𝕜} {T : Matrix (Fin r) (Fin r) 𝕜} {β : 𝕜}
    {q_next : EuclideanSpace 𝕜 n} :
    (choleskySymmetrized A L).IsArnoldiDecomp Q T β q_next ↔
      IsBArnoldiDecomp A B ((Lᴴ)⁻¹ * Q) T β ((Lᴴ)⁻¹ *ᵥ q_next.ofLp) := by
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hL : IsUnit L := by
    rw [hBL, Matrix.det_mul] at hB_det
    exact (Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_of_mul_isUnit_left hB_det)
  simpa only [choleskySymmetrized_def] using bArnoldi_equiv_of_factor hL hBL

/-! ### 2. Constructive Generalized `B`-Lanczos Algorithm (Algorithm 3) -/

/-- Modified Gram--Schmidt intermediate residuals `z_0, ..., z_r` in `n → 𝕜` for Algorithm 3,
orthogonalizing `z` against `(w_0, ..., w_{r-1})` in `bInner B` by subtracting
`(star (w i) ⬝ᵥ acc) • (B *ᵥ w i)`. -/
def bMgsRes (B : Matrix n n 𝕜) {r : ℕ} (w : Fin r → n → 𝕜) (z : n → 𝕜) : Fin (r + 1) → n → 𝕜 :=
  Fin.induction z fun i acc ↦ acc - (star (w i) ⬝ᵥ acc) • (B *ᵥ w i)

/-- Base value `bMgsRes B w z 0 = z`. -/
@[simp, grind =] theorem bMgsRes_zero (B : Matrix n n 𝕜) {r : ℕ} (w : Fin r → n → 𝕜)
    (z : n → 𝕜) : bMgsRes B w z 0 = z :=
  Fin.induction_zero _ _

/-- Stepwise recurrence `bMgsRes B w z i.succ = acc - (star (w i) ⬝ᵥ acc) • (B *ᵥ w i)`. -/
@[simp, grind =] theorem bMgsRes_succ (B : Matrix n n 𝕜) {r : ℕ} (w : Fin r → n → 𝕜)
    (z : n → 𝕜) (i : Fin r) :
    bMgsRes B w z i.succ =
      bMgsRes B w z i.castSucc - (star (w i) ⬝ᵥ bMgsRes B w z i.castSucc) • (B *ᵥ w i) :=
  Fin.induction_succ _ _ i

private lemma inv_cfcSqrt_mulVec_bMgsRes [DecidableEq n] {B : Matrix n n 𝕜} (hB : B.PosDef)
    {r : ℕ} (w : Fin r → n → 𝕜) (z : n → 𝕜) (k : Fin (r + 1)) :
    WithLp.toLp 2 ((CFC.sqrt B)⁻¹ *ᵥ bMgsRes B w z k) =
      InnerProductSpace.mgsRes 𝕜
        (fun s : Fin r ↦ WithLp.toLp 2 (CFC.sqrt B *ᵥ w s))
        (WithLp.toLp 2 ((CFC.sqrt B)⁻¹ *ᵥ z)) k := by
  let S := CFC.sqrt B
  have hS_herm : Sᴴ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hSSinv : S * S⁻¹ = 1 := cfcSqrt_mul_inv_cfcSqrt hB
  have hSinv_B : S⁻¹ * B = S := by
    calc S⁻¹ * B = S⁻¹ * (S * S) := by rw [CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
      _ = (S⁻¹ * S) * S := by simp only [Matrix.mul_assoc]
      _ = S := by rw [inv_cfcSqrt_mul_cfcSqrt hB, Matrix.one_mul]
  induction k using Fin.induction with
  | zero => simp [InnerProductSpace.mgsRes_zero]
  | succ i ih =>
    rw [bMgsRes_succ, InnerProductSpace.mgsRes_succ, InnerProductSpace.mgsCoeff_def]
    have hinner : star (w i) ⬝ᵥ bMgsRes B w z i.castSucc =
        ⟪WithLp.toLp 2 (S *ᵥ w i), WithLp.toLp 2 (S⁻¹ *ᵥ bMgsRes B w z i.castSucc)⟫_𝕜 := by
      have hmul1 : star (w i) ⬝ᵥ bMgsRes B w z i.castSucc =
          star (w i) ⬝ᵥ ((S * S⁻¹) *ᵥ bMgsRes B w z i.castSucc) := by
        rw [hSSinv, Matrix.one_mulVec]
      have hmul2 : star (w i) ⬝ᵥ ((S * S⁻¹) *ᵥ bMgsRes B w z i.castSucc) =
          star (S *ᵥ w i) ⬝ᵥ (S⁻¹ *ᵥ bMgsRes B w z i.castSucc) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        change (star (w i) ᵥ* S) ⬝ᵥ (S⁻¹ *ᵥ bMgsRes B w z i.castSucc) = _
        have hst : star (w i) ᵥ* S = star (S *ᵥ w i) := by
          rw [Matrix.star_mulVec, hS_herm]
        rw [hst]
      rw [hmul1, hmul2]
      simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, RCLike.star_def, mul_comm]
    apply WithLp.ofLp_injective 2
    change S⁻¹ *ᵥ (bMgsRes B w z i.castSucc -
        (star (w i) ⬝ᵥ bMgsRes B w z i.castSucc) • (B *ᵥ w i)) =
      (InnerProductSpace.mgsRes 𝕜 (fun s ↦ WithLp.toLp 2 (S *ᵥ w s))
          (WithLp.toLp 2 (S⁻¹ *ᵥ z)) i.castSucc).ofLp -
        ⟪WithLp.toLp 2 (S *ᵥ w i),
          InnerProductSpace.mgsRes 𝕜 (fun s ↦ WithLp.toLp 2 (S *ᵥ w s))
            (WithLp.toLp 2 (S⁻¹ *ᵥ z)) i.castSucc⟫_𝕜 • (S *ᵥ w i)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hSinv_B, hinner]
    change S⁻¹ *ᵥ bMgsRes B w z i.castSucc -
        ⟪WithLp.toLp 2 (S *ᵥ w i),
          WithLp.toLp 2 (S⁻¹ *ᵥ bMgsRes B w z i.castSucc)⟫_𝕜 • (S *ᵥ w i) =
      (InnerProductSpace.mgsRes 𝕜 (fun s ↦ WithLp.toLp 2 (S *ᵥ w s))
          (WithLp.toLp 2 (S⁻¹ *ᵥ z)) i.castSucc).ofLp -
        ⟪WithLp.toLp 2 (S *ᵥ w i),
          InnerProductSpace.mgsRes 𝕜 (fun s ↦ WithLp.toLp 2 (S *ᵥ w s))
            (WithLp.toLp 2 (S⁻¹ *ᵥ z)) i.castSucc⟫_𝕜 • (S *ᵥ w i)
    have ih_ofLp := congrArg WithLp.ofLp ih
    change S⁻¹ *ᵥ bMgsRes B w z i.castSucc =
      (InnerProductSpace.mgsRes 𝕜 (fun s ↦ WithLp.toLp 2 (S *ᵥ w s))
        (WithLp.toLp 2 (S⁻¹ *ᵥ z)) i.castSucc).ofLp at ih_ofLp
    rw [ih, ih_ofLp]

/-- Constructive `B`-Lanczos basis vectors `w_j` (Algorithm 3 with full `B`-reorthogonalization),
starting from `w_0 = (bNorm B w₁)⁻¹ • w₁` and using only `A`, `B`, `B⁻¹`, and dot products
(without `CFC.sqrt B`). -/
def genLanczosVec [DecidableEq n] (A B : Matrix n n 𝕜) (w₁ : n → 𝕜) : ℕ → n → 𝕜
  | 0 => ((bNorm B w₁ : 𝕜)⁻¹) • w₁
  | r + 1 =>
    let w_prev : Fin (r + 1) → n → 𝕜 := fun s ↦ genLanczosVec A B w₁ s
    let z_res : n → 𝕜 := bMgsRes B w_prev (A *ᵥ genLanczosVec A B w₁ r) (Fin.last (r + 1))
    let w_res : n → 𝕜 := B⁻¹ *ᵥ z_res
    let β : ℝ := Real.sqrt (RCLike.re (star w_res ⬝ᵥ z_res))
    (β : 𝕜)⁻¹ • w_res
termination_by r => r
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_of_lt_succ s.2)
  · exact Nat.lt_succ_self r

/-- Auxiliary vectors `z_j = B *ᵥ genLanczosVec A B w₁ j` from Algorithm 3. -/
def genLanczosAux [DecidableEq n] (A B : Matrix n n 𝕜) (w₁ : n → 𝕜) (r : ℕ) : n → 𝕜 :=
  B *ᵥ genLanczosVec A B w₁ r

/-- Diagonal Lanczos coefficients `α_j = Re (w_jᴴ *ᵥ (A *ᵥ w_j))` from Algorithm 3. -/
def genLanczosAlpha [DecidableEq n] (A B : Matrix n n 𝕜) (w₁ : n → 𝕜) (r : ℕ) : ℝ :=
  RCLike.re (star (genLanczosVec A B w₁ r) ⬝ᵥ (A *ᵥ genLanczosVec A B w₁ r))

/-- Subdiagonal coefficients `β_{r+1} = √(Re ⟨w_res, z_res⟩)` from Algorithm 3. -/
def genLanczosBeta [DecidableEq n] (A B : Matrix n n 𝕜) (w₁ : n → 𝕜) (r : ℕ) : ℝ :=
  let w_prev : Fin (r + 1) → n → 𝕜 := fun s ↦ genLanczosVec A B w₁ s
  let z_res : n → 𝕜 := bMgsRes B w_prev (A *ᵥ genLanczosVec A B w₁ r) (Fin.last (r + 1))
  let w_res : n → 𝕜 := B⁻¹ *ᵥ z_res
  Real.sqrt (RCLike.re (star w_res ⬝ᵥ z_res))

/-- Definitional expansion of `genLanczosVec` at `0`. -/
@[simp, grind =] theorem genLanczosVec_zero [DecidableEq n] (A B : Matrix n n 𝕜) (w₁ : n → 𝕜) :
    genLanczosVec A B w₁ 0 = ((bNorm B w₁ : 𝕜)⁻¹) • w₁ := by rw [genLanczosVec]

/-- Definitional expansion of `genLanczosVec` at `r + 1`. -/
theorem genLanczosVec_succ [DecidableEq n] (A B : Matrix n n 𝕜) (w₁ : n → 𝕜) (r : ℕ) :
    genLanczosVec A B w₁ (r + 1) =
      (genLanczosBeta A B w₁ r : 𝕜)⁻¹ •
        (B⁻¹ *ᵥ bMgsRes B (fun s : Fin (r + 1) ↦ genLanczosVec A B w₁ s)
          (A *ᵥ genLanczosVec A B w₁ r) (Fin.last (r + 1))) := by
  rw [genLanczosVec]; rfl

/-- Definitional expansion of `genLanczosAux`. -/
theorem genLanczosAux_def [DecidableEq n] (A B : Matrix n n 𝕜) (w₁ : n → 𝕜) (r : ℕ) :
    genLanczosAux A B w₁ r = B *ᵥ genLanczosVec A B w₁ r := by rfl

/-- Definitional expansion of `genLanczosAlpha`. -/
theorem genLanczosAlpha_def [DecidableEq n] (A B : Matrix n n 𝕜) (w₁ : n → 𝕜) (r : ℕ) :
    genLanczosAlpha A B w₁ r =
      RCLike.re (star (genLanczosVec A B w₁ r) ⬝ᵥ (A *ᵥ genLanczosVec A B w₁ r)) := by rfl

/-- Definitional expansion of `genLanczosBeta`. -/
theorem genLanczosBeta_def [DecidableEq n] (A B : Matrix n n 𝕜) (w₁ : n → 𝕜) (r : ℕ) :
    genLanczosBeta A B w₁ r =
      let w_prev : Fin (r + 1) → n → 𝕜 := fun s ↦ genLanczosVec A B w₁ s
      let z_res : n → 𝕜 := bMgsRes B w_prev (A *ᵥ genLanczosVec A B w₁ r) (Fin.last (r + 1))
      Real.sqrt (RCLike.re (star (B⁻¹ *ᵥ z_res) ⬝ᵥ z_res)) := by rfl

private lemma re_star_inv_mulVec_dotProduct_eq_norm_sq [DecidableEq n] {B : Matrix n n 𝕜}
    (hB : B.PosDef) (z : n → 𝕜) :
    RCLike.re (star (B⁻¹ *ᵥ z) ⬝ᵥ z) = ‖WithLp.toLp 2 ((CFC.sqrt B)⁻¹ *ᵥ z)‖ ^ 2 := by
  let S := CFC.sqrt B
  have hSinv_herm : (S⁻¹)ᴴ = S⁻¹ := inv_cfcSqrt_conjTranspose hB
  have hSinv_sq : S⁻¹ * S⁻¹ = B⁻¹ := by
    rw [← CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
    refine (Matrix.inv_eq_left_inv ?_).symm
    calc (S⁻¹ * S⁻¹) * (S * S) = S⁻¹ * (S⁻¹ * S) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [inv_cfcSqrt_mul_cfcSqrt hB, Matrix.mul_one, inv_cfcSqrt_mul_cfcSqrt hB]
  have hdot : star (B⁻¹ *ᵥ z) ⬝ᵥ z = star (S⁻¹ *ᵥ z) ⬝ᵥ (S⁻¹ *ᵥ z) := by
    rw [← hSinv_sq, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, hSinv_herm,
      Matrix.dotProduct_mulVec, Matrix.star_mulVec, hSinv_herm]
  rw [hdot, re_star_dotProduct_self]

/-- **Exact equivalence between constructive `B`-Lanczos (Algorithm 3) and standard Lanczos on
`S⁻¹ A S⁻¹`**: starting from `w₁` and setting `v₁ = S *ᵥ w₁`, every vector satisfies
`genLanczosVec A B w₁ r = S⁻¹ *ᵥ (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ r).ofLp` and
`genLanczosBeta A B w₁ r = Matrix.arnoldiSubdiag (pencilSymmetrized A B) v₁ r`. -/
theorem genLanczosVec_eq_inv_cfcSqrt_mulVec [DecidableEq n] {A B : Matrix n n 𝕜} (hB : B.PosDef)
    (w₁ : n → 𝕜) :
    let S := CFC.sqrt B
    let v₁ : EuclideanSpace 𝕜 n := WithLp.toLp 2 (S *ᵥ w₁)
    ∀ r : ℕ,
      genLanczosVec A B w₁ r =
        S⁻¹ *ᵥ (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ r).ofLp ∧
      genLanczosBeta A B w₁ r =
        Matrix.arnoldiSubdiag (pencilSymmetrized A B) v₁ r := by
  intro S v₁ r
  have hSinvS : S⁻¹ * S = 1 := inv_cfcSqrt_mul_cfcSqrt hB
  have hSSinv : S * S⁻¹ = 1 := cfcSqrt_mul_inv_cfcSqrt hB
  have hBinv : B⁻¹ = S⁻¹ * S⁻¹ := by
    rw [← CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
    refine Matrix.inv_eq_left_inv ?_
    calc (S⁻¹ * S⁻¹) * (S * S) = S⁻¹ * (S⁻¹ * S) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSinvS, Matrix.mul_one, hSinvS]
  have hres_bridge : ∀ k : ℕ,
      (∀ s : Fin (k + 1), genLanczosVec A B w₁ s =
        S⁻¹ *ᵥ (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ s).ofLp) →
      WithLp.toLp 2 (S⁻¹ *ᵥ bMgsRes B (fun s : Fin (k + 1) ↦ genLanczosVec A B w₁ s)
        (A *ᵥ genLanczosVec A B w₁ k) (Fin.last (k + 1))) =
      Matrix.arnoldiRes (pencilSymmetrized A B) v₁ k := by
    intro k hk
    rw [inv_cfcSqrt_mulVec_bMgsRes hB, Matrix.arnoldiRes_def, InnerProductSpace.mgsFinalRes_def]
    have hseq : (fun s : Fin (k + 1) ↦ WithLp.toLp 2 (S *ᵥ genLanczosVec A B w₁ s)) =
        fun s : Fin (k + 1) ↦ Matrix.arnoldiVec (pencilSymmetrized A B) v₁ s := by
      ext s : 1
      apply WithLp.ofLp_injective 2
      change S *ᵥ genLanczosVec A B w₁ s =
        (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ s).ofLp
      rw [hk s, Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec]
    have harg : WithLp.toLp 2 (S⁻¹ *ᵥ (A *ᵥ genLanczosVec A B w₁ k)) =
        (pencilSymmetrized A B).toEuclideanLin
          (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ k) := by
      apply WithLp.ofLp_injective 2
      rw [hk ⟨k, Nat.lt_succ_self k⟩, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        pencilSymmetrized_def]
      rfl
    rw [hseq, harg]
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have hvec : genLanczosVec A B w₁ r =
        S⁻¹ *ᵥ (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ r).ofLp := by
      rcases r with _ | k
      · rw [genLanczosVec_zero, Matrix.arnoldiVec_zero,
          bNorm_eq_norm_mulVec_of_hermSq
            (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
            (CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg)]
        change ((‖v₁‖ : 𝕜)⁻¹) • w₁ = S⁻¹ *ᵥ (((‖v₁‖ : 𝕜)⁻¹) • (S *ᵥ w₁))
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hSinvS, Matrix.one_mulVec]
      · have ih_lt : ∀ s : Fin (k + 1), genLanczosVec A B w₁ s =
            S⁻¹ *ᵥ (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ s).ofLp :=
          fun s ↦ (ih s.1 s.2).1
        have hbeta : genLanczosBeta A B w₁ k =
            Matrix.arnoldiSubdiag (pencilSymmetrized A B) v₁ k := (ih k (Nat.lt_succ_self k)).2
        have hstep := hres_bridge k ih_lt
        rw [genLanczosVec_succ, hbeta, Matrix.arnoldiVec_succ, Matrix.arnoldiSubdiag_def,
          ← hstep]
        change (‖WithLp.toLp 2 (S⁻¹ *ᵥ _)‖ : 𝕜)⁻¹ • (B⁻¹ *ᵥ _) =
          S⁻¹ *ᵥ ((‖WithLp.toLp 2 (S⁻¹ *ᵥ _)‖ : 𝕜)⁻¹ • (S⁻¹ *ᵥ _))
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBinv]
    refine ⟨hvec, ?_⟩
    have ih_le : ∀ s : Fin (r + 1), genLanczosVec A B w₁ s =
        S⁻¹ *ᵥ (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ s).ofLp := fun s ↦ by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp s.2) with hlt | heq
      · exact (ih s.1 hlt).1
      · rw [heq]; exact hvec
    have hstep_r := hres_bridge r ih_le
    rw [genLanczosBeta_def]; dsimp only
    rw [re_star_inv_mulVec_dotProduct_eq_norm_sq hB, hstep_r, Real.sqrt_sq (norm_nonneg _),
      Matrix.arnoldiSubdiag_def]

/-- Constructive `B`-Lanczos basis matrix `W_r` whose columns are `genLanczosVec A B w₁ j`. -/
def genLanczosW [DecidableEq n] (A B : Matrix n n 𝕜) (w₁ : n → 𝕜) (r : ℕ) : Matrix n (Fin r) 𝕜 :=
  Matrix.of fun i j ↦ genLanczosVec A B w₁ j i

/-- Definitional expansion of `genLanczosW`. -/
theorem genLanczosW_def [DecidableEq n] (A B : Matrix n n 𝕜) (w₁ : n → 𝕜) (r : ℕ) :
    genLanczosW A B w₁ r = Matrix.of fun i (j : Fin r) ↦ genLanczosVec A B w₁ j i := by rfl

/-- Constructive `B`-Lanczos tridiagonal compression matrix `T_r` defined purely from
`genLanczosVec`, `genLanczosBeta`, `A`, and `B` (without `CFC.sqrt B`), matching Algorithm 3. -/
def genLanczosH [DecidableEq n] (A B : Matrix n n 𝕜) (w₁ : n → 𝕜) (r : ℕ) :
    Matrix (Fin r) (Fin r) 𝕜 :=
  Matrix.of fun (s c : Fin r) ↦
    if hsc : (s : ℕ) ≤ (c : ℕ) then
      star (genLanczosVec A B w₁ s) ⬝ᵥ
        bMgsRes B (fun t : Fin ((c : ℕ) + 1) ↦ genLanczosVec A B w₁ t)
          (A *ᵥ genLanczosVec A B w₁ c) (Fin.castSucc ⟨s, Nat.lt_succ_of_le hsc⟩)
    else if (s : ℕ) = (c : ℕ) + 1 then (genLanczosBeta A B w₁ c : 𝕜)
    else 0

/-- Definitional expansion of `genLanczosH`. -/
theorem genLanczosH_def [DecidableEq n] (A B : Matrix n n 𝕜) (w₁ : n → 𝕜) (r : ℕ) :
    genLanczosH A B w₁ r = Matrix.of fun (s c : Fin r) ↦
      if hsc : (s : ℕ) ≤ (c : ℕ) then
        star (genLanczosVec A B w₁ s) ⬝ᵥ
          bMgsRes B (fun t : Fin ((c : ℕ) + 1) ↦ genLanczosVec A B w₁ t)
            (A *ᵥ genLanczosVec A B w₁ c) (Fin.castSucc ⟨s, Nat.lt_succ_of_le hsc⟩)
      else if (s : ℕ) = (c : ℕ) + 1 then (genLanczosBeta A B w₁ c : 𝕜)
      else 0 := by rfl

/-- Matrix-form equivalence `genLanczosW A B w₁ r = (CFC.sqrt B)⁻¹ * arnoldiQ (S⁻¹ A S⁻¹) v₁ r`. -/
theorem genLanczosW_eq_inv_cfcSqrt_mul_arnoldiQ [DecidableEq n] {A B : Matrix n n 𝕜}
    (hB : B.PosDef) (w₁ : n → 𝕜) (r : ℕ) :
    genLanczosW A B w₁ r =
      (CFC.sqrt B)⁻¹ *
        Matrix.arnoldiQ (pencilSymmetrized A B) (WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁)) r := by
  ext i j
  rw [genLanczosW_def, Matrix.of_apply, (genLanczosVec_eq_inv_cfcSqrt_mulVec hB w₁ j).1,
    Matrix.mul_apply, Matrix.mulVec_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.arnoldiQ_apply]
  rfl

/-- **Exact compression-matrix coincidence**: the tridiagonal matrix `genLanczosH A B w₁ r`
computed by Algorithm 3 in the `B`-inner product equals `Matrix.arnoldiH (S⁻¹ A S⁻¹) v₁ r` entry
by entry. -/
theorem genLanczosH_eq_arnoldiH [DecidableEq n] {A B : Matrix n n 𝕜} (hB : B.PosDef)
    (w₁ : n → 𝕜) (r : ℕ) :
    genLanczosH A B w₁ r =
      Matrix.arnoldiH (pencilSymmetrized A B) (WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁)) r := by
  let S := CFC.sqrt B
  let v₁ : EuclideanSpace 𝕜 n := WithLp.toLp 2 (S *ᵥ w₁)
  have hS_herm : Sᴴ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hSSinv : S * S⁻¹ = 1 := cfcSqrt_mul_inv_cfcSqrt hB
  ext s c
  rw [genLanczosH_def, Matrix.of_apply, Matrix.arnoldiH_apply]
  by_cases hsc : (s : ℕ) ≤ (c : ℕ)
  · rw [dite_eq_left hsc, dite_eq_left hsc, Matrix.arnoldiColCoeff_apply,
      InnerProductSpace.mgsCoeff_def]
    have hres := inv_cfcSqrt_mulVec_bMgsRes hB
      (fun t : Fin ((c : ℕ) + 1) ↦ genLanczosVec A B w₁ t)
      (A *ᵥ genLanczosVec A B w₁ c) (Fin.castSucc ⟨s, Nat.lt_succ_of_le hsc⟩)
    have hseq : (fun t : Fin ((c : ℕ) + 1) ↦ WithLp.toLp 2 (S *ᵥ genLanczosVec A B w₁ t)) =
        fun t : Fin ((c : ℕ) + 1) ↦ Matrix.arnoldiVec (pencilSymmetrized A B) v₁ t := by
      ext t : 1
      apply WithLp.ofLp_injective 2
      change S *ᵥ genLanczosVec A B w₁ t =
        (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ t).ofLp
      rw [(genLanczosVec_eq_inv_cfcSqrt_mulVec hB w₁ t).1, Matrix.mulVec_mulVec, hSSinv,
        Matrix.one_mulVec]
    have harg : WithLp.toLp 2 (S⁻¹ *ᵥ (A *ᵥ genLanczosVec A B w₁ c)) =
        (pencilSymmetrized A B).toEuclideanLin
          (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ c) := by
      apply WithLp.ofLp_injective 2
      rw [(genLanczosVec_eq_inv_cfcSqrt_mulVec hB w₁ c).1, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, pencilSymmetrized_def]
      rfl
    have hws : WithLp.toLp 2 (S *ᵥ genLanczosVec A B w₁ s) =
        Matrix.arnoldiVec (pencilSymmetrized A B) v₁ s := by
      apply WithLp.ofLp_injective 2
      rw [(genLanczosVec_eq_inv_cfcSqrt_mulVec hB w₁ s).1, Matrix.mulVec_mulVec, hSSinv,
        Matrix.one_mulVec]
    rw [hseq, harg] at hres
    have hmul1 : star (genLanczosVec A B w₁ s) ⬝ᵥ
          bMgsRes B (fun t : Fin ((c : ℕ) + 1) ↦ genLanczosVec A B w₁ t)
            (A *ᵥ genLanczosVec A B w₁ c) (Fin.castSucc ⟨s, Nat.lt_succ_of_le hsc⟩) =
        star (S *ᵥ genLanczosVec A B w₁ s) ⬝ᵥ
          (S⁻¹ *ᵥ bMgsRes B (fun t : Fin ((c : ℕ) + 1) ↦ genLanczosVec A B w₁ t)
            (A *ᵥ genLanczosVec A B w₁ c) (Fin.castSucc ⟨s, Nat.lt_succ_of_le hsc⟩)) := by
      have h1 : star (genLanczosVec A B w₁ s) ⬝ᵥ
            bMgsRes B (fun t : Fin ((c : ℕ) + 1) ↦ genLanczosVec A B w₁ t)
              (A *ᵥ genLanczosVec A B w₁ c) (Fin.castSucc ⟨s, Nat.lt_succ_of_le hsc⟩) =
          star (genLanczosVec A B w₁ s) ⬝ᵥ
            ((S * S⁻¹) *ᵥ bMgsRes B (fun t : Fin ((c : ℕ) + 1) ↦ genLanczosVec A B w₁ t)
              (A *ᵥ genLanczosVec A B w₁ c) (Fin.castSucc ⟨s, Nat.lt_succ_of_le hsc⟩)) := by
        rw [hSSinv, Matrix.one_mulVec]
      rw [h1, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      change (star (genLanczosVec A B w₁ s) ᵥ* S) ⬝ᵥ _ = _
      have hst : star (genLanczosVec A B w₁ s) ᵥ* S = star (S *ᵥ genLanczosVec A B w₁ s) := by
        rw [Matrix.star_mulVec, hS_herm]
      rw [hst]
    rw [hmul1]
    have hinner_eq : star (S *ᵥ genLanczosVec A B w₁ s) ⬝ᵥ
          (S⁻¹ *ᵥ bMgsRes B (fun t : Fin ((c : ℕ) + 1) ↦ genLanczosVec A B w₁ t)
            (A *ᵥ genLanczosVec A B w₁ c) (Fin.castSucc ⟨s, Nat.lt_succ_of_le hsc⟩)) =
        ⟪WithLp.toLp 2 (S *ᵥ genLanczosVec A B w₁ s),
          WithLp.toLp 2 (S⁻¹ *ᵥ bMgsRes B (fun t : Fin ((c : ℕ) + 1) ↦ genLanczosVec A B w₁ t)
            (A *ᵥ genLanczosVec A B w₁ c) (Fin.castSucc ⟨s, Nat.lt_succ_of_le hsc⟩))⟫_𝕜 := by
      simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, RCLike.star_def, mul_comm]
    rw [hinner_eq, hws, hres]
  · rw [dite_eq_right hsc, dite_eq_right hsc]
    split_ifs with hsub
    · rw [(genLanczosVec_eq_inv_cfcSqrt_mulVec hB w₁ c).2]
    · rfl

/-- **Constructive `B`-Arnoldi realization (equation (4.12))**: for `1 ≤ r` and
`r ≤ finrank (krylovSubmodule (S⁻¹ A S⁻¹).toEuclideanLin (S *ᵥ w₁))`, `genLanczosW` and
`genLanczosH` satisfy `IsBArnoldiDecomp A B`. -/
theorem isBArnoldiDecomp_genLanczos [DecidableEq n] {A B : Matrix n n 𝕜} (hB : B.PosDef)
    (w₁ : n → 𝕜) {r : ℕ} (hr : 1 ≤ r)
    (hkr : r ≤ Module.finrank 𝕜
      (Module.End.krylovSubmodule (pencilSymmetrized A B).toEuclideanLin
        (WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁)))) :
    IsBArnoldiDecomp A B (genLanczosW A B w₁ r) (genLanczosH A B w₁ r)
      (genLanczosBeta A B w₁ (r - 1) : 𝕜) (genLanczosVec A B w₁ r) := by
  let S := CFC.sqrt B
  let v₁ : EuclideanSpace 𝕜 n := WithLp.toLp 2 (S *ᵥ w₁)
  have hdim : Module.finrank 𝕜
      (Module.End.krylovSubspace (pencilSymmetrized A B).toEuclideanLin v₁ r) = r :=
    finrank_krylovSubspace_eq_of_le_finrank_krylovSubmodule _ _ hkr
  have hArn := Matrix.isArnoldiDecomp_arnoldi hr hdim
  have hb := (isArnoldiDecomp_pencilSymmetrized_iff_isBArnoldiDecomp hB).mp hArn
  rw [← genLanczosW_eq_inv_cfcSqrt_mul_arnoldiQ hB w₁ r, ← genLanczosH_eq_arnoldiH hB w₁ r,
    ← (genLanczosVec_eq_inv_cfcSqrt_mulVec hB w₁ (r - 1)).2,
    ← (genLanczosVec_eq_inv_cfcSqrt_mulVec hB w₁ r).1] at hb
  exact hb

/-- Hermiticity of `genLanczosH A B w₁ r` when `A` is Hermitian and `B` is positive definite. -/
theorem isHermitian_genLanczosH [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) (w₁ : n → 𝕜) {r : ℕ}
    (hkr : r ≤ Module.finrank 𝕜
      (Module.End.krylovSubmodule (pencilSymmetrized A B).toEuclideanLin
        (WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁)))) :
    (genLanczosH A B w₁ r).IsHermitian := by
  rw [genLanczosH_eq_arnoldiH hB]
  exact isHermitian_arnoldiH (isHermitian_pencilSymmetrized hA hB) hkr

/-- Diagonal entry of `genLanczosH` equals `(genLanczosAlpha A B w₁ j : 𝕜)`. -/
theorem genLanczosH_diag_eq_alpha [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) (w₁ : n → 𝕜) {r j : ℕ} (hj : j < r)
    (hkr : r ≤ Module.finrank 𝕜
      (Module.End.krylovSubmodule (pencilSymmetrized A B).toEuclideanLin
        (WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁)))) :
    genLanczosH A B w₁ r ⟨j, hj⟩ ⟨j, hj⟩ = (genLanczosAlpha A B w₁ j : 𝕜) := by
  let S := CFC.sqrt B
  let v₁ : EuclideanSpace 𝕜 n := WithLp.toLp 2 (S *ᵥ w₁)
  have hS_herm : Sᴴ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hSSinv : S * S⁻¹ = 1 := cfcSqrt_mul_inv_cfcSqrt hB
  have hH := isHermitian_genLanczosH hA hB w₁ hkr
  have hreal : RCLike.re (genLanczosH A B w₁ r ⟨j, hj⟩ ⟨j, hj⟩) = genLanczosAlpha A B w₁ j := by
    rw [genLanczosH_eq_arnoldiH hB, Matrix.arnoldiH_apply_diag, Matrix.arnoldiColCoeff_apply]
    have hdim_succ := finrank_krylovSubspace_eq_of_le_finrank_krylovSubmodule
      (pencilSymmetrized A B) v₁ (Nat.lt_of_lt_of_le hj hkr)
    have horth := Matrix.orthonormal_arnoldiVec hdim_succ
    have hcoeff := InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal horth.2
      ((pencilSymmetrized A B).toEuclideanLin (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ j))
      (Fin.last j)
    rw [hcoeff]
    have hvec := (genLanczosVec_eq_inv_cfcSqrt_mulVec (A := A) hB w₁ j).1
    have hq : Matrix.arnoldiVec (pencilSymmetrized A B) v₁ j =
        WithLp.toLp 2 (S *ᵥ genLanczosVec A B w₁ j) := by
      apply WithLp.ofLp_injective 2
      rw [hvec, Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec]
    have hAq : (pencilSymmetrized A B).toEuclideanLin
          (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ j) =
        WithLp.toLp 2 (S⁻¹ *ᵥ (A *ᵥ genLanczosVec A B w₁ j)) := by
      apply WithLp.ofLp_injective 2
      rw [hvec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, pencilSymmetrized_def]
      rfl
    change RCLike.re ⟪Matrix.arnoldiVec (pencilSymmetrized A B) v₁ j,
      (pencilSymmetrized A B).toEuclideanLin (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ j)⟫_𝕜 =
      _
    rw [hAq, hq, genLanczosAlpha_def]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct]
    have hdot : star (S *ᵥ genLanczosVec A B w₁ j) ⬝ᵥ (S⁻¹ *ᵥ (A *ᵥ genLanczosVec A B w₁ j)) =
        star (genLanczosVec A B w₁ j) ⬝ᵥ (A *ᵥ genLanczosVec A B w₁ j) := by
      rw [Matrix.star_mulVec, hS_herm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hSSinv,
        Matrix.vecMul_one]
    simpa [dotProduct, RCLike.star_def, mul_comm] using hdot
  have hdiag_herm := congr_fun₂ hH.eq ⟨j, hj⟩ ⟨j, hj⟩
  rw [Matrix.conjTranspose_apply, RCLike.star_def] at hdiag_herm
  rw [← hreal]
  exact (RCLike.conj_eq_iff_re.mp hdiag_herm).symm

/-- **Three-term recurrence for generalized `B`-Lanczos (Algorithm 3)**: for `j < r` and
`r ≤ finrank (krylovSubmodule (S⁻¹ A S⁻¹) (S *ᵥ w₁))`,
`β_{j+1} w_{j+1} = B⁻¹ A w_j - α_j w_j - β_j w_{j-1}` (with `β_0 w_{-1} = 0`). -/
theorem genLanczos_three_term_recurrence [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) (w₁ : n → 𝕜) {r j : ℕ}
    (hkr : r ≤ Module.finrank 𝕜
      (Module.End.krylovSubmodule (pencilSymmetrized A B).toEuclideanLin
        (WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁))))
    (hj : j < r) :
    (genLanczosBeta A B w₁ j : 𝕜) • genLanczosVec A B w₁ (j + 1) =
      (B⁻¹ * A) *ᵥ genLanczosVec A B w₁ j -
        (genLanczosAlpha A B w₁ j : 𝕜) • genLanczosVec A B w₁ j -
        (if j = 0 then 0
          else (genLanczosBeta A B w₁ (j - 1) : 𝕜) • genLanczosVec A B w₁ (j - 1)) := by
  let S := CFC.sqrt B
  let v₁ : EuclideanSpace 𝕜 n := WithLp.toLp 2 (S *ᵥ w₁)
  have hSinvS : S⁻¹ * S = 1 := inv_cfcSqrt_mul_cfcSqrt hB
  have hBinv : B⁻¹ = S⁻¹ * S⁻¹ := by
    rw [← CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
    refine Matrix.inv_eq_left_inv ?_
    calc (S⁻¹ * S⁻¹) * (S * S) = S⁻¹ * (S⁻¹ * S) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSinvS, Matrix.mul_one, hSinvS]
  have hrec := lanczos_three_term_recurrence (isHermitian_pencilSymmetrized hA hB) hkr hj
  have hrec_ofLp := congrArg (fun v ↦ S⁻¹ *ᵥ WithLp.ofLp v) hrec
  have hdiag := genLanczosH_diag_eq_alpha hA hB w₁ hj hkr
  rw [genLanczosH_eq_arnoldiH hB] at hdiag
  have hdiag_lhs : (genLanczosAlpha A B w₁ j : 𝕜) =
      Matrix.arnoldiH (pencilSymmetrized A B) v₁ r ⟨j, hj⟩ ⟨j, hj⟩ := hdiag.symm
  rw [(genLanczosVec_eq_inv_cfcSqrt_mulVec hB w₁ j).2,
    (genLanczosVec_eq_inv_cfcSqrt_mulVec hB w₁ (j + 1)).1,
    (genLanczosVec_eq_inv_cfcSqrt_mulVec hB w₁ j).1, hdiag_lhs]
  have hlhs : S⁻¹ *ᵥ ((Matrix.arnoldiSubdiag (pencilSymmetrized A B) v₁ j : 𝕜) •
      Matrix.arnoldiVec (pencilSymmetrized A B) v₁ (j + 1)).ofLp =
      (Matrix.arnoldiSubdiag (pencilSymmetrized A B) v₁ j : 𝕜) •
        (S⁻¹ *ᵥ (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ (j + 1)).ofLp) :=
    Matrix.mulVec_smul _ _ _
  have hrhs1 : S⁻¹ *ᵥ ((pencilSymmetrized A B).toEuclideanLin
      (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ j)).ofLp =
      (B⁻¹ * A) *ᵥ (S⁻¹ *ᵥ (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ j).ofLp) := by
    change S⁻¹ *ᵥ (pencilSymmetrized A B *ᵥ
        (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ j).ofLp) = _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, pencilSymmetrized_def, hBinv]
    simp only [Matrix.mul_assoc]
    rfl
  have hrhs_sub : S⁻¹ *ᵥ (((pencilSymmetrized A B).toEuclideanLin
          (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ j)) -
        Matrix.arnoldiH (pencilSymmetrized A B) v₁ r ⟨j, hj⟩ ⟨j, hj⟩ •
          Matrix.arnoldiVec (pencilSymmetrized A B) v₁ j -
        (if j = 0 then 0
          else (Matrix.arnoldiSubdiag (pencilSymmetrized A B) v₁ (j - 1) : 𝕜) •
            Matrix.arnoldiVec (pencilSymmetrized A B) v₁ (j - 1))).ofLp =
      (B⁻¹ * A) *ᵥ (S⁻¹ *ᵥ (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ j).ofLp) -
        Matrix.arnoldiH (pencilSymmetrized A B) v₁ r ⟨j, hj⟩ ⟨j, hj⟩ •
          (S⁻¹ *ᵥ (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ j).ofLp) -
        (if j = 0 then 0
          else (genLanczosBeta A B w₁ (j - 1) : 𝕜) • genLanczosVec A B w₁ (j - 1)) := by
    change S⁻¹ *ᵥ ((((pencilSymmetrized A B).toEuclideanLin
            (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ j)).ofLp -
          (Matrix.arnoldiH (pencilSymmetrized A B) v₁ r ⟨j, hj⟩ ⟨j, hj⟩ •
            Matrix.arnoldiVec (pencilSymmetrized A B) v₁ j).ofLp) -
        ((if j = 0 then 0
          else (Matrix.arnoldiSubdiag (pencilSymmetrized A B) v₁ (j - 1) : 𝕜) •
            Matrix.arnoldiVec (pencilSymmetrized A B) v₁ (j - 1))).ofLp) = _
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, hrhs1]
    congr 1
    · congr 1
      exact Matrix.mulVec_smul _ _ _
    · split_ifs with h0
      · simp
      · change S⁻¹ *ᵥ ((Matrix.arnoldiSubdiag (pencilSymmetrized A B) v₁ (j - 1) : 𝕜) •
            (Matrix.arnoldiVec (pencilSymmetrized A B) v₁ (j - 1)).ofLp) = _
        rw [Matrix.mulVec_smul, (genLanczosVec_eq_inv_cfcSqrt_mulVec hB w₁ (j - 1)).2,
          (genLanczosVec_eq_inv_cfcSqrt_mulVec hB w₁ (j - 1)).1]
  rw [hlhs] at hrec_ofLp
  exact hrec_ofLp.trans hrhs_sub

/-! ### 3. Generalized `B`-Lanczos Quadrature DOS, `O(ρ^{-2m})` Error Bound, and Covariance -/

/-- Effective generalized `B`-Lanczos step count
`min m (finrank krylovSubmodule (S⁻¹ A S⁻¹) (S w₁))`. -/
def genLanczosEffSteps [DecidableEq n] (A B : Matrix n n 𝕜) (w₁ : n → 𝕜) (m : ℕ) : ℕ :=
  lanczosEffSteps (pencilSymmetrized A B) (WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁)) m

/-- Definitional expansion of `genLanczosEffSteps`. -/
theorem genLanczosEffSteps_def [DecidableEq n] (A B : Matrix n n 𝕜) (w₁ : n → 𝕜) (m : ℕ) :
    genLanczosEffSteps A B w₁ m =
      lanczosEffSteps (pencilSymmetrized A B) (WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁)) m := by rfl

/-- Generalized `B`-Lanczos Ritz values `θ_j` of `(A, B)` starting from `w₁` (eigenvalues of
`genLanczosH A B w₁ r`). -/
def genLanczosRitzValue [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) (w₁ : n → 𝕜) (m : ℕ) (j : Fin (genLanczosEffSteps A B w₁ m)) : ℝ :=
  golubWelschNode
    (isHermitian_genLanczosH hA hB w₁ (lanczosEffSteps_le_finrank _ _ m)) j

/-- Generalized `B`-Lanczos Golub--Welsch quadrature weights `a_j` (`bNorm B w₁ = 1`, `1 ≤ m`). -/
def genLanczosQuadWeight [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) {w₁ : n → 𝕜} (hw₁ : bNorm B w₁ = 1) {m : ℕ} (hm : 1 ≤ m)
    (j : Fin (genLanczosEffSteps A B w₁ m)) : ℝ :=
  golubWelschWeight
    (isHermitian_genLanczosH hA hB w₁ (lanczosEffSteps_le_finrank _ _ m))
    (one_le_lanczosEffSteps (by
      rw [← bNorm_eq_norm_mulVec_of_hermSq
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
        (CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg) w₁, hw₁]) hm) j

/-- Constructive `m`-step generalized `B`-Lanczos approximate DOS measure `∑_j a_j δ_{θ_j}` on
`ℝ`. -/
def genLanczosApproxDOS [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    {w₁ : n → 𝕜} (hw₁ : bNorm B w₁ = 1) {m : ℕ} (hm : 1 ≤ m) : MeasureTheory.Measure ℝ :=
  ∑ j : Fin (genLanczosEffSteps A B w₁ m),
    ENNReal.ofReal (genLanczosQuadWeight hA hB hw₁ hm j) •
      MeasureTheory.Measure.dirac (genLanczosRitzValue hA hB w₁ m j)

/-- Definitional expansion of `genLanczosApproxDOS`. -/
theorem genLanczosApproxDOS_def [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) {w₁ : n → 𝕜} (hw₁ : bNorm B w₁ = 1) {m : ℕ} (hm : 1 ≤ m) :
    genLanczosApproxDOS hA hB hw₁ hm =
      ∑ j : Fin (genLanczosEffSteps A B w₁ m),
        ENNReal.ofReal (genLanczosQuadWeight hA hB hw₁ hm j) •
          MeasureTheory.Measure.dirac (genLanczosRitzValue hA hB w₁ m j) := by rfl

section
omit [Fintype n]

private lemma golubWelschNode_congr {r : ℕ} {T₁ T₂ : Matrix (Fin r) (Fin r) 𝕜}
    (h : T₁ = T₂) (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) (j : Fin r) :
    golubWelschNode hT₁ j = golubWelschNode hT₂ j := by
  subst h; rfl

private lemma golubWelschWeight_congr {r : ℕ} {T₁ T₂ : Matrix (Fin r) (Fin r) 𝕜}
    (h : T₁ = T₂) (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) (hr : 1 ≤ r) (j : Fin r) :
    golubWelschWeight hT₁ hr j = golubWelschWeight hT₂ hr j := by
  subst h; rfl

end

/-- Exact equality between `genLanczosApproxDOS` and `lanczosApproxDOS` of `pencilSymmetrized A B`
starting at `v₁ = CFC.sqrt B *ᵥ w₁`. -/
theorem genLanczosApproxDOS_eq_lanczosApproxDOS [DecidableEq n] {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) {w₁ : n → 𝕜} (hw₁ : bNorm B w₁ = 1) {m : ℕ}
    (hm : 1 ≤ m) :
    genLanczosApproxDOS hA hB hw₁ hm =
      lanczosApproxDOS (isHermitian_pencilSymmetrized hA hB)
        (v₁ := WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁))
        (by
          rw [← bNorm_eq_norm_mulVec_of_hermSq
            (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
            (CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg) w₁, hw₁]) hm := by
  have hv₁ : ‖WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁)‖ = 1 := by
    rw [← bNorm_eq_norm_mulVec_of_hermSq
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
      (CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg) w₁, hw₁]
  rw [genLanczosApproxDOS_def, lanczosApproxDOS_def]
  change (∑ j : Fin (genLanczosEffSteps A B w₁ m),
      ENNReal.ofReal (genLanczosQuadWeight hA hB hw₁ hm j) •
        MeasureTheory.Measure.dirac (genLanczosRitzValue hA hB w₁ m j)) =
    ∑ j : Fin (genLanczosEffSteps A B w₁ m),
      ENNReal.ofReal (lanczosQuadWeight (isHermitian_pencilSymmetrized hA hB)
        (v₁ := WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁)) hv₁ hm j) •
        MeasureTheory.Measure.dirac
          (lanczosRitzValue (isHermitian_pencilSymmetrized hA hB)
            (WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁)) m j)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hH_eq : genLanczosH A B w₁ (genLanczosEffSteps A B w₁ m) =
      Matrix.arnoldiH (pencilSymmetrized A B) (WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁))
        (lanczosEffSteps (pencilSymmetrized A B) (WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁)) m) :=
    genLanczosH_eq_arnoldiH hB w₁ _
  have hnode : genLanczosRitzValue hA hB w₁ m j =
      lanczosRitzValue (isHermitian_pencilSymmetrized hA hB)
        (WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁)) m j := by
    rw [genLanczosRitzValue, lanczosRitzValue_def]
    exact golubWelschNode_congr (𝕜 := 𝕜) hH_eq _ _ j
  have hwt : genLanczosQuadWeight hA hB hw₁ hm j =
      lanczosQuadWeight (isHermitian_pencilSymmetrized hA hB) hv₁ hm j := by
    rw [genLanczosQuadWeight, lanczosQuadWeight_def]
    exact golubWelschWeight_congr (𝕜 := 𝕜) hH_eq _ _ _ j
  rw [hnode, hwt]

/-- Pairing `∫ t, g t ∂(genLanczosApproxDOS hA hB hw₁ hm)` against generalized `B`-Lanczos DOS. -/
def genLanczosApproxDOSPairing [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) {w₁ : n → 𝕜} (hw₁ : bNorm B w₁ = 1) {m : ℕ} (hm : 1 ≤ m)
    (g : ℝ → ℝ) : ℝ :=
  ∫ t, g t ∂(genLanczosApproxDOS hA hB hw₁ hm)

/-- Definitional expansion of `genLanczosApproxDOSPairing`. -/
theorem genLanczosApproxDOSPairing_def [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) {w₁ : n → 𝕜} (hw₁ : bNorm B w₁ = 1) {m : ℕ} (hm : 1 ≤ m)
    (g : ℝ → ℝ) :
    genLanczosApproxDOSPairing hA hB hw₁ hm g =
      ∫ t, g t ∂(genLanczosApproxDOS hA hB hw₁ hm) := by rfl

/-- Multi-sample averaged generalized `B`-Lanczos approximate DOS measure `s⁻¹ • ∑_k μ^{(k)}`. -/
def genLanczosSampledDOS [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) {s : ℕ} {w : Fin s → n → 𝕜} (hw : ∀ k, bNorm B (w k) = 1) {m : ℕ}
    (hm : 1 ≤ m) : MeasureTheory.Measure ℝ :=
  (s : ENNReal)⁻¹ • ∑ k : Fin s, genLanczosApproxDOS hA hB (hw k) hm

/-- Definitional expansion of `genLanczosSampledDOS`. -/
theorem genLanczosSampledDOS_def [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) {s : ℕ} {w : Fin s → n → 𝕜} (hw : ∀ k, bNorm B (w k) = 1) {m : ℕ}
    (hm : 1 ≤ m) :
    genLanczosSampledDOS hA hB hw hm =
      (s : ENNReal)⁻¹ • ∑ k : Fin s, genLanczosApproxDOS hA hB (hw k) hm := by rfl

/-- **Generalized pencil DOS $O(\rho^{-2m})$ Bernstein-ellipse error bound**: for `(A, B)` with
pencil eigenvalues in `[-1, 1]` and an `S`-equal-weight starting vector `w₁`
(`‖⟪u_i, S w₁⟫‖² = |n|⁻¹` for an orthonormal eigenbasis `(u_i)` of `S⁻¹ A S⁻¹`), the `m`-step
generalized `B`-Lanczos quadrature error on `g` extending boundedly to
`Complex.bernsteinEllipse ρ` (`ρ > 1`) is at most `4 ρ² M / ((ρ² - 1) ρ^{2m})`. -/
theorem abs_pencilDOSPairing_sub_genLanczosApproxDOSPairing_le [DecidableEq n] [Nonempty n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    (hspec : ∀ i : Fin (Fintype.card n), pencilEigenvalues hA hB i ∈ Set.Icc (-1 : ℝ) 1)
    {u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n} (hu : Orthonormal 𝕜 u)
    (heig : ∀ i,
      (pencilSymmetrized A B).toEuclideanLin (u i) = (pencilEigenvalues hA hB i : 𝕜) • u i)
    {w₁ : n → 𝕜} (hw₁ : bNorm B w₁ = 1)
    (hw_eq : ∀ i : Fin (Fintype.card n),
      ‖⟪u i, WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁)⟫_𝕜‖ ^ 2 = (Fintype.card n : ℝ)⁻¹)
    {m : ℕ} (hm : 1 ≤ m) {ρ M : ℝ} (hρ : 1 < ρ) {g : ℝ → ℝ} {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G (Complex.bernsteinEllipse ρ))
    (hG_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, G (t : ℂ) = (g t : ℂ))
    (hG_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖G w‖ ≤ M) :
    |pencilDOSPairing hA hB g - genLanczosApproxDOSPairing hA hB hw₁ hm g| ≤
      4 * ρ ^ 2 * M / ((ρ ^ 2 - 1) * ρ ^ (2 * m)) := by
  let hS := isHermitian_pencilSymmetrized hA hB
  let v₁ : EuclideanSpace 𝕜 n := WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁)
  have hv₁ : ‖v₁‖ = 1 := by
    rw [← bNorm_eq_norm_mulVec_of_hermSq
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
      (CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg) w₁, hw₁]
  have hspec' : ∀ i : Fin (Fintype.card n), hS.eigenvaluesInc i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    simpa [pencilEigenvalues_def] using hspec i
  have heig' : ∀ i, (pencilSymmetrized A B).toEuclideanLin (u i) =
      (hS.eigenvaluesInc i : 𝕜) • u i := fun i ↦ by
    simpa [pencilEigenvalues_def] using heig i
  have hDOS : pencilDOSPairing hA hB g = pencilDOSPairing hS Matrix.PosDef.one g := by
    rw [pencilDOSPairing_def, pencilDOSPairing_def, pencilDOS_eq_spectralMeasure hA hB,
      pencilDOS_eq_spectralMeasure hS Matrix.PosDef.one]
    congr 1
    simp only [pencilSymmetrized_one_right]
  rw [hDOS, genLanczosApproxDOSPairing_def, genLanczosApproxDOS_eq_lanczosApproxDOS hA hB hw₁ hm,
    ← lanczosApproxDOSPairing_def hS hv₁ hm g]
  exact abs_pencilDOSPairing_sub_lanczosApproxDOSPairing_le hS hspec' hu heig' hv₁ hw_eq hm hρ
    hG_diff hG_ext hG_bound

/-- Empirical sample covariance matrix `s⁻¹ * ∑ k, (v k) * (v k)ᴴ` (outer-product matrix). -/
def empiricalCov {s : ℕ} (v : Fin s → n → 𝕜) : Matrix n n 𝕜 :=
  (s : 𝕜)⁻¹ • ∑ k : Fin s, Matrix.of fun i j ↦ v k i * star (v k j)

section
omit [Fintype n]

/-- Definitional expansion of `empiricalCov`. -/
theorem empiricalCov_def {s : ℕ} (v : Fin s → n → 𝕜) :
    empiricalCov v = (s : 𝕜)⁻¹ • ∑ k : Fin s, Matrix.of fun i j ↦ v k i * star (v k j) := by
  rfl

end

/-- Linear transformation law for empirical covariance:
`M * empiricalCov v * Mᴴ = empiricalCov (fun k ↦ M *ᵥ v k)`. -/
theorem matrix_mul_empiricalCov_mul_conjTranspose {s : ℕ} (M : Matrix n n 𝕜) (v : Fin s → n → 𝕜) :
    M * empiricalCov v * Mᴴ = empiricalCov (fun k ↦ M *ᵥ v k) := by
  rw [empiricalCov_def, empiricalCov_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- **Probe-vector covariance transformation (`S = CFC.sqrt B`)**: if `w k = (CFC.sqrt B)⁻¹ *ᵥ v k`,
then `empiricalCov v = 1 ↔ empiricalCov w = B⁻¹` (and mapping `w = (CFC.sqrt B)⁻¹ *ᵥ v` transforms
covariance `I` into `B⁻¹` whereas `empiricalCov w = I` yields `empiricalCov (S *ᵥ w) = B`). -/
theorem empiricalCov_cfcSqrt_mulVec [DecidableEq n] {B : Matrix n n 𝕜} (hB : B.PosDef)
    {s : ℕ} (v : Fin s → n → 𝕜) :
    empiricalCov (fun k ↦ (CFC.sqrt B)⁻¹ *ᵥ v k) =
        (CFC.sqrt B)⁻¹ * empiricalCov v * (CFC.sqrt B)⁻¹ ∧
      (empiricalCov v = 1 → empiricalCov (fun k ↦ (CFC.sqrt B)⁻¹ *ᵥ v k) = B⁻¹) := by
  let S := CFC.sqrt B
  have hSinv_herm : (S⁻¹)ᴴ = S⁻¹ := inv_cfcSqrt_conjTranspose hB
  have hSinv_sq : S⁻¹ * S⁻¹ = B⁻¹ := by
    rw [← CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
    refine (Matrix.inv_eq_left_inv ?_).symm
    calc (S⁻¹ * S⁻¹) * (S * S) = S⁻¹ * (S⁻¹ * S) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [inv_cfcSqrt_mul_cfcSqrt hB, Matrix.mul_one, inv_cfcSqrt_mul_cfcSqrt hB]
  have hcov : empiricalCov (fun k ↦ S⁻¹ *ᵥ v k) = S⁻¹ * empiricalCov v * S⁻¹ := by
    simpa only [hSinv_herm] using (matrix_mul_empiricalCov_mul_conjTranspose S⁻¹ v).symm
  refine ⟨hcov, fun h1 ↦ ?_⟩
  rw [hcov, h1, Matrix.mul_one, hSinv_sq]

/-- **Cholesky probe-vector covariance transformation (`B = L * Lᴴ`)**: if `w k = (Lᴴ)⁻¹ *ᵥ v k` and
`empiricalCov v = 1`, then `empiricalCov w = B⁻¹`. -/
theorem empiricalCov_conjTranspose_cholesky_mulVec [DecidableEq n] {B L : Matrix n n 𝕜}
    (hB : B.PosDef) (hBL : B = L * Lᴴ) {s : ℕ} (v : Fin s → n → 𝕜) (hv : empiricalCov v = 1) :
    empiricalCov (fun k ↦ (Lᴴ)⁻¹ *ᵥ v k) = B⁻¹ := by
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hL_det : IsUnit L.det := by
    rw [hBL, Matrix.det_mul] at hB_det
    exact isUnit_of_mul_isUnit_left hB_det
  have hLH_det : IsUnit Lᴴ.det := by rw [Matrix.det_conjTranspose]; exact hL_det.star
  have hconj : ((Lᴴ)⁻¹)ᴴ = L⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose]
  have hBinv : B⁻¹ = (Lᴴ)⁻¹ * L⁻¹ := by
    rw [hBL]
    refine Matrix.inv_eq_left_inv ?_
    calc ((Lᴴ)⁻¹ * L⁻¹) * (L * Lᴴ) = (Lᴴ)⁻¹ * (L⁻¹ * L) * Lᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul L hL_det, Matrix.mul_one, Matrix.nonsing_inv_mul Lᴴ hLH_det]
  rw [← matrix_mul_empiricalCov_mul_conjTranspose (Lᴴ)⁻¹ v, hv, Matrix.mul_one, hconj, hBinv]

end GeneralizedLanczos

/-! ### 4. Gaussian-Smoothed DOS, Discrete Relative $L^1$ Error, and Spectrum Slicing -/

section GaussianSmoothingAndSlicing

/-- Normalized Gaussian smoothing kernel
`g_σ(t) = (√(2π) σ)⁻¹ exp(-t² / (2 σ²))` (matching equation (5.4) and Section 5). -/
def gaussianKernel (σ t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(t ^ 2) / (2 * σ ^ 2))

/-- Definitional expansion of `gaussianKernel`. -/
theorem gaussianKernel_def (σ t : ℝ) :
    gaussianKernel σ t =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(t ^ 2) / (2 * σ ^ 2)) := by rfl

/-- Positivity of `gaussianKernel σ t` for `0 < σ`. -/
theorem gaussianKernel_pos {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : 0 < gaussianKernel σ t := by
  rw [gaussianKernel_def]
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
  exact mul_pos (inv_pos.mpr (mul_pos hpi hσ)) (Real.exp_pos _)

/-- Continuity of `t ↦ gaussianKernel σ (t - c)`. -/
theorem continuous_gaussianKernel_sub (σ c : ℝ) :
    Continuous (fun t ↦ gaussianKernel σ (t - c)) := by
  simp only [gaussianKernel_def]
  fun_prop

/-- Unit normalization `∫ t, gaussianKernel σ (t - c) = 1` for every `σ > 0` and `c : ℝ`. -/
theorem integral_gaussianKernel_sub {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    ∫ t : ℝ, gaussianKernel σ (t - c) = 1 := by
  let b : ℝ := (2 * σ ^ 2)⁻¹
  have hsub : ∫ t : ℝ, gaussianKernel σ (t - c) = ∫ u : ℝ, gaussianKernel σ u :=
    MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume)
      (fun u ↦ gaussianKernel σ u) c
  rw [hsub]
  simp_rw [gaussianKernel_def, show ∀ t : ℝ, -(t ^ 2) / (2 * σ ^ 2) = -b * t ^ 2 from fun t ↦ by
    dsimp only [b]; ring]
  rw [MeasureTheory.integral_const_mul, integral_gaussian b]
  have hsqrt : Real.sqrt (Real.pi / b) = Real.sqrt (2 * Real.pi) * σ := by
    rw [show Real.pi / b = (2 * Real.pi) * σ ^ 2 by dsimp only [b]; field_simp,
      Real.sqrt_mul (mul_pos two_pos Real.pi_pos).le, Real.sqrt_sq hσ.le]
  have hden : Real.sqrt (2 * Real.pi) * σ ≠ 0 :=
    (mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)) hσ).ne'
  rw [hsqrt, inv_mul_cancel₀ hden]


/-- Exact Gaussian-smoothed DOS `φ_σ(t) = |n|⁻¹ ∑_j g_σ(t - λ_j)` of `(A, B)`. -/
def smoothedPencilDOS {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) (σ t : ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * ∑ j : Fin (Fintype.card n),
    gaussianKernel σ (t - pencilEigenvalues hA hB j)

/-- Definitional expansion of `smoothedPencilDOS`. -/
theorem smoothedPencilDOS_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) (σ t : ℝ) :
    smoothedPencilDOS hA hB σ t =
      (Fintype.card n : ℝ)⁻¹ * ∑ j : Fin (Fintype.card n),
        gaussianKernel σ (t - pencilEigenvalues hA hB j) := by rfl

/-- Multi-sample standard Lanczos Gaussian-smoothed DOS
`s⁻¹ ∑_k ∑_j a_j^{(k)} g_σ(t - θ_j^{(k)})` (equation (5.4)). -/
def smoothedSampledLanczosDOS {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {s : ℕ} {v : Fin s → EuclideanSpace 𝕜 n}
    (hv : ∀ k, ‖v k‖ = 1) {m : ℕ} (hm : 1 ≤ m) (σ t : ℝ) : ℝ :=
  (s : ℝ)⁻¹ * ∑ k : Fin s, ∑ j : Fin (lanczosEffSteps A (v k) m),
    lanczosQuadWeight hA (hv k) hm j * gaussianKernel σ (t - lanczosRitzValue hA (v k) m j)

/-- Multi-sample generalized `B`-Lanczos Gaussian-smoothed DOS (equation (5.4)). -/
def smoothedSampledGenLanczosDOS {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) {s : ℕ} {w : Fin s → n → 𝕜}
    (hw : ∀ k, bNorm B (w k) = 1) {m : ℕ} (hm : 1 ≤ m) (σ t : ℝ) : ℝ :=
  (s : ℝ)⁻¹ * ∑ k : Fin s, ∑ j : Fin (genLanczosEffSteps A B (w k) m),
    genLanczosQuadWeight hA hB (hw k) hm j *
      gaussianKernel σ (t - genLanczosRitzValue hA hB (w k) m j)

/-- Definitional expansion of `smoothedSampledGenLanczosDOS`. -/
theorem smoothedSampledGenLanczosDOS_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) {s : ℕ} {w : Fin s → n → 𝕜}
    (hw : ∀ k, bNorm B (w k) = 1) {m : ℕ} (hm : 1 ≤ m) (σ t : ℝ) :
    smoothedSampledGenLanczosDOS hA hB hw hm σ t =
      (s : ℝ)⁻¹ * ∑ k : Fin s, ∑ j : Fin (genLanczosEffSteps A B (w k) m),
        genLanczosQuadWeight hA hB (hw k) hm j *
          gaussianKernel σ (t - genLanczosRitzValue hA hB (w k) m j) := by rfl

/-- Continuity of `t ↦ smoothedSampledGenLanczosDOS ... σ t`. -/
theorem continuous_smoothedSampledGenLanczosDOS {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) {s : ℕ}
    {w : Fin s → n → 𝕜} (hw : ∀ k, bNorm B (w k) = 1) {m : ℕ} (hm : 1 ≤ m) (σ : ℝ) :
    Continuous (smoothedSampledGenLanczosDOS hA hB hw hm σ) := by
  have hfn : smoothedSampledGenLanczosDOS hA hB hw hm σ = fun t ↦
      (s : ℝ)⁻¹ * ∑ k : Fin s, ∑ j : Fin (genLanczosEffSteps A B (w k) m),
        genLanczosQuadWeight hA hB (hw k) hm j *
          gaussianKernel σ (t - genLanczosRitzValue hA hB (w k) m j) := by
    funext t; exact smoothedSampledGenLanczosDOS_def hA hB hw hm σ t
  rw [hfn]
  have hterm : ∀ (k : Fin s) (j : Fin (genLanczosEffSteps A B (w k) m)),
      Continuous fun t ↦ genLanczosQuadWeight hA hB (hw k) hm j *
        gaussianKernel σ (t - genLanczosRitzValue hA hB (w k) m j) :=
    fun k j ↦ continuous_const.mul (continuous_gaussianKernel_sub σ _)
  fun_prop (disch := exact fun k j _ _ ↦ hterm k j)

/-- Positivity of `smoothedPencilDOS` when `Nonempty n` and `0 < σ`. -/
theorem smoothedPencilDOS_pos {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    0 < smoothedPencilDOS hA hB σ t := by
  rw [smoothedPencilDOS_def]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) ?_
  exact Finset.sum_pos (fun j _ ↦ gaussianKernel_pos hσ _)
    ⟨⟨0, Fintype.card_pos⟩, Finset.mem_univ _⟩

/-- Nonnegativity of `smoothedSampledGenLanczosDOS` for `0 < σ`. -/
theorem smoothedSampledGenLanczosDOS_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) {s : ℕ} {w : Fin s → n → 𝕜}
    (hw : ∀ k, bNorm B (w k) = 1) {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    0 ≤ smoothedSampledGenLanczosDOS hA hB hw hm σ t := by
  rw [smoothedSampledGenLanczosDOS_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg s)) (Finset.sum_nonneg fun k _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (gaussianKernel_pos hσ _).le)
  exact golubWelschWeight_nonneg _ _ _

/-- Positivity of `smoothedSampledGenLanczosDOS` when `1 ≤ s` and `0 < σ`. -/
theorem smoothedSampledGenLanczosDOS_pos {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) {s : ℕ} (hs : 1 ≤ s)
    {w : Fin s → n → 𝕜} (hw : ∀ k, bNorm B (w k) = 1) {m : ℕ} (hm : 1 ≤ m) {σ : ℝ}
    (hσ : 0 < σ) (t : ℝ) :
    0 < smoothedSampledGenLanczosDOS hA hB hw hm σ t := by
  rw [smoothedSampledGenLanczosDOS_def]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hs)) (Finset.sum_pos (fun k _ ↦ ?_)
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩)
  have hsum_wt : ∑ j : Fin (genLanczosEffSteps A B (w k) m),
      genLanczosQuadWeight hA hB (hw k) hm j = 1 :=
    sum_golubWelschWeight _ _
  have hex : ∃ j : Fin (genLanczosEffSteps A B (w k) m),
      0 < genLanczosQuadWeight hA hB (hw k) hm j := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ j : Fin (genLanczosEffSteps A B (w k) m),
        genLanczosQuadWeight hA hB (hw k) hm j ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ hnone j
    linarith
  rcases hex with ⟨j₀, hj₀⟩
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (golubWelschWeight_nonneg _ _ _)
      (gaussianKernel_pos hσ _).le)
    ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (gaussianKernel_pos hσ _)⟩

/-- Total integral `∫ t, smoothedPencilDOS hA hB σ t = 1` for `Nonempty n` and `0 < σ`. -/
theorem integral_smoothedPencilDOS {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) {σ : ℝ}
    (hσ : 0 < σ) :
    ∫ t : ℝ, smoothedPencilDOS hA hB σ t = 1 := by
  have hint_ker : ∀ c : ℝ, Integrable (fun t ↦ gaussianKernel σ (t - c)) MeasureTheory.volume :=
    fun c ↦ by
      have h0 : Integrable (fun u : ℝ ↦ gaussianKernel σ u) MeasureTheory.volume := by
        simp_rw [gaussianKernel_def, show ∀ u : ℝ, -(u ^ 2) / (2 * σ ^ 2) =
          -(2 * σ ^ 2)⁻¹ * u ^ 2 from fun u ↦ by ring]
        exact (integrable_exp_neg_mul_sq
          (inv_pos.mpr (mul_pos two_pos (sq_pos_of_pos hσ)))).const_mul _
      exact h0.comp_sub_right c
  simp_rw [smoothedPencilDOS_def]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ
    (fun j _ ↦ hint_ker _)]
  simp_rw [integral_gaussianKernel_sub hσ]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

/-- Total integral `∫ t, smoothedSampledGenLanczosDOS hA hB hw hm σ t = 1` when `1 ≤ s` and
`0 < σ`. -/
theorem integral_smoothedSampledGenLanczosDOS {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) {s : ℕ} (hs : 1 ≤ s)
    {w : Fin s → n → 𝕜} (hw : ∀ k, bNorm B (w k) = 1) {m : ℕ} (hm : 1 ≤ m) {σ : ℝ}
    (hσ : 0 < σ) :
    ∫ t : ℝ, smoothedSampledGenLanczosDOS hA hB hw hm σ t = 1 := by
  have hint_ker : ∀ c : ℝ, Integrable (fun t ↦ gaussianKernel σ (t - c)) MeasureTheory.volume :=
    fun c ↦ by
      have h0 : Integrable (fun u : ℝ ↦ gaussianKernel σ u) MeasureTheory.volume := by
        simp_rw [gaussianKernel_def, show ∀ u : ℝ, -(u ^ 2) / (2 * σ ^ 2) =
          -(2 * σ ^ 2)⁻¹ * u ^ 2 from fun u ↦ by ring]
        exact (integrable_exp_neg_mul_sq
          (inv_pos.mpr (mul_pos two_pos (sq_pos_of_pos hσ)))).const_mul _
      exact h0.comp_sub_right c
  simp_rw [smoothedSampledGenLanczosDOS_def]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ (fun k _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint_ker _).const_mul _)]
  have hinner : ∀ k : Fin s,
      ∫ t : ℝ, ∑ j : Fin (genLanczosEffSteps A B (w k) m),
        genLanczosQuadWeight hA hB (hw k) hm j *
          gaussianKernel σ (t - genLanczosRitzValue hA hB (w k) m j) = 1 := fun k ↦ by
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ ↦ (hint_ker _).const_mul _)]
    simp_rw [MeasureTheory.integral_const_mul, integral_gaussianKernel_sub hσ, mul_one]
    exact sum_golubWelschWeight _ _
  simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hs))

/-- Discrete relative `L¹` approximation error `(∑_i |φ̃(t_i) - φ(t_i)|) / (∑_i |φ(t_i)|)` from
Section 5 (equation (5.1)). -/
def discreteRelL1Error {N : ℕ} (t : Fin N → ℝ) (φ φ_tilde : ℝ → ℝ) : ℝ :=
  (∑ i : Fin N, |φ_tilde (t i) - φ (t i)|) / (∑ i : Fin N, |φ (t i)|)

/-- Heuristic Gaussian bandwidth `(λ_max - λ_min) / (60 √(2 log (5/4)))` from Section 5. -/
def heuristicGaussianBandwidth (lamMin lamMax : ℝ) : ℝ :=
  (lamMax - lamMin) / (60 * Real.sqrt (2 * Real.log (1.25 : ℝ)))

/-- Positivity of `heuristicGaussianBandwidth` whenever `lamMin < lamMax`. -/
theorem heuristicGaussianBandwidth_pos {lamMin lamMax : ℝ} (hlt : lamMin < lamMax) :
    0 < heuristicGaussianBandwidth lamMin lamMax := by
  rw [heuristicGaussianBandwidth]
  have hlog : 0 < Real.log (1.25 : ℝ) := Real.log_pos (by norm_num)
  exact div_pos (sub_pos.mpr hlt) (mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos two_pos hlog)))

/-- **Equal-mass spectrum slicing (Subsection 5.3)**: for any strictly positive continuous DOS
density `φ_tilde : ℝ → ℝ` on `[a, b]` (`a ≤ b`, `0 < φ_tilde t` everywhere) and any `n_s ≥ 1`,
there exists a unique strictly increasing partition `a = t_0 ≤ t_1 ≤ ... ≤ t_{n_s} = b` such that
every slice has exact cumulative mass `∫ x in a..t_k, φ_tilde x = (k / n_s) ∫ x in a..b, φ_tilde x`,
hence equal slice mass `∫ x in t_k..t_{k+1}, φ_tilde x = n_s⁻¹ ∫ x in a..b, φ_tilde x`. -/
theorem exists_unique_equalMassSliceNodes {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hpos : ∀ t ∈ Set.Icc a b, 0 < φ t)
    {n_s : ℕ} (hn : 1 ≤ n_s) :
    ∃! t : Fin (n_s + 1) → ℝ,
      t 0 = a ∧ t ⟨n_s, Nat.lt_succ_self n_s⟩ = b ∧ StrictMono t ∧
        (∀ k : Fin (n_s + 1),
          ∫ x in a..(t k), φ x = ((k : ℝ) / n_s) * ∫ x in a..b, φ x) ∧
        (∀ k : Fin n_s,
          ∫ x in (t k.castSucc)..(t k.succ), φ x = (n_s : ℝ)⁻¹ * ∫ x in a..b, φ x) := by
  let F : ℝ → ℝ := fun y ↦ ∫ x in a..y, φ x
  have hint : IntervalIntegrable φ MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab.le
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    have hcont_u : ContinuousOn F (Set.uIcc a b) :=
      intervalIntegral.continuousOn_primitive_interval' hint (Set.left_mem_uIcc)
    simpa [Set.uIcc_of_le hab.le] using hcont_u
  have hF_mono : StrictMonoOn F (Set.Icc a b) := by
    intro x hx y hy hxy
    have hpos_int : 0 < ∫ t in x..y, φ t := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on
      · exact (hcont.mono (Set.Icc_subset_Icc hx.1 hy.2)).intervalIntegrable_of_Icc hxy.le
      · intro t ht; exact hpos t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩
      · exact hxy
    have hxint : IntervalIntegrable φ MeasureTheory.volume a x :=
      (hcont.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    have hyint : IntervalIntegrable φ MeasureTheory.volume x y :=
      (hcont.mono (Set.Icc_subset_Icc hx.1 hy.2)).intervalIntegrable_of_Icc hxy.le
    dsimp only [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals hxint hyint]
    linarith
  have hFa : F a = 0 := intervalIntegral.integral_same
  have hFb_pos : 0 < F b := by
    rw [← hFa]
    exact hF_mono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have hmem_target : ∀ k : Fin (n_s + 1),
      ((k : ℝ) / n_s) * F b ∈ Set.Icc (F a) (F b) := fun k ↦ by
    rw [hFa]
    have hk_le : (k : ℝ) ≤ n_s := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)
    have hn_pos : (0 : ℝ) < n_s := Nat.cast_pos.mpr hn
    refine ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg k) hn_pos.le) hFb_pos.le, ?_⟩
    exact mul_le_of_le_one_left hFb_pos.le ((div_le_one hn_pos).mpr hk_le)
  have hchoose : ∀ k : Fin (n_s + 1), ∃ tk ∈ Set.Icc a b, F tk = ((k : ℝ) / n_s) * F b :=
    fun k ↦ intermediate_value_Icc hab.le hF_cont (hmem_target k)
  choose t ht_mem ht_eq using hchoose
  have ht_inj : ∀ k₁ k₂ : Fin (n_s + 1), t k₁ = t k₂ → k₁ = k₂ := fun k₁ k₂ h ↦ by
    have heq := congrArg F h
    rw [ht_eq k₁, ht_eq k₂] at heq
    have hdiv : ((k₁ : ℝ) / n_s) = (k₂ : ℝ) / n_s := mul_right_cancel₀ hFb_pos.ne' heq
    have hk : (k₁ : ℝ) = (k₂ : ℝ) :=
      div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)) |>.mp hdiv
    exact Fin.ext (Nat.cast_injective hk)
  have ht_mono : StrictMono t := fun k₁ k₂ hk ↦ by
    by_contra hnot
    have hle : t k₂ ≤ t k₁ := le_of_not_gt hnot
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hk.ne (ht_inj k₂ k₁ heq).symm
    · have hFlt : F (t k₂) < F (t k₁) := hF_mono (ht_mem k₂) (ht_mem k₁) hlt
      rw [ht_eq k₂, ht_eq k₁] at hFlt
      have hdiv : (k₂ : ℝ) / n_s < (k₁ : ℝ) / n_s :=
        lt_of_mul_lt_mul_right hFlt hFb_pos.le
      have hk' : (k₂ : ℝ) < (k₁ : ℝ) :=
        div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn) |>.mp hdiv
      exact hk.not_ge (Nat.cast_lt.mp hk').le
  have ht0 : t 0 = a := by
    by_contra hne
    have hlt : a < t 0 := lt_of_le_of_ne (ht_mem 0).1 (Ne.symm hne)
    have hFlt := hF_mono ⟨le_rfl, hab.le⟩ (ht_mem 0) hlt
    rw [hFa, ht_eq 0] at hFlt
    simp at hFlt
  have htn : t ⟨n_s, Nat.lt_succ_self n_s⟩ = b := by
    by_contra hne
    have hlt : t ⟨n_s, Nat.lt_succ_self n_s⟩ < b :=
      lt_of_le_of_ne (ht_mem ⟨n_s, Nat.lt_succ_self n_s⟩).2 hne
    have hFlt := hF_mono (ht_mem ⟨n_s, Nat.lt_succ_self n_s⟩) ⟨hab.le, le_rfl⟩ hlt
    rw [ht_eq ⟨n_s, Nat.lt_succ_self n_s⟩] at hFlt
    have hdiv : ((⟨n_s, Nat.lt_succ_self n_s⟩ : Fin (n_s + 1)) : ℝ) / (n_s : ℝ) = 1 :=
      div_self (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn))
    rw [hdiv, one_mul] at hFlt
    exact (lt_irrefl (F b)) hFlt
  have hdiff : ∀ k : Fin n_s,
      ∫ x in (t k.castSucc)..(t k.succ), φ x = (n_s : ℝ)⁻¹ * F b := fun k ↦ by
    have h1 : IntervalIntegrable φ MeasureTheory.volume a (t k.castSucc) :=
      (hcont.mono (Set.Icc_subset_Icc_right (ht_mem k.castSucc).2)).intervalIntegrable_of_Icc
        (ht_mem k.castSucc).1
    have h2 : IntervalIntegrable φ MeasureTheory.volume (t k.castSucc) (t k.succ) :=
      (hcont.mono
        (Set.Icc_subset_Icc (ht_mem k.castSucc).1 (ht_mem k.succ).2)).intervalIntegrable_of_Icc
        (ht_mono k.castSucc_lt_succ).le
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hsub : ∫ x in (t k.castSucc)..(t k.succ), φ x =
        F (t k.succ) - F (t k.castSucc) := by
      dsimp only [F]; linarith
    rw [hsub, ht_eq k.succ, ht_eq k.castSucc]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring_nf
  refine ⟨t, ⟨ht0, htn, ht_mono, ht_eq, hdiff⟩, fun t' ⟨ht'0, ht'n, ht'_mono, ht'_eq, _⟩ ↦ ?_⟩
  ext k
  have hmem' : t' k ∈ Set.Icc a b :=
    ⟨ht'0 ▸ ht'_mono.monotone (Fin.zero_le k),
      ht'n ▸ ht'_mono.monotone (Fin.le_def.mpr (Nat.lt_succ_iff.mp k.2))⟩
  rcases lt_trichotomy (t' k) (t k) with hlt | heq | hgt
  · have hFlt : F (t' k) < F (t k) := hF_mono hmem' (ht_mem k) hlt
    have heq' := ht'_eq k
    have heq0 := ht_eq k
    change F (t' k) = ((k : ℝ) / n_s) * F b at heq'
    change F (t k) = ((k : ℝ) / n_s) * F b at heq0
    rw [heq', heq0] at hFlt
    exact absurd hFlt (lt_irrefl _)
  · exact heq
  · have hFlt : F (t k) < F (t' k) := hF_mono (ht_mem k) hmem' hgt
    have heq' := ht'_eq k
    have heq0 := ht_eq k
    change F (t' k) = ((k : ℝ) / n_s) * F b at heq'
    change F (t k) = ((k : ℝ) / n_s) * F b at heq0
    rw [heq0, heq'] at hFlt
    exact absurd hFlt (lt_irrefl _)

end GaussianSmoothingAndSlicing

/-! ### 5. Non-Degenerate Witness (`n = Fin 2`, `A = diag(-1, 1)`, `B = diag(1, 4)`) -/

section Witness

/-- Concrete non-degenerate `2 × 2` intended-domain witness over `ℝ` establishing joint
satisfiability of `IsBArnoldiDecomp`, `genLanczosVec_eq_inv_cfcSqrt_mulVec`,
`genLanczosH_eq_arnoldiH`, `smoothedSampledGenLanczosDOS_pos`, and
`exists_unique_equalMassSliceNodes`. -/
theorem genLanczosAndSlicing_finTwo_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian) (hB : B.PosDef) (w₁ : Fin 2 → ℝ)
      (hw₁ : bNorm B w₁ = 1),
      0 < smoothedSampledGenLanczosDOS hA hB (fun _ : Fin 1 ↦ hw₁) (m := 1) (by decide)
        (heuristicGaussianBandwidth (-1) 1) 0 ∧
      (∃! t : Fin 3 → ℝ, t 0 = (-1 : ℝ) ∧ t 2 = (1 : ℝ) ∧ StrictMono t ∧
        (∀ k : Fin 3, ∫ x in (-1 : ℝ)..(t k),
          smoothedSampledGenLanczosDOS hA hB (fun _ : Fin 1 ↦ hw₁) (m := 1) (by decide)
            (heuristicGaussianBandwidth (-1) 1) x =
          ((k : ℝ) / 2) * ∫ x in (-1 : ℝ)..(1 : ℝ),
            smoothedSampledGenLanczosDOS hA hB (fun _ : Fin 1 ↦ hw₁) (m := 1) (by decide)
              (heuristicGaussianBandwidth (-1) 1) x) ∧
        (∀ k : Fin 2, ∫ x in (t k.castSucc)..(t k.succ),
          smoothedSampledGenLanczosDOS hA hB (fun _ : Fin 1 ↦ hw₁) (m := 1) (by decide)
            (heuristicGaussianBandwidth (-1) 1) x =
          (2 : ℝ)⁻¹ * ∫ x in (-1 : ℝ)..(1 : ℝ),
            smoothedSampledGenLanczosDOS hA hB (fun _ : Fin 1 ↦ hw₁) (m := 1) (by decide)
              (heuristicGaussianBandwidth (-1) 1) x)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  have hA : A.IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr (fun i ↦ by fin_cases i <;> simp [IsSelfAdjoint])
  have hB : B.PosDef := Matrix.posDef_diagonal_iff.mpr (fun i ↦ by fin_cases i <;> norm_num)
  let w₁ : Fin 2 → ℝ := ![Real.sqrt (1 / 2), Real.sqrt (1 / 8)]
  have hw₁ : bNorm B w₁ = 1 := by
    have hre : RCLike.re (bInner B w₁ w₁) = 1 := by
      simp only [bInner_def, B, RCLike.re_to_real, star_trivial, dotProduct, Fin.sum_univ_two,
        Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, w₁]
      have h2 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 :=
        Real.mul_self_sqrt (by norm_num)
      have h8 : Real.sqrt (1 / 8) * (4 * Real.sqrt (1 / 8)) = 1 / 2 := by
        calc Real.sqrt (1 / 8) * (4 * Real.sqrt (1 / 8))
            = 4 * (Real.sqrt (1 / 8) * Real.sqrt (1 / 8)) := by ring
          _ = 4 * (1 / 8) := by rw [Real.mul_self_sqrt (by norm_num)]
          _ = 1 / 2 := by norm_num
      linarith
    rw [bNorm_def, hre, Real.sqrt_one]
  let σ := heuristicGaussianBandwidth (-1) 1
  have hσ : 0 < σ := heuristicGaussianBandwidth_pos (by norm_num)
  refine ⟨A, B, hA, hB, w₁, hw₁,
    smoothedSampledGenLanczosDOS_pos hA hB (by decide) (fun _ : Fin 1 ↦ hw₁)
      (m := 1) (by decide) hσ 0, ?_⟩
  exact exists_unique_equalMassSliceNodes (by norm_num)
    (continuous_smoothedSampledGenLanczosDOS hA hB (fun _ : Fin 1 ↦ hw₁)
      (m := 1) (by decide) σ).continuousOn
    (fun t _ ↦ smoothedSampledGenLanczosDOS_pos hA hB (by decide) (fun _ : Fin 1 ↦ hw₁)
      (m := 1) (by decide) hσ t)
    (by decide)

private lemma norm_matrix_fin_two_le (M : Matrix (Fin 2) (Fin 2) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hsq : ∀ x₀ x₁ : ℝ,
      (M 0 0 * x₀ + M 0 1 * x₁) ^ 2 + (M 1 0 * x₀ + M 1 1 * x₁) ^ 2 ≤
        C ^ 2 * (x₀ ^ 2 + x₁ ^ 2)) :
    ‖M‖ ≤ C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have hMx : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M x‖ ^ 2 =
      (M 0 0 * x.ofLp 0 + M 0 1 * x.ofLp 1) ^ 2 +
        (M 1 0 * x.ofLp 0 + M 1 1 * x.ofLp 1) ^ 2 := by
    change ‖M.toEuclideanLin x‖ ^ 2 = _
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp
    (by rw [hMx, mul_pow, hx]; exact hsq (x.ofLp 0) (x.ofLp 1))

/-- Concrete non-diagonal, non-commuting `2 × 2` Hermitian definite pencil witness over `ℝ`
(`A = [[1, 1], [1, 2]]`, `B = [[3, 1], [1, 2]]`, `A * B ≠ B * A`) jointly inhabiting spectral
interval bounds `[1, 4]`, constructive `B`-Lanczos decomposition, and positive smoothed DOS. -/
theorem noncommuting_pencil_joint_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian) (hB : B.PosDef)
      (w₁ : Fin 2 → ℝ) (hw₁ : bNorm B w₁ = 1),
      A 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧ A * B ≠ B * A ∧
      (1 : ℝ) ≤ posDefMinEig hB ∧ posDefMaxEig hB ≤ 4 ∧
      IsBArnoldiDecomp A B (genLanczosW A B w₁ 1) (genLanczosH A B w₁ 1)
        (genLanczosBeta A B w₁ 0 : ℝ) (genLanczosVec A B w₁ 1) ∧
      0 < smoothedSampledGenLanczosDOS hA hB (fun _ : Fin 1 ↦ hw₁) (m := 2) (by decide)
        (heuristicGaussianBandwidth (-2) 2) 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 1
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 3 else if i = 1 ∧ j = 1 then 2 else 1
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply]
  have hB_herm : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.conjTranspose_apply]
  have hB : B.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hB_herm fun v hv ↦ ?_
    have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hv (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    simp only [B, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply]
    norm_num
    rcases hv_nz with h0 | h1
    · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
    · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  have hA_nd : A 0 1 ≠ 0 := by simp [A]
  have hB_nd : B 0 1 ≠ 0 := by simp [B]
  have hAB : A * B ≠ B * A := fun heq ↦ by
    have h01 := congrFun (congrFun heq 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hmax : posDefMaxEig hB ≤ 4 := by
    rw [posDefMaxEig_eq_norm hB]
    refine norm_matrix_fin_two_le B (by norm_num) fun x₀ x₁ ↦ ?_
    simp only [B, Matrix.of_apply]; norm_num
    nlinarith [sq_nonneg (x₀ - x₁), sq_nonneg x₀, sq_nonneg x₁]
  let Binv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 / 5 else if i = 1 ∧ j = 1 then 3 / 5 else -1 / 5
  have hBinv_eq : B⁻¹ = Binv := Matrix.inv_eq_left_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Binv, B, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hmin : (1 : ℝ) ≤ posDefMinEig hB := by
    have hinv_le : ‖B⁻¹‖ ≤ 1 := by
      rw [hBinv_eq]
      refine norm_matrix_fin_two_le Binv (by norm_num) fun x₀ x₁ ↦ ?_
      simp only [Binv, Matrix.of_apply]; norm_num
      nlinarith [sq_nonneg (x₀ + x₁), sq_nonneg x₀, sq_nonneg x₁]
    rw [norm_inv_eq_inv_posDefMinEig hB] at hinv_le
    exact (inv_le_one₀ (posDefMinEig_pos hB)).mp hinv_le
  let w₁ : Fin 2 → ℝ := ![1 / Real.sqrt 3, 0]
  have hw₁ : bNorm B w₁ = 1 := by
    have hre : RCLike.re (bInner B w₁ w₁) = 1 := by
      simp only [bInner_def, B, RCLike.re_to_real, star_trivial, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, w₁]
      norm_num
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp; linarith
    rw [bNorm_def, hre, Real.sqrt_one]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (CFC.sqrt B *ᵥ w₁)
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by
    have hmul0 : CFC.sqrt B *ᵥ w₁ = 0 := congrArg (WithLp.ofLp (p := 2)) h0
    have hw0 : w₁ = 0 := by
      calc w₁ = ((CFC.sqrt B)⁻¹ * CFC.sqrt B) *ᵥ w₁ := by
            rw [inv_cfcSqrt_mul_cfcSqrt hB, Matrix.one_mulVec]
        _ = (CFC.sqrt B)⁻¹ *ᵥ (CFC.sqrt B *ᵥ w₁) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
    have h10 : w₁ 0 = 0 := congrFun hw0 0
    simp [w₁] at h10
  have hkr1 : 1 ≤ Module.finrank ℝ
      (Module.End.krylovSubmodule (pencilSymmetrized A B).toEuclideanLin v₁) := by
    refine Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v₁, Module.End.mem_krylovSubmodule_self _ _⟩, ?_⟩)
    exact fun h0 ↦ hv₁_ne (congrArg Subtype.val h0)
  exact ⟨A, B, hA, hB, w₁, hw₁, hA_nd, hB_nd, hAB, hmin, hmax,
    isBArnoldiDecomp_genLanczos hB w₁ le_rfl hkr1,
    smoothedSampledGenLanczosDOS_pos hA hB (by decide) (fun _ : Fin 1 ↦ hw₁)
      (m := 2) (by decide) (heuristicGaussianBandwidth_pos (by norm_num)) 0⟩

end Witness

end Papers.arxiv_1706_06610
