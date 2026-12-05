module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You Gao, Tao Qian, Vladimir Temlyakov,
   Long-fei Cao, "Aspects of 2D-Adaptive Fourier Decompositions", arXiv:1710.09277,
   https://arxiv.org/abs/1710.09277. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Fourier.TakenakaMalmquist
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Discrete 2D-AFD Algorithms, Discrete Fourier Quadrant Decomposition, and Image Metrics

This module formalizes the discrete numerical algorithms of Section II-A (`\label{innp2}`,
eqs. (7)–(13), Algorithm 1 `\label{2dafd}`, Algorithm 2 `\label{realsig}`) and
the Section V image quality indicators (Bhattacharyya distance, MSE, PSNR) of Gao, Qian,
Temlyakov, and Cao, *Aspects of 2D-Adaptive Fourier Decompositions* (`arXiv:1710.09277`).

## Main definitions and results

* `Papers.arxiv_1710_09277.discreteDiskGrid`, `zero_mem_discreteDiskGrid`: the discrete open
  unit-disc parameter mesh $\widetilde{\mathbb{D}}$ (eq. (8)) and proof that $0 \in
  \widetilde{\mathbb{D}}$ for $N_t, N_s \ge 1$.
* `discreteTMVector`, `discreteInner2D`, `discreteRankOne`: discrete boundary samples of the
  Takenaka–Malmquist system, the discrete 2D inner product (eq. (7)), and rank-one matrix
  synthesis.
* `discreteProductAFDShellEnergy`, `discreteProductAFDStep`, `discreteProductAFD`: the greedy
  shell energy $\|\mathbf{D}_{k_0}\|^2$ (eq. (8b)), optimal parameter selection over
  $\widetilde{\mathbb{D}}^2$, and Algorithm 1.
* `discreteExp1D`, `discreteDFT2D`, `discreteIDFT2D`, `discreteIDFT2D_discreteDFT2D`: 1D and 2D
  discrete Fourier transforms on `ZMod m × ZMod n` and exact Fourier inversion.
* `discreteQuadrantPP`, `discreteQuadrantPM`, `discreteQuadrantMP`, `discreteQuadrantMM`,
  `discreteRowMean`, `discreteColMean`, `discreteGlobalMean`,
  `discrete_quadrant_inclusion_exclusion`, `discrete_real_quadrant_decomp`,
  `discrete_quadrant_orthogonality`, `discreteRealProductAFD`: the four-quadrant discrete
  decomposition (`\label{Fc0}`, eqs. (9)–(13)) and Algorithm 2.
* `bhattacharyyaDistance`, `imageMSE`, `imagePSNR`: Bhattacharyya histogram distance, mean
  squared error, and peak signal-to-noise ratio from Section V.

All proofs in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open Complex Finset Matrix Metric Set
open scoped BigOperators

namespace Papers.arxiv_1710_09277

/-! ### 1. Discrete Parameter Grid $\widetilde{\mathbb{D}}$ (eq. (8)) -/

private def gridCoord (Nt Ns : ℕ) (p : ℤ × ℤ) : ℂ :=
  ((p.1 : ℝ) / (Nt : ℝ) : ℂ) + ((p.2 : ℝ) / (Ns : ℝ) : ℂ) * Complex.I

private def rawGridPairs (Nt Ns : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ioo (-(Nt : ℤ)) (Nt : ℤ) ×ˢ Finset.Ioo (-(Ns : ℤ)) (Ns : ℤ)).filter
    (fun p ↦ ((p.1 : ℝ) / (Nt : ℝ)) ^ 2 + ((p.2 : ℝ) / (Ns : ℝ)) ^ 2 < 1)

private lemma norm_gridCoord_lt_one_of_mem {Nt Ns : ℕ} {p : ℤ × ℤ} (hp : p ∈ rawGridPairs Nt Ns) :
    ‖gridCoord Nt Ns p‖ < 1 := by
  have hlt : ((p.1 : ℝ) / (Nt : ℝ)) ^ 2 + ((p.2 : ℝ) / (Ns : ℝ)) ^ 2 < 1 :=
    (Finset.mem_filter.mp hp).2
  have hsq : ‖gridCoord Nt Ns p‖ ^ 2 =
      ((p.1 : ℝ) / (Nt : ℝ)) ^ 2 + ((p.2 : ℝ) / (Ns : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, gridCoord]
    simp [Complex.normSq_apply, sq]
  nlinarith [norm_nonneg (gridCoord Nt Ns p)]

/-- The discrete parameter grid $\widetilde{\mathbb{D}} \subset \mathbb{D}$ consisting of complex
points $x + i y$ with $x = \tilde{t}/N_t$, $y = \tilde{s}/N_s$, $1 - N_t \le \tilde{t} \le N_t - 1$,
$1 - N_s \le \tilde{s} \le N_s - 1$, and $x^2 + y^2 < 1$ (eq. (8)). -/
def discreteDiskGrid (Nt Ns : ℕ) : Finset (Metric.ball (0 : ℂ) 1) :=
  (rawGridPairs Nt Ns).attach.image fun p ↦
    ⟨gridCoord Nt Ns p.1, mem_ball_zero_iff.mpr (norm_gridCoord_lt_one_of_mem p.2)⟩

/-- Membership characterization for `discreteDiskGrid`. -/
theorem mem_discreteDiskGrid_iff {Nt Ns : ℕ} {a : Metric.ball (0 : ℂ) 1} :
    a ∈ discreteDiskGrid Nt Ns ↔
      ∃ (t s : ℤ),
        t ∈ Finset.Ioo (-(Nt : ℤ)) (Nt : ℤ) ∧
        s ∈ Finset.Ioo (-(Ns : ℤ)) (Ns : ℤ) ∧
        ((t : ℝ) / (Nt : ℝ)) ^ 2 + ((s : ℝ) / (Ns : ℝ)) ^ 2 < 1 ∧
        (a : ℂ) = ((t : ℝ) / (Nt : ℝ) : ℂ) + ((s : ℝ) / (Ns : ℝ) : ℂ) * Complex.I := by
  simp only [discreteDiskGrid, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    rawGridPairs, Finset.mem_filter, Finset.mem_product, Prod.exists, Subtype.ext_iff, gridCoord]
  constructor
  · rintro ⟨t, s, ⟨⟨ht, hs⟩, hlt⟩, hval⟩
    exact ⟨t, s, ht, hs, hlt, hval.symm⟩
  · rintro ⟨t, s, ht, hs, hlt, hval⟩
    exact ⟨t, s, ⟨⟨ht, hs⟩, hlt⟩, hval.symm⟩

/-- For positive grid resolutions `Nt` and `Ns`, the origin `0` belongs to
`discreteDiskGrid Nt Ns`. -/
theorem zero_mem_discreteDiskGrid {Nt Ns : ℕ} (hNt : 0 < Nt) (hNs : 0 < Ns) :
    (⟨0, by simp⟩ : Metric.ball (0 : ℂ) 1) ∈ discreteDiskGrid Nt Ns := by
  rw [mem_discreteDiskGrid_iff]
  refine ⟨0, 0, ?_, ?_, ?_, ?_⟩
  · simp [hNt]
  · simp [hNs]
  · norm_num
  · simp

/-- For positive grid resolutions `Nt` and `Ns`, `discreteDiskGrid Nt Ns` is nonempty. -/
theorem discreteDiskGrid_nonempty {Nt Ns : ℕ} (hNt : 0 < Nt) (hNs : 0 < Ns) :
    (discreteDiskGrid Nt Ns).Nonempty :=
  ⟨⟨0, by simp⟩, zero_mem_discreteDiskGrid hNt hNs⟩

/-! ### 2. Discrete Takenaka–Malmquist Vectors and 2D Inner Product (`\label{innp2}`, eq. (7)) -/

/-- Discrete boundary sample vector $\mathbf{B}_k^{\mathbf{a}} \in \mathbb{C}^m$ of the $k$-th
Takenaka–Malmquist function at the uniform nodes $t_p = 2\pi p / m$ ($0 \le p < m$), returning `0`
when `k ≥ a.length`. -/
def discreteTMVector (m : ℕ) (a : List (Metric.ball (0 : ℂ) 1)) (k : ℕ) : Fin m → ℂ :=
  if h : k < a.length then
    fun p ↦ TauCeti.takenakaMalmquistCircle (fun j : Fin a.length ↦ a[j]) ⟨k, h⟩
      (((p.1 : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)
  else
    fun _ ↦ 0

/-- Unfolding equation for `discreteTMVector`. -/
theorem discreteTMVector_def (m : ℕ) (a : List (Metric.ball (0 : ℂ) 1)) (k : ℕ) :
    discreteTMVector m a k =
      if h : k < a.length then
        fun p ↦ TauCeti.takenakaMalmquistCircle (fun j : Fin a.length ↦ a[j]) ⟨k, h⟩
          (((p.1 : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)
      else
        fun _ ↦ 0 := by
  rw [discreteTMVector]

/-- Closed-form product evaluation of `discreteTMVector` when `k < a.length`. -/
theorem discreteTMVector_apply_of_lt {m : ℕ} {a : List (Metric.ball (0 : ℂ) 1)} {k : ℕ}
    (hk : k < a.length) (p : Fin m) :
    discreteTMVector m a k p =
      (∏ j : Fin k, TauCeti.blaschkeFactorDisk (a[j.1] : ℂ)
        (Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℂ) / (m : ℂ))))) *
        ((√(1 - ‖(a[k] : ℂ)‖ ^ 2) : ℂ) *
          (1 - starRingEnd ℂ (a[k] : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℂ) / (m : ℂ))))⁻¹) := by
  rw [discreteTMVector_def]
  split_ifs
  dsimp only
  rw [TauCeti.takenakaMalmquistCircle_apply, TauCeti.finiteBlaschkeDisk_def]
  have hcirc : (AddCircle.toCircle (((p.1 : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℂ) / (m : ℂ))) := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    push_cast
    ring_nf
  rw [hcirc]
  rfl

/-- Out-of-range index evaluation for `discreteTMVector`. -/
@[simp]
theorem discreteTMVector_apply_of_ge {m : ℕ} {a : List (Metric.ball (0 : ℂ) 1)} {k : ℕ}
    (hk : a.length ≤ k) (p : Fin m) :
    discreteTMVector m a k p = 0 := by
  rw [discreteTMVector_def]
  split_ifs
  · omega
  · rfl

/-- The discrete 2D inner product
$\frac{1}{mn} \overline{\mathbf{u}}^T \mathbf{F} \overline{\mathbf{v}}$ approximating
$\langle f, u \otimes v \rangle_{L^2(\mathbb{T}^2)}$ (eq. (7)). -/
def discreteInner2D {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ)
    (F : Matrix (Fin m) (Fin n) ℂ) : ℂ :=
  ((m * n : ℂ))⁻¹ * ∑ p : Fin m, ∑ q : Fin n,
    starRingEnd ℂ (u p) * F p q * starRingEnd ℂ (v q)

/-- Unfolding equation for `discreteInner2D`. -/
theorem discreteInner2D_def {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ)
    (F : Matrix (Fin m) (Fin n) ℂ) :
    discreteInner2D u v F =
      ((m * n : ℂ))⁻¹ * ∑ p : Fin m, ∑ q : Fin n,
        starRingEnd ℂ (u p) * F p q * starRingEnd ℂ (v q) := by
  rw [discreteInner2D]

/-- `discreteInner2D` vanishes on the zero matrix. -/
@[simp]
theorem discreteInner2D_zero {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) :
    discreteInner2D u v 0 = 0 := by
  simp [discreteInner2D_def]

/-- `discreteInner2D` is additive in the matrix argument. -/
@[simp]
theorem discreteInner2D_add {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ)
    (F G : Matrix (Fin m) (Fin n) ℂ) :
    discreteInner2D u v (F + G) = discreteInner2D u v F + discreteInner2D u v G := by
  simp only [discreteInner2D_def, Matrix.add_apply]
  have hterm : ∀ (p : Fin m) (q : Fin n),
      starRingEnd ℂ (u p) * (F p q + G p q) * starRingEnd ℂ (v q) =
        starRingEnd ℂ (u p) * F p q * starRingEnd ℂ (v q) +
          starRingEnd ℂ (u p) * G p q * starRingEnd ℂ (v q) := fun p q ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, mul_add]

/-- `discreteInner2D` is `ℂ`-homogeneous in the matrix argument. -/
@[simp]
theorem discreteInner2D_smul {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) (c : ℂ)
    (F : Matrix (Fin m) (Fin n) ℂ) :
    discreteInner2D u v (c • F) = c * discreteInner2D u v F := by
  simp only [discreteInner2D_def, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ (p : Fin m) (q : Fin n),
      starRingEnd ℂ (u p) * (c * F p q) * starRingEnd ℂ (v q) =
        c * (starRingEnd ℂ (u p) * F p q * starRingEnd ℂ (v q)) := fun p q ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- The rank-one matrix $c \, \mathbf{u} \mathbf{v}^T$ with $(p, q)$-entry $c \, u_p v_q$. -/
def discreteRankOne {m n : ℕ} (c : ℂ) (u : Fin m → ℂ) (v : Fin n → ℂ) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun p q ↦ c * u p * v q

/-- Unfolding equation for `discreteRankOne`. -/
theorem discreteRankOne_def {m n : ℕ} (c : ℂ) (u : Fin m → ℂ) (v : Fin n → ℂ) :
    discreteRankOne c u v = Matrix.of fun p q ↦ c * u p * v q := by
  rw [discreteRankOne]

/-- Entrywise evaluation of `discreteRankOne`. -/
@[simp]
theorem discreteRankOne_apply {m n : ℕ} (c : ℂ) (u : Fin m → ℂ) (v : Fin n → ℂ)
    (p : Fin m) (q : Fin n) :
    discreteRankOne c u v p q = c * u p * v q := by
  rw [discreteRankOne_def]
  rfl

/-! ### 3. Discrete Product AFD Algorithm (Algorithm 1 `\label{2dafd}`, lines 584–605) -/

/-- The discrete shell energy $\|\mathbf{D}_{k_0}(\mathbf{F})\|^2 =
\sum_{\max\{k, l\} = k_0} |\overline{\mathbf{B}_k^{\tilde{\mathbf{a}}}}^T \mathbf{F}
\overline{\mathbf{B}_l^{\tilde{\mathbf{b}}}}|^2$ (eq. (8b), line 584) when appending candidate
poles `(candA, candB)` to existing pole lists `(a, b)`. -/
def discreteProductAFDShellEnergy {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ)
    (a b : List (Metric.ball (0 : ℂ) 1)) (candA candB : Metric.ball (0 : ℂ) 1) : ℝ :=
  let a' := a ++ [candA]
  let b' := b ++ [candB]
  let r := min a.length b.length
  ∑ p ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun p ↦ max p.1 p.2 = r),
    ‖∑ i : Fin m, ∑ j : Fin n,
      starRingEnd ℂ (discreteTMVector m a' p.1 i) * F i j *
        starRingEnd ℂ (discreteTMVector n b' p.2 j)‖ ^ 2

/-- Unfolding equation for `discreteProductAFDShellEnergy`. -/
theorem discreteProductAFDShellEnergy_def {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ)
    (a b : List (Metric.ball (0 : ℂ) 1)) (candA candB : Metric.ball (0 : ℂ) 1) :
    discreteProductAFDShellEnergy F a b candA candB =
      let a' := a ++ [candA]
      let b' := b ++ [candB]
      let r := min a.length b.length
      ∑ p ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun p ↦ max p.1 p.2 = r),
        ‖∑ i : Fin m, ∑ j : Fin n,
          starRingEnd ℂ (discreteTMVector m a' p.1 i) * F i j *
            starRingEnd ℂ (discreteTMVector n b' p.2 j)‖ ^ 2 := by
  rw [discreteProductAFDShellEnergy]

/-- `discreteProductAFDShellEnergy` is always nonnegative. -/
theorem discreteProductAFDShellEnergy_nonneg {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ)
    (a b : List (Metric.ball (0 : ℂ) 1)) (candA candB : Metric.ball (0 : ℂ) 1) :
    0 ≤ discreteProductAFDShellEnergy F a b candA candB := by
  rw [discreteProductAFDShellEnergy_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Greedy one-step selection $(a_{k_0}, b_{k_0}) = \arg\max_{(a, b) \in \widetilde{\mathbb{D}}^2}
\|\mathbf{D}_{k_0}(\mathbf{F})\|^2$ in Algorithm 1. -/
def discreteProductAFDStep {m n : ℕ} (Nt Ns : ℕ) (F : Matrix (Fin m) (Fin n) ℂ)
    (a b : List (Metric.ball (0 : ℂ) 1)) :
    Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1 :=
  if hne : (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns).Nonempty then
    (Finset.exists_max_image (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns)
      (fun p ↦ discreteProductAFDShellEnergy F a b p.1 p.2) hne).choose
  else
    (⟨0, by simp⟩, ⟨0, by simp⟩)

/-- For positive grid resolutions `Nt` and `Ns`, the pair chosen by `discreteProductAFDStep` lies
in `discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns`. -/
theorem discreteProductAFDStep_mem {m n : ℕ} {Nt Ns : ℕ} (hNt : 0 < Nt) (hNs : 0 < Ns)
    (F : Matrix (Fin m) (Fin n) ℂ) (a b : List (Metric.ball (0 : ℂ) 1)) :
    (discreteProductAFDStep Nt Ns F a b).1 ∈ discreteDiskGrid Nt Ns ∧
      (discreteProductAFDStep Nt Ns F a b).2 ∈ discreteDiskGrid Nt Ns := by
  have hne : (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns).Nonempty :=
    (discreteDiskGrid_nonempty hNt hNs).product (discreteDiskGrid_nonempty hNt hNs)
  have hstep : discreteProductAFDStep Nt Ns F a b =
      (Finset.exists_max_image (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns)
        (fun p ↦ discreteProductAFDShellEnergy F a b p.1 p.2) hne).choose := by
    rw [discreteProductAFDStep]
    split_ifs
    rfl
  rw [hstep]
  exact Finset.mem_product.mp
    (Finset.exists_max_image (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns)
      (fun p ↦ discreteProductAFDShellEnergy F a b p.1 p.2) hne).choose_spec.1

/-- Maximality of `discreteProductAFDStep` over all candidate pairs in
`discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns`. -/
theorem discreteProductAFDStep_maximal {m n : ℕ} (Nt Ns : ℕ) (F : Matrix (Fin m) (Fin n) ℂ)
    (a b : List (Metric.ball (0 : ℂ) 1))
    {candA candB : Metric.ball (0 : ℂ) 1}
    (hA : candA ∈ discreteDiskGrid Nt Ns) (hB : candB ∈ discreteDiskGrid Nt Ns) :
    discreteProductAFDShellEnergy F a b candA candB ≤
      discreteProductAFDShellEnergy F a b
        (discreteProductAFDStep Nt Ns F a b).1
        (discreteProductAFDStep Nt Ns F a b).2 := by
  have hne : (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns).Nonempty :=
    ⟨(candA, candB), Finset.mem_product.mpr ⟨hA, hB⟩⟩
  have hstep : discreteProductAFDStep Nt Ns F a b =
      (Finset.exists_max_image (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns)
        (fun p ↦ discreteProductAFDShellEnergy F a b p.1 p.2) hne).choose := by
    rw [discreteProductAFDStep]
    split_ifs
    rfl
  rw [hstep]
  exact (Finset.exists_max_image (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns)
    (fun p ↦ discreteProductAFDShellEnergy F a b p.1 p.2) hne).choose_spec.2
    (candA, candB) (Finset.mem_product.mpr ⟨hA, hB⟩)

/-- The $N$-term square partial sum matrix
$\mathbf{F}_N = \frac{1}{mn} \sum_{0 \le k, l < N}
(\overline{\mathbf{B}_k^{\mathbf{a}}}^T \mathbf{F} \overline{\mathbf{B}_l^{\mathbf{b}}})
\mathbf{B}_k^{\mathbf{a}} (\mathbf{B}_l^{\mathbf{b}})^T$ (line 601). -/
def discreteProductAFDPartialSum {m n : ℕ} (N : ℕ) (F : Matrix (Fin m) (Fin n) ℂ)
    (a b : List (Metric.ball (0 : ℂ) 1)) : Matrix (Fin m) (Fin n) ℂ :=
  ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
    discreteRankOne
      (discreteInner2D (discreteTMVector m a k) (discreteTMVector n b l) F)
      (discreteTMVector m a k) (discreteTMVector n b l)

/-- Output bundle of Algorithm 1: selected pole lists `polesA`, `polesB`,
$N$-step approximation `approx` ($\mathbf{F}_N$), and residual `residual` ($r_N$). -/
structure DiscreteProductAFDResult (m n : ℕ) where
  /-- Selected poles $\mathbf{a} = [a_1, \dots, a_N]$ in the open unit disc. -/
  polesA : List (Metric.ball (0 : ℂ) 1)
  /-- Selected poles $\mathbf{b} = [b_1, \dots, b_N]$ in the open unit disc. -/
  polesB : List (Metric.ball (0 : ℂ) 1)
  /-- The $N$-level Product AFD approximation matrix $\mathbf{F}_N$. -/
  approx : Matrix (Fin m) (Fin n) ℂ
  /-- The residual matrix $r_N = \mathbf{F} - \mathbf{F}_N$. -/
  residual : Matrix (Fin m) (Fin n) ℂ

private def discreteProductAFDPoles {m n : ℕ} (Nt Ns : ℕ) (F : Matrix (Fin m) (Fin n) ℂ) :
    ℕ → List (Metric.ball (0 : ℂ) 1) × List (Metric.ball (0 : ℂ) 1)
  | 0 => ([], [])
  | k + 1 =>
    let prev := discreteProductAFDPoles Nt Ns F k
    let sel := discreteProductAFDStep Nt Ns F prev.1 prev.2
    (prev.1 ++ [sel.1], prev.2 ++ [sel.2])

/-- Algorithm 1 (`\label{2dafd}`, lines 586–605): 2D Adaptive Fourier Decomposition of the
product-TM system type on a complex discrete matrix $\mathbf{F} \in \mathbb{C}^{m \times n}$. -/
def discreteProductAFD {m n : ℕ} (Nt Ns N : ℕ) (F : Matrix (Fin m) (Fin n) ℂ) :
    DiscreteProductAFDResult m n :=
  let poles := discreteProductAFDPoles Nt Ns F N
  let approx := discreteProductAFDPartialSum N F poles.1 poles.2
  { polesA := poles.1
    polesB := poles.2
    approx := approx
    residual := F - approx }

/-- The approximation and residual returned by `discreteProductAFD` sum to `F`. -/
theorem discreteProductAFD_approx_add_residual {m n : ℕ} (Nt Ns N : ℕ)
    (F : Matrix (Fin m) (Fin n) ℂ) :
    (discreteProductAFD Nt Ns N F).approx + (discreteProductAFD Nt Ns N F).residual = F :=
  add_sub_cancel _ _

private lemma discreteProductAFDPoles_length {m n : ℕ} (Nt Ns : ℕ)
    (F : Matrix (Fin m) (Fin n) ℂ) (N : ℕ) :
    (discreteProductAFDPoles Nt Ns F N).1.length = N ∧
      (discreteProductAFDPoles Nt Ns F N).2.length = N := by
  induction N with
  | zero => simp [discreteProductAFDPoles]
  | succ k ih =>
    simp [discreteProductAFDPoles, ih.1, ih.2]

/-- Both pole lists returned by `discreteProductAFD` have length `N`. -/
theorem discreteProductAFD_poles_length {m n : ℕ} (Nt Ns N : ℕ)
    (F : Matrix (Fin m) (Fin n) ℂ) :
    (discreteProductAFD Nt Ns N F).polesA.length = N ∧
      (discreteProductAFD Nt Ns N F).polesB.length = N :=
  discreteProductAFDPoles_length Nt Ns F N

/-! ### 4. Discrete 2D Fourier Decomposition & Real-Valued Reconstruction -/

/-- The 1D discrete Fourier mode $\mathbf{E}_{p, k} = e^{2\pi i k p / m}$ on `ZMod m`. -/
def discreteExp1D (m : ℕ) (k p : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k.val * p.val : ℕ) : ℂ) / (m : ℂ))

/-- Unfolding equation for `discreteExp1D`. -/
theorem discreteExp1D_def (m : ℕ) (k p : ZMod m) :
    discreteExp1D m k p =
      Complex.exp (2 * Real.pi * Complex.I * ((k.val * p.val : ℕ) : ℂ) / (m : ℂ)) := by
  rw [discreteExp1D]

private lemma discreteExp1D_natCast_mul (m : ℕ) [NeZero m] (a b : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (((a % m) * (b % m) : ℕ) : ℂ) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((a * b : ℕ) : ℂ) / (m : ℂ)) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-((a / m * b + (a % m) * (b / m) : ℕ) : ℤ), ?_⟩
  have hmod : a * b = (a % m) * (b % m) + (a / m * b + (a % m) * (b / m)) * m := by
    have ha := Nat.mod_add_div a m
    have hb := Nat.mod_add_div b m
    calc
      a * b = (a % m + m * (a / m)) * b := by rw [ha]
      _ = (a % m) * b + (a / m * b) * m := by ring
      _ = (a % m) * (b % m + m * (b / m)) + (a / m * b) * m := by rw [hb]
      _ = (a % m) * (b % m) + (a / m * b + (a % m) * (b / m)) * m := by ring
  have hmodC : ((a * b : ℕ) : ℂ) =
      (((a % m) * (b % m) : ℕ) : ℂ) + ((a / m * b + (a % m) * (b / m) : ℕ) : ℂ) * (m : ℂ) := by
    exact_mod_cast hmod
  rw [hmodC, Int.cast_neg, Int.cast_natCast]
  field_simp [hm]
  ring

private lemma discreteExp1D_of_natCast (m : ℕ) [NeZero m] (a b : ℕ) :
    discreteExp1D m (a : ZMod m) (b : ZMod m) =
      Complex.exp (2 * Real.pi * Complex.I * ((a * b : ℕ) : ℂ) / (m : ℂ)) := by
  rw [discreteExp1D_def, ZMod.val_natCast, ZMod.val_natCast, discreteExp1D_natCast_mul]

/-- `discreteExp1D m 0 p = 1`. -/
@[simp]
theorem discreteExp1D_zero_left (m : ℕ) (p : ZMod m) :
    discreteExp1D m 0 p = 1 := by
  simp [discreteExp1D_def]

/-- `discreteExp1D m k 0 = 1`. -/
@[simp]
theorem discreteExp1D_zero_right (m : ℕ) (k : ZMod m) :
    discreteExp1D m k 0 = 1 := by
  simp [discreteExp1D_def]

/-- Multiplicative homomorphism property of `discreteExp1D` in the frequency index. -/
theorem discreteExp1D_add_left (m : ℕ) [NeZero m] (k₁ k₂ p : ZMod m) :
    discreteExp1D m (k₁ + k₂) p = discreteExp1D m k₁ p * discreteExp1D m k₂ p := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [← ZMod.natCast_zmod_val k₁, ← ZMod.natCast_zmod_val k₂, ← ZMod.natCast_zmod_val p,
    ← Nat.cast_add, discreteExp1D_of_natCast, discreteExp1D_of_natCast, discreteExp1D_of_natCast,
    ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hm]

/-- Multiplicative homomorphism property of `discreteExp1D` in the spatial node. -/
theorem discreteExp1D_add_right (m : ℕ) [NeZero m] (k p₁ p₂ : ZMod m) :
    discreteExp1D m k (p₁ + p₂) = discreteExp1D m k p₁ * discreteExp1D m k p₂ := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [← ZMod.natCast_zmod_val k, ← ZMod.natCast_zmod_val p₁, ← ZMod.natCast_zmod_val p₂,
    ← Nat.cast_add, discreteExp1D_of_natCast, discreteExp1D_of_natCast, discreteExp1D_of_natCast,
    ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hm]

/-- Complex conjugation negates the frequency index in `discreteExp1D`. -/
theorem star_discreteExp1D_left (m : ℕ) [NeZero m] (k p : ZMod m) :
    starRingEnd ℂ (discreteExp1D m k p) = discreteExp1D m (-k) p := by
  apply mul_left_cancel₀ (a := discreteExp1D m k p)
  · rw [discreteExp1D_def]
    exact Complex.exp_ne_zero _
  · rw [← discreteExp1D_add_left, add_neg_cancel, discreteExp1D_zero_left]
    rw [discreteExp1D_def, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring

/-- Complex conjugation negates the spatial node in `discreteExp1D`. -/
theorem star_discreteExp1D_right (m : ℕ) [NeZero m] (k p : ZMod m) :
    starRingEnd ℂ (discreteExp1D m k p) = discreteExp1D m k (-p) := by
  apply mul_left_cancel₀ (a := discreteExp1D m k p)
  · rw [discreteExp1D_def]
    exact Complex.exp_ne_zero _
  · rw [← discreteExp1D_add_right, add_neg_cancel, discreteExp1D_zero_right]
    rw [discreteExp1D_def, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring

private lemma discreteExp1D_pow_nat (m : ℕ) [NeZero m] (k : ZMod m) (j : ℕ) :
    (discreteExp1D m k (1 : ZMod m)) ^ j = discreteExp1D m k (j : ZMod m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, discreteExp1D_add_right]

private lemma discreteExp1D_eq_pow_val (m : ℕ) [NeZero m] (k p : ZMod m) :
    discreteExp1D m k p = (discreteExp1D m k (1 : ZMod m)) ^ p.val := by
  rw [discreteExp1D_pow_nat, ZMod.natCast_zmod_val]

private lemma discreteExp1D_pow_card (m : ℕ) [NeZero m] (k : ZMod m) :
    (discreteExp1D m k (1 : ZMod m)) ^ m = 1 := by
  rw [discreteExp1D_pow_nat, ZMod.natCast_self, discreteExp1D_zero_right]

private lemma discreteExp1D_one_ne_one_of_ne_zero (m : ℕ) [NeZero m] {k : ZMod m} (hk : k ≠ 0) :
    discreteExp1D m k (1 : ZMod m) ≠ 1 := by
  intro heq
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hval_pos : 0 < k.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero k).not.mpr hk)
  have hval_lt : k.val < m := ZMod.val_lt k
  rw [← ZMod.natCast_zmod_val k, ← Nat.cast_one (R := ZMod m), discreteExp1D_of_natCast,
    Nat.mul_one, Complex.exp_eq_one_iff] at heq
  obtain ⟨n, hn⟩ := heq
  have hreal : ((k.val : ℝ) / (m : ℝ)) = (n : ℝ) := by
    have h1 : (2 * Real.pi * Complex.I * ((k.val : ℂ) / (m : ℂ))) =
        ((n : ℝ) * (2 * Real.pi)) * Complex.I := by
      calc
        2 * Real.pi * Complex.I * ((k.val : ℂ) / (m : ℂ)) =
            2 * Real.pi * Complex.I * ((k.val : ℕ) : ℂ) / (m : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = ((n : ℝ) * (2 * Real.pi)) * Complex.I := by push_cast; ring
    have h2 : ((2 * Real.pi * ((k.val : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I =
        (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination h1
    have h3 : 2 * Real.pi * ((k.val : ℝ) / (m : ℝ)) = (n : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h2)
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    linarith [mul_left_cancel₀ hpi (show 2 * Real.pi * ((k.val : ℝ) / (m : ℝ)) =
      2 * Real.pi * (n : ℝ) by linarith)]
  have h0lt : (0 : ℝ) < (n : ℝ) := by
    rw [← hreal]
    exact div_pos (Nat.cast_pos.mpr hval_pos) hmpos
  have hlt1 : (n : ℝ) < 1 := by
    rw [← hreal]
    exact (div_lt_one hmpos).mpr (Nat.cast_lt.mpr hval_lt)
  have hn1 : (1 : ℤ) ≤ n := Int.cast_pos.mp h0lt
  have hn2 : n < 1 := Int.cast_lt.mp (by exact_mod_cast hlt1)
  omega

/-- Discrete 1D Fourier orthogonality on `ZMod m`:
$\sum_{p \in \mathbb{Z}/m\mathbb{Z}} \overline{\mathbf{E}_{p, k}} \mathbf{E}_{p, k'} =
m \delta_{k, k'}$. -/
theorem sum_star_discreteExp1D_mul (m : ℕ) [NeZero m] (k k' : ZMod m) :
    ∑ p : ZMod m, starRingEnd ℂ (discreteExp1D m k p) * discreteExp1D m k' p =
      if k = k' then (m : ℂ) else 0 := by
  have hterm : ∀ p : ZMod m,
      starRingEnd ℂ (discreteExp1D m k p) * discreteExp1D m k' p =
        (discreteExp1D m (k' - k) (1 : ZMod m)) ^ p.val := by
    intro p
    rw [star_discreteExp1D_left, ← discreteExp1D_add_left, discreteExp1D_eq_pow_val, sub_eq_add_neg,
      add_comm]
  simp_rw [hterm]
  have hsum : (∑ p : ZMod m, (discreteExp1D m (k' - k) (1 : ZMod m)) ^ p.val) =
      ∑ j ∈ Finset.range m, (discreteExp1D m (k' - k) (1 : ZMod m)) ^ j := by
    refine Finset.sum_bij (fun p _ ↦ p.val) ?_ ?_ ?_ ?_
    · intro p _
      exact Finset.mem_range.mpr (ZMod.val_lt p)
    · intro p₁ _ p₂ _ h
      exact ZMod.val_injective m h
    · intro j hj
      refine ⟨(j : ZMod m), Finset.mem_univ _, ?_⟩
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
    · intro _ _
      rfl
  rw [hsum]
  by_cases hkk : k = k'
  · subst hkk
    simp [discreteExp1D_zero_left]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hkk h).elim)]
    have hsub : k' - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkk)
    rw [geom_sum_eq (discreteExp1D_one_ne_one_of_ne_zero m hsub) m,
      discreteExp1D_pow_card m (k' - k), sub_self, zero_div]

/-- The 2D discrete Fourier transform $\hat{\mathbf{F}}(k, l) =
\frac{1}{mn} \sum_{p, q} \overline{\mathbf{E}_{p, k}} \mathbf{F}(p, q) \overline{\mathbf{E}_{q, l}}$
on `Matrix (ZMod m) (ZMod n) ℂ`. -/
def discreteDFT2D {m n : ℕ} [NeZero m] [NeZero n] (F : Matrix (ZMod m) (ZMod n) ℂ) :
    Matrix (ZMod m) (ZMod n) ℂ :=
  Matrix.of fun k l ↦
    ((m * n : ℂ))⁻¹ * ∑ p : ZMod m, ∑ q : ZMod n,
      starRingEnd ℂ (discreteExp1D m k p) * F p q * starRingEnd ℂ (discreteExp1D n l q)

/-- The 2D inverse discrete Fourier transform
$(\mathcal{F}^{-1} \hat{\mathbf{F}})(p, q) =
\sum_{k, l} \hat{\mathbf{F}}(k, l) \mathbf{E}_{p, k} \mathbf{E}_{q, l}$. -/
def discreteIDFT2D {m n : ℕ} [NeZero m] [NeZero n] (Fhat : Matrix (ZMod m) (ZMod n) ℂ) :
    Matrix (ZMod m) (ZMod n) ℂ :=
  Matrix.of fun p q ↦
    ∑ k : ZMod m, ∑ l : ZMod n,
      Fhat k l * discreteExp1D m k p * discreteExp1D n l q

/-- Unfolding equation for `discreteDFT2D`. -/
theorem discreteDFT2D_def {m n : ℕ} [NeZero m] [NeZero n] (F : Matrix (ZMod m) (ZMod n) ℂ) :
    discreteDFT2D F = Matrix.of fun k l ↦
      ((m * n : ℂ))⁻¹ * ∑ p : ZMod m, ∑ q : ZMod n,
        starRingEnd ℂ (discreteExp1D m k p) * F p q * starRingEnd ℂ (discreteExp1D n l q) := by
  rw [discreteDFT2D]

/-- Entrywise evaluation of `discreteDFT2D`. -/
@[simp]
theorem discreteDFT2D_apply {m n : ℕ} [NeZero m] [NeZero n] (F : Matrix (ZMod m) (ZMod n) ℂ)
    (k : ZMod m) (l : ZMod n) :
    discreteDFT2D F k l =
      ((m * n : ℂ))⁻¹ * ∑ p : ZMod m, ∑ q : ZMod n,
        starRingEnd ℂ (discreteExp1D m k p) * F p q * starRingEnd ℂ (discreteExp1D n l q) := by
  rw [discreteDFT2D_def]
  rfl

/-- Unfolding equation for `discreteIDFT2D`. -/
theorem discreteIDFT2D_def {m n : ℕ} [NeZero m] [NeZero n] (Fhat : Matrix (ZMod m) (ZMod n) ℂ) :
    discreteIDFT2D Fhat = Matrix.of fun p q ↦
      ∑ k : ZMod m, ∑ l : ZMod n,
        Fhat k l * discreteExp1D m k p * discreteExp1D n l q := by
  rw [discreteIDFT2D]

/-- Entrywise evaluation of `discreteIDFT2D`. -/
@[simp]
theorem discreteIDFT2D_apply {m n : ℕ} [NeZero m] [NeZero n] (Fhat : Matrix (ZMod m) (ZMod n) ℂ)
    (p : ZMod m) (q : ZMod n) :
    discreteIDFT2D Fhat p q =
      ∑ k : ZMod m, ∑ l : ZMod n,
        Fhat k l * discreteExp1D m k p * discreteExp1D n l q := by
  rw [discreteIDFT2D_def]
  rfl

/-- Exact 2D discrete Fourier inversion: `discreteIDFT2D (discreteDFT2D F) = F`. -/
theorem discreteIDFT2D_discreteDFT2D {m n : ℕ} [NeZero m] [NeZero n]
    (F : Matrix (ZMod m) (ZMod n) ℂ) :
    discreteIDFT2D (discreteDFT2D F) = F := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine Matrix.ext fun p q ↦ ?_
  simp only [discreteIDFT2D_apply, discreteDFT2D_apply]
  let f : ZMod m → ZMod n → ℂ := fun i j ↦ F i j
  change (∑ k : ZMod m, ∑ l : ZMod n,
      (((m * n : ℂ))⁻¹ * ∑ p' : ZMod m, ∑ q' : ZMod n,
          starRingEnd ℂ (discreteExp1D m k p') * f p' q' * starRingEnd ℂ (discreteExp1D n l q')) *
        discreteExp1D m k p * discreteExp1D n l q) = f p q
  have h1 : ∀ (k : ZMod m) (l : ZMod n),
      (((m * n : ℂ))⁻¹ * ∑ p' : ZMod m, ∑ q' : ZMod n,
          starRingEnd ℂ (discreteExp1D m k p') * f p' q' * starRingEnd ℂ (discreteExp1D n l q')) *
        discreteExp1D m k p * discreteExp1D n l q =
      ((m * n : ℂ))⁻¹ * ∑ p' : ZMod m, ∑ q' : ZMod n,
        f p' q' * (starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) *
          (starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q) := by
    intro k l
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr (M := ℂ) rfl fun p' _ ↦ ?_
    refine Finset.sum_congr (M := ℂ) rfl fun q' _ ↦ ?_
    ring
  simp_rw [h1]
  simp_rw [← Finset.mul_sum (a := ((m * n : ℂ))⁻¹)]
  have hswap : ∀ (p' : ZMod m),
      (∑ k : ZMod m, ∑ l : ZMod n, ∑ q' : ZMod n,
        f p' q' * (starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) *
          (starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q)) =
      ∑ q' : ZMod n, f p' q' *
        (∑ k : ZMod m, starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) *
        (∑ l : ZMod n, starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q) := by
    intro p'
    have hswap1 : ∀ k : ZMod m,
        (∑ l : ZMod n, ∑ q' : ZMod n,
          f p' q' * (starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) *
            (starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q)) =
        ∑ q' : ZMod n, ∑ l : ZMod n,
          f p' q' * (starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) *
            (starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℂ) rfl fun q' _ ↦ ?_
    have hfac : ∀ k : ZMod m,
        (∑ l : ZMod n, f p' q' * (starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) *
          (starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q)) =
        (f p' q' * (starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p)) *
          (∑ l : ZMod n, starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q) :=
      fun k ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [hfac, ← Finset.sum_mul]
    rw [← Finset.mul_sum (a := f p' q')]
  have hswap2 :
      (∑ k : ZMod m, ∑ p' : ZMod m, ∑ l : ZMod n, ∑ q' : ZMod n,
        f p' q' * (starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) *
          (starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q)) =
      ∑ p' : ZMod m, ∑ q' : ZMod n, f p' q' *
        (∑ k : ZMod m, starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) *
        (∑ l : ZMod n, starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr (M := ℂ) rfl fun p' _ ↦ hswap p'
  have houter :
      (∑ k : ZMod m, ∑ l : ZMod n, ∑ p' : ZMod m, ∑ q' : ZMod n,
        f p' q' * (starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) *
          (starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q)) =
      ∑ p' : ZMod m, ∑ q' : ZMod n, f p' q' *
        (∑ k : ZMod m, starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) *
        (∑ l : ZMod n, starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q) := by
    have hinner : ∀ k : ZMod m,
        (∑ l : ZMod n, ∑ p' : ZMod m, ∑ q' : ZMod n,
          f p' q' * (starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) *
            (starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q)) =
        ∑ p' : ZMod m, ∑ l : ZMod n, ∑ q' : ZMod n,
          f p' q' * (starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) *
            (starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q) :=
      fun k ↦ Finset.sum_comm
    simp_rw [hinner]
    exact hswap2
  rw [houter]
  have horth1 : ∀ p' : ZMod m,
      (∑ k : ZMod m, starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) =
        if p' = p then (m : ℂ) else 0 := by
    intro p'
    have hc : ∀ k : ZMod m,
        starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p =
          starRingEnd ℂ (discreteExp1D m p' k) * discreteExp1D m p k := by
      intro k
      rw [discreteExp1D_def, discreteExp1D_def, discreteExp1D_def, discreteExp1D_def]
      simp only [Nat.cast_mul, mul_comm (k.val : ℂ)]
    simp_rw [hc]
    exact sum_star_discreteExp1D_mul m p' p
  have horth2 : ∀ q' : ZMod n,
      (∑ l : ZMod n, starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q) =
        if q' = q then (n : ℂ) else 0 := by
    intro q'
    have hc : ∀ l : ZMod n,
        starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q =
          starRingEnd ℂ (discreteExp1D n q' l) * discreteExp1D n q l := by
      intro l
      rw [discreteExp1D_def, discreteExp1D_def, discreteExp1D_def, discreteExp1D_def]
      simp only [Nat.cast_mul, mul_comm (l.val : ℂ)]
    simp_rw [hc]
    exact sum_star_discreteExp1D_mul n q' q
  simp_rw [horth1, horth2]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hm, hn]

/-- Nonnegative discrete frequency indices
$S_+(m) = \{k \in \mathbb{Z}/m\mathbb{Z} : 2 k.\mathrm{val} \le m\}$. -/
def discretePosFreq (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter (fun k : ZMod m ↦ 2 * k.val ≤ m)

/-- Nonpositive discrete frequency indices
$S_-(m) = \{k \in \mathbb{Z}/m\mathbb{Z} : k = 0 \lor m < 2 k.\mathrm{val}\}$. -/
def discreteNegFreq (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter (fun k : ZMod m ↦ k = 0 ∨ m < 2 * k.val)

/-- `discretePosFreq m ∪ discreteNegFreq m = Finset.univ`. -/
theorem discretePosFreq_union_discreteNegFreq (m : ℕ) [NeZero m] :
    discretePosFreq m ∪ discreteNegFreq m = Finset.univ := by
  ext k
  simp only [discretePosFreq, discreteNegFreq, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, iff_true]
  omega

/-- `discretePosFreq m ∩ discreteNegFreq m = {0}`. -/
theorem discretePosFreq_inter_discreteNegFreq (m : ℕ) [NeZero m] :
    discretePosFreq m ∩ discreteNegFreq m = {0} := by
  ext k
  simp only [discretePosFreq, discreteNegFreq, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, rfl | h2⟩
    · rfl
    · omega
  · rintro rfl
    simp

/-- For odd `m`, negation maps `discretePosFreq m` bijectively onto `discreteNegFreq m`. -/
theorem neg_mem_discreteNegFreq_iff {m : ℕ} [NeZero m] (hm : Odd m) (k : ZMod m) :
    -k ∈ discreteNegFreq m ↔ k ∈ discretePosFreq m := by
  simp only [discretePosFreq, discreteNegFreq, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hk : k = 0
  · subst hk
    simp
  · have hneg_ne : -k ≠ 0 := neg_ne_zero.mpr hk
    have hval_pos : 0 < k.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero k).not.mpr hk)
    have hval_lt : k.val < m := ZMod.val_lt k
    have hneg_val : (-k).val = m - k.val := by
      rw [ZMod.neg_val' k, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨r, rfl⟩ := hm
    simp only [hneg_ne, false_or, hneg_val]
    omega

private def discreteFreqFilter {m n : ℕ} [NeZero m] [NeZero n]
    (Sk : Finset (ZMod m)) (Sl : Finset (ZMod n))
    (F : Matrix (ZMod m) (ZMod n) ℂ) : Matrix (ZMod m) (ZMod n) ℂ :=
  discreteIDFT2D (Matrix.of fun k l ↦ if k ∈ Sk ∧ l ∈ Sl then discreteDFT2D F k l else 0)

/-- Discrete first-quadrant Fourier projection $\mathbf{F}^{+,+}$ keeping frequencies
$(k, l) \in S_+(m) \times S_+(n)$. -/
def discreteQuadrantPP {m n : ℕ} [NeZero m] [NeZero n] (F : Matrix (ZMod m) (ZMod n) ℂ) :
    Matrix (ZMod m) (ZMod n) ℂ :=
  discreteFreqFilter (discretePosFreq m) (discretePosFreq n) F

/-- Discrete fourth-quadrant Fourier projection $\mathbf{F}^{+,-}$ keeping frequencies
$(k, l) \in S_+(m) \times S_-(n)$. -/
def discreteQuadrantPM {m n : ℕ} [NeZero m] [NeZero n] (F : Matrix (ZMod m) (ZMod n) ℂ) :
    Matrix (ZMod m) (ZMod n) ℂ :=
  discreteFreqFilter (discretePosFreq m) (discreteNegFreq n) F

/-- Discrete second-quadrant Fourier projection $\mathbf{F}^{-,+}$ keeping frequencies
$(k, l) \in S_-(m) \times S_+(n)$. -/
def discreteQuadrantMP {m n : ℕ} [NeZero m] [NeZero n] (F : Matrix (ZMod m) (ZMod n) ℂ) :
    Matrix (ZMod m) (ZMod n) ℂ :=
  discreteFreqFilter (discreteNegFreq m) (discretePosFreq n) F

/-- Discrete third-quadrant Fourier projection $\mathbf{F}^{-,-}$ keeping frequencies
$(k, l) \in S_-(m) \times S_-(n)$. -/
def discreteQuadrantMM {m n : ℕ} [NeZero m] [NeZero n] (F : Matrix (ZMod m) (ZMod n) ℂ) :
    Matrix (ZMod m) (ZMod n) ℂ :=
  discreteFreqFilter (discreteNegFreq m) (discreteNegFreq n) F

/-- Discrete column-average matrix $\mathbf{F}_0(p, q) = \frac{1}{m} \sum_{p'} \mathbf{F}(p', q)$
(eq. (9b)). -/
def discreteRowMean {m n : ℕ} [NeZero m] (F : Matrix (ZMod m) (ZMod n) ℂ) :
    Matrix (ZMod m) (ZMod n) ℂ :=
  Matrix.of fun _ q ↦ ((m : ℂ))⁻¹ * ∑ p' : ZMod m, F p' q

/-- Discrete row-average matrix $\mathbf{G}_0(p, q) = \frac{1}{n} \sum_{q'} \mathbf{F}(p, q')$
(eq. (9b)). -/
def discreteColMean {m n : ℕ} [NeZero n] (F : Matrix (ZMod m) (ZMod n) ℂ) :
    Matrix (ZMod m) (ZMod n) ℂ :=
  Matrix.of fun p _ ↦ ((n : ℂ))⁻¹ * ∑ q' : ZMod n, F p q'

/-- Discrete global-mean constant matrix
$\tilde{c}_{00}(p, q) = \frac{1}{mn} \sum_{p', q'} \mathbf{F}(p', q')$ (eq. (9b)). -/
def discreteGlobalMean {m n : ℕ} [NeZero m] [NeZero n] (F : Matrix (ZMod m) (ZMod n) ℂ) :
    Matrix (ZMod m) (ZMod n) ℂ :=
  Matrix.of fun _ _ ↦ ((m * n : ℂ))⁻¹ * ∑ p' : ZMod m, ∑ q' : ZMod n, F p' q'

private lemma discreteRowMean_eq_freqFilter {m n : ℕ} [NeZero m] [NeZero n]
    (F : Matrix (ZMod m) (ZMod n) ℂ) :
    discreteRowMean F = discreteFreqFilter ({0} : Finset (ZMod m)) Finset.univ F := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine Matrix.ext fun p q ↦ ?_
  simp only [discreteRowMean, discreteFreqFilter, discreteIDFT2D_apply, Matrix.of_apply,
    Finset.mem_singleton, Finset.mem_univ, and_true, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, discreteExp1D_zero_left, map_one,
    mul_one, discreteDFT2D_apply]
  let f : ZMod m → ZMod n → ℂ := fun i j ↦ F i j
  change ((m : ℂ))⁻¹ * ∑ p' : ZMod m, f p' q =
    ∑ l : ZMod n, (((m * n : ℂ))⁻¹ * ∑ p' : ZMod m, ∑ q' : ZMod n,
      1 * f p' q' * starRingEnd ℂ (discreteExp1D n l q')) * discreteExp1D n l q
  have h1 : ∀ l : ZMod n,
      (((m * n : ℂ))⁻¹ * ∑ p' : ZMod m, ∑ q' : ZMod n,
          1 * f p' q' * starRingEnd ℂ (discreteExp1D n l q')) * discreteExp1D n l q =
      ((m : ℂ))⁻¹ * ∑ p' : ZMod m, ((n : ℂ))⁻¹ * ∑ q' : ZMod n,
        f p' q' * (starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q) := by
    intro l
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr (M := ℂ) rfl fun p' _ ↦ ?_
    refine Finset.sum_congr (M := ℂ) rfl fun q' _ ↦ ?_
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum (a := ((m : ℂ))⁻¹), Finset.sum_comm]
  refine congr_arg (((m : ℂ))⁻¹ * ·) (Finset.sum_congr (M := ℂ) rfl fun p' _ ↦ ?_)
  rw [← Finset.mul_sum (a := ((n : ℂ))⁻¹), Finset.sum_comm]
  have horth : ∀ q' : ZMod n,
      (∑ l : ZMod n, starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q) =
        if q' = q then (n : ℂ) else 0 := by
    intro q'
    have hc : ∀ l : ZMod n,
        starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q =
          starRingEnd ℂ (discreteExp1D n q' l) * discreteExp1D n q l := by
      intro l
      rw [discreteExp1D_def, discreteExp1D_def, discreteExp1D_def, discreteExp1D_def]
      simp only [Nat.cast_mul, mul_comm (l.val : ℂ)]
    simp_rw [hc]
    exact sum_star_discreteExp1D_mul n q' q
  have hinner :
      (∑ q' : ZMod n, ∑ l : ZMod n,
        f p' q' * (starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q)) =
      f p' q * (n : ℂ) := by
    have hfac : ∀ q' : ZMod n,
        (∑ l : ZMod n, f p' q' * (starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q)) =
          f p' q' * (∑ l : ZMod n, starRingEnd ℂ (discreteExp1D n l q') * discreteExp1D n l q) :=
      fun q' ↦ (Finset.mul_sum _ _ _).symm
    simp only [hfac, horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hinner]
  field_simp [hn]

private lemma discreteColMean_eq_freqFilter {m n : ℕ} [NeZero m] [NeZero n]
    (F : Matrix (ZMod m) (ZMod n) ℂ) :
    discreteColMean F = discreteFreqFilter Finset.univ ({0} : Finset (ZMod n)) F := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  refine Matrix.ext fun p q ↦ ?_
  simp only [discreteColMean, discreteFreqFilter, discreteIDFT2D_apply, Matrix.of_apply,
    Finset.mem_singleton, Finset.mem_univ, true_and, ite_mul, zero_mul, Finset.sum_ite_eq',
    ↓reduceIte, discreteExp1D_zero_left, map_one, mul_one, discreteDFT2D_apply]
  let f : ZMod m → ZMod n → ℂ := fun i j ↦ F i j
  change ((n : ℂ))⁻¹ * ∑ q' : ZMod n, f p q' =
    ∑ k : ZMod m, (((m * n : ℂ))⁻¹ * ∑ p' : ZMod m, ∑ q' : ZMod n,
      starRingEnd ℂ (discreteExp1D m k p') * f p' q') * discreteExp1D m k p
  have h1 : ∀ k : ZMod m,
      (((m * n : ℂ))⁻¹ * ∑ p' : ZMod m, ∑ q' : ZMod n,
          starRingEnd ℂ (discreteExp1D m k p') * f p' q') * discreteExp1D m k p =
      ((n : ℂ))⁻¹ * ∑ q' : ZMod n, ((m : ℂ))⁻¹ * ∑ p' : ZMod m,
        f p' q' * (starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) := by
    intro k
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr (M := ℂ) rfl fun q' _ ↦ ?_
    refine Finset.sum_congr (M := ℂ) rfl fun p' _ ↦ ?_
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum (a := ((n : ℂ))⁻¹), Finset.sum_comm]
  refine congr_arg (((n : ℂ))⁻¹ * ·) (Finset.sum_congr (M := ℂ) rfl fun q' _ ↦ ?_)
  rw [← Finset.mul_sum (a := ((m : ℂ))⁻¹), Finset.sum_comm]
  have horth : ∀ p' : ZMod m,
      (∑ k : ZMod m, starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) =
        if p' = p then (m : ℂ) else 0 := by
    intro p'
    have hc : ∀ k : ZMod m,
        starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p =
          starRingEnd ℂ (discreteExp1D m p' k) * discreteExp1D m p k := by
      intro k
      rw [discreteExp1D_def, discreteExp1D_def, discreteExp1D_def, discreteExp1D_def]
      simp only [Nat.cast_mul, mul_comm (k.val : ℂ)]
    simp_rw [hc]
    exact sum_star_discreteExp1D_mul m p' p
  have hinner :
      (∑ p' : ZMod m, ∑ k : ZMod m,
        f p' q' * (starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p)) =
      f p q' * (m : ℂ) := by
    have hfac : ∀ p' : ZMod m,
        (∑ k : ZMod m, f p' q' * (starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p)) =
          f p' q' * (∑ k : ZMod m, starRingEnd ℂ (discreteExp1D m k p') * discreteExp1D m k p) :=
      fun p' ↦ (Finset.mul_sum _ _ _).symm
    simp only [hfac, horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hinner]
  field_simp [hm]

private lemma discreteGlobalMean_eq_freqFilter {m n : ℕ} [NeZero m] [NeZero n]
    (F : Matrix (ZMod m) (ZMod n) ℂ) :
    discreteGlobalMean F =
      discreteFreqFilter ({0} : Finset (ZMod m)) ({0} : Finset (ZMod n)) F := by
  refine Matrix.ext fun p q ↦ ?_
  simp only [discreteGlobalMean, discreteFreqFilter, discreteIDFT2D_apply, discreteDFT2D_apply,
    Matrix.of_apply, Finset.mem_singleton, ite_and, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, discreteExp1D_zero_left, map_one,
    one_mul, mul_one]

/-- Four-quadrant discrete inclusion–exclusion identity (`\label{Fc0}`, eq. (9) first line):
$\mathbf{F} = \mathbf{F}^{+,+} + \mathbf{F}^{+,-} + \mathbf{F}^{-,+} + \mathbf{F}^{-,-} -
\mathbf{F}_0 - \mathbf{G}_0 - \tilde{c}_{00}$. -/
theorem discrete_quadrant_inclusion_exclusion {m n : ℕ} [NeZero m] [NeZero n]
    (F : Matrix (ZMod m) (ZMod n) ℂ) :
    F = discreteQuadrantPP F + discreteQuadrantPM F + discreteQuadrantMP F +
      discreteQuadrantMM F - discreteRowMean F - discreteColMean F - discreteGlobalMean F := by
  have huniv : F = discreteFreqFilter Finset.univ Finset.univ F := by
    have hmat : (Matrix.of fun (k : ZMod m) (l : ZMod n) ↦
        if k ∈ (Finset.univ : Finset (ZMod m)) ∧ l ∈ (Finset.univ : Finset (ZMod n)) then
          discreteDFT2D F k l
        else 0) = discreteDFT2D F := by
      refine Matrix.ext fun k l ↦ ?_
      simp
    rw [discreteFreqFilter, hmat, discreteIDFT2D_discreteDFT2D]
  conv_lhs => rw [huniv]
  rw [discreteQuadrantPP, discreteQuadrantPM, discreteQuadrantMP, discreteQuadrantMM,
    discreteRowMean_eq_freqFilter, discreteColMean_eq_freqFilter, discreteGlobalMean_eq_freqFilter]
  refine Matrix.ext fun p q ↦ ?_
  simp only [discreteFreqFilter, discreteIDFT2D_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.of_apply]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hfactor : ∀ (c : ℂ),
      (if k ∈ (Finset.univ : Finset (ZMod m)) ∧ l ∈ (Finset.univ : Finset (ZMod n)) then
          c else 0) =
        (if k ∈ discretePosFreq m ∧ l ∈ discretePosFreq n then c else 0) +
        (if k ∈ discretePosFreq m ∧ l ∈ discreteNegFreq n then c else 0) +
        (if k ∈ discreteNegFreq m ∧ l ∈ discretePosFreq n then c else 0) +
        (if k ∈ discreteNegFreq m ∧ l ∈ discreteNegFreq n then c else 0) -
        (if k ∈ ({0} : Finset (ZMod m)) ∧ l ∈ (Finset.univ : Finset (ZMod n)) then c else 0) -
        (if k ∈ (Finset.univ : Finset (ZMod m)) ∧ l ∈ ({0} : Finset (ZMod n)) then c else 0) -
        (if k ∈ ({0} : Finset (ZMod m)) ∧ l ∈ ({0} : Finset (ZMod n)) then c else 0) := by
    intro c
    have hk_union := Finset.mem_univ k
    rw [← discretePosFreq_union_discreteNegFreq m, Finset.mem_union] at hk_union
    have hl_union := Finset.mem_univ l
    rw [← discretePosFreq_union_discreteNegFreq n, Finset.mem_union] at hl_union
    have hk_inter : (k ∈ discretePosFreq m ∧ k ∈ discreteNegFreq m) ↔ k = 0 := by
      rw [← Finset.mem_inter, discretePosFreq_inter_discreteNegFreq, Finset.mem_singleton]
    have hl_inter : (l ∈ discretePosFreq n ∧ l ∈ discreteNegFreq n) ↔ l = 0 := by
      rw [← Finset.mem_inter, discretePosFreq_inter_discreteNegFreq, Finset.mem_singleton]
    simp only [Finset.mem_singleton, Finset.mem_univ, and_true, true_and, ↓reduceIte]
    by_cases hkp : k ∈ discretePosFreq m <;> by_cases hkn : k ∈ discreteNegFreq m <;>
      by_cases hlp : l ∈ discretePosFreq n <;> by_cases hln : l ∈ discreteNegFreq n
    · have hk0 : k = 0 := hk_inter.mp ⟨hkp, hkn⟩
      have hl0 : l = 0 := hl_inter.mp ⟨hlp, hln⟩
      simp only [hkp, hkn, hlp, hln, and_self, ↓reduceIte]
      simp only [hk0, hl0, and_self, ↓reduceIte]
      ring
    · have hk0 : k = 0 := hk_inter.mp ⟨hkp, hkn⟩
      have hl0 : l ≠ 0 := fun h ↦ hln (hl_inter.mpr h).2
      simp only [hkp, hkn, hlp, hln, and_self, and_false, ↓reduceIte]
      simp only [hk0, hl0, and_false, ↓reduceIte]
      ring
    · have hk0 : k = 0 := hk_inter.mp ⟨hkp, hkn⟩
      have hl0 : l ≠ 0 := fun h ↦ hlp (hl_inter.mpr h).1
      simp only [hkp, hkn, hlp, hln, and_self, and_false, ↓reduceIte]
      simp only [hk0, hl0, and_false, ↓reduceIte]
      ring
    · exfalso; rcases hl_union with h | h <;> contradiction
    · have hk0 : k ≠ 0 := fun h ↦ hkn (hk_inter.mpr h).2
      have hl0 : l = 0 := hl_inter.mp ⟨hlp, hln⟩
      simp only [hkp, hkn, hlp, hln, and_self, false_and, ↓reduceIte]
      simp only [hk0, hl0, false_and, ↓reduceIte]
      ring
    · have hk0 : k ≠ 0 := fun h ↦ hkn (hk_inter.mpr h).2
      have hl0 : l ≠ 0 := fun h ↦ hln (hl_inter.mpr h).2
      simp only [hkp, hkn, hlp, hln, and_false, false_and, ↓reduceIte]
      simp only [hk0, hl0, and_self, ↓reduceIte]
      ring
    · have hk0 : k ≠ 0 := fun h ↦ hkn (hk_inter.mpr h).2
      have hl0 : l ≠ 0 := fun h ↦ hlp (hl_inter.mpr h).1
      simp only [hkp, hkn, hlp, hln, and_false, false_and, ↓reduceIte]
      simp only [hk0, hl0, and_self, ↓reduceIte]
      ring
    · exfalso; rcases hl_union with h | h <;> contradiction
    · have hk0 : k ≠ 0 := fun h ↦ hkp (hk_inter.mpr h).1
      have hl0 : l = 0 := hl_inter.mp ⟨hlp, hln⟩
      simp only [hkp, hkn, hlp, hln, and_self, false_and, ↓reduceIte]
      simp only [hk0, hl0, false_and, ↓reduceIte]
      ring
    · have hk0 : k ≠ 0 := fun h ↦ hkp (hk_inter.mpr h).1
      have hl0 : l ≠ 0 := fun h ↦ hln (hl_inter.mpr h).2
      simp only [hkp, hkn, hlp, hln, and_false, false_and, ↓reduceIte]
      simp only [hk0, hl0, and_self, ↓reduceIte]
      ring
    · have hk0 : k ≠ 0 := fun h ↦ hkp (hk_inter.mpr h).1
      have hl0 : l ≠ 0 := fun h ↦ hlp (hl_inter.mpr h).1
      simp only [hkp, hkn, hlp, hln, and_false, false_and, ↓reduceIte]
      simp only [hk0, hl0, and_self, ↓reduceIte]
      ring
    · exfalso; rcases hl_union with h | h <;> contradiction
    · exfalso; rcases hk_union with h | h <;> contradiction
    · exfalso; rcases hk_union with h | h <;> contradiction
    · exfalso; rcases hk_union with h | h <;> contradiction
    · exfalso; rcases hk_union with h | h <;> contradiction
  have hmul : ∀ (P : Prop) [Decidable P],
      (if P then discreteDFT2D F k l else 0) * discreteExp1D m k p * discreteExp1D n l q =
        if P then discreteDFT2D F k l * discreteExp1D m k p * discreteExp1D n l q else 0 := by
    intro P _
    split_ifs <;> simp
  simp_rw [hmul]
  exact hfactor (discreteDFT2D F k l * discreteExp1D m k p * discreteExp1D n l q)

private lemma star_discreteDFT2D_of_im_zero {m n : ℕ} [NeZero m] [NeZero n]
    {F : Matrix (ZMod m) (ZMod n) ℂ} (hF : ∀ p q, (F p q).im = 0)
    (k : ZMod m) (l : ZMod n) :
    starRingEnd ℂ (discreteDFT2D F k l) = discreteDFT2D F (-k) (-l) := by
  simp only [discreteDFT2D_apply, map_mul, map_inv₀, map_natCast, map_sum,
    star_discreteExp1D_left]
  refine congr_arg (((m * n : ℂ))⁻¹ * ·)
    (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_)
  have hreal : starRingEnd ℂ (F p q) = F p q :=
    Complex.ext rfl (by simp [hF p q])
  rw [hreal]

/-- Conjugate symmetry $\mathbf{F}^{-,-} = \overline{\mathbf{F}^{+,+}}$ and
$\mathbf{F}^{-,+} = \overline{\mathbf{F}^{+,-}}$ for real-valued discrete signals on odd-sided
grids. -/
theorem discrete_real_quadrant_conj {m n : ℕ} [NeZero m] [NeZero n] (hm : Odd m) (hn : Odd n)
    {F : Matrix (ZMod m) (ZMod n) ℂ} (hF : ∀ p q, (F p q).im = 0) :
    discreteQuadrantMM F = (discreteQuadrantPP F).map (starRingEnd ℂ) ∧
      discreteQuadrantMP F = (discreteQuadrantPM F).map (starRingEnd ℂ) := by
  constructor
  · refine Matrix.ext fun p q ↦ ?_
    simp only [discreteQuadrantMM, discreteQuadrantPP, discreteFreqFilter, discreteIDFT2D_apply,
      Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, star_discreteExp1D_left]
    refine Equiv.sum_comp (Equiv.neg (ZMod m)) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Equiv.sum_comp (Equiv.neg (ZMod n)) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Equiv.neg_apply, neg_mem_discreteNegFreq_iff hm, neg_mem_discreteNegFreq_iff hn,
      apply_ite (starRingEnd ℂ), map_zero, star_discreteDFT2D_of_im_zero hF]
  · refine Matrix.ext fun p q ↦ ?_
    simp only [discreteQuadrantMP, discreteQuadrantPM, discreteFreqFilter, discreteIDFT2D_apply,
      Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, star_discreteExp1D_left]
    refine Equiv.sum_comp (Equiv.neg (ZMod m)) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Equiv.sum_comp (Equiv.neg (ZMod n)) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl_iff : l ∈ discreteNegFreq n ↔ -l ∈ discretePosFreq n := by
      simpa only [neg_neg] using neg_mem_discreteNegFreq_iff hn (-l)
    simp only [Equiv.neg_apply, neg_mem_discreteNegFreq_iff hm, hl_iff,
      apply_ite (starRingEnd ℂ), map_zero, star_discreteDFT2D_of_im_zero hF]

/-- Real-valued discrete quadrant reconstruction identity (`\label{Fc0}`, eq. (9) second line):
$\mathbf{F} = 2 \mathrm{Re}\{\mathbf{F}^{+,+}\} + 2 \mathrm{Re}\{\mathbf{F}^{+,-}\} -
\mathbf{F}_0 - \mathbf{G}_0 - \tilde{c}_{00}$. -/
theorem discrete_real_quadrant_decomp {m n : ℕ} [NeZero m] [NeZero n] (hm : Odd m) (hn : Odd n)
    {F : Matrix (ZMod m) (ZMod n) ℂ} (hF : ∀ p q, (F p q).im = 0) :
    F = (2 : ℂ) • (discreteQuadrantPP F).map (fun z ↦ (z.re : ℂ)) +
      (2 : ℂ) • (discreteQuadrantPM F).map (fun z ↦ (z.re : ℂ)) -
      discreteRowMean F - discreteColMean F - discreteGlobalMean F := by
  obtain ⟨hmm, hmp⟩ := discrete_real_quadrant_conj hm hn hF
  have hie := discrete_quadrant_inclusion_exclusion F
  rw [hmm, hmp] at hie
  conv_lhs => rw [hie]
  refine Matrix.ext fun p q ↦ ?_
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have h1 : discreteQuadrantPP F p q + starRingEnd ℂ (discreteQuadrantPP F p q) =
      2 * ((discreteQuadrantPP F p q).re : ℂ) := by
    rw [Complex.add_conj]
    push_cast
    ring
  have h2 : discreteQuadrantPM F p q + starRingEnd ℂ (discreteQuadrantPM F p q) =
      2 * ((discreteQuadrantPM F p q).re : ℂ) := by
    rw [Complex.add_conj]
    push_cast
    ring
  linear_combination h1 + h2

private lemma discreteDFT2D_discreteFreqFilter {m n : ℕ} [NeZero m] [NeZero n]
    (Sk : Finset (ZMod m)) (Sl : Finset (ZMod n)) (F : Matrix (ZMod m) (ZMod n) ℂ)
    (k : ZMod m) (l : ZMod n) :
    discreteDFT2D (discreteFreqFilter Sk Sl F) k l =
      if k ∈ Sk ∧ l ∈ Sl then discreteDFT2D F k l else 0 := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [discreteFreqFilter, discreteDFT2D_apply]
  simp only [discreteIDFT2D_apply, Matrix.of_apply]
  have h1 : ∀ (p : ZMod m) (q : ZMod n),
      starRingEnd ℂ (discreteExp1D m k p) *
        (∑ k' : ZMod m, ∑ l' : ZMod n,
          (if k' ∈ Sk ∧ l' ∈ Sl then discreteDFT2D F k' l' else 0) *
            discreteExp1D m k' p * discreteExp1D n l' q) *
        starRingEnd ℂ (discreteExp1D n l q) =
      ∑ k' : ZMod m, ∑ l' : ZMod n,
        (if k' ∈ Sk ∧ l' ∈ Sl then discreteDFT2D F k' l' else 0) *
          (starRingEnd ℂ (discreteExp1D m k p) * discreteExp1D m k' p) *
          (starRingEnd ℂ (discreteExp1D n l q) * discreteExp1D n l' q) := by
    intro p q
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
    ring
  simp_rw [h1]
  have hswap : ∀ (k' : ZMod m) (p : ZMod m),
      (∑ q : ZMod n, ∑ l' : ZMod n,
        (if k' ∈ Sk ∧ l' ∈ Sl then discreteDFT2D F k' l' else 0) *
          (starRingEnd ℂ (discreteExp1D m k p) * discreteExp1D m k' p) *
          (starRingEnd ℂ (discreteExp1D n l q) * discreteExp1D n l' q)) =
      ∑ l' : ZMod n,
        (if k' ∈ Sk ∧ l' ∈ Sl then discreteDFT2D F k' l' else 0) *
          (starRingEnd ℂ (discreteExp1D m k p) * discreteExp1D m k' p) *
          (∑ q : ZMod n, starRingEnd ℂ (discreteExp1D n l q) * discreteExp1D n l' q) := by
    intro k' p
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    simp only [← Finset.mul_sum]
  have hswap2 :
      (∑ p : ZMod m, ∑ q : ZMod n, ∑ k' : ZMod m, ∑ l' : ZMod n,
        (if k' ∈ Sk ∧ l' ∈ Sl then discreteDFT2D F k' l' else 0) *
          (starRingEnd ℂ (discreteExp1D m k p) * discreteExp1D m k' p) *
          (starRingEnd ℂ (discreteExp1D n l q) * discreteExp1D n l' q)) =
      ∑ k' : ZMod m, ∑ l' : ZMod n,
        (if k' ∈ Sk ∧ l' ∈ Sl then discreteDFT2D F k' l' else 0) *
          (∑ p : ZMod m, starRingEnd ℂ (discreteExp1D m k p) * discreteExp1D m k' p) *
          (∑ q : ZMod n, starRingEnd ℂ (discreteExp1D n l q) * discreteExp1D n l' q) := by
    have hinner : ∀ p : ZMod m,
        (∑ q : ZMod n, ∑ k' : ZMod m, ∑ l' : ZMod n,
          (if k' ∈ Sk ∧ l' ∈ Sl then discreteDFT2D F k' l' else 0) *
            (starRingEnd ℂ (discreteExp1D m k p) * discreteExp1D m k' p) *
            (starRingEnd ℂ (discreteExp1D n l q) * discreteExp1D n l' q)) =
        ∑ k' : ZMod m, ∑ q : ZMod n, ∑ l' : ZMod n,
          (if k' ∈ Sk ∧ l' ∈ Sl then discreteDFT2D F k' l' else 0) *
            (starRingEnd ℂ (discreteExp1D m k p) * discreteExp1D m k' p) *
            (starRingEnd ℂ (discreteExp1D n l q) * discreteExp1D n l' q) :=
      fun p ↦ Finset.sum_comm
    simp_rw [hinner, hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    have hfac : ∀ p : ZMod m,
        (if k' ∈ Sk ∧ l' ∈ Sl then discreteDFT2D F k' l' else 0) *
          (starRingEnd ℂ (discreteExp1D m k p) * discreteExp1D m k' p) *
          (∑ q : ZMod n, starRingEnd ℂ (discreteExp1D n l q) * discreteExp1D n l' q) =
        ((if k' ∈ Sk ∧ l' ∈ Sl then discreteDFT2D F k' l' else 0) *
          (∑ q : ZMod n, starRingEnd ℂ (discreteExp1D n l q) * discreteExp1D n l' q)) *
          (starRingEnd ℂ (discreteExp1D m k p) * discreteExp1D m k' p) := fun p ↦ by ring
    simp_rw [hfac, ← Finset.mul_sum]
    ring
  rw [hswap2]
  simp_rw [sum_star_discreteExp1D_mul m k, sum_star_discreteExp1D_mul n l]
  rw [Finset.sum_eq_single k
    (fun k' _ hne ↦ by
      have hne' : k ≠ k' := Ne.symm hne
      simp [hne'])
    (fun h ↦ (h (Finset.mem_univ k)).elim)]
  rw [Finset.sum_eq_single l
    (fun l' _ hne ↦ by
      have hne' : l ≠ l' := Ne.symm hne
      simp [hne'])
    (fun h ↦ (h (Finset.mem_univ l)).elim)]
  simp only [↓reduceIte]
  split_ifs with hkl
  · field_simp [hm, hn]
  · simp only [mul_zero, zero_mul]

/-- Discrete quadrant orthogonality and lifting to $\tilde{\mathbf{F}} = \mathbf{F} +
\mathbf{F}_0 + \mathbf{G}_0 + \tilde{c}_{00}$ (eqs. (10)–(13)):
for any `u` in the span of positive-frequency modes `discretePosFreq m \ {0}` and `v` in the
span of `discretePosFreq n \ {0}`, the pairings of `u ⊗ v` with $\mathbf{F}^{+,-}$,
$\mathbf{F}^{-,+}$, and $\mathbf{F}^{-,-}$ all vanish, and pairing with $\tilde{\mathbf{F}}$
equals pairing with $\mathbf{F}^{+,+}$. -/
theorem discrete_quadrant_orthogonality {m n : ℕ} [NeZero m] [NeZero n]
    (F : Matrix (ZMod m) (ZMod n) ℂ)
    {u : ZMod m → ℂ}
    (hu : u ∈ Submodule.span ℂ ((discretePosFreq m \ {0}).image (discreteExp1D m)))
    {v : ZMod n → ℂ}
    (hv : v ∈ Submodule.span ℂ ((discretePosFreq n \ {0}).image (discreteExp1D n))) :
    (((m * n : ℂ))⁻¹ * ∑ p : ZMod m, ∑ q : ZMod n,
        starRingEnd ℂ (u p) * discreteQuadrantPM F p q * starRingEnd ℂ (v q)) = 0 ∧
      (((m * n : ℂ))⁻¹ * ∑ p : ZMod m, ∑ q : ZMod n,
        starRingEnd ℂ (u p) * discreteQuadrantMP F p q * starRingEnd ℂ (v q)) = 0 ∧
      (((m * n : ℂ))⁻¹ * ∑ p : ZMod m, ∑ q : ZMod n,
        starRingEnd ℂ (u p) * discreteQuadrantMM F p q * starRingEnd ℂ (v q)) = 0 ∧
      (((m * n : ℂ))⁻¹ * ∑ p : ZMod m, ∑ q : ZMod n,
        starRingEnd ℂ (u p) *
          (F + discreteRowMean F + discreteColMean F + discreteGlobalMean F) p q *
          starRingEnd ℂ (v q)) =
      (((m * n : ℂ))⁻¹ * ∑ p : ZMod m, ∑ q : ZMod n,
        starRingEnd ℂ (u p) * discreteQuadrantPP F p q * starRingEnd ℂ (v q)) := by
  have hmode : ∀ (G : Matrix (ZMod m) (ZMod n) ℂ)
      (hG : ∀ k ∈ discretePosFreq m \ {0}, ∀ l ∈ discretePosFreq n \ {0}, discreteDFT2D G k l = 0),
      ((m * n : ℂ))⁻¹ * ∑ p : ZMod m, ∑ q : ZMod n,
        starRingEnd ℂ (u p) * G p q * starRingEnd ℂ (v q) = 0 := by
    intro G hG
    have h1 : ∀ v' ∈ Submodule.span ℂ
        (((discretePosFreq n \ {0}).image (discreteExp1D n) : Finset (ZMod n → ℂ)) :
          Set (ZMod n → ℂ)),
        ∀ k ∈ discretePosFreq m \ {0},
          ((m * n : ℂ))⁻¹ * ∑ p : ZMod m, ∑ q : ZMod n,
            starRingEnd ℂ (discreteExp1D m k p) * G p q * starRingEnd ℂ (v' q) = 0 := by
      intro v' hv'
      induction hv' using Submodule.span_induction with
      | mem x hx =>
        rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
        intro k hk
        simpa only [discreteDFT2D_apply] using hG k hk l hl
      | zero =>
        intro k _
        simp
      | add x y _ _ ihx ihy =>
        intro k hk
        simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
        linear_combination ihx k hk + ihy k hk
      | smul c x _ ihx =>
        intro k hk
        simp only [Pi.smul_apply, smul_eq_mul, map_mul]
        have hfac : ∀ (p : ZMod m) (q : ZMod n),
            starRingEnd ℂ (discreteExp1D m k p) * G p q *
              (starRingEnd ℂ c * starRingEnd ℂ (x q)) =
            starRingEnd ℂ c *
              (starRingEnd ℂ (discreteExp1D m k p) * G p q * starRingEnd ℂ (x q)) :=
          fun p q ↦ by ring
        simp_rw [hfac, ← Finset.mul_sum]
        linear_combination starRingEnd ℂ c * ihx k hk
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact h1 v hv k hk
    | zero =>
      simp
    | add x y _ _ ihx ihy =>
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      linear_combination ihx + ihy
    | smul c x _ ihx =>
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      have hfac : ∀ (p : ZMod m) (q : ZMod n),
          (starRingEnd ℂ c * starRingEnd ℂ (x p)) * G p q * starRingEnd ℂ (v q) =
          starRingEnd ℂ c * (starRingEnd ℂ (x p) * G p q * starRingEnd ℂ (v q)) :=
        fun p q ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum]
      linear_combination starRingEnd ℂ c * ihx
  have hPM : (((m * n : ℂ))⁻¹ * ∑ p : ZMod m, ∑ q : ZMod n,
      starRingEnd ℂ (u p) * discreteQuadrantPM F p q * starRingEnd ℂ (v q)) = 0 := by
    refine hmode (discreteQuadrantPM F) fun k _ l hl ↦ ?_
    rw [discreteQuadrantPM, discreteDFT2D_discreteFreqFilter, ite_eq_right_iff]
    rintro ⟨_, hln⟩
    have hl0 : l = 0 := by
      have hmem : l ∈ discretePosFreq n ∩ discreteNegFreq n :=
        Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hl).1, hln⟩
      rw [discretePosFreq_inter_discreteNegFreq, Finset.mem_singleton] at hmem
      exact hmem
    exact ((Finset.mem_sdiff.mp hl).2 (Finset.mem_singleton.mpr hl0)).elim
  have hMP : (((m * n : ℂ))⁻¹ * ∑ p : ZMod m, ∑ q : ZMod n,
      starRingEnd ℂ (u p) * discreteQuadrantMP F p q * starRingEnd ℂ (v q)) = 0 := by
    refine hmode (discreteQuadrantMP F) fun k hk l _ ↦ ?_
    rw [discreteQuadrantMP, discreteDFT2D_discreteFreqFilter, ite_eq_right_iff]
    rintro ⟨hkn, _⟩
    have hk0 : k = 0 := by
      have hmem : k ∈ discretePosFreq m ∩ discreteNegFreq m :=
        Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hk).1, hkn⟩
      rw [discretePosFreq_inter_discreteNegFreq, Finset.mem_singleton] at hmem
      exact hmem
    exact ((Finset.mem_sdiff.mp hk).2 (Finset.mem_singleton.mpr hk0)).elim
  have hMM : (((m * n : ℂ))⁻¹ * ∑ p : ZMod m, ∑ q : ZMod n,
      starRingEnd ℂ (u p) * discreteQuadrantMM F p q * starRingEnd ℂ (v q)) = 0 := by
    refine hmode (discreteQuadrantMM F) fun k hk _ _ ↦ ?_
    rw [discreteQuadrantMM, discreteDFT2D_discreteFreqFilter, ite_eq_right_iff]
    rintro ⟨hkn, _⟩
    have hk0 : k = 0 := by
      have hmem : k ∈ discretePosFreq m ∩ discreteNegFreq m :=
        Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hk).1, hkn⟩
      rw [discretePosFreq_inter_discreteNegFreq, Finset.mem_singleton] at hmem
      exact hmem
    exact ((Finset.mem_sdiff.mp hk).2 (Finset.mem_singleton.mpr hk0)).elim
  refine ⟨hPM, hMP, hMM, ?_⟩
  have hdecomp := discrete_quadrant_inclusion_exclusion F
  have htilde : F + discreteRowMean F + discreteColMean F + discreteGlobalMean F =
      discreteQuadrantPP F + discreteQuadrantPM F + discreteQuadrantMP F +
        discreteQuadrantMM F := by
    refine Matrix.ext fun p q ↦ ?_
    have hpq := congr_fun (congr_fun hdecomp p) q
    simp only [Matrix.add_apply, Matrix.sub_apply] at hpq ⊢
    linear_combination hpq
  rw [htilde]
  simp only [Matrix.add_apply]
  have hsplit : ∀ (p : ZMod m) (q : ZMod n),
      starRingEnd ℂ (u p) *
        (discreteQuadrantPP F p q + discreteQuadrantPM F p q +
          discreteQuadrantMP F p q + discreteQuadrantMM F p q) *
        starRingEnd ℂ (v q) =
      starRingEnd ℂ (u p) * discreteQuadrantPP F p q * starRingEnd ℂ (v q) +
        starRingEnd ℂ (u p) * discreteQuadrantPM F p q * starRingEnd ℂ (v q) +
        starRingEnd ℂ (u p) * discreteQuadrantMP F p q * starRingEnd ℂ (v q) +
        starRingEnd ℂ (u p) * discreteQuadrantMM F p q * starRingEnd ℂ (v q) :=
    fun p q ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, mul_add]
  linear_combination hPM + hMP + hMM

/-- Output bundle of Algorithm 2: two pairs of selected poles
`polesA`, `polesB`, `polesC`, `polesD`, real approximation `approx`, and residual `residual`. -/
structure DiscreteRealProductAFDResult (m n : ℕ) where
  /-- First-quadrant first-coordinate poles $\mathbf{a}$. -/
  polesA : List (Metric.ball (0 : ℂ) 1)
  /-- First-quadrant second-coordinate poles $\mathbf{b}$. -/
  polesB : List (Metric.ball (0 : ℂ) 1)
  /-- Reflected-quadrant first-coordinate poles $\mathbf{c}$. -/
  polesC : List (Metric.ball (0 : ℂ) 1)
  /-- Reflected-quadrant second-coordinate poles $\mathbf{d}$. -/
  polesD : List (Metric.ball (0 : ℂ) 1)
  /-- Real-valued $N$-level reconstructed approximation $\tilde{\mathbf{F}}_N$. -/
  approx : Matrix (Fin m) (Fin n) ℝ
  /-- Real-valued residual $r_N = \mathbf{F} - \tilde{\mathbf{F}}_N$. -/
  residual : Matrix (Fin m) (Fin n) ℝ

private def reflectSecondFin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun p q ↦
    if hn : 0 < n then M p ⟨(n - q.1) % n, Nat.mod_lt _ hn⟩ else 0

/-- Algorithm 2 (`\label{realsig}`, lines 642–664): Product AFD on a real-valued 2D discrete
signal $\mathbf{F} \in \mathbb{R}^{m \times n}$ via the augmented signal
$\tilde{\mathbf{F}} = \mathbf{F} + \mathbf{F}_0 + \mathbf{G}_0 + \tilde{c}_{00}$ and its
second-variable reflection
$\tilde{\mathbf{F}}(\cdot, -\cdot) = \tilde{\mathbf{F}}(\cdot, n - \cdot)$. -/
def discreteRealProductAFD {m n : ℕ} (Nt Ns N : ℕ) (F : Matrix (Fin m) (Fin n) ℝ) :
    DiscreteRealProductAFDResult m n :=
  let Fc : Matrix (Fin m) (Fin n) ℂ := F.map (fun x ↦ (x : ℂ))
  let F0 : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun _ q ↦ ((m : ℂ))⁻¹ * ∑ p', Fc p' q
  let G0 : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun p _ ↦ ((n : ℂ))⁻¹ * ∑ q', Fc p q'
  let c00 : Matrix (Fin m) (Fin n) ℂ :=
    Matrix.of fun _ _ ↦ ((m * n : ℂ))⁻¹ * ∑ p', ∑ q', Fc p' q'
  let Ftilde : Matrix (Fin m) (Fin n) ℂ := Fc + F0 + G0 + c00
  let FtildeRefl : Matrix (Fin m) (Fin n) ℂ := reflectSecondFin Ftilde
  let res1 := discreteProductAFD Nt Ns N Ftilde
  let res2 := discreteProductAFD Nt Ns N FtildeRefl
  let approx : Matrix (Fin m) (Fin n) ℝ :=
    (2 : ℝ) • res1.approx.map Complex.re +
      (2 : ℝ) • (reflectSecondFin res2.approx).map Complex.re -
      F0.map Complex.re - G0.map Complex.re - c00.map Complex.re
  { polesA := res1.polesA
    polesB := res1.polesB
    polesC := res2.polesA
    polesD := res2.polesB
    approx := approx
    residual := F - approx }

/-- The real approximation and residual returned by `discreteRealProductAFD` sum to `F`. -/
theorem discreteRealProductAFD_approx_add_residual {m n : ℕ} (Nt Ns N : ℕ)
    (F : Matrix (Fin m) (Fin n) ℝ) :
    (discreteRealProductAFD Nt Ns N F).approx +
      (discreteRealProductAFD Nt Ns N F).residual = F :=
  add_sub_cancel _ _

/-! ### 5. Section V Image Quality Indicators (lines 1162–1170) -/

/-- The Bhattacharyya distance $d(H_1, H_2) =
\sqrt{1 - \frac{\sum_i \sqrt{H_1(i) H_2(i)}}{\sqrt{(\sum_i H_1(i))(\sum_i H_2(i))}}}$ between two
histograms `H₁, H₂ : Fin n → ℝ` (Section V, line 1163). -/
def bhattacharyyaDistance {n : ℕ} (H₁ H₂ : Fin n → ℝ) : ℝ :=
  Real.sqrt (1 - (∑ i, Real.sqrt (H₁ i * H₂ i)) /
    Real.sqrt ((∑ i, H₁ i) * (∑ i, H₂ i)))

/-- Unfolding equation for `bhattacharyyaDistance`. -/
theorem bhattacharyyaDistance_def {n : ℕ} (H₁ H₂ : Fin n → ℝ) :
    bhattacharyyaDistance H₁ H₂ =
      Real.sqrt (1 - (∑ i, Real.sqrt (H₁ i * H₂ i)) /
        Real.sqrt ((∑ i, H₁ i) * (∑ i, H₂ i))) := by
  rw [bhattacharyyaDistance]

/-- `bhattacharyyaDistance` is always nonnegative. -/
theorem bhattacharyyaDistance_nonneg {n : ℕ} (H₁ H₂ : Fin n → ℝ) :
    0 ≤ bhattacharyyaDistance H₁ H₂ :=
  Real.sqrt_nonneg _

/-- `bhattacharyyaDistance` is symmetric in its two histogram arguments. -/
theorem bhattacharyyaDistance_symm {n : ℕ} (H₁ H₂ : Fin n → ℝ) :
    bhattacharyyaDistance H₁ H₂ = bhattacharyyaDistance H₂ H₁ := by
  simp only [bhattacharyyaDistance_def, mul_comm]

/-- The Bhattacharyya distance from a nonnegative histogram with positive total mass to itself
is `0`. -/
theorem bhattacharyyaDistance_self_eq_zero {n : ℕ} {H : Fin n → ℝ}
    (hnonneg : ∀ i, 0 ≤ H i) (hpos : 0 < ∑ i, H i) :
    bhattacharyyaDistance H H = 0 := by
  rw [bhattacharyyaDistance_def]
  have hnum : (∑ i, Real.sqrt (H i * H i)) = ∑ i, H i :=
    Finset.sum_congr rfl fun i _ ↦ Real.sqrt_mul_self (hnonneg i)
  have hden : Real.sqrt ((∑ i, H i) * (∑ i, H i)) = ∑ i, H i :=
    Real.sqrt_mul_self hpos.le
  rw [hnum, hden, div_self hpos.ne', sub_self, Real.sqrt_zero]

/-- Mean squared error $\mathrm{MSE}(\mathbf{F}, \tilde{\mathbf{F}}_N) =
\frac{1}{mn} \sum_{p, q} (\mathbf{F}[p, q] - \tilde{\mathbf{F}}_N[p, q])^2$ (Section V,
line 1169). -/
def imageMSE {m n : ℕ} (F F_approx : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ((m * n : ℝ))⁻¹ * ∑ p : Fin m, ∑ q : Fin n, (F p q - F_approx p q) ^ 2

/-- Unfolding equation for `imageMSE`. -/
theorem imageMSE_def {m n : ℕ} (F F_approx : Matrix (Fin m) (Fin n) ℝ) :
    imageMSE F F_approx =
      ((m * n : ℝ))⁻¹ * ∑ p : Fin m, ∑ q : Fin n, (F p q - F_approx p q) ^ 2 := by
  rw [imageMSE]

/-- `imageMSE` is always nonnegative. -/
theorem imageMSE_nonneg {m n : ℕ} (F F_approx : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ imageMSE F F_approx := by
  rw [imageMSE_def]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `imageMSE` vanishes when the approximation equals the original image. -/
@[simp]
theorem imageMSE_self {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℝ) :
    imageMSE F F = 0 := by
  simp [imageMSE_def]

/-- Peak signal-to-noise ratio $\mathrm{PSNR} = 10 \log_{10}(L^2 / \mathrm{MSE})$ for peak pixel
dynamic range `L` (Section V, line 1168). -/
def imagePSNR {m n : ℕ} (L : ℝ) (F F_approx : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  10 * Real.logb 10 (L ^ 2 / imageMSE F F_approx)

/-- Unfolding equation for `imagePSNR`. -/
theorem imagePSNR_def {m n : ℕ} (L : ℝ) (F F_approx : Matrix (Fin m) (Fin n) ℝ) :
    imagePSNR L F F_approx = 10 * Real.logb 10 (L ^ 2 / imageMSE F F_approx) := by
  rw [imagePSNR]

end Papers.arxiv_1710_09277
