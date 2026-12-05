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

public import Papers.arxiv_1710_09277.TorusHardy
public import Papers.arxiv_1710_09277.ErrorBounds
public import Papers.arxiv_1710_09277.DiscreteAlgorithms
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# 2D Product-Szegő Dictionary, Continuous Product AFD, OGA/Pre-OGA, and Image QA

This module formalizes the remaining continuous and algorithmic results from Sections I, II-A,
II-B, II-C, IV, and V of Gao, Qian, Temlyakov, and Cao, *Aspects of 2D-Adaptive Fourier
Decompositions* (`arXiv:1710.09277`):

1. **1D Szegő dictionary $\mathcal{D}_S$ & 2D Product-Szegő dictionary $\mathcal{A}$**
   (`\label{intro}`, eq. (16) `\label{psd}`): normalized Szegő atoms $e_a$, product-Szegő atoms
   $e_a \otimes e_b$, unit-dictionary verification, and density in $H^2(\mathbb{T})$ and
   $H^2(\mathbb{T}^2)$.
2. **Continuous Product AFD Partial Sums $S_N(f)$ & Shell Energy $\|D_{k_0}(f)\|^2$**
   (`\label{sn}` eq. (5), `\label{Dk}` eq. (6)): telescoping shell decomposition, Parseval shell
   energy formula, and shell index count $2k_0 + 1$ ($2N - 1$ in 1-indexed notation).
3. **OGA Gram–Schmidt properties** (eq. (19) & line 683): `ogaOrthoAtom`, orthogonal remainder
   inner-product identity $\langle g_k, u_k \rangle = \langle g_k, \varphi_k \rangle$, and norm
   bound $\|u_k\| \le \|\varphi_k\|$.
4. **Pre-OGA Boundary Assumption 1, Rational Szegő Derivative Span (eq. (25)),
   and Discrete Pre-OGA Algorithm 3**: boundary vanishing condition, higher
   derivatives of $(1 - \overline{a}z)^{-1}$ in the span of $(1 - \overline{a}z)^{-1}, \dots,
   (1 - \overline{a}z)^{-m}$, and Algorithm 3 with parameter set $\mathbf{P}$ and directional
   derivative replacement on repeated poles.
5. **Section IV Test Signal (eqs. (47)–(48)) & Section V Quality Assessment (MSSIM)**:
   unit-circle boundedness and $L^2(\mathbb{T}^2)$ construction of the Section IV test signal,
   and patch/mean structural similarity (`ssimPatch`, `imageMSSIM`) with circular-symmetric
   $11 \times 11$ Gaussian weights.

All proofs in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Submodule Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_1710_09277

attribute [local instance 10000] instMeasureSpaceUnitAddCircle
  instIsProbabilityMeasureUnitAddCircle

/-! ### 1. 1D Szegő Dictionary $\mathcal{D}_S$ and 2D Product-Szegő Dictionary $\mathcal{A}$ -/

/-- The normalized 1D Szegő kernel $e_a(z) = \frac{\sqrt{1 - |a|^2}}{1 - \overline{a} z}$ in
`TauCeti.HardySpace` for $a \in \mathbb{D}$ (Section I, line 523). -/
def szegoAtom1D (a : Metric.ball (0 : ℂ) 1) : TauCeti.HardySpace :=
  NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel a)

/-- Unfolding equation for `szegoAtom1D`. -/
theorem szegoAtom1D_def (a : Metric.ball (0 : ℂ) 1) :
    szegoAtom1D a = NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel a) := by
  rw [szegoAtom1D]

/-- Every normalized 1D Szegő atom has unit norm in $H^2(\mathbb{T})$. -/
theorem norm_szegoAtom1D (a : Metric.ball (0 : ℂ) 1) : ‖szegoAtom1D a‖ = 1 :=
  TauCeti.HardySpace.norm_normalize_reproducingKernel a

/-- Reproducing inner-product identity $\langle e_a, f \rangle_{H^2} = \sqrt{1 - |a|^2}\, f(a)$. -/
theorem inner_szegoAtom1D (a : Metric.ball (0 : ℂ) 1) (f : TauCeti.HardySpace) :
    ⟪szegoAtom1D a, f⟫_ℂ = (√(1 - ‖(a : ℂ)‖ ^ 2) : ℂ) * f.diskFunction (a : ℂ) :=
  TauCeti.HardySpace.inner_normalize_reproducingKernel a f

/-- Disc-function evaluation $e_a(z) = \frac{\sqrt{1 - |a|^2}}{1 - \overline{a} z}$ for
$\|z\| < 1$. -/
theorem diskFunction_szegoAtom1D (a : Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (szegoAtom1D a).diskFunction z =
      (√(1 - ‖(a : ℂ)‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (a : ℂ) * z)⁻¹ :=
  TauCeti.HardySpace.diskFunction_normalize_reproducingKernel a hz

/-- The 1D Szegő dictionary $\mathcal{D}_S = \{e_a : a \in \mathbb{D}\}$ in $H^2(\mathbb{T})$
(Section I, line 523). -/
def szegoDict1D : Set TauCeti.HardySpace :=
  Set.range szegoAtom1D

/-- Unfolding equation for `szegoDict1D`. -/
theorem szegoDict1D_def : szegoDict1D = Set.range szegoAtom1D := by
  rw [szegoDict1D]

/-- Membership characterization for `szegoDict1D`. -/
theorem mem_szegoDict1D_iff {ψ : TauCeti.HardySpace} :
    ψ ∈ szegoDict1D ↔ ∃ a : Metric.ball (0 : ℂ) 1, szegoAtom1D a = ψ :=
  Iff.rfl

/-- `szegoDict1D` is nonempty. -/
theorem szegoDict1D_nonempty : szegoDict1D.Nonempty :=
  ⟨szegoAtom1D 0, ⟨0, rfl⟩⟩

/-- Every atom in `szegoDict1D` has unit norm in $H^2(\mathbb{T})$. -/
theorem norm_eq_one_of_mem_szegoDict1D {ψ : TauCeti.HardySpace} (hψ : ψ ∈ szegoDict1D) :
    ‖ψ‖ = 1 := by
  rcases hψ with ⟨a, rfl⟩
  exact norm_szegoAtom1D a

/-- Completeness of the 1D Szegő dictionary:
$\overline{\mathrm{span}\,\mathcal{D}_S} = H^2(\mathbb{T})$. -/
theorem topologicalClosure_span_szegoDict1D :
    (Submodule.span ℂ szegoDict1D).topologicalClosure = ⊤ := by
  have horth : (Submodule.span ℂ szegoDict1D)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
    intro z hz
    let a : Metric.ball (0 : ℂ) 1 := ⟨z, hz⟩
    have hinner : ⟪szegoAtom1D a, f⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨a, rfl⟩)
    rw [inner_szegoAtom1D, mul_eq_zero] at hinner
    have ha_lt : ‖(a : ℂ)‖ < 1 := mem_ball_zero_iff.mp hz
    have hpos : 0 < 1 - ‖(a : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (a : ℂ)]
    have hsq_ne : (√(1 - ‖(a : ℂ)‖ ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    exact hinner.resolve_left hsq_ne
  rw [← (Submodule.span ℂ szegoDict1D).orthogonal_orthogonal_eq_closure, horth,
    Submodule.bot_orthogonal_eq_top]

/-- The 2D product-Szegő atom $e_a \otimes e_b \in H^2(\mathbb{T}^2)$ for $a, b \in \mathbb{D}$
(Section II-B, eq. (16) `\label{psd}`, line 671). -/
def productSzegoAtom (a b : Metric.ball (0 : ℂ) 1) : HardySpace2D :=
  tensorHardy2D (szegoAtom1D a) (szegoAtom1D b)

/-- Unfolding equation for `productSzegoAtom`. -/
theorem productSzegoAtom_def (a b : Metric.ball (0 : ℂ) 1) :
    productSzegoAtom a b = tensorHardy2D (szegoAtom1D a) (szegoAtom1D b) := by
  rw [productSzegoAtom]

/-- Every 2D product-Szegő atom has unit norm in $H^2(\mathbb{T}^2)$. -/
theorem norm_productSzegoAtom (a b : Metric.ball (0 : ℂ) 1) :
    ‖productSzegoAtom a b‖ = 1 := by
  rw [productSzegoAtom_def, norm_tensorHardy2D, norm_szegoAtom1D, norm_szegoAtom1D, mul_one]

/-- Inner product between two 2D product-Szegő atoms:
$\langle e_{a_1} \otimes e_{b_1}, e_{a_2} \otimes e_{b_2} \rangle_{H^2(\mathbb{T}^2)} =
\langle e_{a_1}, e_{a_2} \rangle_{H^2(\mathbb{T})}
\langle e_{b_1}, e_{b_2} \rangle_{H^2(\mathbb{T})}$. -/
theorem inner_productSzegoAtom (a₁ b₁ a₂ b₂ : Metric.ball (0 : ℂ) 1) :
    ⟪productSzegoAtom a₁ b₁, productSzegoAtom a₂ b₂⟫_ℂ =
      ⟪szegoAtom1D a₁, szegoAtom1D a₂⟫_ℂ * ⟪szegoAtom1D b₁, szegoAtom1D b₂⟫_ℂ := by
  rw [productSzegoAtom_def, productSzegoAtom_def, inner_tensorHardy2D]

/-- The 2D product-Szegő dictionary $\mathcal{A} = \{e_a \otimes e_b : a, b \in \mathbb{D}\}$
in $H^2(\mathbb{T}^2)$ (Section II-B, eq. (16) `\label{psd}`, line 671). -/
def productSzegoDict : Set HardySpace2D :=
  {ψ | ∃ a b : Metric.ball (0 : ℂ) 1, ψ = productSzegoAtom a b}

/-- Unfolding equation for `productSzegoDict`. -/
theorem productSzegoDict_def :
    productSzegoDict = {ψ | ∃ a b : Metric.ball (0 : ℂ) 1, ψ = productSzegoAtom a b} := by
  rw [productSzegoDict]

/-- Membership characterization for `productSzegoDict`. -/
theorem mem_productSzegoDict_iff {ψ : HardySpace2D} :
    ψ ∈ productSzegoDict ↔ ∃ a b : Metric.ball (0 : ℂ) 1, ψ = productSzegoAtom a b :=
  Iff.rfl

/-- `productSzegoDict` is nonempty. -/
theorem productSzegoDict_nonempty : productSzegoDict.Nonempty :=
  ⟨productSzegoAtom 0 0, ⟨0, 0, rfl⟩⟩

/-- Every atom in `productSzegoDict` has unit norm in $H^2(\mathbb{T}^2)$. -/
theorem norm_eq_one_of_mem_productSzegoDict {ψ : HardySpace2D} (hψ : ψ ∈ productSzegoDict) :
    ‖ψ‖ = 1 := by
  rcases hψ with ⟨a, b, rfl⟩
  exact norm_productSzegoAtom a b

private lemma continuous_tensorHardy2D_right (u : TauCeti.HardySpace) :
    Continuous (fun v : TauCeti.HardySpace ↦ tensorHardy2D u v) := by
  refine Metric.continuous_iff.mpr fun v ε hε ↦ ?_
  refine ⟨ε / (‖u‖ + 1), div_pos hε (by linarith [norm_nonneg u]), fun v' hv' ↦ ?_⟩
  rw [dist_eq_norm] at hv' ⊢
  have hsub : tensorHardy2D u v' - tensorHardy2D u v = tensorHardy2D u (v' - v) := by
    calc
      tensorHardy2D u v' - tensorHardy2D u v
        = tensorHardy2D u (v' - v + v) - tensorHardy2D u v := by rw [sub_add_cancel]
      _ = tensorHardy2D u (v' - v) + tensorHardy2D u v - tensorHardy2D u v := by
          rw [tensorHardy2D_add_right]
      _ = tensorHardy2D u (v' - v) := add_sub_cancel_right _ _
  rw [hsub, norm_tensorHardy2D]
  calc
    ‖u‖ * ‖v' - v‖ ≤ (‖u‖ + 1) * ‖v' - v‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (‖u‖ + 1) * (ε / (‖u‖ + 1)) :=
      mul_lt_mul_of_pos_left hv' (by linarith [norm_nonneg u])
    _ = ε := mul_div_cancel₀ ε (by linarith [norm_nonneg u])

private lemma continuous_tensorHardy2D_left (v : TauCeti.HardySpace) :
    Continuous (fun u : TauCeti.HardySpace ↦ tensorHardy2D u v) := by
  refine Metric.continuous_iff.mpr fun u ε hε ↦ ?_
  refine ⟨ε / (‖v‖ + 1), div_pos hε (by linarith [norm_nonneg v]), fun u' hu' ↦ ?_⟩
  rw [dist_eq_norm] at hu' ⊢
  have hsub : tensorHardy2D u' v - tensorHardy2D u v = tensorHardy2D (u' - u) v := by
    calc
      tensorHardy2D u' v - tensorHardy2D u v
        = tensorHardy2D (u' - u + u) v - tensorHardy2D u v := by rw [sub_add_cancel]
      _ = tensorHardy2D (u' - u) v + tensorHardy2D u v - tensorHardy2D u v := by
          rw [tensorHardy2D_add_left]
      _ = tensorHardy2D (u' - u) v := add_sub_cancel_right _ _
  rw [hsub, norm_tensorHardy2D]
  calc
    ‖u' - u‖ * ‖v‖ ≤ ‖u' - u‖ * (‖v‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (ε / (‖v‖ + 1)) * (‖v‖ + 1) :=
      mul_lt_mul_of_pos_right hu' (by linarith [norm_nonneg v])
    _ = ε := div_mul_cancel₀ ε (by linarith [norm_nonneg v])

/-- Completeness of the 2D product-Szegő dictionary $\mathcal{A}$ in $H^2(\mathbb{T}^2)$:
$\overline{\mathrm{span}\,\mathcal{A}} = H^2(\mathbb{T}^2)$ (Section II-B, line 671). -/
theorem topologicalClosure_span_productSzegoDict :
    (Submodule.span ℂ productSzegoDict).topologicalClosure = ⊤ := by
  have horth : (Submodule.span ℂ productSzegoDict)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have h_atom_left : ∀ (a : Metric.ball (0 : ℂ) 1) (v : TauCeti.HardySpace),
        ⟪tensorHardy2D (szegoAtom1D a) v, f⟫_ℂ = 0 := by
      intro a v
      let K : Submodule ℂ TauCeti.HardySpace :=
        { carrier := {w | ⟪tensorHardy2D (szegoAtom1D a) w, f⟫_ℂ = 0}
          zero_mem' := by
            have h0 : tensorHardy2D (szegoAtom1D a) 0 = 0 := by
              simpa using tensorHardy2D_smul_right (0 : ℂ) (szegoAtom1D a) 0
            simp [h0]
          add_mem' := fun {x y} hx hy ↦ by
            change ⟪tensorHardy2D (szegoAtom1D a) (x + y), f⟫_ℂ = 0
            change ⟪tensorHardy2D (szegoAtom1D a) x, f⟫_ℂ = 0 at hx
            change ⟪tensorHardy2D (szegoAtom1D a) y, f⟫_ℂ = 0 at hy
            rw [tensorHardy2D_add_right, inner_add_left, hx, hy, add_zero]
          smul_mem' := fun c {x} hx ↦ by
            change ⟪tensorHardy2D (szegoAtom1D a) (c • x), f⟫_ℂ = 0
            change ⟪tensorHardy2D (szegoAtom1D a) x, f⟫_ℂ = 0 at hx
            rw [tensorHardy2D_smul_right, inner_smul_left, hx, mul_zero] }
      have hK_closed : IsClosed (K : Set TauCeti.HardySpace) :=
        isClosed_eq ((continuous_tensorHardy2D_right (szegoAtom1D a)).inner continuous_const)
          continuous_const
      have hspan_le : Submodule.span ℂ szegoDict1D ≤ K := by
        rw [Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        exact (Submodule.mem_orthogonal _ _).mp hf _
          (Submodule.subset_span ⟨a, b, rfl⟩)
      have hclos_sub :
          ((Submodule.span ℂ szegoDict1D).topologicalClosure : Set TauCeti.HardySpace) ⊆
            (K : Set TauCeti.HardySpace) :=
        hK_closed.closure_subset_iff.mpr hspan_le
      rw [topologicalClosure_span_szegoDict1D] at hclos_sub
      exact hclos_sub Submodule.mem_top
    have h_all : ∀ (u v : TauCeti.HardySpace), ⟪tensorHardy2D u v, f⟫_ℂ = 0 := by
      intro u v
      let L : Submodule ℂ TauCeti.HardySpace :=
        { carrier := {w | ⟪tensorHardy2D w v, f⟫_ℂ = 0}
          zero_mem' := by
            have h0 : tensorHardy2D 0 v = 0 := by
              simpa using tensorHardy2D_smul_left (0 : ℂ) 0 v
            simp [h0]
          add_mem' := fun {x y} hx hy ↦ by
            change ⟪tensorHardy2D (x + y) v, f⟫_ℂ = 0
            change ⟪tensorHardy2D x v, f⟫_ℂ = 0 at hx
            change ⟪tensorHardy2D y v, f⟫_ℂ = 0 at hy
            rw [tensorHardy2D_add_left, inner_add_left, hx, hy, add_zero]
          smul_mem' := fun c {x} hx ↦ by
            change ⟪tensorHardy2D (c • x) v, f⟫_ℂ = 0
            change ⟪tensorHardy2D x v, f⟫_ℂ = 0 at hx
            rw [tensorHardy2D_smul_left, inner_smul_left, hx, mul_zero] }
      have hL_closed : IsClosed (L : Set TauCeti.HardySpace) :=
        isClosed_eq ((continuous_tensorHardy2D_left v).inner continuous_const) continuous_const
      have hspan_le : Submodule.span ℂ szegoDict1D ≤ L := by
        rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact h_atom_left a v
      have hclos_sub :
          ((Submodule.span ℂ szegoDict1D).topologicalClosure : Set TauCeti.HardySpace) ⊆
            (L : Set TauCeti.HardySpace) :=
        hL_closed.closure_subset_iff.mpr hspan_le
      rw [topologicalClosure_span_szegoDict1D] at hclos_sub
      exact hclos_sub Submodule.mem_top
    apply HardySpace2D.ext
    intro k l hk hl
    have hkl := h_all (TauCeti.hardyBasis k.toNat) (TauCeti.hardyBasis l.toNat)
    change ⟪(tensorHardy2D (TauCeti.hardyBasis k.toNat) (TauCeti.hardyBasis l.toNat) : L2Torus2),
      (f : L2Torus2)⟫_ℂ = 0 at hkl
    rw [tensorHardy2D_hardyBasis, inner_fourierMode2D_left,
      Int.toNat_of_nonneg hk, Int.toNat_of_nonneg hl] at hkl
    rw [Submodule.coe_zero, fourierCoeff2D_zero]
    exact hkl
  rw [← (Submodule.span ℂ productSzegoDict).orthogonal_orthogonal_eq_closure, horth,
    Submodule.bot_orthogonal_eq_top]

/-! ### 2. Continuous Product AFD Partial Sums $S_N(f)$ and Shell Energy $\|D_{k_0}(f)\|^2$ -/

/-- The $N$-level continuous Product AFD partial sum
$S_N(f) = \sum_{0 \le k, l < N} \langle B_k^{\mathbf{a}} \otimes B_l^{\mathbf{b}}, f \rangle
B_k^{\mathbf{a}} \otimes B_l^{\mathbf{b}}$ in $H^2(\mathbb{T}^2)$ (`\label{sn}`, eq. (5)). -/
def productAFDPartialSum (a b : ℕ → Metric.ball (0 : ℂ) 1) (f : HardySpace2D) (N : ℕ) :
    HardySpace2D :=
  ∑ p : Fin N × Fin N,
    ⟪takenakaMalmquist2D (fun i : Fin N ↦ a i.1) (fun j : Fin N ↦ b j.1) p.1 p.2, f⟫_ℂ •
      takenakaMalmquist2D (fun i : Fin N ↦ a i.1) (fun j : Fin N ↦ b j.1) p.1 p.2

/-- Unfolding equation for `productAFDPartialSum`. -/
theorem productAFDPartialSum_def (a b : ℕ → Metric.ball (0 : ℂ) 1) (f : HardySpace2D) (N : ℕ) :
    productAFDPartialSum a b f N =
      ∑ p : Fin N × Fin N,
        ⟪takenakaMalmquist2D (fun i : Fin N ↦ a i.1) (fun j : Fin N ↦ b j.1) p.1 p.2, f⟫_ℂ •
          takenakaMalmquist2D (fun i : Fin N ↦ a i.1) (fun j : Fin N ↦ b j.1) p.1 p.2 := by
  rw [productAFDPartialSum]

/-- At level `N = 0`, `productAFDPartialSum a b f 0 = 0`. -/
@[simp]
theorem productAFDPartialSum_zero (a b : ℕ → Metric.ball (0 : ℂ) 1) (f : HardySpace2D) :
    productAFDPartialSum a b f 0 = 0 := by
  simp [productAFDPartialSum_def]

/-- The $k_0$-th continuous Product AFD shell $D_{k_0}(f) = S_{k_0 + 1}(f) - S_{k_0}(f)$
(`\label{sn}`, eq. (5), 0-indexed). -/
def productAFDShell (a b : ℕ → Metric.ball (0 : ℂ) 1) (f : HardySpace2D) (k₀ : ℕ) :
    HardySpace2D :=
  productAFDPartialSum a b f (k₀ + 1) - productAFDPartialSum a b f k₀

/-- Unfolding equation for `productAFDShell`. -/
theorem productAFDShell_def (a b : ℕ → Metric.ball (0 : ℂ) 1) (f : HardySpace2D) (k₀ : ℕ) :
    productAFDShell a b f k₀ =
      productAFDPartialSum a b f (k₀ + 1) - productAFDPartialSum a b f k₀ := by
  rw [productAFDShell]

/-- Telescoping shell decomposition $\sum_{k < N} D_k(f) = S_N(f)$ (`\label{sn}`, eq. (5)). -/
theorem sum_productAFDShell_eq_partialSum (a b : ℕ → Metric.ball (0 : ℂ) 1) (f : HardySpace2D)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, productAFDShell a b f k = productAFDPartialSum a b f N := by
  simp only [productAFDShell_def]
  rw [Finset.sum_range_sub (fun k ↦ productAFDPartialSum a b f k) N, productAFDPartialSum_zero,
    sub_zero]

private lemma takenakaMalmquist2D_prefix_castSucc (a b : ℕ → Metric.ball (0 : ℂ) 1) (k₀ : ℕ)
    (i j : Fin k₀) :
    takenakaMalmquist2D (fun r : Fin (k₀ + 1) ↦ a r.1) (fun s : Fin (k₀ + 1) ↦ b s.1)
        i.castSucc j.castSucc =
      takenakaMalmquist2D (fun r : Fin k₀ ↦ a r.1) (fun s : Fin k₀ ↦ b s.1) i j := by
  have ha : (fun r : Fin (k₀ + 1) ↦ a r.1) = Fin.snoc (fun r : Fin k₀ ↦ a r.1) (a k₀) := by
    ext r
    cases r using Fin.lastCases <;> simp
  have hb : (fun s : Fin (k₀ + 1) ↦ b s.1) = Fin.snoc (fun s : Fin k₀ ↦ b s.1) (b k₀) := by
    ext s
    cases s using Fin.lastCases <;> simp
  rw [takenakaMalmquist2D_apply, takenakaMalmquist2D_apply, ha, hb,
    TauCeti.takenakaMalmquist_castSucc, TauCeti.takenakaMalmquist_castSucc]

/-- Shell expansion of `productAFDShell a b f k₀` over pairs `(p.1, p.2)` with
`max p.1.1 p.2.1 = k₀`. -/
theorem productAFDShell_eq_sum_filter (a b : ℕ → Metric.ball (0 : ℂ) 1) (f : HardySpace2D)
    (k₀ : ℕ) :
    productAFDShell a b f k₀ =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (k₀ + 1) × Fin (k₀ + 1))).filter
        (fun p ↦ max p.1.1 p.2.1 = k₀),
        ⟪takenakaMalmquist2D (fun i : Fin (k₀ + 1) ↦ a i.1)
            (fun j : Fin (k₀ + 1) ↦ b j.1) p.1 p.2, f⟫_ℂ •
          takenakaMalmquist2D (fun i : Fin (k₀ + 1) ↦ a i.1)
            (fun j : Fin (k₀ + 1) ↦ b j.1) p.1 p.2 := by
  rw [productAFDShell_def, productAFDPartialSum_def]
  have huniv : (Finset.univ : Finset (Fin (k₀ + 1) × Fin (k₀ + 1))) =
      Finset.univ ×ˢ Finset.univ := by
    ext p
    simp
  rw [huniv, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ ×ˢ Finset.univ : Finset (Fin (k₀ + 1) × Fin (k₀ + 1)))
    (fun p ↦ max p.1.1 p.2.1 = k₀)]
  have hprev :
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (k₀ + 1) × Fin (k₀ + 1))).filter
        (fun p ↦ ¬ max p.1.1 p.2.1 = k₀),
        ⟪takenakaMalmquist2D (fun i : Fin (k₀ + 1) ↦ a i.1)
            (fun j : Fin (k₀ + 1) ↦ b j.1) p.1 p.2, f⟫_ℂ •
          takenakaMalmquist2D (fun i : Fin (k₀ + 1) ↦ a i.1)
            (fun j : Fin (k₀ + 1) ↦ b j.1) p.1 p.2) =
      productAFDPartialSum a b f k₀ := by
    rw [productAFDPartialSum_def]
    refine (Finset.sum_bij
      (g := fun p : Fin (k₀ + 1) × Fin (k₀ + 1) ↦
        ⟪takenakaMalmquist2D (fun i : Fin (k₀ + 1) ↦ a i.1)
            (fun j : Fin (k₀ + 1) ↦ b j.1) p.1 p.2, f⟫_ℂ •
          takenakaMalmquist2D (fun i : Fin (k₀ + 1) ↦ a i.1)
            (fun j : Fin (k₀ + 1) ↦ b j.1) p.1 p.2)
      (fun (q : Fin k₀ × Fin k₀) _ ↦ (q.1.castSucc, q.2.castSucc)) ?_ ?_ ?_ ?_).symm
    · intro q _
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
        Fin.val_castSucc, true_and]
      have h1 : q.1.1 < k₀ := q.1.2
      have h2 : q.2.1 < k₀ := q.2.2
      omega
    · intro q₁ _ q₂ _ h
      exact Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1)
        (Fin.castSucc_injective _ (Prod.mk.inj h).2)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
        true_and] at hp
      have h1 : p.1.1 < k₀ := by
        have := p.1.2
        have := p.2.2
        omega
      have h2 : p.2.1 < k₀ := by
        have := p.1.2
        have := p.2.2
        omega
      refine ⟨(⟨p.1.1, h1⟩, ⟨p.2.1, h2⟩), Finset.mem_univ _, ?_⟩
      ext <;> rfl
    · intro q _
      rw [takenakaMalmquist2D_prefix_castSucc]
  rw [hprev, add_sub_cancel_right]

private lemma norm_sq_add_of_inner_eq_zero {x y : HardySpace2D} (horth : ⟪x, y⟫_ℂ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hyx : ⟪y, x⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hc : ((‖x + y‖ ^ 2 : ℝ) : ℂ) = ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ((‖x + y‖ ^ 2 : ℝ) : ℂ) = ⟪x + y, x + y⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have h2 : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have h3 : ((‖y‖ ^ 2 : ℝ) : ℂ) = ⟪y, y⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h1, inner_add_left, inner_add_right, inner_add_right, horth, hyx, ← h2, ← h3]
    push_cast
    ring
  exact Complex.ofReal_injective hc

private lemma norm_sq_sum_smul_of_orthonormal {ι : Type*}
    {e : ι → HardySpace2D} (he : Orthonormal ℂ e) (S : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ S, c i • e i‖ ^ 2 = ∑ i ∈ S, ‖c i‖ ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_sq_add_of_inner_eq_zero]
    · rw [norm_smul, he.1 a, mul_one, ih]
    · rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp he a i,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero, mul_zero]

/-- Parseval shell energy identity (`\label{Dk}`, eq. (6)):
$\|D_{k_0}(f)\|^2 = \sum_{\max\{k, l\} = k_0} |\langle B_k^{\tilde{\mathbf{a}}} \otimes
B_l^{\tilde{\mathbf{b}}}, f \rangle|^2$. -/
theorem norm_sq_productAFDShell (a b : ℕ → Metric.ball (0 : ℂ) 1) (f : HardySpace2D) (k₀ : ℕ) :
    ‖productAFDShell a b f k₀‖ ^ 2 =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (k₀ + 1) × Fin (k₀ + 1))).filter
        (fun p ↦ max p.1.1 p.2.1 = k₀),
        ‖⟪takenakaMalmquist2D (fun i : Fin (k₀ + 1) ↦ a i.1)
            (fun j : Fin (k₀ + 1) ↦ b j.1) p.1 p.2, f⟫_ℂ‖ ^ 2 := by
  rw [productAFDShell_eq_sum_filter]
  exact norm_sq_sum_smul_of_orthonormal
    (orthonormal_takenakaMalmquist2D (fun i : Fin (k₀ + 1) ↦ a i.1)
      (fun j : Fin (k₀ + 1) ↦ b j.1)) _ _

/-- Number of index pairs in the $k_0$-th Product AFD shell is $2 k_0 + 1$ ($2N - 1$ for
1-indexed $N = k_0 + 1$, Section II-A, line 575). -/
theorem card_productAFDShellIndices (k₀ : ℕ) :
    ((Finset.univ ×ˢ Finset.univ : Finset (Fin (k₀ + 1) × Fin (k₀ + 1))).filter
      (fun p ↦ max p.1.1 p.2.1 = k₀)).card = 2 * k₀ + 1 := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ ×ˢ Finset.univ : Finset (Fin (k₀ + 1) × Fin (k₀ + 1))))
    (p := fun p ↦ max p.1.1 p.2.1 = k₀)
  have htot : (Finset.univ ×ˢ Finset.univ : Finset (Fin (k₀ + 1) × Fin (k₀ + 1))).card =
      (k₀ + 1) * (k₀ + 1) := by
    simp
  have hneg :
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin (k₀ + 1) × Fin (k₀ + 1))).filter
        (fun p ↦ ¬ max p.1.1 p.2.1 = k₀)).card = k₀ * k₀ := by
    have hbij :
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin (k₀ + 1) × Fin (k₀ + 1))).filter
          (fun p ↦ ¬ max p.1.1 p.2.1 = k₀)).card =
        (Finset.univ : Finset (Fin k₀ × Fin k₀)).card := by
      refine Finset.card_bij
        (t := (Finset.univ : Finset (Fin k₀ × Fin k₀)))
        (fun p hp ↦
          let h1 : p.1.1 < k₀ := by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
              true_and] at hp
            have := p.1.2; have := p.2.2; omega
          let h2 : p.2.1 < k₀ := by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
              true_and] at hp
            have := p.1.2; have := p.2.2; omega
          (⟨p.1.1, h1⟩, ⟨p.2.1, h2⟩)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ _ p₂ _ h
        have h1 : p₁.1.1 = p₂.1.1 := congrArg (Fin.val : Fin k₀ → ℕ) (Prod.mk.inj h).1
        have h2 : p₁.2.1 = p₂.2.1 := congrArg (Fin.val : Fin k₀ → ℕ) (Prod.mk.inj h).2
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      · intro q _
        refine ⟨(q.1.castSucc, q.2.castSucc), ?_, by ext <;> rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
          Fin.val_castSucc, true_and]
        have := q.1.2; have := q.2.2; omega
    simpa using hbij
  linarith

/-! ### 3. OGA Gram–Schmidt Properties (eq. (19) & line 683) -/

section OGAGramSchmidt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The unnormalized Gram–Schmidt vector
$u_k = \varphi_k - P_{H_{k-1}}(\varphi_k)$ in OGA (Section II-B, eq. (19), line 681). -/
def ogaOrthoAtom (φ : ℕ → H) (k : ℕ) : H :=
  φ k - (prefixSpan φ k).starProjection (φ k)

/-- Unfolding equation for `ogaOrthoAtom`. -/
theorem ogaOrthoAtom_def (φ : ℕ → H) (k : ℕ) :
    ogaOrthoAtom φ k = φ k - (prefixSpan φ k).starProjection (φ k) := by
  rw [ogaOrthoAtom]

/-- At step `k = 0`, `ogaOrthoAtom φ 0 = φ 0`. -/
@[simp]
theorem ogaOrthoAtom_zero (φ : ℕ → H) : ogaOrthoAtom φ 0 = φ 0 := by
  simp [ogaOrthoAtom_def]

/-- `ogaOrthoAtom φ k` is orthogonal to `prefixSpan φ k`. -/
theorem ogaOrthoAtom_mem_orthogonal (φ : ℕ → H) (k : ℕ) :
    ogaOrthoAtom φ k ∈ (prefixSpan φ k)ᗮ :=
  (prefixSpan φ k).sub_starProjection_mem_orthogonal (φ k)

/-- Inner-product identity for the OGA orthogonal remainder
$g_k = \mathrm{orthoRemainder}\,\varphi\,f\,k$:
$\langle g_k, u_k \rangle = \langle g_k, \varphi_k \rangle$ (Section II-B, line 683). -/
theorem inner_orthoRemainder_ogaOrthoAtom (φ : ℕ → H) (f : H) (k : ℕ) :
    ⟪orthoRemainder φ f k, ogaOrthoAtom φ k⟫_ℂ = ⟪orthoRemainder φ f k, φ k⟫_ℂ := by
  rw [ogaOrthoAtom_def, inner_sub_right,
    inner_orthoRemainder_of_mem ((prefixSpan φ k).starProjection_apply_mem (φ k)), sub_zero]

/-- Orthogonal projection contracts norms: $\|u_k\| \le \|\varphi_k\|$ (Section II-B, line 683). -/
theorem norm_ogaOrthoAtom_le (φ : ℕ → H) (k : ℕ) :
    ‖ogaOrthoAtom φ k‖ ≤ ‖φ k‖ := by
  have hpyth := (prefixSpan φ k).norm_sq_eq_add_norm_sq_starProjection (φ k)
  rw [(prefixSpan φ k).starProjection_orthogonal_val (φ k), ← ogaOrthoAtom_def] at hpyth
  nlinarith [norm_nonneg (ogaOrthoAtom φ k), norm_nonneg (φ k),
    sq_nonneg ‖(prefixSpan φ k).starProjection (φ k)‖]

/-- When `φ k` belongs to a unit dictionary `D`, `‖ogaOrthoAtom φ k‖ ≤ 1` (line 683). -/
theorem norm_ogaOrthoAtom_le_one {D : Set H} (hD : IsUnitDictionary D) {φ : ℕ → H}
    (hφ : ∀ k, φ k ∈ D) (k : ℕ) :
    ‖ogaOrthoAtom φ k‖ ≤ 1 :=
  (norm_ogaOrthoAtom_le φ k).trans_eq (hD.norm_eq_one (hφ k))

/-- If `φ k ∉ prefixSpan φ k`, then `ogaOrthoAtom φ k ≠ 0` (`0 < ‖u_k‖`, line 683). -/
theorem ogaOrthoAtom_ne_zero_of_notMem {φ : ℕ → H} {k : ℕ}
    (hk : φ k ∉ prefixSpan φ k) :
    ogaOrthoAtom φ k ≠ 0 := by
  intro hzero
  rw [ogaOrthoAtom_def, sub_eq_zero] at hzero
  exact hk ((prefixSpan φ k).starProjection_eq_self_iff.mp hzero.symm)

end OGAGramSchmidt

/-! ### 4. Section II-C: Assumption 1, Rational Szegő Derivative Span
(`eq. (25)`), and Discrete Pre-OGA Algorithm 3 -/

/-- Finite-dimensional subspace spanned by a finite tuple of parametrized dictionary atoms
$\{\kappa(a_0), \dots, \kappa(a_{j-1})\}$. -/
def parametrizedAtomSpan {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : ℕ} (κ : P → H) (a : Fin j → P) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun i ↦ κ (a i))

instance instFiniteDimensionalParametrizedAtomSpan {H P : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {j : ℕ} (κ : P → H) (a : Fin j → P) :
    FiniteDimensional ℂ (parametrizedAtomSpan κ a) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Assumption 1 (Section II-C, line 698): for any previously chosen parameters
$a_1, \dots, a_j \in \mathrm{A}$ and any $g \in \mathcal{H}$, the pairing
$|\langle g, \xi_{j+1}^{\kappa_a} \rangle|$ vanishes as $a \in \mathrm{A}$ approaches the
boundary $\partial \mathrm{A}$. -/
def PreOGABoundaryVanishing {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace P] (A : Set P) (κ : A → H) : Prop :=
  ∀ (j : ℕ) (a : Fin j → A) (g : H) (x : P), x ∈ frontier A →
    Tendsto (fun p : A ↦ ‖⟪g, preOrthogonalCandidate (parametrizedAtomSpan κ a) (κ p)⟫_ℂ‖)
      (comap Subtype.val (𝓝 x)) (𝓝 0)

/-- Unfolding equation for `PreOGABoundaryVanishing`. -/
theorem preOGABoundaryVanishing_def {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace P] (A : Set P) (κ : A → H) :
    PreOGABoundaryVanishing A κ ↔
      ∀ (j : ℕ) (a : Fin j → A) (g : H) (x : P), x ∈ frontier A →
        Tendsto (fun p : A ↦ ‖⟪g, preOrthogonalCandidate (parametrizedAtomSpan κ a) (κ p)⟫_ℂ‖)
          (comap Subtype.val (𝓝 x)) (𝓝 0) :=
  Iff.rfl

/-- On the open unit disc `Metric.ball (0 : ℂ) 1`, `PreOGABoundaryVanishing` quantifies over
boundary points `x ∈ Metric.sphere (0 : ℂ) 1`. -/
theorem preOGABoundaryVanishing_unitBall_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (κ : Metric.ball (0 : ℂ) 1 → H) :
    PreOGABoundaryVanishing (Metric.ball (0 : ℂ) 1) κ ↔
      ∀ (j : ℕ) (a : Fin j → Metric.ball (0 : ℂ) 1) (g : H) (x : ℂ),
        x ∈ Metric.sphere (0 : ℂ) 1 →
        Tendsto (fun p : Metric.ball (0 : ℂ) 1 ↦
          ‖⟪g, preOrthogonalCandidate (parametrizedAtomSpan κ a) (κ p)⟫_ℂ‖)
          (comap Subtype.val (𝓝 x)) (𝓝 0) := by
  rw [preOGABoundaryVanishing_def, frontier_ball (0 : ℂ) one_ne_zero]

/-- The $(k+1)$-th Szegő power atom $z \mapsto (1 - \overline{a} z)^{-(k+1)}$ realized in
`TauCeti.HardySpace` via the analytic Toeplitz operator `TauCeti.toeplitz`
(Section II-C, eq. (25), line 722). -/
def szegoPowerAtom1D (a : Metric.ball (0 : ℂ) 1) (k : ℕ) : TauCeti.HardySpace :=
  TauCeti.toeplitz ((TauCeti.invOneSubConjMulLp a) ^ (k + 1)) (TauCeti.hardyBasis 0)

/-- Unfolding equation for `szegoPowerAtom1D`. -/
theorem szegoPowerAtom1D_def (a : Metric.ball (0 : ℂ) 1) (k : ℕ) :
    szegoPowerAtom1D a k =
      TauCeti.toeplitz ((TauCeti.invOneSubConjMulLp a) ^ (k + 1)) (TauCeti.hardyBasis 0) := by
  rw [szegoPowerAtom1D]

private lemma diskFunction_hardyBasis_zero {z : ℂ} (hz : ‖z‖ < 1) :
    (TauCeti.hardyBasis 0).diskFunction z = 1 := by
  have h0 : TauCeti.HardySpace.reproducingKernel (0 : Metric.ball (0 : ℂ) 1) =
      TauCeti.hardyBasis 0 := by
    apply TauCeti.hardyBasis.repr.injective
    ext n
    rw [TauCeti.HardySpace.hardyBasis_repr_reproducingKernel, HilbertBasis.repr_self,
      lp.single_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [zero_pow hn, hn.symm]
  rw [← h0, TauCeti.HardySpace.diskFunction_reproducingKernel 0 hz]
  simp

/-- Disc-function formula for `szegoPowerAtom1D`:
`(szegoPowerAtom1D a k).diskFunction z = ((1 - starRingEnd ℂ (a : ℂ) * z)⁻¹) ^ (k + 1)`
for `‖z‖ < 1`. -/
theorem diskFunction_szegoPowerAtom1D (a : Metric.ball (0 : ℂ) 1) (k : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (szegoPowerAtom1D a k).diskFunction z =
      ((1 - starRingEnd ℂ (a : ℂ) * z)⁻¹) ^ (k + 1) := by
  induction k with
  | zero =>
    rw [szegoPowerAtom1D_def, zero_add, pow_one, pow_one,
      TauCeti.diskFunction_toeplitz_invOneSubConjMulLp a (TauCeti.hardyBasis 0) hz,
      diskFunction_hardyBasis_zero hz, mul_one]
  | succ k ih =>
    have hmem : (TauCeti.invOneSubConjMulLp a) ^ (k + 1) ∈ TauCeti.hardyMultiplierAlgebra :=
      Subalgebra.pow_mem _ (TauCeti.invOneSubConjMulLp_mem_hardyMultiplierAlgebra a) (k + 1)
    rw [szegoPowerAtom1D_def, pow_succ',
      ← TauCeti.toeplitz_comp_of_analytic _ _
        ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp hmem),
      ContinuousLinearMap.comp_apply,
      TauCeti.diskFunction_toeplitz_invOneSubConjMulLp a _ hz, ← szegoPowerAtom1D_def, ih,
      pow_succ']
    ring

/-- For `k = 0`, `szegoPowerAtom1D a 0` coincides with the unnormalized Szegő reproducing kernel
`TauCeti.HardySpace.reproducingKernel a`. -/
theorem szegoPowerAtom1D_zero (a : Metric.ball (0 : ℂ) 1) :
    szegoPowerAtom1D a 0 = TauCeti.HardySpace.reproducingKernel a := by
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hz',
    ← neg_one_smul ℂ (TauCeti.HardySpace.reproducingKernel a),
    TauCeti.HardySpace.diskFunction_smul, diskFunction_szegoPowerAtom1D a 0 hz',
    TauCeti.HardySpace.diskFunction_reproducingKernel a hz', Pi.zero_apply]
  ring

private lemma one_sub_conj_mul_ne_zero_of_ball (a : Metric.ball (0 : ℂ) 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    1 - starRingEnd ℂ (a : ℂ) * z ≠ 0 := by
  intro h0
  have heq : starRingEnd ℂ (a : ℂ) * z = 1 := sub_eq_zero.mp h0 |>.symm
  have hnorm := congrArg norm heq
  rw [norm_mul, Complex.norm_conj, norm_one] at hnorm
  have ha : ‖(a : ℂ)‖ < 1 := mem_ball_zero_iff.mp a.2
  nlinarith [norm_nonneg (a : ℂ), norm_nonneg z]

private lemma hasDerivAt_szegoPowerTerm (a : Metric.ball (0 : ℂ) 1) (k : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt
      (fun w : ℂ ↦ (k.factorial : ℂ) * (starRingEnd ℂ (a : ℂ)) ^ k *
        ((1 - starRingEnd ℂ (a : ℂ) * w)⁻¹) ^ (k + 1))
      (((k + 1).factorial : ℂ) * (starRingEnd ℂ (a : ℂ)) ^ (k + 1) *
        ((1 - starRingEnd ℂ (a : ℂ) * z)⁻¹) ^ (k + 2)) z := by
  have hden : 1 - starRingEnd ℂ (a : ℂ) * z ≠ 0 := one_sub_conj_mul_ne_zero_of_ball a hz
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - starRingEnd ℂ (a : ℂ) * w)
      (-starRingEnd ℂ (a : ℂ)) z := by
    simpa using (hasDerivAt_id z).const_mul (starRingEnd ℂ (a : ℂ)) |>.const_sub (1 : ℂ)
  have hinv : HasDerivAt (fun w : ℂ ↦ (1 - starRingEnd ℂ (a : ℂ) * w)⁻¹)
      (-(-starRingEnd ℂ (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z) ^ 2) z :=
    hlin.inv hden
  have hpow := (hinv.pow (k + 1)).const_mul ((k.factorial : ℂ) * (starRingEnd ℂ (a : ℂ)) ^ k)
  refine hpow.congr_deriv ?_
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp [hden]

/-- Higher-order complex derivative formula for $w \mapsto (1 - \overline{a} w)^{-1}$ on
$\mathbb{D}$:
$\frac{d^m}{dz^m} (1 - \overline{a} z)^{-1} = m!\, \overline{a}^m (1 - \overline{a} z)^{-(m+1)}$
(Section II-C, eq. (25), line 723). -/
theorem iteratedDeriv_inv_one_sub_conj_mul (a : Metric.ball (0 : ℂ) 1) (m : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedDeriv m (fun w : ℂ ↦ (1 - starRingEnd ℂ (a : ℂ) * w)⁻¹) z =
      (m.factorial : ℂ) * (starRingEnd ℂ (a : ℂ)) ^ m *
        ((1 - starRingEnd ℂ (a : ℂ) * z)⁻¹) ^ (m + 1) := by
  induction m generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : Set.EqOn
        (iteratedDeriv k (fun w : ℂ ↦ (1 - starRingEnd ℂ (a : ℂ) * w)⁻¹))
        (fun w : ℂ ↦ (k.factorial : ℂ) * (starRingEnd ℂ (a : ℂ)) ^ k *
          ((1 - starRingEnd ℂ (a : ℂ) * w)⁻¹) ^ (k + 1))
        (Metric.ball 0 1) := by
      intro w hw
      exact ih (mem_ball_zero_iff.mp hw)
    have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z :=
      Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)
    have hev : iteratedDeriv k (fun w : ℂ ↦ (1 - starRingEnd ℂ (a : ℂ) * w)⁻¹) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (k.factorial : ℂ) * (starRingEnd ℂ (a : ℂ)) ^ k *
          ((1 - starRingEnd ℂ (a : ℂ) * w)⁻¹) ^ (k + 1) :=
      Filter.eventuallyEq_of_mem hnhds heq
    rw [hev.deriv_eq, (hasDerivAt_szegoPowerTerm a k hz).deriv]

/-- The $m$-th complex derivative of the Szegő kernel $w \mapsto (1 - \overline{a} w)^{-1}$
realized as an element of `TauCeti.HardySpace` (Section II-C, eq. (25), line 723). -/
def szegoDerivAtom1D (a : Metric.ball (0 : ℂ) 1) (m : ℕ) : TauCeti.HardySpace :=
  ((m.factorial : ℂ) * (starRingEnd ℂ (a : ℂ)) ^ m) • szegoPowerAtom1D a m

/-- Unfolding equation for `szegoDerivAtom1D`. -/
theorem szegoDerivAtom1D_def (a : Metric.ball (0 : ℂ) 1) (m : ℕ) :
    szegoDerivAtom1D a m =
      ((m.factorial : ℂ) * (starRingEnd ℂ (a : ℂ)) ^ m) • szegoPowerAtom1D a m := by
  rw [szegoDerivAtom1D]

/-- The disc function of `szegoDerivAtom1D a m` equals the $m$-th complex derivative of
$w \mapsto (1 - \overline{a} w)^{-1}$ on `Metric.ball (0 : ℂ) 1`. -/
theorem diskFunction_szegoDerivAtom1D (a : Metric.ball (0 : ℂ) 1) (m : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (szegoDerivAtom1D a m).diskFunction z =
      iteratedDeriv m (fun w : ℂ ↦ (1 - starRingEnd ℂ (a : ℂ) * w)⁻¹) z := by
  rw [szegoDerivAtom1D_def, TauCeti.HardySpace.diskFunction_smul,
    diskFunction_szegoPowerAtom1D a m hz, iteratedDeriv_inv_one_sub_conj_mul a m hz]

/-- Every $m$-th derivative (`m < n`) of the Szegő kernel at $a \in \mathbb{D}$ lies in the
linear span of $(1 - \overline{a} z)^{-1}, \dots, (1 - \overline{a} z)^{-n}$
(Section II-C, eq. (25), line 723). -/
theorem szegoDerivAtom1D_mem_span_power (a : Metric.ball (0 : ℂ) 1) {m n : ℕ} (hmn : m < n) :
    szegoDerivAtom1D a m ∈
      Submodule.span ℂ (Set.range fun j : Fin n ↦ szegoPowerAtom1D a j.1) := by
  rw [szegoDerivAtom1D_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, hmn⟩, rfl⟩)

/-- Normalized discrete 2D inner product
$\frac{1}{mn} \sum_{p, q} \overline{\mathbf{A}[p, q]} \mathbf{B}[p, q]$ on
`Matrix (Fin m) (Fin n) ℂ` (Section II-A, eq. (7) `\label{innp2}`). -/
def discreteMatrixInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) : ℂ :=
  ((m * n : ℂ))⁻¹ * ∑ p : Fin m, ∑ q : Fin n, starRingEnd ℂ (A p q) * B p q

/-- Unfolding equation for `discreteMatrixInner`. -/
theorem discreteMatrixInner_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    discreteMatrixInner A B =
      ((m * n : ℂ))⁻¹ * ∑ p : Fin m, ∑ q : Fin n, starRingEnd ℂ (A p q) * B p q := by
  rw [discreteMatrixInner]

/-- `discreteMatrixInner` on a rank-one matrix `discreteRankOne 1 u v` equals `discreteInner2D`. -/
theorem discreteMatrixInner_rankOne_left {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ)
    (F : Matrix (Fin m) (Fin n) ℂ) :
    discreteMatrixInner (discreteRankOne 1 u v) F = discreteInner2D u v F := by
  rw [discreteMatrixInner_def, discreteInner2D_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [discreteRankOne_apply, one_mul, map_mul]
  ring

/-- Normalized discrete squared $L^2$ norm
$\frac{1}{mn} \sum_{p, q} |\mathbf{A}[p, q]|^2$ on `Matrix (Fin m) (Fin n) ℂ`. -/
def discreteMatrixNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ((m * n : ℝ))⁻¹ * ∑ p : Fin m, ∑ q : Fin n, ‖A p q‖ ^ 2

/-- Unfolding equation for `discreteMatrixNormSq`. -/
theorem discreteMatrixNormSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    discreteMatrixNormSq A =
      ((m * n : ℝ))⁻¹ * ∑ p : Fin m, ∑ q : Fin n, ‖A p q‖ ^ 2 := by
  rw [discreteMatrixNormSq]

/-- `discreteMatrixNormSq` is always nonnegative. -/
theorem discreteMatrixNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    0 ≤ discreteMatrixNormSq A := by
  rw [discreteMatrixNormSq_def]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Discrete 2D product-Szegő atom $\psi_{(a, b)} = \mathbf{e}_a \otimes \mathbf{e}_b$ sampled
on the uniform $m \times n$ torus grid (Section II-C, Algorithm 3 `\label{poga}`, line 734). -/
def discreteProductSzegoAtom (m n : ℕ) (a b : Metric.ball (0 : ℂ) 1) :
    Matrix (Fin m) (Fin n) ℂ :=
  discreteRankOne 1 (discreteTMVector m [a] 0) (discreteTMVector n [b] 0)

/-- Unfolding equation for `discreteProductSzegoAtom`. -/
theorem discreteProductSzegoAtom_def (m n : ℕ) (a b : Metric.ball (0 : ℂ) 1) :
    discreteProductSzegoAtom m n a b =
      discreteRankOne 1 (discreteTMVector m [a] 0) (discreteTMVector n [b] 0) := by
  rw [discreteProductSzegoAtom]

/-- Discrete directional derivative $(\partial_v e_a)(e^{2\pi i p / m})$ of the 1D normalized
Szegő atom $e_a(z) = \sqrt{1 - |a|^2}(1 - \overline{a} z)^{-1}$ with respect to $a \in \mathbb{D}$
along $v \in \mathbb{C}$ (Section II-C, eq. (24) `\label{dirder}`, line 715). -/
def discreteSzegoDirDeriv1D (m : ℕ) (v : ℂ) (a : Metric.ball (0 : ℂ) 1) : Fin m → ℂ :=
  fun p ↦
    let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℂ) / (m : ℂ)))
    let r : ℝ := √(1 - ‖(a : ℂ)‖ ^ 2)
    let denom : ℂ := 1 - starRingEnd ℂ (a : ℂ) * z
    (-(((starRingEnd ℂ (a : ℂ) * v).re : ℝ) : ℂ) / ((r : ℂ) * denom)) +
      ((r : ℂ) * starRingEnd ℂ v * z / denom ^ 2)

/-- Discrete directional derivative $\partial_{(v_1, v_2)} \psi_{(a, b)} =
(\partial_{v_1} e_a) \otimes e_b + e_a \otimes (\partial_{v_2} e_b)$ of the 2D product-Szegő
atom (Section II-C, Algorithm 3 `\label{poga}`, line 745). -/
def discreteProductSzegoDirDeriv (m n : ℕ) (v : ℂ × ℂ) (a b : Metric.ball (0 : ℂ) 1) :
    Matrix (Fin m) (Fin n) ℂ :=
  discreteRankOne 1 (discreteSzegoDirDeriv1D m v.1 a) (discreteTMVector n [b] 0) +
    discreteRankOne 1 (discreteTMVector m [a] 0) (discreteSzegoDirDeriv1D n v.2 b)

/-- Discrete Gram–Schmidt orthogonalization and normalization
$\xi_k^\psi = \mathrm{GS}(\psi, \{\xi_l\}_{l=1}^{k-1})$ in Algorithm 3 (`\label{poga}`,
line 747), returning `0` when $\psi$ already lies in $\mathrm{span}\{\xi_l\}$. -/
def discreteGramSchmidtCandidate {m n : ℕ} (basis : List (Matrix (Fin m) (Fin n) ℂ))
    (ψ : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  let raw := ψ - (basis.map fun ξ ↦ discreteMatrixInner ξ ψ • ξ).sum
  let nsq := discreteMatrixNormSq raw
  if nsq = 0 then 0 else ((Real.sqrt nsq)⁻¹ : ℂ) • raw

/-- Mutable state of Algorithm 3 (`\label{poga}`, lines 732–748) at iteration `k`:
selected parameter set $\mathbf{P}$, pole lists $\mathbf{a}, \mathbf{b}$, Gram–Schmidt
orthonormal sequence $\{\xi_l\}$, updated dictionary $\mathcal{A}$, and current approximation
$\mathbf{F}_k$. -/
structure DiscretePreOGAState (m n : ℕ) where
  /-- Set of distinct selected parameter pairs $\mathbf{P} \subseteq \widetilde{\mathbb{D}}^2$. -/
  selectedSet : Finset (Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1)
  /-- Selected first-coordinate poles $\mathbf{a}$. -/
  polesA : List (Metric.ball (0 : ℂ) 1)
  /-- Selected second-coordinate poles $\mathbf{b}$. -/
  polesB : List (Metric.ball (0 : ℂ) 1)
  /-- Gram–Schmidt orthonormalized atoms $\{\xi_1, \dots, \xi_k\}$. -/
  orthonormalAtoms : List (Matrix (Fin m) (Fin n) ℂ)
  /-- Current dictionary $\mathcal{A}$ (updated via directional derivatives on repeats). -/
  dict : Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1 → Matrix (Fin m) (Fin n) ℂ
  /-- Current $k$-term approximation matrix $\mathbf{F}_k$. -/
  approx : Matrix (Fin m) (Fin n) ℂ

/-- Output bundle of Algorithm 3 (`\label{poga}`, lines 729–753). -/
structure DiscretePreOGAResult (m n : ℕ) where
  /-- Selected first-coordinate poles $\mathbf{a}$. -/
  polesA : List (Metric.ball (0 : ℂ) 1)
  /-- Selected second-coordinate poles $\mathbf{b}$. -/
  polesB : List (Metric.ball (0 : ℂ) 1)
  /-- Set of distinct selected parameter pairs $\mathbf{P}$. -/
  selectedSet : Finset (Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1)
  /-- Orthonormalized Gram–Schmidt sequence $\{\xi_1, \dots, \xi_N\}$. -/
  orthonormalAtoms : List (Matrix (Fin m) (Fin n) ℂ)
  /-- $N$-term Pre-OGA approximation $\mathbf{F}_N$. -/
  approx : Matrix (Fin m) (Fin n) ℂ
  /-- Residual matrix $r_N = \mathbf{F} - \mathbf{F}_N$. -/
  residual : Matrix (Fin m) (Fin n) ℂ

/-- Greedy parameter selection $(a_k, b_k) = \arg\max_{(\tilde{a}, \tilde{b}) \in
\widetilde{\mathbb{D}}^2} |\langle \mathbf{F}, \xi_k^{\psi_{(\tilde{a}, \tilde{b})}} \rangle|$
at iteration `k` of Algorithm 3 (`\label{poga}`, lines 739–740). -/
def discretePreOGASelect {m n : ℕ} (Nt Ns : ℕ) (F : Matrix (Fin m) (Fin n) ℂ)
    (st : DiscretePreOGAState m n) : Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1 :=
  if hne : (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns).Nonempty then
    (Finset.exists_max_image (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns)
      (fun p ↦ ‖discreteMatrixInner F
        (discreteGramSchmidtCandidate st.orthonormalAtoms (st.dict p))‖) hne).choose
  else
    (⟨0, by simp⟩, ⟨0, by simp⟩)

/-- One iteration of Algorithm 3 (`\label{poga}`, lines 739–747): selects $(a_k, b_k)$, updates
$\mathbf{F}_N \gets \mathbf{F}_N + \langle \mathbf{F}, \xi_k \rangle \xi_k$, inserts
$(a_k, b_k)$ into $\mathbf{P}$ when new or replaces $\psi_{(a_k, b_k)}$ by its directional
derivative $\partial_v \psi_{(a_k, b_k)}$ when $(a_k, b_k) \in \mathbf{P}$, and appends
$\xi_k$ to the Gram–Schmidt system. -/
def discretePreOGAStep {m n : ℕ} (Nt Ns : ℕ)
    (dir : Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1 → ℂ × ℂ)
    (F : Matrix (Fin m) (Fin n) ℂ) (st : DiscretePreOGAState m n) :
    DiscretePreOGAState m n := by
  classical
  let sel := discretePreOGASelect Nt Ns F st
  let ξk := discreteGramSchmidtCandidate st.orthonormalAtoms (st.dict sel)
  let approx' := st.approx + discreteMatrixInner F ξk • ξk
  let selectedSet' := if sel ∈ st.selectedSet then st.selectedSet else insert sel st.selectedSet
  let dict' := fun p ↦
    if p = sel ∧ sel ∈ st.selectedSet then
      discreteProductSzegoDirDeriv m n (dir sel) sel.1 sel.2
    else
      st.dict p
  exact
    { selectedSet := selectedSet'
      polesA := st.polesA ++ [sel.1]
      polesB := st.polesB ++ [sel.2]
      orthonormalAtoms := st.orthonormalAtoms ++ [ξk]
      dict := dict'
      approx := approx' }

/-- Initial state of Algorithm 3 (`\label{poga}`, lines 732–736). -/
def discretePreOGAInit (m n : ℕ) : DiscretePreOGAState m n where
  selectedSet := ∅
  polesA := []
  polesB := []
  orthonormalAtoms := []
  dict := fun p ↦ discreteProductSzegoAtom m n p.1 p.2
  approx := 0

/-- Algorithm 3 (`\label{poga}`, lines 729–753): 2D Pre-Orthogonal Greedy Algorithm on a complex
discrete matrix $\mathbf{F} \in \mathbb{C}^{m \times n}$ over $\widetilde{\mathbb{D}}^2$ with
tangent direction field `dir` (defaulting to `(1, 1)`). -/
def discretePreOGA {m n : ℕ} (Nt Ns N : ℕ) (F : Matrix (Fin m) (Fin n) ℂ)
    (dir : Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1 → ℂ × ℂ := fun _ ↦ (1, 1)) :
    DiscretePreOGAResult m n :=
  let finalState := Nat.iterate (discretePreOGAStep Nt Ns dir F) N (discretePreOGAInit m n)
  { polesA := finalState.polesA
    polesB := finalState.polesB
    selectedSet := finalState.selectedSet
    orthonormalAtoms := finalState.orthonormalAtoms
    approx := finalState.approx
    residual := F - finalState.approx }

/-- The approximation and residual returned by `discretePreOGA` sum to `F` (line 749). -/
theorem discretePreOGA_approx_add_residual {m n : ℕ} (Nt Ns N : ℕ)
    (F : Matrix (Fin m) (Fin n) ℂ)
    (dir : Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1 → ℂ × ℂ := fun _ ↦ (1, 1)) :
    (discretePreOGA Nt Ns N F dir).approx + (discretePreOGA Nt Ns N F dir).residual = F :=
  add_sub_cancel _ _

/-- For positive grid resolutions `Nt` and `Ns`, the parameter pair chosen by
`discretePreOGASelect` lies in `discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns`. -/
theorem discretePreOGASelect_mem {m n : ℕ} {Nt Ns : ℕ} (hNt : 0 < Nt) (hNs : 0 < Ns)
    (F : Matrix (Fin m) (Fin n) ℂ) (st : DiscretePreOGAState m n) :
    (discretePreOGASelect Nt Ns F st).1 ∈ discreteDiskGrid Nt Ns ∧
      (discretePreOGASelect Nt Ns F st).2 ∈ discreteDiskGrid Nt Ns := by
  have hne : (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns).Nonempty :=
    (discreteDiskGrid_nonempty hNt hNs).product (discreteDiskGrid_nonempty hNt hNs)
  have hsel : discretePreOGASelect Nt Ns F st =
      (Finset.exists_max_image (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns)
        (fun p ↦ ‖discreteMatrixInner F
          (discreteGramSchmidtCandidate st.orthonormalAtoms (st.dict p))‖) hne).choose := by
    rw [discretePreOGASelect]
    split_ifs
    rfl
  rw [hsel]
  exact Finset.mem_product.mp
    (Finset.exists_max_image (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns)
      (fun p ↦ ‖discreteMatrixInner F
        (discreteGramSchmidtCandidate st.orthonormalAtoms (st.dict p))‖) hne).choose_spec.1

/-- Maximality of `discretePreOGASelect` over all candidate pairs in
`discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns` (lines 739–740). -/
theorem discretePreOGASelect_maximal {m n : ℕ} (Nt Ns : ℕ) (F : Matrix (Fin m) (Fin n) ℂ)
    (st : DiscretePreOGAState m n) {candA candB : Metric.ball (0 : ℂ) 1}
    (hA : candA ∈ discreteDiskGrid Nt Ns) (hB : candB ∈ discreteDiskGrid Nt Ns) :
    ‖discreteMatrixInner F
        (discreteGramSchmidtCandidate st.orthonormalAtoms (st.dict (candA, candB)))‖ ≤
      ‖discreteMatrixInner F
        (discreteGramSchmidtCandidate st.orthonormalAtoms
          (st.dict (discretePreOGASelect Nt Ns F st)))‖ := by
  have hne : (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns).Nonempty :=
    ⟨(candA, candB), Finset.mem_product.mpr ⟨hA, hB⟩⟩
  have hsel : discretePreOGASelect Nt Ns F st =
      (Finset.exists_max_image (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns)
        (fun p ↦ ‖discreteMatrixInner F
          (discreteGramSchmidtCandidate st.orthonormalAtoms (st.dict p))‖) hne).choose := by
    rw [discretePreOGASelect]
    split_ifs
    rfl
  rw [hsel]
  exact (Finset.exists_max_image (discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns)
    (fun p ↦ ‖discreteMatrixInner F
      (discreteGramSchmidtCandidate st.orthonormalAtoms (st.dict p))‖) hne).choose_spec.2
    (candA, candB) (Finset.mem_product.mpr ⟨hA, hB⟩)

/-- `discretePreOGA` records `N` poles and `N` orthonormalized atoms. -/
theorem discretePreOGA_lengths {m n : ℕ} (Nt Ns N : ℕ) (F : Matrix (Fin m) (Fin n) ℂ)
    (dir : Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1 → ℂ × ℂ := fun _ ↦ (1, 1)) :
    (discretePreOGA Nt Ns N F dir).polesA.length = N ∧
      (discretePreOGA Nt Ns N F dir).polesB.length = N ∧
      (discretePreOGA Nt Ns N F dir).orthonormalAtoms.length = N := by
  have hiter : ∀ k,
      (Nat.iterate (discretePreOGAStep Nt Ns dir F) k (discretePreOGAInit m n)).polesA.length = k ∧
      (Nat.iterate (discretePreOGAStep Nt Ns dir F) k (discretePreOGAInit m n)).polesB.length = k ∧
      (Nat.iterate (discretePreOGAStep Nt Ns dir F) k
        (discretePreOGAInit m n)).orthonormalAtoms.length = k := by
    intro k
    induction k with
    | zero => simp [discretePreOGAInit]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp [discretePreOGAStep, ih.1, ih.2.1, ih.2.2]
  exact hiter N

/-- Every parameter pair stored in `(discretePreOGA Nt Ns N F dir).selectedSet` lies in
`discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns`. -/
theorem discretePreOGA_selectedSet_subset {m n : ℕ} {Nt Ns : ℕ} (hNt : 0 < Nt) (hNs : 0 < Ns)
    (N : ℕ) (F : Matrix (Fin m) (Fin n) ℂ)
    (dir : Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1 → ℂ × ℂ := fun _ ↦ (1, 1)) :
    (discretePreOGA Nt Ns N F dir).selectedSet ⊆
      discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns := by
  have hiter : ∀ k,
      (Nat.iterate (discretePreOGAStep Nt Ns dir F) k (discretePreOGAInit m n)).selectedSet ⊆
        discreteDiskGrid Nt Ns ×ˢ discreteDiskGrid Nt Ns := by
    intro k
    induction k with
    | zero => simp [discretePreOGAInit]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set st := Nat.iterate (discretePreOGAStep Nt Ns dir F) k (discretePreOGAInit m n)
      dsimp only [discretePreOGAStep]
      split_ifs
      · exact ih
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Finset.mem_product.mpr (discretePreOGASelect_mem hNt hNs F st)
        · exact ih hp'
  exact hiter N

/-- When `discretePreOGASelect` repeats a parameter pair already in `st.selectedSet`,
`discretePreOGAStep` replaces its dictionary entry with its directional derivative
(Algorithm 3, lines 744–745). -/
theorem discretePreOGAStep_repeated_updates_dict {m n : ℕ} (Nt Ns : ℕ)
    (dir : Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1 → ℂ × ℂ)
    (F : Matrix (Fin m) (Fin n) ℂ) (st : DiscretePreOGAState m n)
    (hrep : discretePreOGASelect Nt Ns F st ∈ st.selectedSet) :
    (discretePreOGAStep Nt Ns dir F st).dict (discretePreOGASelect Nt Ns F st) =
      discreteProductSzegoDirDeriv m n (dir (discretePreOGASelect Nt Ns F st))
        (discretePreOGASelect Nt Ns F st).1 (discretePreOGASelect Nt Ns F st).2 ∧
    (discretePreOGAStep Nt Ns dir F st).selectedSet = st.selectedSet := by
  simp [discretePreOGAStep, hrep]

/-! ### 5. Section IV Test Signal (`eqs. (47)–(48)`) and Section V Quality Assessment (MSSIM) -/

/-- Second 1D test factor $f_2(w) = \frac{4 w^2 (1 + 0.02 w)}{1 + 0.7 w}$ (Section IV, eq. (48),
line 870). -/
def section4Factor2 (w : ℂ) : ℂ :=
  4 * w ^ 2 * (1 + (2 / 100 : ℂ) * w) / (1 + (7 / 10 : ℂ) * w)

/-- Unfolding equation for `section4Factor2`. -/
theorem section4Factor2_def (w : ℂ) :
    section4Factor2 w = 4 * w ^ 2 * (1 + (2 / 100 : ℂ) * w) / (1 + (7 / 10 : ℂ) * w) := by
  rw [section4Factor2]

/-- First 1D test factor $f_1(z) = \frac{4 z^2 (1 + 0.02 z)}{1 + 0.7 z} e^{\frac{z + i}{z - i}}$
incorporating a singular inner factor at $i$ (Section IV, eq. (48), line 869). -/
def section4Factor1 (z : ℂ) : ℂ :=
  section4Factor2 z * Complex.exp ((z + Complex.I) / (z - Complex.I))

/-- Unfolding equation for `section4Factor1`. -/
theorem section4Factor1_def (z : ℂ) :
    section4Factor1 z = section4Factor2 z * Complex.exp ((z + Complex.I) / (z - Complex.I)) := by
  rw [section4Factor1]

/-- Unit-circle magnitude bound $|f_2(w)| \le \frac{4 \cdot 1.02}{0.3}$ for $\|w\| = 1$. -/
theorem norm_section4Factor2_le {w : ℂ} (hw : ‖w‖ = 1) :
    ‖section4Factor2 w‖ ≤ 4 * (102 / 100) / (3 / 10) := by
  rw [section4Factor2_def, norm_div]
  have hnum : ‖4 * w ^ 2 * (1 + (2 / 100 : ℂ) * w)‖ ≤ 4 * (102 / 100) := by
    rw [norm_mul, norm_mul, norm_pow, hw, one_pow, mul_one]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    have htri : ‖1 + (2 / 100 : ℂ) * w‖ ≤ 102 / 100 := by
      calc
        ‖1 + (2 / 100 : ℂ) * w‖ ≤ ‖(1 : ℂ)‖ + ‖(2 / 100 : ℂ) * w‖ := norm_add_le _ _
        _ = 1 + ‖(2 / 100 : ℂ)‖ * ‖w‖ := by rw [norm_one, norm_mul]
        _ = 102 / 100 := by rw [hw, mul_one]; norm_num
    rw [h4]
    nlinarith
  have hden : (3 / 10 : ℝ) ≤ ‖1 + (7 / 10 : ℂ) * w‖ := by
    have htri := norm_add_le (1 + (7 / 10 : ℂ) * w) (-((7 / 10 : ℂ) * w))
    rw [add_neg_cancel_right, norm_one, norm_neg, norm_mul, hw, mul_one] at htri
    have h7 : ‖(7 / 10 : ℂ)‖ = 7 / 10 := by norm_num
    linarith
  exact div_le_div₀ (by norm_num) hnum (by norm_num) hden

/-- On the unit circle $\|z\| = 1$, the singular Cayley exponential
$e^{\frac{z + i}{z - i}}$ has modulus `1` everywhere (including at the removable/principal-value
point $z = i$ where $(z + i) / 0 = 0$). -/
theorem norm_exp_cayley_I_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ‖Complex.exp ((z + Complex.I) / (z - Complex.I))‖ = 1 := by
  by_cases hzi : z = Complex.I
  · subst hzi
    simp
  · rw [Complex.norm_exp]
    have hsub_ne : z - Complex.I ≠ 0 := sub_ne_zero.mpr hzi
    have hre : ((z + Complex.I) / (z - Complex.I)).re = 0 := by
      rw [Complex.div_re, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.I_re, Complex.I_im]
      have hsq : z.re * z.re + z.im * z.im = 1 := by
        have h1 : Complex.normSq z = 1 := by
          rw [Complex.normSq_eq_norm_sq, hz, one_pow]
        rw [Complex.normSq_apply] at h1
        exact h1
      have hnsq_ne : Complex.normSq (z - Complex.I) ≠ 0 :=
        (Complex.normSq_pos.mpr hsub_ne).ne'
      field_simp [hnsq_ne]
      linarith
    rw [hre, Real.exp_zero]

/-- Unit-circle magnitude bound $|f_1(z)| \le \frac{4 \cdot 1.02}{0.3}$ for $\|z\| = 1$. -/
theorem norm_section4Factor1_le {z : ℂ} (hz : ‖z‖ = 1) :
    ‖section4Factor1 z‖ ≤ 4 * (102 / 100) / (3 / 10) := by
  rw [section4Factor1_def, norm_mul, norm_exp_cayley_I_eq_one hz, mul_one]
  exact norm_section4Factor2_le hz

/-- Pointwise evaluation of the 2D Section IV test signal
$f(e^{it}, e^{is}) = f_1(e^{it}) f_2(e^{is})$ on `UnitAddTorus (Fin 2)` (eq. (47), line 866). -/
def section4TestFun (x : UnitAddTorus (Fin 2)) : ℂ :=
  section4Factor1 (AddCircle.toCircle (x 0) : ℂ) *
    section4Factor2 (AddCircle.toCircle (x 1) : ℂ)

private lemma measurable_section4TestFun : Measurable section4TestFun := by
  have htoC : Measurable (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) :=
    (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable
  have hx0 : Measurable (fun x : UnitAddTorus (Fin 2) ↦ (AddCircle.toCircle (x 0) : ℂ)) :=
    htoC.comp (measurable_pi_apply 0)
  have hx1 : Measurable (fun x : UnitAddTorus (Fin 2) ↦ (AddCircle.toCircle (x 1) : ℂ)) :=
    htoC.comp (measurable_pi_apply 1)
  have hf2 : Measurable section4Factor2 := by
    unfold section4Factor2
    exact (((measurable_const.mul (measurable_id.pow_const 2)).mul
      (measurable_const.add (measurable_const.mul measurable_id))).div
      (measurable_const.add (measurable_const.mul measurable_id)))
  have hf1 : Measurable section4Factor1 := by
    unfold section4Factor1
    exact hf2.mul (Complex.continuous_exp.measurable.comp
      ((measurable_id.add measurable_const).div (measurable_id.sub measurable_const)))
  exact (hf1.comp hx0).mul (hf2.comp hx1)

private lemma norm_section4TestFun_le (x : UnitAddTorus (Fin 2)) :
    ‖section4TestFun x‖ ≤ (4 * (102 / 100) / (3 / 10)) ^ 2 := by
  rw [section4TestFun, norm_mul, sq]
  exact mul_le_mul (norm_section4Factor1_le (Circle.norm_coe _))
    (norm_section4Factor2_le (Circle.norm_coe _)) (norm_nonneg _) (by norm_num)

private lemma memLp_section4TestFun :
    MemLp section4TestFun 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
  MemLp.of_bound measurable_section4TestFun.aestronglyMeasurable
    ((4 * (102 / 100) / (3 / 10)) ^ 2) (Eventually.of_forall norm_section4TestFun_le)

/-- The Section IV 2D test signal $f = f_1 \otimes f_2$ in $L^2(\mathbb{T}^2)$
(Section IV, eqs. (47)–(48), lines 866–871). -/
def section4TestSignal : L2Torus2 :=
  memLp_section4TestFun.toLp section4TestFun

/-- Almost-everywhere evaluation of `section4TestSignal` on `UnitAddTorus (Fin 2)`. -/
theorem ae_coe_section4TestSignal :
    (section4TestSignal : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] section4TestFun :=
  memLp_section4TestFun.coeFn_toLp

/-- $L^2(\mathbb{T}^2)$-norm bound for `section4TestSignal`. -/
theorem norm_section4TestSignal_le :
    ‖section4TestSignal‖ ≤ (4 * (102 / 100) / (3 / 10)) ^ 2 := by
  have h := eLpNorm_le_of_ae_bound (p := 2) (μ := (volume : Measure (UnitAddTorus (Fin 2))))
    (C := (4 * (102 / 100) / (3 / 10)) ^ 2)
    measurable_section4TestFun.aestronglyMeasurable
    (Eventually.of_forall norm_section4TestFun_le)
  rw [measure_univ, ENNReal.one_rpow, one_mul] at h
  rw [section4TestSignal, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- Local patch Structural Similarity Index (SSIM) between two patches `x, y : ι → ℝ` with
weights `w : ι → ℝ` ($\sum_i w_i = 1$) and stability constants `C₁, C₂ > 0`
(Wang et al. 2004, cited in Section V, line 1169). -/
def ssimPatch {ι : Type*} [Fintype ι] (w : ι → ℝ) (C₁ C₂ : ℝ) (x y : ι → ℝ) : ℝ :=
  let μx := ∑ i, w i * x i
  let μy := ∑ i, w i * y i
  let σx2 := ∑ i, w i * (x i - μx) ^ 2
  let σy2 := ∑ i, w i * (y i - μy) ^ 2
  let σxy := ∑ i, w i * (x i - μx) * (y i - μy)
  ((2 * μx * μy + C₁) * (2 * σxy + C₂)) / ((μx ^ 2 + μy ^ 2 + C₁) * (σx2 + σy2 + C₂))

/-- Unfolding equation for `ssimPatch`. -/
theorem ssimPatch_def {ι : Type*} [Fintype ι] (w : ι → ℝ) (C₁ C₂ : ℝ) (x y : ι → ℝ) :
    ssimPatch w C₁ C₂ x y =
      let μx := ∑ i, w i * x i
      let μy := ∑ i, w i * y i
      let σx2 := ∑ i, w i * (x i - μx) ^ 2
      let σy2 := ∑ i, w i * (y i - μy) ^ 2
      let σxy := ∑ i, w i * (x i - μx) * (y i - μy)
      ((2 * μx * μy + C₁) * (2 * σxy + C₂)) /
        ((μx ^ 2 + μy ^ 2 + C₁) * (σx2 + σy2 + C₂)) := by
  rw [ssimPatch]

/-- `ssimPatch` is symmetric in its two patch arguments. -/
theorem ssimPatch_symm {ι : Type*} [Fintype ι] (w : ι → ℝ) (C₁ C₂ : ℝ) (x y : ι → ℝ) :
    ssimPatch w C₁ C₂ x y = ssimPatch w C₁ C₂ y x := by
  simp only [ssimPatch_def]
  have hcov :
      (∑ i, w i * (x i - ∑ j, w j * x j) * (y i - ∑ j, w j * y j)) =
      ∑ i, w i * (y i - ∑ j, w j * y j) * (x i - ∑ j, w j * x j) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcov]
  ring

/-- `ssimPatch` equals `1` when the two patches are identical (`C₁, C₂ > 0`). -/
theorem ssimPatch_self {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (x : ι → ℝ) :
    ssimPatch w C₁ C₂ x x = 1 := by
  simp only [ssimPatch_def]
  set μx := ∑ i, w i * x i
  set σx2 := ∑ i, w i * (x i - μx) ^ 2
  have hσ_nonneg : 0 ≤ σx2 := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  have hcov : (∑ i, w i * (x i - μx) * (x i - μx)) = σx2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have hnum : (2 * μx * μx + C₁) * (2 * σx2 + C₂) =
      (μx ^ 2 + μx ^ 2 + C₁) * (σx2 + σx2 + C₂) := by ring
  have hden_pos : 0 < (μx ^ 2 + μx ^ 2 + C₁) * (σx2 + σx2 + C₂) :=
    mul_pos (by nlinarith [sq_nonneg μx]) (by linarith)
  rw [hcov, hnum, div_self hden_pos.ne']

private def rawGaussian11 (u : Fin 11 × Fin 11) : ℝ :=
  Real.exp (-((((u.1.1 : ℝ) - 5) ^ 2 + ((u.2.1 : ℝ) - 5) ^ 2) / (2 * (3 / 2 : ℝ) ^ 2)))

private lemma rawGaussian11_pos (u : Fin 11 × Fin 11) : 0 < rawGaussian11 u :=
  Real.exp_pos _

private lemma sum_rawGaussian11_pos : 0 < ∑ u : Fin 11 × Fin 11, rawGaussian11 u :=
  Finset.sum_pos (fun u _ ↦ rawGaussian11_pos u) Finset.univ_nonempty

/-- Circular-symmetric $11 \times 11$ Gaussian window weights $\omega_i$ with $\sigma = 1.5$ and
$\sum_i \omega_i = 1$ (Section V, line 1169). -/
def gaussianWindowWeights11 (u : Fin 11 × Fin 11) : ℝ :=
  rawGaussian11 u / ∑ v : Fin 11 × Fin 11, rawGaussian11 v

/-- `gaussianWindowWeights11` is strictly positive everywhere on the $11 \times 11$ window. -/
theorem gaussianWindowWeights11_pos (u : Fin 11 × Fin 11) : 0 < gaussianWindowWeights11 u :=
  div_pos (rawGaussian11_pos u) sum_rawGaussian11_pos

/-- `gaussianWindowWeights11` is nonnegative everywhere. -/
theorem gaussianWindowWeights11_nonneg (u : Fin 11 × Fin 11) : 0 ≤ gaussianWindowWeights11 u :=
  (gaussianWindowWeights11_pos u).le

/-- The $11 \times 11$ Gaussian window weights sum to `1` ($\sum_{i=1}^N \omega_i = 1$,
Section V, line 1169). -/
theorem sum_gaussianWindowWeights11_eq_one :
    ∑ u : Fin 11 × Fin 11, gaussianWindowWeights11 u = 1 := by
  simp only [gaussianWindowWeights11, ← Finset.sum_div]
  exact div_self sum_rawGaussian11_pos.ne'

/-- Circular symmetry of `gaussianWindowWeights11`: weights depend only on squared radial
distance from the window center `(5, 5)`. -/
theorem gaussianWindowWeights11_radial_symm {u v : Fin 11 × Fin 11}
    (hr : ((u.1.1 : ℝ) - 5) ^ 2 + ((u.2.1 : ℝ) - 5) ^ 2 =
      ((v.1.1 : ℝ) - 5) ^ 2 + ((v.2.1 : ℝ) - 5) ^ 2) :
    gaussianWindowWeights11 u = gaussianWindowWeights11 v := by
  simp only [gaussianWindowWeights11, rawGaussian11, hr]

/-- Mean Structural Similarity Index (`QA` / `MSSIM`, Section V, line 1169) averaging `ssimPatch`
over all valid $11 \times 11$ sliding windows of an $M \times N$ image pair. -/
def imageMSSIM {M N : ℕ} (w : Fin 11 × Fin 11 → ℝ) (C₁ C₂ : ℝ)
    (F F_approx : Matrix (Fin M) (Fin N) ℝ) : ℝ :=
  if h : 11 ≤ M ∧ 11 ≤ N then
    let M' := M - 10
    let N' := N - 10
    ((M' * N' : ℝ))⁻¹ * ∑ p : Fin M', ∑ q : Fin N',
      ssimPatch w C₁ C₂
        (fun u : Fin 11 × Fin 11 ↦
          F ⟨p.1 + u.1.1, by omega⟩ ⟨q.1 + u.2.1, by omega⟩)
        (fun u : Fin 11 × Fin 11 ↦
          F_approx ⟨p.1 + u.1.1, by omega⟩ ⟨q.1 + u.2.1, by omega⟩)
  else 0

/-- Unfolding equation for `imageMSSIM`. -/
theorem imageMSSIM_def {M N : ℕ} (w : Fin 11 × Fin 11 → ℝ) (C₁ C₂ : ℝ)
    (F F_approx : Matrix (Fin M) (Fin N) ℝ) :
    imageMSSIM w C₁ C₂ F F_approx =
      if h : 11 ≤ M ∧ 11 ≤ N then
        let M' := M - 10
        let N' := N - 10
        ((M' * N' : ℝ))⁻¹ * ∑ p : Fin M', ∑ q : Fin N',
          ssimPatch w C₁ C₂
            (fun u : Fin 11 × Fin 11 ↦
              F ⟨p.1 + u.1.1, by omega⟩ ⟨q.1 + u.2.1, by omega⟩)
            (fun u : Fin 11 × Fin 11 ↦
              F_approx ⟨p.1 + u.1.1, by omega⟩ ⟨q.1 + u.2.1, by omega⟩)
      else 0 := by
  rw [imageMSSIM]

/-- `imageMSSIM` (`QA`) is symmetric in the original and reconstructed images. -/
theorem imageMSSIM_symm {M N : ℕ} (w : Fin 11 × Fin 11 → ℝ) (C₁ C₂ : ℝ)
    (F F_approx : Matrix (Fin M) (Fin N) ℝ) :
    imageMSSIM w C₁ C₂ F F_approx = imageMSSIM w C₁ C₂ F_approx F := by
  rw [imageMSSIM_def, imageMSSIM_def]
  split_ifs with h
  · dsimp only
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    exact ssimPatch_symm w C₁ C₂ _ _
  · rfl

/-- `imageMSSIM` (`QA`) equals `1` when the reconstructed image matches the original image
(`M, N ≥ 11`, `C₁, C₂ > 0`, `w ≥ 0`). -/
theorem imageMSSIM_self {M N : ℕ} {w : Fin 11 × Fin 11 → ℝ} (hw : ∀ u, 0 ≤ w u)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hM : 11 ≤ M) (hN : 11 ≤ N)
    (F : Matrix (Fin M) (Fin N) ℝ) :
    imageMSSIM w C₁ C₂ F F = 1 := by
  rw [imageMSSIM_def]
  split_ifs with h
  · dsimp only
    simp_rw [ssimPatch_self hw hC₁ hC₂]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hM' : (0 : ℝ) < ((M - 10 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN' : (0 : ℝ) < ((N - 10 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprod : ((M - 10 : ℕ) : ℝ) * ((N - 10 : ℕ) : ℝ) ≠ 0 := mul_ne_zero hM'.ne' hN'.ne'
    rw [inv_mul_cancel₀ hprod]
  · exact absurd ⟨hM, hN⟩ h

end Papers.arxiv_1710_09277
