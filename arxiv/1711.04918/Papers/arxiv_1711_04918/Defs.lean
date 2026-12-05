/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guantie Deng, Haichou Li, Tao Qian, "Hardy
   Space Decompositions of $L^p(\mathbb{R}^n)$ for $0<p<1$ with Rational Approximation",
   arXiv:1711.04918v1, https://arxiv.org/abs/1711.04918. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.TubeHardy.BoundaryExtension
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Definitions and Function Classes for Hardy Space Decompositions of $L^p(\mathbb{R}^n)$

This module defines the paper-specific spaces, function classes, and constants from
Guan-Tie Deng, Hai-Chou Li, and Tao Qian, *"Hardy Space Decompositions of $L^p(\mathbb{R}^n)$
for $0<p<1$ with Rational Approximation"* (`arXiv:1711.04918v1`), stated directly on the
canonical `Complex.TubeHardy` and `MeasureTheory.Lp` carriers:

1. `octantBoundaryHardy` ($H^p_{\sigma_k}(\mathbb{R}^n)$): the closed subspace of
   `Lp ℂ (ENNReal.ofReal p) volume` formed by non-tangential boundary limits of functions in
   `Complex.TubeHardy p (Complex.octantCone σ)` (Section 2).
2. `rationalApproxClass` ($\mathcal{A}$) and `decompConstC` ($C_{np}$): the rational
   approximation class $P(z) / \prod_{j=1}^n (1 + z_j^2)^{l_j}$ ($2l_j > \deg_j P$) and the
   partition constant $C_{np} = 2^n \left(\frac{2^{1-p}\pi}{1-p}\right)^n$ (Section 3,
   Lemmas 3.2 and 3.3).
3. `smoothDecayClass` ($\mathfrak{w}_N$), `shiftedRationalClass` ($\mathfrak{R}_N(\alpha)$),
   `realPoleRationalSet`, and `intersectionClosureSpace` ($X^p$): the smooth rapidly decaying
   Hardy class, shifted rational class, and $L^p$-closure of rational functions with simple
   real poles in each coordinate (Section 4, Theorems 4.1, 4.2, and 4.3).

All declarations are isolated inside `namespace Papers.arxiv_1711_04918`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1711_04918

section OctantBoundarySpaces

/-- The boundary Hardy subspace $H^p_{\sigma}(\mathbb{R}^n) \subseteq L^p(\mathbb{R}^n)$,
consisting of non-tangential boundary limits of functions in `Complex.TubeHardy p (octantCone σ)`.
-/
noncomputable def octantBoundaryHardy (n : ℕ) (p : ℝ) [Fact (0 < p)] (σ : Fin n → Bool) :
    Set (Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) :=
  Set.range (Complex.TubeHardy.tubeBoundaryLp σ)

variable {n : ℕ} {p : ℝ} [Fact (0 < p)]

theorem mem_octantBoundaryHardy_iff {σ : Fin n → Bool}
    {g : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))} :
    g ∈ octantBoundaryHardy n p σ ↔ ∃ f : Complex.TubeHardy p (octantCone σ),
      Complex.TubeHardy.tubeBoundaryLp σ f = g :=
  Iff.rfl

theorem isClosed_octantBoundaryHardy (σ : Fin n → Bool)
    {g : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))}
    (hg : g ∈ Complex.TubeHardy.lpClosure (octantBoundaryHardy n p σ)) :
    g ∈ octantBoundaryHardy n p σ := by
  have h1 := Complex.TubeHardy.mem_tubeBoundaryRange_of_lpClosure σ
    (Complex.TubeHardy.mem_lpClosure_iff.mpr fun ε hε ↦ by
      obtain ⟨h, ⟨f, rfl⟩, hh⟩ := Complex.TubeHardy.mem_lpClosure_iff.mp hg ε hε
      exact ⟨_, Complex.TubeHardy.mem_tubeBoundaryRange_iff.mpr ⟨f, rfl⟩, hh⟩)
  exact Complex.TubeHardy.mem_tubeBoundaryRange_iff.mp h1

theorem zero_mem_octantBoundaryHardy (σ : Fin n → Bool) :
    (0 : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) ∈
      octantBoundaryHardy n p σ :=
  ⟨0, map_zero _⟩

theorem add_mem_octantBoundaryHardy {σ : Fin n → Bool}
    {g₁ g₂ : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))}
    (hg₁ : g₁ ∈ octantBoundaryHardy n p σ) (hg₂ : g₂ ∈ octantBoundaryHardy n p σ) :
    g₁ + g₂ ∈ octantBoundaryHardy n p σ := by
  obtain ⟨f₁, rfl⟩ := hg₁
  obtain ⟨f₂, rfl⟩ := hg₂
  exact ⟨f₁ + f₂, map_add _ f₁ f₂⟩

theorem smul_mem_octantBoundaryHardy {σ : Fin n → Bool} (c : ℂ)
    {g : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))}
    (hg : g ∈ octantBoundaryHardy n p σ) :
    c • g ∈ octantBoundaryHardy n p σ := by
  obtain ⟨f, rfl⟩ := hg
  exact ⟨c • f, map_smul _ c f⟩

end OctantBoundarySpaces

section RationalClasses

/-- Partial degree $\deg_j P$ of a multivariate polynomial $P \in \mathbb{C}[X_1, \dots, X_n]$
with respect to variable $j$. -/
noncomputable def mvDegInVar {n : ℕ} (j : Fin n) (P : MvPolynomial (Fin n) ℂ) : ℕ :=
  P.degreeOf j

theorem mvDegInVar_def {n : ℕ} (j : Fin n) (P : MvPolynomial (Fin n) ℂ) :
    mvDegInVar j P = P.degreeOf j :=
  rfl

/-- Denominator $\prod_{j=1}^n (1 + z_j^2)^{l_j}$ of the rational approximation class
$\mathcal{A}$ in Lemma 3.2. -/
def rationalApproxDenom {n : ℕ} (l : Fin n → ℕ) (z : Fin n → ℂ) : ℂ :=
  ∏ j : Fin n, (1 + z j ^ 2) ^ l j

theorem rationalApproxDenom_def {n : ℕ} (l : Fin n → ℕ) (z : Fin n → ℂ) :
    rationalApproxDenom l z = ∏ j : Fin n, (1 + z j ^ 2) ^ l j :=
  rfl

theorem rationalApproxDenom_real_ne_zero {n : ℕ} (l : Fin n → ℕ) (x : Fin n → ℝ) :
    rationalApproxDenom l (fun j ↦ (x j : ℂ)) ≠ 0 := by
  rw [rationalApproxDenom_def]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ ?_
  intro h
  have hre := congr_arg Complex.re h
  simp only [Complex.add_re, Complex.one_re, sq, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
  nlinarith [sq_nonneg (x j)]

/-- The class $\mathcal{A}$ of rational functions on $\mathbb{C}^n$ (Lemma 3.2):
$R(z) = \frac{P(z)}{\prod_{j=1}^n (1 + z_j^2)^{l_j}}$ with $2 l_j > \deg_j P$ for all $j$. -/
def rationalApproxClass (n : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {R | ∃ (P : MvPolynomial (Fin n) ℂ) (l : Fin n → ℕ),
    (∀ j : Fin n, mvDegInVar j P < 2 * l j) ∧
      ∀ z : Fin n → ℂ, R z = MvPolynomial.eval z P / rationalApproxDenom l z}

/-- The partition constant $C_{np} = 2^n \left(\frac{2^{1-p}\pi}{1-p}\right)^n$ appearing
in Lemma 3.3 for $0 < p < 1$. -/
noncomputable def decompConstC (n : ℕ) (p : ℝ) : ℝ :=
  (2 : ℝ) ^ n * (((2 : ℝ) ^ (1 - p) * Real.pi) / (1 - p)) ^ n

theorem decompConstC_def (n : ℕ) (p : ℝ) :
    decompConstC n p = (2 : ℝ) ^ n * (((2 : ℝ) ^ (1 - p) * Real.pi) / (1 - p)) ^ n :=
  rfl

theorem decompConstC_pos (n : ℕ) {p : ℝ} (hp1 : p < 1) : 0 < decompConstC n p := by
  rw [decompConstC_def]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  positivity

end RationalClasses

section Section4Classes

/-- The class $\mathfrak{w}_N$ of functions $f \in H^p(T_{\Gamma_{\sigma_1}})$ extending
smoothly ($C^\infty$) to $\overline{T_{\Gamma_{\sigma_1}}}$ and satisfying
$\|z\|^N |f(z)| \to 0$ as $\|z\| \to \infty$ in $\overline{T_{\Gamma_{\sigma_1}}}$ (Theorem 4.1).
-/
def smoothDecayClass (n : ℕ) (p : ℝ) (N : ℕ) :
    Set (Complex.TubeHardy p (Complex.firstOctant n)) :=
  {f | ∃ F : (Fin n → ℂ) → ℂ,
    (∀ z ∈ Complex.imagTubeDomain (Complex.firstOctant n), F z = f z) ∧
    ContDiffOn ℝ ⊤ F (closure (Complex.imagTubeDomain (Complex.firstOctant n))) ∧
    Tendsto (fun z : closure (Complex.imagTubeDomain (Complex.firstOctant n)) ↦
      ‖(z : Fin n → ℂ)‖ ^ N * ‖F z‖) (Bornology.cobounded _) (𝓝 0)}

/-- The shifted rational class $\mathfrak{R}_N(\alpha)$ for $\alpha \in \mathbb{C}^n$ and
$N \in \mathbb{N}$ (Theorem 4.2 and Corollary 4.1):
$f(z) = \bigl(\prod_{j=1}^n (z_j + \alpha_j)^{-N-1}\bigr) P\bigl(\frac{1}{z_1 + \alpha_1}, \dots,
\frac{1}{z_n + \alpha_n}\bigr)$. -/
def shiftedRationalClass (n : ℕ) (α : Fin n → ℂ) (N : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {f | ∃ P : MvPolynomial (Fin n) ℂ, ∀ z : Fin n → ℂ,
    f z = (∏ j : Fin n, (z j + α j) ^ (-(N + 1 : ℤ))) *
      MvPolynomial.eval (fun j ↦ (z j + α j)⁻¹) P}

/-- Representative parameters for the simple-real-pole rational functions in Theorem 4.3:
$f(x_1, \dots, x_n) = \frac{P(x_1, \dots, x_n)}{\prod_{k=1}^n \prod_{j=1}^m (x_k - a_{kj})}$
with $a_{k, j_1} \neq a_{k, j_2} \in \mathbb{R}$ for $j_1 \neq j_2$ and
$(m - \max_k \deg_k P) p > 1$. -/
structure RealPoleRationalSpec (n : ℕ) (p : ℝ) where
  /-- Number of distinct real poles per coordinate. -/
  m : ℕ
  /-- Numerator polynomial $P \in \mathbb{C}[X_1, \dots, X_n]$. -/
  P : MvPolynomial (Fin n) ℂ
  /-- Real pole locations $a_{kj} \in \mathbb{R}$ for coordinate $k$ and index $j$. -/
  poles : Fin n → Fin m → ℝ
  poles_inj : ∀ k : Fin n, Function.Injective (poles k)
  deg_bound : ∀ k : Fin n, mvDegInVar k P ≤ m
  exponent_gt_one : ∀ k : Fin n, 1 < ((m - mvDegInVar k P : ℕ) : ℝ) * p

/-- Evaluation on $\mathbb{R}^n$ of a `RealPoleRationalSpec`. -/
noncomputable def RealPoleRationalSpec.evalReal {n : ℕ} {p : ℝ}
    (spec : RealPoleRationalSpec n p) (x : Fin n → ℝ) : ℂ :=
  MvPolynomial.eval (fun k ↦ (x k : ℂ)) spec.P /
    ∏ k : Fin n, ∏ j : Fin spec.m, ((x k : ℂ) - (spec.poles k j : ℂ))

theorem RealPoleRationalSpec.evalReal_def {n : ℕ} {p : ℝ}
    (spec : RealPoleRationalSpec n p) (x : Fin n → ℝ) :
    spec.evalReal x = MvPolynomial.eval (fun k ↦ (x k : ℂ)) spec.P /
      ∏ k : Fin n, ∏ j : Fin spec.m, ((x k : ℂ) - (spec.poles k j : ℂ)) :=
  rfl

/-- The set of $L^p(\mathbb{R}^n)$ elements represented by simple-real-pole rational functions
in Theorem 4.3. -/
def realPoleRationalSet (n : ℕ) (p : ℝ) :
    Set (Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) :=
  {g | ∃ spec : RealPoleRationalSpec n p,
    (g : (Fin n → ℝ) → ℂ) =ᵐ[volume] spec.evalReal}

/-- The space $X^p$ of Theorem 4.3: the $L^p(\mathbb{R}^n)$ quasi-norm closure of
`realPoleRationalSet n p`. -/
def intersectionClosureSpace (n : ℕ) (p : ℝ) :
    Set (Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) :=
  Complex.TubeHardy.lpClosure (realPoleRationalSet n p)

end Section4Classes

end Papers.arxiv_1711_04918
