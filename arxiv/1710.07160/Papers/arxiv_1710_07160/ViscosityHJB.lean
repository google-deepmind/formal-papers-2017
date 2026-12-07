module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo and Rosario Maggistro,
"Hybrid thermostatic approximations of junctions for some optimal control problems on networks",
arXiv:1710.07160 (v1), https://arxiv.org/abs/1710.07160. Original paper copyright (c) 2017 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.UniformSpace.Compact

/-!
# One-Dimensional Stationary HJB Viscosity Theory and Interior Comparison

This module develops the foundational one-dimensional stationary Hamilton–Jacobi–Bellman (HJB)
viscosity solution theory underlying the thermostatic junction approximations of Bagagiolo and
Maggistro (`arXiv:1710.07160v3`), proved under standard Lean axioms. All definitions and
comparison lemmas are formulated for general regular one-dimensional Hamiltonians `H : ℝ → ℝ → ℝ`
with positive discount factor `lam > 0`. Half-line Dirichlet, state-constraint, exit-time, and
coupled multi-branch comparison principles are built on top of this module in
`Papers.«arxiv-1710.07160».ViscosityComparison`.

## Main declarations

* `IsRegularHamiltonian1D`: structural spatial-momentum regularity condition on a
  one-dimensional Hamiltonian `H : ℝ → ℝ → ℝ`, together with continuity, reflection invariance,
  translation invariance, and subsolution-supersolution negation duality.
* `IsViscositySubsolOn`, `IsViscositySupersolOn`,
  `IsViscositySolOn`: viscosity subsolutions, supersolutions, and solutions of
  `lam * u(x) + H(x, u'(x)) = 0` on an arbitrary domain `Ω : Set ℝ` against `C^1(ℝ)` test
  functions, equipped with subdomain monotonicity, symmetry, constant-shift, strict local
  extremum, classical one-sided derivative, and Crandall–Lions locally uniform stability APIs.
* `IsBoundedOn`: uniform boundedness `∃ B ≥ 0, ∀ x ∈ Ω, |u x| ≤ B` on `Ω : Set ℝ`.
* `interior_max_le_zero`: variable-doubling comparison principle at an interior
  maximum on `Set.Ioo a b`.

## Source correspondence

* `\label{thm:ishii}`, `\label{eq:HJBproblem}`, `\label{Confronto}`:
  `IsViscositySubsolOn`, `IsViscositySupersolOn`,
  `IsViscositySolOn`,
  `isViscositySubsolOn_of_tendstoLocallyUniformlyOn`,
  `interior_max_le_zero`.
* `\label{def_giromondo}`, `\label{defsubsup}`, `\label{thm:ishiitre}`, `\label{eq:HJBproblem3}`:
  one-sided derivative Fermat inequalities and classical subsolution and supersolution bridges on
  `Set.Ici a` and `Set.Icc a b`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_1710_07160

/-! ### Section 1: Regular 1D Hamiltonians and Viscosity Sub/Supersolutions on Sets -/

/-- Structural Crandall–Lions / Bardi–Capuzzo-Dolcetta regularity condition for a one-dimensional
stationary Hamiltonian `H : ℝ → ℝ → ℝ`: there exist constants `L, M ≥ 0` and a modulus of
continuity `ω : ℝ → ℝ` on `[0, ∞)` with `ω 0 = 0` such that
`|H x p - H y q| ≤ L * |x - y| * |p| + M * |p - q| + ω |x - y|` for all `x, y, p, q : ℝ`. -/
def IsRegularHamiltonian1D (H : ℝ → ℝ → ℝ) : Prop :=
  ∃ (L M : ℝ) (ω : ℝ → ℝ), 0 ≤ L ∧ 0 ≤ M ∧
    ContinuousOn ω (Set.Ici 0) ∧ MonotoneOn ω (Set.Ici 0) ∧ ω 0 = 0 ∧
    ∀ x y p q : ℝ, |H x p - H y q| ≤ L * |x - y| * |p| + M * |p - q| + ω |x - y|

/-- Definitional unfolding of `IsRegularHamiltonian1D`. -/
theorem isRegularHamiltonian1D_def (H : ℝ → ℝ → ℝ) :
    IsRegularHamiltonian1D H =
      (∃ (L M : ℝ) (ω : ℝ → ℝ), 0 ≤ L ∧ 0 ≤ M ∧
        ContinuousOn ω (Set.Ici 0) ∧ MonotoneOn ω (Set.Ici 0) ∧ ω 0 = 0 ∧
        ∀ x y p q : ℝ, |H x p - H y q| ≤ L * |x - y| * |p| + M * |p - q| + ω |x - y|) := by
  rw [IsRegularHamiltonian1D]

/-- Equivalence characterization of `IsRegularHamiltonian1D`. -/
@[grind =]
theorem isRegularHamiltonian1D_iff {H : ℝ → ℝ → ℝ} :
    IsRegularHamiltonian1D H ↔
      ∃ (L M : ℝ) (ω : ℝ → ℝ), 0 ≤ L ∧ 0 ≤ M ∧
        ContinuousOn ω (Set.Ici 0) ∧ MonotoneOn ω (Set.Ici 0) ∧ ω 0 = 0 ∧
        ∀ x y p q : ℝ, |H x p - H y q| ≤ L * |x - y| * |p| + M * |p - q| + ω |x - y| := by
  rw [isRegularHamiltonian1D_def]

/-- Any regular 1D Hamiltonian is jointly continuous on `ℝ × ℝ`. -/
theorem IsRegularHamiltonian1D.continuous_uncurry {H : ℝ → ℝ → ℝ}
    (hH : IsRegularHamiltonian1D H) : Continuous (Function.uncurry H) := by
  rcases hH with ⟨L, M, ω, _, _, hω_cont, _, hω0, hbound⟩
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, p₀⟩
  rw [Metric.continuousAt_iff]; intro ε hε
  have hω_at : Tendsto (fun z : ℝ × ℝ ↦ ω |x₀ - z.1|) (𝓝 (x₀, p₀)) (𝓝 0) := by
    rw [← hω0]
    have hc : Continuous (fun z : ℝ × ℝ ↦ |x₀ - z.1|) := (continuous_const.sub continuous_fst).abs
    have hm : Tendsto (fun z : ℝ × ℝ ↦ |x₀ - z.1|) (𝓝 (x₀, p₀)) (𝓝[Set.Ici 0] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc.tendsto (x₀, p₀),
        Eventually.of_forall fun _ ↦ abs_nonneg _⟩
    exact (hω_cont.continuousWithinAt (le_refl (0 : ℝ))).tendsto.comp hm
  have hlin_at :
      Tendsto (fun z : ℝ × ℝ ↦ L * |x₀ - z.1| * |p₀| + M * |p₀ - z.2| + ω |x₀ - z.1|)
        (𝓝 (x₀, p₀)) (𝓝 0) := by
    have hcA : Continuous (fun z : ℝ × ℝ ↦ L * |x₀ - z.1| * |p₀|) :=
      (continuous_const.mul (continuous_const.sub continuous_fst).abs).mul continuous_const
    have hcB : Continuous (fun z : ℝ × ℝ ↦ M * |p₀ - z.2|) :=
      continuous_const.mul (continuous_const.sub continuous_snd).abs
    have h1 : Tendsto (fun z : ℝ × ℝ ↦ L * |x₀ - z.1| * |p₀|) (𝓝 (x₀, p₀)) (𝓝 0) := by
      simpa using hcA.tendsto (x₀, p₀)
    have h2 : Tendsto (fun z : ℝ × ℝ ↦ M * |p₀ - z.2|) (𝓝 (x₀, p₀)) (𝓝 0) := by
      simpa using hcB.tendsto (x₀, p₀)
    simpa using (h1.add h2).add hω_at
  rcases Metric.tendsto_nhds_nhds.mp hlin_at ε hε with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have hb := hball hz; rw [Real.dist_eq, sub_zero] at hb; rw [Real.dist_eq]
  have hle := hbound x₀ z.1 p₀ z.2; rw [abs_sub_comm] at hle
  exact lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self _) hb)

/-- Spatial reflection `(x, p) ↦ H (-x) (-p)` preserves `IsRegularHamiltonian1D`. -/
theorem IsRegularHamiltonian1D.reflect {H : ℝ → ℝ → ℝ} (hH : IsRegularHamiltonian1D H) :
    IsRegularHamiltonian1D (fun x p ↦ H (-x) (-p)) := by
  rcases hH with ⟨L, M, ω, hL, hM, hωc, hωm, hω0, hbound⟩
  refine ⟨L, M, ω, hL, hM, hωc, hωm, hω0, fun x y p q ↦ ?_⟩
  have hxy : |-x - -y| = |x - y| := by rw [show -x - -y = -(x - y) by ring, abs_neg]
  have hpq : |-p - -q| = |p - q| := by rw [show -p - -q = -(p - q) by ring, abs_neg]
  have hb := hbound (-x) (-y) (-p) (-q); rwa [hxy, hpq, abs_neg] at hb

/-- Spatial translation `(x, p) ↦ H (x + c) p` preserves `IsRegularHamiltonian1D`. -/
theorem IsRegularHamiltonian1D.translate {H : ℝ → ℝ → ℝ} (hH : IsRegularHamiltonian1D H) (c : ℝ) :
    IsRegularHamiltonian1D (fun x p ↦ H (x + c) p) := by
  rcases hH with ⟨L, M, ω, hL, hM, hωc, hωm, hω0, hbound⟩
  refine ⟨L, M, ω, hL, hM, hωc, hωm, hω0, fun x y p q ↦ ?_⟩
  have hxy : |(x + c) - (y + c)| = |x - y| := by rw [show (x + c) - (y + c) = x - y by ring]
  have hb := hbound (x + c) (y + c) p q; rwa [hxy] at hb

/-- Subsolution-supersolution negation duality `(x, p) ↦ -H x (-p)` preserves
`IsRegularHamiltonian1D`. -/
theorem IsRegularHamiltonian1D.dual {H : ℝ → ℝ → ℝ} (hH : IsRegularHamiltonian1D H) :
    IsRegularHamiltonian1D (fun x p ↦ -H x (-p)) := by
  rcases hH with ⟨L, M, ω, hL, hM, hωc, hωm, hω0, hbound⟩
  refine ⟨L, M, ω, hL, hM, hωc, hωm, hω0, fun x y p q ↦ ?_⟩
  have hneg : |-H x (-p) - -H y (-q)| = |H x (-p) - H y (-q)| := by
    rw [show -H x (-p) - -H y (-q) = -(H x (-p) - H y (-q)) by ring, abs_neg]
  have hpq : |-p - -q| = |p - q| := by rw [show -p - -q = -(p - q) by ring, abs_neg]
  have hb := hbound x y (-p) (-q); rw [hpq, abs_neg] at hb; rwa [hneg]

/-- Viscosity subsolution of `lam * u(x) + H(x, u'(x)) = 0` on `Ω : Set ℝ`: `u` is continuous on
`Ω` and satisfies `lam * u x₀ + H x₀ (deriv φ x₀) ≤ 0` at every `x₀ ∈ Ω` and `φ ∈ C^1(ℝ)` for
which `u - φ` has a local maximum on `Ω` at `x₀`. -/
def IsViscositySubsolOn (lam : ℝ) (H : ℝ → ℝ → ℝ) (Ω : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u Ω ∧
    ∀ x₀ ∈ Ω, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀ → lam * u x₀ + H x₀ (deriv φ x₀) ≤ 0

/-- Definitional unfolding of `IsViscositySubsolOn`. -/
theorem isViscositySubsolOn_def (lam : ℝ) (H : ℝ → ℝ → ℝ) (Ω : Set ℝ) (u : ℝ → ℝ) :
    IsViscositySubsolOn lam H Ω u =
      (ContinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
          IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀ → lam * u x₀ + H x₀ (deriv φ x₀) ≤ 0) := by
  rw [IsViscositySubsolOn]

/-- Equivalence characterization of `IsViscositySubsolOn`. -/
@[grind =]
theorem isViscositySubsolOn_iff {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ} :
    IsViscositySubsolOn lam H Ω u ↔
      ContinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
          IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀ → lam * u x₀ + H x₀ (deriv φ x₀) ≤ 0 := by
  rw [isViscositySubsolOn_def]

/-- Continuity on `Ω` extracted from `IsViscositySubsolOn`. -/
theorem IsViscositySubsolOn.continuousOn {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ}
    (hu : IsViscositySubsolOn lam H Ω u) : ContinuousOn u Ω :=
  hu.1

/-- Test-function inequality extracted from `IsViscositySubsolOn`. -/
theorem IsViscositySubsolOn.subsol_ineq {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ}
    (hu : IsViscositySubsolOn lam H Ω u) {x₀ : ℝ} (hx₀ : x₀ ∈ Ω) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hmax : IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀) :
    lam * u x₀ + H x₀ (deriv φ x₀) ≤ 0 :=
  hu.2 x₀ hx₀ φ hφ hmax

/-- Viscosity supersolution of `lam * u(x) + H(x, u'(x)) = 0` on `Ω : Set ℝ`: `u` is continuous on
`Ω` and satisfies `0 ≤ lam * u x₀ + H x₀ (deriv φ x₀)` at every `x₀ ∈ Ω` and `φ ∈ C^1(ℝ)` for
which `u - φ` has a local minimum on `Ω` at `x₀`. -/
def IsViscositySupersolOn (lam : ℝ) (H : ℝ → ℝ → ℝ) (Ω : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u Ω ∧
    ∀ x₀ ∈ Ω, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      IsLocalMinOn (fun x ↦ u x - φ x) Ω x₀ → 0 ≤ lam * u x₀ + H x₀ (deriv φ x₀)

/-- Definitional unfolding of `IsViscositySupersolOn`. -/
theorem isViscositySupersolOn_def (lam : ℝ) (H : ℝ → ℝ → ℝ) (Ω : Set ℝ) (u : ℝ → ℝ) :
    IsViscositySupersolOn lam H Ω u =
      (ContinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
          IsLocalMinOn (fun x ↦ u x - φ x) Ω x₀ → 0 ≤ lam * u x₀ + H x₀ (deriv φ x₀)) := by
  rw [IsViscositySupersolOn]

/-- Equivalence characterization of `IsViscositySupersolOn`. -/
@[grind =]
theorem isViscositySupersolOn_iff {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ} :
    IsViscositySupersolOn lam H Ω u ↔
      ContinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
          IsLocalMinOn (fun x ↦ u x - φ x) Ω x₀ → 0 ≤ lam * u x₀ + H x₀ (deriv φ x₀) := by
  rw [isViscositySupersolOn_def]

/-- Continuity on `Ω` extracted from `IsViscositySupersolOn`. -/
theorem IsViscositySupersolOn.continuousOn {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ}
    (hu : IsViscositySupersolOn lam H Ω u) : ContinuousOn u Ω :=
  hu.1

/-- Test-function inequality extracted from `IsViscositySupersolOn`. -/
theorem IsViscositySupersolOn.supersol_ineq {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ}
    (hu : IsViscositySupersolOn lam H Ω u) {x₀ : ℝ} (hx₀ : x₀ ∈ Ω) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hmin : IsLocalMinOn (fun x ↦ u x - φ x) Ω x₀) :
    0 ≤ lam * u x₀ + H x₀ (deriv φ x₀) :=
  hu.2 x₀ hx₀ φ hφ hmin

/-- Viscosity solution of `lam * u(x) + H(x, u'(x)) = 0` on `Ω : Set ℝ`: simultaneously a
viscosity subsolution and viscosity supersolution on `Ω`. -/
def IsViscositySolOn (lam : ℝ) (H : ℝ → ℝ → ℝ) (Ω : Set ℝ) (u : ℝ → ℝ) : Prop :=
  IsViscositySubsolOn lam H Ω u ∧ IsViscositySupersolOn lam H Ω u

/-- Definitional unfolding of `IsViscositySolOn`. -/
theorem isViscositySolOn_def (lam : ℝ) (H : ℝ → ℝ → ℝ) (Ω : Set ℝ) (u : ℝ → ℝ) :
    IsViscositySolOn lam H Ω u =
      (IsViscositySubsolOn lam H Ω u ∧ IsViscositySupersolOn lam H Ω u) := by
  rw [IsViscositySolOn]

/-- Equivalence characterization of `IsViscositySolOn`. -/
@[simp, grind =]
theorem isViscositySolOn_iff {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ} :
    IsViscositySolOn lam H Ω u ↔
      IsViscositySubsolOn lam H Ω u ∧ IsViscositySupersolOn lam H Ω u := by
  rw [isViscositySolOn_def]

/-- Continuity on `Ω` extracted from `IsViscositySolOn`. -/
theorem IsViscositySolOn.continuousOn {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ}
    (hu : IsViscositySolOn lam H Ω u) : ContinuousOn u Ω :=
  hu.1.continuousOn

/-- Negation duality between viscosity supersolutions of `H` and viscosity subsolutions of
`(x, p) ↦ -H x (-p)`. -/
theorem isViscositySupersolOn_iff_subsol_dual {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ}
    {v : ℝ → ℝ} :
    IsViscositySupersolOn lam H Ω v ↔
      IsViscositySubsolOn lam (fun x p ↦ -H x (-p)) Ω (fun x ↦ -v x) := by
  constructor
  · rintro ⟨hvc, hv⟩; refine ⟨hvc.neg, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
    have hmin : IsLocalMinOn (fun x ↦ v x - (-φ x)) Ω x₀ := by
      filter_upwards [hmax] with x hx; linarith
    have hineq := hv x₀ hx₀ (fun x ↦ -φ x) hφ.neg hmin
    have hd : deriv (fun x ↦ -φ x) x₀ = -deriv φ x₀ := deriv.neg
    rw [hd] at hineq; linarith
  · rintro ⟨hvc, hv⟩; refine ⟨by simpa using hvc.neg, fun x₀ hx₀ φ hφ hmin ↦ ?_⟩
    have hmax : IsLocalMaxOn (fun x ↦ -v x - (-φ x)) Ω x₀ := by
      filter_upwards [hmin] with x hx; linarith
    have hineq := hv x₀ hx₀ (fun x ↦ -φ x) hφ.neg hmax
    have hd : deriv (fun x ↦ -φ x) x₀ = -deriv φ x₀ := deriv.neg
    dsimp only at hineq; rw [hd, neg_neg] at hineq; linarith

/-- Congruence of `IsViscositySubsolOn` under `Set.EqOn` on `Ω`. -/
theorem IsViscositySubsolOn.congr {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu : IsViscositySubsolOn lam H Ω u₁) (heq : Set.EqOn u₁ u₂ Ω) :
    IsViscositySubsolOn lam H Ω u₂ := by
  refine ⟨hu.continuousOn.congr heq.symm, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  rw [← heq hx₀]; refine hu.subsol_ineq hx₀ hφ ?_
  filter_upwards [hmax, self_mem_nhdsWithin] with x hx hxΩ; rwa [heq hxΩ, heq hx₀]

/-- Congruence of `IsViscositySupersolOn` under `Set.EqOn` on `Ω`. -/
theorem IsViscositySupersolOn.congr {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {v₁ v₂ : ℝ → ℝ}
    (hv : IsViscositySupersolOn lam H Ω v₁) (heq : Set.EqOn v₁ v₂ Ω) :
    IsViscositySupersolOn lam H Ω v₂ := by
  rw [isViscositySupersolOn_iff_subsol_dual] at hv ⊢
  exact hv.congr fun x hx ↦ by simp [heq hx]

/-- Congruence of `IsViscositySolOn` under `Set.EqOn` on `Ω`. -/
theorem IsViscositySolOn.congr {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu : IsViscositySolOn lam H Ω u₁) (heq : Set.EqOn u₁ u₂ Ω) :
    IsViscositySolOn lam H Ω u₂ :=
  ⟨hu.1.congr heq, hu.2.congr heq⟩

/-- Relative-neighborhood subdomain monotonicity for `IsViscositySubsolOn`. -/
theorem IsViscositySubsolOn.mono_nhdsWithin {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω Ω' : Set ℝ} {u : ℝ → ℝ}
    (hu : IsViscositySubsolOn lam H Ω u) (hsub : Ω' ⊆ Ω) (hnhds : ∀ x ∈ Ω', Ω' ∈ 𝓝[Ω] x) :
    IsViscositySubsolOn lam H Ω' u := by
  refine ⟨hu.continuousOn.mono hsub, fun x₀ hx₀ φ hφ hmax ↦ hu.subsol_ineq (hsub hx₀) hφ ?_⟩
  filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp hmax), hnhds x₀ hx₀]
    with x hx hxΩ' using hx hxΩ'

/-- Relative-neighborhood subdomain monotonicity for `IsViscositySupersolOn`. -/
theorem IsViscositySupersolOn.mono_nhdsWithin {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω Ω' : Set ℝ} {v : ℝ → ℝ}
    (hv : IsViscositySupersolOn lam H Ω v) (hsub : Ω' ⊆ Ω) (hnhds : ∀ x ∈ Ω', Ω' ∈ 𝓝[Ω] x) :
    IsViscositySupersolOn lam H Ω' v := by
  rw [isViscositySupersolOn_iff_subsol_dual] at hv ⊢; exact hv.mono_nhdsWithin hsub hnhds

/-- Relative-neighborhood subdomain monotonicity for `IsViscositySolOn`. -/
theorem IsViscositySolOn.mono_nhdsWithin {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω Ω' : Set ℝ} {u : ℝ → ℝ}
    (hu : IsViscositySolOn lam H Ω u) (hsub : Ω' ⊆ Ω) (hnhds : ∀ x ∈ Ω', Ω' ∈ 𝓝[Ω] x) :
    IsViscositySolOn lam H Ω' u :=
  ⟨hu.1.mono_nhdsWithin hsub hnhds, hu.2.mono_nhdsWithin hsub hnhds⟩

/-- Open-subdomain monotonicity for `IsViscositySubsolOn`. -/
theorem IsViscositySubsolOn.mono_open {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω Ω' : Set ℝ} {u : ℝ → ℝ}
    (hu : IsViscositySubsolOn lam H Ω u) (hsub : Ω' ⊆ Ω) (hopen : IsOpen Ω') :
    IsViscositySubsolOn lam H Ω' u :=
  hu.mono_nhdsWithin hsub fun _ hx ↦ nhdsWithin_le_nhds (hopen.mem_nhds hx)

/-- Open-subdomain monotonicity for `IsViscositySupersolOn`. -/
theorem IsViscositySupersolOn.mono_open {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω Ω' : Set ℝ} {v : ℝ → ℝ}
    (hv : IsViscositySupersolOn lam H Ω v) (hsub : Ω' ⊆ Ω) (hopen : IsOpen Ω') :
    IsViscositySupersolOn lam H Ω' v :=
  hv.mono_nhdsWithin hsub fun _ hx ↦ nhdsWithin_le_nhds (hopen.mem_nhds hx)

/-- Open-subdomain monotonicity for `IsViscositySolOn`. -/
theorem IsViscositySolOn.mono_open {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω Ω' : Set ℝ} {u : ℝ → ℝ}
    (hu : IsViscositySolOn lam H Ω u) (hsub : Ω' ⊆ Ω) (hopen : IsOpen Ω') :
    IsViscositySolOn lam H Ω' u :=
  ⟨hu.1.mono_open hsub hopen, hu.2.mono_open hsub hopen⟩

/-- Spatial reflection symmetry for `IsViscositySubsolOn`. -/
theorem IsViscositySubsolOn.reflect {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ}
    (hu : IsViscositySubsolOn lam H Ω u) :
    IsViscositySubsolOn lam (fun x p ↦ H (-x) (-p)) ((fun x ↦ -x) ⁻¹' Ω) (fun x ↦ u (-x)) := by
  refine ⟨hu.continuousOn.comp continuous_neg.continuousOn (Subset.refl _),
    fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  let ψ : ℝ → ℝ := fun y ↦ φ (-y)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp contDiff_neg
  have ht : Tendsto (fun y : ℝ ↦ -y) (𝓝 (-x₀)) (𝓝 x₀) := by simpa using continuous_neg.tendsto (-x₀)
  have hmaxΩ : IsLocalMaxOn (fun y ↦ u y - ψ y) Ω (-x₀) := by
    filter_upwards [nhdsWithin_le_nhds (ht.eventually (eventually_nhdsWithin_iff.mp hmax)),
      self_mem_nhdsWithin] with y hy hyΩ
    simpa [ψ] using hy (by simpa using hyΩ)
  have hdφ : HasDerivAt φ (deriv φ x₀) (- -x₀) := by
    rw [neg_neg]; exact (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hdψ : HasDerivAt ψ (deriv φ x₀ * -1) (-x₀) := hdφ.comp (-x₀) (hasDerivAt_neg (-x₀))
  have hineq : lam * u (-x₀) + H (-x₀) (deriv ψ (-x₀)) ≤ 0 := hu.subsol_ineq hx₀ hψ hmaxΩ
  rwa [show deriv ψ (-x₀) = -deriv φ x₀ by simpa using hdψ.deriv] at hineq

/-- Spatial reflection symmetry for `IsViscositySupersolOn`. -/
theorem IsViscositySupersolOn.reflect {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {v : ℝ → ℝ}
    (hv : IsViscositySupersolOn lam H Ω v) :
    IsViscositySupersolOn lam (fun x p ↦ H (-x) (-p)) ((fun x ↦ -x) ⁻¹' Ω) (fun x ↦ v (-x)) := by
  rw [isViscositySupersolOn_iff_subsol_dual] at hv ⊢; exact hv.reflect

/-- Spatial reflection symmetry for `IsViscositySolOn`. -/
theorem IsViscositySolOn.reflect {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ}
    (hu : IsViscositySolOn lam H Ω u) :
    IsViscositySolOn lam (fun x p ↦ H (-x) (-p)) ((fun x ↦ -x) ⁻¹' Ω) (fun x ↦ u (-x)) :=
  ⟨hu.1.reflect, hu.2.reflect⟩

/-- Spatial translation symmetry for `IsViscositySubsolOn`. -/
theorem IsViscositySubsolOn.translate {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ}
    (hu : IsViscositySubsolOn lam H Ω u) (c : ℝ) :
    IsViscositySubsolOn lam (fun x p ↦ H (x + c) p) ((fun x ↦ x + c) ⁻¹' Ω)
      (fun x ↦ u (x + c)) := by
  refine ⟨hu.continuousOn.comp (continuous_id.add continuous_const).continuousOn (Subset.refl _),
    fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  let ψ : ℝ → ℝ := fun y ↦ φ (y - c)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_id.sub contDiff_const)
  have hc : Continuous (fun y : ℝ ↦ y - c) := continuous_id.sub continuous_const
  have ht : Tendsto (fun y : ℝ ↦ y - c) (𝓝 (x₀ + c)) (𝓝 x₀) := by simpa using hc.tendsto (x₀ + c)
  have hmaxΩ : IsLocalMaxOn (fun y ↦ u y - ψ y) Ω (x₀ + c) := by
    filter_upwards [nhdsWithin_le_nhds (ht.eventually (eventually_nhdsWithin_iff.mp hmax)),
      self_mem_nhdsWithin] with y hy hyΩ
    simpa [ψ, add_sub_cancel_right] using hy (by simpa [sub_add_cancel] using hyΩ)
  have hdφ : HasDerivAt φ (deriv φ x₀) ((x₀ + c) - c) := by
    rw [add_sub_cancel_right]; exact (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hdψ : HasDerivAt ψ (deriv φ x₀ * 1) (x₀ + c) :=
    hdφ.comp (x₀ + c) ((hasDerivAt_id (x₀ + c)).sub_const c)
  have hineq : lam * u (x₀ + c) + H (x₀ + c) (deriv ψ (x₀ + c)) ≤ 0 := hu.subsol_ineq hx₀ hψ hmaxΩ
  rwa [show deriv ψ (x₀ + c) = deriv φ x₀ by simpa using hdψ.deriv] at hineq

/-- Spatial translation symmetry for `IsViscositySupersolOn`. -/
theorem IsViscositySupersolOn.translate {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {v : ℝ → ℝ}
    (hv : IsViscositySupersolOn lam H Ω v) (c : ℝ) :
    IsViscositySupersolOn lam (fun x p ↦ H (x + c) p) ((fun x ↦ x + c) ⁻¹' Ω)
      (fun x ↦ v (x + c)) := by
  rw [isViscositySupersolOn_iff_subsol_dual] at hv ⊢; exact hv.translate c

/-- Spatial translation symmetry for `IsViscositySolOn`. -/
theorem IsViscositySolOn.translate {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ}
    (hu : IsViscositySolOn lam H Ω u) (c : ℝ) :
    IsViscositySolOn lam (fun x p ↦ H (x + c) p) ((fun x ↦ x + c) ⁻¹' Ω) (fun x ↦ u (x + c)) :=
  ⟨hu.1.translate c, hu.2.translate c⟩

/-- Downward constant shift of a viscosity subsolution (`0 ≤ lam`, `0 ≤ C`). -/
theorem IsViscositySubsolOn.sub_const {lam C : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ}
    (hu : IsViscositySubsolOn lam H Ω u) (hlam : 0 ≤ lam) (hC : 0 ≤ C) :
    IsViscositySubsolOn lam H Ω (fun x ↦ u x - C) := by
  refine ⟨hu.continuousOn.sub continuousOn_const, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  have hmax' : IsLocalMaxOn (fun x ↦ u x - (φ x + C)) Ω x₀ := by
    filter_upwards [hmax] with x hx; linarith
  have hineq := hu.subsol_ineq hx₀ (hφ.add contDiff_const) hmax'
  rw [deriv_add_const C] at hineq; linarith [mul_nonneg hlam hC]

/-- Upward constant shift of a viscosity supersolution (`0 ≤ lam`, `0 ≤ C`). -/
theorem IsViscositySupersolOn.add_const {lam C : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {v : ℝ → ℝ}
    (hv : IsViscositySupersolOn lam H Ω v) (hlam : 0 ≤ lam) (hC : 0 ≤ C) :
    IsViscositySupersolOn lam H Ω (fun x ↦ v x + C) := by
  rw [isViscositySupersolOn_iff_subsol_dual] at hv ⊢
  exact (hv.sub_const hlam hC).congr fun _ _ ↦ by ring

/-- Strict local maximum characterization of `IsViscositySubsolOn` via `φ x + (x - x₀) ^ 2`. -/
theorem isViscositySubsolOn_iff_strict {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ} :
    IsViscositySubsolOn lam H Ω u ↔
      ContinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
        (∃ r > 0, ∀ x ∈ Ω, |x - x₀| < r → x ≠ x₀ → u x - φ x < u x₀ - φ x₀) →
        lam * u x₀ + H x₀ (deriv φ x₀) ≤ 0 := by
  refine ⟨fun hu ↦ ⟨hu.continuousOn, fun x₀ hx₀ φ hφ ⟨r, hr, hstr⟩ ↦ hu.subsol_ineq hx₀ hφ ?_⟩, ?_⟩
  · rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨r, hr, fun x hdist hxΩ ↦ ?_⟩
    by_cases hne : x = x₀
    · rw [hne]
    · exact le_of_lt (hstr x hxΩ (by simpa [Real.dist_eq] using hdist) hne)
  · rintro ⟨huc, hstrict⟩
    refine ⟨huc, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmax
    rcases hmax with ⟨r, hr, hball⟩
    let ψ : ℝ → ℝ := fun x ↦ φ x + (x - x₀) ^ 2
    have hψ : ContDiff ℝ 1 ψ := hφ.add ((contDiff_id.sub contDiff_const).pow 2)
    have hstr : ∃ r' > 0, ∀ x ∈ Ω, |x - x₀| < r' → x ≠ x₀ → u x - ψ x < u x₀ - ψ x₀ :=
      ⟨r, hr, fun x hxΩ hdist hne ↦ by
        have hle := hball (by simpa [Real.dist_eq] using hdist) hxΩ
        have hpos : 0 < (x - x₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        dsimp only [ψ]; linarith⟩
    have hdq : HasDerivAt (fun x ↦ (x - x₀) ^ 2) ((2 : ℕ) * (x₀ - x₀) ^ (2 - 1) * 1) x₀ :=
      ((hasDerivAt_id x₀).sub_const x₀).pow 2
    have hdψ : HasDerivAt ψ (deriv φ x₀ + 0) x₀ :=
      ((hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt).add (by simpa using hdq)
    have hineq := hstrict x₀ hx₀ ψ hψ hstr
    rwa [show deriv ψ x₀ = deriv φ x₀ by simpa using hdψ.deriv] at hineq

/-- Strict local minimum characterization of `IsViscositySupersolOn` via `φ x - (x - x₀) ^ 2`. -/
theorem isViscositySupersolOn_iff_strict {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {v : ℝ → ℝ} :
    IsViscositySupersolOn lam H Ω v ↔
      ContinuousOn v Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
        (∃ r > 0, ∀ x ∈ Ω, |x - x₀| < r → x ≠ x₀ → v x₀ - φ x₀ < v x - φ x) →
        0 ≤ lam * v x₀ + H x₀ (deriv φ x₀) := by
  rw [isViscositySupersolOn_iff_subsol_dual, isViscositySubsolOn_iff_strict]
  constructor
  · rintro ⟨hvc, hstrict⟩
    refine ⟨by simpa using hvc.neg, fun x₀ hx₀ φ hφ ⟨r, hr, hstr⟩ ↦ ?_⟩
    have hineq := hstrict x₀ hx₀ (fun x ↦ -φ x) hφ.neg
      ⟨r, hr, fun x hxΩ hd hne ↦ by linarith [hstr x hxΩ hd hne]⟩
    have hd : deriv (fun x ↦ -φ x) x₀ = -deriv φ x₀ := deriv.neg
    rw [hd, neg_neg] at hineq; linarith
  · rintro ⟨hvc, hstrict⟩
    refine ⟨hvc.neg, fun x₀ hx₀ φ hφ ⟨r, hr, hstr⟩ ↦ ?_⟩
    have hineq := hstrict x₀ hx₀ (fun x ↦ -φ x) hφ.neg
      ⟨r, hr, fun x hxΩ hd hne ↦ by linarith [hstr x hxΩ hd hne]⟩
    have hd : deriv (fun x ↦ -φ x) x₀ = -deriv φ x₀ := deriv.neg
    rw [hd] at hineq; linarith

private lemma continuousOn_of_tendstoLocallyUniformlyOn_open {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω : Set ℝ} {u_fam : ι → ℝ → ℝ} {u : ℝ → ℝ} (hopen : IsOpen Ω)
    (htend : TendstoLocallyUniformlyOn u_fam u l Ω)
    (hcont : ∀ᶠ i in l, ContinuousOn (u_fam i) Ω) : ContinuousOn u Ω := by
  intro x₀ hx₀
  rcases Metric.isOpen_iff.mp hopen x₀ hx₀ with ⟨r, hr, hball⟩
  let K := Set.Icc (x₀ - r / 2) (x₀ + r / 2)
  have hKΩ : K ⊆ Ω := fun x hx ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mp htend K hKΩ isCompact_Icc
  have huK : ContinuousOn u K := by
    rw [Metric.continuousOn_iff]; intro y hy ε hε
    have hev1 := Metric.tendstoUniformlyOn_iff.mp hunif (ε / 3) (by positivity)
    rcases (hev1.and hcont).exists with ⟨i, hi_dist, hi_c⟩
    rcases Metric.continuousOn_iff.mp (hi_c.mono hKΩ) y hy (ε / 3) (by positivity) with ⟨δ, hδ, hb⟩
    refine ⟨δ, hδ, fun z hz hzd ↦ ?_⟩
    have h3 : dist (u_fam i y) (u y) < ε / 3 := by rw [dist_comm]; exact hi_dist y hy
    linarith [dist_triangle4 (u z) (u_fam i z) (u_fam i y) (u y), hi_dist z hz, hb z hz hzd]
  exact (huK.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

/-- Crandall–Lions locally uniform limit stability for viscosity subsolutions on an open set `Ω`:
if `u_fam` converges locally uniformly on `Ω` along a nontrivial filter `l` to `u`, `H` is
jointly continuous, and `u_fam i` is eventually a viscosity subsolution on `Ω`, then `u` is a
viscosity subsolution on `Ω`. -/
theorem isViscositySubsolOn_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u_fam : ι → ℝ → ℝ} {u : ℝ → ℝ}
    (hopen : IsOpen Ω) (hH : Continuous (Function.uncurry H))
    (htend : TendstoLocallyUniformlyOn u_fam u l Ω)
    (hvisc : ∀ᶠ i in l, IsViscositySubsolOn lam H Ω (u_fam i)) :
    IsViscositySubsolOn lam H Ω u := by
  have hu_cont := continuousOn_of_tendstoLocallyUniformlyOn_open hopen htend
    (hvisc.mono fun _ h ↦ h.continuousOn)
  rw [isViscositySubsolOn_iff_strict]
  refine ⟨hu_cont, fun x₀ hx₀ φ hφ ⟨r₀, hr₀, hstr⟩ ↦ ?_⟩
  by_contra! hpos
  set c := lam * u x₀ + H x₀ (deriv φ x₀)
  rcases Metric.isOpen_iff.mp hopen x₀ hx₀ with ⟨r₁, hr₁, hball₁⟩
  set r := min r₀ r₁ / 2 with hr_def
  have hr : 0 < r := by positivity
  let K := Set.Icc (x₀ - r) (x₀ + r)
  have hKΩ : K ⊆ Ω := fun x hx ↦ hball₁ <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1, hr_def, min_le_right r₀ r₁],
      by linarith [hx.2, hr_def, min_le_right r₀ r₁]⟩
  have hF_cont : ContinuousAt (fun y ↦ lam * u y + H y (deriv φ y)) x₀ :=
    (continuousAt_const.mul ((hu_cont.mono hKΩ).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith)))).add
      (hH.comp (continuous_id.prodMk hφ.continuous_deriv_one)).continuousAt
  rcases Metric.continuousAt_iff.mp hF_cont (c / 2) (by positivity) with ⟨δ₀, hδ₀, hF_ball⟩
  set δ := min δ₀ (r / 2) with hδ_def
  have hδ : 0 < δ := by positivity
  let K_bd := Set.Icc (x₀ - r) (x₀ - δ) ∪ Set.Icc (x₀ + δ) (x₀ + r)
  have hK_bd_sub : K_bd ⊆ K := fun x hx ↦ by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hgap_cont : ContinuousOn (fun x ↦ (u x₀ - φ x₀) - (u x - φ x)) K_bd :=
    continuousOn_const.sub ((hu_cont.mono (hK_bd_sub.trans hKΩ)).sub hφ.continuous.continuousOn)
  rcases (isCompact_Icc.union isCompact_Icc).exists_isMinOn
    ⟨x₀ + δ, Or.inr ⟨le_rfl, by linarith [hδ_def, min_le_right δ₀ (r / 2)]⟩⟩ hgap_cont with
    ⟨x_m, hx_m, hmin_bd⟩
  have hη₀ : 0 < (u x₀ - φ x₀) - (u x_m - φ x_m) := by
    have hx_ne : x_m ≠ x₀ := by rcases hx_m with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
    have hxK := hK_bd_sub hx_m
    have hx_lt : |x_m - x₀| < r₀ := abs_lt.mpr
      ⟨by linarith [hxK.1, hr_def, min_le_left r₀ r₁],
        by linarith [hxK.2, hr_def, min_le_left r₀ r₁]⟩
    linarith [hstr x_m (hKΩ hxK) hx_lt hx_ne]
  set η₀ := (u x₀ - φ x₀) - (u x_m - φ x_m)
  set η := min (η₀ / 3) (c / (4 * (|lam| + 1))) with hη_def
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mp htend K hKΩ isCompact_Icc
  rcases ((Metric.tendstoUniformlyOn_iff.mp hunif η (by positivity)).and hvisc).exists with
    ⟨i, hi_dist, hi_visc⟩
  have hx₀K : x₀ ∈ K := ⟨by linarith, by linarith⟩
  have hdiff_cont : ContinuousOn (fun x ↦ u_fam i x - φ x) K :=
    (hi_visc.continuousOn.mono hKΩ).sub hφ.continuous.continuousOn
  rcases isCompact_Icc.exists_isMaxOn ⟨x₀, hx₀K⟩ hdiff_cont with ⟨y, hyK, hymax⟩
  have hy_not_bd : y ∉ K_bd := fun hy_bd ↦ by
    have h1 : (u x₀ - φ x₀) - (u y - φ y) ≥ η₀ := hmin_bd hy_bd
    have hd1 : |u_fam i y - u y| < η := by rw [abs_sub_comm, ← Real.dist_eq]; exact hi_dist y hyK
    have hd2 : |u_fam i x₀ - u x₀| < η := by
      rw [abs_sub_comm, ← Real.dist_eq]; exact hi_dist x₀ hx₀K
    have hη_le : η ≤ η₀ / 3 := by rw [hη_def]; exact min_le_left _ _
    have hmax_x₀ : u_fam i x₀ - φ x₀ ≤ u_fam i y - φ y := hymax hx₀K
    linarith [abs_lt.mp hd1, abs_lt.mp hd2]
  have hy_lt_δ : |y - x₀| < δ := by
    rw [abs_lt]; by_contra hnot; push Not at hnot; apply hy_not_bd
    by_cases hleft : y - x₀ ≤ -δ
    · exact Or.inl ⟨hyK.1, by linarith⟩
    · exact Or.inr ⟨by linarith [hnot (by linarith)], hyK.2⟩
  have hy_locmax : IsLocalMaxOn (fun x ↦ u_fam i x - φ x) Ω y := by
    rcases abs_lt.mp hy_lt_δ with ⟨hl, hu⟩
    have hK_nhds_y : K ∈ 𝓝 y :=
      Icc_mem_nhds (by linarith [hδ_def, min_le_right δ₀ (r / 2)])
        (by linarith [hδ_def, min_le_right δ₀ (r / 2)])
    filter_upwards [nhdsWithin_le_nhds hK_nhds_y] with x hxK using hymax hxK
  have hineq := hi_visc.subsol_ineq (hKΩ hyK) hφ hy_locmax
  have hb := hF_ball (by rw [Real.dist_eq]; exact lt_of_lt_of_le hy_lt_δ (min_le_left _ _))
  rw [Real.dist_eq] at hb
  have hd : |u_fam i y - u y| < η := by rw [abs_sub_comm, ← Real.dist_eq]; exact hi_dist y hyK
  have hlam_diff : |lam * u_fam i y - lam * u y| ≤ c / 4 := by
    calc |lam * u_fam i y - lam * u y|
        = |lam| * |u_fam i y - u y| := by rw [← mul_sub, abs_mul]
      _ ≤ (|lam| + 1) * η := by nlinarith [abs_nonneg lam, abs_nonneg (u_fam i y - u y)]
      _ ≤ (|lam| + 1) * (c / (4 * (|lam| + 1))) := by
          rw [hη_def]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = c / 4 := by field_simp
  linarith [(abs_lt.mp hb).1, (abs_le.mp hlam_diff).1]

/-- Crandall–Lions locally uniform limit stability for viscosity supersolutions on an open set
`Ω`. -/
theorem isViscositySupersolOn_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {v_fam : ι → ℝ → ℝ} {v : ℝ → ℝ}
    (hopen : IsOpen Ω) (hH : Continuous (Function.uncurry H))
    (htend : TendstoLocallyUniformlyOn v_fam v l Ω)
    (hvisc : ∀ᶠ i in l, IsViscositySupersolOn lam H Ω (v_fam i)) :
    IsViscositySupersolOn lam H Ω v := by
  rw [isViscositySupersolOn_iff_subsol_dual]
  have hH_dual : Continuous (Function.uncurry fun x p ↦ -H x (-p)) :=
    (hH.comp (continuous_fst.prodMk continuous_snd.neg)).neg
  have htend_neg : TendstoLocallyUniformlyOn (fun i x ↦ -v_fam i x) (fun x ↦ -v x) l Ω :=
    uniformContinuous_neg.comp_tendstoLocallyUniformlyOn htend
  refine isViscositySubsolOn_of_tendstoLocallyUniformlyOn hopen hH_dual htend_neg ?_
  filter_upwards [hvisc] with i hi; exact isViscositySupersolOn_iff_subsol_dual.mp hi

/-- Crandall–Lions locally uniform limit stability for viscosity solutions on an open set `Ω`. -/
theorem isViscositySolOn_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u_fam : ι → ℝ → ℝ} {u : ℝ → ℝ}
    (hopen : IsOpen Ω) (hH : Continuous (Function.uncurry H))
    (htend : TendstoLocallyUniformlyOn u_fam u l Ω)
    (hvisc : ∀ᶠ i in l, IsViscositySolOn lam H Ω (u_fam i)) :
    IsViscositySolOn lam H Ω u :=
  ⟨isViscositySubsolOn_of_tendstoLocallyUniformlyOn hopen hH htend (hvisc.mono fun _ h ↦ h.1),
    isViscositySupersolOn_of_tendstoLocallyUniformlyOn hopen hH htend (hvisc.mono fun _ h ↦ h.2)⟩

/-- Uniform limit stability for viscosity subsolutions on an open set `Ω`. -/
theorem isViscositySubsolOn_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u_fam : ι → ℝ → ℝ} {u : ℝ → ℝ}
    (hopen : IsOpen Ω) (hH : Continuous (Function.uncurry H))
    (htend : TendstoUniformlyOn u_fam u l Ω)
    (hvisc : ∀ᶠ i in l, IsViscositySubsolOn lam H Ω (u_fam i)) :
    IsViscositySubsolOn lam H Ω u :=
  isViscositySubsolOn_of_tendstoLocallyUniformlyOn hopen hH htend.tendstoLocallyUniformlyOn hvisc

/-- Uniform limit stability for viscosity supersolutions on an open set `Ω`. -/
theorem isViscositySupersolOn_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {v_fam : ι → ℝ → ℝ} {v : ℝ → ℝ}
    (hopen : IsOpen Ω) (hH : Continuous (Function.uncurry H))
    (htend : TendstoUniformlyOn v_fam v l Ω)
    (hvisc : ∀ᶠ i in l, IsViscositySupersolOn lam H Ω (v_fam i)) :
    IsViscositySupersolOn lam H Ω v :=
  isViscositySupersolOn_of_tendstoLocallyUniformlyOn hopen hH htend.tendstoLocallyUniformlyOn hvisc

/-- Uniform limit stability for viscosity solutions on an open set `Ω`. -/
theorem isViscositySolOn_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u_fam : ι → ℝ → ℝ} {u : ℝ → ℝ}
    (hopen : IsOpen Ω) (hH : Continuous (Function.uncurry H))
    (htend : TendstoUniformlyOn u_fam u l Ω)
    (hvisc : ∀ᶠ i in l, IsViscositySolOn lam H Ω (u_fam i)) :
    IsViscositySolOn lam H Ω u :=
  isViscositySolOn_of_tendstoLocallyUniformlyOn hopen hH htend.tendstoLocallyUniformlyOn hvisc

/-! #### Classical Derivative and One-Sided Fermat Bridges -/

/-- Interior Fermat equality at a local maximum of `u - φ` when `Ω ∈ 𝓝 x₀`. -/
theorem deriv_eq_of_isLocalMaxOn_nhds {Ω : Set ℝ} {u φ : ℝ → ℝ} {u' x₀ : ℝ}
    (hΩ : Ω ∈ 𝓝 x₀) (hu : HasDerivAt u u' x₀) (hφ : ContDiff ℝ 1 φ)
    (hmax : IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀) :
    deriv φ x₀ = u' := by
  have hdφ : HasDerivAt φ (deriv φ x₀) x₀ :=
    (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hloc : IsLocalMax (fun x ↦ u x - φ x) x₀ := hmax.isLocalMax hΩ
  have hzero := hloc.hasDerivAt_eq_zero (hu.sub hdφ)
  linarith

/-- Interior Fermat equality at a local minimum of `v - φ` when `Ω ∈ 𝓝 x₀`. -/
theorem deriv_eq_of_isLocalMinOn_nhds {Ω : Set ℝ} {v φ : ℝ → ℝ} {v' x₀ : ℝ}
    (hΩ : Ω ∈ 𝓝 x₀) (hv : HasDerivAt v v' x₀) (hφ : ContDiff ℝ 1 φ)
    (hmin : IsLocalMinOn (fun x ↦ v x - φ x) Ω x₀) :
    deriv φ x₀ = v' := by
  have hdφ : HasDerivAt φ (deriv φ x₀) x₀ :=
    (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hloc : IsLocalMin (fun x ↦ v x - φ x) x₀ := hmin.isLocalMin hΩ
  have hzero := hloc.hasDerivAt_eq_zero (hv.sub hdφ)
  linarith

/-- Classical `HasDerivAt` subsolution bridge on an open set `Ω`. -/
theorem isViscositySubsolOn_of_hasDerivAt {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ}
    (hopen : IsOpen Ω)
    (hderiv : ∀ x ∈ Ω, ∃ u' : ℝ, HasDerivAt u u' x ∧ lam * u x + H x u' ≤ 0) :
    IsViscositySubsolOn lam H Ω u := by
  refine ⟨fun x hx ↦ ?_, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  · rcases hderiv x hx with ⟨u', hu', _⟩
    exact hu'.continuousAt.continuousWithinAt
  · rcases hderiv x₀ hx₀ with ⟨u', hu', hineq⟩
    rwa [deriv_eq_of_isLocalMaxOn_nhds (hopen.mem_nhds hx₀) hu' hφ hmax]

/-- Classical `DifferentiableAt` subsolution bridge on an open set `Ω`. -/
theorem isViscositySubsolOn_of_differentiableAt {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u : ℝ → ℝ}
    (hopen : IsOpen Ω) (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ u x)
    (hineq : ∀ x ∈ Ω, lam * u x + H x (deriv u x) ≤ 0) :
    IsViscositySubsolOn lam H Ω u :=
  isViscositySubsolOn_of_hasDerivAt hopen fun x hx ↦
    ⟨deriv u x, (hdiff x hx).hasDerivAt, hineq x hx⟩

/-- Classical `HasDerivAt` supersolution bridge on an open set `Ω`. -/
theorem isViscositySupersolOn_of_hasDerivAt {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {v : ℝ → ℝ}
    (hopen : IsOpen Ω)
    (hderiv : ∀ x ∈ Ω, ∃ v' : ℝ, HasDerivAt v v' x ∧ 0 ≤ lam * v x + H x v') :
    IsViscositySupersolOn lam H Ω v := by
  refine ⟨fun x hx ↦ ?_, fun x₀ hx₀ φ hφ hmin ↦ ?_⟩
  · rcases hderiv x hx with ⟨v', hv', _⟩
    exact hv'.continuousAt.continuousWithinAt
  · rcases hderiv x₀ hx₀ with ⟨v', hv', hineq⟩
    rwa [deriv_eq_of_isLocalMinOn_nhds (hopen.mem_nhds hx₀) hv' hφ hmin]

/-- Classical `DifferentiableAt` supersolution bridge on an open set `Ω`. -/
theorem isViscositySupersolOn_of_differentiableAt {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {v : ℝ → ℝ}
    (hopen : IsOpen Ω) (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ v x)
    (hineq : ∀ x ∈ Ω, 0 ≤ lam * v x + H x (deriv v x)) :
    IsViscositySupersolOn lam H Ω v :=
  isViscositySupersolOn_of_hasDerivAt hopen fun x hx ↦
    ⟨deriv v x, (hdiff x hx).hasDerivAt, hineq x hx⟩

/-- Right-sided Fermat inequality at a left endpoint `a`: if `Set.Ioo a b ⊆ Ω` for some `b > a`,
`HasDerivWithinAt u u' Ω a`, `φ ∈ C^1(ℝ)`, and `u - φ` has a local maximum on `Ω` at `a`, then
`u' ≤ deriv φ a`. -/
theorem le_deriv_of_isLocalMaxOn_left {Ω : Set ℝ} {u φ : ℝ → ℝ} {u' a b : ℝ}
    (hab : a < b) (hsub : Set.Ioo a b ⊆ Ω) (hu : HasDerivWithinAt u u' Ω a)
    (hφ : ContDiff ℝ 1 φ) (hmax : IsLocalMaxOn (fun x ↦ u x - φ x) Ω a) :
    u' ≤ deriv φ a := by
  have hdφ : HasDerivWithinAt φ (deriv φ a) Ω a :=
    (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hdiff := (hu.sub hdφ).hasFDerivWithinAt
  have h1 : (1 : ℝ) ∈ posTangentConeAt Ω a := by
    rw [one_mem_posTangentConeAt_iff_frequently]
    have hne : (𝓝[>] a).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun x hx ↦ hsub hx).frequently
  have hle := hmax.hasFDerivWithinAt_nonpos hdiff h1
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hle
  linarith

/-- Right-sided Fermat inequality at a left endpoint `a` for a local minimum of `v - φ`:
`deriv φ a ≤ v'`. -/
theorem deriv_le_of_isLocalMinOn_left {Ω : Set ℝ} {v φ : ℝ → ℝ} {v' a b : ℝ}
    (hab : a < b) (hsub : Set.Ioo a b ⊆ Ω) (hv : HasDerivWithinAt v v' Ω a)
    (hφ : ContDiff ℝ 1 φ) (hmin : IsLocalMinOn (fun x ↦ v x - φ x) Ω a) :
    deriv φ a ≤ v' := by
  have hmax : IsLocalMaxOn (fun x ↦ -v x - (-φ x)) Ω a := by
    filter_upwards [hmin] with x hx; linarith
  have hle := le_deriv_of_isLocalMaxOn_left hab hsub hv.neg hφ.neg hmax
  have hdn : deriv (fun x ↦ -φ x) a = -deriv φ a := deriv.neg
  linarith

/-- Left-sided Fermat inequality at a right endpoint `b`: if `Set.Ioo a b ⊆ Ω` for some `a < b`,
`HasDerivWithinAt u u' Ω b`, `φ ∈ C^1(ℝ)`, and `u - φ` has a local maximum on `Ω` at `b`, then
`deriv φ b ≤ u'`. -/
theorem deriv_le_of_isLocalMaxOn_right {Ω : Set ℝ} {u φ : ℝ → ℝ} {u' a b : ℝ}
    (hab : a < b) (hsub : Set.Ioo a b ⊆ Ω) (hu : HasDerivWithinAt u u' Ω b)
    (hφ : ContDiff ℝ 1 φ) (hmax : IsLocalMaxOn (fun x ↦ u x - φ x) Ω b) :
    deriv φ b ≤ u' := by
  let Ω' := (fun x : ℝ ↦ -x) ⁻¹' Ω
  have hsub' : Set.Ioo (-b) (-a) ⊆ Ω' := fun y hy ↦ hsub ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hu' : HasDerivWithinAt (fun y ↦ u (-y)) (u' * -1) Ω' (-b) := by
    have hbu : HasDerivWithinAt u u' Ω (- -b) := by simpa using hu
    exact hbu.comp (-b) (hasDerivAt_neg (-b)).hasDerivWithinAt (fun y hy ↦ hy)
  let ψ : ℝ → ℝ := fun y ↦ φ (-y)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp contDiff_neg
  have hmax' : IsLocalMaxOn (fun y ↦ u (-y) - ψ y) Ω' (-b) := by
    have ht : Tendsto (fun y : ℝ ↦ -y) (𝓝 (-b)) (𝓝 b) := by simpa using continuous_neg.tendsto (-b)
    filter_upwards [nhdsWithin_le_nhds (ht.eventually (eventually_nhdsWithin_iff.mp hmax)),
      self_mem_nhdsWithin] with y hy hyΩ'
    simpa [ψ] using hy hyΩ'
  have hdφ' : deriv ψ (-b) = -deriv φ b := by
    have hdφ : HasDerivAt φ (deriv φ b) (- -b) := by
      rw [neg_neg]; exact (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hdψ : HasDerivAt ψ (deriv φ b * -1) (-b) := hdφ.comp (-b) (hasDerivAt_neg (-b))
    simpa using hdψ.deriv
  have hle := le_deriv_of_isLocalMaxOn_left (neg_lt_neg hab) hsub' hu' hψ hmax'
  linarith

/-- Left-sided Fermat inequality at a right endpoint `b` for a local minimum of `v - φ`:
`v' ≤ deriv φ b`. -/
theorem le_deriv_of_isLocalMinOn_right {Ω : Set ℝ} {v φ : ℝ → ℝ} {v' a b : ℝ}
    (hab : a < b) (hsub : Set.Ioo a b ⊆ Ω) (hv : HasDerivWithinAt v v' Ω b)
    (hφ : ContDiff ℝ 1 φ) (hmin : IsLocalMinOn (fun x ↦ v x - φ x) Ω b) :
    v' ≤ deriv φ b := by
  have hmax : IsLocalMaxOn (fun x ↦ -v x - (-φ x)) Ω b := by
    filter_upwards [hmin] with x hx; linarith
  have hle := deriv_le_of_isLocalMaxOn_right hab hsub hv.neg hφ.neg hmax
  have hdn : deriv (fun x ↦ -φ x) b = -deriv φ b := deriv.neg
  linarith

/-- Classical one-sided `HasDerivWithinAt` supersolution bridge on `Set.Ici a`. -/
theorem isViscositySupersolOn_Ici_of_hasDerivWithinAt {lam a : ℝ} {H : ℝ → ℝ → ℝ}
    {v v' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Ici a, HasDerivWithinAt v (v' x) (Set.Ici a) x)
    (hint : ∀ x > a, 0 ≤ lam * v x + H x (v' x))
    (hbd : ∀ q ≤ v' a, 0 ≤ lam * v a + H a q) :
    IsViscositySupersolOn lam H (Set.Ici a) v := by
  refine ⟨fun x hx ↦ (hderiv x hx).continuousWithinAt, fun x₀ hx₀ φ hφ hmin ↦ ?_⟩
  by_cases heq : x₀ = a
  · subst heq
    exact hbd (deriv φ x₀) (deriv_le_of_isLocalMinOn_left (lt_add_one x₀)
      (fun x hx ↦ le_of_lt hx.1) (hderiv x₀ hx₀) hφ hmin)
  · have hgt : a < x₀ := lt_of_le_of_ne hx₀ (Ne.symm heq)
    have hnhds : Set.Ici a ∈ 𝓝 x₀ := Ici_mem_nhds hgt
    rw [deriv_eq_of_isLocalMinOn_nhds hnhds ((hderiv x₀ hx₀).hasDerivAt hnhds) hφ hmin]
    exact hint x₀ hgt

/-- Classical one-sided `HasDerivWithinAt` subsolution bridge on `Set.Ici a`. -/
theorem isViscositySubsolOn_Ici_of_hasDerivWithinAt {lam a : ℝ} {H : ℝ → ℝ → ℝ}
    {u u' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Ici a, HasDerivWithinAt u (u' x) (Set.Ici a) x)
    (hint : ∀ x > a, lam * u x + H x (u' x) ≤ 0)
    (hbd : ∀ q ≥ u' a, lam * u a + H a q ≤ 0) :
    IsViscositySubsolOn lam H (Set.Ici a) u := by
  refine ⟨fun x hx ↦ (hderiv x hx).continuousWithinAt, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  by_cases heq : x₀ = a
  · subst heq
    exact hbd (deriv φ x₀) (le_deriv_of_isLocalMaxOn_left (lt_add_one x₀)
      (fun x hx ↦ le_of_lt hx.1) (hderiv x₀ hx₀) hφ hmax)
  · have hgt : a < x₀ := lt_of_le_of_ne hx₀ (Ne.symm heq)
    have hnhds : Set.Ici a ∈ 𝓝 x₀ := Ici_mem_nhds hgt
    rw [deriv_eq_of_isLocalMaxOn_nhds hnhds ((hderiv x₀ hx₀).hasDerivAt hnhds) hφ hmax]
    exact hint x₀ hgt

/-- Classical one-sided `HasDerivWithinAt` supersolution bridge on `Set.Icc a b` (`a < b`). -/
theorem isViscositySupersolOn_Icc_of_hasDerivWithinAt {lam a b : ℝ} {H : ℝ → ℝ → ℝ}
    {v v' : ℝ → ℝ} (hab : a < b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt v (v' x) (Set.Icc a b) x)
    (hint : ∀ x ∈ Set.Ioo a b, 0 ≤ lam * v x + H x (v' x))
    (hleft : ∀ q ≤ v' a, 0 ≤ lam * v a + H a q)
    (hright : ∀ q ≥ v' b, 0 ≤ lam * v b + H b q) :
    IsViscositySupersolOn lam H (Set.Icc a b) v := by
  refine ⟨fun x hx ↦ (hderiv x hx).continuousWithinAt, fun x₀ hx₀ φ hφ hmin ↦ ?_⟩
  by_cases hxa : x₀ = a
  · subst hxa
    exact hleft (deriv φ x₀) (deriv_le_of_isLocalMinOn_left hab Ioo_subset_Icc_self
      (hderiv x₀ hx₀) hφ hmin)
  · by_cases hxb : x₀ = b
    · subst hxb
      exact hright (deriv φ x₀) (le_deriv_of_isLocalMinOn_right hab Ioo_subset_Icc_self
        (hderiv x₀ hx₀) hφ hmin)
    · have hgt : a < x₀ := lt_of_le_of_ne hx₀.1 (Ne.symm hxa)
      have hlt : x₀ < b := lt_of_le_of_ne hx₀.2 hxb
      have hnhds : Set.Icc a b ∈ 𝓝 x₀ := Icc_mem_nhds hgt hlt
      rw [deriv_eq_of_isLocalMinOn_nhds hnhds ((hderiv x₀ hx₀).hasDerivAt hnhds) hφ hmin]
      exact hint x₀ ⟨hgt, hlt⟩

/-- Classical one-sided `HasDerivWithinAt` subsolution bridge on `Set.Icc a b` (`a < b`). -/
theorem isViscositySubsolOn_Icc_of_hasDerivWithinAt {lam a b : ℝ} {H : ℝ → ℝ → ℝ}
    {u u' : ℝ → ℝ} (hab : a < b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt u (u' x) (Set.Icc a b) x)
    (hint : ∀ x ∈ Set.Ioo a b, lam * u x + H x (u' x) ≤ 0)
    (hleft : ∀ q ≥ u' a, lam * u a + H a q ≤ 0)
    (hright : ∀ q ≤ u' b, lam * u b + H b q ≤ 0) :
    IsViscositySubsolOn lam H (Set.Icc a b) u := by
  refine ⟨fun x hx ↦ (hderiv x hx).continuousWithinAt, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  by_cases hxa : x₀ = a
  · subst hxa
    exact hleft (deriv φ x₀) (le_deriv_of_isLocalMaxOn_left hab Ioo_subset_Icc_self
      (hderiv x₀ hx₀) hφ hmax)
  · by_cases hxb : x₀ = b
    · subst hxb
      exact hright (deriv φ x₀) (deriv_le_of_isLocalMaxOn_right hab Ioo_subset_Icc_self
        (hderiv x₀ hx₀) hφ hmax)
    · have hgt : a < x₀ := lt_of_le_of_ne hx₀.1 (Ne.symm hxa)
      have hlt : x₀ < b := lt_of_le_of_ne hx₀.2 hxb
      have hnhds : Set.Icc a b ∈ 𝓝 x₀ := Icc_mem_nhds hgt hlt
      rw [deriv_eq_of_isLocalMaxOn_nhds hnhds ((hderiv x₀ hx₀).hasDerivAt hnhds) hφ hmax]
      exact hint x₀ ⟨hgt, hlt⟩

/-! ### Section 2: 1D Variable-Doubling Comparison Principles -/

/-- Uniform boundedness of `u : ℝ → ℝ` on a domain `Ω : Set ℝ`. -/
def IsBoundedOn (Ω : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ B ≥ 0, ∀ x ∈ Ω, |u x| ≤ B

/-- Definitional unfolding of `IsBoundedOn`. -/
theorem isBoundedOn_def (Ω : Set ℝ) (u : ℝ → ℝ) :
    IsBoundedOn Ω u = (∃ B ≥ 0, ∀ x ∈ Ω, |u x| ≤ B) := by
  rw [IsBoundedOn]

/-- Equivalence characterization of `IsBoundedOn`. -/
@[grind =]
theorem isBoundedOn_iff {Ω : Set ℝ} {u : ℝ → ℝ} :
    IsBoundedOn Ω u ↔ ∃ B ≥ 0, ∀ x ∈ Ω, |u x| ≤ B := by
  rw [isBoundedOn_def]

/-- Negation preserves `IsBoundedOn`. -/
theorem IsBoundedOn.neg {Ω : Set ℝ} {u : ℝ → ℝ} (hu : IsBoundedOn Ω u) :
    IsBoundedOn Ω (fun x ↦ -u x) := by
  rcases hu with ⟨B, hB, h⟩
  exact ⟨B, hB, fun x hx ↦ by simpa using h x hx⟩

/-- Adding a constant preserves `IsBoundedOn`. -/
theorem IsBoundedOn.add_const {Ω : Set ℝ} {u : ℝ → ℝ} (hu : IsBoundedOn Ω u) (C : ℝ) :
    IsBoundedOn Ω (fun x ↦ u x + C) := by
  rcases hu with ⟨B, hB, h⟩
  refine ⟨B + |C|, by positivity, fun x hx ↦ ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (h x hx) le_rfl)

/-- Spatial reflection preserves `IsBoundedOn`. -/
theorem IsBoundedOn.reflect {Ω : Set ℝ} {u : ℝ → ℝ} (hu : IsBoundedOn Ω u) :
    IsBoundedOn ((fun x ↦ -x) ⁻¹' Ω) (fun x ↦ u (-x)) := by
  rcases hu with ⟨B, hB, h⟩
  exact ⟨B, hB, fun x hx ↦ h (-x) hx⟩

private lemma sq_diff_tendsto_zero {xn yn : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, (((n : ℝ) + 1) * (xn n - yn n) - 1) ^ 2 ≤ C) :
    Tendsto (fun n : ℕ ↦ (xn n - yn n) ^ 2) atTop (𝓝 0) := by
  have hev : ∀ᶠ n : ℕ in atTop, (xn n - yn n) ^ 2 ≤ 2 * (max C 0 + 1) / ((n : ℝ) + 1) ^ 2 := by
    filter_upwards [h] with n hn
    have h1 : (((n : ℝ) + 1) * (xn n - yn n)) ^ 2 ≤ 2 * (max C 0 + 1) := by
      have hz := sq_nonneg ((((n : ℝ) + 1) * (xn n - yn n)) - 2)
      linarith [hn.trans (le_max_left C 0)]
    rw [mul_pow] at h1; exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hev ?_
  simpa using tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma abs_tendsto_zero_of_sq {f : ℕ → ℝ} (h : Tendsto (fun n ↦ f n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ |f n|) atTop (𝓝 0) := by
  have ht := (Continuous.tendsto Real.continuous_sqrt 0).comp h
  rw [Real.sqrt_zero] at ht; exact ht.congr fun _ ↦ Real.sqrt_sq_eq_abs _

private lemma tendsto_of_abs_sub_tendsto_zero {x : ℕ → ℝ} {x₀ : ℝ}
    (h : Tendsto (fun n ↦ |x n - x₀|) atTop (𝓝 0)) : Tendsto x atTop (𝓝 x₀) :=
  Metric.tendsto_atTop.mpr fun ε hε ↦ by
    rcases Metric.tendsto_atTop.mp h ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩

private lemma uniform_diff_tendsto_zero {v : ℝ → ℝ} {K : Set ℝ} {xn yn : ℕ → ℝ}
    (hK : IsCompact K) (hv : ContinuousOn v K) (hxn : ∀ n, xn n ∈ K) (hyn : ∀ n, yn n ∈ K)
    (hdiff : Tendsto (fun n ↦ |xn n - yn n|) atTop (𝓝 0)) :
    Tendsto (fun n ↦ |v (xn n) - v (yn n)|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hv) ε hε
    with ⟨δ, hδ, huc⟩
  rcases Metric.tendsto_atTop.mp hdiff δ hδ with ⟨N, hN⟩
  exact ⟨N, fun n hn ↦ by
    simpa [Real.dist_eq] using huc (xn n) (hxn n) (yn n) (hyn n)
      (by simpa [Real.dist_eq] using hN n hn)⟩

/-- **Interior Local-Maximum Comparison Principle**: if `0 < lam`, `H` is a regular 1D Hamiltonian,
`u` is a viscosity subsolution and `v` is a viscosity supersolution on `Set.Ioo a b`, and `u - v`
attains its maximum on `Set.Ioo a b` at `x₀ ∈ Set.Ioo a b`, then `u x₀ - v x₀ ≤ 0`. -/
theorem interior_max_le_zero {lam a b x₀ : ℝ} {H : ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H) (ha : a < x₀) (hb : x₀ < b)
    (hu : IsViscositySubsolOn lam H (Set.Ioo a b) u)
    (hv : IsViscositySupersolOn lam H (Set.Ioo a b) v)
    (hmax : ∀ x ∈ Set.Ioo a b, u x - v x ≤ u x₀ - v x₀) : u x₀ - v x₀ ≤ 0 := by
  rcases hH with ⟨L, M, ω, hL, hM, hω_cont, _, hω0, hH_bound⟩
  set r := min (x₀ - a) (b - x₀) / 2 with hr_def
  have hr : 0 < r := by positivity
  let K := Set.Icc (x₀ - r) (x₀ + r)
  have hK_sub : K ⊆ Set.Ioo a b := fun x hx ↦
    ⟨by linarith [hx.1, hr_def, min_le_left (x₀ - a) (b - x₀)],
      by linarith [hx.2, hr_def, min_le_right (x₀ - a) (b - x₀)]⟩
  have hx₀K : x₀ ∈ K := ⟨by linarith, by linarith⟩
  have hKK_comp : IsCompact (K ×ˢ K) := isCompact_Icc.prod isCompact_Icc
  have hKK_ne : (K ×ˢ K).Nonempty := ⟨(x₀, x₀), hx₀K, hx₀K⟩
  have huv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 - v p.2) (K ×ˢ K) :=
    ((hu.continuousOn.mono hK_sub).comp continuous_fst.continuousOn
      (fun _ (hp : _ ∈ K ×ˢ K) ↦ hp.1)).sub
      ((hv.continuousOn.mono hK_sub).comp continuous_snd.continuousOn
        (fun _ (hp : _ ∈ K ×ˢ K) ↦ hp.2))
  rcases hKK_comp.exists_isMaxOn hKK_ne huv_cont with ⟨p_top, _, hp_top⟩
  set C_uv := u p_top.1 - v p_top.2; set M₀ := u x₀ - v x₀
  have hΦ_ex : ∀ n : ℕ, ∃ p ∈ K ×ˢ K, IsMaxOn (fun q : ℝ × ℝ ↦
      u q.1 - v q.2 - (((n : ℝ) + 1) / 2) * (q.1 - q.2) ^ 2 - (q.1 - x₀) ^ 2) (K ×ˢ K) p :=
    fun n ↦ hKK_comp.exists_isMaxOn hKK_ne <|
      (huv_cont.sub (continuous_const.mul ((continuous_fst.sub continuous_snd).pow 2)).continuousOn)
        |>.sub ((continuous_fst.sub continuous_const).pow 2).continuousOn
  choose p hp_mem hp_max using hΦ_ex
  let xn : ℕ → ℝ := fun n ↦ (p n).1; let yn : ℕ → ℝ := fun n ↦ (p n).2
  have hbase : ∀ n : ℕ, M₀ ≤ u (xn n) - v (yn n) - (((n : ℝ) + 1) / 2) * (xn n - yn n) ^ 2 -
      (xn n - x₀) ^ 2 := fun n ↦ by
    simpa [M₀, xn, yn] using hp_max n (show (x₀, x₀) ∈ K ×ˢ K from ⟨hx₀K, hx₀K⟩)
  have hsq_tend : Tendsto (fun n : ℕ ↦ (xn n - yn n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _)
      (g := fun n : ℕ ↦ 2 * (C_uv - M₀) / ((n : ℝ) + 1)) (fun n ↦ ?_) ?_
    · rw [le_div_iff₀ (by positivity)]
      have htop : u (xn n) - v (yn n) ≤ C_uv := hp_top (hp_mem n)
      linarith [hbase n, sq_nonneg (xn n - x₀)]
    · simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdiff_tend := abs_tendsto_zero_of_sq hsq_tend
  have hv_diff_tend := uniform_diff_tendsto_zero isCompact_Icc (hv.continuousOn.mono hK_sub)
    (fun n ↦ (hp_mem n).1) (fun n ↦ (hp_mem n).2) hdiff_tend
  have hpen_le : ∀ n : ℕ, (((n : ℝ) + 1) * (xn n - yn n) ^ 2) / 2 + (xn n - x₀) ^ 2 ≤
      |v (xn n) - v (yn n)| := fun n ↦ by
    have h1 := hmax (xn n) (hK_sub (hp_mem n).1)
    linarith [hbase n, le_abs_self (v (xn n) - v (yn n))]
  have hαsq_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (xn n - yn n) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) (g := fun n ↦ 2 * |v (xn n) - v (yn n)|)
      (fun n ↦ by linarith [hpen_le n, sq_nonneg (xn n - x₀)])
      (by simpa using hv_diff_tend.const_mul 2)
  have hx_tend_abs : Tendsto (fun n : ℕ ↦ |xn n - x₀|) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ (xn n - x₀) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun n ↦ by
          have h0 : 0 ≤ (((n : ℝ) + 1) * (xn n - yn n) ^ 2) / 2 := by positivity
          linarith [hpen_le n])
        hv_diff_tend
    exact abs_tendsto_zero_of_sq hsq
  have hx_tend := tendsto_of_abs_sub_tendsto_zero hx_tend_abs
  have hy_tend : Tendsto yn atTop (𝓝 x₀) := by
    have hsub := hx_tend.sub (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using hdiff_tend))
    rw [sub_zero] at hsub; exact hsub.congr fun _ ↦ by ring
  have hev_ineq : ∀ᶠ n in atTop, lam * (u (xn n) - v (yn n)) ≤
      L * (((n : ℝ) + 1) * (xn n - yn n) ^ 2) + 2 * M * |xn n - x₀| + ω |xn n - yn n| := by
    have hIoo : Set.Ioo (x₀ - r) (x₀ + r) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hx_tend.eventually hIoo, hy_tend.eventually hIoo] with n hxn hyn
    set α : ℝ := (n : ℝ) + 1
    let φ₁ : ℝ → ℝ := fun x ↦ v (yn n) + (α / 2) * (x - yn n) ^ 2 + (x - x₀) ^ 2
    let φ₂ : ℝ → ℝ := fun y ↦ u (xn n) - (α / 2) * (xn n - y) ^ 2 - (xn n - x₀) ^ 2
    have hφ₁ : ContDiff ℝ 1 φ₁ :=
      (contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))).add
        ((contDiff_id.sub contDiff_const).pow 2)
    have hφ₂ : ContDiff ℝ 1 φ₂ :=
      (contDiff_const.sub (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2))).sub
        contDiff_const
    have hmax₁ : IsLocalMaxOn (fun x ↦ u x - φ₁ x) (Set.Ioo a b) (xn n) := by
      filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds hxn.1 hxn.2)] with x hxK
      have h := hp_max n (show (x, yn n) ∈ K ×ˢ K from ⟨hxK, (hp_mem n).2⟩)
      change _ ≤ _ at h; dsimp only [φ₁, xn, yn, α] at h ⊢; linarith
    have hmin₂ : IsLocalMinOn (fun y ↦ v y - φ₂ y) (Set.Ioo a b) (yn n) := by
      filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds hyn.1 hyn.2)] with y hyK
      have h := hp_max n (show (xn n, y) ∈ K ×ˢ K from ⟨(hp_mem n).1, hyK⟩)
      change _ ≤ _ at h; dsimp only [φ₂, xn, yn, α] at h ⊢; linarith
    have hdφ₁ : deriv φ₁ (xn n) = α * (xn n - yn n) + 2 * (xn n - x₀) := by
      have hdφ₁_at : HasDerivAt φ₁
          ((0 + (α / 2) * ((2 : ℕ) * (xn n - yn n) ^ (2 - 1) * 1)) +
            (2 : ℕ) * (xn n - x₀) ^ (2 - 1) * 1) (xn n) :=
        ((hasDerivAt_const (xn n) _).add
          (((hasDerivAt_id (xn n)).sub_const (yn n)).pow 2 |>.const_mul (α / 2))).add
          (((hasDerivAt_id (xn n)).sub_const x₀).pow 2)
      rw [hdφ₁_at.deriv]; ring
    have hdφ₂ : deriv φ₂ (yn n) = α * (xn n - yn n) := by
      have hdφ₂_at : HasDerivAt φ₂
          (0 - (α / 2) * ((2 : ℕ) * (xn n - yn n) ^ (2 - 1) * (0 - 1))) (yn n) :=
        ((hasDerivAt_const (yn n) _).sub
          ((((hasDerivAt_const (yn n) (xn n)).sub (hasDerivAt_id (yn n))).pow 2).const_mul
            (α / 2))).sub_const ((xn n - x₀) ^ 2)
      rw [hdφ₂_at.deriv]; ring
    have hsub_in := hu.subsol_ineq (hK_sub (hp_mem n).1) hφ₁ hmax₁
    have hsup_in := hv.supersol_ineq (hK_sub (hp_mem n).2) hφ₂ hmin₂
    rw [hdφ₁] at hsub_in; rw [hdφ₂] at hsup_in
    have hH_est := hH_bound (yn n) (xn n) (α * (xn n - yn n))
      (α * (xn n - yn n) + 2 * (xn n - x₀))
    have hpq_abs : |α * (xn n - yn n) - (α * (xn n - yn n) + 2 * (xn n - x₀))| =
        2 * |xn n - x₀| := by
      rw [show α * (xn n - yn n) - (α * (xn n - yn n) + 2 * (xn n - x₀)) =
        -(2 * (xn n - x₀)) by ring, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hprod_eq : |xn n - yn n| * |α * (xn n - yn n)| = α * (xn n - yn n) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ α), ← sq_abs]; ring
    rw [abs_sub_comm (yn n) (xn n), hpq_abs, mul_assoc L, hprod_eq] at hH_est
    linarith [(le_abs_self _).trans hH_est]
  have hlhs_tend : Tendsto (fun n : ℕ ↦ lam * (u (xn n) - v (yn n))) atTop (𝓝 (lam * M₀)) :=
    tendsto_const_nhds.mul (((hu.continuousOn.continuousAt (Ioo_mem_nhds ha hb)).tendsto.comp
      hx_tend).sub ((hv.continuousOn.continuousAt (Ioo_mem_nhds ha hb)).tendsto.comp hy_tend))
  have hrhs_tend : Tendsto (fun n : ℕ ↦
      L * (((n : ℝ) + 1) * (xn n - yn n) ^ 2) + 2 * M * |xn n - x₀| + ω |xn n - yn n|)
      atTop (𝓝 0) := by
    have hω_n : Tendsto (fun n : ℕ ↦ ω |xn n - yn n|) atTop (𝓝 0) := by
      rw [← hω0]
      exact (hω_cont.continuousWithinAt (le_refl (0 : ℝ))).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hdiff_tend, Eventually.of_forall fun _ ↦ abs_nonneg _⟩)
    simpa using (((hαsq_tend.const_mul L).add (hx_tend_abs.const_mul (2 * M))).add hω_n)
  exact nonpos_of_mul_nonpos_right (le_of_tendsto_of_tendsto hlhs_tend hrhs_tend hev_ineq) hlam

end Papers.arxiv_1710_07160
