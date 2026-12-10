module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Wang, "On the non-Abelian Lie bracket
   and the generalized covariant Hamilton system", arXiv:1711.04629 (v4),
   https://arxiv.org/abs/1711.04629. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.PoissonManifold.Symplectic
public import Papers.arxiv_1711_04629.Defs
public import Papers.arxiv_1711_04629.NonAbelianGauge
public import Papers.arxiv_1711_04629.PoissonWBracket
public import Papers.arxiv_1711_04629.Preliminaries
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.Topology.FiberBundle.Separation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.VectorBundle.Submersion

/-!
# Non-Vacuity Witnesses and Coupled Source-Discrepancy Counterexamples

This module provides joint intended-domain non-vacuity witnesses on genuine Lie-algebraic,
Poisson, and differential carriers together with coupled formal Lean counterexamples for the two
source-statement discrepancies in Gen Wang's manuscript *"On the non-Abelian Lie bracket and the
generalized covariant Hamilton system"* (`.source/main.tex` in the `arXiv:1711.04629v4` source
package):

1. **Joint intended-domain non-vacuity witnesses**:
   - `heisenberg_isLieAlgebraDe1_and_structureConstants`: verifies `IsLieAlgebraDe1` and explicit
     structure constants `c_{01}^2 = 1`, `c_{10}^2 = -1` on `TauCeti.heisenberg ℝ`
     (**Definition 1** and **Theorem 1**, `main.tex:56-82`).
   - `upperUnitriangularGroup_nonAbelian_witness`: exhibits non-commuting matrices in
     `TauCeti.upperUnitriangularGroup (Fin 3) ℝ` (`main.tex:53`).
   - `genGeomLieAlgebra_witness`: witnesses `IsGenGeomLieAlgebraDe2` (**Definition 2**,
     `main.tex:86-116`) together with a nontrivial `geomBracket` on `Matrix (Fin 2) (Fin 2) ℝ`.
   - `darboux2D_poissonW_witness`: constructs nonconstant `s = q^2 + p` and
     `H = (1 / 2) • (q^2 + p^2)` on `EuclideanSpace ℝ (Fin 2)` with Darboux Poisson bracket giving
     a Jacobi GSPB, nonzero S-dynamics, and energy conservation (`main.tex:142-197`).
   - `so3_gpwb_isJacobiBracket`: verifies that the GSPB induced by
     `EuclideanSpace.so3LiePoissonBracket` on `ℝ³` is an algebraic Jacobi bracket for every `s`.
   - `ex3_log_potential_witness`: instantiates the worked 3D example (**Section 3.1**,
     `main.tex:277-318`) at `(1, 1, 1)` with `s = Real.log (x₀² + x₁² + x₂²)` and nonzero
     `w(1, 1, 1) = -8 / 3`.
2. **Coupled counterexamples to source discrepancies in `.source/main.tex`**:
   - `gpwb_jacobi_dim4_counterexample`: **Theorem 2** item 3 (`main.tex:158`) fails on 4D Darboux
     space, where the cyclic Jacobiator of `gpwb` equals `-1 ≠ 0`.
   - `covariantDivergence_dim_and_connection_counterexample`: **Theorem 3** (`main.tex:233-249`)
     discrepancy on coupled 2D Darboux (`m = 2`) and 3D `𝔰𝔬(3)*` (`m = 3`) Poisson manifolds
     with `dt = nghsTimeDeriv hB s H` and `w = wDynamics hB s H`.

Additionally, the final section retains standalone supplementary witnesses and examples for the
preserved API declarations (`canonicalCotangentSymplecticForm`, `nonSymplecticVectorField`,
`curvatureOp`, `qsuOp`, `anticommutatorForceOp`, `reciprocalTensor`).

## Formalization notes

Both `.source/main.tex` counterexamples instantiate genuine smooth Poisson manifolds with coupled
`dt = nghsTimeDeriv hB s H` and `w = wDynamics hB s H` (see `README.md`).
-/

public section

open Bundle Manifold TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_1711_04629

attribute [local instance] LieRing.ofAssociativeRing

/-! ### Private Helpers -/

section PrivateHelpers

private lemma ne_of_apply_ne {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f g : C^∞⟮I, M; ℝ⟯} (x : M) (hx : f x ≠ g x) : f ≠ g :=
  fun h ↦ hx (congrArg (· x) h)

private lemma contMDiffMap_ofNat_apply {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (n : ℕ) [n.AtLeastTwo] (x : M) :
    (OfNat.ofNat n : C^∞⟮I, M; ℝ⟯) x = OfNat.ofNat n := by
  have hcast : ∀ k : ℕ, (k : C^∞⟮I, M; ℝ⟯) x = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [ContMDiffMap.coe_add, ContMDiffMap.coe_one, ih]
  exact hcast n

private lemma lineDerivation_smoothCoord_self {m : ℕ}
    (b : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (i : Fin m) :
    TauCeti.lineDerivation ℝ (b i) (b.smoothCoord i) = 1 := by
  simp [b.lineDerivation_smoothCoord]

private lemma lineDerivation_smoothCoord_ne {m : ℕ}
    (b : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) {i j : Fin m} (hij : j ≠ i) :
    TauCeti.lineDerivation ℝ (b i) (b.smoothCoord j) = 0 := by
  simp [b.lineDerivation_smoothCoord, hij]

private lemma isPoissonBracket_sum_wedge {m : ℕ}
    (b : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (i₁ j₁ i₂ j₂ : Fin m) :
    (LinearMap.wedgeBiderivation (TauCeti.lineDerivation ℝ (b i₁))
        (TauCeti.lineDerivation ℝ (b j₁)) +
      LinearMap.wedgeBiderivation (TauCeti.lineDerivation ℝ (b i₂))
        (TauCeti.lineDerivation ℝ (b j₂))).IsPoissonBracket := by
  let d (k : Fin m) := TauCeti.lineDerivation ℝ (b k)
  let B₁ := LinearMap.wedgeBiderivation (d i₁) (d j₁)
  let B₂ := LinearMap.wedgeBiderivation (d i₂) (d j₂)
  have hB₁ : B₁.IsPoissonBracket :=
    LinearMap.isPoissonBracket_wedgeBiderivation (d i₁) (d j₁)
      (TauCeti.commute_lineDerivation (b i₁) (b j₁))
  have hB₂ : B₂.IsPoissonBracket :=
    LinearMap.isPoissonBracket_wedgeBiderivation (d i₂) (d j₂)
      (TauCeti.commute_lineDerivation (b i₂) (b j₂))
  have hcomm : ∀ k l : Fin m, ∀ u, d k (d l u) = d l (d k u) :=
    fun k l u ↦ LinearMap.congr_fun (TauCeti.commute_lineDerivation (b k) (b l)) u
  have hcross : ∀ u v w,
      B₁ u (B₂ v w) + B₁ v (B₂ w u) + B₁ w (B₂ u v) +
        (B₂ u (B₁ v w) + B₂ v (B₁ w u) + B₂ w (B₁ u v)) = 0 := fun u v w ↦ by
    simp only [B₁, B₂, LinearMap.wedgeBiderivation_apply, map_sub, Derivation.leibniz,
      smul_eq_mul, hcomm i₁ i₂, hcomm i₁ j₂, hcomm j₁ i₂, hcomm j₁ j₂]
    ring
  change (B₁ + B₂).IsPoissonBracket
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun u ↦ ?_, fun u v w ↦ ?_, fun u v w ↦ ?_⟩
  · simp only [LinearMap.add_apply, hB₁.apply_self, hB₂.apply_self, add_zero]
  · simp only [LinearMap.add_apply, map_add]
    have h1 := hB₁.jacobi u v w
    have h2 := hB₂.jacobi u v w
    have hc := hcross u v w
    linear_combination h1 + h2 + hc
  · simp only [LinearMap.add_apply, hB₁.leibniz_right, hB₂.leibniz_right]
    ring

private lemma so3LiePoissonBracket_zero_one :
    EuclideanSpace.so3LiePoissonBracket
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.smoothCoord 0)
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.smoothCoord 1) =
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.smoothCoord 2 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb := b.lineDerivation_smoothCoord
  rw [EuclideanSpace.so3LiePoissonBracket_def]
  dsimp only
  rw [show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = b from rfl,
    hb 0 0, hb 1 1, hb 0 1, hb 1 0, hb 2 0, hb 2 1]
  simp only [↓reduceIte, Fin.isValue, Fin.zero_ne_one, one_ne_zero,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
  ring

end PrivateHelpers

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The 3D Heisenberg Lie algebra `TauCeti.heisenberg ℝ` satisfies `IsLieAlgebraDe1` and has
structure constants `c_{01}^2 = 1` and `c_{10}^2 = -1` in `TauCeti.heisenbergBasis ℝ`
(**Definition 1** and **Theorem 1**, `main.tex:56-82`). -/
theorem heisenberg_isLieAlgebraDe1_and_structureConstants :
    IsLieAlgebraDe1 ℝ (TauCeti.heisenberg ℝ) ∧
      structureConstants (TauCeti.heisenbergBasis ℝ) 0 1 2 = 1 ∧
      structureConstants (TauCeti.heisenbergBasis ℝ) 1 0 2 = -1 := by
  refine ⟨isLieAlgebraDe1_of_lieAlgebra, ?_, ?_⟩
  · rw [structureConstants_apply, TauCeti.heisenbergBasis_zero, TauCeti.heisenbergBasis_one,
      TauCeti.lie_heisenbergX_heisenbergY, ← TauCeti.heisenbergBasis_two,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  · have h := structureConstants_antisymm (TauCeti.heisenbergBasis ℝ) 0 1 2
    rw [structureConstants_apply, TauCeti.heisenbergBasis_zero, TauCeti.heisenbergBasis_one,
      TauCeti.lie_heisenbergX_heisenbergY, ← TauCeti.heisenbergBasis_two,
      Module.Basis.repr_self, Finsupp.single_eq_same] at h
    linarith

/-- The 3×3 real upper-unitriangular group `TauCeti.upperUnitriangularGroup (Fin 3) ℝ` is
non-Abelian, witnessed by `I + E₀₁` and `I + E₁₂` (`main.tex:53`). -/
theorem upperUnitriangularGroup_nonAbelian_witness :
    ∃ a b : TauCeti.upperUnitriangularGroup (Fin 3) ℝ, a * b ≠ b * a := by
  let M₁ : Matrix (Fin 3) (Fin 3) ℝ := 1 + Matrix.single 0 1 1
  let M₂ : Matrix (Fin 3) (Fin 3) ℝ := 1 + Matrix.single 1 2 1
  have hU (r s : Fin 3) (hrs : r < s) : (1 + Matrix.single r s (1 : ℝ)).IsUpperUnitriangular :=
    (Matrix.isUpperUnitriangular_def _).mpr
      ⟨fun i j hij ↦ by
        have hne : i ≠ j := ne_of_gt hij
        simp only [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add, Matrix.single_apply]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          exact (lt_asymm hrs hij).elim
        · rfl,
       fun i ↦ by
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
        split_ifs with h
        · exact absurd (h.1.trans h.2.symm) (ne_of_lt hrs)
        · exact add_zero 1⟩
  have hM₁ : M₁.IsUpperUnitriangular := hU 0 1 (by decide)
  have hM₂ : M₂.IsUpperUnitriangular := hU 1 2 (by decide)
  refine ⟨⟨hM₁.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM₁⟩,
    ⟨hM₂.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM₂⟩, fun h ↦ ?_⟩
  have h02 := congrArg
    (fun g : TauCeti.upperUnitriangularGroup (Fin 3) ℝ ↦
      ((g : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 2) h
  simp only [Subgroup.coe_mul, Units.val_mul, hM₁.coe_toGL, hM₂.coe_toGL, Matrix.mul_apply,
    Fin.sum_univ_three, M₁, M₂] at h02
  norm_num at h02

/-- Non-vacuity witness for **Definition 2** (`main.tex:86-116`): `Matrix (Fin 2) (Fin 2) ℝ`
satisfies `IsGenGeomLieAlgebraDe2` with `genGeomLieBracket 0` and admits a nonzero antisymmetric
geometric bracket `geomBracket ξ x y ≠ 0`. -/
theorem genGeomLieAlgebra_witness :
    @IsGenGeomLieAlgebraDe2 ℝ (Matrix (Fin 2) (Fin 2) ℝ) _ _ _
        ⟨fun x y ↦ genGeomLieBracket 0 x y⟩ ∧
      ∃ ξ x y : Matrix (Fin 2) (Fin 2) ℝ,
        geomBracket ξ x y ≠ 0 ∧ geomBracket ξ x y = -geomBracket ξ y x := by
  refine ⟨associative_zero_isGenGeomLieAlgebraDe2,
    Matrix.single 0 1 1, Matrix.single 1 0 1, Matrix.single 0 0 1, ?_,
    geomBracket_skew _ _ _⟩
  intro h0
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
  simp only [geomBracket_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.single_apply, Fin.isValue, Matrix.zero_apply] at h00
  norm_num at h00

/-- Non-vacuity witness for a 2D generalized Poisson manifold on `EuclideanSpace ℝ (Fin 2)`
equipped with `EuclideanSpace.darbouxPoissonBracket`, with explicit nonconstant `s = q^2 + p` and
`H = (1 / 2) • (q^2 + p^2)` (`main.tex:142-197`). -/
theorem darboux2D_poissonW_witness :
    ∃ s H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯,
      s ∉ Set.range (algebraMap ℝ _) ∧
      H ∉ Set.range (algebraMap ℝ _) ∧
      (gpwb EuclideanSpace.isPoissonBracket_darbouxPoissonBracket s).IsJacobiBracket ∧
      wDynamics EuclideanSpace.isPoissonBracket_darbouxPoissonBracket s H ≠ 0 ∧
      covariantTimeDeriv EuclideanSpace.isPoissonBracket_darbouxPoissonBracket s H H = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let q := b.smoothCoord 0
  let p := b.smoothCoord 1
  let s : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ := q ^ 2 + p
  let H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
    (1 / 2 : ℝ) • (q ^ 2 + p ^ 2)
  let hB := EuclideanSpace.isPoissonBracket_darbouxPoissonBracket
  refine ⟨s, H, ?_, ?_, gpwb_isJacobiBracket_of_finrank_eq_two finrank_euclideanSpace_fin hB s, ?_,
    covariantTimeDeriv_self hB s H⟩
  · rintro ⟨r, hr⟩
    have h0 := congrArg (· (0 : EuclideanSpace ℝ (Fin 2))) hr
    have h1 := congrArg (· (b 1)) hr
    simp only [s, q, p, ContMDiffMap.coe_add, ContMDiffMap.coe_pow, Pi.add_apply, Pi.pow_apply,
      Module.Basis.smoothCoord_apply, map_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      ContMDiffMap.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h0 h1
    linarith
  · rintro ⟨r, hr⟩
    have h0 := congrArg (· (0 : EuclideanSpace ℝ (Fin 2))) hr
    have h1 := congrArg (· (b 0)) hr
    simp only [H, q, p, ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_pow,
      Pi.smul_apply, Pi.add_apply, Pi.pow_apply, smul_eq_mul, Module.Basis.smoothCoord_apply,
      map_zero, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, ContMDiffMap.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply] at h0 h1
    linarith
  · rw [wDynamics_eq_bracket_s]
    refine ne_of_apply_ne (b 0) ?_
    rw [EuclideanSpace.darbouxPoissonBracket_def s H]
    have hd0q : TauCeti.lineDerivation ℝ (b 0) (q ^ 2) = 2 * q := by
      rw [sq, Derivation.leibniz, b.lineDerivation_smoothCoord 0 0, smul_eq_mul]
      simp [q]
      ring
    have hd0p : TauCeti.lineDerivation ℝ (b 0) (p ^ 2) = 0 := by
      rw [sq, Derivation.leibniz, b.lineDerivation_smoothCoord 0 1, smul_eq_mul]
      simp [p]
    have hd1q : TauCeti.lineDerivation ℝ (b 1) (q ^ 2) = 0 := by
      rw [sq, Derivation.leibniz, b.lineDerivation_smoothCoord 1 0, smul_eq_mul]
      simp [q]
    have hd1p : TauCeti.lineDerivation ℝ (b 1) (p ^ 2) = 2 * p := by
      rw [sq, Derivation.leibniz, b.lineDerivation_smoothCoord 1 1, smul_eq_mul]
      simp [p]
      ring
    have hH0 : TauCeti.lineDerivation ℝ (b 0) H = q := by
      change TauCeti.lineDerivation ℝ (b 0) ((1 / 2 : ℝ) • (q ^ 2 + p ^ 2)) = q
      rw [Derivation.map_smul, map_add, hd0q, hd0p, add_zero]
      ext pt
      simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, Pi.smul_apply, Pi.mul_apply,
        smul_eq_mul]
      erw [contMDiffMap_ofNat_apply]
      ring
    have hH1 : TauCeti.lineDerivation ℝ (b 1) H = p := by
      change TauCeti.lineDerivation ℝ (b 1) ((1 / 2 : ℝ) • (q ^ 2 + p ^ 2)) = p
      rw [Derivation.map_smul, map_add, hd1q, hd1p, zero_add]
      ext pt
      simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, Pi.smul_apply, Pi.mul_apply,
        smul_eq_mul]
      erw [contMDiffMap_ofNat_apply]
      ring
    have hs0 : TauCeti.lineDerivation ℝ (b 0) s = 2 * q := by
      change TauCeti.lineDerivation ℝ (b 0) (q ^ 2 + p) = 2 * q
      rw [map_add, hd0q, b.lineDerivation_smoothCoord 0 1]
      simp
    have hs1 : TauCeti.lineDerivation ℝ (b 1) s = 1 := by
      change TauCeti.lineDerivation ℝ (b 1) (q ^ 2 + p) = 1
      rw [map_add, hd1q, b.lineDerivation_smoothCoord 1 1]
      simp
    change (TauCeti.lineDerivation ℝ (b 0) s * TauCeti.lineDerivation ℝ (b 1) H -
      TauCeti.lineDerivation ℝ (b 1) s * TauCeti.lineDerivation ℝ (b 0) H) (b 0) ≠ (0 : ℝ)
    rw [hs0, hH1, hs1, hH0]
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_one, Pi.sub_apply,
      Pi.mul_apply, Pi.one_apply, q, p, Module.Basis.smoothCoord_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    norm_num

/-- On `EuclideanSpace ℝ (Fin 3)` equipped with `EuclideanSpace.so3LiePoissonBracket`, the
generalized structural Poisson bracket is an algebraic Jacobi bracket for every `s`
(**Definition 3**, `main.tex:169-171`). -/
theorem so3_gpwb_isJacobiBracket
    (s : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) :
    (gpwb EuclideanSpace.isPoissonBracket_so3LiePoissonBracket s).IsJacobiBracket :=
  gpwb_isJacobiBracket_of_finrank_le_three (by simp)
    EuclideanSpace.isPoissonBracket_so3LiePoissonBracket s

/-- Non-vacuity witness for the worked 3D example (**Section 3.1**, `main.tex:277-318`) at
`x₀ = (1, 1, 1)` with smooth logarithmic potential `s = Real.log (x₀² + x₁² + x₂²)`, yielding
nonzero `w(1, 1, 1) = -8 / 3`, `c₀(1, 1, 1) = 2`, `c₁(1, 1, 1) = 2 / 3`, and
`c₂(1, 1, 1) = -8 / 3`. -/
theorem ex3_log_potential_witness :
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let d (i : Fin 3) := TauCeti.lineDerivation ℝ (b i)
    let x₀ : EuclideanSpace ℝ (Fin 3) := b 0 + b 1 + b 2
    ∃ s : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯,
      wDynamics isPoissonBracket_ex3PoissonBracket s ex3Hamiltonian x₀ = -(8 / 3) ∧
      wDynamics isPoissonBracket_ex3PoissonBracket s ex3Hamiltonian x₀ ≠ 0 ∧
      structuralCoeffC ex3StructMatrix d s 0 x₀ = 2 ∧
      structuralCoeffC ex3StructMatrix d s 1 x₀ = 2 / 3 ∧
      structuralCoeffC ex3StructMatrix d s 2 x₀ = -(8 / 3) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let x₀ : EuclideanSpace ℝ (Fin 3) := b 0 + b 1 + b 2
  have hx0 : x₀ 0 = 1 := by simp [x₀, b, EuclideanSpace.basisFun_apply]
  have hx1 : x₀ 1 = 1 := by simp [x₀, b, EuclideanSpace.basisFun_apply]
  have hx2 : x₀ 2 = 1 := by simp [x₀, b, EuclideanSpace.basisFun_apply]
  have hx_ne : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (· 0) h
    simp [hx0] at h0
  obtain ⟨s, hs⟩ := exists_smooth_ex3_log_potential hx_ne
  obtain ⟨_, hc0, hc1, hc2, hw⟩ := ex3_log_potential_eval hx_ne s hs
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw, hx0, hx1, hx2]
    norm_num
  · rw [hw, hx0, hx1, hx2]
    norm_num
  · rw [hc0, hx0, hx1, hx2]
    norm_num
  · rw [hc1, hx0, hx1, hx2]
    norm_num
  · rw [hc2, hx0, hx1, hx2]
    norm_num

end NonVacuityWitnesses

/-! ### Coupled Counterexamples to Source Discrepancies in `.source/main.tex` -/

section SourceDiscrepancyCounterexamples

/-- Counterexample on `EuclideanSpace ℝ (Fin 4)` equipped with the standard 4D Darboux Poisson
bracket showing that the generalized structural Poisson bracket fails the cyclic Jacobi identity
and is not a Jacobi bracket in dimension 4 (**Theorem 2** item 3, `main.tex:158`). -/
theorem gpwb_jacobi_dim4_counterexample :
    ∃ (B : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯)
      (hB : B.IsPoissonBracket)
      (s f g h : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯),
      gpwb hB s f (gpwb hB s g h) + gpwb hB s g (gpwb hB s h f) +
        gpwb hB s h (gpwb hB s f g) ≠ 0 ∧
      ¬ (gpwb hB s).IsJacobiBracket := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let d (i : Fin 4) := TauCeti.lineDerivation ℝ (b i)
  let B := LinearMap.wedgeBiderivation (d 1) (d 0) + LinearMap.wedgeBiderivation (d 3) (d 2)
  have hB : B.IsPoissonBracket := isPoissonBracket_sum_wedge b 1 0 3 2
  let s := b.smoothCoord 3
  let f := b.smoothCoord 0
  let g := b.smoothCoord 1
  let h := b.smoothCoord 2
  have hpl : B f g * B s h + B g h * B s f + B h f * B s g = -1 := by
    simp only [B, LinearMap.add_apply, LinearMap.wedgeBiderivation_apply, d, s, f, g, h,
      b.lineDerivation_smoothCoord]
    norm_num
  refine ⟨B, hB, s, f, g, h, ?_, fun hjac ↦ ?_⟩
  · rw [gpwb_jacobiator_eq, hpl]
    exact ne_of_apply_ne (0 : EuclideanSpace ℝ (Fin 4)) (by simp)
  · have h0 := (gpwb_isJacobiBracket_iff hB s).mp hjac f g h
    rw [hpl] at h0
    have h00 := congrArg (· (0 : EuclideanSpace ℝ (Fin 4))) h0
    simp at h00

/-- Coupled counterexamples for **Theorem 3** (`main.tex:233-249`) with
`dt = nghsTimeDeriv hB s H` and `w = wDynamics hB s H`:
1. On 2D Darboux `(ℝ², darbouxPoissonBracket)` (where `m = 2` and `A ⋅ v = w = 1` holds),
   `∑ k, D_k (D_t x_k) = ∇ ⋅ v + (x ⋅ D + 3) w ≠ ∇ ⋅ v + (x ⋅ D + 2) w`.
2. On 3D Lie–Poisson `(ℝ³, so3LiePoissonBracket)`, `∑ k, D_k (D_t x_k)` differs from both
   `∇ ⋅ v + (x ⋅ D + 2) w` and `∇ ⋅ v + A ⋅ v + (x ⋅ D + 2) w` because the dimension trace is
   `3 * w` rather than `2 * w` (with `A ⋅ v = w = x₂ ≠ 0`). -/
theorem covariantDivergence_dim_and_connection_counterexample :
    (let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let X2 := fun i : Fin 2 ↦ TauCeti.lineDerivation ℝ (b2 i)
    let hB2 := EuclideanSpace.isPoissonBracket_darbouxPoissonBracket
    ∃ s2 H2 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯,
      let dt2 := nghsTimeDeriv hB2 s2 H2
      let w2 := wDynamics hB2 s2 H2
      (∑ k : Fin 2, structuralDeriv X2 s2 k * dt2 (b2.smoothCoord k)) = w2 ∧
      ∑ k : Fin 2, covariantDerivOp X2 s2 k (covariantTimeOp dt2 w2 (b2.smoothCoord k)) ≠
        (∑ k : Fin 2, X2 k (dt2 (b2.smoothCoord k))) +
          (∑ k : Fin 2, b2.smoothCoord k * covariantDerivOp X2 s2 k w2) + 2 * w2) ∧
    (let b3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let X3 := fun i : Fin 3 ↦ TauCeti.lineDerivation ℝ (b3 i)
    let hB3 := EuclideanSpace.isPoissonBracket_so3LiePoissonBracket
    ∃ s3 H3 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯,
      let dt3 := nghsTimeDeriv hB3 s3 H3
      let w3 := wDynamics hB3 s3 H3
      (∑ k : Fin 3, structuralDeriv X3 s3 k * dt3 (b3.smoothCoord k)) = w3 ∧
      ∑ k : Fin 3, covariantDerivOp X3 s3 k (covariantTimeOp dt3 w3 (b3.smoothCoord k)) ≠
        (∑ k : Fin 3, X3 k (dt3 (b3.smoothCoord k))) +
          (∑ k : Fin 3, b3.smoothCoord k * covariantDerivOp X3 s3 k w3) + 2 * w3 ∧
      ∑ k : Fin 3, covariantDerivOp X3 s3 k (covariantTimeOp dt3 w3 (b3.smoothCoord k)) ≠
        (∑ k : Fin 3, X3 k (dt3 (b3.smoothCoord k))) +
          (∑ k : Fin 3, structuralDeriv X3 s3 k * dt3 (b3.smoothCoord k)) +
          (∑ k : Fin 3, b3.smoothCoord k * covariantDerivOp X3 s3 k w3) + 2 * w3) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let X2 := fun i : Fin 2 ↦ TauCeti.lineDerivation ℝ (b2 i)
    let hB2 := EuclideanSpace.isPoissonBracket_darbouxPoissonBracket
    let s2 := b2.smoothCoord 0
    let H2 := b2.smoothCoord 1
    let dt2 := nghsTimeDeriv hB2 s2 H2
    let w2 := wDynamics hB2 s2 H2
    have hx2 : ∀ l k : Fin 2, X2 l (b2.smoothCoord k) = if l = k then 1 else 0 :=
      fun l k ↦ by simpa only [eq_comm] using b2.lineDerivation_smoothCoord l k
    have hB01 : EuclideanSpace.darbouxPoissonBracket s2 H2 = 1 := by
      rw [EuclideanSpace.darbouxPoissonBracket_def s2 H2]
      change TauCeti.lineDerivation ℝ (b2 0) (b2.smoothCoord 0) *
          TauCeti.lineDerivation ℝ (b2 1) (b2.smoothCoord 1) -
        TauCeti.lineDerivation ℝ (b2 1) (b2.smoothCoord 0) *
          TauCeti.lineDerivation ℝ (b2 0) (b2.smoothCoord 1) = 1
      rw [lineDerivation_smoothCoord_self, lineDerivation_smoothCoord_self,
        lineDerivation_smoothCoord_ne b2 (by decide), lineDerivation_smoothCoord_ne b2 (by decide)]
      ring
    have hw2 : w2 = 1 := by
      dsimp only [w2]
      rw [wDynamics_eq_bracket_s]
      exact hB01
    have hdt20 : dt2 s2 = 1 := by
      rw [nghsTimeDeriv_apply, hB01, hB2.apply_self, mul_zero, sub_zero]
    have hpair2 : (∑ k : Fin 2, structuralDeriv X2 s2 k * dt2 (b2.smoothCoord k)) = w2 := by
      rw [Fin.sum_univ_two, structuralDeriv_apply, structuralDeriv_apply]
      change X2 0 s2 * dt2 s2 + X2 1 s2 * dt2 H2 = w2
      rw [hx2 0 0, hx2 1 0, hdt20, hw2]
      simp
    refine ⟨s2, H2, hpair2, fun heq ↦ ?_⟩
    have hsum2 := sum_covariantDerivOp_covariantTimeOp_coord_two X2 s2 dt2 w2 b2.smoothCoord hx2
    rw [hpair2] at hsum2
    have hw0 : w2 = 0 := by
      linear_combination hsum2.symm.trans heq
    rw [hw2] at hw0
    have h0 := congrArg (· (0 : EuclideanSpace ℝ (Fin 2))) hw0
    simp at h0
  · let b3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let X3 := fun i : Fin 3 ↦ TauCeti.lineDerivation ℝ (b3 i)
    let hB3 := EuclideanSpace.isPoissonBracket_so3LiePoissonBracket
    let s3 := b3.smoothCoord 0
    let H3 := b3.smoothCoord 1
    let dt3 := nghsTimeDeriv hB3 s3 H3
    let w3 := wDynamics hB3 s3 H3
    have hx3 : ∀ l k : Fin 3, X3 l (b3.smoothCoord k) = if l = k then 1 else 0 :=
      fun l k ↦ by simpa only [eq_comm] using b3.lineDerivation_smoothCoord l k
    have hw3 : w3 = b3.smoothCoord 2 := by
      dsimp only [w3]
      rw [wDynamics_eq_bracket_s]
      exact so3LiePoissonBracket_zero_one
    have hdt30 : dt3 s3 = b3.smoothCoord 2 := by
      rw [nghsTimeDeriv_apply, so3LiePoissonBracket_zero_one, hB3.apply_self, mul_zero, sub_zero]
    have hpair3 : (∑ k : Fin 3, structuralDeriv X3 s3 k * dt3 (b3.smoothCoord k)) = w3 := by
      rw [Fin.sum_univ_three, structuralDeriv_apply, structuralDeriv_apply, structuralDeriv_apply]
      change X3 0 s3 * dt3 s3 + X3 1 s3 * dt3 H3 + X3 2 s3 * dt3 (b3.smoothCoord 2) = w3
      rw [hx3 0 0, hx3 1 0, hx3 2 0, hdt30, hw3]
      simp [Fin.isValue]
    have hsum3 := sum_covariantDerivOp_covariantTimeOp_coord 3 X3 s3 dt3 w3 b3.smoothCoord hx3
    rw [Algebra.smul_def, map_natCast, Nat.cast_ofNat] at hsum3
    have hb32 : b3.smoothCoord 2 (b3 2) = 1 := by
      rw [b3.smoothCoord_apply, b3.coord_apply, b3.repr_self]
      simp
    refine ⟨s3, H3, hpair3, fun heq1 ↦ ?_, fun heq2 ↦ ?_⟩
    · rw [hpair3] at hsum3
      have hdiff1 : 2 * w3 = 0 := by
        linear_combination hsum3.symm.trans heq1
      rw [hw3] at hdiff1
      have hpt := congrArg (· (b3 2)) hdiff1
      simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_zero, Pi.mul_apply, Pi.zero_apply,
        hb32] at hpt
      erw [contMDiffMap_ofNat_apply] at hpt
      norm_num at hpt
    · have hdiff2 : w3 = 0 := by
        linear_combination hsum3.symm.trans heq2
      rw [hw3] at hdiff2
      have hpt := congrArg (· (b3 2)) hdiff2
      simp only [ContMDiffMap.coe_zero, Pi.zero_apply, hb32] at hpt
      norm_num at hpt

end SourceDiscrepancyCounterexamples

/-! ### Supplementary Preserved Witnesses and Counterexamples -/

section PreservedWitnessesAndCounterexamples

private lemma linearMap_ne_zero_of_apply_ne {R M₁ M₂ : Type*} [Semiring R] [AddCommMonoid M₁]
    [AddCommMonoid M₂] [Module R M₁] [Module R M₂] {T : M₁ →ₗ[R] M₂} (x : M₁)
    (hx : T x ≠ 0) : T ≠ 0 :=
  fun h ↦ hx (by rw [h, LinearMap.zero_apply])

private lemma derivation_ne_zero_of_apply_ne {R A : Type*} [CommSemiring R] [CommRing A]
    [Algebra R A] {D : Derivation R A A} (a : A) (ha : D a ≠ 0) : D ≠ 0 :=
  fun h ↦ ha (by rw [h, zero_apply])

private noncomputable def heis3Frame :
    Fin 3 →
      Derivation ℝ
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  ![TauCeti.lineDerivation ℝ (b 0),
    TauCeti.lineDerivation ℝ (b 1) + b.smoothCoord 0 • TauCeti.lineDerivation ℝ (b 2),
    TauCeti.lineDerivation ℝ (b 2)]

private noncomputable def heis3StructConst :
    Fin 3 → Fin 3 → Fin 3 →
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  fun i j k ↦
    if i = 0 ∧ j = 1 ∧ k = 2 then 1 else if i = 1 ∧ j = 0 ∧ k = 2 then -1 else 0

private lemma heis3Frame_lie_zero_one :
    ⁅heis3Frame 0, heis3Frame 1⁆ = heis3Frame 2 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  refine Derivation.ext fun f ↦ ?_
  rw [Derivation.commutator_apply]
  change TauCeti.lineDerivation ℝ (b 0)
      (TauCeti.lineDerivation ℝ (b 1) f + b.smoothCoord 0 * TauCeti.lineDerivation ℝ (b 2) f) -
      (TauCeti.lineDerivation ℝ (b 1) (TauCeti.lineDerivation ℝ (b 0) f) +
        b.smoothCoord 0 * TauCeti.lineDerivation ℝ (b 2) (TauCeti.lineDerivation ℝ (b 0) f)) =
    TauCeti.lineDerivation ℝ (b 2) f
  have h01 : TauCeti.lineDerivation ℝ (b 0) (TauCeti.lineDerivation ℝ (b 1) f) =
      TauCeti.lineDerivation ℝ (b 1) (TauCeti.lineDerivation ℝ (b 0) f) :=
    LinearMap.congr_fun (TauCeti.commute_lineDerivation (𝕜 := ℝ) (b 0) (b 1)).eq f
  have h02 : TauCeti.lineDerivation ℝ (b 0) (TauCeti.lineDerivation ℝ (b 2) f) =
      TauCeti.lineDerivation ℝ (b 2) (TauCeti.lineDerivation ℝ (b 0) f) :=
    LinearMap.congr_fun (TauCeti.commute_lineDerivation (𝕜 := ℝ) (b 0) (b 2)).eq f
  rw [map_add, Derivation.leibniz, lineDerivation_smoothCoord_self, h01, h02, smul_eq_mul,
    smul_eq_mul]
  ring

private lemma heis3Frame_lie_zero_two :
    ⁅heis3Frame 0, heis3Frame 2⁆ = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  refine Derivation.ext fun f ↦ ?_
  rw [Derivation.commutator_apply, zero_apply]
  exact sub_eq_zero.mpr
    (LinearMap.congr_fun (TauCeti.commute_lineDerivation (𝕜 := ℝ) (b 0) (b 2)).eq f)

private lemma heis3Frame_lie_one_two :
    ⁅heis3Frame 1, heis3Frame 2⁆ = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  refine Derivation.ext fun f ↦ ?_
  rw [Derivation.commutator_apply, zero_apply]
  change (TauCeti.lineDerivation ℝ (b 1) (TauCeti.lineDerivation ℝ (b 2) f) +
      b.smoothCoord 0 * TauCeti.lineDerivation ℝ (b 2) (TauCeti.lineDerivation ℝ (b 2) f)) -
      TauCeti.lineDerivation ℝ (b 2)
        (TauCeti.lineDerivation ℝ (b 1) f + b.smoothCoord 0 * TauCeti.lineDerivation ℝ (b 2) f) = 0
  have h12 : TauCeti.lineDerivation ℝ (b 1) (TauCeti.lineDerivation ℝ (b 2) f) =
      TauCeti.lineDerivation ℝ (b 2) (TauCeti.lineDerivation ℝ (b 1) f) :=
    LinearMap.congr_fun (TauCeti.commute_lineDerivation (𝕜 := ℝ) (b 1) (b 2)).eq f
  rw [map_add, Derivation.leibniz, lineDerivation_smoothCoord_ne b (by decide), h12, smul_eq_mul,
    smul_eq_mul]
  ring

private lemma heis3Frame_lie_eq_sum :
    ∀ i j : Fin 3,
      ⁅heis3Frame i, heis3Frame j⁆ = ∑ k : Fin 3, heis3StructConst i j k • heis3Frame k := by
  intro i j
  have h10 : ⁅heis3Frame 1, heis3Frame 0⁆ = -heis3Frame 2 := by
    rw [← lie_skew, heis3Frame_lie_zero_one]
  have h20 : ⁅heis3Frame 2, heis3Frame 0⁆ = 0 := by
    rw [← lie_skew, heis3Frame_lie_zero_two, neg_zero]
  have h21 : ⁅heis3Frame 2, heis3Frame 1⁆ = 0 := by
    rw [← lie_skew, heis3Frame_lie_one_two, neg_zero]
  fin_cases i
  · fin_cases j
    · simp [heis3StructConst]
    · simp [heis3StructConst, heis3Frame_lie_zero_one]
    · simp [heis3StructConst, heis3Frame_lie_zero_two]
  · fin_cases j
    · simp [heis3StructConst, h10]
    · simp [heis3StructConst]
    · simp [heis3StructConst, heis3Frame_lie_one_two]
  · fin_cases j
    · simp [heis3StructConst, h20]
    · simp [heis3StructConst, h21]
    · simp [heis3StructConst]

private lemma heis3Frame_so3_curv_and_sum :
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let hB := EuclideanSpace.isPoissonBracket_so3LiePoissonBracket
    let χ := b.smoothCoord 0
    let H := b.smoothCoord 1
    let dt := nghsTimeDeriv hB χ H
    let w := wDynamics hB χ H
    curvatureOp heis3Frame χ 0 1 (covariantTimeOp dt w χ) = 1 + χ ∧
      (∑ i : Fin 3, curvatureOp heis3Frame χ i 1 (covariantTimeOp dt w (b.smoothCoord i))) =
        1 + χ := by
  dsimp only
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let hB := EuclideanSpace.isPoissonBracket_so3LiePoissonBracket
  let χ := b.smoothCoord 0
  let H := b.smoothCoord 1
  let dt := nghsTimeDeriv hB χ H
  let w := wDynamics hB χ H
  have hw : w = b.smoothCoord 2 := by
    dsimp only [w]
    rw [wDynamics_eq_bracket_chi]
    exact so3LiePoissonBracket_zero_one
  have hdt0 : dt χ = b.smoothCoord 2 := by
    rw [nghsTimeDeriv_apply, so3LiePoissonBracket_zero_one, hB.apply_self, mul_zero, sub_zero]
  have hcovt0 : covariantTimeOp dt w χ = (1 + χ) * b.smoothCoord 2 := by
    rw [covariantTimeOp_apply, hdt0, hw]
    ring
  have h01 : curvatureOp heis3Frame χ 0 1 (covariantTimeOp dt w χ) = 1 + χ := by
    rw [curvatureOp_eq_sum heis3Frame χ heis3StructConst heis3Frame_lie_eq_sum 0 1,
      LinearMap.sum_apply, Fin.sum_univ_three]
    simp only [heis3StructConst, Fin.isValue, Fin.reduceEq, and_false, ↓reduceIte, zero_smul,
      LinearMap.zero_apply, zero_add, and_self, one_smul, covariantDerivOp_apply, hcovt0]
    change TauCeti.lineDerivation ℝ (b 2) ((1 + χ) * b.smoothCoord 2) +
        TauCeti.lineDerivation ℝ (b 2) (b.smoothCoord 0) * ((1 + χ) * b.smoothCoord 2) = 1 + χ
    have hd20 : TauCeti.lineDerivation ℝ (b 2) (1 + χ) = 0 := by
      rw [map_add, Derivation.map_one_eq_zero]
      change 0 + TauCeti.lineDerivation ℝ (b 2) (b.smoothCoord 0) = 0
      rw [lineDerivation_smoothCoord_ne b (by decide), add_zero]
    rw [Derivation.leibniz, hd20, lineDerivation_smoothCoord_self b 2,
      lineDerivation_smoothCoord_ne b (by decide), smul_eq_mul, smul_eq_mul]
    ring
  have h11 : curvatureOp heis3Frame χ 1 1 (covariantTimeOp dt w H) = 0 := by
    rw [curvatureOp_apply, sub_self]
  have h21 : curvatureOp heis3Frame χ 2 1 (covariantTimeOp dt w (b.smoothCoord 2)) = 0 := by
    rw [curvatureOp_eq_sum heis3Frame χ heis3StructConst heis3Frame_lie_eq_sum 2 1,
      LinearMap.sum_apply, Fin.sum_univ_three]
    simp [heis3StructConst]
  refine ⟨h01, ?_⟩
  rw [Fin.sum_univ_three]
  change curvatureOp heis3Frame χ 0 1 (covariantTimeOp dt w χ) +
      curvatureOp heis3Frame χ 1 1 (covariantTimeOp dt w H) +
      curvatureOp heis3Frame χ 2 1 (covariantTimeOp dt w (b.smoothCoord 2)) = 1 + χ
  rw [h01, h11, h21, add_zero, add_zero]

private lemma lineDerivation_zero_expCoord {m : ℕ} [NeZero m]
    (b : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) :
    let expX : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m); ℝ⟯ :=
      ⟨fun p ↦ Real.exp (b.smoothCoord 0 p),
        Real.contDiff_exp.contMDiff.comp (b.smoothCoord 0).contMDiff⟩
    TauCeti.lineDerivation ℝ (b 0) expX = expX := by
  intro expX
  ext p
  rw [TauCeti.lineDerivation_apply_apply]
  have hd : HasFDerivAt (⇑expX)
      (Real.exp (b.coord 0 p) • LinearMap.toContinuousLinearMap (b.coord 0)) p := by
    have h1 : (⇑expX : EuclideanSpace ℝ (Fin m) → ℝ) = Real.exp ∘ (b.coord 0) := by
      ext q
      change Real.exp (b.smoothCoord 0 q) = Real.exp (b.coord 0 q)
      rw [Module.Basis.smoothCoord_apply]
    rw [h1]
    exact (Real.hasDerivAt_exp (b.coord 0 p)).comp_hasFDerivAt p
      (LinearMap.toContinuousLinearMap (b.coord 0)).hasFDerivAt
  rw [hd.fderiv]
  simp only [smul_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]
  change Real.exp (b.coord 0 p) = Real.exp (b.smoothCoord 0 p)
  rw [Module.Basis.smoothCoord_apply]

/-- Supplementary witness for a non-Abelian 3D Heisenberg frame of smooth derivations on
`EuclideanSpace ℝ (Fin 3)` with nontrivial curvature, Qsu operator, and covariant force curl. -/
theorem heisenbergFrame_gauge_witness :
    (let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let X : Fin 3 → Derivation ℝ
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
      ![TauCeti.lineDerivation ℝ (b 0),
        TauCeti.lineDerivation ℝ (b 1) + b.smoothCoord 0 • TauCeti.lineDerivation ℝ (b 2),
        TauCeti.lineDerivation ℝ (b 2)]
    let c : Fin 3 → Fin 3 → Fin 3 →
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
      fun i j k ↦ if i = 0 ∧ j = 1 ∧ k = 2 then 1 else
        if i = 1 ∧ j = 0 ∧ k = 2 then -1 else 0
    let χ := b.smoothCoord 2
    let v : Fin 3 → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
      ![0, 1, 0]
    let H := b.smoothCoord 1
    (∀ i j : Fin 3, ⁅X i, X j⁆ = ∑ k : Fin 3, c i j k • X k) ∧
      curvatureOp X χ 0 1 ≠ 0 ∧
      qsuOp X χ v 0 ≠ 0 ∧
      reciprocalCurlForce X χ H 0 1 ≠ 0 ∧
      (curvatureOp X χ 0 1 H, qsuOp X χ v 0 H) =
        (reciprocalCurlForce X χ H 0 1, qsuForceScalar X χ v H 0)) := by
  dsimp only
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let χ := b.smoothCoord 2
  let v : Fin 3 → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ := ![0, 1, 0]
  let H := b.smoothCoord 1
  change (∀ i j : Fin 3,
      ⁅heis3Frame i, heis3Frame j⁆ = ∑ k : Fin 3, heis3StructConst i j k • heis3Frame k) ∧
    curvatureOp heis3Frame χ 0 1 ≠ 0 ∧
    qsuOp heis3Frame χ v 0 ≠ 0 ∧
    reciprocalCurlForce heis3Frame χ H 0 1 ≠ 0 ∧
    (curvatureOp heis3Frame χ 0 1 H, qsuOp heis3Frame χ v 0 H) =
      (reciprocalCurlForce heis3Frame χ H 0 1, qsuForceScalar heis3Frame χ v H 0)
  have hX : ∀ i j : Fin 3,
      ⁅heis3Frame i, heis3Frame j⁆ = ∑ k : Fin 3, heis3StructConst i j k • heis3Frame k :=
    heis3Frame_lie_eq_sum
  have hcurv : curvatureOp heis3Frame χ 0 1 H = H := by
    rw [curvatureOp_eq_sum heis3Frame χ heis3StructConst hX 0 1, LinearMap.sum_apply,
      Fin.sum_univ_three]
    simp only [heis3StructConst, Fin.isValue, Fin.reduceEq, and_false, ↓reduceIte, zero_smul,
      LinearMap.zero_apply, zero_add, and_self, one_smul, covariantDerivOp_apply]
    change TauCeti.lineDerivation ℝ (b 2) (b.smoothCoord 1) +
      TauCeti.lineDerivation ℝ (b 2) (b.smoothCoord 2) * H = H
    rw [b.lineDerivation_smoothCoord 2 1, b.lineDerivation_smoothCoord 2 2]
    simp [H]
  have hqsu : qsuOp heis3Frame χ v 0 H = H := by
    rw [qsuOp_eq_sum heis3Frame χ heis3StructConst v hX 0, LinearMap.sum_apply, Fin.sum_univ_three]
    have hc0 : qsuCoeff v heis3StructConst 0 0 = 0 := by
      simp [qsuCoeff_apply, heis3StructConst]
    have hc1 : qsuCoeff v heis3StructConst 0 1 = 0 := by
      simp [qsuCoeff_apply, heis3StructConst]
    have hc2 : qsuCoeff v heis3StructConst 0 2 = 1 := by
      simp [qsuCoeff_apply, heis3StructConst, v]
    rw [hc0, hc1, hc2]
    simp only [zero_smul, LinearMap.zero_apply, zero_add, one_smul, covariantDerivOp_apply]
    change TauCeti.lineDerivation ℝ (b 2) (b.smoothCoord 1) +
      TauCeti.lineDerivation ℝ (b 2) (b.smoothCoord 2) * H = H
    rw [b.lineDerivation_smoothCoord 2 1, b.lineDerivation_smoothCoord 2 2]
    simp [H]
  have hH1 : H (b 1) ≠ 0 := by
    simp only [H, Module.Basis.smoothCoord_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
    change (1 : ℝ) ≠ 0
    norm_num
  refine ⟨hX,
    linearMap_ne_zero_of_apply_ne H (ne_of_apply_ne (b 1) (by
      rw [hcurv]
      exact hH1)),
    linearMap_ne_zero_of_apply_ne H (ne_of_apply_ne (b 1) (by
      rw [hqsu]
      exact hH1)),
    ne_of_apply_ne (b 1) (by
      rw [reciprocalCurlForce_eq_curvatureOp, hcurv]
      exact hH1),
    (reciprocalForce_theorem heis3Frame χ heis3StructConst v H hX 0 1).1⟩

/-- Coupled witness on `EuclideanSpace ℝ (Fin 3)` with `EuclideanSpace.so3LiePoissonBracket`
and the non-Abelian 3D Heisenberg derivation frame, where both `[D_0, D_1](D_t x_0)` and
`∑ i, [D_i, D_1](D_t x_i)` are nonzero. -/
theorem heisenbergFrame_covariantTimeOp_witness :
    (let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let hB := EuclideanSpace.isPoissonBracket_so3LiePoissonBracket
    let X : Fin 3 → Derivation ℝ
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
      ![TauCeti.lineDerivation ℝ (b 0),
        TauCeti.lineDerivation ℝ (b 1) + b.smoothCoord 0 • TauCeti.lineDerivation ℝ (b 2),
        TauCeti.lineDerivation ℝ (b 2)]
    let χ := b.smoothCoord 0
    let H := b.smoothCoord 1
    let dt := nghsTimeDeriv hB χ H
    let w := wDynamics hB χ H
    curvatureOp X χ 0 1 (covariantTimeOp dt w (b.smoothCoord 0)) ≠ 0 ∧
      (∑ i : Fin 3, curvatureOp X χ i 1 (covariantTimeOp dt w (b.smoothCoord i))) ≠ 0) := by
  dsimp only
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let χ := b.smoothCoord 0
  obtain ⟨h01, hsum⟩ := heis3Frame_so3_curv_and_sum
  have hne : 1 + χ ≠ 0 := by
    refine ne_of_apply_ne (0 : EuclideanSpace ℝ (Fin 3)) ?_
    simp only [χ, ContMDiffMap.coe_add, ContMDiffMap.coe_one, ContMDiffMap.coe_zero,
      Pi.add_apply, Pi.one_apply, Pi.zero_apply, Module.Basis.smoothCoord_apply, map_zero]
    norm_num
  refine ⟨?_, ?_⟩
  · exact h01.symm ▸ hne
  · exact hsum.symm ▸ hne

/-- Supplementary example on `T*ℝ` showing that `i_{X_f^M} Ω = -(df + f dχ)` is a nonzero
1-form even when `f = 1` and `χ(q, p) = q` make `-df ∧ dχ` vanish identically. -/
theorem interior_vs_wedge_counterexample :
    (canonicalCotangentSymplecticForm 𝓘(ℝ, ℝ) ℝ).interior
        (nonSymplecticVectorField
          (TauCeti.SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket
            (canonicalCotangentSymplecticForm 𝓘(ℝ, ℝ) ℝ)
            (isSymplectic_canonicalCotangentSymplecticForm 𝓘(ℝ, ℝ) ℝ).isClosed
            (isSymplectic_canonicalCotangentSymplecticForm 𝓘(ℝ, ℝ) ℝ).isNondegenerate)
          (⟨fun z ↦ z.1, fun x ↦ Bundle.contMDiff_proj _ x⟩ :
            C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ), TauCeti.CotangentBundle 𝓘(ℝ, ℝ) ℝ; ℝ⟯)
          1) ≠ 0 ∧
      -TauCeti.SmoothForm.wedge
        (mextDerivₗ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 0 (TauCeti.SmoothForm.ofFunction 1))
        (mextDerivₗ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 0
          (TauCeti.SmoothForm.ofFunction
            (⟨fun z ↦ z.1, fun x ↦ Bundle.contMDiff_proj _ x⟩ :
              C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ), TauCeti.CotangentBundle 𝓘(ℝ, ℝ) ℝ; ℝ⟯))) = 0 := by
  let I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)
  let M := TauCeti.CotangentBundle 𝓘(ℝ, ℝ) ℝ
  let σ := canonicalCotangentSymplecticForm 𝓘(ℝ, ℝ) ℝ
  let hσ := isSymplectic_canonicalCotangentSymplecticForm 𝓘(ℝ, ℝ) ℝ
  let χ : C^∞⟮I, M; ℝ⟯ := ⟨fun z ↦ z.1, fun x ↦ Bundle.contMDiff_proj _ x⟩
  have hd1 : mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯)) = 0 :=
    (TauCeti.SmoothForm.extDerivDerivation_apply (1 : C^∞⟮I, M; ℝ⟯)).symm.trans
      TauCeti.SmoothForm.extDerivDerivation.map_one_eq_zero
  refine ⟨?_, ?_⟩
  · have hinter : σ.interior (nonSymplecticVectorField
        (TauCeti.SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket
          σ hσ.isClosed hσ.isNondegenerate) χ 1) =
        -mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction χ) := by
      rw [interior_nonSymplecticVectorField_symplectic σ hσ χ 1]
      exact congrArg Neg.neg
        ((congrArg (· + (1 : C^∞⟮I, M; ℝ⟯) •
            mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction χ)) hd1).trans
          ((zero_add ((1 : C^∞⟮I, M; ℝ⟯) •
              mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction χ))).trans
            (one_smul C^∞⟮I, M; ℝ⟯ (mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction χ)))))
    rw [hinter]
    intro h0
    let z₀ : M := Bundle.TotalSpace.mk' (ℝ →L[ℝ] ℝ) (0 : ℝ) 0
    have hsurj : ∀ (n : WithTop ℕ∞) [IsManifold 𝓘(ℝ, ℝ) n ℝ] [IsManifold I n M],
        Function.Surjective (mfderiv I 𝓘(ℝ, ℝ) (⇑χ) z₀) :=
      fun n _ _ ↦ Bundle.mfderiv_proj_surjective z₀
    obtain ⟨u, hu⟩ := hsurj (1 : ℕ∞) (1 : ℝ)
    have hz := congrArg (fun α : SmoothForm I M ℝ (0 + 1) ↦ α.1 z₀ ![u]) h0
    rw [TauCeti.SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.coe_ofFunction,
      TauCeti.mextDeriv_ofFunction_apply, Submodule.coe_zero, Pi.zero_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hz
    have hz' : -(@id ℝ (mfderiv I 𝓘(ℝ, ℝ) (⇑χ) z₀ u)) = 0 := hz
    have hu' : @id ℝ (mfderiv I 𝓘(ℝ, ℝ) (⇑χ) z₀ u) = 1 := hu
    rw [hu'] at hz'
    exact one_ne_zero (neg_eq_zero.mp hz')
  · have hwedge : TauCeti.SmoothForm.wedge
        (mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯)))
        (mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction χ)) = 0 :=
      (congrArg (· (mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction χ)))
        ((congrArg (TauCeti.SmoothForm.wedge (k := 0 + 1) (l := 0 + 1)) hd1).trans
          (TauCeti.SmoothForm.wedge (k := 0 + 1) (l := 0 + 1)).map_zero)).trans
        (LinearMap.zero_apply _)
    rw [hwedge, neg_zero]

/-- Supplementary example on `EuclideanSpace ℝ (Fin 2)` with `darbouxPoissonBracket` showing
non-vanishing of `[X_f^M, X_g^M] H - [X_f, X_g] H` against the sign-flipped combination. -/
theorem hamiltonianBracket_sign_counterexample :
    (let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let hB := EuclideanSpace.isPoissonBracket_darbouxPoissonBracket
    let χ := b.smoothCoord 1
    let H := b.smoothCoord 0
    let f := b.smoothCoord 0
    let g := b.smoothCoord 1
    TauCeti.vectorFieldDerivation
        ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))).bracket
          (nonSymplecticVectorField hB χ f) (nonSymplecticVectorField hB χ g)) H -
      TauCeti.vectorFieldDerivation
        ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))).bracket
          (hB.hamiltonianVectorField f) (hB.hamiltonianVectorField g)) H ≠
      2 • (-wDynamics hB χ H) * EuclideanSpace.darbouxPoissonBracket f g +
        fHatPairing EuclideanSpace.darbouxPoissonBracket χ H (-wDynamics hB χ H) f g) := by
  dsimp only
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let hB := EuclideanSpace.isPoissonBracket_darbouxPoissonBracket
  let χ := b.smoothCoord 1
  let H := b.smoothCoord 0
  let f := b.smoothCoord 0
  let g := b.smoothCoord 1
  intro heq
  have hbr := mlieBracket_nonSymplecticVectorField_apply_hamiltonian hB χ f g H
  have hdiff : (2 • (-wDynamics hB χ H) * EuclideanSpace.darbouxPoissonBracket f g +
      fHatPairing EuclideanSpace.darbouxPoissonBracket χ H (-wDynamics hB χ H) f g) -
      (2 • wDynamics hB χ H * EuclideanSpace.darbouxPoissonBracket f g -
      fHatPairing EuclideanSpace.darbouxPoissonBracket χ H (-wDynamics hB χ H) f g) = 0 := by
    have heq' :
        TauCeti.vectorFieldDerivation
            ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (EuclideanSpace ℝ (Fin 2))).bracket
              (nonSymplecticVectorField hB χ f) (nonSymplecticVectorField hB χ g)) H -
          TauCeti.vectorFieldDerivation
            ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (EuclideanSpace ℝ (Fin 2))).bracket
              (hB.hamiltonianVectorField f) (hB.hamiltonianVectorField g)) H =
          2 • wDynamics hB χ H * EuclideanSpace.darbouxPoissonBracket f g -
            fHatPairing EuclideanSpace.darbouxPoissonBracket χ H (-wDynamics hB χ H) f g := by
      rw [hbr]
      ring
    linear_combination heq.symm.trans heq'
  have hBfg : EuclideanSpace.darbouxPoissonBracket f g = 1 := by
    rw [EuclideanSpace.darbouxPoissonBracket_def f g]
    change TauCeti.lineDerivation ℝ (b 0) (b.smoothCoord 0) *
        TauCeti.lineDerivation ℝ (b 1) (b.smoothCoord 1) -
      TauCeti.lineDerivation ℝ (b 1) (b.smoothCoord 0) *
        TauCeti.lineDerivation ℝ (b 0) (b.smoothCoord 1) = 1
    rw [lineDerivation_smoothCoord_self, lineDerivation_smoothCoord_self,
      lineDerivation_smoothCoord_ne b (by decide), lineDerivation_smoothCoord_ne b (by decide)]
    ring
  have hw : wDynamics hB χ H = -1 := by
    rw [wDynamics_eq_bracket_chi, hB.skew χ H, hBfg]
  have hnegw : -wDynamics hB χ H = 1 := by
    rw [hw, neg_neg]
  have hfhat : fHatPairing EuclideanSpace.darbouxPoissonBracket χ H 1 f g = χ := by
    rw [fHatPairing_apply, fHatOperator_apply, fHatOperator_apply]
    have hB1g : EuclideanSpace.darbouxPoissonBracket 1 g = 0 := hB.apply_one_left g
    have hB1f : EuclideanSpace.darbouxPoissonBracket 1 f = 0 := hB.apply_one_left f
    have hBχg : EuclideanSpace.darbouxPoissonBracket χ g = 0 := hB.apply_self χ
    have hBχf : EuclideanSpace.darbouxPoissonBracket χ f = -1 := by
      rw [hB.skew χ f, hBfg]
    have hBHg : EuclideanSpace.darbouxPoissonBracket H g = 1 := hBfg
    have hBHf : EuclideanSpace.darbouxPoissonBracket H f = 0 := hB.apply_self H
    have hBχ1 : EuclideanSpace.darbouxPoissonBracket χ 1 = 0 := hB.apply_one_right χ
    have hBχ0 : EuclideanSpace.darbouxPoissonBracket χ 0 = 0 := map_zero _
    rw [hBχg, hB1g, hBHg, hBχ1, hBχf, hB1f, hBHf, hBχ0]
    ring
  rw [hnegw, hw, hBfg, hfhat, nsmul_eq_mul, nsmul_eq_mul] at hdiff
  have h0 := congrArg (· (0 : EuclideanSpace ℝ (Fin 2))) hdiff
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    ContMDiffMap.coe_neg, ContMDiffMap.coe_one, ContMDiffMap.coe_zero,
    Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply,
    χ, Module.Basis.smoothCoord_apply, map_zero, add_zero, sub_zero] at h0
  erw [contMDiffMap_ofNat_apply] at h0
  norm_num at h0

/-- Supplementary example on `EuclideanSpace ℝ (Fin 3)` showing that coordinate partial
derivations commute and have zero curvature and Qsu operators, unlike `heis3Frame`. -/
theorem coord_deriv_abelian_counterexample :
    ((∀ i j : Fin 3,
        ⁅TauCeti.lineDerivation ℝ ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i),
          TauCeti.lineDerivation ℝ ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j)⁆ = 0) ∧
      (∀ χ (i j : Fin 3),
        curvatureOp (fun k ↦ TauCeti.lineDerivation ℝ
          ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis k)) χ i j = 0) ∧
      (∀ χ v (i : Fin 3),
        qsuOp (fun k ↦ TauCeti.lineDerivation ℝ
          ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis k)) χ v i = 0)) ∧
    ∃ X_heis : Fin 3 → Derivation ℝ
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯,
      ⁅X_heis 0, X_heis 1⁆ ≠ 0 ∧ curvatureOp X_heis 0 0 1 ≠ 0 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  refine ⟨⟨fun i j ↦ ?_, fun χ i j ↦ curvatureOp_lineDerivation_eq_zero 3 b χ i j,
      fun χ v i ↦ qsuOp_lineDerivation_eq_zero 3 b χ v i⟩, heis3Frame, ?_, ?_⟩
  · refine Derivation.ext fun f ↦ ?_
    rw [Derivation.commutator_apply, zero_apply]
    exact sub_eq_zero.mpr
      (LinearMap.congr_fun (TauCeti.commute_lineDerivation (𝕜 := ℝ) (b i) (b j)).eq f)
  · refine derivation_ne_zero_of_apply_ne (b.smoothCoord 2) ?_
    rw [heis3Frame_lie_zero_one]
    change TauCeti.lineDerivation ℝ (b 2) (b.smoothCoord 2) ≠ 0
    rw [lineDerivation_smoothCoord_self]
    exact ne_of_apply_ne (0 : EuclideanSpace ℝ (Fin 3)) (by simp)
  · refine linearMap_ne_zero_of_apply_ne (b.smoothCoord 2) ?_
    rw [curvatureOp_eq_sum heis3Frame 0 heis3StructConst heis3Frame_lie_eq_sum 0 1,
      LinearMap.sum_apply, Fin.sum_univ_three]
    simp only [heis3StructConst, Fin.isValue, Fin.reduceEq, and_false, ↓reduceIte, zero_smul,
      LinearMap.zero_apply, zero_add, and_self, one_smul, covariantDerivOp_apply, map_zero,
      zero_mul, add_zero]
    change TauCeti.lineDerivation ℝ (b 2) (b.smoothCoord 2) ≠ 0
    rw [lineDerivation_smoothCoord_self]
    exact ne_of_apply_ne (0 : EuclideanSpace ℝ (Fin 3)) (by simp)

/-- Supplementary example on `C^∞(ℝ², ℝ)` with `X 0 = ∂_x`, `X 1 = e^x ∂_y` witnessing
`u_{01} = -∑ k, c_{01}^k F_k`, `u_{01} ≠ ∑ k, c_{01}^k F_k`, and `F_{01} H ≠ u_{10}`. -/
theorem reciprocalForce_sign_counterexample :
    ∃ (X : Fin 2 →
        Derivation ℝ
          C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯
          C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯)
      (χ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯)
      (c : Fin 2 → Fin 2 → Fin 2 →
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯)
      (H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯),
      (∀ i j : Fin 2, ⁅X i, X j⁆ = ∑ k : Fin 2, c i j k • X k) ∧
        reciprocalCurlForce X χ H 0 1 = -reciprocalStructureForce X χ c H 0 1 ∧
        reciprocalCurlForce X χ H 0 1 ≠ reciprocalStructureForce X χ c H 0 1 ∧
        curvatureOp X χ 0 1 H ≠ reciprocalCurlForce X χ H 1 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let expX : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
    ⟨fun p ↦ Real.exp (b.smoothCoord 0 p),
      Real.contDiff_exp.contMDiff.comp (b.smoothCoord 0).contMDiff⟩
  let X : Fin 2 →
      Derivation ℝ
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
    ![TauCeti.lineDerivation ℝ (b 0), expX • TauCeti.lineDerivation ℝ (b 1)]
  let c : Fin 2 → Fin 2 → Fin 2 →
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
    fun i j k ↦ if i = 0 ∧ j = 1 ∧ k = 1 then 1 else if i = 1 ∧ j = 0 ∧ k = 1 then -1 else 0
  have hexpX : TauCeti.lineDerivation ℝ (b 0) expX = expX := lineDerivation_zero_expCoord b
  have hlie01 : ⁅X 0, X 1⁆ = X 1 := by
    refine Derivation.ext fun f ↦ ?_
    rw [Derivation.commutator_apply]
    change TauCeti.lineDerivation ℝ (b 0) (expX * TauCeti.lineDerivation ℝ (b 1) f) -
        expX * TauCeti.lineDerivation ℝ (b 1) (TauCeti.lineDerivation ℝ (b 0) f) =
      expX * TauCeti.lineDerivation ℝ (b 1) f
    have hcomm : TauCeti.lineDerivation ℝ (b 0) (TauCeti.lineDerivation ℝ (b 1) f) =
        TauCeti.lineDerivation ℝ (b 1) (TauCeti.lineDerivation ℝ (b 0) f) :=
      LinearMap.congr_fun (TauCeti.commute_lineDerivation (𝕜 := ℝ) (b 0) (b 1)).eq f
    rw [Derivation.leibniz, hexpX, hcomm, smul_eq_mul, smul_eq_mul]
    ring
  have hlie10 : ⁅X 1, X 0⁆ = -X 1 := by rw [← lie_skew, hlie01]
  have hX : ∀ i j : Fin 2, ⁅X i, X j⁆ = ∑ k : Fin 2, c i j k • X k := by
    intro i j
    fin_cases i
    · fin_cases j
      · simp [c]
      · simp [c, hlie01]
    · fin_cases j
      · simp [c, hlie10]
      · simp [c]
  let χ := b.smoothCoord 0
  let H := b.smoothCoord 1
  have hcurv : curvatureOp X χ 0 1 H = expX := by
    rw [curvatureOp_eq_sum X χ c hX 0 1, LinearMap.sum_apply, Fin.sum_univ_two]
    simp only [c, Fin.isValue, Fin.zero_ne_one, and_false, ↓reduceIte, zero_smul,
      LinearMap.zero_apply, zero_add, and_self, one_smul, covariantDerivOp_apply]
    change (expX • TauCeti.lineDerivation ℝ (b 1)) (b.smoothCoord 1) +
        (expX • TauCeti.lineDerivation ℝ (b 1)) (b.smoothCoord 0) * H = expX
    rw [smul_apply, smul_apply, b.lineDerivation_smoothCoord 1 1,
      b.lineDerivation_smoothCoord 1 0]
    simp
  have hneg := reciprocalCurlForce_eq_neg_structureForce X χ c H hX 0 1
  have hcurl01 : reciprocalCurlForce X χ H 0 1 = expX := by
    rw [reciprocalCurlForce_eq_curvatureOp, hcurv]
  have hcurl10 : reciprocalCurlForce X χ H 1 0 = -expX := by
    rw [reciprocalCurlForce_eq_curvatureOp, curvatureOp_skew, LinearMap.neg_apply, hcurv]
  have hexp0 : expX (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by
    change Real.exp (b.smoothCoord 0 0) = 1
    rw [Module.Basis.smoothCoord_apply, map_zero, Real.exp_zero]
  refine ⟨X, χ, c, H, hX, hneg, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hstr : reciprocalStructureForce X χ c H 0 1 = -expX := by
      rw [← neg_neg (reciprocalStructureForce X χ c H 0 1), ← hneg, hcurl01]
    rw [hcurl01, hstr] at heq
    have h0 := congrArg (· (0 : EuclideanSpace ℝ (Fin 2))) heq
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply, hexp0] at h0
    norm_num at h0
  · rw [hcurv, hcurl10] at heq
    have h0 := congrArg (· (0 : EuclideanSpace ℝ (Fin 2))) heq
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply, hexp0] at h0
    norm_num at h0

/-- Coupled example on `EuclideanSpace ℝ (Fin 4)` equipped with the 4D Darboux Poisson bracket
`B`, `dt = nghsTimeDeriv hB χ H`, `w = wDynamics hB χ H = -1`, and tensor `W` satisfying
`dt x_k = ∑ j, W_{kj} F_j`, showing `∑ k j, anticommutatorForceOp X χ H k j (W j k)` and
`∑ k, D_k (D_t x_k)` differ from `(∑ k, X_k (dt x_k)) + (∑ k, x_k D_k w) + 3 * w`. -/
theorem anticommutatorForce_divergence_counterexample :
    (let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let X := fun i : Fin 4 ↦ TauCeti.lineDerivation ℝ (b i)
    ∃ (B : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯)
      (hB : B.IsPoissonBracket)
      (χ H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯)
      (W : Fin 4 → Fin 4 → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯),
      let dt := nghsTimeDeriv hB χ H
      let w := wDynamics hB χ H
      w ≠ 0 ∧
      (∀ k : Fin 4, dt (b.smoothCoord k) = ∑ j : Fin 4, W k j * generalizedForce X χ H j) ∧
      (∑ k : Fin 4, ∑ j : Fin 4, anticommutatorForceOp X χ H k j (W j k)) ≠
        (∑ k : Fin 4, X k (dt (b.smoothCoord k))) +
          (∑ k : Fin 4, b.smoothCoord k * covariantDerivOp X χ k w) + 3 * w ∧
      (∑ k : Fin 4, covariantDerivOp X χ k (covariantTimeOp dt w (b.smoothCoord k))) ≠
        (∑ k : Fin 4, X k (dt (b.smoothCoord k))) +
          (∑ k : Fin 4, b.smoothCoord k * covariantDerivOp X χ k w) + 3 * w) := by
  dsimp only
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let X := fun i : Fin 4 ↦ TauCeti.lineDerivation ℝ (b i)
  let B := LinearMap.wedgeBiderivation (X 1) (X 0) + LinearMap.wedgeBiderivation (X 3) (X 2)
  have hB : B.IsPoissonBracket := isPoissonBracket_sum_wedge b 1 0 3 2
  let χ := b.smoothCoord 1
  let H := b.smoothCoord 0
  let dt := nghsTimeDeriv hB χ H
  let w := wDynamics hB χ H
  let W : Fin 4 → Fin 4 → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯ :=
    fun k j ↦
      if k = 0 ∧ j = 1 then -1
      else if k = 1 ∧ j = 0 then 1
      else if k = 2 ∧ j = 3 then -1
      else if k = 3 ∧ j = 2 then 1
      else 0
  have hx : ∀ l k : Fin 4, X l (b.smoothCoord k) = if l = k then 1 else 0 :=
    fun l k ↦ by simpa only [eq_comm] using b.lineDerivation_smoothCoord l k
  have hF0 : generalizedForce X χ H 0 = -1 := by
    rw [generalizedForce_def, covariantDerivOp_apply, hx 0 0, hx 0 1]
    simp
  have hF1 : generalizedForce X χ H 1 = -H := by
    rw [generalizedForce_def, covariantDerivOp_apply, hx 1 0, hx 1 1]
    simp [H]
  have hF2 : generalizedForce X χ H 2 = 0 := by
    rw [generalizedForce_def, covariantDerivOp_apply, hx 2 0, hx 2 1]
    simp
  have hF3 : generalizedForce X χ H 3 = 0 := by
    rw [generalizedForce_def, covariantDerivOp_apply, hx 3 0, hx 3 1]
    simp
  have hdt0 : dt (b.smoothCoord 0) = H := by
    rw [nghsTimeDeriv_apply]
    simp only [B, LinearMap.add_apply, LinearMap.wedgeBiderivation_apply, χ, H, hx]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hdt1 : dt (b.smoothCoord 1) = -1 := by
    rw [nghsTimeDeriv_apply]
    simp only [B, LinearMap.add_apply, LinearMap.wedgeBiderivation_apply, χ, H, hx]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hdt2 : dt (b.smoothCoord 2) = 0 := by
    rw [nghsTimeDeriv_apply]
    simp only [B, LinearMap.add_apply, LinearMap.wedgeBiderivation_apply, χ, H, hx]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hdt3 : dt (b.smoothCoord 3) = 0 := by
    rw [nghsTimeDeriv_apply]
    simp only [B, LinearMap.add_apply, LinearMap.wedgeBiderivation_apply, χ, H, hx]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hw : w = -1 := by
    dsimp only [w]
    rw [wDynamics_eq_bracket_chi]
    simp only [B, LinearMap.add_apply, LinearMap.wedgeBiderivation_apply, χ, H, hx]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hdiv : (∑ k : Fin 4, X k (dt (b.smoothCoord k))) = 1 := by
    rw [Fin.sum_univ_four, hdt0, hdt1, hdt2, hdt3, map_neg, hx 0 0,
      Derivation.map_one_eq_zero (X 1), map_zero, map_zero]
    simp
  have hW : ∀ k : Fin 4, dt (b.smoothCoord k) = ∑ j : Fin 4, W k j * generalizedForce X χ H j := by
    intro k
    fin_cases k
    · change dt (b.smoothCoord 0) = ∑ j : Fin 4, W 0 j * generalizedForce X χ H j
      rw [hdt0, Fin.sum_univ_four, hF0, hF1, hF2, hF3]
      simp [W]
    · change dt (b.smoothCoord 1) = ∑ j : Fin 4, W 1 j * generalizedForce X χ H j
      rw [hdt1, Fin.sum_univ_four, hF0, hF1, hF2, hF3]
      simp [W]
    · change dt (b.smoothCoord 2) = ∑ j : Fin 4, W 2 j * generalizedForce X χ H j
      rw [hdt2, Fin.sum_univ_four, hF0, hF1, hF2, hF3]
      simp [W]
    · change dt (b.smoothCoord 3) = ∑ j : Fin 4, W 3 j * generalizedForce X χ H j
      rw [hdt3, Fin.sum_univ_four, hF0, hF1, hF2, hF3]
      simp [W]
  have hw_ne : w ≠ 0 := by
    rw [hw]
    exact ne_of_apply_ne (0 : EuclideanSpace ℝ (Fin 4)) (by simp)
  refine ⟨B, hB, χ, H, W, hw_ne, hW, fun heq_anti ↦ ?_, fun heq_cov ↦ ?_⟩
  · have hanti : (∑ k : Fin 4, ∑ j : Fin 4, anticommutatorForceOp X χ H k j (W j k)) = 1 := by
      simp_rw [Fin.sum_univ_four, anticommutatorForceOp_apply_eq, hF0, hF1, hF2, hF3]
      simp only [W, Fin.isValue, Fin.reduceEq, and_false, false_and, and_self, ↓reduceIte,
        mul_zero, zero_mul, add_zero, zero_add, covariantDerivOp_apply, map_neg, map_zero,
        Derivation.map_one_eq_zero]
      rw [hx 0 1, hx 0 0, hx 1 1]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    have hrhs0 : (((∑ k : Fin 4, X k (dt (b.smoothCoord k))) +
        (∑ k : Fin 4, b.smoothCoord k * covariantDerivOp X χ k w) + 3 * w)
          (0 : EuclideanSpace ℝ (Fin 4))) = -2 := by
      rw [hdiv, hw, Fin.sum_univ_four]
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul,
        ContMDiffMap.coe_one, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.one_apply,
        Module.Basis.smoothCoord_apply, map_zero, zero_mul, add_zero]
      erw [contMDiffMap_ofNat_apply]
      norm_num
    have hlhs0 : ((∑ k : Fin 4, ∑ j : Fin 4, anticommutatorForceOp X χ H k j (W j k))
        (0 : EuclideanSpace ℝ (Fin 4))) = 1 := by
      rw [hanti]
      simp
    have h0 := congrArg (· (0 : EuclideanSpace ℝ (Fin 4))) heq_anti
    rw [hlhs0, hrhs0] at h0
    norm_num at h0
  · have hsum := sum_covariantDerivOp_covariantTimeOp_coord 4 X χ dt w b.smoothCoord hx
    rw [Algebra.smul_def, map_natCast, Nat.cast_ofNat] at hsum
    have hdiff : (∑ k : Fin 4, structuralDeriv X χ k * dt (b.smoothCoord k)) + w = 0 := by
      linear_combination hsum.symm.trans heq_cov
    rw [Fin.sum_univ_four, structuralDeriv_apply, structuralDeriv_apply, structuralDeriv_apply,
      structuralDeriv_apply, hx 0 1, hx 1 1, hx 2 1, hx 3 1, hdt1, hw] at hdiff
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, zero_add,
      add_zero] at hdiff
    have h0 := congrArg (· (0 : EuclideanSpace ℝ (Fin 4))) hdiff
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_one,
      ContMDiffMap.coe_zero, Pi.add_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply] at h0
    norm_num at h0

/-- Coupled example on `EuclideanSpace ℝ (Fin 3)` with `EuclideanSpace.so3LiePoissonBracket`,
the non-Abelian 3D Heisenberg frame, `dt = nghsTimeDeriv hB χ H`, and `w = wDynamics hB χ H`,
showing non-vanishing of the extra operator term and dual-coordinate discrepancy. -/
theorem curvatureOp_covariantTimeOp_extra_term_counterexample :
    (let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let hB := EuclideanSpace.isPoissonBracket_so3LiePoissonBracket
    let X : Fin 3 → Derivation ℝ
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
      ![TauCeti.lineDerivation ℝ (b 0),
        TauCeti.lineDerivation ℝ (b 1) + b.smoothCoord 0 • TauCeti.lineDerivation ℝ (b 2),
        TauCeti.lineDerivation ℝ (b 2)]
    let c : Fin 3 → Fin 3 → Fin 3 →
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
      fun i j k ↦ if i = 0 ∧ j = 1 ∧ k = 2 then 1 else
        if i = 1 ∧ j = 0 ∧ k = 2 then -1 else 0
    ∃ χ H f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯,
      let dt := nghsTimeDeriv hB χ H
      let w := wDynamics hB χ H
      w ≠ 0 ∧
      curvatureOp X χ 0 1 (covariantTimeOp dt w f) ≠
        curvatureOp X χ 0 1 (covariantTimeOp dt w f) + ∑ k : Fin 3, w * c 0 1 k * X k f ∧
      (∑ i : Fin 3, curvatureOp X χ i 1 (covariantTimeOp dt w (b.smoothCoord i))) ≠
        (∑ i : Fin 3, c i 1 i) * ((∑ i : Fin 3, X i (dt (b.smoothCoord i))) + w) +
          (∑ k : Fin 3, (∑ i : Fin 3, b.smoothCoord i * c i 1 k) * covariantDerivOp X χ k w) +
          (∑ k : Fin 3,
            qsuCoeff (fun i ↦ dt (b.smoothCoord i)) c 1 k * structuralDeriv X χ k)) := by
  dsimp only
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let hB := EuclideanSpace.isPoissonBracket_so3LiePoissonBracket
  let χ := b.smoothCoord 0
  let H := b.smoothCoord 1
  let f := b.smoothCoord 2
  let dt := nghsTimeDeriv hB χ H
  let w := wDynamics hB χ H
  have hw : w = b.smoothCoord 2 := by
    dsimp only [w]
    rw [wDynamics_eq_bracket_chi]
    exact so3LiePoissonBracket_zero_one
  have hb2 : b.smoothCoord 2 (b 2) = 1 := by
    rw [b.smoothCoord_apply, b.coord_apply, b.repr_self]
    simp
  have hw_ne : w ≠ 0 := by
    rw [hw]
    refine ne_of_apply_ne (b 2) ?_
    simp [hb2]
  refine ⟨χ, H, f, hw_ne, fun heq_op ↦ ?_, fun heq_coord ↦ ?_⟩
  · change curvatureOp heis3Frame χ 0 1 (covariantTimeOp dt w f) =
      curvatureOp heis3Frame χ 0 1 (covariantTimeOp dt w f) +
        ∑ k : Fin 3, w * heis3StructConst 0 1 k * heis3Frame k f at heq_op
    have hextra : (∑ k : Fin 3, w * heis3StructConst 0 1 k * heis3Frame k f) = w := by
      rw [Fin.sum_univ_three]
      simp only [heis3StructConst, Fin.isValue, Fin.reduceEq, and_false, ↓reduceIte, mul_zero,
        zero_mul, zero_add, and_self, mul_one]
      change w * TauCeti.lineDerivation ℝ (b 2) (b.smoothCoord 2) = w
      rw [lineDerivation_smoothCoord_self b 2, mul_one]
    rw [hextra] at heq_op
    have h0 : w = 0 := by linear_combination -heq_op
    exact hw_ne h0
  · change (∑ i : Fin 3, curvatureOp heis3Frame χ i 1 (covariantTimeOp dt w (b.smoothCoord i))) =
      (∑ i : Fin 3, heis3StructConst i 1 i) *
        ((∑ i : Fin 3, heis3Frame i (dt (b.smoothCoord i))) + w) +
      (∑ k : Fin 3, (∑ i : Fin 3, b.smoothCoord i * heis3StructConst i 1 k) *
        covariantDerivOp heis3Frame χ k w) +
      (∑ k : Fin 3, qsuCoeff (fun i ↦ dt (b.smoothCoord i)) heis3StructConst 1 k *
        structuralDeriv heis3Frame χ k) at heq_coord
    have hlhs :
        (∑ i : Fin 3, curvatureOp heis3Frame χ i 1 (covariantTimeOp dt w (b.smoothCoord i))) =
          1 + χ :=
      heis3Frame_so3_curv_and_sum.2
    have htrace : (∑ i : Fin 3, heis3StructConst i 1 i) = 0 := by
      rw [Fin.sum_univ_three]
      simp [heis3StructConst]
    have hqsu_zero :
        (∑ k : Fin 3, qsuCoeff (fun i ↦ dt (b.smoothCoord i)) heis3StructConst 1 k *
          structuralDeriv heis3Frame χ k) = 0 := by
      rw [Fin.sum_univ_three]
      have hq0 : qsuCoeff (fun i ↦ dt (b.smoothCoord i)) heis3StructConst 1 0 = 0 := by
        simp [qsuCoeff_apply, heis3StructConst]
      have hq1 : qsuCoeff (fun i ↦ dt (b.smoothCoord i)) heis3StructConst 1 1 = 0 := by
        simp [qsuCoeff_apply, heis3StructConst]
      have hA2 : structuralDeriv heis3Frame χ 2 = 0 := by
        rw [structuralDeriv_apply]
        exact lineDerivation_smoothCoord_ne b (by decide)
      rw [hq0, hq1, hA2, zero_mul, zero_mul, mul_zero, add_zero, add_zero]
    rw [hlhs, htrace, zero_mul, zero_add, hqsu_zero, add_zero] at heq_coord
    have h0 := congrArg (· (0 : EuclideanSpace ℝ (Fin 3))) heq_coord
    simp only [Fin.sum_univ_three, χ, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_one, Pi.add_apply, Pi.mul_apply, Pi.one_apply,
      Module.Basis.smoothCoord_apply, map_zero, zero_mul, add_zero] at h0
    norm_num at h0

/-- Coupled non-Abelian example on `EuclideanSpace ℝ (Fin 4)` equipped with canonical Darboux
Poisson bracket `B`, configuration frame `X = ![∂_{q_0}, e^{q_0} ∂_{q_1}]`,
`dt = nghsTimeDeriv hB χ H`, `w = wDynamics hB χ H ≠ 0`, and `p` satisfying
`dt p_r = generalizedForce X χ H r`, showing `f_{01}` differs from the index-flipped formulas. -/
theorem reciprocalTensor_sign_counterexample :
    ∃ (B : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯)
      (hB : B.IsPoissonBracket)
      (X : Fin 2 → Derivation ℝ
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯)
      (c : Fin 2 → Fin 2 → Fin 2 →
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯)
      (p : Fin 2 → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯)
      (χ H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯),
      let dt := nghsTimeDeriv hB χ H
      let w := wDynamics hB χ H
      (∀ i j : Fin 2, ⁅X i, X j⁆ = ∑ k : Fin 2, c i j k • X k) ∧
      ⁅X 0, X 1⁆ ≠ 0 ∧
      w ≠ 0 ∧
      (∀ r : Fin 2, dt (p r) = generalizedForce X χ H r) ∧
      reciprocalTensor dt w p X χ 0 1 ≠
        reciprocalCurlForce X χ H 1 0 + (X 1 (p 0) - X 0 (p 1)) * w +
          angularMomentumDerivOp X p 0 1 w + angularMomentumDerivOp X p 0 1 χ * w ∧
      reciprocalTensor dt w p X χ 0 1 ≠
        reciprocalCurlForce X χ H 1 0 +
          angularMomentumDerivOp X p 0 1 w + angularMomentumDerivOp X p 0 1 χ * w := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let d (i : Fin 4) := TauCeti.lineDerivation ℝ (b i)
  let B := LinearMap.wedgeBiderivation (d 2) (d 0) + LinearMap.wedgeBiderivation (d 3) (d 1)
  have hB : B.IsPoissonBracket := isPoissonBracket_sum_wedge b 2 0 3 1
  let expQ0 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯ :=
    ⟨fun pt ↦ Real.exp (b.smoothCoord 0 pt),
      Real.contDiff_exp.contMDiff.comp (b.smoothCoord 0).contMDiff⟩
  let X : Fin 2 → Derivation ℝ
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯ :=
    ![d 0, expQ0 • d 1]
  let c : Fin 2 → Fin 2 → Fin 2 →
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯ :=
    fun i j k ↦ if i = 0 ∧ j = 1 ∧ k = 1 then 1 else if i = 1 ∧ j = 0 ∧ k = 1 then -1 else 0
  have hexp0 : d 0 expQ0 = expQ0 := lineDerivation_zero_expCoord b
  have hexp_ne : ∀ k : Fin 4, k ≠ 0 → d k expQ0 = 0 := fun k hk ↦ by
    ext pt
    change (TauCeti.lineDerivation ℝ (b k) expQ0) pt = 0
    rw [TauCeti.lineDerivation_apply_apply]
    have hd : HasFDerivAt (⇑expQ0)
        (Real.exp (b.coord 0 pt) • LinearMap.toContinuousLinearMap (b.coord 0)) pt := by
      have h1 : (⇑expQ0 : EuclideanSpace ℝ (Fin 4) → ℝ) = Real.exp ∘ (b.coord 0) := by
        ext q
        change Real.exp (b.smoothCoord 0 q) = Real.exp (b.coord 0 q)
        rw [Module.Basis.smoothCoord_apply]
      rw [h1]
      exact (Real.hasDerivAt_exp (b.coord 0 pt)).comp_hasFDerivAt pt
        (LinearMap.toContinuousLinearMap (b.coord 0)).hasFDerivAt
    rw [hd.fderiv]
    simp only [smul_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, hk, ↓reduceIte,
      smul_zero]
  have hlie01 : ⁅X 0, X 1⁆ = X 1 := by
    refine Derivation.ext fun f ↦ ?_
    rw [Derivation.commutator_apply]
    change d 0 (expQ0 * d 1 f) - expQ0 * d 1 (d 0 f) = expQ0 * d 1 f
    have hcomm : d 0 (d 1 f) = d 1 (d 0 f) :=
      LinearMap.congr_fun (TauCeti.commute_lineDerivation (𝕜 := ℝ) (b 0) (b 1)).eq f
    rw [Derivation.leibniz, hexp0, hcomm, smul_eq_mul, smul_eq_mul]
    ring
  have hlie10 : ⁅X 1, X 0⁆ = -X 1 := by rw [← lie_skew, hlie01]
  have hX : ∀ i j : Fin 2, ⁅X i, X j⁆ = ∑ k : Fin 2, c i j k • X k := by
    intro i j
    fin_cases i
    · fin_cases j
      · simp [c]
      · simp [c, hlie01]
    · fin_cases j
      · simp [c, hlie10]
      · simp [c]
  let χ := b.smoothCoord 3
  let H := b.smoothCoord 1
  let p : Fin 2 → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯ :=
    ![0, expQ0 * χ]
  let dt := nghsTimeDeriv hB χ H
  let w := wDynamics hB χ H
  have hdcoord : ∀ l k : Fin 4, d l (b.smoothCoord k) = if l = k then 1 else 0 :=
    fun l k ↦ by simpa only [d, eq_comm] using b.lineDerivation_smoothCoord l k
  have hw : w = -1 := by
    dsimp only [w]
    rw [wDynamics_eq_bracket_chi]
    simp only [B, LinearMap.add_apply, LinearMap.wedgeBiderivation_apply, χ, H, hdcoord]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hp : ∀ r : Fin 2, dt (p r) = generalizedForce X χ H r := by
    intro r
    fin_cases r
    · change dt 0 = generalizedForce X χ H 0
      have hX0 : X 0 = d 0 := rfl
      rw [map_zero, generalizedForce_def, covariantDerivOp_apply, hX0, hdcoord 0 1, hdcoord 0 3]
      simp
    · change dt (expQ0 * χ) = generalizedForce X χ H 1
      have hX1 : X 1 = expQ0 • d 1 := rfl
      have hBH : B (expQ0 * χ) H = -expQ0 := by
        simp only [B, LinearMap.add_apply, LinearMap.wedgeBiderivation_apply, Derivation.leibniz,
          smul_eq_mul, χ, H, hdcoord, hexp_ne 1 (by decide), hexp_ne 2 (by decide),
          hexp_ne 3 (by decide)]
        simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
        ring
      have hBχ : B χ (expQ0 * χ) = 0 := by
        simp only [B, LinearMap.add_apply, LinearMap.wedgeBiderivation_apply, Derivation.leibniz,
          smul_eq_mul, χ, hdcoord, hexp_ne 1 (by decide), hexp_ne 2 (by decide)]
        simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
        ring
      rw [nghsTimeDeriv_apply, hBH, hBχ, mul_zero, sub_zero, generalizedForce_def,
        covariantDerivOp_apply, hX1, smul_apply, smul_apply, hdcoord 1 1, hdcoord 1 3]
      simp
  have hexp_at0 : expQ0 (0 : EuclideanSpace ℝ (Fin 4)) = 1 := by
    change Real.exp (b.smoothCoord 0 0) = 1
    rw [Module.Basis.smoothCoord_apply, map_zero, Real.exp_zero]
  have hcurv : curvatureOp X χ 0 1 H = expQ0 := by
    rw [curvatureOp_eq_sum X χ c hX 0 1, LinearMap.sum_apply, Fin.sum_univ_two]
    simp only [c, Fin.isValue, Fin.zero_ne_one, and_false, ↓reduceIte, zero_smul,
      LinearMap.zero_apply, zero_add, and_self, one_smul, covariantDerivOp_apply]
    change (expQ0 • d 1) H + (expQ0 • d 1) χ * H = expQ0
    rw [smul_apply, smul_apply, hdcoord 1 1, hdcoord 1 3]
    simp
  have hcurl10 : reciprocalCurlForce X χ H 1 0 = -expQ0 := by
    rw [reciprocalCurlForce_eq_curvatureOp, curvatureOp_skew, LinearMap.neg_apply, hcurv]
  have hlie_ne : ⁅X 0, X 1⁆ ≠ 0 := by
    rw [hlie01]
    refine derivation_ne_zero_of_apply_ne H ?_
    change (expQ0 * d 1 H) ≠ 0
    rw [hdcoord 1 1]
    simp only [↓reduceIte, mul_one]
    exact ne_of_apply_ne (0 : EuclideanSpace ℝ (Fin 4)) (by simp [hexp_at0])
  have hw_ne : w ≠ 0 := by
    rw [hw]
    exact ne_of_apply_ne (0 : EuclideanSpace ℝ (Fin 4)) (by simp)
  have hrec := reciprocalTensor_eq dt w p X χ H hp 0 1
  refine ⟨B, hB, X, c, p, χ, H, hX, hlie_ne, hw_ne, hp, fun heq1 ↦ ?_, fun heq2 ↦ ?_⟩
  · have hdiff : curvatureOp X χ 0 1 H - reciprocalCurlForce X χ H 1 0 = 0 := by
      linear_combination hrec.symm.trans heq1
    rw [hcurv, hcurl10, sub_neg_eq_add] at hdiff
    have h0 := congrArg (· (0 : EuclideanSpace ℝ (Fin 4))) hdiff
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_zero, Pi.add_apply, Pi.zero_apply,
      hexp_at0] at h0
    norm_num at h0
  · have hdiff : curvatureOp X χ 0 1 H - reciprocalCurlForce X χ H 1 0 +
        (X 1 (p 0) - X 0 (p 1)) * w = 0 := by
      linear_combination hrec.symm.trans heq2
    have hcomm0 : ((X 1 (p 0) - X 0 (p 1)) * w) (0 : EuclideanSpace ℝ (Fin 4)) = 0 := by
      have hp0 : X 1 (p 0) = 0 := map_zero (X 1)
      have hp1 : X 0 (p 1) = expQ0 * χ := by
        change d 0 (expQ0 * χ) = expQ0 * χ
        rw [Derivation.leibniz, hexp0, hdcoord 0 3, smul_eq_mul, smul_eq_mul]
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
      rw [hp0, hp1]
      simp [χ]
    rw [hcurv, hcurl10, sub_neg_eq_add] at hdiff
    have h0 := congrArg (· (0 : EuclideanSpace ℝ (Fin 4))) hdiff
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_zero, Pi.add_apply, Pi.zero_apply,
      hexp_at0, hcomm0, add_zero] at h0
    norm_num at h0

end PreservedWitnessesAndCounterexamples

end Papers.arxiv_1711_04629

end
