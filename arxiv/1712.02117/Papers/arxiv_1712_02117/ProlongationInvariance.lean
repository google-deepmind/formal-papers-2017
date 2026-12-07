module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J J H Bashingwa, A H Kara, "A basis of
   hierarchy of generalized symmetries and their conservation laws for the (3+1)-dimensional
   diffusion equation", arXiv:1712.02117v1, https://arxiv.org/abs/1712.02117. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Papers.arxiv_1712_02117.PointSymmetryAlgebra
public import Papers.arxiv_1712_02117.WeylCalculus

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# First and Second Prolongations and Point Symmetry Invariance

This module formalizes the analytic and formal-jet first and second prolongation operators
`pr1Coeff`, `pr2Coeff`, `pr1PolyCoeff`, `pr2PolyCoeff`, and `pr2PolyApply` on `(t, x, y, z, u)`,
proves the bridge identities (`fullEvalJet_pr1PolyCoeff`, `fullEvalJet_pr2PolyCoeff`), connects
the heat residual `heatResidual` / `IsHeatSol` to `WeylCalculus.IsHeatSolution`, verifies the
point symmetry invariance criterion (`ptGen_invariance`, `ptGenInf_invariance`) for all 13
point symmetry generators and `X_{14}(f)`, and supplies the non-constant polynomial heat solution
`quadHeatSol`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `pr1Coeff`, `pr2Coeff`, `pr2Coeff_symm`: analytic first and second prolongation coefficients and
  symmetry of mixed second prolongation coefficients on `ContDiff ℝ 2` functions.
* `heatResidual`, `IsHeatSolAt`, `IsHeatSol`, `pr2HeatResidual`, `isHeatSolution_iff_isHeatSol`:
  pointwise diffusion residual and equivalence with `WeylCalculus.IsHeatSolution`.
* `FullJetVar`, `fullLiftBase`, `fullTotalDeriv`, `pr1PolyCoeff`, `pr2PolyCoeff`,
  `prPolyCoeffStep`, `heatJetPoly`, `pr2PolyApply`, `heatInvFactor`, `fullEvalJet`: formal jet
  calculus over `(t, x, y, z, u_α)` and agreement with analytic prolongations.
* `pr2PolyApply_ptGen_heatJetPoly`, `pr2HeatResidual_ptGen`, `ptGen_invariance`,
  `pr2HeatResidual_ptGenInf`, `ptGenInf_invariance`: symmetry invariance for `X_1..X_{13}` and
  `X_{14}(f)`.
* `quadHeatSol`, `contDiff_quadHeatSol`, `isHeatSol_quadHeatSol`: benchmark heat solution
  `u(t, x, y, z) = x^2 + 2t`.

## Source correspondence

* `main.tex`, Theorem 1.2 (prolongation formulas `ζ_i`,
  `ζ_{i₁ i₂}`, `ζ_{i_1...i_s}`, lines 197–201) and Section 2.1 (point generators and heat
  equation, lines 228–264).

## Formalization notes

* Line 263 of `main.tex` omits the subtraction sign between `f_{1,yy}` and `f_{1,zz}`; the
  condition is `f_t - f_{xx} - f_{yy} - f_{zz} = 0` (`IsHeatSolAt`).
-/

public section

namespace Papers.arxiv_1712_02117

noncomputable section

open scoped ContDiff

/-! ### Analytic Prolongation Coefficients and Diffusion Residual -/

/-- First prolongation coefficient `ζ_i[X, u](x) = D_i(η) - ∑ j, u_j D_i(ξ^j)` along `u`. -/
@[expose]
def pr1Coeff (X : PointVectorField) (u : (Fin 4 → ℝ) → ℝ) (i : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  partialDir i (fun y ↦ X.η y (u y)) x -
    ∑ j : Fin 4, partialDir j u x * partialDir i (fun y ↦ X.ξ j y (u y)) x

/-- Second prolongation coefficient
`ζ_{i₁ i₂}[X, u](x) = D_{i₂}(ζ_{i₁}) - ∑ j, u_{j i₁} D_{i₂}(ξ^j)` along `u`. -/
@[expose]
def pr2Coeff (X : PointVectorField) (u : (Fin 4 → ℝ) → ℝ) (i₁ i₂ : Fin 4)
    (x : Fin 4 → ℝ) : ℝ :=
  partialDir i₂ (pr1Coeff X u i₁) x -
    ∑ j : Fin 4, partialDir i₁ (partialDir j u) x *
      partialDir i₂ (fun y ↦ X.ξ j y (u y)) x

/-- Heat operator residual `u_t - (u_{xx} + u_{yy} + u_{zz})` evaluated at `x`. -/
@[expose]
def heatResidual (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  partialDir 0 u x -
    (partialDir 1 (partialDir 1 u) x +
     partialDir 2 (partialDir 2 u) x +
     partialDir 3 (partialDir 3 u) x)

/-- Pointwise diffusion equation predicate `u_t = u_{xx} + u_{yy} + u_{zz}` at `x`. -/
@[expose]
def IsHeatSolAt (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Prop := heatResidual u x = 0

/-- Global diffusion equation predicate `IsHeatSolAt u x` for all `x : Fin 4 → ℝ`. -/
@[expose]
def IsHeatSol (u : (Fin 4 → ℝ) → ℝ) : Prop := ∀ x, IsHeatSolAt u x

/-- Equivalence between `WeylCalculus.IsHeatSolution u` and `ContDiff ℝ ∞ u ∧ IsHeatSol u`. -/
theorem isHeatSolution_iff_isHeatSol (u : (Fin 4 → ℝ) → ℝ) :
    IsHeatSolution u ↔ ContDiff ℝ ∞ u ∧ IsHeatSol u := by
  rw [isHeatSolution_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [IsHeatSolAt, heatResidual, sub_eq_zero]

/-- Action of `pr^{(2)} X` on `u_t - (u_{xx} + u_{yy} + u_{zz})` along `u` at `x`. -/
@[expose]
def pr2HeatResidual (X : PointVectorField) (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  pr1Coeff X u 0 x - (pr2Coeff X u 1 1 x + pr2Coeff X u 2 2 x + pr2Coeff X u 3 3 x)

private theorem contDiff_comp_graph {F : (Fin 4 → ℝ) → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ ↦ F p.1 p.2))
    {n : ℕ∞ω} (hn : n ≤ ∞) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (fun y ↦ F y (u y)) :=
  (hF.of_le hn).comp (contDiff_id.prodMk hu)

private theorem partialDir_comm_at {g : (Fin 4 → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (i j : Fin 4) (x : Fin 4 → ℝ) :
    partialDir i (partialDir j g) x = partialDir j (partialDir i g) x :=
  congrFun (partialDir_comm hg i j) x

/-- Symmetry of mixed second prolongation coefficients `pr2Coeff X u i₁ i₂ = pr2Coeff X u i₂ i₁`
on any `C^2` function `u`. -/
theorem pr2Coeff_symm (X : PointVectorField) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (i₁ i₂ : Fin 4) (x : Fin 4 → ℝ) :
    pr2Coeff X u i₁ i₂ x = pr2Coeff X u i₂ i₁ x := by
  have hη : ContDiff ℝ 2 (fun y ↦ X.η y (u y)) := contDiff_comp_graph X.contDiff_η (by simp) hu
  have hξ : ∀ j, ContDiff ℝ 2 (fun y ↦ X.ξ j y (u y)) := fun j ↦
    contDiff_comp_graph (X.contDiff_ξ j) (by simp) hu
  have hdu : ∀ j, ContDiff ℝ 1 (partialDir j u) := fun j ↦
    contDiff_partialDir_of_le hu (by norm_num) j
  have hdξ : ∀ j k, ContDiff ℝ 1 (partialDir k (fun y ↦ X.ξ j y (u y))) := fun j k ↦
    contDiff_partialDir_of_le (hξ j) (by norm_num) k
  have expand (a b : Fin 4) :
      pr2Coeff X u a b x =
        partialDir b (partialDir a (fun y ↦ X.η y (u y))) x -
          (∑ j : Fin 4,
            (partialDir b (partialDir j u) x * partialDir a (fun y ↦ X.ξ j y (u y)) x +
             partialDir j u x * partialDir b (partialDir a (fun y ↦ X.ξ j y (u y))) x)) -
          ∑ j : Fin 4,
            partialDir a (partialDir j u) x * partialDir b (fun y ↦ X.ξ j y (u y)) x := by
    have ha := (contDiff_partialDir_of_le hη (by norm_num) a).differentiable one_ne_zero x
    have hsa : DifferentiableAt ℝ (fun y ↦ ∑ j : Fin 4,
        partialDir j u y * partialDir a (fun z ↦ X.ξ j z (u z)) y) x :=
      DifferentiableAt.fun_sum fun j _ ↦
        ((hdu j).differentiable one_ne_zero x).mul ((hdξ j a).differentiable one_ne_zero x)
    rw [pr2Coeff]
    change partialDir b (fun y ↦ partialDir a (fun z ↦ X.η z (u z)) y -
        ∑ j : Fin 4, partialDir j u y * partialDir a (fun z ↦ X.ξ j z (u z)) y) x - _ = _
    rw [partialDir_fun_sub ha hsa b,
      partialDir_sum Finset.univ b
        (fun j y ↦ partialDir j u y * partialDir a (fun z ↦ X.ξ j z (u z)) y)
        (fun j _ ↦ ((hdu j).differentiable one_ne_zero x).mul
          ((hdξ j a).differentiable one_ne_zero x))]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialDir_mul ((hdu j).differentiable one_ne_zero x)
      ((hdξ j a).differentiable one_ne_zero x) b, add_comm, mul_comm (partialDir j u x)]
  rw [expand i₁ i₂, expand i₂ i₁, partialDir_comm_at hη i₂ i₁ x]
  simp_rw [Finset.sum_add_distrib, partialDir_comm_at (hξ _) i₂ i₁ x]; ring

/-! ### Formal Jet Polynomial Ring and Total Derivatives -/

/-- Full jet variables over `(t, x, y, z, u)`: base coordinates `x_i` (`i : Fin 4`) and all
partial derivatives `u_α` indexed by multi-indices `α : Fin 4 → ℕ`. -/
inductive FullJetVar : Type
  /-- Base coordinate variable `x_i` (`0 = t, 1 = x, 2 = y, 3 = z`). -/
  | base (i : Fin 4)
  /-- Dependent partial derivative variable `u_α` for multi-index `α : Fin 4 → ℕ`. -/
  | uDeriv (α : Fin 4 → ℕ)
  deriving DecidableEq

/-- Embed a base polynomial in `t, x, y, z` into `MvPolynomial FullJetVar ℝ`. -/
@[expose]
def fullLiftBase (p : MvPolynomial (Fin 4) ℝ) : MvPolynomial FullJetVar ℝ :=
  MvPolynomial.rename FullJetVar.base p

/-- Formal jet variable `u`. -/
@[expose]
def fullJetU0 : MvPolynomial FullJetVar ℝ := MvPolynomial.X (FullJetVar.uDeriv 0)

/-- Formal first-derivative jet variable `u_i`. -/
@[expose]
def fullJetU1 (i : Fin 4) : MvPolynomial FullJetVar ℝ :=
  MvPolynomial.X (FullJetVar.uDeriv (Pi.single i 1))

/-- Formal second-derivative jet variable `u_{i₁ i₂}`. -/
@[expose]
def fullJetU2 (i₁ i₂ : Fin 4) : MvPolynomial FullJetVar ℝ :=
  MvPolynomial.X (FullJetVar.uDeriv (Pi.single i₁ 1 + Pi.single i₂ 1))

/-- Formal total derivative operator `D_i` on `MvPolynomial FullJetVar ℝ`. -/
@[expose]
def fullTotalDeriv (i : Fin 4) :
    Derivation ℝ (MvPolynomial FullJetVar ℝ) (MvPolynomial FullJetVar ℝ) :=
  MvPolynomial.mkDerivation ℝ fun v ↦
    match v with
    | FullJetVar.base j => if j = i then 1 else 0
    | FullJetVar.uDeriv α => MvPolynomial.X (FullJetVar.uDeriv (α + Pi.single i 1))

@[simp]
theorem fullTotalDeriv_base (i j : Fin 4) :
    fullTotalDeriv i (MvPolynomial.X (FullJetVar.base j)) = if j = i then 1 else 0 := by
  simp [fullTotalDeriv]

@[simp]
theorem fullTotalDeriv_uDeriv (i : Fin 4) (α : Fin 4 → ℕ) :
    fullTotalDeriv i (MvPolynomial.X (FullJetVar.uDeriv α)) =
      MvPolynomial.X (FullJetVar.uDeriv (α + Pi.single i 1)) := by
  simp [fullTotalDeriv]

@[simp]
theorem fullTotalDeriv_liftBase (i : Fin 4) (p : MvPolynomial (Fin 4) ℝ) :
    fullTotalDeriv i (fullLiftBase p) = fullLiftBase (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [fullLiftBase]
  | add p q hp hq =>
    simp only [fullLiftBase, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j hp =>
    rw [fullLiftBase, map_mul, MvPolynomial.rename_X, Derivation.leibniz, fullTotalDeriv_base,
      smul_eq_mul, ← fullLiftBase, hp, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, smul_eq_mul]
    simp only [fullLiftBase, map_add, map_mul, MvPolynomial.rename_X]
    split_ifs with h <;> simp [h, mul_comm, add_comm]

/-- Commutativity of formal total derivatives `D_i ∘ D_j = D_j ∘ D_i` on
`MvPolynomial FullJetVar ℝ`. -/
theorem fullTotalDeriv_comm (i j : Fin 4) (P : MvPolynomial FullJetVar ℝ) :
    fullTotalDeriv i (fullTotalDeriv j P) = fullTotalDeriv j (fullTotalDeriv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P v hP =>
    cases v with
    | base k =>
      simp only [Derivation.leibniz, fullTotalDeriv_base, smul_eq_mul, map_add, hP]
      split_ifs <;> simp [add_comm, add_left_comm, mul_comm]
    | uDeriv α =>
      simp only [Derivation.leibniz, fullTotalDeriv_uDeriv, smul_eq_mul, map_add, hP]
      rw [add_right_comm α (Pi.single j 1) (Pi.single i 1)]; ring

/-- First formal prolongation coefficient `ζ_i = D_i(f u) - ∑ j, u_j D_i(ξ^j)`. -/
@[expose]
def pr1PolyCoeff (X : AffinePointVF) (i : Fin 4) : MvPolynomial FullJetVar ℝ :=
  fullTotalDeriv i (fullLiftBase X.f * fullJetU0) -
    ∑ j : Fin 4, fullJetU1 j * fullTotalDeriv i (fullLiftBase (X.ξ j))

/-- Second formal prolongation coefficient
`ζ_{i₁ i₂} = D_{i₂}(ζ_{i₁}) - ∑ j, u_{j i₁} D_{i₂}(ξ^j)`. -/
@[expose]
def pr2PolyCoeff (X : AffinePointVF) (i₁ i₂ : Fin 4) : MvPolynomial FullJetVar ℝ :=
  fullTotalDeriv i₂ (pr1PolyCoeff X i₁) -
    ∑ j : Fin 4, fullJetU2 j i₁ * fullTotalDeriv i₂ (fullLiftBase (X.ξ j))

/-- Recursive prolongation step `ζ_{α, i_s} = D_{i_s}(ζ_α) - ∑ j, u_{α + e_j} D_{i_s}(ξ^j)`
matching the arbitrary-order recursion formula. -/
@[expose]
def prPolyCoeffStep (X : AffinePointVF) (α : Fin 4 → ℕ)
    (ζα : MvPolynomial FullJetVar ℝ) (is : Fin 4) : MvPolynomial FullJetVar ℝ :=
  fullTotalDeriv is ζα -
    ∑ j : Fin 4, MvPolynomial.X (FullJetVar.uDeriv (α + Pi.single j 1)) *
      fullTotalDeriv is (fullLiftBase (X.ξ j))

/-- Specialization of `prPolyCoeffStep` from first to second prolongation order. -/
theorem pr2PolyCoeff_eq_step (X : AffinePointVF) (i₁ i₂ : Fin 4) :
    pr2PolyCoeff X i₁ i₂ = prPolyCoeffStep X (Pi.single i₁ 1) (pr1PolyCoeff X i₁) i₂ := by
  simp only [pr2PolyCoeff, prPolyCoeffStep, fullJetU2, add_comm (Pi.single i₁ 1)]

/-- Expanded expression for `pr1PolyCoeff X i`. -/
theorem pr1PolyCoeff_eq (X : AffinePointVF) (i : Fin 4) :
    pr1PolyCoeff X i =
      fullLiftBase (MvPolynomial.pderiv i X.f) * fullJetU0 + fullLiftBase X.f * fullJetU1 i -
        ∑ j : Fin 4, fullJetU1 j * fullLiftBase (MvPolynomial.pderiv i (X.ξ j)) := by
  simp only [pr1PolyCoeff, Derivation.leibniz, fullTotalDeriv_liftBase, smul_eq_mul, fullJetU0,
    fullJetU1, fullTotalDeriv_uDeriv, zero_add]
  ring

/-- Expanded expression for `pr2PolyCoeff X i₁ i₂`. -/
theorem pr2PolyCoeff_eq (X : AffinePointVF) (i₁ i₂ : Fin 4) :
    pr2PolyCoeff X i₁ i₂ =
      fullLiftBase (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₁ X.f)) * fullJetU0 +
      fullLiftBase (MvPolynomial.pderiv i₁ X.f) * fullJetU1 i₂ +
      fullLiftBase (MvPolynomial.pderiv i₂ X.f) * fullJetU1 i₁ +
      fullLiftBase X.f * fullJetU2 i₁ i₂ -
        ∑ j : Fin 4,
          (fullJetU2 j i₂ * fullLiftBase (MvPolynomial.pderiv i₁ (X.ξ j)) +
           fullJetU1 j * fullLiftBase (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₁ (X.ξ j))) +
           fullJetU2 j i₁ * fullLiftBase (MvPolynomial.pderiv i₂ (X.ξ j))) := by
  have hc (a b : Fin 4) :
      (Pi.single a 1 + Pi.single b 1 : Fin 4 → ℕ) = Pi.single b 1 + Pi.single a 1 := add_comm ..
  rw [pr2PolyCoeff, pr1PolyCoeff_eq]
  simp only [map_sub, map_add, map_sum, Derivation.leibniz, fullTotalDeriv_liftBase, smul_eq_mul,
    fullJetU0, fullJetU1, fullJetU2, fullTotalDeriv_uDeriv, zero_add]
  simp_rw [hc, Finset.sum_add_distrib]
  have hflip : (∑ j : Fin 4, fullLiftBase (MvPolynomial.pderiv i₁ (X.ξ j)) * fullJetU2 i₂ j) =
      ∑ j : Fin 4, fullJetU2 i₂ j * fullLiftBase (MvPolynomial.pderiv i₁ (X.ξ j)) :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm ..
  dsimp only [fullJetU2] at hflip; rw [hflip]; ring

/-- Heat operator polynomial `u_t - (u_{xx} + u_{yy} + u_{zz})` in `MvPolynomial FullJetVar ℝ`. -/
@[expose]
def heatJetPoly : MvPolynomial FullJetVar ℝ :=
  fullJetU1 0 - (fullJetU2 1 1 + fullJetU2 2 2 + fullJetU2 3 3)

/-- Second-order prolongation operator `pr^{(2)} X` acting on a jet polynomial `F`. Ordered pairs
`p.1 ≤ p.2` avoid double-counting mixed partials. -/
@[expose]
def pr2PolyApply (X : AffinePointVF) (F : MvPolynomial FullJetVar ℝ) :
    MvPolynomial FullJetVar ℝ :=
  ∑ i : Fin 4, fullLiftBase (X.ξ i) * MvPolynomial.pderiv (FullJetVar.base i) F +
    fullLiftBase X.f * fullJetU0 * MvPolynomial.pderiv (FullJetVar.uDeriv 0) F +
    ∑ i : Fin 4, pr1PolyCoeff X i * MvPolynomial.pderiv (FullJetVar.uDeriv (Pi.single i 1)) F +
    ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 ≤ p.2),
      pr2PolyCoeff X p.1 p.2 *
        MvPolynomial.pderiv (FullJetVar.uDeriv (Pi.single p.1 1 + Pi.single p.2 1)) F

private theorem single_add_single_eq_diag (p : Fin 4 × Fin 4) (a : Fin 4) :
    (Pi.single p.1 1 + Pi.single p.2 1 : Fin 4 → ℕ) = Pi.single a 1 + Pi.single a 1 ↔
      p.1 = a ∧ p.2 = a := by
  rcases p with ⟨p1, p2⟩; rw [funext_iff]; revert p1 p2 a; decide

private theorem single_add_single_ne_single (p : Fin 4 × Fin 4) (i : Fin 4) :
    (Pi.single p.1 1 + Pi.single p.2 1 : Fin 4 → ℕ) ≠ Pi.single i 1 := by
  rw [ne_eq, funext_iff]; rcases p with ⟨p1, p2⟩; revert p1 p2 i; decide

private theorem pderiv_X_jet (v w : FullJetVar) :
    MvPolynomial.pderiv v (MvPolynomial.X w : MvPolynomial FullJetVar ℝ) =
      if w = v then 1 else 0 := by
  rw [MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]

/-- Action of `pr^{(2)} X` on `heatJetPoly`. -/
theorem pr2PolyApply_heatJetPoly (X : AffinePointVF) :
    pr2PolyApply X heatJetPoly =
      pr1PolyCoeff X 0 - (pr2PolyCoeff X 1 1 + pr2PolyCoeff X 2 2 + pr2PolyCoeff X 3 3) := by
  unfold pr2PolyApply
  have hb : ∀ i : Fin 4, MvPolynomial.pderiv (FullJetVar.base i) heatJetPoly = 0 := fun i ↦ by
    simp only [heatJetPoly, fullJetU1, fullJetU2, map_sub, map_add, pderiv_X_jet]; simp
  have hu0 : MvPolynomial.pderiv (FullJetVar.uDeriv 0) heatJetPoly = 0 := by
    have h0 : (0 : Fin 4 → ℕ) ≠ Pi.single 0 1 := by decide
    have hd : ∀ a : Fin 4, (0 : Fin 4 → ℕ) ≠ Pi.single a 1 + Pi.single a 1 := fun a h ↦ by
      have := congrFun h a; simp at this
    simp [heatJetPoly, fullJetU1, fullJetU2, h0.symm, (hd 1).symm, (hd 2).symm, (hd 3).symm]
  have hu1 : ∀ i : Fin 4, MvPolynomial.pderiv (FullJetVar.uDeriv (Pi.single i 1)) heatJetPoly =
      if i = 0 then 1 else 0 := fun i ↦ by
    have h1 := single_add_single_ne_single (1, 1) i
    have h2 := single_add_single_ne_single (2, 2) i
    have h3 := single_add_single_ne_single (3, 3) i
    have h0 : ((Pi.single 0 1 : Fin 4 → ℕ) = Pi.single i 1) ↔ i = 0 := by
      rw [funext_iff]; revert i; decide
    dsimp only at h1 h2 h3
    simp only [heatJetPoly, fullJetU1, fullJetU2, map_sub, map_add, pderiv_X_jet,
      FullJetVar.uDeriv.injEq, h0]
    simp only [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2,
      ite_eq_right_iff.mpr fun h ↦ absurd h h3, add_zero, sub_zero]
  have hu2 : ∀ a b : Fin 4,
      MvPolynomial.pderiv (FullJetVar.uDeriv (Pi.single a 1 + Pi.single b 1)) heatJetPoly =
      if (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then -1 else 0 := by
    intro a b
    have h0 : (Pi.single 0 1 : Fin 4 → ℕ) ≠ Pi.single a 1 + Pi.single b 1 :=
      (single_add_single_ne_single (a, b) 0).symm
    have hdiag (c : Fin 4) : (Pi.single c 1 + Pi.single c 1 : Fin 4 → ℕ) =
        Pi.single a 1 + Pi.single b 1 ↔ a = c ∧ b = c := by
      rw [eq_comm]; exact single_add_single_eq_diag (a, b) c
    simp only [heatJetPoly, fullJetU1, fullJetU2, map_sub, map_add, pderiv_X_jet,
      FullJetVar.uDeriv.injEq, h0, hdiag 1, hdiag 2, hdiag 3]
    fin_cases a <;> fin_cases b <;> simp
  have hs1 : (∑ i : Fin 4, pr1PolyCoeff X i *
      MvPolynomial.pderiv (FullJetVar.uDeriv (Pi.single i 1)) heatJetPoly) = pr1PolyCoeff X 0 := by
    simp [hu1]
  have hs2 : (∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 ≤ p.2),
      pr2PolyCoeff X p.1 p.2 *
        MvPolynomial.pderiv (FullJetVar.uDeriv (Pi.single p.1 1 + Pi.single p.2 1)) heatJetPoly) =
      -(pr2PolyCoeff X 1 1 + pr2PolyCoeff X 2 2 + pr2PolyCoeff X 3 3) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [hu2]
    rw [Fin.sum_univ_four]
    simp_rw [Fin.sum_univ_four]
    simp; ring
  simp only [hb, hu0, mul_zero, Finset.sum_const_zero, zero_add, add_zero, hs1, hs2,
    sub_eq_add_neg]

/-- Polynomial invariance factor `c_k ∈ ℝ[t, x, y, z]` such that
`pr^{(2)} X_k (u_t - Δu) = c_k (u_t - Δu)`. -/
@[expose]
def heatInvFactor (k : Fin 13) : MvPolynomial (Fin 4) ℝ :=
  let t : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 0
  let x : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 1
  let y : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 2
  let z : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 3
  match k with
  | 0 => -x | 1 => -y | 2 => -z | 9 => 1 | 11 => -2
  | 12 => -(MvPolynomial.C 14 * t + x ^ 2 + y ^ 2 + z ^ 2) | _ => 0

/-! ### Analytic Jet Evaluation and Smooth Invariance Theorems -/

/-- Convert a multi-index function `Fin 4 → ℕ` to `Fin 4 →₀ ℕ`. -/
@[expose]
def toMultiIdx (α : Fin 4 → ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm α

private theorem toMultiIdx_zero : toMultiIdx 0 = 0 := by
  ext i; simp [toMultiIdx]

private theorem toMultiIdx_single (i : Fin 4) :
    toMultiIdx (Pi.single i 1) = Finsupp.single i 1 := by
  ext j; by_cases h : j = i <;> simp [toMultiIdx, h]

private theorem toMultiIdx_add_single (α : Fin 4 → ℕ) (i : Fin 4) :
    toMultiIdx (α + Pi.single i 1) = toMultiIdx α + Finsupp.single i 1 := by
  ext j; by_cases h : j = i <;> simp [toMultiIdx, h]

/-- Evaluate a jet polynomial `P : MvPolynomial FullJetVar ℝ` along a function `u` at `x`. -/
@[expose]
def fullEvalJet (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (P : MvPolynomial FullJetVar ℝ) : ℝ :=
  MvPolynomial.eval
    (fun v ↦ match v with
      | FullJetVar.base i => x i
      | FullJetVar.uDeriv α => partialIter (toMultiIdx α) u x) P

@[simp]
theorem fullEvalJet_add (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (P Q : MvPolynomial FullJetVar ℝ) :
    fullEvalJet u x (P + Q) = fullEvalJet u x P + fullEvalJet u x Q := map_add ..

@[simp]
theorem fullEvalJet_sub (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (P Q : MvPolynomial FullJetVar ℝ) :
    fullEvalJet u x (P - Q) = fullEvalJet u x P - fullEvalJet u x Q := map_sub ..

@[simp]
theorem fullEvalJet_mul (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (P Q : MvPolynomial FullJetVar ℝ) :
    fullEvalJet u x (P * Q) = fullEvalJet u x P * fullEvalJet u x Q := map_mul ..

@[simp]
theorem fullEvalJet_sum {ι : Type*} (s : Finset ι) (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (P : ι → MvPolynomial FullJetVar ℝ) :
    fullEvalJet u x (∑ i ∈ s, P i) = ∑ i ∈ s, fullEvalJet u x (P i) := map_sum ..

@[simp]
theorem fullEvalJet_liftBase (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (p : MvPolynomial (Fin 4) ℝ) : fullEvalJet u x (fullLiftBase p) = MvPolynomial.eval x p := by
  rw [fullEvalJet, fullLiftBase, MvPolynomial.eval_rename]; rfl

@[simp]
theorem fullEvalJet_jetU0 (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    fullEvalJet u x fullJetU0 = u x := by
  simp [fullEvalJet, fullJetU0, toMultiIdx_zero]

@[simp]
theorem fullEvalJet_jetU1 (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    fullEvalJet u x (fullJetU1 i) = partialDir i u x := by
  simp [fullEvalJet, fullJetU1, toMultiIdx_single]

/-- Evaluating `fullJetU2 i j` along a `C^2` function `u` gives `partialDir j (partialDir i u)`. -/
theorem fullEvalJet_jetU2 {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (x : Fin 4 → ℝ)
    (i j : Fin 4) :
    fullEvalJet u x (fullJetU2 i j) = partialDir j (partialDir i u) x := by
  have hmi : toMultiIdx (Pi.single i 1 + Pi.single j 1) =
      Finsupp.single i 1 + Finsupp.single j 1 := by
    rw [toMultiIdx_add_single, toMultiIdx_single]
  have hval : partialIter (Finsupp.single i 1 + Finsupp.single j 1) u x =
      partialDir j (partialDir i u) x := by
    fin_cases i <;> fin_cases j <;>
      first
      | (simp [partialIter_def, Function.iterate_succ_apply']; done)
      | simpa [partialIter_def, Function.iterate_succ_apply'] using partialDir_comm_at hu _ _ x
  rw [fullEvalJet, fullJetU2, MvPolynomial.eval_X]; dsimp only; rw [hmi, hval]

private theorem contDiff_fullEvalJet {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (P : MvPolynomial FullJetVar ℝ) : ContDiff ℝ ∞ (fun y ↦ fullEvalJet u y P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [fullEvalJet] using contDiff_const
  | add P Q hP hQ => simpa [fullEvalJet] using hP.add hQ
  | mul_X P v hP =>
    simp only [fullEvalJet, map_mul, MvPolynomial.eval_X] at hP ⊢
    cases v with
    | base i => exact hP.mul (contDiff_apply ℝ (fun _ ↦ ℝ) i)
    | uDeriv α => exact hP.mul (contDiff_partialIter (toMultiIdx α) hu)

/-- Evaluating `fullTotalDeriv i P` along a smooth `u` agrees with `partialDir i` of
`fullEvalJet u · P`. -/
theorem fullEvalJet_fullTotalDeriv {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (i : Fin 4) (P : MvPolynomial FullJetVar ℝ) (x : Fin 4 → ℝ) :
    fullEvalJet u x (fullTotalDeriv i P) = partialDir i (fun y ↦ fullEvalJet u y P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [fullEvalJet, partialDir_const]
  | add P Q hP hQ =>
    have hPd := (contDiff_fullEvalJet hu P).differentiable (by simp) x
    have hQd := (contDiff_fullEvalJet hu Q).differentiable (by simp) x
    simp_rw [fullEvalJet_add]
    rw [map_add, fullEvalJet_add, hP, hQ, ← partialDir_fun_add hPd hQd i]
  | mul_X P v hP =>
    have hPd := (contDiff_fullEvalJet hu P).differentiable (by simp) x
    simp_rw [fullEvalJet_mul]
    cases v with
    | base j =>
      have hj : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y j) x := differentiableAt_apply j x
      have hPj : partialDir i (fun y : Fin 4 → ℝ ↦ y j) x = if j = i then 1 else 0 := by
        have hproj : (fun y : Fin 4 → ℝ ↦ y j) =
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) j) := by rfl
        rw [partialDir_def, hproj, ContinuousLinearMap.fderiv]; simp [Pi.single_apply, eq_comm]
      simp only [Derivation.leibniz, fullTotalDeriv_base, smul_eq_mul, fullEvalJet_add,
        fullEvalJet_mul, hP]
      have hX : fullEvalJet u x (MvPolynomial.X (FullJetVar.base j)) = x j := by simp [fullEvalJet]
      have hite : fullEvalJet u x (if j = i then (1 : MvPolynomial FullJetVar ℝ) else 0) =
          if j = i then 1 else 0 := by split_ifs <;> simp [fullEvalJet]
      have hmul : partialDir i (fun y ↦ fullEvalJet u y P * y j) x =
          fullEvalJet u x P * partialDir i (fun y : Fin 4 → ℝ ↦ y j) x +
            partialDir i (fun y ↦ fullEvalJet u y P) x * x j := partialDir_mul hPd hj i
      rw [hX, hite, ← hPj]
      have hmul' : partialDir i (fun y ↦ fullEvalJet u y P *
          fullEvalJet u y (MvPolynomial.X (FullJetVar.base j))) x =
          partialDir i (fun y ↦ fullEvalJet u y P * y j) x := by simp [fullEvalJet]
      rw [hmul', hmul]; ring
    | uDeriv α =>
      have hαd := (contDiff_partialIter (toMultiIdx α) hu).differentiable (by simp) x
      have hαp : partialDir i (partialIter (toMultiIdx α) u) x =
          partialIter (toMultiIdx (α + Pi.single i 1)) u x := by
        rw [partialDir_partialIter hu i (toMultiIdx α), toMultiIdx_add_single]
      simp only [Derivation.leibniz, fullTotalDeriv_uDeriv, smul_eq_mul, fullEvalJet_add,
        fullEvalJet_mul, hP]
      have hX1 : fullEvalJet u x (MvPolynomial.X (FullJetVar.uDeriv α)) =
          partialIter (toMultiIdx α) u x := by simp [fullEvalJet]
      have hX2 : fullEvalJet u x (MvPolynomial.X (FullJetVar.uDeriv (α + Pi.single i 1))) =
          partialIter (toMultiIdx (α + Pi.single i 1)) u x := by simp [fullEvalJet]
      have hmul : partialDir i (fun y ↦ fullEvalJet u y P * partialIter (toMultiIdx α) u y) x =
          fullEvalJet u x P * partialDir i (partialIter (toMultiIdx α) u) x +
            partialDir i (fun y ↦ fullEvalJet u y P) x * partialIter (toMultiIdx α) u x :=
        partialDir_mul hPd hαd i
      have hmul' : partialDir i (fun y ↦ fullEvalJet u y P *
          fullEvalJet u y (MvPolynomial.X (FullJetVar.uDeriv α))) x =
          partialDir i (fun y ↦ fullEvalJet u y P * partialIter (toMultiIdx α) u y) x := by
        simp [fullEvalJet]
      rw [hmul', hmul, hX1, hX2, ← hαp]; ring

/-- Bridge between `pr1PolyCoeff` and `pr1Coeff` for any `C^2` function `u`. -/
theorem fullEvalJet_pr1PolyCoeff (X : AffinePointVF) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (i : Fin 4) (x : Fin 4 → ℝ) :
    fullEvalJet u x (pr1PolyCoeff X i) = pr1Coeff (X : PointVectorField) u i x := by
  have hu1 : DifferentiableAt ℝ u x := (hu.differentiable (by norm_num)) x
  have hf1 : DifferentiableAt ℝ (fun y ↦ MvPolynomial.eval y X.f) x :=
    (contDiff_mvPolynomial_eval (m := ∞) X.f).differentiable (by simp) x
  rw [pr1PolyCoeff_eq, fullEvalJet_sub, fullEvalJet_add, fullEvalJet_mul, fullEvalJet_mul,
    fullEvalJet_sum, fullEvalJet_liftBase, fullEvalJet_liftBase, fullEvalJet_jetU0,
    fullEvalJet_jetU1]
  simp only [fullEvalJet_mul, fullEvalJet_jetU1, fullEvalJet_liftBase, pr1Coeff,
    AffinePointVF.toPointVectorField_η, AffinePointVF.toPointVectorField_ξ]
  rw [partialDir_mul hf1 hu1 i, congrFun (partialDir_eval_mvPolynomial i X.f) x]
  have hsum : ∑ j : Fin 4, partialDir j u x *
      partialDir i (fun y ↦ MvPolynomial.eval y (X.ξ j)) x =
      ∑ j : Fin 4, partialDir j u x * MvPolynomial.eval x (MvPolynomial.pderiv i (X.ξ j)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [congrFun (partialDir_eval_mvPolynomial i (X.ξ j)) x]
  rw [hsum]; ring

/-- Bridge between `pr2PolyCoeff` and `pr2Coeff` for any `C^2` function `u`. -/
theorem fullEvalJet_pr2PolyCoeff (X : AffinePointVF) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (i₁ i₂ : Fin 4) (x : Fin 4 → ℝ) :
    fullEvalJet u x (pr2PolyCoeff X i₁ i₂) = pr2Coeff (X : PointVectorField) u i₁ i₂ x := by
  have hu2 : DifferentiableAt ℝ u x := (hu.differentiable (by norm_num)) x
  have hdu : ∀ j, DifferentiableAt ℝ (partialDir j u) x := fun j ↦
    (contDiff_partialDir_of_le hu (by norm_num) j).differentiable one_ne_zero x
  have hpoly : ∀ p : MvPolynomial (Fin 4) ℝ,
      DifferentiableAt ℝ (fun y ↦ MvPolynomial.eval y p) x := fun p ↦
    (contDiff_mvPolynomial_eval (m := ∞) p).differentiable (by simp) x
  have hpr1_fun : pr1Coeff (X : PointVectorField) u i₁ =
      fun y ↦ (MvPolynomial.eval y (MvPolynomial.pderiv i₁ X.f) * u y +
        MvPolynomial.eval y X.f * partialDir i₁ u y) -
        ∑ j : Fin 4, partialDir j u y * MvPolynomial.eval y (MvPolynomial.pderiv i₁ (X.ξ j)) := by
    ext y; rw [← fullEvalJet_pr1PolyCoeff X hu i₁ y, pr1PolyCoeff_eq]; simp
  have hdiff_a : DifferentiableAt ℝ (fun y ↦ MvPolynomial.eval y (MvPolynomial.pderiv i₁ X.f) *
      u y + MvPolynomial.eval y X.f * partialDir i₁ u y) x :=
    ((hpoly _).fun_mul hu2).fun_add ((hpoly _).fun_mul (hdu i₁))
  have hdiff_b : DifferentiableAt ℝ (fun y ↦ ∑ j : Fin 4,
      partialDir j u y * MvPolynomial.eval y (MvPolynomial.pderiv i₁ (X.ξ j))) x :=
    DifferentiableAt.fun_sum fun j _ ↦ (hdu j).fun_mul (hpoly _)
  have hsum_d : partialDir i₂ (fun y ↦ ∑ j : Fin 4,
      partialDir j u y * MvPolynomial.eval y (MvPolynomial.pderiv i₁ (X.ξ j))) x =
      ∑ j : Fin 4, (partialDir i₂ (partialDir j u) x *
          MvPolynomial.eval x (MvPolynomial.pderiv i₁ (X.ξ j)) +
        partialDir j u x *
          MvPolynomial.eval x (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₁ (X.ξ j)))) := by
    rw [partialDir_sum Finset.univ i₂
      (fun j y ↦ partialDir j u y * MvPolynomial.eval y (MvPolynomial.pderiv i₁ (X.ξ j)))
      (fun j _ ↦ (hdu j).fun_mul (hpoly _))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialDir_mul (hdu j) (hpoly _) i₂,
      congrFun (partialDir_eval_mvPolynomial i₂ (MvPolynomial.pderiv i₁ (X.ξ j))) x]; ring
  rw [pr2PolyCoeff_eq, pr2Coeff, hpr1_fun, partialDir_fun_sub hdiff_a hdiff_b i₂,
    partialDir_fun_add ((hpoly _).fun_mul hu2) ((hpoly _).fun_mul (hdu i₁)) i₂,
    partialDir_mul (hpoly _) hu2 i₂, partialDir_mul (hpoly _) (hdu i₁) i₂,
    congrFun (partialDir_eval_mvPolynomial i₂ (MvPolynomial.pderiv i₁ X.f)) x,
    congrFun (partialDir_eval_mvPolynomial i₂ X.f) x, hsum_d]
  simp only [fullEvalJet_sub, fullEvalJet_add, fullEvalJet_mul, fullEvalJet_sum,
    fullEvalJet_liftBase, fullEvalJet_jetU0, fullEvalJet_jetU1, fullEvalJet_jetU2 hu x,
    AffinePointVF.toPointVectorField_ξ]
  have hsum2 : ∑ j : Fin 4, partialDir i₁ (partialDir j u) x *
      partialDir i₂ (fun y ↦ MvPolynomial.eval y (X.ξ j)) x =
      ∑ j : Fin 4, partialDir i₁ (partialDir j u) x *
        MvPolynomial.eval x (MvPolynomial.pderiv i₂ (X.ξ j)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [congrFun (partialDir_eval_mvPolynomial i₂ (X.ξ j)) x]
  rw [hsum2]; simp_rw [Finset.sum_add_distrib]; ring

private theorem pderiv_two (j : Fin 4) :
    MvPolynomial.pderiv j (2 : MvPolynomial (Fin 4) ℝ) = 0 := by
  change MvPolynomial.pderiv j ((2 : ℕ) : MvPolynomial (Fin 4) ℝ) = 0
  rw [← map_natCast MvPolynomial.C]; exact MvPolynomial.pderiv_C

private theorem eval_pderiv_ptGen_ξ_lt6 (k : Fin 13) (hk : k.val < 6) (i j : Fin 4)
    (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i ((ptGen k).ξ j)) =
      match k.val, i.val, j.val with
      | 0, 0, 1 => 2 | 1, 0, 2 => 2 | 2, 0, 3 => 2
      | 3, 2, 1 => 1 | 3, 1, 2 => -1 | 4, 3, 1 => 1 | 4, 1, 3 => -1 | _, _, _ => 0 := by
  fin_cases k
  all_goals first | exact absurd hk (by decide) | (fin_cases i <;> fin_cases j <;> simp [ptGen_def])

private theorem eval_pderiv_ptGen_ξ_6_11 (k : Fin 13) (hk1 : 6 ≤ k.val) (hk2 : k.val < 12)
    (i j : Fin 4) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i ((ptGen k).ξ j)) =
      match k.val, i.val, j.val with
      | 6, 3, 2 => 1 | 6, 2, 3 => -1
      | 11, 0, 0 => 2 | 11, 1, 1 => 1 | 11, 2, 2 => 1 | 11, 3, 3 => 1 | _, _, _ => 0 := by
  fin_cases k
  all_goals first | exact absurd hk1 (by decide) | exact absurd hk2 (by decide) |
    (fin_cases i <;> fin_cases j <;> simp [ptGen_def])

private theorem eval_pderiv_ptGen_ξ_12 (i j : Fin 4) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i ((ptGen 12).ξ j)) =
      match i.val, j.val with
      | 0, 0 => 8 * x 0 | 0, 1 => 4 * x 1 | 1, 1 => 4 * x 0
      | 0, 2 => 4 * x 2 | 2, 2 => 4 * x 0
      | 0, 3 => 4 * x 3 | 3, 3 => 4 * x 0 | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [ptGen_def] <;> ring

private theorem pderiv2_ptGen_ξ_ne12 {k : Fin 13} (hk : k ≠ 12) (i₁ i₂ j : Fin 4) :
    MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₁ ((ptGen k).ξ j)) = 0 := by
  fin_cases k
  all_goals first | exact absurd rfl hk | fin_cases j <;>
    simp [ptGen_def, Pi.single_apply, apply_ite (MvPolynomial.pderiv i₂)]

private theorem eval_pderiv2_ptGen_ξ_12 (i₁ i₂ j : Fin 4) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₁ ((ptGen 12).ξ j))) =
      match j.val, i₁.val, i₂.val with
      | 0, 0, 0 => 8 | 1, 0, 1 => 4 | 1, 1, 0 => 4
      | 2, 0, 2 => 4 | 2, 2, 0 => 4 | 3, 0, 3 => 4 | 3, 3, 0 => 4 | _, _, _ => 0 := by
  fin_cases j
  · fin_cases i₁ <;> fin_cases i₂ <;> simp [ptGen_def, pderiv_two]; norm_num
  all_goals (fin_cases i₁ <;> fin_cases i₂ <;> simp [ptGen_def])

private theorem eval_pderiv_ptGen_f_ne12 {k : Fin 13} (hk : k ≠ 12) (i : Fin 4) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i (ptGen k).f) =
      match k.val, i.val with
      | 0, 1 => -1 | 1, 2 => -1 | 2, 3 => -1 | _, _ => 0 := by
  fin_cases k
  all_goals first | exact absurd rfl hk | (fin_cases i <;> simp [ptGen_def])

private theorem eval_pderiv_ptGen_f_12 (i : Fin 4) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i (ptGen 12).f) =
      match i.val with
      | 0 => -6 | 1 => -2 * x 1 | 2 => -2 * x 2 | 3 => -2 * x 3 | _ => 0 := by
  fin_cases i <;> simp [ptGen_def]

private theorem pderiv2_ptGen_f_ne12 {k : Fin 13} (hk : k ≠ 12) (i₁ i₂ : Fin 4) :
    MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₁ (ptGen k).f) = 0 := by
  fin_cases k
  all_goals first | exact absurd rfl hk |
    simp [ptGen_def, Pi.single_apply, apply_ite (MvPolynomial.pderiv i₂)]

private theorem eval_pderiv2_ptGen_f_12 (i₁ i₂ : Fin 4) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i₂ (MvPolynomial.pderiv i₁ (ptGen 12).f)) =
      match i₁.val, i₂.val with
      | 1, 1 => -2 | 2, 2 => -2 | 3, 3 => -2 | _, _ => 0 := by
  fin_cases i₁ <;> fin_cases i₂ <;> simp [ptGen_def, pderiv_two]

private theorem eval_ptGen_f_simple (k : Fin 13) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (ptGen k).f =
      match k.val with
      | 0 => -x 1 | 1 => -x 2 | 2 => -x 3 | 9 => 1
      | 12 => -(6 * x 0 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) | _ => 0 := by
  fin_cases k <;> simp [ptGen_def]

private theorem eval_heatInvFactor (k : Fin 13) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (heatInvFactor k) =
      match k.val with
      | 0 => -x 1 | 1 => -x 2 | 2 => -x 3 | 9 => 1 | 11 => -2
      | 12 => -(14 * x 0 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) | _ => 0 := by
  fin_cases k <;> simp [heatInvFactor]

private theorem eval_fullLiftBase_eq (f : FullJetVar → ℝ) (p : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial.eval f (fullLiftBase p) =
      MvPolynomial.eval (fun i ↦ f (FullJetVar.base i)) p := by
  simp only [fullLiftBase, MvPolynomial.eval_rename]; rfl

private theorem fullJetU2_symm (a b : Fin 4) : fullJetU2 a b = fullJetU2 b a := by
  simp only [fullJetU2, add_comm]

private theorem fin4_val_0 : (0 : Fin 4).val = 0 := by rfl
private theorem fin4_val_1 : (1 : Fin 4).val = 1 := by rfl
private theorem fin4_val_2 : (2 : Fin 4).val = 2 := by rfl
private theorem fin4_val_3 : (3 : Fin 4).val = 3 := by rfl
private theorem fin13_val_12 : (12 : Fin 13).val = 12 := by rfl

private theorem pr2PolyApply_ptGen_lt6 (k : Fin 13) (hk : k.val < 6) (f : FullJetVar → ℝ) :
    MvPolynomial.eval f (pr1PolyCoeff (ptGen k) 0 -
      (pr2PolyCoeff (ptGen k) 1 1 + pr2PolyCoeff (ptGen k) 2 2 + pr2PolyCoeff (ptGen k) 3 3)) =
      MvPolynomial.eval f (fullLiftBase (heatInvFactor k) * heatJetPoly) := by
  have hk12 : k ≠ 12 := fun h ↦ by subst h; revert hk; decide
  fin_cases k
  all_goals first | exact absurd hk (by decide) |
    (simp only [pr1PolyCoeff_eq, pr2PolyCoeff_eq, heatJetPoly, map_sub, map_add, map_mul,
      eval_fullLiftBase_eq, eval_ptGen_f_simple, eval_pderiv_ptGen_f_ne12 hk12,
      pderiv2_ptGen_f_ne12 hk12, map_zero, zero_mul, eval_pderiv_ptGen_ξ_lt6 _ hk,
      pderiv2_ptGen_ξ_ne12 hk12, eval_heatInvFactor, Fin.sum_univ_four,
      fullJetU2_symm 2 1, fullJetU2_symm 3 1, fullJetU2_symm 3 2,
      fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3]; ring)

private theorem pr2PolyApply_ptGen_6_11 (k : Fin 13) (hk1 : 6 ≤ k.val) (hk2 : k.val < 12)
    (f : FullJetVar → ℝ) :
    MvPolynomial.eval f (pr1PolyCoeff (ptGen k) 0 -
      (pr2PolyCoeff (ptGen k) 1 1 + pr2PolyCoeff (ptGen k) 2 2 + pr2PolyCoeff (ptGen k) 3 3)) =
      MvPolynomial.eval f (fullLiftBase (heatInvFactor k) * heatJetPoly) := by
  have hk12 : k ≠ 12 := fun h ↦ by subst h; revert hk2; decide
  fin_cases k
  all_goals first | exact absurd hk1 (by decide) | exact absurd hk2 (by decide) |
    (simp only [pr1PolyCoeff_eq, pr2PolyCoeff_eq, heatJetPoly, map_sub, map_add, map_mul,
      eval_fullLiftBase_eq, eval_ptGen_f_simple, eval_pderiv_ptGen_f_ne12 hk12,
      pderiv2_ptGen_f_ne12 hk12, map_zero, zero_mul, eval_pderiv_ptGen_ξ_6_11 _ hk1 hk2,
      pderiv2_ptGen_ξ_ne12 hk12, eval_heatInvFactor, Fin.sum_univ_four,
      fullJetU2_symm 3 2, fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3]; ring)

private theorem pr2PolyApply_ptGen_12 (f : FullJetVar → ℝ) :
    MvPolynomial.eval f (pr1PolyCoeff (ptGen 12) 0 -
      (pr2PolyCoeff (ptGen 12) 1 1 + pr2PolyCoeff (ptGen 12) 2 2 + pr2PolyCoeff (ptGen 12) 3 3)) =
      MvPolynomial.eval f (fullLiftBase (heatInvFactor 12) * heatJetPoly) := by
  simp only [pr1PolyCoeff_eq, pr2PolyCoeff_eq, heatJetPoly, map_sub, map_add, map_mul,
    eval_fullLiftBase_eq, eval_ptGen_f_simple, eval_pderiv_ptGen_f_12, eval_pderiv2_ptGen_f_12,
    eval_pderiv_ptGen_ξ_12, eval_pderiv2_ptGen_ξ_12, eval_heatInvFactor, Fin.sum_univ_four,
    fin13_val_12, fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3]
  ring

/-- Polynomial Lie point symmetry invariance criterion for all 13 generators `ptGen k`. -/
theorem pr2PolyApply_ptGen_heatJetPoly (k : Fin 13) :
    pr2PolyApply (ptGen k) heatJetPoly = fullLiftBase (heatInvFactor k) * heatJetPoly := by
  rw [pr2PolyApply_heatJetPoly]
  refine MvPolynomial.funext fun f ↦ ?_
  by_cases hk1 : k.val < 6
  · exact pr2PolyApply_ptGen_lt6 k hk1 f
  · by_cases hk2 : k.val < 12
    · exact pr2PolyApply_ptGen_6_11 k (by omega) hk2 f
    · have hk12 : k = 12 := Fin.ext (by omega)
      subst hk12; exact pr2PolyApply_ptGen_12 f

/-- Explicit identity for `pr2HeatResidual` on all 13 point symmetry generators. -/
theorem pr2HeatResidual_ptGen (k : Fin 13) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (x : Fin 4 → ℝ) :
    pr2HeatResidual (ptGen k : PointVectorField) u x =
      MvPolynomial.eval x (heatInvFactor k) * heatResidual u x := by
  have h1 := congrArg (fullEvalJet u x) (pr2PolyApply_ptGen_heatJetPoly k)
  rw [pr2PolyApply_heatJetPoly, fullEvalJet_sub, fullEvalJet_add, fullEvalJet_add, fullEvalJet_mul,
    fullEvalJet_liftBase, fullEvalJet_pr1PolyCoeff (ptGen k) hu 0 x,
    fullEvalJet_pr2PolyCoeff (ptGen k) hu 1 1 x, fullEvalJet_pr2PolyCoeff (ptGen k) hu 2 2 x,
    fullEvalJet_pr2PolyCoeff (ptGen k) hu 3 3 x] at h1
  have hheat : fullEvalJet u x heatJetPoly = heatResidual u x := by
    simp only [heatJetPoly, heatResidual, fullEvalJet_sub, fullEvalJet_add, fullEvalJet_jetU1,
      fullEvalJet_jetU2 hu x 1 1, fullEvalJet_jetU2 hu x 2 2, fullEvalJet_jetU2 hu x 3 3]
  rwa [hheat] at h1

/-- Lie point symmetry invariance criterion for every generator `ptGen k` (`k : Fin 13`):
its 2nd prolongation applied to `u_t - (u_{xx} + u_{yy} + u_{zz})` vanishes whenever `u` solves
`u_t = u_{xx} + u_{yy} + u_{zz}`. -/
theorem ptGen_invariance (k : Fin 13) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    {x : Fin 4 → ℝ} (hsol : IsHeatSolAt u x) :
    pr2HeatResidual (ptGen k : PointVectorField) u x = 0 := by
  rw [pr2HeatResidual_ptGen k hu x, hsol, mul_zero]

/-- For `X_{14}(f) = f(t, x, y, z) ∂_u`, the second prolongation applied to the diffusion operator
equals the diffusion residual of `f`. -/
theorem pr2HeatResidual_ptGenInf {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    pr2HeatResidual (ptGenInf f hf) u x = heatResidual f x := by
  have hpr1 (i : Fin 4) : pr1Coeff (ptGenInf f hf) u i = partialDir i f := funext fun y ↦ by
    simp [pr1Coeff, partialDir_const]
  have hpr2 (i₁ i₂ : Fin 4) (y : Fin 4 → ℝ) :
      pr2Coeff (ptGenInf f hf) u i₁ i₂ y = partialDir i₂ (partialDir i₁ f) y := by
    simp [pr2Coeff, hpr1, partialDir_const]
  simp [pr2HeatResidual, heatResidual, hpr1, hpr2]

/-- Lie point symmetry invariance criterion for `X_{14}(f)`: whenever `f` solves
`f_t = f_{xx} + f_{yy} + f_{zz}`, the second prolongation of `ptGenInf f hf` annihilates the
diffusion operator for every `u`. -/
theorem ptGenInf_invariance {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (u : (Fin 4 → ℝ) → ℝ) {x : Fin 4 → ℝ} (hfsol : IsHeatSolAt f x) :
    pr2HeatResidual (ptGenInf f hf) u x = 0 := by
  rw [pr2HeatResidual_ptGenInf hf u x, hfsol]

/-! ### Benchmark Heat Solution Sanity Check -/

/-- Benchmark non-constant polynomial solution `u(t, x, y, z) = x^2 + 2t` of the (3+1)-D diffusion
equation, witnessing joint satisfiability of `ContDiff ℝ ∞` and `IsHeatSol`. -/
@[expose]
def quadHeatSol (x : Fin 4 → ℝ) : ℝ := x 1 ^ 2 + 2 * x 0

/-- Smoothness of `quadHeatSol`. -/
theorem contDiff_quadHeatSol : ContDiff ℝ ∞ quadHeatSol :=
  ((contDiff_apply ℝ (fun _ ↦ ℝ) 1).pow 2).add
    (contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) 0))

/-- `quadHeatSol` is a global solution of the (3+1)-D diffusion equation. -/
theorem isHeatSol_quadHeatSol : IsHeatSol quadHeatSol := by
  intro x
  let p : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 1 ^ 2 + MvPolynomial.C 2 * MvPolynomial.X 0
  have hmv : quadHeatSol = fun y ↦ MvPolynomial.eval y p := by ext y; simp [quadHeatSol, p]
  have hpart (i : Fin 4) (y : Fin 4 → ℝ) :
      partialDir i quadHeatSol y = MvPolynomial.eval y (MvPolynomial.pderiv i p) := by
    rw [hmv, congrFun (partialDir_eval_mvPolynomial i p) y]
  have h0 : partialDir 0 quadHeatSol x = 2 := by rw [hpart 0 x]; simp [p]
  have h1 : partialDir 1 (partialDir 1 quadHeatSol) x = 2 := by
    have hf : partialDir 1 quadHeatSol =
        fun y ↦ MvPolynomial.eval y (MvPolynomial.C 2 * MvPolynomial.X 1) := by
      ext y; rw [hpart 1 y]; simp [p]
    rw [hf, congrFun (partialDir_eval_mvPolynomial 1 _) x]; simp
  have h2 : partialDir 2 (partialDir 2 quadHeatSol) x = 0 := by
    have hf : partialDir 2 quadHeatSol = fun _ ↦ 0 := by ext y; rw [hpart 2 y]; simp [p]
    rw [hf, partialDir_const]
  have h3 : partialDir 3 (partialDir 3 quadHeatSol) x = 0 := by
    have hf : partialDir 3 quadHeatSol = fun _ ↦ 0 := by ext y; rw [hpart 3 y]; simp [p]
    rw [hf, partialDir_const]
  rw [IsHeatSolAt, heatResidual, h0, h1, h2, h3]; ring

/-- `quadHeatSol` satisfies `IsHeatSolution` (`ContDiff ℝ ∞` and
`evalWeylOp heatOp quadHeatSol = 0`). -/
theorem isHeatSolution_quadHeatSol : IsHeatSolution quadHeatSol :=
  (isHeatSolution_iff_isHeatSol quadHeatSol).mpr ⟨contDiff_quadHeatSol, isHeatSol_quadHeatSol⟩

end

end Papers.arxiv_1712_02117
