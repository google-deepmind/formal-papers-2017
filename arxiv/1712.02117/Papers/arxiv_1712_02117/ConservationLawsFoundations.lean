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

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_1712_02117.ProlongationInvariance

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Adjugate

/-!
# Foundations of Conservation Laws, Differential Forms, and Prolongation Actions

Formalizes Section 1 of Bashingwa–Kara (`arXiv:1712.02117v1`), lines 170–207, in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`): conserved vectors, total
divergence, differential ideal & multipliers, triviality and equivalence (Definitions 1.2–1.5),
conserved `(n - 1)`-forms and Proposition 1.2, Piola identity, arbitrary-order Lie–Bäcklund
prolongation, infinitesimal flux transformation, Theorem 1.2, and the repaired Kara–Mahomed
invariance-preservation theorem (Theorem 1.1).

## Main declarations

* `JetFlux`, `SmoothFlux`, `totalDiv`, `smoothDiv`, `IsHeatConservedVec`, `HasHeatMultiplier`,
  `fullTotalIter`, `heatDiffIdeal`, `IsHeatDiffIdealFlux`, `IsNullDivFlux`, `IsTrivialJetFlux`,
  `IsEquivConservedVec`: conserved vectors, differential ideal, and both kinds of triviality.
* `conservedForm`, `conservedForm_pullback_eq_iff`, `jacMatrix`, `piola_identity`,
  `pullbackSmoothFlux`, `C2Diffeo`, `transformSmoothFlux`, `smoothDiv_transformSmoothFlux`,
  `PointDiffeo`, `IsJetFluxTransform`, `IsGEquivFlux`: conserved forms, Piola identity, smooth
  pullback law, and `G`-equivalence.
* `LieBacklundOp`, `AffinePointVF.toLieBacklund`, `prolongChar`, `prolongCoeffLB`, `prolongDerivLB`,
  `fullTotalDeriv_prolongDerivLB`, `prolongDerivLB_bracket`: arbitrary-order Lie–Bäcklund
  prolongations and Lie algebra structure.
* `transformFlux`, `assocAction`, `IsAssociatedOp`, `IsAssociatedModTrivial`, `IsSymmetryLB`,
  `theorem_1_2_invariance_iff_assocAction`, `assocAction_commutator`, `theorem_1_1_repaired`,
  `theorem_1_1_repaired_mod_trivial`, `heatMassFlux`, `isSymmetryLB_uxx`: infinitesimal flux
  transformation, association theorem, Kara–Mahomed repair, and intended-domain benchmarks.

## Source correspondence

* `main.tex` (`arXiv:1712.02117v1`), Section 1 (Definitions
  1.2–1.5, Proposition 1.2, Theorems 1.1–1.2, lines 170–207) and Section 4 (lines 1819–1858).

## Formalization notes

* Theorem 1.1 (`main.tex`, line 195) prints that `[X, Y] = b Y` with `Y` associated to `T` makes
  `transformFlux X T` trivial; `theorem_1_1_repaired` and `theorem_1_1_repaired_mod_trivial` prove
  instead that `Y` remains associated with `transformFlux X T` (see `Errata.lean` for
  counterexamples).
-/

public section

namespace Papers.arxiv_1712_02117

noncomputable section

open scoped ContDiff Matrix

private theorem fullLiftBase_eq (p : MvPolynomial (Fin 4) ℝ) :
    fullLiftBase p = MvPolynomial.rename FullJetVar.base p := by rfl
private theorem fullJetU0_eq : fullJetU0 = MvPolynomial.X (FullJetVar.uDeriv 0) := by rfl
private theorem fullJetU1_eq (i : Fin 4) :
    fullJetU1 i = MvPolynomial.X (FullJetVar.uDeriv (Pi.single i 1)) := by rfl
private theorem fullJetU2_eq (i₁ i₂ : Fin 4) :
    fullJetU2 i₁ i₂ = MvPolynomial.X (FullJetVar.uDeriv (Pi.single i₁ 1 + Pi.single i₂ 1)) := by rfl
private theorem heatJetPoly_eq :
    heatJetPoly = fullJetU1 0 - (fullJetU2 1 1 + fullJetU2 2 2 + fullJetU2 3 3) := by rfl
private theorem prPolyCoeffStep_eq (X : AffinePointVF) (α : Fin 4 → ℕ)
    (ζα : MvPolynomial FullJetVar ℝ) (is : Fin 4) :
    prPolyCoeffStep X α ζα is = fullTotalDeriv is ζα -
      ∑ j : Fin 4, MvPolynomial.X (FullJetVar.uDeriv (α + Pi.single j 1)) *
        fullTotalDeriv is (fullLiftBase (X.ξ j)) := by rfl
private theorem heatResidual_eq (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    heatResidual u x = partialDir 0 u x -
      (partialDir 1 (partialDir 1 u) x +
        partialDir 2 (partialDir 2 u) x + partialDir 3 (partialDir 3 u) x) := by rfl
private theorem toMultiIdx_apply (α : Fin 4 → ℕ) (i : Fin 4) : toMultiIdx α i = α i := by rfl

private theorem fin4_idx_zero {β : Fin 4 → ℕ} (h : (∑ m : Fin 4, β m) = 0) : β = 0 :=
  funext fun m ↦ by
    have hm := Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
    simp only [Pi.zero_apply]; omega

private theorem fin4_idx_decomp {β : Fin 4 → ℕ} {n : ℕ} (h : (∑ m : Fin 4, β m) = n + 1) :
    ∃ (i : Fin 4) (γ : Fin 4 → ℕ), β = γ + Pi.single i 1 ∧ (∑ m : Fin 4, γ m) = n := by
  have hex : ∃ i : Fin 4, 0 < β i := by
    by_contra hnone; push Not at hnone
    have hz : (∑ m : Fin 4, β m) = 0 := Finset.sum_eq_zero fun m _ ↦ Nat.le_zero.mp (hnone m)
    omega
  rcases hex with ⟨i, hi⟩
  refine ⟨i, fun m ↦ if m = i then β i - 1 else β m, funext fun m ↦ ?_, ?_⟩
  · by_cases hm : m = i <;> simp [hm]; omega
  · have hs1 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ i)
    have hs2 := Finset.add_sum_erase Finset.univ
      (fun m ↦ if m = i then β i - 1 else β m) (Finset.mem_univ i)
    have hc : (∑ m ∈ Finset.univ.erase i, if m = i then β i - 1 else β m) =
        ∑ m ∈ Finset.univ.erase i, β m :=
      Finset.sum_congr rfl fun m hm ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hm).1
    simp only [ite_true, hc] at hs2
    exact hs2.symm.trans (by omega)

/-! ### 1. Conserved Vectors, Total Divergence, and Differential Ideal -/

/-- Formal `(3+1)`-dimensional jet flux tuple `T = (T^0, T^1, T^2, T^3)`. -/
abbrev JetFlux : Type := Fin 4 → MvPolynomial FullJetVar ℝ

/-- Smooth `n`-dimensional vector flux field `T = (T^0, ..., T^{n-1})`. -/
abbrev SmoothFlux (n : ℕ) : Type := Fin n → (Fin n → ℝ) → ℝ

/-- Formal total divergence `Div T = ∑ i, D_i T^i` in `MvPolynomial FullJetVar ℝ`. -/
@[expose]
def totalDiv (T : JetFlux) : MvPolynomial FullJetVar ℝ := ∑ i : Fin 4, fullTotalDeriv i (T i)

@[simp] theorem totalDiv_zero : totalDiv 0 = 0 := by simp [totalDiv]
@[simp] theorem totalDiv_add (T₁ T₂ : JetFlux) :
    totalDiv (T₁ + T₂) = totalDiv T₁ + totalDiv T₂ := by simp [totalDiv, Finset.sum_add_distrib]
@[simp] theorem totalDiv_neg (T : JetFlux) : totalDiv (-T) = -totalDiv T := by
  simp [totalDiv, Finset.sum_neg_distrib]
@[simp] theorem totalDiv_smul (c : ℝ) (T : JetFlux) : totalDiv (c • T) = c • totalDiv T := by
  simp [totalDiv, Finset.smul_sum]

/-- Smooth pointwise divergence `∑ i, ∂_i T^i(x)` for `T : SmoothFlux n`. -/
@[expose] def smoothDiv {n : ℕ} (T : SmoothFlux n) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (T i) x (Pi.single i 1)

/-- Evaluating `totalDiv T` along a smooth `u` agrees with taking `partialDir` of each component. -/
theorem fullEvalJet_totalDiv (T : JetFlux) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : Fin 4 → ℝ) :
    fullEvalJet u x (totalDiv T) = ∑ i : Fin 4, partialDir i (fun y ↦ fullEvalJet u y (T i)) x := by
  simp only [totalDiv, fullEvalJet_sum]
  exact Finset.sum_congr rfl fun i _ ↦ fullEvalJet_fullTotalDeriv hu i (T i) x

/-- `T` is a conserved vector for the `(3+1)`-dimensional diffusion equation when its evaluated
total divergence vanishes along every smooth heat solution (`(3+1)`-D heat-equation specialization
of Definition 1.2, `main.tex:170-172`). -/
@[expose] def IsHeatConservedVec (T : JetFlux) : Prop :=
  ∀ u : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ u → IsHeatSol u → ∀ x, fullEvalJet u x (totalDiv T) = 0

/-- Characteristic multiplier condition `totalDiv T = M * heatJetPoly`. -/
@[expose] def HasHeatMultiplier (T : JetFlux) (M : MvPolynomial FullJetVar ℝ) : Prop :=
  totalDiv T = M * heatJetPoly

/-- Iterated formal total derivative `D^α P` along a multi-index `α : Fin 4 → ℕ`. -/
@[expose]
def fullTotalIter (α : Fin 4 → ℕ) (P : MvPolynomial FullJetVar ℝ) : MvPolynomial FullJetVar ℝ :=
  (fullTotalDeriv 0)^[α 0] ((fullTotalDeriv 1)^[α 1]
    ((fullTotalDeriv 2)^[α 2] ((fullTotalDeriv 3)^[α 3] P)))

@[simp] theorem fullTotalIter_zero (P : MvPolynomial FullJetVar ℝ) : fullTotalIter 0 P = P := by
  simp [fullTotalIter]

private theorem fullTotalDeriv_iter_comm (i j : Fin 4) (d : ℕ) (P : MvPolynomial FullJetVar ℝ) :
    fullTotalDeriv i ((fullTotalDeriv j)^[d] P) = (fullTotalDeriv j)^[d] (fullTotalDeriv i P) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fullTotalDeriv_comm, ih]

@[simp] theorem fullTotalDeriv_fullTotalIter (i : Fin 4) (α : Fin 4 → ℕ)
    (P : MvPolynomial FullJetVar ℝ) :
    fullTotalDeriv i (fullTotalIter α P) = fullTotalIter (α + Pi.single i 1) P := by
  fin_cases i
  · change fullTotalDeriv 0 _ = _; simp [fullTotalIter, Function.iterate_succ_apply']
  · change fullTotalDeriv 1 (fullTotalIter α P) = fullTotalIter (α + Pi.single 1 1) P
    dsimp only [fullTotalIter]
    rw [fullTotalDeriv_iter_comm 1 0, ← Function.iterate_succ_apply' (fullTotalDeriv 1)]
    simp [add_comm]
  · change fullTotalDeriv 2 (fullTotalIter α P) = fullTotalIter (α + Pi.single 2 1) P
    dsimp only [fullTotalIter]
    rw [fullTotalDeriv_iter_comm 2 0, fullTotalDeriv_iter_comm 2 1,
      ← Function.iterate_succ_apply' (fullTotalDeriv 2)]; simp [add_comm]
  · change fullTotalDeriv 3 (fullTotalIter α P) = fullTotalIter (α + Pi.single 3 1) P
    dsimp only [fullTotalIter]
    rw [fullTotalDeriv_iter_comm 3 0, fullTotalDeriv_iter_comm 3 1, fullTotalDeriv_iter_comm 3 2,
      ← Function.iterate_succ_apply' (fullTotalDeriv 3)]; simp [add_comm]

private theorem fullTotalDeriv_iter_linear (i : Fin 4) (d : ℕ) :
    (∀ P Q, (fullTotalDeriv i)^[d] (P + Q) =
      (fullTotalDeriv i)^[d] P + (fullTotalDeriv i)^[d] Q) ∧
    (∀ c : ℝ, ∀ P, (fullTotalDeriv i)^[d] (c • P) = c • (fullTotalDeriv i)^[d] P) ∧
    (fullTotalDeriv i)^[d] 0 = 0 := by
  induction d with
  | zero => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩
  | succ d ih =>
    refine ⟨fun P Q ↦ ?_, fun c P ↦ ?_, ?_⟩ <;>
      simp only [Function.iterate_succ_apply', ih.1, ih.2.1, ih.2.2, map_add, Derivation.map_smul,
        map_zero]

@[simp] theorem fullTotalIter_zero_right (α : Fin 4 → ℕ) : fullTotalIter α 0 = 0 := by
  simp [fullTotalIter, (fullTotalDeriv_iter_linear _ _).2.2]
/-- Additivity of iterated total differentiation `fullTotalIter`. -/
theorem fullTotalIter_add (α : Fin 4 → ℕ) (P Q : MvPolynomial FullJetVar ℝ) :
    fullTotalIter α (P + Q) = fullTotalIter α P + fullTotalIter α Q := by
  simp [fullTotalIter, (fullTotalDeriv_iter_linear _ _).1]
/-- Scalar homogeneity of `fullTotalIter`. -/
theorem fullTotalIter_smul (α : Fin 4 → ℕ) (c : ℝ) (P : MvPolynomial FullJetVar ℝ) :
    fullTotalIter α (c • P) = c • fullTotalIter α P := by
  simp [fullTotalIter, (fullTotalDeriv_iter_linear _ _).2.1]
/-- Subtraction compatibility of `fullTotalIter`. -/
theorem fullTotalIter_sub (α : Fin 4 → ℕ) (P Q : MvPolynomial FullJetVar ℝ) :
    fullTotalIter α (P - Q) = fullTotalIter α P - fullTotalIter α Q := by
  rw [sub_eq_add_neg, fullTotalIter_add, ← neg_one_smul ℝ Q, fullTotalIter_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- Evaluating `fullTotalIter α P` on a smooth function `u` agrees with `partialIter`. -/
theorem fullEvalJet_fullTotalIter {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (α : Fin 4 → ℕ) (P : MvPolynomial FullJetVar ℝ) (x : Fin 4 → ℝ) :
    fullEvalJet u x (fullTotalIter α P) =
      partialIter (toMultiIdx α) (fun y ↦ fullEvalJet u y P) x := by
  have hiter (i : Fin 4) (d : ℕ) (Q : MvPolynomial FullJetVar ℝ) :
      (fun y ↦ fullEvalJet u y ((fullTotalDeriv i)^[d] Q)) =
        (partialDir i)^[d] (fun y ↦ fullEvalJet u y Q) := by
    induction d with
    | zero => rfl
    | succ d ih =>
      ext y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        fullEvalJet_fullTotalDeriv hu, ih]
  rw [partialIter_def, fullTotalIter]; simp_rw [toMultiIdx_apply]
  have h3 := hiter 3 (α 3) P
  have h2 := hiter 2 (α 2) ((fullTotalDeriv 3)^[α 3] P)
  have h1 := hiter 1 (α 1) ((fullTotalDeriv 2)^[α 2] ((fullTotalDeriv 3)^[α 3] P))
  have h0 := hiter 0 (α 0) ((fullTotalDeriv 1)^[α 1]
    ((fullTotalDeriv 2)^[α 2] ((fullTotalDeriv 3)^[α 3] P)))
  rw [h3] at h2; rw [h2] at h1; rw [h1] at h0; exact congrFun h0 x

/-- Differential ideal in `MvPolynomial FullJetVar ℝ` generated by `heatJetPoly` and its total
derivatives. -/
@[expose] def heatDiffIdeal : Ideal (MvPolynomial FullJetVar ℝ) :=
  Ideal.span (Set.range fun α : Fin 4 → ℕ ↦ fullTotalIter α heatJetPoly)

/-- The heat equation jet polynomial belongs to `heatDiffIdeal`. -/
theorem heatJetPoly_mem_heatDiffIdeal : heatJetPoly ∈ heatDiffIdeal :=
  Ideal.subset_span ⟨0, fullTotalIter_zero _⟩

/-- `heatDiffIdeal` is closed under all formal total derivatives `fullTotalDeriv i`. -/
theorem fullTotalDeriv_mem_heatDiffIdeal {P : MvPolynomial FullJetVar ℝ}
    (hP : P ∈ heatDiffIdeal) (i : Fin 4) : fullTotalDeriv i P ∈ heatDiffIdeal := by
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
    simpa [map_add] using Ideal.add_mem _ ha hb) (fun r a ha hia ↦ ?_) hP
  · rintro _ ⟨α, rfl⟩; rw [fullTotalDeriv_fullTotalIter]; exact Ideal.subset_span ⟨_, rfl⟩
  · change fullTotalDeriv i (r * a) ∈ heatDiffIdeal
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hia) (Ideal.mul_mem_right _ _ ha)

/-- Every element of `heatDiffIdeal` vanishes when evaluated along a smooth heat solution. -/
theorem fullEvalJet_eq_zero_of_mem_heatDiffIdeal {P : MvPolynomial FullJetVar ℝ}
    (hP : P ∈ heatDiffIdeal) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hsol : IsHeatSol u) (x : Fin 4 → ℝ) : fullEvalJet u x P = 0 := by
  revert x
  refine Submodule.span_induction ?_
    (fun x ↦ by rw [← sub_self (0 : MvPolynomial FullJetVar ℝ), fullEvalJet_sub, sub_self])
    (fun a b _ _ ha hb x ↦ by simp [ha x, hb x]) (fun r a _ ha x ↦ ?_) hP
  · rintro _ ⟨α, rfl⟩ x
    rw [fullEvalJet_fullTotalIter hu α heatJetPoly x]
    have hheat : (fun y ↦ fullEvalJet u y heatJetPoly) = 0 := funext fun y ↦ by
      simp only [heatJetPoly_eq, fullEvalJet_sub, fullEvalJet_add, fullEvalJet_jetU1,
        fullEvalJet_jetU2 (hu.of_le (by simp)) y 1 1,
        fullEvalJet_jetU2 (hu.of_le (by simp)) y 2 2,
        fullEvalJet_jetU2 (hu.of_le (by simp)) y 3 3, ← heatResidual_eq]
      exact hsol y
    have hz : partialIter (toMultiIdx α) (0 : (Fin 4 → ℝ) → ℝ) = 0 := by
      simpa using partialIter_smul_right contDiff_zero_fun 0 (toMultiIdx α)
    rw [hheat, hz]; rfl
  · change fullEvalJet u x (r * a) = 0; rw [fullEvalJet_mul, ha x, mul_zero]

/-- A jet flux whose total divergence lies in `heatDiffIdeal` is a conserved vector. -/
theorem isHeatConservedVec_of_totalDiv_mem_heatDiffIdeal {T : JetFlux}
    (hT : totalDiv T ∈ heatDiffIdeal) : IsHeatConservedVec T :=
  fun _ hu hsol x ↦ fullEvalJet_eq_zero_of_mem_heatDiffIdeal hT hu hsol x

/-- A jet flux admitting a multiplier `M` (`totalDiv T = M * heatJetPoly`) is conserved. -/
theorem isHeatConservedVec_of_hasHeatMultiplier {T : JetFlux} {M : MvPolynomial FullJetVar ℝ}
    (hM : HasHeatMultiplier T M) : IsHeatConservedVec T :=
  isHeatConservedVec_of_totalDiv_mem_heatDiffIdeal <| by
    rw [hM]; exact Ideal.mul_mem_left _ M heatJetPoly_mem_heatDiffIdeal

/-- Trivial conserved vector of the first kind (`S i ∈ heatDiffIdeal`). -/
@[expose] def IsHeatDiffIdealFlux (S : JetFlux) : Prop := ∀ i : Fin 4, S i ∈ heatDiffIdeal

/-- Trivial conserved vector of the second kind (`totalDiv S = 0`). -/
@[expose] def IsNullDivFlux (S : JetFlux) : Prop := totalDiv S = 0

/-- Trivial conserved vector: sum of first-kind and second-kind trivial fluxes. -/
@[expose] def IsTrivialJetFlux (S : JetFlux) : Prop :=
  ∃ S₁ S₂ : JetFlux, S = S₁ + S₂ ∧ IsHeatDiffIdealFlux S₁ ∧ IsNullDivFlux S₂

/-- A trivial flux of the first kind is trivial. -/
theorem isTrivialJetFlux_of_heatDiffIdeal {S : JetFlux} (hS : IsHeatDiffIdealFlux S) :
    IsTrivialJetFlux S := ⟨S, 0, (add_zero S).symm, hS, totalDiv_zero⟩
/-- A null-divergence flux is trivial. -/
theorem isTrivialJetFlux_of_nullDiv {S : JetFlux} (hS : IsNullDivFlux S) : IsTrivialJetFlux S :=
  ⟨0, S, (zero_add S).symm, fun _ ↦ Ideal.zero_mem _, hS⟩
/-- The zero flux is trivial. -/
theorem isTrivialJetFlux_zero : IsTrivialJetFlux 0 := isTrivialJetFlux_of_nullDiv totalDiv_zero

/-- Sum of two trivial fluxes is trivial. -/
theorem isTrivialJetFlux_add {S T : JetFlux} (hS : IsTrivialJetFlux S)
    (hT : IsTrivialJetFlux T) : IsTrivialJetFlux (S + T) := by
  rcases hS with ⟨S₁, S₂, rfl, hS₁, hS₂⟩; rcases hT with ⟨T₁, T₂, rfl, hT₁, hT₂⟩
  exact ⟨S₁ + T₁, S₂ + T₂, add_add_add_comm S₁ S₂ T₁ T₂,
    fun i ↦ Ideal.add_mem _ (hS₁ i) (hT₁ i),
    by rw [IsNullDivFlux, totalDiv_add, hS₂, hT₂, add_zero]⟩

/-- Negation of a trivial flux is trivial. -/
theorem isTrivialJetFlux_neg {S : JetFlux} (hS : IsTrivialJetFlux S) : IsTrivialJetFlux (-S) := by
  rcases hS with ⟨S₁, S₂, rfl, hS₁, hS₂⟩
  exact ⟨-S₁, -S₂, neg_add S₁ S₂, fun i ↦ Submodule.neg_mem _ (hS₁ i),
    by rw [IsNullDivFlux, totalDiv_neg, hS₂, neg_zero]⟩

/-- Scalar multiple of a trivial flux is trivial. -/
theorem isTrivialJetFlux_smul (c : ℝ) {S : JetFlux} (hS : IsTrivialJetFlux S) :
    IsTrivialJetFlux (c • S) := by
  rcases hS with ⟨S₁, S₂, rfl, hS₁, hS₂⟩
  refine ⟨c • S₁, c • S₂, smul_add c S₁ S₂, fun i ↦ ?_,
    by rw [IsNullDivFlux, totalDiv_smul, hS₂, smul_zero]⟩
  simpa [Algebra.smul_def] using Ideal.mul_mem_left _ _ (hS₁ i)

/-- Every trivial flux is a conserved vector for the diffusion equation. -/
theorem isHeatConservedVec_of_isTrivialJetFlux {S : JetFlux} (hS : IsTrivialJetFlux S) :
    IsHeatConservedVec S := by
  rcases hS with ⟨S₁, S₂, rfl, hS₁, hS₂⟩
  refine isHeatConservedVec_of_totalDiv_mem_heatDiffIdeal ?_
  rw [totalDiv_add, hS₂, add_zero]
  exact Submodule.sum_mem _ fun i _ ↦ fullTotalDeriv_mem_heatDiffIdeal (hS₁ i) i

/-- Two conserved vectors `T₁` and `T₂` are equivalent if their difference `T₁ - T₂` is trivial
(`(3+1)`-D heat-equation specialization of Definition 1.4, `main.tex:178`). -/
@[expose] def IsEquivConservedVec (T₁ T₂ : JetFlux) : Prop := IsTrivialJetFlux (T₁ - T₂)

/-- Equivalence relation witness for `IsEquivConservedVec`. -/
theorem equivalence_isEquivConservedVec : Equivalence IsEquivConservedVec where
  refl T := by simpa [IsEquivConservedVec] using isTrivialJetFlux_zero
  symm {T₁ T₂} h := by simpa [IsEquivConservedVec, neg_sub] using isTrivialJetFlux_neg h
  trans {T₁ T₂ T₃} h₁ h₂ := by
    simpa [IsEquivConservedVec, sub_add_sub_cancel] using isTrivialJetFlux_add h₁ h₂

/-! ### 2. Conserved `(n-1)`-Forms, Pullback, and Piola Identity -/

/-- Conserved `n`-form `T ⌟ (dx_0 ∧ ... ∧ dx_n)` on `Fin (n + 1) → ℝ`
(Definition 1.3, `main.tex:175-176`). -/
@[expose] def conservedForm {n : ℕ} (T : Fin (n + 1) → ℝ) :
    AlternatingMap ℝ (Fin (n + 1) → ℝ) ℝ (Fin n) :=
  (Matrix.detRowAlternating : (Fin (n + 1) → ℝ) [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ).curryLeft T

/-- `conservedForm` bundled as an `ℝ`-linear map. -/
@[expose] def conservedFormLM {n : ℕ} :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] AlternatingMap ℝ (Fin (n + 1) → ℝ) ℝ (Fin n) :=
  (Matrix.detRowAlternating : (Fin (n + 1) → ℝ) [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ).curryLeft

@[simp] theorem conservedForm_apply {n : ℕ} (T : Fin (n + 1) → ℝ) (v : Fin n → Fin (n + 1) → ℝ) :
    conservedForm T v = (Matrix.of (Fin.cons T v)).det := by rfl
@[simp] theorem conservedForm_zero {n : ℕ} : conservedForm (0 : Fin (n + 1) → ℝ) = 0 :=
  (conservedFormLM (n := n)).map_zero
@[simp] theorem conservedForm_add {n : ℕ} (T₁ T₂ : Fin (n + 1) → ℝ) :
    conservedForm (T₁ + T₂) = conservedForm T₁ + conservedForm T₂ :=
  (conservedFormLM (n := n)).map_add T₁ T₂
@[simp] theorem conservedForm_smul {n : ℕ} (c : ℝ) (T : Fin (n + 1) → ℝ) :
    conservedForm (c • T) = c • conservedForm T := (conservedFormLM (n := n)).map_smul c T

/-- `conservedForm` is injective: `conservedForm T` uniquely determines `T`. -/
theorem conservedForm_injective {n : ℕ} : Function.Injective (conservedForm (n := n)) := by
  change Function.Injective (conservedFormLM (n := n))
  rw [injective_iff_map_eq_zero]; intro T hT; ext i
  let v : Fin n → Fin (n + 1) → ℝ := fun j ↦ Pi.single (i.succAbove j) 1
  let pFun : Fin (n + 1) → Fin (n + 1) := Fin.cons i i.succAbove
  have hp_inj : Function.Injective pFun := by
    intro a b hab; cases a using Fin.cases <;> cases b using Fin.cases <;>
      first | rfl | exact absurd hab (Fin.succAbove_ne _ _).symm |
        exact absurd hab (Fin.succAbove_ne _ _) |
        exact congrArg Fin.succ (Fin.succAbove_right_injective hab)
  let p : Equiv.Perm (Fin (n + 1)) :=
    Equiv.ofBijective pFun (Finite.injective_iff_bijective.mp hp_inj)
  have hT_exp : T = ∑ k : Fin (n + 1), T k • Pi.single k 1 := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  have hdiag (k : Fin (n + 1)) : conservedForm (Pi.single k 1) v =
      if k = i then ((Equiv.Perm.sign p : ℤ) : ℝ) else 0 := by
    split_ifs with hki
    · subst hki
      have hmat : Matrix.of (Fin.cons (Pi.single k 1) v) =
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix p id := by
        ext r c; cases r using Fin.cases <;>
          simp [p, pFun, v, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [conservedForm_apply, hmat, Matrix.det_permute, Matrix.det_one, mul_one]
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hki
      exact Matrix.det_zero_of_row_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm
        (by simp [v, hj])
  have heval : conservedForm T v = T i * ((Equiv.Perm.sign p : ℤ) : ℝ) := by
    have hsum : conservedFormLM T v = ∑ k : Fin (n + 1), T k * conservedForm (Pi.single k 1) v := by
      conv_lhs => rw [hT_exp, map_sum (conservedFormLM (n := n))]
      simp_rw [map_smul, sum_apply, smul_apply, smul_eq_mul]; rfl
    rw [show conservedForm T v = conservedFormLM T v from rfl, hsum]; simp_rw [hdiag]; simp
  have h0 : conservedForm T v = 0 := by change conservedFormLM T v = 0; rw [hT]; rfl
  rw [heval] at h0
  exact (mul_eq_zero.mp h0).resolve_right
    (by exact_mod_cast Units.ne_zero (Equiv.Perm.sign p))

@[simp] theorem conservedForm_eq_zero_iff {n : ℕ} (T : Fin (n + 1) → ℝ) :
    conservedForm T = 0 ↔ T = 0 := conservedForm_injective.eq_iff' conservedForm_zero

/-- Linear pullback of `conservedForm (J.mulVec w)` along `J.mulVecLin` scales by `J.det`. -/
theorem conservedForm_compLinearMap_mulVecLin {n : ℕ}
    (J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (w : Fin (n + 1) → ℝ) :
    (conservedForm (J.mulVec w)).compLinearMap J.mulVecLin = J.det • conservedForm w := by
  ext v
  have hmat : Matrix.of (Fin.cons (J.mulVec w) (fun j ↦ J.mulVec (v j))) =
      Matrix.of (Fin.cons w v) * Jᵀ := by
    ext r c; cases r using Fin.cases <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  simp only [AlternatingMap.compLinearMap_apply, Matrix.coe_mulVecLin, conservedForm_apply,
    smul_apply, smul_eq_mul, hmat, Matrix.det_mul, Matrix.det_transpose, mul_comm]

/-- Pulling back `conservedForm Tbar` along an invertible linear map `J` yields `conservedForm T`
if and only if `Tbar = J.det⁻¹ • J.mulVec T` (Proposition 1.2, `main.tex:180-185`). -/
theorem conservedForm_pullback_eq_iff {n : ℕ}
    {J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hJ : J.det ≠ 0) (T Tbar : Fin (n + 1) → ℝ) :
    (conservedForm Tbar).compLinearMap J.mulVecLin = conservedForm T ↔
      Tbar = J.det⁻¹ • J.mulVec T := by
  have hunit : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hJJ : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hunit
  have hJ_J : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hunit
  have hTbar_eq : Tbar = J.mulVec (J⁻¹.mulVec Tbar) := by
    rw [Matrix.mulVec_mulVec, hJJ, Matrix.one_mulVec]
  conv_lhs => rw [hTbar_eq, conservedForm_compLinearMap_mulVecLin, ← conservedForm_smul]
  rw [conservedForm_injective.eq_iff]
  constructor
  · intro h; have hmul := congrArg (J.mulVec ·) h
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hJJ, Matrix.one_mulVec] at hmul
    rw [← hmul, smul_smul, inv_mul_cancel₀ hJ, one_smul]
  · intro h; rw [h, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hJ_J, Matrix.one_mulVec,
      smul_smul, mul_inv_cancel₀ hJ, one_smul]

/-- Jacobian matrix `(jacMatrix φ x) i j = ∂_j φ_i(x)`. -/
@[expose] def jacMatrix {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ fderiv ℝ φ x (Pi.single j 1) i

/-- Action of the Jacobian matrix `jacMatrix φ x` on a vector `v` equals `fderiv ℝ φ x v`. -/
theorem jacMatrix_mulVec {n : ℕ} {φ : (Fin n → ℝ) → (Fin n → ℝ)} (x v : Fin n → ℝ) :
    (jacMatrix φ x).mulVec v = fderiv ℝ φ x v := by
  ext i
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp [Matrix.mulVec, dotProduct, jacMatrix, mul_comm]

/-- Chain rule for `jacMatrix`: `jacMatrix (ψ ∘ φ) x = jacMatrix ψ (φ x) * jacMatrix φ x`. -/
theorem jacMatrix_comp {n : ℕ} {ψ φ : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hψ : DifferentiableAt ℝ ψ (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    jacMatrix (ψ ∘ φ) x = jacMatrix ψ (φ x) * jacMatrix φ x := by
  ext i j; change fderiv ℝ (ψ ∘ φ) x (Pi.single j 1) i = _
  rw [(hψ.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ← jacMatrix_mulVec]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, jacMatrix]

private theorem differentiableAt_jacMatrix_apply {n : ℕ} {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : ContDiff ℝ 2 φ) (x : Fin n → ℝ) (i j : Fin n) :
    DifferentiableAt ℝ (fun y ↦ jacMatrix φ y i j) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).contDiff.comp
    ((hφ.fderiv_right (by norm_num)).clm_apply contDiff_const)).differentiable one_ne_zero x

/-- **Piola identity**: for any `ContDiff ℝ 2` map `φ`, each column of `adjugate (jacMatrix φ)` is
divergence-free. -/
theorem piola_identity {n : ℕ} {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : ContDiff ℝ 2 φ)
    (i : Fin n) (x : Fin n → ℝ) :
    ∑ j : Fin n, fderiv ℝ (fun y ↦ Matrix.adjugate (jacMatrix φ y) j i) x (Pi.single j 1) = 0 := by
  let A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun y ↦ (jacMatrix φ y)ᵀ
  have hcomm (j k l : Fin n) :
      fderiv ℝ (fun y ↦ A y k l) x (Pi.single j 1) =
        fderiv ℝ (fun y ↦ A y j l) x (Pi.single k 1) := by
    let φl : (Fin n → ℝ) → ℝ := fun y ↦ φ y l
    have hφl : ContDiff ℝ 2 φl :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) l).contDiff.comp hφ
    have hf_eq (r : Fin n) : (fun y ↦ A y r l) = fun y ↦ fderiv ℝ φl y (Pi.single r 1) :=
      funext fun y ↦ by
        have hfd :=
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) l).hasFDerivAt.comp
            y (hφ.differentiable (by norm_num) y).hasFDerivAt).fderiv
        change fderiv ℝ φ y (Pi.single r 1) l = fderiv ℝ φl y (Pi.single r 1)
        rw [show fderiv ℝ φl y = _ from hfd]; rfl
    have hcomp (r : Fin n) : fderiv ℝ (fun y ↦ fderiv ℝ φl y (Pi.single r 1)) x =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single r 1)).comp (fderiv ℝ (fderiv ℝ φl) x) := by
      have hf_comp : (fun y ↦ fderiv ℝ φl y (Pi.single r 1)) =
          (ContinuousLinearMap.apply ℝ ℝ (Pi.single r 1)) ∘ fderiv ℝ φl := by rfl
      rw [hf_comp]
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single r 1)).hasFDerivAt.comp x
        ((hφl.fderiv_right (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [hf_eq k, hf_eq j, hcomp k, hcomp j]
    exact (hφl.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (Pi.single j 1) (Pi.single k 1)
  have hpiola := Matrix.sum_fderiv_adjugate_eq_zero_of_comm A (fun j ↦ Pi.single j 1) x
    (fun k l ↦ differentiableAt_jacMatrix_apply hφ x l k) hcomm i
  have hadj (j : Fin n) : (fun y ↦ (A y).adjugate i j) =
      fun y ↦ (jacMatrix φ y).adjugate j i :=
    funext fun y ↦ (congrFun (congrFun (Matrix.adjugate_transpose (jacMatrix φ y)) i) j).symm
  simpa only [hadj] using hpiola

/-- Pullback of a smooth flux `Tbar` under `φ` via `Matrix.adjugate (jacMatrix φ)`. -/
@[expose] def pullbackSmoothFlux {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ)) (Tbar : SmoothFlux n) :
    SmoothFlux n :=
  fun j y ↦ ∑ i : Fin n, Matrix.adjugate (jacMatrix φ y) j i * Tbar i (φ y)

/-- Smooth divergence transformation law via the Piola identity. -/
theorem smoothDiv_pullbackSmoothFlux {n : ℕ} {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : ContDiff ℝ 2 φ) {Tbar : SmoothFlux n} {x : Fin n → ℝ}
    (hTbar : ∀ i, DifferentiableAt ℝ (Tbar i) (φ x)) :
    smoothDiv (pullbackSmoothFlux φ Tbar) x = (jacMatrix φ x).det * smoothDiv Tbar (φ x) := by
  have hφ_diff : DifferentiableAt ℝ φ x := (hφ.differentiable (by norm_num)) x
  have hadj_diff (j i : Fin n) :
      DifferentiableAt ℝ (fun y ↦ Matrix.adjugate (jacMatrix φ y) j i) x :=
    Matrix.differentiableAt_adjugate_apply (jacMatrix φ) x
      (differentiableAt_jacMatrix_apply hφ x) j i
  have hcomp_fd (i j : Fin n) : fderiv ℝ (fun y ↦ Tbar i (φ y)) x (Pi.single j 1) =
      ∑ k : Fin n, jacMatrix φ x k j * fderiv ℝ (Tbar i) (φ x) (Pi.single k 1) := by
    rw [show (fun y ↦ Tbar i (φ y)) = Tbar i ∘ φ from rfl,
      ((hTbar i).hasFDerivAt.comp x hφ_diff.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ← jacMatrix_mulVec]
    have hvec : (jacMatrix φ x).mulVec (Pi.single j 1) =
        ∑ k : Fin n, jacMatrix φ x k j • Pi.single k (1 : ℝ) := by
      ext r; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
    rw [hvec, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]
  have hterm (j : Fin n) : fderiv ℝ (pullbackSmoothFlux φ Tbar j) x (Pi.single j 1) =
      ∑ i : Fin n, (fderiv ℝ (fun y ↦ Matrix.adjugate (jacMatrix φ y) j i) x (Pi.single j 1) *
          Tbar i (φ x) +
        Matrix.adjugate (jacMatrix φ x) j i *
          ∑ k : Fin n, jacMatrix φ x k j * fderiv ℝ (Tbar i) (φ x) (Pi.single k 1)) := by
    have hsum := fderiv_sum (u := Finset.univ)
      (A := fun i y ↦ Matrix.adjugate (jacMatrix φ y) j i * Tbar i (φ y))
      (fun i _ ↦ (hadj_diff j i).mul ((hTbar i).comp x hφ_diff))
    have hfun : pullbackSmoothFlux φ Tbar j =
        ∑ i ∈ Finset.univ, fun y ↦ Matrix.adjugate (jacMatrix φ y) j i * Tbar i (φ y) :=
      funext fun y ↦ by simp [pullbackSmoothFlux]
    rw [hfun, hsum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul_eq : (fun y ↦ Matrix.adjugate (jacMatrix φ y) j i * Tbar i (φ y)) =
        (fun y ↦ Matrix.adjugate (jacMatrix φ y) j i) * (Tbar i ∘ φ) := by rfl
    rw [hmul_eq, ((hadj_diff j i).hasFDerivAt.mul ((hTbar i).comp x hφ_diff).hasFDerivAt).fderiv,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Function.comp_apply,
      show (Tbar i ∘ φ) = fun y ↦ Tbar i (φ y) from rfl, hcomp_fd i j]; ring
  rw [smoothDiv]; simp_rw [hterm]
  rw [Finset.sum_congr rfl (fun j _ ↦ Finset.sum_add_distrib), Finset.sum_add_distrib,
    Finset.sum_comm]
  have hzero : (∑ i : Fin n, ∑ j : Fin n,
      fderiv ℝ (fun y ↦ Matrix.adjugate (jacMatrix φ y) j i) x (Pi.single j 1) * Tbar i (φ x)) =
      0 := Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.sum_mul, piola_identity hφ i x, zero_mul]
  rw [hzero, zero_add]
  calc (∑ j : Fin n, ∑ i : Fin n, Matrix.adjugate (jacMatrix φ x) j i *
        ∑ k : Fin n, jacMatrix φ x k j * fderiv ℝ (Tbar i) (φ x) (Pi.single k 1))
      = ∑ i : Fin n, ∑ k : Fin n,
          (∑ j : Fin n, jacMatrix φ x k j * Matrix.adjugate (jacMatrix φ x) j i) *
            fderiv ℝ (Tbar i) (φ x) (Pi.single k 1) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin n, (jacMatrix φ x).det * fderiv ℝ (Tbar i) (φ x) (Pi.single i 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hma (k : Fin n) :
            (∑ j : Fin n, jacMatrix φ x k j * Matrix.adjugate (jacMatrix φ x) j i) =
              if k = i then (jacMatrix φ x).det else 0 := by
          simpa [Matrix.mul_apply, Matrix.one_apply] using
            congrFun (congrFun (Matrix.mul_adjugate (jacMatrix φ x)) k) i
        simp [hma]
    _ = (jacMatrix φ x).det * smoothDiv Tbar (φ x) := by rw [← Finset.mul_sum, smoothDiv]

/-- `C^2` diffeomorphism of `Fin n → ℝ`. -/
@[ext]
structure C2Diffeo (n : ℕ) where
  /-- Underlying bijection on `Fin n → ℝ`. -/
  toEquiv : (Fin n → ℝ) ≃ (Fin n → ℝ)
  /-- Forward map is `C^2` smooth. -/
  contDiff_toFun : ContDiff ℝ 2 toEquiv
  /-- Inverse map is `C^2` smooth. -/
  contDiff_symm : ContDiff ℝ 2 toEquiv.symm

namespace C2Diffeo

instance {n : ℕ} : Group (C2Diffeo n) where
  mul φ₁ φ₂ := ⟨φ₂.toEquiv.trans φ₁.toEquiv, φ₁.contDiff_toFun.comp φ₂.contDiff_toFun,
    φ₂.contDiff_symm.comp φ₁.contDiff_symm⟩
  one := ⟨Equiv.refl _, contDiff_id, contDiff_id⟩
  inv φ := ⟨φ.toEquiv.symm, φ.contDiff_symm, φ.contDiff_toFun⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel φ := C2Diffeo.ext (Equiv.ext fun x ↦ φ.toEquiv.left_inv x)

/-- The Jacobian matrix of a `C^2` diffeomorphism is pointwise invertible. -/
theorem jacMatrix_det_ne_zero {n : ℕ} (φ : C2Diffeo n) (x : Fin n → ℝ) :
    (jacMatrix φ.toEquiv x).det ≠ 0 := by
  have hcomp := jacMatrix_comp (φ.contDiff_symm.differentiable (by norm_num) (φ.toEquiv x))
    (φ.contDiff_toFun.differentiable (by norm_num) x)
  have hid : (φ.toEquiv.symm ∘ φ.toEquiv) = id := funext φ.toEquiv.left_inv
  have hdet1 : (jacMatrix (id : (Fin n → ℝ) → (Fin n → ℝ)) x).det = 1 := by
    have hmat : jacMatrix (id : (Fin n → ℝ) → (Fin n → ℝ)) x = 1 := by
      ext i j; simp [jacMatrix, Matrix.one_apply, Pi.single_apply]
    rw [hmat, Matrix.det_one]
  have hd := congrArg Matrix.det hcomp
  rw [hid, hdet1, Matrix.det_mul, eq_comm] at hd; exact right_ne_zero_of_mul_eq_one hd

end C2Diffeo

/-- Transformed smooth flux under a `C^2` diffeomorphism `φ`. -/
@[expose] def transformSmoothFlux {n : ℕ} (φ : C2Diffeo n) (T : SmoothFlux n) : SmoothFlux n :=
  fun i y ↦ (jacMatrix φ.toEquiv (φ.toEquiv.symm y)).det⁻¹ *
    ∑ j : Fin n, jacMatrix φ.toEquiv (φ.toEquiv.symm y) i j * T j (φ.toEquiv.symm y)

/-- Pulling back the transformed flux `transformSmoothFlux φ T` along `φ` recovers `T`. -/
theorem pullback_transformSmoothFlux {n : ℕ} (φ : C2Diffeo n) (T : SmoothFlux n) :
    pullbackSmoothFlux φ.toEquiv (transformSmoothFlux φ T) = T := by
  ext j x; rw [pullbackSmoothFlux]
  have hstep : (∑ i : Fin n, Matrix.adjugate (jacMatrix φ.toEquiv x) j i *
      transformSmoothFlux φ T i (φ.toEquiv x)) = (jacMatrix φ.toEquiv x).det⁻¹ *
        ((Matrix.adjugate (jacMatrix φ.toEquiv x) * jacMatrix φ.toEquiv x).mulVec
          (fun k ↦ T k x) j) := by
    simp only [transformSmoothFlux, Equiv.symm_apply_apply]
    simp_rw [mul_left_comm _ (jacMatrix φ.toEquiv x).det⁻¹, ← Finset.mul_sum]
    congr 1; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hstep, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul, inv_mul_cancel_left₀ (φ.jacMatrix_det_ne_zero x)]

section MatrixDetHelpers

open scoped Matrix.Norms.Operator

private def rowsToMatrix {n : ℕ} : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
    cont := by
      simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
        Matrix.coe_ofLinearEquiv, id_eq] using
        (continuous_id : Continuous (fun M : Fin n → Fin n → ℝ ↦ M)).matrixOf }

private theorem differentiableAt_matrix_det {n : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    DifferentiableAt ℝ (fun y ↦ (A y).det) x :=
  (Matrix.differentiable_det (A x)).comp x (rowsToMatrix.differentiableAt.comp x
    (differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ hA i j))

private theorem matrix_hasDerivAt_det {n : ℕ} {J : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A₀ M : Matrix (Fin n) (Fin n) ℝ} (hJ0 : J 0 = A₀)
    (hJ : ∀ i j, HasDerivAt (fun ε ↦ J ε i j) (M i j) 0) :
    HasDerivAt (fun ε ↦ (J ε).det) (Matrix.trace (Matrix.adjugate A₀ * M)) 0 := by
  let J' : ℝ → Fin n → Fin n → ℝ := fun ε i j ↦ J ε i j
  have hpi : HasDerivAt J' (fun i j ↦ M i j) 0 := by
    convert (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (hJ i j).hasFDerivAt).hasDerivAt
      using 2
    ext i; simp
  have hdet := (Matrix.differentiable_det (rowsToMatrix (J' 0))).hasFDerivAt.comp_hasDerivAt 0
    (rowsToMatrix.hasFDerivAt.comp_hasDerivAt 0 hpi)
  exact hdet.congr_deriv ((congrArg (fun X : Matrix (Fin n) (Fin n) ℝ ↦
    (fderiv ℝ Matrix.det X) M) hJ0).trans (Matrix.fderiv_det_apply_adjugate A₀ M))

end MatrixDetHelpers

/-- Transforming a differentiable vector field `T` along a `C²` diffeomorphism `φ` scales its
divergence by `(det Dφ)⁻¹` (Proposition 1.2, `main.tex:180-185`). -/
theorem smoothDiv_transformSmoothFlux {n : ℕ} (φ : C2Diffeo n) {T : SmoothFlux n}
    (hT : ∀ j, Differentiable ℝ (T j)) (x : Fin n → ℝ) :
    smoothDiv (transformSmoothFlux φ T) (φ.toEquiv x) =
      (jacMatrix φ.toEquiv x).det⁻¹ * smoothDiv T x := by
  have hTbar_diff (i : Fin n) : DifferentiableAt ℝ (transformSmoothFlux φ T i) (φ.toEquiv x) := by
    have hm : ∀ a b, DifferentiableAt ℝ (fun y ↦ jacMatrix φ.toEquiv (φ.toEquiv.symm y) a b)
        (φ.toEquiv x) := fun a b ↦
      (differentiableAt_jacMatrix_apply φ.contDiff_toFun _ a b).comp _
        (φ.contDiff_symm.differentiable (by norm_num) _)
    refine ((differentiableAt_matrix_det hm).inv
      (by simpa using φ.jacMatrix_det_ne_zero x)).mul (DifferentiableAt.fun_sum fun j _ ↦ ?_)
    exact (hm i j).mul
      ((hT j).differentiableAt.comp _ (φ.contDiff_symm.differentiable (by norm_num) _))
  have hdiv := smoothDiv_pullbackSmoothFlux φ.contDiff_toFun hTbar_diff
  rw [pullback_transformSmoothFlux] at hdiv
  rw [hdiv, inv_mul_cancel_left₀ (φ.jacMatrix_det_ne_zero x)]

/-- Smooth point diffeomorphism on `(Fin 4 → ℝ) × ℝ`. -/
@[ext]
structure PointDiffeo where
  /-- Underlying bijection on `(Fin 4 → ℝ) × ℝ`. -/
  toEquiv : ((Fin 4 → ℝ) × ℝ) ≃ ((Fin 4 → ℝ) × ℝ)
  /-- Forward map is smooth (`C^∞`). -/
  contDiff_toFun : ContDiff ℝ ∞ toEquiv
  /-- Inverse map is smooth (`C^∞`). -/
  contDiff_symm : ContDiff ℝ ∞ toEquiv.symm

instance : Group PointDiffeo where
  mul g₁ g₂ := ⟨g₂.toEquiv.trans g₁.toEquiv, g₁.contDiff_toFun.comp g₂.contDiff_toFun,
    g₂.contDiff_symm.comp g₁.contDiff_symm⟩
  one := ⟨Equiv.refl _, contDiff_id, contDiff_id⟩
  inv g := ⟨g.toEquiv.symm, g.contDiff_symm, g.contDiff_toFun⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel g := PointDiffeo.ext (Equiv.ext fun p ↦ g.toEquiv.left_inv p)

/-- Relation asserting `Tbar` is the prolonged transform `T_g` of `T` under `g : PointDiffeo`. -/
@[expose] def IsJetFluxTransform (g : PointDiffeo) (T Tbar : JetFlux) : Prop :=
  ∀ (u : (Fin 4 → ℝ) → ℝ) (φ : C2Diffeo 4),
    ContDiff ℝ ∞ u → IsHeatSol u → (∀ x, (g.toEquiv (x, u x)).1 = φ.toEquiv x) →
    let ug : (Fin 4 → ℝ) → ℝ := fun y ↦ (g.toEquiv (φ.toEquiv.symm y, u (φ.toEquiv.symm y))).2
    ∀ i y, fullEvalJet ug y (Tbar i) =
      transformSmoothFlux φ (fun j x ↦ fullEvalJet u x (T j)) i y

/-- The identity point diffeomorphism `1 : PointDiffeo` fixes every jet flux `T`. -/
theorem isJetFluxTransform_one (T : JetFlux) : IsJetFluxTransform 1 T T := by
  intro u φ _ _ hφ ug i y
  have h1 : ∀ p : (Fin 4 → ℝ) × ℝ, (1 : PointDiffeo).toEquiv p = p := fun _ ↦ rfl
  have hφ_id : φ.toEquiv = Equiv.refl _ := Equiv.ext fun x ↦ by simpa [h1] using (hφ x).symm
  have hsym (z : Fin 4 → ℝ) : φ.toEquiv.symm z = z := by rw [hφ_id]; rfl
  have hug : ug = u := funext fun z ↦ by dsimp [ug]; rw [hsym z, h1]
  have hfun : (φ.toEquiv : (Fin 4 → ℝ) → Fin 4 → ℝ) = id := funext fun x ↦ by rw [hφ_id]; rfl
  have hJ : jacMatrix φ.toEquiv (φ.toEquiv.symm y) = 1 := by
    ext a b; simp [jacMatrix, hfun, Matrix.one_apply, Pi.single_apply]
  rw [hug, transformSmoothFlux, hJ, Matrix.det_one, inv_one, one_mul]
  simp [Matrix.one_apply, hsym y]

/-- `T` and `T'` are `G`-equivalent when `T_g` and `T'` are equivalent conserved vectors for some
group element `g ∈ G` (`(3+1)`-D heat-equation specialization of Definition 1.5,
`main.tex:186`). -/
@[expose] def IsGEquivFlux (G : Subgroup PointDiffeo) (T T' : JetFlux) : Prop :=
  ∃ g ∈ G, ∃ Tbar : JetFlux, IsJetFluxTransform g T Tbar ∧ IsEquivConservedVec Tbar T'

/-- Reflexivity of `G`-equivalence `IsGEquivFlux` on conserved vectors. -/
theorem isGEquivFlux_refl (G : Subgroup PointDiffeo) (T : JetFlux) : IsGEquivFlux G T T :=
  ⟨1, G.one_mem, T, isJetFluxTransform_one T, equivalence_isEquivConservedVec.refl T⟩

/-! ### 3. Arbitrary-Order Lie–Bäcklund Prolongation -/

/-- Formal Lie–Bäcklund operator `X = ∑ i, ξ^i ∂_{x_i} + η ∂_u` on `(t, x, y, z, u)`. -/
@[ext]
structure LieBacklundOp where
  /-- Base-coordinate differential polynomial coefficients `ξ^0, ξ^1, ξ^2, ξ^3`. -/
  ξ : Fin 4 → MvPolynomial FullJetVar ℝ
  /-- Dependent-variable differential polynomial coefficient `η`. -/
  η : MvPolynomial FullJetVar ℝ

namespace LieBacklundOp

instance : Zero LieBacklundOp := ⟨⟨0, 0⟩⟩
instance : Add LieBacklundOp := ⟨fun X Y ↦ ⟨X.ξ + Y.ξ, X.η + Y.η⟩⟩
instance : Neg LieBacklundOp := ⟨fun X ↦ ⟨-X.ξ, -X.η⟩⟩
instance : Sub LieBacklundOp := ⟨fun X Y ↦ ⟨X.ξ - Y.ξ, X.η - Y.η⟩⟩
instance : SMul ℝ LieBacklundOp := ⟨fun c X ↦ ⟨c • X.ξ, c • X.η⟩⟩

@[simp] theorem zero_ξ (i : Fin 4) : (0 : LieBacklundOp).ξ i = 0 := by rfl
@[simp] theorem zero_η : (0 : LieBacklundOp).η = 0 := by rfl
@[simp] theorem add_ξ (X Y : LieBacklundOp) (i : Fin 4) : (X + Y).ξ i = X.ξ i + Y.ξ i := by rfl
@[simp] theorem add_η (X Y : LieBacklundOp) : (X + Y).η = X.η + Y.η := by rfl
@[simp] theorem smul_ξ (c : ℝ) (X : LieBacklundOp) (i : Fin 4) : (c • X).ξ i = c • X.ξ i := by rfl
@[simp] theorem smul_η (c : ℝ) (X : LieBacklundOp) : (c • X).η = c • X.η := by rfl

instance : AddCommGroup LieBacklundOp where
  add_assoc _ _ _ := LieBacklundOp.ext (funext fun _ ↦ add_assoc ..) (add_assoc ..)
  zero_add _ := LieBacklundOp.ext (funext fun _ ↦ zero_add _) (zero_add _)
  add_zero _ := LieBacklundOp.ext (funext fun _ ↦ add_zero _) (add_zero _)
  neg_add_cancel _ := LieBacklundOp.ext (funext fun _ ↦ neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := LieBacklundOp.ext (funext fun _ ↦ add_comm ..) (add_comm ..)
  sub_eq_add_neg _ _ := LieBacklundOp.ext (funext fun _ ↦ sub_eq_add_neg ..) (sub_eq_add_neg ..)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ LieBacklundOp where
  one_smul X := LieBacklundOp.ext (funext fun i ↦ one_smul ℝ (X.ξ i)) (one_smul ℝ X.η)
  mul_smul a b X := LieBacklundOp.ext (funext fun i ↦ mul_smul a b (X.ξ i)) (mul_smul a b X.η)
  smul_zero a := LieBacklundOp.ext (funext fun _ ↦ smul_zero a) (smul_zero a)
  smul_add a X Y :=
    LieBacklundOp.ext (funext fun i ↦ smul_add a (X.ξ i) (Y.ξ i)) (smul_add a X.η Y.η)
  add_smul a b X := LieBacklundOp.ext (funext fun i ↦ add_smul a b (X.ξ i)) (add_smul a b X.η)
  zero_smul X := LieBacklundOp.ext (funext fun i ↦ zero_smul ℝ (X.ξ i)) (zero_smul ℝ X.η)

end LieBacklundOp

/-- Embed an affine-linear point vector field into `LieBacklundOp`. -/
@[expose] def AffinePointVF.toLieBacklund : AffinePointVF →ₗ[ℝ] LieBacklundOp where
  toFun X := ⟨fun i ↦ fullLiftBase (X.ξ i), fullLiftBase X.f * fullJetU0⟩
  map_add' X Y := LieBacklundOp.ext (funext fun i ↦ by simp [fullLiftBase_eq, map_add])
    (by simp [fullLiftBase_eq, map_add, add_mul])
  map_smul' c X := by
    refine LieBacklundOp.ext (funext fun i ↦ ?_) ?_
    · change fullLiftBase ((c • X).ξ i) = c • fullLiftBase (X.ξ i)
      simp only [fullLiftBase_eq, AffinePointVF.smul_ξ, map_mul, MvPolynomial.rename_C]
      exact (MvPolynomial.smul_eq_C_mul _ c).symm
    · change fullLiftBase ((c • X).f) * fullJetU0 = c • (fullLiftBase X.f * fullJetU0)
      simp only [fullLiftBase_eq, AffinePointVF.smul_f, map_mul, MvPolynomial.rename_C, mul_assoc]
      exact (MvPolynomial.smul_eq_C_mul _ c).symm

@[simp] theorem AffinePointVF.toLieBacklund_ξ (X : AffinePointVF) (i : Fin 4) :
    X.toLieBacklund.ξ i = fullLiftBase (X.ξ i) := by rfl
@[simp] theorem AffinePointVF.toLieBacklund_η (X : AffinePointVF) :
    X.toLieBacklund.η = fullLiftBase X.f * fullJetU0 := by rfl

/-- Evolutionary characteristic `Q_X = η - ∑ j, ξ^j u_j` of a Lie–Bäcklund operator `X`. -/
@[expose] def prolongChar (X : LieBacklundOp) : MvPolynomial FullJetVar ℝ :=
  X.η - ∑ j : Fin 4, X.ξ j * fullJetU1 j

/-- Arbitrary-order prolongation coefficient `ζ_α = D^α(Q_X) + ∑ j, ξ^j u_{α + e_j}`. -/
@[expose] def prolongCoeffLB (X : LieBacklundOp) (α : Fin 4 → ℕ) : MvPolynomial FullJetVar ℝ :=
  fullTotalIter α (prolongChar X) +
    ∑ j : Fin 4, X.ξ j * MvPolynomial.X (FullJetVar.uDeriv (α + Pi.single j 1))

/-- Arbitrary-order prolongation coefficient for `AffinePointVF`. -/
@[expose] def prolongCoeff (X : AffinePointVF) (α : Fin 4 → ℕ) : MvPolynomial FullJetVar ℝ :=
  prolongCoeffLB X.toLieBacklund α

@[simp] theorem prolongCoeffLB_zero (X : LieBacklundOp) : prolongCoeffLB X 0 = X.η := by
  simp [prolongCoeffLB, prolongChar, fullJetU1_eq]

/-- Stepwise prolongation recursion formula at an arbitrary multi-index `α`. -/
theorem prolongCoeffLB_add_single (X : LieBacklundOp) (α : Fin 4 → ℕ) (i : Fin 4) :
    prolongCoeffLB X (α + Pi.single i 1) = fullTotalDeriv i (prolongCoeffLB X α) -
      ∑ j : Fin 4, MvPolynomial.X (FullJetVar.uDeriv (α + Pi.single j 1)) *
        fullTotalDeriv i (X.ξ j) := by
  simp only [prolongCoeffLB, map_add, map_sum, Derivation.leibniz, fullTotalDeriv_fullTotalIter,
    fullTotalDeriv_uDeriv, smul_eq_mul]
  have hswap (j : Fin 4) : α + Pi.single j 1 + Pi.single i 1 = α + Pi.single i 1 + Pi.single j 1 :=
    add_right_comm α _ _
  simp_rw [hswap, Finset.sum_add_distrib]; ring

/-- First-order prolongation coefficient `ζ_i` for an arbitrary Lie–Bäcklund operator `X`. -/
theorem prolongCoeffLB_single (X : LieBacklundOp) (i : Fin 4) :
    prolongCoeffLB X (Pi.single i 1) =
      fullTotalDeriv i X.η - ∑ j : Fin 4, fullJetU1 j * fullTotalDeriv i (X.ξ j) := by
  simpa [fullJetU1_eq] using prolongCoeffLB_add_single X 0 i

/-- Agreement between `prolongCoeff` and `pr1PolyCoeff` on first-order indices. -/
theorem prolongCoeff_single_eq_pr1PolyCoeff (X : AffinePointVF) (i : Fin 4) :
    prolongCoeff X (Pi.single i 1) = pr1PolyCoeff X i := by
  rw [prolongCoeff, prolongCoeffLB_single, pr1PolyCoeff_eq]
  simp [fullTotalDeriv_liftBase, Derivation.leibniz, fullJetU0_eq, fullJetU1_eq]; ring

/-- Agreement between `prolongCoeff` and `pr2PolyCoeff` on second-order indices. -/
theorem prolongCoeff_add_single_eq_pr2PolyCoeff (X : AffinePointVF) (i₁ i₂ : Fin 4) :
    prolongCoeff X (Pi.single i₁ 1 + Pi.single i₂ 1) = pr2PolyCoeff X i₁ i₂ := by
  rw [prolongCoeff, prolongCoeffLB_add_single, ← prolongCoeff,
    prolongCoeff_single_eq_pr1PolyCoeff, pr2PolyCoeff_eq_step, prPolyCoeffStep_eq]
  simp only [AffinePointVF.toLieBacklund_ξ, fullTotalDeriv_liftBase]

/-- Agreement between `prolongCoeff` recursion and `prPolyCoeffStep` at arbitrary order. -/
theorem prolongCoeff_add_single_eq_step (X : AffinePointVF) (α : Fin 4 → ℕ) (is : Fin 4) :
    prolongCoeff X (α + Pi.single is 1) = prPolyCoeffStep X α (prolongCoeff X α) is := by
  rw [prolongCoeff, prolongCoeffLB_add_single, prPolyCoeffStep_eq]; rfl

@[simp] theorem prolongCoeffLB_zero_op (α : Fin 4 → ℕ) : prolongCoeffLB 0 α = 0 := by
  simp [prolongCoeffLB, prolongChar]
@[simp] theorem prolongCoeffLB_add_op (X Y : LieBacklundOp) (α : Fin 4 → ℕ) :
    prolongCoeffLB (X + Y) α = prolongCoeffLB X α + prolongCoeffLB Y α := by
  have hchar : prolongChar (X + Y) = prolongChar X + prolongChar Y := by
    simp [prolongChar, add_mul, Finset.sum_add_distrib]; ring
  simp [prolongCoeffLB, hchar, fullTotalIter_add, add_mul, Finset.sum_add_distrib]; ring
@[simp] theorem prolongCoeffLB_smul_op (c : ℝ) (X : LieBacklundOp) (α : Fin 4 → ℕ) :
    prolongCoeffLB (c • X) α = c • prolongCoeffLB X α := by
  have hchar : prolongChar (c • X) = c • prolongChar X := by
    simp [prolongChar, smul_sub, Finset.smul_sum]
  simp [prolongCoeffLB, hchar, fullTotalIter_smul, smul_add, Finset.smul_sum]

/-- Infinite prolongation of a Lie–Bäcklund operator `X` as an `ℝ`-derivation. -/
@[expose] def prolongDerivLB (X : LieBacklundOp) :
    Derivation ℝ (MvPolynomial FullJetVar ℝ) (MvPolynomial FullJetVar ℝ) :=
  MvPolynomial.mkDerivation ℝ fun v ↦
    match v with | FullJetVar.base i => X.ξ i | FullJetVar.uDeriv α => prolongCoeffLB X α

/-- Infinite prolongation of an `AffinePointVF`. -/
@[expose] def prolongDeriv (X : AffinePointVF) :
    Derivation ℝ (MvPolynomial FullJetVar ℝ) (MvPolynomial FullJetVar ℝ) :=
  prolongDerivLB X.toLieBacklund

@[simp] theorem prolongDerivLB_base (X : LieBacklundOp) (i : Fin 4) :
    prolongDerivLB X (MvPolynomial.X (FullJetVar.base i)) = X.ξ i := by simp [prolongDerivLB]
@[simp] theorem prolongDerivLB_uDeriv (X : LieBacklundOp) (α : Fin 4 → ℕ) :
    prolongDerivLB X (MvPolynomial.X (FullJetVar.uDeriv α)) = prolongCoeffLB X α := by
  simp [prolongDerivLB]
@[simp] theorem prolongDerivLB_jetU0 (X : LieBacklundOp) : prolongDerivLB X fullJetU0 = X.η := by
  rw [fullJetU0_eq, prolongDerivLB_uDeriv, prolongCoeffLB_zero]

/-- Prolongation of the zero Lie–Bäcklund operator vanishes. -/
theorem prolongDerivLB_zero_op : prolongDerivLB 0 = 0 := by ext v; cases v <;> simp
/-- Additivity of `prolongDerivLB` in the Lie–Bäcklund operator. -/
theorem prolongDerivLB_add_op (X Y : LieBacklundOp) :
    prolongDerivLB (X + Y) = prolongDerivLB X + prolongDerivLB Y := by ext v; cases v <;> simp
/-- Scalar homogeneity of `prolongDerivLB` in the Lie–Bäcklund operator. -/
theorem prolongDerivLB_smul_op (c : ℝ) (X : LieBacklundOp) :
    prolongDerivLB (c • X) = c • prolongDerivLB X := by ext v; cases v <;> simp
@[simp] theorem prolongDerivLB_smul_apply (c : ℝ) (X : LieBacklundOp)
    (F : MvPolynomial FullJetVar ℝ) : prolongDerivLB (c • X) F = c • prolongDerivLB X F := by
  rw [prolongDerivLB_smul_op, smul_apply]

/-- Agreement of `prolongDeriv X` and `pr2PolyApply X` on `heatJetPoly`. -/
theorem prolongDeriv_heatJetPoly (X : AffinePointVF) :
    prolongDeriv X heatJetPoly = pr2PolyApply X heatJetPoly := by
  rw [prolongDeriv, pr2PolyApply_heatJetPoly, heatJetPoly_eq, map_sub, map_add, map_add]
  have h1 : prolongDerivLB X.toLieBacklund (fullJetU1 0) = pr1PolyCoeff X 0 := by
    rw [fullJetU1_eq, prolongDerivLB_uDeriv]; exact prolongCoeff_single_eq_pr1PolyCoeff X 0
  have h2 (a : Fin 4) : prolongDerivLB X.toLieBacklund (fullJetU2 a a) = pr2PolyCoeff X a a := by
    rw [fullJetU2_eq, prolongDerivLB_uDeriv]; exact prolongCoeff_add_single_eq_pr2PolyCoeff X a a
  rw [h1, h2 1, h2 2, h2 3]

/-- **Fundamental commutator identity**:
`D_i (X(F)) = X(D_i(F)) + ∑ k, D_i(ξ^k) * D_k(F)`. -/
theorem fullTotalDeriv_prolongDerivLB (X : LieBacklundOp) (i : Fin 4)
    (F : MvPolynomial FullJetVar ℝ) :
    fullTotalDeriv i (prolongDerivLB X F) = prolongDerivLB X (fullTotalDeriv i F) +
      ∑ k : Fin 4, fullTotalDeriv i (X.ξ k) * fullTotalDeriv k F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ, mul_add, Finset.sum_add_distrib]; ring
  | mul_X P v hP =>
    cases v with
    | base j =>
      simp only [Derivation.leibniz, smul_eq_mul, map_add, hP, prolongDerivLB_base,
        fullTotalDeriv_base, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have hite : (∑ k : Fin 4, fullTotalDeriv i (X.ξ k) *
          (P * (if j = k then (1 : MvPolynomial FullJetVar ℝ) else 0))) =
          fullTotalDeriv i (X.ξ j) * P := by
        rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro b _ hbj; simp [Ne.symm hbj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hid (c : Prop) [Decidable c] :
          prolongDerivLB X (if c then (1 : MvPolynomial FullJetVar ℝ) else 0) = 0 := by
        split_ifs <;> simp
      have hsum_b : (∑ k : Fin 4, MvPolynomial.X (FullJetVar.base j) *
          (fullTotalDeriv i (X.ξ k) * fullTotalDeriv k P)) =
          ∑ x : Fin 4, fullTotalDeriv i (X.ξ x) *
            (MvPolynomial.X (FullJetVar.base j) * fullTotalDeriv x P) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hite, hid, hsum_b]
      by_cases hij : j = i
      · subst hij; simp; ring
      · simp [hij]; ring
    | uDeriv α =>
      simp only [Derivation.leibniz, smul_eq_mul, map_add, hP, prolongDerivLB_uDeriv,
        fullTotalDeriv_uDeriv, prolongCoeffLB_add_single, mul_add, mul_sub,
        Finset.sum_add_distrib]
      have hcomm : (∑ k : Fin 4, fullTotalDeriv i (X.ξ k) *
          (P * MvPolynomial.X (FullJetVar.uDeriv (α + Pi.single k 1)))) =
          ∑ j : Fin 4, P * (MvPolynomial.X (FullJetVar.uDeriv (α + Pi.single j 1)) *
            fullTotalDeriv i (X.ξ j)) := Finset.sum_congr rfl fun _ _ ↦ by ring
      have hcomm2 : (∑ k : Fin 4, MvPolynomial.X (FullJetVar.uDeriv α) *
          (fullTotalDeriv i (X.ξ k) * fullTotalDeriv k P)) =
          ∑ k : Fin 4, fullTotalDeriv i (X.ξ k) *
            (MvPolynomial.X (FullJetVar.uDeriv α) * fullTotalDeriv k P) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcomm]; simp only [Finset.mul_sum]; rw [hcomm2]; ring

/-- Fundamental total-derivative commutator identity specialized to `AffinePointVF`. -/
theorem fullTotalDeriv_prolongDeriv (X : AffinePointVF) (i : Fin 4)
    (F : MvPolynomial FullJetVar ℝ) :
    fullTotalDeriv i (prolongDeriv X F) = prolongDeriv X (fullTotalDeriv i F) +
      ∑ k : Fin 4, fullLiftBase (MvPolynomial.pderiv i (X.ξ k)) * fullTotalDeriv k F := by
  simpa [prolongDeriv] using fullTotalDeriv_prolongDerivLB X.toLieBacklund i F

instance : Bracket LieBacklundOp LieBacklundOp where
  bracket X Y :=
    { ξ := fun i ↦ prolongDerivLB X (Y.ξ i) - prolongDerivLB Y (X.ξ i)
      η := prolongDerivLB X Y.η - prolongDerivLB Y X.η }

@[simp] theorem LieBacklundOp.bracket_ξ (X Y : LieBacklundOp) (i : Fin 4) :
    ⁅X, Y⁆.ξ i = prolongDerivLB X (Y.ξ i) - prolongDerivLB Y (X.ξ i) := by rfl
@[simp] theorem LieBacklundOp.bracket_η (X Y : LieBacklundOp) :
    ⁅X, Y⁆.η = prolongDerivLB X Y.η - prolongDerivLB Y X.η := by rfl

private theorem fullTotalDeriv_comp_prolongDerivLB (A B : LieBacklundOp) (i : Fin 4)
    (F : MvPolynomial FullJetVar ℝ) :
    fullTotalDeriv i (prolongDerivLB A (prolongDerivLB B F)) -
        prolongDerivLB A (prolongDerivLB B (fullTotalDeriv i F)) =
      ∑ k : Fin 4, fullTotalDeriv i (prolongDerivLB A (B.ξ k)) * fullTotalDeriv k F +
      ∑ k : Fin 4, fullTotalDeriv i (A.ξ k) * fullTotalDeriv k (prolongDerivLB B F) -
      ∑ k : Fin 4, ∑ m : Fin 4, fullTotalDeriv i (A.ξ m) * fullTotalDeriv m (B.ξ k) *
        fullTotalDeriv k F +
      ∑ k : Fin 4, fullTotalDeriv i (B.ξ k) * prolongDerivLB A (fullTotalDeriv k F) := by
  have h1 := fullTotalDeriv_prolongDerivLB A i (prolongDerivLB B F)
  have h2 := fullTotalDeriv_prolongDerivLB B i F
  have hξ (k : Fin 4) : prolongDerivLB A (fullTotalDeriv i (B.ξ k)) =
      fullTotalDeriv i (prolongDerivLB A (B.ξ k)) -
        ∑ m : Fin 4, fullTotalDeriv i (A.ξ m) * fullTotalDeriv m (B.ξ k) :=
    eq_sub_of_add_eq (fullTotalDeriv_prolongDerivLB A i (B.ξ k)).symm
  rw [h1, h2, map_add, map_sum]; simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  have hsum : (∑ k : Fin 4, fullTotalDeriv k F * prolongDerivLB A (fullTotalDeriv i (B.ξ k))) =
      ∑ k : Fin 4, (fullTotalDeriv i (prolongDerivLB A (B.ξ k)) * fullTotalDeriv k F -
        ∑ m : Fin 4, fullTotalDeriv i (A.ξ m) * fullTotalDeriv m (B.ξ k) * fullTotalDeriv k F) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hξ k, mul_comm (fullTotalDeriv k F), sub_mul, Finset.sum_mul]
  rw [hsum, Finset.sum_sub_distrib]; ring

private theorem fullTotalDeriv_commutator_prolongDerivLB (X Y : LieBacklundOp) (i : Fin 4)
    (F : MvPolynomial FullJetVar ℝ) :
    fullTotalDeriv i (⁅prolongDerivLB X, prolongDerivLB Y⁆ F) =
      ⁅prolongDerivLB X, prolongDerivLB Y⁆ (fullTotalDeriv i F) +
        ∑ k : Fin 4, fullTotalDeriv i (⁅X, Y⁆.ξ k) * fullTotalDeriv k F := by
  have hswap (A B : LieBacklundOp) :
      (∑ k : Fin 4, fullTotalDeriv i (A.ξ k) * fullTotalDeriv k (prolongDerivLB B F) -
        ∑ k : Fin 4, ∑ m : Fin 4, fullTotalDeriv i (A.ξ m) * fullTotalDeriv m (B.ξ k) *
          fullTotalDeriv k F) =
      ∑ k : Fin 4, fullTotalDeriv i (A.ξ k) * prolongDerivLB B (fullTotalDeriv k F) := by
    have hd : (∑ k : Fin 4, fullTotalDeriv i (A.ξ k) * fullTotalDeriv k (prolongDerivLB B F)) =
        ∑ k : Fin 4, fullTotalDeriv i (A.ξ k) * prolongDerivLB B (fullTotalDeriv k F) +
          ∑ k : Fin 4, ∑ m : Fin 4, fullTotalDeriv i (A.ξ k) *
            (fullTotalDeriv k (B.ξ m) * fullTotalDeriv m F) := by
      simp_rw [fullTotalDeriv_prolongDerivLB B _ F, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have hflip : (∑ k : Fin 4, ∑ m : Fin 4, fullTotalDeriv i (A.ξ k) *
          (fullTotalDeriv k (B.ξ m) * fullTotalDeriv m F)) =
        ∑ k : Fin 4, ∑ m : Fin 4, fullTotalDeriv i (A.ξ m) * fullTotalDeriv m (B.ξ k) *
          fullTotalDeriv k F := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hd, hflip]; ring
  have hXY := fullTotalDeriv_comp_prolongDerivLB X Y i F
  have hYX := fullTotalDeriv_comp_prolongDerivLB Y X i F
  have h1 := hswap X Y; have h2 := hswap Y X
  simp only [Derivation.commutator_apply, map_sub, LieBacklundOp.bracket_ξ, sub_mul,
    Finset.sum_sub_distrib]
  linear_combination hXY - hYX + h1 - h2

/-- `prolongDerivLB` preserves the Lie bracket. -/
theorem prolongDerivLB_bracket (X Y : LieBacklundOp) (F : MvPolynomial FullJetVar ℝ) :
    prolongDerivLB ⁅X, Y⁆ F =
      prolongDerivLB X (prolongDerivLB Y F) - prolongDerivLB Y (prolongDerivLB X F) := by
  have hder : prolongDerivLB ⁅X, Y⁆ = ⁅prolongDerivLB X, prolongDerivLB Y⁆ := by
    refine MvPolynomial.derivation_ext fun v ↦ ?_; cases v with
    | base i => simp [Derivation.commutator_apply]
    | uDeriv α =>
      have hcomm (n : ℕ) : ∀ β : Fin 4 → ℕ, (∑ m : Fin 4, β m) = n →
          prolongDerivLB ⁅X, Y⁆ (MvPolynomial.X (FullJetVar.uDeriv β)) =
            ⁅prolongDerivLB X, prolongDerivLB Y⁆ (MvPolynomial.X (FullJetVar.uDeriv β)) := by
        induction n with
        | zero => intro β hβ; rw [fin4_idx_zero hβ]; simp [Derivation.commutator_apply]
        | succ n ih =>
          intro β hβ; rcases fin4_idx_decomp hβ with ⟨i, γ, hβγ, hγ⟩
          let uγ : MvPolynomial FullJetVar ℝ := MvPolynomial.X (FullJetVar.uDeriv γ)
          have hL := fullTotalDeriv_prolongDerivLB ⁅X, Y⁆ i uγ
          have hC := fullTotalDeriv_commutator_prolongDerivLB X Y i uγ
          have heq : prolongDerivLB ⁅X, Y⁆ (fullTotalDeriv i uγ) =
              ⁅prolongDerivLB X, prolongDerivLB Y⁆ (fullTotalDeriv i uγ) := by
            linear_combination -hL + hC + congrArg (fullTotalDeriv i) (ih γ hγ)
          simpa [uγ, hβγ, fullTotalDeriv_uDeriv] using heq
      exact hcomm (∑ m : Fin 4, α m) α rfl
  simpa [Derivation.commutator_apply] using
    congrArg (fun d : Derivation ℝ (MvPolynomial FullJetVar ℝ) _ ↦ d F) hder

/-- Faithfulness of `prolongDerivLB : LieBacklundOp → Derivation ℝ ...`. -/
theorem prolongDerivLB_injective : Function.Injective prolongDerivLB := by
  intro X Y h; refine LieBacklundOp.ext (funext fun i ↦ ?_) ?_
  · simpa using congrArg (fun d : Derivation ℝ (MvPolynomial FullJetVar ℝ) _ ↦
      d (MvPolynomial.X (FullJetVar.base i))) h
  · simpa using congrArg (fun d : Derivation ℝ (MvPolynomial FullJetVar ℝ) _ ↦ d fullJetU0) h

instance : LieRing LieBacklundOp where
  lie_add X Y Z := prolongDerivLB_injective <| DFunLike.ext _ _ fun F ↦ by
    simp [prolongDerivLB_add_op, prolongDerivLB_bracket, map_add]; ring
  add_lie X Y Z := prolongDerivLB_injective <| DFunLike.ext _ _ fun F ↦ by
    simp [prolongDerivLB_add_op, prolongDerivLB_bracket, map_add]; ring
  lie_self X := prolongDerivLB_injective <| DFunLike.ext _ _ fun F ↦ by
    simp [prolongDerivLB_zero_op, prolongDerivLB_bracket]
  leibniz_lie X Y Z := prolongDerivLB_injective <| DFunLike.ext _ _ fun F ↦ by
    simp [prolongDerivLB_add_op, prolongDerivLB_bracket, map_sub]; ring

instance : LieAlgebra ℝ LieBacklundOp where
  lie_smul c X Y := prolongDerivLB_injective <| DFunLike.ext _ _ fun F ↦ by
    simp only [prolongDerivLB_smul_apply, prolongDerivLB_bracket, Derivation.map_smul, smul_sub]

private theorem prolongDeriv_liftBase (X : AffinePointVF) (p : MvPolynomial (Fin 4) ℝ) :
    prolongDeriv X (fullLiftBase p) =
      fullLiftBase (∑ j : Fin 4, X.ξ j * MvPolynomial.pderiv j p) := by
  rw [prolongDeriv]; induction p using MvPolynomial.induction_on with
  | C a => simp [fullLiftBase_eq]
  | add p q hp hq =>
    simp only [fullLiftBase_eq, map_add, mul_add, Finset.sum_add_distrib] at hp hq ⊢; rw [hp, hq]
  | mul_X p k hp =>
    simp only [fullLiftBase_eq, map_mul, MvPolynomial.rename_X, Derivation.leibniz,
      prolongDerivLB_base, AffinePointVF.toLieBacklund_ξ, smul_eq_mul, MvPolynomial.pderiv_X,
      mul_add, Finset.sum_add_distrib] at hp ⊢
    have hdelta : (∑ x : Fin 4, X.ξ x *
        (p * (Pi.single x (1 : MvPolynomial (Fin 4) ℝ) :
          Fin 4 → MvPolynomial (Fin 4) ℝ) k)) = p * X.ξ k := by
      rw [Finset.sum_eq_single k]
      · simp [mul_comm]
      · intro x _ hxk; simp [Pi.single_eq_of_ne (Ne.symm hxk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hsum2 : MvPolynomial.X (FullJetVar.base k) *
        (MvPolynomial.rename FullJetVar.base) (∑ j, X.ξ j * MvPolynomial.pderiv j p) =
        (MvPolynomial.rename FullJetVar.base)
          (∑ x, X.ξ x * (MvPolynomial.X k * MvPolynomial.pderiv x p)) := by
      simp only [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_mul, MvPolynomial.rename_X]; ring
    rw [hp, hdelta, map_add, map_mul, hsum2, add_comm]

/-- Compatibility of `AffinePointVF.toLieBacklund` with Lie brackets. -/
theorem toLieBacklund_bracket (X Y : AffinePointVF) :
    ⁅X, Y⁆.toLieBacklund = ⁅X.toLieBacklund, Y.toLieBacklund⁆ := by
  refine LieBacklundOp.ext (funext fun i ↦ ?_) ?_
  · simp only [AffinePointVF.toLieBacklund_ξ, LieBacklundOp.bracket_ξ]
    rw [← prolongDeriv, prolongDeriv_liftBase, ← prolongDeriv, prolongDeriv_liftBase]
    exact MvPolynomial.funext fun f ↦ by
      simp [fullLiftBase_eq, MvPolynomial.eval_rename, AffinePointVF.eval_bracket_ξ,
        Finset.sum_sub_distrib]
  · simp only [AffinePointVF.toLieBacklund_η, LieBacklundOp.bracket_η, Derivation.leibniz,
      prolongDerivLB_jetU0, smul_eq_mul]
    rw [← prolongDeriv, prolongDeriv_liftBase, ← prolongDeriv, prolongDeriv_liftBase]
    exact MvPolynomial.funext fun f ↦ by
      simp [fullLiftBase_eq, MvPolynomial.eval_rename, AffinePointVF.eval_bracket_f]; ring

/-- Bracket compatibility of infinite prolongation on `AffinePointVF`. -/
theorem prolongDeriv_bracket (X Y : AffinePointVF) (F : MvPolynomial FullJetVar ℝ) :
    prolongDeriv ⁅X, Y⁆ F =
      prolongDeriv X (prolongDeriv Y F) - prolongDeriv Y (prolongDeriv X F) := by
  rw [prolongDeriv, toLieBacklund_bracket, prolongDerivLB_bracket]; rfl

/-! ### 4. Infinitesimal Flux Transformation, Association Criterion, and Invariance Preservation -/

/-- Infinitesimal conservation-law transformation of `T` along a Lie–Bäcklund operator `X`. -/
@[expose] def transformFlux (X : LieBacklundOp) (T : JetFlux) : JetFlux :=
  fun i ↦ -(prolongDerivLB X (T i)) +
    ∑ j : Fin 4, fullTotalDeriv j (X.ξ i) * T j -
    (∑ j : Fin 4, fullTotalDeriv j (X.ξ j)) * T i

/-- Association operator `assocAction X T = -transformFlux X T` measuring infinitesimal change of
the conserved form along `X`. -/
@[expose] def assocAction (X : LieBacklundOp) (T : JetFlux) : JetFlux := -transformFlux X T

/-- Componentwise expansion of `assocAction X T i`. -/
theorem assocAction_apply (X : LieBacklundOp) (T : JetFlux) (i : Fin 4) :
    assocAction X T i = prolongDerivLB X (T i) - ∑ j : Fin 4, fullTotalDeriv j (X.ξ i) * T j +
      (∑ j : Fin 4, fullTotalDeriv j (X.ξ j)) * T i := by simp [assocAction, transformFlux]; ring

@[simp] theorem assocAction_zero_left (T : JetFlux) : assocAction 0 T = 0 :=
  funext fun i ↦ by simp [assocAction_apply, prolongDerivLB_zero_op]
@[simp] theorem assocAction_add_left (X Y : LieBacklundOp) (T : JetFlux) :
    assocAction (X + Y) T = assocAction X T + assocAction Y T := funext fun i ↦ by
  simp only [assocAction_apply, prolongDerivLB_add_op, add_apply, LieBacklundOp.add_ξ,
    Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring
@[simp] theorem assocAction_smul_left (c : ℝ) (X : LieBacklundOp) (T : JetFlux) :
    assocAction (c • X) T = c • assocAction X T := funext fun i ↦ by
  simp only [assocAction_apply, prolongDerivLB_smul_apply, LieBacklundOp.smul_ξ,
    Derivation.map_smul, Pi.smul_apply, smul_sub, smul_add, smul_mul_assoc, ← Finset.smul_sum]
@[simp] theorem assocAction_zero_right (X : LieBacklundOp) : assocAction X 0 = 0 :=
  funext fun i ↦ by simp [assocAction_apply]
@[simp] theorem assocAction_add_right (X : LieBacklundOp) (T₁ T₂ : JetFlux) :
    assocAction X (T₁ + T₂) = assocAction X T₁ + assocAction X T₂ := funext fun i ↦ by
  simp only [assocAction_apply, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]; ring
@[simp] theorem assocAction_smul_right (X : LieBacklundOp) (c : ℝ) (T : JetFlux) :
    assocAction X (c • T) = c • assocAction X T := funext fun i ↦ by
  simp only [assocAction_apply, Pi.smul_apply, Derivation.map_smul, smul_add, smul_sub,
    Finset.smul_sum, ← mul_smul_comm]

/-- `X` is associated with `T` (`assocAction X T = 0`). -/
@[expose] def IsAssociatedOp (X : LieBacklundOp) (T : JetFlux) : Prop := assocAction X T = 0

/-- `X` is associated with `T` modulo trivial conserved vectors. -/
@[expose] def IsAssociatedModTrivial (X : LieBacklundOp) (T : JetFlux) : Prop :=
  IsTrivialJetFlux (assocAction X T)

/-- Symmetry condition `X(heatJetPoly) ∈ heatDiffIdeal` for a Lie–Bäcklund operator. -/
@[expose]
def IsSymmetryLB (X : LieBacklundOp) : Prop := prolongDerivLB X heatJetPoly ∈ heatDiffIdeal

/-- Total divergence identity for the infinitesimally transformed flux `transformFlux X T`. -/
theorem totalDiv_transformFlux (X : LieBacklundOp) (T : JetFlux) :
    totalDiv (transformFlux X T) =
      -(prolongDerivLB X (totalDiv T) + (∑ j : Fin 4, fullTotalDeriv j (X.ξ j)) * totalDiv T) := by
  simp only [totalDiv, transformFlux, map_sum, map_sub, map_add, map_neg, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp_rw [fullTotalDeriv_prolongDerivLB X _ _, Finset.sum_add_distrib, Finset.mul_sum]
  have hcancel1 : (∑ i : Fin 4, ∑ k : Fin 4, fullTotalDeriv i (X.ξ k) * fullTotalDeriv k (T i)) =
      ∑ i : Fin 4, ∑ j : Fin 4, fullTotalDeriv j (X.ξ i) * fullTotalDeriv i (T j) := Finset.sum_comm
  have hcancel2 : (∑ i : Fin 4, ∑ j : Fin 4, T j * fullTotalDeriv i (fullTotalDeriv j (X.ξ i))) =
      ∑ i : Fin 4, ∑ j : Fin 4, T i * fullTotalDeriv i (fullTotalDeriv j (X.ξ j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [fullTotalDeriv_comm i j (X.ξ i)]
  rw [hcancel1, hcancel2]; ring

/-- Any Lie–Bäcklund symmetry `X` preserves the differential ideal `heatDiffIdeal`. -/
theorem prolongDerivLB_mem_heatDiffIdeal {X : LieBacklundOp} (hX : IsSymmetryLB X)
    {P : MvPolynomial FullJetVar ℝ} (hP : P ∈ heatDiffIdeal) :
    prolongDerivLB X P ∈ heatDiffIdeal := by
  have hgen (n : ℕ) : ∀ α : Fin 4 → ℕ, (∑ m : Fin 4, α m) = n →
      prolongDerivLB X (fullTotalIter α heatJetPoly) ∈ heatDiffIdeal := by
    induction n with
    | zero => intro α hα; rw [fin4_idx_zero hα]; simpa [IsSymmetryLB] using hX
    | succ n ih =>
      intro α hα; rcases fin4_idx_decomp hα with ⟨i, β, hαβ, hβ⟩
      rw [hαβ, ← fullTotalDeriv_fullTotalIter,
        eq_sub_of_add_eq (fullTotalDeriv_prolongDerivLB X i (fullTotalIter β heatJetPoly)).symm]
      exact Ideal.sub_mem _ (fullTotalDeriv_mem_heatDiffIdeal (ih β hβ) i)
        (Submodule.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _
          (fullTotalDeriv_mem_heatDiffIdeal (Ideal.subset_span ⟨β, rfl⟩) k))
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
    simpa [map_add] using Ideal.add_mem _ ha hb) (fun r a ha hia ↦ ?_) hP
  · rintro _ ⟨α, rfl⟩; exact hgen (∑ m : Fin 4, α m) α rfl
  · change prolongDerivLB X (r * a) ∈ heatDiffIdeal
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hia) (Ideal.mul_mem_right _ _ ha)

/-- Any Lie–Bäcklund symmetry `X` maps trivial conserved vectors to trivial conserved vectors. -/
theorem isTrivialJetFlux_transformFlux {X : LieBacklundOp} (hX : IsSymmetryLB X)
    {S : JetFlux} (hS : IsTrivialJetFlux S) : IsTrivialJetFlux (transformFlux X S) := by
  rcases hS with ⟨S₁, S₂, rfl, hS₁, hS₂⟩
  have hadd : transformFlux X (S₁ + S₂) = transformFlux X S₁ + transformFlux X S₂ :=
    funext fun i ↦ by simp only [transformFlux, Pi.add_apply, map_add, mul_add,
      Finset.sum_add_distrib]; ring
  rw [hadd]
  refine isTrivialJetFlux_add (isTrivialJetFlux_of_heatDiffIdeal fun i ↦ ?_)
    (isTrivialJetFlux_of_nullDiv ?_)
  · simp only [transformFlux]
    exact Ideal.sub_mem _ (Ideal.add_mem _ (Submodule.neg_mem _ (prolongDerivLB_mem_heatDiffIdeal hX
      (hS₁ i))) (Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hS₁ j)))
      (Ideal.mul_mem_left _ _ (hS₁ i))
  · rw [IsNullDivFlux, totalDiv_transformFlux, hS₂, map_zero, mul_zero, add_zero, neg_zero]

/-- If `X` is a Lie–Bäcklund symmetry and `totalDiv T ∈ heatDiffIdeal`, then `transformFlux X T`
is a conserved vector. -/
theorem isHeatConservedVec_transformFlux {X : LieBacklundOp} (hX : IsSymmetryLB X)
    {T : JetFlux} (hT : totalDiv T ∈ heatDiffIdeal) : IsHeatConservedVec (transformFlux X T) :=
  isHeatConservedVec_of_totalDiv_mem_heatDiffIdeal <| by
    rw [totalDiv_transformFlux]
    exact Submodule.neg_mem _ (Ideal.add_mem _ (prolongDerivLB_mem_heatDiffIdeal hX hT)
      (Ideal.mul_mem_left _ _ hT))

/-- Exact Lie derivative of `conservedForm` along a 1-parameter infinitesimal transformation. -/
theorem hasDerivAt_conservedForm_pullback {n : ℕ}
    {Tfam : ℝ → Fin (n + 1) → ℝ} {T XT : Fin (n + 1) → ℝ}
    (hT0 : Tfam 0 = T) (hT : ∀ i, HasDerivAt (fun ε ↦ Tfam ε i) (XT i) 0)
    {J : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hJ0 : J 0 = 1)
    (hJ : ∀ i j, HasDerivAt (fun ε ↦ J ε i j) (M i j) 0)
    (v : Fin n → Fin (n + 1) → ℝ) :
    HasDerivAt (fun ε ↦ (conservedForm (Tfam ε)).compLinearMap (J ε).mulVecLin v)
      (conservedForm (XT - M.mulVec T + Matrix.trace M • T) v) 0 := by
  let N : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun ε ↦ Matrix.of (Fin.cons (Tfam ε) (fun j ↦ (J ε).mulVec (v j)))
  let N' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of (Fin.cons XT (fun j ↦ M.mulVec (v j)))
  let N₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of (Fin.cons T v)
  have hN0 : N 0 = N₀ := by
    ext r c; cases r using Fin.cases with | zero => simp [N, N₀, hT0] | succ j => simp [N, N₀, hJ0]
  have hN_entry (r c : Fin (n + 1)) : HasDerivAt (fun ε ↦ N ε r c) (N' r c) 0 := by
    cases r using Fin.cases with
    | zero => simpa [N, N'] using hT c
    | succ j =>
      simp only [N, N', Matrix.of_apply, Fin.cons_succ, Matrix.mulVec, dotProduct]
      exact HasDerivAt.fun_sum fun k _ ↦ (hJ c k).mul_const (v j k)
  have hdet := matrix_hasDerivAt_det hN0 hN_entry
  have htrace : Matrix.trace (Matrix.adjugate N₀ * N') =
      conservedForm (XT - M.mulVec T + Matrix.trace M • T) v := by
    rw [show N' = (N' - N₀ * Mᵀ) + N₀ * Mᵀ from (sub_add_cancel _ _).symm,
      Matrix.mul_add, Matrix.trace_add]
    have hterm2 : Matrix.trace (Matrix.adjugate N₀ * (N₀ * Mᵀ)) =
        conservedForm (Matrix.trace M • T) v := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul, mul_comm, ← smul_eq_mul]
      simp [N₀, conservedForm_apply]
    have hterm1 : Matrix.trace (Matrix.adjugate N₀ * (N' - N₀ * Mᵀ)) =
        conservedForm (XT - M.mulVec T) v := by
      rw [← Matrix.sum_det_updateRow_eq_trace_adjugate_mul, Fin.sum_univ_succ]
      have h0 : (N₀.updateRow 0 ((N' - N₀ * Mᵀ) 0)).det = conservedForm (XT - M.mulVec T) v := by
        have hmat : N₀.updateRow 0 ((N' - N₀ * Mᵀ) 0) =
            Matrix.of (Fin.cons (XT - M.mulVec T) v) := by
          ext r c; cases r using Fin.cases with
          | zero => simp [N₀, N', Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
          | succ j => simp [N₀]
        rw [hmat, conservedForm_apply]
      have hsuc (j : Fin n) : (N₀.updateRow j.succ ((N' - N₀ * Mᵀ) j.succ)).det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero j.succ fun c ↦ by
          simp [N₀, N', Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      simp [h0, hsuc]
    rw [hterm1, hterm2, ← add_apply, ← conservedForm_add]
  rwa [htrace] at hdet

/-- Vanishing of the first-order derivative of the pulled-back conserved `3`-form along the
prolonged flow of `X` is equivalent to `fullEvalJet u x (assocAction X T i) = 0` for all `i`
(`(3+1)`-D heat-equation specialization of Theorem 1.2, `main.tex:197-207`). -/
theorem theorem_1_2_invariance_iff_assocAction {T : JetFlux} {X : LieBacklundOp}
    {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    {Tfam : ℝ → Fin 4 → ℝ} (hT0 : Tfam 0 = fun i ↦ fullEvalJet u x (T i))
    (hT : ∀ i, HasDerivAt (fun ε ↦ Tfam ε i) (fullEvalJet u x (prolongDerivLB X (T i))) 0)
    {J : ℝ → Matrix (Fin 4) (Fin 4) ℝ} (hJ0 : J 0 = 1)
    (hJ : ∀ i j, HasDerivAt (fun ε ↦ J ε i j) (fullEvalJet u x (fullTotalDeriv j (X.ξ i))) 0) :
    (∀ v : Fin 3 → Fin 4 → ℝ,
      deriv (fun ε ↦ (conservedForm (Tfam ε)).compLinearMap (J ε).mulVecLin v) 0 = 0) ↔
      ∀ i, fullEvalJet u x (assocAction X T i) = 0 := by
  let XT : Fin 4 → ℝ := fun i ↦ fullEvalJet u x (prolongDerivLB X (T i))
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ fullEvalJet u x (fullTotalDeriv j (X.ξ i))
  have hderiv (v : Fin 3 → Fin 4 → ℝ) :
      deriv (fun ε ↦ (conservedForm (Tfam ε)).compLinearMap (J ε).mulVecLin v) 0 =
        conservedForm (XT - M.mulVec (fun i ↦ fullEvalJet u x (T i)) +
          Matrix.trace M • (fun i ↦ fullEvalJet u x (T i))) v :=
    (hasDerivAt_conservedForm_pullback hT0 hT hJ0 hJ v).deriv
  have hvec : (XT - M.mulVec (fun i ↦ fullEvalJet u x (T i)) +
      Matrix.trace M • (fun i ↦ fullEvalJet u x (T i))) =
      fun i ↦ fullEvalJet u x (assocAction X T i) := funext fun i ↦ by
    simp [XT, M, assocAction_apply, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag_apply]
  simp_rw [hderiv, hvec]
  constructor
  · intro h
    have h0 : conservedForm (fun i ↦ fullEvalJet u x (assocAction X T i)) = 0 :=
      AlternatingMap.ext h
    rw [conservedForm_eq_zero_iff] at h0; exact congrFun h0
  · intro h v; rw [show (fun i ↦ fullEvalJet u x (assocAction X T i)) = 0 from funext h,
      conservedForm_zero]; rfl

/-! ### 5. Repaired Theorem 1.1 (Kara–Mahomed Invariance Preservation) -/

private noncomputable def assocSym (A B : LieBacklundOp) (T : JetFlux) (i : Fin 4) :
    MvPolynomial FullJetVar ℝ :=
  let divZ (Z : LieBacklundOp) := ∑ j : Fin 4, fullTotalDeriv j (Z.ξ j);
  -(∑ j : Fin 4, fullTotalDeriv j (B.ξ i) * prolongDerivLB A (T j) +
    ∑ j : Fin 4, fullTotalDeriv j (A.ξ i) * prolongDerivLB B (T j)) +
  (divZ B * prolongDerivLB A (T i) + divZ A * prolongDerivLB B (T i)) +
  (∑ j : Fin 4, ∑ k : Fin 4, fullTotalDeriv j (A.ξ k) * fullTotalDeriv k (B.ξ i) * T j +
    ∑ j : Fin 4, ∑ k : Fin 4, fullTotalDeriv j (A.ξ i) * fullTotalDeriv k (B.ξ j) * T k) -
  (∑ j : Fin 4, ∑ k : Fin 4, fullTotalDeriv j (A.ξ k) * fullTotalDeriv k (B.ξ j)) * T i -
  (∑ j : Fin 4, fullTotalDeriv j (A.ξ i) * divZ B * T j +
    ∑ j : Fin 4, fullTotalDeriv j (B.ξ i) * divZ A * T j) +
  divZ A * divZ B * T i

private theorem assocSym_comm (X Y : LieBacklundOp) (T : JetFlux) (i : Fin 4) :
    assocSym X Y T i = assocSym Y X T i := by
  have h1 : (∑ j : Fin 4, ∑ k : Fin 4, fullTotalDeriv j (X.ξ k) * fullTotalDeriv k (Y.ξ i) * T j) =
      ∑ j : Fin 4, ∑ k : Fin 4, fullTotalDeriv j (Y.ξ i) * fullTotalDeriv k (X.ξ j) * T k :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h2 : (∑ j : Fin 4, ∑ k : Fin 4, fullTotalDeriv j (Y.ξ k) * fullTotalDeriv k (X.ξ i) * T j) =
      ∑ j : Fin 4, ∑ k : Fin 4, fullTotalDeriv j (X.ξ i) * fullTotalDeriv k (Y.ξ j) * T k :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h3 : (∑ j : Fin 4, ∑ k : Fin 4, fullTotalDeriv j (X.ξ k) * fullTotalDeriv k (Y.ξ j)) =
      ∑ j : Fin 4, ∑ k : Fin 4, fullTotalDeriv j (Y.ξ k) * fullTotalDeriv k (X.ξ j) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp only [assocSym]; rw [h1, h2, h3]; ring

private theorem assocAction_comp_eq (A B : LieBacklundOp) (T : JetFlux) (i : Fin 4) :
    assocAction A (assocAction B T) i =
      prolongDerivLB A (prolongDerivLB B (T i)) -
      ∑ j : Fin 4, fullTotalDeriv j (prolongDerivLB A (B.ξ i)) * T j +
      (∑ j : Fin 4, fullTotalDeriv j (prolongDerivLB A (B.ξ j))) * T i +
      assocSym A B T i := by
  have hpk (j : Fin 4) := eq_sub_of_add_eq (fullTotalDeriv_prolongDerivLB A j (B.ξ i)).symm
  have hpd (j : Fin 4) := eq_sub_of_add_eq (fullTotalDeriv_prolongDerivLB A j (B.ξ j)).symm
  simp only [assocAction_apply, assocSym, map_add, map_sub, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin 4, T j * prolongDerivLB A (fullTotalDeriv j (B.ξ i))) =
      ∑ j : Fin 4, (fullTotalDeriv j (prolongDerivLB A (B.ξ i)) * T j -
        ∑ k : Fin 4, fullTotalDeriv j (A.ξ k) * fullTotalDeriv k (B.ξ i) * T j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hpk j, mul_comm (T j), sub_mul, Finset.sum_mul]
  have hs2 : (∑ j : Fin 4, prolongDerivLB A (fullTotalDeriv j (B.ξ j))) =
      ∑ j : Fin 4, (fullTotalDeriv j (prolongDerivLB A (B.ξ j)) -
        ∑ k : Fin 4, fullTotalDeriv j (A.ξ k) * fullTotalDeriv k (B.ξ j)) :=
    Finset.sum_congr rfl fun j _ ↦ hpd j
  have hA3 : (∑ x : Fin 4, ∑ k : Fin 4,
      fullTotalDeriv k (A.ξ k) * (fullTotalDeriv x (B.ξ i) * T x)) =
      ∑ x : Fin 4, ∑ k : Fin 4, fullTotalDeriv x (B.ξ i) * (fullTotalDeriv k (A.ξ k) * T x) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB1 : (∑ x : Fin 4, fullTotalDeriv x (B.ξ x) * prolongDerivLB A (T i)) =
      ∑ x : Fin 4, prolongDerivLB A (T i) * fullTotalDeriv x (B.ξ x) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hB2 : (∑ x : Fin 4, fullTotalDeriv x (A.ξ x) * prolongDerivLB B (T i)) =
      ∑ x : Fin 4, prolongDerivLB B (T i) * fullTotalDeriv x (A.ξ x) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hs1, hs2]; simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc]
  rw [hA3, hB1, hB2]; ring_nf

/-- Exact commutator identity: `[A_X, A_Y] = A_{[X, Y]}`. -/
theorem assocAction_commutator (X Y : LieBacklundOp) (T : JetFlux) :
    assocAction X (assocAction Y T) - assocAction Y (assocAction X T) = assocAction ⁅X, Y⁆ T := by
  funext i
  rw [Pi.sub_apply, assocAction_comp_eq X Y T i, assocAction_comp_eq Y X T i,
    assocSym_comm X Y T i, assocAction_apply, prolongDerivLB_bracket]
  simp only [LieBacklundOp.bracket_ξ, map_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  ring

/-- If `Y` is strictly associated with `T` and `⁅X, Y⁆ = b • Y`, then `Y` remains strictly
associated with `transformFlux X T` (`(3+1)`-D heat-equation specialization of repaired
Theorem 1.1, `main.tex:195`). -/
theorem theorem_1_1_repaired {X Y : LieBacklundOp} {T : JetFlux} {b : ℝ}
    (hY : IsAssociatedOp Y T) (hLie : ⁅X, Y⁆ = b • Y) :
    IsAssociatedOp Y (transformFlux X T) := by
  have htr : transformFlux X T = -assocAction X T :=
    funext fun i ↦ by simp [assocAction, transformFlux]
  rw [IsAssociatedOp, htr,
    show assocAction Y (-assocAction X T) = -assocAction Y (assocAction X T) by
      simpa using assocAction_smul_right Y (-1 : ℝ) (assocAction X T), neg_eq_zero]
  have hcomm := assocAction_commutator X Y T
  rw [IsAssociatedOp] at hY
  rw [hY, assocAction_zero_right, zero_sub, hLie, assocAction_smul_left, hY, smul_zero] at hcomm
  exact neg_eq_zero.mp hcomm

/-- If `X` is a Lie–Bäcklund symmetry of the heat equation, `Y` is associated with `T` modulo
trivial conserved vectors, and `⁅X, Y⁆ = b • Y`, then `Y` remains associated with
`transformFlux X T` modulo trivial conserved vectors (`(3+1)`-D heat-equation specialization of
repaired Theorem 1.1, `main.tex:195`). -/
theorem theorem_1_1_repaired_mod_trivial {X Y : LieBacklundOp} {T : JetFlux} {b : ℝ}
    (hX : IsSymmetryLB X) (hY : IsAssociatedModTrivial Y T) (hLie : ⁅X, Y⁆ = b • Y) :
    IsAssociatedModTrivial Y (transformFlux X T) := by
  rw [IsAssociatedModTrivial] at hY ⊢
  have hcomm := assocAction_commutator X Y T
  rw [hLie, assocAction_smul_left] at hcomm
  have htr (Z : LieBacklundOp) (S : JetFlux) : transformFlux Z S = -assocAction Z S :=
    funext fun i ↦ by simp [assocAction, transformFlux]
  have heq : assocAction Y (transformFlux X T) =
      transformFlux X (assocAction Y T) + b • assocAction Y T := by
    rw [htr X T, htr X (assocAction Y T),
      show assocAction Y (-assocAction X T) = -assocAction Y (assocAction X T) by
        simpa using assocAction_smul_right Y (-1 : ℝ) (assocAction X T), ← hcomm]; abel
  rw [heq]
  exact isTrivialJetFlux_add (isTrivialJetFlux_transformFlux hX hY) (isTrivialJetFlux_smul b hY)

/-- Strict association preservation specialized to affine point vector fields `X Y`. -/
theorem theorem_1_1_repaired_affine {X Y : AffinePointVF} {T : JetFlux} {b : ℝ}
    (hY : IsAssociatedOp Y.toLieBacklund T) (hLie : ⁅X, Y⁆ = b • Y) :
    IsAssociatedOp Y.toLieBacklund (transformFlux X.toLieBacklund T) := by
  refine theorem_1_1_repaired (b := b) hY ?_
  rw [← toLieBacklund_bracket, hLie]; exact AffinePointVF.toLieBacklund.map_smul b Y

/-! ### 6. Intended-Domain Non-Vacuity Benchmarks -/

/-- Canonical mass conserved vector `(-u, u_x, u_y, u_z)` of the `(3+1)`-dimensional diffusion
equation. -/
@[expose] def heatMassFlux : JetFlux := ![-fullJetU0, fullJetU1 1, fullJetU1 2, fullJetU1 3]

/-- `heatMassFlux` admits the characteristic multiplier `-1`. -/
theorem hasHeatMultiplier_heatMassFlux : HasHeatMultiplier heatMassFlux (-1) := by
  rw [HasHeatMultiplier, totalDiv, Fin.sum_univ_four]
  simp only [heatMassFlux, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_neg, fullJetU0_eq, fullJetU1_eq, fullTotalDeriv_uDeriv, zero_add]
  simp [heatJetPoly_eq, fullJetU1_eq, fullJetU2_eq]; ring

/-- `heatMassFlux` is a conserved vector for the `(3+1)`-dimensional diffusion equation. -/
theorem isHeatConservedVec_heatMassFlux : IsHeatConservedVec heatMassFlux :=
  isHeatConservedVec_of_hasHeatMultiplier hasHeatMultiplier_heatMassFlux

/-- Every canonical point symmetry generator `ptGen k` is a Lie–Bäcklund symmetry. -/
theorem isSymmetryLB_ptGen (k : Fin 13) : IsSymmetryLB (ptGen k).toLieBacklund := by
  rw [IsSymmetryLB, ← prolongDeriv, prolongDeriv_heatJetPoly, pr2PolyApply_ptGen_heatJetPoly]
  exact Ideal.mul_mem_left _ _ heatJetPoly_mem_heatDiffIdeal

private theorem fullTotalIter_uDeriv (α β : Fin 4 → ℕ) :
    fullTotalIter α (MvPolynomial.X (FullJetVar.uDeriv β)) =
      MvPolynomial.X (FullJetVar.uDeriv (β + α)) := by
  have hstep (i : Fin 4) (d : ℕ) (γ : Fin 4 → ℕ) :
      (fullTotalDeriv i)^[d] (MvPolynomial.X (FullJetVar.uDeriv γ)) =
        MvPolynomial.X (FullJetVar.uDeriv (γ + Pi.single i d)) := by
    induction d generalizing γ with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply, fullTotalDeriv_uDeriv, ih]
      refine congrArg (MvPolynomial.X ∘ FullJetVar.uDeriv) (funext fun j ↦ ?_)
      by_cases hj : j = i <;> simp [hj]; omega
  rw [fullTotalIter, hstep, hstep, hstep, hstep]
  exact congrArg (MvPolynomial.X ∘ FullJetVar.uDeriv) (funext fun j ↦ by fin_cases j <;> simp)

/-- Second-order generalized symmetry `U_{xx} ∂_U` satisfies `IsSymmetryLB`. -/
theorem isSymmetryLB_uxx : IsSymmetryLB ⟨0, fullJetU2 1 1⟩ := by
  have hcoeff (α : Fin 4 → ℕ) :
      prolongDerivLB ⟨0, fullJetU2 1 1⟩ (MvPolynomial.X (FullJetVar.uDeriv α)) =
        fullTotalIter α (fullJetU2 1 1) := by
    rw [prolongDerivLB_uDeriv, prolongCoeffLB, prolongChar]; simp
  have hs : (Pi.single 1 2 : Fin 4 → ℕ) = Pi.single 1 1 + Pi.single 1 1 :=
    funext fun j ↦ by fin_cases j <;> simp
  have hcomm (γ : Fin 4 → ℕ) :
      γ + (Pi.single 1 1 + Pi.single 1 1) = (Pi.single 1 1 + Pi.single 1 1) + γ := add_comm _ _
  have heq : prolongDerivLB ⟨0, fullJetU2 1 1⟩ heatJetPoly =
      fullTotalIter (Pi.single 1 2) heatJetPoly := by
    rw [heatJetPoly_eq, map_sub, map_add, map_add, fullTotalIter_sub, fullTotalIter_add,
      fullTotalIter_add]
    simp only [fullJetU1_eq, fullJetU2_eq] at hcoeff ⊢
    rw [hcoeff, hcoeff, hcoeff, hcoeff]; simp only [fullTotalIter_uDeriv, hs, hcomm]
  rw [IsSymmetryLB, heq]; exact Ideal.subset_span ⟨Pi.single 1 2, rfl⟩

end

end Papers.arxiv_1712_02117
