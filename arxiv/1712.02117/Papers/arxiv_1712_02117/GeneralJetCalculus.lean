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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_1712_02117.ConservationLawsFoundations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Adjugate

/-!
# Arbitrary-Dimension Jet Calculus, Proposition 1.1, and Definitions 1.1–1.5

This module formalizes the arbitrary-dimension, arbitrary-system preliminaries of Section 1 of
Bashingwa–Kara (`arXiv:1712.02117v1`, `main.tex`, lines 154–186) for an arbitrary differential
equation system `Δ(x, u_{(α)}) = 0` with `n` independent variables and `m` dependent variables,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **General jet space and PDE systems** (`main.tex:154-155`): `GenJetVar`, `GenJetPoly`,
  `genTotalDeriv`, `genTotalIter`, `genPartialDir`, `genPartialIter`, `genEvalJet`,
  `genDiffIdeal`, `IsGenSol`.
- **Definition 1.1 & Proposition 1.1** (`main.tex:157-159, 164-165`): both the smooth-operator
  formulation (`SmoothField`, `IsLinearSystemSymm`, `IsSmoothRecursionOp`,
  `proposition_1_1_smooth`) and the formal differential-ideal formulation (`GenLinDiffOp`,
  `evolSubst`, `IsGenEvolSymm`, `IsGenLinearRecursionOp`, `proposition_1_1_general`) for
  arbitrary linear differential operators `Δ` and `R` not depending on `u` or its derivatives.
- **Definitions 1.2–1.5 & Proposition 1.2** (`main.tex:170-186`): `GenJetFlux`, `genTotalDiv`,
  `IsGenConservedVec` (Definition 1.2), exterior derivative `extDerivConservedForm` of the
  conserved `n`-form (`extDerivConservedForm_eq_smoothDiv_mul_det`, `IsGenConservedForm`,
  `isGenConservedForm_iff_isGenConservedVec`, Definition 1.3), triviality and equivalence
  (`IsGenTrivialFlux`, `IsGenEquivConservedVec`, Definition 1.4), point diffeomorphism pullback
  (`GenPointDiffeo`, `IsGenJetFluxTransform`, `proposition_1_2_pullback_eq_iff`,
  `proposition_1_2_conserved_transform`, Proposition 1.2), and `G`-equivalence
  (`IsGenGEquivFlux`, Definition 1.5).

## Source correspondence

- `main.tex` (`arXiv:1712.02117v1`), Section 1: Eq. `(1.1)` (`main.tex:154-155`), Definition 1.1
  (`main.tex:157-159`), Proposition 1.1 (`main.tex:164-165`), Definition 1.2 (`main.tex:170-172`),
  Definition 1.3 (`main.tex:175-176`), Definition 1.4 (`main.tex:178`), Proposition 1.2
  (`main.tex:180-185`), and Definition 1.5 (`main.tex:186`).

## Formalization notes

- Proposition 1.1 is proved in full generality for arbitrary linear differential operators `Δ` and
  `R` in `n` independent and `m` dependent variables, complementing the `(3+1)`-dimensional
  heat-equation specializations in `WeylCalculus.lean`, `JetCalculus.lean`, and
  `RecursionOperators.lean`.
-/

public section

namespace Papers.arxiv_1712_02117

noncomputable section

open scoped ContDiff Matrix Matrix.Norms.Operator

/-! ### 1. General Jet Space, Total Derivatives, and Differential Systems (Eq. 1.1) -/

/-- Jet variables for `n` independent variables `x_i` (`i : Fin n`) and `m` dependent
variables `u^a` (`a : Fin m`) with multi-index derivatives `u^a_α` (`α : Fin n → ℕ`). -/
inductive GenJetVar (n m : ℕ) : Type
  /-- Base coordinate variable `x_i`. -/
  | base (i : Fin n)
  /-- Dependent partial derivative variable `u^a_α`. -/
  | uDeriv (a : Fin m) (α : Fin n → ℕ)
  deriving DecidableEq

/-- Polynomial differential functions over `n` independent and `m` dependent variables. -/
abbrev GenJetPoly (n m : ℕ) : Type := MvPolynomial (GenJetVar n m) ℝ

/-- Embed a base coordinate polynomial `p ∈ ℝ[x_0, ..., x_{n-1}]` into `GenJetPoly n m`. -/
def genLiftBase {n m : ℕ} (p : MvPolynomial (Fin n) ℝ) : GenJetPoly n m :=
  MvPolynomial.rename GenJetVar.base p

theorem genLiftBase_def {n m : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (genLiftBase p : GenJetPoly n m) = MvPolynomial.rename GenJetVar.base p := by rfl

/-- Dependent variable `u^a` in `GenJetPoly n m`. -/
def genJetU0 {n m : ℕ} (a : Fin m) : GenJetPoly n m :=
  MvPolynomial.X (GenJetVar.uDeriv a 0)

theorem genJetU0_def {n m : ℕ} (a : Fin m) :
    (genJetU0 a : GenJetPoly n m) = MvPolynomial.X (GenJetVar.uDeriv a 0) := by rfl

/-- First-order jet variable `u^a_i` in `GenJetPoly n m`. -/
def genJetU1 {n m : ℕ} (a : Fin m) (i : Fin n) : GenJetPoly n m :=
  MvPolynomial.X (GenJetVar.uDeriv a (Pi.single i 1))

theorem genJetU1_def {n m : ℕ} (a : Fin m) (i : Fin n) :
    (genJetU1 a i : GenJetPoly n m) = MvPolynomial.X (GenJetVar.uDeriv a (Pi.single i 1)) := by rfl

/-- Second-order jet variable `u^a_{i₁ i₂}` in `GenJetPoly n m`. -/
def genJetU2 {n m : ℕ} (a : Fin m) (i₁ i₂ : Fin n) : GenJetPoly n m :=
  MvPolynomial.X (GenJetVar.uDeriv a (Pi.single i₁ 1 + Pi.single i₂ 1))

theorem genJetU2_def {n m : ℕ} (a : Fin m) (i₁ i₂ : Fin n) :
    (genJetU2 a i₁ i₂ : GenJetPoly n m) =
      MvPolynomial.X (GenJetVar.uDeriv a (Pi.single i₁ 1 + Pi.single i₂ 1)) := by rfl

/-- Formal total derivative operator `D_i` on `GenJetPoly n m`. -/
def genTotalDeriv {n m : ℕ} (i : Fin n) :
    Derivation ℝ (GenJetPoly n m) (GenJetPoly n m) :=
  MvPolynomial.mkDerivation ℝ fun v ↦
    match v with
    | GenJetVar.base j => if j = i then 1 else 0
    | GenJetVar.uDeriv a α => MvPolynomial.X (GenJetVar.uDeriv a (α + Pi.single i 1))

@[simp]
theorem genTotalDeriv_base {n m : ℕ} (i j : Fin n) :
    genTotalDeriv (m := m) i (MvPolynomial.X (GenJetVar.base j)) =
      if j = i then 1 else 0 := by
  simp [genTotalDeriv]

@[simp]
theorem genTotalDeriv_uDeriv {n m : ℕ} (i : Fin n) (a : Fin m) (α : Fin n → ℕ) :
    genTotalDeriv i (MvPolynomial.X (GenJetVar.uDeriv a α)) =
      MvPolynomial.X (GenJetVar.uDeriv a (α + Pi.single i 1)) := by
  simp [genTotalDeriv]

@[simp]
theorem genTotalDeriv_liftBase {n m : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    genTotalDeriv (m := m) i (genLiftBase p) = genLiftBase (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [genLiftBase]
  | add p q hp hq =>
    simp only [genLiftBase, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j hp =>
    rw [genLiftBase, map_mul, MvPolynomial.rename_X, Derivation.leibniz, genTotalDeriv_base,
      smul_eq_mul, ← genLiftBase, hp, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, smul_eq_mul]
    simp only [genLiftBase, map_add, map_mul, MvPolynomial.rename_X]
    split_ifs with h <;> simp [h, mul_comm, add_comm]

/-- Commutativity of formal total derivatives `D_i ∘ D_j = D_j ∘ D_i` on `GenJetPoly n m`. -/
theorem genTotalDeriv_comm {n m : ℕ} (i j : Fin n) (P : GenJetPoly n m) :
    genTotalDeriv i (genTotalDeriv j P) = genTotalDeriv j (genTotalDeriv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P v hP =>
    cases v with
    | base k =>
      simp only [Derivation.leibniz, genTotalDeriv_base, smul_eq_mul, map_add, hP]
      split_ifs <;> simp [add_comm, add_left_comm, mul_comm]
    | uDeriv a α =>
      simp only [Derivation.leibniz, genTotalDeriv_uDeriv, smul_eq_mul, map_add, hP]
      rw [add_right_comm α (Pi.single j 1) (Pi.single i 1)]; ring

private def genTotalIterAux {n m : ℕ} :
    ∀ k : ℕ, k ≤ n → (Fin n → ℕ) → GenJetPoly n m → GenJetPoly n m
  | 0, _, _, P => P
  | k + 1, hk, β, P =>
      (genTotalDeriv ⟨k, hk⟩)^[β ⟨k, hk⟩]
        (genTotalIterAux k (Nat.le_of_lt hk) β P)

/-- Iterated formal total derivative `D^β P` along a multi-index `β : Fin n → ℕ`. -/
def genTotalIter {n m : ℕ} (β : Fin n → ℕ) (P : GenJetPoly n m) : GenJetPoly n m :=
  genTotalIterAux n le_rfl β P

private theorem genTotalDeriv_iter_comm {n m : ℕ} (i j : Fin n) (d : ℕ)
    (P : GenJetPoly n m) :
    genTotalDeriv i ((genTotalDeriv j)^[d] P) =
      (genTotalDeriv j)^[d] (genTotalDeriv i P) := by
  induction d generalizing P with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', genTotalDeriv_comm, ih]

private theorem genTotalDeriv_iter_linear {n m : ℕ} (i : Fin n) (d : ℕ) :
    (∀ P Q : GenJetPoly n m, (genTotalDeriv i)^[d] (P + Q) =
      (genTotalDeriv i)^[d] P + (genTotalDeriv i)^[d] Q) ∧
    (∀ c : ℝ, ∀ P : GenJetPoly n m, (genTotalDeriv i)^[d] (c • P) =
      c • (genTotalDeriv i)^[d] P) ∧
    (genTotalDeriv i)^[d] (0 : GenJetPoly n m) = 0 := by
  induction d with
  | zero => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩
  | succ d ih =>
    refine ⟨fun P Q ↦ ?_, fun c P ↦ ?_, ?_⟩
    · simp only [Function.iterate_succ_apply', ih.1, map_add]
    · simp only [Function.iterate_succ_apply', ih.2.1, Derivation.map_smul]
    · simp only [Function.iterate_succ_apply', ih.2.2, map_zero]

private theorem genTotalIterAux_zero {n m : ℕ} (k : ℕ) (hk : k ≤ n) (P : GenJetPoly n m) :
    genTotalIterAux k hk 0 P = P := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [genTotalIterAux] using ih (Nat.le_of_lt hk)

@[simp]
theorem genTotalIter_zero {n m : ℕ} (P : GenJetPoly n m) :
    genTotalIter 0 P = P :=
  genTotalIterAux_zero n le_rfl P

private theorem genTotalIterAux_congr {n m : ℕ} (k : ℕ) (hk : k ≤ n)
    {β₁ β₂ : Fin n → ℕ} (h : ∀ j : Fin n, j.val < k → β₁ j = β₂ j)
    (P : GenJetPoly n m) :
    genTotalIterAux k hk β₁ P = genTotalIterAux k hk β₂ P := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [genTotalIterAux]
    rw [h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    congr 1
    exact ih (Nat.le_of_lt hk) fun j hj ↦ h j (Nat.lt_succ_of_lt hj)

private theorem genTotalDeriv_genTotalIterAux {n m : ℕ} (k : ℕ) (hk : k ≤ n)
    (i : Fin n) (β : Fin n → ℕ) (P : GenJetPoly n m) :
    genTotalDeriv i (genTotalIterAux k hk β P) =
      if i.val < k then genTotalIterAux k hk (β + Pi.single i 1) P
      else genTotalIterAux k hk β (genTotalDeriv i P) := by
  induction k with
  | zero => simp [genTotalIterAux]
  | succ k ih =>
    by_cases hlt : i.val < k + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      simp only [genTotalIterAux]
      by_cases heq : i = ⟨k, hk⟩
      · subst heq
        have hcongr : genTotalIterAux k (Nat.le_of_lt hk) (β + Pi.single ⟨k, hk⟩ 1) P =
            genTotalIterAux k (Nat.le_of_lt hk) β P := by
          refine genTotalIterAux_congr k (Nat.le_of_lt hk) (fun j hj ↦ ?_) P
          have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hj
          simp [hne]
        rw [hcongr, Pi.add_apply, Pi.single_eq_same, Function.iterate_succ_apply']
      · have hik : i.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
          (fun h ↦ heq (Fin.ext h))
        rw [genTotalDeriv_iter_comm, ih (Nat.le_of_lt hk),
          ite_eq_left_iff.mpr fun h ↦ absurd hik h]
        have hne : (⟨k, hk⟩ : Fin n) ≠ i := Ne.symm heq
        simp [hne]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      have hnik : ¬ i.val < k := fun h ↦ hlt (Nat.lt_succ_of_lt h)
      simp only [genTotalIterAux]
      rw [genTotalDeriv_iter_comm, ih (Nat.le_of_lt hk),
        ite_eq_right_iff.mpr fun h ↦ absurd h hnik]

@[simp]
theorem genTotalDeriv_genTotalIter {n m : ℕ} (i : Fin n) (β : Fin n → ℕ)
    (P : GenJetPoly n m) :
    genTotalDeriv i (genTotalIter β P) = genTotalIter (β + Pi.single i 1) P := by
  simpa [genTotalIter, i.isLt] using genTotalDeriv_genTotalIterAux n le_rfl i β P

private theorem genTotalIterAux_linear {n m : ℕ} (k : ℕ) (hk : k ≤ n) (β : Fin n → ℕ) :
    (∀ P Q : GenJetPoly n m,
      genTotalIterAux k hk β (P + Q) = genTotalIterAux k hk β P + genTotalIterAux k hk β Q) ∧
    (∀ c : ℝ, ∀ P : GenJetPoly n m,
      genTotalIterAux k hk β (c • P) = c • genTotalIterAux k hk β P) ∧
    genTotalIterAux k hk β (0 : GenJetPoly n m) = 0 := by
  induction k with
  | zero => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩
  | succ k ih =>
    have ihk := ih (Nat.le_of_lt hk)
    refine ⟨fun P Q ↦ ?_, fun c P ↦ ?_, ?_⟩
    · simp only [genTotalIterAux, ihk.1, (genTotalDeriv_iter_linear _ _).1]
    · simp only [genTotalIterAux, ihk.2.1, (genTotalDeriv_iter_linear _ _).2.1]
    · simp only [genTotalIterAux, ihk.2.2, (genTotalDeriv_iter_linear _ _).2.2]

@[simp]
theorem genTotalIter_zero_right {n m : ℕ} (β : Fin n → ℕ) :
    genTotalIter (m := m) β 0 = 0 :=
  (genTotalIterAux_linear n le_rfl β).2.2

theorem genTotalIter_add {n m : ℕ} (β : Fin n → ℕ) (P Q : GenJetPoly n m) :
    genTotalIter β (P + Q) = genTotalIter β P + genTotalIter β Q :=
  (genTotalIterAux_linear n le_rfl β).1 P Q

theorem genTotalIter_smul {n m : ℕ} (β : Fin n → ℕ) (c : ℝ) (P : GenJetPoly n m) :
    genTotalIter β (c • P) = c • genTotalIter β P :=
  (genTotalIterAux_linear n le_rfl β).2.1 c P

theorem genTotalIter_sub {n m : ℕ} (β : Fin n → ℕ) (P Q : GenJetPoly n m) :
    genTotalIter β (P - Q) = genTotalIter β P - genTotalIter β Q := by
  rw [sub_eq_add_neg, genTotalIter_add, ← neg_one_smul ℝ Q, genTotalIter_smul,
    neg_one_smul, ← sub_eq_add_neg]

private theorem genTotalIterAux_uDeriv {n m : ℕ} (k : ℕ) (hk : k ≤ n) (a : Fin m)
    (α β : Fin n → ℕ) :
    genTotalIterAux k hk β (MvPolynomial.X (GenJetVar.uDeriv a α)) =
      MvPolynomial.X (GenJetVar.uDeriv a (α + fun j ↦ if j.val < k then β j else 0)) := by
  induction k generalizing α with
  | zero =>
    simp [genTotalIterAux]; rfl
  | succ k ih =>
    have hstep (i : Fin n) (d : ℕ) (γ : Fin n → ℕ) :
        (genTotalDeriv i)^[d] (MvPolynomial.X (GenJetVar.uDeriv a γ)) =
          MvPolynomial.X (GenJetVar.uDeriv a (γ + Pi.single i d)) := by
      induction d generalizing γ with
      | zero => simp
      | succ d ihd =>
        rw [Function.iterate_succ_apply, genTotalDeriv_uDeriv, ihd]
        congr 1; congr 1; ext j
        by_cases hj : j = i <;> simp [hj]; omega
    simp only [genTotalIterAux, ih (Nat.le_of_lt hk), hstep]
    congr 1; congr 1; ext j
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hjk : j.val < k
    · have hjne : j ≠ ⟨k, hk⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hjk
      have hjk1 : j.val < k + 1 := Nat.lt_succ_of_lt hjk
      simp [hjk, hjne, hjk1]
    · by_cases hjeq : j = ⟨k, hk⟩
      · subst hjeq
        simp
      · have hnot : ¬ j.val < k + 1 := fun h ↦
          hjk (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (fun h' ↦ hjeq (Fin.ext h')))
        simp [hjk, hjeq, hnot]

@[simp]
theorem genTotalIter_uDeriv {n m : ℕ} (a : Fin m) (α β : Fin n → ℕ) :
    genTotalIter β (MvPolynomial.X (GenJetVar.uDeriv a α)) =
      MvPolynomial.X (GenJetVar.uDeriv a (α + β)) := by
  rw [genTotalIter, genTotalIterAux_uDeriv]
  congr 1; congr 1; ext j; simp

/-- Pointwise directional partial derivative `∂_{x_i} f(x)` on `Fin n → ℝ`. -/
def genPartialDir {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

theorem genPartialDir_def {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    genPartialDir i f x = fderiv ℝ f x (Pi.single i 1) := by rfl

private theorem contDiff_genPartialDir {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (genPartialDir i f) :=
  ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

private theorem genPartialDir_comm {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Fin n) :
    genPartialDir i (genPartialDir j f) = genPartialDir j (genPartialDir i f) := by
  ext x
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.contDiffAt (x := x) |>.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm := (hf.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)).eq
    (Pi.single i 1) (Pi.single j 1)
  have comp_deriv (k : Fin n) :
      fderiv ℝ (genPartialDir k f) x =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).comp (fderiv ℝ (fderiv ℝ f) x) := by
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)) ∘ fderiv ℝ f) x = _
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).hasFDerivAt.comp x
      hdf.hasFDerivAt).fderiv
  simp only [genPartialDir, comp_deriv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply] at hsymm ⊢
  exact hsymm

private theorem genPartialDir_iter_comm {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin n) (d : ℕ) :
    genPartialDir i ((genPartialDir j)^[d] f) =
      (genPartialDir j)^[d] (genPartialDir i f) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    have hd : ContDiff ℝ ∞ ((genPartialDir j)^[d] f) := by
      clear ih
      induction d with
      | zero => exact hf
      | succ d ihd => rw [Function.iterate_succ_apply']; exact contDiff_genPartialDir j ihd
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      genPartialDir_comm (hd.of_le (by simp)) i j, ih hf]

private def genPartialIterAux {n : ℕ} :
    ∀ k : ℕ, k ≤ n → (Fin n → ℕ) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _, f => f
  | k + 1, hk, α, f =>
      (genPartialDir ⟨k, hk⟩)^[α ⟨k, hk⟩]
        (genPartialIterAux k (Nat.le_of_lt hk) α f)

/-- Iterated partial derivative `∂^α f(x)` along `α : Fin n → ℕ` on `Fin n → ℝ`. -/
def genPartialIter {n : ℕ} (α : Fin n → ℕ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  genPartialIterAux n le_rfl α f x

private theorem contDiff_genPartialIterAux {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : Fin n → ℕ)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (genPartialIterAux k hk α f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    have hiter (i : Fin n) (d : ℕ) {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) :
        ContDiff ℝ ∞ ((genPartialDir i)^[d] g) := by
      induction d with
      | zero => exact hg
      | succ d ihd =>
        rw [Function.iterate_succ_apply']
        exact contDiff_genPartialDir i ihd
    exact hiter ⟨k, hk⟩ (α ⟨k, hk⟩) (ih (Nat.le_of_lt hk))

theorem contDiff_genPartialIter {n : ℕ} (α : Fin n → ℕ) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (genPartialIter α f) :=
  contDiff_genPartialIterAux n le_rfl α hf

private theorem genPartialIterAux_congr {n : ℕ} (k : ℕ) (hk : k ≤ n)
    {α₁ α₂ : Fin n → ℕ} (h : ∀ j : Fin n, j.val < k → α₁ j = α₂ j)
    (f : (Fin n → ℝ) → ℝ) :
    genPartialIterAux k hk α₁ f = genPartialIterAux k hk α₂ f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [genPartialIterAux]
    rw [h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    congr 1
    exact ih (Nat.le_of_lt hk) fun j hj ↦ h j (Nat.lt_succ_of_lt hj)

private theorem genPartialDir_genPartialIterAux {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (i : Fin n) (α : Fin n → ℕ) {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    genPartialDir i (genPartialIterAux k hk α f) =
      if i.val < k then genPartialIterAux k hk (α + Pi.single i 1) f
      else genPartialIterAux k hk α (genPartialDir i f) := by
  induction k with
  | zero => simp [genPartialIterAux]
  | succ k ih =>
    by_cases hlt : i.val < k + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      simp only [genPartialIterAux]
      by_cases heq : i = ⟨k, hk⟩
      · subst heq
        have hcongr : genPartialIterAux k (Nat.le_of_lt hk) (α + Pi.single ⟨k, hk⟩ 1) f =
            genPartialIterAux k (Nat.le_of_lt hk) α f := by
          refine genPartialIterAux_congr k (Nat.le_of_lt hk) (fun j hj ↦ ?_) f
          have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hj
          simp [hne]
        rw [hcongr, Pi.add_apply, Pi.single_eq_same, Function.iterate_succ_apply']
      · have hik : i.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
          (fun h ↦ heq (Fin.ext h))
        rw [genPartialDir_iter_comm (contDiff_genPartialIterAux k (Nat.le_of_lt hk) α hf),
          ih (Nat.le_of_lt hk), ite_eq_left_iff.mpr fun h ↦ absurd hik h]
        have hne : (⟨k, hk⟩ : Fin n) ≠ i := Ne.symm heq
        simp [hne]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      have hnik : ¬ i.val < k := fun h ↦ hlt (Nat.lt_succ_of_lt h)
      simp only [genPartialIterAux]
      rw [genPartialDir_iter_comm (contDiff_genPartialIterAux k (Nat.le_of_lt hk) α hf),
        ih (Nat.le_of_lt hk), ite_eq_right_iff.mpr fun h ↦ absurd h hnik]

theorem genPartialDir_genPartialIter {n : ℕ} (i : Fin n) (α : Fin n → ℕ)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    genPartialDir i (genPartialIter α f) = genPartialIter (α + Pi.single i 1) f := by
  change genPartialDir i (genPartialIterAux n le_rfl α f) =
    genPartialIterAux n le_rfl (α + Pi.single i 1) f
  rw [genPartialDir_genPartialIterAux n le_rfl i α hf,
    ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h]

private theorem genPartialIterAux_zero {n : ℕ} (k : ℕ) (hk : k ≤ n) (f : (Fin n → ℝ) → ℝ) :
    genPartialIterAux k hk 0 f = f := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [genPartialIterAux] using ih (Nat.le_of_lt hk)

@[simp]
theorem genPartialIter_zero {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    genPartialIter 0 f x = f x :=
  congrFun (genPartialIterAux_zero n le_rfl f) x

private theorem genPartialDir_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    genPartialDir i (fun y ↦ f y + g y) x = genPartialDir i f x + genPartialDir i g x := by
  change fderiv ℝ (f + g) x (Pi.single i 1) = _
  simp [fderiv_add hf hg, genPartialDir]

private theorem genPartialDir_smul {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) (i : Fin n) :
    genPartialDir i (fun y ↦ c * f y) x = c * genPartialDir i f x := by
  change fderiv ℝ (c • f) x (Pi.single i 1) = _
  simp [fderiv_const_smul hf, genPartialDir]

private theorem genPartialDir_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    genPartialDir i (fun y ↦ f y * g y) x =
      f x * genPartialDir i g x + genPartialDir i f x * g x := by
  have hmul : fderiv ℝ (fun y ↦ f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp [genPartialDir, hmul]; ring

private theorem genPartialDir_iter_add {n : ℕ} (i : Fin n) (d : ℕ) {f g : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (genPartialDir i)^[d] (fun y ↦ f y + g y) =
      fun y ↦ (genPartialDir i)^[d] f y + (genPartialDir i)^[d] g y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hf' : ContDiff ℝ ∞ ((genPartialDir i)^[d] f) := by
      clear ih
      induction d with
      | zero => exact hf
      | succ d ihd => rw [Function.iterate_succ_apply']; exact contDiff_genPartialDir i ihd
    have hg' : ContDiff ℝ ∞ ((genPartialDir i)^[d] g) := by
      clear ih hf'
      induction d with
      | zero => exact hg
      | succ d ihd => rw [Function.iterate_succ_apply']; exact contDiff_genPartialDir i ihd
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    ext x
    exact genPartialDir_add (hf'.differentiable (by simp) x)
      (hg'.differentiable (by simp) x) i

private theorem genPartialDir_iter_smul {n : ℕ} (i : Fin n) (d : ℕ) (c : ℝ)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    (genPartialDir i)^[d] (fun y ↦ c * f y) = fun y ↦ c * (genPartialDir i)^[d] f y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hf' : ContDiff ℝ ∞ ((genPartialDir i)^[d] f) := by
      clear ih
      induction d with
      | zero => exact hf
      | succ d ihd => rw [Function.iterate_succ_apply']; exact contDiff_genPartialDir i ihd
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    ext x
    exact genPartialDir_smul (hf'.differentiable (by simp) x) c i

theorem genPartialIter_add_fun {n : ℕ} (α : Fin n → ℕ) {f g : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    genPartialIter α (fun y ↦ f y + g y) =
      fun y ↦ genPartialIter α f y + genPartialIter α g y := by
  change genPartialIterAux n le_rfl α (fun y ↦ f y + g y) =
    fun y ↦ genPartialIterAux n le_rfl α f y + genPartialIterAux n le_rfl α g y
  have aux (k : ℕ) (hk : k ≤ n) :
      genPartialIterAux k hk α (fun y ↦ f y + g y) =
        fun y ↦ genPartialIterAux k hk α f y + genPartialIterAux k hk α g y := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [genPartialIterAux]
      rw [ih (Nat.le_of_lt hk)]
      exact genPartialDir_iter_add ⟨k, hk⟩ (α ⟨k, hk⟩)
        (contDiff_genPartialIterAux k (Nat.le_of_lt hk) α hf)
        (contDiff_genPartialIterAux k (Nat.le_of_lt hk) α hg)
  exact aux n le_rfl

theorem genPartialIter_smul_fun {n : ℕ} (α : Fin n → ℕ) (c : ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    genPartialIter α (fun y ↦ c * f y) = fun y ↦ c * genPartialIter α f y := by
  change genPartialIterAux n le_rfl α (fun y ↦ c * f y) =
    fun y ↦ c * genPartialIterAux n le_rfl α f y
  have aux (k : ℕ) (hk : k ≤ n) :
      genPartialIterAux k hk α (fun y ↦ c * f y) =
        fun y ↦ c * genPartialIterAux k hk α f y := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [genPartialIterAux]
      rw [ih (Nat.le_of_lt hk)]
      exact genPartialDir_iter_smul ⟨k, hk⟩ (α ⟨k, hk⟩) c
        (contDiff_genPartialIterAux k (Nat.le_of_lt hk) α hf)
  exact aux n le_rfl

/-- Evaluate a jet polynomial `P : GenJetPoly n m` along `u : (Fin n → ℝ) → (Fin m → ℝ)`
at `x : Fin n → ℝ`. -/
def genEvalJet {n m : ℕ} (u : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    GenJetPoly n m →ₐ[ℝ] ℝ :=
  MvPolynomial.aeval fun v ↦
    match v with
    | GenJetVar.base i => x i
    | GenJetVar.uDeriv a α => genPartialIter α (fun y ↦ u y a) x

@[simp]
theorem genEvalJet_base {n m : ℕ} (u : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ)
    (i : Fin n) :
    genEvalJet u x (MvPolynomial.X (GenJetVar.base i)) = x i := by
  simp [genEvalJet]

@[simp]
theorem genEvalJet_uDeriv {n m : ℕ} (u : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ)
    (a : Fin m) (α : Fin n → ℕ) :
    genEvalJet u x (MvPolynomial.X (GenJetVar.uDeriv a α)) =
      genPartialIter α (fun y ↦ u y a) x := by
  simp [genEvalJet]

@[simp]
theorem genEvalJet_liftBase {n m : ℕ} (u : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    genEvalJet u x (genLiftBase p) = MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [genLiftBase]
  | add p q hp hq =>
    simp only [genLiftBase] at hp hq ⊢
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    simp only [genLiftBase] at hp ⊢
    rw [map_mul, MvPolynomial.rename_X, map_mul, hp]
    simp

theorem contDiff_genEvalJet {n m : ℕ} {u : (Fin n → ℝ) → (Fin m → ℝ)}
    (hu : ContDiff ℝ ∞ u) (P : GenJetPoly n m) :
    ContDiff ℝ ∞ (fun y ↦ genEvalJet u y P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using contDiff_const
  | add P Q hP hQ => simpa using hP.add hQ
  | mul_X P v hP =>
    simp only [map_mul]
    refine hP.mul ?_
    cases v with
    | base i =>
      simpa using (contDiff_apply ℝ (fun _ ↦ ℝ) i)
    | uDeriv a α =>
      have hua : ContDiff ℝ ∞ (fun y ↦ u y a) := (contDiff_apply ℝ (fun _ ↦ ℝ) a).comp hu
      simpa using contDiff_genPartialIter α hua

theorem genEvalJet_genTotalDeriv {n m : ℕ} {u : (Fin n → ℝ) → (Fin m → ℝ)}
    (hu : ContDiff ℝ ∞ u) (i : Fin n) (P : GenJetPoly n m) (x : Fin n → ℝ) :
    genEvalJet u x (genTotalDeriv i P) =
      genPartialDir i (fun y ↦ genEvalJet u y P) x := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [genPartialDir]
  | add P Q hP hQ =>
    have dP := (contDiff_genEvalJet hu P).differentiable (by simp) x
    have dQ := (contDiff_genEvalJet hu Q).differentiable (by simp) x
    simp only [map_add, hP, hQ]
    exact (genPartialDir_add dP dQ i).symm
  | mul_X P v hP =>
    have dP := (contDiff_genEvalJet hu P).differentiable (by simp) x
    have dX : DifferentiableAt ℝ
        (fun y ↦ genEvalJet u y (MvPolynomial.X v)) x :=
      (contDiff_genEvalJet hu (MvPolynomial.X v)).differentiable (by simp) x
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hP]
    rw [genPartialDir_mul dP dX i]
    have hXv : genEvalJet u x (genTotalDeriv i (MvPolynomial.X v)) =
        genPartialDir i (fun y ↦ genEvalJet u y (MvPolynomial.X v)) x := by
      cases v with
      | base j =>
        have hf : fderiv ℝ (fun y : Fin n → ℝ ↦ y j) x =
            ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j :=
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j).fderiv
        simp only [genTotalDeriv_base, genPartialDir, genEvalJet_base]
        rw [hf]
        by_cases hij : j = i <;> simp [hij]
      | uDeriv a α =>
        have hua : ContDiff ℝ ∞ (fun y ↦ u y a) := (contDiff_apply ℝ (fun _ ↦ ℝ) a).comp hu
        simp only [genTotalDeriv_uDeriv, genEvalJet_uDeriv]
        exact (congrFun (genPartialDir_genPartialIter i α hua) x).symm
    rw [hXv]; ring

theorem genEvalJet_genTotalIter {n m : ℕ} {u : (Fin n → ℝ) → (Fin m → ℝ)}
    (hu : ContDiff ℝ ∞ u) (α : Fin n → ℕ) (P : GenJetPoly n m) (x : Fin n → ℝ) :
    genEvalJet u x (genTotalIter α P) =
      genPartialIter α (fun y ↦ genEvalJet u y P) x := by
  change genEvalJet u x (genTotalIterAux n le_rfl α P) =
    genPartialIterAux n le_rfl α (fun y ↦ genEvalJet u y P) x
  have aux (k : ℕ) (hk : k ≤ n) : ∀ Q : GenJetPoly n m,
      genEvalJet u x (genTotalIterAux k hk α Q) =
        genPartialIterAux k hk α (fun y ↦ genEvalJet u y Q) x := by
    induction k generalizing x with
    | zero => intro Q; rfl
    | succ k ih =>
      intro Q
      have hiter (i : Fin n) (d : ℕ) : ∀ R : GenJetPoly n m,
          genEvalJet u x ((genTotalDeriv i)^[d] R) =
            (genPartialDir i)^[d] (fun y ↦ genEvalJet u y R) x := by
        induction d generalizing x with
        | zero => intro R; rfl
        | succ d ihd =>
          intro R
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            genEvalJet_genTotalDeriv hu i _ x]
          congr 1; ext y; exact ihd y R
      simp only [genTotalIterAux, genPartialIterAux, hiter]
      have hid : ∀ j : Fin n, ∀ d : ℕ, ∀ f g : (Fin n → ℝ) → ℝ,
          f = g → (genPartialDir j)^[d] f = (genPartialDir j)^[d] g := by
        intro j d f g hfg; subst hfg; rfl
      refine congrFun (hid ⟨k, hk⟩ (α ⟨k, hk⟩) _ _ (funext fun y ↦ ih y (Nat.le_of_lt hk) Q)) x
  exact aux n le_rfl P

/-- Differential ideal generated by an arbitrary system of differential polynomials
`Δ : Set (GenJetPoly n m)` and all its total derivatives
(`main.tex`, Eq. `(1.1)`, lines 154–155). -/
def genDiffIdeal {n m : ℕ} (Δ : Set (GenJetPoly n m)) : Ideal (GenJetPoly n m) :=
  Ideal.span {P | ∃ δ ∈ Δ, ∃ α : Fin n → ℕ, P = genTotalIter α δ}

theorem genDiffIdeal_def {n m : ℕ} (Δ : Set (GenJetPoly n m)) :
    genDiffIdeal Δ = Ideal.span {P | ∃ δ ∈ Δ, ∃ α : Fin n → ℕ, P = genTotalIter α δ} := by
  rfl

@[elab_as_elim]
theorem genDiffIdeal_induction {n m : ℕ} {Δ : Set (GenJetPoly n m)}
    {p : GenJetPoly n m → Prop} (mem : ∀ δ ∈ Δ, ∀ α : Fin n → ℕ, p (genTotalIter α δ))
    (zero : p 0) (add : ∀ A B, p A → p B → p (A + B))
    (mul : ∀ A B, B ∈ genDiffIdeal Δ → p B → p (A * B))
    {P : GenJetPoly n m} (hP : P ∈ genDiffIdeal Δ) : p P := by
  refine Submodule.span_induction ?_ zero (fun A B _ _ hA hB ↦ add A B hA hB)
    (fun A B hBmem hB ↦ mul A B hBmem hB) hP
  rintro Q ⟨δ, hδ, α, rfl⟩
  exact mem δ hδ α

theorem subset_genDiffIdeal {n m : ℕ} {Δ : Set (GenJetPoly n m)} {δ : GenJetPoly n m}
    (hδ : δ ∈ Δ) : δ ∈ genDiffIdeal Δ :=
  Ideal.subset_span ⟨δ, hδ, 0, (genTotalIter_zero δ).symm⟩

theorem genTotalDeriv_mem_genDiffIdeal {n m : ℕ} {Δ : Set (GenJetPoly n m)}
    {P : GenJetPoly n m} (hP : P ∈ genDiffIdeal Δ) (i : Fin n) :
    genTotalDeriv i P ∈ genDiffIdeal Δ := by
  refine Submodule.span_induction ?_ (by simp)
    (fun A B _ _ hA hB ↦ by rw [map_add]; exact Ideal.add_mem _ hA hB)
    (fun A B hB hAB ↦ ?_) hP
  · rintro Q ⟨δ, hδ, α, rfl⟩
    rw [genTotalDeriv_genTotalIter]
    exact Ideal.subset_span ⟨δ, hδ, α + Pi.single i 1, rfl⟩
  · change genTotalDeriv i (A * B) ∈ genDiffIdeal Δ
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hAB) (Ideal.mul_mem_right _ _ hB)

theorem genTotalIter_mem_genDiffIdeal {n m : ℕ} {Δ : Set (GenJetPoly n m)}
    {P : GenJetPoly n m} (hP : P ∈ genDiffIdeal Δ) (α : Fin n → ℕ) :
    genTotalIter α P ∈ genDiffIdeal Δ := by
  change genTotalIterAux n le_rfl α P ∈ genDiffIdeal Δ
  have aux (k : ℕ) (hk : k ≤ n) : genTotalIterAux k hk α P ∈ genDiffIdeal Δ := by
    induction k with
    | zero => exact hP
    | succ k ih =>
      have hiter (i : Fin n) (d : ℕ) {Q : GenJetPoly n m} (hQ : Q ∈ genDiffIdeal Δ) :
          (genTotalDeriv i)^[d] Q ∈ genDiffIdeal Δ := by
        induction d with
        | zero => exact hQ
        | succ d ihd =>
          rw [Function.iterate_succ_apply']
          exact genTotalDeriv_mem_genDiffIdeal ihd i
      exact hiter ⟨k, hk⟩ (α ⟨k, hk⟩) (ih (Nat.le_of_lt hk))
  exact aux n le_rfl

/-- Smooth solution predicate for an arbitrary differential equation system `Δ(x, u_{(α)}) = 0`
(`main.tex`, Eq. `(1.1)`, lines 154–155). -/
def IsGenSol {n m : ℕ} (Δ : Set (GenJetPoly n m))
    (u : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ContDiff ℝ ∞ u ∧ ∀ δ ∈ Δ, ∀ x : Fin n → ℝ, genEvalJet u x δ = 0

theorem isGenSol_iff {n m : ℕ} (Δ : Set (GenJetPoly n m))
    (u : (Fin n → ℝ) → (Fin m → ℝ)) :
    IsGenSol Δ u ↔ ContDiff ℝ ∞ u ∧ ∀ δ ∈ Δ, ∀ x : Fin n → ℝ, genEvalJet u x δ = 0 :=
  Iff.rfl

theorem genEvalJet_eq_zero_of_mem_genDiffIdeal {n m : ℕ} {Δ : Set (GenJetPoly n m)}
    {P : GenJetPoly n m} (hP : P ∈ genDiffIdeal Δ)
    {u : (Fin n → ℝ) → (Fin m → ℝ)} (hu : IsGenSol Δ u) (x : Fin n → ℝ) :
    genEvalJet u x P = 0 := by
  revert x
  refine Submodule.span_induction ?_ (fun x ↦ by simp)
    (fun A B _ _ hA hB x ↦ by simp [hA x, hB x]) (fun A B _ hB x ↦ by
      change genEvalJet u x (A * B) = 0; simp [hB x]) hP
  rintro Q ⟨δ, hδ, α, rfl⟩ x
  rw [genEvalJet_genTotalIter hu.1 α δ x]
  have hδ0 : (fun y ↦ genEvalJet u y δ) = 0 := funext fun y ↦ hu.2 δ hδ y
  rw [hδ0]
  have hz : ∀ k : ℕ, ∀ hk : k ≤ n, genPartialIterAux k hk α (0 : (Fin n → ℝ) → ℝ) = 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hd0 : ∀ i : Fin n, ∀ d : ℕ, (genPartialDir i)^[d] (0 : (Fin n → ℝ) → ℝ) = 0 := by
        intro i d
        induction d with
        | zero => rfl
        | succ d ihd =>
          rw [Function.iterate_succ_apply', ihd]
          ext z; simp [genPartialDir]
      simp only [genPartialIterAux, ih (Nat.le_of_lt hk), hd0]
  exact congrFun (hz n le_rfl) x

/-! ### 2. Definition 1.1 and Proposition 1.1 for Arbitrary Linear Systems -/

/-- Space of smooth `m`-component fields `u : ℝ^n → ℝ^m` (`ContDiff ℝ ∞`). -/
@[ext]
structure SmoothField (n m : ℕ) : Type where
  /-- Underlying function `(Fin n → ℝ) → (Fin m → ℝ)`. -/
  toFun : (Fin n → ℝ) → (Fin m → ℝ)
  /-- Smoothness (`C^∞`) of the underlying function. -/
  contDiff : ContDiff ℝ ∞ toFun

namespace SmoothField

instance {n m : ℕ} : Zero (SmoothField n m) := ⟨⟨0, contDiff_const⟩⟩
instance {n m : ℕ} : Add (SmoothField n m) :=
  ⟨fun u v ↦ ⟨u.toFun + v.toFun, u.contDiff.add v.contDiff⟩⟩
instance {n m : ℕ} : Neg (SmoothField n m) := ⟨fun u ↦ ⟨-u.toFun, u.contDiff.neg⟩⟩
instance {n m : ℕ} : Sub (SmoothField n m) :=
  ⟨fun u v ↦ ⟨u.toFun - v.toFun, u.contDiff.sub v.contDiff⟩⟩
instance {n m : ℕ} : SMul ℝ (SmoothField n m) :=
  ⟨fun c u ↦ ⟨c • u.toFun, contDiff_const.smul u.contDiff⟩⟩

instance {n m : ℕ} : AddCommGroup (SmoothField n m) where
  add_assoc _ _ _ := SmoothField.ext (add_assoc ..)
  zero_add _ := SmoothField.ext (zero_add _)
  add_zero _ := SmoothField.ext (add_zero _)
  neg_add_cancel _ := SmoothField.ext (neg_add_cancel _)
  add_comm _ _ := SmoothField.ext (add_comm ..)
  sub_eq_add_neg _ _ := SmoothField.ext (sub_eq_add_neg ..)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance {n m : ℕ} : Module ℝ (SmoothField n m) where
  one_smul _ := SmoothField.ext (one_smul ..)
  mul_smul _ _ _ := SmoothField.ext (mul_smul ..)
  smul_zero _ := SmoothField.ext (smul_zero _)
  smul_add _ _ _ := SmoothField.ext (smul_add ..)
  add_smul _ _ _ := SmoothField.ext (add_smul ..)
  zero_smul _ := SmoothField.ext (zero_smul ..)

end SmoothField

/-- Evolutionary symmetry condition `V_Q` for an arbitrary linear differential operator
`Δ : SmoothField n m →ₗ[ℝ] SmoothField n p`: `Q` maps solutions of `Δ[u] = 0` to solutions of
`Δ[Q[u]] = 0` (the linearized Fréchet condition `D_Δ(Q) = 0` on `Δ = 0`). -/
def IsLinearSystemSymm {n m p : ℕ} (Δ : SmoothField n m →ₗ[ℝ] SmoothField n p)
    (Q : SmoothField n m → SmoothField n m) : Prop :=
  ∀ u : SmoothField n m, Δ u = 0 → Δ (Q u) = 0

theorem isLinearSystemSymm_iff {n m p : ℕ} (Δ : SmoothField n m →ₗ[ℝ] SmoothField n p)
    (Q : SmoothField n m → SmoothField n m) :
    IsLinearSystemSymm Δ Q ↔ ∀ u : SmoothField n m, Δ u = 0 → Δ (Q u) = 0 :=
  Iff.rfl

/-- **Definition 1.1** (`main.tex:157-159`) for a linear operator `R` (not depending on `u` or its
derivatives): `R` is a recursion operator for `Δ` when it maps every evolutionary symmetry `Q` of
`Δ` to an evolutionary symmetry `R ∘ Q` of `Δ`. -/
@[expose] def IsSmoothRecursionOp {n m p : ℕ} (Δ : SmoothField n m →ₗ[ℝ] SmoothField n p)
    (R : SmoothField n m →ₗ[ℝ] SmoothField n m) : Prop :=
  ∀ Q : SmoothField n m → SmoothField n m,
    IsLinearSystemSymm Δ Q → IsLinearSystemSymm Δ (fun u ↦ R (Q u))

/-- **Proposition 1.1** (`main.tex:164-165`, smooth-operator form): for an arbitrary linear system
`Δ[u] = 0` in `n` independent and `m` dependent variables, a linear operator `R` not depending on
`u` or its derivatives is a recursion operator for `Δ` if and only if `Q = R[u]` is a
characteristic of a linear generalized symmetry of `Δ`. -/
theorem proposition_1_1_smooth {n m p : ℕ}
    (Δ : SmoothField n m →ₗ[ℝ] SmoothField n p)
    (R : SmoothField n m →ₗ[ℝ] SmoothField n m) :
    IsSmoothRecursionOp Δ R ↔ IsLinearSystemSymm Δ R := by
  constructor
  · intro hR
    exact hR id (fun _ hu ↦ hu)
  · intro hsym Q hQ u hu
    exact hsym (Q u) (hQ u hu)

/-- Formal linear differential operator from `m` dependent functions to `p` equations in `n`
independent variables, with base-coordinate polynomial coefficients `c_{r,a,α}(x)` not depending
on `u` or its derivatives. -/
structure GenLinDiffOp (n m p : ℕ) where
  /-- Finite multi-index support and polynomial coefficients `c_{r,a,α}(x)`. -/
  coeff : Fin p → Fin m → (Fin n →₀ ℕ) →₀ MvPolynomial (Fin n) ℝ

namespace GenLinDiffOp

/-- Apply a linear differential operator `L` to an `m`-tuple of differential functions
`Q : Fin m → GenJetPoly n m`: `(L.apply Q)_r = ∑_{a, α} c_{r,a,α}(x) D^α(Q^a)`. -/
def apply {n m p : ℕ} (L : GenLinDiffOp n m p) (Q : Fin m → GenJetPoly n m) :
    Fin p → GenJetPoly n m :=
  fun r ↦ ∑ a : Fin m, (L.coeff r a).sum fun α c ↦ genLiftBase c * genTotalIter α (Q a)

theorem apply_eq {n m p : ℕ} (L : GenLinDiffOp n m p) (Q : Fin m → GenJetPoly n m)
    (r : Fin p) :
    L.apply Q r =
      ∑ a : Fin m, (L.coeff r a).sum fun α c ↦ genLiftBase c * genTotalIter α (Q a) := by
  rfl

/-- The linear system `Δ(x, u_{(α)}) = 0` (`main.tex`, Eq. `(1.1)`, lines 154–155) determined by
`ΔOp : GenLinDiffOp n m p`. -/
def system {n m p : ℕ} (ΔOp : GenLinDiffOp n m p) : Set (GenJetPoly n m) :=
  Set.range (ΔOp.apply genJetU0)

theorem apply_mem_system {n m p : ℕ} (ΔOp : GenLinDiffOp n m p) (r : Fin p) :
    ΔOp.apply genJetU0 r ∈ ΔOp.system := by
  exact ⟨r, rfl⟩

theorem mem_system_iff {n m p : ℕ} (ΔOp : GenLinDiffOp n m p) (δ : GenJetPoly n m) :
    δ ∈ ΔOp.system ↔ ∃ r : Fin p, ΔOp.apply genJetU0 r = δ :=
  Iff.rfl

/-- Evaluate a polynomial-coefficient linear differential operator `L` on `SmoothField n m`. -/
def evalSmooth {n m p : ℕ} (L : GenLinDiffOp n m p) (u : SmoothField n m) :
    SmoothField n p :=
  ⟨fun x r ↦ ∑ a : Fin m, (L.coeff r a).sum fun α c ↦
      MvPolynomial.eval x c * genPartialIter α (fun y ↦ u.toFun y a) x, by
    refine contDiff_pi.mpr fun r ↦ ContDiff.sum fun a _ ↦ ?_
    refine ContDiff.sum fun α _ ↦ ?_
    have hc : ContDiff ℝ ∞ (fun x ↦ MvPolynomial.eval x (L.coeff r a α)) := by
      have hlift : (fun x ↦ MvPolynomial.eval x (L.coeff r a α)) =
          fun x ↦ genEvalJet u.toFun x (genLiftBase (L.coeff r a α)) := by
        ext x; simp
      rw [hlift]; exact contDiff_genEvalJet u.contDiff _
    exact hc.mul (contDiff_genPartialIter α ((contDiff_apply ℝ (fun _ ↦ ℝ) a).comp u.contDiff))⟩

theorem evalSmooth_apply {n m p : ℕ} (L : GenLinDiffOp n m p) (u : SmoothField n m)
    (x : Fin n → ℝ) (r : Fin p) :
    (L.evalSmooth u).toFun x r = ∑ a : Fin m, (L.coeff r a).sum fun α c ↦
      MvPolynomial.eval x c * genPartialIter α (fun y ↦ u.toFun y a) x := by
  rfl

/-- Bundle `L.evalSmooth` as an `ℝ`-linear map `SmoothField n m →ₗ[ℝ] SmoothField n p`. -/
def toSmoothLinMap {n m p : ℕ} (L : GenLinDiffOp n m p) :
    SmoothField n m →ₗ[ℝ] SmoothField n p where
  toFun := L.evalSmooth
  map_add' u v := SmoothField.ext <| funext fun x ↦ funext fun r ↦ by
    change (∑ a : Fin m, (L.coeff r a).sum fun α c ↦
        MvPolynomial.eval x c * genPartialIter α (fun y ↦ u.toFun y a + v.toFun y a) x) =
      (∑ a : Fin m, (L.coeff r a).sum fun α c ↦
        MvPolynomial.eval x c * genPartialIter α (fun y ↦ u.toFun y a) x) +
      (∑ a : Fin m, (L.coeff r a).sum fun α c ↦
        MvPolynomial.eval x c * genPartialIter α (fun y ↦ v.toFun y a) x)
    simp only [Finsupp.sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hadd := congrFun (genPartialIter_add_fun (α : Fin n → ℕ)
      ((contDiff_apply ℝ (fun _ ↦ ℝ) a).comp u.contDiff)
      ((contDiff_apply ℝ (fun _ ↦ ℝ) a).comp v.contDiff)) x
    change genPartialIter (α : Fin n → ℕ) (fun y ↦ u.toFun y a + v.toFun y a) x =
      genPartialIter (α : Fin n → ℕ) (fun y ↦ u.toFun y a) x +
        genPartialIter (α : Fin n → ℕ) (fun y ↦ v.toFun y a) x at hadd
    change MvPolynomial.eval x (L.coeff r a α) *
        genPartialIter (α : Fin n → ℕ) (fun y ↦ u.toFun y a + v.toFun y a) x =
      MvPolynomial.eval x (L.coeff r a α) *
          genPartialIter (α : Fin n → ℕ) (fun y ↦ u.toFun y a) x +
        MvPolynomial.eval x (L.coeff r a α) *
          genPartialIter (α : Fin n → ℕ) (fun y ↦ v.toFun y a) x
    rw [hadd]; ring
  map_smul' c u := SmoothField.ext <| funext fun x ↦ funext fun r ↦ by
    simp only [evalSmooth, Finsupp.sum, RingHom.id_apply]
    have hsm : ∀ a : Fin m, ∀ α : Fin n → ℕ,
        genPartialIter α (fun y ↦ (c • u).toFun y a) x =
          c * genPartialIter α (fun y ↦ u.toFun y a) x := fun a α ↦ by
      have hu' : (fun y ↦ (c • u).toFun y a) = fun y ↦ c * u.toFun y a := rfl
      rw [hu']
      exact congrFun
        (genPartialIter_smul_fun α c ((contDiff_apply ℝ (fun _ ↦ ℝ) a).comp u.contDiff)) x
    simp only [hsm]
    change (∑ a : Fin m, ∑ α ∈ (L.coeff r a).support,
        MvPolynomial.eval x (L.coeff r a α) * (c * genPartialIter α (fun y ↦ u.toFun y a) x)) =
      c * ∑ a : Fin m, ∑ α ∈ (L.coeff r a).support,
        MvPolynomial.eval x (L.coeff r a α) * genPartialIter α (fun y ↦ u.toFun y a) x
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring

@[simp]
theorem toSmoothLinMap_apply {n m p : ℕ} (L : GenLinDiffOp n m p) (u : SmoothField n m) :
    L.toSmoothLinMap u = L.evalSmooth u := by
  rfl

theorem evalSmooth_eq_genEvalJet {n m p : ℕ} (L : GenLinDiffOp n m p)
    (u : SmoothField n m) (x : Fin n → ℝ) (r : Fin p) :
    (L.evalSmooth u).toFun x r = genEvalJet u.toFun x (L.apply genJetU0 r) := by
  simp only [evalSmooth, apply, Finsupp.sum, map_sum, map_mul, genEvalJet_liftBase,
    genTotalIter_uDeriv, genJetU0, zero_add, genEvalJet_uDeriv]

end GenLinDiffOp

/-- Evolutionary differential-algebra substitution sending `x_i ↦ x_i` and `u^a_α ↦ D^α Q^a`. -/
def evolSubst {n m : ℕ} (Q : Fin m → GenJetPoly n m) : GenJetPoly n m →ₐ[ℝ] GenJetPoly n m :=
  MvPolynomial.aeval fun v ↦
    match v with
    | GenJetVar.base i => MvPolynomial.X (GenJetVar.base i)
    | GenJetVar.uDeriv a α => genTotalIter α (Q a)

@[simp]
theorem evolSubst_base {n m : ℕ} (Q : Fin m → GenJetPoly n m) (i : Fin n) :
    evolSubst Q (MvPolynomial.X (GenJetVar.base i)) = MvPolynomial.X (GenJetVar.base i) := by
  simp [evolSubst]

@[simp]
theorem evolSubst_uDeriv {n m : ℕ} (Q : Fin m → GenJetPoly n m) (a : Fin m) (α : Fin n → ℕ) :
    evolSubst Q (MvPolynomial.X (GenJetVar.uDeriv a α)) = genTotalIter α (Q a) := by
  simp [evolSubst]

@[simp]
theorem evolSubst_liftBase {n m : ℕ} (Q : Fin m → GenJetPoly n m)
    (p : MvPolynomial (Fin n) ℝ) :
    evolSubst Q (genLiftBase p) = genLiftBase p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [genLiftBase]
  | add p q hp hq =>
    simp only [genLiftBase] at hp hq ⊢
    rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    simp only [genLiftBase] at hp ⊢
    rw [map_mul, MvPolynomial.rename_X, map_mul, hp]
    simp

theorem genTotalDeriv_evolSubst {n m : ℕ} (Q : Fin m → GenJetPoly n m) (i : Fin n)
    (F : GenJetPoly n m) :
    genTotalDeriv i (evolSubst Q F) = evolSubst Q (genTotalDeriv i F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add P Q' hP hQ => simp [hP, hQ]
  | mul_X P v hP =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hP]
    cases v with
    | base j =>
      simp only [evolSubst_base, genTotalDeriv_base]
      by_cases hij : j = i
      · subst hij; simp [mul_comm]
      · simp [hij]
    | uDeriv a α =>
      simp only [evolSubst_uDeriv, genTotalDeriv_uDeriv, genTotalDeriv_genTotalIter]

theorem genTotalIter_evolSubst {n m : ℕ} (Q : Fin m → GenJetPoly n m) (α : Fin n → ℕ)
    (F : GenJetPoly n m) :
    genTotalIter α (evolSubst Q F) = evolSubst Q (genTotalIter α F) := by
  change genTotalIterAux n le_rfl α (evolSubst Q F) =
    evolSubst Q (genTotalIterAux n le_rfl α F)
  have aux (k : ℕ) (hk : k ≤ n) :
      genTotalIterAux k hk α (evolSubst Q F) = evolSubst Q (genTotalIterAux k hk α F) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hiter (i : Fin n) (d : ℕ) (R : GenJetPoly n m) :
          (genTotalDeriv i)^[d] (evolSubst Q R) = evolSubst Q ((genTotalDeriv i)^[d] R) := by
        induction d with
        | zero => rfl
        | succ d ihd =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihd,
            genTotalDeriv_evolSubst]
      simp only [genTotalIterAux, ih (Nat.le_of_lt hk), hiter]
  exact aux n le_rfl

theorem evolSubst_apply_genJetU0 {n m p : ℕ} (L : GenLinDiffOp n m p)
    (Q : Fin m → GenJetPoly n m) (r : Fin p) :
    evolSubst Q (L.apply genJetU0 r) = L.apply Q r := by
  simp only [GenLinDiffOp.apply, Finsupp.sum, map_sum, map_mul, evolSubst_liftBase,
    genTotalIter_uDeriv, genJetU0, zero_add, evolSubst_uDeriv]

/-- Formal evolutionary symmetry condition for a linear system `ΔOp`: `ΔOp(Q) ∈ genDiffIdeal Δ`. -/
def IsGenEvolSymm {n m p : ℕ} (ΔOp : GenLinDiffOp n m p)
    (Q : Fin m → GenJetPoly n m) : Prop :=
  ∀ r : Fin p, ΔOp.apply Q r ∈ genDiffIdeal ΔOp.system

theorem isGenEvolSymm_iff {n m p : ℕ} (ΔOp : GenLinDiffOp n m p)
    (Q : Fin m → GenJetPoly n m) :
    IsGenEvolSymm ΔOp Q ↔ ∀ r : Fin p, ΔOp.apply Q r ∈ genDiffIdeal ΔOp.system :=
  Iff.rfl

/-- **Definition 1.1** (`main.tex:157-159`, formal differential-ideal form): `R` is a recursion
operator for `ΔOp` if it sends every evolutionary symmetry `Q` to an evolutionary symmetry
`R.apply Q`. -/
def IsGenLinearRecursionOp {n m p : ℕ} (ΔOp : GenLinDiffOp n m p)
    (R : GenLinDiffOp n m m) : Prop :=
  ∀ Q : Fin m → GenJetPoly n m, IsGenEvolSymm ΔOp Q → IsGenEvolSymm ΔOp (R.apply Q)

theorem isGenLinearRecursionOp_iff {n m p : ℕ} (ΔOp : GenLinDiffOp n m p)
    (R : GenLinDiffOp n m m) :
    IsGenLinearRecursionOp ΔOp R ↔
      ∀ Q : Fin m → GenJetPoly n m, IsGenEvolSymm ΔOp Q → IsGenEvolSymm ΔOp (R.apply Q) :=
  Iff.rfl

private theorem evolSubst_mem_genDiffIdeal {n m p : ℕ} {ΔOp : GenLinDiffOp n m p}
    {Q : Fin m → GenJetPoly n m} (hQ : IsGenEvolSymm ΔOp Q) {F : GenJetPoly n m}
    (hF : F ∈ genDiffIdeal ΔOp.system) : evolSubst Q F ∈ genDiffIdeal ΔOp.system := by
  refine Submodule.span_induction ?_ (by simp)
    (fun A B _ _ hA hB ↦ by rw [map_add]; exact Ideal.add_mem _ hA hB)
    (fun A B _ hB ↦ by
      change evolSubst Q (A * B) ∈ genDiffIdeal ΔOp.system
      rw [map_mul]; exact Ideal.mul_mem_left _ _ hB) hF
  rintro P ⟨δ, ⟨r, rfl⟩, α, rfl⟩
  rw [← genTotalIter_evolSubst, evolSubst_apply_genJetU0]
  exact genTotalIter_mem_genDiffIdeal (hQ r) α

/-- **Proposition 1.1** (`main.tex:164-165`, formal differential-ideal form): for an arbitrary
linear differential operator `ΔOp`, a linear differential operator `R` not depending on `u` or its
derivatives is a recursion operator for `ΔOp` if and only if `Q = R[u]` is a characteristic of a
linear generalized symmetry of `ΔOp`. -/
theorem proposition_1_1_general {n m p : ℕ} (ΔOp : GenLinDiffOp n m p)
    (R : GenLinDiffOp n m m) :
    IsGenLinearRecursionOp ΔOp R ↔ IsGenEvolSymm ΔOp (R.apply genJetU0) := by
  constructor
  · intro hR
    exact hR genJetU0 fun r ↦ subset_genDiffIdeal ⟨r, rfl⟩
  · intro hsym Q hQ r
    have heq : ΔOp.apply (R.apply Q) r = evolSubst Q (ΔOp.apply (R.apply genJetU0) r) := by
      simp only [GenLinDiffOp.apply, Finsupp.sum, map_sum, map_mul, evolSubst_liftBase,
        ← genTotalIter_evolSubst, genTotalIter_uDeriv, genJetU0, zero_add, evolSubst_uDeriv]
    rw [heq]
    exact evolSubst_mem_genDiffIdeal hQ (hsym r)

/-! ### 3. Definitions 1.2–1.5, Exterior Derivative, and Proposition 1.2 -/

/-- Formal `n`-dimensional jet flux tuple `T = (T^0, ..., T^{n-1})`. -/
abbrev GenJetFlux (n m : ℕ) : Type := Fin n → GenJetPoly n m

/-- Formal total divergence `Div T = ∑ i, D_i T^i` in `GenJetPoly n m`. -/
def genTotalDiv {n m : ℕ} (T : GenJetFlux n m) : GenJetPoly n m :=
  ∑ i : Fin n, genTotalDeriv i (T i)

theorem genTotalDiv_def {n m : ℕ} (T : GenJetFlux n m) :
    genTotalDiv T = ∑ i : Fin n, genTotalDeriv i (T i) := by
  rfl

@[simp] theorem genTotalDiv_zero {n m : ℕ} : genTotalDiv (0 : GenJetFlux n m) = 0 := by
  simp [genTotalDiv]
@[simp] theorem genTotalDiv_add {n m : ℕ} (T₁ T₂ : GenJetFlux n m) :
    genTotalDiv (T₁ + T₂) = genTotalDiv T₁ + genTotalDiv T₂ := by
  simp [genTotalDiv, Finset.sum_add_distrib]
@[simp] theorem genTotalDiv_neg {n m : ℕ} (T : GenJetFlux n m) :
    genTotalDiv (-T) = -genTotalDiv T := by
  simp [genTotalDiv, Finset.sum_neg_distrib]
@[simp] theorem genTotalDiv_smul {n m : ℕ} (c : ℝ) (T : GenJetFlux n m) :
    genTotalDiv (c • T) = c • genTotalDiv T := by
  simp [genTotalDiv, Finset.smul_sum]

/-- **Definition 1.2** (`main.tex:170-172`): `T` is a conserved vector of the system `Δ = 0` when
its total divergence `Div T` vanishes on all smooth solutions of `Δ = 0`. -/
@[expose] def IsGenConservedVec {n m : ℕ} (Δ : Set (GenJetPoly n m)) (T : GenJetFlux n m) : Prop :=
  ∀ u : (Fin n → ℝ) → (Fin m → ℝ), IsGenSol Δ u →
    ∀ x : Fin n → ℝ, genEvalJet u x (genTotalDiv T) = 0

theorem isGenConservedVec_of_totalDiv_mem_genDiffIdeal {n m : ℕ}
    {Δ : Set (GenJetPoly n m)} {T : GenJetFlux n m}
    (hT : genTotalDiv T ∈ genDiffIdeal Δ) : IsGenConservedVec Δ T :=
  fun _ hu x ↦ genEvalJet_eq_zero_of_mem_genDiffIdeal hT hu x

/-- Exterior derivative `D ω` at `x` of the conserved `n`-form
`ω = F ⌟ (dx_0 ∧ ... ∧ dx_n)` on `ℝ^(n+1)` (`main.tex`, Definition 1.3, lines 175–176). -/
def extDerivConservedForm {n : ℕ} (F : SmoothFlux (n + 1)) (x : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ :=
  AlternatingMap.alternatizeUncurryFin
    ((conservedFormLM (n := n)).comp (fderiv ℝ (fun y i ↦ F i y) x).toLinearMap)

private theorem alternatingMap_eq_det_mul_stdBasis {m : ℕ}
    (A : (Fin m → ℝ) [⋀^Fin m]→ₗ[ℝ] ℝ) (v : Fin m → Fin m → ℝ) :
    A v = (Matrix.of v).det * A (fun i ↦ Pi.single i 1) := by
  have hv : v = fun i ↦ ∑ j : Fin m, (v i j) • (Pi.single j 1 : Fin m → ℝ) := by
    ext i k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  change A.toMultilinearMap (fun i ↦ ∑ j : Fin m, v i j • Pi.single j 1) = _
  rw [MultilinearMap.map_sum_finset]
  have hterm (r : Fin m → Fin m) :
      A.toMultilinearMap (fun i ↦ v i (r i) • Pi.single (r i) 1) =
        (∏ i : Fin m, v i (r i)) * A (fun i ↦ Pi.single (r i) 1) := by
    simp [A.toMultilinearMap.map_smul_univ, smul_eq_mul]
  simp_rw [hterm]
  have hsum : (∑ r ∈ Fintype.piFinset (fun _ : Fin m ↦ (Finset.univ : Finset (Fin m))),
      (∏ i : Fin m, v i (r i)) * A (fun i ↦ Pi.single (r i) 1)) =
      ∑ σ : Equiv.Perm (Fin m),
        (∏ i : Fin m, v i (σ i)) * (Equiv.Perm.sign σ : ℝ) * A (fun i ↦ Pi.single i 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Fintype.piFinset _)
      (p := fun r : Fin m → Fin m ↦ Function.Injective r)]
    have hzero : (∑ r ∈ (Fintype.piFinset (fun _ : Fin m ↦ (Finset.univ : Finset (Fin m)))).filter
        (fun r ↦ ¬ Function.Injective r),
        (∏ i : Fin m, v i (r i)) * A (fun i ↦ Pi.single (r i) 1)) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hni : ¬ Function.Injective (fun i : Fin m ↦ (Pi.single (r i) 1 : Fin m → ℝ)) := by
        intro hinj
        have hnr := (Finset.mem_filter.mp hr).2
        apply hnr
        intro i j hij
        exact hinj (congrArg (fun a : Fin m ↦ (Pi.single a (1 : ℝ) : Fin m → ℝ)) hij)
      rw [A.map_eq_zero_of_not_injective _ hni, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun r hr ↦ Equiv.ofBijective r
      ((Fintype.bijective_iff_injective_and_card r).mpr ⟨(Finset.mem_filter.mp hr).2, rfl⟩))
      ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ h
      exact funext fun i ↦ congrArg (fun σ : Equiv.Perm (Fin m) ↦ σ i) h
    · intro σ _
      refine ⟨σ, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _,
        σ.injective⟩, ?_⟩
      ext i; rfl
    · intro r hr
      let σ : Equiv.Perm (Fin m) := Equiv.ofBijective r
        ((Fintype.bijective_iff_injective_and_card r).mpr ⟨(Finset.mem_filter.mp hr).2, rfl⟩)
      have hperm : (fun i ↦ (Pi.single (r i) 1 : Fin m → ℝ)) =
          (fun i ↦ (Pi.single i 1 : Fin m → ℝ)) ∘ σ := by
        ext i k; rfl
      rw [hperm, A.map_perm, Units.smul_def, zsmul_eq_mul, mul_assoc]
      rfl
  rw [hsum, ← Finset.sum_mul]
  congr 1
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, mul_comm]
  simp [Matrix.transpose_apply, Matrix.of_apply]

/-- **Definition 1.3 identity**: `D ω_x(v) = (smoothDiv F x) * det(v)` for differentiable `F`. -/
theorem extDerivConservedForm_eq_smoothDiv_mul_det {n : ℕ} {F : SmoothFlux (n + 1)}
    {x : Fin (n + 1) → ℝ} (hF : ∀ i, DifferentiableAt ℝ (F i) x)
    (v : Fin (n + 1) → Fin (n + 1) → ℝ) :
    extDerivConservedForm F x v = smoothDiv F x * (Matrix.of v).det := by
  rw [alternatingMap_eq_det_mul_stdBasis, mul_comm]
  congr 1
  rw [extDerivConservedForm, AlternatingMap.alternatizeUncurryFin_apply]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcf (w : Fin (n + 1) → ℝ) :
      conservedFormLM w
          (k.removeNth (fun i : Fin (n + 1) ↦ (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ))) =
        (-1 : ℝ) ^ (k : ℕ) * w k := by
    change conservedForm w
        (k.removeNth (fun i : Fin (n + 1) ↦ (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ))) = _
    rw [conservedForm_apply, Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single k]
    · simp only [Matrix.of_apply, Fin.cons_zero]
      have hsub : (Matrix.of (Fin.cons w (k.removeNth
          (fun i : Fin (n + 1) ↦ (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ))))).submatrix
          Fin.succ k.succAbove = 1 := by
        ext i j
        simp [Fin.removeNth, Matrix.one_apply, Pi.single_apply,
          Fin.succAbove_right_injective.eq_iff, eq_comm]
      rw [hsub, Matrix.det_one, mul_one]
    · intro j _ hjk
      have hdet0 : ((Matrix.of (Fin.cons w (k.removeNth
          (fun i : Fin (n + 1) ↦ (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ))))).submatrix
          Fin.succ j.succAbove).det = 0 := by
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, k.succAbove i₀ = j := by
          have hmem : j ∈ Set.range k.succAbove := by
            rw [Fin.range_succAbove]
            exact hjk
          exact hmem
        refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun l ↦ ?_
        simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Fin.removeNth,
          Pi.single_apply, hi₀]
        have hne : j.succAbove l ≠ j := Fin.succAbove_ne j l
        simp [hne]
      rw [hdet0, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hcf]
  have hcomp : fderiv ℝ (fun y i ↦ F i y) x (Pi.single k 1) k =
      fderiv ℝ (F k) x (Pi.single k 1) := by
    have hda : DifferentiableAt ℝ (fun y i ↦ F i y) x := differentiableAt_pi.mpr hF
    have hp : HasFDerivAt (fun y ↦ (fun y i ↦ F i y) y k)
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ ↦ ℝ) k).comp
          (fderiv ℝ (fun y i ↦ F i y) x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ ↦ ℝ) k).hasFDerivAt.comp
        x hda.hasFDerivAt
    exact congrArg (fun L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ ↦ L (Pi.single k 1)) hp.fderiv.symm
  rw [hcomp, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Definition 1.3** (`main.tex:175-176`): `T` defines a conserved `n`-form `ω` of `Δ = 0` when
the exterior derivative `D ω` vanishes on all smooth solutions of `Δ = 0`. -/
@[expose] def IsGenConservedForm {n m : ℕ} (Δ : Set (GenJetPoly (n + 1) m))
    (T : GenJetFlux (n + 1) m) : Prop :=
  ∀ u : (Fin (n + 1) → ℝ) → (Fin m → ℝ), IsGenSol Δ u →
    ∀ x : Fin (n + 1) → ℝ, extDerivConservedForm (fun i y ↦ genEvalJet u y (T i)) x = 0

private lemma smoothDiv_genEvalJet {n m : ℕ} {u : (Fin (n + 1) → ℝ) → Fin m → ℝ}
    (hu : ContDiff ℝ ∞ u) (T : GenJetFlux (n + 1) m) (x : Fin (n + 1) → ℝ) :
    smoothDiv (fun i y ↦ genEvalJet u y (T i)) x = genEvalJet u x (genTotalDiv T) := by
  rw [genTotalDiv_def, map_sum]
  change (∑ i : Fin (n + 1), genPartialDir i (fun y ↦ genEvalJet u y (T i)) x) = _
  exact Finset.sum_congr rfl fun i _ ↦ (genEvalJet_genTotalDeriv hu i (T i) x).symm

/-- Equivalence between conserved vectors (`IsGenConservedVec`, Definition 1.2) and conserved
`(n)`-forms (`IsGenConservedForm`, Definition 1.3) for arbitrary differential systems `Δ = 0`. -/
theorem isGenConservedForm_iff_isGenConservedVec {n m : ℕ}
    (Δ : Set (GenJetPoly (n + 1) m)) (T : GenJetFlux (n + 1) m) :
    IsGenConservedForm Δ T ↔ IsGenConservedVec Δ T := by
  have hdiff (u : (Fin (n + 1) → ℝ) → (Fin m → ℝ)) (hu : ContDiff ℝ ∞ u) (x : Fin (n + 1) → ℝ)
      (i : Fin (n + 1)) : DifferentiableAt ℝ (fun y ↦ genEvalJet u y (T i)) x :=
    (contDiff_genEvalJet hu (T i)).differentiable (by simp) x
  constructor
  · intro h u hu x
    have h0 := congrArg (fun A : (Fin (n + 1) → ℝ) [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ ↦
      A (fun i ↦ Pi.single i 1)) (h u hu x)
    rw [extDerivConservedForm_eq_smoothDiv_mul_det (hdiff u hu.1 x)] at h0
    have hdet : (Matrix.of (fun i : Fin (n + 1) ↦ (Pi.single i 1 : Fin (n + 1) → ℝ))).det = 1 := by
      have hm : Matrix.of (fun i : Fin (n + 1) ↦ (Pi.single i 1 : Fin (n + 1) → ℝ)) = 1 := by
        ext i j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hm, Matrix.det_one]
    rw [hdet, mul_one, smoothDiv_genEvalJet hu.1 T x] at h0
    exact h0
  · intro h u hu x
    ext v
    rw [extDerivConservedForm_eq_smoothDiv_mul_det (hdiff u hu.1 x),
      smoothDiv_genEvalJet hu.1 T x, h u hu x, zero_mul]; rfl

/-- Trivial conserved vector of the first kind (`S i ∈ genDiffIdeal Δ`). -/
def IsGenDiffIdealFlux {n m : ℕ} (Δ : Set (GenJetPoly n m)) (S : GenJetFlux n m) : Prop :=
  ∀ i : Fin n, S i ∈ genDiffIdeal Δ

theorem isGenDiffIdealFlux_iff {n m : ℕ} (Δ : Set (GenJetPoly n m)) (S : GenJetFlux n m) :
    IsGenDiffIdealFlux Δ S ↔ ∀ i : Fin n, S i ∈ genDiffIdeal Δ :=
  Iff.rfl

/-- Trivial conserved vector of the second kind (`genTotalDiv S = 0`). -/
def IsGenNullDivFlux {n m : ℕ} (S : GenJetFlux n m) : Prop :=
  genTotalDiv S = 0

theorem isGenNullDivFlux_iff {n m : ℕ} (S : GenJetFlux n m) :
    IsGenNullDivFlux S ↔ genTotalDiv S = 0 :=
  Iff.rfl

/-- Trivial conserved vector: sum of first-kind and second-kind trivial fluxes. -/
def IsGenTrivialFlux {n m : ℕ} (Δ : Set (GenJetPoly n m)) (S : GenJetFlux n m) : Prop :=
  ∃ S₁ S₂ : GenJetFlux n m, S = S₁ + S₂ ∧ IsGenDiffIdealFlux Δ S₁ ∧ IsGenNullDivFlux S₂

theorem isGenTrivialFlux_iff {n m : ℕ} (Δ : Set (GenJetPoly n m)) (S : GenJetFlux n m) :
    IsGenTrivialFlux Δ S ↔
      ∃ S₁ S₂ : GenJetFlux n m, S = S₁ + S₂ ∧ IsGenDiffIdealFlux Δ S₁ ∧ IsGenNullDivFlux S₂ :=
  Iff.rfl

theorem isGenTrivialFlux_add {n m : ℕ} {Δ : Set (GenJetPoly n m)}
    {S T : GenJetFlux n m} (hS : IsGenTrivialFlux Δ S) (hT : IsGenTrivialFlux Δ T) :
    IsGenTrivialFlux Δ (S + T) := by
  rcases hS with ⟨S₁, S₂, rfl, hS₁, hS₂⟩
  rcases hT with ⟨T₁, T₂, rfl, hT₁, hT₂⟩
  rw [IsGenNullDivFlux] at hS₂ hT₂
  refine ⟨S₁ + T₁, S₂ + T₂, by abel, fun i ↦ Ideal.add_mem _ (hS₁ i) (hT₁ i), ?_⟩
  simp [IsGenNullDivFlux, hS₂, hT₂]

theorem isGenTrivialFlux_smul {n m : ℕ} {Δ : Set (GenJetPoly n m)}
    (c : ℝ) {S : GenJetFlux n m} (hS : IsGenTrivialFlux Δ S) :
    IsGenTrivialFlux Δ (c • S) := by
  rcases hS with ⟨S₁, S₂, rfl, hS₁, hS₂⟩
  rw [IsGenNullDivFlux] at hS₂
  refine ⟨c • S₁, c • S₂, smul_add c S₁ S₂, fun i ↦ ?_, ?_⟩
  · change c • S₁ i ∈ genDiffIdeal Δ
    rw [MvPolynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (hS₁ i)
  · simp [IsGenNullDivFlux, hS₂]

/-- **Definition 1.4** (`main.tex:178`): two conserved vectors `T₁` and `T₂` of `Δ = 0` are
equivalent if `T₁ - T₂` is a trivial conserved vector. -/
@[expose] def IsGenEquivConservedVec {n m : ℕ} (Δ : Set (GenJetPoly n m))
    (T₁ T₂ : GenJetFlux n m) : Prop :=
  IsGenTrivialFlux Δ (T₁ - T₂)

theorem equivalence_isGenEquivConservedVec {n m : ℕ} (Δ : Set (GenJetPoly n m)) :
    Equivalence (IsGenEquivConservedVec Δ) where
  refl T := ⟨0, 0, by simp, fun _ ↦ Ideal.zero_mem _, by simp [IsGenNullDivFlux]⟩
  symm h := by
    have hneg := isGenTrivialFlux_smul (-1 : ℝ) h
    simpa [IsGenEquivConservedVec, neg_smul] using hneg
  trans h₁₂ h₂₃ := by
    have hsum := isGenTrivialFlux_add h₁₂ h₂₃
    simpa [IsGenEquivConservedVec, sub_add_sub_cancel] using hsum

/-- Smooth point diffeomorphism on `(Fin n → ℝ) × (Fin m → ℝ)` (`main.tex`, Proposition 1.2 &
Definition 1.5, lines 180–186). -/
@[ext]
structure GenPointDiffeo (n m : ℕ) where
  /-- Underlying bijection on `(Fin n → ℝ) × (Fin m → ℝ)`. -/
  toEquiv : ((Fin n → ℝ) × (Fin m → ℝ)) ≃ ((Fin n → ℝ) × (Fin m → ℝ))
  /-- Forward map is `C^∞`. -/
  contDiff_toFun : ContDiff ℝ ∞ toEquiv
  /-- Inverse map is `C^∞`. -/
  contDiff_symm : ContDiff ℝ ∞ toEquiv.symm

instance {n m : ℕ} : Group (GenPointDiffeo n m) where
  mul g₁ g₂ := ⟨g₂.toEquiv.trans g₁.toEquiv, g₁.contDiff_toFun.comp g₂.contDiff_toFun,
    g₂.contDiff_symm.comp g₁.contDiff_symm⟩
  one := ⟨Equiv.refl _, contDiff_id, contDiff_id⟩
  inv g := ⟨g.toEquiv.symm, g.contDiff_symm, g.contDiff_toFun⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel g := GenPointDiffeo.ext (Equiv.ext fun p ↦ g.toEquiv.left_inv p)

/-- Relation asserting `Tbar` is the prolonged transform `T_g` under `g : GenPointDiffeo (n + 1) m`
(`main.tex`, Eq. `(1.2)`, line 184). -/
@[expose] def IsGenJetFluxTransform {n m : ℕ} (Δ : Set (GenJetPoly (n + 1) m))
    (g : GenPointDiffeo (n + 1) m) (T Tbar : GenJetFlux (n + 1) m) : Prop :=
  ∀ (u : (Fin (n + 1) → ℝ) → (Fin m → ℝ)) (φ : C2Diffeo (n + 1)),
    IsGenSol Δ u → (∀ x, (g.toEquiv (x, u x)).1 = φ.toEquiv x) →
    let ug : (Fin (n + 1) → ℝ) → (Fin m → ℝ) :=
      fun y ↦ (g.toEquiv (φ.toEquiv.symm y, u (φ.toEquiv.symm y))).2
    ∀ i y, genEvalJet ug y (Tbar i) =
      transformSmoothFlux φ (fun j x ↦ genEvalJet u x (T j)) i y

theorem isGenJetFluxTransform_one {n m : ℕ} (Δ : Set (GenJetPoly (n + 1) m))
    (T : GenJetFlux (n + 1) m) : IsGenJetFluxTransform Δ 1 T T := by
  intro u φ _ hφ
  dsimp only
  intro i y
  have hid : φ.toEquiv = Equiv.refl _ := Equiv.ext fun x ↦ (hφ x).symm
  have hug : (fun z ↦ ((1 : GenPointDiffeo (n + 1) m).toEquiv
      (φ.toEquiv.symm z, u (φ.toEquiv.symm z))).2) = u := by
    ext z a
    change (u (φ.toEquiv.symm z)) a = u z a
    have hsym : φ.toEquiv.symm z = z := by
      have : φ.toEquiv z = z := by rw [hid]; rfl
      exact φ.toEquiv.symm_apply_eq.mpr this.symm
    rw [hsym]
  have hjac : jacMatrix (φ.toEquiv : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
      (φ.toEquiv.symm y) = 1 := by
    have hf : (φ.toEquiv : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) = fun z ↦ z :=
      funext fun z ↦ by rw [hid]; rfl
    ext r c
    change (fderiv ℝ (φ.toEquiv : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ))
      (φ.toEquiv.symm y) (Pi.single c 1)) r = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) r c
    rw [hf, fderiv_fun_id, ContinuousLinearMap.id_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
  have hsymy : φ.toEquiv.symm y = y := by
    have : φ.toEquiv y = y := by rw [hid]; rfl
    exact φ.toEquiv.symm_apply_eq.mpr this.symm
  have hts : transformSmoothFlux φ (fun j x ↦ genEvalJet u x (T j)) i y =
      (jacMatrix φ.toEquiv (φ.toEquiv.symm y)).det⁻¹ *
        ∑ j : Fin (n + 1),
          jacMatrix φ.toEquiv (φ.toEquiv.symm y) i j * genEvalJet u (φ.toEquiv.symm y) (T j) := by
    rfl
  rw [hug, hts, hjac, Matrix.det_one, inv_one, one_mul, hsymy]
  simp [Matrix.one_apply]

/-- **Proposition 1.2** (`main.tex:180-185`): pulling back the conserved `n`-form along the
Jacobian `J` of a point transformation equates `Tbar` and `(det J)⁻¹ J T`. -/
theorem proposition_1_2_pullback_eq_iff {n : ℕ}
    {J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hJ : J.det ≠ 0) (T Tbar : Fin (n + 1) → ℝ) :
    (conservedForm Tbar).compLinearMap J.mulVecLin = conservedForm T ↔
      Tbar = J.det⁻¹ • J.mulVec T :=
  conservedForm_pullback_eq_iff hJ T Tbar

/-- **Proposition 1.2** (`main.tex:180-185`, point-transformation conservation invariance):
if `T` is a conserved vector of `Δ = 0` and `Tbar` is the prolonged transform `T_g` under a
point diffeomorphism `g : GenPointDiffeo (n + 1) m`, then for any smooth solution `u` of `Δ = 0`
inducing a `C^2` base diffeomorphism `φ`, the transformed flux `Tbar` along the transformed field
`ug` has vanishing divergence (`smoothDiv = 0`) and closed conserved form (`D ω = 0`) everywhere. -/
theorem proposition_1_2_conserved_transform {n m : ℕ} {Δ : Set (GenJetPoly (n + 1) m)}
    {g : GenPointDiffeo (n + 1) m} {T Tbar : GenJetFlux (n + 1) m}
    (hT : IsGenConservedVec Δ T) (hTf : IsGenJetFluxTransform Δ g T Tbar)
    {u : (Fin (n + 1) → ℝ) → (Fin m → ℝ)} (hu : IsGenSol Δ u) (φ : C2Diffeo (n + 1))
    (hφ : ∀ x, (g.toEquiv (x, u x)).1 = φ.toEquiv x) (x : Fin (n + 1) → ℝ) :
    let ug : (Fin (n + 1) → ℝ) → (Fin m → ℝ) :=
      fun y ↦ (g.toEquiv (φ.toEquiv.symm y, u (φ.toEquiv.symm y))).2
    smoothDiv (fun i y ↦ genEvalJet ug y (Tbar i)) (φ.toEquiv x) = 0 ∧
      extDerivConservedForm (fun i y ↦ genEvalJet ug y (Tbar i)) (φ.toEquiv x) = 0 := by
  dsimp only
  let ug : (Fin (n + 1) → ℝ) → (Fin m → ℝ) :=
    fun y ↦ (g.toEquiv (φ.toEquiv.symm y, u (φ.toEquiv.symm y))).2
  let F : SmoothFlux (n + 1) := fun j z ↦ genEvalJet u z (T j)
  have hF_fun : (fun i y ↦ genEvalJet ug y (Tbar i)) = transformSmoothFlux φ F :=
    funext fun i ↦ funext fun y ↦ hTf u φ hu hφ i y
  have hF_diff : ∀ j, Differentiable ℝ (F j) := fun j ↦
    (contDiff_genEvalJet hu.1 (T j)).differentiable (by simp)
  have hdiv_F : smoothDiv F x = 0 := by
    rw [show smoothDiv F x = smoothDiv (fun i y ↦ genEvalJet u y (T i)) x from rfl,
      smoothDiv_genEvalJet hu.1 T x]; exact hT u hu x
  have hdiv_Tbar : smoothDiv (fun i y ↦ genEvalJet ug y (Tbar i)) (φ.toEquiv x) = 0 := by
    rw [hF_fun, smoothDiv_transformSmoothFlux φ hF_diff x, hdiv_F, mul_zero]
  have hTbar_diff : ∀ i,
      DifferentiableAt ℝ (fun y ↦ genEvalJet ug y (Tbar i)) (φ.toEquiv x) := by
    intro i
    rw [congrFun hF_fun i]
    have hjac_diff : ∀ a b, DifferentiableAt ℝ
        (fun y ↦ jacMatrix φ.toEquiv (φ.toEquiv.symm y) a b) (φ.toEquiv x) := fun a b ↦ by
      have hp : ContDiff ℝ 1 (fun z ↦ jacMatrix φ.toEquiv z a b) :=
        (contDiff_apply ℝ (fun _ ↦ ℝ) a).comp
          ((φ.contDiff_toFun.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
      exact (hp.differentiable one_ne_zero _).comp (φ.toEquiv x)
        (φ.contDiff_symm.differentiable (by norm_num) _)
    have hdet_diff : DifferentiableAt ℝ
        (fun y ↦ (jacMatrix φ.toEquiv (φ.toEquiv.symm y)).det) (φ.toEquiv x) := by
      let toM : (Fin (n + 1) → Fin (n + 1) → ℝ) →L[ℝ]
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
          cont := by
            simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
              Matrix.coe_ofLinearEquiv, id_eq] using
              (continuous_id : Continuous (fun M : Fin (n + 1) → Fin (n + 1) → ℝ ↦ M)).matrixOf }
      exact (Matrix.differentiable_det _).comp (φ.toEquiv x)
        (toM.differentiableAt.comp (φ.toEquiv x)
          (differentiableAt_pi.mpr fun a ↦ differentiableAt_pi.mpr fun b ↦ hjac_diff a b))
    refine (hdet_diff.inv (by simpa using φ.jacMatrix_det_ne_zero x)).mul
      (DifferentiableAt.fun_sum fun j _ ↦ (hjac_diff i j).mul
        ((hF_diff j).differentiableAt.comp (φ.toEquiv x)
          (φ.contDiff_symm.differentiable (by norm_num) _)))
  refine ⟨hdiv_Tbar, ?_⟩
  ext v; rw [extDerivConservedForm_eq_smoothDiv_mul_det hTbar_diff v, hdiv_Tbar, zero_mul]; rfl

/-- **Definition 1.5** (`main.tex:186`): `T` and `T'` are `G`-equivalent when there exists `g ∈ G`
such that `T_g` and `T'` are equivalent conserved vectors in the sense of Definition 1.4. -/
@[expose] def IsGenGEquivFlux {n m : ℕ} (G : Subgroup (GenPointDiffeo (n + 1) m))
    (Δ : Set (GenJetPoly (n + 1) m)) (T T' : GenJetFlux (n + 1) m) : Prop :=
  ∃ g ∈ G, ∃ Tbar : GenJetFlux (n + 1) m,
    IsGenJetFluxTransform Δ g T Tbar ∧ IsGenEquivConservedVec Δ Tbar T'

theorem isGenGEquivFlux_refl {n m : ℕ} (G : Subgroup (GenPointDiffeo (n + 1) m))
    (Δ : Set (GenJetPoly (n + 1) m)) (T : GenJetFlux (n + 1) m) :
    IsGenGEquivFlux G Δ T T :=
  ⟨1, G.one_mem, T, isGenJetFluxTransform_one Δ T, (equivalence_isGenEquivConservedVec Δ).refl T⟩

end

end Papers.arxiv_1712_02117
